"""Tests for ST1 Study-Design IR, HoldoutToken linearity, epistemic tiers, schema strictness, and Lean emitter."""

from __future__ import annotations

from typing import Any

import pytest

from statcert import (
    ActionOp,
    EpistemicTier,
    HoldoutLeakViolation,
    ProtocolAction,
    SchemaIntegrityViolation,
    SplitRole,
    StudyProtocol,
    check_epistemic_tier,
    check_holdout_linearity,
    emit_study_certificate_lean,
    typecheck_study_protocol,
)


def test_st1_valid_single_shot_holdout() -> None:
    actions = (
        ProtocolAction(ActionOp.TRAIN_ON, SplitRole.TRAIN),
        ProtocolAction(ActionOp.TUNE_ON, SplitRole.DEV),
        ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
    )
    res = check_holdout_linearity(actions)
    assert res.holdout_ok is True
    assert res.uses == 1
    assert res.budget == 0
    assert res.train_taint is False


def test_st1_double_peek_blocked() -> None:
    proto = StudyProtocol(
        study_id="double_peek",
        actions=(
            ProtocolAction(ActionOp.TRAIN_ON, SplitRole.TRAIN),
            ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
            ProtocolAction(ActionOp.TUNE_ON, SplitRole.DEV),
            ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
        ),
        claimed_tier=EpistemicTier.CONDITIONAL,
        premise_tiers=(EpistemicTier.CONDITIONAL,),
    )
    with pytest.raises(HoldoutLeakViolation) as exc_info:
        typecheck_study_protocol(proto, raise_on_violation=True)
    assert exc_info.value.code == "ATK-01"


def test_st1_holdout_taint_blocked() -> None:
    for op in (ActionOp.TRAIN_ON, ActionOp.TUNE_ON):
        proto = StudyProtocol(
            study_id=f"taint_{op.value}",
            actions=(
                ProtocolAction(op, SplitRole.BLIND_HOLDOUT),
                ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
            ),
            claimed_tier=EpistemicTier.CONDITIONAL,
            premise_tiers=(EpistemicTier.CONDITIONAL,),
        )
        with pytest.raises(HoldoutLeakViolation) as exc_info:
            typecheck_study_protocol(proto, raise_on_violation=True)
        assert exc_info.value.code == "ATK-02"


def test_st1_epistemic_tier_monotonicity() -> None:
    assert check_epistemic_tier(
        EpistemicTier.CONDITIONAL, (EpistemicTier.FORMALLY_PROVED, EpistemicTier.CONDITIONAL)
    )
    assert not check_epistemic_tier(
        EpistemicTier.FORMALLY_PROVED, (EpistemicTier.FORMALLY_PROVED, EpistemicTier.CITED)
    )
    proto = StudyProtocol(
        study_id="tier_escalation",
        actions=(ProtocolAction(ActionOp.TRAIN_ON, SplitRole.TRAIN),),
        claimed_tier=EpistemicTier.FORMALLY_PROVED,
        premise_tiers=(EpistemicTier.HYPOTHESIS,),
    )
    with pytest.raises(HoldoutLeakViolation) as exc_info:
        typecheck_study_protocol(proto)
    assert exc_info.value.code == "ST1-TIER"


def test_strict_schema_allows_meta_and_blocks_unknown_keys() -> None:
    valid_payload = {
        "study_id": "meta_ok",
        "actions": [{"op": "train_on", "role": "train"}],
        "claimed_tier": "conditional",
        "premise_tiers": ["conditional"],
        "_meta": {"source": "unit_test"},
        "toolSummary": "Schema test",
    }
    proto = StudyProtocol.from_dict(valid_payload)
    assert proto.study_id == "meta_ok"

    bad_payload: dict[str, Any] = dict(valid_payload)
    bad_payload["unrecognized_override"] = True
    with pytest.raises(SchemaIntegrityViolation) as exc_info:
        StudyProtocol.from_dict(bad_payload)
    assert exc_info.value.code == "ATK-12"


def test_emit_study_certificate_lean_emits_valid_syntax_and_rejects_invalid() -> None:
    good = StudyProtocol(
        study_id="clinical-phase2-01",
        actions=(
            ProtocolAction(ActionOp.TRAIN_ON, SplitRole.TRAIN),
            ProtocolAction(ActionOp.TUNE_ON, SplitRole.DEV),
            ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
        ),
        claimed_tier=EpistemicTier.CONDITIONAL,
        premise_tiers=(EpistemicTier.FORMALLY_PROVED, EpistemicTier.CONDITIONAL),
    )
    lean_src = emit_study_certificate_lean(good)
    assert "import StatCert" in lean_src
    assert "theorem clinical_phase2_01_st1_certified" in lean_src
    assert "#print axioms clinical_phase2_01_st1_certified" in lean_src

    bad = StudyProtocol(
        study_id="bad_emit",
        actions=(
            ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
            ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
        ),
        claimed_tier=EpistemicTier.CONDITIONAL,
        premise_tiers=(EpistemicTier.CONDITIONAL,),
    )
    with pytest.raises(HoldoutLeakViolation):
        emit_study_certificate_lean(bad)
