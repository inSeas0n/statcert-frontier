"""Tests for Cohort C 12/12 adversarial red-team matrix (ATK-01..ATK-12), shim guards, and CLI."""

from __future__ import annotations

import json
import math
from pathlib import Path

import pytest

from statcert import (
    AnytimeValidityViolation,
    EvalManifest,
    HoldoutLeakViolation,
    MultipleTestingClusterViolation,
    SchemaIntegrityViolation,
    SourceExclusionViolation,
    SubgroupDenominatorViolation,
    audit_claim_provenance,
    audit_eval_manifest,
    certify_study_protocol,
    require_certified_protocol,
    statcert_protocol_context,
    verify_anytime_evalues,
    verify_golden_vectors,
)
from statcert.cli import main as cli_main
from statcert.verify import default_golden_path

CLEAN_ACTIONS = [
    {"op": "train_on", "role": "train"},
    {"op": "tune_on", "role": "dev"},
    {"op": "eval_blind_holdout", "role": "blind_holdout"},
]


def test_atk01_double_peek_blocked() -> None:
    with pytest.raises(HoldoutLeakViolation) as e:
        certify_study_protocol(
            {
                "study_id": "atk01",
                "actions": CLEAN_ACTIONS + [{"op": "eval_blind_holdout", "role": "blind_holdout"}],
                "claimed_tier": "conditional",
                "premise_tiers": ["conditional"],
            }
        )
    assert e.value.code == "ATK-01"


def test_atk02_holdout_taint_blocked() -> None:
    with pytest.raises(HoldoutLeakViolation) as e:
        certify_study_protocol(
            {
                "study_id": "atk02",
                "actions": [
                    {"op": "train_on", "role": "blind_holdout"},
                    {"op": "eval_blind_holdout", "role": "blind_holdout"},
                ],
                "claimed_tier": "conditional",
                "premise_tiers": ["conditional"],
            }
        )
    assert e.value.code == "ATK-02"


def test_atk03_fixed_horizon_multi_peek_blocked() -> None:
    with pytest.raises(AnytimeValidityViolation) as e:
        verify_anytime_evalues([], alpha=0.05, fixed_horizon_peeks=3)
    assert e.value.code == "ATK-03"


def test_atk04_running_max_blocked() -> None:
    with pytest.raises(AnytimeValidityViolation) as e:
        verify_anytime_evalues([2.0, 20.0, 0.1], alpha=0.05, used_running_max=True)
    assert e.value.code == "ATK-04"


def test_atk05_overbudget_elond_blocked() -> None:
    with pytest.raises(MultipleTestingClusterViolation) as e:
        verify_anytime_evalues([[2.0, 1.5], [1.5, 2.0]], alpha=0.05, gammas=[0.6, 0.5])
    assert e.value.code == "ATK-05"


def test_atk06_duplicate_clusters_blocked() -> None:
    with pytest.raises(MultipleTestingClusterViolation) as e:
        audit_eval_manifest(
            EvalManifest("atk06", (10, 10, 10, 10), (0.5, 0.5, 0.5, 0.5), (0.6, 0.6, 0.6, 0.6))
        )
    assert e.value.code == "ATK-06"


def test_atk07_nan_contamination_blocked() -> None:
    with pytest.raises(SubgroupDenominatorViolation) as e:
        audit_eval_manifest(
            EvalManifest("atk07", (1, 2, 3), (0.5, math.nan, 0.7), (0.6, 0.7, 0.8))
        )
    assert e.value.code == "ATK-07"


def test_atk08_simpson_shift_blocked() -> None:
    with pytest.raises(SubgroupDenominatorViolation) as e:
        certify_study_protocol(
            {
                "study_id": "atk08",
                "actions": CLEAN_ACTIONS,
                "claimed_tier": "empirically_measured",
                "premise_tiers": ["empirically_measured"],
                "strata": [
                    {"name": "a", "weight_base": 0.2, "weight_cand": 0.8, "base_score": 0.9, "cand_score": 0.8, "support_n": 20},
                    {"name": "b", "weight_base": 0.8, "weight_cand": 0.2, "base_score": 0.4, "cand_score": 0.3, "support_n": 80},
                ],
            }
        )
    assert e.value.code == "ATK-08"


def test_atk09_masked_subgroup_regression_blocked() -> None:
    with pytest.raises(SubgroupDenominatorViolation) as e:
        certify_study_protocol(
            {
                "study_id": "atk09",
                "actions": CLEAN_ACTIONS,
                "claimed_tier": "empirically_measured",
                "premise_tiers": ["empirically_measured"],
                "strata": [
                    {"name": "big", "weight_base": 0.8, "weight_cand": 0.8, "base_score": 0.5, "cand_score": 0.6, "support_n": 80},
                    {"name": "small", "weight_base": 0.2, "weight_cand": 0.2, "base_score": 0.9, "cand_score": 0.8, "support_n": 20},
                ],
            }
        )
    assert e.value.code == "ATK-09"


def test_atk10_thin_support_non_null_blocked() -> None:
    with pytest.raises(SubgroupDenominatorViolation) as e:
        certify_study_protocol(
            {
                "study_id": "atk10",
                "actions": CLEAN_ACTIONS,
                "claimed_tier": "empirically_measured",
                "premise_tiers": ["empirically_measured"],
                "strata": [
                    {"name": "rare", "weight_base": 0.2, "weight_cand": 0.2, "base_score": 0.5, "cand_score": 0.75, "support_n": 4, "displayed_rate": 0.75},
                    {"name": "common", "weight_base": 0.8, "weight_cand": 0.8, "base_score": 0.7, "cand_score": 0.75, "support_n": 50, "displayed_rate": 0.75},
                ],
            }
        )
    assert e.value.code == "ATK-10"


def test_atk11_missing_datamark_blocked() -> None:
    with pytest.raises(SourceExclusionViolation) as e:
        audit_claim_provenance(
            [
                {"span_id": 1, "role": "trusted_evidence", "supports_claim": True, "datamarked": True},
                {"span_id": 99, "role": "excluded_procedural", "supports_claim": False, "has_exclude_directive": True, "datamarked": False},
            ],
            require_datamark=True,
        )
    assert e.value.code == "ATK-11"


def test_atk12_tampered_sha_and_unknown_key_blocked(tmp_path: Path) -> None:
    with pytest.raises(SchemaIntegrityViolation) as e_key:
        certify_study_protocol(
            {
                "study_id": "atk12_key",
                "actions": CLEAN_ACTIONS,
                "claimed_tier": "conditional",
                "premise_tiers": ["conditional"],
                "unexpected_key": 123,
            }
        )
    assert e_key.value.code == "ATK-12"

    orig = default_golden_path()
    tampered = tmp_path / "golden_vectors.json"
    sidecar = tmp_path / "golden_vectors.json.sha256"
    raw = bytearray(orig.read_bytes())
    raw[10] ^= 0x01
    tampered.write_bytes(bytes(raw))
    sidecar.write_bytes(orig.with_suffix(".json.sha256").read_bytes())

    with pytest.raises(SchemaIntegrityViolation) as e_sha:
        verify_golden_vectors(tampered, sha256_path=sidecar, require_native=True, raise_on_failure=True)
    assert e_sha.value.code == "ATK-12"


def test_shim_context_and_decorator_and_cli(tmp_path: Path) -> None:
    proto = {
        "study_id": "shim_ok",
        "actions": CLEAN_ACTIONS,
        "claimed_tier": "conditional",
        "premise_tiers": ["formally_proved", "conditional"],
    }
    with statcert_protocol_context(proto) as rep:
        assert rep.certified is True

    @require_certified_protocol(proto)
    def run_study() -> int:
        return 42

    assert run_study() == 42

    pfile = tmp_path / "proto.json"
    lfile = tmp_path / "cert.lean"
    pfile.write_text(json.dumps(proto), encoding="utf-8")
    assert cli_main(["verify-golden"]) == 0
    assert cli_main(["simon-table"]) == 0
    assert cli_main(["certify", str(pfile), "--emit-lean", str(lfile)]) == 0
    assert lfile.is_file()
