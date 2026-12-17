"""Pure-Init Lean 4.37.0 certificate emitter for verified StatCert study protocols."""

from __future__ import annotations

import re

from statcert.ir import ActionOp, EpistemicTier, ProtocolAction, SplitRole, StudyProtocol
from statcert.typechecker import typecheck_study_protocol

_LEAN_IDENT_RE = re.compile(r"[^A-Za-z0-9_]+")


def _safe_lean_ident(raw: str) -> str:
    cleaned = _LEAN_IDENT_RE.sub("_", raw).strip("_")
    if not cleaned or cleaned[0].isdigit():
        cleaned = f"p_{cleaned}"
    return cleaned


def _lean_split_role(role: SplitRole) -> str:
    if role is SplitRole.TRAIN:
        return ".train"
    if role is SplitRole.DEV:
        return ".dev"
    return ".blindHoldout"


def _lean_action(act: ProtocolAction) -> str:
    if act.op is ActionOp.TRAIN_ON:
        return f".trainOn {_lean_split_role(act.role)}"
    if act.op is ActionOp.TUNE_ON:
        return f".tuneOn {_lean_split_role(act.role)}"
    return ".evalBlindHoldout"


def _lean_tier(tier: EpistemicTier) -> str:
    mapping = {
        EpistemicTier.FORMALLY_PROVED: ".formallyProved",
        EpistemicTier.EMPIRICALLY_MEASURED: ".conditional",
        EpistemicTier.CONDITIONAL: ".conditional",
        EpistemicTier.CITED: ".cited",
        EpistemicTier.HYPOTHESIS: ".authorDeclared",
    }
    return mapping[tier]


def emit_study_certificate_lean(
    protocol: StudyProtocol,
    *,
    theorem_prefix: str | None = None,
) -> str:
    """Emit a self-contained Pure-Init Lean 4.37.0 certificate importing ``StatCert``.

    Fail-closed: raises ``HoldoutLeakViolation`` if the protocol fails ST1 before emitting.
    """
    typecheck_study_protocol(protocol, raise_on_violation=True)
    prefix = _safe_lean_ident(theorem_prefix or protocol.study_id)
    actions_lit = ", ".join(_lean_action(a) for a in protocol.actions)
    premises_lit = ", ".join(_lean_tier(p) for p in protocol.premise_tiers)
    claimed_lit = _lean_tier(protocol.claimed_tier)

    lines = [
        "import StatCert",
        "",
        f"/-! Auto-generated StatCert v1.0.0 Lean 4.37.0 proof certificate for `{protocol.study_id}`. -/",
        "",
        "open StatCert.StudyDesignIR",
        "",
        "namespace StatCert.Emitted",
        "",
        f"def {prefix}_actions : List ProtocolAction := [{actions_lit}]",
        f"def {prefix}_claimed : EpistemicTier := {claimed_lit}",
        f"def {prefix}_premises : List EpistemicTier := [{premises_lit}]",
        "",
        f"theorem {prefix}_st1_holdout_conserved :",
        f"    checkHoldoutProtocol {prefix}_actions = true := by",
        "  decide",
        "",
        f"theorem {prefix}_st1_tier_well_typed :",
        f"    checkEpistemicTier {prefix}_claimed {prefix}_premises = true := by",
        "  decide",
        "",
        f"theorem {prefix}_st1_certified :",
        f"    checkStudyDesignIR {prefix}_actions {prefix}_claimed {prefix}_premises = true := by",
        "  decide",
        "",
        f"#print axioms {prefix}_st1_certified",
        "",
        "end StatCert.Emitted",
        "",
    ]
    return "\n".join(lines)
