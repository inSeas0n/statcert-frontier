"""ST1: Study-design blind-holdout linear typechecker & epistemic-tier monotonicity guard.

Mirrors ``lean/StatCert/StudyDesignIR.lean`` bit-for-bit.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from statcert.ir import (
    EpistemicTier,
    HoldoutLeakViolation,
    HoldoutToken,
    ProtocolAction,
    StudyProtocol,
)


@dataclass(frozen=True)
class HoldoutCheckResult:
    final_token: HoldoutToken
    holdout_ok: bool
    uses: int
    budget: int
    train_taint: bool


@dataclass(frozen=True)
class TypecheckCertificate:
    study_id: str
    certified: bool
    holdout: HoldoutCheckResult
    tier_ok: bool
    claimed_tier: EpistemicTier
    premise_tiers: tuple[EpistemicTier, ...]


def run_actions(
    actions: Sequence[ProtocolAction],
    initial: HoldoutToken | None = None,
) -> HoldoutToken:
    """Fold protocol actions through the linear HoldoutToken state machine."""
    tok = initial if initial is not None else HoldoutToken()
    for act in actions:
        tok = tok.step(act)
    return tok


def check_holdout_linearity(actions: Sequence[ProtocolAction]) -> HoldoutCheckResult:
    """Verify ST1 single-shot holdout conservation and absence of train/tune taint."""
    tok = run_actions(actions)
    return HoldoutCheckResult(
        final_token=tok,
        holdout_ok=tok.conserved,
        uses=tok.uses,
        budget=tok.budget,
        train_taint=tok.train_taint,
    )


def check_epistemic_tier(
    claimed: EpistemicTier,
    premises: Sequence[EpistemicTier],
) -> bool:
    """Verify epistemic-tier monotonicity: claimed tier cannot exceed any premise tier."""
    return all(int(claimed) <= int(p) for p in premises)


def typecheck_study_protocol(
    protocol: StudyProtocol,
    *,
    raise_on_violation: bool = True,
) -> TypecheckCertificate:
    """Typecheck ST1 blind-holdout linearity and epistemic-tier monotonicity."""
    holdout = check_holdout_linearity(protocol.actions)
    tier_ok = check_epistemic_tier(protocol.claimed_tier, protocol.premise_tiers)
    certified = holdout.holdout_ok and tier_ok

    if raise_on_violation and not certified:
        if holdout.train_taint:
            raise HoldoutLeakViolation(
                code="ATK-02",
                law="ST1",
                message=(
                    f"Study '{protocol.study_id}' tainted blind holdout during training or tuning "
                    f"(train_taint=True, uses={holdout.uses})."
                ),
                details={"study_id": protocol.study_id, "uses": holdout.uses, "train_taint": True},
            )
        if holdout.uses > 1:
            raise HoldoutLeakViolation(
                code="ATK-01",
                law="ST1",
                message=(
                    f"Study '{protocol.study_id}' violated linear single-shot blind-holdout "
                    f"conservation (uses={holdout.uses} > 1)."
                ),
                details={"study_id": protocol.study_id, "uses": holdout.uses, "budget": holdout.budget},
            )
        if not tier_ok:
            min_premise = min((int(p) for p in protocol.premise_tiers), default=int(EpistemicTier.FORMALLY_PROVED))
            raise HoldoutLeakViolation(
                code="ST1-TIER",
                law="ST1",
                message=(
                    f"Study '{protocol.study_id}' escalated epistemic claim tier "
                    f"{protocol.claimed_tier.to_wire()} above premise floor rank {min_premise}."
                ),
                details={
                    "study_id": protocol.study_id,
                    "claimed_tier": protocol.claimed_tier.to_wire(),
                    "premise_tiers": [p.to_wire() for p in protocol.premise_tiers],
                },
            )

    return TypecheckCertificate(
        study_id=protocol.study_id,
        certified=certified,
        holdout=holdout,
        tier_ok=tier_ok,
        claimed_tier=protocol.claimed_tier,
        premise_tiers=protocol.premise_tiers,
    )


def check_st1_golden(inp: Mapping[str, Any]) -> dict[str, Any]:
    """Evaluate a Lean golden vector of category ``st1_study_design``."""
    actions = tuple(ProtocolAction.from_dict(a) for a in inp["actions"])
    claimed = EpistemicTier.from_str(str(inp["claimed_tier"]))
    premises = tuple(EpistemicTier.from_str(str(p)) for p in inp["premise_tiers"])
    res = check_holdout_linearity(actions)
    tier_ok = check_epistemic_tier(claimed, premises)
    return {
        "certified": res.holdout_ok and tier_ok,
        "holdout_ok": res.holdout_ok,
        "tier_ok": tier_ok,
        "uses": res.uses,
        "budget": res.budget,
        "train_taint": res.train_taint,
    }
