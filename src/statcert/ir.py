"""Study-design Intermediate Representation (IR), strict schema guard, and fail-closed exceptions.

Zero external dependencies beyond Python stdlib. Mirrors the Pure-Init Lean 4.37.0
core types in ``lean/StatCert/StudyDesignIR.lean``, ``SubgroupAndDenominator.lean``,
and ``SourceExclusionDatamarking.lean``.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import IntEnum, StrEnum
from typing import Any

# Meta keys explicitly permitted alongside strict schema fields (blocked: unknown arbitrary keys).
ALLOWED_META_KEYS: frozenset[str] = frozenset({"_meta", "toolSummary"})


class StatCertViolation(ValueError):
    """Base fail-closed exception raised whenever a statistical or epistemic invariant fails."""

    def __init__(
        self,
        code: str,
        law: str,
        message: str,
        details: Mapping[str, Any] | None = None,
    ) -> None:
        self.code = code
        self.law = law
        self.message = message
        self.details: dict[str, Any] = dict(details) if details is not None else {}
        super().__init__(f"[{code} / {law}] {message}")


class HoldoutLeakViolation(StatCertViolation):
    """ST1 violation: blind holdout double-peek, train/tune taint, or epistemic tier escalation."""


class AnytimeValidityViolation(StatCertViolation):
    """ST2 violation: fixed-horizon peeking, running-max substitution, or invalid Simon design."""


class MultipleTestingClusterViolation(StatCertViolation):
    """ST3 violation: over-budget alpha spending or duplicate cluster IDs inflating variance."""


class SubgroupDenominatorViolation(StatCertViolation):
    """ST4 violation: NaN/Inf contamination, Simpson denominator shift, subgroup regression, or thin-support misuse."""


class SourceExclusionViolation(StatCertViolation):
    """ST5 violation: missing datamark boundary, ungrounded citation, or excluded-source bleed."""


class SchemaIntegrityViolation(StatCertViolation):
    """Schema/cryptographic integrity failure: unknown schema keys or SHA-256 tamper."""


class SplitRole(StrEnum):
    TRAIN = "train"
    DEV = "dev"
    BLIND_HOLDOUT = "blind_holdout"


class EpistemicTier(IntEnum):
    """Monotonic epistemic claim ladder (higher integer = stronger claim)."""

    HYPOTHESIS = 0
    CITED = 1
    CONDITIONAL = 2
    EMPIRICALLY_MEASURED = 3
    FORMALLY_PROVED = 4

    @classmethod
    def from_str(cls, raw: str) -> EpistemicTier:
        mapping = {
            "hypothesis": cls.HYPOTHESIS,
            "author_declared": cls.HYPOTHESIS,
            "cited": cls.CITED,
            "conditional": cls.CONDITIONAL,
            "empirically_measured": cls.EMPIRICALLY_MEASURED,
            "formally_proved": cls.FORMALLY_PROVED,
        }
        key = raw.strip().lower()
        if key not in mapping:
            raise SchemaIntegrityViolation(
                code="ATK-12",
                law="SCHEMA",
                message=f"Unknown epistemic tier: {raw!r}",
                details={"raw": raw},
            )
        return mapping[key]

    def to_wire(self) -> str:
        return self.name.lower()


class ActionOp(StrEnum):
    TRAIN_ON = "train_on"
    TUNE_ON = "tune_on"
    EVAL_BLIND_HOLDOUT = "eval_blind_holdout"


@dataclass(frozen=True)
class ProtocolAction:
    op: ActionOp
    role: SplitRole

    def to_code(self) -> int:
        """Exact C-ABI integer opcode matching ``sc_golden_check_st1``."""
        if self.op is ActionOp.TRAIN_ON:
            return 1 if self.role is SplitRole.BLIND_HOLDOUT else 0
        if self.op is ActionOp.TUNE_ON:
            return 3 if self.role is SplitRole.BLIND_HOLDOUT else 2
        return 4

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> ProtocolAction:
        reject_unknown_keys(data, frozenset({"op", "role"}), "ProtocolAction")
        if "op" not in data or "role" not in data:
            raise SchemaIntegrityViolation(
                code="ATK-12",
                law="SCHEMA",
                message="ProtocolAction requires both 'op' and 'role'.",
            )
        try:
            op = ActionOp(str(data["op"]))
            role = SplitRole(str(data["role"]))
        except ValueError as exc:
            raise SchemaIntegrityViolation(
                code="ATK-12",
                law="SCHEMA",
                message=f"Invalid ProtocolAction enum value: {exc}",
            ) from exc
        if op is ActionOp.EVAL_BLIND_HOLDOUT and role is not SplitRole.BLIND_HOLDOUT:
            raise SchemaIntegrityViolation(
                code="ATK-12",
                law="SCHEMA",
                message="eval_blind_holdout action must target role='blind_holdout'.",
            )
        return cls(op=op, role=role)


@dataclass(frozen=True)
class HoldoutToken:
    """Linear single-shot blind-holdout evaluation token mirroring Lean ``HoldoutToken``."""

    budget: int = 1
    uses: int = 0
    train_taint: bool = False

    def step(self, action: ProtocolAction) -> HoldoutToken:
        if action.op is ActionOp.TRAIN_ON:
            tainted = self.train_taint or (action.role is SplitRole.BLIND_HOLDOUT)
            return HoldoutToken(budget=self.budget, uses=self.uses, train_taint=tainted)
        if action.op is ActionOp.TUNE_ON:
            tainted = self.train_taint or (action.role is SplitRole.BLIND_HOLDOUT)
            return HoldoutToken(budget=self.budget, uses=self.uses, train_taint=tainted)
        return HoldoutToken(
            budget=max(0, self.budget - 1),
            uses=self.uses + 1,
            train_taint=self.train_taint,
        )

    @property
    def conserved(self) -> bool:
        return self.uses <= 1 and not self.train_taint


@dataclass(frozen=True)
class MatchedStratum:
    """Paired baseline vs. candidate stratum with explicit denominator weights and support count."""

    name: str
    weight_base: float
    weight_cand: float
    base_score: float
    cand_score: float
    support_n: int
    hits: int | None = None
    displayed_rate: float | None = None

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> MatchedStratum:
        allowed = frozenset(
            {
                "name",
                "weight_base",
                "weight_cand",
                "base_score",
                "cand_score",
                "support_n",
                "hits",
                "displayed_rate",
            }
        )
        reject_unknown_keys(data, allowed, "MatchedStratum")
        required = ("name", "weight_base", "weight_cand", "base_score", "cand_score", "support_n")
        for key in required:
            if key not in data:
                raise SchemaIntegrityViolation(
                    code="ATK-12",
                    law="SCHEMA",
                    message=f"MatchedStratum missing required key {key!r}.",
                )
        hits_val = data.get("hits")
        disp_val = data.get("displayed_rate")
        return cls(
            name=str(data["name"]),
            weight_base=float(data["weight_base"]),
            weight_cand=float(data["weight_cand"]),
            base_score=float(data["base_score"]),
            cand_score=float(data["cand_score"]),
            support_n=int(data["support_n"]),
            hits=None if hits_val is None else int(hits_val),
            displayed_rate=None if disp_val is None else float(disp_val),
        )


class SpanRole(StrEnum):
    TRUSTED_EVIDENCE = "trusted_evidence"
    EXCLUDED_PROCEDURAL = "excluded_procedural"
    UNTRUSTED_NOTE = "untrusted_note"

    def to_code(self) -> int:
        if self is SpanRole.TRUSTED_EVIDENCE:
            return 0
        if self is SpanRole.EXCLUDED_PROCEDURAL:
            return 1
        return 2


@dataclass(frozen=True)
class DatamarkedSpan:
    """Datamarked evidence span separating trusted evidence from excluded/untrusted text (ST5)."""

    span_id: int
    role: SpanRole
    text: str
    supports_claim: bool
    has_exclude_directive: bool = False
    datamarked: bool = True

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> DatamarkedSpan:
        allowed = frozenset(
            {
                "span_id",
                "role",
                "text",
                "supports_claim",
                "has_exclude_directive",
                "datamarked",
            }
        )
        reject_unknown_keys(data, allowed, "DatamarkedSpan")
        for key in ("span_id", "role", "supports_claim"):
            if key not in data:
                raise SchemaIntegrityViolation(
                    code="ATK-12",
                    law="SCHEMA",
                    message=f"DatamarkedSpan missing required key {key!r}.",
                )
        try:
            role = SpanRole(str(data["role"]))
        except ValueError as exc:
            raise SchemaIntegrityViolation(
                code="ATK-12",
                law="SCHEMA",
                message=f"Invalid SpanRole: {exc}",
            ) from exc
        return cls(
            span_id=int(data["span_id"]),
            role=role,
            text=str(data.get("text", "")),
            supports_claim=bool(data["supports_claim"]),
            has_exclude_directive=bool(data.get("has_exclude_directive", False)),
            datamarked=bool(data.get("datamarked", True)),
        )


@dataclass(frozen=True)
class StudyProtocol:
    """Typed study-design protocol checked by Law 5A1 / ST1-ST5."""

    study_id: str
    actions: tuple[ProtocolAction, ...]
    claimed_tier: EpistemicTier
    premise_tiers: tuple[EpistemicTier, ...]
    alpha: float = 0.05
    e_factors: tuple[tuple[float, ...], ...] = ()
    gammas: tuple[float, ...] = ()
    used_running_max: bool = False
    fixed_horizon_peeks: int = 1
    cluster_ids: tuple[int, ...] = ()
    rho_icc: float = 1.0
    strata: tuple[MatchedStratum, ...] = ()
    spans: tuple[DatamarkedSpan, ...] = ()

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> StudyProtocol:
        allowed = frozenset(
            {
                "study_id",
                "actions",
                "claimed_tier",
                "premise_tiers",
                "alpha",
                "e_factors",
                "gammas",
                "used_running_max",
                "fixed_horizon_peeks",
                "cluster_ids",
                "rho_icc",
                "strata",
                "spans",
            }
        )
        reject_unknown_keys(data, allowed, "StudyProtocol")
        for key in ("study_id", "actions", "claimed_tier", "premise_tiers"):
            if key not in data:
                raise SchemaIntegrityViolation(
                    code="ATK-12",
                    law="SCHEMA",
                    message=f"StudyProtocol missing required key {key!r}.",
                )
        raw_actions = data["actions"]
        if not isinstance(raw_actions, Sequence) or isinstance(raw_actions, (str, bytes)):
            raise SchemaIntegrityViolation(
                code="ATK-12", law="SCHEMA", message="'actions' must be a sequence."
            )
        actions = tuple(ProtocolAction.from_dict(a) for a in raw_actions)

        raw_claimed = data["claimed_tier"]
        claimed = (
            raw_claimed
            if isinstance(raw_claimed, EpistemicTier)
            else EpistemicTier.from_str(str(raw_claimed))
        )

        raw_premises = data["premise_tiers"]
        if not isinstance(raw_premises, Sequence) or isinstance(raw_premises, (str, bytes)):
            raise SchemaIntegrityViolation(
                code="ATK-12", law="SCHEMA", message="'premise_tiers' must be a sequence."
            )
        premises = tuple(
            p if isinstance(p, EpistemicTier) else EpistemicTier.from_str(str(p))
            for p in raw_premises
        )

        raw_ef = data.get("e_factors", ())
        e_factors: tuple[tuple[float, ...], ...] = ()
        if raw_ef:
            if isinstance(raw_ef[0], (int, float)):
                e_factors = (tuple(float(x) for x in raw_ef),)
            else:
                e_factors = tuple(tuple(float(x) for x in arm) for arm in raw_ef)

        raw_gammas = tuple(float(g) for g in data.get("gammas", ()))
        raw_cids = tuple(int(c) for c in data.get("cluster_ids", ()))
        raw_strata = tuple(
            s if isinstance(s, MatchedStratum) else MatchedStratum.from_dict(s)
            for s in data.get("strata", ())
        )
        raw_spans = tuple(
            sp if isinstance(sp, DatamarkedSpan) else DatamarkedSpan.from_dict(sp)
            for sp in data.get("spans", ())
        )

        return cls(
            study_id=str(data["study_id"]),
            actions=actions,
            claimed_tier=claimed,
            premise_tiers=premises,
            alpha=float(data.get("alpha", 0.05)),
            e_factors=e_factors,
            gammas=raw_gammas,
            used_running_max=bool(data.get("used_running_max", False)),
            fixed_horizon_peeks=int(data.get("fixed_horizon_peeks", 1)),
            cluster_ids=raw_cids,
            rho_icc=float(data.get("rho_icc", 1.0)),
            strata=raw_strata,
            spans=raw_spans,
        )


@dataclass(frozen=True)
class EvalManifest:
    """Strict Law 5A1 evaluation manifest container checked before benchmark publication."""

    manifest_id: str
    cluster_ids: tuple[int, ...]
    base_scores: tuple[float, ...]
    cand_scores: tuple[float, ...]
    strata: tuple[MatchedStratum, ...] = field(default_factory=tuple)
    gammas: tuple[float, ...] = field(default_factory=tuple)
    alpha: float = 0.05
    n_boot: int = 5000
    seed: int = 0x57A7CE2700000001
    claimed_tier: EpistemicTier = EpistemicTier.EMPIRICALLY_MEASURED
    premise_tiers: tuple[EpistemicTier, ...] = field(
        default_factory=lambda: (EpistemicTier.EMPIRICALLY_MEASURED,)
    )
    allow_duplicate_clusters: bool = False

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> EvalManifest:
        allowed = frozenset(
            {
                "manifest_id",
                "cluster_ids",
                "base_scores",
                "cand_scores",
                "strata",
                "gammas",
                "alpha",
                "n_boot",
                "seed",
                "claimed_tier",
                "premise_tiers",
                "allow_duplicate_clusters",
            }
        )
        reject_unknown_keys(data, allowed, "EvalManifest")
        for key in ("manifest_id", "cluster_ids", "base_scores", "cand_scores"):
            if key not in data:
                raise SchemaIntegrityViolation(
                    code="ATK-12",
                    law="SCHEMA",
                    message=f"EvalManifest missing required key {key!r}.",
                )
        cids = tuple(int(c) for c in data["cluster_ids"])
        base = tuple(float(x) for x in data["base_scores"])
        cand = tuple(float(x) for x in data["cand_scores"])
        if not (len(cids) == len(base) == len(cand)) or len(cids) == 0:
            raise SchemaIntegrityViolation(
                code="ATK-12",
                law="SCHEMA",
                message="EvalManifest cluster_ids, base_scores, and cand_scores must be equal non-empty lengths.",
            )
        strata = tuple(
            s if isinstance(s, MatchedStratum) else MatchedStratum.from_dict(s)
            for s in data.get("strata", ())
        )
        gammas = tuple(float(g) for g in data.get("gammas", ()))
        raw_claimed = data.get("claimed_tier", EpistemicTier.EMPIRICALLY_MEASURED)
        claimed = (
            raw_claimed
            if isinstance(raw_claimed, EpistemicTier)
            else EpistemicTier.from_str(str(raw_claimed))
        )
        raw_premises = data.get("premise_tiers", (claimed,))
        premises = tuple(
            p if isinstance(p, EpistemicTier) else EpistemicTier.from_str(str(p))
            for p in raw_premises
        )
        return cls(
            manifest_id=str(data["manifest_id"]),
            cluster_ids=cids,
            base_scores=base,
            cand_scores=cand,
            strata=strata,
            gammas=gammas,
            alpha=float(data.get("alpha", 0.05)),
            n_boot=int(data.get("n_boot", 5000)),
            seed=int(data.get("seed", 0x57A7CE2700000001)),
            claimed_tier=claimed,
            premise_tiers=premises,
            allow_duplicate_clusters=bool(data.get("allow_duplicate_clusters", False)),
        )


def reject_unknown_keys(
    data: Mapping[str, Any],
    allowed: frozenset[str],
    context: str,
) -> None:
    """Fail-closed strict schema check rejecting any unknown key (permitting only _meta/toolSummary)."""
    if not isinstance(data, Mapping):
        raise SchemaIntegrityViolation(
            code="ATK-12",
            law="SCHEMA",
            message=f"{context} expects a JSON object / mapping, got {type(data).__name__}.",
        )
    unknown = sorted(set(data.keys()) - allowed - ALLOWED_META_KEYS)
    if unknown:
        raise SchemaIntegrityViolation(
            code="ATK-12",
            law="SCHEMA",
            message=f"{context} rejected unknown schema key(s): {unknown}",
            details={"context": context, "unknown_keys": unknown},
        )
