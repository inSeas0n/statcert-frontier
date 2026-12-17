"""Drop-in Law 5A1 public API shim and pytest guard for StatCert v1.0.0."""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from functools import wraps
from typing import Any, ParamSpec, TypeVar

from statcert.cluster_subgroup import (
    BootstrapResult,
    ClusterAuditResult,
    SubgroupAuditResult,
    audit_clusters,
    audit_subgroups_and_denominator,
    paired_cluster_bootstrap_python,
)
from statcert.ir import (
    DatamarkedSpan,
    EvalManifest,
    HoldoutLeakViolation,
    StudyProtocol,
)
from statcert.native_bridge import native_lib_available, paired_cluster_bootstrap_native
from statcert.source_exclusion import ClaimAuditResult, audit_datamarked_spans
from statcert.typechecker import (
    TypecheckCertificate,
    check_epistemic_tier,
    typecheck_study_protocol,
)
from statcert.ville_simon import VilleTrajectoryResult, verify_ville_trajectory

P = ParamSpec("P")
R = TypeVar("R")


@dataclass(frozen=True)
class StudyCertificationReport:
    study_id: str
    certified: bool
    st1: TypecheckCertificate
    st2: VilleTrajectoryResult | None
    st3: ClusterAuditResult | None
    st4: SubgroupAuditResult | None
    st5: ClaimAuditResult | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "study_id": self.study_id,
            "certified": self.certified,
            "st1_certified": self.st1.certified,
            "st2_certified": None if self.st2 is None else self.st2.certified,
            "st3_certified": None if self.st3 is None else self.st3.certified,
            "st4_certified": None if self.st4 is None else self.st4.certified,
            "st5_certified": None if self.st5 is None else self.st5.certified,
        }


@dataclass(frozen=True)
class EvalManifestAuditReport:
    manifest_id: str
    certified: bool
    tier_ok: bool
    clusters: ClusterAuditResult
    subgroups: SubgroupAuditResult | None
    bootstrap: BootstrapResult

    def to_dict(self) -> dict[str, Any]:
        return {
            "manifest_id": self.manifest_id,
            "certified": self.certified,
            "tier_ok": self.tier_ok,
            "unique_clusters": self.clusters.unique_clusters,
            "duplicate_rows": self.clusters.duplicate_rows,
            "deff_upper": self.clusters.deff_upper,
            "bootstrap_mean_delta": self.bootstrap.mean_delta,
            "bootstrap_ci_low": self.bootstrap.ci_low,
            "bootstrap_ci_high": self.bootstrap.ci_high,
            "bootstrap_backend": self.bootstrap.backend,
            "subgroups_certified": None if self.subgroups is None else self.subgroups.certified,
        }


def certify_study_protocol(
    protocol: StudyProtocol | Mapping[str, Any],
    *,
    raise_on_violation: bool = True,
) -> StudyCertificationReport:
    """Certify a study-design protocol end-to-end across ST1-ST5 (fail-closed)."""
    proto = protocol if isinstance(protocol, StudyProtocol) else StudyProtocol.from_dict(protocol)

    st1 = typecheck_study_protocol(proto, raise_on_violation=raise_on_violation)

    st2: VilleTrajectoryResult | None = None
    if proto.e_factors or proto.used_running_max or proto.fixed_horizon_peeks > 1:
        st2 = verify_ville_trajectory(
            proto.e_factors,
            alpha=proto.alpha,
            gammas=proto.gammas if proto.gammas else None,
            used_running_max=proto.used_running_max,
            fixed_horizon_peeks=proto.fixed_horizon_peeks,
            raise_on_violation=raise_on_violation,
        )

    st3: ClusterAuditResult | None = None
    if proto.cluster_ids or proto.gammas:
        st3 = audit_clusters(
            proto.cluster_ids,
            rho_icc=proto.rho_icc,
            gammas=proto.gammas if proto.gammas else None,
            allow_duplicates=False,
            raise_on_violation=raise_on_violation,
        )

    st4: SubgroupAuditResult | None = None
    if proto.strata:
        st4 = audit_subgroups_and_denominator(
            proto.strata,
            require_thin_support_null_display=True,
            raise_on_violation=raise_on_violation,
        )

    st5: ClaimAuditResult | None = None
    if proto.spans:
        st5 = audit_datamarked_spans(
            proto.spans,
            require_datamark=True,
            raise_on_violation=raise_on_violation,
        )

    certified = (
        st1.certified
        and (st2 is None or st2.certified)
        and (st3 is None or st3.certified)
        and (st4 is None or st4.certified)
        and (st5 is None or st5.certified)
    )
    return StudyCertificationReport(
        study_id=proto.study_id,
        certified=certified,
        st1=st1,
        st2=st2,
        st3=st3,
        st4=st4,
        st5=st5,
    )


def audit_eval_manifest(
    manifest: EvalManifest | Mapping[str, Any],
    *,
    use_native: bool = True,
    raise_on_violation: bool = True,
) -> EvalManifestAuditReport:
    """Audit a benchmark evaluation manifest under Law 5A1 (ST1 tier + ST3 cluster + ST4 subgroup + bootstrap)."""
    man = manifest if isinstance(manifest, EvalManifest) else EvalManifest.from_dict(manifest)

    tier_ok = check_epistemic_tier(man.claimed_tier, man.premise_tiers)
    if raise_on_violation and not tier_ok:
        raise HoldoutLeakViolation(
            code="ST1-TIER",
            law="ST1",
            message=f"EvalManifest '{man.manifest_id}' escalated epistemic claim tier above premises.",
        )

    clusters = audit_clusters(
        man.cluster_ids,
        gammas=man.gammas if man.gammas else None,
        allow_duplicates=man.allow_duplicate_clusters,
        raise_on_violation=raise_on_violation,
    )

    subgroups: SubgroupAuditResult | None = None
    if man.strata:
        subgroups = audit_subgroups_and_denominator(
            man.strata,
            require_thin_support_null_display=True,
            raise_on_violation=raise_on_violation,
        )

    if use_native and native_lib_available():
        boot = paired_cluster_bootstrap_native(
            man.cluster_ids,
            man.base_scores,
            man.cand_scores,
            n_boot=man.n_boot,
            seed=man.seed,
        )
    else:
        boot = paired_cluster_bootstrap_python(
            man.cluster_ids,
            man.base_scores,
            man.cand_scores,
            n_boot=man.n_boot,
            seed=man.seed,
        )

    certified = tier_ok and clusters.certified and (subgroups is None or subgroups.certified)
    return EvalManifestAuditReport(
        manifest_id=man.manifest_id,
        certified=certified,
        tier_ok=tier_ok,
        clusters=clusters,
        subgroups=subgroups,
        bootstrap=boot,
    )


def verify_anytime_evalues(
    e_factors: Sequence[Sequence[float]] | Sequence[float],
    *,
    alpha: float = 0.05,
    gammas: Sequence[float] | None = None,
    used_running_max: bool = False,
    fixed_horizon_peeks: int = 1,
    raise_on_violation: bool = True,
) -> VilleTrajectoryResult:
    """Drop-in Law 5A1 wrapper for anytime-valid e-value / e-LOND trajectory certification."""
    return verify_ville_trajectory(
        e_factors,
        alpha=alpha,
        gammas=gammas,
        used_running_max=used_running_max,
        fixed_horizon_peeks=fixed_horizon_peeks,
        raise_on_violation=raise_on_violation,
    )


def audit_claim_provenance(
    spans: Sequence[DatamarkedSpan | Mapping[str, Any]],
    *,
    require_datamark: bool = True,
    raise_on_violation: bool = True,
) -> ClaimAuditResult:
    """Drop-in Law 5A1 wrapper for ST5 datamarked evidence provenance certification."""
    typed_spans = tuple(
        s if isinstance(s, DatamarkedSpan) else DatamarkedSpan.from_dict(s) for s in spans
    )
    return audit_datamarked_spans(
        typed_spans, require_datamark=require_datamark, raise_on_violation=raise_on_violation
    )


@contextmanager
def statcert_protocol_context(protocol: StudyProtocol | Mapping[str, Any]) -> Any:
    """Context manager certifying a study protocol before executing an evaluation block."""
    report = certify_study_protocol(protocol, raise_on_violation=True)
    yield report


def require_certified_protocol(
    protocol: StudyProtocol | Mapping[str, Any],
) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Decorator / pytest gate enforcing ST1-ST5 before running a study or test function."""

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        @wraps(fn)
        def wrapper(*args: P.args, **kwargs: P.kwargs) -> R:
            certify_study_protocol(protocol, raise_on_violation=True)
            return fn(*args, **kwargs)

        return wrapper

    return decorator
