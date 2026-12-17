"""ST3 & ST4: e-LOND alpha-spending, cluster deduplication/DEFF, paired cluster-bootstrap,
matched-denominator subgroup non-regression, NaN isolation, and thin-support (n < 5) guards.

Mirrors ``lean/StatCert/MultipleTestingAndCluster.lean``,
``lean/StatCert/SubgroupAndDenominator.lean``, and the zero-FMA C++20/AVX-512
SplitMix64 bootstrap engine to 0.0 ULP.
"""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from statcert.ir import (
    MatchedStratum,
    MultipleTestingClusterViolation,
    SubgroupDenominatorViolation,
)

_MASK64 = (1 << 64) - 1
_SM_INC = 0x9E3779B97F4A7C15
_SM_M1 = 0xBF58476D1CE4E5B9
_SM_M2 = 0x94D049BB133111EB


@dataclass(frozen=True)
class ClusterAuditResult:
    certified: bool
    n_rows: int
    unique_clusters: int
    duplicate_rows: int
    has_duplicates: bool
    max_cluster_multiplicity: int
    deff_upper: float
    spending_ok: bool
    gamma_sum: float


@dataclass(frozen=True)
class BootstrapResult:
    mean_delta: float
    ci_low: float
    ci_high: float
    unique_clusters: int
    duplicate_rows: int
    nan_count: int
    n_boot: int
    seed: int
    backend: str
    boot_means: tuple[float, ...] = ()


@dataclass(frozen=True)
class SubgroupAuditResult:
    certified: bool
    matched_denominator: bool
    all_nonregressing: bool
    nan_clean: bool
    nan_count: int
    thin_support_count: int
    display_rates: tuple[float | None, ...]
    agg_base: float
    agg_cand: float
    total_support: int
    total_hits: int
    regressing_strata: tuple[str, ...]


def dedup_cluster_ids(cluster_ids: Sequence[int]) -> list[int]:
    """Deterministic first-seen cluster deduplication mirroring Lean ``dedupClusterIds``."""
    seen: set[int] = set()
    out: list[int] = []
    for cid in cluster_ids:
        if cid not in seen:
            seen.add(cid)
            out.append(cid)
    return out


def design_effect_exact(m_dup: int, rho: Fraction) -> Fraction:
    """Exact Kish cluster design effect: DEFF = 1 + (m - 1) * rho."""
    if m_dup < 1:
        raise MultipleTestingClusterViolation(
            code="ST3-DEFF", law="ST3", message=f"Cluster size m must be >= 1, got {m_dup}."
        )
    return Fraction(1, 1) + Fraction(m_dup - 1, 1) * rho


def audit_clusters(
    cluster_ids: Sequence[int],
    *,
    rho_icc: float = 1.0,
    gammas: Sequence[float] | None = None,
    allow_duplicates: bool = False,
    raise_on_violation: bool = True,
) -> ClusterAuditResult:
    """Audit ST3 e-LOND spending budget and cluster-ID deduplication / DEFF inflation."""
    if not math.isfinite(rho_icc) or rho_icc < 0.0 or rho_icc > 1.0:
        raise MultipleTestingClusterViolation(
            code="ST3-ICC", law="ST3", message=f"ICC rho must lie in [0, 1], got {rho_icc}."
        )

    counts: dict[int, int] = {}
    for cid in cluster_ids:
        counts[cid] = counts.get(cid, 0) + 1
    n_rows = len(cluster_ids)
    unique = len(counts)
    dup_rows = n_rows - unique
    has_dups = dup_rows > 0
    max_mult = max(counts.values(), default=0)
    deff = 1.0 + float(max(0, max_mult - 1)) * rho_icc

    gamma_sum = 0.0
    spending_ok = True
    if gammas is not None and len(gammas) > 0:
        for g in gammas:
            if not math.isfinite(g) or g < 0.0:
                spending_ok = False
            else:
                gamma_sum += g
        if gamma_sum > 1.0 + 1e-12:
            spending_ok = False

    certified = spending_ok and (allow_duplicates or not has_dups)
    if raise_on_violation and not certified:
        if not spending_ok:
            raise MultipleTestingClusterViolation(
                code="ATK-05",
                law="ST3",
                message=f"Alpha-spending weights violate e-LOND budget (sum={gamma_sum:.6f} > 1.0).",
                details={"gamma_sum": gamma_sum},
            )
        if has_dups and not allow_duplicates:
            raise MultipleTestingClusterViolation(
                code="ATK-06",
                law="ST3",
                message=(
                    f"Duplicate cluster IDs detected ({dup_rows} duplicate rows across {unique} unique clusters, "
                    f"max_mult={max_mult}, DEFF={deff:.3f})."
                ),
                details={
                    "n_rows": n_rows,
                    "unique_clusters": unique,
                    "duplicate_rows": dup_rows,
                    "max_cluster_multiplicity": max_mult,
                    "deff_upper": deff,
                },
            )
    return ClusterAuditResult(
        certified=certified,
        n_rows=n_rows,
        unique_clusters=unique,
        duplicate_rows=dup_rows,
        has_duplicates=has_dups,
        max_cluster_multiplicity=max_mult,
        deff_upper=deff,
        spending_ok=spending_ok,
        gamma_sum=gamma_sum,
    )


def _splitmix64_mix(z: int) -> int:
    z &= _MASK64
    z = ((z ^ (z >> 30)) * _SM_M1) & _MASK64
    z = ((z ^ (z >> 27)) * _SM_M2) & _MASK64
    return (z ^ (z >> 31)) & _MASK64


def _replicate_seed(base_seed: int, rep_idx: int) -> int:
    h = _splitmix64_mix(((rep_idx * _SM_INC) + _SM_M1) & _MASK64)
    return _splitmix64_mix((base_seed & _MASK64) ^ h)


def paired_cluster_bootstrap_python(
    cluster_ids: Sequence[int],
    base_vals: Sequence[float],
    cand_vals: Sequence[float],
    *,
    n_boot: int = 5000,
    seed: int = 0x57A7CE2700000001,
    return_boot_means: bool = False,
) -> BootstrapResult:
    """Reference pure-Python deterministic SplitMix64 paired cluster-bootstrap.

    Guaranteed 0.0-ULP bit-identical to ``sc_paired_cluster_bootstrap_avx512`` (both
    AVX-512F and C++20 scalar legs). Fails closed on any NaN/Inf contamination (ATK-07).
    """
    n_rows = len(cluster_ids)
    if n_rows == 0 or len(base_vals) != n_rows or len(cand_vals) != n_rows or n_boot <= 0:
        raise SubgroupDenominatorViolation(
            code="ST4-BOOT-ARGS",
            law="ST4",
            message="Bootstrap requires equal non-empty cluster_ids/base_vals/cand_vals and n_boot > 0.",
        )

    nan_count = 0
    for b, c in zip(base_vals, cand_vals, strict=True):
        if not math.isfinite(b) or not math.isfinite(c):
            nan_count += 1
    if nan_count > 0:
        raise SubgroupDenominatorViolation(
            code="ATK-07",
            law="ST4",
            message=f"Non-finite (NaN/Inf) contamination detected in {nan_count} bootstrap row(s).",
            details={"nan_count": nan_count},
        )

    # First-seen cluster aggregation matching C++ unordered_map + vector order
    id_to_idx: dict[int, int] = {}
    cluster_sums: list[float] = []
    cluster_counts: list[int] = []
    for cid, bv, cv in zip(cluster_ids, base_vals, cand_vals, strict=True):
        delta = float(cv) - float(bv)
        idx = id_to_idx.get(cid)
        if idx is None:
            id_to_idx[cid] = len(cluster_sums)
            cluster_sums.append(delta)
            cluster_counts.append(1)
        else:
            cluster_sums[idx] = cluster_sums[idx] + delta
            cluster_counts[idx] += 1

    n_clusters = len(cluster_sums)
    dup_rows = n_rows - n_clusters
    deltas = [
        s if cnt == 1 else (s / float(cnt))
        for s, cnt in zip(cluster_sums, cluster_counts, strict=True)
    ]
    total_delta = 0.0
    for d in deltas:
        total_delta = total_delta + d
    mean_delta = total_delta / float(n_clusters)

    inv_k = 1.0 / float(n_clusters)
    boot_means: list[float] = [0.0] * n_boot
    for b in range(n_boot):
        st = _replicate_seed(seed, b)
        acc = 0.0
        for _ in range(n_clusters):
            st = (st + _SM_INC) & _MASK64
            rnd = _splitmix64_mix(st)
            idx = ((rnd >> 32) * n_clusters) >> 32
            acc = acc + deltas[idx]
        boot_means[b] = acc * inv_k

    sorted_means = sorted(boot_means)
    lo_idx = (25 * (n_boot - 1)) // 1000
    hi_idx = (975 * (n_boot - 1)) // 1000
    return BootstrapResult(
        mean_delta=mean_delta,
        ci_low=sorted_means[lo_idx],
        ci_high=sorted_means[hi_idx],
        unique_clusters=n_clusters,
        duplicate_rows=dup_rows,
        nan_count=0,
        n_boot=n_boot,
        seed=seed,
        backend="python_reference",
        boot_means=tuple(boot_means) if return_boot_means else (),
    )


def audit_subgroups_and_denominator(
    strata: Sequence[MatchedStratum],
    *,
    require_thin_support_null_display: bool = True,
    raise_on_violation: bool = True,
) -> SubgroupAuditResult:
    """Enforce ST4 matched-denominator non-regression, NaN isolation, and thin-support n < 5 display null."""
    nan_count = 0
    matched = True
    all_nonreg = True
    thin_count = 0
    agg_base = 0.0
    agg_cand = 0.0
    total_support = 0
    total_hits = 0
    regressing: list[str] = []
    display_rates: list[float | None] = []
    thin_display_violations: list[str] = []

    for st in strata:
        if (
            not math.isfinite(st.weight_base)
            or not math.isfinite(st.weight_cand)
            or not math.isfinite(st.base_score)
            or not math.isfinite(st.cand_score)
            or st.weight_base < 0.0
            or st.weight_cand < 0.0
            or st.support_n < 0
        ):
            nan_count += 1
            display_rates.append(None)
            continue

        if abs(st.weight_base - st.weight_cand) > 1e-12:
            matched = False
        if st.cand_score + 1e-12 < st.base_score:
            all_nonreg = False
            regressing.append(st.name)

        agg_base = agg_base + st.weight_base * st.base_score
        agg_cand = agg_cand + st.weight_cand * st.cand_score
        total_support += st.support_n
        if st.hits is not None:
            total_hits += st.hits

        if st.support_n < 5:
            thin_count += 1
            display_rates.append(None)
            if require_thin_support_null_display and st.displayed_rate is not None:
                thin_display_violations.append(st.name)
        else:
            display_rates.append(st.cand_score)

    nan_clean = nan_count == 0
    thin_ok = len(thin_display_violations) == 0
    certified = nan_clean and matched and all_nonreg and thin_ok

    if raise_on_violation and not certified:
        if not nan_clean:
            raise SubgroupDenominatorViolation(
                code="ATK-07",
                law="ST4",
                message=f"Non-finite (NaN/Inf) or negative weight/support found in {nan_count} stratum(s).",
                details={"nan_count": nan_count},
            )
        if not matched:
            raise SubgroupDenominatorViolation(
                code="ATK-08",
                law="ST4",
                message=(
                    f"Simpson denominator shift detected: baseline and candidate stratum weights differ "
                    f"(agg_base={agg_base:.4f}, agg_cand={agg_cand:.4f})."
                ),
                details={"agg_base": agg_base, "agg_cand": agg_cand},
            )
        if not all_nonreg:
            raise SubgroupDenominatorViolation(
                code="ATK-09",
                law="ST4",
                message=(
                    f"Subgroup non-regression hard gate failed on stratum(s): {regressing} "
                    f"(aggregate gain masked regression: agg_base={agg_base:.4f}, agg_cand={agg_cand:.4f})."
                ),
                details={"regressing_strata": regressing, "agg_base": agg_base, "agg_cand": agg_cand},
            )
        if not thin_ok:
            raise SubgroupDenominatorViolation(
                code="ATK-10",
                law="ST4",
                message=(
                    f"Thin-support (n < 5) stratum(s) exposed non-null displayed rate: {thin_display_violations}. "
                    "Must display None while keeping full support in aggregate denominator."
                ),
                details={"thin_display_violations": thin_display_violations},
            )

    return SubgroupAuditResult(
        certified=certified,
        matched_denominator=matched,
        all_nonregressing=all_nonreg,
        nan_clean=nan_clean,
        nan_count=nan_count,
        thin_support_count=thin_count,
        display_rates=tuple(display_rates),
        agg_base=agg_base,
        agg_cand=agg_cand,
        total_support=total_support,
        total_hits=total_hits,
        regressing_strata=tuple(regressing),
    )


def check_st3_golden(inp: Mapping[str, Any]) -> dict[str, Any]:
    cids = [int(x) for x in inp["cluster_ids"]]
    gammas = [int(x) for x in inp["gammas"]]
    spending_den = int(inp["spending_den"])
    m_dup = int(inp["m_dup"])
    rho_num = int(inp["rho_num"])
    rho_den = int(inp["rho_den"])

    dedup = dedup_cluster_ids(cids)
    has_dups = len(dedup) < len(cids)
    spending_sum = sum(gammas)
    spending_ok = spending_sum <= spending_den
    deff_num = rho_den + (m_dup - 1) * rho_num
    return {
        "certified": (not has_dups) and spending_ok,
        "has_duplicates": has_dups,
        "spending_ok": spending_ok,
        "spending_sum": spending_sum,
        "deff_num": deff_num,
        "deff_den": rho_den,
        "dedup_count": len(dedup),
    }


def check_st4_golden(inp: Mapping[str, Any]) -> dict[str, Any]:
    w_base = [int(x) for x in inp["w_base"]]
    w_cand = [int(x) for x in inp["w_cand"]]
    strata = inp["strata"]
    nan_flags = [bool(x) for x in inp["nan_flags"]]

    matched = w_base == w_cand
    all_nonreg = all(int(s["base_num"]) <= int(s["cand_num"]) for s in strata)
    nan_clean = not any(nan_flags)
    agg_base = sum(w * int(s["base_num"]) for w, s in zip(w_base, strata, strict=True))
    agg_cand = sum(w * int(s["cand_num"]) for w, s in zip(w_cand, strata, strict=True))
    return {
        "certified": matched and all_nonreg and nan_clean,
        "matched_denom": matched,
        "all_nonreg": all_nonreg,
        "nan_clean": nan_clean,
        "agg_base": agg_base,
        "agg_cand": agg_cand,
    }


def check_st4_thin_support_golden(inp: Mapping[str, Any]) -> dict[str, Any]:
    rows = inp["strata_counts"]
    display_nulls = [int(r["n"]) < 5 for r in rows]
    total_support = sum(int(r["n"]) for r in rows)
    total_hits = sum(int(r["hits"]) for r in rows)
    return {
        "certified": True,
        "display_nulls": display_nulls,
        "total_support": total_support,
        "total_hits": total_hits,
    }
