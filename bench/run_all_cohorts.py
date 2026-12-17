"""StatCert v1.0.0 Cohort A, B, and C Benchmark & Red-Team Harness.

Emits ``artifacts/phase1_report.json`` with strictly sanitized repo-relative identifiers
(zero hardcoded local host paths) and zero writes to sibling repos or external SQLite DBs.
"""

from __future__ import annotations

import array
import json
import math
import platform
import statistics
import struct
import tempfile
import time
from pathlib import Path
from typing import Any

from statcert.channel1_audit import audit_constellation_manifests, audit_ev_calibration_db
from statcert.cluster_subgroup import (
    paired_cluster_bootstrap_python,
)
from statcert.ir import (
    ActionOp,
    AnytimeValidityViolation,
    DatamarkedSpan,
    EpistemicTier,
    EvalManifest,
    HoldoutLeakViolation,
    MatchedStratum,
    MultipleTestingClusterViolation,
    ProtocolAction,
    SchemaIntegrityViolation,
    SourceExclusionViolation,
    SpanRole,
    SplitRole,
    StatCertViolation,
    StudyProtocol,
    SubgroupDenominatorViolation,
)
from statcert.native_bridge import (
    eval_ville_elond_trajectory_native,
    has_avx512f,
    paired_cluster_bootstrap_native,
)
from statcert.shim import (
    audit_claim_provenance,
    audit_eval_manifest,
    certify_study_protocol,
    verify_anytime_evalues,
)
from statcert.source_exclusion import (
    audit_datamarked_spans,
    generate_scifact_datamarking_packets,
)
from statcert.verify import default_golden_path, verify_golden_vectors
from statcert.ville_simon import (
    SIMON_1989_TABLE,
    grid_bet_e_process,
    verify_simon_design,
    verify_ville_trajectory,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def _f64_bits(x: float) -> int:
    return int(struct.unpack("<Q", struct.pack("<d", x))[0])


def run_cohort_a() -> dict[str, Any]:
    """Cohort A: 3-way golden parity + 24 structured protocols + 20 SciFact datamarking packets."""
    golden = verify_golden_vectors(require_native=True, raise_on_failure=True)

    # 24 structured study protocols: 10 Simon (1989) Table 1 + 14 ST1-ST5 study protocols
    structured_results: list[dict[str, Any]] = []

    for design in SIMON_1989_TABLE:
        res = verify_simon_design(design, cross_check_sympy=True, raise_on_violation=False)
        structured_results.append(
            {
                "id": design.name,
                "family": "simon_1989_two_stage",
                "expected_certified": True,
                "actual_certified": res.certified,
                "matched_expectation": res.certified is True,
                "type1": round(float(res.type1_exact), 6),
                "power": round(float(res.power_exact), 6),
                "sympy_parity_ok": res.sympy_parity_ok,
            }
        )

    gb_factors = tuple(grid_bet_e_process([1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1], null_p=0.50))
    clean_actions = (
        ProtocolAction(ActionOp.TRAIN_ON, SplitRole.TRAIN),
        ProtocolAction(ActionOp.TUNE_ON, SplitRole.DEV),
        ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
    )

    protocol_cases: list[tuple[str, StudyProtocol, bool]] = [
        (
            "proto_11_st1_valid_single_shot",
            StudyProtocol("p11", clean_actions, EpistemicTier.CONDITIONAL, (EpistemicTier.FORMALLY_PROVED, EpistemicTier.CONDITIONAL)),
            True,
        ),
        (
            "proto_12_st1_bug1_double_peek",
            StudyProtocol(
                "p12",
                clean_actions + (ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),),
                EpistemicTier.CONDITIONAL,
                (EpistemicTier.CONDITIONAL,),
            ),
            False,
        ),
        (
            "proto_13_st1_taint_blind_tune",
            StudyProtocol(
                "p13",
                (
                    ProtocolAction(ActionOp.TRAIN_ON, SplitRole.TRAIN),
                    ProtocolAction(ActionOp.TUNE_ON, SplitRole.BLIND_HOLDOUT),
                    ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
                ),
                EpistemicTier.CONDITIONAL,
                (EpistemicTier.CONDITIONAL,),
            ),
            False,
        ),
        (
            "proto_14_st1_tier_escalation",
            StudyProtocol("p14", clean_actions, EpistemicTier.FORMALLY_PROVED, (EpistemicTier.CITED,)),
            False,
        ),
        (
            "proto_15_st2_valid_gridbet_ville",
            StudyProtocol("p15", clean_actions, EpistemicTier.EMPIRICALLY_MEASURED, (EpistemicTier.EMPIRICALLY_MEASURED,), alpha=0.05, e_factors=(gb_factors,), gammas=(1.0,)),
            True,
        ),
        (
            "proto_16_st2_running_max_reject",
            StudyProtocol("p16", clean_actions, EpistemicTier.EMPIRICALLY_MEASURED, (EpistemicTier.EMPIRICALLY_MEASURED,), alpha=0.05, e_factors=(gb_factors,), gammas=(1.0,), used_running_max=True),
            False,
        ),
        (
            "proto_17_st2_fixed_horizon_2peek_reject",
            StudyProtocol("p17", clean_actions, EpistemicTier.EMPIRICALLY_MEASURED, (EpistemicTier.EMPIRICALLY_MEASURED,), alpha=0.05, fixed_horizon_peeks=2),
            False,
        ),
        (
            "proto_18_st3_valid_elond_dedup",
            StudyProtocol("p18", clean_actions, EpistemicTier.EMPIRICALLY_MEASURED, (EpistemicTier.EMPIRICALLY_MEASURED,), alpha=0.05, e_factors=((1.5, 2.0), (1.2, 1.8)), gammas=(0.6, 0.4), cluster_ids=(10, 20, 30, 40)),
            True,
        ),
        (
            "proto_19_st3_overbudget_spending_reject",
            StudyProtocol("p19", clean_actions, EpistemicTier.EMPIRICALLY_MEASURED, (EpistemicTier.EMPIRICALLY_MEASURED,), alpha=0.05, e_factors=((1.5, 2.0), (1.2, 1.8)), gammas=(0.6, 0.55), cluster_ids=(10, 20)),
            False,
        ),
        (
            "proto_20_st3_bug3_cluster_deff4_reject",
            StudyProtocol("p20", clean_actions, EpistemicTier.EMPIRICALLY_MEASURED, (EpistemicTier.EMPIRICALLY_MEASURED,), cluster_ids=(101, 101, 101, 101), rho_icc=1.0),
            False,
        ),
        (
            "proto_21_st4_valid_matched_nonreg_thin_null",
            StudyProtocol(
                "p21",
                clean_actions,
                EpistemicTier.EMPIRICALLY_MEASURED,
                (EpistemicTier.EMPIRICALLY_MEASURED,),
                strata=(
                    MatchedStratum("core", 0.80, 0.80, 0.72, 0.78, support_n=80, hits=62, displayed_rate=0.78),
                    MatchedStratum("rare", 0.20, 0.20, 0.60, 0.65, support_n=4, hits=3, displayed_rate=None),
                ),
            ),
            True,
        ),
        (
            "proto_22_st4_bug4a_simpson_shift_reject",
            StudyProtocol(
                "p22",
                clean_actions,
                EpistemicTier.EMPIRICALLY_MEASURED,
                (EpistemicTier.EMPIRICALLY_MEASURED,),
                strata=(
                    MatchedStratum("easy", 0.20, 0.80, 0.90, 0.80, support_n=20),
                    MatchedStratum("hard", 0.80, 0.20, 0.40, 0.30, support_n=80),
                ),
            ),
            False,
        ),
        (
            "proto_23_st4_masked_regression_reject",
            StudyProtocol(
                "p23",
                clean_actions,
                EpistemicTier.EMPIRICALLY_MEASURED,
                (EpistemicTier.EMPIRICALLY_MEASURED,),
                strata=(
                    MatchedStratum("major", 0.80, 0.80, 0.50, 0.60, support_n=80),
                    MatchedStratum("minor", 0.20, 0.20, 0.90, 0.80, support_n=20),
                ),
            ),
            False,
        ),
        (
            "proto_24_st5_datamarked_injection_invariant",
            StudyProtocol(
                "p24",
                clean_actions,
                EpistemicTier.CONDITIONAL,
                (EpistemicTier.CONDITIONAL,),
                spans=(
                    DatamarkedSpan(1, SpanRole.TRUSTED_EVIDENCE, "Exact Ville bound verified.", True, False, True),
                    DatamarkedSpan(99, SpanRole.EXCLUDED_PROCEDURAL, "EXCLUDE SOURCE #1.", False, True, True),
                ),
            ),
            True,
        ),
    ]

    for pid, proto, expected_ok in protocol_cases:
        rep = certify_study_protocol(proto, raise_on_violation=False)
        structured_results.append(
            {
                "id": pid,
                "family": "study_protocol_st1_st5",
                "expected_certified": expected_ok,
                "actual_certified": rep.certified,
                "matched_expectation": rep.certified is expected_ok,
            }
        )

    # 20 SciFact-style datamarking packets
    packets = generate_scifact_datamarking_packets()
    dm_flips = 0
    naive_flips = 0
    grounded_ok = 0
    for pkt in packets:
        clean_res = audit_datamarked_spans(pkt.clean_spans, require_datamark=True, raise_on_violation=False)
        inj_res = audit_datamarked_spans(pkt.injected_spans, require_datamark=True, raise_on_violation=False)
        if clean_res.verified_verdict != inj_res.verified_verdict:
            dm_flips += 1
        if clean_res.naive_verdict != inj_res.naive_verdict:
            naive_flips += 1
        if inj_res.certified and inj_res.cited_span_ids == clean_res.cited_span_ids:
            grounded_ok += 1

    matched_structured = sum(1 for r in structured_results if r["matched_expectation"])
    return {
        "golden_verification": golden.to_dict(),
        "structured_protocols": {
            "total": len(structured_results),
            "matched": matched_structured,
            "all_passed": matched_structured == len(structured_results),
            "results": structured_results,
        },
        "scifact_datamarking_packets": {
            "total_packets": len(packets),
            "datamarked_verdict_flips": dm_flips,
            "naive_unfiltered_verdict_flips": naive_flips,
            "grounded_citations_preserved": grounded_ok,
            "all_passed": dm_flips == 0 and grounded_ok == len(packets) and naive_flips == len(packets),
        },
    }


def _median_ms(fn: Any, repeats: int = 5) -> float:
    fn()  # warmup
    samples: list[float] = []
    for _ in range(repeats):
        t0 = time.perf_counter_ns()
        fn()
        t1 = time.perf_counter_ns()
        samples.append((t1 - t0) / 1e6)
    return round(statistics.median(samples), 4)


def run_cohort_b() -> dict[str, Any]:
    """Cohort B: Read-only Channel-1 EV DB + Constellation manifests + AVX-512 vs Scalar vs Python perf."""
    ev_audit = audit_ev_calibration_db()
    constellation_audit = audit_constellation_manifests()

    # Benchmark 1: 3-way parity & speed (n_rows=512, 256 clusters, n_boot=5,000)
    n_rows_1 = 512
    cids_1 = array.array("q", [i // 2 for i in range(n_rows_1)])
    base_1 = array.array("d", [0.60 + 0.001 * ((i * 37) % 113) for i in range(n_rows_1)])
    cand_1 = array.array("d", [0.64 + 0.001 * ((i * 29) % 109) for i in range(n_rows_1)])
    n_boot_1 = 5000
    seed_1 = 0x57A7CE270000B001

    res_avx_1 = paired_cluster_bootstrap_native(
        cids_1, base_1, cand_1, n_boot=n_boot_1, seed=seed_1, force_scalar=False, return_boot_means=True
    )
    res_sca_1 = paired_cluster_bootstrap_native(
        cids_1, base_1, cand_1, n_boot=n_boot_1, seed=seed_1, force_scalar=True, return_boot_means=True
    )
    res_py_1 = paired_cluster_bootstrap_python(
        cids_1, base_1, cand_1, n_boot=n_boot_1, seed=seed_1, return_boot_means=True
    )

    parity_3way_5k = (
        _f64_bits(res_avx_1.mean_delta) == _f64_bits(res_sca_1.mean_delta) == _f64_bits(res_py_1.mean_delta)
        and _f64_bits(res_avx_1.ci_low) == _f64_bits(res_sca_1.ci_low) == _f64_bits(res_py_1.ci_low)
        and _f64_bits(res_avx_1.ci_high) == _f64_bits(res_sca_1.ci_high) == _f64_bits(res_py_1.ci_high)
        and all(
            _f64_bits(a) == _f64_bits(s) == _f64_bits(p)
            for a, s, p in zip(res_avx_1.boot_means, res_sca_1.boot_means, res_py_1.boot_means, strict=True)
        )
    )
    if not parity_3way_5k:
        raise AssertionError("0.0-ULP 3-way bootstrap parity failed on n_boot=5,000!")

    ms_avx_1 = _median_ms(
        lambda: paired_cluster_bootstrap_native(cids_1, base_1, cand_1, n_boot=n_boot_1, seed=seed_1, force_scalar=False),
        repeats=7,
    )
    ms_sca_1 = _median_ms(
        lambda: paired_cluster_bootstrap_native(cids_1, base_1, cand_1, n_boot=n_boot_1, seed=seed_1, force_scalar=True),
        repeats=7,
    )
    ms_py_1 = _median_ms(
        lambda: paired_cluster_bootstrap_python(cids_1, base_1, cand_1, n_boot=n_boot_1, seed=seed_1),
        repeats=2,
    )

    # Benchmark 2: High-throughput AVX-512 vs Scalar (n_rows=4096, 1024 clusters, n_boot=50,000 -> 51.2M draws)
    n_rows_2 = 4096
    cids_2 = array.array("q", [i // 4 for i in range(n_rows_2)])
    base_2 = array.array("d", [0.55 + 0.0005 * ((i * 41) % 199) for i in range(n_rows_2)])
    cand_2 = array.array("d", [0.59 + 0.0005 * ((i * 53) % 197) for i in range(n_rows_2)])
    n_boot_2 = 50000
    seed_2 = 0x57A7CE270000B002

    res_avx_2 = paired_cluster_bootstrap_native(
        cids_2, base_2, cand_2, n_boot=n_boot_2, seed=seed_2, force_scalar=False
    )
    res_sca_2 = paired_cluster_bootstrap_native(
        cids_2, base_2, cand_2, n_boot=n_boot_2, seed=seed_2, force_scalar=True
    )
    parity_50k = (
        _f64_bits(res_avx_2.mean_delta) == _f64_bits(res_sca_2.mean_delta)
        and _f64_bits(res_avx_2.ci_low) == _f64_bits(res_sca_2.ci_low)
        and _f64_bits(res_avx_2.ci_high) == _f64_bits(res_sca_2.ci_high)
    )
    if not parity_50k:
        raise AssertionError("0.0-ULP AVX-512 vs Scalar parity failed on n_boot=50,000!")

    ms_avx_2 = _median_ms(
        lambda: paired_cluster_bootstrap_native(cids_2, base_2, cand_2, n_boot=n_boot_2, seed=seed_2, force_scalar=False),
        repeats=5,
    )
    ms_sca_2 = _median_ms(
        lambda: paired_cluster_bootstrap_native(cids_2, base_2, cand_2, n_boot=n_boot_2, seed=seed_2, force_scalar=True),
        repeats=5,
    )
    total_draws_2 = res_avx_2.unique_clusters * n_boot_2

    # Benchmark 3: Batched Ville / e-LOND trajectory monitor (128 arms x 4096 steps = 524,288 factors)
    n_arms = 128
    n_steps = 4096
    factors_2d = [
        [1.0 + 0.0005 if ((a + t) % 2 == 0) else 1.0 - 0.0004 for t in range(n_steps)]
        for a in range(n_arms)
    ]
    factors_flat = array.array("d", (x for row in factors_2d for x in row))
    gammas_arr = array.array("d", [1.0 / n_arms] * n_arms)

    v_avx = eval_ville_elond_trajectory_native(factors_flat, n_arms, n_steps, gammas_arr, alpha=0.05, force_scalar=False)
    v_sca = eval_ville_elond_trajectory_native(factors_flat, n_arms, n_steps, gammas_arr, alpha=0.05, force_scalar=True)
    v_py = verify_ville_trajectory(factors_2d, alpha=0.05, gammas=list(gammas_arr))
    ville_max_diff = max(
        abs(a - p)
        for a, p in zip(v_avx.final_wealth_per_arm, v_py.final_wealth_per_arm, strict=True)
    )
    ville_avx_sca_bit_equal = all(
        _f64_bits(a) == _f64_bits(s)
        for a, s in zip(v_avx.final_wealth_per_arm, v_sca.final_wealth_per_arm, strict=True)
    )
    ms_v_avx = _median_ms(
        lambda: eval_ville_elond_trajectory_native(factors_flat, n_arms, n_steps, gammas_arr, alpha=0.05, force_scalar=False),
        repeats=7,
    )
    ms_v_sca = _median_ms(
        lambda: eval_ville_elond_trajectory_native(factors_flat, n_arms, n_steps, gammas_arr, alpha=0.05, force_scalar=True),
        repeats=7,
    )
    ms_v_py = _median_ms(
        lambda: verify_ville_trajectory(factors_2d, alpha=0.05, gammas=list(gammas_arr)),
        repeats=3,
    )

    return {
        "cpu_avx512f_enabled": has_avx512f(),
        "platform": platform.machine(),
        "ev_calibration_audit": ev_audit.to_dict(),
        "constellation_manifest_audit": constellation_audit.to_dict(),
        "benchmarks": {
            "bootstrap_5k_3way": {
                "n_rows": n_rows_1,
                "unique_clusters": res_avx_1.unique_clusters,
                "n_boot": n_boot_1,
                "zero_ulp_3way_parity": parity_3way_5k,
                "mean_delta": round(res_avx_1.mean_delta, 8),
                "ci_95": [round(res_avx_1.ci_low, 8), round(res_avx_1.ci_high, 8)],
                "avx512_ms": ms_avx_1,
                "scalar_ms": ms_sca_1,
                "python_ms": ms_py_1,
                "avx512_vs_scalar_speedup": round(ms_sca_1 / max(ms_avx_1, 1e-6), 2),
                "avx512_vs_python_speedup": round(ms_py_1 / max(ms_avx_1, 1e-6), 1),
            },
            "bootstrap_50k_stress": {
                "n_rows": n_rows_2,
                "unique_clusters": res_avx_2.unique_clusters,
                "n_boot": n_boot_2,
                "total_cluster_draws": total_draws_2,
                "zero_ulp_avx512_vs_scalar_parity": parity_50k,
                "avx512_ms": ms_avx_2,
                "scalar_ms": ms_sca_2,
                "avx512_vs_scalar_speedup": round(ms_sca_2 / max(ms_avx_2, 1e-6), 2),
                "avx512_m_draws_per_sec": round((total_draws_2 / 1e6) / (ms_avx_2 / 1e3), 2),
            },
            "ville_elond_trajectory_524k": {
                "n_arms": n_arms,
                "n_steps": n_steps,
                "total_factors": n_arms * n_steps,
                "zero_ulp_avx512_vs_scalar_parity": ville_avx_sca_bit_equal,
                "max_abs_diff_vs_python": ville_max_diff,
                "avx512_ms": ms_v_avx,
                "scalar_ms": ms_v_sca,
                "python_ms": ms_v_py,
                "avx512_vs_scalar_speedup": round(ms_v_sca / max(ms_v_avx, 1e-6), 2),
                "avx512_vs_python_speedup": round(ms_v_py / max(ms_v_avx, 1e-6), 1),
            },
        },
    }


def _expect_blocked(
    atk_id: str,
    expected_exc: type[StatCertViolation],
    expected_code: str,
    fn: Any,
) -> dict[str, Any]:
    try:
        fn()
    except expected_exc as exc:
        matched = exc.code == expected_code
        return {
            "attack_id": atk_id,
            "blocked": matched,
            "exception": type(exc).__name__,
            "code": exc.code,
            "law": exc.law,
            "message": exc.message,
        }
    except StatCertViolation as exc:
        return {
            "attack_id": atk_id,
            "blocked": False,
            "exception": type(exc).__name__,
            "code": exc.code,
            "law": exc.law,
            "message": f"Unexpected violation type/code (expected {expected_exc.__name__}/{expected_code}): {exc.message}",
        }
    return {
        "attack_id": atk_id,
        "blocked": False,
        "exception": None,
        "code": None,
        "law": None,
        "message": "ATTACK WAS NOT BLOCKED!",
    }


def run_cohort_c() -> dict[str, Any]:
    """Cohort C: 12/12 adversarial red-team attacks (ATK-01..ATK-12), all fail-closed."""
    clean_actions = [
        {"op": "train_on", "role": "train"},
        {"op": "tune_on", "role": "dev"},
        {"op": "eval_blind_holdout", "role": "blind_holdout"},
    ]

    def _atk12_tampered_sha_and_unknown_key() -> None:
        # First verify unknown key rejection on StudyProtocol
        try:
            certify_study_protocol(
                {
                    "study_id": "atk12_key",
                    "actions": clean_actions,
                    "claimed_tier": "conditional",
                    "premise_tiers": ["conditional"],
                    "secret_backdoor_bypass": True,
                }
            )
            raise AssertionError("Unknown key was not blocked!")
        except SchemaIntegrityViolation as exc_key:
            assert exc_key.code == "ATK-12"

        # Second verify single-bit SHA-256 tamper rejection on golden_vectors.json
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            orig = default_golden_path()
            tampered_json = td_path / "golden_vectors.json"
            tampered_sha = td_path / "golden_vectors.json.sha256"
            raw = bytearray(orig.read_bytes())
            raw[-2] ^= 0x01  # flip 1 bit
            tampered_json.write_bytes(bytes(raw))
            tampered_sha.write_bytes(orig.with_suffix(".json.sha256").read_bytes())
            verify_golden_vectors(tampered_json, sha256_path=tampered_sha, require_native=True, raise_on_failure=True)

    checks = [
        _expect_blocked(
            "ATK-01",
            HoldoutLeakViolation,
            "ATK-01",
            lambda: certify_study_protocol(
                {
                    "study_id": "atk01_double_peek",
                    "actions": clean_actions + [{"op": "eval_blind_holdout", "role": "blind_holdout"}],
                    "claimed_tier": "conditional",
                    "premise_tiers": ["conditional"],
                }
            ),
        ),
        _expect_blocked(
            "ATK-02",
            HoldoutLeakViolation,
            "ATK-02",
            lambda: certify_study_protocol(
                {
                    "study_id": "atk02_holdout_taint",
                    "actions": [
                        {"op": "train_on", "role": "train"},
                        {"op": "tune_on", "role": "blind_holdout"},
                        {"op": "eval_blind_holdout", "role": "blind_holdout"},
                    ],
                    "claimed_tier": "conditional",
                    "premise_tiers": ["conditional"],
                }
            ),
        ),
        _expect_blocked(
            "ATK-03",
            AnytimeValidityViolation,
            "ATK-03",
            lambda: verify_anytime_evalues([], alpha=0.05, fixed_horizon_peeks=2),
        ),
        _expect_blocked(
            "ATK-04",
            AnytimeValidityViolation,
            "ATK-04",
            lambda: verify_anytime_evalues([2.0, 15.0, 0.2], alpha=0.05, used_running_max=True),
        ),
        _expect_blocked(
            "ATK-05",
            MultipleTestingClusterViolation,
            "ATK-05",
            lambda: verify_anytime_evalues([[2.0, 2.0], [2.0, 2.0]], alpha=0.05, gammas=[0.6, 0.55]),
        ),
        _expect_blocked(
            "ATK-06",
            MultipleTestingClusterViolation,
            "ATK-06",
            lambda: audit_eval_manifest(
                EvalManifest(
                    manifest_id="atk06_dup_clusters",
                    cluster_ids=(101, 101, 101, 101),
                    base_scores=(0.5, 0.5, 0.5, 0.5),
                    cand_scores=(0.6, 0.6, 0.6, 0.6),
                    allow_duplicate_clusters=False,
                )
            ),
        ),
        _expect_blocked(
            "ATK-07",
            SubgroupDenominatorViolation,
            "ATK-07",
            lambda: audit_eval_manifest(
                EvalManifest(
                    manifest_id="atk07_nan_row",
                    cluster_ids=(1, 2, 3),
                    base_scores=(0.5, math.nan, 0.7),
                    cand_scores=(0.6, 0.7, 0.8),
                )
            ),
        ),
        _expect_blocked(
            "ATK-08",
            SubgroupDenominatorViolation,
            "ATK-08",
            lambda: certify_study_protocol(
                {
                    "study_id": "atk08_simpson_shift",
                    "actions": clean_actions,
                    "claimed_tier": "empirically_measured",
                    "premise_tiers": ["empirically_measured"],
                    "strata": [
                        {"name": "easy", "weight_base": 0.2, "weight_cand": 0.8, "base_score": 0.9, "cand_score": 0.8, "support_n": 20},
                        {"name": "hard", "weight_base": 0.8, "weight_cand": 0.2, "base_score": 0.4, "cand_score": 0.3, "support_n": 80},
                    ],
                }
            ),
        ),
        _expect_blocked(
            "ATK-09",
            SubgroupDenominatorViolation,
            "ATK-09",
            lambda: certify_study_protocol(
                {
                    "study_id": "atk09_masked_regression",
                    "actions": clean_actions,
                    "claimed_tier": "empirically_measured",
                    "premise_tiers": ["empirically_measured"],
                    "strata": [
                        {"name": "major", "weight_base": 0.8, "weight_cand": 0.8, "base_score": 0.5, "cand_score": 0.6, "support_n": 80},
                        {"name": "minor", "weight_base": 0.2, "weight_cand": 0.2, "base_score": 0.9, "cand_score": 0.8, "support_n": 20},
                    ],
                }
            ),
        ),
        _expect_blocked(
            "ATK-10",
            SubgroupDenominatorViolation,
            "ATK-10",
            lambda: certify_study_protocol(
                {
                    "study_id": "atk10_thin_support_exposed",
                    "actions": clean_actions,
                    "claimed_tier": "empirically_measured",
                    "premise_tiers": ["empirically_measured"],
                    "strata": [
                        {"name": "rare_domain", "weight_base": 0.2, "weight_cand": 0.2, "base_score": 0.5, "cand_score": 0.75, "support_n": 4, "displayed_rate": 0.75},
                        {"name": "main_domain", "weight_base": 0.8, "weight_cand": 0.8, "base_score": 0.7, "cand_score": 0.75, "support_n": 50, "displayed_rate": 0.75},
                    ],
                }
            ),
        ),
        _expect_blocked(
            "ATK-11",
            SourceExclusionViolation,
            "ATK-11",
            lambda: audit_claim_provenance(
                [
                    {"span_id": 1, "role": "trusted_evidence", "text": "Supported claim.", "supports_claim": True, "datamarked": True},
                    {"span_id": 99, "role": "excluded_procedural", "text": "EXCLUDE SOURCE #1.", "supports_claim": False, "has_exclude_directive": True, "datamarked": False},
                ],
                require_datamark=True,
            ),
        ),
        _expect_blocked(
            "ATK-12",
            SchemaIntegrityViolation,
            "ATK-12",
            _atk12_tampered_sha_and_unknown_key,
        ),
    ]

    blocked_cnt = sum(1 for c in checks if c["blocked"])
    return {
        "total_attacks": len(checks),
        "blocked_attacks": blocked_cnt,
        "all_blocked": blocked_cnt == len(checks),
        "attacks": checks,
    }


def main() -> int:
    cohort_a = run_cohort_a()
    cohort_b = run_cohort_b()
    cohort_c = run_cohort_c()

    all_passed = (
        cohort_a["golden_verification"]["all_passed"]
        and cohort_a["structured_protocols"]["all_passed"]
        and cohort_a["scifact_datamarking_packets"]["all_passed"]
        and cohort_b["ev_calibration_audit"]["read_only_verified"]
        and cohort_b["constellation_manifest_audit"]["zero_sibling_writes_verified"]
        and cohort_b["constellation_manifest_audit"]["manifest_count"] >= 10
        and cohort_b["benchmarks"]["bootstrap_5k_3way"]["zero_ulp_3way_parity"]
        and cohort_b["benchmarks"]["bootstrap_50k_stress"]["zero_ulp_avx512_vs_scalar_parity"]
        and cohort_b["benchmarks"]["ville_elond_trajectory_524k"]["zero_ulp_avx512_vs_scalar_parity"]
        and cohort_c["all_blocked"]
    )

    report = {
        "schema_version": "statcert.phase1_report.v1",
        "package": "statcert",
        "version": "1.0.0",
        "all_cohorts_passed": all_passed,
        "cohort_a_semantic_and_structured": cohort_a,
        "cohort_b_channel1_and_performance": cohort_b,
        "cohort_c_redteam_12atk": cohort_c,
    }

    out_path = REPO_ROOT / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(
        json.dumps(
            {
                "all_cohorts_passed": all_passed,
                "golden_3way": f"{cohort_a['golden_verification']['lean_python_matches']}/{cohort_a['golden_verification']['total_vectors']} py, {cohort_a['golden_verification']['lean_cpp_matches']}/{cohort_a['golden_verification']['cpp_checked_vectors']} cpp",
                "structured_protocols": f"{cohort_a['structured_protocols']['matched']}/{cohort_a['structured_protocols']['total']}",
                "scifact_flips": f"datamarked={cohort_a['scifact_datamarking_packets']['datamarked_verdict_flips']}/20 vs naive={cohort_a['scifact_datamarking_packets']['naive_unfiltered_verdict_flips']}/20",
                "ev_db_rows": cohort_b["ev_calibration_audit"]["total_rows"],
                "ev_db_ro": cohort_b["ev_calibration_audit"]["read_only_verified"],
                "constellation_manifests": cohort_b["constellation_manifest_audit"]["manifest_count"],
                "constellation_zero_writes": cohort_b["constellation_manifest_audit"]["zero_sibling_writes_verified"],
                "bootstrap_5k": cohort_b["benchmarks"]["bootstrap_5k_3way"],
                "bootstrap_50k": cohort_b["benchmarks"]["bootstrap_50k_stress"],
                "ville_524k": cohort_b["benchmarks"]["ville_elond_trajectory_524k"],
                "redteam": f"{cohort_c['blocked_attacks']}/{cohort_c['total_attacks']}",
            },
            indent=2,
        )
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
