#ifndef STATCERT_AVX512_H
#define STATCERT_AVX512_H

#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#  if defined(STATCERT_BUILDING_DLL)
#    define SC_API __declspec(dllexport)
#  else
#    define SC_API __declspec(dllimport)
#  endif
#else
#  define SC_API __attribute__((visibility("default")))
#endif

/* Scoped zero-FMA header pragmas for 0.0-ULP cross-ISA bit parity. */
#if defined(_MSC_VER) && !defined(__clang__)
#  pragma float_control(precise, on, push)
#  pragma fp_contract(off)
#elif defined(__clang__)
#  pragma float_control(precise, on, push)
#  pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#  pragma GCC push_options
#  pragma GCC optimize("fp-contract=off")
#endif

#ifdef __cplusplus
extern "C" {
#endif

/** Returns 1 if host CPU + OS XSAVE support AVX-512F, else 0 (cached once). */
SC_API int32_t sc_has_avx512f(void);

/**
 * Deterministic SplitMix64 paired cluster-bootstrap (AVX-512F 8-way batched or scalar).
 * Returns 0 on success, -1 on invalid args, -2 on non-finite (NaN/Inf) contamination.
 */
SC_API int32_t sc_paired_cluster_bootstrap_avx512(
    int32_t n_rows,
    const int64_t* cluster_ids,
    const double* base_vals,
    const double* cand_vals,
    int32_t n_boot,
    uint64_t seed,
    int32_t force_scalar,
    double* out_mean_delta,
    double* out_ci_low,
    double* out_ci_high,
    int32_t* out_unique_clusters,
    int32_t* out_duplicate_rows,
    int32_t* out_nan_count,
    double* out_boot_means
);

/**
 * Vectorized batched Grid-Bet / Ville anytime-valid e-value trajectory & e-LOND check.
 * `e_factors` has layout [n_arms * n_steps] (arm-major, or single arm when n_arms == 1).
 * `gammas` has length `n_arms` (spending weights summing <= 1.0).
 * Rejects running-max substitution (`used_running_max != 0`) and any NaN/Inf/negative factor.
 * Returns 0 on completion, -1 on invalid args.
 */
SC_API int32_t sc_eval_ville_elond_trajectory_avx512(
    int32_t n_arms,
    int32_t n_steps,
    const double* e_factors,
    const double* gammas,
    double alpha,
    int32_t used_running_max,
    int32_t force_scalar,
    double* out_final_wealth_per_arm,
    double* out_max_wealth_per_arm,
    double* out_gamma_sum,
    int32_t* out_any_rejected_live,
    int32_t* out_nan_count,
    int32_t* out_protocol_valid
);

/**
 * Vectorized matched-denominator subgroup non-regression hard gate, thin-support (n < 5)
 * flagger, NaN scanner, and cluster-ID duplicate DEFF detector.
 * Returns 0 on completion, -1 on invalid args.
 */
SC_API int32_t sc_audit_subgroup_and_clusters_avx512(
    int32_t n_strata,
    const double* w_base,
    const double* w_cand,
    const double* base_scores,
    const double* cand_scores,
    const int32_t* stratum_counts,
    int32_t n_cluster_rows,
    const int64_t* cluster_ids,
    double rho_icc,
    int32_t force_scalar,
    int32_t* out_matched_denom,
    int32_t* out_all_nonreg,
    int32_t* out_nan_count,
    int32_t* out_thin_support_count,
    double* out_agg_base,
    double* out_agg_cand,
    int32_t* out_has_dup_clusters,
    int32_t* out_unique_clusters,
    int32_t* out_max_cluster_mult,
    double* out_deff_upper
);

/** Deterministic FIPS 180-4 SHA-256 hex digest (out_hex_65 must hold >= 65 bytes). */
SC_API int32_t sc_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char* out_hex_65
);

/* Exact integer golden-vector C-ABI checkers for 3-way Lean <-> Python <-> C++20 parity. */

/** ST1: action codes: 0=trainOn(train/dev), 1=trainOn(blind), 2=tuneOn(train/dev), 3=tuneOn(blind), 4=evalBlindHoldout. */
SC_API int32_t sc_golden_check_st1(
    int32_t n_actions,
    const int32_t* action_codes,
    int32_t claimed_tier_rank,
    int32_t n_premises,
    const int32_t* premise_ranks,
    int32_t* out_uses,
    int32_t* out_budget,
    int32_t* out_train_taint,
    int32_t* out_holdout_ok,
    int32_t* out_tier_ok
);

/** ST2: exact integer live Ville trajectory check (rejects running-max). */
SC_API int32_t sc_golden_check_st2_ville(
    uint64_t live_wealth,
    uint64_t scale,
    uint64_t alpha_num,
    uint64_t alpha_den,
    int32_t used_running_max
);

/** ST2: exact 2-look FWER check (`twoLookFwerNum = aD^2 - (aD - aN)^2`). */
SC_API int32_t sc_golden_check_st2_two_look(
    uint64_t alpha_num,
    uint64_t alpha_den,
    uint64_t* out_fwer_num,
    uint64_t* out_fwer_den
);

/** ST3: exact integer cluster dedup + alpha-spending + DEFF numerator check. */
SC_API int32_t sc_golden_check_st3(
    int32_t n_ids,
    const int64_t* cluster_ids,
    int32_t n_gammas,
    const uint64_t* gammas,
    uint64_t spending_den,
    uint64_t m_dup,
    uint64_t rho_num,
    uint64_t rho_den,
    int32_t* out_has_dup,
    int32_t* out_spending_ok,
    uint64_t* out_spending_sum,
    uint64_t* out_deff_num,
    int32_t* out_dedup_count
);

/** ST4: exact integer matched-denominator subgroup & NaN check. */
SC_API int32_t sc_golden_check_st4(
    int32_t n_w_base,
    const uint64_t* w_base,
    int32_t n_w_cand,
    const uint64_t* w_cand,
    int32_t n_strata,
    const uint64_t* base_nums,
    const uint64_t* cand_nums,
    int32_t n_nan_flags,
    const int32_t* nan_flags,
    int32_t* out_matched_denom,
    int32_t* out_all_nonreg,
    int32_t* out_nan_clean,
    uint64_t* out_agg_base,
    uint64_t* out_agg_cand
);

/** ST5: exact datamarked provenance non-interference check (role: 0=trusted, 1=excluded, 2=untrusted). */
SC_API int32_t sc_golden_check_st5(
    int32_t n_spans,
    const int64_t* span_ids,
    const int32_t* roles,
    const int32_t* supports_claim,
    const int32_t* has_exclude_dir,
    int32_t* out_verified_verdict,
    int32_t* out_naive_verdict,
    int32_t* out_cited_count,
    int64_t* out_cited_ids
);

#ifdef __cplusplus
}
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#  pragma float_control(pop)
#elif defined(__clang__)
#  pragma float_control(pop)
#elif defined(__GNUC__)
#  pragma GCC pop_options
#endif

#endif /* STATCERT_AVX512_H */
