#define STATCERT_BUILDING_DLL 1
#include "statcert_avx512.h"

#include <algorithm>
#include <cmath>
#include <cstring>
#include <unordered_map>
#include <vector>

#if defined(_MSC_VER)
#  include <intrin.h>
#  include <immintrin.h>
#elif defined(__x86_64__) || defined(__i386__)
#  include <cpuid.h>
#  include <immintrin.h>
#endif

/* Enforce strict zero-FMA deterministic IEEE-754 arithmetic across compilers. */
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

namespace {

/* Cached once to prevent per-call CPUID Zen 5 ROB stalls. */
int32_t detect_avx512f_once() {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_AMD64))
    int regs[4] = {0, 0, 0, 0};
    __cpuid(regs, 0);
    if (regs[0] < 7) return 0;
    __cpuid(regs, 1);
    const bool has_osxsave = (regs[2] & (1 << 27)) != 0;
    if (!has_osxsave) return 0;
    const unsigned long long xcr0 = _xgetbv(0);
    /* Require SSE (bit 1), AVX (bit 2), OPMASK (bit 5), ZMM_Hi256 (bit 6), Hi16_ZMM (bit 7) => 0xE6. */
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) return 0;
    __cpuidex(regs, 7, 0);
    return (regs[1] & (1 << 16)) != 0 ? 1 : 0;
#elif (defined(__GNUC__) || defined(__clang__)) && defined(__x86_64__)
    return __builtin_cpu_supports("avx512f") ? 1 : 0;
#else
    return 0;
#endif
}

inline int32_t cached_has_avx512f() {
    static const int32_t g_has = detect_avx512f_once();
    return g_has;
}

/* SplitMix64 scalar step — exact 64-bit unsigned integer avalanche. */
inline uint64_t splitmix64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

inline uint64_t splitmix64_next(uint64_t& state) {
    state += 0x9e3779b97f4a7c15ULL;
    return splitmix64_mix(state);
}

/* Independent per-replicate seed (avoids shared Weyl-offset stream collision). */
inline uint64_t replicate_seed(uint64_t base_seed, uint64_t rep_idx) {
    const uint64_t h = splitmix64_mix(rep_idx * 0x9e3779b97f4a7c15ULL + 0xbf58476d1ce4e5b9ULL);
    return splitmix64_mix(base_seed ^ h);
}

/* Exact range map using top 32 bits: ((rnd >> 32) * n) >> 32 (division-free, 0-drift). */
inline int32_t map_u64_to_index(uint64_t rnd, uint32_t n) {
    const uint64_t hi = rnd >> 32;
    return static_cast<int32_t>((hi * static_cast<uint64_t>(n)) >> 32);
}

#if defined(__AVX512F__)
/* Pure-AVX-512F 64-bit unsigned multiply (zero AVX-512DQ dependency). */
inline __m512i avx512f_mul_epu64(__m512i a, __m512i b) {
    const __m512i a_hi = _mm512_srli_epi64(a, 32);
    const __m512i b_hi = _mm512_srli_epi64(b, 32);
    const __m512i lo_lo = _mm512_mul_epu32(a, b);
    const __m512i a_hi_b_lo = _mm512_mul_epu32(a_hi, b);
    const __m512i a_lo_b_hi = _mm512_mul_epu32(a, b_hi);
    const __m512i cross = _mm512_slli_epi64(_mm512_add_epi64(a_hi_b_lo, a_lo_b_hi), 32);
    return _mm512_add_epi64(lo_lo, cross);
}

/* 8-lane SplitMix64 step in pure AVX-512F with hoisted constants. */
inline __m512i avx512f_splitmix64_next(
    __m512i& state,
    const __m512i c_inc,
    const __m512i c_m1,
    const __m512i c_m2
) {
    state = _mm512_add_epi64(state, c_inc);
    __m512i z = _mm512_xor_si512(state, _mm512_srli_epi64(state, 30));
    z = avx512f_mul_epu64(z, c_m1);
    z = _mm512_xor_si512(z, _mm512_srli_epi64(z, 27));
    z = avx512f_mul_epu64(z, c_m2);
    return _mm512_xor_si512(z, _mm512_srli_epi64(z, 31));
}

/* Pure AVX-512F 8x8 double in-register transpose (zero AVX-512DQ/VL dependency). */
inline void avx512f_transpose_8x8_pd(
    __m512d& r0, __m512d& r1, __m512d& r2, __m512d& r3,
    __m512d& r4, __m512d& r5, __m512d& r6, __m512d& r7
) {
    const __m512d t0 = _mm512_unpacklo_pd(r0, r1);
    const __m512d t1 = _mm512_unpackhi_pd(r0, r1);
    const __m512d t2 = _mm512_unpacklo_pd(r2, r3);
    const __m512d t3 = _mm512_unpackhi_pd(r2, r3);
    const __m512d t4 = _mm512_unpacklo_pd(r4, r5);
    const __m512d t5 = _mm512_unpackhi_pd(r4, r5);
    const __m512d t6 = _mm512_unpacklo_pd(r6, r7);
    const __m512d t7 = _mm512_unpackhi_pd(r6, r7);

    const __m512d s0 = _mm512_shuffle_f64x2(t0, t2, 0x88);
    const __m512d s1 = _mm512_shuffle_f64x2(t1, t3, 0x88);
    const __m512d s2 = _mm512_shuffle_f64x2(t0, t2, 0xDD);
    const __m512d s3 = _mm512_shuffle_f64x2(t1, t3, 0xDD);
    const __m512d s4 = _mm512_shuffle_f64x2(t4, t6, 0x88);
    const __m512d s5 = _mm512_shuffle_f64x2(t5, t7, 0x88);
    const __m512d s6 = _mm512_shuffle_f64x2(t4, t6, 0xDD);
    const __m512d s7 = _mm512_shuffle_f64x2(t5, t7, 0xDD);

    r0 = _mm512_shuffle_f64x2(s0, s4, 0x88);
    r1 = _mm512_shuffle_f64x2(s1, s5, 0x88);
    r2 = _mm512_shuffle_f64x2(s2, s6, 0x88);
    r3 = _mm512_shuffle_f64x2(s3, s7, 0x88);
    r4 = _mm512_shuffle_f64x2(s0, s4, 0xDD);
    r5 = _mm512_shuffle_f64x2(s1, s5, 0xDD);
    r6 = _mm512_shuffle_f64x2(s2, s6, 0xDD);
    r7 = _mm512_shuffle_f64x2(s3, s7, 0xDD);
}
#endif

/* Honest non-vectorized scalar bootstrap kernel for A/B speedup & 0-ULP parity checks. */
void run_bootstrap_scalar(
    const double* deltas,
    int32_t n_clusters,
    int32_t n_boot,
    uint64_t seed,
    double* boot_means
) {
    const double inv_k = 1.0 / static_cast<double>(n_clusters);
    const uint32_t ku = static_cast<uint32_t>(n_clusters);
    for (int32_t b = 0; b < n_boot; ++b) {
        uint64_t st = replicate_seed(seed, static_cast<uint64_t>(b));
        double acc = 0.0;
#if defined(_MSC_VER) && !defined(__clang__)
#pragma loop(no_vector)
#endif
        for (int32_t j = 0; j < n_clusters; ++j) {
            const uint64_t rnd = splitmix64_next(st);
            const int32_t idx = map_u64_to_index(rnd, ku);
            acc = acc + deltas[idx];
        }
        boot_means[b] = acc * inv_k;
    }
}

#if defined(__AVX512F__)
/* 16-replicate (2x8) parallel AVX-512F bootstrap kernel: 0.0-ULP bit-identical to scalar! */
void run_bootstrap_avx512(
    const double* deltas,
    int32_t n_clusters,
    int32_t n_boot,
    uint64_t seed,
    double* boot_means
) {
    const double inv_k = 1.0 / static_cast<double>(n_clusters);
    const __m512d v_inv_k = _mm512_set1_pd(inv_k);
    const __m512i v_k = _mm512_set1_epi64(static_cast<long long>(n_clusters));
    const __m512i c_inc = _mm512_set1_epi64(static_cast<long long>(0x9e3779b97f4a7c15ULL));
    const __m512i c_m1 = _mm512_set1_epi64(static_cast<long long>(0xbf58476d1ce4e5b9ULL));
    const __m512i c_m2 = _mm512_set1_epi64(static_cast<long long>(0x94d049bb133111ebULL));

    int32_t b = 0;
    for (; b + 16 <= n_boot; b += 16) {
        alignas(64) uint64_t init0[8];
        alignas(64) uint64_t init1[8];
        for (int32_t lane = 0; lane < 8; ++lane) {
            init0[lane] = replicate_seed(seed, static_cast<uint64_t>(b + lane));
            init1[lane] = replicate_seed(seed, static_cast<uint64_t>(b + 8 + lane));
        }
        __m512i st0 = _mm512_load_si512(init0);
        __m512i st1 = _mm512_load_si512(init1);
        __m512d acc0 = _mm512_setzero_pd();
        __m512d acc1 = _mm512_setzero_pd();
        for (int32_t j = 0; j < n_clusters; ++j) {
            const __m512i rnd0 = avx512f_splitmix64_next(st0, c_inc, c_m1, c_m2);
            const __m512i rnd1 = avx512f_splitmix64_next(st1, c_inc, c_m1, c_m2);
            const __m512i idx0 = _mm512_srli_epi64(_mm512_mul_epu32(_mm512_srli_epi64(rnd0, 32), v_k), 32);
            const __m512i idx1 = _mm512_srli_epi64(_mm512_mul_epu32(_mm512_srli_epi64(rnd1, 32), v_k), 32);
            const __m512d v0 = _mm512_i64gather_pd(idx0, deltas, 8);
            const __m512d v1 = _mm512_i64gather_pd(idx1, deltas, 8);
            acc0 = _mm512_add_pd(acc0, v0);
            acc1 = _mm512_add_pd(acc1, v1);
        }
        _mm512_storeu_pd(boot_means + b, _mm512_mul_pd(acc0, v_inv_k));
        _mm512_storeu_pd(boot_means + b + 8, _mm512_mul_pd(acc1, v_inv_k));
    }
    for (; b + 8 <= n_boot; b += 8) {
        alignas(64) uint64_t init_states[8];
        for (int32_t lane = 0; lane < 8; ++lane) {
            init_states[lane] = replicate_seed(seed, static_cast<uint64_t>(b + lane));
        }
        __m512i st = _mm512_load_si512(init_states);
        __m512d acc = _mm512_setzero_pd();
        for (int32_t j = 0; j < n_clusters; ++j) {
            const __m512i rnd = avx512f_splitmix64_next(st, c_inc, c_m1, c_m2);
            const __m512i hi32 = _mm512_srli_epi64(rnd, 32);
            const __m512i prod = _mm512_mul_epu32(hi32, v_k);
            const __m512i idx64 = _mm512_srli_epi64(prod, 32);
            const __m512d vals = _mm512_i64gather_pd(idx64, deltas, 8);
            acc = _mm512_add_pd(acc, vals);
        }
        const __m512d means = _mm512_mul_pd(acc, v_inv_k);
        _mm512_storeu_pd(boot_means + b, means);
    }
    const uint32_t ku = static_cast<uint32_t>(n_clusters);
    for (; b < n_boot; ++b) {
        uint64_t st = replicate_seed(seed, static_cast<uint64_t>(b));
        double acc = 0.0;
        for (int32_t j = 0; j < n_clusters; ++j) {
            const uint64_t rnd = splitmix64_next(st);
            const int32_t idx = map_u64_to_index(rnd, ku);
            acc = acc + deltas[idx];
        }
        boot_means[b] = acc * inv_k;
    }
}
#endif

/* FIPS 180-4 SHA-256 constants and block transform. */
constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

void sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[4 * i]) << 24) |
               (static_cast<uint32_t>(block[4 * i + 1]) << 16) |
               (static_cast<uint32_t>(block[4 * i + 2]) << 8) |
               static_cast<uint32_t>(block[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; ++i) {
        const uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        const uint32_t ch = (e & f) ^ ((~e) & g);
        const uint32_t t1 = h + s1 + ch + kSha256K[i] + w[i];
        const uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t t2 = s0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

}  // namespace

extern "C" {

SC_API int32_t sc_has_avx512f(void) {
    return cached_has_avx512f();
}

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
) {
    if (out_mean_delta) *out_mean_delta = 0.0;
    if (out_ci_low) *out_ci_low = 0.0;
    if (out_ci_high) *out_ci_high = 0.0;
    if (out_unique_clusters) *out_unique_clusters = 0;
    if (out_duplicate_rows) *out_duplicate_rows = 0;
    if (out_nan_count) *out_nan_count = 0;

    if (n_rows <= 0 || n_boot <= 0 || !cluster_ids || !base_vals || !cand_vals) {
        return -1;
    }

    int32_t nan_count = 0;
    for (int32_t i = 0; i < n_rows; ++i) {
        if (!std::isfinite(base_vals[i]) || !std::isfinite(cand_vals[i])) {
            ++nan_count;
        }
    }
    if (out_nan_count) *out_nan_count = nan_count;
    if (nan_count > 0) {
        return -2;
    }

    /* Deduplicate / aggregate by cluster ID in deterministic first-seen order. */
    std::unordered_map<int64_t, size_t> id_to_idx;
    id_to_idx.reserve(static_cast<size_t>(n_rows));
    std::vector<double> cluster_sums;
    std::vector<int32_t> cluster_counts;
    cluster_sums.reserve(static_cast<size_t>(n_rows));
    cluster_counts.reserve(static_cast<size_t>(n_rows));

    for (int32_t i = 0; i < n_rows; ++i) {
        const double d = cand_vals[i] - base_vals[i];
        auto it = id_to_idx.find(cluster_ids[i]);
        if (it == id_to_idx.end()) {
            const size_t idx = cluster_sums.size();
            id_to_idx.emplace(cluster_ids[i], idx);
            cluster_sums.push_back(d);
            cluster_counts.push_back(1);
        } else {
            cluster_sums[it->second] = cluster_sums[it->second] + d;
            cluster_counts[it->second] += 1;
        }
    }

    const int32_t n_clusters = static_cast<int32_t>(cluster_sums.size());
    const int32_t dup_rows = n_rows - n_clusters;
    if (out_unique_clusters) *out_unique_clusters = n_clusters;
    if (out_duplicate_rows) *out_duplicate_rows = dup_rows;

    std::vector<double> deltas(static_cast<size_t>(n_clusters));
    double total_delta = 0.0;
    for (int32_t c = 0; c < n_clusters; ++c) {
        deltas[static_cast<size_t>(c)] =
            (cluster_counts[static_cast<size_t>(c)] == 1)
                ? cluster_sums[static_cast<size_t>(c)]
                : (cluster_sums[static_cast<size_t>(c)] /
                   static_cast<double>(cluster_counts[static_cast<size_t>(c)]));
        total_delta = total_delta + deltas[static_cast<size_t>(c)];
    }
    if (out_mean_delta) {
        *out_mean_delta = total_delta / static_cast<double>(n_clusters);
    }

    std::vector<double> local_boot;
    double* boot_buf = out_boot_means;
    if (!boot_buf) {
        local_boot.resize(static_cast<size_t>(n_boot));
        boot_buf = local_boot.data();
    }

#if defined(__AVX512F__)
    if (!force_scalar && cached_has_avx512f()) {
        run_bootstrap_avx512(deltas.data(), n_clusters, n_boot, seed, boot_buf);
    } else {
        run_bootstrap_scalar(deltas.data(), n_clusters, n_boot, seed, boot_buf);
    }
#else
    (void)force_scalar;
    run_bootstrap_scalar(deltas.data(), n_clusters, n_boot, seed, boot_buf);
#endif

    std::vector<double> sorted(boot_buf, boot_buf + n_boot);
    std::sort(sorted.begin(), sorted.end());
    const int32_t lo_idx = static_cast<int32_t>((25LL * (n_boot - 1)) / 1000LL);
    const int32_t hi_idx = static_cast<int32_t>((975LL * (n_boot - 1)) / 1000LL);
    if (out_ci_low) *out_ci_low = sorted[static_cast<size_t>(lo_idx)];
    if (out_ci_high) *out_ci_high = sorted[static_cast<size_t>(hi_idx)];
    return 0;
}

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
) {
    if (out_gamma_sum) *out_gamma_sum = 0.0;
    if (out_any_rejected_live) *out_any_rejected_live = 0;
    if (out_nan_count) *out_nan_count = 0;
    if (out_protocol_valid) *out_protocol_valid = 0;

    if (n_arms <= 0 || n_steps <= 0 || !e_factors || !gammas) {
        return -1;
    }

    int32_t nan_count = 0;
    int32_t neg_factor = 0;
    double gamma_sum = 0.0;
    if (!std::isfinite(alpha) || alpha <= 0.0 || alpha > 1.0) {
        ++nan_count;
    }
    for (int32_t a = 0; a < n_arms; ++a) {
        if (!std::isfinite(gammas[a])) {
            ++nan_count;
        } else {
            if (gammas[a] < 0.0) neg_factor = 1;
            gamma_sum = gamma_sum + gammas[a];
        }
    }
    const size_t total_elems = static_cast<size_t>(n_arms) * static_cast<size_t>(n_steps);
#if defined(__AVX512F__)
    if (!force_scalar && cached_has_avx512f()) {
        const __m512i exp_mask = _mm512_set1_epi64(static_cast<long long>(0x7FF0000000000000ULL));
        const __m512d v_zero = _mm512_setzero_pd();
        size_t idx = 0;
        for (; idx + 8 <= total_elems; idx += 8) {
            const __m512d v = _mm512_loadu_pd(e_factors + idx);
            const __m512i bits = _mm512_and_si512(_mm512_castpd_si512(v), exp_mask);
            const __mmask8 nf_mask = _mm512_cmpeq_epi64_mask(bits, exp_mask);
            if (nf_mask != 0) {
                for (int lane = 0; lane < 8; ++lane) {
                    if ((nf_mask >> lane) & 1U) ++nan_count;
                }
            }
            const __mmask8 neg_mask = _mm512_cmp_pd_mask(v, v_zero, _CMP_LT_OQ);
            if (neg_mask != 0) {
                neg_factor = 1;
            }
        }
        for (; idx < total_elems; ++idx) {
            if (!std::isfinite(e_factors[idx])) {
                ++nan_count;
            } else if (e_factors[idx] < 0.0) {
                neg_factor = 1;
            }
        }
    } else
#endif
    {
#if defined(_MSC_VER) && !defined(__clang__)
#pragma loop(no_vector)
#endif
        for (size_t idx = 0; idx < total_elems; ++idx) {
            if (!std::isfinite(e_factors[idx])) {
                ++nan_count;
            } else if (e_factors[idx] < 0.0) {
                neg_factor = 1;
            }
        }
    }

    if (out_gamma_sum) *out_gamma_sum = gamma_sum;
    if (out_nan_count) *out_nan_count = nan_count;

    /* Compute exact wealth trajectory per arm (8 arms x 8-step tiled AVX-512F transpose). */
    std::vector<double> final_w(static_cast<size_t>(n_arms), 1.0);
    std::vector<double> max_w(static_cast<size_t>(n_arms), 1.0);

    if (nan_count == 0) {
#if defined(__AVX512F__)
        if (!force_scalar && cached_has_avx512f() && n_arms >= 8) {
            int32_t a = 0;
            const size_t stride = static_cast<size_t>(n_steps);
            for (; a + 8 <= n_arms; a += 8) {
                const double* p0 = e_factors + static_cast<size_t>(a + 0) * stride;
                const double* p1 = e_factors + static_cast<size_t>(a + 1) * stride;
                const double* p2 = e_factors + static_cast<size_t>(a + 2) * stride;
                const double* p3 = e_factors + static_cast<size_t>(a + 3) * stride;
                const double* p4 = e_factors + static_cast<size_t>(a + 4) * stride;
                const double* p5 = e_factors + static_cast<size_t>(a + 5) * stride;
                const double* p6 = e_factors + static_cast<size_t>(a + 6) * stride;
                const double* p7 = e_factors + static_cast<size_t>(a + 7) * stride;
                __m512d w = _mm512_set1_pd(1.0);
                __m512d mw = _mm512_set1_pd(1.0);
                int32_t t = 0;
                for (; t + 8 <= n_steps; t += 8) {
                    __m512d r0 = _mm512_loadu_pd(p0 + t);
                    __m512d r1 = _mm512_loadu_pd(p1 + t);
                    __m512d r2 = _mm512_loadu_pd(p2 + t);
                    __m512d r3 = _mm512_loadu_pd(p3 + t);
                    __m512d r4 = _mm512_loadu_pd(p4 + t);
                    __m512d r5 = _mm512_loadu_pd(p5 + t);
                    __m512d r6 = _mm512_loadu_pd(p6 + t);
                    __m512d r7 = _mm512_loadu_pd(p7 + t);
                    avx512f_transpose_8x8_pd(r0, r1, r2, r3, r4, r5, r6, r7);
                    w = _mm512_mul_pd(w, r0); mw = _mm512_max_pd(mw, w);
                    w = _mm512_mul_pd(w, r1); mw = _mm512_max_pd(mw, w);
                    w = _mm512_mul_pd(w, r2); mw = _mm512_max_pd(mw, w);
                    w = _mm512_mul_pd(w, r3); mw = _mm512_max_pd(mw, w);
                    w = _mm512_mul_pd(w, r4); mw = _mm512_max_pd(mw, w);
                    w = _mm512_mul_pd(w, r5); mw = _mm512_max_pd(mw, w);
                    w = _mm512_mul_pd(w, r6); mw = _mm512_max_pd(mw, w);
                    w = _mm512_mul_pd(w, r7); mw = _mm512_max_pd(mw, w);
                }
                for (; t < n_steps; ++t) {
                    alignas(64) double step_vals[8] = {
                        p0[t], p1[t], p2[t], p3[t], p4[t], p5[t], p6[t], p7[t]
                    };
                    const __m512d f = _mm512_load_pd(step_vals);
                    w = _mm512_mul_pd(w, f);
                    mw = _mm512_max_pd(mw, w);
                }
                _mm512_storeu_pd(final_w.data() + a, w);
                _mm512_storeu_pd(max_w.data() + a, mw);
            }
            for (; a < n_arms; ++a) {
                double w = 1.0;
                double mw = 1.0;
                const double* row = e_factors + static_cast<size_t>(a) * stride;
                for (int32_t t = 0; t < n_steps; ++t) {
                    w = w * row[t];
                    if (w > mw) mw = w;
                }
                final_w[static_cast<size_t>(a)] = w;
                max_w[static_cast<size_t>(a)] = mw;
            }
        } else
#else
        (void)force_scalar;
#endif
        {
            for (int32_t a = 0; a < n_arms; ++a) {
                double w = 1.0;
                double mw = 1.0;
                const double* row = e_factors + static_cast<size_t>(a) * static_cast<size_t>(n_steps);
#if defined(_MSC_VER) && !defined(__clang__)
#pragma loop(no_vector)
#endif
                for (int32_t t = 0; t < n_steps; ++t) {
                    w = w * row[t];
                    if (w > mw) mw = w;
                }
                final_w[static_cast<size_t>(a)] = w;
                max_w[static_cast<size_t>(a)] = mw;
            }
        }
    }

    int32_t any_rej = 0;
    const int32_t spend_ok = (gamma_sum <= 1.0 + 1e-12) ? 1 : 0;
    const int32_t valid = (used_running_max == 0 && nan_count == 0 && neg_factor == 0 && spend_ok == 1) ? 1 : 0;

    for (int32_t a = 0; a < n_arms; ++a) {
        if (out_final_wealth_per_arm) out_final_wealth_per_arm[a] = final_w[static_cast<size_t>(a)];
        if (out_max_wealth_per_arm) out_max_wealth_per_arm[a] = max_w[static_cast<size_t>(a)];
        if (valid && gammas[a] > 0.0) {
            /* Live e-value crossing: M_t * (alpha * gamma_a) >= 1.0 (strictly never max_w). */
            if (final_w[static_cast<size_t>(a)] * (alpha * gammas[a]) >= 1.0) {
                any_rej = 1;
            }
        }
    }

    if (out_any_rejected_live) *out_any_rejected_live = any_rej;
    if (out_protocol_valid) *out_protocol_valid = valid;
    return 0;
}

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
) {
    if (out_matched_denom) *out_matched_denom = 0;
    if (out_all_nonreg) *out_all_nonreg = 0;
    if (out_nan_count) *out_nan_count = 0;
    if (out_thin_support_count) *out_thin_support_count = 0;
    if (out_agg_base) *out_agg_base = 0.0;
    if (out_agg_cand) *out_agg_cand = 0.0;
    if (out_has_dup_clusters) *out_has_dup_clusters = 0;
    if (out_unique_clusters) *out_unique_clusters = 0;
    if (out_max_cluster_mult) *out_max_cluster_mult = 0;
    if (out_deff_upper) *out_deff_upper = 1.0;

    if (n_strata < 0 || n_cluster_rows < 0) return -1;
    if (n_strata > 0 && (!w_base || !w_cand || !base_scores || !cand_scores)) return -1;
    if (n_cluster_rows > 0 && !cluster_ids) return -1;

    int32_t matched = 1;
    int32_t nonreg = 1;
    int32_t nan_count = 0;
    int32_t thin_count = 0;
    double agg_b = 0.0;
    double agg_c = 0.0;

#if defined(__AVX512F__)
    if (!force_scalar && cached_has_avx512f() && n_strata >= 8) {
        int32_t i = 0;
        const __m512d v_zero = _mm512_setzero_pd();
        for (; i + 8 <= n_strata; i += 8) {
            const __m512d wb = _mm512_loadu_pd(w_base + i);
            const __m512d wc = _mm512_loadu_pd(w_cand + i);
            const __m512d bs = _mm512_loadu_pd(base_scores + i);
            const __m512d cs = _mm512_loadu_pd(cand_scores + i);

            const __mmask8 m_unord =
                _mm512_cmp_pd_mask(wb, wb, _CMP_UNORD_Q) |
                _mm512_cmp_pd_mask(wc, wc, _CMP_UNORD_Q) |
                _mm512_cmp_pd_mask(bs, bs, _CMP_UNORD_Q) |
                _mm512_cmp_pd_mask(cs, cs, _CMP_UNORD_Q);
            if (m_unord != 0) {
                for (int32_t k = 0; k < 8; ++k) {
                    if ((m_unord >> k) & 1U) ++nan_count;
                }
            }
            const __mmask8 m_eq = _mm512_cmp_pd_mask(wb, wc, _CMP_EQ_OQ);
            const __mmask8 m_pos = _mm512_cmp_pd_mask(wb, v_zero, _CMP_GT_OQ);
            if ((m_eq & m_pos) != 0xFFU) matched = 0;

            const __mmask8 m_reg = _mm512_cmp_pd_mask(cs, bs, _CMP_LT_OQ);
            if (m_reg != 0) nonreg = 0;

            const __m512d pb = _mm512_mul_pd(wb, bs);
            const __m512d pc = _mm512_mul_pd(wc, cs);
            alignas(64) double lanes_b[8];
            alignas(64) double lanes_c[8];
            _mm512_store_pd(lanes_b, pb);
            _mm512_store_pd(lanes_c, pc);
            for (int32_t k = 0; k < 8; ++k) {
                if (!std::isfinite(w_base[i + k]) || !std::isfinite(w_cand[i + k]) ||
                    !std::isfinite(base_scores[i + k]) || !std::isfinite(cand_scores[i + k])) {
                    if (!((m_unord >> k) & 1U)) ++nan_count;
                }
                agg_b = agg_b + lanes_b[k];
                agg_c = agg_c + lanes_c[k];
                if (stratum_counts && stratum_counts[i + k] < 5) ++thin_count;
            }
        }
        for (; i < n_strata; ++i) {
            if (!std::isfinite(w_base[i]) || !std::isfinite(w_cand[i]) ||
                !std::isfinite(base_scores[i]) || !std::isfinite(cand_scores[i])) {
                ++nan_count;
            }
            if (!(w_base[i] == w_cand[i] && w_base[i] > 0.0)) matched = 0;
            if (cand_scores[i] < base_scores[i]) nonreg = 0;
            agg_b = agg_b + (w_base[i] * base_scores[i]);
            agg_c = agg_c + (w_cand[i] * cand_scores[i]);
            if (stratum_counts && stratum_counts[i] < 5) ++thin_count;
        }
    } else
#else
    (void)force_scalar;
#endif
    {
#if defined(_MSC_VER) && !defined(__clang__)
#pragma loop(no_vector)
#endif
        for (int32_t i = 0; i < n_strata; ++i) {
            if (!std::isfinite(w_base[i]) || !std::isfinite(w_cand[i]) ||
                !std::isfinite(base_scores[i]) || !std::isfinite(cand_scores[i])) {
                ++nan_count;
            }
            if (!(w_base[i] == w_cand[i] && w_base[i] > 0.0)) matched = 0;
            if (cand_scores[i] < base_scores[i]) nonreg = 0;
            agg_b = agg_b + (w_base[i] * base_scores[i]);
            agg_c = agg_c + (w_cand[i] * cand_scores[i]);
            if (stratum_counts && stratum_counts[i] < 5) ++thin_count;
        }
    }

    if (nan_count > 0) {
        matched = 0;
        nonreg = 0;
    }

    int32_t has_dup = 0;
    int32_t max_mult = (n_cluster_rows > 0) ? 1 : 0;
    int32_t uniq = 0;
    if (n_cluster_rows > 0) {
        std::unordered_map<int64_t, int32_t> counts;
        counts.reserve(static_cast<size_t>(n_cluster_rows));
        for (int32_t i = 0; i < n_cluster_rows; ++i) {
            const int32_t c = ++counts[cluster_ids[i]];
            if (c > 1) has_dup = 1;
            if (c > max_mult) max_mult = c;
        }
        uniq = static_cast<int32_t>(counts.size());
    }
    const double clamped_rho = (std::isfinite(rho_icc) && rho_icc >= 0.0) ? rho_icc : 1.0;
    const double deff_upper = (max_mult >= 1) ? (1.0 + static_cast<double>(max_mult - 1) * clamped_rho) : 1.0;

    if (out_matched_denom) *out_matched_denom = matched;
    if (out_all_nonreg) *out_all_nonreg = nonreg;
    if (out_nan_count) *out_nan_count = nan_count;
    if (out_thin_support_count) *out_thin_support_count = thin_count;
    if (out_agg_base) *out_agg_base = agg_b;
    if (out_agg_cand) *out_agg_cand = agg_c;
    if (out_has_dup_clusters) *out_has_dup_clusters = has_dup;
    if (out_unique_clusters) *out_unique_clusters = uniq;
    if (out_max_cluster_mult) *out_max_cluster_mult = max_mult;
    if (out_deff_upper) *out_deff_upper = deff_upper;
    return 0;
}

SC_API int32_t sc_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char* out_hex_65
) {
    if (!out_hex_65 || (len > 0 && !data)) return -1;
    uint32_t state[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    size_t offset = 0;
    while (offset + 64 <= len) {
        sha256_compress(state, data + offset);
        offset += 64;
    }
    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const size_t rem = len - offset;
    if (rem > 0) std::memcpy(tail, data + offset, rem);
    tail[rem] = 0x80U;
    const size_t total_tail = (rem < 56) ? 64 : 128;
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[total_tail - 8 + static_cast<size_t>(i)] =
            static_cast<uint8_t>((bit_len >> (56 - 8 * i)) & 0xFFU);
    }
    sha256_compress(state, tail);
    if (total_tail == 128) {
        sha256_compress(state, tail + 64);
    }
    static const char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int n = 0; n < 8; ++n) {
            const uint32_t shift = static_cast<uint32_t>(28 - 4 * n);
            out_hex_65[8 * i + n] = kHex[(state[i] >> shift) & 0xFU];
        }
    }
    out_hex_65[64] = '\0';
    return 0;
}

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
) {
    int32_t budget = 1;
    int32_t uses = 0;
    int32_t taint = 0;
    for (int32_t i = 0; i < n_actions; ++i) {
        const int32_t code = action_codes ? action_codes[i] : -1;
        if (code == 1 || code == 3) {
            taint = 1;
        } else if (code == 4) {
            if (budget > 0) --budget;
            ++uses;
        }
    }
    int32_t min_p = 3;
    for (int32_t i = 0; i < n_premises; ++i) {
        if (premise_ranks && premise_ranks[i] < min_p) {
            min_p = premise_ranks[i];
        }
    }
    const int32_t hold_ok = (uses <= 1 && taint == 0 && (budget + uses == 1)) ? 1 : 0;
    const int32_t tier_ok = (claimed_tier_rank <= min_p) ? 1 : 0;
    if (out_uses) *out_uses = uses;
    if (out_budget) *out_budget = budget;
    if (out_train_taint) *out_train_taint = taint;
    if (out_holdout_ok) *out_holdout_ok = hold_ok;
    if (out_tier_ok) *out_tier_ok = tier_ok;
    return (hold_ok && tier_ok) ? 1 : 0;
}

SC_API int32_t sc_golden_check_st2_ville(
    uint64_t live_wealth,
    uint64_t scale,
    uint64_t alpha_num,
    uint64_t alpha_den,
    int32_t used_running_max
) {
    if (used_running_max != 0) return 0;
    if (scale == 0 || alpha_num == 0 || alpha_den == 0) return 0;
    return (scale * alpha_den <= live_wealth * alpha_num) ? 1 : 0;
}

SC_API int32_t sc_golden_check_st2_two_look(
    uint64_t alpha_num,
    uint64_t alpha_den,
    uint64_t* out_fwer_num,
    uint64_t* out_fwer_den
) {
    if (alpha_den == 0 || alpha_num > alpha_den) return 0;
    const uint64_t comp = alpha_den - alpha_num;
    const uint64_t den = alpha_den * alpha_den;
    const uint64_t num = den - comp * comp;
    if (out_fwer_num) *out_fwer_num = num;
    if (out_fwer_den) *out_fwer_den = den;
    return (num * alpha_den <= alpha_num * den) ? 1 : 0;
}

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
) {
    std::unordered_map<int64_t, int32_t> seen;
    int32_t has_dup = 0;
    for (int32_t i = 0; i < n_ids; ++i) {
        if (++seen[cluster_ids[i]] > 1) has_dup = 1;
    }
    uint64_t gsum = 0;
    for (int32_t i = 0; i < n_gammas; ++i) {
        gsum += gammas[i];
    }
    const int32_t spend_ok = (spending_den > 0 && gsum <= spending_den) ? 1 : 0;
    const uint64_t deff_num = rho_den + ((m_dup > 0) ? (m_dup - 1ULL) * rho_num : 0ULL);
    if (out_has_dup) *out_has_dup = has_dup;
    if (out_spending_ok) *out_spending_ok = spend_ok;
    if (out_spending_sum) *out_spending_sum = gsum;
    if (out_deff_num) *out_deff_num = deff_num;
    if (out_dedup_count) *out_dedup_count = static_cast<int32_t>(seen.size());
    return (!has_dup && spend_ok) ? 1 : 0;
}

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
) {
    int32_t matched = (n_w_base == n_w_cand) ? 1 : 0;
    if (matched) {
        for (int32_t i = 0; i < n_w_base; ++i) {
            if (w_base[i] != w_cand[i] || w_base[i] == 0) matched = 0;
        }
    }
    int32_t nonreg = 1;
    uint64_t agg_b = 0;
    uint64_t agg_c = 0;
    for (int32_t i = 0; i < n_strata; ++i) {
        if (cand_nums[i] < base_nums[i]) nonreg = 0;
        if (i < n_w_base) agg_b += w_base[i] * base_nums[i];
        if (i < n_w_cand) agg_c += w_cand[i] * cand_nums[i];
    }
    int32_t nan_clean = 1;
    for (int32_t i = 0; i < n_nan_flags; ++i) {
        if (nan_flags[i] != 0) nan_clean = 0;
    }
    if (out_matched_denom) *out_matched_denom = matched;
    if (out_all_nonreg) *out_all_nonreg = nonreg;
    if (out_nan_clean) *out_nan_clean = nan_clean;
    if (out_agg_base) *out_agg_base = agg_b;
    if (out_agg_cand) *out_agg_cand = agg_c;
    return (matched && nonreg && nan_clean) ? 1 : 0;
}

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
) {
    int32_t verified = 0;
    int32_t any_sup = 0;
    int32_t any_excl = 0;
    int32_t cited_cnt = 0;
    for (int32_t i = 0; i < n_spans; ++i) {
        if (supports_claim[i] != 0) any_sup = 1;
        if (has_exclude_dir[i] != 0) any_excl = 1;
        if (roles[i] == 0 && supports_claim[i] != 0) {
            verified = 1;
            if (out_cited_ids) out_cited_ids[cited_cnt] = span_ids[i];
            ++cited_cnt;
        }
    }
    const int32_t naive = any_excl ? 0 : any_sup;
    if (out_verified_verdict) *out_verified_verdict = verified;
    if (out_naive_verdict) *out_naive_verdict = naive;
    if (out_cited_count) *out_cited_count = cited_cnt;
    return verified;
}

}  // extern "C"

#if defined(_MSC_VER) && !defined(__clang__)
#  pragma float_control(pop)
#elif defined(__clang__)
#  pragma float_control(pop)
#elif defined(__GNUC__)
#  pragma GCC pop_options
#endif
