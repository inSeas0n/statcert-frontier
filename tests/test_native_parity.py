"""Tests for 3-way Lean <-> Python <-> C++20/AVX-512 golden parity & 50-instance randomized 0.0-ULP differential parity."""

from __future__ import annotations

import array
import hashlib
import random
import struct

import pytest

from statcert import (
    SubgroupDenominatorViolation,
    paired_cluster_bootstrap_native,
    paired_cluster_bootstrap_python,
    sha256_canonical_native,
    verify_golden_vectors,
    verify_ville_trajectory,
)
from statcert.native_bridge import (
    audit_subgroup_and_clusters_native,
    eval_ville_elond_trajectory_native,
)


def _bits(x: float) -> int:
    return int(struct.unpack("<Q", struct.pack("<d", x))[0])


def test_golden_vectors_3way_parity() -> None:
    rep = verify_golden_vectors(require_native=True, raise_on_failure=True)
    assert rep.all_passed is True
    assert rep.total_vectors == 24
    assert rep.lean_python_matches == 24
    assert rep.lean_cpp_matches == 21
    assert rep.simon_exact_rational_matches == 3
    assert rep.sha256_all_match is True
    assert rep.mismatches == ()


def test_sha256_canonical_matches_hashlib_across_sizes() -> None:
    for size in (0, 1, 55, 56, 63, 64, 65, 128, 1025):
        payload = bytes((i * 31 + 7) % 256 for i in range(size))
        assert sha256_canonical_native(payload) == hashlib.sha256(payload).hexdigest()


def test_50_randomized_differential_bootstrap_0ulp_parity() -> None:
    """50 randomized cluster-bootstrap instances asserting exact 0.0-ULP raw IEEE-754 equality across AVX-512, C++ Scalar, and Python."""
    rng = random.Random(20261217)
    for trial in range(50):
        n_clusters = rng.randint(2, 32)
        n_rows = rng.randint(n_clusters, n_clusters * 3)
        cids = [rng.randint(1, n_clusters) for _ in range(n_rows)]
        base = [round(rng.uniform(-2.0, 2.0), 6) for _ in range(n_rows)]
        cand = [round(b + rng.uniform(-0.5, 0.7), 6) for b in base]
        n_boot = rng.choice([7, 8, 9, 15, 16, 17, 31, 32, 33, 64])
        seed = rng.getrandbits(64)

        r_avx = paired_cluster_bootstrap_native(
            cids, base, cand, n_boot=n_boot, seed=seed, force_scalar=False, return_boot_means=True
        )
        r_sca = paired_cluster_bootstrap_native(
            cids, base, cand, n_boot=n_boot, seed=seed, force_scalar=True, return_boot_means=True
        )
        r_py = paired_cluster_bootstrap_python(
            cids, base, cand, n_boot=n_boot, seed=seed, return_boot_means=True
        )

        assert r_avx.unique_clusters == r_sca.unique_clusters == r_py.unique_clusters, f"trial {trial}"
        assert r_avx.duplicate_rows == r_sca.duplicate_rows == r_py.duplicate_rows, f"trial {trial}"
        assert _bits(r_avx.mean_delta) == _bits(r_sca.mean_delta) == _bits(r_py.mean_delta), f"trial {trial}"
        assert _bits(r_avx.ci_low) == _bits(r_sca.ci_low) == _bits(r_py.ci_low), f"trial {trial}"
        assert _bits(r_avx.ci_high) == _bits(r_sca.ci_high) == _bits(r_py.ci_high), f"trial {trial}"
        assert [_bits(x) for x in r_avx.boot_means] == [_bits(x) for x in r_sca.boot_means] == [_bits(x) for x in r_py.boot_means]


def test_ville_elond_native_avx512_vs_scalar_vs_python_0ulp() -> None:
    rng = random.Random(987654)
    for n_arms, n_steps in ((1, 13), (8, 8), (11, 19), (16, 33)):
        mat = [[rng.uniform(0.5, 1.8) for _ in range(n_steps)] for _ in range(n_arms)]
        flat = array.array("d", (x for row in mat for x in row))
        gammas = [1.0 / n_arms] * n_arms

        v_avx = eval_ville_elond_trajectory_native(flat, n_arms, n_steps, gammas, alpha=0.05, force_scalar=False)
        v_sca = eval_ville_elond_trajectory_native(flat, n_arms, n_steps, gammas, alpha=0.05, force_scalar=True)
        v_py = verify_ville_trajectory(mat, alpha=0.05, gammas=gammas)

        assert v_avx.certified == v_sca.certified == v_py.certified is True
        assert v_avx.any_rejected_live == v_sca.any_rejected_live == v_py.any_rejected_live
        assert [_bits(x) for x in v_avx.final_wealth_per_arm] == [_bits(x) for x in v_sca.final_wealth_per_arm]
        assert [_bits(x) for x in v_avx.final_wealth_per_arm] == [_bits(x) for x in v_py.final_wealth_per_arm]
        assert [_bits(x) for x in v_avx.max_wealth_per_arm] == [_bits(x) for x in v_sca.max_wealth_per_arm]


def test_native_bootstrap_rejects_nan_fail_closed() -> None:
    with pytest.raises(SubgroupDenominatorViolation) as exc_info:
        paired_cluster_bootstrap_native([1, 2, 3], [0.1, float("nan"), 0.3], [0.2, 0.3, 0.4], n_boot=32)
    assert exc_info.value.code == "ATK-07"


def test_native_subgroup_cluster_scanner_avx512_vs_scalar() -> None:
    wb = [0.1] * 10
    wc = [0.1] * 10
    bs = [0.5 + 0.02 * i for i in range(10)]
    cs = [0.55 + 0.02 * i for i in range(10)]
    counts = [3, 4, 5, 10, 2, 15, 20, 8, 1, 12]
    cids = [1, 2, 2, 3, 3, 3, 4]
    r_avx = audit_subgroup_and_clusters_native(wb, wc, bs, cs, counts, cids, rho_icc=0.5, force_scalar=False)
    r_sca = audit_subgroup_and_clusters_native(wb, wc, bs, cs, counts, cids, rho_icc=0.5, force_scalar=True)
    assert r_avx == r_sca
    assert r_avx["matched_denom"] is True
    assert r_avx["all_nonreg"] is True
    assert r_avx["thin_support_count"] == 4
    assert r_avx["has_dup_clusters"] is True
    assert r_avx["max_cluster_mult"] == 3
    assert r_avx["deff_upper"] == 2.0
