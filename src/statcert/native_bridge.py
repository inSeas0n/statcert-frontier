"""Zero-copy ctypes bridge to the C++20/AVX-512 native engine (``statcert_avx512.dll`` / ``.so``).

Caches the loaded ``ctypes.CDLL`` handle at module level before calling ``Path.resolve()``
and passes contiguous ``array.array`` memory buffers directly without per-element Python
``ctypes`` array conversion overhead.
"""

from __future__ import annotations

import array
import ctypes
import os
import platform
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from statcert.cluster_subgroup import BootstrapResult
from statcert.ir import (
    ActionOp,
    EpistemicTier,
    ProtocolAction,
    SpanRole,
    SplitRole,
    SubgroupDenominatorViolation,
)
from statcert.ville_simon import VilleTrajectoryResult

_DEFAULT_LIB: ctypes.CDLL | None = None
_DEFAULT_LIB_PATH: Path | None = None
_LIB_CACHE: dict[str, ctypes.CDLL] = {}


def _configure_signatures(lib: ctypes.CDLL) -> None:
    c_i32 = ctypes.c_int32
    c_i64 = ctypes.c_int64
    c_u64 = ctypes.c_uint64
    c_dbl = ctypes.c_double
    p_i32 = ctypes.POINTER(c_i32)
    p_i64 = ctypes.POINTER(c_i64)
    p_u64 = ctypes.POINTER(c_u64)
    p_dbl = ctypes.POINTER(c_dbl)

    lib.sc_has_avx512f.argtypes = []
    lib.sc_has_avx512f.restype = c_i32

    lib.sc_paired_cluster_bootstrap_avx512.argtypes = [
        c_i32, p_i64, p_dbl, p_dbl, c_i32, c_u64, c_i32,
        p_dbl, p_dbl, p_dbl, p_i32, p_i32, p_i32, p_dbl,
    ]
    lib.sc_paired_cluster_bootstrap_avx512.restype = c_i32

    lib.sc_eval_ville_elond_trajectory_avx512.argtypes = [
        c_i32, c_i32, p_dbl, p_dbl, c_dbl, c_i32, c_i32,
        p_dbl, p_dbl, p_dbl, p_i32, p_i32, p_i32,
    ]
    lib.sc_eval_ville_elond_trajectory_avx512.restype = c_i32

    lib.sc_audit_subgroup_and_clusters_avx512.argtypes = [
        c_i32, p_dbl, p_dbl, p_dbl, p_dbl, p_i32,
        c_i32, p_i64, c_dbl, c_i32,
        p_i32, p_i32, p_i32, p_i32, p_dbl, p_dbl,
        p_i32, p_i32, p_i32, p_dbl,
    ]
    lib.sc_audit_subgroup_and_clusters_avx512.restype = c_i32

    lib.sc_sha256_canonical.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p]
    lib.sc_sha256_canonical.restype = c_i32

    lib.sc_golden_check_st1.argtypes = [
        c_i32, p_i32, c_i32, c_i32, p_i32, p_i32, p_i32, p_i32, p_i32, p_i32,
    ]
    lib.sc_golden_check_st1.restype = c_i32

    lib.sc_golden_check_st2_ville.argtypes = [c_u64, c_u64, c_u64, c_u64, c_i32]
    lib.sc_golden_check_st2_ville.restype = c_i32

    lib.sc_golden_check_st2_two_look.argtypes = [c_u64, c_u64, p_u64, p_u64]
    lib.sc_golden_check_st2_two_look.restype = c_i32

    lib.sc_golden_check_st3.argtypes = [
        c_i32, p_i64, c_i32, p_u64, c_u64, c_u64, c_u64, c_u64,
        p_i32, p_i32, p_u64, p_u64, p_i32,
    ]
    lib.sc_golden_check_st3.restype = c_i32

    lib.sc_golden_check_st4.argtypes = [
        c_i32, p_u64, c_i32, p_u64, c_i32, p_u64, p_u64, c_i32, p_i32,
        p_i32, p_i32, p_i32, p_u64, p_u64,
    ]
    lib.sc_golden_check_st4.restype = c_i32

    lib.sc_golden_check_st5.argtypes = [
        c_i32, p_i64, p_i32, p_i32, p_i32, p_i32, p_i32, p_i32, p_i64,
    ]
    lib.sc_golden_check_st5.restype = c_i32


def default_native_lib_path() -> Path:
    global _DEFAULT_LIB_PATH
    if _DEFAULT_LIB_PATH is not None:
        return _DEFAULT_LIB_PATH
    env_override = os.environ.get("STATCERT_NATIVE_LIB")
    if env_override:
        _DEFAULT_LIB_PATH = Path(env_override).resolve()
        return _DEFAULT_LIB_PATH
    repo_root = Path(__file__).resolve().parents[2]
    sys_name = platform.system().lower()
    if sys_name == "windows":
        fname = "statcert_avx512.dll"
    elif sys_name == "darwin":
        fname = "libstatcert_avx512.dylib"
    else:
        fname = "libstatcert_avx512.so"
    _DEFAULT_LIB_PATH = repo_root / "artifacts" / "build" / fname
    return _DEFAULT_LIB_PATH


def load_native_lib(lib_path: Path | None = None) -> ctypes.CDLL:
    global _DEFAULT_LIB
    if lib_path is None and _DEFAULT_LIB is not None:
        return _DEFAULT_LIB
    target = default_native_lib_path() if lib_path is None else lib_path.resolve()
    key = str(target)
    cached = _LIB_CACHE.get(key)
    if cached is not None:
        if lib_path is None:
            _DEFAULT_LIB = cached
        return cached
    if not target.is_file():
        raise FileNotFoundError(
            f"StatCert native library not found at {target.name}. "
            "Build it via csrc/build_avx512.ps1 (Windows) or cmake --build (POSIX)."
        )
    lib = ctypes.CDLL(key)
    _configure_signatures(lib)
    _LIB_CACHE[key] = lib
    if lib_path is None:
        _DEFAULT_LIB = lib
    return lib


def native_lib_available(lib_path: Path | None = None) -> bool:
    try:
        load_native_lib(lib_path)
        return True
    except OSError:
        return False


def has_avx512f(lib_path: Path | None = None) -> bool:
    lib = load_native_lib(lib_path)
    return bool(lib.sc_has_avx512f())


def sha256_canonical_native(data: bytes, lib_path: Path | None = None) -> str:
    lib = load_native_lib(lib_path)
    out_hex = ctypes.create_string_buffer(65)
    rc = int(lib.sc_sha256_canonical(data, len(data), out_hex))
    if rc != 0:
        raise RuntimeError(f"sc_sha256_canonical failed with rc={rc}")
    return out_hex.value.decode("ascii")


def _ptr_i32(arr: array.array[int]) -> Any:
    if len(arr) == 0:
        return ctypes.POINTER(ctypes.c_int32)()
    return ctypes.cast(arr.buffer_info()[0], ctypes.POINTER(ctypes.c_int32))


def _ptr_i64(arr: array.array[int]) -> Any:
    if len(arr) == 0:
        return ctypes.POINTER(ctypes.c_int64)()
    return ctypes.cast(arr.buffer_info()[0], ctypes.POINTER(ctypes.c_int64))


def _ptr_u64(arr: array.array[int]) -> Any:
    if len(arr) == 0:
        return ctypes.POINTER(ctypes.c_uint64)()
    return ctypes.cast(arr.buffer_info()[0], ctypes.POINTER(ctypes.c_uint64))


def _ptr_dbl(arr: array.array[float]) -> Any:
    if len(arr) == 0:
        return ctypes.POINTER(ctypes.c_double)()
    return ctypes.cast(arr.buffer_info()[0], ctypes.POINTER(ctypes.c_double))


def paired_cluster_bootstrap_native(
    cluster_ids: Sequence[int] | array.array[int],
    base_vals: Sequence[float] | array.array[float],
    cand_vals: Sequence[float] | array.array[float],
    *,
    n_boot: int = 5000,
    seed: int = 0x57A7CE2700000001,
    force_scalar: bool = False,
    return_boot_means: bool = False,
    lib_path: Path | None = None,
) -> BootstrapResult:
    """Run C++20/AVX-512 (or forced-scalar) paired cluster-bootstrap with zero-copy buffers."""
    lib = load_native_lib(lib_path)
    cids = (
        cluster_ids
        if isinstance(cluster_ids, array.array) and cluster_ids.typecode == "q"
        else array.array("q", cluster_ids)
    )
    bvals = (
        base_vals
        if isinstance(base_vals, array.array) and base_vals.typecode == "d"
        else array.array("d", base_vals)
    )
    cvals = (
        cand_vals
        if isinstance(cand_vals, array.array) and cand_vals.typecode == "d"
        else array.array("d", cand_vals)
    )
    n_rows = len(cids)
    if n_rows == 0 or len(bvals) != n_rows or len(cvals) != n_rows or n_boot <= 0:
        raise SubgroupDenominatorViolation(
            code="ST4-BOOT-ARGS",
            law="ST4",
            message="Bootstrap requires equal non-empty arrays and n_boot > 0.",
        )

    out_mean = ctypes.c_double()
    out_lo = ctypes.c_double()
    out_hi = ctypes.c_double()
    out_uc = ctypes.c_int32()
    out_dr = ctypes.c_int32()
    out_nc = ctypes.c_int32()
    boot_arr = array.array("d", [0.0] * n_boot) if return_boot_means else None
    boot_ptr = _ptr_dbl(boot_arr) if boot_arr is not None else ctypes.POINTER(ctypes.c_double)()

    rc = int(
        lib.sc_paired_cluster_bootstrap_avx512(
            n_rows,
            _ptr_i64(cids),
            _ptr_dbl(bvals),
            _ptr_dbl(cvals),
            n_boot,
            ctypes.c_uint64(seed & ((1 << 64) - 1)),
            1 if force_scalar else 0,
            ctypes.byref(out_mean),
            ctypes.byref(out_lo),
            ctypes.byref(out_hi),
            ctypes.byref(out_uc),
            ctypes.byref(out_dr),
            ctypes.byref(out_nc),
            boot_ptr,
        )
    )
    if rc == -2:
        raise SubgroupDenominatorViolation(
            code="ATK-07",
            law="ST4",
            message=f"Native bootstrap blocked non-finite (NaN/Inf) contamination ({out_nc.value} row(s)).",
            details={"nan_count": out_nc.value},
        )
    if rc != 0:
        raise SubgroupDenominatorViolation(
            code="ST4-BOOT-NATIVE",
            law="ST4",
            message=f"sc_paired_cluster_bootstrap_avx512 failed with rc={rc}.",
        )

    backend = "cpp_scalar" if (force_scalar or not has_avx512f(lib_path)) else "cpp_avx512"
    return BootstrapResult(
        mean_delta=out_mean.value,
        ci_low=out_lo.value,
        ci_high=out_hi.value,
        unique_clusters=out_uc.value,
        duplicate_rows=out_dr.value,
        nan_count=out_nc.value,
        n_boot=n_boot,
        seed=seed,
        backend=backend,
        boot_means=tuple(boot_arr) if boot_arr is not None else (),
    )


def eval_ville_elond_trajectory_native(
    e_factors_flat: array.array[float] | Sequence[float],
    n_arms: int,
    n_steps: int,
    gammas: Sequence[float] | array.array[float],
    *,
    alpha: float = 0.05,
    used_running_max: bool = False,
    force_scalar: bool = False,
    lib_path: Path | None = None,
) -> VilleTrajectoryResult:
    """Evaluate arm-major e-value / e-LOND wealth trajectories in C++20/AVX-512."""
    lib = load_native_lib(lib_path)
    ef = (
        e_factors_flat
        if isinstance(e_factors_flat, array.array) and e_factors_flat.typecode == "d"
        else array.array("d", e_factors_flat)
    )
    gm = (
        gammas
        if isinstance(gammas, array.array) and gammas.typecode == "d"
        else array.array("d", gammas)
    )
    out_final = array.array("d", [0.0] * n_arms)
    out_max = array.array("d", [0.0] * n_arms)
    out_gsum = ctypes.c_double()
    out_rej = ctypes.c_int32()
    out_nc = ctypes.c_int32()
    out_valid = ctypes.c_int32()

    rc = int(
        lib.sc_eval_ville_elond_trajectory_avx512(
            n_arms,
            n_steps,
            _ptr_dbl(ef),
            _ptr_dbl(gm),
            float(alpha),
            1 if used_running_max else 0,
            1 if force_scalar else 0,
            _ptr_dbl(out_final),
            _ptr_dbl(out_max),
            ctypes.byref(out_gsum),
            ctypes.byref(out_rej),
            ctypes.byref(out_nc),
            ctypes.byref(out_valid),
        )
    )
    if rc != 0:
        raise RuntimeError(f"sc_eval_ville_elond_trajectory_avx512 returned rc={rc}")
    return VilleTrajectoryResult(
        certified=bool(out_valid.value),
        n_arms=n_arms,
        n_steps=n_steps,
        alpha=alpha,
        gamma_sum=out_gsum.value,
        final_wealth_per_arm=tuple(out_final),
        max_wealth_per_arm=tuple(out_max),
        any_rejected_live=bool(out_rej.value),
        used_running_max=used_running_max,
        nan_count=out_nc.value,
    )


def audit_subgroup_and_clusters_native(
    w_base: Sequence[float],
    w_cand: Sequence[float],
    base_scores: Sequence[float],
    cand_scores: Sequence[float],
    stratum_counts: Sequence[int],
    cluster_ids: Sequence[int],
    *,
    rho_icc: float = 1.0,
    force_scalar: bool = False,
    lib_path: Path | None = None,
) -> dict[str, Any]:
    lib = load_native_lib(lib_path)
    wb = array.array("d", w_base)
    wc = array.array("d", w_cand)
    bs = array.array("d", base_scores)
    cs = array.array("d", cand_scores)
    sc = array.array("i", stratum_counts)
    cids = array.array("q", cluster_ids)

    o_matched = ctypes.c_int32()
    o_nonreg = ctypes.c_int32()
    o_nan = ctypes.c_int32()
    o_thin = ctypes.c_int32()
    o_ab = ctypes.c_double()
    o_ac = ctypes.c_double()
    o_dup = ctypes.c_int32()
    o_uniq = ctypes.c_int32()
    o_mm = ctypes.c_int32()
    o_deff = ctypes.c_double()

    rc = int(
        lib.sc_audit_subgroup_and_clusters_avx512(
            len(wb), _ptr_dbl(wb), _ptr_dbl(wc), _ptr_dbl(bs), _ptr_dbl(cs), _ptr_i32(sc),
            len(cids), _ptr_i64(cids), float(rho_icc), 1 if force_scalar else 0,
            ctypes.byref(o_matched), ctypes.byref(o_nonreg), ctypes.byref(o_nan),
            ctypes.byref(o_thin), ctypes.byref(o_ab), ctypes.byref(o_ac),
            ctypes.byref(o_dup), ctypes.byref(o_uniq), ctypes.byref(o_mm), ctypes.byref(o_deff),
        )
    )
    if rc != 0:
        raise RuntimeError(f"sc_audit_subgroup_and_clusters_avx512 returned rc={rc}")
    return {
        "matched_denom": bool(o_matched.value),
        "all_nonreg": bool(o_nonreg.value),
        "nan_count": o_nan.value,
        "thin_support_count": o_thin.value,
        "agg_base": o_ab.value,
        "agg_cand": o_ac.value,
        "has_dup_clusters": bool(o_dup.value),
        "unique_clusters": o_uniq.value,
        "max_cluster_mult": o_mm.value,
        "deff_upper": o_deff.value,
    }


def golden_check_st1_native(inp: Mapping[str, Any], lib_path: Path | None = None) -> dict[str, Any]:
    lib = load_native_lib(lib_path)
    codes = array.array(
        "i",
        [
            ProtocolAction(ActionOp(str(a["op"])), SplitRole(str(a["role"]))).to_code()
            for a in inp["actions"]
        ],
    )
    claimed = int(EpistemicTier.from_str(str(inp["claimed_tier"])))
    premises = array.array(
        "i", [int(EpistemicTier.from_str(str(p))) for p in inp["premise_tiers"]]
    )
    o_uses, o_bud, o_taint, o_hok, o_tok = (ctypes.c_int32() for _ in range(5))
    cert = int(
        lib.sc_golden_check_st1(
            len(codes), _ptr_i32(codes), claimed, len(premises), _ptr_i32(premises),
            ctypes.byref(o_uses), ctypes.byref(o_bud), ctypes.byref(o_taint),
            ctypes.byref(o_hok), ctypes.byref(o_tok),
        )
    )
    return {
        "certified": bool(cert),
        "holdout_ok": bool(o_hok.value),
        "tier_ok": bool(o_tok.value),
        "uses": o_uses.value,
        "budget": o_bud.value,
        "train_taint": bool(o_taint.value),
    }


def golden_check_st2_ville_native(inp: Mapping[str, Any], lib_path: Path | None = None) -> dict[str, Any]:
    lib = load_native_lib(lib_path)
    cert = int(
        lib.sc_golden_check_st2_ville(
            int(inp["live_wealth"]),
            int(inp["scale"]),
            int(inp["alpha_num"]),
            int(inp["alpha_den"]),
            1 if inp["used_running_max"] else 0,
        )
    )
    return {"certified": bool(cert)}


def golden_check_st2_two_look_native(inp: Mapping[str, Any], lib_path: Path | None = None) -> dict[str, Any]:
    lib = load_native_lib(lib_path)
    o_num = ctypes.c_uint64()
    o_den = ctypes.c_uint64()
    cert = int(
        lib.sc_golden_check_st2_two_look(
            int(inp["alpha_num"]), int(inp["alpha_den"]), ctypes.byref(o_num), ctypes.byref(o_den)
        )
    )
    return {"fwer_num": o_num.value, "fwer_den": o_den.value, "certified": bool(cert)}


def golden_check_st3_native(inp: Mapping[str, Any], lib_path: Path | None = None) -> dict[str, Any]:
    lib = load_native_lib(lib_path)
    cids = array.array("q", [int(x) for x in inp["cluster_ids"]])
    gammas = array.array("Q", [int(x) for x in inp["gammas"]])
    o_dup = ctypes.c_int32()
    o_spok = ctypes.c_int32()
    o_spsum = ctypes.c_uint64()
    o_deff = ctypes.c_uint64()
    o_dcnt = ctypes.c_int32()
    cert = int(
        lib.sc_golden_check_st3(
            len(cids), _ptr_i64(cids), len(gammas), _ptr_u64(gammas),
            int(inp["spending_den"]), int(inp["m_dup"]),
            int(inp["rho_num"]), int(inp["rho_den"]),
            ctypes.byref(o_dup), ctypes.byref(o_spok), ctypes.byref(o_spsum),
            ctypes.byref(o_deff), ctypes.byref(o_dcnt),
        )
    )
    return {
        "certified": bool(cert),
        "has_duplicates": bool(o_dup.value),
        "spending_ok": bool(o_spok.value),
        "spending_sum": o_spsum.value,
        "deff_num": o_deff.value,
        "deff_den": int(inp["rho_den"]),
        "dedup_count": o_dcnt.value,
    }


def golden_check_st4_native(inp: Mapping[str, Any], lib_path: Path | None = None) -> dict[str, Any]:
    lib = load_native_lib(lib_path)
    wb = array.array("Q", [int(x) for x in inp["w_base"]])
    wc = array.array("Q", [int(x) for x in inp["w_cand"]])
    bnums = array.array("Q", [int(s["base_num"]) for s in inp["strata"]])
    cnums = array.array("Q", [int(s["cand_num"]) for s in inp["strata"]])
    nflags = array.array("i", [1 if x else 0 for x in inp["nan_flags"]])
    o_m, o_nr, o_nc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32()
    o_ab, o_ac = ctypes.c_uint64(), ctypes.c_uint64()
    cert = int(
        lib.sc_golden_check_st4(
            len(wb), _ptr_u64(wb), len(wc), _ptr_u64(wc),
            len(bnums), _ptr_u64(bnums), _ptr_u64(cnums),
            len(nflags), _ptr_i32(nflags),
            ctypes.byref(o_m), ctypes.byref(o_nr), ctypes.byref(o_nc),
            ctypes.byref(o_ab), ctypes.byref(o_ac),
        )
    )
    return {
        "certified": bool(cert),
        "matched_denom": bool(o_m.value),
        "all_nonreg": bool(o_nr.value),
        "nan_clean": bool(o_nc.value),
        "agg_base": o_ab.value,
        "agg_cand": o_ac.value,
    }


def golden_check_st5_native(inp: Mapping[str, Any], lib_path: Path | None = None) -> dict[str, Any]:
    lib = load_native_lib(lib_path)
    pkt = inp["packet"]
    sids = array.array("q", [int(s["span_id"]) for s in pkt])
    roles = array.array("i", [SpanRole(str(s["role"])).to_code() for s in pkt])
    sup = array.array("i", [1 if s["supports_claim"] else 0 for s in pkt])
    excl = array.array("i", [1 if s["has_exclude_directive"] else 0 for s in pkt])
    o_vv, o_nv, o_cc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32()
    o_cids = array.array("q", [0] * max(1, len(pkt)))
    cert = int(
        lib.sc_golden_check_st5(
            len(pkt), _ptr_i64(sids), _ptr_i32(roles), _ptr_i32(sup), _ptr_i32(excl),
            ctypes.byref(o_vv), ctypes.byref(o_nv), ctypes.byref(o_cc), _ptr_i64(o_cids),
        )
    )
    return {
        "certified": bool(cert),
        "verified_verdict": bool(o_vv.value),
        "naive_verdict": bool(o_nv.value),
        "cited_ids": [o_cids[i] for i in range(o_cc.value)],
    }
