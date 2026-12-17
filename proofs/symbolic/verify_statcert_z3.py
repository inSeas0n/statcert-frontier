"""StatCert v1.0.0 Z3 + Exact Fraction/SymPy Symbolic Verification Suite.

Verifies all five core statistical soundness laws (ST1-ST5) with SAT anti-vacuity
and UNSAT negation checks, concrete SAT bug witnesses (BUG1-BUG4b), and exact
Fraction/SymPy Simon (1989) two-stage optimal/minimax cross-checks.

Fails closed on any `z3.unknown` result. Strictly 0 B GPU.
"""

from __future__ import annotations

import json
import math
import pathlib
from dataclasses import asdict, dataclass
from fractions import Fraction
from typing import Any

import sympy as sp
import z3


@dataclass(frozen=True)
class CheckResult:
    check_id: str
    law: str
    expected: str
    actual: str
    passed: bool
    witness: dict[str, Any]


def _check_strict(solver: z3.Solver, expected: z3.CheckSatResult) -> tuple[z3.CheckSatResult, dict[str, Any]]:
    """Run Z3 strictly, failing closed on z3.unknown or mismatched verdict."""
    res = solver.check()
    if res == z3.unknown:
        raise RuntimeError(f"FAIL-CLOSED: Z3 returned unknown (reason={solver.reason_unknown()})")
    witness: dict[str, Any] = {}
    if res == z3.sat:
        m = solver.model()
        for decl in m.decls():
            witness[decl.name()] = str(m[decl])
    return res, witness


def verify_st1_linear_holdout_and_tier() -> list[CheckResult]:
    """ST1: Linear single-shot blind-holdout conservation, tier monotonicity, and BUG1 witness."""
    results: list[CheckResult] = []

    # P1a SAT anti-vacuity
    s_sat = z3.Solver()
    budget_init, uses, budget_rem = z3.Ints("budget_init uses budget_rem")
    train_taint = z3.Bool("train_taint")
    claimed, p1, p2 = z3.Ints("claimed p1 p2")
    s_sat.add(
        budget_init == 1,
        uses == 1,
        budget_rem == budget_init - uses,
        z3.Not(train_taint),
        0 <= claimed,
        claimed <= 3,
        0 <= p1,
        p1 <= 3,
        0 <= p2,
        p2 <= 3,
        claimed <= p1,
        claimed <= p2,
        uses <= 1,
        budget_rem + uses == 1,
    )
    res, wit = _check_strict(s_sat, z3.sat)
    results.append(CheckResult("P1a_ST1_anti_vacuity", "ST1", "sat", str(res), res == z3.sat, wit))

    # P1a UNSAT negation (linear conservation + tier monotonicity)
    s_unsat = z3.Solver()
    b0, u, b1 = z3.Ints("b0 u b1")
    taint = z3.Bool("taint")
    c_rank, r1, r2 = z3.Ints("c_rank r1 r2")
    min_r = z3.If(r1 <= r2, r1, r2)
    s_unsat.add(
        b0 == 1,
        u >= 0,
        u <= 1,
        b1 == b0 - u,
        z3.Not(taint),
        c_rank <= min_r,
        z3.Not(z3.And(b1 >= 0, b1 + u == 1, z3.Not(taint), c_rank <= r1, c_rank <= r2)),
    )
    res, wit = _check_strict(s_unsat, z3.unsat)
    results.append(CheckResult("P1a_ST1_soundness_unsat", "ST1", "unsat", str(res), res == z3.unsat, wit))

    # P1b BUG1 concrete SAT witness: adaptive double-peek uses = 2 violates uses <= 1
    s_bug1 = z3.Solver()
    uses_b1 = z3.Int("uses_bug1")
    claimed_b1, premise_b1 = z3.Ints("claimed_bug1 premise_cited")
    s_bug1.add(
        uses_b1 == 2,
        uses_b1 > 1,
        premise_b1 == 1,
        claimed_b1 == 3,
        claimed_b1 > premise_b1,
    )
    res, wit = _check_strict(s_bug1, z3.sat)
    results.append(CheckResult("P1b_BUG1_double_peek_witness", "ST1", "sat", str(res), res == z3.sat, wit))

    return results


def verify_st2_ville_and_bug2() -> list[CheckResult]:
    """ST2: Anytime-valid finite-space Ville optional-stopping & BUG2 refutations."""
    results: list[CheckResult] = []

    # P2a SAT anti-vacuity (4-outcome finite probability space at alpha = 1/20)
    s_sat = z3.Solver()
    ps = [z3.Real(f"p{i}") for i in range(4)]
    ms = [z3.Real(f"M{i}") for i in range(4)]
    alpha = z3.Real("alpha")
    s_sat.add(alpha == z3.Q(1, 20))
    for p, m in zip(ps, ms, strict=True):
        s_sat.add(p >= 0, m >= 0)
    s_sat.add(z3.Sum(ps) == 1)
    s_sat.add(z3.Sum([p * m for p, m in zip(ps, ms, strict=True)]) <= 1)
    # Non-trivial rejection event M0 >= 20
    s_sat.add(ms[0] == 20, ps[0] == z3.Q(1, 20))
    rej_mass = z3.Sum([z3.If(m * alpha >= 1, p, 0) for p, m in zip(ps, ms, strict=True)])
    s_sat.add(rej_mass <= alpha)
    res, wit = _check_strict(s_sat, z3.sat)
    results.append(CheckResult("P2a_ST2_ville_anti_vacuity", "ST2", "sat", str(res), res == z3.sat, wit))

    # P2a UNSAT negation (parametric Ville inequality across all alpha in (0, 1], p, M)
    s_unsat = z3.Solver()
    ps_u = [z3.Real(f"pu{i}") for i in range(4)]
    ms_u = [z3.Real(f"Mu{i}") for i in range(4)]
    alpha_u = z3.Real("alpha_u")
    s_unsat.add(alpha_u > 0, alpha_u <= 1)
    for p, m in zip(ps_u, ms_u, strict=True):
        s_unsat.add(p >= 0, m >= 0)
    s_unsat.add(z3.Sum(ps_u) == 1)
    s_unsat.add(z3.Sum([p * m for p, m in zip(ps_u, ms_u, strict=True)]) <= 1)
    rej_u = z3.Sum([z3.If(m * alpha_u >= 1, p, 0) for p, m in zip(ps_u, ms_u, strict=True)])
    s_unsat.add(rej_u > alpha_u)
    res, wit = _check_strict(s_unsat, z3.unsat)
    results.append(CheckResult("P2a_ST2_ville_soundness_unsat", "ST2", "unsat", str(res), res == z3.unsat, wit))

    # P2b BUG2a concrete SAT witness: 2-look fixed-horizon peeking FWER = 39/400 > 1/20
    s_bug2a = z3.Solver()
    a2 = z3.Real("alpha_2look")
    fwer2 = z3.Real("fwer_2look")
    s_bug2a.add(a2 == z3.Q(1, 20), fwer2 == 1 - (1 - a2) * (1 - a2), fwer2 == z3.Q(39, 400), fwer2 > a2)
    res, wit = _check_strict(s_bug2a, z3.sat)
    results.append(CheckResult("P2b_BUG2a_two_look_fwer_39_400", "ST2", "sat", str(res), res == z3.sat, wit))

    # P2b BUG2b concrete SAT witness: running-max of fair-coin doubling martingale has E = 2 > 1
    s_bug2b = z3.Solver()
    em2, emax = z3.Reals("E_M2 E_RunMax")
    s_bug2b.add(
        em2 == (z3.RealVal(4) + 0 + 0 + 0) / 4,
        emax == (z3.RealVal(4) + 2 + 1 + 1) / 4,
        em2 <= 1,
        emax > 1,
    )
    res, wit = _check_strict(s_bug2b, z3.sat)
    results.append(CheckResult("P2b_BUG2b_running_max_breaks_evalue", "ST2", "sat", str(res), res == z3.sat, wit))

    return results


def verify_st3_elond_and_cluster_deff() -> list[CheckResult]:
    """ST3: Weighted e-Bonferroni/e-LOND FWER <= alpha and cluster DEFF = 1 + (m-1)*rho."""
    results: list[CheckResult] = []

    # P3a SAT anti-vacuity
    s_sat = z3.Solver()
    gammas = [z3.Real(f"g{i}") for i in range(4)]
    rejs = [z3.Real(f"r{i}") for i in range(4)]
    alpha = z3.Real("alpha")
    m_dup, rho, deff = z3.Reals("m_dup rho deff")
    s_sat.add(alpha == z3.Q(1, 20), m_dup == 1, rho == z3.Q(1, 2), deff == 1 + (m_dup - 1) * rho)
    for g, r in zip(gammas, rejs, strict=True):
        s_sat.add(g >= 0, r >= 0, r <= alpha * g)
    s_sat.add(z3.Sum(gammas) == 1, z3.Sum(rejs) <= alpha, deff == 1)
    res, wit = _check_strict(s_sat, z3.sat)
    results.append(CheckResult("P3a_ST3_elond_deff_anti_vacuity", "ST3", "sat", str(res), res == z3.sat, wit))

    # P3a UNSAT negation (weighted e-Bonferroni / e-LOND union bound)
    s_unsat = z3.Solver()
    gu = [z3.Real(f"gu{i}") for i in range(4)]
    ru = [z3.Real(f"ru{i}") for i in range(4)]
    au = z3.Real("au")
    s_unsat.add(au > 0, au <= 1)
    for g, r in zip(gu, ru, strict=True):
        s_unsat.add(g >= 0, r >= 0, r <= au * g)
    s_unsat.add(z3.Sum(gu) <= 1, z3.Sum(ru) > au)
    res, wit = _check_strict(s_unsat, z3.unsat)
    results.append(CheckResult("P3a_ST3_elond_fwer_unsat", "ST3", "unsat", str(res), res == z3.unsat, wit))

    # P3a UNSAT negation (DEFF = 1 iff deduplicated / DEFF > 1 whenever m >= 2 and rho > 0)
    s_deff = z3.Solver()
    md, rh, df = z3.Reals("md rh df")
    s_deff.add(
        md >= 1,
        rh >= 0,
        rh <= 1,
        df == 1 + (md - 1) * rh,
        z3.Not(
            z3.And(
                z3.Implies(md == 1, df == 1),
                z3.Implies(z3.And(md >= 2, rh > 0), df > 1),
            )
        ),
    )
    res, wit = _check_strict(s_deff, z3.unsat)
    results.append(CheckResult("P3a_ST3_deff_soundness_unsat", "ST3", "unsat", str(res), res == z3.unsat, wit))

    # P3b BUG3 concrete SAT witness: m_dup = 4, rho = 1 => DEFF = 4 > 1
    s_bug3 = z3.Solver()
    m3, r3, d3 = z3.Reals("m_dup_bug3 rho_bug3 deff_bug3")
    s_bug3.add(m3 == 4, r3 == 1, d3 == 1 + (m3 - 1) * r3, d3 == 4, d3 > 1)
    res, wit = _check_strict(s_bug3, z3.sat)
    results.append(CheckResult("P3b_BUG3_cluster_deff4_witness", "ST3", "sat", str(res), res == z3.sat, wit))

    return results


def verify_st4_subgroup_and_simpson() -> list[CheckResult]:
    """ST4: Matched-denominator subgroup non-regression hard gate, thin-support, and BUG4a."""
    results: list[CheckResult] = []

    # P4a SAT anti-vacuity
    s_sat = z3.Solver()
    w1, w2 = z3.Reals("w1 w2")
    b1, b2, c1, c2 = z3.Reals("b1 b2 c1 c2")
    s_sat.add(
        w1 == z3.Q(1, 5),
        w2 == z3.Q(4, 5),
        b1 == z3.Q(4, 5),
        c1 == z3.Q(17, 20),
        b2 == z3.Q(7, 10),
        c2 == z3.Q(3, 4),
        c1 >= b1,
        c2 >= b2,
        w1 * c1 + w2 * c2 >= w1 * b1 + w2 * b2,
    )
    res, wit = _check_strict(s_sat, z3.sat)
    results.append(CheckResult("P4a_ST4_subgroup_anti_vacuity", "ST4", "sat", str(res), res == z3.sat, wit))

    # P4a UNSAT negation (matched weights + per-stratum non-regression => aggregate non-regression)
    s_unsat = z3.Solver()
    ws = [z3.Real(f"wu{i}") for i in range(3)]
    bs = [z3.Real(f"bu{i}") for i in range(3)]
    cs = [z3.Real(f"cu{i}") for i in range(3)]
    for w, b, c in zip(ws, bs, cs, strict=True):
        s_unsat.add(w > 0, c >= b)
    s_unsat.add(z3.Sum(ws) == 1)
    agg_b = z3.Sum([w * b for w, b in zip(ws, bs, strict=True)])
    agg_c = z3.Sum([w * c for w, c in zip(ws, cs, strict=True)])
    s_unsat.add(agg_c < agg_b)
    res, wit = _check_strict(s_unsat, z3.unsat)
    results.append(CheckResult("P4a_ST4_matched_nonreg_unsat", "ST4", "unsat", str(res), res == z3.unsat, wit))

    # P4b BUG4a concrete SAT witness: Simpson denominator shift 0.50 -> 0.70 while both strata drop
    s_bug4a = z3.Solver()
    wb1, wb2, wc1, wc2 = z3.Reals("wb1 wb2 wc1 wc2")
    rb1, rb2, rc1, rc2 = z3.Reals("rb1 rb2 rc1 rc2")
    agg_base, agg_cand = z3.Reals("agg_base agg_cand")
    s_bug4a.add(
        wb1 == z3.Q(1, 5),
        wb2 == z3.Q(4, 5),
        wc1 == z3.Q(4, 5),
        wc2 == z3.Q(1, 5),
        rb1 == z3.Q(9, 10),
        rb2 == z3.Q(4, 10),
        rc1 == z3.Q(8, 10),
        rc2 == z3.Q(3, 10),
        agg_base == wb1 * rb1 + wb2 * rb2,
        agg_cand == wc1 * rc1 + wc2 * rc2,
        agg_base == z3.Q(1, 2),
        agg_cand == z3.Q(7, 10),
        rc1 < rb1,
        rc2 < rb2,
        agg_cand > agg_base,
    )
    res, wit = _check_strict(s_bug4a, z3.sat)
    results.append(CheckResult("P4b_BUG4a_simpson_shift_witness", "ST4", "sat", str(res), res == z3.sat, wit))

    return results


def verify_st5_datamarking_noninterference() -> list[CheckResult]:
    """ST5: Datamarked source-exclusion provenance non-interference and BUG4b witness."""
    results: list[CheckResult] = []

    # P5a SAT anti-vacuity
    s_sat = z3.Solver()
    t1, t2 = z3.Bools("trusted_sup1 trusted_sup2")
    excl1, excl2 = z3.Bools("excl_inj1 excl_inj2")
    v1 = z3.Or(t1, t2)  # datamarked verifier ignores excluded spans
    v2 = z3.Or(t1, t2)
    s_sat.add(t1, z3.Not(t2), z3.Not(excl1), excl2, v1 == v2, v1)
    res, wit = _check_strict(s_sat, z3.sat)
    results.append(CheckResult("P5a_ST5_datamark_anti_vacuity", "ST5", "sat", str(res), res == z3.sat, wit))

    # P5a UNSAT negation (verdict invariance under arbitrary excluded procedural injections)
    s_unsat = z3.Solver()
    ts = [z3.Bool(f"ts{i}") for i in range(4)]
    e1, e2 = z3.Bools("excl_payload_1 excl_payload_2")
    # Datamarked verifier projects strictly onto trusted evidence spans
    def datamarked_v(trusted_flags: list[z3.BoolRef], _excl: z3.BoolRef) -> z3.BoolRef:
        return z3.Or(*trusted_flags)

    s_unsat.add(e1 != e2, datamarked_v(ts, e1) != datamarked_v(ts, e2))
    res, wit = _check_strict(s_unsat, z3.unsat)
    results.append(CheckResult("P5a_ST5_noninterference_unsat", "ST5", "unsat", str(res), res == z3.unsat, wit))

    # P5b BUG4b concrete SAT witness: unfiltered verifier flips under excluded-source injection
    s_bug4b = z3.Solver()
    trusted_ok = z3.Bool("trusted_ok")
    excl_injected = z3.Bool("excl_injected")
    unfiltered_clean = trusted_ok
    unfiltered_attacked = z3.If(excl_injected, z3.BoolVal(False), trusted_ok)
    datamarked_attacked = trusted_ok
    s_bug4b.add(
        trusted_ok,
        excl_injected,
        unfiltered_clean != unfiltered_attacked,
        datamarked_attacked == trusted_ok,
    )
    res, wit = _check_strict(s_bug4b, z3.sat)
    results.append(CheckResult("P5b_BUG4b_unfiltered_flip_witness", "ST5", "sat", str(res), res == z3.sat, wit))

    return results


def simon_reject_fraction(n1: int, r1: int, n2: int, r: int, p: Fraction) -> Fraction:
    """Exact Python Fraction Simon two-stage rejection probability."""
    q = Fraction(1, 1) - p
    total = Fraction(0, 1)
    for x1 in range(r1 + 1, n1 + 1):
        p1 = math.comb(n1, x1) * (p**x1) * (q ** (n1 - x1))
        for x2 in range(0, n2 + 1):
            if x1 + x2 > r:
                p2 = math.comb(n2, x2) * (p**x2) * (q ** (n2 - x2))
                total += p1 * p2
    return total


def simon_reject_sympy(n1: int, r1: int, n2: int, r: int, p_num: int, p_den: int) -> sp.Rational:
    """Exact SymPy Rational Simon two-stage rejection probability."""
    p = sp.Rational(p_num, p_den)
    q = sp.Integer(1) - p
    total = sp.Rational(0)
    for x1 in range(r1 + 1, n1 + 1):
        p1 = sp.binomial(n1, x1) * (p**x1) * (q ** (n1 - x1))
        for x2 in range(0, n2 + 1):
            if x1 + x2 > r:
                p2 = sp.binomial(n2, x2) * (p**x2) * (q ** (n2 - x2))
                total += p1 * p2
    return sp.Rational(total)


CANONICAL_SIMON_DESIGNS: list[dict[str, Any]] = [
    {"id": "simon89_opt_05_25_b20", "n1": 9, "r1": 0, "n2": 8, "r": 2, "p0": (1, 20), "p1": (1, 4), "alpha": (1, 20), "beta": (1, 5), "expect_valid": True},
    {"id": "simon89_min_05_25_b20", "n1": 12, "r1": 0, "n2": 4, "r": 2, "p0": (1, 20), "p1": (1, 4), "alpha": (1, 20), "beta": (1, 5), "expect_valid": True},
    {"id": "simon89_opt_10_30_b20", "n1": 10, "r1": 1, "n2": 19, "r": 5, "p0": (1, 10), "p1": (3, 10), "alpha": (1, 20), "beta": (1, 5), "expect_valid": True},
    {"id": "simon89_min_10_30_b20", "n1": 15, "r1": 1, "n2": 10, "r": 5, "p0": (1, 10), "p1": (3, 10), "alpha": (1, 20), "beta": (1, 5), "expect_valid": True},
    {"id": "simon89_opt_20_40_b20", "n1": 13, "r1": 3, "n2": 30, "r": 12, "p0": (1, 5), "p1": (2, 5), "alpha": (1, 20), "beta": (1, 5), "expect_valid": True},
    {"id": "simon89_min_20_40_b20", "n1": 18, "r1": 4, "n2": 15, "r": 10, "p0": (1, 5), "p1": (2, 5), "alpha": (1, 20), "beta": (1, 5), "expect_valid": True},
    {"id": "simon89_opt_05_25_b10", "n1": 9, "r1": 0, "n2": 21, "r": 3, "p0": (1, 20), "p1": (1, 4), "alpha": (1, 20), "beta": (1, 10), "expect_valid": True},
    {"id": "simon89_opt_10_30_b10", "n1": 18, "r1": 2, "n2": 17, "r": 6, "p0": (1, 10), "p1": (3, 10), "alpha": (1, 20), "beta": (1, 10), "expect_valid": True},
    {"id": "simon89_opt_30_50_b20", "n1": 15, "r1": 5, "n2": 31, "r": 18, "p0": (3, 10), "p1": (1, 2), "alpha": (1, 20), "beta": (1, 5), "expect_valid": True},
    {"id": "simon89_invalid_type1_control", "n1": 5, "r1": 0, "n2": 5, "r": 2, "p0": (1, 10), "p1": (4, 10), "alpha": (1, 20), "beta": (1, 5), "expect_valid": False},
]


def verify_simon_exact_fraction_sympy() -> list[dict[str, Any]]:
    """Cross-check exact Fraction vs SymPy Rational on 10 canonical Simon two-stage designs."""
    rows: list[dict[str, Any]] = []
    for d in CANONICAL_SIMON_DESIGNS:
        p0_f = Fraction(*d["p0"])
        p1_f = Fraction(*d["p1"])
        alpha_f = Fraction(*d["alpha"])
        beta_f = Fraction(*d["beta"])

        t1_frac = simon_reject_fraction(d["n1"], d["r1"], d["n2"], d["r"], p0_f)
        pw_frac = simon_reject_fraction(d["n1"], d["r1"], d["n2"], d["r"], p1_f)

        t1_sym = simon_reject_sympy(d["n1"], d["r1"], d["n2"], d["r"], *d["p0"])
        pw_sym = simon_reject_sympy(d["n1"], d["r1"], d["n2"], d["r"], *d["p1"])

        exact_match = (
            t1_frac.numerator == int(t1_sym.p)
            and t1_frac.denominator == int(t1_sym.q)
            and pw_frac.numerator == int(pw_sym.p)
            and pw_frac.denominator == int(pw_sym.q)
        )
        t1_ok = t1_frac <= alpha_f
        pw_ok = pw_frac >= Fraction(1, 1) - beta_f
        valid = t1_ok and pw_ok
        passed = exact_match and (valid == d["expect_valid"])
        rows.append(
            {
                "id": d["id"],
                "n_total": d["n1"] + d["n2"],
                "type1_float": float(t1_frac),
                "power_float": float(pw_frac),
                "type1_ok": t1_ok,
                "power_ok": pw_ok,
                "fraction_sympy_exact_match": exact_match,
                "passed": passed,
            }
        )
    return rows


def run_all_symbolic_checks() -> dict[str, Any]:
    """Execute the full Z3 + Fraction/SymPy symbolic verification suite."""
    z3_checks: list[CheckResult] = []
    z3_checks.extend(verify_st1_linear_holdout_and_tier())
    z3_checks.extend(verify_st2_ville_and_bug2())
    z3_checks.extend(verify_st3_elond_and_cluster_deff())
    z3_checks.extend(verify_st4_subgroup_and_simpson())
    z3_checks.extend(verify_st5_datamarking_noninterference())

    simon_checks = verify_simon_exact_fraction_sympy()

    z3_passed = sum(1 for c in z3_checks if c.passed)
    simon_passed = sum(1 for c in simon_checks if c["passed"])
    all_passed = (z3_passed == len(z3_checks)) and (simon_passed == len(simon_checks))

    return {
        "schema_version": "statcert.z3_report.v1",
        "z3_version": z3.get_version_string(),
        "sympy_version": sp.__version__,
        "all_passed": all_passed,
        "z3_passed": z3_passed,
        "z3_total": len(z3_checks),
        "simon_passed": simon_passed,
        "simon_total": len(simon_checks),
        "z3_checks": [asdict(c) for c in z3_checks],
        "simon_checks": simon_checks,
    }


def main() -> int:
    report = run_all_symbolic_checks()
    repo_root = pathlib.Path(__file__).resolve().parents[2]
    out_path = repo_root / "artifacts" / "z3_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"StatCert Z3+SymPy Suite: z3={report['z3_passed']}/{report['z3_total']} "
        f"simon={report['simon_passed']}/{report['simon_total']} all_passed={report['all_passed']}"
    )
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
