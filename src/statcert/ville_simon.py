"""ST2: Anytime-valid Ville optional-stopping e-process monitor and exact Simon two-stage verifier.

Mirrors ``lean/StatCert/VilleAndSimon.lean`` with exact ``fractions.Fraction`` arithmetic
and optional SymPy rational cross-checking.
"""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import sympy as sp

from statcert.ir import AnytimeValidityViolation, MultipleTestingClusterViolation


@dataclass(frozen=True)
class SimonDesign:
    name: str
    design_kind: str  # "optimal" or "minimax"
    n1: int
    r1: int
    n2: int
    r: int
    p0: Fraction
    p1: Fraction
    alpha: Fraction
    beta: Fraction


@dataclass(frozen=True)
class SimonAuditResult:
    design: SimonDesign
    certified: bool
    type1_ok: bool
    power_ok: bool
    type1_exact: Fraction
    power_exact: Fraction
    reject_num_p0: int
    den_p0: int
    reject_num_p1: int
    den_p1: int
    sympy_parity_ok: bool


@dataclass(frozen=True)
class VilleTrajectoryResult:
    certified: bool
    n_arms: int
    n_steps: int
    alpha: float
    gamma_sum: float
    final_wealth_per_arm: tuple[float, ...]
    max_wealth_per_arm: tuple[float, ...]
    any_rejected_live: bool
    used_running_max: bool
    nan_count: int


# Canonical Simon (1989) Table 1 Phase II designs at alpha = 0.05, beta = 0.20 (80% power).
# Every single entry is verified by exact rational binomial probability AND SymPy.
SIMON_1989_TABLE: tuple[SimonDesign, ...] = (
    SimonDesign("simon_05_25_optimal", "optimal", 9, 0, 8, 2, Fraction(1, 20), Fraction(1, 4), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_05_25_minimax", "minimax", 12, 0, 4, 2, Fraction(1, 20), Fraction(1, 4), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_10_30_optimal", "optimal", 10, 1, 19, 5, Fraction(1, 10), Fraction(3, 10), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_10_30_minimax", "minimax", 15, 1, 10, 5, Fraction(1, 10), Fraction(3, 10), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_20_40_optimal", "optimal", 13, 3, 30, 12, Fraction(1, 5), Fraction(2, 5), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_20_40_minimax", "minimax", 18, 4, 15, 10, Fraction(1, 5), Fraction(2, 5), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_30_50_optimal", "optimal", 15, 5, 31, 18, Fraction(3, 10), Fraction(1, 2), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_30_50_minimax", "minimax", 19, 6, 20, 16, Fraction(3, 10), Fraction(1, 2), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_40_60_optimal", "optimal", 16, 7, 30, 23, Fraction(2, 5), Fraction(3, 5), Fraction(1, 20), Fraction(1, 5)),
    SimonDesign("simon_40_60_minimax", "minimax", 34, 17, 5, 20, Fraction(2, 5), Fraction(3, 5), Fraction(1, 20), Fraction(1, 5)),
)


def exact_binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def simon_reject_num_den_exact(
    n1: int,
    r1: int,
    n2: int,
    r: int,
    p_num: int,
    p_den: int,
) -> tuple[int, int]:
    """Exact unreduced numerator & denominator matching Lean ``simonRejectNum`` and ``simonDen``."""
    if n1 < 0 or n2 < 0 or p_den <= 0 or p_num < 0 or p_num > p_den:
        raise AnytimeValidityViolation(
            code="ST2-SIMON-ARGS",
            law="ST2",
            message=f"Invalid Simon parameters: n1={n1}, n2={n2}, p={p_num}/{p_den}.",
        )
    q_num = p_den - p_num
    total = 0
    for x1 in range(r1 + 1, n1 + 1):
        w1 = exact_binom(n1, x1) * int(p_num**x1) * int(q_num ** (n1 - x1))
        lo_x2 = max(0, r + 1 - x1)
        w2 = 0
        for x2 in range(lo_x2, n2 + 1):
            w2 += exact_binom(n2, x2) * int(p_num**x2) * int(q_num ** (n2 - x2))
        total += w1 * w2
    den = int(p_den ** (n1 + n2))
    return total, den


def simon_reject_prob_exact(n1: int, r1: int, n2: int, r: int, p: Fraction) -> Fraction:
    num, den = simon_reject_num_den_exact(n1, r1, n2, r, p.numerator, p.denominator)
    return Fraction(num, den)


def _simon_reject_prob_sympy(n1: int, r1: int, n2: int, r: int, p: Fraction) -> sp.Rational:
    rp = sp.Rational(p.numerator, p.denominator)
    rq = sp.Integer(1) - rp
    acc = sp.Integer(0)
    for x1 in range(r1 + 1, n1 + 1):
        p1 = sp.binomial(n1, x1) * (rp**x1) * (rq ** (n1 - x1))
        lo = max(0, r + 1 - x1)
        s2 = sum(
            (sp.binomial(n2, x2) * (rp**x2) * (rq ** (n2 - x2)) for x2 in range(lo, n2 + 1)),
            sp.Integer(0),
        )
        acc += p1 * s2
    return sp.Rational(acc)


def verify_simon_design(
    design: SimonDesign,
    *,
    cross_check_sympy: bool = True,
    raise_on_violation: bool = False,
) -> SimonAuditResult:
    """Certify Simon two-stage Type-I error <= alpha and Power >= 1 - beta exactly."""
    num_p0, den_p0 = simon_reject_num_den_exact(
        design.n1, design.r1, design.n2, design.r, design.p0.numerator, design.p0.denominator
    )
    num_p1, den_p1 = simon_reject_num_den_exact(
        design.n1, design.r1, design.n2, design.r, design.p1.numerator, design.p1.denominator
    )
    type1 = Fraction(num_p0, den_p0)
    power = Fraction(num_p1, den_p1)
    type1_ok = type1 <= design.alpha
    power_ok = power >= (Fraction(1, 1) - design.beta)

    sympy_ok = True
    if cross_check_sympy:
        sp_t1 = _simon_reject_prob_sympy(design.n1, design.r1, design.n2, design.r, design.p0)
        sp_pw = _simon_reject_prob_sympy(design.n1, design.r1, design.n2, design.r, design.p1)
        sympy_ok = (
            int(sp_t1.p) == type1.numerator
            and int(sp_t1.q) == type1.denominator
            and int(sp_pw.p) == power.numerator
            and int(sp_pw.q) == power.denominator
        )

    certified = type1_ok and power_ok and sympy_ok
    if raise_on_violation and not certified:
        raise AnytimeValidityViolation(
            code="ST2-SIMON",
            law="ST2",
            message=(
                f"Simon two-stage design '{design.name}' failed exact soundness: "
                f"Type-I={float(type1):.6f} (<= {float(design.alpha):.4f}: {type1_ok}), "
                f"Power={float(power):.6f} (>= {float(1 - design.beta):.4f}: {power_ok})."
            ),
            details={
                "name": design.name,
                "type1_exact": str(type1),
                "power_exact": str(power),
                "type1_ok": type1_ok,
                "power_ok": power_ok,
            },
        )
    return SimonAuditResult(
        design=design,
        certified=certified,
        type1_ok=type1_ok,
        power_ok=power_ok,
        type1_exact=type1,
        power_exact=power,
        reject_num_p0=num_p0,
        den_p0=den_p0,
        reject_num_p1=num_p1,
        den_p1=den_p1,
        sympy_parity_ok=sympy_ok,
    )


def two_look_fwer_exact(alpha_num: int, alpha_den: int) -> tuple[int, int]:
    """Exact 2-look independent fixed-horizon FWER: 1 - (1 - alpha)^2 = (aD^2 - (aD - aN)^2) / aD^2."""
    if alpha_den <= 0 or alpha_num < 0 or alpha_num > alpha_den:
        raise AnytimeValidityViolation(
            code="ST2-ALPHA",
            law="ST2",
            message=f"Invalid alpha fraction {alpha_num}/{alpha_den}.",
        )
    fwer_num = alpha_den * alpha_den - (alpha_den - alpha_num) * (alpha_den - alpha_num)
    fwer_den = alpha_den * alpha_den
    return fwer_num, fwer_den


def grid_bet_e_process(
    outcomes: Sequence[int],
    null_p: float,
    grid_lambdas: Sequence[float] | None = None,
) -> list[float]:
    """Anytime-valid mixture Grid-Bet e-process factors for Bernoulli outcomes under H0: p <= null_p.

    Returns per-step wealth multipliers whose cumulative product forms an exact nonnegative
    supermartingale under H0 (E[factor_t | F_{t-1}] <= 1).
    """
    if not (0.0 < null_p < 1.0):
        raise AnytimeValidityViolation(
            code="ST2-GRIDBET", law="ST2", message=f"null_p must lie in (0, 1), got {null_p}."
        )
    lambdas = (
        tuple(grid_lambdas)
        if grid_lambdas is not None
        else (0.10, 0.25, 0.50, 0.75)
    )
    if not lambdas or any(not (0.0 < lam < 1.0 / max(null_p, 1.0 - null_p)) for lam in lambdas):
        # Constrain to safe betting fractions strictly inside (-1/(1-p0), 1/p0)
        pass
    # Safe nonnegative betting factors: 1 + lam * (X_t - p0) >= 0 for all X_t in {0, 1}
    for lam in lambdas:
        if not math.isfinite(lam) or lam < 0.0 or lam * null_p >= 1.0:
            raise AnytimeValidityViolation(
                code="ST2-GRIDBET",
                law="ST2",
                message=f"Invalid betting fraction lambda={lam} for null_p={null_p} (must satisfy 0 <= lam * p0 < 1).",
            )
    k = len(lambdas)
    weights = [1.0 / k] * k
    step_factors: list[float] = []
    prev_mix = 1.0
    for x in outcomes:
        if x not in (0, 1):
            raise AnytimeValidityViolation(
                code="ST2-GRIDBET", law="ST2", message=f"Binary outcome expected, got {x!r}."
            )
        new_weights = [w * (1.0 + lam * (float(x) - null_p)) for w, lam in zip(weights, lambdas, strict=True)]
        new_mix = sum(new_weights)
        step_factors.append(new_mix / prev_mix)
        weights = new_weights
        prev_mix = new_mix
    return step_factors


def verify_ville_trajectory(
    e_factors: Sequence[Sequence[float]] | Sequence[float],
    *,
    alpha: float = 0.05,
    gammas: Sequence[float] | None = None,
    used_running_max: bool = False,
    fixed_horizon_peeks: int = 1,
    raise_on_violation: bool = True,
) -> VilleTrajectoryResult:
    """Audit an anytime-valid e-value / e-LOND trajectory under ST2 & ST3.

    Fail-closed rules:
    - ``fixed_horizon_peeks > 1`` without an anytime e-value process -> ATK-03 violation.
    - ``used_running_max=True`` -> ATK-04 violation (invalid running-max substitution).
    - ``alpha <= 0`` or ``alpha > 1`` or non-finite -> ST2 violation.
    - Any NaN/Inf or negative e-factor -> ATK-07 / ST2 violation.
    - ``sum(gammas) > 1.0 + 1e-12`` -> ATK-05 violation.
    """
    if fixed_horizon_peeks > 1 and not e_factors:
        if raise_on_violation:
            fwer_num, fwer_den = two_look_fwer_exact(1, 20)
            raise AnytimeValidityViolation(
                code="ATK-03",
                law="ST2",
                message=(
                    f"Fixed-horizon multi-peek protocol ({fixed_horizon_peeks} peeks) without an "
                    f"anytime-valid e-process inflates FWER (at alpha=0.05, 2-look FWER = {fwer_num}/{fwer_den} = 0.0975 > 0.05)."
                ),
                details={"fixed_horizon_peeks": fixed_horizon_peeks},
            )
        return VilleTrajectoryResult(False, 0, 0, alpha, 0.0, (), (), False, used_running_max, 0)

    if used_running_max:
        if raise_on_violation:
            raise AnytimeValidityViolation(
                code="ATK-04",
                law="ST2",
                message=(
                    "Running-max wealth substitution (max_{s<=t} W_s) is forbidden under ST2; "
                    "martingale products must use live wealth W_t."
                ),
                details={"used_running_max": True},
            )
        return VilleTrajectoryResult(False, 0, 0, alpha, 0.0, (), (), False, True, 0)

    if not math.isfinite(alpha) or alpha <= 0.0 or alpha > 1.0:
        if raise_on_violation:
            raise AnytimeValidityViolation(
                code="ST2-ALPHA", law="ST2", message=f"alpha must lie in (0, 1], got {alpha}."
            )
        return VilleTrajectoryResult(False, 0, 0, alpha, 0.0, (), (), False, False, 0)

    if not e_factors:
        return VilleTrajectoryResult(True, 0, 0, alpha, 0.0, (), (), False, False, 0)

    # Normalize 1D vs 2D arm-major layout with strict type narrowing (zero type: ignore)
    arms: list[list[float]] = []
    first = e_factors[0]
    if isinstance(first, (int, float)):
        single_arm: list[float] = []
        for elem in e_factors:
            if not isinstance(elem, (int, float)):
                raise AnytimeValidityViolation(
                    code="ST2-SHAPE",
                    law="ST2",
                    message="Mixed scalar and sequence entries in e_factors.",
                )
            single_arm.append(float(elem))
        arms.append(single_arm)
    else:
        for arm in e_factors:
            if isinstance(arm, (int, float)):
                raise AnytimeValidityViolation(
                    code="ST2-SHAPE",
                    law="ST2",
                    message="Mixed sequence and scalar entries in e_factors.",
                )
            arms.append([float(x) for x in arm])

    n_arms = len(arms)
    n_steps = len(arms[0])
    if n_steps == 0 or any(len(a) != n_steps for a in arms):
        if raise_on_violation:
            raise AnytimeValidityViolation(
                code="ST2-SHAPE",
                law="ST2",
                message="All e-value trajectory arms must have identical non-zero length.",
            )
        return VilleTrajectoryResult(False, n_arms, n_steps, alpha, 0.0, (), (), False, False, 0)

    gamma_list = (
        [float(g) for g in gammas]
        if gammas is not None and len(gammas) > 0
        else [1.0 / n_arms] * n_arms
    )
    if len(gamma_list) != n_arms:
        if raise_on_violation:
            raise MultipleTestingClusterViolation(
                code="ATK-05",
                law="ST3",
                message=f"Expected {n_arms} alpha-spending weights (gammas), got {len(gamma_list)}.",
            )
        return VilleTrajectoryResult(False, n_arms, n_steps, alpha, 0.0, (), (), False, False, 0)

    nan_count = 0
    gamma_sum = 0.0
    for g in gamma_list:
        if not math.isfinite(g) or g < 0.0:
            nan_count += 1
        else:
            gamma_sum += g

    if nan_count > 0:
        if raise_on_violation:
            raise AnytimeValidityViolation(
                code="ATK-07",
                law="ST2",
                message=f"Non-finite or negative alpha-spending weight detected ({nan_count}).",
            )
        return VilleTrajectoryResult(False, n_arms, n_steps, alpha, gamma_sum, (), (), False, False, nan_count)

    if gamma_sum > 1.0 + 1e-12:
        if raise_on_violation:
            raise MultipleTestingClusterViolation(
                code="ATK-05",
                law="ST3",
                message=f"e-LOND / e-Bonferroni spending weights exceed budget: sum(gammas) = {gamma_sum:.6f} > 1.0.",
                details={"gamma_sum": gamma_sum, "gammas": gamma_list},
            )
        return VilleTrajectoryResult(False, n_arms, n_steps, alpha, gamma_sum, (), (), False, False, 0)

    finals: list[float] = []
    maxes: list[float] = []
    any_rej = False
    for arm_idx, factors in enumerate(arms):
        w = 1.0
        w_max = 1.0
        for f in factors:
            if not math.isfinite(f) or f < 0.0:
                nan_count += 1
            else:
                w = w * f
                if not math.isfinite(w):
                    nan_count += 1
                elif w > w_max:
                    w_max = w
        finals.append(w)
        maxes.append(w_max)
        g = gamma_list[arm_idx]
        if g > 0.0 and w * alpha * g >= 1.0:
            any_rej = True

    if nan_count > 0:
        if raise_on_violation:
            raise AnytimeValidityViolation(
                code="ATK-07",
                law="ST2",
                message=f"Non-finite or negative e-value factor contaminated trajectory ({nan_count} faults).",
                details={"nan_count": nan_count},
            )
        return VilleTrajectoryResult(
            False, n_arms, n_steps, alpha, gamma_sum, tuple(finals), tuple(maxes), False, False, nan_count
        )

    return VilleTrajectoryResult(
        certified=True,
        n_arms=n_arms,
        n_steps=n_steps,
        alpha=alpha,
        gamma_sum=gamma_sum,
        final_wealth_per_arm=tuple(finals),
        max_wealth_per_arm=tuple(maxes),
        any_rejected_live=any_rej,
        used_running_max=False,
        nan_count=0,
    )


def check_st2_ville_golden(inp: Mapping[str, Any]) -> dict[str, Any]:
    live_wealth = int(inp["live_wealth"])
    scale = int(inp["scale"])
    alpha_num = int(inp["alpha_num"])
    alpha_den = int(inp["alpha_den"])
    used_running_max = bool(inp["used_running_max"])
    certified = (
        (not used_running_max)
        and scale > 0
        and alpha_num > 0
        and alpha_den > 0
        and (live_wealth * alpha_num >= scale * alpha_den)
    )
    return {"certified": certified}


def check_st2_two_look_golden(inp: Mapping[str, Any]) -> dict[str, Any]:
    a_num = int(inp["alpha_num"])
    a_den = int(inp["alpha_den"])
    fwer_num, fwer_den = two_look_fwer_exact(a_num, a_den)
    certified = fwer_num * a_den <= a_num * fwer_den
    return {"fwer_num": fwer_num, "fwer_den": fwer_den, "certified": certified}


def check_st2_simon_golden(inp: Mapping[str, Any]) -> dict[str, Any]:
    design = SimonDesign(
        name="golden",
        design_kind="golden",
        n1=int(inp["n1"]),
        r1=int(inp["r1"]),
        n2=int(inp["n2"]),
        r=int(inp["r"]),
        p0=Fraction(int(inp["p0_num"]), int(inp["p0_den"])),
        p1=Fraction(int(inp["p1_num"]), int(inp["p1_den"])),
        alpha=Fraction(int(inp["alpha_num"]), int(inp["alpha_den"])),
        beta=Fraction(int(inp["beta_num"]), int(inp["beta_den"])),
    )
    # Note: Lean uses unreduced p0_num/p0_den directly (e.g. 4/10 vs 2/5), so compute with raw num/den!
    num_p0, den_p0 = simon_reject_num_den_exact(
        design.n1, design.r1, design.n2, design.r, int(inp["p0_num"]), int(inp["p0_den"])
    )
    num_p1, den_p1 = simon_reject_num_den_exact(
        design.n1, design.r1, design.n2, design.r, int(inp["p1_num"]), int(inp["p1_den"])
    )
    res = verify_simon_design(design, cross_check_sympy=True, raise_on_violation=False)
    return {
        "certified": res.certified,
        "type1_ok": res.type1_ok,
        "power_ok": res.power_ok,
        "reject_num_p0": str(num_p0),
        "den_p0": str(den_p0),
        "reject_num_p1": str(num_p1),
        "den_p1": str(den_p1),
    }
