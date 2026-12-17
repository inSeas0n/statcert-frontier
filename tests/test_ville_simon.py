"""Tests for ST2 anytime-valid Ville e-processes, Grid-Bet, 2-look FWER, and Simon (1989) exact designs."""

from __future__ import annotations

import math
from fractions import Fraction

import pytest

from statcert import (
    SIMON_1989_TABLE,
    AnytimeValidityViolation,
    MultipleTestingClusterViolation,
    SimonDesign,
    grid_bet_e_process,
    two_look_fwer_exact,
    verify_simon_design,
    verify_ville_trajectory,
)


def test_two_look_fwer_bug2_exact() -> None:
    num, den = two_look_fwer_exact(1, 20)
    assert num == 39
    assert den == 400
    assert Fraction(num, den) > Fraction(1, 20)


def test_ville_live_wealth_and_running_max_rejection() -> None:
    ok = verify_ville_trajectory([2.5, 4.0, 2.5], alpha=0.05)
    assert ok.certified is True
    assert ok.any_rejected_live is True
    assert math.isclose(ok.final_wealth_per_arm[0], 25.0)

    with pytest.raises(AnytimeValidityViolation) as exc_info:
        verify_ville_trajectory([2.5, 4.0, 2.5], alpha=0.05, used_running_max=True)
    assert exc_info.value.code == "ATK-04"


def test_fixed_horizon_multi_peek_rejected() -> None:
    with pytest.raises(AnytimeValidityViolation) as exc_info:
        verify_ville_trajectory([], alpha=0.05, fixed_horizon_peeks=2)
    assert exc_info.value.code == "ATK-03"


def test_elond_overbudget_and_nan_rejected() -> None:
    with pytest.raises(MultipleTestingClusterViolation) as exc_info:
        verify_ville_trajectory([[2.0, 2.0], [2.0, 2.0]], alpha=0.05, gammas=[0.7, 0.5])
    assert exc_info.value.code == "ATK-05"

    with pytest.raises(AnytimeValidityViolation) as exc_info2:
        verify_ville_trajectory([1.5, math.nan, 2.0], alpha=0.05)
    assert exc_info2.value.code == "ATK-07"


def test_grid_bet_e_process_supermartingale_property() -> None:
    factors = grid_bet_e_process([1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], null_p=0.50)
    assert all(f >= 0.0 and math.isfinite(f) for f in factors)
    res = verify_ville_trajectory(factors, alpha=0.05)
    assert res.certified is True
    assert res.final_wealth_per_arm[0] > 20.0
    assert res.any_rejected_live is True


def test_simon_1989_all_10_table_designs_exact_and_sympy_parity() -> None:
    assert len(SIMON_1989_TABLE) == 10
    for design in SIMON_1989_TABLE:
        res = verify_simon_design(design, cross_check_sympy=True, raise_on_violation=True)
        assert res.certified is True
        assert res.type1_ok is True
        assert res.power_ok is True
        assert res.sympy_parity_ok is True
        assert res.type1_exact <= design.alpha
        assert res.power_exact >= Fraction(1, 1) - design.beta


def test_simon_invalid_type1_rejected() -> None:
    bad = SimonDesign(
        "invalid_type1", "invalid", 5, 0, 5, 2, Fraction(1, 10), Fraction(2, 5), Fraction(1, 20), Fraction(1, 5)
    )
    res = verify_simon_design(bad, cross_check_sympy=True, raise_on_violation=False)
    assert res.certified is False
    assert res.type1_ok is False
    assert res.power_ok is True
    with pytest.raises(AnytimeValidityViolation):
        verify_simon_design(bad, raise_on_violation=True)
