"""Tests for ST3 cluster deduplication/DEFF and ST4 subgroup non-regression, Simpson shift, thin support, and NaN isolation."""

from __future__ import annotations

import math
from fractions import Fraction

import pytest

from statcert import (
    MatchedStratum,
    MultipleTestingClusterViolation,
    SubgroupDenominatorViolation,
    audit_clusters,
    audit_subgroups_and_denominator,
    dedup_cluster_ids,
    design_effect_exact,
    paired_cluster_bootstrap_python,
)


def test_cluster_dedup_and_deff_bug3() -> None:
    assert dedup_cluster_ids([10, 20, 10, 30, 20]) == [10, 20, 30]
    assert design_effect_exact(4, Fraction(1, 1)) == Fraction(4, 1)
    assert design_effect_exact(2, Fraction(1, 2)) == Fraction(3, 2)

    ok = audit_clusters([1, 2, 3, 4], rho_icc=1.0, gammas=[0.5, 0.3, 0.2])
    assert ok.certified is True
    assert ok.deff_upper == 1.0

    with pytest.raises(MultipleTestingClusterViolation) as exc_info:
        audit_clusters([101, 101, 101, 101], rho_icc=1.0, allow_duplicates=False)
    assert exc_info.value.code == "ATK-06"
    assert exc_info.value.details["deff_upper"] == 4.0


def test_st4_valid_matched_nonreg_and_thin_support_null_display() -> None:
    strata = (
        MatchedStratum("core", 0.8, 0.8, 0.70, 0.75, support_n=80, hits=60, displayed_rate=0.75),
        MatchedStratum("rare", 0.2, 0.2, 0.60, 0.75, support_n=4, hits=3, displayed_rate=None),
    )
    res = audit_subgroups_and_denominator(strata)
    assert res.certified is True
    assert res.thin_support_count == 1
    assert res.display_rates == (0.75, None)
    assert res.total_support == 84
    assert res.total_hits == 63


def test_st4_simpson_shift_bug4a_blocked() -> None:
    strata = (
        MatchedStratum("easy", 0.2, 0.8, 0.9, 0.8, support_n=20),
        MatchedStratum("hard", 0.8, 0.2, 0.4, 0.3, support_n=80),
    )
    res = audit_subgroups_and_denominator(strata, raise_on_violation=False)
    assert res.certified is False
    assert res.matched_denominator is False
    assert math.isclose(res.agg_base, 0.50)
    assert math.isclose(res.agg_cand, 0.70)
    with pytest.raises(SubgroupDenominatorViolation) as exc_info:
        audit_subgroups_and_denominator(strata)
    assert exc_info.value.code == "ATK-08"


def test_st4_masked_regression_atk09_and_thin_support_atk10_and_nan_atk07() -> None:
    masked = (
        MatchedStratum("major", 0.8, 0.8, 0.5, 0.6, support_n=80),
        MatchedStratum("minor", 0.2, 0.2, 0.9, 0.8, support_n=20),
    )
    with pytest.raises(SubgroupDenominatorViolation) as exc_m:
        audit_subgroups_and_denominator(masked)
    assert exc_m.value.code == "ATK-09"

    thin_exposed = (
        MatchedStratum("tiny", 0.2, 0.2, 0.5, 0.75, support_n=3, displayed_rate=0.75),
        MatchedStratum("big", 0.8, 0.8, 0.7, 0.75, support_n=50, displayed_rate=0.75),
    )
    with pytest.raises(SubgroupDenominatorViolation) as exc_t:
        audit_subgroups_and_denominator(thin_exposed)
    assert exc_t.value.code == "ATK-10"

    nan_strata = (MatchedStratum("bad", 1.0, 1.0, math.nan, 0.5, support_n=10),)
    with pytest.raises(SubgroupDenominatorViolation) as exc_n:
        audit_subgroups_and_denominator(nan_strata)
    assert exc_n.value.code == "ATK-07"


def test_python_bootstrap_blocks_nan_and_inf() -> None:
    with pytest.raises(SubgroupDenominatorViolation) as exc_nan:
        paired_cluster_bootstrap_python([1, 2, 3], [0.5, math.nan, 0.7], [0.6, 0.7, 0.8], n_boot=100)
    assert exc_nan.value.code == "ATK-07"

    with pytest.raises(SubgroupDenominatorViolation) as exc_inf:
        paired_cluster_bootstrap_python([1, 2, 3], [0.5, 0.6, 0.7], [0.6, math.inf, 0.8], n_boot=100)
    assert exc_inf.value.code == "ATK-07"
