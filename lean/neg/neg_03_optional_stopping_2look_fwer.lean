import StatCert

/-!
Negative control 03 (`BUG2a`): claiming 2-look independent fixed-horizon p-value peeking
at `α = 1/20` keeps FWER `≤ 1/20` (`39/400 ≤ 20/400`) MUST fail kernel elaboration (`rc = 1`).
-/

open StatCert.VilleAndSimon

theorem neg_03_optional_stopping_2look_fwer :
    twoLookFwerNum 1 20 * 20 ≤ 1 * (20 * 20) := by
  decide
