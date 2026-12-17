import StatCert

/-!
Negative control 04 (`BUG2b`): claiming the running maximum `max_{s≤2} M_s` of the fair-coin
doubling martingale preserves `E[M*_2] ≤ 1` (`8 ≤ 4`) MUST fail kernel elaboration (`rc = 1`).
-/

open StatCert.VilleAndSimon

theorem neg_04_running_max_evalue_not_valid :
    weightedSum uniform4 doublingRunMax omega4 ≤ 4 := by
  decide
