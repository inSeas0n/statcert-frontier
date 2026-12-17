import StatCert

/-!
Negative control 05 (`ATK-05`): claiming over-budget online alpha-spending (`∑ γ_k = 115/100 > 1`)
passes the e-LOND alpha-spending gate MUST fail kernel elaboration (`rc = 1`).
-/

open StatCert.MultipleTestingAndCluster

theorem neg_05_overbudget_alpha_spending :
    checkAlphaSpending [60, 55] 100 = true := by
  decide
