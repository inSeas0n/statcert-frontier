import StatCert

/-!
Negative control 08 (`ATK-09`): claiming a weighted aggregate gain (`580 → 640`) excuses
a subgroup regression (`90 → 80`) under `allSubgroupsNonRegressing` MUST fail (`rc = 1`).
-/

open StatCert.SubgroupAndDenominator

theorem neg_08_subgroup_regression_masked :
    allSubgroupsNonRegressing
      [{ w := 8, baseNum := 50, candNum := 60 }, { w := 2, baseNum := 90, candNum := 80 }] = true := by
  decide
