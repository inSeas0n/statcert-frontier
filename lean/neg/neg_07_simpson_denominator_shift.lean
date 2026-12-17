import StatCert

/-!
Negative control 07 (`BUG4a`): claiming the Simpson denominator shift `(1,4) → (4,1)`
passes matched-denominator subgroup certification MUST fail kernel elaboration (`rc = 1`).
-/

open StatCert.SubgroupAndDenominator

theorem neg_07_simpson_denominator_shift :
    checkSubgroupAndDenominator [1, 4] [4, 1]
      [{ w := 1, baseNum := 9, candNum := 8 }, { w := 4, baseNum := 4, candNum := 3 }]
      [false, false] = true := by
  decide
