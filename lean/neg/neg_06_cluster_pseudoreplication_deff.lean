import StatCert

/-!
Negative control 06 (`BUG3`): claiming duplicated cluster observations (`m = 4, ρ = 1`)
satisfy `DEFF ≤ 1` (`deffNum 4 1 1 ≤ 1`) MUST fail kernel elaboration (`rc = 1`).
-/

open StatCert.MultipleTestingAndCluster

theorem neg_06_cluster_pseudoreplication_deff :
    deffNum 4 1 1 ≤ 1 := by
  decide
