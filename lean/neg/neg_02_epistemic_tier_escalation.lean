import StatCert

/-!
Negative control 02 (`ST1` tier escalation): claiming a conclusion depending on a `Cited`
premise can be certified as `FormallyProved` MUST fail Lean kernel elaboration (`rc = 1`).
-/

open StatCert.StudyDesignIR

theorem neg_02_epistemic_tier_escalation :
    checkEpistemicTier .formallyProved [.formallyProved, .cited] = true := by
  decide
