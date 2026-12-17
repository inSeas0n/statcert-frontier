import StatCert

/-!
Negative control 01 (`BUG1`): claiming an adaptive double-peek holdout protocol (`uses = 2`)
satisfies single-shot linear holdout conservation MUST fail Lean kernel elaboration (`rc = 1`).
-/

open StatCert.StudyDesignIR

theorem neg_01_double_peek_holdout :
    checkHoldoutProtocol
      [.trainOn .train, .evalBlindHoldout, .tuneOn .dev, .evalBlindHoldout] = true := by
  decide
