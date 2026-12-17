/-!
# StatCert.SubgroupAndDenominator — Law ST4 (Matched-Denominator Subgroup Non-Regression & Thin-Support)

Pure-`Init` Lean 4.37.0 formalization of:
- Matched-denominator subgroup non-regression hard gate (`∀ s, cand_s ≥ base_s → agg_cand ≥ agg_base`)
- Strict aggregate improvement preservation when at least one positive-weight stratum improves
- Refutation of aggregate-only masking of subgroup regressions (`ATK-09`)
- Refutation of `BUG4a` (`ATK-08`): Simpson denominator-shift mirage (`0.50 → 0.70` while both
  strata drop `0.9 → 0.8` and `0.4 → 0.3`)
- Thin-support (`n < 5`) `null`-display invariant without exclusion from full-denominator aggregates
- Cross-row `NaN` isolation hard gate (`ATK-07`).

All theorems are strictly constructive (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`).
-/

namespace StatCert.SubgroupAndDenominator

/-- One matched-denominator stratum with positive weight `w` and scaled baseline/candidate
scores `baseNum`, `candNum`. -/
structure MatchedStratum where
  w : Nat
  baseNum : Nat
  candNum : Nat
  deriving DecidableEq, Repr

/-- Weighted baseline aggregate numerator `∑ w_s * base_s`. -/
def weightedAggBase : List MatchedStratum → Nat
  | [] => 0
  | s :: ss => s.w * s.baseNum + weightedAggBase ss

/-- Weighted candidate aggregate numerator `∑ w_s * cand_s`. -/
def weightedAggCand : List MatchedStratum → Nat
  | [] => 0
  | s :: ss => s.w * s.candNum + weightedAggCand ss

/-- Hard per-stratum non-regression gate: every stratum must satisfy `baseNum ≤ candNum`. -/
def allSubgroupsNonRegressing : List MatchedStratum → Bool
  | [] => true
  | s :: ss => decide (s.baseNum ≤ s.candNum) && allSubgroupsNonRegressing ss

/-- Check all weights in a list are strictly positive. -/
def allWeightsPositive : List Nat → Bool
  | [] => true
  | w :: ws => decide (0 < w) && allWeightsPositive ws

/-- Matched-denominator equality check across baseline and candidate stratum weights. -/
def checkMatchedDenominators (wBase wCand : List Nat) : Bool :=
  decide (wBase = wCand) && allWeightsPositive wBase

/-- General shifted-denominator weighted score `∑ w_i * v_i`. -/
def dotWeighted : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, v :: vs => w * v + dotWeighted ws vs

/-- Law ST4a (Matched-Denominator Subgroup Non-Regression Gate):
If every stratum satisfies `baseNum ≤ candNum` under matched weights, then the aggregate
cannot regress (`weightedAggBase ≤ weightedAggCand`). -/
theorem st4_matched_denominator_nonregression (xs : List MatchedStratum)
    (hall : allSubgroupsNonRegressing xs = true) :
    weightedAggBase xs ≤ weightedAggCand xs := by
  induction xs with
  | nil =>
    exact Nat.le_refl 0
  | cons s ss ih =>
    have hpair := (Bool.and_eq_true _ _).mp hall
    have hle : s.baseNum ≤ s.candNum := of_decide_eq_true hpair.1
    have hhead : s.w * s.baseNum ≤ s.w * s.candNum := Nat.mul_le_mul_left s.w hle
    exact Nat.add_le_add hhead (ih hpair.2)

/-- Strict improvement preservation: if all strata are non-regressing and at least one
positive-weight stratum strictly improves, the matched aggregate strictly improves. -/
theorem st4_strict_improvement_preserved (xs : List MatchedStratum)
    (hall : allSubgroupsNonRegressing xs = true)
    (hex : ∃ s, s ∈ xs ∧ 0 < s.w ∧ s.baseNum < s.candNum) :
    weightedAggBase xs < weightedAggCand xs := by
  induction xs with
  | nil =>
    rcases hex with ⟨_, hmem, _, _⟩
    cases hmem
  | cons s ss ih =>
    have hpair := (Bool.and_eq_true _ _).mp hall
    have hle : s.baseNum ≤ s.candNum := of_decide_eq_true hpair.1
    rcases hex with ⟨t, hmem, hw, hlt⟩
    cases hmem with
    | head =>
      have hhead : s.w * s.baseNum < s.w * s.candNum := Nat.mul_lt_mul_of_pos_left hlt hw
      have htail : weightedAggBase ss ≤ weightedAggCand ss :=
        st4_matched_denominator_nonregression ss hpair.2
      exact Nat.add_lt_add_of_lt_of_le hhead htail
    | tail _ hmem' =>
      have hhead : s.w * s.baseNum ≤ s.w * s.candNum := Nat.mul_le_mul_left s.w hle
      have htail : weightedAggBase ss < weightedAggCand ss :=
        ih hpair.2 ⟨t, hmem', hw, hlt⟩
      exact Nat.add_lt_add_of_le_of_lt hhead htail

/-- Refutation of `ATK-09` (masked subgroup regression): weighted aggregate rises
(`580 < 640`) while stratum 2 regresses (`80 < 90`), caught fail-closed by the hard gate. -/
theorem atk09_masked_subgroup_regression_caught :
    let strata : List MatchedStratum :=
      [{ w := 8, baseNum := 50, candNum := 60 },
       { w := 2, baseNum := 90, candNum := 80 }]
    weightedAggBase strata < weightedAggCand strata ∧
    allSubgroupsNonRegressing strata = false := by
  decide

/-- Refutation of `BUG4a` (`ATK-08`, Simpson denominator-shift mirage):
shifting weights `(1, 4) → (4, 1)` lifts aggregate `25/50 (0.50) → 35/50 (0.70)`
even though every stratum drops (`9 → 8` and `4 → 3`). Caught by `checkMatchedDenominators`. -/
theorem bug4a_simpson_denominator_shift_refuted :
    let wBase := [1, 4]
    let wCand := [4, 1]
    let rBase := [9, 4]
    let rCand := [8, 3]
    dotWeighted wBase rBase = 25 ∧
    dotWeighted wCand rCand = 35 ∧
    dotWeighted wBase rBase < dotWeighted wCand rCand ∧
    (8 < 9 ∧ 3 < 4) ∧
    checkMatchedDenominators wBase wCand = false := by
  decide

/-! ### Thin-Support (`n < 5`) Display-Null & Full-Denominator Preservation + NaN Gate -/

/-- Display rate for a stratum `(n, hits)`: returns `none` (`null`) when `n < 5` (thin support),
otherwise `some (hits, n)`. -/
def displayStratumRate (n hits : Nat) : Option (Nat × Nat) :=
  match Nat.decLt n 5 with
  | isTrue _ => none
  | isFalse _ => some (hits, n)

/-- Full-denominator total support across all strata (including thin-support `n < 5`). -/
def totalSupport : List (Nat × Nat) → Nat
  | [] => 0
  | (n, _) :: rest => n + totalSupport rest

/-- Full-denominator total hits across all strata (including thin-support `n < 5`). -/
def totalHits : List (Nat × Nat) → Nat
  | [] => 0
  | (_, h) :: rest => h + totalHits rest

/-- Law ST4b (Thin-Support Null Display): any stratum with `n < 5` renders `none` (`null`). -/
theorem st4_thin_support_displays_none (n hits : Nat) (hthin : n < 5) :
    displayStratumRate n hits = none := by
  unfold displayStratumRate
  cases Nat.decLt n 5 with
  | isTrue _ => rfl
  | isFalse hnot => exact False.elim (hnot hthin)

/-- Adequate-support display: any stratum with `5 ≤ n` renders `some (hits, n)`. -/
theorem adequate_support_displays_some (n hits : Nat) (hadeq : 5 ≤ n) :
    displayStratumRate n hits = some (hits, n) := by
  unfold displayStratumRate
  cases Nat.decLt n 5 with
  | isTrue hlt => exact False.elim (Nat.not_lt_of_ge hadeq hlt)
  | isFalse _ => rfl

/-- Thin-support strata remain included in the full-denominator aggregate total. -/
theorem st4_thin_support_kept_in_total_denominator (n hits : Nat) (rest : List (Nat × Nat))
    (hpos : 0 < n) (hthin : n < 5) :
    displayStratumRate n hits = none ∧
    totalSupport rest < totalSupport ((n, hits) :: rest) := by
  refine ⟨st4_thin_support_displays_none n hits hthin, ?_⟩
  change totalSupport rest < n + totalSupport rest
  have hlt : 0 + totalSupport rest < n + totalSupport rest :=
    Nat.add_lt_add_right hpos (totalSupport rest)
  rw [Nat.zero_add] at hlt
  exact hlt

/-- Executable cross-row `NaN` isolation check (`true` iff zero `NaN` flags are present). -/
def checkNoNaN : List Bool → Bool
  | [] => true
  | b :: bs => !b && checkNoNaN bs

/-- Soundness of cross-row `NaN` isolation (`ATK-07`): `checkNoNaN = true` iff no row is `NaN`. -/
theorem st4_nan_isolation_sound (flags : List Bool) :
    checkNoNaN flags = true ↔ ∀ b, b ∈ flags → b = false := by
  induction flags with
  | nil =>
    constructor
    · intro _ _ hb; cases hb
    · intro _; rfl
  | cons x xs ih =>
    change (!x && checkNoNaN xs) = true ↔ ∀ b, b ∈ x :: xs → b = false
    constructor
    · intro h b hb
      have hpair := (Bool.and_eq_true _ _).mp h
      cases hb with
      | head =>
        cases x with
        | false => rfl
        | true => cases hpair.1
      | tail _ hmem => exact ih.mp hpair.2 b hmem
    · intro hall
      have hx : x = false := hall x List.mem_cons_self
      have hxs : checkNoNaN xs = true :=
        ih.mpr (fun b hb => hall b (List.mem_cons_of_mem x hb))
      rw [hx, hxs]
      rfl

/-- Combined executable Law ST4 gate: matched denominators, hard subgroup non-regression,
and zero cross-row `NaN` contamination. -/
def checkSubgroupAndDenominator (wBase wCand : List Nat)
    (strata : List MatchedStratum) (nanFlags : List Bool) : Bool :=
  checkMatchedDenominators wBase wCand &&
    allSubgroupsNonRegressing strata &&
    checkNoNaN nanFlags

end StatCert.SubgroupAndDenominator
