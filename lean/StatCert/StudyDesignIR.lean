/-!
# StatCert.StudyDesignIR — Law ST1 (Linear Blind-Holdout Conservation & Epistemic-Tier Monotonicity)

Pure-`Init` Lean 4.37.0 formalization of:
- Dataset split roles (`SplitRole`: `train`, `dev`, `blindHoldout`)
- Ordered epistemic guarantee tiers (`EpistemicTier`: `authorDeclared < cited < conditional < formallyProved`)
- Linear single-shot blind-holdout budget conservation (`HoldoutToken`: `budget = 1 → 0`, `uses ≤ 1`,
  zero holdout-to-train/tune taint)
- Epistemic-tier monotonicity forbidding silent tier escalation above any premise
- Refutation of `BUG1` (adaptive double-peeking `uses = 2`) and constructive inhabitation witnesses.

All theorems are strictly constructive (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`).
-/

namespace StatCert.StudyDesignIR

/-- Dataset split role in a statistical study protocol. -/
inductive SplitRole where
  | train
  | dev
  | blindHoldout
  deriving DecidableEq, Repr

/-- Ordered epistemic guarantee tier (arXiv:2611.30021). -/
inductive EpistemicTier where
  | authorDeclared
  | cited
  | conditional
  | formallyProved
  deriving DecidableEq, Repr

/-- Monotone numeric rank for `EpistemicTier`: `0 < 1 < 2 < 3`. -/
def EpistemicTier.rank : EpistemicTier → Nat
  | .authorDeclared => 0
  | .cited => 1
  | .conditional => 2
  | .formallyProved => 3

/-- Partial order on epistemic tiers induced by `rank`. -/
def EpistemicTier.le (a b : EpistemicTier) : Prop :=
  a.rank ≤ b.rank

/-- Meet (minimum) of two epistemic tiers. -/
def EpistemicTier.minTier (a b : EpistemicTier) : EpistemicTier :=
  match Nat.decLe a.rank b.rank with
  | isTrue _ => a
  | isFalse _ => b

/-- Greatest lower bound of a list of premise epistemic tiers (`[]` is axiomatically closed). -/
def premisesTier : List EpistemicTier → EpistemicTier
  | [] => .formallyProved
  | t :: ts => EpistemicTier.minTier t (premisesTier ts)

/-- Executable epistemic-tier derivation check (forbids silent escalation). -/
def checkEpistemicTier (claimed : EpistemicTier) (premises : List EpistemicTier) : Bool :=
  decide (claimed.rank ≤ (premisesTier premises).rank)

/-- Linear resource token tracking blind-holdout single-shot budget and taint. -/
structure HoldoutToken where
  budget : Nat
  uses : Nat
  sealed : Bool
  trainTaint : Bool
  deriving DecidableEq, Repr

/-- Fresh unconsumed blind-holdout token (`budget = 1, uses = 0, sealed = false, trainTaint = false`). -/
def HoldoutToken.fresh : HoldoutToken :=
  { budget := 1, uses := 0, sealed := false, trainTaint := false }

/-- Protocol actions touching dataset splits. -/
inductive ProtocolAction where
  | trainOn (role : SplitRole)
  | tuneOn (role : SplitRole)
  | evalBlindHoldout
  deriving DecidableEq, Repr

/-- Single linear state transition on `HoldoutToken` (non-overlapping constructive match). -/
def HoldoutToken.step (tok : HoldoutToken) (act : ProtocolAction) : HoldoutToken :=
  match act with
  | .trainOn .train => tok
  | .trainOn .dev => tok
  | .trainOn .blindHoldout => { tok with trainTaint := true }
  | .tuneOn .train => tok
  | .tuneOn .dev => tok
  | .tuneOn .blindHoldout => { tok with trainTaint := true }
  | .evalBlindHoldout =>
      match tok.budget with
      | 0 => { tok with uses := tok.uses + 1, sealed := true }
      | b + 1 => { tok with budget := b, uses := tok.uses + 1, sealed := true }

/-- Execute a list of protocol actions from an initial holdout token. -/
def HoldoutToken.run (tok : HoldoutToken) (acts : List ProtocolAction) : HoldoutToken :=
  acts.foldl HoldoutToken.step tok

/-- Count blind-holdout evaluations in a protocol action trace. -/
def countHoldoutEvals : List ProtocolAction → Nat
  | [] => 0
  | .trainOn _ :: rest => countHoldoutEvals rest
  | .tuneOn _ :: rest => countHoldoutEvals rest
  | .evalBlindHoldout :: rest => 1 + countHoldoutEvals rest

/-- Predicate checking whether any action taints training or tuning with blind-holdout data. -/
def hasHoldoutTaint : List ProtocolAction → Bool
  | [] => false
  | .trainOn .train :: rest => hasHoldoutTaint rest
  | .trainOn .dev :: rest => hasHoldoutTaint rest
  | .trainOn .blindHoldout :: _ => true
  | .tuneOn .train :: rest => hasHoldoutTaint rest
  | .tuneOn .dev :: rest => hasHoldoutTaint rest
  | .tuneOn .blindHoldout :: _ => true
  | .evalBlindHoldout :: rest => hasHoldoutTaint rest

/-- Executable Law ST1 holdout-linearity verifier. -/
def checkHoldoutProtocol (acts : List ProtocolAction) : Bool :=
  let tok := HoldoutToken.run HoldoutToken.fresh acts
  decide (tok.uses ≤ 1) && !tok.trainTaint && decide (tok.budget + tok.uses = 1)

/-- Combined Law ST1 study-design IR checker (holdout linearity + epistemic-tier monotonicity). -/
def checkStudyDesignIR (acts : List ProtocolAction)
    (claimed : EpistemicTier) (premises : List EpistemicTier) : Bool :=
  checkHoldoutProtocol acts && checkEpistemicTier claimed premises

/-! ### Epistemic-Tier Order & Monotonicity Theorems -/

theorem epistemicTier_le_refl (a : EpistemicTier) : a.le a :=
  Nat.le_refl a.rank

theorem epistemicTier_le_trans {a b c : EpistemicTier}
    (hab : a.le b) (hbc : b.le c) : a.le c :=
  Nat.le_trans hab hbc

theorem epistemicTier_le_antisymm {a b : EpistemicTier}
    (hab : a.le b) (hba : b.le a) : a = b := by
  have heq : a.rank = b.rank := Nat.le_antisymm hab hba
  cases a <;> cases b <;> first | rfl | cases heq

theorem minTier_rank_le_left (a b : EpistemicTier) :
    (EpistemicTier.minTier a b).rank ≤ a.rank := by
  unfold EpistemicTier.minTier
  cases h : Nat.decLe a.rank b.rank with
  | isTrue _ => exact Nat.le_refl a.rank
  | isFalse hnot => exact Nat.le_of_lt (Nat.lt_of_not_ge hnot)

theorem minTier_rank_le_right (a b : EpistemicTier) :
    (EpistemicTier.minTier a b).rank ≤ b.rank := by
  unfold EpistemicTier.minTier
  cases h : Nat.decLe a.rank b.rank with
  | isTrue hle => exact hle
  | isFalse _ => exact Nat.le_refl b.rank

theorem premisesTier_le_mem (ts : List EpistemicTier) (t : EpistemicTier) (ht : t ∈ ts) :
    (premisesTier ts).rank ≤ t.rank := by
  induction ts with
  | nil => cases ht
  | cons hd tl ih =>
    cases ht with
    | head => exact minTier_rank_le_left t (premisesTier tl)
    | tail _ hmem =>
      exact Nat.le_trans (minTier_rank_le_right hd (premisesTier tl)) (ih hmem)

/-- Law ST1b (Epistemic-Tier Monotonicity): any certified derived claim is bounded above
by the rank of every premise in its derivation. -/
theorem st1_epistemic_tier_monotonicity
    (claimed : EpistemicTier) (premises : List EpistemicTier)
    (hok : checkEpistemicTier claimed premises = true)
    (p : EpistemicTier) (hp : p ∈ premises) :
    claimed.le p := by
  unfold checkEpistemicTier at hok
  have hle : claimed.rank ≤ (premisesTier premises).rank := of_decide_eq_true hok
  exact Nat.le_trans hle (premisesTier_le_mem premises p hp)

/-- Refutation of silent tier escalation: a claim with a `Cited` premise cannot be certified
as `FormallyProved`. -/
theorem tier_escalation_cited_to_proved_impossible
    (premises : List EpistemicTier) (hc : EpistemicTier.cited ∈ premises) :
    checkEpistemicTier .formallyProved premises = false := by
  cases h : checkEpistemicTier .formallyProved premises with
  | false => rfl
  | true =>
    have hle := st1_epistemic_tier_monotonicity .formallyProved premises h .cited hc
    exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hle))

/-! ### Linear Blind-Holdout Conservation Theorems -/

private theorem run_uses_eq (tok : HoldoutToken) (acts : List ProtocolAction) :
    (HoldoutToken.run tok acts).uses = tok.uses + countHoldoutEvals acts := by
  induction acts generalizing tok with
  | nil =>
    exact (Nat.add_zero tok.uses).symm
  | cons act rest ih =>
    change (HoldoutToken.run (HoldoutToken.step tok act) rest).uses =
      tok.uses + countHoldoutEvals (act :: rest)
    rw [ih]
    cases act with
    | trainOn role =>
      cases role <;> rfl
    | tuneOn role =>
      cases role <;> rfl
    | evalBlindHoldout =>
      cases hbud : tok.budget with
      | zero =>
        unfold HoldoutToken.step
        rw [hbud]
        change tok.uses + 1 + countHoldoutEvals rest = tok.uses + (1 + countHoldoutEvals rest)
        rw [Nat.add_assoc]
      | succ b =>
        unfold HoldoutToken.step
        rw [hbud]
        change tok.uses + 1 + countHoldoutEvals rest = tok.uses + (1 + countHoldoutEvals rest)
        rw [Nat.add_assoc]

theorem holdout_eval_count_eq_uses (acts : List ProtocolAction) :
    (HoldoutToken.run HoldoutToken.fresh acts).uses = countHoldoutEvals acts := by
  have h := run_uses_eq HoldoutToken.fresh acts
  exact Eq.trans h (Nat.zero_add (countHoldoutEvals acts))

private theorem run_taint_eq (tok : HoldoutToken) (acts : List ProtocolAction) :
    (HoldoutToken.run tok acts).trainTaint = (tok.trainTaint || hasHoldoutTaint acts) := by
  induction acts generalizing tok with
  | nil =>
    change tok.trainTaint = (tok.trainTaint || false)
    cases tok.trainTaint <;> rfl
  | cons act rest ih =>
    change (HoldoutToken.run (HoldoutToken.step tok act) rest).trainTaint =
      (tok.trainTaint || hasHoldoutTaint (act :: rest))
    rw [ih]
    cases act with
    | trainOn role =>
      cases role with
      | train => rfl
      | dev => rfl
      | blindHoldout =>
        change (true || hasHoldoutTaint rest) = (tok.trainTaint || true)
        cases tok.trainTaint <;> rfl
    | tuneOn role =>
      cases role with
      | train => rfl
      | dev => rfl
      | blindHoldout =>
        change (true || hasHoldoutTaint rest) = (tok.trainTaint || true)
        cases tok.trainTaint <;> rfl
    | evalBlindHoldout =>
      cases hbud : tok.budget with
      | zero =>
        unfold HoldoutToken.step
        rw [hbud]
        rfl
      | succ _ =>
        unfold HoldoutToken.step
        rw [hbud]
        rfl

theorem holdout_taint_eq_hasHoldoutTaint (acts : List ProtocolAction) :
    (HoldoutToken.run HoldoutToken.fresh acts).trainTaint = hasHoldoutTaint acts := by
  exact run_taint_eq HoldoutToken.fresh acts

private theorem run_budget_plus_uses_of_le_one (tok : HoldoutToken) (acts : List ProtocolAction)
    (hinv : tok.budget + tok.uses = 1) (hle : tok.uses + countHoldoutEvals acts ≤ 1) :
    (HoldoutToken.run tok acts).budget + (HoldoutToken.run tok acts).uses = 1 := by
  induction acts generalizing tok with
  | nil =>
    exact hinv
  | cons act rest ih =>
    change (HoldoutToken.run (HoldoutToken.step tok act) rest).budget +
      (HoldoutToken.run (HoldoutToken.step tok act) rest).uses = 1
    cases act with
    | trainOn role =>
      cases role
      · exact ih tok hinv hle
      · exact ih tok hinv hle
      · exact ih { tok with trainTaint := true } hinv hle
    | tuneOn role =>
      cases role
      · exact ih tok hinv hle
      · exact ih tok hinv hle
      · exact ih { tok with trainTaint := true } hinv hle
    | evalBlindHoldout =>
      cases hbud : tok.budget with
      | zero =>
        rw [hbud, Nat.zero_add] at hinv
        have hgt : 2 ≤ tok.uses + (1 + countHoldoutEvals rest) := by
          rw [hinv, ← Nat.add_assoc]
          exact Nat.le_add_right 2 (countHoldoutEvals rest)
        have hbad : 2 ≤ 1 := Nat.le_trans hgt hle
        exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hbad))
      | succ b =>
        have hstep : HoldoutToken.step tok .evalBlindHoldout =
            { tok with budget := b, uses := tok.uses + 1, sealed := true } := by
          unfold HoldoutToken.step
          rw [hbud]
        rw [hstep]
        apply ih
        · change b + (tok.uses + 1) = 1
          rw [Nat.add_comm tok.uses 1, ← Nat.add_assoc]
          rw [hbud] at hinv
          exact hinv
        · change tok.uses + 1 + countHoldoutEvals rest ≤ 1
          rw [Nat.add_assoc]
          exact hle

/-- Law ST1a (Linear Blind-Holdout Single-Shot Conservation): a protocol passes
`checkHoldoutProtocol` if and only if it evaluates the blind holdout at most once
and never taints training or tuning with blind-holdout data. -/
theorem st1_linear_holdout_soundness (acts : List ProtocolAction) :
    checkHoldoutProtocol acts = true ↔
      countHoldoutEvals acts ≤ 1 ∧ hasHoldoutTaint acts = false := by
  unfold checkHoldoutProtocol
  dsimp only
  rw [holdout_eval_count_eq_uses, holdout_taint_eq_hasHoldoutTaint]
  constructor
  · intro h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have hcnt : countHoldoutEvals acts ≤ 1 := of_decide_eq_true h2.1
    have htaint : hasHoldoutTaint acts = false := by
      cases ht : hasHoldoutTaint acts with
      | false => rfl
      | true => rw [ht] at h2; cases h2.2
    exact ⟨hcnt, htaint⟩
  · intro ⟨hcnt, htaint⟩
    have hcons :
        (HoldoutToken.run HoldoutToken.fresh acts).budget +
        (HoldoutToken.run HoldoutToken.fresh acts).uses = 1 := by
      apply run_budget_plus_uses_of_le_one HoldoutToken.fresh acts rfl
      change 0 + countHoldoutEvals acts ≤ 1
      rw [Nat.zero_add]
      exact hcnt
    rw [holdout_eval_count_eq_uses] at hcons
    have hd1 : decide (countHoldoutEvals acts ≤ 1) = true := decide_eq_true hcnt
    have hd2 : (!hasHoldoutTaint acts) = true := by rw [htaint]; rfl
    have hd3 : decide ((HoldoutToken.run HoldoutToken.fresh acts).budget +
        countHoldoutEvals acts = 1) = true := decide_eq_true hcons
    rw [hd1, hd2, hd3]
    rfl

/-- Single-shot holdout evaluation consumes budget `1 → 0` and seals the token. -/
theorem single_eval_consumes_budget :
    HoldoutToken.step HoldoutToken.fresh .evalBlindHoldout =
      { budget := 0, uses := 1, sealed := true, trainTaint := false } := rfl

/-- Refutation of `BUG1`: adaptive double-peeking yields `uses = 2` and is rejected. -/
theorem bug1_double_peek_refuted :
    let acts : List ProtocolAction :=
      [.trainOn .train, .evalBlindHoldout, .tuneOn .dev, .evalBlindHoldout]
    (HoldoutToken.run HoldoutToken.fresh acts).uses = 2 ∧
    checkHoldoutProtocol acts = false := by
  decide

/-- Refutation of holdout-to-train taint leakage (`ATK-02a`). -/
theorem atk02_holdout_taint_refuted :
    let acts : List ProtocolAction :=
      [.trainOn .train, .tuneOn .blindHoldout, .evalBlindHoldout]
    (HoldoutToken.run HoldoutToken.fresh acts).trainTaint = true ∧
    checkHoldoutProtocol acts = false := by
  decide

/-- Constructive non-vacuity inhabitation witness for Law ST1. -/
theorem st1_constructive_inhabitation :
    let acts : List ProtocolAction :=
      [.trainOn .train, .tuneOn .dev, .evalBlindHoldout]
    checkStudyDesignIR acts .conditional [.formallyProved, .conditional] = true := by
  decide

end StatCert.StudyDesignIR
