import StatCert

/-!
# The Theorems of StatCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` verifies by `rfl` how every predicate and evaluator used by
  the headline theorems unfolds into primitive Lean `Init` types (`Nat`, `Bool`, `List`,
  `Option`, `Fin`).
- Each theorem `example` restates the `26` audited headline theorems spanning Laws `ST1`–`ST5`,
  refuted failure modes `BUG1`–`BUG4b`, Simon (1989) exact rational two-stage certificates,
  and the unified 5-law certifier with full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem depends strictly on
  a subset of `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`,
  `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
-/

namespace StatCert.Challenge

/-! ## Law ST1: Linear Blind-Holdout Conservation & Epistemic-Tier Monotonicity -/

section ST1
open StatCert.StudyDesignIR

example : EpistemicTier.formallyProved.rank = 3 := rfl
example : HoldoutToken.fresh = { budget := 1, uses := 0, sealed := false, trainTaint := false } := rfl
example (tok : HoldoutToken) : HoldoutToken.run tok [] = tok := rfl
example : countHoldoutEvals [] = 0 := rfl
example : hasHoldoutTaint [] = false := rfl

example (claimed : EpistemicTier) (premises : List EpistemicTier)
    (hok : checkEpistemicTier claimed premises = true)
    (p : EpistemicTier) (hp : p ∈ premises) :
    claimed.le p :=
  st1_epistemic_tier_monotonicity claimed premises hok p hp

example (premises : List EpistemicTier) (hc : EpistemicTier.cited ∈ premises) :
    checkEpistemicTier .formallyProved premises = false :=
  tier_escalation_cited_to_proved_impossible premises hc

example (acts : List ProtocolAction) :
    checkHoldoutProtocol acts = true ↔
      countHoldoutEvals acts ≤ 1 ∧ hasHoldoutTaint acts = false :=
  st1_linear_holdout_soundness acts

example :
    HoldoutToken.step HoldoutToken.fresh .evalBlindHoldout =
      { budget := 0, uses := 1, sealed := true, trainTaint := false } :=
  single_eval_consumes_budget

example :
    let acts : List ProtocolAction :=
      [.trainOn .train, .evalBlindHoldout, .tuneOn .dev, .evalBlindHoldout]
    (HoldoutToken.run HoldoutToken.fresh acts).uses = 2 ∧
    checkHoldoutProtocol acts = false :=
  bug1_double_peek_refuted

end ST1

/-! ## Law ST2: Anytime-Valid Ville Supermartingale & Simon Two-Stage Soundness -/

section ST2
open StatCert.VilleAndSimon

example {α : Type} (p f : α → Nat) : weightedSum p f [] = 0 := rfl
example {α : Type} (p M : α → Nat) (S aN aD : Nat) : rejectMass p M S aN aD [] = 0 := rfl
example : binom 0 0 = 1 := rfl
example (n : Nat) : binom (n + 1) 0 = 1 := rfl
example (aN aD : Nat) : twoLookFwerNum aN aD = aD * aD - (aD - aN) * (aD - aN) := rfl

example {α : Type} (Ω : List α) (p M : α → Nat)
    (D S alphaNum alphaDen : Nat)
    (hS : 0 < S)
    (hSupermart : weightedSum p M Ω ≤ D * S) :
    alphaDen * rejectMass p M S alphaNum alphaDen Ω ≤ alphaNum * D :=
  st2_ville_anytime_valid_soundness Ω p M D S alphaNum alphaDen hS hSupermart

example {α β : Type} (Ω1 : List α) (Ω2 : List β)
    (p M : α → Nat) (q e : α → β → Nat) (P Q Sm Se : Nat)
    (hPrior : weightedSum p M Ω1 ≤ P * Sm)
    (hCond : ∀ x, x ∈ Ω1 → weightedSum (q x) (e x) Ω2 ≤ Q * Se) :
    nestedWeightedSum p M q e Ω1 Ω2 ≤ (P * Q) * (Sm * Se) :=
  martingale_product_closure Ω1 Ω2 p M q e P Q Sm Se hPrior hCond

example {α β : Type} (Ω1 : List α) (Ω2 : List β)
    (p M : α → Nat) (q e : α → β → Nat) (stop : α → Bool) (P Q Sm Se : Nat)
    (hPrior : weightedSum p M Ω1 ≤ P * Sm)
    (hNorm : ∀ x, x ∈ Ω1 → totalMass (q x) Ω2 ≤ Q)
    (hCond : ∀ x, x ∈ Ω1 → weightedSum (q x) (e x) Ω2 ≤ Q * Se) :
    nestedWeightedSum p M q (stoppedFactor stop e Se) Ω1 Ω2 ≤ (P * Q) * (Sm * Se) :=
  optional_stopping_closure Ω1 Ω2 p M q e stop P Q Sm Se hPrior hNorm hCond

example (n1 r1 n2 r p0Num p0Den alphaNum alphaDen : Nat) :
    checkSimonTypeI n1 r1 n2 r p0Num p0Den alphaNum alphaDen = true ↔
      0 < p0Den ∧ p0Num ≤ p0Den ∧ 0 < alphaDen ∧
      simonRejectNum n1 r1 n2 r p0Num p0Den * alphaDen ≤ alphaNum * (p0Den ^ (n1 + n2)) :=
  st2_simon_typeI_sound n1 r1 n2 r p0Num p0Den alphaNum alphaDen

example :
    checkSimonTypeI 9 0 8 2 1 20 1 20 = true ∧
    checkSimonPower 9 0 8 2 1 4 1 5 = true :=
  simon1989_optimal_p05_p25_certified

example :
    twoLookFwerNum 1 20 = 39 ∧
    1 * (20 * 20) < twoLookFwerNum 1 20 * 20 :=
  bug2_two_look_optional_stopping_fwer

example :
    weightedSum uniform4 doublingM2 omega4 = 4 ∧
    weightedSum uniform4 doublingRunMax omega4 = 8 ∧
    4 < weightedSum uniform4 doublingRunMax omega4 :=
  bug2_running_max_breaks_evalue

end ST2

/-! ## Law ST3: Weighted e-Bonferroni / e-LOND & Cluster-ID DEFF=1 -/

section ST3
open StatCert.MultipleTestingAndCluster

example : listSum [] = 0 := rfl
example (m rN rD : Nat) : deffNum m rN rD = rD + (m - 1) * rN := rfl
example : hasDuplicateClusterIds [] = false := rfl

example (arms : List (Nat × Nat)) (alphaNum alphaDen D G : Nat)
    (hG : 0 < G)
    (hBudget : listSum (arms.map Prod.snd) ≤ G)
    (hArm : ∀ p, p ∈ arms → p.1 * (alphaDen * G) ≤ alphaNum * p.2 * D) :
    listSum (arms.map Prod.fst) * alphaDen ≤ alphaNum * D :=
  st3_elond_fwer_soundness arms alphaNum alphaDen D G hG hBudget hArm

example (rhoNum rhoDen : Nat) :
    deffNum 1 rhoNum rhoDen = rhoDen :=
  st3_deff_deduplicated_eq_one rhoNum rhoDen

example (m rhoNum rhoDen : Nat) (hm : 2 ≤ m) (hrho : 0 < rhoNum) :
    rhoDen < deffNum m rhoNum rhoDen :=
  st3_deff_strictly_gt_one_when_duplicated m rhoNum rhoDen hm hrho

example :
    deffNum 4 1 1 = 4 ∧ 1 < deffNum 4 1 1 :=
  bug3_cluster_pseudoreplication_refuted

example (ids : List Nat) :
    (dedupClusterIds ids).Nodup :=
  dedupClusterIds_nodup ids

end ST3

/-! ## Law ST4: Matched-Denominator Subgroup Non-Regression & Thin-Support Invariants -/

section ST4
open StatCert.SubgroupAndDenominator

example : weightedAggBase [] = 0 := rfl
example : weightedAggCand [] = 0 := rfl
example : allSubgroupsNonRegressing [] = true := rfl
example : checkNoNaN [] = true := rfl

example (xs : List MatchedStratum)
    (hall : allSubgroupsNonRegressing xs = true) :
    weightedAggBase xs ≤ weightedAggCand xs :=
  st4_matched_denominator_nonregression xs hall

example :
    let wBase := [1, 4]
    let wCand := [4, 1]
    let rBase := [9, 4]
    let rCand := [8, 3]
    dotWeighted wBase rBase = 25 ∧
    dotWeighted wCand rCand = 35 ∧
    dotWeighted wBase rBase < dotWeighted wCand rCand ∧
    (8 < 9 ∧ 3 < 4) ∧
    checkMatchedDenominators wBase wCand = false :=
  bug4a_simpson_denominator_shift_refuted

example (n hits : Nat) (rest : List (Nat × Nat))
    (hpos : 0 < n) (hthin : n < 5) :
    displayStratumRate n hits = none ∧
    totalSupport rest < totalSupport ((n, hits) :: rest) :=
  st4_thin_support_kept_in_total_denominator n hits rest hpos hthin

example (flags : List Bool) :
    checkNoNaN flags = true ↔ ∀ b, b ∈ flags → b = false :=
  st4_nan_isolation_sound flags

end ST4

/-! ## Law ST5: Datamarked Source-Exclusion Provenance Non-Interference & Unified Certifier -/

section ST5
open StatCert.SourceExclusionDatamarking
open StatCert.GoldenAndChallenge
open StatCert.StudyDesignIR
open StatCert.MultipleTestingAndCluster
open StatCert.SubgroupAndDenominator

example : filterTrustedSpans [] = [] := rfl
example : verifiedClaimVerdict [] = false := rfl

example (trusted u1 u2 : List DatamarkedSpan)
    (hu1 : ∀ s, s ∈ u1 → s.role ≠ .trustedEvidence)
    (hu2 : ∀ s, s ∈ u2 → s.role ≠ .trustedEvidence) :
    verifiedClaimVerdict (trusted ++ u1) = verifiedClaimVerdict (trusted ++ u2) ∧
    citedEvidenceIds (trusted ++ u1) = citedEvidenceIds (trusted ++ u2) :=
  st5_datamarking_noninterference_append trusted u1 u2 hu1 hu2

example (packet : List DatamarkedSpan) :
    (verifiedClaimVerdict packet = true ↔ (citedEvidenceIds packet).isEmpty = false) ∧
    (∀ sid, sid ∈ citedEvidenceIds packet →
      ∃ s, s ∈ packet ∧ s.spanId = sid ∧ s.role = .trustedEvidence ∧ s.supportsClaim = true) :=
  st5_verdict_grounded_in_trusted packet

example :
    let trusted : List DatamarkedSpan :=
      [{ spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }]
    let adv : DatamarkedSpan :=
      { spanId := 99, role := .excludedProcedural, supportsClaim := false, hasExcludeDirective := true }
    naiveUnfilteredVerdict trusted = true ∧
    naiveUnfilteredVerdict (trusted ++ [adv]) = false ∧
    verifiedClaimVerdict trusted = true ∧
    verifiedClaimVerdict (trusted ++ [adv]) = true ∧
    citedEvidenceIds (trusted ++ [adv]) = [1] :=
  bug4b_unfiltered_injection_flip_refuted

example (p : UnifiedProtocol)
    (hok : certifyUnifiedProtocol p = true) :
    (countHoldoutEvals p.actions ≤ 1 ∧ hasHoldoutTaint p.actions = false) ∧
    (∀ t, t ∈ p.premiseTiers → p.claimedTier.le t) ∧
    (p.usedRunningMax = false ∧ p.wealthScale * p.alphaDen ≤ p.liveWealth * p.alphaNum) ∧
    (p.clusterIds.Nodup ∧ 0 < p.spendingDen ∧ listSum p.spendingGammas ≤ p.spendingDen) ∧
    (weightedAggBase p.strata ≤ weightedAggCand p.strata ∧
      ∀ b, b ∈ p.nanFlags → b = false) ∧
    ((citedEvidenceIds p.evidencePacket).isEmpty = false) :=
  unified_certifier_sound p hok

example :
    certifyUnifiedProtocol canonicalValidProtocol = true :=
  all_five_laws_jointly_inhabited

end ST5

/-! ## Strict Constructive Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`) -/

/-- info: 'StatCert.StudyDesignIR.st1_epistemic_tier_monotonicity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.StudyDesignIR.st1_epistemic_tier_monotonicity

/-- info: 'StatCert.StudyDesignIR.tier_escalation_cited_to_proved_impossible' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.StudyDesignIR.tier_escalation_cited_to_proved_impossible

/-- info: 'StatCert.StudyDesignIR.st1_linear_holdout_soundness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.StudyDesignIR.st1_linear_holdout_soundness

/-- info: 'StatCert.StudyDesignIR.single_eval_consumes_budget' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.StudyDesignIR.single_eval_consumes_budget

/-- info: 'StatCert.StudyDesignIR.bug1_double_peek_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.StudyDesignIR.bug1_double_peek_refuted

/-- info: 'StatCert.VilleAndSimon.st2_ville_anytime_valid_soundness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.VilleAndSimon.st2_ville_anytime_valid_soundness

/-- info: 'StatCert.VilleAndSimon.martingale_product_closure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.VilleAndSimon.martingale_product_closure

/-- info: 'StatCert.VilleAndSimon.optional_stopping_closure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.VilleAndSimon.optional_stopping_closure

/-- info: 'StatCert.VilleAndSimon.st2_simon_typeI_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.VilleAndSimon.st2_simon_typeI_sound

/-- info: 'StatCert.VilleAndSimon.simon1989_optimal_p05_p25_certified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.VilleAndSimon.simon1989_optimal_p05_p25_certified

/-- info: 'StatCert.VilleAndSimon.bug2_two_look_optional_stopping_fwer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.VilleAndSimon.bug2_two_look_optional_stopping_fwer

/-- info: 'StatCert.VilleAndSimon.bug2_running_max_breaks_evalue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.VilleAndSimon.bug2_running_max_breaks_evalue

/-- info: 'StatCert.MultipleTestingAndCluster.st3_elond_fwer_soundness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.MultipleTestingAndCluster.st3_elond_fwer_soundness

/-- info: 'StatCert.MultipleTestingAndCluster.st3_deff_deduplicated_eq_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.MultipleTestingAndCluster.st3_deff_deduplicated_eq_one

/-- info: 'StatCert.MultipleTestingAndCluster.st3_deff_strictly_gt_one_when_duplicated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.MultipleTestingAndCluster.st3_deff_strictly_gt_one_when_duplicated

/-- info: 'StatCert.MultipleTestingAndCluster.bug3_cluster_pseudoreplication_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.MultipleTestingAndCluster.bug3_cluster_pseudoreplication_refuted

/-- info: 'StatCert.MultipleTestingAndCluster.dedupClusterIds_nodup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.MultipleTestingAndCluster.dedupClusterIds_nodup

/-- info: 'StatCert.SubgroupAndDenominator.st4_matched_denominator_nonregression' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.SubgroupAndDenominator.st4_matched_denominator_nonregression

/-- info: 'StatCert.SubgroupAndDenominator.bug4a_simpson_denominator_shift_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.SubgroupAndDenominator.bug4a_simpson_denominator_shift_refuted

/-- info: 'StatCert.SubgroupAndDenominator.st4_thin_support_kept_in_total_denominator' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.SubgroupAndDenominator.st4_thin_support_kept_in_total_denominator

/-- info: 'StatCert.SubgroupAndDenominator.st4_nan_isolation_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.SubgroupAndDenominator.st4_nan_isolation_sound

/-- info: 'StatCert.SourceExclusionDatamarking.st5_datamarking_noninterference_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.SourceExclusionDatamarking.st5_datamarking_noninterference_append

/-- info: 'StatCert.SourceExclusionDatamarking.st5_verdict_grounded_in_trusted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.SourceExclusionDatamarking.st5_verdict_grounded_in_trusted

/-- info: 'StatCert.SourceExclusionDatamarking.bug4b_unfiltered_injection_flip_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.SourceExclusionDatamarking.bug4b_unfiltered_injection_flip_refuted

/-- info: 'StatCert.GoldenAndChallenge.unified_certifier_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.GoldenAndChallenge.unified_certifier_sound

/-- info: 'StatCert.GoldenAndChallenge.all_five_laws_jointly_inhabited' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms StatCert.GoldenAndChallenge.all_five_laws_jointly_inhabited

end StatCert.Challenge
