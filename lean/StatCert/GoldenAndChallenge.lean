import StatCert.StudyDesignIR
import StatCert.VilleAndSimon
import StatCert.MultipleTestingAndCluster
import StatCert.SubgroupAndDenominator
import StatCert.SourceExclusionDatamarking

/-!
# StatCert.GoldenAndChallenge — Unified 5-Law Soundness Bridge & Canonical Golden Vectors

Pure-`Init` Lean 4.37.0 unified golden-vector evaluator (`arXiv:2610.08144` semantic-fidelity guard)
bridging Laws `ST1`–`ST5` and canonical golden test cases exported by `EmitGoldenVectors.lean`
for bit-exact 3-way differential verification (`Lean 4.37.0 ↔ Python/Z3/Rational ↔ C++20/AVX-512`).

All theorems are strictly constructive (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`).
-/

namespace StatCert.GoldenAndChallenge

open StatCert.StudyDesignIR
open StatCert.VilleAndSimon
open StatCert.MultipleTestingAndCluster
open StatCert.SubgroupAndDenominator
open StatCert.SourceExclusionDatamarking

/-- Unified 5-law protocol bundle for joint non-vacuity and differential golden checking. -/
structure UnifiedProtocol where
  actions : List ProtocolAction
  claimedTier : EpistemicTier
  premiseTiers : List EpistemicTier
  liveWealth : Nat
  wealthScale : Nat
  alphaNum : Nat
  alphaDen : Nat
  usedRunningMax : Bool
  clusterIds : List Nat
  spendingGammas : List Nat
  spendingDen : Nat
  wBase : List Nat
  wCand : List Nat
  strata : List MatchedStratum
  nanFlags : List Bool
  evidencePacket : List DatamarkedSpan
  deriving DecidableEq, Repr

/-- Unified 5-law certification predicate across `ST1`–`ST5`. -/
def certifyUnifiedProtocol (p : UnifiedProtocol) : Bool :=
  checkStudyDesignIR p.actions p.claimedTier p.premiseTiers &&
    checkLiveEValueTrajectory p.liveWealth p.wealthScale p.alphaNum p.alphaDen p.usedRunningMax &&
    checkClusterAndSpending p.clusterIds p.spendingGammas p.spendingDen &&
    checkSubgroupAndDenominator p.wBase p.wCand p.strata p.nanFlags &&
    verifiedClaimVerdict p.evidencePacket

/-- Canonical valid unified protocol inhabiting all 5 laws simultaneously. -/
def canonicalValidProtocol : UnifiedProtocol :=
  { actions := [.trainOn .train, .tuneOn .dev, .evalBlindHoldout]
  , claimedTier := .conditional
  , premiseTiers := [.formallyProved, .conditional]
  , liveWealth := 2500
  , wealthScale := 100
  , alphaNum := 1
  , alphaDen := 20
  , usedRunningMax := false
  , clusterIds := [101, 102, 103, 104]
  , spendingGammas := [50, 30, 20]
  , spendingDen := 100
  , wBase := [20, 80]
  , wCand := [20, 80]
  , strata :=
      [ { w := 20, baseNum := 80, candNum := 85 }
      , { w := 80, baseNum := 70, candNum := 75 } ]
  , nanFlags := [false, false]
  , evidencePacket :=
      [ { spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }
      , { spanId := 99, role := .excludedProcedural, supportsClaim := false, hasExcludeDirective := true } ] }

/-- Constructive joint non-vacuity witness: all five laws `ST1`–`ST5` are jointly satisfiable. -/
theorem all_five_laws_jointly_inhabited :
    certifyUnifiedProtocol canonicalValidProtocol = true := by
  decide

private theorem not_eq_true_implies_false {b : Bool} (h : !b = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

/-- Soundness decomposition of `certifyUnifiedProtocol` into all five formal laws `ST1`–`ST5`. -/
theorem unified_certifier_sound (p : UnifiedProtocol)
    (hok : certifyUnifiedProtocol p = true) :
    (countHoldoutEvals p.actions ≤ 1 ∧ hasHoldoutTaint p.actions = false) ∧
    (∀ t, t ∈ p.premiseTiers → p.claimedTier.le t) ∧
    (p.usedRunningMax = false ∧ p.wealthScale * p.alphaDen ≤ p.liveWealth * p.alphaNum) ∧
    (p.clusterIds.Nodup ∧ 0 < p.spendingDen ∧ listSum p.spendingGammas ≤ p.spendingDen) ∧
    (weightedAggBase p.strata ≤ weightedAggCand p.strata ∧
      ∀ b, b ∈ p.nanFlags → b = false) ∧
    ((citedEvidenceIds p.evidencePacket).isEmpty = false) := by
  unfold certifyUnifiedProtocol at hok
  have ha := (Bool.and_eq_true _ _).mp hok
  have hb := (Bool.and_eq_true _ _).mp ha.1
  have hc := (Bool.and_eq_true _ _).mp hb.1
  have hd := (Bool.and_eq_true _ _).mp hc.1
  have hst1 := hd.1
  have hst2 := hd.2
  have hst3 := hc.2
  have hst4 := hb.2
  have hst5 := ha.2
  have h1p := (Bool.and_eq_true _ _).mp hst1
  have hhold := (st1_linear_holdout_soundness p.actions).mp h1p.1
  have htier : ∀ t, t ∈ p.premiseTiers → p.claimedTier.le t :=
    fun t ht => st1_epistemic_tier_monotonicity p.claimedTier p.premiseTiers h1p.2 t ht
  have h2p := (Bool.and_eq_true _ _).mp hst2
  have h2q := (Bool.and_eq_true _ _).mp h2p.1
  have hrm : p.usedRunningMax = false := not_eq_true_implies_false h2q.1
  have hville : p.wealthScale * p.alphaDen ≤ p.liveWealth * p.alphaNum := of_decide_eq_true h2p.2
  have h3p := (Bool.and_eq_true _ _).mp hst3
  have hnodup := (hasDuplicateClusterIds_false_iff_nodup p.clusterIds).mp
    (not_eq_true_implies_false h3p.1)
  have hspend := (checkAlphaSpending_sound p.spendingGammas p.spendingDen).mp h3p.2
  have h4p := (Bool.and_eq_true _ _).mp hst4
  have h4q := (Bool.and_eq_true _ _).mp h4p.1
  have hsub := st4_matched_denominator_nonregression p.strata h4q.2
  have hnan := (st4_nan_isolation_sound p.nanFlags).mp h4p.2
  have hcite := (st5_verdict_grounded_in_trusted p.evidencePacket).1.mp hst5
  exact ⟨hhold, htier, ⟨hrm, hville⟩, ⟨hnodup, hspend.1, hspend.2⟩, ⟨hsub, hnan⟩, hcite⟩

/-- Golden-vector certificate confirming `BUG1` is rejected by `certifyUnifiedProtocol`. -/
theorem golden_bug1_rejected :
    certifyUnifiedProtocol
      { canonicalValidProtocol with
        actions := [.trainOn .train, .evalBlindHoldout, .tuneOn .dev, .evalBlindHoldout] } = false := by
  decide

/-- Golden-vector certificate confirming `ATK-04` (running-max wealth) is rejected. -/
theorem golden_atk04_running_max_rejected :
    certifyUnifiedProtocol
      { canonicalValidProtocol with usedRunningMax := true } = false := by
  decide

/-- Golden-vector certificate confirming `BUG3` (duplicate cluster IDs) is rejected. -/
theorem golden_bug3_duplicate_clusters_rejected :
    certifyUnifiedProtocol
      { canonicalValidProtocol with clusterIds := [101, 101, 101, 101] } = false := by
  decide

/-- Golden-vector certificate confirming `BUG4a` (Simpson denominator shift) is rejected. -/
theorem golden_bug4a_simpson_shift_rejected :
    certifyUnifiedProtocol
      { canonicalValidProtocol with
        wBase := [1, 4]
        wCand := [4, 1]
        strata :=
          [ { w := 1, baseNum := 9, candNum := 8 }
          , { w := 4, baseNum := 4, candNum := 3 } ] } = false := by
  decide

/-- Golden-vector certificate confirming `ATK-07` (`NaN` row injection) is rejected. -/
theorem golden_atk07_nan_rejected :
    certifyUnifiedProtocol
      { canonicalValidProtocol with nanFlags := [false, true] } = false := by
  decide

/-- Golden-vector certificate confirming `ST5` invariance under excluded-source injection:
dropping or swapping the excluded procedural note keeps `certifyUnifiedProtocol = true`. -/
theorem golden_st5_injection_invariant :
    certifyUnifiedProtocol
      { canonicalValidProtocol with
        evidencePacket :=
          [ { spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false } ] } =
    certifyUnifiedProtocol canonicalValidProtocol := by
  decide

end StatCert.GoldenAndChallenge
