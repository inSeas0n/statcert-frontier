/-!
# StatCert.MultipleTestingAndCluster — Law ST3 (Weighted e-Bonferroni/e-LOND & Cluster DEFF=1)

Pure-`Init` Lean 4.37.0 formalization of:
- Weighted e-Bonferroni / online e-LOND alpha-spending FWER control (`∑ γ_k ≤ 1 → FWER ≤ α`)
- Over-budget alpha-spending refutation (`∑ γ_k = 115/100 > 1`)
- Cluster-ID design effect `DEFF = 1 + (m - 1) * ρ` (`deffNum = rhoDen + (m - 1) * rhoNum`)
- Exact deduplication invariance (`m = 1 → DEFF = 1`), monotonicity in `m`, strict variance
  inflation (`m ≥ 2, ρ > 0 → DEFF > 1`), and `BUG3` refutation (`m = 4, ρ = 1 → DEFF = 4`)
- Constructive cluster-ID deduplication (`dedupClusterIds`) proved `Nodup` and duplicate scanner.

All theorems are strictly constructive (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`).
-/

namespace StatCert.MultipleTestingAndCluster

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Executable alpha-spending budget check: `0 < G` and `∑ γ_k ≤ G`. -/
def checkAlphaSpending (gammas : List Nat) (G : Nat) : Bool :=
  decide (0 < G ∧ listSum gammas ≤ G)

/-- Per-arm weighted e-Bonferroni / e-LOND union bound over paired `(rej_k, gamma_k)` entries. -/
theorem weighted_ebonferroni_sum_bound
    (arms : List (Nat × Nat)) (alphaNum alphaDen D G : Nat)
    (hArm : ∀ p, p ∈ arms → p.1 * (alphaDen * G) ≤ alphaNum * p.2 * D) :
    listSum (arms.map Prod.fst) * (alphaDen * G) ≤
      alphaNum * listSum (arms.map Prod.snd) * D := by
  induction arms with
  | nil =>
    change 0 * (alphaDen * G) ≤ alphaNum * 0 * D
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | cons hd tl ih =>
    change (hd.1 + listSum (tl.map Prod.fst)) * (alphaDen * G) ≤
      alphaNum * (hd.2 + listSum (tl.map Prod.snd)) * D
    have hhd : hd.1 * (alphaDen * G) ≤ alphaNum * hd.2 * D := hArm hd List.mem_cons_self
    have htl : listSum (tl.map Prod.fst) * (alphaDen * G) ≤
        alphaNum * listSum (tl.map Prod.snd) * D :=
      ih (fun p hp => hArm p (List.mem_cons_of_mem hd hp))
    rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add hhd htl

/-- Law ST3a (Weighted e-Bonferroni / e-LOND FWER Soundness):
If spending weights sum to `≤ G` (`∑ γ_k / G ≤ 1`, `G > 0`) and each arm's null rejection
probability satisfies `r_k / D ≤ α * (γ_k / G)`, then union-bound FWER satisfies
`(∑ r_k) / D ≤ α`. -/
theorem st3_elond_fwer_soundness
    (arms : List (Nat × Nat)) (alphaNum alphaDen D G : Nat)
    (hG : 0 < G)
    (hBudget : listSum (arms.map Prod.snd) ≤ G)
    (hArm : ∀ p, p ∈ arms → p.1 * (alphaDen * G) ≤ alphaNum * p.2 * D) :
    listSum (arms.map Prod.fst) * alphaDen ≤ alphaNum * D := by
  have h1 := weighted_ebonferroni_sum_bound arms alphaNum alphaDen D G hArm
  have h2 : alphaNum * listSum (arms.map Prod.snd) * D ≤ alphaNum * G * D :=
    Nat.mul_le_mul_right D (Nat.mul_le_mul_left alphaNum hBudget)
  have h12 : listSum (arms.map Prod.fst) * (alphaDen * G) ≤ alphaNum * G * D :=
    Nat.le_trans h1 h2
  have hL : G * (listSum (arms.map Prod.fst) * alphaDen) =
      listSum (arms.map Prod.fst) * (alphaDen * G) := by
    rw [Nat.mul_comm G, Nat.mul_assoc]
  have hR : G * (alphaNum * D) = alphaNum * G * D := by
    rw [← Nat.mul_assoc, Nat.mul_comm G alphaNum]
  rw [← hL, ← hR] at h12
  exact Nat.le_of_mul_le_mul_left h12 hG

theorem checkAlphaSpending_sound (gammas : List Nat) (G : Nat) :
    checkAlphaSpending gammas G = true ↔ 0 < G ∧ listSum gammas ≤ G := by
  unfold checkAlphaSpending
  exact decide_eq_true_iff

/-- Refutation of over-budget online alpha-spending (`ATK-05`: `∑ γ_k = 1.15 > 1`). -/
theorem atk05_overbudget_alpha_spending_refuted :
    listSum [60, 55] = 115 ∧ checkAlphaSpending [60, 55] 100 = false := by
  decide

/-! ### Cluster-ID Deduplication & Design Effect `DEFF = 1 + (m - 1) * ρ` -/

/-- Exact scaled Design Effect numerator over `rhoDen`:
`DEFF = deffNum / rhoDen = 1 + (m - 1) * (rhoNum / rhoDen)`. -/
def deffNum (m rhoNum rhoDen : Nat) : Nat :=
  rhoDen + (m - 1) * rhoNum

/-- Law ST3b (Deduplicated Cluster `DEFF = 1`): when every cluster appears once (`m = 1`),
`DEFF = 1` unconditionally for every intraclass correlation `ρ`. -/
theorem st3_deff_deduplicated_eq_one (rhoNum rhoDen : Nat) :
    deffNum 1 rhoNum rhoDen = rhoDen := by
  unfold deffNum
  change rhoDen + 0 * rhoNum = rhoDen
  rw [Nat.zero_mul, Nat.add_zero]

theorem deff_ge_one (m rhoNum rhoDen : Nat) :
    rhoDen ≤ deffNum m rhoNum rhoDen :=
  Nat.le_add_right rhoDen ((m - 1) * rhoNum)

theorem deff_monotone_in_m (m1 m2 rhoNum rhoDen : Nat) (hle : m1 ≤ m2) :
    deffNum m1 rhoNum rhoDen ≤ deffNum m2 rhoNum rhoDen := by
  unfold deffNum
  have hsub : m1 - 1 ≤ m2 - 1 := Nat.sub_le_sub_right hle 1
  have hmul : (m1 - 1) * rhoNum ≤ (m2 - 1) * rhoNum := Nat.mul_le_mul_right rhoNum hsub
  exact Nat.add_le_add_left hmul rhoDen

/-- Strict variance underestimation under duplicate cluster rows: whenever `m ≥ 2` and `ρ > 0`,
`DEFF > 1` strictly. -/
theorem st3_deff_strictly_gt_one_when_duplicated
    (m rhoNum rhoDen : Nat) (hm : 2 ≤ m) (hrho : 0 < rhoNum) :
    rhoDen < deffNum m rhoNum rhoDen := by
  unfold deffNum
  have h1 : 1 ≤ m - 1 := Nat.sub_le_sub_right hm 1
  have hprod : 0 < (m - 1) * rhoNum := Nat.mul_pos h1 hrho
  have hlt : rhoDen + 0 < rhoDen + (m - 1) * rhoNum := Nat.add_lt_add_left hprod rhoDen
  rw [Nat.add_zero] at hlt
  exact hlt

/-- Refutation of `BUG3` (`ATK-06`): duplicate cluster rows `m = 4, ρ = 1` inflate `DEFF = 4 > 1`. -/
theorem bug3_cluster_pseudoreplication_refuted :
    deffNum 4 1 1 = 4 ∧ 1 < deffNum 4 1 1 := by
  decide

/-- Constructive membership check in a `List Nat`. -/
def containsNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || containsNat x ys

private theorem containsNat_true_iff_mem (x : Nat) (xs : List Nat) :
    containsNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons y ys ih =>
    change (decide (y = x) || containsNat x ys) = true ↔ x ∈ y :: ys
    constructor
    · intro h
      cases hby : decide (y = x) with
      | true =>
        have heq : y = x := of_decide_eq_true hby
        rw [heq]
        exact List.mem_cons_self
      | false =>
        rw [hby] at h
        exact List.mem_cons_of_mem y (ih.mp h)
    · intro hmem
      cases hmem with
      | head =>
        have hself : decide (x = x) = true := decide_eq_true rfl
        rw [hself]
        rfl
      | tail _ htl =>
        have hr : containsNat x ys = true := ih.mpr htl
        rw [hr]
        cases decide (y = x) <;> rfl

/-- Duplicate cluster-ID scanner (`true` iff some ID appears more than once). -/
def hasDuplicateClusterIds : List Nat → Bool
  | [] => false
  | x :: xs => containsNat x xs || hasDuplicateClusterIds xs

/-- Constructive cluster-ID deduplicator preserving unique cluster IDs. -/
def dedupClusterIds : List Nat → List Nat
  | [] => []
  | x :: xs =>
      let rest := dedupClusterIds xs
      match containsNat x rest with
      | true => rest
      | false => x :: rest

theorem hasDuplicateClusterIds_false_iff_nodup (ids : List Nat) :
    hasDuplicateClusterIds ids = false ↔ ids.Nodup := by
  induction ids with
  | nil =>
    constructor
    · intro _; exact List.Pairwise.nil
    · intro _; rfl
  | cons x xs ih =>
    change (containsNat x xs || hasDuplicateClusterIds xs) = false ↔ List.Pairwise (· ≠ ·) (x :: xs)
    constructor
    · intro h
      have hpair := (Bool.or_eq_false_iff.mp h)
      refine List.Pairwise.cons ?_ (ih.mp hpair.2)
      intro y hy heq
      rw [← heq] at hy
      have htrue := (containsNat_true_iff_mem x xs).mpr hy
      rw [hpair.1] at htrue
      cases htrue
    · intro hnd
      cases hnd with
      | cons hhead htail =>
        have hrest : hasDuplicateClusterIds xs = false := ih.mpr htail
        have hc : containsNat x xs = false := by
          cases hct : containsNat x xs with
          | false => rfl
          | true =>
            have hmem := (containsNat_true_iff_mem x xs).mp hct
            exact False.elim (hhead x hmem rfl)
        rw [hc, hrest]
        rfl

/-- Constructive soundness of `dedupClusterIds`: output is always duplicate-free (`Nodup`). -/
theorem dedupClusterIds_nodup (ids : List Nat) :
    (dedupClusterIds ids).Nodup := by
  induction ids with
  | nil =>
    exact List.Pairwise.nil
  | cons x xs ih =>
    change List.Pairwise (· ≠ ·) (match containsNat x (dedupClusterIds xs) with
      | true => dedupClusterIds xs
      | false => x :: dedupClusterIds xs)
    cases hct : containsNat x (dedupClusterIds xs) with
    | true => exact ih
    | false =>
      refine List.Pairwise.cons ?_ ih
      intro y hy heq
      rw [← heq] at hy
      have htrue := (containsNat_true_iff_mem x (dedupClusterIds xs)).mpr hy
      rw [hct] at htrue
      cases htrue

/-- Executable Law ST3 cluster & alpha-spending combined checker. -/
def checkClusterAndSpending (ids : List Nat) (gammas : List Nat) (G : Nat) : Bool :=
  !hasDuplicateClusterIds ids && checkAlphaSpending gammas G

end StatCert.MultipleTestingAndCluster
