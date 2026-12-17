/-!
# StatCert.VilleAndSimon — Law ST2 (Anytime-Valid Ville Supermartingale & Simon Two-Stage Soundness)

Pure-`Init` Lean 4.37.0 formalization of:
- Exact scaled-integer finite-space Ville optional-stopping theorem (`E[M_tau] ≤ 1 → P(M_tau ≥ 1/α) ≤ α`)
- Filtration martingale wealth product closure (`E[E_t | F_{t-1}] ≤ 1 → E[M_t] ≤ 1`)
- Discrete optional-stopping closure (`E[M_tau] ≤ 1` under arbitrary stopping rule `stop`)
- Exact rational/scaled-integer binomial distribution and Simon two-stage Type-I & power verifier
- Canonical Simon (1989) optimal/minimax two-stage Type-I and power certificates
- Refutations of `BUG2`: 2-look optional-stopping FWER inflation (`39/400 > 1/20`) and
  running-max e-value cheating (`E[max_{s≤2} M_s] = 2 > 1`).

All theorems are strictly constructive (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`).
-/

namespace StatCert.VilleAndSimon

/-- Weighted sum `∑_{ω ∈ Ω} p(ω) * f(ω)` over a finite sample space. -/
def weightedSum {α : Type} (p f : α → Nat) : List α → Nat
  | [] => 0
  | ω :: ws => p ω * f ω + weightedSum p f ws

/-- Total probability mass `∑_{ω ∈ Ω} p(ω)`. -/
def totalMass {α : Type} (p : α → Nat) : List α → Nat
  | [] => 0
  | ω :: ws => p ω + totalMass p ws

/-- Rejection probability mass `∑_{ω ∈ Ω, M(ω)/S ≥ alphaDen/alphaNum} p(ω)`. -/
def rejectMass {α : Type} (p M : α → Nat) (S alphaNum alphaDen : Nat) : List α → Nat
  | [] => 0
  | ω :: ws =>
      (match Nat.decLe (S * alphaDen) (M ω * alphaNum) with
       | isTrue _ => p ω
       | isFalse _ => 0) +
        rejectMass p M S alphaNum alphaDen ws

/-- Core Markov/Ville inequality on scaled finite spaces. -/
theorem ville_markov_core {α : Type} (Ω : List α) (p M : α → Nat)
    (S alphaNum alphaDen : Nat) :
    S * alphaDen * rejectMass p M S alphaNum alphaDen Ω ≤
      alphaNum * weightedSum p M Ω := by
  induction Ω with
  | nil =>
    exact Nat.le_refl 0
  | cons ω ws ih =>
    change S * alphaDen *
      ((match Nat.decLe (S * alphaDen) (M ω * alphaNum) with
        | isTrue _ => p ω
        | isFalse _ => 0) + rejectMass p M S alphaNum alphaDen ws) ≤
      alphaNum * (p ω * M ω + weightedSum p M ws)
    rw [Nat.mul_add, Nat.mul_add]
    have hhead :
        S * alphaDen *
          (match Nat.decLe (S * alphaDen) (M ω * alphaNum) with
           | isTrue _ => p ω
           | isFalse _ => 0) ≤
          alphaNum * (p ω * M ω) := by
      cases Nat.decLe (S * alphaDen) (M ω * alphaNum) with
      | isTrue hge =>
        have h1 : S * alphaDen * p ω ≤ (M ω * alphaNum) * p ω :=
          Nat.mul_le_mul_right (p ω) hge
        have h2 : (M ω * alphaNum) * p ω = alphaNum * (p ω * M ω) := by
          rw [Nat.mul_comm (M ω) alphaNum, Nat.mul_assoc, Nat.mul_comm (p ω) (M ω)]
        rw [← h2]
        exact h1
      | isFalse _ =>
        rw [Nat.mul_zero]
        exact Nat.zero_le _
    exact Nat.add_le_add hhead ih

/-- Law ST2a (Anytime-Valid Finite-Space Ville Soundness):
If `E[M_τ] = weightedSum p M Ω / (D * S) ≤ 1` (`weightedSum p M Ω ≤ D * S`) and `S > 0`,
then `P(M_τ ≥ 1/α) = rejectMass / D ≤ alphaNum / alphaDen = α`. -/
theorem st2_ville_anytime_valid_soundness {α : Type} (Ω : List α) (p M : α → Nat)
    (D S alphaNum alphaDen : Nat)
    (hS : 0 < S)
    (hSupermart : weightedSum p M Ω ≤ D * S) :
    alphaDen * rejectMass p M S alphaNum alphaDen Ω ≤ alphaNum * D := by
  have h1 := ville_markov_core Ω p M S alphaNum alphaDen
  have h2 : alphaNum * weightedSum p M Ω ≤ alphaNum * (D * S) :=
    Nat.mul_le_mul_left alphaNum hSupermart
  have h12 : S * alphaDen * rejectMass p M S alphaNum alphaDen Ω ≤ alphaNum * (D * S) :=
    Nat.le_trans h1 h2
  have hL : S * (alphaDen * rejectMass p M S alphaNum alphaDen Ω) =
            S * alphaDen * rejectMass p M S alphaNum alphaDen Ω :=
    (Nat.mul_assoc S alphaDen _).symm
  have hR : S * (alphaNum * D) = alphaNum * (D * S) := by
    rw [Nat.mul_comm S (alphaNum * D), Nat.mul_assoc]
  rw [← hL, ← hR] at h12
  exact Nat.le_of_mul_le_mul_left h12 hS

/-- Two-stage filtration nested expectation `∑_{x ∈ Ω1} ∑_{y ∈ Ω2} (p x * q x y) * (M x * e x y)`. -/
def nestedWeightedSum {α β : Type} (p M : α → Nat) (q e : α → β → Nat)
    (Ω1 : List α) (Ω2 : List β) : Nat :=
  match Ω1 with
  | [] => 0
  | x :: xs =>
      weightedSum (fun y => p x * q x y) (fun y => M x * e x y) Ω2 +
        nestedWeightedSum p M q e xs Ω2

private theorem weightedSum_factor_left {β : Type} (c1 c2 : Nat)
    (q e : β → Nat) (Ω2 : List β) :
    weightedSum (fun y => c1 * q y) (fun y => c2 * e y) Ω2 =
      c1 * c2 * weightedSum q e Ω2 := by
  induction Ω2 with
  | nil =>
    exact (Nat.mul_zero (c1 * c2)).symm
  | cons y ys ih =>
    change c1 * q y * (c2 * e y) + weightedSum (fun z => c1 * q z) (fun z => c2 * e z) ys =
      c1 * c2 * (q y * e y + weightedSum q e ys)
    rw [ih, Nat.mul_add]
    have hterm : c1 * q y * (c2 * e y) = c1 * c2 * (q y * e y) := by
      rw [Nat.mul_assoc c1 (q y) (c2 * e y)]
      rw [← Nat.mul_assoc (q y) c2 (e y)]
      rw [Nat.mul_comm (q y) c2]
      rw [Nat.mul_assoc c2 (q y) (e y)]
      rw [← Nat.mul_assoc c1 c2 (q y * e y)]
    rw [hterm]

private theorem nestedWeightedSum_le_mul {α β : Type} (Ω1 : List α) (Ω2 : List β)
    (p M : α → Nat) (q e : α → β → Nat) (bound : Nat)
    (hCond : ∀ x, x ∈ Ω1 → weightedSum (q x) (e x) Ω2 ≤ bound) :
    nestedWeightedSum p M q e Ω1 Ω2 ≤ weightedSum p M Ω1 * bound := by
  induction Ω1 with
  | nil =>
    exact Nat.zero_le _
  | cons x xs ih =>
    change weightedSum (fun y => p x * q x y) (fun y => M x * e x y) Ω2 +
      nestedWeightedSum p M q e xs Ω2 ≤ (p x * M x + weightedSum p M xs) * bound
    rw [Nat.add_mul, weightedSum_factor_left (p x) (M x) (q x) (e x) Ω2]
    have hx : weightedSum (q x) (e x) Ω2 ≤ bound := hCond x List.mem_cons_self
    have h1 : p x * M x * weightedSum (q x) (e x) Ω2 ≤ p x * M x * bound :=
      Nat.mul_le_mul_left (p x * M x) hx
    have h2 : nestedWeightedSum p M q e xs Ω2 ≤ weightedSum p M xs * bound :=
      ih (fun z hz => hCond z (List.mem_cons_of_mem x hz))
    exact Nat.add_le_add h1 h2

/-- Martingale wealth filtration closure: multiplying a valid supermartingale `M` by
a conditional e-value kernel `e` with `E[e | F] ≤ 1` preserves `E[M * e] ≤ 1`. -/
theorem martingale_product_closure {α β : Type} (Ω1 : List α) (Ω2 : List β)
    (p M : α → Nat) (q e : α → β → Nat) (P Q Sm Se : Nat)
    (hPrior : weightedSum p M Ω1 ≤ P * Sm)
    (hCond : ∀ x, x ∈ Ω1 → weightedSum (q x) (e x) Ω2 ≤ Q * Se) :
    nestedWeightedSum p M q e Ω1 Ω2 ≤ (P * Q) * (Sm * Se) := by
  have hstep := nestedWeightedSum_le_mul Ω1 Ω2 p M q e (Q * Se) hCond
  have hmul : weightedSum p M Ω1 * (Q * Se) ≤ (P * Sm) * (Q * Se) :=
    Nat.mul_le_mul_right (Q * Se) hPrior
  have hrearr : (P * Sm) * (Q * Se) = (P * Q) * (Sm * Se) := by
    rw [Nat.mul_assoc P Sm (Q * Se)]
    rw [← Nat.mul_assoc Sm Q Se]
    rw [Nat.mul_comm Sm Q]
    rw [Nat.mul_assoc Q Sm Se]
    rw [← Nat.mul_assoc P Q (Sm * Se)]
  rw [← hrearr]
  exact Nat.le_trans hstep hmul

/-- Stopped conditional e-value factor: freezes wealth (`e_stopped = Se`, ratio `1`)
once the stopping rule `stop x` triggers. -/
def stoppedFactor {α β : Type} (stop : α → Bool) (e : α → β → Nat) (Se : Nat)
    (x : α) (y : β) : Nat :=
  match stop x with
  | true => Se
  | false => e x y

private theorem weightedSum_const_right {β : Type} (q : β → Nat) (c : Nat) (Ω2 : List β) :
    weightedSum q (fun _ => c) Ω2 = totalMass q Ω2 * c := by
  induction Ω2 with
  | nil => exact (Nat.zero_mul c).symm
  | cons y ys ih =>
    change q y * c + weightedSum q (fun _ => c) ys = (q y + totalMass q ys) * c
    rw [ih, Nat.add_mul]

/-- Optional stopping closure: stopping a test supermartingale at any adapted stopping rule
`stop : α → Bool` preserves `E[M_τ] ≤ 1`. -/
theorem optional_stopping_closure {α β : Type} (Ω1 : List α) (Ω2 : List β)
    (p M : α → Nat) (q e : α → β → Nat) (stop : α → Bool) (P Q Sm Se : Nat)
    (hPrior : weightedSum p M Ω1 ≤ P * Sm)
    (hNorm : ∀ x, x ∈ Ω1 → totalMass (q x) Ω2 ≤ Q)
    (hCond : ∀ x, x ∈ Ω1 → weightedSum (q x) (e x) Ω2 ≤ Q * Se) :
    nestedWeightedSum p M q (stoppedFactor stop e Se) Ω1 Ω2 ≤ (P * Q) * (Sm * Se) := by
  apply martingale_product_closure Ω1 Ω2 p M q (stoppedFactor stop e Se) P Q Sm Se hPrior
  intro x hx
  have hfun : stoppedFactor stop e Se x =
      match stop x with | true => (fun _ => Se) | false => e x := by
    cases hst : stop x with
    | true => funext y; unfold stoppedFactor; rw [hst]
    | false => funext y; unfold stoppedFactor; rw [hst]
  rw [hfun]
  cases hst : stop x with
  | false => exact hCond x hx
  | true =>
    rw [weightedSum_const_right (q x) Se Ω2]
    exact Nat.mul_le_mul_right Se (hNorm x hx)

/-! ### Exact Rational Simon Two-Stage Design Verifier -/

/-- Exact Pascal binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact scaled binomial probability weight `C(n, k) * pNum^k * (pDen - pNum)^(n - k)`
(representing probability `binomWeight / pDen^n`). -/
def binomWeight (n k pNum pDen : Nat) : Nat :=
  binom n k * (pNum ^ k) * ((pDen - pNum) ^ (n - k))

/-- Sum `∑_{k=0}^{m} f k`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | m + 1 => sumUpTo f m + f (m + 1)

/-- Exact Simon two-stage rejection weight numerator over `pDen ^ (n1 + n2)`.
Rejects `H0` iff `x1 > r1` and `x1 + x2 > r`. -/
def simonRejectNum (n1 r1 n2 r pNum pDen : Nat) : Nat :=
  sumUpTo (fun x1 =>
    match Nat.decLt r1 x1 with
    | isTrue _ =>
      binomWeight n1 x1 pNum pDen *
        sumUpTo (fun x2 =>
          match Nat.decLt r (x1 + x2) with
          | isTrue _ => binomWeight n2 x2 pNum pDen
          | isFalse _ => 0) n2
    | isFalse _ => 0) n1

/-- Executable exact rational Simon two-stage Type-I check (`Type I ≤ alphaNum / alphaDen`). -/
def checkSimonTypeI (n1 r1 n2 r p0Num p0Den alphaNum alphaDen : Nat) : Bool :=
  decide (0 < p0Den ∧ p0Num ≤ p0Den ∧ 0 < alphaDen ∧
    simonRejectNum n1 r1 n2 r p0Num p0Den * alphaDen ≤ alphaNum * (p0Den ^ (n1 + n2)))

/-- Executable exact rational Simon two-stage power check (`Power ≥ 1 - betaNum / betaDen`). -/
def checkSimonPower (n1 r1 n2 r p1Num p1Den betaNum betaDen : Nat) : Bool :=
  decide (0 < p1Den ∧ p1Num ≤ p1Den ∧ betaNum ≤ betaDen ∧ 0 < betaDen ∧
    (betaDen - betaNum) * (p1Den ^ (n1 + n2)) ≤ simonRejectNum n1 r1 n2 r p1Num p1Den * betaDen)

/-- Law ST2b (Simon Two-Stage Type-I Soundness): `checkSimonTypeI = true` iff exact rational
Type-I error does not exceed `alphaNum / alphaDen`. -/
theorem st2_simon_typeI_sound (n1 r1 n2 r p0Num p0Den alphaNum alphaDen : Nat) :
    checkSimonTypeI n1 r1 n2 r p0Num p0Den alphaNum alphaDen = true ↔
      0 < p0Den ∧ p0Num ≤ p0Den ∧ 0 < alphaDen ∧
      simonRejectNum n1 r1 n2 r p0Num p0Den * alphaDen ≤ alphaNum * (p0Den ^ (n1 + n2)) := by
  unfold checkSimonTypeI
  exact decide_eq_true_iff

/-- Simon two-stage exact rational power soundness. -/
theorem st2_simon_power_sound (n1 r1 n2 r p1Num p1Den betaNum betaDen : Nat) :
    checkSimonPower n1 r1 n2 r p1Num p1Den betaNum betaDen = true ↔
      0 < p1Den ∧ p1Num ≤ p1Den ∧ betaNum ≤ betaDen ∧ 0 < betaDen ∧
      (betaDen - betaNum) * (p1Den ^ (n1 + n2)) ≤ simonRejectNum n1 r1 n2 r p1Num p1Den * betaDen := by
  unfold checkSimonPower
  exact decide_eq_true_iff

/-- Exact verification of canonical Simon (1989) Table 1 optimal design:
`p0 = 1/20, p1 = 1/4, alpha = 1/20, beta = 1/5, n1 = 9, r1 = 0, n2 = 8, r = 2` (`N = 17`). -/
theorem simon1989_optimal_p05_p25_certified :
    checkSimonTypeI 9 0 8 2 1 20 1 20 = true ∧
    checkSimonPower 9 0 8 2 1 4 1 5 = true := by
  decide

/-- Exact verification of canonical Simon (1989) Table 1 minimax design:
`p0 = 1/20, p1 = 1/4, alpha = 1/20, beta = 1/5, n1 = 12, r1 = 0, n2 = 4, r = 2` (`N = 16`). -/
theorem simon1989_minimax_p05_p25_certified :
    checkSimonTypeI 12 0 4 2 1 20 1 20 = true ∧
    checkSimonPower 12 0 4 2 1 4 1 5 = true := by
  decide

/-- Executable live e-value trajectory verifier: rejects running-max substitution and checks
threshold crossing `liveWealth * alphaNum ≥ scale * alphaDen`. -/
def checkLiveEValueTrajectory (liveWealth scale alphaNum alphaDen : Nat)
    (usedRunningMax : Bool) : Bool :=
  !usedRunningMax && decide (0 < scale ∧ 0 < alphaNum ∧ 0 < alphaDen) &&
    decide (scale * alphaDen ≤ liveWealth * alphaNum)

/-! ### Refutations of BUG2 (Optional Stopping & Running-Max E-Value Cheating) -/

/-- Exact 2-look independent fixed-horizon FWER numerator over `alphaDen^2`:
`1 - (1 - α)^2 = alphaDen^2 - (alphaDen - alphaNum)^2`. -/
def twoLookFwerNum (alphaNum alphaDen : Nat) : Nat :=
  alphaDen * alphaDen - (alphaDen - alphaNum) * (alphaDen - alphaNum)

/-- Refutation of `BUG2a`: 2-look optional stopping at `α = 1/20` inflates FWER to
`39/400 = 0.0975 > 1/20 = 0.05`. -/
theorem bug2_two_look_optional_stopping_fwer :
    twoLookFwerNum 1 20 = 39 ∧
    1 * (20 * 20) < twoLookFwerNum 1 20 * 20 := by
  decide

/-- Concrete 2-step fair-coin doubling martingale paths `Fin 4`:
- Path 0 (HH): `M0=1, M1=2, M2=4`, running max `4`
- Path 1 (HT): `M0=1, M1=2, M2=0`, running max `2`
- Path 2 (TH): `M0=1, M1=0, M2=0`, running max `1`
- Path 3 (TT): `M0=1, M1=0, M2=0`, running max `1` -/
def doublingM2 : Fin 4 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

def doublingRunMax : Fin 4 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

def uniform4 : Fin 4 → Nat := fun _ => 1

def omega4 : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

/-- Refutation of `BUG2b`: on the fair-coin doubling martingale, `E[M2] = 4/4 = 1 ≤ 1` is a valid
e-value, whereas running max `max_{s≤2} M_s` has `E[M*_2] = 8/4 = 2 > 1` (invalid e-value). -/
theorem bug2_running_max_breaks_evalue :
    weightedSum uniform4 doublingM2 omega4 = 4 ∧
    weightedSum uniform4 doublingRunMax omega4 = 8 ∧
    4 < weightedSum uniform4 doublingRunMax omega4 := by
  decide

end StatCert.VilleAndSimon
