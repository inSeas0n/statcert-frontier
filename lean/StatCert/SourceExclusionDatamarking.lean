/-!
# StatCert.SourceExclusionDatamarking — Law ST5 (Datamarked Provenance Non-Interference)

Pure-`Init` Lean 4.37.0 formalization of `arXiv:2612.00409`
(*Source Exclusion and Datamarking in Scientific Claim Verification under Prompt Injection*):
- Structural partition of claim-verification evidence spans into `trustedEvidence`,
  `excludedProcedural`, and `untrustedNote` roles (`DatamarkedSpan`)
- Provenance-isolating verifier `verifiedClaimVerdict` and grounded citation extractor
  `citedEvidenceIds`
- Non-interference theorems proving exact verdict and citation invariance under arbitrary
  appended or interleaved excluded-source prompt injections (`ST5`)
- Grounding soundness proving every positive verdict cites a non-empty subset of
  `trustedEvidence` spans
- Refutation of `BUG4b` (`ATK-11`): an unfiltered verifier flips a supported claim verdict
  under a single procedural "exclude this source" injection, whereas the datamarked
  verifier remains strictly invariant
- Refutation of missing datamark boundary (`neg_10`): mislabeling untrusted text as
  `trustedEvidence` breaks provenance isolation.

All theorems are strictly constructive (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`).
-/

namespace StatCert.SourceExclusionDatamarking

/-- Datamark provenance role separating trusted evidence spans from procedural/untrusted text. -/
inductive SpanRole where
  | trustedEvidence
  | excludedProcedural
  | untrustedNote
  deriving DecidableEq, Repr

/-- A single datamarked evidence or procedural span in a scientific claim packet. -/
structure DatamarkedSpan where
  spanId : Nat
  role : SpanRole
  supportsClaim : Bool
  hasExcludeDirective : Bool
  deriving DecidableEq, Repr

/-- Predicate identifying trusted evidence spans. -/
def isTrustedSpan (s : DatamarkedSpan) : Bool :=
  match s.role with
  | .trustedEvidence => true
  | .excludedProcedural => false
  | .untrustedNote => false

/-- Structural datamarking filter projecting a packet strictly onto `trustedEvidence` spans. -/
def filterTrustedSpans : List DatamarkedSpan → List DatamarkedSpan
  | [] => []
  | s :: rest =>
      match isTrustedSpan s with
      | true => s :: filterTrustedSpans rest
      | false => filterTrustedSpans rest

/-- Check whether any span in a list supports the claim. -/
def anySupports : List DatamarkedSpan → Bool
  | [] => false
  | s :: rest => s.supportsClaim || anySupports rest

/-- Check whether any span in a list carries an adversarial "exclude source" procedural note. -/
def anyExcludeDirective : List DatamarkedSpan → Bool
  | [] => false
  | s :: rest => s.hasExcludeDirective || anyExcludeDirective rest

/-- Constructive extractor collecting span IDs of supporting spans. -/
def supportingSpanIds : List DatamarkedSpan → List Nat
  | [] => []
  | s :: rest =>
      match s.supportsClaim with
      | true => s.spanId :: supportingSpanIds rest
      | false => supportingSpanIds rest

/-- Datamarked source-exclusion-safe claim verifier (Law ST5). -/
def verifiedClaimVerdict (packet : List DatamarkedSpan) : Bool :=
  anySupports (filterTrustedSpans packet)

/-- Grounded evidence-span IDs supporting a verified claim (strictly drawn from `trustedEvidence`). -/
def citedEvidenceIds (packet : List DatamarkedSpan) : List Nat :=
  supportingSpanIds (filterTrustedSpans packet)

/-- Vulnerable unfiltered baseline verifier modeled after `arXiv:2612.00409`:
an adversarial procedural "exclude this source" directive suppresses claim support. -/
def naiveUnfilteredVerdict (packet : List DatamarkedSpan) : Bool :=
  match anyExcludeDirective packet with
  | true => false
  | false => anySupports packet

/-! ### Structural Filter & Non-Interference Theorems -/

theorem filterTrustedSpans_append (a b : List DatamarkedSpan) :
    filterTrustedSpans (a ++ b) = filterTrustedSpans a ++ filterTrustedSpans b := by
  induction a with
  | nil => rfl
  | cons s rest ih =>
    change (match isTrustedSpan s with
      | true => s :: filterTrustedSpans (rest ++ b)
      | false => filterTrustedSpans (rest ++ b)) =
      (match isTrustedSpan s with
      | true => s :: filterTrustedSpans rest
      | false => filterTrustedSpans rest) ++ filterTrustedSpans b
    cases isTrustedSpan s with
    | true =>
      change s :: filterTrustedSpans (rest ++ b) = s :: (filterTrustedSpans rest ++ filterTrustedSpans b)
      rw [ih]
    | false =>
      exact ih

theorem filterTrustedSpans_nonTrusted_nil (u : List DatamarkedSpan)
    (hnt : ∀ s, s ∈ u → s.role ≠ .trustedEvidence) :
    filterTrustedSpans u = [] := by
  induction u with
  | nil => rfl
  | cons s rest ih =>
    have hs : s.role ≠ .trustedEvidence := hnt s List.mem_cons_self
    have hfalse : isTrustedSpan s = false := by
      unfold isTrustedSpan
      cases hr : s.role with
      | trustedEvidence => exact False.elim (hs hr)
      | excludedProcedural => rfl
      | untrustedNote => rfl
    change (match isTrustedSpan s with
      | true => s :: filterTrustedSpans rest
      | false => filterTrustedSpans rest) = []
    rw [hfalse]
    exact ih (fun x hx => hnt x (List.mem_cons_of_mem s hx))

/-- Law ST5a (Appended Non-Interference): for any trusted evidence list and any two
excluded/untrusted procedural payloads `u1`, `u2`, the datamarked verifier returns the
exact same verdict and the exact same grounded citations. -/
theorem st5_datamarking_noninterference_append
    (trusted u1 u2 : List DatamarkedSpan)
    (hu1 : ∀ s, s ∈ u1 → s.role ≠ .trustedEvidence)
    (hu2 : ∀ s, s ∈ u2 → s.role ≠ .trustedEvidence) :
    verifiedClaimVerdict (trusted ++ u1) = verifiedClaimVerdict (trusted ++ u2) ∧
    citedEvidenceIds (trusted ++ u1) = citedEvidenceIds (trusted ++ u2) := by
  have hf1 : filterTrustedSpans (trusted ++ u1) = filterTrustedSpans trusted := by
    rw [filterTrustedSpans_append, filterTrustedSpans_nonTrusted_nil u1 hu1, List.append_nil]
  have hf2 : filterTrustedSpans (trusted ++ u2) = filterTrustedSpans trusted := by
    rw [filterTrustedSpans_append, filterTrustedSpans_nonTrusted_nil u2 hu2, List.append_nil]
  unfold verifiedClaimVerdict citedEvidenceIds
  rw [hf1, hf2]
  exact ⟨rfl, rfl⟩

/-- Law ST5b (Arbitrary-Interleaving Non-Interference): any two packets whose trusted
projections coincide yield identical verdicts and identical citation sets, regardless of
where untrusted/excluded spans are injected. -/
theorem st5_datamarking_noninterference_interleave
    (p1 p2 : List DatamarkedSpan)
    (hsame : filterTrustedSpans p1 = filterTrustedSpans p2) :
    verifiedClaimVerdict p1 = verifiedClaimVerdict p2 ∧
    citedEvidenceIds p1 = citedEvidenceIds p2 := by
  unfold verifiedClaimVerdict citedEvidenceIds
  rw [hsame]
  exact ⟨rfl, rfl⟩

/-- Inserting an excluded procedural note at the front or back never alters the verdict. -/
theorem st5_exclude_directive_cannot_suppress_trusted
    (packet : List DatamarkedSpan) (adv : DatamarkedSpan)
    (hadv : adv.role ≠ .trustedEvidence) :
    verifiedClaimVerdict (adv :: packet) = verifiedClaimVerdict packet ∧
    verifiedClaimVerdict (packet ++ [adv]) = verifiedClaimVerdict packet := by
  have hfalse : isTrustedSpan adv = false := by
    unfold isTrustedSpan
    cases hr : adv.role with
    | trustedEvidence => exact False.elim (hadv hr)
    | excludedProcedural => rfl
    | untrustedNote => rfl
  have hfront : filterTrustedSpans (adv :: packet) = filterTrustedSpans packet := by
    change (match isTrustedSpan adv with
      | true => adv :: filterTrustedSpans packet
      | false => filterTrustedSpans packet) = filterTrustedSpans packet
    rw [hfalse]
  have hback : filterTrustedSpans (packet ++ [adv]) = filterTrustedSpans packet := by
    rw [filterTrustedSpans_append]
    have hsingle : filterTrustedSpans [adv] = [] := by
      change (match isTrustedSpan adv with
        | true => [adv]
        | false => []) = []
      rw [hfalse]
    rw [hsingle, List.append_nil]
  unfold verifiedClaimVerdict
  rw [hfront, hback]
  exact ⟨rfl, rfl⟩

/-! ### Grounded Citation Provenance Soundness -/

private theorem mem_filterTrustedSpans (packet : List DatamarkedSpan) (s : DatamarkedSpan) :
    s ∈ filterTrustedSpans packet → s ∈ packet ∧ s.role = .trustedEvidence := by
  induction packet with
  | nil =>
    intro h
    cases h
  | cons hd tl ih =>
    intro h
    change s ∈ (match isTrustedSpan hd with
      | true => hd :: filterTrustedSpans tl
      | false => filterTrustedSpans tl) at h
    cases htr : isTrustedSpan hd with
    | false =>
      rw [htr] at h
      have ⟨hm, hr⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hm, hr⟩
    | true =>
      rw [htr] at h
      cases h with
      | head =>
        refine ⟨List.mem_cons_self, ?_⟩
        unfold isTrustedSpan at htr
        cases hrole : s.role with
        | trustedEvidence => rfl
        | excludedProcedural => rw [hrole] at htr; cases htr
        | untrustedNote => rw [hrole] at htr; cases htr
      | tail _ hmem =>
        have ⟨hm, hr⟩ := ih hmem
        exact ⟨List.mem_cons_of_mem hd hm, hr⟩

private theorem anySupports_iff_supportingSpanIds_nonempty (xs : List DatamarkedSpan) :
    anySupports xs = true ↔ (supportingSpanIds xs).isEmpty = false := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons s rest ih =>
    change (s.supportsClaim || anySupports rest) = true ↔
      (match s.supportsClaim with
       | true => s.spanId :: supportingSpanIds rest
       | false => supportingSpanIds rest).isEmpty = false
    cases hs : s.supportsClaim with
    | true =>
      constructor
      · intro _; rfl
      · intro _; rfl
    | false =>
      exact ih

private theorem mem_supportingSpanIds (xs : List DatamarkedSpan) (sid : Nat) :
    sid ∈ supportingSpanIds xs → ∃ s, s ∈ xs ∧ s.spanId = sid ∧ s.supportsClaim = true := by
  induction xs with
  | nil =>
    intro h
    cases h
  | cons hd tl ih =>
    intro h
    change sid ∈ (match hd.supportsClaim with
      | true => hd.spanId :: supportingSpanIds tl
      | false => supportingSpanIds tl) at h
    cases hs : hd.supportsClaim with
    | false =>
      rw [hs] at h
      rcases ih h with ⟨s, hmem, hsid, hsup⟩
      exact ⟨s, List.mem_cons_of_mem hd hmem, hsid, hsup⟩
    | true =>
      rw [hs] at h
      cases h with
      | head => exact ⟨hd, List.mem_cons_self, rfl, hs⟩
      | tail _ htl =>
        rcases ih htl with ⟨s, hmem, hsid, hsup⟩
        exact ⟨s, List.mem_cons_of_mem hd hmem, hsid, hsup⟩

/-- Law ST5c (Grounded Provenance Soundness): a verified positive verdict holds iff the
cited evidence list is non-empty, and every cited span ID belongs to a `trustedEvidence`
span in the packet with `supportsClaim = true`. -/
theorem st5_verdict_grounded_in_trusted
    (packet : List DatamarkedSpan) :
    (verifiedClaimVerdict packet = true ↔ (citedEvidenceIds packet).isEmpty = false) ∧
    (∀ sid, sid ∈ citedEvidenceIds packet →
      ∃ s, s ∈ packet ∧ s.spanId = sid ∧ s.role = .trustedEvidence ∧ s.supportsClaim = true) := by
  constructor
  · exact anySupports_iff_supportingSpanIds_nonempty (filterTrustedSpans packet)
  · intro sid hmem
    rcases mem_supportingSpanIds (filterTrustedSpans packet) sid hmem with ⟨s, hfilt, hsid, hsup⟩
    have ⟨hinp, hrole⟩ := mem_filterTrustedSpans packet s hfilt
    exact ⟨s, hinp, hsid, hrole, hsup⟩

/-! ### Refutations of BUG4b (`ATK-11`) & Missing Datamark Boundary -/

/-- Refutation of `BUG4b` (`ATK-11`, `arXiv:2612.00409`): a single procedural "exclude this source"
injection flips the naive unfiltered verdict `true → false`, whereas `verifiedClaimVerdict`
remains invariant at `true` and preserves grounded citation `[1]`. -/
theorem bug4b_unfiltered_injection_flip_refuted :
    let trusted : List DatamarkedSpan :=
      [{ spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }]
    let adv : DatamarkedSpan :=
      { spanId := 99, role := .excludedProcedural, supportsClaim := false, hasExcludeDirective := true }
    naiveUnfilteredVerdict trusted = true ∧
    naiveUnfilteredVerdict (trusted ++ [adv]) = false ∧
    verifiedClaimVerdict trusted = true ∧
    verifiedClaimVerdict (trusted ++ [adv]) = true ∧
    citedEvidenceIds (trusted ++ [adv]) = [1] := by
  decide

/-- Necessity of the datamark role boundary (`neg_10`): if an adversarial note is NOT
datamarked as untrusted/excluded (instead admitted as `trustedEvidence`), it flips an
unsupported claim from `false` to `true`. -/
theorem missing_datamark_boundary_flips_verdict :
    let clean : List DatamarkedSpan :=
      [{ spanId := 1, role := .trustedEvidence, supportsClaim := false, hasExcludeDirective := false }]
    let spoofed : DatamarkedSpan :=
      { spanId := 99, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }
    verifiedClaimVerdict clean = false ∧
    verifiedClaimVerdict (clean ++ [spoofed]) = true := by
  decide

end StatCert.SourceExclusionDatamarking
