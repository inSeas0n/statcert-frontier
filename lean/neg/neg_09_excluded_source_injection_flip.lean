import StatCert

/-!
Negative control 09 (`BUG4b`): claiming the naive unfiltered claim verifier is invariant to
an excluded-source procedural injection MUST fail kernel elaboration (`rc = 1`).
-/

open StatCert.SourceExclusionDatamarking

theorem neg_09_excluded_source_injection_flip :
    let trusted : List DatamarkedSpan :=
      [{ spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }]
    let adv : DatamarkedSpan :=
      { spanId := 99, role := .excludedProcedural, supportsClaim := false, hasExcludeDirective := true }
    naiveUnfilteredVerdict (trusted ++ [adv]) = naiveUnfilteredVerdict trusted := by
  decide
