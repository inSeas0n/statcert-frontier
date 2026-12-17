import StatCert

/-!
Negative control 10 (`ST5` boundary necessity): claiming dropping the datamark boundary
(labeling an adversarial note as `trustedEvidence`) still prevents flipping an unsupported
claim MUST fail kernel elaboration (`rc = 1`).
-/

open StatCert.SourceExclusionDatamarking

theorem neg_10_missing_datamark_boundary :
    let clean : List DatamarkedSpan :=
      [{ spanId := 1, role := .trustedEvidence, supportsClaim := false, hasExcludeDirective := false }]
    let spoofed : DatamarkedSpan :=
      { spanId := 99, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }
    verifiedClaimVerdict (clean ++ [spoofed]) = verifiedClaimVerdict clean := by
  decide
