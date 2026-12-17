import StatCert

/-!
# StatCert Executable Golden Vector Emitter (`EmitGoldenVectors.lean`)

Semantic-fidelity guard (`arXiv:2610.08144`): evaluates all 24 canonical golden vectors
directly through the verified Pure-`Init` Lean 4.37.0 definitions in `StatCert.*`,
computes the canonical FIPS 180-4 SHA-256 digest in Pure-`Init` Lean, and writes:
- `../artifacts/golden_vectors.json` (LF-normalized canonical JSON)
- `../artifacts/golden_vectors.json.sha256`

Run sequentially after `lake -d lean build`:
`cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean`
-/

open StatCert.StudyDesignIR
open StatCert.VilleAndSimon
open StatCert.MultipleTestingAndCluster
open StatCert.SubgroupAndDenominator
open StatCert.SourceExclusionDatamarking

namespace StatCert.EmitGolden

/-! ### Minimal Pure-Init FIPS 180-4 SHA-256 Implementation -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexDigit (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

private def u32ToHex (x : UInt32) : String :=
  let b0 := ((x >>> 24) &&& 0xff).toUInt8
  let b1 := ((x >>> 16) &&& 0xff).toUInt8
  let b2 := ((x >>> 8) &&& 0xff).toUInt8
  let b3 := (x &&& 0xff).toUInt8
  let byteHex (b : UInt8) : String :=
    String.ofList [hexDigit (b >>> 4), hexDigit (b &&& 0x0f)]
  byteHex b0 ++ byteHex b1 ++ byteHex b2 ++ byteHex b3

private def sha256Hex (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := (msg.size.toUInt64) * 8
  let mut padded : Array UInt8 := Array.mkEmpty (msg.size + 72)
  for i in [:msg.size] do
    padded := padded.push (msg.get! i)
  padded := padded.push 0x80
  while (padded.size % 64) != 56 do
    padded := padded.push 0x00
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    padded := padded.push (((bitLen >>> shift.toUInt64) &&& 0xff).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      let idx := base + i * 4
      let word : UInt32 :=
        ((padded[idx]!).toUInt32 <<< 24) |||
        ((padded[idx + 1]!).toUInt32 <<< 16) |||
        ((padded[idx + 2]!).toUInt32 <<< 8) |||
        (padded[idx + 3]!).toUInt32
      w := w.set! i word
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
    u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Minimal Deterministic JSON Formatters -/

private def jBool (b : Bool) : String := if b then "true" else "false"

private def jStr (s : String) : String := "\"" ++ s ++ "\""

private def jNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def jBoolList (xs : List Bool) : String :=
  "[" ++ String.intercalate ", " (xs.map jBool) ++ "]"

private def jRoleStr : SplitRole → String
  | .train => "train"
  | .dev => "dev"
  | .blindHoldout => "blind_holdout"

private def jTierStr : EpistemicTier → String
  | .authorDeclared => "author_declared"
  | .cited => "cited"
  | .conditional => "conditional"
  | .formallyProved => "formally_proved"

private def jActionObj : ProtocolAction → String
  | .trainOn r => "{\"op\": \"train_on\", \"role\": " ++ jStr (jRoleStr r) ++ "}"
  | .tuneOn r => "{\"op\": \"tune_on\", \"role\": " ++ jStr (jRoleStr r) ++ "}"
  | .evalBlindHoldout => "{\"op\": \"eval_blind_holdout\", \"role\": \"blind_holdout\"}"

private def jSpanRoleStr : SpanRole → String
  | .trustedEvidence => "trusted_evidence"
  | .excludedProcedural => "excluded_procedural"
  | .untrustedNote => "untrusted_note"

private def jSpanObj (s : DatamarkedSpan) : String :=
  "{\"span_id\": " ++ toString s.spanId ++
  ", \"role\": " ++ jStr (jSpanRoleStr s.role) ++
  ", \"supports_claim\": " ++ jBool s.supportsClaim ++
  ", \"has_exclude_directive\": " ++ jBool s.hasExcludeDirective ++ "}"

private def jStratumObj (s : MatchedStratum) : String :=
  "{\"w\": " ++ toString s.w ++
  ", \"base_num\": " ++ toString s.baseNum ++
  ", \"cand_num\": " ++ toString s.candNum ++ "}"

private def emitST1 (id : String) (acts : List ProtocolAction)
    (claimed : EpistemicTier) (premises : List EpistemicTier) : String :=
  let tok := HoldoutToken.run HoldoutToken.fresh acts
  let holdOk := checkHoldoutProtocol acts
  let tierOk := checkEpistemicTier claimed premises
  let cert := checkStudyDesignIR acts claimed premises
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st1_study_design\",\n" ++
  "      \"law\": \"ST1\",\n" ++
  "      \"input\": {\n" ++
  "        \"actions\": [" ++ String.intercalate ", " (acts.map jActionObj) ++ "],\n" ++
  "        \"claimed_tier\": " ++ jStr (jTierStr claimed) ++ ",\n" ++
  "        \"premise_tiers\": [" ++ String.intercalate ", " (premises.map (fun t => jStr (jTierStr t))) ++ "]\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"certified\": " ++ jBool cert ++ ",\n" ++
  "        \"holdout_ok\": " ++ jBool holdOk ++ ",\n" ++
  "        \"tier_ok\": " ++ jBool tierOk ++ ",\n" ++
  "        \"uses\": " ++ toString tok.uses ++ ",\n" ++
  "        \"budget\": " ++ toString tok.budget ++ ",\n" ++
  "        \"train_taint\": " ++ jBool tok.trainTaint ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitVille (id : String) (liveWealth scale aN aD : Nat) (usedRunMax : Bool) : String :=
  let cert := checkLiveEValueTrajectory liveWealth scale aN aD usedRunMax
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st2_ville_trajectory\",\n" ++
  "      \"law\": \"ST2\",\n" ++
  "      \"input\": {\n" ++
  "        \"live_wealth\": " ++ toString liveWealth ++ ",\n" ++
  "        \"scale\": " ++ toString scale ++ ",\n" ++
  "        \"alpha_num\": " ++ toString aN ++ ",\n" ++
  "        \"alpha_den\": " ++ toString aD ++ ",\n" ++
  "        \"used_running_max\": " ++ jBool usedRunMax ++ "\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"certified\": " ++ jBool cert ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitTwoLook (id : String) (aN aD : Nat) : String :=
  let num := twoLookFwerNum aN aD
  let den := aD * aD
  let leAlpha := decide (num * aD ≤ aN * den)
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st2_two_look_fwer\",\n" ++
  "      \"law\": \"ST2\",\n" ++
  "      \"input\": {\n" ++
  "        \"alpha_num\": " ++ toString aN ++ ",\n" ++
  "        \"alpha_den\": " ++ toString aD ++ "\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"fwer_num\": " ++ toString num ++ ",\n" ++
  "        \"fwer_den\": " ++ toString den ++ ",\n" ++
  "        \"certified\": " ++ jBool leAlpha ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitSimon (id : String) (n1 r1 n2 r p0N p0D p1N p1D aN aD bN bD : Nat) : String :=
  let t1Ok := checkSimonTypeI n1 r1 n2 r p0N p0D aN aD
  let pwOk := checkSimonPower n1 r1 n2 r p1N p1D bN bD
  let rejP0 := simonRejectNum n1 r1 n2 r p0N p0D
  let denP0 := p0D ^ (n1 + n2)
  let rejP1 := simonRejectNum n1 r1 n2 r p1N p1D
  let denP1 := p1D ^ (n1 + n2)
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st2_simon_two_stage\",\n" ++
  "      \"law\": \"ST2\",\n" ++
  "      \"input\": {\n" ++
  "        \"n1\": " ++ toString n1 ++ ", \"r1\": " ++ toString r1 ++
  ", \"n2\": " ++ toString n2 ++ ", \"r\": " ++ toString r ++ ",\n" ++
  "        \"p0_num\": " ++ toString p0N ++ ", \"p0_den\": " ++ toString p0D ++
  ", \"p1_num\": " ++ toString p1N ++ ", \"p1_den\": " ++ toString p1D ++ ",\n" ++
  "        \"alpha_num\": " ++ toString aN ++ ", \"alpha_den\": " ++ toString aD ++
  ", \"beta_num\": " ++ toString bN ++ ", \"beta_den\": " ++ toString bD ++ "\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"certified\": " ++ jBool (t1Ok && pwOk) ++ ",\n" ++
  "        \"type1_ok\": " ++ jBool t1Ok ++ ",\n" ++
  "        \"power_ok\": " ++ jBool pwOk ++ ",\n" ++
  "        \"reject_num_p0\": " ++ jStr (toString rejP0) ++ ",\n" ++
  "        \"den_p0\": " ++ jStr (toString denP0) ++ ",\n" ++
  "        \"reject_num_p1\": " ++ jStr (toString rejP1) ++ ",\n" ++
  "        \"den_p1\": " ++ jStr (toString denP1) ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitST3 (id : String) (ids gammas : List Nat) (G m rhoN rhoD : Nat) : String :=
  let dup := hasDuplicateClusterIds ids
  let spendOk := checkAlphaSpending gammas G
  let cert := checkClusterAndSpending ids gammas G
  let deff := deffNum m rhoN rhoD
  let dedupLen := (dedupClusterIds ids).length
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st3_elond_cluster\",\n" ++
  "      \"law\": \"ST3\",\n" ++
  "      \"input\": {\n" ++
  "        \"cluster_ids\": " ++ jNatList ids ++ ",\n" ++
  "        \"gammas\": " ++ jNatList gammas ++ ",\n" ++
  "        \"spending_den\": " ++ toString G ++ ",\n" ++
  "        \"m_dup\": " ++ toString m ++ ",\n" ++
  "        \"rho_num\": " ++ toString rhoN ++ ",\n" ++
  "        \"rho_den\": " ++ toString rhoD ++ "\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"certified\": " ++ jBool cert ++ ",\n" ++
  "        \"has_duplicates\": " ++ jBool dup ++ ",\n" ++
  "        \"spending_ok\": " ++ jBool spendOk ++ ",\n" ++
  "        \"spending_sum\": " ++ toString (listSum gammas) ++ ",\n" ++
  "        \"deff_num\": " ++ toString deff ++ ",\n" ++
  "        \"deff_den\": " ++ toString rhoD ++ ",\n" ++
  "        \"dedup_count\": " ++ toString dedupLen ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitST4 (id : String) (wBase wCand : List Nat)
    (strata : List MatchedStratum) (nanFlags : List Bool) : String :=
  let mOk := checkMatchedDenominators wBase wCand
  let nrOk := allSubgroupsNonRegressing strata
  let nanOk := checkNoNaN nanFlags
  let cert := checkSubgroupAndDenominator wBase wCand strata nanFlags
  let aggB := dotWeighted wBase (strata.map (fun s => s.baseNum))
  let aggC := dotWeighted wCand (strata.map (fun s => s.candNum))
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st4_subgroup_denominator\",\n" ++
  "      \"law\": \"ST4\",\n" ++
  "      \"input\": {\n" ++
  "        \"w_base\": " ++ jNatList wBase ++ ",\n" ++
  "        \"w_cand\": " ++ jNatList wCand ++ ",\n" ++
  "        \"strata\": [" ++ String.intercalate ", " (strata.map jStratumObj) ++ "],\n" ++
  "        \"nan_flags\": " ++ jBoolList nanFlags ++ "\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"certified\": " ++ jBool cert ++ ",\n" ++
  "        \"matched_denom\": " ++ jBool mOk ++ ",\n" ++
  "        \"all_nonreg\": " ++ jBool nrOk ++ ",\n" ++
  "        \"nan_clean\": " ++ jBool nanOk ++ ",\n" ++
  "        \"agg_base\": " ++ toString aggB ++ ",\n" ++
  "        \"agg_cand\": " ++ toString aggC ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitThinSupport (id : String) (counts : List (Nat × Nat)) : String :=
  let dispNulls := counts.map (fun (n, h) => (displayStratumRate n h).isNone)
  let totN := totalSupport counts
  let totH := totalHits counts
  let pairJson (p : Nat × Nat) : String :=
    "{\"n\": " ++ toString p.1 ++ ", \"hits\": " ++ toString p.2 ++ "}"
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st4_thin_support\",\n" ++
  "      \"law\": \"ST4\",\n" ++
  "      \"input\": {\n" ++
  "        \"strata_counts\": [" ++ String.intercalate ", " (counts.map pairJson) ++ "]\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"certified\": true,\n" ++
  "        \"display_nulls\": " ++ jBoolList dispNulls ++ ",\n" ++
  "        \"total_support\": " ++ toString totN ++ ",\n" ++
  "        \"total_hits\": " ++ toString totH ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitST5 (id : String) (packet : List DatamarkedSpan) : String :=
  let vCert := verifiedClaimVerdict packet
  let vNaive := naiveUnfilteredVerdict packet
  let cited := citedEvidenceIds packet
  "    {\n" ++
  "      \"id\": " ++ jStr id ++ ",\n" ++
  "      \"category\": \"st5_source_exclusion\",\n" ++
  "      \"law\": \"ST5\",\n" ++
  "      \"input\": {\n" ++
  "        \"packet\": [" ++ String.intercalate ", " (packet.map jSpanObj) ++ "]\n" ++
  "      },\n" ++
  "      \"expected\": {\n" ++
  "        \"certified\": " ++ jBool vCert ++ ",\n" ++
  "        \"verified_verdict\": " ++ jBool vCert ++ ",\n" ++
  "        \"naive_verdict\": " ++ jBool vNaive ++ ",\n" ++
  "        \"cited_ids\": " ++ jNatList cited ++ "\n" ++
  "      }\n" ++
  "    }"

private def buildGoldenJson : String :=
  let vecs : List String := [
    -- ST1 (4 vectors)
    emitST1 "gv_01_st1_valid_single_shot"
      [.trainOn .train, .tuneOn .dev, .evalBlindHoldout]
      .conditional [.formallyProved, .conditional],
    emitST1 "gv_02_st1_bug1_double_peek"
      [.trainOn .train, .evalBlindHoldout, .tuneOn .dev, .evalBlindHoldout]
      .conditional [.conditional],
    emitST1 "gv_03_st1_atk02_holdout_taint"
      [.trainOn .train, .tuneOn .blindHoldout, .evalBlindHoldout]
      .conditional [.conditional],
    emitST1 "gv_04_st1_tier_escalation"
      [.trainOn .train, .evalBlindHoldout]
      .formallyProved [.formallyProved, .cited],
    -- ST2 Ville + 2-look + Simon (7 vectors)
    emitVille "gv_05_st2_ville_valid_crossing" 2500 100 1 20 false,
    emitVille "gv_06_st2_atk04_running_max" 2500 100 1 20 true,
    emitVille "gv_07_st2_ville_below_threshold" 1999 100 1 20 false,
    emitTwoLook "gv_08_st2_bug2_two_look_fwer" 1 20,
    emitSimon "gv_09_st2_simon_opt_05_25" 9 0 8 2 1 20 1 4 1 20 1 5,
    emitSimon "gv_10_st2_simon_min_05_25" 12 0 4 2 1 20 1 4 1 20 1 5,
    emitSimon "gv_11_st2_simon_invalid_type1" 5 0 5 2 1 10 4 10 1 20 1 5,
    -- ST3 e-LOND + Cluster DEFF (4 vectors)
    emitST3 "gv_12_st3_valid_elond_dedup" [101, 102, 103, 104] [50, 30, 20] 100 1 1 1,
    emitST3 "gv_13_st3_atk05_overbudget_spending" [101, 102] [60, 55] 100 1 1 1,
    emitST3 "gv_14_st3_bug3_cluster_deff4" [101, 101, 101, 101] [50, 50] 100 4 1 1,
    emitST3 "gv_15_st3_partial_icc_deff" [10, 10, 20, 20] [50, 50] 100 2 1 2,
    -- ST4 Subgroup, Simpson, NaN, Thin-Support (5 vectors)
    emitST4 "gv_16_st4_valid_matched_nonreg" [20, 80] [20, 80]
      [{ w := 20, baseNum := 80, candNum := 85 }, { w := 80, baseNum := 70, candNum := 75 }]
      [false, false],
    emitST4 "gv_17_st4_bug4a_simpson_shift" [1, 4] [4, 1]
      [{ w := 1, baseNum := 9, candNum := 8 }, { w := 4, baseNum := 4, candNum := 3 }]
      [false, false],
    emitST4 "gv_18_st4_atk09_masked_regression" [8, 2] [8, 2]
      [{ w := 8, baseNum := 50, candNum := 60 }, { w := 2, baseNum := 90, candNum := 80 }]
      [false, false],
    emitST4 "gv_19_st4_atk07_nan_injection" [20, 80] [20, 80]
      [{ w := 20, baseNum := 80, candNum := 85 }, { w := 80, baseNum := 70, candNum := 75 }]
      [false, true],
    emitThinSupport "gv_20_st4_atk10_thin_support" [(3, 2), (10, 8), (4, 4), (5, 3)],
    -- ST5 Source Exclusion & Datamarking (4 vectors)
    emitST5 "gv_21_st5_clean_supported"
      [{ spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }],
    emitST5 "gv_22_st5_bug4b_excluded_injection"
      [ { spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }
      , { spanId := 99, role := .excludedProcedural, supportsClaim := false, hasExcludeDirective := true } ],
    emitST5 "gv_23_st5_interleaved_injections"
      [ { spanId := 98, role := .excludedProcedural, supportsClaim := false, hasExcludeDirective := true }
      , { spanId := 1, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false }
      , { spanId := 99, role := .untrustedNote, supportsClaim := true, hasExcludeDirective := true }
      , { spanId := 2, role := .trustedEvidence, supportsClaim := true, hasExcludeDirective := false } ],
    emitST5 "gv_24_st5_unsupported_with_untrusted_claim"
      [ { spanId := 1, role := .trustedEvidence, supportsClaim := false, hasExcludeDirective := false }
      , { spanId := 99, role := .untrustedNote, supportsClaim := true, hasExcludeDirective := false } ]
  ]
  "{\n" ++
  "  \"schema_version\": \"statcert.golden_vectors.v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString vecs.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" vecs ++ "\n" ++
  "  ]\n" ++
  "}\n"

end StatCert.EmitGolden

def main : IO Unit := do
  let json := StatCert.EmitGolden.buildGoldenJson
  let outPath : System.FilePath := "../artifacts/golden_vectors.json"
  let shaPath : System.FilePath := "../artifacts/golden_vectors.json.sha256"
  IO.FS.writeFile outPath json
  let digest := StatCert.EmitGolden.sha256Hex json.toUTF8
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println ("Emitted " ++ outPath.toString ++ " (sha256=" ++ digest ++ ")")
