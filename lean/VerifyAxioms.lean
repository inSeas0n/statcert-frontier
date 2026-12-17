import StatCert

/-!
# StatCert Axiom Audit (`VerifyAxioms.lean`)

Prints the exact kernel axiom dependencies for all 60 public theorems across the
6-module Pure-`Init` Lean 4.37.0 proof tower (`StatCert.*`).
Every theorem must depend strictly on a subset of `{propext, Quot.sound}`
(`0 Classical.choice`, `0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`,
`0 Lean.trustCompiler`, `0 bv_decide`, `0 grind`).
-/

-- Module 1: StatCert.StudyDesignIR (15 theorems)
#print axioms StatCert.StudyDesignIR.epistemicTier_le_refl
#print axioms StatCert.StudyDesignIR.epistemicTier_le_trans
#print axioms StatCert.StudyDesignIR.epistemicTier_le_antisymm
#print axioms StatCert.StudyDesignIR.minTier_rank_le_left
#print axioms StatCert.StudyDesignIR.minTier_rank_le_right
#print axioms StatCert.StudyDesignIR.premisesTier_le_mem
#print axioms StatCert.StudyDesignIR.st1_epistemic_tier_monotonicity
#print axioms StatCert.StudyDesignIR.tier_escalation_cited_to_proved_impossible
#print axioms StatCert.StudyDesignIR.holdout_eval_count_eq_uses
#print axioms StatCert.StudyDesignIR.holdout_taint_eq_hasHoldoutTaint
#print axioms StatCert.StudyDesignIR.st1_linear_holdout_soundness
#print axioms StatCert.StudyDesignIR.single_eval_consumes_budget
#print axioms StatCert.StudyDesignIR.bug1_double_peek_refuted
#print axioms StatCert.StudyDesignIR.atk02_holdout_taint_refuted
#print axioms StatCert.StudyDesignIR.st1_constructive_inhabitation

-- Module 2: StatCert.VilleAndSimon (10 theorems)
#print axioms StatCert.VilleAndSimon.ville_markov_core
#print axioms StatCert.VilleAndSimon.st2_ville_anytime_valid_soundness
#print axioms StatCert.VilleAndSimon.martingale_product_closure
#print axioms StatCert.VilleAndSimon.optional_stopping_closure
#print axioms StatCert.VilleAndSimon.st2_simon_typeI_sound
#print axioms StatCert.VilleAndSimon.st2_simon_power_sound
#print axioms StatCert.VilleAndSimon.simon1989_optimal_p05_p25_certified
#print axioms StatCert.VilleAndSimon.simon1989_minimax_p05_p25_certified
#print axioms StatCert.VilleAndSimon.bug2_two_look_optional_stopping_fwer
#print axioms StatCert.VilleAndSimon.bug2_running_max_breaks_evalue

-- Module 3: StatCert.MultipleTestingAndCluster (11 theorems)
#print axioms StatCert.MultipleTestingAndCluster.weighted_ebonferroni_sum_bound
#print axioms StatCert.MultipleTestingAndCluster.st3_elond_fwer_soundness
#print axioms StatCert.MultipleTestingAndCluster.checkAlphaSpending_sound
#print axioms StatCert.MultipleTestingAndCluster.atk05_overbudget_alpha_spending_refuted
#print axioms StatCert.MultipleTestingAndCluster.st3_deff_deduplicated_eq_one
#print axioms StatCert.MultipleTestingAndCluster.deff_ge_one
#print axioms StatCert.MultipleTestingAndCluster.deff_monotone_in_m
#print axioms StatCert.MultipleTestingAndCluster.st3_deff_strictly_gt_one_when_duplicated
#print axioms StatCert.MultipleTestingAndCluster.bug3_cluster_pseudoreplication_refuted
#print axioms StatCert.MultipleTestingAndCluster.hasDuplicateClusterIds_false_iff_nodup
#print axioms StatCert.MultipleTestingAndCluster.dedupClusterIds_nodup

-- Module 4: StatCert.SubgroupAndDenominator (8 theorems)
#print axioms StatCert.SubgroupAndDenominator.st4_matched_denominator_nonregression
#print axioms StatCert.SubgroupAndDenominator.st4_strict_improvement_preserved
#print axioms StatCert.SubgroupAndDenominator.atk09_masked_subgroup_regression_caught
#print axioms StatCert.SubgroupAndDenominator.bug4a_simpson_denominator_shift_refuted
#print axioms StatCert.SubgroupAndDenominator.st4_thin_support_displays_none
#print axioms StatCert.SubgroupAndDenominator.adequate_support_displays_some
#print axioms StatCert.SubgroupAndDenominator.st4_thin_support_kept_in_total_denominator
#print axioms StatCert.SubgroupAndDenominator.st4_nan_isolation_sound

-- Module 5: StatCert.SourceExclusionDatamarking (8 theorems)
#print axioms StatCert.SourceExclusionDatamarking.filterTrustedSpans_append
#print axioms StatCert.SourceExclusionDatamarking.filterTrustedSpans_nonTrusted_nil
#print axioms StatCert.SourceExclusionDatamarking.st5_datamarking_noninterference_append
#print axioms StatCert.SourceExclusionDatamarking.st5_datamarking_noninterference_interleave
#print axioms StatCert.SourceExclusionDatamarking.st5_exclude_directive_cannot_suppress_trusted
#print axioms StatCert.SourceExclusionDatamarking.st5_verdict_grounded_in_trusted
#print axioms StatCert.SourceExclusionDatamarking.bug4b_unfiltered_injection_flip_refuted
#print axioms StatCert.SourceExclusionDatamarking.missing_datamark_boundary_flips_verdict

-- Module 6: StatCert.GoldenAndChallenge (8 theorems)
#print axioms StatCert.GoldenAndChallenge.all_five_laws_jointly_inhabited
#print axioms StatCert.GoldenAndChallenge.unified_certifier_sound
#print axioms StatCert.GoldenAndChallenge.golden_bug1_rejected
#print axioms StatCert.GoldenAndChallenge.golden_atk04_running_max_rejected
#print axioms StatCert.GoldenAndChallenge.golden_bug3_duplicate_clusters_rejected
#print axioms StatCert.GoldenAndChallenge.golden_bug4a_simpson_shift_rejected
#print axioms StatCert.GoldenAndChallenge.golden_atk07_nan_rejected
#print axioms StatCert.GoldenAndChallenge.golden_st5_injection_invariant
