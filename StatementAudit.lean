/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623

#check @Erdos623.Erdos623Statement
#check @Erdos623.ExistsMeasurableCardinal
#check @Erdos623.erdos623_iff_FS1
#check @Erdos623.FS1_iff_FSOmega
#check @Erdos623.FS_iff_Fr
#check @Erdos623.erdos623_iff_FrOmega
#check @Erdos623.kuratowski_counterexample
#check @Erdos623.not_FS1_aleph_nat
#check @Erdos623.starProperty_implies_erdos623

#check @Erdos623.L_ZFC.ZFC
#check @Erdos623.L_ZFC.MC_sentence
#check @Erdos623.L_ZFC.E623_sentence
#check @Erdos623.L_ZFC.ZFC_consistent
#check @Erdos623.L_ZFC.exists_countable_model_of_consistent
#check @Erdos623.L_ZFC.exists_countable_ZFC_model
#check @Erdos623.L_ZFC.erdos623_sentence_faithful
#check @Erdos623.L_ZFC.MC_sentence_faithful

#check @Erdos623.Model.transfinite_rec
#check @Erdos623.Model.omega_rec
#check @Erdos623.Model.hartogs_exists
#check @Erdos623.Model.well_order_exists
#check @Erdos623.Model.models_MC_iff
#check @Erdos623.Model.mostowski_collapse
#check @Erdos623.Model.hessenberg_mul
#check @Erdos623.Model.cardLeM_sUnion
#check @Erdos623.Model.cofinal_succCardM_cardEq
#check @Erdos623.Model.cardLeM_finSubM
#check @Erdos623.Model.hullM_finite_support
#check @Erdos623.Model.cardLeM_hullM
#check @Erdos623.Model.models_E623_iff
#check @Erdos623.Model.E623M_iff_FS1M
#check @Erdos623.Model.FS1M_iff_FSOmegaM
#check @Erdos623.Model.FSOmegaM_iff_FrOmegaM
#check @Erdos623.Model.E623M_iff_FrOmegaM
#check @Erdos623.Model.koepke_lemma_1_1
#check @Erdos623.Model.starPropertyM_implies_E623M

#check @Erdos623.Forcing.exists_generic_filter
#check @Erdos623.Forcing.definable_forces
#check @Erdos623.Forcing.truth_lemma
#check @Erdos623.Forcing.memG_iff
#check @Erdos623.Forcing.embedG_inj_and_mem
#check @Erdos623.Forcing.forcingExt_models_ZFC
#check @Erdos623.Forcing.succCardM_isRegular
#check @Erdos623.Forcing.kappaCC_func_covering
#check @Erdos623.Forcing.kappaCC_preserves_regular
#check @Erdos623.Forcing.kappaCC_preserves_cardinals_ge
#check @Erdos623.Forcing.kappaClosed_no_new_seq
#check @Erdos623.Forcing.kappaClosed_no_new_bounded_subset
#check @Erdos623.Forcing.kappaClosed_preserves_cardinals_le
#check @Erdos623.Forcing.ForcingPosetIso.forcingExtEquiv
#check @Erdos623.Forcing.ForcingPosetIso.cardinal_iff_of_posetIso
#check @Erdos623.Forcing.isGenericFilter_projLeftG
#check @Erdos623.Forcing.isGenericFilter_projRightG
#check @Erdos623.Forcing.isGenericFilter_prod_right_in_ext
#check @Erdos623.Forcing.prod_cc_closed_func_covering
#check @Erdos623.Forcing.prod_cc_closed_preserves_regular

#print axioms Erdos623.erdos623_iff_FS1
#print axioms Erdos623.FS1_iff_FSOmega
#print axioms Erdos623.FS_iff_Fr
#print axioms Erdos623.erdos623_iff_FrOmega
#print axioms Erdos623.kuratowski_counterexample
#print axioms Erdos623.not_FS1_aleph_nat
#print axioms Erdos623.starProperty_implies_erdos623
#print axioms Erdos623.L_ZFC.ZFC_consistent
#print axioms Erdos623.L_ZFC.exists_countable_model_of_consistent
#print axioms Erdos623.L_ZFC.exists_countable_ZFC_model
#print axioms Erdos623.L_ZFC.erdos623_sentence_faithful
#print axioms Erdos623.L_ZFC.MC_sentence_faithful
#print axioms Erdos623.Model.transfinite_rec
#print axioms Erdos623.Model.omega_rec
#print axioms Erdos623.Model.hartogs_exists
#print axioms Erdos623.Model.well_order_exists
#print axioms Erdos623.Model.models_MC_iff
#print axioms Erdos623.Model.mostowski_collapse
#print axioms Erdos623.Model.hessenberg_mul
#print axioms Erdos623.Model.cardLeM_sUnion
#print axioms Erdos623.Model.cofinal_succCardM_cardEq
#print axioms Erdos623.Model.cardLeM_finSubM
#print axioms Erdos623.Model.hullM_finite_support
#print axioms Erdos623.Model.cardLeM_hullM
#print axioms Erdos623.Model.models_E623_iff
#print axioms Erdos623.Model.E623M_iff_FS1M
#print axioms Erdos623.Model.FS1M_iff_FSOmegaM
#print axioms Erdos623.Model.FSOmegaM_iff_FrOmegaM
#print axioms Erdos623.Model.E623M_iff_FrOmegaM
#print axioms Erdos623.Model.koepke_lemma_1_1
#print axioms Erdos623.Model.starPropertyM_implies_E623M
#print axioms Erdos623.Forcing.exists_generic_filter
#print axioms Erdos623.Forcing.definable_forces
#print axioms Erdos623.Forcing.truth_lemma
#print axioms Erdos623.Forcing.memG_iff
#print axioms Erdos623.Forcing.embedG_inj_and_mem
#print axioms Erdos623.Forcing.forcingExt_models_ZFC
#print axioms Erdos623.Forcing.succCardM_isRegular
#print axioms Erdos623.Forcing.kappaCC_func_covering
#print axioms Erdos623.Forcing.kappaCC_preserves_regular
#print axioms Erdos623.Forcing.kappaCC_preserves_cardinals_ge
#print axioms Erdos623.Forcing.kappaClosed_no_new_seq
#print axioms Erdos623.Forcing.kappaClosed_no_new_bounded_subset
#print axioms Erdos623.Forcing.kappaClosed_preserves_cardinals_le
#print axioms Erdos623.Forcing.ForcingPosetIso.forcingExtEquiv
#print axioms Erdos623.Forcing.ForcingPosetIso.cardinal_iff_of_posetIso
#print axioms Erdos623.Forcing.isGenericFilter_projLeftG
#print axioms Erdos623.Forcing.isGenericFilter_projRightG
#print axioms Erdos623.Forcing.isGenericFilter_prod_right_in_ext
#print axioms Erdos623.Forcing.prod_cc_closed_func_covering
#print axioms Erdos623.Forcing.prod_cc_closed_preserves_regular
