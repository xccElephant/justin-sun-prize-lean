/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623

/-!
# Independent Statement Audit for `JSP-000504` (`Erdős #623`)

Verifies exact types (zero wrapper indirection) and exact standard Lean kernel dependencies
(`[propext, Classical.choice, Quot.sound]`) for every public theorem in the Erdős #623
ZFC independence suite.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace StatementAudit

/-! ### 1. Exact Type Checks (Zero-Wrapper Statement Verification) -/

theorem audit_erdos623_statement_def :
    (∀ (X : Type 0), Cardinal.mk X = Cardinal.aleph Ordinal.omega0 →
      ∀ (f : Finset X → X), (∀ A : Finset X, f A ∉ A) →
        ∃ Y : Set X, Set.Infinite Y ∧ ∀ (B : Finset X), (↑B : Set X) ⊆ Y → f B ∉ Y) ↔
    Erdos623.Erdos623Statement.{0} := Iff.rfl

theorem audit_sentence_faithful :
    (ZFSet.{0} ⊨ Erdos623.L_ZFC.E623_sentence) ↔ Erdos623.Erdos623Statement.{0} :=
  Erdos623.erdos623_sentence_faithful

theorem audit_MC_faithful :
    (ZFSet.{0} ⊨ Erdos623.L_ZFC.MC_sentence) ↔ Erdos623.ExistsMeasurableCardinal.{0} :=
  Erdos623.MC_sentence_faithful

theorem audit_erdos623_iff_FS1 :
    Erdos623.Erdos623Statement.{0} ↔
      Erdos623.FS.{0} (Cardinal.aleph Ordinal.omega0) 1 Cardinal.aleph0 :=
  Erdos623.erdos623_iff_FS1

theorem audit_erdos623_iff_FrOmega :
    Erdos623.Erdos623Statement.{0} ↔
      Erdos623.Fr.{0} (Cardinal.aleph Ordinal.omega0) Cardinal.aleph0 Cardinal.aleph0 :=
  Erdos623.erdos623_iff_FrOmega

theorem audit_consistent_neg :
    Erdos623.L_ZFC.Consistent Erdos623.L_ZFC.ZFC →
      Erdos623.L_ZFC.Consistent (insert (∼ Erdos623.L_ZFC.E623_sentence) Erdos623.L_ZFC.ZFC) :=
  Erdos623.erdos623_consistent_neg

theorem audit_not_provable :
    ¬ (Erdos623.L_ZFC.ZFC ⊨ᵇ Erdos623.L_ZFC.E623_sentence) :=
  Erdos623.erdos623_not_provable

theorem audit_consistent_pos :
    Erdos623.L_ZFC.Consistent (insert Erdos623.L_ZFC.MC_sentence Erdos623.L_ZFC.ZFC) →
      Erdos623.L_ZFC.Consistent (insert Erdos623.L_ZFC.E623_sentence Erdos623.L_ZFC.ZFC) :=
  Erdos623.erdos623_consistent_pos

theorem audit_not_refutable :
    Erdos623.L_ZFC.Consistent (insert Erdos623.L_ZFC.MC_sentence Erdos623.L_ZFC.ZFC) →
      ¬ (Erdos623.L_ZFC.ZFC ⊨ᵇ ∼ Erdos623.L_ZFC.E623_sentence) :=
  Erdos623.erdos623_not_refutable

theorem audit_independent :
    Erdos623.L_ZFC.Consistent (insert Erdos623.L_ZFC.MC_sentence Erdos623.L_ZFC.ZFC) →
      ¬ (Erdos623.L_ZFC.ZFC ⊨ᵇ Erdos623.L_ZFC.E623_sentence) ∧
      ¬ (Erdos623.L_ZFC.ZFC ⊨ᵇ ∼ Erdos623.L_ZFC.E623_sentence) :=
  Erdos623.erdos623_independent

theorem audit_jsp000504_independent :
    Erdos623.L_ZFC.Consistent (insert JSP000504.MC_sentence JSP000504.ZFC) →
      ¬ (JSP000504.ZFC ⊨ᵇ JSP000504.E623_sentence) ∧
      ¬ (JSP000504.ZFC ⊨ᵇ ∼ JSP000504.E623_sentence) :=
  JSP000504.erdos623_independent

end StatementAudit

/-! ### 2. Kernel Dependency Audit (`#print axioms`) -/

#print axioms Erdos623.erdos623_iff_FS1
#print axioms Erdos623.FS1_iff_FSOmega
#print axioms Erdos623.FS_iff_Fr
#print axioms Erdos623.erdos623_iff_FrOmega
#print axioms Erdos623.kuratowski_counterexample
#print axioms Erdos623.not_FS1_aleph_nat
#print axioms Erdos623.starProperty_implies_erdos623
#print axioms Erdos623.L_ZFC.ZFC_consistent
#print axioms Erdos623.erdos623_sentence_faithful
#print axioms Erdos623.MC_sentence_faithful
#print axioms Erdos623.Constructible.LModel_models_ZFC
#print axioms Erdos623.Constructible.condensation_L
#print axioms Erdos623.Constructible.LModel_not_models_E623
#print axioms Erdos623.erdos623_consistent_neg
#print axioms Erdos623.erdos623_not_provable
#print axioms Erdos623.Forcing.forcingExt_models_ZFC
#print axioms Erdos623.Prikry.prikry_preserves_cardinals
#print axioms Erdos623.Prikry.prikrySeqM_inacc
#print axioms Erdos623.Prikry.prikry_pure_ext_decide_all_stems
#print axioms Erdos623.Collapse.levyProd_aleph_values
#print axioms Erdos623.Collapse.shiftedStarPropertyM_implies_E623M
#print axioms Erdos623.Collapse.koepke_ground_recursion
#print axioms Erdos623.Collapse.prikry_levy_shiftedStarPropertyM
#print axioms Erdos623.Collapse.prikry_levy_models_E623
#print axioms Erdos623.erdos623_consistent_pos
#print axioms Erdos623.erdos623_not_refutable
#print axioms Erdos623.erdos623_independent
#print axioms JSP000504.erdos623_independent
#print axioms StatementAudit.audit_erdos623_statement_def
#print axioms StatementAudit.audit_independent
#print axioms StatementAudit.audit_jsp000504_independent
