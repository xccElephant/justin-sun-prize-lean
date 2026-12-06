/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Erdos1127

/-!
# Independent Statement Audit for `JSP-000935` (`Erdős #1127`)

Verifies exact types (zero wrapper indirection) and exact standard Lean kernel dependencies
(`[propext, Classical.choice, Quot.sound]`) for every public theorem in the Erdős #1127
ZFC independence suite.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace StatementAudit

/-! ### 1. Exact Type Checks (Zero-Wrapper Statement Verification) -/

theorem audit_erdos1127_statement_def :
    (∀ n : ℕ, 1 ≤ n →
      ∃ c : EuclideanSpace ℝ (Fin n) → ℕ,
        ∀ k : ℕ, ∀ x ∈ {p | c p = k}, ∀ y ∈ {p | c p = k},
          ∀ u ∈ {p | c p = k}, ∀ v ∈ {p | c p = k},
          x ≠ y → u ≠ v → dist x y = dist u v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↔
    Erdos1127.Erdos1127Statement := Iff.rfl

theorem audit_CH_def :
    (Cardinal.continuum = Cardinal.aleph (1 : Ordinal.{0})) ↔
    Erdos1127.ContinuumHypothesis := Iff.rfl

theorem audit_erdos1127_iff_CH :
    Erdos1127.Erdos1127Statement ↔ Erdos1127.ContinuumHypothesis :=
  Erdos1127.erdos1127_iff_CH

theorem audit_erdos1127_dim1_iff_CH :
    Erdos1127.Erdos1127Dim 1 ↔ Erdos1127.ContinuumHypothesis :=
  Erdos1127.erdos1127_dim1_iff_CH

theorem audit_erdos1127_dim2_iff_CH :
    Erdos1127.Erdos1127Dim 2 ↔ Erdos1127.ContinuumHypothesis :=
  Erdos1127.erdos1127_dim2_iff_CH

theorem audit_erdos1127Dim_iff_CH {n : ℕ} (hn : 1 ≤ n) :
    Erdos1127.Erdos1127Dim n ↔ Erdos1127.ContinuumHypothesis :=
  Erdos1127.erdos1127Dim_iff_CH hn

theorem audit_sentence_faithful :
    (ZFSet.{0} ⊨ Erdos1127.L_ZFC.E1127_sentence) ↔ Erdos1127.Erdos1127Statement :=
  Erdos1127.erdos1127_sentence_faithful

theorem audit_CH_faithful :
    (ZFSet.{0} ⊨ Erdos1127.L_ZFC.CH_sentence) ↔ Erdos1127.ContinuumHypothesis :=
  Erdos1127.CH_sentence_faithful

theorem audit_models_E1127_iff_CH {N : Type*} [Erdos1127.L_ZFC.Structure N] [N ⊨ Erdos1127.L_ZFC.ZFC] :
    (N ⊨ Erdos1127.L_ZFC.E1127_sentence) ↔ (N ⊨ Erdos1127.L_ZFC.CH_sentence) :=
  Erdos1127.models_E1127_iff_CH

theorem audit_consistent_pos :
    Erdos1127.L_ZFC.Consistent Erdos1127.L_ZFC.ZFC →
      Erdos1127.L_ZFC.Consistent (insert Erdos1127.L_ZFC.E1127_sentence Erdos1127.L_ZFC.ZFC) :=
  Erdos1127.erdos1127_consistent_pos

theorem audit_not_refutable :
    ¬ (Erdos1127.L_ZFC.ZFC ⊨ᵇ ∼ Erdos1127.L_ZFC.E1127_sentence) :=
  Erdos1127.erdos1127_not_refutable

theorem audit_consistent_neg :
    Erdos1127.L_ZFC.Consistent Erdos1127.L_ZFC.ZFC →
      Erdos1127.L_ZFC.Consistent (insert (∼ Erdos1127.L_ZFC.E1127_sentence) Erdos1127.L_ZFC.ZFC) :=
  Erdos1127.erdos1127_consistent_neg

theorem audit_not_provable :
    ¬ (Erdos1127.L_ZFC.ZFC ⊨ᵇ Erdos1127.L_ZFC.E1127_sentence) :=
  Erdos1127.erdos1127_not_provable

theorem audit_relative_consistency :
    Erdos1127.L_ZFC.Consistent Erdos1127.L_ZFC.ZFC →
      Erdos1127.L_ZFC.Consistent (insert Erdos1127.L_ZFC.E1127_sentence Erdos1127.L_ZFC.ZFC) ∧
      Erdos1127.L_ZFC.Consistent (insert (∼ Erdos1127.L_ZFC.E1127_sentence) Erdos1127.L_ZFC.ZFC) :=
  Erdos1127.erdos1127_relative_consistency

theorem audit_independent :
    ¬ (Erdos1127.L_ZFC.ZFC ⊨ᵇ Erdos1127.L_ZFC.E1127_sentence) ∧
    ¬ (Erdos1127.L_ZFC.ZFC ⊨ᵇ ∼ Erdos1127.L_ZFC.E1127_sentence) :=
  Erdos1127.erdos1127_independent

theorem audit_jsp000935_erdos1127_iff_CH :
    JSP000935.Erdos1127Statement ↔ JSP000935.ContinuumHypothesis :=
  JSP000935.erdos1127_iff_CH

theorem audit_jsp000935_erdos1127Dim_iff_CH {n : ℕ} (hn : 1 ≤ n) :
    JSP000935.Erdos1127Dim n ↔ JSP000935.ContinuumHypothesis :=
  JSP000935.erdos1127Dim_iff_CH hn

theorem audit_jsp000935_sentence_faithful :
    (ZFSet.{0} ⊨ JSP000935.E1127_sentence) ↔ JSP000935.Erdos1127Statement :=
  JSP000935.erdos1127_sentence_faithful

theorem audit_jsp000935_CH_faithful :
    (ZFSet.{0} ⊨ JSP000935.CH_sentence) ↔ JSP000935.ContinuumHypothesis :=
  JSP000935.CH_sentence_faithful

theorem audit_jsp000935_models_E1127_iff_CH
    {N : Type*} [Erdos1127.L_ZFC.Structure N] [N ⊨ JSP000935.ZFC] :
    (N ⊨ JSP000935.E1127_sentence) ↔ (N ⊨ JSP000935.CH_sentence) :=
  JSP000935.models_E1127_iff_CH

theorem audit_jsp000935_relative_consistency :
    Erdos1127.L_ZFC.Consistent JSP000935.ZFC →
      Erdos1127.L_ZFC.Consistent (insert JSP000935.E1127_sentence JSP000935.ZFC) ∧
      Erdos1127.L_ZFC.Consistent (insert (∼ JSP000935.E1127_sentence) JSP000935.ZFC) :=
  JSP000935.erdos1127_relative_consistency

theorem audit_jsp000935_independent :
    ¬ (JSP000935.ZFC ⊨ᵇ JSP000935.E1127_sentence) ∧
    ¬ (JSP000935.ZFC ⊨ᵇ ∼ JSP000935.E1127_sentence) :=
  JSP000935.erdos1127_independent

end StatementAudit

/-! ### 2. Kernel Dependency Audit (`#print axioms`) -/

#print axioms Erdos1127.erdos1127_iff_CH
#print axioms Erdos1127.erdos1127Dim_iff_CH
#print axioms Erdos1127.erdos1127_dim1_iff_CH
#print axioms Erdos1127.erdos1127_dim2_iff_CH
#print axioms Erdos1127.L_ZFC.ZFC_consistent
#print axioms Erdos1127.erdos1127_sentence_faithful
#print axioms Erdos1127.CH_sentence_faithful
#print axioms Erdos1127.Constructible.LModel_models_ZFC
#print axioms Erdos1127.Constructible.condensation_L
#print axioms Erdos1127.Constructible.LModel_models_CH
#print axioms Erdos1127.Forcing.forcingExt_models_ZFC
#print axioms Erdos1127.Cohen.cohen_models_not_CH
#print axioms Erdos1127.Internal.LModel_models_E1127
#print axioms Erdos1127.Internal.CH_imp_models_E1127
#print axioms Erdos1127.Internal.models_E1127_imp_CH
#print axioms Erdos1127.models_E1127_iff_CH
#print axioms Erdos1127.erdos1127_consistent_pos
#print axioms Erdos1127.erdos1127_not_refutable
#print axioms Erdos1127.erdos1127_consistent_neg
#print axioms Erdos1127.erdos1127_not_provable
#print axioms Erdos1127.erdos1127_relative_consistency
#print axioms Erdos1127.erdos1127_independent
#print axioms JSP000935.erdos1127_independent
#print axioms StatementAudit.audit_erdos1127_statement_def
#print axioms StatementAudit.audit_CH_def
#print axioms StatementAudit.audit_erdos1127_iff_CH
#print axioms StatementAudit.audit_sentence_faithful
#print axioms StatementAudit.audit_relative_consistency
#print axioms StatementAudit.audit_independent
#print axioms StatementAudit.audit_jsp000935_independent
