/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Erdos598

/-!
# Independent Statement Audit for Erdős Problem #598

Verifies exact types (zero wrapper indirection) and standard Lean 4 kernel dependencies
(`[propext, Classical.choice, Quot.sound]`) for every public theorem in the Erdős #598
ZFC independence formalization.
-/

open FirstOrder FirstOrder.Language Cardinal
open scoped FirstOrder Cardinal

namespace StatementAudit

/-! ### 1. Exact Type Checks (Zero-Wrapper Statement Verification) -/

theorem audit_kappa598_def :
    Order.succ ((2 : Cardinal.{0}) ^ ℵ₀) = Erdos598.kappa598.{0} := rfl

theorem audit_erdos598_statement_def :
    (∀ (m : Type 0) [Infinite m],
      ∃ c : { s : Set m // s.Countable } → (Order.succ ((2 : Cardinal.{0}) ^ ℵ₀)).out,
      ∀ X : Set m, #X = Order.succ ((2 : Cardinal.{0}) ^ ℵ₀) →
        c '' { s : { sub : Set m // sub.Countable } | s.1 ⊆ X } = Set.univ) ↔
    Erdos598.Erdos598Statement.{0} := Iff.rfl

theorem audit_erdos598_iff_countablyInfinite :
    Erdos598.Erdos598Statement.{0} ↔ Erdos598.Erdos598CountablyInfinite.{0} :=
  Erdos598.erdos598_iff_countablyInfinite

theorem audit_erdos598_iff_not_squareBracket :
    Erdos598.Erdos598Statement.{0} ↔
      ∀ θ : Cardinal.{0}, ℵ₀ ≤ θ →
        ¬ Erdos598.CountableSquareBracket.{0} θ Erdos598.kappa598.{0} Erdos598.kappa598.{0} :=
  Erdos598.erdos598_iff_not_squareBracket

theorem audit_sentence_faithful :
    (ZFSet.{0} ⊨ Erdos598.L_ZFC.E598_sentence) ↔ Erdos598.Erdos598Statement.{0} :=
  Erdos598.erdos598_sentence_faithful

theorem audit_I1_faithful :
    (ZFSet.{0} ⊨ Erdos598.L_ZFC.I1_sentence) ↔ Erdos598.L_ZFC.ExistsI1.{0} :=
  Erdos598.I1_sentence_faithful

theorem audit_ZFC_consistent :
    Erdos598.L_ZFC.Consistent Erdos598.L_ZFC.ZFC :=
  Erdos598.L_ZFC.ZFC_consistent

theorem audit_consistent_pos :
    Erdos598.L_ZFC.Consistent Erdos598.L_ZFC.ZFC →
      Erdos598.L_ZFC.Consistent (insert Erdos598.L_ZFC.E598_sentence Erdos598.L_ZFC.ZFC) :=
  Erdos598.erdos598_consistent_pos

theorem audit_not_refutable :
    ¬ (Erdos598.L_ZFC.ZFC ⊨ᵇ ∼ Erdos598.L_ZFC.E598_sentence) :=
  Erdos598.erdos598_not_refutable

theorem audit_consistent_neg :
    Erdos598.L_ZFC.Consistent (insert Erdos598.L_ZFC.I1_sentence Erdos598.L_ZFC.ZFC) →
      Erdos598.L_ZFC.Consistent (insert (∼ Erdos598.L_ZFC.E598_sentence) Erdos598.L_ZFC.ZFC) :=
  Erdos598.erdos598_consistent_neg

theorem audit_not_provable :
    Erdos598.L_ZFC.Consistent (insert Erdos598.L_ZFC.I1_sentence Erdos598.L_ZFC.ZFC) →
      ¬ (Erdos598.L_ZFC.ZFC ⊨ᵇ Erdos598.L_ZFC.E598_sentence) :=
  Erdos598.erdos598_not_provable

theorem audit_relative_consistency :
    Erdos598.L_ZFC.Consistent (insert Erdos598.L_ZFC.I1_sentence Erdos598.L_ZFC.ZFC) →
      Erdos598.L_ZFC.Consistent (insert Erdos598.L_ZFC.E598_sentence Erdos598.L_ZFC.ZFC) ∧
      Erdos598.L_ZFC.Consistent (insert (∼ Erdos598.L_ZFC.E598_sentence) Erdos598.L_ZFC.ZFC) :=
  Erdos598.erdos598_relative_consistency

theorem audit_independent :
    Erdos598.L_ZFC.Consistent (insert Erdos598.L_ZFC.I1_sentence Erdos598.L_ZFC.ZFC) →
      ¬ (Erdos598.L_ZFC.ZFC ⊨ᵇ Erdos598.L_ZFC.E598_sentence) ∧
      ¬ (Erdos598.L_ZFC.ZFC ⊨ᵇ ∼ Erdos598.L_ZFC.E598_sentence) :=
  Erdos598.erdos598_independent

end StatementAudit

/-! ### 2. Kernel Dependency Audit (`#print axioms`) -/

#print axioms Erdos598.erdos598_iff_countablyInfinite
#print axioms Erdos598.erdos598_iff_not_squareBracket
#print axioms Erdos598.L_ZFC.ZFC_consistent
#print axioms Erdos598.erdos598_sentence_faithful
#print axioms Erdos598.I1_sentence_faithful
#print axioms Erdos598.Model.models_E598_iff
#print axioms Erdos598.Constructible.LModel_models_ZFC
#print axioms Erdos598.Constructible.condensation_L
#print axioms Erdos598.Constructible.LModel_models_E598
#print axioms Erdos598.Forcing.forcingExt_models_ZFC
#print axioms Erdos598.I1.extract_I1EmbeddingM
#print axioms Erdos598.I1.I1EmbeddingM.crit_strongLimit
#print axioms Erdos598.I1.I1EmbeddingM.crit_isRegularCard
#print axioms Erdos598.I1.I1EmbeddingM.bounded_range_partition
#print axioms Erdos598.Levy.levyCollPoset_isKappaClosed
#print axioms Erdos598.Levy.levyCollPoset_isKappaCC
#print axioms Erdos598.Levy.levyCollPoset_collapses
#print axioms Erdos598.Levy.levyExt_kappa598M_eq
#print axioms Erdos598.Levy.levyExt_models_not_E598
#print axioms Erdos598.erdos598_consistent_pos
#print axioms Erdos598.erdos598_not_refutable
#print axioms Erdos598.erdos598_consistent_neg
#print axioms Erdos598.erdos598_not_provable
#print axioms Erdos598.erdos598_relative_consistency
#print axioms Erdos598.erdos598_independent
#print axioms StatementAudit.audit_erdos598_statement_def
#print axioms StatementAudit.audit_sentence_faithful
#print axioms StatementAudit.audit_I1_faithful
#print axioms StatementAudit.audit_relative_consistency
#print axioms StatementAudit.audit_independent
