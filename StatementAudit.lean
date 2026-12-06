/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474

/-!
# Statement & Axiom Audit for Erdős Problem #474 (`JSP-000386`)

Verifies the exact theorem types (guarding against definitional drift or vacuity) and prints
all axioms depended upon by every flagship theorem. Every theorem must depend solely on Lean's
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language
open scoped Cardinal FirstOrder

namespace Erdos474Audit

open Erdos474 Erdos474.L_ZFC

example : Erdos474Statement =
    (∃ c : Sym2 ℝ → Fin 3, ∀ A : Set ℝ, ¬ A.Countable →
      ∀ k : Fin 3, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c s(x, y) = k) := rfl

example : Erdos474Statement ↔ ¬ SquareBracket.{0} (2 ^ ℵ₀) (aleph 1) 3 2 :=
  erdos474_iff_not_squareBracket

example : ((2 ^ ℵ₀ : Cardinal.{0}) = aleph 1) → Erdos474Statement :=
  ch_implies_erdos474

example : Consistent ZFC :=
  ZFC_consistent

example : (ZFSet.{0} ⊨ E474_sentence) ↔ Erdos474Statement :=
  erdos474_sentence_faithful

example : (ZFSet.{0} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{0} :=
  MC_sentence_faithful

example : Consistent ZFC → Consistent (insert E474_sentence ZFC) :=
  erdos474_consistent_pos

example : ¬ (ZFC ⊨ᵇ ∼ E474_sentence) :=
  erdos474_not_refutable

example : Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC) :=
  erdos474_consistent_neg

example : Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence) :=
  erdos474_not_provable

example : Consistent (insert MC_sentence ZFC) →
    ¬ (ZFC ⊨ᵇ E474_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E474_sentence) :=
  erdos474_independent

#print axioms Erdos474.erdos474_iff_not_squareBracket
#print axioms Erdos474.ch_implies_erdos474
#print axioms Erdos474.L_ZFC.ZFC_consistent
#print axioms Erdos474.L_ZFC.erdos474_sentence_faithful
#print axioms Erdos474.L_ZFC.MC_sentence_faithful
#print axioms Erdos474.erdos474_consistent_pos
#print axioms Erdos474.erdos474_not_refutable
#print axioms Erdos474.erdos474_consistent_neg
#print axioms Erdos474.erdos474_not_provable
#print axioms Erdos474.erdos474_independent

end Erdos474Audit
