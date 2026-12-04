/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Author: Chucheng Xiang (@xccElephant)

Independent first-principles statement and trust-base audit for JSP-000358
(Erdős Problem #439 / Full Khalfalah–Szemerédi Theorem).
-/

import Erdos439
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.Card

/-!
# Independent First-Principles Statement & Trust-Base Audit (`JSP-000358` / Erdős #439)

This file verifies the exact public theorem signatures using only core Lean and
Mathlib primitives (no custom wrapper predicates) and prints the transitive kernel
trust-base footprint of every main theorem.
-/

namespace Erdos439Audit

/-- Catalog literal statement (`JSP-000358`): for every `k ≥ 2` and every finite coloring
of the positive integers `ℕ+ → Fin r`, there exist distinct positive integers `x ≠ y`
of the same color whose sum is a positive `k`-th power `z ^ k` (`0 < z`). -/
theorem audit_erdos_439_pnat (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (c : ℕ+ → Fin r) :
    ∃ x y : ℕ+, ∃ z : ℕ, 0 < z ∧ x ≠ y ∧ c x = c y ∧ (x : ℕ) + (y : ℕ) = z ^ k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 (c 1)
  let cNat : ℕ → Fin r := fun n => if h : 0 < n then c ⟨n, h⟩ else ⟨0, hr⟩
  obtain ⟨x, y, z, hx, hy, hxy, hc, heq⟩ := Erdos439.erdos_439_pos k hk r cNat
  have hz : 0 < z := by
    by_contra hz0
    have hz_eq : z = 0 := by omega
    rw [hz_eq, zero_pow (by omega : k ≠ 0)] at heq
    omega
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, z, hz, ?_, ?_, heq⟩
  · intro h
    exact hxy (congrArg Subtype.val h)
  · simpa [cNat, hx, hy] using hc

/-- Explicit positive-base (`0 < z`) `k`-th power form on `ℕ`. -/
theorem audit_erdos_439_pos_z_pos (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ k := by
  obtain ⟨x, y, z, hx, hy, hxy, hc, heq⟩ := Erdos439.erdos_439_pos k hk r c
  have hz : 0 < z := by
    by_contra hz0
    have hz_eq : z = 0 := by omega
    rw [hz_eq, zero_pow (by omega : k ≠ 0)] at heq
    omega
  exact ⟨x, y, z, hx, hy, hz, hxy, hc, heq⟩

/-- Explicit positive-base (`0 < z`) square specialization (`k = 2`). -/
theorem audit_erdos_439_squares_z_pos (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ 2 :=
  audit_erdos_439_pos_z_pos 2 le_rfl r c

/-- Arbitrary finite color palette (`Fintype α`) form of the full Khalfalah–Szemerédi
polynomial theorem. -/
theorem audit_khalfalah_szemeredi_fintype {α : Type*} [Fintype α]
    (f : Polynomial ℤ) (hf : 1 ≤ f.natDegree) (heven : ∃ z₀ : ℤ, 2 ∣ f.eval z₀)
    (c : ℤ → α) :
    ∃ x y z : ℤ, x ≠ y ∧ c x = c y ∧ x + y = f.eval z := by
  let e := Fintype.equivFin α
  obtain ⟨x, y, z, hxy, hc, heq⟩ := Erdos439.khalfalah_szemeredi_poly f hf heven (Fintype.card α) (e ∘ c)
  exact ⟨x, y, z, hxy, e.injective hc, heq⟩

/-- Arbitrary finite color palette (`Fintype α`) positive-integer `k`-th power form. -/
theorem audit_erdos_439_fintype_pos {α : Type*} [Fintype α]
    (k : ℕ) (hk : 2 ≤ k) (c : ℕ → α) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ k := by
  let e := Fintype.equivFin α
  obtain ⟨x, y, z, hx, hy, hz, hxy, hc, heq⟩ :=
    audit_erdos_439_pos_z_pos k hk (Fintype.card α) (e ∘ c)
  exact ⟨x, y, z, hx, hy, hz, hxy, e.injective hc, heq⟩

end Erdos439Audit

/-! ## Transitive Signature & Kernel Footprint Audit -/

#check @Erdos439.erdos_439_pos
#check @Erdos439.erdos_439_squares
#check @Erdos439.erdos_439_int
#check @Erdos439.khalfalah_szemeredi_poly_pos
#check @Erdos439.khalfalah_szemeredi_poly
#check @JSP000358.erdos_439_pos
#check @JSP000358.erdos_439_squares
#check @JSP000358.erdos_439_int
#check @JSP000358.khalfalah_szemeredi_poly
#check @JSP000358.khalfalah_szemeredi_poly_pos
#check @Erdos439Audit.audit_erdos_439_pnat
#check @Erdos439Audit.audit_erdos_439_pos_z_pos
#check @Erdos439Audit.audit_erdos_439_squares_z_pos
#check @Erdos439Audit.audit_khalfalah_szemeredi_fintype
#check @Erdos439Audit.audit_erdos_439_fintype_pos

#print axioms Erdos439.erdos_439_pos
#print axioms Erdos439.erdos_439_squares
#print axioms Erdos439.erdos_439_int
#print axioms Erdos439.khalfalah_szemeredi_poly_pos
#print axioms Erdos439.khalfalah_szemeredi_poly
#print axioms JSP000358.erdos_439_pos
#print axioms JSP000358.erdos_439_squares
#print axioms JSP000358.erdos_439_int
#print axioms JSP000358.khalfalah_szemeredi_poly
#print axioms JSP000358.khalfalah_szemeredi_poly_pos
#print axioms Erdos439Audit.audit_erdos_439_pnat
#print axioms Erdos439Audit.audit_erdos_439_pos_z_pos
#print axioms Erdos439Audit.audit_erdos_439_squares_z_pos
#print axioms Erdos439Audit.audit_khalfalah_szemeredi_fintype
#print axioms Erdos439Audit.audit_erdos_439_fintype_pos
