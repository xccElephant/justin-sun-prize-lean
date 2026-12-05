/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Combinatorics
public import Erdos623.Syntax
public import Erdos623.Faithfulness
public import Erdos623.Constructible.NegConsistency
public import Erdos623.Collapse.PosConsistency

/-!
# Erdős Problem #623 (`JSP-000504`) — Main Independence Theorem Suite

Top-level entry point assembling the complete ZFC independence of Erdős Problem #623
(the set-mapping / free-subset property on `ℵ_ω`):

- **Faithfulness** (`erdos623_sentence_faithful`, `MC_sentence_faithful`): the first-order
  `L_ZFC` sentences `E623_sentence` and `MC_sentence` match the native Mathlib statements
  `Erdos623Statement` and `ExistsMeasurableCardinal` in the cumulative hierarchy `ZFSet`.
- **Object-level combinatorics** (`erdos623_iff_FS1`, `FS1_iff_FSOmega`, `FS_iff_Fr`,
  `erdos623_iff_FrOmega`, `kuratowski_counterexample`, `not_FS1_aleph_nat`,
  `starProperty_implies_erdos623`): equivalence with the free-subset property `FS(ℵ_ω, 1, ℵ₀)`
  and Jonsson/free-algebra property `Fr(ℵ_ω, ℵ₀, ℵ₀)`, plus Kuratowski's `ℵ_n` counterexample.
- **Direction 1 — Unprovability** (`erdos623_consistent_neg`, `erdos623_not_provable`): via
  Gödel's constructible universe `L^M`, Condensation, and Koepke (1984) Theorem 2.1,
  `ZFC` does not prove `E623_sentence` (and `Con(ZFC) → Con(ZFC + ¬ E623_sentence)`).
- **Direction 2 — Unrefutability** (`erdos623_consistent_pos`, `erdos623_not_refutable`): via
  Prikry forcing at a measurable cardinal followed by an Easton/Levy collapse product and
  Koepke's ground-model homogeneity recursion, `Con(ZFC + MC) → Con(ZFC + E623_sentence)` and
  `Con(ZFC + MC) → ¬ (ZFC ⊨ᵇ ∼ E623_sentence)`.
- **Combined ZFC Independence** (`erdos623_independent`): assuming `ZFC + MC` is consistent,
  `E623_sentence` is independent of `ZFC`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623

open L_ZFC

/-! ### Top-Level Re-Exports in `Erdos623` -/

/-- Faithfulness of `E623_sentence` in the cumulative hierarchy `ZFSet`. -/
theorem erdos623_sentence_faithful :
    (ZFSet.{0} ⊨ E623_sentence) ↔ Erdos623Statement.{0} :=
  L_ZFC.erdos623_sentence_faithful

/-- Faithfulness of `MC_sentence` in the cumulative hierarchy `ZFSet`. -/
theorem MC_sentence_faithful :
    (ZFSet.{0} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{0} :=
  L_ZFC.MC_sentence_faithful

/-- Direction 1 (negative relative consistency): `Con(ZFC) → Con(ZFC + ¬ E623_sentence)`. -/
theorem erdos623_consistent_neg :
    Consistent ZFC → Consistent (insert (∼ E623_sentence) ZFC) :=
  Constructible.erdos623_consistent_neg

/-- Direction 1 (unprovability): `ZFC` does not prove `E623_sentence`. -/
theorem erdos623_not_provable :
    ¬ (ZFC ⊨ᵇ E623_sentence) :=
  Constructible.erdos623_not_provable

/-- Direction 2 (positive relative consistency): `Con(ZFC + MC) → Con(ZFC + E623_sentence)`. -/
theorem erdos623_consistent_pos :
    Consistent (insert MC_sentence ZFC) → Consistent (insert E623_sentence ZFC) :=
  Collapse.erdos623_consistent_pos

/-- Direction 2 (unrefutability): `Con(ZFC + MC) → ¬ (ZFC ⊨ᵇ ∼ E623_sentence)`. -/
theorem erdos623_not_refutable :
    Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ ∼ E623_sentence) :=
  Collapse.erdos623_not_refutable

/-- **Main Theorem (`JSP-000504` / Erdős Problem #623)**:
assuming `ZFC` with a measurable cardinal is consistent, Erdős Problem #623 is independent of `ZFC`. -/
theorem erdos623_independent :
    Consistent (insert MC_sentence ZFC) →
      ¬ (ZFC ⊨ᵇ E623_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E623_sentence) := fun hMC =>
  ⟨erdos623_not_provable, erdos623_not_refutable hMC⟩

end Erdos623

/-! ### `JSP000504` Namespace Aliases -/

namespace JSP000504

universe u

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Erdos623 Erdos623.L_ZFC

abbrev Erdos623Statement : Prop := Erdos623.Erdos623Statement.{u}
abbrev ExistsMeasurableCardinal : Prop := Erdos623.ExistsMeasurableCardinal.{u}
abbrev ZFC := Erdos623.L_ZFC.ZFC
abbrev E623_sentence := Erdos623.L_ZFC.E623_sentence
abbrev MC_sentence := Erdos623.L_ZFC.MC_sentence

theorem erdos623_sentence_faithful :
    (ZFSet.{0} ⊨ E623_sentence) ↔ Erdos623Statement.{0} :=
  Erdos623.erdos623_sentence_faithful

theorem MC_sentence_faithful :
    (ZFSet.{0} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{0} :=
  Erdos623.MC_sentence_faithful

theorem erdos623_iff_FS1 :
    Erdos623Statement.{u} ↔ Erdos623.FS.{u} (Cardinal.aleph Ordinal.omega0) 1 Cardinal.aleph0 :=
  Erdos623.erdos623_iff_FS1

theorem erdos623_iff_FrOmega :
    Erdos623Statement.{u} ↔
      Erdos623.Fr.{u} (Cardinal.aleph Ordinal.omega0) Cardinal.aleph0 Cardinal.aleph0 :=
  Erdos623.erdos623_iff_FrOmega

theorem erdos623_consistent_neg :
    Consistent ZFC → Consistent (insert (∼ E623_sentence) ZFC) :=
  Erdos623.erdos623_consistent_neg

theorem erdos623_not_provable :
    ¬ (ZFC ⊨ᵇ E623_sentence) :=
  Erdos623.erdos623_not_provable

theorem erdos623_consistent_pos :
    Consistent (insert MC_sentence ZFC) → Consistent (insert E623_sentence ZFC) :=
  Erdos623.erdos623_consistent_pos

theorem erdos623_not_refutable :
    Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ ∼ E623_sentence) :=
  Erdos623.erdos623_not_refutable

theorem erdos623_independent :
    Consistent (insert MC_sentence ZFC) →
      ¬ (ZFC ⊨ᵇ E623_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E623_sentence) :=
  Erdos623.erdos623_independent

end JSP000504
