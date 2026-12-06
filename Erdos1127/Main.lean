/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Erdos1127.Geometry
import Erdos1127.Syntax
import Erdos1127.Faithfulness
import Erdos1127.Internal.Davies
import Erdos1127.Internal.Kunen

/-!
# Erdős Problem #1127 (`JSP-000935`) — Complete ZFC Independence Theorem Suite

Top-level entry point assembling the complete, unconditional ZFC independence of
Erdős Problem #1127 (partitioning `ℝⁿ` into countably many subsets each having
all pairwise Euclidean distances distinct):

- **Object-level equivalence** (`erdos1127_iff_CH`, `erdos1127Dim_iff_CH`,
  `erdos1127_dim1_iff_CH`, `erdos1127_dim2_iff_CH`): in native Mathlib (`EuclideanSpace ℝ (Fin n)`),
  Erdős Problem #1127 is equivalent to the Continuum Hypothesis `𝔠 = ℵ₁` for every
  dimension `n ≥ 1` (Erdős–Kakutani 1943, Davies 1972, Kunen 1987).
- **Faithfulness** (`erdos1127_sentence_faithful`, `CH_sentence_faithful`): the first-order
  `L_ZFC` sentences `E1127_sentence` and `CH_sentence` realize `Erdos1127Statement` and
  `ContinuumHypothesis` in the standard cumulative hierarchy `ZFSet.{0} ⊨ ZFC`.
- **Internal equivalence** (`models_E1127_iff_CH`): inside every model `N ⊨ ZFC`,
  `(N ⊨ E1127_sentence) ↔ (N ⊨ CH_sentence)`.
- **Direction 1 — Positive Consistency & Non-Refutability**
  (`erdos1127_consistent_pos`, `erdos1127_not_refutable`): via Gödel's constructible
  universe `L^M ⊨ ZFC + CH` and the internal Kunen `ω₁`-recursion,
  `Con(ZFC) → Con(ZFC + E1127_sentence)` and `¬ (ZFC ⊨ᵇ ∼ E1127_sentence)`.
- **Direction 2 — Negative Consistency & Unprovability**
  (`erdos1127_consistent_neg`, `erdos1127_not_provable`): via Cohen forcing `Add(ω, ω₂)`
  producing `M[G] ⊨ ZFC + ¬ CH` and the internal Erdős–Kakutani / Davies argument,
  `Con(ZFC) → Con(ZFC + ¬ E1127_sentence)` and `¬ (ZFC ⊨ᵇ E1127_sentence)`.
- **Unconditional ZFC Independence** (`erdos1127_independent`,
  `erdos1127_relative_consistency`): `E1127_sentence` is neither provable nor refutable
  from `ZFC` (with relative consistency from `Con(ZFC)` in both directions).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127

open L_ZFC

/-! ### Top-Level Re-Exports in `Erdos1127` -/

/-- Faithfulness of `E1127_sentence` in the cumulative hierarchy `ZFSet.{0}`. -/
theorem erdos1127_sentence_faithful :
    (ZFSet.{0} ⊨ E1127_sentence) ↔ Erdos1127Statement :=
  L_ZFC.erdos1127_sentence_faithful

/-- Faithfulness of `CH_sentence` in the cumulative hierarchy `ZFSet.{0}`. -/
theorem CH_sentence_faithful :
    (ZFSet.{0} ⊨ CH_sentence) ↔ ContinuumHypothesis :=
  L_ZFC.CH_sentence_faithful

/-- Inside any model `N ⊨ ZFC`, `E1127_sentence` is equivalent to `CH_sentence`. -/
theorem models_E1127_iff_CH {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] :
    (N ⊨ E1127_sentence) ↔ (N ⊨ CH_sentence) :=
  ⟨Internal.models_E1127_imp_CH, Internal.CH_imp_models_E1127⟩

/-- Direction 1 (positive relative consistency): `Con(ZFC) → Con(ZFC + E1127_sentence)`. -/
theorem erdos1127_consistent_pos :
    Consistent ZFC → Consistent (insert E1127_sentence ZFC) :=
  Internal.erdos1127_consistent_pos

/-- Direction 1 (unconditional non-refutability): `ZFC` does not refute `E1127_sentence`. -/
theorem erdos1127_not_refutable :
    ¬ (ZFC ⊨ᵇ ∼ E1127_sentence) :=
  Internal.erdos1127_not_refutable

/-- Direction 2 (negative relative consistency): `Con(ZFC) → Con(ZFC + ¬ E1127_sentence)`. -/
theorem erdos1127_consistent_neg :
    Consistent ZFC → Consistent (insert (∼ E1127_sentence) ZFC) :=
  Internal.erdos1127_consistent_neg

/-- Direction 2 (unconditional unprovability): `ZFC` does not prove `E1127_sentence`. -/
theorem erdos1127_not_provable :
    ¬ (ZFC ⊨ᵇ E1127_sentence) :=
  Internal.erdos1127_not_provable

/-- Relative consistency of both `ZFC + E1127_sentence` and `ZFC + ¬ E1127_sentence` from `Con(ZFC)`. -/
theorem erdos1127_relative_consistency :
    Consistent ZFC →
      Consistent (insert E1127_sentence ZFC) ∧
      Consistent (insert (∼ E1127_sentence) ZFC) := fun hcon =>
  ⟨erdos1127_consistent_pos hcon, erdos1127_consistent_neg hcon⟩

/-- **Main Theorem (`JSP-000935` / Erdős Problem #1127)**:
Erdős Problem #1127 (`E1127_sentence`) is independent of `ZFC`. -/
theorem erdos1127_independent :
    ¬ (ZFC ⊨ᵇ E1127_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E1127_sentence) :=
  ⟨erdos1127_not_provable, erdos1127_not_refutable⟩

end Erdos1127

/-! ### `JSP000935` Namespace Aliases -/

namespace JSP000935

abbrev ZFC := Erdos1127.L_ZFC.ZFC
abbrev E1127_sentence := Erdos1127.L_ZFC.E1127_sentence
abbrev CH_sentence := Erdos1127.L_ZFC.CH_sentence
abbrev Erdos1127Statement := Erdos1127.Erdos1127Statement
abbrev Erdos1127Dim := Erdos1127.Erdos1127Dim
abbrev ContinuumHypothesis := Erdos1127.ContinuumHypothesis

theorem erdos1127_iff_CH : Erdos1127Statement ↔ ContinuumHypothesis :=
  Erdos1127.erdos1127_iff_CH

theorem erdos1127Dim_iff_CH {n : ℕ} (hn : 1 ≤ n) : Erdos1127Dim n ↔ ContinuumHypothesis :=
  Erdos1127.erdos1127Dim_iff_CH hn

theorem erdos1127_sentence_faithful :
    (ZFSet.{0} ⊨ E1127_sentence) ↔ Erdos1127Statement :=
  Erdos1127.erdos1127_sentence_faithful

theorem CH_sentence_faithful :
    (ZFSet.{0} ⊨ CH_sentence) ↔ ContinuumHypothesis :=
  Erdos1127.CH_sentence_faithful

theorem models_E1127_iff_CH {N : Type*} [Erdos1127.L_ZFC.Structure N] [N ⊨ ZFC] :
    (N ⊨ E1127_sentence) ↔ (N ⊨ CH_sentence) :=
  Erdos1127.models_E1127_iff_CH

theorem erdos1127_consistent_pos :
    Erdos1127.L_ZFC.Consistent ZFC → Erdos1127.L_ZFC.Consistent (insert E1127_sentence ZFC) :=
  Erdos1127.erdos1127_consistent_pos

theorem erdos1127_consistent_neg :
    Erdos1127.L_ZFC.Consistent ZFC → Erdos1127.L_ZFC.Consistent (insert (∼ E1127_sentence) ZFC) :=
  Erdos1127.erdos1127_consistent_neg

theorem erdos1127_relative_consistency :
    Erdos1127.L_ZFC.Consistent ZFC →
      Erdos1127.L_ZFC.Consistent (insert E1127_sentence ZFC) ∧
      Erdos1127.L_ZFC.Consistent (insert (∼ E1127_sentence) ZFC) :=
  Erdos1127.erdos1127_relative_consistency

theorem erdos1127_not_provable : ¬ (ZFC ⊨ᵇ E1127_sentence) :=
  Erdos1127.erdos1127_not_provable

theorem erdos1127_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E1127_sentence) :=
  Erdos1127.erdos1127_not_refutable

theorem erdos1127_independent :
    ¬ (ZFC ⊨ᵇ E1127_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E1127_sentence) :=
  Erdos1127.erdos1127_independent

end JSP000935
