/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos598.Combinatorics
public import Erdos598.Constructible.PosConsistency
public import Erdos598.Faithfulness
public import Erdos598.I1.I1Model
public import Erdos598.Levy.Collapse
public import Erdos598.Levy.NegConsistency
public import Erdos598.Model.Erdos598M
public import Erdos598.Syntax

/-!
# Erdős Problem #598: Complete ZFC Independence Suite

Top-level assembly re-exporting all public results for Erdős Problem #598:

1. **Object-level combinatorics** (`Erdos598Statement`, `erdos598_iff_countablyInfinite`,
   `erdos598_iff_not_squareBracket`).
2. **First-order faithfulness** (`erdos598_sentence_faithful`, `I1_sentence_faithful`,
   `ZFC_consistent`).
3. **Direction 1 — Positive relative consistency & unconditional unrefutability** via Gödel's
   constructible universe `L`:
   - `erdos598_consistent_pos : Consistent ZFC → Consistent (insert E598_sentence ZFC)`
   - `erdos598_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E598_sentence)`
4. **Direction 2 — Negative relative consistency & independence from `I1`** via Levy collapse
   `Col(ω₁, < crit(j))`:
   - `erdos598_consistent_neg : Consistent (insert I1_sentence ZFC) → Consistent (insert (∼ E598_sentence) ZFC)`
   - `erdos598_not_provable : Consistent (insert I1_sentence ZFC) → ¬ (ZFC ⊨ᵇ E598_sentence)`
   - `erdos598_relative_consistency`
   - `erdos598_independent : Consistent (insert I1_sentence ZFC) → ¬ (ZFC ⊨ᵇ E598_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E598_sentence)`
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos598

universe u

open L_ZFC Constructible Levy

/-- Exact faithfulness of `E598_sentence` in `ZFSet.{u}` against `Erdos598Statement.{u}`. -/
theorem erdos598_sentence_faithful :
    (ZFSet.{u} ⊨ E598_sentence) ↔ Erdos598Statement.{u} :=
  L_ZFC.erdos598_sentence_faithful

/-- Exact faithfulness of `I1_sentence` in `ZFSet.{u}` against `ExistsI1.{u}`. -/
theorem I1_sentence_faithful :
    (ZFSet.{u} ⊨ I1_sentence) ↔ ExistsI1.{u} :=
  L_ZFC.I1_sentence_faithful

/-- **Direction 1**: `Con(ZFC) → Con(ZFC + E598_sentence)` via `L`. -/
theorem erdos598_consistent_pos :
    Consistent ZFC → Consistent (insert E598_sentence ZFC) :=
  Constructible.erdos598_consistent_pos

/-- **Direction 1 (unconditional)**: `ZFC` does not refute `E598_sentence`. -/
theorem erdos598_not_refutable :
    ¬ (ZFC ⊨ᵇ ∼ E598_sentence) :=
  Constructible.erdos598_not_refutable

/-- **Direction 2**: `Con(ZFC + I1) → Con(ZFC + ¬ E598_sentence)` via Levy collapse
`Col(ω₁, < crit(j))`. -/
theorem erdos598_consistent_neg :
    Consistent (insert I1_sentence ZFC) → Consistent (insert (∼ E598_sentence) ZFC) :=
  Levy.erdos598_consistent_neg

/-- **Direction 2**: assuming `Con(ZFC + I1)`, `ZFC` does not prove `E598_sentence`. -/
theorem erdos598_not_provable (hConI1 : Consistent (insert I1_sentence ZFC)) :
    ¬ (ZFC ⊨ᵇ E598_sentence) :=
  Levy.erdos598_not_provable hConI1

/-- **Two-sided relative consistency**: from `Con(ZFC + I1)`, both `ZFC + E598_sentence`
and `ZFC + ¬ E598_sentence` are consistent. -/
theorem erdos598_relative_consistency (hConI1 : Consistent (insert I1_sentence ZFC)) :
    Consistent (insert E598_sentence ZFC) ∧ Consistent (insert (∼ E598_sentence) ZFC) :=
  ⟨erdos598_consistent_pos ZFC_consistent, erdos598_consistent_neg hConI1⟩

/-- **Independence of Erdős Problem #598 from ZFC**: assuming `Con(ZFC + I1)`,
`E598_sentence` is neither provable nor refutable in `ZFC`. -/
theorem erdos598_independent (hConI1 : Consistent (insert I1_sentence ZFC)) :
    ¬ (ZFC ⊨ᵇ E598_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E598_sentence) :=
  Levy.erdos598_independent hConI1

end Erdos598
