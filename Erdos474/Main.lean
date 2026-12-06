/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Combinatorics
public import Erdos474.Syntax
public import Erdos474.Faithfulness
public import Erdos474.Constructible.PosConsistency
public import Erdos474.Shelah88.NegConsistency

/-!
# Main Results for Erdős Problem #474 (`JSP-000386`)

Assembles the complete ZFC-independence formalization of Erdős Problem #474
($2^{\aleph_0} \not\to [\aleph_1]^2_3$):

1. **Object-level combinatorics & faithfulness**:
   - `Erdos474Statement`, `SquareBracket`, `ExistsMeasurableCardinal`,
   - `erdos474_iff_not_squareBracket : Erdos474Statement ↔ ¬ SquareBracket (2 ^ ℵ₀) (aleph 1) 3 2`,
   - `ch_implies_erdos474 : (2 ^ ℵ₀ = aleph 1) → Erdos474Statement` (Erdős 1954 / `[EHR65]` Theorem 17),
   - `erdos474_sentence_faithful : (ZFSet.{0} ⊨ E474_sentence) ↔ Erdos474Statement`,
   - `MC_sentence_faithful : (ZFSet.{u} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{u}`.
2. **Direction 1 (Positive relative consistency & unconditional unrefutability)**:
   - `erdos474_consistent_pos : Consistent ZFC → Consistent (insert E474_sentence ZFC)`
     via Gödel's constructible universe `LModel M ⊨ ZFC + CH + E474`,
   - `erdos474_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E474_sentence)`.
3. **Direction 2 (Negative relative consistency & unprovability from `ZFC + MC`)**:
   - `erdos474_consistent_neg : Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC)`
     via Shelah's (1988) `[Sh88]` / `Sh:276` §2 measurable-cardinal forcing,
   - `erdos474_not_provable : Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence)`.
4. **Combined ZFC independence**:
   - `erdos474_independent : Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E474_sentence)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

open L_ZFC

/-- Direction 1 (Positive Relative Consistency): `Con(ZFC) → Con(ZFC + E474_sentence)`. -/
theorem erdos474_consistent_pos :
    Consistent ZFC → Consistent (insert E474_sentence ZFC) :=
  Constructible.erdos474_consistent_pos

/-- Direction 1 (Unconditional Unrefutability): `ZFC` does not refute `E474_sentence`. -/
theorem erdos474_not_refutable :
    ¬ (ZFC ⊨ᵇ ∼ E474_sentence) :=
  Constructible.erdos474_not_refutable

/-- Direction 2 (Negative Relative Consistency — Shelah 1988 `[Sh88]`):
`Con(ZFC + MC) → Con(ZFC + ¬ E474_sentence)`. -/
theorem erdos474_consistent_neg :
    Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC) :=
  Shelah88.erdos474_consistent_neg

/-- Direction 2 (Unprovability from ZFC, assuming `Con(ZFC + MC)`):
`Con(ZFC + MC) → ¬ (ZFC ⊨ᵇ E474_sentence)`. -/
theorem erdos474_not_provable :
    Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence) :=
  Shelah88.erdos474_not_provable

/-- **ZFC Independence of Erdős Problem #474 (`JSP-000386`)**:
assuming `Con(ZFC + MC)`, the first-order ZFC sentence `E474_sentence` faithfully encoding
$2^{\aleph_0} \not\to [\aleph_1]^2_3$ is neither provable nor refutable in `ZFC`. -/
theorem erdos474_independent :
    Consistent (insert MC_sentence ZFC) →
      ¬ (ZFC ⊨ᵇ E474_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E474_sentence) := fun hCon =>
  ⟨erdos474_not_provable hCon, erdos474_not_refutable⟩

end Erdos474

namespace JSP000386

open Erdos474 Erdos474.L_ZFC

/-- Problem-key alias for `Erdos474.Erdos474Statement`. -/
abbrev Erdos474Statement := Erdos474.Erdos474Statement

/-- Problem-key alias for `Erdos474.L_ZFC.E474_sentence`. -/
abbrev E474_sentence := Erdos474.L_ZFC.E474_sentence

/-- Problem-key alias for `Erdos474.L_ZFC.MC_sentence`. -/
abbrev MC_sentence := Erdos474.L_ZFC.MC_sentence

/-- Problem-key alias for `Erdos474.erdos474_consistent_pos`. -/
theorem consistent_pos : Consistent ZFC → Consistent (insert E474_sentence ZFC) :=
  Erdos474.erdos474_consistent_pos

/-- Problem-key alias for `Erdos474.erdos474_consistent_neg`. -/
theorem consistent_neg :
    Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC) :=
  Erdos474.erdos474_consistent_neg

/-- Problem-key alias for `Erdos474.erdos474_independent`. -/
theorem independent :
    Consistent (insert MC_sentence ZFC) →
      ¬ (ZFC ⊨ᵇ E474_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E474_sentence) :=
  Erdos474.erdos474_independent

end JSP000386
