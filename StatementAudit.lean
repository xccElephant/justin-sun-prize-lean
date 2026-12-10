/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122

/-!
# Statement & Axiom Audit for Erdős Problem #1122

Verifies that `Erdos1122.erdos_1122` matches the exact target statement of Erdős Problem #1122
with definitional identity (`Iff.rfl`) and depends exclusively on the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace StatementAudit

/-- Verbatim target statement of Erdős Problem #1122. -/
def TargetStatement : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n

/-- Exact proof of the target statement. -/
theorem target_statement_proof : TargetStatement :=
  Erdos1122.erdos_1122

/-- Confirm exact definitional identity (`Iff.rfl`) with explicit expanded binders. -/
theorem target_iff_expanded :
    TargetStatement ↔
      (∀ f : ℕ → ℝ,
        (∀ (a : ℕ), a > 0 → ∀ (b : ℕ), b > 0 → a.Coprime b → f (a * b) = f a + f b) →
        {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
        ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n) :=
  Iff.rfl

#print axioms target_statement_proof
#print axioms Erdos1122.erdos_1122
#print axioms Erdos1122.erdos_1122_nonneg

end StatementAudit
