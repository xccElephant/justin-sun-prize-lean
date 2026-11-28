module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Erdős Problem 891 — Weisenberg's Conditional Sharpness Variant

This challenge module states the exact `erdos_891.variants.weisenberg` theorem from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/891.lean`),
inlining `BunyakovskyCondition`, `SchinzelCondition`, and the type of
`Dickson.dickson_conjecture` directly on top of Mathlib.

*References:*
- [erdosproblems.com/891](https://www.erdosproblems.com/891)
- [Wikipedia: Dickson's conjecture](https://en.wikipedia.org/wiki/Dickson%27s_conjecture)
-/

@[expose] public section

open Nat Filter Finset Polynomial
open scoped ArithmeticFunction.omega

namespace Erdos891

/-- Bunyakovsky condition on an integer polynomial: degree at least `1`, irreducible over `ℤ[X]`,
and positive leading coefficient. -/
def BunyakovskyCondition (f : ℤ[X]) : Prop :=
  1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff

/-- Schinzel condition on a finite set of integer polynomials: no prime divides every value of the
product polynomial. -/
def SchinzelCondition (fs : Finset ℤ[X]) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬(p : ℤ) ∣ f.eval (n : ℤ)

/--
Weisenberg observed that Dickson's conjecture implies the threshold $p_1 \cdots p_k$ in
Erdős Problem 891 is sharp: replacing $p_1 \cdots p_k$ by $p_1 \cdots p_k - 1$ yields
infinitely many intervals $[n, n + p_1 \cdots p_k - 1)$ in which every integer has at most $k$
distinct prime factors.
-/
theorem erdos_891.variants.weisenberg (k : ℕ) (hk : k ≥ 2)
    (hdickson : ∀ (fs : Finset ℤ[X]), (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) →
      SchinzelCondition fs → Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}) :
    ∃ᶠ n in atTop,
      ∀ m ∈ Ico n (n + (∏ i ∈ range k, i.nth Nat.Prime) - 1),
      ω m ≤ k := by
  sorry

end Erdos891
