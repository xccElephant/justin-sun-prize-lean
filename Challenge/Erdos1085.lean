module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Erdős Problem 1085 — Erdős's High-Dimensional Upper Bound (`variants.upper_d4_erdos`)

This challenge module states the exact `erdos_1085.variants.upper_d4_erdos` theorem from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1085.lean`),
inlining `unitDistNum` and `f` directly on top of Mathlib.

*References:*
- [erdosproblems.com/1085](https://www.erdosproblems.com/1085)
- P. Erdős, *On sets of distances of $n$ points in Euclidean space*, Magyar Tud. Akad. Mat.
  Kutató Int. Közl. 5 (1960), 165–169.
-/

@[expose] public section

open Filter
open scoped Topology Finset

namespace Erdos1085

/-- The number of unordered pairs of points of a finite set `s` in a metric space at distance `1`. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

/-- The maximal number of unit-distance pairs determined by a set of `n` points in `ℝ^d`. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (EuclideanSpace ℝ (Fin d))) (_ : s.card = n), unitDistNum s

/--
Erdős (1960) showed that for every dimension $d \ge 4$,
$$f_d(n) \le \left(\frac{p - 1}{2p} + o(1)\right) n^2$$
where $p = \lfloor d / 2 \rfloor$.
-/
theorem erdos_1085.variants.upper_d4_erdos {d : ℕ} (hd : 4 ≤ d) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ n, f d n ≤ (↑(d / 2 - 1) / (2 * ↑(d / 2)) + g n) * n ^ 2 := by
  sorry

end Erdos1085
