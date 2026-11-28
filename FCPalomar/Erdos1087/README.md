# Erdős Problem #1087: Erdős–Purdy Bounds on Degenerate Point Quadruples in $\mathbb{R}^2$

Unconditional Lean 4 + Mathlib proofs of `Erdos1087.erdos_1087.variants.lower` and `Erdos1087.erdos_1087.variants.upper` from [`FormalConjectures/ErdosProblems/1087.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/1087.lean):

- $n^3 \log n = O(f(n))$ (`Erdos1087.erdos_1087.variants.lower`)
- $f(n) = O(n^{7/2})$ (`Erdos1087.erdos_1087.variants.upper`)

where $f(n)$ is the maximum, over all $n$-element subsets $P \subset \mathbb{R}^2$, of the number of 4-element subsets determining fewer than $\binom{4}{2} = 6$ distinct pairwise Euclidean distances.

## Module Structure

- `Challenge.lean`: Verbatim statement and definitions from `FormalConjectures/ErdosProblems/1087.lean`.
- `Common.lean`: Squared Euclidean distance combinatorics on $\mathbb{R} \times \mathbb{R}$ (`distSq1087`, `hasRepeatedDistSq`, `degQuadCount`).
- `Upper.lean`: Proves `degQuadCount P <= (7/4) * |P|^(7/2)` by decomposing every degenerate 4-subset into an isosceles triple plus fourth point ($O(n) \cdot |P|$ via two-circle intersections of size $\le 2$ and Jensen/$K_{2,3}$-free incidence counting) or two disjoint congruent segments ($O(n^{7/2})$ via perpendicular bisector / circle intersections).
- `Lower.lean`: Proves the $\Omega(n^3 \log n)$ lower bound on integer grids $[0, m)^2$ supplemented to exact size $n$, constructing injective families of disjoint congruent segment pairs via the Brahmagupta–Fibonacci norm identity $(ad - bc)^2 + (ac + bd)^2 = (ac - bd)^2 + (ad + bc)^2$ and summing $\varphi(c)/c^2$ over dyadic blocks.
- `Solution.lean`: Bridges `EuclideanSpace ℝ (Fin 2)` (`ℝ²`) to `ℝ × ℝ` via `euclid2EquivProd` and establishes both asymptotic `=O[atTop]` theorems.

## Verification

```bash
lake --wfail build FCPalomar.Erdos1087.Solution
./scripts/verify-comparator.sh FCPalomar/Erdos1087/comparator.json
```
