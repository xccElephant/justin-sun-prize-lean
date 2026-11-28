# Erdős Problem #162: Erdős–Spencer Bounds on Locally Balanced 2-Colorings

Unconditional Lean 4 + Mathlib proof of `Erdos162.erdos_162.variants.bounds` from [`FormalConjectures/ErdosProblems/162.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/162.lean):

- For every $\alpha \in [0, 1/2)$, there exist constants $c_1, c_2 > 0$ such that eventually $c_1 \log n \le F(n, \alpha) \le c_2 \log n$, where $F(n, \alpha)$ is the minimum threshold $k_0$ admitting a 2-coloring of $E(K_n)$ in which every $k$-vertex subset ($k \ge k_0$) induces strictly more than $\alpha \binom{k}{2}$ edges of each color.

## Proof Overview

- **Lower bound ($c_1 \log n \le F(n, \alpha)$)**: Uses the Erdős–Szekeres diagonal Ramsey bound $R(m, m) \le \binom{2m-2}{m-1} \le 4^m$ to extract a monochromatic clique of size $m = \lfloor \frac{1}{2} \log_2 n \rfloor$ in any 2-coloring of $K_n$, forcing zero edges of the opposite color on that $m$-subset.
- **Upper bound ($F(n, \alpha) \le c_2 \log n$)**: Applies the probabilistic method over the uniform fintype of all $2^{\binom{n}{2}}$ edge 2-colorings of `Fin n`, bounding one-sided color deficits on each $k$-subset via the symmetric Rademacher moment generating function $\frac{1}{2}(e^t + e^{-t}) \le e^{t^2/2}$ (Hoeffding's inequality) and summing over $k \ge k_0$.

## Verification

```bash
lake --wfail build FCPalomar.Erdos162.Solution
./scripts/verify-comparator.sh FCPalomar/Erdos162/comparator.json
```
