# Erdős Problem #1122 — Unconditional Lean 4 Formalization

A complete, unconditional Lean 4 formalization of **Erdős Problem #1122** (Erdős 1946):

> If an additive arithmetic function $f : \mathbb{N} \to \mathbb{R}$ satisfies $f(n + 1) < f(n)$
> only on a set of natural density zero, then $f(n) = c \log n$ for some constant $c \ge 0$
> and all $n \ge 1$.

## Main Theorems

- `Erdos1122.erdos_1122` (`Erdos1122/Main.lean`):
  ```lean
  theorem erdos_1122 : ∀ f : ℕ → ℝ,
      (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
      {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
      ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n
  ```
- `Erdos1122.erdos_1122_nonneg` (`Erdos1122/Main.lean`): additionally certifies `0 ≤ c`.
- `StatementAudit.target_statement_proof` (`StatementAudit.lean`): verifies definitional
  identity (`Iff.rfl`) with the standard statement and checks that all proofs depend solely
  on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Architecture

Every analytic number theory ingredient is proved unconditionally from Mathlib (`v4.36.0`)
with zero `sorry` and zero custom axioms:

| Layer | Modules | Contents |
| :--- | :--- | :--- |
| 1. Core & Moments | `Erdos1122/Statement.lean`, `Erdos1122/Primes.lean`, `Erdos1122/Moments.lean` | Natural density, Chebyshev/Mertens prime bounds, prime double-sum estimate, Turán–Kubilius and Elliott fourth-moment inequalities for strongly additive functions. |
| 2. Rigidity | `Erdos1122/Hildebrand.lean` | Unconditional proof that truncated prime-reciprocal summability together with density-zero descents implies $f(n) = c \log n$ with $c \ge 0$. |
| 3. Ruzsa Variance Lower Bound | `Erdos1122/SmallSieve.lean`, `Erdos1122/Plancherel.lean`, `Erdos1122/Halasz.lean`, `Erdos1122/HalaszTheorem.lean`, `Erdos1122/Ruzsa.lean` | Erdős–Ruzsa small sieve, damped Plancherel/Mellin identities, quantitative Halász mean-value theorem, and full untruncated Ruzsa variance lower bound. |
| 4. Short-Interval Concentration | `Erdos1122/SelbergSieve.lean`, `Erdos1122/DirichletMVT.lean`, `Erdos1122/VanDerCorput.lean`, `Erdos1122/MRMeanValue.lean`, `Erdos1122/MRAssembly.lean`, `Erdos1122/ShortIntervals.lean` | Selberg sieve, continuous Dirichlet polynomial mean-value theorem, iterated van der Corput exponential-sum bounds, Ramaré cofactor decomposition, and short-interval $L^2$ concentration for bounded strongly additive functions. |
| 5. Main Assembly | `Erdos1122/Normalization.lean`, `Erdos1122/Truncation.lean`, `Erdos1122/Main.lean`, `Erdos1122.lean`, `StatementAudit.lean` | Normalization of truncated prime energy, truncation comparison, variance lower/upper contradiction, and final assembly of `erdos_1122`. |

## Verification

```bash
lake exe cache get
lake --wfail build
lake env lean StatementAudit.lean
lake env leanchecker --fresh Erdos1122
lake env leanchecker --fresh StatementAudit
```
