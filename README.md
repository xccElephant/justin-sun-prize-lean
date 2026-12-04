# Lean 4 Formalization of the Khalfalah–Szemerédi Theorem (`JSP-000358` / Erdős Problem #439)

A 100% clean-room, standalone Lean 4 (`v4.33.1`) formalization of the full **Khalfalah–Szemerédi (2006)** polynomial theorem and all specializations of **Erdős Problem #439** (`JSP-000358`).

## Main Theorems Verified

All statements are verified with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]`), zero warnings under `lake --wfail build`, and full kernel replay under `leanchecker --fresh`:

1. **`Erdos439.erdos_439_pos` / `JSP000358.erdos_439_pos`** (Catalog literal statement):
   For every $k \ge 2$ and every finite coloring $c : \mathbb{N} \to \operatorname{Fin} r$, there exist distinct positive integers $x, y > 0$ ($x \neq y$) of the same color and $z \in \mathbb{N}$ such that $x + y = z^k$.
2. **`Erdos439.erdos_439_squares` / `JSP000358.erdos_439_squares`**:
   Specialization to squares ($k = 2$), resolving the original 1977 Erdős–Roth–Sárközy–Sós question.
3. **`Erdos439.erdos_439_int` / `JSP000358.erdos_439_int`**:
   Integer-domain $k$-th power coloring statement ($c : \mathbb{Z} \to \operatorname{Fin} r$).
4. **`Erdos439.khalfalah_szemeredi_poly_pos` / `JSP000358.khalfalah_szemeredi_poly_pos`**:
   Positive-integer general polynomial theorem: for every non-constant $f \in \mathbb{Z}[X]$ with positive leading coefficient and $2 \mid f(z_0)$ for some $z_0 \in \mathbb{Z}$, every finite coloring $c : \mathbb{N} \to \operatorname{Fin} r$ admits distinct positive integers $x, y > 0$ of the same color and $z > 0$ with $x + y = f(z)$.
5. **`Erdos439.khalfalah_szemeredi_poly` / `JSP000358.khalfalah_szemeredi_poly`**:
   Full Khalfalah–Szemerédi (2006) theorem: for every non-constant $f \in \mathbb{Z}[X]$ taking an even value at some integer, every finite coloring $c : \mathbb{Z} \to \operatorname{Fin} r$ admits distinct integers $x \neq y$ of the same color and $z \in \mathbb{Z}$ with $x + y = f(z)$.
6. **`Erdos439Audit.audit_erdos_439_pnat`**, **`Erdos439Audit.audit_erdos_439_fintype_pos`**, and **`Erdos439Audit.audit_khalfalah_szemeredi_fintype`** (`StatementAudit.lean`):
   Independent first-principles `ℕ+` and arbitrary `[Fintype α]` palette formulations and transitive `#print axioms` audit.

## Proof Architecture

The proof is completely regularity-free, combining a discrete Fourier density/coloring reduction with a fully elementary circle-method estimate over `ℕ`/`ℤ`/`ℝ`/`ℂ` (avoiding `Real.log`, `Real.rpow`, Szemerédi's regularity lemma, and Hua's lemma):

| Module | Role |
| :--- | :--- |
| `Erdos439/Core.lean` | Additive character `e(x) = exp(2πix)`, `distToInt`, geometric-sum bounds, `NormalizedPoly`, positive Hasse/Taylor shift `PositiveShift`, and solution lifting |
| `Erdos439/FiniteDiff.lean` | Iterated forward differences `iterDiff` proving `Δ_{h_{d-1}} ⋯ Δ_{h_1} P(n) = c₀ + (d! · lc(P) · ∏ hᵢ) · n` |
| `Erdos439/FiniteFourier.lean` | Discrete orthogonality, Parseval identity, diagonal exclusion, and `exists_monochromatic_of_fourier_decay` |
| `Erdos439/CompleteSums.lean` | Small-prime exact shift cancellation `S(a, q) = 0` (`p ∣ L`) and cyclic `(d - 1)`-fold Weyl differencing yielding `(|S(a, q)| / q)^(2^(d-1)) ≤ (d - 1) / w` |
| `Erdos439/MajorArcs.lean` | Finite Abel summation, periodic partial-sum bounds, `q = 1` mesh quadrature against exact geometric cancellation, and `q ≥ 2` major-arc estimates |
| `Erdos439/WeylDiff.lean` | Pure-`ℕ` divisor power bound `τ(n)^K ≤ (K^K)^(2^K) · n`, dyadic harmonic bound, finite-interval Weyl differencing, block-of-`q'` kernel sum bound, and `minor_arc_bound` |
| `Erdos439/CircleAssembly.lean` | Explicit parameter selection (`w → P → m`, `N = m^8`, `M = m^4`, `Q = N^(d-1) M`) and Dirichlet partition yielding uniform Fourier decay `‖muHat P N ξ‖ ≤ 1 / (6r)` |
| `Erdos439/Main.lean` | Degree-1 elementary pigeonhole case, degree-`≥ 2` assembly, negative-leading-coefficient reflection, and all public theorems |
| `Erdos439.lean` | Root library export |
| `StatementAudit.lean` | First-principles statement audit and transitive `#print axioms` checks |

## Verification Commands

```bash
lake exe cache get
lake --wfail build
lake env lean StatementAudit.lean
lake env leanchecker -v Erdos439 StatementAudit
lake env leanchecker --fresh Erdos439
lake env leanchecker --fresh StatementAudit
```

## License

MIT License. See [LICENSE](LICENSE).
