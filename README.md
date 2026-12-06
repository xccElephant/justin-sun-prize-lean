# Erdős Problem #1127 (`JSP-000935`): ZFC Independence in Lean 4

A self-contained, clean-room Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization proving the complete, unconditional independence of **Erdős Problem #1127** from **ZFC** — with zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`.

## Problem Statement

Erdős Problem #1127 asks whether Euclidean space $\mathbb{R}^n$ (for $n \ge 1$) can be partitioned into countably many subsets each having all pairwise Euclidean distances distinct.

In Lean 4 (`Erdos1127/Geometry.lean`):

```lean
def DistinctPairwiseDistances {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S,
    x ≠ y → u ≠ v → dist x y = dist u v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def Erdos1127Dim (n : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n) → ℕ, ∀ k : ℕ, DistinctPairwiseDistances {x | c x = k}

def Erdos1127Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → Erdos1127Dim n

def ContinuumHypothesis : Prop :=
  Cardinal.continuum = Cardinal.aleph (1 : Ordinal.{0})
```

By classic results of Erdős–Kakutani (1943, $n = 1$), Davies (1972, $n = 2$), and Kunen (1987, all $n \ge 1$), this property is equivalent in ZFC to the Continuum Hypothesis $\mathfrak{c} = \aleph_1$, and therefore independent of ZFC by Gödel (1938) and Cohen (1963).

## Main Theorems

All public theorems are re-exported from `Erdos1127` (and `JSP000935`) and independently verified in `StatementAudit.lean`:

| Theorem | Statement |
|---|---|
| `Erdos1127.erdos1127_iff_CH` | `Erdos1127Statement ↔ ContinuumHypothesis` |
| `Erdos1127.erdos1127Dim_iff_CH` | `1 ≤ n → (Erdos1127Dim n ↔ ContinuumHypothesis)` |
| `Erdos1127.erdos1127_sentence_faithful` | `(ZFSet.{0} ⊨ E1127_sentence) ↔ Erdos1127Statement` |
| `Erdos1127.CH_sentence_faithful` | `(ZFSet.{0} ⊨ CH_sentence) ↔ ContinuumHypothesis` |
| `Erdos1127.models_E1127_iff_CH` | `[N ⊨ ZFC] → ((N ⊨ E1127_sentence) ↔ (N ⊨ CH_sentence))` |
| `Erdos1127.erdos1127_consistent_pos` | `Consistent ZFC → Consistent (insert E1127_sentence ZFC)` |
| `Erdos1127.erdos1127_consistent_neg` | `Consistent ZFC → Consistent (insert (∼ E1127_sentence) ZFC)` |
| `Erdos1127.erdos1127_relative_consistency` | `Consistent ZFC → Consistent (insert E1127_sentence ZFC) ∧ Consistent (insert (∼ E1127_sentence) ZFC)` |
| `Erdos1127.erdos1127_not_provable` | `¬ (ZFC ⊨ᵇ E1127_sentence)` |
| `Erdos1127.erdos1127_not_refutable` | `¬ (ZFC ⊨ᵇ ∼ E1127_sentence)` |
| `Erdos1127.erdos1127_independent` | `¬ (ZFC ⊨ᵇ E1127_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E1127_sentence)` |

Every theorem depends solely on the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.

## Architecture (36 Lean Files, 46,670 LOC)

- **Object-Level Equivalence** (`Erdos1127/Geometry/Locus.lean`, `Erdos1127/Geometry.lean`):
  - Clean-room formalization of Erdős–Kakutani / Davies necessity ($n = 1$ and all $n \ge 1$) and Kunen's transfinite $\omega_1$-recursion over countable Euclidean subfields, affine/spherical loci, stereographic parameterization, and small-ball richness.
- **First-Order ZFC Syntax & Faithfulness** (`Erdos1127/Syntax.lean`, `Erdos1127/Faithfulness.lean`):
  - First-order language $L_{\text{ZFC}}$ (`{∈}`), ZFC axioms, `CH_sentence`, and `E1127_sentence` (quantifying over any complete ordered field and positive finite dimension $n \in \omega \setminus \{0\}$).
  - Proof that `ZFSet.{0} ⊨ ZFC` (`ZFC_consistent`) and exact faithfulness bridges for both `CH_sentence` and `E1127_sentence`.
- **Internal Set Theory Infrastructure** (`Erdos1127/Model/*.lean`):
  - Ordinals, transfinite recursion, Mostowski collapse, cardinal arithmetic, Hessenberg's theorem, and definability combinators inside an arbitrary model $M \models \text{ZFC}$.
- **Gödel's Constructible Universe $L^M \models \text{ZFC} + \text{CH}$** (`Erdos1127/Constructible/*.lean`):
  - Internal Gödel operations, $\text{Def}(X)$, constructible hierarchy $L_\alpha^M$, $\Delta_0$-absoluteness, canonical well-ordering of $L^M$, Condensation Lemma, and $L^M \models \text{CH}$.
- **Set Forcing & Cohen Forcing $M[G] \models \text{ZFC} + \neg\text{CH}$** (`Erdos1127/Forcing/*.lean`, `Erdos1127/Cohen/*.lean`):
  - $\mathbb{P}$-names, forcing relation, Truth and Definability Lemmas, $M[G] \models \text{ZFC}$, c.c.c. cardinal preservation, $\Delta$-system lemma, and Cohen forcing $\text{Add}(\omega, \omega_2)$ violating CH.
- **Internal Reals, Internal Davies, and Internal Kunen** (`Erdos1127/Internal/*.lean`):
  - `Reals.lean` & `RealModel.lean`: complete ordered fields inside $N \models \text{ZFC}$, Dedekind-cut construction of $\mathbb{R}^N$, and $|F.R| = |\mathcal{P}(\omega)|$.
  - `Davies.lean`: internal proof of `E1127_sentence → CH_sentence`, yielding `Con(ZFC) → Con(ZFC + ¬ E1127_sentence)` and `¬ (ZFC ⊨ᵇ E1127_sentence)`.
  - `KunenAlgebra.lean`, `KunenGramSchmidt.lean`, `KunenLocus.lean`, `KunenStage.lean`, `KunenSucc.lean`, `Kunen.lean`: full internal Euclidean closure, Gram–Schmidt orthonormalization, locus geometry, stereographic genericity, small-ball-rich base/successor/limit stages, and $\omega_1$-recursion inside any $N \models \text{ZFC} + \text{CH}$, yielding `LModel M ⊨ E1127_sentence`, `Con(ZFC) → Con(ZFC + E1127_sentence)`, and `¬ (ZFC ⊨ᵇ ∼ E1127_sentence)`.
- **Assembly & Audit** (`Erdos1127/Main.lean`, `Erdos1127.lean`, `StatementAudit.lean`):
  - Top-level re-exports and zero-wrapper statement & axiom verification.

## Build & Verification

```bash
lake exe cache get
lake --wfail build
lake env lean StatementAudit.lean
lake env leanchecker --fresh Erdos1127
lake env leanchecker --fresh StatementAudit
```

## License

Released under the [MIT License](LICENSE).
