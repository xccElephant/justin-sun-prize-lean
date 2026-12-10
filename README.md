# Erdős Problem #598: ZFC Independence in Lean 4

A self-contained, clean-room Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization proving the independence of **Erdős Problem #598** from **ZFC** — with zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`.

## Problem Statement

Erdős Problem #598 (Erdős–Hajnal) asks:

> Let $m$ be an infinite cardinal and $\kappa = (2^{\aleph_0})^+$. Can one color the countable subsets of $m$ using $\kappa$ colors so that every $X \subseteq m$ with $|X| = \kappa$ contains countable subsets of all $\kappa$ colors?

Equivalently, in negative square-bracket partition notation, does $\theta \not\to [\kappa]^{<\omega_1}_\kappa$ (equivalently $\theta \not\to [\kappa]^{\aleph_0}_\kappa$) hold for every infinite cardinal $\theta$?

In Lean 4 (`Erdos598/Combinatorics.lean`):

```lean
noncomputable def kappa598 : Cardinal.{u} :=
  Order.succ (2 ^ ℵ₀)

def Erdos598Statement : Prop :=
  ∀ (m : Type u) [Infinite m],
    ∃ c : { s : Set m // s.Countable } → (kappa598.{u}).out,
    ∀ X : Set m, #X = kappa598.{u} →
      c '' { s : { sub : Set m // sub.Countable } | s.1 ⊆ X } = Set.univ
```

- **Positive direction (unconditional relative to ZFC)**: Inside Gödel's constructible universe $L$, $2^{\aleph_0} = \aleph_1$ so $\kappa = \aleph_2$, and a tail-splitting coloring built from condensation and elementary-hull closure witnesses `E598_sentence` for every infinite set $m$. Hence $\mathrm{Con}(\mathrm{ZFC}) \to \mathrm{Con}(\mathrm{ZFC} + \mathrm{E598})$ and $\mathrm{ZFC} \not\vdash \neg \mathrm{E598}$ unconditionally.
- **Negative direction (relative to the rank-into-rank axiom $I_1$)**: Starting from a model $M \models \mathrm{ZFC} + I_1$ with a nontrivial elementary embedding $j : V_{\lambda+1} \to V_{\lambda+1}$ and critical point $\kappa_0 = \operatorname{crit}(j) < \lambda$, forcing with the Levy collapse $\mathbb{P} = \mathrm{Col}(\omega_1, < \kappa_0)$ yields a generic extension $M[G] \models \mathrm{ZFC}$ in which $2^{\aleph_0} = \omega_1$, $\kappa = (2^{\aleph_0})^+ = \kappa_0$, and `E598_sentence` fails at $m = \lambda$. Hence $\mathrm{Con}(\mathrm{ZFC} + I_1) \to \mathrm{Con}(\mathrm{ZFC} + \neg \mathrm{E598})$, $\mathrm{ZFC} \not\vdash \mathrm{E598}$, and Erdős Problem #598 is independent of ZFC.

## Main Theorems

All public theorems are re-exported from `Erdos598` and independently verified in `StatementAudit.lean`:

| Theorem | Statement |
|---|---|
| `Erdos598.erdos598_iff_countablyInfinite` | `Erdos598Statement ↔ Erdos598CountablyInfinite` |
| `Erdos598.erdos598_iff_not_squareBracket` | `Erdos598Statement ↔ ∀ θ ≥ ℵ₀, ¬ CountableSquareBracket θ kappa598 kappa598` |
| `Erdos598.L_ZFC.ZFC_consistent` | `Consistent ZFC` |
| `Erdos598.erdos598_sentence_faithful` | `(ZFSet.{u} ⊨ E598_sentence) ↔ Erdos598Statement.{u}` |
| `Erdos598.I1_sentence_faithful` | `(ZFSet.{u} ⊨ I1_sentence) ↔ ExistsI1.{u}` |
| `Erdos598.Model.models_E598_iff` | `[M ⊨ ZFC] → ((M ⊨ E598_sentence) ↔ E598M M)` |
| `Erdos598.erdos598_consistent_pos` | `Consistent ZFC → Consistent (insert E598_sentence ZFC)` |
| `Erdos598.erdos598_not_refutable` | `¬ (ZFC ⊨ᵇ ∼ E598_sentence)` |
| `Erdos598.erdos598_consistent_neg` | `Consistent (insert I1_sentence ZFC) → Consistent (insert (∼ E598_sentence) ZFC)` |
| `Erdos598.erdos598_not_provable` | `Consistent (insert I1_sentence ZFC) → ¬ (ZFC ⊨ᵇ E598_sentence)` |
| `Erdos598.erdos598_relative_consistency` | `Consistent (insert I1_sentence ZFC) → Consistent (insert E598_sentence ZFC) ∧ Consistent (insert (∼ E598_sentence) ZFC)` |
| `Erdos598.erdos598_independent` | `Consistent (insert I1_sentence ZFC) → ¬ (ZFC ⊨ᵇ E598_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E598_sentence)` |

Every theorem depends solely on the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`. No custom axioms are declared; the large-cardinal hypothesis `Consistent (insert I1_sentence ZFC)` is carried explicitly as a theorem parameter.

## Architecture (28 Lean Files, 30,492 LOC)

- **Object-Level Combinatorics** (`Erdos598/Combinatorics.lean`):
  - Exact statement `Erdos598Statement` (matching `FormalConjectures/ErdosProblems/598.lean`), equivalence with countably infinite subsets `[m]^{ℵ₀}` (`erdos598_iff_countablyInfinite`), and equivalence with the negative square-bracket partition relation (`erdos598_iff_not_squareBracket`).
- **First-Order Syntax & Faithfulness** (`Erdos598/Syntax.lean`, `Erdos598/Faithfulness.lean`):
  - First-order language $L_{\text{ZFC}}$ (`{∈}`), full `ZFC` axiom schema, `E598_sentence`, and `I1_sentence`.
  - Proof that `ZFSet.{u} ⊨ ZFC` (`ZFC_consistent`), exact faithfulness of `E598_sentence` against `Erdos598Statement`, and exact faithfulness of `I1_sentence` against `ExistsI1`.
- **Internal Set Theory Infrastructure** (`Erdos598/Model/*.lean`):
  - Definability combinators, ordinals, transfinite recursion, Mostowski collapse, cardinal arithmetic, Hessenberg's theorem, and the internal formulation `E598M` (`models_E598_iff`).
- **Direction 1: Constructible Universe $L^M \models \mathrm{ZFC} + \mathrm{E598}$** (`Erdos598/Constructible/*.lean`):
  - Internal Gödel operations, $\operatorname{Def}(X)$, constructible hierarchy $L_\alpha^M$, $\Delta_0$-absoluteness, canonical well-ordering of $L^M$, Condensation Lemma, and tail-splitting coloring (`LModel_models_E598`, `erdos598_consistent_pos`, `erdos598_not_refutable`).
- **Forcing Engine & Cardinal Preservation** (`Erdos598/Forcing/*.lean`):
  - Internal forcing preorders, Rasiowa–Sikorski generic filters, $\mathbb{P}$-names, forcing relation, Truth and Definability Lemmas, `forcingExt_models_ZFC`, $\kappa$-cc covering & cardinal preservation, and $\kappa$-closure sequence/subset preservation.
- **Direction 2: Rank-into-Rank $I_1$ & Levy Collapse** (`Erdos598/I1/I1Model.lean`, `Erdos598/Levy/Collapse.lean`, `Erdos598/Levy/NegConsistency.lean`):
  - Unpacking `I1_sentence` into an elementary embedding $j : V_{\lambda+1} \to V_{\lambda+1}$, strong inaccessibility of $\kappa_0 = \operatorname{crit}(j)$, and the Bounded-Range Partition Theorem (`bounded_range_partition`).
  - Internal Levy collapse $\mathrm{Col}(\omega_1, < \kappa_0)$: $\omega_1$-closure (`levyCollPoset_isKappaClosed`), $\kappa_0$-cc (`levyCollPoset_isKappaCC`), and generic collapse surjections (`levyCollPoset_collapses`).
  - Negative relative consistency and independence (`levyExt_kappa598M_eq`, `levyExt_models_not_E598`, `erdos598_consistent_neg`, `erdos598_not_provable`, `erdos598_independent`).
- **Assembly & Audit** (`Erdos598/Main.lean`, `Erdos598.lean`, `StatementAudit.lean`):
  - Top-level re-exports and zero-wrapper statement and kernel-axiom audit.

## Build & Verification

```bash
lake exe cache get
lake --wfail build
lake env lean StatementAudit.lean
lake env leanchecker --fresh Erdos598
lake env leanchecker --fresh StatementAudit
```

## Contact

Chucheng Xiang `<xcc2020@mail.ustc.edu.cn>`

## License

Released under the [MIT License](LICENSE).
