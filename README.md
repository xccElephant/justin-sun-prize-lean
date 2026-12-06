# ZFC Independence of Erdős Problem #474 in Lean 4

This repository contains a standalone, axiom-free Lean 4 formalization of the **ZFC independence of Erdős Problem #474** (Erdős 1954; Erdős–Hajnal–Rado 1965; Shelah 1988 `[Sh88]` / `Sh:276` §2):

> Does there exist a 3-coloring of the unordered pairs of real numbers $[\mathbb{R}]^2 \to \{0, 1, 2\}$ such that every uncountable subset $A \subseteq \mathbb{R}$ realizes all 3 colors? In partition calculus notation:
> $$2^{\aleph_0} \not\to [\aleph_1]^2_3.$$

## Main Results

All flagship theorems are exposed in `Erdos474` / `Erdos474.L_ZFC`, re-exported under `JSP000386` (`Erdos474/Main.lean`), and type- and axiom-audited 1-to-1 in `StatementAudit.lean`:

1. **Object-Level Combinatorics & Faithfulness** (`Erdos474/Combinatorics.lean`, `Erdos474/Syntax.lean`, `Erdos474/Faithfulness.lean`):
   - `Erdos474.erdos474_iff_not_squareBracket` (`JSP000386.erdos474_iff_not_squareBracket`):
     $$\texttt{Erdos474Statement} \iff \neg\,\texttt{SquareBracket}\,(2^{\aleph_0})\,(\aleph_1)\,3\,2.$$
   - `Erdos474.ch_implies_erdos474` (`JSP000386.ch_implies_erdos474`): $\mathrm{CH} \implies 2^{\aleph_0} \not\to [\aleph_1]^2_3$ (Erdős 1954 / `[EHR65]` Theorem 17).
   - `Erdos474.L_ZFC.ZFC_consistent` (`JSP000386.ZFC_consistent`): unconditional consistency of `ZFC` witnessed by `ZFSet`.
   - `Erdos474.L_ZFC.erdos474_sentence_faithful` (`JSP000386.erdos474_sentence_faithful`): $(\texttt{ZFSet} \models \texttt{E474\_sentence}) \iff \texttt{Erdos474Statement}$.
   - `Erdos474.L_ZFC.MC_sentence_faithful` (`JSP000386.MC_sentence_faithful`): $(\texttt{ZFSet} \models \texttt{MC\_sentence}) \iff \texttt{ExistsMeasurableCardinal}$.

2. **Direction 1 — Positive Relative Consistency & Unrefutability** (`Erdos474/Constructible/`):
   - Via Gödel's constructible universe $L^M$, Condensation, Lévy reflection, and Mostowski collapse, `LModel M ⊨ ZFC + CH + E474_sentence`.
   - `Erdos474.erdos474_consistent_pos` (`JSP000386.con_zfc_implies_con_zfc_plus_erdos474`): `Consistent ZFC → Consistent (insert E474_sentence ZFC)`.
   - `Erdos474.erdos474_not_refutable` (`JSP000386.not_provable_not_erdos474`): `¬ (ZFC ⊨ᵇ ∼ E474_sentence)`.

3. **Direction 2 — Negative Relative Consistency & Unprovability** (`Erdos474/Forcing/`, `Erdos474/Shelah88/`):
   - Following Shelah (1988) `[Sh88]` (*Was Sierpiński right? I*, Israel J. Math. 62, §2), starting from a countable model $M \models \mathrm{ZFC} + \text{``}\kappa\text{ is measurable''}$, we force with a two-step iteration $M \to M_1 = M[H] \to M_2 = M_1[G]$:
     - Step 1 (`PrelimDef`, `PrelimForcing`, `PrelimExt`) uses a $\kappa$-closed preliminary forcing $\mathbb{R}$ adding a length-$\kappa$ clean Shelah iteration $\bar{Q}_\kappa$ with $\kappa$ Cohen coordinates and catching every coloring specification at a square-bracket stage $\delta < \kappa$ (`Indiscernibles*`, `Claim27`, `Claim26Alg`, `Claim26`, `CatchColor`).
     - Step 2 (`Iterand`, `CombinatoricsM`, `CCC`, `Fact25`, `Fact25Main`, `NegConsistency`) forces with the $\omega_1$-cc top poset $P_\kappa$ of $\bar{Q}_\kappa$ (`shelahIter_ccc`), obtaining $2^{\aleph_0} \ge \kappa$ and $2^{\aleph_0} \to [\aleph_1]^2_{3,2}$ in $M_2$.
   - `Erdos474.erdos474_consistent_neg` (`JSP000386.con_zfc_mc_implies_con_zfc_plus_not_erdos474`): `Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC)`.
   - `Erdos474.erdos474_not_provable` (`JSP000386.not_provable_erdos474_of_con_mc`): `Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence)`.

4. **Combined Independence** (`Erdos474/Main.lean`):
   - `Erdos474.erdos474_independent` (`JSP000386.erdos474_independent_of_zfc_of_con_mc`): `Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E474_sentence)`.

## Verification

Requires Lean 4 `v4.36.0` (specified in `lean-toolchain`) and Mathlib `v4.36.0`.

```bash
lake exe cache get
lake --wfail build
lake env lean StatementAudit.lean
lake env leanchecker --fresh Erdos474
lake env leanchecker --fresh StatementAudit
```

Every theorem depends solely on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom `axiom`, and zero `native_decide`.

## License

MIT License. Copyright (c) 2026 Chucheng Xiang.
