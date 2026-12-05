# Erdős Problem #623 — ZFC Independence in Lean 4

A complete, self-contained Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization of the ZFC independence of **Erdős Problem #623** (also known as the free-subset / set-mapping property on $\aleph_\omega$):

> Let $X$ be a set of cardinality $\aleph_\omega$, and let $f : [X]^{<\omega} \to X$ map every finite subset of $X$ to an element of $X$. Must there exist an infinite subset $Y \subseteq X$ that is *free* for $f$, i.e., $f(A) \notin Y \setminus A$ for every finite $A \subseteq Y$?

Following Koepke (1984), Komjáth (1988), and Lee (2024), this repository proves:

1. **Object-Level Combinatorial Equivalences** (`Erdos623/Combinatorics.lean`):
   - `erdos623_iff_FS1`: `Erdos623Statement ↔ FS (ℵ_ ω) 1 ℵ₀`
   - `FS1_iff_FSOmega`: `FS κ 1 ℵ₀ ↔ FS κ ℵ₀ ℵ₀` (for infinite `κ`)
   - `FS_iff_Fr` & `erdos623_iff_FrOmega`: equivalence with the free-subset property for countable-language algebras `Fr (ℵ_ ω) ℵ₀ ℵ₀`
   - `kuratowski_counterexample` & `not_FS1_aleph_nat`: negative result at every $\aleph_n$ ($n < \omega$)
   - `starProperty_implies_erdos623`: Koepke's partition property `(*)` implies Erdős #623

2. **First-Order `L_ZFC` Formalization & Faithfulness** (`Erdos623/Syntax.lean`, `Erdos623/Faithfulness.lean`):
   - Concrete first-order sentences `ZFC`, `E623_sentence`, and `MC_sentence` in `L_ZFC`
   - `erdos623_sentence_faithful`: `(ZFSet.{0} ⊨ E623_sentence) ↔ Erdos623Statement.{0}`
   - `MC_sentence_faithful`: `(ZFSet.{0} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{0}`

3. **Direction 1 — Unprovability from `ZFC` via Gödel's `L`** (`Erdos623/Constructible/*.lean`):
   - Full internal construction of Gödel's constructible universe `L^M`, definable power set, canonical well-ordering, Lévy Reflection, `LModel_models_ZFC`, and `condensation_L`
   - `LModel_not_models_E623` (Koepke 1984, Theorem 2.1): `¬ (LModel M ⊨ E623_sentence)`
   - `erdos623_consistent_neg`: `Consistent ZFC → Consistent (insert (∼ E623_sentence) ZFC)`
   - `erdos623_not_provable`: `¬ (ZFC ⊨ᵇ E623_sentence)`

4. **Direction 2 — Unrefutability from `ZFC` via Prikry + Levy Collapse Forcing** (`Erdos623/Forcing/*.lean`, `Erdos623/Prikry/*.lean`, `Erdos623/Collapse/*.lean`):
   - Full internal Kunen forcing engine (`Forcing/*`), cardinal preservation (`κ`-c.c., `κ`-closed, Easton/product lemmas)
   - Normal ultrafilters, Rowbottom partition theorem, and Prikry forcing (`Prikry/*`)
   - Levy collapse product on the Prikry sequence (`Collapse/LevyProduct.lean`), No-Tail Lemma (`Collapse/KoepkeHomog.lean`), ground-model backward recursion (`Collapse/GroundRecursion*.lean`), forcing homogeneity (`Collapse/HomogModel.lean`), Prikry–Levy ground-witness transfer (`Collapse/PrikryBridge.lean`, `LevyBase.lean`, `PrikryWitness.lean`, `PrikryDense.lean`), and final consistency (`Collapse/PosConsistency.lean`)
   - `erdos623_consistent_pos`: `Consistent (insert MC_sentence ZFC) → Consistent (insert E623_sentence ZFC)`
   - `erdos623_not_refutable`: `Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ ∼ E623_sentence)`

5. **Combined Independence Theorem** (`Erdos623/Main.lean`):
   - `erdos623_independent` (also aliased as `JSP000504.erdos623_independent`):
     ```lean
     theorem erdos623_independent :
         Consistent (insert MC_sentence ZFC) →
           ¬ (ZFC ⊨ᵇ E623_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E623_sentence)
     ```

## Verification

Build the entire project with warnings treated as errors and run the independent statement & dependency audit:

```bash
lake --wfail build
lake env lean StatementAudit.lean
```

All public theorems depend strictly on Lean's three standard foundations `[propext, Classical.choice, Quot.sound]`.

## License

MIT License — see `LICENSE`.
