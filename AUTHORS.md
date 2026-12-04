# Authorship, Provenance, and Attribution

## Lean 4 Formalization Author

- **Name**: Chucheng Xiang
- **GitHub Account**: [`@xccElephant`](https://github.com/xccElephant)
- **Repository & Branch**: [`https://github.com/xccElephant/justin-sun-prize-lean`](https://github.com/xccElephant/justin-sun-prize-lean), standalone orphan branch `jsp-000358-lean`
- **Claimed Contribution Role**: **Lean 4 Formalization Author** (first complete, clean-room, standalone, zero-`sorry`, zero-custom-axiom Lean 4 formalization of the full Khalfalah–Szemerédi polynomial theorem and Erdős Problem #439 / `JSP-000358`).
- **Toolchain & Dependencies**:
  - Lean 4: `leanprover/lean4:v4.33.1`
  - Mathlib4: `0df444a360eaa60ab8c11dca51a86af692955474` (`v4.33.1`)

## Mathematical Attribution (Prior Informal Results)

No mathematical-solver priority is claimed over the prior informal mathematical results credited below:

1. **Original Problem (`[Er80c]`, `[ESS89]`)**:
   - **Authors**: Paul Erdős, Klaus Friedrich Roth, András Sárközy, and Vera T. Sós (1977–1989).
   - **Source**: P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980), 89–115; P. Erdős, A. Sárközy, and V. T. Sós, *On a conjecture of Roth and some related problems I*, Irregularities of Partitions (1989), 47–59 (`erdosproblems.com/439`; `JSP-000358`).
2. **Full Polynomial Theorem (`[KhSz06]`)**:
   - **Authors**: Ayman Khalfalah and Endre Szemerédi (2006).
   - **Source**: A. Khalfalah and E. Szemerédi, *On the number of monochromatic solutions of $x + y = z^2$*, Combinatorics, Probability and Computing 15 (2006), 213–227.
3. **Regularity-Free Fourier / Circle-Method Exposition**:
   - **Authors**: Hongze Li and Hao Pan (2007/2008), building on Weyl differencing and the Hardy–Littlewood circle method.

## Clean-Room Formalization

This repository is a 100% standalone, clean-room Lean 4 formalization depending solely on Mathlib 4 (`v4.33.1`), with zero code reused or adapted from `plby/lean-proofs` or any other third-party formalization repository.

## AI Disclosure

AI coding and formal-verification assistance was used in drafting proof scripts, documentation, and verification checks. All Lean proofs are machine-checked end-to-end by the Lean 4.33.1 kernel and `leanchecker --fresh` with zero `sorry`, zero `admit`, zero `native_decide`, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
