# Lean 4 Proofs of Erdős Problems #162 and #1087 (`formal-conjectures` / Palomar)

This repository packages two self-contained, unconditional Lean 4 + Mathlib formalizations of research bounds from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (revision `f606af160664c5a10952e9a957b100a1cd45bbeb`), structured for verification and registration on the [Palomar Mathematical Formalization Registry](https://palomar-registry.org/).

## Packages

| Package | Upstream Statement (`formal-conjectures`) | Selected Theorems | Kernel Replay |
|---|---|---|---|
| [`FCPalomar/Erdos162`](FCPalomar/Erdos162/README.md) | `FormalConjectures/ErdosProblems/162.lean` | `Erdos162.erdos_162.variants.bounds` | Lean + NanoDa + `con-ron` |
| [`FCPalomar/Erdos1087`](FCPalomar/Erdos1087/README.md) | `FormalConjectures/ErdosProblems/1087.lean` | `Erdos1087.erdos_1087.variants.lower`, `Erdos1087.erdos_1087.variants.upper` | Lean + NanoDa + `con-ron` |

## Toolchain & Trust Profile

- **Lean toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib revision**: `56a005855ea17e0b0958f73ec801ae140b0a1679` (`v4.35.0`)
- **Permitted axioms**: `propext`, `Classical.choice`, `Quot.sound` only (`0` `sorry`, `0` `admit`, `0` `native_decide` / `Lean.ofReduceBool`)
- **Challenge imports**: Mathlib only (`Challenge.lean` copies target definitions and theorem statements verbatim from `google-deepmind/formal-conjectures`, omitting only `FormalConjecturesUtil` metadata attributes)

## Local Build & Verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake --wfail build FCPalomar.Erdos162.Solution FCPalomar.Erdos1087.Solution
./scripts/verify-comparator.sh
```

## Author & License

Formalized in Lean 4 by Chucheng Xiang, with AI assistance directed and audited by the author; mathematical results are credited to Paul Erdős, Joel Spencer, and George Purdy as cited in each package's `formalization.yaml`. Licensed under Apache License 2.0 (`LICENSE`).
