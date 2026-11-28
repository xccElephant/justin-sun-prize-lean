# Formal Proofs for Erdős Problems #1085, #891, and #831

Palomar-ready Lean 4 (`v4.35.0-rc2` / Mathlib) formalizations of three solved variants from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

| Problem | Theorem | Challenge Module | Solution Module | Palomar Config |
| :--- | :--- | :--- | :--- | :--- |
| **Erdős #1085** | `Erdos1085.erdos_1085.variants.upper_d4_erdos` | `Challenge.Erdos1085` | `Solution.Erdos1085` | `palomar/erdos1085/comparator.json` |
| **Erdős #891** | `Erdos891.erdos_891.variants.weisenberg` | `Challenge.Erdos891` | `Solution.Erdos891` | `palomar/erdos891/comparator.json` |
| **Erdős #831** | `Erdos831.erdos_831.variants.szekeres` | `Challenge.Erdos831` | `Solution.Erdos831` | `palomar/erdos831/comparator.json` |

## Verification

Every regular `.lean` file uses Lean 4's `module` system, every `Challenge.*` module imports
strictly from Mathlib, and every proved theorem uses zero `sorry`, zero `admit`, zero
`native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env lean Audit/Axioms.lean
```

## Palomar Registry Submission

Submit each problem at <https://submit.palomar-registry.org/> using the pinned 40-character
commit SHA and the corresponding `comparator.json` and `formalization.yaml` paths under
`palomar/erdos1085/`, `palomar/erdos891/`, and `palomar/erdos831/`.
