/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# First-Order Syntax of ZFC, Measurable Cardinals, and Erdős Problem #474

This module defines the first-order language of set theory `L_ZFC`, a composable
de Bruijn formula library with verified realization lemmas, the standard axiom set `ZFC`,
the measurable cardinal sentence `MC_sentence`, and the exact first-order sentence
`E474_sentence` corresponding to Erdős Problem #474 (`JSP-000386`).

It also provides the satisfiability/consistency interface (`Consistent`) and the
Downward Löwenheim–Skolem theorem producing countable models of any consistent
extension of `ZFC`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped Cardinal FirstOrder

namespace Erdos474

/-! ### 1. The First-Order Language of Set Theory -/

/-- The language of set theory `L_ZFC`: no function symbols and one binary membership relation. -/
def L_ZFC : Language.{0, 0} where
  Functions := fun _ => PEmpty
  Relations := fun
    | 2 => PUnit
    | _ => PEmpty

namespace L_ZFC

/-- The binary membership relation symbol `∈`. -/
def memRel : L_ZFC.Relations 2 := PUnit.unit

/-- Shorthand for membership in an `L_ZFC`-structure. -/
def Mem {M : Type*} [L_ZFC.Structure M] (x y : M) : Prop :=
  Structure.RelMap memRel ![x, y]

scoped infix:50 " ∈ₘ " => Mem

/-- Bounded variable term `v i` in context `Fin n`. -/
abbrev bvar {n : ℕ} (i : Fin n) : L_ZFC.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Atomic membership formula `v i ∈ v j`. -/
def memF {n : ℕ} (i j : Fin n) : L_ZFC.BoundedFormula Empty n :=
  memRel.boundedFormula₂ (bvar i) (bvar j)

/-- Atomic equality formula `v i = v j`. -/
def eqF {n : ℕ} (i j : Fin n) : L_ZFC.BoundedFormula Empty n :=
  (bvar i).bdEqual (bvar j)

/-- Bounded universal quantifier `∀ x ∈ v i, φ` where `x` is bound at `Fin.last n`. -/
def ballF {n : ℕ} (i : Fin n) (φ : L_ZFC.BoundedFormula Empty (n + 1)) :
    L_ZFC.BoundedFormula Empty n :=
  ∀' ((memF (Fin.last n) i.castSucc) ⟹ φ)

/-- Bounded existential quantifier `∃ x ∈ v i, φ` where `x` is bound at `Fin.last n`. -/
def bexF {n : ℕ} (i : Fin n) (φ : L_ZFC.BoundedFormula Empty (n + 1)) :
    L_ZFC.BoundedFormula Empty n :=
  ∃' ((memF (Fin.last n) i.castSucc) ⊓ φ)

/-- Embed a formula `φ : L_ZFC.Formula (Fin m)` into context `Fin k` along `g : Fin m → Fin k`. -/
def substVars {m k : ℕ} (g : Fin m → Fin k) (φ : L_ZFC.Formula (Fin m)) :
    L_ZFC.BoundedFormula Empty k :=
  (BoundedFormula.relabel (fun i => (Sum.inr (g i) : Empty ⊕ Fin k)) φ).castLE (by omega)

/-- Convenience index for the last bound variable in `Fin (n + 1)`. -/
abbrev z0 {n : ℕ} : Fin (n + 1) := Fin.last n

/-- Convenience index for the second-to-last bound variable in `Fin (n + 2)`. -/
abbrev z1 {n : ℕ} : Fin (n + 2) := (Fin.last n).castSucc

/-- Convenience index for the third-to-last bound variable in `Fin (n + 3)`. -/
abbrev z2 {n : ℕ} : Fin (n + 3) := ((Fin.last n).castSucc).castSucc

/-- Convenience index for the fourth-to-last bound variable in `Fin (n + 4)`. -/
abbrev z3 {n : ℕ} : Fin (n + 4) := (((Fin.last n).castSucc).castSucc).castSucc

/-- Convenience index for the fifth-to-last bound variable in `Fin (n + 5)`. -/
abbrev z4 {n : ℕ} : Fin (n + 5) := ((((Fin.last n).castSucc).castSucc).castSucc).castSucc

/-- Convenience index for the sixth-to-last bound variable in `Fin (n + 6)`. -/
abbrev z5 {n : ℕ} : Fin (n + 6) := z4.castSucc

/-- Convenience index for the seventh-to-last bound variable in `Fin (n + 7)`. -/
abbrev z6 {n : ℕ} : Fin (n + 7) := z5.castSucc

/-! ### 2. Realization Lemmas for Core Combinators -/

section RealizeCore

variable {M : Type*} [L_ZFC.Structure M] {v : Empty → M}

@[simp]
lemma realize_memF {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (memF i j).Realize v xs ↔ xs i ∈ₘ xs j := by
  simp [memF, bvar, Mem]

@[simp]
lemma realize_eqF {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (eqF i j).Realize v xs ↔ xs i = xs j := by
  simp [eqF, bvar]

@[simp]
lemma realize_ballF {n : ℕ} (i : Fin n) (φ : L_ZFC.BoundedFormula Empty (n + 1)) (xs : Fin n → M) :
    (ballF i φ).Realize v xs ↔ ∀ a : M, a ∈ₘ xs i → φ.Realize v (Fin.snoc xs a) := by
  simp [ballF]

@[simp]
lemma realize_bexF {n : ℕ} (i : Fin n) (φ : L_ZFC.BoundedFormula Empty (n + 1)) (xs : Fin n → M) :
    (bexF i φ).Realize v xs ↔ ∃ a : M, a ∈ₘ xs i ∧ φ.Realize v (Fin.snoc xs a) := by
  simp [bexF]

@[simp]
lemma realize_substVars {m k : ℕ} (g : Fin m → Fin k) (φ : L_ZFC.Formula (Fin m))
    (xs : Fin k → M) :
    (substVars g φ).Realize v xs ↔ φ.Realize (xs ∘ g) := by
  unfold substVars
  rw [BoundedFormula.realize_castLE_of_eq (by omega)]
  rw [BoundedFormula.realize_relabel]
  simp only [Formula.Realize]
  apply Iff.of_eq
  congr 1
  · funext i; exact Fin.elim0 i

end RealizeCore

/-! ### 3. Set-Theoretic Predicates in `L_ZFC` -/

/-- `v i ⊆ v j`: `∀ z ∈ v i, z ∈ v j`. -/
def subF {n : ℕ} (i j : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ballF i (memF z0 j.castSucc)

/-- `v i = ∅`: `∀ z, z ∉ v i`. -/
def emptyF {n : ℕ} (i : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' (∼ (memF z0 i.castSucc))

/-- `v p = {v a, v b}`: `∀ z, z ∈ v p ↔ z = v a ∨ z = v b`. -/
def pairF {n : ℕ} (p a b : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' ((memF z0 p.castSucc) ⇔ (eqF z0 a.castSucc ⊔ eqF z0 b.castSucc))

/-- `v s = {v a}`: `∀ z, z ∈ v s ↔ z = v a`. -/
def singF {n : ℕ} (s a : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' ((memF z0 s.castSucc) ⇔ eqF z0 a.castSucc)

/-- `v p = ⟨v a, v b⟩` (Kuratowski ordered pair `{{a}, {a, b}}`). -/
def opairF {n : ℕ} (p a b : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∃' (∃' (singF z1 a.castSucc.castSucc ⊓
          pairF z0 a.castSucc.castSucc b.castSucc.castSucc ⊓
          pairF p.castSucc.castSucc z1 z0))

/-- `⟨v a, v b⟩ ∈ v r`. -/
def memOpairF {n : ℕ} (r a b : Fin n) : L_ZFC.BoundedFormula Empty n :=
  bexF r (opairF z0 a.castSucc b.castSucc)

/-- `v f` is a function from `v X` to `v Y`. -/
def isFuncF {n : ℕ} (f X Y : Fin n) : L_ZFC.BoundedFormula Empty n :=
  (ballF f (bexF X.castSucc (bexF Y.castSucc.castSucc (opairF z2 z1 z0)))) ⊓
  (ballF X (bexF Y.castSucc
    (memOpairF f.castSucc.castSucc z1 z0 ⊓
     ∀' (memOpairF f.castSucc.castSucc.castSucc z2 z0 ⟹ eqF z0 z1))))

/-- `v f` is an injection from `v X` to `v Y`. -/
def isInjF {n : ℕ} (f X Y : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isFuncF f X Y ⊓
  ballF X (ballF X.castSucc (ballF Y.castSucc.castSucc
    ((memOpairF f.castSucc.castSucc.castSucc z2 z0 ⊓
      memOpairF f.castSucc.castSucc.castSucc z1 z0) ⟹ eqF z2 z1)))

/-- `v f` is a bijection from `v X` to `v Y`. -/
def isBijF {n : ℕ} (f X Y : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isInjF f X Y ⊓
  ballF Y (bexF X.castSucc (memOpairF f.castSucc.castSucc z0 z1))

/-- `|v X| ≤ |v Y|`: there exists an injection `f : X → Y`. -/
def cardLeF {n : ℕ} (X Y : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∃' (isInjF z0 X.castSucc Y.castSucc)

/-- `|v X| = |v Y|`: there exists a bijection `f : X → Y`. -/
def cardEqF {n : ℕ} (X Y : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∃' (isBijF z0 X.castSucc Y.castSucc)

/-- `|v X| < |v Y|`: `|X| ≤ |Y|` and `|X| ≠ |Y|`. -/
def cardLtF {n : ℕ} (X Y : Fin n) : L_ZFC.BoundedFormula Empty n :=
  cardLeF X Y ⊓ ∼ (cardEqF X Y)

/-- `v x` is transitive: `∀ y ∈ x, y ⊆ x`. -/
def isTransitiveF {n : ℕ} (x : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ballF x (subF z0 x.castSucc)

/-- `v x` is a von Neumann ordinal (transitive and strictly linearly ordered by `∈`;
well-foundedness follows from Foundation in `ZFC`). -/
def isOrdinalF {n : ℕ} (x : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isTransitiveF x ⊓
  ballF x (∼ (memF z0 z0)) ⊓
  ballF x (ballF x.castSucc (ballF x.castSucc.castSucc
    ((memF z2 z1 ⊓ memF z1 z0) ⟹ memF z2 z0))) ⊓
  ballF x (ballF x.castSucc (memF z1 z0 ⊔ eqF z1 z0 ⊔ memF z0 z1))

/-- `v s = v a ∪ {v a}` (ordinal successor). -/
def isSuccOrdF {n : ℕ} (s a : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' ((memF z0 s.castSucc) ⇔ (memF z0 a.castSucc ⊔ eqF z0 a.castSucc))

/-- `v x` is a limit ordinal: ordinal, nonempty, and closed under strict upper bounds. -/
def isLimitOrdF {n : ℕ} (x : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isOrdinalF x ⊓
  (∃' (memF z0 x.castSucc)) ⊓
  ballF x (bexF x.castSucc (memF z1 z0))

/-- `v w` is `ω`: the least limit ordinal. -/
def isOmegaF {n : ℕ} (w : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isLimitOrdF w ⊓ ballF w (∼ (isLimitOrdF z0))

/-- `v A` is finite: equinumerous with some `k ∈ ω`. -/
def isFiniteF {n : ℕ} (A : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∃' (isOmegaF z0 ⊓ bexF z0 (cardEqF A.castSucc.castSucc z0))

/-- `v Y` is infinite. -/
def isInfiniteF {n : ℕ} (Y : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∼ (isFiniteF Y)

/-- `v k` is a cardinal (initial ordinal). -/
def isCardinalF {n : ℕ} (k : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isOrdinalF k ⊓ ballF k (∼ (cardEqF z0 k.castSucc))

/-- `v k` is an infinite cardinal (`ω ⊆ k`). -/
def isInfCardinalF {n : ℕ} (k : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isCardinalF k ⊓ ∃' (isOmegaF z0 ⊓ subF z0 k.castSucc)

/-- `v s = (v k)⁺` (cardinal successor). -/
def isSuccCardF {n : ℕ} (s k : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isCardinalF s ⊓ isCardinalF k ⊓ memF k s ⊓
  ballF s (isCardinalF z0 ⟹ subF z0 k.castSucc)

/-- `v k = ℵ_ω`: `k` is an ordinal and the union of a sequence `seq : ω → k` starting at
`seq(0) = ω` and taking cardinal successors `seq(m + 1) = (seq m)⁺`. -/
def isAlephOmegaF {n : ℕ} (k : Fin n) : L_ZFC.BoundedFormula Empty n :=
  isOrdinalF k ⊓
  ∃' (isOmegaF z0 ⊓
    ∃' (isFuncF z0 z1 k.castSucc.castSucc ⊓
      (∃' (emptyF z0 ⊓ memOpairF z1 z0 z2)) ⊓
      ballF z1 (∀' (isSuccOrdF z0 z1 ⟹
        ∀' (memOpairF z3 z2 z0 ⟹
          ∀' (memOpairF z4 z2 z0 ⟹ isSuccCardF z0 z1)))) ⊓
      ∀' ((memF z0 k.castSucc.castSucc.castSucc) ⇔
        bexF z2 (∃' (memOpairF z3 z1 z0 ⊓ memF z2 z0)))))

/-- `v P = [v X]^{<ω}` (set of all finite subsets of `X`). -/
def isFinSubF {n : ℕ} (P X : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' ((memF z0 P.castSucc) ⇔ (subF z0 X.castSucc ⊓ isFiniteF z0))

/-! ### 4. Standard ZFC Axioms, Measurable Cardinal Sentence, and Erdős #623 Sentence -/

/-- Axiom of Extensionality: sets with the same elements are equal. -/
def axExt : L_ZFC.Sentence :=
  ∀' (∀' ((subF z1 z0 ⊓ subF z0 z1) ⟹ eqF z1 z0))

/-- Axiom of Empty Set. -/
def axEmpty : L_ZFC.Sentence :=
  ∃' (emptyF z0)

/-- Axiom of Pairing. -/
def axPair : L_ZFC.Sentence :=
  ∀' (∀' (∃' (pairF z0 z2 z1)))

/-- Axiom of Union. -/
def axUnion : L_ZFC.Sentence :=
  ∀' (∃' (∀' ((memF z0 z1) ⇔ bexF z2 (memF z1 z0))))

/-- Axiom of Power Set. -/
def axPower : L_ZFC.Sentence :=
  ∀' (∃' (∀' ((memF z0 z1) ⇔ subF z0 z2)))

/-- Axiom of Infinity. -/
def axInf : L_ZFC.Sentence :=
  ∃' ((∃' (emptyF z0 ⊓ memF z0 z1)) ⊓
      ballF z0 (∃' (isSuccOrdF z0 z1 ⊓ memF z0 z2)))

/-- Axiom of Foundation (Regularity). -/
def axReg : L_ZFC.Sentence :=
  ∀' ((∃' (memF z0 z1)) ⟹ bexF z0 (∀' (memF z0 z1 ⟹ ∼ (memF z0 z2))))

/-- Axiom Schema of Separation for a formula `φ` with `n` parameters and 1 element variable. -/
def axSep (n : ℕ) (φ : L_ZFC.Formula (Fin (n + 1))) : L_ZFC.Sentence :=
  BoundedFormula.alls (n := n) <|
    ∀' (∃' (∀' ((memF z0 z1) ⇔
      (memF z0 z2 ⊓
        substVars (fun i : Fin (n + 1) =>
          if h : i.1 < n then ⟨i.1, by omega⟩ else ⟨n + 2, by omega⟩) φ))))

/-- Axiom Schema of Replacement for a formula `φ` with `n` parameters and 2 variables `(x, y)`. -/
def axRep (n : ℕ) (φ : L_ZFC.Formula (Fin (n + 2))) : L_ZFC.Sentence :=
  let φ_xy : L_ZFC.BoundedFormula Empty (n + 4) :=
    substVars (fun i : Fin (n + 2) =>
      if h : i.1 < n then ⟨i.1, by omega⟩
      else if h2 : i.1 = n then ⟨n + 1, by omega⟩
      else ⟨n + 2, by omega⟩) φ
  let φ_xz : L_ZFC.BoundedFormula Empty (n + 4) :=
    substVars (fun i : Fin (n + 2) =>
      if h : i.1 < n then ⟨i.1, by omega⟩
      else if h2 : i.1 = n then ⟨n + 1, by omega⟩
      else ⟨n + 3, by omega⟩) φ
  let φ_xy_in_B : L_ZFC.BoundedFormula Empty (n + 4) :=
    substVars (fun i : Fin (n + 2) =>
      if h : i.1 < n then ⟨i.1, by omega⟩
      else if h2 : i.1 = n then ⟨n + 3, by omega⟩
      else ⟨n + 2, by omega⟩) φ
  BoundedFormula.alls (n := n) <|
    ∀' (
      (ballF z0 (∀' (∀' ((φ_xy ⊓ φ_xz) ⟹ eqF z1 z0)))) ⟹
      ∃' (∀' ((memF z0 z1) ⇔ bexF z2 φ_xy_in_B)))

/-- Axiom of Choice (Zermelo choice function for every family of nonempty sets). -/
def axChoice : L_ZFC.Sentence :=
  ∀' (
    (ballF z0 (∃' (memF z0 z1))) ⟹
    ∃' (ballF z1 (∃' (memF z0 z1 ⊓ memOpairF z2 z1 z0)) ⊓
        ballF z0 (bexF z2 (bexF z0 (opairF z2 z1 z0))) ⊓
        ballF z1 (∀' (∀' ((memOpairF z3 z2 z1 ⊓ memOpairF z3 z2 z0) ⟹ eqF z1 z0)))))

/-- The first-order theory `ZFC` in `L_ZFC`. -/
def ZFC : L_ZFC.Theory :=
  {axExt, axEmpty, axPair, axUnion, axPower, axInf, axReg, axChoice} ∪
  {ψ | ∃ n φ, ψ = axSep n φ} ∪
  {ψ | ∃ n φ, ψ = axRep n φ}

/-- First-order sentence `MC_sentence`: there exists an uncountable cardinal `κ` admitting a
`κ`-complete nonprincipal ultrafilter `U` on `𝒫(κ)`. -/
def MC_sentence : L_ZFC.Sentence :=
  ∃' (isInfCardinalF z0 ⊓
      (∃' (isOmegaF z0 ⊓ memF z0 z1)) ⊓
      ∃' (
        ballF z0 (subF z0 z2) ⊓
        (∀' (emptyF z0 ⟹ ∼ (memF z0 z1))) ⊓
        memF z1 z0 ⊓
        ballF z0 (∀' ((subF z0 z3 ⊓ subF z1 z0) ⟹ memF z0 z2)) ⊓
        ∀' (subF z0 z2 ⟹
          (memF z0 z1 ⊔
           ∃' ((∀' ((memF z0 z1) ⇔ (memF z0 z4 ⊓ ∼ (memF z0 z2)))) ⊓ memF z0 z2))) ⊓
        ballF z1 (∀' (singF z0 z1 ⟹ ∼ (memF z0 z2))) ⊓
        ∀' ((subF z0 z1 ⊓ cardLtF z0 z2) ⟹
          ∃' ((∀' ((memF z0 z1) ⇔ (memF z0 z4 ⊓ ballF z2 (memF z1 z0)))) ⊓ memF z0 z2))))

/-- `v P = 𝒫(v X)` (power set). -/
def isPowerF {n : ℕ} (P X : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' ((memF z0 P.castSucc) ⇔ subF z0 X.castSucc)

/-- `v U = [v X]²` (set of all unordered pairs of distinct elements of `X`). -/
def isPairs2F {n : ℕ} (U X : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' ((memF z0 U.castSucc) ⇔
    bexF X.castSucc (bexF X.castSucc.castSucc (∼ (eqF z1 z0) ⊓ pairF z2 z1 z0)))

/-- `v T = 3 = {0, 1, 2}` (the von Neumann ordinal `3`). -/
def isThreeF {n : ℕ} (T : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∃' (emptyF z0 ⊓
    ∃' (isSuccOrdF z0 z1 ⊓
      ∃' (isSuccOrdF z0 z1 ⊓
        ∀' ((memF z0 T.castSucc.castSucc.castSucc.castSucc) ⇔
          (eqF z0 z3 ⊔ eqF z0 z2 ⊔ eqF z0 z1)))))

/-- First-order sentence `E474_sentence`: literal translation of Erdős Problem #474
(`2^{ℵ₀} ↛ [ℵ₁]²₃`) in `L_ZFC`. -/
def E474_sentence : L_ZFC.Sentence :=
  ∀' (isOmegaF z0 ⟹
    ∀' (isPowerF z0 z1 ⟹
      ∀' (cardEqF z0 z1 ⟹
        ∀' (isPairs2F z0 z1 ⟹
          ∀' (isThreeF z0 ⟹
            ∃' (isFuncF z0 z2 z1 ⊓
              ∀' ((subF z0 z4 ⊓ ∼ (cardLeF z0 z6)) ⟹
                ballF z2
                  (bexF z1
                    (bexF z2
                      (∼ (eqF z1 z0) ⊓
                        ∃' (pairF z0 z2 z1 ⊓ memOpairF z5 z0 z3)))))))))))

/-! ### 5. Realization Lemmas for Set-Theoretic Predicates -/

section RealizePreds

variable {M : Type*} [L_ZFC.Structure M] {v : Empty → M}

@[simp]
lemma realize_subF {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (subF i j).Realize v xs ↔ ∀ a : M, a ∈ₘ xs i → a ∈ₘ xs j := by
  simp [subF]

@[simp]
lemma realize_emptyF {n : ℕ} (i : Fin n) (xs : Fin n → M) :
    (emptyF i).Realize v xs ↔ ∀ a : M, ¬ (a ∈ₘ xs i) := by
  simp [emptyF]

@[simp]
lemma realize_pairF {n : ℕ} (p a b : Fin n) (xs : Fin n → M) :
    (pairF p a b).Realize v xs ↔ ∀ z : M, z ∈ₘ xs p ↔ z = xs a ∨ z = xs b := by
  simp [pairF]

@[simp]
lemma realize_singF {n : ℕ} (s a : Fin n) (xs : Fin n → M) :
    (singF s a).Realize v xs ↔ ∀ z : M, z ∈ₘ xs s ↔ z = xs a := by
  simp [singF]

@[simp]
lemma realize_opairF {n : ℕ} (p a b : Fin n) (xs : Fin n → M) :
    (opairF p a b).Realize v xs ↔
      ∃ s₁ s₂ : M, (∀ z, z ∈ₘ s₁ ↔ z = xs a) ∧
                   (∀ z, z ∈ₘ s₂ ↔ z = xs a ∨ z = xs b) ∧
                   (∀ z, z ∈ₘ xs p ↔ z = s₁ ∨ z = s₂) := by
  simp only [opairF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_singF,
    realize_pairF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨s₁, s₂, ⟨h₁, h₂⟩, h₃⟩; exact ⟨s₁, s₂, h₁, h₂, h₃⟩
  · rintro ⟨s₁, s₂, h₁, h₂, h₃⟩; exact ⟨s₁, s₂, ⟨h₁, h₂⟩, h₃⟩

@[simp]
lemma realize_memOpairF {n : ℕ} (r a b : Fin n) (xs : Fin n → M) :
    (memOpairF r a b).Realize v xs ↔
      ∃ p : M, p ∈ₘ xs r ∧
        ∃ s₁ s₂ : M, (∀ z, z ∈ₘ s₁ ↔ z = xs a) ∧
                     (∀ z, z ∈ₘ s₂ ↔ z = xs a ∨ z = xs b) ∧
                     (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂) := by
  simp [memOpairF]

@[simp]
lemma realize_isSuccOrdF {n : ℕ} (s a : Fin n) (xs : Fin n → M) :
    (isSuccOrdF s a).Realize v xs ↔ ∀ z : M, z ∈ₘ xs s ↔ z ∈ₘ xs a ∨ z = xs a := by
  simp [isSuccOrdF]

@[simp]
lemma realize_isPowerF {n : ℕ} (P X : Fin n) (xs : Fin n → M) :
    (isPowerF P X).Realize v xs ↔ ∀ z : M, z ∈ₘ xs P ↔ ∀ w : M, w ∈ₘ z → w ∈ₘ xs X := by
  simp [isPowerF]

@[simp]
lemma realize_isPairs2F {n : ℕ} (U X : Fin n) (xs : Fin n → M) :
    (isPairs2F U X).Realize v xs ↔
      ∀ p : M, p ∈ₘ xs U ↔
        ∃ a : M, a ∈ₘ xs X ∧ ∃ b : M, b ∈ₘ xs X ∧ a ≠ b ∧ ∀ z : M, z ∈ₘ p ↔ z = a ∨ z = b := by
  simp [isPairs2F, z0, z1, z2]

@[simp]
lemma realize_isThreeF {n : ℕ} (T : Fin n) (xs : Fin n → M) :
    (isThreeF T).Realize v xs ↔
      ∃ z₀ z₁ z₂ : M,
        (∀ w : M, ¬ (w ∈ₘ z₀)) ∧
        (∀ w : M, w ∈ₘ z₁ ↔ w ∈ₘ z₀ ∨ w = z₀) ∧
        (∀ w : M, w ∈ₘ z₂ ↔ w ∈ₘ z₁ ∨ w = z₁) ∧
        (∀ w : M, w ∈ₘ xs T ↔ (w = z₀ ∨ w = z₁) ∨ w = z₂) := by
  simp [isThreeF, z0, z1, z2, z3]

end RealizePreds

/-! ### 6. Consistency, Semantic Entailment, and Countable Models -/

/-- Consistency of a first-order theory in `L_ZFC`, defined via satisfiability (equivalent to
syntactic consistency by Gödel's Completeness Theorem). -/
def Consistent (T : L_ZFC.Theory) : Prop :=
  T.IsSatisfiable

theorem models_iff_not_consistent (T : L_ZFC.Theory) (φ : L_ZFC.Sentence) :
    T ⊨ᵇ φ ↔ ¬ Consistent (insert φ.not T) := by
  unfold Consistent
  rw [Theory.models_iff_not_satisfiable, Set.union_singleton]

theorem consistent_of_model (T : L_ZFC.Theory) (M : Type*) [Nonempty M] [L_ZFC.Structure M]
    [M ⊨ T] : Consistent T :=
  Theory.Model.isSatisfiable M

/-- Any model of `ZFC` is infinite (witnessed by Infinity, Pairing, and Regularity). -/
lemma infinite_of_models_ZFC (M : Type*) [L_ZFC.Structure M] [hM : M ⊨ ZFC] : Infinite M := by
  have hInf : M ⊨ axInf := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  have hPair : M ⊨ axPair := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  have hReg : M ⊨ axReg := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hInf
  obtain ⟨I, ⟨e, _, heI⟩, hI_succ⟩ := hInf
  have hstep : ∀ x : M, x ∈ₘ I → ∃ s : M, (∀ z : M, z ∈ₘ s ↔ z ∈ₘ x ∨ z = x) ∧ s ∈ₘ I :=
    fun x hx => hI_succ x hx
  let seq : ℕ → {x : M // x ∈ₘ I} := Nat.rec ⟨e, heI⟩ fun _ prev =>
    ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).2⟩
  have hseq_succ : ∀ n (z : M), z ∈ₘ (seq (n + 1)).1 ↔ z ∈ₘ (seq n).1 ∨ z = (seq n).1 :=
    fun n z => (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1 z
  have hmem_lt : ∀ {m n : ℕ}, m < n → (seq m).1 ∈ₘ (seq n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hseq_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr rfl
  have hirrefl : ∀ x : M, ¬ (x ∈ₘ x) := by
    intro x hxx
    simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, realize_pairF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hPair
    obtain ⟨s, hs⟩ := hPair x x
    simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF,
      BoundedFormula.realize_not, realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hReg
    have hsne : ∃ y : M, y ∈ₘ s := ⟨x, (hs x).mpr (Or.inl rfl)⟩
    obtain ⟨y, hys, hy_disj⟩ := hReg s hsne
    have hyx : y = x := by
      rcases (hs y).mp hys with rfl | rfl <;> rfl
    subst hyx
    exact hy_disj y hxx hys
  apply Infinite.of_injective (fun n => (seq n).1)
  intro m n heq
  dsimp only at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (seq m).1 ∈ₘ (seq n).1 := hmem_lt hlt
    rw [heq] at hmem
    exact hirrefl _ hmem
  · have hmem : (seq n).1 ∈ₘ (seq m).1 := hmem_lt hgt
    rw [heq] at hmem
    exact hirrefl _ hmem

/-- Downward Löwenheim–Skolem for extensions of `ZFC`: any consistent theory `T ⊇ ZFC` admits
a countable nonempty model in `Type 0`. -/
theorem exists_countable_model_of_consistent {T : L_ZFC.Theory} (hZFC : ZFC ⊆ T)
    (hT : Consistent T) :
    ∃ (M : Type 0) (_ : L_ZFC.Structure M), Nonempty M ∧ Countable M ∧ M ⊨ T := by
  obtain ⟨M⟩ := hT
  have : M ⊨ ZFC := Theory.Model.mono (inferInstance : M ⊨ T) hZFC
  have : Infinite M := infinite_of_models_ZFC M
  have hcardL : L_ZFC.card ≤ ℵ₀ := by
    simp only [Language.card, Language.Symbols, L_ZFC, Cardinal.mk_sum, Cardinal.mk_sigma,
      Cardinal.lift_id]
    have hfn : Cardinal.sum (fun _ : ℕ => #(PEmpty : Type 0)) = 0 := by simp
    have hrel : Cardinal.sum (fun n : ℕ => #(match n with | 2 => PUnit | _ => PEmpty)) ≤ ℵ₀ := by
      calc Cardinal.sum (fun n : ℕ => #(match n with | 2 => PUnit | _ => PEmpty))
          ≤ Cardinal.sum (fun _ : ℕ => (1 : Cardinal.{0})) := by
            apply Cardinal.sum_le_sum
            intro n
            cases n with
            | zero => simp
            | succ n =>
              cases n with
              | zero => simp
              | succ n =>
                cases n with
                | zero => simp
                | succ n => simp
        _ = ℵ₀ := by simp [Cardinal.sum_const]
    rw [hfn, zero_add]
    exact hrel
  have hex := Theory.exists_model_card_eq (T := T) ⟨M, inferInstance⟩ (κ := ℵ₀)
    (by simp) (by simpa using hcardL)
  obtain ⟨N, hNcard⟩ := hex
  have hNcnt : Countable N := Cardinal.mk_le_aleph0_iff.mp (le_of_eq hNcard)
  exact ⟨N, inferInstance, inferInstance, hNcnt, inferInstance⟩

end L_ZFC

end Erdos474
