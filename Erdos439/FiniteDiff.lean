import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace Erdos439

open scoped BigOperators
open Finset

/-!
# Iterated Forward Differences of Integer Polynomials

This module defines the forward difference operator `Δ_h f (x) = f(x + h) - f(x)`
and its `k`-fold iteration `iterDiff h f`, and proves that for any polynomial
`P ∈ ℤ[X]` of degree `≤ k`, the `k`-fold forward difference is the constant
`k! * P.coeff k * ∏ i, h i`, and for degree `d ≥ 1`, the `(d - 1)`-fold forward
difference is linear in `x` with slope `d! * P.leadingCoeff * ∏ i, h i`.
-/

/-- Single forward difference of a function `f : ℤ → α` (for any additive group `α`). -/
def fwdDiff {α : Type*} [AddGroup α] (h : ℤ) (f : ℤ → α) : ℤ → α :=
  fun x => f (x + h) - f x

/-- Iterated forward difference along a tuple of shifts `h : Fin k → ℤ`. -/
def iterDiff {α : Type*} [AddGroup α] : ∀ {k : ℕ}, (Fin k → ℤ) → (ℤ → α) → (ℤ → α)
  | 0, _, f => f
  | _ + 1, h, f => fwdDiff (h 0) (iterDiff (fun i => h i.succ) f)

lemma iterDiff_zero {α : Type*} [AddGroup α] (h : Fin 0 → ℤ) (f : ℤ → α) :
    iterDiff h f = f := rfl

lemma iterDiff_succ {α : Type*} [AddGroup α] {k : ℕ} (h : Fin (k + 1) → ℤ) (f : ℤ → α) :
    iterDiff h f = fwdDiff (h 0) (iterDiff (fun i => h i.succ) f) := rfl

lemma fwdDiff_comm {α : Type*} [AddCommGroup α] (h₁ h₂ : ℤ) (f : ℤ → α) :
    fwdDiff h₁ (fwdDiff h₂ f) = fwdDiff h₂ (fwdDiff h₁ f) := by
  funext x
  simp only [fwdDiff, add_right_comm]
  abel

lemma iterDiff_fwdDiff {α : Type*} [AddCommGroup α] {k : ℕ} (h : Fin k → ℤ) (s : ℤ) (f : ℤ → α) :
    iterDiff h (fwdDiff s f) = fwdDiff s (iterDiff h f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterDiff_succ, iterDiff_succ, ih, fwdDiff_comm]

lemma fwdDiff_smul_real (α : ℝ) (h : ℤ) (f : ℤ → ℤ) (x : ℤ) :
    fwdDiff h (fun n => α * (f n : ℝ)) x = α * ((fwdDiff h f x : ℤ) : ℝ) := by
  simp only [fwdDiff, Int.cast_sub]
  ring

lemma iterDiff_smul_real (α : ℝ) {k : ℕ} (h : Fin k → ℤ) (f : ℤ → ℤ) (x : ℤ) :
    iterDiff h (fun n => α * (f n : ℝ)) x = α * ((iterDiff h f x : ℤ) : ℝ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterDiff_succ, fwdDiff]
    rw [ih (fun i => h i.succ) (x + h 0), ih (fun i => h i.succ) x]
    push_cast
    ring

/-- Polynomial forward difference `P(X + h) - P(X)`. -/
noncomputable def polyDiff (h : ℤ) (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

lemma polyDiff_eval (h : ℤ) (P : Polynomial ℤ) (x : ℤ) :
    (polyDiff h P).eval x = fwdDiff h (fun n => P.eval n) x := by
  simp [polyDiff, fwdDiff, Polynomial.eval_comp]

lemma polyDiff_coeff_ge (h : ℤ) (P : Polynomial ℤ) {k : ℕ} (hdeg : P.natDegree ≤ k + 1) :
    (polyDiff h P).natDegree ≤ k ∧
      (polyDiff h P).coeff k = ((k + 1 : ℕ) : ℤ) * h * P.coeff (k + 1) := by
  have hcomp_coeff : ∀ m : ℕ, (P.comp (Polynomial.X + Polynomial.C h)).coeff m =
      ∑ i ∈ Finset.range (k + 2),
        if m ≤ i then P.coeff i * (Nat.choose i m : ℤ) * h ^ (i - m) else 0 := by
    intro m
    have hP : P = ∑ i ∈ Finset.range (k + 2), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      refine Finset.sum_subset (f := fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i)
        (Finset.range_mono (by omega : P.natDegree + 1 ≤ k + 2)) ?_
      intro i _ hi
      rw [Finset.mem_range] at hi
      have h0 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
    conv_lhs => rw [hP]
    have hcomp_sum : (∑ i ∈ Finset.range (k + 2), Polynomial.C (P.coeff i) * Polynomial.X ^ i).comp
        (Polynomial.X + Polynomial.C h) =
        ∑ i ∈ Finset.range (k + 2),
          (Polynomial.C (P.coeff i) * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C h) :=
      map_sum (Polynomial.compRingHom (Polynomial.X + Polynomial.C h)) _ _
    rw [hcomp_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ j : ℕ,
        Polynomial.C (P.coeff i) *
            (Polynomial.X ^ j * Polynomial.C h ^ (i - j) * ((i.choose j : ℕ) : Polynomial ℤ)) =
          Polynomial.C (P.coeff i * (i.choose j : ℤ) * h ^ (i - j)) * Polynomial.X ^ j := by
      intro j
      rw [← Polynomial.C_pow, map_mul, map_mul, Polynomial.C_eq_natCast]
      ring
    simp_rw [hterm, Polynomial.coeff_C_mul_X_pow]
    by_cases hmi : m ≤ i
    · rw [if_pos hmi, Finset.sum_eq_single m]
      · rw [if_pos rfl]
      · intro j _ hne
        rw [if_neg hne.symm]
      · intro hm
        exfalso
        exact hm (Finset.mem_range.mpr (by omega))
    · rw [if_neg hmi]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
  constructor
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    unfold polyDiff
    rw [Polynomial.coeff_sub, hcomp_coeff m]
    by_cases hm1 : m = k + 1
    · subst hm1
      rw [Finset.sum_eq_single (k + 1)]
      · simp
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega)]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    · have hm2 : k + 2 ≤ m := by omega
      have hsum0 : ∑ i ∈ Finset.range (k + 2),
          (if m ≤ i then P.coeff i * (Nat.choose i m : ℤ) * h ^ (i - m) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega)]
      have hP0 : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hsum0, hP0, sub_self]
  · unfold polyDiff
    rw [Polynomial.coeff_sub, hcomp_coeff k]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range k,
        (if k ≤ i then P.coeff i * (Nat.choose i k : ℤ) * h ^ (i - k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    rw [hlow, zero_add, if_pos le_rfl, if_pos (Nat.le_succ k)]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero,
      Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
    ring

/-- The `k`-fold forward difference of a polynomial of degree `≤ k` is the constant
`k! * P.coeff k * ∏ i, h i`. -/
theorem iterDiff_poly_eq_const :
    ∀ {k : ℕ} (P : Polynomial ℤ), P.natDegree ≤ k →
      ∀ (h : Fin k → ℤ) (x : ℤ),
        iterDiff h (fun n => P.eval n) x =
          (Nat.factorial k : ℤ) * P.coeff k * ∏ i : Fin k, h i
  | 0, P, hdeg, h, x => by
    have hconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [iterDiff_zero]
    conv_lhs => rw [hconst]
    simp
  | k + 1, P, hdeg, h, x => by
    rw [iterDiff_succ, ← iterDiff_fwdDiff]
    have heq : fwdDiff (h 0) (fun n => P.eval n) = fun n => (polyDiff (h 0) P).eval n := by
      funext n
      exact (polyDiff_eval (h 0) P n).symm
    rw [heq]
    have ⟨hdeg', hcoeff'⟩ := polyDiff_coeff_ge (h 0) P hdeg
    rw [iterDiff_poly_eq_const (polyDiff (h 0) P) hdeg' (fun i => h i.succ) x]
    rw [hcoeff', Fin.prod_univ_succ, Nat.factorial_succ]
    push_cast
    ring

/-- Any function `F : ℤ → ℤ` with constant step `F(n + 1) - F(n) = s` is affine:
`F(n) = F(0) + s * n`. -/
lemma eq_affine_of_fwdDiff_one_eq_const (F : ℤ → ℤ) (s : ℤ)
    (hstep : ∀ n : ℤ, F (n + 1) - F n = s) (n : ℤ) :
    F n = F 0 + s * n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := hstep (k : ℤ)
    linarith
  | pred k ih =>
    have := hstep (-(k : ℤ) - 1)
    have harg : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [harg] at this
    linarith

/-- For any polynomial `P ∈ ℤ[X]` of degree `d ≥ 1`, its `(d - 1)`-fold forward difference
is affine in `x` with slope `d! * P.leadingCoeff * ∏ i, h i`. -/
theorem iterDiff_poly_eq_linear (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree)
    (h : Fin (P.natDegree - 1) → ℤ) (x : ℤ) :
    iterDiff h (fun n => P.eval n) x =
      iterDiff h (fun n => P.eval n) 0 +
        ((Nat.factorial P.natDegree : ℤ) * P.leadingCoeff * ∏ i, h i) * x := by
  apply eq_affine_of_fwdDiff_one_eq_const
  intro n
  change fwdDiff 1 (iterDiff h (fun m => P.eval m)) n = _
  have hd : P.natDegree = (P.natDegree - 1) + 1 := (Nat.sub_add_cancel hdeg).symm
  let h' : Fin ((P.natDegree - 1) + 1) → ℤ := Fin.cons 1 h
  have hcons : fwdDiff 1 (iterDiff h (fun m => P.eval m)) n =
      iterDiff h' (fun m => P.eval m) n := by
    rw [iterDiff_succ]
    simp [h']
  rw [hcons, iterDiff_poly_eq_const P (by omega)]
  have hprod : ∏ i : Fin ((P.natDegree - 1) + 1), h' i = ∏ i : Fin (P.natDegree - 1), h i := by
    rw [Fin.prod_univ_succ]
    simp [h']
  rw [hprod, ← hd]
  rfl

end Erdos439
