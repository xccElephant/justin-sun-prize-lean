import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

namespace Erdos439

open scoped BigOperators
open Complex Finset

/-!
# Core Definitions and Polynomial Normalization

This module defines:
1. The additive character `e(x) = exp(2πix)` and its elementary bounds, including
   Lipschitz continuity, distance to the nearest integer `distToInt`, and the
   geometric-sum bound on contiguous integer intervals.
2. `NormalizedPoly`, a positive-coefficient integer polynomial `P` of degree `d ≥ 2`
   with `P(0) = 0`, linear coefficient `1`, and all higher-degree coefficients
   divisible by a dilation modulus `L ≥ 1`.
3. Positive Taylor shifting and dilation of an arbitrary integer polynomial
   `f ∈ ℤ[X]` with `deg f ≥ 2`, `lc(f) > 0`, and `2 ∣ f(z₀)`.
-/

/-- The standard additive character `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

@[simp]
lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [Complex.ofReal_intCast, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat (n : ℕ) : e (n : ℝ) = 1 := by
  simpa using e_int (n : ℤ)

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_sub_int (x : ℝ) (k : ℤ) : e (x - (k : ℝ)) = e x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, e_add_int]

lemma e_nsmul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, e_add, ih, pow_succ]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma star_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma e_mul_star (x : ℝ) : e x * e (-x) = 1 := by
  rw [← e_add, add_neg_cancel, e_zero]

lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (x : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
      calc
        (2 * Real.pi * Complex.I : ℂ) * (x : ℂ) = k * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
    have hcx : (x : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi hmul
    exact_mod_cast hcx
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma norm_e_sub_one_eq (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hfactor : e x - 1 = e (x / 2) * (e (x / 2) - e (-(x / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have h1 : x / 2 + x / 2 = x := by ring
    have h2 : x / 2 + -(x / 2) = 0 := by ring
    rw [h1, h2, e_zero]
  rw [hfactor, norm_mul, norm_e, one_mul]
  have hdiff : e (x / 2) - e (-(x / 2)) = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    unfold e
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (2 * Real.pi * Complex.I * ((x / 2 : ℝ) : ℂ)) =
        ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (2 * Real.pi * Complex.I * ((-(x / 2) : ℝ) : ℂ)) =
        -(((Real.pi * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h3 : (-((Real.pi * x : ℝ) : ℂ)) * Complex.I = -(((Real.pi * x : ℝ) : ℂ) * Complex.I) := by
      ring
    rw [h1, h2, h3]
    have h4 : 2 * Complex.I *
        ((Complex.exp (-(((Real.pi * x : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.I ^ 2 * (Complex.exp (-(((Real.pi * x : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
      ring
    rw [h4, Complex.I_sq]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_e_sub_one_eq]
  have hsin : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  calc
    2 * |Real.sin (Real.pi * x)| ≤ 2 * |Real.pi * x| := by linarith
    _ = 2 * (Real.pi * |x|) := by rw [abs_mul, abs_of_pos Real.pi_pos]
    _ = 2 * Real.pi * |x| := by ring

lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
  rw [h, norm_mul, norm_e, one_mul]
  exact norm_e_sub_one_le (x - y)

/-- Distance from a real number to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - round x|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 :=
  abs_sub_round x

lemma distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - k| := by
  unfold distToInt
  exact round_le x k

lemma distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using distToInt_le_abs_sub_int x 0

lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + k) = distToInt x := by
  have h1 : distToInt (x + k) ≤ distToInt x := by
    have h := distToInt_le_abs_sub_int (x + k) (round x + k)
    have heq : (x + (k : ℝ)) - ((round x + k : ℤ) : ℝ) = x - round x := by push_cast; ring
    rw [heq] at h
    exact h
  have h2 : distToInt x ≤ distToInt (x + k) := by
    have h := distToInt_le_abs_sub_int x (round (x + k) - k)
    have heq : x - ((round (x + k) - k : ℤ) : ℝ) = (x + k) - round (x + k) := by
      push_cast; ring
    rw [heq] at h
    exact h
  exact le_antisymm h1 h2

lemma distToInt_sub_int (x : ℝ) (k : ℤ) : distToInt (x - k) = distToInt x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, distToInt_add_int]

lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  have h1 : distToInt (-x) ≤ distToInt x := by
    have h := distToInt_le_abs_sub_int (-x) (-round x)
    have heq : |-x - ((-round x : ℤ) : ℝ)| = |x - round x| := by
      rw [← abs_neg]
      congr 1
      push_cast
      ring
    rw [heq] at h
    exact h
  have h2 : distToInt x ≤ distToInt (-x) := by
    have h := distToInt_le_abs_sub_int x (-round (-x))
    have heq : |x - ((-round (-x) : ℤ) : ℝ)| = |-x - round (-x)| := by
      rw [← abs_neg]
      congr 1
      push_cast
      ring
    rw [heq] at h
    exact h
  exact le_antisymm h1 h2

lemma distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc
    distToInt (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
      distToInt_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _
    _ = distToInt x + distToInt y := rfl

lemma distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  rw [sub_eq_add_neg]
  exact (distToInt_add_le x (-y)).trans_eq (by rw [distToInt_neg])

lemma distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h
    refine ⟨round x, ?_⟩
    unfold distToInt at h
    linarith [abs_eq_zero.mp h]
  · rintro ⟨k, rfl⟩
    have h1 := distToInt_le_abs_sub_int (k : ℝ) k
    simp only [sub_self, abs_zero] at h1
    exact le_antisymm h1 (distToInt_nonneg _)

lemma four_mul_distToInt_le_norm_e_sub_one (x : ℝ) :
    4 * distToInt x ≤ ‖e x - 1‖ := by
  have hshift : e x = e (x - round x) := (e_sub_int x (round x)).symm
  rw [hshift, norm_e_sub_one_eq]
  have habs : |Real.sin (Real.pi * (x - round x))| = Real.sin (Real.pi * distToInt x) := by
    unfold distToInt
    cases le_total 0 (x - round x) with
    | inl h =>
      rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have := abs_sub_round x
        rw [abs_of_nonneg h] at this
        nlinarith [Real.pi_pos]
    | inr h =>
      rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
      have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (-(x - round x))) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have : 0 ≤ -(x - round x) := by linarith
          positivity
        · have := abs_sub_round x
          rw [abs_of_nonpos h] at this
          nlinarith [Real.pi_pos]
      have hsin_eq : Real.sin (Real.pi * (x - round x)) = -Real.sin (Real.pi * (-(x - round x))) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hsin_eq, abs_neg, abs_of_nonneg hsin_nonneg, mul_neg, Real.sin_neg, neg_neg]
  rw [habs]
  have h1 : 0 ≤ Real.pi * distToInt x := by
    exact mul_nonneg Real.pi_pos.le (distToInt_nonneg x)
  have h2 : Real.pi * distToInt x ≤ Real.pi / 2 := by
    have := distToInt_le_half x
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin h1 h2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : 2 * distToInt x ≤ Real.sin (Real.pi * distToInt x) := by
    calc
      2 * distToInt x = 2 / Real.pi * (Real.pi * distToInt x) := by field_simp [hpi]
      _ ≤ Real.sin (Real.pi * distToInt x) := hsin
  linarith

lemma sum_e_range_geom (x : ℝ) (L : ℕ) (hx : e x ≠ 1) :
    ∑ n ∈ Finset.range L, e ((n : ℝ) * x) = (e ((L : ℝ) * x) - 1) / (e x - 1) := by
  have hsum : ∑ n ∈ Finset.range L, e ((n : ℝ) * x) = ∑ n ∈ Finset.range L, (e x) ^ n := by
    refine Finset.sum_congr rfl fun n _ => e_nsmul n x
  rw [hsum, geom_sum_eq hx, e_nsmul]

lemma sum_e_range_eq_zero (x : ℝ) (L : ℕ) (hL : e ((L : ℝ) * x) = 1) (hx : e x ≠ 1) :
    ∑ n ∈ Finset.range L, e ((n : ℝ) * x) = 0 := by
  rw [sum_e_range_geom x L hx, hL, sub_self, zero_div]

lemma norm_sum_e_range_le_inv (x : ℝ) (L : ℕ) (hx : 0 < distToInt x) :
    ‖∑ n ∈ Finset.range L, e ((n : ℝ) * x)‖ ≤ 1 / (2 * distToInt x) := by
  have hne : e x ≠ 1 := by
    intro h
    rw [e_eq_one_iff] at h
    exact hx.ne' ((distToInt_eq_zero_iff x).mpr h)
  rw [sum_e_range_geom x L hne, norm_div]
  have hnum : ‖e ((L : ℝ) * x) - 1‖ ≤ 2 := by
    calc
      ‖e ((L : ℝ) * x) - 1‖ ≤ ‖e ((L : ℝ) * x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [norm_e]
      _ = 2 := by norm_num
  have hden : 4 * distToInt x ≤ ‖e x - 1‖ := four_mul_distToInt_le_norm_e_sub_one x
  have hden_pos : 0 < 4 * distToInt x := by positivity
  calc
    ‖e ((L : ℝ) * x) - 1‖ / ‖e x - 1‖ ≤ 2 / (4 * distToInt x) :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    _ = 1 / (2 * distToInt x) := by ring

lemma norm_sum_e_Ico_le_min (x : ℝ) (a b : ℤ) (N : ℕ) (hlen : (Finset.Ico a b).card ≤ N) :
    ‖∑ n ∈ Finset.Ico a b, e ((n : ℝ) * x)‖ ≤
      if distToInt x = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distToInt x)) := by
  have htriv : ‖∑ n ∈ Finset.Ico a b, e ((n : ℝ) * x)‖ ≤ (N : ℝ) := by
    calc
      ‖∑ n ∈ Finset.Ico a b, e ((n : ℝ) * x)‖
          ≤ ∑ n ∈ Finset.Ico a b, ‖e ((n : ℝ) * x)‖ := norm_sum_le _ _
      _ = ((Finset.Ico a b).card : ℝ) := by simp [norm_e]
      _ ≤ (N : ℝ) := by exact_mod_cast hlen
  split_ifs with hz
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < distToInt x := lt_of_le_of_ne (distToInt_nonneg x) (Ne.symm hz)
    by_cases hab : a ≤ b
    · set L : ℕ := (b - a).toNat
      have hL : (L : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
      have hbij : ∑ n ∈ Finset.Ico a b, e ((n : ℝ) * x) =
          e ((a : ℝ) * x) * ∑ k ∈ Finset.range L, e ((k : ℝ) * x) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun k _ => a + (k : ℤ)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Ico]
          omega
        · intro k₁ _ k₂ _ h
          omega
        · intro n hn
          rw [Finset.mem_Ico] at hn
          refine ⟨(n - a).toNat, ?_, ?_⟩
          · rw [Finset.mem_range]
            omega
          · omega
        · intro k _
          rw [← e_add]
          congr 1
          push_cast
          ring
      rw [hbij, norm_mul, norm_e, one_mul]
      exact norm_sum_e_range_le_inv x L hpos
    · have hempty : Finset.Ico a b = ∅ := by
        ext n
        simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro h
        omega
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity

/-!
## Normalized Polynomials
-/

/-- A degree-`d ≥ 2` positive-coefficient integer polynomial
`P(n) = n + ∑_{j=2}^d c_j n^j` with `L ∣ c_j` for all `2 ≤ j ≤ d`. -/
structure NormalizedPoly where
  deg : ℕ
  hdeg : 2 ≤ deg
  L : ℕ
  hL : 1 ≤ L
  coeffs : Fin (deg + 1) → ℕ
  coeff_zero : coeffs 0 = 0
  coeff_one : coeffs ⟨1, by omega⟩ = 1
  coeff_pos : ∀ j : Fin (deg + 1), 1 ≤ j.val → 0 < coeffs j
  L_dvd_coeff : ∀ j : Fin (deg + 1), 2 ≤ j.val → L ∣ coeffs j

namespace NormalizedPoly

/-- Evaluation of `P` on `ℕ`. -/
def evalNat (P : NormalizedPoly) (n : ℕ) : ℕ :=
  ∑ j : Fin (P.deg + 1), P.coeffs j * n ^ j.val

/-- The polynomial `P` as an element of `Polynomial ℤ`. -/
noncomputable def toPoly (P : NormalizedPoly) : Polynomial ℤ :=
  ∑ j : Fin (P.deg + 1), Polynomial.C (P.coeffs j : ℤ) * Polynomial.X ^ j.val

/-- Leading coefficient of `P` as a natural number. -/
def leadCoeff (P : NormalizedPoly) : ℕ :=
  P.coeffs ⟨P.deg, Nat.lt_succ_self P.deg⟩

/-- Sum of all coefficients of `P`. -/
def coeffSum (P : NormalizedPoly) : ℕ :=
  ∑ j : Fin (P.deg + 1), P.coeffs j

/-- Gap weight `w(n) = P(n+1) - P(n)`. -/
def gap (P : NormalizedPoly) (n : ℕ) : ℕ :=
  P.evalNat (n + 1) - P.evalNat n

lemma leadCoeff_pos (P : NormalizedPoly) : 0 < P.leadCoeff :=
  P.coeff_pos ⟨P.deg, Nat.lt_succ_self P.deg⟩ (by have := P.hdeg; dsimp; omega)

lemma toPoly_eval_nat (P : NormalizedPoly) (n : ℕ) :
    P.toPoly.eval (n : ℤ) = (P.evalNat n : ℤ) := by
  unfold toPoly evalNat
  simp [Polynomial.eval_finsetSum]

lemma toPoly_coeff (P : NormalizedPoly) (j : ℕ) :
    P.toPoly.coeff j = if h : j < P.deg + 1 then (P.coeffs ⟨j, h⟩ : ℤ) else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < P.deg + 1
  · rw [dif_pos hj]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ j := fun h => hk (Fin.ext h)
      simp [Polynomial.coeff_X_pow, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hj]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : j ≠ k.val := fun h => hj (h ▸ k.isLt)
    simp [Polynomial.coeff_X_pow, hne]

lemma toPoly_natDegree (P : NormalizedPoly) : P.toPoly.natDegree = P.deg := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [P.toPoly_coeff j, dif_neg (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [P.toPoly_coeff P.deg, dif_pos (Nat.lt_succ_self P.deg)]
    exact_mod_cast P.leadCoeff_pos.ne'

lemma toPoly_leadingCoeff (P : NormalizedPoly) : P.toPoly.leadingCoeff = (P.leadCoeff : ℤ) := by
  rw [Polynomial.leadingCoeff, P.toPoly_natDegree, P.toPoly_coeff P.deg,
    dif_pos (Nat.lt_succ_self P.deg)]
  rfl

lemma evalNat_zero (P : NormalizedPoly) : P.evalNat 0 = 0 := by
  unfold evalNat
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · have : j = 0 := Fin.ext hj
    rw [this, P.coeff_zero, zero_mul]
  · rw [zero_pow hj.ne', mul_zero]

lemma evalNat_strictMono (P : NormalizedPoly) : StrictMono P.evalNat := by
  intro a b hab
  unfold evalNat
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le _)
  · refine ⟨⟨1, by have := P.hdeg; omega⟩, Finset.mem_univ _, ?_⟩
    simpa [P.coeff_one] using hab

lemma evalNat_lt_succ (P : NormalizedPoly) (n : ℕ) : P.evalNat n < P.evalNat (n + 1) :=
  P.evalNat_strictMono (Nat.lt_succ_self n)

lemma gap_pos (P : NormalizedPoly) (n : ℕ) : 0 < P.gap n :=
  Nat.sub_pos_of_lt (P.evalNat_lt_succ n)

lemma evalNat_add_gap (P : NormalizedPoly) (n : ℕ) :
    P.evalNat n + P.gap n = P.evalNat (n + 1) :=
  Nat.add_sub_of_le (P.evalNat_lt_succ n).le

lemma sum_gap_range (P : NormalizedPoly) (N : ℕ) :
    ∑ n ∈ Finset.range N, P.gap n = P.evalNat N := by
  induction N with
  | zero => simp [P.evalNat_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, P.evalNat_add_gap]

private lemma succ_pow_sub_pow (n k : ℕ) :
    (n + 1) ^ k - n ^ k = ∑ i ∈ Finset.range k, (n + 1) ^ i * n ^ (k - 1 - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    have hmul : (n + 1) ^ (k + 1) = n ^ (k + 1) + (n + 1) ^ k + n * ((n + 1) ^ k - n ^ k) := by
      have h1 : (n + 1) ^ (k + 1) = (n + 1) ^ k * n + (n + 1) ^ k := by
        rw [pow_succ, mul_add, mul_one]
      have h2 : n ^ (k + 1) + n * ((n + 1) ^ k - n ^ k) = (n + 1) ^ k * n := by
        rw [pow_succ', ← Nat.mul_add, Nat.add_sub_of_le hle, mul_comm]
      omega
    have hsum : ∑ i ∈ Finset.range (k + 1), (n + 1) ^ i * n ^ (k - i) =
        (n + 1) ^ k + n * ∑ i ∈ Finset.range k, (n + 1) ^ i * n ^ (k - 1 - i) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hki : k - i = (k - 1 - i) + 1 := by omega
      rw [hki, pow_succ']
      ring
    rw [Nat.add_sub_cancel, hsum, ← ih]
    omega

lemma gap_mono (P : NormalizedPoly) : Monotone P.gap := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hpow : ∀ k : ℕ, (n + 1) ^ k - n ^ k ≤ (n + 2) ^ k - (n + 1) ^ k := by
    intro k
    rw [succ_pow_sub_pow n k, show n + 2 = (n + 1) + 1 from rfl, succ_pow_sub_pow (n + 1) k]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  have hg1 : P.gap n = ∑ j : Fin (P.deg + 1), P.coeffs j * ((n + 1) ^ j.val - n ^ j.val) := by
    unfold gap evalNat
    have hadd : ∑ j : Fin (P.deg + 1), P.coeffs j * n ^ j.val +
        ∑ j : Fin (P.deg + 1), P.coeffs j * ((n + 1) ^ j.val - n ^ j.val) =
        ∑ j : Fin (P.deg + 1), P.coeffs j * (n + 1) ^ j.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ n) _)]
    omega
  have hg2 : P.gap (n + 1) =
      ∑ j : Fin (P.deg + 1), P.coeffs j * ((n + 2) ^ j.val - (n + 1) ^ j.val) := by
    unfold gap evalNat
    have h2 : n + 1 + 1 = n + 2 := rfl
    rw [h2]
    have hadd : ∑ j : Fin (P.deg + 1), P.coeffs j * (n + 1) ^ j.val +
        ∑ j : Fin (P.deg + 1), P.coeffs j * ((n + 2) ^ j.val - (n + 1) ^ j.val) =
        ∑ j : Fin (P.deg + 1), P.coeffs j * (n + 2) ^ j.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) _)]
    omega
  rw [hg1, hg2]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hpow j.val)

lemma mul_gap_pred_le_deg_mul_evalNat (P : NormalizedPoly) (N : ℕ) (hN : 1 ≤ N) :
    N * P.gap (N - 1) ≤ P.deg * P.evalNat N := by
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hg : P.gap (N - 1) =
      ∑ j : Fin (P.deg + 1), P.coeffs j * (N ^ j.val - (N - 1) ^ j.val) := by
    unfold gap evalNat
    rw [hN1]
    have hadd : ∑ j : Fin (P.deg + 1), P.coeffs j * (N - 1) ^ j.val +
        ∑ j : Fin (P.deg + 1), P.coeffs j * (N ^ j.val - (N - 1) ^ j.val) =
        ∑ j : Fin (P.deg + 1), P.coeffs j * N ^ j.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.sub_le N 1) _)]
    omega
  rw [hg, Finset.mul_sum]
  unfold evalNat
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · simp [hj0]
  · have hpow : N * (N ^ j.val - (N - 1) ^ j.val) ≤ j.val * N ^ j.val := by
      have hk : j.val = (j.val - 1) + 1 := (Nat.sub_add_cancel hjpos).symm
      have hgeom : N ^ j.val - (N - 1) ^ j.val =
          ∑ i ∈ Finset.range j.val, N ^ i * (N - 1) ^ (j.val - 1 - i) := by
        have hs := succ_pow_sub_pow (N - 1) j.val
        rwa [hN1] at hs
      rw [hgeom]
      have hsum : ∑ i ∈ Finset.range j.val, N ^ i * (N - 1) ^ (j.val - 1 - i) ≤
          j.val * N ^ (j.val - 1) := by
        calc
          ∑ i ∈ Finset.range j.val, N ^ i * (N - 1) ^ (j.val - 1 - i)
              ≤ ∑ i ∈ Finset.range j.val, N ^ (j.val - 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [Finset.mem_range] at hi
                calc
                  N ^ i * (N - 1) ^ (j.val - 1 - i)
                      ≤ N ^ i * N ^ (j.val - 1 - i) :=
                        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le N 1) _)
                  _ = N ^ (i + (j.val - 1 - i)) := (pow_add N _ _).symm
                  _ = N ^ (j.val - 1) := by congr 1; omega
          _ = j.val * N ^ (j.val - 1) := by simp
      calc
        N * ∑ i ∈ Finset.range j.val, N ^ i * (N - 1) ^ (j.val - 1 - i)
            ≤ N * (j.val * N ^ (j.val - 1)) := Nat.mul_le_mul_left N hsum
        _ = j.val * (N * N ^ (j.val - 1)) := by ring
        _ = j.val * N ^ ((j.val - 1) + 1) := by rw [pow_succ']
        _ = j.val * N ^ j.val := by rw [← hk]
    have hjd : j.val ≤ P.deg := Nat.lt_succ_iff.mp j.isLt
    calc
      N * (P.coeffs j * (N ^ j.val - (N - 1) ^ j.val))
          = P.coeffs j * (N * (N ^ j.val - (N - 1) ^ j.val)) := by ring
      _ ≤ P.coeffs j * (j.val * N ^ j.val) := Nat.mul_le_mul_left _ hpow
      _ ≤ P.coeffs j * (P.deg * N ^ j.val) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hjd)
      _ = P.deg * (P.coeffs j * N ^ j.val) := by ring

lemma evalNat_le_coeffSum_mul_pow (P : NormalizedPoly) (N : ℕ) (hN : 1 ≤ N) :
    P.evalNat N ≤ P.coeffSum * N ^ P.deg := by
  unfold evalNat coeffSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.lt_succ_iff.mp j.isLt))

lemma pow_deg_le_evalNat (P : NormalizedPoly) (N : ℕ) :
    N ^ P.deg ≤ P.evalNat N := by
  unfold evalNat
  have hmem : (⟨P.deg, Nat.lt_succ_self P.deg⟩ : Fin (P.deg + 1)) ∈ Finset.univ := Finset.mem_univ _
  calc
    N ^ P.deg = 1 * N ^ P.deg := (one_mul _).symm
    _ ≤ P.leadCoeff * N ^ P.deg := Nat.mul_le_mul_right _ P.leadCoeff_pos
    _ ≤ ∑ j : Fin (P.deg + 1), P.coeffs j * N ^ j.val :=
      Finset.single_le_sum (f := fun j : Fin (P.deg + 1) => P.coeffs j * N ^ j.val)
        (fun _ _ => Nat.zero_le _) hmem

lemma evalNat_shift_mod (P : NormalizedPoly) {p m q : ℕ}
    (hpL : p ∣ P.L) (hq : q = p * m) (r : ℕ) :
    P.evalNat (r + m) ≡ P.evalNat r + m [MOD q] := by
  unfold evalNat
  have hterm : ∀ j : Fin (P.deg + 1),
      P.coeffs j * (r + m) ^ j.val ≡
        P.coeffs j * r ^ j.val + (if j.val = 1 then m else 0) [MOD q] := by
    intro j
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hj : j = 0 := Fin.ext hj0
      simp only [hj, P.coeff_zero, zero_mul, Fin.val_zero, zero_ne_one, ↓reduceIte, add_zero]
      rfl
    · rcases eq_or_ne j.val 1 with hj1 | hj1
      · have hj : j = ⟨1, by have := P.hdeg; omega⟩ := Fin.ext hj1
        simp only [hj, P.coeff_one, one_mul, pow_one, ↓reduceIte]
        rfl
      · have hj2 : 2 ≤ j.val := by omega
        simp only [hj1, ↓reduceIte, add_zero]
        have hdvd_c : p ∣ P.coeffs j := dvd_trans hpL (P.L_dvd_coeff j hj2)
        have hdvd_pow : m ∣ (r + m) ^ j.val - r ^ j.val := by
          have hmod : r + m ≡ r [MOD m] := by
            rw [Nat.ModEq]
            simp
          have hpow := hmod.pow j.val
          exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_add_right r m) _)).mp hpow.symm
        have hdvd_prod : q ∣ P.coeffs j * ((r + m) ^ j.val - r ^ j.val) := by
          rw [hq]
          exact mul_dvd_mul hdvd_c hdvd_pow
        have hle : P.coeffs j * r ^ j.val ≤ P.coeffs j * (r + m) ^ j.val :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right r m) _)
        rw [Nat.mul_sub] at hdvd_prod
        exact ((Nat.modEq_iff_dvd' hle).mpr hdvd_prod).symm
  have hsum := Nat.ModEq.sum (s := (Finset.univ : Finset (Fin (P.deg + 1))))
    (fun j _ => hterm j)
  rw [Finset.sum_add_distrib] at hsum
  have hone : ∑ j : Fin (P.deg + 1), (if j.val = 1 then m else 0) = m := by
    rw [Finset.sum_eq_single ⟨1, by have := P.hdeg; omega⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hone] at hsum
  exact hsum

lemma evalNat_modEq (P : NormalizedPoly) {q a b : ℕ} (hab : a ≡ b [MOD q]) :
    P.evalNat a ≡ P.evalNat b [MOD q] := by
  unfold evalNat
  exact Nat.ModEq.sum fun j _ => Nat.ModEq.mul_left _ (hab.pow j.val)

end NormalizedPoly

/-!
## Positive Taylor Shift and Normalization of General Integer Polynomials
-/

/-- For any integer polynomial `f` with positive leading coefficient, `f(z) > 0` for all
sufficiently large integers `z`. -/
lemma exists_pos_eval_of_leadingCoeff_pos (f : Polynomial ℤ) (hlc : 0 < f.leadingCoeff) :
    ∃ M : ℤ, ∀ z : ℤ, M ≤ z → 0 < f.eval z := by
  set d := f.natDegree
  set B : ℤ := ∑ i ∈ Finset.range d, |f.coeff i|
  refine ⟨max 1 (B + 1), fun z hz => ?_⟩
  have hz1 : 1 ≤ z := le_trans (le_max_left _ _) hz
  have hzB : B + 1 ≤ z := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z := by omega
  have heval : f.eval z = f.leadingCoeff * z ^ d + ∑ i ∈ Finset.range d, f.coeff i * z ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  rw [heval]
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · simp [hd0, hlc]
  · have hsum_le : |∑ i ∈ Finset.range d, f.coeff i * z ^ i| ≤ B * z ^ (d - 1) := by
      calc
        |∑ i ∈ Finset.range d, f.coeff i * z ^ i|
            ≤ ∑ i ∈ Finset.range d, |f.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, |f.coeff i| * z ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [abs_mul, abs_pow, abs_of_pos hzpos]
            have hpow : z ^ i ≤ z ^ (d - 1) := pow_le_pow_right₀ hz1 (by omega)
            exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = B * z ^ (d - 1) := by rw [← Finset.sum_mul]
    have hlower : -(B * z ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, f.coeff i * z ^ i :=
      (neg_le_of_abs_le hsum_le)
    have hpow_d : z ^ d = z * z ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hzd1 : 0 < z ^ (d - 1) := pow_pos hzpos _
    have hlc1 : 1 ≤ f.leadingCoeff := by omega
    have hmain : (B + 1) * z ^ (d - 1) ≤ f.leadingCoeff * z ^ d := by
      rw [hpow_d]
      calc
        (B + 1) * z ^ (d - 1) ≤ z * z ^ (d - 1) := mul_le_mul_of_nonneg_right hzB hzd1.le
        _ = 1 * (z * z ^ (d - 1)) := (one_mul _).symm
        _ ≤ f.leadingCoeff * (z * z ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right hlc1 (mul_nonneg hzpos.le hzd1.le)
    nlinarith

/-- The `j`-th binomial (Hasse) shift polynomial `H_j(X) = ∑_{i=j}^d c_i C(i, j) X^{i-j}`,
so that `f(x + y) = ∑_{j=0}^d H_j(x) y^j`. -/
noncomputable def hassePoly (f : Polynomial ℤ) (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.Icc j f.natDegree,
    Polynomial.C (f.coeff i * (Nat.choose i j : ℤ)) * Polynomial.X ^ (i - j)

lemma eval_add_eq_sum_hassePoly (f : Polynomial ℤ) (x y : ℤ) :
    f.eval (x + y) = ∑ j ∈ Finset.range (f.natDegree + 1), (hassePoly f j).eval x * y ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  have hbinom : ∀ i : ℕ, f.coeff i * (x + y) ^ i =
      ∑ j ∈ Finset.range (i + 1), f.coeff i * (Nat.choose i j : ℤ) * x ^ (i - j) * y ^ j := by
    intro i
    rw [add_comm x y, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc
    ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (x + y) ^ i
        = ∑ i ∈ Finset.range (f.natDegree + 1),
            ∑ j ∈ Finset.range (i + 1),
              f.coeff i * (Nat.choose i j : ℤ) * x ^ (i - j) * y ^ j :=
          Finset.sum_congr rfl fun i _ => hbinom i
    _ = ∑ i ∈ Finset.range (f.natDegree + 1),
          ∑ j ∈ Finset.range (f.natDegree + 1),
            if j ≤ i then f.coeff i * (Nat.choose i j : ℤ) * x ^ (i - j) * y ^ j else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_range, Finset.mem_filter]
          omega
    _ = ∑ j ∈ Finset.range (f.natDegree + 1),
          ∑ i ∈ Finset.range (f.natDegree + 1),
            if j ≤ i then f.coeff i * (Nat.choose i j : ℤ) * x ^ (i - j) * y ^ j else 0 :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.range (f.natDegree + 1), (hassePoly f j).eval x * y ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          unfold hassePoly
          rw [Polynomial.eval_finsetSum, Finset.sum_mul]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun i _ => by simp [mul_assoc])
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega

lemma hassePoly_leadingCoeff_pos (f : Polynomial ℤ) (hlc : 0 < f.leadingCoeff)
    (j : ℕ) (hj : j ≤ f.natDegree) :
    0 < (hassePoly f j).leadingCoeff := by
  have hcoeff : ∀ k : ℕ, (hassePoly f j).coeff k =
      if k ≤ f.natDegree - j then f.coeff (k + j) * (Nat.choose (k + j) j : ℤ) else 0 := by
    intro k
    unfold hassePoly
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k ≤ f.natDegree - j
    · rw [if_pos hk]
      rw [Finset.sum_eq_single (k + j)]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos (Nat.add_sub_cancel k j).symm]
      · intro i hi hne
        rw [Finset.mem_Icc] at hi
        have hsub : k ≠ i - j := by omega
        rw [Polynomial.coeff_C_mul_X_pow, if_neg hsub]
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Icc]
        omega
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      have hsub : k ≠ i - j := by omega
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hsub]
  have htop : (hassePoly f j).coeff (f.natDegree - j) =
      f.leadingCoeff * (Nat.choose f.natDegree j : ℤ) := by
    rw [hcoeff, if_pos le_rfl, Nat.sub_add_cancel hj]
    rfl
  have hchoose : 0 < (Nat.choose f.natDegree j : ℤ) := by
    exact_mod_cast Nat.choose_pos hj
  have htop_pos : 0 < (hassePoly f j).coeff (f.natDegree - j) := by
    rw [htop]
    exact mul_pos hlc hchoose
  have hdeg : (hassePoly f j).natDegree = f.natDegree - j := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff, if_neg (by omega)]
    · exact Polynomial.le_natDegree_of_ne_zero htop_pos.ne'
  rw [Polynomial.leadingCoeff, hdeg]
  exact htop_pos

lemma hassePoly_zero_eval (f : Polynomial ℤ) (x : ℤ) :
    (hassePoly f 0).eval x = f.eval x := by
  have h := eval_add_eq_sum_hassePoly f x 0
  rw [add_zero] at h
  rw [h, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

lemma hassePoly_top_eval (f : Polynomial ℤ) (x : ℤ) :
    (hassePoly f f.natDegree).eval x = f.leadingCoeff := by
  unfold hassePoly
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, Polynomial.eval_C]
  rfl

/-- Positive Taylor shift data for a polynomial `f ∈ ℤ[X]` with `deg f ≥ 2`, `lc(f) > 0`,
and `2 ∣ f(z₀)`. Independent of any dilation parameter `L`. -/
structure PositiveShift (f : Polynomial ℤ) where
  z₁ : ℕ
  hz₁ : 0 < z₁
  b₁ : ℕ
  hb₁ : 0 < b₁
  a : Fin (f.natDegree + 1) → ℕ
  ha_zero : a 0 = 0
  ha_pos : ∀ j : Fin (f.natDegree + 1), 1 ≤ j.val → 0 < a j
  ha_top : (a ⟨f.natDegree, Nat.lt_succ_self _⟩ : ℤ) = f.leadingCoeff
  eval_shift : ∀ y : ℤ, f.eval ((z₁ : ℤ) + y) =
    2 * (b₁ : ℤ) + ∑ j : Fin (f.natDegree + 1), (a j : ℤ) * y ^ j.val

lemma exists_positiveShift (f : Polynomial ℤ) (_hdeg : 2 ≤ f.natDegree)
    (hlc : 0 < f.leadingCoeff) (heven : ∃ z₀ : ℤ, 2 ∣ f.eval z₀) :
    Nonempty (PositiveShift f) := by
  obtain ⟨z₀, hz₀⟩ := heven
  have hbound : ∀ j : Fin (f.natDegree + 1),
      ∃ M : ℤ, ∀ z : ℤ, M ≤ z → 0 < (hassePoly f j.val).eval z := fun j =>
    exists_pos_eval_of_leadingCoeff_pos (hassePoly f j.val)
      (hassePoly_leadingCoeff_pos f hlc j.val (Nat.lt_succ_iff.mp j.isLt))
  choose M hM using hbound
  set Mmax : ℤ := max 1 ((Finset.univ : Finset (Fin (f.natDegree + 1))).sup'
    ⟨0, Finset.mem_univ _⟩ M)
  set m₁ : ℕ := Int.toNat (max 1 (Mmax - z₀) + 1)
  set z₁_int : ℤ := z₀ + 2 * (m₁ : ℤ)
  have hm1_ge : max 1 (Mmax - z₀) + 1 ≤ (m₁ : ℤ) := Int.self_le_toNat _
  have hz₁_ge_Mmax : Mmax ≤ z₁_int := by
    have : Mmax - z₀ ≤ max 1 (Mmax - z₀) := le_max_right _ _
    have : 1 ≤ max 1 (Mmax - z₀) := le_max_left _ _
    omega
  have hz₁_pos : 0 < z₁_int := by
    have : 1 ≤ Mmax := le_max_left _ _
    omega
  have hhasse_pos : ∀ j : Fin (f.natDegree + 1), 0 < (hassePoly f j.val).eval z₁_int := by
    intro j
    apply hM j
    have h1 : M j ≤ (Finset.univ : Finset (Fin (f.natDegree + 1))).sup'
        ⟨0, Finset.mem_univ _⟩ M := Finset.le_sup' M (Finset.mem_univ j)
    have h2 : (Finset.univ : Finset (Fin (f.natDegree + 1))).sup'
        ⟨0, Finset.mem_univ _⟩ M ≤ Mmax := le_max_right _ _
    omega
  have hf_pos : 0 < f.eval z₁_int := by
    simpa [hassePoly_zero_eval] using hhasse_pos 0
  have hf_even : 2 ∣ f.eval z₁_int := by
    have hmod : (2 : ℤ) ∣ (z₁_int - z₀) := ⟨m₁, by omega⟩
    have hpoly : (2 : ℤ) ∣ (f.eval z₁_int - f.eval z₀) := by
      have hdvd : (z₁_int - z₀) ∣ (f.eval z₁_int - f.eval z₀) := Polynomial.sub_dvd_eval_sub z₁_int z₀ f
      exact dvd_trans hmod hdvd
    rcases hz₀ with ⟨k₀, hk₀⟩
    rcases hpoly with ⟨k₁, hk₁⟩
    exact ⟨k₀ + k₁, by omega⟩
  rcases hf_even with ⟨b₁_int, hb₁_eq⟩
  have hb₁_pos : 0 < b₁_int := by omega
  refine ⟨{
    z₁ := z₁_int.toNat
    hz₁ := by omega
    b₁ := b₁_int.toNat
    hb₁ := by omega
    a := fun j => if j.val = 0 then 0 else ((hassePoly f j.val).eval z₁_int).toNat
    ha_zero := by simp
    ha_pos := fun j hj => by
      have hne : j.val ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have := hhasse_pos j
      omega
    ha_top := by
      have hne : f.natDegree ≠ 0 := by omega
      simp only [hne, ↓reduceIte, hassePoly_top_eval]
      omega
    eval_shift := fun y => by
      have hz₁_cast : ((z₁_int.toNat : ℕ) : ℤ) = z₁_int := Int.toNat_of_nonneg hz₁_pos.le
      have hb₁_cast : ((b₁_int.toNat : ℕ) : ℤ) = b₁_int := Int.toNat_of_nonneg hb₁_pos.le
      rw [hz₁_cast, hb₁_cast, eval_add_eq_sum_hassePoly, ← Fin.sum_univ_eq_sum_range]
      rw [Fin.sum_univ_succ (f := fun j : Fin (f.natDegree + 1) =>
        (hassePoly f j.val).eval z₁_int * y ^ j.val)]
      rw [Fin.sum_univ_succ (f := fun j : Fin (f.natDegree + 1) =>
        ((if j.val = 0 then 0 else ((hassePoly f j.val).eval z₁_int).toNat : ℕ) : ℤ) * y ^ j.val)]
      simp only [Fin.val_zero, pow_zero, mul_one, hassePoly_zero_eval, hb₁_eq, ↓reduceIte,
        Nat.cast_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : (j.succ).val ≠ 0 := Nat.succ_ne_zero j.val
      simp only [hne, ↓reduceIte]
      have hpos := hhasse_pos j.succ
      rw [Int.toNat_of_nonneg hpos.le]
  }⟩

/-- Construct the dilated normalized polynomial `P_L` from a `PositiveShift f` and modulus `L ≥ 1`:
`P_L(n) = n + ∑_{j=2}^d (a_j * a_1^{j-2} * L^{j-1}) * n^j`. -/
def PositiveShift.toNormalizedPoly {f : Polynomial ℤ} (hdeg : 2 ≤ f.natDegree)
    (S : PositiveShift f) (L : ℕ) (hL : 1 ≤ L) : NormalizedPoly where
  deg := f.natDegree
  hdeg := hdeg
  L := L
  hL := hL
  coeffs := fun j =>
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else S.a j * (S.a ⟨1, by omega⟩) ^ (j.val - 2) * L ^ (j.val - 1)
  coeff_zero := by simp
  coeff_one := by simp
  coeff_pos := fun j hj => by
    rcases eq_or_ne j.val 1 with hj1 | hj1
    · simp [hj1]
    · have hj0 : j.val ≠ 0 := by omega
      simp only [hj0, hj1, ↓reduceIte]
      have ha_j : 0 < S.a j := S.ha_pos j hj
      have ha_1 : 0 < S.a ⟨1, by omega⟩ := S.ha_pos ⟨1, by omega⟩ le_rfl
      positivity
  L_dvd_coeff := fun j hj => by
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    simp only [hj0, hj1, ↓reduceIte]
    have hpow : L ∣ L ^ (j.val - 1) := dvd_pow_self L (by omega)
    exact dvd_mul_of_dvd_right hpow _

lemma PositiveShift.toNormalizedPoly_leadCoeff {f : Polynomial ℤ} (hdeg : 2 ≤ f.natDegree)
    (S : PositiveShift f) (L : ℕ) (hL : 1 ≤ L) :
    (S.toNormalizedPoly hdeg L hL).leadCoeff =
      S.a ⟨f.natDegree, Nat.lt_succ_self _⟩ *
        (S.a ⟨1, by omega⟩) ^ (f.natDegree - 2) * L ^ (f.natDegree - 1) := by
  unfold NormalizedPoly.leadCoeff PositiveShift.toNormalizedPoly
  have h0 : f.natDegree ≠ 0 := by omega
  have h1 : f.natDegree ≠ 1 := by omega
  simp [h0, h1]

lemma PositiveShift.lift_solution {f : Polynomial ℤ} (hdeg : 2 ≤ f.natDegree)
    (S : PositiveShift f) (L : ℕ) (hL : 1 ≤ L) {u v n : ℕ}
    (heq : u + v = (S.toNormalizedPoly hdeg L hL).evalNat n) :
    let a₁ := S.a ⟨1, by omega⟩
    let scale := a₁ ^ 2 * L
    let x := scale * u + S.b₁
    let y := scale * v + S.b₁
    let z := a₁ * L * n + S.z₁
    0 < x ∧ 0 < y ∧ 0 < z ∧ (u ≠ v → x ≠ y) ∧
      (x : ℤ) + (y : ℤ) = f.eval (z : ℤ) := by
  intro a₁ scale x y z
  have ha₁_pos : 0 < a₁ := S.ha_pos ⟨1, by omega⟩ le_rfl
  have hscale_pos : 0 < scale := by positivity
  refine ⟨by have := S.hb₁; omega, by have := S.hb₁; omega, by have := S.hz₁; omega, ?_, ?_⟩
  · intro huv hxy
    have h1 : scale * u = scale * v := by omega
    exact huv (Nat.eq_of_mul_eq_mul_left hscale_pos h1)
  · have hz_eq : (z : ℤ) = (S.z₁ : ℤ) + ((a₁ * L * n : ℕ) : ℤ) := by
      simp only [z]
      push_cast
      ring
    rw [hz_eq, S.eval_shift]
    have hxy_eq : (x : ℤ) + (y : ℤ) =
        2 * (S.b₁ : ℤ) + (scale : ℤ) * ((S.toNormalizedPoly hdeg L hL).evalNat n : ℤ) := by
      have hheq : (u : ℤ) + (v : ℤ) = ((S.toNormalizedPoly hdeg L hL).evalNat n : ℤ) := by
        exact_mod_cast heq
      simp only [x, y]
      push_cast
      nlinarith
    rw [hxy_eq]
    congr 1
    unfold NormalizedPoly.evalNat PositiveShift.toNormalizedPoly
    simp only [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hj : j = 0 := Fin.ext hj0
      simp [hj, S.ha_zero]
    · rcases eq_or_ne j.val 1 with hj1 | hj1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
        simp only [hj, Fin.val_mk, one_ne_zero, ↓reduceIte, one_mul, pow_one, a₁, scale]
        push_cast
        ring
      · simp only [hj0, hj1, ↓reduceIte]
        have hj2 : 2 ≤ j.val := by omega
        have hpow_a : (a₁ : ℤ) ^ 2 * (a₁ : ℤ) ^ (j.val - 2) = (a₁ : ℤ) ^ j.val := by
          rw [← pow_add]
          congr 1
          omega
        have hpow_L : (L : ℤ) * (L : ℤ) ^ (j.val - 1) = (L : ℤ) ^ j.val := by
          rw [← pow_succ']
          congr 1
          omega
        push_cast
        calc
          ((a₁ : ℤ) ^ 2 * (L : ℤ)) *
              (((S.a j : ℤ) * (a₁ : ℤ) ^ (j.val - 2) * (L : ℤ) ^ (j.val - 1)) * (n : ℤ) ^ j.val)
              = (S.a j : ℤ) * ((a₁ : ℤ) ^ 2 * (a₁ : ℤ) ^ (j.val - 2)) *
                  ((L : ℤ) * (L : ℤ) ^ (j.val - 1)) * (n : ℤ) ^ j.val := by ring
          _ = (S.a j : ℤ) * (a₁ : ℤ) ^ j.val * (L : ℤ) ^ j.val * (n : ℤ) ^ j.val := by
                rw [hpow_a, hpow_L]
          _ = (S.a j : ℤ) * ((a₁ : ℤ) * (L : ℤ) * (n : ℤ)) ^ j.val := by
                rw [mul_pow, mul_pow]
                ring

end Erdos439
