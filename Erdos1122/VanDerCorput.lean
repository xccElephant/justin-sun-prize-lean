module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Weyl–van der Corput Exponential Sum Estimates

We prove an unconditional, completely self-contained Weyl–van der Corput power-saving bound
for pure zeta Dirichlet polynomials (`van_der_corput_zeta_sum`):
for every integer `k ≥ 2`, there exist `δ > 0` and `C > 0` such that for all `N ≥ 2` and all
`t : ℝ` with `N ^ (1 / k) ≤ |t| ≤ N ^ k`,
`‖∑ n ∈ Ioc N (2 * N), (n : ℂ) ^ (-(1 : ℂ) - Complex.I * t)‖ ≤ C * N ^ (-δ)`.

## Proof Architecture
1. **Kusmin–Landau 1st derivative test** (`kusmin_landau`): discrete summation by parts on
   `(exp(2πi Δ) - 1)⁻¹ = -1/2 - (i/2) cot(π Δ)` with monotone `Δ_n ∈ [θ, 1 - θ]`.
2. **van der Corput 2nd derivative test** (`van_der_corput_second_deriv`): partitioning `Icc a b`
   by `⌊f'(n)⌋` and applying `kusmin_landau` on each interior block.
3. **Weyl–van der Corput `A`-process** (`weyl_differencing`): shifting by `j ∈ [0, H)` + Cauchy–Schwarz.
4. **Inductive `q`-step van der Corput bound** (`van_der_corput_iter`) using fixed power shifts
   `H = ⌊L^{2^{-(q+3)}}⌋`, keeping `h * F ∈ [L^{-3/2}, L^{-1/2 + 2^{-(q+2)}}]` cleanly at every step.
5. **Abel summation** to pass from `∑ n^{-it}` to `∑ n^{-1 - it}` (`van_der_corput_zeta_sum`).
-/

@[expose] public section

open scoped BigOperators
open Finset Real

namespace Erdos1122

noncomputable section

/-- Complex exponential `e(x) = exp (2πi x)`. -/
def ePhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  dsimp [ePhase]; rw [Complex.norm_exp]; simp [Complex.mul_re]

lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  dsimp [ePhase]; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * starRingEnd ℂ (ePhase y) := by
  dsimp [ePhase]
  have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj, ← Complex.exp_add]; congr 1; push_cast; ring

lemma ePhase_int_add (m : ℤ) (x : ℝ) : ePhase (x + (m : ℝ)) = ePhase x := by
  rw [ePhase_add]
  have hm : ePhase (m : ℝ) = 1 := by
    dsimp [ePhase]
    have hcomm : (2 : ℂ) * Real.pi * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Complex.ofReal_intCast]; ring
    rw [← Complex.ofReal_intCast] at *
    rw [hcomm]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hm, mul_one]

/-! ### Section 1: Kusmin–Landau First Derivative Test -/

/-- Exact cotangent identity for `(e(Δ) - 1)⁻¹` when `sin (π Δ) ≠ 0`:
`(ePhase Δ - 1)⁻¹ = -(1 / 2) - (I / 2) * (cos (π Δ) / sin (π Δ))`. -/
lemma inv_ePhase_sub_one_eq {Δ : ℝ} (hsin : Real.sin (Real.pi * Δ) ≠ 0) :
    (ePhase Δ - 1)⁻¹ =
      -(1 / 2 : ℂ) - (Complex.I / 2) * (((Real.cos (Real.pi * Δ) / Real.sin (Real.pi * Δ) : ℝ) : ℂ)) := by
  have hmul : (ePhase Δ - 1) *
      (-(1 / 2 : ℂ) - (Complex.I / 2) * (((Real.cos (Real.pi * Δ) / Real.sin (Real.pi * Δ) : ℝ) : ℂ))) = 1 := by
    dsimp [ePhase]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ)) =
        (((Real.cos (2 * Real.pi * Δ) : ℝ) : ℂ)) + (((Real.sin (2 * Real.pi * Δ) : ℝ) : ℂ)) * Complex.I := by
      rw [show 2 * Real.pi * Complex.I * (Δ : ℂ) = ((2 * Real.pi * Δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [h1, show 2 * Real.pi * Δ = 2 * (Real.pi * Δ) by ring, Real.cos_two_mul, Real.sin_two_mul]
    set s := Real.sin (Real.pi * Δ)
    set c := Real.cos (Real.pi * Δ)
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi * Δ)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.sub_im,
        Complex.add_im, Complex.one_im, mul_one, zero_add, sub_zero]
      field_simp [hsin]; nlinarith [hsc]
    · simp only [Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.sub_im,
        Complex.add_im, Complex.one_im, mul_one, zero_add, sub_zero]
      field_simp [hsin]
      have h0 : (2 * c ^ 2 - 1 - 1) * (-(0 * s) - c) + 2 * c * s * (-s - c * 0) - 2 * 0 * s =
          2 * c * (1 - (s ^ 2 + c ^ 2)) := by ring
      rw [hsc] at h0; linarith
  exact inv_eq_of_mul_eq_one_right hmul

/-- Lower bound `2 * θ ≤ sin (π * u)` for `u ∈ [θ, 1 - θ]` (`0 < θ ≤ 1/2`). -/
lemma two_mul_le_sin_pi_mul {θ u : ℝ} (hθ : 0 < θ) (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * u) := by
  by_cases hhalf : u ≤ 1 / 2
  · have hu_nn : 0 ≤ u := by linarith
    have hpi_u : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu_nn
    have hpi_u_le : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h1 := Real.mul_le_sin hpi_u hpi_u_le
    have h2 : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [Real.pi_pos.ne']
    linarith
  · push Not at hhalf
    have hsym : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
      rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub]
    rw [hsym]
    have hpi_u : 0 ≤ Real.pi * (1 - u) := mul_nonneg Real.pi_pos.le (by linarith)
    have hpi_u_le : Real.pi * (1 - u) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h1 := Real.mul_le_sin hpi_u hpi_u_le
    have h2 : 2 / Real.pi * (Real.pi * (1 - u)) = 2 * (1 - u) := by field_simp [Real.pi_pos.ne']
    linarith

/-- **Kusmin–Landau 1st derivative test**:
if `g : ℝ → ℝ`, `0 < θ ≤ 1 / 2`, and `Δ n := g (n + 1) - g n` lies in `[θ, 1 - θ]` and is
monotone (increasing) on `Icc a b`, then `‖∑ n ∈ Icc a b, ePhase (g n)‖ ≤ 2 / θ`. -/
theorem kusmin_landau {a b : ℕ} {g : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hΔ_lo : ∀ n ∈ Icc a b, θ ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ))
    (hΔ_hi : ∀ n ∈ Icc a b, g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ 1 - θ)
    (hmono : ∀ n₁ ∈ Icc a b, ∀ n₂ ∈ Icc a b, n₁ ≤ n₂ →
      g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ)) :
    ‖∑ n ∈ Icc a b, ePhase (g n)‖ ≤ 2 / θ := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  push Not at hab
  let Δ : ℕ → ℝ := fun n => g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)
  let w : ℕ → ℂ := fun n => (ePhase (Δ n) - 1)⁻¹
  have hsin_pos : ∀ n ∈ Icc a b, 2 * θ ≤ Real.sin (Real.pi * Δ n) := fun n hn =>
    two_mul_le_sin_pi_mul hθ (hΔ_lo n hn) (hΔ_hi n hn)
  have hw_eq : ∀ n ∈ Icc a b,
      w n = -(1 / 2 : ℂ) - (Complex.I / 2) * (((Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n) : ℝ) : ℂ)) :=
    fun n hn => inv_ePhase_sub_one_eq (by linarith [hsin_pos n hn])
  have hw_norm : ∀ n ∈ Icc a b, ‖w n‖ ≤ 1 / (2 * θ) := by
    intro n hn
    rw [hw_eq n hn]
    have hs_pos : 0 < Real.sin (Real.pi * Δ n) := by linarith [hsin_pos n hn]
    have hsq : ‖-(1 / 2 : ℂ) - (Complex.I / 2) * (((Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n) : ℝ) : ℂ))‖ ^ 2 =
        1 / (4 * (Real.sin (Real.pi * Δ n)) ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, zero_div, zero_mul, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_self, Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, Complex.mul_im,
        zero_add, neg_zero, zero_sub]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * Δ n)
      field_simp [hs_pos.ne']; nlinarith
    have hle : 1 / (4 * (Real.sin (Real.pi * Δ n)) ^ 2) ≤ (1 / (2 * θ)) ^ 2 := by
      rw [div_pow, one_pow, show (2 * θ) ^ 2 = 4 * θ ^ 2 by ring]
      have hsq_s : (2 * θ) ^ 2 ≤ (Real.sin (Real.pi * Δ n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hsin_pos n hn) 2
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [← hsq] at hle
    exact le_of_sq_le_sq hle (by positivity)
  have hterm : ∀ n ∈ Icc a b, ePhase (g n) = (ePhase (g ((n + 1 : ℕ) : ℝ)) - ePhase (g n)) * w n := by
    intro n hn
    have hsub : ePhase (g ((n + 1 : ℕ) : ℝ)) - ePhase (g n) = ePhase (g n) * (ePhase (Δ n) - 1) := by
      have : g ((n + 1 : ℕ) : ℝ) = g n + Δ n := by dsimp [Δ]; ring
      rw [this, ePhase_add]; ring
    have hne : ePhase (Δ n) - 1 ≠ 0 := by
      intro h0
      have h1 := inv_ePhase_sub_one_eq (by linarith [hsin_pos n hn])
      rw [h0, inv_zero] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.zero_re, Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, zero_div, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_self] at hre
      norm_num at hre
    rw [hsub, mul_assoc]; dsimp [w]; rw [mul_inv_cancel₀ hne, mul_one]
  -- Discrete summation by parts on `Icc a b`!
  have hsbp : ∀ (m : ℕ), a ≤ m →
      ∑ n ∈ Icc a m, (ePhase (g ((n + 1 : ℕ) : ℝ)) - ePhase (g n)) * w n =
      ePhase (g ((m + 1 : ℕ) : ℝ)) * w m - ePhase (g a) * w a -
      ∑ n ∈ Ico a m, ePhase (g ((n + 1 : ℕ) : ℝ)) * (w (n + 1) - w n) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp; ring
    | succ m hm ih =>
      rw [show Icc a (m + 1) = insert (m + 1) (Icc a m) by ext x; simp only [mem_Icc, mem_insert]; omega,
        Finset.sum_insert (by simp only [mem_Icc]; omega), ih,
        show Ico a (m + 1) = insert m (Ico a m) by ext x; simp only [mem_Ico, mem_insert]; omega,
        Finset.sum_insert (by simp only [mem_Ico]; omega)]
      ring
  -- Cotangent monotonicity: for `n ∈ Ico a b`, `‖w (n + 1) - w n‖ = (1/2) * (cot (π Δ n) - cot (π Δ (n + 1)))`!
  let cotP : ℕ → ℝ := fun n => Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n)
  have hcot_diff : ∀ n ∈ Ico a b, ‖w (n + 1) - w n‖ = (1 / 2 : ℝ) * (cotP n - cotP (n + 1)) := by
    intro n hn
    have hn1 : n ∈ Icc a b := mem_Icc.2 ⟨(mem_Ico.1 hn).1, (mem_Ico.1 hn).2.le⟩
    have hn2 : n + 1 ∈ Icc a b := mem_Icc.2 ⟨by have := (mem_Ico.1 hn).1; omega, (mem_Ico.1 hn).2⟩
    rw [hw_eq (n + 1) hn2, hw_eq n hn1]
    have hsub : -(1 / 2 : ℂ) - Complex.I / 2 * ((cotP (n + 1) : ℝ) : ℂ) -
        (-(1 / 2 : ℂ) - Complex.I / 2 * ((cotP n : ℝ) : ℂ)) =
        (Complex.I / 2) * (((cotP n - cotP (n + 1) : ℝ) : ℂ)) := by push_cast; ring
    rw [hsub, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hge0 : 0 ≤ cotP n - cotP (n + 1) := by
      have hs1 : 0 < Real.sin (Real.pi * Δ n) := by linarith [hsin_pos n hn1]
      have hs2 : 0 < Real.sin (Real.pi * Δ (n + 1)) := by linarith [hsin_pos (n + 1) hn2]
      have hdiff : cotP n - cotP (n + 1) =
          Real.sin (Real.pi * (Δ (n + 1) - Δ n)) / (Real.sin (Real.pi * Δ n) * Real.sin (Real.pi * Δ (n + 1))) := by
        dsimp [cotP]
        set a1 := Real.pi * Δ n
        set a2 := Real.pi * Δ (n + 1)
        have ha : Real.pi * (Δ (n + 1) - Δ n) = a2 - a1 := by dsimp [a1, a2]; ring
        rw [ha, Real.sin_sub]
        field_simp [hs1.ne', hs2.ne']
      rw [hdiff]
      refine div_nonneg ?_ (mul_pos hs1 hs2).le
      refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
      · exact mul_nonneg Real.pi_pos.le (sub_nonneg.2 (hmono n hn1 (n + 1) hn2 (Nat.le_succ n)))
      · have hle1 : Δ (n + 1) - Δ n ≤ 1 := by linarith [hΔ_lo n hn1, hΔ_hi (n + 1) hn2]
        nlinarith [Real.pi_pos]
    rw [abs_of_nonneg hge0]
  have htele_cot : ∀ m : ℕ, a ≤ m → ∑ n ∈ Ico a m, (cotP n - cotP (n + 1)) = cotP a - cotP m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Ico a (m + 1) = insert m (Ico a m) by ext x; simp only [mem_Ico, mem_insert]; omega,
        Finset.sum_insert (by simp only [mem_Ico]; omega), ih]; ring
  have hcot_bd : ∀ n ∈ Icc a b, |cotP n| ≤ 1 / (2 * θ) := fun n hn => by
    dsimp [cotP]; rw [abs_div, abs_of_pos (by linarith [hsin_pos n hn] : 0 < Real.sin (Real.pi * Δ n))]
    exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity) (hsin_pos n hn)
  rw [Finset.sum_congr rfl hterm, hsbp b hab]
  calc ‖ePhase (g ((b + 1 : ℕ) : ℝ)) * w b - ePhase (g a) * w a -
          ∑ n ∈ Ico a b, ePhase (g ((n + 1 : ℕ) : ℝ)) * (w (n + 1) - w n)‖
      ≤ ‖ePhase (g ((b + 1 : ℕ) : ℝ)) * w b - ePhase (g a) * w a‖ +
          ‖∑ n ∈ Ico a b, ePhase (g ((n + 1 : ℕ) : ℝ)) * (w (n + 1) - w n)‖ := norm_sub_le _ _
    _ ≤ (‖ePhase (g ((b + 1 : ℕ) : ℝ)) * w b‖ + ‖ePhase (g a) * w a‖) +
          ∑ n ∈ Ico a b, ‖ePhase (g ((n + 1 : ℕ) : ℝ)) * (w (n + 1) - w n)‖ :=
        add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
    _ = ‖w b‖ + ‖w a‖ + ∑ n ∈ Ico a b, ‖w (n + 1) - w n‖ := by
        simp only [norm_mul, norm_ePhase, one_mul]
    _ = ‖w b‖ + ‖w a‖ + (1 / 2 : ℝ) * (cotP a - cotP b) := by
        rw [Finset.sum_congr rfl hcot_diff, ← Finset.mul_sum, htele_cot b hab]
    _ ≤ 1 / (2 * θ) + 1 / (2 * θ) + (1 / 2 : ℝ) * (1 / (2 * θ) + 1 / (2 * θ)) := by
        have ha_mem : a ∈ Icc a b := mem_Icc.2 ⟨le_rfl, hab⟩
        have hb_mem : b ∈ Icc a b := mem_Icc.2 ⟨hab, le_rfl⟩
        have hc1 := (abs_le.1 (hcot_bd a ha_mem)).2
        have hc2 := (abs_le.1 (hcot_bd b hb_mem)).1
        linarith [hw_norm b hb_mem, hw_norm a ha_mem]
    _ ≤ 2 / θ := by
        have : 1 / (2 * θ) + 1 / (2 * θ) + (1 / 2 : ℝ) * (1 / (2 * θ) + 1 / (2 * θ)) = 3 / (2 * θ) := by ring
        rw [this, show 2 / θ = 4 / (2 * θ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-! ### Section 2: van der Corput Second Derivative Test -/

/-- **van der Corput Second Derivative Test**:
for integers `a ≤ b`, `f, f' : ℝ → ℝ`, `0 < lam`, `1 ≤ A`, if `HasDerivAt f (f' x) x` for all
`x ∈ [a, b + 1]` and `lam * (y - x) ≤ f' y - f' x ≤ A * lam * (y - x)` for all `a ≤ x ≤ y ≤ b + 1`, then
`‖∑ n ∈ Icc a b, ePhase (f n)‖ ≤ 40 * A * ((b - a + 1 : ℝ) * √lam + 1 / √lam)`. -/
theorem van_der_corput_second_deriv {a b : ℕ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    {lam A : ℝ} (hlam : 0 < lam) (hA : 1 ≤ A)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hslope_lo : ∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), ∀ y ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ),
      x ≤ y → lam * (y - x) ≤ f' y - f' x)
    (hslope_hi : ∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), ∀ y ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ),
      x ≤ y → f' y - f' x ≤ A * lam * (y - x)) :
    ‖∑ n ∈ Icc a b, ePhase (f n)‖ ≤
      40 * A * ((((b - a + 1 : ℕ) : ℝ) * √lam) + 1 / √lam) := by
  have hL_pos : (0 : ℝ) < ((b - a + 1 : ℕ) : ℝ) := by positivity
  -- Trivial case: `lam ≥ 1 / 16` ⇒ `√lam ≥ 1 / 4` ⇒ `L ≤ 4 * L * √lam`!
  by_cases hlam_big : (1 : ℝ) / 16 ≤ lam
  · have hsqrt : (1 : ℝ) / 4 ≤ √lam := by
      rw [Real.le_sqrt (by norm_num) hlam.le]; norm_num; exact hlam_big
    calc ‖∑ n ∈ Icc a b, ePhase (f n)‖
        ≤ ∑ n ∈ Icc a b, ‖ePhase (f n)‖ := norm_sum_le _ _
      _ = ((b - a + 1 : ℕ) : ℝ) := by
          simp_rw [norm_ePhase]; rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : b + 1 - a = b - a + 1)
      _ ≤ 4 * (((b - a + 1 : ℕ) : ℝ) * √lam) := by nlinarith
      _ ≤ 40 * A * ((((b - a + 1 : ℕ) : ℝ) * √lam) + 1 / √lam) := by
          have h1 : 0 ≤ ((b - a + 1 : ℕ) : ℝ) * √lam := by positivity
          have h2 : 0 ≤ 1 / √lam := by positivity
          nlinarith
  -- Main case: `0 < lam < 1 / 16`, so `θ := √lam < 1 / 4`!
  push Not at hlam_big
  set θ : ℝ := √lam
  have hθ_pos : 0 < θ := Real.sqrt_pos.2 hlam
  have hθ_lt : θ < 1 / 4 := by
    have h1 : √lam < √(1 / 16 : ℝ) := Real.sqrt_lt_sqrt hlam.le hlam_big
    have h2 : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hθ_sq : θ ^ 2 = lam := Real.sq_sqrt hlam.le
  -- `f'` is monotone on `[a, b + 1]`
  have hf'_mono : ∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), ∀ y ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ),
      x ≤ y → f' x ≤ f' y := fun x hx y hy hxy => by
    have := hslope_lo x hx y hy hxy; nlinarith
  -- MVT on `[n, n + 1]` gives `f' n ≤ f (n + 1) - f n ≤ f' (n + 1)`
  have hdiff_bounds : ∀ n ∈ Icc a b,
      f' (n : ℝ) ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ∧
      f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ≤ f' ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have ha_le : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.1 hn).1
    have hb_le : ((n + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right (mem_Icc.1 hn).2 1
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn f (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun x hx =>
      (hderiv x ⟨ha_le.trans hx.1, hx.2.trans hb_le⟩).continuousAt.continuousWithinAt
    have hdiff_on : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt f (f' x) x := fun x hx =>
      hderiv x ⟨ha_le.trans hx.1.le, hx.2.le.trans hb_le⟩
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff_on
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hceq
    rw [← hceq]
    exact ⟨hf'_mono (n : ℝ) ⟨ha_le, by linarith⟩ c ⟨ha_le.trans hc.1.le, hc.2.le.trans hb_le⟩ hc.1.le,
      hf'_mono c ⟨ha_le.trans hc.1.le, hc.2.le.trans hb_le⟩ ((n + 1 : ℕ) : ℝ) ⟨by linarith, hb_le⟩ hc.2.le⟩
  -- Monotonicity of `n ↦ f (n + 1) - f n`: for `n₁ < n₂`, `f (n₁ + 1) - f n₁ ≤ f' (n₁ + 1) ≤ f' n₂ ≤ f (n₂ + 1) - f n₂`!
  have hΔ_mono : ∀ n₁ ∈ Icc a b, ∀ n₂ ∈ Icc a b, n₁ ≤ n₂ →
      f ((n₁ + 1 : ℕ) : ℝ) - f (n₁ : ℝ) ≤ f ((n₂ + 1 : ℕ) : ℝ) - f (n₂ : ℝ) := by
    intro n₁ hn₁ n₂ hn₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have h1 := (hdiff_bounds n₁ hn₁).2
      have h2 := (hdiff_bounds n₂ hn₂).1
      have hmid : f' ((n₁ + 1 : ℕ) : ℝ) ≤ f' (n₂ : ℝ) := by
        refine hf'_mono _ ⟨by exact_mod_cast (by have := (mem_Icc.1 hn₁).1; omega : a ≤ n₁ + 1),
            by exact_mod_cast Nat.add_le_add_right (mem_Icc.1 hn₁).2 1⟩
          _ ⟨by exact_mod_cast (mem_Icc.1 hn₂).1, by exact_mod_cast (by have := (mem_Icc.1 hn₂).2; omega : n₂ ≤ b + 1)⟩
          (by exact_mod_cast (by omega : n₁ + 1 ≤ n₂))
      linarith
  -- Partition `Icc a b` by integer part `m = ⌊f'(n)⌋ : ℤ`
  set m_lo : ℤ := ⌊f' (a : ℝ)⌋
  set m_hi : ℤ := ⌊f' (b : ℝ)⌋
  have hmap : ∀ n ∈ Icc a b, ⌊f' (n : ℝ)⌋ ∈ Icc m_lo m_hi := fun n hn => by
    rw [mem_Icc]
    have ha_le : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.1 hn).1
    have hn_le : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_Icc.1 hn).2
    have hb1 : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨Int.floor_mono (hf'_mono _ ⟨le_rfl, by linarith⟩ _ ⟨ha_le, hn_le.trans hb1⟩ ha_le),
      Int.floor_mono (hf'_mono _ ⟨ha_le, hn_le.trans hb1⟩ _ ⟨by linarith, hb1⟩ hn_le)⟩
  -- Bound the contribution of each fiber `S m := (Icc a b).filter (fun n => ⌊f'(n)⌋ = m)` by `10 / θ`!
  have hfiber_bd : ∀ m ∈ Icc m_lo m_hi,
      ‖∑ n ∈ (Icc a b).filter (fun n : ℕ => ⌊f' (n : ℝ)⌋ = m), ePhase (f n)‖ ≤ 10 / θ := by
    intro m _
    set S : Finset ℕ := (Icc a b).filter (fun n : ℕ => ⌊f' (n : ℝ)⌋ = m)
    -- Split `S` into `S_mid = {n ∈ S | m + θ ≤ f'(n) ∧ f'(n + 1) ≤ m + 1 - θ}` and `S_edge = S \ S_mid`!
    set S_mid : Finset ℕ := S.filter (fun n : ℕ => (m : ℝ) + θ ≤ f' (n : ℝ) ∧ f' ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 - θ)
    set S_left : Finset ℕ := S.filter (fun n : ℕ => f' (n : ℝ) < (m : ℝ) + θ)
    set S_right : Finset ℕ := S.filter (fun n : ℕ => (m : ℝ) + 1 - θ < f' ((n + 1 : ℕ) : ℝ))
    have hS_sub : S ⊆ S_mid ∪ (S_left ∪ S_right) := by
      intro n hn
      simp only [S_mid, S_left, S_right, mem_union, mem_filter]
      by_cases h1 : (m : ℝ) + θ ≤ f' (n : ℝ)
      · by_cases h2 : f' ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 - θ
        · exact Or.inl ⟨hn, h1, h2⟩
        · push Not at h2; exact Or.inr (Or.inr ⟨hn, h2⟩)
      · push Not at h1; exact Or.inr (Or.inl ⟨hn, h1⟩)
    -- Bound `#S_left ≤ θ / lam + 1` and `#S_right ≤ θ / lam + 2`!
    have hcard_left : (S_left.card : ℝ) ≤ 1 / θ + 1 := by
      by_cases hne : S_left.Nonempty
      · set u := S_left.min' hne
        set v := S_left.max' hne
        have hu_mem : u ∈ S_left := S_left.min'_mem hne
        have hv_mem : v ∈ S_left := S_left.max'_mem hne
        have hu_le_v : u ≤ v := S_left.min'_le v hv_mem
        have hsub_uv : S_left ⊆ Icc u v := fun n hn => mem_Icc.2 ⟨S_left.min'_le n hn, S_left.le_max' n hn⟩
        have hcard1 : (S_left.card : ℝ) ≤ ((v - u + 1 : ℕ) : ℝ) := by
          have := Finset.card_le_card hsub_uv; rw [Nat.card_Icc] at this
          have hvu1 : v + 1 - u = v - u + 1 := by omega
          rw [hvu1] at this; exact_mod_cast this
        have hu_S : u ∈ S := (mem_filter.1 hu_mem).1
        have hv_S : v ∈ S := (mem_filter.1 hv_mem).1
        have hu_fl : (m : ℝ) ≤ f' (u : ℝ) := by
          have h := Int.floor_le (f' (u : ℝ)); rw [(mem_filter.1 hu_S).2] at h; exact h
        have hv_lt : f' (v : ℝ) < (m : ℝ) + θ := (mem_filter.1 hv_mem).2
        have hu_Icc := mem_Icc.1 (mem_filter.1 hu_S).1
        have hv_Icc := mem_Icc.1 (mem_filter.1 hv_S).1
        have hslope := hslope_lo (u : ℝ) ⟨by exact_mod_cast hu_Icc.1, by exact_mod_cast (by omega : u ≤ b + 1)⟩
          (v : ℝ) ⟨by exact_mod_cast hv_Icc.1, by exact_mod_cast (by omega : v ≤ b + 1)⟩ (by exact_mod_cast hu_le_v)
        have hvu : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub hu_le_v
        have hdiff_le : (v : ℝ) - (u : ℝ) ≤ θ / lam := by
          rw [le_div_iff₀ hlam]; linarith
        have hθ_div : θ / lam = 1 / θ := by rw [← hθ_sq]; field_simp [hθ_pos.ne']
        rw [Nat.cast_add, Nat.cast_one, hvu] at hcard1
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hcard_right : (S_right.card : ℝ) ≤ 1 / θ + 2 := by
      by_cases hne : S_right.Nonempty
      · set u := S_right.min' hne
        set v := S_right.max' hne
        have hu_mem : u ∈ S_right := S_right.min'_mem hne
        have hv_mem : v ∈ S_right := S_right.max'_mem hne
        have hu_le_v : u ≤ v := S_right.min'_le v hv_mem
        have hsub_uv : S_right ⊆ Icc u v := fun n hn => mem_Icc.2 ⟨S_right.min'_le n hn, S_right.le_max' n hn⟩
        have hcard1 : (S_right.card : ℝ) ≤ ((v - u + 1 : ℕ) : ℝ) := by
          have := Finset.card_le_card hsub_uv; rw [Nat.card_Icc] at this
          have hvu1 : v + 1 - u = v - u + 1 := by omega
          rw [hvu1] at this; exact_mod_cast this
        by_cases huv1 : v ≤ u + 1
        · have : ((v - u + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : v - u + 1 ≤ 2)
          have : (0 : ℝ) ≤ 1 / θ := by positivity
          linarith
        · push Not at huv1
          have hu_S : u ∈ S := (mem_filter.1 hu_mem).1
          have hv_S : v ∈ S := (mem_filter.1 hv_mem).1
          have hu1_gt : (m : ℝ) + 1 - θ < f' ((u + 1 : ℕ) : ℝ) := (mem_filter.1 hu_mem).2
          have hv_lt : f' (v : ℝ) < (m : ℝ) + 1 := by
            have h := Int.lt_floor_add_one (f' (v : ℝ)); rw [(mem_filter.1 hv_S).2] at h; exact_mod_cast h
          have hu_Icc := mem_Icc.1 (mem_filter.1 hu_S).1
          have hv_Icc := mem_Icc.1 (mem_filter.1 hv_S).1
          have hslope := hslope_lo ((u + 1 : ℕ) : ℝ) ⟨by exact_mod_cast (by omega : a ≤ u + 1), by exact_mod_cast (by omega : u + 1 ≤ b + 1)⟩
            (v : ℝ) ⟨by exact_mod_cast hv_Icc.1, by exact_mod_cast (by omega : v ≤ b + 1)⟩ (by exact_mod_cast (by omega : u + 1 ≤ v))
          have hvu : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub hu_le_v
          have hdiff_le : (v : ℝ) - ((u + 1 : ℕ) : ℝ) ≤ θ / lam := by
            rw [le_div_iff₀ hlam]; linarith
          have hθ_div : θ / lam = 1 / θ := by rw [← hθ_sq]; field_simp [hθ_pos.ne']
          rw [Nat.cast_add, Nat.cast_one, hvu] at hcard1
          push_cast at hdiff_le
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; positivity
    -- Bound `‖∑ n ∈ S_mid, ePhase (f n)‖ ≤ 2 / θ` via `kusmin_landau` on `g(x) = f(x) - m * x`!
    have hmid_bd : ‖∑ n ∈ S_mid, ePhase (f n)‖ ≤ 2 / θ := by
      by_cases hne : S_mid.Nonempty
      · set u := S_mid.min' hne
        set v := S_mid.max' hne
        have hu_mem : u ∈ S_mid := S_mid.min'_mem hne
        have hv_mem : v ∈ S_mid := S_mid.max'_mem hne
        -- Show `S_mid = Icc u v` by monotonicity of `f'`!
        have hSmid_eq : S_mid = Icc u v := by
          ext n
          constructor
          · intro hn; exact mem_Icc.2 ⟨S_mid.min'_le n hn, S_mid.le_max' n hn⟩
          · intro hn
            rw [mem_Icc] at hn
            have hu_S := (mem_filter.1 hu_mem).1
            have hv_S := (mem_filter.1 hv_mem).1
            have hu_Icc := mem_Icc.1 (mem_filter.1 hu_S).1
            have hv_Icc := mem_Icc.1 (mem_filter.1 hv_S).1
            have hn_Icc : n ∈ Icc a b := mem_Icc.2 ⟨hu_Icc.1.trans hn.1, hn.2.trans hv_Icc.2⟩
            have hfu_le : f' (u : ℝ) ≤ f' (n : ℝ) :=
              hf'_mono _ ⟨by exact_mod_cast hu_Icc.1, by exact_mod_cast (by omega : u ≤ b + 1)⟩
                _ ⟨by exact_mod_cast (mem_Icc.1 hn_Icc).1, by exact_mod_cast (by omega : n ≤ b + 1)⟩ (by exact_mod_cast hn.1)
            have hfn_le : f' (n : ℝ) ≤ f' (v : ℝ) :=
              hf'_mono _ ⟨by exact_mod_cast (mem_Icc.1 hn_Icc).1, by exact_mod_cast (by omega : n ≤ b + 1)⟩
                _ ⟨by exact_mod_cast hv_Icc.1, by exact_mod_cast (by omega : v ≤ b + 1)⟩ (by exact_mod_cast hn.2)
            have hfn1_le : f' ((n + 1 : ℕ) : ℝ) ≤ f' ((v + 1 : ℕ) : ℝ) :=
              hf'_mono _ ⟨by exact_mod_cast (by have := (mem_Icc.1 hn_Icc).1; omega : a ≤ n + 1),
                  by exact_mod_cast (by have := (mem_Icc.1 hn_Icc).2; omega : n + 1 ≤ b + 1)⟩
                _ ⟨by exact_mod_cast (by omega : a ≤ v + 1), by exact_mod_cast (by omega : v + 1 ≤ b + 1)⟩
                (by exact_mod_cast Nat.add_le_add_right hn.2 1)
            have hfl_u : ⌊f' (u : ℝ)⌋ = m := (mem_filter.1 hu_S).2
            have hfl_v : ⌊f' (v : ℝ)⌋ = m := (mem_filter.1 hv_S).2
            have hfl_n : ⌊f' (n : ℝ)⌋ = m := le_antisymm
              (hfl_v ▸ Int.floor_mono hfn_le) (hfl_u ▸ Int.floor_mono hfu_le)
            exact mem_filter.2 ⟨mem_filter.2 ⟨hn_Icc, hfl_n⟩,
              (mem_filter.1 hu_mem).2.1.trans hfu_le, hfn1_le.trans (mem_filter.1 hv_mem).2.2⟩
        rw [hSmid_eq]
        let g : ℝ → ℝ := fun x => f x - (m : ℝ) * x
        have he_eq : ∀ n ∈ Icc u v, ePhase (f n) = ePhase (g n) := fun n _ => by
          have : f (n : ℝ) = g (n : ℝ) + ((m * (n : ℤ) : ℤ) : ℝ) := by dsimp [g]; push_cast; ring
          rw [this, ePhase_int_add]
        rw [Finset.sum_congr rfl he_eq]
        refine kusmin_landau hθ_pos ?_ ?_ ?_
        · intro n hn
          have hn_mid : n ∈ S_mid := hSmid_eq ▸ hn
          have hn_ab : n ∈ Icc a b := (mem_filter.1 (mem_filter.1 hn_mid).1).1
          have h1 := (hdiff_bounds n hn_ab).1
          have h2 := (mem_filter.1 hn_mid).2.1
          dsimp [g]; push_cast at h1 ⊢; linarith
        · intro n hn
          have hn_mid : n ∈ S_mid := hSmid_eq ▸ hn
          have hn_ab : n ∈ Icc a b := (mem_filter.1 (mem_filter.1 hn_mid).1).1
          have h1 := (hdiff_bounds n hn_ab).2
          have h2 := (mem_filter.1 hn_mid).2.2
          dsimp [g]; push_cast at h1 h2 ⊢; linarith
        · intro n₁ hn₁ n₂ hn₂ h12
          have h1_ab : n₁ ∈ Icc a b := (mem_filter.1 (mem_filter.1 (hSmid_eq ▸ hn₁)).1).1
          have h2_ab : n₂ ∈ Icc a b := (mem_filter.1 (mem_filter.1 (hSmid_eq ▸ hn₂)).1).1
          have h1 := hΔ_mono n₁ h1_ab n₂ h2_ab h12
          dsimp [g]; push_cast at h1 ⊢; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, norm_zero]; positivity
    -- Combine `S_mid` and `S \ S_mid ⊆ S_left ∪ S_right`!
    have hsplit_S : S = S_mid ∪ (S \ S_mid) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hrem_sub : S \ S_mid ⊆ S_left ∪ S_right := fun n hn => by
      rw [Finset.mem_sdiff] at hn
      rcases mem_union.1 (hS_sub hn.1) with hm | hlr
      · exact (hn.2 hm).elim
      · exact hlr
    have hrem_bd : ‖∑ n ∈ S \ S_mid, ePhase (f n)‖ ≤ (S_left.card : ℝ) + (S_right.card : ℝ) := by
      calc ‖∑ n ∈ S \ S_mid, ePhase (f n)‖
          ≤ ∑ n ∈ S \ S_mid, ‖ePhase (f n)‖ := norm_sum_le _ _
        _ = ((S \ S_mid).card : ℝ) := by simp [norm_ePhase]
        _ ≤ ((S_left ∪ S_right).card : ℝ) := by exact_mod_cast Finset.card_le_card hrem_sub
        _ ≤ (S_left.card : ℝ) + (S_right.card : ℝ) := by exact_mod_cast Finset.card_union_le S_left S_right
    rw [hsplit_S, Finset.sum_union Finset.disjoint_sdiff]
    have h3 : (3 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ_pos]; linarith
    have h0θ : (0 : ℝ) ≤ 1 / θ := by positivity
    calc ‖∑ n ∈ S_mid, ePhase (f n) + ∑ n ∈ S \ S_mid, ePhase (f n)‖
        ≤ ‖∑ n ∈ S_mid, ePhase (f n)‖ + ‖∑ n ∈ S \ S_mid, ePhase (f n)‖ := norm_add_le _ _
      _ ≤ 2 / θ + ((1 / θ + 1) + (1 / θ + 2)) := add_le_add hmid_bd (hrem_bd.trans (add_le_add hcard_left hcard_right))
      _ = 4 * (1 / θ) + 3 := by ring
      _ ≤ 10 * (1 / θ) := by linarith
      _ = 10 / θ := by ring
  -- Sum over all fibers `m ∈ Icc m_lo m_hi`!
  have hcard_m : ((Icc m_lo m_hi).card : ℝ) ≤ A * lam * ((b - a + 1 : ℕ) : ℝ) + 2 := by
    have hle_m : m_lo ≤ m_hi := Int.floor_mono (hf'_mono _ ⟨le_rfl, by exact_mod_cast (by omega : a ≤ b + 1)⟩
      _ ⟨by exact_mod_cast hab, by exact_mod_cast (by omega : b ≤ b + 1)⟩ (by exact_mod_cast hab))
    have hcard_eq : ((Icc m_lo m_hi).card : ℝ) = ((m_hi - m_lo : ℤ) : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ m_hi + 1 - m_lo := by omega
      have hcast : ((Int.toNat (m_hi + 1 - m_lo) : ℕ) : ℤ) = m_hi + 1 - m_lo := Int.toNat_of_nonneg hnn
      have hcastR : ((Int.toNat (m_hi + 1 - m_lo) : ℕ) : ℝ) = ((m_hi + 1 - m_lo : ℤ) : ℝ) := by exact_mod_cast hcast
      rw [hcastR]; push_cast; ring
    rw [hcard_eq]
    have h1 : ((m_hi : ℝ) - (m_lo : ℝ)) ≤ (f' (b : ℝ) - f' (a : ℝ)) + 1 := by
      have hhi : (m_hi : ℝ) ≤ f' (b : ℝ) := Int.floor_le _
      have hlo : f' (a : ℝ) < (m_lo : ℝ) + 1 := Int.lt_floor_add_one _
      linarith
    have h2 : f' (b : ℝ) - f' (a : ℝ) ≤ A * lam * ((b : ℝ) - (a : ℝ)) :=
      hslope_hi _ ⟨le_rfl, by exact_mod_cast (by omega : a ≤ b + 1)⟩
        _ ⟨by exact_mod_cast hab, by exact_mod_cast (by omega : b ≤ b + 1)⟩ (by exact_mod_cast hab)
    have hba : (b : ℝ) - (a : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hab]; linarith
    have h3 : A * lam * ((b : ℝ) - (a : ℝ)) ≤ A * lam * ((b - a + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    rw [Int.cast_sub]; linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc ‖∑ m ∈ Icc m_lo m_hi, ∑ n ∈ (Icc a b).filter (fun n : ℕ => ⌊f' (n : ℝ)⌋ = m), ePhase (f n)‖
      ≤ ∑ m ∈ Icc m_lo m_hi, ‖∑ n ∈ (Icc a b).filter (fun n : ℕ => ⌊f' (n : ℝ)⌋ = m), ePhase (f n)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc m_lo m_hi, (10 / θ) := Finset.sum_le_sum hfiber_bd
    _ = ((Icc m_lo m_hi).card : ℝ) * (10 / θ) := by simp
    _ ≤ (A * lam * ((b - a + 1 : ℕ) : ℝ) + 2) * (10 / θ) := mul_le_mul_of_nonneg_right hcard_m (by positivity)
    _ = 10 * A * (((b - a + 1 : ℕ) : ℝ) * θ) + 20 * (1 / θ) := by
        rw [← hθ_sq]; field_simp [hθ_pos.ne']; ring
    _ ≤ 40 * A * ((((b - a + 1 : ℕ) : ℝ) * θ) + 1 / θ) := by
        have h1 : 0 ≤ ((b - a + 1 : ℕ) : ℝ) * θ := by positivity
        have h2 : 0 ≤ 1 / θ := by positivity
        nlinarith

/-! ### Section 3: Weyl–van der Corput `A`-Process (Differencing Lemma) -/

/-- **Weyl–van der Corput `A`-process**:
for any `z : ℕ → ℂ` with `‖z n‖ ≤ 1`, integers `a ≤ b`, and `1 ≤ H`,
`‖∑ n ∈ Icc a b, z n‖ ^ 2 ≤ 2 * (L + H) * (L / H) + 4 * (L + H) / H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * conj (z n)‖`
where `L = b - a + 1`. -/
theorem weyl_differencing (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) {a b H : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hH : 1 ≤ H) :
    let L : ℝ := ((b - a + 1 : ℕ) : ℝ)
    ‖∑ n ∈ Icc a b, z n‖ ^ 2 ≤
      2 * (L + (H : ℝ)) * L / (H : ℝ) +
      (4 * (L + (H : ℝ)) / (H : ℝ)) *
        ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
  intro L
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  let z' : ℕ → ℂ := fun n => if n ∈ Icc a b then z n else 0
  have hshift : ((H : ℝ) : ℂ) * (∑ n ∈ Icc a b, z n) =
      ∑ m ∈ Icc a (b + H - 1), ∑ j ∈ range H, if j ≤ m then z' (m - j) else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ range H,
        ∑ m ∈ Icc a (b + H - 1), (if j ≤ m then z' (m - j) else 0) = ∑ n ∈ Icc a b, z n := by
      intro j hj
      have hj_lt : j < H := mem_range.1 hj
      have hsub : Icc (a + j) (b + j) ⊆ Icc a (b + H - 1) := fun m hm => by
        rw [mem_Icc] at hm ⊢; omega
      rw [← Finset.sum_subset hsub (fun m hm1 hm2 => by
        rw [mem_Icc] at hm1 hm2
        split_ifs with hjm
        · have hnot : m - j ∉ Icc a b := fun h => by rw [mem_Icc] at h; apply hm2; omega
          simp only [z', ite_eq_right (fun h => (hnot h).elim)]
        · rfl)]
      symm
      refine Finset.sum_bij (fun n _ => n + j) ?_ ?_ ?_ ?_
      · intro n hn; rw [mem_Icc] at hn ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [mem_Icc] at hm; exact ⟨m - j, mem_Icc.2 (by omega), by omega⟩
      · intro n hn
        have h1 : j ≤ n + j := by omega
        have h2 : n + j - j = n := by omega
        simp only [h1, ite_true, h2, z', hn]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  let T : ℕ → ℂ := fun m => ∑ j ∈ range H, if j ≤ m then z' (m - j) else 0
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Icc a b, z n‖ ^ 2 ≤
      (L + (H : ℝ)) * ∑ m ∈ Icc a (b + H - 1), ‖T m‖ ^ 2 := by
    have hnorm_lhs : (H : ℝ) * ‖∑ n ∈ Icc a b, z n‖ = ‖∑ m ∈ Icc a (b + H - 1), T m‖ := by
      rw [← hshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH_pos.le]
    have hcs_real : (∑ m ∈ Icc a (b + H - 1), ‖T m‖) ^ 2 ≤
        ((Icc a (b + H - 1)).card : ℝ) * ∑ m ∈ Icc a (b + H - 1), ‖T m‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Icc a (b + H - 1)) (fun _ => (1 : ℝ)) (fun m => ‖T m‖)
      simpa using h
    have hcard_le : ((Icc a (b + H - 1)).card : ℝ) ≤ L + (H : ℝ) := by
      rw [Nat.card_Icc]; dsimp [L]
      have : b + H - 1 + 1 - a ≤ (b - a + 1) + H := by omega
      exact_mod_cast this
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Icc a b, z n‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ Icc a b, z n‖) ^ 2 := by ring
      _ = ‖∑ m ∈ Icc a (b + H - 1), T m‖ ^ 2 := by rw [hnorm_lhs]
      _ ≤ (∑ m ∈ Icc a (b + H - 1), ‖T m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Icc a (b + H - 1)).card : ℝ) * ∑ m ∈ Icc a (b + H - 1), ‖T m‖ ^ 2 := hcs_real
      _ ≤ (L + (H : ℝ)) * ∑ m ∈ Icc a (b + H - 1), ‖T m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hexpand : ∑ m ∈ Icc a (b + H - 1), ‖T m‖ ^ 2 ≤
      (H : ℝ) * L + 2 * (H : ℝ) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
    have hsq_eq : ∀ m ∈ Icc a (b + H - 1),
        ‖T m‖ ^ 2 = ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ((if j₁ ≤ m then z' (m - j₁) else 0) * starRingEnd ℂ (if j₂ ≤ m then z' (m - j₂) else 0)).re := by
      intro m _
      have h1 : ((‖T m‖ ^ 2 : ℝ) : ℂ) = T m * starRingEnd ℂ (T m) := by rw [Complex.mul_conj, Complex.sq_norm]
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re] at hre
      rw [hre]; dsimp [T]; rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j₁ _ => by rw [Complex.re_sum]
    rw [Finset.sum_congr rfl hsq_eq, Finset.sum_comm]
    have hswap2 : ∑ j₁ ∈ range H, ∑ m ∈ Icc a (b + H - 1), ∑ j₂ ∈ range H,
          ((if j₁ ≤ m then z' (m - j₁) else 0) * starRingEnd ℂ (if j₂ ≤ m then z' (m - j₂) else 0)).re =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, ∑ m ∈ Icc a (b + H - 1),
          ((if j₁ ≤ m then z' (m - j₁) else 0) * starRingEnd ℂ (if j₂ ≤ m then z' (m - j₂) else 0)).re :=
      Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hswap2]
    have hpair_bd : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H,
        ∑ m ∈ Icc a (b + H - 1),
          ((if j₁ ≤ m then z' (m - j₁) else 0) * starRingEnd ℂ (if j₂ ≤ m then z' (m - j₂) else 0)).re ≤
        if j₁ = j₂ then L
        else ‖∑ n ∈ Icc a (b - (max j₁ j₂ - min j₁ j₂)),
          z (n + (max j₁ j₂ - min j₁ j₂)) * starRingEnd ℂ (z n)‖ := by
      intro j₁ hj₁ j₂ hj₂
      have hj1_lt : j₁ < H := mem_range.1 hj₁
      have hj2_lt : j₂ < H := mem_range.1 hj₂
      by_cases heq : j₁ = j₂
      · subst heq; simp only [ite_true]
        have hsub : Icc (a + j₁) (b + j₁) ⊆ Icc a (b + H - 1) := fun m hm => by rw [mem_Icc] at hm ⊢; omega
        have hrew : ∑ m ∈ Icc a (b + H - 1),
            ((if j₁ ≤ m then z' (m - j₁) else 0) * starRingEnd ℂ (if j₁ ≤ m then z' (m - j₁) else 0)).re =
            ∑ m ∈ Icc (a + j₁) (b + j₁), ‖z (m - j₁)‖ ^ 2 := by
          rw [← Finset.sum_subset hsub (fun m hm1 hm2 => by
            rw [mem_Icc] at hm1 hm2
            split_ifs with hjm
            · have hnot : m - j₁ ∉ Icc a b := fun h => by rw [mem_Icc] at h; apply hm2; omega
              simp only [z', ite_eq_right (fun h => (hnot h).elim), zero_mul, Complex.zero_re]
            · simp)]
          refine Finset.sum_congr rfl fun m hm => by
            rw [mem_Icc] at hm
            have hjm : j₁ ≤ m := by omega
            have hmem : m - j₁ ∈ Icc a b := mem_Icc.2 (by omega)
            simp only [hjm, ite_true, z', hmem, Complex.mul_conj,
              Complex.ofReal_re, Complex.sq_norm]
        rw [hrew]
        calc ∑ m ∈ Icc (a + j₁) (b + j₁), ‖z (m - j₁)‖ ^ 2
            ≤ ∑ _m ∈ Icc (a + j₁) (b + j₁), (1 : ℝ) := Finset.sum_le_sum fun m _ => by
              have := hz (m - j₁); nlinarith [norm_nonneg (z (m - j₁))]
          _ = L := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; dsimp [L]
              congr 1; omega
      · simp only [heq, ite_false]
        have hord : ∀ (u v : ℕ), u < H → v < H → u < v →
            ∑ m ∈ Icc a (b + H - 1),
              ((if u ≤ m then z' (m - u) else 0) * starRingEnd ℂ (if v ≤ m then z' (m - v) else 0)) =
            ∑ n ∈ Icc a (b - (v - u)), z (n + (v - u)) * starRingEnd ℂ (z n) := by
          intro u v hu hv huv
          set h := v - u
          have hsub : Icc (a + v) (b + u) ⊆ Icc a (b + H - 1) := fun m hm => by rw [mem_Icc] at hm ⊢; omega
          rw [← Finset.sum_subset hsub (fun m hm1 hm2 => by
            rw [mem_Icc] at hm1 hm2
            split_ifs with hum hvm
            · by_cases h1 : m - u ∈ Icc a b
              · have h2 : m - v ∉ Icc a b := fun h2 => by rw [mem_Icc] at h1 h2; apply hm2; omega
                simp only [z', ite_eq_right (fun h => (h2 h).elim), map_zero, mul_zero]
              · simp only [z', ite_eq_right (fun h => (h1 h).elim), zero_mul]
            · simp
            · simp
            · simp)]
          symm
          refine Finset.sum_bij (fun n _ => n + v) ?_ ?_ ?_ ?_
          · intro n hn; rw [mem_Icc] at hn ⊢; omega
          · intro _ _ _ _ h1; omega
          · intro m hm; rw [mem_Icc] at hm; exact ⟨m - v, mem_Icc.2 (by omega), by omega⟩
          · intro n hn
            rw [mem_Icc] at hn
            have h1 : u ≤ n + v := by omega
            have h2 : v ≤ n + v := by omega
            have h3 : n + h ∈ Icc a b := mem_Icc.2 (by omega)
            have h4 : n ∈ Icc a b := mem_Icc.2 (by omega)
            have h5 : n + v - u = n + h := by omega
            have h6 : n + v - v = n := by omega
            simp only [h1, h2, ite_true, h5, h6, z', h3, h4]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [max_eq_right hlt.le, min_eq_left hlt.le, ← Complex.re_sum, hord j₁ j₂ hj1_lt hj2_lt hlt]
          exact Complex.re_le_norm _
        · rw [max_eq_left hgt.le, min_eq_right hgt.le]
          have hconj_re : ∀ m, ((if j₁ ≤ m then z' (m - j₁) else 0) * starRingEnd ℂ (if j₂ ≤ m then z' (m - j₂) else 0)).re =
              ((if j₂ ≤ m then z' (m - j₂) else 0) * starRingEnd ℂ (if j₁ ≤ m then z' (m - j₁) else 0)).re := fun m => by
            have h1 : starRingEnd ℂ ((if j₁ ≤ m then z' (m - j₁) else 0) * starRingEnd ℂ (if j₂ ≤ m then z' (m - j₂) else 0)) =
                (if j₂ ≤ m then z' (m - j₂) else 0) * starRingEnd ℂ (if j₁ ≤ m then z' (m - j₁) else 0) := by
              rw [map_mul, starRingEnd_self_apply, mul_comm]
            rw [← Complex.conj_re, h1]
          simp_rw [hconj_re]
          rw [← Complex.re_sum, hord j₂ j₁ hj2_lt hj1_lt hgt]
          exact Complex.re_le_norm _
    refine (Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hpair_bd j₁ hj₁ j₂ hj₂).trans ?_
    rw [← Finset.sum_product']
    have hsplit : range H ×ˢ range H =
        ((range H ×ˢ range H).filter (fun p => p.1 = p.2)) ∪
        ((range H ×ˢ range H).filter (fun p => p.1 ≠ p.2)) := by
      ext p; simp only [mem_union, mem_filter]; tauto
    have hdisj : Disjoint ((range H ×ˢ range H).filter (fun p => p.1 = p.2))
        ((range H ×ˢ range H).filter (fun p => p.1 ≠ p.2)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
    rw [hsplit, Finset.sum_union hdisj]
    have hdiag : ∑ p ∈ (range H ×ˢ range H).filter (fun p => p.1 = p.2),
        (if p.1 = p.2 then L else ‖∑ n ∈ Icc a (b - (max p.1 p.2 - min p.1 p.2)),
          z (n + (max p.1 p.2 - min p.1 p.2)) * starRingEnd ℂ (z n)‖) = (H : ℝ) * L := by
      have h1 : ∀ p ∈ (range H ×ˢ range H).filter (fun p => p.1 = p.2),
          (if p.1 = p.2 then L else ‖∑ n ∈ Icc a (b - (max p.1 p.2 - min p.1 p.2)),
            z (n + (max p.1 p.2 - min p.1 p.2)) * starRingEnd ℂ (z n)‖) = L := fun p hp => by
        rw [ite_eq_left (mem_filter.1 hp).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hbij : ((range H ×ˢ range H).filter (fun p => p.1 = p.2)).card = H := by
        have heq : (range H ×ˢ range H).filter (fun p => p.1 = p.2) = (range H).image (fun j => (j, j)) := by
          ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_range, mem_image]
          exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ => ⟨x, hx, by ext <;> [rfl; exact hxy]⟩,
                 by rintro ⟨j, hj, h⟩; cases h; exact ⟨⟨hj, hj⟩, rfl⟩⟩
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
      exact_mod_cast hbij
    have hoff : ∑ p ∈ (range H ×ˢ range H).filter (fun p => p.1 ≠ p.2),
        (if p.1 = p.2 then L else ‖∑ n ∈ Icc a (b - (max p.1 p.2 - min p.1 p.2)),
          z (n + (max p.1 p.2 - min p.1 p.2)) * starRingEnd ℂ (z n)‖) ≤
        2 * (H : ℝ) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
      have h1 : ∀ p ∈ (range H ×ˢ range H).filter (fun p => p.1 ≠ p.2),
          (if p.1 = p.2 then L else ‖∑ n ∈ Icc a (b - (max p.1 p.2 - min p.1 p.2)),
            z (n + (max p.1 p.2 - min p.1 p.2)) * starRingEnd ℂ (z n)‖) =
          ‖∑ n ∈ Icc a (b - (max p.1 p.2 - min p.1 p.2)),
            z (n + (max p.1 p.2 - min p.1 p.2)) * starRingEnd ℂ (z n)‖ := fun p hp =>
        ite_eq_right (mem_filter.1 hp).2
      rw [Finset.sum_congr rfl h1]
      have hmap : ∀ p ∈ (range H ×ˢ range H).filter (fun p => p.1 ≠ p.2), max p.1 p.2 - min p.1 p.2 ∈ Ico 1 H := by
        rintro ⟨x, y⟩ hp
        simp only [mem_filter, mem_product, mem_range, mem_Ico] at hp ⊢; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      have hcard_h : (((range H ×ˢ range H).filter (fun p => p.1 ≠ p.2)).filter
          (fun p => max p.1 p.2 - min p.1 p.2 = h)).card ≤ 2 * H := by
        have hsub : ((range H ×ˢ range H).filter (fun p => p.1 ≠ p.2)).filter
            (fun p => max p.1 p.2 - min p.1 p.2 = h) ⊆
            (range H).image (fun j => (j, j + h)) ∪ (range H).image (fun j => (j + h, j)) := by
          rintro ⟨x, y⟩ hp
          simp only [mem_filter, mem_product, mem_range, mem_union, mem_image] at hp ⊢
          rcases lt_or_gt_of_ne hp.1.2 with hlt | hgt
          · left; exact ⟨x, hp.1.1.1, by ext; rfl; omega⟩
          · right; exact ⟨y, hp.1.1.2, by ext; omega; rfl⟩
        calc _ ≤ ((range H).image (fun j => (j, j + h)) ∪ (range H).image (fun j => (j + h, j))).card :=
              Finset.card_le_card hsub
          _ ≤ ((range H).image (fun j => (j, j + h))).card + ((range H).image (fun j => (j + h, j))).card :=
              Finset.card_union_le _ _
          _ ≤ (range H).card + (range H).card := add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * H := by rw [Finset.card_range]; omega
      have hconst : ∑ p ∈ ((range H ×ˢ range H).filter (fun p => p.1 ≠ p.2)).filter
            (fun p => max p.1 p.2 - min p.1 p.2 = h),
            ‖∑ n ∈ Icc a (b - (max p.1 p.2 - min p.1 p.2)),
              z (n + (max p.1 p.2 - min p.1 p.2)) * starRingEnd ℂ (z n)‖ =
          ((((range H ×ˢ range H).filter (fun p => p.1 ≠ p.2)).filter
            (fun p => max p.1 p.2 - min p.1 p.2 = h)).card : ℝ) *
            ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
        have h2 : ∀ p ∈ ((range H ×ˢ range H).filter (fun p => p.1 ≠ p.2)).filter
              (fun p => max p.1 p.2 - min p.1 p.2 = h),
            ‖∑ n ∈ Icc a (b - (max p.1 p.2 - min p.1 p.2)),
              z (n + (max p.1 p.2 - min p.1 p.2)) * starRingEnd ℂ (z n)‖ =
            ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := fun p hp => by rw [(mem_filter.1 hp).2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_h) (norm_nonneg _)
    linarith
  have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Icc a b, z n‖ ^ 2 ≤
      (L + (H : ℝ)) * ((H : ℝ) * L + 2 * (H : ℝ) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖) :=
    hCS.trans (mul_le_mul_of_nonneg_left hexpand (by positivity))
  have hdiv := div_le_div_of_nonneg_right hcomb (sq_nonneg (H : ℝ))
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hH_pos.ne')] at hdiv
  have hrhs : (L + (H : ℝ)) * ((H : ℝ) * L + 2 * (H : ℝ) *
        ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖) / (H : ℝ) ^ 2 ≤
      2 * (L + (H : ℝ)) * L / (H : ℝ) +
      (4 * (L + (H : ℝ)) / (H : ℝ)) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
    have heq : (L + (H : ℝ)) * ((H : ℝ) * L + 2 * (H : ℝ) *
        ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖) / (H : ℝ) ^ 2 =
        (L + (H : ℝ)) * L / (H : ℝ) +
        (2 * (L + (H : ℝ)) / (H : ℝ)) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
      field_simp [hH_pos.ne']
    rw [heq]
    have h1 : 0 ≤ (L + (H : ℝ)) * L / (H : ℝ) := by positivity
    have h2 : 0 ≤ (L + (H : ℝ)) / (H : ℝ) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have h1' : (L + (H : ℝ)) * L / (H : ℝ) ≤ 2 * (L + (H : ℝ)) * L / (H : ℝ) := by
      rw [show 2 * (L + (H : ℝ)) * L / (H : ℝ) = 2 * ((L + (H : ℝ)) * L / (H : ℝ)) by ring]; linarith
    have h2' : 2 * (L + (H : ℝ)) / (H : ℝ) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ ≤
        4 * (L + (H : ℝ)) / (H : ℝ) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
      have ha : 2 * (L + (H : ℝ)) / (H : ℝ) = 2 * ((L + (H : ℝ)) / (H : ℝ)) := by ring
      have hb : 4 * (L + (H : ℝ)) / (H : ℝ) = 4 * ((L + (H : ℝ)) / (H : ℝ)) := by ring
      rw [ha, hb]; linarith
    linarith
  exact hdiv.trans hrhs

/-! ### Section 4: Inductive `q`-Step van der Corput Bound and Pure Zeta Polynomials -/

/-- Elementary `q`-step derivative chain on `(0, ∞)` (avoiding `ContDiffOn` / boundary issues):
`HasDerivChain q f D` asserts that `D` is the `(q + 2)`-th derivative of `f` on `(0, ∞)`. -/
def HasDerivChain : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | 0, f, D => ∃ f' : ℝ → ℝ, (∀ x > 0, HasDerivAt f (f' x) x) ∧ (∀ x > 0, HasDerivAt f' (D x) x)
  | q + 1, f, D => ∃ f' : ℝ → ℝ, (∀ x > 0, HasDerivAt f (f' x) x) ∧ HasDerivChain q f' D

lemma HasDerivChain.neg {q : ℕ} {f D : ℝ → ℝ} (h : HasDerivChain q f D) :
    HasDerivChain q (fun x => -f x) (fun x => -D x) := by
  induction q generalizing f D with
  | zero =>
    obtain ⟨f', hf, hf'⟩ := h
    exact ⟨fun x => -f' x, fun x hx => (hf x hx).neg, fun x hx => (hf' x hx).neg⟩
  | succ q ih =>
    obtain ⟨f', hf, hrest⟩ := h
    exact ⟨fun x => -f' x, fun x hx => (hf x hx).neg, ih hrest⟩

lemma HasDerivChain.shift {q : ℕ} {f D : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hc : HasDerivChain q f D) :
    HasDerivChain q (fun x => f (x + h)) (fun x => D (x + h)) := by
  induction q generalizing f D with
  | zero =>
    obtain ⟨f', hf, hf'⟩ := hc
    exact ⟨fun x => f' (x + h),
      fun x hx => (hf (x + h) (by linarith)).comp_add_const x h,
      fun x hx => (hf' (x + h) (by linarith)).comp_add_const x h⟩
  | succ q ih =>
    obtain ⟨f', hf, hrest⟩ := hc
    exact ⟨fun x => f' (x + h),
      fun x hx => (hf (x + h) (by linarith)).comp_add_const x h,
      ih hrest⟩

lemma HasDerivChain.sub {q : ℕ} {f₁ f₂ D₁ D₂ : ℝ → ℝ}
    (h₁ : HasDerivChain q f₁ D₁) (h₂ : HasDerivChain q f₂ D₂) :
    HasDerivChain q (fun x => f₁ x - f₂ x) (fun x => D₁ x - D₂ x) := by
  induction q generalizing f₁ f₂ D₁ D₂ with
  | zero =>
    obtain ⟨g₁, hf₁, hg₁⟩ := h₁
    obtain ⟨g₂, hf₂, hg₂⟩ := h₂
    exact ⟨fun x => g₁ x - g₂ x, fun x hx => (hf₁ x hx).sub (hf₂ x hx), fun x hx => (hg₁ x hx).sub (hg₂ x hx)⟩
  | succ q ih =>
    obtain ⟨g₁, hf₁, hr₁⟩ := h₁
    obtain ⟨g₂, hf₂, hr₂⟩ := h₂
    exact ⟨fun x => g₁ x - g₂ x, fun x hx => (hf₁ x hx).sub (hf₂ x hx), ih hr₁ hr₂⟩

/-- Step down a `(q + 1)`-chain to a `q`-chain on `f(x + h) - f(x)` with derivative bounds multiplied by `h`. -/
lemma HasDerivChain.diff_step {q : ℕ} {f D : ℝ → ℝ} {a b h F A : ℝ}
    (ha : 0 < a) (hh : 0 < h)
    (hc : HasDerivChain (q + 1) f D)
    (hlo : ∀ x ∈ Set.Icc a (b + h), F ≤ D x)
    (hhi : ∀ x ∈ Set.Icc a (b + h), D x ≤ A * F) :
    ∃ D' : ℝ → ℝ, HasDerivChain q (fun x => f (x + h) - f x) D' ∧
      (∀ x ∈ Set.Icc a b, h * F ≤ D' x) ∧ (∀ x ∈ Set.Icc a b, D' x ≤ A * (h * F)) := by
  have hextract : ∀ (r : ℕ) (u E : ℝ → ℝ), HasDerivChain (r + 1) u E →
      ∃ G : ℝ → ℝ, HasDerivChain r u G ∧ ∀ x > 0, HasDerivAt G (E x) x := by
    intro r
    induction r with
    | zero =>
      intro u E ⟨u', hu, ⟨u'', hu', hu''⟩⟩
      exact ⟨u'', ⟨u', hu, hu'⟩, hu''⟩
    | succ r ih =>
      intro u E ⟨u', hu, hr⟩
      obtain ⟨G, hG_chain, hG_deriv⟩ := ih u' E hr
      exact ⟨G, ⟨u', hu, hG_chain⟩, hG_deriv⟩
  obtain ⟨G, hG_chain, hG_deriv⟩ := hextract q f D hc
  refine ⟨fun x => G (x + h) - G x, (hG_chain.shift hh.le).sub hG_chain, ?_, ?_⟩
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hcont : ContinuousOn G (Set.Icc x (x + h)) := fun y hy =>
      (hG_deriv y (lt_of_lt_of_le hx_pos hy.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo x (x + h), HasDerivAt G (D y) y := fun y hy =>
      hG_deriv y (lt_trans hx_pos hy.1)
    obtain ⟨c, hc_mem, hceq⟩ := exists_hasDerivAt_eq_slope G D (by linarith : x < x + h) hcont hdiff
    rw [show x + h - x = h by ring, eq_div_iff hh.ne'] at hceq
    have hD_ge : F ≤ D c := hlo c ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans (by linarith [hx.2])⟩
    dsimp only; rw [← hceq]; nlinarith
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hcont : ContinuousOn G (Set.Icc x (x + h)) := fun y hy =>
      (hG_deriv y (lt_of_lt_of_le hx_pos hy.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo x (x + h), HasDerivAt G (D y) y := fun y hy =>
      hG_deriv y (lt_trans hx_pos hy.1)
    obtain ⟨c, hc_mem, hceq⟩ := exists_hasDerivAt_eq_slope G D (by linarith : x < x + h) hcont hdiff
    rw [show x + h - x = h by ring, eq_div_iff hh.ne'] at hceq
    have hD_le : D c ≤ A * F := hhi c ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans (by linarith [hx.2])⟩
    dsimp only; rw [← hceq]; nlinarith

/-- Explicit derivative chain for `x ↦ c * log x` on `(0, ∞)`:
its `(q + 2)`-th derivative is `(-1)^(q + 1) * c * (q + 1)! * x ^ (-(q + 2 : ℤ))`. -/
lemma hasDerivChain_mul_log (q : ℕ) (c : ℝ) :
    HasDerivChain q (fun x => c * log x)
      (fun x => (-1 : ℝ) ^ (q + 1) * c * ((Nat.factorial (q + 1) : ℕ) : ℝ) * x ^ (-(q + 2 : ℤ))) := by
  have hpow_chain : ∀ (r k : ℕ) (α : ℝ), 1 ≤ k →
      HasDerivChain r (fun x => α * x ^ (-(k : ℤ)))
        (fun x => (-1 : ℝ) ^ (r + 2) * α *
          ((Nat.factorial (k + r + 1) : ℕ) : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ) *
          x ^ (-(k + r + 2 : ℤ))) := by
    intro r
    induction r with
    | zero =>
      intro k α hk
      refine ⟨fun x => α * (-(k : ℤ) : ℝ) * x ^ (-(k + 1 : ℤ)), ?_, ?_⟩
      · intro x hx
        have h1 := (hasDerivAt_zpow (-(k : ℤ)) x (Or.inl hx.ne')).const_mul α
        refine h1.congr_deriv ?_
        have : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]; push_cast; ring
      · intro x hx
        have h1 := (hasDerivAt_zpow (-(k + 1 : ℤ)) x (Or.inl hx.ne')).const_mul (α * (-(k : ℤ) : ℝ))
        refine h1.congr_deriv ?_
        have hsub : -(k + 1 : ℤ) - 1 = -(k + 0 + 2 : ℤ) := by ring
        rw [hsub]
        have hfac : (Nat.factorial (k + 0 + 1) : ℝ) = ((k : ℝ) + 1) * (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          have h1 : 1 + m + 0 + 1 = (m + 1) + 1 := by omega
          have h2 : 1 + m - 1 = m := by omega
          rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hne : ((Nat.factorial (k - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
        rw [hfac]; field_simp [hne]; push_cast; ring
    | succ r ih =>
      intro k α hk
      refine ⟨fun x => (α * (-(k : ℤ) : ℝ)) * x ^ (-((k + 1 : ℕ) : ℤ)), ?_, ?_⟩
      · intro x hx
        have h1 := (hasDerivAt_zpow (-(k : ℤ)) x (Or.inl hx.ne')).const_mul α
        refine h1.congr_deriv ?_
        have : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]; push_cast; ring
      · have hstep := ih (k + 1) (α * (-(k : ℤ) : ℝ)) (by omega)
        have hEq : (fun x : ℝ => (-1 : ℝ) ^ (r + 2) * (α * (-(k : ℤ) : ℝ)) *
            ((Nat.factorial (k + 1 + r + 1) : ℕ) : ℝ) / ((Nat.factorial (k + 1 - 1) : ℕ) : ℝ) *
            x ^ (-((k + 1 : ℕ) + r + 2 : ℤ))) =
          (fun x : ℝ => (-1 : ℝ) ^ (r + 1 + 2) * α *
            ((Nat.factorial (k + (r + 1) + 1) : ℕ) : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ) *
            x ^ (-((k : ℤ) + ((r + 1 : ℕ) : ℤ) + 2))) := by
          ext x
          have hidx1 : k + 1 + r + 1 = k + (r + 1) + 1 := by omega
          have hidx2 : k + 1 - 1 = k := by omega
          have hidx3 : -(((k + 1 : ℕ) : ℤ) + (r : ℤ) + 2) = -((k : ℤ) + ((r + 1 : ℕ) : ℤ) + 2) := by push_cast; ring
          have hfac_k : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
            rw [show 1 + m = m + 1 by omega, Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hne1 : ((Nat.factorial (k - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
          rw [hidx1, hidx2, hidx3, hfac_k]
          rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]
          field_simp [hk0, hne1]; push_cast; ring
        rw [← hEq]
        exact hstep
  cases q with
  | zero =>
    refine ⟨fun x => c * x⁻¹, fun x hx => (Real.hasDerivAt_log hx.ne').const_mul c, fun x hx => ?_⟩
    have h1 := (hasDerivAt_zpow (-1 : ℤ) x (Or.inl hx.ne')).const_mul c
    have hEq : (fun x : ℝ => c * x⁻¹) = fun x : ℝ => c * x ^ (-1 : ℤ) := by ext x; simp
    rw [hEq]
    refine h1.congr_deriv ?_
    simp [Nat.factorial_one]
  | succ q =>
    refine ⟨fun x => c * x ^ (-(1 : ℤ)), fun x hx => ?_, ?_⟩
    · have h1 := (Real.hasDerivAt_log hx.ne').const_mul c
      simpa [zpow_neg_one] using h1
    · have hstep := hpow_chain q 1 c le_rfl
      have hEq : (fun x : ℝ => (-1 : ℝ) ^ (q + 2) * c * ((Nat.factorial (1 + q + 1) : ℕ) : ℝ) /
            ((Nat.factorial (1 - 1) : ℕ) : ℝ) * x ^ (-((1 : ℕ) + q + 2 : ℤ))) =
          (fun x : ℝ => (-1 : ℝ) ^ (q + 1 + 1) * c * ((Nat.factorial (q + 1 + 1) : ℕ) : ℝ) *
            x ^ (-((q + 1 : ℕ) + 2 : ℤ))) := by
        ext x
        have h1 : 1 + q + 1 = q + 1 + 1 := by omega
        have h2 : -((1 : ℕ) + (q : ℤ) + 2) = -(((q + 1 : ℕ) : ℤ) + 2) := by push_cast; ring
        rw [h1, h2]; simp [Nat.factorial_zero]
      rw [← hEq]
      exact hstep

/-- **Inductive `q`-step van der Corput power-saving theorem**:
for every `q : ℕ`, there exist `δ > 0` and `C > 0` such that for all `1 ≤ A`, `1 ≤ a ≤ b`
with `L := (b - a + 1 : ℝ) ≥ 16`, and every `f, D : ℝ → ℝ` with `HasDerivChain q f D` and
`F ≤ D x ≤ A * F` on `[a, b + 1]` where `L ^ (-7/4 : ℝ) ≤ F ≤ L ^ (-1/2 + 1 / 2^(q + 2))`,
we have `‖∑ n ∈ Icc a b, ePhase (f n)‖ ≤ C * A * L ^ (1 - δ)`. -/
theorem van_der_corput_iter (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℕ} {f D : ℝ → ℝ} {F A : ℝ},
      1 ≤ a → a ≤ b → 16 ≤ ((b - a + 1 : ℕ) : ℝ) → 1 ≤ A →
      ((b - a + 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 4) ≤ F →
      F ≤ ((b - a + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2))) →
      HasDerivChain q f D →
      (∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), F ≤ D x) →
      (∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), D x ≤ A * F) →
      ‖∑ n ∈ Icc a b, ePhase (f n)‖ ≤ C * A * ((b - a + 1 : ℕ) : ℝ) ^ (1 - δ) := by
  induction q with
  | zero =>
    refine ⟨1 / 8, by norm_num, le_rfl, 80, by norm_num, ?_⟩
    intro a b f D F A ha hab hL16 hA hF_lo hF_hi hc hlo hhi
    set L : ℝ := ((b - a + 1 : ℕ) : ℝ)
    have hL_pos : 0 < L := by linarith
    have hF_pos : 0 < F := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) hF_lo
    obtain ⟨f', hf, hf'⟩ := hc
    have hslope : ∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), ∀ y ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ),
        x ≤ y → F * (y - x) ≤ f' y - f' x ∧ f' y - f' x ≤ A * F * (y - x) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast ha) hx.1
        have hcont : ContinuousOn f' (Set.Icc x y) := fun u hu =>
          (hf' u (lt_of_lt_of_le hx_pos hu.1)).continuousAt.continuousWithinAt
        have hdiff : ∀ u ∈ Set.Ioo x y, HasDerivAt f' (D u) u := fun u hu =>
          hf' u (lt_trans hx_pos hu.1)
        obtain ⟨c, hc_mem, hceq⟩ := exists_hasDerivAt_eq_slope f' D hlt hcont hdiff
        rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hceq
        have hc_in : c ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ) := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans hy.2⟩
        rw [← hceq]
        exact ⟨mul_le_mul_of_nonneg_right (hlo c hc_in) (sub_nonneg.2 hxy),
               mul_le_mul_of_nonneg_right (hhi c hc_in) (sub_nonneg.2 hxy)⟩
    have h2 := van_der_corput_second_deriv hab hF_pos hA
      (fun x hx => hf x (lt_of_lt_of_le (by exact_mod_cast ha) hx.1))
      (fun x hx y hy hxy => (hslope x hx y hy hxy).1)
      (fun x hx y hy hxy => (hslope x hx y hy hxy).2)
    have hsqrt_F : √F ≤ L ^ (-(1 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow]
      have hhi' : F ≤ L ^ (-(1 : ℝ) / 4) := by convert hF_hi using 2; norm_num
      calc F ^ ((1 : ℝ) / 2) ≤ (L ^ (-(1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hF_pos.le hhi' (by norm_num)
        _ = L ^ (-(1 : ℝ) / 8) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
    have hinv_sqrt_F : 1 / √F ≤ L ^ ((7 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, one_div]
      have h1 : (L ^ (-(7 : ℝ) / 4)) ^ ((1 : ℝ) / 2) ≤ F ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hF_lo (by norm_num)
      rw [← Real.rpow_mul hL_pos.le, show (-(7 : ℝ) / 4) * ((1 : ℝ) / 2) = -((7 : ℝ) / 8) by norm_num,
        Real.rpow_neg hL_pos.le] at h1
      exact (inv_le_comm₀ (Real.rpow_pos_of_pos hF_pos _) (by positivity)).2 h1
    have hL78 : L * √F ≤ L ^ (1 - (1 : ℝ) / 8) := by
      calc L * √F ≤ L * L ^ (-(1 : ℝ) / 8) := mul_le_mul_of_nonneg_left hsqrt_F hL_pos.le
        _ = L ^ (1 : ℝ) * L ^ (-(1 : ℝ) / 8) := by rw [Real.rpow_one]
        _ = L ^ (1 - (1 : ℝ) / 8) := by rw [← Real.rpow_add hL_pos]; ring_nf
    have hL78_eq : L ^ ((7 : ℝ) / 8) = L ^ (1 - (1 : ℝ) / 8) := by congr 1; norm_num
    calc ‖∑ n ∈ Icc a b, ePhase (f n)‖
        ≤ 40 * A * (L * √F + 1 / √F) := h2
      _ ≤ 40 * A * (L ^ (1 - (1 : ℝ) / 8) + L ^ (1 - (1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (add_le_add hL78 (hL78_eq ▸ hinv_sqrt_F)) (by positivity)
      _ = 80 * A * L ^ (1 - (1 : ℝ) / 8) := by ring
  | succ q ih =>
    obtain ⟨δ_q, hδq_pos, hδq_le, C_q, hCq_pos, hIH⟩ := ih
    set β : ℝ := (1 : ℝ) / ((2 : ℝ) ^ (q + 3))
    have hβ_pos : 0 < β := by positivity
    have hβ_le : β ≤ 1 / 8 := by
      dsimp [β]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (q + 3) := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (q + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    set δ' : ℝ := min (δ_q / 2) (β / 2)
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
    have hδ'_le : δ' ≤ 1 / 8 := (min_le_left _ _).trans (by linarith)
    set L_thr : ℝ := (64 : ℝ) ^ (2 ^ (q + 3))
    set C' : ℝ := max (L_thr ^ δ') (√(56 + 16 * C_q))
    refine ⟨δ', hδ'_pos, hδ'_le, C', lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _), ?_⟩
    intro a b f D F A ha hab hL16 hA hF_lo hF_hi hc hlo hhi
    set L : ℝ := ((b - a + 1 : ℕ) : ℝ)
    have hL_pos : 0 < L := by linarith
    by_cases hL_small : L < L_thr
    · calc ‖∑ n ∈ Icc a b, ePhase (f n)‖
          ≤ ∑ n ∈ Icc a b, ‖ePhase (f n)‖ := norm_sum_le _ _
        _ = L := by
            simp_rw [norm_ePhase]; rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            dsimp [L]; exact_mod_cast (by omega : b + 1 - a = b - a + 1)
        _ = L ^ δ' * L ^ (1 - δ') := by rw [← Real.rpow_add hL_pos]; simp
        _ ≤ L_thr ^ δ' * L ^ (1 - δ') := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hL_pos.le hL_small.le hδ'_pos.le) (Real.rpow_nonneg hL_pos.le _)
        _ ≤ C' * A * L ^ (1 - δ') := by
            have h1 : L_thr ^ δ' ≤ C' := le_max_left _ _
            have h2 : C' ≤ C' * A := le_mul_of_one_le_right (by positivity) hA
            exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hL_pos.le _)
    push Not at hL_small
    set H : ℕ := ⌊L ^ β⌋₊
    have hLβ_ge64 : 64 ≤ L ^ β := by
      have h1 : L_thr ^ β ≤ L ^ β := Real.rpow_le_rpow (by positivity) hL_small hβ_pos.le
      have h2 : L_thr ^ β = 64 := by
        dsimp [L_thr, β]
        rw [← Real.rpow_natCast (64 : ℝ), ← Real.rpow_mul (by norm_num)]
        have hne : ((2 : ℝ) ^ (q + 3)) ≠ 0 := by positivity
        have hmul : (((2 ^ (q + 3) : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ (q + 3)) = 1 := by push_cast; field_simp [hne]
        rw [hmul, Real.rpow_one]
      linarith
    have hH_pos : 1 ≤ H := (Nat.one_le_floor_iff _).2 (by linarith)
    have hH_ge4 : 4 ≤ H := (Nat.le_floor_iff (by positivity)).2 (by norm_num; linarith)
    have hH_le : (H : ℝ) ≤ L ^ β := Nat.floor_le (by positivity)
    have hH_ge_half : L ^ β / 2 ≤ (H : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ β)]
    have hH_le_quarterL : (H : ℝ) ≤ L / 4 := by
      have hLβ_le : L ^ β ≤ L / 4 := by
        have h1 : L ^ β ≤ L ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ_le
        have h4 : (4 : ℝ) ≤ L ^ ((7 : ℝ) / 8) := by
          have h16 : (16 : ℝ) ^ ((7 : ℝ) / 8) ≤ L ^ ((7 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
          have h4_le : (4 : ℝ) ≤ (16 : ℝ) ^ ((7 : ℝ) / 8) := by
            have : (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith
        have hmul := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 8))
        rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one] at hmul
        linarith
      linarith
    have hweyl := weyl_differencing (fun n => ePhase (f n)) (fun n => by rw [norm_ePhase]) ha hab hH_pos
    -- For `h ∈ Ico 4 H`, apply IH; for `h ∈ {1, 2, 3}`, bound trivially by `L`!
    have hinner_ge4 : ∀ h ∈ Ico 4 H,
        ‖∑ n ∈ Icc a (b - h), ePhase (f ((n + h : ℕ) : ℝ)) * starRingEnd ℂ (ePhase (f n))‖ ≤
        C_q * A * L ^ (1 - δ_q) := by
      intro h hh
      have hh4 : 4 ≤ h := (mem_Ico.1 hh).1
      have hh_pos : 0 < h := by omega
      have hh_ltH : h < H := (mem_Ico.1 hh).2
      have hL64 : 64 ≤ L := by
        have : L ^ β ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one L)
        linarith
      have hh_le_ba : h ≤ b - a := by
        have h1 : (h : ℝ) ≤ L / 4 := (by exact_mod_cast hh_ltH.le : (h : ℝ) ≤ H).trans hH_le_quarterL
        have h2 : ((b - a : ℕ) : ℝ) = L - 1 := by dsimp [L]; rw [Nat.cast_add, Nat.cast_one]; ring
        have : (h : ℝ) ≤ ((b - a : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      set Lh : ℝ := (((b - h) - a + 1 : ℕ) : ℝ)
      have hLh_le : Lh ≤ L := by dsimp [Lh, L]; exact_mod_cast (by omega : b - h - a + 1 ≤ b - a + 1)
      have hLh_ge_half : L / 2 ≤ Lh := by
        have h1 : (h : ℝ) ≤ L / 4 := (by exact_mod_cast hh_ltH.le : (h : ℝ) ≤ H).trans hH_le_quarterL
        have h2 : Lh + (h : ℝ) = L := by
          dsimp [Lh, L]; have : b - h - a + 1 + h = b - a + 1 := by omega
          exact_mod_cast this
        linarith
      have hLh16 : 16 ≤ Lh := by linarith
      have ha_le_bh : a ≤ b - h := by omega
      have hrew : ∀ n ∈ Icc a (b - h),
          ePhase (f ((n + h : ℕ) : ℝ)) * starRingEnd ℂ (ePhase (f n)) =
          ePhase (f ((n : ℝ) + (h : ℝ)) - f (n : ℝ)) := fun n _ => by rw [Nat.cast_add, ePhase_sub]
      rw [Finset.sum_congr rfl hrew]
      have hb_h : ((b - h + 1 : ℕ) : ℝ) + (h : ℝ) = ((b + 1 : ℕ) : ℝ) := by
        have : b - h + 1 + h = b + 1 := by omega
        exact_mod_cast this
      obtain ⟨D', hD'_chain, hD'_lo, hD'_hi⟩ := hc.diff_step (a := (a : ℝ)) (b := ((b - h + 1 : ℕ) : ℝ))
        (h := (h : ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hh_pos)
        (fun x hx => hlo x (by rwa [hb_h] at hx)) (fun x hx => hhi x (by rwa [hb_h] at hx))
      have hF'_lo : Lh ^ (-(7 : ℝ) / 4) ≤ (h : ℝ) * F := by
        have h274 : (2 : ℝ) ^ ((7 : ℝ) / 4) ≤ 4 := by
          have h1 : (2 : ℝ) ^ ((7 : ℝ) / 4) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at h1; exact h1
        have h1 : Lh ^ (-(7 : ℝ) / 4) ≤ (L / 2) ^ (-(7 : ℝ) / 4) := by
          rw [show -(7 : ℝ) / 4 = -((7 : ℝ) / 4) by ring, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) hLh_ge_half (by norm_num))
        have h2 : (L / 2) ^ (-(7 : ℝ) / 4) = (2 : ℝ) ^ ((7 : ℝ) / 4) * L ^ (-(7 : ℝ) / 4) := by
          rw [show -(7 : ℝ) / 4 = -((7 : ℝ) / 4) by ring, Real.rpow_neg (by positivity),
            Real.div_rpow hL_pos.le (by norm_num), inv_div, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
        have hh4R : (4 : ℝ) ≤ h := by exact_mod_cast hh4
        have hF_nn : 0 ≤ F := le_trans (by positivity) hF_lo
        calc Lh ^ (-(7 : ℝ) / 4) ≤ (2 : ℝ) ^ ((7 : ℝ) / 4) * L ^ (-(7 : ℝ) / 4) := h2 ▸ h1
          _ ≤ 4 * L ^ (-(7 : ℝ) / 4) := mul_le_mul_of_nonneg_right h274 (by positivity)
          _ ≤ (h : ℝ) * F := mul_le_mul hh4R hF_lo (by positivity) (by positivity)
      have hF'_hi : (h : ℝ) * F ≤ Lh ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2))) := by
        have hh_le_Lβ : (h : ℝ) ≤ L ^ β := (by exact_mod_cast hh_ltH.le : (h : ℝ) ≤ H).trans hH_le
        have hF_nn : 0 ≤ F := le_trans (by positivity) hF_lo
        have hsum_exp : β + (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 3))) =
            -(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2)) := by
          dsimp [β]; rw [pow_succ]; field_simp [pow_ne_zero (q + 2) (by norm_num : (2 : ℝ) ≠ 0)]; ring
        have hneg_exp : -(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2)) ≤ 0 := by
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (q + 2) := by
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (q + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have : (1 : ℝ) / ((2 : ℝ) ^ (q + 2)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
          linarith
        calc (h : ℝ) * F
            ≤ L ^ β * L ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 3))) :=
              mul_le_mul hh_le_Lβ hF_hi hF_nn (by positivity)
          _ = L ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2))) := by rw [← Real.rpow_add hL_pos, hsum_exp]
          _ ≤ Lh ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2))) := by
              set α : ℝ := -(-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2)))
              have hα_nn : 0 ≤ α := by dsimp [α]; linarith
              have hexp_eq : -(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2)) = -α := by dsimp [α]; ring
              have h1 := Real.rpow_neg hL_pos.le α
              have h2 := Real.rpow_neg (by linarith : 0 ≤ Lh) α
              rw [hexp_eq, h1, h2]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith : 0 < Lh) α)
                (Real.rpow_le_rpow (by linarith) hLh_le hα_nn)
      have hres := hIH ha ha_le_bh hLh16 hA hF'_lo hF'_hi hD'_chain hD'_lo hD'_hi
      exact hres.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hLh_le (by linarith)) (by positivity))
    -- Sum over `h ∈ Ico 1 H = {1, 2, 3} ∪ Ico 4 H`!
    have hsum_Ico : ∑ h ∈ Ico 1 H, ‖∑ n ∈ Icc a (b - h), ePhase (f ((n + h : ℕ) : ℝ)) * starRingEnd ℂ (ePhase (f n))‖ ≤
        3 * L + (H : ℝ) * (C_q * A * L ^ (1 - δ_q)) := by
      have hH4 : 4 ≤ H := hH_ge4
      have hsplit : Ico 1 H = Ico 1 4 ∪ Ico 4 H := by
        ext h; simp only [mem_Ico, mem_union]; omega
      have hdisj : Disjoint (Ico 1 4) (Ico 4 H) := by
        rw [Finset.disjoint_left]; intro h h1 h2; rw [mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have h13 : ∑ h ∈ Ico 1 4, ‖∑ n ∈ Icc a (b - h), ePhase (f ((n + h : ℕ) : ℝ)) * starRingEnd ℂ (ePhase (f n))‖ ≤ 3 * L := by
        calc _ ≤ ∑ _h ∈ Ico 1 4, L := Finset.sum_le_sum fun h _ => by
              calc _ ≤ ∑ n ∈ Icc a (b - h), ‖ePhase (f ((n + h : ℕ) : ℝ)) * starRingEnd ℂ (ePhase (f n))‖ := norm_sum_le _ _
                _ = ((Icc a (b - h)).card : ℝ) := by simp [norm_ePhase]
                _ ≤ L := by
                    rw [Nat.card_Icc]; dsimp [L]
                    exact_mod_cast (by omega : b - h + 1 - a ≤ b - a + 1)
          _ = 3 * L := by simp [Nat.card_Ico]
      have h4H : ∑ h ∈ Ico 4 H, ‖∑ n ∈ Icc a (b - h), ePhase (f ((n + h : ℕ) : ℝ)) * starRingEnd ℂ (ePhase (f n))‖ ≤
          (H : ℝ) * (C_q * A * L ^ (1 - δ_q)) := by
        calc _ ≤ ∑ _h ∈ Ico 4 H, (C_q * A * L ^ (1 - δ_q)) := Finset.sum_le_sum hinner_ge4
          _ = ((Ico 4 H).card : ℝ) * (C_q * A * L ^ (1 - δ_q)) := by simp
          _ ≤ (H : ℝ) * (C_q * A * L ^ (1 - δ_q)) := mul_le_mul_of_nonneg_right
              (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 4) (by positivity)
      exact add_le_add h13 h4H
    -- Plug into `hweyl` and take square roots!
    have hLH_le : L + (H : ℝ) ≤ 2 * L := by linarith
    have hH_posR : (0 : ℝ) < H := by exact_mod_cast hH_pos
    have hsq_bd : ‖∑ n ∈ Icc a b, ePhase (f n)‖ ^ 2 ≤
        (56 + 16 * C_q) * A ^ 2 * (L ^ (1 - δ')) ^ 2 := by
      have hL2H : L ^ 2 / (H : ℝ) ≤ 2 * L ^ (2 - β) := by
        have h1 := div_le_div_of_nonneg_left (sq_nonneg L) (by positivity : 0 < L ^ β / 2) hH_ge_half
        have h2 : L ^ 2 / (L ^ β / 2) = 2 * L ^ (2 - β) := by
          rw [div_div_eq_mul_div, mul_comm (L ^ 2) 2, mul_div_assoc, ← Real.rpow_natCast L 2,
            ← Real.rpow_sub hL_pos]; norm_num
        exact h1.trans_eq h2
      have h2β : L ^ (2 - β) ≤ L ^ (2 - 2 * δ') :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_right (δ_q / 2) (β / 2)])
      have h2δq : L ^ (2 - δ_q) ≤ L ^ (2 - 2 * δ') :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left (δ_q / 2) (β / 2)])
      have hL2_sq : (L ^ (1 - δ')) ^ 2 = L ^ (2 - 2 * δ') := by
        rw [← Real.rpow_natCast (L ^ (1 - δ')) 2, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
      have hA_le : A ≤ A ^ 2 := by nlinarith
      have h1_le_A2 : 1 ≤ A ^ 2 := by nlinarith
      have ht1 : 2 * (L + (H : ℝ)) * L / (H : ℝ) ≤ 4 * (L ^ 2 / (H : ℝ)) := by
        rw [show 2 * (L + (H : ℝ)) * L / (H : ℝ) = (2 * (L + (H : ℝ)) * L) / (H : ℝ) by ring,
          show 4 * (L ^ 2 / (H : ℝ)) = (4 * L ^ 2) / (H : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) hH_posR.le
      have ht2 : (4 * (L + (H : ℝ)) / (H : ℝ)) * (3 * L + (H : ℝ) * (C_q * A * L ^ (1 - δ_q))) ≤
          24 * (L ^ 2 / (H : ℝ)) + 8 * C_q * A * L ^ (2 - δ_q) := by
        have h8L : 4 * (L + (H : ℝ)) / (H : ℝ) ≤ 8 * L / (H : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hH_posR.le
        have hmul := mul_le_mul_of_nonneg_right h8L (by positivity : 0 ≤ 3 * L + (H : ℝ) * (C_q * A * L ^ (1 - δ_q)))
        have hexp : (8 * L / (H : ℝ)) * (3 * L + (H : ℝ) * (C_q * A * L ^ (1 - δ_q))) =
            24 * (L ^ 2 / (H : ℝ)) + 8 * C_q * A * (L * L ^ (1 - δ_q)) := by field_simp [hH_posR.ne']; ring
        have hLL : L * L ^ (1 - δ_q) = L ^ (2 - δ_q) := by
          nth_rw 1 [← Real.rpow_one L]; rw [← Real.rpow_add hL_pos]; congr 1; ring
        rw [hexp, hLL] at hmul; exact hmul
      have h8Cq : 8 * C_q * A * L ^ (2 - δ_q) ≤ 8 * C_q * A * L ^ (2 - 2 * δ') :=
        mul_le_mul_of_nonneg_left h2δq (by positivity)
      calc ‖∑ n ∈ Icc a b, ePhase (f n)‖ ^ 2
          ≤ 2 * (L + (H : ℝ)) * L / (H : ℝ) +
              (4 * (L + (H : ℝ)) / (H : ℝ)) * (3 * L + (H : ℝ) * (C_q * A * L ^ (1 - δ_q))) :=
            hweyl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_Ico (by positivity)))
        _ ≤ 4 * (L ^ 2 / (H : ℝ)) + (24 * (L ^ 2 / (H : ℝ)) + 8 * C_q * A * L ^ (2 - δ_q)) :=
            add_le_add ht1 ht2
        _ ≤ 28 * (2 * L ^ (2 - β)) + 8 * C_q * A * L ^ (2 - δ_q) := by linarith
        _ ≤ 56 * L ^ (2 - 2 * δ') + 8 * C_q * A * L ^ (2 - 2 * δ') := by linarith
        _ ≤ (56 + 16 * C_q) * A ^ 2 * (L ^ (1 - δ')) ^ 2 := by
            rw [hL2_sq]
            have hLnn : 0 ≤ L ^ (2 - 2 * δ') := Real.rpow_nonneg hL_pos.le _
            have hcoeff : 56 + 8 * C_q * A ≤ (56 + 16 * C_q) * A ^ 2 := by
              have hc1 : 56 ≤ 56 * A ^ 2 := by linarith
              have hc2 : 8 * C_q * A ≤ 16 * C_q * A ^ 2 := by
                have : 8 * C_q * A ≤ 8 * C_q * A ^ 2 := mul_le_mul_of_nonneg_left hA_le (by positivity)
                have : 0 ≤ 8 * C_q * A ^ 2 := by positivity
                linarith
              linarith
            have := mul_le_mul_of_nonneg_right hcoeff hLnn
            linarith
    have hC'_sq : 56 + 16 * C_q ≤ C' ^ 2 := by
      have h1 : √(56 + 16 * C_q) ≤ C' := le_max_right _ _
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hsq_fin : ‖∑ n ∈ Icc a b, ePhase (f n)‖ ^ 2 ≤ (C' * A * L ^ (1 - δ')) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact hsq_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'_sq (sq_nonneg A)) (sq_nonneg _))
    exact le_of_sq_le_sq hsq_fin (by positivity)

/-- Abel summation helper for partial dyadic zeta Dirichlet polynomials:
if `‖∑ n ∈ Icc (N + 1) M, n ^ (-i u)‖ ≤ B` for every `M ∈ Icc (N + 1) K`, then
`‖∑ n ∈ Ioc N K, n ^ (-1 - i u)‖ ≤ (1 / N) * B`. -/
lemma abel_sum_zeta_dyadic {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) {u B : ℝ} (hB : 0 ≤ B)
    (hpart_bd : ∀ M ∈ Icc (N + 1) K,
      ‖∑ n ∈ Icc (N + 1) M, ((n : ℂ) ^ (-(Complex.I * (u : ℂ))))‖ ≤ B) :
    ‖∑ n ∈ Ioc N K, ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (u : ℂ)))‖ ≤ (1 / (N : ℝ)) * B := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases eq_or_lt_of_le hNK with rfl | hN_lt_K
  · simp; positivity
  let S : ℕ → ℂ := fun M => ∑ n ∈ Icc (N + 1) M, ((n : ℂ) ^ (-(Complex.I * (u : ℂ))))
  have hS_step : ∀ n ∈ Ioc N K,
      ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (u : ℂ))) =
      ((1 : ℝ) / (n : ℝ) : ℂ) * (S n - S (n - 1)) := by
    intro n hn
    have hn_gt : N < n := (mem_Ioc.1 hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hdiff : S n - S (n - 1) = (n : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
      dsimp [S]
      have hsplit : Icc (N + 1) n = insert n (Icc (N + 1) (n - 1)) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      have hnotmem : n ∉ Icc (N + 1) (n - 1) := by simp only [mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]; ring
    rw [hdiff, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
      show -(1 : ℂ) - Complex.I * (u : ℂ) = -(1 : ℂ) + (-(Complex.I * (u : ℂ))) by ring,
      mul_add, Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_log hn_pos.le,
      show ((log (n : ℝ) : ℂ)) * (-(1 : ℂ)) = ((-log (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hn_pos]
    simp [one_div]
  have habel_eq : ∑ n ∈ Ioc N K, ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (u : ℂ))) =
      ((1 : ℝ) / (K : ℝ) : ℂ) * S K +
      ∑ n ∈ Ico (N + 1) K, ((((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * S n) := by
    rw [Finset.sum_congr rfl hS_step]
    have hsplit : ∑ n ∈ Ioc N K, (((1 : ℝ) / (n : ℝ) : ℂ) * (S n - S (n - 1))) =
        (∑ n ∈ Ioc N K, ((1 : ℝ) / (n : ℝ) : ℂ) * S n) -
        (∑ n ∈ Ioc N K, ((1 : ℝ) / (n : ℝ) : ℂ) * S (n - 1)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit]
    have hIoc_eq : Ioc N K = insert K (Ico (N + 1) K) := by
      ext m; simp only [mem_Ioc, mem_insert, mem_Ico]; omega
    have hK_not : K ∉ Ico (N + 1) K := by simp
    have hsum1 : ∑ n ∈ Ioc N K, ((1 : ℝ) / (n : ℝ) : ℂ) * S n =
        ((1 : ℝ) / (K : ℝ) : ℂ) * S K +
        ∑ n ∈ Ico (N + 1) K, ((1 : ℝ) / (n : ℝ) : ℂ) * S n := by
      rw [hIoc_eq, Finset.sum_insert hK_not]
    have hsum2 : ∑ n ∈ Ioc N K, ((1 : ℝ) / (n : ℝ) : ℂ) * S (n - 1) =
        ∑ n ∈ Ico (N + 1) K, ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℂ) * S n := by
      have hIoc2 : Ioc N K = insert (N + 1) (Ioc (N + 1) K) := by
        ext m; simp only [mem_Ioc, mem_insert]; omega
      have hN1_not : N + 1 ∉ Ioc (N + 1) K := by simp
      rw [hIoc2, Finset.sum_insert hN1_not]
      have hSN : S N = 0 := by
        dsimp [S]; convert Finset.sum_empty; ext m; simp only [mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [show N + 1 - 1 = N by omega, hSN, mul_zero, zero_add]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_Ioc] at hm; rw [mem_Ico]; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [mem_Ioc] at hm₁ hm₂; omega
      · intro k hk; rw [mem_Ico] at hk; exact ⟨k + 1, mem_Ioc.2 (by omega), by omega⟩
      · intro m hm; rw [mem_Ioc] at hm; rw [show m - 1 + 1 = m by omega]
    rw [hsum1, hsum2, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring
  rw [habel_eq]
  have ht1 : ‖((1 : ℝ) / (K : ℝ) : ℂ) * S K‖ ≤ ((1 : ℝ) / (K : ℝ)) * B := by
    rw [norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hpart_bd K (mem_Icc.2 (by omega))) (by positivity)
  have ht2 : ‖∑ n ∈ Ico (N + 1) K, ((((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * S n)‖ ≤
      ((1 : ℝ) / ((N + 1 : ℕ) : ℝ) - (1 : ℝ) / (K : ℝ)) * B := by
    calc _ ≤ ∑ n ∈ Ico (N + 1) K,
          ‖((((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * S n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ico (N + 1) K, (((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * B) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_lo : N + 1 ≤ n := (mem_Ico.1 hn).1
          have hn_hi : n < K := (mem_Ico.1 hn).2
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hdiff_nn : 0 ≤ (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
            sub_nonneg.2 (one_div_le_one_div_of_le hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hpart_bd n (mem_Icc.2 (by omega))) hdiff_nn
      _ = (∑ n ∈ Ico (N + 1) K, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) * B := by
          rw [Finset.sum_mul]
      _ = ((1 : ℝ) / ((N + 1 : ℕ) : ℝ) - (1 : ℝ) / (K : ℝ)) * B := by
          congr 1
          have htele : ∀ m : ℕ, N + 1 ≤ m →
              ∑ n ∈ Ico (N + 1) m, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
              (1 : ℝ) / ((N + 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              rw [Finset.sum_Ico_succ_top hm, ih]; ring
          exact htele K (by omega)
  have hcomb : ((1 : ℝ) / (K : ℝ)) * B +
      ((1 : ℝ) / ((N + 1 : ℕ) : ℝ) - (1 : ℝ) / (K : ℝ)) * B ≤ (1 / (N : ℝ)) * B := by
    have h1 : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le hN_pos (by exact_mod_cast (by omega : N ≤ N + 1))
    nlinarith
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans hcomb)

/-- **Pure Zeta Sum van der Corput Power-Saving Bound (partial dyadic intervals)**:
for every integer `k ≥ 2`, there exist `δ > 0` and `C > 0` such that for all `2 ≤ N ≤ K ≤ 2 * N`
and all `t : ℝ` with `N ^ (1 / k : ℝ) ≤ |t| ≤ N ^ (k : ℝ)`,
`‖∑ n ∈ Ioc N K, (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ≤ C * (N : ℝ) ^ (-δ)`. -/
theorem van_der_corput_zeta_sum_Ioc (k : ℕ) (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N K : ℕ), 2 ≤ N → N ≤ K → K ≤ 2 * N → ∀ t : ℝ,
      (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ |t| → |t| ≤ (N : ℝ) ^ (k : ℝ) →
      ‖∑ n ∈ Ioc N K, ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        C * (N : ℝ) ^ (-δ) := by
  obtain ⟨δq, hδq_pos, hδq_le, Cq, hCq_pos, hCq_bd⟩ :
      ∃ (δq : ℕ → ℝ), (∀ q, 0 < δq q) ∧ (∀ q, δq q ≤ 1 / 8) ∧
        ∃ (Cq : ℕ → ℝ), (∀ q, 0 < Cq q) ∧ ∀ q {a b : ℕ} {f D : ℝ → ℝ} {F A : ℝ},
          1 ≤ a → a ≤ b → 16 ≤ ((b - a + 1 : ℕ) : ℝ) → 1 ≤ A →
          ((b - a + 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 4) ≤ F →
          F ≤ ((b - a + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2))) →
          HasDerivChain q f D →
          (∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), F ≤ D x) →
          (∀ x ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), D x ≤ A * F) →
          ‖∑ n ∈ Icc a b, ePhase (f n)‖ ≤ Cq q * A * ((b - a + 1 : ℕ) : ℝ) ^ (1 - δq q) := by
    let δq : ℕ → ℝ := fun q => Classical.choose (van_der_corput_iter q)
    have hδq : ∀ q, 0 < δq q ∧ δq q ≤ 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧ _ :=
      fun q => Classical.choose_spec (van_der_corput_iter q)
    let Cq : ℕ → ℝ := fun q => Classical.choose (hδq q).2.2
    have hCq : ∀ q, 0 < Cq q ∧ _ := fun q => Classical.choose_spec (hδq q).2.2
    exact ⟨δq, fun q => (hδq q).1, fun q => (hδq q).2.1, Cq, fun q => (hCq q).1, fun q => (hCq q).2⟩
  let S_q : Finset ℕ := range (k + 2)
  have hSq_ne : S_q.Nonempty := ⟨0, mem_range.2 (by omega)⟩
  set δ_min : ℝ := S_q.inf' hSq_ne δq
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hSq_ne).2 fun q _ => hδq_pos q
  set δ : ℝ := min ((1 : ℝ) / (2 * (k : ℝ))) (min (1 / 16) δ_min)
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) hδ_min_pos)
  have hδ16 : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  set C_max : ℝ := S_q.sup' hSq_ne Cq
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le (hCq_pos 0) (Finset.le_sup' Cq (mem_range.2 (by omega)))
  set F_fac : ℝ := ((Nat.factorial (k + 2) : ℕ) : ℝ) * (3 : ℝ) ^ (k + 4) * (2 * Real.pi)
  have hF_fac_pos : 0 < F_fac := by positivity
  set N₀ : ℝ := max 64 (F_fac ^ (16 : ℕ))
  set C_big : ℝ := max (2 * N₀ ^ δ) (8 * (max 1000 C_max) * ((3 : ℝ) ^ (k + 4)))
  refine ⟨δ, hδ_pos, C_big, by positivity, ?_⟩
  intro N K hN2 hNK hK2N t ht_lo ht_hi
  have hN_pos : (0 : ℝ) < N := by positivity
  by_cases hN_small : (N : ℝ) < N₀
  · have htriv : ‖∑ n ∈ Ioc N K, ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤ 1 := by
      calc _ ≤ ∑ n ∈ Ioc N K, ‖((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc N K, ((1 : ℝ) / (N : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_gt : N < n := (mem_Ioc.1 hn).1
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
              Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            have hre : (-(1 : ℂ) - Complex.I * (t : ℂ)).re = -1 := by simp
            rw [hre, Real.rpow_neg_one, ← one_div]
            exact one_div_le_one_div_of_le hN_pos (by exact_mod_cast hn_gt.le)
        _ ≤ 1 := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
            have hle : ((K - N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K - N ≤ N)
            calc ((K - N : ℕ) : ℝ) * (1 / (N : ℝ)) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = 1 := mul_one_div_cancel hN_pos.ne'
    have hpow : 1 ≤ C_big * (N : ℝ) ^ (-δ) := by
      have h1 : (N : ℝ) ^ δ ≤ N₀ ^ δ := Real.rpow_le_rpow hN_pos.le hN_small.le hδ_pos.le
      have h2 : N₀ ^ δ ≤ C_big := le_trans (by linarith [Real.rpow_pos_of_pos (by positivity : 0 < N₀) δ]) (le_max_left _ _)
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos δ)]
      exact h1.trans h2
    exact htriv.trans hpow
  push Not at hN_small
  have hN64 : (64 : ℝ) ≤ N := (le_max_left _ _).trans hN_small
  have hF_le_N116 : F_fac ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
    have h1 : F_fac ^ (16 : ℕ) ≤ (N : ℝ) := (le_max_right _ _).trans hN_small
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_natCast F_fac 16, ← Real.rpow_mul hF_fac_pos.le] at h2; norm_num at h2; exact h2
  set u : ℝ := |t|
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) ht_lo
  have hconj_eq : ‖∑ n ∈ Ioc N K, ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ =
      ‖∑ n ∈ Ioc N K, ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (u : ℂ)))‖ := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [show u = t from abs_of_nonneg ht0]
    · rw [show u = -t from abs_of_neg ht0, ← Complex.norm_conj, map_sum]
      congr 1; refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := (mem_Ioc.1 hn).1; omega : 0 < n)
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_sub, map_one, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [hconj_eq]
  set B : ℝ := 2 * (max 1000 C_max) * ((3 : ℝ) ^ (k + 4)) * (N : ℝ) ^ (1 - δ)
  have hB_nn : 0 ≤ B := by positivity
  have hpart_bd : ∀ M ∈ Icc (N + 1) (2 * N),
      ‖∑ n ∈ Icc (N + 1) M, ((n : ℂ) ^ (-(Complex.I * (u : ℂ))))‖ ≤ B := by
    intro M hM
    set L : ℝ := ((M - (N + 1) + 1 : ℕ) : ℝ)
    have hM_ge : N + 1 ≤ M := (mem_Icc.1 hM).1
    have hM_le : M ≤ 2 * N := (mem_Icc.1 hM).2
    have hL_leN : L ≤ (N : ℝ) := by dsimp [L]; exact_mod_cast (by omega : M - (N + 1) + 1 ≤ N)
    by_cases hL_short : L < (N : ℝ) ^ (1 - δ)
    · calc ‖∑ n ∈ Icc (N + 1) M, ((n : ℂ) ^ (-(Complex.I * (u : ℂ))))‖
          ≤ ∑ n ∈ Icc (N + 1) M, ‖((n : ℂ) ^ (-(Complex.I * (u : ℂ))))‖ := norm_sum_le _ _
        _ = L := by
            have h1 : ∀ n ∈ Icc (N + 1) M, ‖((n : ℂ) ^ (-(Complex.I * (u : ℂ))))‖ = 1 := fun n hn => by
              have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := (mem_Icc.1 hn).1; omega : 0 < n)
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            dsimp [L]; congr 1; omega
        _ ≤ (N : ℝ) ^ (1 - δ) := hL_short.le
        _ ≤ B := by
            dsimp [B]
            have h1 : (1 : ℝ) ≤ 2 * max 1000 C_max * (3 : ℝ) ^ (k + 4) := by
              have : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 4) := one_le_pow₀ (by norm_num)
              have : (1000 : ℝ) ≤ max 1000 C_max := le_max_left _ _
              nlinarith
            exact le_mul_of_one_le_left (by positivity) h1
    push Not at hL_short
    have hL_ge_N1516 : (N : ℝ) ^ ((15 : ℝ) / 16) ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hL_short
    have hL16 : 16 ≤ L := by
      have h1 : (64 : ℝ) ^ ((15 : ℝ) / 16) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) := Real.rpow_le_rpow (by norm_num) hN64 (by norm_num)
      have h2 : (16 : ℝ) ≤ (64 : ℝ) ^ ((15 : ℝ) / 16) := by
        have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
        rw [h64, ← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
        have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [h16]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have hphase_eq : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        ‖∑ n ∈ Icc (N + 1) M, ((n : ℂ) ^ (-(Complex.I * (u : ℂ))))‖ =
        ‖∑ n ∈ Icc (N + 1) M, ePhase ((sgn * u / (2 * Real.pi)) * log (n : ℝ))‖ := by
      intro sgn hsgn
      rcases hsgn with rfl | rfl
      · rw [← Complex.norm_conj, map_sum]
        congr 1; refine Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := (mem_Icc.1 hn).1; omega : 0 < n)
        dsimp [ePhase]
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj]
        congr 1; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        push_cast; field_simp [Complex.ofReal_ne_zero.2 Real.pi_pos.ne']
      · congr 1; refine Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := (mem_Icc.1 hn).1; omega : 0 < n)
        dsimp [ePhase]
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le]
        congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.2 Real.pi_pos.ne']
    -- Case A: `u ≤ N ^ (23 / 16 : ℝ)` — apply `van_der_corput_second_deriv` directly!
    by_cases hu_small : u ≤ (N : ℝ) ^ ((23 : ℝ) / 16)
    · rw [hphase_eq (-1) (Or.inr rfl)]
      set c := (-1 : ℝ) * u / (2 * Real.pi)
      obtain ⟨f', hf, hf'⟩ := hasDerivChain_mul_log 0 c
      set lam : ℝ := u / (2 * Real.pi * (3 * (N : ℝ)) ^ 2)
      have hlam_pos : 0 < lam := by positivity
      have hD_bounds : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((M + 1 : ℕ) : ℝ),
          lam ≤ (-1 : ℝ) ^ 1 * c * ((Nat.factorial 1 : ℕ) : ℝ) * x ^ (-(2 : ℤ)) ∧
          (-1 : ℝ) ^ 1 * c * ((Nat.factorial 1 : ℕ) : ℝ) * x ^ (-(2 : ℤ)) ≤ 9 * lam := by
        intro x hx
        have hx_lo : (N : ℝ) ≤ x := le_trans (by push_cast; linarith) hx.1
        have hx_pos : 0 < x := lt_of_lt_of_le hN_pos hx_lo
        have hx_hi : x ≤ 3 * (N : ℝ) := hx.2.trans (by
          have : M + 1 ≤ 3 * N := by omega
          exact_mod_cast this)
        have hval : (-1 : ℝ) ^ 1 * c * ((Nat.factorial 1 : ℕ) : ℝ) * x ^ (-(2 : ℤ)) = u / (2 * Real.pi * x ^ 2) := by
          dsimp [c]; simp [zpow_neg]; ring
        rw [hval]
        constructor
        · dsimp [lam]; exact div_le_div_of_nonneg_left hu_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_hi 2) (by positivity))
        · dsimp [lam]; rw [show 9 * (u / (2 * Real.pi * (3 * (N : ℝ)) ^ 2)) = u / (2 * Real.pi * (N : ℝ) ^ 2) by ring]
          exact div_le_div_of_nonneg_left hu_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN_pos.le hx_lo 2) (by positivity))
      have hslope : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((M + 1 : ℕ) : ℝ),
          ∀ y ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((M + 1 : ℕ) : ℝ), x ≤ y →
          lam * (y - x) ≤ f' y - f' x ∧ f' y - f' x ≤ 9 * lam * (y - x) := by
        intro x hx y hy hxy
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · simp
        · have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
          have hcont : ContinuousOn f' (Set.Icc x y) := fun z hz =>
            (hf' z (lt_of_lt_of_le hx_pos hz.1)).continuousAt.continuousWithinAt
          have hdiff : ∀ z ∈ Set.Ioo x y, HasDerivAt f' _ z := fun z hz => hf' z (lt_trans hx_pos hz.1)
          obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f' _ hlt hcont hdiff
          rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hξeq
          have hξ_in : ξ ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((M + 1 : ℕ) : ℝ) := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
          rw [← hξeq]
          have hDξ := hD_bounds ξ hξ_in
          simpa using And.intro
            (mul_le_mul_of_nonneg_right hDξ.1 (sub_nonneg.2 hxy))
            (mul_le_mul_of_nonneg_right hDξ.2 (sub_nonneg.2 hxy))
      have h2 := van_der_corput_second_deriv hM_ge hlam_pos (by norm_num : (1 : ℝ) ≤ 9)
        (fun x hx => hf x (lt_of_lt_of_le (by positivity) hx.1))
        (fun x hx y hy hxy => (hslope x hx y hy hxy).1)
        (fun x hx y hy hxy => (hslope x hx y hy hxy).2)
      have hterm1 : L * √lam ≤ (N : ℝ) ^ (1 - δ) := by
        have hlam_le : lam ≤ (N : ℝ) ^ (-(9 : ℝ) / 16) := by
          dsimp [lam]
          have h1 : 1 ≤ 2 * Real.pi * 9 := by linarith [Real.two_le_pi]
          have h2 : u / (2 * Real.pi * (3 * (N : ℝ)) ^ 2) ≤ u / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left hu_pos.le (by positivity) (by nlinarith [sq_nonneg (N : ℝ)])
          have h3 : u / (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((23 : ℝ) / 16) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hu_small (by positivity)
          have h4 : (N : ℝ) ^ ((23 : ℝ) / 16) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-(9 : ℝ) / 16) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]; norm_num
          linarith
        have hsq : √lam ≤ (N : ℝ) ^ (-(9 : ℝ) / 32) := by
          rw [Real.sqrt_eq_rpow]
          calc lam ^ ((1 : ℝ) / 2) ≤ ((N : ℝ) ^ (-(9 : ℝ) / 16)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow hlam_pos.le hlam_le (by norm_num)
            _ = (N : ℝ) ^ (-(9 : ℝ) / 32) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
        calc L * √lam ≤ (N : ℝ) * (N : ℝ) ^ (-(9 : ℝ) / 32) := mul_le_mul hL_leN hsq (Real.sqrt_nonneg _) hN_pos.le
          _ = (N : ℝ) ^ (1 - (9 : ℝ) / 32) := by nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hN_pos]; ring_nf
          _ ≤ (N : ℝ) ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hterm2 : 1 / √lam ≤ 10 * (N : ℝ) ^ (1 - δ) := by
        have hinv : 1 / √lam = √(2 * Real.pi * 9) * (N : ℝ) / √u := by
          dsimp [lam]
          rw [Real.sqrt_div hu_pos.le, one_div_div,
            show 2 * Real.pi * (3 * (N : ℝ)) ^ 2 = (2 * Real.pi * 9) * (N : ℝ) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hN_pos.le]
        rw [hinv]
        have hsq_c : √(2 * Real.pi * 9) ≤ 10 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
        have hsq_u : (N : ℝ) ^ δ ≤ √u := by
          rw [Real.sqrt_eq_rpow]
          have hδk : 2 * δ ≤ (1 : ℝ) / (k : ℝ) := by
            have hle : δ ≤ (1 : ℝ) / (2 * (k : ℝ)) := min_le_left _ _
            have heq : 2 * ((1 : ℝ) / (2 * (k : ℝ))) = (1 : ℝ) / (k : ℝ) := by field_simp [show (k : ℝ) ≠ 0 by positivity]
            linarith
          calc (N : ℝ) ^ δ = ((N : ℝ) ^ (2 * δ)) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
            _ ≤ ((N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) hδk) (by norm_num)
            _ ≤ u ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) ht_lo (by norm_num)
        have hN_div : (N : ℝ) / √u ≤ (N : ℝ) ^ (1 - δ) := by
          calc (N : ℝ) / √u ≤ (N : ℝ) / (N : ℝ) ^ δ := div_le_div_of_nonneg_left hN_pos.le (by positivity) hsq_u
            _ = (N : ℝ) ^ (1 - δ) := by nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_sub hN_pos]
        calc √(2 * Real.pi * 9) * (N : ℝ) / √u = √(2 * Real.pi * 9) * ((N : ℝ) / √u) := by ring
          _ ≤ 10 * (N : ℝ) ^ (1 - δ) := mul_le_mul hsq_c hN_div (by positivity) (by norm_num)
      calc ‖∑ n ∈ Icc (N + 1) M, ePhase ((-1 : ℝ) * u / (2 * Real.pi) * log (n : ℝ))‖
          ≤ 40 * 9 * (L * √lam + 1 / √lam) := h2
        _ ≤ 40 * 9 * ((N : ℝ) ^ (1 - δ) + 10 * (N : ℝ) ^ (1 - δ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
        _ = 3960 * (N : ℝ) ^ (1 - δ) := by ring
        _ ≤ B := by
            dsimp [B]
            have h1 : (1000 : ℝ) ≤ max 1000 C_max := le_max_left _ _
            have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 4) := by
              calc (3 : ℝ) = 3 ^ (1 : ℕ) := (pow_one 3).symm
                _ ≤ (3 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    -- Case B: `N ^ (23 / 16 : ℝ) < u ≤ N ^ k` — pick smallest `q ≥ 1` with `u ≤ N ^ (q + 23/16)`!
    push Not at hu_small
    have hex_q : ∃ q : ℕ, 1 ≤ q ∧ u ≤ (N : ℝ) ^ ((q : ℝ) + 23 / 16) :=
      ⟨k, by omega, ht_hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))⟩
    let q := Nat.find hex_q
    have hq_spec : 1 ≤ q ∧ u ≤ (N : ℝ) ^ ((q : ℝ) + 23 / 16) := Nat.find_spec hex_q
    have hq_le_k : q ≤ k := Nat.find_min' hex_q ⟨by omega, ht_hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))⟩
    have hq_gt : (N : ℝ) ^ ((q : ℝ) + 7 / 16) < u := by
      rcases eq_or_lt_of_le hq_spec.1 with h1 | hgt1
      · rw [← h1]; simpa [show (1 : ℝ) + 7 / 16 = 23 / 16 by norm_num] using hu_small
      · have hmin := Nat.find_min hex_q (show q - 1 < q by omega)
        push Not at hmin
        have h := hmin (by omega)
        have hcast : ((q - 1 : ℕ) : ℝ) + 23 / 16 = (q : ℝ) + 7 / 16 := by rw [Nat.cast_sub hq_spec.1, Nat.cast_one]; ring
        rwa [hcast] at h
    set sgn : ℝ := (-1 : ℝ) ^ (q + 1)
    have hsgn : sgn = 1 ∨ sgn = -1 := neg_one_pow_eq_or ℝ (q + 1)
    rw [hphase_eq sgn hsgn]
    set c : ℝ := sgn * u / (2 * Real.pi)
    have hc_chain := hasDerivChain_mul_log q c
    have hsign_cancel : (-1 : ℝ) ^ (q + 1) * sgn = 1 := by dsimp [sgn]; rw [← mul_pow]; norm_num
    set F : ℝ := u * ((Nat.factorial (q + 1) : ℕ) : ℝ) / (2 * Real.pi * (3 * (N : ℝ)) ^ (q + 2))
    set A : ℝ := (3 : ℝ) ^ (q + 2)
    have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
    have hD_bounds : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((M + 1 : ℕ) : ℝ),
        F ≤ (-1 : ℝ) ^ (q + 1) * c * ((Nat.factorial (q + 1) : ℕ) : ℝ) * x ^ (-(q + 2 : ℤ)) ∧
        (-1 : ℝ) ^ (q + 1) * c * ((Nat.factorial (q + 1) : ℕ) : ℝ) * x ^ (-(q + 2 : ℤ)) ≤ A * F := by
      intro x hx
      have hx_lo : (N : ℝ) ≤ x := le_trans (by push_cast; linarith) hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le hN_pos hx_lo
      have hx_hi : x ≤ 3 * (N : ℝ) := hx.2.trans (by
        have : M + 1 ≤ 3 * N := by omega
        exact_mod_cast this)
      have hval : (-1 : ℝ) ^ (q + 1) * c * ((Nat.factorial (q + 1) : ℕ) : ℝ) * x ^ (-(q + 2 : ℤ)) =
          u * ((Nat.factorial (q + 1) : ℕ) : ℝ) / (2 * Real.pi * x ^ (q + 2)) := by
        dsimp [c]
        have hzp : x ^ (-((q : ℤ) + 2)) = (x ^ (q + 2))⁻¹ := by
          rw [show -((q : ℤ) + 2) = -(((q + 2 : ℕ) : ℤ)) by push_cast; ring, zpow_neg, zpow_natCast]
        rw [show (-1 : ℝ) ^ (q + 1) * (sgn * u / (2 * Real.pi)) = ((-1 : ℝ) ^ (q + 1) * sgn) * (u / (2 * Real.pi)) by ring,
          hsign_cancel, one_mul, hzp]; ring
      rw [hval]
      constructor
      · dsimp [F]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_hi (q + 2)) (by positivity))
      · dsimp [F, A]
        rw [show (3 : ℝ) ^ (q + 2) * (u * ((Nat.factorial (q + 1) : ℕ) : ℝ) / (2 * Real.pi * (3 * (N : ℝ)) ^ (q + 2))) =
            u * ((Nat.factorial (q + 1) : ℕ) : ℝ) / (2 * Real.pi * (N : ℝ) ^ (q + 2)) by
          rw [mul_pow]; field_simp [pow_ne_zero (q + 2) (by norm_num : (3 : ℝ) ≠ 0), hN_pos.ne', Real.pi_pos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN_pos.le hx_lo (q + 2)) (by positivity))
    -- Verify `L ^ (-7/4) ≤ F ≤ L ^ (-1/2 + 1 / 2^(q + 2))`!
    have hfac_ge1 : (1 : ℝ) ≤ ((Nat.factorial (q + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (q + 1)
    have hfac_le : ((Nat.factorial (q + 1) : ℕ) : ℝ) ≤ F_fac := by
      dsimp [F_fac]
      have hf1 : ((Nat.factorial (q + 1) : ℕ) : ℝ) ≤ ((Nat.factorial (k + 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 4) * (2 * Real.pi) := by
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 4) := one_le_pow₀ (by norm_num)
        have hp : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        exact one_le_mul_of_one_le_of_one_le h3 hp
      rw [mul_assoc]
      exact hf1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h31)
    have hden_le : 2 * Real.pi * (3 : ℝ) ^ (q + 2) ≤ F_fac := by
      dsimp [F_fac]
      have h1 : (1 : ℝ) ≤ ((Nat.factorial (k + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 2)
      have h3 : (3 : ℝ) ^ (q + 2) ≤ (3 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : 2 * Real.pi * (3 : ℝ) ^ (q + 2) ≤ 2 * Real.pi * (3 : ℝ) ^ (k + 4) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h4 : 2 * Real.pi * (3 : ℝ) ^ (k + 4) ≤ ((Nat.factorial (k + 2) : ℕ) : ℝ) * (3 : ℝ) ^ (k + 4) * (2 * Real.pi) := by
        rw [show ((Nat.factorial (k + 2) : ℕ) : ℝ) * (3 : ℝ) ^ (k + 4) * (2 * Real.pi) =
          ((Nat.factorial (k + 2) : ℕ) : ℝ) * (2 * Real.pi * (3 : ℝ) ^ (k + 4)) by ring]
        exact le_mul_of_one_le_left (by positivity) h1
      exact h2.trans h4
    have hF_lo : L ^ (-(7 : ℝ) / 4) ≤ F := by
      have hL_74 : L ^ (-(7 : ℝ) / 4) ≤ (N : ℝ) ^ (-(105 : ℝ) / 64) := by
        have h1 : L ^ (-(7 : ℝ) / 4) ≤ ((N : ℝ) ^ ((15 : ℝ) / 16)) ^ (-(7 : ℝ) / 4) := by
          rw [show -(7 : ℝ) / 4 = -((7 : ℝ) / 4) by ring, Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hL_ge_N1516 (by norm_num))
        rw [← Real.rpow_mul hN_pos.le, show ((15 : ℝ) / 16) * (-(7 : ℝ) / 4) = -(105 : ℝ) / 64 by norm_num] at h1
        exact h1
      have hF_ge : (N : ℝ) ^ (-(13 : ℝ) / 8) ≤ F := by
        dsimp [F]
        rw [mul_pow, show 2 * Real.pi * ((3 : ℝ) ^ (q + 2) * (N : ℝ) ^ (q + 2)) =
          (2 * Real.pi * (3 : ℝ) ^ (q + 2)) * (N : ℝ) ^ (q + 2) by ring]
        have hnum : (N : ℝ) ^ ((q : ℝ) + 7 / 16) ≤ u * ((Nat.factorial (q + 1) : ℕ) : ℝ) :=
          hq_gt.le.trans (le_mul_of_one_le_right hu_pos.le hfac_ge1)
        have hden : (2 * Real.pi * (3 : ℝ) ^ (q + 2)) * (N : ℝ) ^ (q + 2) ≤
            (N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ (q + 2) :=
          mul_le_mul_of_nonneg_right (hden_le.trans hF_le_N116) (by positivity)
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
        have hpow_eq : (N : ℝ) ^ ((q : ℝ) + 7 / 16) / ((N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ (q + 2)) =
            (N : ℝ) ^ (-(13 : ℝ) / 8) := by
          rw [← Real.rpow_natCast (N : ℝ) (q + 2), ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
          congr 1; push_cast; ring
        rwa [hpow_eq] at hdiv
      have hmono : (N : ℝ) ^ (-(105 : ℝ) / 64) ≤ (N : ℝ) ^ (-(13 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact hL_74.trans (hmono.trans hF_ge)
    have hF_hi : F ≤ L ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2))) := by
      have hF_le : F ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        dsimp [F]
        rw [mul_pow, show 2 * Real.pi * ((3 : ℝ) ^ (q + 2) * (N : ℝ) ^ (q + 2)) =
          (2 * Real.pi * (3 : ℝ) ^ (q + 2)) * (N : ℝ) ^ (q + 2) by ring]
        have hnum : u * ((Nat.factorial (q + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((q : ℝ) + 23 / 16) * (N : ℝ) ^ ((1 : ℝ) / 16) :=
          mul_le_mul hq_spec.2 (hfac_le.trans hF_le_N116) (by positivity) (by positivity)
        have hden : (N : ℝ) ^ (q + 2) ≤ (2 * Real.pi * (3 : ℝ) ^ (q + 2)) * (N : ℝ) ^ (q + 2) := by
          have : (1 : ℝ) ≤ 2 * Real.pi * (3 : ℝ) ^ (q + 2) :=
            one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) (one_le_pow₀ (by norm_num))
          exact le_mul_of_one_le_left (by positivity) this
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
        have hpow_eq : (N : ℝ) ^ ((q : ℝ) + 23 / 16) * (N : ℝ) ^ ((1 : ℝ) / 16) / (N : ℝ) ^ (q + 2) =
            (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (N : ℝ) (q + 2), ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
          congr 1; push_cast; ring
        rwa [hpow_eq] at hdiv
      have hN_L : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ L ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hN_pos.le, Real.rpow_neg (by linarith)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) hL_leN (by norm_num))
      have hL_exp : L ^ (-(1 : ℝ) / 2) ≤ L ^ (-(1 : ℝ) / 2 + (1 : ℝ) / ((2 : ℝ) ^ (q + 2))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [show (0 : ℝ) < (1 : ℝ) / ((2 : ℝ) ^ (q + 2)) by positivity])
      exact hF_le.trans (hN_L.trans hL_exp)
    -- Apply `van_der_corput_iter q`!
    have hq_mem : q ∈ S_q := mem_range.2 (by omega)
    have hδ_le_δq : δ ≤ δq q := (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le δq hq_mem))
    have hCq_le : Cq q ≤ C_max := Finset.le_sup' Cq hq_mem
    have hres := hCq_bd q (by omega : 1 ≤ N + 1) hM_ge hL16 hA1 hF_lo hF_hi hc_chain
      (fun x hx => (hD_bounds x hx).1) (fun x hx => (hD_bounds x hx).2)
    have hA_le : A ≤ (3 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hL_pow : L ^ (1 - δq q) ≤ (N : ℝ) ^ (1 - δ) := by
      calc L ^ (1 - δq q) ≤ (N : ℝ) ^ (1 - δq q) :=
            Real.rpow_le_rpow (by linarith) hL_leN (by linarith [hδq_le q])
        _ ≤ (N : ℝ) ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc ‖∑ n ∈ Icc (N + 1) M, ePhase (c * log (n : ℝ))‖
        ≤ Cq q * A * L ^ (1 - δq q) := hres
      _ ≤ C_max * (3 : ℝ) ^ (k + 4) * (N : ℝ) ^ (1 - δ) :=
          mul_le_mul (mul_le_mul hCq_le hA_le (by positivity) hC_max_pos.le) hL_pow (by positivity) (by positivity)
      _ ≤ B := by
          dsimp [B]
          have h1 : C_max ≤ 2 * max 1000 C_max := by
            have := le_max_right (1000 : ℝ) C_max; linarith
          have h2 : C_max * (3 : ℝ) ^ (k + 4) ≤ 2 * max 1000 C_max * (3 : ℝ) ^ (k + 4) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num) _)
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
  -- Step 2: Abel summation from `Icc (N + 1) M` to `∑_{n ∈ Ioc N K} n^{-1 - i u}`!
  have hnorm_bd := abel_sum_zeta_dyadic (by omega : 1 ≤ N) hNK hB_nn
    (fun M hM => hpart_bd M (mem_Icc.2 ⟨(mem_Icc.1 hM).1, (mem_Icc.1 hM).2.trans hK2N⟩))
  have hpow_mul : (1 / (N : ℝ)) * (N : ℝ) ^ (1 - δ) = (N : ℝ) ^ (-δ) := by
    rw [one_div, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
    congr 1; ring
  have h1_le : 2 * max 1000 C_max * (3 : ℝ) ^ (k + 4) ≤ C_big := by
    have hpos : (0 : ℝ) ≤ max 1000 C_max * (3 : ℝ) ^ (k + 4) := by positivity
    exact (by linarith : 2 * max 1000 C_max * (3 : ℝ) ^ (k + 4) ≤ 8 * max 1000 C_max * (3 : ℝ) ^ (k + 4)).trans
      (le_max_right _ _)
  have hB_eq : (1 / (N : ℝ)) * B = (2 * max 1000 C_max * (3 : ℝ) ^ (k + 4)) * (N : ℝ) ^ (-δ) := by
    dsimp [B]; rw [← hpow_mul]; ring
  exact hnorm_bd.trans (hB_eq ▸ mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg hN_pos.le _))

/-- **Pure Zeta Sum van der Corput Power-Saving Bound (dyadic intervals)**:
for every integer `k ≥ 2`, there exist `δ > 0` and `C > 0` such that for all `N ≥ 2` and all
`t : ℝ` with `N ^ (1 / k : ℝ) ≤ |t| ≤ N ^ (k : ℝ)`,
`‖∑ n ∈ Ioc N (2 * N), (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ≤ C * (N : ℝ) ^ (-δ)`. -/
theorem van_der_corput_zeta_sum (k : ℕ) (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ t : ℝ,
      (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ |t| → |t| ≤ (N : ℝ) ^ (k : ℝ) →
      ‖∑ n ∈ Ioc N (2 * N), ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        C * (N : ℝ) ^ (-δ) := by
  obtain ⟨δ, hδ, C, hC, hbd⟩ := van_der_corput_zeta_sum_Ioc k hk
  exact ⟨δ, hδ, C, hC, fun N hN t h1 h2 => hbd N (2 * N) hN (by omega) le_rfl t h1 h2⟩

end

end Erdos1122
