module

public import Erdos1122.Plancherel
public import Erdos1122.Primes
public import Erdos1122.Moments
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Binomial

/-!
# Elementary Quantitative Halász Mean Value Theorem

We prove an unconditional, completely elementary quantitative Halász mean-value theorem
requiring no Prime Number Theorem, no zero-free region for `ζ`, and no contour integration.

## Key Ingredients
1. **Smoothed cubic Perron formula** via Gaussian Fourier inversion (`Plancherel.lean`) applied
   directly to `g(v) = 1_{v ≥ 0} · (1 - e^{-v})² / 2 · e^{-σ v}`, whose Fourier transform is
   `1 / ((σ + it)(σ + 1 + it)(σ + 2 + it))`.
2. **Finite smooth Euler product** `tsum_smooth_eq_prod_tsum` proved by `Finset` induction,
   yielding exact finite products for `F(s)`, `G_{3/4}(s)`, and the `d_{3/4}` divisor bound.
3. **Power series identity** `(1 - z)^3 * g_{3/4}(z)^4 = 1` for `‖z‖ < 1`, proved via
   elementary complex differentiation on the open unit disk (zero branch cuts).
4. **Dirichlet convolution identity** `D_log(s) = F(s) * L(s)` and `L²` Plancherel bounds for
   `L(s) / s`, `F(s) / s`, and `G_{3/4}(s) / s` at `σ = 1 + 1 / log X`.
5. **Multiplicative reduction** via `g = h * g̃` with squarefull `h` (`∑ |h(d)| / d^{3/4} < ∞`).
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Real MeasureTheory Filter

namespace Erdos1122

noncomputable section

/-! ### Section 1: Continuous Fourier Inversion and Smoothed Cubic Perron Formula -/

/-- Fourier inversion for continuous bounded `g ∈ L¹(ℝ)` whose Fourier transform
`ĝ(t) = ∫ v, g v * exp (-I * t * v)` is also in `L¹(ℝ)`:
`(2π)⁻¹ ∫ t, ĝ(t) * exp (I * t * A) = g A`. -/
theorem fourier_inversion_continuous {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_int : Integrable g)
    {M : ℝ} (hM : ∀ v : ℝ, ‖g v‖ ≤ M)
    (hghat_int : Integrable (fun t : ℝ => ∫ v : ℝ, g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))))
    (A : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, (∫ v : ℝ, g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (A : ℂ)) = g A := by
  set ĝ : ℝ → ℂ := fun t => ∫ v : ℝ, g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  -- Step 1: For every ε > 0, `∫ t, exp(-ε t²) * ĝ(t) * exp(I t A) = 2π ∫ u, g(A - u) * gaussKernel ε u`
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∫ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) * (ĝ t * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))) =
        (2 * Real.pi : ℂ) * ∫ u : ℝ, g (A - u) * (gaussKernel ε u : ℂ) := by
    intro ε hε
    -- Joint integrability of `(t, v) ↦ exp(-ε t²) * g v * exp(I t (A - v))`
    have hjoint : Integrable (fun p : ℝ × ℝ =>
        (Real.exp (-ε * p.1 ^ 2) : ℂ) * g p.2 *
          Complex.exp (Complex.I * (p.1 : ℂ) * ((A - p.2 : ℝ) : ℂ)))
        (volume.prod volume) := by
      have hg_norm : Integrable (fun v : ℝ => ‖g v‖) := hg_int.norm
      have hexp_int : Integrable (fun t : ℝ => Real.exp (-ε * t ^ 2)) :=
        (integrable_exp_neg_mul_sq hε).congr (Eventually.of_forall fun t => by ring_nf)
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-ε * p.1 ^ 2) * ‖g p.2‖)
          (volume.prod volume) := hexp_int.mul_prod hg_norm
      refine hdom.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-ε * p.1 ^ 2))).mul
          (hg_cont.comp continuous_snd)).mul
          (Complex.continuous_exp.comp (by fun_prop)) |>.aestronglyMeasurable
      · filter_upwards with p
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : ‖Complex.exp (Complex.I * (p.1 : ℂ) * ((A - p.2 : ℝ) : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        rw [h1, mul_one]
    -- Inner integral over `v` equals `exp(-ε t²) * (ĝ t * exp(I t A))`
    have hlhs : ∫ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) * (ĝ t * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))) =
        ∫ t : ℝ, ∫ v : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) * g v *
          Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ)) := by
      congr 1; ext t
      rw [show (Real.exp (-ε * t ^ 2) : ℂ) * (ĝ t * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))) =
          ((Real.exp (-ε * t ^ 2) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))) * ĝ t by ring]
      rw [← integral_const_mul]
      congr 1; ext v
      have hexp : Complex.exp (Complex.I * (t : ℂ) * (A : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((Real.exp (-ε * t ^ 2) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))) *
            (g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)))
          = (Real.exp (-ε * t ^ 2) : ℂ) * g v *
            (Complex.exp (Complex.I * (t : ℂ) * (A : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) := by ring
        _ = (Real.exp (-ε * t ^ 2) : ℂ) * g v *
            Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ)) := by rw [hexp]
    rw [hlhs, integral_integral_swap hjoint]
    -- Inner integral over `t` equals `2π * g v * gaussKernel ε (A - v)`
    have hinner : ∀ v : ℝ,
        ∫ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) * g v *
          Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ)) =
        (2 * Real.pi : ℂ) * (g v * (gaussKernel ε (A - v) : ℂ)) := by
      intro v
      have hfactor : (fun t : ℝ => (Real.exp (-ε * t ^ 2) : ℂ) * g v *
            Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ))) =
          fun t : ℝ => g v * ((Real.exp (-ε * t ^ 2) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ))) := by
        ext t; ring
      rw [hfactor, integral_const_mul]
      have hgauss : ∫ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ)) =
          ((2 * Real.pi * gaussKernel ε (A - v) : ℝ) : ℂ) := by
        have hg := gaussian_fourier_real hε (-(A - v))
        have heq_fn : (fun t : ℝ => (Real.exp (-ε * t ^ 2) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * ((A - v : ℝ) : ℂ))) =
            fun t : ℝ => Complex.exp ((-(ε : ℂ)) * (t : ℂ) ^ 2) *
              Complex.exp (-Complex.I * ((-(A - v) : ℝ) : ℂ) * (t : ℂ)) := by
          ext t
          rw [Complex.ofReal_exp]
          congr 1
          · congr 1; push_cast; ring
          · congr 1; push_cast; ring
        rw [heq_fn, hg]
        congr 2; dsimp [gaussKernel]; ring_nf
      rw [hgauss]; push_cast; ring
    simp_rw [hinner, integral_const_mul]
    congr 1
    -- Substitute `u = A - v`
    have hsub := MeasureTheory.integral_sub_left_eq_self (fun v : ℝ => g v * (gaussKernel ε (A - v) : ℂ)) volume A
    have hsimp : (fun v : ℝ => g (A - v) * (gaussKernel ε (A - (A - v)) : ℂ)) =
        fun u : ℝ => g (A - u) * (gaussKernel ε u : ℂ) := by
      ext u; rw [sub_sub_cancel]
    rw [← hsub, hsimp]
  -- Step 2: Take ε_n = 1/(n+1) → 0 on both sides
  have hLHS : Tendsto (fun n : ℕ =>
      ∫ t : ℝ, (Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) : ℂ) *
        (ĝ t * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))))
      atTop (𝓝 (∫ t : ℝ, ĝ t * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ)))) := by
    have hdom : Integrable (fun t : ℝ => ‖ĝ t‖) := hghat_int.norm
    refine tendsto_integral_of_dominated_convergence (fun t => ‖ĝ t‖) ?_ hdom ?_ ?_
    · intro n
      refine ((Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2))).aestronglyMeasurable).mul ?_
      exact hghat_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))).aestronglyMeasurable
    · intro n; filter_upwards with t
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : ‖Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have h2 : Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sq_nonneg t))
      rw [h1, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) h2
    · filter_upwards with t
      have ha : Tendsto (fun n : ℕ => -(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const (t ^ 2)
        rw [neg_zero, zero_mul] at h0
        exact h0.congr fun n => by push_cast; ring
      have he : Tendsto (fun n : ℕ => (Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) : ℂ))
          atTop (𝓝 (1 : ℂ)) := by
        have hre := Real.continuous_exp.continuousAt.tendsto.comp ha
        rw [Real.exp_zero] at hre
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hre
        rw [Complex.ofReal_one] at hc
        exact hc
      simpa [one_mul] using he.mul_const (ĝ t * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ)))
  have hRHS : Tendsto (fun n : ℕ =>
      (2 * Real.pi : ℂ) * ∫ u : ℝ, g (A - u) * (gaussKernel (1 / ((n + 1 : ℕ) : ℝ)) u : ℂ))
      atTop (𝓝 ((2 * Real.pi : ℂ) * g A)) := by
    apply Tendsto.const_mul
    -- Change of variables u = a * z where a = √(4ε)
    have hrew : ∀ n : ℕ,
        ∫ u : ℝ, g (A - u) * (gaussKernel (1 / ((n + 1 : ℕ) : ℝ)) u : ℂ) =
        ((1 / √Real.pi : ℝ) : ℂ) *
          ∫ z : ℝ, (Real.exp (-z ^ 2) : ℂ) * g (A - √(4 / ((n + 1 : ℕ) : ℝ)) * z) := by
      intro n
      set ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
      have hε : 0 < ε := by positivity
      set a : ℝ := √(4 * ε)
      have ha_pos : 0 < a := Real.sqrt_pos.2 (by positivity)
      have hcomp := Measure.integral_comp_mul_left
        (fun u : ℝ => g (A - u) * (gaussKernel ε u : ℂ)) a
      rw [abs_of_pos (inv_pos.2 ha_pos)] at hcomp
      have h4ε : 4 * ε = 4 / ((n + 1 : ℕ) : ℝ) := by dsimp [ε]; ring
      have hsimp : (fun z : ℝ => g (A - a * z) * (gaussKernel ε (a * z) : ℂ)) =
          fun z : ℝ => ((1 / (a * √Real.pi) : ℝ) : ℂ) * ((Real.exp (-z ^ 2) : ℂ) * g (A - a * z)) := by
        ext z
        have hgauss_val : gaussKernel ε (a * z) = (1 / (a * √Real.pi)) * Real.exp (-z ^ 2) := by
          dsimp [gaussKernel]
          have h1 : -((a * z) ^ 2) / (4 * ε) = -z ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * ε)]
            field_simp [hε.ne']
          have h2 : √(4 * Real.pi * ε) = a * √Real.pi := by
            dsimp [a]
            rw [show 4 * Real.pi * ε = (4 * ε) * Real.pi by ring,
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * ε)]
          rw [h1, h2]
        rw [hgauss_val]; push_cast; ring
      rw [hsimp, integral_const_mul] at hcomp
      have h1 := congrArg ((a : ℂ) * ·) hcomp
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha_pos.ne'
      have hcancel_inv : (a : ℂ) * ((a⁻¹ : ℝ) • ∫ u : ℝ, g (A - u) * (gaussKernel ε u : ℂ)) =
          ∫ u : ℝ, g (A - u) * (gaussKernel ε u : ℂ) := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_pos.ne',
          Complex.ofReal_one, one_mul]
      rw [hcancel_inv] at h1
      rw [← h1, ← mul_assoc, ← Complex.ofReal_mul]
      have hcancel : a * (1 / (a * √Real.pi)) = 1 / √Real.pi := by
        field_simp [ha_pos.ne', (Real.sqrt_pos.2 Real.pi_pos).ne']
      rw [hcancel, show a = √(4 / ((n + 1 : ℕ) : ℝ)) from by simp only [a, h4ε]]
    simp_rw [hrew]
    have hdct : Tendsto (fun n : ℕ =>
        ∫ z : ℝ, (Real.exp (-z ^ 2) : ℂ) * g (A - √(4 / ((n + 1 : ℕ) : ℝ)) * z))
        atTop (𝓝 (∫ z : ℝ, (Real.exp (-z ^ 2) : ℂ) * g A)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => M * Real.exp (-z ^ 2))
        (fun n => ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun z : ℝ => Real.exp (-z ^ 2))).mul
          (hg_cont.comp (by fun_prop))).aestronglyMeasurable)
        (((integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).congr
          (Eventually.of_forall fun z => by ring_nf)).const_mul M) ?_ ?_
      · intro n; filter_upwards with z
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
      · filter_upwards with z
        have ha : Tendsto (fun n : ℕ => (4 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
          rw [mul_zero] at h0
          exact h0.congr fun n => by push_cast; rw [mul_one_div]
        have h1 : Tendsto (fun n : ℕ => A - √(4 / ((n + 1 : ℕ) : ℝ)) * z) atTop (𝓝 A) := by
          simpa [Real.sqrt_zero, zero_mul, sub_zero] using
            tendsto_const_nhds.sub (ha.sqrt.mul_const z)
        exact (hg_cont.continuousAt.tendsto.comp h1).const_mul _
    have hint : ∫ z : ℝ, (Real.exp (-z ^ 2) : ℂ) * g A = ((√Real.pi : ℝ) : ℂ) * g A := by
      rw [integral_mul_const, integral_complex_ofReal]
      congr 1
      rw [show (fun z : ℝ => Real.exp (-z ^ 2)) = fun z : ℝ => Real.exp (-(1 : ℝ) * z ^ 2) by
        ext z; ring_nf, integral_gaussian 1, div_one]
    rw [hint] at hdct
    have hmul := hdct.const_mul ((1 / √Real.pi : ℝ) : ℂ)
    have hcancel : ((1 / √Real.pi : ℝ) : ℂ) * (((√Real.pi : ℝ) : ℂ) * g A) = g A := by
      rw [← mul_assoc, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne',
        Complex.ofReal_one, one_mul]
    rwa [hcancel] at hmul
  have heq_seq : (fun n : ℕ =>
      ∫ t : ℝ, (Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) : ℂ) *
        (ĝ t * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ)))) =
      fun n : ℕ => (2 * Real.pi : ℂ) * ∫ u : ℝ, g (A - u) * (gaussKernel (1 / ((n + 1 : ℕ) : ℝ)) u : ℂ) := by
    ext n; exact hstep (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
  rw [heq_seq] at hLHS
  have hfinal := tendsto_nhds_unique hLHS hRHS
  rw [hfinal, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')), one_mul]

/-- The smoothed cubic Perron kernel integral: for `σ > 0` and `A : ℝ`,
`(2π)⁻¹ ∫ t, exp ((σ + I t) A) / ((σ + I t)(σ + 1 + I t)(σ + 2 + I t)) = if 0 ≤ A then (1 - exp (-A))² / 2 else 0`. -/
theorem perron_cubic_kernel {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (A : ℂ)) /
        (((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
          ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) =
    if 0 ≤ A then ((((1 - Real.exp (-A)) ^ 2 / 2 : ℝ) : ℂ)) else 0 := by
  let g : ℝ → ℂ := fun v =>
    if 0 ≤ v then (((1 - Real.exp (-v)) ^ 2 / 2 * Real.exp (-σ * v) : ℝ) : ℂ) else 0
  have hg_cont : Continuous g := by
    have h0 : Continuous fun v : ℝ => (((1 - Real.exp (-v)) ^ 2 / 2 * Real.exp (-σ * v) : ℝ) : ℂ) := by
      fun_prop
    refine Continuous.if_le (f := fun _ : ℝ => (0 : ℝ)) (g := id) h0 continuous_const
      continuous_const continuous_id fun v hv => ?_
    have : v = 0 := hv.symm; subst this; simp
  have hg_bd : ∀ v : ℝ, ‖g v‖ ≤ 1 := by
    intro v
    dsimp [g]
    split_ifs with hv
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : 0 ≤ 1 - Real.exp (-v) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
      have h2 : 1 - Real.exp (-v) ≤ 1 := by linarith [Real.exp_pos (-v)]
      have h3 : Real.exp (-σ * v) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      nlinarith [sq_nonneg (1 - Real.exp (-v))]
    · simp
  have hg_int : Integrable g := by
    have hdom' : IntegrableOn (fun v : ℝ => Real.exp (-σ * v)) (Set.Ici (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -σ < 0) 0).congr_set_ae Ioi_ae_eq_Ici.symm
    refine (hdom'.integrable_indicator measurableSet_Ici).mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards with v
    dsimp [g]
    by_cases hv : 0 ≤ v
    · simp only [hv, ite_true, Set.indicator_of_mem (Set.mem_Ici.2 hv),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 - Real.exp (-v)) ^ 2 / 2 * Real.exp (-σ * v))]
      have h1 : 0 ≤ 1 - Real.exp (-v) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
      have h2 : 1 - Real.exp (-v) ≤ 1 := by linarith [Real.exp_pos (-v)]
      have h3 : (1 - Real.exp (-v)) ^ 2 / 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (Real.exp_pos _).le h3
    · simp [hv]
  -- Compute `ĝ(t) = 1 / ((σ + I t)(σ + 1 + I t)(σ + 2 + I t))`
  have hĝ : ∀ t : ℝ,
      ∫ v : ℝ, g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
      1 / (((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
        ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) := by
    intro t
    have hzero : ∫ v : ℝ, g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
        ∫ v in Set.Ioi (0 : ℝ),
          (((1 - Real.exp (-v)) ^ 2 / 2 * Real.exp (-σ * v) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) := by
      have hind : (fun v : ℝ => g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) =
          Set.indicator (Set.Ici (0 : ℝ))
            (fun v : ℝ => (((1 - Real.exp (-v)) ^ 2 / 2 * Real.exp (-σ * v) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) := by
        ext v; dsimp [g]; by_cases hv : 0 ≤ v <;> simp [Set.indicator, hv]
      rw [hind, integral_indicator measurableSet_Ici,
        MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    rw [hzero]
    -- Expand `(1 - e^{-v})² / 2 · e^{-σ v} = 1/2 (e^{-σ v} - 2 e^{-(σ+1)v} + e^{-(σ+2)v})`
    have hexpand : ∀ v : ℝ,
        (((1 - Real.exp (-v)) ^ 2 / 2 * Real.exp (-σ * v) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
        ((1 / 2 : ℂ) * Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) -
          Complex.exp (-(((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ))) +
          (1 / 2 : ℂ) * Complex.exp (-(((σ + 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) := by
      intro v
      have hre : (1 - Real.exp (-v)) ^ 2 / 2 * Real.exp (-σ * v) =
          1 / 2 * Real.exp (-σ * v) - Real.exp (-(σ + 1) * v) + 1 / 2 * Real.exp (-(σ + 2) * v) := by
        have h1 : Real.exp (-v) * Real.exp (-σ * v) = Real.exp (-(σ + 1) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-v) ^ 2 * Real.exp (-σ * v) = Real.exp (-(σ + 2) * v) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination (1 / 2) * h2 - h1
      rw [hre]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have he : ∀ α : ℝ, (Real.exp (-α * v) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
          Complex.exp (-((α : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) := by
        intro α; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      have he0 := he σ
      have he1 := he (σ + 1)
      have he2 := he (σ + 2)
      have he1' : (Real.exp (-(σ + 1) * v) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
          Complex.exp (-(((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) := he1
      have he2' : (Real.exp (-(σ + 2) * v) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
          Complex.exp (-(((σ + 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) := he2
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat] at he1' he2' ⊢
      linear_combination (1 / 2 : ℂ) * he0 - he1' + (1 / 2 : ℂ) * he2'
    simp_rw [hexpand]
    have hint_α : ∀ α : ℝ, 0 < α →
        IntegrableOn (fun v : ℝ => Complex.exp (-((α : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)))
          (Set.Ioi (0 : ℝ)) := by
      intro α hα
      refine (integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hI0 := hint_α σ hσ
    have hI1 := hint_α (σ + 1) (by linarith)
    have hI2 := hint_α (σ + 2) (by linarith)
    have hI01 : IntegrableOn (fun v : ℝ =>
        (1 / 2 : ℂ) * Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) -
        Complex.exp (-(((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ))) (Set.Ioi (0 : ℝ)) :=
      (hI0.const_mul (1 / 2 : ℂ)).sub hI1
    have hI2' : IntegrableOn (fun v : ℝ =>
        (1 / 2 : ℂ) * Complex.exp (-(((σ + 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ))) (Set.Ioi (0 : ℝ)) :=
      hI2.const_mul (1 / 2 : ℂ)
    rw [integral_add hI01 hI2', integral_sub (hI0.const_mul (1 / 2 : ℂ)) hI1,
      integral_const_mul, integral_const_mul]
    have hv0 := integral_Ioi_cexp_neg_mul hσ t 0
    have hv1 := integral_Ioi_cexp_neg_mul (by linarith : 0 < σ + 1) t 0
    have hv2 := integral_Ioi_cexp_neg_mul (by linarith : 0 < σ + 2) t 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hv0 hv1 hv2
    have hv0' : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) =
        1 / ((σ : ℂ) + Complex.I * (t : ℂ)) := by simpa using hv0
    have hv1' : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) =
        1 / (((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using hv1
    have hv2' : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(((σ + 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) =
        1 / (((σ + 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_ofNat] using hv2
    rw [hv0', hv1', hv2']
    set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    have hs0 : s ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [s] at this; linarith
    have hs1 : s + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [s] at this; linarith
    have hs2 : s + 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [s] at this; linarith
    have hs1' : ((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) = s + 1 := by simp [s]; ring
    have hs2' : ((σ + 2 : ℝ) : ℂ) + Complex.I * (t : ℂ) = s + 2 := by simp [s]; ring
    have hs1'' : (σ : ℂ) + 1 + Complex.I * (t : ℂ) = s + 1 := by dsimp [s]; ring
    have hs2'' : (σ : ℂ) + 2 + Complex.I * (t : ℂ) = s + 2 := by dsimp [s]; ring
    rw [hs1', hs2', hs1'', hs2'']
    field_simp [hs0, hs1, hs2]
    ring
  have hghat_int : Integrable (fun t : ℝ => ∫ v : ℝ, g v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) := by
    simp_rw [hĝ]
    have hdom : Integrable (fun t : ℝ => (1 / σ) * (1 / (σ ^ 2 + t ^ 2))) := by
      have h1 : Integrable (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) := by
        have hcomp := (integrable_inv_one_add_sq).comp_mul_left' (inv_ne_zero hσ.ne')
        refine (hcomp.const_mul (σ ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
        field_simp [hσ.ne']
      exact (h1.const_mul (1 / σ)).congr (Eventually.of_forall fun t => by ring)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine continuous_const.div (by fun_prop) fun t => ?_
      have hne : ∀ α : ℝ, 0 < α → (α : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun α hα h => by
        have := congrArg Complex.re h; simp at this; linarith
      have h1 := hne σ hσ
      have h2 : (σ : ℂ) + 1 + Complex.I * (t : ℂ) ≠ 0 := by
        simpa [add_assoc] using hne (σ + 1) (by linarith)
      have h3 : (σ : ℂ) + 2 + Complex.I * (t : ℂ) ≠ 0 := by
        simpa [add_assoc] using hne (σ + 2) (by linarith)
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    · filter_upwards with t
      rw [norm_div, norm_one, norm_mul, norm_mul]
      have hn : ∀ α : ℝ, 0 < α → α ^ 2 + t ^ 2 ≤ ‖(α : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 := by
        intro α _; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hn0 : σ ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 := hn σ hσ
      have hn1 : σ ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ ^ 2 := by
        have := hn (σ + 1) (by linarith)
        have hrew : ((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) = (σ : ℂ) + 1 + Complex.I * (t : ℂ) := by
          push_cast; ring
        rw [hrew] at this; nlinarith
      have hn2 : σ ≤ ‖(σ : ℂ) + 2 + Complex.I * (t : ℂ)‖ := by
        have hre : ((σ : ℂ) + 2 + Complex.I * (t : ℂ)).re = σ + 2 := by simp
        have := Complex.abs_re_le_norm ((σ : ℂ) + 2 + Complex.I * (t : ℂ))
        rw [hre, abs_of_pos (by linarith)] at this; linarith
      have hprod_ge : (σ ^ 2 + t ^ 2) * σ ≤
          ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ * ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ *
            ‖(σ : ℂ) + 2 + Complex.I * (t : ℂ)‖ := by
        have h01 : σ ^ 2 + t ^ 2 ≤
            ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ * ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ := by
          have := mul_le_mul hn0 hn1 (by positivity) (sq_nonneg _)
          rw [← sq, ← mul_pow] at this
          exact le_of_sq_le_sq this (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact mul_le_mul h01 hn2 hσ.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hpos : 0 < (σ ^ 2 + t ^ 2) * σ := by positivity
      calc 1 / (‖(σ : ℂ) + Complex.I * (t : ℂ)‖ * ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ *
            ‖(σ : ℂ) + 2 + Complex.I * (t : ℂ)‖)
          ≤ 1 / ((σ ^ 2 + t ^ 2) * σ) := one_div_le_one_div_of_le hpos hprod_ge
        _ = (1 / σ) * (1 / (σ ^ 2 + t ^ 2)) := by field_simp
  have hinv := fourier_inversion_continuous hg_cont hg_int hg_bd hghat_int A
  simp_rw [hĝ] at hinv
  -- Multiply both sides by `exp (σ * A)`
  have hmul := congrArg (Complex.exp ((σ : ℂ) * (A : ℂ)) * ·) hinv
  have hlhs_eq : Complex.exp ((σ : ℂ) * (A : ℂ)) *
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, 1 / (((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
          ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ) * (A : ℂ))) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (A : ℂ)) /
          (((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
            ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) := by
    rw [mul_left_comm, ← integral_const_mul]
    congr 2; ext t
    rw [show ((σ : ℂ) + Complex.I * (t : ℂ)) * (A : ℂ) =
      (σ : ℂ) * (A : ℂ) + Complex.I * (t : ℂ) * (A : ℂ) by ring, Complex.exp_add]
    ring
  rw [hlhs_eq] at hmul
  rw [hmul]
  dsimp [g]
  split_ifs with hA
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    have : σ * A + -σ * A = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  · simp

/-- Smoothed cubic Perron summation formula: for `Y > 0`, `σ > 1`, and `∑' n, ‖a n‖ / n^σ < ∞`,
`(2π)⁻¹ ∫ t, (∑' n ≥ 1, a n / n^(σ + I t)) * Y^(σ + 2 + I t) / ((σ + I t)(σ + 1 + I t)(σ + 2 + I t)) = ∑_{0 < n ≤ Y} a n * (Y - n)² / 2`. -/
theorem smoothed_perron_sum {a : ℕ → ℂ} {σ Y : ℝ} (hσ : 1 < σ) (hY : 0 < Y)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ)) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, (∑' n : ℕ, if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) *
        ((Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) /
        (((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
          ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) =
    ∑ n ∈ Ioc 0 ⌊Y⌋₊, a n * ((((Y - (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ)) := by
  have hσ_pos : 0 < σ := by linarith
  let den : ℝ → ℂ := fun t =>
    ((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
      ((σ : ℂ) + 2 + Complex.I * (t : ℂ))
  have hden_bd : ∀ t : ℝ, ‖(den t)⁻¹‖ ≤ (1 / σ) * (1 / (σ ^ 2 + t ^ 2)) := by
    intro t
    rw [norm_inv, norm_mul, norm_mul]
    have hn : ∀ α : ℝ, 0 < α → α ^ 2 + t ^ 2 ≤ ‖(α : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 := by
      intro α _; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hn0 := hn σ hσ_pos
    have hn1 : σ ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ ^ 2 := by
      have := hn (σ + 1) (by linarith)
      have hrew : ((σ + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) = (σ : ℂ) + 1 + Complex.I * (t : ℂ) := by
        push_cast; ring
      rw [hrew] at this; nlinarith
    have hn2 : σ ≤ ‖(σ : ℂ) + 2 + Complex.I * (t : ℂ)‖ := by
      have hre : ((σ : ℂ) + 2 + Complex.I * (t : ℂ)).re = σ + 2 := by simp
      have := Complex.abs_re_le_norm ((σ : ℂ) + 2 + Complex.I * (t : ℂ))
      rw [hre, abs_of_pos (by linarith)] at this; linarith
    have h01 : σ ^ 2 + t ^ 2 ≤
        ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ * ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ := by
      have := mul_le_mul hn0 hn1 (by positivity) (sq_nonneg _)
      rw [← sq, ← mul_pow] at this
      exact le_of_sq_le_sq this (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hprod : (σ ^ 2 + t ^ 2) * σ ≤
        ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ * ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ *
          ‖(σ : ℂ) + 2 + Complex.I * (t : ℂ)‖ :=
      mul_le_mul h01 hn2 hσ_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc (‖(σ : ℂ) + Complex.I * (t : ℂ)‖ * ‖(σ : ℂ) + 1 + Complex.I * (t : ℂ)‖ *
          ‖(σ : ℂ) + 2 + Complex.I * (t : ℂ)‖)⁻¹
        ≤ ((σ ^ 2 + t ^ 2) * σ)⁻¹ := inv_anti₀ (by positivity) hprod
      _ = (1 / σ) * (1 / (σ ^ 2 + t ^ 2)) := by field_simp
  have hden_int : Integrable (fun t : ℝ => (1 / σ) * (1 / (σ ^ 2 + t ^ 2))) := by
    have h1 : Integrable (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) := by
      have hcomp := (integrable_inv_one_add_sq).comp_mul_left' (inv_ne_zero hσ_pos.ne')
      refine (hcomp.const_mul (σ ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
      field_simp [hσ_pos.ne']
    exact (h1.const_mul (1 / σ)).congr (Eventually.of_forall fun t => by ring)
  let Fterm : ℕ → ℝ → ℂ := fun n t =>
    if 0 < n then
      (a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)))) *
        ((Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) / den t
    else 0
  have hterm_norm : ∀ n t, ‖Fterm n t‖ ≤
      (‖a n‖ / (n : ℝ) ^ σ * Y ^ (σ + 2)) * ((1 / σ) * (1 / (σ ^ 2 + t ^ 2))) := by
    intro n t
    dsimp [Fterm]
    split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_div]
      have h1 : ‖(n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))‖ = (n : ℝ) ^ σ := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
      have h2 : ‖(Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))‖ = Y ^ (σ + 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hden_bd t) (by positivity)
    · rw [norm_zero]; positivity
  have hterm_int : ∀ n, Integrable (Fterm n) := by
    intro n
    refine (hden_int.const_mul (‖a n‖ / (n : ℝ) ^ σ * Y ^ (σ + 2))).mono' ?_ ?_
    · by_cases hn : 0 < n
      · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hcont : Continuous (Fterm n) := by
          dsimp [Fterm]; simp only [hn, ite_true]
          have h1 : Continuous (fun t : ℝ => (n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) :=
            continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by exact_mod_cast hn_pos))
          have h2 : Continuous (fun t : ℝ => (Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) :=
            continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by exact_mod_cast hY))
          refine ((continuous_const.div h1 (fun t => by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne')]; exact Complex.exp_ne_zero _)).mul h2).div
            (by fun_prop) (fun t => ?_)
          have hne : ∀ α : ℝ, 0 < α → (α : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun α hα h => by
            have := congrArg Complex.re h; simp at this; linarith
          exact mul_ne_zero (mul_ne_zero (hne σ hσ_pos) (by simpa [add_assoc] using hne (σ + 1) (by linarith)))
            (by simpa [add_assoc] using hne (σ + 2) (by linarith))
        exact hcont.aestronglyMeasurable
      · have hzero : Fterm n = 0 := by ext t; simp [Fterm, hn]
        rw [hzero]; exact aestronglyMeasurable_const
    · filter_upwards with t; exact hterm_norm n t
  -- Interchange `∫ t` and `∑' n` via `integral_tsum`
  have hsum_int : Summable (fun n : ℕ => ∫ t : ℝ, ‖Fterm n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) ?_
      ((ha.mul_right (Y ^ (σ + 2))).mul_right (∫ t : ℝ, (1 / σ) * (1 / (σ ^ 2 + t ^ 2))))
    intro n
    calc ∫ t : ℝ, ‖Fterm n t‖
        ≤ ∫ t : ℝ, (‖a n‖ / (n : ℝ) ^ σ * Y ^ (σ + 2)) * ((1 / σ) * (1 / (σ ^ 2 + t ^ 2))) :=
          integral_mono (hterm_int n).norm (hden_int.const_mul _) (hterm_norm n)
      _ = (‖a n‖ / (n : ℝ) ^ σ * Y ^ (σ + 2)) * ∫ t : ℝ, (1 / σ) * (1 / (σ ^ 2 + t ^ 2)) :=
          integral_const_mul _ _
  have hpull : ∀ t : ℝ,
      (∑' n : ℕ, if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) *
        ((Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) / den t =
      ∑' n : ℕ, Fterm n t := by
    intro t
    have hsumm : Summable (fun n : ℕ => if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha
      split_ifs with hn
      · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [norm_div, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
      · rw [norm_zero]; positivity
    rw [div_eq_mul_inv, mul_assoc, ← tsum_mul_right]
    congr 1; ext n; dsimp [Fterm]; split_ifs with hn
    · ring
    · rw [zero_mul]
  have hpull_int : (fun t : ℝ =>
      (∑' n : ℕ, if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) *
        ((Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) /
        (((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
          ((σ : ℂ) + 2 + Complex.I * (t : ℂ)))) =
      fun t : ℝ => ∑' n : ℕ, Fterm n t := funext hpull
  rw [hpull_int]
  rw [integral_tsum (fun n => (hterm_int n).aestronglyMeasurable)
    (by
      have hne : ∑' n : ℕ, ∫⁻ t : ℝ, ‖Fterm n t‖ₑ ≠ ⊤ := by
        have heq : ∀ n, ∫⁻ t : ℝ, ‖Fterm n t‖ₑ = ENNReal.ofReal (∫ t : ℝ, ‖Fterm n t‖) := fun n => by
          rw [ofReal_integral_eq_lintegral_ofReal (hterm_int n).norm
            (Eventually.of_forall fun _ => norm_nonneg _)]
          congr 1; ext t; exact (ofReal_norm (Fterm n t)).symm
        simp_rw [heq]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsum_int]
        exact ENNReal.ofReal_ne_top
      exact hne)]
  rw [← tsum_mul_left]
  -- Evaluate each term via `perron_cubic_kernel`
  have heval : ∀ n : ℕ,
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Fterm n t =
      if 0 < n ∧ n ≤ ⌊Y⌋₊ then a n * ((((Y - (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ)) else 0 := by
    intro n
    dsimp [Fterm]
    by_cases hn : 0 < n
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [hn, ite_true, true_and]
      -- Rewrite integrand as `a n * Y² * exp((σ + I t) log(Y/n)) / den t`
      have hrew : ∀ t : ℝ,
          (a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)))) *
            ((Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) / den t =
          (a n * ((Y : ℂ) ^ (2 : ℕ))) *
            (Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log (Y / n) : ℝ) : ℂ)) / den t) := by
        intro t
        have hY_pow : (Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ)) =
            (Y : ℂ) ^ (2 : ℕ) * Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log Y : ℝ) : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hY.ne'),
            ← Complex.ofReal_log hY.le]
          have h2 : (Y : ℂ) ^ (2 : ℕ) = Complex.exp (2 * ((log Y : ℝ) : ℂ)) := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
            congr 1; rw [show (2 : ℝ) * log Y = log (Y ^ (2 : ℕ)) by rw [Real.log_pow]; ring,
              Real.exp_log (pow_pos hY 2)]
          rw [h2, ← Complex.exp_add]; congr 1; ring
        have hn_pow : (n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)) =
            Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log (n : ℝ) : ℝ) : ℂ)) := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
            ← Complex.ofReal_log hn_pos.le]; congr 1; ring
        rw [hY_pow, hn_pow, Real.log_div hY.ne' hn_pos.ne']
        have hexp_sub : Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log Y : ℝ) : ℂ)) /
            Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log (n : ℝ) : ℝ) : ℂ)) =
            Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (((log Y - log (n : ℝ) : ℝ) : ℂ))) := by
          rw [← Complex.exp_sub]; congr 1; push_cast; ring
        calc a n / Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log (n : ℝ) : ℝ) : ℂ)) *
              ((Y : ℂ) ^ (2 : ℕ) * Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log Y : ℝ) : ℂ))) / den t
            = (a n * (Y : ℂ) ^ (2 : ℕ)) *
              (Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log Y : ℝ) : ℂ)) /
                Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * ((log (n : ℝ) : ℝ) : ℂ)) / den t) := by ring
          _ = (a n * (Y : ℂ) ^ (2 : ℕ)) *
              (Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (((log Y - log (n : ℝ) : ℝ) : ℂ))) / den t) := by
                rw [hexp_sub]
      simp_rw [hrew, integral_const_mul]
      rw [mul_left_comm, perron_cubic_kernel hσ_pos (log (Y / n))]
      have hiff : 0 ≤ log (Y / n) ↔ n ≤ ⌊Y⌋₊ := by
        rw [Real.log_nonneg_iff (div_pos hY hn_pos), one_le_div hn_pos, Nat.le_floor_iff hY.le]
      by_cases hle : n ≤ ⌊Y⌋₊
      · have h0 : 0 ≤ log (Y / n) := hiff.2 hle
        simp only [h0, hle, ite_true]
        rw [mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 2
        rw [Real.exp_neg, Real.exp_log (div_pos hY hn_pos), inv_div]
        field_simp [hY.ne']
      · have h0 : ¬ 0 ≤ log (Y / n) := mt hiff.1 hle
        simp [h0, hle]
    · simp [hn]
  simp_rw [heval]
  rw [tsum_eq_sum (s := Ioc 0 ⌊Y⌋₊) (fun n hn => by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hn
    split_ifs with h
    · omega
    · rfl)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mem_Ioc] at hn
  simp [hn.1, hn.2]

/-! ### Section 2: Finite Smooth Euler Products & `d_{3/4}` Divisor Function -/

/-- A positive natural number is `S`-smooth if all its prime factors lie in `S`. -/
def IsSmooth (S : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, p ∈ S

instance (S : Finset ℕ) (n : ℕ) : Decidable (IsSmooth S n) :=
  inferInstanceAs (Decidable (0 < n ∧ ∀ p ∈ n.primeFactors, p ∈ S))

/-- Master finite Euler product identity by `Finset` induction:
for any finite set `S` of primes and `α : ℕ → ℕ → ℂ` with `α p 0 = 1` and `∑' k, ‖α p k‖ < ∞`,
the `S`-smooth multiplicative series is absolutely summable and sums to `∏ p ∈ S, ∑' k, α p k`. -/
theorem tsum_smooth_eq_prod_tsum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (α : ℕ → ℕ → ℂ) (hα0 : ∀ p ∈ S, α p 0 = 1)
    (hα_sum : ∀ p ∈ S, Summable (fun k : ℕ => ‖α p k‖)) :
    Summable (fun n : ℕ => ‖if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0‖) ∧
    (∑' n : ℕ, if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0) =
      ∏ p ∈ S, ∑' k : ℕ, α p k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hfun : ∀ n : ℕ, (if IsSmooth ∅ n then (∏ p ∈ (∅ : Finset ℕ), α p (n.factorization p)) else 0) =
        if n = 1 then (1 : ℂ) else 0 := by
      intro n
      simp only [Finset.prod_empty]
      by_cases hn1 : n = 1
      · subst hn1; simp [IsSmooth]
      · have hnot : ¬ IsSmooth ∅ n := by
          rintro ⟨hpos, hfac⟩
          obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hn1
          have := hfac p (Nat.mem_primeFactors.2 ⟨hp_pr, hp_dvd, hpos.ne'⟩)
          simp at this
        simp [hn1, hnot]
    simp_rw [hfun]
    rw [Finset.prod_empty]
    refine ⟨summable_of_ne_finset_zero (s := {1}) (fun n hn => by
      have hne : n ≠ 1 := Finset.mem_singleton.not.1 hn
      simp [hne]), by simp⟩
  | @insert q S hqS ih =>
    have hq_pr : q.Prime := hS q (mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hα0' : ∀ p ∈ S, α p 0 = 1 := fun p hp => hα0 p (mem_insert_of_mem hp)
    have hα_sum' : ∀ p ∈ S, Summable (fun k : ℕ => ‖α p k‖) := fun p hp => hα_sum p (mem_insert_of_mem hp)
    obtain ⟨hS_norm, hS_eq⟩ := ih hS' hα0' hα_sum'
    have hq_norm : Summable (fun k : ℕ => ‖α q k‖) := hα_sum q (mem_insert_self q S)
    let gS : ℕ → ℂ := fun m => if IsSmooth S m then ∏ p ∈ S, α p (m.factorization p) else 0
    let gI : ℕ → ℂ := fun n => if IsSmooth (insert q S) n then ∏ p ∈ insert q S, α p (n.factorization p) else 0
    -- Map `φ : ℕ × ℕ → ℕ` given by `(m, k) ↦ m * q^k`, injective on `{m | IsSmooth S m} × ℕ`
    let φ : ℕ × ℕ → ℕ := fun p => p.1 * q ^ p.2
    -- For every `(m, k)` with `IsSmooth S m`, `gI (m * q^k) = gS m * α q k`
    have hφ_val : ∀ m k, IsSmooth S m → gI (m * q ^ k) = gS m * α q k := by
      intro m k hm
      have hq_ndvd : ¬ q ∣ m := fun hdvd =>
        hqS (hm.2 q (Nat.mem_primeFactors.2 ⟨hq_pr, hdvd, hm.1.ne'⟩))
      have hcop : m.Coprime (q ^ k) := (hq_pr.coprime_iff_not_dvd.2 hq_ndvd).symm.pow_right k
      have hpos : 0 < m * q ^ k := Nat.mul_pos hm.1 (pow_pos hq_pr.pos k)
      have hsm : IsSmooth (insert q S) (m * q ^ k) := by
        refine ⟨hpos, fun p hp => ?_⟩
        rw [Nat.mem_primeFactors] at hp
        rcases hp.1.dvd_mul.1 hp.2.1 with hpm | hpq
        · exact mem_insert_of_mem (hm.2 p (Nat.mem_primeFactors.2 ⟨hp.1, hpm, hm.1.ne'⟩))
        · have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq_pr).1 (hp.1.dvd_of_dvd_pow hpq)
          rw [hpq']; exact mem_insert_self q S
      dsimp [gI, gS]
      simp only [hsm, hm, ite_true]
      rw [Finset.prod_insert hqS]
      have hfq : (m * q ^ k).factorization q = k := by
        rw [Nat.factorization_mul hm.1.ne' (pow_ne_zero k hq_pr.ne_zero),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq_ndvd, zero_add,
          hq_pr.factorization_pow, Finsupp.single_eq_same]
      rw [hfq, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpq : p ≠ q := fun h => hqS (h ▸ hp)
      rw [Nat.factorization_mul hm.1.ne' (pow_ne_zero k hq_pr.ne_zero),
        Finsupp.add_apply, hq_pr.factorization_pow, Finsupp.single_eq_of_ne hpq, add_zero]
    -- Every `n` with `IsSmooth (insert q S) n` has a unique preimage `(m, k)` with `IsSmooth S m`
    have hsplit : ∀ n, IsSmooth (insert q S) n →
        ∃ m k, IsSmooth S m ∧ n = m * q ^ k := by
      intro n hn
      set k := n.factorization q
      have hqk_dvd : q ^ k ∣ n := Nat.ordProj_dvd n q
      set m := n / q ^ k
      have hm_eq : n = m * q ^ k := (Nat.div_mul_cancel hqk_dvd).symm
      have hm_pos : 0 < m := by
        have hn_pos := hn.1
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, zero_mul] at hm_eq; omega
        · exact hpos
      have hq_ndvd_m : ¬ q ∣ m := by
        intro hdvd
        have h1 : q ^ (k + 1) ∣ n := by
          rw [hm_eq, pow_succ, mul_comm (q ^ k) q]
          exact mul_dvd_mul_right hdvd (q ^ k)
        have hle := (hq_pr.pow_dvd_iff_le_factorization hn.1.ne').1 h1
        omega
      refine ⟨m, k, ⟨hm_pos, fun p hp => ?_⟩, hm_eq⟩
      rw [Nat.mem_primeFactors] at hp
      have hp_dvd_n : p ∣ n := hm_eq ▸ dvd_mul_of_dvd_left hp.2.1 _
      have hp_in := hn.2 p (Nat.mem_primeFactors.2 ⟨hp.1, hp_dvd_n, hn.1.ne'⟩)
      rcases mem_insert.1 hp_in with rfl | hpS
      · exact (hq_ndvd_m hp.2.1).elim
      · exact hpS
    -- Injectivity of `φ` on `{p : ℕ × ℕ | IsSmooth S p.1}`
    have hφ_inj : ∀ p₁ p₂ : ℕ × ℕ, IsSmooth S p₁.1 → IsSmooth S p₂.1 →
        φ p₁ = φ p₂ → p₁ = p₂ := by
      intro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ hm₁ hm₂ heq
      dsimp [φ] at heq
      have hnd₁ : ¬ q ∣ m₁ := fun h => hqS (hm₁.2 q (Nat.mem_primeFactors.2 ⟨hq_pr, h, hm₁.1.ne'⟩))
      have hnd₂ : ¬ q ∣ m₂ := fun h => hqS (hm₂.2 q (Nat.mem_primeFactors.2 ⟨hq_pr, h, hm₂.1.ne'⟩))
      have hk : k₁ = k₂ := by
        have h1 := congrArg (fun x => x.factorization q) heq
        simp only [Nat.factorization_mul hm₁.1.ne' (pow_ne_zero _ hq_pr.ne_zero),
          Nat.factorization_mul hm₂.1.ne' (pow_ne_zero _ hq_pr.ne_zero),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd₁,
          Nat.factorization_eq_zero_of_not_dvd hnd₂, zero_add,
          hq_pr.factorization_pow, Finsupp.single_eq_same] at h1
        exact h1
      subst hk
      have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right (pow_pos hq_pr.pos k₁) heq
      subst hm; rfl
    -- Product summability on `ℕ × ℕ`
    have hprod_norm : Summable (fun p : ℕ × ℕ => ‖gS p.1 * α q p.2‖) := by
      simp_rw [norm_mul]
      exact hS_norm.mul_of_nonneg hq_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    -- Transfer via `Equiv` between `{p : ℕ × ℕ // IsSmooth S p.1}` and `{n : ℕ // IsSmooth (insert q S) n}`
    let e : {p : ℕ × ℕ // IsSmooth S p.1} ≃ {n : ℕ // IsSmooth (insert q S) n} :=
      Equiv.ofBijective
        (fun p => ⟨φ p.1, by
          have hq_ndvd : ¬ q ∣ p.1.1 := fun hdvd =>
            hqS (p.2.2 q (Nat.mem_primeFactors.2 ⟨hq_pr, hdvd, p.2.1.ne'⟩))
          refine ⟨Nat.mul_pos p.2.1 (pow_pos hq_pr.pos p.1.2), fun r hr => ?_⟩
          rw [Nat.mem_primeFactors] at hr
          rcases hr.1.dvd_mul.1 hr.2.1 with hrm | hrq
          · exact mem_insert_of_mem (p.2.2 r (Nat.mem_primeFactors.2 ⟨hr.1, hrm, p.2.1.ne'⟩))
          · have hrq' : r = q := (Nat.prime_dvd_prime_iff_eq hr.1 hq_pr).1 (hr.1.dvd_of_dvd_pow hrq)
            rw [hrq']; exact mem_insert_self q S⟩)
        ⟨fun a b h => Subtype.ext (hφ_inj a.1 b.1 a.2 b.2 (congrArg Subtype.val h)),
         fun ⟨n, hn⟩ => by
           obtain ⟨m, k, hm, rfl⟩ := hsplit n hn
           exact ⟨⟨(m, k), hm⟩, rfl⟩⟩
    have hI_norm : Summable (fun n : ℕ => ‖gI n‖) := by
      have h1 : Summable (fun p : {p : ℕ × ℕ // IsSmooth S p.1} => ‖gS p.1.1 * α q p.1.2‖) :=
        hprod_norm.subtype _
      have h2 : Summable ((fun n : ℕ => ‖gI n‖) ∘
          (Subtype.val : {n : ℕ // n ∈ {n : ℕ | IsSmooth (insert q S) n}} → ℕ)) := by
        refine (e.summable_iff.1 ?_)
        refine h1.congr fun p => ?_
        change ‖gS p.1.1 * α q p.1.2‖ = ‖gI (p.1.1 * q ^ p.1.2)‖
        rw [hφ_val p.1.1 p.1.2 p.2]
      rw [summable_subtype_iff_indicator] at h2
      refine h2.congr fun n => ?_
      by_cases hn : IsSmooth (insert q S) n
      · simp [Set.indicator, hn]
      · simp [Set.indicator, hn, gI]
    refine ⟨hI_norm, ?_⟩
    rw [Finset.prod_insert hqS, mul_comm, ← hS_eq]
    have htsum_mul : (∑' m : ℕ, gS m) * (∑' k : ℕ, α q k) = ∑' p : ℕ × ℕ, gS p.1 * α q p.2 :=
      Summable.tsum_mul_tsum (Summable.of_norm hS_norm) (Summable.of_norm hq_norm)
        (Summable.of_norm hprod_norm)
    rw [htsum_mul]
    have hsub1 : (∑' n : ℕ, gI n) = ∑' n : {n : ℕ // IsSmooth (insert q S) n}, gI n.1 :=
      (tsum_subtype_eq_of_support_subset (s := {n : ℕ | IsSmooth (insert q S) n}) (fun n hn => by
        by_contra hnot
        have hnot' : ¬ IsSmooth (insert q S) n := hnot
        have h0 : gI n = 0 := by dsimp [gI]; simp [hnot']
        exact Function.mem_support.1 hn h0)).symm
    have hsub2 : (∑' p : ℕ × ℕ, gS p.1 * α q p.2) =
        ∑' p : {p : ℕ × ℕ // IsSmooth S p.1}, gS p.1.1 * α q p.1.2 :=
      (tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | IsSmooth S p.1}) (fun p hp => by
        by_contra hnot
        have hnot' : ¬ IsSmooth S p.1 := hnot
        have h0 : gS p.1 * α q p.2 = 0 := by dsimp [gS]; simp [hnot']
        exact Function.mem_support.1 hp h0)).symm
    rw [hsub1, hsub2, ← e.tsum_eq]
    refine tsum_congr fun p => ?_
    change gI (p.1.1 * q ^ p.1.2) = gS p.1.1 * α q p.1.2
    exact hφ_val p.1.1 p.1.2 p.2

/-! ### Section 2b: The `α = 3/4` Binomial Series and Multiplicative Divisor Function `d_{3/4}` -/

/-- Recurrence for `Ring.choose` on `ℝ`: `(k + 1) * choose r (k + 1) = (r - k) * choose r k`. -/
lemma ring_choose_succ_mul (r : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * Ring.choose r (k + 1) = (r - (k : ℝ)) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (n := k + 1) (k := k) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    mul_comm (Ring.choose r k)] at h
  exact h

/-- `c34 k = (-1)^k * choose (-3/4) k`, the Taylor coefficient of `(1 - z)^{-3/4}`. -/
def c34 (k : ℕ) : ℝ := (-1 : ℝ) ^ k * Ring.choose (-(3 : ℝ) / 4) k

lemma c34_zero : c34 0 = 1 := by simp [c34]

lemma c34_succ (k : ℕ) : c34 (k + 1) = ((k : ℝ) + 3 / 4) / ((k : ℝ) + 1) * c34 k := by
  have h := ring_choose_succ_mul (-(3 : ℝ) / 4) k
  have hk : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  dsimp [c34]
  rw [pow_succ, mul_assoc]
  have h1 : Ring.choose (-(3 : ℝ) / 4) (k + 1) = (-(3 : ℝ) / 4 - k) / ((k : ℝ) + 1) * Ring.choose (-(3 : ℝ) / 4) k := by
    rw [hk] at h; field_simp [hk_ne]; linarith
  rw [h1]; ring

lemma c34_pos (k : ℕ) : 0 < c34 k := by
  induction k with
  | zero => rw [c34_zero]; norm_num
  | succ k ih => rw [c34_succ]; positivity

lemma c34_le_one (k : ℕ) : c34 k ≤ 1 := by
  induction k with
  | zero => rw [c34_zero]
  | succ k ih =>
    rw [c34_succ]
    have hfrac : ((k : ℝ) + 3 / 4) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ((k : ℝ) + 3 / 4) / ((k : ℝ) + 1) * c34 k
        ≤ 1 * 1 := mul_le_mul hfrac ih (c34_pos k).le (by norm_num)
      _ = 1 := one_mul 1

lemma mul_c34_eq_sum (k : ℕ) : (k : ℝ) * c34 k = (3 / 4 : ℝ) * ∑ j ∈ range k, c34 j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, c34_succ]
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk_ne]

/-- Polynomial growth bound for `|Ring.choose r k|` for `|r| ≤ 4`: `|choose r k| ≤ (k + 1)^4`. -/
lemma abs_ring_choose_le {r : ℝ} (hr : |r| ≤ 4) (k : ℕ) :
    |Ring.choose r k| ≤ ((k + 1 : ℕ) : ℝ) ^ 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ring_choose_succ_mul r k
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hstep : |Ring.choose r (k + 1)| = |r - k| / ((k + 1 : ℕ) : ℝ) * |Ring.choose r k| := by
      have h1 : |Ring.choose r (k + 1)| = |((k + 1 : ℕ) : ℝ) * Ring.choose r (k + 1)| / ((k + 1 : ℕ) : ℝ) := by
        rw [abs_mul, abs_of_pos hk_pos, mul_div_cancel_left₀ _ hk_pos.ne']
      rw [h1, h, abs_mul, mul_div_right_comm]
    rw [hstep]
    have hnum : |r - (k : ℝ)| ≤ (k : ℝ) + 4 := by
      calc |r - (k : ℝ)| ≤ |r| + |(k : ℝ)| := abs_sub _ _
        _ = |r| + (k : ℝ) := by rw [abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
        _ ≤ 4 + (k : ℝ) := by linarith
        _ = (k : ℝ) + 4 := by ring
    have hratio : ((k : ℝ) + 4) / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ ((k + 2 : ℕ) : ℝ) ^ 4 := by
      have h1 : ((k : ℝ) + 4) / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 4 =
          ((k : ℝ) + 4) * ((k : ℝ) + 1) ^ 3 := by push_cast; field_simp [hk_pos.ne']
      rw [h1]; push_cast
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg ((k : ℝ)), sq_nonneg ((k : ℝ) + 1), sq_nonneg ((k : ℝ) ^ 2)]
    calc |r - (k : ℝ)| / ((k + 1 : ℕ) : ℝ) * |Ring.choose r k|
        ≤ ((k : ℝ) + 4) / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 4 :=
          mul_le_mul (div_le_div_of_nonneg_right hnum hk_pos.le) ih (abs_nonneg _) (by positivity)
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ 4 := hratio

/-- Summability of the binomial series `∑' k, ‖((-1)^k * choose r k : ℂ) * z^k‖` for `‖z‖ < 1` and `|r| ≤ 4`. -/
lemma summable_binomial_series {r : ℝ} (hr : |r| ≤ 4) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖(((-1 : ℝ) ^ k * Ring.choose r k : ℝ) : ℂ) * z ^ k‖) := by
  have hpoly : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 4 * ‖z‖ ^ k) := by
    have hbase := summable_pow_mul_geometric_of_norm_lt_one 4 (by rwa [Real.norm_of_nonneg (norm_nonneg z)] : ‖‖z‖‖ < 1)
    have hgeom := summable_geometric_of_lt_one (norm_nonneg z) hz
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((hbase.mul_left (16 : ℝ)).add (hgeom.mul_left (16 : ℝ)))
    have hk : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * (k : ℝ) ^ 4 + 16 := by
      rcases k with _ | k
      · norm_num
      · have hle : ((k + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hpow : ((k + 1 + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hle 4
        rw [mul_pow] at hpow
        have h24 : (2 : ℝ) ^ 4 = 16 := by norm_num
        rw [h24] at hpow
        linarith
    have hpow_nn : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
    have := mul_le_mul_of_nonneg_right hk hpow_nn
    linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hpoly
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (abs_ring_choose_le hr k) (pow_nonneg (norm_nonneg z) k)

/-- Multiplicative identity for binomial series: `g_a(z) * g_b(z) = g_{a + b}(z)` via Chu–Vandermonde. -/
lemma binomial_series_mul {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (((-1 : ℝ) ^ k * Ring.choose a k : ℝ) : ℂ) * z ^ k) *
      (∑' k : ℕ, (((-1 : ℝ) ^ k * Ring.choose b k : ℝ) : ℂ) * z ^ k) =
    ∑' k : ℕ, (((-1 : ℝ) ^ k * Ring.choose (a + b) k : ℝ) : ℂ) * z ^ k := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_binomial_series ha hz) (summable_binomial_series hb hz)]
  refine tsum_congr fun k => ?_
  have hcv := Ring.add_choose_eq (R := ℝ) (r := a) (s := b) k (Commute.all a b)
  rw [hcv]
  have hsum : ∀ p ∈ antidiagonal k,
      (((-1 : ℝ) ^ p.1 * Ring.choose a p.1 : ℝ) : ℂ) * z ^ p.1 *
        ((((-1 : ℝ) ^ p.2 * Ring.choose b p.2 : ℝ) : ℂ) * z ^ p.2) =
      (((-1 : ℝ) ^ k * (Ring.choose a p.1 * Ring.choose b p.2) : ℝ) : ℂ) * z ^ k := by
    intro p hp
    have hpk : p.1 + p.2 = k := mem_antidiagonal.1 hp
    rw [← hpk, pow_add (-1 : ℝ), pow_add z]
    push_cast; ring
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]

/-- Purely algebraic binomial power identity (zero branch cuts!):
for all `z : ℂ` with `‖z‖ < 1`, `(1 - z)^3 * (∑' k, (c34 k : ℂ) * z^k)^4 = 1`. -/
theorem one_sub_cube_mul_g34_pow_four {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) ^ 3 * (∑' k : ℕ, (c34 k : ℂ) * z ^ k) ^ 4 = 1 := by
  let g : ℝ → ℂ := fun r => ∑' k : ℕ, (((-1 : ℝ) ^ k * Ring.choose r k : ℝ) : ℂ) * z ^ k
  have hg34 : (∑' k : ℕ, (c34 k : ℂ) * z ^ k) = g (-(3 : ℝ) / 4) := rfl
  have hg0 : g 0 = 1 := by
    dsimp [g]
    rw [tsum_eq_single 0 (fun k hk => by simp [Ring.choose_zero_pos ℝ (Nat.pos_of_ne_zero hk)])]
    simp
  have hg1 : g 1 = 1 - z := by
    dsimp [g]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk => by
      simp only [mem_insert, mem_singleton, not_or] at hk
      have h2 : 2 ≤ k := by omega
      have hch : Ring.choose (1 : ℝ) k = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
        rw [show (2 : ℕ) + m = (m + 1) + 1 by omega, show (1 : ℝ) = (0 : ℝ) + 1 by ring,
          Ring.choose_succ_succ, Ring.choose_zero_pos ℝ (by omega), Ring.choose_zero_pos ℝ (by omega), add_zero]
      simp [hch])]
    simp; ring
  have hmul_g : ∀ a b : ℝ, |a| ≤ 4 → |b| ≤ 4 → g a * g b = g (a + b) :=
    fun a b ha hb => binomial_series_mul ha hb hz
  have hm1 : g (-(3 : ℝ) / 4) * g (-(3 : ℝ) / 4) = g (-(3 : ℝ) / 2) := by
    have := hmul_g (-(3 : ℝ) / 4) (-(3 : ℝ) / 4) (by norm_num) (by norm_num)
    rwa [show -(3 : ℝ) / 4 + -(3 : ℝ) / 4 = -(3 : ℝ) / 2 by norm_num] at this
  have hm2 : g (-(3 : ℝ) / 2) * g (-(3 : ℝ) / 2) = g (-3) := by
    have := hmul_g (-(3 : ℝ) / 2) (-(3 : ℝ) / 2) (by norm_num) (by norm_num)
    rwa [show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -3 by norm_num] at this
  have hm3 : g 1 * g 1 = g 2 := by
    have := hmul_g 1 1 (by norm_num) (by norm_num)
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at this
  have hm4 : g 2 * g 1 = g 3 := by
    have := hmul_g 2 1 (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) + 1 = 3 by norm_num] at this
  have hm5 : g 3 * g (-3) = g 0 := by
    have := hmul_g 3 (-3) (by norm_num) (by norm_num)
    rwa [show (3 : ℝ) + (-3) = 0 by norm_num] at this
  rw [hg34, ← hg1]
  calc g 1 ^ 3 * g (-(3 : ℝ) / 4) ^ 4
      = ((g 1 * g 1) * g 1) * ((g (-(3 : ℝ) / 4) * g (-(3 : ℝ) / 4)) * (g (-(3 : ℝ) / 4) * g (-(3 : ℝ) / 4))) := by ring
    _ = (g 2 * g 1) * (g (-(3 : ℝ) / 2) * g (-(3 : ℝ) / 2)) := by rw [hm3, hm1]
    _ = g 3 * g (-3) := by rw [hm4, hm2]
    _ = g 0 := hm5
    _ = 1 := hg0

/-- Norm identity for `g_{3/4}`: `‖∑' k, (c34 k : ℂ) * z^k‖^2 = ‖1 - z‖^(-3/2 : ℝ)`. -/
theorem norm_g34_sq {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑' k : ℕ, (c34 k : ℂ) * z ^ k‖ ^ 2 = ‖(1 : ℂ) - z‖ ^ (-(3 : ℝ) / 2) := by
  have h1 := congrArg (fun w : ℂ => ‖w‖) (one_sub_cube_mul_g34_pow_four hz)
  simp only [norm_mul, norm_pow, norm_one] at h1
  have hpos : 0 < ‖(1 : ℂ) - z‖ := by
    have hlt : 0 < 1 - ‖z‖ := by linarith
    have htri : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; simpa using this
    linarith
  have hpos_g : 0 ≤ ‖∑' k : ℕ, (c34 k : ℂ) * z ^ k‖ ^ 2 := sq_nonneg _
  have hsq : (‖∑' k : ℕ, (c34 k : ℂ) * z ^ k‖ ^ 2) ^ 2 = (‖(1 : ℂ) - z‖ ^ (-(3 : ℝ) / 2)) ^ 2 := by
    rw [← pow_mul, show (2 : ℕ) * 2 = 4 by rfl, ← Real.rpow_natCast (‖(1 : ℂ) - z‖ ^ (-(3 : ℝ) / 2)) 2,
      ← Real.rpow_mul hpos.le, show (-(3 : ℝ) / 2) * (2 : ℕ) = (-3 : ℝ) by norm_num,
      Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hne : ‖(1 : ℂ) - z‖ ^ 3 ≠ 0 := pow_ne_zero 3 hpos.ne'
    field_simp [hne]
    linarith
  exact (sq_eq_sq₀ hpos_g (Real.rpow_nonneg hpos.le _)).1 hsq

/-- The multiplicative divisor function `d_{3/4}(n) = ∏_{p ∣ n} c34 (v_p(n))` (and `0` at `0`). -/
def d34 (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, c34 (n.factorization p)

lemma d34_zero : d34 0 = 0 := by simp [d34]

lemma d34_one : d34 1 = 1 := by simp [d34]

lemma d34_nonneg (n : ℕ) : 0 ≤ d34 n := by
  dsimp [d34]; split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun p _ => (c34_pos _).le

lemma d34_le_one (n : ℕ) : d34 n ≤ 1 := by
  dsimp [d34]; split_ifs
  · norm_num
  · exact real_prod_le_one n.primeFactors _ (fun p _ => (c34_pos _).le) (fun p _ => c34_le_one _)

lemma d34_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    d34 (a * b) = d34 a * d34 b := by
  have hab : a * b ≠ 0 := (Nat.mul_pos ha hb).ne'
  dsimp [d34]
  simp only [hab, ha.ne', hb.ne', ite_false]
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ndvd : ¬ p ∣ b := fun hdvd =>
      Finset.disjoint_left.1 hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hb.ne'⟩)
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ndvd : ¬ p ∣ a := fun hdvd =>
      Finset.disjoint_right.1 hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, hdvd, ha.ne'⟩)
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd, zero_add]

lemma d34_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : d34 (p ^ k) = c34 k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [d34_one, c34_zero]
  · dsimp [d34]
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    simp only [hne, ite_false, Nat.primeFactors_pow p hk, hp.primeFactors,
      Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- Exact convolution identity: `d34 n * log n = (3/4) * ∑ d ∈ n.divisors, d34 (n / d) * Λ d`. -/
theorem d34_mul_log_eq_conv (n : ℕ) (hn : 0 < n) :
    d34 n * log (n : ℝ) = (3 / 4 : ℝ) * ∑ d ∈ n.divisors, d34 (n / d) * ArithmeticFunction.vonMangoldt d := by
  -- Both sides vanish at `n = 1` and agree on `a * b` for coprime `a, b`
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [d34_one]
  | prime_pow p k hp hk =>
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    rw [d34_prime_pow hp k, Nat.cast_pow, Real.log_pow, ← mul_assoc, mul_comm (c34 k),
      mul_c34_eq_sum k, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, ArithmeticFunction.vonMangoldt_apply_one, mul_zero, add_zero]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    -- Reindex `j ∈ range k` via `r = k - 1 - j`
    have hterm : ∀ j ∈ range k,
        d34 (p ^ k / p ^ (j + 1)) * ArithmeticFunction.vonMangoldt (p ^ (j + 1)) =
        c34 (k - 1 - j) * log (p : ℝ) := by
      intro j hj
      have hj_lt : j < k := mem_range.1 hj
      rw [Nat.pow_div (by omega) hp.pos, show k - (j + 1) = k - 1 - j by omega,
        d34_prime_pow hp, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul (s := range k) (f := fun j => c34 (k - 1 - j)),
      Finset.sum_range_reflect, Finset.sum_mul]
  | coprime a b ha1 hb1 hcop iha ihb =>
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    rw [d34_mul_coprime ha hb hcop, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      mul_add, show d34 a * d34 b * log a = d34 b * (d34 a * log a) by ring,
      show d34 a * d34 b * log b = d34 a * (d34 b * log b) by ring,
      iha ha, ihb hb]
    -- Split `(a * b).divisors` via bijection `a.divisors ×ˢ b.divisors ≃ (a * b).divisors`
    have hdiv_bij : ∑ d ∈ (a * b).divisors, d34 (a * b / d) * ArithmeticFunction.vonMangoldt d =
        ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, d34 (a * b / (u * v)) * ArithmeticFunction.vonMangoldt (u * v) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        rw [Nat.mem_divisors]
        exact ⟨mul_dvd_mul hp.1.1 hp.2.1, (Nat.mul_pos ha hb).ne'⟩
      · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
        rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
        have hcop_u1v2 : u₁.Coprime v₂ := hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
        have hcop_u2v1 : u₂.Coprime v₁ := hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
        have hu12 : u₁ ∣ u₂ := hcop_u1v2.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right u₁ v₁)
        have hu21 : u₂ ∣ u₁ := hcop_u2v1.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right u₂ v₂)
        have hu : u₁ = u₂ := Nat.dvd_antisymm hu12 hu21
        have hv12 : v₁ ∣ v₂ := hcop_u2v1.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left v₁ u₁)
        have hv21 : v₂ ∣ v₁ := hcop_u1v2.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left v₂ u₂)
        have hv : v₁ = v₂ := Nat.dvd_antisymm hv12 hv21
        ext <;> assumption
      · intro d hd
        rw [Nat.mem_divisors] at hd
        set u := Nat.gcd d a
        set v := Nat.gcd d b
        have hu_dvd : u ∣ a := Nat.gcd_dvd_right d a
        have hv_dvd : v ∣ b := Nat.gcd_dvd_right d b
        have hcop_uv : u.Coprime v := hcop.coprime_dvd_left hu_dvd |>.coprime_dvd_right hv_dvd
        have hmul_eq : u * v = d := by
          have hd1 : u * v ∣ d := hcop_uv.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
          have hd2 : d ∣ u * v := by
            -- `d ∣ a * b` implies `d / u ∣ b` since `(d / u).Coprime (a / u)`
            have hu_d : u ∣ d := Nat.gcd_dvd_left d a
            have hcop_da : (d / u).Coprime (a / u) :=
              Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d ha)
            have hdiv_dvd : d / u ∣ (a / u) * b := by
              have h1 : u * (d / u) ∣ u * ((a / u) * b) := by
                rw [Nat.mul_div_cancel' hu_d, ← mul_assoc, Nat.mul_div_cancel' hu_dvd]; exact hd.1
              exact (Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right d ha)).1 h1
            have hdu_b : d / u ∣ b := hcop_da.dvd_of_dvd_mul_left hdiv_dvd
            have hdu_v : d / u ∣ v := Nat.dvd_gcd (Nat.div_dvd_of_dvd hu_d) hdu_b
            calc d = u * (d / u) := (Nat.mul_div_cancel' hu_d).symm
              _ ∣ u * v := mul_dvd_mul_left u hdu_v
          exact Nat.dvd_antisymm hd1 hd2
        exact ⟨(u, v), mem_product.2 ⟨Nat.mem_divisors.2 ⟨hu_dvd, ha.ne'⟩, Nat.mem_divisors.2 ⟨hv_dvd, hb.ne'⟩⟩, hmul_eq⟩
      · rintro ⟨u, v⟩ _; rfl
    rw [mul_left_comm (d34 b), mul_left_comm (d34 a), ← mul_add, hdiv_bij]
    -- `Λ (u * v)` vanishes unless `u = 1` or `v = 1` (since `gcd u v = 1` and `Λ` is supported on prime powers!)
    have hvan : ∀ u ∈ a.divisors, ∀ v ∈ b.divisors,
        d34 (a * b / (u * v)) * ArithmeticFunction.vonMangoldt (u * v) =
        (if v = 1 then d34 b * (d34 (a / u) * ArithmeticFunction.vonMangoldt u) else 0) +
        (if u = 1 then d34 a * (d34 (b / v) * ArithmeticFunction.vonMangoldt v) else 0) := by
      intro u hu v hv
      have hu_dvd : u ∣ a := Nat.dvd_of_mem_divisors hu
      have hv_dvd : v ∣ b := Nat.dvd_of_mem_divisors hv
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd ha
      have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hv_dvd hb
      have hdiv_eq : a * b / (u * v) = (a / u) * (b / v) := Nat.mul_div_mul_comm hu_dvd hv_dvd
      have hcop_q : (a / u).Coprime (b / v) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hu_dvd) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hv_dvd)
      have hau_pos : 0 < a / u := Nat.div_pos (Nat.le_of_dvd ha hu_dvd) hu_pos
      have hbv_pos : 0 < b / v := Nat.div_pos (Nat.le_of_dvd hb hv_dvd) hv_pos
      rw [hdiv_eq, d34_mul_coprime hau_pos hbv_pos hcop_q]
      by_cases hv1 : v = 1
      · subst hv1; simp [Nat.div_one]; ring
      · by_cases hu1 : u = 1
        · subst hu1; simp [Nat.div_one, hv1]; ring
        · simp only [hv1, hu1, ite_false, add_zero]
          have hcop_uv : u.Coprime v := hcop.coprime_dvd_left hu_dvd |>.coprime_dvd_right hv_dvd
          have hnotpp : ¬ IsPrimePow (u * v) := by
            rintro ⟨p, k, hp_pr, hk_pos, hpk⟩
            have hp : p.Prime := Nat.prime_iff.2 hp_pr
            obtain ⟨q1, hq1_pr, hq1_dvd⟩ := Nat.exists_prime_and_dvd hu1
            obtain ⟨q2, hq2_pr, hq2_dvd⟩ := Nat.exists_prime_and_dvd hv1
            have hq1_eq : q1 = p := (Nat.prime_dvd_prime_iff_eq hq1_pr hp).1
              (hq1_pr.dvd_of_dvd_pow (hpk ▸ dvd_mul_of_dvd_left hq1_dvd v))
            have hq2_eq : q2 = p := (Nat.prime_dvd_prime_iff_eq hq2_pr hp).1
              (hq2_pr.dvd_of_dvd_pow (hpk ▸ dvd_mul_of_dvd_right hq2_dvd u))
            rw [hq1_eq] at hq1_dvd
            rw [hq2_eq] at hq2_dvd
            have hd : p ∣ Nat.gcd u v := Nat.dvd_gcd hq1_dvd hq2_dvd
            rw [hcop_uv.gcd_eq_one] at hd
            exact hp.not_dvd_one hd
          rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hnotpp, mul_zero]
    have hsum_eq : ∑ u ∈ a.divisors, ∑ v ∈ b.divisors,
        d34 (a * b / (u * v)) * ArithmeticFunction.vonMangoldt (u * v) =
        d34 b * (∑ u ∈ a.divisors, d34 (a / u) * ArithmeticFunction.vonMangoldt u) +
        d34 a * (∑ v ∈ b.divisors, d34 (b / v) * ArithmeticFunction.vonMangoldt v) := by
      calc ∑ u ∈ a.divisors, ∑ v ∈ b.divisors,
            d34 (a * b / (u * v)) * ArithmeticFunction.vonMangoldt (u * v)
          = ∑ u ∈ a.divisors, ∑ v ∈ b.divisors,
            ((if v = 1 then d34 b * (d34 (a / u) * ArithmeticFunction.vonMangoldt u) else 0) +
             (if u = 1 then d34 a * (d34 (b / v) * ArithmeticFunction.vonMangoldt v) else 0)) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hvan u hu v hv
        _ = (∑ u ∈ a.divisors, ∑ v ∈ b.divisors,
              if v = 1 then d34 b * (d34 (a / u) * ArithmeticFunction.vonMangoldt u) else 0) +
            (∑ u ∈ a.divisors, ∑ v ∈ b.divisors,
              if u = 1 then d34 a * (d34 (b / v) * ArithmeticFunction.vonMangoldt v) else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = d34 b * (∑ u ∈ a.divisors, d34 (a / u) * ArithmeticFunction.vonMangoldt u) +
            d34 a * (∑ v ∈ b.divisors, d34 (b / v) * ArithmeticFunction.vonMangoldt v) := by
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_ite_eq' b.divisors 1, ite_eq_left (Nat.one_mem_divisors.2 hb.ne')]
            · rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_ite_eq' a.divisors 1, ite_eq_left (Nat.one_mem_divisors.2 ha.ne')]
    rw [hsum_eq]

/-- Elementary Mertens upper bound on `∑_{p ≤ x} 1 / p ≤ log (log x) + 66` for `x ≥ 2`. -/
lemma sum_inv_prime_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ log (log x) + 66 := by
  have hm := mertens_second_Ioc (a := 2) (b := x) le_rfl hx
  have hlog2 : (1 : ℝ) / 2 ≤ log 2 := half_le_log_two
  have hlogx : 0 < log x := log_pos (by linarith)
  have hsplit : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p =
      (1 : ℝ) / 2 + ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => (2 : ℝ) < p), (1 : ℝ) / p := by
    have h2mem : 2 ∈ Nat.primesLE ⌊x⌋₊ := by
      rw [Nat.mem_primesLE]
      exact ⟨(Nat.le_floor_iff (by linarith)).2 hx, Nat.prime_two⟩
    rw [← Finset.add_sum_erase _ _ h2mem]
    have h2eq : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h2eq]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hne, hle, hp⟩
      have hp2 := hp.two_le
      refine ⟨⟨hle, hp⟩, ?_⟩
      exact_mod_cast (by omega : 2 < p)
    · rintro ⟨⟨hle, hp⟩, hgt⟩
      have hgt' : 2 < p := by exact_mod_cast hgt
      exact ⟨by omega, hle, hp⟩
  rw [hsplit]
  have habs := (abs_le.1 hm).2
  have hlog_div : log (log x / log 2) = log (log x) - log (log 2) :=
    Real.log_div hlogx.ne' (by linarith)
  have hneg_log2 : -log (log 2) ≤ 1 := by
    have : (Real.exp (-1 : ℝ)) ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have := Real.log_le_log (Real.exp_pos _) (this.trans hlog2)
    rw [Real.log_exp] at this; linarith
  have h32 : 32 / log 2 ≤ 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- Bound on `∑_{n ∈ Ioc 0 N} d34 n / n ≤ C * (log N)^(3/4)` for `N ≥ 2`. -/
theorem sum_d34_div_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Ioc 0 N, d34 n / (n : ℝ) ≤ Real.exp 55 * (log (N : ℝ)) ^ ((3 : ℝ) / 4) := by
  set S := Nat.primesLE N
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
  -- Apply `tsum_smooth_eq_prod_tsum` with `α p k = (c34 k / p^k : ℂ)`
  let α : ℕ → ℕ → ℂ := fun p k => ((c34 k / (p : ℝ) ^ k : ℝ) : ℂ)
  have hα0 : ∀ p ∈ S, α p 0 = 1 := fun p _ => by simp [α, c34_zero]
  have hα_sum : ∀ p ∈ S, Summable (fun k : ℕ => ‖α p k‖) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
    have hlt : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (by positivity) hlt)
    dsimp [α]
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (c34_pos k).le (by positivity)),
      one_div_pow]
    exact div_le_div_of_nonneg_right (c34_le_one k) (by positivity)
  obtain ⟨hsm_norm, hsm_eq⟩ := tsum_smooth_eq_prod_tsum S hS_pr α hα0 hα_sum
  -- Every `n ∈ Ioc 0 N` is `S`-smooth and contributes `d34 n / n` as a real part
  have hterm_eq : ∀ n ∈ Ioc 0 N,
      (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0) = ((d34 n / (n : ℝ) : ℝ) : ℂ) := by
    intro n hn
    rw [mem_Ioc] at hn
    have hsm : IsSmooth S n := by
      refine ⟨hn.1, fun p hp => ?_⟩
      rw [Nat.mem_primesLE]
      exact ⟨(Nat.le_of_dvd hn.1 (Nat.dvd_of_mem_primeFactors hp)).trans hn.2, Nat.prime_of_mem_primeFactors hp⟩
    simp only [hsm, ite_true, α, ← Complex.ofReal_prod]
    congr 1
    have hsub : n.primeFactors ⊆ S := fun p hp => hsm.2 p hp
    rw [← Finset.prod_subset hsub (fun p _ hpnot => by
      have : n.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
      simp [this, c34_zero])]
    rw [Finset.prod_div_distrib]
    congr 1
    · dsimp [d34]; simp [hn.1.ne']
    · have hfac := Nat.prod_factorization_pow_eq_self hn.1.ne'
      have hcast : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      exact_mod_cast (by simpa [Nat.support_factorization, Finsupp.prod] using hfac :
        ∏ p ∈ n.primeFactors, p ^ n.factorization p = n)
  -- Bound the finite sum by the infinite sum of real parts (all terms ≥ 0)
  have hreal_nonneg : ∀ n : ℕ, 0 ≤ ((if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0)).re := by
    intro n; split_ifs
    · rw [show (∏ p ∈ S, α p (n.factorization p)) = ((∏ p ∈ S, c34 (n.factorization p) / (p : ℝ) ^ n.factorization p : ℝ) : ℂ) by
        dsimp [α]; push_cast; rfl]
      rw [Complex.ofReal_re]
      exact Finset.prod_nonneg fun p _ => div_nonneg (c34_pos _).le (by positivity)
    · simp
  have hre_summ : Summable (fun n : ℕ => (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re) :=
    (Complex.reCLM.summable (Summable.of_norm hsm_norm))
  have hle_tsum : ∑ n ∈ Ioc 0 N, d34 n / (n : ℝ) ≤
      (∏ p ∈ S, ∑' k : ℕ, α p k).re := by
    have hmap := Complex.reCLM.map_tsum (Summable.of_norm hsm_norm)
    change (∑' n : ℕ, if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re =
      ∑' n : ℕ, (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re at hmap
    rw [← hsm_eq, hmap]
    have h1 : ∑ n ∈ Ioc 0 N, d34 n / (n : ℝ) =
        ∑ n ∈ Ioc 0 N, (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re :=
      Finset.sum_congr rfl fun n hn => by rw [hterm_eq n hn, Complex.ofReal_re]
    rw [h1]
    exact hre_summ.sum_le_tsum (Ioc 0 N) (fun n _ => hreal_nonneg n)
  -- Each Euler factor has norm `(1 - 1/p)^{-3/4}`!
  have hprod_le : (∏ p ∈ S, ∑' k : ℕ, α p k).re ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4) := by
    have hre_le : (∏ p ∈ S, ∑' k : ℕ, α p k).re ≤ ‖∏ p ∈ S, ∑' k : ℕ, α p k‖ := Complex.re_le_norm _
    refine hre_le.trans ?_
    rw [norm_prod]
    refine real_prod_le_prod S _ _ (fun _ _ => norm_nonneg _) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
    have hz : ‖((1 / (p : ℝ) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_one (by linarith)]; linarith
    have heq_s : (∑' k : ℕ, α p k) = ∑' k : ℕ, (c34 k : ℂ) * ((1 / (p : ℝ) : ℝ) : ℂ) ^ k := by
      refine tsum_congr fun k => ?_; dsimp [α]; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq_s]
    have hsq := norm_g34_sq hz
    have h1z : ‖(1 : ℂ) - ((1 / (p : ℝ) : ℝ) : ℂ)‖ = 1 - (1 : ℝ) / p := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)]
    rw [h1z] at hsq
    have hpos1 : 0 < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hsq2 : (‖∑' k : ℕ, (c34 k : ℂ) * ((1 / (p : ℝ) : ℝ) : ℂ) ^ k‖) ^ 2 =
        ((1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4)) ^ 2 := by
      rw [hsq, ← Real.rpow_natCast ((1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4)) 2,
        ← Real.rpow_mul hpos1.le]; norm_num
    exact ((sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hpos1.le _)).1 hsq2).le
  -- Bound `∏ p ∈ S, (1 - 1/p)^{-3/4} ≤ exp ((3/4) * (∑ 1/p + ∑ 2/p²)) ≤ exp 55 * (log N)^(3/4)`
  have hlog_bd : ∏ p ∈ S, (1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4) ≤
      Real.exp 55 * (log (N : ℝ)) ^ ((3 : ℝ) / 4) := by
    have hterm : ∀ p ∈ S, (1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4) ≤
        Real.exp ((3 / 4 : ℝ) * (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
      have hx_le : (1 : ℝ) / p ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpos : 0 < 1 - (1 : ℝ) / p := by linarith
      rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
      have hneg_log : -log (1 - (1 : ℝ) / p) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
        rw [← Real.log_inv]
        have h1 : log ((1 - (1 : ℝ) / p)⁻¹) ≤ (1 - (1 : ℝ) / p)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (1 - (1 : ℝ) / p)⁻¹ - 1 = (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) := by
          field_simp [hpos.ne', hp0, hpm]; ring
        have h3 : (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) = (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) := by
          field_simp [hpos.ne', hp0, hpm]; ring
        have h4 : (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) ≤ 2 / (p : ℝ) ^ 2 := by
          rw [div_le_iff₀ hpos, one_div_pow]
          have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / (p : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 2)
          have hsimp : 2 / (p : ℝ) ^ 2 * (1 / 2) = 1 / (p : ℝ) ^ 2 := by ring
          linarith
        linarith
      nlinarith
    have hprod_exp : ∏ p ∈ S, (1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4) ≤
        Real.exp ((3 / 4 : ℝ) * (∑ p ∈ S, (1 : ℝ) / p + ∑ p ∈ S, (2 : ℝ) / (p : ℝ) ^ 2)) := by
      calc ∏ p ∈ S, (1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4)
          ≤ ∏ p ∈ S, Real.exp ((3 / 4 : ℝ) * (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2)) :=
            real_prod_le_prod S _ _ (fun p hp => Real.rpow_nonneg (by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
              rw [sub_nonneg, div_le_one (by linarith)]; linarith) _) hterm
        _ = Real.exp (∑ p ∈ S, (3 / 4 : ℝ) * (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := by
            rw [Real.exp_sum]
        _ = Real.exp ((3 / 4 : ℝ) * (∑ p ∈ S, (1 : ℝ) / p + ∑ p ∈ S, (2 : ℝ) / (p : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    -- Bound `∑_{p ∈ S} 2 / p² ≤ 2` via telescoping `1/k² ≤ 1/(k-1) - 1/k` for `k ≥ 2`
    have hsq_sum : ∑ p ∈ S, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
      have hsub : S ⊆ Icc 2 N := fun p hp => by
        rw [Nat.mem_primesLE] at hp; exact mem_Icc.2 ⟨hp.2.two_le, hp.1⟩
      have hle1 : ∑ p ∈ S, (2 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ k ∈ Icc 2 N, (2 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have htele_eq : ∀ m : ℕ, 2 ≤ m →
          ∑ k ∈ Icc 2 m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [show Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
            Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
          simp only [Nat.add_sub_cancel]; ring
      have htele : ∑ k ∈ Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
        have hstep : ∀ k ∈ Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
          intro k hk
          have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
          rw [hk1]
          have hkp : (0 : ℝ) < k := by positivity
          have hkm : (0 : ℝ) < (k : ℝ) - 1 := by
            have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
            linarith
          have hsub_eq : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
            field_simp [hkm.ne', hkp.ne']; ring
          rw [hsub_eq]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        calc ∑ k ∈ Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2
            ≤ ∑ k ∈ Icc 2 N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum hstep
          _ = 1 - 1 / (N : ℝ) := htele_eq N hN
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      have h2eq : ∑ k ∈ Icc 2 N, (2 : ℝ) / (k : ℝ) ^ 2 = 2 * ∑ k ∈ Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hprime_sum : ∑ p ∈ S, (1 : ℝ) / p ≤ log (log (N : ℝ)) + 66 := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have := sum_inv_prime_le hN2
      simpa [S, Nat.floor_natCast] using this
    have hlogN_pos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
    calc ∏ p ∈ S, (1 - (1 : ℝ) / p) ^ (-(3 : ℝ) / 4)
        ≤ Real.exp ((3 / 4 : ℝ) * (∑ p ∈ S, (1 : ℝ) / p + ∑ p ∈ S, (2 : ℝ) / (p : ℝ) ^ 2)) := hprod_exp
      _ ≤ Real.exp (55 + (3 / 4 : ℝ) * log (log (N : ℝ))) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 55 * Real.exp ((3 / 4 : ℝ) * log (log (N : ℝ))) := Real.exp_add _ _
      _ = Real.exp 55 * (log (N : ℝ)) ^ ((3 : ℝ) / 4) := by
          rw [Real.rpow_def_of_pos hlogN_pos, mul_comm (log (log (N : ℝ)))]
  exact hle_tsum.trans (hprod_le.trans hlog_bd)

/-- Upper bound on the partial sum of `d_{3/4}`: for all `N ≥ 2`,
`∑_{n ∈ Ioc 0 N} d34 n ≤ C * N / (log N)^(1/4)` (using Chebyshev `ψ(x) ≤ 6 x` + `sum_d34_div_le`). -/
theorem sum_d34_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Ioc 0 N, d34 n ≤ (9 * Real.exp 55 + 2) * (N : ℝ) / (log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < log (N : ℝ) := log_pos (by linarith)
  -- Step 1: `∑_{n ≤ N} d34 n * log n = (3/4) * ∑_{a ≤ N} d34 a * ψ(N / a) ≤ (9/2) * N * ∑_{a ≤ N} d34 a / a`
  have hlog_sum : ∑ n ∈ Ioc 0 N, d34 n * log (n : ℝ) ≤
      (9 / 2 : ℝ) * Real.exp 55 * (N : ℝ) * (log (N : ℝ)) ^ ((3 : ℝ) / 4) := by
    have hconv : ∑ n ∈ Ioc 0 N, d34 n * log (n : ℝ) =
        (3 / 4 : ℝ) * ∑ a ∈ Ioc 0 N, d34 a * ∑ d ∈ Ioc 0 (N / a), ArithmeticFunction.vonMangoldt d := by
      calc ∑ n ∈ Ioc 0 N, d34 n * log (n : ℝ)
          = ∑ n ∈ Ioc 0 N, (3 / 4 : ℝ) * ∑ d ∈ n.divisors, d34 (n / d) * ArithmeticFunction.vonMangoldt d :=
            Finset.sum_congr rfl fun n hn => d34_mul_log_eq_conv n (mem_Ioc.1 hn).1
        _ = (3 / 4 : ℝ) * ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, d34 (n / d) * ArithmeticFunction.vonMangoldt d := by
            rw [Finset.mul_sum]
        _ = (3 / 4 : ℝ) * ∑ a ∈ Ioc 0 N, d34 a * ∑ d ∈ Ioc 0 (N / a), ArithmeticFunction.vonMangoldt d := by
            congr 1
            -- Bijection between `{(n, d) | n ∈ Ioc 0 N, d ∣ n}` and `{(a, d) | a ∈ Ioc 0 N, d ∈ Ioc 0 (N / a)}` via `n = a * d`
            rw [Finset.sum_sigma', Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _), Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
            · rintro ⟨n, d⟩ hp
              simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at hp ⊢
              have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 hp.1.1
              have ha_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hp.1.1 hp.2.1) hd_pos
              have ha_le : n / d ≤ N := (Nat.div_le_self n d).trans hp.1.2
              have hd_le : d ≤ N / (n / d) := by
                rw [Nat.le_div_iff_mul_le ha_pos, mul_comm, Nat.div_mul_cancel hp.2.1]
                exact hp.1.2
              exact ⟨⟨ha_pos, ha_le⟩, ⟨hd_pos, hd_le⟩⟩
            · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
              obtain ⟨hdiv, rfl⟩ := heq
              simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at hp₁ hp₂
              have hn : n₁ = n₂ := by
                rw [← Nat.div_mul_cancel hp₁.2.1, ← Nat.div_mul_cancel hp₂.2.1, hdiv]
              subst hn; rfl
            · rintro ⟨a, d⟩ hp
              simp only [mem_sigma, mem_Ioc] at hp
              have had_pos : 0 < a * d := Nat.mul_pos hp.1.1 hp.2.1
              have had_le : a * d ≤ N := by
                rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.1.1).1 hp.2.2
              refine ⟨⟨a * d, d⟩, ?_, ?_⟩
              · simp only [mem_sigma, mem_Ioc, Nat.mem_divisors]
                exact ⟨⟨had_pos, had_le⟩, dvd_mul_left d a, had_pos.ne'⟩
              · simp [Nat.mul_div_cancel a hp.2.1]
            · rintro ⟨n, d⟩ _; rfl
    rw [hconv]
    have hpsi_bd : ∀ a ∈ Ioc 0 N,
        ∑ d ∈ Ioc 0 (N / a), ArithmeticFunction.vonMangoldt d ≤ 6 * ((N : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.1 ha).1
      have h1 : ∑ d ∈ Ioc 0 (N / a), ArithmeticFunction.vonMangoldt d = Chebyshev.psi ((N / a : ℕ) : ℝ) := by
        simp [Chebyshev.psi, Nat.floor_natCast]
      rw [h1]
      have h2 := Chebyshev.psi_le_const_mul_self (x := ((N / a : ℕ) : ℝ)) (by positivity)
      have h3 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := Nat.cast_div_le
      have h4 : log 4 ≤ 2 := by
        have h4lt : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
        exact (Real.log_le_log (by norm_num) h4lt).trans (by rw [Real.log_exp])
      nlinarith
    calc (3 / 4 : ℝ) * ∑ a ∈ Ioc 0 N, d34 a * ∑ d ∈ Ioc 0 (N / a), ArithmeticFunction.vonMangoldt d
        ≤ (3 / 4 : ℝ) * ∑ a ∈ Ioc 0 N, d34 a * (6 * ((N : ℝ) / (a : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (hpsi_bd a ha) (d34_nonneg a)) (by norm_num)
      _ = (9 / 2 : ℝ) * (N : ℝ) * ∑ a ∈ Ioc 0 N, d34 a / (a : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (9 / 2 : ℝ) * (N : ℝ) * (Real.exp 55 * (log (N : ℝ)) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (sum_d34_div_le hN) (by positivity)
      _ = (9 / 2 : ℝ) * Real.exp 55 * (N : ℝ) * (log (N : ℝ)) ^ ((3 : ℝ) / 4) := by ring
  -- Step 2: Split `n ≤ √N` vs `√N < n ≤ N`
  set M := ⌊√(N : ℝ)⌋₊
  have hsplit : ∑ n ∈ Ioc 0 N, d34 n =
      ∑ n ∈ (Ioc 0 N).filter (fun n => n ≤ M), d34 n +
      ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), d34 n :=
    (Finset.sum_filter_add_sum_filter_not (Ioc 0 N) (fun n => n ≤ M) d34).symm
  have hsmall : ∑ n ∈ (Ioc 0 N).filter (fun n => n ≤ M), d34 n ≤ √(N : ℝ) := by
    calc ∑ n ∈ (Ioc 0 N).filter (fun n => n ≤ M), d34 n
        ≤ ∑ _n ∈ (Ioc 0 N).filter (fun n => n ≤ M), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => d34_le_one n
      _ = (((Ioc 0 N).filter (fun n => n ≤ M)).card : ℝ) := by simp
      _ ≤ ((Ioc 0 M).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun n hn => by
            simp only [mem_filter, mem_Ioc] at hn ⊢; exact ⟨hn.1.1, hn.2⟩)
      _ = (M : ℝ) := by simp
      _ ≤ √(N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hlarge : ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), d34 n ≤
      9 * Real.exp 55 * (N : ℝ) / (log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hlog_ge : ∀ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), (1 / 2 : ℝ) * log (N : ℝ) ≤ log (n : ℝ) := by
      intro n hn
      simp only [mem_filter, mem_Ioc, not_le] at hn
      have hlt : √(N : ℝ) < (n : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn.2)
      have h1 := Real.log_le_log (Real.sqrt_pos.2 hN_pos) hlt.le
      rw [Real.log_sqrt hN_pos.le] at h1; linarith
    have hmul : (1 / 2 : ℝ) * log (N : ℝ) * ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), d34 n ≤
        ∑ n ∈ Ioc 0 N, d34 n * log (n : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), (1 / 2 : ℝ) * log (N : ℝ) * d34 n
          ≤ ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), d34 n * log (n : ℝ) :=
            Finset.sum_le_sum fun n hn => by
              rw [mul_comm (d34 n)]; exact mul_le_mul_of_nonneg_right (hlog_ge n hn) (d34_nonneg n)
        _ ≤ ∑ n ∈ Ioc 0 N, d34 n * log (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ =>
              mul_nonneg (d34_nonneg n) (Real.log_natCast_nonneg n)
    have hle_tot := hmul.trans hlog_sum
    have hrpow_id : (log (N : ℝ)) ^ ((3 : ℝ) / 4) / log (N : ℝ) = 1 / (log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h1 : (log (N : ℝ)) ^ ((3 : ℝ) / 4) * (log (N : ℝ)) ^ ((1 : ℝ) / 4) = log (N : ℝ) := by
        rw [← Real.rpow_add hlogN]; norm_num
      field_simp [hlogN.ne', (Real.rpow_pos_of_pos hlogN _).ne']
      linarith
    have hdiv : ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), d34 n ≤
        9 * Real.exp 55 * (N : ℝ) * ((log (N : ℝ)) ^ ((3 : ℝ) / 4) / log (N : ℝ)) := by
      have hpos_half : 0 < (1 / 2 : ℝ) * log (N : ℝ) := by positivity
      rw [show 9 * Real.exp 55 * (N : ℝ) * ((log (N : ℝ)) ^ ((3 : ℝ) / 4) / log (N : ℝ)) =
        ((9 / 2 : ℝ) * Real.exp 55 * (N : ℝ) * (log (N : ℝ)) ^ ((3 : ℝ) / 4)) / ((1 / 2 : ℝ) * log (N : ℝ)) by
          field_simp [hlogN.ne']]
      exact (le_div_iff₀' hpos_half).2 hle_tot
    rw [hrpow_id] at hdiv
    linarith [show 9 * Real.exp 55 * (N : ℝ) * (1 / (log (N : ℝ)) ^ ((1 : ℝ) / 4)) =
      9 * Real.exp 55 * (N : ℝ) / (log (N : ℝ)) ^ ((1 : ℝ) / 4) by ring]
  -- Also `√N ≤ 2 * N / (log N)^(1/4)` since `(log N)^(1/4) ≤ log N ≤ √N * 2` (in fact `log x ≤ 2 * √x` for all `x > 0`!)
  have hsqrt_le : √(N : ℝ) ≤ 2 * (N : ℝ) / (log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN _)]
    have hlog_le : log (N : ℝ) ≤ 2 * √(N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN_pos)
      rw [Real.log_sqrt hN_pos.le] at h1; linarith
    have hrpow_le : (log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 * √(N : ℝ) := by
      by_cases h1 : log (N : ℝ) ≤ 1
      · calc (log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow hlogN.le h1 (by norm_num)
          _ = 1 := Real.one_rpow _
          _ ≤ 2 * √(N : ℝ) := by
              have : (1 : ℝ) ≤ √(N : ℝ) := (Real.le_sqrt (by norm_num) hN_pos.le).2 (by nlinarith)
              linarith
      · push Not at h1
        calc (log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤ (log (N : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
          _ = log (N : ℝ) := Real.rpow_one _
          _ ≤ 2 * √(N : ℝ) := hlog_le
    calc √(N : ℝ) * (log (N : ℝ)) ^ ((1 : ℝ) / 4)
        ≤ √(N : ℝ) * (2 * √(N : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg _)
      _ = 2 * (√(N : ℝ) * √(N : ℝ)) := by ring
      _ = 2 * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  rw [hsplit]
  calc ∑ n ∈ (Ioc 0 N).filter (fun n => n ≤ M), d34 n + ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n ≤ M), d34 n
      ≤ 2 * (N : ℝ) / (log (N : ℝ)) ^ ((1 : ℝ) / 4) +
          9 * Real.exp 55 * (N : ℝ) / (log (N : ℝ)) ^ ((1 : ℝ) / 4) := add_le_add (hsmall.trans hsqrt_le) hlarge
    _ = (9 * Real.exp 55 + 2) * (N : ℝ) / (log (N : ℝ)) ^ ((1 : ℝ) / 4) := by ring

end

end Erdos1122
