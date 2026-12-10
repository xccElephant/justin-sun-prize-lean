/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Primes
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Elementary Plancherel Identity and Mellin Transforms of Step Functions

Proves directly via `fourierIntegral_gaussian`, Fubini, and Dominated Convergence:
1. Gaussian Fourier identity `gaussian_fourier_real`.
2. Plancherel upper bound `plancherel_upper` for `f ∈ L¹(ℝ) ∩ L²(ℝ)`.
3. Plancherel equality `plancherel_eq_of_ae_continuous` for bounded `f ∈ L¹(ℝ)` continuous a.e.
4. Mellin transform of arithmetic step functions `mellin_step_eq`.
5. Gaussian mean-square bound `gaussian_dirichlet_unit_interval` for Dirichlet series on `[k, k+1]`.
-/

@[expose] public section

open Finset Filter Topology Real MeasureTheory
open Complex hiding exp continuous_exp log

namespace Erdos1122

noncomputable section

/-- Real Gaussian kernel `g_ε(w) = (1 / √(4 π ε)) * exp (-w^2 / (4 ε))`. -/
def gaussKernel (ε w : ℝ) : ℝ :=
  (1 / √(4 * Real.pi * ε)) * Real.exp (-w ^ 2 / (4 * ε))

lemma gaussKernel_nonneg {ε : ℝ} (hε : 0 < ε) (w : ℝ) : 0 ≤ gaussKernel ε w := by
  unfold gaussKernel; positivity

lemma integral_gaussKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ w : ℝ, gaussKernel ε w = 1 := by
  unfold gaussKernel
  rw [integral_const_mul]
  have hrew : (fun w : ℝ => Real.exp (-w ^ 2 / (4 * ε))) =
      fun w : ℝ => Real.exp (-(1 / (4 * ε)) * w ^ 2) := by
    ext w; congr 1; ring
  rw [hrew, integral_gaussian (1 / (4 * ε))]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / (1 / (4 * ε)) = 4 * Real.pi * ε := by field_simp
  rw [hdiv, one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne']

lemma integrable_gaussKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussKernel ε) := by
  have hrew : gaussKernel ε = fun w : ℝ => (1 / √(4 * Real.pi * ε)) * Real.exp (-(1 / (4 * ε)) * w ^ 2) := by
    ext w; unfold gaussKernel; congr 2; ring
  rw [hrew]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * ε))).const_mul _

/-- Shear `(u, w) ↦ (u - w, w)` preserves `volume.prod volume` on `ℝ × ℝ`. -/
private lemma measurePreserving_shear_sub :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (p.2, -p.2 + p.1)) (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_neg_add_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have h2 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hcomp := h2.comp h1
  convert hcomp using 1
  ext p <;> simp [sub_eq_add_neg, add_comm]

/-- Complex Gaussian Fourier identity specialized to real `ε > 0` and real `w`:
`∫ t : ℝ, exp (-ε * t^2) * exp (-I * w * t) = (2 * π * gaussKernel ε w : ℂ)`. -/
lemma gaussian_fourier_real {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    ∫ t : ℝ, Complex.exp ((-(ε : ℂ)) * (t : ℂ) ^ 2) * Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ)) =
      ((2 * Real.pi * gaussKernel ε w : ℝ) : ℂ) := by
  have h1 : (fun t : ℝ => Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
      Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ))) =
      fun t : ℝ => Complex.exp (Complex.I * (-(w : ℂ)) * (t : ℂ)) *
        Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) := by
    ext t; rw [mul_comm]; congr 2; ring
  rw [h1, fourierIntegral_gaussian (by simpa using hε) (-(w : ℂ))]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) = ((√(Real.pi / ε) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (div_pos hpi hε).le, Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(-(w : ℂ)) ^ 2 / (4 * (ε : ℂ))) =
      ((Real.exp (-w ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hsq, hexp, ← Complex.ofReal_mul]
  congr 1
  unfold gaussKernel
  have h4 : √(4 * Real.pi * ε) = 2 * √(Real.pi * ε) := by
    rw [show 4 * Real.pi * ε = 4 * (Real.pi * ε) by ring, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hdiv : √(Real.pi / ε) = 2 * Real.pi * (1 / √(4 * Real.pi * ε)) := by
    rw [h4, Real.sqrt_div hpi.le, Real.sqrt_mul hpi.le]
    have hs1 : 0 < √Real.pi := Real.sqrt_pos.2 hpi
    have hs2 : 0 < √ε := Real.sqrt_pos.2 hε
    have hsq1 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    field_simp [hs1.ne', hs2.ne']
    linarith [hsq1]
  rw [hdiv]
  ring

/-- Gaussian-damped Plancherel identity for any `f ∈ L¹(ℝ)`:
`∫ t : ℝ, exp (-ε t^2) * ‖∫ v, f v * exp (-I t v)‖^2 = 2π * ∬ Re(f u * conj (f v)) * gaussKernel ε (u - v)`. -/
lemma damped_plancherel_identity {f : ℝ → ℂ} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2 =
      2 * Real.pi * ∫ u : ℝ, ∫ v : ℝ, (f u * starRingEnd ℂ (f v)).re * gaussKernel ε (u - v) := by
  -- Express `‖∫ f v e^{-itv}‖^2 = Re ((∫ f u e^{-itu}) * conj (∫ f v e^{-itv}))` and apply Fubini!
  let F : ℝ → ℂ := fun t => ∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))
  have hF_bd : ∀ t : ℝ, ‖F t‖ ≤ ∫ v : ℝ, ‖f v‖ := fun t => by
    calc ‖F t‖ ≤ ∫ v : ℝ, ‖f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, ‖f v‖ := by
          congr 1; ext v
          rw [norm_mul, show -Complex.I * (t : ℂ) * (v : ℂ) = (((-(t * v) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Complex version: `∫ t, exp(-ε t^2) * (F t * conj (F t)) = 2π * ∫ u, ∫ v, f u * conj (f v) * gaussKernel ε (u - v)`
  have hcomplex :
      ∫ t : ℝ, ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * (F t * starRingEnd ℂ (F t)) =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ u : ℝ, ∫ v : ℝ, f u * starRingEnd ℂ (f v) * ((gaussKernel ε (u - v) : ℝ) : ℂ) := by
    have hprod_eq : ∀ t : ℝ,
        ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * (F t * starRingEnd ℂ (F t)) =
        ∫ u : ℝ, ∫ v : ℝ, ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) *
          (f u * starRingEnd ℂ (f v) * Complex.exp (-Complex.I * ((u - v : ℝ) : ℂ) * (t : ℂ))) := by
      intro t
      have hconj : starRingEnd ℂ (F t) =
          ∫ v : ℝ, starRingEnd ℂ (f v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) := by
        dsimp [F]
        rw [← integral_conj]
        congr 1; ext v
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        simp [mul_assoc]
      rw [hconj]
      have hint_u : Integrable (fun u : ℝ => f u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) := by
        refine hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop)) ?_
        filter_upwards with u
        rw [norm_mul, show -Complex.I * (t : ℂ) * (u : ℂ) = (((-(t * u) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hint_v : Integrable (fun v : ℝ => starRingEnd ℂ (f v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
        refine hf.norm.mono' ((continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul (by fun_prop)) ?_
        filter_upwards with v
        rw [norm_mul, Complex.norm_conj, show Complex.I * (t : ℂ) * (v : ℂ) = (((t * v : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      dsimp only [F]
      rw [← integral_mul_const]
      have hpull_u : ∫ u : ℝ, f u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) *
            ∫ v : ℝ, starRingEnd ℂ (f v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) =
          ∫ u : ℝ, ∫ v : ℝ, (f u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) *
            (starRingEnd ℂ (f v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
        congr 1; ext u; rw [← integral_const_mul]
      rw [hpull_u, ← integral_const_mul]
      congr 1; ext u
      rw [← integral_const_mul]
      congr 1; ext v
      have hexp_mul : Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) =
          Complex.exp (-Complex.I * ((u - v : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) *
            ((f u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) *
              (starRingEnd ℂ (f v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))))
          = ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) *
            (f u * starRingEnd ℂ (f v) *
              (Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)))) := by ring
        _ = ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) *
            (f u * starRingEnd ℂ (f v) * Complex.exp (-Complex.I * ((u - v : ℝ) : ℂ) * (t : ℂ))) := by
            rw [hexp_mul]
    simp_rw [hprod_eq]
    -- Apply Fubini to swap `∫ t` with `∫ (u, v)`!
    let K : ℝ × (ℝ × ℝ) → ℂ := fun p =>
      ((Real.exp (-ε * p.1 ^ 2) : ℝ) : ℂ) *
        (f p.2.1 * starRingEnd ℂ (f p.2.2) * Complex.exp (-Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)))
    have hK_int : Integrable K (volume.prod (volume.prod volume)) := by
      have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) => Real.exp (-ε * p.1 ^ 2) * (‖f p.2.1‖ * ‖f p.2.2‖))
          (volume.prod (volume.prod volume)) :=
        (integrable_exp_neg_mul_sq hε).mul_prod (hf.norm.mul_prod hf.norm)
      refine hdom.mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => ((Real.exp (-ε * p.1 ^ 2) : ℝ) : ℂ))
            (volume.prod (volume.prod volume)) := by fun_prop
        have hm2 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => f p.2.1)
            (volume.prod (volume.prod volume)) :=
          hf.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
        have hm3 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => starRingEnd ℂ (f p.2.2))
            (volume.prod (volume.prod volume)) :=
          (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
        have hm4 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) =>
            Complex.exp (-Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)))
            (volume.prod (volume.prod volume)) := by fun_prop
        exact hm1.mul ((hm2.mul hm3).mul hm4)
      · filter_upwards with p
        dsimp [K]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_conj,
          show -Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ) =
            (((-(p.2.1 - p.2.2) * p.1 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfub1 : ∫ t : ℝ, ∫ u : ℝ, ∫ v : ℝ, K (t, (u, v)) =
        ∫ t : ℝ, ∫ uv : ℝ × ℝ, K (t, uv) := by
      congr 1; ext t
      have hsub : Integrable (fun uv : ℝ × ℝ => K (t, uv)) (volume.prod volume) := by
        have hdom : Integrable (fun uv : ℝ × ℝ => Real.exp (-ε * t ^ 2) * (‖f uv.1‖ * ‖f uv.2‖))
            (volume.prod volume) :=
          (hf.norm.mul_prod hf.norm).const_mul _
        refine hdom.mono' ?_ ?_
        · have hm2 : AEStronglyMeasurable (fun uv : ℝ × ℝ => f uv.1) (volume.prod volume) :=
            hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          have hm3 : AEStronglyMeasurable (fun uv : ℝ × ℝ => starRingEnd ℂ (f uv.2)) (volume.prod volume) :=
            (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd
          have hm4 : AEStronglyMeasurable (fun uv : ℝ × ℝ =>
              Complex.exp (-Complex.I * ((uv.1 - uv.2 : ℝ) : ℂ) * (t : ℂ))) (volume.prod volume) := by fun_prop
          exact (aestronglyMeasurable_const (b := ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ))).mul ((hm2.mul hm3).mul hm4)
        · filter_upwards with uv
          dsimp [K]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Complex.norm_conj,
            show -Complex.I * ((uv.1 - uv.2 : ℝ) : ℂ) * (t : ℂ) =
              (((-(uv.1 - uv.2) * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (integral_prod (fun uv => K (t, uv)) hsub).symm
    have hfub2 : ∫ t : ℝ, ∫ uv : ℝ × ℝ, K (t, uv) = ∫ uv : ℝ × ℝ, ∫ t : ℝ, K (t, uv) :=
      integral_integral_swap hK_int
    have hinner : ∀ uv : ℝ × ℝ, ∫ t : ℝ, K (t, uv) =
        ((2 * Real.pi : ℝ) : ℂ) * (f uv.1 * starRingEnd ℂ (f uv.2) * ((gaussKernel ε (uv.1 - uv.2) : ℝ) : ℂ)) := by
      intro uv
      have hrew : (fun t : ℝ => K (t, uv)) = fun t : ℝ =>
          (f uv.1 * starRingEnd ℂ (f uv.2)) *
            (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) * Complex.exp (-Complex.I * ((uv.1 - uv.2 : ℝ) : ℂ) * (t : ℂ))) := by
        ext t; dsimp [K]
        rw [Complex.ofReal_exp]; push_cast; ring
      rw [hrew, integral_const_mul, gaussian_fourier_real hε (uv.1 - uv.2)]
      push_cast; ring
    have hfub3 : ∫ uv : ℝ × ℝ,
        ((2 * Real.pi : ℝ) : ℂ) * (f uv.1 * starRingEnd ℂ (f uv.2) * ((gaussKernel ε (uv.1 - uv.2) : ℝ) : ℂ)) =
        ((2 * Real.pi : ℝ) : ℂ) * ∫ u : ℝ, ∫ v : ℝ,
          f u * starRingEnd ℂ (f v) * ((gaussKernel ε (u - v) : ℝ) : ℂ) := by
      rw [integral_const_mul]
      congr 1
      have hint_uv : Integrable (fun uv : ℝ × ℝ =>
          f uv.1 * starRingEnd ℂ (f uv.2) * ((gaussKernel ε (uv.1 - uv.2) : ℝ) : ℂ)) (volume.prod volume) := by
        have hdom : Integrable (fun uv : ℝ × ℝ => (1 / √(4 * Real.pi * ε)) * (‖f uv.1‖ * ‖f uv.2‖))
            (volume.prod volume) :=
          (hf.norm.mul_prod hf.norm).const_mul _
        refine hdom.mono' ?_ ?_
        · have hm2 : AEStronglyMeasurable (fun uv : ℝ × ℝ => f uv.1) (volume.prod volume) :=
            hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          have hm3 : AEStronglyMeasurable (fun uv : ℝ × ℝ => starRingEnd ℂ (f uv.2)) (volume.prod volume) :=
            (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd
          have hm4 : AEStronglyMeasurable (fun uv : ℝ × ℝ => ((gaussKernel ε (uv.1 - uv.2) : ℝ) : ℂ))
              (volume.prod volume) := by unfold gaussKernel; fun_prop
          exact (hm2.mul hm3).mul hm4
        · filter_upwards with uv
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (gaussKernel_nonneg hε _)]
          have hgk : gaussKernel ε (uv.1 - uv.2) ≤ 1 / √(4 * Real.pi * ε) := by
            unfold gaussKernel
            have hexp1 : Real.exp (-(uv.1 - uv.2) ^ 2 / (4 * ε)) ≤ 1 :=
              Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (uv.1 - uv.2)]) (by positivity))
            exact mul_le_of_le_one_right (by positivity) hexp1
          calc ‖f uv.1‖ * ‖f uv.2‖ * gaussKernel ε (uv.1 - uv.2)
              ≤ ‖f uv.1‖ * ‖f uv.2‖ * (1 / √(4 * Real.pi * ε)) := by gcongr
            _ = (1 / √(4 * Real.pi * ε)) * (‖f uv.1‖ * ‖f uv.2‖) := by ring
      exact integral_prod _ hint_uv
    calc ∫ t : ℝ, ∫ u : ℝ, ∫ v : ℝ, K (t, (u, v))
        = ∫ t : ℝ, ∫ uv : ℝ × ℝ, K (t, uv) := hfub1
      _ = ∫ uv : ℝ × ℝ, ∫ t : ℝ, K (t, uv) := hfub2
      _ = ∫ uv : ℝ × ℝ, ((2 * Real.pi : ℝ) : ℂ) *
            (f uv.1 * starRingEnd ℂ (f uv.2) * ((gaussKernel ε (uv.1 - uv.2) : ℝ) : ℂ)) := by
          congr 1; ext uv; exact hinner uv
      _ = _ := hfub3
  -- Take real parts of `hcomplex`!
  have hre := congrArg Complex.re hcomplex
  have hlhs_re : (∫ t : ℝ, ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * (F t * starRingEnd ℂ (F t))).re =
      ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2 := by
    have hcast : (fun t : ℝ => ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * (F t * starRingEnd ℂ (F t))) =
        fun t : ℝ => ((Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2 : ℝ) : ℂ) := by
      ext t
      rw [Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_mul]
    rw [hcast, integral_complex_ofReal, Complex.ofReal_re]
  have hrhs_re : (((2 * Real.pi : ℝ) : ℂ) * ∫ u : ℝ, ∫ v : ℝ,
      f u * starRingEnd ℂ (f v) * ((gaussKernel ε (u - v) : ℝ) : ℂ)).re =
      2 * Real.pi * ∫ u : ℝ, ∫ v : ℝ, (f u * starRingEnd ℂ (f v)).re * gaussKernel ε (u - v) := by
    rw [Complex.re_ofReal_mul]
    congr 1
    have hint_u : Integrable (fun u : ℝ => ∫ v : ℝ, f u * starRingEnd ℂ (f v) * ((gaussKernel ε (u - v) : ℝ) : ℂ)) := by
      have hint_uv : Integrable (fun uv : ℝ × ℝ =>
          f uv.1 * starRingEnd ℂ (f uv.2) * ((gaussKernel ε (uv.1 - uv.2) : ℝ) : ℂ)) (volume.prod volume) := by
        have hdom : Integrable (fun uv : ℝ × ℝ => (1 / √(4 * Real.pi * ε)) * (‖f uv.1‖ * ‖f uv.2‖))
            (volume.prod volume) := (hf.norm.mul_prod hf.norm).const_mul _
        refine hdom.mono' ?_ ?_
        · have hm2 : AEStronglyMeasurable (fun uv : ℝ × ℝ => f uv.1) (volume.prod volume) :=
            hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          have hm3 : AEStronglyMeasurable (fun uv : ℝ × ℝ => starRingEnd ℂ (f uv.2)) (volume.prod volume) :=
            (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd
          have hm4 : AEStronglyMeasurable (fun uv : ℝ × ℝ => ((gaussKernel ε (uv.1 - uv.2) : ℝ) : ℂ))
              (volume.prod volume) := by unfold gaussKernel; fun_prop
          exact (hm2.mul hm3).mul hm4
        · filter_upwards with uv
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (gaussKernel_nonneg hε _)]
          have hgk : gaussKernel ε (uv.1 - uv.2) ≤ 1 / √(4 * Real.pi * ε) := by
            unfold gaussKernel
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (uv.1 - uv.2)]) (by positivity)))
          calc ‖f uv.1‖ * ‖f uv.2‖ * gaussKernel ε (uv.1 - uv.2)
              ≤ ‖f uv.1‖ * ‖f uv.2‖ * (1 / √(4 * Real.pi * ε)) := by gcongr
            _ = (1 / √(4 * Real.pi * ε)) * (‖f uv.1‖ * ‖f uv.2‖) := by ring
      exact hint_uv.integral_prod_left
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_u]
    congr 1; ext u
    have hint_v : Integrable (fun v : ℝ => f u * starRingEnd ℂ (f v) * ((gaussKernel ε (u - v) : ℝ) : ℂ)) := by
      have hdom : Integrable (fun v : ℝ => (‖f u‖ * (1 / √(4 * Real.pi * ε))) * ‖f v‖) :=
        hf.norm.const_mul _
      refine hdom.mono' (((aestronglyMeasurable_const).mul
        (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mul (by unfold gaussKernel; fun_prop)) ?_
      filter_upwards with v
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gaussKernel_nonneg hε _)]
      have hgk : gaussKernel ε (u - v) ≤ 1 / √(4 * Real.pi * ε) := by
        unfold gaussKernel
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u - v)]) (by positivity)))
      calc ‖f u‖ * ‖f v‖ * gaussKernel ε (u - v)
          ≤ ‖f u‖ * ‖f v‖ * (1 / √(4 * Real.pi * ε)) := by gcongr
        _ = ‖f u‖ * (1 / √(4 * Real.pi * ε)) * ‖f v‖ := by ring
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_v]
    congr 1; ext v
    simp [Complex.reCLM_apply]
  linarith

/-- Plancherel upper bound for any `f ∈ L¹(ℝ) ∩ L²(ℝ)` (giving integrability of `‖f̂‖²` as well!). -/
theorem plancherel_upper {f : ℝ → ℂ} (hf : Integrable f) (hf2 : Integrable (fun v : ℝ => ‖f v‖ ^ 2)) :
    Integrable (fun t : ℝ => ‖∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ∧
    ∫ t : ℝ, ‖∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2 ≤
      2 * Real.pi * ∫ v : ℝ, ‖f v‖ ^ 2 := by
  let F : ℝ → ℂ := fun t => ∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))
  have hF_cont : Continuous F := by
    refine continuous_of_dominated (bound := fun v => ‖f v‖)
      (fun t => hf.aestronglyMeasurable.mul (by fun_prop)) ?_ hf.norm ?_
    · intro t; filter_upwards with v
      rw [norm_mul, show -Complex.I * (t : ℂ) * (v : ℂ) = (((-(t * v) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    · filter_upwards with v; fun_prop
  -- For every `ε > 0`, `∫ t, exp(-ε t^2) * ‖F t‖^2 ≤ 2π ∫ ‖f v‖^2`!
  have hdamped_le : ∀ ε : ℝ, 0 < ε →
      ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖F t‖ ^ 2 ≤ 2 * Real.pi * ∫ v : ℝ, ‖f v‖ ^ 2 := by
    intro ε hε
    rw [damped_plancherel_identity hf hε]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    -- Rewrite `∫ v, (f u * conj(f v)).re * g_ε(u - v)` via `v = u - w` using `integral_sub_left_eq_self`!
    have hshift : ∀ u : ℝ,
        ∫ v : ℝ, (f u * starRingEnd ℂ (f v)).re * gaussKernel ε (u - v) =
        ∫ w : ℝ, (f u * starRingEnd ℂ (f (u - w))).re * gaussKernel ε w := by
      intro u
      have h1 := integral_sub_left_eq_self
        (fun v : ℝ => (f u * starRingEnd ℂ (f v)).re * gaussKernel ε (u - v)) volume u
      simpa only [sub_sub_cancel] using h1.symm
    simp_rw [hshift]
    -- Show joint integrability of `(u, w) ↦ (f u * conj(f (u - w))).re * gaussKernel ε w`
    have hint_uw : Integrable (fun p : ℝ × ℝ =>
        (f p.1 * starRingEnd ℂ (f (p.1 - p.2))).re * gaussKernel ε p.2) (volume.prod volume) := by
      have hdom1 : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ ^ 2 * gaussKernel ε p.2) (volume.prod volume) :=
        hf2.mul_prod (integrable_gaussKernel hε)
      have hdom2 : Integrable (fun p : ℝ × ℝ => ‖f (p.1 - p.2)‖ ^ 2 * gaussKernel ε p.2) (volume.prod volume) :=
        measurePreserving_shear_sub.integrable_comp_of_integrable hdom1
      have hdom := (hdom1.add hdom2).const_mul (1 / 2 : ℝ)
      refine hdom.mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.prod volume) :=
          hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => starRingEnd ℂ (f (p.1 - p.2))) (volume.prod volume) :=
          (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp measurePreserving_shear_sub.quasiMeasurePreserving)
        have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ => gaussKernel ε p.2) (volume.prod volume) := by
          unfold gaussKernel; fun_prop
        exact (Complex.continuous_re.comp_aestronglyMeasurable (hm1.mul hm2)).mul hm3
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg hε p.2)]
        have hre : |(f p.1 * starRingEnd ℂ (f (p.1 - p.2))).re| ≤ ‖f p.1‖ * ‖f (p.1 - p.2)‖ := by
          calc |(f p.1 * starRingEnd ℂ (f (p.1 - p.2))).re|
              ≤ ‖f p.1 * starRingEnd ℂ (f (p.1 - p.2))‖ := Complex.abs_re_le_norm _
            _ = ‖f p.1‖ * ‖f (p.1 - p.2)‖ := by rw [norm_mul, Complex.norm_conj]
        have hgk := gaussKernel_nonneg hε p.2
        have ham : ‖f p.1‖ * ‖f (p.1 - p.2)‖ ≤ (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 + ‖f (p.1 - p.2)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖f p.1‖ - ‖f (p.1 - p.2)‖)]
        have hres := mul_le_mul_of_nonneg_right (hre.trans ham) hgk
        dsimp only [Pi.add_apply]
        linarith
    rw [integral_integral_swap hint_uw]
    -- Bound the inner `u`-integral by `∫ ‖f u‖^2` for each `w`!
    have hinner_le : ∀ w : ℝ,
        ∫ u : ℝ, (f u * starRingEnd ℂ (f (u - w))).re * gaussKernel ε w ≤
        (∫ u : ℝ, ‖f u‖ ^ 2) * gaussKernel ε w := by
      intro w
      rw [integral_mul_const]
      apply mul_le_mul_of_nonneg_right _ (gaussKernel_nonneg hε w)
      have hf2_shift : Integrable (fun u : ℝ => ‖f (u - w)‖ ^ 2) :=
        hf2.comp_sub_right w
      have hdom_u : Integrable (fun u : ℝ => (1 / 2 : ℝ) * (‖f u‖ ^ 2 + ‖f (u - w)‖ ^ 2)) :=
        (hf2.add hf2_shift).const_mul (1 / 2)
      have hint_u : Integrable (fun u : ℝ => (f u * starRingEnd ℂ (f (u - w))).re) := by
        refine hdom_u.mono' ?_ ?_
        · exact Complex.continuous_re.comp_aestronglyMeasurable
            (hf.aestronglyMeasurable.mul
              ((continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
                (measurePreserving_sub_right volume w).quasiMeasurePreserving))
        · filter_upwards with u
          rw [Real.norm_eq_abs]
          have h1 : |(f u * starRingEnd ℂ (f (u - w))).re| ≤ ‖f u‖ * ‖f (u - w)‖ := by
            calc |(f u * starRingEnd ℂ (f (u - w))).re|
                ≤ ‖f u * starRingEnd ℂ (f (u - w))‖ := Complex.abs_re_le_norm _
              _ = ‖f u‖ * ‖f (u - w)‖ := by rw [norm_mul, Complex.norm_conj]
          nlinarith [sq_nonneg (‖f u‖ - ‖f (u - w)‖)]
      calc ∫ u : ℝ, (f u * starRingEnd ℂ (f (u - w))).re
          ≤ ∫ u : ℝ, (1 / 2 : ℝ) * (‖f u‖ ^ 2 + ‖f (u - w)‖ ^ 2) := by
            refine integral_mono hint_u hdom_u fun u => ?_
            have h1 : (f u * starRingEnd ℂ (f (u - w))).re ≤ ‖f u‖ * ‖f (u - w)‖ := by
              calc (f u * starRingEnd ℂ (f (u - w))).re
                  ≤ ‖f u * starRingEnd ℂ (f (u - w))‖ := Complex.re_le_norm _
                _ = ‖f u‖ * ‖f (u - w)‖ := by rw [norm_mul, Complex.norm_conj]
            nlinarith [sq_nonneg (‖f u‖ - ‖f (u - w)‖)]
        _ = (1 / 2 : ℝ) * ((∫ u : ℝ, ‖f u‖ ^ 2) + ∫ u : ℝ, ‖f (u - w)‖ ^ 2) := by
            rw [integral_const_mul, integral_add hf2 hf2_shift]
        _ = ∫ u : ℝ, ‖f u‖ ^ 2 := by
            rw [integral_sub_right_eq_self (fun u => ‖f u‖ ^ 2) w]; ring
    calc ∫ w : ℝ, ∫ u : ℝ, (f u * starRingEnd ℂ (f (u - w))).re * gaussKernel ε w
        ≤ ∫ w : ℝ, (∫ u : ℝ, ‖f u‖ ^ 2) * gaussKernel ε w :=
          integral_mono hint_uw.integral_prod_right ((integrable_gaussKernel hε).const_mul _) hinner_le
      _ = (∫ u : ℝ, ‖f u‖ ^ 2) * ∫ w : ℝ, gaussKernel ε w := integral_const_mul _ _
      _ = ∫ u : ℝ, ‖f u‖ ^ 2 := by rw [integral_gaussKernel hε, mul_one]
  -- Pass `ε = 1 / (n + 1) → 0` via Monotone Convergence on `lintegral`!
  let g_seq : ℕ → ℝ → ENNReal := fun n t =>
    ENNReal.ofReal (Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) * ‖F t‖ ^ 2)
  have hg_mono : Monotone g_seq := by
    intro m n hmn t
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.2
    have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    nlinarith [sq_nonneg t]
  have hg_meas : ∀ n, Measurable (g_seq n) := fun n =>
    ENNReal.continuous_ofReal.measurable.comp ((by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) * ‖F t‖ ^ 2).measurable)
  have hg_sup : ∀ t : ℝ, ⨆ n : ℕ, g_seq n t = ENNReal.ofReal (‖F t‖ ^ 2) := by
    intro t
    have htend : Tendsto (fun n : ℕ => g_seq n t) atTop (𝓝 (ENNReal.ofReal (‖F t‖ ^ 2))) := by
      have h1 : Tendsto (fun n : ℕ => -(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) atTop (𝓝 (-(0 : ℝ) * t ^ 2)) := by
        have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg).mul_const (t ^ 2)
        exact h0.congr fun n => by push_cast; rfl
      simp only [neg_zero, zero_mul] at h1
      have h2 := ((Real.continuous_exp.tendsto 0).comp h1).mul_const (‖F t‖ ^ 2)
      rw [Real.exp_zero, one_mul] at h2
      have h3 : (fun n : ℕ => g_seq n t) =
          fun n : ℕ => ENNReal.ofReal (Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) * ‖F t‖ ^ 2) := rfl
      rw [h3]
      exact (ENNReal.continuous_ofReal.tendsto _).comp h2
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun m n hmn => hg_mono hmn t)) htend
  have hlint_le : ∫⁻ t : ℝ, ENNReal.ofReal (‖F t‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * ∫ v : ℝ, ‖f v‖ ^ 2) := by
    simp_rw [← hg_sup]
    rw [lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun n => ?_
    have hε : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    have hF_bd : ∀ t : ℝ, ‖F t‖ ≤ ∫ v : ℝ, ‖f v‖ := fun t => by
      calc ‖F t‖ ≤ ∫ v : ℝ, ‖f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ v : ℝ, ‖f v‖ := by
            congr 1; ext v
            rw [norm_mul, show -Complex.I * (t : ℂ) * (v : ℂ) = (((-(t * v) : ℝ) : ℂ) * Complex.I) by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hint_n : Integrable (fun t : ℝ => Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) * ‖F t‖ ^ 2) := by
      refine ((integrable_exp_neg_mul_sq hε).mul_const ((∫ v : ℝ, ‖f v‖) ^ 2)).mono' (by fun_prop) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_bd t) 2) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun t => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hdamped_le _ hε)
  have hF2_int : Integrable (fun t : ℝ => ‖F t‖ ^ 2) := by
    refine ⟨(by fun_prop : Continuous fun t : ℝ => ‖F t‖ ^ 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t : ℝ => ‖‖F t‖ ^ 2‖ₑ) = fun t : ℝ => ENNReal.ofReal (‖F t‖ ^ 2) := by
      ext t; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hF2_int, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hF2_int (ae_of_all _ fun t => sq_nonneg _)
  rw [← h1] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _))).1 hlint_le

/-- Plancherel equality when `f ∈ L¹(ℝ)` is bounded and continuous almost everywhere. -/
theorem plancherel_eq_of_ae_continuous {f : ℝ → ℂ} (hf : Integrable f)
    {M : ℝ} (hM : ∀ v : ℝ, ‖f v‖ ≤ M)
    (hcont : ∀ᵐ v : ℝ, ContinuousAt f v) :
    ∫ t : ℝ, ‖∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2 =
      2 * Real.pi * ∫ v : ℝ, ‖f v‖ ^ 2 := by
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hf2 : Integrable (fun v : ℝ => ‖f v‖ ^ 2) := by
    refine (hf.norm.const_mul M).mono' (hf.norm.aestronglyMeasurable.pow 2) ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hM v) (norm_nonneg _)
  obtain ⟨hF2_int, hle⟩ := plancherel_upper hf hf2
  let F : ℝ → ℂ := fun t => ∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))
  -- Take `ε_n = 1 / (n + 1) → 0` in `damped_plancherel_identity`:
  -- LHS → `∫ ‖F t‖^2`, RHS → `2π * ∫ ‖f u‖^2`!
  have hLHS : Tendsto (fun n : ℕ =>
      ∫ t : ℝ, Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) * ‖F t‖ ^ 2)
      atTop (𝓝 (∫ t : ℝ, ‖F t‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖F t‖ ^ 2)
      (fun n => ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2)).aestronglyMeasurable).mul
        hF2_int.aestronglyMeasurable) hF2_int ?_ ?_
    · intro n; filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t, show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity]))
    · filter_upwards with t
      have h1 : Tendsto (fun n : ℕ => -(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) atTop (𝓝 (-(0 : ℝ) * t ^ 2)) := by
        have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg).mul_const (t ^ 2)
        exact h0.congr fun n => by push_cast; rfl
      simp only [neg_zero, zero_mul] at h1
      have h2 := ((Real.continuous_exp.tendsto 0).comp h1).mul_const (‖F t‖ ^ 2)
      rw [Real.exp_zero, one_mul] at h2
      exact h2
  -- Show autocorrelation `Φ(w) = ∫ u, (f u * conj(f (u - w))).re` is continuous at `0`!
  let Φ : ℝ → ℝ := fun w => ∫ u : ℝ, (f u * starRingEnd ℂ (f (u - w))).re
  have hΦ_bd : ∀ w : ℝ, |Φ w| ≤ ∫ u : ℝ, ‖f u‖ ^ 2 := fun w => by
    have hf2_shift : Integrable (fun u : ℝ => ‖f (u - w)‖ ^ 2) := hf2.comp_sub_right w
    have hdom_u : Integrable (fun u : ℝ => (1 / 2 : ℝ) * (‖f u‖ ^ 2 + ‖f (u - w)‖ ^ 2)) :=
      (hf2.add hf2_shift).const_mul (1 / 2)
    have hint_u : Integrable (fun u : ℝ => (f u * starRingEnd ℂ (f (u - w))).re) := by
      refine hdom_u.mono' (Complex.continuous_re.comp_aestronglyMeasurable
        (hf.aestronglyMeasurable.mul
          ((continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume w).quasiMeasurePreserving))) ?_
      filter_upwards with u
      rw [Real.norm_eq_abs]
      have h1 : |(f u * starRingEnd ℂ (f (u - w))).re| ≤ ‖f u‖ * ‖f (u - w)‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
      nlinarith [sq_nonneg (‖f u‖ - ‖f (u - w)‖)]
    calc |Φ w| ≤ ∫ u : ℝ, |(f u * starRingEnd ℂ (f (u - w))).re| := abs_integral_le_integral_abs
      _ ≤ ∫ u : ℝ, (1 / 2 : ℝ) * (‖f u‖ ^ 2 + ‖f (u - w)‖ ^ 2) := by
          refine integral_mono hint_u.abs hdom_u fun u => ?_
          have h1 : |(f u * starRingEnd ℂ (f (u - w))).re| ≤ ‖f u‖ * ‖f (u - w)‖ :=
            (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
          nlinarith [sq_nonneg (‖f u‖ - ‖f (u - w)‖)]
      _ = (1 / 2 : ℝ) * ((∫ u : ℝ, ‖f u‖ ^ 2) + ∫ u : ℝ, ‖f (u - w)‖ ^ 2) := by
          rw [integral_const_mul, integral_add hf2 hf2_shift]
      _ = ∫ u : ℝ, ‖f u‖ ^ 2 := by rw [integral_sub_right_eq_self (fun u => ‖f u‖ ^ 2) w]; ring
  have hΦ_cont0 : ContinuousAt Φ 0 := by
    change Tendsto Φ (𝓝 0) (𝓝 (Φ 0))
    refine tendsto_of_seq_tendsto fun w hw => ?_
    have hΦ0 : Φ 0 = ∫ u : ℝ, ‖f u‖ ^ 2 := by
      dsimp [Φ]; congr 1; ext u
      rw [sub_zero, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hΦ0]
    refine tendsto_integral_of_dominated_convergence (fun u => M * ‖f u‖)
      (fun k => Complex.continuous_re.comp_aestronglyMeasurable
        (hf.aestronglyMeasurable.mul
          ((continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume (w k)).quasiMeasurePreserving)))
      (hf.norm.const_mul M) ?_ ?_
    · intro k; filter_upwards with u
      rw [Real.norm_eq_abs]
      calc |(f u * starRingEnd ℂ (f (u - w k))).re|
          ≤ ‖f u‖ * ‖f (u - w k)‖ :=
            (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
        _ ≤ ‖f u‖ * M := mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
        _ = M * ‖f u‖ := mul_comm _ _
    · filter_upwards [hcont] with u hu
      have h1 : Tendsto (fun k => u - w k) atTop (𝓝 (u - 0)) := tendsto_const_nhds.sub hw
      rw [sub_zero] at h1
      have h2 : Tendsto (fun k => starRingEnd ℂ (f (u - w k))) atTop (𝓝 (starRingEnd ℂ (f u))) :=
        continuous_conj.continuousAt.tendsto.comp (hu.tendsto.comp h1)
      have h3 : Tendsto (fun k => (f u * starRingEnd ℂ (f (u - w k))).re) atTop
          (𝓝 ((f u * starRingEnd ℂ (f u)).re)) :=
        Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul h2)
      simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm] using h3
  have hRHS : Tendsto (fun n : ℕ =>
      2 * Real.pi * ∫ u : ℝ, ∫ v : ℝ,
        (f u * starRingEnd ℂ (f v)).re * gaussKernel (1 / ((n + 1 : ℕ) : ℝ)) (u - v))
      atTop (𝓝 (2 * Real.pi * ∫ v : ℝ, ‖f v‖ ^ 2)) := by
    apply Tendsto.const_mul
    -- Rewrite each inner double integral as `(1 / √π) ∫ z, exp(-z^2) * Φ(√(4 / (n+1)) * z)`!
    have hrew : ∀ n : ℕ,
        ∫ u : ℝ, ∫ v : ℝ, (f u * starRingEnd ℂ (f v)).re * gaussKernel (1 / ((n + 1 : ℕ) : ℝ)) (u - v) =
        (1 / √Real.pi) * ∫ z : ℝ, Real.exp (-z ^ 2) * Φ (√(4 / ((n + 1 : ℕ) : ℝ)) * z) := by
      intro n
      set ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
      have hε : 0 < ε := by dsimp [ε]; positivity
      have hshift : ∀ u : ℝ,
          ∫ v : ℝ, (f u * starRingEnd ℂ (f v)).re * gaussKernel ε (u - v) =
          ∫ w : ℝ, (f u * starRingEnd ℂ (f (u - w))).re * gaussKernel ε w := fun u => by
        have h1 := integral_sub_left_eq_self
          (fun v : ℝ => (f u * starRingEnd ℂ (f v)).re * gaussKernel ε (u - v)) volume u
        simpa only [sub_sub_cancel] using h1.symm
      simp_rw [hshift]
      have hint_uw : Integrable (fun p : ℝ × ℝ =>
          (f p.1 * starRingEnd ℂ (f (p.1 - p.2))).re * gaussKernel ε p.2) (volume.prod volume) := by
        have hdom1 : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ ^ 2 * gaussKernel ε p.2) (volume.prod volume) :=
          hf2.mul_prod (integrable_gaussKernel hε)
        have hdom2 : Integrable (fun p : ℝ × ℝ => ‖f (p.1 - p.2)‖ ^ 2 * gaussKernel ε p.2) (volume.prod volume) :=
          measurePreserving_shear_sub.integrable_comp_of_integrable hdom1
        refine ((hdom1.add hdom2).const_mul (1 / 2 : ℝ)).mono' ?_ ?_
        · have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.prod volume) :=
            hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => starRingEnd ℂ (f (p.1 - p.2))) (volume.prod volume) :=
            (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_fst.comp measurePreserving_shear_sub.quasiMeasurePreserving)
          have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ => gaussKernel ε p.2) (volume.prod volume) := by
            unfold gaussKernel; fun_prop
          exact (Complex.continuous_re.comp_aestronglyMeasurable (hm1.mul hm2)).mul hm3
        · filter_upwards with p
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg hε p.2)]
          have hre : |(f p.1 * starRingEnd ℂ (f (p.1 - p.2))).re| ≤ ‖f p.1‖ * ‖f (p.1 - p.2)‖ :=
            (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
          have hgk := gaussKernel_nonneg hε p.2
          have ham : ‖f p.1‖ * ‖f (p.1 - p.2)‖ ≤ (1 / 2 : ℝ) * (‖f p.1‖ ^ 2 + ‖f (p.1 - p.2)‖ ^ 2) := by
            nlinarith [sq_nonneg (‖f p.1‖ - ‖f (p.1 - p.2)‖)]
          have hres := mul_le_mul_of_nonneg_right (hre.trans ham) hgk
          dsimp only [Pi.add_apply]; linarith
      rw [integral_integral_swap hint_uw]
      have hpull : (fun w : ℝ => ∫ u : ℝ, (f u * starRingEnd ℂ (f (u - w))).re * gaussKernel ε w) =
          fun w : ℝ => Φ w * gaussKernel ε w := by
        ext w; exact integral_mul_const _ _
      rw [hpull]
      -- Substitute `w = √(4 * ε) * z` via `Measure.integral_comp_mul_left`!
      set a := √(4 * ε)
      have ha_pos : 0 < a := Real.sqrt_pos.2 (by positivity)
      have hcomp := Measure.integral_comp_mul_left (fun w : ℝ => Φ w * gaussKernel ε w) a
      rw [smul_eq_mul, abs_of_pos (inv_pos.2 ha_pos)] at hcomp
      have h4ε : 4 * ε = 4 / ((n + 1 : ℕ) : ℝ) := by dsimp [ε]; ring
      have hsimp : (fun z : ℝ => Φ (a * z) * gaussKernel ε (a * z)) =
          fun z : ℝ => (1 / (a * √Real.pi)) * (Real.exp (-z ^ 2) * Φ (a * z)) := by
        ext z
        unfold gaussKernel
        have hsqa : a ^ 2 = 4 * ε := Real.sq_sqrt (by positivity)
        have hsqrt : √(4 * Real.pi * ε) = a * √Real.pi := by
          rw [show 4 * Real.pi * ε = (4 * ε) * Real.pi by ring, Real.sqrt_mul (by positivity)]
        have hexp : -(a * z) ^ 2 / (4 * ε) = -z ^ 2 := by
          rw [mul_pow, hsqa]; field_simp [(by positivity : 4 * ε ≠ 0)]
        rw [hsqrt, hexp]; ring
      rw [hsimp, integral_const_mul] at hcomp
      have hcancel : a * (1 / (a * √Real.pi)) = 1 / √Real.pi := by
        field_simp [ha_pos.ne', (Real.sqrt_pos.2 Real.pi_pos).ne']
      have hcomp2 : ∫ w : ℝ, Φ w * gaussKernel ε w =
          a * ((1 / (a * √Real.pi)) * ∫ z : ℝ, Real.exp (-z ^ 2) * Φ (a * z)) := by
        have h1 := congrArg (a * ·) hcomp
        rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha_pos.ne', one_mul] at h1
        exact h1.symm
      rw [hcomp2, ← mul_assoc, hcancel, show a = √(4 / ((n + 1 : ℕ) : ℝ)) from by simp only [a, h4ε]]
    simp_rw [hrew]
    have hΦ_cont : Continuous Φ := by
      rw [continuous_iff_continuousAt]
      intro w₀
      change Tendsto Φ (𝓝 w₀) (𝓝 (Φ w₀))
      refine tendsto_of_seq_tendsto fun w hw => ?_
      refine tendsto_integral_of_dominated_convergence (fun u => M * ‖f u‖)
        (fun k => Complex.continuous_re.comp_aestronglyMeasurable
          (hf.aestronglyMeasurable.mul
            ((continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
              (measurePreserving_sub_right volume (w k)).quasiMeasurePreserving)))
        (hf.norm.const_mul M) ?_ ?_
      · intro k; filter_upwards with u
        rw [Real.norm_eq_abs]
        calc |(f u * starRingEnd ℂ (f (u - w k))).re|
            ≤ ‖f u‖ * ‖f (u - w k)‖ :=
              (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
          _ ≤ ‖f u‖ * M := mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
          _ = M * ‖f u‖ := mul_comm _ _
      · have hcont_shift : ∀ᵐ u : ℝ, ContinuousAt f (u - w₀) :=
          (measurePreserving_sub_right volume w₀).quasiMeasurePreserving.ae hcont
        filter_upwards [hcont_shift] with u hu
        have h1 : Tendsto (fun k => u - w k) atTop (𝓝 (u - w₀)) := tendsto_const_nhds.sub hw
        have h2 := continuous_conj.continuousAt.tendsto.comp (hu.tendsto.comp h1)
        exact Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul h2)
    have hΦ0 : Φ 0 = ∫ v : ℝ, ‖f v‖ ^ 2 := by
      dsimp [Φ]; congr 1; ext v
      rw [sub_zero, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    have hdct : Tendsto (fun n : ℕ => ∫ z : ℝ, Real.exp (-z ^ 2) * Φ (√(4 / ((n + 1 : ℕ) : ℝ)) * z))
        atTop (𝓝 (∫ z : ℝ, Real.exp (-z ^ 2) * Φ 0)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => (∫ u : ℝ, ‖f u‖ ^ 2) * Real.exp (-z ^ 2))
        (fun n => (show Continuous fun z : ℝ => Real.exp (-z ^ 2) * Φ (√(4 / ((n + 1 : ℕ) : ℝ)) * z) by fun_prop).aestronglyMeasurable)
        (((integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).congr
          (Filter.Eventually.of_forall fun z => by ring_nf)).const_mul _) ?_ ?_
      · intro n; filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hΦ_bd _) (Real.exp_pos _).le
      · filter_upwards with z
        have h1 : Tendsto (fun n : ℕ => √(4 / ((n + 1 : ℕ) : ℝ)) * z) atTop (𝓝 (√0 * z)) := by
          have ha : Tendsto (fun n : ℕ => (4 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
            rw [mul_zero] at h0
            exact h0.congr fun n => by push_cast; rw [mul_one_div]
          exact (ha.sqrt).mul_const z
        simp only [Real.sqrt_zero, zero_mul] at h1
        exact (hΦ_cont0.tendsto.comp h1).const_mul _
    have hint_g : ∫ z : ℝ, Real.exp (-z ^ 2) * Φ 0 = √Real.pi * ∫ v : ℝ, ‖f v‖ ^ 2 := by
      rw [integral_mul_const, show (fun z : ℝ => Real.exp (-z ^ 2)) = fun z : ℝ => Real.exp (-(1 : ℝ) * z ^ 2) by
        ext z; ring_nf, integral_gaussian 1, div_one, hΦ0]
    rw [hint_g] at hdct
    have hmul := hdct.const_mul (1 / √Real.pi)
    have hcancel : (1 / √Real.pi) * (√Real.pi * ∫ v : ℝ, ‖f v‖ ^ 2) = ∫ v : ℝ, ‖f v‖ ^ 2 := by
      rw [← mul_assoc, one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne', one_mul]
    rwa [hcancel] at hmul
  have heq_seq : ∀ n : ℕ,
      ∫ t : ℝ, Real.exp (-(1 / ((n + 1 : ℕ) : ℝ)) * t ^ 2) * ‖F t‖ ^ 2 =
      2 * Real.pi * ∫ u : ℝ, ∫ v : ℝ,
        (f u * starRingEnd ℂ (f v)).re * gaussKernel (1 / ((n + 1 : ℕ) : ℝ)) (u - v) :=
    fun n => damped_plancherel_identity hf (by positivity)
  exact tendsto_nhds_unique (hLHS.congr heq_seq) hRHS

/-- Elementary Mellin transform of a single step function `1_{v ≥ log n} * exp (-(σ + I t) v)`:
equals `n^{-(σ + I t)} / (σ + I t)` for `n ≥ 1` and `σ > 0`. -/
lemma integral_Ioi_cexp_neg_mul {σ : ℝ} (hσ : 0 < σ) (t a : ℝ) :
    ∫ v in Set.Ioi a, Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) =
      Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (a : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ)) := by
  set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  have hs_ne : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hderiv : ∀ v ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -Complex.exp (-s * (u : ℂ)) / s) (Complex.exp (-s * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun u : ℝ => -s * (u : ℂ)) (-s) v := by
      have hcast : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
      simpa using hcast.const_mul (-s)
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp (-s * (u : ℂ))) (Complex.exp (-s * (v : ℂ)) * (-s)) v :=
      h1.cexp
    have h3 := (h2.neg).div_const s
    convert h3 using 1
    field_simp [hs_ne]
  have hnorm : ∀ v : ℝ, ‖Complex.exp (-s * (v : ℂ))‖ = Real.exp (-σ * v) := fun v => by
    rw [Complex.norm_exp]
    congr 1
    simp [s, Complex.mul_re]
  have hint : IntegrableOn (fun v : ℝ => Complex.exp (-s * (v : ℂ))) (Set.Ioi a) := by
    have h1 : IntegrableOn (fun v : ℝ => Real.exp (-σ * v)) (Set.Ioi a) :=
      integrableOn_exp_mul_Ioi (by linarith) a
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    rw [hnorm v]
  have hlim : Tendsto (fun v : ℝ => -Complex.exp (-s * (v : ℂ)) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => Real.exp (-σ * v)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have h2 : Tendsto (fun v : ℝ => Real.exp (-σ * v) / ‖s‖) atTop (𝓝 (0 / ‖s‖)) :=
      h1.div_const ‖s‖
    rw [zero_div] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards with v
    rw [norm_div, norm_neg, hnorm v]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [zero_sub, neg_div, neg_neg] at h
  exact h

/-- Mellin transform of the arithmetic partial sum `A(x) = ∑_{0 < n ≤ ⌊x⌋₊} a n`:
for `σ > 1` and `∑' n, ‖a n‖ / n^σ < ∞`,
`∫ v in Ioi 0, A(e^v) * exp (-(σ + I t) v) = (∑' n, if 0 < n then a n / n^(σ + I t) else 0) / (σ + I t)`. -/
theorem mellin_step_eq {a : ℕ → ℂ} {σ : ℝ} (hσ : 1 < σ)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ)) (t : ℝ) :
    ∫ v in Set.Ioi (0 : ℝ),
      (∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, a n) * Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ)) =
    (∑' n : ℕ, if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) /
      ((σ : ℂ) + Complex.I * (t : ℂ)) := by
  set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  have hσ_pos : 0 < σ := by linarith
  -- Write `∑_{n ∈ Ioc 0 ⌊e^v⌋₊} a n * exp (-s v) = ∑' n, (if 0 < n ∧ log n ≤ v then a n * exp (-s v) else 0)`
  let g : ℕ → ℝ → ℂ := fun n v => if 0 < n ∧ log (n : ℝ) ≤ v then a n * Complex.exp (-s * (v : ℂ)) else 0
  have hterm_int : ∀ n : ℕ, IntegrableOn (g n) (Set.Ioi (0 : ℝ)) := by
    intro n
    by_cases hn : 0 < n
    · have hlog_nn : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
      have h1 : IntegrableOn (fun v : ℝ => a n * Complex.exp (-s * (v : ℂ))) (Set.Ioi (0 : ℝ)) := by
        have hb : IntegrableOn (fun v : ℝ => ‖a n‖ * Real.exp (-σ * v)) (Set.Ioi (0 : ℝ)) :=
          (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
        refine hb.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
        rw [norm_mul, Complex.norm_exp]; simp [s, Complex.mul_re]
      have heq : g n = Set.indicator (Set.Ici (log (n : ℝ))) (fun v => a n * Complex.exp (-s * (v : ℂ))) := by
        ext v; simp [g, Set.indicator, hn]
      rw [heq]
      exact h1.indicator measurableSet_Ici
    · have heq : g n = 0 := by ext v; simp [g, hn]
      rw [heq]; exact integrableOn_zero
  have hterm_norm : ∀ n : ℕ, ∫ v in Set.Ioi (0 : ℝ), ‖g n v‖ ≤ (‖a n‖ / (n : ℝ) ^ σ) / σ := by
    intro n
    by_cases hn : 0 < n
    · have hlog_nn : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have heq : (fun v : ℝ => ‖g n v‖) =
          Set.indicator (Set.Ici (log (n : ℝ))) (fun v => ‖a n‖ * Real.exp (-σ * v)) := by
        ext v; dsimp [g, Set.indicator]
        by_cases hv : log (n : ℝ) ≤ v
        · simp only [hn, hv, and_self, ite_true, Set.mem_Ici, norm_mul, Complex.norm_exp]
          congr 2; simp [s, Complex.mul_re]
        · simp [hv]
      rw [heq, setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ)) =ᵐ[volume] Set.Ioi (log (n : ℝ)) := by
        have hsub : Set.Ioi (log (n : ℝ)) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ)) :=
          fun v hv => ⟨hlog_nn.trans_lt hv, hv.le⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ))) \ Set.Ioi (log (n : ℝ)) ⊆ {log (n : ℝ)} := by
          intro v ⟨⟨_, hge⟩, hnot⟩; simp only [Set.mem_Ioi, not_lt] at hnot
          exact Set.mem_singleton_iff.2 (le_antisymm hnot hge)
        exact ae_eq_set.2 ⟨measure_mono_null hdiff (measure_singleton _), by
          have hempty : Set.Ioi (log (n : ℝ)) \ (Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ))) = ∅ := by
            ext v; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hv h; exact h (hlog_nn.trans_lt hv) hv.le
          simp [hempty]⟩
      rw [setIntegral_congr_set hinter, integral_const_mul]
      have hint_exp : ∫ v in Set.Ioi (log (n : ℝ)), Real.exp (-σ * v) =
          Real.exp (-σ * log (n : ℝ)) / σ := by
        have h1 := integral_Ioi_cexp_neg_mul hσ_pos 0 (log (n : ℝ))
        have hre := congrArg Complex.re h1
        have hcast : (fun v : ℝ => Complex.exp (-((σ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * (v : ℂ))) =
            fun v : ℝ => ((Real.exp (-σ * v) : ℝ) : ℂ) := by
          ext v; rw [Complex.ofReal_exp]; push_cast; ring_nf
        rw [hcast, integral_complex_ofReal, Complex.ofReal_re] at hre
        have hrhs : (Complex.exp (-((σ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * (log (n : ℝ) : ℂ)) /
            ((σ : ℂ) + Complex.I * ((0 : ℝ) : ℂ))).re = Real.exp (-σ * log (n : ℝ)) / σ := by
          simp only [Complex.ofReal_zero, mul_zero, add_zero]
          rw [show -((σ : ℂ)) * (log (n : ℝ) : ℂ) = (((-σ * log (n : ℝ) : ℝ) : ℂ)) by push_cast; ring,
            ← Complex.ofReal_exp, ← Complex.ofReal_div, Complex.ofReal_re]
        linarith
      rw [hint_exp]
      have hrpow : Real.exp (-σ * log (n : ℝ)) = ((n : ℝ) ^ σ)⁻¹ := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1; ring
      rw [hrpow]
      apply le_of_eq; ring
    · have heq : g n = 0 := by ext v; simp [g, hn]
      rw [heq]; simp only [Pi.zero_apply, norm_zero, integral_zero]
      positivity
  have hterm_val : ∀ n : ℕ, ∫ v in Set.Ioi (0 : ℝ), g n v =
      (if 0 < n then a n / ((n : ℂ) ^ s) else 0) / s := by
    intro n
    by_cases hn : 0 < n
    · have hlog_nn : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have heq : g n = Set.indicator (Set.Ici (log (n : ℝ))) (fun v => a n * Complex.exp (-s * (v : ℂ))) := by
        ext v; simp [g, Set.indicator, hn]
      rw [heq, setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ)) =ᵐ[volume] Set.Ioi (log (n : ℝ)) := by
        have hsub : Set.Ioi (log (n : ℝ)) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ)) :=
          fun v hv => ⟨hlog_nn.trans_lt hv, hv.le⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ))) \ Set.Ioi (log (n : ℝ)) ⊆ {log (n : ℝ)} := by
          intro v ⟨⟨_, hge⟩, hnot⟩; simp only [Set.mem_Ioi, not_lt] at hnot
          exact Set.mem_singleton_iff.2 (le_antisymm hnot hge)
        exact ae_eq_set.2 ⟨measure_mono_null hdiff (measure_singleton _), by
          have hempty : Set.Ioi (log (n : ℝ)) \ (Set.Ioi (0 : ℝ) ∩ Set.Ici (log (n : ℝ))) = ∅ := by
            ext v; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hv h; exact h (hlog_nn.trans_lt hv) hv.le
          simp [hempty]⟩
      rw [setIntegral_congr_set hinter, integral_const_mul, integral_Ioi_cexp_neg_mul hσ_pos t (log (n : ℝ))]
      simp only [hn, ite_true]
      have hcpow : Complex.exp (-s * (log (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.exp_neg]
        congr 1
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]; ring
      rw [hcpow]
      ring
    · have heq : g n = 0 := by ext v; simp [g, hn]
      rw [heq]; simp [hn]
  -- Pointwise equality `∑' n, g n v = (∑ n ∈ Ioc 0 ⌊e^v⌋₊, a n) * exp (-s v)` for `v > 0`!
  have hpw : ∀ v ∈ Set.Ioi (0 : ℝ),
      (∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, a n) * Complex.exp (-s * (v : ℂ)) = ∑' n : ℕ, g n v := by
    intro v hv
    rw [sum_mul]
    have hsupp : ∀ n : ℕ, n ∉ Ioc 0 ⌊Real.exp v⌋₊ → g n v = 0 := by
      intro n hn
      dsimp [g]
      split_ifs with h
      · exfalso
        apply hn
        refine mem_Ioc.2 ⟨h.1, (Nat.le_floor_iff (Real.exp_pos v).le).2 ?_⟩
        calc (n : ℝ) = Real.exp (log (n : ℝ)) := (Real.exp_log (by exact_mod_cast h.1)).symm
          _ ≤ Real.exp v := Real.exp_le_exp.2 h.2
      · rfl
    rw [tsum_eq_sum hsupp]
    apply sum_congr rfl; intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hle : (n : ℝ) ≤ Real.exp v :=
      (by exact_mod_cast (mem_Ioc.1 hn).2 : (n : ℝ) ≤ ⌊Real.exp v⌋₊).trans (Nat.floor_le (Real.exp_pos v).le)
    have hlog : log (n : ℝ) ≤ v := by
      calc log (n : ℝ) ≤ log (Real.exp v) := log_le_log (by exact_mod_cast hn0) hle
        _ = v := Real.log_exp v
    simp [g, hn0, hlog]
  rw [setIntegral_congr_fun measurableSet_Ioi hpw]
  have hsum_norm : Summable (fun n : ℕ => ∫ v in Set.Ioi (0 : ℝ), ‖g n v‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hterm_norm
      (ha.div_const σ)
  rw [integral_tsum (fun n => (hterm_int n).aestronglyMeasurable)
    (by
      have h1 : ∀ n, ∫⁻ v in Set.Ioi (0 : ℝ), ‖g n v‖ₑ = ENNReal.ofReal (∫ v in Set.Ioi (0 : ℝ), ‖g n v‖) := fun n => by
        rw [ofReal_integral_eq_lintegral_ofReal (hterm_int n).norm (ae_of_all _ fun _ => norm_nonneg _)]
        congr 1; ext v; exact (ofReal_norm (g n v)).symm
      simp_rw [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top)]
  simp_rw [hterm_val]
  rw [tsum_div_const]

/-- Change of variables `x = exp v` (`v = log x`):
`∫ x in Ioi 1, h x / x^(2σ + 1) = ∫ v in Ioi 0, h (e^v) * e^{-2 σ v}`. -/
lemma integral_Ioi_one_eq_integral_Ioi_zero_exp (h : ℝ → ℝ) (σ : ℝ) :
    ∫ x in Set.Ioi (1 : ℝ), h x / x ^ (2 * σ + 1) =
      ∫ v in Set.Ioi (0 : ℝ), h (Real.exp v) * Real.exp (-2 * σ * v) := by
  have him : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact Real.one_lt_exp_iff.2 hv
    · intro hx; exact ⟨log x, log_pos hx, Real.exp_log (by linarith)⟩
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [abs_of_pos (Real.exp_pos v), smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos v),
    Real.log_exp, div_eq_mul_inv, ← Real.exp_neg]
  calc Real.exp v * (h (Real.exp v) * Real.exp (-(v * (2 * σ + 1))))
      = h (Real.exp v) * (Real.exp v * Real.exp (-(v * (2 * σ + 1)))) := by ring
    _ = h (Real.exp v) * Real.exp (v + -(v * (2 * σ + 1))) := by rw [← Real.exp_add]
    _ = h (Real.exp v) * Real.exp (-2 * σ * v) := by congr 2; ring

end

end Erdos1122
