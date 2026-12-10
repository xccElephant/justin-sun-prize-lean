module

public import Erdos1122.Halasz
public import Mathlib.Analysis.PSeries

/-!
# Quantitative Halász Mean Value Theorem (Completely Multiplicative & Multiplicative)

Building on `Erdos1122.Halasz` (smoothed cubic Perron formula, smooth Euler product, and `d_{3/4}`
partial-sum bound), we prove:
- `dirichlet_plancherel_L2`: Plancherel `L²` upper bound for Dirichlet series `D(σ + it) / (σ + it)`.
- `dirichlet_mul_eq_log`: Exact convolution `F(s) * L(s) = D_log(s)` for smooth truncations.
- `euler_product_norm_le`: Upper bound `‖F(σ + it)‖ ≤ C * log X * exp (-D(f, n^{it}; X))`.
- `halasz_completely_multiplicative`: Quantitative Halász mean-value theorem.
- `halasz_multiplicative_exists_shift`: Multiplicative Halász corollary via `g = h * gtilde`.
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Real MeasureTheory Filter

namespace Erdos1122

noncomputable section

/-! ### Section 1: Plancherel `L²` Bound for Dirichlet Series and Half-Gaussian Tail -/

/-- For `a > 0`, `∫ v in Ioi 0, exp (-a * v) / √v = √(π / a)`. -/
lemma integral_Ioi_exp_div_sqrt {a : ℝ} (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-a * v) / √v = √(Real.pi / a) := by
  -- Change of variables `v = w²` on `w ∈ Ioi 0`: `dv = 2 w dw`, so `exp(-a w²) / w * (2 w) = 2 exp(-a w²)`
  have him : (fun w : ℝ => w ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext v; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact sq_pos_of_pos hw
    · intro hv; exact ⟨√v, Real.sqrt_pos.2 hv, Real.sq_sqrt hv.le⟩
  have hinj : Set.InjOn (fun w : ℝ => w ^ 2) (Set.Ioi (0 : ℝ)) := fun w₁ hw₁ w₂ hw₂ h => by
    have h1 : 0 ≤ w₁ := le_of_lt hw₁
    have h2 : 0 ≤ w₂ := le_of_lt hw₂
    exact (sq_eq_sq₀ h1 h2).1 h
  have hderiv : ∀ w ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * w) (Set.Ioi 0) w :=
    fun w _ => (by simpa using (hasDerivAt_pow 2 w).hasDerivWithinAt)
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : ∫ w in Set.Ioi (0 : ℝ), |2 * w| • (Real.exp (-a * w ^ 2) / √(w ^ 2)) =
      2 * ∫ w in Set.Ioi (0 : ℝ), Real.exp (-a * w ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw_pos : 0 < w := hw
    rw [abs_of_pos (by positivity), smul_eq_mul, Real.sqrt_sq hw_pos.le]
    field_simp [hw_pos.ne']
  rw [hcongr]
  -- `2 * ∫_{Ioi 0} exp(-a w²) = ∫_ℝ exp(-a w²) = √(π / a)` by evenness
  have heven : ∫ w in Set.Ioi (0 : ℝ), Real.exp (-a * w ^ 2) =
      (1 / 2 : ℝ) * ∫ w : ℝ, Real.exp (-a * w ^ 2) := by
    have hint : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2)) :=
      integrable_exp_neg_mul_sq ha
    have hsplit : ∫ w : ℝ, Real.exp (-a * w ^ 2) =
        (∫ w in Set.Iic (0 : ℝ), Real.exp (-a * w ^ 2)) +
        (∫ w in Set.Ioi (0 : ℝ), Real.exp (-a * w ^ 2)) := by
      have hu : (Set.Iic (0 : ℝ)) ∪ (Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
      have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
      rw [← setIntegral_univ, ← hu, setIntegral_union hd measurableSet_Ioi hint.integrableOn hint.integrableOn]
    have hsym : ∫ w in Set.Iic (0 : ℝ), Real.exp (-a * w ^ 2) =
        ∫ w in Set.Ioi (0 : ℝ), Real.exp (-a * w ^ 2) := by
      rw [MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic.symm]
      have hneg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨by rintro ⟨y, hy, rfl⟩; linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [← hneg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun w _ => (hasDerivAt_neg w).hasDerivWithinAt) neg_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by simp
    linarith
  rw [heven, integral_gaussian a]; ring

/-- Plancherel `L²` upper bound for Dirichlet series:
for `σ > 1`, `∑' n, ‖a n‖ / n^σ < ∞`, and a measurable nonnegative bound `B` on `|∑_{0 < n ≤ e^v} a n|`
with `∫ v in Ioi 0, (B v)² * exp (-2 σ v) < ∞`, we have
`∫ t, ‖D(σ + I t) / (σ + I t)‖² ≤ 2π * ∫ v in Ioi 0, (B v)² * exp (-2 σ v)`. -/
theorem dirichlet_plancherel_L2 {a : ℕ → ℂ} {σ : ℝ} (hσ : 1 < σ)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ))
    {B : ℝ → ℝ}
    (hB_le : ∀ v : ℝ, 0 < v → ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, a n‖ ≤ B v)
    (hB_int : IntegrableOn (fun v : ℝ => (B v) ^ 2 * Real.exp (-2 * σ * v)) (Set.Ioi (0 : ℝ))) :
    Integrable (fun t : ℝ =>
      ‖(∑' n : ℕ, if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) ∧
    ∫ t : ℝ, ‖(∑' n : ℕ, if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
      2 * Real.pi * ∫ v in Set.Ioi (0 : ℝ), (B v) ^ 2 * Real.exp (-2 * σ * v) := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ))
    (fun v => (∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, a n) * ((Real.exp (-σ * v) : ℝ) : ℂ))
  -- Step 1: `f` is `AEStronglyMeasurable`
  have hf_meas : AEStronglyMeasurable f := by
    have hstep_meas : Measurable (fun v : ℝ => ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, a n) := by
      have hfloor : Measurable (fun v : ℝ => ⌊Real.exp v⌋₊) :=
        (Nat.floor_mono (R := ℝ)).measurable.comp Real.measurable_exp
      exact (Measurable.comp (g := fun N : ℕ => ∑ n ∈ Ioc 0 N, a n) (measurable_of_countable _) hfloor)
    exact ((hstep_meas.mul (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)))).indicator
      measurableSet_Ioi).aestronglyMeasurable
  -- Step 2: `f ∈ L¹(ℝ)` via `lintegral_tsum`
  have hf_int : Integrable f := by
    have hfin : ∫⁻ v : ℝ, ‖f v‖ₑ < ⊤ := by
      let g : ℕ → ℝ → ENNReal := fun n v =>
        if 0 < n ∧ log (n : ℝ) ≤ v ∧ 0 < v then ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v)) else 0
      have hle_pt : ∀ v : ℝ, ‖f v‖ₑ ≤ ∑' n : ℕ, g n v := by
        intro v
        by_cases hv : 0 < v
        · dsimp [f]
          rw [Set.indicator_of_mem (Set.mem_Ioi.2 hv), eNorm_mul, ← ofReal_norm ((Real.exp (-σ * v) : ℝ) : ℂ),
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, a n‖ₑ * ENNReal.ofReal (Real.exp (-σ * v))
              ≤ (∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ‖a n‖ₑ) * ENNReal.ofReal (Real.exp (-σ * v)) := by
                gcongr; exact eNorm_sum_le _ _
            _ = ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, (‖a n‖ₑ * ENNReal.ofReal (Real.exp (-σ * v))) :=
                Finset.sum_mul _ _ _
            _ = ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, g n v := by
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [mem_Ioc] at hn
                have hle_exp : (n : ℝ) ≤ Real.exp v := (Nat.le_floor_iff (Real.exp_pos v).le).1 hn.2
                have hlog_le : log (n : ℝ) ≤ v := by
                  rw [← Real.log_exp v]; exact Real.log_le_log (by exact_mod_cast hn.1) hle_exp
                dsimp [g]; simp only [hn.1, hlog_le, hv, and_self, ite_true]
                rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
            _ ≤ ∑' n : ℕ, g n v := sum_le_tsum _
        · dsimp [f]; rw [Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hv), eNorm_zero]; exact bot_le
      have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n => by
        dsimp [g]
        have hset : MeasurableSet {v : ℝ | 0 < n ∧ log (n : ℝ) ≤ v ∧ 0 < v} := by
          by_cases hn : 0 < n
          · simp only [hn, true_and]
            exact (measurableSet_Ici).inter measurableSet_Ioi
          · simp [hn]
        exact Measurable.ite hset
          (ENNReal.measurable_ofReal.comp (measurable_const.mul
            (Real.measurable_exp.comp (measurable_const.mul measurable_id))))
          measurable_const
      have hterm : ∀ n : ℕ, ∫⁻ v : ℝ, g n v ≤ ENNReal.ofReal ((‖a n‖ / (n : ℝ) ^ σ) / σ) := by
        intro n
        by_cases hn : 0 < n
        · have hsub : ∀ v : ℝ, g n v ≤ Set.indicator (Set.Ioi (log (n : ℝ)))
              (fun v => ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v))) v +
              Set.indicator {log (n : ℝ)} (fun v => ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v))) v := by
            intro v; dsimp [g]
            by_cases h : 0 < n ∧ log (n : ℝ) ≤ v ∧ 0 < v
            · simp only [h]
              rcases lt_or_eq_of_le h.2.1 with hlt | rfl
              · rw [Set.indicator_of_mem hlt]; exact le_self_add
              · rw [Set.indicator_of_mem (Set.mem_singleton _)]; exact le_add_self
            · simp only [h, ite_false]; exact bot_le
          have hIoi_int : IntegrableOn (fun v : ℝ => ‖a n‖ * Real.exp (-σ * v)) (Set.Ioi (log (n : ℝ))) :=
            (integrableOn_exp_mul_Ioi (by linarith) (log (n : ℝ))).const_mul _
          have hval : ∫ v in Set.Ioi (log (n : ℝ)), ‖a n‖ * Real.exp (-σ * v) = (‖a n‖ / (n : ℝ) ^ σ) / σ := by
            rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) (log (n : ℝ))]
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
            have hexp : Real.exp (-σ * log (n : ℝ)) = ((n : ℝ) ^ σ)⁻¹ := by
              rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1; ring
            rw [hexp]; field_simp [(by linarith : σ ≠ 0)]
          have hmeas_ind : Measurable (Set.indicator (Set.Ioi (log (n : ℝ)))
              (fun v : ℝ => ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v)))) :=
            (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioi
          have hval_lint : ∫⁻ v in Set.Ioi (log (n : ℝ)), ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v)) =
              ENNReal.ofReal ((‖a n‖ / (n : ℝ) ^ σ) / σ) := by
            rw [← hval, ofReal_integral_eq_lintegral_ofReal hIoi_int
              (Eventually.of_forall fun _ => by positivity)]
          calc ∫⁻ v : ℝ, g n v
              ≤ ∫⁻ v : ℝ, (Set.indicator (Set.Ioi (log (n : ℝ))) (fun v => ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v))) v +
                  Set.indicator {log (n : ℝ)} (fun v => ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v))) v) :=
                lintegral_mono hsub
            _ = (∫⁻ v in Set.Ioi (log (n : ℝ)), ENNReal.ofReal (‖a n‖ * Real.exp (-σ * v))) + 0 := by
                rw [lintegral_add_left hmeas_ind,
                  lintegral_indicator measurableSet_Ioi, lintegral_indicator (measurableSet_singleton _),
                  Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]
            _ = ENNReal.ofReal ((‖a n‖ / (n : ℝ) ^ σ) / σ) := by rw [add_zero, hval_lint]
        · have h0 : ∀ v, g n v = 0 := fun v => by simp [g, hn]
          simp_rw [h0]; simp
      calc ∫⁻ v : ℝ, ‖f v‖ₑ
          ≤ ∫⁻ v : ℝ, ∑' n : ℕ, g n v := lintegral_mono hle_pt
        _ = ∑' n : ℕ, ∫⁻ v : ℝ, g n v := lintegral_tsum (fun n => (hg_meas n).aemeasurable)
        _ ≤ ∑' n : ℕ, ENNReal.ofReal ((‖a n‖ / (n : ℝ) ^ σ) / σ) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' n : ℕ, (‖a n‖ / (n : ℝ) ^ σ) / σ) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (ha.div_const σ)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ⟨hf_meas, hfin⟩
  -- Step 3: `‖f v‖²` is integrable and bounded by `(B v)² exp(-2 σ v)` on `Ioi 0`
  have hf2_le : ∀ v : ℝ, ‖f v‖ ^ 2 ≤ Set.indicator (Set.Ioi (0 : ℝ)) (fun v => (B v) ^ 2 * Real.exp (-2 * σ * v)) v := by
    intro v; dsimp [f]
    by_cases hv : 0 < v
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.2 hv)]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul, show (2 : ℕ) * (-σ * v) = -2 * σ * v by push_cast; ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hB_le v hv) 2) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hv),
        Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hv)]; simp
  have hf2_int : Integrable (fun v : ℝ => ‖f v‖ ^ 2) := by
    refine (hB_int.integrable_indicator measurableSet_Ioi).mono'
      (hf_meas.norm.pow 2) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hf2_le v
  -- Step 4: Identify the Fourier transform of `f` with `D(σ + I t) / (σ + I t)` via `mellin_step_eq`
  have hF_eq : ∀ t : ℝ,
      ∫ v : ℝ, f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
      (∑' n : ℕ, if 0 < n then a n / ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) /
        ((σ : ℂ) + Complex.I * (t : ℂ)) := by
    intro t
    have hind : (fun v : ℝ => f v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) =
        Set.indicator (Set.Ioi (0 : ℝ)) (fun v =>
          (∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, a n) * Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ))) := by
      ext v; dsimp [f]
      by_cases hv : 0 < v
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.2 hv)]
        rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hv),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hv), zero_mul]
    rw [hind, integral_indicator measurableSet_Ioi, mellin_step_eq hσ ha t]
  -- Step 5: Apply `plancherel_upper`!
  obtain ⟨hpl_int, hpl_le⟩ := plancherel_upper hf_int hf2_int
  simp_rw [hF_eq] at hpl_int hpl_le
  refine ⟨hpl_int, hpl_le.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ v : ℝ, ‖f v‖ ^ 2
      ≤ ∫ v : ℝ, Set.indicator (Set.Ioi (0 : ℝ)) (fun v => (B v) ^ 2 * Real.exp (-2 * σ * v)) v :=
        integral_mono hf2_int (hB_int.integrable_indicator measurableSet_Ioi) hf2_le
    _ = ∫ v in Set.Ioi (0 : ℝ), (B v) ^ 2 * Real.exp (-2 * σ * v) :=
        integral_indicator measurableSet_Ioi

/-! ### Section 2: Smooth Truncation, Dirichlet Convolution `D_log = F * L`, and Euler Products -/

/-- Smooth truncation of `f` to primes `≤ ⌊X⌋₊`. -/
def fSmooth (X : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if IsSmooth (Nat.primesLE ⌊X⌋₊) n then f n else 0

lemma fSmooth_eq_self {X : ℝ} {f : ℕ → ℂ} {n : ℕ} (hn0 : 0 < n) (hnX : n ≤ ⌊X⌋₊) :
    fSmooth X f n = f n := by
  have hsm : IsSmooth (Nat.primesLE ⌊X⌋₊) n :=
    ⟨hn0, fun p hp => Nat.mem_primesLE.2
      ⟨(Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)).trans hnX, Nat.prime_of_mem_primeFactors hp⟩⟩
  simp [fSmooth, hsm]

lemma fSmooth_mul {X : ℝ} {f : ℕ → ℂ}
    (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) (a b : ℕ) :
    fSmooth X f (a * b) = fSmooth X f a * fSmooth X f b := by
  dsimp only [fSmooth]
  by_cases ha : IsSmooth (Nat.primesLE ⌊X⌋₊) a
  · by_cases hb : IsSmooth (Nat.primesLE ⌊X⌋₊) b
    · have hab : IsSmooth (Nat.primesLE ⌊X⌋₊) (a * b) := by
        refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp => ?_⟩
        rw [Nat.mem_primeFactors] at hp
        rcases hp.1.dvd_mul.1 hp.2.1 with hpa | hpb
        · exact ha.2 p (Nat.mem_primeFactors.2 ⟨hp.1, hpa, ha.1.ne'⟩)
        · exact hb.2 p (Nat.mem_primeFactors.2 ⟨hp.1, hpb, hb.1.ne'⟩)
      rw [ite_eq_left hab, ite_eq_left ha, ite_eq_left hb]
      exact hfmul a b ha.1 hb.1
    · have hab : ¬ IsSmooth (Nat.primesLE ⌊X⌋₊) (a * b) := by
        intro h; apply hb
        refine ⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at h; exact h.1.ne' rfl), fun p hp => ?_⟩
        rw [Nat.mem_primeFactors] at hp
        exact h.2 p (Nat.mem_primeFactors.2 ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 a, h.1.ne'⟩)
      rw [ite_eq_right hab, ite_eq_right hb, mul_zero]
  · have hab : ¬ IsSmooth (Nat.primesLE ⌊X⌋₊) (a * b) := by
      intro h; apply ha
      refine ⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h; exact h.1.ne' rfl), fun p hp => ?_⟩
      rw [Nat.mem_primeFactors] at hp
      exact h.2 p (Nat.mem_primeFactors.2 ⟨hp.1, dvd_mul_of_dvd_left hp.2.1 b, h.1.ne'⟩)
    rw [ite_eq_right hab, ite_eq_right ha, zero_mul]

/-- Summability of `‖a n‖ / n^σ` for `σ > 1` when `‖a n‖ ≤ C` (or `‖a n‖ ≤ log n`). -/
lemma summable_div_rpow_of_le_const {σ : ℝ} (hσ : 1 < σ) {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ C) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha 0)
  have hzeta : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.2 hσ
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hzeta.mul_left C)
  rw [mul_one_div]; exact div_le_div_of_nonneg_right (ha n) (by positivity)

lemma summable_log_div_rpow {σ : ℝ} (hσ : 1 < σ) {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) :
    Summable (fun n : ℕ => ‖a n * ((log (n : ℝ) : ℝ) : ℂ)‖ / (n : ℝ) ^ σ) := by
  set ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hσ' : 1 < σ - ε := by dsimp [ε]; linarith
  have hzeta : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (σ - ε)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.2 hσ'
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hzeta.mul_left (1 / ε))
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : σ ≠ 0), Real.zero_rpow (by linarith : σ - ε ≠ 0)]
  · have hn_pos : (0 : ℝ) < n := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (log_natCast_nonneg n)]
    have hlog_le : log (n : ℝ) ≤ (1 / ε) * (n : ℝ) ^ ε := by
      have h1 : ε * log (n : ℝ) ≤ (n : ℝ) ^ ε := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm (log (n : ℝ))]
        linarith [Real.add_one_le_exp (ε * log (n : ℝ))]
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hε]; exact h1
    calc ‖a n‖ * log (n : ℝ) / (n : ℝ) ^ σ
        ≤ 1 * ((1 / ε) * (n : ℝ) ^ ε) / (n : ℝ) ^ σ :=
          div_le_div_of_nonneg_right (mul_le_mul (ha n) hlog_le (log_natCast_nonneg n) zero_le_one) (by positivity)
      _ = (1 / ε) * ((n : ℝ) ^ ε / (n : ℝ) ^ σ) := by ring
      _ = (1 / ε) * (1 / (n : ℝ) ^ (σ - ε)) := by
          congr 1
          rw [← Real.rpow_sub hn_pos, show ε - σ = -(σ - ε) by ring, Real.rpow_neg hn_pos.le, one_div]

/-- Exact Dirichlet convolution identity for completely multiplicative `f`:
`(∑' a ≥ 1, f a / a^s) * (∑' b ≥ 1, Λ b * f b / b^s) = ∑' n ≥ 1, f n * log n / n^s`. -/
theorem dirichlet_mul_eq_log {f : ℕ → ℂ}
    (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b)
    (hf_le : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    (∑' a : ℕ, if 0 < a then f a / ((a : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) *
      (∑' b : ℕ, if 0 < b then ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) * f b /
        ((b : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) =
    ∑' n : ℕ, if 0 < n then f n * ((log (n : ℝ) : ℝ) : ℂ) /
      ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0 := by
  set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  let A : ℕ → ℂ := fun a => if 0 < a then f a / ((a : ℂ) ^ s) else 0
  let B : ℕ → ℂ := fun b => if 0 < b then ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) * f b / ((b : ℂ) ^ s) else 0
  let C : ℕ → ℂ := fun n => if 0 < n then f n * ((log (n : ℝ) : ℝ) : ℂ) / ((n : ℂ) ^ s) else 0
  have hA_norm : Summable (fun a => ‖A a‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      (summable_div_rpow_of_le_const hσ (a := f) (C := 1) hf_le)
    dsimp [A]; split_ifs with ha
    · have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
      rw [norm_div, show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]; simp [s]
    · rw [norm_zero]; positivity
  have hB_norm : Summable (fun b => ‖B b‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
      (summable_log_div_rpow hσ hf_le)
    dsimp [B]; split_ifs with hb
    · have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
      rw [norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show (b : ℂ) = ((b : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (log_natCast_nonneg b), mul_comm]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (norm_nonneg _)) (by positivity)
    · rw [norm_zero]; positivity
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖A p.1 * B p.2‖) := by
    simp_rw [norm_mul]
    exact hA_norm.mul_of_nonneg hB_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  -- Use `tsum_mul_tsum` and group by fiber `p.1 * p.2 = n` via `Equiv.sigmaFiberEquiv`
  have hmul : (∑' a : ℕ, A a) * (∑' b : ℕ, B b) = ∑' p : ℕ × ℕ, A p.1 * B p.2 :=
    Summable.tsum_mul_tsum (Summable.of_norm hA_norm) (Summable.of_norm hB_norm) (Summable.of_norm hprod_norm)
  let eqv := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)
  have hsig_has : HasSum (fun x : Σ n : ℕ, {p : ℕ × ℕ // p.1 * p.2 = n} => A x.2.1.1 * B x.2.1.2)
      (∑' p : ℕ × ℕ, A p.1 * B p.2) :=
    (eqv.hasSum_iff).2 (Summable.of_norm hprod_norm).hasSum
  have hfib_has : HasSum (fun n : ℕ => ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n}, A p.1.1 * B p.1.2)
      (∑' p : ℕ × ℕ, A p.1 * B p.2) :=
    hsig_has.sigma fun n => (hsig_has.summable.comp_injective sigma_mk_injective).hasSum
  rw [hmul, ← hfib_has.tsum_eq]
  refine tsum_congr fun n => ?_
  by_cases hn : 0 < n
  · -- Fiber `p.1 * p.2 = n` is finite (bijects with `n.divisors`)
    have hfib : ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n}, A p.1.1 * B p.1.2 =
        ∑ d ∈ n.divisors, A (n / d) * B d := by
      let e : {d : ℕ // d ∈ n.divisors} ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        { toFun := fun d => ⟨(n / d.1, d.1), Nat.div_mul_cancel (Nat.dvd_of_mem_divisors d.2)⟩
          invFun := fun p => ⟨p.1.2, Nat.mem_divisors.2 ⟨⟨p.1.1, by rw [mul_comm]; exact p.2.symm⟩, hn.ne'⟩⟩
          left_inv := fun d => Subtype.ext rfl
          right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            apply Subtype.ext; apply Prod.ext
            · dsimp at hab ⊢
              have hb : 0 < b := by
                rcases Nat.eq_zero_or_pos b with rfl | hpos
                · rw [mul_zero] at hab; omega
                · exact hpos
              rw [← hab, Nat.mul_div_cancel a hb]
            · rfl }
      rw [← e.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort n.divisors (fun d => A (n / d) * B d)]
      rfl
    rw [hfib]
    simp only [hn, ite_true]
    have hterm : ∀ d ∈ n.divisors, A (n / d) * B d =
        f n * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / ((n : ℂ) ^ s) := by
      intro d hd
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
      dsimp [A, B]; simp only [hd_pos, hnd_pos, ite_true]
      have hmul_n : (n / d) * d = n := Nat.div_mul_cancel hd_dvd
      have hcpow : ((n / d : ℕ) : ℂ) ^ s * ((d : ℕ) : ℂ) ^ s = ((n : ℕ) : ℂ) ^ s := by
        rw [show ((n / d : ℕ) : ℂ) = (((n / d : ℕ) : ℝ) : ℂ) by norm_cast,
          show ((d : ℕ) : ℂ) = (((d : ℕ) : ℝ) : ℂ) by norm_cast,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, hmul_n]
        norm_cast
      rw [div_mul_div_comm, hcpow, ← mul_assoc, mul_comm (f (n / d)), mul_assoc,
        ← hfmul (n / d) d hnd_pos hd_pos, hmul_n, mul_comm (f n)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 2
    exact_mod_cast ArithmeticFunction.vonMangoldt_sum (n := n)
  · have hzero : ∀ p : {p : ℕ × ℕ // p.1 * p.2 = n}, A p.1.1 * B p.1.2 = 0 := by
      rintro ⟨⟨a, b⟩, hab⟩
      have hn0 : n = 0 := by omega
      rw [hn0, mul_eq_zero] at hab
      rcases hab with rfl | rfl <;> simp [A, B]
    simp [hn, hzero]

/-- Smooth Euler product identities for `F(s)` and `G_{3/4}(s)`:
for `σ > 1`, `X ≥ 2`, completely multiplicative `f` with `f 1 = 1` and `‖f n‖ ≤ 1`,
1. `F(s) = ∏ p ∈ primesLE ⌊X⌋₊, (1 - f p / p^s)⁻¹`, and
2. `‖G_{3/4}(s)‖² = ‖F(s)‖^(3/2 : ℝ)`. -/
theorem smooth_euler_identities {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b)
    (hf_le : ∀ n, ‖f n‖ ≤ 1)
    {X σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    let s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    let S : Finset ℕ := Nat.primesLE ⌊X⌋₊
    let F : ℂ := ∑' n : ℕ, if 0 < n then fSmooth X f n / ((n : ℂ) ^ s) else 0
    let G : ℂ := ∑' n : ℕ, if 0 < n then ((d34 n : ℝ) : ℂ) * fSmooth X f n / ((n : ℂ) ^ s) else 0
    F = ∏ p ∈ S, (1 - f p / ((p : ℂ) ^ s))⁻¹ ∧
    ‖G‖ ^ 2 = ‖F‖ ^ ((3 : ℝ) / 2) := by
  intro s S F G
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
  have hf_pow : ∀ (p k : ℕ), p.Prime → f (p ^ k) = (f p) ^ k := by
    intro p k hp
    induction k with
    | zero => simpa using hf1
    | succ k ih => rw [pow_succ, pow_succ, hfmul (p ^ k) p (pow_pos hp.pos k) hp.pos, ih]
  have hf_prod : ∀ n : ℕ, IsSmooth S n →
      f n = ∏ p ∈ S, (f p) ^ (n.factorization p) := by
    intro n hn
    have hsub : n.primeFactors ⊆ S := fun p hp => hn.2 p hp
    rw [← Finset.prod_subset hsub (fun p _ hpnot => by
      have : n.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
      simp [this])]
    -- Induction on `n.primeFactors` via `Nat.prod_factorization_pow_eq_self`
    have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      simpa [Nat.support_factorization, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.1.ne'
    have hmul_prod : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        f (∏ p ∈ T, p ^ (n.factorization p)) = ∏ p ∈ T, (f p) ^ (n.factorization p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp [hf1]
      | @insert q T hqT ih =>
        have hq : q.Prime := hT q (mem_insert_self q T)
        have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
        rw [Finset.prod_insert hqT, Finset.prod_insert hqT,
          hfmul _ _ (pow_pos hq.pos _) (Finset.prod_pos fun p hp => pow_pos (hT' p hp).pos _),
          hf_pow q _ hq, ih hT']
    rw [← hmul_prod n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp), hfac]
  have hcpow_prod : ∀ n : ℕ, IsSmooth S n →
      ((n : ℂ) ^ s) = ∏ p ∈ S, ((p : ℂ) ^ s) ^ (n.factorization p) := by
    intro n hn
    have hsub : n.primeFactors ⊆ S := fun p hp => hn.2 p hp
    rw [← Finset.prod_subset hsub (fun p _ hpnot => by
      have : n.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
      simp [this])]
    have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      simpa [Nat.support_factorization, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.1.ne'
    have hmul_pow : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        ((∏ p ∈ T, p ^ (n.factorization p) : ℕ) : ℂ) ^ s =
        ∏ p ∈ T, ((p : ℂ) ^ s) ^ (n.factorization p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert q T hqT ih =>
        have hq : q.Prime := hT q (mem_insert_self q T)
        have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
        rw [Finset.prod_insert hqT, Finset.prod_insert hqT, Nat.cast_mul,
          show ((q ^ n.factorization q : ℕ) : ℂ) = (((q ^ n.factorization q : ℕ) : ℝ) : ℂ) by norm_cast,
          show ((∏ x ∈ T, x ^ n.factorization x : ℕ) : ℂ) = (((∏ x ∈ T, x ^ n.factorization x : ℕ) : ℝ) : ℂ) by norm_cast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          show (((∏ x ∈ T, x ^ n.factorization x : ℕ) : ℝ) : ℂ) = ((∏ x ∈ T, x ^ n.factorization x : ℕ) : ℂ) by norm_cast,
          ih hT']
        congr 1
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
        have h1 : (((q ^ n.factorization q : ℕ) : ℝ) : ℂ) ^ s = (((q : ℝ) ^ (n.factorization q) : ℝ) : ℂ) ^ s := by
          push_cast; rfl
        rw [h1, show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos hq_pos _).ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq_pos.ne'),
          ← Complex.ofReal_log (pow_pos hq_pos _).le, ← Complex.ofReal_log hq_pos.le,
          Real.log_pow, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
    nth_rw 1 [← hfac]
    exact hmul_pow n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hzp_lt : ∀ p ∈ S, ‖f p / ((p : ℂ) ^ s)‖ < 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    rw [norm_div, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
    have hgt1 : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow (by linarith) (by linarith)
    calc ‖f p‖ / (p : ℝ) ^ σ ≤ 1 / (p : ℝ) ^ σ := div_le_div_of_nonneg_right (hf_le p) (by positivity)
      _ < 1 := by rw [div_lt_one (by positivity)]; exact hgt1
  -- Apply `tsum_smooth_eq_prod_tsum` to `α₁ p k = (f p / p^s)^k`
  have hF_prod : F = ∏ p ∈ S, (1 - f p / ((p : ℂ) ^ s))⁻¹ := by
    let α₁ : ℕ → ℕ → ℂ := fun p k => (f p / ((p : ℂ) ^ s)) ^ k
    obtain ⟨_, heq₁⟩ := tsum_smooth_eq_prod_tsum S hS_pr α₁ (fun _ _ => pow_zero _)
      (fun p hp => by
        simp_rw [α₁, norm_pow]
        exact summable_geometric_of_lt_one (norm_nonneg _) (hzp_lt p hp))
    have hcongr : ∀ n : ℕ,
        (if 0 < n then fSmooth X f n / ((n : ℂ) ^ s) else 0) =
        (if IsSmooth S n then ∏ p ∈ S, α₁ p (n.factorization p) else 0) := by
      intro n
      dsimp only [fSmooth]
      by_cases hsm : IsSmooth S n
      · have hsm' : IsSmooth (Nat.primesLE ⌊X⌋₊) n := hsm
        rw [ite_eq_left hsm.1, ite_eq_left hsm', ite_eq_left hsm]
        simp only [α₁, div_pow, Finset.prod_div_distrib]
        rw [hf_prod n hsm, hcpow_prod n hsm]
      · have hsm' : ¬ IsSmooth (Nat.primesLE ⌊X⌋₊) n := hsm
        rw [ite_eq_right hsm', ite_eq_right hsm, zero_div, ite_self]
    dsimp [F]; simp_rw [hcongr]; rw [heq₁]
    refine Finset.prod_congr rfl fun p hp => tsum_geometric_of_norm_lt_one (hzp_lt p hp)
  -- Apply `tsum_smooth_eq_prod_tsum` to `α₂ p k = (c34 k : ℂ) * (f p / p^s)^k`
  have hG_prod : G = ∏ p ∈ S, ∑' k : ℕ, (c34 k : ℂ) * (f p / ((p : ℂ) ^ s)) ^ k := by
    let α₂ : ℕ → ℕ → ℂ := fun p k => (c34 k : ℂ) * (f p / ((p : ℂ) ^ s)) ^ k
    obtain ⟨_, heq₂⟩ := tsum_smooth_eq_prod_tsum S hS_pr α₂ (fun _ _ => by simp [α₂, c34_zero])
      (fun p hp => by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (summable_geometric_of_lt_one (norm_nonneg _) (hzp_lt p hp))
        dsimp [α₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c34_pos k).le, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (c34_le_one k))
    have hcongr : ∀ n : ℕ,
        (if 0 < n then ((d34 n : ℝ) : ℂ) * fSmooth X f n / ((n : ℂ) ^ s) else 0) =
        (if IsSmooth S n then ∏ p ∈ S, α₂ p (n.factorization p) else 0) := by
      intro n
      dsimp only [fSmooth]
      by_cases hsm : IsSmooth S n
      · have hsm' : IsSmooth (Nat.primesLE ⌊X⌋₊) n := hsm
        rw [ite_eq_left hsm.1, ite_eq_left hsm', ite_eq_left hsm]
        simp only [α₂, Finset.prod_mul_distrib, div_pow, Finset.prod_div_distrib, ← Complex.ofReal_prod]
        rw [hf_prod n hsm, hcpow_prod n hsm, mul_div_assoc]
        congr 2
        have hsub : n.primeFactors ⊆ S := fun p hp => hsm.2 p hp
        dsimp [d34]; simp only [hsm.1.ne', ite_false]
        rw [← Finset.prod_subset hsub (fun p _ hpnot => by
          have : n.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
          simp [this, c34_zero])]
      · have hsm' : ¬ IsSmooth (Nat.primesLE ⌊X⌋₊) n := hsm
        rw [ite_eq_right hsm', ite_eq_right hsm, mul_zero, zero_div, ite_self]
    dsimp [G]; simp_rw [hcongr]; exact heq₂
  refine ⟨hF_prod, ?_⟩
  have hprod_rpow : ∀ (T : Finset ℕ) (h : ℕ → ℝ) (r : ℝ),
      (∀ p ∈ T, 0 ≤ h p) → (∏ p ∈ T, h p) ^ r = ∏ p ∈ T, (h p) ^ r := by
    intro T h r hh
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hqT ih =>
      rw [Finset.prod_insert hqT, Finset.prod_insert hqT,
        Real.mul_rpow (hh q (mem_insert_self q T)) (Finset.prod_nonneg fun p hp => hh p (mem_insert_of_mem hp)),
        ih (fun p hp => hh p (mem_insert_of_mem hp))]
  rw [hG_prod, hF_prod, norm_prod, norm_prod, ← Finset.prod_pow,
    hprod_rpow S _ ((3 : ℝ) / 2) (fun _ _ => norm_nonneg _)]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [norm_g34_sq (hzp_lt p hp), norm_inv, Real.inv_rpow (norm_nonneg _),
    show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (norm_nonneg _)]

/-! ### Section 3: Euler Product Upper Bound -/

/-- Elementary calculus inequality: `(1 - u) * exp (u + u²) ≥ 1` for all `u ∈ [-1/2, 1/2]`. -/
lemma one_sub_mul_exp_add_sq_ge_one {u : ℝ} (hu1 : -(1 : ℝ) / 2 ≤ u) (hu2 : u ≤ 1 / 2) :
    1 ≤ (1 - u) * Real.exp (u + u ^ 2) := by
  let q : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt q (x * (1 - 2 * x) * Real.exp (x + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ => y + y ^ 2) (1 + ((2 : ℕ) : ℝ) * x ^ (2 - 1)) x :=
      (hasDerivAt_id x).add (hasDerivAt_pow 2 x)
    have h3 := h1.mul (h2.exp)
    convert h3 using 1; norm_num; ring
  have hq0 : q 0 = 1 := by simp [q]
  by_cases h0 : 0 ≤ u
  · have hmono : MonotoneOn q (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hderiv x).deriv]
          have h1 : 0 ≤ x := hx.1.le
          have h2 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
          positivity)
    have hle := hmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.2 ⟨h0, hu2⟩) h0
    simpa only [q, hq0] using hle
  · push Not at h0
    have hanti : AntitoneOn q (Set.Icc (-(1 : ℝ) / 2) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hderiv x).deriv]
          have h1 : x ≤ 0 := hx.2.le
          have h2 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
          have h3 : 0 ≤ Real.exp (x + x ^ 2) := (Real.exp_pos _).le
          nlinarith)
    have hle := hanti (Set.mem_Icc.2 ⟨hu1, h0.le⟩) (Set.mem_Icc.2 ⟨by norm_num, le_rfl⟩) h0.le
    simpa only [q, hq0] using hle

/-- Euler product upper bound at `σ = 1 + 1 / log X` (`X ≥ 4`):
`‖∏ p ∈ primesLE ⌊X⌋₊, (1 - f p / p^(σ + I t))⁻¹‖ ≤ exp 100 * log X * exp (-∑_{p ≤ X} (1 - Re(f p * p^{-I t})) / p)`. -/
theorem euler_product_norm_le {f : ℕ → ℂ} (hf_le : ∀ n, ‖f n‖ ≤ 1)
    {X : ℝ} (hX : 4 ≤ X) (t : ℝ) :
    let σ : ℝ := 1 + 1 / log X
    let s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    let S : Finset ℕ := Nat.primesLE ⌊X⌋₊
    ‖∏ p ∈ S, (1 - f p / ((p : ℂ) ^ s))⁻¹‖ ≤
      Real.exp 100 * log X *
        Real.exp (-∑ p ∈ S, (1 - (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)) := by
  intro σ s S
  have hlogX : 0 < log X := log_pos (by linarith)
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [div_pos zero_lt_one hlogX]
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
  -- Bound each prime factor `‖(1 - z)⁻¹‖`: for `p ≤ 3` by `2 ≤ exp 1`, for `p ≥ 5` by `exp (Re z + 9/2 * ‖z‖²)`
  have hfactor : ∀ p ∈ S, ‖(1 - f p / ((p : ℂ) ^ s))⁻¹‖ ≤
      Real.exp ((if p < 5 then (2 : ℝ) else 0) +
        (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ +
        (9 / 2 : ℝ) / (p : ℝ) ^ 2) := by
    intro p hp
    have hp_pr := hS_pr p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    set z : ℂ := f p / ((p : ℂ) ^ s)
    have hz_eq : z = ((1 / (p : ℝ) ^ σ : ℝ) : ℂ) * (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))) := by
      dsimp [z, s]
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
        Complex.cpow_add (σ : ℂ) (Complex.I * (t : ℂ)) (Complex.ofReal_ne_zero.2 hp_pos.ne'),
        Complex.cpow_neg, ← Complex.ofReal_cpow hp_pos.le]
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hp_pos σ).ne']
    have hz_re : z.re = (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ := by
      rw [hz_eq, Complex.re_ofReal_mul]; ring
    have hz_norm : ‖z‖ ≤ 1 / (p : ℝ) ^ σ := by
      dsimp [z]
      rw [norm_div, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      exact div_le_div_of_nonneg_right (hf_le p) (by positivity)
    have hp_rpow : (p : ℝ) ≤ (p : ℝ) ^ σ := by
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le
    have hz_le_invp : ‖z‖ ≤ 1 / (p : ℝ) :=
      hz_norm.trans (one_div_le_one_div_of_le hp_pos hp_rpow)
    by_cases hp5 : p < 5
    · simp only [hp5, ite_true]
      have hz_half : ‖z‖ ≤ 1 / 2 := hz_le_invp.trans (by rw [one_div_le_one_div hp_pos (by norm_num)]; exact hp2)
      have h1z : (1 : ℝ) / 2 ≤ ‖1 - z‖ := by
        have := norm_sub_norm_le (1 : ℂ) z; simp only [norm_one] at this; linarith
      have hinv_le : ‖(1 - z)⁻¹‖ ≤ 2 := by
        rw [norm_inv]; exact (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
      have hre_ge : -(1 : ℝ) / 2 ≤ z.re := by
        have := Complex.abs_re_le_norm z; rw [abs_le] at this; linarith
      have hexp_ge : (2 : ℝ) ≤ Real.exp (2 + z.re + (9 / 2 : ℝ) / (p : ℝ) ^ 2) := by
        have harg : (1 : ℝ) ≤ 2 + z.re + (9 / 2 : ℝ) / (p : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (9 / 2 : ℝ) / (p : ℝ) ^ 2 := by positivity
          linarith
        calc (2 : ℝ) ≤ 1 + 1 := by norm_num
          _ ≤ Real.exp 1 := Real.add_one_le_exp 1
          _ ≤ Real.exp (2 + z.re + (9 / 2 : ℝ) / (p : ℝ) ^ 2) := Real.exp_le_exp.2 harg
      rw [← hz_re]; exact hinv_le.trans hexp_ge
    · simp only [hp5, ite_false, zero_add]
      have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
      have hr : ‖z‖ ≤ 1 / 5 := hz_le_invp.trans (by rw [one_div_le_one_div hp_pos (by norm_num)]; exact hp5R)
      set u : ℝ := 2 * z.re - ‖z‖ ^ 2
      have hre_bd : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have hu1 : -(1 : ℝ) / 2 ≤ u := by
        have h1 : -‖z‖ ≤ z.re := (abs_le.1 hre_bd).1
        have h2 : ‖z‖ ^ 2 ≤ 1 / 25 := by nlinarith [norm_nonneg z]
        dsimp [u]; linarith
      have hu2 : u ≤ 1 / 2 := by
        have h1 : z.re ≤ ‖z‖ := (abs_le.1 hre_bd).2
        dsimp [u]; nlinarith [norm_nonneg z]
      have h1z_sq : ‖1 - z‖ ^ 2 = 1 - u := by
        dsimp [u]
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        ring
      have h1u_pos : 0 < 1 - u := by linarith
      have hq := one_sub_mul_exp_add_sq_ge_one hu1 hu2
      have hu_add : u + u ^ 2 ≤ 2 * z.re + 9 * ‖z‖ ^ 2 := by
        have h1 : |u| ≤ 3 * ‖z‖ := by
          dsimp [u]
          calc |2 * z.re - ‖z‖ ^ 2| ≤ |2 * z.re| + |‖z‖ ^ 2| := abs_sub _ _
            _ = 2 * |z.re| + ‖z‖ * ‖z‖ := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_nonneg (a := ‖z‖ ^ 2) (sq_nonneg _), sq]
            _ ≤ 2 * ‖z‖ + (1 / 5) * ‖z‖ := by nlinarith [norm_nonneg z]
            _ ≤ 3 * ‖z‖ := by linarith [norm_nonneg z]
        have h2 : u ^ 2 ≤ 9 * ‖z‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg u) h1 2
          rw [sq_abs] at hsq
          linarith [show (3 * ‖z‖) ^ 2 = 9 * ‖z‖ ^ 2 by ring]
        dsimp [u]; linarith [sq_nonneg ‖z‖]
      have hsq_inv : ‖(1 - z)⁻¹‖ ^ 2 ≤ Real.exp (2 * z.re + 9 * ‖z‖ ^ 2) := by
        rw [norm_inv, inv_pow, h1z_sq]
        have hinv1 : (1 - u)⁻¹ ≤ Real.exp (u + u ^ 2) :=
          (inv_le_iff_one_le_mul₀' h1u_pos).2 hq
        exact hinv1.trans (Real.exp_le_exp.2 hu_add)
      have hsq_rhs : (Real.exp (z.re + (9 / 2 : ℝ) * ‖z‖ ^ 2)) ^ 2 = Real.exp (2 * z.re + 9 * ‖z‖ ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hle1 : ‖(1 - z)⁻¹‖ ≤ Real.exp (z.re + (9 / 2 : ℝ) * ‖z‖ ^ 2) := by
        rw [← hsq_rhs] at hsq_inv
        exact le_of_sq_le_sq hsq_inv (Real.exp_pos _).le
      have hnorm_sq : ‖z‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg z) hz_le_invp 2
        rwa [one_div_pow] at this
      rw [← hz_re]
      refine hle1.trans (Real.exp_le_exp.2 ?_)
      have hmul9 : (9 / 2 : ℝ) * ‖z‖ ^ 2 ≤ (9 / 2 : ℝ) / (p : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnorm_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)
        linarith [show (9 / 2 : ℝ) * (1 / (p : ℝ) ^ 2) = (9 / 2 : ℝ) / (p : ℝ) ^ 2 by ring]
      linarith
  -- Multiply over `p ∈ S`
  rw [norm_prod]
  have hprod_le : ∏ p ∈ S, ‖(1 - f p / ((p : ℂ) ^ s))⁻¹‖ ≤
      Real.exp ((∑ p ∈ S, if p < 5 then (2 : ℝ) else 0) +
        (∑ p ∈ S, (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ) +
        (∑ p ∈ S, (9 / 2 : ℝ) / (p : ℝ) ^ 2)) := by
    calc ∏ p ∈ S, ‖(1 - f p / ((p : ℂ) ^ s))⁻¹‖
        ≤ ∏ p ∈ S, Real.exp ((if p < 5 then (2 : ℝ) else 0) +
            (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ +
            (9 / 2 : ℝ) / (p : ℝ) ^ 2) :=
          real_prod_le_prod S _ _ (fun _ _ => norm_nonneg _) hfactor
      _ = Real.exp (∑ p ∈ S, ((if p < 5 then (2 : ℝ) else 0) +
            (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ +
            (9 / 2 : ℝ) / (p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
      _ = _ := by simp only [Finset.sum_add_distrib]
  -- Bound each of the three sums in the exponent
  have hsum_small : ∑ p ∈ S, (if p < 5 then (2 : ℝ) else 0) ≤ 4 := by
    have hsub : S.filter (fun p => p < 5) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      simp only [mem_filter, mem_insert, mem_singleton] at hp ⊢
      have hpr := (Nat.mem_primesLE.1 hp.1).2
      have h2 := hpr.two_le
      have h4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
      omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun p => p < 5)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by decide)
    have hcardR : ((S.filter (fun p => p < 5)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith
  have hsum_sq : ∑ p ∈ S, (9 / 2 : ℝ) / (p : ℝ) ^ 2 ≤ 5 := by
    have hN : 2 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by norm_num; linarith)
    have hsub : S ⊆ Icc 2 ⌊X⌋₊ := fun p hp => by
      rw [Nat.mem_primesLE] at hp; exact mem_Icc.2 ⟨hp.2.two_le, hp.1⟩
    have htele_eq : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Icc 2 m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [show Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
          Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]; ring
    have hinv_sq : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ k ∈ Icc 2 ⌊X⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ k ∈ Icc 2 ⌊X⌋₊, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
            have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
            rw [hk1]
            have hkp : (0 : ℝ) < k := by positivity
            have hkm : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
            have hsub_eq : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
              field_simp [hkm.ne', hkp.ne']; ring
            rw [hsub_eq]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        _ = 1 - 1 / (⌊X⌋₊ : ℝ) := htele_eq ⌊X⌋₊ hN
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (⌊X⌋₊ : ℝ) by positivity]
    have hpull : ∑ p ∈ S, (9 / 2 : ℝ) / (p : ℝ) ^ 2 = (9 / 2 : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  -- Compare `Re(f p * p^{-It}) / p^σ` with `Re(f p * p^{-It}) / p` using `1 - p^{1-σ} ≤ log p / log X`
  have hsum_diff :
      ∑ p ∈ S, (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ ≤
      ∑ p ∈ S, (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) + 20 := by
    have hdiff_le : ∀ p ∈ S,
        (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ -
        (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ≤
        log (p : ℝ) / ((p : ℝ) * log X) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hS_pr p hp).pos
      have hre_le : |(f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re| ≤ 1 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        simp [hf_le p]
      have hgap : (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ ≤ log (p : ℝ) / ((p : ℝ) * log X) := by
        have h1 : (p : ℝ) ^ (-(1 / log X)) = (p : ℝ) / (p : ℝ) ^ σ := by
          rw [Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos hp_pos]
          have : (p : ℝ) = Real.exp (log (p : ℝ)) := (Real.exp_log hp_pos).symm
          nth_rw 2 [this]
          rw [← Real.exp_sub]; congr 1; dsimp [σ]; ring
        have h2 : 1 - (p : ℝ) ^ (-(1 / log X)) ≤ log (p : ℝ) / log X := by
          rw [Real.rpow_def_of_pos hp_pos]
          have := Real.add_one_le_exp (log (p : ℝ) * -(1 / log X))
          have hmul : log (p : ℝ) * -(1 / log X) = -(log (p : ℝ) / log X) := by ring
          linarith
        have h3 : (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ = (1 - (p : ℝ) ^ (-(1 / log X))) / (p : ℝ) := by
          rw [h1]; field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos σ).ne']
        rw [h3, show log (p : ℝ) / ((p : ℝ) * log X) = (log (p : ℝ) / log X) / (p : ℝ) by ring]
        exact div_le_div_of_nonneg_right h2 hp_pos.le
      have hgap_nn : 0 ≤ (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ := by
        have hp_rpow : (p : ℝ) ≤ (p : ℝ) ^ σ := by
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hS_pr p hp).one_lt.le) hσ1.le
        exact sub_nonneg.2 (one_div_le_one_div_of_le hp_pos hp_rpow)
      have hrew : (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ -
          (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) =
          -(f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re * ((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ) := by ring
      rw [hrew]
      calc -(f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re * ((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ)
          ≤ 1 * ((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hre_le).1]) hgap_nn
        _ = (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ := one_mul _
        _ ≤ log (p : ℝ) / ((p : ℝ) * log X) := hgap
    have hm1 := (abs_le.1 (mertens_first (x := X) (by linarith))).2
    have hlog_ge1 : 1 ≤ log X := by
      have hlog4 : (1 : ℝ) ≤ log 4 := by
        have h1 : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h1, Real.log_mul (by norm_num) (by norm_num)]
        linarith [half_le_log_two]
      exact hlog4.trans (Real.log_le_log (by norm_num) hX)
    have hsum_mertens : ∑ p ∈ S, log (p : ℝ) / ((p : ℝ) * log X) ≤ 20 := by
      have hrew : ∑ p ∈ S, log (p : ℝ) / ((p : ℝ) * log X) =
          (∑ p ∈ S, log (p : ℝ) / (p : ℝ)) / log X := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew, div_le_iff₀ hlogX]; linarith
    have hsub_sum := Finset.sum_le_sum hdiff_le
    rw [Finset.sum_sub_distrib] at hsub_sum
    linarith
  -- Combine with `∑_{p ∈ S} 1/p ≤ log(log X) + 66`
  have hinv_sum := sum_inv_prime_le (x := X) (by linarith)
  have hre_split :
      ∑ p ∈ S, (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) =
      (∑ p ∈ S, (1 : ℝ) / p) -
      ∑ p ∈ S, (1 - (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  refine hprod_le.trans ?_
  calc Real.exp ((∑ p ∈ S, if p < 5 then (2 : ℝ) else 0) +
          (∑ p ∈ S, (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re / (p : ℝ) ^ σ) +
          (∑ p ∈ S, (9 / 2 : ℝ) / (p : ℝ) ^ 2))
      ≤ Real.exp (100 + log (log X) -
          ∑ p ∈ S, (1 - (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        linarith
    _ = Real.exp 100 * Real.exp (log (log X)) *
          Real.exp (-∑ p ∈ S, (1 - (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
    _ = Real.exp 100 * log X *
          Real.exp (-∑ p ∈ S, (1 - (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)) := by
        rw [Real.exp_log hlogX]

/-! ### Section 4: Quantitative Halász Theorem (Completely Multiplicative & Multiplicative) -/

/-- Elementary 3-line Cauchy–Schwarz on a measurable set `E ⊆ ℝ` via weighted AM-GM. -/
lemma setIntegral_mul_le_sqrt_mul_sqrt {E : Set ℝ} {u v : ℝ → ℝ}
    (hu_nn : ∀ t, 0 ≤ u t) (hv_nn : ∀ t, 0 ≤ v t)
    (hu_meas : AEStronglyMeasurable u (volume.restrict E))
    (hv_meas : AEStronglyMeasurable v (volume.restrict E))
    (hu2 : IntegrableOn (fun t => (u t) ^ 2) E) (hv2 : IntegrableOn (fun t => (v t) ^ 2) E)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAu : ∫ t in E, (u t) ^ 2 ≤ A) (hBv : ∫ t in E, (v t) ^ 2 ≤ B) :
    IntegrableOn (fun t => u t * v t) E ∧ ∫ t in E, u t * v t ≤ √A * √B := by
  set c : ℝ := √B / √A
  have hc : 0 < c := div_pos (Real.sqrt_pos.2 hB) (Real.sqrt_pos.2 hA)
  have hpt : ∀ t, u t * v t ≤ (c / 2) * (u t) ^ 2 + (1 / (2 * c)) * (v t) ^ 2 := by
    intro t
    have hsq : 0 ≤ (c * u t - v t) ^ 2 := sq_nonneg _
    have h1 : 2 * c * (u t * v t) ≤ c ^ 2 * (u t) ^ 2 + (v t) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * c)
    have hlhs : 2 * c * (u t * v t) / (2 * c) = u t * v t := by field_simp [hc.ne']
    have hrhs : (c ^ 2 * (u t) ^ 2 + (v t) ^ 2) / (2 * c) = (c / 2) * (u t) ^ 2 + (1 / (2 * c)) * (v t) ^ 2 := by
      field_simp [hc.ne']
    linarith
  have hdom : IntegrableOn (fun t => (c / 2) * (u t) ^ 2 + (1 / (2 * c)) * (v t) ^ 2) E :=
    (hu2.const_mul _).add (hv2.const_mul _)
  have huv_int : IntegrableOn (fun t => u t * v t) E := by
    refine hdom.mono' (hu_meas.mul hv_meas) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hu_nn t) (hv_nn t))]
    exact hpt t
  refine ⟨huv_int, ?_⟩
  have hle : ∫ t in E, u t * v t ≤
      (c / 2) * (∫ t in E, (u t) ^ 2) + (1 / (2 * c)) * (∫ t in E, (v t) ^ 2) := by
    calc ∫ t in E, u t * v t
        ≤ ∫ t in E, ((c / 2) * (u t) ^ 2 + (1 / (2 * c)) * (v t) ^ 2) :=
          integral_mono huv_int hdom hpt
      _ = (c / 2) * (∫ t in E, (u t) ^ 2) + (1 / (2 * c)) * (∫ t in E, (v t) ^ 2) := by
          rw [integral_add (hu2.const_mul _) (hv2.const_mul _), integral_const_mul, integral_const_mul]
  have hA_sq : √A * √A = A := Real.mul_self_sqrt hA.le
  have hB_sq : √B * √B = B := Real.mul_self_sqrt hB.le
  have heval : (c / 2) * A + (1 / (2 * c)) * B = √A * √B := by
    dsimp [c]
    have hAs : √A ≠ 0 := (Real.sqrt_pos.2 hA).ne'
    have hBs : √B ≠ 0 := (Real.sqrt_pos.2 hB).ne'
    field_simp [hAs, hBs]
    nlinarith [hA_sq, hB_sq]
  have hbound : (c / 2) * (∫ t in E, (u t) ^ 2) + (1 / (2 * c)) * (∫ t in E, (v t) ^ 2) ≤
      (c / 2) * A + (1 / (2 * c)) * B :=
    add_le_add (mul_le_mul_of_nonneg_left hAu (by positivity))
      (mul_le_mul_of_nonneg_left hBv (by positivity))
  linarith

set_option maxHeartbeats 1600000 in
/-- Quantitative Halász Mean Value Theorem for completely multiplicative functions `f` with `‖f n‖ ≤ 1`:
there exists an absolute constant `C_H > 0` such that for all `X ≥ 4`, `T ≥ 1`, and `M ≥ 0` with
`M ≤ ∑_{p ≤ X} (1 - Re(f p * p^{-I t})) / p` for all `t ∈ [-T, T]`,
`‖∑_{n ≤ X} f n‖ / X ≤ C_H * (exp (-M / 12) + T ^ (-1/3) + 1 / log X)`. -/
theorem halasz_completely_multiplicative :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ (f : ℕ → ℂ),
      f 1 = 1 → (∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) → (∀ n, ‖f n‖ ≤ 1) →
      ∀ {X T M : ℝ}, 4 ≤ X → 1 ≤ T → 0 ≤ M →
      (∀ t ∈ Set.Icc (-T) T,
        M ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (f p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)) →
      ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n‖ / X ≤
        C_H * (Real.exp (-M / 12) + T ^ (-(1 : ℝ) / 3) + 1 / log X) := by
  -- Define explicit constants from our Plancherel + Euler product bounds
  set Cd : ℝ := 9 * Real.exp 55 + 2
  set C_G : ℝ := 2 * Real.pi * (16 + 4 * Cd ^ 2 * √(Real.pi / 2))
  set C_small : ℝ := √(36 * Real.pi) * √(Real.exp 50 * C_G)
  set C_tail : ℝ := √(36 * Real.pi) * √Real.pi
  set C_int : ℝ := max C_small C_tail
  set C_J : ℝ := 27 * Real.exp 4 / (2 * Real.pi) * C_int
  set C_H : ℝ := 10 * (4 * C_J + 10)
  refine ⟨C_H, by positivity, ?_⟩
  intro f hf1 hfmul hf_le X T M hX hT hM_nn hM
  have hX_pos : 0 < X := by linarith
  have hlogX : 1 ≤ log X := by
    have hlog4 : (1 : ℝ) ≤ log 4 := by
      have h1 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h1, Real.log_mul (by norm_num) (by norm_num)]
      linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) hX)
  have hlogX_pos : 0 < log X := by linarith
  set σ : ℝ := 1 + 1 / log X
  have hσ : 1 < σ := by dsimp [σ]; linarith [div_pos zero_lt_one hlogX_pos]
  have hσ_sub : σ - 1 = 1 / log X := by dsimp [σ]; ring
  set fX : ℕ → ℂ := fSmooth X f
  have hfX_le : ∀ n, ‖fX n‖ ≤ 1 := fun n => by
    dsimp [fX, fSmooth]; split_ifs
    · exact hf_le n
    · simp
  have hfX_mul : ∀ a b, 0 < a → 0 < b → fX (a * b) = fX a * fX b :=
    fun a b _ _ => fSmooth_mul hfmul a b
  -- Define the Dirichlet series `F(σ + it)`, `L(σ + it)`, `G(σ + it)`, `Dlog(σ + it)`
  let s : ℝ → ℂ := fun t => (σ : ℂ) + Complex.I * (t : ℂ)
  let F : ℝ → ℂ := fun t => ∑' n : ℕ, if 0 < n then fX n / ((n : ℂ) ^ s t) else 0
  let L : ℝ → ℂ := fun t => ∑' n : ℕ, if 0 < n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * fX n / ((n : ℂ) ^ s t) else 0
  let G : ℝ → ℂ := fun t => ∑' n : ℕ, if 0 < n then ((d34 n : ℝ) : ℂ) * fX n / ((n : ℂ) ^ s t) else 0
  let Dlog : ℝ → ℂ := fun t => ∑' n : ℕ, if 0 < n then fX n * ((log (n : ℝ) : ℝ) : ℂ) / ((n : ℂ) ^ s t) else 0
  have hDlog_eq : ∀ t, Dlog t = F t * L t := fun t =>
    (dirichlet_mul_eq_log hfX_mul hfX_le hσ t).symm
  -- Step 1: Plancherel `L²` bounds for `F / s`, `L / s`, `G / s`
  have ha_F : Summable (fun n : ℕ => ‖fX n‖ / (n : ℝ) ^ σ) :=
    summable_div_rpow_of_le_const hσ hfX_le
  have ha_L : Summable (fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * fX n‖ / (n : ℝ) ^ σ) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (summable_log_div_rpow hσ hfX_le)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.norm_of_nonneg (log_natCast_nonneg n), mul_comm (‖fX n‖)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (norm_nonneg _)) (by positivity)
  have ha_G : Summable (fun n : ℕ => ‖((d34 n : ℝ) : ℂ) * fX n‖ / (n : ℝ) ^ σ) := by
    refine summable_div_rpow_of_le_const hσ (C := 1) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (d34_nonneg n)]
    calc d34 n * ‖fX n‖ ≤ d34 n * 1 := mul_le_mul_of_nonneg_left (hfX_le n) (d34_nonneg n)
      _ = d34 n := mul_one _
      _ ≤ 1 := d34_le_one n
  have hL2_F : Integrable (fun t => ‖F t / s t‖ ^ 2) ∧ ∫ t : ℝ, ‖F t / s t‖ ^ 2 ≤ Real.pi * log X := by
    have hB_le : ∀ v : ℝ, 0 < v → ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, fX n‖ ≤ Real.exp v := fun v _ => by
      calc ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, fX n‖
          ≤ ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ‖fX n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc 0 ⌊Real.exp v⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => hfX_le n
        _ = (⌊Real.exp v⌋₊ : ℝ) := by simp
        _ ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
    have hB_int : IntegrableOn (fun v : ℝ => (Real.exp v) ^ 2 * Real.exp (-2 * σ * v)) (Set.Ioi (0 : ℝ)) := by
      have heq : (fun v : ℝ => (Real.exp v) ^ 2 * Real.exp (-2 * σ * v)) = fun v => Real.exp (-(2 * (σ - 1)) * v) := by
        ext v; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [heq]; exact integrableOn_exp_mul_Ioi (by linarith) 0
    obtain ⟨hint, hle⟩ := dirichlet_plancherel_L2 hσ ha_F hB_le hB_int
    refine ⟨hint, hle.trans ?_⟩
    have heval : ∫ v in Set.Ioi (0 : ℝ), (Real.exp v) ^ 2 * Real.exp (-2 * σ * v) = log X / 2 := by
      have heq : (fun v : ℝ => (Real.exp v) ^ 2 * Real.exp (-2 * σ * v)) = fun v => Real.exp (-(2 * (σ - 1)) * v) := by
        ext v; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [heq, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, hσ_sub]
      field_simp [hlogX_pos.ne']
    rw [heval]; linarith
  have hL2_L : Integrable (fun t => ‖L t / s t‖ ^ 2) ∧ ∫ t : ℝ, ‖L t / s t‖ ^ 2 ≤ 36 * Real.pi * log X := by
    have hB_le : ∀ v : ℝ, 0 < v →
        ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * fX n‖ ≤ 6 * Real.exp v := fun v _ => by
      calc ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * fX n‖
          ≤ ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * fX n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hfX_le n)
        _ = Chebyshev.psi (Real.exp v) := by simp [Chebyshev.psi]
        _ ≤ 6 * Real.exp v := by
            have h1 := Chebyshev.psi_le_const_mul_self (x := Real.exp v) (Real.exp_pos v).le
            have h4 : log 4 ≤ 2 := by
              have h4lt : (4 : ℝ) ≤ Real.exp 2 := by
                have := Real.add_one_le_exp (1 : ℝ)
                have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
                rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
              exact (Real.log_le_log (by norm_num) h4lt).trans (by rw [Real.log_exp])
            nlinarith [Real.exp_pos v]
    have hB_int : IntegrableOn (fun v : ℝ => (6 * Real.exp v) ^ 2 * Real.exp (-2 * σ * v)) (Set.Ioi (0 : ℝ)) := by
      have heq : (fun v : ℝ => (6 * Real.exp v) ^ 2 * Real.exp (-2 * σ * v)) =
          fun v => 36 * Real.exp (-(2 * (σ - 1)) * v) := by
        ext v; rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 1; norm_num; congr 1; push_cast; ring
      rw [heq]; exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 36
    obtain ⟨hint, hle⟩ := dirichlet_plancherel_L2 hσ ha_L hB_le hB_int
    refine ⟨hint, hle.trans ?_⟩
    have heval : ∫ v in Set.Ioi (0 : ℝ), (6 * Real.exp v) ^ 2 * Real.exp (-2 * σ * v) = 18 * log X := by
      have heq : (fun v : ℝ => (6 * Real.exp v) ^ 2 * Real.exp (-2 * σ * v)) =
          fun v => 36 * Real.exp (-(2 * (σ - 1)) * v) := by
        ext v; rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 1; norm_num; congr 1; push_cast; ring
      rw [heq, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, hσ_sub]
      field_simp [hlogX_pos.ne']; ring
    rw [heval]; linarith
  have hL2_G : Integrable (fun t => ‖G t / s t‖ ^ 2) ∧ ∫ t : ℝ, ‖G t / s t‖ ^ 2 ≤ C_G * √(log X) := by
    let Bg : ℝ → ℝ := fun v => if v ≤ 1 then 4 else 2 * Cd * Real.exp v / v ^ ((1 : ℝ) / 4)
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have hlog4 : (1 : ℝ) ≤ log 4 := by
        have h1 : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h1, Real.log_mul (by norm_num) (by norm_num)]
        linarith [half_le_log_two]
      exact (Real.exp_le_exp.2 hlog4).trans_eq (Real.exp_log (by norm_num))
    have hB_le : ∀ v : ℝ, 0 < v →
        ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ((d34 n : ℝ) : ℂ) * fX n‖ ≤ Bg v := by
      intro v hv
      have h1 : ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ((d34 n : ℝ) : ℂ) * fX n‖ ≤
          ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, d34 n := by
        calc ‖∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ((d34 n : ℝ) : ℂ) * fX n‖
            ≤ ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, ‖((d34 n : ℝ) : ℂ) * fX n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, d34 n := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (d34_nonneg n)]
              exact mul_le_of_le_one_right (d34_nonneg n) (hfX_le n)
      refine h1.trans ?_
      dsimp [Bg]
      split_ifs with hv1
      · calc ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, d34 n
            ≤ ∑ _n ∈ Ioc 0 ⌊Real.exp v⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => d34_le_one n
          _ = (⌊Real.exp v⌋₊ : ℝ) := by simp
          _ ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 hv1
          _ ≤ 4 := hexp1_le4
      · push Not at hv1
        have hexp_ge2 : (2 : ℝ) ≤ Real.exp v := by
          have := Real.add_one_le_exp v; linarith
        have hN2 : 2 ≤ ⌊Real.exp v⌋₊ := (Nat.le_floor_iff (Real.exp_pos v).le).2 hexp_ge2
        have hfl_le : (⌊Real.exp v⌋₊ : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
        have hfl_ge2 : (2 : ℝ) ≤ (⌊Real.exp v⌋₊ : ℝ) := by exact_mod_cast hN2
        have hlog_ge : v / 4 ≤ log (⌊Real.exp v⌋₊ : ℝ) := by
          by_cases hv2 : v ≤ 2
          · calc v / 4 ≤ 1 / 2 := by linarith
              _ ≤ log 2 := half_le_log_two
              _ ≤ log (⌊Real.exp v⌋₊ : ℝ) := Real.log_le_log (by norm_num) hfl_ge2
          · push Not at hv2
            have hfl_half : Real.exp v / 2 ≤ (⌊Real.exp v⌋₊ : ℝ) := by
              have := Nat.lt_floor_add_one (Real.exp v); linarith
            have hlog2_le1 : log 2 ≤ 1 := by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              exact (Real.log_le_log (by norm_num) h2e).trans_eq (Real.log_exp 1)
            have hlog_fl : v - log 2 ≤ log (⌊Real.exp v⌋₊ : ℝ) := by
              have := Real.log_le_log (by positivity) hfl_half
              rw [Real.log_div (Real.exp_pos v).ne' (by norm_num), Real.log_exp] at this
              exact this
            linarith
        have hv4_rpow : v ^ ((1 : ℝ) / 4) / 2 ≤ (log (⌊Real.exp v⌋₊ : ℝ)) ^ ((1 : ℝ) / 4) := by
          have h1 : (v / 4) ^ ((1 : ℝ) / 4) ≤ (log (⌊Real.exp v⌋₊ : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
          have h2 : (v / 4) ^ ((1 : ℝ) / 4) = v ^ ((1 : ℝ) / 4) / (4 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.div_rpow hv.le (by norm_num) _
          have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            have h4le : (4 : ℝ) ≤ 2 ^ (4 : ℝ) := by norm_num
            calc (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow (by norm_num) h4le (by norm_num)
              _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          have h3 : v ^ ((1 : ℝ) / 4) / 2 ≤ v ^ ((1 : ℝ) / 4) / (4 : ℝ) ^ ((1 : ℝ) / 4) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hv.le _) (Real.rpow_pos_of_pos (by norm_num) _) h4
          linarith
        have hsd := sum_d34_le hN2
        have hpos_log : 0 < (log (⌊Real.exp v⌋₊ : ℝ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_pos_of_pos (log_pos (by linarith)) _
        calc ∑ n ∈ Ioc 0 ⌊Real.exp v⌋₊, d34 n
            ≤ Cd * (⌊Real.exp v⌋₊ : ℝ) / (log (⌊Real.exp v⌋₊ : ℝ)) ^ ((1 : ℝ) / 4) := hsd
          _ ≤ Cd * Real.exp v / (v ^ ((1 : ℝ) / 4) / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfl_le (by positivity))
                (by positivity) hv4_rpow
          _ = 2 * Cd * Real.exp v / v ^ ((1 : ℝ) / 4) := by ring
    -- Dominate `(Bg v)² * exp(-2 σ v)` by `16 * 1_{(0,1]} + 4 Cd² * exp(-2(σ-1)v) / √v`
    have hdom_int1 : IntegrableOn (fun v : ℝ => Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (16 : ℝ)) v) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc |>.integrableOn
    have hdom_int2 : IntegrableOn (fun v : ℝ => 4 * Cd ^ 2 * (Real.exp (-(2 * (σ - 1)) * v) / √v)) (Set.Ioi (0 : ℝ)) := by
      -- On `(0, 1]` bound by `v^{-1/2}`, on `(1, ∞)` bound by `exp(-2(σ-1)v)`; both integrable!
      have h1 : IntegrableOn (fun v : ℝ => Real.exp (-(2 * (σ - 1)) * v) / √v) (Set.Ioc (0 : ℝ) 1) := by
        have hvpow : IntegrableOn (fun v : ℝ => v ^ (-(1 : ℝ) / 2)) (Set.Ioc (0 : ℝ) 1) := by
          have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := -(1 : ℝ) / 2) (by norm_num)
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi
        have hmeas : AEStronglyMeasurable (fun v : ℝ => Real.exp (-(2 * (σ - 1)) * v) / √v)
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).div Real.continuous_sqrt.measurable).aestronglyMeasurable
        refine hvpow.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow, div_eq_mul_inv,
          ← Real.rpow_neg hv.1.le, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hv.1.le _) (Real.exp_le_one_iff.2 (by nlinarith [hv.1]))
      have h2 : IntegrableOn (fun v : ℝ => Real.exp (-(2 * (σ - 1)) * v) / √v) (Set.Ioi (1 : ℝ)) := by
        have hmeas : AEStronglyMeasurable (fun v : ℝ => Real.exp (-(2 * (σ - 1)) * v) / √v)
            (volume.restrict (Set.Ioi (1 : ℝ))) :=
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).div Real.continuous_sqrt.measurable).aestronglyMeasurable
        refine (integrableOn_exp_mul_Ioi (by linarith : -(2 * (σ - 1)) < 0) 1).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq1 : (1 : ℝ) ≤ √v := by rw [Real.le_sqrt zero_le_one (by linarith [hv.out])]; linarith [hv.out]
        exact div_le_self (Real.exp_pos _).le hsq1
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hunion]
      exact (h1.union h2).const_mul (4 * Cd ^ 2)
    have hBg_le_dom : ∀ v ∈ Set.Ioi (0 : ℝ),
        (Bg v) ^ 2 * Real.exp (-2 * σ * v) ≤
        Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (16 : ℝ)) v +
          4 * Cd ^ 2 * (Real.exp (-(2 * (σ - 1)) * v) / √v) := by
      intro v hv
      have hv_pos : 0 < v := hv
      dsimp [Bg]
      split_ifs with hv1
      · rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hv_pos, hv1⟩)]
        have h1 : (4 : ℝ) ^ 2 * Real.exp (-2 * σ * v) ≤ 16 := by
          have : Real.exp (-2 * σ * v) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          linarith
        have h2 : 0 ≤ 4 * Cd ^ 2 * (Real.exp (-(2 * (σ - 1)) * v) / √v) := by positivity
        linarith
      · have h1 : (2 * Cd * Real.exp v / v ^ ((1 : ℝ) / 4)) ^ 2 * Real.exp (-2 * σ * v) =
            4 * Cd ^ 2 * (Real.exp (-(2 * (σ - 1)) * v) / √v) := by
          rw [div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (v ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul hv_pos.le, show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by norm_num,
            ← Real.sqrt_eq_rpow]
          have hexp : Real.exp ((2 : ℕ) * v) * Real.exp (-2 * σ * v) = Real.exp (-(2 * (σ - 1)) * v) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc (2 ^ 2 * Cd ^ 2 * Real.exp ((2 : ℕ) * v) / √v) * Real.exp (-2 * σ * v)
              = 4 * Cd ^ 2 * ((Real.exp ((2 : ℕ) * v) * Real.exp (-2 * σ * v)) / √v) := by ring
            _ = 4 * Cd ^ 2 * (Real.exp (-(2 * (σ - 1)) * v) / √v) := by rw [hexp]
        rw [h1]
        have hnn : 0 ≤ Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (16 : ℝ)) v :=
          Set.indicator_nonneg (fun _ _ => by norm_num) v
        linarith
    have hBg_meas : AEStronglyMeasurable (fun v : ℝ => (Bg v) ^ 2 * Real.exp (-2 * σ * v))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have h1 : Measurable Bg := by
        dsimp [Bg]
        exact Measurable.ite measurableSet_Iic measurable_const
          ((measurable_const.mul Real.measurable_exp).div (measurable_id.pow_const _))
      exact ((h1.pow_const 2).mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    have hB_int : IntegrableOn (fun v : ℝ => (Bg v) ^ 2 * Real.exp (-2 * σ * v)) (Set.Ioi (0 : ℝ)) := by
      refine (hdom_int1.add hdom_int2).mono' hBg_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.norm_of_nonneg (by positivity)]
      exact hBg_le_dom v hv
    obtain ⟨hint, hle⟩ := dirichlet_plancherel_L2 hσ ha_G hB_le hB_int
    refine ⟨hint, hle.trans ?_⟩
    have hdom_eval1 : ∫ v in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (16 : ℝ)) v = 16 := by
      have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, and_iff_right_iff_imp]; exact fun h => h.1
      rw [setIntegral_indicator measurableSet_Ioc, hinter, setIntegral_const,
        Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    have hdom_eval2 : ∫ v in Set.Ioi (0 : ℝ), 4 * Cd ^ 2 * (Real.exp (-(2 * (σ - 1)) * v) / √v) =
        4 * Cd ^ 2 * √(Real.pi / 2) * √(log X) := by
      rw [integral_const_mul, integral_Ioi_exp_div_sqrt (by linarith : 0 < 2 * (σ - 1)), hσ_sub]
      have hsq : √(Real.pi / (2 * (1 / log X))) = √(Real.pi / 2) * √(log X) := by
        rw [show Real.pi / (2 * (1 / log X)) = (Real.pi / 2) * log X by field_simp [hlogX_pos.ne'],
          Real.sqrt_mul (by positivity)]
      rw [hsq]; ring
    have hdom_le : ∫ v in Set.Ioi (0 : ℝ), (Bg v) ^ 2 * Real.exp (-2 * σ * v) ≤
        16 + 4 * Cd ^ 2 * √(Real.pi / 2) * √(log X) := by
      calc ∫ v in Set.Ioi (0 : ℝ), (Bg v) ^ 2 * Real.exp (-2 * σ * v)
          ≤ ∫ v in Set.Ioi (0 : ℝ), (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (16 : ℝ)) v +
              4 * Cd ^ 2 * (Real.exp (-(2 * (σ - 1)) * v) / √v)) :=
            setIntegral_mono_on hB_int (hdom_int1.add hdom_int2) measurableSet_Ioi hBg_le_dom
        _ = 16 + 4 * Cd ^ 2 * √(Real.pi / 2) * √(log X) := by
            rw [integral_add hdom_int1 hdom_int2, hdom_eval1, hdom_eval2]
    have hsqrt_ge1 : 1 ≤ √(log X) := by rw [Real.le_sqrt zero_le_one hlogX_pos.le]; linarith
    have hfinal : 2 * Real.pi * (16 + 4 * Cd ^ 2 * √(Real.pi / 2) * √(log X)) ≤ C_G * √(log X) := by
      dsimp [C_G]; nlinarith [Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left hdom_le (by positivity)).trans hfinal
  -- Step 2: Bound `∫ t, ‖Dlog t / (s t * (s t + 1) * (s t + 2))‖ ≤ C_int * (exp (-M/4) + 1/T) * log X`
  let den : ℝ → ℂ := fun t => s t * (s t + 1) * (s t + 2)
  have hL_meas : AEStronglyMeasurable (fun t : ℝ => ‖L t / s t‖) := by
    have h1 := Real.continuous_sqrt.comp_aestronglyMeasurable hL2_L.1.aestronglyMeasurable
    exact h1.congr (Eventually.of_forall fun t => Real.sqrt_sq (norm_nonneg _))
  have hF_meas : AEStronglyMeasurable (fun t : ℝ => ‖F t / s t‖) := by
    have h1 := Real.continuous_sqrt.comp_aestronglyMeasurable hL2_F.1.aestronglyMeasurable
    exact h1.congr (Eventually.of_forall fun t => Real.sqrt_sq (norm_nonneg _))
  -- Split `ℝ = [-T, T] ∪ [-T, T]ᶜ`
  set E_in : Set ℝ := Set.Icc (-T) T
  set E_out : Set ℝ := E_inᶜ
  have hE_in_meas : MeasurableSet E_in := measurableSet_Icc
  have hE_out_meas : MeasurableSet E_out := hE_in_meas.compl
  -- Substep 2a: On `E_in = [-T, T]`, use `‖F t‖² = ‖F t‖^(1/2) * ‖F t‖^(3/2) ≤ M₀^(1/2) * ‖G t‖²`
  have hM0_bd : ∀ t ∈ E_in, ‖F t‖ ≤ Real.exp 100 * log X * Real.exp (-M) := by
    intro t ht
    obtain ⟨hF_prod, _⟩ := smooth_euler_identities hf1 hfmul hf_le hσ t
    change F t = _ at hF_prod
    rw [hF_prod]
    have heul := euler_product_norm_le hf_le hX t
    exact heul.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hM t ht))) (by positivity))
  have hF_in_L2 : ∫ t in E_in, ‖F t / s t‖ ^ 2 ≤ Real.exp 50 * C_G * log X * Real.exp (-M / 2) := by
    have hpt : ∀ t ∈ E_in, ‖F t / s t‖ ^ 2 ≤
        (Real.exp 50 * √(log X) * Real.exp (-M / 2)) * ‖G t / s t‖ ^ 2 := by
      intro t ht
      obtain ⟨_, hGF⟩ := smooth_euler_identities hf1 hfmul hf_le hσ t
      change ‖G t‖ ^ 2 = ‖F t‖ ^ ((3 : ℝ) / 2) at hGF
      rw [norm_div, div_pow, norm_div, div_pow, hGF]
      have hF_split : ‖F t‖ ^ 2 = ‖F t‖ ^ ((1 : ℝ) / 2) * ‖F t‖ ^ ((3 : ℝ) / 2) := by
        rcases eq_or_lt_of_le (norm_nonneg (F t)) with h0 | hpos
        · rw [← h0]; norm_num
        · rw [← Real.rpow_add hpos]; norm_num
      rw [hF_split, mul_div_assoc]
      have hhalf : ‖F t‖ ^ ((1 : ℝ) / 2) ≤ Real.exp 50 * √(log X) * Real.exp (-M / 2) := by
        rw [← Real.sqrt_eq_rpow]
        calc √‖F t‖ ≤ √(Real.exp 100 * log X * Real.exp (-M)) := Real.sqrt_le_sqrt (hM0_bd t ht)
          _ = √(Real.exp 100) * √(log X) * √(Real.exp (-M)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          _ = Real.exp 50 * √(log X) * Real.exp (-M / 2) := by
              have h1 : √(Real.exp 100) = Real.exp 50 := by
                symm; rw [← Real.sqrt_mul_self (Real.exp_pos 50).le, ← Real.exp_add]; norm_num
              have h2 : √(Real.exp (-M)) = Real.exp (-M / 2) := by
                symm; rw [← Real.sqrt_mul_self (Real.exp_pos (-M / 2)).le, ← Real.exp_add]; congr 2; ring
              rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hhalf (by positivity)
    calc ∫ t in E_in, ‖F t / s t‖ ^ 2
        ≤ ∫ t in E_in, (Real.exp 50 * √(log X) * Real.exp (-M / 2)) * ‖G t / s t‖ ^ 2 :=
          setIntegral_mono_on hL2_F.1.integrableOn (hL2_G.1.integrableOn.const_mul _) hE_in_meas hpt
      _ = (Real.exp 50 * √(log X) * Real.exp (-M / 2)) * ∫ t in E_in, ‖G t / s t‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ (Real.exp 50 * √(log X) * Real.exp (-M / 2)) * ∫ t : ℝ, ‖G t / s t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hL2_G.1 (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)
      _ ≤ (Real.exp 50 * √(log X) * Real.exp (-M / 2)) * (C_G * √(log X)) :=
          mul_le_mul_of_nonneg_left hL2_G.2 (by positivity)
      _ = Real.exp 50 * C_G * (√(log X) * √(log X)) * Real.exp (-M / 2) := by ring
      _ = Real.exp 50 * C_G * log X * Real.exp (-M / 2) := by rw [Real.mul_self_sqrt hlogX_pos.le]
  have hcs_in := setIntegral_mul_le_sqrt_mul_sqrt (E := E_in)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hL_meas.restrict hF_meas.restrict
    hL2_L.1.integrableOn hL2_F.1.integrableOn
    (by positivity : 0 < 36 * Real.pi * log X)
    (by positivity : 0 < Real.exp 50 * C_G * log X * Real.exp (-M / 2))
    ((setIntegral_le_integral hL2_L.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hL2_L.2)
    hF_in_L2
  have hbd_in : ∫ t in E_in, ‖L t / s t‖ * ‖F t / s t‖ ≤ C_small * log X * Real.exp (-M / 4) := by
    refine hcs_in.2.trans_eq ?_
    have h1 : √(36 * Real.pi * log X) = √(36 * Real.pi) * √(log X) := Real.sqrt_mul (by positivity) _
    have h2 : √(Real.exp 50 * C_G * log X * Real.exp (-M / 2)) =
        √(Real.exp 50 * C_G) * √(log X) * Real.exp (-M / 4) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have h3 : √(Real.exp (-M / 2)) = Real.exp (-M / 4) := by
        symm; rw [← Real.sqrt_mul_self (Real.exp_pos (-M / 4)).le, ← Real.exp_add]; congr 2; ring
      rw [h3]
    rw [h1, h2]
    calc √(36 * Real.pi) * √(log X) * (√(Real.exp 50 * C_G) * √(log X) * Real.exp (-M / 4))
        = C_small * (√(log X) * √(log X)) * Real.exp (-M / 4) := by dsimp [C_small]; ring
      _ = C_small * log X * Real.exp (-M / 4) := by rw [Real.mul_self_sqrt hlogX_pos.le]
  -- Substep 2b: On `E_out = [-T, T]ᶜ`, `‖s t + 2‖ ≥ |t| ≥ T`
  have hcs_out := setIntegral_mul_le_sqrt_mul_sqrt (E := E_out)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hL_meas.restrict hF_meas.restrict
    hL2_L.1.integrableOn hL2_F.1.integrableOn
    (by positivity : 0 < 36 * Real.pi * log X)
    (by positivity : 0 < Real.pi * log X)
    ((setIntegral_le_integral hL2_L.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hL2_L.2)
    ((setIntegral_le_integral hL2_F.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans hL2_F.2)
  have hbd_out : ∫ t in E_out, ‖L t / s t‖ * ‖F t / s t‖ ≤ C_tail * log X := by
    refine hcs_out.2.trans_eq ?_
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 36 * Real.pi), Real.sqrt_mul Real.pi_pos.le]
    calc √(36 * Real.pi) * √(log X) * (√Real.pi * √(log X))
        = C_tail * (√(log X) * √(log X)) := by dsimp [C_tail]; ring
      _ = C_tail * log X := by rw [Real.mul_self_sqrt hlogX_pos.le]
  -- Combine to bound `‖J₂(Y)‖` for any `Y ∈ [X, 3 X]`!
  have hJ2_bd : ∀ Y : ℝ, X ≤ Y → Y ≤ 3 * X →
      ‖∑ n ∈ Ioc 0 ⌊Y⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((((Y - (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        C_J * X ^ 3 * log X * (Real.exp (-M / 4) + 1 / T) := by
    intro Y hYX hY3X
    have hY_pos : 0 < Y := by linarith
    have ha_Dlog : Summable (fun n : ℕ => ‖fX n * ((log (n : ℝ) : ℝ) : ℂ)‖ / (n : ℝ) ^ σ) :=
      summable_log_div_rpow hσ hfX_le
    have hperron := smoothed_perron_sum hσ hY_pos ha_Dlog
    rw [← hperron, norm_mul, norm_inv]
    have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2pi_norm]
    -- Bound the integrand pointwise on `E_in` and `E_out`
    let gY : ℝ → ℂ := fun t => Dlog t * ((Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) / den t
    have hY_pow : ∀ t : ℝ, ‖(Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))‖ = Y ^ (σ + 2) := fun t => by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]; simp
    have hY_pow_le : Y ^ (σ + 2) ≤ 27 * Real.exp 4 * X ^ 3 := by
      have h1 : Y ^ (σ + 2) = Y ^ (3 : ℝ) * Y ^ (1 / log X) := by
        rw [← Real.rpow_add hY_pos]; congr 1; dsimp [σ]; ring
      have hY3 : Y ^ (3 : ℝ) ≤ 27 * X ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc Y ^ 3 ≤ (3 * X) ^ 3 := pow_le_pow_left₀ hY_pos.le hY3X 3
          _ = 27 * X ^ 3 := by ring
      have hY_eps : Y ^ (1 / log X) ≤ Real.exp 4 := by
        rw [Real.rpow_def_of_pos hY_pos]
        refine Real.exp_le_exp.2 ?_
        have hlogY : log Y ≤ log X + 3 := by
          have h1 := Real.log_le_log hY_pos hY3X
          rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
          have hlog3 : log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
        calc log Y * (1 / log X) ≤ (log X + 3) / log X := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hlogY hlogX_pos.le
          _ = 1 + 3 / log X := by field_simp [hlogX_pos.ne']
          _ ≤ 1 + 3 := by
              have : 3 / log X ≤ 3 := by rw [div_le_iff₀ hlogX_pos]; linarith
              linarith
          _ = 4 := by norm_num
      rw [h1]
      calc Y ^ (3 : ℝ) * Y ^ (1 / log X) ≤ (27 * X ^ 3) * Real.exp 4 :=
            mul_le_mul hY3 hY_eps (Real.rpow_nonneg hY_pos.le _) (by positivity)
        _ = 27 * Real.exp 4 * X ^ 3 := by ring
    have hgY_le_base : ∀ t : ℝ, ‖gY t‖ ≤ (Y ^ (σ + 2) / ‖s t + 2‖) * (‖L t / s t‖ * ‖F t / s t‖) := by
      intro t
      dsimp [gY, den]
      rw [hDlog_eq t, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hY_pow t, norm_div, norm_div]
      have hs1_ge : ‖s t‖ ≤ ‖s t + 1‖ := by
        have hsq : ‖s t‖ ^ 2 ≤ ‖s t + 1‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.one_re,
            Complex.add_im, Complex.mul_im, one_mul, Complex.one_im]
          nlinarith
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hs0_pos : 0 < ‖s t‖ := by
        have : σ ≤ ‖s t‖ := by
          have := Complex.abs_re_le_norm (s t)
          have hre : (s t).re = σ := by simp [s]
          rw [hre, abs_of_pos (by linarith)] at this; exact this
        linarith
      have hs2_pos : 0 < ‖s t + 2‖ := by
        have : σ + 2 ≤ ‖s t + 2‖ := by
          have := Complex.abs_re_le_norm (s t + 2)
          have hre : (s t + 2).re = σ + 2 := by simp [s]
          rw [hre, abs_of_pos (by linarith)] at this; exact this
        linarith
      calc ‖F t‖ * ‖L t‖ * Y ^ (σ + 2) / (‖s t‖ * ‖s t + 1‖ * ‖s t + 2‖)
          ≤ ‖F t‖ * ‖L t‖ * Y ^ (σ + 2) / (‖s t‖ * ‖s t‖ * ‖s t + 2‖) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1_ge (norm_nonneg _)) (norm_nonneg _)
        _ = (Y ^ (σ + 2) / ‖s t + 2‖) * ((‖L t‖ / ‖s t‖) * (‖F t‖ / ‖s t‖)) := by
            field_simp [hs0_pos.ne', hs2_pos.ne']
    have hs2_ge1 : ∀ t : ℝ, 1 ≤ ‖s t + 2‖ := fun t => by
      have := Complex.abs_re_le_norm (s t + 2)
      have hre : (s t + 2).re = σ + 2 := by simp [s]
      rw [hre, abs_of_pos (by linarith)] at this; linarith
    have hs2_geT : ∀ t ∈ E_out, T ≤ ‖s t + 2‖ := fun t ht => by
      have habs : T < |t| := by
        simp only [E_out, E_in, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have him : |t| ≤ ‖s t + 2‖ := by
        have := Complex.abs_im_le_norm (s t + 2)
        have hi : (s t + 2).im = t := by simp [s]
        rwa [hi] at this
      linarith
    have hgY_int : Integrable gY := by
      have hdom : Integrable (fun t : ℝ => Y ^ (σ + 2) * (‖L t / s t‖ * ‖F t / s t‖)) := by
        have htot : Integrable (fun t : ℝ => ‖L t / s t‖ * ‖F t / s t‖) := by
          have := setIntegral_mul_le_sqrt_mul_sqrt (E := Set.univ)
            (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
            hL_meas.restrict hF_meas.restrict
            hL2_L.1.integrableOn hL2_F.1.integrableOn
            (by positivity : 0 < 36 * Real.pi * log X)
            (by positivity : 0 < Real.pi * log X)
            (by simpa using hL2_L.2) (by simpa using hL2_F.2)
          exact integrableOn_univ.1 this.1
        exact htot.const_mul _
      have hgY_meas : AEStronglyMeasurable gY := by
        -- `gY t = (L t / s t) * (F t / s t) * (s t * Y^(σ+2+It) / ((s t + 1)*(s t + 2)))`
        have hDlog_cont : Continuous Dlog := by
          refine continuous_tsum (fun n => ?_) ha_Dlog (fun n t => ?_)
          · by_cases hn : 0 < n
            · simp only [hn, ite_true]
              refine continuous_const.div
                (continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by exact_mod_cast hn)))
                (fun t => by rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne')]; exact Complex.exp_ne_zero _)
            · simp only [hn, ite_false]; exact continuous_const
          · split_ifs with hn
            · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
              rw [norm_div, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
                Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp [s]
            · rw [norm_zero]; positivity
        have hY_cont : Continuous (fun t : ℝ => (Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) :=
          continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by exact_mod_cast hY_pos))
        have hden_ne : ∀ t : ℝ, den t ≠ 0 := fun t => by
          have h0 : s t ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
          have h1 : s t + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
          have h2 : s t + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
          exact mul_ne_zero (mul_ne_zero h0 h1) h2
        exact ((hDlog_cont.mul hY_cont).div (by fun_prop) hden_ne).aestronglyMeasurable
      refine hdom.mono' hgY_meas (Eventually.of_forall fun t => ?_)
      refine (hgY_le_base t).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (hs2_ge1 t)) (by positivity)
    have hint_split : ∫ t : ℝ, ‖gY t‖ = (∫ t in E_in, ‖gY t‖) + (∫ t in E_out, ‖gY t‖) := by
      have hu : E_in ∪ E_out = Set.univ := Set.union_compl_self E_in
      have hd : Disjoint E_in E_out := disjoint_compl_right
      rw [← setIntegral_univ, ← hu,
        setIntegral_union hd hE_out_meas hgY_int.norm.integrableOn hgY_int.norm.integrableOn]
    have hpart_in : ∫ t in E_in, ‖gY t‖ ≤ Y ^ (σ + 2) * (C_small * log X * Real.exp (-M / 4)) := by
      calc ∫ t in E_in, ‖gY t‖
          ≤ ∫ t in E_in, Y ^ (σ + 2) * (‖L t / s t‖ * ‖F t / s t‖) :=
            setIntegral_mono_on hgY_int.norm.integrableOn (hcs_in.1.const_mul _) hE_in_meas
              fun t _ => (hgY_le_base t).trans
                (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (hs2_ge1 t)) (by positivity))
        _ = Y ^ (σ + 2) * ∫ t in E_in, ‖L t / s t‖ * ‖F t / s t‖ := integral_const_mul _ _
        _ ≤ Y ^ (σ + 2) * (C_small * log X * Real.exp (-M / 4)) :=
            mul_le_mul_of_nonneg_left hbd_in (by positivity)
    have hpart_out : ∫ t in E_out, ‖gY t‖ ≤ (Y ^ (σ + 2) / T) * (C_tail * log X) := by
      calc ∫ t in E_out, ‖gY t‖
          ≤ ∫ t in E_out, (Y ^ (σ + 2) / T) * (‖L t / s t‖ * ‖F t / s t‖) :=
            setIntegral_mono_on hgY_int.norm.integrableOn (hcs_out.1.const_mul _) hE_out_meas
              fun t ht => (hgY_le_base t).trans
                (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by positivity) (by linarith) (hs2_geT t ht)) (by positivity))
        _ = (Y ^ (σ + 2) / T) * ∫ t in E_out, ‖L t / s t‖ * ‖F t / s t‖ := integral_const_mul _ _
        _ ≤ (Y ^ (σ + 2) / T) * (C_tail * log X) :=
            mul_le_mul_of_nonneg_left hbd_out (by positivity)
    have hnorm_int : ‖∫ t : ℝ, gY t‖ ≤ ∫ t : ℝ, ‖gY t‖ := norm_integral_le_integral_norm _
    have hcomb : ∫ t : ℝ, ‖gY t‖ ≤ Y ^ (σ + 2) * C_int * log X * (Real.exp (-M / 4) + 1 / T) := by
      rw [hint_split]
      have h1 : C_small ≤ C_int := le_max_left _ _
      have h2 : C_tail ≤ C_int := le_max_right _ _
      calc (∫ t in E_in, ‖gY t‖) + (∫ t in E_out, ‖gY t‖)
          ≤ Y ^ (σ + 2) * (C_small * log X * Real.exp (-M / 4)) + (Y ^ (σ + 2) / T) * (C_tail * log X) :=
            add_le_add hpart_in hpart_out
        _ ≤ Y ^ (σ + 2) * (C_int * log X * Real.exp (-M / 4)) + (Y ^ (σ + 2) / T) * (C_int * log X) :=
            add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 hlogX_pos.le) (Real.exp_pos _).le) (by positivity))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hlogX_pos.le) (by positivity))
        _ = Y ^ (σ + 2) * C_int * log X * (Real.exp (-M / 4) + 1 / T) := by ring
    have hden_eq : ∀ t : ℝ,
        ((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
          ((σ : ℂ) + 2 + Complex.I * (t : ℂ)) = den t := fun t => by dsimp [den, s]; ring
    have hgY_goal : (2 * Real.pi)⁻¹ *
        ‖∫ t : ℝ, (∑' n : ℕ, if 0 < n then fX n * ((log (n : ℝ) : ℝ) : ℂ) /
            ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))) else 0) *
          ((Y : ℂ) ^ ((σ : ℂ) + 2 + Complex.I * (t : ℂ))) /
          (((σ : ℂ) + Complex.I * (t : ℂ)) * ((σ : ℂ) + 1 + Complex.I * (t : ℂ)) *
            ((σ : ℂ) + 2 + Complex.I * (t : ℂ)))‖ =
        (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, gY t‖ := by
      congr 2; congr 1; ext t; rw [hden_eq t]
    rw [hgY_goal]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, gY t‖
        ≤ (2 * Real.pi)⁻¹ * (Y ^ (σ + 2) * C_int * log X * (Real.exp (-M / 4) + 1 / T)) :=
          mul_le_mul_of_nonneg_left (hnorm_int.trans hcomb) (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * ((27 * Real.exp 4 * X ^ 3) * C_int * log X * (Real.exp (-M / 4) + 1 / T)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hY_pow_le (by positivity)) hlogX_pos.le) (by positivity)
      _ = C_J * X ^ 3 * log X * (Real.exp (-M / 4) + 1 / T) := by dsimp [C_J]; ring
  -- Step 3: Second finite difference of `J₂` with `h = δ X`, `δ = min 1 ((exp(-M/4) + 1/T)^(1/3))`
  set E : ℝ := Real.exp (-M / 4) + 1 / T
  have hE_pos : 0 < E := by positivity
  set δ : ℝ := min 1 (E ^ ((1 : ℝ) / 3))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hE_pos _)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  set h : ℝ := δ * X
  have hh_pos : 0 < h := mul_pos hδ_pos hX_pos
  let w : ℝ → ℕ → ℝ := fun Y n => if n ≤ ⌊Y⌋₊ then (Y - (n : ℝ)) ^ 2 / 2 else 0
  let J2 : ℝ → ℂ := fun Y =>
    ∑ n ∈ Ioc 0 ⌊Y⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((((Y - (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ))
  have hJ2_eq : ∀ Y : ℝ, 0 ≤ Y → Y ≤ X + 2 * h →
      J2 Y = ∑ n ∈ Ioc 0 ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((w Y n : ℝ) : ℂ) := by
    intro Y _ hYle
    have hsub : Ioc 0 ⌊Y⌋₊ ⊆ Ioc 0 ⌊X + 2 * h⌋₊ := by
      intro n hn
      rw [mem_Ioc] at hn ⊢
      exact ⟨hn.1, hn.2.trans (Nat.floor_mono hYle)⟩
    dsimp [J2]
    symm
    rw [← Finset.sum_subset hsub (fun n hn1 hn2 => by
      have hnot : ¬ n ≤ ⌊Y⌋₊ := fun hle => hn2 (mem_Ioc.2 ⟨(mem_Ioc.1 hn1).1, hle⟩)
      simp [w, hnot])]
    refine Finset.sum_congr rfl fun n hn => by simp [w, (mem_Ioc.1 hn).2]
  -- Evaluate the 2nd difference weight `W n := w (X + 2h) n - 2 * w (X + h) n + w X n`
  let W : ℕ → ℝ := fun n => w (X + 2 * h) n - 2 * w (X + h) n + w X n
  have hW_small : ∀ n ≤ ⌊X⌋₊, W n = h ^ 2 := by
    intro n hn
    have hn1 : n ≤ ⌊X + h⌋₊ := hn.trans (Nat.floor_mono (by linarith))
    have hn2 : n ≤ ⌊X + 2 * h⌋₊ := hn.trans (Nat.floor_mono (by linarith))
    dsimp [W, w]; simp only [hn, hn1, hn2, ite_true]; ring
  have hW_mid : ∀ n, ⌊X⌋₊ < n → n ≤ ⌊X + 2 * h⌋₊ → |W n| ≤ h ^ 2 := by
    intro n hgt hle2
    have hnot0 : ¬ n ≤ ⌊X⌋₊ := by omega
    have hn_gtX : X < (n : ℝ) := (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast hgt)
    have hn_le2 : (n : ℝ) ≤ X + 2 * h := (Nat.le_floor_iff (by linarith)).1 hle2
    dsimp [W, w]
    simp only [hle2, hnot0, ite_true, ite_false, add_zero]
    split_ifs with hle1
    · have hn_le1 : (n : ℝ) ≤ X + h := (Nat.le_floor_iff (by linarith)).1 hle1
      have hval : (X + 2 * h - (n : ℝ)) ^ 2 / 2 - 2 * ((X + h - (n : ℝ)) ^ 2 / 2) =
          h ^ 2 - (X - (n : ℝ)) ^ 2 / 2 := by ring
      rw [hval, abs_le]
      have hsq : (X - (n : ℝ)) ^ 2 ≤ h ^ 2 := by nlinarith
      constructor <;> nlinarith
    · push Not at hle1
      have hn_gt1 : X + h < (n : ℝ) := (Nat.lt_floor_add_one (X + h)).trans_le (by exact_mod_cast hle1)
      rw [mul_zero, sub_zero, abs_of_nonneg (by positivity)]
      have hsq : (X + 2 * h - (n : ℝ)) ^ 2 ≤ h ^ 2 := by nlinarith
      nlinarith
  have hdiff_id : J2 (X + 2 * h) - 2 * J2 (X + h) + J2 X =
      ((h ^ 2 : ℝ) : ℂ) * (∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (n : ℝ) : ℝ) : ℂ)) +
      ∑ n ∈ Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((W n : ℝ) : ℂ) := by
    rw [hJ2_eq (X + 2 * h) (by linarith) le_rfl,
      hJ2_eq (X + h) (by linarith) (by linarith),
      hJ2_eq X hX_pos.le (by linarith)]
    have hcomb : (∑ n ∈ Ioc 0 ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((w (X + 2 * h) n : ℝ) : ℂ)) -
        2 * (∑ n ∈ Ioc 0 ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((w (X + h) n : ℝ) : ℂ)) +
        (∑ n ∈ Ioc 0 ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((w X n : ℝ) : ℂ)) =
        ∑ n ∈ Ioc 0 ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((W n : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [W]; push_cast; ring
    rw [hcomb]
    have hsplit_Ioc : Ioc 0 ⌊X + 2 * h⌋₊ = Ioc 0 ⌊X⌋₊ ∪ Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊ := by
      ext n; simp only [mem_Ioc, mem_union]
      have hle : ⌊X⌋₊ ≤ ⌊X + 2 * h⌋₊ := Nat.floor_mono (by linarith)
      omega
    have hdisj : Disjoint (Ioc 0 ⌊X⌋₊) (Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [mem_Ioc] at h1 h2; omega
    rw [hsplit_Ioc, Finset.sum_union hdisj]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_Ioc] at hn
    dsimp only [fX]
    rw [fSmooth_eq_self hn.1 hn.2, hW_small n hn.2]; ring
  -- Bound the tail sum on `Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊`
  have htail_bd : ‖∑ n ∈ Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((W n : ℝ) : ℂ)‖ ≤
      h ^ 2 * (2 * h + 1) * log (3 * X) := by
    have hlog3X : 0 ≤ log (3 * X) := Real.log_nonneg (by linarith)
    calc ‖∑ n ∈ Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((W n : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊, ‖fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((W n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊, (h ^ 2 * log (3 * X)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mem_Ioc] at hn
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (log_natCast_nonneg n), Real.norm_eq_abs]
          have hn_pos : (0 : ℝ) < n := by
            have hfl_pos : 0 < ⌊X⌋₊ := Nat.floor_pos.2 (by linarith)
            exact_mod_cast (by omega : 0 < n)
          have hn_le3X : (n : ℝ) ≤ 3 * X :=
            ((Nat.le_floor_iff (by linarith)).1 hn.2).trans (by nlinarith)
          have hlog_le : log (n : ℝ) ≤ log (3 * X) := Real.log_le_log hn_pos hn_le3X
          have hW_le : |W n| ≤ h ^ 2 := hW_mid n hn.1 hn.2
          calc ‖fX n‖ * log (n : ℝ) * |W n|
              ≤ 1 * log (3 * X) * h ^ 2 :=
                mul_le_mul (mul_le_mul (hfX_le n) hlog_le (log_natCast_nonneg n) zero_le_one)
                  hW_le (abs_nonneg _) (by positivity)
            _ = h ^ 2 * log (3 * X) := by ring
      _ = ((Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊).card : ℝ) * (h ^ 2 * log (3 * X)) := by simp
      _ ≤ (2 * h + 1) * (h ^ 2 * log (3 * X)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Ioc]
          have hsub_le : ((⌊X + 2 * h⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) ≤ 2 * h + 1 := by
            have hle : ⌊X⌋₊ ≤ ⌊X + 2 * h⌋₊ := Nat.floor_mono (by linarith)
            rw [Nat.cast_sub hle]
            have h1 : (⌊X + 2 * h⌋₊ : ℝ) ≤ X + 2 * h := Nat.floor_le (by linarith)
            have h2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
            linarith
          exact hsub_le
      _ = h ^ 2 * (2 * h + 1) * log (3 * X) := by ring
  -- Bound `‖J2 (X + 2h) - 2 J2 (X + h) + J2 X‖ ≤ 4 * C_J * X^3 * log X * E`
  have hLHS_bd : ‖J2 (X + 2 * h) - 2 * J2 (X + h) + J2 X‖ ≤ 4 * C_J * X ^ 3 * log X * E := by
    have h0 := hJ2_bd X le_rfl (by linarith)
    have h1 := hJ2_bd (X + h) (by linarith) (by nlinarith)
    have h2 := hJ2_bd (X + 2 * h) (by linarith) (by nlinarith)
    calc ‖J2 (X + 2 * h) - 2 * J2 (X + h) + J2 X‖
        ≤ ‖J2 (X + 2 * h) - 2 * J2 (X + h)‖ + ‖J2 X‖ := norm_add_le _ _
      _ ≤ (‖J2 (X + 2 * h)‖ + ‖2 * J2 (X + h)‖) + ‖J2 X‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖J2 (X + 2 * h)‖ + 2 * ‖J2 (X + h)‖ + ‖J2 X‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ C_J * X ^ 3 * log X * E + 2 * (C_J * X ^ 3 * log X * E) + C_J * X ^ 3 * log X * E := by
          dsimp [J2, E] at h0 h1 h2 ⊢; linarith
      _ = 4 * C_J * X ^ 3 * log X * E := by ring
  -- Deduce `‖∑_{n ≤ X} f n * log n‖ / (X * log X) ≤ (4 C_J + 10) * (E^(1/3) + 1 / log X)`
  have hSlog_bd : ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (n : ℝ) : ℝ) : ℂ)‖ ≤
      (4 * C_J * E / δ ^ 2 + 8 * δ + 4 / X) * (X * log X) := by
    have htri : h ^ 2 * ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (n : ℝ) : ℝ) : ℂ)‖ ≤
        4 * C_J * X ^ 3 * log X * E + h ^ 2 * (2 * h + 1) * log (3 * X) := by
      have hrew : ((h ^ 2 : ℝ) : ℂ) * (∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (n : ℝ) : ℝ) : ℂ)) =
          (J2 (X + 2 * h) - 2 * J2 (X + h) + J2 X) -
          ∑ n ∈ Ioc ⌊X⌋₊ ⌊X + 2 * h⌋₊, fX n * ((log (n : ℝ) : ℝ) : ℂ) * ((W n : ℝ) : ℂ) := by
        rw [hdiff_id]; ring
      have hn1 : ‖((h ^ 2 : ℝ) : ℂ) * (∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (n : ℝ) : ℝ) : ℂ))‖ =
          h ^ 2 * ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (n : ℝ) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h)]
      rw [← hn1, hrew]
      exact (norm_sub_le _ _).trans (add_le_add hLHS_bd htail_bd)
    have hlog3X_le : log (3 * X) ≤ 4 * log X := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      have hlog3 : log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
    have hdiv := div_le_div_of_nonneg_right htri hh2_pos.le
    rw [mul_div_cancel_left₀ _ hh2_pos.ne'] at hdiv
    have hterm1 : 4 * C_J * X ^ 3 * log X * E / h ^ 2 = (4 * C_J * E / δ ^ 2) * (X * log X) := by
      dsimp [h]; field_simp [hδ_pos.ne', hX_pos.ne']
    have hterm2 : h ^ 2 * (2 * h + 1) * log (3 * X) / h ^ 2 ≤ (8 * δ + 4 / X) * (X * log X) := by
      rw [mul_assoc, mul_div_cancel_left₀ _ hh2_pos.ne']
      calc (2 * h + 1) * log (3 * X)
          ≤ (2 * h + 1) * (4 * log X) := mul_le_mul_of_nonneg_left hlog3X_le (by positivity)
        _ = (8 * δ + 4 / X) * (X * log X) := by dsimp [h]; field_simp [hX_pos.ne']; ring
    rw [add_div, hterm1] at hdiv
    linarith
  -- Step 4: Pass from `∑_{n ≤ X} f n * log n` to `∑_{n ≤ X} f n` via `∑_{n ≤ X} log(X / n) ≤ X`
  have hlog_gap : ∑ n ∈ Ioc 0 ⌊X⌋₊, log (X / (n : ℝ)) ≤ X := by
    have hsum_log : ∑ n ∈ Ioc 0 ⌊X⌋₊, log (n : ℝ) ≥
        (⌊X⌋₊ : ℝ) * log (⌊X⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) := by
      -- Induction on `N : ℕ`: `N * log N - N ≤ ∑_{n ∈ Ioc 0 N} log n`
      have hN_ge : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Ioc 0 N, log (n : ℝ) := by
        intro N hN1
        induction N, hN1 using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) by ext x; simp only [mem_Ioc, mem_insert]; omega,
            Finset.sum_insert (by simp only [mem_Ioc]; omega)]
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
          have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
          -- `(m+1) log(m+1) - (m+1) - (m log m - m) = m * log((m+1)/m) + log(m+1) - 1 ≤ m * (1/m) + log(m+1) - 1 = log(m+1)`!
          have hlog_step : (m : ℝ) * log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
            have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by push_cast; field_simp [hm_pos.ne']; ring
            rw [h2] at h1
            calc (m : ℝ) * log (((m + 1 : ℕ) : ℝ) / (m : ℝ))
                ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 hm_pos.le
              _ = 1 := by field_simp [hm_pos.ne']
          rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog_step
          push_cast at hlog_step ⊢
          linarith
      exact hN_ge ⌊X⌋₊ (Nat.floor_pos.2 (by linarith))
    have hfl_pos : (0 : ℝ) < ⌊X⌋₊ := by exact_mod_cast Nat.floor_pos.2 (by linarith)
    have hrew : ∑ n ∈ Ioc 0 ⌊X⌋₊, log (X / (n : ℝ)) =
        (⌊X⌋₊ : ℝ) * log X - ∑ n ∈ Ioc 0 ⌊X⌋₊, log (n : ℝ) := by
      have h1 : ∀ n ∈ Ioc 0 ⌊X⌋₊, log (X / (n : ℝ)) = log X - log (n : ℝ) := fun n hn =>
        Real.log_div hX_pos.ne' (by exact_mod_cast (mem_Ioc.1 hn).1.ne')
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc,
        Nat.sub_zero, nsmul_eq_mul]
    rw [hrew]
    have hdiv_le : (⌊X⌋₊ : ℝ) * log (X / (⌊X⌋₊ : ℝ)) + (⌊X⌋₊ : ℝ) ≤ X := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hX_pos hfl_pos)
      have hmul := mul_le_mul_of_nonneg_left h1 hfl_pos.le
      have hsimp : (⌊X⌋₊ : ℝ) * (X / (⌊X⌋₊ : ℝ) - 1) = X - (⌊X⌋₊ : ℝ) := by field_simp [hfl_pos.ne']
      linarith
    rw [Real.log_div hX_pos.ne' hfl_pos.ne'] at hdiv_le
    linarith
  have hS_bd : ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n‖ / X ≤ 4 * C_J * E / δ ^ 2 + 8 * δ + 4 / X + 1 / log X := by
    have hdecomp : ((log X : ℝ) : ℂ) * (∑ n ∈ Ioc 0 ⌊X⌋₊, f n) =
        (∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (n : ℝ) : ℝ) : ℂ)) +
        ∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (X / (n : ℝ)) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
      rw [Real.log_div hX_pos.ne' hn_pos.ne']; push_cast; ring
    have hgap_norm : ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (X / (n : ℝ)) : ℝ) : ℂ)‖ ≤ X := by
      calc ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n * ((log (X / (n : ℝ)) : ℝ) : ℂ)‖
          ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, ‖f n * ((log (X / (n : ℝ)) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, log (X / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
            have hn_leX : (n : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).1 (mem_Ioc.1 hn).2
            have hlog_nn : 0 ≤ log (X / (n : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).2 hn_leX)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
            exact mul_le_of_le_one_left hlog_nn (hf_le n)
        _ ≤ X := hlog_gap
    have hmul_bd : log X * ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n‖ ≤
        (4 * C_J * E / δ ^ 2 + 8 * δ + 4 / X) * (X * log X) + X := by
      have hn1 : ‖((log X : ℝ) : ℂ) * (∑ n ∈ Ioc 0 ⌊X⌋₊, f n)‖ = log X * ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogX_pos.le]
      rw [← hn1, hdecomp]
      exact (norm_add_le _ _).trans (add_le_add hSlog_bd hgap_norm)
    have hdiv := div_le_div_of_nonneg_right hmul_bd (by positivity : (0 : ℝ) ≤ X * log X)
    have hlhs : log X * ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n‖ / (X * log X) = ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n‖ / X := by
      field_simp [hX_pos.ne', hlogX_pos.ne']
    have hrhs : ((4 * C_J * E / δ ^ 2 + 8 * δ + 4 / X) * (X * log X) + X) / (X * log X) =
        4 * C_J * E / δ ^ 2 + 8 * δ + 4 / X + 1 / log X := by
      field_simp [hX_pos.ne', hlogX_pos.ne']
    linarith
  -- Step 5: Simplify `E / δ² + δ` in terms of `exp(-M/12) + T^(-1/3)`!
  have hE_le2 : E ≤ 2 := by
    have h1 : Real.exp (-M / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
    dsimp [E]; linarith
  have hE_div_δ2 : E / δ ^ 2 ≤ 2 * E ^ ((1 : ℝ) / 3) := by
    by_cases hE1 : E ^ ((1 : ℝ) / 3) ≤ 1
    · have hδ_eq : δ = E ^ ((1 : ℝ) / 3) := min_eq_right hE1
      rw [hδ_eq]
      have hpow : E / (E ^ ((1 : ℝ) / 3)) ^ 2 = E ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (E ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hE_pos.le]
        have h1 : E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
        nth_rw 1 [h1]
        rw [← Real.rpow_sub hE_pos]; norm_num
      rw [hpow]; linarith [Real.rpow_pos_of_pos hE_pos ((1 : ℝ) / 3)]
    · push Not at hE1
      have hδ_eq : δ = 1 := min_eq_left hE1.le
      rw [hδ_eq, one_pow, div_one]
      linarith
  have hδ_le_E : δ ≤ E ^ ((1 : ℝ) / 3) := min_le_right _ _
  have hE13_split : E ^ ((1 : ℝ) / 3) ≤ Real.exp (-M / 12) + T ^ (-(1 : ℝ) / 3) := by
    have h1 : E ≤ 2 * max (Real.exp (-M / 4)) (1 / T) := by
      dsimp [E]; linarith [le_max_left (Real.exp (-M / 4)) (1 / T), le_max_right (Real.exp (-M / 4)) (1 / T)]
    have hsub : (Real.exp (-M / 4) + 1 / T) ^ ((1 : ℝ) / 3) ≤
        (Real.exp (-M / 4)) ^ ((1 : ℝ) / 3) + (1 / T) ^ ((1 : ℝ) / 3) := by
      -- For `a, b ≥ 0`, `(a + b)^(1/3) ≤ a^(1/3) + b^(1/3)` since `(a^(1/3) + b^(1/3))^3 ≥ a + b`!
      set a : ℝ := Real.exp (-M / 4)
      set b : ℝ := 1 / T
      have ha : 0 ≤ a := (Real.exp_pos _).le
      have hb : 0 ≤ b := by positivity
      have hcub : a + b ≤ (a ^ ((1 : ℝ) / 3) + b ^ ((1 : ℝ) / 3)) ^ 3 := by
        have ha3 : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
        have hb3 : (b ^ ((1 : ℝ) / 3)) ^ 3 = b := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
        have ha1 : 0 ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ha _
        have hb1 : 0 ≤ b ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hb _
        nlinarith [sq_nonneg (a ^ ((1 : ℝ) / 3)), sq_nonneg (b ^ ((1 : ℝ) / 3))]
      calc (a + b) ^ ((1 : ℝ) / 3)
          ≤ ((a ^ ((1 : ℝ) / 3) + b ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by linarith) hcub (by norm_num)
        _ = a ^ ((1 : ℝ) / 3) + b ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hexp_13 : (Real.exp (-M / 4)) ^ ((1 : ℝ) / 3) = Real.exp (-M / 12) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hT_13 : (1 / T) ^ ((1 : ℝ) / 3) = T ^ (-(1 : ℝ) / 3) := by
      rw [one_div, Real.inv_rpow (by linarith), show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring,
        Real.rpow_neg (by linarith)]
    rw [← hexp_13, ← hT_13]; exact hsub
  have h4X_le : 4 / X ≤ 4 / log X := by
    have hlog_leX : log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
    exact div_le_div_of_nonneg_left (by norm_num) hlogX_pos hlog_leX
  calc ‖∑ n ∈ Ioc 0 ⌊X⌋₊, f n‖ / X
      ≤ 4 * C_J * (E / δ ^ 2) + 8 * δ + 4 / X + 1 / log X := by
        have : 4 * C_J * E / δ ^ 2 = 4 * C_J * (E / δ ^ 2) := by ring
        linarith
    _ ≤ 4 * C_J * (2 * E ^ ((1 : ℝ) / 3)) + 8 * E ^ ((1 : ℝ) / 3) + 4 / log X + 1 / log X := by
        have hCJ_nn : 0 ≤ 4 * C_J := by positivity
        nlinarith
    _ = (8 * C_J + 8) * E ^ ((1 : ℝ) / 3) + 5 * (1 / log X) := by ring
    _ ≤ (8 * C_J + 8) * (Real.exp (-M / 12) + T ^ (-(1 : ℝ) / 3)) + 5 * (1 / log X) := by
        have hpos : 0 ≤ 8 * C_J + 8 := by positivity
        nlinarith
    _ ≤ C_H * (Real.exp (-M / 12) + T ^ (-(1 : ℝ) / 3) + 1 / log X) := by
        have h1 : 0 ≤ Real.exp (-M / 12) + T ^ (-(1 : ℝ) / 3) := by positivity
        have h2 : 0 ≤ 1 / log X := by positivity
        have hCJ_nn : 0 ≤ C_J := by positivity
        dsimp [C_H]; nlinarith

/-- **Multiplicative Halász Shift Existence Corollary** (the exact analytic engine for Ruzsa's theorem):
There exist absolute constants `U > 0` and `C > 0` such that for ANY multiplicative function
`g : ℕ → ℂ` with `g 1 = 1` and `‖g n‖ ≤ 1`, and ANY `X ≥ 2`, if
`‖∑_{n ≤ X} g n‖ / X ≥ 1/2`, then there exists `u ∈ [-U, U]` with
`∑_{p ≤ X} (1 - Re (g p * p^{-I u})) / p ≤ C`. -/
theorem halasz_multiplicative_exists_shift :
    ∃ U : ℝ, 0 < U ∧ ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → ℂ),
      g 1 = 1 → (∀ a b, 0 < a → 0 < b → a.Coprime b → g (a * b) = g a * g b) →
      (∀ n, ‖g n‖ ≤ 1) → ∀ X : ℝ, 2 ≤ X →
      (1 / 2 : ℝ) ≤ ‖∑ n ∈ Ioc 0 ⌊X⌋₊, g n‖ / X →
      ∃ u ∈ Set.Icc (-U) U,
        ∑ p ∈ Nat.primesLE ⌊X⌋₊,
          (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ) ≤ C := by
  obtain ⟨C_H, hCH_pos, hHalasz⟩ := halasz_completely_multiplicative
  -- Constants for the squarefull convolution `g = h * gtilde`
  set C1 : ℝ := Real.exp 15
  set c0 : ℝ := 2 / (5 * C1)
  have hc0_pos : 0 < c0 := by positivity
  -- Choose `U = max 1 ((4 * C_H / c0)^3)` so `C_H * U^(-1/3) ≤ c0 / 4`
  set U : ℝ := max 1 ((4 * C_H / c0) ^ 3)
  have hU_ge1 : 1 ≤ U := le_max_left _ _
  have hU_pos : 0 < U := by linarith
  -- Choose threshold `X0 = max 16 (max ((10 * C1)^8) (Real.exp (8 * C_H / c0)))`
  set X0 : ℝ := max 16 (max ((10 * C1) ^ 8) (Real.exp (8 * C_H / c0)))
  -- Choose `M0 = max 0 (12 * log (4 * C_H / c0)) + 1` so `C_H * exp (-M0 / 12) < c0 / 4`
  set M0 : ℝ := max 0 (12 * log (4 * C_H / c0)) + 1
  -- Total constant `C` absorbs `M0 + 200` for `X ≥ X0` and `2 * X0` for `X < X0`
  set C : ℝ := max (M0 + 200) (2 * X0)
  refine ⟨U, hU_pos, C, by positivity, ?_⟩
  intro g hg1 hg_mul hg_le X hX hmean
  -- Case 1: `X < X0` — take `u = 0` and bound trivially by `2 * X0`
  by_cases hXsmall : X < X0
  · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    have hle_X0 : ∑ p ∈ Nat.primesLE ⌊X⌋₊,
        (1 - (g p * ((p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ))))).re) / (p : ℝ) ≤ 2 * X0 := by
      calc ∑ p ∈ Nat.primesLE ⌊X⌋₊,
            (1 - (g p * ((p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ))))).re) / (p : ℝ)
          ≤ ∑ _p ∈ Nat.primesLE ⌊X⌋₊, (2 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
            have hre : -1 ≤ (g p * ((p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ))))).re := by
              have h1 := (abs_le.1 (Complex.abs_re_le_norm (g p * ((p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ))))))).1
              have h2 : ‖g p * ((p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ))))‖ ≤ 1 := by
                rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
                  Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp [hg_le p]
              linarith
            have hdiv : (1 - (g p * ((p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ))))).re) / (p : ℝ) ≤ 2 / (p : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
            have h2p : (2 : ℝ) / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
            linarith
        _ = ((Nat.primesLE ⌊X⌋₊).card : ℝ) * 2 := by simp
        _ ≤ (⌊X⌋₊ : ℝ) * 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            have hsub : Nat.primesLE ⌊X⌋₊ ⊆ Ioc 0 ⌊X⌋₊ := fun p hp =>
              mem_Ioc.2 ⟨(Nat.mem_primesLE.1 hp).2.pos, (Nat.mem_primesLE.1 hp).1⟩
            have hc := Finset.card_le_card hsub
            rw [Nat.card_Ioc, Nat.sub_zero] at hc
            exact_mod_cast hc
        _ ≤ X * 2 := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by norm_num)
        _ ≤ 2 * X0 := by linarith
    exact hle_X0.trans (le_max_right _ _)
  -- Case 2: `X0 ≤ X`
  push Not at hXsmall
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hXsmall
  have hX_pos : 0 < X := by linarith
  -- Define completely multiplicative `gtilde` agreeing with `g` on primes, and squarefull `h` with `g = h * gtilde`
  let gtilde : ℕ → ℂ := fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, (g p) ^ (n.factorization p)
  let h : ℕ → ℂ := fun d => if d = 0 then 0 else
    ∏ p ∈ d.primeFactors,
      if d.factorization p = 1 then 0 else g (p ^ d.factorization p) - g p * g (p ^ (d.factorization p - 1))
  have hgtilde1 : gtilde 1 = 1 := by simp [gtilde]
  have hgtilde_le : ∀ n, ‖gtilde n‖ ≤ 1 := fun n => by
    dsimp [gtilde]; split_ifs
    · simp
    · rw [norm_prod]
      refine real_prod_le_one n.primeFactors _ (fun _ _ => norm_nonneg _) (fun p _ => ?_)
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg_le p)
  have hgtilde_prime : ∀ p : ℕ, p.Prime → gtilde p = g p := fun p hp => by
    dsimp [gtilde]; simp [hp.ne_zero, hp.primeFactors, hp.factorization_self]
  have hgtilde_mul : ∀ a b, 0 < a → 0 < b → gtilde (a * b) = gtilde a * gtilde b := by
    intro a b ha hb
    dsimp [gtilde]
    simp only [(Nat.mul_pos ha hb).ne', ha.ne', hb.ne', ite_false]
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    have hfac : ∀ p, (a * b).factorization p = a.factorization p + b.factorization p := fun p => by
      rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    simp_rw [hfac, pow_add, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_subset Finset.subset_union_left (fun p _ hpnot => by
        have : a.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
        simp [this])]
    · rw [← Finset.prod_subset Finset.subset_union_right (fun p _ hpnot => by
        have : b.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
        simp [this])]
  have hgtilde_prime_pow : ∀ p k, p.Prime → gtilde (p ^ k) = (g p) ^ k := by
    intro p k hp
    induction k with
    | zero => simpa using hgtilde1
    | succ k ih => rw [pow_succ, pow_succ, hgtilde_mul (p ^ k) p (pow_pos hp.pos k) hp.pos, ih, hgtilde_prime p hp]
  have hh_mul : ∀ a b, 0 < a → 0 < b → a.Coprime b → h (a * b) = h a * h b := by
    intro a b ha hb hcop
    dsimp [h]
    simp only [(Nat.mul_pos ha hb).ne', ha.ne', hb.ne', ite_false]
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp_ndvd : ¬ p ∣ b := fun hd =>
        Finset.disjoint_left.1 hcop.disjoint_primeFactors hp
          (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, hd, hb.ne'⟩)
      rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd, add_zero]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp_ndvd : ¬ p ∣ a := fun hd =>
        Finset.disjoint_right.1 hcop.disjoint_primeFactors hp
          (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, hd, ha.ne'⟩)
      rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd, zero_add]
  have hh_prime_pow : ∀ p k, p.Prime →
      h (p ^ k) = if k = 0 then 1 else if k = 1 then 0 else g (p ^ k) - g p * g (p ^ (k - 1)) := by
    intro p k hp
    rcases k with _ | _ | k
    · simp [h]
    · dsimp [h]; simp [hp.ne_zero, hp.primeFactors, hp.factorization_self]
    · dsimp [h]
      have hne : p ^ (k + 2) ≠ 0 := pow_ne_zero _ hp.ne_zero
      rw [ite_eq_right hne, Nat.primeFactors_pow p (by omega), hp.primeFactors,
        Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
      have h1 : k + 1 + 1 ≠ 1 := by omega
      rw [ite_eq_right h1]
      rfl
  -- Convolution identity: `g n = ∑ d ∈ n.divisors, h d * gtilde (n / d)` for all `n > 0`
  have hconv : ∀ n, 0 < n → g n = ∑ d ∈ n.divisors, h d * gtilde (n / d) := by
    intro n hn
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [h, hg1, hgtilde1]
    | prime_pow p k hp hk =>
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      -- Induction on `k`: telescoping sum `1 * g(p)^k + 0 + ∑_{j=2}^k (g(p^j) - g(p) g(p^{j-1})) g(p)^{k-j} = g(p^k)`
      have htele : ∀ m : ℕ, 1 ≤ m →
          ∑ j ∈ range (m + 1), h (p ^ j) * gtilde (p ^ m / p ^ j) = g (p ^ m) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          have h0 : h 1 = 1 := by simp [h]
          have h1 : h p = 0 := by simpa using hh_prime_pow p 1 hp
          simp only [pow_zero, pow_one, Nat.div_one, Nat.div_self hp.pos,
            h0, h1, hgtilde_prime p hp, hgtilde1]
          ring
        | succ m hm ih =>
          rw [Finset.sum_range_succ]
          have hlast : h (p ^ (m + 1)) * gtilde (p ^ (m + 1) / p ^ (m + 1)) =
              g (p ^ (m + 1)) - g p * g (p ^ m) := by
            rw [Nat.div_self (pow_pos hp.pos _), hgtilde1, mul_one, hh_prime_pow p (m + 1) hp]
            have h0 : m + 1 ≠ 0 := by omega
            have h1 : m + 1 ≠ 1 := by omega
            rw [ite_eq_right h0, ite_eq_right h1, Nat.add_sub_cancel]
          have hprev : ∑ j ∈ range (m + 1), h (p ^ j) * gtilde (p ^ (m + 1) / p ^ j) =
              g p * ∑ j ∈ range (m + 1), h (p ^ j) * gtilde (p ^ m / p ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_le : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
            rw [Nat.pow_div (by omega) hp.pos, Nat.pow_div hj_le hp.pos,
              show m + 1 - j = (m - j) + 1 by omega, pow_succ,
              hgtilde_mul _ _ (pow_pos hp.pos _) hp.pos, hgtilde_prime p hp]
            ring
          rw [hprev, ih, hlast]; ring
      exact (htele k hk).symm
    | coprime a b ha1 hb1 hcop iha ihb =>
      have ha : 0 < a := by omega
      have hb : 0 < b := by omega
      rw [hg_mul a b ha hb hcop, iha ha, ihb hb, Finset.sum_mul_sum, ← Finset.sum_product']
      -- Bijection `a.divisors ×ˢ b.divisors ≃ (a * b).divisors`
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        exact Nat.mem_divisors.2 ⟨mul_dvd_mul hp.1.1 hp.2.1, (Nat.mul_pos ha hb).ne'⟩
      · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
        rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
        have h1 : u₁.Coprime v₂ := hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
        have h2 : u₂.Coprime v₁ := hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
        have hu : u₁ = u₂ := Nat.dvd_antisymm
          (h1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right u₁ v₁))
          (h2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right u₂ v₂))
        have hv : v₁ = v₂ := Nat.dvd_antisymm
          (h2.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left v₁ u₁))
          (h1.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left v₂ u₂))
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
            have hu_d : u ∣ d := Nat.gcd_dvd_left d a
            have hcop_da : (d / u).Coprime (a / u) :=
              Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d ha)
            have hdiv_dvd : d / u ∣ (a / u) * b := by
              have h1 : u * (d / u) ∣ u * ((a / u) * b) := by
                rw [Nat.mul_div_cancel' hu_d, ← mul_assoc, Nat.mul_div_cancel' hu_dvd]; exact hd.1
              exact (Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right d ha)).1 h1
            have hdu_v : d / u ∣ v := Nat.dvd_gcd (Nat.div_dvd_of_dvd hu_d) (hcop_da.dvd_of_dvd_mul_left hdiv_dvd)
            calc d = u * (d / u) := (Nat.mul_div_cancel' hu_d).symm
              _ ∣ u * v := mul_dvd_mul_left u hdu_v
          exact Nat.dvd_antisymm hd1 hd2
        exact ⟨(u, v), mem_product.2 ⟨Nat.mem_divisors.2 ⟨hu_dvd, ha.ne'⟩, Nat.mem_divisors.2 ⟨hv_dvd, hb.ne'⟩⟩, hmul_eq⟩
      · rintro ⟨u, v⟩ hp
        rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hp.1.1 ha
        have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hp.2.1 hb
        have hcop_uv : u.Coprime v := hcop.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hp.2.1
        have hau_pos : 0 < a / u := Nat.div_pos (Nat.le_of_dvd ha hp.1.1) hu_pos
        have hbv_pos : 0 < b / v := Nat.div_pos (Nat.le_of_dvd hb hp.2.1) hv_pos
        rw [hh_mul u v hu_pos hv_pos hcop_uv, Nat.mul_div_mul_comm hp.1.1 hp.2.1,
          hgtilde_mul (a / u) (b / v) hau_pos hbv_pos]
        ring
  -- Bound `∑_{d ≤ ⌊X⌋₊} ‖h d‖ / d^(3/4) ≤ C1 = exp 15` via `tsum_smooth_eq_prod_tsum`
  have hh_sum_34 : ∑ d ∈ Ioc 0 ⌊X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4) ≤ C1 := by
    set S := Nat.primesLE ⌊X⌋₊
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
    let α : ℕ → ℕ → ℂ := fun p k =>
      if k = 0 then 1 else if k = 1 then 0 else ((2 / (p : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) : ℝ) : ℂ)
    have hα_sum : ∀ p ∈ S, Summable (fun k : ℕ => ‖α p k‖) := fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
      have hlt : ((p : ℝ) ^ (-(3 : ℝ) / 4)) < 1 := by
        rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg (by linarith), inv_lt_one_iff₀]
        exact Or.inr (Real.one_lt_rpow (by linarith) (by norm_num))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by positivity) hlt).mul_left 2)
      dsimp [α]
      split_ifs with h0 h1
      · subst h0; simp
      · simp; positivity
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← Real.rpow_natCast ((p : ℝ) ^ (-(3 : ℝ) / 4)) k, ← Real.rpow_mul (by linarith),
          show -(3 : ℝ) / 4 * (k : ℝ) = -((3 : ℝ) / 4 * (k : ℝ)) by ring,
          Real.rpow_neg (by linarith), div_eq_mul_inv]
    obtain ⟨hsm_norm, hsm_eq⟩ := tsum_smooth_eq_prod_tsum S hS_pr α (fun _ _ => by simp [α]) hα_sum
    have hterm_le : ∀ d ∈ Ioc 0 ⌊X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4) ≤
        (if IsSmooth S d then ∏ p ∈ S, α p (d.factorization p) else 0).re := by
      intro d hd
      rw [mem_Ioc] at hd
      have hsm : IsSmooth S d :=
        ⟨hd.1, fun p hp => Nat.mem_primesLE.2
          ⟨(Nat.le_of_dvd hd.1 (Nat.dvd_of_mem_primeFactors hp)).trans hd.2, Nat.prime_of_mem_primeFactors hp⟩⟩
      simp only [hsm, ite_true]
      have hα_real : ∀ p k, α p k = (((if k = 0 then (1 : ℝ) else if k = 1 then 0 else (2 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))) : ℝ) : ℂ) := by
        intro p k; dsimp [α]; split_ifs <;> simp
      simp_rw [hα_real, ← Complex.ofReal_prod, Complex.ofReal_re]
      have hsub : d.primeFactors ⊆ S := fun p hp => hsm.2 p hp
      rw [← Finset.prod_subset hsub (fun p _ hpnot => by
        have : d.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
        simp [this])]
      -- Rewrite `d^(3/4) = ∏_{p ∈ d.primeFactors} p^(3/4 * v_p(d))`
      have hd_rpow : (d : ℝ) ^ ((3 : ℝ) / 4) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ ((3 : ℝ) / 4 * (d.factorization p : ℝ)) := by
        have hfac : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
          have := Nat.prod_factorization_pow_eq_self hd.1.ne'
          have h1 : ∏ p ∈ d.primeFactors, p ^ (d.factorization p) = d := by
            simpa [Nat.support_factorization, Finsupp.prod] using this
          nth_rw 1 [← h1]; push_cast; rfl
        have hprod_rpow : ∀ (T : Finset ℕ) (f : ℕ → ℝ) (r : ℝ),
            (∀ p ∈ T, 0 ≤ f p) → (∏ p ∈ T, f p) ^ r = ∏ p ∈ T, (f p) ^ r := by
          intro T f r hf
          induction T using Finset.induction_on with
          | empty => simp
          | @insert q T hqT ih =>
            rw [Finset.prod_insert hqT, Finset.prod_insert hqT,
              Real.mul_rpow (hf q (mem_insert_self q T)) (Finset.prod_nonneg fun p hp => hf p (mem_insert_of_mem hp)),
              ih (fun p hp => hf p (mem_insert_of_mem hp))]
        rw [hfac, hprod_rpow _ _ _ (fun _ _ => by positivity)]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity), mul_comm]
      dsimp [h]; simp only [hd.1.ne', ite_false, norm_prod, hd_rpow, ← Finset.prod_div_distrib]
      refine real_prod_le_prod d.primeFactors _ _ (fun _ _ => by positivity) fun p hp => ?_
      have hk_pos : d.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
      simp only [hk_pos, ite_false]
      split_ifs with h1
      · simp
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc ‖g (p ^ d.factorization p) - g p * g (p ^ (d.factorization p - 1))‖
            ≤ ‖g (p ^ d.factorization p)‖ + ‖g p * g (p ^ (d.factorization p - 1))‖ := norm_sub_le _ _
          _ ≤ 1 + 1 * 1 := by rw [norm_mul]; exact add_le_add (hg_le _) (mul_le_mul (hg_le _) (hg_le _) (norm_nonneg _) zero_le_one)
          _ = 2 := by norm_num
    have hre_nn : ∀ n : ℕ, 0 ≤ (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re := fun n => by
      split_ifs
      · have hα_real : ∀ p k, α p k = (((if k = 0 then (1 : ℝ) else if k = 1 then 0 else (2 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))) : ℝ) : ℂ) := by
          intro p k; dsimp [α]; split_ifs <;> simp
        simp_rw [hα_real, ← Complex.ofReal_prod, Complex.ofReal_re]
        exact Finset.prod_nonneg fun p _ => by split_ifs <;> positivity
      · simp
    have hre_summ : Summable (fun n : ℕ => (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re) :=
      Complex.reCLM.summable (Summable.of_norm hsm_norm)
    have hle_prod : ∑ d ∈ Ioc 0 ⌊X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4) ≤ ‖∏ p ∈ S, ∑' k : ℕ, α p k‖ := by
      have hmap := Complex.reCLM.map_tsum (Summable.of_norm hsm_norm)
      change (∑' n : ℕ, if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re =
        ∑' n : ℕ, (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re at hmap
      calc ∑ d ∈ Ioc 0 ⌊X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4)
          ≤ ∑ d ∈ Ioc 0 ⌊X⌋₊, (if IsSmooth S d then ∏ p ∈ S, α p (d.factorization p) else 0).re :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑' n : ℕ, (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re :=
            hre_summ.sum_le_tsum _ (fun n _ => hre_nn n)
        _ = (∏ p ∈ S, ∑' k : ℕ, α p k).re := by rw [← hmap, hsm_eq]
        _ ≤ ‖∏ p ∈ S, ∑' k : ℕ, α p k‖ := Complex.re_le_norm _
    -- Bound each factor `‖∑' k, α p k‖ ≤ 1 + 5 / p^(3/2) ≤ exp (5 / p^(3/2))`
    have hfac_bd : ∀ p ∈ S, ‖∑' k : ℕ, α p k‖ ≤ Real.exp (5 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      set r : ℝ := (p : ℝ) ^ (-(3 : ℝ) / 4)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
      have hr_le : r ≤ 3 / 5 := by
        -- `r^4 = p^(-3) ≤ 1/8 < 81/625 = (3/5)^4`
        have hr4 : r ^ 4 ≤ (3 / 5 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hp_pos.le,
            show -(3 : ℝ) / 4 * (4 : ℕ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
            Real.rpow_natCast]
          have h1 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
            have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
            nlinarith
          have h2 : ((p : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h1
          linarith [show (3 / 5 : ℝ) ^ 4 = 81 / 625 by norm_num]
        have hsq : (r ^ 2) ^ 2 ≤ ((3 / 5 : ℝ) ^ 2) ^ 2 := by linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring, show ((3 / 5 : ℝ) ^ 2) ^ 2 = (3 / 5 : ℝ) ^ 4 by ring]
        exact le_of_sq_le_sq (le_of_sq_le_sq hsq (by norm_num)) (by norm_num)
      have hsum_norm : ‖∑' k : ℕ, α p k‖ ≤ 1 + 2 * (r ^ 2 / (1 - r)) := by
        have h1 : ‖∑' k : ℕ, α p k‖ ≤ ∑' k : ℕ, ‖α p k‖ := norm_tsum_le_tsum_norm (hα_sum p hp)
        refine h1.trans ?_
        have hsplit1 : ∑' k : ℕ, ‖α p k‖ = ‖α p 0‖ + ∑' k : ℕ, ‖α p (k + 1)‖ :=
          (hα_sum p hp).tsum_eq_zero_add
        have hsplit2 : ∑' k : ℕ, ‖α p (k + 1)‖ = ‖α p 1‖ + ∑' k : ℕ, ‖α p (k + 2)‖ :=
          ((summable_nat_add_iff 1).2 (hα_sum p hp)).tsum_eq_zero_add
        rw [hsplit1, hsplit2]
        have h0 : ‖α p 0‖ = 1 := by simp [α]
        have h1' : ‖α p 1‖ = 0 := by simp [α]
        rw [h0, h1', zero_add]
        have hgeom : ∑' k : ℕ, ‖α p (k + 2)‖ = 2 * (r ^ 2 / (1 - r)) := by
          have hterm : ∀ k : ℕ, ‖α p (k + 2)‖ = (2 * r ^ 2) * r ^ k := fun k => by
            dsimp [α, r]
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
              ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ k, ← Real.rpow_mul hp_pos.le,
              ← Real.rpow_mul hp_pos.le, mul_assoc, ← Real.rpow_add hp_pos, div_eq_mul_inv,
              ← Real.rpow_neg hp_pos.le]
            congr 2; push_cast; ring
          simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith : r < 1)]
          ring
        rw [hgeom]
      have hr2_eq : r ^ 2 = 1 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          show -(3 : ℝ) / 4 * (2 : ℕ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hp_pos.le, one_div]
      have hle_exp : 1 + 2 * (r ^ 2 / (1 - r)) ≤ Real.exp (5 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
        have h5 : 2 * (r ^ 2 / (1 - r)) ≤ 5 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [hr2_eq]
          have h1mr : (2 : ℝ) / 5 ≤ 1 - r := by linarith
          have hinv : (1 - r)⁻¹ ≤ 5 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)))
          calc 2 * (1 / (p : ℝ) ^ ((3 : ℝ) / 2) / (1 - r))
              = 2 * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) * (1 - r)⁻¹ := by ring
            _ ≤ 2 * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) * (5 / 2) := hmul
            _ = 5 / (p : ℝ) ^ ((3 : ℝ) / 2) := by ring
        linarith [Real.add_one_le_exp (5 / (p : ℝ) ^ ((3 : ℝ) / 2))]
      exact hsum_norm.trans hle_exp
    -- Bound `∑_{p ∈ S} 5 / p^(3/2) ≤ 15` via `1 / k^(3/2) ≤ 2 / √(k - 1) - 2 / √k` for `k ≥ 2`!
    have hsum32 : ∑ p ∈ S, 5 / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ 15 := by
      have hN2 : 2 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX_pos.le).2 (by norm_num; linarith)
      have hsub : S ⊆ Icc 2 ⌊X⌋₊ := fun p hp => by
        rw [Nat.mem_primesLE] at hp; exact mem_Icc.2 ⟨hp.2.two_le, hp.1⟩
      have htele_eq : ∀ m : ℕ, 2 ≤ m →
          ∑ k ∈ Icc 2 m, (2 / √((k - 1 : ℕ) : ℝ) - 2 / √(k : ℝ)) = 2 - 2 / √(m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
            Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
          simp only [Nat.add_sub_cancel]; ring
      have hstep : ∀ k ∈ Icc 2 ⌊X⌋₊, 1 / (k : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 / √((k - 1 : ℕ) : ℝ) - 2 / √(k : ℝ) := by
        intro k hk
        have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
        have hk_pos : (0 : ℝ) < k := by positivity
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hrhs : 2 / √((k - 1 : ℕ) : ℝ) - 2 / √(k : ℝ) =
            2 / (√((k - 1 : ℕ) : ℝ) * √(k : ℝ) * (√(k : ℝ) + √((k - 1 : ℕ) : ℝ))) := by
          have hdiff : √(k : ℝ) - √((k - 1 : ℕ) : ℝ) = 1 / (√(k : ℝ) + √((k - 1 : ℕ) : ℝ)) := by
            have hne : √(k : ℝ) + √((k - 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [eq_div_iff hne]
            have hsq : (√(k : ℝ) - √((k - 1 : ℕ) : ℝ)) * (√(k : ℝ) + √((k - 1 : ℕ) : ℝ)) =
                (k : ℝ) - ((k - 1 : ℕ) : ℝ) := by
              nlinarith [Real.mul_self_sqrt hk_pos.le, Real.mul_self_sqrt hk1_pos.le]
            rw [hsq, hcast]; ring
          have hne1 : √((k - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk1_pos).ne'
          have hne2 : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk_pos).ne'
          have hne3 : √(k : ℝ) + √((k - 1 : ℕ) : ℝ) ≠ 0 := by positivity
          calc 2 / √((k - 1 : ℕ) : ℝ) - 2 / √(k : ℝ)
              = 2 * (√(k : ℝ) - √((k - 1 : ℕ) : ℝ)) / (√((k - 1 : ℕ) : ℝ) * √(k : ℝ)) := by
                field_simp [hne1, hne2]
            _ = 2 / (√((k - 1 : ℕ) : ℝ) * √(k : ℝ) * (√(k : ℝ) + √((k - 1 : ℕ) : ℝ))) := by
                rw [hdiff]; field_simp [hne1, hne2, hne3]
        rw [hrhs]
        have hk32 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * √(k : ℝ) := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        have hden : √((k - 1 : ℕ) : ℝ) * √(k : ℝ) * (√(k : ℝ) + √((k - 1 : ℕ) : ℝ)) ≤ 2 * ((k : ℝ) * √(k : ℝ)) := by
          have hle : √((k - 1 : ℕ) : ℝ) ≤ √(k : ℝ) := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
          have hsq : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          have h1 : √((k - 1 : ℕ) : ℝ) * √(k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.sqrt_nonneg (k : ℝ)]
          have h2 : √(k : ℝ) + √((k - 1 : ℕ) : ℝ) ≤ 2 * √(k : ℝ) := by linarith
          have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith
        rw [hk32, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 := by
        calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2)
            ≤ ∑ k ∈ Icc 2 ⌊X⌋₊, (1 : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑ k ∈ Icc 2 ⌊X⌋₊, (2 / √((k - 1 : ℕ) : ℝ) - 2 / √(k : ℝ)) := Finset.sum_le_sum hstep
          _ = 2 - 2 / √(⌊X⌋₊ : ℝ) := htele_eq ⌊X⌋₊ hN2
          _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 2 / √(⌊X⌋₊ : ℝ) by positivity]
      have h5 : ∑ p ∈ S, 5 / (p : ℝ) ^ ((3 : ℝ) / 2) = 5 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      linarith
    refine hle_prod.trans ?_
    rw [norm_prod]
    calc ∏ p ∈ S, ‖∑' k : ℕ, α p k‖
        ≤ ∏ p ∈ S, Real.exp (5 / (p : ℝ) ^ ((3 : ℝ) / 2)) :=
          real_prod_le_prod S _ _ (fun _ _ => norm_nonneg _) hfac_bd
      _ = Real.exp (∑ p ∈ S, 5 / (p : ℝ) ^ ((3 : ℝ) / 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 15 := Real.exp_le_exp.2 hsum32
  -- Step 2: Use `∑_{n ≤ X} g n = ∑_{d ≤ X} h d * ∑_{m ≤ X / d} gtilde m` to find `d ≤ √X` with large mean of `gtilde`
  have hsum_conv : ∑ n ∈ Ioc 0 ⌊X⌋₊, g n =
      ∑ d ∈ Ioc 0 ⌊X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m := by
    calc ∑ n ∈ Ioc 0 ⌊X⌋₊, g n
        = ∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ d ∈ n.divisors, h d * gtilde (n / d) :=
          Finset.sum_congr rfl fun n hn => hconv n (mem_Ioc.1 hn).1
      _ = ∑ d ∈ Ioc 0 ⌊X⌋₊, ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, h d * gtilde m := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
          · rintro ⟨n, d⟩ hp
            simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at hp ⊢
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 hp.1.1
            have hd_le : d ≤ ⌊X⌋₊ := (Nat.le_of_dvd hp.1.1 hp.2.1).trans hp.1.2
            have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hp.1.1 hp.2.1) hd_pos
            have hm_le : n / d ≤ ⌊X / (d : ℝ)⌋₊ := by
              rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
              have hn_le : (n : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).1 hp.1.2
              have hmul : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
                exact_mod_cast Nat.div_mul_cancel hp.2.1
              linarith
            exact ⟨⟨hd_pos, hd_le⟩, ⟨hm_pos, hm_le⟩⟩
          · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            obtain ⟨rfl, hdiv⟩ := heq
            simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at hp₁ hp₂
            have hn : n₁ = n₂ := by
              rw [← Nat.div_mul_cancel hp₁.2.1, ← Nat.div_mul_cancel hp₂.2.1, hdiv]
            subst hn; rfl
          · rintro ⟨d, m⟩ hp
            simp only [mem_sigma, mem_Ioc] at hp
            have hdm_pos : 0 < d * m := Nat.mul_pos hp.1.1 hp.2.1
            have hdm_le : d * m ≤ ⌊X⌋₊ := by
              rw [Nat.le_floor_iff hX_pos.le]
              have hm_le : (m : ℝ) ≤ X / (d : ℝ) := (Nat.le_floor_iff (by positivity)).1 hp.2.2
              have hd_pos : (0 : ℝ) < d := by exact_mod_cast hp.1.1
              have := (le_div_iff₀ hd_pos).1 hm_le
              push_cast; linarith
            refine ⟨⟨d * m, d⟩, ?_, ?_⟩
            · simp only [mem_sigma, mem_Ioc, Nat.mem_divisors]
              exact ⟨⟨hdm_pos, hdm_le⟩, dvd_mul_right d m, hdm_pos.ne'⟩
            · simp [Nat.mul_div_cancel_left m hp.1.1]
          · rintro ⟨n, d⟩ _; rfl
      _ = ∑ d ∈ Ioc 0 ⌊X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m := by
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  -- Split `d ≤ ⌊√X⌋₊` vs `d > ⌊√X⌋₊`
  have hlarge_d : ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d‖ / (d : ℝ) ≤ 1 / 10 := by
    have hX_big : (10 * C1) ^ 8 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXsmall
    have hX18 : 10 * C1 ≤ X ^ ((1 : ℝ) / 8) := by
      have h1 : ((10 * C1) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) ≤ X ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hX_big (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
    have hterm : ∀ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d‖ / (d : ℝ) ≤
        (1 / X ^ ((1 : ℝ) / 8)) * (‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4)) := by
      intro d hd
      rw [mem_Ioc] at hd
      have hd_gt : √X < (d : ℝ) := (Nat.lt_floor_add_one (√X)).trans_le (by exact_mod_cast hd.1)
      have hd_pos : (0 : ℝ) < d := (Real.sqrt_pos.2 hX_pos).trans hd_gt
      have hd14 : X ^ ((1 : ℝ) / 8) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (√X) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hd_gt.le (by norm_num)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le] at h1; norm_num at h1; exact h1
      have hd_split : (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hd_pos]; norm_num
      nth_rw 1 [hd_split]
      rw [show (1 : ℝ) / X ^ ((1 : ℝ) / 8) * (‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4)) =
        ‖h d‖ / (X ^ ((1 : ℝ) / 8) * (d : ℝ) ^ ((3 : ℝ) / 4)) by ring]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right hd14 (by positivity))
    calc ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d‖ / (d : ℝ)
        ≤ ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, (1 / X ^ ((1 : ℝ) / 8)) * (‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4)) :=
          Finset.sum_le_sum hterm
      _ = (1 / X ^ ((1 : ℝ) / 8)) * ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / X ^ ((1 : ℝ) / 8)) * ∑ d ∈ Ioc 0 ⌊X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd => mem_Ioc.2 ⟨by have := (mem_Ioc.1 hd).1; omega, (mem_Ioc.1 hd).2⟩)
            fun _ _ _ => by positivity
      _ ≤ (1 / X ^ ((1 : ℝ) / 8)) * C1 := mul_le_mul_of_nonneg_left hh_sum_34 (by positivity)
      _ ≤ (1 / (10 * C1)) * C1 := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) hX18) (by positivity)
      _ = 1 / 10 := by field_simp [(by positivity : C1 ≠ 0)]
  have hsmall_h : ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ / (d : ℝ) ≤ C1 := by
    have hsub : Ioc 0 ⌊√X⌋₊ ⊆ Ioc 0 ⌊X⌋₊ := fun d hd => by
      rw [mem_Ioc] at hd ⊢
      exact ⟨hd.1, hd.2.trans (Nat.floor_mono (by
        have h1 : 1 ≤ √X := (Real.le_sqrt zero_le_one hX_pos.le).2 (by linarith)
        nlinarith [Real.mul_self_sqrt hX_pos.le]))⟩
    calc ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ / (d : ℝ)
        ≤ ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Ioc.1 hd).1
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (by calc (d : ℝ) ^ ((3 : ℝ) / 4) ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
                  _ = (d : ℝ) := Real.rpow_one _)
      _ ≤ ∑ d ∈ Ioc 0 ⌊X⌋₊, ‖h d‖ / (d : ℝ) ^ ((3 : ℝ) / 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C1 := hh_sum_34
  -- Existence of `d ∈ Ioc 0 ⌊√X⌋₊` with `c0 ≤ ‖∑_{m ≤ X/d} gtilde m‖ / (X / d)`
  have hex_d : ∃ d ∈ Ioc 0 ⌊√X⌋₊, c0 ≤ ‖∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ / (X / (d : ℝ)) := by
    by_contra hnone
    push Not at hnone
    have hsplit_Ioc : Ioc 0 ⌊X⌋₊ = Ioc 0 ⌊√X⌋₊ ∪ Ioc ⌊√X⌋₊ ⌊X⌋₊ := by
      have hle : ⌊√X⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by
        have h1 : 1 ≤ √X := (Real.le_sqrt zero_le_one hX_pos.le).2 (by linarith)
        nlinarith [Real.mul_self_sqrt hX_pos.le])
      ext d; simp only [mem_Ioc, mem_union]; omega
    have hdisj : Disjoint (Ioc 0 ⌊√X⌋₊) (Ioc ⌊√X⌋₊ ⌊X⌋₊) := by
      rw [Finset.disjoint_left]; intro d h1 h2; rw [mem_Ioc] at h1 h2; omega
    have hbound : ‖∑ n ∈ Ioc 0 ⌊X⌋₊, g n‖ / X < 1 / 2 := by
      rw [hsum_conv, hsplit_Ioc, Finset.sum_union hdisj]
      have hpart1 : ‖∑ d ∈ Ioc 0 ⌊√X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ / X < 2 / 5 := by
        have hne : (Ioc 0 ⌊√X⌋₊).Nonempty := ⟨1, mem_Ioc.2 ⟨zero_lt_one, Nat.floor_pos.2
          ((Real.le_sqrt zero_le_one hX_pos.le).2 (by linarith))⟩⟩
        have h1 : ‖∑ d ∈ Ioc 0 ⌊√X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ ≤
            ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ * ‖∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ := by
          calc _ ≤ ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
        have h2 : ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ * ‖∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ <
            c0 * X * ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_lt_sum (fun d hd => ?_) ⟨1, hne.choose_spec |> fun _ =>
            mem_Ioc.2 ⟨zero_lt_one, Nat.floor_pos.2 ((Real.le_sqrt zero_le_one hX_pos.le).2 (by linarith))⟩, ?_⟩
          · have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.1 hd).1
            have hlt := (div_lt_iff₀ (div_pos hX_pos hd_pos)).1 (hnone d hd)
            have hmul := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg (h d))
            linarith [show c0 * X * (‖h d‖ / (d : ℝ)) = ‖h d‖ * (c0 * (X / (d : ℝ))) by ring]
          · have h1m : 1 ∈ Ioc 0 ⌊√X⌋₊ :=
              mem_Ioc.2 ⟨zero_lt_one, Nat.floor_pos.2 ((Real.le_sqrt zero_le_one hX_pos.le).2 (by linarith))⟩
            have h1_lt := hnone 1 h1m
            simp only [Nat.cast_one, div_one] at h1_lt
            have hlt := (div_lt_iff₀ hX_pos).1 h1_lt
            have hh1 : ‖h 1‖ = 1 := by simp [h]
            simp only [Nat.cast_one, div_one, hh1, one_mul, mul_one]
            exact hlt
        calc ‖∑ d ∈ Ioc 0 ⌊√X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ / X
            < (c0 * X * ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ / (d : ℝ)) / X :=
              div_lt_div_of_pos_right (h1.trans_lt h2) hX_pos
          _ = c0 * ∑ d ∈ Ioc 0 ⌊√X⌋₊, ‖h d‖ / (d : ℝ) := by field_simp [hX_pos.ne']
          _ ≤ c0 * C1 := mul_le_mul_of_nonneg_left hsmall_h hc0_pos.le
          _ = 2 / 5 := by dsimp [c0]; field_simp [(by positivity : C1 ≠ 0)]
      have hpart2 : ‖∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ / X ≤ 1 / 10 := by
        have h1 : ‖∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ ≤
            X * ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d‖ / (d : ℝ) := by
          rw [Finset.mul_sum]
          calc _ ≤ ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ := norm_sum_le _ _
            _ ≤ ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, X * (‖h d‖ / (d : ℝ)) := by
                refine Finset.sum_le_sum fun d hd => ?_
                rw [norm_mul]
                have hm_le : ‖∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖ ≤ X / (d : ℝ) := by
                  calc _ ≤ ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, ‖gtilde m‖ := norm_sum_le _ _
                    _ ≤ ∑ _m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, (1 : ℝ) := Finset.sum_le_sum fun m _ => hgtilde_le m
                    _ = (⌊X / (d : ℝ)⌋₊ : ℝ) := by simp
                    _ ≤ X / (d : ℝ) := Nat.floor_le (by positivity)
                calc ‖h d‖ * ‖∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m‖
                    ≤ ‖h d‖ * (X / (d : ℝ)) := mul_le_mul_of_nonneg_left hm_le (norm_nonneg _)
                  _ = X * (‖h d‖ / (d : ℝ)) := by ring
        calc _ ≤ (X * ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d‖ / (d : ℝ)) / X :=
              div_le_div_of_nonneg_right h1 hX_pos.le
          _ = ∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, ‖h d‖ / (d : ℝ) := by field_simp [hX_pos.ne']
          _ ≤ 1 / 10 := hlarge_d
      have htri := div_le_div_of_nonneg_right (norm_add_le
        (∑ d ∈ Ioc 0 ⌊√X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m)
        (∑ d ∈ Ioc ⌊√X⌋₊ ⌊X⌋₊, h d * ∑ m ∈ Ioc 0 ⌊X / (d : ℝ)⌋₊, gtilde m)) hX_pos.le
      rw [add_div] at htri
      linarith
    linarith
  -- Step 3: Apply `halasz_completely_multiplicative` on `Y = X / d ∈ [√X, X]`!
  obtain ⟨d, hd, hYmean⟩ := hex_d
  set Y : ℝ := X / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.1 hd).1
  have hd_le : (d : ℝ) ≤ √X := (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 (mem_Ioc.1 hd).2
  have hY_ge_sqrt : √X ≤ Y := by
    dsimp [Y]; rw [le_div_iff₀ hd_pos]
    calc √X * (d : ℝ) ≤ √X * √X := mul_le_mul_of_nonneg_left hd_le (Real.sqrt_nonneg _)
      _ = X := Real.mul_self_sqrt hX_pos.le
  have hY4 : 4 ≤ Y := by
    have h4 : (4 : ℝ) ≤ √X := (Real.le_sqrt (by norm_num) hX_pos.le).2 (by linarith)
    linarith
  have hY_leX : Y ≤ X := div_le_self hX_pos.le (by exact_mod_cast (mem_Ioc.1 hd).1)
  have hlogY_big : 4 * C_H / c0 ≤ log Y := by
    have hX_exp : Real.exp (8 * C_H / c0) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hXsmall
    have hlogX_big : 8 * C_H / c0 ≤ log X := by
      have h1 := Real.log_le_log (Real.exp_pos _) hX_exp
      rwa [Real.log_exp] at h1
    have hlog_sqrt : log X / 2 ≤ log Y := by
      have := Real.log_le_log (Real.sqrt_pos.2 hX_pos) hY_ge_sqrt
      rwa [Real.log_sqrt hX_pos.le] at this
    have hhalf : (8 * C_H / c0) / 2 = 4 * C_H / c0 := by ring
    linarith
  -- Find `u ∈ [-U, U]` with `∑_{p ≤ Y} (1 - Re(g p * p^{-I u})) / p ≤ M0`
  have hex_u : ∃ u ∈ Set.Icc (-U) U,
      ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ) ≤ M0 := by
    by_contra hno
    push Not at hno
    have hM0_nn : 0 ≤ M0 := by dsimp [M0]; positivity
    have hM0_all : ∀ t ∈ Set.Icc (-U) U,
        M0 ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (gtilde p * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ) := by
      intro t ht
      have h1 := (hno t ht).le
      refine h1.trans_eq (Finset.sum_congr rfl fun p hp => ?_)
      rw [hgtilde_prime p (Nat.mem_primesLE.1 hp).2]
    have hhal := hHalasz gtilde hgtilde1 hgtilde_mul hgtilde_le hY4 hU_ge1 hM0_nn hM0_all
    -- Show RHS < c0, contradicting `c0 ≤ ‖∑_{m ≤ Y} gtilde m‖ / Y`!
    have ht1 : C_H * Real.exp (-M0 / 12) < c0 / 4 := by
      have hgt : 12 * log (4 * C_H / c0) < M0 := by dsimp [M0]; linarith [le_max_right (0 : ℝ) (12 * log (4 * C_H / c0))]
      have hlt : -M0 / 12 < -log (4 * C_H / c0) := by linarith
      have hexp : Real.exp (-M0 / 12) < (4 * C_H / c0)⁻¹ := by
        calc Real.exp (-M0 / 12) < Real.exp (-log (4 * C_H / c0)) := Real.exp_lt_exp.2 hlt
          _ = (Real.exp (log (4 * C_H / c0)))⁻¹ := Real.exp_neg _
          _ = (4 * C_H / c0)⁻¹ := by rw [Real.exp_log (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hexp hCH_pos
      have heq : C_H * (4 * C_H / c0)⁻¹ = c0 / 4 := by field_simp [hCH_pos.ne', hc0_pos.ne']
      linarith
    have ht2 : C_H * U ^ (-(1 : ℝ) / 3) ≤ c0 / 4 := by
      have hU3 : (4 * C_H / c0) ^ 3 ≤ U := le_max_right _ _
      have hU13 : 4 * C_H / c0 ≤ U ^ ((1 : ℝ) / 3) := by
        have h1 := Real.rpow_le_rpow (by positivity) hU3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hU_pos.le]
      have hinv : (U ^ ((1 : ℝ) / 3))⁻¹ ≤ (4 * C_H / c0)⁻¹ := inv_anti₀ (by positivity) hU13
      have hmul := mul_le_mul_of_nonneg_left hinv hCH_pos.le
      have heq : C_H * (4 * C_H / c0)⁻¹ = c0 / 4 := by field_simp [hCH_pos.ne', hc0_pos.ne']
      linarith
    have ht3 : C_H * (1 / log Y) ≤ c0 / 4 := by
      have hinv : 1 / log Y ≤ 1 / (4 * C_H / c0) := one_div_le_one_div_of_le (by positivity) hlogY_big
      have hmul := mul_le_mul_of_nonneg_left hinv hCH_pos.le
      have heq : C_H * (1 / (4 * C_H / c0)) = c0 / 4 := by field_simp [hCH_pos.ne', hc0_pos.ne']
      linarith
    linarith
  -- Step 4: Extend `∑_{p ≤ Y}` to `∑_{p ≤ X}` using Mertens on `(Y, X] ⊆ (√X, X]`!
  obtain ⟨u, hu, hsumY⟩ := hex_u
  refine ⟨u, hu, ?_⟩
  have hsub_pr : Nat.primesLE ⌊Y⌋₊ ⊆ Nat.primesLE ⌊X⌋₊ := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono hY_leX), hp.2⟩
  have hsplit_sum :
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ) =
      (∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ)) +
      ∑ p ∈ (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊),
        (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ) := by
    rw [add_comm, Finset.sum_sdiff hsub_pr]
  have htail_pr :
      ∑ p ∈ (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊),
        (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ) ≤ 200 := by
    have hsub_filt : (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊) ⊆
        (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => Y < (p : ℝ)) := by
      intro p hp
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
      rw [mem_filter, Nat.mem_primesLE]
      refine ⟨hp.1, ?_⟩
      have hnot : ¬ p ≤ ⌊Y⌋₊ := fun hle => hp.2 ⟨hle, hp.1.2⟩
      exact (Nat.lt_floor_add_one Y).trans_le (by exact_mod_cast (by omega : ⌊Y⌋₊ + 1 ≤ p))
    have hterm_le2 : ∀ p ∈ (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊),
        (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ) ≤ 2 * ((1 : ℝ) / p) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 (Finset.mem_sdiff.1 hp).1).2.pos
      have hre : -1 ≤ (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re := by
        have h1 := (abs_le.1 (Complex.abs_re_le_norm (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))))).1
        have h2 : ‖g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))‖ ≤ 1 := by
          rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp [hg_le p]
        linarith
      rw [show 2 * ((1 : ℝ) / p) = 2 / (p : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
    have hm := (abs_le.1 (mertens_second_Ioc (a := Y) (b := X) (by linarith) hY_leX)).2
    have hlogY_ge1 : 1 ≤ log Y := by
      have hlog4 : (1 : ℝ) ≤ log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith [half_le_log_two]
      exact hlog4.trans (Real.log_le_log (by norm_num) hY4)
    have hlogX_pos : 0 < log X := Real.log_pos (by linarith)
    have hlog_ratio : log (log X / log Y) ≤ 1 := by
      have hratio : log X / log Y ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 := Real.log_le_log (Real.sqrt_pos.2 hX_pos) hY_ge_sqrt
        rw [Real.log_sqrt hX_pos.le] at h1; linarith
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_log (div_pos hlogX_pos (by linarith)) (hratio.trans h2e)).trans_eq (Real.log_exp 1)
    have h32 : 32 / log Y ≤ 32 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc ∑ p ∈ (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊),
          (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊), 2 * ((1 : ℝ) / p) := Finset.sum_le_sum hterm_le2
      _ = 2 * ∑ p ∈ (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊), (1 : ℝ) / p := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => Y < (p : ℝ)), (1 : ℝ) / p :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_filt fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * (1 + 32) := by linarith
      _ ≤ 200 := by norm_num
  have htot : ∑ p ∈ Nat.primesLE ⌊X⌋₊,
      (1 - (g p * ((p : ℂ) ^ (-(Complex.I * (u : ℂ))))).re) / (p : ℝ) ≤ M0 + 200 := by
    rw [hsplit_sum]; linarith
  exact htot.trans (le_max_left _ _)

end

end Erdos1122
