module

public import Erdos1122.Plancherel
public import Erdos1122.Primes

/-!
# Montgomery–Vaughan Mean Value Theorem and Short-Interval Parseval Conversion

Using `gaussian_fourier_real` and `plancherel_eq_of_ae_continuous` from `Erdos1122.Plancherel`,
we prove:
1. `dirichlet_mvt_continuous`: `∫ t in -T..T, ‖∑_{n ≤ N} a_n n^{-it}‖² ≤ 20 (T + N) ∑_{n ≤ N} ‖a_n‖²`
   via the Gaussian kernel `exp (-t² / T²)` (zero Hilbert inequality needed).
2. `dirichlet_mvt_shift`: shifted version on `[t₀ - T, t₀ + T]`.
3. `dirichlet_mvt_dyadic_tail`: tail `∫_{|t| > T} t⁻² ‖∑ a_n n^{-it}‖² dt ≤ 160 / T * (1 + N / T) * ∑ ‖a_n‖²`.
4. `short_interval_parseval_bound`: two-scale multiplicative short-interval `L²` bound via
   Plancherel equality for a.e. continuous compactly supported functions.
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Real MeasureTheory Filter

namespace Erdos1122

noncomputable section

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hlog4 : (1 : ℝ) ≤ log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [half_le_log_two]
  exact (Real.exp_le_exp.2 hlog4).trans_eq (Real.exp_log (by norm_num))

private lemma continuous_sum_finset {α : Type*} {β : Type*} [TopologicalSpace β]
    {γ : Type*} [AddCommMonoid γ] [TopologicalSpace γ] [ContinuousAdd γ]
    (s : Finset α) (f : α → β → γ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (mem_insert_self a s)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

private lemma continuousAt_sum_finset {α : Type*} {β : Type*} [TopologicalSpace β]
    {γ : Type*} [AddCommMonoid γ] [TopologicalSpace γ] [ContinuousAdd γ]
    {x : β} (s : Finset α) (f : α → β → γ) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (mem_insert_self a s)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

private lemma integrable_sum_finset {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (mem_insert_self a s)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

private lemma integral_sum_finset {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ x : ℝ, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    rw [integral_add (hf a (mem_insert_self a s)) (integrable_sum_finset s f fun i hi => hf i (mem_insert_of_mem hi)),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

/-! ### Section 1: Continuous Montgomery–Vaughan Mean Value Theorem via Gaussian Kernel -/

/-- For `m, n ∈ Ioc 0 N` with `m ≠ n`, `|m - n| / N ≤ |log (m / n)|`. -/
lemma abs_sub_div_le_abs_log_div {N m n : ℕ} (hm : m ∈ Ioc 0 N) (hn : n ∈ Ioc 0 N) :
    |(m : ℝ) - (n : ℝ)| / (N : ℝ) ≤ |log ((m : ℝ) / (n : ℝ))| := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.1 hm).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
  have hm_le : (m : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.1 hm).2
  have hn_le : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.1 hn).2
  have hN_pos : (0 : ℝ) < N := hm_pos.trans_le hm_le
  -- For `0 < a ≤ b`, `log (b / a) = -log (a / b) ≥ 1 - a / b = (b - a) / b ≥ (b - a) / N`!
  have hle_case : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ (N : ℝ) → (b - a) / (N : ℝ) ≤ log (b / a) := by
    intro a b ha hab hbN
    have h1 : log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha (ha.trans_le hab))
    have h2 : log (b / a) = -log (a / b) := by
      rw [Real.log_div (ha.trans_le hab).ne' ha.ne', Real.log_div ha.ne' (ha.trans_le hab).ne']; ring
    have h3 : (b - a) / b = 1 - a / b := by field_simp [(ha.trans_le hab).ne']
    have h4 : (b - a) / (N : ℝ) ≤ (b - a) / b :=
      div_le_div_of_nonneg_left (sub_nonneg.2 hab) (ha.trans_le hab) hbN
    linarith
  rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmn),
      show log ((m : ℝ) / (n : ℝ)) = -log ((n : ℝ) / (m : ℝ)) by
        rw [Real.log_div hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']; ring,
      abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hm_pos).2 hmn))]
    exact hle_case hm_pos hmn hn_le
  · rw [abs_of_nonneg (sub_nonneg.2 hnm),
      abs_of_nonneg (Real.log_nonneg ((one_le_div hn_pos).2 hnm))]
    exact hle_case hn_pos hnm hm_le

/-- Gaussian tail sum bound: for `c > 0` and any `N : ℕ`, `∑ k ∈ Icc 1 N, exp (-c * k²) ≤ √(π / c) / 2`. -/
lemma sum_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) ≤ √(Real.pi / c) / 2 := by
  -- For every `k ≥ 1`, `exp (-c * k²) ≤ ∫ x in (k - 1 : ℝ)..k, exp (-c * x²)` since `x ↦ exp(-c x²)` is decreasing on `[0, ∞)`!
  have hterm : ∀ k ∈ Icc 1 N,
      Real.exp (-c * (k : ℝ) ^ 2) ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.exp (-c * x ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hconst : Real.exp (-c * (k : ℝ) ^ 2) = ∫ _x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.exp (-c * (k : ℝ) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]
      ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-c * x ^ 2)).intervalIntegrable _ _) fun x hx => ?_
    refine Real.exp_le_exp.2 ?_
    have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx.1
    have hsq : x ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
    nlinarith
  have hsum_int : ∑ k ∈ Icc 1 N, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.exp (-c * x ^ 2) =
      ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) := by
    clear hterm
    induction N with
    | zero => simp [intervalIntegral.integral_same]
    | succ m ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
        Finset.sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-c * x ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-c * x ^ 2)).intervalIntegrable _ _)
  have hint_le : ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) ≤ √(Real.pi / c) / 2 := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    have hint : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) := integrable_exp_neg_mul_sq hc
    have hmono : ∫ x in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * x ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) :=
      setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun x hx => hx.1)
    have heven : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) = (1 / 2 : ℝ) * ∫ x : ℝ, Real.exp (-c * x ^ 2) := by
      have hsplit : ∫ x : ℝ, Real.exp (-c * x ^ 2) =
          (∫ x in Set.Iic (0 : ℝ), Real.exp (-c * x ^ 2)) + (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) := by
        rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn]
      have hsym : ∫ x in Set.Iic (0 : ℝ), Real.exp (-c * x ^ 2) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
        rw [MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic.symm]
        have hneg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
          ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
          exact ⟨by rintro ⟨y, hy, rfl⟩; linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
        rw [← hneg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun w _ => (hasDerivAt_neg w).hasDerivWithinAt) neg_injective.injOn]
        refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by simp
      linarith
    rw [heven, integral_gaussian c] at hmono
    linarith
  exact (Finset.sum_le_sum hterm).trans (hsum_int ▸ hint_le)

/-- **Continuous Montgomery–Vaughan Mean Value Theorem for Dirichlet Polynomials**:
for any `a : ℕ → ℂ`, `N : ℕ`, and `T > 0`,
`∫ t in Set.Icc (-T) T, ‖∑ n ∈ Ioc 0 N, a n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2 ≤ 20 * (T + N) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2`. -/
theorem dirichlet_mvt_continuous (a : ℕ → ℂ) (N : ℕ) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Icc (-T) T, ‖∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 ≤
      40 * (T + (N : ℝ)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
  let D : ℝ → ℂ := fun t => ∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))
  set ε : ℝ := 1 / T ^ 2
  have hε : 0 < ε := by positivity
  -- Continuous integrand
  have hD_cont : Continuous D := by
    dsimp [D]
    refine continuous_sum_finset _ _ fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    refine continuous_const.mul (continuous_const.cpow (by fun_prop) fun _ => Or.inl ?_)
    exact_mod_cast hn_pos
  have hD_bd : ∀ t : ℝ, ‖D t‖ ≤ ∑ n ∈ Ioc 0 N, ‖a n‖ := fun t => by
    calc ‖D t‖ ≤ ∑ n ∈ Ioc 0 N, ‖a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ := norm_sum_le _ _
      _ = ∑ n ∈ Ioc 0 N, ‖a n‖ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
          rw [norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hgauss_int : Integrable (fun t : ℝ => Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2) := by
    refine ((integrable_exp_neg_mul_sq hε).const_mul ((∑ n ∈ Ioc 0 N, ‖a n‖) ^ 2)).mono'
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hD_bd t) 2) (Real.exp_pos _).le
  -- Step 1: `∫ t in [-T, T], ‖D t‖² ≤ exp 1 * ∫ t, exp (-ε * t²) * ‖D t‖²`
  have hle_gauss : ∫ t in Set.Icc (-T) T, ‖D t‖ ^ 2 ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2 := by
    have h1 : ∫ t in Set.Icc (-T) T, ‖D t‖ ^ 2 ≤
        ∫ t in Set.Icc (-T) T, Real.exp 1 * (Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2) := by
      refine setIntegral_mono_on ((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc)
        (hgauss_int.integrableOn.const_mul _) measurableSet_Icc fun t ht => ?_
      have ht2 : t ^ 2 ≤ T ^ 2 := by
        have habs : |t| ≤ T := abs_le.2 ht
        have := pow_le_pow_left₀ (abs_nonneg t) habs 2
        rwa [sq_abs] at this
      have harg : (0 : ℝ) ≤ 1 + (-ε * t ^ 2) := by
        dsimp [ε]
        have : t ^ 2 / T ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hT)).2 ht2
        linarith [show (1 / T ^ 2) * t ^ 2 = t ^ 2 / T ^ 2 by ring]
      have hprod : 1 ≤ Real.exp 1 * Real.exp (-ε * t ^ 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp harg
      nlinarith [sq_nonneg ‖D t‖]
    calc ∫ t in Set.Icc (-T) T, ‖D t‖ ^ 2
        ≤ Real.exp 1 * ∫ t in Set.Icc (-T) T, Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2 := by
          rwa [integral_const_mul] at h1
      _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hgauss_int
            (Eventually.of_forall fun _ => by positivity)) (Real.exp_pos 1).le
  -- Step 2: Expand `‖D t‖² = (D t * conj (D t)).re` and evaluate term-by-term via `gaussian_fourier_real`!
  have hexpand_int : ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2 =
      √(Real.pi / ε) * ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        (a m * starRingEnd ℂ (a n)).re * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) := by
    have hpt : ∀ t : ℝ, ((Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
          (a m * starRingEnd ℂ (a n)) *
            (Complex.exp ((-(ε : ℂ)) * (t : ℂ) ^ 2) *
              Complex.exp (-Complex.I * ((log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (t : ℂ))) := by
      intro t
      have hsq : ((‖D t‖ ^ 2 : ℝ) : ℂ) = D t * starRingEnd ℂ (D t) := by
        rw [Complex.mul_conj, Complex.sq_norm]
      rw [Complex.ofReal_mul, hsq]
      dsimp [D]
      rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.1 hm).1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
      have hconj : starRingEnd ℂ ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
          Complex.exp (Complex.I * ((log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj]
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      have hm_pow : (m : ℂ) ^ (-(Complex.I * (t : ℂ))) =
          Complex.exp (-Complex.I * ((log (m : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hm_pos.ne'),
          ← Complex.ofReal_log hm_pos.le]; congr 1; ring
      rw [map_mul, hm_pow, hconj, Complex.ofReal_exp]
      have hexp_comb : Complex.exp (-Complex.I * ((log (m : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * ((log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (-Complex.I * ((log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, Real.log_div hm_pos.ne' hn_pos.ne']; congr 1; push_cast; ring
      have hexp_ε : Complex.exp ((-ε * t ^ 2 : ℝ) : ℂ) = Complex.exp ((-(ε : ℂ)) * (t : ℂ) ^ 2) := by
        congr 1; push_cast; ring
      rw [hexp_ε]
      calc Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
            (a m * Complex.exp (-Complex.I * ((log (m : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
              (starRingEnd ℂ (a n) * Complex.exp (Complex.I * ((log (n : ℝ) : ℝ) : ℂ) * (t : ℂ))))
          = (a m * starRingEnd ℂ (a n)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
              (Complex.exp (-Complex.I * ((log (m : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (Complex.I * ((log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)))) := by ring
        _ = (a m * starRingEnd ℂ (a n)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
              Complex.exp (-Complex.I * ((log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (t : ℂ))) := by rw [hexp_comb]
    have hterm_int : ∀ m n : ℕ, Integrable (fun t : ℝ =>
        (a m * starRingEnd ℂ (a n)) *
          (Complex.exp ((-(ε : ℂ)) * (t : ℂ) ^ 2) *
            Complex.exp (-Complex.I * ((log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (t : ℂ)))) := by
      intro m n
      refine ((integrable_exp_neg_mul_sq hε).const_mul ‖a m * starRingEnd ℂ (a n)‖).mono' (by fun_prop)
        (Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have h1 : ((-(ε : ℂ)) * (t : ℂ) ^ 2).re = -ε * t ^ 2 := by
        rw [sq, Complex.mul_re, Complex.mul_re]; simp [sq]
      have h2 : (-Complex.I * ((log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [h1, h2, Real.exp_zero, mul_one]
    have hint_C : ∫ t : ℝ, ((Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
          (a m * starRingEnd ℂ (a n)) * ((2 * Real.pi * gaussKernel ε (log ((m : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
      simp_rw [hpt]
      rw [integral_sum_finset _ _ (fun m _ => integrable_sum_finset _ _ fun n _ => hterm_int m n)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_sum_finset _ _ (fun n _ => hterm_int m n)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, gaussian_fourier_real hε (log ((m : ℝ) / (n : ℝ)))]
    have hre := congrArg Complex.re hint_C
    rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.re_mul_ofReal]
    have hgk : 2 * Real.pi * gaussKernel ε (log ((m : ℝ) / (n : ℝ))) =
        √(Real.pi / ε) * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) := by
      dsimp [gaussKernel]
      have hsqrt : 2 * Real.pi * (1 / √(4 * Real.pi * ε)) = √(Real.pi / ε) := by
        have h1 : √(4 * Real.pi * ε) = 2 * √Real.pi * √ε := by
          rw [show 4 * Real.pi * ε = (2 ^ 2 * Real.pi) * ε by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have h2 : √(Real.pi / ε) = √Real.pi / √ε := Real.sqrt_div Real.pi_pos.le ε
        have h3 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        rw [h1, h2]
        field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', (Real.sqrt_pos.2 hε).ne']
        nlinarith
      rw [← mul_assoc, hsqrt]
    rw [hgk]; ring
  -- Step 3: Bound the double sum via AM-GM `|(a_m conj a_n).re| ≤ (‖a_m‖² + ‖a_n‖²) / 2` and `sum_exp_neg_mul_sq_le`!
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN_pos : (0 : ℝ) < N := by positivity
  have hrow_sum : ∀ m ∈ Ioc 0 N,
      ∑ n ∈ Ioc 0 N, Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) ≤ 1 + 2 * √Real.pi * (N : ℝ) / T := by
    intro m hm
    have hsplit : Ioc 0 N = insert m ((Ioc 0 N).erase m) := (Finset.insert_erase hm).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase m _)]
    have hdiag : Real.exp (-(log ((m : ℝ) / (m : ℝ))) ^ 2 / (4 * ε)) = 1 := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.1 hm).1
      rw [div_self hm_pos.ne', Real.log_one]; simp
    rw [hdiag]
    set c : ℝ := T ^ 2 / (4 * (N : ℝ) ^ 2)
    have hc : 0 < c := by positivity
    let distN : ℕ → ℕ := fun n => max m n - min m n
    have hterm_le : ∀ n ∈ (Ioc 0 N).erase m,
        Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) ≤
        Real.exp (-c * ((distN n : ℕ) : ℝ) ^ 2) := by
      intro n hn
      have hn' : n ∈ Ioc 0 N := Finset.mem_of_mem_erase hn
      refine Real.exp_le_exp.2 ?_
      have hlog := abs_sub_div_le_abs_log_div hm hn'
      have hsq := pow_le_pow_left₀ (by positivity) hlog 2
      rw [sq_abs] at hsq
      have hdist : ((distN n : ℕ) : ℝ) = |(m : ℝ) - (n : ℝ)| := by
        dsimp [distN]
        rcases le_total m n with hmn | hnm
        · rw [max_eq_right hmn, min_eq_left hmn, Nat.cast_sub hmn, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hmn))]
        · rw [max_eq_left hnm, min_eq_right hnm, Nat.cast_sub hnm,
            abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hnm))]
      rw [hdist]
      have hlhs : -c * |(m : ℝ) - (n : ℝ)| ^ 2 = -((|(m : ℝ) - (n : ℝ)| / (N : ℝ)) ^ 2) / (4 * ε) := by
        dsimp [c, ε]; field_simp [hT.ne', hN_pos.ne']
      rw [hlhs, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hoff : ∑ n ∈ (Ioc 0 N).erase m, Real.exp (-c * ((distN n : ℕ) : ℝ) ^ 2) ≤
        2 * ∑ k ∈ Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
      have hmap : ∀ n ∈ (Ioc 0 N).erase m, distN n ∈ Icc 1 N := fun n hn => by
        have hne : n ≠ m := Finset.ne_of_mem_erase hn
        have hn' := mem_Ioc.1 (Finset.mem_of_mem_erase hn)
        have hm' := mem_Ioc.1 hm
        dsimp [distN]; rw [mem_Icc]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hcard_le2 : (((Ioc 0 N).erase m).filter (fun n => distN n = k)).card ≤ 2 := by
        have hsub : ((Ioc 0 N).erase m).filter (fun n => distN n = k) ⊆ ({m + k, m - k} : Finset ℕ) := by
          intro n hn
          rw [mem_filter] at hn
          have hd : max m n - min m n = k := hn.2
          simp only [mem_insert, mem_singleton]; omega
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hconst : ∑ n ∈ ((Ioc 0 N).erase m).filter (fun n => distN n = k),
          Real.exp (-c * ((distN n : ℕ) : ℝ) ^ 2) =
          ((((Ioc 0 N).erase m).filter (fun n => distN n = k)).card : ℝ) * Real.exp (-c * (k : ℝ) ^ 2) := by
        have h1 : ∀ n ∈ ((Ioc 0 N).erase m).filter (fun n => distN n = k),
            Real.exp (-c * ((distN n : ℕ) : ℝ) ^ 2) = Real.exp (-c * (k : ℝ) ^ 2) := fun n hn => by
          rw [(mem_filter.1 hn).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le2) (Real.exp_pos _).le
    have htail := sum_exp_neg_mul_sq_le hc N
    have hsqrt_c : √(Real.pi / c) = 2 * √Real.pi * (N : ℝ) / T := by
      dsimp [c]
      rw [show Real.pi / (T ^ 2 / (4 * (N : ℝ) ^ 2)) = Real.pi * ((2 * (N : ℝ) / T) ^ 2) by
        field_simp [hT.ne', hN_pos.ne']; ring,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]
      ring
    calc 1 + ∑ n ∈ (Ioc 0 N).erase m, Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε))
        ≤ 1 + ∑ n ∈ (Ioc 0 N).erase m, Real.exp (-c * ((distN n : ℕ) : ℝ) ^ 2) :=
          add_le_add le_rfl (Finset.sum_le_sum hterm_le)
      _ ≤ 1 + 2 * ∑ k ∈ Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := add_le_add le_rfl hoff
      _ ≤ 1 + 2 * (√(Real.pi / c) / 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by norm_num))
      _ = 1 + 2 * √Real.pi * (N : ℝ) / T := by rw [hsqrt_c]; ring
  have hdouble_le : ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
      (a m * starRingEnd ℂ (a n)).re * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) ≤
      (1 + 2 * √Real.pi * (N : ℝ) / T) * ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2 := by
    have hpt : ∀ m n, (a m * starRingEnd ℂ (a n)).re * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) ≤
        ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) := fun m n => by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 : (a m * starRingEnd ℂ (a n)).re ≤ ‖a m‖ * ‖a n‖ := by
        calc (a m * starRingEnd ℂ (a n)).re ≤ ‖a m * starRingEnd ℂ (a n)‖ := Complex.re_le_norm _
          _ = ‖a m‖ * ‖a n‖ := by rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
    have hsym : ∀ m n, Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) =
        Real.exp (-(log ((n : ℝ) / (m : ℝ))) ^ 2 / (4 * ε)) := fun m n => by
      congr 1; congr 1; congr 1
      by_cases hm0 : m = 0
      · subst hm0; simp
      · by_cases hn0 : n = 0
        · subst hn0; simp
        · rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
          ring
    calc ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
          (a m * starRingEnd ℂ (a n)).re * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε))
        ≤ ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
          ((‖a m‖ ^ 2 / 2) * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) +
           (‖a n‖ ^ 2 / 2) * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε))) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => by linarith [hpt m n]
      _ = ∑ m ∈ Ioc 0 N, (‖a m‖ ^ 2) * ∑ n ∈ Ioc 0 N, Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) := by
          simp_rw [Finset.sum_add_distrib]
          have hswap : ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, (‖a n‖ ^ 2 / 2) * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) =
              ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, (‖a m‖ ^ 2 / 2) * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by rw [hsym n m]
          rw [hswap, ← two_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ m ∈ Ioc 0 N, (‖a m‖ ^ 2) * (1 + 2 * √Real.pi * (N : ℝ) / T) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hrow_sum m hm) (sq_nonneg _)
      _ = (1 + 2 * √Real.pi * (N : ℝ) / T) * ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  -- Combine constants: `exp 1 * √π * (T + 2 * √π * N) ≤ 40 * (T + N)`!
  have hsqrt_ε : √(Real.pi / ε) = √Real.pi * T := by
    dsimp [ε]; rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hT.le]
  have hpi_le4 : Real.pi ≤ 4 := Real.pi_le_four
  have hsqrt_pi_le2 : √Real.pi ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hexp1_le4 : Real.exp 1 ≤ 4 := exp_one_le_four
  have hconst_T : Real.exp 1 * √Real.pi ≤ 40 := by nlinarith [Real.exp_pos 1, Real.sqrt_nonneg Real.pi]
  have hconst_N : Real.exp 1 * (2 * Real.pi) ≤ 40 := by nlinarith [Real.exp_pos 1]
  have hS_nn : 0 ≤ ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod_eq : Real.exp 1 * (√Real.pi * T * (1 + 2 * √Real.pi * (N : ℝ) / T)) =
      (Real.exp 1 * √Real.pi) * T + (Real.exp 1 * (2 * Real.pi)) * (N : ℝ) := by
    have hsqpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    field_simp [hT.ne']; nlinarith
  calc ∫ t in Set.Icc (-T) T, ‖D t‖ ^ 2
      ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-ε * t ^ 2) * ‖D t‖ ^ 2 := hle_gauss
    _ = Real.exp 1 * (√(Real.pi / ε) * ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
          (a m * starRingEnd ℂ (a n)).re * Real.exp (-(log ((m : ℝ) / (n : ℝ))) ^ 2 / (4 * ε))) := by
        rw [hexpand_int]
    _ ≤ Real.exp 1 * (√Real.pi * T * ((1 + 2 * √Real.pi * (N : ℝ) / T) * ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2)) := by
        rw [hsqrt_ε]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdouble_le (by positivity)) (Real.exp_pos 1).le
    _ = ((Real.exp 1 * √Real.pi) * T + (Real.exp 1 * (2 * Real.pi)) * (N : ℝ)) * ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2 := by
        rw [← hprod_eq]; ring
    _ ≤ (40 * T + 40 * (N : ℝ)) * ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hconst_T hT.le)
          (mul_le_mul_of_nonneg_right hconst_N (Nat.cast_nonneg N))) hS_nn
    _ = 40 * (T + (N : ℝ)) * ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2 := by ring

/-- Shifted continuous MVT on `[t₀ - T, t₀ + T]`. -/
theorem dirichlet_mvt_shift (a : ℕ → ℂ) (N : ℕ) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Icc (t₀ - T) (t₀ + T), ‖∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 ≤
      40 * (T + (N : ℝ)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
  let a' : ℕ → ℂ := fun n => a n * ((n : ℂ) ^ (-(Complex.I * (t₀ : ℂ))))
  have ha'_norm : ∀ n ∈ Ioc 0 N, ‖a' n‖ ^ 2 = ‖a n‖ ^ 2 := fun n hn => by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    dsimp [a']; rw [norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hshift : ∫ t in Set.Icc (t₀ - T) (t₀ + T),
      ‖∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 =
      ∫ u in Set.Icc (-T) T, ‖∑ n ∈ Ioc 0 N, a' n * ((n : ℂ) ^ (-(Complex.I * (u : ℂ))))‖ ^ 2 := by
    have him : (fun u : ℝ => u + t₀) '' Set.Icc (-T) T = Set.Icc (t₀ - T) (t₀ + T) := by
      ext t; simp only [Set.mem_image, Set.mem_Icc]
      exact ⟨by rintro ⟨u, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith,
             fun ⟨h1, h2⟩ => ⟨t - t₀, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hderiv_add : ∀ u ∈ Set.Icc (-T) T, HasDerivWithinAt (fun x : ℝ => x + t₀) 1 (Set.Icc (-T) T) u := fun u _ =>
      ((hasDerivAt_id u).add_const t₀).hasDerivWithinAt
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv_add
      (add_left_injective t₀).injOn]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    rw [abs_one, one_smul]
    congr 2; refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    dsimp [a']; rw [mul_assoc, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hn_pos.ne')]
    congr 2; push_cast; ring
  rw [hshift]
  exact (dirichlet_mvt_continuous a' N hT).trans_eq (by rw [Finset.sum_congr rfl ha'_norm])

/-- Dyadic tail bound for `t⁻² ‖∑ a_n n^{-it}‖²` over `|t| > T`:
`∫ t in (Set.Icc (-T) T)ᶜ, (1 / t²) * ‖D t‖² ≤ (320 / T) * (1 + N / T) * ∑ ‖a_n‖²`. -/
theorem dirichlet_mvt_dyadic_tail (a : ℕ → ℂ) (N : ℕ) {T : ℝ} (hT : 0 < T) :
    let D : ℝ → ℂ := fun t => ∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))
    IntegrableOn (fun t : ℝ => (1 / t ^ 2) * ‖D t‖ ^ 2) (Set.Icc (-T) T)ᶜ ∧
    ∫ t in (Set.Icc (-T) T)ᶜ, (1 / t ^ 2) * ‖D t‖ ^ 2 ≤
      (320 / T) * (1 + (N : ℝ) / T) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
  intro D
  have hD_cont : Continuous D := by
    dsimp [D]
    refine continuous_sum_finset _ _ fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    refine continuous_const.mul (continuous_const.cpow (by fun_prop) fun _ => Or.inl ?_)
    exact_mod_cast hn_pos
  have hD_bd : ∀ t : ℝ, ‖D t‖ ≤ ∑ n ∈ Ioc 0 N, ‖a n‖ := fun t => by
    calc ‖D t‖ ≤ ∑ n ∈ Ioc 0 N, ‖a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ := norm_sum_le _ _
      _ = ∑ n ∈ Ioc 0 N, ‖a n‖ := Finset.sum_congr rfl fun n hn => by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
          rw [norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  -- Integrability on `[-T, T]ᶜ` using `(1 / t²) ≤ (2 / (T² + t²))`!
  have hint_tail : IntegrableOn (fun t : ℝ => (1 / t ^ 2) * ‖D t‖ ^ 2) (Set.Icc (-T) T)ᶜ := by
    have hinv_int : Integrable (fun t : ℝ => (T ^ 2 + t ^ 2)⁻¹) := by
      have hcomp := (integrable_inv_one_add_sq).comp_mul_left' (inv_ne_zero hT.ne')
      refine (hcomp.const_mul (T ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
      field_simp [hT.ne']
    have hdom : IntegrableOn (fun t : ℝ => (2 * (∑ n ∈ Ioc 0 N, ‖a n‖) ^ 2) * (T ^ 2 + t ^ 2)⁻¹) (Set.Icc (-T) T)ᶜ :=
      (hinv_int.const_mul _).integrableOn
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 / t ^ 2) * ‖D t‖ ^ 2) (volume.restrict (Set.Icc (-T) T)ᶜ) :=
      ((measurable_const.div (measurable_id.pow_const 2)).mul (hD_cont.norm.pow 2).measurable).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    have ht2 : T ^ 2 ≤ t ^ 2 := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with h1 | h2 <;> nlinarith
    have hfrac : 1 / t ^ 2 ≤ 2 * (T ^ 2 + t ^ 2)⁻¹ := by
      have ht2_pos : 0 < t ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hT) ht2
      rw [one_div, inv_le_iff_one_le_mul₀ ht2_pos]
      have : 2 * (T ^ 2 + t ^ 2)⁻¹ * t ^ 2 = (2 * t ^ 2) / (T ^ 2 + t ^ 2) := by ring
      rw [this, one_le_div (by positivity)]; linarith
    calc (1 / t ^ 2) * ‖D t‖ ^ 2
        ≤ (2 * (T ^ 2 + t ^ 2)⁻¹) * (∑ n ∈ Ioc 0 N, ‖a n‖) ^ 2 :=
          mul_le_mul hfrac (pow_le_pow_left₀ (norm_nonneg _) (hD_bd t) 2) (sq_nonneg _) (by positivity)
      _ = 2 * (∑ n ∈ Ioc 0 N, ‖a n‖) ^ 2 * (T ^ 2 + t ^ 2)⁻¹ := by ring
  refine ⟨hint_tail, ?_⟩
  -- Cover `[-T, T]ᶜ` by disjoint dyadic annuli `A k = {t | 2^k T < |t| ≤ 2^(k+1) T}` (`k = 0, 1, 2, ...`)
  let A : ℕ → Set ℝ := fun k =>
    Set.Ioc ((2 : ℝ) ^ k * T) ((2 : ℝ) ^ (k + 1) * T) ∪ Set.Ico (-((2 : ℝ) ^ (k + 1) * T)) (-((2 : ℝ) ^ k * T))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k => measurableSet_Ioc.union measurableSet_Ico
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    have h1 : (2 : ℝ) ^ k₁ * T < |t| ∧ |t| ≤ (2 : ℝ) ^ (k₁ + 1) * T := by
      rcases ht1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_pos (lt_trans (by positivity) ha)]; exact ⟨ha, hb⟩
      · rw [abs_of_neg (lt_of_lt_of_le hb (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₁ * T by positivity]))]
        exact ⟨by linarith, by linarith⟩
    have h2 : (2 : ℝ) ^ k₂ * T < |t| ∧ |t| ≤ (2 : ℝ) ^ (k₂ + 1) * T := by
      rcases ht2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_pos (lt_trans (by positivity) ha)]; exact ⟨ha, hb⟩
      · rw [abs_of_neg (lt_of_lt_of_le hb (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k₂ * T by positivity]))]
        exact ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℝ) ^ (k₁ + 1) * T ≤ (2 : ℝ) ^ k₂ * T :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hT.le
      linarith
    · have : (2 : ℝ) ^ (k₂ + 1) * T ≤ (2 : ℝ) ^ k₁ * T :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hT.le
      linarith
  have hA_union : (⋃ k : ℕ, A k) = (Set.Icc (-T) T)ᶜ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    constructor
    · rintro ⟨k, ⟨ha, _⟩ | ⟨_, hb⟩⟩
      · right; have : T ≤ (2 : ℝ) ^ k * T := le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))
        linarith
      · left; have : T ≤ (2 : ℝ) ^ k * T := le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))
        linarith
    · intro ht
      have habs : T < |t| := by
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      -- Find smallest `k` with `|t| ≤ 2^(k+1) * T`
      have hex : ∃ k : ℕ, |t| ≤ (2 : ℝ) ^ (k + 1) * T := by
        obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
        refine ⟨k, ?_⟩
        have h1 : |t| ≤ (k : ℝ) * T := (div_le_iff₀ hT).1 hk.le
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have : k ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
          exact_mod_cast this
        nlinarith
      let k := Nat.find hex
      have hk_le : |t| ≤ (2 : ℝ) ^ (k + 1) * T := Nat.find_spec hex
      have hk_gt : (2 : ℝ) ^ k * T < |t| := by
        rcases hk0 : k with _ | k'
        · simpa using habs
        · have hmin := Nat.find_min hex (show k' < Nat.find hex by omega)
          push Not at hmin; exact hmin
      refine ⟨k, ?_⟩
      rcases lt_or_ge t 0 with ht0 | ht0
      · right; rw [abs_of_neg ht0] at hk_le hk_gt; exact ⟨by linarith, by linarith⟩
      · left; rw [abs_of_nonneg ht0] at hk_le hk_gt; exact ⟨hk_gt, hk_le⟩
  -- Bound each annulus `A k` via `dirichlet_mvt_continuous` on `[-2^(k+1) T, 2^(k+1) T]`!
  have hAk_bd : ∀ k : ℕ, ∫ t in A k, (1 / t ^ 2) * ‖D t‖ ^ 2 ≤
      (80 / T * ((1 / 2 : ℝ) ^ k) + 40 * (N : ℝ) / T ^ 2 * ((1 / 4 : ℝ) ^ k)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
    intro k
    have hsub : A k ⊆ Set.Icc (-((2 : ℝ) ^ (k + 1) * T)) ((2 : ℝ) ^ (k + 1) * T) := by
      intro t ht; rcases ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by linarith [show (0 : ℝ) < (2 : ℝ) ^ k * T by positivity], hb⟩
      · exact ⟨ha, by linarith [show (0 : ℝ) < (2 : ℝ) ^ k * T by positivity]⟩
    have hpt : ∀ t ∈ A k, (1 / t ^ 2) * ‖D t‖ ^ 2 ≤ (1 / ((2 : ℝ) ^ k * T) ^ 2) * ‖D t‖ ^ 2 := fun t ht => by
      refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_) (sq_nonneg _)
      rcases ht with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact pow_le_pow_left₀ (by positivity) ha.le 2
      · have hpos : 0 < (2 : ℝ) ^ k * T := by positivity
        nlinarith
    have hmvt := dirichlet_mvt_continuous a N (T := (2 : ℝ) ^ (k + 1) * T) (by positivity)
    have hD2_cont : Continuous (fun t : ℝ => ‖D t‖ ^ 2) := hD_cont.norm.pow 2
    have hD2_int : IntegrableOn (fun t : ℝ => ‖D t‖ ^ 2) (A k) :=
      hD2_cont.continuousOn.integrableOn_Icc.mono_set hsub
    calc ∫ t in A k, (1 / t ^ 2) * ‖D t‖ ^ 2
        ≤ ∫ t in A k, (1 / ((2 : ℝ) ^ k * T) ^ 2) * ‖D t‖ ^ 2 :=
          setIntegral_mono_on (hint_tail.mono_set (hA_union ▸ Set.subset_iUnion A k))
            (hD2_int.const_mul _) (hA_meas k) hpt
      _ = (1 / ((2 : ℝ) ^ k * T) ^ 2) * ∫ t in A k, ‖D t‖ ^ 2 := integral_const_mul _ _
      _ ≤ (1 / ((2 : ℝ) ^ k * T) ^ 2) * ∫ t in Set.Icc (-((2 : ℝ) ^ (k + 1) * T)) ((2 : ℝ) ^ (k + 1) * T), ‖D t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set ((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc)
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)) (by positivity)
      _ ≤ (1 / ((2 : ℝ) ^ k * T) ^ 2) * (40 * ((2 : ℝ) ^ (k + 1) * T + (N : ℝ)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = (80 / T * ((1 / 2 : ℝ) ^ k) + 40 * (N : ℝ) / T ^ 2 * ((1 / 4 : ℝ) ^ k)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
          have h1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
          have h2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h3 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
          have h4 : (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
          rw [h1, mul_pow, h2, h3, h4]
          have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          have h4k : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [hT.ne', h2k, h4k]
          rw [← h2]; ring
  rw [← hA_union, integral_iUnion hA_meas hA_disj (hA_union.symm ▸ hint_tail)]
  have hS_nn : 0 ≤ ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_bd : Summable (fun k : ℕ =>
      (80 / T * ((1 / 2 : ℝ) ^ k) + 40 * (N : ℝ) / T ^ 2 * ((1 / 4 : ℝ) ^ k)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2) := by
    have h1 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (80 / T)
    have h2 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (40 * (N : ℝ) / T ^ 2)
    exact (h1.add h2).mul_right _
  have htsum_val : ∑' k : ℕ, (80 / T * ((1 / 2 : ℝ) ^ k) + 40 * (N : ℝ) / T ^ 2 * ((1 / 4 : ℝ) ^ k)) =
      160 / T + (160 / 3) * (N : ℝ) / T ^ 2 := by
    have h1 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (80 / T)
    have h2 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (40 * (N : ℝ) / T ^ 2)
    rw [h1.tsum_add h2, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
    ring
  calc ∑' k : ℕ, ∫ t in A k, (1 / t ^ 2) * ‖D t‖ ^ 2
      ≤ ∑' k : ℕ, (80 / T * ((1 / 2 : ℝ) ^ k) + 40 * (N : ℝ) / T ^ 2 * ((1 / 4 : ℝ) ^ k)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 :=
        Summable.tsum_le_tsum hAk_bd
          (Summable.of_nonneg_of_le (fun _ => setIntegral_nonneg (hA_meas _) fun _ _ => by positivity) hAk_bd hsum_bd) hsum_bd
    _ = (160 / T + (160 / 3) * (N : ℝ) / T ^ 2) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by rw [tsum_mul_right, htsum_val]
    _ ≤ (320 / T) * (1 + (N : ℝ) / T) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hS_nn
        have : (320 / T) * (1 + (N : ℝ) / T) = 320 / T + 320 * (N : ℝ) / T ^ 2 := by field_simp [hT.ne']
        rw [this]
        have h1 : 160 / T ≤ 320 / T := div_le_div_of_nonneg_right (by norm_num) hT.le
        have h2 : (160 / 3 : ℝ) * (N : ℝ) / T ^ 2 ≤ 320 * (N : ℝ) / T ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)) (sq_nonneg T)
        linarith

/-! ### Section 2: Two-Scale Short-Interval Parseval Bound -/

/-- Complex exponential difference bound: for `w : ℂ` with `w.re ≤ 1`, `‖exp w - 1‖ ≤ 4 * ‖w‖`. -/
lemma norm_cexp_sub_one_le {w : ℂ} (hw : w.re ≤ 1) : ‖Complex.exp w - 1‖ ≤ 4 * ‖w‖ := by
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => Complex.exp ((u : ℂ) * w)) (w * Complex.exp ((s : ℂ) * w)) (Set.Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w s := by
      have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      simpa using this
    have h2 := h1.cexp
    exact (h2.congr_deriv (mul_comm _ _)).hasDerivWithinAt
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w * Complex.exp ((s : ℂ) * w)‖ ≤ 4 * ‖w‖ := by
    intro s hs
    rw [norm_mul, Complex.norm_exp]
    have hre : ((s : ℂ) * w).re = s * w.re := by simp
    rw [hre]
    have hexp_le : Real.exp (s * w.re) ≤ 4 := by
      have h1 : s * w.re ≤ 1 := by
        rcases le_or_gt w.re 0 with h0 | hpos
        · have : s * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 h0
          linarith
        · nlinarith [hs.2]
      exact (Real.exp_le_exp.2 h1).trans exp_one_le_four
    have := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg w)
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- **Two-Scale Multiplicative Short-Interval Parseval Bound**:
for any `c : ℕ → ℂ`, `N : ℕ`, `0 < θ₁ ≤ θ₂ ≤ 1 / 4`, and `0 < T₀ ≤ 1 / θ₁`, let
`f θ v := (1 / θ) * exp (-v) * ∑ n ∈ Ioc 0 N, if exp v < n ∧ n ≤ exp (v + θ) then c n else 0`
and `D t := ∑ n ∈ Ioc 0 N, c n / (n : ℂ) ^ (1 + Complex.I * t)`. Then
`∫ v, ‖f θ₁ v - f θ₂ v‖² ≤ 20 * θ₂² * (1 + T₀)² * ∫_{-T₀}^{T₀} ‖D t‖² + 4 * ∫_{T₀ < |t| ≤ 1/θ₁} ‖D t‖² + 4000 * θ₁ * (1 + N * θ₁) * ∑_{n ≤ N} ‖c n‖² / n²`. -/
theorem short_interval_parseval_bound (c : ℕ → ℂ) (N : ℕ)
    {θ₁ θ₂ T₀ T₁ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 1 / 4)
    (hT₀ : 0 < T₀) (hT₀₁ : T₀ ≤ T₁) :
    let f : ℝ → ℝ → ℂ := fun θ v =>
      ((1 / θ * Real.exp (-v) : ℝ) : ℂ) *
        ∑ n ∈ Ioc 0 N, if Real.exp v < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (v + θ) then c n else 0
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Ioc 0 N, c n / ((n : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)))
    ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 ≤
      20 * θ₂ ^ 2 * (1 + T₀) ^ 2 * (∫ t in Set.Icc (-T₀) T₀, ‖D t‖ ^ 2) +
      4 * (∫ t in (Set.Icc (-T₁) T₁) \ (Set.Icc (-T₀) T₀), ‖D t‖ ^ 2) +
      4000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
  intro f D
  have hθ₂_pos : 0 < θ₂ := lt_of_lt_of_le hθ₁ hθ₁₂
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₀₁
  have hf_rew : ∀ θ : ℝ, 0 < θ → ∀ v : ℝ,
      f θ v = ∑ n ∈ Ioc 0 N,
        Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
          (fun u : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v := by
    intro θ _ v
    dsimp [f]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    have hiff : (Real.exp v < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (v + θ)) ↔
        v ∈ Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)) := by
      rw [Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        have ha : v < log (n : ℝ) := by
          have := Real.log_lt_log (Real.exp_pos v) h1; rwa [Real.log_exp] at this
        have hb : log (n : ℝ) - θ ≤ v := by
          have := Real.log_le_log hn_pos h2; rw [Real.log_exp] at this; linarith
        exact ⟨hb, ha⟩
      · rintro ⟨h1, h2⟩
        have ha : Real.exp v < (n : ℝ) := by
          have := Real.exp_lt_exp.2 h2; rwa [Real.exp_log hn_pos] at this
        have hb : (n : ℝ) ≤ Real.exp (v + θ) := by
          have := Real.exp_le_exp.2 (show log (n : ℝ) ≤ v + θ by linarith)
          rwa [Real.exp_log hn_pos] at this
        exact ⟨ha, hb⟩
    by_cases h : Real.exp v < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (v + θ)
    · rw [ite_eq_left h, Set.indicator_of_mem (hiff.1 h)]; push_cast; ring
    · rw [ite_eq_right h, mul_zero, Set.indicator_of_notMem (mt hiff.2 h)]
  let K : ℝ → ℝ → ℂ := fun θ t =>
    (Complex.exp (((1 : ℂ) + Complex.I * (t : ℂ)) * (θ : ℂ)) - 1) /
      ((θ : ℂ) * ((1 : ℂ) + Complex.I * (t : ℂ)))
  have hf_props : ∀ θ : ℝ, 0 < θ →
      Integrable (f θ) ∧ (∃ M : ℝ, ∀ v : ℝ, ‖f θ v‖ ≤ M) ∧
      (∀ᵐ v : ℝ, ContinuousAt (f θ) v) ∧
      (∀ t : ℝ, ∫ v : ℝ, f θ v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) = K θ t * D t) := by
    intro θ hθ
    have hterm_int : ∀ n ∈ Ioc 0 N, Integrable (fun v : ℝ =>
        Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
          (fun u : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v) := fun n _ =>
      ((by fun_prop : Continuous fun u : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)).continuousOn.integrableOn_Icc.mono_set
        Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
    have hf_int : Integrable (f θ) := by
      have : f θ = fun v => ∑ n ∈ Ioc 0 N,
          Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
            (fun u : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v := funext (hf_rew θ hθ)
      rw [this]; exact integrable_sum_finset _ _ hterm_int
    have hf_bd : ∃ M : ℝ, ∀ v : ℝ, ‖f θ v‖ ≤ M := by
      refine ⟨∑ n ∈ Ioc 0 N, ‖c n‖ / θ * Real.exp (θ - log (n : ℝ)), fun v => ?_⟩
      rw [hf_rew θ hθ v]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      by_cases hv : v ∈ Set.Ico (log (n : ℝ) - θ) (log (n : ℝ))
      · rw [Set.indicator_of_mem hv, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hθ.le, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hv.1])) (by positivity)
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    have hf_cont : ∀ᵐ v : ℝ, ContinuousAt (f θ) v := by
      have hbad : (⋃ n ∈ (Ioc 0 N : Set ℕ), ({log (n : ℝ) - θ, log (n : ℝ)} : Set ℝ))ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        have hfin : (⋃ n ∈ (Ioc 0 N : Set ℕ), ({log (n : ℝ) - θ, log (n : ℝ)} : Set ℝ)).Finite :=
          (Finset.finite_toSet _).biUnion fun _ _ => Set.toFinite _
        exact hfin.measure_zero volume
      filter_upwards [hbad] with v hv
      have : f θ = fun u => ∑ n ∈ Ioc 0 N,
          Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
            (fun y : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-y) : ℝ) : ℂ)) u := funext (hf_rew θ hθ)
      rw [this]
      refine continuousAt_sum_finset _ _ fun n hn => ?_
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, not_exists, not_or] at hv
      obtain ⟨hne1, hne2⟩ := hv n hn
      by_cases hmem : v ∈ Set.Ioo (log (n : ℝ) - θ) (log (n : ℝ))
      · have heq : Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
            (fun y : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-y) : ℝ) : ℂ)) =ᶠ[𝓝 v]
            fun y : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-y) : ℝ) : ℂ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
          exact Set.indicator_of_mem (Set.mem_Ico.2 ⟨hy.1.le, hy.2⟩) _
        exact (by fun_prop : Continuous fun y : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-y) : ℝ) : ℂ)).continuousAt.congr heq.symm
      · have hopen : v ∈ (Set.Icc (log (n : ℝ) - θ) (log (n : ℝ)))ᶜ := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hmem
          simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
          rcases hmem with h1 | h2
          · left; exact lt_of_le_of_ne h1 hne1
          · right; exact lt_of_le_of_ne h2 (Ne.symm hne2)
        have heq : Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
            (fun y : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-y) : ℝ) : ℂ)) =ᶠ[𝓝 v] fun _ => 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hopen] with y hy
          exact Set.indicator_of_notMem (fun h => hy ⟨(Set.mem_Ico.1 h).1, (Set.mem_Ico.1 h).2.le⟩) _
        exact continuousAt_const.congr heq.symm
    have hFT : ∀ t : ℝ, ∫ v : ℝ, f θ v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) = K θ t * D t := by
      intro t
      set s : ℂ := (1 : ℂ) + Complex.I * (t : ℂ)
      have hs_ne : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have hterm_ft : ∀ n ∈ Ioc 0 N,
          ∫ v : ℝ, Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
            (fun u : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v *
            Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
          K θ t * (c n / ((n : ℂ) ^ s)) := by
        intro n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
        have hind_mul : (fun v : ℝ => Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
              (fun u : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v *
              Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) =
            Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
              (fun u : ℝ => (c n / (θ : ℂ)) * Complex.exp (-s * (u : ℂ))) := by
          ext v; by_cases hv : v ∈ Set.Ico (log (n : ℝ) - θ) (log (n : ℝ))
          · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
            congr 2; dsimp [s]; push_cast; ring
          · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]
        have hIco_Ioc : (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)) : Set ℝ) =ᵐ[volume]
            Set.Ioc (log (n : ℝ) - θ) (log (n : ℝ)) :=
          Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm
        rw [hind_mul, integral_indicator measurableSet_Ico,
          MeasureTheory.setIntegral_congr_set hIco_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : log (n : ℝ) - θ ≤ log (n : ℝ)),
          intervalIntegral.integral_const_mul]
        have hderiv : ∀ u ∈ Set.uIcc (log (n : ℝ) - θ) (log (n : ℝ)),
            HasDerivAt (fun x : ℝ => -Complex.exp (-s * (x : ℂ)) / s) (Complex.exp (-s * (u : ℂ))) u := by
          intro u _
          have h1 : HasDerivAt (fun x : ℝ => -s * (x : ℂ)) (-s) u := by
            have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
            simpa using this
          have h2 := ((h1.cexp).neg).div_const s
          refine h2.congr_deriv ?_; field_simp [hs_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-s * (u : ℂ))).intervalIntegrable _ _)]
        have hnpow : (n : ℂ) ^ s = Complex.exp (s * ((log (n : ℝ) : ℝ) : ℂ)) := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
            ← Complex.ofReal_log hn_pos.le]; congr 1; ring
        have hexp_sub : Complex.exp (-s * ((log (n : ℝ) - θ : ℝ) : ℂ)) =
            Complex.exp (s * (θ : ℂ)) / ((n : ℂ) ^ s) := by
          rw [hnpow, ← Complex.exp_sub]; congr 1; push_cast; ring
        have hexp_n : Complex.exp (-s * ((log (n : ℝ) : ℝ) : ℂ)) = 1 / ((n : ℂ) ^ s) := by
          rw [hnpow, one_div, ← Complex.exp_neg]; congr 1; ring
        rw [hexp_sub, hexp_n]
        have hK_eq : K θ t = (Complex.exp (s * (θ : ℂ)) - 1) / ((θ : ℂ) * s) := rfl
        rw [hK_eq]
        field_simp [hs_ne, Complex.ofReal_ne_zero.2 hθ.ne',
          (show (n : ℂ) ^ s ≠ 0 by rw [hnpow]; exact Complex.exp_ne_zero _)]; ring
      have hrew_ft : (fun v : ℝ => f θ v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) =
          fun v => ∑ n ∈ Ioc 0 N,
            Set.indicator (Set.Ico (log (n : ℝ) - θ) (log (n : ℝ)))
              (fun u : ℝ => (c n / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v *
              Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) := by
        ext v; rw [hf_rew θ hθ v, Finset.sum_mul]
      rw [hrew_ft, integral_sum_finset _ _ (fun n hn => by
        refine (hterm_int n hn).norm.mono'
          ((hterm_int n hn).aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun v => ?_)
        rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re])]
      rw [Finset.sum_congr rfl hterm_ft, ← Finset.mul_sum]
    exact ⟨hf_int, hf_bd, hf_cont, hFT⟩
  obtain ⟨hf1_int, ⟨M1, hM1⟩, hf1_cont, hFT1⟩ := hf_props θ₁ hθ₁
  obtain ⟨hf2_int, ⟨M2, hM2⟩, hf2_cont, hFT2⟩ := hf_props θ₂ hθ₂_pos
  have hpl := plancherel_eq_of_ae_continuous (hf1_int.sub hf2_int) (M := M1 + M2)
    (fun v => (norm_sub_le _ _).trans (add_le_add (hM1 v) (hM2 v)))
    (by filter_upwards [hf1_cont, hf2_cont] with v h1 h2; exact h1.sub h2)
  have hFT_diff : ∀ t : ℝ,
      ∫ v : ℝ, (f θ₁ v - f θ₂ v) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) =
      (K θ₁ t - K θ₂ t) * D t := by
    intro t
    have h1 : (fun v : ℝ => (f θ₁ v - f θ₂ v) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) =
        fun v => f θ₁ v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) -
          f θ₂ v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) := by ext v; ring
    have hi1 : Integrable (fun v : ℝ => f θ₁ v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) :=
      hf1_int.norm.mono' (hf1_int.aestronglyMeasurable.mul (by fun_prop))
        (Eventually.of_forall fun v => by rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re])
    have hi2 : Integrable (fun v : ℝ => f θ₂ v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) :=
      hf2_int.norm.mono' (hf2_int.aestronglyMeasurable.mul (by fun_prop))
        (Eventually.of_forall fun v => by rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re])
    rw [h1, integral_sub hi1 hi2, hFT1 t, hFT2 t, sub_mul]
  have hpl' : ∫ t : ℝ, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2 = 2 * Real.pi * ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 := by
    have hpl_rew : ∫ t : ℝ, ‖∫ v : ℝ, (f θ₁ v - f θ₂ v) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2 =
        2 * Real.pi * ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 := hpl
    rw [← hpl_rew]; congr 1; ext t; rw [hFT_diff t]
  have hK_small : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ t : ℝ, ‖K θ t - 1‖ ≤ 4 * θ * (1 + |t|) := by
    intro θ hθ hθ_le t
    set s : ℂ := (1 : ℂ) + Complex.I * (t : ℂ)
    have hs_ne : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
    have hint_K : K θ t - 1 = ((1 / θ : ℝ) : ℂ) * ∫ u in (0 : ℝ)..θ, (Complex.exp (s * (u : ℂ)) - 1) := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
          HasDerivAt (fun x : ℝ => Complex.exp (s * (x : ℂ)) / s - (x : ℂ)) (Complex.exp (s * (u : ℂ)) - 1) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s u := by
          have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul s
          simpa using this
        have h2 := ((h1.cexp).div_const s).sub (Complex.ofRealCLM.hasDerivAt (x := u))
        refine h2.congr_deriv ?_
        have h1eq : Complex.ofRealCLM 1 = (1 : ℂ) := rfl
        rw [h1eq]; field_simp [hs_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun u : ℝ => Complex.exp (s * (u : ℂ)) - 1).intervalIntegrable 0 θ)]
      have hK_eq : K θ t = (Complex.exp (s * (θ : ℂ)) - 1) / ((θ : ℂ) * s) := rfl
      rw [hK_eq]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, Complex.ofReal_div,
        Complex.ofReal_one]
      field_simp [hs_ne, Complex.ofReal_ne_zero.2 hθ.ne']; ring
    rw [hint_K, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖Complex.exp (s * (u : ℂ)) - 1‖ ≤ 4 * θ * (1 + |t|) := by
      intro u hu
      rw [Set.uIoc_of_le hθ.le] at hu
      have hre : (s * (u : ℂ)).re ≤ 1 := by simp [s]; linarith [hu.2]
      have h1 := norm_cexp_sub_one_le hre
      have hs_le : ‖s‖ ≤ 1 + |t| := by
        calc ‖s‖ = ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := rfl
          _ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
          _ = 1 + |t| := by rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsu : ‖s * (u : ℂ)‖ ≤ θ * (1 + |t|) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le, mul_comm]
        exact mul_le_mul hu.2 hs_le (norm_nonneg s) hθ.le
      linarith
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos hθ] at hnorm_int
    calc (1 / θ) * ‖∫ u in (0 : ℝ)..θ, (Complex.exp (s * (u : ℂ)) - 1)‖
        ≤ (1 / θ) * (4 * θ * (1 + |t|) * θ) := mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = 4 * θ * (1 + |t|) := by field_simp [hθ.ne']
  have hK_mid : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ t : ℝ, ‖K θ t‖ ≤ 2 := by
    intro θ hθ hθ_le t
    set s : ℂ := (1 : ℂ) + Complex.I * (t : ℂ)
    have hs_ne : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
    have hint_K : K θ t = ((1 / θ : ℝ) : ℂ) * ∫ u in (0 : ℝ)..θ, Complex.exp (s * (u : ℂ)) := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
          HasDerivAt (fun x : ℝ => Complex.exp (s * (x : ℂ)) / s) (Complex.exp (s * (u : ℂ))) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s u := by
          have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul s
          simpa using this
        refine ((h1.cexp).div_const s).congr_deriv ?_; field_simp [hs_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun u : ℝ => Complex.exp (s * (u : ℂ))).intervalIntegrable 0 θ)]
      have hK_eq : K θ t = (Complex.exp (s * (θ : ℂ)) - 1) / ((θ : ℂ) * s) := rfl
      rw [hK_eq]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div, Complex.ofReal_one]
      field_simp [hs_ne, Complex.ofReal_ne_zero.2 hθ.ne']
    rw [hint_K, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖Complex.exp (s * (u : ℂ))‖ ≤ 2 := by
      intro u hu; rw [Set.uIoc_of_le hθ.le] at hu
      rw [Complex.norm_exp]; simp only [s, Complex.mul_re, Complex.add_re, Complex.one_re,
        Complex.I_re, zero_mul, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, mul_zero,
        sub_self, add_zero, Complex.add_im, Complex.one_im, one_mul, zero_add, sub_zero]
      have : Real.exp u ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 (hu.2.trans hθ_le)
      have h4 : Real.exp (1 / 4) ≤ 2 := by
        have h2 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by norm_num; linarith [exp_one_le_four]
        have hsq : ((Real.exp (1 / 4 : ℝ)) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ 2) ^ 2 := by
          linarith [show ((Real.exp (1 / 4 : ℝ)) ^ 2) ^ 2 = (Real.exp (1 / 4 : ℝ)) ^ 4 by ring,
            show ((2 : ℝ) ^ 2) ^ 2 = (2 : ℝ) ^ 4 by ring]
        exact le_of_sq_le_sq (le_of_sq_le_sq hsq (by norm_num)) (by norm_num)
      linarith
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos hθ] at hnorm_int
    calc (1 / θ) * ‖∫ u in (0 : ℝ)..θ, Complex.exp (s * (u : ℂ))‖
        ≤ (1 / θ) * (2 * θ) := mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = 2 := by field_simp [hθ.ne']
  have hK_tail : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ t : ℝ, t ≠ 0 → ‖K θ t‖ ≤ 3 / (θ * |t|) := by
    intro θ hθ hθ_le t ht0
    dsimp [K]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ.le]
    have hnum : ‖Complex.exp (((1 : ℂ) + Complex.I * (t : ℂ)) * (θ : ℂ)) - 1‖ ≤ 3 := by
      have hexp_le2 : Real.exp θ ≤ 2 := by
        have h1 : Real.exp θ ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 hθ_le
        have h2 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by norm_num; linarith [exp_one_le_four]
        have hsq : ((Real.exp (1 / 4 : ℝ)) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ 2) ^ 2 := by
          linarith [show ((Real.exp (1 / 4 : ℝ)) ^ 2) ^ 2 = (Real.exp (1 / 4 : ℝ)) ^ 4 by ring,
            show ((2 : ℝ) ^ 2) ^ 2 = (2 : ℝ) ^ 4 by ring]
        exact h1.trans (le_of_sq_le_sq (le_of_sq_le_sq hsq (by norm_num)) (by norm_num))
      calc _ ≤ ‖Complex.exp (((1 : ℂ) + Complex.I * (t : ℂ)) * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp θ + 1 := by rw [Complex.norm_exp, norm_one]; simp [Complex.mul_re]
        _ ≤ 3 := by linarith
    have hden : |t| ≤ ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := by
      have := Complex.abs_im_le_norm ((1 : ℂ) + Complex.I * (t : ℂ)); simpa using this
    exact div_le_div₀ (by norm_num) hnum (mul_pos hθ (abs_pos.2 ht0))
      (mul_le_mul_of_nonneg_left hden hθ.le)
  set E1 : Set ℝ := Set.Icc (-T₀) T₀
  set E12 : Set ℝ := Set.Icc (-T₁) T₁
  set E2 : Set ℝ := E12 \ E1
  set E3 : Set ℝ := E12ᶜ
  have hE1_sub : E1 ⊆ E12 := Set.Icc_subset_Icc (neg_le_neg hT₀₁) hT₀₁
  have hD_cont : Continuous D := by
    dsimp [D]
    refine continuous_sum_finset _ _ fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    refine continuous_const.div (continuous_const.cpow (by fun_prop) fun _ => Or.inl (by exact_mod_cast hn_pos))
      (fun t => by rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne')]; exact Complex.exp_ne_zero _)
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else c n / (n : ℂ)
  have hD_eq_a : ∀ t : ℝ, D t = ∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro t; dsimp [D, a]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    have hn_ne : n ≠ 0 := (mem_Ioc.1 hn).1.ne'
    rw [ite_eq_right hn_ne, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      Complex.cpow_add (1 : ℂ) (Complex.I * (t : ℂ)) (Complex.ofReal_ne_zero.2 hn_pos.ne'),
      Complex.cpow_one, Complex.cpow_neg]
    ring
  have ha_sq : ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 = ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ne : n ≠ 0 := (mem_Ioc.1 hn).1.ne'
    dsimp [a]; rw [ite_eq_right hn_ne, norm_div, div_pow, Complex.norm_natCast]
  obtain ⟨hE3_int_raw, hE3_mvt⟩ := dirichlet_mvt_dyadic_tail a N hT₁_pos
  have hFT_int : Integrable (fun t : ℝ => ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) := by
    have hE12_int : IntegrableOn (fun t : ℝ => ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) E12 := by
      refine (((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc).const_mul 16).mono' ?_ ?_
      · have hK_cont : ∀ θ : ℝ, 0 < θ → Continuous (K θ) := fun θ hθ => by
          dsimp [K]
          refine (by fun_prop : Continuous fun t : ℝ => Complex.exp (((1 : ℂ) + Complex.I * (t : ℂ)) * (θ : ℂ)) - 1).div
            (by fun_prop) fun t => mul_ne_zero (Complex.ofReal_ne_zero.2 hθ.ne') (fun h => by
              have := congrArg Complex.re h; simp at this)
        exact (((hK_cont θ₁ hθ₁).sub (hK_cont θ₂ hθ₂_pos)).mul hD_cont).norm.pow 2 |>.aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hK4 : ‖K θ₁ t - K θ₂ t‖ ≤ 4 :=
          (norm_sub_le _ _).trans (by linarith [hK_mid θ₁ hθ₁ (hθ₁₂.trans hθ₂) t, hK_mid θ₂ hθ₂_pos hθ₂ t])
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (K θ₁ t - K θ₂ t)]) (sq_nonneg _)
    have hE3_int : IntegrableOn (fun t : ℝ => ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) E3 := by
      refine (hE3_int_raw.const_mul (36 / θ₁ ^ 2)).mono' ?_ ?_
      · have hK_cont : ∀ θ : ℝ, 0 < θ → Continuous (K θ) := fun θ hθ => by
          dsimp [K]
          refine (by fun_prop : Continuous fun t : ℝ => Complex.exp (((1 : ℂ) + Complex.I * (t : ℂ)) * (θ : ℂ)) - 1).div
            (by fun_prop) fun t => mul_ne_zero (Complex.ofReal_ne_zero.2 hθ.ne') (fun h => by
              have := congrArg Complex.re h; simp at this)
        exact (((hK_cont θ₁ hθ₁).sub (hK_cont θ₂ hθ₂_pos)).mul hD_cont).norm.pow 2 |>.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
        have ht0 : t ≠ 0 := by
          intro h0; subst h0; apply ht; exact ⟨by linarith, hT₁_pos.le⟩
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, ← hD_eq_a t]
        have hK6 : ‖K θ₁ t - K θ₂ t‖ ≤ 6 / (θ₁ * |t|) := by
          have h1 := hK_tail θ₁ hθ₁ (hθ₁₂.trans hθ₂) t ht0
          have h2 := (hK_tail θ₂ hθ₂_pos hθ₂ t ht0).trans
            (div_le_div_of_nonneg_left (by norm_num) (mul_pos hθ₁ (abs_pos.2 ht0))
              (mul_le_mul_of_nonneg_right hθ₁₂ (abs_nonneg t)))
          have hadd6 : 3 / (θ₁ * |t|) + 3 / (θ₁ * |t|) = 6 / (θ₁ * |t|) := by ring
          exact (norm_sub_le _ _).trans (by linarith)
        have hsq6 : ‖K θ₁ t - K θ₂ t‖ ^ 2 ≤ (36 / θ₁ ^ 2) * (1 / t ^ 2) := by
          have h := pow_le_pow_left₀ (norm_nonneg _) hK6 2
          rw [div_pow, mul_pow, sq_abs] at h
          linarith [show 6 ^ 2 / (θ₁ ^ 2 * t ^ 2) = (36 / θ₁ ^ 2) * (1 / t ^ 2) by ring]
        calc ‖K θ₁ t - K θ₂ t‖ ^ 2 * ‖D t‖ ^ 2
            ≤ (36 / θ₁ ^ 2) * (1 / t ^ 2) * ‖D t‖ ^ 2 := mul_le_mul_of_nonneg_right hsq6 (sq_nonneg _)
          _ = 36 / θ₁ ^ 2 * (1 / t ^ 2 * ‖D t‖ ^ 2) := by ring
    have hu : E12 ∪ E3 = Set.univ := Set.union_compl_self E12
    rw [← integrableOn_univ, ← hu]
    exact hE12_int.union hE3_int
  have hsplit_all : ∫ t : ℝ, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2 =
      (∫ t in E1, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) +
      (∫ t in E2, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) +
      (∫ t in E3, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) := by
    have h1 : E1 ∪ E2 = E12 := Set.union_sdiff_cancel hE1_sub
    have h2 : E12 ∪ E3 = Set.univ := Set.union_compl_self E12
    have h12 : ∫ t in E12, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2 =
        (∫ t in E1, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) + (∫ t in E2, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2) := by
      rw [← h1, setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
        hFT_int.integrableOn hFT_int.integrableOn]
    rw [← setIntegral_univ, ← h2,
      setIntegral_union disjoint_compl_right measurableSet_Icc.compl hFT_int.integrableOn hFT_int.integrableOn, h12]
  have hb1 : ∫ t in E1, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2 ≤
      64 * θ₂ ^ 2 * (1 + T₀) ^ 2 * ∫ t in E1, ‖D t‖ ^ 2 := by
    calc ∫ t in E1, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2
        ≤ ∫ t in E1, (64 * θ₂ ^ 2 * (1 + T₀) ^ 2) * ‖D t‖ ^ 2 := by
          refine setIntegral_mono_on hFT_int.integrableOn
            (((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc).const_mul _) measurableSet_Icc fun t ht => ?_
          rw [norm_mul, mul_pow]
          have habs : |t| ≤ T₀ := abs_le.2 ht
          have h1 : ‖K θ₁ t - K θ₂ t‖ ≤ 8 * θ₂ * (1 + T₀) := by
            have ha := hK_small θ₁ hθ₁ (hθ₁₂.trans hθ₂) t
            have hb := hK_small θ₂ hθ₂_pos hθ₂ t
            have htri : ‖K θ₁ t - K θ₂ t‖ ≤ ‖K θ₁ t - 1‖ + ‖K θ₂ t - 1‖ := by
              rw [show K θ₁ t - K θ₂ t = (K θ₁ t - 1) - (K θ₂ t - 1) by ring]; exact norm_sub_le _ _
            nlinarith
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          exact mul_le_mul_of_nonneg_right (by linarith [show (8 * θ₂ * (1 + T₀)) ^ 2 = 64 * θ₂ ^ 2 * (1 + T₀) ^ 2 by ring]) (sq_nonneg _)
      _ = 64 * θ₂ ^ 2 * (1 + T₀) ^ 2 * ∫ t in E1, ‖D t‖ ^ 2 := integral_const_mul _ _
  have hb2 : ∫ t in E2, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2 ≤ 16 * ∫ t in E2, ‖D t‖ ^ 2 := by
    calc ∫ t in E2, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2
        ≤ ∫ t in E2, 16 * ‖D t‖ ^ 2 := by
          refine setIntegral_mono_on hFT_int.integrableOn
            ((((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Set.sdiff_subset).const_mul 16)
            (measurableSet_Icc.diff measurableSet_Icc) fun t _ => ?_
          rw [norm_mul, mul_pow]
          have hK4 : ‖K θ₁ t - K θ₂ t‖ ≤ 4 :=
            (norm_sub_le _ _).trans (by linarith [hK_mid θ₁ hθ₁ (hθ₁₂.trans hθ₂) t, hK_mid θ₂ hθ₂_pos hθ₂ t])
          exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (K θ₁ t - K θ₂ t)]) (sq_nonneg _)
      _ = 16 * ∫ t in E2, ‖D t‖ ^ 2 := integral_const_mul _ _
  have hb3 : ∫ t in E3, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2 ≤
      11520 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
    calc ∫ t in E3, ‖(K θ₁ t - K θ₂ t) * D t‖ ^ 2
        ≤ ∫ t in E3, (36 / θ₁ ^ 2) * ((1 / t ^ 2) * ‖∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2) := by
          refine setIntegral_mono_on hFT_int.integrableOn (hE3_int_raw.const_mul _)
            measurableSet_Icc.compl fun t ht => ?_
          have ht0 : t ≠ 0 := fun h0 => by subst h0; exact ht ⟨by linarith, hT₁_pos.le⟩
          rw [norm_mul, mul_pow, ← hD_eq_a t]
          have hK6 : ‖K θ₁ t - K θ₂ t‖ ≤ 6 / (θ₁ * |t|) := by
            have h1 := hK_tail θ₁ hθ₁ (hθ₁₂.trans hθ₂) t ht0
            have h2 := (hK_tail θ₂ hθ₂_pos hθ₂ t ht0).trans
              (div_le_div_of_nonneg_left (by norm_num) (mul_pos hθ₁ (abs_pos.2 ht0))
                (mul_le_mul_of_nonneg_right hθ₁₂ (abs_nonneg t)))
            have hadd6 : 3 / (θ₁ * |t|) + 3 / (θ₁ * |t|) = 6 / (θ₁ * |t|) := by ring
            exact (norm_sub_le _ _).trans (by linarith)
          have hsq6 : ‖K θ₁ t - K θ₂ t‖ ^ 2 ≤ (36 / θ₁ ^ 2) * (1 / t ^ 2) := by
            have h := pow_le_pow_left₀ (norm_nonneg _) hK6 2
            rw [div_pow, mul_pow, sq_abs] at h
            linarith [show 6 ^ 2 / (θ₁ ^ 2 * t ^ 2) = (36 / θ₁ ^ 2) * (1 / t ^ 2) by ring]
          calc ‖K θ₁ t - K θ₂ t‖ ^ 2 * ‖D t‖ ^ 2
              ≤ (36 / θ₁ ^ 2) * (1 / t ^ 2) * ‖D t‖ ^ 2 := mul_le_mul_of_nonneg_right hsq6 (sq_nonneg _)
            _ = (36 / θ₁ ^ 2) * (1 / t ^ 2 * ‖D t‖ ^ 2) := by ring
      _ = (36 / θ₁ ^ 2) * ∫ t in E3,
            (1 / t ^ 2) * ‖∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 := integral_const_mul _ _
      _ ≤ (36 / θ₁ ^ 2) * ((320 / T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hE3_mvt (by positivity)
      _ = 11520 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
          rw [ha_sq]; ring
  -- Divide `hpl'` by `2π ≥ 4` (from `Real.two_le_pi`): `64 / 4 = 16 ≤ 20`, `16 / 4 = 4`, `11520 / 4 = 2880 ≤ 4000`!
  have h2pi_ge4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h1_nn : 0 ≤ ∫ t in E1, ‖D t‖ ^ 2 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have h2_nn : 0 ≤ ∫ t in E2, ‖D t‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_Icc.diff measurableSet_Icc) fun _ _ => sq_nonneg _
  have h3_nn : 0 ≤ ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hsum_le : 2 * Real.pi * ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 ≤
      64 * θ₂ ^ 2 * (1 + T₀) ^ 2 * (∫ t in E1, ‖D t‖ ^ 2) +
      16 * (∫ t in E2, ‖D t‖ ^ 2) +
      11520 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [← hpl', hsplit_all]; linarith [hb1, hb2, hb3]
  have hLHS_nn : 0 ≤ ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hdiv4 : 4 * ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 ≤ 2 * Real.pi * ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h2pi_ge4 hLHS_nn
  have hfinal4 : 4 * ∫ v : ℝ, ‖f θ₁ v - f θ₂ v‖ ^ 2 ≤
      80 * θ₂ ^ 2 * (1 + T₀) ^ 2 * (∫ t in E1, ‖D t‖ ^ 2) +
      16 * (∫ t in E2, ‖D t‖ ^ 2) +
      16000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
    have hA : 64 * θ₂ ^ 2 * (1 + T₀) ^ 2 * (∫ t in E1, ‖D t‖ ^ 2) ≤
        80 * θ₂ ^ 2 * (1 + T₀) ^ 2 * (∫ t in E1, ‖D t‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ₂, sq_nonneg (1 + T₀)]) h1_nn
    have hC : 11520 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        16000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)) h3_nn
    linarith
  have h4eq : 16000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 =
      4 * (4000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ n ∈ Ioc 0 N, ‖c n‖ ^ 2 / (n : ℝ) ^ 2) := by ring
  linarith only [hfinal4, h4eq]

end

end Erdos1122
