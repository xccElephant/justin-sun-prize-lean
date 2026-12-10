/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Moments
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.ModEq
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Elementary Proof of Hildebrand's Rigidity Step (Eliminating `ErdosV` and `HildebrandCorollary`)

Proves unconditionally: if `f : ℕ → ℝ` is additive, `decreaseCount f X / X → 0`, and
`TruncatedPrimeSummable f c` holds for some `c : ℝ`, then `0 ≤ c` and
`∀ n > 0, f n = c * log n`.

The proof bypasses both `ErdosV` and `HildebrandCorollary` completely:
1. Direct CRT + Turán–Kubilius tail approximation shows that the empirical characteristic
   function `X⁻¹ ∑_{n ≤ X} exp(i t (g(n+1) - g(n)))` of `g(n) = f(n) - c log n` converges
   pointwise to the real Euler product `Φ(t) = ∏_p φ_p(t)`.
2. Integrating against `e^{-t}` on `(0, ∞)` yields both tightness (from `Re Φ(t) → 1` as `t → 0`)
   and vanishing of `X⁻¹ ∑_{n ≤ X} Δ_n / (1 + Δ_n^2)` (from `Im Φ(t) = 0`), which combined with
   `decreaseCount f X / X → 0` forces `Δ_n → 0` in density and hence `Φ(t) = 1` for all `t`.
3. Each Euler factor `φ_p(t)` is a convex combination of `1` and `cos(t g(p^k))` with strictly
   positive weights, so `∏_p φ_p(t) = 1` forces `φ_p(t) = 1` for all `p, t`, hence
   `g(p^k) = 0` for all prime powers `p^k`, hence `f(n) = c log n` for all `n > 0`.
-/

@[expose] public section

open Finset Filter Topology Real MeasureTheory
open scoped Nat.Prime

namespace Erdos1122

noncomputable section

/-- Real Euler factor `φ_p(t) = 1 - 2/p + 2(1 - 1/p) ∑_{m ≥ 0} cos(t g(p^{m+1})) / p^{m+1}`. -/
def hildebrandFactor (g : ℕ → ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  1 - 2 / (p : ℝ) + 2 * (1 - 1 / (p : ℝ)) *
    ∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))

/-- Truncated Euler factor at exponent cutoff `M`. -/
def hildebrandFactorTrunc (g : ℕ → ℝ) (p M : ℕ) (t : ℝ) : ℝ :=
  1 - 2 / (p : ℝ) + 2 / ((p : ℝ) ^ (M + 1)) +
    2 * (1 - 1 / (p : ℝ)) * ∑ k ∈ Icc 1 M, Real.cos (t * g (p ^ k)) / ((p : ℝ) ^ k)

/-- Geometric series identity `∑' m, 1 / p^(m+1) = 1 / (p - 1)` for `p ≥ 2`. -/
lemma tsum_inv_pow_succ {p : ℕ} (hp : 2 ≤ p) :
    (∑' m : ℕ, (1 : ℝ) / ((p : ℝ) ^ (m + 1))) = 1 / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1 : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) =
      fun m => (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
    ext m; rw [pow_succ', inv_pow, one_div, mul_inv]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- Summability of `cos(t g(p^{m+1})) / p^{m+1}` for `p ≥ 2`. -/
lemma summable_cos_div_pow_succ (g : ℕ → ℝ) {p : ℕ} (hp : 2 ≤ p) (t : ℝ) :
    Summable (fun m : ℕ => Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hdom : Summable (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) := by
    have h1 : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) =
        fun m => (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
      ext m; rw [pow_succ', inv_pow, one_div, mul_inv]
    rw [h1]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos _)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (pow_pos hp_pos _).le

/-- `hildebrandFactor g p 0 = 1` for every prime `p`. -/
lemma hildebrandFactor_zero (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    hildebrandFactor g p 0 = 1 := by
  unfold hildebrandFactor
  simp only [zero_mul, Real.cos_zero]
  rw [tsum_inv_pow_succ hp.two_le]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  field_simp
  ring

/-- `1 - hildebrandFactor g p t = 2(1 - 1/p) ∑' m, (1 - cos(t g(p^{m+1}))) / p^{m+1}`. -/
lemma one_sub_hildebrandFactor (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    1 - hildebrandFactor g p t =
      2 * (1 - 1 / (p : ℝ)) *
        ∑' m : ℕ, (1 - Real.cos (t * g (p ^ (m + 1)))) / ((p : ℝ) ^ (m + 1)) := by
  have hdom : Summable (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) =
        fun m => (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
      ext m; rw [pow_succ', inv_pow, one_div, mul_inv]
    rw [h1]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  have hsub := hdom.tsum_sub (summable_cos_div_pow_succ g hp.two_le t)
  have hcongr : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1)) -
      Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))) =
      fun m => (1 - Real.cos (t * g (p ^ (m + 1)))) / ((p : ℝ) ^ (m + 1)) := by
    ext m; rw [sub_div]
  rw [← hcongr, hsub, tsum_inv_pow_succ hp.two_le]
  unfold hildebrandFactor
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hid : 2 * (1 - 1 / (p : ℝ)) * (1 / ((p : ℝ) - 1)) = 2 / (p : ℝ) := by
    field_simp
  linarith [mul_sub (2 * (1 - 1 / (p : ℝ))) (1 / ((p : ℝ) - 1))
    (∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1)))]

/-- Every Euler factor satisfies `|hildebrandFactor g p t| ≤ 1`. -/
lemma abs_hildebrandFactor_le_one (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    |hildebrandFactor g p t| ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1m : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have h2p : 0 ≤ 1 - 2 / (p : ℝ) := by
    have : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hp2
    linarith
  have hdom : Summable (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) := by
    have h1 : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) =
        fun m => (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
      ext m; rw [pow_succ', inv_pow, one_div, mul_inv]
    rw [h1]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  have hsum_le : |∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))| ≤
      1 / ((p : ℝ) - 1) := by
    rw [← tsum_inv_pow_succ hp.two_le]
    calc |∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))|
        ≤ ∑' m : ℕ, |Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))| := by
          have hnorm := norm_tsum_le_tsum_norm (summable_cos_div_pow_succ g hp.two_le t).norm
          simpa only [Real.norm_eq_abs] using hnorm
      _ ≤ ∑' m : ℕ, (1 : ℝ) / ((p : ℝ) ^ (m + 1)) := by
          apply Summable.tsum_le_tsum _ (summable_cos_div_pow_succ g hp.two_le t).abs hdom
          intro m
          rw [abs_div, abs_of_pos (pow_pos hp_pos _)]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (pow_pos hp_pos _).le
  have hid : 2 * (1 - 1 / (p : ℝ)) * (1 / ((p : ℝ) - 1)) = 2 / (p : ℝ) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  unfold hildebrandFactor
  calc |1 - 2 / (p : ℝ) + 2 * (1 - 1 / (p : ℝ)) *
          ∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))|
      ≤ |1 - 2 / (p : ℝ)| + |2 * (1 - 1 / (p : ℝ)) *
          ∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))| := abs_add_le _ _
    _ = (1 - 2 / (p : ℝ)) + 2 * (1 - 1 / (p : ℝ)) *
          |∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))| := by
        rw [abs_of_nonneg h2p, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (1 - 2 / (p : ℝ)) + 2 * (1 - 1 / (p : ℝ)) * (1 / ((p : ℝ) - 1)) := by gcongr
    _ = 1 := by rw [hid]; ring

/-- Quantitative bound on `|1 - hildebrandFactor g p t|`:
`|1 - hildebrandFactor g p t| ≤ 4 * max (t ^ 2) 1 * min (g p ^ 2) 1 / p + 8 / p ^ 2`. -/
lemma abs_one_sub_hildebrandFactor_le (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    |1 - hildebrandFactor g p t| ≤
      4 * max (t ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) + 8 / ((p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1m : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have h1m_le : 1 - 1 / (p : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have hterm_nn : ∀ m : ℕ, 0 ≤ (1 - Real.cos (t * g (p ^ (m + 1)))) / ((p : ℝ) ^ (m + 1)) :=
    fun m => div_nonneg (by linarith [Real.cos_le_one (t * g (p ^ (m + 1)))]) (by positivity)
  have hdom : Summable (fun m : ℕ => (2 : ℝ) / ((p : ℝ) ^ (m + 1))) := by
    have h1 : (fun m : ℕ => (2 : ℝ) / ((p : ℝ) ^ (m + 1))) =
        fun m => (2 / (p : ℝ)) * ((p : ℝ)⁻¹) ^ m := by
      ext m; rw [pow_succ', inv_pow]; ring
    rw [h1]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  have hsumm : Summable (fun m : ℕ => (1 - Real.cos (t * g (p ^ (m + 1)))) / ((p : ℝ) ^ (m + 1))) := by
    refine Summable.of_nonneg_of_le hterm_nn (fun m => ?_) hdom
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * g (p ^ (m + 1)))]) (by positivity)
  rw [one_sub_hildebrandFactor g hp t, abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg hterm_nn))]
  rw [hsumm.tsum_eq_zero_add]
  -- Bound the `m = 0` term: `1 - cos(t g(p)) ≤ 2 * max(t^2, 1) * min(g(p)^2, 1)`
  have h0_le : 1 - Real.cos (t * g p) ≤ 2 * max (t ^ 2) 1 * min (g p ^ 2) 1 := by
    have hcos_sq : ∀ u : ℝ, 1 - Real.cos u ≤ u ^ 2 / 2 := fun u => by
      have h1 : 1 - Real.cos u = 2 * (Real.sin (u / 2)) ^ 2 := by
        have hcos2 := Real.cos_two_mul (u / 2)
        have hsq := Real.sin_sq_add_cos_sq (u / 2)
        have h2 : 2 * (u / 2) = u := by ring
        rw [h2] at hcos2
        nlinarith
      rw [h1]
      have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
      have hsin2 : (Real.sin (u / 2)) ^ 2 ≤ (u / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have hu2 : (u / 2) ^ 2 = u ^ 2 / 4 := by ring
      linarith
    by_cases hg : g p ^ 2 ≤ 1
    · rw [min_eq_left hg]
      have h1 := hcos_sq (t * g p)
      have ht : t ^ 2 ≤ max (t ^ 2) 1 := le_max_left _ _
      have hprod : (t * g p) ^ 2 = t ^ 2 * g p ^ 2 := by ring
      nlinarith [sq_nonneg (g p)]
    · rw [min_eq_right (le_of_not_ge hg)]
      have h1 : 1 - Real.cos (t * g p) ≤ 2 := by linarith [Real.neg_one_le_cos (t * g p)]
      have hmax : 1 ≤ max (t ^ 2) 1 := le_max_right _ _
      nlinarith
  -- Bound the tail `m ≥ 1`: `∑' m, 2 / p^(m+2) = 2 / (p * (p - 1)) ≤ 4 / p^2`
  have htail_le : ∑' m : ℕ, (1 - Real.cos (t * g (p ^ (m + 1 + 1)))) / ((p : ℝ) ^ (m + 1 + 1)) ≤
      4 / ((p : ℝ) ^ 2) := by
    have hdom2 : Summable (fun m : ℕ => (2 : ℝ) / ((p : ℝ) ^ (m + 2))) := by
      have h1 : (fun m : ℕ => (2 : ℝ) / ((p : ℝ) ^ (m + 2))) =
          fun m => (2 / (p : ℝ) ^ 2) * ((p : ℝ)⁻¹) ^ m := by
        ext m; rw [pow_add, inv_pow]; ring
      rw [h1]
      exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
    have htsum2 : (∑' m : ℕ, (2 : ℝ) / ((p : ℝ) ^ (m + 2))) = 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have h1 : (fun m : ℕ => (2 : ℝ) / ((p : ℝ) ^ (m + 2))) =
          fun m => (2 / (p : ℝ)) * ((1 : ℝ) / ((p : ℝ) ^ (m + 1))) := by
        ext m; rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
      rw [h1, tsum_mul_left, tsum_inv_pow_succ hp.two_le]
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    calc ∑' m : ℕ, (1 - Real.cos (t * g (p ^ (m + 1 + 1)))) / ((p : ℝ) ^ (m + 1 + 1))
        ≤ ∑' m : ℕ, (2 : ℝ) / ((p : ℝ) ^ (m + 2)) := by
          apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).2 hsumm) hdom2
          intro m
          exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * g (p ^ (m + 1 + 1)))])
            (by positivity)
      _ = 2 / ((p : ℝ) * ((p : ℝ) - 1)) := htsum2
      _ ≤ 4 / ((p : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
  have hsum_comb : (1 - Real.cos (t * g (p ^ (0 + 1)))) / ((p : ℝ) ^ (0 + 1)) +
      ∑' m : ℕ, (1 - Real.cos (t * g (p ^ (m + 1 + 1)))) / ((p : ℝ) ^ (m + 1 + 1)) ≤
      2 * max (t ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) + 4 / ((p : ℝ) ^ 2) := by
    simp only [zero_add, pow_one]
    exact add_le_add (div_le_div_of_nonneg_right h0_le (by positivity)) htail_le
  have hmul := mul_le_mul_of_nonneg_left hsum_comb (show 0 ≤ 2 * (1 - 1 / (p : ℝ)) by positivity)
  have hle2 : 2 * (1 - 1 / (p : ℝ)) * (2 * max (t ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) + 4 / ((p : ℝ) ^ 2)) ≤
      2 * (2 * max (t ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) + 4 / ((p : ℝ) ^ 2)) := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hring : 2 * (2 * max (t ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) + 4 / ((p : ℝ) ^ 2)) =
      4 * max (t ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) + 8 / ((p : ℝ) ^ 2) := by ring
  linarith

/-- Continuity of `t ↦ hildebrandFactor g p t` for any prime `p`. -/
lemma continuous_hildebrandFactor (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    Continuous (hildebrandFactor g p) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hdom : Summable (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) := by
    have h1 : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + 1))) =
        fun m => (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
      ext m; rw [pow_succ', inv_pow, one_div, mul_inv]
    rw [h1]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  have htsum_cont : Continuous (fun t : ℝ =>
      ∑' m : ℕ, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1))) := by
    refine continuous_tsum (fun m => by fun_prop) hdom fun m t => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos _)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (pow_pos hp_pos _).le
  unfold hildebrandFactor
  exact continuous_const.add (continuous_const.mul htsum_cont)

/-- Key rigidity lemma: if `hildebrandFactor g p t = 1` for all `t : ℝ`, then `g (p ^ (m + 1)) = 0`
for all `m : ℕ`. -/
lemma eq_zero_of_hildebrandFactor_eq_one (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime)
    (h1 : ∀ t : ℝ, hildebrandFactor g p t = 1) (m : ℕ) : g (p ^ (m + 1)) = 0 := by
  by_contra hne
  let t : ℝ := Real.pi / g (p ^ (m + 1))
  have hcos : Real.cos (t * g (p ^ (m + 1))) = -1 := by
    dsimp [t]
    rw [div_mul_cancel₀ _ hne, Real.cos_pi]
  have hsub := one_sub_hildebrandFactor g hp t
  rw [h1 t, sub_self] at hsub
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1m : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hterm_nn : ∀ k : ℕ, 0 ≤ (1 - Real.cos (t * g (p ^ (k + 1)))) / ((p : ℝ) ^ (k + 1)) :=
    fun k => div_nonneg (by linarith [Real.cos_le_one (t * g (p ^ (k + 1)))]) (by positivity)
  have hdom : Summable (fun k : ℕ => (2 : ℝ) / ((p : ℝ) ^ (k + 1))) := by
    have h' : (fun k : ℕ => (2 : ℝ) / ((p : ℝ) ^ (k + 1))) =
        fun k => (2 / (p : ℝ)) * ((p : ℝ)⁻¹) ^ k := by
      ext k; rw [pow_succ', inv_pow]; ring
    rw [h']
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  have hsumm : Summable (fun k : ℕ => (1 - Real.cos (t * g (p ^ (k + 1)))) / ((p : ℝ) ^ (k + 1))) :=
    Summable.of_nonneg_of_le hterm_nn (fun k =>
      div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * g (p ^ (k + 1)))]) (by positivity))
      hdom
  have hpos_m : 0 < (1 - Real.cos (t * g (p ^ (m + 1)))) / ((p : ℝ) ^ (m + 1)) := by
    rw [hcos]
    positivity
  have htsum_pos : 0 < ∑' k : ℕ, (1 - Real.cos (t * g (p ^ (k + 1)))) / ((p : ℝ) ^ (k + 1)) :=
    lt_of_lt_of_le hpos_m (hsumm.le_tsum m fun k _ => hterm_nn k)
  nlinarith

/-- Truncation error between `hildebrandFactorTrunc g p M t` and `hildebrandFactor g p t` is
at most `4 / p ^ (M + 1)`. -/
lemma abs_hildebrandFactorTrunc_sub_le (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (M : ℕ) (t : ℝ) :
    |hildebrandFactorTrunc g p M t - hildebrandFactor g p t| ≤ 4 / ((p : ℝ) ^ (M + 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1m_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have h1m_le : 1 - 1 / (p : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have hsumm := summable_cos_div_pow_succ g hp.two_le t
  have hsplit := hsumm.sum_add_tsum_nat_add M
  have hsum_eq : ∑ k ∈ Icc 1 M, Real.cos (t * g (p ^ k)) / ((p : ℝ) ^ k) =
      ∑ m ∈ range M, Real.cos (t * g (p ^ (m + 1))) / ((p : ℝ) ^ (m + 1)) := by
    refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
    · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
    · intro m hm; simp only [mem_range] at hm
      exact ⟨m + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [mem_Icc] at hk
      rw [show k - 1 + 1 = k by omega]
  have hdiff : hildebrandFactorTrunc g p M t - hildebrandFactor g p t =
      2 / ((p : ℝ) ^ (M + 1)) - 2 * (1 - 1 / (p : ℝ)) *
        ∑' m : ℕ, Real.cos (t * g (p ^ (m + M + 1))) / ((p : ℝ) ^ (m + M + 1)) := by
    unfold hildebrandFactorTrunc hildebrandFactor
    rw [hsum_eq, ← hsplit]
    ring
  rw [hdiff]
  have hdom : Summable (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + M + 1))) := by
    have h1 : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + M + 1))) =
        fun m => (1 / (p : ℝ) ^ (M + 1)) * ((p : ℝ)⁻¹) ^ m := by
      ext m
      rw [show m + M + 1 = (M + 1) + m by omega, pow_add, inv_pow]
      ring
    rw [h1]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  have htsum_dom : (∑' m : ℕ, (1 : ℝ) / ((p : ℝ) ^ (m + M + 1))) =
      (1 / ((p : ℝ) ^ (M + 1))) * (1 / (1 - (p : ℝ)⁻¹)) := by
    have h1 : (fun m : ℕ => (1 : ℝ) / ((p : ℝ) ^ (m + M + 1))) =
        fun m => (1 / (p : ℝ) ^ (M + 1)) * ((p : ℝ)⁻¹) ^ m := by
      ext m
      rw [show m + M + 1 = (M + 1) + m by omega, pow_add, inv_pow]
      ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))]
    ring
  have htail : |∑' m : ℕ, Real.cos (t * g (p ^ (m + M + 1))) / ((p : ℝ) ^ (m + M + 1))| ≤
      (1 / ((p : ℝ) ^ (M + 1))) * (1 / (1 - (p : ℝ)⁻¹)) := by
    rw [← htsum_dom]
    calc |∑' m : ℕ, Real.cos (t * g (p ^ (m + M + 1))) / ((p : ℝ) ^ (m + M + 1))|
        ≤ ∑' m : ℕ, |Real.cos (t * g (p ^ (m + M + 1))) / ((p : ℝ) ^ (m + M + 1))| := by
          have hnorm := norm_tsum_le_tsum_norm ((summable_nat_add_iff M).2 hsumm).norm
          simpa only [Real.norm_eq_abs] using hnorm
      _ ≤ ∑' m : ℕ, (1 : ℝ) / ((p : ℝ) ^ (m + M + 1)) := by
          apply Summable.tsum_le_tsum _ ((summable_nat_add_iff M).2 hsumm).abs hdom
          intro m
          rw [abs_div, abs_of_pos (pow_pos hp_pos _)]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (pow_pos hp_pos _).le
  have hid : (1 - 1 / (p : ℝ)) * (1 / (1 - (p : ℝ)⁻¹)) = 1 := by
    have h1m0 : 1 - (p : ℝ)⁻¹ ≠ 0 := by
      have := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)
      linarith
    rw [one_div, one_div]
    exact mul_inv_cancel₀ h1m0
  calc |2 / ((p : ℝ) ^ (M + 1)) - 2 * (1 - 1 / (p : ℝ)) *
          ∑' m : ℕ, Real.cos (t * g (p ^ (m + M + 1))) / ((p : ℝ) ^ (m + M + 1))|
      ≤ |2 / ((p : ℝ) ^ (M + 1))| + |2 * (1 - 1 / (p : ℝ)) *
          ∑' m : ℕ, Real.cos (t * g (p ^ (m + M + 1))) / ((p : ℝ) ^ (m + M + 1))| := abs_sub _ _
    _ = 2 / ((p : ℝ) ^ (M + 1)) + 2 * (1 - 1 / (p : ℝ)) *
          |∑' m : ℕ, Real.cos (t * g (p ^ (m + M + 1))) / ((p : ℝ) ^ (m + M + 1))| := by
        rw [abs_of_pos (by positivity), abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 2 / ((p : ℝ) ^ (M + 1)) + 2 * (1 - 1 / (p : ℝ)) *
          ((1 / ((p : ℝ) ^ (M + 1))) * (1 / (1 - (p : ℝ)⁻¹))) := by gcongr
    _ = 4 / ((p : ℝ) ^ (M + 1)) := by
        have : 2 * (1 - 1 / (p : ℝ)) * ((1 / ((p : ℝ) ^ (M + 1))) * (1 / (1 - (p : ℝ)⁻¹))) =
            2 / ((p : ℝ) ^ (M + 1)) * ((1 - 1 / (p : ℝ)) * (1 / (1 - (p : ℝ)⁻¹))) := by ring
        rw [this, hid, mul_one]; ring

/-- Local `p`-adic contribution truncated at exponent `M`. -/
def localVal (g : ℕ → ℝ) (p M n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 M, if p ^ k ∣ n ∧ ¬ p ^ (k + 1) ∣ n then g (p ^ k) else 0

/-- Local increment `localVal g p M (n + 1) - localVal g p M n`. -/
def localDiff (g : ℕ → ℝ) (p M n : ℕ) : ℝ :=
  localVal g p M (n + 1) - localVal g p M n

lemma localVal_periodic (g : ℕ → ℝ) (p M : ℕ) {a b : ℕ} (h : a ≡ b [MOD p ^ (M + 1)]) :
    localVal g p M a = localVal g p M b := by
  unfold localVal
  apply sum_congr rfl
  intro k hk
  have hkM : k + 1 ≤ M + 1 := by have := (mem_Icc.1 hk).2; omega
  have h1 : p ^ k ∣ a ↔ p ^ k ∣ b := by
    have hdvd : p ^ k ∣ p ^ (M + 1) := Nat.pow_dvd_pow p (by omega)
    exact (h.of_dvd hdvd).dvd_iff (dvd_refl _)
  have h2 : p ^ (k + 1) ∣ a ↔ p ^ (k + 1) ∣ b := by
    have hdvd : p ^ (k + 1) ∣ p ^ (M + 1) := Nat.pow_dvd_pow p hkM
    exact (h.of_dvd hdvd).dvd_iff (dvd_refl _)
  simp only [h1, h2]

lemma localDiff_periodic (g : ℕ → ℝ) (p M : ℕ) {a b : ℕ} (h : a ≡ b [MOD p ^ (M + 1)]) :
    localDiff g p M a = localDiff g p M b := by
  unfold localDiff
  rw [localVal_periodic g p M (h.add_right 1), localVal_periodic g p M h]

/-- Single-prime period average of `exp(i t * localDiff g p M r)` over `range (p ^ (M + 1))`
equals `(hildebrandFactorTrunc g p M t : ℂ)`. -/
lemma single_prime_period_avg (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (M : ℕ) (t : ℝ) :
    (∑ r ∈ range (p ^ (M + 1)), Complex.exp ((t * localDiff g p M r : ℝ) * Complex.I)) /
      ((p ^ (M + 1) : ℕ) : ℂ) = (hildebrandFactorTrunc g p M t : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hQ_pos : 0 < p ^ (M + 1) := pow_pos hp_pos _
  -- Partition `range (p ^ (M + 1))` into:
  --  `A k = {r < p^(M+1) | p^k ∥ r}` (`1 ≤ k ≤ M`, card `(p-1) p^(M-k)`)
  --  `B k = {r < p^(M+1) | p^k ∥ (r+1)}` (`1 ≤ k ≤ M`, card `(p-1) p^(M-k)`)
  --  `C = all other r` (where `localDiff g p M r = 0`!).
  -- Note: for `r ∈ A k`, `p ∣ r`, so `¬ p ∣ (r+1)`, hence `localDiff = -g(p^k)`.
  -- For `r ∈ B k`, `p ∣ (r+1)`, so `¬ p ∣ r`, hence `localDiff = +g(p^k)`.
  -- For `r ∈ C`, either `p^(M+1) ∣ r` (`r = 0`) or `p^(M+1) ∣ r+1` (`r = p^(M+1)-1`) or
  -- neither `p ∣ r` nor `p ∣ r+1`: in all three cases `localVal (r+1) = 0` and `localVal r = 0`!
  let R := range (p ^ (M + 1))
  let A : ℕ → Finset ℕ := fun k => R.filter (fun r => p ^ k ∣ r ∧ ¬ p ^ (k + 1) ∣ r)
  let B : ℕ → Finset ℕ := fun k => R.filter (fun r => p ^ k ∣ r + 1 ∧ ¬ p ^ (k + 1) ∣ r + 1)
  have hval_zero_of_not_dvd : ∀ m : ℕ, ¬ p ∣ m → localVal g p M m = 0 := by
    intro m hm
    unfold localVal
    apply sum_eq_zero; intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hnd : ¬ p ^ k ∣ m := fun h => hm ((dvd_pow_self p (by omega : k ≠ 0)).trans h)
    simp [hnd]
  have hval_zero_of_top_dvd : ∀ m : ℕ, p ^ (M + 1) ∣ m → localVal g p M m = 0 := by
    intro m hm
    unfold localVal
    apply sum_eq_zero; intro k hk
    have hkM : k + 1 ≤ M + 1 := by have := (mem_Icc.1 hk).2; omega
    have hd : p ^ (k + 1) ∣ m := (Nat.pow_dvd_pow p hkM).trans hm
    simp [hd]
  have hval_exact : ∀ k ∈ Icc 1 M, ∀ m : ℕ, p ^ k ∣ m ∧ ¬ p ^ (k + 1) ∣ m →
      localVal g p M m = g (p ^ k) := by
    intro k hk m ⟨hd1, hd2⟩
    unfold localVal
    rw [Finset.sum_eq_single k]
    · simp [hd1, hd2]
    · intro j hj hjk
      by_cases hlt : j < k
      · have hdj : p ^ (j + 1) ∣ m := (Nat.pow_dvd_pow p (by omega)).trans hd1
        simp [hdj]
      · have hgt : k + 1 ≤ j := by omega
        have hndj : ¬ p ^ j ∣ m := fun h => hd2 ((Nat.pow_dvd_pow p hgt).trans h)
        simp [hndj]
    · intro hnk; exact absurd hk hnk
  have hnot_both : ∀ r : ℕ, ¬ (p ∣ r ∧ p ∣ r + 1) := by
    intro r ⟨h1, h2⟩
    have hsub := Nat.dvd_sub h2 h1
    rw [Nat.add_sub_cancel_left] at hsub
    exact hp.not_dvd_one hsub
  have hdiff_A : ∀ k ∈ Icc 1 M, ∀ r ∈ A k, localDiff g p M r = -g (p ^ k) := by
    intro k hk r hr
    have hcond := (mem_filter.1 hr).2
    have hpr : p ∣ r := (dvd_pow_self p (by have := (mem_Icc.1 hk).1; omega)).trans hcond.1
    have hnp : ¬ p ∣ r + 1 := fun h => hnot_both r ⟨hpr, h⟩
    unfold localDiff
    rw [hval_zero_of_not_dvd (r + 1) hnp, hval_exact k hk r hcond, zero_sub]
  have hdiff_B : ∀ k ∈ Icc 1 M, ∀ r ∈ B k, localDiff g p M r = g (p ^ k) := by
    intro k hk r hr
    have hcond := (mem_filter.1 hr).2
    have hpr1 : p ∣ r + 1 := (dvd_pow_self p (by have := (mem_Icc.1 hk).1; omega)).trans hcond.1
    have hnp : ¬ p ∣ r := fun h => hnot_both r ⟨h, hpr1⟩
    unfold localDiff
    rw [hval_exact k hk (r + 1) hcond, hval_zero_of_not_dvd r hnp, sub_zero]
  -- Cardinalities of `A k` and `B k`: both equal `(p - 1) * p ^ (M - k)`!
  have hcard_A : ∀ k ∈ Icc 1 M, (A k).card = (p - 1) * p ^ (M - k) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hkM : k ≤ M := (mem_Icc.1 hk).2
    have hsub_eq : A k = R.filter (fun r => p ^ k ∣ r) \ R.filter (fun r => p ^ (k + 1) ∣ r) := by
      ext r; simp only [A, Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hss : R.filter (fun r => p ^ (k + 1) ∣ r) ⊆ R.filter (fun r => p ^ k ∣ r) := by
      intro r hr
      exact mem_filter.2 ⟨(mem_filter.1 hr).1, (Nat.pow_dvd_pow p (by omega)).trans (mem_filter.1 hr).2⟩
    have hcard_dvd : ∀ j : ℕ, j ≤ M + 1 →
        (R.filter (fun r => p ^ j ∣ r)).card = p ^ (M + 1 - j) := by
      intro j hj
      have heq : R.filter (fun r => p ^ j ∣ r) = (range (p ^ (M + 1 - j))).image (fun m => p ^ j * m) := by
        ext r
        simp only [R, mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨hr, ⟨m, rfl⟩⟩
          refine ⟨m, ?_, rfl⟩
          have hpow : p ^ j * p ^ (M + 1 - j) = p ^ (M + 1) := by
            rw [← pow_add, show j + (M + 1 - j) = M + 1 by omega]
          rw [← hpow] at hr
          exact Nat.lt_of_mul_lt_mul_left hr
        · rintro ⟨m, hm, rfl⟩
          refine ⟨?_, dvd_mul_right _ _⟩
          have hpow : p ^ j * p ^ (M + 1 - j) = p ^ (M + 1) := by
            rw [← pow_add, show j + (M + 1 - j) = M + 1 by omega]
          rw [← hpow]
          exact Nat.mul_lt_mul_of_pos_left hm (pow_pos hp_pos j)
      rw [heq, card_image_of_injective _ (mul_right_injective₀ (pow_pos hp_pos j).ne'), card_range]
    rw [hsub_eq, card_sdiff_of_subset hss, hcard_dvd k (by omega), hcard_dvd (k + 1) (by omega)]
    have h1 : M + 1 - k = (M - k) + 1 := by omega
    have h2 : M + 1 - (k + 1) = M - k := by omega
    rw [h1, h2, pow_succ', Nat.sub_mul, one_mul]
  have hcard_B : ∀ k ∈ Icc 1 M, (B k).card = (p - 1) * p ^ (M - k) := by
    intro k hk
    -- Bijection `r ↦ (r + 1) % p^(M+1)` maps `B k` onto `A k`!
    have hbij : (B k).card = (A k).card := by
      refine Finset.card_bij (fun r _ => (r + 1) % p ^ (M + 1)) ?_ ?_ ?_
      · intro r hr
        have hrR : r < p ^ (M + 1) := mem_range.1 (mem_filter.1 hr).1
        have hcond := (mem_filter.1 hr).2
        have hmod : (r + 1) % p ^ (M + 1) ≡ r + 1 [MOD p ^ (M + 1)] := Nat.mod_modEq _ _
        have h1 : p ^ k ∣ (r + 1) % p ^ (M + 1) :=
          ((hmod.of_dvd (Nat.pow_dvd_pow p (by have := (mem_Icc.1 hk).2; omega))).dvd_iff (dvd_refl _)).2 hcond.1
        have h2 : ¬ p ^ (k + 1) ∣ (r + 1) % p ^ (M + 1) := fun h =>
          hcond.2 (((hmod.of_dvd (Nat.pow_dvd_pow p (by have := (mem_Icc.1 hk).2; omega))).dvd_iff (dvd_refl _)).1 h)
        exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hQ_pos), h1, h2⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁ < p ^ (M + 1) := mem_range.1 (mem_filter.1 hr₁).1
        have h2 : r₂ < p ^ (M + 1) := mem_range.1 (mem_filter.1 hr₂).1
        have hne1 : r₁ + 1 ≠ p ^ (M + 1) := by
          intro h; exact (mem_filter.1 hr₁).2.2 (h ▸ Nat.pow_dvd_pow p (by have := (mem_Icc.1 hk).2; omega))
        have hne2 : r₂ + 1 ≠ p ^ (M + 1) := by
          intro h; exact (mem_filter.1 hr₂).2.2 (h ▸ Nat.pow_dvd_pow p (by have := (mem_Icc.1 hk).2; omega))
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · intro s hs
        have hsR : s < p ^ (M + 1) := mem_range.1 (mem_filter.1 hs).1
        have hs0 : 0 < s := by
          by_contra h
          have : s = 0 := by omega
          subst this
          exact (mem_filter.1 hs).2.2 (dvd_zero _)
        refine ⟨s - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, ?_⟩
        · rw [show s - 1 + 1 = s by omega]; exact (mem_filter.1 hs).2
        · rw [show s - 1 + 1 = s by omega, Nat.mod_eq_of_lt hsR]
    rw [hbij, hcard_A k hk]
  -- Disjointness of `A k` and `B j` across all `k, j ∈ Icc 1 M`
  let U_A := (Icc 1 M).biUnion A
  let U_B := (Icc 1 M).biUnion B
  have hdisj_A : Set.PairwiseDisjoint (Icc 1 M : Set ℕ) A := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (A k₁) (A k₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have h1 := (mem_filter.1 hr₁).2
    have h2 := (mem_filter.1 hr₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 ((Nat.pow_dvd_pow p (by omega)).trans h2.1)
    · exact h2.2 ((Nat.pow_dvd_pow p (by omega)).trans h1.1)
  have hdisj_B : Set.PairwiseDisjoint (Icc 1 M : Set ℕ) B := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (B k₁) (B k₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have h1 := (mem_filter.1 hr₁).2
    have h2 := (mem_filter.1 hr₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 ((Nat.pow_dvd_pow p (by omega)).trans h2.1)
    · exact h2.2 ((Nat.pow_dvd_pow p (by omega)).trans h1.1)
  have hdisj_AB : Disjoint U_A U_B := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    obtain ⟨k₁, hk₁, hr₁⟩ := mem_biUnion.1 hrA
    obtain ⟨k₂, hk₂, hr₂⟩ := mem_biUnion.1 hrB
    have h1 : p ∣ r := (dvd_pow_self p (by have := (mem_Icc.1 hk₁).1; omega)).trans (mem_filter.1 hr₁).2.1
    have h2 : p ∣ r + 1 := (dvd_pow_self p (by have := (mem_Icc.1 hk₂).1; omega)).trans (mem_filter.1 hr₂).2.1
    exact hnot_both r ⟨h1, h2⟩
  have hsub_R : U_A ∪ U_B ⊆ R := by
    intro r hr
    rcases mem_union.1 hr with hA | hB
    · obtain ⟨_, _, hr'⟩ := mem_biUnion.1 hA; exact (mem_filter.1 hr').1
    · obtain ⟨_, _, hr'⟩ := mem_biUnion.1 hB; exact (mem_filter.1 hr').1
  -- On `R \ (U_A ∪ U_B)`, `localDiff g p M r = 0`!
  have hzero_rest : ∀ r ∈ R \ (U_A ∪ U_B), localDiff g p M r = 0 := by
    intro r hr
    have hrR := (mem_sdiff.1 hr).1
    have hrnot := (mem_sdiff.1 hr).2
    have hval0 : ∀ m : ℕ, (∀ k ∈ Icc 1 M, ¬ (p ^ k ∣ m ∧ ¬ p ^ (k + 1) ∣ m)) →
        localVal g p M m = 0 := fun m hm => by
      unfold localVal
      apply sum_eq_zero; intro k hk; simp [hm k hk]
    have hm1 : ∀ k ∈ Icc 1 M, ¬ (p ^ k ∣ r ∧ ¬ p ^ (k + 1) ∣ r) := fun k hk hc =>
      hrnot (mem_union_left _ (mem_biUnion.2 ⟨k, hk, mem_filter.2 ⟨hrR, hc⟩⟩))
    have hm2 : ∀ k ∈ Icc 1 M, ¬ (p ^ k ∣ r + 1 ∧ ¬ p ^ (k + 1) ∣ r + 1) := fun k hk hc =>
      hrnot (mem_union_right _ (mem_biUnion.2 ⟨k, hk, mem_filter.2 ⟨hrR, hc⟩⟩))
    unfold localDiff
    rw [hval0 (r + 1) hm2, hval0 r hm1, sub_self]
  -- Evaluate the sum over `R = (U_A ∪ U_B) ∪ (R \ (U_A ∪ U_B))`
  let F : ℕ → ℂ := fun r => Complex.exp ((t * localDiff g p M r : ℝ) * Complex.I)
  have hsum_R : ∑ r ∈ R, F r =
      (∑ k ∈ Icc 1 M, (((p - 1) * p ^ (M - k) : ℕ) : ℂ) *
        (2 * (Real.cos (t * g (p ^ k)) : ℂ))) +
      (((R.card - (U_A.card + U_B.card) : ℕ) : ℂ)) := by
    rw [← sum_sdiff hsub_R, add_comm, sum_union hdisj_AB, sum_biUnion hdisj_A, sum_biUnion hdisj_B]
    have hrest : ∑ r ∈ R \ (U_A ∪ U_B), F r = (((R.card - (U_A.card + U_B.card) : ℕ) : ℂ)) := by
      have h1 : ∀ r ∈ R \ (U_A ∪ U_B), F r = 1 := fun r hr => by
        simp [F, hzero_rest r hr]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one,
        card_sdiff_of_subset hsub_R, card_union_of_disjoint hdisj_AB]
    have hAB : (∑ k ∈ Icc 1 M, ∑ r ∈ A k, F r) + (∑ k ∈ Icc 1 M, ∑ r ∈ B k, F r) =
        ∑ k ∈ Icc 1 M, (((p - 1) * p ^ (M - k) : ℕ) : ℂ) *
          (2 * (Real.cos (t * g (p ^ k)) : ℂ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k hk
      have hA_eq : ∑ r ∈ A k, F r =
          (((p - 1) * p ^ (M - k) : ℕ) : ℂ) * Complex.exp ((-(t * g (p ^ k)) : ℝ) * Complex.I) := by
        have h1 : ∀ r ∈ A k, F r = Complex.exp ((-(t * g (p ^ k)) : ℝ) * Complex.I) := fun r hr => by
          simp only [F, hdiff_A k hk r hr, mul_neg]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hcard_A k hk]
      have hB_eq : ∑ r ∈ B k, F r =
          (((p - 1) * p ^ (M - k) : ℕ) : ℂ) * Complex.exp ((t * g (p ^ k) : ℝ) * Complex.I) := by
        have h1 : ∀ r ∈ B k, F r = Complex.exp ((t * g (p ^ k) : ℝ) * Complex.I) := fun r hr => by
          simp only [F, hdiff_B k hk r hr]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hcard_B k hk]
      rw [hA_eq, hB_eq, ← mul_add]
      congr 1
      have hcos_eq : Complex.exp ((-(t * g (p ^ k)) : ℝ) * Complex.I) +
          Complex.exp ((t * g (p ^ k) : ℝ) * Complex.I) = 2 * (Real.cos (t * g (p ^ k)) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      exact hcos_eq
    rw [hAB, hrest]
  -- Compute `U_A.card` and `U_B.card`: both equal `p ^ M - 1`!
  have hcard_UA : U_A.card = p ^ M - 1 := by
    rw [card_biUnion hdisj_A]
    have hsum : ∑ k ∈ Icc 1 M, (A k).card = ∑ k ∈ Icc 1 M, (p ^ (M + 1 - k) - p ^ (M - k)) := by
      apply sum_congr rfl; intro k hk
      rw [hcard_A k hk, show M + 1 - k = (M - k) + 1 by have := (mem_Icc.1 hk).2; omega,
        pow_succ', Nat.sub_mul, one_mul]
    rw [hsum]
    -- Telescope `∑_{k=1}^M (p^(M+1-k) - p^(M-k)) = p^M - 1`
    have htel : ∀ n : ℕ, ∑ k ∈ Icc 1 n, (p ^ (n + 1 - k) - p ^ (n - k)) = p ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [show Icc 1 (m + 1) = insert 1 ((Icc 1 m).image (· + 1)) by
          ext x; simp only [mem_Icc, mem_insert, mem_image]; constructor
          · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hgt
            · exact Or.inl rfl
            · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega]
        rw [sum_insert (by simp), sum_image (fun _ _ _ _ h => by omega)]
        have hcongr : ∑ x ∈ Icc 1 m, (p ^ (m + 1 + 1 - (x + 1)) - p ^ (m + 1 - (x + 1))) =
            ∑ x ∈ Icc 1 m, (p ^ (m + 1 - x) - p ^ (m - x)) := by
          apply sum_congr rfl; intro x _; congr 2 <;> omega
        rw [hcongr, ih, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
        have h1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp_pos
        have h2 : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp_pos (by omega)
        omega
    exact htel M
  have hcard_UB : U_B.card = p ^ M - 1 := by
    rw [card_biUnion hdisj_B]
    have heq : ∑ k ∈ Icc 1 M, (B k).card = ∑ k ∈ Icc 1 M, (A k).card :=
      sum_congr rfl fun k hk => by rw [hcard_B k hk, hcard_A k hk]
    rw [heq, ← card_biUnion hdisj_A, hcard_UA]
  have hcard_R : R.card = p ^ (M + 1) := card_range _
  have hsub_le : U_A.card + U_B.card ≤ R.card := by
    rw [← card_union_of_disjoint hdisj_AB]; exact card_le_card hsub_R
  -- Now algebraically identify `∑ r ∈ R, F r / p^(M+1)` with `hildebrandFactorTrunc g p M t`
  change (∑ r ∈ R, F r) / ((p ^ (M + 1) : ℕ) : ℂ) = (hildebrandFactorTrunc g p M t : ℂ)
  rw [hsum_R, hcard_R, hcard_UA, hcard_UB]
  unfold hildebrandFactorTrunc
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hQne : ((p ^ (M + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
  have hsub_le_nat : (p ^ M - 1) + (p ^ M - 1) ≤ p ^ (M + 1) := by omega
  rw [Nat.cast_sub hsub_le_nat, Nat.cast_add, Nat.cast_sub (Nat.one_le_pow M p hp_pos),
    Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
  rw [add_div, sum_div]
  have hrest_eq : (((p : ℂ) ^ (M + 1) - (((p : ℂ) ^ M - 1) + ((p : ℂ) ^ M - 1))) / (p : ℂ) ^ (M + 1)) =
      1 - 2 / (p : ℂ) + 2 / (p : ℂ) ^ (M + 1) := by
    have hpM : (p : ℂ) ^ (M + 1) = (p : ℂ) ^ M * (p : ℂ) := pow_succ (p : ℂ) M
    have hpM1 : (p : ℂ) ^ (M + 1) ≠ 0 := pow_ne_zero _ hpC
    field_simp [hpC, hpM1]
    rw [hpM]
    ring
  have hterm_eq : ∑ k ∈ Icc 1 M,
      (((p - 1) * p ^ (M - k) : ℕ) : ℂ) * (2 * (Real.cos (t * g (p ^ k)) : ℂ)) / (p : ℂ) ^ (M + 1) =
      2 * (1 - 1 / (p : ℂ)) * ∑ k ∈ Icc 1 M, (Real.cos (t * g (p ^ k)) : ℂ) / (p : ℂ) ^ k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkM : k ≤ M := (mem_Icc.1 hk).2
    have hpow : (p : ℂ) ^ (M + 1) = (p : ℂ) * (p : ℂ) ^ (M - k) * (p : ℂ) ^ k := by
      calc (p : ℂ) ^ (M + 1) = (p : ℂ) ^ (1 + (M - k) + k) := by congr 1; omega
        _ = (p : ℂ) * (p : ℂ) ^ (M - k) * (p : ℂ) ^ k := by rw [pow_add, pow_add, pow_one]
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_pow, hpow]
    have hpMne : (p : ℂ) ^ (M - k) ≠ 0 := pow_ne_zero _ hpC
    have hpkne : (p : ℂ) ^ k ≠ 0 := pow_ne_zero _ hpC
    field_simp [hpC, hpMne, hpkne]
  rw [hrest_eq, hterm_eq]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- Multi-prime CRT period average: for any finset `P` of primes, the average over a full period
`Q = ∏ p ∈ P, p ^ (M + 1)` of `exp(i t ∑_{p ∈ P} localDiff g p M r)` equals
`∏ p ∈ P, (hildebrandFactorTrunc g p M t : ℂ)`. -/
lemma multi_prime_period_avg (g : ℕ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (M : ℕ) (t : ℝ) :
    (∑ r ∈ range (∏ p ∈ P, p ^ (M + 1)),
      Complex.exp ((t * ∑ p ∈ P, localDiff g p M r : ℝ) * Complex.I)) /
      ((∏ p ∈ P, p ^ (M + 1) : ℕ) : ℂ) =
    ∏ p ∈ P, (hildebrandFactorTrunc g p M t : ℂ) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hP p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    set Qp := p ^ (M + 1)
    set Qs := ∏ q ∈ s, q ^ (M + 1)
    have hQp_pos : 0 < Qp := pow_pos hp.pos _
    have hQs_pos : 0 < Qs := Finset.prod_pos fun q hq => pow_pos (hs q hq).pos _
    have hcop : Qp.Coprime Qs := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact ((Nat.coprime_primes hp (hs q hq)).2 (fun h => hps (h ▸ hq))).pow _ _
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    -- Use CRT bijection `(a, b) ∈ range Qp ×ˢ range Qs ↦ (chineseRemainder hcop a b).val % (Qp * Qs)`
    have hsum_split :
        ∑ r ∈ range (Qp * Qs),
          Complex.exp ((t * ∑ q ∈ insert p s, localDiff g q M r : ℝ) * Complex.I) =
        (∑ a ∈ range Qp, Complex.exp ((t * localDiff g p M a : ℝ) * Complex.I)) *
        (∑ b ∈ range Qs, Complex.exp ((t * ∑ q ∈ s, localDiff g q M b : ℝ) * Complex.I)) := by
      rw [sum_mul_sum, ← sum_product']
      refine Finset.sum_bij (fun r _ => (r % Qp, r % Qs)) ?_ ?_ ?_ ?_
      · intro r _
        exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt r hQp_pos), mem_range.2 (Nat.mod_lt r hQs_pos)⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        have hmod : r₁ ≡ r₂ [MOD Qp * Qs] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hr₁), Nat.mod_eq_of_lt (mem_range.1 hr₂)] at hmod
        exact hmod
      · intro ab hab
        obtain ⟨ha, hb⟩ := mem_product.1 hab
        let c := Nat.chineseRemainder hcop ab.1 ab.2
        refine ⟨c.val % (Qp * Qs), mem_range.2 (Nat.mod_lt _ (Nat.mul_pos hQp_pos hQs_pos)), ?_⟩
        have hc1 : c.val % (Qp * Qs) ≡ ab.1 [MOD Qp] :=
          ((Nat.mod_modEq c.val (Qp * Qs)).of_dvd (dvd_mul_right Qp Qs)).trans c.property.1
        have hc2 : c.val % (Qp * Qs) ≡ ab.2 [MOD Qs] :=
          ((Nat.mod_modEq c.val (Qp * Qs)).of_dvd (dvd_mul_left Qs Qp)).trans c.property.2
        apply Prod.ext
        · change (c.val % (Qp * Qs)) % Qp = ab.1
          have h1 : (c.val % (Qp * Qs)) % Qp = ab.1 % Qp := hc1
          rw [h1, Nat.mod_eq_of_lt (mem_range.1 ha)]
        · change (c.val % (Qp * Qs)) % Qs = ab.2
          have h2 : (c.val % (Qp * Qs)) % Qs = ab.2 % Qs := hc2
          rw [h2, Nat.mod_eq_of_lt (mem_range.1 hb)]
      · intro r _
        rw [sum_insert hps, mul_add]
        have hmodp : r ≡ r % Qp [MOD Qp] := (Nat.mod_modEq r Qp).symm
        have hmods : ∀ q ∈ s, r ≡ r % Qs [MOD q ^ (M + 1)] := fun q hq =>
          (Nat.mod_modEq r Qs).symm.of_dvd (Finset.dvd_prod_of_mem (fun q => q ^ (M + 1)) hq)
        have hp_eq : localDiff g p M r = localDiff g p M (r % Qp) :=
          localDiff_periodic g p M hmodp
        have hs_eq : ∑ q ∈ s, localDiff g q M r = ∑ q ∈ s, localDiff g q M (r % Qs) :=
          sum_congr rfl fun q hq => localDiff_periodic g q M (hmods q hq)
        rw [hp_eq, hs_eq]
        push_cast
        rw [add_mul, Complex.exp_add]
    rw [hsum_split, Nat.cast_mul, mul_div_mul_comm, single_prime_period_avg g hp M t, ih hs]

/-- Periodic averaging: if `h : ℕ → ℂ` is `Q`-periodic (`Q ≥ 1`) with `‖h n‖ ≤ 1`, then
`‖(∑ n ∈ Ioc 0 ⌊X⌋₊, h n) / X - (∑ r ∈ range Q, h r) / Q‖ ≤ (2 * Q + 1) / X`. -/
lemma periodic_avg_error {h : ℕ → ℂ} {Q : ℕ} (hQ : 0 < Q)
    (hper : ∀ n : ℕ, h (n + Q) = h n) (hbd : ∀ n : ℕ, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 < X) :
    ‖(∑ n ∈ Ioc 0 ⌊X⌋₊, h n) / (X : ℂ) - (∑ r ∈ range Q, h r) / (Q : ℂ)‖ ≤
      (2 * (Q : ℝ) + 1) / X := by
  have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hXne : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hshift : ∀ a : ℕ, ∑ r ∈ range Q, h (a + r) = ∑ r ∈ range Q, h r := by
    intro a
    induction a with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have h1 : ∑ r ∈ range Q, h (k + 1 + r) = ∑ r ∈ range Q, h (k + (r + 1)) :=
        sum_congr rfl fun r _ => by ring_nf
      rw [h1]
      have h2 := Finset.sum_range_succ' (fun r => h (k + r)) Q
      have h3 := Finset.sum_range_succ (fun r => h (k + r)) Q
      rw [add_zero] at h2
      rw [show k + Q = k + Q by rfl, hper k] at h3
      -- `h2 : ∑ r < Q+1, h(k+r) = ∑ r < Q, h(k+r+1) + h k`
      -- `h3 : ∑ r < Q+1, h(k+r) = ∑ r < Q, h(k+r) + h k`
      linear_combination h2.symm.trans h3
  set N := ⌊X⌋₊
  set q := N / Q
  set rem := N % Q
  have hN_eq : N = q * Q + rem := (Nat.div_add_mod' N Q).symm
  have hrem_lt : rem < Q := Nat.mod_lt N hQ
  -- Split `Ioc 0 N = Ioc 0 (q * Q) ∪ Ioc (q * Q) N`
  have hblocks : ∀ m : ℕ, ∑ n ∈ Ioc 0 (m * Q), h n = (m : ℂ) * ∑ r ∈ range Q, h r := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hsplit : Ioc 0 ((k + 1) * Q) = Ioc 0 (k * Q) ∪ Ioc (k * Q) ((k + 1) * Q) := by
        ext n; simp only [mem_Ioc, mem_union]; constructor
        · intro ⟨h1, h2⟩; by_cases hle : n ≤ k * Q
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by nlinarith⟩
          · exact ⟨by omega, h2⟩
      have hdisj : Disjoint (Ioc 0 (k * Q)) (Ioc (k * Q) ((k + 1) * Q)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hsplit, sum_union hdisj, ih]
      have hblock : ∑ n ∈ Ioc (k * Q) ((k + 1) * Q), h n = ∑ r ∈ range Q, h r := by
        have hbij : ∑ n ∈ Ioc (k * Q) ((k + 1) * Q), h n = ∑ r ∈ range Q, h (k * Q + 1 + r) := by
          refine sum_bij (fun n _ => n - (k * Q + 1)) ?_ ?_ ?_ ?_
          · intro n hn; simp only [mem_Ioc] at hn; simp only [mem_range]
            have h1 := hn.1; have h2 := hn.2
            have hmul : (k + 1) * Q = k * Q + Q := by ring
            omega
          · intro a ha b hb heq; simp only [mem_Ioc] at ha hb; omega
          · intro r hr; simp only [mem_range] at hr
            exact ⟨k * Q + 1 + r, mem_Ioc.2 ⟨by omega, by nlinarith⟩, by omega⟩
          · intro n hn; simp only [mem_Ioc] at hn; congr 1; omega
        rw [hbij, hshift (k * Q + 1)]
      rw [hblock]
      push_cast; ring
  have hsplitN : Ioc 0 N = Ioc 0 (q * Q) ∪ Ioc (q * Q) N := by
    ext n; simp only [mem_Ioc, mem_union]; constructor
    · intro ⟨h1, h2⟩; by_cases hle : n ≤ q * Q
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
  have hdisjN : Disjoint (Ioc 0 (q * Q)) (Ioc (q * Q) N) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Ioc] at h1 h2; omega
  rw [hsplitN, sum_union hdisjN, hblocks q]
  let S := ∑ r ∈ range Q, h r
  have hS_norm : ‖S‖ ≤ (Q : ℝ) := by
    calc ‖S‖ ≤ ∑ r ∈ range Q, ‖h r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ range Q, (1 : ℝ) := sum_le_sum fun r _ => hbd r
      _ = (Q : ℝ) := by simp
  have hrem_norm : ‖∑ n ∈ Ioc (q * Q) N, h n‖ ≤ (Q : ℝ) := by
    calc ‖∑ n ∈ Ioc (q * Q) N, h n‖ ≤ ∑ n ∈ Ioc (q * Q) N, ‖h n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc (q * Q) N, (1 : ℝ) := sum_le_sum fun n _ => hbd n
      _ = (rem : ℝ) := by simp [Nat.card_Ioc, hN_eq]
      _ ≤ (Q : ℝ) := by exact_mod_cast hrem_lt.le
  have hdiff_eq : ((q : ℂ) * S + ∑ n ∈ Ioc (q * Q) N, h n) / (X : ℂ) - S / (Q : ℂ) =
      (((q : ℂ) * (Q : ℂ) - (X : ℂ)) / ((X : ℂ) * (Q : ℂ))) * S +
        (∑ n ∈ Ioc (q * Q) N, h n) / (X : ℂ) := by
    field_simp [hXne, hQne]
    ring
  rw [hdiff_eq]
  have hqQX : |((q * Q : ℕ) : ℝ) - X| ≤ (Q : ℝ) + 1 := by
    have hfl1 : (N : ℝ) ≤ X := Nat.floor_le hX.le
    have hfl2 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have hN' : (N : ℝ) = ((q * Q : ℕ) : ℝ) + (rem : ℝ) := by exact_mod_cast hN_eq
    have hremR : (rem : ℝ) ≤ Q := by exact_mod_cast hrem_lt.le
    rw [abs_le]
    constructor <;> linarith
  calc ‖(((q : ℂ) * (Q : ℂ) - (X : ℂ)) / ((X : ℂ) * (Q : ℂ))) * S +
          (∑ n ∈ Ioc (q * Q) N, h n) / (X : ℂ)‖
      ≤ ‖(((q : ℂ) * (Q : ℂ) - (X : ℂ)) / ((X : ℂ) * (Q : ℂ))) * S‖ +
          ‖(∑ n ∈ Ioc (q * Q) N, h n) / (X : ℂ)‖ := norm_add_le _ _
    _ = (|((q * Q : ℕ) : ℝ) - X| / (X * (Q : ℝ))) * ‖S‖ +
          ‖∑ n ∈ Ioc (q * Q) N, h n‖ / X := by
        rw [norm_mul, norm_div, norm_div, Complex.norm_mul, Complex.norm_real, Complex.norm_natCast,
          Real.norm_eq_abs, abs_of_pos hX]
        congr 2
        have hcast : (q : ℂ) * (Q : ℂ) - (X : ℂ) = ((((q * Q : ℕ) : ℝ) - X : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (((Q : ℝ) + 1) / (X * (Q : ℝ))) * (Q : ℝ) + (Q : ℝ) / X := by
        have h1 : (|((q * Q : ℕ) : ℝ) - X| / (X * (Q : ℝ))) * ‖S‖ ≤
            (((Q : ℝ) + 1) / (X * (Q : ℝ))) * (Q : ℝ) :=
          mul_le_mul (div_le_div_of_nonneg_right hqQX (by positivity)) hS_norm
            (norm_nonneg _) (by positivity)
        have h2 : ‖∑ n ∈ Ioc (q * Q) N, h n‖ / X ≤ (Q : ℝ) / X :=
          div_le_div_of_nonneg_right hrem_norm hX.le
        linarith
    _ = (2 * (Q : ℝ) + 1) / X := by
        have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
        field_simp [hX.ne', hQr]
        ring

/-- Distance between products of factors of norm `≤ 1` is bounded by sum of distances. -/
lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i =
        (a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i) := by ring
    rw [hsplit]
    have hprod_a : ‖∏ i ∈ t, a i‖ ≤ 1 := by
      calc ‖∏ i ∈ t, a i‖ = ∏ i ∈ t, ‖a i‖ := norm_prod _ _
        _ ≤ 1 := real_prod_le_one t _ (fun _ _ => norm_nonneg _)
            (fun i hi => ha i (mem_insert_of_mem hi))
    have hbx : ‖b x‖ ≤ 1 := hb x (mem_insert_self x t)
    have ht_ih := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
    calc ‖(a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖
        ≤ ‖(a x - b x) * ∏ i ∈ t, a i‖ + ‖b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ t, a i‖ + ‖b x‖ * ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * ∑ i ∈ t, ‖a i - b i‖ := by
          gcongr
      _ = ‖a x - b x‖ + ∑ i ∈ t, ‖a i - b i‖ := by ring

/-- Real version of `norm_prod_sub_prod_le`. -/
lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  have h := norm_prod_sub_prod_le s (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
    (fun i hi => by simpa [Complex.norm_real] using ha i hi)
    (fun i hi => by simpa [Complex.norm_real] using hb i hi)
  have h1 : (∏ i ∈ s, (a i : ℂ)) - ∏ i ∈ s, (b i : ℂ) = ((∏ i ∈ s, a i - ∏ i ∈ s, b i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h1, Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

/-- Exact additive prime-power decomposition of `g n` for any additive `g : ℕ → ℝ` and `n > 0`,
expressed via `Nat.factorization`. -/
lemma additive_eq_sum_primeFactors_pow {g : ℕ → ℝ} (hg : IsAdditive g) {n : ℕ} (hn : 0 < n) :
    g n = ∑ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  classical
  have hmain : ∀ k : ℕ, ∀ m : ℕ, 0 < m → m.primeFactors.card = k →
      g m = ∑ p ∈ m.primeFactors, g (p ^ m.factorization p) := by
    intro k
    induction k with
    | zero =>
      intro m hm hcard
      have hm1 : m = 1 := by
        by_contra hne
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
        have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hdvd, hm.ne'⟩
        have := Finset.card_pos.2 ⟨p, hmem⟩
        omega
      subst hm1
      simp [hg.map_one]
    | succ k ih =>
      intro m hm hcard
      have hne : m.primeFactors.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨p, hp⟩ := hne
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      set a := m.factorization p
      have ha_pos : 0 < a := Nat.Prime.factorization_pos_of_dvd hp_prime hm.ne'
        (Nat.dvd_of_mem_primeFactors hp)
      have hdvd : p ^ a ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ a
      have hm_eq : m = p ^ a * m' := (Nat.mul_div_cancel' hdvd).symm
      have hm'_pos : 0 < m' := Nat.pos_of_mul_pos_left (hm_eq ▸ hm)
      have hnot_dvd : ¬ p ∣ m' := by
        intro h
        have hdvd1 : p ^ (a + 1) ∣ m := by
          rw [hm_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ a) h
        have hle := (hp_prime.pow_dvd_iff_le_factorization hm.ne').1 hdvd1
        omega
      have hcop : (p ^ a).Coprime m' :=
        (hp_prime.coprime_iff_not_dvd.2 hnot_dvd).pow_left a
      have hpf : m.primeFactors = insert p m'.primeFactors := by
        rw [hm_eq, Nat.primeFactors_mul (pow_pos hp_prime.pos a).ne' hm'_pos.ne',
          Nat.primeFactors_pow p ha_pos.ne', hp_prime.primeFactors]
        simp
      have hp_not_m' : p ∉ m'.primeFactors := fun h => hnot_dvd (Nat.dvd_of_mem_primeFactors h)
      have hcard' : m'.primeFactors.card = k := by
        rw [hpf, card_insert_of_notMem hp_not_m'] at hcard; omega
      rw [hm_eq, hg (p ^ a) m' (pow_pos hp_prime.pos a) hm'_pos hcop, ih m' hm'_pos hcard',
        ← hm_eq, hpf, sum_insert hp_not_m']
      congr 1
      apply sum_congr rfl
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqp : q ≠ p := fun h => hp_not_m' (h ▸ hq)
      have hfac : m.factorization q = m'.factorization q := by
        rw [hm_eq, Nat.factorization_mul (pow_pos hp_prime.pos a).ne' hm'_pos.ne',
          Finsupp.add_apply, hp_prime.factorization_pow, Finsupp.single_apply,
          ite_eq_right_iff.2 (fun h => absurd h hqp.symm), zero_add]
      rw [hfac]
  exact hmain n.primeFactors.card n hn rfl

/-- Elementary Laplace-cosine and Laplace-sine integrals on `(0, ∞)`:
`∫_{t ∈ Ioi 0} e^{-t} cos(t x) dt = 1 / (1 + x^2)` and
`∫_{t ∈ Ioi 0} e^{-t} sin(t x) dt = x / (1 + x^2)`. -/
lemma integral_Ioi_exp_neg_mul_cos (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (t * x) = 1 / (1 + x ^ 2) := by
  let F : ℝ → ℝ := fun t => Real.exp (-t) * (x * Real.sin (t * x) - Real.cos (t * x)) / (1 + x ^ 2)
  have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-t) * Real.cos (t * x)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun u : ℝ => Real.sin (u * x)) (Real.cos (t * x) * x) t := by
      simpa using ((hasDerivAt_id t).mul_const x).sin
    have h3 : HasDerivAt (fun u : ℝ => Real.cos (u * x)) (-Real.sin (t * x) * x) t := by
      simpa using ((hasDerivAt_id t).mul_const x).cos
    have h4 := (h1.mul ((h2.const_mul x).sub h3)).div_const (1 + x ^ 2)
    convert h4 using 1
    dsimp only [Pi.sub_apply]
    field_simp [hden.ne']
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((|x| + 1) / (1 + x ^ 2))))
    filter_upwards with t
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_div, abs_of_pos hden, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hbound : |x * Real.sin (t * x) - Real.cos (t * x)| ≤ |x| + 1 := by
      calc |x * Real.sin (t * x) - Real.cos (t * x)|
          ≤ |x * Real.sin (t * x)| + |Real.cos (t * x)| := abs_sub _ _
        _ = |x| * |Real.sin (t * x)| + |Real.cos (t * x)| := by rw [abs_mul]
        _ ≤ |x| * 1 + 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            (Real.abs_cos_le_one _)
        _ = |x| + 1 := by ring
    rw [mul_div_assoc, mul_comm ((|x| + 1) / (1 + x ^ 2))]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbound hden.le) (Real.exp_pos _).le
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.cos (t * x)) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [F, neg_zero, Real.exp_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero,
    zero_sub, one_mul, neg_div, sub_neg_eq_add, zero_add] at h
  exact h

lemma integral_Ioi_exp_neg_mul_sin (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.sin (t * x) = x / (1 + x ^ 2) := by
  let G : ℝ → ℝ := fun t => -Real.exp (-t) * (Real.sin (t * x) + x * Real.cos (t * x)) / (1 + x ^ 2)
  have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (Real.exp (-t) * Real.sin (t * x)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-t)) t := by
      convert ((hasDerivAt_neg t).exp).neg using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ => Real.sin (u * x)) (Real.cos (t * x) * x) t := by
      simpa using ((hasDerivAt_id t).mul_const x).sin
    have h3 : HasDerivAt (fun u : ℝ => Real.cos (u * x)) (-Real.sin (t * x) * x) t := by
      simpa using ((hasDerivAt_id t).mul_const x).cos
    have h4 := (h1.mul (h2.add (h3.const_mul x))).div_const (1 + x ^ 2)
    convert h4 using 1
    dsimp only [Pi.add_apply]
    field_simp [hden.ne']
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((1 + |x|) / (1 + x ^ 2))))
    filter_upwards with t
    rw [Real.norm_eq_abs]
    dsimp [G]
    rw [abs_div, abs_of_pos hden, abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-t))]
    have hbound : |Real.sin (t * x) + x * Real.cos (t * x)| ≤ 1 + |x| := by
      calc |Real.sin (t * x) + x * Real.cos (t * x)|
          ≤ |Real.sin (t * x)| + |x * Real.cos (t * x)| := abs_add_le _ _
        _ = |Real.sin (t * x)| + |x| * |Real.cos (t * x)| := by rw [abs_mul]
        _ ≤ 1 + |x| * 1 := add_le_add (Real.abs_sin_le_one _)
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        _ = 1 + |x| := by ring
    rw [mul_div_assoc, mul_comm ((1 + |x|) / (1 + x ^ 2))]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbound hden.le) (Real.exp_pos _).le
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.sin (t * x)) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [G, neg_zero, Real.exp_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_one,
    zero_add, neg_mul, one_mul, neg_div, sub_neg_eq_add, zero_add] at h
  exact h

/-- Helper: linearity of Bochner integral over a finset. -/
private lemma integral_finset_sum_on {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (A : Set ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    ∫ t in A, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in A, f i t := by
  classical
  have hint_sum : ∀ u : Finset ι, (∀ i ∈ u, IntegrableOn (f i) A) →
      IntegrableOn (fun x => ∑ i ∈ u, f i x) A := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert b v hb ihv =>
      intro hv
      have h1 : (fun x => ∑ i ∈ insert b v, f i x) = fun x => f b x + ∑ i ∈ v, f i x := by
        ext x; exact Finset.sum_insert hb
      rw [h1]
      exact (hv b (mem_insert_self b v)).add (ihv fun i hi => hv i (mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : IntegrableOn (f a) A := hf a (mem_insert_self a t)
    have hft : ∀ i ∈ t, IntegrableOn (f i) A := fun i hi => hf i (mem_insert_of_mem hi)
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, integral_add hfa (hint_sum t hft), Finset.sum_insert ha, ih hft]

/-- Helper: converting `Summable` over `{p : ℕ // p.Prime}` to `Summable` over `ℕ` via indicator. -/
lemma summable_nat_of_prime_summable {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (h : Summable (fun p : {p : ℕ // p.Prime} => u p.val)) :
    Summable (fun n : ℕ => if n.Prime then u n else 0) := by
  classical
  refine summable_of_sum_le (c := ∑' p : {p : ℕ // p.Prime}, u p.val)
    (fun n => by split_ifs; exact hu_nn n; exact le_rfl) fun s => ?_
  rw [← sum_filter]
  let t : Finset {p : ℕ // p.Prime} := (s.filter Nat.Prime).attach.image
    (fun x => ⟨x.val, (mem_filter.1 x.property).2⟩)
  have heq : ∑ n ∈ s.filter Nat.Prime, u n = ∑ p ∈ t, u p.val := by
    symm
    refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.1 hp
      exact x.property
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro n hn
      exact ⟨⟨n, (mem_filter.1 hn).2⟩, mem_image.2 ⟨⟨n, hn⟩, mem_attach _ _, rfl⟩, rfl⟩
    · intro _ _; rfl
  rw [heq]
  exact h.sum_le_tsum t (fun p _ => hu_nn p.val)

/-- Convergence of the Euler product `∏_{p ≤ y} hildebrandFactor g p t` under
`TruncatedPrimeSummable f c`, uniform on compact sets `[-T, T]`. -/
lemma euler_product_cauchy {f : ℕ → ℝ} {c : ℝ} (hc : TruncatedPrimeSummable f c) :
    let g : ℕ → ℝ := fun n => f n - c * log n
    ∃ Φ : ℝ → ℝ, Continuous Φ ∧ Φ 0 = 1 ∧
      (∀ t : ℝ, Tendsto (fun y : ℕ => ∏ p ∈ Nat.primesLE y, hildebrandFactor g p t) atTop (𝓝 (Φ t))) ∧
      (∀ t : ℝ, ∀ p : ℕ, p.Prime → |Φ t| ≤ |hildebrandFactor g p t|) := by
  intro g
  have hinv_sq : Summable (fun p : {p : ℕ // p.Prime} => (1 : ℝ) / ((p.val : ℝ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simp
    exact hnat.comp_injective Subtype.val_injective
  have hdom : ∀ T : ℝ, 0 ≤ T →
      Summable (fun n : ℕ => if n.Prime then
        4 * max (T ^ 2) 1 * min (g n ^ 2) 1 / (n : ℝ) + 8 / ((n : ℝ) ^ 2) else 0) := by
    intro T _
    refine summable_nat_of_prime_summable (fun n => by
      have : 0 ≤ min (g n ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
      positivity) ?_
    have h1 : Summable (fun p : {p : ℕ // p.Prime} =>
        4 * max (T ^ 2) 1 * min (g p.val ^ 2) 1 / (p.val : ℝ)) :=
      (hc.mul_left (4 * max (T ^ 2) 1)).congr fun p => by ring
    have h2 : Summable (fun p : {p : ℕ // p.Prime} => 8 / ((p.val : ℝ) ^ 2)) :=
      (hinv_sq.mul_left 8).congr fun p => by ring
    exact h1.add h2
  have hcauchy_unif : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ y₁ y₂ : ℕ, Y ≤ y₁ → Y ≤ y₂ →
      ∀ t : ℝ, |t| ≤ T →
        |∏ p ∈ Nat.primesLE y₁, hildebrandFactor g p t -
          ∏ p ∈ Nat.primesLE y₂, hildebrandFactor g p t| < ε := by
    intro T hT ε hε
    let w : ℕ → ℝ := fun n => if n.Prime then
      4 * max (T ^ 2) 1 * min (g n ^ 2) 1 / (n : ℝ) + 8 / ((n : ℝ) ^ 2) else 0
    have hw_nn : ∀ n, 0 ≤ w n := fun n => by
      dsimp [w]; split_ifs
      · have : 0 ≤ min (g n ^ 2) 1 := le_min (sq_nonneg _) zero_le_one; positivity
      · exact le_rfl
    have hsum : Summable w := hdom T hT
    have htend : Tendsto (fun N : ℕ => ∑ n ∈ range N, w n) atTop (𝓝 (∑' n, w n)) :=
      hsum.hasSum.tendsto_sum_nat
    have hcauchy := Metric.cauchySeq_iff.1 htend.cauchySeq (ε / 2) (by linarith)
    obtain ⟨Y, hY⟩ := hcauchy
    refine ⟨Y, fun y₁ y₂ hy₁ hy₂ t ht => ?_⟩
    have hle_order : ∀ a b : ℕ, Y ≤ a → a ≤ b →
        |∏ p ∈ Nat.primesLE a, hildebrandFactor g p t -
          ∏ p ∈ Nat.primesLE b, hildebrandFactor g p t| < ε := by
      intro a b ha hab
      have hsub : Nat.primesLE a ⊆ Nat.primesLE b := fun p hp =>
        Nat.mem_primesLE.2 ⟨(Nat.mem_primesLE.1 hp).1.trans hab, (Nat.mem_primesLE.1 hp).2⟩
      rw [← Finset.prod_sdiff hsub]
      have hfac : (∏ p ∈ Nat.primesLE a, hildebrandFactor g p t) -
          (∏ p ∈ Nat.primesLE b \ Nat.primesLE a, hildebrandFactor g p t) *
            (∏ p ∈ Nat.primesLE a, hildebrandFactor g p t) =
          (∏ p ∈ Nat.primesLE a, hildebrandFactor g p t) *
            ((∏ _p ∈ Nat.primesLE b \ Nat.primesLE a, (1 : ℝ)) -
              ∏ p ∈ Nat.primesLE b \ Nat.primesLE a, hildebrandFactor g p t) := by
        simp only [Finset.prod_const_one]; ring
      rw [hfac, abs_mul]
      have hprod1 : |∏ p ∈ Nat.primesLE a, hildebrandFactor g p t| ≤ 1 := by
        rw [Finset.abs_prod]
        exact real_prod_le_one _ _ (fun _ _ => abs_nonneg _) fun p hp =>
          abs_hildebrandFactor_le_one g (Nat.prime_of_mem_primesLE hp) t
      have hdiff_le : |(∏ _p ∈ Nat.primesLE b \ Nat.primesLE a, (1 : ℝ)) -
          ∏ p ∈ Nat.primesLE b \ Nat.primesLE a, hildebrandFactor g p t| ≤
          ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, |1 - hildebrandFactor g p t| :=
        abs_prod_sub_prod_le _ _ _ (fun _ _ => by simp) fun p hp =>
          abs_hildebrandFactor_le_one g (Nat.prime_of_mem_primesLE (mem_sdiff.1 hp).1) t
      have hterm_w : ∀ p ∈ Nat.primesLE b \ Nat.primesLE a,
          |1 - hildebrandFactor g p t| ≤ w p := by
        intro p hp
        have hp' : p.Prime := Nat.prime_of_mem_primesLE (mem_sdiff.1 hp).1
        have h1 := abs_one_sub_hildebrandFactor_le g hp' t
        have ht2 : t ^ 2 ≤ T ^ 2 := by
          rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
        have hmax : max (t ^ 2) 1 ≤ max (T ^ 2) 1 := max_le_max ht2 le_rfl
        have hmin_nn : 0 ≤ min (g p ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
        have h2 : 4 * max (t ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) ≤
            4 * max (T ^ 2) 1 * min (g p ^ 2) 1 / (p : ℝ) := by gcongr
        dsimp [w]
        simp only [hp', ite_true]
        linarith
      have hsdiff_sub : Nat.primesLE b \ Nat.primesLE a ⊆ Ioc a b := by
        intro p hp
        have hp1 := Nat.mem_primesLE.1 (mem_sdiff.1 hp).1
        have hp2 := (mem_sdiff.1 hp).2
        refine mem_Ioc.2 ⟨?_, hp1.1⟩
        by_contra hle
        exact hp2 (Nat.mem_primesLE.2 ⟨by omega, hp1.2⟩)
      have hsum_Ioc : ∑ p ∈ Ioc a b, w p = (∑ n ∈ range (b + 1), w n) - ∑ n ∈ range (a + 1), w n := by
        have hunion : range (b + 1) = range (a + 1) ∪ Ioc a b := by
          ext n; simp only [mem_range, mem_union, mem_Ioc]; omega
        have hdisj : Disjoint (range (a + 1)) (Ioc a b) := by
          rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_range, mem_Ioc] at h1 h2; omega
        rw [hunion, sum_union hdisj]; ring
      have hdist := hY (b + 1) (by omega) (a + 1) (by omega)
      rw [Real.dist_eq] at hdist
      calc |∏ p ∈ Nat.primesLE a, hildebrandFactor g p t| *
            |(∏ _p ∈ Nat.primesLE b \ Nat.primesLE a, (1 : ℝ)) -
              ∏ p ∈ Nat.primesLE b \ Nat.primesLE a, hildebrandFactor g p t|
          ≤ 1 * ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, |1 - hildebrandFactor g p t| :=
            mul_le_mul hprod1 hdiff_le (abs_nonneg _) zero_le_one
        _ ≤ ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, w p := by
            rw [one_mul]; exact sum_le_sum hterm_w
        _ ≤ ∑ p ∈ Ioc a b, w p := sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun n _ _ => hw_nn n)
        _ ≤ |(∑ n ∈ range (b + 1), w n) - ∑ n ∈ range (a + 1), w n| := by
            rw [hsum_Ioc]; exact le_abs_self _
        _ < ε / 2 := hdist
        _ < ε := by linarith
    rcases le_total y₁ y₂ with h12 | h21
    · exact hle_order y₁ y₂ hy₁ h12
    · rw [abs_sub_comm]; exact hle_order y₂ y₁ hy₂ h21
  have hpoint : ∀ t : ℝ, ∃ L : ℝ,
      Tendsto (fun y : ℕ => ∏ p ∈ Nat.primesLE y, hildebrandFactor g p t) atTop (𝓝 L) := by
    intro t
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨Y, hY⟩ := hcauchy_unif |t| (abs_nonneg t) ε hε
    exact ⟨Y, fun y₁ hy₁ y₂ hy₂ => by rw [Real.dist_eq]; exact hY y₁ y₂ hy₁ hy₂ t le_rfl⟩
  choose Φ hΦ using hpoint
  refine ⟨Φ, ?_, ?_, hΦ, ?_⟩
  · -- Continuity of `Φ`: uniform limit of continuous functions on every `[-T, T]`
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let T := |t₀| + 1
    obtain ⟨Y, hY⟩ := hcauchy_unif T (by positivity) (ε / 3) (by linarith)
    have hcontY : Continuous (fun t : ℝ => ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t) := by
      have h1 : ∀ p ∈ Nat.primesLE Y, Continuous (hildebrandFactor g p) := fun p hp =>
        continuous_hildebrandFactor g (Nat.prime_of_mem_primesLE hp)
      fun_prop
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.1 hcontY.continuousAt (ε / 3) (by linarith)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht => ?_⟩
    have ht1 : |t - t₀| < 1 := by
      rw [Real.dist_eq] at ht; exact lt_of_lt_of_le ht (min_le_right _ _)
    have htT : |t| ≤ T := by
      have := abs_sub_abs_le_abs_sub t t₀; dsimp [T]; linarith
    have ht0T : |t₀| ≤ T := by dsimp [T]; linarith
    have hclose : ∀ s : ℝ, |s| ≤ T →
        |Φ s - ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p s| ≤ ε / 3 := by
      intro s hs
      have hlim : Tendsto (fun y : ℕ => |∏ p ∈ Nat.primesLE y, hildebrandFactor g p s -
          ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p s|) atTop
          (𝓝 |Φ s - ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p s|) :=
        ((hΦ s).sub tendsto_const_nhds).abs
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop Y] with y hy
      exact (hY y Y hy le_rfl s hs).le
    have hmid : |∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t -
        ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀| < ε / 3 := by
      have := hδ_cont (lt_of_lt_of_le ht (min_le_left _ _))
      rwa [Real.dist_eq] at this
    rw [Real.dist_eq]
    calc |Φ t - Φ t₀|
        = |(Φ t - ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t) +
            (∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t -
              ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀) +
            (∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀ - Φ t₀)| := by ring_nf
      _ ≤ |Φ t - ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t| +
            |∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t -
              ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀| +
            |∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀ - Φ t₀| := by
          linarith [abs_add_le (Φ t - ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t +
            (∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t -
              ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀))
            (∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀ - Φ t₀),
            abs_add_le (Φ t - ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t)
            (∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t -
              ∏ p ∈ Nat.primesLE Y, hildebrandFactor g p t₀)]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have h1 := hclose t htT
          have h2 := hclose t₀ ht0T
          rw [abs_sub_comm] at h2
          linarith
      _ = ε := by ring
  · -- `Φ 0 = 1`
    have h1 : ∀ y : ℕ, ∏ p ∈ Nat.primesLE y, hildebrandFactor g p 0 = 1 := fun y =>
      prod_eq_one fun p hp => hildebrandFactor_zero g (Nat.prime_of_mem_primesLE hp)
    have hconst : Tendsto (fun y : ℕ => ∏ p ∈ Nat.primesLE y, hildebrandFactor g p 0) atTop (𝓝 1) := by
      simp_rw [h1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hΦ 0) hconst
  · -- `|Φ t| ≤ |hildebrandFactor g p t|`
    intro t p hp
    refine le_of_tendsto (hΦ t).abs ?_
    filter_upwards [eventually_ge_atTop p] with y hy
    have hpmem : p ∈ Nat.primesLE y := Nat.mem_primesLE.2 ⟨hy, hp⟩
    rw [← Finset.mul_prod_erase _ _ hpmem, abs_mul]
    have hrest : |∏ q ∈ (Nat.primesLE y).erase p, hildebrandFactor g q t| ≤ 1 := by
      rw [Finset.abs_prod]
      exact real_prod_le_one _ _ (fun _ _ => abs_nonneg _) fun q hq =>
        abs_hildebrandFactor_le_one g (Nat.prime_of_mem_primesLE (mem_erase.1 hq).2) t
    calc |hildebrandFactor g p t| * |∏ q ∈ (Nat.primesLE y).erase p, hildebrandFactor g q t|
        ≤ |hildebrandFactor g p t| * 1 := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
      _ = |hildebrandFactor g p t| := mul_one _

set_option maxHeartbeats 800000 in
/-- Pointwise convergence of the empirical characteristic function of `g(n+1) - g(n)` to `Φ(t)`
for `g(n) = f(n) - c log n` under `TruncatedPrimeSummable f c`. -/
lemma empirical_charfun_tendsto {f : ℕ → ℝ} (hf : IsAdditive f) {c : ℝ}
    (hc : TruncatedPrimeSummable f c) {Φ : ℝ → ℝ}
    (hΦ : ∀ t : ℝ, Tendsto (fun y : ℕ =>
      ∏ p ∈ Nat.primesLE y, hildebrandFactor (fun n => f n - c * log n) p t) atTop (𝓝 (Φ t)))
    (t : ℝ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Ioc 0 ⌊X⌋₊,
        Complex.exp ((t * ((f (n + 1) - c * log (n + 1 : ℕ)) - (f n - c * log (n : ℕ))) : ℝ) * Complex.I)) /
        (X : ℂ)) atTop (𝓝 (Φ t : ℂ)) := by
  classical
  let g : ℕ → ℝ := fun n => f n - c * log n
  have hg_add : IsAdditive g := by
    intro a b ha hb hcop
    dsimp [g]
    rw [hf a b ha hb hcop, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  -- Summability of the prime tail `min (g p ^ 2) 1 / p` and `1 / p^2` over `ℕ`
  have htail_min : Summable (fun n : ℕ => if n.Prime then min (g n ^ 2) 1 / (n : ℝ) else 0) :=
    summable_nat_of_prime_summable (fun n => div_nonneg (le_min (sq_nonneg _) zero_le_one) (by positivity)) hc
  have htail_sq : Summable (fun n : ℕ => if n.Prime then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) := by
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simp
    exact summable_nat_of_prime_summable (fun _ => by positivity)
      (hnat.comp_injective Subtype.val_injective)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `δ > 0` small enough so all 5 error pieces sum to `< ε`
  let C_t : ℝ := |t| + 1
  have hCt_pos : 0 < C_t := by dsimp [C_t]; positivity
  -- Pick `y : ℕ` large so:
  -- (1) `|∏_{p ≤ y} φ_p(t) - Φ(t)| < ε / 5`
  -- (2) `∑_{n > y, n prime} min (g n ^ 2) 1 / n < min (ε / 40) ((ε / (200 * C_t)) ^ 2)`
  -- (3) `∑_{n > y, n prime} 1 / n^2 < ε / 40`
  let η : ℝ := min (ε / 100) ((ε / (500 * C_t)) ^ 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.1 (hΦ t) (ε / 5) (by linarith)
  have htsum_tail1 : Tendsto (fun y : ℕ => ∑' k : ℕ,
      (if (k + (y + 1)).Prime then min (g (k + (y + 1)) ^ 2) 1 / ((k + (y + 1) : ℕ) : ℝ) else 0))
      atTop (𝓝 0) := by
    have h1 := htail_min.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun y : ℕ =>
        (∑' n : ℕ, (if n.Prime then min (g n ^ 2) 1 / (n : ℝ) else 0)) -
        ∑ n ∈ range (y + 1), (if n.Prime then min (g n ^ 2) 1 / (n : ℝ) else 0)) atTop (𝓝 0) := by
      have hsub := tendsto_const_nhds (x := ∑' n : ℕ, (if n.Prime then min (g n ^ 2) 1 / (n : ℝ) else 0)).sub
        (h1.comp (tendsto_add_atTop_nat 1))
      rwa [sub_self] at hsub
    refine h2.congr fun y => ?_
    have := htail_min.sum_add_tsum_nat_add (y + 1)
    linarith
  have htsum_tail2 : Tendsto (fun y : ℕ => ∑' k : ℕ,
      (if (k + (y + 1)).Prime then (1 : ℝ) / (((k + (y + 1) : ℕ) : ℝ) ^ 2) else 0))
      atTop (𝓝 0) := by
    have h1 := htail_sq.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun y : ℕ =>
        (∑' n : ℕ, (if n.Prime then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)) -
        ∑ n ∈ range (y + 1), (if n.Prime then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)) atTop (𝓝 0) := by
      have hsub := tendsto_const_nhds (x := ∑' n : ℕ, (if n.Prime then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)).sub
        (h1.comp (tendsto_add_atTop_nat 1))
      rwa [sub_self] at hsub
    refine h2.congr fun y => ?_
    have := htail_sq.sum_add_tsum_nat_add (y + 1)
    linarith
  obtain ⟨Y₂, hY₂⟩ := (htsum_tail1.eventually (eventually_lt_nhds hη_pos)).exists_forall_of_atTop
  obtain ⟨Y₃, hY₃⟩ := (htsum_tail2.eventually (eventually_lt_nhds (show 0 < ε / 100 by positivity))).exists_forall_of_atTop
  let y := max Y₁ (max Y₂ Y₃)
  have hy1 : Y₁ ≤ y := le_max_left _ _
  have hy2 : Y₂ ≤ y := (le_max_left _ _).trans (le_max_right _ _)
  have hy3 : Y₃ ≤ y := (le_max_right _ _).trans (le_max_right _ _)
  have hprod_close : |∏ p ∈ Nat.primesLE y, hildebrandFactor g p t - Φ t| < ε / 5 := by
    simpa [Real.dist_eq] using hY₁ y hy1
  have htail1_lt : ∑' k : ℕ,
      (if (k + (y + 1)).Prime then min (g (k + (y + 1)) ^ 2) 1 / ((k + (y + 1) : ℕ) : ℝ) else 0) < η :=
    hY₂ y hy2
  have htail2_lt : ∑' k : ℕ,
      (if (k + (y + 1)).Prime then (1 : ℝ) / (((k + (y + 1) : ℕ) : ℝ) ^ 2) else 0) < ε / 100 :=
    hY₃ y hy3
  -- Choose `M : ℕ` large so `(y + 1) * (8 / 2^(M+1)) < ε / 12` (so `(y + 1) / 2^(M+1) < ε / 96`)
  have hpow2_tend : Tendsto (fun M : ℕ => ((y + 1 : ℕ) : ℝ) * (8 / (2 : ℝ) ^ (M + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => ((1 / 2 : ℝ)) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun M : ℕ => ((y + 1 : ℕ) : ℝ) * 4 * ((1 / 2 : ℝ)) ^ M) atTop (𝓝 0) := by
      simpa using h1.const_mul (((y + 1 : ℕ) : ℝ) * 4)
    refine h2.congr fun M => ?_
    rw [pow_succ, one_div, inv_pow]; ring
  obtain ⟨M, hM⟩ := (hpow2_tend.eventually (eventually_lt_nhds (show 0 < ε / 12 by positivity))).exists
  -- Truncated Euler product vs exact Euler product at `y`:
  have htrunc_close : ‖∏ p ∈ Nat.primesLE y, (hildebrandFactorTrunc g p M t : ℂ) -
      ∏ p ∈ Nat.primesLE y, (hildebrandFactor g p t : ℂ)‖ < ε / 5 := by
    have hbd_trunc : ∀ p ∈ Nat.primesLE y, ‖(hildebrandFactorTrunc g p M t : ℂ)‖ ≤ 1 := by
      intro p hp
      have hp' := Nat.prime_of_mem_primesLE hp
      have havg := single_prime_period_avg g hp' M t
      rw [← havg, norm_div]
      have hQpos : (0 : ℝ) < (p ^ (M + 1) : ℕ) := by exact_mod_cast pow_pos hp'.pos (M + 1)
      rw [Complex.norm_natCast, div_le_one hQpos]
      calc ‖∑ r ∈ range (p ^ (M + 1)), Complex.exp ((t * localDiff g p M r : ℝ) * Complex.I)‖
          ≤ ∑ r ∈ range (p ^ (M + 1)), ‖Complex.exp ((t * localDiff g p M r : ℝ) * Complex.I)‖ :=
            norm_sum_le _ _
        _ = ∑ _r ∈ range (p ^ (M + 1)), (1 : ℝ) := by
            apply sum_congr rfl; intro r _
            exact Complex.norm_exp_ofReal_mul_I _
        _ = ((p ^ (M + 1) : ℕ) : ℝ) := by simp
    have hbd_exact : ∀ p ∈ Nat.primesLE y, ‖(hildebrandFactor g p t : ℂ)‖ ≤ 1 := fun p hp => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_hildebrandFactor_le_one g (Nat.prime_of_mem_primesLE hp) t
    have hle := norm_prod_sub_prod_le (Nat.primesLE y)
      (fun p => (hildebrandFactorTrunc g p M t : ℂ))
      (fun p => (hildebrandFactor g p t : ℂ)) hbd_trunc hbd_exact
    have hcard_y : ((Nat.primesLE y).card : ℝ) ≤ (y + 1 : ℕ) := by
      have hsub : Nat.primesLE y ⊆ range (y + 1) := fun p hp =>
        mem_range.2 (Nat.lt_succ_of_le (Nat.mem_primesLE.1 hp).1)
      exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    calc ‖∏ p ∈ Nat.primesLE y, (hildebrandFactorTrunc g p M t : ℂ) -
            ∏ p ∈ Nat.primesLE y, (hildebrandFactor g p t : ℂ)‖
        ≤ ∑ p ∈ Nat.primesLE y, ‖(hildebrandFactorTrunc g p M t : ℂ) - (hildebrandFactor g p t : ℂ)‖ := hle
      _ ≤ ∑ p ∈ Nat.primesLE y, (4 / (2 : ℝ) ^ (M + 1)) := by
          apply sum_le_sum; intro p hp
          have hp' := Nat.prime_of_mem_primesLE hp
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine (abs_hildebrandFactorTrunc_sub_le g hp' M t).trans ?_
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp'.two_le) _
      _ = ((Nat.primesLE y).card : ℝ) * (4 / (2 : ℝ) ^ (M + 1)) := by simp
      _ ≤ ((y + 1 : ℕ) : ℝ) * (8 / (2 : ℝ) ^ (M + 1)) := by
          have : (4 : ℝ) / (2 : ℝ) ^ (M + 1) ≤ 8 / (2 : ℝ) ^ (M + 1) := by gcongr; norm_num
          exact mul_le_mul hcard_y this (by positivity) (by positivity)
      _ < ε / 12 := hM
      _ < ε / 5 := by linarith
  -- Now let `Q = ∏ p ∈ Nat.primesLE y, p ^ (M + 1)` and pick `X₀` large enough
  let Q : ℕ := ∏ p ∈ Nat.primesLE y, p ^ (M + 1)
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  refine ⟨max 4 ((10 * (2 * (Q : ℝ) + 1) + 40) / ε), fun X hX => ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hX_big : (10 * (2 * (Q : ℝ) + 1) + 40) / ε ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  -- Define periodic approximation `h_per n = exp(i t ∑_{p ≤ y} localDiff g p M n)`
  let h_per : ℕ → ℂ := fun n =>
    Complex.exp ((t * ∑ p ∈ Nat.primesLE y, localDiff g p M n : ℝ) * Complex.I)
  have hper_Q : ∀ n : ℕ, h_per (n + Q) = h_per n := fun n => by
    dsimp [h_per]
    congr 2; congr 1; congr 1
    apply sum_congr rfl; intro p hp
    have hdvd : p ^ (M + 1) ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hmod : n + Q ≡ n [MOD p ^ (M + 1)] := by
      have : Q ≡ 0 [MOD p ^ (M + 1)] := Nat.modEq_zero_iff_dvd.2 hdvd
      simpa using this.add_left n
    exact localDiff_periodic g p M hmod
  have hper_bd : ∀ n : ℕ, ‖h_per n‖ ≤ 1 := fun n => (Complex.norm_exp_ofReal_mul_I _).le
  have hper_avg := periodic_avg_error hQ_pos hper_Q hper_bd hXpos
  rw [multi_prime_period_avg g (Nat.primesLE y) (fun p hp => Nat.prime_of_mem_primesLE hp) M t] at hper_avg
  have hper_err : (2 * (Q : ℝ) + 1) / X < ε / 5 := by
    rw [div_lt_iff₀ hXpos]
    have h1 := (div_le_iff₀ hε).1 hX_big
    nlinarith [show (0 : ℝ) < (Q : ℝ) by exact_mod_cast hQ_pos]
  -- Compare empirical average of `exp(i t (g(n+1) - g(n)))` with empirical average of `h_per n`!
  -- Define strongly additive small-prime tail `z_small(n) = ∑_{p ∣ n, p > y, |g p| ≤ 1} g p`
  let z_small : ℕ → ℝ := fun n =>
    ∑ p ∈ n.primeFactors, if y < p ∧ |g p| ≤ 1 then g p else 0
  have hz_sa : IsStronglyAdditive z_small := by
    intro n hn
    dsimp [z_small]
    apply sum_congr rfl; intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    rw [hp_prime.primeFactors, sum_singleton]
  -- Bad set `Bad` of `n ∈ Ioc 0 ⌊X⌋₊` where any of the exceptional conditions holds:
  --  (a) `∃ p ≤ y, p^(M+1) ∣ n ∨ p^(M+1) ∣ (n+1)`
  --  (b) `∃ p > y, p^2 ∣ n ∨ p^2 ∣ (n+1)`
  --  (c) `∃ p > y, |g p| > 1 ∧ (p ∣ n ∨ p ∣ (n+1))`
  let Bad : Finset ℕ := (Ioc 0 ⌊X⌋₊).filter fun n =>
    (∃ p ∈ Nat.primesLE y, p ^ (M + 1) ∣ n ∨ p ^ (M + 1) ∣ n + 1) ∨
    (∃ p ∈ Nat.primesLE (⌊X⌋₊ + 1), y < p ∧ (p ^ 2 ∣ n ∨ p ^ 2 ∣ n + 1)) ∨
    (∃ p ∈ Nat.primesLE (⌊X⌋₊ + 1), y < p ∧ 1 < |g p| ∧ (p ∣ n ∨ p ∣ n + 1))
  -- Outside `Bad`, `g(n+1) - g(n) = (∑_{p ≤ y} localDiff g p M n) + (z_small (n+1) - z_small n)`!
  have hgood_eq : ∀ n ∈ Ioc 0 ⌊X⌋₊, n ∉ Bad →
      g (n + 1) - g n = (∑ p ∈ Nat.primesLE y, localDiff g p M n) + (z_small (n + 1) - z_small n) := by
    intro n hn hnbad
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnX : n ≤ ⌊X⌋₊ := (mem_Ioc.1 hn).2
    have hnot : ¬ ((∃ p ∈ Nat.primesLE y, p ^ (M + 1) ∣ n ∨ p ^ (M + 1) ∣ n + 1) ∨
        (∃ p ∈ Nat.primesLE (⌊X⌋₊ + 1), y < p ∧ (p ^ 2 ∣ n ∨ p ^ 2 ∣ n + 1)) ∨
        (∃ p ∈ Nat.primesLE (⌊X⌋₊ + 1), y < p ∧ 1 < |g p| ∧ (p ∣ n ∨ p ∣ n + 1))) :=
      fun h => hnbad (mem_filter.2 ⟨hn, h⟩)
    have hval_split : ∀ m : ℕ, 0 < m → m ≤ ⌊X⌋₊ + 1 →
        (∀ p ∈ Nat.primesLE y, ¬ p ^ (M + 1) ∣ m) →
        (∀ p ∈ Nat.primesLE (⌊X⌋₊ + 1), y < p → ¬ p ^ 2 ∣ m) →
        (∀ p ∈ Nat.primesLE (⌊X⌋₊ + 1), y < p → 1 < |g p| → ¬ p ∣ m) →
        g m = (∑ p ∈ Nat.primesLE y, localVal g p M m) + z_small m := by
      intro m hm0 hmX hno1 hno2 hno3
      rw [additive_eq_sum_primeFactors_pow hg_add hm0]
      have hsplit_pf : m.primeFactors =
          m.primeFactors.filter (· ≤ y) ∪ m.primeFactors.filter (fun p => ¬ p ≤ y) := by
        ext p; simp only [mem_union, mem_filter]; tauto
      have hdisj_pf : Disjoint (m.primeFactors.filter (· ≤ y))
          (m.primeFactors.filter (fun p => ¬ p ≤ y)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.1 h2).2 (mem_filter.1 h1).2
      rw [hsplit_pf, sum_union hdisj_pf]
      congr 1
      · -- Small primes `p ≤ y`
        have hsub : m.primeFactors.filter (· ≤ y) ⊆ Nat.primesLE y := fun p hp =>
          Nat.mem_primesLE.2 ⟨(mem_filter.1 hp).2, Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1⟩
        rw [← sum_sdiff hsub]
        have hzero_other : ∑ p ∈ Nat.primesLE y \ m.primeFactors.filter (· ≤ y), localVal g p M m = 0 := by
          apply sum_eq_zero; intro p hp
          have hp_prime := Nat.prime_of_mem_primesLE (mem_sdiff.1 hp).1
          have hpy := (Nat.mem_primesLE.1 (mem_sdiff.1 hp).1).1
          have hndvd : ¬ p ∣ m := fun hd =>
            (mem_sdiff.1 hp).2 (mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp_prime, hd, hm0.ne'⟩, hpy⟩)
          unfold localVal
          apply sum_eq_zero; intro k hk
          have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
          have : ¬ p ^ k ∣ m := fun hd => hndvd ((dvd_pow_self p (by omega)).trans hd)
          simp [this]
        rw [hzero_other, zero_add]
        apply sum_congr rfl; intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
        set k := m.factorization p
        have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp_prime hm0.ne'
          (Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1)
        have hk_le : k ≤ M := by
          by_contra hgt
          have hM1 : M + 1 ≤ k := by omega
          exact hno1 p (hsub hp) ((Nat.pow_dvd_pow p hM1).trans (Nat.ordProj_dvd m p))
        have hd1 : p ^ k ∣ m := Nat.ordProj_dvd m p
        have hd2 : ¬ p ^ (k + 1) ∣ m := fun hd => by
          have := (hp_prime.pow_dvd_iff_le_factorization hm0.ne').1 hd; omega
        unfold localVal
        rw [Finset.sum_eq_single k]
        · simp [hd1, hd2]
        · intro j hj hjk
          by_cases hlt : j < k
          · have : p ^ (j + 1) ∣ m := (Nat.pow_dvd_pow p (by omega)).trans hd1; simp [this]
          · have : ¬ p ^ j ∣ m := fun hd => hd2 ((Nat.pow_dvd_pow p (by omega)).trans hd); simp [this]
        · intro hnk; exact absurd (mem_Icc.2 ⟨hk_pos, hk_le⟩) hnk
      · -- Large primes `p > y`
        have hz_split : z_small m =
            (∑ p ∈ m.primeFactors.filter (· ≤ y), if y < p ∧ |g p| ≤ 1 then g p else 0) +
            (∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ y), if y < p ∧ |g p| ≤ 1 then g p else 0) := by
          dsimp [z_small]
          conv_lhs => rw [hsplit_pf]
          exact sum_union hdisj_pf
        rw [hz_split]
        have hsmall_zero : ∑ p ∈ m.primeFactors.filter (· ≤ y),
            (if y < p ∧ |g p| ≤ 1 then g p else 0) = 0 := by
          apply sum_eq_zero; intro p hp
          have hle := (mem_filter.1 hp).2
          have : ¬ y < p := by omega
          simp [this]
        rw [hsmall_zero, zero_add]
        apply sum_congr rfl; intro p hp
        have hp_pf := (mem_filter.1 hp).1
        have hp_gt : y < p := lt_of_not_ge (mem_filter.1 hp).2
        have hp_prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_pf
        have hpX : p ∈ Nat.primesLE (⌊X⌋₊ + 1) :=
          Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd hm0 hp_dvd).trans hmX, hp_prime⟩
        have hk1 : m.factorization p = 1 := by
          have hpos : 0 < m.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hm0.ne' hp_dvd
          have hlt2 : ¬ 2 ≤ m.factorization p := fun h2 =>
            hno2 p hpX hp_gt ((Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd m p))
          omega
        have hgle1 : |g p| ≤ 1 := by
          by_contra hgt1
          exact hno3 p hpX hp_gt (lt_of_not_ge hgt1) hp_dvd
        simp only [hk1, pow_one, hp_gt, hgle1, and_self, ite_true]
    have h1 := hval_split (n + 1) (by omega) (by omega)
      (fun p hp hd => hnot (Or.inl ⟨p, hp, Or.inr hd⟩))
      (fun p hp hpgt hd => hnot (Or.inr (Or.inl ⟨p, hp, hpgt, Or.inr hd⟩)))
      (fun p hp hpgt hg hd => hnot (Or.inr (Or.inr ⟨p, hp, hpgt, hg, Or.inr hd⟩)))
    have h2 := hval_split n hn0 (by omega)
      (fun p hp hd => hnot (Or.inl ⟨p, hp, Or.inl hd⟩))
      (fun p hp hpgt hd => hnot (Or.inr (Or.inl ⟨p, hp, hpgt, Or.inl hd⟩)))
      (fun p hp hpgt hg hd => hnot (Or.inr (Or.inr ⟨p, hp, hpgt, hg, Or.inl hd⟩)))
    rw [h1, h2]
    unfold localDiff
    rw [sum_sub_distrib]
    ring
  -- Bound `Bad.card / X`:
  have hcount_dvd : ∀ d : ℕ, 0 < d →
      (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n ∨ d ∣ n + 1)).card : ℝ) ≤ 2 * (X + 1) / (d : ℝ) := by
    intro d hd
    have hsub : (Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n ∨ d ∣ n + 1) ⊆
        (Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n) ∪ (Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n + 1) := by
      intro n hn
      rcases (mem_filter.1 hn).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 hn).1, h1⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hn).1, h2⟩)
    have h1 : (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card : ℝ) ≤ X / (d : ℝ) :=
      (card_multiples_bounds hXpos.le hd).2
    have h2 : (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n + 1)).card : ℝ) ≤ (X + 1) / (d : ℝ) := by
      have hinj : ((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n + 1)).card ≤
          ((Ioc 0 ⌊X + 1⌋₊).filter (fun m => d ∣ m)).card := by
        have hmap : ((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n + 1)).image (· + 1) ⊆
            (Ioc 0 ⌊X + 1⌋₊).filter (fun m => d ∣ m) := by
          intro m hm
          obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
          refine mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, ?_⟩, (mem_filter.1 hn).2⟩
          have hfl : ⌊X⌋₊ + 1 = ⌊X + 1⌋₊ := (Nat.floor_add_one hXpos.le).symm
          have := (mem_Ioc.1 (mem_filter.1 hn).1).2
          omega
        rw [← card_image_of_injective _ (add_left_injective 1)]
        exact card_le_card hmap
      have hinjR : (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n + 1)).card : ℝ) ≤
          (((Ioc 0 ⌊X + 1⌋₊).filter (fun m => d ∣ m)).card : ℝ) := by exact_mod_cast hinj
      exact hinjR.trans (card_multiples_bounds (by linarith) hd).2
    have hcard_le := (card_le_card hsub).trans (card_union_le _ _)
    have hR : (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n ∨ d ∣ n + 1)).card : ℝ) ≤
        (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card : ℝ) +
        (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n + 1)).card : ℝ) := by exact_mod_cast hcard_le
    have hXle : X / (d : ℝ) ≤ (X + 1) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [show (X + 1) / (d : ℝ) + (X + 1) / (d : ℝ) = 2 * (X + 1) / (d : ℝ) by ring]
  have hBad_card : (Bad.card : ℝ) / X < ε / 10 := by
    let B1 := (Nat.primesLE y).biUnion fun p => (Ioc 0 ⌊X⌋₊).filter (fun n => p ^ (M + 1) ∣ n ∨ p ^ (M + 1) ∣ n + 1)
    let B2 := ((Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p)).biUnion fun p =>
      (Ioc 0 ⌊X⌋₊).filter (fun n => p ^ 2 ∣ n ∨ p ^ 2 ∣ n + 1)
    let B3 := ((Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p ∧ 1 < |g p|)).biUnion fun p =>
      (Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∨ p ∣ n + 1)
    have hBad_sub : Bad ⊆ B1 ∪ (B2 ∪ B3) := by
      intro n hn
      obtain ⟨hnI, hcond⟩ := mem_filter.1 hn
      rcases hcond with ⟨p, hp, hd⟩ | ⟨p, hp, hpgt, hd⟩ | ⟨p, hp, hpgt, hg1, hd⟩
      · exact mem_union_left _ (mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hnI, hd⟩⟩)
      · exact mem_union_right _ (mem_union_left _
          (mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, hpgt⟩, mem_filter.2 ⟨hnI, hd⟩⟩))
      · exact mem_union_right _ (mem_union_right _
          (mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, hpgt, hg1⟩, mem_filter.2 ⟨hnI, hd⟩⟩))
    have hB1 : (B1.card : ℝ) ≤ 2 * (X + 1) * (((y + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (M + 1))) := by
      have h1 : (B1.card : ℝ) ≤ ∑ p ∈ Nat.primesLE y,
          (((Ioc 0 ⌊X⌋₊).filter (fun n => p ^ (M + 1) ∣ n ∨ p ^ (M + 1) ∣ n + 1)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      calc (B1.card : ℝ)
          ≤ ∑ p ∈ Nat.primesLE y, 2 * (X + 1) / ((p ^ (M + 1) : ℕ) : ℝ) :=
            h1.trans (sum_le_sum fun p hp =>
              hcount_dvd _ (pow_pos (Nat.prime_of_mem_primesLE hp).pos _))
        _ ≤ ∑ _p ∈ Nat.primesLE y, 2 * (X + 1) / (2 : ℝ) ^ (M + 1) := by
            apply sum_le_sum; intro p hp
            rw [Nat.cast_pow]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le) _)
        _ = 2 * (X + 1) * (((Nat.primesLE y).card : ℝ) * (1 / (2 : ℝ) ^ (M + 1))) := by
            simp only [sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * (X + 1) * (((y + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (M + 1))) := by
            have hsub : Nat.primesLE y ⊆ range (y + 1) := fun p hp =>
              mem_range.2 (Nat.lt_succ_of_le (Nat.mem_primesLE.1 hp).1)
            have hcy : ((Nat.primesLE y).card : ℝ) ≤ (y + 1 : ℕ) := by
              exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
            gcongr
    have hB2 : (B2.card : ℝ) ≤ 2 * (X + 1) * (ε / 100) := by
      have h1 : (B2.card : ℝ) ≤ ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p),
          (((Ioc 0 ⌊X⌋₊).filter (fun n => p ^ 2 ∣ n ∨ p ^ 2 ∣ n + 1)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have hsum_le : ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p),
          (1 : ℝ) / ((p : ℝ) ^ 2) ≤
          ∑' k : ℕ, (if (k + (y + 1)).Prime then (1 : ℝ) / (((k + (y + 1) : ℕ) : ℝ) ^ 2) else 0) := by
        let s' := ((Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p)).image (fun p => p - (y + 1))
        have heq : ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p), (1 : ℝ) / ((p : ℝ) ^ 2) =
            ∑ k ∈ s', (if (k + (y + 1)).Prime then (1 : ℝ) / (((k + (y + 1) : ℕ) : ℝ) ^ 2) else 0) := by
          rw [sum_image]
          · apply sum_congr rfl; intro p hp
            have hpy : y < p := (mem_filter.1 hp).2
            have hp' := Nat.prime_of_mem_primesLE (mem_filter.1 hp).1
            simp only [show p - (y + 1) + (y + 1) = p by omega, hp', ite_true]
          · intro a ha b hb h
            have ha' : y < a := (mem_filter.1 ha).2
            have hb' : y < b := (mem_filter.1 hb).2
            have : a - (y + 1) = b - (y + 1) := h
            omega
        rw [heq]
        exact ((summable_nat_add_iff (y + 1)).2 htail_sq).sum_le_tsum s' fun k _ => by
          by_cases h : (k + (y + 1)).Prime
          · simp only [h, ite_true]; positivity
          · simp only [h, ite_false]; exact le_rfl
      calc (B2.card : ℝ)
          ≤ ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p), 2 * (X + 1) / ((p ^ 2 : ℕ) : ℝ) :=
            h1.trans (sum_le_sum fun p hp =>
              hcount_dvd _ (pow_pos (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos 2))
        _ = 2 * (X + 1) * ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p), (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [mul_sum]; apply sum_congr rfl; intro p _; rw [Nat.cast_pow]; ring
        _ ≤ 2 * (X + 1) * (ε / 100) := by
            gcongr; exact hsum_le.trans htail2_lt.le
    have hB3 : (B3.card : ℝ) ≤ 2 * (X + 1) * (ε / 100) := by
      have h1 : (B3.card : ℝ) ≤ ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p ∧ 1 < |g p|),
          (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∨ p ∣ n + 1)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have hsum_le : ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p ∧ 1 < |g p|), (1 : ℝ) / (p : ℝ) ≤
          ∑' k : ℕ, (if (k + (y + 1)).Prime then min (g (k + (y + 1)) ^ 2) 1 / ((k + (y + 1) : ℕ) : ℝ) else 0) := by
        let s' := ((Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p ∧ 1 < |g p|)).image (fun p => p - (y + 1))
        have heq : ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p ∧ 1 < |g p|), (1 : ℝ) / (p : ℝ) =
            ∑ k ∈ s', (if (k + (y + 1)).Prime then min (g (k + (y + 1)) ^ 2) 1 / ((k + (y + 1) : ℕ) : ℝ) else 0) := by
          rw [sum_image]
          · apply sum_congr rfl; intro p hp
            have hpy : y < p := (mem_filter.1 hp).2.1
            have hgp : 1 < |g p| := (mem_filter.1 hp).2.2
            have hp' := Nat.prime_of_mem_primesLE (mem_filter.1 hp).1
            have hsq : 1 ≤ g p ^ 2 := by nlinarith [sq_abs (g p)]
            simp only [show p - (y + 1) + (y + 1) = p by omega, hp', ite_true, min_eq_right hsq]
          · intro a ha b hb h
            have ha' : y < a := (mem_filter.1 ha).2.1
            have hb' : y < b := (mem_filter.1 hb).2.1
            have : a - (y + 1) = b - (y + 1) := h
            omega
        rw [heq]
        exact ((summable_nat_add_iff (y + 1)).2 htail_min).sum_le_tsum s' fun k _ => by
          by_cases h : (k + (y + 1)).Prime
          · simp only [h, ite_true]; exact div_nonneg (le_min (sq_nonneg _) zero_le_one) (by positivity)
          · simp only [h, ite_false]; exact le_rfl
      calc (B3.card : ℝ)
          ≤ ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p ∧ 1 < |g p|), 2 * (X + 1) / (p : ℝ) :=
            h1.trans (sum_le_sum fun p hp =>
              hcount_dvd _ (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos)
        _ = 2 * (X + 1) * ∑ p ∈ (Nat.primesLE (⌊X⌋₊ + 1)).filter (fun p => y < p ∧ 1 < |g p|), (1 : ℝ) / (p : ℝ) := by
            rw [mul_sum]; apply sum_congr rfl; intro p _; ring
        _ ≤ 2 * (X + 1) * (ε / 100) := by
            gcongr; exact hsum_le.trans (htail1_lt.le.trans (min_le_left _ _))
    have hBad_sum : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
      have h1 := (card_le_card hBad_sub).trans (card_union_le _ _)
      have h2 := card_union_le B2 B3
      have hnat : Bad.card ≤ B1.card + (B2.card + B3.card) := h1.trans (Nat.add_le_add_left h2 _)
      have hR : (Bad.card : ℝ) ≤ (B1.card : ℝ) + ((B2.card : ℝ) + (B3.card : ℝ)) := by exact_mod_cast hnat
      linarith
    have hX1 : (X + 1) / X ≤ 5 / 4 := by
      rw [div_le_iff₀ hXpos]; linarith
    have hM' : ((y + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (M + 1)) < ε / 96 := by
      have : ((y + 1 : ℕ) : ℝ) * (8 / (2 : ℝ) ^ (M + 1)) = 8 * (((y + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (M + 1))) := by ring
      linarith [hM]
    calc (Bad.card : ℝ) / X
        ≤ (2 * (X + 1) * (((y + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (M + 1)) + ε / 100 + ε / 100)) / X := by
          apply div_le_div_of_nonneg_right _ hXpos.le
          linarith [hBad_sum, hB1, hB2, hB3]
      _ = 2 * ((X + 1) / X) * (((y + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (M + 1)) + ε / 100 + ε / 100) := by ring
      _ < 2 * (5 / 4) * (ε / 96 + ε / 100 + ε / 100) := by
          have hpos_in : 0 < ((y + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (M + 1)) + ε / 100 + ε / 100 := by positivity
          nlinarith [hX1, hM']
      _ < ε / 10 := by linarith
  -- Bound the small-prime tail via Turán–Kubilius on `z_small` at scale `X + 1`!
  have hsmall_L1 : |t| * (∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n|) / X < ε / 5 := by
    have hpm : primeMoment z_small (X + 1) 2 ≤ η := by
      have hterm : ∀ p ∈ Nat.primesLE ⌊X + 1⌋₊,
          |z_small p| ^ 2 / (p : ℝ) =
            if y < p ∧ |g p| ≤ 1 then g p ^ 2 / (p : ℝ) else 0 := by
        intro p hp
        have hp' := Nat.prime_of_mem_primesLE hp
        have hz_p : z_small p = if y < p ∧ |g p| ≤ 1 then g p else 0 := by
          dsimp [z_small]; rw [hp'.primeFactors, sum_singleton]
        rw [hz_p]
        split_ifs
        · rw [sq_abs]
        · simp
      unfold primeMoment
      rw [sum_congr rfl hterm, ← sum_filter]
      let s' := ((Nat.primesLE ⌊X + 1⌋₊).filter (fun p => y < p ∧ |g p| ≤ 1)).image (fun p => p - (y + 1))
      have heq : ∑ p ∈ (Nat.primesLE ⌊X + 1⌋₊).filter (fun p => y < p ∧ |g p| ≤ 1), g p ^ 2 / (p : ℝ) =
          ∑ k ∈ s', (if (k + (y + 1)).Prime then min (g (k + (y + 1)) ^ 2) 1 / ((k + (y + 1) : ℕ) : ℝ) else 0) := by
        rw [sum_image]
        · apply sum_congr rfl; intro p hp
          have hpy : y < p := (mem_filter.1 hp).2.1
          have hgp : |g p| ≤ 1 := (mem_filter.1 hp).2.2
          have hp' := Nat.prime_of_mem_primesLE (mem_filter.1 hp).1
          have hsq : g p ^ 2 ≤ 1 := by
            rw [← sq_abs (g p)]; exact (pow_le_pow_left₀ (abs_nonneg _) hgp 2).trans_eq (one_pow 2)
          simp only [show p - (y + 1) + (y + 1) = p by omega, hp', ite_true, min_eq_left hsq]
        · intro a ha b hb h
          have ha' : y < a := (mem_filter.1 ha).2.1
          have hb' : y < b := (mem_filter.1 hb).2.1
          have : a - (y + 1) = b - (y + 1) := h
          omega
      rw [heq]
      exact (((summable_nat_add_iff (y + 1)).2 htail_min).sum_le_tsum s' fun k _ => by
        by_cases h : (k + (y + 1)).Prime
        · simp only [h, ite_true]; exact div_nonneg (le_min (sq_nonneg _) zero_le_one) (by positivity)
        · simp only [h, ite_false]; exact le_rfl).trans
        htail1_lt.le
    have hTK := turan_kubilius_stronglyAdditive z_small hz_sa (X := X + 1) (by linarith)
    unfold initialMean at hTK
    have hsum_sq : ∑ m ∈ Ioc 0 ⌊X + 1⌋₊, (z_small m - primeCenter z_small (X + 1)) ^ 2 ≤
        320 * (X + 1) * η := by
      have h1 := (div_le_iff₀ (by linarith : 0 < X + 1)).1 hTK
      have h2 : 320 * primeMoment z_small (X + 1) 2 * (X + 1) ≤ 320 * (X + 1) * η := by
        nlinarith [hpm]
      linarith
    -- Triangle inequality: `|z_small (n+1) - z_small n| ≤ |z_small (n+1) - μ| + |z_small n - μ|`
    let μ := primeCenter z_small (X + 1)
    have hL1_le : ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n| ≤
        2 * ∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ| := by
      have h1 : ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n| ≤
          (∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - μ|) + ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small n - μ| := by
        rw [← sum_add_distrib]
        apply sum_le_sum; intro n _
        calc |z_small (n + 1) - z_small n|
            = |(z_small (n + 1) - μ) - (z_small n - μ)| := by ring_nf
          _ ≤ |z_small (n + 1) - μ| + |z_small n - μ| := abs_sub _ _
      have hsub1 : Ioc 0 ⌊X⌋₊ ⊆ Ioc 0 ⌊X + 1⌋₊ := fun n hn =>
        mem_Ioc.2 ⟨(mem_Ioc.1 hn).1, (mem_Ioc.1 hn).2.trans (Nat.floor_le_floor (by linarith))⟩
      have hsub2 : (Ioc 0 ⌊X⌋₊).image (· + 1) ⊆ Ioc 0 ⌊X + 1⌋₊ := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
        have hfl : ⌊X + 1⌋₊ = ⌊X⌋₊ + 1 := Nat.floor_add_one hXpos.le
        exact mem_Ioc.2 ⟨by omega, by have := (mem_Ioc.1 hn).2; omega⟩
      have hA : ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small n - μ| ≤ ∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ| :=
        sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => abs_nonneg _)
      have hB : ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - μ| ≤ ∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ| := by
        have : ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - μ| =
            ∑ m ∈ (Ioc 0 ⌊X⌋₊).image (· + 1), |z_small m - μ| := by
          rw [sum_image (fun _ _ _ _ h => by omega)]
        rw [this]
        exact sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => abs_nonneg _)
      linarith
    -- Cauchy-Schwarz: `(∑_{m ≤ X+1} |z_small m - μ|)^2 ≤ (X + 1) * 320 * (X + 1) * η`
    have hCS : (∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ|) ^ 2 ≤ 320 * (X + 1) ^ 2 * η := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Ioc 0 ⌊X + 1⌋₊) (fun _ => (1 : ℝ))
        (fun m => |z_small m - μ|)
      simp only [one_mul, one_pow, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one,
        sq_abs] at h1
      have hfl : (⌊X + 1⌋₊ : ℝ) ≤ X + 1 := Nat.floor_le (by linarith)
      calc (∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ|) ^ 2
          ≤ (⌊X + 1⌋₊ : ℝ) * ∑ m ∈ Ioc 0 ⌊X + 1⌋₊, (z_small m - μ) ^ 2 := h1
        _ ≤ (X + 1) * (320 * (X + 1) * η) :=
            mul_le_mul hfl hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
        _ = 320 * (X + 1) ^ 2 * η := by ring
    have hη_sq : η ≤ (ε / (500 * C_t)) ^ 2 := min_le_right _ _
    have hL1_sqrt : ∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ| ≤ 20 * (X + 1) * (ε / (500 * C_t)) := by
      have hsq : (∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ|) ^ 2 ≤
          (20 * (X + 1) * (ε / (500 * C_t))) ^ 2 := by
        calc (∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ|) ^ 2
            ≤ 320 * (X + 1) ^ 2 * η := hCS
          _ ≤ 400 * (X + 1) ^ 2 * (ε / (500 * C_t)) ^ 2 := by
              have h1 : 320 * (X + 1) ^ 2 * η ≤ 320 * (X + 1) ^ 2 * (ε / (500 * C_t)) ^ 2 := by gcongr
              have h2 : 0 ≤ (X + 1) ^ 2 * (ε / (500 * C_t)) ^ 2 := by positivity
              linarith
          _ = (20 * (X + 1) * (ε / (500 * C_t))) ^ 2 := by ring
      nlinarith [sq_nonneg (20 * (X + 1) * (ε / (500 * C_t)) - ∑ m ∈ Ioc 0 ⌊X + 1⌋₊, |z_small m - μ|),
        sum_nonneg (s := Ioc 0 ⌊X + 1⌋₊) (f := fun m => |z_small m - μ|) (fun _ _ => abs_nonneg _),
        show (0 : ℝ) ≤ 20 * (X + 1) * (ε / (500 * C_t)) by positivity]
    have hX1 : (X + 1) / X ≤ 5 / 4 := by rw [div_le_iff₀ hXpos]; linarith
    have ht_le : |t| ≤ C_t := by dsimp [C_t]; linarith
    calc |t| * (∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n|) / X
        ≤ C_t * (2 * (20 * (X + 1) * (ε / (500 * C_t)))) / X := by
          apply div_le_div_of_nonneg_right _ hXpos.le
          exact mul_le_mul ht_le (hL1_le.trans (by linarith [hL1_sqrt]))
            (sum_nonneg fun _ _ => abs_nonneg _) hCt_pos.le
      _ = ((X + 1) / X) * (40 * ε / 500) := by field_simp [hCt_pos.ne', hXpos.ne']; ring
      _ ≤ (5 / 4) * (40 * ε / 500) := by gcongr
      _ = ε / 10 := by ring
      _ < ε / 5 := by linarith
  -- Compare empirical sum of `exp(i t (g(n+1) - g(n)))` with empirical sum of `h_per n`
  have hemp_diff :
      ‖(∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I)) / (X : ℂ) -
        (∑ n ∈ Ioc 0 ⌊X⌋₊, h_per n) / (X : ℂ)‖ < 2 * ε / 5 := by
    rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXpos]
    have hnorm_sum : ‖∑ n ∈ Ioc 0 ⌊X⌋₊,
        (Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) - h_per n)‖ ≤
        2 * (Bad.card : ℝ) + |t| * ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n| := by
      have hterm : ∀ n ∈ Ioc 0 ⌊X⌋₊,
          ‖Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) - h_per n‖ ≤
            (if n ∈ Bad then (2 : ℝ) else 0) + |t| * |z_small (n + 1) - z_small n| := by
        intro n hn
        by_cases hnb : n ∈ Bad
        · simp only [hnb, ite_true]
          have h1 : ‖Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) - h_per n‖ ≤ 2 := by
            calc ‖Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) - h_per n‖
                ≤ ‖Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I)‖ + ‖h_per n‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (Complex.norm_exp_ofReal_mul_I _).le (hper_bd n)
              _ = 2 := by norm_num
          linarith [mul_nonneg (abs_nonneg t) (abs_nonneg (z_small (n + 1) - z_small n))]
        · simp only [hnb, ite_false, zero_add]
          -- Elementary `‖exp(i a) - exp(i b)‖ ≤ |a - b|`:
          -- `‖e^{iθ} - 1‖^2 = (cos θ - 1)^2 + sin^2 θ = 2 - 2 cos θ = 4 sin^2(θ/2) ≤ θ^2`!
          have hlip : ∀ a b : ℝ, ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤
              |a - b| := fun a b => by
            have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
                Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
              rw [mul_sub, mul_one, ← Complex.exp_add]
              congr 1; push_cast; ring
            rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            set θ := a - b
            have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
              rw [Complex.exp_mul_I]
              have hre : ((Complex.cos θ + Complex.sin θ * Complex.I) - 1).re = Real.cos θ - 1 := by
                simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
              have him : ((Complex.cos θ + Complex.sin θ * Complex.I) - 1).im = Real.sin θ := by
                simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
              rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
              have hcos2 : 2 - 2 * Real.cos θ = 4 * (Real.sin (θ / 2)) ^ 2 := by
                have hc2 := Real.cos_two_mul (θ / 2)
                have hsq1 := Real.sin_sq_add_cos_sq (θ / 2)
                have h2 : 2 * (θ / 2) = θ := by ring
                rw [h2] at hc2
                nlinarith
              have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
                  4 * (Real.sin (θ / 2)) ^ 2 := by
                have hsq1 := Real.sin_sq_add_cos_sq θ
                nlinarith [hcos2]
              rw [htrig]
              have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
              have hsin2 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
                rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
                exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
              rw [sq_abs]
              nlinarith
            nlinarith [sq_nonneg (|θ| - ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖),
              norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]
          dsimp [h_per]
          calc ‖Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) -
                Complex.exp ((t * ∑ p ∈ Nat.primesLE y, localDiff g p M n : ℝ) * Complex.I)‖
              ≤ |t * (g (n + 1) - g n) - t * ∑ p ∈ Nat.primesLE y, localDiff g p M n| := hlip _ _
            _ = |t * (z_small (n + 1) - z_small n)| := by
                rw [hgood_eq n hn hnb]; congr 1; ring
            _ = |t| * |z_small (n + 1) - z_small n| := abs_mul _ _
      calc ‖∑ n ∈ Ioc 0 ⌊X⌋₊, (Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) - h_per n)‖
          ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, ‖Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) - h_per n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, ((if n ∈ Bad then (2 : ℝ) else 0) + |t| * |z_small (n + 1) - z_small n|) :=
            sum_le_sum hterm
        _ = (∑ n ∈ Ioc 0 ⌊X⌋₊, if n ∈ Bad then (2 : ℝ) else 0) +
              |t| * ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n| := by
            rw [sum_add_distrib, ← mul_sum]
        _ = 2 * (Bad.card : ℝ) + |t| * ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n| := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            have heq : (Ioc 0 ⌊X⌋₊).filter (fun n => n ∈ Bad) = Bad := by
              ext n; simp only [mem_filter, and_iff_right_iff_imp]
              exact fun h => (mem_filter.1 h).1
            rw [heq]; ring
    calc ‖∑ n ∈ Ioc 0 ⌊X⌋₊, (Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I) - h_per n)‖ / X
        ≤ (2 * (Bad.card : ℝ) + |t| * ∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n|) / X :=
          div_le_div_of_nonneg_right hnorm_sum hXpos.le
      _ = 2 * ((Bad.card : ℝ) / X) + |t| * (∑ n ∈ Ioc 0 ⌊X⌋₊, |z_small (n + 1) - z_small n|) / X := by ring
      _ < 2 * (ε / 10) + ε / 5 := by linarith [hBad_card, hsmall_L1]
      _ = 2 * ε / 5 := by ring
  -- Combine all 4 triangle-inequality pieces (`< 2ε/5 + ε/5 + ε/5 + ε/5 = ε`)!
  rw [dist_eq_norm]
  have h4 : ‖∏ p ∈ Nat.primesLE y, (hildebrandFactor g p t : ℂ) - (Φ t : ℂ)‖ < ε / 5 := by
    rw [← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hprod_close
  have htri :
      ‖(∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I)) / (X : ℂ) - (Φ t : ℂ)‖ ≤
      ‖(∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I)) / (X : ℂ) -
        (∑ n ∈ Ioc 0 ⌊X⌋₊, h_per n) / (X : ℂ)‖ +
      ‖(∑ n ∈ Ioc 0 ⌊X⌋₊, h_per n) / (X : ℂ) -
        ∏ p ∈ Nat.primesLE y, (hildebrandFactorTrunc g p M t : ℂ)‖ +
      ‖∏ p ∈ Nat.primesLE y, (hildebrandFactorTrunc g p M t : ℂ) -
        ∏ p ∈ Nat.primesLE y, (hildebrandFactor g p t : ℂ)‖ +
      ‖∏ p ∈ Nat.primesLE y, (hildebrandFactor g p t : ℂ) - (Φ t : ℂ)‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      ((∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * (g (n + 1) - g n) : ℝ) * Complex.I)) / (X : ℂ))
      ((∑ n ∈ Ioc 0 ⌊X⌋₊, h_per n) / (X : ℂ)) (Φ t : ℂ)
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      ((∑ n ∈ Ioc 0 ⌊X⌋₊, h_per n) / (X : ℂ))
      (∏ p ∈ Nat.primesLE y, (hildebrandFactorTrunc g p M t : ℂ)) (Φ t : ℂ)
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (∏ p ∈ Nat.primesLE y, (hildebrandFactorTrunc g p M t : ℂ))
      (∏ p ∈ Nat.primesLE y, (hildebrandFactor g p t : ℂ)) (Φ t : ℂ)
    linarith
  have hcast_g : ∀ n : ℕ, ((f (n + 1) - c * log (n + 1 : ℕ)) - (f n - c * log (n : ℕ))) =
      g (n + 1) - g n := fun _ => rfl
  simp_rw [hcast_g]
  linarith [htri, hemp_diff, hper_avg, hper_err, htrunc_close, h4]

set_option maxHeartbeats 800000 in
/-- Main Layer 2 theorem: under `TruncatedPrimeSummable f c` and `decreaseCount f X / X → 0`,
we have `0 ≤ c` and `∀ n > 0, f n = c * log n`. -/
theorem logarithmic_of_truncatedPrimeSummable {f : ℕ → ℝ} (hf : IsAdditive f)
    {c : ℝ} (hc : TruncatedPrimeSummable f c)
    (hdec : Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0)) :
    0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * log n := by
  classical
  let g : ℕ → ℝ := fun n => f n - c * log n
  let Δ : ℕ → ℝ := fun n => g (n + 1) - g n
  have hg_add : IsAdditive g := by
    intro a b ha hb hcop
    dsimp [g]
    rw [hf a b ha hb hcop, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  obtain ⟨Φ, hΦ_cont, hΦ_zero, hΦ_lim, hΦ_le⟩ := euler_product_cauchy hc
  have hcf : ∀ t : ℝ, Tendsto (fun X : ℝ =>
      (∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * Δ n : ℝ) * Complex.I)) / (X : ℂ))
      atTop (𝓝 (Φ t : ℂ)) :=
    fun t => empirical_charfun_tendsto hf hc hΦ_lim t
  have hcos_lim : ∀ t : ℝ, Tendsto (fun X : ℝ =>
      (∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * Δ n)) / X) atTop (𝓝 (Φ t)) := by
    intro t
    have hre := (Complex.continuous_re.tendsto (Φ t : ℂ)).comp (hcf t)
    simp only [Complex.ofReal_re] at hre
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    simp only [Function.comp_apply]
    rw [show (∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * Δ n : ℝ) * Complex.I)) / (X : ℂ) =
      ((X⁻¹ : ℝ) : ℂ) * ∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * Δ n : ℝ) * Complex.I) by
        push_cast; rw [div_eq_inv_mul]]
    rw [Complex.re_ofReal_mul, Complex.re_sum, ← div_eq_inv_mul]
    congr 1; apply sum_congr rfl; intro n _
    rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  have hsin_lim : ∀ t : ℝ, Tendsto (fun X : ℝ =>
      (∑ n ∈ Ioc 0 ⌊X⌋₊, Real.sin (t * Δ n)) / X) atTop (𝓝 0) := by
    intro t
    have him := (Complex.continuous_im.tendsto (Φ t : ℂ)).comp (hcf t)
    simp only [Complex.ofReal_im] at him
    refine him.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    simp only [Function.comp_apply]
    rw [show (∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * Δ n : ℝ) * Complex.I)) / (X : ℂ) =
      ((X⁻¹ : ℝ) : ℂ) * ∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp ((t * Δ n : ℝ) * Complex.I) by
        push_cast; rw [div_eq_inv_mul]]
    rw [Complex.im_ofReal_mul, Complex.im_sum, ← div_eq_inv_mul]
    congr 1; apply sum_congr rfl; intro n _
    rw [Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  -- Step 1: Via Laplace-sine integral + DCT, `(∑_{n ≤ X} Δ n / (1 + (Δ n)^2)) / X → 0`
  have hpsi_lim : Tendsto (fun X : ℝ =>
      (∑ n ∈ Ioc 0 ⌊X⌋₊, Δ n / (1 + (Δ n) ^ 2)) / X) atTop (𝓝 0) := by
    have hseq : ∀ (u : ℕ → ℝ), Tendsto u atTop atTop →
        Tendsto (fun k : ℕ => (∑ n ∈ Ioc 0 ⌊u k⌋₊, Δ n / (1 + (Δ n) ^ 2)) / u k) atTop (𝓝 0) := by
      intro u hu
      have hrewrite : ∀ᶠ k in atTop,
          (∑ n ∈ Ioc 0 ⌊u k⌋₊, Δ n / (1 + (Δ n) ^ 2)) / u k =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
            ((∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.sin (t * Δ n)) / u k) := by
        filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
        have hint_n : ∀ n ∈ Ioc 0 ⌊u k⌋₊,
            IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.sin (t * Δ n)) (Set.Ioi 0) := fun n _ => by
          refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
        have hcongr : (fun t : ℝ => Real.exp (-t) * ((∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.sin (t * Δ n)) / u k)) =
            fun t : ℝ => (u k)⁻¹ * ∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.exp (-t) * Real.sin (t * Δ n) := by
          ext t; rw [mul_div_assoc', mul_sum, div_eq_inv_mul]
        rw [hcongr, integral_const_mul, integral_finset_sum_on _ _ _ hint_n, ← div_eq_inv_mul]
        congr 1; apply sum_congr rfl; intro n _
        exact (integral_Ioi_exp_neg_mul_sin (Δ n)).symm
      have hdct : Tendsto (fun k : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
            ((∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.sin (t * Δ n)) / u k)) atTop
          (𝓝 (∫ _t in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun t : ℝ => Real.exp (-t))
          (fun k => by fun_prop) (integrableOn_exp_neg_Ioi 0) ?_ ?_
        · intro k
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
          by_cases hpos : 0 < u k
          · have havg : |(∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.sin (t * Δ n)) / u k| ≤ 1 := by
              rw [abs_div, abs_of_pos hpos, div_le_one hpos]
              calc |∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.sin (t * Δ n)|
                  ≤ ∑ n ∈ Ioc 0 ⌊u k⌋₊, |Real.sin (t * Δ n)| := abs_sum_le_sum_abs _ _
                _ ≤ ∑ _n ∈ Ioc 0 ⌊u k⌋₊, (1 : ℝ) := sum_le_sum fun n _ => Real.abs_sin_le_one _
                _ = (⌊u k⌋₊ : ℝ) := by simp
                _ ≤ u k := Nat.floor_le hpos.le
            exact mul_le_of_le_one_right (Real.exp_pos _).le havg
          · have hfl0 : ⌊u k⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
            simp [hfl0, (Real.exp_pos (-t)).le]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          simpa using ((hsin_lim t).comp hu).const_mul (Real.exp (-t))
      rw [integral_zero] at hdct
      exact hdct.congr' (hrewrite.mono fun _ h => h.symm)
    exact tendsto_of_seq_tendsto hseq
  -- Step 2: Via Laplace-cosine integral + DCT, for every `R > 0`,
  -- `(∑_{n ≤ X} (Δ n / R)^2 / (1 + (Δ n / R)^2)) / X → ∫_{Ioi 0} e^{-t} (1 - Φ(t/R)) dt`.
  have htight_lim : ∀ R : ℝ, 0 < R →
      Tendsto (fun X : ℝ =>
        (∑ n ∈ Ioc 0 ⌊X⌋₊, (1 - 1 / (1 + (Δ n / R) ^ 2))) / X) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Φ (t / R)))) := by
    intro R hR
    have hseq : ∀ (u : ℕ → ℝ), Tendsto u atTop atTop →
        Tendsto (fun k : ℕ =>
          (∑ n ∈ Ioc 0 ⌊u k⌋₊, (1 - 1 / (1 + (Δ n / R) ^ 2))) / u k) atTop
          (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Φ (t / R)))) := by
      intro u hu
      have hrewrite : ∀ᶠ k in atTop,
          (∑ n ∈ Ioc 0 ⌊u k⌋₊, (1 - 1 / (1 + (Δ n / R) ^ 2))) / u k =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
            (((⌊u k⌋₊ : ℝ) / u k) - (∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.cos ((t / R) * Δ n)) / u k) := by
        filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
        have hint_n : ∀ n ∈ Ioc 0 ⌊u k⌋₊,
            IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 - Real.cos ((t / R) * Δ n))) (Set.Ioi 0) :=
          fun n _ => by
          refine ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono' (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
          have h1 : |1 - Real.cos ((t / R) * Δ n)| ≤ 2 := by
            calc |1 - Real.cos ((t / R) * Δ n)| ≤ 1 + |Real.cos ((t / R) * Δ n)| := by
                  simpa using abs_sub (1 : ℝ) (Real.cos ((t / R) * Δ n))
              _ ≤ 1 + 1 := by linarith [Real.abs_cos_le_one ((t / R) * Δ n)]
              _ = 2 := by norm_num
          nlinarith [Real.exp_pos (-t)]
        have hcongr : (fun t : ℝ => Real.exp (-t) *
            (((⌊u k⌋₊ : ℝ) / u k) - (∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.cos ((t / R) * Δ n)) / u k)) =
            fun t : ℝ => (u k)⁻¹ * ∑ n ∈ Ioc 0 ⌊u k⌋₊,
              Real.exp (-t) * (1 - Real.cos ((t / R) * Δ n)) := by
          ext t
          simp only [mul_sub, mul_one, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero,
            nsmul_eq_mul, ← mul_sum]
          field_simp [hk.ne']
        rw [hcongr, integral_const_mul, integral_finset_sum_on _ _ _ hint_n, ← div_eq_inv_mul]
        congr 1; apply sum_congr rfl; intro n _
        have h1 : (fun t : ℝ => Real.exp (-t) * (1 - Real.cos ((t / R) * Δ n))) =
            fun t : ℝ => Real.exp (-t) - Real.exp (-t) * Real.cos (t * (Δ n / R)) := by
          ext t; ring_nf
        rw [h1, integral_sub (integrableOn_exp_neg_Ioi 0) (by
          refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))]
        rw [integral_Ioi_exp_neg_mul_cos (Δ n / R), integral_exp_neg_Ioi_zero]
      have hdct : Tendsto (fun k : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
            (((⌊u k⌋₊ : ℝ) / u k) - (∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.cos ((t / R) * Δ n)) / u k)) atTop
          (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Φ (t / R)))) := by
        refine tendsto_integral_of_dominated_convergence (fun t : ℝ => 2 * Real.exp (-t))
          (fun k => by fun_prop) ((integrableOn_exp_neg_Ioi 0).const_mul 2) ?_ ?_
        · intro k
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
          by_cases hpos : 0 < u k
          · have hfl : (⌊u k⌋₊ : ℝ) / u k ≤ 1 := (div_le_one hpos).2 (Nat.floor_le hpos.le)
            have havg : |(∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.cos ((t / R) * Δ n)) / u k| ≤ 1 := by
              rw [abs_div, abs_of_pos hpos, div_le_one hpos]
              calc |∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.cos ((t / R) * Δ n)|
                  ≤ ∑ n ∈ Ioc 0 ⌊u k⌋₊, |Real.cos ((t / R) * Δ n)| := abs_sum_le_sum_abs _ _
                _ ≤ ∑ _n ∈ Ioc 0 ⌊u k⌋₊, (1 : ℝ) := sum_le_sum fun n _ => Real.abs_cos_le_one _
                _ = (⌊u k⌋₊ : ℝ) := by simp
                _ ≤ u k := Nat.floor_le hpos.le
            have hsub_le : |((⌊u k⌋₊ : ℝ) / u k) - (∑ n ∈ Ioc 0 ⌊u k⌋₊, Real.cos ((t / R) * Δ n)) / u k| ≤ 2 := by
              calc |((⌊u k⌋₊ : ℝ) / u k) - _| ≤ |(⌊u k⌋₊ : ℝ) / u k| + |_| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (by rw [abs_of_nonneg (by positivity)]; exact hfl) havg
                _ = 2 := by norm_num
            nlinarith [Real.exp_pos (-t)]
          · have hfl0 : ⌊u k⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
            simp [hfl0]; positivity
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          have hfl_tend : Tendsto (fun k : ℕ => (⌊u k⌋₊ : ℝ) / u k) atTop (𝓝 1) :=
            tendsto_nat_floor_div_atTop.comp hu
          exact (hfl_tend.sub ((hcos_lim (t / R)).comp hu)).const_mul (Real.exp (-t))
      exact hdct.congr' (hrewrite.mono fun _ h => h.symm)
    exact tendsto_of_seq_tendsto hseq
  -- Step 3: Deduce that for every `ε > 0`, `(#{n ∈ Ioc 0 ⌊X⌋₊ | ε < |Δ n|} : ℝ) / X → 0`!
  have htail_zero : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun X : ℝ => (#{n ∈ Ioc 0 ⌊X⌋₊ | ε < |Δ n|} : ℝ) / X) atTop (𝓝 0) := by
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    -- Choose `R > ε` large so `2 * ∫_{Ioi 0} e^{-t} (1 - Φ(t/R)) dt < δ / 3`
    have hR_tend : Tendsto (fun R : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Φ (t / ((R + 1 : ℕ) : ℝ))))
        atTop (𝓝 0) := by
      have hdct : Tendsto (fun R : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Φ (t / ((R + 1 : ℕ) : ℝ))))
          atTop (𝓝 (∫ _t in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun t : ℝ => 2 * Real.exp (-t))
          (fun R => by fun_prop) ((integrableOn_exp_neg_Ioi 0).const_mul 2) ?_ ?_
        · intro R
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
          have hΦ1 : |Φ (t / ((R + 1 : ℕ) : ℝ))| ≤ 1 :=
            (hΦ_le _ 2 Nat.prime_two).trans (abs_hildebrandFactor_le_one g Nat.prime_two _)
          have h1 : |1 - Φ (t / ((R + 1 : ℕ) : ℝ))| ≤ 2 := by
            have hsub := abs_sub (1 : ℝ) (Φ (t / ((R + 1 : ℕ) : ℝ)))
            rw [abs_one] at hsub
            linarith
          nlinarith [Real.exp_pos (-t)]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          have ht0 : Tendsto (fun R : ℕ => t / ((R + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have := tendsto_const_div_atTop_nhds_zero_nat t
            exact this.comp (tendsto_add_atTop_nat 1)
          have hΦ0 : Tendsto (fun R : ℕ => 1 - Φ (t / ((R + 1 : ℕ) : ℝ))) atTop (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub (hΦ_zero ▸ hΦ_cont.continuousAt.tendsto.comp ht0)
          simpa using hΦ0.const_mul (Real.exp (-t))
      rwa [integral_zero] at hdct
    obtain ⟨R₀, hR₀⟩ := (hR_tend.eventually (eventually_lt_nhds (show 0 < δ / 8 by positivity))).exists_forall_of_atTop
    let R : ℝ := ((max R₀ ⌈ε⌉₊ + 1 : ℕ) : ℝ)
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_gt : ε < R := by
      dsimp [R]
      have h1 : ε ≤ (⌈ε⌉₊ : ℝ) := Nat.le_ceil ε
      have h2 : (⌈ε⌉₊ : ℝ) ≤ (max R₀ ⌈ε⌉₊ : ℕ) := by exact_mod_cast le_max_right R₀ ⌈ε⌉₊
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hint_small : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Φ (t / R)) < δ / 8 :=
      hR₀ (max R₀ ⌈ε⌉₊) (le_max_left _ _)
    -- Note that for `n ≥ N_c` with `f(n+1) ≥ f(n)`, `Δ n = f(n+1) - f(n) - c log(1 + 1/n) ≥ -|c| / n`!
    -- Choose `N_c` so `|c| / N_c < min (ε / 2) (δ * ε / (10 * (1 + R^2)))`
    let κ : ℝ := ε / (1 + R ^ 2)
    have hκ_pos : 0 < κ := by dsimp [κ]; positivity
    let N_c : ℕ := ⌈(|c| + 1) / min (ε / 2) (κ * δ / 24)⌉₊ + 1
    have hNc_pos : 0 < N_c := by omega
    have hsmall_c : ∀ n : ℕ, N_c ≤ n → |c * log (1 + 1 / (n : ℝ))| ≤ min (ε / 2) (κ * δ / 24) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog : 0 ≤ log (1 + 1 / (n : ℝ)) ∧ log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) :=
        ⟨log_nonneg (by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]),
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩
      rw [abs_mul, abs_of_nonneg hlog.1]
      have hdiv : (|c| + 1) / min (ε / 2) (κ * δ / 24) ≤ (n : ℝ) := by
        have h1 : (|c| + 1) / min (ε / 2) (κ * δ / 24) ≤ (⌈(|c| + 1) / min (ε / 2) (κ * δ / 24)⌉₊ : ℝ) :=
          Nat.le_ceil _
        have h2 : (⌈(|c| + 1) / min (ε / 2) (κ * δ / 24)⌉₊ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : ⌈(|c| + 1) / min (ε / 2) (κ * δ / 24)⌉₊ ≤ n)
        linarith
      have hmin_pos : 0 < min (ε / 2) (κ * δ / 24) := lt_min (by positivity) (by positivity)
      calc |c| * log (1 + 1 / (n : ℝ))
          ≤ (|c| + 1) * (1 / (n : ℝ)) := by nlinarith [abs_nonneg c]
        _ = (|c| + 1) / (n : ℝ) := by ring
        _ ≤ min (ε / 2) (κ * δ / 24) := by
            rw [div_le_iff₀ hn_pos]
            have := (div_le_iff₀ hmin_pos).1 hdiv
            linarith
    -- Collect `eventually` conditions as `X → ∞`:
    have hev1 := (htight_lim R hR_pos).eventually (eventually_lt_nhds (show _ < δ / 6 by linarith [hint_small]))
    have hev2 := hpsi_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < κ * δ / 24 by positivity))
    have hev3 := hdec.eventually (eventually_lt_nhds (show (0 : ℝ) < min (δ / 8) (κ * δ / 24) by positivity))
    have hev5 : ∀ᶠ X : ℝ in atTop, (N_c : ℝ) / X < min (δ / 8) (κ * δ / 24) :=
      (tendsto_id.const_div_atTop (N_c : ℝ)).eventually (eventually_lt_nhds (by positivity))
    obtain ⟨X₀, hX₀⟩ := ((((hev1.and hev2).and hev3).and hev5).and (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, hXpos⟩ := hX₀ X hX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    -- Partition `{n ∈ Ioc 0 ⌊X⌋₊ | ε < |Δ n|}` into:
    --  `S_hi = {n | R ≤ |Δ n|}`
    --  `S_neg = {n | Δ n < -ε}`
    --  `S_mid = {n | ε < Δ n ∧ Δ n < R}`
    let S_hi := (Ioc 0 ⌊X⌋₊).filter (fun n => R ≤ |Δ n|)
    let S_neg := (Ioc 0 ⌊X⌋₊).filter (fun n => Δ n < -ε)
    let S_mid := (Ioc 0 ⌊X⌋₊).filter (fun n => ε < Δ n ∧ Δ n < R)
    have hsub : (Ioc 0 ⌊X⌋₊).filter (fun n => ε < |Δ n|) ⊆ S_hi ∪ (S_neg ∪ S_mid) := by
      intro n hn
      obtain ⟨hnI, hgt⟩ := mem_filter.1 hn
      by_cases hRle : R ≤ |Δ n|
      · exact mem_union_left _ (mem_filter.2 ⟨hnI, hRle⟩)
      · push Not at hRle
        rcases lt_abs.1 hgt with hp | hm
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hnI, hp, lt_of_le_of_lt (le_abs_self _) hRle⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hnI, by linarith⟩))
    -- Bound `S_hi.card / X ≤ 2 * (∑ (1 - 1 / (1 + (Δ n / R)^2))) / X < δ / 3`
    have hS_hi : (S_hi.card : ℝ) / X < δ / 3 := by
      have hcard : (S_hi.card : ℝ) ≤ 2 * ∑ n ∈ Ioc 0 ⌊X⌋₊, (1 - 1 / (1 + (Δ n / R) ^ 2)) := by
        have hterm : ∀ n ∈ Ioc 0 ⌊X⌋₊,
            (if R ≤ |Δ n| then (1 : ℝ) else 0) ≤ 2 * (1 - 1 / (1 + (Δ n / R) ^ 2)) := by
          intro n _
          have hden : (0 : ℝ) < 1 + (Δ n / R) ^ 2 := by positivity
          have hnn : 0 ≤ 1 - 1 / (1 + (Δ n / R) ^ 2) := by
            rw [sub_nonneg, div_le_one hden]; linarith [sq_nonneg (Δ n / R)]
          split_ifs with hRle
          · have hsq : 1 ≤ (Δ n / R) ^ 2 := by
              rw [← sq_abs (Δ n / R), abs_div, abs_of_pos hR_pos]
              have hge1 : 1 ≤ |Δ n| / R := (one_le_div hR_pos).2 hRle
              exact (one_pow 2).symm.trans_le (pow_le_pow_left₀ zero_le_one hge1 2)
            have hle_half : 1 / (1 + (Δ n / R) ^ 2) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
            linarith
          · linarith
        calc (S_hi.card : ℝ) = ∑ n ∈ Ioc 0 ⌊X⌋₊, (if R ≤ |Δ n| then (1 : ℝ) else 0) := by
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, 2 * (1 - 1 / (1 + (Δ n / R) ^ 2)) := sum_le_sum hterm
          _ = 2 * ∑ n ∈ Ioc 0 ⌊X⌋₊, (1 - 1 / (1 + (Δ n / R) ^ 2)) := by rw [← mul_sum]
      calc (S_hi.card : ℝ) / X ≤ 2 * ((∑ n ∈ Ioc 0 ⌊X⌋₊, (1 - 1 / (1 + (Δ n / R) ^ 2))) / X) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcard hXpos.le
        _ < 2 * (δ / 6) := by linarith
        _ = δ / 3 := by ring
    -- Bound `S_neg.card / X < δ / 4` (every `n ∈ S_neg` has either `n < N_c` or `f(n+1) < f(n)`)
    have hS_neg : (S_neg.card : ℝ) / X < δ / 4 := by
      have hsub_neg : S_neg ⊆ Ioc 0 N_c ∪ (Ioc 0 ⌊X⌋₊).filter (fun n => f (n + 1) < f n) := by
        intro n hn
        obtain ⟨hnI, hlt⟩ := mem_filter.1 hn
        by_cases hnc : n < N_c
        · exact mem_union_left _ (mem_Ioc.2 ⟨(mem_Ioc.1 hnI).1, hnc.le⟩)
        · push Not at hnc
          refine mem_union_right _ (mem_filter.2 ⟨hnI, ?_⟩)
          by_contra hge
          push Not at hge
          have hn0 : 0 < n := (mem_Ioc.1 hnI).1
          have hlog_eq : log (n + 1 : ℕ) - log (n : ℕ) = log (1 + 1 / (n : ℝ)) := by
            rw [Nat.cast_add, Nat.cast_one, ← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp [show (n : ℝ) ≠ 0 by positivity]
          have hΔ_eq : Δ n = (f (n + 1) - f n) - c * log (1 + 1 / (n : ℝ)) := by
            dsimp [Δ, g]; rw [← hlog_eq]; ring
          have hc_le : |c * log (1 + 1 / (n : ℝ))| ≤ ε / 2 :=
            (hsmall_c n hnc).trans (min_le_left _ _)
          have h1 := (abs_le.1 hc_le).2
          linarith
      have hcard : (S_neg.card : ℝ) ≤ (N_c : ℝ) + (decreaseCount f X : ℝ) := by
        have h1 := (card_le_card hsub_neg).trans (card_union_le _ _)
        have h2 : (Ioc 0 N_c).card = N_c := by simp
        unfold decreaseCount
        exact_mod_cast h2 ▸ h1
      calc (S_neg.card : ℝ) / X ≤ (N_c : ℝ) / X + (decreaseCount f X : ℝ) / X := by
            rw [← add_div]; exact div_le_div_of_nonneg_right hcard hXpos.le
        _ < δ / 8 + δ / 8 := add_lt_add (lt_of_lt_of_le h5 (min_le_left _ _))
            (lt_of_lt_of_le h3 (min_le_left _ _))
        _ = δ / 4 := by ring
    -- Bound `S_mid.card / X < δ / 3` using `h2 : (∑ Δ n / (1 + (Δ n)^2)) / X < κ * δ / 24`!
    have hS_mid : (S_mid.card : ℝ) / X < δ / 3 := by
      have hterm_lo : ∀ n ∈ Ioc 0 ⌊X⌋₊,
          (if ε < Δ n ∧ Δ n < R then κ else 0) -
          (if n < N_c ∨ f (n + 1) < f n then (1 : ℝ) else κ * δ / 24) ≤
          Δ n / (1 + (Δ n) ^ 2) := by
        intro n hn
        have hden : (0 : ℝ) < 1 + (Δ n) ^ 2 := by positivity
        have hψ_bd : -(1 : ℝ) ≤ Δ n / (1 + (Δ n) ^ 2) := by
          rw [le_div_iff₀ hden]; nlinarith [sq_nonneg (Δ n + 1)]
        by_cases hmid : ε < Δ n ∧ Δ n < R
        · simp only [hmid, and_self, ite_true]
          have hκ_le : κ ≤ Δ n / (1 + (Δ n) ^ 2) := by
            dsimp [κ]
            exact div_le_div₀ (by linarith) hmid.1.le hden (by nlinarith [hmid.2, hε])
          have hnn : 0 ≤ (if n < N_c ∨ f (n + 1) < f n then (1 : ℝ) else κ * δ / 24) := by
            split_ifs <;> positivity
          linarith
        · simp only [hmid, ite_false, zero_sub]
          by_cases hbad : n < N_c ∨ f (n + 1) < f n
          · simp only [hbad, ite_true]; exact hψ_bd
          · simp only [hbad, ite_false]
            push Not at hbad
            have hn0 : 0 < n := (mem_Ioc.1 hn).1
            have hlog_eq : log (n + 1 : ℕ) - log (n : ℕ) = log (1 + 1 / (n : ℝ)) := by
              rw [Nat.cast_add, Nat.cast_one, ← Real.log_div (by positivity) (by positivity)]
              congr 1; field_simp [show (n : ℝ) ≠ 0 by positivity]
            have hΔ_eq : Δ n = (f (n + 1) - f n) - c * log (1 + 1 / (n : ℝ)) := by
              dsimp [Δ, g]; rw [← hlog_eq]; ring
            have hc_le : |c * log (1 + 1 / (n : ℝ))| ≤ κ * δ / 24 :=
              (hsmall_c n hbad.1).trans (min_le_right _ _)
            have hΔ_ge : -(κ * δ / 24) ≤ Δ n := by linarith [(abs_le.1 hc_le).2]
            rw [le_div_iff₀ hden]
            have hge1 : 1 ≤ 1 + (Δ n) ^ 2 := by linarith [sq_nonneg (Δ n)]
            nlinarith [show (0 : ℝ) ≤ κ * δ / 24 by positivity]
      have hsum_lo := sum_le_sum hterm_lo
      rw [sum_sub_distrib] at hsum_lo
      have hsum_mid : ∑ n ∈ Ioc 0 ⌊X⌋₊, (if ε < Δ n ∧ Δ n < R then κ else 0) = κ * (S_mid.card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hsum_err : ∑ n ∈ Ioc 0 ⌊X⌋₊, (if n < N_c ∨ f (n + 1) < f n then (1 : ℝ) else κ * δ / 24) ≤
          (N_c : ℝ) + (decreaseCount f X : ℝ) + X * (κ * δ / 24) := by
        have hle1 : ∀ n ∈ Ioc 0 ⌊X⌋₊,
            (if n < N_c ∨ f (n + 1) < f n then (1 : ℝ) else κ * δ / 24) ≤
            (if n < N_c then (1 : ℝ) else 0) + (if f (n + 1) < f n then (1 : ℝ) else 0) + κ * δ / 24 := by
          intro n _
          have hnn : 0 ≤ κ * δ / 24 := by positivity
          by_cases h1 : n < N_c <;> by_cases h2 : f (n + 1) < f n <;> simp [h1, h2] <;> linarith
        calc ∑ n ∈ Ioc 0 ⌊X⌋₊, (if n < N_c ∨ f (n + 1) < f n then (1 : ℝ) else κ * δ / 24)
            ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, ((if n < N_c then (1 : ℝ) else 0) +
                (if f (n + 1) < f n then (1 : ℝ) else 0) + κ * δ / 24) := sum_le_sum hle1
          _ = (((Ioc 0 ⌊X⌋₊).filter (fun n => n < N_c)).card : ℝ) +
                (decreaseCount f X : ℝ) + (⌊X⌋₊ : ℝ) * (κ * δ / 24) := by
              simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
                Nat.card_Ioc, Nat.sub_zero, decreaseCount]
          _ ≤ (N_c : ℝ) + (decreaseCount f X : ℝ) + X * (κ * δ / 24) := by
              have hsub_nc : (Ioc 0 ⌊X⌋₊).filter (fun n => n < N_c) ⊆ Ioc 0 N_c := fun n hn =>
                mem_Ioc.2 ⟨(mem_Ioc.1 (mem_filter.1 hn).1).1, (mem_filter.1 hn).2.le⟩
              have hc1 : (((Ioc 0 ⌊X⌋₊).filter (fun n => n < N_c)).card : ℝ) ≤ (N_c : ℝ) := by
                have := card_le_card hsub_nc
                simp only [Nat.card_Ioc, Nat.sub_zero] at this
                exact_mod_cast this
              have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
              have hnn : 0 ≤ κ * δ / 24 := by positivity
              nlinarith
      have hdiv_lo : κ * ((S_mid.card : ℝ) / X) ≤
          (N_c : ℝ) / X + (decreaseCount f X : ℝ) / X + κ * δ / 24 +
          (∑ n ∈ Ioc 0 ⌊X⌋₊, Δ n / (1 + (Δ n) ^ 2)) / X := by
        rw [show κ * ((S_mid.card : ℝ) / X) = (κ * (S_mid.card : ℝ)) / X by ring]
        have h1 : κ * (S_mid.card : ℝ) ≤
            (N_c : ℝ) + (decreaseCount f X : ℝ) + X * (κ * δ / 24) +
            ∑ n ∈ Ioc 0 ⌊X⌋₊, Δ n / (1 + (Δ n) ^ 2) := by
          linarith [hsum_lo, hsum_mid, hsum_err]
        calc (κ * (S_mid.card : ℝ)) / X
            ≤ ((N_c : ℝ) + (decreaseCount f X : ℝ) + X * (κ * δ / 24) +
                ∑ n ∈ Ioc 0 ⌊X⌋₊, Δ n / (1 + (Δ n) ^ 2)) / X :=
              div_le_div_of_nonneg_right h1 hXpos.le
          _ = (N_c : ℝ) / X + (decreaseCount f X : ℝ) / X + κ * δ / 24 +
                (∑ n ∈ Ioc 0 ⌊X⌋₊, Δ n / (1 + (Δ n) ^ 2)) / X := by
              field_simp [hXpos.ne']
      have hκ_lt : κ * ((S_mid.card : ℝ) / X) < κ * (δ / 3) := by
        have h5' : (N_c : ℝ) / X < κ * δ / 24 := lt_of_lt_of_le h5 (min_le_right _ _)
        have h3' : (decreaseCount f X : ℝ) / X < κ * δ / 24 := lt_of_lt_of_le h3 (min_le_right _ _)
        have hsum4 : κ * δ / 24 + κ * δ / 24 + κ * δ / 24 + κ * δ / 24 < κ * (δ / 3) := by
          nlinarith [hκ_pos, hδ]
        linarith only [hdiv_lo, h2, h5', h3', hsum4]
      exact lt_of_mul_lt_mul_left hκ_lt hκ_pos.le
    -- Combine `S_hi`, `S_neg`, `S_mid`!
    have hcard_all : ((#{n ∈ Ioc 0 ⌊X⌋₊ | ε < |Δ n|} : ℕ) : ℝ) ≤
        (S_hi.card : ℝ) + (S_neg.card : ℝ) + (S_mid.card : ℝ) := by
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_union_le S_neg S_mid
      have hnat : (#{n ∈ Ioc 0 ⌊X⌋₊ | ε < |Δ n|}) ≤ S_hi.card + (S_neg.card + S_mid.card) :=
        h1.trans (Nat.add_le_add_left h2 _)
      have hR : ((#{n ∈ Ioc 0 ⌊X⌋₊ | ε < |Δ n|} : ℕ) : ℝ) ≤
          (S_hi.card : ℝ) + ((S_neg.card : ℝ) + (S_mid.card : ℝ)) := by exact_mod_cast hnat
      linarith
    calc ((#{n ∈ Ioc 0 ⌊X⌋₊ | ε < |Δ n|} : ℕ) : ℝ) / X
        ≤ (S_hi.card : ℝ) / X + (S_neg.card : ℝ) / X + (S_mid.card : ℝ) / X := by
          rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right hcard_all hXpos.le
      _ < δ / 3 + δ / 4 + δ / 3 := by linarith [hS_hi, hS_neg, hS_mid]
      _ < δ := by linarith
  -- Step 4: `htail_zero` implies `Φ t = 1` for all `t : ℝ`!
  have hΦ_eq_one : ∀ t : ℝ, Φ t = 1 := by
    intro t
    have hcos_one : Tendsto (fun X : ℝ => (∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * Δ n)) / X) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min 1 (ε / (4 * (|t| + 1)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
      have hev1 := (htail_zero δ hδ_pos).eventually (eventually_lt_nhds (show 0 < ε / 4 by positivity))
      have hev2 := (tendsto_id.const_div_atTop (1 : ℝ)).eventually (eventually_lt_nhds (show 0 < ε / 4 by positivity))
      obtain ⟨X₀, hX₀⟩ := ((hev1.and hev2).and (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
      refine ⟨X₀, fun X hX => ?_⟩
      obtain ⟨⟨h1, h2⟩, hXpos⟩ := hX₀ X hX
      rw [Real.dist_eq]
      have hfl : |((⌊X⌋₊ : ℝ) / X) - 1| ≤ 1 / X := by
        have hfl1 := Nat.floor_le hXpos.le
        have hfl2 := Nat.lt_floor_add_one X
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, show -(1 / X) + 1 = (X - 1) / X by field_simp [hXpos.ne']; ring]
          exact div_le_div_of_nonneg_right (by linarith) hXpos.le
        · rw [sub_le_iff_le_add]
          calc (⌊X⌋₊ : ℝ) / X ≤ X / X := div_le_div_of_nonneg_right hfl1 hXpos.le
            _ = 1 := div_self hXpos.ne'
            _ ≤ 1 / X + 1 := by linarith [show (0 : ℝ) < 1 / X by positivity]
      have hdiff : |(∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * Δ n)) / X - (⌊X⌋₊ : ℝ) / X| ≤
          2 * ((#{n ∈ Ioc 0 ⌊X⌋₊ | δ < |Δ n|} : ℕ) : ℝ) / X + |t| * δ := by
        have heq : (∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * Δ n)) / X - (⌊X⌋₊ : ℝ) / X =
            (∑ n ∈ Ioc 0 ⌊X⌋₊, (Real.cos (t * Δ n) - 1)) / X := by
          rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one, sub_div]
        rw [heq, abs_div, abs_of_pos hXpos]
        have hterm : ∀ n ∈ Ioc 0 ⌊X⌋₊,
            |Real.cos (t * Δ n) - 1| ≤ (if δ < |Δ n| then (2 : ℝ) else 0) + |t| * δ := by
          intro n _
          by_cases hgt : δ < |Δ n|
          · simp only [hgt, ite_true]
            have h1 : |Real.cos (t * Δ n) - 1| ≤ 2 := by
              have hsub := abs_sub (Real.cos (t * Δ n)) (1 : ℝ)
              rw [abs_one] at hsub
              linarith [Real.abs_cos_le_one (t * Δ n)]
            linarith [mul_nonneg (abs_nonneg t) hδ_pos.le]
          · simp only [hgt, ite_false, zero_add]
            push Not at hgt
            have hlip : |Real.cos (t * Δ n) - 1| ≤ |t * Δ n| := by
              have h1 : |Real.cos (t * Δ n) - Real.cos 0| ≤ |t * Δ n - 0| := by
                have := Real.lipschitzWith_cos.dist_le_mul (t * Δ n) 0
                simpa [Real.dist_eq] using this
              simpa using h1
            calc |Real.cos (t * Δ n) - 1| ≤ |t * Δ n| := hlip
              _ = |t| * |Δ n| := abs_mul _ _
              _ ≤ |t| * δ := mul_le_mul_of_nonneg_left hgt (abs_nonneg t)
        calc |∑ n ∈ Ioc 0 ⌊X⌋₊, (Real.cos (t * Δ n) - 1)| / X
            ≤ (∑ n ∈ Ioc 0 ⌊X⌋₊, |Real.cos (t * Δ n) - 1|) / X :=
              div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hXpos.le
          _ ≤ (∑ n ∈ Ioc 0 ⌊X⌋₊, ((if δ < |Δ n| then (2 : ℝ) else 0) + |t| * δ)) / X :=
              div_le_div_of_nonneg_right (sum_le_sum hterm) hXpos.le
          _ = 2 * ((#{n ∈ Ioc 0 ⌊X⌋₊ | δ < |Δ n|} : ℕ) : ℝ) / X + ((⌊X⌋₊ : ℝ) / X) * (|t| * δ) := by
              rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, Nat.sub_zero,
                nsmul_eq_mul, nsmul_eq_mul, add_div]
              ring
          _ ≤ 2 * ((#{n ∈ Ioc 0 ⌊X⌋₊ | δ < |Δ n|} : ℕ) : ℝ) / X + 1 * (|t| * δ) := by
              have hfl1 : (⌊X⌋₊ : ℝ) / X ≤ 1 := (div_le_one hXpos).2 (Nat.floor_le hXpos.le)
              have hnn : 0 ≤ |t| * δ := mul_nonneg (abs_nonneg t) hδ_pos.le
              nlinarith
          _ = 2 * ((#{n ∈ Ioc 0 ⌊X⌋₊ | δ < |Δ n|} : ℕ) : ℝ) / X + |t| * δ := by ring
      have htδ : |t| * δ ≤ ε / 4 := by
        have h1 : δ ≤ ε / (4 * (|t| + 1)) := min_le_right _ _
        calc |t| * δ ≤ (|t| + 1) * (ε / (4 * (|t| + 1))) :=
              mul_le_mul (by linarith) h1 hδ_pos.le (by positivity)
          _ = ε / 4 := by field_simp [show |t| + 1 ≠ 0 by positivity]
      calc |(∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * Δ n)) / X - 1|
          ≤ |(∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * Δ n)) / X - (⌊X⌋₊ : ℝ) / X| + |((⌊X⌋₊ : ℝ) / X) - 1| := by
            simpa only [sub_add_sub_cancel] using abs_add_le
              ((∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * Δ n)) / X - (⌊X⌋₊ : ℝ) / X) (((⌊X⌋₊ : ℝ) / X) - 1)
        _ ≤ 2 * ((#{n ∈ Ioc 0 ⌊X⌋₊ | δ < |Δ n|} : ℕ) : ℝ) / X + |t| * δ + 1 / X := by linarith
        _ < 2 * (ε / 4) + ε / 4 + ε / 4 := by
            have h1' : 2 * ((#{n ∈ Ioc 0 ⌊X⌋₊ | δ < |Δ n|} : ℕ) : ℝ) / X < 2 * (ε / 4) := by
              rw [mul_div_assoc]; linarith
            have h2' : 1 / X < ε / 4 := h2
            linarith [h1', htδ, h2']
        _ = ε := by ring
    exact tendsto_nhds_unique (hcos_lim t) hcos_one
  -- Step 5: `Φ t = 1` for all `t` forces `hildebrandFactor g p t = 1` for every prime `p` and all `t`,
  -- hence `g (p^(m+1)) = 0` for all `p, m`, hence `g n = 0` for all `n > 0`!
  have hfactor_one : ∀ p : ℕ, p.Prime → ∀ t : ℝ, hildebrandFactor g p t = 1 := by
    intro p hp
    have habs1 : ∀ t : ℝ, |hildebrandFactor g p t| = 1 := fun t => by
      have hlo : 1 ≤ |hildebrandFactor g p t| := by
        simpa [hΦ_eq_one t] using hΦ_le t p hp
      exact le_antisymm (abs_hildebrandFactor_le_one g hp t) hlo
    -- Continuous function `ℝ → ℝ` with `|φ(t)| = 1` everywhere and `φ(0) = 1` must be identically `1`!
    intro t
    by_contra hne
    have hneg : hildebrandFactor g p t = -1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 (habs1 t) with hpos | hneg
      · exact absurd hpos hne
      · exact hneg
    have hcont := continuous_hildebrandFactor g hp
    have hivt : (0 : ℝ) ∈ Set.range (hildebrandFactor g p) := by
      have hconn : IsPreconnected (Set.range (hildebrandFactor g p)) := by
        simpa [Set.image_univ] using isPreconnected_univ.image (hildebrandFactor g p) hcont.continuousOn
      have h0mem : (1 : ℝ) ∈ Set.range (hildebrandFactor g p) := ⟨0, hildebrandFactor_zero g hp⟩
      have htmem : (-1 : ℝ) ∈ Set.range (hildebrandFactor g p) := ⟨t, hneg⟩
      exact hconn.Icc_subset htmem h0mem ⟨by norm_num, by norm_num⟩
    obtain ⟨s, hs⟩ := hivt
    have := habs1 s
    rw [hs, abs_zero] at this
    norm_num at this
  have hg_zero : ∀ n : ℕ, 0 < n → g n = 0 := by
    intro n hn
    rw [additive_eq_sum_primeFactors_pow hg_add hn]
    apply sum_eq_zero
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_prime hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm]
    exact eq_zero_of_hildebrandFactor_eq_one g hp_prime (hfactor_one p hp_prime) m
  have hf_eq : ∀ n : ℕ, 0 < n → f n = c * log n := fun n hn => by
    have := hg_zero n hn; dsimp [g] at this; linarith
  refine ⟨?_, hf_eq⟩
  -- Finally, `0 ≤ c` from `decreaseCount f X / X → 0`
  by_contra hneg
  have hc_lt : c < 0 := lt_of_not_ge hneg
  have hall_dec : ∀ n : ℕ, 0 < n → f (n + 1) < f n := fun n hn => by
    rw [hf_eq (n + 1) (by omega), hf_eq n hn]
    exact mul_lt_mul_of_neg_left
      (log_lt_log (by exact_mod_cast hn) (by exact_mod_cast Nat.lt_succ_self n)) hc_lt
  have hcount : ∀ X : ℝ, decreaseCount f X = ⌊X⌋₊ := fun X => by
    unfold decreaseCount
    rw [filter_eq_self.2 fun n hn => hall_dec n (mem_Ioc.1 hn).1]
    simp
  obtain ⟨X, hX2, hsmall⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (hdec.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  rw [hcount X] at hsmall
  have h1 := (div_lt_iff₀ (by linarith : 0 < X)).1 hsmall
  linarith [Nat.lt_floor_add_one X]

end

end Erdos1122
