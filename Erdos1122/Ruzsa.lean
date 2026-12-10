module

public import Erdos1122.HalaszTheorem
public import Erdos1122.SmallSieve

/-!
# Unconditional Ruzsa Variance Lower Bound for Strongly Additive Functions

We prove Ruzsa's variance lower bound (`ruzsa_variance_lower_stronglyAdditive`): there exists an
absolute constant `C_R > 0` such that for every strongly additive function `z : ℕ → ℝ`, every
`X ≥ 2`, and every shift `a : ℝ`, there exists `λ : ℝ` with
`λ ^ 2 + ∑_{p ≤ X} (z p - λ * log p) ^ 2 / p ≤ C_R * (X⁻¹ * ∑_{n ≤ X} (z n - a) ^ 2)`.

## Proof Architecture (Elementary, Zero PNT, Zero Esseen)
1. **Cosine triangle inequality & bounded-interval Hyers–Ulam stability** on `[0, T]`.
2. **Smooth Euler-product lower bound** on `∑_{p ≤ X} (1 - cos (α * log p)) / p` via
   `|F_X(σ + i α)| ≤ e^{50} |ζ(σ + i α)|` and the 5-line integral comparison for `|ζ(σ + i α)|`.
3. **Multiplicative Halász (`halasz_multiplicative_exists_shift`)** on `g_t(n) = exp (I * t * z n)`
   for `t ∈ [0, 1 / (4 σ)]`, producing an `O(1 / log X)`-additive shift `u(t) ∈ [-U, U]`.
4. **Hyers–Ulam linearization** `|u(t) - λ t| ≤ 3 K / log X` + `t`-averaging over `[0, T]` to obtain
   the truncated prime bound `λ^2 + ∑_{p ≤ X} min((z p - λ log p)^2, 16 V) / p ≤ C V`.
5. **Untruncation via `erdos_ruzsa_small_sieve` (`SmallSieve.lean`) + `turan_kubilius_stronglyAdditive`
   (`Moments.lean`)**, upgrading the truncated prime sum to the full untruncated Ruzsa lower bound.
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Real MeasureTheory Filter

namespace Erdos1122

noncomputable section

/-! ### Section 1: Elementary Cosine Inequalities and Bounded-Interval Hyers–Ulam Stability -/

lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h1 : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have hcos := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have h2 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have h3 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rwa [sq_abs, sq_abs] at this
  linarith [show 2 * (θ / 2) ^ 2 = θ ^ 2 / 2 by ring]

lemma one_sub_cos_add_le (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have hsin : ∀ x : ℝ, 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := fun x => by
    have hcos := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  rw [hsin (a + b), hsin a, hsin b]
  have hadd : Real.sin ((a + b) / 2) =
      Real.sin (a / 2) * Real.cos (b / 2) + Real.cos (a / 2) * Real.sin (b / 2) := by
    rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  have habs : |Real.sin ((a + b) / 2)| ≤ |Real.sin (a / 2)| + |Real.sin (b / 2)| := by
    rw [hadd]
    calc |Real.sin (a / 2) * Real.cos (b / 2) + Real.cos (a / 2) * Real.sin (b / 2)|
        ≤ |Real.sin (a / 2) * Real.cos (b / 2)| + |Real.cos (a / 2) * Real.sin (b / 2)| := abs_add_le _ _
      _ = |Real.sin (a / 2)| * |Real.cos (b / 2)| + |Real.cos (a / 2)| * |Real.sin (b / 2)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (a / 2)| * 1 + 1 * |Real.sin (b / 2)| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = |Real.sin (a / 2)| + |Real.sin (b / 2)| := by ring
  have hsq : (Real.sin ((a + b) / 2)) ^ 2 ≤ 2 * (Real.sin (a / 2)) ^ 2 + 2 * (Real.sin (b / 2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at h1
    nlinarith [sq_nonneg (|Real.sin (a / 2)| - |Real.sin (b / 2)|), sq_abs (Real.sin (a / 2)), sq_abs (Real.sin (b / 2))]
  linarith

/-- Lower bound for the `t`-average of `1 - cos (t * v)` over `[0, T]`:
`(1 / T) * ∫ t in (0 : ℝ)..T, (1 - cos (t * v)) ≥ (1 / 10) * min ((T * v) ^ 2) 1`. -/
lemma avg_one_sub_cos_ge {T : ℝ} (hT : 0 < T) (v : ℝ) :
    (1 / 10 : ℝ) * min ((T * v) ^ 2) 1 ≤ (1 / T) * ∫ t in (0 : ℝ)..T, (1 - Real.cos (t * v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  have htv_ne : T * v ≠ 0 := mul_ne_zero hT.ne' hv
  -- Compute `∫ t in 0..T, (1 - cos (t * v)) = T - sin (T * v) / v`
  have hint : ∫ t in (0 : ℝ)..T, (1 - Real.cos (t * v)) = T - Real.sin (T * v) / v := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => x - Real.sin (x * v) / v) (1 - Real.cos (t * v)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x * v) v t := by simpa using (hasDerivAt_id t).mul_const v
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (x * v)) (Real.cos (t * v) * v) t :=
        h1.sin
      have h3 : HasDerivAt (fun x : ℝ => Real.sin (x * v) / v) (Real.cos (t * v) * v / v) t :=
        h2.div_const v
      have h4 : HasDerivAt (fun x : ℝ => x - Real.sin (x * v) / v) (1 - Real.cos (t * v) * v / v) t :=
        (hasDerivAt_id t).sub h3
      have hval : 1 - Real.cos (t * v) * v / v = 1 - Real.cos (t * v) := by field_simp [hv]
      rwa [hval] at h4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t => 1 - Real.cos (t * v)).intervalIntegrable 0 T)]
    simp
  have havg : (1 / T) * ∫ t in (0 : ℝ)..T, (1 - Real.cos (t * v)) = 1 - Real.sin (T * v) / (T * v) := by
    rw [hint]; field_simp [hT.ne', hv]
  -- Case split on `|T * v| ≤ 2` vs `|T * v| > 2`
  by_cases hle2 : |T * v| ≤ 2
  · have hcos_lb : ∀ x : ℝ, |x| ≤ 2 → x ^ 2 / 3 ≤ 1 - Real.cos x := by
      intro x hx
      have hsin_lb : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (5 / 6 : ℝ) * y ≤ Real.sin y := by
        intro y hy0 hy1
        let q : ℝ → ℝ := fun u => Real.sin u - u + u ^ 3 / 6
        have hderiv : ∀ u : ℝ, HasDerivAt q (Real.cos u - 1 + u ^ 2 / 2) u := fun u => by
          have h1 : HasDerivAt (fun x : ℝ => Real.sin x - x) (Real.cos u - 1) u :=
            (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
          have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6) u :=
            (hasDerivAt_pow 3 u).div_const 6
          have h3 := h1.add h2
          have hv3 : Real.cos u - 1 + ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 = Real.cos u - 1 + u ^ 2 / 2 := by
            norm_num; ring
          rwa [hv3] at h3
        have hmono : MonotoneOn q (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
            (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
            (fun u _ => by rw [(hderiv u).deriv]; linarith [one_sub_cos_le_half_sq u])
        have hq := hmono (Set.mem_Icc.2 ⟨le_rfl, zero_le_one⟩) (Set.mem_Icc.2 ⟨hy0, hy1⟩) hy0
        have hq0 : q 0 = 0 := by simp [q]
        rw [hq0] at hq
        dsimp [q] at hq
        have hy3 : y ^ 3 ≤ y := by nlinarith [sq_nonneg y]
        linarith
      have h1 : 1 - Real.cos x = 2 * (Real.sin (|x| / 2)) ^ 2 := by
        rw [← Real.cos_abs x]
        have hcos := Real.cos_two_mul (|x| / 2)
        rw [show 2 * (|x| / 2) = |x| by ring] at hcos
        have hsq := Real.sin_sq_add_cos_sq (|x| / 2)
        linarith
      rw [h1]
      have h2 := hsin_lb (|x| / 2) (by positivity) (by linarith)
      have h3 : ((5 / 6 : ℝ) * (|x| / 2)) ^ 2 ≤ (Real.sin (|x| / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      have h4 : (|x|) ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have hmono_int : ∫ t in (0 : ℝ)..T, (t * v) ^ 2 / 3 ≤ ∫ t in (0 : ℝ)..T, (1 - Real.cos (t * v)) := by
      refine intervalIntegral.integral_mono_on hT.le
        ((by fun_prop : Continuous fun t => (t * v) ^ 2 / 3).intervalIntegrable 0 T)
        ((by fun_prop : Continuous fun t => 1 - Real.cos (t * v)).intervalIntegrable 0 T) fun t ht => ?_
      refine hcos_lb (t * v) ?_
      rw [abs_mul, abs_of_nonneg ht.1]
      have htv_le : T * |v| ≤ 2 := by rwa [abs_mul, abs_of_pos hT] at hle2
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg v)).trans htv_le
    have heval_sq : ∫ t in (0 : ℝ)..T, (t * v) ^ 2 / 3 = T ^ 3 * v ^ 2 / 9 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun x : ℝ => x ^ 3 * v ^ 2 / 9) ((t * v) ^ 2 / 3) t := fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 3 * v ^ 2 / 9) ((((3 : ℕ) : ℝ) * t ^ (3 - 1)) * v ^ 2 / 9) t :=
          ((hasDerivAt_pow 3 t).mul_const (v ^ 2)).div_const 9
        have hv1 : (((3 : ℕ) : ℝ) * t ^ (3 - 1)) * v ^ 2 / 9 = (t * v) ^ 2 / 3 := by norm_num; ring
        rwa [hv1] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t => (t * v) ^ 2 / 3).intervalIntegrable 0 T)]
      ring
    rw [heval_sq] at hmono_int
    have hdiv := mul_le_mul_of_nonneg_left hmono_int (by positivity : (0 : ℝ) ≤ 1 / T)
    have hsimp : (1 / T) * (T ^ 3 * v ^ 2 / 9) = (T * v) ^ 2 / 9 := by field_simp [hT.ne']
    rw [hsimp] at hdiv
    have hmin : min ((T * v) ^ 2) 1 ≤ (T * v) ^ 2 := min_le_left _ _
    have hnn : 0 ≤ min ((T * v) ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    linarith
  · push Not at hle2
    rw [havg]
    have hsin_bd : Real.sin (T * v) / (T * v) ≤ 1 / 2 := by
      calc Real.sin (T * v) / (T * v)
          ≤ |Real.sin (T * v) / (T * v)| := le_abs_self _
        _ = |Real.sin (T * v)| / |T * v| := abs_div _ _
        _ ≤ 1 / |T * v| := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hle2.le
    have hmin : min ((T * v) ^ 2) 1 ≤ 1 := min_le_right _ _
    linarith

/-- 10-line Hyers–Ulam stability on a bounded interval `[0, T]`:
if `u 0 = 0`, `|u t| ≤ U` on `[0, T]`, and `|u (x + y) - u x - u y| ≤ ε` whenever `0 ≤ x, 0 ≤ y, x + y ≤ T`,
then with `λ = u T / T`, `|u t - λ * t| ≤ 3 * ε` for all `t ∈ [0, T]`. -/
theorem hyers_ulam_Icc {T U ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (u : ℝ → ℝ) (hu0 : u 0 = 0)
    (hu_bd : ∀ t ∈ Set.Icc 0 T, |u t| ≤ U)
    (hu_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ T → |u (x + y) - u x - u y| ≤ ε) :
    ∀ t ∈ Set.Icc 0 T, |u t - (u T / T) * t| ≤ 3 * ε := by
  set lam : ℝ := u T / T
  let e : ℝ → ℝ := fun t => u t - lam * t
  have he0 : e 0 = 0 := by simp [e, hu0]
  have heT : e T = 0 := by dsimp [e, lam]; field_simp [hT.ne']; ring
  have he_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ T → |e (x + y) - e x - e y| ≤ ε := by
    intro x y hx hy hxy
    have heq : e (x + y) - e x - e y = u (x + y) - u x - u y := by dsimp [e]; ring
    rw [heq]; exact hu_add x y hx hy hxy
  -- Let `M := sSup { |e t| | t ∈ [0, T] }` (bounded above by `2 * U`)
  have hbd_above : BddAbove ((fun t => |e t|) '' Set.Icc 0 T) := by
    refine ⟨2 * U, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hlam : |lam| * T ≤ U := by
      dsimp [lam]; rw [abs_div, abs_of_pos hT, div_mul_cancel₀ _ hT.ne']
      exact hu_bd T ⟨hT.le, le_rfl⟩
    have hlt : |lam * t| ≤ U := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hlam
    calc |u t - lam * t| ≤ |u t| + |lam * t| := abs_sub _ _
      _ ≤ U + U := add_le_add (hu_bd t ht) hlt
      _ = 2 * U := by ring
  set M : ℝ := sSup ((fun t => |e t|) '' Set.Icc 0 T)
  have he_le_M : ∀ t ∈ Set.Icc 0 T, |e t| ≤ M := fun t ht =>
    le_csSup hbd_above ⟨t, ht, rfl⟩
  have hstep : ∀ t ∈ Set.Icc 0 T, |e t| ≤ (M + 3 * ε) / 2 := by
    intro t ht
    by_cases hhalf : t ≤ T / 2
    · have h2t : 2 * t ≤ T := by linarith
      have h1 := he_add t t ht.1 ht.1 (by linarith)
      rw [show t + t = 2 * t by ring] at h1
      have h2 : 2 * |e t| ≤ |e (2 * t)| + ε := by
        have htri : |2 * e t| - |e (2 * t)| ≤ |e (2 * t) - 2 * e t| := by
          have := abs_sub_abs_le_abs_sub (2 * e t) (e (2 * t))
          rwa [abs_sub_comm (2 * e t) (e (2 * t))] at this
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        have hrew : e (2 * t) - 2 * e t = e (2 * t) - e t - e t := by ring
        rw [hrew] at htri; linarith
      have h3 : |e (2 * t)| ≤ M := he_le_M (2 * t) ⟨by linarith [ht.1], h2t⟩
      linarith
    · push Not at hhalf
      set s : ℝ := T - t
      have hs0 : 0 ≤ s := by dsimp [s]; linarith [ht.2]
      have hs_half : s ≤ T / 2 := by dsimp [s]; linarith
      -- First bound `2 * |e s| ≤ M + ε`
      have h2s : 2 * |e s| ≤ M + ε := by
        have h1 := he_add s s hs0 hs0 (by linarith)
        rw [show s + s = 2 * s by ring] at h1
        have htri : |2 * e s| - |e (2 * s)| ≤ |e (2 * s) - 2 * e s| := by
          have := abs_sub_abs_le_abs_sub (2 * e s) (e (2 * s))
          rwa [abs_sub_comm (2 * e s) (e (2 * s))] at this
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        have hrew : e (2 * s) - 2 * e s = e (2 * s) - e s - e s := by ring
        rw [hrew] at htri
        have h3 : |e (2 * s)| ≤ M := he_le_M (2 * s) ⟨by linarith, by linarith⟩
        linarith
      -- Second relate `|e t|` to `|e s|` via `t + s = T` and `e T = 0`
      have hts := he_add t s ht.1 hs0 (by dsimp [s]; linarith)
      rw [show t + s = T by dsimp [s]; ring, heT, zero_sub] at hts
      have hts' : |e t| ≤ |e s| + ε := by
        have := abs_sub_abs_le_abs_sub (e t) (-e s)
        rw [abs_neg, sub_neg_eq_add] at this
        have hneg : |-e t - e s| = |e t + e s| := by
          rw [show -e t - e s = -(e t + e s) by ring, abs_neg]
        linarith
      linarith
  have hM_le : M ≤ (M + 3 * ε) / 2 := by
    refine csSup_le ⟨|e 0|, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hstep t ht
  intro t ht
  exact (he_le_M t ht).trans (by linarith)

/-! ### Section 2: Elementary Upper Bound on `|ζ(σ + i α)|` and Lower Bound on `∑_{p ≤ X} (1 - cos (α log p)) / p` -/

/-- 10-line elementary upper bound on `|ζ(σ + i α)|` for `σ ∈ (1, 2]` and `α ≠ 0`
by comparing `n^{-s}` with `∫_n^{n+1} x^{-s} dx`. -/
lemma zeta_norm_le {σ α : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hα : α ≠ 0) :
    ‖∑' n : ℕ, if 0 < n then ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (α : ℂ)))⁻¹ else 0‖ ≤
      1 / |α| + 6 + 2 * |α| := by
  set s : ℂ := (σ : ℂ) + Complex.I * (α : ℂ)
  have hσ_pos : 0 < σ := by linarith
  have hs_sub_ne : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp [s] at this; exact hα this
  -- Helper: `HasDerivAt` for `y : ℝ ↦ (y : ℂ) ^ w` at `y > 0` via `exp (w * log y)` (zero branch cuts!)
  have hderiv_rpow_c : ∀ (w : ℂ) (x : ℝ), 0 < x →
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ w) (w * ((x : ℂ) ^ (w - 1))) x := by
    intro w x hx
    have hlog : HasDerivAt (fun y : ℝ => ((log y : ℝ) : ℂ)) (((x⁻¹ : ℝ) : ℂ)) x :=
      (Real.hasDerivAt_log hx.ne').ofReal_comp
    have hmul : HasDerivAt (fun y : ℝ => ((log y : ℝ) : ℂ) * w) (((x⁻¹ : ℝ) : ℂ) * w) x :=
      hlog.mul_const w
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (((log y : ℝ) : ℂ) * w))
        (Complex.exp (((log x : ℝ) : ℂ) * w) * (((x⁻¹ : ℝ) : ℂ) * w)) x :=
      hmul.cexp
    have hEq : (fun y : ℝ => (y : ℂ) ^ w) =ᶠ[𝓝 x] fun y : ℝ => Complex.exp (((log y : ℝ) : ℂ) * w) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hy.ne'), ← Complex.ofReal_log hy.le]
    have hval : Complex.exp (((log x : ℝ) : ℂ) * w) * (((x⁻¹ : ℝ) : ℂ) * w) = w * ((x : ℂ) ^ (w - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'), ← Complex.ofReal_log hx.le,
        mul_sub, mul_one, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hx, Complex.ofReal_inv]
      ring
    exact (hexp.congr_of_eventuallyEq hEq).congr_deriv hval
  -- For each `n ≥ 1`, compare `n^{-s}` with `∫ x in n..(n+1), x^{-s} = (n^{1-s} - (n+1)^{1-s}) / (s - 1)`
  have hterm_diff : ∀ n : ℕ, 0 < n →
      ‖((n : ℂ) ^ s)⁻¹ -
        (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))‖ ≤
      ‖s‖ / (n : ℝ) ^ (σ + 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hcont_fn : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      intro x hx
      have hx_pos : 0 < x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx; linarith [hx.1]
      exact (hderiv_rpow_c (-s) x hx_pos).continuousAt.continuousWithinAt
    have hftc : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((x : ℂ) ^ (-s)) =
        ((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
      have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivAt (fun y : ℝ => -((y : ℂ) ^ (1 - s)) / (s - 1)) ((x : ℂ) ^ (-s)) x := by
        intro x hx
        have hx_pos : 0 < x := by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx; linarith [hx.1]
        have h1 := ((hderiv_rpow_c (1 - s) x hx_pos).neg).div_const (s - 1)
        refine h1.congr_deriv ?_
        rw [show (1 - s) - 1 = -s by ring]
        field_simp [hs_sub_ne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_fn.intervalIntegrable]
      push_cast; ring
    have hconst : ((n : ℂ) ^ s)⁻¹ = ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n : ℂ) ^ (-s)) := by
      rw [intervalIntegral.integral_const, Complex.cpow_neg]
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub, one_smul]
    rw [hconst, ← hftc, ← intervalIntegral.integral_sub intervalIntegrable_const hcont_fn.intervalIntegrable]
    -- Bound `‖n^{-s} - x^{-s}‖ ≤ ‖s‖ / n^{σ + 1}` for `x ∈ [n, n + 1]` by MVT!
    have hpt : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        ‖(n : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ / (n : ℝ) ^ (σ + 1) := by
      intro x hx
      have hderiv_g : ∀ y ∈ Set.Icc (n : ℝ) x,
          HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ (-s)) (-s * ((y : ℂ) ^ (-s - 1))) (Set.Icc (n : ℝ) x) y := fun y hy =>
        (hderiv_rpow_c (-s) y (lt_of_lt_of_le hn_pos hy.1)).hasDerivWithinAt
      have hbd_deriv : ∀ y ∈ Set.Icc (n : ℝ) x, ‖-s * ((y : ℂ) ^ (-s - 1))‖ ≤ ‖s‖ / (n : ℝ) ^ (σ + 1) := by
        intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hn_pos hy.1
        rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
        have hre : (-s - 1).re = -(σ + 1) := by simp [s]; ring
        rw [hre, Real.rpow_neg hy_pos.le, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
          (Real.rpow_le_rpow hn_pos.le hy.1 (by linarith))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_g hbd_deriv
        (convex_Icc _ _) (Set.left_mem_Icc.2 hx.1) (Set.right_mem_Icc.2 hx.1)
      rw [norm_sub_rev, show ‖x - (n : ℝ)‖ = x - (n : ℝ) by rw [Real.norm_of_nonneg (by linarith [hx.1])]] at hmvt
      have hle1 : x - (n : ℝ) ≤ 1 := by have := hx.2; push_cast at this; linarith
      calc ‖(n : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖
          = ‖((n : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ := by norm_cast
        _ ≤ ‖s‖ / (n : ℝ) ^ (σ + 1) * (x - (n : ℝ)) := hmvt
        _ ≤ ‖s‖ / (n : ℝ) ^ (σ + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = ‖s‖ / (n : ℝ) ^ (σ + 1) := mul_one _
    have hle_ab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖s‖ / (n : ℝ) ^ (σ + 1))
      (fun x hx => hpt x (by rw [Set.uIoc_of_le hle_ab] at hx; exact ⟨hx.1.le, hx.2⟩))
    have habs : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by push_cast; norm_num
    rwa [habs, mul_one] at hnorm
  -- Take partial sums `N → ∞`!
  have hsumm_zeta : Summable (fun n : ℕ => if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0) := by
    refine Summable.of_norm ?_
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.2 hσ1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h1
    split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [norm_inv, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, one_div]; simp [s]
    · rw [norm_zero]; positivity
  -- For every `N ≥ 1`, `‖∑_{n ∈ Ioc 0 N} n^{-s}‖ ≤ ‖(1 - (N+1)^{1-s}) / (s - 1)‖ + ‖s‖ * ∑_{n=1}^N 1 / n^{σ+1}`
  have hpart : ∀ N : ℕ, 1 ≤ N →
      ‖∑ n ∈ range (N + 1), if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0‖ ≤
        1 / |α| + 1 / (|α| * ((N + 1 : ℕ) : ℝ) ^ (σ - 1)) + 2 * ‖s‖ := by
    intro N hN
    have hsum_Ioc : (∑ n ∈ range (N + 1), if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0) =
        ∑ n ∈ Ioc 0 N, ((n : ℂ) ^ s)⁻¹ := by
      rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ite_false, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Ioc]; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [mem_Ioc] at hm; exact ⟨m - 1, mem_range.2 (by omega), by omega⟩
      · intro k _; simp
    rw [hsum_Ioc]
    -- Telescope `∑_{n ∈ Ioc 0 N} (n^{1-s} - (n+1)^{1-s}) / (s - 1) = (1 - (N+1)^{1-s}) / (s - 1)`
    have htele_num : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Ioc 0 m, (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s))) =
        1 - ((m + 1 : ℕ) : ℂ) ^ (1 - s) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h1 : Ioc 0 1 = {1} := by decide
        rw [h1, Finset.sum_singleton]; simp
      | succ m hm ih =>
        rw [show Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) by ext x; simp only [mem_Ioc, mem_insert]; omega,
          Finset.sum_insert (by simp only [mem_Ioc]; omega), ih]
        ring
    have htele : ∑ n ∈ Ioc 0 N, (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) =
        (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
      rw [← Finset.sum_div, htele_num N hN]
    have hdiff_sum : ‖(∑ n ∈ Ioc 0 N, ((n : ℂ) ^ s)⁻¹) -
        (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ 2 * ‖s‖ := by
      rw [← htele, ← Finset.sum_sub_distrib]
      have hinv2 : ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n : ℝ) ^ (σ + 1) ≤ 2 := by
        have hstep : ∀ n ∈ Ioc 0 N, (1 : ℝ) / (n : ℝ) ^ (σ + 1) ≤ (1 : ℝ) / (n : ℝ) ^ 2 := fun n hn => by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.1 hn).1
          exact one_div_le_one_div_of_le (by positivity)
            (by calc (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
                  _ ≤ (n : ℝ) ^ (σ + 1) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        have hsum2 : ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
          have hsplit : Ioc 0 N = insert 1 (Icc 2 N) := by ext x; simp only [mem_Ioc, mem_insert, mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp [mem_Icc])]
          have htele2 : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Icc 2 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
            intro m hm
            rcases eq_or_lt_of_le hm with rfl | hm2
            · simp
            · have h2 : 2 ≤ m := hm2
              have ht : ∀ k ∈ Icc 2 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := fun k hk => by
                have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
                have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
                rw [hk1]
                have hkp : (0 : ℝ) < k := by positivity
                have hkm : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
                rw [show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) by field_simp [hkm.ne', hkp.ne']; ring]
                exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
              have hteq : ∀ r : ℕ, 2 ≤ r → ∑ k ∈ Icc 2 r, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (r : ℝ) := by
                intro r hr
                induction r, hr using Nat.le_induction with
                | base => norm_num
                | succ r hr ihr =>
                  rw [show Icc 2 (r + 1) = insert (r + 1) (Icc 2 r) by ext x; simp only [mem_Icc, mem_insert]; omega,
                    Finset.sum_insert (by simp only [mem_Icc]; omega), ihr]
                  simp only [Nat.add_sub_cancel]; ring
              calc ∑ k ∈ Icc 2 m, (1 : ℝ) / (k : ℝ) ^ 2
                  ≤ ∑ k ∈ Icc 2 m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum ht
                _ = 1 - 1 / (m : ℝ) := hteq m h2
                _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
          linarith [htele2 N hN]
        exact (Finset.sum_le_sum hstep).trans hsum2
      calc ‖∑ n ∈ Ioc 0 N, (((n : ℂ) ^ s)⁻¹ - (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)))‖
          ≤ ∑ n ∈ Ioc 0 N, ‖((n : ℂ) ^ s)⁻¹ - (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Ioc 0 N, ‖s‖ / (n : ℝ) ^ (σ + 1) :=
            Finset.sum_le_sum fun n hn => hterm_diff n (mem_Ioc.1 hn).1
        _ = ‖s‖ * ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n : ℝ) ^ (σ + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ ‖s‖ * 2 := mul_le_mul_of_nonneg_left hinv2 (norm_nonneg s)
        _ = 2 * ‖s‖ := by ring
    have hs1_ge : |α| ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1); simpa [s] using this
    have hmain_bd : ‖(1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)‖ ≤
        1 / |α| + 1 / (|α| * ((N + 1 : ℕ) : ℝ) ^ (σ - 1)) := by
      rw [norm_div]
      have hnum : ‖1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ ≤ 1 + (((N + 1 : ℕ) : ℝ) ^ (σ - 1))⁻¹ := by
        calc ‖1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)‖
            ≤ ‖(1 : ℂ)‖ + ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ := norm_sub_le _ _
          _ = 1 + (((N + 1 : ℕ) : ℝ) ^ (σ - 1))⁻¹ := by
              rw [norm_one, show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
                Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
              have hre : (1 - s).re = -(σ - 1) := by simp [s]
              rw [hre, Real.rpow_neg (by positivity)]
      calc ‖1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ / ‖s - 1‖
          ≤ (1 + (((N + 1 : ℕ) : ℝ) ^ (σ - 1))⁻¹) / |α| :=
            div_le_div₀ (by positivity) hnum (abs_pos.2 hα) hs1_ge
        _ = 1 / |α| + 1 / (|α| * ((N + 1 : ℕ) : ℝ) ^ (σ - 1)) := by
            field_simp [(abs_pos.2 hα).ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ)) (σ - 1)).ne']
    have htri := norm_le_norm_sub_add (∑ n ∈ Ioc 0 N, ((n : ℂ) ^ s)⁻¹) ((1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))
    linarith
  -- Take `N → ∞`!
  have hlim_lhs : Tendsto (fun N : ℕ => ‖∑ n ∈ range (N + 1), if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0‖)
      atTop (𝓝 ‖∑' n : ℕ, if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0‖) :=
    (hsumm_zeta.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
  have hlim_rhs : Tendsto (fun N : ℕ => 1 / |α| + 1 / (|α| * ((N + 1 : ℕ) : ℝ) ^ (σ - 1)) + 2 * ‖s‖)
      atTop (𝓝 (1 / |α| + 0 + 2 * ‖s‖)) := by
    refine (tendsto_const_nhds.add ?_).add tendsto_const_nhds
    have hrpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (σ - 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < σ - 1)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hmul : Tendsto (fun N : ℕ => |α| * ((N + 1 : ℕ) : ℝ) ^ (σ - 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (abs_pos.2 hα) hrpow
    exact (tendsto_inv_atTop_zero.comp hmul).congr fun N => by simp [one_div]
  have hle_lim : ‖∑' n : ℕ, if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0‖ ≤ 1 / |α| + 2 * ‖s‖ := by
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.eventually_atTop.2 ⟨1, fun N hN => hpart N hN⟩)
    linarith
  have hs_norm : ‖s‖ ≤ 3 + |α| := by
    calc ‖s‖ = ‖(σ : ℂ) + Complex.I * (α : ℂ)‖ := rfl
      _ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (α : ℂ)‖ := norm_add_le _ _
      _ = σ + |α| := by rw [Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 + |α| := by linarith
  linarith

/-- Smooth Euler-product lower bound: for fixed `U > 0` and `B ≥ 0`, there exists `K > 0` such that
for all `X ≥ 4` and `α ∈ [-3 U, 3 U]`,
`∑_{p ≤ X} (1 - cos (α * log p)) / p ≤ B → |α| ≤ K / log X`. -/
theorem abs_le_div_log_of_sum_one_sub_cos_log {U B : ℝ} (hU : 0 < U) (_hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X α : ℝ}, 4 ≤ X → |α| ≤ 3 * U →
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (α * log (p : ℝ))) / (p : ℝ) ≤ B →
      |α| ≤ K / log X := by
  set K : ℝ := Real.exp (B + 250) * (1 + 18 * U + 18 * U ^ 2)
  have hK_pos : 0 < K := mul_pos (Real.exp_pos _) (by nlinarith [sq_nonneg U])
  refine ⟨K, hK_pos, ?_⟩
  intro X α hX hα_bd hsumB
  by_cases hα0 : α = 0
  · subst hα0; rw [abs_zero]; exact div_nonneg hK_pos.le (Real.log_nonneg (by linarith))
  have hX_pos : 0 < X := by linarith
  have hlogX : 1 ≤ log X := by
    have hlog4 : (1 : ℝ) ≤ log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) hX)
  have hlogX_pos : 0 < log X := by linarith
  set σ : ℝ := 1 + 1 / log X
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [div_pos zero_lt_one hlogX_pos]
  have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith [div_le_one_of_le₀ hlogX hlogX_pos.le]
  set s : ℂ := (σ : ℂ) + Complex.I * (α : ℂ)
  set S : Finset ℕ := Nat.primesLE ⌊X⌋₊
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
  -- Step 1: Lower bound `‖∏ p ∈ S, (1 - 1 / p^s)⁻¹‖ ≥ exp(-B - 100) * log X`
  have hFX_lb : Real.exp (-(B + 100)) * log X ≤ ‖∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ := by
    -- For every `z : ℂ` with `‖z‖ < 1`, `‖(1 - z)⁻¹‖ ≥ exp (z.re - ‖z‖² / 2)` since `‖1 - z‖² = 1 - 2 z.re + ‖z‖² ≤ exp (-2 z.re + ‖z‖²)`!
    have hfac_lb : ∀ p ∈ S,
        Real.exp (Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ - (1 / 2 : ℝ) / (p : ℝ) ^ 2) ≤
        ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ := by
      intro p hp
      have hp_pr := hS_pr p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      set z : ℂ := (1 : ℂ) / ((p : ℂ) ^ s)
      have hz_re : z.re = Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ := by
        dsimp [z, s]
        rw [one_div, ← Complex.cpow_neg, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hp_pos.ne'),
          ← Complex.ofReal_log hp_pos.le,
          show ((log (p : ℝ) : ℝ) : ℂ) * -((σ : ℂ) + Complex.I * (α : ℂ)) =
            ((-σ * log (p : ℝ) : ℝ) : ℂ) + (-(α * log (p : ℝ)) : ℝ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]
        have hre : (((Real.exp (-σ * log (p : ℝ)) : ℝ) : ℂ) *
            (Complex.cos (-(α * log (p : ℝ)) : ℝ) + Complex.sin (-(α * log (p : ℝ)) : ℝ) * Complex.I)).re =
            Real.exp (-σ * log (p : ℝ)) * Real.cos (-(α * log (p : ℝ))) := by
          rw [Complex.re_ofReal_mul, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
            ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
        rw [hre, Real.cos_neg, show -σ * log (p : ℝ) = -(log (p : ℝ) * σ) by ring,
          Real.exp_neg, ← Real.rpow_def_of_pos hp_pos, div_eq_mul_inv, mul_comm]
      have hz_norm : ‖z‖ ≤ 1 / (p : ℝ) := by
        dsimp [z]
        rw [norm_div, norm_one, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
        have hp_rpow : (p : ℝ) ≤ (p : ℝ) ^ σ := by
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le
        exact one_div_le_one_div_of_le hp_pos hp_rpow
      have h1z_sq : ‖1 - z‖ ^ 2 ≤ Real.exp (-2 * z.re + ‖z‖ ^ 2) := by
        have heq : ‖1 - z‖ ^ 2 = 1 + (-2 * z.re + ‖z‖ ^ 2) := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
          ring
        rw [heq]; linarith [Real.add_one_le_exp (-2 * z.re + ‖z‖ ^ 2)]
      have h1z_pos : 0 < ‖1 - z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) z; simp only [norm_one] at htri
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have hinv_sq : Real.exp (2 * z.re - ‖z‖ ^ 2) ≤ ‖(1 - z)⁻¹‖ ^ 2 := by
        rw [norm_inv, inv_pow, show 2 * z.re - ‖z‖ ^ 2 = -(-2 * z.re + ‖z‖ ^ 2) by ring, Real.exp_neg]
        exact inv_anti₀ (sq_pos_of_pos h1z_pos) h1z_sq
      have hle1 : Real.exp (z.re - ‖z‖ ^ 2 / 2) ≤ ‖(1 - z)⁻¹‖ := by
        have hsq_lhs : (Real.exp (z.re - ‖z‖ ^ 2 / 2)) ^ 2 = Real.exp (2 * z.re - ‖z‖ ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [← hsq_lhs] at hinv_sq
        exact le_of_sq_le_sq hinv_sq (norm_nonneg _)
      have hnorm_sq : ‖z‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        rwa [one_div_pow] at this
      rw [← hz_re]
      refine (Real.exp_le_exp.2 ?_).trans hle1
      have : (1 / 2 : ℝ) / (p : ℝ) ^ 2 = (1 / (p : ℝ) ^ 2) / 2 := by ring
      linarith
    -- Multiply over `p ∈ S`
    rw [norm_prod]
    have hprod_lb : Real.exp ((∑ p ∈ S, Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ) -
        ∑ p ∈ S, (1 / 2 : ℝ) / (p : ℝ) ^ 2) ≤ ∏ p ∈ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ := by
      calc Real.exp ((∑ p ∈ S, Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ) -
              ∑ p ∈ S, (1 / 2 : ℝ) / (p : ℝ) ^ 2)
          = Real.exp (∑ p ∈ S, (Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ - (1 / 2 : ℝ) / (p : ℝ) ^ 2)) := by
            rw [Finset.sum_sub_distrib]
        _ = ∏ p ∈ S, Real.exp (Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ - (1 / 2 : ℝ) / (p : ℝ) ^ 2) :=
            Real.exp_sum _ _
        _ ≤ ∏ p ∈ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ :=
            real_prod_le_prod S _ _ (fun _ _ => (Real.exp_pos _).le) hfac_lb
    -- Lower bound `∑_{p ∈ S} 1/p ≥ log(log X) - 70` via `mertens_second_Ioc`
    have hsum_inv_lb : log (log X) - 70 ≤ ∑ p ∈ S, (1 : ℝ) / p := by
      have hm := (abs_le.1 (mertens_second_Ioc (a := 2) (b := X) le_rfl (by linarith))).1
      have hlog2 : (1 : ℝ) / 2 ≤ log 2 := half_le_log_two
      have hlog2_le1 : log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 1)
      have hlog_div : log (log X / log 2) = log (log X) - log (log 2) :=
        Real.log_div hlogX_pos.ne' (by linarith)
      have hlog_log2_le0 : log (log 2) ≤ 0 := Real.log_nonpos (by linarith) hlog2_le1
      have h32 : 32 / log 2 ≤ 64 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hsub_ge : ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => (2 : ℝ) < p), (1 : ℝ) / p ≤
          ∑ p ∈ S, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      linarith
    -- Compare `cos(α log p) / p^σ` with `cos(α log p) / p` (`diff ≤ 20` via `mertens_first`)
    have hcos_diff :
        ∑ p ∈ S, Real.cos (α * log (p : ℝ)) / (p : ℝ) - 20 ≤
        ∑ p ∈ S, Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ := by
      have hdiff : ∀ p ∈ S,
          Real.cos (α * log (p : ℝ)) / (p : ℝ) - Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ ≤
          log (p : ℝ) / ((p : ℝ) * log X) := by
        intro p hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hS_pr p hp).pos
        have hp_rpow : (p : ℝ) ≤ (p : ℝ) ^ σ := by
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hS_pr p hp).one_lt.le) hσ1.le
        have hgap_nn : 0 ≤ (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ :=
          sub_nonneg.2 (one_div_le_one_div_of_le hp_pos hp_rpow)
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
        have hrew : Real.cos (α * log (p : ℝ)) / (p : ℝ) - Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ =
            Real.cos (α * log (p : ℝ)) * ((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ) := by ring
        rw [hrew]
        exact (mul_le_of_le_one_left hgap_nn (Real.cos_le_one _)).trans hgap
      have hm1 := (abs_le.1 (mertens_first (x := X) (by linarith))).2
      have hsum_mertens : ∑ p ∈ S, log (p : ℝ) / ((p : ℝ) * log X) ≤ 20 := by
        have hrew : ∑ p ∈ S, log (p : ℝ) / ((p : ℝ) * log X) =
            (∑ p ∈ S, log (p : ℝ) / (p : ℝ)) / log X := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hrew, div_le_iff₀ hlogX_pos]; linarith
      have hs := Finset.sum_le_sum hdiff
      rw [Finset.sum_sub_distrib] at hs; linarith
    have hsq_le : ∑ p ∈ S, (1 / 2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      have hN : 2 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX_pos.le).2 (by norm_num; linarith)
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
      have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
        calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ k ∈ Icc 2 ⌊X⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑ k ∈ Icc 2 ⌊X⌋₊, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
              have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hk1]
              have hkp : (0 : ℝ) < k := by positivity
              have hkm : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
              rw [show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) by field_simp [hkm.ne', hkp.ne']; ring]
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          _ = 1 - 1 / (⌊X⌋₊ : ℝ) := htele_eq ⌊X⌋₊ hN
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (⌊X⌋₊ : ℝ) by positivity]
      have hhalf : ∑ p ∈ S, (1 / 2 : ℝ) / (p : ℝ) ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      linarith
    have hcos_split : ∑ p ∈ S, Real.cos (α * log (p : ℝ)) / (p : ℝ) =
        (∑ p ∈ S, (1 : ℝ) / p) - ∑ p ∈ S, (1 - Real.cos (α * log (p : ℝ))) / (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
    refine le_trans ?_ hprod_lb
    calc Real.exp (-(B + 100)) * log X
        = Real.exp (-(B + 100)) * Real.exp (log (log X)) := by rw [Real.exp_log hlogX_pos]
      _ = Real.exp (log (log X) - B - 100) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((∑ p ∈ S, Real.cos (α * log (p : ℝ)) / (p : ℝ) ^ σ) -
            ∑ p ∈ S, (1 / 2 : ℝ) / (p : ℝ) ^ 2) := Real.exp_le_exp.2 (by linarith)
  -- Step 2: Upper bound `‖∏ p ∈ S, (1 - 1 / p^s)⁻¹‖ ≤ exp 100 * ‖ζ(s)‖` by taking `Y → ∞`!
  have hFX_ub : ‖∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ ≤
      Real.exp 100 * ‖∑' n : ℕ, if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0‖ := by
    -- For every integer `M ≥ ⌊X⌋₊`, compare `F_X(s)` with `F_M(s) = ∏_{p ≤ M} (1 - p^{-s})⁻¹`
    have htail_pr : ∀ M : ℕ, ⌊X⌋₊ ≤ M →
        ∑ p ∈ (Nat.primesLE M) \ S, (1 : ℝ) / (p : ℝ) ^ σ ≤ 100 := by
      intro M hM_ge
      -- Dyadic blocks `(2^k X, 2^{k+1} X]` using `pi_le_six_mul_div_log`!
      have hblock : ∀ k : ℕ,
          ∑ p ∈ (Nat.primesLE M).filter (fun p : ℕ => (2 : ℝ) ^ k * X < p ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X),
            (1 : ℝ) / (p : ℝ) ^ σ ≤ (12 / log X) * (Real.exp (-(log 2 / log X))) ^ k := by
        intro k
        set A : ℝ := (2 : ℝ) ^ k * X
        have hA_ge4 : 4 ≤ A := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          dsimp [A]; nlinarith
        have hA_pos : 0 < A := by linarith
        have hpi := pi_le_six_mul_div_log (x := 2 * A) (by linarith)
        have hcard : (((Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A)).card : ℝ) ≤
            6 * (2 * A) / log (2 * A) := by
          have hsub : (Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A) ⊆ Nat.primesLE ⌊2 * A⌋₊ := by
            intro p hp
            rw [mem_filter, Nat.mem_primesLE] at hp
            exact Nat.mem_primesLE.2 ⟨(Nat.le_floor_iff (by linarith)).2 hp.2.2, hp.1.2⟩
          have hc : ((Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A)).card ≤
              (Nat.primesLE ⌊2 * A⌋₊).card := Finset.card_le_card hsub
          have hcast : (((Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A)).card : ℝ) ≤
              ((Nat.primesLE ⌊2 * A⌋₊).card : ℝ) := by exact_mod_cast hc
          exact hcast.trans (by simpa [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range] using hpi)
        have hterm_le : ∀ p ∈ (Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A),
            (1 : ℝ) / (p : ℝ) ^ σ ≤ 1 / A ^ σ := fun p hp =>
          one_div_le_one_div_of_le (by positivity)
            (Real.rpow_le_rpow hA_pos.le (mem_filter.1 hp).2.1.le (by linarith))
        have hA_rpow : A ^ σ = A * Real.exp (1) * (Real.exp (log 2 / log X)) ^ k := by
          have h1 : A ^ σ = A * A ^ (1 / log X) := by
            rw [show σ = 1 + 1 / log X by rfl, Real.rpow_add hA_pos, Real.rpow_one]
          have h2 : A ^ (1 / log X) = Real.exp 1 * (Real.exp (log 2 / log X)) ^ k := by
            rw [Real.rpow_def_of_pos hA_pos]
            have hlogA : log A = (k : ℝ) * log 2 + log X := by
              dsimp [A]; rw [Real.log_mul (by positivity) hX_pos.ne', Real.log_pow]
            rw [hlogA, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; field_simp [hlogX_pos.ne']; ring
          rw [h1, h2]; ring
        have hlog2A_ge : log X ≤ log (2 * A) := Real.log_le_log hX_pos (by dsimp [A]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)])
        have hexp_inv : ((Real.exp (log 2 / log X)) ^ k)⁻¹ = (Real.exp (-(log 2 / log X))) ^ k := by
          rw [← inv_pow, Real.exp_neg]
        have h2k1 : (2 : ℝ) ^ (k + 1) * X = 2 * A := by dsimp [A]; rw [pow_succ]; ring
        rw [h2k1]
        calc ∑ p ∈ (Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A), (1 : ℝ) / (p : ℝ) ^ σ
            ≤ ∑ _p ∈ (Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A), (1 / A ^ σ) :=
              Finset.sum_le_sum hterm_le
          _ = (((Nat.primesLE M).filter (fun p : ℕ => A < p ∧ (p : ℝ) ≤ 2 * A)).card : ℝ) * (1 / A ^ σ) := by simp
          _ ≤ (6 * (2 * A) / log (2 * A)) * (1 / A ^ σ) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ (12 * A / log X) * (1 / A ^ σ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : 6 * (2 * A) = 12 * A := by ring
              rw [this]; exact div_le_div_of_nonneg_left (by positivity) hlogX_pos hlog2A_ge
          _ = (12 / (log X * Real.exp 1)) * (Real.exp (-(log 2 / log X))) ^ k := by
              rw [hA_rpow, ← hexp_inv]
              have hne1 : A ≠ 0 := hA_pos.ne'
              have hne2 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
              have hne3 : (Real.exp (log 2 / log X)) ^ k ≠ 0 := pow_ne_zero k (Real.exp_pos _).ne'
              field_simp [hne1, hne2, hne3, hlogX_pos.ne']
          _ ≤ (12 / log X) * (Real.exp (-(log 2 / log X))) ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              exact div_le_div_of_nonneg_left (by norm_num) hlogX_pos (by nlinarith)
      -- Cover `(Nat.primesLE M) \ S` by `K_max = M` dyadic blocks
      have hcover : (Nat.primesLE M) \ S ⊆ (range (M + 1)).biUnion (fun k =>
          (Nat.primesLE M).filter (fun p : ℕ => (2 : ℝ) ^ k * X < p ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X)) := by
        intro p hp
        rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
        have hp_gtX : X < (p : ℝ) := by
          have hnot : ¬ p ≤ ⌊X⌋₊ := fun hle => hp.2 ⟨hle, hp.1.2⟩
          exact (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast (by omega : ⌊X⌋₊ + 1 ≤ p))
        have hp_leM : (p : ℝ) ≤ M := by exact_mod_cast hp.1.1
        -- Let `k` be the largest natural with `2^k * X < p`!
        have hex : ∃ k ≤ M, (2 : ℝ) ^ k * X < p ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X := by
          -- Induction on `n` for `2^n > M`: `2^M > M` so `2^M * X > M ≥ p`!
          have h2M : (p : ℝ) ≤ (2 : ℝ) ^ (M + 1) * X := by
            have h1 : M < 2 ^ M := Nat.lt_two_pow_self
            have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast h1.le
            have h3 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (M + 1) * X := by
              rw [pow_succ]; nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ M from one_le_pow₀ (by norm_num)]
            linarith
          -- Find smallest `k` with `p ≤ 2^(k+1) * X` via `Nat.find`
          have hex0 : ∃ k : ℕ, (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X := ⟨M, h2M⟩
          let k0 := Nat.find hex0
          have hk0_spec : (p : ℝ) ≤ (2 : ℝ) ^ (k0 + 1) * X := Nat.find_spec hex0
          have hk0_le : k0 ≤ M := Nat.find_min' hex0 h2M
          have hk0_gt : (2 : ℝ) ^ k0 * X < (p : ℝ) := by
            rcases hk0 : k0 with _ | k'
            · simpa using hp_gtX
            · have hlt : k' < Nat.find hex0 := by omega
              have hmin := Nat.find_min hex0 hlt
              push Not at hmin; exact hmin
          exact ⟨k0, hk0_le, hk0_gt, hk0_spec⟩
        obtain ⟨k, hkM, h1, h2⟩ := hex
        rw [mem_biUnion]
        exact ⟨k, mem_range.2 (by omega), mem_filter.2 ⟨Nat.mem_primesLE.2 hp.1, h1, h2⟩⟩
      -- Sum the geometric series `∑_{k=0}^M (12 / log X) * r^k ≤ (12 / log X) / (1 - r) ≤ 100`
      set r : ℝ := Real.exp (-(log 2 / log X))
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := Real.exp_lt_one_iff.2 (by
        have hlog2 : (1 : ℝ) / 2 ≤ log 2 := half_le_log_two
        have : 0 < log 2 / log X := div_pos (by linarith) hlogX_pos
        linarith)
      have h1mr : log 2 / (2 * log X) ≤ 1 - r := by
        -- For `y ∈ [0, 1]`, `exp(-y) ≤ 1 - y / 2`, i.e., `1 ≤ (1 + y/2)`? Even simpler: `exp y ≥ 1 + y ⇒ exp(-y) ≤ 1 / (1 + y) ≤ 1 - y / 2`!
        set y : ℝ := log 2 / log X
        have hy0 : 0 ≤ y := div_nonneg (by linarith [half_le_log_two]) hlogX_pos.le
        have hy1 : y ≤ 1 := by
          dsimp [y]; rw [div_le_one hlogX_pos]
          have hlog2_le1 : log 2 ≤ 1 := by
            have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 1)
          linarith
        have hexp_ge : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
        have hinv : Real.exp (-y) ≤ (1 + y)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by linarith) hexp_ge
        have halg : (1 + y)⁻¹ ≤ 1 - y / 2 :=
          (inv_le_iff_one_le_mul₀ (by linarith)).2 (by nlinarith)
        have hreq : r = Real.exp (-y) := rfl
        have hy2 : y / 2 = log 2 / (2 * log X) := by dsimp [y]; ring
        linarith
      have hbiUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (g : ℕ → ℝ),
          (∀ x, 0 ≤ g x) → ∑ p ∈ s.biUnion t, g p ≤ ∑ k ∈ s, ∑ p ∈ t k, g p := by
        intro s t g hg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert has]
          have hu : ∑ p ∈ t a ∪ s.biUnion t, g p ≤ ∑ p ∈ t a, g p + ∑ p ∈ s.biUnion t, g p := by
            rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.sdiff_disjoint.symm]
            exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => hg _) _
          linarith
      calc ∑ p ∈ (Nat.primesLE M) \ S, (1 : ℝ) / (p : ℝ) ^ σ
          ≤ ∑ p ∈ (range (M + 1)).biUnion (fun k =>
              (Nat.primesLE M).filter (fun p : ℕ => (2 : ℝ) ^ k * X < p ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X)),
              (1 : ℝ) / (p : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
        _ ≤ ∑ k ∈ range (M + 1), ∑ p ∈ (Nat.primesLE M).filter (fun p : ℕ => (2 : ℝ) ^ k * X < p ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X),
              (1 : ℝ) / (p : ℝ) ^ σ :=
            hbiUnion_le _ _ _ (fun _ => by positivity)
        _ ≤ ∑ k ∈ range (M + 1), (12 / log X) * r ^ k := Finset.sum_le_sum fun k _ => hblock k
        _ = (12 / log X) * ∑ k ∈ range (M + 1), r ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (12 / log X) * (1 - r)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq hr_lt1.ne, div_eq_mul_inv]
            rw [show (r ^ (M + 1) - 1) * (r - 1)⁻¹ = (1 - r ^ (M + 1)) * (1 - r)⁻¹ by
              rw [show r ^ (M + 1) - 1 = -(1 - r ^ (M + 1)) by ring, show r - 1 = -(1 - r) by ring, inv_neg, mul_neg, neg_mul, neg_neg]]
            exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (by linarith [pow_nonneg hr_pos.le (M + 1)])
        _ ≤ (12 / log X) * (log 2 / (2 * log X))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (div_pos (by linarith [half_le_log_two]) (by positivity)) h1mr) (by positivity)
        _ = 24 / log 2 := by
            have hlog2_pos : 0 < log 2 := by linarith [half_le_log_two]
            field_simp [hlogX_pos.ne', hlog2_pos.ne']; ring
        _ ≤ 100 := by
            rw [div_le_iff₀ (by linarith [half_le_log_two])]; linarith [half_le_log_two]
    -- For every `M ≥ ⌊X⌋₊`, `‖F_X(s)‖ ≤ exp 100 * ‖F_M(s)‖`!
    have hFM_bound : ∀ M : ℕ, ⌊X⌋₊ ≤ M →
        ‖∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ ≤
        Real.exp 100 * ‖∑' n : ℕ, if 0 < n then fSmooth (M : ℝ) (fun _ => 1) n / ((n : ℂ) ^ s) else 0‖ := by
      intro M hM_ge
      obtain ⟨hFM_eq, _⟩ := smooth_euler_identities (f := fun _ => (1 : ℂ)) rfl
        (fun _ _ _ _ => (mul_one 1).symm) (fun _ => by simp) hσ1 α (X := (M : ℝ))
      simp only [Nat.floor_natCast] at hFM_eq
      rw [hFM_eq]
      have hsub : S ⊆ Nat.primesLE M := fun p hp => by
        rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hM_ge, hp.2⟩
      have hsplit : (∏ p ∈ Nat.primesLE M, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹) =
          (∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹) *
          (∏ p ∈ (Nat.primesLE M) \ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹) := by
        rw [mul_comm, Finset.prod_sdiff hsub]
      rw [hsplit, norm_mul]
      have hprod_eq : ‖∏ p ∈ (Nat.primesLE M) \ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ =
          ∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ := norm_prod _ _
      rw [hprod_eq]
      have hprod_ne : ∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
        rw [norm_inv]
        refine inv_ne_zero ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 (Finset.mem_sdiff.1 hp).1).2.two_le
        have h1 : ‖(1 : ℂ) / ((p : ℂ) ^ s)‖ ≤ 1 / 2 := by
          rw [norm_div, norm_one, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
          simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
          have hp_rpow : (2 : ℝ) ≤ (p : ℝ) ^ σ := hp2.trans (by
            calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le)
          exact one_div_le_one_div_of_le (by norm_num) hp_rpow
        have htri := norm_sub_norm_le (1 : ℂ) ((1 : ℂ) / ((p : ℂ) ^ s))
        simp only [norm_one] at htri
        linarith [norm_nonneg (1 - (1 : ℂ) / ((p : ℂ) ^ s))]
      -- Equivalently, `‖∏_{p ∈ M \ S} (1 - p^{-s})‖ ≤ exp 100`
      have hinv_prod : (∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖)⁻¹ ≤ Real.exp 100 := by
        rw [← Finset.prod_inv_distrib]
        calc ∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖⁻¹
            = ∏ p ∈ (Nat.primesLE M) \ S, ‖1 - (1 : ℂ) / ((p : ℂ) ^ s)‖ := by
              refine Finset.prod_congr rfl fun p _ => by rw [norm_inv, inv_inv]
          _ ≤ ∏ p ∈ (Nat.primesLE M) \ S, Real.exp ((1 : ℝ) / (p : ℝ) ^ σ) := by
              refine real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) fun p hp => ?_
              have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 (Finset.mem_sdiff.1 hp).1).2.pos
              calc ‖1 - (1 : ℂ) / ((p : ℂ) ^ s)‖
                  ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / ((p : ℂ) ^ s)‖ := norm_sub_le _ _
                _ = 1 + (1 : ℝ) / (p : ℝ) ^ σ := by
                    rw [norm_one, norm_div, norm_one, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
                      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp [s]
                _ ≤ Real.exp ((1 : ℝ) / (p : ℝ) ^ σ) := by linarith [Real.add_one_le_exp ((1 : ℝ) / (p : ℝ) ^ σ)]
          _ = Real.exp (∑ p ∈ (Nat.primesLE M) \ S, (1 : ℝ) / (p : ℝ) ^ σ) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp 100 := Real.exp_le_exp.2 (htail_pr M hM_ge)
      have hprod_pos : 0 < ∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ :=
        Finset.prod_pos fun p hp => lt_of_le_of_ne (norm_nonneg _) (by
          intro h0; exact hprod_ne (Finset.prod_eq_zero hp h0.symm))
      have hmul := mul_le_mul_of_nonneg_left hinv_prod
        (mul_nonneg (norm_nonneg (∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹)) hprod_pos.le)
      have hcancel : ‖∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ *
          (∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖) *
          (∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖)⁻¹ =
          ‖∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ := by
        rw [mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]
      have hcomm : ‖∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ *
          (∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖) * Real.exp 100 =
          Real.exp 100 * (‖∏ p ∈ S, (1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖ *
          ∏ p ∈ (Nat.primesLE M) \ S, ‖(1 - (1 : ℂ) / ((p : ℂ) ^ s))⁻¹‖) := by ring
      linarith
    -- Show `F_M(s) → ζ(s)` as `M → ∞` directly via tail bound `‖F_M(s) - ζ(s)‖ ≤ ∑' n > M, 1 / n^σ → 0`!
    have hFM_tendsto : Tendsto
        (fun M : ℕ => ‖∑' n : ℕ, if 0 < n then fSmooth (M : ℝ) (fun _ => 1) n / ((n : ℂ) ^ s) else 0‖)
        atTop (𝓝 ‖∑' n : ℕ, if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0‖) := by
      have hdom : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ) := by
        simpa [one_div] using Real.summable_nat_rpow_inv.2 hσ1
      have hdiff_tendsto : Tendsto
          (fun M : ℕ => ∑' n : ℕ, if 0 < n then fSmooth (M : ℝ) (fun _ => 1) n / ((n : ℂ) ^ s) else 0)
          atTop (𝓝 (∑' n : ℕ, if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0)) := by
        have htail_zero : Tendsto (fun M : ℕ => (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ) - ∑ n ∈ range (M + 1), (1 : ℝ) / (n : ℝ) ^ σ)
            atTop (𝓝 0) := by
          have h1 := hdom.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun M : ℕ => (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ) - ∑ n ∈ range (M + 1), (1 : ℝ) / (n : ℝ) ^ σ)
              atTop (𝓝 ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ) - ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ)) :=
            tendsto_const_nhds.sub h1
          rwa [sub_self] at h2
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) htail_zero
        have hs1 : Summable (fun n : ℕ => if 0 < n then fSmooth (M : ℝ) (fun _ => (1 : ℂ)) n / ((n : ℂ) ^ s) else 0) := by
          refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom)
          split_ifs with hn
          · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
            rw [norm_div, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
              Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
            have hle1 : ‖fSmooth (M : ℝ) (fun _ => (1 : ℂ)) n‖ ≤ 1 := by dsimp [fSmooth]; split_ifs <;> simp
            exact div_le_div_of_nonneg_right hle1 (by positivity)
          · rw [norm_zero]; positivity
        have hs2 : Summable (fun n : ℕ => if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0) := by
          refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom)
          split_ifs with hn
          · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
            rw [norm_inv, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, one_div]; simp [s]
          · rw [norm_zero]; positivity
        rw [← hs1.tsum_sub hs2]
        have hterm_le : ∀ n : ℕ,
            ‖(if 0 < n then fSmooth (M : ℝ) (fun _ => (1 : ℂ)) n / ((n : ℂ) ^ s) else 0) -
              (if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0)‖ ≤
            if n ∈ range (M + 1) then 0 else (1 : ℝ) / (n : ℝ) ^ σ := by
          intro n
          by_cases hnM : n ∈ range (M + 1)
          · simp only [hnM, ite_true]
            by_cases hn : 0 < n
            · simp only [hn, ite_true]
              rw [fSmooth_eq_self hn (by rw [Nat.floor_natCast]; exact Nat.lt_succ_iff.1 (mem_range.1 hnM)),
                one_div, sub_self, norm_zero]
            · simp [hn]
          · simp only [hnM, ite_false]
            by_cases hn : 0 < n
            · simp only [hn, ite_true]
              have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
              dsimp [fSmooth]
              split_ifs
              · rw [one_div, sub_self, norm_zero]; positivity
              · rw [zero_div, zero_sub, norm_neg, norm_inv, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
                  Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, one_div]; simp [s]
            · simp [hn]; positivity
        have htail_eq : (∑' n : ℕ, if n ∈ range (M + 1) then (0 : ℝ) else (1 : ℝ) / (n : ℝ) ^ σ) =
            (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ) - ∑ n ∈ range (M + 1), (1 : ℝ) / (n : ℝ) ^ σ := by
          have hs_ind : Summable (fun n : ℕ => if n ∈ range (M + 1) then (1 : ℝ) / (n : ℝ) ^ σ else 0) :=
            summable_of_ne_finset_zero (s := range (M + 1)) (fun n hn => by simp [hn])
          have hsub_eq : (fun n : ℕ => if n ∈ range (M + 1) then (0 : ℝ) else (1 : ℝ) / (n : ℝ) ^ σ) =
              fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ - (if n ∈ range (M + 1) then (1 : ℝ) / (n : ℝ) ^ σ else 0) := by
            ext n; split_ifs <;> ring
          have hind_eq : (∑' n : ℕ, if n ∈ range (M + 1) then (1 : ℝ) / (n : ℝ) ^ σ else 0) =
              ∑ n ∈ range (M + 1), (1 : ℝ) / (n : ℝ) ^ σ := by
            rw [tsum_eq_sum (s := range (M + 1)) (fun n hn => by simp [hn])]
            exact Finset.sum_congr rfl fun n hn => by simp [hn]
          rw [hsub_eq, hdom.tsum_sub hs_ind, hind_eq]
        calc ‖∑' n : ℕ, ((if 0 < n then fSmooth (M : ℝ) (fun _ => (1 : ℂ)) n / ((n : ℂ) ^ s) else 0) -
                (if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0))‖
            ≤ ∑' n : ℕ, ‖(if 0 < n then fSmooth (M : ℝ) (fun _ => (1 : ℂ)) n / ((n : ℂ) ^ s) else 0) -
                (if 0 < n then ((n : ℂ) ^ s)⁻¹ else 0)‖ :=
              norm_tsum_le_tsum_norm (hs1.sub hs2).norm
          _ ≤ ∑' n : ℕ, if n ∈ range (M + 1) then (0 : ℝ) else (1 : ℝ) / (n : ℝ) ^ σ :=
              Summable.tsum_le_tsum hterm_le (hs1.sub hs2).norm
                (Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
                  (fun n => by by_cases h : n ∈ range (M + 1) <;> simp [h]; positivity) hdom)
          _ = (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ) - ∑ n ∈ range (M + 1), (1 : ℝ) / (n : ℝ) ^ σ := htail_eq
      exact hdiff_tendsto.norm
    exact ge_of_tendsto (hFM_tendsto.const_mul (Real.exp 100))
      (Filter.eventually_atTop.2 ⟨⌊X⌋₊, hFM_bound⟩)
  -- Step 3: Combine `hFX_lb`, `hFX_ub`, and `zeta_norm_le` to deduce `|α| ≤ K / log X`!
  have hzeta := zeta_norm_le hσ1 hσ2 hα0
  have hcomb : Real.exp (-(B + 100)) * log X ≤ Real.exp 100 * (1 / |α| + 6 + 2 * |α|) :=
    hFX_lb.trans (hFX_ub.trans (mul_le_mul_of_nonneg_left hzeta (Real.exp_pos _).le))
  have hmul_abs : |α| * (Real.exp (-(B + 100)) * log X) ≤ Real.exp 100 * (1 + 6 * |α| + 2 * |α| ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcomb (abs_nonneg α)
    have hrhs : |α| * (Real.exp 100 * (1 / |α| + 6 + 2 * |α|)) =
        Real.exp 100 * (1 + 6 * |α| + 2 * |α| ^ 2) := by
      field_simp [(abs_pos.2 hα0).ne']
    linarith
  have hpoly : 1 + 6 * |α| + 2 * |α| ^ 2 ≤ 1 + 18 * U + 18 * U ^ 2 := by
    have hsq : |α| ^ 2 ≤ (3 * U) ^ 2 := pow_le_pow_left₀ (abs_nonneg α) hα_bd 2
    nlinarith
  have hdiv_exp : |α| * log X ≤ Real.exp (B + 200) * (1 + 18 * U + 18 * U ^ 2) := by
    have hpos : 0 < Real.exp (-(B + 100)) := Real.exp_pos _
    have h1 : |α| * log X * Real.exp (-(B + 100)) ≤ Real.exp 100 * (1 + 18 * U + 18 * U ^ 2) := by
      have : Real.exp 100 * (1 + 6 * |α| + 2 * |α| ^ 2) ≤ Real.exp 100 * (1 + 18 * U + 18 * U ^ 2) :=
        mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (B + 100)).le
    have hlhs : |α| * log X * Real.exp (-(B + 100)) * Real.exp (B + 100) = |α| * log X := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hrhs : Real.exp 100 * (1 + 18 * U + 18 * U ^ 2) * Real.exp (B + 100) =
        Real.exp (B + 200) * (1 + 18 * U + 18 * U ^ 2) := by
      rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    linarith
  rw [le_div_iff₀ hlogX_pos]
  have hexp_mono : Real.exp (B + 200) ≤ Real.exp (B + 250) := Real.exp_le_exp.2 (by linarith)
  exact hdiv_exp.trans (mul_le_mul_of_nonneg_right hexp_mono (by positivity))

/-! ### Section 3: Auxiliary `L²` Bounds for `log n - ∑_{p ∣ n} log p` and `log (X / n)` -/

/-- For `X ≥ 2`, `∑_{n ∈ Ioc 0 ⌊X⌋₊} (log (X / n)) ^ 2 ≤ 32 * X`. -/
lemma sum_log_div_sq_le {X : ℝ} (hX : 2 ≤ X) :
    ∑ n ∈ Ioc 0 ⌊X⌋₊, (log (X / (n : ℝ))) ^ 2 ≤ 32 * X := by
  have hX_pos : 0 < X := by linarith
  -- For `u ≥ 1`, `log u ≤ 2 * √u` (in fact `log u = 4 * log(u^(1/4)) ≤ 4 * u^(1/4)` ⇒ `(log u)^2 ≤ 16 * √u`!)
  have hterm : ∀ n ∈ Ioc 0 ⌊X⌋₊, (log (X / (n : ℝ))) ^ 2 ≤ 16 * √(X / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    have hn_le : (n : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).1 (mem_Ioc.1 hn).2
    set u : ℝ := X / (n : ℝ)
    have hu1 : 1 ≤ u := (one_le_div hn_pos).2 hn_le
    have hu_pos : 0 < u := by linarith
    have hlog_nn : 0 ≤ log u := Real.log_nonneg hu1
    have hlog4 : log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hu_pos] at h1; linarith
    have hsq := pow_le_pow_left₀ hlog_nn hlog4 2
    rw [mul_pow, ← Real.rpow_natCast (u ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hu_pos.le] at hsq
    norm_num at hsq
    rwa [← Real.sqrt_eq_rpow] at hsq
  -- Bound `∑_{n=1}^N 1 / √n ≤ 2 * √N` via `1 / √n ≤ 2 * (√n - √(n - 1))`
  have hinv_sqrt : ∀ N : ℕ, ∑ n ∈ Ioc 0 N, (1 : ℝ) / √(n : ℝ) ≤ 2 * √(N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [show Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) by ext x; simp only [mem_Ioc, mem_insert]; omega,
        Finset.sum_insert (by simp only [mem_Ioc]; omega)]
      have hstep : 1 / √((m + 1 : ℕ) : ℝ) ≤ 2 * (√((m + 1 : ℕ) : ℝ) - √(m : ℝ)) := by
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hdiff : (√((m + 1 : ℕ) : ℝ) - √(m : ℝ)) * (√((m + 1 : ℕ) : ℝ) + √(m : ℝ)) = 1 := by
          have h1 : √((m + 1 : ℕ) : ℝ) * √((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hm1_pos.le
          have h2 : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
          have h3 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          nlinarith
        have hsum_le : √((m + 1 : ℕ) : ℝ) + √(m : ℝ) ≤ 2 * √((m + 1 : ℕ) : ℝ) := by
          have : √(m : ℝ) ≤ √((m + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
          linarith
        have hpos_sum : 0 < √((m + 1 : ℕ) : ℝ) + √(m : ℝ) := by positivity
        have h1 : 1 / (2 * √((m + 1 : ℕ) : ℝ)) ≤ 1 / (√((m + 1 : ℕ) : ℝ) + √(m : ℝ)) :=
          one_div_le_one_div_of_le hpos_sum hsum_le
        have h2 : 1 / (√((m + 1 : ℕ) : ℝ) + √(m : ℝ)) = √((m + 1 : ℕ) : ℝ) - √(m : ℝ) := by
          rw [div_eq_iff hpos_sum.ne']; linarith
        linarith [show 1 / √((m + 1 : ℕ) : ℝ) = 2 * (1 / (2 * √((m + 1 : ℕ) : ℝ))) by ring]
      linarith
  calc ∑ n ∈ Ioc 0 ⌊X⌋₊, (log (X / (n : ℝ))) ^ 2
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, 16 * √(X / (n : ℝ)) := Finset.sum_le_sum hterm
    _ = 16 * √X * ∑ n ∈ Ioc 0 ⌊X⌋₊, (1 : ℝ) / √(n : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.sqrt_div hX_pos.le]; ring
    _ ≤ 16 * √X * (2 * √(⌊X⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (hinv_sqrt ⌊X⌋₊) (by positivity)
    _ ≤ 16 * √X * (2 * √X) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (Nat.floor_le hX_pos.le)) (by norm_num)) (by positivity)
    _ = 32 * (√X * √X) := by ring
    _ = 32 * X := by rw [Real.mul_self_sqrt hX_pos.le]

/-- A positive integer `d` is squarefull if every prime factor occurs with exponent `≥ 2`. -/
def IsSquarefull (d : ℕ) : Prop :=
  0 < d ∧ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p

instance (d : ℕ) : Decidable (IsSquarefull d) :=
  inferInstanceAs (Decidable (0 < d ∧ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p))

/-- For `X ≥ 2`, `∑_{n ∈ Ioc 0 ⌊X⌋₊} (log n - ∑_{p ∈ n.primeFactors} log p) ^ 2 ≤ 64 * exp 15 * X`. -/
lemma sum_log_sub_rad_sq_le {X : ℝ} (hX : 2 ≤ X) :
    ∑ n ∈ Ioc 0 ⌊X⌋₊, (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ)) ^ 2 ≤
      64 * Real.exp 15 * X := by
  have hX_pos : 0 < X := by linarith
  -- Squarefull part of `n`: `sqPart n = ∏_{p ∈ n.primeFactors, 2 ≤ v_p(n)} p^{v_p(n)}`
  let sqPart : ℕ → ℕ := fun n =>
    ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ (n.factorization p)
  have hsq_pos : ∀ n : ℕ, 0 < sqPart n := fun n =>
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _
  have hsq_dvd : ∀ n : ℕ, 0 < n → sqPart n ∣ n := by
    intro n hn
    have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      simpa [Nat.support_factorization, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'
    dsimp [sqPart]
    exact (Finset.prod_dvd_prod_of_subset (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
      n.primeFactors (fun p => p ^ n.factorization p) (Finset.filter_subset _ _)).trans (dvd_of_eq hfac)
  have hsq_sf : ∀ n : ℕ, 0 < n → IsSquarefull (sqPart n) := by
    intro n hn
    refine ⟨hsq_pos n, fun p hp => ?_⟩
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ sqPart n := Nat.dvd_of_mem_primeFactors hp
    have hprime_dvd_prod : ∀ (T : Finset ℕ) (g : ℕ → ℕ), p ∣ ∏ q ∈ T, g q → ∃ q ∈ T, p ∣ g q := by
      intro T g hdiv
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty] at hdiv; exact (hp_pr.not_dvd_one hdiv).elim
      | @insert a T haT ih =>
        rw [Finset.prod_insert haT] at hdiv
        rcases hp_pr.dvd_mul.1 hdiv with ha | hT
        · exact ⟨a, mem_insert_self a T, ha⟩
        · obtain ⟨q, hq, hq_dvd⟩ := ih hT
          exact ⟨q, mem_insert_of_mem hq, hq_dvd⟩
    have hp_in : p ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) := by
      obtain ⟨q, hq_mem, hp_dvd_q⟩ := hprime_dvd_prod _ _ hp_dvd
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.1 hq_mem).1
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).1 (hp_pr.dvd_of_dvd_pow hp_dvd_q)
      rwa [hpq]
    have hpow_dvd : p ^ (n.factorization p) ∣ sqPart n :=
      Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp_in
    have hle := (hp_pr.pow_dvd_iff_le_factorization (hsq_pos n).ne').1 hpow_dvd
    exact (mem_filter.1 hp_in).2.trans hle
  -- Bound `(log n - ∑_{p ∣ n} log p)² ≤ (log (sqPart n))² ≤ 64 * (sqPart n)^(1/4)`
  have hterm_le : ∀ n ∈ Ioc 0 ⌊X⌋₊,
      (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ)) ^ 2 ≤ 64 * ((sqPart n : ℝ) ^ ((1 : ℝ) / 4)) := by
    intro n hn
    have hn_pos : 0 < n := (mem_Ioc.1 hn).1
    have hlog_n : log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log (p : ℝ) := by
      have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
        have h1 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
          simpa [Nat.support_factorization, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn_pos.ne'
        nth_rw 1 [← h1]; push_cast; rfl
      rw [hfac, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
      refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    have hlog_sq : log (sqPart n : ℝ) =
        ∑ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), (n.factorization p : ℝ) * log (p : ℝ) := by
      dsimp [sqPart]
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        push_cast; exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero))]
      refine Finset.sum_congr rfl fun p _ => by push_cast; exact Real.log_pow _ _
    have hdiff_nn : 0 ≤ log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ) := by
      rw [hlog_n, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun p hp => ?_
      have hv1 : (1 : ℝ) ≤ n.factorization p := by
        have hpos : 0 < n.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))
        exact_mod_cast hpos
      have hlp : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
      nlinarith
    have hdiff_le : log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ) ≤ log (sqPart n : ℝ) := by
      rw [hlog_n, hlog_sq, ← Finset.sum_sub_distrib]
      have hsplit := (Finset.sum_filter_add_sum_filter_not n.primeFactors
        (fun p => 2 ≤ n.factorization p) (fun p => (n.factorization p : ℝ) * log (p : ℝ) - log (p : ℝ))).symm
      rw [hsplit]
      have hzero : ∑ p ∈ n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p),
          ((n.factorization p : ℝ) * log (p : ℝ) - log (p : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpos : 0 < n.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by rw [Nat.support_factorization]; exact (mem_filter.1 hp).1))
        have hlt2 : ¬ 2 ≤ n.factorization p := (mem_filter.1 hp).2
        have hv1 : n.factorization p = 1 := by omega
        rw [hv1]; simp
      rw [hzero, add_zero]
      refine Finset.sum_le_sum fun p _ => by linarith [log_natCast_nonneg p]
    have hsq_posR : (0 : ℝ) < sqPart n := by exact_mod_cast hsq_pos n
    have hlog8 : log (sqPart n : ℝ) ≤ 8 * ((sqPart n : ℝ) ^ ((1 : ℝ) / 8)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hsq_posR ((1 : ℝ) / 8))
      rw [Real.log_rpow hsq_posR] at h1; linarith
    have hsq := pow_le_pow_left₀ hdiff_nn (hdiff_le.trans hlog8) 2
    rw [mul_pow, ← Real.rpow_natCast ((sqPart n : ℝ) ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hsq_posR.le] at hsq
    norm_num at hsq; exact hsq
  -- Sum over squarefull `d ∈ Ioc 0 ⌊X⌋₊`: each `d` divides at most `X / d` elements `n ∈ Ioc 0 ⌊X⌋₊`!
  have hgroup : ∑ n ∈ Ioc 0 ⌊X⌋₊, ((sqPart n : ℝ) ^ ((1 : ℝ) / 4)) ≤
      X * ∑ d ∈ (Ioc 0 ⌊X⌋₊).filter IsSquarefull, (1 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4) := by
    have hmap : ∀ n ∈ Ioc 0 ⌊X⌋₊, sqPart n ∈ (Ioc 0 ⌊X⌋₊).filter IsSquarefull := fun n hn => by
      rw [mem_Ioc] at hn
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨hsq_pos n, (Nat.le_of_dvd hn.1 (hsq_dvd n hn.1)).trans hn.2⟩, hsq_sf n hn.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : 0 < d := (mem_Ioc.1 (mem_filter.1 hd).1).1
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hsub : (Ioc 0 ⌊X⌋₊).filter (fun n => sqPart n = d) ⊆ (Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n) := fun n hn => by
      rw [mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2 ▸ hsq_dvd n (mem_Ioc.1 hn.1).1⟩
    have hcard_le : (((Ioc 0 ⌊X⌋₊).filter (fun n => sqPart n = d)).card : ℝ) ≤ X / (d : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsub :
        (((Ioc 0 ⌊X⌋₊).filter (fun n => sqPart n = d)).card : ℝ) ≤
        (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card : ℝ)).trans (card_multiples_bounds hX_pos.le hd_pos).2
    have hconst : ∑ n ∈ (Ioc 0 ⌊X⌋₊).filter (fun n => sqPart n = d), ((sqPart n : ℝ) ^ ((1 : ℝ) / 4)) =
        (((Ioc 0 ⌊X⌋₊).filter (fun n => sqPart n = d)).card : ℝ) * ((d : ℝ) ^ ((1 : ℝ) / 4)) := by
      have h1 : ∀ n ∈ (Ioc 0 ⌊X⌋₊).filter (fun n => sqPart n = d),
          ((sqPart n : ℝ) ^ ((1 : ℝ) / 4)) = ((d : ℝ) ^ ((1 : ℝ) / 4)) := fun n hn => by rw [(mem_filter.1 hn).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hd_eq : (X / (d : ℝ)) * ((d : ℝ) ^ ((1 : ℝ) / 4)) = X * ((1 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4)) := by
      have hd_split : (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hd_posR]; norm_num
      nth_rw 1 [hd_split]
      field_simp [(Real.rpow_pos_of_pos hd_posR ((1 : ℝ) / 4)).ne', (Real.rpow_pos_of_pos hd_posR ((3 : ℝ) / 4)).ne']
    rw [← hd_eq]
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  -- Bound `∑_{d ≤ X, IsSquarefull d} 1 / d^(3/4) ≤ exp 15` via `tsum_smooth_eq_prod_tsum`
  have hsf_sum : ∑ d ∈ (Ioc 0 ⌊X⌋₊).filter IsSquarefull, (1 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4) ≤ Real.exp 15 := by
    set S := Nat.primesLE ⌊X⌋₊
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
    let α : ℕ → ℕ → ℂ := fun p k =>
      if k = 0 then 1 else if k = 1 then 0 else ((1 / (p : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) : ℝ) : ℂ)
    have hα_sum : ∀ p ∈ S, Summable (fun k : ℕ => ‖α p k‖) := fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
      have hlt : ((p : ℝ) ^ (-(3 : ℝ) / 4)) < 1 := by
        rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg (by linarith), inv_lt_one_iff₀]
        exact Or.inr (Real.one_lt_rpow (by linarith) (by norm_num))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_geometric_of_lt_one (by positivity) hlt)
      dsimp [α]
      split_ifs with h0 h1
      · subst h0; simp
      · simp; positivity
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← Real.rpow_natCast ((p : ℝ) ^ (-(3 : ℝ) / 4)) k, ← Real.rpow_mul (by linarith),
          show -(3 : ℝ) / 4 * (k : ℝ) = -((3 : ℝ) / 4 * (k : ℝ)) by ring,
          Real.rpow_neg (by linarith), one_div]
    obtain ⟨hsm_norm, hsm_eq⟩ := tsum_smooth_eq_prod_tsum S hS_pr α (fun _ _ => by simp [α]) hα_sum
    have hα_real : ∀ p k, α p k =
        (((if k = 0 then (1 : ℝ) else if k = 1 then 0 else (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))) : ℝ) : ℂ) := by
      intro p k; dsimp [α]; split_ifs <;> simp
    have hterm_eq : ∀ d ∈ (Ioc 0 ⌊X⌋₊).filter IsSquarefull,
        (1 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4) =
        (if IsSmooth S d then ∏ p ∈ S, α p (d.factorization p) else 0).re := by
      intro d hd
      rw [mem_filter, mem_Ioc] at hd
      have hsm : IsSmooth S d :=
        ⟨hd.1.1, fun p hp => Nat.mem_primesLE.2
          ⟨(Nat.le_of_dvd hd.1.1 (Nat.dvd_of_mem_primeFactors hp)).trans hd.1.2, Nat.prime_of_mem_primeFactors hp⟩⟩
      simp only [hsm, ite_true]
      simp_rw [hα_real, ← Complex.ofReal_prod, Complex.ofReal_re]
      have hsub : d.primeFactors ⊆ S := fun p hp => hsm.2 p hp
      rw [← Finset.prod_subset hsub (fun p _ hpnot => by
        have : d.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpnot)
        simp [this])]
      have hd_rpow : (d : ℝ) ^ ((3 : ℝ) / 4) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ ((3 : ℝ) / 4 * (d.factorization p : ℝ)) := by
        have hfac : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
          have h1 : ∏ p ∈ d.primeFactors, p ^ (d.factorization p) = d := by
            simpa [Nat.support_factorization, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hd.1.1.ne'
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
        refine Finset.prod_congr rfl fun p _ => by
          rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity), mul_comm]
      rw [hd_rpow, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hv2 : 2 ≤ d.factorization p := hd.2.2 p hp
      have hne0 : d.factorization p ≠ 0 := by omega
      have hne1 : d.factorization p ≠ 1 := by omega
      simp [hne0, hne1, one_div]
    have hre_nn : ∀ n : ℕ, 0 ≤ (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re := fun n => by
      split_ifs
      · simp_rw [hα_real, ← Complex.ofReal_prod, Complex.ofReal_re]
        exact Finset.prod_nonneg fun p _ => by split_ifs <;> positivity
      · simp
    have hre_summ : Summable (fun n : ℕ => (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re) :=
      Complex.reCLM.summable (Summable.of_norm hsm_norm)
    have hle_prod : ∑ d ∈ (Ioc 0 ⌊X⌋₊).filter IsSquarefull, (1 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4) ≤
        ‖∏ p ∈ S, ∑' k : ℕ, α p k‖ := by
      have hmap := Complex.reCLM.map_tsum (Summable.of_norm hsm_norm)
      change (∑' n : ℕ, if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re =
        ∑' n : ℕ, (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re at hmap
      rw [Finset.sum_congr rfl hterm_eq]
      calc _ ≤ ∑' n : ℕ, (if IsSmooth S n then ∏ p ∈ S, α p (n.factorization p) else 0).re :=
            hre_summ.sum_le_tsum _ (fun n _ => hre_nn n)
        _ = (∏ p ∈ S, ∑' k : ℕ, α p k).re := by rw [← hmap, hsm_eq]
        _ ≤ ‖∏ p ∈ S, ∑' k : ℕ, α p k‖ := Complex.re_le_norm _
    have hfac_bd : ∀ p ∈ S, ‖∑' k : ℕ, α p k‖ ≤ Real.exp (5 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      set r : ℝ := (p : ℝ) ^ (-(3 : ℝ) / 4)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
      have hr_le : r ≤ 3 / 5 := by
        have hr4 : r ^ 4 ≤ (3 / 5 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hp_pos.le,
            show -(3 : ℝ) / 4 * (4 : ℕ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
            Real.rpow_natCast]
          have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
          have h1 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith
          have h2 : ((p : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h1
          linarith [show (3 / 5 : ℝ) ^ 4 = 81 / 625 by norm_num]
        have hsq : (r ^ 2) ^ 2 ≤ ((3 / 5 : ℝ) ^ 2) ^ 2 := by linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring, show ((3 / 5 : ℝ) ^ 2) ^ 2 = (3 / 5 : ℝ) ^ 4 by ring]
        exact le_of_sq_le_sq (le_of_sq_le_sq hsq (by norm_num)) (by norm_num)
      have h1 : ‖∑' k : ℕ, α p k‖ ≤ 1 + r ^ 2 / (1 - r) := by
        refine (norm_tsum_le_tsum_norm (hα_sum p hp)).trans ?_
        rw [(hα_sum p hp).tsum_eq_zero_add, ((summable_nat_add_iff 1).2 (hα_sum p hp)).tsum_eq_zero_add]
        have h0 : ‖α p 0‖ = 1 := by simp [α]
        have h1' : ‖α p 1‖ = 0 := by simp [α]
        rw [h0, h1', zero_add]
        have hterm : ∀ k : ℕ, ‖α p (k + 2)‖ = r ^ 2 * r ^ k := fun k => by
          dsimp [α, r]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ k, ← Real.rpow_mul hp_pos.le,
            ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos, one_div, ← Real.rpow_neg hp_pos.le]
          congr 1; push_cast; ring
        simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith : r < 1)]
        ring_nf; rfl
      have hr2_eq : r ^ 2 = 1 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          show -(3 : ℝ) / 4 * (2 : ℕ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hp_pos.le, one_div]
      refine h1.trans ?_
      have hinv : (1 - r)⁻¹ ≤ 5 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hbound : r ^ 2 / (1 - r) ≤ 5 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hr2_eq, div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ ((3 : ℝ) / 2))
        linarith [show (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) * 5 = 5 / (p : ℝ) ^ ((3 : ℝ) / 2) by ring]
      linarith [Real.add_one_le_exp (5 / (p : ℝ) ^ ((3 : ℝ) / 2))]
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
              = 2 * (√(k : ℝ) - √((k - 1 : ℕ) : ℝ)) / (√((k - 1 : ℕ) : ℝ) * √(k : ℝ)) := by field_simp [hne1, hne2]
            _ = 2 / (√((k - 1 : ℕ) : ℝ) * √(k : ℝ) * (√(k : ℝ) + √((k - 1 : ℕ) : ℝ))) := by rw [hdiff]; field_simp [hne1, hne2, hne3]
        rw [hrhs]
        have hk32 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * √(k : ℝ) := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        have hden : √((k - 1 : ℕ) : ℝ) * √(k : ℝ) * (√(k : ℝ) + √((k - 1 : ℕ) : ℝ)) ≤ 2 * ((k : ℝ) * √(k : ℝ)) := by
          have hle : √((k - 1 : ℕ) : ℝ) ≤ √(k : ℝ) := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
          have hsq : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          have h1 : √((k - 1 : ℕ) : ℝ) * √(k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.sqrt_nonneg (k : ℝ)]
          have h2 : √(k : ℝ) + √((k - 1 : ℕ) : ℝ) ≤ 2 * √(k : ℝ) := by linarith
          linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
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
  calc ∑ n ∈ Ioc 0 ⌊X⌋₊, (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ)) ^ 2
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, 64 * ((sqPart n : ℝ) ^ ((1 : ℝ) / 4)) := Finset.sum_le_sum hterm_le
    _ = 64 * ∑ n ∈ Ioc 0 ⌊X⌋₊, ((sqPart n : ℝ) ^ ((1 : ℝ) / 4)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 64 * (X * ∑ d ∈ (Ioc 0 ⌊X⌋₊).filter IsSquarefull, (1 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hgroup (by norm_num)
    _ ≤ 64 * (X * Real.exp 15) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsf_sum hX_pos.le) (by norm_num)
    _ = 64 * Real.exp 15 * X := by ring

/-! ### Section 4: Unconditional Ruzsa Variance Lower Bound -/

set_option maxHeartbeats 800000 in
/-- **Ruzsa's Variance Lower Bound (Full Untruncated Form)** for strongly additive functions:
there exists an absolute constant `C_R > 0` such that for every strongly additive `z : ℕ → ℝ`,
every `X ≥ 2`, and every shift `a : ℝ`, there exists `λ : ℝ` with
`λ ^ 2 + ∑_{p ≤ X} (z p - λ * log p) ^ 2 / p ≤ C_R * (X⁻¹ * ∑_{n ∈ Ioc 0 ⌊X⌋₊} (z n - a) ^ 2)`. -/
theorem ruzsa_variance_lower_stronglyAdditive :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (z : ℕ → ℝ), IsStronglyAdditive z →
      ∀ {X : ℝ}, 2 ≤ X → ∀ a : ℝ,
        ∃ lam : ℝ,
          lam ^ 2 + ∑ p ∈ Nat.primesLE ⌊X⌋₊, (z p - lam * log (p : ℝ)) ^ 2 / (p : ℝ) ≤
            C_R * ((∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2) / X) := by
  obtain ⟨U, hU_pos, C, hC_pos, hHalasz⟩ := halasz_multiplicative_exists_shift
  obtain ⟨K0, hK0_pos, hAlpha⟩ := abs_le_div_log_of_sum_one_sub_cos_log hU_pos (by positivity : 0 ≤ 10 * C)
  set C3 : ℝ := 2 * C + 153 * K0 ^ 2
  have hC3_pos : 0 < C3 := by positivity
  set K_big : ℝ := 10 * C3
  obtain ⟨c_s, hc_s_pos, hSieve⟩ := erdos_ruzsa_small_sieve K_big (by positivity)
  -- Explicit constant assembly
  set C_tr : ℝ := 160 * C3
  set C5 : ℝ := 4 * (1 + 320 * C_tr + 16 * U ^ 2 * 64 * Real.exp 15 + 16 * U ^ 2 * 32)
  set C6 : ℝ := 2 * C5 * (1 + 1 / c_s)
  set C_R : ℝ := max 10 (16 * U ^ 2 + C_tr + C6 / c_s)
  refine ⟨C_R, by positivity, ?_⟩
  intro z hz X hX a
  have hX_pos : 0 < X := by linarith
  set V : ℝ := (∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2) / X
  have hV_nn : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX_pos.le
  -- Case 0: `V = 0`
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · refine ⟨0, ?_⟩
    have hsum0 : ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2 = 0 := by
      have := (div_eq_zero_iff.1 hV0.symm).resolve_right hX_pos.ne'
      exact this
    have hall : ∀ n ∈ Ioc 0 ⌊X⌋₊, z n = a := fun n hn => by
      have h1 : (z n - a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsum0 n hn
      linarith [sq_eq_zero_iff.1 h1]
    have h1mem : 1 ∈ Ioc 0 ⌊X⌋₊ := mem_Ioc.2 ⟨Nat.one_pos, Nat.floor_pos.2 (by linarith)⟩
    have ha0 : a = 0 := by
      have := hall 1 h1mem
      rw [hz.isAdditive.map_one] at this; exact this.symm
    have hzp0 : ∀ p ∈ Nat.primesLE ⌊X⌋₊, z p = 0 := fun p hp => by
      have hpmem : p ∈ Ioc 0 ⌊X⌋₊ := mem_Ioc.2 ⟨(Nat.mem_primesLE.1 hp).2.pos, (Nat.mem_primesLE.1 hp).1⟩
      rw [hall p hpmem, ha0]
    have hsum_z0 : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (z p - 0 * log (p : ℝ)) ^ 2 / (p : ℝ) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hzp0 p hp]; ring
    rw [hsum_z0, ← hV0]; norm_num
  -- Case 1: `2 ≤ X < 4` — handle `⌊X⌋₊ ∈ {2, 3}` directly with `lam = 0`!
  by_cases hX4 : X < 4
  · refine ⟨0, ?_⟩
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, zero_add]
    have h1mem : 1 ∈ Ioc 0 ⌊X⌋₊ := mem_Ioc.2 ⟨Nat.one_pos, Nat.floor_pos.2 (by linarith)⟩
    have h2mem : 2 ∈ Ioc 0 ⌊X⌋₊ := mem_Ioc.2 ⟨by omega, (Nat.le_floor_iff hX_pos.le).2 (by norm_num; linarith)⟩
    have hcard_le3 : ⌊X⌋₊ ≤ 3 := by
      have hlt : ⌊X⌋₊ < 4 := (Nat.floor_lt hX_pos.le).2 hX4
      omega
    have hpr_sub : Nat.primesLE ⌊X⌋₊ ⊆ ({2, 3} : Finset ℕ) := fun p hp => by
      rw [Nat.mem_primesLE] at hp
      have := hp.2.two_le
      simp only [mem_insert, mem_singleton]; omega
    have hterm_le : ∀ p ∈ Nat.primesLE ⌊X⌋₊, (z p) ^ 2 / (p : ℝ) ≤ 4 * (∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2) / X := by
      intro p hp
      have hp_mem : p ∈ Ioc 0 ⌊X⌋₊ := mem_Ioc.2 ⟨(Nat.mem_primesLE.1 hp).2.pos, (Nat.mem_primesLE.1 hp).1⟩
      have hp_ne1 : p ≠ 1 := (Nat.mem_primesLE.1 hp).2.ne_one
      have hsub12 : ({1, p} : Finset ℕ) ⊆ Ioc 0 ⌊X⌋₊ := by
        intro n hn; simp only [mem_insert, mem_singleton] at hn
        rcases hn with rfl | rfl <;> assumption
      have hsum_ge : a ^ 2 + (z p - a) ^ 2 ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2 := by
        have hpair : ∑ n ∈ ({1, p} : Finset ℕ), (z n - a) ^ 2 = a ^ 2 + (z p - a) ^ 2 := by
          rw [Finset.sum_pair hp_ne1.symm, hz.isAdditive.map_one]; ring
        rw [← hpair]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub12 fun _ _ _ => sq_nonneg _
      have hzp_sq : (z p) ^ 2 ≤ 2 * (a ^ 2 + (z p - a) ^ 2) := by nlinarith [sq_nonneg (z p - 2 * a)]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
      calc (z p) ^ 2 / (p : ℝ) ≤ (z p) ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hp2
        _ ≤ a ^ 2 + (z p - a) ^ 2 := by linarith
        _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2 := hsum_ge
        _ ≤ 4 * (∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2) / X := by
            have hS_nn : 0 ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            rw [le_div_iff₀ hX_pos]; nlinarith
    have hcard_pr : ((Nat.primesLE ⌊X⌋₊).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card hpr_sub).trans (by decide)
    calc ∑ p ∈ Nat.primesLE ⌊X⌋₊, (z p) ^ 2 / (p : ℝ)
        ≤ ∑ _p ∈ Nat.primesLE ⌊X⌋₊, (4 * (∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2) / X) := Finset.sum_le_sum hterm_le
      _ = ((Nat.primesLE ⌊X⌋₊).card : ℝ) * (4 * V) := by simp [V, mul_div_assoc]
      _ ≤ 2 * (4 * V) := mul_le_mul_of_nonneg_right hcard_pr (by positivity)
      _ = 8 * V := by ring
      _ ≤ C_R * V := mul_le_mul_of_nonneg_right (by linarith [le_max_left (10 : ℝ) (16 * U ^ 2 + C_tr + C6 / c_s)]) hV_nn
  -- Case 2: `4 ≤ X` and `0 < V`!
  push Not at hX4
  set σ : ℝ := √V
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hV_pos
  have hσ_sq : σ ^ 2 = V := Real.sq_sqrt hV_nn
  set T : ℝ := 1 / (4 * σ)
  have hT_pos : 0 < T := by positivity
  -- Step 1: For every `t ∈ [0, T]`, `g_t(n) = exp(I t z(n))` satisfies `‖∑_{n ≤ X} g_t n‖ / X ≥ 1/2`
  have hmean_ge : ∀ t ∈ Set.Icc 0 T,
      (1 / 2 : ℝ) ≤ ‖∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp (Complex.I * ((t * z n : ℝ) : ℂ))‖ / X := by
    intro t ht
    have hshift : ‖∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp (Complex.I * ((t * z n : ℝ) : ℂ))‖ =
        ‖∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp (Complex.I * ((t * (z n - a) : ℝ) : ℂ))‖ := by
      have hfactor : ∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp (Complex.I * ((t * z n : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) *
            ∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp (Complex.I * ((t * (z n - a) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfactor, norm_mul]
      have h1 : ‖Complex.exp (Complex.I * ((t * a : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [h1, one_mul]
    rw [hshift]
    have hre_ge : ∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * (z n - a)) ≤
        ‖∑ n ∈ Ioc 0 ⌊X⌋₊, Complex.exp (Complex.I * ((t * (z n - a) : ℝ) : ℂ))‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.re_sum]
      refine le_of_eq (Finset.sum_congr rfl fun n _ => ?_)
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos,
        Complex.ofReal_re, ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
    have hcos_lb : (⌊X⌋₊ : ℝ) - (t ^ 2 / 2) * ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2 ≤
        ∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * (z n - a)) := by
      have hpt : ∀ n ∈ Ioc 0 ⌊X⌋₊, 1 - (t ^ 2 / 2) * (z n - a) ^ 2 ≤ Real.cos (t * (z n - a)) := fun n _ => by
        have := one_sub_cos_le_half_sq (t * (z n - a))
        rw [mul_pow] at this; linarith
      calc (⌊X⌋₊ : ℝ) - (t ^ 2 / 2) * ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2
          = ∑ n ∈ Ioc 0 ⌊X⌋₊, (1 - (t ^ 2 / 2) * (z n - a) ^ 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
              nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, Real.cos (t * (z n - a)) := Finset.sum_le_sum hpt
    have hfl_ge : (3 / 4 : ℝ) * X ≤ (⌊X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one X; linarith
    have ht2V : t ^ 2 * V ≤ 1 / 16 := by
      have ht_le : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      have hT2V : T ^ 2 * V = 1 / 16 := by
        dsimp [T]; rw [← hσ_sq]; field_simp [hσ_pos.ne']; ring
      nlinarith
    rw [le_div_iff₀ hX_pos]
    have hsum_eq : ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2 = V * X := by
      dsimp [V]; field_simp [hX_pos.ne']
    rw [hsum_eq] at hcos_lb
    nlinarith
  -- Step 2: Apply `halasz_multiplicative_exists_shift` to obtain `u : ℝ → ℝ` on `[0, T]`
  have hex_u : ∀ t ∈ Set.Icc 0 T, ∃ u ∈ Set.Icc (-U) U,
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * z p - u * log (p : ℝ))) / (p : ℝ) ≤ C := by
    intro t ht
    let g : ℕ → ℂ := fun n => Complex.exp (Complex.I * ((t * z n : ℝ) : ℂ))
    have hg1 : g 1 = 1 := by simp [g, hz.isAdditive.map_one]
    have hg_mul : ∀ a b, 0 < a → 0 < b → a.Coprime b → g (a * b) = g a * g b := fun a b ha hb hcop => by
      dsimp [g]; rw [hz.isAdditive a b ha hb hcop, ← Complex.exp_add]; congr 1; push_cast; ring
    have hg_le : ∀ n, ‖g n‖ ≤ 1 := fun n => by dsimp [g]; rw [Complex.norm_exp]; simp [Complex.mul_re]
    obtain ⟨u, hu, hsum⟩ := hHalasz g hg1 hg_mul hg_le X (by linarith) (hmean_ge t ht)
    refine ⟨u, hu, hsum.trans_eq' (Finset.sum_congr rfl fun p hp => ?_)⟩
    congr 1; congr 1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos
    have hcpow : (p : ℂ) ^ (-(Complex.I * (u : ℂ))) = Complex.exp (Complex.I * ((-(u * log (p : ℝ)) : ℝ) : ℂ)) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hp_pos.ne'),
        ← Complex.ofReal_log hp_pos.le]; congr 1; push_cast; ring
    dsimp [g]; rw [hcpow, ← Complex.exp_add,
      show Complex.I * ((t * z p : ℝ) : ℂ) + Complex.I * ((-(u * log (p : ℝ)) : ℝ) : ℂ) =
        (((t * z p - u * log (p : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
  -- Choose `u(t)` via Classical.choose with `u(0) = 0`
  let u : ℝ → ℝ := fun t =>
    if h0 : t = 0 then 0
    else if ht : t ∈ Set.Icc 0 T then Classical.choose (hex_u t ht)
    else 0
  have hu0 : u 0 = 0 := by simp [u]
  have hu_bd : ∀ t ∈ Set.Icc 0 T, |u t| ≤ U := fun t ht => by
    dsimp [u]; split_ifs with h0
    · rw [abs_zero]; exact hU_pos.le
    · exact abs_le.2 (Classical.choose_spec (hex_u t ht)).1
  have hu_sum : ∀ t ∈ Set.Icc 0 T,
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * z p - u t * log (p : ℝ))) / (p : ℝ) ≤ C := fun t ht => by
    dsimp [u]; split_ifs with h0
    · subst h0; simp [hC_pos.le]
    · exact (Classical.choose_spec (hex_u t ht)).2
  -- Step 3: Approximate additivity `|u(x + y) - u x - u y| ≤ K0 / log X` via cosine triangle inequality + `hAlpha`
  have hu_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ T → |u (x + y) - u x - u y| ≤ K0 / log X := by
    intro x y hx hy hxy
    have hx_mem : x ∈ Set.Icc 0 T := ⟨hx, by linarith⟩
    have hy_mem : y ∈ Set.Icc 0 T := ⟨hy, by linarith⟩
    have hxy_mem : x + y ∈ Set.Icc 0 T := ⟨by linarith, hxy⟩
    set α : ℝ := u (x + y) - u x - u y
    have hα_bd : |α| ≤ 3 * U := by
      dsimp [α]
      calc |u (x + y) - u x - u y| ≤ |u (x + y) - u x| + |u y| := abs_sub _ _
        _ ≤ (|u (x + y)| + |u x|) + |u y| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ (U + U) + U := add_le_add (add_le_add (hu_bd _ hxy_mem) (hu_bd _ hx_mem)) (hu_bd _ hy_mem)
        _ = 3 * U := by ring
    have hcos_sum : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (α * log (p : ℝ))) / (p : ℝ) ≤ 10 * C := by
      have hpt : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
          (1 - Real.cos (α * log (p : ℝ))) / (p : ℝ) ≤
          4 * ((1 - Real.cos (x * z p - u x * log (p : ℝ))) / (p : ℝ)) +
          4 * ((1 - Real.cos (y * z p - u y * log (p : ℝ))) / (p : ℝ)) +
          2 * ((1 - Real.cos ((x + y) * z p - u (x + y) * log (p : ℝ))) / (p : ℝ)) := by
        intro p hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos
        have hangle : α * log (p : ℝ) =
            ((x * z p - u x * log (p : ℝ)) + (y * z p - u y * log (p : ℝ))) +
            (-((x + y) * z p - u (x + y) * log (p : ℝ))) := by dsimp [α]; ring
        have h1 := one_sub_cos_add_le
          ((x * z p - u x * log (p : ℝ)) + (y * z p - u y * log (p : ℝ)))
          (-((x + y) * z p - u (x + y) * log (p : ℝ)))
        have h2 := one_sub_cos_add_le (x * z p - u x * log (p : ℝ)) (y * z p - u y * log (p : ℝ))
        rw [← hangle, Real.cos_neg] at h1
        have hnum : 1 - Real.cos (α * log (p : ℝ)) ≤
            4 * (1 - Real.cos (x * z p - u x * log (p : ℝ))) +
            4 * (1 - Real.cos (y * z p - u y * log (p : ℝ))) +
            2 * (1 - Real.cos ((x + y) * z p - u (x + y) * log (p : ℝ))) := by linarith
        have hdiv := div_le_div_of_nonneg_right hnum hp_pos.le
        linarith [show (4 * (1 - Real.cos (x * z p - u x * log (p : ℝ))) +
            4 * (1 - Real.cos (y * z p - u y * log (p : ℝ))) +
            2 * (1 - Real.cos ((x + y) * z p - u (x + y) * log (p : ℝ)))) / (p : ℝ) =
          4 * ((1 - Real.cos (x * z p - u x * log (p : ℝ))) / (p : ℝ)) +
          4 * ((1 - Real.cos (y * z p - u y * log (p : ℝ))) / (p : ℝ)) +
          2 * ((1 - Real.cos ((x + y) * z p - u (x + y) * log (p : ℝ))) / (p : ℝ)) by ring]
      calc ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (α * log (p : ℝ))) / (p : ℝ)
          ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊,
              (4 * ((1 - Real.cos (x * z p - u x * log (p : ℝ))) / (p : ℝ)) +
               4 * ((1 - Real.cos (y * z p - u y * log (p : ℝ))) / (p : ℝ)) +
               2 * ((1 - Real.cos ((x + y) * z p - u (x + y) * log (p : ℝ))) / (p : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = 4 * (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (x * z p - u x * log (p : ℝ))) / (p : ℝ)) +
            4 * (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (y * z p - u y * log (p : ℝ))) / (p : ℝ)) +
            2 * (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos ((x + y) * z p - u (x + y) * log (p : ℝ))) / (p : ℝ)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 4 * C + 4 * C + 2 * C := by linarith [hu_sum x hx_mem, hu_sum y hy_mem, hu_sum (x + y) hxy_mem]
        _ = 10 * C := by ring
    exact hAlpha hX4 hα_bd hcos_sum
  -- Step 4: Hyers–Ulam linearization `lam := u T / T`, `|u t - lam * t| ≤ 3 * K0 / log X`!
  set lam : ℝ := u T / T
  have hlogX_pos : 0 < log X := Real.log_pos (by linarith)
  have hHU := hyers_ulam_Icc hT_pos (div_nonneg hK0_pos.le hlogX_pos.le) u hu0 hu_bd hu_add
  have hlam_sq : lam ^ 2 ≤ 16 * U ^ 2 * V := by
    have h1 : |lam| ≤ 4 * U * σ := by
      dsimp [lam, T]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * σ)), div_div_eq_mul_div, div_one]
      have := hu_bd T ⟨hT_pos.le, le_rfl⟩
      have hmul := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 4 * σ)
      linarith [show U * (4 * σ) = 4 * U * σ by ring]
    have h2 := pow_le_pow_left₀ (abs_nonneg lam) h1 2
    rw [sq_abs] at h2
    nlinarith [hσ_sq]
  -- Step 5: Uniform bound `∑_{p ≤ X} (1 - cos(t * v_p)) / p ≤ C3` for all `t ∈ [0, T]`, then average over `t`!
  let v : ℕ → ℝ := fun p => z p - lam * log (p : ℝ)
  have hv_cos : ∀ t ∈ Set.Icc 0 T, ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * v p)) / (p : ℝ) ≤ C3 := by
    intro t ht
    have hlog_ge1 : 1 ≤ log X := by
      have hlog4 : (1 : ℝ) ≤ log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith [half_le_log_two]
      exact hlog4.trans (Real.log_le_log (by norm_num) hX4)
    have hm1 := (abs_le.1 (mertens_first (x := X) (by linarith))).2
    have hsum_log2 : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 17 * (log X) ^ 2 := by
      calc ∑ p ∈ Nat.primesLE ⌊X⌋₊, (log (p : ℝ)) ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, log X * (log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos
            have hp_leX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).1 (Nat.mem_primesLE.1 hp).1
            have hlp_le : log (p : ℝ) ≤ log X := Real.log_le_log hp_pos hp_leX
            rw [sq, mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hlp_le (div_nonneg (log_natCast_nonneg p) hp_pos.le)
        _ = log X * ∑ p ∈ Nat.primesLE ⌊X⌋₊, log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ log X * (log X + 16) := mul_le_mul_of_nonneg_left (by linarith) hlogX_pos.le
        _ ≤ 17 * (log X) ^ 2 := by nlinarith
    have hpt : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
        (1 - Real.cos (t * v p)) / (p : ℝ) ≤
        2 * ((1 - Real.cos (t * z p - u t * log (p : ℝ))) / (p : ℝ)) +
        (9 * K0 ^ 2 / (log X) ^ 2) * ((log (p : ℝ)) ^ 2 / (p : ℝ)) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos
      have hangle : t * v p = (t * z p - u t * log (p : ℝ)) + (u t - lam * t) * log (p : ℝ) := by
        dsimp [v]; ring
      have h1 := one_sub_cos_add_le (t * z p - u t * log (p : ℝ)) ((u t - lam * t) * log (p : ℝ))
      rw [← hangle] at h1
      have h2 := one_sub_cos_le_half_sq ((u t - lam * t) * log (p : ℝ))
      have h3 : (u t - lam * t) ^ 2 ≤ 9 * K0 ^ 2 / (log X) ^ 2 := by
        have hhu := hHU t ht
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hhu 2
        rw [sq_abs] at hsq
        linarith [show (3 * (K0 / log X)) ^ 2 = 9 * K0 ^ 2 / (log X) ^ 2 by ring]
      have h4 : 2 * (1 - Real.cos ((u t - lam * t) * log (p : ℝ))) ≤
          (9 * K0 ^ 2 / (log X) ^ 2) * (log (p : ℝ)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right h3 (sq_nonneg (log (p : ℝ)))
        rw [mul_pow] at h2; linarith
      have hdiv := div_le_div_of_nonneg_right (show 1 - Real.cos (t * v p) ≤
          2 * (1 - Real.cos (t * z p - u t * log (p : ℝ))) +
          (9 * K0 ^ 2 / (log X) ^ 2) * (log (p : ℝ)) ^ 2 by linarith) hp_pos.le
      linarith [show (2 * (1 - Real.cos (t * z p - u t * log (p : ℝ))) +
          (9 * K0 ^ 2 / (log X) ^ 2) * (log (p : ℝ)) ^ 2) / (p : ℝ) =
        2 * ((1 - Real.cos (t * z p - u t * log (p : ℝ))) / (p : ℝ)) +
        (9 * K0 ^ 2 / (log X) ^ 2) * ((log (p : ℝ)) ^ 2 / (p : ℝ)) by ring]
    calc ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * v p)) / (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (2 * ((1 - Real.cos (t * z p - u t * log (p : ℝ))) / (p : ℝ)) +
            (9 * K0 ^ 2 / (log X) ^ 2) * ((log (p : ℝ)) ^ 2 / (p : ℝ))) := Finset.sum_le_sum hpt
      _ = 2 * (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * z p - u t * log (p : ℝ))) / (p : ℝ)) +
          (9 * K0 ^ 2 / (log X) ^ 2) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (log (p : ℝ)) ^ 2 / (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * C + (9 * K0 ^ 2 / (log X) ^ 2) * (17 * (log X) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hu_sum t ht) (by norm_num))
            (mul_le_mul_of_nonneg_left hsum_log2 (by positivity))
      _ = C3 := by dsimp [C3]; field_simp [hlogX_pos.ne']; ring
  -- Integrate `hv_cos` over `t ∈ [0, T]` to obtain the truncated prime bound!
  have htrunc : ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((v p) ^ 2) (16 * V) / (p : ℝ) ≤ C_tr * V := by
    have hint_le : (1 / T) * ∫ t in (0 : ℝ)..T,
        (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * v p)) / (p : ℝ)) ≤ C3 := by
      have h1 : ∫ t in (0 : ℝ)..T, (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * v p)) / (p : ℝ)) ≤
          ∫ _t in (0 : ℝ)..T, C3 :=
        intervalIntegral.integral_mono_on hT_pos.le
          ((by fun_prop : Continuous fun t => ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * v p)) / (p : ℝ)).intervalIntegrable 0 T)
          intervalIntegrable_const hv_cos
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / T)
      have hcancel : (1 / T) * (T * C3) = C3 := by field_simp [hT_pos.ne']
      linarith
    have hsum_int : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℝ),
        (∀ p ∈ s, Continuous (F p)) →
        ∫ t in (0 : ℝ)..T, (∑ p ∈ s, F p t) = ∑ p ∈ s, ∫ t in (0 : ℝ)..T, F p t := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simp
      | @insert q s hqs ih =>
        have hq : Continuous (F q) := hF q (mem_insert_self q s)
        have hF' : ∀ p ∈ s, Continuous (F p) := fun p hp => hF p (mem_insert_of_mem hp)
        have hs : Continuous (fun t => ∑ p ∈ s, F p t) := by fun_prop
        simp_rw [Finset.sum_insert hqs]
        rw [intervalIntegral.integral_add (hq.intervalIntegrable 0 T) (hs.intervalIntegrable 0 T),
          ih (fun p hp => hF p (mem_insert_of_mem hp))]
    have hswap : (1 / T) * ∫ t in (0 : ℝ)..T,
        (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - Real.cos (t * v p)) / (p : ℝ)) =
        ∑ p ∈ Nat.primesLE ⌊X⌋₊, ((1 / T) * ∫ t in (0 : ℝ)..T, (1 - Real.cos (t * v p))) / (p : ℝ) := by
      rw [hsum_int _ _ (fun p _ => by fun_prop), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_div]; ring
    rw [hswap] at hint_le
    have hmin_le : ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((T * v p) ^ 2) 1 / (p : ℝ) ≤ 10 * C3 := by
      have h1 : (1 / 10 : ℝ) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((T * v p) ^ 2) 1 / (p : ℝ) ≤ C3 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun p hp => ?_).trans hint_le
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (avg_one_sub_cos_ge hT_pos (v p)) hp_pos.le
      linarith
    -- Multiply by `1 / T² = 16 * V`!
    have hT2 : 1 / T ^ 2 = 16 * V := by dsimp [T]; rw [← hσ_sq]; field_simp [hσ_pos.ne']; ring
    have hscale : ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((v p) ^ 2) (16 * V) / (p : ℝ) =
        (16 * V) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((T * v p) ^ 2) 1 / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hterm_min : 16 * V * min ((T * v p) ^ 2) 1 = min ((v p) ^ 2) (16 * V) := by
        rw [mul_min_of_nonneg ((T * v p) ^ 2) 1 (by positivity : (0 : ℝ) ≤ 16 * V), mul_one,
          ← hT2, mul_pow]
        congr 1; field_simp [hT_pos.ne']
      rw [← hterm_min, mul_div_assoc]
    rw [hscale]
    have hmul := mul_le_mul_of_nonneg_left hmin_le (by positivity : (0 : ℝ) ≤ 16 * V)
    dsimp [C_tr]; linarith
  -- Step 6: Untruncation via `erdos_ruzsa_small_sieve` + `turan_kubilius_stronglyAdditive`!
  set Pbig : Finset ℕ := (Nat.primesLE ⌊X⌋₊).filter (fun p => 16 * V < (v p) ^ 2)
  set Psmall : Finset ℕ := (Nat.primesLE ⌊X⌋₊).filter (fun p => ¬ 16 * V < (v p) ^ 2)
  have hPbig_pr : ∀ p ∈ Pbig, p.Prime := fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  have hPbig_sum_inv : ∑ p ∈ Pbig, (1 : ℝ) / p ≤ K_big := by
    have h1 : (16 * V) * ∑ p ∈ Pbig, (1 : ℝ) / p ≤ C_tr * V := by
      rw [Finset.mul_sum]
      calc ∑ p ∈ Pbig, (16 * V) * ((1 : ℝ) / p)
          = ∑ p ∈ Pbig, min ((v p) ^ 2) (16 * V) / (p : ℝ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [min_eq_right (mem_filter.1 hp).2.le]; ring
        _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((v p) ^ 2) (16 * V) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              div_nonneg (le_min (sq_nonneg _) (by positivity)) (Nat.cast_nonneg _)
        _ ≤ C_tr * V := htrunc
    have h16V : 0 < 16 * V := by positivity
    have hdiv := (le_div_iff₀' h16V).2 h1
    have hsimp : C_tr * V / (16 * V) = K_big := by dsimp [C_tr, K_big]; field_simp [hV_pos.ne']; ring
    linarith
  have hPsmall_sum : ∑ p ∈ Psmall, (v p) ^ 2 / (p : ℝ) ≤ C_tr * V := by
    calc ∑ p ∈ Psmall, (v p) ^ 2 / (p : ℝ)
        = ∑ p ∈ Psmall, min ((v p) ^ 2) (16 * V) / (p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hle : (v p) ^ 2 ≤ 16 * V := le_of_not_gt (mem_filter.1 hp).2
          rw [min_eq_left hle]
      _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((v p) ^ 2) (16 * V) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            div_nonneg (le_min (sq_nonneg _) (by positivity)) (Nat.cast_nonneg _)
      _ ≤ C_tr * V := htrunc
  -- Split strongly additive `z_small` and `z_big` supported on `Psmall` and `Pbig`!
  let zSmall : ℕ → ℝ := fun n => if n = 0 then 0 else ∑ p ∈ n.primeFactors, if p ∈ Psmall then v p else 0
  let zBig : ℕ → ℝ := fun n => if n = 0 then 0 else ∑ p ∈ n.primeFactors, if p ∈ Pbig then v p else 0
  have hzSmall_sa : IsStronglyAdditive zSmall := by
    intro n hn
    dsimp [zSmall]
    simp only [hn.ne', ite_false]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hmem : p ∈ Psmall <;> simp [hpr.ne_zero, hpr.primeFactors, hmem]
  -- Decompose `z n - a` for `n ∈ Ioc 0 ⌊X⌋₊` into `zBig n - c + (zSmall n - μs) + λ (∑_{p ∣ n} log p - log n) + λ (log n - log X)`!
  set μs : ℝ := primeCenter zSmall X
  set c : ℝ := a - μs - lam * log X
  have hdecomp_n : ∀ n ∈ Ioc 0 ⌊X⌋₊,
      zBig n - c = (z n - a) - (zSmall n - μs) + lam * (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ)) +
        lam * log (X / (n : ℝ)) := by
    intro n hn
    rw [mem_Ioc] at hn
    have hsub : n.primeFactors ⊆ Nat.primesLE ⌊X⌋₊ := fun p hp =>
      Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd hn.1 (Nat.dvd_of_mem_primeFactors hp)).trans hn.2, Nat.prime_of_mem_primeFactors hp⟩
    have hz_eq : z n = ∑ p ∈ n.primeFactors, z p := hz n hn.1
    have hsplit_v : zSmall n + zBig n = z n - lam * ∑ p ∈ n.primeFactors, log (p : ℝ) := by
      dsimp [zSmall, zBig]; simp only [hn.1.ne', ite_false, ← Finset.sum_add_distrib]
      have hpt : ∀ p ∈ n.primeFactors, (if p ∈ Psmall then v p else 0) + (if p ∈ Pbig then v p else 0) = v p := by
        intro p hp
        have hp_in : p ∈ Nat.primesLE ⌊X⌋₊ := hsub hp
        by_cases hgt : 16 * V < (v p) ^ 2
        · have hb : p ∈ Pbig := mem_filter.2 ⟨hp_in, hgt⟩
          have hs : p ∉ Psmall := fun h => (mem_filter.1 h).2 hgt
          simp [hb, hs]
        · have hs : p ∈ Psmall := mem_filter.2 ⟨hp_in, hgt⟩
          have hb : p ∉ Pbig := fun h => hgt (mem_filter.1 h).2
          simp [hb, hs]
      rw [Finset.sum_congr rfl hpt]
      dsimp [v]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz_eq]
    have hlog_div : log (X / (n : ℝ)) = log X - log (n : ℝ) :=
      Real.log_div hX_pos.ne' (by exact_mod_cast hn.1.ne')
    rw [hlog_div]; dsimp [c]; linarith
  -- Bound `∑_{n ≤ X} (zBig n - c)² / X ≤ C5 * V` using `(a1 + a2 + a3 + a4)² ≤ 4 (a1² + a2² + a3² + a4²)`!
  have hTK_small : (∑ n ∈ Ioc 0 ⌊X⌋₊, (zSmall n - μs) ^ 2) / X ≤ 320 * C_tr * V := by
    have htk := turan_kubilius_stronglyAdditive zSmall hzSmall_sa (by linarith : 2 ≤ X)
    have hpm : primeMoment zSmall X 2 ≤ C_tr * V := by
      dsimp [primeMoment]
      calc ∑ p ∈ Nat.primesLE ⌊X⌋₊, |zSmall p| ^ 2 / (p : ℝ)
          = ∑ p ∈ Psmall, (v p) ^ 2 / (p : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊X⌋₊) (fun p => ¬ 16 * V < (v p) ^ 2)]
            have hzero : ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p => ¬ ¬ 16 * V < (v p) ^ 2),
                |zSmall p| ^ 2 / (p : ℝ) = 0 := by
              refine Finset.sum_eq_zero fun p hp => ?_
              have hpr := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
              have hnot : p ∉ Psmall := fun h => (mem_filter.1 hp).2 (mem_filter.1 h).2
              have hzp : zSmall p = 0 := by dsimp [zSmall]; simp [hpr.ne_zero, hpr.primeFactors, hnot]
              simp [hzp]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpr := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
            have hzp : zSmall p = v p := by dsimp [zSmall]; simp [hpr.ne_zero, hpr.primeFactors, hp]
            rw [hzp, sq_abs]
        _ ≤ C_tr * V := hPsmall_sum
    have him : initialMean (fun n => (zSmall n - μs) ^ 2) X =
        (∑ n ∈ Ioc 0 ⌊X⌋₊, (zSmall n - μs) ^ 2) / X := rfl
    rw [← him]; exact htk.trans (by nlinarith)
  have hzBig_shift_L2 : (∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n - c) ^ 2) / X ≤ C5 * V := by
    have hpt4 : ∀ n ∈ Ioc 0 ⌊X⌋₊,
        (zBig n - c) ^ 2 ≤ 4 * (z n - a) ^ 2 + 4 * (zSmall n - μs) ^ 2 +
          4 * lam ^ 2 * (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ)) ^ 2 +
          4 * lam ^ 2 * (log (X / (n : ℝ))) ^ 2 := by
      intro n hn
      rw [hdecomp_n n hn]
      set x1 := z n - a; set x2 := -(zSmall n - μs)
      set x3 := lam * (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ))
      set x4 := lam * log (X / (n : ℝ))
      have h4 : (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
        nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4),
          sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
      have hrew : x1 - (zSmall n - μs) + x3 + x4 = x1 + x2 + x3 + x4 := by dsimp [x2]; ring
      rw [hrew]
      have hx2 : x2 ^ 2 = (zSmall n - μs) ^ 2 := by dsimp [x2]; ring
      have hx3 : x3 ^ 2 = lam ^ 2 * (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ)) ^ 2 := by dsimp [x3]; ring
      have hx4 : x4 ^ 2 = lam ^ 2 * (log (X / (n : ℝ))) ^ 2 := by dsimp [x4]; ring
      linarith
    have hsum4 := Finset.sum_le_sum hpt4
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum4
    have hdiv := div_le_div_of_nonneg_right hsum4 hX_pos.le
    simp only [add_div, mul_div_assoc] at hdiv
    have hrad := div_le_div_of_nonneg_right (sum_log_sub_rad_sq_le (by linarith : 2 ≤ X)) hX_pos.le
    rw [mul_div_cancel_right₀ _ hX_pos.ne'] at hrad
    have hldiv := div_le_div_of_nonneg_right (sum_log_div_sq_le (by linarith : 2 ≤ X)) hX_pos.le
    rw [mul_div_cancel_right₀ _ hX_pos.ne'] at hldiv
    have hrad_mul : 4 * lam ^ 2 * ((∑ n ∈ Ioc 0 ⌊X⌋₊, (log (n : ℝ) - ∑ p ∈ n.primeFactors, log (p : ℝ)) ^ 2) / X) ≤
        4 * (16 * U ^ 2 * V) * (64 * Real.exp 15) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlam_sq (by norm_num)) hrad
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX_pos.le) (by positivity)
    have hldiv_mul : 4 * lam ^ 2 * ((∑ n ∈ Ioc 0 ⌊X⌋₊, (log (X / (n : ℝ))) ^ 2) / X) ≤
        4 * (16 * U ^ 2 * V) * 32 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlam_sq (by norm_num)) hldiv
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX_pos.le) (by positivity)
    have hV_def : (∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - a) ^ 2) / X = V := rfl
    have hC5_def : C5 * V = 4 * V + 4 * (320 * C_tr * V) +
        4 * (16 * U ^ 2 * V) * (64 * Real.exp 15) + 4 * (16 * U ^ 2 * V) * 32 := by
      dsimp [C5]; ring
    linarith only [hdiv, hTK_small, hrad_mul, hldiv_mul, hV_def, hC5_def]
  -- Bound `c²` using `erdos_ruzsa_small_sieve` on `N₀ = {n ≤ X | ∀ p ∈ Pbig, ¬ p ∣ n}` (where `zBig n = 0`)!
  have hc_sq : c ^ 2 ≤ (C5 / c_s) * V := by
    have hs := hSieve Pbig hPbig_pr hPbig_sum_inv X (by linarith)
    set N0 := (Ioc 0 ⌊X⌋₊).filter (fun n => ∀ p ∈ Pbig, ¬ p ∣ n)
    have hN0_zero : ∀ n ∈ N0, zBig n = 0 := fun n hn => by
      have hpos : 0 < n := (mem_Ioc.1 (mem_filter.1 hn).1).1
      dsimp [zBig]; simp only [hpos.ne', ite_false]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : p ∉ Pbig := fun hpb => (mem_filter.1 hn).2 p hpb (Nat.dvd_of_mem_primeFactors hp)
      simp [hnot]
    have hsum_N0 : (N0.card : ℝ) * c ^ 2 ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n - c) ^ 2 := by
      have h1 : ∑ n ∈ N0, (zBig n - c) ^ 2 = (N0.card : ℝ) * c ^ 2 := by
        have h2 : ∀ n ∈ N0, (zBig n - c) ^ 2 = c ^ 2 := fun n hn => by rw [hN0_zero n hn]; ring
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      rw [← h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hle_X : c_s * X * c ^ 2 ≤ C5 * V * X := by
      have h1 : c_s * X ≤ (N0.card : ℝ) := hs
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg c)
      have h3 : ∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n - c) ^ 2 ≤ C5 * V * X := (div_le_iff₀ hX_pos).1 hzBig_shift_L2
      linarith
    have hdiv := (le_div_iff₀ (mul_pos hc_s_pos hX_pos)).2 (show c ^ 2 * (c_s * X) ≤ C5 * V * X by linarith)
    have hsimp : C5 * V * X / (c_s * X) = (C5 / c_s) * V := by field_simp [hc_s_pos.ne', hX_pos.ne']
    linarith
  have hzBig_L2 : (∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n) ^ 2) / X ≤ C6 * V := by
    have hpt : ∀ n ∈ Ioc 0 ⌊X⌋₊, (zBig n) ^ 2 ≤ 2 * (zBig n - c) ^ 2 + 2 * c ^ 2 := fun n _ => by
      nlinarith [sq_nonneg (zBig n - 2 * c)]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hX_pos.le
    rw [add_div, mul_div_assoc] at hdiv
    have hfl_div : (⌊X⌋₊ : ℝ) * (2 * c ^ 2) / X ≤ 2 * c ^ 2 := by
      rw [div_le_iff₀ hX_pos]
      have hfl := Nat.floor_le hX_pos.le
      have := mul_le_mul_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ 2 * c ^ 2)
      linarith
    have htot : (∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n) ^ 2) / X ≤ 2 * (C5 * V) + 2 * ((C5 / c_s) * V) := by
      linarith only [hdiv, hzBig_shift_L2, hfl_div, hc_sq]
    have hC6_eq : 2 * (C5 * V) + 2 * ((C5 / c_s) * V) = C6 * V := by dsimp [C6]; ring
    linarith only [htot, hC6_eq]
  -- Finally, lower-bound `∑_{n ≤ X} (zBig n)²` over the pairwise disjoint sets `S_p = {p * m | m ≤ X / p, ∀ q ∈ Pbig, ¬ q ∣ m}`!
  have hPbig_sum : ∑ p ∈ Pbig, (v p) ^ 2 / (p : ℝ) ≤ (C6 / c_s) * V := by
    let Sp : ℕ → Finset ℕ := fun p =>
      ((Ioc 0 ⌊X / (p : ℝ)⌋₊).filter (fun m => ∀ q ∈ Pbig, ¬ q ∣ m)).image (fun m => p * m)
    have hSp_sub : ∀ p ∈ Pbig, Sp p ⊆ Ioc 0 ⌊X⌋₊ := fun p hp n hn => by
      rw [mem_image] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [mem_filter, mem_Ioc] at hm
      have hp_pos : 0 < p := (hPbig_pr p hp).pos
      rw [mem_Ioc]
      refine ⟨Nat.mul_pos hp_pos hm.1.1, (Nat.le_floor_iff hX_pos.le).2 ?_⟩
      have hm_le : (m : ℝ) ≤ X / (p : ℝ) := (Nat.le_floor_iff (by positivity)).1 hm.1.2
      have := (le_div_iff₀ (by exact_mod_cast hp_pos : (0 : ℝ) < p)).1 hm_le
      push_cast; linarith
    have hSp_val : ∀ p ∈ Pbig, ∀ n ∈ Sp p, zBig n = v p := fun p hp n hn => by
      rw [mem_image] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [mem_filter, mem_Ioc] at hm
      have hp_pr := hPbig_pr p hp
      have hpos : 0 < p * m := Nat.mul_pos hp_pr.pos hm.1.1
      dsimp [zBig]; simp only [hpos.ne', ite_false]
      have hp_mem : p ∈ (p * m).primeFactors :=
        Nat.mem_primeFactors.2 ⟨hp_pr, dvd_mul_right p m, hpos.ne'⟩
      rw [Finset.sum_eq_single p]
      · simp [hp]
      · intro q hq hqp
        have hq_not : q ∉ Pbig := fun hqb => by
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hq_dvd := Nat.dvd_of_mem_primeFactors hq
          rcases hq_pr.dvd_mul.1 hq_dvd with hqp' | hqm
          · exact hqp ((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).1 hqp')
          · exact hm.2 q hqb hqm
        simp [hq_not]
      · intro hnot; exact (hnot hp_mem).elim
    have hSp_disj : Set.PairwiseDisjoint (Pbig : Set ℕ) Sp := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [mem_image] at hn1 hn2
      obtain ⟨m₁, hm₁, rfl⟩ := hn1
      obtain ⟨m₂, hm₂, heq⟩ := hn2
      rw [mem_filter] at hm₁ hm₂
      have hp₁_pr := hPbig_pr p₁ hp₁
      have hp₂_pr := hPbig_pr p₂ hp₂
      have hp₁_dvd : p₁ ∣ p₂ * m₂ := heq ▸ dvd_mul_right p₁ m₁
      rcases hp₁_pr.dvd_mul.1 hp₁_dvd with h12 | hm
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp₁_pr hp₂_pr).1 h12)
      · exact hm₂.2 p₁ hp₁ hm
    have hSp_card : ∀ p ∈ Pbig, c_s * (X / (p : ℝ)) ≤ ((Sp p).card : ℝ) := fun p hp => by
      have hp_pos : 0 < p := (hPbig_pr p hp).pos
      have hp_leX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).1 (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1
      have hXp1 : 1 ≤ X / (p : ℝ) := (one_le_div (by exact_mod_cast hp_pos)).2 hp_leX
      have hs := hSieve Pbig hPbig_pr hPbig_sum_inv (X / (p : ℝ)) hXp1
      dsimp [Sp, unsiftedCount] at hs ⊢
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne')]
      exact hs
    have hlow : c_s * X * ∑ p ∈ Pbig, (v p) ^ 2 / (p : ℝ) ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n) ^ 2 := by
      calc c_s * X * ∑ p ∈ Pbig, (v p) ^ 2 / (p : ℝ)
          = ∑ p ∈ Pbig, (c_s * (X / (p : ℝ))) * (v p) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ ∑ p ∈ Pbig, ((Sp p).card : ℝ) * (v p) ^ 2 :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hSp_card p hp) (sq_nonneg _)
        _ = ∑ p ∈ Pbig, ∑ n ∈ Sp p, (zBig n) ^ 2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_congr rfl (fun n hn => by rw [hSp_val p hp n hn]), Finset.sum_const, nsmul_eq_mul]
        _ = ∑ n ∈ Pbig.biUnion Sp, (zBig n) ^ 2 := (Finset.sum_biUnion hSp_disj).symm
        _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hSp_sub) fun _ _ _ => sq_nonneg _
    have hdiv := (le_div_iff₀ (mul_pos hc_s_pos hX_pos)).2
      (show (∑ p ∈ Pbig, (v p) ^ 2 / (p : ℝ)) * (c_s * X) ≤ C6 * V * X by
        have h1 : ∑ n ∈ Ioc 0 ⌊X⌋₊, (zBig n) ^ 2 ≤ C6 * V * X := (div_le_iff₀ hX_pos).1 hzBig_L2
        linarith)
    have hsimp : C6 * V * X / (c_s * X) = (C6 / c_s) * V := by field_simp [hc_s_pos.ne', hX_pos.ne']
    linarith
  -- Combine `hlam_sq`, `hPsmall_sum`, and `hPbig_sum`!
  refine ⟨lam, ?_⟩
  have hsplit_all : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (v p) ^ 2 / (p : ℝ) =
      (∑ p ∈ Pbig, (v p) ^ 2 / (p : ℝ)) + (∑ p ∈ Psmall, (v p) ^ 2 / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊X⌋₊) (fun p => 16 * V < (v p) ^ 2)
      (fun p => (v p) ^ 2 / (p : ℝ))).symm
  have htot : lam ^ 2 + ∑ p ∈ Nat.primesLE ⌊X⌋₊, (v p) ^ 2 / (p : ℝ) ≤
      (16 * U ^ 2 + C_tr + C6 / c_s) * V := by
    rw [hsplit_all]; linarith
  exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hV_nn)

end

end Erdos1122
