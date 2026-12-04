import Erdos439.Core
import Erdos439.FiniteFourier
import Erdos439.CompleteSums
import Erdos439.MajorArcs
import Erdos439.WeylDiff
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos439

open scoped BigOperators
open Complex Finset

/-!
# Circle Method Assembly

This module combines:
- Dirichlet's approximation theorem (`Real.exists_rat_abs_sub_le_and_den_le`),
- Complete rational sum decay (`completeSum_decay`),
- Major-arc bounds (`major_arc_q_one_bound`, `major_arc_q_ge_two_bound`), and
- Minor-arc Weyl differencing (`minor_arc_bound`),

to establish uniform Fourier decay `‖muHat P N ξ‖ ≤ 1 / (6 * r)` for all `1 ≤ ξ < P(N)`
at an explicit scale `(w, N = m^8)`.
-/

/-- Helper: `P.gap (N - 1) ≤ P.deg * P.coeffSum * N ^ (P.deg - 1)` for `N ≥ 1`. -/
lemma gap_pred_le_deg_mul_coeffSum_mul_pow (P : NormalizedPoly) {N : ℕ} (hN : 1 ≤ N) :
    P.gap (N - 1) ≤ P.deg * P.coeffSum * N ^ (P.deg - 1) := by
  have h1 : N * P.gap (N - 1) ≤ P.deg * P.evalNat N := P.mul_gap_pred_le_deg_mul_evalNat N hN
  have h2 : P.evalNat N ≤ P.coeffSum * N ^ P.deg := P.evalNat_le_coeffSum_mul_pow N hN
  have h3 : N * P.gap (N - 1) ≤ P.deg * (P.coeffSum * N ^ P.deg) :=
    h1.trans (Nat.mul_le_mul_left _ h2)
  have hpow : N ^ P.deg = N * N ^ (P.deg - 1) := by
    have hd : 1 ≤ P.deg := by have := P.hdeg; omega
    conv_lhs => rw [show P.deg = (P.deg - 1) + 1 by omega, pow_succ']
  rw [hpow] at h3
  have h4 : N * P.gap (N - 1) ≤ N * (P.deg * P.coeffSum * N ^ (P.deg - 1)) := by
    calc
      N * P.gap (N - 1) ≤ P.deg * (P.coeffSum * (N * N ^ (P.deg - 1))) := h3
      _ = N * (P.deg * P.coeffSum * N ^ (P.deg - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- Given ANY `NormalizedPoly` `P` whose complete rational sums satisfy
`‖completeSum P a q‖ / q ≤ 1 / (12 * r)` for all `q ≥ 2` with `a.natAbs.Coprime q`,
there exists a scale `N ≥ 2` such that `6 ≤ P(N)`, `6 * r * P.deg < N`, and
`‖muHat P N ξ‖ ≤ 1 / (6 * r)` for all `1 ≤ ξ < P(N)`. -/
theorem exists_scale_of_completeSum_bound (P : NormalizedPoly) {r : ℕ} (hr : 1 ≤ r)
    (hcomplete : ∀ (a : ℤ) (q : ℕ), 2 ≤ q → a.natAbs.Coprime q →
      ‖completeSum P a q‖ / (q : ℝ) ≤ 1 / (12 * (r : ℝ))) :
    ∃ N : ℕ, 2 ≤ N ∧ 6 ≤ P.evalNat N ∧ 6 * r * P.deg < N ∧
      ∀ ξ : ℕ, 1 ≤ ξ → ξ < P.evalNat N → ‖muHat P N ξ‖ ≤ 1 / (6 * (r : ℝ)) := by
  have hd : 2 ≤ P.deg := P.hdeg
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨C_min, hC_min_nn, hminor⟩ := minor_arc_bound P
  have hm_exists : ∃ m : ℕ, 2 ≤ m ∧ 6 * r * P.deg + 1 ≤ m ∧
      12 * r * (4 * P.deg + 16 * P.deg * P.coeffSum) + 1 ≤ m ∧
      C_min * (6 * (r : ℝ)) ^ (2 ^ (P.deg - 1)) ≤ (m : ℝ) := by
    let C_maj : ℕ := 4 * P.deg + 16 * P.deg * P.coeffSum
    let m_min : ℕ := Nat.ceil (C_min * (6 * (r : ℝ)) ^ (2 ^ (P.deg - 1))) + 1
    refine ⟨max 2 (max (6 * r * P.deg + 1) (max (12 * r * C_maj + 1) m_min)),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
    have hm_min : m_min ≤ max 2 (max (6 * r * P.deg + 1) (max (12 * r * C_maj + 1) m_min)) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hceil : C_min * (6 * (r : ℝ)) ^ (2 ^ (P.deg - 1)) ≤ (m_min : ℝ) := by
      have hle := Nat.le_ceil (C_min * (6 * (r : ℝ)) ^ (2 ^ (P.deg - 1)))
      simp only [m_min, Nat.cast_add, Nat.cast_one]
      linarith
    exact hceil.trans (by exact_mod_cast hm_min)
  obtain ⟨m, hm2, hm_deg, hm_maj, hm_min⟩ := hm_exists
  have hm_pos : 1 ≤ m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  set N := m ^ 8
  set M := m ^ 4
  set Q := N ^ (P.deg - 1) * M
  have hN_ge256 : 256 ≤ N := by
    have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left hm2 8
    omega
  have hN_ge2 : 2 ≤ N := by omega
  have hN_ge_m : m ≤ N := by
    calc
      m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 8 := Nat.pow_le_pow_right hm_pos (by omega)
  have hT_ge6 : 6 ≤ P.evalNat N := by
    have h1 : N ^ P.deg ≤ P.evalNat N := P.pow_deg_le_evalNat N
    have h2 : N ≤ N ^ P.deg := Nat.le_self_pow (by omega) N
    omega
  have hN_large : 6 * r * P.deg < N := by omega
  have hQ_pos : 1 ≤ Q := by
    have h1 : 1 ≤ N ^ (P.deg - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ M := Nat.one_le_pow _ _ hm_pos
    exact Nat.mul_pos h1 h2
  -- Key major-arc error bound: 4 * d * M / N + 4 * π * gap(N - 1) / Q ≤ 1 / (12 * r)
  have hmaj_err :
      4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) + 4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) ≤
        1 / (12 * (r : ℝ)) := by
    have hM_div_N : (M : ℝ) / (N : ℝ) ≤ 1 / (m : ℝ) := by
      have hMN : (M : ℝ) / (N : ℝ) = 1 / (m : ℝ) ^ 4 := by
        have h1 : (M : ℝ) = (m : ℝ) ^ 4 := by simp [M]
        have h2 : (N : ℝ) = (m : ℝ) ^ 8 := by simp [N]
        rw [h1, h2]
        field_simp [hm_posR.ne']
      rw [hMN]
      have hm14 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
        have : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ (by exact_mod_cast hm_pos) (by omega)
        simpa using this
      exact one_div_le_one_div_of_le hm_posR hm14
    have hgap_div_Q : (P.gap (N - 1) : ℝ) / (Q : ℝ) ≤ (P.deg : ℝ) * (P.coeffSum : ℝ) / (m : ℝ) := by
      have hgap := gap_pred_le_deg_mul_coeffSum_mul_pow P (by omega : 1 ≤ N)
      have hgapR : (P.gap (N - 1) : ℝ) ≤ (P.deg : ℝ) * (P.coeffSum : ℝ) * (N : ℝ) ^ (P.deg - 1) := by
        exact_mod_cast hgap
      have hQ_eq : (Q : ℝ) = (N : ℝ) ^ (P.deg - 1) * (M : ℝ) := by simp [Q]
      have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
      have hNk_pos : (0 : ℝ) < (N : ℝ) ^ (P.deg - 1) := pow_pos hN_posR _
      have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
      have hM_ge_m : (m : ℝ) ≤ (M : ℝ) := by
        have : m ^ 1 ≤ m ^ 4 := Nat.pow_le_pow_right hm_pos (by omega)
        exact_mod_cast (by simpa using this : m ≤ M)
      calc
        (P.gap (N - 1) : ℝ) / (Q : ℝ)
            ≤ ((P.deg : ℝ) * (P.coeffSum : ℝ) * (N : ℝ) ^ (P.deg - 1)) /
                ((N : ℝ) ^ (P.deg - 1) * (M : ℝ)) := by
              rw [hQ_eq]
              exact div_le_div_of_nonneg_right hgapR (mul_nonneg hNk_pos.le hM_posR.le)
        _ = (P.deg : ℝ) * (P.coeffSum : ℝ) / (M : ℝ) := by field_simp [hNk_pos.ne']
        _ ≤ (P.deg : ℝ) * (P.coeffSum : ℝ) / (m : ℝ) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hm_posR hM_ge_m
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hsum_le :
        4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) + 4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) ≤
        ((4 * P.deg + 16 * P.deg * P.coeffSum : ℕ) : ℝ) / (m : ℝ) := by
      have h1 : 4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) ≤ 4 * (P.deg : ℝ) / (m : ℝ) := by
        rw [mul_div_assoc]
        calc
          4 * (P.deg : ℝ) * ((M : ℝ) / (N : ℝ)) ≤ 4 * (P.deg : ℝ) * (1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_div_N (by positivity)
          _ = 4 * (P.deg : ℝ) / (m : ℝ) := by ring
      have h2 : 4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) ≤
          16 * (P.deg : ℝ) * (P.coeffSum : ℝ) / (m : ℝ) := by
        rw [mul_div_assoc]
        calc
          4 * Real.pi * ((P.gap (N - 1) : ℝ) / (Q : ℝ))
              ≤ (4 * 4) * ((P.deg : ℝ) * (P.coeffSum : ℝ) / (m : ℝ)) :=
                mul_le_mul (by linarith) hgap_div_Q
                  (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
          _ = 16 * (P.deg : ℝ) * (P.coeffSum : ℝ) / (m : ℝ) := by ring
      push_cast
      rw [add_div]
      linarith
    have hCmaj_div : ((4 * P.deg + 16 * P.deg * P.coeffSum : ℕ) : ℝ) / (m : ℝ) ≤
        1 / (12 * (r : ℝ)) := by
      rw [div_le_div_iff₀ hm_posR (by positivity)]
      have hnat : (4 * P.deg + 16 * P.deg * P.coeffSum) * (12 * r) ≤ m := by
        linarith [mul_comm (12 * r) (4 * P.deg + 16 * P.deg * P.coeffSum)]
      have hreal : ((4 * P.deg + 16 * P.deg * P.coeffSum : ℕ) : ℝ) * (12 * (r : ℝ)) ≤ (m : ℝ) := by
        exact_mod_cast hnat
      linarith
    exact hsum_le.trans hCmaj_div
  -- Prove ‖muHat P N ξ‖ ≤ 1 / (6 * r) for all 1 ≤ ξ < P(N) via Dirichlet partition
  refine ⟨N, hN_ge2, hT_ge6, hN_large, ?_⟩
  intro ξ hξ1 hξT
  set T := P.evalNat N
  set α : ℝ := (ξ : ℝ) / (T : ℝ)
  obtain ⟨rat, hrat_approx, hrat_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α (by omega : 0 < Q)
  set q := rat.den
  set a := rat.num
  have hrat_cast : (rat : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def rat
  by_cases hq1 : q = 1
  · -- Major arc q = 1
    have happrox1 : |α - (a : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
      rw [hrat_cast, hq1, Nat.cast_one, div_one] at hrat_approx
      simpa [hq1] using hrat_approx
    have hbound := major_arc_q_one_bound P hN_ge2 hξ1 hξT hQ_pos a happrox1
    have h1 : 2 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) ≤
        4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) + 4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by
      have hnn1 : 0 ≤ 4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) := by positivity
      have hnn2 : 0 ≤ 2 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by positivity
      have h4eq : 4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) =
          2 * (2 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ)) := by ring
      linarith
    have h2 : 1 / (12 * (r : ℝ)) ≤ 1 / (6 * (r : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hbound.trans (h1.trans (hmaj_err.trans h2))
  · by_cases hqM : q ≤ M
    · -- Major arc 2 ≤ q ≤ M
      have hq2 : 2 ≤ q := by
        have hq_pos : 0 < q := rat.pos
        omega
      have happroxq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (q : ℝ)) := by
        rwa [hrat_cast] at hrat_approx
      have hbound := major_arc_q_ge_two_bound P hN_ge2 hq2 hqM hQ_pos a happroxq
      have hcomp := hcomplete a q hq2 rat.reduced
      have hhalf : 1 / (12 * (r : ℝ)) + 1 / (12 * (r : ℝ)) = 1 / (6 * (r : ℝ)) := by
        field_simp [hr_posR.ne']
        ring
      linarith
    · -- Minor arc M < q ≤ Q
      have hq_gt : M < q := lt_of_not_ge hqM
      have hminor_bound := hminor m hm2 α rat hq_gt hrat_den hrat_approx
      have hmu_eq : muHat P N ξ =
          ((P.evalNat N : ℂ)⁻¹) *
            ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (α * (P.evalNat n : ℝ)) := by
        unfold muHat
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 2
        simp only [α]
        ring
      rw [hmu_eq]
      have hm_sq : C_min / (m : ℝ) ^ 2 ≤ (1 / (6 * (r : ℝ))) ^ (2 ^ (P.deg - 1)) := by
        rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          nlinarith
        linarith
      have hpow_le :
          ‖((P.evalNat N : ℂ)⁻¹) *
              ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (α * (P.evalNat n : ℝ))‖ ^
              (2 ^ (P.deg - 1)) ≤
          (1 / (6 * (r : ℝ))) ^ (2 ^ (P.deg - 1)) :=
        hminor_bound.trans hm_sq
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by positivity)).mp hpow_le

/-- Main circle-method assembly: for any positive Taylor shift `S` of a polynomial `f` of degree
`d ≥ 2` and any color count `r ≥ 1`, there exist a dilation parameter `w` and scale `N ≥ 2` such
that `P = S.toNormalizedPoly hdeg (w !) (Nat.factorial_pos w)` satisfies `6 ≤ P(N)`,
`6 * r * d < N`, and `‖muHat P N ξ‖ ≤ 1 / (6 * r)` for all `1 ≤ ξ < P(N)`. -/
theorem exists_fourier_decay_scale {f : Polynomial ℤ} (hdeg : 2 ≤ f.natDegree)
    (S : PositiveShift f) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (w N : ℕ), 2 ≤ N ∧
      let P := S.toNormalizedPoly hdeg (Nat.factorial w) (Nat.factorial_pos w)
      6 ≤ P.evalNat N ∧
      6 * r * P.deg < N ∧
      ∀ ξ : ℕ, 1 ≤ ξ → ξ < P.evalNat N → ‖muHat P N ξ‖ ≤ 1 / (6 * (r : ℝ)) := by
  have hw_exists : ∃ w : ℕ, f.natDegree ≤ w ∧
      S.a ⟨f.natDegree, Nat.lt_succ_self _⟩ ≤ w ∧
      S.a ⟨1, by omega⟩ ≤ w ∧
      (f.natDegree - 1) * (12 * r) ^ (2 ^ (f.natDegree - 1)) + 1 ≤ w := by
    refine ⟨max f.natDegree (max (S.a ⟨f.natDegree, Nat.lt_succ_self _⟩)
      (max (S.a ⟨1, by omega⟩) ((f.natDegree - 1) * (12 * r) ^ (2 ^ (f.natDegree - 1)) + 1))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  obtain ⟨w, hw_deg, hw_top, hw_one, hw_decay⟩ := hw_exists
  have hw_pos : 1 ≤ w := by omega
  let P := S.toNormalizedPoly hdeg (Nat.factorial w) (Nat.factorial_pos w)
  have hcomplete : ∀ (a : ℤ) (q : ℕ), 2 ≤ q → a.natAbs.Coprime q →
      ‖completeSum P a q‖ / (q : ℝ) ≤ 1 / (12 * (r : ℝ)) := by
    intro a q hq hcop
    have hpow := completeSum_decay hdeg S hw_deg hw_top hw_one hq hcop
    have hrhs : ((f.natDegree - 1 : ℕ) : ℝ) / (w : ℝ) ≤
        (1 / (12 * (r : ℝ))) ^ (2 ^ (f.natDegree - 1)) := by
      have hw_posR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
      rw [one_div_pow, div_le_div_iff₀ hw_posR (by positivity)]
      have hnat : (f.natDegree - 1) * (12 * r) ^ (2 ^ (f.natDegree - 1)) ≤ w := by omega
      have hreal : ((f.natDegree - 1 : ℕ) : ℝ) * (12 * (r : ℝ)) ^ (2 ^ (f.natDegree - 1)) ≤
          (w : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow_le : (‖completeSum P a q‖ / (q : ℝ)) ^ (2 ^ (P.deg - 1)) ≤
        (1 / (12 * (r : ℝ))) ^ (2 ^ (P.deg - 1)) :=
      hpow.trans hrhs
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by positivity)).mp hpow_le
  obtain ⟨N, hN2, hT6, hNlarge, hdecay⟩ := exists_scale_of_completeSum_bound P hr hcomplete
  exact ⟨w, N, hN2, hT6, hNlarge, hdecay⟩

end Erdos439
