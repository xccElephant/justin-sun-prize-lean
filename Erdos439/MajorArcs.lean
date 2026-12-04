import Erdos439.Core
import Erdos439.FiniteFourier
import Erdos439.CompleteSums

namespace Erdos439

open scoped BigOperators
open Complex Finset

/-!
# Major Arc Estimates and Finite Abel Summation

This module provides:
1. Finite summation by parts (`abel_summation_range`).
2. Periodic prefix-sum bounds for `e(a P(n) / q) - S(a, q) / q`.
3. `q = 1` mesh quadrature bound against exact geometric cancellation `∑_{s<T} e(βs) = 0`.
4. `q ≥ 2` major-arc approximation to `(S(a, q) / q) * I(β)`.
-/

/-- Finite Abel summation (summation by parts) on `Finset.range N` for `N ≥ 1`. -/
lemma abel_summation_range (g φ : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, g n * φ n =
      (∑ n ∈ Finset.range N, g n) * φ (N - 1) -
      ∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have hih := ih hNpos
      have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
      rw [Finset.sum_range_succ, hih, Nat.add_sub_cancel]
      have hGsucc : ∑ n ∈ Finset.range (N + 1), g n = (∑ n ∈ Finset.range N, g n) + g N :=
        Finset.sum_range_succ g N
      have hRsucc :
          ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n) =
          (∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)) +
          (∑ k ∈ Finset.range N, g k) * (φ N - φ (N - 1)) := by
        conv_lhs => rw [← hN1]
        rw [Finset.sum_range_succ]
        simp only [hN1]
      rw [hGsucc, hRsucc]
      ring

/-- Periodic prefix-sum bound: for `g(n) = e(a P(n) / q) - S(a, q) / q`,
every prefix sum `∑_{n < m} g(n)` has norm at most `2 * q`. -/
lemma norm_periodic_partial_sum_le (P : NormalizedPoly) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ‖∑ n ∈ Finset.range m,
        (e ((a : ℝ) * (P.evalNat n : ℝ) / (q : ℝ)) - completeSum P a q / (q : ℂ))‖ ≤
      2 * (q : ℝ) := by
  have hq_pos : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  set g : ℕ → ℂ := fun n =>
    e ((a : ℝ) * (P.evalNat n : ℝ) / (q : ℝ)) - completeSum P a q / (q : ℂ)
  -- Each complete block of length q sums to 0
  have hblock : ∀ k : ℕ, ∑ j ∈ Finset.range q, g (k * q + j) = 0 := by
    intro k
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hqC]
    have heq : ∑ j ∈ Finset.range q, e ((a : ℝ) * (P.evalNat (k * q + j) : ℝ) / (q : ℝ)) =
        completeSum P a q := by
      unfold completeSum
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmod : P.evalNat (k * q + j) ≡ P.evalNat j [MOD q] := by
        apply P.evalNat_modEq
        rw [Nat.ModEq]
        simp
      have hdvd : (q : ℤ) ∣ ((P.evalNat (k * q + j) : ℤ) - (P.evalNat j : ℤ)) := by
        have hz : (P.evalNat (k * q + j) : ℤ) ≡ (P.evalNat j : ℤ) [ZMOD (q : ℤ)] := by
          exact_mod_cast hmod
        exact Int.modEq_iff_dvd.mp hz.symm
      exact e_div_eq_of_dvd_sub hq_pos a hdvd
    rw [heq, sub_self]
  -- By induction on k = m / q, the first k full blocks sum to 0
  have hfull : ∀ k : ℕ, ∑ n ∈ Finset.range (k * q), g n = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add, hblock k]
  have hsplit : m = (m / q) * q + m % q := by
    have := Nat.div_add_mod m q
    linarith [Nat.mul_comm q (m / q)]
  have hsum_eq : ∑ n ∈ Finset.range m, g n =
      ∑ j ∈ Finset.range (m % q), g ((m / q) * q + j) := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_add, hfull (m / q), zero_add]
  rw [hsum_eq]
  have hg_le : ∀ n : ℕ, ‖g n‖ ≤ 2 := by
    intro n
    have hS_le : ‖completeSum P a q‖ ≤ (q : ℝ) := by
      unfold completeSum
      calc
        ‖∑ r ∈ Finset.range q, e ((a : ℝ) * (P.evalNat r : ℝ) / (q : ℝ))‖
            ≤ ∑ r ∈ Finset.range q, ‖e ((a : ℝ) * (P.evalNat r : ℝ) / (q : ℝ))‖ :=
              norm_sum_le _ _
        _ = (q : ℝ) := by simp [norm_e]
    have hdiv_le : ‖completeSum P a q / (q : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_one (by exact_mod_cast hq_pos)).mpr hS_le
    calc
      ‖g n‖ ≤ ‖e ((a : ℝ) * (P.evalNat n : ℝ) / (q : ℝ))‖ + ‖completeSum P a q / (q : ℂ)‖ :=
        norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_e]; linarith
      _ = 2 := by norm_num
  calc
    ‖∑ j ∈ Finset.range (m % q), g ((m / q) * q + j)‖
        ≤ ∑ j ∈ Finset.range (m % q), ‖g ((m / q) * q + j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (m % q), (2 : ℝ) := Finset.sum_le_sum fun j _ => hg_le _
    _ = ((m % q : ℕ) : ℝ) * 2 := by simp
    _ ≤ (q : ℝ) * 2 := by
        have hlt : (m % q : ℕ) ≤ q := (Nat.mod_lt m hq_pos).le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by norm_num)
    _ = 2 * (q : ℝ) := by ring

/-- `q = 1` major-arc mesh quadrature bound against exact geometric cancellation
`∑_{s < T} e(β * s) = 0`. -/
theorem major_arc_q_one_bound (P : NormalizedPoly) {N ξ Q : ℕ}
    (hN : 2 ≤ N) (hξ1 : 1 ≤ ξ) (hξT : ξ < P.evalNat N) (hQ : 1 ≤ Q)
    (a : ℤ) (happrox : |(ξ : ℝ) / (P.evalNat N : ℝ) - (a : ℝ)| ≤ 1 / ((Q : ℝ) + 1)) :
    ‖muHat P N ξ‖ ≤ 2 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by
  set T := P.evalNat N
  have hT_pos : 0 < T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  set β : ℝ := (ξ : ℝ) / (T : ℝ) - (a : ℝ)
  have hβ_le : |β| ≤ 1 / (Q : ℝ) := by
    calc
      |β| ≤ 1 / ((Q : ℝ) + 1) := happrox
      _ ≤ 1 / (Q : ℝ) := one_div_le_one_div_of_le hQ_posR (by linarith)
  -- Replace ξ / T by β inside muHat (differ by integer a)
  have hmu_eq : muHat P N ξ =
      ((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (β * (P.evalNat n : ℝ)) := by
    unfold muHat
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have harg : (ξ : ℝ) * (P.evalNat n : ℝ) / (T : ℝ) =
        β * (P.evalNat n : ℝ) + ((a * (P.evalNat n : ℤ) : ℤ) : ℝ) := by
      simp only [β]
      push_cast
      ring
    rw [harg, e_add_int]
  -- Exact geometric cancellation: ∑_{s < T} e(β * s) = 0
  have hgeom_zero : ∑ s ∈ Finset.range T, e ((s : ℝ) * β) = 0 := by
    apply sum_e_range_eq_zero
    · have harg : (T : ℝ) * β = (((ξ : ℤ) - a * (T : ℤ) : ℤ) : ℝ) := by
        simp only [β]
        push_cast
        field_simp [hT_posR.ne']
      rw [harg, e_int]
    · intro h1
      rw [e_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have heqR : (ξ : ℝ) = ((T : ℤ) * (k + a) : ℤ) := by
        have h1' : (ξ : ℝ) / (T : ℝ) = (k : ℝ) + (a : ℝ) := by linarith
        have h2' := (div_eq_iff hT_posR.ne').mp h1'
        push_cast
        linarith
      have heqZ : (ξ : ℤ) = (T : ℤ) * (k + a) := by exact_mod_cast heqR
      have hka0 : k + a = 0 := by nlinarith
      have hξ0 : (ξ : ℤ) = 0 := by nlinarith
      omega
  -- Partition Finset.range T into intervals [P(n), P(n+1)) for n < N
  have hpart : ∀ k : ℕ, ∑ s ∈ Finset.range (P.evalNat k), e ((s : ℝ) * β) =
      ∑ n ∈ Finset.range k, ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)), e ((s : ℝ) * β) := by
    intro k
    induction k with
    | zero => simp [P.evalNat_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hle : P.evalNat k ≤ P.evalNat (k + 1) := (P.evalNat_lt_succ k).le
      have hsplit := Finset.sum_range_add_sum_Ico (f := fun s => e ((s : ℝ) * β)) hle
      exact hsplit.symm
  have hdiff_sum :
      ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (β * (P.evalNat n : ℝ)) =
      ∑ n ∈ Finset.range N, ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
        (e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β)) := by
    have hzero' : ∑ n ∈ Finset.range N,
        ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)), e ((s : ℝ) * β) = 0 := by
      rw [← hpart N]
      exact hgeom_zero
    calc
      ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (β * (P.evalNat n : ℝ))
          = (∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (β * (P.evalNat n : ℝ))) -
            ∑ n ∈ Finset.range N,
              ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)), e ((s : ℝ) * β) := by
            rw [hzero', sub_zero]
      _ = ∑ n ∈ Finset.range N,
            ((P.gap n : ℂ) * e (β * (P.evalNat n : ℝ)) -
              ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)), e ((s : ℝ) * β)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ n ∈ Finset.range N, ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
            (e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            rfl
  rw [hmu_eq, hdiff_sum, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_bound :
      ‖∑ n ∈ Finset.range N, ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
          (e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β))‖ ≤
        2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ) := by
    calc
      ‖∑ n ∈ Finset.range N, ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
          (e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β))‖
          ≤ ∑ n ∈ Finset.range N,
              ‖∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
                (e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N,
            ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
              ‖e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β)‖ :=
            Finset.sum_le_sum fun n _ => norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N,
            ∑ _s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
              (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => ?_
            rw [Finset.mem_range] at hn
            rw [Finset.mem_Ico] at hs
            have hlip := norm_e_sub_e_le (β * (P.evalNat n : ℝ)) ((s : ℝ) * β)
            have hsub : |β * (P.evalNat n : ℝ) - (s : ℝ) * β| =
                |β| * ((s : ℝ) - (P.evalNat n : ℝ)) := by
              rw [show β * (P.evalNat n : ℝ) - (s : ℝ) * β =
                  -(β * ((s : ℝ) - (P.evalNat n : ℝ))) by ring,
                abs_neg, abs_mul]
              congr 1
              exact abs_of_nonneg (by
                have : (P.evalNat n : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
                linarith)
            have hgap_le : (s : ℝ) - (P.evalNat n : ℝ) ≤ (P.gap (N - 1) : ℝ) := by
              have h1 : s - P.evalNat n ≤ P.gap n := by
                unfold NormalizedPoly.gap
                omega
              have h2 : P.gap n ≤ P.gap (N - 1) := P.gap_mono (by omega)
              have h3 : s ≤ P.evalNat n + P.gap (N - 1) := by omega
              have h3R : (s : ℝ) ≤ (P.evalNat n : ℝ) + (P.gap (N - 1) : ℝ) := by exact_mod_cast h3
              linarith
            calc
              ‖e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β)‖
                  ≤ 2 * Real.pi * |β * (P.evalNat n : ℝ) - (s : ℝ) * β| := hlip
              _ = 2 * Real.pi * (|β| * ((s : ℝ) - (P.evalNat n : ℝ))) := by rw [hsub]
              _ ≤ 2 * Real.pi * (|β| * (P.gap (N - 1) : ℝ)) := by
                    gcongr
              _ = 2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) := by ring
      _ = ∑ n ∈ Finset.range N, (P.gap n : ℝ) * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            rfl
      _ = (∑ n ∈ Finset.range N, (P.gap n : ℝ)) * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) := by
            rw [← Finset.sum_mul]
      _ = (T : ℝ) * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) := by
            congr 1
            exact_mod_cast P.sum_gap_range N
      _ = 2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ) := by ring
  calc
    (T : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, ∑ s ∈ Finset.Ico (P.evalNat n) (P.evalNat (n + 1)),
        (e (β * (P.evalNat n : ℝ)) - e ((s : ℝ) * β))‖
        ≤ (T : ℝ)⁻¹ * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hT_posR.le)
    _ = 2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) := by field_simp [hT_posR.ne']
    _ ≤ 2 * Real.pi * (1 / (Q : ℝ)) * (P.gap (N - 1) : ℝ) := by gcongr
    _ = 2 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by ring

/-- `q ≥ 2` major-arc bound via Abel summation against the complete rational sum `S(a, q) / q`. -/
theorem major_arc_q_ge_two_bound (P : NormalizedPoly) {N ξ q M Q : ℕ}
    (hN : 2 ≤ N) (hq : 2 ≤ q) (hqM : q ≤ M) (hQ : 1 ≤ Q) (a : ℤ)
    (happrox : |(ξ : ℝ) / (P.evalNat N : ℝ) - (a : ℝ) / (q : ℝ)| ≤
      1 / (((Q : ℝ) + 1) * (q : ℝ))) :
    ‖muHat P N ξ‖ ≤
      ‖completeSum P a q‖ / (q : ℝ) +
      4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) +
      4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by
  set T := P.evalNat N
  have hT_pos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) (P.evalNat_strictMono (by omega : 0 < N))
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hq_pos : 0 < q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  set β : ℝ := (ξ : ℝ) / (T : ℝ) - (a : ℝ) / (q : ℝ)
  have hqβ : (q : ℝ) * |β| ≤ 1 / (Q : ℝ) := by
    have h1 : |β| ≤ 1 / ((Q : ℝ) * (q : ℝ)) := by
      refine happrox.trans (one_div_le_one_div_of_le (by positivity) ?_)
      nlinarith
    calc
      (q : ℝ) * |β| ≤ (q : ℝ) * (1 / ((Q : ℝ) * (q : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hq_posR.le
      _ = 1 / (Q : ℝ) := by field_simp [hq_posR.ne']
  set g : ℕ → ℂ := fun n =>
    e ((a : ℝ) * (P.evalNat n : ℝ) / (q : ℝ)) - completeSum P a q / (q : ℂ)
  set φ : ℕ → ℂ := fun n => (P.gap n : ℂ) * e (β * (P.evalNat n : ℝ))
  -- Split muHat = (S(a,q)/q) * (1/T * ∑ φ) + (1/T * ∑ g * φ)
  have hdecomp : muHat P N ξ =
      (completeSum P a q / (q : ℂ)) * (((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, φ n) +
      ((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, g n * φ n := by
    unfold muHat
    have hsum : ∑ n ∈ Finset.range N,
        (P.gap n : ℂ) * e ((ξ : ℝ) * (P.evalNat n : ℝ) / (T : ℝ)) =
        (completeSum P a q / (q : ℂ)) * (∑ n ∈ Finset.range N, φ n) +
        ∑ n ∈ Finset.range N, g n * φ n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have he_split : e ((ξ : ℝ) * (P.evalNat n : ℝ) / (T : ℝ)) =
          e ((a : ℝ) * (P.evalNat n : ℝ) / (q : ℝ)) * e (β * (P.evalNat n : ℝ)) := by
        rw [← e_add]
        congr 1
        simp only [β]
        ring
      rw [he_split]
      simp only [g, φ]
      ring
    rw [hsum]
    ring
  rw [hdecomp]
  -- Main term bound: ‖(1/T) ∑ φ‖ ≤ 1
  have hmain_le : ‖(completeSum P a q / (q : ℂ)) * (((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, φ n)‖ ≤
      ‖completeSum P a q‖ / (q : ℝ) := by
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    have hI_le : (T : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, φ n‖ ≤ 1 := by
      have hphi : ‖∑ n ∈ Finset.range N, φ n‖ ≤ (T : ℝ) := by
        calc
          ‖∑ n ∈ Finset.range N, φ n‖ ≤ ∑ n ∈ Finset.range N, ‖φ n‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.range N, (P.gap n : ℝ) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              simp only [φ, norm_mul, Complex.norm_natCast, norm_e, mul_one]
          _ = (T : ℝ) := by exact_mod_cast P.sum_gap_range N
      calc
        (T : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, φ n‖ ≤ (T : ℝ)⁻¹ * (T : ℝ) :=
          mul_le_mul_of_nonneg_left hphi (inv_nonneg.mpr hT_posR.le)
        _ = 1 := inv_mul_cancel₀ hT_posR.ne'
    calc
      ‖completeSum P a q‖ / (q : ℝ) * ((T : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, φ n‖)
          ≤ ‖completeSum P a q‖ / (q : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hI_le (div_nonneg (norm_nonneg _) hq_posR.le)
      _ = ‖completeSum P a q‖ / (q : ℝ) := mul_one _
  -- Error term bound via Abel summation
  have herr_le : ‖((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, g n * φ n‖ ≤
      4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) + 4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by
    rw [abel_summation_range g φ N (by omega), norm_mul, norm_inv, Complex.norm_natCast]
    have hG : ∀ m : ℕ, ‖∑ k ∈ Finset.range m, g k‖ ≤ 2 * (q : ℝ) :=
      fun m => norm_periodic_partial_sum_le P a (by omega) m
    have hphi_last : ‖φ (N - 1)‖ = (P.gap (N - 1) : ℝ) := by
      simp [φ, norm_e]
    have hphi_diff : ∀ n ∈ Finset.range (N - 1),
        ‖φ (n + 1) - φ n‖ ≤
          ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) +
          2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (P.gap n : ℝ) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hsplit : φ (n + 1) - φ n =
          ((P.gap (n + 1) : ℂ) - (P.gap n : ℂ)) * e (β * (P.evalNat (n + 1) : ℝ)) +
          (P.gap n : ℂ) * (e (β * (P.evalNat (n + 1) : ℝ)) - e (β * (P.evalNat n : ℝ))) := by
        simp only [φ]; ring
      rw [hsplit]
      have h1 : ‖((P.gap (n + 1) : ℂ) - (P.gap n : ℂ)) * e (β * (P.evalNat (n + 1) : ℝ))‖ =
          (P.gap (n + 1) : ℝ) - (P.gap n : ℝ) := by
        rw [norm_mul, norm_e, mul_one]
        have hmono : (P.gap n : ℝ) ≤ (P.gap (n + 1) : ℝ) := by
          exact_mod_cast P.gap_mono (Nat.le_succ n)
        have hsub : ((P.gap (n + 1) : ℂ) - (P.gap n : ℂ)) =
            (((P.gap (n + 1) : ℝ) - (P.gap n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h2 : ‖(P.gap n : ℂ) * (e (β * (P.evalNat (n + 1) : ℝ)) - e (β * (P.evalNat n : ℝ)))‖ ≤
          2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (P.gap n : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        have hlip := norm_e_sub_e_le (β * (P.evalNat (n + 1) : ℝ)) (β * (P.evalNat n : ℝ))
        have harg : |β * (P.evalNat (n + 1) : ℝ) - β * (P.evalNat n : ℝ)| =
            |β| * (P.gap n : ℝ) := by
          have hg : (P.evalNat (n + 1) : ℝ) - (P.evalNat n : ℝ) = (P.gap n : ℝ) := by
            have := P.evalNat_add_gap n
            have hR : (P.evalNat n : ℝ) + (P.gap n : ℝ) = (P.evalNat (n + 1) : ℝ) := by
              exact_mod_cast this
            linarith
          rw [← mul_sub, hg, abs_mul]
          congr 1
          exact abs_of_nonneg (Nat.cast_nonneg _)
        have hgn_le : (P.gap n : ℝ) ≤ (P.gap (N - 1) : ℝ) := by
          exact_mod_cast P.gap_mono (by omega)
        calc
          (P.gap n : ℝ) * ‖e (β * (P.evalNat (n + 1) : ℝ)) - e (β * (P.evalNat n : ℝ))‖
              ≤ (P.gap n : ℝ) * (2 * Real.pi * (|β| * (P.gap n : ℝ))) := by
                rw [← harg]
                exact mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg _)
          _ ≤ (P.gap n : ℝ) * (2 * Real.pi * (|β| * (P.gap (N - 1) : ℝ))) := by gcongr
          _ = 2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (P.gap n : ℝ) := by ring
      calc
        ‖((P.gap (n + 1) : ℂ) - (P.gap n : ℂ)) * e (β * (P.evalNat (n + 1) : ℝ)) +
            (P.gap n : ℂ) * (e (β * (P.evalNat (n + 1) : ℝ)) - e (β * (P.evalNat n : ℝ)))‖
            ≤ ‖((P.gap (n + 1) : ℂ) - (P.gap n : ℂ)) * e (β * (P.evalNat (n + 1) : ℝ))‖ +
              ‖(P.gap n : ℂ) * (e (β * (P.evalNat (n + 1) : ℝ)) - e (β * (P.evalNat n : ℝ)))‖ :=
              norm_add_le _ _
        _ ≤ ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) +
              2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (P.gap n : ℝ) := by linarith
    have htele : ∑ n ∈ Finset.range (N - 1), ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) =
        (P.gap (N - 1) : ℝ) - (P.gap 0 : ℝ) := by
      exact Finset.sum_range_sub (fun n => (P.gap n : ℝ)) (N - 1)
    have hgap_sum_le : ∑ n ∈ Finset.range (N - 1), (P.gap n : ℝ) ≤ (T : ℝ) := by
      have hsub : Finset.range (N - 1) ⊆ Finset.range N := Finset.range_mono (by omega)
      calc
        ∑ n ∈ Finset.range (N - 1), (P.gap n : ℝ)
            ≤ ∑ n ∈ Finset.range N, (P.gap n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        _ = (T : ℝ) := by exact_mod_cast P.sum_gap_range N
    have habel_bound :
        ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1) -
          ∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ ≤
        4 * (q : ℝ) * (P.gap (N - 1) : ℝ) +
        4 * Real.pi * (q : ℝ) * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ) := by
      have h1 : ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1)‖ ≤ 2 * (q : ℝ) * (P.gap (N - 1) : ℝ) := by
        rw [norm_mul, hphi_last]
        exact mul_le_mul_of_nonneg_right (hG N) (Nat.cast_nonneg _)
      have h2 : ‖∑ n ∈ Finset.range (N - 1),
            (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ ≤
          2 * (q : ℝ) * (P.gap (N - 1) : ℝ) +
          4 * Real.pi * (q : ℝ) * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ) := by
        calc
          ‖∑ n ∈ Finset.range (N - 1),
              (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖
              ≤ ∑ n ∈ Finset.range (N - 1),
                  ‖(∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.range (N - 1),
                ‖∑ k ∈ Finset.range (n + 1), g k‖ * ‖φ (n + 1) - φ n‖ := by
                refine Finset.sum_congr rfl fun n _ => norm_mul _ _
          _ ≤ ∑ n ∈ Finset.range (N - 1),
                (2 * (q : ℝ)) * (((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) +
                  2 * Real.pi * |β| * (P.gap (N - 1) : ℝ) * (P.gap n : ℝ)) := by
                refine Finset.sum_le_sum fun n hn =>
                  mul_le_mul (hG (n + 1)) (hphi_diff n hn) (norm_nonneg _) (by positivity)
          _ = (2 * (q : ℝ)) * (∑ n ∈ Finset.range (N - 1), ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ))) +
              (2 * (q : ℝ)) * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) *
                (∑ n ∈ Finset.range (N - 1), (P.gap n : ℝ)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
                ring
          _ ≤ (2 * (q : ℝ)) * (P.gap (N - 1) : ℝ) +
              (2 * (q : ℝ)) * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) * (T : ℝ) := by
                rw [htele]
                have hgap0 : (0 : ℝ) ≤ (P.gap 0 : ℝ) := Nat.cast_nonneg _
                have hA : (2 * (q : ℝ)) * ((P.gap (N - 1) : ℝ) - (P.gap 0 : ℝ)) ≤
                    (2 * (q : ℝ)) * (P.gap (N - 1) : ℝ) := by nlinarith
                have hB : (2 * (q : ℝ)) * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) *
                    (∑ n ∈ Finset.range (N - 1), (P.gap n : ℝ)) ≤
                    (2 * (q : ℝ)) * (2 * Real.pi * |β| * (P.gap (N - 1) : ℝ)) * (T : ℝ) :=
                  mul_le_mul_of_nonneg_left hgap_sum_le (by positivity)
                linarith
          _ = 2 * (q : ℝ) * (P.gap (N - 1) : ℝ) +
              4 * Real.pi * (q : ℝ) * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ) := by ring
      calc
        ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1) -
            ∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖
            ≤ ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1)‖ +
              ‖∑ n ∈ Finset.range (N - 1),
                (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ := norm_sub_le _ _
        _ ≤ 4 * (q : ℝ) * (P.gap (N - 1) : ℝ) +
            4 * Real.pi * (q : ℝ) * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ) := by linarith
    have hgap_T : (P.gap (N - 1) : ℝ) / (T : ℝ) ≤ (P.deg : ℝ) / (N : ℝ) := by
      have h := P.mul_gap_pred_le_deg_mul_evalNat N (by omega)
      have hR : (N : ℝ) * (P.gap (N - 1) : ℝ) ≤ (P.deg : ℝ) * (T : ℝ) := by exact_mod_cast h
      rw [div_le_div_iff₀ hT_posR hN_posR]
      linarith
    have hqMR : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqM
    calc
      (T : ℝ)⁻¹ * ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1) -
          ∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖
          ≤ (T : ℝ)⁻¹ * (4 * (q : ℝ) * (P.gap (N - 1) : ℝ) +
              4 * Real.pi * (q : ℝ) * |β| * (P.gap (N - 1) : ℝ) * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left habel_bound (inv_nonneg.mpr hT_posR.le)
      _ = 4 * (q : ℝ) * ((P.gap (N - 1) : ℝ) / (T : ℝ)) +
          4 * Real.pi * ((q : ℝ) * |β|) * (P.gap (N - 1) : ℝ) := by
            field_simp [hT_posR.ne']
      _ ≤ 4 * (M : ℝ) * ((P.deg : ℝ) / (N : ℝ)) +
          4 * Real.pi * (1 / (Q : ℝ)) * (P.gap (N - 1) : ℝ) := by
            have hA : 4 * (q : ℝ) * ((P.gap (N - 1) : ℝ) / (T : ℝ)) ≤
                4 * (M : ℝ) * ((P.deg : ℝ) / (N : ℝ)) := by gcongr
            have hB : 4 * Real.pi * ((q : ℝ) * |β|) * (P.gap (N - 1) : ℝ) ≤
                4 * Real.pi * (1 / (Q : ℝ)) * (P.gap (N - 1) : ℝ) := by gcongr
            linarith
      _ = 4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) +
          4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by ring
  calc
    ‖(completeSum P a q / (q : ℂ)) * (((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, φ n) +
        ((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, g n * φ n‖
        ≤ ‖(completeSum P a q / (q : ℂ)) * (((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, φ n)‖ +
          ‖((T : ℂ)⁻¹) * ∑ n ∈ Finset.range N, g n * φ n‖ := norm_add_le _ _
    _ ≤ ‖completeSum P a q‖ / (q : ℝ) +
        (4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) + 4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ)) := by
          linarith
    _ = ‖completeSum P a q‖ / (q : ℝ) +
        4 * (P.deg : ℝ) * (M : ℝ) / (N : ℝ) +
        4 * Real.pi * (P.gap (N - 1) : ℝ) / (Q : ℝ) := by ring

end Erdos439
