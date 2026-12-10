module

public import Erdos1122.Primes
public import Erdos1122.Moments
public import Mathlib.NumberTheory.SelbergSieve

/-!
# Selberg Upper-Bound Sieve for Prime Intervals `[P, Q]`

Built directly on `Mathlib.NumberTheory.SelbergSieve` (`BoundingSieve`), we prove the
fundamental interval sieve bound (`selberg_interval_sieve`): for all `2 ≤ P < Q` and `Q ^ 300 ≤ Y`,
`#{k ∈ Ioc 0 ⌊Y⌋₊ | ∀ p ∈ primesLE ⌊Q⌋₊, P < p → ¬ p ∣ k} ≤ (2 * exp 64 + 1) * Y * log P / log Q`.
-/

@[expose] public section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

namespace Erdos1122

noncomputable section

private lemma squarefree_eq_prod_primeFactors {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hne : n ≠ 0 := hn.ne_zero
  have h1 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa [Nat.support_factorization, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hne
  nth_rw 2 [← h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hv_pos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))
  have hv_le1 : n.factorization p ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hdvd : p * p ∣ n := by
      rw [← sq]; exact (hp_pr.pow_dvd_iff_le_factorization hne).2 hgt
    exact hp_pr.not_isUnit (hn p hdvd)
  have hv1 : n.factorization p = 1 := by omega
  rw [hv1, pow_one]

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp_pr, hp_dvd, _⟩
    induction T using Finset.induction_on with
    | empty => simp only [Finset.prod_empty] at hp_dvd; exact (hp_pr.not_dvd_one hp_dvd).elim
    | @insert a T haT ih =>
      rw [Finset.prod_insert haT] at hp_dvd
      rcases hp_pr.dvd_mul.1 hp_dvd with ha | hT'
      · rw [(Nat.prime_dvd_prime_iff_eq hp_pr (hT a (mem_insert_self a T))).1 ha]
        exact mem_insert_self a T
      · exact mem_insert_of_mem (ih (fun q hq => hT q (mem_insert_of_mem hq)) hT'
          (Finset.prod_pos fun q hq => (hT q (mem_insert_of_mem hq)).pos).ne')
  · intro hpT
    exact ⟨hT p hpT, Finset.dvd_prod_of_mem id hpT,
      (Finset.prod_pos fun q hq => (hT q hq).pos).ne'⟩

/-- Explicit Selberg upper bound for counting integers in `Ioc 0 ⌊Y⌋₊` coprime to a squarefree
product `B` of primes, with truncation parameter `Z : ℕ`:
`#{k ∈ Ioc 0 ⌊Y⌋₊ | Nat.Coprime B k} ≤ Y / G + Z ^ 2`, where
`G = ∑ l ∈ B.divisors.filter (· ≤ Z), ∏ p ∈ l.primeFactors, (1 / ((p : ℝ) - 1))`. -/
theorem selberg_squarefree_bound {B : ℕ} (hB_sf : Squarefree B) (hB_pos : 0 < B)
    {Y : ℝ} (hY : 1 ≤ Y) {Z : ℕ} (hZ : 1 ≤ Z) :
    let g : ℕ → ℝ := fun l => ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)
    let G : ℝ := ∑ l ∈ B.divisors.filter (· ≤ Z), g l
    (((Ioc 0 ⌊Y⌋₊).filter (fun k => Nat.Coprime B k)).card : ℝ) ≤ Y / G + (Z : ℝ) ^ 2 := by
  intro g G
  have hY_pos : 0 < Y := by linarith
  let nu : ArithmeticFunction ℝ :=
    { toFun := fun d => if d = 0 then 0 else (1 : ℝ) / (d : ℝ)
      map_zero' := by simp }
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by simp [nu], ?_⟩
    intro a b _
    by_cases ha : a = 0
    · simp [nu, ha]
    · by_cases hb : b = 0
      · simp [nu, hb]
      · simp only [nu, ArithmeticFunction.coe_mk, ha, hb, mul_ne_zero ha hb, ite_false, Nat.cast_mul]
        ring
  let s : BoundingSieve :=
    { support := Ioc 0 ⌊Y⌋₊
      prodPrimes := B
      prodPrimes_squarefree := hB_sf
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := Y
      nu := nu
      nu_mult := hnu_mult
      nu_pos_of_prime := fun p hp _ => by
        change (if p = 0 then (0 : ℝ) else 1 / (p : ℝ)) > 0
        rw [ite_eq_right hp.ne_zero]
        exact div_pos zero_lt_one (by exact_mod_cast hp.pos)
      nu_lt_one_of_prime := fun p hp _ => by
        change (if p = 0 then (0 : ℝ) else 1 / (p : ℝ)) < 1
        rw [ite_eq_right hp.ne_zero]
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        rw [div_lt_one (by linarith)]; linarith }
  have hsel_eq : ∀ l : ℕ, l ∣ B → s.selbergTerms l = g l := by
    intro l hl
    have hl_sf : Squarefree l := hB_sf.squarefree_of_dvd hl
    have hl_ne0 : l ≠ 0 := hl_sf.ne_zero
    rw [s.selbergTerms_apply l]
    have hnu_l : s.nu l = ∏ p ∈ l.primeFactors, (1 : ℝ) / (p : ℝ) := by
      change (if l = 0 then (0 : ℝ) else 1 / (l : ℝ)) = _
      rw [ite_eq_right hl_ne0]
      nth_rw 1 [← squarefree_eq_prod_primeFactors hl_sf]
      rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => (one_div _).symm
    rw [hnu_l, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    change (1 / (p : ℝ)) * (1 - (if p = 0 then 0 else (1 : ℝ) / (p : ℝ)))⁻¹ = 1 / ((p : ℝ) - 1)
    rw [ite_eq_right hp_pr.ne_zero]
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp [hpm, hp0]
  have hg_pos : ∀ l : ℕ, 0 < g l := fun l =>
    Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_pos zero_lt_one (by linarith)
  have hG_pos : 0 < G := by
    have h1mem : 1 ∈ B.divisors.filter (· ≤ Z) :=
      mem_filter.2 ⟨Nat.one_mem_divisors.2 hB_pos.ne', hZ⟩
    have h1_le : g 1 ≤ G := Finset.single_le_sum (fun l _ => (hg_pos l).le) h1mem
    have hg1 : g 1 = 1 := by simp [g]
    linarith
  let y : ℕ → ℝ := fun l => if l ≤ Z then ((μ l : ℤ) : ℝ) * s.selbergTerms l / G else 0
  let w : ℕ → ℝ := fun d =>
    if d ∣ B then (d : ℝ) * ∑ m ∈ B.divisors, if d ∣ m then ((μ (m / d) : ℤ) : ℝ) * y m else 0
    else 0
  -- Property 1: Möbius inversion `∑_{d ∣ B, l ∣ d} s.nu d * w d = y l`
  have hmob_inv : ∀ l ∈ B.divisors,
      (∑ d ∈ B.divisors, if l ∣ d then s.nu d * w d else 0) = y l := by
    intro l hl
    have hl_dvd : l ∣ B := Nat.dvd_of_mem_divisors hl
    have hterm : ∀ d ∈ B.divisors,
        (if l ∣ d then s.nu d * w d else 0) =
        ∑ m ∈ B.divisors, if l ∣ d ∧ d ∣ m then ((μ (m / d) : ℤ) : ℝ) * y m else 0 := by
      intro d hd
      have hd_dvd : d ∣ B := Nat.dvd_of_mem_divisors hd
      have hd_ne0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd hB_pos)
      have hnu_d : s.nu d * (d : ℝ) = 1 := by
        change (if d = 0 then (0 : ℝ) else 1 / (d : ℝ)) * (d : ℝ) = 1
        rw [ite_eq_right hd_ne0]
        exact one_div_mul_cancel (by exact_mod_cast hd_ne0)
      by_cases hld : l ∣ d
      · simp only [hld, true_and, ite_true, w, hd_dvd]
        rw [← mul_assoc, hnu_d, one_mul]
      · simp [hld]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ m ∈ B.divisors,
        (∑ d ∈ B.divisors, if l ∣ d ∧ d ∣ m then ((μ (m / d) : ℤ) : ℝ) * y m else 0) =
        if m = l then y l else 0 := by
      intro m hm
      have hm_dvd : m ∣ B := Nat.dvd_of_mem_divisors hm
      by_cases hlm : l ∣ m
      · have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hB_pos
        have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hl_dvd hB_pos
        have hq_pos : 0 < m / l := Nat.div_pos (Nat.le_of_dvd hm_pos hlm) hl_pos
        have hbij : ∑ d ∈ B.divisors, (if l ∣ d ∧ d ∣ m then ((μ (m / d) : ℤ) : ℝ) * y m else 0) =
            (∑ t ∈ (m / l).divisors, ((μ t : ℤ) : ℝ)) * y m := by
          rw [← Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
          · intro d hd
            rw [mem_filter] at hd; rw [Nat.mem_divisors]
            refine ⟨?_, hq_pos.ne'⟩
            obtain ⟨k, rfl⟩ := hd.2.1
            obtain ⟨r, hr⟩ := hd.2.2
            have hml : m / l = k * r := by rw [hr, mul_assoc, Nat.mul_div_cancel_left _ hl_pos]
            have hmd : m / (l * k) = r := by
              rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (hd.2.2.trans hm_dvd) hB_pos)]
            rw [hml, hmd]; exact dvd_mul_left r k
          · intro d₁ hd₁ d₂ hd₂ heq
            rw [mem_filter] at hd₁ hd₂
            have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (hd₁.2.2.trans hm_dvd) hB_pos
            have h1 := Nat.mul_div_cancel' hd₁.2.2
            have h2 := Nat.mul_div_cancel' hd₂.2.2
            have hq_pos1 : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm_pos hd₁.2.2) hd1_pos
            rw [heq] at h1 hq_pos1
            exact Nat.eq_of_mul_eq_mul_right hq_pos1 (h1.trans h2.symm)
          · intro t ht
            rw [Nat.mem_divisors] at ht
            have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht.1 hq_pos
            have ht_dvd_m : t ∣ m := ht.1.trans (Nat.div_dvd_of_dvd hlm)
            set d := m / t
            have hd_dvd_m : d ∣ m := Nat.div_dvd_of_dvd ht_dvd_m
            have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hm_pos ht_dvd_m) ht_pos
            have hl_dvd_d : l ∣ d := by
              obtain ⟨k, hk⟩ := ht.1
              refine ⟨k, ?_⟩
              have hmul : (l * k) * t = m := by
                rw [mul_right_comm, mul_assoc, ← hk, Nat.mul_div_cancel' hlm]
              exact (Nat.div_eq_of_eq_mul_left ht_pos hmul.symm)
            refine ⟨d, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd_dvd_m.trans hm_dvd, hB_pos.ne'⟩, hl_dvd_d, hd_dvd_m⟩, ?_⟩
            have hmul : d * t = m := Nat.div_mul_cancel ht_dvd_m
            exact Nat.div_eq_of_eq_mul_right hd_pos hmul.symm
          · intro _ _; rfl
        rw [hbij]
        have hmob_sum : ∑ t ∈ (m / l).divisors, ((μ t : ℤ) : ℝ) = if m / l = 1 then 1 else 0 := by
          have hZ_sum : ∑ t ∈ (m / l).divisors, (μ t : ℤ) = if m / l = 1 then 1 else 0 := by
            have h := ArithmeticFunction.coe_mul_zeta_apply (f := (μ : ArithmeticFunction ℤ)) (x := m / l)
            rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
            simpa [ArithmeticFunction.one_apply] using h.symm
          exact_mod_cast hZ_sum
        rw [hmob_sum]
        have hiff : m / l = 1 ↔ m = l := by
          constructor
          · intro h1; rw [← Nat.mul_div_cancel' hlm, h1, mul_one]
          · rintro rfl; exact Nat.div_self hl_pos
        by_cases hml : m = l
        · subst hml; simp [hiff.2 rfl]
        · have hne : m / l ≠ 1 := mt hiff.1 hml
          simp [hml, hne]
      · have hne : m ≠ l := fun h => hlm (h ▸ dvd_refl l)
        simp only [hne, ite_false]
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ (l ∣ d ∧ d ∣ m) := fun h => hlm (h.1.trans h.2)
        simp [hnot]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' B.divisors l, ite_eq_left hl]
  -- Property 2: `w 1 = 1`
  have hw1 : w 1 = 1 := by
    dsimp [w, y]
    simp only [one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one]
    have hmu_sq : ∀ m ∈ B.divisors, ((μ m : ℤ) : ℝ) * (if m ≤ Z then ((μ m : ℤ) : ℝ) * s.selbergTerms m / G else 0) =
        if m ≤ Z then g m / G else 0 := by
      intro m hm
      have hm_dvd : m ∣ B := Nat.dvd_of_mem_divisors hm
      have hm_sf : Squarefree m := hB_sf.squarefree_of_dvd hm_dvd
      have hmsq : ((μ m : ℤ) : ℝ) ^ 2 = 1 := by
        have h1 : (μ m : ℤ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hm_sf, ← pow_mul, mul_comm, pow_mul]; norm_num
        exact_mod_cast h1
      split_ifs
      · rw [hsel_eq m hm_dvd]
        calc ((μ m : ℤ) : ℝ) * (((μ m : ℤ) : ℝ) * g m / G)
            = ((μ m : ℤ) : ℝ) ^ 2 * (g m / G) := by ring
          _ = g m / G := by rw [hmsq, one_mul]
      · simp
    rw [Finset.sum_congr rfl hmu_sq, ← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hG_pos.ne'
  -- Property 3: `w d = 0` for `d > Z` and `|w d| ≤ 1` for all `d`
  have hw_zero_gt : ∀ d : ℕ, Z < d → w d = 0 := by
    intro d hd
    dsimp [w]
    split_ifs with hdB
    · have h0 : ∑ m ∈ B.divisors, (if d ∣ m then ((μ (m / d) : ℤ) : ℝ) * y m else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        split_ifs with hdm
        · have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hm) hB_pos
          have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos hdm
          have hnot : ¬ m ≤ Z := by omega
          simp [y, hnot]
        · rfl
      rw [h0, mul_zero]
    · rfl
  have hw_abs_le1 : ∀ d : ℕ, |w d| ≤ 1 := by
    intro d
    dsimp [w]
    split_ifs with hdB
    · have hd_sf : Squarefree d := hB_sf.squarefree_of_dvd hdB
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdB hB_pos
      have hsum_eq : ∑ m ∈ B.divisors, (if d ∣ m then ((μ (m / d) : ℤ) : ℝ) * y m else 0) =
          (((μ d : ℤ) : ℝ) * g d / G) * ∑ r ∈ (B / d).divisors.filter (fun r => d * r ≤ Z), g r := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hdrop : ∑ m ∈ B.divisors.filter (fun m => d ∣ m), ((μ (m / d) : ℤ) : ℝ) * y m =
            ∑ m ∈ B.divisors.filter (fun m => d ∣ m ∧ m ≤ Z), ((μ (m / d) : ℤ) : ℝ) * y m := by
          symm
          refine Finset.sum_subset (fun m hm => by rw [mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
            (fun m hm1 hm2 => by
              rw [mem_filter] at hm1 hm2
              have hnot : ¬ m ≤ Z := fun hle => hm2 ⟨hm1.1, hm1.2, hle⟩
              simp [y, hnot])
        rw [hdrop]
        refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
        · intro m hm
          rw [mem_filter, Nat.mem_divisors] at hm
          rw [mem_filter, Nat.mem_divisors]
          have hq_pos : 0 < B / d := Nat.div_pos (Nat.le_of_dvd hB_pos hdB) hd_pos
          refine ⟨⟨?_, hq_pos.ne'⟩, by rw [Nat.mul_div_cancel' hm.2.1]; exact hm.2.2⟩
          obtain ⟨k, hk⟩ := hm.1.1
          obtain ⟨r, rfl⟩ := hm.2.1
          rw [Nat.mul_div_cancel_left r hd_pos]
          refine ⟨k, ?_⟩
          have : d * (r * k) = B := by rw [← mul_assoc]; exact hk.symm
          exact (Nat.div_eq_of_eq_mul_right hd_pos this.symm)
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [mem_filter] at hm₁ hm₂
          rw [← Nat.mul_div_cancel' hm₁.2.1, ← Nat.mul_div_cancel' hm₂.2.1, heq]
        · intro r hr
          rw [mem_filter, Nat.mem_divisors] at hr
          refine ⟨d * r, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, hB_pos.ne'⟩, dvd_mul_right d r, hr.2⟩,
            Nat.mul_div_cancel_left r hd_pos⟩
          have hmul := mul_dvd_mul_left d hr.1.1
          rwa [Nat.mul_div_cancel' hdB] at hmul
        · intro m hm
          rw [mem_filter, Nat.mem_divisors] at hm
          set r := m / d
          have hmr : d * r = m := Nat.mul_div_cancel' hm.2.1
          have hm_dvd : m ∣ B := hm.1.1
          have hcop : d.Coprime r :=
            (Nat.squarefree_mul_iff.1 (hmr.symm ▸ hB_sf.squarefree_of_dvd hm_dvd)).1
          have hmu_mul : (μ m : ℤ) = (μ d : ℤ) * (μ r : ℤ) := by
            rw [← hmr]; exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
          have hmu_r_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by
            have hr_sf : Squarefree r := hB_sf.squarefree_of_dvd ((hmr ▸ dvd_mul_left r d).trans hm_dvd)
            have h1 : (μ r : ℤ) ^ 2 = 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hr_sf, ← pow_mul, mul_comm, pow_mul]; norm_num
            exact_mod_cast h1
          have hg_mul : g m = g d * g r := by
            dsimp [g]; rw [← hmr, hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
          dsimp [y]
          rw [ite_eq_left hm.2.2, hsel_eq m hm_dvd, hmu_mul, hg_mul]
          push_cast
          have hsimp : ((μ r : ℤ) : ℝ) * (((μ d : ℤ) : ℝ) * ((μ r : ℤ) : ℝ) * (g d * g r) / G) =
              ((μ r : ℤ) : ℝ) ^ 2 * (((μ d : ℤ) : ℝ) * g d / G * g r) := by ring
          rw [hsimp, hmu_r_sq, one_mul]
      rw [hsum_eq]
      have hdg_eq : (d : ℝ) * g d = ∑ u ∈ d.divisors, g u := by
        have hprod1 : (d : ℝ) * g d = ∏ p ∈ d.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
          nth_rw 1 [← squarefree_eq_prod_primeFactors hd_sf]
          rw [Nat.cast_prod]; dsimp [g]; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hpm]; ring
        rw [hprod1, Finset.prod_one_add]
        refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
        · intro T hT
          rw [mem_powerset] at hT
          refine Nat.mem_divisors.2 ⟨?_, hd_pos.ne'⟩
          rw [← squarefree_eq_prod_primeFactors hd_sf]
          exact Finset.prod_dvd_prod_of_subset T d.primeFactors id hT
        · intro T₁ hT₁ T₂ hT₂ heq
          rw [mem_powerset] at hT₁ hT₂
          have h1 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hT₁ hp))
          have h2 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hT₂ hp))
          rw [← h1, ← h2, heq]
        · intro u hu
          rw [Nat.mem_divisors] at hu
          exact ⟨u.primeFactors, mem_powerset.2 (Nat.primeFactors_mono hu.1 hd_pos.ne'),
            squarefree_eq_prod_primeFactors (hd_sf.squarefree_of_dvd hu.1)⟩
        · intro T hT
          rw [mem_powerset] at hT
          dsimp [g]; rw [primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hT hp))]
      have hprod_le_G : (d : ℝ) * g d * ∑ r ∈ (B / d).divisors.filter (fun r => d * r ≤ Z), g r ≤ G := by
        rw [hdg_eq, Finset.sum_mul_sum, ← Finset.sum_product']
        have hcop_Bd : d.Coprime (B / d) :=
          (Nat.squarefree_mul_iff.1 (by rwa [Nat.mul_div_cancel' hdB])).1
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
            ((d.divisors ×ˢ (B / d).divisors.filter (fun r => d * r ≤ Z) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          rintro ⟨u₁, r₁⟩ hp₁ ⟨u₂, r₂⟩ hp₂ heq
          simp only [Finset.mem_coe, mem_product, mem_filter, Nat.mem_divisors] at hp₁ hp₂
          have h1 : u₁.Coprime r₂ := hcop_Bd.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1.1
          have h2 : u₂.Coprime r₁ := hcop_Bd.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1.1
          have hu : u₁ = u₂ := Nat.dvd_antisymm
            (h1.dvd_of_dvd_mul_right (by dsimp at heq; rw [← heq]; exact dvd_mul_right u₁ r₁))
            (h2.dvd_of_dvd_mul_right (by dsimp at heq; rw [heq]; exact dvd_mul_right u₂ r₂))
          have hr : r₁ = r₂ := Nat.dvd_antisymm
            (h2.symm.dvd_of_dvd_mul_left (by dsimp at heq; rw [← heq]; exact dvd_mul_left r₁ u₁))
            (h1.symm.dvd_of_dvd_mul_left (by dsimp at heq; rw [heq]; exact dvd_mul_left r₂ u₂))
          exact Prod.ext hu hr
        have hterm_eq : ∀ p ∈ d.divisors ×ˢ (B / d).divisors.filter (fun r => d * r ≤ Z),
            g p.1 * g p.2 = g (p.1 * p.2) := by
          rintro ⟨u, r⟩ hp
          simp only [mem_product, mem_filter, Nat.mem_divisors] at hp
          have hcop_ur : u.Coprime r := hcop_Bd.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hp.2.1.1
          dsimp [g]; rw [hcop_ur.primeFactors_mul, Finset.prod_union hcop_ur.disjoint_primeFactors]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => (hg_pos l).le
        intro l hl
        rw [mem_image] at hl
        obtain ⟨⟨u, r⟩, hp, rfl⟩ := hl
        simp only [mem_product, mem_filter, Nat.mem_divisors] at hp ⊢
        refine ⟨⟨?_, hB_pos.ne'⟩, ?_⟩
        · have hmul := mul_dvd_mul hp.1.1 hp.2.1.1
          rwa [Nat.mul_div_cancel' hdB] at hmul
        · exact (Nat.mul_le_mul_right r (Nat.le_of_dvd hd_pos hp.1.1)).trans hp.2.2
      have habs_mu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
        have h1 : |(μ d : ℤ)| ≤ 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sf, abs_pow, abs_neg, abs_one, one_pow]
        exact_mod_cast h1
      set S_r := ∑ r ∈ (B / d).divisors.filter (fun r => d * r ≤ Z), g r
      have hSr_nn : 0 ≤ S_r := Finset.sum_nonneg fun r _ => (hg_pos r).le
      have hrew : (d : ℝ) * (((μ d : ℤ) : ℝ) * g d / G * S_r) =
          ((μ d : ℤ) : ℝ) * (((d : ℝ) * g d * S_r) / G) := by ring
      have hfrac_nn : 0 ≤ ((d : ℝ) * g d * S_r) / G :=
        div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (hg_pos d).le) hSr_nn) hG_pos.le
      rw [hrew, abs_mul, abs_of_nonneg hfrac_nn]
      calc |((μ d : ℤ) : ℝ)| * (((d : ℝ) * g d * S_r) / G)
          ≤ 1 * (G / G) := mul_le_mul habs_mu (div_le_div_of_nonneg_right hprod_le_G hG_pos.le) hfrac_nn zero_le_one
        _ = 1 := by rw [one_mul, div_self hG_pos.ne']
    · simp
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hterm : ∀ l ∈ B.divisors,
        (s.selbergTerms l)⁻¹ * (∑ d ∈ B.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2 =
        if l ≤ Z then g l / G ^ 2 else 0 := by
      intro l hl
      have hl_dvd : l ∣ B := Nat.dvd_of_mem_divisors hl
      have hl_sf : Squarefree l := hB_sf.squarefree_of_dvd hl_dvd
      rw [hmob_inv l hl]
      dsimp [y]
      split_ifs with hlZ
      · have hmsq : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
          have h1 : (μ l : ℤ) ^ 2 = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hl_sf, ← pow_mul, mul_comm, pow_mul]; norm_num
          exact_mod_cast h1
        rw [hsel_eq l hl_dvd]
        have hg_ne : g l ≠ 0 := (hg_pos l).ne'
        calc (g l)⁻¹ * (((μ l : ℤ) : ℝ) * g l / G) ^ 2
            = ((μ l : ℤ) : ℝ) ^ 2 * ((g l)⁻¹ * g l * (g l / G ^ 2)) := by ring
          _ = 1 * (1 * (g l / G ^ 2)) := by rw [hmsq, inv_mul_cancel₀ hg_ne]
          _ = g l / G ^ 2 := by ring
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_div]
    change G / G ^ 2 = 1 / G
    field_simp [hG_pos.ne']
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤ (Z : ℝ) ^ 2 := by
    have hrem_le1 : ∀ d ∈ B.divisors, |s.rem d| ≤ 1 := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hB_pos
      have hcard := card_multiples_bounds hY_pos.le hd_pos
      have hms : s.multSum d = (((Ioc 0 ⌊Y⌋₊).filter (fun n => d ∣ n)).card : ℝ) := by
        dsimp [BoundingSieve.multSum, s]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hnuY : s.nu d * s.totalMass = Y / (d : ℝ) := by
        change (if d = 0 then (0 : ℝ) else 1 / (d : ℝ)) * Y = Y / (d : ℝ)
        rw [ite_eq_right hd_pos.ne']; ring
      change |s.multSum d - s.nu d * s.totalMass| ≤ 1
      rw [hms, hnuY, abs_le]
      constructor <;> linarith [hcard.1, hcard.2]
    calc s.errSum (BoundingSieve.lambdaSquared w)
        = ∑ d ∈ B.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d| := rfl
      _ ≤ ∑ d ∈ B.divisors, |BoundingSieve.lambdaSquared w d| :=
          Finset.sum_le_sum fun d hd => mul_le_of_le_one_right (abs_nonneg _) (hrem_le1 d hd)
      _ ≤ ∑ d ∈ B.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
          refine Finset.sum_le_sum fun d _ => ?_
          dsimp [BoundingSieve.lambdaSquared]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
          split_ifs <;> simp [abs_mul]
      _ ≤ ∑ d1 ∈ Ioc 0 Z, ∑ d2 ∈ Ioc 0 Z, (1 : ℝ) := by
          have hswap : ∑ d ∈ B.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) ≤
              ∑ d1 ∈ B.divisors, ∑ d2 ∈ B.divisors, |w d1| * |w d2| := by
            have hle1 : ∀ d ∈ B.divisors,
                ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) ≤
                ∑ d1 ∈ B.divisors, ∑ d2 ∈ B.divisors, (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) := by
              intro d hd
              have hsub : d.divisors ⊆ B.divisors := Nat.divisors_subset_of_dvd hB_pos.ne' (Nat.dvd_of_mem_divisors hd)
              refine (Finset.sum_le_sum fun d1 _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            refine (Finset.sum_le_sum hle1).trans ?_
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun d1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun d2 _ => ?_
            rw [Finset.sum_ite_eq' B.divisors (Nat.lcm d1 d2)]
            split_ifs
            · exact le_rfl
            · positivity
          refine hswap.trans ?_
          have hdrop : ∑ d1 ∈ B.divisors, ∑ d2 ∈ B.divisors, |w d1| * |w d2| ≤
              (∑ _d1 ∈ Ioc 0 Z, (1 : ℝ)) * (∑ _d2 ∈ Ioc 0 Z, (1 : ℝ)) := by
            rw [← Finset.sum_mul_sum]
            have hone : ∑ d ∈ B.divisors, |w d| ≤ ∑ _d ∈ Ioc 0 Z, (1 : ℝ) := by
              have hsub_supp : B.divisors.filter (· ≤ Z) ⊆ Ioc 0 Z := fun d hd => by
                rw [mem_filter, Nat.mem_divisors] at hd
                exact mem_Ioc.2 ⟨Nat.pos_of_dvd_of_pos hd.1.1 hB_pos, hd.2⟩
              calc ∑ d ∈ B.divisors, |w d|
                  = ∑ d ∈ B.divisors.filter (· ≤ Z), |w d| := by
                    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd1 hd2 => ?_
                    have hgt : Z < d := by by_contra hle; exact hd2 (mem_filter.2 ⟨hd1, by omega⟩)
                    rw [hw_zero_gt d hgt, abs_zero]
                _ ≤ ∑ _d ∈ B.divisors.filter (· ≤ Z), (1 : ℝ) := Finset.sum_le_sum fun d _ => hw_abs_le1 d
                _ ≤ ∑ _d ∈ Ioc 0 Z, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ => zero_le_one
            exact mul_le_mul hone hone (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => zero_le_one)
          simpa [Finset.sum_mul_sum] using hdrop
      _ = (Z : ℝ) ^ 2 := by simp [sq]
  have hsift := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  have hsift_eq : s.siftedSum = (((Ioc 0 ⌊Y⌋₊).filter (fun k => Nat.Coprime B k)).card : ℝ) := by
    dsimp [BoundingSieve.siftedSum, s]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsift_eq, hmain] at hsift
  have hYmul : Y * (1 / G) = Y / G := by ring
  linarith

/-- **Fundamental Interval Selberg Sieve**:
for all `2 ≤ P < Q` and `Q ^ 300 ≤ Y`,
`#{k ∈ Ioc 0 ⌊Y⌋₊ | ∀ p ∈ Nat.primesLE ⌊Q⌋₊, P < p → ¬ p ∣ k} ≤ (2 * exp 64 + 1) * Y * (log P / log Q)`. -/
theorem selberg_interval_sieve {P Q Y : ℝ} (hP : 2 ≤ P) (hPQ : P < Q) (hY : Q ^ (300 : ℕ) ≤ Y) :
    (((Ioc 0 ⌊Y⌋₊).filter (fun k =>
      ∀ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ => P < (p : ℝ)), ¬ p ∣ k)).card : ℝ) ≤
      (2 * Real.exp 64 + 1) * Y * (log P / log Q) := by
  have hQ_pos : 0 < Q := by linarith
  have hQ2 : 2 ≤ Q := by linarith
  have hlogP_pos : 0 < log P := log_pos (by linarith)
  have hlogQ_pos : 0 < log Q := log_pos (by linarith)
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ Q ^ (300 : ℕ) := one_le_pow₀ (by linarith)
    linarith
  have hY_pos : 0 < Y := by linarith
  by_cases hQ4 : Q < 4
  · have hcard_leY : (((Ioc 0 ⌊Y⌋₊).filter (fun k =>
        ∀ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ => P < (p : ℝ)), ¬ p ∣ k)).card : ℝ) ≤ Y := by
      calc _ ≤ ((Ioc 0 ⌊Y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (⌊Y⌋₊ : ℝ) := by simp
        _ ≤ Y := Nat.floor_le hY_pos.le
    have hratio_ge : (1 : ℝ) / 2 ≤ log P / log Q := by
      rw [le_div_iff₀ hlogQ_pos]
      have hlogQ_le : log Q ≤ 2 * log 2 := by
        have h1 := Real.log_le_log hQ_pos hQ4.le
        have h4 : log 4 = 2 * log 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
        linarith
      have hlogP_ge : log 2 ≤ log P := Real.log_le_log (by norm_num) hP
      linarith
    have hcoeff : (2 : ℝ) ≤ 2 * Real.exp 64 + 1 := by linarith [Real.add_one_le_exp (64 : ℝ)]
    have h1 : Y ≤ (2 * Real.exp 64 + 1) * Y * (log P / log Q) := by
      have hmul := mul_le_mul hcoeff hratio_ge (by norm_num) (by linarith)
      nlinarith
    exact hcard_leY.trans h1
  push Not at hQ4
  have hlogQ_ge1 : 1 ≤ log Q := by
    have hlog4 : (1 : ℝ) ≤ log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) hQ4)
  set Pr := (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ => P < (p : ℝ))
  have hPr_prime : ∀ p ∈ Pr, p.Prime := fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  set B := ∏ p ∈ Pr, p
  have hB_pos : 0 < B := Finset.prod_pos fun p hp => (hPr_prime p hp).pos
  have hB_sf : Squarefree B := by
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert q T hqT ih =>
        have hq := hT q (mem_insert_self q T)
        have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
        rw [Finset.prod_insert hqT]
        have hcop : q.Coprime (∏ p ∈ T, p) :=
          Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hq (hT' p hp)).2 (fun h => hqT (h ▸ hp))
        exact (Nat.squarefree_mul hcop).2 ⟨hq.squarefree, ih hT'⟩
    exact hgen Pr hPr_prime
  have hcop_iff : ∀ k : ℕ, Nat.Coprime B k ↔ ∀ p ∈ Pr, ¬ p ∣ k := by
    intro k
    constructor
    · intro hcop p hp hpk
      have hdg : p ∣ Nat.gcd B k := Nat.dvd_gcd (Finset.dvd_prod_of_mem id hp) hpk
      rw [hcop.gcd_eq_one] at hdg
      exact (hPr_prime p hp).not_dvd_one hdg
    · intro hndvd
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hpB : p ∣ B := hp_dvd.trans (Nat.gcd_dvd_left B k)
      have hpk : p ∣ k := hp_dvd.trans (Nat.gcd_dvd_right B k)
      have hp_in : p ∈ Pr := by
        rw [← primeFactors_prod_primes hPr_prime]
        exact Nat.mem_primeFactors.2 ⟨hp_pr, hpB, hB_pos.ne'⟩
      exact hndvd p hp_in hpk
  set Z : ℕ := ⌊Y ^ ((1 : ℝ) / 4)⌋₊
  have hQ75_le : Q ^ (75 : ℕ) ≤ Y ^ ((1 : ℝ) / 4) := by
    have h := Real.rpow_le_rpow (by positivity) hY (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast Q 300, ← Real.rpow_mul hQ_pos.le] at h
    have h75 : ((300 : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((75 : ℕ) : ℝ) := by norm_num
    rwa [h75, Real.rpow_natCast] at h
  have hZ_pos : 1 ≤ Z := by
    have h2 : (2 : ℝ) ≤ Q ^ (75 : ℕ) :=
      calc (2 : ℝ) = 2 ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ Q ^ (1 : ℕ) := pow_le_pow_left₀ (by norm_num) hQ2 1
        _ ≤ Q ^ (75 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
    exact (Nat.one_le_floor_iff _).2 (by linarith)
  have hZ_ge74 : Q ^ (74 : ℕ) ≤ (Z : ℝ) := by
    have hQ74 : (2 : ℝ) * Q ^ (74 : ℕ) ≤ Q ^ (75 : ℕ) := by
      rw [pow_succ]; nlinarith [pow_nonneg hQ_pos.le 74]
    have hQ74_ge1 : (1 : ℝ) ≤ Q ^ (74 : ℕ) := one_le_pow₀ (by linarith)
    linarith [Nat.lt_floor_add_one (Y ^ ((1 : ℝ) / 4))]
  have hsel := selberg_squarefree_bound hB_sf hB_pos hY1 hZ_pos
  simp only [hcop_iff] at hsel
  set g : ℕ → ℝ := fun l => ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)
  set G : ℝ := ∑ l ∈ B.divisors.filter (· ≤ Z), g l
  have hG_lb : (1 / (2 * Real.exp 64)) * (log Q / log P) ≤ G := by
    have hfull : ∑ l ∈ B.divisors, g l = ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [Finset.prod_one_add]
      symm
      refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
      · intro T hT; rw [mem_powerset] at hT
        exact Nat.mem_divisors.2 ⟨Finset.prod_dvd_prod_of_subset T Pr id hT, hB_pos.ne'⟩
      · intro T₁ hT₁ T₂ hT₂ heq; rw [mem_powerset] at hT₁ hT₂
        rw [← primeFactors_prod_primes (fun p hp => hPr_prime p (hT₁ hp)),
          ← primeFactors_prod_primes (fun p hp => hPr_prime p (hT₂ hp)), heq]
      · intro l hl; rw [Nat.mem_divisors] at hl
        have hsub : l.primeFactors ⊆ Pr := by
          rw [← primeFactors_prod_primes hPr_prime]
          exact Nat.primeFactors_mono hl.1 hB_pos.ne'
        exact ⟨l.primeFactors, mem_powerset.2 hsub, squarefree_eq_prod_primeFactors (hB_sf.squarefree_of_dvd hl.1)⟩
      · intro T hT; rw [mem_powerset] at hT
        dsimp [g]; rw [primeFactors_prod_primes (fun p hp => hPr_prime p (hT hp))]
    set β : ℝ := 1 / log Q
    have hβ_pos : 0 < β := div_pos zero_lt_one hlogQ_pos
    have htail_le : ∑ l ∈ B.divisors.filter (fun l => ¬ l ≤ Z), g l ≤
        (1 / 2 : ℝ) * ∑ l ∈ B.divisors, g l := by
      have hg_nn : ∀ l, 0 ≤ g l := fun l => Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg zero_le_one (by linarith)
      have hrank : ∑ l ∈ B.divisors.filter (fun l => ¬ l ≤ Z), g l ≤
          ((Z : ℝ) ^ (-β)) * ∑ l ∈ B.divisors, g l * ((l : ℝ) ^ β) := by
        rw [Finset.mul_sum]
        calc ∑ l ∈ B.divisors.filter (fun l => ¬ l ≤ Z), g l
            ≤ ∑ l ∈ B.divisors.filter (fun l => ¬ l ≤ Z), ((Z : ℝ) ^ (-β)) * (g l * ((l : ℝ) ^ β)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [mem_filter] at hl
              have hZ_lt_l : (Z : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : Z < l)
              have hZ_posR : (0 : ℝ) < Z := by exact_mod_cast hZ_pos
              have h1 : (1 : ℝ) ≤ ((l : ℝ) / (Z : ℝ)) ^ β :=
                Real.one_le_rpow ((one_le_div hZ_posR).2 hZ_lt_l.le) hβ_pos.le
              rw [Real.div_rpow (by linarith) hZ_posR.le, div_eq_mul_inv, ← Real.rpow_neg hZ_posR.le] at h1
              have hmul := mul_le_mul_of_nonneg_left h1 (hg_nn l)
              linarith [show g l * ((l : ℝ) ^ β * (Z : ℝ) ^ (-β)) = (Z : ℝ) ^ (-β) * (g l * (l : ℝ) ^ β) by ring]
          _ ≤ ∑ l ∈ B.divisors, ((Z : ℝ) ^ (-β)) * (g l * ((l : ℝ) ^ β)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ =>
                mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Z) _) (mul_nonneg (hg_nn l) (Real.rpow_nonneg (Nat.cast_nonneg l) _))
      have hfull_β : ∑ l ∈ B.divisors, g l * ((l : ℝ) ^ β) =
          ∏ p ∈ Pr, (1 + ((p : ℝ) ^ β) / ((p : ℝ) - 1)) := by
        rw [Finset.prod_one_add]
        symm
        refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
        · intro T hT; rw [mem_powerset] at hT
          exact Nat.mem_divisors.2 ⟨Finset.prod_dvd_prod_of_subset T Pr id hT, hB_pos.ne'⟩
        · intro T₁ hT₁ T₂ hT₂ heq; rw [mem_powerset] at hT₁ hT₂
          rw [← primeFactors_prod_primes (fun p hp => hPr_prime p (hT₁ hp)),
            ← primeFactors_prod_primes (fun p hp => hPr_prime p (hT₂ hp)), heq]
        · intro l hl; rw [Nat.mem_divisors] at hl
          have hsub : l.primeFactors ⊆ Pr := by
            rw [← primeFactors_prod_primes hPr_prime]
            exact Nat.primeFactors_mono hl.1 hB_pos.ne'
          exact ⟨l.primeFactors, mem_powerset.2 hsub, squarefree_eq_prod_primeFactors (hB_sf.squarefree_of_dvd hl.1)⟩
        · intro T hT; rw [mem_powerset] at hT
          have hprod_rpow : ∀ (U : Finset ℕ), ((∏ p ∈ U, p : ℕ) : ℝ) ^ β = ∏ p ∈ U, (p : ℝ) ^ β := by
            intro U
            induction U using Finset.induction_on with
            | empty => simp
            | @insert a U haU ih =>
              rw [Finset.prod_insert haU, Finset.prod_insert haU, Nat.cast_mul,
                Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg _), ih]
          dsimp [g]; rw [primeFactors_prod_primes (fun p hp => hPr_prime p (hT hp)),
            hprod_rpow T, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => by ring
      have hratio : ∏ p ∈ Pr, (1 + ((p : ℝ) ^ β) / ((p : ℝ) - 1)) ≤
          Real.exp 68 * ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
        have hfac : ∀ p ∈ Pr, 1 + ((p : ℝ) ^ β) / ((p : ℝ) - 1) ≤
            Real.exp (4 * β * log (p : ℝ) / (p : ℝ)) * (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
          intro p hp
          have hp_pr := hPr_prime p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
          have hp_leQ : (p : ℝ) ≤ Q := (Nat.le_floor_iff hQ_pos.le).1 (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1
          have hβlog : β * log (p : ℝ) ≤ 1 := by
            dsimp [β]; rw [one_div, inv_mul_eq_div, div_le_one hlogQ_pos]
            exact Real.log_le_log (by linarith) hp_leQ
          have hexp_bound : (p : ℝ) ^ β - 1 ≤ 4 * β * log (p : ℝ) := by
            rw [Real.rpow_def_of_pos (by linarith)]
            set u := log (p : ℝ) * β
            have hu0 : 0 ≤ u := mul_nonneg (log_natCast_nonneg p) hβ_pos.le
            have hu1 : u ≤ 1 := by dsimp [u]; linarith
            have hexp1_le4 : Real.exp 1 ≤ 4 := by
              have hlog4 : (1 : ℝ) ≤ log 4 := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
                linarith [half_le_log_two]
              exact (Real.exp_le_exp.2 hlog4).trans_eq (Real.exp_log (by norm_num))
            have hconv : Real.exp u ≤ 1 + (Real.exp 1 - 1) * u := by
              have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (show 0 ≤ 1 - u by linarith) hu0 (by ring)
              simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h1
              linarith
            have : log (p : ℝ) * β = β * log (p : ℝ) := mul_comm _ _
            nlinarith
          have hident : 1 + ((p : ℝ) ^ β) / ((p : ℝ) - 1) =
              (1 + ((p : ℝ) ^ β - 1) / (p : ℝ)) * (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
            have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            field_simp [hpm, hp0]; ring
          rw [hident]
          have hfac_nn : 0 ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          refine mul_le_mul_of_nonneg_right ?_ hfac_nn
          calc 1 + ((p : ℝ) ^ β - 1) / (p : ℝ)
              ≤ 1 + 4 * β * log (p : ℝ) / (p : ℝ) :=
                add_le_add le_rfl (div_le_div_of_nonneg_right hexp_bound (Nat.cast_nonneg p))
            _ ≤ Real.exp (4 * β * log (p : ℝ) / (p : ℝ)) := by linarith [Real.add_one_le_exp (4 * β * log (p : ℝ) / (p : ℝ))]
        have hpr_nn : ∀ p ∈ Pr, 0 ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) := fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPr_prime p hp).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        have hpr_β_nn : ∀ p ∈ Pr, 0 ≤ 1 + ((p : ℝ) ^ β) / ((p : ℝ) - 1) := fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPr_prime p hp).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        calc ∏ p ∈ Pr, (1 + ((p : ℝ) ^ β) / ((p : ℝ) - 1))
            ≤ ∏ p ∈ Pr, (Real.exp (4 * β * log (p : ℝ) / (p : ℝ)) * (1 + (1 : ℝ) / ((p : ℝ) - 1))) :=
              real_prod_le_prod Pr _ _ hpr_β_nn hfac
          _ = (∏ p ∈ Pr, Real.exp (4 * β * log (p : ℝ) / (p : ℝ))) * ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
              Finset.prod_mul_distrib
          _ = Real.exp (∑ p ∈ Pr, 4 * β * log (p : ℝ) / (p : ℝ)) * ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
              rw [Real.exp_sum]
          _ ≤ Real.exp 68 * ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg hpr_nn)
              have hm1 := (abs_le.1 (mertens_first hQ2)).2
              have hsub_pr : Pr ⊆ Nat.primesLE ⌊Q⌋₊ := Finset.filter_subset _ _
              calc ∑ p ∈ Pr, 4 * β * log (p : ℝ) / (p : ℝ)
                  = 4 * β * ∑ p ∈ Pr, log (p : ℝ) / (p : ℝ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
                _ ≤ 4 * β * ∑ p ∈ Nat.primesLE ⌊Q⌋₊, log (p : ℝ) / (p : ℝ) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_pr fun p _ _ =>
                      div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)) (by positivity)
                _ ≤ 4 * β * (log Q + 16) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ ≤ 4 * β * (17 * log Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = 68 := by dsimp [β]; field_simp [hlogQ_pos.ne']; ring
      have hZ_pow : (Z : ℝ) ^ (-β) ≤ Real.exp (-74) := by
        have h1 : (Q ^ (74 : ℕ)) ^ β ≤ (Z : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hZ_ge74 hβ_pos.le
        have h2 : (Q ^ (74 : ℕ)) ^ β = Real.exp 74 := by
          rw [← Real.rpow_natCast Q 74, ← Real.rpow_mul hQ_pos.le, Real.rpow_def_of_pos hQ_pos]
          congr 1; dsimp [β]; field_simp [hlogQ_pos.ne']
        rw [h2] at h1
        rw [Real.rpow_neg (Nat.cast_nonneg Z), Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos 74) h1
      have hexp_half : Real.exp (-74) * Real.exp 68 ≤ 1 / 2 := by
        rw [← Real.exp_add, show (-74 : ℝ) + 68 = -6 by norm_num, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
        linarith [Real.add_one_le_exp (6 : ℝ)]
      have hpr_nn : ∀ p ∈ Pr, 0 ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) := fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPr_prime p hp).two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      have hfull_nn : 0 ≤ ∑ l ∈ B.divisors, g l := Finset.sum_nonneg fun l _ => hg_nn l
      calc ∑ l ∈ B.divisors.filter (fun l => ¬ l ≤ Z), g l
          ≤ (Z : ℝ) ^ (-β) * ∑ l ∈ B.divisors, g l * ((l : ℝ) ^ β) := hrank
        _ = (Z : ℝ) ^ (-β) * ∏ p ∈ Pr, (1 + ((p : ℝ) ^ β) / ((p : ℝ) - 1)) := by rw [hfull_β]
        _ ≤ Real.exp (-74) * (Real.exp 68 * ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1))) :=
            mul_le_mul hZ_pow hratio (Finset.prod_nonneg fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPr_prime p hp).two_le
              have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              positivity) (Real.exp_pos _).le
        _ = (Real.exp (-74) * Real.exp 68) * ∑ l ∈ B.divisors, g l := by rw [hfull]; ring
        _ ≤ (1 / 2 : ℝ) * ∑ l ∈ B.divisors, g l := mul_le_mul_of_nonneg_right hexp_half hfull_nn
    have hG_half : (1 / 2 : ℝ) * ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤ G := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not B.divisors (· ≤ Z) g).symm
      rw [← hfull]; dsimp [G]; linarith
    have hprod_ge : Real.exp (∑ p ∈ Pr, (1 : ℝ) / p) ≤ ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [Real.exp_sum]
      refine real_prod_le_prod Pr _ _ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPr_prime p hp).two_le
      have h1 : 1 - (1 : ℝ) / p ≤ Real.exp (-((1 : ℝ) / p)) := by
        have := Real.add_one_le_exp (-((1 : ℝ) / p)); linarith
      have hpos : 0 < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      have h2 : Real.exp ((1 : ℝ) / p) ≤ (1 - (1 : ℝ) / p)⁻¹ := by
        rw [show Real.exp ((1 : ℝ) / p) = (Real.exp (-((1 : ℝ) / p)))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact inv_anti₀ hpos h1
      have h3 : (1 - (1 : ℝ) / p)⁻¹ = 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hpm]; ring
      rwa [h3] at h2
    have hm2 := (abs_le.1 (mertens_second_Ioc hP hPQ.le)).1
    have hlogP_ge_half : (1 : ℝ) / 2 ≤ log P :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hP)
    have h32 : 32 / log P ≤ 64 := by rw [div_le_iff₀ hlogP_pos]; linarith
    have hsum_ge : log (log Q / log P) - 64 ≤ ∑ p ∈ Pr, (1 : ℝ) / p := by linarith
    calc (1 / (2 * Real.exp 64)) * (log Q / log P)
        = (1 / 2 : ℝ) * (Real.exp (-64) * Real.exp (log (log Q / log P))) := by
          rw [Real.exp_log (div_pos hlogQ_pos hlogP_pos), Real.exp_neg]; ring
      _ = (1 / 2 : ℝ) * Real.exp (log (log Q / log P) - 64) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (∑ p ∈ Pr, (1 : ℝ) / p) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum_ge) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∏ p ∈ Pr, (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
      _ ≤ G := hG_half
  have hY_div_G : Y / G ≤ 2 * Real.exp 64 * Y * (log P / log Q) := by
    have h1 := div_le_div_of_nonneg_left hY_pos.le (by positivity) hG_lb
    have h2 : Y / ((1 / (2 * Real.exp 64)) * (log Q / log P)) = 2 * Real.exp 64 * Y * (log P / log Q) := by
      field_simp [hlogP_pos.ne', hlogQ_pos.ne', (Real.exp_pos 64).ne']
    linarith
  have hZ2_le : (Z : ℝ) ^ 2 ≤ Y * (log P / log Q) := by
    have hZ_le : (Z : ℝ) ≤ Y ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hZ2 : (Z : ℝ) ^ 2 ≤ √Y := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Z) hZ_le 2
      rw [← Real.rpow_natCast (Y ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hY_pos.le] at h1
      norm_num at h1; rwa [← Real.sqrt_eq_rpow] at h1
    have hsqrt_le : √Y ≤ Y * (log P / log Q) := by
      have hQ150 : Q ^ (150 : ℕ) ≤ √Y := by
        have h1 : (Q ^ (300 : ℕ)) ^ ((1 : ℝ) / 2) ≤ Y ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hY (by norm_num)
        rw [← Real.rpow_natCast Q 300, ← Real.rpow_mul hQ_pos.le] at h1
        have h150 : ((300 : ℕ) : ℝ) * ((1 : ℝ) / 2) = ((150 : ℕ) : ℝ) := by norm_num
        rwa [h150, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h1
      have hratio_le : log Q / log P ≤ √Y := by
        have hlogP_ge : (1 : ℝ) / 2 ≤ log P :=
          half_le_log_two.trans (Real.log_le_log (by norm_num) hP)
        have hlogQ_leQ : log Q ≤ Q := by linarith [Real.log_le_sub_one_of_pos hQ_pos]
        have h2Q : 2 * Q ≤ Q ^ (150 : ℕ) := by
          calc 2 * Q ≤ Q * Q := by nlinarith
            _ = Q ^ (2 : ℕ) := (sq Q).symm
            _ ≤ Q ^ (150 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
        have hdiv : log Q / log P ≤ 2 * Q := by
          rw [div_le_iff₀ hlogP_pos]; nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hratio_le (Real.sqrt_nonneg Y)
      rw [Real.mul_self_sqrt hY_pos.le] at hmul
      rw [show Y * (log P / log Q) = Y / (log Q / log P) by field_simp [hlogP_pos.ne', hlogQ_pos.ne'],
        le_div_iff₀ (div_pos hlogQ_pos hlogP_pos)]
      linarith
    linarith
  calc (((Ioc 0 ⌊Y⌋₊).filter (fun k => ∀ p ∈ Pr, ¬ p ∣ k)).card : ℝ)
      ≤ Y / G + (Z : ℝ) ^ 2 := hsel
    _ ≤ 2 * Real.exp 64 * Y * (log P / log Q) + Y * (log P / log Q) := add_le_add hY_div_G hZ2_le
    _ = (2 * Real.exp 64 + 1) * Y * (log P / log Q) := by ring

end

end Erdos1122
