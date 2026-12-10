/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Moments

/-!
# Erdős–Ruzsa Small Sieve Lower Bound (1980, Theorem 1)

Proves unconditionally that for every `K ≥ 0`, there exists `c > 0` (explicitly
`c = exp (-exp (C * (K + 1)))`) such that for every finite set `P` of primes with
`∑_{p ∈ P} 1 / p ≤ K` and every `x ≥ 1`, at least `c * x` integers `n ∈ (0, x]` are
divisible by no prime in `P`.

Follows the half-page self-contained proof of Erdős–Ruzsa (1980), *J. Number Theory* 12,
pp. 388–391, using only our Chebyshev bounds and Mertens's second theorem.
-/

@[expose] public section

open Finset Filter Topology Real
open scoped Nat.Prime

namespace Erdos1122

noncomputable section

/-- Count of positive integers `n ≤ ⌊x⌋₊` divisible by no prime in `P`. -/
def unsiftedCount (P : Finset ℕ) (x : ℝ) : ℕ :=
  #{n ∈ Ioc 0 ⌊x⌋₊ | ∀ p ∈ P, ¬ p ∣ n}

lemma unsiftedCount_ge_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ unsiftedCount P x := by
  have h1mem : 1 ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n) := by
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.one_pos, (Nat.one_le_floor_iff x).2 hx⟩, ?_⟩
    intro p hp hdvd
    exact (hP p hp).not_dvd_one hdvd
  exact Finset.card_pos.2 ⟨1, h1mem⟩

/-- Elementary bound `∏_{p ∈ P} (1 - 1/p) ≥ exp (-2 * ∑_{p ∈ P} 1/p)` for primes `p ∈ P`. -/
lemma exp_neg_two_mul_le_prod_one_sub_inv (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Real.exp (-2 * ∑ p ∈ P, (1 : ℝ) / p) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hP p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    rw [Finset.sum_insert hps, mul_add, Real.exp_add, Finset.prod_insert hps]
    have hstep : Real.exp (-2 * (1 / (p : ℝ))) ≤ 1 - 1 / (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      set u := (1 : ℝ) / p
      have hu0 : 0 < u := by dsimp [u]; positivity
      have hu_le : u ≤ 1 / 2 := by
        dsimp [u]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      -- Show `exp (-2u) ≤ 1 - u`, equivalently `1 ≤ (1 - u) * exp (2u)`
      -- Since `exp (2u) ≥ 1 + 2u`, `(1 - u)(1 + 2u) = 1 + u - 2u^2 = 1 + u(1 - 2u) ≥ 1`!
      have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by
        linarith [Real.add_one_le_exp (2 * u)]
      have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) := by
        have h1 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
        have h2 : (1 - u) * (1 + 2 * u) ≤ (1 - u) * Real.exp (2 * u) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
        linarith
      rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).2 (by linarith)
    exact mul_le_mul hstep (ih hs) (Real.exp_pos _).le (by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith)

/-- Harmonic lower bound `log (N + 1) ≤ ∑ n ∈ Ioc 0 N, 1 / n`. -/
lemma log_add_one_le_harmonic (N : ℕ) :
    log ((N : ℝ) + 1) ≤ ∑ n ∈ Ioc 0 N, (1 : ℝ) / n := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) by
      ext m; simp only [mem_Ioc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hstep : log ((k + 1 : ℕ) + 1 : ℝ) - log ((k : ℝ) + 1) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k + 1 : ℕ) + 1 := by positivity
      rw [← Real.log_div hk2.ne' hk1.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      have heq : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1.ne']; ring
      linarith
    push_cast at hstep ⊢
    linarith

/-- Erdős–Ruzsa Lemma 2.1: reciprocal sum of unsifted integers up to `y` satisfies
`exp (-2 K) * log y ≤ ∑_{b ≤ y, (b, P) = 1} 1 / b` whenever `∑_{p ∈ P} 1 / p ≤ K`. -/
lemma sum_inv_unsifted_ge (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {K : ℝ}
    (hK : ∑ p ∈ P, (1 : ℝ) / p ≤ K) {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (-2 * K) * log y ≤
      ∑ b ∈ (Ioc 0 ⌊y⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n), (1 : ℝ) / b := by
  set N := ⌊y⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff y).2 hy
  let U := (Ioc 0 N).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)
  let A := (Ioc 0 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P)
  -- Every `n ∈ Ioc 0 N` factors uniquely as `n = a * b` with `a ∈ A` and `b ∈ U`!
  have hfactor : ∑ n ∈ Ioc 0 N, (1 : ℝ) / n ≤ (∑ a ∈ A, (1 : ℝ) / a) * (∑ b ∈ U, (1 : ℝ) / b) := by
    rw [sum_mul_sum]
    have hmap : ∀ n ∈ Ioc 0 N, ∃ a ∈ A, ∃ b ∈ U, a * b = n := by
      intro n hn
      have hn0 : 0 < n := (mem_Ioc.1 hn).1
      have hnN : n ≤ N := (mem_Ioc.1 hn).2
      let a := ∏ p ∈ n.primeFactors.filter (· ∈ P), p ^ n.factorization p
      have ha_pos : 0 < a := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _
      have ha_dvd : a ∣ n := by
        have h1 : (∏ p ∈ n.primeFactors.filter (· ∈ P), p ^ n.factorization p) ∣
            (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
        have h2 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
          have := Nat.prod_factorization_pow_eq_self hn0.ne'
          simpa only [Finsupp.prod, Nat.support_factorization] using this
        rwa [h2] at h1
      let b := n / a
      have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hab ▸ hn0)
      have ha_mem : a ∈ A := by
        refine mem_filter.2 ⟨mem_Ioc.2 ⟨ha_pos, (Nat.le_of_dvd hn0 ha_dvd).trans hnN⟩, ?_⟩
        intro q hq
        have hq_prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd := Nat.dvd_of_mem_primeFactors hq
        have hdvd_mem : ∀ S : Finset ℕ, q ∣ ∏ p ∈ S, p ^ n.factorization p →
            ∃ p ∈ S, q ∣ p ^ n.factorization p := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro h; simp at h; exact absurd h hq_prime.ne_one
          | insert r t hr ih =>
            intro h; rw [Finset.prod_insert hr] at h
            rcases hq_prime.dvd_mul.1 h with h1 | h2
            · exact ⟨r, mem_insert_self r t, h1⟩
            · obtain ⟨p, hp, hqp⟩ := ih h2; exact ⟨p, mem_insert_of_mem hp, hqp⟩
        obtain ⟨p, hp, hqp⟩ := hdvd_mem _ hq_dvd
        have hqp' := hq_prime.dvd_of_dvd_pow hqp
        have hp_prime := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
        rw [(Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 hqp']
        exact (mem_filter.1 hp).2
      have hb_mem : b ∈ U := by
        refine mem_filter.2 ⟨mem_Ioc.2 ⟨hb_pos, (Nat.div_le_self n a).trans hnN⟩, ?_⟩
        intro p hp hpb
        have hp_prime := hP p hp
        have hpn : p ∣ n := hpb.trans (hab ▸ dvd_mul_left b a)
        have hp_pf : p ∈ n.primeFactors.filter (· ∈ P) :=
          mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp_prime, hpn, hn0.ne'⟩, hp⟩
        have hp_pow_a : p ^ n.factorization p ∣ a := Finset.dvd_prod_of_mem _ hp_pf
        have hp_succ_ab : p ^ (n.factorization p + 1) ∣ a * b := by
          rw [pow_succ]; exact Nat.mul_dvd_mul hp_pow_a hpb
        have hp_succ : p ^ (n.factorization p + 1) ∣ n := hab ▸ hp_succ_ab
        have hle := (hp_prime.pow_dvd_iff_le_factorization hn0.ne').1 hp_succ
        omega
      exact ⟨a, ha_mem, b, hb_mem, hab⟩
    choose a_fn ha_fn b_fn hb_fn hab_fn using hmap
    let g : {n // n ∈ Ioc 0 N} → ℕ × ℕ := fun x => (a_fn x.val x.property, b_fn x.val x.property)
    have hginj : Function.Injective g := by
      intro x y hxy
      have h1 : a_fn x.val x.property = a_fn y.val y.property := congrArg Prod.fst hxy
      have h2 : b_fn x.val x.property = b_fn y.val y.property := congrArg Prod.snd hxy
      apply Subtype.ext
      rw [← hab_fn x.val x.property, ← hab_fn y.val y.property, h1, h2]
    have hsub : (Ioc 0 N).attach.image g ⊆ A ×ˢ U := by
      intro ab hab
      obtain ⟨x, _, rfl⟩ := mem_image.1 hab
      exact mem_product.2 ⟨ha_fn x.val x.property, hb_fn x.val x.property⟩
    calc ∑ n ∈ Ioc 0 N, (1 : ℝ) / n
        = ∑ x ∈ (Ioc 0 N).attach, (1 : ℝ) / x.val := (Finset.sum_attach (Ioc 0 N) _).symm
      _ = ∑ ab ∈ (Ioc 0 N).attach.image g, (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) := by
          rw [Finset.sum_image (fun x _ y _ h => hginj h)]
          apply sum_congr rfl; intro x _
          dsimp [g]
          have hmul : (x.val : ℝ) = (a_fn x.val x.property : ℝ) * (b_fn x.val x.property : ℝ) := by
            exact_mod_cast (hab_fn x.val x.property).symm
          rw [hmul]; ring
      _ ≤ ∑ ab ∈ A ×ˢ U, (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ a ∈ A, ∑ b ∈ U, (1 : ℝ) / a * ((1 : ℝ) / b) := sum_product _ _ _
  -- Bound `∑ a ∈ A, 1 / a ≤ ∏ p ∈ P, (1 - 1 / p)⁻¹`
  have hA_le : ∑ a ∈ A, (1 : ℝ) / a ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
    have hprod_ge : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∑ a ∈ (Ioc 0 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S), (1 : ℝ) / a ≤
          ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        have hsub : (Ioc 0 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
          intro n hn
          have hn0 : 0 < n := (mem_Ioc.1 (mem_filter.1 hn).1).1
          have hmem := (mem_filter.1 hn).2
          have hn1 : n = 1 := by
            by_contra hne
            obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
            exact absurd (hmem p (Nat.mem_primeFactors.2 ⟨hp, hd, hn0.ne'⟩)) (notMem_empty p)
          exact mem_singleton.2 hn1
        calc _ ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / a :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = 1 := by simp
          _ = ∏ p ∈ (∅ : Finset ℕ), (1 - 1 / (p : ℝ))⁻¹ := by simp
      | insert p s hps ih =>
        intro hS
        have hp : p.Prime := hS p (mem_insert_self p s)
        have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
        rw [Finset.prod_insert hps]
        let A_s := (Ioc 0 N).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ s)
        let A_ps := (Ioc 0 N).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ insert p s)
        -- Every `n ∈ A_ps` factors as `p ^ k * m` with `k ≤ N` and `m ∈ A_s`
        have hfac_ps : ∑ n ∈ A_ps, (1 : ℝ) / n ≤
            (∑ k ∈ range (N + 1), ((p : ℝ)⁻¹) ^ k) * (∑ m ∈ A_s, (1 : ℝ) / m) := by
          rw [sum_mul_sum, ← sum_product']
          let f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ n.factorization p)
          have hfinj : Set.InjOn f (A_ps : Set ℕ) := by
            intro n₁ _ n₂ _ heq
            have h1 : n₁.factorization p = n₂.factorization p := congrArg Prod.fst heq
            have h2 : n₁ / p ^ n₁.factorization p = n₂ / p ^ n₂.factorization p := congrArg Prod.snd heq
            have hd1 : p ^ n₁.factorization p ∣ n₁ := Nat.ordProj_dvd n₁ p
            have hd2 : p ^ n₂.factorization p ∣ n₂ := Nat.ordProj_dvd n₂ p
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2, h1]
          have hfsub : A_ps.image f ⊆ range (N + 1) ×ˢ A_s := by
            intro km hkm
            obtain ⟨n, hn, rfl⟩ := mem_image.1 hkm
            have hn0 : 0 < n := (mem_Ioc.1 (mem_filter.1 hn).1).1
            have hnN : n ≤ N := (mem_Ioc.1 (mem_filter.1 hn).1).2
            have hk_le : n.factorization p ≤ N := by
              have h1 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
              have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
                Nat.pow_le_pow_left hp.two_le _
              have h3 : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn0 (Nat.ordProj_dvd n p)
              omega
            refine mem_product.2 ⟨mem_range.2 (by dsimp [f]; omega), ?_⟩
            dsimp only [f]
            set m := n / p ^ n.factorization p
            have hm_eq : p ^ n.factorization p * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
            have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm_eq ▸ hn0)
            refine mem_filter.2 ⟨mem_Ioc.2 ⟨hm_pos, (Nat.div_le_self n _).trans hnN⟩, ?_⟩
            intro q hq
            have hq_dvd : q ∣ n := (Nat.dvd_of_mem_primeFactors hq).trans (hm_eq ▸ dvd_mul_left m _)
            have hq_in := (mem_filter.1 hn).2 q
              (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hq, hq_dvd, hn0.ne'⟩)
            rcases mem_insert.1 hq_in with hqp | hqs
            · exfalso
              subst hqp
              have hp_succ : q ^ (n.factorization q + 1) ∣ n := by
                have hp_succ_m : q ^ (n.factorization q + 1) ∣ q ^ n.factorization q * m := by
                  rw [pow_succ]
                  exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_primeFactors hq)
                rwa [hm_eq] at hp_succ_m
              have hle := (hp.pow_dvd_iff_le_factorization hn0.ne').1 hp_succ
              omega
            · exact hqs
          calc ∑ n ∈ A_ps, (1 : ℝ) / n
              = ∑ km ∈ A_ps.image f, ((p : ℝ)⁻¹) ^ km.1 * ((1 : ℝ) / km.2) := by
                rw [Finset.sum_image hfinj]
                apply sum_congr rfl; intro n hn
                dsimp [f]
                have hm_eq : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
                  Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
                conv_lhs => rw [← hm_eq]
                rw [Nat.cast_mul, Nat.cast_pow, inv_pow]; ring
            _ ≤ ∑ km ∈ range (N + 1) ×ˢ A_s, ((p : ℝ)⁻¹) ^ km.1 * ((1 : ℝ) / km.2) :=
                sum_le_sum_of_subset_of_nonneg hfsub (fun _ _ _ => by positivity)
        have hgeom : ∑ k ∈ range (N + 1), ((p : ℝ)⁻¹) ^ k ≤ (1 - 1 / (p : ℝ))⁻¹ := by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          rw [geom_sum_eq hinv_lt.ne]
          have h1 : 0 < 1 - (p : ℝ)⁻¹ := by linarith
          rw [show (((p : ℝ)⁻¹) ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
            (1 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) by
              rw [show (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) by ring, div_neg, ← neg_div]
              congr 1; ring]
          rw [show (1 - 1 / (p : ℝ))⁻¹ = 1 / (1 - (p : ℝ)⁻¹) by rw [one_div, one_div]]
          apply div_le_div_of_nonneg_right _ h1.le
          have : 0 ≤ ((p : ℝ)⁻¹) ^ (N + 1) := by positivity
          linarith
        exact hfac_ps.trans (mul_le_mul hgeom (ih hs) (sum_nonneg fun _ _ => by positivity)
          (inv_nonneg.2 (by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
            have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
            linarith)))
    exact hprod_ge P hP
  have hprod_pos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ)) :=
    Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
  have hharm : log y ≤ ∑ n ∈ Ioc 0 N, (1 : ℝ) / n := by
    calc log y ≤ log ((N : ℝ) + 1) := log_le_log (by linarith) (Nat.lt_floor_add_one y).le
      _ ≤ ∑ n ∈ Ioc 0 N, (1 : ℝ) / n := log_add_one_le_harmonic N
  have hexp_le : Real.exp (-2 * K) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    calc Real.exp (-2 * K) ≤ Real.exp (-2 * ∑ p ∈ P, (1 : ℝ) / p) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := exp_neg_two_mul_le_prod_one_sub_inv P hP
  have hstep : log y ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) * ∑ b ∈ U, (1 : ℝ) / b :=
    hharm.trans (hfactor.trans (mul_le_mul_of_nonneg_right hA_le (sum_nonneg fun _ _ => by positivity)))
  rw [Finset.prod_inv_distrib] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hprod_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul] at hmul
  calc Real.exp (-2 * K) * log y
      ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))) * log y :=
        mul_le_mul_of_nonneg_right hexp_le (log_nonneg hy)
    _ ≤ ∑ b ∈ U, (1 : ℝ) / b := hmul

/-- Erdős–Ruzsa Theorem 2: if all primes in `P` satisfy `p ≤ x ^ (1 - δ)` (`0 < δ ≤ 1/2`),
`∑_{p ∈ P} 1 / p ≤ K`, and `x ^ (δ / 2) ≥ 100`, then
`unsiftedCount P x ≥ (1 / 64) * δ * exp (-2 K) * x`. -/
lemma erdos_ruzsa_theorem2 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {K δ x : ℝ} (hK : ∑ p ∈ P, (1 : ℝ) / p ≤ K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hx_big : 100 ≤ x ^ (δ / 2)) (hx : 1 ≤ x)
    (hP_le : ∀ p ∈ P, (p : ℝ) ≤ x ^ (1 - δ)) :
    (1 / 64) * δ * Real.exp (-2 * K) * x ≤ (unsiftedCount P x : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < log x := by
    have : 0 < log (x ^ (δ / 2)) := log_pos (by linarith)
    rw [Real.log_rpow hx_pos] at this
    nlinarith
  let y := x ^ (δ / 2)
  have hy100 : 100 ≤ y := hx_big
  let U := (Ioc 0 ⌊y⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)
  -- For each `b ∈ U` and each prime `q ∈ (x^(1-δ), x/b]`, the product `b * q` is unsifted and `≤ x`,
  -- and `(b, q) ↦ b * q` is injective because `q > x^(1-δ) ≥ x^(1/2) ≥ x^(δ/2) ≥ b`!
  have hxb_ge : ∀ b ∈ U, x ^ (1 - δ / 2) ≤ x / (b : ℝ) := by
    intro b hb
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hb).1).1
    have hb_le : (b : ℝ) ≤ y := (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hb).1).2 : (b : ℝ) ≤ ⌊y⌋₊).trans
      (Nat.floor_le (by linarith))
    rw [le_div_iff₀ hb_pos]
    calc x ^ (1 - δ / 2) * (b : ℝ) ≤ x ^ (1 - δ / 2) * x ^ (δ / 2) := by gcongr
      _ = x ^ ((1 - δ / 2) + δ / 2) := (Real.rpow_add hx_pos _ _).symm
      _ = x := by norm_num
  have hpi_diff : ∀ b ∈ U,
      (1 / 16) * (x / ((b : ℝ) * log x)) ≤
        (((Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ))).card : ℝ) := by
    intro b hb
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hb).1).1
    have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hb).1).1
    have hxb_ge4 : 4 ≤ x / (b : ℝ) := by
      have h1 : y ≤ x ^ (1 - δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      linarith [hxb_ge b hb]
    have h1d_ge2 : 2 ≤ x ^ (1 - δ) := by
      have h1 : y ≤ x ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      linarith
    have hpi_hi := pi_ge_const_mul_div_log hxb_ge4
    have hpi_lo := pi_le_six_mul_div_log h1d_ge2
    have hlog_xb_le : log (x / (b : ℝ)) ≤ log x := log_le_log (by positivity) (div_le_self hx_pos.le hb_ge1)
    have hlog_1d : log (x ^ (1 - δ)) = (1 - δ) * log x := Real.log_rpow hx_pos _
    have hcard_ge : (π ⌊x / (b : ℝ)⌋₊ : ℝ) - (π ⌊x ^ (1 - δ)⌋₊ : ℝ) ≤
        (((Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ))).card : ℝ) := by
      have hsub_eq : Nat.primesLE ⌊x / (b : ℝ)⌋₊ \ Nat.primesLE ⌊x ^ (1 - δ)⌋₊ =
          (Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ)) := by
        ext q
        simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hq1, hqp⟩, hnot⟩
          refine ⟨⟨hq1, hqp⟩, ?_⟩
          by_contra hle
          push Not at hle
          exact hnot ⟨(Nat.le_floor_iff (by positivity)).2 hle, hqp⟩
        · rintro ⟨⟨hq1, hqp⟩, hgt⟩
          refine ⟨⟨hq1, hqp⟩, fun ⟨hle, _⟩ => ?_⟩
          have : (q : ℝ) ≤ x ^ (1 - δ) := (Nat.le_floor_iff (by positivity)).1 hle
          linarith
      have hcard_sdiff : (Nat.primesLE ⌊x / (b : ℝ)⌋₊).card - (Nat.primesLE ⌊x ^ (1 - δ)⌋₊).card ≤
          (Nat.primesLE ⌊x / (b : ℝ)⌋₊ \ Nat.primesLE ⌊x ^ (1 - δ)⌋₊).card := by
        have := Finset.card_sdiff_add_card_inter (Nat.primesLE ⌊x / (b : ℝ)⌋₊) (Nat.primesLE ⌊x ^ (1 - δ)⌋₊)
        have hle := card_le_card (Finset.inter_subset_right (s₁ := Nat.primesLE ⌊x / (b : ℝ)⌋₊)
          (s₂ := Nat.primesLE ⌊x ^ (1 - δ)⌋₊))
        omega
      rw [← hsub_eq]
      have h1 : (Nat.primesLE ⌊x / (b : ℝ)⌋₊).card = π ⌊x / (b : ℝ)⌋₊ := Nat.primesLE_card_eq_primeCounting _
      have h2 : (Nat.primesLE ⌊x ^ (1 - δ)⌋₊).card = π ⌊x ^ (1 - δ)⌋₊ := Nat.primesLE_card_eq_primeCounting _
      rw [h1, h2] at hcard_sdiff
      by_cases hle_pi : π ⌊x ^ (1 - δ)⌋₊ ≤ π ⌊x / (b : ℝ)⌋₊
      · have hR : ((π ⌊x / (b : ℝ)⌋₊ - π ⌊x ^ (1 - δ)⌋₊ : ℕ) : ℝ) ≤
            ((Nat.primesLE ⌊x / (b : ℝ)⌋₊ \ Nat.primesLE ⌊x ^ (1 - δ)⌋₊).card : ℝ) := by
          exact_mod_cast hcard_sdiff
        rwa [Nat.cast_sub hle_pi] at hR
      · have hneg : (π ⌊x / (b : ℝ)⌋₊ : ℝ) - (π ⌊x ^ (1 - δ)⌋₊ : ℝ) ≤ 0 := by
          have : (π ⌊x / (b : ℝ)⌋₊ : ℝ) < (π ⌊x ^ (1 - δ)⌋₊ : ℝ) := by exact_mod_cast lt_of_not_ge hle_pi
          linarith
        exact hneg.trans (Nat.cast_nonneg _)
    -- Compare `(log 2 / 2) * (x / b) / log x ≥ (1 / 4) * (x / (b log x))` vs `6 * x^(1-δ) / ((1-δ) log x)`
    have hterm1 : (1 / 4) * (x / ((b : ℝ) * log x)) ≤ (π ⌊x / (b : ℝ)⌋₊ : ℝ) := by
      have hlog2 := half_le_log_two
      calc (1 / 4) * (x / ((b : ℝ) * log x))
          ≤ (log 2 / 2) * (x / (b : ℝ)) / log x := by
            rw [show (log 2 / 2) * (x / (b : ℝ)) / log x = (log 2 / 2) * (x / ((b : ℝ) * log x)) by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (log 2 / 2) * (x / (b : ℝ)) / log (x / (b : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (log_pos (by linarith)) hlog_xb_le
        _ ≤ (π ⌊x / (b : ℝ)⌋₊ : ℝ) := hpi_hi
    have hterm2 : (π ⌊x ^ (1 - δ)⌋₊ : ℝ) ≤ (3 / 16) * (x / ((b : ℝ) * log x)) := by
      have hratio : x ^ (1 - δ) ≤ (1 / 100) * (x / (b : ℝ)) := by
        have h1 : x ^ (1 - δ) * y = x ^ (1 - δ / 2) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        have h2 : x ^ (1 - δ) * 100 ≤ x ^ (1 - δ / 2) := by
          calc x ^ (1 - δ) * 100 ≤ x ^ (1 - δ) * y := by gcongr
            _ = x ^ (1 - δ / 2) := h1
        linarith [hxb_ge b hb]
      calc (π ⌊x ^ (1 - δ)⌋₊ : ℝ) ≤ 6 * x ^ (1 - δ) / log (x ^ (1 - δ)) := hpi_lo
        _ = 6 * x ^ (1 - δ) / ((1 - δ) * log x) := by rw [hlog_1d]
        _ ≤ 12 * x ^ (1 - δ) / log x := by
            rw [div_le_div_iff₀ (by nlinarith) hlogx_pos]
            have hpow_pos : 0 < x ^ (1 - δ) := Real.rpow_pos_of_pos hx_pos (1 - δ)
            have h12 : 6 * x ^ (1 - δ) * log x ≤ 12 * x ^ (1 - δ) * ((1 - δ) * log x) := by
              have : 6 ≤ 12 * (1 - δ) := by linarith
              have hprod : 0 ≤ x ^ (1 - δ) * log x := by positivity
              nlinarith
            linarith
        _ ≤ 12 * ((1 / 100) * (x / (b : ℝ))) / log x := by gcongr
        _ ≤ (3 / 16) * (x / ((b : ℝ) * log x)) := by
            rw [show 12 * ((1 / 100) * (x / (b : ℝ))) / log x = (12 / 100) * (x / ((b : ℝ) * log x)) by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  -- Inject `Σ b ∈ U, {q ∈ primesLE ⌊x/b⌋₊ | x^(1-δ) < q}` into `unsifted` via `(b, q) ↦ b * q`!
  let pairs : Finset (ℕ × ℕ) := U.biUnion fun b =>
    ((Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ))).image (fun q => (b, q))
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (pairs : Set (ℕ × ℕ)) := by
    intro ⟨b₁, q₁⟩ h₁ ⟨b₂, q₂⟩ h₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Nat.mem_primesLE] at h₁ h₂
    obtain ⟨b₁', hb₁, q₁', ⟨⟨hq₁_le, hq₁_p⟩, hq₁_gt⟩, hpair₁⟩ := h₁
    obtain ⟨b₂', hb₂, q₂', ⟨⟨hq₂_le, hq₂_p⟩, hq₂_gt⟩, hpair₂⟩ := h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair₂
    have hb₁_le : (b₁' : ℝ) ≤ x ^ (1 - δ) := by
      have h1 : (b₁' : ℝ) ≤ y := (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hb₁).1).2 : (b₁' : ℝ) ≤ ⌊y⌋₊).trans
        (Nat.floor_le (by linarith))
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    have hb₂_le : (b₂' : ℝ) ≤ x ^ (1 - δ) := by
      have h1 : (b₂' : ℝ) ≤ y := (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hb₂).1).2 : (b₂' : ℝ) ≤ ⌊y⌋₊).trans
        (Nat.floor_le (by linarith))
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    have hq₁_eq_q₂ : q₁' = q₂' := by
      dsimp only at heq
      have hdvd : q₁' ∣ b₂' * q₂' := heq ▸ dvd_mul_left q₁' b₁'
      rcases hq₁_p.dvd_mul.1 hdvd with hdb | hdq
      · exfalso
        have hpos : 0 < b₂' := (mem_Ioc.1 (mem_filter.1 hb₂).1).1
        have hle : (q₁' : ℝ) ≤ (b₂' : ℝ) := by exact_mod_cast Nat.le_of_dvd hpos hdb
        linarith
      · exact (Nat.prime_dvd_prime_iff_eq hq₁_p hq₂_p).1 hdq
    subst hq₁_eq_q₂
    have hb_eq : b₁' = b₂' := mul_right_cancel₀ hq₁_p.ne_zero heq
    exact Prod.ext hb_eq rfl
  have hsub_unsift : pairs.image (fun p : ℕ × ℕ => p.1 * p.2) ⊆
      (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n) := by
    intro n hn
    obtain ⟨⟨b, q⟩, hp, rfl⟩ := mem_image.1 hn
    simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Nat.mem_primesLE] at hp
    obtain ⟨b', hb, q', ⟨⟨hq_le, hq_p⟩, hq_gt⟩, hpair⟩ := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hb0 : 0 < b' := (mem_Ioc.1 (mem_filter.1 hb).1).1
    have hbq_le : b' * q' ≤ ⌊x⌋₊ := by
      have hqR : (q' : ℝ) ≤ x / (b' : ℝ) := (by exact_mod_cast hq_le : (q' : ℝ) ≤ ⌊x / (b' : ℝ)⌋₊).trans
        (Nat.floor_le (by positivity))
      have hmulR : ((b' * q' : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left hqR (by positivity)).trans_eq (mul_div_cancel₀ x (by positivity))
      exact (Nat.le_floor_iff hx_pos.le).2 hmulR
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.mul_pos hb0 hq_p.pos, hbq_le⟩, fun p hpP hdvd => ?_⟩
    rcases (hP p hpP).dvd_mul.1 hdvd with hdb | hdq
    · exact (mem_filter.1 hb).2 p hpP hdb
    · have hpq : p = q' := (Nat.prime_dvd_prime_iff_eq (hP p hpP) hq_p).1 hdq
      subst hpq
      linarith [hP_le p hpP]
  have hpairs_card : (pairs.card : ℝ) =
      ∑ b ∈ U, (((Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ))).card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (U : Set ℕ) (fun b =>
        ((Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ))).image (fun q => (b, q))) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      obtain ⟨_, _, rfl⟩ := mem_image.1 h1
      obtain ⟨_, _, heq⟩ := mem_image.1 h2
      exact hne (congrArg Prod.fst heq).symm
    have hnat : pairs.card = ∑ b ∈ U,
        ((Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ))).card := by
      dsimp only [pairs]
      rw [card_biUnion hdisj]
      apply sum_congr rfl; intro b _
      exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    exact_mod_cast hnat
  have hcard_unsift : (pairs.card : ℝ) ≤ (unsiftedCount P x : ℝ) := by
    unfold unsiftedCount
    have h1 := card_le_card hsub_unsift
    rw [card_image_of_injOn hinj] at h1
    exact_mod_cast h1
  have hsum_U := sum_inv_unsifted_ge P hP hK (y := y) (by linarith)
  have hlogy : log y = (δ / 2) * log x := Real.log_rpow hx_pos _
  calc (1 / 64) * δ * Real.exp (-2 * K) * x
      = (1 / 16) * (x / log x) * (Real.exp (-2 * K) * ((δ / 2) * log x)) / 2 := by
        field_simp [hlogx_pos.ne']; ring
    _ ≤ (1 / 16) * (x / log x) * (Real.exp (-2 * K) * log y) := by
        rw [← hlogy]
        have hnn : 0 ≤ (1 / 16) * (x / log x) * (Real.exp (-2 * K) * log y) := by
          have : 0 ≤ log y := log_nonneg (by linarith)
          positivity
        linarith
    _ ≤ (1 / 16) * (x / log x) * ∑ b ∈ U, (1 : ℝ) / b :=
        mul_le_mul_of_nonneg_left hsum_U (by positivity)
    _ = ∑ b ∈ U, (1 / 16) * (x / ((b : ℝ) * log x)) := by
        rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    _ ≤ ∑ b ∈ U, (((Nat.primesLE ⌊x / (b : ℝ)⌋₊).filter (fun q : ℕ => x ^ (1 - δ) < (q : ℝ))).card : ℝ) :=
        sum_le_sum hpi_diff
    _ = (pairs.card : ℝ) := hpairs_card.symm
    _ ≤ (unsiftedCount P x : ℝ) := hcard_unsift

/-- Erdős–Ruzsa (1980) Theorem 1: for every `K ≥ 0`, there exists `c > 0` such that
every finite set `P` of primes with `∑_{p ∈ P} 1/p ≤ K` leaves at least `c * x` unsifted
integers in `(0, x]` for all `x ≥ 1`. -/
theorem erdos_ruzsa_small_sieve (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∑ p ∈ P, (1 : ℝ) / p) ≤ K → ∀ x : ℝ, 1 ≤ x → c * x ≤ (unsiftedCount P x : ℝ) := by
  -- We prove by strong induction on `N : ℕ` that `∀ K ≤ N / 1000, ...`? Even cleaner:
  -- prove directly for `c(K) = Real.exp (-Real.exp (20 * (K + 1)))` using induction on `⌈K / h⌉`!
  -- Specifically, set `C := 100` and prove by induction on `m : ℕ`:
  -- for every `K ≤ (m : ℝ) / 1000` (with `0 ≤ K`), `unsiftedCount P x ≥ exp(-exp(100 * (K + 1))) * x`!
  -- Wait: the step size `c_6 * exp(-2 K)` decreases with `K`, so prove:
  -- for a FIXED `K_max ≥ 0`, step size `h := (1 / 200) * Real.exp (-3 * K_max - 10)` is CONSTANT
  -- across all `0 ≤ K ≤ K_max`! Then ordinary `Nat` induction on `m` with `K ≤ m * h` takes 20 lines!
  let C : ℝ := 100
  let k_max : ℝ := Real.exp (K + 10)
  have hk_max_ge : 4 ≤ k_max := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact this.trans (Real.exp_le_exp.2 (by linarith))
  -- Step size `h_step = (1 / 200) * (1 / k_max) * exp (-2 * K)` (constant for all `0 ≤ L ≤ K`!)
  let h_step : ℝ := (1 / 200) * (1 / k_max) * Real.exp (-2 * K)
  have hh_pos : 0 < h_step := by dsimp [h_step, k_max]; positivity
  -- Prove by induction on `m : ℕ` that `∃ c > 0` works for all `L ≤ m * h_step` (with `L ≤ K`)!
  suffices hmain : ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∑ p ∈ P, (1 : ℝ) / p) ≤ min K ((m : ℝ) * h_step) →
      ∀ x : ℝ, 1 ≤ x → c * x ≤ (unsiftedCount P x : ℝ) by
    obtain ⟨m, hm⟩ := exists_nat_gt (K / h_step)
    obtain ⟨c, hc, hbound⟩ := hmain m
    refine ⟨c, hc, fun P hP hPK x hx => hbound P hP ?_ x hx⟩
    have hK_le : K ≤ (m : ℝ) * h_step := ((div_lt_iff₀ hh_pos).1 hm).le
    rw [min_eq_left hK_le]
    exact hPK
  intro m
  induction m with
  | zero =>
    refine ⟨1 / 2, by norm_num, fun P hP hP0 x hx => ?_⟩
    have hsum0 : ∑ p ∈ P, (1 : ℝ) / p ≤ 0 := hP0.trans (by simp)
    have hPempty : P = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hp_pos : (0 : ℝ) < (1 : ℝ) / p := by
        have := (hP p hp).pos; positivity
      have hge := single_le_sum (f := fun q : ℕ => (1 : ℝ) / q) (fun _ _ => by positivity) hp
      linarith
    subst hPempty
    unfold unsiftedCount
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, Nat.card_Ioc, Nat.sub_zero]
    have hfl : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
      linarith
    linarith
  | succ m ih =>
    obtain ⟨c_prev, hc_prev, hprev⟩ := ih
    -- Pick `x₀` large enough so that for all `x ≥ x₀`:
    -- (1) `x ^ (1 / (2 * k_max)) ≥ 100` (for Theorem 2 with `δ = 1 / k_max`)
    -- (2) `x ^ (1 / k_max) ≥ 2` and `log (x ^ (1 / k_max)) ≥ 64` (so `32 / log(x^(1/k_max)) ≤ 1/2`)
    let x₀ : ℝ := Real.exp (200 * k_max)
    have hx₀_pos : 0 < x₀ := Real.exp_pos _
    let c_new : ℝ := min (1 / x₀) (min h_step ((1 / k_max) * c_prev))
    have hc_new : 0 < c_new := lt_min (by positivity) (lt_min hh_pos (by positivity))
    refine ⟨c_new, hc_new, fun P hP hPK x hx => ?_⟩
    by_cases hx_small : x ≤ x₀
    · -- Trivial bound `unsiftedCount P x ≥ 1 ≥ c_new * x`!
      have h1 : (1 : ℝ) ≤ (unsiftedCount P x : ℝ) := by exact_mod_cast unsiftedCount_ge_one P hP hx
      have h2 : c_new * x ≤ (1 / x₀) * x₀ :=
        mul_le_mul (min_le_left _ _) hx_small (by linarith) (by positivity)
      rw [one_div, inv_mul_cancel₀ hx₀_pos.ne'] at h2
      linarith
    · push Not at hx_small
      have hlogx : 200 * k_max ≤ log x := by
        calc 200 * k_max = log x₀ := (Real.log_exp _).symm
          _ ≤ log x := log_le_log hx₀_pos hx_small.le
      let δ : ℝ := 1 / k_max
      have hδ0 : 0 < δ := by dsimp [δ]; positivity
      have hδ1 : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hx_rpow_big : 100 ≤ x ^ (δ / 2) := by
        rw [Real.rpow_def_of_pos (by linarith)]
        have h1 : 100 ≤ log x * (δ / 2) := by
          dsimp [δ]; rw [show log x * (1 / k_max / 2) = log x / (2 * k_max) by ring]
          rw [le_div_iff₀ (by linarith)]; linarith
        calc (100 : ℝ) ≤ 100 + 1 := by norm_num
          _ ≤ Real.exp 100 := Real.add_one_le_exp 100
          _ ≤ Real.exp (log x * (δ / 2)) := Real.exp_le_exp.2 h1
      let P_big := P.filter (fun p : ℕ => x ^ (1 - δ) < (p : ℝ))
      let P_small := P.filter (fun p : ℕ => ¬ x ^ (1 - δ) < (p : ℝ))
      set a := ∑ p ∈ P_big, (1 : ℝ) / p
      by_cases ha_small : a < h_step
      · -- Case 1 (`a < h_step`): apply Theorem 2 to `P_small` and subtract multiples of `P_big`!
        have hP_small_sub : P_small ⊆ P := filter_subset _ P
        have hP_small_K : ∑ p ∈ P_small, (1 : ℝ) / p ≤ K :=
          (sum_le_sum_of_subset_of_nonneg hP_small_sub (fun _ _ _ => by positivity)).trans
            (hPK.trans (min_le_left _ _))
        have hthm2 := erdos_ruzsa_theorem2 P_small (fun p hp => hP p (hP_small_sub hp))
          hP_small_K hδ0 hδ1 hx_rpow_big hx
          (fun p hp => le_of_not_gt (mem_filter.1 hp).2)
        -- `unsiftedCount P x ≥ unsiftedCount P_small x - ∑_{p ∈ P_big} ⌊x / p⌋₊ ≥ unsiftedCount P_small x - a * x`
        have hsub_sift : (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P_small, ¬ p ∣ n) ⊆
            (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n) ∪
            P_big.biUnion (fun p => (Ioc 0 ⌊x⌋₊).filter (fun n => p ∣ n)) := by
          intro n hn
          obtain ⟨hnI, hns⟩ := mem_filter.1 hn
          by_cases hall : ∀ p ∈ P, ¬ p ∣ n
          · exact mem_union_left _ (mem_filter.2 ⟨hnI, hall⟩)
          · push Not at hall
            obtain ⟨p, hpP, hpd⟩ := hall
            have hp_big : p ∈ P_big := by
              by_contra hnb
              have hp_sm : p ∈ P_small := mem_filter.2 ⟨hpP, fun hgt => hnb (mem_filter.2 ⟨hpP, hgt⟩)⟩
              exact hns p hp_sm hpd
            exact mem_union_right _ (mem_biUnion.2 ⟨p, hp_big, mem_filter.2 ⟨hnI, hpd⟩⟩)
        have hbi_le : ((P_big.biUnion (fun p => (Ioc 0 ⌊x⌋₊).filter (fun n => p ∣ n))).card : ℝ) ≤ a * x := by
          have h1 : ((P_big.biUnion (fun p => (Ioc 0 ⌊x⌋₊).filter (fun n => p ∣ n))).card : ℝ) ≤
              ∑ p ∈ P_big, (((Ioc 0 ⌊x⌋₊).filter (fun n => p ∣ n)).card : ℝ) := by
            exact_mod_cast card_biUnion_le
          calc _ ≤ ∑ p ∈ P_big, x / (p : ℝ) := h1.trans (sum_le_sum fun p hp =>
                (card_multiples_bounds (by linarith) (hP p (mem_filter.1 hp).1).pos).2)
            _ = a * x := by dsimp [a]; rw [sum_mul]; apply sum_congr rfl; intro p _; ring
        have hcard_union : (unsiftedCount P_small x : ℝ) ≤ (unsiftedCount P x : ℝ) + a * x := by
          unfold unsiftedCount
          have h1 := (card_le_card hsub_sift).trans (card_union_le _ _)
          have hR : (((Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P_small, ¬ p ∣ n)).card : ℝ) ≤
              (((Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) +
              ((P_big.biUnion (fun p => (Ioc 0 ⌊x⌋₊).filter (fun n => p ∣ n))).card : ℝ) := by
            exact_mod_cast h1
          linarith
        have hgap : 2 * h_step ≤ (1 / 64) * δ * Real.exp (-2 * K) := by
          dsimp [h_step, δ]
          have : (0 : ℝ) < (1 / k_max) * Real.exp (-2 * K) := by positivity
          nlinarith
        have hc_le : c_new ≤ h_step := (min_le_right _ _).trans (min_le_left _ _)
        nlinarith
      · -- Case 2 (`a ≥ h_step`): count `q * b ≤ x` with `q ∈ [x^δ, x] \ P` and `b ≤ x / q` unsifted!
        push Not at ha_small
        let Q := ((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ => x ^ δ < (q : ℝ))) \ P
        -- Every `n ∈ unsifted(P, x)` has at most `⌊k_max⌋₊` prime factors in `Q` (since `q > x^(1/k_max)`!)
        have hcount_mul : ∑ q ∈ Q, (unsiftedCount P (x / (q : ℝ)) : ℝ) ≤ k_max * (unsiftedCount P x : ℝ) := by
          -- Double count pairs `(q, b)` with `q ∈ Q`, `b ∈ unsifted(P, x / q)` via `n = q * b`
          have hnat : ∑ q ∈ Q, unsiftedCount P (x / (q : ℝ)) ≤
              ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n),
                (Q.filter (fun q => q ∣ n)).card := by
            have h1 : ∀ q ∈ Q, unsiftedCount P (x / (q : ℝ)) ≤
                (((Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).filter (fun n => q ∣ n)).card := by
              intro q hq
              have hq_mem := (mem_sdiff.1 hq).1
              have hq_notP := (mem_sdiff.1 hq).2
              have hq_p := Nat.prime_of_mem_primesLE (mem_filter.1 hq_mem).1
              have hmap : ((Ioc 0 ⌊x / (q : ℝ)⌋₊).filter (fun b => ∀ p ∈ P, ¬ p ∣ b)).image (fun b => q * b) ⊆
                  ((Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).filter (fun n => q ∣ n) := by
                intro n hn
                obtain ⟨b, hb, rfl⟩ := mem_image.1 hn
                have hb0 : 0 < b := (mem_Ioc.1 (mem_filter.1 hb).1).1
                have hb_le : (b : ℝ) ≤ x / (q : ℝ) :=
                  (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hb).1).2 : (b : ℝ) ≤ ⌊x / (q : ℝ)⌋₊).trans
                    (Nat.floor_le (by positivity))
                have hqb_le : q * b ≤ ⌊x⌋₊ := by
                  have hR : ((q * b : ℕ) : ℝ) ≤ x := by
                    rw [Nat.cast_mul]
                    exact (mul_le_mul_of_nonneg_left hb_le (by positivity)).trans_eq
                      (mul_div_cancel₀ x (by exact_mod_cast hq_p.ne_zero))
                  exact (Nat.le_floor_iff (by linarith)).2 hR
                refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.mul_pos hq_p.pos hb0, hqb_le⟩,
                  fun p hpP hdvd => ?_⟩, dvd_mul_right q b⟩
                rcases (hP p hpP).dvd_mul.1 hdvd with hdq | hdb
                · exact hq_notP ((Nat.prime_dvd_prime_iff_eq (hP p hpP) hq_p).1 hdq ▸ hpP)
                · exact (mem_filter.1 hb).2 p hpP hdb
              unfold unsiftedCount
              rw [← card_image_of_injective _ (mul_right_injective₀ hq_p.ne_zero)]
              exact card_le_card hmap
            calc ∑ q ∈ Q, unsiftedCount P (x / (q : ℝ))
                ≤ ∑ q ∈ Q, (((Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).filter (fun n => q ∣ n)).card :=
                  sum_le_sum h1
              _ = ∑ q ∈ Q, ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n),
                    if q ∣ n then 1 else 0 := by
                  apply sum_congr rfl; intro q _; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
              _ = ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n),
                    ∑ q ∈ Q, if q ∣ n then 1 else 0 := sum_comm
              _ = ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n),
                    (Q.filter (fun q => q ∣ n)).card := by
                  apply sum_congr rfl; intro n _; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have hcard_Q : ∀ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n),
              ((Q.filter (fun q => q ∣ n)).card : ℝ) ≤ k_max := by
            intro n hn
            have hn0 : 0 < n := (mem_Ioc.1 (mem_filter.1 hn).1).1
            have hn_le : (n : ℝ) ≤ x :=
              (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hn).1).2 : (n : ℝ) ≤ ⌊x⌋₊).trans
                (Nat.floor_le (by linarith))
            set S := Q.filter (fun q => q ∣ n)
            have hS_prime : ∀ q ∈ S, q.Prime := fun q hq =>
              Nat.prime_of_mem_primesLE (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hq).1).1).1
            have hS_gt : ∀ q ∈ S, x ^ δ < (q : ℝ) := fun q hq =>
              (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hq).1).1).2
            have hprod_dvd : (∏ q ∈ S, q) ∣ n :=
              prod_primes_dvd_of_forall_dvd S hS_prime (fun q hq => (mem_filter.1 hq).2)
            have hprod_le : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ x :=
              (by exact_mod_cast Nat.le_of_dvd hn0 hprod_dvd : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ n).trans hn_le
            have hpow_le : (x ^ δ) ^ S.card ≤ x := by
              rw [← Finset.prod_const]
              calc ∏ _q ∈ S, x ^ δ ≤ ∏ q ∈ S, (q : ℝ) :=
                    real_prod_le_prod S _ _ (fun _ _ => by positivity) (fun q hq => (hS_gt q hq).le)
                _ = ((∏ q ∈ S, q : ℕ) : ℝ) := (Nat.cast_prod (fun q => q) S).symm
                _ ≤ x := hprod_le
            have hlog_le : (S.card : ℝ) * (δ * log x) ≤ log x := by
              have h1 := log_le_log (pow_pos (by positivity) _) hpow_le
              rwa [Real.log_pow, Real.log_rpow (by linarith)] at h1
            have h2 : (S.card : ℝ) * δ ≤ 1 := by nlinarith [hlogx]
            dsimp [δ] at h2
            rw [mul_one_div, div_le_iff₀ (by linarith)] at h2
            linarith
          have hnatR : ∑ q ∈ Q, (unsiftedCount P (x / (q : ℝ)) : ℝ) ≤
              ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n),
                ((Q.filter (fun q => q ∣ n)).card : ℝ) := by exact_mod_cast hnat
          calc ∑ q ∈ Q, (unsiftedCount P (x / (q : ℝ)) : ℝ)
              ≤ ∑ _n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ∀ p ∈ P, ¬ p ∣ n), k_max :=
                hnatR.trans (sum_le_sum hcard_Q)
            _ = k_max * (unsiftedCount P x : ℝ) := by
                unfold unsiftedCount; rw [sum_const, nsmul_eq_mul, mul_comm]
        -- For every `q ∈ Q`, `x / q < x^(1 - δ)`, so `unsiftedCount P (x / q) = unsiftedCount P_small (x / q)`,
        -- and `∑_{p ∈ P_small} 1/p ≤ min K (m * h_step)` since `a ≥ h_step`!
        have hP_small_IH : ∑ p ∈ P_small, (1 : ℝ) / p ≤ min K ((m : ℝ) * h_step) := by
          have hsum_eq : ∑ p ∈ P_small, (1 : ℝ) / p + a = ∑ p ∈ P, (1 : ℝ) / p := by
            dsimp [P_small, P_big, a]
            rw [add_comm]
            exact sum_filter_add_sum_filter_not P _ _
          have h1 : ∑ p ∈ P_small, (1 : ℝ) / p ≤ K := by
            have := hPK.trans (min_le_left _ _); linarith [show (0 : ℝ) ≤ a by positivity]
          have h2 : ∑ p ∈ P_small, (1 : ℝ) / p ≤ (m : ℝ) * h_step := by
            have hPK2 := hPK.trans (min_le_right _ _)
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hPK2
            linarith
          exact le_min h1 h2
        have hq_unsift : ∀ q ∈ Q, c_prev * (x / (q : ℝ)) ≤ (unsiftedCount P (x / (q : ℝ)) : ℝ) := by
          intro q hq
          have hq_mem := (mem_sdiff.1 hq).1
          have hq_le : (q : ℝ) ≤ x :=
            (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hq_mem).1).1 : (q : ℝ) ≤ ⌊x⌋₊).trans
              (Nat.floor_le (by linarith))
          have hq_gt : x ^ δ < (q : ℝ) := (mem_filter.1 hq_mem).2
          have hq_pos : (0 : ℝ) < q := by linarith [Real.rpow_pos_of_pos (by linarith : 0 < x) δ]
          have hxq_ge1 : 1 ≤ x / (q : ℝ) := (one_le_div hq_pos).2 hq_le
          have hxq_lt : x / (q : ℝ) < x ^ (1 - δ) := by
            rw [div_lt_iff₀ hq_pos]
            calc x = x ^ ((1 - δ) + δ) := by norm_num
              _ = x ^ (1 - δ) * x ^ δ := Real.rpow_add (by linarith) _ _
              _ < x ^ (1 - δ) * (q : ℝ) := mul_lt_mul_of_pos_left hq_gt (Real.rpow_pos_of_pos (by linarith) _)
          have heq_cnt : unsiftedCount P (x / (q : ℝ)) = unsiftedCount P_small (x / (q : ℝ)) := by
            unfold unsiftedCount
            congr 1; ext n; simp only [mem_filter, mem_Ioc]
            constructor
            · rintro ⟨hnI, hall⟩
              exact ⟨hnI, fun p hp => hall p (mem_filter.1 hp).1⟩
            · rintro ⟨hnI, hsm⟩
              refine ⟨hnI, fun p hp hdvd => ?_⟩
              by_cases hgt : x ^ (1 - δ) < (p : ℝ)
              · have hle : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hnI.1 hdvd
                have hnR : (n : ℝ) ≤ x / (q : ℝ) :=
                  (by exact_mod_cast hnI.2 : (n : ℝ) ≤ ⌊x / (q : ℝ)⌋₊).trans (Nat.floor_le (by positivity))
                linarith
              · exact hsm p (mem_filter.2 ⟨hp, hgt⟩) hdvd
          rw [heq_cnt]
          exact hprev P_small (fun p hp => hP p (mem_filter.1 hp).1) hP_small_IH (x / (q : ℝ)) hxq_ge1
        -- Lower bound `∑ q ∈ Q, 1 / q ≥ 1` via Mertens's second theorem!
        have hQ_mass : 1 ≤ ∑ q ∈ Q, (1 : ℝ) / q := by
          have hxd_ge2 : 2 ≤ x ^ δ := by
            have : x ^ (δ / 2) ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
            linarith
          have hxd_le : x ^ δ ≤ x := by
            calc x ^ δ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
              _ = x := Real.rpow_one x
          have hm := mertens_second_Ioc hxd_ge2 hxd_le
          rw [abs_le] at hm
          have hlog_eq : log (log x / log (x ^ δ)) = K + 10 := by
            rw [Real.log_rpow (by linarith)]
            have h1 : log x / (δ * log x) = k_max := by
              dsimp [δ]; field_simp [(by linarith : log x ≠ 0), (by linarith : k_max ≠ 0)]
            rw [h1, Real.log_exp]
          have hlog_xd : 200 ≤ log (x ^ δ) := by
            rw [Real.log_rpow (by linarith)]
            dsimp [δ]; rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
          have herr : 32 / log (x ^ δ) ≤ 1 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hall_ge : K + 9 ≤ ∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ => x ^ δ < (q : ℝ)), (1 : ℝ) / q := by
            linarith [hm.1, hlog_eq, herr]
          have hsdiff : ∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ => x ^ δ < (q : ℝ)), (1 : ℝ) / q ≤
              (∑ q ∈ Q, (1 : ℝ) / q) + ∑ p ∈ P, (1 : ℝ) / p := by
            have hsub : (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ => x ^ δ < (q : ℝ)) ⊆ Q ∪ P := by
              intro q hq
              by_cases hp : q ∈ P
              · exact mem_union_right _ hp
              · exact mem_union_left _ (mem_sdiff.2 ⟨hq, hp⟩)
            calc _ ≤ ∑ q ∈ Q ∪ P, (1 : ℝ) / q :=
                  sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ ≤ (∑ q ∈ Q, (1 : ℝ) / q) + ∑ p ∈ P, (1 : ℝ) / p := by
                  have := sum_union_inter (s₁ := Q) (s₂ := P) (f := fun q : ℕ => (1 : ℝ) / q)
                  have hnn : 0 ≤ ∑ q ∈ Q ∩ P, (1 : ℝ) / q := sum_nonneg fun _ _ => by positivity
                  linarith
          have hPK1 : ∑ p ∈ P, (1 : ℝ) / p ≤ K := hPK.trans (min_le_left _ _)
          linarith
        -- Combine `k_max * unsiftedCount P x ≥ ∑_{q ∈ Q} unsiftedCount P (x / q) ≥ c_prev * x * ∑ 1/q ≥ c_prev * x`!
        have hcomb : c_prev * x ≤ k_max * (unsiftedCount P x : ℝ) := by
          calc c_prev * x = c_prev * x * 1 := (mul_one _).symm
            _ ≤ c_prev * x * ∑ q ∈ Q, (1 : ℝ) / q :=
                mul_le_mul_of_nonneg_left hQ_mass (by positivity)
            _ = ∑ q ∈ Q, c_prev * (x / (q : ℝ)) := by
                rw [mul_sum]; apply sum_congr rfl; intro q _; ring
            _ ≤ ∑ q ∈ Q, (unsiftedCount P (x / (q : ℝ)) : ℝ) := sum_le_sum hq_unsift
            _ ≤ k_max * (unsiftedCount P x : ℝ) := hcount_mul
        have hc_le : c_new ≤ (1 / k_max) * c_prev := (min_le_right _ _).trans (min_le_right _ _)
        calc c_new * x ≤ ((1 / k_max) * c_prev) * x :=
              mul_le_mul_of_nonneg_right hc_le (by linarith)
          _ = (c_prev * x) / k_max := by ring
          _ ≤ (unsiftedCount P x : ℝ) := (div_le_iff₀ (by linarith)).2 (by linarith)

end

end Erdos1122
