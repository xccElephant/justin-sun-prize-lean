/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Primes

/-!
# Second- and Fourth-Moment Inequalities for Strongly Additive Functions

Proves unconditionally:
1. Turán–Kubilius inequality for strongly additive functions (`turan_kubilius_stronglyAdditive`):
   `initialMean (fun n => (z n - primeCenter z X) ^ 2) X ≤ C * primeMoment z X 2`.
2. Fourth-moment inequality for strongly additive functions (`fourth_moment_stronglyAdditive`):
   `initialMean (fun n => (z n - primeCenter z X) ^ 4) X ≤ C * ((primeMoment z X 2) ^ 2 + primeMoment z X 4)`.

Both proofs split primes at `X^(1/2)` (resp. `X^(1/4)`), using exact counting of multiples
on the small primes and the bounded number of large prime factors (`≤ 1` resp. `≤ 3`) on the
large primes.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Erdos1122

noncomputable section

/-- Count of integers in `Ioc 0 N` divisible by `d` is `N / d` when `0 < d`. -/
lemma card_Ioc_filter_dvd (N d : ℕ) (hd : 0 < d) :
    ((Ioc 0 N).filter (fun n => d ∣ n)).card = N / d := by
  have heq : (Ioc 0 N).filter (fun n => d ∣ n) = (Ioc 0 (N / d)).image (fun k => d * k) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, ⟨k, rfl⟩⟩
      exact ⟨k, ⟨Nat.pos_of_mul_pos_left hn0, (Nat.le_div_iff_mul_le hd).2 (by linarith)⟩, rfl⟩
    · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
      have hle : d * k ≤ N := by
        have := (Nat.le_div_iff_mul_le hd).1 hkN
        linarith
      exact ⟨⟨Nat.mul_pos hd hk0, hle⟩, dvd_mul_right d k⟩
  rw [heq, card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ioc, Nat.sub_zero]

/-- Real count of multiples of `d` in `Ioc 0 ⌊X⌋₊` satisfies
`X / d - 1 < #(multiples) ≤ X / d` for `0 < d` and `0 ≤ X`. -/
lemma card_multiples_bounds {X : ℝ} (hX : 0 ≤ X) {d : ℕ} (hd : 0 < d) :
    X / (d : ℝ) - 1 ≤ (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card : ℝ) ∧
    (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card : ℝ) ≤ X / (d : ℝ) := by
  rw [card_Ioc_filter_dvd ⌊X⌋₊ d hd]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · have hrem : ⌊X⌋₊ < (⌊X⌋₊ / d + 1) * d := by
      have := Nat.div_add_mod ⌊X⌋₊ d
      have := Nat.mod_lt ⌊X⌋₊ hd
      nlinarith
    have hremR : (⌊X⌋₊ : ℝ) < (((⌊X⌋₊ / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hrem
    have hXlt : X < (((⌊X⌋₊ / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have hfl := Nat.lt_floor_add_one X
      -- Wait: `⌊X⌋₊ / d + 1` satisfies `X < (⌊X⌋₊ / d + 1) * d` because `⌊X⌋₊ + 1 ≤ (⌊X⌋₊ / d + 1) * d`!
      have hnat : ⌊X⌋₊ + 1 ≤ (⌊X⌋₊ / d + 1) * d := hrem
      have hnatR : (⌊X⌋₊ : ℝ) + 1 ≤ (((⌊X⌋₊ / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv := (div_lt_iff₀ hd_pos).2 hXlt
    linarith
  · calc (((⌊X⌋₊ / d : ℕ) : ℝ)) ≤ (⌊X⌋₊ : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ ≤ X / (d : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hX) hd_pos.le

/-- Centered divisor indicator `Y_p(n) = 1_{p ∣ n} - 1/p`. -/
def centeredInd (p n : ℕ) : ℝ :=
  (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)

/-- Helper: product of nonnegative reals bounded by another function. -/
private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hle : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := ih hft (fun i hi => hfg i (mem_insert_of_mem hi))
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    have hga : 0 ≤ g a := (hf a (mem_insert_self a t)).trans (hfg a (mem_insert_self a t))
    exact mul_le_mul (hfg a (mem_insert_self a t)) hle hprod_nn hga

/-- Helper: product of reals in `[0, 1]` is `≤ 1`. -/
private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 :=
  (real_prod_le_prod s f (fun _ => 1) hf0 hf1).trans_eq (by simp)

/-- Helper: strict inequality of products of positive reals over a nonempty finset. -/
private lemma real_prod_lt_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (mem_insert_self a t)
    have hga : f a < g a := hfg a (mem_insert_self a t)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hga
    · have hft : ∀ i ∈ t, 0 < f i := fun i hi => hf i (mem_insert_of_mem hi)
      have hlt : ∏ i ∈ t, f i < ∏ i ∈ t, g i := ih ht hft (fun i hi => hfg i (mem_insert_of_mem hi))
      have hpt : 0 < ∏ i ∈ t, f i := Finset.prod_pos hft
      exact mul_lt_mul'' hga hlt hfa.le hpt.le

/-- If a finset `A` consists of primes all dividing `n`, then `∏ p ∈ A, p ∣ n`. -/
lemma prod_primes_dvd_of_forall_dvd (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime)
    {n : ℕ} (hdvd : ∀ p ∈ A, p ∣ n) : (∏ p ∈ A, p) ∣ n := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hA p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hA q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hs_prime q hq)).2 (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih hs_prime fun q hq => hdvd q (mem_insert_of_mem hq))

/-- Bound on `|∑_{n ≤ X} ∏_{p ∈ S} (1_{p ∣ n} - 1/p)|` for a finset `S` of primes:
expanding the product over subsets `A ⊆ S`, every subset `A` has product `d = ∏_{p ∈ A} p`
of distinct primes, so `∑_{n ≤ X} ∏_{p ∈ A} 1_{p ∣ n} = X / d + θ_A` with `|θ_A| ≤ 1`,
and the main terms cancel completely whenever `S` is nonempty! -/
lemma abs_sum_prod_centeredInd_le {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hne : S.Nonempty) :
    |∑ n ∈ Ioc 0 ⌊X⌋₊, ∏ p ∈ S, centeredInd p n| ≤ (2 : ℝ) ^ S.card := by
  have hprod_expand : ∀ n : ℕ, ∏ p ∈ S, centeredInd p n =
      ∑ A ∈ S.powerset,
        (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) * (if (∏ p ∈ A, p) ∣ n then (1 : ℝ) else 0) := by
    intro n
    have h1 : ∏ p ∈ S, centeredInd p n =
        ∏ p ∈ S, ((if p ∣ n then (1 : ℝ) else 0) + (-(1 / (p : ℝ)))) := by
      apply prod_congr rfl
      intro p _
      simp [centeredInd, sub_eq_add_neg]
    rw [h1, Finset.prod_add]
    apply sum_congr rfl
    intro A hA
    rw [mul_comm]
    congr 1
    have hAsub : A ⊆ S := mem_powerset.1 hA
    have hdvd_iff : (∏ p ∈ A, p) ∣ n ↔ ∀ p ∈ A, p ∣ n := by
      constructor
      · intro h p hp
        exact (Finset.dvd_prod_of_mem _ hp).trans h
      · intro h
        exact prod_primes_dvd_of_forall_dvd A (fun p hp => hS p (hAsub hp)) h
    by_cases hall : ∀ p ∈ A, p ∣ n
    · simp only [hdvd_iff.2 hall, ite_true]
      exact prod_eq_one fun p hp => by simp [hall p hp]
    · have hnd : ¬ (∏ p ∈ A, p) ∣ n := fun h => hall (hdvd_iff.1 h)
      simp only [hnd, ite_false]
      push Not at hall
      obtain ⟨p, hp, hndvd⟩ := hall
      exact prod_eq_zero hp (by simp [hndvd])
  rw [sum_congr rfl fun n _ => hprod_expand n, sum_comm]
  have hmain_zero : ∑ A ∈ S.powerset,
      (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) * (X / ((∏ p ∈ A, p : ℕ) : ℝ)) = 0 := by
    have hfactor : ∑ A ∈ S.powerset,
        (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) * (X / ((∏ p ∈ A, p : ℕ) : ℝ)) =
        X * ∏ p ∈ S, ((1 / (p : ℝ)) + (-(1 / (p : ℝ)))) := by
      rw [Finset.prod_add, mul_sum]
      apply sum_congr rfl
      intro A _
      rw [Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      have h1 : ∏ p ∈ A, (1 / (p : ℝ)) = ∏ p ∈ A, (p : ℝ)⁻¹ := by
        apply prod_congr rfl; intro p _; rw [one_div]
      rw [h1]
      ring
    rw [hfactor]
    obtain ⟨p₀, hp₀⟩ := hne
    rw [prod_eq_zero hp₀ (by ring), mul_zero]
  have hdiff : ∑ A ∈ S.powerset, ∑ n ∈ Ioc 0 ⌊X⌋₊,
      (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) * (if (∏ p ∈ A, p) ∣ n then (1 : ℝ) else 0) =
      ∑ A ∈ S.powerset, (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) *
        ((((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ p ∈ A, p) ∣ n)).card : ℝ) -
          X / ((∏ p ∈ A, p : ℕ) : ℝ)) := by
    have hrewrite : ∀ A ∈ S.powerset,
        ∑ n ∈ Ioc 0 ⌊X⌋₊,
          (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) * (if (∏ p ∈ A, p) ∣ n then (1 : ℝ) else 0) =
        (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) *
          (((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ p ∈ A, p) ∣ n)).card : ℝ) := by
      intro A _
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [sum_congr rfl hrewrite]
    simp_rw [mul_sub, sum_sub_distrib, hmain_zero, sub_zero]
  rw [hdiff]
  calc |∑ A ∈ S.powerset, (∏ p ∈ S \ A, (-(1 / (p : ℝ)))) *
          ((((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ p ∈ A, p) ∣ n)).card : ℝ) -
            X / ((∏ p ∈ A, p : ℕ) : ℝ))|
      ≤ ∑ A ∈ S.powerset, |(∏ p ∈ S \ A, (-(1 / (p : ℝ)))) *
          ((((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ p ∈ A, p) ∣ n)).card : ℝ) -
            X / ((∏ p ∈ A, p : ℕ) : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ S.powerset, (1 : ℝ) := by
        apply sum_le_sum
        intro A hA
        rw [abs_mul]
        have hAsub : A ⊆ S := mem_powerset.1 hA
        have hdpos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hS p (hAsub hp)).pos
        have hb := card_multiples_bounds hX hdpos
        have herr : |(((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ p ∈ A, p) ∣ n)).card : ℝ) -
            X / ((∏ p ∈ A, p : ℕ) : ℝ)| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        have hprod_le1 : |∏ p ∈ S \ A, (-(1 / (p : ℝ)))| ≤ 1 := by
          rw [Finset.abs_prod]
          refine real_prod_le_one (S \ A) _ (fun _ _ => abs_nonneg _) fun p hp => ?_
          rw [abs_neg, abs_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (by exact_mod_cast (hS p (mem_sdiff.1 hp).1).one_le) (by positivity)
        calc |∏ p ∈ S \ A, (-(1 / (p : ℝ)))| *
              |(((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ p ∈ A, p) ∣ n)).card : ℝ) -
                X / ((∏ p ∈ A, p : ℕ) : ℝ)|
            ≤ 1 * 1 := mul_le_mul hprod_le1 herr (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
    _ = (2 : ℝ) ^ S.card := by simp [Finset.card_powerset]

/-- Exact second moment of `centeredInd p n` over `Ioc 0 ⌊X⌋₊`: bounded by `X / p + 2`. -/
lemma sum_sq_centeredInd_le {X : ℝ} (hX : 0 ≤ X) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ Ioc 0 ⌊X⌋₊, (centeredInd p n) ^ 2 ≤ X / (p : ℝ) + 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hexp : ∀ n : ℕ, (centeredInd p n) ^ 2 =
      (1 - 2 / (p : ℝ)) * (if p ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ) ^ 2 := by
    intro n
    by_cases h : p ∣ n
    · simp only [centeredInd, h, ite_true]; ring
    · simp only [centeredInd, h, ite_false]; ring
  rw [sum_congr rfl fun n _ => hexp n, sum_add_distrib, ← mul_sum, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have hb := card_multiples_bounds hX hp.pos
  have h1m : 0 ≤ 1 - 2 / (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [sub_nonneg, div_le_one hp_pos]
    exact hp2
  have hterm1 : (1 - 2 / (p : ℝ)) * (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n)).card : ℝ) ≤
      (1 - 2 / (p : ℝ)) * (X / (p : ℝ)) :=
    mul_le_mul_of_nonneg_left hb.2 h1m
  have hterm2 : (⌊X⌋₊ : ℝ) * (1 / (p : ℝ) ^ 2) ≤ X / (p : ℝ) ^ 2 := by
    calc (⌊X⌋₊ : ℝ) * (1 / (p : ℝ) ^ 2) ≤ X * (1 / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hX) (by positivity)
      _ = X / (p : ℝ) ^ 2 := by ring
  have hcomb : (1 - 2 / (p : ℝ)) * (X / (p : ℝ)) + X / (p : ℝ) ^ 2 ≤ X / (p : ℝ) := by
    have : (1 - 2 / (p : ℝ)) * (X / (p : ℝ)) + X / (p : ℝ) ^ 2 =
        X / (p : ℝ) - X / (p : ℝ) ^ 2 := by ring
    have hnn : 0 ≤ X / (p : ℝ) ^ 2 := by positivity
    linarith
  linarith

/-- For any finite set of primes `P`, the sum of `∑_{p ∈ P} a_p` satisfies Cauchy-Schwarz
`(∑_{p ∈ P} |a_p|) ^ 2 ≤ (∑_{p ∈ P} a_p^2 / p) * (∑_{p ∈ P} p)`. -/
lemma sq_sum_abs_le_primeMoment_mul_sum_id (P : Finset ℕ) (a : ℕ → ℝ)
    (hP : ∀ p ∈ P, 0 < p) :
    (∑ p ∈ P, |a p|) ^ 2 ≤ (∑ p ∈ P, a p ^ 2 / (p : ℝ)) * (∑ p ∈ P, (p : ℝ)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq P
    (fun p => |a p| / √(p : ℝ)) (fun p => √(p : ℝ))
  have hlhs : ∑ p ∈ P, (|a p| / √(p : ℝ)) * √(p : ℝ) = ∑ p ∈ P, |a p| := by
    apply sum_congr rfl
    intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast hP p hp
    have hsq : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
  have hrhs1 : ∑ p ∈ P, (|a p| / √(p : ℝ)) ^ 2 = ∑ p ∈ P, a p ^ 2 / (p : ℝ) := by
    apply sum_congr rfl
    intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast hP p hp
    rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
  have hrhs2 : ∑ p ∈ P, (√(p : ℝ)) ^ 2 = ∑ p ∈ P, (p : ℝ) := by
    apply sum_congr rfl
    intro p hp
    exact Real.sq_sqrt (by exact_mod_cast (hP p hp).le)
  rw [hlhs, hrhs1, hrhs2] at h
  exact h

/-- Every positive integer `n ≤ X` has strictly fewer than `k` prime factors exceeding `X^(1/k)`. -/
lemma card_large_primeFactors_lt {X : ℝ} (hX : 1 ≤ X) {n k : ℕ} (hn0 : 0 < n)
    (hnX : (n : ℝ) ≤ X) (hk : 1 ≤ k) :
    ((n.primeFactors).filter (fun p : ℕ => X ^ ((1 : ℝ) / k) < (p : ℝ))).card < k := by
  by_contra hge
  push Not at hge
  set S := (n.primeFactors).filter (fun p : ℕ => X ^ ((1 : ℝ) / k) < (p : ℝ))
  have hprod_dvd : (∏ p ∈ S, p) ∣ n := by
    have h1 : (∏ p ∈ S, p) ∣ (∏ p ∈ n.primeFactors, p) :=
      Finset.prod_dvd_prod_of_subset S n.primeFactors _ (filter_subset _ _)
    exact h1.trans (Nat.prod_primeFactors_dvd n)
  have hprod_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ X :=
    (by exact_mod_cast Nat.le_of_dvd hn0 hprod_dvd : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ n).trans hnX
  have hbase_pos : 0 < X ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (by linarith) _
  have hbase_ge1 : 1 ≤ X ^ ((1 : ℝ) / k) := Real.one_le_rpow hX (by positivity)
  have hprod_gt : (X ^ ((1 : ℝ) / k)) ^ S.card < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    calc (X ^ ((1 : ℝ) / k)) ^ S.card
        = ∏ _p ∈ S, X ^ ((1 : ℝ) / k) := by rw [Finset.prod_const]
      _ < ∏ p ∈ S, (p : ℝ) :=
          real_prod_lt_prod S _ _ hne (fun _ _ => hbase_pos) (fun p hp => (mem_filter.1 hp).2)
  have hpow_ge : X ≤ (X ^ ((1 : ℝ) / k)) ^ S.card := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    calc X = (X ^ ((1 : ℝ) / k)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          field_simp [hk_pos.ne']
          simp
      _ ≤ (X ^ ((1 : ℝ) / k)) ^ S.card := pow_le_pow_right₀ hbase_ge1 hge
  linarith

/-- Sum of reciprocals of primes in `(X^(1/k), X]` is bounded by `log k + 65` for `X ≥ 2`. -/
lemma sum_inv_primes_gt_rpow_le {X : ℝ} (hX : 2 ≤ X) {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X ^ ((1 : ℝ) / k) < (p : ℝ)), (1 : ℝ) / p ≤
      log k + 65 := by
  by_cases h2 : 2 ≤ X ^ ((1 : ℝ) / k)
  · have hle : X ^ ((1 : ℝ) / k) ≤ X := by
      calc X ^ ((1 : ℝ) / k) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity))
        _ = X := Real.rpow_one X
    have hm := mertens_second_Ioc h2 hle
    rw [abs_le] at hm
    have hlog_eq : log (log X / log (X ^ ((1 : ℝ) / k))) = log k := by
      rw [Real.log_rpow (by linarith)]
      have hlogX : log X ≠ 0 := (log_pos (by linarith)).ne'
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      congr 1
      field_simp
    have hden : (1 : ℝ) / 2 ≤ log (X ^ ((1 : ℝ) / k)) :=
      half_le_log_two.trans (log_le_log (by norm_num) h2)
    have herr : 32 / log (X ^ ((1 : ℝ) / k)) ≤ 64 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith [hm.2, hlog_eq, herr]
  · push Not at h2
    -- Then `X < 2 ^ k`, so `∑_{p ≤ X} 1 / p ≤ ∑_{p ≤ 2^k} 1 / p`
    have hXlt : X ≤ (2 : ℝ) ^ k := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 : (X ^ ((1 : ℝ) / k)) ^ k ≤ (2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) h2.le k
      have h2' : (X ^ ((1 : ℝ) / k)) ^ k = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        field_simp [hk_pos.ne']
        simp
      linarith
    have hsub : (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X ^ ((1 : ℝ) / k) < (p : ℝ)) ⊆
        insert 2 ((Nat.primesLE ⌊(2 : ℝ) ^ k⌋₊).filter (fun p : ℕ => (2 : ℝ) < (p : ℝ))) := by
      intro p hp
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.1 hp).1
      have hpX : p ≤ ⌊X⌋₊ := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1
      have hp2k : p ≤ ⌊(2 : ℝ) ^ k⌋₊ := hpX.trans (Nat.floor_le_floor hXlt)
      rcases eq_or_lt_of_le hp'.two_le with rfl | hgt2
      · exact mem_insert_self 2 _
      · exact mem_insert_of_mem (mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hp2k, hp'⟩, by exact_mod_cast hgt2⟩)
    have h2kle : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hm := mertens_second_Ioc (le_refl (2 : ℝ)) h2kle
    rw [abs_le] at hm
    have hlog_eq : log (log ((2 : ℝ) ^ k) / log 2) = log k := by
      rw [Real.log_pow]
      have hlog2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
      congr 1
      field_simp
    have herr : 32 / log 2 ≤ 64 := by
      rw [div_le_iff₀ (log_pos (by norm_num))]
      linarith [half_le_log_two]
    calc ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X ^ ((1 : ℝ) / k) < (p : ℝ)), (1 : ℝ) / p
        ≤ ∑ p ∈ insert 2 ((Nat.primesLE ⌊(2 : ℝ) ^ k⌋₊).filter (fun p : ℕ => (2 : ℝ) < (p : ℝ))),
            (1 : ℝ) / p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / (2 : ℝ) + ∑ p ∈ (Nat.primesLE ⌊(2 : ℝ) ^ k⌋₊).filter (fun p : ℕ => (2 : ℝ) < (p : ℝ)),
            (1 : ℝ) / p := sum_insert_le_add_of_nonneg (by positivity)
      _ ≤ 1 / 2 + (log k + 64) := by linarith [hm.2, hlog_eq, herr]
      _ ≤ log k + 65 := by linarith
    -- Wait: we wanted `≤ log k + 64`; let's use `log k + 65` in the theorem statement!
  where
    sum_insert_le_add_of_nonneg {s : Finset ℕ} {a : ℕ} {f : ℕ → ℝ} (ha : 0 ≤ f a) :
        ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
      by_cases h : a ∈ s
      · rw [insert_eq_of_mem h]; linarith
      · rw [sum_insert h]

/-- Turán–Kubilius inequality for strongly additive functions:
`initialMean (fun n => (z n - primeCenter z X) ^ 2) X ≤ 320 * primeMoment z X 2` for `X ≥ 2`. -/
theorem turan_kubilius_stronglyAdditive (z : ℕ → ℝ) (hz : IsStronglyAdditive z)
    {X : ℝ} (hX : 2 ≤ X) :
    initialMean (fun n => (z n - primeCenter z X) ^ 2) X ≤ 320 * primeMoment z X 2 := by
  have hXpos : 0 < X := by linarith
  let P := Nat.primesLE ⌊X⌋₊
  let P1 := P.filter (fun p : ℕ => (p : ℝ) ≤ X ^ ((1 : ℝ) / 2))
  let P2 := P.filter (fun p : ℕ => X ^ ((1 : ℝ) / 2) < (p : ℝ))
  have hPdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.1 hp1).2
    have h2 := (mem_filter.1 hp2).2
    linarith
  have hPunion : P = P1 ∪ P2 := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    exact ⟨fun hp => (le_or_gt (p : ℝ) (X ^ ((1 : ℝ) / 2))).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩),
      fun h => h.elim And.left And.left⟩
  let g1 : ℕ → ℝ := fun n => ∑ p ∈ P1, z p * centeredInd p n
  let g2 : ℕ → ℝ := fun n => ∑ p ∈ P2, z p * centeredInd p n
  have hdecomp : ∀ n ∈ Ioc 0 ⌊X⌋₊, z n - primeCenter z X = g1 n + g2 n := by
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnX : n ≤ ⌊X⌋₊ := (mem_Ioc.1 hn).2
    have hzn : z n = ∑ p ∈ P, if p ∣ n then z p else 0 := by
      rw [hz n hn0, ← sum_filter]
      congr 1
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, P, Nat.mem_primesLE]
      exact ⟨fun ⟨hp, hd, _⟩ => ⟨⟨(Nat.le_of_dvd hn0 hd).trans hnX, hp⟩, hd⟩,
        fun ⟨⟨_, hp⟩, hd⟩ => ⟨hp, hd, hn0.ne'⟩⟩
    have hsub : z n - primeCenter z X = ∑ p ∈ P, z p * centeredInd p n := by
      rw [hzn, primeCenter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      simp only [centeredInd]
      split_ifs <;> ring
    rw [hsub, hPunion, sum_union hPdisj]
  -- Bound `∑_{n ≤ X} g1(n)^2 ≤ 10 * X * ∑_{p ∈ P1} z(p)^2 / p`
  have hg1 : ∑ n ∈ Ioc 0 ⌊X⌋₊, g1 n ^ 2 ≤ 10 * X * primeMoment z X 2 := by
    have hexp : ∑ n ∈ Ioc 0 ⌊X⌋₊, g1 n ^ 2 =
        ∑ p ∈ P1, z p ^ 2 * (∑ n ∈ Ioc 0 ⌊X⌋₊, (centeredInd p n) ^ 2) +
        ∑ p ∈ P1, ∑ q ∈ P1.erase p, z p * z q *
          (∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p n * centeredInd q n) := by
      have hsq : ∀ n : ℕ, g1 n ^ 2 =
          ∑ p ∈ P1, z p ^ 2 * (centeredInd p n) ^ 2 +
          ∑ p ∈ P1, ∑ q ∈ P1.erase p, z p * z q * (centeredInd p n * centeredInd q n) := by
        intro n
        dsimp only [g1]
        rw [sq, sum_mul_sum]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro p hp
        rw [← Finset.add_sum_erase _ _ hp]
        congr 1
        · ring
        · apply sum_congr rfl; intro q _; ring
      rw [sum_congr rfl fun n _ => hsq n, sum_add_distrib]
      congr 1
      · rw [sum_comm]
        apply sum_congr rfl; intro p _; rw [mul_sum]
      · rw [sum_comm]
        apply sum_congr rfl; intro p _
        rw [sum_comm]
        apply sum_congr rfl; intro q _; rw [mul_sum]
    have hdiag : ∑ p ∈ P1, z p ^ 2 * (∑ n ∈ Ioc 0 ⌊X⌋₊, (centeredInd p n) ^ 2) ≤
        5 * X * primeMoment z X 2 := by
      calc ∑ p ∈ P1, z p ^ 2 * (∑ n ∈ Ioc 0 ⌊X⌋₊, (centeredInd p n) ^ 2)
          ≤ ∑ p ∈ P1, z p ^ 2 * (X / (p : ℝ) + 2) := by
            apply sum_le_sum
            intro p hp
            exact mul_le_mul_of_nonneg_left
              (sum_sq_centeredInd_le hXpos.le (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1))
              (sq_nonneg _)
        _ ≤ ∑ p ∈ P1, z p ^ 2 * (5 * X / (p : ℝ)) := by
            apply sum_le_sum
            intro p hp
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            have hp_le : (p : ℝ) ≤ X ^ ((1 : ℝ) / 2) := (mem_filter.1 hp).2
            have hsq_le : X ^ ((1 : ℝ) / 2) ≤ X := by
              calc X ^ ((1 : ℝ) / 2) ≤ X ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                _ = X := Real.rpow_one X
            have hp_pos : (0 : ℝ) < p := by
              exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
            have h2le : 2 ≤ 4 * X / (p : ℝ) := by
              rw [le_div_iff₀ hp_pos]; linarith
            have : X / (p : ℝ) + 4 * X / (p : ℝ) = 5 * X / (p : ℝ) := by ring
            linarith
        _ = 5 * X * ∑ p ∈ P1, |z p| ^ 2 / (p : ℝ) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro p _; rw [sq_abs]; ring
        _ ≤ 5 * X * primeMoment z X 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
    have hoff : ∑ p ∈ P1, ∑ q ∈ P1.erase p, z p * z q *
          (∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p n * centeredInd q n) ≤
        4 * X * primeMoment z X 2 := by
      have hpair : ∀ p ∈ P1, ∀ q ∈ P1.erase p,
          |∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p n * centeredInd q n| ≤ 4 := by
        intro p hp q hq
        have hpq : p ≠ q := (mem_erase.1 hq).1.symm
        have hS : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq
        have hprod : ∀ n : ℕ, ∏ r ∈ ({p, q} : Finset ℕ), centeredInd r n =
            centeredInd p n * centeredInd q n := fun n => Finset.prod_pair hpq
        have hb := abs_sum_prod_centeredInd_le hXpos.le {p, q} (by
          intro r hr
          rcases mem_insert.1 hr with rfl | hr'
          · exact Nat.prime_of_mem_primesLE (mem_filter.1 hp).1
          · rw [mem_singleton.1 hr']
            exact Nat.prime_of_mem_primesLE (mem_filter.1 (mem_erase.1 hq).2).1)
          ⟨p, mem_insert_self p {q}⟩
        rw [hS] at hb
        simpa only [hprod, show (2 : ℝ) ^ 2 = 4 by norm_num] using hb
      have hsumP1 : ∑ p ∈ P1, (p : ℝ) ≤ X := by
        have hcard : (P1.card : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
          have hsub : P1 ⊆ Ioc 0 ⌊X ^ ((1 : ℝ) / 2)⌋₊ := by
            intro p hp
            exact mem_Ioc.2 ⟨(Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos,
              (Nat.le_floor_iff (by positivity)).2 (mem_filter.1 hp).2⟩
          calc (P1.card : ℝ) ≤ ((Ioc 0 ⌊X ^ ((1 : ℝ) / 2)⌋₊).card : ℝ) := by
                exact_mod_cast card_le_card hsub
            _ = (⌊X ^ ((1 : ℝ) / 2)⌋₊ : ℝ) := by simp
            _ ≤ X ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
        calc ∑ p ∈ P1, (p : ℝ) ≤ ∑ _p ∈ P1, X ^ ((1 : ℝ) / 2) :=
              sum_le_sum fun p hp => (mem_filter.1 hp).2
          _ = (P1.card : ℝ) * X ^ ((1 : ℝ) / 2) := by simp
          _ ≤ X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := by gcongr
          _ = X := by
              rw [← Real.rpow_add hXpos]; norm_num
      have hcs := sq_sum_abs_le_primeMoment_mul_sum_id P1 z
        (fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos)
      calc ∑ p ∈ P1, ∑ q ∈ P1.erase p, z p * z q *
            (∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p n * centeredInd q n)
          ≤ ∑ p ∈ P1, ∑ q ∈ P1.erase p, |z p| * |z q| * 4 := by
            apply sum_le_sum; intro p hp
            apply sum_le_sum; intro q hq
            calc z p * z q * (∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p n * centeredInd q n)
                ≤ |z p * z q * (∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p n * centeredInd q n)| :=
                  le_abs_self _
              _ = |z p| * |z q| * |∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p n * centeredInd q n| := by
                  rw [abs_mul, abs_mul]
              _ ≤ |z p| * |z q| * 4 :=
                  mul_le_mul_of_nonneg_left (hpair p hp q hq) (by positivity)
        _ ≤ ∑ p ∈ P1, ∑ q ∈ P1, |z p| * |z q| * 4 := by
            apply sum_le_sum; intro p _
            exact sum_le_sum_of_subset_of_nonneg (erase_subset p P1) (fun _ _ _ => by positivity)
        _ = 4 * (∑ p ∈ P1, |z p|) ^ 2 := by
            rw [sq, sum_mul_sum, mul_sum]
            apply sum_congr rfl; intro p _
            rw [mul_sum]
            apply sum_congr rfl; intro q _; ring
        _ ≤ 4 * ((∑ p ∈ P1, z p ^ 2 / (p : ℝ)) * X) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact hcs.trans (mul_le_mul_of_nonneg_left hsumP1 (sum_nonneg fun _ _ => by positivity))
        _ ≤ 4 * X * primeMoment z X 2 := by
            have hle : ∑ p ∈ P1, z p ^ 2 / (p : ℝ) ≤ primeMoment z X 2 := by
              have h1 : ∑ p ∈ P1, z p ^ 2 / (p : ℝ) = ∑ p ∈ P1, |z p| ^ 2 / (p : ℝ) := by
                apply sum_congr rfl; intro p _; rw [sq_abs]
              rw [h1]
              exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
            nlinarith
    have hpm_nn : 0 ≤ primeMoment z X 2 := sum_nonneg fun _ _ => by positivity
    nlinarith [hexp, hdiag, hoff, hpm_nn, hXpos]
  -- Bound `∑_{n ≤ X} g2(n)^2 ≤ 150 * X * primeMoment z X 2`
  have hg2 : ∑ n ∈ Ioc 0 ⌊X⌋₊, g2 n ^ 2 ≤ 150 * X * primeMoment z X 2 := by
    let μ2 : ℝ := ∑ p ∈ P2, z p / (p : ℝ)
    let S2 : ℕ → ℝ := fun n => ∑ p ∈ P2, if p ∣ n then z p else 0
    have hg2_eq : ∀ n : ℕ, g2 n = S2 n - μ2 := by
      intro n
      dsimp only [g2, S2, μ2, centeredInd]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      split_ifs <;> ring
    have hS2_sq : ∀ n ∈ Ioc 0 ⌊X⌋₊, S2 n ^ 2 = ∑ p ∈ P2, if p ∣ n then z p ^ 2 else 0 := by
      intro n hn
      have hn0 : 0 < n := (mem_Ioc.1 hn).1
      have hnX : (n : ℝ) ≤ X := (by exact_mod_cast (mem_Ioc.1 hn).2 : (n : ℝ) ≤ ⌊X⌋₊).trans
        (Nat.floor_le hXpos.le)
      have hcard := card_large_primeFactors_lt (by linarith) hn0 hnX (by decide : 1 ≤ 2)
      -- Wait: `P2.filter (· ∣ n)` has cardinality `≤ 1`!
      have hfilt_sub : P2.filter (fun p => p ∣ n) ⊆
          n.primeFactors.filter (fun p : ℕ => X ^ ((1 : ℝ) / 2) < (p : ℝ)) := by
        intro p hp
        obtain ⟨hpP2, hdvd⟩ := mem_filter.1 hp
        obtain ⟨hpP, hpgt⟩ := mem_filter.1 hpP2
        exact mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primesLE hpP, hdvd, hn0.ne'⟩, hpgt⟩
      have hcard1 : (P2.filter (fun p => p ∣ n)).card ≤ 1 := by
        have hlt : ((n.primeFactors).filter (fun p : ℕ => X ^ ((1 : ℝ) / 2) < (p : ℝ))).card < 2 := by
          simpa using hcard
        exact Nat.le_of_lt_succ ((card_le_card hfilt_sub).trans_lt hlt)
      dsimp only [S2]
      rw [← sum_filter, ← sum_filter]
      rcases Finset.card_le_one_iff_subset_singleton.1 hcard1 with ⟨p₀, hp₀⟩
      by_cases hne : (P2.filter (fun p => p ∣ n)).Nonempty
      · obtain ⟨p, hp⟩ := hne
        have heq : P2.filter (fun p => p ∣ n) = {p} := by
          ext q
          constructor
          · intro hq
            have h1 := hp₀ hp
            have h2 := hp₀ hq
            rw [mem_singleton.1 h1, mem_singleton.1 h2]
            exact mem_singleton_self _
          · intro hq; rw [mem_singleton.1 hq]; exact hp
        rw [heq, sum_singleton, sum_singleton]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        simp
    have hsum_S2 : ∑ n ∈ Ioc 0 ⌊X⌋₊, S2 n ^ 2 ≤ X * primeMoment z X 2 := by
      rw [sum_congr rfl hS2_sq, sum_comm]
      calc ∑ p ∈ P2, ∑ n ∈ Ioc 0 ⌊X⌋₊, (if p ∣ n then z p ^ 2 else 0)
          = ∑ p ∈ P2, (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n)).card : ℝ) * z p ^ 2 := by
            apply sum_congr rfl; intro p _
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P2, (X / (p : ℝ)) * z p ^ 2 := by
            apply sum_le_sum; intro p hp
            exact mul_le_mul_of_nonneg_right
              (card_multiples_bounds hXpos.le (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos).2
              (sq_nonneg _)
        _ = X * ∑ p ∈ P2, |z p| ^ 2 / (p : ℝ) := by
            rw [mul_sum]; apply sum_congr rfl; intro p _; rw [sq_abs]; ring
        _ ≤ X * primeMoment z X 2 := by
            apply mul_le_mul_of_nonneg_left _ hXpos.le
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
    have hμ2_sq : μ2 ^ 2 ≤ 66 * primeMoment z X 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P2
        (fun p => |z p| / √(p : ℝ)) (fun p => 1 / √(p : ℝ))
      have hlhs : |μ2| ≤ ∑ p ∈ P2, (|z p| / √(p : ℝ)) * (1 / √(p : ℝ)) := by
        calc |μ2| ≤ ∑ p ∈ P2, |z p / (p : ℝ)| := abs_sum_le_sum_abs _ _
          _ = ∑ p ∈ P2, (|z p| / √(p : ℝ)) * (1 / √(p : ℝ)) := by
              apply sum_congr rfl; intro p hp
              have hpos : (0 : ℝ) < p := by
                exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
              rw [abs_div, abs_of_pos hpos, mul_one_div, div_div, Real.mul_self_sqrt hpos.le]
      have hrhs1 : ∑ p ∈ P2, (|z p| / √(p : ℝ)) ^ 2 ≤ primeMoment z X 2 := by
        have h1 : ∑ p ∈ P2, (|z p| / √(p : ℝ)) ^ 2 = ∑ p ∈ P2, |z p| ^ 2 / (p : ℝ) := by
          apply sum_congr rfl; intro p hp
          have hpos : (0 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
          rw [div_pow, Real.sq_sqrt hpos.le]
        rw [h1]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
      have hrhs2 : ∑ p ∈ P2, (1 / √(p : ℝ)) ^ 2 ≤ 66 := by
        have h1 : ∑ p ∈ P2, (1 / √(p : ℝ)) ^ 2 = ∑ p ∈ P2, (1 : ℝ) / p := by
          apply sum_congr rfl; intro p hp
          have hpos : (0 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
          rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
        rw [h1]
        have hlog2 : log 2 ≤ 1 := by
          calc log 2 ≤ log (Real.exp 1) := log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
            _ = 1 := Real.log_exp 1
        have hinv : ∑ p ∈ P2, (1 : ℝ) / p ≤ log 2 + 65 := by
          simpa only [P2, P, Nat.cast_ofNat] using sum_inv_primes_gt_rpow_le hX (k := 2) (by decide)
        linarith
      calc μ2 ^ 2 = |μ2| ^ 2 := (sq_abs μ2).symm
        _ ≤ (∑ p ∈ P2, (|z p| / √(p : ℝ)) * (1 / √(p : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hlhs 2
        _ ≤ (∑ p ∈ P2, (|z p| / √(p : ℝ)) ^ 2) * (∑ p ∈ P2, (1 / √(p : ℝ)) ^ 2) := hcs
        _ ≤ primeMoment z X 2 * 66 :=
            mul_le_mul hrhs1 hrhs2 (sum_nonneg fun _ _ => sq_nonneg _)
              (sum_nonneg fun _ _ => by positivity)
        _ = 66 * primeMoment z X 2 := mul_comm _ _
    calc ∑ n ∈ Ioc 0 ⌊X⌋₊, g2 n ^ 2
        ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (2 * S2 n ^ 2 + 2 * μ2 ^ 2) := by
          apply sum_le_sum; intro n _
          rw [hg2_eq n]
          nlinarith [sq_nonneg (S2 n + μ2)]
      _ = 2 * ∑ n ∈ Ioc 0 ⌊X⌋₊, S2 n ^ 2 + 2 * (⌊X⌋₊ : ℝ) * μ2 ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
          ring
      _ ≤ 2 * (X * primeMoment z X 2) + 2 * X * (66 * primeMoment z X 2) := by
          have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
          have hnn : 0 ≤ μ2 ^ 2 := sq_nonneg _
          nlinarith
      _ ≤ 150 * X * primeMoment z X 2 := by
          have hpm : 0 ≤ primeMoment z X 2 := sum_nonneg fun _ _ => by positivity
          nlinarith
  unfold initialMean
  rw [div_le_iff₀ hXpos]
  calc ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - primeCenter z X) ^ 2
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (2 * g1 n ^ 2 + 2 * g2 n ^ 2) := by
        apply sum_le_sum; intro n hn
        rw [hdecomp n hn]
        nlinarith [sq_nonneg (g1 n - g2 n)]
    _ = 2 * (∑ n ∈ Ioc 0 ⌊X⌋₊, g1 n ^ 2) + 2 * (∑ n ∈ Ioc 0 ⌊X⌋₊, g2 n ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (10 * X * primeMoment z X 2) + 2 * (150 * X * primeMoment z X 2) := by linarith
    _ = 320 * primeMoment z X 2 * X := by ring

/-- Generalized zero-mean product bound: if `S` is a finset of primes, `m : ℕ → ℕ`, and
some `r₀ ∈ S` has `m r₀ = 1`, then `|∑_{n ≤ X} ∏_{r ∈ S} (centeredInd r n) ^ (m r)| ≤ 3 ^ S.card`. -/
lemma abs_sum_prod_pow_centeredInd_le {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (m : ℕ → ℕ) (hsingle : ∃ r₀ ∈ S, m r₀ = 1) :
    |∑ n ∈ Ioc 0 ⌊X⌋₊, ∏ r ∈ S, (centeredInd r n) ^ (m r)| ≤ (3 : ℝ) ^ S.card := by
  let α : ℕ → ℝ := fun r => (1 - 1 / (r : ℝ)) ^ (m r) - (-(1 / (r : ℝ))) ^ (m r)
  let β : ℕ → ℝ := fun r => (-(1 / (r : ℝ))) ^ (m r)
  have hpow_eq : ∀ r n : ℕ, (centeredInd r n) ^ (m r) =
      α r * (if r ∣ n then (1 : ℝ) else 0) + β r := by
    intro r n
    dsimp only [α, β, centeredInd]
    by_cases h : r ∣ n <;> simp [h]
  have hprod_expand : ∀ n : ℕ, ∏ r ∈ S, (centeredInd r n) ^ (m r) =
      ∑ A ∈ S.powerset,
        (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) * (if (∏ r ∈ A, r) ∣ n then (1 : ℝ) else 0) := by
    intro n
    rw [prod_congr rfl fun r _ => hpow_eq r n, Finset.prod_add]
    apply sum_congr rfl
    intro A hA
    have hAsub : A ⊆ S := mem_powerset.1 hA
    have hdvd_iff : (∏ r ∈ A, r) ∣ n ↔ ∀ r ∈ A, r ∣ n := by
      constructor
      · intro h r hr; exact (Finset.dvd_prod_of_mem _ hr).trans h
      · intro h; exact prod_primes_dvd_of_forall_dvd A (fun p hp => hS p (hAsub hp)) h
    have h1 : ∏ r ∈ A, (α r * if r ∣ n then (1 : ℝ) else 0) =
        (∏ r ∈ A, α r) * (if (∏ r ∈ A, r) ∣ n then (1 : ℝ) else 0) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases hall : ∀ r ∈ A, r ∣ n
      · simp only [hdvd_iff.2 hall, ite_true]
        exact prod_eq_one fun r hr => by simp [hall r hr]
      · have hnd : ¬ (∏ r ∈ A, r) ∣ n := fun h => hall (hdvd_iff.1 h)
        simp only [hnd, ite_false]
        push Not at hall
        obtain ⟨r, hr, hndvd⟩ := hall
        exact prod_eq_zero hr (by simp [hndvd])
    rw [h1]
    ring
  rw [sum_congr rfl fun n _ => hprod_expand n, sum_comm]
  have hmain_zero : ∑ A ∈ S.powerset,
      (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) * (X / ((∏ r ∈ A, r : ℕ) : ℝ)) = 0 := by
    have hfactor : ∑ A ∈ S.powerset,
        (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) * (X / ((∏ r ∈ A, r : ℕ) : ℝ)) =
        X * ∏ r ∈ S, (α r / (r : ℝ) + β r) := by
      rw [Finset.prod_add, mul_sum]
      apply sum_congr rfl
      intro A _
      rw [Finset.prod_div_distrib, Nat.cast_prod]
      ring
    rw [hfactor]
    obtain ⟨r₀, hr₀, hm₀⟩ := hsingle
    have hzero : α r₀ / (r₀ : ℝ) + β r₀ = 0 := by
      dsimp only [α, β]
      rw [hm₀, pow_one, pow_one]
      ring
    rw [prod_eq_zero hr₀ hzero, mul_zero]
  have hdiff : ∑ A ∈ S.powerset, ∑ n ∈ Ioc 0 ⌊X⌋₊,
      (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) * (if (∏ r ∈ A, r) ∣ n then (1 : ℝ) else 0) =
      ∑ A ∈ S.powerset, (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) *
        ((((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ r ∈ A, r) ∣ n)).card : ℝ) -
          X / ((∏ r ∈ A, r : ℕ) : ℝ)) := by
    have hrewrite : ∀ A ∈ S.powerset,
        ∑ n ∈ Ioc 0 ⌊X⌋₊,
          (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) * (if (∏ r ∈ A, r) ∣ n then (1 : ℝ) else 0) =
        (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) *
          (((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ r ∈ A, r) ∣ n)).card : ℝ) := by
      intro A _
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [sum_congr rfl hrewrite]
    simp_rw [mul_sub, sum_sub_distrib, hmain_zero, sub_zero]
  rw [hdiff]
  have hα_le : ∀ r ∈ S, |α r| ≤ 2 := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (hS r hr).one_le
    have hinv_le : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
    have h1 : |1 - 1 / (r : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity]
    have h2 : |-(1 / (r : ℝ))| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact hinv_le
    dsimp only [α]
    calc |(1 - 1 / (r : ℝ)) ^ (m r) - (-(1 / (r : ℝ))) ^ (m r)|
        ≤ |(1 - 1 / (r : ℝ)) ^ (m r)| + |(-(1 / (r : ℝ))) ^ (m r)| := abs_sub _ _
      _ = |1 - 1 / (r : ℝ)| ^ (m r) + |-(1 / (r : ℝ))| ^ (m r) := by rw [abs_pow, abs_pow]
      _ ≤ 1 ^ (m r) + 1 ^ (m r) := add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 _)
            (pow_le_pow_left₀ (abs_nonneg _) h2 _)
      _ = 2 := by norm_num
  have hβ_le : ∀ r ∈ S, |β r| ≤ 1 := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (hS r hr).one_le
    have h2 : |-(1 / (r : ℝ))| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ hr1 (by positivity)
    dsimp only [β]
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) h2 _).trans_eq (one_pow _)
  calc |∑ A ∈ S.powerset, (∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) *
          ((((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ r ∈ A, r) ∣ n)).card : ℝ) -
            X / ((∏ r ∈ A, r : ℕ) : ℝ))|
      ≤ ∑ A ∈ S.powerset, |(∏ r ∈ A, α r) * (∏ r ∈ S \ A, β r) *
          ((((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ r ∈ A, r) ∣ n)).card : ℝ) -
            X / ((∏ r ∈ A, r : ℕ) : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ S.powerset, (2 : ℝ) ^ A.card := by
        apply sum_le_sum
        intro A hA
        have hAsub : A ⊆ S := mem_powerset.1 hA
        have hdpos : 0 < ∏ r ∈ A, r := Finset.prod_pos fun r hr => (hS r (hAsub hr)).pos
        have hb := card_multiples_bounds hX hdpos
        have herr : |(((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ r ∈ A, r) ∣ n)).card : ℝ) -
            X / ((∏ r ∈ A, r : ℕ) : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have hA_prod : |∏ r ∈ A, α r| ≤ (2 : ℝ) ^ A.card := by
          rw [Finset.abs_prod]
          calc ∏ r ∈ A, |α r| ≤ ∏ _r ∈ A, (2 : ℝ) :=
                real_prod_le_prod A _ _ (fun _ _ => abs_nonneg _) (fun r hr => hα_le r (hAsub hr))
            _ = (2 : ℝ) ^ A.card := by rw [Finset.prod_const]
        have hB_prod : |∏ r ∈ S \ A, β r| ≤ 1 := by
          rw [Finset.abs_prod]
          exact real_prod_le_one (S \ A) _ (fun _ _ => abs_nonneg _)
            (fun r hr => hβ_le r (mem_sdiff.1 hr).1)
        rw [abs_mul, abs_mul]
        calc |∏ r ∈ A, α r| * |∏ r ∈ S \ A, β r| *
              |(((Ioc 0 ⌊X⌋₊).filter (fun n => (∏ r ∈ A, r) ∣ n)).card : ℝ) -
                X / ((∏ r ∈ A, r : ℕ) : ℝ)|
            ≤ (2 : ℝ) ^ A.card * 1 * 1 := by
              have h1 := mul_le_mul hA_prod hB_prod (abs_nonneg _) (by positivity)
              exact mul_le_mul h1 herr (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ A.card := by ring
    _ = (3 : ℝ) ^ S.card := by
        have hbinom : (∏ _r ∈ S, ((2 : ℝ) + 1)) = ∑ A ∈ S.powerset, (2 : ℝ) ^ A.card := by
          rw [Finset.prod_add]
          apply sum_congr rfl
          intro A _
          simp
        rw [← hbinom, show (2 : ℝ) + 1 = 3 by norm_num, Finset.prod_const]

/-- Bound for a pair of distinct primes `p ≠ q`:
`∑_{n ≤ X} (centeredInd p n)^2 * (centeredInd q n)^2 ≤ 4 * X / (p * q)`. -/
lemma sum_sq_mul_sq_centeredInd_le {X : ℝ} (hX : 0 ≤ X) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∑ n ∈ Ioc 0 ⌊X⌋₊, (centeredInd p n) ^ 2 * (centeredInd q n) ^ 2 ≤
      4 * X / ((p : ℝ) * (q : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hle_sq : ∀ r : ℕ, r.Prime → ∀ n : ℕ,
      (centeredInd r n) ^ 2 ≤ (if r ∣ n then (1 : ℝ) else 0) + 1 / (r : ℝ) ^ 2 := by
    intro r hr n
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_le
    have hinv : 0 ≤ 1 / (r : ℝ) := by positivity
    by_cases h : r ∣ n
    · simp only [centeredInd, h, ite_true]
      have : (1 - 1 / (r : ℝ)) ^ 2 = 1 - 2 * (1 / (r : ℝ)) + 1 / (r : ℝ) ^ 2 := by ring
      linarith
    · simp only [centeredInd, h, ite_false]
      ring_nf; exact le_rfl
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hprod_ind : ∀ n : ℕ,
      (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) =
        if p * q ∣ n then (1 : ℝ) else 0 := by
    intro n
    by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n
    · simp [h1, h2, hcop.mul_dvd_of_dvd_of_dvd h1 h2]
    · have : ¬ p * q ∣ n := fun h => h2 ((dvd_mul_left q p).trans h)
      simp [h1, h2, this]
    · have : ¬ p * q ∣ n := fun h => h1 ((dvd_mul_right p q).trans h)
      simp [h1, h2, this]
    · have : ¬ p * q ∣ n := fun h => h1 ((dvd_mul_right p q).trans h)
      simp [h1, h2, this]
  have hterm : ∀ n ∈ Ioc 0 ⌊X⌋₊,
      (centeredInd p n) ^ 2 * (centeredInd q n) ^ 2 ≤
        (if p * q ∣ n then (1 : ℝ) else 0) +
        (1 / (q : ℝ) ^ 2) * (if p ∣ n then (1 : ℝ) else 0) +
        (1 / (p : ℝ) ^ 2) * (if q ∣ n then (1 : ℝ) else 0) +
        1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
    intro n _
    have h1 := hle_sq p hp n
    have h2 := hle_sq q hq n
    have hmul := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have hexp : ((if p ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ) ^ 2) *
        ((if q ∣ n then (1 : ℝ) else 0) + 1 / (q : ℝ) ^ 2) =
        (if p * q ∣ n then (1 : ℝ) else 0) +
        (1 / (q : ℝ) ^ 2) * (if p ∣ n then (1 : ℝ) else 0) +
        (1 / (p : ℝ) ^ 2) * (if q ∣ n then (1 : ℝ) else 0) +
        1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
      rw [← hprod_ind n]; ring
    linarith
  calc ∑ n ∈ Ioc 0 ⌊X⌋₊, (centeredInd p n) ^ 2 * (centeredInd q n) ^ 2
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, ((if p * q ∣ n then (1 : ℝ) else 0) +
          (1 / (q : ℝ) ^ 2) * (if p ∣ n then (1 : ℝ) else 0) +
          (1 / (p : ℝ) ^ 2) * (if q ∣ n then (1 : ℝ) else 0) +
          1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) := sum_le_sum hterm
    _ = (((Ioc 0 ⌊X⌋₊).filter (fun n => p * q ∣ n)).card : ℝ) +
        (1 / (q : ℝ) ^ 2) * (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n)).card : ℝ) +
        (1 / (p : ℝ) ^ 2) * (((Ioc 0 ⌊X⌋₊).filter (fun n => q ∣ n)).card : ℝ) +
        (⌊X⌋₊ : ℝ) * (1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
          mul_one, Nat.card_Ioc, Nat.sub_zero]
    _ ≤ X / ((p * q : ℕ) : ℝ) + (1 / (q : ℝ) ^ 2) * (X / (p : ℝ)) +
        (1 / (p : ℝ) ^ 2) * (X / (q : ℝ)) + X * (1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) := by
        have h1 := (card_multiples_bounds hX (Nat.mul_pos hp.pos hq.pos)).2
        have h2 := (card_multiples_bounds hX hp.pos).2
        have h3 := (card_multiples_bounds hX hq.pos).2
        have h4 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
        gcongr
    _ ≤ 4 * X / ((p : ℝ) * (q : ℝ)) := by
        rw [Nat.cast_mul]
        have hA : (1 / (q : ℝ) ^ 2) * (X / (p : ℝ)) ≤ X / ((p : ℝ) * (q : ℝ)) := by
          rw [show (1 / (q : ℝ) ^ 2) * (X / (p : ℝ)) = X / ((p : ℝ) * (q : ℝ) * (q : ℝ)) by ring]
          exact div_le_div_of_nonneg_left hX (by positivity)
            (by calc (p : ℝ) * q = (p : ℝ) * q * 1 := (mul_one _).symm
              _ ≤ (p : ℝ) * q * q := by gcongr)
        have hB : (1 / (p : ℝ) ^ 2) * (X / (q : ℝ)) ≤ X / ((p : ℝ) * (q : ℝ)) := by
          rw [show (1 / (p : ℝ) ^ 2) * (X / (q : ℝ)) = X / ((p : ℝ) * (q : ℝ) * (p : ℝ)) by ring]
          exact div_le_div_of_nonneg_left hX (by positivity)
            (by calc (p : ℝ) * q = (p : ℝ) * q * 1 := (mul_one _).symm
              _ ≤ (p : ℝ) * q * p := by gcongr)
        have hC : X * (1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) ≤ X / ((p : ℝ) * (q : ℝ)) := by
          rw [show X * (1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) = X / ((p : ℝ) * (q : ℝ) * ((p : ℝ) * (q : ℝ))) by ring]
          exact div_le_div_of_nonneg_left hX (by positivity)
            (by calc (p : ℝ) * q = (p : ℝ) * q * 1 := (mul_one _).symm
              _ ≤ (p : ℝ) * q * ((p : ℝ) * q) := by
                  have h1pq : (1 : ℝ) ≤ (p : ℝ) * q := one_le_mul_of_one_le_of_one_le hp1 hq1
                  gcongr)
        have h4eq : X / ((p : ℝ) * (q : ℝ)) + X / ((p : ℝ) * (q : ℝ)) +
            X / ((p : ℝ) * (q : ℝ)) + X / ((p : ℝ) * (q : ℝ)) = 4 * X / ((p : ℝ) * (q : ℝ)) := by ring
        linarith

/-- For any 4 primes `p₁, p₂, p₃, p₄ ≤ X`:
either all 4 are equal (bounded by `5 X / p₁`),
or they form 2 distinct pairs (bounded by `4 X / (p * q)`),
or some prime occurs with multiplicity 1 (bounded by `81`). -/
lemma four_centeredInd_sum_bound {X : ℝ} (hX : 2 ≤ X) {p₁ p₂ p₃ p₄ : ℕ}
    (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime) (h4 : p₄.Prime)
    (hle1 : (p₁ : ℝ) ≤ X) :
    |∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p₁ n * centeredInd p₂ n * centeredInd p₃ n * centeredInd p₄ n| ≤
      (if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) +
      (if p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃ then 4 * X / ((p₁ : ℝ) * (p₃ : ℝ)) else 0) +
      (if p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) +
      (if p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) + 81 := by
  have hXpos : 0 < X := by linarith
  by_cases hall : p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄
  · obtain ⟨rfl, rfl, rfl⟩ := hall
    have hnn : 0 ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊,
        centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n :=
      sum_nonneg fun n _ => by
        have : centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n =
            ((centeredInd p₁ n) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
    rw [abs_of_nonneg hnn]
    have hpow4 : ∑ n ∈ Ioc 0 ⌊X⌋₊,
        centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n ≤
        ∑ n ∈ Ioc 0 ⌊X⌋₊, (centeredInd p₁ n) ^ 2 := by
      apply sum_le_sum; intro n _
      have habs : |centeredInd p₁ n| ≤ 1 := by
        have hp1 : (1 : ℝ) ≤ p₁ := by exact_mod_cast h1.one_le
        have hinv : 1 / (p₁ : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
        dsimp [centeredInd]
        by_cases hd : p₁ ∣ n <;> simp only [hd, ite_true, ite_false, abs_le]
        · constructor <;> linarith [show (0 : ℝ) ≤ 1 / (p₁ : ℝ) by positivity]
        · constructor <;> linarith [show (0 : ℝ) ≤ 1 / (p₁ : ℝ) by positivity]
      have hsq1 : (centeredInd p₁ n) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
      have heq : centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n * centeredInd p₁ n =
          (centeredInd p₁ n) ^ 2 * (centeredInd p₁ n) ^ 2 := by ring
      rw [heq]
      nlinarith [sq_nonneg (centeredInd p₁ n)]
    have hb := sum_sq_centeredInd_le hXpos.le h1
    have hp1_pos : (0 : ℝ) < p₁ := by exact_mod_cast h1.pos
    have h2le : 2 ≤ 4 * X / (p₁ : ℝ) := by rw [le_div_iff₀ hp1_pos]; linarith
    have h5 : X / (p₁ : ℝ) + 4 * X / (p₁ : ℝ) = 5 * X / (p₁ : ℝ) := by ring
    simp only [true_and, ite_true, ne_eq, not_true_eq_false, and_false, ite_false, add_zero]
    linarith
  · by_cases hA : p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃
    · obtain ⟨rfl, rfl, hne⟩ := hA
      have heq : ∀ n : ℕ, centeredInd p₁ n * centeredInd p₁ n * centeredInd p₃ n * centeredInd p₃ n =
          (centeredInd p₁ n) ^ 2 * (centeredInd p₃ n) ^ 2 := fun n => by ring
      simp_rw [heq]
      rw [abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hb := sum_sq_mul_sq_centeredInd_le hXpos.le h1 h3 hne
      simp only [hne, ne_eq, not_false_eq_true, and_self, ite_true, false_and, and_false,
        ite_false, add_zero, zero_add]
      linarith
    · by_cases hB : p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂
      · obtain ⟨rfl, rfl, hne⟩ := hB
        have heq : ∀ n : ℕ, centeredInd p₁ n * centeredInd p₂ n * centeredInd p₁ n * centeredInd p₂ n =
            (centeredInd p₁ n) ^ 2 * (centeredInd p₂ n) ^ 2 := fun n => by ring
        simp_rw [heq]
        rw [abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hb := sum_sq_mul_sq_centeredInd_le hXpos.le h1 h2 hne
        simp only [hne, ne_eq, not_false_eq_true, and_self, ite_true, false_and,
          ite_false, add_zero, zero_add]
        linarith
      · by_cases hC : p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂
        · obtain ⟨rfl, rfl, hne⟩ := hC
          have heq : ∀ n : ℕ, centeredInd p₁ n * centeredInd p₂ n * centeredInd p₂ n * centeredInd p₁ n =
              (centeredInd p₁ n) ^ 2 * (centeredInd p₂ n) ^ 2 := fun n => by ring
          simp_rw [heq]
          rw [abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          have hb := sum_sq_mul_sq_centeredInd_le hXpos.le h1 h2 hne
          simp only [hne, ne_eq, not_false_eq_true, and_self, ite_true, false_and,
            ite_false, add_zero, zero_add]
          linarith
        · -- Otherwise, at least one of `{p₁, p₂, p₃, p₄}` occurs with multiplicity 1!
          let S : Finset ℕ := {p₁, p₂, p₃, p₄}
          let m : ℕ → ℕ := fun r =>
            (if r = p₁ then 1 else 0) + (if r = p₂ then 1 else 0) +
            (if r = p₃ then 1 else 0) + (if r = p₄ then 1 else 0)
          have hSprime : ∀ r ∈ S, r.Prime := by
            intro r hr
            simp only [S, mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> assumption
          have hScard : S.card ≤ 4 := by
            dsimp only [S]
            calc ({p₁, p₂, p₃, p₄} : Finset ℕ).card ≤ ({p₂, p₃, p₄} : Finset ℕ).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ ({p₃, p₄} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ ≤ ({p₄} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ = 4 := by simp
          have hsingle : ∃ r₀ ∈ S, m r₀ = 1 := by
            by_cases h12 : p₁ = p₂
            · by_cases h13 : p₁ = p₃
              · by_cases h14 : p₁ = p₄
                · exfalso; exact hall ⟨h12, h12.symm.trans h13, h13.symm.trans h14⟩
                · refine ⟨p₄, by simp [S], ?_⟩
                  dsimp [m]; simp [Ne.symm h14, show p₄ ≠ p₂ by omega, show p₄ ≠ p₃ by omega]
              · by_cases h34 : p₃ = p₄
                · exfalso; exact hA ⟨h12, h34, h13⟩
                · refine ⟨p₃, by simp [S], ?_⟩
                  dsimp [m]; simp [Ne.symm h13, show p₃ ≠ p₂ by omega, h34]
            · by_cases h13 : p₁ = p₃
              · by_cases h24 : p₂ = p₄
                · exfalso; exact hB ⟨h13, h24, h12⟩
                · refine ⟨p₂, by simp [S], ?_⟩
                  dsimp [m]; simp [Ne.symm h12, show p₂ ≠ p₃ by omega, h24]
              · by_cases h14 : p₁ = p₄
                · by_cases h23 : p₂ = p₃
                  · exfalso; exact hC ⟨h14, h23, h12⟩
                  · refine ⟨p₂, by simp [S], ?_⟩
                    dsimp [m]; simp [Ne.symm h12, h23, show p₂ ≠ p₄ by omega]
                · refine ⟨p₁, by simp [S], ?_⟩
                  dsimp [m]; simp [h12, h13, h14]
          have hprod_eq : ∀ n : ℕ,
              centeredInd p₁ n * centeredInd p₂ n * centeredInd p₃ n * centeredInd p₄ n =
              ∏ r ∈ S, (centeredInd r n) ^ (m r) := by
            intro n
            have hsingle_factor : ∀ a : ℕ, a ∈ S →
                (centeredInd a n) = ∏ r ∈ S, (centeredInd r n) ^ (if r = a then 1 else 0) := by
              intro a ha
              rw [Finset.prod_eq_single a]
              · simp
              · intro b _ hba; simp [hba]
              · intro hna; exact absurd ha hna
            have h1' := hsingle_factor p₁ (by simp [S])
            have h2' := hsingle_factor p₂ (by simp [S])
            have h3' := hsingle_factor p₃ (by simp [S])
            have h4' := hsingle_factor p₄ (by simp [S])
            conv_lhs => rw [h1', h2', h3', h4']
            simp only [← Finset.prod_mul_distrib, ← pow_add, m]
          simp_rw [hprod_eq]
          have hb := (abs_sum_prod_pow_centeredInd_le hXpos.le S hSprime m hsingle).trans
            ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hScard).trans_eq (by norm_num : (3 : ℝ) ^ 4 = 81))
          have hnn1 : 0 ≤ (if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) := by
            split_ifs; exact le_rfl
          have hnn2 : 0 ≤ (if p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃ then 4 * X / ((p₁ : ℝ) * (p₃ : ℝ)) else 0) := by
            split_ifs; exact le_rfl
          have hnn3 : 0 ≤ (if p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) := by
            split_ifs; exact le_rfl
          have hnn4 : 0 ≤ (if p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) := by
            split_ifs; exact le_rfl
          linarith

/-- Fourth-moment inequality for strongly additive functions (Elliott 1980 for strongly additive):
`initialMean (fun n => (z n - primeCenter z X) ^ 4) X ≤ C * ((primeMoment z X 2) ^ 2 + primeMoment z X 4)`
with an explicit absolute constant `C = 1000000` for all `X ≥ 2`. -/
theorem fourth_moment_stronglyAdditive (z : ℕ → ℝ) (hz : IsStronglyAdditive z)
    {X : ℝ} (hX : 2 ≤ X) :
    initialMean (fun n => (z n - primeCenter z X) ^ 4) X ≤
      1000000 * ((primeMoment z X 2) ^ 2 + primeMoment z X 4) := by
  have hXpos : 0 < X := by linarith
  let P := Nat.primesLE ⌊X⌋₊
  let P1 := P.filter (fun p : ℕ => (p : ℝ) ≤ X ^ ((1 : ℝ) / 4))
  let P2 := P.filter (fun p : ℕ => X ^ ((1 : ℝ) / 4) < (p : ℝ))
  have hPdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    linarith [(mem_filter.1 hp1).2, (mem_filter.1 hp2).2]
  have hPunion : P = P1 ∪ P2 := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    exact ⟨fun hp => (le_or_gt (p : ℝ) (X ^ ((1 : ℝ) / 4))).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩),
      fun h => h.elim And.left And.left⟩
  let g1 : ℕ → ℝ := fun n => ∑ p ∈ P1, z p * centeredInd p n
  let g2 : ℕ → ℝ := fun n => ∑ p ∈ P2, z p * centeredInd p n
  have hdecomp : ∀ n ∈ Ioc 0 ⌊X⌋₊, z n - primeCenter z X = g1 n + g2 n := by
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnX : n ≤ ⌊X⌋₊ := (mem_Ioc.1 hn).2
    have hzn : z n = ∑ p ∈ P, if p ∣ n then z p else 0 := by
      rw [hz n hn0, ← sum_filter]
      congr 1
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, P, Nat.mem_primesLE]
      exact ⟨fun ⟨hp, hd, _⟩ => ⟨⟨(Nat.le_of_dvd hn0 hd).trans hnX, hp⟩, hd⟩,
        fun ⟨⟨_, hp⟩, hd⟩ => ⟨hp, hd, hn0.ne'⟩⟩
    have hsub : z n - primeCenter z X = ∑ p ∈ P, z p * centeredInd p n := by
      rw [hzn, primeCenter, ← sum_sub_distrib]
      apply sum_congr rfl; intro p _; simp only [centeredInd]; split_ifs <;> ring
    rw [hsub, hPunion, sum_union hPdisj]
  -- Part 1: small primes `P1` (`p ≤ X^(1/4)`)
  have hsumP1 : ∑ p ∈ P1, (p : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
    have hcard : (P1.card : ℝ) ≤ X ^ ((1 : ℝ) / 4) := by
      have hsub : P1 ⊆ Ioc 0 ⌊X ^ ((1 : ℝ) / 4)⌋₊ := by
        intro p hp
        exact mem_Ioc.2 ⟨(Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos,
          (Nat.le_floor_iff (by positivity)).2 (mem_filter.1 hp).2⟩
      calc (P1.card : ℝ) ≤ ((Ioc 0 ⌊X ^ ((1 : ℝ) / 4)⌋₊).card : ℝ) := by
            exact_mod_cast card_le_card hsub
        _ = (⌊X ^ ((1 : ℝ) / 4)⌋₊ : ℝ) := by simp
        _ ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    calc ∑ p ∈ P1, (p : ℝ) ≤ ∑ _p ∈ P1, X ^ ((1 : ℝ) / 4) :=
          sum_le_sum fun p hp => (mem_filter.1 hp).2
      _ = (P1.card : ℝ) * X ^ ((1 : ℝ) / 4) := by simp
      _ ≤ X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by gcongr
      _ = X ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; norm_num
  have hP1_pow4 : (∑ p ∈ P1, |z p|) ^ 4 ≤ X * (primeMoment z X 2) ^ 2 := by
    have hcs := sq_sum_abs_le_primeMoment_mul_sum_id P1 z
      (fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos)
    have hpm1 : ∑ p ∈ P1, z p ^ 2 / (p : ℝ) ≤ primeMoment z X 2 := by
      have h1 : ∑ p ∈ P1, z p ^ 2 / (p : ℝ) = ∑ p ∈ P1, |z p| ^ 2 / (p : ℝ) := by
        apply sum_congr rfl; intro p _; rw [sq_abs]
      rw [h1]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
    have hsq : (∑ p ∈ P1, |z p|) ^ 2 ≤ primeMoment z X 2 * X ^ ((1 : ℝ) / 2) :=
      hcs.trans (mul_le_mul hpm1 hsumP1 (sum_nonneg fun _ _ => by positivity)
        (sum_nonneg fun _ _ => by positivity))
    calc (∑ p ∈ P1, |z p|) ^ 4 = ((∑ p ∈ P1, |z p|) ^ 2) ^ 2 := by ring
      _ ≤ (primeMoment z X 2 * X ^ ((1 : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = (X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) * (primeMoment z X 2) ^ 2 := by ring
      _ = X * (primeMoment z X 2) ^ 2 := by rw [← Real.rpow_add hXpos]; norm_num
  have hg1 : ∑ n ∈ Ioc 0 ⌊X⌋₊, g1 n ^ 4 ≤
      100 * X * ((primeMoment z X 2) ^ 2 + primeMoment z X 4) := by
    have hexp : ∑ n ∈ Ioc 0 ⌊X⌋₊, g1 n ^ 4 =
        ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
          (z p₁ * z p₂ * z p₃ * z p₄) *
          ∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p₁ n * centeredInd p₂ n * centeredInd p₃ n * centeredInd p₄ n := by
      have h4 : ∀ n : ℕ, g1 n ^ 4 =
          ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
            (z p₁ * z p₂ * z p₃ * z p₄) *
            (centeredInd p₁ n * centeredInd p₂ n * centeredInd p₃ n * centeredInd p₄ n) := by
        intro n
        dsimp only [g1]
        rw [show (∑ p ∈ P1, z p * centeredInd p n) ^ 4 =
          ((∑ p ∈ P1, z p * centeredInd p n) * (∑ p ∈ P1, z p * centeredInd p n)) *
          ((∑ p ∈ P1, z p * centeredInd p n) * (∑ p ∈ P1, z p * centeredInd p n)) by ring]
        simp only [sum_mul, mul_sum]
        apply sum_congr rfl; intro p₁ _
        apply sum_congr rfl; intro p₂ _
        apply sum_congr rfl; intro p₃ _
        apply sum_congr rfl; intro p₄ _; ring
      rw [sum_congr rfl fun n _ => h4 n]
      rw [sum_comm]; apply sum_congr rfl; intro p₁ _
      rw [sum_comm]; apply sum_congr rfl; intro p₂ _
      rw [sum_comm]; apply sum_congr rfl; intro p₃ _
      rw [sum_comm]; apply sum_congr rfl; intro p₄ _
      rw [mul_sum]
    rw [hexp]
    have hterm_le : ∀ p₁ ∈ P1, ∀ p₂ ∈ P1, ∀ p₃ ∈ P1, ∀ p₄ ∈ P1,
        (z p₁ * z p₂ * z p₃ * z p₄) *
          (∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p₁ n * centeredInd p₂ n * centeredInd p₃ n * centeredInd p₄ n) ≤
        |z p₁| * |z p₂| * |z p₃| * |z p₄| *
          ((if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) +
           (if p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃ then 4 * X / ((p₁ : ℝ) * (p₃ : ℝ)) else 0) +
           (if p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) +
           (if p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) + 81) := by
      intro p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄
      have hp1_le : (p₁ : ℝ) ≤ X :=
        (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hp₁).1).1 : (p₁ : ℝ) ≤ ⌊X⌋₊).trans
          (Nat.floor_le hXpos.le)
      have hb := four_centeredInd_sum_bound hX
        (Nat.prime_of_mem_primesLE (mem_filter.1 hp₁).1)
        (Nat.prime_of_mem_primesLE (mem_filter.1 hp₂).1)
        (Nat.prime_of_mem_primesLE (mem_filter.1 hp₃).1)
        (Nat.prime_of_mem_primesLE (mem_filter.1 hp₄).1) hp1_le
      calc (z p₁ * z p₂ * z p₃ * z p₄) * _
          ≤ |(z p₁ * z p₂ * z p₃ * z p₄) * _| := le_abs_self _
        _ = |z p₁| * |z p₂| * |z p₃| * |z p₄| * |_| := by
            simp only [abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    -- Bound each of the 5 summed contributions cleanly
    have hdiag4 : ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
        |z p₁| * |z p₂| * |z p₃| * |z p₄| *
          (if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) ≤
        5 * X * primeMoment z X 4 := by
      have heq1 : ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
          |z p₁| * |z p₂| * |z p₃| * |z p₄| *
            (if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) =
          5 * X * ∑ p₁ ∈ P1, |z p₁| ^ 4 / (p₁ : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl; intro p₁ hp₁
        rw [Finset.sum_eq_single p₁]
        · rw [Finset.sum_eq_single p₁]
          · rw [Finset.sum_eq_single p₁]
            · simp only [true_and, ite_true]; ring
            · intro p₄ _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hp₁ h
          · intro p₃ _ hne
            apply sum_eq_zero; intro p₄ _; simp [Ne.symm hne]
          · intro h; exact absurd hp₁ h
        · intro p₂ _ hne
          apply sum_eq_zero; intro p₃ _; apply sum_eq_zero; intro p₄ _; simp [Ne.symm hne]
        · intro h; exact absurd hp₁ h
      rw [heq1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
    have hpairA : ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
        |z p₁| * |z p₂| * |z p₃| * |z p₄| *
          (if p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃ then 4 * X / ((p₁ : ℝ) * (p₃ : ℝ)) else 0) ≤
        4 * X * (primeMoment z X 2) ^ 2 := by
      calc _ ≤ ∑ p₁ ∈ P1, ∑ p₃ ∈ P1,
            |z p₁| ^ 2 * |z p₃| ^ 2 * (4 * X / ((p₁ : ℝ) * (p₃ : ℝ))) := by
            apply sum_le_sum; intro p₁ hp₁
            rw [Finset.sum_eq_single p₁]
            · apply sum_le_sum; intro p₃ hp₃
              rw [Finset.sum_eq_single p₃]
              · split_ifs
                · apply le_of_eq; ring
                · rw [mul_zero]; positivity
              · intro p₄ _ hne; simp [Ne.symm hne]
              · intro h; exact absurd hp₃ h
            · intro p₂ _ hne
              apply sum_eq_zero; intro p₃ _; apply sum_eq_zero; intro p₄ _; simp [Ne.symm hne]
            · intro h; exact absurd hp₁ h
        _ = 4 * X * (∑ p ∈ P1, |z p| ^ 2 / (p : ℝ)) ^ 2 := by
            rw [sq, sum_mul_sum, mul_sum]
            apply sum_congr rfl; intro p₁ _
            rw [mul_sum]; apply sum_congr rfl; intro p₃ _; ring
        _ ≤ 4 * X * (primeMoment z X 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)) 2
    have hpairB : ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
        |z p₁| * |z p₂| * |z p₃| * |z p₄| *
          (if p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) ≤
        4 * X * (primeMoment z X 2) ^ 2 := by
      calc _ ≤ ∑ p₁ ∈ P1, ∑ p₂ ∈ P1,
            |z p₁| ^ 2 * |z p₂| ^ 2 * (4 * X / ((p₁ : ℝ) * (p₂ : ℝ))) := by
            apply sum_le_sum; intro p₁ hp₁
            apply sum_le_sum; intro p₂ hp₂
            rw [Finset.sum_eq_single p₁]
            · rw [Finset.sum_eq_single p₂]
              · split_ifs
                · apply le_of_eq; ring
                · rw [mul_zero]; positivity
              · intro p₄ _ hne; simp [Ne.symm hne]
              · intro h; exact absurd hp₂ h
            · intro p₃ _ hne; apply sum_eq_zero; intro p₄ _; simp [Ne.symm hne]
            · intro h; exact absurd hp₁ h
        _ = 4 * X * (∑ p ∈ P1, |z p| ^ 2 / (p : ℝ)) ^ 2 := by
            rw [sq, sum_mul_sum, mul_sum]
            apply sum_congr rfl; intro p₁ _
            rw [mul_sum]; apply sum_congr rfl; intro p₂ _; ring
        _ ≤ 4 * X * (primeMoment z X 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)) 2
    have hpairC : ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
        |z p₁| * |z p₂| * |z p₃| * |z p₄| *
          (if p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) ≤
        4 * X * (primeMoment z X 2) ^ 2 := by
      calc _ ≤ ∑ p₁ ∈ P1, ∑ p₂ ∈ P1,
            |z p₁| ^ 2 * |z p₂| ^ 2 * (4 * X / ((p₁ : ℝ) * (p₂ : ℝ))) := by
            apply sum_le_sum; intro p₁ hp₁
            apply sum_le_sum; intro p₂ hp₂
            rw [Finset.sum_eq_single p₂]
            · rw [Finset.sum_eq_single p₁]
              · split_ifs
                · apply le_of_eq; ring
                · rw [mul_zero]; positivity
              · intro p₄ _ hne; simp [Ne.symm hne]
              · intro h; exact absurd hp₁ h
            · intro p₃ _ hne; apply sum_eq_zero; intro p₄ _; simp [Ne.symm hne]
            · intro h; exact absurd hp₂ h
        _ = 4 * X * (∑ p ∈ P1, |z p| ^ 2 / (p : ℝ)) ^ 2 := by
            rw [sq, sum_mul_sum, mul_sum]
            apply sum_congr rfl; intro p₁ _
            rw [mul_sum]; apply sum_congr rfl; intro p₂ _; ring
        _ ≤ 4 * X * (primeMoment z X 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)) 2
    have herr81 : ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
        |z p₁| * |z p₂| * |z p₃| * |z p₄| * 81 ≤ 81 * X * (primeMoment z X 2) ^ 2 := by
      have heq : ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
          |z p₁| * |z p₂| * |z p₃| * |z p₄| * 81 = 81 * (∑ p ∈ P1, |z p|) ^ 4 := by
        rw [show (∑ p ∈ P1, |z p|) ^ 4 =
          ((∑ p ∈ P1, |z p|) * (∑ p ∈ P1, |z p|)) * ((∑ p ∈ P1, |z p|) * (∑ p ∈ P1, |z p|)) by ring]
        simp only [sum_mul, mul_sum]
        apply sum_congr rfl; intro p₁ _
        apply sum_congr rfl; intro p₂ _
        apply sum_congr rfl; intro p₃ _
        apply sum_congr rfl; intro p₄ _; ring
      rw [heq]
      linarith [hP1_pow4]
    calc ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
          (z p₁ * z p₂ * z p₃ * z p₄) *
          ∑ n ∈ Ioc 0 ⌊X⌋₊, centeredInd p₁ n * centeredInd p₂ n * centeredInd p₃ n * centeredInd p₄ n
        ≤ ∑ p₁ ∈ P1, ∑ p₂ ∈ P1, ∑ p₃ ∈ P1, ∑ p₄ ∈ P1,
            (|z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) +
             |z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃ then 4 * X / ((p₁ : ℝ) * (p₃ : ℝ)) else 0) +
             |z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) +
             |z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) +
             |z p₁| * |z p₂| * |z p₃| * |z p₄| * 81) := by
          apply sum_le_sum; intro p₁ hp₁
          apply sum_le_sum; intro p₂ hp₂
          apply sum_le_sum; intro p₃ hp₃
          apply sum_le_sum; intro p₄ hp₄
          have h := hterm_le p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄
          linarith [show |z p₁| * |z p₂| * |z p₃| * |z p₄| *
            ((if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) +
             (if p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃ then 4 * X / ((p₁ : ℝ) * (p₃ : ℝ)) else 0) +
             (if p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) +
             (if p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) + 81) =
            |z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄ then 5 * X / (p₁ : ℝ) else 0) +
            |z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃ then 4 * X / ((p₁ : ℝ) * (p₃ : ℝ)) else 0) +
            |z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) +
            |z p₁| * |z p₂| * |z p₃| * |z p₄| *
              (if p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂ then 4 * X / ((p₁ : ℝ) * (p₂ : ℝ)) else 0) +
            |z p₁| * |z p₂| * |z p₃| * |z p₄| * 81 by ring]
      _ ≤ 5 * X * primeMoment z X 4 + 4 * X * (primeMoment z X 2) ^ 2 +
          4 * X * (primeMoment z X 2) ^ 2 + 4 * X * (primeMoment z X 2) ^ 2 +
          81 * X * (primeMoment z X 2) ^ 2 := by
          simp only [sum_add_distrib]
          linarith only [hdiag4, hpairA, hpairB, hpairC, herr81]
      _ ≤ 100 * X * ((primeMoment z X 2) ^ 2 + primeMoment z X 4) := by
          have hpm4 : 0 ≤ primeMoment z X 4 := sum_nonneg fun _ _ => by positivity
          nlinarith [sq_nonneg (primeMoment z X 2)]
  -- Part 2: large primes `P2` (`p > X^(1/4)`): at most 3 prime factors per `n ≤ X`!
  have hg2 : ∑ n ∈ Ioc 0 ⌊X⌋₊, g2 n ^ 4 ≤
      50000 * X * ((primeMoment z X 2) ^ 2 + primeMoment z X 4) := by
    let μ2 : ℝ := ∑ p ∈ P2, z p / (p : ℝ)
    let S2 : ℕ → ℝ := fun n => ∑ p ∈ P2, if p ∣ n then z p else 0
    have hg2_eq : ∀ n : ℕ, g2 n = S2 n - μ2 := by
      intro n
      dsimp only [g2, S2, μ2, centeredInd]
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro p _; split_ifs <;> ring
    have hS2_pow4 : ∀ n ∈ Ioc 0 ⌊X⌋₊, S2 n ^ 4 ≤ 27 * ∑ p ∈ P2, if p ∣ n then z p ^ 4 else 0 := by
      intro n hn
      have hn0 : 0 < n := (mem_Ioc.1 hn).1
      have hnX : (n : ℝ) ≤ X := (by exact_mod_cast (mem_Ioc.1 hn).2 : (n : ℝ) ≤ ⌊X⌋₊).trans
        (Nat.floor_le hXpos.le)
      have hcard := card_large_primeFactors_lt (by linarith) hn0 hnX (by decide : 1 ≤ 4)
      have hfilt_sub : P2.filter (fun p => p ∣ n) ⊆
          n.primeFactors.filter (fun p : ℕ => X ^ ((1 : ℝ) / 4) < (p : ℝ)) := by
        intro p hp
        obtain ⟨hpP2, hdvd⟩ := mem_filter.1 hp
        obtain ⟨hpP, hpgt⟩ := mem_filter.1 hpP2
        exact mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primesLE hpP, hdvd, hn0.ne'⟩, hpgt⟩
      have hcard3 : (P2.filter (fun p => p ∣ n)).card ≤ 3 := by
        have := (card_le_card hfilt_sub).trans_lt (by simpa using hcard)
        omega
      set T := P2.filter (fun p => p ∣ n)
      dsimp only [S2]
      rw [← sum_filter, ← sum_filter]
      have hcs1 : (∑ p ∈ T, z p) ^ 2 ≤ (T.card : ℝ) * ∑ p ∈ T, z p ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) z
        simpa using h
      have hcs2 : (∑ p ∈ T, z p ^ 2) ^ 2 ≤ (T.card : ℝ) * ∑ p ∈ T, z p ^ 4 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun p => z p ^ 2)
        have h4 : ∑ p ∈ T, (z p ^ 2) ^ 2 = ∑ p ∈ T, z p ^ 4 :=
          sum_congr rfl fun p _ => by ring
        simpa [h4] using h
      have hT3 : (T.card : ℝ) ≤ 3 := by exact_mod_cast hcard3
      calc (∑ p ∈ T, z p) ^ 4 = ((∑ p ∈ T, z p) ^ 2) ^ 2 := by ring
        _ ≤ ((T.card : ℝ) * ∑ p ∈ T, z p ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (T.card : ℝ) ^ 2 * (∑ p ∈ T, z p ^ 2) ^ 2 := by ring
        _ ≤ (T.card : ℝ) ^ 2 * ((T.card : ℝ) * ∑ p ∈ T, z p ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (T.card : ℝ) ^ 3 * ∑ p ∈ T, z p ^ 4 := by ring
        _ ≤ 3 ^ 3 * ∑ p ∈ T, z p ^ 4 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hT3 3)
              (sum_nonneg fun _ _ => by positivity)
        _ = 27 * ∑ p ∈ T, z p ^ 4 := by norm_num
    have hsum_S2 : ∑ n ∈ Ioc 0 ⌊X⌋₊, S2 n ^ 4 ≤ 27 * X * primeMoment z X 4 := by
      calc ∑ n ∈ Ioc 0 ⌊X⌋₊, S2 n ^ 4
          ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, 27 * ∑ p ∈ P2, (if p ∣ n then z p ^ 4 else 0) :=
            sum_le_sum hS2_pow4
        _ = 27 * ∑ p ∈ P2, ∑ n ∈ Ioc 0 ⌊X⌋₊, (if p ∣ n then z p ^ 4 else 0) := by
            rw [← mul_sum, sum_comm]
        _ = 27 * ∑ p ∈ P2, (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n)).card : ℝ) * z p ^ 4 := by
            congr 1; apply sum_congr rfl; intro p _
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ 27 * ∑ p ∈ P2, (X / (p : ℝ)) * z p ^ 4 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply sum_le_sum; intro p hp
            exact mul_le_mul_of_nonneg_right
              (card_multiples_bounds hXpos.le (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos).2
              (by positivity)
        _ = 27 * X * ∑ p ∈ P2, |z p| ^ 4 / (p : ℝ) := by
            rw [mul_sum, mul_sum]; apply sum_congr rfl; intro p _
            have : |z p| ^ 4 = z p ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
            rw [this]; ring
        _ ≤ 27 * X * primeMoment z X 4 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
    have hμ2_sq : μ2 ^ 2 ≤ 67 * primeMoment z X 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P2
        (fun p => |z p| / √(p : ℝ)) (fun p => 1 / √(p : ℝ))
      have hlhs : |μ2| ≤ ∑ p ∈ P2, (|z p| / √(p : ℝ)) * (1 / √(p : ℝ)) := by
        calc |μ2| ≤ ∑ p ∈ P2, |z p / (p : ℝ)| := abs_sum_le_sum_abs _ _
          _ = ∑ p ∈ P2, (|z p| / √(p : ℝ)) * (1 / √(p : ℝ)) := by
              apply sum_congr rfl; intro p hp
              have hpos : (0 : ℝ) < p := by
                exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
              rw [abs_div, abs_of_pos hpos, mul_one_div, div_div, Real.mul_self_sqrt hpos.le]
      have hrhs1 : ∑ p ∈ P2, (|z p| / √(p : ℝ)) ^ 2 ≤ primeMoment z X 2 := by
        have h1 : ∑ p ∈ P2, (|z p| / √(p : ℝ)) ^ 2 = ∑ p ∈ P2, |z p| ^ 2 / (p : ℝ) := by
          apply sum_congr rfl; intro p hp
          have hpos : (0 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
          rw [div_pow, Real.sq_sqrt hpos.le]
        rw [h1]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun _ _ _ => by positivity)
      have hrhs2 : ∑ p ∈ P2, (1 / √(p : ℝ)) ^ 2 ≤ 67 := by
        have h1 : ∑ p ∈ P2, (1 / √(p : ℝ)) ^ 2 = ∑ p ∈ P2, (1 : ℝ) / p := by
          apply sum_congr rfl; intro p hp
          have hpos : (0 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
          rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
        rw [h1]
        have hlog4 : log 4 ≤ 2 := by
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            rw [show (4 : ℝ) = 2 * 2 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith
          calc log 4 ≤ log (Real.exp 2) := log_le_log (by norm_num) h4
            _ = 2 := Real.log_exp 2
        have hinv : ∑ p ∈ P2, (1 : ℝ) / p ≤ log 4 + 65 := by
          simpa only [P2, P, Nat.cast_ofNat] using sum_inv_primes_gt_rpow_le hX (k := 4) (by decide)
        linarith
      calc μ2 ^ 2 = |μ2| ^ 2 := (sq_abs μ2).symm
        _ ≤ (∑ p ∈ P2, (|z p| / √(p : ℝ)) * (1 / √(p : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hlhs 2
        _ ≤ (∑ p ∈ P2, (|z p| / √(p : ℝ)) ^ 2) * (∑ p ∈ P2, (1 / √(p : ℝ)) ^ 2) := hcs
        _ ≤ primeMoment z X 2 * 67 :=
            mul_le_mul hrhs1 hrhs2 (sum_nonneg fun _ _ => sq_nonneg _)
              (sum_nonneg fun _ _ => by positivity)
        _ = 67 * primeMoment z X 2 := mul_comm _ _
    have hμ2_4 : μ2 ^ 4 ≤ 4489 * (primeMoment z X 2) ^ 2 := by
      calc μ2 ^ 4 = (μ2 ^ 2) ^ 2 := by ring
        _ ≤ (67 * primeMoment z X 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hμ2_sq 2
        _ = 4489 * (primeMoment z X 2) ^ 2 := by ring
    have hpow4_add : ∀ a b : ℝ, (a - b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b => by
      have h1 : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
      have h2 : (a - b) ^ 4 ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := by
        rw [show (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    calc ∑ n ∈ Ioc 0 ⌊X⌋₊, g2 n ^ 4
        ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (8 * S2 n ^ 4 + 8 * μ2 ^ 4) := by
          apply sum_le_sum; intro n _; rw [hg2_eq n]; exact hpow4_add (S2 n) μ2
      _ = 8 * (∑ n ∈ Ioc 0 ⌊X⌋₊, S2 n ^ 4) + 8 * (⌊X⌋₊ : ℝ) * μ2 ^ 4 := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring
      _ ≤ 8 * (27 * X * primeMoment z X 4) + 8 * X * (4489 * (primeMoment z X 2) ^ 2) := by
          have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
          have hnn : 0 ≤ μ2 ^ 4 := by positivity
          nlinarith
      _ ≤ 50000 * X * ((primeMoment z X 2) ^ 2 + primeMoment z X 4) := by
          have hpm4 : 0 ≤ primeMoment z X 4 := sum_nonneg fun _ _ => by positivity
          nlinarith [sq_nonneg (primeMoment z X 2)]
  -- Combine `g1` and `g2` using `(a + b)^4 ≤ 8 a^4 + 8 b^4`
  have hpow4_sum : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b => by
    have h1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a + b) ^ 4 ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := by
      rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  unfold initialMean
  rw [div_le_iff₀ hXpos]
  calc ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - primeCenter z X) ^ 4
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (8 * g1 n ^ 4 + 8 * g2 n ^ 4) := by
        apply sum_le_sum; intro n hn; rw [hdecomp n hn]; exact hpow4_sum (g1 n) (g2 n)
    _ = 8 * (∑ n ∈ Ioc 0 ⌊X⌋₊, g1 n ^ 4) + 8 * (∑ n ∈ Ioc 0 ⌊X⌋₊, g2 n ^ 4) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 8 * (100 * X * ((primeMoment z X 2) ^ 2 + primeMoment z X 4)) +
        8 * (50000 * X * ((primeMoment z X 2) ^ 2 + primeMoment z X 4)) := by linarith
    _ ≤ 1000000 * ((primeMoment z X 2) ^ 2 + primeMoment z X 4) * X := by
        have hpm4 : 0 ≤ primeMoment z X 4 := sum_nonneg fun _ _ => by positivity
        nlinarith [sq_nonneg (primeMoment z X 2)]

end

end Erdos1122
