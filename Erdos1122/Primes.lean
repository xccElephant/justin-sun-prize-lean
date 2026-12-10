/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Statement
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Chebyshev and Mertens Prime-Sum Estimates

Builds explicit Chebyshev bounds, Mertens's first theorem (`∑_{p ≤ x} log p / p = log x + O(1)`),
Mertens's second theorem in interval form, the quadratic log-prime sum
`∑_{p ≤ x} (log p)^2 / p = (log x)^2 / 2 + O(log x)`, and the double prime sum bound
(Lemma 3.1).
-/

@[expose] public section

open Finset Filter Topology Real MeasureTheory
open ArithmeticFunction hiding log id
open scoped Nat.Prime Chebyshev

namespace Erdos1122

noncomputable section

private lemma exp_half_le_two : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp ((1 : ℝ) / 2) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [h2]
  exact inv_le_of_inv_le₀ (by positivity) (by simpa using h1)

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 := exp_half_le_two
  have h2 : Real.exp 1 = Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

lemma half_le_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  calc (1 : ℝ) / 2 = log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
    _ ≤ log 2 := log_le_log (Real.exp_pos _) exp_half_le_two

private lemma log_four_le_two : log 4 ≤ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc log 4 ≤ log (Real.exp 2) := log_le_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

/-- Explicit Chebyshev upper bound `π(⌊x⌋) ≤ 6 x / log x` for `x ≥ 2`. -/
theorem pi_le_six_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    (π ⌊x⌋₊ : ℝ) ≤ 6 * x / log x := by
  have hx1 : 1 < x := by linarith
  have hlog : 0 < log x := log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hlog_sqrt : log √x = log x / 2 := Real.log_sqrt (by linarith)
  have hlog_le_sqrt : log x ≤ 2 * √x := by
    have h1 : log √x ≤ √x := (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    linarith [hlog_sqrt]
  have hsqrt_le : √x ≤ 2 * x / log x := by
    rw [le_div_iff₀ hlog]
    calc √x * log x ≤ √x * (2 * √x) := by gcongr
      _ = 2 * (√x * √x) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt (by linarith)]
  have hfirst : log 4 * x / log √x ≤ 4 * x / log x := by
    rw [hlog_sqrt, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog.le
    nlinarith [log_four_le_two]
  have hsum : 4 * x / log x + 2 * x / log x = 6 * x / log x := by ring
  linarith [hpi, hfirst, hsqrt_le, hsum]

/-- Explicit Chebyshev lower bound `π(⌊x⌋) ≥ (log 2 / 2) * x / log x` for `x ≥ 4`. -/
theorem pi_ge_const_mul_div_log {x : ℝ} (hx : 4 ≤ x) :
    (log 2 / 2) * x / log x ≤ (π ⌊x⌋₊ : ℝ) := by
  have h4 : 4 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).2 hx
  have hge := Chebyshev.pi_ge_of_four_le h4
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have hfl_gt1 : (1 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hlog_fl : 0 < log (⌊x⌋₊ : ℝ) := log_pos hfl_gt1
  have hlog_x : 0 < log x := log_pos (by linarith)
  have hfl_ge : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have h1 := Nat.lt_floor_add_one x
    linarith
  have hlog_le : log (⌊x⌋₊ : ℝ) ≤ log x := log_le_log hfl_pos (Nat.floor_le (by linarith))
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  calc (log 2 / 2) * x / log x
      = (x / 2) * log 2 / log x := by ring
    _ ≤ (⌊x⌋₊ : ℝ) * log 2 / log x := by gcongr
    _ ≤ (⌊x⌋₊ : ℝ) * log 2 / log (⌊x⌋₊ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_fl hlog_le
    _ ≤ (π ⌊x⌋₊ : ℝ) := hge

/-- `∑ n ∈ Ioc 0 N, log n` is bounded below by `N * log N - N` for `N ≥ 1`. -/
lemma sum_log_Ioc_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * log N - N ≤ ∑ n ∈ Ioc 0 N, log n := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := hk
      have hstep := ih hk1
      rw [show Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) by
        ext m; simp only [mem_Ioc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      have hlog : log (k + 1 : ℝ) - log (k : ℝ) ≤ 1 / (k : ℝ) := by
        rw [← log_div (by positivity) (by positivity)]
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k + 1 : ℝ) / k by positivity)
        have hdiv : ((k + 1 : ℝ) / k) - 1 = 1 / (k : ℝ) := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have hmul : (k : ℝ) * (log (k + 1 : ℝ) - log (k : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ k by positivity)
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp at this
        linarith
      push_cast
      linarith

/-- `∑ n ∈ Ioc 0 N, log n ≤ N * log N` for `N ≥ 1`. -/
lemma sum_log_Ioc_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log n ≤ (N : ℝ) * log N := by
  calc ∑ n ∈ Ioc 0 N, log n
      ≤ ∑ _n ∈ Ioc 0 N, log N := by
        apply sum_le_sum
        intro n hn
        exact log_le_log (by exact_mod_cast (mem_Ioc.1 hn).1)
          (by exact_mod_cast (mem_Ioc.1 hn).2)
    _ = (N : ℝ) * log N := by simp

/-- Legendre-von Mangoldt identity:
`∑ n ∈ Ioc 0 N, log n = ∑ d ∈ Ioc 0 N, (N / d : ℕ) * Λ d`. -/
lemma sum_log_eq_sum_floor_mul_vonMangoldt (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log n = ∑ d ∈ Ioc 0 N, ((N / d : ℕ) : ℝ) * Λ d := by
  have h1 : ∀ n ∈ Ioc 0 N, log n = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [sum_congr rfl h1]
  have h2 : ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, Λ d =
      ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then Λ d else 0 := by
    apply sum_congr rfl
    intro n hn
    rw [← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnN : n ≤ N := (mem_Ioc.1 hn).2
    constructor
    · rintro ⟨hdn, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn0, (Nat.le_of_dvd hn0 hdn).trans hnN⟩, hdn⟩
    · rintro ⟨_, hdn⟩
      exact ⟨hdn, hn0.ne'⟩
  rw [h2, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have hd0 : 0 < d := (mem_Ioc.1 hd).1
  have hcard : ((Ioc 0 N).filter (fun n => d ∣ n)).card = N / d := by
    have heq : (Ioc 0 N).filter (fun n => d ∣ n) = (Ioc 0 (N / d)).image (fun k => d * k) := by
      ext n
      simp only [mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨hn0, hnN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_mul_pos_left hn0
        · exact (Nat.le_div_iff_mul_le hd0).2 (by linarith)
      · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd0 hk0, ?_⟩, dvd_mul_right d k⟩
        have := (Nat.le_div_iff_mul_le hd0).1 hkN
        linarith
    rw [heq, card_image_of_injective _ (mul_right_injective₀ hd0.ne'), Nat.card_Ioc, Nat.sub_zero]
  exact_mod_cast hcard

/-- Elementary telescoping bound `∑_{n=2}^N log n / (n * (n - 1)) ≤ 8`. -/
lemma sum_log_div_mul_pred_le (N : ℕ) :
    ∑ n ∈ Icc 2 N, log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ n ∈ Icc 2 N,
      log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        8 * (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsn1 : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
    have hlog_le : log (n : ℝ) ≤ 2 * √(n : ℝ) := by
      have h1 : log √(n : ℝ) ≤ √(n : ℝ) - 1 := Real.log_le_sub_one_of_pos hsn
      have h2 : log √(n : ℝ) = log (n : ℝ) / 2 := Real.log_sqrt hn_pos.le
      linarith
    have hdiff : 1 / √((n : ℝ) - 1) - 1 / √(n : ℝ) =
        1 / (√(n : ℝ) * √((n : ℝ) - 1) * (√(n : ℝ) + √((n : ℝ) - 1))) := by
      have hsq : (√(n : ℝ) - √((n : ℝ) - 1)) * (√(n : ℝ) + √((n : ℝ) - 1)) = 1 := by
        have h1 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
        have h2 : √((n : ℝ) - 1) * √((n : ℝ) - 1) = (n : ℝ) - 1 :=
          Real.mul_self_sqrt hn1_pos.le
        nlinarith
      have hsum_pos : 0 < √(n : ℝ) + √((n : ℝ) - 1) := by linarith
      field_simp
      linarith
    rw [hdiff]
    have hle1 : √((n : ℝ) - 1) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hsqn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
    have hsq1 : √((n : ℝ) - 1) * √((n : ℝ) - 1) = (n : ℝ) - 1 := Real.mul_self_sqrt hn1_pos.le
    have hden1 : √(n : ℝ) * √((n : ℝ) - 1) * (√(n : ℝ) + √((n : ℝ) - 1)) ≤
        2 * (n : ℝ) * √((n : ℝ) - 1) := by
      have h1 : √(n : ℝ) + √((n : ℝ) - 1) ≤ 2 * √(n : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hsn hsn1).le
      have h3 : √(n : ℝ) * √((n : ℝ) - 1) * (2 * √(n : ℝ)) = 2 * (n : ℝ) * √((n : ℝ) - 1) := by
        calc √(n : ℝ) * √((n : ℝ) - 1) * (2 * √(n : ℝ))
            = 2 * (√(n : ℝ) * √(n : ℝ)) * √((n : ℝ) - 1) := by ring
          _ = 2 * (n : ℝ) * √((n : ℝ) - 1) := by rw [hsqn]
      linarith
    have h4 : √(n : ℝ) ≤ 2 * √((n : ℝ) - 1) := by
      have hsq_le : (√(n : ℝ)) ^ 2 ≤ (2 * √((n : ℝ) - 1)) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le, mul_pow, Real.sq_sqrt hn1_pos.le]
        linarith
      nlinarith [sq_nonneg (2 * √((n : ℝ) - 1) - √(n : ℝ))]
    have hmain : log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 / ((n : ℝ) * √((n : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) (mul_pos hn_pos hsn1)]
      have hstepA : log (n : ℝ) * ((n : ℝ) * √((n : ℝ) - 1)) ≤
          (2 * √(n : ℝ)) * ((n : ℝ) * √((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hlog_le (mul_pos hn_pos hsn1).le
      have hstepB : (2 * √(n : ℝ)) * ((n : ℝ) * √((n : ℝ) - 1)) ≤
          (2 * (2 * √((n : ℝ) - 1))) * ((n : ℝ) * √((n : ℝ) - 1)) := by
        have : 0 ≤ (n : ℝ) * √((n : ℝ) - 1) := (mul_pos hn_pos hsn1).le
        nlinarith
      have hstepC : (2 * (2 * √((n : ℝ) - 1))) * ((n : ℝ) * √((n : ℝ) - 1)) =
          4 * ((n : ℝ) * ((n : ℝ) - 1)) := by
        calc (2 * (2 * √((n : ℝ) - 1))) * ((n : ℝ) * √((n : ℝ) - 1))
            = 4 * (n : ℝ) * (√((n : ℝ) - 1) * √((n : ℝ) - 1)) := by ring
          _ = 4 * ((n : ℝ) * ((n : ℝ) - 1)) := by rw [hsq1]; ring
      linarith
    have hstep2 : 4 / ((n : ℝ) * √((n : ℝ) - 1)) ≤
        8 * (1 / (√(n : ℝ) * √((n : ℝ) - 1) * (√(n : ℝ) + √((n : ℝ) - 1)))) := by
      have hposD : 0 < √(n : ℝ) * √((n : ℝ) - 1) * (√(n : ℝ) + √((n : ℝ) - 1)) :=
        mul_pos (mul_pos hsn hsn1) (by linarith)
      rw [mul_one_div, div_le_div_iff₀ (mul_pos hn_pos hsn1) hposD]
      linarith
    exact hmain.trans hstep2
  have htel : ∑ n ∈ Icc 2 N, (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)) ≤ 1 := by
    by_cases hN2 : N < 2
    · have : Icc 2 N = ∅ := Icc_eq_empty (by omega)
      simp [this]
    · push Not at hN2
      have hbij : ∑ n ∈ Icc 2 N, (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)) =
          ∑ k ∈ range (N - 1), (1 / √((k + 1 : ℕ) : ℝ) - 1 / √((k + 2 : ℕ) : ℝ)) := by
        refine sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
        · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
        · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
        · intro k hk; simp only [mem_range] at hk
          exact ⟨k + 2, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          simp only [mem_Icc] at hn
          have h1 : (((n - 2 + 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
            have : n - 2 + 1 = n - 1 := by omega
            rw [this, Nat.cast_sub (by omega), Nat.cast_one]
          have h2 : (((n - 2 + 2 : ℕ) : ℝ)) = (n : ℝ) := by
            have : n - 2 + 2 = n := by omega
            rw [this]
          rw [h1, h2]
      rw [hbij]
      have hsum := Finset.sum_range_sub' (fun k => (1 : ℝ) / √((k + 1 : ℕ) : ℝ)) (N - 1)
      have heq : ∑ k ∈ range (N - 1), (1 / √((k + 1 : ℕ) : ℝ) - 1 / √((k + 2 : ℕ) : ℝ)) =
          1 / √((0 + 1 : ℕ) : ℝ) - 1 / √(((N - 1) + 1 : ℕ) : ℝ) := by
        simpa [add_assoc] using hsum
      rw [heq]
      simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one]
      have hnn : (0 : ℝ) ≤ 1 / √(((N - 1) + 1 : ℕ) : ℝ) := by positivity
      linarith
  calc ∑ n ∈ Icc 2 N, log n / ((n : ℝ) * ((n : ℝ) - 1))
      ≤ ∑ n ∈ Icc 2 N, 8 * (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)) := sum_le_sum hterm
    _ = 8 * ∑ n ∈ Icc 2 N, (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)) := by rw [← mul_sum]
    _ ≤ 8 * 1 := by gcongr
    _ = 8 := mul_one 8

/-- Higher prime powers contribute at most `8` to `∑_{d ≤ N} Λ(d) / d`. -/
lemma sum_vonMangoldt_div_sub_primes_le (N : ℕ) :
    0 ≤ (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) - ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) ∧
    (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) - ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) ≤ 8 := by
  have hsub : Nat.primesLE N ⊆ Ioc 0 N := by
    intro p hp
    exact mem_Ioc.2 ⟨(Nat.prime_of_mem_primesLE hp).pos, (Nat.mem_primesLE.1 hp).1⟩
  have hsplit : ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) =
      (∑ p ∈ Nat.primesLE N, Λ p / (p : ℝ)) +
        ∑ d ∈ (Ioc 0 N) \ Nat.primesLE N, Λ d / (d : ℝ) := by
    rw [add_comm, sum_sdiff hsub]
  have hprime_eq : ∑ p ∈ Nat.primesLE N, Λ p / (p : ℝ) =
      ∑ p ∈ Nat.primesLE N, log p / (p : ℝ) := by
    apply sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
  rw [hsplit, hprime_eq, add_sub_cancel_left]
  refine ⟨sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity), ?_⟩
  let S : Finset (ℕ × ℕ) := (Nat.primesLE N) ×ˢ (Icc 2 (N + 2))
  have hcover : ∀ d ∈ (Ioc 0 N) \ Nat.primesLE N,
      Λ d / (d : ℝ) ≤ ∑ q ∈ S, if d = q.1 ^ q.2 then log q.1 / (q.1 ^ q.2 : ℝ) else 0 := by
    intro d hd
    by_cases hpp : IsPrimePow d
    · obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hp' : p.Prime := hp.nat_prime
      have hd_mem : p ^ k ∈ Ioc 0 N := (mem_sdiff.1 hd).1
      have hd_notp : p ^ k ∉ Nat.primesLE N := (mem_sdiff.1 hd).2
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        simp only [pow_one] at hd_mem hd_notp
        exact hd_notp (Nat.mem_primesLE.2 ⟨(mem_Ioc.1 hd_mem).2, hp'⟩)
      have hpN : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) (mem_Ioc.1 hd_mem).2
      have hkN : k ≤ N + 2 := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
        have := (mem_Ioc.1 hd_mem).2
        omega
      have hqmem : (p, k) ∈ S := mem_product.2 ⟨Nat.mem_primesLE.2 ⟨hpN, hp'⟩, mem_Icc.2 ⟨hk2, hkN⟩⟩
      have hval : Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) = log p / ((p : ℝ) ^ k) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp', Nat.cast_pow]
      rw [hval]
      refine le_trans ?_ (single_le_sum (f := fun q : ℕ × ℕ =>
        if p ^ k = q.1 ^ q.2 then log q.1 / (q.1 ^ q.2 : ℝ) else 0) ?_ hqmem)
      · simp
      · intro q _
        split_ifs
        · exact div_nonneg (log_natCast_nonneg q.1) (by positivity)
        · exact le_rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp, zero_div]
      refine sum_nonneg fun q _ => ?_
      split_ifs
      · exact div_nonneg (log_natCast_nonneg q.1) (by positivity)
      · exact le_rfl
  calc ∑ d ∈ (Ioc 0 N) \ Nat.primesLE N, Λ d / (d : ℝ)
      ≤ ∑ d ∈ (Ioc 0 N) \ Nat.primesLE N,
          ∑ q ∈ S, if d = q.1 ^ q.2 then log q.1 / (q.1 ^ q.2 : ℝ) else 0 :=
        sum_le_sum hcover
    _ = ∑ q ∈ S, ∑ d ∈ (Ioc 0 N) \ Nat.primesLE N,
          if d = q.1 ^ q.2 then log q.1 / (q.1 ^ q.2 : ℝ) else 0 := sum_comm
    _ ≤ ∑ q ∈ S, log q.1 / (q.1 ^ q.2 : ℝ) := by
        apply sum_le_sum
        intro q _
        rw [sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact div_nonneg (log_natCast_nonneg q.1) (by positivity)
    _ = ∑ p ∈ Nat.primesLE N, log p * ∑ k ∈ Icc 2 (N + 2), ((p : ℝ)⁻¹) ^ k := by
        dsimp only [S]
        rw [sum_product]
        apply sum_congr rfl
        intro p _
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [inv_pow, div_eq_mul_inv]
    _ ≤ ∑ p ∈ Nat.primesLE N, log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
        apply sum_le_sum
        intro p hp
        have hp' := Nat.prime_of_mem_primesLE hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have hgeom : ∑ k ∈ Icc 2 (N + 2), ((p : ℝ)⁻¹) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hshift : ∑ k ∈ Icc 2 (N + 2), ((p : ℝ)⁻¹) ^ k =
              ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ range (N + 1), ((p : ℝ)⁻¹) ^ j := by
            rw [mul_sum]
            refine sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
            · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
            · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Icc] at hk₁ hk₂; omega
            · intro j hj; simp only [mem_range] at hj
              exact ⟨j + 2, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; simp only [mem_Icc] at hk
              rw [← pow_add, show 2 + (k - 2) = k by omega]
          rw [hshift, geom_sum_eq (inv_lt_one_of_one_lt₀ (by linarith)).ne]
          have h1 : 0 < 1 - (p : ℝ)⁻¹ := by
            have := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)
            linarith
          have h2 : (((p : ℝ)⁻¹) ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
            have hneg : (((p : ℝ)⁻¹) ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
                (1 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) := by
              rw [show (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) by ring, div_neg, ← neg_div]
              congr 1; ring
            rw [hneg]
            apply div_le_div_of_nonneg_right _ h1.le
            have : 0 ≤ ((p : ℝ)⁻¹) ^ (N + 1) := by positivity
            linarith
          calc ((p : ℝ)⁻¹) ^ 2 * ((((p : ℝ)⁻¹) ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1))
              ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) := by gcongr
            _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                have hp0 : (p : ℝ) ≠ 0 := by linarith
                have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
                field_simp
        calc log p * ∑ k ∈ Icc 2 (N + 2), ((p : ℝ)⁻¹) ^ k
            ≤ log p * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left hgeom (log_natCast_nonneg p)
          _ = log p / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    _ ≤ ∑ n ∈ Icc 2 N, log n / ((n : ℝ) * ((n : ℝ) - 1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Icc.2 ⟨(Nat.prime_of_mem_primesLE hp).two_le, (Nat.mem_primesLE.1 hp).1⟩
        · intro n hn _
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
          exact div_nonneg (log_natCast_nonneg n) (by nlinarith)
    _ ≤ 8 := sum_log_div_mul_pred_le N

/-- Mertens's first theorem with explicit constant:
`|∑_{p ≤ x} log p / p - log x| ≤ 16` for all `x ≥ 2`. -/
theorem mertens_first {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / (p : ℝ) - log x| ≤ 16 := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := (Nat.le_floor_iff (by linarith)).2 hx
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpsi : ψ (N : ℝ) ≤ 6 * (N : ℝ) := by
    have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
    nlinarith [log_four_le_two]
  have hpsi_eq : ∑ d ∈ Ioc 0 N, Λ d = ψ (N : ℝ) := by
    simp [Chebyshev.psi, Nat.floor_natCast]
  have hdiff_floor :
      0 ≤ (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) - ∑ n ∈ Ioc 0 N, log n ∧
      (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) - ∑ n ∈ Ioc 0 N, log n ≤ ψ (N : ℝ) := by
    rw [sum_log_eq_sum_floor_mul_vonMangoldt N, mul_sum, ← sum_sub_distrib, ← hpsi_eq]
    constructor
    · apply sum_nonneg
      intro d hd
      have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hmul : ((N / d : ℕ) : ℝ) * Λ d ≤ (N : ℝ) * (Λ d / (d : ℝ)) := by
        rw [show (N : ℝ) * (Λ d / (d : ℝ)) = ((N : ℝ) / (d : ℝ)) * Λ d by ring]
        exact mul_le_mul_of_nonneg_right hle ArithmeticFunction.vonMangoldt_nonneg
      linarith
    · apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Ioc.1 hd).1
      have hlt : (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
        have hrem : N < (N / d + 1) * d := by
          have := Nat.div_add_mod N d
          have := Nat.mod_lt N hd0
          nlinarith
        have hremR : (N : ℝ) < ((N / d : ℕ) + 1 : ℝ) * (d : ℝ) := by exact_mod_cast hrem
        have hdiv : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 :=
          (div_lt_iff₀ (by exact_mod_cast hd0)).2 hremR
        linarith
      have hmul : ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ)) * Λ d ≤ 1 * Λ d :=
        mul_le_mul_of_nonneg_right hlt ArithmeticFunction.vonMangoldt_nonneg
      have heq : (N : ℝ) * (Λ d / (d : ℝ)) - ((N / d : ℕ) : ℝ) * Λ d =
          ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ)) * Λ d := by ring
      linarith
  have hlog_ge := sum_log_Ioc_ge N hN1
  have hlog_le := sum_log_Ioc_le N
  have hvm_lo : log N - 1 ≤ ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) := by
    have : (N : ℝ) * (log N - 1) ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) := by linarith
    exact le_of_mul_le_mul_left this hNr
  have hvm_hi : ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) ≤ log N + 6 := by
    have : (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) ≤ (N : ℝ) * (log N + 6) := by linarith
    exact le_of_mul_le_mul_left this hNr
  have hpp := sum_vonMangoldt_div_sub_primes_le N
  have hlog_xN : 0 ≤ log x - log N ∧ log x - log N ≤ 1 := by
    constructor
    · exact sub_nonneg.2 (log_le_log hNr (Nat.floor_le (by linarith)))
    · have hxlt : x ≤ 2 * (N : ℝ) := by
        have h1 := Nat.lt_floor_add_one x
        have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
        linarith
      have hlog2 : log 2 ≤ 1 := by
        calc log 2 ≤ log (Real.exp 1) := log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
          _ = 1 := Real.log_exp 1
      calc log x - log N ≤ log (2 * (N : ℝ)) - log N := by gcongr
        _ = log 2 := by rw [log_mul (by norm_num) hNr.ne']; ring
        _ ≤ 1 := hlog2
  rw [abs_le]
  constructor <;> linarith

/-- Mertens's second theorem (interval difference form):
`|∑_{a < p ≤ b} 1 / p - log (log b / log a)| ≤ 32 / log a` for `2 ≤ a ≤ b`. -/
theorem mertens_second_Ioc {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)), (1 : ℝ) / p -
      log (log b / log a)| ≤ 32 / log a := by
  let c : ℕ → ℝ := fun k => if k.Prime then log k / (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => (log t)⁻¹
  have hloga : 0 < log a := log_pos (by linarith)
  have hlogb : 0 < log b := log_pos (by linarith)
  have hnonzero : Set.Icc a b ⊆ {(0 : ℝ)}ᶜ := fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact (Real.differentiableAt_log (by linarith)).inv (log_pos ht1).ne'
  have hderiv : ∀ t ∈ Set.Icc a b, deriv f t = -(t * (log t) ^ 2)⁻¹ := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hlogt : log t ≠ 0 := (log_pos ht1).ne'
    have ht0 : t ≠ 0 := by linarith
    have hhd : HasDerivAt f (-(t⁻¹) / (log t) ^ 2) t :=
      (Real.hasDerivAt_log ht0).inv hlogt
    rw [hhd.deriv]
    field_simp
  have hf_cont : ContinuousOn (fun t : ℝ => -(t * (log t) ^ 2)⁻¹) (Set.Icc a b) := by
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono hnonzero).pow 2)
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact mul_ne_zero (by linarith) (pow_ne_zero 2 (log_pos ht1).ne')
  have hf_int : IntegrableOn (deriv f) (Set.Icc a b) := by
    have h1 : IntegrableOn (fun t : ℝ => -(t * (log t) ^ 2)⁻¹) (Set.Icc a b) :=
      hf_cont.integrableOn_Icc
    exact h1.congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab hf_diff hf_int
  have hsum_eq : ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k =
      ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)), (1 : ℝ) / p := by
    have hfilter : ((Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ))) =
        (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
      constructor
      · rintro ⟨⟨hpb, hp⟩, hap⟩
        exact ⟨⟨(Nat.floor_lt (by linarith)).2 hap, hpb⟩, hp⟩
      · rintro ⟨⟨hap, hpb⟩, hp⟩
        exact ⟨⟨hpb, hp⟩, (Nat.floor_lt (by linarith)).1 hap⟩
    rw [hfilter, sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hp : k.Prime
    · simp only [c, f, hp, ite_true]
      have hk1 : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
      have hlogk : log k ≠ 0 := (log_pos hk1).ne'
      field_simp
    · simp [c, hp]
  have hS : ∀ t : ℝ, 0 ≤ t → ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      ∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ) := by
    intro t _
    rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  rw [hsum_eq, hS b (by linarith), hS a (by linarith)] at habel
  have hint_log : ∫ t in Set.Ioc a b, (1 : ℝ) / (t * log t) = log (log b / log a) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hF : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u => log (log u)) ((1 : ℝ) / (t * log t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have h1 := Real.hasDerivAt_log (by linarith : t ≠ 0)
      have h2 := Real.hasDerivAt_log (log_pos ht1).ne'
      have h3 : HasDerivAt (fun u => log (log u)) ((log t)⁻¹ * t⁻¹) t := h2.comp t h1
      convert h3 using 1
      rw [one_div, mul_inv, mul_comm]
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * log t)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.mul (Real.continuousOn_log.mono hnonzero)
      · intro t ht
        exact mul_ne_zero (by linarith [ht.1]) (log_pos (by linarith [ht.1])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable,
      Real.log_div hlogb.ne' hloga.ne']
  have hint_inv : ∫ t in Set.Ioc a b, (1 : ℝ) / (t * (log t) ^ 2) = 1 / log a - 1 / log b := by
    rw [← intervalIntegral.integral_of_le hab]
    have hF : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u => -(log u)⁻¹) ((1 : ℝ) / (t * (log t) ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have h1 := ((Real.hasDerivAt_log (by linarith : t ≠ 0)).inv (log_pos ht1).ne').neg
      convert h1 using 1
      field_simp
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * (log t) ^ 2)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono hnonzero).pow 2)
      · intro t ht
        exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    simp only [one_div]
    ring
  let R : ℝ → ℝ := fun t => (∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)) - log t
  have hR_bound : ∀ t ∈ Set.Icc a b, |R t| ≤ 16 := fun t ht =>
    mertens_first (le_trans ha ht.1)
  have hint1 : IntegrableOn (fun t : ℝ => -((1 : ℝ) / (t * log t))) (Set.Ioc a b) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.mul (Real.continuousOn_log.mono hnonzero)
    · intro t ht; exact mul_ne_zero (by linarith [ht.1]) (log_pos (by linarith [ht.1])).ne'
  have hint2 : IntegrableOn (fun t : ℝ => R t / (t * (log t) ^ 2)) (Set.Ioc a b) := by
    have hsub1 := (integrableOn_mul_sum_Icc (m := 0) c (by linarith : 0 ≤ a) hf_int).mono_set
      Set.Ioc_subset_Icc_self
    refine (hint1.sub hsub1).congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only [Pi.sub_apply]
    have htcc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    rw [hderiv t htcc, hS t (by linarith [htcc.1])]
    have hR : ∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ) = log t + R t := by dsimp [R]; ring
    rw [hR]
    have ht1 : 1 < t := by linarith [htcc.1]
    have hlogt : log t ≠ 0 := (log_pos ht1).ne'
    have ht0 : t ≠ 0 := by linarith
    field_simp
    ring
  have hint_split :
      -∫ t in Set.Ioc a b, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
        log (log b / log a) + ∫ t in Set.Ioc a b, R t / (t * (log t) ^ 2) := by
    have hcongr : ∫ t in Set.Ioc a b, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
        ∫ t in Set.Ioc a b, (-((1 : ℝ) / (t * log t)) - R t / (t * (log t) ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have htcc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
      rw [hderiv t htcc, hS t (by linarith [htcc.1])]
      have hR : ∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ) = log t + R t := by dsimp [R]; ring
      rw [hR]
      have ht1 : 1 < t := by linarith [htcc.1]
      have hlogt : log t ≠ 0 := (log_pos ht1).ne'
      have ht0 : t ≠ 0 := by linarith
      field_simp
      ring
    rw [hcongr, integral_sub hint1 hint2, integral_neg, hint_log]
    ring
  have hmain : ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)), (1 : ℝ) / p -
      log (log b / log a) =
      R b / log b - R a / log a + ∫ t in Set.Ioc a b, R t / (t * (log t) ^ 2) := by
    rw [habel]
    have hRb : ∑ p ∈ Nat.primesLE ⌊b⌋₊, log p / (p : ℝ) = log b + R b := by dsimp [R]; ring
    have hRa : ∑ p ∈ Nat.primesLE ⌊a⌋₊, log p / (p : ℝ) = log a + R a := by dsimp [R]; ring
    have h1 : f b * (log b + R b) - f a * (log a + R a) = R b / log b - R a / log a := by
      dsimp [f]
      field_simp [hloga.ne', hlogb.ne']
      ring
    rw [hRb, hRa, h1]
    linarith [hint_split]
  rw [hmain]
  have hint_bound : |∫ t in Set.Ioc a b, R t / (t * (log t) ^ 2)| ≤
      16 * (1 / log a - 1 / log b) := by
    have hdom : IntegrableOn (fun t : ℝ => 16 * ((1 : ℝ) / (t * (log t) ^ 2))) (Set.Ioc a b) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono hnonzero).pow 2)
      · intro t ht
        exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne')
    calc |∫ t in Set.Ioc a b, R t / (t * (log t) ^ 2)|
        ≤ ∫ t in Set.Ioc a b, |R t / (t * (log t) ^ 2)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc a b, 16 * ((1 : ℝ) / (t * (log t) ^ 2)) := by
          refine setIntegral_mono_on hint2.abs hdom measurableSet_Ioc fun t ht => ?_
          have htcc := Set.Ioc_subset_Icc_self ht
          have hpos : 0 < t * (log t) ^ 2 := by
            have ht1 : 1 < t := by linarith [htcc.1]
            exact mul_pos (by linarith) (sq_pos_of_pos (log_pos ht1))
          rw [abs_div, abs_of_pos hpos, mul_one_div]
          exact div_le_div_of_nonneg_right (hR_bound t htcc) hpos.le
      _ = 16 * (1 / log a - 1 / log b) := by
          rw [integral_const_mul, hint_inv]
  have hRb_le : |R b / log b| ≤ 16 / log b := by
    rw [abs_div, abs_of_pos hlogb]
    exact div_le_div_of_nonneg_right (hR_bound b ⟨hab, le_rfl⟩) hlogb.le
  have hRa_le : |R a / log a| ≤ 16 / log a := by
    rw [abs_div, abs_of_pos hloga]
    exact div_le_div_of_nonneg_right (hR_bound a ⟨le_rfl, hab⟩) hloga.le
  calc |R b / log b - R a / log a + ∫ t in Set.Ioc a b, R t / (t * (log t) ^ 2)|
      ≤ |R b / log b - R a / log a| + |∫ t in Set.Ioc a b, R t / (t * (log t) ^ 2)| :=
        abs_add_le _ _
    _ ≤ (|R b / log b| + |R a / log a|) + 16 * (1 / log a - 1 / log b) := by
        linarith [abs_sub (R b / log b) (R a / log a), hint_bound]
    _ ≤ (16 / log b + 16 / log a) + 16 * (1 / log a - 1 / log b) := by linarith
    _ = 32 / log a := by ring

/-- Quadratic log-prime sum asymptotic:
`|∑_{p ≤ x} (log p)^2 / p - (log x)^2 / 2| ≤ 34 * log x` for `x ≥ 2`. -/
theorem sum_log_sq_div_prime_asymp {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (log p) ^ 2 / (p : ℝ) - (log x) ^ 2 / 2| ≤ 34 * log x := by
  let c : ℕ → ℝ := fun k => if k.Prime then log k / (k : ℝ) else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hlogx : 0 < log x := log_pos (by linarith)
  have hnonzero : Set.Icc (2 : ℝ) x ⊆ {(0 : ℝ)}ᶜ := fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ log t := fun t ht =>
    Real.differentiableAt_log (by linarith [ht.1])
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv log t = t⁻¹ := fun t ht =>
    (Real.hasDerivAt_log (by linarith [ht.1])).deriv
  have hf_int : IntegrableOn (deriv log) (Set.Icc (2 : ℝ) x) := by
    have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc (2 : ℝ) x) :=
      (continuousOn_id.inv₀ (fun t ht => by dsimp; linarith [ht.1])).integrableOn_Icc
    exact h1.congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hf_diff hf_int
  have hsum_eq : ∑ k ∈ Icc 0 ⌊x⌋₊, log k * c k =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (log p) ^ 2 / (p : ℝ) := by
    rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hp : k.Prime
    · simp only [c, hp, ite_true]; ring
    · simp [c, hp]
  have hS : ∀ t : ℝ, 0 ≤ t → ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      ∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ) := by
    intro t _; rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  rw [hsum_eq, hS x (by linarith)] at habel
  let R : ℝ → ℝ := fun t => (∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / (p : ℝ)) - log t
  have hR_bound : ∀ t ∈ Set.Icc (2 : ℝ) x, |R t| ≤ 16 := fun t ht => mertens_first ht.1
  have hint_log : ∫ t in Set.Ioc (2 : ℝ) x, log t / t = (log x) ^ 2 / 2 - (log 2) ^ 2 / 2 := by
    rw [← intervalIntegral.integral_of_le hx]
    have hF : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt (fun u => (log u) ^ 2 / 2) (log t / t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have h1 := ((Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).pow 2).div_const 2
      convert h1 using 1
      ring
    have hcont : ContinuousOn (fun t : ℝ => log t / t) (Set.uIcc (2 : ℝ) x) := by
      rw [Set.uIcc_of_le hx]
      exact (Real.continuousOn_log.mono hnonzero).div continuousOn_id (fun t ht => by dsimp; linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  have hint_inv : ∫ t in Set.Ioc (2 : ℝ) x, (1 : ℝ) / t = log x - log 2 := by
    rw [← intervalIntegral.integral_of_le hx]
    have hF : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt log ((1 : ℝ) / t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      simpa [one_div] using Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc (2 : ℝ) x) := by
      rw [Set.uIcc_of_le hx]
      exact continuousOn_const.div continuousOn_id (fun t ht => by dsimp; linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  have hint1 : IntegrableOn (fun t : ℝ => log t / t) (Set.Ioc (2 : ℝ) x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact (Real.continuousOn_log.mono hnonzero).div continuousOn_id (fun t ht => by dsimp; linarith [ht.1])
  have hintR : IntegrableOn (fun t : ℝ => R t / t) (Set.Ioc (2 : ℝ) x) := by
    have hsub1 := (integrableOn_mul_sum_Icc (m := 0) c (by norm_num : (0 : ℝ) ≤ 2) hf_int).mono_set
      Set.Ioc_subset_Icc_self
    refine (hsub1.sub hint1).congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only [Pi.sub_apply]
    have htcc := Set.Ioc_subset_Icc_self ht
    rw [hderiv t htcc, hS t (by linarith [htcc.1])]
    dsimp [R]
    field_simp [(show t ≠ 0 by linarith [htcc.1])]
  have hint_split : ∫ t in Set.Ioc (2 : ℝ) x, deriv log t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      ((log x) ^ 2 / 2 - (log 2) ^ 2 / 2) + ∫ t in Set.Ioc (2 : ℝ) x, R t / t := by
    rw [← hint_log, ← integral_add hint1 hintR]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have htcc := Set.Ioc_subset_Icc_self ht
    rw [hderiv t htcc, hS t (by linarith [htcc.1])]
    dsimp [R]
    field_simp [(show t ≠ 0 by linarith [htcc.1])]
    ring
  have hmain : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (log p) ^ 2 / (p : ℝ) - (log x) ^ 2 / 2 =
      log x * R x + (log 2) ^ 2 / 2 - ∫ t in Set.Ioc (2 : ℝ) x, R t / t := by
    rw [habel, hint_split]
    have hRx : ∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / (p : ℝ) = log x + R x := by dsimp [R]; ring
    rw [hRx]
    ring
  rw [hmain]
  have hint_bound : |∫ t in Set.Ioc (2 : ℝ) x, R t / t| ≤ 16 * (log x - log 2) := by
    have hdom : IntegrableOn (fun t : ℝ => 16 * ((1 : ℝ) / t)) (Set.Ioc (2 : ℝ) x) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht => by dsimp; linarith [ht.1]))
    calc |∫ t in Set.Ioc (2 : ℝ) x, R t / t|
        ≤ ∫ t in Set.Ioc (2 : ℝ) x, |R t / t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (2 : ℝ) x, 16 * ((1 : ℝ) / t) := by
          refine setIntegral_mono_on hintR.abs hdom measurableSet_Ioc fun t ht => ?_
          have htcc := Set.Ioc_subset_Icc_self ht
          have ht0 : 0 < t := by linarith [htcc.1]
          rw [abs_div, abs_of_pos ht0, mul_one_div]
          exact div_le_div_of_nonneg_right (hR_bound t htcc) ht0.le
      _ = 16 * (log x - log 2) := by rw [integral_const_mul, hint_inv]
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  have hlog2_le : log 2 ≤ log x := log_le_log (by norm_num) hx
  have hlog2_le1 : log 2 ≤ 1 := by
    calc log 2 ≤ log (Real.exp 1) := log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 := Real.log_exp 1
  calc |log x * R x + (log 2) ^ 2 / 2 - ∫ t in Set.Ioc (2 : ℝ) x, R t / t|
      ≤ |log x * R x + (log 2) ^ 2 / 2| + |∫ t in Set.Ioc (2 : ℝ) x, R t / t| :=
        abs_sub _ _
    _ ≤ |log x * R x| + |(log 2) ^ 2 / 2| + 16 * (log x - log 2) := by
        linarith [abs_add_le (log x * R x) ((log 2) ^ 2 / 2), hint_bound]
    _ = log x * |R x| + (log 2) ^ 2 / 2 + 16 * (log x - log 2) := by
        rw [abs_mul, abs_of_pos hlogx, abs_of_nonneg (show 0 ≤ (log 2) ^ 2 / 2 by positivity)]
    _ ≤ log x * 16 + log x + 16 * log x := by
        have h1 : log x * |R x| ≤ log x * 16 :=
          mul_le_mul_of_nonneg_left (hR_bound x ⟨hx, le_rfl⟩) hlogx.le
        have h2 : (log 2) ^ 2 / 2 ≤ log x := by nlinarith
        linarith
    _ ≤ 34 * log x := by linarith

set_option maxHeartbeats 800000 in
/-- Lemma 3.1 (double sum over primes): for `0 < M < 1/4`, `2 ≤ X`, `2 ≤ X ^ M`, and
`T ⊆ primesLE ⌊X⌋₊` with `∑_{p ∈ T} 1 / p ≤ M`,
`∑_{p ∈ T} (1 / p) * ∑_{X/p < q ≤ X} (1 / q) ≤ 100 * M * log (2 / M) + 3000 / (M * log X)`. -/
theorem prime_double_sum_bound {M X : ℝ} (hM0 : 0 < M) (hM1 : M < 1 / 4)
    (hX : 2 ≤ X) (hXM : 2 ≤ X ^ M) (T : Finset ℕ) (hTsub : T ⊆ Nat.primesLE ⌊X⌋₊)
    (hTmass : ∑ p ∈ T, (1 : ℝ) / p ≤ M) :
    ∑ p ∈ T, (1 / (p : ℝ)) *
      ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q ≤
      100 * M * log (2 / M) + 3000 / (M * log X) := by
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < log X := log_pos (by linarith)
  have hlog2_ge : (1 : ℝ) / 2 ≤ log 2 := half_le_log_two
  have hMlogX : log 2 ≤ M * log X := by
    calc log 2 ≤ log (X ^ M) := log_le_log (by norm_num) hXM
      _ = M * log X := by rw [Real.log_rpow hXpos]
  have hlogX_ge : 2 ≤ log X := by nlinarith
  have hX1M : 2 ≤ X ^ (1 - M) := by
    calc (2 : ℝ) ≤ X ^ M := hXM
      _ ≤ X ^ (1 - M) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hX1M_le : X ^ (1 - M) ≤ X := by
    calc X ^ (1 - M) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hXM_le : X ^ M ≤ X := by
    calc X ^ M ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hlog2M_gt1 : 1 ≤ log (2 / M) := by
    have h8 : Real.exp 1 ≤ 2 / M := by
      have : (8 : ℝ) < 2 / M := by rw [lt_div_iff₀ hM0]; linarith
      linarith [exp_one_le_four]
    calc (1 : ℝ) = log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ log (2 / M) := log_le_log (Real.exp_pos 1) h8
  have hinner_XM : ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X ^ M < (q : ℝ)), (1 : ℝ) / q ≤
      log (2 / M) + 32 / (M * log X) := by
    have hm := mertens_second_Ioc hXM hXM_le
    rw [abs_le] at hm
    have hlog_eq : log (log X / log (X ^ M)) = log (1 / M) := by
      rw [Real.log_rpow hXpos]
      congr 1
      field_simp [hM0.ne', hlogX.ne']
    have h12 : log (1 / M) ≤ log (2 / M) :=
      log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hM0.le)
    have hm' := hm.2
    rw [hlog_eq, Real.log_rpow hXpos] at hm'
    linarith [hm', h12]
  have houter_X1M : ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X ^ (1 - M) < (p : ℝ)), (1 : ℝ) / p ≤
      2 * M + 48 / log X := by
    have hm := mertens_second_Ioc hX1M hX1M_le
    rw [abs_le] at hm
    have h1Mpos : 0 < 1 - M := by linarith
    have hlog_eq : log (log X / log (X ^ (1 - M))) = log (1 / (1 - M)) := by
      rw [Real.log_rpow hXpos]
      congr 1
      field_simp [h1Mpos.ne', hlogX.ne']
    have hlog_le : log (1 / (1 - M)) ≤ 2 * M := by
      have h1 : log (1 / (1 - M)) ≤ 1 / (1 - M) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / (1 - M) - 1 = M / (1 - M) := by field_simp [h1Mpos.ne']; ring
      have h3 : M / (1 - M) ≤ 2 * M := by
        rw [div_le_iff₀ h1Mpos]
        nlinarith
      linarith
    have herr : 32 / log (X ^ (1 - M)) ≤ 48 / log X := by
      rw [Real.log_rpow hXpos, div_le_div_iff₀ (by positivity) hlogX]
      nlinarith
    have hm' := hm.2
    rw [hlog_eq] at hm'
    linarith [hm', hlog_le, herr]
  let T1 := T.filter (fun p : ℕ => (p : ℝ) ≤ X ^ (1 - M))
  let T2 := T.filter (fun p : ℕ => ¬ (p : ℝ) ≤ X ^ (1 - M))
  have hsplit : ∀ f : ℕ → ℝ, ∑ p ∈ T, f p = ∑ p ∈ T1, f p + ∑ p ∈ T2, f p := fun f =>
    (sum_filter_add_sum_filter_not T (fun p : ℕ => (p : ℝ) ≤ X ^ (1 - M)) f).symm
  rw [hsplit]
  have hpart1 : ∑ p ∈ T1, (1 / (p : ℝ)) *
      ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q ≤
      M * log (2 / M) + 32 / (M * log X) := by
    calc ∑ p ∈ T1, (1 / (p : ℝ)) *
          ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q
        ≤ ∑ p ∈ T1, (1 / (p : ℝ)) * (log (2 / M) + 32 / (M * log X)) := by
          apply sum_le_sum
          intro p hp
          have hp_le : (p : ℝ) ≤ X ^ (1 - M) := (mem_filter.1 hp).2
          have hp_pos : (0 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (hTsub (mem_filter.1 hp).1)).pos
          have hXp : X ^ M ≤ X / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            calc X ^ M * (p : ℝ) ≤ X ^ M * X ^ (1 - M) := by gcongr
              _ = X ^ (M + (1 - M)) := (Real.rpow_add hXpos _ _).symm
              _ = X := by norm_num
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hinner_XM
          intro q hq
          exact mem_filter.2 ⟨(mem_filter.1 hq).1, hXp.trans_lt (mem_filter.1 hq).2⟩
      _ = (∑ p ∈ T1, (1 : ℝ) / p) * (log (2 / M) + 32 / (M * log X)) := by rw [← sum_mul]
      _ ≤ M * (log (2 / M) + 32 / (M * log X)) := by
          have hT1mass : ∑ p ∈ T1, (1 : ℝ) / p ≤ M :=
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ T)
              (fun _ _ _ => by positivity)).trans hTmass
          exact mul_le_mul_of_nonneg_right hT1mass (by positivity)
      _ = M * log (2 / M) + 32 / log X := by field_simp [hM0.ne']
      _ ≤ M * log (2 / M) + 32 / (M * log X) := by
          gcongr
          nlinarith
  let P2 := (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X ^ (1 - M) < (p : ℝ))
  have hT2sub : T2 ⊆ P2 := by
    intro p hp
    exact mem_filter.2 ⟨hTsub (mem_filter.1 hp).1, lt_of_not_ge (mem_filter.1 hp).2⟩
  have hpart2_drop : ∑ p ∈ T2, (1 / (p : ℝ)) *
      ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q ≤
      ∑ p ∈ P2, (1 / (p : ℝ)) *
        ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q :=
    sum_le_sum_of_subset_of_nonneg hT2sub (fun _ _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => by positivity))
  have hsplit_q : ∀ p ∈ P2,
      ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q =
      (∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => X ^ M < (q : ℝ)),
        (1 : ℝ) / q) +
      (∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => ¬ X ^ M < (q : ℝ)),
        (1 : ℝ) / q) := fun p _ =>
    (sum_filter_add_sum_filter_not _ (fun q : ℕ => X ^ M < (q : ℝ)) _).symm
  have hP2_split : ∑ p ∈ P2, (1 / (p : ℝ)) *
      ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q =
      (∑ p ∈ P2, (1 / (p : ℝ)) *
        ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => X ^ M < (q : ℝ)),
          (1 : ℝ) / q) +
      (∑ p ∈ P2, (1 / (p : ℝ)) *
        ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => ¬ X ^ M < (q : ℝ)),
          (1 : ℝ) / q) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [hsplit_q p hp, mul_add]
  have hpart2a : ∑ p ∈ P2, (1 / (p : ℝ)) *
      ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => X ^ M < (q : ℝ)),
        (1 : ℝ) / q ≤
      2 * M * log (2 / M) + 1200 / (M * log X) := by
    have hle1 : ∑ p ∈ P2, (1 / (p : ℝ)) *
        ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => X ^ M < (q : ℝ)),
          (1 : ℝ) / q ≤
        (∑ p ∈ P2, (1 : ℝ) / p) * (log (2 / M) + 32 / (M * log X)) := by
      rw [sum_mul]
      apply sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hinner_XM
      intro q hq
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hq).1).1, (mem_filter.1 hq).2⟩
    have hprod : (∑ p ∈ P2, (1 : ℝ) / p) * (log (2 / M) + 32 / (M * log X)) ≤
        (2 * M + 48 / log X) * (log (2 / M) + 32 / (M * log X)) :=
      mul_le_mul_of_nonneg_right houter_X1M (by positivity)
    have hMlog_le2 : M * log (2 / M) ≤ 2 := by
      have h1 : log (2 / M) ≤ 2 / M := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hM0.le
      have h3 : M * (2 / M) = 2 := by field_simp [hM0.ne']
      linarith
    have hterm1 : (2 * M) * (32 / (M * log X)) = 64 / log X := by field_simp [hM0.ne']; ring
    have hterm2 : (48 / log X) * log (2 / M) ≤ 96 / (M * log X) := by
      rw [show (48 / log X) * log (2 / M) = (48 * (M * log (2 / M))) / (M * log X) by
        field_simp [hM0.ne', hlogX.ne']]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hterm3 : (48 / log X) * (32 / (M * log X)) ≤ 768 / (M * log X) := by
      rw [show (48 / log X) * (32 / (M * log X)) = (1536 / log X) / (M * log X) by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ hlogX]
      linarith
    have hterm4 : 64 / log X ≤ 64 / (M * log X) := by
      rw [div_le_div_iff₀ hlogX (by positivity)]
      nlinarith
    have hexp : (2 * M + 48 / log X) * (log (2 / M) + 32 / (M * log X)) =
        2 * M * log (2 / M) + (2 * M) * (32 / (M * log X)) +
        (48 / log X) * log (2 / M) + (48 / log X) * (32 / (M * log X)) := by ring
    have hsum_err : 64 / (M * log X) + 96 / (M * log X) + 768 / (M * log X) ≤
        1200 / (M * log X) := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hle1, hprod, hexp, hterm1, hterm2, hterm3, hterm4, hsum_err]
  let Q2 := (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ X ^ M)
  have hpart2b : ∑ p ∈ P2, (1 / (p : ℝ)) *
      ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => ¬ X ^ M < (q : ℝ)),
        (1 : ℝ) / q ≤
      92 * M * log (2 / M) + 1600 / (M * log X) := by
    have hswap : ∑ p ∈ P2, (1 / (p : ℝ)) *
        ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => ¬ X ^ M < (q : ℝ)),
          (1 : ℝ) / q ≤
        ∑ q ∈ Q2, (1 / (q : ℝ)) *
          ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X / (q : ℝ) < (p : ℝ)), (1 : ℝ) / p := by
      have h1 : ∀ p ∈ P2,
          (1 / (p : ℝ)) *
          ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => ¬ X ^ M < (q : ℝ)),
            (1 : ℝ) / q =
          ∑ q ∈ Q2, if X / (q : ℝ) < (p : ℝ) then (1 / (p : ℝ)) * (1 / (q : ℝ)) else 0 := by
        intro p hp
        have hp_pos : (0 : ℝ) < p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).pos
        rw [mul_sum, ← sum_filter]
        congr 1
        ext q
        simp only [Q2, mem_filter]
        constructor
        · rintro ⟨⟨hq_mem, hXpq⟩, hqle⟩
          have hq_pos : (0 : ℝ) < q := by
            exact_mod_cast (Nat.prime_of_mem_primesLE hq_mem).pos
          have hlt : X / (q : ℝ) < (p : ℝ) := (div_lt_iff₀ hq_pos).2 (by
            have := (div_lt_iff₀ hp_pos).1 hXpq; linarith)
          exact ⟨⟨hq_mem, le_of_not_gt hqle⟩, hlt⟩
        · rintro ⟨⟨hq_mem, hqle⟩, hXqp⟩
          have hq_pos : (0 : ℝ) < q := by
            exact_mod_cast (Nat.prime_of_mem_primesLE hq_mem).pos
          have hlt : X / (p : ℝ) < (q : ℝ) := (div_lt_iff₀ hp_pos).2 (by
            have := (div_lt_iff₀ hq_pos).1 hXqp; linarith)
          exact ⟨⟨hq_mem, hlt⟩, not_lt_of_ge hqle⟩
      rw [sum_congr rfl h1, sum_comm]
      apply sum_le_sum
      intro q _
      rw [← sum_filter, mul_sum]
      refine le_trans (le_of_eq (sum_congr rfl fun p _ => mul_comm _ _)) ?_
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hp).1).1, (mem_filter.1 hp).2⟩
      · intro _ _ _; positivity
    have hinner_q : ∀ q ∈ Q2,
        ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X / (q : ℝ) < (p : ℝ)), (1 : ℝ) / p ≤
        92 * log q / log X := by
      intro q hq
      have hq' := Nat.prime_of_mem_primesLE (mem_filter.1 hq).1
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq'.two_le
      have hq_pos : (0 : ℝ) < q := by linarith
      have hq_le : (q : ℝ) ≤ X ^ M := (mem_filter.1 hq).2
      have hXq_ge : 2 ≤ X / (q : ℝ) := by
        have h1 : X ^ (1 - M) ≤ X / (q : ℝ) := by
          rw [le_div_iff₀ hq_pos]
          calc X ^ (1 - M) * (q : ℝ) ≤ X ^ (1 - M) * X ^ M := by gcongr
            _ = X ^ ((1 - M) + M) := (Real.rpow_add hXpos _ _).symm
            _ = X := by norm_num
        linarith [hX1M]
      have hXq_le : X / (q : ℝ) ≤ X := div_le_self hXpos.le (by linarith)
      have hm := mertens_second_Ioc hXq_ge hXq_le
      rw [abs_le] at hm
      have hlogq_ge : 1 / 2 ≤ log q := hlog2_ge.trans (log_le_log (by norm_num) hq2)
      have hlogq_le : log q ≤ M * log X := by
        calc log q ≤ log (X ^ M) := log_le_log hq_pos hq_le
          _ = M * log X := by rw [Real.log_rpow hXpos]
      have hlogXq : log (X / (q : ℝ)) = log X - log q := Real.log_div hXpos.ne' hq_pos.ne'
      have hden_ge : (3 / 4) * log X ≤ log X - log q := by nlinarith
      have hden_pos : 0 < log X - log q := by linarith
      have hlog_part : log (log X / log (X / (q : ℝ))) ≤ 2 * log q / log X := by
        rw [hlogXq]
        have h1 : log (log X / (log X - log q)) ≤ log X / (log X - log q) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hlogX hden_pos)
        have h2 : log X / (log X - log q) - 1 = log q / (log X - log q) := by
          field_simp [hden_pos.ne']; ring
        have h3 : log q / (log X - log q) ≤ 2 * log q / log X := by
          rw [div_le_div_iff₀ hden_pos hlogX]
          nlinarith
        linarith
      have herr_part : 32 / log (X / (q : ℝ)) ≤ 90 * log q / log X := by
        rw [hlogXq, div_le_div_iff₀ hden_pos hlogX]
        nlinarith
      calc ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X / (q : ℝ) < (p : ℝ)), (1 : ℝ) / p
          ≤ log (log X / log (X / (q : ℝ))) + 32 / log (X / (q : ℝ)) := by linarith [hm.2]
        _ ≤ 2 * log q / log X + 90 * log q / log X := add_le_add hlog_part herr_part
        _ = 92 * log q / log X := by ring
    have hQ2sub : Q2 ⊆ Nat.primesLE ⌊X ^ M⌋₊ := by
      intro q hq
      exact Nat.mem_primesLE.2 ⟨(Nat.le_floor_iff (by positivity)).2 (mem_filter.1 hq).2,
        Nat.prime_of_mem_primesLE (mem_filter.1 hq).1⟩
    have hmert := mertens_first hXM
    rw [abs_le] at hmert
    have hlogXM : log (X ^ M) = M * log X := by rw [Real.log_rpow hXpos]
    calc ∑ p ∈ P2, (1 / (p : ℝ)) *
          ∑ q ∈ ((Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ))).filter (fun q : ℕ => ¬ X ^ M < (q : ℝ)),
            (1 : ℝ) / q
        ≤ ∑ q ∈ Q2, (1 / (q : ℝ)) *
          ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => X / (q : ℝ) < (p : ℝ)), (1 : ℝ) / p := hswap
      _ ≤ ∑ q ∈ Q2, (1 / (q : ℝ)) * (92 * log q / log X) :=
          sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hinner_q q hq) (by positivity)
      _ = (92 / log X) * ∑ q ∈ Q2, log q / (q : ℝ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro q _
          ring
      _ ≤ (92 / log X) * ∑ q ∈ Nat.primesLE ⌊X ^ M⌋₊, log q / (q : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg hQ2sub
            (fun q _ _ => div_nonneg (log_natCast_nonneg q) (by positivity))
      _ ≤ (92 / log X) * (M * log X + 16) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hmert.2, hlogXM]
      _ = 92 * M + 1472 / log X := by field_simp [hlogX.ne']; ring
      _ ≤ 92 * M * log (2 / M) + 1600 / (M * log X) := by
          have h1 : 92 * M ≤ 92 * M * log (2 / M) := by nlinarith
          have h2 : 1472 / log X ≤ 1600 / (M * log X) := by
            rw [div_le_div_iff₀ hlogX (by positivity)]
            nlinarith
          linarith only [h1, h2]
  have hpart2 : ∑ p ∈ T2, (1 / (p : ℝ)) *
      ∑ q ∈ (Nat.primesLE ⌊X⌋₊).filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / q ≤
      94 * M * log (2 / M) + 2800 / (M * log X) := by
    have hcomb := hpart2_drop.trans_eq hP2_split
    have hadd_err : 1200 / (M * log X) + 1600 / (M * log X) = 2800 / (M * log X) := by ring
    linarith only [hcomb, hpart2a, hpart2b, hadd_err]
  have hfin1 : M * log (2 / M) + 94 * M * log (2 / M) ≤ 100 * M * log (2 / M) := by
    nlinarith [hM0, hlog2M_gt1]
  have hfin2 : 32 / (M * log X) + 2800 / (M * log X) ≤ 3000 / (M * log X) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith only [hpart1, hpart2, hfin1, hfin2]

end

end Erdos1122
