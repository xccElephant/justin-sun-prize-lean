module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-!
# Proof of Erdős Problem 891 (`variants.weisenberg`)

Given `k ≥ 2`, let `P = ∏ i ∈ range k, i.nth Nat.Prime` and `L = (P - 1)!`.
Consider the linear polynomials `f_d(X) = (L / d) * X + 1 ∈ ℤ[X]` for `1 ≤ d < P`.
Each `f_d` has degree `1`, positive leading coefficient `L / d ≥ 1`, and is irreducible in `ℤ[X]`
because any degree-`0` factor divides the constant term `1` and is therefore a unit. The family
satisfies `SchinzelCondition` trivially at `n = 0` since `f_d(0) = 1`.

By Dickson's conjecture, infinitely many `t : ℕ` make `q_d = (L / d) * t + 1` prime for all
`1 ≤ d < P`. Setting `n = L * t + 1`, every `m ∈ [n, n + P - 1)` has the form
`m = L * t + d = d * q_d` with `1 ≤ d < P`. Since `d < ∏_{i < k} p_i`, `d` has strictly fewer
than `k` distinct prime factors, so `ω(m) ≤ ω(d) + ω(q_d) ≤ (k - 1) + 1 = k`.
-/

@[expose] public section

open Nat Filter Finset Polynomial
open scoped ArithmeticFunction.omega

namespace Erdos891

/-- Bunyakovsky condition on an integer polynomial: degree at least `1`, irreducible over `ℤ[X]`,
and positive leading coefficient. -/
def BunyakovskyCondition (f : ℤ[X]) : Prop :=
  1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff

/-- Schinzel condition on a finite set of integer polynomials: no prime divides every value of the
product polynomial. -/
def SchinzelCondition (fs : Finset ℤ[X]) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬(p : ℤ) ∣ f.eval (n : ℤ)

private lemma linear_add_one_degree {a : ℕ} (ha : 0 < a) :
    (C (a : ℤ) * X + 1 : ℤ[X]).degree = 1 := by
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · rw [Polynomial.degree_C_mul_X ha0]
  · rw [Polynomial.degree_C_mul_X ha0, Polynomial.degree_one]
    exact zero_lt_one

private lemma linear_add_one_leadingCoeff {a : ℕ} (ha : 0 < a) :
    (C (a : ℤ) * X + 1 : ℤ[X]).leadingCoeff = (a : ℤ) := by
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
  · rw [Polynomial.leadingCoeff_C_mul_X]
  · rw [Polynomial.degree_C_mul_X ha0, Polynomial.degree_one]
    exact zero_lt_one

private lemma linear_add_one_irreducible {a : ℕ} (ha : 0 < a) :
    Irreducible (C (a : ℤ) * X + 1 : ℤ[X]) := by
  set f : ℤ[X] := C (a : ℤ) * X + 1
  have hdeg : f.degree = 1 := linear_add_one_degree ha
  have hndeg : f.natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some (by simpa using hdeg)
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, Polynomial.degree_zero] at hdeg
    exact absurd hdeg (by decide)
  have hnotunit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.degree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    exact absurd h0 (by decide)
  refine ⟨hnotunit, fun g h hgh => ?_⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hgh
    exact hf0 hgh
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hgh
    exact hf0 hgh
  have hsum : g.natDegree + h.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hndeg]
  have heval0 : g.eval 0 * h.eval 0 = 1 := by
    have := congrArg (Polynomial.eval 0) hgh
    simp [f] at this
    exact this.symm
  have hunit_of_natDeg_zero : ∀ p : ℤ[X], p.natDegree = 0 → IsUnit (p.eval 0) → IsUnit p := by
    intro p hp hpu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp, Polynomial.eval_C] at hpu
    exact hpu.map Polynomial.C
  rcases Nat.add_eq_one_iff.mp hsum with ⟨hg, _⟩ | ⟨_, hh⟩
  · left
    exact hunit_of_natDeg_zero g hg (isUnit_of_dvd_one ⟨h.eval 0, heval0.symm⟩)
  · right
    rw [mul_comm] at heval0
    exact hunit_of_natDeg_zero h hh (isUnit_of_dvd_one ⟨g.eval 0, heval0.symm⟩)

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← hc, Nat.nth_count Nat.prime_two]

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← hc, Nat.nth_count Nat.prime_three]

private lemma nth_prime_le_orderEmbOfFin {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {k : ℕ} (hk : k ≤ S.card) :
    ∀ i : Fin k, i.1.nth Nat.Prime ≤ S.orderEmbOfFin rfl ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
  intro ⟨i, hi⟩
  induction i with
  | zero =>
    have hprime : (S.orderEmbOfFin rfl ⟨0, lt_of_lt_of_le hi hk⟩).Prime :=
      hS _ (Finset.orderEmbOfFin_mem S rfl _)
    simpa [nth_prime_zero] using hprime.two_le
  | succ i ih =>
    have hi' : i < k := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hstrict :
        S.orderEmbOfFin rfl ⟨i, lt_of_lt_of_le hi' hk⟩ <
        S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩ :=
      (S.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
    have hlt : i.nth Nat.Prime < S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩ :=
      lt_of_le_of_lt hprev hstrict
    have hprime : (S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩).Prime :=
      hS _ (Finset.orderEmbOfFin_mem S rfl _)
    by_contra hnot
    push Not at hnot
    have hcount := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime
    have hc1 : Nat.count Nat.Prime (i.nth Nat.Prime) = i := hcount i
    have hc2 : Nat.count Nat.Prime ((i + 1).nth Nat.Prime) = i + 1 := hcount (i + 1)
    have h1 : i + 1 ≤ Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩) := by
      have hle : i.nth Nat.Prime + 1 ≤ S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩ := hlt
      calc i + 1 = Nat.count Nat.Prime (i.nth Nat.Prime) + 1 := by rw [hc1]
        _ = Nat.count Nat.Prime (i.nth Nat.Prime + 1) := by
            rw [Nat.count_succ, ite_eq_left (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)]
        _ ≤ Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩) :=
            Nat.count_monotone Nat.Prime hle
    have h2 : Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩) + 1 ≤ i + 1 := by
      calc Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩) + 1
          = Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨i + 1, lt_of_lt_of_le hi hk⟩ + 1) := by
            rw [Nat.count_succ, ite_eq_left hprime]
        _ ≤ Nat.count Nat.Prime ((i + 1).nth Nat.Prime) :=
            Nat.count_monotone Nat.Prime hnot
        _ = i + 1 := hc2
    omega

private lemma prod_nth_prime_le_of_card_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {k : ℕ} (hk : k ≤ S.card) :
    ∏ i ∈ range k, i.nth Nat.Prime ≤ ∏ p ∈ S, p := by
  let e : Fin k ↪ ℕ :=
    ⟨fun i => S.orderEmbOfFin rfl ⟨i.1, lt_of_lt_of_le i.2 hk⟩, by
      intro i j hij
      have := (S.orderEmbOfFin rfl).injective hij
      exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  have hsub : (univ.map e) ⊆ S := by
    intro x hx
    rcases mem_map.mp hx with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem S rfl _
  have h1 : ∏ i ∈ range k, i.nth Nat.Prime = ∏ i : Fin k, i.1.nth Nat.Prime := by
    rw [Fin.prod_univ_eq_prod_range]
  have h2 : ∏ i : Fin k, i.1.nth Nat.Prime ≤ ∏ i : Fin k, e i :=
    Finset.prod_le_prod fun i _ => nth_prime_le_orderEmbOfFin hS hk i
  have h3 : ∏ i : Fin k, e i = ∏ p ∈ univ.map e, p := by
    rw [Finset.prod_map]
  have h4 : ∏ p ∈ univ.map e, p ≤ ∏ p ∈ S, p := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (hS p hp).one_le
  omega

private lemma omega_eq_card_primeFactors (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

private lemma omega_lt_of_lt_primorial {d k : ℕ} (hd0 : 0 < d)
    (hd : d < ∏ i ∈ range k, i.nth Nat.Prime) :
    ω d < k := by
  by_contra hnot
  push Not at hnot
  have hcard : k ≤ d.primeFactors.card := by
    rwa [← omega_eq_card_primeFactors]
  have hS : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hle1 : ∏ i ∈ range k, i.nth Nat.Prime ≤ ∏ p ∈ d.primeFactors, p :=
    prod_nth_prime_le_of_card_le hS hcard
  have hle2 : ∏ p ∈ d.primeFactors, p ≤ d :=
    Nat.le_of_dvd hd0 (Nat.prod_primeFactors_dvd d)
  omega

private lemma omega_mul_prime_le {d q : ℕ} (hd0 : d ≠ 0) (hq : q.Prime) :
    ω (d * q) ≤ ω d + 1 := by
  have hq0 : q ≠ 0 := hq.ne_zero
  rw [omega_eq_card_primeFactors, omega_eq_card_primeFactors,
    Nat.primeFactors_mul hd0 hq0, hq.primeFactors]
  calc (d.primeFactors ∪ {q}).card ≤ d.primeFactors.card + ({q} : Finset ℕ).card :=
        Finset.card_union_le _ _
    _ = d.primeFactors.card + 1 := by simp

private lemma primorial_ge_six {k : ℕ} (hk : 2 ≤ k) :
    6 ≤ ∏ i ∈ range k, i.nth Nat.Prime := by
  have hsub : range 2 ⊆ range k := Finset.range_mono hk
  have h1 : ∏ i ∈ range 2, i.nth Nat.Prime ≤ ∏ i ∈ range k, i.nth Nat.Prime := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsub fun i _ _ =>
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).one_le
  have h2 : ∏ i ∈ range 2, i.nth Nat.Prime = 6 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, nth_prime_zero, nth_prime_one]
    norm_num
  omega

/--
Weisenberg's theorem: assuming Dickson's conjecture, for every `k ≥ 2` there are infinitely many
`n` such that every integer in `[n, n + p₁⋯pₖ - 1)` has at most `k` distinct prime factors.
-/
theorem erdos_891.variants.weisenberg (k : ℕ) (hk : k ≥ 2)
    (hdickson : ∀ (fs : Finset ℤ[X]), (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) →
      SchinzelCondition fs → Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}) :
    ∃ᶠ n in atTop,
      ∀ m ∈ Ico n (n + (∏ i ∈ range k, i.nth Nat.Prime) - 1),
      ω m ≤ k := by
  set P : ℕ := ∏ i ∈ range k, i.nth Nat.Prime
  have hP6 : 6 ≤ P := primorial_ge_six hk
  have hP1 : 1 ≤ P := by omega
  set L : ℕ := (P - 1).factorial
  have hLpos : 0 < L := Nat.factorial_pos (P - 1)
  let polyOf : ℕ → ℤ[X] := fun d => C ((L / d : ℕ) : ℤ) * X + 1
  let fs : Finset ℤ[X] := (Ico 1 P).image polyOf
  have hfs_cond : ∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨d, hd, rfl⟩
    rw [Finset.mem_Ico] at hd
    have hdle : d ≤ P - 1 := by omega
    have hd_dvd : d ∣ L := Nat.dvd_factorial hd.1 hdle
    have ha_pos : 0 < L / d := Nat.div_pos (Nat.le_of_dvd hLpos hd_dvd) hd.1
    refine ⟨linear_add_one_degree ha_pos, ?_, linear_add_one_irreducible ha_pos, ?_⟩
    · rw [linear_add_one_degree ha_pos]
    · rw [linear_add_one_leadingCoeff ha_pos]
      exact_mod_cast ha_pos
  have hfs_schinzel : SchinzelCondition fs := by
    intro p hp
    refine ⟨0, fun f hf => ?_⟩
    rcases Finset.mem_image.mp hf with ⟨d, _, rfl⟩
    have hev : (polyOf d).eval ((0 : ℕ) : ℤ) = 1 := by simp [polyOf]
    rw [hev]
    intro hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp hdvd)
    exact absurd hle (not_le_of_gt hp.one_lt)
  have hinf := hdickson fs hfs_cond hfs_schinzel
  rw [Filter.frequently_atTop]
  intro N
  have hS_inf : {t : ℕ | ∀ f ∈ fs, (f.eval (t : ℤ)).natAbs.Prime}.Infinite :=
    Set.infinite_coe_iff.mp hinf
  obtain ⟨t, ht, hNt⟩ := hS_inf.exists_gt (N + 1)
  refine ⟨L * t + 1, ?_, ?_⟩
  · nlinarith
  · intro m hm
    rw [Finset.mem_Ico] at hm
    set d : ℕ := m - L * t
    have hd_ge : 1 ≤ d := by omega
    have hd_lt : d < P := by omega
    have hm_eq : m = L * t + d := by omega
    have hd_mem : d ∈ Ico 1 P := Finset.mem_Ico.mpr ⟨hd_ge, hd_lt⟩
    have hf_mem : polyOf d ∈ fs := Finset.mem_image_of_mem polyOf hd_mem
    have hprime_q : ((polyOf d).eval (t : ℤ)).natAbs.Prime := ht (polyOf d) hf_mem
    have heval : ((polyOf d).eval (t : ℤ)).natAbs = (L / d) * t + 1 := by
      have h1 : (polyOf d).eval (t : ℤ) = (((L / d) * t + 1 : ℕ) : ℤ) := by
        simp [polyOf]
      rw [h1, Int.natAbs_natCast]
    rw [heval] at hprime_q
    have hd_dvd : d ∣ L := Nat.dvd_factorial hd_ge (by omega)
    have hmul : d * ((L / d) * t + 1) = m := by
      calc d * ((L / d) * t + 1) = (d * (L / d)) * t + d := by ring
        _ = L * t + d := by rw [Nat.mul_div_cancel' hd_dvd]
        _ = m := hm_eq.symm
    have hwd : ω d < k := omega_lt_of_lt_primorial (by omega) hd_lt
    have hwm : ω m ≤ ω d + 1 := by
      rw [← hmul]
      exact omega_mul_prime_le (by omega) hprime_q
    omega

end Erdos891
