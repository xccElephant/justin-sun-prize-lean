import Erdos439.Core
import Erdos439.FiniteDiff
import Erdos439.FiniteFourier
import Erdos439.MajorArcs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order

namespace Erdos439

open scoped BigOperators
open Complex Finset

/-!
# Weyl Differencing, Elementary Divisor Bounds, and Minor Arcs

This module proves the minor-arc Fourier decay estimate for normalized polynomials `P`:
1. Pure-`ℕ` divisor power bound `card_divisors_pow_le`:
   `(Nat.divisors n).card ^ K ≤ (K ^ K) ^ (2 ^ K) * n`.
2. Multi-factorization counting bound `card_prod_eq_le`:
   `#{h : Fin k → ℕ | (∀ i, 1 ≤ h i) ∧ ∏ i, h i = t} ≤ (Nat.divisors t).card ^ k`.
3. Elementary dyadic harmonic bound (no `Real.log` needed):
   `∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / k ≤ (Nat.log 2 q : ℝ) + 1`.
4. Finite-interval `k`-fold Weyl differencing inequality `weyl_differencing_interval`.
5. Block-of-`q'` perturbation bound for `∑ min(N, 1 / (2 ‖α' t‖))`.
6. Minor-arc bound `minor_arc_bound` for `N = m^8, M = m^4, Q = N^(d-1) * M`.
-/

/-! ## 1. Pure-`ℕ` Divisor Power Bound -/

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma add_one_pow_le_mul_two_pow (K a : ℕ) (hK : 1 ≤ K) :
    (a + 1) ^ K ≤ K ^ K * 2 ^ a := by
  set q := a / K
  have h1 : a + 1 ≤ K * (q + 1) := by
    have hlt : a < K * (q + 1) := by
      have hdiv : K * q + a % K = a := Nat.div_add_mod a K
      have hmod := Nat.mod_lt a (by omega : 0 < K)
      rw [← hdiv, mul_add, mul_one]
      exact Nat.add_lt_add_left hmod (K * q)
    omega
  have h2 : q + 1 ≤ 2 ^ q := add_one_le_two_pow q
  have h3 : K * q ≤ a := Nat.mul_div_le a K
  calc
    (a + 1) ^ K ≤ (K * (q + 1)) ^ K := Nat.pow_le_pow_left h1 K
    _ = K ^ K * (q + 1) ^ K := mul_pow K (q + 1) K
    _ ≤ K ^ K * (2 ^ q) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 K)
    _ = K ^ K * 2 ^ (q * K) := by rw [← pow_mul]
    _ ≤ K ^ K * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by linarith))

private lemma add_one_pow_le_two_pow_pow (K a : ℕ) :
    (a + 1) ^ K ≤ (2 ^ K) ^ a := by
  have h1 : a + 1 ≤ 2 ^ a := add_one_le_two_pow a
  calc
    (a + 1) ^ K ≤ (2 ^ a) ^ K := Nat.pow_le_pow_left h1 K
    _ = 2 ^ (a * K) := (pow_mul 2 a K).symm
    _ = 2 ^ (K * a) := by rw [mul_comm]
    _ = (2 ^ K) ^ a := pow_mul 2 K a

/-- Product formula for the number of divisors in terms of prime factorization. -/
lemma card_divisors_eq_prod_primeFactors :
    ∀ n : ℕ, n ≠ 0 → n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      set a := n.factorization p
      have ha_pos : 0 < a := hp.factorization_pos_of_dvd hn hpn
      have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ a
      have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' hpa_dvd).symm
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hn_eq
        exact hn hn_eq
      have hcop : (p ^ a).Coprime m := by
        refine Nat.Coprime.pow_left a ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpa1 : p ^ (a + 1) ∣ n := by
          rw [hn_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ a) hpm
        have hle : a + 1 ≤ n.factorization p :=
          (hp.pow_dvd_iff_le_factorization hn).mp hpa1
        omega
      have hm_lt : m < n := by
        have hpa_gt : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
        nlinarith
      have hmul_card : n.divisors.card = (p ^ a).divisors.card * m.divisors.card := by
        rw [hn_eq]
        exact hcop.card_divisors_mul
      have hpa_card : (p ^ a).divisors.card = a + 1 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm_ne,
          Nat.primeFactors_pow p ha_pos.ne', hp.primeFactors]
        simp
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
        have hcop1 : p.Coprime m := hcop.coprime_dvd_left (dvd_pow_self p ha_pos.ne')
        exact hp.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
      rw [hmul_card, hpa_card, ih m hm_lt hm_ne, hpf, Finset.prod_insert hp_not_mem]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun h => hp_not_mem (h ▸ hq)
      have hfac : n.factorization q = m.factorization q := by
        rw [hn_eq, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hm_ne, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      rw [hfac]

/-- Pure-`ℕ` divisor power bound: for any `K ≥ 1` and `n ≥ 1`,
`τ(n)^K ≤ (K^K)^(2^K) * n`. -/
theorem card_divisors_pow_le (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    n.divisors.card ^ K ≤ (K ^ K) ^ (2 ^ K) * n := by
  have hn0 : n ≠ 0 := by omega
  rw [card_divisors_eq_prod_primeFactors n hn0, ← Finset.prod_pow]
  have hsplit : ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ K =
      (∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), (n.factorization p + 1) ^ K) *
      (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ K), (n.factorization p + 1) ^ K) :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < 2 ^ K) _).symm
  have hsmall :
      ∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), (n.factorization p + 1) ^ K ≤
        (K ^ K) ^ (2 ^ K) *
          ∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), p ^ (n.factorization p) := by
    have h1 : ∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), (n.factorization p + 1) ^ K ≤
        ∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), (K ^ K * p ^ (n.factorization p)) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      calc
        (n.factorization p + 1) ^ K ≤ K ^ K * 2 ^ (n.factorization p) :=
          add_one_pow_le_mul_two_pow K (n.factorization p) hK
        _ ≤ K ^ K * p ^ (n.factorization p) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_prime.two_le _)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hcard : (n.primeFactors.filter (fun p => p < 2 ^ K)).card ≤ 2 ^ K := by
      have hsub : n.primeFactors.filter (fun p => p < 2 ^ K) ⊆ Finset.range (2 ^ K) := by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hKK : 1 ≤ K ^ K := Nat.one_le_pow K K (by omega)
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hKK hcard))
  have hlarge :
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ K), (n.factorization p + 1) ^ K ≤
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ K), p ^ (n.factorization p) := by
    refine Finset.prod_le_prod' fun p hp => ?_
    have hge : 2 ^ K ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
    calc
      (n.factorization p + 1) ^ K ≤ (2 ^ K) ^ (n.factorization p) :=
        add_one_pow_le_two_pow_pow K (n.factorization p)
      _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hge _
  have hprod_n :
      (∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), p ^ (n.factorization p)) *
      (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ K), p ^ (n.factorization p)) = n := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  rw [hsplit]
  calc
    (∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), (n.factorization p + 1) ^ K) *
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ K), (n.factorization p + 1) ^ K)
        ≤ ((K ^ K) ^ (2 ^ K) *
            ∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), p ^ (n.factorization p)) *
          (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ K), p ^ (n.factorization p)) :=
          Nat.mul_le_mul hsmall hlarge
    _ = (K ^ K) ^ (2 ^ K) *
          ((∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ K), p ^ (n.factorization p)) *
           (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ K), p ^ (n.factorization p))) := by
          ring
    _ = (K ^ K) ^ (2 ^ K) * n := by rw [hprod_n]

/-- The number of `k`-tuples in `[1, N)^k` whose product equals `t ≥ 1` is at most `τ(t)^k`. -/
lemma card_tuples_prod_eq_le (N : ℕ) :
    ∀ (k t : ℕ), 1 ≤ t →
      ((Fintype.piFinset fun _ : Fin k => Finset.Ico 1 N).filter
        (fun h => ∏ i : Fin k, h i = t)).card ≤ t.divisors.card ^ k
  | 0, t, ht => by
    simp only [pow_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | k + 1, t, ht => by
    have ht0 : t ≠ 0 := by omega
    -- Partition by the value of h 0 ∈ t.divisors
    let S := (Fintype.piFinset fun _ : Fin (k + 1) => Finset.Ico 1 N).filter
      (fun h => ∏ i : Fin (k + 1), h i = t)
    have hsub : S ⊆ t.divisors.biUnion (fun d => S.filter (fun h => h 0 = d)) := by
      intro h hh
      simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨h 0, ⟨?_, ht0⟩, hh, rfl⟩
      have hprod := (Finset.mem_filter.mp hh).2
      rw [Fin.prod_univ_succ] at hprod
      exact ⟨∏ i : Fin k, h i.succ, hprod.symm⟩
    have hfiber : ∀ d ∈ t.divisors, (S.filter (fun h => h 0 = d)).card ≤ t.divisors.card ^ k := by
      intro d hd
      have hd_dvd : d ∣ t := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      set t' := t / d
      have ht'_pos : 1 ≤ t' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      have ht'_dvd : t' ∣ t := Nat.div_dvd_of_dvd hd_dvd
      have hcard_le : (S.filter (fun h => h 0 = d)).card ≤
          ((Fintype.piFinset fun _ : Fin k => Finset.Ico 1 N).filter
            (fun g => ∏ i : Fin k, g i = t')).card := by
        refine Finset.card_le_card_of_injOn (fun h => fun i : Fin k => h i.succ) ?_ ?_
        · intro h hh
          simp only [S, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hh ⊢
          refine ⟨fun i => hh.1.1 i.succ, ?_⟩
          have hprod := hh.1.2
          rw [Fin.prod_univ_succ, hh.2] at hprod
          have hmul : d * (∏ i : Fin k, h i.succ) = d * t' := by
            rw [hprod, Nat.mul_div_cancel' hd_dvd]
          exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
        · intro h₁ hh₁ h₂ hh₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
          ext i
          refine Fin.cases ?_ (fun j => congrFun heq j) i
          exact hh₁.2.trans hh₂.2.symm
      have hdiv_sub : t'.divisors ⊆ t.divisors := by
        intro x hx
        rw [Nat.mem_divisors] at hx ⊢
        exact ⟨dvd_trans hx.1 ht'_dvd, ht0⟩
      exact hcard_le.trans ((card_tuples_prod_eq_le N k t' ht'_pos).trans
        (Nat.pow_le_pow_left (Finset.card_le_card hdiv_sub) k))
    calc
      S.card ≤ (t.divisors.biUnion (fun d => S.filter (fun h => h 0 = d))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ d ∈ t.divisors, (S.filter (fun h => h 0 = d)).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ t.divisors, t.divisors.card ^ k := Finset.sum_le_sum hfiber
      _ = t.divisors.card ^ (k + 1) := by rw [Finset.sum_const, smul_eq_mul, pow_succ']

/-- Explicit polynomial-in-`m` bound on `k`-factorization multiplicity when `N = m^8` and
`1 ≤ t ≤ N^k`: there exists a constant `C_div` (depending only on `k`) such that
`t.divisors.card ^ k ≤ C_div * m`. -/
lemma multiDivisor_le_mul_m (k m t : ℕ) (hk : 1 ≤ k) (_hm : 1 ≤ m) (ht1 : 1 ≤ t)
    (htN : t ≤ (m ^ 8) ^ k) :
    t.divisors.card ^ k ≤ ((8 * k * k) ^ (8 * k * k)) ^ (2 ^ (8 * k * k)) * m := by
  set K := 8 * k * k
  have hK : 1 ≤ K := Nat.mul_pos (Nat.mul_pos (by omega) hk) hk
  set C := (K ^ K) ^ (2 ^ K)
  have hC : 1 ≤ C := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  have hpow := card_divisors_pow_le K hK t ht1
  have h8k : (t.divisors.card ^ k) ^ (8 * k) ≤ (C * m) ^ (8 * k) := by
    calc
      (t.divisors.card ^ k) ^ (8 * k)
          = t.divisors.card ^ K := by rw [← pow_mul]; congr 1; ring
      _ ≤ C * t := hpow
      _ ≤ C * (m ^ 8) ^ k := Nat.mul_le_mul_left C htN
      _ = C * m ^ (8 * k) := by rw [← pow_mul]
      _ ≤ C ^ (8 * k) * m ^ (8 * k) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) C)
      _ = (C * m) ^ (8 * k) := (mul_pow C m (8 * k)).symm
  exact (Nat.pow_le_pow_iff_left (by omega : 8 * k ≠ 0)).mp h8k

/-! ## 2. Elementary Dyadic Harmonic Bound -/

/-- Dyadic bound on harmonic sums: `∑_{k=1}^{2^s} 1/k ≤ s + 1`. -/
lemma harmonic_le_of_le_two_pow :
    ∀ (s q : ℕ), q ≤ 2 ^ s → ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) ≤ (s : ℝ) + 1
  | 0, q, hq => by
    rcases Nat.eq_zero_or_pos q with rfl | hq1
    · simp
    · have hq_eq : q = 1 := by omega
      subst hq_eq
      simp
  | s + 1, q, hq => by
    by_cases hle : q ≤ 2 ^ s
    · exact (harmonic_le_of_le_two_pow s q hle).trans (by push_cast; linarith)
    · have hsplit : Finset.Icc 1 q = Finset.Icc 1 (2 ^ s) ∪ Finset.Icc (2 ^ s + 1) q := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ s)) (Finset.Icc (2 ^ s + 1) q) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have h1 := harmonic_le_of_le_two_pow s (2 ^ s) le_rfl
      have h2 : ∑ k ∈ Finset.Icc (2 ^ s + 1) q, (1 : ℝ) / (k : ℝ) ≤ 1 := by
        have h2s_pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
        calc
          ∑ k ∈ Finset.Icc (2 ^ s + 1) q, (1 : ℝ) / (k : ℝ)
              ≤ ∑ _k ∈ Finset.Icc (2 ^ s + 1) q, (1 : ℝ) / ((2 ^ s : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [Finset.mem_Icc] at hk
                have hk_ge : ((2 ^ s : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ^ s ≤ k)
                exact one_div_le_one_div_of_le h2s_pos hk_ge
          _ = ((Finset.Icc (2 ^ s + 1) q).card : ℝ) * (1 / ((2 ^ s : ℕ) : ℝ)) := by simp
          _ ≤ ((2 ^ s : ℕ) : ℝ) * (1 / ((2 ^ s : ℕ) : ℝ)) := by
                have hcard : (Finset.Icc (2 ^ s + 1) q).card ≤ 2 ^ s := by
                  rw [Nat.card_Icc]
                  rw [pow_succ] at hq
                  omega
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 1 := by field_simp [h2s_pos.ne']
      push_cast
      linarith

/-- Elementary harmonic bound when `q ≤ m ^ s`: `∑_{k=1}^q 1/k ≤ s * m + 1`. -/
lemma harmonic_le_mul_of_le_pow {q m s : ℕ} (hq : q ≤ m ^ s) :
    ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) ≤ (s * m : ℝ) + 1 := by
  have hm_le : m ≤ 2 ^ m := le_trans (Nat.le_succ m) (add_one_le_two_pow m)
  have hpow : m ^ s ≤ 2 ^ (s * m) := by
    calc
      m ^ s ≤ (2 ^ m) ^ s := Nat.pow_le_pow_left hm_le s
      _ = 2 ^ (m * s) := (pow_mul 2 m s).symm
      _ = 2 ^ (s * m) := by rw [mul_comm]
  simpa [Nat.cast_mul] using harmonic_le_of_le_two_pow (s * m) q (hq.trans hpow)

/-! ## 3. Finite-Interval Weyl Differencing -/

/-- Iterated interval bounds `(a', b')` produced by `k` Weyl shifts `h : Fin k → ℤ`. -/
def iterIcoBounds (a b : ℤ) : ∀ {k : ℕ}, (Fin k → ℤ) → ℤ × ℤ
  | 0, _ => (a, b)
  | _ + 1, h =>
    let p := iterIcoBounds a b (fun i => h i.succ)
    (max p.1 (p.1 - h 0), min p.2 (p.2 - h 0))

lemma iterIcoBounds_card_le (a b : ℤ) :
    ∀ {k : ℕ} (h : Fin k → ℤ),
      (Finset.Ico (iterIcoBounds a b h).1 (iterIcoBounds a b h).2).card ≤ (Finset.Ico a b).card
  | 0, _ => le_rfl
  | k + 1, h => by
    set p := iterIcoBounds a b (fun i => h i.succ)
    have hsub : Finset.Ico (max p.1 (p.1 - h 0)) (min p.2 (p.2 - h 0)) ⊆ Finset.Ico p.1 p.2 := by
      intro x hx
      rw [Finset.mem_Ico] at hx ⊢
      exact ⟨le_trans (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
    exact (Finset.card_le_card hsub).trans (iterIcoBounds_card_le a b (fun i => h i.succ))

/-- One-step Weyl squaring on a finite integer interval `Ico a b` of cardinality `≤ N`. -/
lemma weyl_square_Ico (φ : ℤ → ℝ) (a b : ℤ) (N : ℕ) (hlen : (Finset.Ico a b).card ≤ N) :
    ‖∑ n ∈ Finset.Ico a b, e (φ n)‖ ^ 2 ≤
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ‖∑ n ∈ Finset.Ico (max a (a - h)) (min b (b - h)), e (fwdDiff h φ n)‖ := by
  have hC : ((‖∑ n ∈ Finset.Ico a b, e (φ n)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∑ n ∈ Finset.Ico (max a (a - h)) (min b (b - h)), e (fwdDiff h φ n) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    have hexpand :
        ∑ n₂ ∈ Finset.Ico a b, e (φ n₂) * ∑ n₁ ∈ Finset.Ico a b, starRingEnd ℂ (e (φ n₁)) =
        ∑ p ∈ (Finset.Ico a b) ×ˢ (Finset.Ico a b), e (φ p.2 - φ p.1) := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [star_e, ← e_add, sub_eq_add_neg]
    rw [hexpand]
    rw [← Finset.sum_sigma (Finset.Ioo (-(N : ℤ)) (N : ℤ))
      (fun h => Finset.Ico (max a (a - h)) (min b (b - h)))
      (fun s => e (fwdDiff s.1 φ s.2))]
    refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
      rw [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico]
      dsimp only
      have hba : b - a ≤ (N : ℤ) := by
        have hcard : (b - a).toNat ≤ N := by simpa [Int.card_Ico] using hlen
        omega
      refine ⟨⟨by omega, by omega⟩, ⟨max_le hp.1.1 (by omega), lt_min hp.1.2 (by omega)⟩⟩
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.2 - p₁.1 = p₂.2 - p₂.1 := congrArg Sigma.fst heq
      have h2 : p₁.1 = p₂.1 := by
        have hval := Sigma.mk.inj_iff.mp heq
        exact eq_of_heq hval.2
      exact Prod.ext h2 (by omega)
    · intro s hs
      rw [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico] at hs
      refine ⟨(s.2, s.2 + s.1), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
        have h1 : a ≤ s.2 := le_trans (le_max_left _ _) hs.2.1
        have h2 : a - s.1 ≤ s.2 := le_trans (le_max_right _ _) hs.2.1
        have h3 : s.2 < b := lt_of_lt_of_le hs.2.2 (min_le_left _ _)
        have h4 : s.2 < b - s.1 := lt_of_lt_of_le hs.2.2 (min_le_right _ _)
        exact ⟨⟨h1, h3⟩, ⟨by omega, by omega⟩⟩
      · simp
    · intro p _
      simp [fwdDiff]
  have hnorm : ‖∑ n ∈ Finset.Ico a b, e (φ n)‖ ^ 2 =
      ‖((‖∑ n ∈ Finset.Ico a b, e (φ n)‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm, hC]
  exact norm_sum_le _ _

private lemma two_pow_ge_add_one' (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma card_Ioo_neg_le (N : ℕ) : (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ≤ 2 * N := by
  rw [Int.card_Ioo]
  omega

/-- `k`-fold finite-interval Weyl differencing inequality. -/
theorem weyl_differencing_interval (N : ℕ) :
    ∀ (k : ℕ) (φ : ℤ → ℝ) (a b : ℤ), (Finset.Ico a b).card ≤ N →
      ‖∑ n ∈ Finset.Ico a b, e (φ n)‖ ^ (2 ^ k) ≤
        (2 * (N : ℝ)) ^ (2 ^ k - k - 1) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin k => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h).1 (iterIcoBounds a b h).2, e (iterDiff h φ n)‖
  | 0, φ, a, b, _ => by
    simp [iterIcoBounds, iterDiff]
  | k + 1, φ, a, b, hlen => by
    set B : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
    have hB_card : (B.card : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast card_Ioo_neg_le N
    have ih := weyl_differencing_interval N k φ a b hlen
    have hsq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    rw [← pow_mul, mul_pow, ← pow_mul] at hsq
    set S_k : Finset (Fin k → ℤ) := Fintype.piFinset (fun _ : Fin k => B)
    have hcs :
        (∑ h ∈ S_k,
          ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h).1 (iterIcoBounds a b h).2, e (iterDiff h φ n)‖) ^ 2 ≤
        (S_k.card : ℝ) *
          ∑ h ∈ S_k,
            ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h).1 (iterIcoBounds a b h).2, e (iterDiff h φ n)‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hSk_card : (S_k.card : ℝ) ≤ (2 * (N : ℝ)) ^ k := by
      have hc : S_k.card = B.card ^ k := by simp [S_k]
      rw [hc, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_card k
    have hstep :
        ∑ h ∈ S_k,
          ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h).1 (iterIcoBounds a b h).2, e (iterDiff h φ n)‖ ^ 2 ≤
        ∑ h ∈ S_k, ∑ h₀ ∈ B,
          ‖∑ n ∈ Finset.Ico
              (max (iterIcoBounds a b h).1 ((iterIcoBounds a b h).1 - h₀))
              (min (iterIcoBounds a b h).2 ((iterIcoBounds a b h).2 - h₀)),
            e (fwdDiff h₀ (iterDiff h φ) n)‖ := by
      refine Finset.sum_le_sum fun h _ => ?_
      exact weyl_square_Ico (iterDiff h φ) _ _ N ((iterIcoBounds_card_le a b h).trans hlen)
    have hreindex :
        ∑ h ∈ S_k, ∑ h₀ ∈ B,
          ‖∑ n ∈ Finset.Ico
              (max (iterIcoBounds a b h).1 ((iterIcoBounds a b h).1 - h₀))
              (min (iterIcoBounds a b h).2 ((iterIcoBounds a b h).2 - h₀)),
            e (fwdDiff h₀ (iterDiff h φ) n)‖ =
        ∑ h' ∈ Fintype.piFinset (fun _ : Fin (k + 1) => B),
          ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h').1 (iterIcoBounds a b h').2, e (iterDiff h' φ n)‖ := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        rw [Fintype.mem_piFinset]
        intro i
        exact Fin.cases hp.2 (fun j => hp.1 j) i
      · intro p₁ _ p₂ _ heq
        apply Prod.ext
        · ext j
          have := congrFun heq j.succ
          simpa using this
        · have := congrFun heq 0
          simpa using this
      · intro h' hh'
        rw [Fintype.mem_piFinset] at hh'
        refine ⟨(fun j => h' j.succ, h' 0), ?_, ?_⟩
        · rw [Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨fun j => hh' j.succ, hh' 0⟩
        · ext i
          exact Fin.cases rfl (fun _ => rfl) i
      · intro p _
        simp only [iterIcoBounds, iterDiff_succ, Fin.cons_zero, Fin.cons_succ]
    have hexp_ge := two_pow_ge_add_one' k
    have hexp : (2 ^ k - k - 1) * 2 + k = 2 ^ (k + 1) - (k + 1) - 1 := by
      rw [pow_succ]; omega
    have h2pow : 2 ^ k * 2 = 2 ^ (k + 1) := (pow_succ 2 k).symm
    rw [h2pow] at hsq
    calc
      ‖∑ n ∈ Finset.Ico a b, e (φ n)‖ ^ (2 ^ (k + 1))
          ≤ (2 * (N : ℝ)) ^ ((2 ^ k - k - 1) * 2) *
              (∑ h ∈ S_k,
                ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h).1 (iterIcoBounds a b h).2,
                  e (iterDiff h φ n)‖) ^ 2 := hsq
      _ ≤ (2 * (N : ℝ)) ^ ((2 ^ k - k - 1) * 2) *
            ((S_k.card : ℝ) *
              ∑ h ∈ S_k,
                ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h).1 (iterIcoBounds a b h).2,
                  e (iterDiff h φ n)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (2 * (N : ℝ)) ^ ((2 ^ k - k - 1) * 2) *
            ((2 * (N : ℝ)) ^ k *
              ∑ h' ∈ Fintype.piFinset (fun _ : Fin (k + 1) => B),
                ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h').1 (iterIcoBounds a b h').2,
                  e (iterDiff h' φ n)‖) := by
            rw [← hreindex]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hSk_card hstep (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (2 * (N : ℝ)) ^ (2 ^ (k + 1) - (k + 1) - 1) *
            ∑ h' ∈ Fintype.piFinset (fun _ : Fin (k + 1) => B),
              ‖∑ n ∈ Finset.Ico (iterIcoBounds a b h').1 (iterIcoBounds a b h').2,
                e (iterDiff h' φ n)‖ := by
            rw [← mul_assoc, ← pow_add, hexp]

/-! ## 4. Block-of-`q'` Bound for `∑ min(N, 1 / (2 ‖α' t‖))` -/

/-- Shorthand for the capped reciprocal distance-to-integer kernel. -/
noncomputable def weylKernel (N : ℕ) (x : ℝ) : ℝ :=
  if distToInt x = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distToInt x))

lemma weylKernel_nonneg (N : ℕ) (x : ℝ) : 0 ≤ weylKernel N x := by
  unfold weylKernel
  split_ifs with h
  · positivity
  · have hpos : 0 < distToInt x := lt_of_le_of_ne (distToInt_nonneg x) (Ne.symm h)
    exact le_min (Nat.cast_nonneg N) (by positivity)

lemma weylKernel_le_N (N : ℕ) (x : ℝ) : weylKernel N x ≤ (N : ℝ) := by
  unfold weylKernel
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma weylKernel_le_inv (N : ℕ) (x : ℝ) (hx : 0 < distToInt x) :
    weylKernel N x ≤ 1 / (2 * distToInt x) := by
  unfold weylKernel
  rw [if_neg hx.ne']
  exact min_le_right _ _

lemma weylKernel_neg (N : ℕ) (x : ℝ) : weylKernel N (-x) = weylKernel N x := by
  simp [weylKernel, distToInt_neg]

/-- Single block-of-`q'` bound for `weylKernel N (α' * (t₀ + s))`. -/
lemma sum_weylKernel_block_le (N D₀ : ℕ) {q' : ℕ} (hq' : 1 ≤ q') (a' : ℤ)
    (hcop : a'.natAbs.Coprime q') (α' : ℝ)
    (happrox : |α' - (a' : ℝ) / (q' : ℝ)| ≤ (D₀ : ℝ) / ((q' : ℝ) ^ 2)) (t₀ : ℕ) :
    ∑ s ∈ Finset.range q', weylKernel N (α' * ((t₀ + s : ℕ) : ℝ)) ≤
      (2 * (D₀ : ℝ) + 3) * (N : ℝ) +
      (q' : ℝ) * ∑ k ∈ Finset.Icc 1 q', (1 : ℝ) / (k : ℝ) := by
  have hq'_pos : 0 < q' := by omega
  have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  set r₀ : ℤ := Int.floor ((q' : ℝ) * ((t₀ : ℝ) * α'))
  set θ₀ : ℝ := (q' : ℝ) * ((t₀ : ℝ) * α') - (r₀ : ℝ)
  have hθ₀_nonneg : 0 ≤ θ₀ := sub_nonneg.mpr (Int.floor_le _)
  have hθ₀_lt : θ₀ < 1 := by
    have := Int.lt_floor_add_one ((q' : ℝ) * ((t₀ : ℝ) * α'))
    linarith
  -- Bijection s ↦ ((r₀ + s * a') % q').toNat on Finset.range q'
  let uMap : ℕ → ℕ := fun s => ((r₀ + (s : ℤ) * a') % (q' : ℤ)).toNat
  have huMap_lt : ∀ s : ℕ, uMap s < q' := by
    intro s
    have hnn : 0 ≤ (r₀ + (s : ℤ) * a') % (q' : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq'_pos.ne')
    have hlt : (r₀ + (s : ℤ) * a') % (q' : ℤ) < (q' : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hq'_pos)
    dsimp only [uMap]
    omega
  have huMap_inj : Set.InjOn uMap (Finset.range q' : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
    have hnn₁ : 0 ≤ (r₀ + (s₁ : ℤ) * a') % (q' : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq'_pos.ne')
    have hnn₂ : 0 ≤ (r₀ + (s₂ : ℤ) * a') % (q' : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq'_pos.ne')
    have hmod_eq : (r₀ + (s₁ : ℤ) * a') % (q' : ℤ) = (r₀ + (s₂ : ℤ) * a') % (q' : ℤ) := by
      have : ((uMap s₁ : ℕ) : ℤ) = ((uMap s₂ : ℕ) : ℤ) := by exact_mod_cast heq
      rwa [Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂] at this
    have hdvd : (q' : ℤ) ∣ ((s₁ : ℤ) - (s₂ : ℤ)) * a' := by
      have h1 : (q' : ℤ) ∣ ((r₀ + (s₁ : ℤ) * a') - (r₀ + (s₂ : ℤ) * a')) :=
        Int.modEq_iff_dvd.mp hmod_eq.symm
      have heq' : (r₀ + (s₁ : ℤ) * a') - (r₀ + (s₂ : ℤ) * a') = ((s₁ : ℤ) - (s₂ : ℤ)) * a' := by ring
      rwa [heq'] at h1
    have hdvd_nat : q' ∣ ((s₁ : ℤ) - (s₂ : ℤ)).natAbs * a'.natAbs := by
      have := Int.natCast_dvd.mp hdvd
      rwa [Int.natAbs_mul] at this
    have hdvd_sub : q' ∣ ((s₁ : ℤ) - (s₂ : ℤ)).natAbs :=
      hcop.symm.dvd_of_dvd_mul_right hdvd_nat
    have hlt_sub : ((s₁ : ℤ) - (s₂ : ℤ)).natAbs < q' := by omega
    have hzero : ((s₁ : ℤ) - (s₂ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hlt_sub
    omega
  -- Distance bound for each s ∈ range q' in terms of u = uMap s
  have hterm_bound : ∀ s ∈ Finset.range q',
      weylKernel N (α' * ((t₀ + s : ℕ) : ℝ)) ≤
        let u := uMap s
        let v := min u (q' - u)
        if v ≤ D₀ + 1 then (N : ℝ) else (q' : ℝ) / (2 * ((v - (D₀ + 1) : ℕ) : ℝ)) := by
    intro s hs
    rw [Finset.mem_range] at hs
    dsimp only
    set u := uMap s
    set v := min u (q' - u)
    by_cases hv : v ≤ D₀ + 1
    · rw [if_pos hv]
      exact weylKernel_le_N N _
    · rw [if_neg hv]
      have hnn : 0 ≤ (r₀ + (s : ℤ) * a') % (q' : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast hq'_pos.ne')
      have hu_eq : (u : ℤ) = (r₀ + (s : ℤ) * a') % (q' : ℤ) := Int.toNat_of_nonneg hnn
      set qquot : ℤ := (r₀ + (s : ℤ) * a') / (q' : ℤ)
      have hdiv_mod : r₀ + (s : ℤ) * a' = (q' : ℤ) * qquot + (u : ℤ) := by
        rw [hu_eq]
        have := Int.emod_add_mul_ediv (r₀ + (s : ℤ) * a') (q' : ℤ)
        linarith
      set δ : ℝ := (s : ℝ) * (α' - (a' : ℝ) / (q' : ℝ))
      have hδ_abs : |δ| ≤ (D₀ : ℝ) / (q' : ℝ) := by
        have hs_le : (s : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hs.le
        calc
          |δ| = (s : ℝ) * |α' - (a' : ℝ) / (q' : ℝ)| := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
          _ ≤ (q' : ℝ) * ((D₀ : ℝ) / (q' : ℝ) ^ 2) :=
                mul_le_mul hs_le happrox (abs_nonneg _) hq'_posR.le
          _ = (D₀ : ℝ) / (q' : ℝ) := by field_simp [hq'_posR.ne']
      have harg_eq : α' * ((t₀ + s : ℕ) : ℝ) =
          (u : ℝ) / (q' : ℝ) + (θ₀ / (q' : ℝ) + δ) + (qquot : ℝ) := by
        have hdmR : (r₀ : ℝ) + (s : ℝ) * (a' : ℝ) = (q' : ℝ) * (qquot : ℝ) + (u : ℝ) := by
          exact_mod_cast hdiv_mod
        push_cast
        have : α' * ((t₀ : ℝ) + (s : ℝ)) =
            ((r₀ : ℝ) + θ₀) / (q' : ℝ) + (s : ℝ) * ((a' : ℝ) / (q' : ℝ)) + δ := by
          simp only [θ₀, δ]
          field_simp [hq'_posR.ne']
          ring
        rw [this]
        field_simp [hq'_posR.ne']
        linarith
      have hdist_u : distToInt ((u : ℝ) / (q' : ℝ)) = (v : ℝ) / (q' : ℝ) := by
        have hu_lt : u < q' := huMap_lt s
        by_cases h2u : 2 * u ≤ q'
        · have hv_eq : v = u := Nat.min_eq_left (by omega)
          rw [hv_eq]
          have hle_half : (u : ℝ) / (q' : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hq'_posR (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast (by omega : u * 2 ≤ 1 * q')
          have h1 : distToInt ((u : ℝ) / (q' : ℝ)) ≤ (u : ℝ) / (q' : ℝ) := by
            simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) / (q' : ℝ))] using
              distToInt_le_abs ((u : ℝ) / (q' : ℝ))
          have h2 : (u : ℝ) / (q' : ℝ) ≤ distToInt ((u : ℝ) / (q' : ℝ)) := by
            unfold distToInt
            set k := round ((u : ℝ) / (q' : ℝ))
            rcases lt_trichotomy k 0 with hk | hk | hk
            · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
              have huq : (0 : ℝ) ≤ (u : ℝ) / (q' : ℝ) := by positivity
              have : 0 ≤ (u : ℝ) / (q' : ℝ) - (k : ℝ) := by linarith
              rw [abs_of_nonneg this]
              linarith
            · rw [hk, Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
            · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
              have : (u : ℝ) / (q' : ℝ) - (k : ℝ) ≤ 0 := by linarith
              rw [abs_of_nonpos this]
              linarith
          exact le_antisymm h1 h2
        · have hv_eq : v = q' - u := Nat.min_eq_right (by omega)
          rw [hv_eq]
          have hsub1 : (u : ℝ) / (q' : ℝ) - 1 = -(((q' - u : ℕ) : ℝ) / (q' : ℝ)) := by
            have huR : (u : ℝ) + ((q' - u : ℕ) : ℝ) = (q' : ℝ) := by
              exact_mod_cast Nat.add_sub_of_le hu_lt.le
            field_simp [hq'_posR.ne']
            linarith
          have hshift : distToInt ((u : ℝ) / (q' : ℝ)) = distToInt (((q' - u : ℕ) : ℝ) / (q' : ℝ)) := by
            rw [← distToInt_sub_int ((u : ℝ) / (q' : ℝ)) 1, Int.cast_one, hsub1, distToInt_neg]
          rw [hshift]
          have hle_half : ((q' - u : ℕ) : ℝ) / (q' : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hq'_posR (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast (by omega : (q' - u) * 2 ≤ 1 * q')
          have h1 : distToInt (((q' - u : ℕ) : ℝ) / (q' : ℝ)) ≤ ((q' - u : ℕ) : ℝ) / (q' : ℝ) := by
            simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((q' - u : ℕ) : ℝ) / (q' : ℝ))] using
              distToInt_le_abs (((q' - u : ℕ) : ℝ) / (q' : ℝ))
          have h2 : ((q' - u : ℕ) : ℝ) / (q' : ℝ) ≤ distToInt (((q' - u : ℕ) : ℝ) / (q' : ℝ)) := by
            unfold distToInt
            set k := round (((q' - u : ℕ) : ℝ) / (q' : ℝ))
            rcases lt_trichotomy k 0 with hk | hk | hk
            · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
              have huq : (0 : ℝ) ≤ ((q' - u : ℕ) : ℝ) / (q' : ℝ) := by positivity
              have : 0 ≤ ((q' - u : ℕ) : ℝ) / (q' : ℝ) - (k : ℝ) := by linarith
              rw [abs_of_nonneg this]
              linarith
            · rw [hk, Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
            · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
              have : ((q' - u : ℕ) : ℝ) / (q' : ℝ) - (k : ℝ) ≤ 0 := by linarith
              rw [abs_of_nonpos this]
              linarith
          exact le_antisymm h1 h2
      have hpert : distToInt (θ₀ / (q' : ℝ) + δ) ≤ ((D₀ : ℝ) + 1) / (q' : ℝ) := by
        calc
          distToInt (θ₀ / (q' : ℝ) + δ) ≤ |θ₀ / (q' : ℝ) + δ| := distToInt_le_abs _
          _ ≤ |θ₀ / (q' : ℝ)| + |δ| := abs_add_le _ _
          _ ≤ 1 / (q' : ℝ) + (D₀ : ℝ) / (q' : ℝ) := by
                have hθ : |θ₀ / (q' : ℝ)| ≤ 1 / (q' : ℝ) := by
                  rw [abs_of_nonneg (by positivity)]
                  exact div_le_div_of_nonneg_right hθ₀_lt.le hq'_posR.le
                linarith
          _ = ((D₀ : ℝ) + 1) / (q' : ℝ) := by ring
      have htri : distToInt ((u : ℝ) / (q' : ℝ)) ≤
          distToInt (α' * ((t₀ + s : ℕ) : ℝ)) + distToInt (θ₀ / (q' : ℝ) + δ) := by
        have h1 : (u : ℝ) / (q' : ℝ) =
            (α' * ((t₀ + s : ℕ) : ℝ) - (qquot : ℝ)) - (θ₀ / (q' : ℝ) + δ) := by linarith
        rw [h1]
        have h2 := distToInt_sub_le (α' * ((t₀ + s : ℕ) : ℝ) - (qquot : ℝ)) (θ₀ / (q' : ℝ) + δ)
        rwa [distToInt_sub_int] at h2
      have hdist_lower : (((v - (D₀ + 1) : ℕ) : ℝ)) / (q' : ℝ) ≤
          distToInt (α' * ((t₀ + s : ℕ) : ℝ)) := by
        have hsubR : ((v - (D₀ + 1) : ℕ) : ℝ) = (v : ℝ) - ((D₀ : ℝ) + 1) := by
          have : D₀ + 1 ≤ v := by omega
          have hnat : (v - (D₀ + 1)) + (D₀ + 1) = v := Nat.sub_add_cancel this
          have hR : ((v - (D₀ + 1) : ℕ) : ℝ) + ((D₀ + 1 : ℕ) : ℝ) = (v : ℝ) := by
            exact_mod_cast hnat
          push_cast at hR
          linarith
        rw [hsubR, sub_div]
        rw [hdist_u] at htri
        linarith
      have hsub_pos : (0 : ℝ) < ((v - (D₀ + 1) : ℕ) : ℝ) := by
        have : 1 ≤ v - (D₀ + 1) := by omega
        exact_mod_cast this
      have hdist_pos : 0 < distToInt (α' * ((t₀ + s : ℕ) : ℝ)) :=
        lt_of_lt_of_le (div_pos hsub_pos hq'_posR) hdist_lower
      calc
        weylKernel N (α' * ((t₀ + s : ℕ) : ℝ))
            ≤ 1 / (2 * distToInt (α' * ((t₀ + s : ℕ) : ℝ))) := weylKernel_le_inv N _ hdist_pos
        _ ≤ 1 / (2 * ((((v - (D₀ + 1) : ℕ) : ℝ)) / (q' : ℝ))) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (q' : ℝ) / (2 * ((v - (D₀ + 1) : ℕ) : ℝ)) := by field_simp [hq'_posR.ne']
  -- Sum the upper bound over s ∈ range q' by reindexing along the injective map uMap into range q'
  let f : ℕ → ℝ := fun u =>
    let v := min u (q' - u)
    if v ≤ D₀ + 1 then (N : ℝ) else (q' : ℝ) / (2 * ((v - (D₀ + 1) : ℕ) : ℝ))
  have hf_nonneg : ∀ u : ℕ, 0 ≤ f u := by
    intro u
    dsimp only [f]
    split_ifs <;> positivity
  have hsum_u : ∑ s ∈ Finset.range q', weylKernel N (α' * ((t₀ + s : ℕ) : ℝ)) ≤
      ∑ u ∈ Finset.range q', f u := by
    calc
      ∑ s ∈ Finset.range q', weylKernel N (α' * ((t₀ + s : ℕ) : ℝ))
          ≤ ∑ s ∈ Finset.range q', f (uMap s) := Finset.sum_le_sum hterm_bound
      _ = ∑ u ∈ (Finset.range q').image uMap, f u :=
            (Finset.sum_image (fun x hx y hy hxy => huMap_inj hx hy hxy)).symm
      _ ≤ ∑ u ∈ Finset.range q', f u := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hf_nonneg u)
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
            exact Finset.mem_range.mpr (huMap_lt s)
  -- Split ∑ u ∈ range q', f u into small v ≤ D₀ + 1 and large v > D₀ + 1
  have hsplit : ∑ u ∈ Finset.range q', f u =
      (∑ u ∈ (Finset.range q').filter (fun u => min u (q' - u) ≤ D₀ + 1), (N : ℝ)) +
      (∑ u ∈ (Finset.range q').filter (fun u => ¬ min u (q' - u) ≤ D₀ + 1),
        (q' : ℝ) / (2 * ((min u (q' - u) - (D₀ + 1) : ℕ) : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q') (fun u => min u (q' - u) ≤ D₀ + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      dsimp only [f]
      rw [if_pos (Finset.mem_filter.mp hu).2]
    · refine Finset.sum_congr rfl fun u hu => ?_
      dsimp only [f]
      rw [if_neg (Finset.mem_filter.mp hu).2]
  have hsmall_card :
      ((Finset.range q').filter (fun u => min u (q' - u) ≤ D₀ + 1)).card ≤ 2 * D₀ + 3 := by
    have hsub : (Finset.range q').filter (fun u => min u (q' - u) ≤ D₀ + 1) ⊆
        Finset.range (D₀ + 2) ∪ Finset.Ico (q' - (D₀ + 1)) q' := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hu ⊢
      rcases le_or_gt u (D₀ + 1) with hle | hgt
      · left; omega
      · right
        have : q' - u ≤ D₀ + 1 := by omega
        omega
    calc
      ((Finset.range q').filter (fun u => min u (q' - u) ≤ D₀ + 1)).card
          ≤ (Finset.range (D₀ + 2) ∪ Finset.Ico (q' - (D₀ + 1)) q').card := Finset.card_le_card hsub
      _ ≤ (Finset.range (D₀ + 2)).card + (Finset.Ico (q' - (D₀ + 1)) q').card :=
            Finset.card_union_le _ _
      _ = (D₀ + 2) + (q' - (q' - (D₀ + 1))) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ 2 * D₀ + 3 := by omega
  have hsmall_sum :
      ∑ _u ∈ (Finset.range q').filter (fun u => min u (q' - u) ≤ D₀ + 1), (N : ℝ) ≤
        (2 * (D₀ : ℝ) + 3) * (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (((Finset.range q').filter (fun u => min u (q' - u) ≤ D₀ + 1)).card : ℝ) ≤
        2 * (D₀ : ℝ) + 3 := by exact_mod_cast hsmall_card
    exact mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg N)
  have hlarge_sum :
      ∑ u ∈ (Finset.range q').filter (fun u => ¬ min u (q' - u) ≤ D₀ + 1),
        (q' : ℝ) / (2 * ((min u (q' - u) - (D₀ + 1) : ℕ) : ℝ)) ≤
      (q' : ℝ) * ∑ k ∈ Finset.Icc 1 q', (1 : ℝ) / (k : ℝ) := by
    -- Split into u ≤ q' / 2 (where min u (q' - u) = u) and u > q' / 2 (where min u (q' - u) = q' - u)
    set L := (Finset.range q').filter (fun u => ¬ min u (q' - u) ≤ D₀ + 1)
    have hL_split := (Finset.sum_filter_add_sum_filter_not L (fun u => u ≤ q' - u)
      (fun u => (q' : ℝ) / (2 * ((min u (q' - u) - (D₀ + 1) : ℕ) : ℝ)))).symm
    rw [hL_split]
    have hhalf1 :
        ∑ u ∈ L.filter (fun u => u ≤ q' - u),
          (q' : ℝ) / (2 * ((min u (q' - u) - (D₀ + 1) : ℕ) : ℝ)) ≤
        ((q' : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 q', (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      have hinj : Set.InjOn (fun u => u - (D₀ + 1)) (L.filter (fun u => u ≤ q' - u) : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
        have h1 : D₀ + 1 < u₁ := by omega
        have h2 : D₀ + 1 < u₂ := by omega
        omega
      have hre : ∑ u ∈ L.filter (fun u => u ≤ q' - u),
            (q' : ℝ) / (2 * ((min u (q' - u) - (D₀ + 1) : ℕ) : ℝ)) =
          ∑ k ∈ (L.filter (fun u => u ≤ q' - u)).image (fun u => u - (D₀ + 1)),
            ((q' : ℝ) / 2) * ((1 : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [L, Finset.mem_filter] at hu
        rw [Nat.min_eq_left hu.2]
        ring
      rw [hre]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hu ⊢
      omega
    have hhalf2 :
        ∑ u ∈ L.filter (fun u => ¬ u ≤ q' - u),
          (q' : ℝ) / (2 * ((min u (q' - u) - (D₀ + 1) : ℕ) : ℝ)) ≤
        ((q' : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 q', (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      have hinj : Set.InjOn (fun u => (q' - u) - (D₀ + 1))
          (L.filter (fun u => ¬ u ≤ q' - u) : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
        have h1 : D₀ + 1 < q' - u₁ := by omega
        have h2 : D₀ + 1 < q' - u₂ := by omega
        omega
      have hre : ∑ u ∈ L.filter (fun u => ¬ u ≤ q' - u),
            (q' : ℝ) / (2 * ((min u (q' - u) - (D₀ + 1) : ℕ) : ℝ)) =
          ∑ k ∈ (L.filter (fun u => ¬ u ≤ q' - u)).image (fun u => (q' - u) - (D₀ + 1)),
            ((q' : ℝ) / 2) * ((1 : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [L, Finset.mem_filter] at hu
        rw [Nat.min_eq_right (le_of_not_ge hu.2)]
        ring
      rw [hre]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hu ⊢
      omega
    linarith
  linarith

/-- Total sum over `1 ≤ t ≤ X` of `weylKernel N (α' * t)` by partitioning into blocks of size `q'`. -/
lemma sum_weylKernel_Icc_le (N X D₀ : ℕ) {q' : ℕ} (hq' : 1 ≤ q') (a' : ℤ)
    (hcop : a'.natAbs.Coprime q') (α' : ℝ)
    (happrox : |α' - (a' : ℝ) / (q' : ℝ)| ≤ (D₀ : ℝ) / ((q' : ℝ) ^ 2)) :
    ∑ t ∈ Finset.Icc 1 X, weylKernel N (α' * (t : ℝ)) ≤
      ((X : ℝ) / (q' : ℝ) + 1) *
        ((2 * (D₀ : ℝ) + 3) * (N : ℝ) +
          (q' : ℝ) * ∑ k ∈ Finset.Icc 1 q', (1 : ℝ) / (k : ℝ)) := by
  have hq'_pos : 0 < q' := by omega
  have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  set B := X / q' + 1
  have hcover : Finset.Icc 1 X ⊆
      (Finset.range B).biUnion (fun b => (Finset.range q').image (fun s => 1 + b * q' + s)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_biUnion]
    refine ⟨(t - 1) / q', Finset.mem_range.mpr ?_, ?_⟩
    · have : (t - 1) / q' ≤ X / q' := Nat.div_le_div_right (by omega)
      omega
    · rw [Finset.mem_image]
      refine ⟨(t - 1) % q', Finset.mem_range.mpr (Nat.mod_lt _ hq'_pos), ?_⟩
      have := Nat.div_add_mod (t - 1) q'
      have hmul : (t - 1) / q' * q' = q' * ((t - 1) / q') := Nat.mul_comm _ _
      omega
  set M_block : ℝ := (2 * (D₀ : ℝ) + 3) * (N : ℝ) +
      (q' : ℝ) * ∑ k ∈ Finset.Icc 1 q', (1 : ℝ) / (k : ℝ)
  have hM_nonneg : 0 ≤ M_block := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 q', (1 : ℝ) / (k : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hB_le : (B : ℝ) ≤ (X : ℝ) / (q' : ℝ) + 1 := by
    have hdiv : ((X / q' : ℕ) : ℝ) ≤ (X : ℝ) / (q' : ℝ) := by
      rw [le_div_iff₀ hq'_posR]
      exact_mod_cast Nat.div_mul_le_self X q'
    simp only [B, Nat.cast_add, Nat.cast_one]
    linarith
  have hbiUnion_le : ∀ s : Finset ℕ,
      ∑ t ∈ s.biUnion (fun b => (Finset.range q').image (fun k => 1 + b * q' + k)),
        weylKernel N (α' * (t : ℝ)) ≤
      ∑ b ∈ s, ∑ t ∈ (Finset.range q').image (fun k => 1 + b * q' + k),
        weylKernel N (α' * (t : ℝ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion := Finset.sum_union_inter
        (s₁ := (Finset.range q').image (fun k => 1 + a * q' + k))
        (s₂ := s.biUnion (fun b => (Finset.range q').image (fun k => 1 + b * q' + k)))
        (f := fun t => weylKernel N (α' * (t : ℝ)))
      have hinter : 0 ≤ ∑ t ∈ ((Finset.range q').image (fun k => 1 + a * q' + k)) ∩
          (s.biUnion (fun b => (Finset.range q').image (fun k => 1 + b * q' + k))),
          weylKernel N (α' * (t : ℝ)) :=
        Finset.sum_nonneg fun _ _ => weylKernel_nonneg N _
      linarith
  calc
    ∑ t ∈ Finset.Icc 1 X, weylKernel N (α' * (t : ℝ))
        ≤ ∑ t ∈ (Finset.range B).biUnion
              (fun b => (Finset.range q').image (fun s => 1 + b * q' + s)),
            weylKernel N (α' * (t : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => weylKernel_nonneg N _
    _ ≤ ∑ b ∈ Finset.range B,
          ∑ t ∈ (Finset.range q').image (fun s => 1 + b * q' + s),
            weylKernel N (α' * (t : ℝ)) := hbiUnion_le (Finset.range B)
    _ ≤ ∑ b ∈ Finset.range B,
          ∑ s ∈ Finset.range q', weylKernel N (α' * ((1 + b * q' + s : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Finset.sum_image]
          intro s₁ _ s₂ _ h
          dsimp only at h
          omega
    _ ≤ ∑ _b ∈ Finset.range B, M_block :=
          Finset.sum_le_sum fun b _ => sum_weylKernel_block_le N D₀ hq' a' hcop α' happrox (1 + b * q')
    _ = (B : ℝ) * M_block := by simp
    _ ≤ ((X : ℝ) / (q' : ℝ) + 1) * M_block := mul_le_mul_of_nonneg_right hB_le hM_nonneg

/-! ## 5. Abel Summation Transfer & Minor-Arc Decay Theorem -/

/-- Abel summation transfers any uniform bound on unweighted prefix sums `∑_{n < m'} e(α P(n))`
to the gap-weighted exponential sum `muHat`. -/
lemma norm_weighted_sum_le_abel (P : NormalizedPoly) {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hpref : ∀ m' : ℕ, m' ≤ N → ‖∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ))‖ ≤ B) :
    ‖((P.evalNat N : ℂ)⁻¹) *
        ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (α * (P.evalNat n : ℝ))‖ ≤
      2 * (P.deg : ℝ) / (N : ℝ) * B := by
  set T := P.evalNat N
  have hT_pos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) (P.evalNat_strictMono (by omega : 0 < N))
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  set g : ℕ → ℂ := fun n => e (α * (P.evalNat n : ℝ))
  set φ : ℕ → ℂ := fun n => (P.gap n : ℂ)
  have hcomm : ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (α * (P.evalNat n : ℝ)) =
      ∑ n ∈ Finset.range N, g n * φ n :=
    Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [hcomm, abel_summation_range g φ N (by omega), norm_mul, norm_inv, Complex.norm_natCast]
  have hphi_last : ‖φ (N - 1)‖ = (P.gap (N - 1) : ℝ) := by simp [φ]
  have hphi_diff : ∀ n ∈ Finset.range (N - 1),
      ‖φ (n + 1) - φ n‖ = (P.gap (n + 1) : ℝ) - (P.gap n : ℝ) := by
    intro n _
    have hmono : (P.gap n : ℝ) ≤ (P.gap (n + 1) : ℝ) := by
      exact_mod_cast P.gap_mono (Nat.le_succ n)
    have hsub : φ (n + 1) - φ n = (((P.gap (n + 1) : ℝ) - (P.gap n : ℝ) : ℝ) : ℂ) := by
      simp only [φ]; push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have htele : ∑ n ∈ Finset.range (N - 1), ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) =
      (P.gap (N - 1) : ℝ) - (P.gap 0 : ℝ) :=
    Finset.sum_range_sub (fun n => (P.gap n : ℝ)) (N - 1)
  have habel : ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1) -
      ∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ ≤
      2 * (P.gap (N - 1) : ℝ) * B := by
    have h1 : ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1)‖ ≤ (P.gap (N - 1) : ℝ) * B := by
      rw [norm_mul, hphi_last]
      calc
        ‖∑ n ∈ Finset.range N, g n‖ * (P.gap (N - 1) : ℝ)
            ≤ B * (P.gap (N - 1) : ℝ) := mul_le_mul_of_nonneg_right (hpref N le_rfl) (Nat.cast_nonneg _)
        _ = (P.gap (N - 1) : ℝ) * B := mul_comm _ _
    have h2 : ‖∑ n ∈ Finset.range (N - 1),
          (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ ≤
        (P.gap (N - 1) : ℝ) * B := by
      calc
        ‖∑ n ∈ Finset.range (N - 1),
            (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖
            ≤ ∑ n ∈ Finset.range (N - 1),
                ‖(∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range (N - 1),
              ‖∑ k ∈ Finset.range (n + 1), g k‖ * ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) := by
              refine Finset.sum_congr rfl fun n hn => by rw [norm_mul, hphi_diff n hn]
        _ ≤ ∑ n ∈ Finset.range (N - 1), B * ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [Finset.mem_range] at hn
              have hmono : (0 : ℝ) ≤ (P.gap (n + 1) : ℝ) - (P.gap n : ℝ) := by
                have : (P.gap n : ℝ) ≤ (P.gap (n + 1) : ℝ) := by
                  exact_mod_cast P.gap_mono (Nat.le_succ n)
                linarith
              exact mul_le_mul_of_nonneg_right (hpref (n + 1) (by omega)) hmono
        _ = B * ∑ n ∈ Finset.range (N - 1), ((P.gap (n + 1) : ℝ) - (P.gap n : ℝ)) := by
              rw [← Finset.mul_sum]
        _ = B * ((P.gap (N - 1) : ℝ) - (P.gap 0 : ℝ)) := by rw [htele]
        _ ≤ B * (P.gap (N - 1) : ℝ) := by
              have h0 : (0 : ℝ) ≤ (P.gap 0 : ℝ) := Nat.cast_nonneg _
              nlinarith
        _ = (P.gap (N - 1) : ℝ) * B := mul_comm _ _
    calc
      ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1) -
          ∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖
          ≤ ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1)‖ +
            ‖∑ n ∈ Finset.range (N - 1),
              (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖ := norm_sub_le _ _
      _ ≤ 2 * (P.gap (N - 1) : ℝ) * B := by linarith
  have hgap_T : (P.gap (N - 1) : ℝ) / (T : ℝ) ≤ (P.deg : ℝ) / (N : ℝ) := by
    have h := P.mul_gap_pred_le_deg_mul_evalNat N (by omega)
    have hR : (N : ℝ) * (P.gap (N - 1) : ℝ) ≤ (P.deg : ℝ) * (T : ℝ) := by exact_mod_cast h
    rw [div_le_div_iff₀ hT_posR hN_posR]
    linarith
  calc
    (T : ℝ)⁻¹ * ‖(∑ n ∈ Finset.range N, g n) * φ (N - 1) -
        ∑ n ∈ Finset.range (N - 1), (∑ k ∈ Finset.range (n + 1), g k) * (φ (n + 1) - φ n)‖
        ≤ (T : ℝ)⁻¹ * (2 * (P.gap (N - 1) : ℝ) * B) :=
          mul_le_mul_of_nonneg_left habel (inv_nonneg.mpr hT_posR.le)
    _ = 2 * ((P.gap (N - 1) : ℝ) / (T : ℝ)) * B := by ring
    _ ≤ 2 * ((P.deg : ℝ) / (N : ℝ)) * B := by gcongr
    _ = 2 * (P.deg : ℝ) / (N : ℝ) * B := by ring

/-- Main minor-arc theorem: for any `NormalizedPoly` `P` of degree `d ≥ 2`, there exists a
constant `C_min ≥ 0` (depending only on `P`) such that for all `m ≥ 2`, `N = m^8`, `M = m^4`,
`Q = N^(d - 1) * M`, and all `α : ℝ`, `r : ℚ` with `M < r.den`, `r.den ≤ Q`, and
`|α - r| ≤ 1 / ((Q + 1) * r.den)`,
`‖(1 / P(N)) ∑_{n < N} gap(n) e(α P(n))‖^(2^(d - 1)) ≤ C_min / m^2`. -/
theorem minor_arc_bound (P : NormalizedPoly) :
    ∃ C_min : ℝ, 0 ≤ C_min ∧
      ∀ (m : ℕ), 2 ≤ m →
        let N := m ^ 8
        let M := m ^ 4
        let Q := N ^ (P.deg - 1) * M
        ∀ (α : ℝ) (r : ℚ), M < r.den → r.den ≤ Q →
          |α - (r : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (r.den : ℝ)) →
          ‖((P.evalNat N : ℂ)⁻¹) *
              ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (α * (P.evalNat n : ℝ))‖ ^
              (2 ^ (P.deg - 1)) ≤
            C_min / (m : ℝ) ^ 2 := by
  set d := P.deg
  set k := d - 1
  have hd : 2 ≤ d := P.hdeg
  have hk : 1 ≤ k := by omega
  set D₀ : ℕ := Nat.factorial d * P.leadCoeff
  have hD₀_pos : 1 ≤ D₀ := Nat.mul_pos (Nat.factorial_pos d) P.leadCoeff_pos
  set C_div : ℕ := ((8 * k * k) ^ (8 * k * k)) ^ (2 ^ (8 * k * k))
  set C_blk : ℝ := (2 * (D₀ : ℝ) + 3) * (D₀ : ℝ) + (8 * (d : ℝ) + 1) +
      (2 * (D₀ : ℝ) + 3) + (8 * (d : ℝ) + 1)
  set C_weyl : ℝ := (2 : ℝ) ^ (2 ^ k - d) *
      (((k : ℝ) * (2 : ℝ) ^ (k - 1)) + (2 : ℝ) ^ k * ((C_div : ℝ) * C_blk))
  set C_min : ℝ := (2 * (d : ℝ)) ^ (2 ^ k) * C_weyl
  refine ⟨C_min, by positivity, ?_⟩
  intro m hm N M Q α r hr_gt hr_le happrox
  have hm_pos : 1 ≤ m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_ge2 : 2 ≤ N := by
    have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left hm 8
    omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : 1 ≤ M := Nat.one_le_pow 4 m (by omega)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
  -- Reduce D₀ * r to lowest terms a' / q'
  set q := r.den
  set a := r.num
  have hcop_a : a.natAbs.Coprime q := r.reduced
  set g := Nat.gcd D₀ q
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q (by omega)
  have hg_dvd_D₀ : g ∣ D₀ := Nat.gcd_dvd_left D₀ q
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right D₀ q
  set q' := q / g
  set a' : ℤ := ((D₀ / g : ℕ) : ℤ) * a
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
  have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hq'_le_q : q' ≤ q := Nat.div_le_self q g
  have hq'_le_Q : q' ≤ Q := hq'_le_q.trans hr_le
  have hcop_a' : a'.natAbs.Coprime q' := by
    have hcop1 : (D₀ / g).Coprime (q / g) := Nat.coprime_div_gcd_div_gcd (by omega)
    have hcop2 : a.natAbs.Coprime (q / g) := hcop_a.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_q)
    have habs : a'.natAbs = (D₀ / g) * a.natAbs := by
      simp only [a', Int.natAbs_mul, Int.natAbs_natCast]
    rw [habs]
    exact hcop1.mul_left hcop2
  have hrat_eq : (a' : ℝ) / (q' : ℝ) = (D₀ : ℝ) * (r : ℝ) := by
    have hr_eq : (r : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def r
    rw [hr_eq]
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hD₀_eq : (D₀ : ℝ) = (g : ℝ) * ((D₀ / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_D₀).symm
    have hq_eq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q).symm
    have ha'_cast : (a' : ℝ) = ((D₀ / g : ℕ) : ℝ) * (a : ℝ) := by
      simp only [a', Int.cast_mul, Int.cast_natCast]
    rw [ha'_cast, hD₀_eq, hq_eq]
    field_simp [hg_ne, hq'_posR.ne']
  have happrox' : |(D₀ : ℝ) * α - (a' : ℝ) / (q' : ℝ)| ≤ (D₀ : ℝ) / ((q' : ℝ) ^ 2) := by
    rw [hrat_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg D₀)]
    have h1 : |α - (r : ℝ)| ≤ 1 / ((q' : ℝ) ^ 2) := by
      have hq'q : (q' : ℝ) ^ 2 ≤ ((Q : ℝ) + 1) * (q : ℝ) := by
        have h1' : (q' : ℝ) ≤ (Q : ℝ) + 1 := by
          have : (q' : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq'_le_Q
          linarith
        have h2' : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'_le_q
        nlinarith
      exact happrox.trans (one_div_le_one_div_of_le (by positivity) hq'q)
    calc
      (D₀ : ℝ) * |α - (r : ℝ)| ≤ (D₀ : ℝ) * (1 / ((q' : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D₀)
      _ = (D₀ : ℝ) / ((q' : ℝ) ^ 2) := by ring
  have hinv_q'_le : (1 : ℝ) / (q' : ℝ) ≤ (D₀ : ℝ) / (M : ℝ) := by
    have hg_le_D₀ : g ≤ D₀ := Nat.le_of_dvd (by omega) hg_dvd_D₀
    have hq_le : q ≤ D₀ * q' := by
      have hq_eq : q = g * q' := (Nat.mul_div_cancel' hg_dvd_q).symm
      rw [hq_eq]
      exact Nat.mul_le_mul_right q' hg_le_D₀
    have hM_le : M ≤ D₀ * q' := le_trans hr_gt.le hq_le
    rw [div_le_div_iff₀ hq'_posR hM_posR]
    exact_mod_cast (by linarith : 1 * M ≤ D₀ * q')
  -- Bound the kernel sum ∑_{t=1}^{N^k} weylKernel N (D₀ * α * t)
  have hharm : ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ) ≤ (8 * (d : ℝ) + 1) * (m : ℝ) := by
    have hq'_pow : q' ≤ m ^ (8 * d) := by
      calc
        q' ≤ Q := hq'_le_Q
        _ = (m ^ 8) ^ (d - 1) * m ^ 4 := rfl
        _ = m ^ (8 * (d - 1) + 4) := by rw [← pow_mul, ← pow_add]
        _ ≤ m ^ (8 * d) := Nat.pow_le_pow_right hm_pos (by omega)
    have h1 := harmonic_le_mul_of_le_pow hq'_pow
    have h1' : (8 * (d : ℝ)) * (m : ℝ) + 1 ≤ (8 * (d : ℝ) + 1) * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith
    have hcast : ((8 * d * m : ℕ) : ℝ) = (8 * (d : ℝ)) * (m : ℝ) := by push_cast; ring
    rw [Nat.cast_mul] at h1
    push_cast at h1
    linarith
  have hker_sum :
      ∑ t ∈ Finset.Icc 1 (N ^ k), weylKernel N (((D₀ : ℝ) * α) * (t : ℝ)) ≤
        C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by
    have hbase := sum_weylKernel_Icc_le N (N ^ k) D₀ hq'_pos a' hcop_a' ((D₀ : ℝ) * α) happrox'
    have hM_eq : (M : ℝ) = (m : ℝ) ^ 4 := by simp [M]
    have hN_eq : (N : ℝ) = (m : ℝ) ^ 8 := by simp [N]
    have hQ_eq : (Q : ℝ) = (N : ℝ) ^ k * (M : ℝ) := by simp [Q, k]
    have hNk_mul_N : (N : ℝ) ^ k * (N : ℝ) = (N : ℝ) ^ d := by
      rw [← pow_succ]
      congr 1; omega
    have h1 : ((N ^ k : ℕ) : ℝ) / (q' : ℝ) * ((2 * (D₀ : ℝ) + 3) * (N : ℝ)) ≤
        (2 * (D₀ : ℝ) + 3) * (D₀ : ℝ) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hm34 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by nlinarith
      calc
        ((N ^ k : ℕ) : ℝ) / (q' : ℝ) * ((2 * (D₀ : ℝ) + 3) * (N : ℝ))
            = (2 * (D₀ : ℝ) + 3) * (N : ℝ) ^ d * (1 / (q' : ℝ)) := by
              rw [Nat.cast_pow, ← hNk_mul_N]; ring
        _ ≤ (2 * (D₀ : ℝ) + 3) * (N : ℝ) ^ d * ((D₀ : ℝ) / (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_q'_le (by positivity)
        _ = (2 * (D₀ : ℝ) + 3) * (D₀ : ℝ) * ((N : ℝ) ^ d / (m : ℝ) ^ 4) := by rw [hM_eq]; ring
        _ ≤ (2 * (D₀ : ℝ) + 3) * (D₀ : ℝ) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by
              gcongr
    have h2 : ((N ^ k : ℕ) : ℝ) / (q' : ℝ) *
          ((q' : ℝ) * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ)) ≤
        (8 * (d : ℝ) + 1) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by
      have hcancel : ((N ^ k : ℕ) : ℝ) / (q' : ℝ) *
            ((q' : ℝ) * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ)) =
          (N : ℝ) ^ k * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ) := by
        rw [Nat.cast_pow]
        field_simp [hq'_posR.ne']
      rw [hcancel]
      have hpow_le : (m : ℝ) * (m : ℝ) ^ 3 ≤ (N : ℝ) := by
        rw [hN_eq]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ hm1 (by omega)
        linarith
      calc
        (N : ℝ) ^ k * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ)
            ≤ (N : ℝ) ^ k * ((8 * (d : ℝ) + 1) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = (8 * (d : ℝ) + 1) * ((N : ℝ) ^ k * ((m : ℝ) * (m : ℝ) ^ 3) / (m : ℝ) ^ 3) := by
              field_simp [hm_posR.ne']
        _ ≤ (8 * (d : ℝ) + 1) * ((N : ℝ) ^ k * (N : ℝ) / (m : ℝ) ^ 3) := by gcongr
        _ = (8 * (d : ℝ) + 1) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by rw [hNk_mul_N]
    have h3 : (2 * (D₀ : ℝ) + 3) * (N : ℝ) ≤
        (2 * (D₀ : ℝ) + 3) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by
      have hle : (N : ℝ) * (m : ℝ) ^ 3 ≤ (N : ℝ) ^ d := by
        have hm3_le_N : (m : ℝ) ^ 3 ≤ (N : ℝ) := by
          rw [hN_eq]
          exact pow_le_pow_right₀ (by exact_mod_cast hm_pos) (by omega)
        have hN2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ d :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) hd
        nlinarith
      have hdiv : (N : ℝ) ≤ (N : ℝ) ^ d / (m : ℝ) ^ 3 :=
        (le_div_iff₀ (by positivity)).mpr hle
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have h4 : (q' : ℝ) * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ) ≤
        (8 * (d : ℝ) + 1) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by
      have hq'Q : (q' : ℝ) ≤ (N : ℝ) ^ k * (m : ℝ) ^ 4 := by
        rw [← hM_eq, ← hQ_eq]
        exact_mod_cast hq'_le_Q
      have hq'm : (q' : ℝ) * (m : ℝ) ≤ (N : ℝ) ^ d / (m : ℝ) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        calc
          (q' : ℝ) * (m : ℝ) * (m : ℝ) ^ 3
              ≤ ((N : ℝ) ^ k * (m : ℝ) ^ 4) * (m : ℝ) * (m : ℝ) ^ 3 := by gcongr
          _ = (N : ℝ) ^ k * (m : ℝ) ^ 8 := by ring
          _ = (N : ℝ) ^ k * (N : ℝ) := by rw [hN_eq]
          _ = (N : ℝ) ^ d := hNk_mul_N
      calc
        (q' : ℝ) * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ)
            ≤ (q' : ℝ) * ((8 * (d : ℝ) + 1) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hharm hq'_posR.le
        _ = (8 * (d : ℝ) + 1) * ((q' : ℝ) * (m : ℝ)) := by ring
        _ ≤ (8 * (d : ℝ) + 1) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hq'm (by positivity)
    calc
      ∑ t ∈ Finset.Icc 1 (N ^ k), weylKernel N (((D₀ : ℝ) * α) * (t : ℝ))
          ≤ (((N ^ k : ℕ) : ℝ) / (q' : ℝ) + 1) *
              ((2 * (D₀ : ℝ) + 3) * (N : ℝ) +
                (q' : ℝ) * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ)) := hbase
      _ = ((N ^ k : ℕ) : ℝ) / (q' : ℝ) * ((2 * (D₀ : ℝ) + 3) * (N : ℝ)) +
          ((N ^ k : ℕ) : ℝ) / (q' : ℝ) *
            ((q' : ℝ) * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ)) +
          (2 * (D₀ : ℝ) + 3) * (N : ℝ) +
          (q' : ℝ) * ∑ j ∈ Finset.Icc 1 q', (1 : ℝ) / (j : ℝ) := by ring
      _ ≤ C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3) := by
            simp only [C_blk]; linarith
  -- Bound the unweighted prefix sum ‖∑_{n < m'} e(α P(n))‖^(2^k) for any m' ≤ N
  have hunweighted : ∀ m' : ℕ, m' ≤ N →
      ‖∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ))‖ ^ (2 ^ k) ≤
        C_weyl * (N : ℝ) ^ (2 ^ k) / (m : ℝ) ^ 2 := by
    intro m' hm'
    -- Rewrite Finset.range m' as Finset.Ico 0 (m' : ℤ)
    have hsum_Ico : ∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ)) =
        ∑ n ∈ Finset.Ico (0 : ℤ) (m' : ℤ), e (α * ((P.toPoly.eval n : ℤ) : ℝ)) := by
      refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_Ico]
        omega
      · intro n₁ _ n₂ _ h; omega
      · intro x hx
        rw [Finset.mem_Ico] at hx
        refine ⟨x.toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _
        rw [P.toPoly_eval_nat n]
        simp
    rw [hsum_Ico]
    have hcard_Ico : (Finset.Ico (0 : ℤ) (m' : ℤ)).card ≤ N := by
      rw [Int.card_Ico]; omega
    have hweyl := weyl_differencing_interval N k (fun x => α * ((P.toPoly.eval x : ℤ) : ℝ)) 0 (m' : ℤ)
      hcard_Ico
    set B := Finset.Ioo (-(N : ℤ)) (N : ℤ)
    set S_k := Fintype.piFinset (fun _ : Fin k => B)
    -- Bound each inner geometric sum by weylKernel N (α * D₀ * ∏ hᵢ)
    have hinner : ∀ h ∈ S_k,
        ‖∑ n ∈ Finset.Ico (iterIcoBounds 0 (m' : ℤ) h).1 (iterIcoBounds 0 (m' : ℤ) h).2,
          e (iterDiff h (fun x => α * ((P.toPoly.eval x : ℤ) : ℝ)) n)‖ ≤
        weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) := by
      intro h _
      have hdeg_eq : P.toPoly.natDegree = d := P.toPoly_natDegree
      have hlin : ∀ x : ℤ,
          iterDiff h (fun n => P.toPoly.eval n) x =
            iterDiff h (fun n => P.toPoly.eval n) 0 +
              ((D₀ : ℤ) * ∏ i : Fin k, h i) * x := by
        intro x
        have h1 := iterDiff_poly_eq_linear P.toPoly (by omega)
          (fun i : Fin (P.toPoly.natDegree - 1) => h ⟨i.val, by omega⟩) x
        have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (g : Fin m₁ → ℤ) (y : ℤ),
            iterDiff g (fun n => P.toPoly.eval n) y =
              iterDiff (fun i : Fin m₂ => g ⟨i.val, hm ▸ i.isLt⟩) (fun n => P.toPoly.eval n) y := by
          intro m₁ m₂ hm g y; subst hm; rfl
        have hiter_eq : ∀ y : ℤ,
            iterDiff (fun i : Fin (P.toPoly.natDegree - 1) => h ⟨i.val, by omega⟩)
              (fun n => P.toPoly.eval n) y =
            iterDiff h (fun n => P.toPoly.eval n) y := fun y =>
          hcast (P.toPoly.natDegree - 1) k (by omega) _ y
        rw [hiter_eq x, hiter_eq 0] at h1
        rw [h1]
        congr 1
        have hprod_eq : ∏ i : Fin (P.toPoly.natDegree - 1), h ⟨i.val, by omega⟩ =
            ∏ i : Fin k, h i := by
          refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hprod_eq, hdeg_eq, P.toPoly_leadingCoeff]
        simp only [D₀]
        push_cast
        ring
      set c₀ : ℤ := iterDiff h (fun n => P.toPoly.eval n) 0
      set slope : ℝ := ((D₀ : ℝ) * α) * ((∏ i : Fin k, h i : ℤ) : ℝ)
      have hfactor :
          ∑ n ∈ Finset.Ico (iterIcoBounds 0 (m' : ℤ) h).1 (iterIcoBounds 0 (m' : ℤ) h).2,
            e (iterDiff h (fun x => α * ((P.toPoly.eval x : ℤ) : ℝ)) n) =
          e (α * (c₀ : ℝ)) *
            ∑ n ∈ Finset.Ico (iterIcoBounds 0 (m' : ℤ) h).1 (iterIcoBounds 0 (m' : ℤ) h).2,
              e ((n : ℝ) * slope) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [iterDiff_smul_real, hlin n, ← e_add]
        congr 1
        simp only [slope]
        push_cast
        ring
      rw [hfactor, norm_mul, norm_e, one_mul]
      have hbound := norm_sum_e_Ico_le_min slope
        (iterIcoBounds 0 (m' : ℤ) h).1 (iterIcoBounds 0 (m' : ℤ) h).2 N
        ((iterIcoBounds_card_le 0 (m' : ℤ) h).trans hcard_Ico)
      have hker_eq : weylKernel N slope =
          weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) := by
        have habs_prod : |((∏ i : Fin k, h i : ℤ) : ℝ)| = ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ) := by
          have h1 : |(∏ i : Fin k, h i)| = ((∏ i : Fin k, h i).natAbs : ℤ) := Int.abs_eq_natAbs _
          have h2 : (∏ i : Fin k, h i).natAbs = ∏ i : Fin k, (h i).natAbs := by
            have hgen : ∀ s : Finset (Fin k), (∏ i ∈ s, h i).natAbs = ∏ i ∈ s, (h i).natAbs := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
            exact hgen Finset.univ
          rw [h2] at h1
          rw [← Int.cast_abs, h1, Int.cast_natCast]
        rcases eq_or_eq_neg_of_abs_eq habs_prod with hpos | hneg
        · simp only [slope, hpos]
        · simp only [slope, hneg, mul_neg, weylKernel_neg]
      rw [← hker_eq]
      exact hbound
    -- Split S_k into tuples with ∏ hᵢ = 0 and tuples with ∏ hᵢ ≠ 0
    have hSk_split :
        ∑ h ∈ S_k, weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) ≤
        ((k : ℝ) * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k) +
        (2 : ℝ) ^ k * ((C_div : ℝ) * (m : ℝ) * (C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3))) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_k (fun h => ∏ i : Fin k, (h i).natAbs = 0)]
      -- Part 1: ∏ |hᵢ| = 0 -> some coordinate is 0
      have hzero_part :
          ∑ h ∈ S_k.filter (fun h => ∏ i : Fin k, (h i).natAbs = 0),
            weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) ≤
          (k : ℝ) * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k := by
        have hcard_zero : (S_k.filter (fun h => ∏ i : Fin k, (h i).natAbs = 0)).card ≤
            k * (2 * N) ^ (k - 1) := by
          have hsub : S_k.filter (fun h => ∏ i : Fin k, (h i).natAbs = 0) ⊆
              Finset.univ.biUnion (fun i : Fin k => S_k.filter (fun h => h i = 0)) := by
            intro h hh
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hh ⊢
            rcases Finset.prod_eq_zero_iff.mp hh.2 with ⟨i, _, hi⟩
            exact ⟨i, hh.1, Int.natAbs_eq_zero.mp hi⟩
          have hcard_i : ∀ i : Fin k, (S_k.filter (fun h => h i = 0)).card ≤ (2 * N) ^ (k - 1) := by
            intro i
            have hinj : (S_k.filter (fun h => h i = 0)).card ≤
                (Fintype.piFinset (fun _ : {j : Fin k // j ≠ i} => B)).card := by
              refine Finset.card_le_card_of_injOn
                (fun h => fun j : {j : Fin k // j ≠ i} => h j.val) ?_ ?_
              · intro h hh
                simp only [S_k, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hh ⊢
                exact fun j => hh.1 j.val
              · intro h₁ hh₁ h₂ hh₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
                ext j
                by_cases hji : j = i
                · subst hji; exact hh₁.2.trans hh₂.2.symm
                · exact congrFun heq ⟨j, hji⟩
            have hpi_card : (Fintype.piFinset (fun _ : {j : Fin k // j ≠ i} => B)).card =
                B.card ^ (k - 1) := by
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
                Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            rw [hpi_card] at hinj
            exact hinj.trans (Nat.pow_le_pow_left (card_Ioo_neg_le N) (k - 1))
          calc
            (S_k.filter (fun h => ∏ i : Fin k, (h i).natAbs = 0)).card
                ≤ (Finset.univ.biUnion (fun i : Fin k => S_k.filter (fun h => h i = 0))).card :=
                  Finset.card_le_card hsub
            _ ≤ ∑ i : Fin k, (S_k.filter (fun h => h i = 0)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin k, (2 * N) ^ (k - 1) := Finset.sum_le_sum fun i _ => hcard_i i
            _ = k * (2 * N) ^ (k - 1) := by simp
        calc
          ∑ h ∈ S_k.filter (fun h => ∏ i : Fin k, (h i).natAbs = 0),
              weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ))
              ≤ ∑ _h ∈ S_k.filter (fun h => ∏ i : Fin k, (h i).natAbs = 0), (N : ℝ) :=
                Finset.sum_le_sum fun _ _ => weylKernel_le_N N _
          _ = ((S_k.filter (fun h => ∏ i : Fin k, (h i).natAbs = 0)).card : ℝ) * (N : ℝ) := by simp
          _ ≤ ((k * (2 * N) ^ (k - 1) : ℕ) : ℝ) * (N : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_zero) (Nat.cast_nonneg N)
          _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k := by
                push_cast
                rw [mul_pow]
                have hNk : (N : ℝ) ^ (k - 1) * (N : ℝ) = (N : ℝ) ^ k := by
                  rw [← pow_succ]; congr 1; omega
                calc
                  (k : ℝ) * ((2 : ℝ) ^ (k - 1) * (N : ℝ) ^ (k - 1)) * (N : ℝ)
                      = (k : ℝ) * (2 : ℝ) ^ (k - 1) * ((N : ℝ) ^ (k - 1) * (N : ℝ)) := by ring
                  _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k := by rw [hNk]
      -- Part 2: ∏ |hᵢ| ≠ 0 -> map h ↦ (|hᵢ|) (at most 2^k sign preimages per positive tuple!)
      have hnz_part :
          ∑ h ∈ S_k.filter (fun h => ¬ ∏ i : Fin k, (h i).natAbs = 0),
            weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ k * ((C_div : ℝ) * (m : ℝ) * (C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3))) := by
        set P_k := Fintype.piFinset (fun _ : Fin k => Finset.Ico 1 N)
        set NZ := S_k.filter (fun h => ¬ ∏ i : Fin k, (h i).natAbs = 0)
        -- Partition NZ by g := fun i => (h i).natAbs ∈ P_k
        have hmap_mem : ∀ h ∈ NZ, (fun i : Fin k => (h i).natAbs) ∈ P_k := by
          intro h hh
          simp only [NZ, S_k, P_k, B, Finset.mem_filter, Fintype.mem_piFinset,
            Finset.mem_Ioo, Finset.mem_Ico] at hh ⊢
          intro i
          have hne0 : (h i).natAbs ≠ 0 := by
            intro h0
            exact hh.2 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          have hlt := hh.1 i
          omega
        have hfiber_sign : ∀ g ∈ P_k,
            (NZ.filter (fun h => (fun i => (h i).natAbs) = g)).card ≤ 2 ^ k := by
          intro g _
          have hinj : (NZ.filter (fun h => (fun i => (h i).natAbs) = g)).card ≤
              Fintype.card (Fin k → Bool) := by
            refine Finset.card_le_card_of_injOn (fun h => fun i : Fin k => decide (0 ≤ h i)) ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro h₁ hh₁ h₂ hh₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
              ext i
              have habs : (h₁ i).natAbs = (h₂ i).natAbs := by
                have h1 := congrFun hh₁.2 i
                have h2 := congrFun hh₂.2 i
                exact h1.trans h2.symm
              have hsgn : decide (0 ≤ h₁ i) = decide (0 ≤ h₂ i) := congrFun heq i
              have hsgn' : (0 ≤ h₁ i) ↔ (0 ≤ h₂ i) := by
                simpa using congrArg (· = true) hsgn
              omega
          simpa using hinj
        have hgroup_g :
            ∑ h ∈ NZ, weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ k * ∑ g ∈ P_k, weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          have hfib := Finset.sum_fiberwise_of_maps_to hmap_mem
            (fun h => weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)))
          rw [← hfib]
          refine Finset.sum_le_sum fun g hg => ?_
          have hconst : ∑ h ∈ NZ.filter (fun h => (fun i => (h i).natAbs) = g),
              weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) =
              ((NZ.filter (fun h => (fun i => (h i).natAbs) = g)).card : ℝ) *
                weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)) := by
            have hcongr : ∀ h ∈ NZ.filter (fun h => (fun i => (h i).natAbs) = g),
                weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) =
                weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)) := by
              intro h hh
              rw [(Finset.mem_filter.mp hh).2]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_sign g hg) (weylKernel_nonneg N _)
        -- Now group g ∈ P_k by t = ∏ i, g i ∈ Icc 1 (N^k)
        have hmap_t : ∀ g ∈ P_k, (∏ i : Fin k, g i) ∈ Finset.Icc 1 (N ^ k) := by
          intro g hg
          simp only [P_k, Fintype.mem_piFinset, Finset.mem_Ico] at hg
          rw [Finset.mem_Icc]
          refine ⟨Finset.one_le_prod' fun i _ => (hg i).1, ?_⟩
          calc
            ∏ i : Fin k, g i ≤ ∏ _i : Fin k, N := Finset.prod_le_prod' fun i _ => (hg i).2.le
            _ = N ^ k := by simp
        have hgroup_t :
            ∑ g ∈ P_k, weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)) ≤
            ((C_div : ℝ) * (m : ℝ)) *
              ∑ t ∈ Finset.Icc 1 (N ^ k), weylKernel N (((D₀ : ℝ) * α) * (t : ℝ)) := by
          rw [Finset.mul_sum]
          have hfib := Finset.sum_fiberwise_of_maps_to hmap_t
            (fun g => weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)))
          rw [← hfib]
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_Icc] at ht
          have hconst : ∑ g ∈ P_k.filter (fun g => ∏ i : Fin k, g i = t),
              weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)) =
              ((P_k.filter (fun g => ∏ i : Fin k, g i = t)).card : ℝ) *
                weylKernel N (((D₀ : ℝ) * α) * (t : ℝ)) := by
            have hcongr : ∀ g ∈ P_k.filter (fun g => ∏ i : Fin k, g i = t),
                weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)) =
                weylKernel N (((D₀ : ℝ) * α) * (t : ℝ)) := by
              intro g hg
              rw [(Finset.mem_filter.mp hg).2]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          have hcard_t : (P_k.filter (fun g => ∏ i : Fin k, g i = t)).card ≤ C_div * m :=
            (card_tuples_prod_eq_le N k t ht.1).trans (multiDivisor_le_mul_m k m t hk hm_pos ht.1 ht.2)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_t) (weylKernel_nonneg N _)
        calc
          ∑ h ∈ NZ, weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ))
              ≤ (2 : ℝ) ^ k * ∑ g ∈ P_k,
                  weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, g i : ℕ) : ℝ)) := hgroup_g
          _ ≤ (2 : ℝ) ^ k * (((C_div : ℝ) * (m : ℝ)) *
                ∑ t ∈ Finset.Icc 1 (N ^ k), weylKernel N (((D₀ : ℝ) * α) * (t : ℝ))) :=
                mul_le_mul_of_nonneg_left hgroup_t (by positivity)
          _ ≤ (2 : ℝ) ^ k * (((C_div : ℝ) * (m : ℝ)) * (C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hker_sum (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ k * ((C_div : ℝ) * (m : ℝ) * (C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3))) := by ring
      linarith
    -- Combine hweyl + hinner + hSk_split
    have hN_pow_bound :
        (k : ℝ) * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k +
        (2 : ℝ) ^ k * ((C_div : ℝ) * (m : ℝ) * (C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3))) ≤
        (((k : ℝ) * (2 : ℝ) ^ (k - 1)) + (2 : ℝ) ^ k * ((C_div : ℝ) * C_blk)) *
          ((N : ℝ) ^ d / (m : ℝ) ^ 2) := by
      have hm2_le_N : (m : ℝ) ^ 2 ≤ (N : ℝ) := by
        have : m ^ 2 ≤ m ^ 8 := Nat.pow_le_pow_right hm_pos (by omega)
        exact_mod_cast this
      have hterm1 : (N : ℝ) ^ k ≤ (N : ℝ) ^ d / (m : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hNk_N : (N : ℝ) ^ k * (N : ℝ) = (N : ℝ) ^ d := by
          rw [← pow_succ]; congr 1; omega
        calc
          (N : ℝ) ^ k * (m : ℝ) ^ 2 ≤ (N : ℝ) ^ k * (N : ℝ) := by gcongr
          _ = (N : ℝ) ^ d := hNk_N
      have hterm2 : (m : ℝ) * ((N : ℝ) ^ d / (m : ℝ) ^ 3) = (N : ℝ) ^ d / (m : ℝ) ^ 2 := by
        field_simp [hm_posR.ne']
      calc
        (k : ℝ) * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k +
            (2 : ℝ) ^ k * ((C_div : ℝ) * (m : ℝ) * (C_blk * ((N : ℝ) ^ d / (m : ℝ) ^ 3)))
            = (k : ℝ) * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k +
              (2 : ℝ) ^ k * ((C_div : ℝ) * C_blk) * ((m : ℝ) * ((N : ℝ) ^ d / (m : ℝ) ^ 3)) := by ring
        _ ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) * ((N : ℝ) ^ d / (m : ℝ) ^ 2) +
            (2 : ℝ) ^ k * ((C_div : ℝ) * C_blk) * ((N : ℝ) ^ d / (m : ℝ) ^ 2) := by
              rw [hterm2]
              gcongr
        _ = (((k : ℝ) * (2 : ℝ) ^ (k - 1)) + (2 : ℝ) ^ k * ((C_div : ℝ) * C_blk)) *
              ((N : ℝ) ^ d / (m : ℝ) ^ 2) := by ring
    have hexp_eq : 2 ^ k - k - 1 = 2 ^ k - d := by omega
    have hexp_ge := two_pow_ge_add_one' k
    have hexp_sum : (2 ^ k - d) + d = 2 ^ k := by omega
    calc
      ‖∑ n ∈ Finset.Ico (0 : ℤ) (m' : ℤ), e (α * ((P.toPoly.eval n : ℤ) : ℝ))‖ ^ (2 ^ k)
          ≤ (2 * (N : ℝ)) ^ (2 ^ k - k - 1) *
              ∑ h ∈ S_k,
                ‖∑ n ∈ Finset.Ico (iterIcoBounds 0 (m' : ℤ) h).1 (iterIcoBounds 0 (m' : ℤ) h).2,
                  e (iterDiff h (fun x => α * ((P.toPoly.eval x : ℤ) : ℝ)) n)‖ := hweyl
      _ ≤ (2 * (N : ℝ)) ^ (2 ^ k - d) *
            ∑ h ∈ S_k, weylKernel N (((D₀ : ℝ) * α) * ((∏ i : Fin k, (h i).natAbs : ℕ) : ℝ)) := by
            rw [hexp_eq]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
      _ ≤ (2 * (N : ℝ)) ^ (2 ^ k - d) *
            ((((k : ℝ) * (2 : ℝ) ^ (k - 1)) + (2 : ℝ) ^ k * ((C_div : ℝ) * C_blk)) *
              ((N : ℝ) ^ d / (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hSk_split.trans hN_pow_bound) (by positivity)
      _ = C_weyl * ((N : ℝ) ^ (2 ^ k - d) * (N : ℝ) ^ d) / (m : ℝ) ^ 2 := by
            rw [mul_pow]
            simp only [C_weyl]
            ring
      _ = C_weyl * (N : ℝ) ^ (2 ^ k) / (m : ℝ) ^ 2 := by
            rw [← pow_add, hexp_sum]
  -- Transfer unweighted prefix bound to gap-weighted sum via Abel summation
  set B : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun m' => ‖∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ))‖)
  have hB_nonneg : 0 ≤ B :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun m' => ‖∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ))‖)
        (Finset.mem_range.mpr (Nat.succ_pos N)))
  have hB_pow : B ^ (2 ^ k) ≤ C_weyl * (N : ℝ) ^ (2 ^ k) / (m : ℝ) ^ 2 := by
    obtain ⟨m₀, hm₀, hB_eq⟩ := Finset.exists_mem_eq_sup'
      (⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ : (Finset.range (N + 1)).Nonempty)
      (fun m' => ‖∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ))‖)
    change ((Finset.range (N + 1)).sup' _ _) ^ (2 ^ k) ≤ _
    rw [hB_eq]
    exact hunweighted m₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀))
  have hpref : ∀ m' : ℕ, m' ≤ N → ‖∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ))‖ ≤ B :=
    fun m' hm' => Finset.le_sup' (fun m' => ‖∑ n ∈ Finset.range m', e (α * (P.evalNat n : ℝ))‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm'))
  have habel := norm_weighted_sum_le_abel P hN_ge2 α hB_nonneg hpref
  calc
    ‖((P.evalNat N : ℂ)⁻¹) *
        ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e (α * (P.evalNat n : ℝ))‖ ^ (2 ^ k)
        ≤ (2 * (d : ℝ) / (N : ℝ) * B) ^ (2 ^ k) :=
          pow_le_pow_left₀ (norm_nonneg _) habel (2 ^ k)
    _ = (2 * (d : ℝ)) ^ (2 ^ k) / (N : ℝ) ^ (2 ^ k) * B ^ (2 ^ k) := by
          rw [mul_pow, div_pow]
    _ ≤ (2 * (d : ℝ)) ^ (2 ^ k) / (N : ℝ) ^ (2 ^ k) * (C_weyl * (N : ℝ) ^ (2 ^ k) / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hB_pow (by positivity)
    _ = C_min / (m : ℝ) ^ 2 := by
          simp only [C_min]
          field_simp [hN_posR.ne']

end Erdos439
