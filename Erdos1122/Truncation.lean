/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Statement
public import Erdos1122.Primes
public import Erdos1122.Moments
public import Erdos1122.Ruzsa
public import Erdos1122.Normalization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Truncation Comparison and Variance Lower Bound (Lemmas 5.1 & 5.2)

For an additive function `f` that is not finitely distributed and fixed parameters
`K > 1`, `0 < M < 1/4`, compares the truncated translate `g_X` of `f / s_X - c_X log`
with the truncated strongly additive function `Z = z_X - a_X` in mean square (Lemma 5.1),
and derives the Ruzsa variance lower bound for `z_X` (Lemma 5.2).
-/

@[expose] public section

open Finset Filter Topology Real

namespace Erdos1122

noncomputable section

/-! ## Basic Properties of `clip` and Additive Prime-Power Decomposition -/

lemma abs_clip_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |clip K t| ≤ K := by
  dsimp [clip]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clip_eq_self_of_abs_le {K t : ℝ} (h : |t| ≤ K) : clip K t = t := by
  dsimp [clip]
  have ⟨h1, h2⟩ := abs_le.1 h
  rw [min_eq_left h2, max_eq_right h1]

lemma clip_mono {K x y : ℝ} (hxy : x ≤ y) : clip K x ≤ clip K y :=
  max_le_max_left (-K) (min_le_min_right K hxy)

lemma abs_clip_sub_clip_le (K x y : ℝ) : |clip K x - clip K y| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, |min a K - min b K| ≤ |a - b| := fun a b => by
    rcases le_total a K with ha | ha <;> rcases le_total b K with hb | hb
    · simp only [min_eq_left ha, min_eq_left hb, le_refl]
    · simp only [min_eq_left ha, min_eq_right hb]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp only [min_eq_right ha, min_eq_left hb]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [min_eq_right ha, min_eq_right hb, sub_self, abs_zero, abs_nonneg]
  have hmax : ∀ a b : ℝ, |max (-K) a - max (-K) b| ≤ |a - b| := fun a b => by
    rcases le_total (-K) a with ha | ha <;> rcases le_total (-K) b with hb | hb
    · simp only [max_eq_right ha, max_eq_right hb, le_refl]
    · simp only [max_eq_right ha, max_eq_left hb]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [max_eq_left ha, max_eq_right hb]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp only [max_eq_left ha, max_eq_left hb, sub_self, abs_zero, abs_nonneg]
  exact (hmax _ _).trans (hmin x y)

lemma sq_clip_sub_self_le {K : ℝ} (hK : 0 < K) (t : ℝ) :
    (clip K t - t) ^ 2 ≤ t ^ 4 / K ^ 2 := by
  by_cases h : |t| ≤ K
  · rw [clip_eq_self_of_abs_le h, sub_self, zero_pow (by norm_num)]; positivity
  · push Not at h
    have hdiff : |clip K t - t| ≤ |t| := by
      have h0 : clip K 0 = 0 := clip_eq_self_of_abs_le (by simp [hK.le])
      rcases le_total 0 t with ht | ht
      · have hc_ge : 0 ≤ clip K t := h0 ▸ clip_mono ht
        have hc_le : clip K t ≤ t := by dsimp [clip]; exact max_le (by linarith) (min_le_left _ _)
        rw [abs_of_nonpos (by linarith), abs_of_nonneg ht]; linarith
      · have hc_le : clip K t ≤ 0 := h0 ▸ clip_mono ht
        have hc_ge : t ≤ clip K t := by dsimp [clip]; exact le_max_of_le_right (le_min le_rfl (by linarith))
        rw [abs_of_nonneg (by linarith), abs_of_nonpos ht]; linarith
    have h1 : (clip K t - t) ^ 2 ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2; rwa [sq_abs, sq_abs] at this
    have h2 : K ^ 2 ≤ t ^ 2 := by
      have := pow_le_pow_left₀ hK.le h.le 2; rwa [sq_abs] at this
    rw [le_div_iff₀ (sq_pos_of_pos hK)]
    calc (clip K t - t) ^ 2 * K ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg K) (sq_nonneg t)
      _ = t ^ 4 := by ring

/-- Any additive function decomposes on `n > 0` as the sum over exact prime powers `p ^ (v_p(n))`. -/
lemma IsAdditive.eq_sum_primeFactors_pow {f : ℕ → ℝ} (hf : IsAdditive f) {n : ℕ} (hn : 0 < n) :
    f n = ∑ p ∈ n.primeFactors, f (p ^ (n.factorization p)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [hf.map_one]
  | prime_pow p k hp hk =>
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.sum_singleton,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  | coprime a b ha hb hcop iha ihb =>
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    rw [hf a b ha_pos hb_pos hcop, iha ha_pos, ihb hb_pos,
      Nat.primeFactors_mul ha_pos.ne' hb_pos.ne',
      Finset.sum_union hcop.disjoint_primeFactors]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul ha_pos.ne' hb_pos.ne', Finsupp.add_apply]
      have hnotb : p ∉ b.primeFactors := Finset.disjoint_left.1 hcop.disjoint_primeFactors hp
      have h0 : b.factorization p = 0 := by
        by_contra hne
        exact hnotb (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) hb_pos.ne').2 (by omega),
          hb_pos.ne'⟩)
      rw [h0, add_zero]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul ha_pos.ne' hb_pos.ne', Finsupp.add_apply]
      have hnota : p ∉ a.primeFactors := Finset.disjoint_right.1 hcop.disjoint_primeFactors hp
      have h0 : a.factorization p = 0 := by
        by_contra hne
        exact hnota (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) ha_pos.ne').2 (by omega),
          ha_pos.ne'⟩)
      rw [h0, zero_add]

lemma log_eq_sum_primeFactors_factorization {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log (p : ℝ) := by
  have hlog_add : IsAdditive (fun k : ℕ => log (k : ℝ)) := fun a b ha hb _ => by
    dsimp only; rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rw [hlog_add.eq_sum_primeFactors_pow hn]
  refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]

/-! ## Definitions for the Truncated Functions -/

/-- Prime values `u_p = f(p) / s - c log p` supported on primes `p ≤ X`. -/
def normU (f : ℕ → ℝ) (X s c : ℝ) (p : ℕ) : ℝ :=
  if p ∈ Nat.primesLE ⌊X⌋₊ then f p / s - c * log (p : ℝ) else 0

/-- Exceptional prime set `T = {p ≤ X prime | |u_p| > 1}`. -/
def largePrimes (f : ℕ → ℝ) (X s c : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊X⌋₊).filter (fun p => 1 < |normU f X s c p|)

/-- Small-prime strongly additive part `S_0(n) = ∑_{p | n, p ∉ T} u_p`. -/
def smallPart (f : ℕ → ℝ) (X s c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, if p ∉ largePrimes f X s c then normU f X s c p else 0

/-- Centering shift `a_X = ∑_{p ≤ X, p ∉ T} u_p / p = primeCenter (smallPart ...) X`. -/
def smallShift (f : ℕ → ℝ) (X s c : ℝ) : ℝ :=
  primeCenter (smallPart f X s c) X

/-- Centered small-prime part `S(n) = S_0(n) - a_X`. -/
def smallCentered (f : ℕ → ℝ) (X s c : ℝ) (n : ℕ) : ℝ :=
  smallPart f X s c n - smallShift f X s c

/-- Truncated strongly additive function `z_X(n) = ∑_{p | n} clip K (u_p)`. -/
def truncZ (f : ℕ → ℝ) (K X s c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, clip K (normU f X s c p)

/-- Translated truncated strongly additive function `Z(n) = z_X(n) - a_X`. -/
def truncZCentered (f : ℕ → ℝ) (K X s c : ℝ) (n : ℕ) : ℝ :=
  truncZ f K X s c n - smallShift f X s c

/-- Truncated translate `g_X(n) = clip K (f(n) / s - c log n - a_X)`. -/
def truncG (f : ℕ → ℝ) (K X s c : ℝ) (n : ℕ) : ℝ :=
  clip K (f n / s - c * log (n : ℝ) - smallShift f X s c)

/-- Strongly additive truncation `g_X^*(n) = clip K (S(n) + ∑_{p | n, p ∈ T} u_p)`. -/
def truncGStar (f : ℕ → ℝ) (K X s c : ℝ) (n : ℕ) : ℝ :=
  clip K (smallCentered f X s c n + ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X s c), normU f X s c p)

/-- Count `ω_T(n) = #{p ∈ T | p ∣ n}`. -/
def omegaT (T : Finset ℕ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => p ∈ T)).card

lemma smallPart_isStronglyAdditive (f : ℕ → ℝ) (X s c : ℝ) :
    IsStronglyAdditive (smallPart f X s c) := by
  intro n _
  dsimp [smallPart]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  rw [hp_pr.primeFactors, Finset.sum_singleton]

lemma truncZ_isStronglyAdditive (f : ℕ → ℝ) (K X s c : ℝ) :
    IsStronglyAdditive (truncZ f K X s c) := by
  intro n _
  dsimp [truncZ]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  rw [hp_pr.primeFactors, Finset.sum_singleton]

lemma truncZ_prime (f : ℕ → ℝ) (K X s c : ℝ) {p : ℕ} (hp : p.Prime) :
    truncZ f K X s c p = clip K (normU f X s c p) := by
  dsimp [truncZ]; rw [hp.primeFactors, Finset.sum_singleton]

lemma smallPart_prime (f : ℕ → ℝ) (X s c : ℝ) {p : ℕ} (hp : p.Prime) :
    smallPart f X s c p = if p ∉ largePrimes f X s c then normU f X s c p else 0 := by
  dsimp [smallPart]; rw [hp.primeFactors, Finset.sum_singleton]

/-! ## Helper Bounds for Lemma 5.1 -/

/-- Pair count bound `initialMean (ω_T (ω_T - 1)) X ≤ M^2`. -/
private lemma pair_count_omegaT {T : Finset ℕ} {X M : ℝ} (hX : 0 < X)
    (hT_pr : ∀ p ∈ T, p.Prime) (hT_mass : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤ M) :
    initialMean (fun n => ((omegaT T n * (omegaT T n - 1) : ℕ) : ℝ)) X ≤ M ^ 2 := by
  dsimp [initialMean]
  have hpt : ∀ n ∈ Ioc 0 ⌊X⌋₊,
      ((omegaT T n * (omegaT T n - 1) : ℕ) : ℝ) =
      ∑ p ∈ T, ∑ q ∈ T.erase p, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    have hn_pos : 0 < n := (mem_Ioc.1 hn).1
    let S := n.primeFactors.filter (fun p => p ∈ T)
    have hS_sub : S ⊆ T := fun p hp => (mem_filter.1 hp).2
    have hcard : ((S.card * (S.card - 1) : ℕ) : ℝ) = ∑ p ∈ S, ∑ _q ∈ S.erase p, (1 : ℝ) := by
      have h1 : ∑ p ∈ S, ∑ _q ∈ S.erase p, (1 : ℝ) = ∑ p ∈ S, ((S.card - 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun p hp => by
          rw [Finset.sum_const, Finset.card_erase_of_mem hp, nsmul_eq_mul, mul_one]
      rw [h1, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    rw [show omegaT T n = S.card from rfl, hcard]
    have hmem_S : ∀ p ∈ T, p ∈ S ↔ p ∣ n := fun p hp => by
      simp only [S, mem_filter, Nat.mem_primeFactors]
      exact ⟨fun h => h.1.2.1, fun hd => ⟨⟨hT_pr p hp, hd, hn_pos.ne'⟩, hp⟩⟩
    have houter : ∑ p ∈ T, ∑ q ∈ T.erase p, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
        ∑ p ∈ S, ∑ q ∈ T.erase p, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) := by
      symm
      refine Finset.sum_subset hS_sub fun p hpT hpS => ?_
      have hndvd : ¬ p ∣ n := fun hd => hpS ((hmem_S p hpT).2 hd)
      simp [hndvd]
    rw [houter]
    refine Finset.sum_congr rfl fun p hpS => ?_
    have hpT : p ∈ T := hS_sub hpS
    have hpdvd : p ∣ n := (hmem_S p hpT).1 hpS
    have hinner : ∑ q ∈ T.erase p, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
        ∑ q ∈ S.erase p, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) := by
      symm
      refine Finset.sum_subset (Finset.erase_subset_erase p hS_sub) fun q hqT hqS => ?_
      have hq_ne : q ≠ p := (mem_erase.1 hqT).1
      have hq_notS : q ∉ S := fun h => hqS (mem_erase.2 ⟨hq_ne, h⟩)
      have hndvd : ¬ q ∣ n := fun hd => hq_notS ((hmem_S q (mem_erase.1 hqT).2).2 hd)
      simp [hndvd]
    rw [hinner]
    refine Finset.sum_congr rfl fun q hqS => ?_
    have hq_inS : q ∈ S := (mem_erase.1 hqS).2
    have hqdvd : q ∣ n := (hmem_S q (hS_sub hq_inS)).1 hq_inS
    simp [hpdvd, hqdvd]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have hswap : (∑ p ∈ T, ∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ q ∈ T.erase p, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) / X =
      ∑ p ∈ T, ∑ q ∈ T.erase p,
        (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) / X := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  have hpair_le : ∀ p ∈ T, ∀ q ∈ T.erase p,
      (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) / X ≤ (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
    intro p hp q hq
    have hqT : q ∈ T := (mem_erase.1 hq).2
    have hne : q ≠ p := (mem_erase.1 hq).1
    have hp_pr := hT_pr p hp
    have hq_pr := hT_pr q hqT
    have hcop : p.Coprime q := (Nat.coprime_primes hp_pr hq_pr).2 hne.symm
    have hcnt : ((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n)).card ≤ ⌊X⌋₊ / (p * q) := by
      have hsub : (Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n) ⊆
          (Ioc 0 (⌊X⌋₊ / (p * q))).image (fun m => (p * q) * m) := by
        intro n hn
        have ⟨hn_Ioc, hpd, hqd⟩ := mem_filter.1 hn
        have hpqd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
        obtain ⟨m, rfl⟩ := hpqd
        refine Finset.mem_image.2 ⟨m, mem_Ioc.2 ⟨?_, ?_⟩, rfl⟩
        · by_contra hm0; push Not at hm0
          have : m = 0 := by omega
          rw [this, mul_zero] at hn_Ioc; exact (mem_Ioc.1 hn_Ioc).1.ne rfl
        · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hp_pr.pos hq_pr.pos)).2 (by rw [mul_comm]; exact (mem_Ioc.1 hn_Ioc).2)
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by rw [Nat.card_Ioc, Nat.sub_zero]))
    have hcntR : (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) ≤ X / ((p : ℝ) * (q : ℝ)) := by
      have h1 : (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) ≤ ((⌊X⌋₊ / (p * q) : ℕ) : ℝ) := by
        exact_mod_cast hcnt
      have h2 : ((⌊X⌋₊ / (p * q) : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) / ((p : ℝ) * (q : ℝ)) := by
        rw [← Nat.cast_mul]; exact Nat.cast_div_le
      have h3 : (⌊X⌋₊ : ℝ) / ((p : ℝ) * (q : ℝ)) ≤ X / ((p : ℝ) * (q : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.floor_le hX.le) (by positivity)
      exact h1.trans (h2.trans h3)
    rw [div_le_iff₀ hX]
    calc (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ)
        ≤ X / ((p : ℝ) * (q : ℝ)) := hcntR
      _ = 1 / (p : ℝ) * (1 / (q : ℝ)) * X := by ring
  calc ∑ p ∈ T, ∑ q ∈ T.erase p, (((Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) / X
      ≤ ∑ p ∈ T, ∑ q ∈ T.erase p, (1 / (p : ℝ)) * (1 / (q : ℝ)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_le p hp q hq
    _ ≤ ∑ p ∈ T, ∑ q ∈ T, (1 / (p : ℝ)) * (1 / (q : ℝ)) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p T) fun _ _ _ => by positivity
    _ = (∑ p ∈ T, (1 : ℝ) / (p : ℝ)) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    _ ≤ M ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hT_mass 2

/-- Tail bound for integers `n ≤ X` divisible by some prime power `p^k > B` with `k ≥ 2`:
`#{n ∈ Ioc 0 ⌊X⌋₊ | ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p ∧ B < p ^ n.factorization p} ≤ 3 * X / √B`. -/
private lemma card_large_prime_pow_dvd_le {X : ℝ} (hX : 0 < X) {B : ℕ} (hB : 4 ≤ B) :
    (((Ioc 0 ⌊X⌋₊).filter (fun n =>
      ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p ∧ B < p ^ (n.factorization p))).card : ℝ) ≤
    3 * X / √(B : ℝ) := by
  let S_bad := (Ioc 0 ⌊X⌋₊).filter (fun n =>
    ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p ∧ B < p ^ (n.factorization p))
  let R : ℕ := Nat.sqrt B
  have hR_ge2 : 2 ≤ R := by
    have : 2 * 2 ≤ B := by omega
    exact (Nat.le_sqrt).2 this
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR_le_sqB : (R : ℝ) ≤ √(B : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg R) (Nat.cast_nonneg B), sq]
    exact_mod_cast Nat.sqrt_le B
  have hsqB_le_2R : √(B : ℝ) ≤ 2 * (R : ℝ) := by
    have hlt : B < (R + 1) * (R + 1) := Nat.lt_succ_sqrt B
    have h1 : (B : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ 2 := by
      have : B ≤ (R + 1) ^ 2 := by rw [sq]; omega
      exact_mod_cast this
    have h2 : √(B : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg _)]; exact h1
    have h3 : ((R + 1 : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith [show (2 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR_ge2]
    exact h2.trans h3
  -- For each `p ∈ Icc 2 R`, pick the least `k ≥ 2` with `B < p ^ k` (exists since `p ≥ 2` => `p^(B+2) > B`).
  have hex_k : ∀ p : ℕ, 2 ≤ p → ∃ k : ℕ, 2 ≤ k ∧ B < p ^ k := fun p hp =>
    ⟨B + 2, by omega, lt_of_lt_of_le (by omega : B < B + 2) ((Nat.lt_two_pow_self (n := B + 2)).le.trans (Nat.pow_le_pow_left hp _))⟩
  let k_least : ℕ → ℕ := fun p => if hp : 2 ≤ p then Nat.find (hex_k p hp) else 2
  have hk_least_spec : ∀ p : ℕ, 2 ≤ p → 2 ≤ k_least p ∧ B < p ^ (k_least p) ∧
      ∀ k : ℕ, 2 ≤ k → B < p ^ k → k_least p ≤ k := by
    intro p hp
    simp only [k_least, hp, ↓reduceDIte]
    have hspec := Nat.find_spec (hex_k p hp)
    exact ⟨hspec.1, hspec.2, fun k hk1 hk2 => Nat.find_min' (hex_k p hp) ⟨hk1, hk2⟩⟩
  -- Cover `S_bad` by:
  -- (A) `⋃ p ∈ Icc 2 R, {n ∈ Ioc 0 ⌊X⌋₊ | p ^ (k_least p) ∣ n}`
  -- (B) `⋃ m ∈ Ioc R ⌊X⌋₊, {n ∈ Ioc 0 ⌊X⌋₊ | m ^ 2 ∣ n}`
  let A_cov := (Icc 2 R).biUnion (fun p => (Ioc 0 ⌊X⌋₊).filter (fun n => p ^ (k_least p) ∣ n))
  let B_cov := (Ioc R ⌊X⌋₊).biUnion (fun m => (Ioc 0 ⌊X⌋₊).filter (fun n => m ^ 2 ∣ n))
  have hsub : S_bad ⊆ A_cov ∪ B_cov := by
    intro n hn
    obtain ⟨hn_Ioc, p, hp_pf, hk_ge2, hpk_gt⟩ := mem_filter.1 hn
    have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
    have hpk_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    rw [mem_union]
    by_cases hpR : p ≤ R
    · left
      refine Finset.mem_biUnion.2 ⟨p, mem_Icc.2 ⟨hp_pr.two_le, hpR⟩, mem_filter.2 ⟨hn_Ioc, ?_⟩⟩
      have hle := (hk_least_spec p hp_pr.two_le).2.2 (n.factorization p) hk_ge2 hpk_gt
      exact (Nat.pow_dvd_pow p hle).trans hpk_dvd
    · right
      have hp_leX : p ≤ ⌊X⌋₊ := (Nat.le_of_dvd (mem_Ioc.1 hn_Ioc).1 (Nat.dvd_of_mem_primeFactors hp_pf)).trans (mem_Ioc.1 hn_Ioc).2
      refine Finset.mem_biUnion.2 ⟨p, mem_Ioc.2 ⟨by omega, hp_leX⟩, mem_filter.2 ⟨hn_Ioc, ?_⟩⟩
      exact (Nat.pow_dvd_pow p hk_ge2).trans hpk_dvd
  have hcard_dvd : ∀ d : ℕ, 0 < d → (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card : ℝ) ≤ X / (d : ℝ) := by
    intro d hd
    have hsub_d : (Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n) ⊆ (Ioc 0 (⌊X⌋₊ / d)).image (fun m => d * m) := by
      intro n hn
      obtain ⟨hn_Ioc, m, rfl⟩ := mem_filter.1 hn
      refine Finset.mem_image.2 ⟨m, mem_Ioc.2 ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0; push Not at hm0
        have : m = 0 := by omega
        rw [this, mul_zero] at hn_Ioc; exact (mem_Ioc.1 hn_Ioc).1.ne rfl
      · exact (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact (mem_Ioc.1 hn_Ioc).2)
    have h1 : ((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card ≤ ⌊X⌋₊ / d :=
      (Finset.card_le_card hsub_d).trans (Finset.card_image_le.trans (by rw [Nat.card_Ioc, Nat.sub_zero]))
    calc (((Ioc 0 ⌊X⌋₊).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ((⌊X⌋₊ / d : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (⌊X⌋₊ : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ ≤ X / (d : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hX.le) (Nat.cast_nonneg d)
  have hA_bd : (A_cov.card : ℝ) ≤ X / √(B : ℝ) := by
    have h1 : A_cov.card ≤ ∑ p ∈ Icc 2 R, ((Ioc 0 ⌊X⌋₊).filter (fun n => p ^ (k_least p) ∣ n)).card :=
      Finset.card_biUnion_le
    have h2 : (A_cov.card : ℝ) ≤ ∑ p ∈ Icc 2 R, X / (B : ℝ) := by
      calc (A_cov.card : ℝ)
          ≤ ∑ p ∈ Icc 2 R, (((Ioc 0 ⌊X⌋₊).filter (fun n => p ^ (k_least p) ∣ n)).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ p ∈ Icc 2 R, X / ((p ^ (k_least p) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun p hp => hcard_dvd _ (pow_pos (by have := (mem_Icc.1 hp).1; omega) _)
        _ ≤ ∑ p ∈ Icc 2 R, X / (B : ℝ) :=
            Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left hX.le (by positivity)
              (by exact_mod_cast (hk_least_spec p (mem_Icc.1 hp).1).2.1.le)
    have hcard_Icc : ((Icc 2 R).card : ℝ) ≤ (R : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : R + 1 - 2 ≤ R)
    calc (A_cov.card : ℝ) ≤ ((Icc 2 R).card : ℝ) * (X / (B : ℝ)) := by simpa [Finset.sum_const, nsmul_eq_mul] using h2
      _ ≤ (R : ℝ) * (X / (B : ℝ)) := mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ ≤ √(B : ℝ) * (X / (B : ℝ)) := mul_le_mul_of_nonneg_right hR_le_sqB (by positivity)
      _ = X / √(B : ℝ) := by
          have hsqB_pos : 0 < √(B : ℝ) := Real.sqrt_pos.2 (by positivity)
          have hsq : √(B : ℝ) * √(B : ℝ) = (B : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg B)
          field_simp [hsqB_pos.ne', (show (B : ℝ) ≠ 0 by positivity)]; linarith [hsq]
  have hB_bd : (B_cov.card : ℝ) ≤ 2 * X / √(B : ℝ) := by
    have h1 : B_cov.card ≤ ∑ m ∈ Ioc R ⌊X⌋₊, ((Ioc 0 ⌊X⌋₊).filter (fun n => m ^ 2 ∣ n)).card :=
      Finset.card_biUnion_le
    have htele : ∑ m ∈ Ioc R ⌊X⌋₊, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (R : ℝ) := by
      have hterm : ∀ m ∈ Ioc R ⌊X⌋₊, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := by have := (mem_Ioc.1 hm).1; omega
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hsub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hsub1] at hm1_pos ⊢
        rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', one_mul, mul_one, show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring]
        exact one_div_le_one_div_of_le (mul_pos hm1_pos hm_pos) (by nlinarith)
      have hsum_tele : ∀ N : ℕ, R ≤ N → ∑ m ∈ Ioc R N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
          1 / (R : ℝ) - 1 / (N : ℝ) := by
        intro N hRN
        induction N, hRN using Nat.le_induction with
        | base => simp
        | succ N hRN ih =>
          have hIoc_succ : Ioc R (N + 1) = insert (N + 1) (Ioc R N) := by
            ext m; simp only [mem_Ioc, mem_insert]; omega
          rw [hIoc_succ, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
      by_cases hRX : R ≤ ⌊X⌋₊
      · calc ∑ m ∈ Ioc R ⌊X⌋₊, (1 : ℝ) / ((m : ℝ) ^ 2)
            ≤ ∑ m ∈ Ioc R ⌊X⌋₊, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := Finset.sum_le_sum hterm
          _ = 1 / (R : ℝ) - 1 / (⌊X⌋₊ : ℝ) := hsum_tele ⌊X⌋₊ hRX
          _ ≤ 1 / (R : ℝ) := by
              have hnn : (0 : ℝ) ≤ 1 / (⌊X⌋₊ : ℝ) := by positivity
              linarith
      · have hemp : Ioc R ⌊X⌋₊ = ∅ := by ext m; simp only [mem_Ioc, notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; positivity
    calc (B_cov.card : ℝ)
        ≤ ∑ m ∈ Ioc R ⌊X⌋₊, (((Ioc 0 ⌊X⌋₊).filter (fun n => m ^ 2 ∣ n)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ m ∈ Ioc R ⌊X⌋₊, X / ((m ^ 2 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun m hm => hcard_dvd _ (pow_pos (by have := (mem_Ioc.1 hm).1; omega) 2)
      _ = X * ∑ m ∈ Ioc R ⌊X⌋₊, (1 : ℝ) / ((m : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [Nat.cast_pow]; ring
      _ ≤ X * (1 / (R : ℝ)) := mul_le_mul_of_nonneg_left htele hX.le
      _ ≤ 2 * X / √(B : ℝ) := by
          have hsqB_pos : 0 < √(B : ℝ) := Real.sqrt_pos.2 (by positivity)
          rw [mul_one_div, div_le_div_iff₀ hR_pos hsqB_pos]
          nlinarith only [hsqB_le_2R, hX]
  have hcard_tot : (S_bad.card : ℝ) ≤ (A_cov.card : ℝ) + (B_cov.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A_cov B_cov)
  linarith only [hcard_tot, hA_bd, hB_bd, show X / √(B : ℝ) + 2 * X / √(B : ℝ) = 3 * X / √(B : ℝ) by ring]

/-! ## Lemma 5.1: Truncation Comparison -/

set_option maxHeartbeats 600000 in
/-- **Lemma 5.1 (Truncation Comparison)**:
There is an explicit absolute constant `C_tr = 5000000` such that for any additive `f`,
fixed `K > 1` and `0 < M < 1/4`, and normalization `(s, c)` from Lemma 4.1,
for all sufficiently large `X`,
`initialMean (fun n => (truncG f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2) X ≤
  C_tr * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2)`. -/
theorem lemma_5_1_truncation {f : ℕ → ℝ} (hf : IsAdditive f)
    {K M X₀ : ℝ} (hK : 1 < K) (hM0 : 0 < M) (hM1 : M < 1 / 4) (hX₀ : 2 ≤ X₀)
    {s c : ℝ → ℝ}
    (hs_props : ∀ X : ℝ, X₀ ≤ X →
      0 < s X ∧ normObjective f X (s X) (c X) = M ∧ ∀ c' : ℝ, M ≤ normObjective f X (s X) c')
    (hs_lim : Tendsto s atTop atTop) (hc_lim : Tendsto c atTop (𝓝 0))
    (hne1 : ∀ X : ℝ, X₀ ≤ X → ∀ p ∈ Nat.primesLE ⌊X⌋₊, |f p / s X - c X * log (p : ℝ)| ≠ 1) :
    ∀ᶠ X : ℝ in atTop,
      initialMean (fun n => (truncG f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2) X ≤
        5000000 * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2) := by
  have hK_pos : 0 < K := by linarith
  have hlog2M_gt1 : 1 ≤ log (2 / M) := by
    have hlog2 := half_le_log_two
    have h8 : (8 : ℝ) ≤ 2 / M := by rw [le_div_iff₀ hM0]; linarith
    have hlog8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle : log (8 : ℝ) ≤ log (2 / M) := Real.log_le_log (by norm_num) h8
    linarith
  -- Target error budget for `o(1)` terms: `η := M / K ^ 2 > 0`!
  let η : ℝ := M / K ^ 2
  have hη_pos : 0 < η := by positivity
  -- Step 1: Bound `initialMean (g_X^* - Z)^2 X` uniformly for large `X`!
  have hstar_ev : ∀ᶠ X : ℝ in atTop,
      initialMean (fun n => (truncGStar f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2) X ≤
        2100000 * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2) := by
    -- Require `X ≥ max X₀ (max (2 ^ (1 / M)) (exp (24000 / η)))` so `2 ≤ X ^ M` and `24000 / log X ≤ η`!
    let X_cut : ℝ := max X₀ (max (Real.exp (log 2 / M)) (Real.exp (24000 / η)))
    filter_upwards [eventually_ge_atTop X_cut] with X hX
    have hX_X0 : X₀ ≤ X := (le_max_left _ _).trans hX
    have hX_ge2 : 2 ≤ X := hX₀.trans hX_X0
    have hX_pos : 0 < X := by linarith
    have hlogX_pos : 0 < log X := Real.log_pos (by linarith)
    have hXM_ge2 : 2 ≤ X ^ M := by
      have h1 : Real.exp (log 2 / M) ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
      have h2 : log 2 / M ≤ log X := (Real.le_log_iff_exp_le hX_pos).2 h1
      have h3 : log 2 ≤ log X * M := (div_le_iff₀ hM0).1 h2
      rw [Real.rpow_def_of_pos hX_pos]
      calc (2 : ℝ) = Real.exp (log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (log X * M) := Real.exp_le_exp.2 h3
    have hlogX_big : 24000 / η ≤ log X := by
      have h1 : Real.exp (24000 / η) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
      exact (Real.le_log_iff_exp_le hX_pos).2 h1
    have ⟨_, hobj, _⟩ := hs_props X hX_X0
    have hne1_X := hne1 X hX_X0
    let P := Nat.primesLE ⌊X⌋₊
    let u := normU f X (s X) (c X)
    let T := largePrimes f X (s X) (c X)
    let S0 := smallPart f X (s X) (c X)
    let aX := smallShift f X (s X) (c X)
    let S := smallCentered f X (s X) (c X)
    let Z := truncZCentered f K X (s X) (c X)
    let gS := truncGStar f K X (s X) (c X)
    -- Extract `∑_{p ∈ T} 1/p ≤ M`, `primeMoment S0 X 2 ≤ M`, and `|S0 p| ≤ 1` for all primes `p`!
    have hsum_min_le : ∑ p ∈ P, min ((u p) ^ 2) 1 / (p : ℝ) ≤ M := by
      dsimp [normObjective] at hobj
      have heq : ∑ p ∈ P, min ((u p) ^ 2) 1 / (p : ℝ) =
          ∑ p ∈ P, min ((f p / s X - c X * log (p : ℝ)) ^ 2) 1 / (p : ℝ) :=
        Finset.sum_congr rfl fun p hp => by simp [u, normU, P, hp]
      rw [heq]; linarith [sq_nonneg (c X)]
    have hT_sub : T ⊆ P := Finset.filter_subset _ _
    have hT_mass : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤ M := by
      have heq : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) = ∑ p ∈ T, min ((u p) ^ 2) 1 / (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hgt : 1 < |u p| := (mem_filter.1 hp).2
        have hsq : 1 ≤ (u p) ^ 2 := by
          have := pow_le_pow_left₀ zero_le_one hgt.le 2; rwa [sq_abs, one_pow] at this
        rw [min_eq_right hsq]
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ =>
        div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)).trans hsum_min_le
    have hS0_bd : ∀ p : ℕ, p.Prime → |S0 p| ≤ 1 := by
      intro p hp
      dsimp [S0]; rw [smallPart_prime f X (s X) (c X) hp]
      by_cases hpT : p ∉ T
      · rw [ite_eq_left_iff.2 (fun h => (h hpT).elim)]
        by_cases hpP : p ∈ P
        · have hnot : ¬ (1 < |u p|) := fun h => hpT (mem_filter.2 ⟨hpP, h⟩)
          change |u p| ≤ 1; linarith
        · change |u p| ≤ 1; simp [u, normU, P, hpP]
      · rw [ite_eq_right_iff.2 (fun h => (hpT h).elim), abs_zero]; exact zero_le_one
    have hS0_pm2 : primeMoment S0 X 2 ≤ M := by
      dsimp [primeMoment]
      refine (Finset.sum_le_sum fun p hp => ?_).trans hsum_min_le
      have hp_pr := (Nat.mem_primesLE.1 hp).2
      dsimp [S0]; rw [smallPart_prime f X (s X) (c X) hp_pr]
      by_cases hpT : p ∉ T
      · rw [ite_eq_left_iff.2 (fun h => (h hpT).elim), sq_abs]
        have hle1 : |u p| ≤ 1 := by
          have hnot : ¬ (1 < |u p|) := fun h => hpT (mem_filter.2 ⟨hp, h⟩)
          linarith
        have hsq1 : (u p) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hle1 2; rwa [sq_abs, one_pow] at this
        change (u p) ^ 2 / (p : ℝ) ≤ min ((u p) ^ 2) 1 / (p : ℝ)
        rw [min_eq_left hsq1]
      · rw [ite_eq_right_iff.2 (fun h => (hpT h).elim), abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]
        exact div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)
    -- Pointwise 3-case bound on `(g_X^*(n) - Z(n))^2`!
    have hpt_gS : ∀ n ∈ Ioc 0 ⌊X⌋₊,
        (gS n - Z n) ^ 2 ≤
        (S n) ^ 4 / K ^ 2 +
        (if 1 ≤ omegaT T n then 4 * (S n) ^ 2 else 0) +
        9 * K ^ 2 * ((omegaT T n * (omegaT T n - 1) : ℕ) : ℝ) := by
      intro n _
      let Tn := n.primeFactors.filter (fun p => p ∈ T)
      have hZ_eq : Z n = S n + ∑ p ∈ Tn, clip K (u p) := by
        dsimp [Z, truncZCentered, S, smallCentered, truncZ, smallPart]
        have hsplit : ∑ p ∈ n.primeFactors, clip K (u p) =
            (∑ p ∈ n.primeFactors.filter (fun p => p ∉ T), clip K (u p)) +
            (∑ p ∈ Tn, clip K (u p)) := by
          rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ∈ T), add_comm]
        have hsmall_eq : ∑ p ∈ n.primeFactors, (if p ∉ T then u p else 0) =
            ∑ p ∈ n.primeFactors.filter (fun p => p ∉ T), clip K (u p) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
          have hnotT : p ∉ T := (mem_filter.1 hp).2
          have habs : |u p| ≤ K := by
            by_cases hpP : p ∈ P
            · have : ¬ (1 < |u p|) := fun h => hnotT (mem_filter.2 ⟨hpP, h⟩)
              linarith
            · simp [u, normU, P, hpP, hK_pos.le]
          exact (clip_eq_self_of_abs_le habs).symm
        rw [hsplit, hsmall_eq]; ring
      have hcard_eq : omegaT T n = Tn.card := rfl
      by_cases h0 : Tn.card = 0
      · have hemp : Tn = ∅ := Finset.card_eq_zero.1 h0
        have hgS0 : gS n = clip K (S n) := by
          dsimp [gS, truncGStar]
          rw [show n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)) = ∅ from hemp]
          simp only [Finset.sum_empty, add_zero]
          rfl
        have hZ0 : Z n = S n := by rw [hZ_eq, hemp]; simp
        rw [hgS0, hZ0, hcard_eq, h0]
        have hnot1 : ¬ (1 ≤ 0) := by omega
        simp only [hnot1, ↓reduceIte, zero_mul, Nat.cast_zero, mul_zero, add_zero]
        exact sq_clip_sub_self_le hK_pos (S n)
      · by_cases h1 : Tn.card = 1
        · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.1 h1
          have hgS1 : gS n = clip K (S n + u p) := by
            dsimp [gS, truncGStar]; rw [show n.primeFactors.filter (fun p => p ∈ T) = {p} from hp_eq, Finset.sum_singleton]
          have hZ1 : Z n = S n + clip K (u p) := by rw [hZ_eq, hp_eq, Finset.sum_singleton]
          have hdiff : |gS n - Z n| ≤ 2 * |S n| := by
            rw [hgS1, hZ1, show clip K (S n + u p) - (S n + clip K (u p)) =
              (clip K (S n + u p) - clip K (u p)) - S n by ring]
            have hlip := abs_clip_sub_clip_le K (S n + u p) (u p)
            rw [add_sub_cancel_right] at hlip
            exact (abs_sub _ _).trans (by linarith)
          have hsq : (gS n - Z n) ^ 2 ≤ 4 * (S n) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
            rw [sq_abs, mul_pow, sq_abs] at this; linarith
          rw [hcard_eq, h1]; simp only [le_refl, ↓reduceIte, Nat.sub_self, mul_zero, Nat.cast_zero, mul_zero, add_zero]
          have h4nn : 0 ≤ (S n) ^ 4 / K ^ 2 := by positivity
          linarith
        · have hge2 : 2 ≤ Tn.card := by omega
          have hdiff : |gS n - Z n| ≤ |S n| + (3 / 2) * K * (Tn.card : ℝ) := by
            rw [hZ_eq, show gS n - (S n + ∑ p ∈ Tn, clip K (u p)) =
              (gS n - ∑ p ∈ Tn, clip K (u p)) - S n by ring]
            have h1 : |gS n| ≤ K := abs_clip_le hK_pos.le _
            have h2 : |∑ p ∈ Tn, clip K (u p)| ≤ K * (Tn.card : ℝ) := by
              calc |∑ p ∈ Tn, clip K (u p)| ≤ ∑ p ∈ Tn, |clip K (u p)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _p ∈ Tn, K := Finset.sum_le_sum fun _ _ => abs_clip_le hK_pos.le _
                _ = K * (Tn.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            have htri := (abs_sub (gS n - ∑ p ∈ Tn, clip K (u p)) (S n)).trans
              (add_le_add ((abs_sub (gS n) (∑ p ∈ Tn, clip K (u p))).trans (add_le_add h1 h2)) le_rfl)
            have hK2 : K ≤ (1 / 2) * K * (Tn.card : ℝ) := by
              have : (2 : ℝ) ≤ (Tn.card : ℝ) := by exact_mod_cast hge2
              nlinarith only [this, hK_pos]
            linarith
          have hsq : (gS n - Z n) ^ 2 ≤ 2 * (S n) ^ 2 + 9 * K ^ 2 * ((Tn.card * (Tn.card - 1) : ℕ) : ℝ) := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
            rw [sq_abs] at h1
            have h2 : (|S n| + 3 / 2 * K * (Tn.card : ℝ)) ^ 2 ≤ 2 * (S n) ^ 2 + 2 * (3 / 2 * K * (Tn.card : ℝ)) ^ 2 := by
              nlinarith only [sq_nonneg (|S n| - 3 / 2 * K * (Tn.card : ℝ)), sq_abs (S n)]
            have h3 : (Tn.card : ℝ) ^ 2 ≤ 2 * ((Tn.card * (Tn.card - 1) : ℕ) : ℝ) := by
              have hN : Tn.card * Tn.card ≤ 2 * (Tn.card * (Tn.card - 1)) := by
                have : Tn.card ≤ 2 * (Tn.card - 1) := by omega
                calc Tn.card * Tn.card ≤ Tn.card * (2 * (Tn.card - 1)) := Nat.mul_le_mul_left _ this
                  _ = 2 * (Tn.card * (Tn.card - 1)) := by ring
              rw [sq]; exact_mod_cast hN
            have h4 : 2 * (3 / 2 * K * (Tn.card : ℝ)) ^ 2 ≤ 9 * K ^ 2 * ((Tn.card * (Tn.card - 1) : ℕ) : ℝ) := by
              nlinarith only [h3, sq_nonneg K]
            linarith
          rw [hcard_eq]
          have hge1 : 1 ≤ Tn.card := by omega
          simp only [hge1, ↓reduceIte]
          have h4nn : 0 ≤ (S n) ^ 4 / K ^ 2 := by positivity
          have hS2nn : 0 ≤ (S n) ^ 2 := sq_nonneg _
          linarith
    -- Bound the 3 summed terms on `Ioc 0 ⌊X⌋₊`!
    -- (1) Fourth moment of `S`:
    have hterm1 : initialMean (fun n => (S n) ^ 4 / K ^ 2) X ≤ 2000000 * M / K ^ 2 := by
      have hfm := fourth_moment_stronglyAdditive S0 (smallPart_isStronglyAdditive f X (s X) (c X)) hX_ge2
      have hpm4 : primeMoment S0 X 4 ≤ M := by
        have h1 : primeMoment S0 X 4 ≤ primeMoment S0 X 2 := by
          dsimp [primeMoment]
          refine Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
          have hb := hS0_bd p (Nat.mem_primesLE.1 hp).2
          have hsq1 : |S0 p| ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hb 2; rwa [one_pow] at this
          nlinarith only [hsq1, sq_nonneg |S0 p|, show |S0 p| ^ 4 = |S0 p| ^ 2 * |S0 p| ^ 2 by ring]
        exact h1.trans hS0_pm2
      have hpm2_sq : (primeMoment S0 X 2) ^ 2 ≤ M := by
        have h1 : (primeMoment S0 X 2) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS0_pm2 2
        nlinarith only [h1, hM0, hM1]
      have hdiv : initialMean (fun n => (S n) ^ 4 / K ^ 2) X = initialMean (fun n => (S n) ^ 4) X / K ^ 2 := by
        dsimp [initialMean]; rw [← Finset.sum_div, div_right_comm]
      rw [hdiv]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg K)
      dsimp [S, smallCentered, aX, smallShift]
      linarith only [hfm, hpm4, hpm2_sq]
    -- (2) Mixed moment `initialMean (if 1 ≤ ω_T n then 4 * (S n)^2 else 0) X`:
    have hterm2 : initialMean (fun n => if 1 ≤ omegaT T n then 4 * (S n) ^ 2 else 0) X ≤
        4000 * M ^ 2 * log (2 / M) + 24000 / log X := by
      -- Bound pointwise by `4 * ∑_{p ∈ T} (if p ∣ n then (S n)^2 else 0)`!
      have hpt2 : ∀ n ∈ Ioc 0 ⌊X⌋₊,
          (if 1 ≤ omegaT T n then 4 * (S n) ^ 2 else 0) ≤
          4 * ∑ p ∈ T, if p ∣ n then (S n) ^ 2 else 0 := by
        intro n hn
        by_cases h1 : 1 ≤ omegaT T n
        · simp only [h1, ↓reduceIte]
          have hne : (n.primeFactors.filter (fun p => p ∈ T)).Nonempty :=
            Finset.card_pos.1 (by exact h1)
          obtain ⟨p, hp⟩ := hne
          have hpT : p ∈ T := (mem_filter.1 hp).2
          have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1
          have hsingle : (S n) ^ 2 ≤ ∑ q ∈ T, if q ∣ n then (S n) ^ 2 else 0 := by
            have := Finset.single_le_sum (f := fun q => if q ∣ n then (S n) ^ 2 else 0)
              (fun _ _ => by split_ifs <;> positivity) hpT
            simpa [hpdvd] using this
          linarith
        · simp only [h1, ↓reduceIte]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      -- Swap sums and bound each `p ∈ T`!
      have hper_p : ∀ p ∈ T,
          (∑ n ∈ Ioc 0 ⌊X⌋₊, if p ∣ n then (S n) ^ 2 else 0) / X ≤
          (1 / (p : ℝ)) * (640 * M + 2 * M *
            ∑ q ∈ P.filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / (q : ℝ)) := by
        intro p hpT
        have hpP : p ∈ P := hT_sub hpT
        have hp_pr := (Nat.mem_primesLE.1 hpP).2
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
        let y : ℝ := X / (p : ℝ)
        have hy_pos : 0 < y := div_pos hX_pos hp_pos
        have hy_ge1 : 1 ≤ y := by
          rw [one_le_div hp_pos]
          exact (Nat.le_floor_iff hX_pos.le).1 (Nat.mem_primesLE.1 hpP).1
        -- Bijection `n = p * m` with `m ∈ Ioc 0 ⌊y⌋₊`, and `S0 (p * m) = S0 m` because `p ∈ T`!
        have hS0_pm : ∀ m : ℕ, 0 < m → S0 (p * m) = S0 m := by
          intro m hm
          dsimp [S0, smallPart]
          rw [Nat.primeFactors_mul hp_pr.ne_zero hm.ne', hp_pr.primeFactors]
          by_cases hpm : p ∈ m.primeFactors
          · rw [Finset.singleton_union, Finset.insert_eq_of_mem hpm]
          · rw [Finset.singleton_union, Finset.sum_insert hpm]
            have hpT' : p ∈ largePrimes f X (s X) (c X) := hpT
            simp only [hpT', not_true_eq_false, ↓reduceIte, zero_add]
        have hbij : ∑ n ∈ Ioc 0 ⌊X⌋₊, (if p ∣ n then (S n) ^ 2 else 0) =
            ∑ m ∈ Ioc 0 ⌊y⌋₊, (S m) ^ 2 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
          · intro n hn
            obtain ⟨hn_Ioc, hpd⟩ := mem_filter.1 hn
            have hn_pos := (mem_Ioc.1 hn_Ioc).1
            have hn_le := (mem_Ioc.1 hn_Ioc).2
            refine mem_Ioc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hpd) hp_pr.pos, (Nat.le_floor_iff hy_pos.le).2 ?_⟩
            rw [le_div_iff₀ hp_pos]
            have h1 : (n / p) * p = n := Nat.div_mul_cancel hpd
            have h2 : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by exact_mod_cast h1
            rw [h2]; exact (by exact_mod_cast hn_le : (n : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX_pos.le)
          · intro n₁ hn₁ n₂ hn₂ heq
            have h1 := Nat.div_mul_cancel (mem_filter.1 hn₁).2
            have h2 := Nat.div_mul_cancel (mem_filter.1 hn₂).2
            rw [← h1, ← h2, heq]
          · intro m hm
            have hm_pos := (mem_Ioc.1 hm).1
            have hm_le := (mem_Ioc.1 hm).2
            have hpm_le : p * m ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX_pos.le).2 (by
              have h1 : (m : ℝ) ≤ y := (by exact_mod_cast hm_le : (m : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy_pos.le)
              have h2 := (le_div_iff₀ hp_pos).1 h1
              rw [Nat.cast_mul]; linarith)
            exact ⟨p * m, mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.mul_pos hp_pr.pos hm_pos, hpm_le⟩, dvd_mul_right p m⟩,
              Nat.mul_div_cancel_left m hp_pr.pos⟩
          · intro n hn
            have hpd := (mem_filter.1 hn).2
            have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (mem_Ioc.1 (mem_filter.1 hn).1).1 hpd) hp_pr.pos
            have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
            change (S0 n - aX) ^ 2 = (S0 (n / p) - aX) ^ 2
            rw [← hmul, hS0_pm (n / p) hpos, Nat.mul_div_cancel_left _ hp_pr.pos]
        -- Bound `(aX - primeCenter S0 y)^2 ≤ M * ∑_{y < q ≤ X} 1 / q` by Cauchy–Schwarz!
        have hshift_sq : (aX - primeCenter S0 y) ^ 2 ≤
            M * ∑ q ∈ P.filter (fun q : ℕ => y < (q : ℝ)), (1 : ℝ) / (q : ℝ) := by
          have hy_leX : y ≤ X := div_le_self hX_pos.le (by exact_mod_cast hp_pr.one_lt.le)
          have hsub_y : Nat.primesLE ⌊y⌋₊ ⊆ P := fun q hq => by
            rw [Nat.mem_primesLE] at hq ⊢; exact ⟨hq.1.trans (Nat.floor_mono hy_leX), hq.2⟩
          have hdiff : aX - primeCenter S0 y =
              ∑ q ∈ P.filter (fun q : ℕ => y < (q : ℝ)), S0 q / (q : ℝ) := by
            dsimp [aX, smallShift, primeCenter]
            rw [← Finset.sum_sdiff hsub_y, add_sub_cancel_right]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext q; simp only [Finset.mem_sdiff, mem_filter, P, Nat.mem_primesLE]
            constructor
            · rintro ⟨⟨h1, hq⟩, hnot⟩
              refine ⟨⟨h1, hq⟩, ?_⟩
              by_contra hle; push Not at hle
              exact hnot ⟨(Nat.le_floor_iff hy_pos.le).2 hle, hq⟩
            · rintro ⟨⟨h1, hq⟩, hgt⟩
              refine ⟨⟨h1, hq⟩, fun ⟨hle, _⟩ => ?_⟩
              have := (Nat.le_floor_iff hy_pos.le).1 hle
              linarith
          rw [hdiff]
          let Qy := P.filter (fun q : ℕ => y < (q : ℝ))
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Qy
            (fun q => |S0 q| / √(q : ℝ)) (fun q => 1 / √(q : ℝ))
          have h1 : |∑ q ∈ Qy, S0 q / (q : ℝ)| ≤ ∑ q ∈ Qy, (|S0 q| / √(q : ℝ)) * (1 / √(q : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2.pos
            rw [abs_div, abs_of_pos hq_pos, mul_one_div, div_div, Real.mul_self_sqrt hq_pos.le]
          have hsq1 : (∑ q ∈ Qy, S0 q / (q : ℝ)) ^ 2 ≤ (∑ q ∈ Qy, (|S0 q| / √(q : ℝ)) * (1 / √(q : ℝ))) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
          have h2 : ∑ q ∈ Qy, (|S0 q| / √(q : ℝ)) ^ 2 ≤ M := by
            have heq : ∑ q ∈ Qy, (|S0 q| / √(q : ℝ)) ^ 2 = ∑ q ∈ Qy, |S0 q| ^ 2 / (q : ℝ) :=
              Finset.sum_congr rfl fun q hq => by
                rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
            rw [heq]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hS0_pm2
          have h3 : ∑ q ∈ Qy, (1 / √(q : ℝ)) ^ 2 = ∑ q ∈ Qy, (1 : ℝ) / (q : ℝ) :=
            Finset.sum_congr rfl fun q _ => by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
          rw [h3] at hcs
          exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => by positivity)))
        -- Bound `(1 / y) * ∑_{m ∈ Ioc 0 ⌊y⌋₊} (S m)^2 ≤ 640 * M + 2 * (aX - primeCenter S0 y)^2`!
        have hy_bd : (∑ m ∈ Ioc 0 ⌊y⌋₊, (S m) ^ 2) / y ≤
            640 * M + 2 * (aX - primeCenter S0 y) ^ 2 := by
          by_cases hy2 : 2 ≤ y
          · have hpt_m : ∀ m ∈ Ioc 0 ⌊y⌋₊,
                (S m) ^ 2 ≤ 2 * (S0 m - primeCenter S0 y) ^ 2 + 2 * (aX - primeCenter S0 y) ^ 2 := fun m _ => by
              dsimp [S, smallCentered]
              set a := S0 m - primeCenter S0 y
              set b := primeCenter S0 y - aX
              have : S0 m - aX = a + b := by ring
              rw [this]; nlinarith [sq_nonneg (a - b), show b ^ 2 = (aX - primeCenter S0 y) ^ 2 by ring]
            have htk := turan_kubilius_stronglyAdditive S0 (smallPart_isStronglyAdditive f X (s X) (c X)) hy2
            have hpm_y : primeMoment S0 y 2 ≤ M := by
              have hsub : Nat.primesLE ⌊y⌋₊ ⊆ P := fun q hq => by
                rw [Nat.mem_primesLE] at hq ⊢
                exact ⟨hq.1.trans (Nat.floor_mono (div_le_self hX_pos.le (by exact_mod_cast hp_pr.one_lt.le))), hq.2⟩
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hS0_pm2
            have hcard_y : (⌊y⌋₊ : ℝ) / y ≤ 1 := (div_le_one hy_pos).2 (Nat.floor_le hy_pos.le)
            calc (∑ m ∈ Ioc 0 ⌊y⌋₊, (S m) ^ 2) / y
                ≤ (∑ m ∈ Ioc 0 ⌊y⌋₊, (2 * (S0 m - primeCenter S0 y) ^ 2 + 2 * (aX - primeCenter S0 y) ^ 2)) / y :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_m) hy_pos.le
              _ = 2 * initialMean (fun m => (S0 m - primeCenter S0 y) ^ 2) y +
                  ((⌊y⌋₊ : ℝ) / y) * (2 * (aX - primeCenter S0 y) ^ 2) := by
                  dsimp [initialMean]
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, add_div]; ring
              _ ≤ 2 * (320 * M) + 1 * (2 * (aX - primeCenter S0 y) ^ 2) :=
                  add_le_add (by linarith [htk, hpm_y]) (mul_le_mul_of_nonneg_right hcard_y (by positivity))
              _ = 640 * M + 2 * (aX - primeCenter S0 y) ^ 2 := by ring
          · push Not at hy2
            have hfl1 : ⌊y⌋₊ = 1 := Nat.floor_eq_iff hy_pos.le |>.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
            have hIoc1 : Ioc 0 ⌊y⌋₊ = {1} := by rw [hfl1]; rfl
            have hS0_1 : S0 1 = 0 := by simp [S0, smallPart]
            have hpc_1 : primeCenter S0 y = 0 := by
              dsimp [primeCenter]; rw [hfl1]
              have hemp : Nat.primesLE 1 = ∅ := by
                ext q; simp only [Nat.mem_primesLE, notMem_empty, iff_false]
                rintro ⟨h1, hq⟩; have := hq.two_le; omega
              rw [hemp, Finset.sum_empty]
            rw [hIoc1, Finset.sum_singleton]
            have hS1 : S 1 = -aX := by change S0 1 - aX = -aX; rw [hS0_1, zero_sub]
            rw [hS1, neg_sq, hpc_1, sub_zero]
            have hdiv1 : aX ^ 2 / y ≤ aX ^ 2 := div_le_self (sq_nonneg aX) hy_ge1
            linarith [sq_nonneg aX, hM0]
        rw [hbij, show (∑ m ∈ Ioc 0 ⌊y⌋₊, (S m) ^ 2) / X = (1 / (p : ℝ)) * ((∑ m ∈ Ioc 0 ⌊y⌋₊, (S m) ^ 2) / y) by
          dsimp [y]; field_simp [hX_pos.ne', hp_pos.ne']]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [hy_bd, hshift_sq]
      -- Sum `hper_p` over `p ∈ T` and apply `prime_double_sum_bound`!
      have hdouble := prime_double_sum_bound hM0 hM1 hX_ge2 hXM_ge2 T hT_sub hT_mass
      calc initialMean (fun n => if 1 ≤ omegaT T n then 4 * (S n) ^ 2 else 0) X
          ≤ (∑ n ∈ Ioc 0 ⌊X⌋₊, 4 * ∑ p ∈ T, if p ∣ n then (S n) ^ 2 else 0) / X :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt2) hX_pos.le
        _ = 4 * ∑ p ∈ T, (∑ n ∈ Ioc 0 ⌊X⌋₊, if p ∣ n then (S n) ^ 2 else 0) / X := by
            rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
        _ ≤ 4 * ∑ p ∈ T, (1 / (p : ℝ)) * (640 * M + 2 * M *
              ∑ q ∈ P.filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_p) (by norm_num)
        _ = 2560 * M * (∑ p ∈ T, (1 : ℝ) / (p : ℝ)) +
            8 * M * ∑ p ∈ T, (1 / (p : ℝ)) *
              ∑ q ∈ P.filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / (q : ℝ) := by
            have heq : ∑ p ∈ T, (1 / (p : ℝ)) * (640 * M + 2 * M *
                ∑ q ∈ P.filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / (q : ℝ)) =
                640 * M * (∑ p ∈ T, (1 : ℝ) / (p : ℝ)) +
                2 * M * ∑ p ∈ T, (1 / (p : ℝ)) *
                  ∑ q ∈ P.filter (fun q : ℕ => X / (p : ℝ) < (q : ℝ)), (1 : ℝ) / (q : ℝ) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ => by ring
            rw [heq]; ring
        _ ≤ 2560 * M * M + 8 * M * (100 * M * log (2 / M) + 3000 / (M * log X)) :=
            add_le_add (mul_le_mul_of_nonneg_left hT_mass (by positivity))
              (mul_le_mul_of_nonneg_left hdouble (by positivity))
        _ = 2560 * M ^ 2 + 800 * M ^ 2 * log (2 / M) + 24000 / log X := by
            field_simp [hM0.ne', hlogX_pos.ne']; ring
        _ ≤ 4000 * M ^ 2 * log (2 / M) + 24000 / log X := by
            nlinarith only [hlog2M_gt1, sq_nonneg M]
    -- (3) Pair count term `9 * K^2 * initialMean (ω_T (ω_T - 1)) X ≤ 9 * K^2 * M^2`!
    have hterm3 : initialMean (fun n => 9 * K ^ 2 * ((omegaT T n * (omegaT T n - 1) : ℕ) : ℝ)) X ≤
        9 * K ^ 2 * M ^ 2 := by
      have heq : initialMean (fun n => 9 * K ^ 2 * ((omegaT T n * (omegaT T n - 1) : ℕ) : ℝ)) X =
          9 * K ^ 2 * initialMean (fun n => ((omegaT T n * (omegaT T n - 1) : ℕ) : ℝ)) X := by
        dsimp [initialMean]; rw [← Finset.mul_sum, mul_div_assoc]
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (pair_count_omegaT hX_pos (fun p hp => (Nat.mem_primesLE.1 (hT_sub hp)).2) hT_mass) (by positivity)
    -- Combine the 3 terms + `24000 / log X ≤ η = M / K^2`!
    have hlog_err : 24000 / log X ≤ M / K ^ 2 := by
      rw [div_le_iff₀ hlogX_pos]
      have h1 := (div_le_iff₀ hη_pos).1 hlogX_big
      dsimp [η] at h1; linarith
    have hsum_gS : initialMean (fun n => (gS n - Z n) ^ 2) X ≤
        initialMean (fun n => (S n) ^ 4 / K ^ 2) X +
        initialMean (fun n => if 1 ≤ omegaT T n then 4 * (S n) ^ 2 else 0) X +
        initialMean (fun n => 9 * K ^ 2 * ((omegaT T n * (omegaT T n - 1) : ℕ) : ℝ)) X := by
      dsimp [initialMean]
      rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_gS) hX_pos.le
    have hpos1 : 0 ≤ M / K ^ 2 := by positivity
    have hpos2 : 0 ≤ M ^ 2 * log (2 / M) := mul_nonneg (sq_nonneg M) (by linarith)
    have hpos3 : 0 ≤ K ^ 2 * M ^ 2 := by positivity
    linarith only [hsum_gS, hterm1, hterm2, hterm3, hlog_err, hpos1, hpos2, hpos3,
      show 2000000 * M / K ^ 2 = 2000000 * (M / K ^ 2) by ring]
  -- Step 2: Show `initialMean (g_X - g_X^*)^2 X ≤ η` for all sufficiently large `X`!
  have hdiff_ev : ∀ᶠ X : ℝ in atTop,
      initialMean (fun n => (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) X ≤ η := by
    let B : ℕ := max 4 (⌈(24 * K ^ 2 / η) ^ 2⌉₊ + 1)
    have hB4 : 4 ≤ B := le_max_left _ _
    have hB_sq : 24 * K ^ 2 / η ≤ √(B : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg B)]
      have h1 : (24 * K ^ 2 / η) ^ 2 ≤ (⌈(24 * K ^ 2 / η) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(24 * K ^ 2 / η) ^ 2⌉₊ : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right 4 _)
      exact h1.trans h2
    -- Define the finite sum of prime-power corrections `E_fin(X)` for `p^k ≤ B, k ≥ 2`!
    let F_B : Finset (ℕ × ℕ) := ((Icc 2 B) ×ˢ (Icc 2 B)).filter (fun pk => pk.1.Prime ∧ pk.1 ^ pk.2 ≤ B)
    let C_f : ℝ := ∑ pk ∈ F_B, |f (pk.1 ^ pk.2) - f pk.1|
    let C_l : ℝ := ∑ pk ∈ F_B, ((pk.2 : ℝ) - 1) * log (pk.1 : ℝ)
    have hCf_nn : 0 ≤ C_f := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hCl_nn : 0 ≤ C_l := Finset.sum_nonneg fun pk hpk => by
      have hp2 : 2 ≤ pk.1 := (mem_Icc.1 (mem_product.1 (mem_filter.1 hpk).1).1).1
      have hk2 : 2 ≤ pk.2 := (mem_Icc.1 (mem_product.1 (mem_filter.1 hpk).1).2).1
      exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ pk.2)))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < pk.1))).le
    have hlim_err : Tendsto (fun X : ℝ => C_f / s X + |c X| * C_l) atTop (𝓝 0) := by
      have h1 : Tendsto (fun X : ℝ => C_f / s X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs_lim
      have h2 : Tendsto (fun X : ℝ => |c X| * C_l) atTop (𝓝 0) := by
        simpa using (continuous_abs.continuousAt.tendsto.comp hc_lim).mul_const C_l
      simpa using h1.add h2
    have hsqrt_pos : 0 < √(η / 2) := Real.sqrt_pos.2 (by positivity)
    filter_upwards [eventually_ge_atTop X₀, hlim_err.eventually (Iio_mem_nhds hsqrt_pos)] with X hX hX_err
    have hX_ge2 : 2 ≤ X := hX₀.trans hX
    have hX_pos : 0 < X := by linarith
    have hsX_pos : 0 < s X := (hs_props X hX).1
    let S_bad := (Ioc 0 ⌊X⌋₊).filter (fun n =>
      ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p ∧ B < p ^ (n.factorization p))
    -- Pointwise bound: on `S_bad`, `(g_X - g_X^*)^2 ≤ 4 K^2`; outside `S_bad`, `|g_X - g_X^*| ≤ C_f / s X + |c X| * C_l`!
    have hgood : ∀ n ∈ Ioc 0 ⌊X⌋₊, n ∉ S_bad →
        (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2 ≤ η / 2 := by
      intro n hn hn_good
      have hn_pos : 0 < n := (mem_Ioc.1 hn).1
      have hn_le : n ≤ ⌊X⌋₊ := (mem_Ioc.1 hn).2
      -- Compare the arguments of `clip K` in `truncG` and `truncGStar`!
      have harg_diff : (f n / s X - c X * log (n : ℝ) - smallShift f X (s X) (c X)) -
          (smallCentered f X (s X) (c X) n +
            ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)), normU f X (s X) (c X) p) =
          ∑ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
            ((f (p ^ (n.factorization p)) - f p) / s X - c X * ((n.factorization p : ℝ) - 1) * log (p : ℝ)) := by
        have hdecomp : f n / s X - c X * log (n : ℝ) =
            ∑ p ∈ n.primeFactors, (f (p ^ (n.factorization p)) / s X - c X * ((n.factorization p : ℝ) * log (p : ℝ))) := by
          rw [hf.eq_sum_primeFactors_pow hn_pos, log_eq_sum_primeFactors_factorization hn_pos,
            Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hu_sum : smallPart f X (s X) (c X) n +
            ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)), normU f X (s X) (c X) p =
            ∑ p ∈ n.primeFactors, (f p / s X - c X * log (p : ℝ)) := by
          dsimp [smallPart]
          rw [← Finset.sum_filter, add_comm,
            Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ∈ largePrimes f X (s X) (c X))]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_le : p ≤ ⌊X⌋₊ := (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hp)).trans hn_le
          have hpP : p ∈ Nat.primesLE ⌊X⌋₊ := Nat.mem_primesLE.2 ⟨hp_le, hp_pr⟩
          simp [normU, hpP]
        dsimp [smallCentered]
        rw [show f n / s X - c X * log (n : ℝ) - smallShift f X (s X) (c X) -
          (smallPart f X (s X) (c X) n - smallShift f X (s X) (c X) +
            ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)), normU f X (s X) (c X) p) =
          (f n / s X - c X * log (n : ℝ)) - (smallPart f X (s X) (c X) n +
            ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)), normU f X (s X) (c X) p) by ring,
          hdecomp, hu_sum, ← Finset.sum_sub_distrib]
        have hrew : ∑ p ∈ n.primeFactors,
            (f (p ^ n.factorization p) / s X - c X * (↑(n.factorization p) * log ↑p) - (f p / s X - c X * log ↑p)) =
            ∑ p ∈ n.primeFactors,
              ((f (p ^ (n.factorization p)) - f p) / s X - c X * ((n.factorization p : ℝ) - 1) * log (p : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
        have hlt2 : ¬ 2 ≤ n.factorization p := fun h => hpnot (mem_filter.2 ⟨hp, h⟩)
        have hge1 : 1 ≤ n.factorization p :=
          (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) hn_pos.ne').1
            (Nat.dvd_of_mem_primeFactors hp)
        have heq1 : n.factorization p = 1 := by omega
        rw [heq1, pow_one, Nat.cast_one]; ring
      -- Since `n ∉ S_bad`, every `p ∈ n.primeFactors` with `k = n.factorization p ≥ 2` has `(p, k) ∈ F_B`!
      have hlip := abs_clip_sub_clip_le K
        (f n / s X - c X * log (n : ℝ) - smallShift f X (s X) (c X))
        (smallCentered f X (s X) (c X) n +
          ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)), normU f X (s X) (c X) p)
      dsimp [truncG, truncGStar]
      rw [harg_diff] at hlip
      have hbound_abs : |∑ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
          ((f (p ^ (n.factorization p)) - f p) / s X - c X * ((n.factorization p : ℝ) - 1) * log (p : ℝ))| ≤
          C_f / s X + |c X| * C_l := by
        let G_n := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
        have himg_sub : G_n.image (fun p => (p, n.factorization p)) ⊆ F_B := by
          intro pk hpk
          obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.1 hpk
          have hp_pf := (mem_filter.1 hpG).1
          have hk2 := (mem_filter.1 hpG).2
          have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
          have hpk_leB : p ^ (n.factorization p) ≤ B := by
            by_contra hgt; push Not at hgt
            exact hn_good (mem_filter.2 ⟨hn, p, hp_pf, hk2, hgt⟩)
          have hp_leB : p ≤ B := (Nat.le_self_pow (by omega : n.factorization p ≠ 0) p).trans hpk_leB
          have hk_leB : n.factorization p ≤ B :=
            ((Nat.lt_two_pow_self (n := n.factorization p)).le.trans (Nat.pow_le_pow_left hp_pr.two_le _)).trans hpk_leB
          exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨hp_pr.two_le, hp_leB⟩, mem_Icc.2 ⟨hk2, hk_leB⟩⟩, hp_pr, hpk_leB⟩
        have htri : |∑ p ∈ G_n, ((f (p ^ (n.factorization p)) - f p) / s X - c X * ((n.factorization p : ℝ) - 1) * log (p : ℝ))| ≤
            ∑ p ∈ G_n, (|f (p ^ (n.factorization p)) - f p| / s X + |c X| * (((n.factorization p : ℝ) - 1) * log (p : ℝ))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hpG => ?_)
          have hp_pr := Nat.prime_of_mem_primeFactors (mem_filter.1 hpG).1
          have hk2 := (mem_filter.1 hpG).2
          have hlog_nn : 0 ≤ log (p : ℝ) := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).le
          have hk1_nn : 0 ≤ (n.factorization p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n.factorization p : ℝ) := by exact_mod_cast hk2
            linarith
          calc |(f (p ^ (n.factorization p)) - f p) / s X - c X * ((n.factorization p : ℝ) - 1) * log (p : ℝ)|
              ≤ |(f (p ^ (n.factorization p)) - f p) / s X| + |c X * (((n.factorization p : ℝ) - 1) * log (p : ℝ))| := by
                rw [mul_assoc]; exact abs_sub _ _
            _ = |f (p ^ (n.factorization p)) - f p| / s X + |c X| * (((n.factorization p : ℝ) - 1) * log (p : ℝ)) := by
                rw [abs_div, abs_of_pos hsX_pos, abs_mul, abs_of_nonneg (mul_nonneg hk1_nn hlog_nn)]
        have hsum_img : ∑ p ∈ G_n, (|f (p ^ (n.factorization p)) - f p| / s X + |c X| * (((n.factorization p : ℝ) - 1) * log (p : ℝ))) =
            ∑ pk ∈ G_n.image (fun p => (p, n.factorization p)),
              (|f (pk.1 ^ pk.2) - f pk.1| / s X + |c X| * (((pk.2 : ℝ) - 1) * log (pk.1 : ℝ))) := by
          rw [Finset.sum_image (fun p₁ _ p₂ _ h => (Prod.mk.inj h).1)]
        have hsum_FB : ∑ pk ∈ F_B, (|f (pk.1 ^ pk.2) - f pk.1| / s X + |c X| * (((pk.2 : ℝ) - 1) * log (pk.1 : ℝ))) =
            C_f / s X + |c X| * C_l := by
          dsimp [C_f, C_l]; rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
        refine htri.trans (hsum_img.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun pk hpk _ => ?_).trans hsum_FB.le))
        have hp2 : 2 ≤ pk.1 := (mem_Icc.1 (mem_product.1 (mem_filter.1 hpk).1).1).1
        have hk2 : 2 ≤ pk.2 := (mem_Icc.1 (mem_product.1 (mem_filter.1 hpk).1).2).1
        exact add_nonneg (div_nonneg (abs_nonneg _) hsX_pos.le)
          (mul_nonneg (abs_nonneg _) (mul_nonneg (sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ pk.2)))
            (Real.log_pos (by exact_mod_cast (by omega : 1 < pk.1))).le))
      have habs_le : |clip K (f n / s X - c X * log (n : ℝ) - smallShift f X (s X) (c X)) -
          clip K (smallCentered f X (s X) (c X) n +
            ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)), normU f X (s X) (c X) p)| ≤ √(η / 2) :=
        hlip.trans (hbound_abs.trans (Set.mem_Iio.1 hX_err).le)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hbad : ∀ n : ℕ, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2 ≤ 4 * K ^ 2 := fun n => by
      have h1 := abs_clip_le hK_pos.le (f n / s X - c X * log (n : ℝ) - smallShift f X (s X) (c X))
      have h2 := abs_clip_le hK_pos.le (smallCentered f X (s X) (c X) n +
        ∑ p ∈ n.primeFactors.filter (fun p => p ∈ largePrimes f X (s X) (c X)), normU f X (s X) (c X) p)
      have htri : |truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n| ≤ 2 * K := by
        dsimp [truncG, truncGStar]; exact (abs_sub _ _).trans (by linarith)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
      rw [sq_abs, mul_pow] at hsq; linarith
    have hSbad_sub : S_bad ⊆ Ioc 0 ⌊X⌋₊ := Finset.filter_subset _ _
    have hsplit : ∑ n ∈ Ioc 0 ⌊X⌋₊, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2 =
        (∑ n ∈ S_bad, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) +
        (∑ n ∈ (Ioc 0 ⌊X⌋₊) \ S_bad, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) := by
      rw [← Finset.sum_sdiff hSbad_sub, add_comm]
    dsimp [initialMean]
    rw [hsplit, add_div]
    have hpart1 : (∑ n ∈ S_bad, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) / X ≤ η / 2 := by
      have hcard := card_large_prime_pow_dvd_le hX_pos hB4
      calc (∑ n ∈ S_bad, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) / X
          ≤ (∑ _n ∈ S_bad, 4 * K ^ 2) / X :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hbad n) hX_pos.le
        _ = (S_bad.card : ℝ) * (4 * K ^ 2) / X := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * X / √(B : ℝ)) * (4 * K ^ 2) / X :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hX_pos.le
        _ = 12 * K ^ 2 / √(B : ℝ) := by field_simp [hX_pos.ne']; ring
        _ ≤ η / 2 := by
            have hsqB_pos : 0 < √(B : ℝ) := Real.sqrt_pos.2 (by positivity)
            rw [div_le_iff₀ hsqB_pos]
            have h1 := (div_le_iff₀ hη_pos).1 hB_sq
            nlinarith only [h1, hη_pos, hsqB_pos]
    have hpart2 : (∑ n ∈ (Ioc 0 ⌊X⌋₊) \ S_bad, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) / X ≤ η / 2 := by
      have hcard_le : (((Ioc 0 ⌊X⌋₊) \ S_bad).card : ℝ) ≤ X := by
        have h1 : ((Ioc 0 ⌊X⌋₊) \ S_bad).card ≤ ⌊X⌋₊ :=
          (Finset.card_le_card Finset.sdiff_subset).trans (by rw [Nat.card_Ioc, Nat.sub_zero])
        exact (by exact_mod_cast h1 : (((Ioc 0 ⌊X⌋₊) \ S_bad).card : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX_pos.le)
      calc (∑ n ∈ (Ioc 0 ⌊X⌋₊) \ S_bad, (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) / X
          ≤ (∑ _n ∈ (Ioc 0 ⌊X⌋₊) \ S_bad, η / 2) / X :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn => hgood n (Finset.mem_sdiff.1 hn).1 (Finset.mem_sdiff.1 hn).2) hX_pos.le
        _ = (((Ioc 0 ⌊X⌋₊) \ S_bad).card : ℝ) / X * (η / 2) := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
        _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right ((div_le_one hX_pos).2 hcard_le) (by positivity)
        _ = η / 2 := one_mul _
    linarith only [hpart1, hpart2]
  -- Step 3: Combine Step 1 and Step 2 via `(g_X - Z)^2 ≤ 2 (g_X - g_X^*)^2 + 2 (g_X^* - Z)^2`!
  filter_upwards [eventually_ge_atTop X₀, hstar_ev, hdiff_ev] with X hX hstar hdiff
  have hX_pos : 0 < X := by linarith
  have hpt : ∀ n ∈ Ioc 0 ⌊X⌋₊,
      (truncG f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2 ≤
      2 * (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2 +
      2 * (truncGStar f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2 := fun n _ => by
    set a := truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n
    set b := truncGStar f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n
    have : truncG f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n = a + b := by ring
    rw [this]; nlinarith [sq_nonneg (a - b)]
  have hcomb : initialMean (fun n => (truncG f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2) X ≤
      2 * initialMean (fun n => (truncG f K X (s X) (c X) n - truncGStar f K X (s X) (c X) n) ^ 2) X +
      2 * initialMean (fun n => (truncGStar f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2) X := by
    dsimp [initialMean]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hX_pos.le
  have hpos1 : 0 ≤ M / K ^ 2 := by positivity
  have hpos2 : 0 ≤ M ^ 2 * log (2 / M) := mul_nonneg (sq_nonneg M) (by linarith)
  have hpos3 : 0 ≤ K ^ 2 * M ^ 2 := by positivity
  dsimp [η] at hdiff
  linarith only [hcomb, hstar, hdiff, hpos1, hpos2, hpos3]

/-! ## Lemma 5.2: Variance Lower Bound via Ruzsa -/

/-- **Lemma 5.2 (Variance Lower Bound for `z_X`)**:
There exist absolute constants `c₀ > 0` and `C₀ > 0` such that for any `f`, fixed `K > 1`
and `0 < M < 1/4`, and normalization `(s, c)` from Lemma 4.1, for all sufficiently large `X`:
- `primeMoment (truncZ f K X (s X) (c X)) X 2 ≤ K ^ 2 * M`, and
- `initialMean (fun n => (truncZ f K X (s X) (c X) n - primeCenter (truncZ f K X (s X) (c X)) X) ^ 2) X ≥ c₀ * M - C₀ * K ^ 2 * M ^ 2`. -/
theorem lemma_5_2_variance_lower :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ (f : ℕ → ℝ) {K M X₀ : ℝ}, 1 < K → 0 < M → M < 1 / 4 → 2 ≤ X₀ →
        ∀ {s c : ℝ → ℝ},
          (∀ X : ℝ, X₀ ≤ X →
            0 < s X ∧ normObjective f X (s X) (c X) = M ∧ ∀ c' : ℝ, M ≤ normObjective f X (s X) c') →
          Tendsto c atTop (𝓝 0) →
          (∀ X : ℝ, X₀ ≤ X → ∀ p ∈ Nat.primesLE ⌊X⌋₊, |f p / s X - c X * log (p : ℝ)| ≠ 1) →
          (∀ X : ℝ, X₀ ≤ X →
            ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p => |f p / s X - c X * log (p : ℝ)| < 1),
              (f p / s X - c X * log (p : ℝ)) * log (p : ℝ) / (p : ℝ) = c X) →
          ∀ᶠ X : ℝ in atTop,
            primeMoment (truncZ f K X (s X) (c X)) X 2 ≤ K ^ 2 * M ∧
            c₀ * M - C₀ * K ^ 2 * M ^ 2 ≤
              initialMean (fun n => (truncZ f K X (s X) (c X) n - primeCenter (truncZ f K X (s X) (c X)) X) ^ 2) X := by
  obtain ⟨C_R, hCR_pos, hRuzsa⟩ := ruzsa_variance_lower_stronglyAdditive
  refine ⟨1 / (2 * C_R), 8 / C_R, by positivity, by positivity, ?_⟩
  intro f K M X₀ hK hM0 _hM1 hX₀ s c hs_props hc_lim hne1 hmin_cond
  have hK_pos : 0 < K := by linarith
  have hc_small : ∀ᶠ X : ℝ in atTop, |c X| < √(M / 18) := by
    have hpos : |(0 : ℝ)| < √(M / 18) := by rw [abs_zero]; exact Real.sqrt_pos.2 (by positivity)
    exact (continuous_abs.continuousAt.tendsto.comp hc_lim).eventually (Iio_mem_nhds hpos)
  filter_upwards [eventually_ge_atTop (max X₀ (Real.exp 136)), hc_small] with X hX hc_bd
  have hX_X0 : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX_ge2 : 2 ≤ X := hX₀.trans hX_X0
  have hX_pos : 0 < X := by linarith
  have hlogX_136 : 136 ≤ log X := (Real.le_log_iff_exp_le hX_pos).2 ((le_max_right _ _).trans hX)
  have hlogX_pos : 0 < log X := by linarith
  have ⟨_, hobj, _⟩ := hs_props X hX_X0
  let P := Nat.primesLE ⌊X⌋₊
  let u := normU f X (s X) (c X)
  let v : ℕ → ℝ := fun p => clip K (u p)
  let z := truncZ f K X (s X) (c X)
  let T := largePrimes f X (s X) (c X)
  have hz_p : ∀ p : ℕ, p.Prime → z p = v p := fun p hp => truncZ_prime f K X (s X) (c X) hp
  -- Energy sum `∑_{p ≤ X} min (u_p^2) 1 / p = M - c_X^2`!
  have hE_eq : ∑ p ∈ P, min ((u p) ^ 2) 1 / (p : ℝ) = M - (c X) ^ 2 := by
    dsimp [normObjective] at hobj
    have heq : ∑ p ∈ P, min ((u p) ^ 2) 1 / (p : ℝ) =
        ∑ p ∈ P, min ((f p / s X - c X * log (p : ℝ)) ^ 2) 1 / (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by simp [u, normU, P, hp]
    rw [heq]; linarith
  have hv_sq_lo : M - (c X) ^ 2 ≤ ∑ p ∈ P, (v p) ^ 2 / (p : ℝ) := by
    rw [← hE_eq]
    refine Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
    by_cases h1 : |u p| ≤ 1
    · have hu_leK : |u p| ≤ K := h1.trans hK.le
      rw [show v p = u p from clip_eq_self_of_abs_le hu_leK]
      exact min_le_left _ _
    · push Not at h1
      have hv1 : 1 ≤ |v p| := by
        dsimp [v, clip]
        rcases le_or_gt 0 (u p) with hu | hu
        · rw [abs_of_nonneg hu] at h1
          have hge1 : 1 ≤ min (u p) K := le_min h1.le hK.le
          have hmax : 1 ≤ max (-K) (min (u p) K) := le_max_of_le_right hge1
          rw [abs_of_nonneg (by linarith)]; exact hmax
        · rw [abs_of_neg hu] at h1
          have hle1 : min (u p) K ≤ -1 := (min_le_left _ _).trans (by linarith)
          have hmax : max (-K) (min (u p) K) ≤ -1 := max_le (by linarith) hle1
          rw [abs_of_nonpos (by linarith)]; linarith
      have hsq1 : 1 ≤ (v p) ^ 2 := by
        have := pow_le_pow_left₀ zero_le_one hv1 2; rwa [sq_abs, one_pow] at this
      exact (min_le_right _ _).trans hsq1
  have hv_sq_hi : primeMoment z X 2 ≤ K ^ 2 * M := by
    dsimp [primeMoment]
    have hpt : ∀ p ∈ P, |z p| ^ 2 / (p : ℝ) ≤ K ^ 2 * (min ((u p) ^ 2) 1 / (p : ℝ)) := by
      intro p hp
      rw [hz_p p (Nat.mem_primesLE.1 hp).2, sq_abs, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
      by_cases h1 : |u p| ≤ 1
      · have hsq1 : (u p) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs, one_pow] at this
        rw [show v p = u p from clip_eq_self_of_abs_le (h1.trans hK.le), min_eq_left hsq1]
        have hK1 : 1 ≤ K ^ 2 := by nlinarith only [hK]
        exact le_mul_of_one_le_left (sq_nonneg _) hK1
      · push Not at h1
        have hsq1 : 1 ≤ (u p) ^ 2 := by
          have := pow_le_pow_left₀ zero_le_one h1.le 2; rwa [sq_abs, one_pow] at this
        rw [min_eq_right hsq1, mul_one]
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le hK_pos.le (u p)) 2
        rwa [sq_abs] at this
    calc ∑ p ∈ P, |z p| ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ P, K ^ 2 * (min ((u p) ^ 2) 1 / (p : ℝ)) := Finset.sum_le_sum hpt
      _ = K ^ 2 * (M - (c X) ^ 2) := by rw [← Finset.mul_sum, hE_eq]
      _ ≤ K ^ 2 * M := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (c X)]) (sq_nonneg K)
  refine ⟨hv_sq_hi, ?_⟩
  -- Bound `|∑_{p ≤ X} v p * log p / p| ≤ |c X| + K * M * log X`!
  have hT_sub : T ⊆ P := Finset.filter_subset _ _
  have hT_mass : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤ M := by
    have heq : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) = ∑ p ∈ T, min ((u p) ^ 2) 1 / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hgt : 1 < |u p| := (mem_filter.1 hp).2
      have hsq : 1 ≤ (u p) ^ 2 := by
        have := pow_le_pow_left₀ zero_le_one hgt.le 2; rwa [sq_abs, one_pow] at this
      rw [min_eq_right hsq]
    rw [heq]
    have hsum_le : ∑ p ∈ P, min ((u p) ^ 2) 1 / (p : ℝ) ≤ M := by linarith [hE_eq, sq_nonneg (c X)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ =>
      div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)).trans hsum_le
  have hlog_sum_bd : |∑ p ∈ P, v p * log (p : ℝ) / (p : ℝ)| ≤ |c X| + K * M * log X := by
    have hsplit : ∑ p ∈ P, v p * log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ P \ T, v p * log (p : ℝ) / (p : ℝ)) + ∑ p ∈ T, v p * log (p : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_sdiff hT_sub, add_comm]
    have hsdiff_eq : P \ T = P.filter (fun p => |f p / s X - c X * log (p : ℝ)| < 1) := by
      ext p; simp only [Finset.mem_sdiff, T, largePrimes, mem_filter]
      constructor
      · rintro ⟨hpP, hnot⟩
        have hnotgt : ¬ (1 < |u p|) := fun h => hnot ⟨hpP, h⟩
        have hne := hne1 X hX_X0 p hpP
        have hup : u p = f p / s X - c X * log (p : ℝ) := by simp [u, normU, P, hpP]
        rw [hup] at hnotgt
        exact ⟨hpP, lt_of_le_of_ne (not_lt.1 hnotgt) hne⟩
      · rintro ⟨hpP, hlt⟩
        have hup : u p = f p / s X - c X * log (p : ℝ) := by simp [u, normU, P, hpP]
        exact ⟨hpP, fun ⟨_, hgt⟩ => by rw [show normU f X (s X) (c X) p = u p from rfl, hup] at hgt; linarith⟩
    have hsmall_part : ∑ p ∈ P \ T, v p * log (p : ℝ) / (p : ℝ) = c X := by
      calc ∑ p ∈ P \ T, v p * log (p : ℝ) / (p : ℝ)
          = ∑ p ∈ P.filter (fun p => |f p / s X - c X * log (p : ℝ)| < 1),
              (f p / s X - c X * log (p : ℝ)) * log (p : ℝ) / (p : ℝ) := by
            rw [hsdiff_eq]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpP := (mem_filter.1 hp).1
            have hlt := (mem_filter.1 hp).2
            have hup : u p = f p / s X - c X * log (p : ℝ) := by simp [u, normU, P, hpP]
            have hv_eq : v p = u p := clip_eq_self_of_abs_le (by rw [hup]; linarith)
            rw [hv_eq, hup]
        _ = c X := hmin_cond X hX_X0
    have hT_part : |∑ p ∈ T, v p * log (p : ℝ) / (p : ℝ)| ≤ K * M * log X := by
      calc |∑ p ∈ T, v p * log (p : ℝ) / (p : ℝ)|
          ≤ ∑ p ∈ T, |v p * log (p : ℝ) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ T, K * log X * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
            have hpP := hT_sub hp
            have hp_pr := (Nat.mem_primesLE.1 hpP).2
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
            have hp_leX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).1 (Nat.mem_primesLE.1 hpP).1
            have hlog_nn : 0 ≤ log (p : ℝ) := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).le
            have hlog_le : log (p : ℝ) ≤ log X := Real.log_le_log hp_pos hp_leX
            rw [abs_div, abs_mul, abs_of_pos hp_pos, abs_of_nonneg hlog_nn, mul_one_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul (abs_clip_le hK_pos.le _) hlog_le hlog_nn hK_pos.le) hp_pos.le
        _ = K * log X * ∑ p ∈ T, (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ K * log X * M := mul_le_mul_of_nonneg_left hT_mass (by positivity)
        _ = K * M * log X := by ring
    rw [hsplit, hsmall_part]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hT_part)
  -- Lower bound `∑_{p ≤ X} (log p)^2 / p ≥ (log X)^2 / 4` via `sum_log_sq_div_prime_asymp`!
  have hD_lo : (log X) ^ 2 / 4 ≤ ∑ p ∈ P, (log (p : ℝ)) ^ 2 / (p : ℝ) := by
    have hasymp := sum_log_sq_div_prime_asymp hX_ge2
    have h1 := (abs_le.1 hasymp).1
    nlinarith only [h1, hlogX_136]
  have hD_pos : 0 < ∑ p ∈ P, (log (p : ℝ)) ^ 2 / (p : ℝ) := lt_of_lt_of_le (by positivity) hD_lo
  -- Apply `hRuzsa` to `z` with `a = primeCenter z X`!
  obtain ⟨lam, hlam⟩ := hRuzsa z (truncZ_isStronglyAdditive f K X (s X) (c X)) hX_ge2 (primeCenter z X)
  have hquad_lb : (∑ p ∈ P, (v p) ^ 2 / (p : ℝ)) -
      (∑ p ∈ P, v p * log (p : ℝ) / (p : ℝ)) ^ 2 / (∑ p ∈ P, (log (p : ℝ)) ^ 2 / (p : ℝ)) ≤
      ∑ p ∈ P, (z p - lam * log (p : ℝ)) ^ 2 / (p : ℝ) := by
    set A := ∑ p ∈ P, (v p) ^ 2 / (p : ℝ)
    set B := ∑ p ∈ P, v p * log (p : ℝ) / (p : ℝ)
    set D := ∑ p ∈ P, (log (p : ℝ)) ^ 2 / (p : ℝ)
    have hexpand : ∑ p ∈ P, (z p - lam * log (p : ℝ)) ^ 2 / (p : ℝ) = A - 2 * lam * B + lam ^ 2 * D := by
      have hterm : ∀ p ∈ P, (z p - lam * log (p : ℝ)) ^ 2 / (p : ℝ) =
          (v p) ^ 2 / (p : ℝ) - 2 * lam * (v p * log (p : ℝ) / (p : ℝ)) + lam ^ 2 * ((log (p : ℝ)) ^ 2 / (p : ℝ)) := by
        intro p hp; rw [hz_p p (Nat.mem_primesLE.1 hp).2]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexpand, sub_le_iff_le_add]
    have hcs : 0 ≤ (lam * √D - B / √D) ^ 2 := sq_nonneg _
    have hsqD : √D ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hsqD_pos : 0 < √D := Real.sqrt_pos.2 hD_pos
    have hexp2 : (lam * √D - B / √D) ^ 2 = lam ^ 2 * D - 2 * lam * B + B ^ 2 / D := by
      field_simp [hsqD_pos.ne', hD_pos.ne']
      rw [show (√D) ^ 2 = D from hsqD]; ring
    linarith only [hcs, hexp2]
  -- Bound the subtracted ratio `B^2 / D ≤ 8 (c X)^2 + 8 K^2 M^2`!
  have hB2_D : (∑ p ∈ P, v p * log (p : ℝ) / (p : ℝ)) ^ 2 / (∑ p ∈ P, (log (p : ℝ)) ^ 2 / (p : ℝ)) ≤
      8 * (c X) ^ 2 + 8 * K ^ 2 * M ^ 2 := by
    have hB_sq : (∑ p ∈ P, v p * log (p : ℝ) / (p : ℝ)) ^ 2 ≤ 2 * (c X) ^ 2 + 2 * (K * M * log X) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hlog_sum_bd 2
      rw [sq_abs] at h1
      nlinarith only [h1, sq_nonneg (|c X| - K * M * log X), sq_abs (c X)]
    have h1 : (2 * (c X) ^ 2 + 2 * (K * M * log X) ^ 2) / ((log X) ^ 2 / 4) =
        8 * (c X) ^ 2 / (log X) ^ 2 + 8 * K ^ 2 * M ^ 2 := by
      field_simp [hlogX_pos.ne']; ring
    have hlog_ge1 : (1 : ℝ) ≤ (log X) ^ 2 := by nlinarith only [hlogX_136]
    have hdiv_le : 8 * (c X) ^ 2 / (log X) ^ 2 ≤ 8 * (c X) ^ 2 :=
      div_le_self (by positivity) hlog_ge1
    calc (∑ p ∈ P, v p * log (p : ℝ) / (p : ℝ)) ^ 2 / (∑ p ∈ P, (log (p : ℝ)) ^ 2 / (p : ℝ))
        ≤ (2 * (c X) ^ 2 + 2 * (K * M * log X) ^ 2) / ((log X) ^ 2 / 4) :=
          div_le_div₀ (by positivity) hB_sq (by positivity) hD_lo
      _ = 8 * (c X) ^ 2 / (log X) ^ 2 + 8 * K ^ 2 * M ^ 2 := h1
      _ ≤ 8 * (c X) ^ 2 + 8 * K ^ 2 * M ^ 2 := by linarith
  have hc_sq_small : 9 * (c X) ^ 2 ≤ M / 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hc_bd.le 2
    rw [sq_abs, Real.sq_sqrt (by positivity)] at h1
    linarith
  have hmain_CR : (1 / 2) * M - 8 * K ^ 2 * M ^ 2 ≤
      C_R * initialMean (fun n => (z n - primeCenter z X) ^ 2) X := by
    dsimp [initialMean]
    linarith only [hlam, sq_nonneg lam, hquad_lb, hv_sq_lo, hB2_D, hc_sq_small]
  calc 1 / (2 * C_R) * M - 8 / C_R * K ^ 2 * M ^ 2
      = ((1 / 2) * M - 8 * K ^ 2 * M ^ 2) / C_R := by field_simp [hCR_pos.ne']
    _ ≤ initialMean (fun n => (z n - primeCenter z X) ^ 2) X := (div_le_iff₀ hCR_pos).2 (by linarith)

end

end Erdos1122
