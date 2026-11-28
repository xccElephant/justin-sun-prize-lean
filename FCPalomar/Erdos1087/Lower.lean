/-
Copyright 2026 Chucheng Xiang.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FCPalomar.Erdos1087.Common
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient

/-!
# Erdős–Purdy $\Omega(n^3 \log n)$ lower bound for Erdős Problem 1087

Constructs $n$-point planar sets (a $\sqrt{n} \times \sqrt{n}$ integer grid padded with distinct
auxiliary points) containing $\Omega(n^3 \log n)$ degenerate $4$-subsets via:
1. Quadruple-dyadic summation of Euler's totient $\sum_{4 < c \le 4^J} \varphi(c)/c^2 \ge (J-1)/16$.
2. Injective Brahmagupta–Fibonacci equal-norm lattice displacements $((ac+bd, ad-bc), (ac-bd, ad+bc))$.
3. Counting translated equal-length non-overlapping segment pairs inside the grid.
-/

@[expose] public section

namespace Erdos1087Proof

open Finset

lemma totient_upper_half_two_mul {c : ℕ} (hc : 3 ≤ c) :
    2 * ((Ioo (c / 2) c).filter (Nat.Coprime c)).card = Nat.totient c := by
  let U := (Ioo (c / 2) c).filter (Nat.Coprime c)
  let L := (Ioo 0 ((c + 1) / 2)).filter (Nat.Coprime c)
  have hdisj : Disjoint U L := by
    rw [disjoint_left]
    intro d hdU hdL
    rw [mem_filter, mem_Ioo] at hdU hdL
    omega
  have hunion : U ∪ L = (range c).filter (Nat.Coprime c) := by
    ext d
    simp only [U, L, mem_union, mem_filter, mem_Ioo, mem_range]
    constructor
    · rintro (⟨⟨_, hdc⟩, hcop⟩ | ⟨⟨_, hd2⟩, hcop⟩)
      · exact ⟨hdc, hcop⟩
      · exact ⟨by omega, hcop⟩
    · rintro ⟨hdc, hcop⟩
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · rw [Nat.coprime_zero_right] at hcop
          omega
        · exact hpos
      have h2d : 2 * d ≠ c := by
        intro heq
        have hdvd1 : d ∣ c := ⟨2, by omega⟩
        have hdvd2 : d ∣ d := dvd_rfl
        have hd1 : d = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd1 hdvd2
        omega
      by_cases hlt : d < (c + 1) / 2
      · exact Or.inr ⟨⟨hd0, hlt⟩, hcop⟩
      · exact Or.inl ⟨⟨by omega, hdc⟩, hcop⟩
  have hbij : U.card = L.card := by
    refine card_bij (fun d _ ↦ c - d) ?_ ?_ ?_
    · intro d hdU
      rw [mem_filter, mem_Ioo] at hdU ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (Nat.coprime_self_sub_right (le_of_lt hdU.1.2)).mpr hdU.2
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [mem_filter, mem_Ioo] at hd₁ hd₂
      omega
    · intro e heL
      rw [mem_filter, mem_Ioo] at heL
      refine ⟨c - e, ?_, by omega⟩
      rw [mem_filter, mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (Nat.coprime_self_sub_right (by omega : e ≤ c)).mpr heL.2
  have htot : ((range c).filter (Nat.Coprime c)).card = Nat.totient c := rfl
  rw [← htot, ← hunion, card_union_of_disjoint hdisj, ← hbij]
  ring

lemma two_mul_sum_Icc : ∀ N : ℕ, 2 * ∑ m ∈ Icc 1 N, m = N * (N + 1)
  | 0 => by simp
  | N + 1 => by
    have hsplit : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : N + 1 ∉ Icc 1 N := by simp
    rw [hsplit, sum_insert hnot, mul_add, two_mul_sum_Icc N]
    ring

lemma sum_totient_mul_div (N : ℕ) :
    2 * ∑ c ∈ Icc 1 N, Nat.totient c * (N / c) = N * (N + 1) := by
  have hdiv_card : ∀ c ∈ Icc 1 N, ((Icc 1 N).filter (fun m ↦ c ∣ m)).card = N / c := by
    intro c hc
    rw [mem_Icc] at hc
    have himg : (Icc 1 N).filter (fun m ↦ c ∣ m) = (Icc 1 (N / c)).image (fun k ↦ c * k) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp at hm1
          · omega
        · exact Nat.le_div_iff_mul_le hc.1 |>.mpr (by simpa [mul_comm] using hmN)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
        · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
        · have := Nat.div_mul_le_self N c
          nlinarith
    rw [himg, card_image_of_injective _ (fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left hc.1 hxy),
      Nat.card_Icc]
    have := Nat.div_pos hc.2 hc.1
    omega
  have hswap : ∑ c ∈ Icc 1 N, Nat.totient c * (N / c) = ∑ m ∈ Icc 1 N, m := by
    calc
      ∑ c ∈ Icc 1 N, Nat.totient c * (N / c)
          = ∑ c ∈ Icc 1 N, Nat.totient c * ((Icc 1 N).filter (fun m ↦ c ∣ m)).card := by
              refine sum_congr rfl (fun c hc ↦ ?_)
              rw [hdiv_card c hc]
      _ = ∑ c ∈ Icc 1 N, ∑ m ∈ Icc 1 N, (if c ∣ m then Nat.totient c else 0) := by
            refine sum_congr rfl (fun c _ ↦ ?_)
            rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ m ∈ Icc 1 N, ∑ c ∈ Icc 1 N, (if c ∣ m then Nat.totient c else 0) := sum_comm
      _ = ∑ m ∈ Icc 1 N, m := by
            refine sum_congr rfl (fun m hm ↦ ?_)
            rw [mem_Icc] at hm
            rw [← sum_filter]
            have hdivs : (Icc 1 N).filter (fun c ↦ c ∣ m) = m.divisors := by
              ext c
              simp only [mem_filter, mem_Icc, Nat.mem_divisors]
              constructor
              · rintro ⟨_, hcm⟩
                exact ⟨hcm, by omega⟩
              · rintro ⟨hcm, hm0⟩
                have hclem : c ≤ m := Nat.le_of_dvd (by omega) hcm
                have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcm (by omega)
                exact ⟨⟨hcpos, hclem.trans hm.2⟩, hcm⟩
            rw [hdivs, Nat.sum_totient]
  rw [hswap, two_mul_sum_Icc]

lemma dyadic_block_totient_lb {M : ℕ} (hM : 1 ≤ M) :
    M ^ 2 ≤ ∑ c ∈ Ioc M (4 * M), Nat.totient c := by
  have hsplit : Icc 1 (4 * M) = Icc 1 M ∪ Ioc M (4 * M) := by
    ext c; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 M) (Ioc M (4 * M)) := by
    rw [disjoint_left]; intro c hc1 hc2; rw [mem_Icc] at hc1; rw [mem_Ioc] at hc2; omega
  have htot4M := sum_totient_mul_div (4 * M)
  rw [hsplit, sum_union hdisj, mul_add] at htot4M
  have hlow : 2 * ∑ c ∈ Icc 1 M, Nat.totient c * (4 * M / c) ≤ 7 * M * (M + 1) := by
    have hterm : ∀ c ∈ Icc 1 M, Nat.totient c * (4 * M / c) ≤ 7 * (Nat.totient c * (M / c)) := by
      intro c hc
      rw [mem_Icc] at hc
      have hdiv_pos : 1 ≤ M / c := Nat.div_pos hc.2 hc.1
      have h4div : 4 * M / c ≤ 4 * (M / c) + 3 := by
        have hlt : 4 * M < c * (4 * (M / c) + 4) := by
          have hmod := Nat.div_add_mod M c
          have hrem : M % c < c := Nat.mod_lt M hc.1
          nlinarith
        have := Nat.div_lt_of_lt_mul hlt
        omega
      have h7 : 4 * M / c ≤ 7 * (M / c) := by omega
      calc
        Nat.totient c * (4 * M / c) ≤ Nat.totient c * (7 * (M / c)) := Nat.mul_le_mul_left _ h7
        _ = 7 * (Nat.totient c * (M / c)) := by ring
    calc
      2 * ∑ c ∈ Icc 1 M, Nat.totient c * (4 * M / c)
          ≤ 2 * ∑ c ∈ Icc 1 M, 7 * (Nat.totient c * (M / c)) :=
              Nat.mul_le_mul_left 2 (sum_le_sum hterm)
      _ = 7 * (2 * ∑ c ∈ Icc 1 M, Nat.totient c * (M / c)) := by rw [← mul_sum]; ring
      _ = 7 * M * (M + 1) := by rw [sum_totient_mul_div M]; ring
  have hhigh : 2 * ∑ c ∈ Ioc M (4 * M), Nat.totient c * (4 * M / c) ≤
      6 * ∑ c ∈ Ioc M (4 * M), Nat.totient c := by
    have hterm : ∀ c ∈ Ioc M (4 * M), Nat.totient c * (4 * M / c) ≤ 3 * Nat.totient c := by
      intro c hc
      rw [mem_Ioc] at hc
      have h3 : 4 * M / c ≤ 3 := by
        have hlt : 4 * M < c * 4 := by omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      calc
        Nat.totient c * (4 * M / c) ≤ Nat.totient c * 3 := Nat.mul_le_mul_left _ h3
        _ = 3 * Nat.totient c := by ring
    calc
      2 * ∑ c ∈ Ioc M (4 * M), Nat.totient c * (4 * M / c)
          ≤ 2 * ∑ c ∈ Ioc M (4 * M), 3 * Nat.totient c :=
              Nat.mul_le_mul_left 2 (sum_le_sum hterm)
      _ = 6 * ∑ c ∈ Ioc M (4 * M), Nat.totient c := by rw [← mul_sum]; ring
  nlinarith [htot4M, hlow, hhigh, hM]

lemma dyadic_totient_inv_sq_lb :
    ∀ J : ℕ, 1 ≤ J →
      ((J - 1 : ℕ) : ℝ) / 16 ≤ ∑ c ∈ Ioc 4 (4 ^ J), (Nat.totient c : ℝ) / (c : ℝ) ^ 2
  | 0, hJ => by omega
  | 1, _ => by simp
  | J + 1, _ => by
    by_cases hJ0 : J = 0
    · subst hJ0; simp
    · have hJ1 : 1 ≤ J := by omega
      have ih := dyadic_totient_inv_sq_lb J hJ1
      have hpow_ge : 4 ≤ 4 ^ J := by
        calc
          4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ J := Nat.pow_le_pow_right (by norm_num) hJ1
      have hsplit : Ioc 4 (4 ^ (J + 1)) = Ioc 4 (4 ^ J) ∪ Ioc (4 ^ J) (4 * 4 ^ J) := by
        ext c
        simp only [mem_Ioc, mem_union]
        have hp : 4 ^ (J + 1) = 4 * 4 ^ J := by ring
        omega
      have hdisj : Disjoint (Ioc 4 (4 ^ J)) (Ioc (4 ^ J) (4 * 4 ^ J)) := by
        rw [disjoint_left]
        intro c hc1 hc2; rw [mem_Ioc] at hc1 hc2; omega
      rw [hsplit, sum_union hdisj]
      have hblock : (1 / 16 : ℝ) ≤ ∑ c ∈ Ioc (4 ^ J) (4 * 4 ^ J), (Nat.totient c : ℝ) / (c : ℝ) ^ 2 := by
        let M := 4 ^ J
        have hM1 : 1 ≤ M := Nat.one_le_pow J 4 (by norm_num)
        have hMpos : (0 : ℝ) < M := by positivity
        have hsum_nat := dyadic_block_totient_lb hM1
        have hsum_r : (M : ℝ) ^ 2 ≤ ∑ c ∈ Ioc M (4 * M), (Nat.totient c : ℝ) := by
          exact_mod_cast hsum_nat
        calc
          (1 / 16 : ℝ) = ((M : ℝ) ^ 2) / (16 * (M : ℝ) ^ 2) := by field_simp [hMpos.ne']
          _ ≤ (∑ c ∈ Ioc M (4 * M), (Nat.totient c : ℝ)) / (16 * (M : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right hsum_r (by positivity)
          _ = ∑ c ∈ Ioc M (4 * M), (Nat.totient c : ℝ) / (16 * (M : ℝ) ^ 2) := sum_div _ _ _
          _ ≤ ∑ c ∈ Ioc M (4 * M), (Nat.totient c : ℝ) / (c : ℝ) ^ 2 := by
                refine sum_le_sum (fun c hc ↦ ?_)
                rw [mem_Ioc] at hc
                have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
                have hcle : (c : ℝ) ^ 2 ≤ 16 * (M : ℝ) ^ 2 := by
                  have hc4M : (c : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hc.2
                  nlinarith
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hcpos 2) hcle
      have hsub_eq : ((J + 1 - 1 : ℕ) : ℝ) / 16 = ((J - 1 : ℕ) : ℝ) / 16 + 1 / 16 := by
        have hj : J + 1 - 1 = (J - 1) + 1 := by omega
        rw [hj]; push_cast; ring
      linarith

def bfDomain (K : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Icc 1 K ×ˢ Icc 1 K) ×ˢ (Icc 1 K ×ˢ Icc 1 K)).filter
    (fun t ↦ 2 * t.1.2 < t.1.1 ∧ 4 < t.2.1 ∧ t.2.1 / 2 < t.2.2 ∧
      t.2.2 < t.2.1 ∧ Nat.Coprime t.2.1 t.2.2 ∧ 2 * t.1.1 * t.2.1 ≤ K)

def bfDisp (t : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := t.1.1; let b := t.1.2; let c := t.2.1; let d := t.2.2
  ((a * c + b * d, a * d - b * c), (a * c - b * d, a * d + b * c))

lemma bfDisp_props {K : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ bfDomain K) :
    let u := (bfDisp t).1
    let v := (bfDisp t).2
    0 < u.1 ∧ u.1 ≤ K ∧ 0 < u.2 ∧ u.2 ≤ K ∧
    0 < v.1 ∧ v.1 ≤ K ∧ 0 < v.2 ∧ v.2 ≤ K ∧
    ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) := by
  rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [bfDomain, mem_filter, mem_product, mem_Icc] at ht
  rcases ht with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, h2b, hc4, hd2, hdc, _, h2ac⟩
  have hbd_lt_ac : b * d < a * c := by nlinarith
  have hbc_lt_ad : b * c < a * d := by
    have ha' : 2 * b + 1 ≤ a := by omega
    have hd' : c + 1 ≤ 2 * d := by omega
    nlinarith
  dsimp [bfDisp]
  have had_le : a * d - b * c ≤ K := (Nat.sub_le _ _).trans (by nlinarith)
  have hac_le : a * c - b * d ≤ K := (Nat.sub_le _ _).trans (by nlinarith)
  refine ⟨by omega, by nlinarith, by omega, had_le, by omega, hac_le, by nlinarith, by nlinarith, ?_⟩
  have hsub1 : ((a * d - b * c : ℕ) : ℝ) = (a : ℝ) * d - (b : ℝ) * c := by
    rw [Nat.cast_sub hbc_lt_ad.le]; push_cast; ring
  have hsub2 : ((a * c - b * d : ℕ) : ℝ) = (a : ℝ) * c - (b : ℝ) * d := by
    rw [Nat.cast_sub hbd_lt_ac.le]; push_cast; ring
  push_cast [hsub1, hsub2]
  ring

lemma bfDisp_injOn (K : ℕ) : Set.InjOn bfDisp ↑(bfDomain K) := by
  rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ h₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h₂ heq
  simp only [mem_coe, bfDomain, mem_filter, mem_product, mem_Icc] at h₁ h₂
  rcases h₁ with ⟨⟨⟨ha₁, hb₁⟩, ⟨hc₁, hd₁⟩⟩, h2b₁, _, hd2₁, hdc₁, hcop₁, _⟩
  rcases h₂ with ⟨⟨⟨ha₂, hb₂⟩, ⟨hc₂, hd₂⟩⟩, h2b₂, _, hd2₂, hdc₂, hcop₂, _⟩
  have hbd₁ : b₁ * d₁ ≤ a₁ * c₁ := by nlinarith
  have hbd₂ : b₂ * d₂ ≤ a₂ * c₂ := by nlinarith
  have hbc₁ : b₁ * c₁ ≤ a₁ * d₁ := by
    have : 2 * b₁ + 1 ≤ a₁ := by omega
    have : c₁ + 1 ≤ 2 * d₁ := by omega
    nlinarith
  have hbc₂ : b₂ * c₂ ≤ a₂ * d₂ := by
    have : 2 * b₂ + 1 ≤ a₂ := by omega
    have : c₂ + 1 ≤ 2 * d₂ := by omega
    nlinarith
  dsimp [bfDisp] at heq
  rcases Prod.mk.inj heq with ⟨hu, hv⟩
  rcases Prod.mk.inj hu with ⟨hu1, hu2⟩
  rcases Prod.mk.inj hv with ⟨hv1, hv2⟩
  have hac : a₁ * c₁ = a₂ * c₂ := by omega
  have hbd : b₁ * d₁ = b₂ * d₂ := by omega
  have had : a₁ * d₁ = a₂ * d₂ := by omega
  have hbc : b₁ * c₁ = b₂ * c₂ := by omega
  have ha_eq : a₁ = a₂ := by
    have hg1 : Nat.gcd (a₁ * c₁) (a₁ * d₁) = a₁ := by
      rw [Nat.gcd_mul_left, hcop₁.gcd_eq_one, mul_one]
    have hg2 : Nat.gcd (a₂ * c₂) (a₂ * d₂) = a₂ := by
      rw [Nat.gcd_mul_left, hcop₂.gcd_eq_one, mul_one]
    rw [← hg1, hac, had, hg2]
  subst ha_eq
  have hc_eq : c₁ = c₂ := Nat.eq_of_mul_eq_mul_left ha₁.1 hac
  have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left ha₁.1 had
  subst hc_eq; subst hd_eq
  have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right hc₁.1 hbc
  subst hb_eq
  rfl

lemma bfDomain_card_lb {J : ℕ} (hJ : 2 ≤ J) :
    let K : ℕ := 16 * 4 ^ J
    (K : ℝ) ^ 2 * ((J - 1 : ℕ) : ℝ) / (2 ^ 13 : ℝ) ≤ ((bfDomain K).card : ℝ) := by
  intro K
  let subForC (c : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Ioc ((K / (2 * c)) / 2) (K / (2 * c)) ×ˢ Icc 1 ((K / (2 * c)) / 4)) ×ˢ
      ({c} ×ˢ ((Ioo (c / 2) c).filter (Nat.Coprime c)))
  let UnionSet := (Ioc 4 (4 ^ J)).biUnion subForC
  have hsub : UnionSet ⊆ bfDomain K := by
    intro t ht
    rw [mem_biUnion] at ht
    rcases ht with ⟨c, hcIoc, htc⟩
    rw [mem_Ioc] at hcIoc
    rcases t with ⟨⟨a, b⟩, ⟨c', d⟩⟩
    simp only [subForC, mem_product, mem_Ioc, mem_Icc, mem_singleton, mem_filter, mem_Ioo] at htc
    rcases htc with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ⟨hc_eq, ⟨hd1, hd2⟩, hcop⟩⟩
    subst c'
    have hA_ge8 : 8 ≤ K / (2 * c) := by
      apply Nat.le_div_iff_mul_le (by omega) |>.mpr
      dsimp [K]
      nlinarith [hcIoc.2]
    have h2ac : 2 * a * c ≤ K := by
      calc
        2 * a * c ≤ 2 * (K / (2 * c)) * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 ha2)
        _ = (K / (2 * c)) * (2 * c) := by ring
        _ ≤ K := Nat.div_mul_le_self K (2 * c)
    have ha_pos : 4 < a := by omega
    have hb_lt : 2 * b < a := by omega
    have haK : a ≤ K := by nlinarith
    have hbK : b ≤ K := by nlinarith
    have hcK : c ≤ K := by nlinarith
    simp only [bfDomain, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨⟨by omega, haK⟩, ⟨hb1, hbK⟩⟩, ⟨⟨by omega, hcK⟩, ⟨by omega, by omega⟩⟩⟩,
      hb_lt, hcIoc.1, hd1, hd2, hcop, h2ac⟩
  have hdisj : (Ioc 4 (4 ^ J) : Set ℕ).PairwiseDisjoint subForC := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr (fun t ht1 ht2 ↦ ?_)
    simp only [subForC, mem_product, mem_singleton] at ht1 ht2
    exact hne (ht1.2.1.symm.trans ht2.2.1)
  have hcard_eq : UnionSet.card = ∑ c ∈ Ioc 4 (4 ^ J), (subForC c).card :=
    card_biUnion hdisj
  have hterm_lb : ∀ c ∈ Ioc 4 (4 ^ J),
      (K : ℝ) ^ 2 / 512 * ((Nat.totient c : ℝ) / (c : ℝ) ^ 2) ≤ ((subForC c).card : ℝ) := by
    intro c hc
    rw [mem_Ioc] at hc
    let A := K / (2 * c)
    have hA_ge8 : 8 ≤ A := by
      dsimp [A, K]
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by nlinarith [hc.2])
    have hK_le : K ≤ 4 * c * A := by
      have hdiv := Nat.div_add_mod K (2 * c)
      have hrem : K % (2 * c) < 2 * c := Nat.mod_lt K (by omega)
      dsimp [A] at hA_ge8 ⊢
      nlinarith [hA_ge8]
    have hcard_sub : (subForC c).card =
        (A - A / 2) * (A / 4) * ((Ioo (c / 2) c).filter (Nat.Coprime c)).card := by
      dsimp [subForC]
      rw [card_product, card_product, card_product, Nat.card_Ioc, Nat.card_Icc, card_singleton]
      have : A / 4 + 1 - 1 = A / 4 := by omega
      rw [this, one_mul]
    have ha_lb : (K : ℝ) / (8 * (c : ℝ)) ≤ ((A - A / 2 : ℕ) : ℝ) := by
      have hnat : K ≤ 8 * c * (A - A / 2) := by
        have : A ≤ 2 * (A - A / 2) := by omega
        nlinarith [hK_le]
      have hr : (K : ℝ) ≤ 8 * (c : ℝ) * ((A - A / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
      have hcpos : (0 : ℝ) < 8 * (c : ℝ) := by positivity
      exact (div_le_iff₀ hcpos).mpr (by linarith)
    have hb_lb : (K : ℝ) / (32 * (c : ℝ)) ≤ ((A / 4 : ℕ) : ℝ) := by
      have hnat : K ≤ 32 * c * (A / 4) := by
        have : A ≤ 8 * (A / 4) := by omega
        nlinarith [hK_le]
      have hr : (K : ℝ) ≤ 32 * (c : ℝ) * ((A / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
      have hcpos : (0 : ℝ) < 32 * (c : ℝ) := by positivity
      exact (div_le_iff₀ hcpos).mpr (by linarith)
    have hd_eq : 2 * (((Ioo (c / 2) c).filter (Nat.Coprime c)).card : ℝ) = (Nat.totient c : ℝ) := by
      exact_mod_cast totient_upper_half_two_mul (by omega : 3 ≤ c)
    have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
    have hab_lb : ((K : ℝ) / (8 * (c : ℝ))) * ((K : ℝ) / (32 * (c : ℝ))) ≤
        ((A - A / 2 : ℕ) : ℝ) * ((A / 4 : ℕ) : ℝ) :=
      mul_le_mul ha_lb hb_lb (by positivity) (by positivity)
    have hprod_lb := mul_le_mul_of_nonneg_right hab_lb
      (Nat.cast_nonneg ((Ioo (c / 2) c).filter (Nat.Coprime c)).card)
    have hcard_r : ((subForC c).card : ℝ) =
        ((A - A / 2 : ℕ) : ℝ) * ((A / 4 : ℕ) : ℝ) *
          (((Ioo (c / 2) c).filter (Nat.Coprime c)).card : ℝ) := by
      exact_mod_cast hcard_sub
    rw [hcard_r]
    calc
      (K : ℝ) ^ 2 / 512 * ((Nat.totient c : ℝ) / (c : ℝ) ^ 2)
          = ((K : ℝ) / (8 * (c : ℝ))) * ((K : ℝ) / (32 * (c : ℝ))) *
              (((Ioo (c / 2) c).filter (Nat.Coprime c)).card : ℝ) := by
                rw [← hd_eq]; field_simp [hcpos.ne']; ring
      _ ≤ ((A - A / 2 : ℕ) : ℝ) * ((A / 4 : ℕ) : ℝ) *
            (((Ioo (c / 2) c).filter (Nat.Coprime c)).card : ℝ) := hprod_lb
  have hdyad := dyadic_totient_inv_sq_lb J (by omega : 1 ≤ J)
  have hsum_lb : (K : ℝ) ^ 2 * ((J - 1 : ℕ) : ℝ) / (2 ^ 13 : ℝ) ≤ (UnionSet.card : ℝ) := by
    rw [hcard_eq, Nat.cast_sum]
    calc
      (K : ℝ) ^ 2 * ((J - 1 : ℕ) : ℝ) / (2 ^ 13 : ℝ)
          = ((K : ℝ) ^ 2 / 512) * (((J - 1 : ℕ) : ℝ) / 16) := by ring
      _ ≤ ((K : ℝ) ^ 2 / 512) * (∑ c ∈ Ioc 4 (4 ^ J), (Nat.totient c : ℝ) / (c : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hdyad (by positivity)
      _ = ∑ c ∈ Ioc 4 (4 ^ J), (K : ℝ) ^ 2 / 512 * ((Nat.totient c : ℝ) / (c : ℝ) ^ 2) :=
            mul_sum _ _ _
      _ ≤ ∑ c ∈ Ioc 4 (4 ^ J), ((subForC c).card : ℝ) := sum_le_sum hterm_lb
  exact hsum_lb.trans (Nat.cast_le.mpr (card_le_card hsub))

noncomputable def gridPts1087 (m : ℕ) : Finset (ℝ × ℝ) :=
  (range m ×ˢ range m).image (fun p : ℕ × ℕ ↦ ((p.1 : ℝ), (p.2 : ℝ)))

noncomputable def padPts1087 (r : ℕ) : Finset (ℝ × ℝ) :=
  (range r).image (fun i : ℕ ↦ (-1 - (i : ℝ), (0 : ℝ)))

def validConfigs1087 (K : ℕ) : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  bfDomain K ×ˢ ((range K ×ˢ range K) ×ˢ (Ico (2 * K) (3 * K) ×ˢ Ico (2 * K) (3 * K)))

def mkOrdQuad1087 (cfg : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let uv := bfDisp cfg.1
  let x := cfg.2.1
  let y := cfg.2.2
  ((((x.1 : ℝ), (x.2 : ℝ)), (((x.1 + uv.1.1 : ℕ) : ℝ), ((x.2 + uv.1.2 : ℕ) : ℝ))),
   (((y.1 : ℝ), (y.2 : ℝ)), (((y.1 + uv.2.1 : ℕ) : ℝ), ((y.2 + uv.2.2 : ℕ) : ℝ))))

lemma mkOrdQuad1087_injOn (K : ℕ) : Set.InjOn mkOrdQuad1087 ↑(validConfigs1087 K) := by
  rintro ⟨t₁, ⟨⟨x1a, x2a⟩, ⟨y1a, y2a⟩⟩⟩ h₁ ⟨t₂, ⟨⟨x1b, x2b⟩, ⟨y1b, y2b⟩⟩⟩ h₂ heq
  rw [mem_coe, validConfigs1087, mem_product] at h₁ h₂
  dsimp [mkOrdQuad1087] at heq
  rcases Prod.mk.inj heq with ⟨hpq1, hpq2⟩
  rcases Prod.mk.inj hpq1 with ⟨hp1, hq1⟩
  rcases Prod.mk.inj hpq2 with ⟨hp2, hq2⟩
  have hx1 : x1a = x1b := Nat.cast_injective (Prod.mk.inj hp1).1
  have hx2 : x2a = x2b := Nat.cast_injective (Prod.mk.inj hp1).2
  have hy1 : y1a = y1b := Nat.cast_injective (Prod.mk.inj hp2).1
  have hy2 : y2a = y2b := Nat.cast_injective (Prod.mk.inj hp2).2
  subst hx1; subst hx2; subst hy1; subst hy2
  have hu1 : (bfDisp t₁).1.1 = (bfDisp t₂).1.1 := by
    have := Nat.cast_injective (Prod.mk.inj hq1).1; omega
  have hu2 : (bfDisp t₁).1.2 = (bfDisp t₂).1.2 := by
    have := Nat.cast_injective (Prod.mk.inj hq1).2; omega
  have hv1 : (bfDisp t₁).2.1 = (bfDisp t₂).2.1 := by
    have := Nat.cast_injective (Prod.mk.inj hq2).1; omega
  have hv2 : (bfDisp t₁).2.2 = (bfDisp t₂).2.2 := by
    have := Nat.cast_injective (Prod.mk.inj hq2).2; omega
  have hdisp : bfDisp t₁ = bfDisp t₂ := by
    ext <;> assumption
  have ht : t₁ = t₂ := bfDisp_injOn K h₁.1 h₂.1 hdisp
  subst ht
  rfl

open scoped Classical in
theorem degQuadCount_lower_bound {n : ℕ} (hn : 1024 ^ 2 ≤ n) :
    ∃ P : Finset (ℝ × ℝ), P.card = n ∧
      (n : ℝ) ^ 3 * Real.log n ≤ (12 * (2 : ℝ) ^ 45 * Real.log 4) * (degQuadCount P : ℝ) := by
  let m₀ : ℕ := Nat.sqrt n
  have hm₀_ge : 1024 ≤ m₀ := Nat.le_sqrt.mpr (by omega)
  have hm₀_sq_le : m₀ ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hn_lt_succ : n < (m₀ + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  let J : ℕ := Nat.log 4 (m₀ / 64)
  have hJ : 2 ≤ J := by
    have h16 : 16 ≤ m₀ / 64 := by omega
    have hlog16 : Nat.log 4 16 = 2 := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
    rw [← hlog16]
    exact Nat.log_mono_right h16
  let K : ℕ := 16 * 4 ^ J
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have h4K_le : 4 * K ≤ m₀ := by
    have hp : 4 ^ J ≤ m₀ / 64 := Nat.pow_log_le_self 4 (by omega)
    dsimp [K]; omega
  have hm₀_lt_16K : m₀ < 16 * K := by
    have hlt : m₀ / 64 < 4 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m₀ / 64)
    have hp : 4 ^ (J + 1) = 4 * 4 ^ J := by ring
    dsimp [K]; omega
  let P : Finset (ℝ × ℝ) := gridPts1087 m₀ ∪ padPts1087 (n - m₀ ^ 2)
  have hdisj_P : Disjoint (gridPts1087 m₀) (padPts1087 (n - m₀ ^ 2)) := by
    rw [disjoint_left]
    intro p hp1 hp2
    rw [gridPts1087, mem_image] at hp1
    rw [padPts1087, mem_image] at hp2
    rcases hp1 with ⟨⟨i, j⟩, _, rfl⟩
    rcases hp2 with ⟨k, _, heq⟩
    have hfst := (Prod.mk.inj heq).1
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hgrid_card : (gridPts1087 m₀).card = m₀ ^ 2 := by
    rw [gridPts1087, card_image_of_injective]
    · simp [sq]
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2)
  have hpad_card : (padPts1087 (n - m₀ ^ 2)).card = n - m₀ ^ 2 := by
    rw [padPts1087, card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      have h1 := (Prod.mk.inj h).1
      have : (i₁ : ℝ) = (i₂ : ℝ) := by linarith
      exact Nat.cast_injective this
  have hPcard : P.card = n := by
    rw [card_union_of_disjoint hdisj_P, hgrid_card, hpad_card]
    omega
  refine ⟨P, hPcard, ?_⟩
  let Deg4 := (P.powersetCard 4).filter hasRepeatedDistSq
  let Tuples := Deg4.biUnion (fun S ↦ (S ×ˢ S) ×ˢ (S ×ˢ S))
  have himg_sub : (validConfigs1087 K).image mkOrdQuad1087 ⊆ Tuples := by
    intro q hq
    rw [mem_image] at hq
    rcases hq with ⟨cfg, hcfg, rfl⟩
    rcases cfg with ⟨t, ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩⟩
    simp only [validConfigs1087, mem_product, mem_range, mem_Ico] at hcfg
    rcases hcfg with ⟨ht, ⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
    obtain ⟨hu1_pos, hu1_le, hu2_pos, hu2_le, hv1_pos, hv1_le, hv2_pos, hv2_le, hnorm⟩ :=
      bfDisp_props ht
    let u := (bfDisp t).1
    let v := (bfDisp t).2
    let p₁ : ℝ × ℝ := ((x₁ : ℝ), (x₂ : ℝ))
    let q₁ : ℝ × ℝ := (((x₁ + u.1 : ℕ) : ℝ), ((x₂ + u.2 : ℕ) : ℝ))
    let p₂ : ℝ × ℝ := ((y₁ : ℝ), (y₂ : ℝ))
    let q₂ : ℝ × ℝ := (((y₁ + v.1 : ℕ) : ℝ), ((y₂ + v.2 : ℕ) : ℝ))
    have hchain1 : p₁.1 < q₁.1 := by dsimp [p₁, q₁, u]; exact_mod_cast (by omega : x₁ < x₁ + (bfDisp t).1.1)
    have hchain2 : q₁.1 < p₂.1 := by dsimp [q₁, p₂, u]; exact_mod_cast (by omega : x₁ + (bfDisp t).1.1 < y₁)
    have hchain3 : p₂.1 < q₂.1 := by dsimp [p₂, q₂, v]; exact_mod_cast (by omega : y₁ < y₁ + (bfDisp t).2.1)
    have hmemP : ∀ a b : ℕ, a < m₀ → b < m₀ → ((a : ℝ), (b : ℝ)) ∈ P := by
      intro a b ha hb
      refine mem_union_left _ ?_
      rw [gridPts1087, mem_image]
      exact ⟨(a, b), mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hb⟩, rfl⟩
    have hp₁P : p₁ ∈ P := hmemP x₁ x₂ (by omega) (by omega)
    have hq₁P : q₁ ∈ P := hmemP (x₁ + (bfDisp t).1.1) (x₂ + (bfDisp t).1.2) (by omega) (by omega)
    have hp₂P : p₂ ∈ P := hmemP y₁ y₂ (by omega) (by omega)
    have hq₂P : q₂ ∈ P := hmemP (y₁ + (bfDisp t).2.1) (y₂ + (bfDisp t).2.2) (by omega) (by omega)
    let S : Finset (ℝ × ℝ) := {p₁, q₁, p₂, q₂}
    have hScard : S.card = 4 := by
      have hn1 : p₁ ∉ ({q₁, p₂, q₂} : Finset (ℝ × ℝ)) := by
        simp only [mem_insert, mem_singleton]
        rintro (h | h | h) <;> have := congrArg Prod.fst h <;> linarith
      have hn2 : q₁ ∉ ({p₂, q₂} : Finset (ℝ × ℝ)) := by
        simp only [mem_insert, mem_singleton]
        rintro (h | h) <;> have := congrArg Prod.fst h <;> linarith
      have hn3 : p₂ ≠ q₂ := fun h ↦ by have := congrArg Prod.fst h; linarith
      dsimp [S]
      rw [card_insert_of_notMem hn1, card_insert_of_notMem hn2, card_pair hn3]
    have hSP : S ⊆ P := by
      intro z hz
      simp only [S, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hSrep : hasRepeatedDistSq S := by
      have he1 : s(p₁, q₁) ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag) := by
        rw [mem_filter, mem_sym2_iff]
        refine ⟨?_, ?_⟩
        · intro z hz; rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> simp [S]
        · rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Prod.fst h; linarith
      have he2 : s(p₂, q₂) ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag) := by
        rw [mem_filter, mem_sym2_iff]
        refine ⟨?_, ?_⟩
        · intro z hz; rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> simp [S]
        · rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Prod.fst h; linarith
      have hne12 : s(p₁, q₁) ≠ s(p₂, q₂) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> have := congrArg Prod.fst h <;> linarith
      have hd1 : distSq1087 p₁ q₁ = (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 := by
        dsimp [distSq1087, p₁, q₁]; push_cast; ring
      have hd2 : distSq1087 p₂ q₂ = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by
        dsimp [distSq1087, p₂, q₂]; push_cast; ring
      exact hasRepeatedDistSq_of_two_edges he1 he2 hne12 (by rw [sym2DistSq1087_mk, sym2DistSq1087_mk, hd1, hd2]; exact hnorm)
    have hSDeg : S ∈ Deg4 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSP, hScard⟩, hSrep⟩
    rw [mem_biUnion]
    refine ⟨S, hSDeg, ?_⟩
    dsimp [mkOrdQuad1087]
    change ((p₁, q₁), (p₂, q₂)) ∈ (S ×ˢ S) ×ˢ (S ×ˢ S)
    simp [S]
  have hvalid_card : ((validConfigs1087 K).image mkOrdQuad1087).card =
      (bfDomain K).card * K ^ 4 := by
    rw [card_image_of_injOn (mkOrdQuad1087_injOn K), validConfigs1087,
      card_product, card_product, card_product, card_product, card_range, Nat.card_Ico]
    have : 3 * K - 2 * K = K := by omega
    rw [this]
    ring
  have hTuples_le : Tuples.card ≤ 256 * degQuadCount P := by
    calc
      Tuples.card ≤ ∑ S ∈ Deg4, ((S ×ˢ S) ×ˢ (S ×ˢ S)).card := card_biUnion_le
      _ = ∑ S ∈ Deg4, 256 := by
            refine sum_congr rfl (fun S hS ↦ ?_)
            have hSc : S.card = 4 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
            simp [hSc]
      _ = 256 * degQuadCount P := by simp [Deg4, degQuadCount, mul_comm]
  have hcount_nat : (bfDomain K).card * K ^ 4 ≤ 256 * degQuadCount P := by
    rw [← hvalid_card]
    exact (card_le_card himg_sub).trans hTuples_le
  have hcount_r : ((bfDomain K).card : ℝ) * (K : ℝ) ^ 4 ≤ 256 * (degQuadCount P : ℝ) := by
    exact_mod_cast hcount_nat
  have hbf_lb := bfDomain_card_lb hJ
  have hK6J : (K : ℝ) ^ 6 * ((J - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 21 * (degQuadCount P : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hbf_lb (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 4)
    dsimp at hbf_lb hmul
    linarith
  have hn_le_K2 : (n : ℝ) ≤ 256 * (K : ℝ) ^ 2 := by
    have hnat : n ≤ (16 * K) ^ 2 := by
      have : m₀ + 1 ≤ 16 * K := by omega
      exact hn_lt_succ.le.trans (Nat.pow_le_pow_left this 2)
    have hr : (n : ℝ) ≤ ((16 * K : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
    push_cast at hr
    linarith
  have hn3_le : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ 24 * (K : ℝ) ^ 6 := by
    have h1 : (n : ℝ) ^ 3 ≤ (256 * (K : ℝ) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_K2 3
    linarith
  have hlogn_le : Real.log n ≤ 12 * ((J - 1 : ℕ) : ℝ) * Real.log 4 := by
    have hnat : n ≤ 4 ^ (12 * (J - 1)) := by
      have hK_pow : 16 * K = 4 ^ (J + 4) := by dsimp [K]; ring
      have hn_pow : n ≤ 4 ^ (2 * J + 8) := by
        calc
          n ≤ (16 * K) ^ 2 := by
            have : m₀ + 1 ≤ 16 * K := by omega
            exact hn_lt_succ.le.trans (Nat.pow_le_pow_left this 2)
          _ = (4 ^ (J + 4)) ^ 2 := by rw [hK_pow]
          _ = 4 ^ (2 * J + 8) := by ring
      exact hn_pow.trans (Nat.pow_le_pow_right (by norm_num) (by omega : 2 * J + 8 ≤ 12 * (J - 1)))
    have hr : (n : ℝ) ≤ (4 : ℝ) ^ (12 * (J - 1)) := by exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < n) hr
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogn_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hprod : (n : ℝ) ^ 3 * Real.log n ≤
      ((2 : ℝ) ^ 24 * (K : ℝ) ^ 6) * (12 * ((J - 1 : ℕ) : ℝ) * Real.log 4) :=
    mul_le_mul hn3_le hlogn_le hlogn_nn (by positivity)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hmul_log : (12 * Real.log 4 * (2 : ℝ) ^ 24) * ((K : ℝ) ^ 6 * ((J - 1 : ℕ) : ℝ)) ≤
      (12 * Real.log 4 * (2 : ℝ) ^ 24) * ((2 : ℝ) ^ 21 * (degQuadCount P : ℝ)) :=
    mul_le_mul_of_nonneg_left hK6J (by positivity)
  linarith

end Erdos1087Proof
