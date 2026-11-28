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
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Erdős–Purdy $O(n^{7/2})$ upper bound for Erdős Problem 1087

Proves `degQuadCount P ≤ (9 / 4) * P.card ^ (7 / 2)` for every `P : Finset (ℝ × ℝ)` via:
1. Two-circle intersection $\le 2$ (`two_circles_inter_le_two`) from radical-axis elimination.
2. Codegree-$2$ bipartite incidence inequality (`bipartite_codeg2_incidence_sq`).
3. Fixed-distance edge bound $m_r \le n^{3/2}$ and isosceles-triple bound $I_3(P) \le 2 n^{5/2}$,
   combined with double counting $D(P) \le \sum_r \binom{m_r}{2} + n \cdot I_3(P)$.
-/

@[expose] public section

namespace Erdos1087Proof

open Finset

lemma quad_three_roots_false {A B C t₁ t₂ t₃ : ℝ} (hA : A ≠ 0)
    (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃) (h13 : t₁ ≠ t₃)
    (e1 : A * t₁ ^ 2 + B * t₁ + C = 0)
    (e2 : A * t₂ ^ 2 + B * t₂ + C = 0)
    (e3 : A * t₃ ^ 2 + B * t₃ + C = 0) : False := by
  have hd12 : (t₁ - t₂) * (A * (t₁ + t₂) + B) = 0 := by linear_combination e1 - e2
  have hd23 : (t₂ - t₃) * (A * (t₂ + t₃) + B) = 0 := by linear_combination e2 - e3
  have hl12 : A * (t₁ + t₂) + B = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hl23 : A * (t₂ + t₃) + B = 0 :=
    (mul_eq_zero.mp hd23).resolve_left (sub_ne_zero.mpr h23)
  have hd13 : A * (t₁ - t₃) = 0 := by linear_combination hl12 - hl23
  rcases mul_eq_zero.mp hd13 with hA0 | h13'
  · exact hA hA0
  · exact h13 (sub_eq_zero.mp h13')

lemma two_circles_inter_le_two {c₁ c₂ : (ℝ × ℝ) × ℝ} (hc : c₁ ≠ c₂)
    {p₁ p₂ p₃ : ℝ × ℝ} (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) (hp13 : p₁ ≠ p₃)
    (h11 : distSq1087 p₁ c₁.1 = c₁.2) (h12 : distSq1087 p₁ c₂.1 = c₂.2)
    (h21 : distSq1087 p₂ c₁.1 = c₁.2) (h22 : distSq1087 p₂ c₂.1 = c₂.2)
    (h31 : distSq1087 p₃ c₁.1 = c₁.2) (h32 : distSq1087 p₃ c₂.1 = c₂.2) : False := by
  rcases c₁ with ⟨a₁, r₁⟩
  rcases c₂ with ⟨a₂, r₂⟩
  by_cases ha : a₁ = a₂
  · subst ha
    have hr : r₁ = r₂ := h11.symm.trans h12
    subst hr
    exact hc rfl
  · let dx := a₂.1 - a₁.1
    let dy := a₂.2 - a₁.2
    have hdxdy : dx ^ 2 + dy ^ 2 ≠ 0 := by
      intro h0
      apply ha
      ext
      · dsimp [dx] at h0; nlinarith [sq_nonneg (a₂.1 - a₁.1), sq_nonneg (a₂.2 - a₁.2)]
      · dsimp [dy] at h0; nlinarith [sq_nonneg (a₂.1 - a₁.1), sq_nonneg (a₂.2 - a₁.2)]
    let L := r₁ - r₂ + dx ^ 2 + dy ^ 2
    have hrad : ∀ p : ℝ × ℝ, distSq1087 p a₁ = r₁ → distSq1087 p a₂ = r₂ →
        2 * dx * (p.1 - a₁.1) + 2 * dy * (p.2 - a₁.2) = L := by
      intro p hr1 hr2
      dsimp [distSq1087] at hr1 hr2
      dsimp [L, dx, dy]
      linear_combination hr1 - hr2
    have hr1 := hrad p₁ h11 h12
    have hr2 := hrad p₂ h21 h22
    have hr3 := hrad p₃ h31 h32
    by_cases hdy : dy = 0
    · have hdx : dx ≠ 0 := by intro hdx0; apply hdxdy; rw [hdx0, hdy]; ring
      let A := 4 * dx ^ 2
      let C := L ^ 2 - 4 * dx ^ 2 * r₁
      have hA : A ≠ 0 := by dsimp [A]; positivity
      have hquad : ∀ p : ℝ × ℝ, distSq1087 p a₁ = r₁ →
          2 * dx * (p.1 - a₁.1) + 2 * dy * (p.2 - a₁.2) = L →
          A * (p.2 - a₁.2) ^ 2 + 0 * (p.2 - a₁.2) + C = 0 := by
        intro p hp1 hpr
        rw [hdy] at hpr
        dsimp [distSq1087] at hp1
        dsimp [A, C]
        linear_combination 4 * dx ^ 2 * hp1 - (2 * dx * (p.1 - a₁.1) + L) * hpr
      have hinj : ∀ p q : ℝ × ℝ,
          2 * dx * (p.1 - a₁.1) + 2 * dy * (p.2 - a₁.2) = L →
          2 * dx * (q.1 - a₁.1) + 2 * dy * (q.2 - a₁.2) = L →
          p.2 - a₁.2 = q.2 - a₁.2 → p = q := by
        intro p q hp hq hy
        rw [hdy] at hp hq
        have hx : 2 * dx * (p.1 - q.1) = 0 := by linear_combination hp - hq
        have hx' : p.1 - q.1 = 0 := (mul_eq_zero.mp hx).resolve_left (by positivity [hdx])
        ext <;> linarith
      exact quad_three_roots_false hA
        (fun h ↦ hp12 (hinj p₁ p₂ hr1 hr2 h))
        (fun h ↦ hp23 (hinj p₂ p₃ hr2 hr3 h))
        (fun h ↦ hp13 (hinj p₁ p₃ hr1 hr3 h))
        (hquad p₁ h11 hr1) (hquad p₂ h21 hr2) (hquad p₃ h31 hr3)
    · let A := 4 * (dx ^ 2 + dy ^ 2)
      let B := -4 * L * dx
      let C := L ^ 2 - 4 * dy ^ 2 * r₁
      have hA : A ≠ 0 := by
        dsimp [A]
        exact mul_ne_zero (by norm_num) hdxdy
      have hquad : ∀ p : ℝ × ℝ, distSq1087 p a₁ = r₁ →
          2 * dx * (p.1 - a₁.1) + 2 * dy * (p.2 - a₁.2) = L →
          A * (p.1 - a₁.1) ^ 2 + B * (p.1 - a₁.1) + C = 0 := by
        intro p hp1 hpr
        dsimp [distSq1087] at hp1
        dsimp [A, B, C]
        linear_combination 4 * dy ^ 2 * hp1 - (2 * dy * (p.2 - a₁.2) + L - 2 * dx * (p.1 - a₁.1)) * hpr
      have hinj : ∀ p q : ℝ × ℝ,
          2 * dx * (p.1 - a₁.1) + 2 * dy * (p.2 - a₁.2) = L →
          2 * dx * (q.1 - a₁.1) + 2 * dy * (q.2 - a₁.2) = L →
          p.1 - a₁.1 = q.1 - a₁.1 → p = q := by
        intro p q hp hq hx
        have hy : 2 * dy * (p.2 - q.2) = 0 := by
          have : 2 * dx * (p.1 - q.1) + 2 * dy * (p.2 - q.2) = 0 := by linear_combination hp - hq
          have hx0 : p.1 - q.1 = 0 := by linarith
          rw [hx0] at this
          linarith
        have hy' : p.2 - q.2 = 0 :=
          (mul_eq_zero.mp hy).resolve_left (mul_ne_zero (by norm_num) hdy)
        ext <;> linarith
      exact quad_three_roots_false hA
        (fun h ↦ hp12 (hinj p₁ p₂ hr1 hr2 h))
        (fun h ↦ hp23 (hinj p₂ p₃ hr2 hr3 h))
        (fun h ↦ hp13 (hinj p₁ p₃ hr1 hr3 h))
        (hquad p₁ h11 hr1) (hquad p₂ h21 hr2) (hquad p₃ h31 hr3)

lemma card_le_two_of_no_three {α : Type*} {S : Finset α}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → False) :
    S.card ≤ 2 := by
  classical
  by_contra! hgt
  have h1 : 0 < S.card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp h1
  have h2 : 0 < (S.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := card_pos.mp h2
  have h3 : 0 < ((S.erase x).erase y).card := by rw [card_erase_of_mem hy]; rw [card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := card_pos.mp h3
  rw [mem_erase] at hz hy
  have hz' := mem_erase.mp hz.2
  exact h x hx y hy.2 z hz'.2 (Ne.symm hy.1) (Ne.symm hz.1) (Ne.symm hz'.1)

lemma bipartite_codeg2_incidence_sq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (N : β → Finset α)
    (hsub : ∀ v ∈ V, N v ⊆ U)
    (hcodeg : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → (N v₁ ∩ N v₂).card ≤ 2) :
    (∑ v ∈ V, ((N v).card : ℝ)) ^ 2 ≤
      2 * (U.card : ℝ) * (V.card : ℝ) ^ 2 + (U.card : ℝ) * (∑ v ∈ V, ((N v).card : ℝ)) := by
  let degU (u : α) : ℕ := (V.filter (fun v ↦ u ∈ N v)).card
  have hswap : ∑ v ∈ V, (N v).card = ∑ u ∈ U, degU u := by
    calc
      ∑ v ∈ V, (N v).card
          = ∑ v ∈ V, ∑ u ∈ U, (if u ∈ N v then 1 else 0) := by
              refine sum_congr rfl (fun v hv ↦ ?_)
              rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hsub v hv), Nat.cast_id]
      _ = ∑ u ∈ U, ∑ v ∈ V, (if u ∈ N v then 1 else 0) := sum_comm
      _ = ∑ u ∈ U, degU u := by
            refine sum_congr rfl (fun u _ ↦ ?_)
            simp [degU]
  have hsq_sum : ∑ u ∈ U, (degU u) ^ 2 = ∑ v₁ ∈ V, ∑ v₂ ∈ V, (N v₁ ∩ N v₂).card := by
    calc
      ∑ u ∈ U, (degU u) ^ 2
          = ∑ u ∈ U, ((V.filter (fun v ↦ u ∈ N v)) ×ˢ (V.filter (fun v ↦ u ∈ N v))).card := by
              refine sum_congr rfl (fun u _ ↦ ?_)
              rw [card_product, sq]
      _ = ∑ u ∈ U, ∑ p ∈ V ×ˢ V, (if u ∈ N p.1 ∩ N p.2 then 1 else 0) := by
            refine sum_congr rfl (fun u _ ↦ ?_)
            rw [sum_boole, Nat.cast_id]
            congr 1
            ext ⟨v₁, v₂⟩
            simp [and_assoc, and_left_comm, and_comm]
      _ = ∑ p ∈ V ×ˢ V, ∑ u ∈ U, (if u ∈ N p.1 ∩ N p.2 then 1 else 0) := sum_comm
      _ = ∑ p ∈ V ×ˢ V, (N p.1 ∩ N p.2).card := by
            refine sum_congr rfl (fun ⟨v₁, v₂⟩ hp ↦ ?_)
            rw [mem_product] at hp
            have hsub12 : N v₁ ∩ N v₂ ⊆ U := inter_subset_left.trans (hsub v₁ hp.1)
            rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub12, Nat.cast_id]
      _ = ∑ v₁ ∈ V, ∑ v₂ ∈ V, (N v₁ ∩ N v₂).card := sum_product _ _ _
  have hsq_le : ∑ u ∈ U, (degU u) ^ 2 ≤ 2 * V.card ^ 2 + ∑ v ∈ V, (N v).card := by
    rw [hsq_sum]
    have hinner : ∀ v₁ ∈ V,
        ∑ v₂ ∈ V, (N v₁ ∩ N v₂).card ≤ (N v₁).card + 2 * V.card := by
      intro v₁ hv₁
      calc
        ∑ v₂ ∈ V, (N v₁ ∩ N v₂).card
            = ∑ v₂ ∈ V, (if v₁ = v₂ then (N v₁).card else (N v₁ ∩ N v₂).card) := by
                refine sum_congr rfl (fun v₂ _ ↦ ?_)
                split_ifs with h
                · subst h; simp
                · rfl
        _ ≤ ∑ v₂ ∈ V, ((if v₁ = v₂ then (N v₁).card else 0) + 2) := by
              refine sum_le_sum (fun v₂ hv₂ ↦ ?_)
              split_ifs with h
              · omega
              · have := hcodeg v₁ hv₁ v₂ hv₂ h
                omega
        _ = (∑ v₂ ∈ V, if v₁ = v₂ then (N v₁).card else 0) + 2 * V.card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ = (N v₁).card + 2 * V.card := by simp [hv₁]
    calc
      ∑ v₁ ∈ V, ∑ v₂ ∈ V, (N v₁ ∩ N v₂).card
          ≤ ∑ v₁ ∈ V, ((N v₁).card + 2 * V.card) := sum_le_sum hinner
      _ = (∑ v₁ ∈ V, (N v₁).card) + V.card * (2 * V.card) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ = 2 * V.card ^ 2 + ∑ v ∈ V, (N v).card := by ring
  have hcs : (∑ u ∈ U, (degU u : ℝ)) ^ 2 ≤ (U.card : ℝ) * ∑ u ∈ U, (degU u : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := U) (f := fun u ↦ (degU u : ℝ))
  have hswap_r : (∑ v ∈ V, ((N v).card : ℝ)) = ∑ u ∈ U, (degU u : ℝ) := by
    exact_mod_cast hswap
  have hsq_le_r : (∑ u ∈ U, (degU u : ℝ) ^ 2) ≤
      2 * (V.card : ℝ) ^ 2 + ∑ v ∈ V, ((N v).card : ℝ) := by
    exact_mod_cast hsq_le
  rw [hswap_r]
  calc
    (∑ u ∈ U, (degU u : ℝ)) ^ 2
        ≤ (U.card : ℝ) * ∑ u ∈ U, (degU u : ℝ) ^ 2 := hcs
    _ ≤ (U.card : ℝ) * (2 * (V.card : ℝ) ^ 2 + ∑ v ∈ V, ((N v).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_le_r (by positivity)
    _ = 2 * (U.card : ℝ) * (V.card : ℝ) ^ 2 + (U.card : ℝ) * (∑ u ∈ U, (degU u : ℝ)) := by rw [hswap_r]; ring

lemma choose_two_le_half_sq (m : ℕ) : (m.choose 2 : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) * (m : ℝ) := by
  have hnat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have hle : 2 * m.choose 2 ≤ m * m := by
    rw [hnat]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  have hreal : (2 : ℝ) * (m.choose 2 : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast hle
  linarith

open scoped Classical in
lemma circlePts_inter_le_two (P : Finset (ℝ × ℝ))
    {c₁ c₂ : (ℝ × ℝ) × ℝ} (hne : c₁ ≠ c₂) :
    ((P.filter (fun p ↦ distSq1087 p c₁.1 = c₁.2)) ∩
      (P.filter (fun p ↦ distSq1087 p c₂.1 = c₂.2))).card ≤ 2 := by
  refine card_le_two_of_no_three (fun p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h23 h13 ↦ ?_)
  rw [mem_inter, mem_filter, mem_filter] at hp₁ hp₂ hp₃
  exact two_circles_inter_le_two hne h12 h23 h13 hp₁.1.2 hp₁.2.2 hp₂.1.2 hp₂.2.2 hp₃.1.2 hp₃.2.2

open scoped Classical in
lemma sum_circlePts_eq_two_mul_edges (P : Finset (ℝ × ℝ)) {r : ℝ} (hr : 0 < r) :
    ∑ a ∈ P, (P.filter (fun p ↦ distSq1087 p a = r)).card =
      2 * ((P.sym2.filter (fun e ↦ ¬ e.IsDiag)).filter (fun e ↦ sym2DistSq1087 e = r)).card := by
  let D := P.offDiag.filter (fun pair ↦ distSq1087 pair.1 pair.2 = r)
  let E_r := (P.sym2.filter (fun e ↦ ¬ e.IsDiag)).filter (fun e ↦ sym2DistSq1087 e = r)
  have hD_sum : ∑ a ∈ P, (P.filter (fun p ↦ distSq1087 p a = r)).card = D.card := by
    have hprod : D = (P ×ˢ P).filter (fun pair ↦ distSq1087 pair.1 pair.2 = r) := by
      ext ⟨p, a⟩
      simp only [D, mem_filter, mem_offDiag, mem_product]
      constructor
      · rintro ⟨⟨hp, ha, _⟩, hd⟩
        exact ⟨⟨hp, ha⟩, hd⟩
      · rintro ⟨⟨hp, ha⟩, hd⟩
        refine ⟨⟨hp, ha, ?_⟩, hd⟩
        intro hpa
        subst hpa
        have h0 : distSq1087 p p = 0 := distSq1087_eq_zero_iff.mpr rfl
        linarith
    rw [hprod, card_filter, sum_product]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ ↦ ?_)
    rw [card_filter]
  have hfiber : ∀ e ∈ E_r, (D.filter (fun pair ↦ s(pair.1, pair.2) = e)).card = 2 := by
    intro e he
    rw [mem_filter, mem_filter, mem_sym2_iff] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he.1.2
      have hset : D.filter (fun pair ↦ s(pair.1, pair.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨u, v⟩
        simp only [D, mem_filter, mem_offDiag, Sym2.eq_iff, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, huv⟩
          exact huv
        · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
          · rw [hu, hv]
            exact ⟨⟨⟨he.1.1 x (Sym2.mem_mk_left x y), he.1.1 y (Sym2.mem_mk_right x y), hxy⟩, he.2⟩,
              Or.inl ⟨rfl, rfl⟩⟩
          · rw [hu, hv]
            refine ⟨⟨⟨he.1.1 y (Sym2.mem_mk_right x y), he.1.1 x (Sym2.mem_mk_left x y), hxy.symm⟩, ?_⟩,
              Or.inr ⟨rfl, rfl⟩⟩
            rw [distSq1087_symm]; exact he.2
      rw [hset, card_pair (fun h ↦ hxy (Prod.mk.inj h).1)]
  have hmap : ∀ pair ∈ D, s(pair.1, pair.2) ∈ E_r := by
    rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_offDiag] at hp
    rw [mem_filter, mem_filter, mem_sym2_iff]
    refine ⟨⟨fun z hz ↦ ?_, ?_⟩, hp.2⟩
    · rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> tauto
    · simpa [Sym2.mk_isDiag_iff] using hp.1.2.2
  rw [hD_sum, card_eq_sum_card_fiberwise hmap]
  calc
    ∑ e ∈ E_r, (D.filter (fun pair ↦ s(pair.1, pair.2) = e)).card
        = ∑ _e ∈ E_r, 2 := sum_congr rfl hfiber
    _ = 2 * E_r.card := by simp [mul_comm]

open scoped Classical in
lemma degQuadCount_double_count (P : Finset (ℝ × ℝ)) :
    let E := P.sym2.filter (fun e ↦ ¬ e.IsDiag)
    let R := E.image sym2DistSq1087
    degQuadCount P ≤
      (∑ r ∈ R, ((E.filter (fun e ↦ sym2DistSq1087 e = r)).card).choose 2) +
      P.card * (∑ c ∈ P ×ˢ R, ((P.filter (fun p ↦ distSq1087 p c.1 = c.2)).card).choose 2) := by
  intro E R
  let verts (e : Sym2 (ℝ × ℝ)) : Finset (ℝ × ℝ) := P.filter (fun x ↦ x ∈ e)
  let E_r (r : ℝ) := E.filter (fun e ↦ sym2DistSq1087 e = r)
  let Circ (c : (ℝ × ℝ) × ℝ) := P.filter (fun p ↦ distSq1087 p c.1 = c.2)
  let CoverA : Finset (Finset (ℝ × ℝ)) :=
    R.biUnion (fun r ↦ ((E_r r).powersetCard 2).image (fun pair ↦ pair.biUnion verts))
  let CoverB : Finset (Finset (ℝ × ℝ)) :=
    (P ×ˢ R).biUnion (fun c ↦
      ((Circ c).powersetCard 2).biUnion (fun pair ↦
        P.image (fun w ↦ insert w (insert c.1 pair))))
  have hsub : (P.powersetCard 4).filter hasRepeatedDistSq ⊆ CoverA ∪ CoverB := by
    intro S hS
    rw [mem_filter, mem_powersetCard] at hS
    rcases hS with ⟨⟨hSP, hScard⟩, hrep⟩
    obtain ⟨e₁, he₁, e₂, he₂, hne12, heq12⟩ := exists_eq_sym2DistSq_of_hasRepeatedDistSq hrep
    rw [mem_filter, mem_sym2_iff] at he₁ he₂
    have he₁E : e₁ ∈ E := by
      rw [mem_filter, mem_sym2_iff]
      exact ⟨fun x hx ↦ hSP (he₁.1 x hx), he₁.2⟩
    have he₂E : e₂ ∈ E := by
      rw [mem_filter, mem_sym2_iff]
      exact ⟨fun x hx ↦ hSP (he₂.1 x hx), he₂.2⟩
    let r := sym2DistSq1087 e₁
    have hrR : r ∈ R := mem_image_of_mem sym2DistSq1087 he₁E
    have he₁Er : e₁ ∈ E_r r := mem_filter.mpr ⟨he₁E, rfl⟩
    have he₂Er : e₂ ∈ E_r r := mem_filter.mpr ⟨he₂E, heq12.symm⟩
    by_cases hinter : (verts e₁ ∩ verts e₂).Nonempty
    · refine mem_union_right _ ?_
      obtain ⟨a, ha⟩ := hinter
      rw [mem_inter, mem_filter, mem_filter] at ha
      have haP : a ∈ P := ha.1.1
      have ha1 : a ∈ e₁ := ha.1.2
      have ha2 : a ∈ e₂ := ha.2.2
      obtain ⟨b₁, hb₁eq⟩ := Sym2.mem_iff_exists.mp ha1
      obtain ⟨b₂, hb₂eq⟩ := Sym2.mem_iff_exists.mp ha2
      subst hb₁eq; subst hb₂eq
      have hab₁ : a ≠ b₁ := by simpa [Sym2.mk_isDiag_iff] using he₁.2
      have hab₂ : a ≠ b₂ := by simpa [Sym2.mk_isDiag_iff] using he₂.2
      have hb₁S : b₁ ∈ S := he₁.1 b₁ (Sym2.mem_mk_right a b₁)
      have hb₂S : b₂ ∈ S := he₂.1 b₂ (Sym2.mem_mk_right a b₂)
      have haS : a ∈ S := he₁.1 a (Sym2.mem_mk_left a b₁)
      have hb12 : b₁ ≠ b₂ := fun h ↦ hne12 (h ▸ rfl)
      have hb₁C : b₁ ∈ Circ (a, r) := by
        rw [mem_filter]
        refine ⟨hSP hb₁S, ?_⟩
        change distSq1087 b₁ a = distSq1087 a b₁
        exact distSq1087_symm b₁ a
      have hb₂C : b₂ ∈ Circ (a, r) := by
        rw [mem_filter]
        refine ⟨hSP hb₂S, ?_⟩
        change distSq1087 b₂ a = sym2DistSq1087 s(a, b₁)
        rw [heq12, sym2DistSq1087_mk, distSq1087_symm]
      let T3 : Finset (ℝ × ℝ) := insert a {b₁, b₂}
      have hT3sub : T3 ⊆ S := by
        intro z hz
        simp only [T3, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hT3card : T3.card = 3 := by
        have hanot : a ∉ ({b₁, b₂} : Finset (ℝ × ℝ)) := by
          simp [hab₁, hab₂]
        rw [card_insert_of_notMem hanot, card_pair hb12]
      have hsdiff_pos : 0 < (S \ T3).card := by
        rw [card_sdiff_of_subset hT3sub, hScard, hT3card]; omega
      obtain ⟨w, hw⟩ := card_pos.mp hsdiff_pos
      rw [Finset.mem_sdiff] at hw
      have hSw : insert w T3 = S := by
        refine eq_of_subset_of_card_le (insert_subset hw.1 hT3sub) ?_
        rw [card_insert_of_notMem hw.2, hT3card, hScard]
      rw [mem_biUnion]
      refine ⟨(a, r), mem_product.mpr ⟨haP, hrR⟩, ?_⟩
      rw [mem_biUnion]
      refine ⟨{b₁, b₂}, ?_, ?_⟩
      · rw [mem_powersetCard]
        refine ⟨?_, card_pair hb12⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [mem_image]
        exact ⟨w, hSP hw.1, hSw⟩
    · refine mem_union_left _ ?_
      rw [not_nonempty_iff_eq_empty] at hinter
      have hdisj : Disjoint (verts e₁) (verts e₂) := disjoint_iff_inter_eq_empty.mpr hinter
      have hvcard : ∀ e : Sym2 (ℝ × ℝ), (∀ x ∈ e, x ∈ S) → ¬ e.IsDiag →
          verts e ⊆ S ∧ (verts e).card = 2 := by
        intro e heS hdiag
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hdiag
          have hveq : verts s(x, y) = {x, y} := by
            ext z
            simp only [verts, mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
            constructor
            · exact fun h ↦ h.2
            · rintro (hz | hz)
              · rw [hz]; exact ⟨hSP (heS x (Sym2.mem_mk_left x y)), Or.inl rfl⟩
              · rw [hz]; exact ⟨hSP (heS y (Sym2.mem_mk_right x y)), Or.inr rfl⟩
          rw [hveq]
          refine ⟨?_, card_pair hxy⟩
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with hz | hz
          · rw [hz]; exact heS x (Sym2.mem_mk_left x y)
          · rw [hz]; exact heS y (Sym2.mem_mk_right x y)
      obtain ⟨hsub1, hcard1⟩ := hvcard e₁ he₁.1 he₁.2
      obtain ⟨hsub2, hcard2⟩ := hvcard e₂ he₂.1 he₂.2
      have hbu : ({e₁, e₂} : Finset (Sym2 (ℝ × ℝ))).biUnion verts = S := by
        have hbueq : ({e₁, e₂} : Finset (Sym2 (ℝ × ℝ))).biUnion verts = verts e₁ ∪ verts e₂ := by
          simp
        rw [hbueq]
        refine eq_of_subset_of_card_le (union_subset hsub1 hsub2) ?_
        rw [card_union_of_disjoint hdisj, hcard1, hcard2, hScard]
      rw [mem_biUnion]
      refine ⟨r, hrR, ?_⟩
      rw [mem_image]
      refine ⟨{e₁, e₂}, ?_, hbu⟩
      rw [mem_powersetCard]
      refine ⟨?_, card_pair hne12⟩
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
  have hAcard : CoverA.card ≤ ∑ r ∈ R, (E_r r).card.choose 2 := by
    refine card_biUnion_le.trans (sum_le_sum (fun r _ ↦ ?_))
    exact card_image_le.trans (by rw [card_powersetCard])
  have hBcard : CoverB.card ≤ P.card * ∑ c ∈ P ×ˢ R, (Circ c).card.choose 2 := by
    calc
      CoverB.card ≤ ∑ c ∈ P ×ˢ R, (((Circ c).powersetCard 2).biUnion
          (fun pair ↦ P.image (fun w ↦ insert w (insert c.1 pair)))).card := card_biUnion_le
      _ ≤ ∑ c ∈ P ×ˢ R, ∑ _pair ∈ (Circ c).powersetCard 2, P.card := by
            refine sum_le_sum (fun c _ ↦ card_biUnion_le.trans ?_)
            exact sum_le_sum (fun _ _ ↦ card_image_le)
      _ = ∑ c ∈ P ×ˢ R, (Circ c).card.choose 2 * P.card := by
            refine sum_congr rfl (fun c _ ↦ ?_)
            rw [sum_const, card_powersetCard, smul_eq_mul]
      _ = P.card * ∑ c ∈ P ×ˢ R, (Circ c).card.choose 2 := by
            rw [mul_sum]
            exact sum_congr rfl (fun c _ ↦ mul_comm _ _)
  unfold degQuadCount
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hAcard hBcard))

open scoped Classical in
theorem degQuadCount_upper_bound (P : Finset (ℝ × ℝ)) :
    (degQuadCount P : ℝ) ≤ (7 / 4 : ℝ) * (P.card : ℝ) ^ (7 / 2 : ℝ) := by
  let n := P.card
  by_cases hn4 : n < 4
  · have hzero : degQuadCount P = 0 := by
      unfold degQuadCount
      have hemp : P.powersetCard 4 = ∅ := card_eq_zero.mp (by rw [card_powersetCard]; exact Nat.choose_eq_zero_of_lt hn4)
      simp [hemp]
    rw [hzero, Nat.cast_zero]
    positivity
  · push Not at hn4
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
      have h2 : Real.sqrt 4 ≤ Real.sqrt n := Real.sqrt_le_sqrt hn4_r
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    let E := P.sym2.filter (fun e ↦ ¬ e.IsDiag)
    let R := E.image sym2DistSq1087
    let E_r (r : ℝ) := E.filter (fun e ↦ sym2DistSq1087 e = r)
    let Circ (c : (ℝ × ℝ) × ℝ) := P.filter (fun p ↦ distSq1087 p c.1 = c.2)
    have hr_pos : ∀ r ∈ R, 0 < r := by
      intro r hr
      rw [mem_image] at hr
      rcases hr with ⟨e, he, rfl⟩
      rw [mem_filter] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he.2
        have hnn := distSq1087_nonneg x y
        have hne0 : distSq1087 x y ≠ 0 := fun h0 ↦ hxy (distSq1087_eq_zero_iff.mp h0)
        exact lt_of_le_of_ne hnn hne0.symm
    have hsum_mr : ∑ r ∈ R, (E_r r).card = n.choose 2 := by
      have hmap : ∀ e ∈ E, sym2DistSq1087 e ∈ R := fun e he ↦ mem_image_of_mem _ he
      have hfib := (card_eq_sum_card_fiberwise hmap).symm
      rw [hfib, card_offDiagSym2_1087 P]
    have hmr_bound : ∀ r ∈ R, ((E_r r).card : ℝ) ≤ (n : ℝ) * Real.sqrt n := by
      intro r hr
      have h2m := sum_circlePts_eq_two_mul_edges P (hr_pos r hr)
      have hkst := bipartite_codeg2_incidence_sq P P (fun a ↦ Circ (a, r))
        (fun a _ ↦ filter_subset _ P)
        (fun a₁ _ a₂ _ hne ↦ circlePts_inter_le_two P (fun h ↦ hne (Prod.mk.inj h).1))
      have h2m_r : (∑ a ∈ P, ((Circ (a, r)).card : ℝ)) = 2 * ((E_r r).card : ℝ) := by
        exact_mod_cast h2m
      rw [h2m_r] at hkst
      change (2 * ((E_r r).card : ℝ)) ^ 2 ≤
        2 * (n : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) * (2 * ((E_r r).card : ℝ)) at hkst
      by_contra! hgt
      have hm_gt_2n : 2 * (n : ℝ) < ((E_r r).card : ℝ) := by nlinarith [hsqrt_ge2, hgt, hn_pos]
      have hm_sq : (n : ℝ) ^ 3 < ((E_r r).card : ℝ) ^ 2 := by
        have h1 : ((n : ℝ) * Real.sqrt n) ^ 2 < ((E_r r).card : ℝ) ^ 2 :=
          sq_lt_sq' (by nlinarith [hn_pos, hsqrt_ge2, hgt]) hgt
        have h2 : ((n : ℝ) * Real.sqrt n) ^ 2 = (n : ℝ) ^ 3 := by
          calc
            ((n : ℝ) * Real.sqrt n) ^ 2 = (n : ℝ) ^ 2 * (Real.sqrt n * Real.sqrt n) := by ring
            _ = (n : ℝ) ^ 3 := by rw [hsqrt_sq]; ring
        linarith
      nlinarith [hkst, hm_gt_2n, hm_sq, hn_pos]
    have hTermA : (∑ r ∈ R, (((E_r r).card.choose 2 : ℕ) : ℝ)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ 3 * Real.sqrt n := by
      calc
        (∑ r ∈ R, (((E_r r).card.choose 2 : ℕ) : ℝ))
            ≤ ∑ r ∈ R, (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt n) * ((E_r r).card : ℝ) := by
                refine sum_le_sum (fun r hr ↦ ?_)
                have hc2 := choose_two_le_half_sq (E_r r).card
                have hmr := hmr_bound r hr
                have hnn : (0 : ℝ) ≤ (E_r r).card := by positivity
                nlinarith
        _ = (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt n) * (∑ r ∈ R, ((E_r r).card : ℝ)) := by
              rw [← mul_sum]
        _ = (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt n) * (n.choose 2 : ℝ) := by
              have hcast : (∑ r ∈ R, ((E_r r).card : ℝ)) = (n.choose 2 : ℝ) := by
                exact_mod_cast hsum_mr
              rw [hcast]
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 3 * Real.sqrt n := by
              have hc2n := choose_two_le_half_sq n
              have hnsq_pos : 0 ≤ (n : ℝ) * Real.sqrt n := by positivity
              nlinarith
    let Call := P ×ˢ R
    have hsum_dc : (∑ c ∈ Call, ((Circ c).card : ℝ)) ≤ (n : ℝ) ^ 2 := by
      have hnat : ∑ c ∈ Call, (Circ c).card = 2 * n.choose 2 := by
        rw [sum_product, sum_comm]
        calc
          ∑ r ∈ R, ∑ a ∈ P, (Circ (a, r)).card
              = ∑ r ∈ R, 2 * (E_r r).card :=
                  sum_congr rfl (fun r hr ↦ sum_circlePts_eq_two_mul_edges P (hr_pos r hr))
          _ = 2 * ∑ r ∈ R, (E_r r).card := (mul_sum _ _ _).symm
          _ = 2 * n.choose 2 := by rw [hsum_mr]
      have hcast : (∑ c ∈ Call, ((Circ c).card : ℝ)) = 2 * (n.choose 2 : ℝ) := by
        exact_mod_cast hnat
      linarith [hcast, choose_two_le_half_sq n]
    let Clight := Call.filter (fun c ↦ ((Circ c).card : ℝ) ≤ 2 * Real.sqrt n)
    let Cheavy := Call.filter (fun c ↦ ¬ (((Circ c).card : ℝ) ≤ 2 * Real.sqrt n))
    have hLight : (∑ c ∈ Clight, (((Circ c).card.choose 2 : ℕ) : ℝ)) ≤
        (n : ℝ) ^ 2 * Real.sqrt n := by
      calc
        (∑ c ∈ Clight, (((Circ c).card.choose 2 : ℕ) : ℝ))
            ≤ ∑ c ∈ Clight, Real.sqrt n * ((Circ c).card : ℝ) := by
                refine sum_le_sum (fun c hc ↦ ?_)
                have hle := (mem_filter.mp hc).2
                have hc2 := choose_two_le_half_sq (Circ c).card
                have hnn : (0 : ℝ) ≤ (Circ c).card := by positivity
                nlinarith
        _ = Real.sqrt n * (∑ c ∈ Clight, ((Circ c).card : ℝ)) := (mul_sum _ _ _).symm
        _ ≤ Real.sqrt n * (∑ c ∈ Call, ((Circ c).card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              exact sum_le_sum_of_subset_of_nonneg (filter_subset _ Call) (fun _ _ _ ↦ by positivity)
        _ ≤ (n : ℝ) ^ 2 * Real.sqrt n := by
              nlinarith [hsum_dc, Real.sqrt_nonneg n]
    have hHeavy : (∑ c ∈ Cheavy, (((Circ c).card.choose 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 := by
      let IH : ℝ := ∑ c ∈ Cheavy, ((Circ c).card : ℝ)
      let M : ℝ := Cheavy.card
      have hIH_lb : 2 * Real.sqrt n * M ≤ IH := by
        have h1 : (∑ _c ∈ Cheavy, 2 * Real.sqrt n) ≤ ∑ c ∈ Cheavy, ((Circ c).card : ℝ) := by
          refine sum_le_sum (fun c hc ↦ ?_)
          have hgt := (mem_filter.mp hc).2
          linarith
        simpa [M, IH, nsmul_eq_mul, mul_comm] using h1
      have hkstH := bipartite_codeg2_incidence_sq P Cheavy Circ
        (fun _ _ ↦ filter_subset _ P)
        (fun _ _ _ _ hne ↦ circlePts_inter_le_two P hne)
      change IH ^ 2 ≤ 2 * (n : ℝ) * M ^ 2 + (n : ℝ) * IH at hkstH
      have h2nM2 : 2 * (n : ℝ) * M ^ 2 ≤ (1 / 2 : ℝ) * IH ^ 2 := by
        have hsq_lb : (2 * Real.sqrt n * M) ^ 2 ≤ IH ^ 2 :=
          sq_le_sq' (by nlinarith [Real.sqrt_nonneg n, show (0 : ℝ) ≤ M by positivity,
            show (0 : ℝ) ≤ IH from sum_nonneg (fun _ _ ↦ by positivity)]) hIH_lb
        have hid : (2 * Real.sqrt n * M) ^ 2 = 4 * (n : ℝ) * M ^ 2 := by
          calc
            (2 * Real.sqrt n * M) ^ 2 = 4 * (Real.sqrt n * Real.sqrt n) * M ^ 2 := by ring
            _ = 4 * (n : ℝ) * M ^ 2 := by rw [hsqrt_sq]
        linarith
      have hIH_nn : 0 ≤ IH := sum_nonneg (fun _ _ ↦ by positivity)
      have hIH_le : IH ≤ 2 * (n : ℝ) := by nlinarith [hkstH, h2nM2, hIH_nn]
      calc
        (∑ c ∈ Cheavy, (((Circ c).card.choose 2 : ℕ) : ℝ))
            ≤ ∑ c ∈ Cheavy, (1 / 2 : ℝ) * (n : ℝ) * ((Circ c).card : ℝ) := by
                refine sum_le_sum (fun c _ ↦ ?_)
                have hc2 := choose_two_le_half_sq (Circ c).card
                have hd_le_n : ((Circ c).card : ℝ) ≤ n := by
                  exact_mod_cast card_le_card (filter_subset _ P)
                have hnn : (0 : ℝ) ≤ (Circ c).card := by positivity
                nlinarith
        _ = (1 / 2 : ℝ) * (n : ℝ) * IH := (mul_sum _ _ _).symm
        _ ≤ (n : ℝ) ^ 2 := by nlinarith [hIH_le, hn_pos]
    have hCall_split : (∑ c ∈ Call, (((Circ c).card.choose 2 : ℕ) : ℝ)) =
        (∑ c ∈ Clight, (((Circ c).card.choose 2 : ℕ) : ℝ)) +
        (∑ c ∈ Cheavy, (((Circ c).card.choose 2 : ℕ) : ℝ)) := by
      exact (sum_filter_add_sum_filter_not Call (fun c ↦ ((Circ c).card : ℝ) ≤ 2 * Real.sqrt n) _).symm
    have hdc_bound : (∑ c ∈ Call, (((Circ c).card.choose 2 : ℕ) : ℝ)) ≤
        (3 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.sqrt n := by
      have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith [hCall_split, hLight, hHeavy, hsqrt_ge2, hn2_nn]
    have hdouble : (degQuadCount P : ℝ) ≤
        (∑ r ∈ R, (((E_r r).card.choose 2 : ℕ) : ℝ)) +
        (n : ℝ) * (∑ c ∈ Call, (((Circ c).card.choose 2 : ℕ) : ℝ)) := by
      have hd := degQuadCount_double_count P
      exact_mod_cast hd
    have hrpow : (n : ℝ) ^ 3 * Real.sqrt n = (n : ℝ) ^ (7 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos]
      norm_num
    rw [← hrpow]
    nlinarith [hdouble, hTermA, hdc_bound, hn_pos]

end Erdos1087Proof
