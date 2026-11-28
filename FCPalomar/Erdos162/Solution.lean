/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Logarithmic lower and upper bounds for Erdős Problem 162

This module proves `Erdos162.erdos_162.variants.bounds`: for every $0 \le \alpha < 1/2$, there
exist $0 < c_1 < c_2$ such that $c_1 \log n < F(n, \alpha) < c_2 \log n$ for all sufficiently
large $n$.

1. **Lower bound** (`erdos162_lower_bound`): Greedy majority-colour neighbourhood peeling of length
   $2s$ ($s = \lfloor \log_2 n / 2 \rfloor$) extracts a monochromatic clique $A$ of size $s$ in
   colour $b_0$, so `colourEdgeCount c A (!b₀) = 0`. Since $\alpha \ge 0$, strict inequality in
   `IsBalancedAbove` forces $s < k$ for every valid $k$, giving $\frac{1}{2 \log 2} \log n < F(n,\alpha)$
   for all $n \ge 4$.
2. **Upper bound** (`erdos162_upper_bound`): Counting bad $2$-colourings via a hypercube flip
   involution and the sub-Gaussian MGF bound $(e^{\varepsilon\alpha}+e^{-\varepsilon(1-\alpha)})/2
   \le (1 + \varepsilon^2/2)^{-1}$ ($\varepsilon = 1/2 - \alpha > 0$) bounds $F(n, \alpha) < c_2 \log n$
   for all sufficiently large $n$.
-/

@[expose] public section

open Filter

namespace Erdos162

/-- The number of edges of $K_n$ inside `H` that get colour `b` under the colouring `c`. -/
def colourEdgeCount {n : ℕ} (c : Sym2 (Fin n) → Bool) (H : Finset (Fin n)) (b : Bool) : ℕ :=
  (H.sym2.filter (fun e ↦ ¬ e.IsDiag ∧ c e = b)).card

/-- Every set `H` of at least `k` vertices contains more than $\alpha\binom{|H|}{2}$ edges of
each colour under `c`. -/
def IsBalancedAbove (n : ℕ) (α : ℝ) (c : Sym2 (Fin n) → Bool) (k : ℕ) : Prop :=
  ∀ H : Finset (Fin n), k ≤ H.card → ∀ b : Bool,
    α * (H.card.choose 2 : ℝ) < colourEdgeCount c H b

/-- $F(n, \alpha)$: the smallest `k` such that some 2-colouring of $K_n$ satisfies
`IsBalancedAbove n α c k`.

The source says "largest `k`". Read literally, every `k > n` works vacuously, so no largest `k`
exists. The smallest `k` is the reading consistent with the stated $\Theta(\log n)$ growth. -/
noncomputable def F (n : ℕ) (α : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ c : Sym2 (Fin n) → Bool, IsBalancedAbove n α c k}

end Erdos162

namespace Erdos162Proof

open Finset Filter

lemma isBalancedAbove_succ (n : ℕ) (α : ℝ) (c : Sym2 (Fin n) → Bool) :
    Erdos162.IsBalancedAbove n α c (n + 1) := by
  intro H hH
  have hcard := H.card_le_univ
  simp only [Fintype.card_fin] at hcard
  omega

inductive PeelChain {n : ℕ} (c : Sym2 (Fin n) → Bool) : List (Fin n × Bool) → Prop
  | nil : PeelChain c []
  | cons {x : Fin n} {b : Bool} {L : List (Fin n × Bool)} :
      (∀ p ∈ L, p.1 ≠ x) → (∀ p ∈ L, c s(x, p.1) = b) → PeelChain c L →
      PeelChain c ((x, b) :: L)

lemma peelChain_nodup_fst {n : ℕ} {c : Sym2 (Fin n) → Bool} {L : List (Fin n × Bool)}
    (h : PeelChain c L) : (L.map Prod.fst).Nodup := by
  induction h with
  | nil => simp
  | @cons x b L hne _ _ ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    rw [List.mem_map]
    rintro ⟨p, hp, hpx⟩
    exact hne p hp hpx

lemma peelChain_mono_sublist {n : ℕ} {c : Sym2 (Fin n) → Bool} {L : List (Fin n × Bool)}
    (h : PeelChain c L) (b₀ : Bool) :
    ∀ ⦃x y : Fin n⦄, (x, b₀) ∈ L → (y, b₀) ∈ L → x ≠ y → c s(x, y) = b₀ := by
  induction h with
  | nil => intro x y hx; simp at hx
  | @cons z b L _ hcol _ ih =>
    intro x y hx hy hxy
    rw [List.mem_cons] at hx hy
    rcases hx with hxEq | hxL <;> rcases hy with hyEq | hyL
    · cases hxEq; cases hyEq; exact False.elim (hxy rfl)
    · cases hxEq
      exact hcol (y, b₀) hyL
    · cases hyEq
      rw [Sym2.eq_swap]
      exact hcol (x, b₀) hxL
    · exact ih hxL hyL hxy

lemma exists_peelChain {n : ℕ} (c : Sym2 (Fin n) → Bool) :
    ∀ (t : ℕ) (R : Finset (Fin n)), 2 ^ t ≤ R.card →
      ∃ L : List (Fin n × Bool), L.length = t ∧ (∀ p ∈ L, p.1 ∈ R) ∧ PeelChain c L
  | 0, R, _ => ⟨[], rfl, by simp, PeelChain.nil⟩
  | t + 1, R, hR => by
    have hpos : 0 < R.card := lt_of_lt_of_le (by positivity) hR
    obtain ⟨x, hxR⟩ := card_pos.mp hpos
    let R' := R.erase x
    have hR' : R'.card + 1 = R.card := card_erase_add_one hxR
    let Rt := R'.filter (fun y ↦ c s(x, y) = true)
    let Rf := R'.filter (fun y ↦ c s(x, y) = false)
    have hpart : Rt.card + Rf.card = R'.card := by
      have hp := card_filter_add_card_filter_not (s := R') (p := fun y ↦ c s(x, y) = true)
      have hrf : R'.filter (fun y ↦ ¬ c s(x, y) = true) = Rf := by
        ext y; simp [Rf]
      rw [hrf] at hp
      exact hp
    have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    by_cases ht : 2 ^ t ≤ Rt.card
    · obtain ⟨L, hlen, hsub, hchain⟩ := exists_peelChain c t Rt ht
      refine ⟨(x, true) :: L, by simp [hlen], ?_, PeelChain.cons ?_ ?_ hchain⟩
      · intro p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hpL
        · exact hxR
        · exact erase_subset x R (filter_subset _ R' (hsub p hpL))
      · intro p hpL hpx
        have hpRt := hsub p hpL
        rw [mem_filter, mem_erase] at hpRt
        exact hpRt.1.1 hpx
      · intro p hpL
        exact (mem_filter.mp (hsub p hpL)).2
    · have hf : 2 ^ t ≤ Rf.card := by omega
      obtain ⟨L, hlen, hsub, hchain⟩ := exists_peelChain c t Rf hf
      refine ⟨(x, false) :: L, by simp [hlen], ?_, PeelChain.cons ?_ ?_ hchain⟩
      · intro p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hpL
        · exact hxR
        · exact erase_subset x R (filter_subset _ R' (hsub p hpL))
      · intro p hpL hpx
        have hpRf := hsub p hpL
        rw [mem_filter, mem_erase] at hpRf
        exact hpRf.1.1 hpx
      · intro p hpL
        exact (mem_filter.mp (hsub p hpL)).2

lemma list_filter_bool_length {α : Type*} (L : List (α × Bool)) :
    (L.filter (fun p ↦ p.2)).length + (L.filter (fun p ↦ !p.2)).length = L.length := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨x, b⟩
    cases b <;> simp <;> omega

lemma exists_mono_clique {n : ℕ} (c : Sym2 (Fin n) → Bool) (s : ℕ) (hn : 2 ^ (2 * s) ≤ n) :
    ∃ (b₀ : Bool) (A : Finset (Fin n)), A.card = s ∧ Erdos162.colourEdgeCount c A (!b₀) = 0 := by
  have huniv : 2 ^ (2 * s) ≤ (univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨L, hlen, _, hchain⟩ := exists_peelChain c (2 * s) univ huniv
  have hsum := list_filter_bool_length L
  have hchoice : ∃ b₀ : Bool, s ≤ (L.filter (fun p ↦ p.2 = b₀)).length := by
    by_cases h : s ≤ (L.filter (fun p ↦ p.2)).length
    · exact ⟨true, by simpa using h⟩
    · refine ⟨false, ?_⟩
      have hf : s ≤ (L.filter (fun p ↦ !p.2)).length := by omega
      simpa using hf
  rcases hchoice with ⟨b₀, hb₀⟩
  let Lb := (L.filter (fun p ↦ p.2 = b₀)).take s
  have hLb_len : Lb.length = s := List.length_take_of_le hb₀
  have hLb_sub : Lb.Sublist L := (List.take_sublist s _).trans (List.filter_sublist)
  have hLb_nodup : (Lb.map Prod.fst).Nodup :=
    (hLb_sub.map Prod.fst).nodup (peelChain_nodup_fst hchain)
  let A : Finset (Fin n) := (Lb.map Prod.fst).toFinset
  have hAcard : A.card = s := by
    rw [List.toFinset_card_of_nodup hLb_nodup, List.length_map, hLb_len]
  have hmemA : ∀ x ∈ A, (x, b₀) ∈ L := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨⟨y, b⟩, hmem, rfl⟩
    have hmemF := List.mem_of_mem_take hmem
    rw [List.mem_filter] at hmemF
    have hb : b = b₀ := by simpa using hmemF.2
    subst hb
    exact hmemF.1
  refine ⟨b₀, A, hAcard, ?_⟩
  rw [Erdos162.colourEdgeCount, card_eq_zero, filter_eq_empty_iff]
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_sym2_iff] at he
    rintro ⟨hdiag, hcol⟩
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hdiag
    have hcxy := peelChain_mono_sublist hchain b₀ (hmemA x (he x (Sym2.mem_mk_left x y)))
      (hmemA y (he y (Sym2.mem_mk_right x y))) hxy
    rw [hcxy] at hcol
    cases b₀ <;> simp at hcol

lemma erdos162_lower_bound {α : ℝ} (h0 : 0 ≤ α) {n : ℕ} (hn : 4 ≤ n) :
    (1 / (2 * Real.log 2)) * Real.log n < Erdos162.F n α := by
  let h := Nat.log 2 n
  let s := h / 2
  have hn0 : n ≠ 0 := by omega
  have hpow : 2 ^ (2 * s) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 2 * s ≤ h)).trans (Nat.pow_log_le_self 2 hn0)
  have hFle : s + 1 ≤ Erdos162.F n α := by
    refine le_csInf ⟨n + 1, fun _ ↦ true, isBalancedAbove_succ n α _⟩ ?_
    rintro k ⟨c, hc⟩
    obtain ⟨b₁, B, hBcard, hBzero⟩ := exists_mono_clique c s hpow
    by_contra! hks
    have hbal := hc B (by omega) (!b₁)
    rw [hBzero, Nat.cast_zero] at hbal
    have hnn : (0 : ℝ) ≤ α * (B.card.choose 2 : ℝ) := by positivity
    linarith
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (2 * (s + 1)) := by
    have hnat : n < 2 ^ (2 * (s + 1)) :=
      (Nat.lt_pow_succ_log_self (by norm_num) n).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega : h + 1 ≤ 2 * (s + 1)))
    exact_mod_cast hnat
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log n < (2 * (s + 1) : ℕ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) hn_lt
    simpa [Real.log_pow] using this
  have hcast : ((s + 1 : ℕ) : ℝ) ≤ Erdos162.F n α := by exact_mod_cast hFle
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  push_cast at hlogn hcast ⊢
  nlinarith [hlog2, hlogn, hcast]

lemma card_offDiagSym2 {α : Type*} [DecidableEq α] (H : Finset α) :
    (H.sym2.filter (fun e ↦ ¬ e.IsDiag)).card = H.card.choose 2 := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : ((insert a s).sym2.filter (fun e ↦ ¬ e.IsDiag)) =
        (s.sym2.filter (fun e ↦ ¬ e.IsDiag)) ∪ s.image (fun x ↦ s(a, x)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_filter, mem_sym2_iff, Sym2.mem_iff, mem_insert, Sym2.mk_isDiag_iff,
          mem_union, mem_image, Sym2.eq_iff]
        constructor
        · rintro ⟨hmem, hne⟩
          have hx := hmem x (Or.inl rfl)
          have hy := hmem y (Or.inr rfl)
          rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
          · exact False.elim (hne rfl)
          · exact Or.inr ⟨y, hy', Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨x, hx', Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨fun z hz ↦ by rcases hz with rfl | rfl <;> assumption, hne⟩
        · rintro (⟨hs, hne⟩ | ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · exact ⟨fun w hw ↦ Or.inr (hs w hw), hne⟩
          · exact ⟨fun w hw ↦ by rcases hw with rfl | rfl; exact Or.inl rfl; exact Or.inr hz,
              fun h ↦ ha (h ▸ hz)⟩
          · exact ⟨fun w hw ↦ by rcases hw with rfl | rfl; exact Or.inr hz; exact Or.inl rfl,
              fun h ↦ ha (h.symm ▸ hz)⟩
    have hdisj : Disjoint (s.sym2.filter (fun e ↦ ¬ e.IsDiag)) (s.image (fun x ↦ s(a, x))) := by
      rw [disjoint_left]
      intro e he1 he2
      rw [mem_filter, mem_sym2_iff] at he1
      rw [mem_image] at he2
      rcases he2 with ⟨x, _, rfl⟩
      exact ha (he1.1 a (Sym2.mem_mk_left a x))
    have himg : (s.image (fun x ↦ s(a, x))).card = s.card := by
      refine card_image_of_injective s (fun x y hxy ↦ ?_)
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [hsplit, card_union_of_disjoint hdisj, ih, himg, card_insert_of_notMem ha,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma sum_bool_fn_prod {E : Type*} [Fintype E] [DecidableEq E]
    (T : Finset E) (g : Bool → ℝ) :
    (∑ c : E → Bool, ∏ e ∈ T, g (c e)) =
      (Fintype.card (E → Bool) : ℝ) * ((g true + g false) / 2) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e₀ s he₀ ih =>
    let flip : (E → Bool) ≃ (E → Bool) :=
      { toFun := fun c ↦ Function.update c e₀ (!c e₀)
        invFun := fun c ↦ Function.update c e₀ (!c e₀)
        left_inv := fun c ↦ by ext e; by_cases h : e = e₀ <;> simp [h]
        right_inv := fun c ↦ by ext e; by_cases h : e = e₀ <;> simp [h] }
    have hflip : (∑ c : E → Bool, ∏ e ∈ insert e₀ s, g (c e)) =
        ∑ c : E → Bool, ∏ e ∈ insert e₀ s, g (flip c e) :=
      (Equiv.sum_comp flip (fun c ↦ ∏ e ∈ insert e₀ s, g (c e))).symm
    have hprod1 : ∀ c : E → Bool,
        ∏ e ∈ insert e₀ s, g (c e) = g (c e₀) * ∏ e ∈ s, g (c e) :=
      fun c ↦ prod_insert he₀
    have hprod2 : ∀ c : E → Bool,
        ∏ e ∈ insert e₀ s, g (flip c e) = g (!c e₀) * ∏ e ∈ s, g (c e) := by
      intro c
      rw [prod_insert he₀]
      have hhead : flip c e₀ = !c e₀ := by simp [flip]
      have htail : ∏ e ∈ s, g (flip c e) = ∏ e ∈ s, g (c e) := by
        refine prod_congr rfl (fun e he ↦ ?_)
        have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
        simp [flip, hne]
      rw [hhead, htail]
    have h2 : 2 * (∑ c : E → Bool, ∏ e ∈ insert e₀ s, g (c e)) =
        (g true + g false) * (∑ c : E → Bool, ∏ e ∈ s, g (c e)) := by
      calc
        2 * (∑ c : E → Bool, ∏ e ∈ insert e₀ s, g (c e))
            = (∑ c : E → Bool, ∏ e ∈ insert e₀ s, g (c e)) +
              (∑ c : E → Bool, ∏ e ∈ insert e₀ s, g (flip c e)) := by linarith [hflip]
        _ = ∑ c : E → Bool,
              ((∏ e ∈ insert e₀ s, g (c e)) + (∏ e ∈ insert e₀ s, g (flip c e))) :=
              (sum_add_distrib).symm
        _ = ∑ c : E → Bool, (g true + g false) * (∏ e ∈ s, g (c e)) := by
              refine sum_congr rfl (fun c _ ↦ ?_)
              rw [hprod1, hprod2]
              cases c e₀ <;> simp <;> ring
        _ = (g true + g false) * (∑ c : E → Bool, ∏ e ∈ s, g (c e)) := (mul_sum _ _ _).symm
    rw [card_insert_of_notMem he₀, pow_succ]
    rw [ih] at h2
    linarith

lemma subgaussian_bool_mgf {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1 / 2) (b : Bool) :
    let ε := 1 / 2 - α
    let g : Bool → ℝ := fun x ↦ Real.exp (ε * α - if x = b then ε else 0)
    ((g true + g false) / 2) ≤ (1 + ε ^ 2 / 2)⁻¹ := by
  intro ε g
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 / 2 := by dsimp [ε]; linarith
  let u := ε / 2
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 / 4 := by dsimp [u]; linarith
  have hgsum : (g true + g false) / 2 =
      Real.exp (-4 * u ^ 2) * ((Real.exp u + Real.exp (-u)) / 2) := by
    have hgtf : g true + g false = Real.exp (ε * α - ε) + Real.exp (ε * α) := by
      cases b
      · dsimp [g]; simp; ring
      · dsimp [g]; simp
    rw [hgtf]
    have he1 : -4 * u ^ 2 + u = ε * α := by dsimp [u, ε]; ring
    have he2 : -4 * u ^ 2 + (-u) = ε * α - ε := by dsimp [u, ε]; ring
    calc
      (Real.exp (ε * α - ε) + Real.exp (ε * α)) / 2
          = (Real.exp (-4 * u ^ 2 + (-u)) + Real.exp (-4 * u ^ 2 + u)) / 2 := by rw [he1, he2]
      _ = Real.exp (-4 * u ^ 2) * ((Real.exp u + Real.exp (-u)) / 2) := by
            rw [Real.exp_add, Real.exp_add]; ring
  have hexp_u : Real.exp u ≤ (1 - u)⁻¹ := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : (Real.exp (-u))⁻¹ ≤ (1 - u)⁻¹ := inv_anti₀ (by linarith) h1
    simpa [Real.exp_neg] using h2
  have hexp_nu : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) h1
    simpa [Real.exp_neg] using h2
  have hexp_sq : Real.exp (-4 * u ^ 2) ≤ (1 + 4 * u ^ 2)⁻¹ := by
    have h1 : 1 + 4 * u ^ 2 ≤ Real.exp (4 * u ^ 2) := by
      linarith [Real.add_one_le_exp (4 * u ^ 2)]
    have h2 : (Real.exp (4 * u ^ 2))⁻¹ ≤ (1 + 4 * u ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
    have hneg : -4 * u ^ 2 = -(4 * u ^ 2) := by ring
    rw [hneg, Real.exp_neg]
    exact h2
  have havg : (Real.exp u + Real.exp (-u)) / 2 ≤ (1 - u ^ 2)⁻¹ := by
    have hident : ((1 - u)⁻¹ + (1 + u)⁻¹) / 2 = (1 - u ^ 2)⁻¹ := by
      have h1mu : (1 : ℝ) - u ≠ 0 := by linarith
      have h1pu : (1 : ℝ) + u ≠ 0 := by linarith
      have h1mu2 : (1 : ℝ) - u ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    linarith [hexp_u, hexp_nu, hident]
  have hprod : Real.exp (-4 * u ^ 2) * ((Real.exp u + Real.exp (-u)) / 2) ≤
      (1 + 4 * u ^ 2)⁻¹ * (1 - u ^ 2)⁻¹ :=
    mul_le_mul hexp_sq havg (by positivity) (by positivity)
  have hpoly : 1 + ε ^ 2 / 2 ≤ (1 + 4 * u ^ 2) * (1 - u ^ 2) := by
    have hdiff : (1 + 4 * u ^ 2) * (1 - u ^ 2) - (1 + ε ^ 2 / 2) = u ^ 2 * (1 - 4 * u ^ 2) := by
      dsimp [u]; ring
    have h14 : 0 ≤ 1 - 4 * u ^ 2 := by nlinarith
    have hnn : 0 ≤ u ^ 2 * (1 - 4 * u ^ 2) := mul_nonneg (sq_nonneg u) h14
    linarith
  have hinv : ((1 + 4 * u ^ 2) * (1 - u ^ 2))⁻¹ ≤ (1 + ε ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) hpoly
  rw [hgsum]
  rw [mul_inv_rev] at hinv
  rw [mul_comm] at hinv
  exact hprod.trans hinv

lemma choose_le_pow : ∀ (m n : ℕ), n.choose m ≤ n ^ m
  | 0, _ => by simp
  | m + 1, 0 => by simp
  | m + 1, n + 1 => by
    rw [Nat.choose_succ_succ]
    have h1 : n.choose m ≤ (n + 1) ^ m :=
      (choose_le_pow m n).trans (Nat.pow_le_pow_left (Nat.le_succ n) m)
    have h2 : n.choose (m + 1) ≤ n * (n + 1) ^ m := by
      calc
        n.choose (m + 1) ≤ n ^ (m + 1) := choose_le_pow (m + 1) n
        _ = n * n ^ m := by ring
        _ ≤ n * (n + 1) ^ m := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) m)
    calc
      n.choose m + n.choose (m + 1) ≤ (n + 1) ^ m + n * (n + 1) ^ m := Nat.add_le_add h1 h2
      _ = (n + 1) ^ (m + 1) := by ring

lemma bad_colouring_card_le {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1 / 2)
    (H : Finset (Fin n)) (b : Bool) :
    let ε := 1 / 2 - α
    (((univ : Finset (Sym2 (Fin n) → Bool)).filter
        (fun c ↦ (Erdos162.colourEdgeCount c H b : ℝ) ≤ α * (H.card.choose 2 : ℝ))).card : ℝ) ≤
      (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) * ((1 + ε ^ 2 / 2)⁻¹) ^ (H.card.choose 2) := by
  intro ε
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  let T := H.sym2.filter (fun e ↦ ¬ e.IsDiag)
  have hTcard : T.card = H.card.choose 2 := card_offDiagSym2 H
  let g : Bool → ℝ := fun x ↦ Real.exp (ε * α - if x = b then ε else 0)
  have hg_pos : ∀ x, 0 ≤ g x := fun x ↦ (Real.exp_pos _).le
  have hbad_one : ∀ c : Sym2 (Fin n) → Bool,
      (Erdos162.colourEdgeCount c H b : ℝ) ≤ α * (H.card.choose 2 : ℝ) →
      (1 : ℝ) ≤ ∏ e ∈ T, g (c e) := by
    intro c hc
    have hcnt : Erdos162.colourEdgeCount c H b = (T.filter (fun e ↦ c e = b)).card := by
      simp [Erdos162.colourEdgeCount, T, filter_filter]
    have hsum_ind : (∑ e ∈ T, (if c e = b then (1 : ℝ) else 0)) =
        (Erdos162.colourEdgeCount c H b : ℝ) := by
      rw [hcnt, sum_boole]
    have hexp_sum : (∏ e ∈ T, g (c e)) =
        Real.exp (∑ e ∈ T, (ε * α - if c e = b then ε else 0)) := by
      simpa [g] using (Real.exp_sum T (fun e ↦ ε * α - if c e = b then ε else 0)).symm
    have hlin_sum : (∑ e ∈ T, (ε * α - if c e = b then ε else 0)) =
        ε * α * (H.card.choose 2 : ℝ) - ε * (Erdos162.colourEdgeCount c H b : ℝ) := by
      have hite : ∀ e : Sym2 (Fin n),
          (if c e = b then ε else 0) = ε * (if c e = b then (1 : ℝ) else 0) := by
        intro e; split_ifs <;> ring
      calc
        (∑ e ∈ T, (ε * α - if c e = b then ε else 0))
            = (∑ _e ∈ T, ε * α) - ∑ e ∈ T, ε * (if c e = b then (1 : ℝ) else 0) := by
                rw [← sum_sub_distrib]
                refine sum_congr rfl (fun e _ ↦ ?_)
                rw [hite]
        _ = (T.card : ℝ) * (ε * α) - ε * (∑ e ∈ T, if c e = b then (1 : ℝ) else 0) := by
              rw [sum_const, nsmul_eq_mul, ← mul_sum]
        _ = ε * α * (H.card.choose 2 : ℝ) - ε * (Erdos162.colourEdgeCount c H b : ℝ) := by
              rw [hTcard, hsum_ind]; ring
    rw [hexp_sum, hlin_sum]
    have hnonneg : 0 ≤ ε * α * (H.card.choose 2 : ℝ) - ε * (Erdos162.colourEdgeCount c H b : ℝ) := by
      nlinarith [hε0, hc]
    exact Real.one_le_exp hnonneg
  let Bad := (univ : Finset (Sym2 (Fin n) → Bool)).filter
    (fun c ↦ (Erdos162.colourEdgeCount c H b : ℝ) ≤ α * (H.card.choose 2 : ℝ))
  have h1_le : (Bad.card : ℝ) ≤ ∑ c ∈ Bad, ∏ e ∈ T, g (c e) := by
    calc
      (Bad.card : ℝ) = ∑ _c ∈ Bad, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ Bad, ∏ e ∈ T, g (c e) :=
            sum_le_sum (fun c hc ↦ hbad_one c (mem_filter.mp hc).2)
  have h2_le : (∑ c ∈ Bad, ∏ e ∈ T, g (c e)) ≤
      ∑ c : Sym2 (Fin n) → Bool, ∏ e ∈ T, g (c e) :=
    sum_le_univ_sum_of_nonneg (fun c ↦ prod_nonneg (fun e _ ↦ hg_pos (c e)))
  have hmgf := subgaussian_bool_mgf h0 h1 b
  have havg_nn : 0 ≤ (g true + g false) / 2 := by
    have ht := hg_pos true
    have hf := hg_pos false
    linarith
  calc
    (Bad.card : ℝ) ≤ ∑ c : Sym2 (Fin n) → Bool, ∏ e ∈ T, g (c e) := h1_le.trans h2_le
    _ = (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) * ((g true + g false) / 2) ^ T.card :=
          sum_bool_fn_prod T g
    _ ≤ (Fintype.card (Sym2 (Fin n) → Bool) : ℝ) * ((1 + ε ^ 2 / 2)⁻¹) ^ (H.card.choose 2) := by
          rw [hTcard]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ havg_nn hmgf _) (by positivity)

lemma nat_choose_two_mul_two (m : ℕ) : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
  have hnat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  exact_mod_cast hnat

lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hlt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)]
  have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlt
    rw [Real.exp_neg, inv_inv] at hinv
    linarith
  have h5 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

lemma erdos162_upper_bound {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1 / 2) :
    let ε := 1 / 2 - α
    let L₀ := Real.log (1 + ε ^ 2 / 2)
    let c₂ := 8 * L₀⁻¹ + 6
    ∀ {n : ℕ}, 4 ≤ n → (Erdos162.F n α : ℝ) < c₂ * Real.log n := by
  intro ε L₀ c₂ n hn
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hL₀ : 0 < L₀ := by dsimp [L₀]; exact Real.log_pos (by nlinarith)
  let invL₀ := L₀⁻¹
  have hinvL₀ : 0 < invL₀ := inv_pos.mpr hL₀
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_gt : 1 < Real.log n := by
    have h4 : Real.exp 1 < (n : ℝ) :=
      exp_one_lt_four.trans_le (by exact_mod_cast hn)
    simpa using Real.log_lt_log (Real.exp_pos 1) h4
  let k : ℕ := Nat.ceil (8 * invL₀ * Real.log n) + 2
  have hk2 : 2 ≤ k := by omega
  have hk_lt_c2 : (k : ℝ) < c₂ * Real.log n := by
    have hceil : (Nat.ceil (8 * invL₀ * Real.log n) : ℝ) < 8 * invL₀ * Real.log n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hk_eq : (k : ℝ) = (Nat.ceil (8 * invL₀ * Real.log n) : ℝ) + 2 := by
      dsimp [k]; push_cast; ring
    dsimp [c₂, invL₀] at hceil hk_eq ⊢
    linarith
  by_cases hkn : n < k
  · have hFle : Erdos162.F n α ≤ n + 1 := Nat.sInf_le ⟨fun _ ↦ true, isBalancedAbove_succ n α _⟩
    have hFk : (Erdos162.F n α : ℝ) ≤ k := by exact_mod_cast (by omega : Erdos162.F n α ≤ k)
    exact hFk.trans_lt hk_lt_c2
  · push Not at hkn
    let Ω := (univ : Finset (Sym2 (Fin n) → Bool))
    let Ωcard : ℝ := Fintype.card (Sym2 (Fin n) → Bool)
    have hΩpos : 0 < Ωcard := by dsimp [Ωcard]; positivity
    let q := (1 + ε ^ 2 / 2)⁻¹
    have hq_exp : q = Real.exp (-L₀) := by
      dsimp [q, L₀]
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    let BadPair (H : Finset (Fin n)) (b : Bool) : Finset (Sym2 (Fin n) → Bool) :=
      Ω.filter (fun c ↦ (Erdos162.colourEdgeCount c H b : ℝ) ≤ α * (H.card.choose 2 : ℝ))
    let BadM (m : ℕ) : Finset (Sym2 (Fin n) → Bool) :=
      ((univ : Finset (Fin n)).powersetCard m).biUnion (fun H ↦
        BadPair H true ∪ BadPair H false)
    let AllBad : Finset (Sym2 (Fin n) → Bool) := (Icc k n).biUnion BadM
    have hEachM : ∀ m ∈ Icc k n, ((BadM m).card : ℝ) ≤ Ωcard * (2 * (n : ℝ))⁻¹ := by
      intro m hm
      rw [mem_Icc] at hm
      have hm2 : 2 ≤ m := le_trans hk2 hm.1
      have hkm1 : 8 * Real.log n ≤ ((m - 1 : ℕ) : ℝ) * L₀ := by
        have h1 : 8 * invL₀ * Real.log n ≤ (Nat.ceil (8 * invL₀ * Real.log n) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (8 * invL₀ * Real.log n) : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) := by
          have hm_nat : Nat.ceil (8 * invL₀ * Real.log n) + 1 ≤ m - 1 := by omega
          exact_mod_cast hm_nat
        have h3 : 8 * invL₀ * Real.log n ≤ ((m - 1 : ℕ) : ℝ) := by linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hL₀.le
        have hcancel : 8 * invL₀ * Real.log n * L₀ = 8 * Real.log n := by
          dsimp [invL₀]
          field_simp [hL₀.ne']
        linarith
      have hchoose_real := nat_choose_two_mul_two m
      have hlog4n2 : Real.log (4 * (n : ℝ) ^ 2) ≤ 4 * Real.log n := by
        have hle : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
          have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
          have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
      have hexp_bound : q ^ (m.choose 2) ≤ ((4 * (n : ℝ) ^ 2) ^ m)⁻¹ := by
        have hmc : (m : ℝ) * Real.log (4 * (n : ℝ) ^ 2) ≤ (m.choose 2 : ℝ) * L₀ := by
          have hhalf : 2 * Real.log (4 * (n : ℝ) ^ 2) ≤ ((m - 1 : ℕ) : ℝ) * L₀ := by
            linarith [hlog4n2, hkm1]
          have hmulm := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ m)
          nlinarith [hchoose_real, hmulm]
        have hqpow : q ^ (m.choose 2) = Real.exp (-(m.choose 2 : ℝ) * L₀) := by
          rw [hq_exp, ← Real.exp_nat_mul]
          ring_nf
        have hrhs : ((4 * (n : ℝ) ^ 2) ^ m)⁻¹ =
            Real.exp (-(m : ℝ) * Real.log (4 * (n : ℝ) ^ 2)) := by
          have hlog_pow : Real.log ((4 * (n : ℝ) ^ 2) ^ m) = (m : ℝ) * Real.log (4 * (n : ℝ) ^ 2) :=
            Real.log_pow _ m
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (4 * (n : ℝ) ^ 2) ^ m), ← Real.exp_neg,
            hlog_pow]
          ring_nf
        rw [hqpow, hrhs]
        exact Real.exp_le_exp.mpr (by linarith)
      have hbi : (BadM m).card ≤
          ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
            ((BadPair H true).card + (BadPair H false).card) :=
        (card_biUnion_le).trans (sum_le_sum (fun H _ ↦ card_union_le _ _))
      have hcast_bi : ((BadM m).card : ℝ) ≤
          (n.choose m : ℝ) * (2 * Ωcard * q ^ (m.choose 2)) := by
        refine (Nat.cast_le.mpr hbi).trans ?_
        rw [Nat.cast_sum]
        calc
          (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
              (((BadPair H true).card + (BadPair H false).card : ℕ) : ℝ))
              ≤ ∑ _H ∈ (univ : Finset (Fin n)).powersetCard m,
                  (2 * Ωcard * q ^ (m.choose 2)) := by
                    refine sum_le_sum (fun H hH ↦ ?_)
                    rw [Nat.cast_add]
                    have hHm : H.card = m := (mem_powersetCard.mp hH).2
                    have hbt : ((BadPair H true).card : ℝ) ≤ Ωcard * q ^ (H.card.choose 2) :=
                      bad_colouring_card_le h0 h1 H true
                    have hbf : ((BadPair H false).card : ℝ) ≤ Ωcard * q ^ (H.card.choose 2) :=
                      bad_colouring_card_le h0 h1 H false
                    rw [hHm] at hbt hbf
                    linarith
          _ = (n.choose m : ℝ) * (2 * Ωcard * q ^ (m.choose 2)) := by
                simp [nsmul_eq_mul]
      have hnm : (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast choose_le_pow m n
      have hpow_dom : (n : ℝ) ^ m * (4 * (n : ℝ)) ≤ (4 * (n : ℝ) ^ 2) ^ m := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have h4n1 : (1 : ℝ) ≤ (4 * (n : ℝ)) ^ d := one_le_pow₀ (by linarith)
        calc
          (n : ℝ) ^ (1 + d) * (4 * (n : ℝ))
              = (n : ℝ) ^ (1 + d) * (4 * (n : ℝ)) * 1 := by ring
          _ ≤ (n : ℝ) ^ (1 + d) * (4 * (n : ℝ)) * (4 * (n : ℝ)) ^ d :=
                mul_le_mul_of_nonneg_left h4n1 (by positivity)
          _ = (4 * (n : ℝ) ^ 2) ^ (1 + d) := by ring
      have hinv_dom : ((4 * (n : ℝ) ^ 2) ^ m)⁻¹ ≤ ((n : ℝ) ^ m * (4 * (n : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) hpow_dom
      have hstep : 2 * (n : ℝ) ^ m * ((4 * (n : ℝ) ^ 2) ^ m)⁻¹ ≤ (2 * (n : ℝ))⁻¹ := by
        calc
          2 * (n : ℝ) ^ m * ((4 * (n : ℝ) ^ 2) ^ m)⁻¹
              ≤ 2 * (n : ℝ) ^ m * ((n : ℝ) ^ m * (4 * (n : ℝ)))⁻¹ :=
                mul_le_mul_of_nonneg_left hinv_dom (by positivity)
          _ = (2 * (n : ℝ))⁻¹ := by
                have hnpow0 : (n : ℝ) ^ m ≠ 0 := by positivity
                field_simp
                ring
      calc
        ((BadM m).card : ℝ)
            ≤ (n.choose m : ℝ) * (2 * Ωcard * q ^ (m.choose 2)) := hcast_bi
        _ ≤ (n : ℝ) ^ m * (2 * Ωcard * ((4 * (n : ℝ) ^ 2) ^ m)⁻¹) := by
              refine mul_le_mul hnm ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ = Ωcard * (2 * (n : ℝ) ^ m * ((4 * (n : ℝ) ^ 2) ^ m)⁻¹) := by ring
        _ ≤ Ωcard * (2 * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hstep hΩpos.le
    have hAllBad_lt : AllBad.card < Ω.card := by
      have hcard_icc : ((Icc k n).card : ℝ) ≤ n := by
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : n + 1 - k ≤ n)
      have hlt_real : (AllBad.card : ℝ) < Ωcard := by
        calc
          (AllBad.card : ℝ) ≤ ∑ m ∈ Icc k n, ((BadM m).card : ℝ) := by
                exact_mod_cast card_biUnion_le
          _ ≤ ∑ _m ∈ Icc k n, Ωcard * (2 * (n : ℝ))⁻¹ := sum_le_sum hEachM
          _ = ((Icc k n).card : ℝ) * (Ωcard * (2 * (n : ℝ))⁻¹) := by simp [nsmul_eq_mul]
          _ ≤ (n : ℝ) * (Ωcard * (2 * (n : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_right hcard_icc (by positivity)
          _ = Ωcard / 2 := by
                field_simp [hn_pos.ne']
          _ < Ωcard := by linarith
      have hΩeq : (Ω.card : ℝ) = Ωcard := by simp [Ω, Ωcard]
      rw [← hΩeq] at hlt_real
      exact_mod_cast hlt_real
    have hsdiff : (Ω \ AllBad).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have hsub : Ω ⊆ AllBad := sdiff_eq_empty_iff_subset.mp hemp
      exact Nat.lt_irrefl _ (hAllBad_lt.trans_le (card_le_card hsub))
    obtain ⟨c, hc⟩ := hsdiff
    rw [Finset.mem_sdiff] at hc
    have hbal : Erdos162.IsBalancedAbove n α c k := by
      intro H hH b
      have hm_icc : H.card ∈ Icc k n := by
        rw [mem_Icc]
        have hHle := H.card_le_univ
        simp only [Fintype.card_fin] at hHle
        exact ⟨hH, hHle⟩
      have hH_pow : H ∈ (univ : Finset (Fin n)).powersetCard H.card := by
        rw [mem_powersetCard]
        exact ⟨subset_univ H, rfl⟩
      by_contra! hbad
      apply hc.2
      rw [mem_biUnion]
      refine ⟨H.card, hm_icc, ?_⟩
      rw [mem_biUnion]
      refine ⟨H, hH_pow, ?_⟩
      cases b
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hbad⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hbad⟩)
    have hFle : Erdos162.F n α ≤ k := Nat.sInf_le ⟨c, hbal⟩
    exact (Nat.cast_le.mpr hFle).trans_lt hk_lt_c2

end Erdos162Proof

namespace Erdos162

theorem erdos_162.variants.bounds (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1 / 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      c₁ * Real.log n < F n α ∧ (F n α : ℝ) < c₂ * Real.log n := by
  let ε := 1 / 2 - α
  let L₀ := Real.log (1 + ε ^ 2 / 2)
  let c₁ : ℝ := 1 / (2 * Real.log 2)
  let c₂ : ℝ := max (c₁ + 1) (8 * L₀⁻¹ + 6)
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hc₁₂ : c₁ < c₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨c₁, c₂, hc₁, hc₁₂, eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
  refine ⟨Erdos162Proof.erdos162_lower_bound h0 hn, ?_⟩
  have hup := Erdos162Proof.erdos162_upper_bound h0 h1 hn
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hle : 8 * L₀⁻¹ + 6 ≤ c₂ := le_max_right _ _
  exact hup.trans_le (mul_le_mul_of_nonneg_right hle hlogn.le)

end Erdos162
