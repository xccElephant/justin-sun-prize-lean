module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Tactic

/-!
# Proof of Erdős Problem 1085 (`variants.upper_d4_erdos`)

For `d ≥ 4`, let `p = d / 2 ≥ 2`. We prove `erdos_1085.variants.upper_d4_erdos` in three steps:

1. **Gram–Schmidt Orthogonal-Planes Obstruction**: No unit-distance graph of a finite point set
   in `ℝ^d` contains `SimpleGraph.completeEquipartiteGraph (p + 1) 3`.
2. **Erdős–Stone Edge Bound**: Combining
   `SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree` with minimum-degree
   vertex deletion (`SimpleGraph.card_edgeFinset_deleteIncidenceSet_le_extremalNumber`) bounds
   `extremalNumber n (completeEquipartiteGraph (p + 1) 3)` by
   `(c / 2) * n ^ 2 + c * n + N₀ ^ 2` for every `c = (1 - 1 / p) + δ` (`δ > 0`).
3. **Asymptotic Error Function**: Setting
   `g n = max 0 (f d n / n ^ 2 - (p - 1) / (2 * p))` (with `g 0 = 0`) satisfies both
   `f d n ≤ ((p - 1) / (2 * p) + g n) * n ^ 2` for all `n` and `Tendsto g atTop (𝓝 0)`.
-/

@[expose] public section

open Filter SimpleGraph
open scoped Topology Finset

namespace Erdos1085

/-- The number of unordered pairs of points of a finite set `s` in a metric space at distance `1`. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

/-- The maximal number of unit-distance pairs determined by a set of `n` points in `ℝ^d`. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (EuclideanSpace ℝ (Fin d))) (_ : s.card = n), unitDistNum s

private lemma dist_eq_of_mk_eq {X : Type*} [MetricSpace X] {a b x y : X}
    (h : s(a, b) = s(x, y)) : dist a b = dist x y := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact _root_.dist_comm _ _

private lemma dist_out_mk {X : Type*} [MetricSpace X] (x y : X) :
    dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y :=
  dist_eq_of_mk_eq (Quot.out_eq s(x, y))

private lemma four_point_unit_inner_zero {d : ℕ} {a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin d)}
    (h11 : dist a₁ b₁ = 1) (h21 : dist a₂ b₁ = 1)
    (h12 : dist a₁ b₂ = 1) (h22 : dist a₂ b₂ = 1) :
    inner ℝ (a₂ - a₁) (b₂ - b₁) = 0 := by
  set x := a₂ - a₁
  set y := b₂ - b₁
  set z := a₁ - b₁
  have hz : ‖z‖ ^ 2 = 1 := by
    rw [← dist_eq_norm, h11]; norm_num
  have hzx : ‖z + x‖ ^ 2 = 1 := by
    have : z + x = a₂ - b₁ := by dsimp [z, x]; abel
    rw [this, ← dist_eq_norm, h21]; norm_num
  have hzy : ‖z - y‖ ^ 2 = 1 := by
    have : z - y = a₁ - b₂ := by dsimp [z, y]; abel
    rw [this, ← dist_eq_norm, h12]; norm_num
  have hzxy : ‖(z + x) - y‖ ^ 2 = 1 := by
    have : (z + x) - y = a₂ - b₂ := by dsimp [z, x, y]; abel
    rw [this, ← dist_eq_norm, h22]; norm_num
  rw [norm_add_sq_real] at hzx
  rw [norm_sub_sq_real] at hzy
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left] at hzxy
  linarith

private lemma sphere_three_not_collinear {d : ℕ} {q a b c : EuclideanSpace ℝ (Fin d)}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : dist a q = 1) (hb : dist b q = 1) (hc : dist c q = 1) :
    ∀ t : ℝ, b - a ≠ t • (c - a) := by
  intro t ht
  set r := a - q
  set w := c - a
  have hw0 : ‖w‖ ^ 2 ≠ 0 := by
    intro h0
    have hw : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact hac (sub_eq_zero.mp hw).symm
  have hr : ‖r‖ ^ 2 = 1 := by rw [← dist_eq_norm, ha]; norm_num
  have hrw : ‖r + w‖ ^ 2 = 1 := by
    have : r + w = c - q := by dsimp [r, w]; abel
    rw [this, ← dist_eq_norm, hc]; norm_num
  have hrtw : ‖r + t • w‖ ^ 2 = 1 := by
    have : r + t • w = b - q := by rw [← ht]; dsimp [r]; abel
    rw [this, ← dist_eq_norm, hb]; norm_num
  rw [norm_add_sq_real] at hrw hrtw
  rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hrtw
  have hprod : (t ^ 2 - t) * ‖w‖ ^ 2 = 0 := by
    linear_combination hrtw - t * hrw + (t - 1) * hr
  have htt : t * (t - 1) = 0 := by
    have := (mul_eq_zero.mp hprod).resolve_right hw0
    linarith
  rcases mul_eq_zero.mp htt with rfl | ht1
  · simp only [zero_smul] at ht
    exact hab (sub_eq_zero.mp ht).symm
  · have ht1' : t = 1 := by linarith
    subst ht1'
    simp only [one_smul] at ht
    exact hbc (sub_eq_zero.mp (by
      have : b - c = (b - a) - (c - a) := by abel
      rw [this, ht, sub_self]))

private lemma linearIndependent_of_orth_nonzero {d : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → EuclideanSpace ℝ (Fin d))
    (hne : ∀ i, w i ≠ 0)
    (horth : ∀ i j, i ≠ j → inner ℝ (w i) (w j) = 0) :
    LinearIndependent ℝ w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hinner : inner ℝ (∑ j : ι, g j • w j) (w i) = 0 := by
    rw [hg, inner_zero_left]
  rw [sum_inner] at hinner
  have hsum : ∑ j : ι, inner ℝ (g j • w j) (w i) = g i * ‖w i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp
    · intro j _ hji
      rw [inner_smul_left, horth j i hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hinner
  have hnorm : ‖w i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne i))
  exact (mul_eq_zero.mp hinner).resolve_right hnorm

private def unitDistGraph {d n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    SimpleGraph (Fin n) where
  Adj i j := dist (pts i) (pts j) = 1
  symm := ⟨fun _ _ h => by rwa [_root_.dist_comm]⟩
  loopless := ⟨fun i h => by simp at h⟩

private lemma unitDistGraph_free_completeEquipartite {d n : ℕ} (hd : 4 ≤ d)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (hpts : Function.Injective pts) :
    (completeEquipartiteGraph (d / 2 + 1) 3).Free (unitDistGraph pts) := by
  set p := d / 2
  have hp2 : 2 ≤ p := by omega
  intro hcopy
  obtain ⟨c⟩ := hcopy
  let P : Fin (p + 1) → Fin 3 → EuclideanSpace ℝ (Fin d) := fun i j => pts (c (i, j))
  have hPinj : ∀ i₁ j₁ i₂ j₂, P i₁ j₁ = P i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h
    have h1 := c.injective (hpts h)
    exact Prod.mk.inj h1
  have hPdist : ∀ {i₁ i₂ : Fin (p + 1)}, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin 3, dist (P i₁ j₁) (P i₂ j₂) = 1 := by
    intro i₁ i₂ hne j₁ j₂
    exact c.toHom.map_adj (show (completeEquipartiteGraph (p + 1) 3).Adj (i₁, j₁) (i₂, j₂) from hne)
  let u : Fin (p + 1) → EuclideanSpace ℝ (Fin d) := fun i => P i 1 - P i 0
  let v : Fin (p + 1) → EuclideanSpace ℝ (Fin d) := fun i => P i 2 - P i 0
  have hu_ne : ∀ i : Fin (p + 1), u i ≠ 0 := by
    intro i h0
    have := (hPinj i 1 i 0 (sub_eq_zero.mp h0)).2
    exact absurd this (by decide)
  have huv_orth : ∀ i k : Fin (p + 1), i ≠ k →
      inner ℝ (u i) (u k) = 0 ∧ inner ℝ (u i) (v k) = 0 ∧
      inner ℝ (v i) (u k) = 0 ∧ inner ℝ (v i) (v k) = 0 := by
    intro i k hik
    refine ⟨four_point_unit_inner_zero (hPdist hik 0 0) (hPdist hik 1 0) (hPdist hik 0 1) (hPdist hik 1 1),
      four_point_unit_inner_zero (hPdist hik 0 0) (hPdist hik 1 0) (hPdist hik 0 2) (hPdist hik 1 2),
      four_point_unit_inner_zero (hPdist hik 0 0) (hPdist hik 2 0) (hPdist hik 0 1) (hPdist hik 2 1),
      four_point_unit_inner_zero (hPdist hik 0 0) (hPdist hik 2 0) (hPdist hik 0 2) (hPdist hik 2 2)⟩
  let e : Fin (p + 1) × Fin 2 → EuclideanSpace ℝ (Fin d) := fun x =>
    match x.2 with
    | ⟨0, _⟩ => u x.1
    | ⟨1, _⟩ => v x.1 - (inner ℝ (u x.1) (v x.1) / ‖u x.1‖ ^ 2) • u x.1
  have he_ne : ∀ x : Fin (p + 1) × Fin 2, e x ≠ 0 := by
    rintro ⟨i, j⟩
    fin_cases j
    · exact hu_ne i
    · change v i - (inner ℝ (u i) (v i) / ‖u i‖ ^ 2) • u i ≠ 0
      intro h0
      have hother : ∃ k : Fin (p + 1), i ≠ k := by
        by_cases hi0 : i = 0
        · exact ⟨⟨1, by omega⟩, by intro h; subst hi0; exact absurd (congrArg Fin.val h) (by simp)⟩
        · exact ⟨0, hi0⟩
      obtain ⟨k, hik⟩ := hother
      have h01 : P i 0 ≠ P i 1 := fun h => absurd (hPinj i 0 i 1 h).2 (by decide)
      have h12 : P i 1 ≠ P i 2 := fun h => absurd (hPinj i 1 i 2 h).2 (by decide)
      have h02 : P i 0 ≠ P i 2 := fun h => absurd (hPinj i 0 i 2 h).2 (by decide)
      have hcol := sphere_three_not_collinear h02 h12.symm h01
        (hPdist hik 0 0) (hPdist hik 2 0) (hPdist hik 1 0)
        (inner ℝ (u i) (v i) / ‖u i‖ ^ 2)
      exact hcol (sub_eq_zero.mp h0)
  have he_orth : ∀ x y : Fin (p + 1) × Fin 2, x ≠ y → inner ℝ (e x) (e y) = 0 := by
    rintro ⟨i, j₁⟩ ⟨k, j₂⟩ hne
    by_cases hik : i = k
    · subst hik
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      have hun : ‖u i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu_ne i))
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hj
      · change inner ℝ (u i) (v i - (inner ℝ (u i) (v i) / ‖u i‖ ^ 2) • u i) = 0
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hun, sub_self]
      · change inner ℝ (v i - (inner ℝ (u i) (v i) / ‖u i‖ ^ 2) • u i) (u i) = 0
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
        simp only [conj_trivial]
        rw [div_mul_cancel₀ _ hun, sub_self]
      · exact absurd rfl hj
    · obtain ⟨huu, huv, hvu, hvv⟩ := huv_orth i k hik
      have hcomb : ∀ {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)} (a b : ℝ),
          inner ℝ x₁ x₂ = 0 → inner ℝ x₁ y₂ = 0 → inner ℝ y₁ x₂ = 0 → inner ℝ y₁ y₂ = 0 →
          inner ℝ (y₁ - a • x₁) (y₂ - b • x₂) = 0 := by
        intro x₁ y₁ x₂ y₂ a b h1 h2 h3 h4
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          h1, h2, h3, h4]
        simp
      fin_cases j₁ <;> fin_cases j₂
      · exact huu
      · change inner ℝ (u i) (v k - (inner ℝ (u k) (v k) / ‖u k‖ ^ 2) • u k) = 0
        rw [inner_sub_right, inner_smul_right, huv, huu]; ring
      · change inner ℝ (v i - (inner ℝ (u i) (v i) / ‖u i‖ ^ 2) • u i) (u k) = 0
        rw [inner_sub_left, inner_smul_left, hvu, huu]; simp
      · exact hcomb _ _ huu huv hvu hvv
  have hli : LinearIndependent ℝ e := linearIndependent_of_orth_nonzero e he_ne he_orth
  have hcard : Fintype.card (Fin (p + 1) × Fin 2) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

private lemma card_edgeFinset_unitDistGraph {d n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (hs : s.card = n) :
    ∃ (pts : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective pts ∧
      letI : DecidableRel (unitDistGraph pts).Adj := Classical.decRel _
      #(unitDistGraph pts).edgeFinset = unitDistNum s := by
  classical
  let e : Fin n ≃ s := Fintype.equivOfCardEq (by simp [hs])
  let pts : Fin n → EuclideanSpace ℝ (Fin d) := fun i => (e i).1
  have hpts : Function.Injective pts := fun i j h => e.injective (Subtype.ext h)
  refine ⟨pts, hpts, ?_⟩
  let G := unitDistGraph pts
  have hbij : #(G.edgeFinset) = unitDistNum s := by
    unfold unitDistNum
    refine Finset.card_bij (fun q _ => Sym2.map pts q) ?_ ?_ ?_
    · intro q hq
      rw [mem_edgeFinset] at hq
      induction q using Sym2.ind with
      | _ i j =>
        rw [Finset.mem_filter, Finset.mem_sym2_iff]
        refine ⟨?_, ?_⟩
        · intro x hx
          change x ∈ s(pts i, pts j) at hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact (e i).2
          · exact (e j).2
        · change dist (s(pts i, pts j)).out.1 (s(pts i, pts j)).out.2 = 1
          rw [dist_out_mk]
          exact hq
    · intro q₁ _ q₂ _ hmap
      exact Sym2.map.injective hpts hmap
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_sym2_iff] at hp
      rcases hp with ⟨hp_mem, hp_dist⟩
      induction p using Sym2.ind with
      | _ x y =>
        have hx : x ∈ s := hp_mem x (Sym2.mem_mk_left x y)
        have hy : y ∈ s := hp_mem y (Sym2.mem_mk_right x y)
        refine ⟨s(e.symm ⟨x, hx⟩, e.symm ⟨y, hy⟩), ?_, ?_⟩
        · rw [mem_edgeFinset]
          change dist (pts (e.symm ⟨x, hx⟩)) (pts (e.symm ⟨y, hy⟩)) = 1
          have h1 : pts (e.symm ⟨x, hx⟩) = x := by simp [pts]
          have h2 : pts (e.symm ⟨y, hy⟩) = y := by simp [pts]
          rw [h1, h2]
          rwa [dist_out_mk] at hp_dist
        · simp [pts]
  exact hbij

private lemma card_edgeFinset_le_deleteIncidenceSet_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #G.edgeFinset ≤ #(G.deleteIncidenceSet v).edgeFinset + G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  calc #G.edgeFinset
      ≤ #((G.deleteIncidenceSet v).edgeFinset ∪ G.incidenceFinset v) := by
        refine Finset.card_le_card fun e he => ?_
        rw [Finset.mem_union]
        by_cases hv : v ∈ e
        · right
          rw [mem_incidenceFinset]
          exact ⟨mem_edgeFinset.mp he, hv⟩
        · left
          rw [mem_edgeFinset] at he ⊢
          rw [edgeSet_deleteIncidenceSet]
          exact ⟨he, fun h => hv h.2⟩
    _ ≤ #(G.deleteIncidenceSet v).edgeFinset + #(G.incidenceFinset v) :=
        Finset.card_union_le _ _

private lemma extremalNumber_completeEquipartite_upper {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ,
      (extremalNumber n (completeEquipartiteGraph (p + 1) 3) : ℝ) ≤
        ((1 - 1 / (p : ℝ) + δ) / 2) * (n : ℝ) ^ 2 + (1 - 1 / (p : ℝ) + δ) * (n : ℝ) + (N₀ : ℝ) ^ 2 := by
  classical
  have hES := eventually_completeEquipartiteGraph_isContained_of_minDegree hδ p 3
  rw [Filter.eventually_atTop] at hES
  obtain ⟨N₁, hN₁⟩ := hES
  set N₀ := max N₁ 1
  set c : ℝ := 1 - 1 / (p : ℝ) + δ
  have hc_pos : 0 < c := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hdiv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
    linarith
  refine ⟨N₀, fun n => ?_⟩
  induction n with
  | zero =>
    have h0 : extremalNumber 0 (completeEquipartiteGraph (p + 1) 3) = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      conv_lhs => rw [← Fintype.card_fin 0]
      rw [extremalNumber_le_iff]
      intro G _ _
      have : G.edgeFinset = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ a _ => exact Fin.elim0 a
      simp [this]
    rw [h0]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add]
    positivity
  | succ m ih =>
    by_cases hm : m + 1 < N₀
    · have hle : extremalNumber (m + 1) (completeEquipartiteGraph (p + 1) 3) ≤ (m + 1) ^ 2 := by
        conv_lhs => rw [← Fintype.card_fin (m + 1)]
        rw [extremalNumber_le_iff]
        intro G _ _
        calc #G.edgeFinset ≤ (Fintype.card (Fin (m + 1))).choose 2 :=
              G.card_edgeFinset_le_card_choose_two
          _ = (m + 1).choose 2 := by rw [Fintype.card_fin]
          _ ≤ (m + 1) ^ 2 := by
              rw [Nat.choose_two_right, sq]
              exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have h1 : ((extremalNumber (m + 1) (completeEquipartiteGraph (p + 1) 3) : ℕ) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
      have h2 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hm.le
        nlinarith
      have h3 : 0 ≤ (c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2 + c * ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    · push Not at hm
      have hgeN1 : N₁ ≤ m + 1 := (le_max_left N₁ 1).trans hm
      have hnonneg : 0 ≤ (c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2 + c * ((m + 1 : ℕ) : ℝ) + (N₀ : ℝ) ^ 2 := by
        positivity
      conv_lhs => rw [← Fintype.card_fin (m + 1)]
      rw [extremalNumber_le_iff_of_nonneg _ hnonneg]
      intro G _ hfree
      have hmin_lt : (G.minDegree : ℝ) < c * ((m + 1 : ℕ) : ℝ) := by
        by_contra hge
        push Not at hge
        exact hfree (hN₁ (m + 1) hgeN1 hge)
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have hstep1 : #G.edgeFinset ≤ #(G.deleteIncidenceSet v).edgeFinset + G.degree v :=
        card_edgeFinset_le_deleteIncidenceSet_add_degree G v
      have hstep2 : #(G.deleteIncidenceSet v).edgeFinset ≤
          extremalNumber m (completeEquipartiteGraph (p + 1) 3) := by
        simpa [Fintype.card_fin] using card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
      have hcast : (#G.edgeFinset : ℝ) ≤
          (extremalNumber m (completeEquipartiteGraph (p + 1) 3) : ℝ) + (G.minDegree : ℝ) := by
        rw [hv]
        exact_mod_cast hstep1.trans (Nat.add_le_add_right hstep2 _)
      push_cast at hcast hmin_lt ⊢
      nlinarith

private lemma f_le_extremalNumber {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    f d n ≤ extremalNumber n (completeEquipartiteGraph (d / 2 + 1) 3) := by
  classical
  unfold f
  refine ciSup_le' fun s => ?_
  refine ciSup_le' fun hs => ?_
  obtain ⟨pts, hpts, hedge⟩ := card_edgeFinset_unitDistGraph s hs
  rw [← hedge]
  have hfree := unitDistGraph_free_completeEquipartite hd pts hpts
  simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree

private lemma f_zero (d : ℕ) : f d 0 = 0 := by
  unfold f
  refine Nat.eq_zero_of_le_zero ?_
  refine ciSup_le' fun s => ?_
  refine ciSup_le' fun hs => ?_
  have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
  subst hs0
  simp [unitDistNum]

/--
Erdős (1960): for every dimension `d ≥ 4`,
`f d n ≤ ((⌊d/2⌋ - 1) / (2 * ⌊d/2⌋) + o(1)) * n ^ 2`.
-/
theorem erdos_1085.variants.upper_d4_erdos {d : ℕ} (hd : 4 ≤ d) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ n, f d n ≤ (↑(d / 2 - 1) / (2 * ↑(d / 2)) + g n) * n ^ 2 := by
  set p := d / 2
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  set α : ℝ := ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ))
  have hα_eq : α = (1 - 1 / (p : ℝ)) / 2 := by
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ p by omega)
    dsimp [α]
    rw [hsub]
    field_simp [hp_pos.ne']
  let g : ℕ → ℝ := fun n =>
    if n = 0 then 0 else max 0 ((f d n : ℝ) / (n : ℝ) ^ 2 - α)
  refine ⟨g, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := ε / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨N₀, hN₀⟩ := extremalNumber_completeEquipartite_upper hp2 hδ
    set c : ℝ := 1 - 1 / (p : ℝ) + δ
    have hc_pos : 0 < c := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      have hdiv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    set M := max 1 (max (⌈4 * c / ε⌉₊ + 1) (⌈4 * (N₀ : ℝ) ^ 2 / ε⌉₊ + 1))
    refine ⟨M, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn0 : n ≠ 0 := by omega
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnr_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hgn_nonneg : 0 ≤ g n := by simp [g, hn0]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hgn_nonneg]
    simp only [g, hn0, ↓reduceIte]
    rw [max_lt_iff]
    refine ⟨hε, ?_⟩
    have hf_le : (f d n : ℝ) ≤
        ((1 - 1 / (p : ℝ) + δ) / 2) * (n : ℝ) ^ 2 + c * (n : ℝ) + (N₀ : ℝ) ^ 2 := by
      have h1 : (f d n : ℝ) ≤ (extremalNumber n (completeEquipartiteGraph (p + 1) 3) : ℝ) := by
        exact_mod_cast f_le_extremalNumber hd n
      exact h1.trans (hN₀ n)
    have hdiv : (f d n : ℝ) / (n : ℝ) ^ 2 ≤ α + ε / 4 + c / (n : ℝ) + (N₀ : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hnr_sq_pos]
      have hc_term : c / (n : ℝ) * (n : ℝ) ^ 2 = c * (n : ℝ) := by
        field_simp [hnr_pos.ne']
      have hN_term : (N₀ : ℝ) ^ 2 / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (N₀ : ℝ) ^ 2 := by
        field_simp [hnr_pos.ne']
      have hcoeff : ((1 - 1 / (p : ℝ) + δ) / 2) = α + ε / 4 := by
        rw [hα_eq]; dsimp [δ]; ring
      rw [hcoeff] at hf_le
      nlinarith
    have hc_small : c / (n : ℝ) < ε / 4 := by
      have hn_gt : 4 * c / ε < (n : ℝ) := by
        have hceil : ⌈4 * c / ε⌉₊ + 1 ≤ n :=
          (le_max_left _ _).trans ((le_max_right 1 _).trans hn)
        have h1 : 4 * c / ε ≤ (⌈4 * c / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈4 * c / ε⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
        linarith
      rw [div_lt_iff₀ hnr_pos]
      have := (div_lt_iff₀ hε).mp hn_gt
      linarith
    have hN_small : (N₀ : ℝ) ^ 2 / (n : ℝ) ^ 2 < ε / 4 := by
      have hn_gt : 4 * (N₀ : ℝ) ^ 2 / ε < (n : ℝ) := by
        have hceil : ⌈4 * (N₀ : ℝ) ^ 2 / ε⌉₊ + 1 ≤ n :=
          (le_max_right _ _).trans ((le_max_right 1 _).trans hn)
        have h1 : 4 * (N₀ : ℝ) ^ 2 / ε ≤ (⌈4 * (N₀ : ℝ) ^ 2 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈4 * (N₀ : ℝ) ^ 2 / ε⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
        linarith
      have hnsq_ge : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      rw [div_lt_iff₀ hnr_sq_pos]
      have := (div_lt_iff₀ hε).mp hn_gt
      nlinarith
    linarith
  · intro n
    by_cases hn : n = 0
    · subst hn
      simp [f_zero]
    · have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnr_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hge : (f d n : ℝ) / (n : ℝ) ^ 2 - α ≤ g n := by
        simp only [g, hn, ↓reduceIte]
        exact le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right (show (f d n : ℝ) / (n : ℝ) ^ 2 ≤ α + g n by linarith)
        hnr_sq_pos.le
      rw [div_mul_cancel₀ _ hnr_sq_pos.ne'] at hmul
      exact hmul

end Erdos1085
