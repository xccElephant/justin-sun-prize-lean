/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.PrikryWitness

/-!
# Density Below `p₁` of Ground-Model Koepke Witnesses (`PrikryDense`)

Proves `prikry_denseBelow_goodReady`: inside a countable model `M ⊨ ZFC` with measurable
cardinal `κ`, normal ultrafilter `U`, and Prikry forcing `ℙ₁ := prikryPoset hκ hωκ hU`,
given `p₁ ∈ₘ ℙ₁.P` forcing `koepkeGoodF φ_dec`, every extension `q ≤ p₁` in `ℙ₁.P` admits
a pure extension `q' ≤ q` satisfying `GoodReadyM q'`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Disjoint Union Enumeration & Cardinality Helpers -/

/-- If `s, t ∈ₘ finSubM (inaccGtM κ)` with `∀ x ∈ₘ s, ∀ y ∈ₘ t, x ∈ₘ y`, then
`cardM (s ∪ₘ t) = addM (cardM s) (cardM t)` and `ordCollapseM (s ∪ₘ t)` is the concatenation
of `ordCollapseM s` and `ordCollapseM t`. -/
lemma ordCollapseM_union_lt {κ s t : M} (hκ : IsInfCardinalM κ)
    (hs : s ∈ₘ finSubM (inaccGtM κ)) (ht : t ∈ₘ finSubM (inaccGtM κ))
    (hlt : ∀ x y : M, x ∈ₘ s → y ∈ₘ t → x ∈ₘ y) :
    cardM (s ∪ₘ t) = addM (cardM s) (cardM t) ∧
      (∀ i : M, i ∈ₘ cardM s → (ordCollapseM (s ∪ₘ t) ⬝ₘ i) = (ordCollapseM s ⬝ₘ i)) ∧
      (∀ j : M, j ∈ₘ cardM t → (ordCollapseM (s ∪ₘ t) ⬝ₘ addM (cardM s) j) = (ordCollapseM t ⬝ₘ j)) := by
  have hs_sub : s ⊆ₘ κ := subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have ht_sub : t ⊆ₘ κ := subM_trans (mem_finSubM.mp ht).1 (sepM_sub _)
  have hst_sub : (s ∪ₘ t) ⊆ₘ κ := fun x hx => by
    rcases mem_unionM.mp hx with h | h
    · exact hs_sub x h
    · exact ht_sub x h
  have hd_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  have hn_om : cardM t ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht).2
  have hiso_s := ordCollapseM_fin_dom hκ.1.1 hs_sub (mem_finSubM.mp hs).2
  have hiso_t := ordCollapseM_fin_dom hκ.1.1 ht_sub (mem_finSubM.mp ht).2
  let f := concatHeadTail (cardM s) (cardM t) (ordCollapseM s) (ordCollapseM t)
  have hf_sp := concatHeadTail_isFuncM hd_om hn_om
    (isFuncM_cod_mono hiso_s.2.1.1.1 (fun x hx => mem_unionM.mpr (Or.inl hx)))
    (isFuncM_cod_mono hiso_t.2.1.1.1 (fun x hx => mem_unionM.mpr (Or.inr hx)))
  have hadd_ord : IsOrdinalM (addM (cardM s) (cardM t)) := isOrdinalM_mem omegaM_isOrdinal (addM_mem_omegaM hd_om hn_om)
  have hf_ord : ∀ a b : M, a ∈ₘ addM (cardM s) (cardM t) → b ∈ₘ addM (cardM s) (cardM t) →
      (a ∈ₘ b ↔ (f ⬝ₘ a) ∈ₘ (f ⬝ₘ b)) := by
    have hdir : ∀ a b : M, a ∈ₘ addM (cardM s) (cardM t) → b ∈ₘ addM (cardM s) (cardM t) →
        a ∈ₘ b → (f ⬝ₘ a) ∈ₘ (f ⬝ₘ b) := fun a b ha hb hab => by
      by_cases had : a ∈ₘ cardM s
      · by_cases hbd : b ∈ₘ cardM s
        · rw [hf_sp.2.1 a had, hf_sp.2.1 b hbd]; exact (hiso_s.2.2 a b had hbd).mp hab
        · have hb_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om hn_om) b hb
          have hd_le : cardM s ⊆ₘ b := by
            rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd_om) (isOrdinalM_mem omegaM_isOrdinal hb_om) with h | h | h
            · exact (isOrdinalM_mem omegaM_isOrdinal hb_om).1 _ h
            · rw [h]; exact subM_refl _
            · exact (hbd h).elim
          obtain ⟨j, hj_om, rfl⟩ := exists_addM_eq hd_om hb_om hd_le
          have hj_t : j ∈ₘ cardM t := by
            rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal hn_om) with h | h | h
            · exact h
            · rw [h] at hb; exact (mem_irreflM _ hb).elim
            · exact (mem_asymmM hb (addM_strict_mono_right hd_om hn_om hj_om h)).elim
          rw [hf_sp.2.1 a had, hf_sp.2.2 j hj_t]
          exact hlt _ _ (appM_mem hiso_s.2.1.1.1 had) (appM_mem hiso_t.2.1.1.1 hj_t)
      · have ha_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om hn_om) a ha
        have hb_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om hn_om) b hb
        have hd_le_a : cardM s ⊆ₘ a := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd_om) (isOrdinalM_mem omegaM_isOrdinal ha_om) with h | h | h
          · exact (isOrdinalM_mem omegaM_isOrdinal ha_om).1 _ h
          · rw [h]; exact subM_refl _
          · exact (had h).elim
        obtain ⟨ja, hja_om, rfl⟩ := exists_addM_eq hd_om ha_om hd_le_a
        have hja_t : ja ∈ₘ cardM t := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hja_om) (isOrdinalM_mem omegaM_isOrdinal hn_om) with h | h | h
          · exact h
          · rw [h] at ha; exact (mem_irreflM _ ha).elim
          · exact (mem_asymmM ha (addM_strict_mono_right hd_om hn_om hja_om h)).elim
        have hd_le_b : cardM s ⊆ₘ b := fun z hz => (isOrdinalM_mem omegaM_isOrdinal hb_om).1 _ hab z (hd_le_a z hz)
        obtain ⟨jb, hjb_om, rfl⟩ := exists_addM_eq hd_om hb_om hd_le_b
        have hjb_t : jb ∈ₘ cardM t := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hjb_om) (isOrdinalM_mem omegaM_isOrdinal hn_om) with h | h | h
          · exact h
          · rw [h] at hb; exact (mem_irreflM _ hb).elim
          · exact (mem_asymmM hb (addM_strict_mono_right hd_om hn_om hjb_om h)).elim
        have hja_jb : ja ∈ₘ jb := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hja_om) (isOrdinalM_mem omegaM_isOrdinal hjb_om) with h | h | h
          · exact h
          · rw [h] at hab; exact (mem_irreflM _ hab).elim
          · exact (mem_asymmM hab (addM_strict_mono_right hd_om hjb_om hja_om h)).elim
        rw [hf_sp.2.2 ja hja_t, hf_sp.2.2 jb hjb_t]
        exact (hiso_t.2.2 ja jb hja_t hjb_t).mp hja_jb
    intro a b ha hb
    refine ⟨hdir a b ha hb, fun hfb => ?_⟩
    rcases ord_trichotomy (isOrdinalM_mem hadd_ord ha) (isOrdinalM_mem hadd_ord hb) with h | rfl | h
    · exact h
    · exact (mem_irreflM _ hfb).elim
    · exact (mem_asymmM hfb (hdir b a hb ha h)).elim
  have hf_bij : IsBijM f (addM (cardM s) (cardM t)) (s ∪ₘ t) := by
    refine ⟨⟨hf_sp.1, fun a ha b hb heq => ?_⟩, fun y hy => ?_⟩
    · rcases ord_trichotomy (isOrdinalM_mem hadd_ord ha) (isOrdinalM_mem hadd_ord hb) with h | h | h
      · exact (mem_irreflM _ (heq ▸ (hf_ord a b ha hb).mp h)).elim
      · exact h
      · exact (mem_irreflM _ (heq ▸ (hf_ord b a hb ha).mp h)).elim
    · rcases mem_unionM.mp hy with hys | hyt
      · obtain ⟨i, hi, rfl⟩ := hiso_s.2.1.2 y hys
        exact ⟨i, addM_le_right hd_om hn_om i hi, hf_sp.2.1 i hi⟩
      · obtain ⟨j, hj, rfl⟩ := hiso_t.2.1.2 y hyt
        exact ⟨addM (cardM s) j, addM_strict_mono_right hd_om (omegaM_isOrdinal.1 _ hn_om j hj) hn_om hj, hf_sp.2.2 j hj⟩
  have hf_iso : IsOrdIsoM f (addM (cardM s) (cardM t)) (s ∪ₘ t) := ⟨hadd_ord, hf_bij, hf_ord⟩
  have hst_fin : IsFiniteM (s ∪ₘ t) :=
    isFiniteM_iff_cardM_mem_omegaM.mpr (by
      have hceq : CardEqM (cardM (s ∪ₘ t)) (addM (cardM s) (cardM t)) :=
        cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨f, hf_bij⟩)
      have heq := (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal (addM_mem_omegaM hd_om hn_om))).mp hceq
      rw [heq]; exact addM_mem_omegaM hd_om hn_om)
  have hcard_eq : cardM (s ∪ₘ t) = addM (cardM s) (cardM t) :=
    (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal (addM_mem_omegaM hd_om hn_om))).mp
      (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨f, hf_bij⟩))
  have hoc_eq : ordCollapseM (s ∪ₘ t) = f := ordCollapseM_eq_of_isOrdIsoM hκ.1.1 hst_sub hf_iso
  exact ⟨hcard_eq, fun i hi => hoc_eq ▸ hf_sp.2.1 i hi, fun j hj => hoc_eq ▸ hf_sp.2.2 j hj⟩

/-- For any strictly increasing tuple `γ ∈ₘ incTuplesM (succOrdM m) A` (`A ⊆ₘ κ`),
`ranM γ ∈ₘ finSubM A`, `cardM (ranM γ) = succOrdM m`, and `ordCollapseM (ranM γ) = γ`! -/
lemma ordCollapseM_ranM_incTuple {κ A m γ : M} (hκ : IsInfCardinalM κ) (hA : A ⊆ₘ κ)
    (hm : m ∈ₘ omegaM M) (hγ : γ ∈ₘ incTuplesM (succOrdM m) A) :
    ranM γ ∈ₘ finSubM A ∧ cardM (ranM γ) = succOrdM m ∧ ordCollapseM (ranM γ) = γ := by
  obtain ⟨hγ_fn, hγ_inc⟩ := mem_incTuplesM.mp hγ
  have hsm_ord : IsOrdinalM (succOrdM m) := isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)
  have hγ_bij : IsBijM γ (succOrdM m) (ranM γ) := by
    refine ⟨⟨⟨fun p hp => ?_, fun i hi => ?_⟩, fun i hi j hj heq => ?_⟩, fun y hy => ?_⟩
    · rcases mem_prodM.mp (hγ_fn.1 p hp) with ⟨i, hi, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hp⟩⟩
    · obtain ⟨y, _, hiy, hu⟩ := hγ_fn.2 i hi
      exact ⟨y, mem_ranM.mpr ⟨i, hiy⟩, hiy, hu⟩
    · rcases ord_trichotomy (isOrdinalM_mem hsm_ord hi) (isOrdinalM_mem hsm_ord hj) with h | h | h
      · exact (mem_irreflM _ (heq ▸ hγ_inc i j hi hj h)).elim
      · exact h
      · exact (mem_irreflM _ (heq ▸ hγ_inc j i hj hi h)).elim
    · rcases mem_ranM.mp hy with ⟨i, hi⟩
      have hi_dom := (opairM_mem_prodM.mp (hγ_fn.1 _ hi)).1
      exact ⟨i, hi_dom, appM_eq_of_mem hγ_fn hi⟩
  have hγ_ord : ∀ i j : M, i ∈ₘ succOrdM m → j ∈ₘ succOrdM m → (i ∈ₘ j ↔ (γ ⬝ₘ i) ∈ₘ (γ ⬝ₘ j)) := fun i j hi hj => by
    refine ⟨hγ_inc i j hi hj, fun hlt => ?_⟩
    rcases ord_trichotomy (isOrdinalM_mem hsm_ord hi) (isOrdinalM_mem hsm_ord hj) with h | rfl | h
    · exact h
    · exact (mem_irreflM _ hlt).elim
    · exact (mem_asymmM hlt (hγ_inc j i hj hi h)).elim
  have hran_sub : ranM γ ⊆ₘ A := fun y hy => by
    rcases mem_ranM.mp hy with ⟨i, hi⟩; exact (opairM_mem_prodM.mp (hγ_fn.1 _ hi)).2
  have hcard : cardM (ranM γ) = succOrdM m :=
    (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal (mem_omegaM_succ hm))).mp
      (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨γ, hγ_bij⟩))
  have hfin : IsFiniteM (ranM γ) := isFiniteM_iff_cardM_mem_omegaM.mpr (hcard ▸ mem_omegaM_succ hm)
  exact ⟨mem_finSubM.mpr ⟨hran_sub, hfin⟩, hcard,
    ordCollapseM_eq_of_isOrdIsoM hκ.1.1 (subM_trans hran_sub hA) ⟨hsm_ord, hγ_bij, hγ_ord⟩⟩

/-- Every natural number in `ωₘ` is either `doubleM j` or `succOrdM (doubleM j)` for some `j ∈ₘ ωₘ`. -/
private lemma omegaM_even_or_odd {k : M} (hk : k ∈ₘ omegaM M) :
    ∃ j : M, j ∈ₘ omegaM M ∧ (k = doubleM j ∨ k = succOrdM (doubleM j)) := by
  have hP : Def1 M (fun k => ∃ j : M, j ∈ₘ omegaM M ∧ (k = doubleM j ∨ k = succOrdM (doubleM j))) := by
    have h2 : Def2 M (fun k j => j ∈ₘ omegaM M ∧ (doubleM j = k ∨ succOrdM (doubleM j) = k)) :=
      (Def2.of_def1_right (Def1.mem_const (omegaM M))).and
        (defFn1_doubleM.swap.or (DefFn1.comp defFn1_doubleM defFn1_succOrdM).swap)
    exact (Def1.ex_of_def2 h2).iff_of_equiv fun k =>
      exists_congr fun j => and_congr_right fun _ => or_congr eq_comm eq_comm
  exact omegaM_ind hP ⟨emptyM M, mem_omegaM_zero, Or.inl doubleM_zero.symm⟩ (fun n _ ih => by
    obtain ⟨j, hj, rfl | rfl⟩ := ih
    · exact ⟨j, hj, Or.inr rfl⟩
    · exact ⟨succOrdM j, mem_omegaM_succ hj, Or.inl (doubleM_succ hj).symm⟩) k hk

/-- Definability of `X ↦ finSubM X`. -/
private lemma defFn1_finSubM : DefFn1 M (finSubM (M := M)) := by
  have h3 : Def3 M (fun X S A => A ∈ₘ S ↔ A ⊆ₘ X ∧ cardM A ∈ₘ omegaM M) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def2_02 def2_subM.swap).and
        (Def3.of_def1_2 (Def1.comp_fn defFn1_cardM (Def1.mem_const (omegaM M)))))
  exact (Def2.all_of_def3 h3).iff_of_equiv fun X S => by
    constructor
    · intro h; apply extM; intro A; rw [mem_finSubM, isFiniteM_iff_cardM_mem_omegaM]; exact (h A).symm
    · intro heq A; rw [← heq, mem_finSubM, isFiniteM_iff_cardM_mem_omegaM]

/-- Membership formula `memFormula : x ∈ y`. -/
private def memFormula : L_ZFC.BoundedFormula Empty 2 := memF 0 1

omit hM in
private lemma realize_memFormula (x y : M) :
    memFormula.Realize Empty.elim ![x, y] ↔ x ∈ₘ y :=
  realize_memF (M := M) 0 1 ![x, y]

/-- Interleave `x_seq : succOrdM m → A_inf` and `γ : succOrdM m → A_inf` (with `x_seq(0) < γ(0) < x_seq(1) < ...`)
into `z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_inf` with `gProj m z = γ` and `xProj m z = x_seq`! -/
lemma exists_interleave_z {A_inf m γ x_seq : M} (hm : m ∈ₘ omegaM M)
    (hA_ord : ∀ a : M, a ∈ₘ A_inf → IsOrdinalM a)
    (hγ : γ ∈ₘ incTuplesM (succOrdM m) A_inf)
    (hx : IsFuncM x_seq (succOrdM m) A_inf)
    (hinter : ∀ j : M, j ∈ₘ succOrdM m →
      (x_seq ⬝ₘ j) ∈ₘ (γ ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (γ ⬝ₘ j') ∈ₘ (x_seq ⬝ₘ j)) :
    ∃ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_inf ∧
      gProj m z = γ ∧ xProj m z = x_seq ∧
      ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
        ∀ a : M, a ∈ₘ subImgM z I ↔ ∃ j : M, j ∈ₘ I ∧ (x_seq ⬝ₘ j) = a := by
  classical
  let zVal : M → M := fun k =>
    if h : ∃ j : M, j ∈ₘ succOrdM m ∧ doubleM j = k then x_seq ⬝ₘ Classical.choose h
    else if h2 : ∃ j : M, j ∈ₘ succOrdM m ∧ succOrdM (doubleM j) = k then γ ⬝ₘ Classical.choose h2
    else emptyM M
  have hzVal_def : DefFn1 M zVal := by
    have he1 : Def2 M (fun k j => j ∈ₘ succOrdM m ∧ doubleM j = k) :=
      (Def2.of_def1_right (Def1.mem_const (succOrdM m))).and defFn1_doubleM.swap
    have he2 : Def2 M (fun k j => j ∈ₘ succOrdM m ∧ succOrdM (doubleM j) = k) :=
      (Def2.of_def1_right (Def1.mem_const (succOrdM m))).and (DefFn1.comp defFn1_doubleM defFn1_succOrdM).swap
    have hc1 : Def1 M (fun k => ∃ j : M, j ∈ₘ succOrdM m ∧ doubleM j = k) := Def1.ex_of_def2 he1
    have hc2 : Def1 M (fun k => ∃ j : M, j ∈ₘ succOrdM m ∧ succOrdM (doubleM j) = k) := Def1.ex_of_def2 he2
    have hb1 : Def2 M (fun k y => ∃ j : M, (j ∈ₘ succOrdM m ∧ doubleM j = k) ∧ (x_seq ⬝ₘ j) = y) :=
      Def2.ex_of_def3 ((Def3.of_def2_02 he1).and (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM x_seq).swap))
    have hb2 : Def2 M (fun k y => (¬ ∃ j : M, j ∈ₘ succOrdM m ∧ doubleM j = k) ∧
        ∃ j : M, (j ∈ₘ succOrdM m ∧ succOrdM (doubleM j) = k) ∧ (γ ⬝ₘ j) = y) :=
      (Def2.of_def1_left hc1.not).and
        (Def2.ex_of_def3 ((Def3.of_def2_02 he2).and (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM γ).swap)))
    have hb3 : Def2 M (fun k y => (¬ ∃ j : M, j ∈ₘ succOrdM m ∧ doubleM j = k) ∧
        (¬ ∃ j : M, j ∈ₘ succOrdM m ∧ succOrdM (doubleM j) = k) ∧ y = emptyM M) :=
      (Def2.of_def1_left hc1.not).and ((Def2.of_def1_left hc2.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
    exact (hb1.or (hb2.or hb3)).iff_of_equiv fun k y => by
      dsimp only [zVal]
      by_cases h1 : ∃ j : M, j ∈ₘ succOrdM m ∧ doubleM j = k
      · simp only [h1, ↓reduceDIte, not_true_eq_false, false_and, or_false]
        constructor
        · rintro ⟨j, ⟨hj, hjk⟩, rfl⟩
          have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
          have hc_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) _ (Classical.choose_spec h1).1
          rw [doubleM_inj hj_om hc_om (hjk.trans (Classical.choose_spec h1).2.symm)]
        · rintro rfl; exact ⟨Classical.choose h1, Classical.choose_spec h1, rfl⟩
      · by_cases h2 : ∃ j : M, j ∈ₘ succOrdM m ∧ succOrdM (doubleM j) = k
        · simp only [h1, h2, ↓reduceDIte, not_false_eq_true, not_true_eq_false, true_and, false_and, or_false]
          constructor
          · rintro (⟨j, hj, _⟩ | ⟨j, ⟨hj, hjk⟩, rfl⟩)
            · exact (h1 ⟨j, hj⟩).elim
            · have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
              have hc_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) _ (Classical.choose_spec h2).1
              have hd_eq : doubleM j = doubleM (Classical.choose h2) :=
                succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM hj_om))
                  (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM hc_om))
                  (hjk.trans (Classical.choose_spec h2).2.symm)
              rw [doubleM_inj hj_om hc_om hd_eq]
          · rintro rfl; exact Or.inr ⟨Classical.choose h2, Classical.choose_spec h2, rfl⟩
        · simp only [h1, h2, ↓reduceDIte]
          constructor
          · rintro (⟨j, hj, _⟩ | ⟨_, j, hj, _⟩ | ⟨_, _, rfl⟩)
            · exact (h1 ⟨j, hj⟩).elim
            · exact (h2 ⟨j, hj⟩).elim
            · rfl
          · rintro rfl; exact Or.inr (Or.inr ⟨not_false, not_false, rfl⟩)
  have hzVal_even : ∀ j : M, j ∈ₘ succOrdM m → zVal (doubleM j) = (x_seq ⬝ₘ j) := fun j hj => by
    have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
    have h1 : ∃ j' : M, j' ∈ₘ succOrdM m ∧ doubleM j' = doubleM j := ⟨j, hj, rfl⟩
    dsimp only [zVal]; simp only [h1, ↓reduceDIte]
    have hc_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) _ (Classical.choose_spec h1).1
    rw [doubleM_inj hc_om hj_om (Classical.choose_spec h1).2]
  have hzVal_odd : ∀ j : M, j ∈ₘ succOrdM m → zVal (succOrdM (doubleM j)) = (γ ⬝ₘ j) := fun j hj => by
    have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
    have hnot : ¬ ∃ j' : M, j' ∈ₘ succOrdM m ∧ doubleM j' = succOrdM (doubleM j) := fun ⟨j', hj', heq⟩ =>
      doubleM_ne_succ_doubleM (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j' hj') hj_om heq
    have h2 : ∃ j' : M, j' ∈ₘ succOrdM m ∧ succOrdM (doubleM j') = succOrdM (doubleM j) := ⟨j, hj, rfl⟩
    dsimp only [zVal]; simp only [hnot, h2, ↓reduceDIte]
    have hc_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) _ (Classical.choose_spec h2).1
    have hd_eq : doubleM (Classical.choose h2) = doubleM j :=
      succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM hc_om))
        (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM hj_om)) (Classical.choose_spec h2).2
    rw [doubleM_inj hc_om hj_om hd_eq]
  have hk_decomp : ∀ k : M, k ∈ₘ doubleM (succOrdM m) →
      (∃ j : M, j ∈ₘ succOrdM m ∧ k = doubleM j) ∨ (∃ j : M, j ∈ₘ succOrdM m ∧ k = succOrdM (doubleM j)) := fun k hk => by
    have hk_om := omegaM_isOrdinal.1 _ (doubleM_mem_omegaM (mem_omegaM_succ hm)) k hk
    obtain ⟨j, hj_om, rfl | rfl⟩ := omegaM_even_or_odd hk_om
    · left; refine ⟨j, ?_, rfl⟩
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with h | h | h
      · exact h
      · rw [h] at hk; exact (mem_irreflM _ hk).elim
      · exact (mem_asymmM hk (doubleM_lt_doubleM_of_lt (mem_omegaM_succ hm) hj_om h)).elim
    · right; refine ⟨j, ?_, rfl⟩
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with h | h | h
      · exact h
      · rw [h] at hk; exact (mem_asymmM hk (mem_succOrdM.mpr (Or.inl rfl))).elim
      · have hlt := doubleM_lt_doubleM_of_lt (mem_omegaM_succ hm) hj_om h
        exact (mem_asymmM hk (mem_succOrdM.mpr (Or.inr hlt))).elim
  have hzVal_in : ∀ k : M, k ∈ₘ doubleM (succOrdM m) → zVal k ∈ₘ A_inf := fun k hk => by
    rcases hk_decomp k hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [hzVal_even j hj]; exact appM_mem hx hj
    · rw [hzVal_odd j hj]; exact appM_mem (mem_incTuplesM.mp hγ).1 hj
  let z := mkFuncM (doubleM (succOrdM m)) hzVal_def
  have hz_fn : IsFuncM z (doubleM (succOrdM m)) A_inf := isFuncM_mkFuncM hzVal_def hzVal_in
  have hz_even : ∀ j : M, j ∈ₘ succOrdM m → (z ⬝ₘ doubleM j) = (x_seq ⬝ₘ j) := fun j hj => by
    have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
    rw [appM_mkFuncM hzVal_def hzVal_in (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj), hzVal_even j hj]
  have hz_odd : ∀ j : M, j ∈ₘ succOrdM m → (z ⬝ₘ succOrdM (doubleM j)) = (γ ⬝ₘ j) := fun j hj => by
    have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
    rw [appM_mkFuncM hzVal_def hzVal_in (succ_doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj), hzVal_odd j hj]
  have hz_inc : z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_inf := by
    refine mem_incTuplesM.mpr ⟨hz_fn, fun k₁ k₂ hk₁ hk₂ hlt => ?_⟩
    have htrans : ∀ a b c : M, a ∈ₘ A_inf → b ∈ₘ A_inf → c ∈ₘ A_inf → a ∈ₘ b → b ∈ₘ c → a ∈ₘ c :=
      fun a b c _ _ hc hab hbc => (hA_ord c hc).1 b hbc a hab
    rcases hk_decomp k₁ hk₁ with ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
    rcases hk_decomp k₂ hk₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · rw [hz_even j₁ hj₁, hz_even j₂ hj₂]
      have hj12 : j₁ ∈ₘ j₂ := by
        have h1 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₁ hj₁
        have h2 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₂ hj₂
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h1) (isOrdinalM_mem omegaM_isOrdinal h2) with h | h | h
        · exact h
        · rw [h] at hlt; exact (mem_irreflM _ hlt).elim
        · exact (mem_asymmM hlt (doubleM_lt_doubleM_of_lt h2 h1 h)).elim
      exact htrans _ (γ ⬝ₘ j₁) _ (appM_mem hx hj₁) (appM_mem (mem_incTuplesM.mp hγ).1 hj₁) (appM_mem hx hj₂)
        (hinter j₁ hj₁).1 ((hinter j₂ hj₂).2 j₁ hj12)
    · rw [hz_even j₁ hj₁, hz_odd j₂ hj₂]
      have h1 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₁ hj₁
      have h2 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₂ hj₂
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h1) (isOrdinalM_mem omegaM_isOrdinal h2) with h | rfl | h
      · exact htrans _ (γ ⬝ₘ j₁) _ (appM_mem hx hj₁) (appM_mem (mem_incTuplesM.mp hγ).1 hj₁)
          (appM_mem (mem_incTuplesM.mp hγ).1 hj₂) (hinter j₁ hj₁).1 ((mem_incTuplesM.mp hγ).2 j₁ j₂ hj₁ hj₂ h)
      · exact (hinter j₁ hj₁).1
      · exfalso
        have h21 : succOrdM (doubleM j₂) ∈ₘ doubleM j₁ := succ_doubleM_lt_doubleM_of_lt h2 h1 h
        exact mem_asymmM hlt h21
    · rw [hz_odd j₁ hj₁, hz_even j₂ hj₂]
      have h1 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₁ hj₁
      have h2 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₂ hj₂
      have hj12 : j₁ ∈ₘ j₂ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h1) (isOrdinalM_mem omegaM_isOrdinal h2) with h | h | h
        · exact h
        · rw [h] at hlt; exact (mem_asymmM hlt (mem_succOrdM.mpr (Or.inl rfl))).elim
        · exact (mem_asymmM hlt (mem_succOrdM.mpr (Or.inr (doubleM_lt_doubleM_of_lt h2 h1 h)))).elim
      exact (hinter j₂ hj₂).2 j₁ hj12
    · rw [hz_odd j₁ hj₁, hz_odd j₂ hj₂]
      have h1 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₁ hj₁
      have h2 := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₂ hj₂
      have hj12 : j₁ ∈ₘ j₂ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h1) (isOrdinalM_mem omegaM_isOrdinal h2) with h | h | h
        · exact h
        · rw [h] at hlt; exact (mem_irreflM _ hlt).elim
        · exact (mem_asymmM hlt (mem_succOrdM.mpr (Or.inr (succ_doubleM_lt_doubleM_of_lt h2 h1 h)))).elim
      exact (mem_incTuplesM.mp hγ).2 j₁ j₂ hj₁ hj₂ hj12
  refine ⟨z, hz_inc, ?_, ?_, fun I hI a => ?_⟩
  · have hg := gProj_inc hm hz_inc
    exact isFuncM_ext (mem_incTuplesM.mp hg.1).1 (mem_incTuplesM.mp hγ).1 fun j hj => by
      rw [hg.2 j hj, hz_odd j hj]
  · have hx' := xProj_inc hm hz_inc
    exact isFuncM_ext (mem_incTuplesM.mp hx'.1).1 hx fun j hj => by
      rw [hx'.2 j hj, hz_even j hj]
  · dsimp only [subImgM]; rw [mem_imageM]
    constructor
    · rintro ⟨j, hjI, rfl⟩
      exact ⟨j, hjI, (hz_even j (mem_powersetM.mp hI j hjI)).symm⟩
    · rintro ⟨j, hjI, rfl⟩
      exact ⟨j, hjI, hz_even j (mem_powersetM.mp hI j hjI)⟩

/-! ### 2. Cardinality & Helper Lemmas for `prikry_denseBelow_goodReady` -/

/-- Any subset of a Levy condition is a Levy condition. -/
private lemma isLevyCond_of_sub {lam kap c₁ c₂ : M} (hsub : c₁ ⊆ₘ c₂) (hc₂ : IsLevyCond lam kap c₂) :
    IsLevyCond lam kap c₁ := by
  have hdom_sub : domM c₁ ⊆ₘ domM c₂ := fun a ha => by
    rcases mem_domM.mp ha with ⟨v, hv⟩; exact mem_domM.mpr ⟨v, hsub _ hv⟩
  have hfn₁ : IsFuncM c₁ (domM c₁) kap := by
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · rcases mem_prodM.mp (hc₂.1.1 p (hsub p hp)) with ⟨a, _, v, hv, rfl⟩
      exact opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨v, hp⟩, hv⟩
    · rcases mem_domM.mp ha with ⟨v, hv⟩
      have hv_cod := (opairM_mem_prodM.mp (hc₂.1.1 _ (hsub _ hv))).2
      exact ⟨v, hv_cod, hv, fun v' hv' =>
        (appM_eq_of_mem hc₂.1 (hsub _ hv')).symm.trans (appM_eq_of_mem hc₂.1 (hsub _ hv))⟩
  exact ⟨hfn₁, subM_trans hdom_sub hc₂.2.1,
    ⟨cardLeM_trans (cardLeM_of_subM hdom_sub) hc₂.2.2.1.1, fun heq =>
      hc₂.2.2.1.2 (cardLeM_antisymm hc₂.2.2.1.1
        (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) (cardLeM_of_subM hdom_sub)))⟩,
    fun α β hab => by
      have heq : (c₂ ⬝ₘ opairM α β) = (c₁ ⬝ₘ opairM α β) :=
        appM_eq_of_mem hc₂.1 (hsub _ (opairM_appM_mem hfn₁ hab))
      rw [← heq]; exact hc₂.2.2.2 α β (hdom_sub _ hab)⟩

/-- Union of two sets of cardinality `< κ` has cardinality `< κ` (for uncountable regular `κ`). -/
private lemma cardLtM_union {κ X Y : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hX : CardLtM X κ) (hY : CardLtM Y κ) : CardLtM (X ∪ₘ Y) κ := by
  have hX_lt : cardM X ∈ₘ κ := by rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hX
  have hY_lt : cardM Y ∈ₘ κ := by rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hY
  have hmax : ∃ μ : M, IsInfCardinalM μ ∧ μ ∈ₘ κ ∧ CardLeM X μ ∧ CardLeM Y μ := by
    have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
    let c := (cardM X ∪ₘ cardM Y) ∪ₘ omegaM M
    have hc_card : IsInfCardinalM c := by
      rcases ord_union_eq_max (cardM_isCardinal X).1 (cardM_isCardinal Y).1 with h1 | h1
      · rcases ord_union_eq_max (h1 ▸ (cardM_isCardinal X).1) omegaM_isOrdinal with h2 | h2
        · have hc_eq : c = cardM X := by dsimp only [c]; rw [h2, h1]
          rw [hc_eq]; refine ⟨cardM_isCardinal X, ?_⟩
          rcases ord_trichotomy omegaM_isOrdinal (cardM_isCardinal X).1 with h | h | h
          · exact (cardM_isCardinal X).1.1 _ h
          · rw [h]; exact subM_refl _
          · exfalso
            have h3 : (cardM X ∪ₘ omegaM M) = omegaM M := extM fun z => by
              rw [mem_unionM]; exact ⟨fun hz => hz.elim (omegaM_isOrdinal.1 _ h z) id, Or.inr⟩
            rw [h1] at h2
            exact mem_irreflM _ ((h2.symm.trans h3) ▸ h)
        · have hc_eq : c = omegaM M := by dsimp only [c]; rw [h2]
          rw [hc_eq]; exact hω_inf
      · rcases ord_union_eq_max (h1 ▸ (cardM_isCardinal Y).1) omegaM_isOrdinal with h2 | h2
        · have hc_eq : c = cardM Y := by dsimp only [c]; rw [h2, h1]
          rw [hc_eq]; refine ⟨cardM_isCardinal Y, ?_⟩
          rcases ord_trichotomy omegaM_isOrdinal (cardM_isCardinal Y).1 with h | h | h
          · exact (cardM_isCardinal Y).1.1 _ h
          · rw [h]; exact subM_refl _
          · exfalso
            have h3 : (cardM Y ∪ₘ omegaM M) = omegaM M := extM fun z => by
              rw [mem_unionM]; exact ⟨fun hz => hz.elim (omegaM_isOrdinal.1 _ h z) id, Or.inr⟩
            rw [h1] at h2
            exact mem_irreflM _ ((h2.symm.trans h3) ▸ h)
        · have hc_eq : c = omegaM M := by dsimp only [c]; rw [h2]
          rw [hc_eq]; exact hω_inf
    have hc_lt : c ∈ₘ κ := by
      rcases ord_union_eq_max (cardM_isCardinal X).1 (cardM_isCardinal Y).1 with h1 | h1
      · rcases ord_union_eq_max (h1 ▸ (cardM_isCardinal X).1) omegaM_isOrdinal with h2 | h2
        · dsimp only [c]; rw [h2, h1]; exact hX_lt
        · dsimp only [c]; rw [h2]; exact hωκ
      · rcases ord_union_eq_max (h1 ▸ (cardM_isCardinal Y).1) omegaM_isOrdinal with h2 | h2
        · dsimp only [c]; rw [h2, h1]; exact hY_lt
        · dsimp only [c]; rw [h2]; exact hωκ
    refine ⟨c, hc_card, hc_lt,
      cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)))
        (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hz)))),
      cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Y)))
        (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hz))))⟩
  obtain ⟨μ, hμ_inf, hμ_κ, hXμ, hYμ⟩ := hmax
  have hp_le : CardLeM (pairM X Y) μ := by
    have h0_mem : emptyM M ∈ₘ μ := hμ_inf.2 _ mem_omegaM_zero
    have h1_mem : succOrdM (emptyM M) ∈ₘ μ := hμ_inf.2 _ (mem_omegaM_succ mem_omegaM_zero)
    have h01_ne : emptyM M ≠ succOrdM (emptyM M) := fun h => notMem_emptyM _ (h ▸ mem_succOrdM.mpr (Or.inl rfl))
    by_cases hXY : X = Y
    · subst hXY
      have hfn : IsFuncM (singM (opairM X (emptyM M))) (pairM X X) μ := by
        refine ⟨fun p hp => ?_, fun a ha => ?_⟩
        · rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_pairM.mpr (Or.inl rfl), h0_mem⟩
        · have haX : a = X := (mem_pairM.mp ha).elim id id
          subst haX
          exact ⟨emptyM M, h0_mem, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩
      exact ⟨_, hfn, fun a ha b hb _ => ((mem_pairM.mp ha).elim id id).trans ((mem_pairM.mp hb).elim id id).symm⟩
    · let g := pairM (opairM X (emptyM M)) (opairM Y (succOrdM (emptyM M)))
      have hfn : IsFuncM g (pairM X Y) μ := by
        refine ⟨fun p hp => ?_, fun a ha => ?_⟩
        · rcases mem_pairM.mp hp with rfl | rfl
          · exact opairM_mem_prodM.mpr ⟨mem_pairM.mpr (Or.inl rfl), h0_mem⟩
          · exact opairM_mem_prodM.mpr ⟨mem_pairM.mpr (Or.inr rfl), h1_mem⟩
        · rcases mem_pairM.mp ha with rfl | rfl
          · refine ⟨emptyM M, h0_mem, mem_pairM.mpr (Or.inl rfl), fun y hy => ?_⟩
            rcases mem_pairM.mp hy with h | h
            · exact (opairM_inj h).2
            · exact (hXY (opairM_inj h).1).elim
          · refine ⟨succOrdM (emptyM M), h1_mem, mem_pairM.mpr (Or.inr rfl), fun y hy => ?_⟩
            rcases mem_pairM.mp hy with h | h
            · exact (hXY (opairM_inj h).1.symm).elim
            · exact (opairM_inj h).2
      refine ⟨g, hfn, fun a ha b hb heq => ?_⟩
      rcases mem_pairM.mp ha with rfl | rfl <;> rcases mem_pairM.mp hb with rfl | rfl
      · rfl
      · exfalso
        rw [appM_eq_of_mem hfn (mem_pairM.mpr (Or.inl rfl)),
            appM_eq_of_mem hfn (mem_pairM.mpr (Or.inr rfl))] at heq
        exact h01_ne heq
      · exfalso
        rw [appM_eq_of_mem hfn (mem_pairM.mpr (Or.inr rfl)),
            appM_eq_of_mem hfn (mem_pairM.mpr (Or.inl rfl))] at heq
        exact h01_ne heq.symm
      · rfl
  have hsu : X ∪ₘ Y = sUnionM (pairM X Y) := extM fun z => by
    rw [mem_unionM, mem_sUnionM]
    exact ⟨fun h => h.elim (fun hx => ⟨X, mem_pairM.mpr (Or.inl rfl), hx⟩) (fun hy => ⟨Y, mem_pairM.mpr (Or.inr rfl), hy⟩),
           fun ⟨S, hS, hzS⟩ => (mem_pairM.mp hS).elim (fun h => Or.inl (h ▸ hzS)) (fun h => Or.inr (h ▸ hzS))⟩
  have hle_μ : CardLeM (X ∪ₘ Y) μ := by
    rw [hsu]
    exact cardLeM_sUnion hμ_inf hp_le fun S hS => (mem_pairM.mp hS).elim (fun h => h ▸ hXμ) (fun h => h ▸ hYμ)
  have hμ_lt : CardLtM μ κ := cardLtM_of_mem_cardinal hκ hμ_κ
  exact ⟨cardLeM_trans hle_μ hμ_lt.1, fun heq =>
    hμ_lt.2 (cardLeM_antisymm hμ_lt.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) hle_μ))⟩

/-! ### 2b. Cone Subposet Helper -/

/-- Cone subposet below `u₀ ∈ₘ ℙ.P`: preserves cardinality bound and `θ`-closure! -/
private noncomputable def conePoset (ℙ : ForcingPoset M) {u₀ : M} (hu₀ : u₀ ∈ₘ ℙ.P) : ForcingPoset M :=
  let hP_def : Def1 M (fun u => ple ℙ u u₀) := Def1.of_def2_right u₀ (def2_ple ℙ)
  let P := sepM ℙ.P hP_def
  let le := ℙ.le ∩ₘ (P ×ₘ P)
  { P := P
    le := le
    one := u₀
    one_mem := (mem_sepM hP_def).mpr ⟨hu₀, ℙ.refl u₀ hu₀⟩
    le_sub := fun _ hp => (mem_interM.mp hp).2
    refl := fun u hu => mem_interM.mpr ⟨ℙ.refl u ((mem_sepM hP_def).mp hu).1, opairM_mem_prodM.mpr ⟨hu, hu⟩⟩
    trans := fun u v w huv hvw =>
      mem_interM.mpr ⟨ℙ.trans u v w (mem_interM.mp huv).1 (mem_interM.mp hvw).1,
        opairM_mem_prodM.mpr ⟨(opairM_mem_prodM.mp (mem_interM.mp huv).2).1, (opairM_mem_prodM.mp (mem_interM.mp hvw).2).2⟩⟩
    le_one := fun _ hu =>
      mem_interM.mpr ⟨((mem_sepM hP_def).mp hu).2,
        opairM_mem_prodM.mpr ⟨hu, (mem_sepM hP_def).mpr ⟨hu₀, ℙ.refl u₀ hu₀⟩⟩⟩ }

private lemma mem_conePoset_iff (ℙ : ForcingPoset M) {u₀ u : M} (hu₀ : u₀ ∈ₘ ℙ.P) :
    u ∈ₘ (conePoset ℙ hu₀).P ↔ u ∈ₘ ℙ.P ∧ ple ℙ u u₀ := by
  dsimp only [conePoset]; exact mem_sepM _

private lemma ple_conePoset_iff (ℙ : ForcingPoset M) {u₀ u' u : M} (hu₀ : u₀ ∈ₘ ℙ.P) :
    ple (conePoset ℙ hu₀) u' u ↔ ple ℙ u' u ∧ u' ∈ₘ (conePoset ℙ hu₀).P ∧ u ∈ₘ (conePoset ℙ hu₀).P := by
  dsimp only [ple, conePoset]
  rw [mem_interM, opairM_mem_prodM]

private lemma conePoset_small (ℙ : ForcingPoset M) {u₀ d_lam : M} (hu₀ : u₀ ∈ₘ ℙ.P)
    (hsmall : CardLtM ℙ.P d_lam) : CardLtM (conePoset ℙ hu₀).P d_lam := by
  have hsub : (conePoset ℙ hu₀).P ⊆ₘ ℙ.P := by dsimp only [conePoset]; exact sepM_sub _
  exact ⟨cardLeM_trans (cardLeM_of_subM hsub) hsmall.1, fun heq =>
    hsmall.2 (cardLeM_antisymm hsmall.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) (cardLeM_of_subM hsub)))⟩

private lemma conePoset_closed (ℙ : ForcingPoset M) {u₀ θ : M} (hu₀ : u₀ ∈ₘ ℙ.P)
    (hcl : IsKappaClosedM ℙ θ) : IsKappaClosedM (conePoset ℙ hu₀) θ := by
  refine ⟨hcl.1, fun γ f hγ_ord hγ_lt hf_fn hdesc => ?_⟩
  by_cases hγ0 : γ = emptyM M
  · subst hγ0
    exact ⟨u₀, (conePoset ℙ hu₀).one_mem, fun α hα => (notMem_emptyM α hα).elim⟩
  · have h0γ : emptyM M ∈ₘ γ := by
      rcases ord_trichotomy isOrdinalM_empty hγ_ord with h | h | h
      · exact h
      · exact (hγ0 h.symm).elim
      · exact (notMem_emptyM γ h).elim
    have hf_P : IsFuncM f γ ℙ.P := isFuncM_cod_mono hf_fn (by dsimp only [conePoset]; exact sepM_sub _)
    have hdesc_P : ∀ α β : M, α ∈ₘ γ → β ∈ₘ γ → α ∈ₘ β → ple ℙ (f ⬝ₘ β) (f ⬝ₘ α) := fun α β hα hβ hαβ =>
      (mem_interM.mp (hdesc α β hα hβ hαβ)).1
    obtain ⟨w, hw_P, hw_le⟩ := hcl.2 γ f hγ_ord hγ_lt hf_P hdesc_P
    have hf0_le : ple ℙ (f ⬝ₘ emptyM M) u₀ := by
      have h := appM_mem hf_fn h0γ; dsimp only [conePoset] at h; exact ((mem_sepM _).mp h).2
    have hw_cone : w ∈ₘ (conePoset ℙ hu₀).P := by
      dsimp only [conePoset]; exact (mem_sepM _).mpr ⟨hw_P, ℙ.trans w (f ⬝ₘ emptyM M) u₀ (hw_le _ h0γ) hf0_le⟩
    exact ⟨w, hw_cone, fun α hα => mem_interM.mpr ⟨hw_le α hα, opairM_mem_prodM.mpr ⟨hw_cone, appM_mem hf_fn hα⟩⟩⟩

/-- Build stabilized ground-model `r_init` and `b_init` on `B_q ∈ₘ U` from `qTail` satisfying
`koepke_qTail_stabilize`. -/
private lemma build_rInit_bInit {κ U B_q d_lam : M} {qTail : M → M}
    (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U)
    (hBq_U : B_q ∈ₘ U) (hqTail_def : DefFn1 M qTail)
    (hqTail_cond : ∀ k γ : M, k ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM k) B_q →
      IsTailCond κ d_lam (succOrdM k) γ (qTail γ))
    (hBq_stab : ∀ k : M, k ∈ₘ omegaM M →
      ∀ γ₁ γ₂ : M, γ₁ ∈ₘ incTuplesM (succOrdM k) B_q → γ₂ ∈ₘ incTuplesM (succOrdM k) B_q →
        (∀ j : M, j ∈ₘ k → (γ₁ ⬝ₘ j) = (γ₂ ⬝ₘ j)) → ((qTail γ₁) ⬝ₘ k) = ((qTail γ₂) ⬝ₘ k)) :
    ∃ r_init b_init : M,
      (∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) B_q →
        ((r_init ⬝ₘ j) ⬝ₘ restrictM γx j) = (qTail γx ⬝ₘ j) ∧
        ((b_init ⬝ₘ j) ⬝ₘ γx) = (qTail γx ⬝ₘ j)) ∧
      (∀ j γx γj : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) B_q →
        γj ∈ₘ B_q → (γx ⬝ₘ j) ∈ₘ γj →
        IsLevyCond (lamTail d_lam γx j) γj ((b_init ⬝ₘ j) ⬝ₘ γx) ∧
        restrictM ((b_init ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_init ⬝ₘ j) ⬝ₘ restrictM γx j)) := by
  classical
  have hBq_cof : ∀ α : M, α ∈ₘ κ → ∃ y : M, y ∈ₘ B_q ∧ α ∈ₘ y := fun α hα => by
    obtain ⟨y, hy⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 hBq_U (tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hα)))
    obtain ⟨hyB, hyt⟩ := mem_interM.mp hy
    have hnot := (mem_sdiffM.mp hyt).2
    refine ⟨y, hyB, ?_⟩
    rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hα) (isOrdinalM_mem hκ.1.1 (hU.1.1 B_q hBq_U y hyB)) with h | h | h
    · exact h
    · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
    · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
  have hgt_def : ∀ j γp : M, Def1 M (fun y => y ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ y) := fun j γp =>
    (Def1.mem_const B_q).and (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const j)).imp
      ((def_let1 (DefFn2.fix_left defFn2_appM γp) 1 (Definable.reindex (g := ![2, 0]) Def2.mem)).iff_of_equiv fun xs => by
        simp [Fin.snoc])))
  let nextOf : M → M → M := fun j γp =>
    if h : ∃ y : M, y ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ y then
      Classical.choose (ord_least (hgt_def j γp)
        (let ⟨y, hyB, hygt⟩ := h; ⟨y, isOrdinalM_mem hκ.1.1 (hU.1.1 B_q hBq_U y hyB), hyB, hygt⟩))
    else emptyM M
  have hnextOf_spec : ∀ j γp : M, j ∈ₘ omegaM M → γp ∈ₘ incTuplesM j B_q →
      nextOf j γp ∈ₘ B_q ∧ (∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ nextOf j γp) := fun j γp hj hγp => by
    have hex : ∃ y : M, y ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ y := by
      rcases omegaM_eq_zero_or_succ hj with rfl | ⟨j', hj', rfl⟩
      · obtain ⟨y, hy⟩ := nonempty_of_mem_U hU.1 hBq_U
        exact ⟨y, hy, fun i hi => (notMem_emptyM i hi).elim⟩
      · have htop : (γp ⬝ₘ j') ∈ₘ κ := hU.1.1 B_q hBq_U _ (appM_mem (mem_incTuplesM.mp hγp).1 (mem_succOrdM.mpr (Or.inl rfl)))
        obtain ⟨y, hyB, hygt⟩ := hBq_cof _ htop
        refine ⟨y, hyB, fun i hi => ?_⟩
        rcases mem_succOrdM.mp hi with rfl | hlt
        · exact hygt
        · exact (isOrdinalM_mem hκ.1.1 (hU.1.1 B_q hBq_U y hyB)).1 _ hygt _
            ((mem_incTuplesM.mp hγp).2 i j' hi (mem_succOrdM.mpr (Or.inl rfl)) hlt)
    dsimp only [nextOf]; simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec (ord_least (hgt_def j γp)
      (let ⟨y, hyB, hygt⟩ := hex; ⟨y, isOrdinalM_mem hκ.1.1 (hU.1.1 B_q hBq_U y hyB), hyB, hygt⟩))).2.1
  have hnextOf_char : ∀ j γp y : M, y = nextOf j γp ↔
      (((y ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ y) ∧
        ∀ z : M, z ∈ₘ y → ¬ (z ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ z)) ∨
        (¬ ∃ w : M, w ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ w) ∧ y = emptyM M) := fun j γp y => by
    dsimp only [nextOf]
    by_cases h : ∃ w : M, w ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ w
    · simp only [h, ↓reduceDIte, not_true_eq_false, false_and, or_false]
      have hsp := Classical.choose_spec (ord_least (hgt_def j γp)
        (let ⟨w, hwB, hwgt⟩ := h; ⟨w, isOrdinalM_mem hκ.1.1 (hU.1.1 B_q hBq_U w hwB), hwB, hwgt⟩))
      constructor
      · rintro rfl; exact ⟨hsp.2.1, hsp.2.2⟩
      · rintro ⟨hy, hymin⟩
        rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (hU.1.1 B_q hBq_U y hy.1)) hsp.1 with hlt | heq | hgt'
        · exact (hsp.2.2 y hlt hy).elim
        · exact heq
        · exact (hymin _ hgt' hsp.2.1).elim
    · simp only [h, ↓reduceDIte, not_false_eq_true, true_and]
      exact ⟨Or.inr, fun h1 => h1.elim (fun h2 => (h ⟨y, h2.1⟩).elim) id⟩
  have hgt3 : Def3 M (fun j γp y => y ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ y) := by
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 → (xs 1 ⬝ₘ xs 3) ∈ₘ xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
        ((def_let2 defFn2_appM 1 3 (Definable.reindex (g := ![4, 2]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    exact (Def3.of_def1_2 (Def1.mem_const B_q)).and
      ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  have hmin3 : Def3 M (fun j γp y => (y ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ y) ∧
      ∀ z : M, z ∈ₘ y → ¬ (z ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ z)) := by
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 → ¬ (xs 3 ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ xs 0 → (xs 1 ⬝ₘ i) ∈ₘ xs 3)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 3]) hgt3)).not
    exact hgt3.and ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  have hnx3 : Def3 M (fun j γp y => y = nextOf j γp) := by
    have hex : Def3 M (fun j γp _ => ∃ w : M, w ∈ₘ B_q ∧ ∀ i : M, i ∈ₘ j → (γp ⬝ₘ i) ∈ₘ w) :=
      (Definable.ex (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) hgt3)).iff_of_equiv fun _ => Iff.rfl
    exact (hmin3.or (hex.not.and (Def3.of_def1_2 (Def1.eq_const (emptyM M))))).iff_of_equiv fun j γp y =>
      (hnextOf_char j γp y).symm
  have hfn_j : ∀ j : M, DefFn1 M (fun γp => (qTail (snocSeqM j γp (nextOf j γp)) ⬝ₘ j)) := fun j => by
    have hnx_j : DefFn1 M (nextOf j) :=
      (def_letC j (Definable.reindex (g := ![2, 0, 1]) hnx3)).iff_of_equiv fun xs => by simp [Fin.snoc, eq_comm]
    exact (def_let1 hnx_j 0
      (def_let2 (defFn3_snocSeqM j) 0 2
        (def_let1 hqTail_def 3
          (def_let1 (DefFn2.fix_right defFn2_appM j) 4 (Definable.reindex (g := ![5, 1]) Def2.eq))))).iff_of_equiv fun xs => by
      simp [Fin.snoc]
  let rInitJ : M → M := fun j => mkFuncM (incTuplesM j B_q) (hfn_j j)
  have hrInitJ_def : DefFn1 M rInitJ := by
    have h5 : Definable M (fun xs : Fin 5 → M =>
        xs 3 ∈ₘ incTuplesM (xs 0) B_q ∧ xs 4 = nextOf (xs 0) (xs 3) ∧
        opairM (xs 3) (qTail (snocSeqM (xs 0) (xs 3) (xs 4)) ⬝ₘ xs 0) = xs 2) :=
      ((def_letC B_q (def_let2 defFn2_incTuplesM 0 5 (Definable.reindex (g := ![3, 6]) Def2.mem))).iff_of_equiv fun xs => by
        simp [Fin.snoc]; rfl).and
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 4]) hnx3)).and
        ((def_let2 defFn2_opairM 0 4
          (def_let2 defFn2_insertM 5 3
            (def_let1 hqTail_def 6
              (def_let2 defFn2_appM 7 0
                (def_let2 defFn2_opairM 3 8 (Definable.reindex (g := ![9, 2]) Def2.eq)))))).iff_of_equiv fun xs => by
          simp [Fin.snoc, snocSeqM]; rfl))
    have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ γp y : M, γp ∈ₘ incTuplesM j B_q ∧ y = nextOf j γp ∧
        opairM γp (qTail (snocSeqM j γp y) ⬝ₘ j) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex (Definable.ex h5)).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [rInitJ]; rw [mem_mkFuncM]
        refine Iff.trans ?_ (h p).symm
        exact exists_congr fun γp =>
          ⟨fun ⟨hgp, hp⟩ => ⟨nextOf j γp, hgp, rfl, hp⟩, fun ⟨_, hgp, rfl, hp⟩ => ⟨hgp, hp⟩⟩
      · intro heq p; rw [← heq]; dsimp only [rInitJ]; rw [mem_mkFuncM]
        exact exists_congr fun γp =>
          ⟨fun ⟨hgp, hp⟩ => ⟨nextOf j γp, hgp, rfl, hp⟩, fun ⟨_, hgp, rfl, hp⟩ => ⟨hgp, hp⟩⟩
  let r_init := mkFuncM (omegaM M) hrInitJ_def
  have hr_init_app : ∀ j : M, j ∈ₘ omegaM M → (r_init ⬝ₘ j) = rInitJ j := fun j hj =>
    appM_mkFuncM (Y := ranM r_init) hrInitJ_def (fun i hi => mem_ranM.mpr ⟨i, (mem_mkFuncM hrInitJ_def).mpr ⟨i, hi, rfl⟩⟩) hj
  have hrInit_eval : ∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) B_q →
      (rInitJ j ⬝ₘ restrictM γx j) = (qTail γx ⬝ₘ j) := fun j γx hj hγx => by
    have hγp : restrictM γx j ∈ₘ incTuplesM j B_q := by
      have hj_sub : j ⊆ₘ succOrdM j := fun z hz => mem_succOrdM.mpr (Or.inr hz)
      refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγx).1 hj_sub, fun i₁ i₂ h₁ h₂ hlt => ?_⟩
      rw [appM_restrict (mem_incTuplesM.mp hγx).1 hj_sub h₁, appM_restrict (mem_incTuplesM.mp hγx).1 hj_sub h₂]
      exact (mem_incTuplesM.mp hγx).2 i₁ i₂ (hj_sub i₁ h₁) (hj_sub i₂ h₂) hlt
    have hmem : ∀ γp : M, γp ∈ₘ incTuplesM j B_q →
        (qTail (snocSeqM j γp (nextOf j γp)) ⬝ₘ j) ∈ₘ ranM (rInitJ j) := fun γp hgp =>
      mem_ranM.mpr ⟨γp, (mem_mkFuncM (hfn_j j)).mpr ⟨γp, hgp, rfl⟩⟩
    rw [appM_mkFuncM (Y := ranM (rInitJ j)) (hfn_j j) hmem hγp]
    have hnx := hnextOf_spec j (restrictM γx j) hj hγp
    have hsn_inc : snocSeqM j (restrictM γx j) (nextOf j (restrictM γx j)) ∈ₘ incTuplesM (succOrdM j) B_q :=
      mem_incTuplesM.mpr (snocSeqM_strictInc hj (mem_incTuplesM.mp hγp) hnx.1 hnx.2)
    refine hBq_stab j hj _ γx hsn_inc hγx fun i hi => ?_
    rw [appM_snocSeqM_lt hj (mem_incTuplesM.mp hγp).1 hnx.1 hi,
        appM_restrict (mem_incTuplesM.mp hγx).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hi]
  let bInitJ : M → M := fun j =>
    mkFuncM (incTuplesM (succOrdM j) B_q)
      (DefFn1.comp (DefFn2.fix_right defFn2_restrictM j) (DefFn2.fix_left defFn2_appM (rInitJ j)))
  have hbInitJ_def : DefFn1 M bInitJ := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ incTuplesM (succOrdM (xs 0)) B_q ∧ opairM (xs 3) (rInitJ (xs 0) ⬝ₘ restrictM (xs 3) (xs 0)) = xs 2) :=
      ((def_let1 defFn1_succOrdM 0 (def_letC B_q (def_let2 defFn2_incTuplesM 4 5
          (Definable.reindex (g := ![3, 6]) Def2.mem)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
        ((def_let1 hrInitJ_def 0 (def_let2 defFn2_restrictM 3 0 (def_let2 defFn2_appM 4 5
          (def_let2 defFn2_opairM 3 6 (Definable.reindex (g := ![7, 2]) Def2.eq))))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ γx : M, γx ∈ₘ incTuplesM (succOrdM j) B_q ∧
        opairM γx (rInitJ j ⬝ₘ restrictM γx j) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [bInitJ]; rw [mem_mkFuncM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [bInitJ]; exact mem_mkFuncM _
  let b_init := mkFuncM (omegaM M) hbInitJ_def
  have hb_init_app : ∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) B_q →
      ((b_init ⬝ₘ j) ⬝ₘ γx) = ((r_init ⬝ₘ j) ⬝ₘ restrictM γx j) := fun j γx hj hγx => by
    have h1 : (b_init ⬝ₘ j) = bInitJ j :=
      appM_mkFuncM (Y := ranM b_init) hbInitJ_def (fun i hi => mem_ranM.mpr ⟨i, (mem_mkFuncM hbInitJ_def).mpr ⟨i, hi, rfl⟩⟩) hj
    rw [h1, hr_init_app j hj]
    exact appM_mkFuncM (Y := ranM (bInitJ j)) _ (fun g hg => mem_ranM.mpr ⟨g, (mem_mkFuncM _).mpr ⟨g, hg, rfl⟩⟩) hγx
  refine ⟨r_init, b_init, fun j γx hj hγx => ?_, fun j γx γj hj hγx hγj hlt => ?_⟩
  · rw [hb_init_app j γx hj hγx, hr_init_app j hj, hrInit_eval j γx hj hγx]; exact ⟨rfl, rfl⟩
  · rw [hb_init_app j γx hj hγx, hr_init_app j hj, hrInit_eval j γx hj hγx]
    have hc_x := (hqTail_cond j γx hj hγx).2 j (mem_succOrdM.mpr (Or.inl rfl))
    have hγp : restrictM γx j ∈ₘ incTuplesM j B_q := by
      have hj_sub : j ⊆ₘ succOrdM j := fun z hz => mem_succOrdM.mpr (Or.inr hz)
      refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγx).1 hj_sub, fun i₁ i₂ h₁ h₂ h12 => ?_⟩
      rw [appM_restrict (mem_incTuplesM.mp hγx).1 hj_sub h₁, appM_restrict (mem_incTuplesM.mp hγx).1 hj_sub h₂]
      exact (mem_incTuplesM.mp hγx).2 i₁ i₂ (hj_sub i₁ h₁) (hj_sub i₂ h₂) h12
    have hγj_sn : snocSeqM j (restrictM γx j) γj ∈ₘ incTuplesM (succOrdM j) B_q :=
      mem_incTuplesM.mpr (snocSeqM_strictInc hj (mem_incTuplesM.mp hγp) hγj fun i hi => by
        rw [appM_restrict (mem_incTuplesM.mp hγx).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hi]
        exact (isOrdinalM_mem hκ.1.1 (hU.1.1 B_q hBq_U γj hγj)).1 _ hlt _
          ((mem_incTuplesM.mp hγx).2 i j (mem_succOrdM.mpr (Or.inr hi)) (mem_succOrdM.mpr (Or.inl rfl)) hi))
    have hq_same : (qTail γx ⬝ₘ j) = (qTail (snocSeqM j (restrictM γx j) γj) ⬝ₘ j) :=
      hBq_stab j hj γx _ hγx hγj_sn fun i hi => by
        rw [appM_snocSeqM_lt hj (mem_incTuplesM.mp hγp).1 hγj hi,
            appM_restrict (mem_incTuplesM.mp hγx).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hi]
    have hc_γj := (hqTail_cond j _ hj hγj_sn).2 j (mem_succOrdM.mpr (Or.inl rfl))
    have hlam_eq : lamTail d_lam (snocSeqM j (restrictM γx j) γj) j = lamTail d_lam γx j :=
      lamTail_eq_of_agree hj fun i hi => by
        rw [appM_snocSeqM_lt hj (mem_incTuplesM.mp hγp).1 hγj hi,
            appM_restrict (mem_incTuplesM.mp hγx).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hi]
    rw [appM_snocSeqM_last hj (mem_incTuplesM.mp hγp).1 hγj, hlam_eq] at hc_γj
    refine ⟨hq_same ▸ hc_γj, extM fun p => ?_⟩
    rw [mem_restrictM]
    refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
    rcases mem_prodM.mp (hc_x.1.1 p hp) with ⟨a, ha_dom, val, _, rfl⟩
    exact ⟨a, hc_x.2.1 a ha_dom, val, rfl⟩

/-! ### 3. Main Density Theorem `prikry_denseBelow_goodReady` -/

/-- **Main Prikry-Stage Ground Witness Density Theorem**:
given `p₁ ∈ₘ ℙ₁.P` forcing `koepkeGoodF φ_dec`, every `q ∈ₘ ℙ₁.P` with `ple ℙ₁ q p₁`
admits a pure extension `q' ≤ q` satisfying `GoodReadyM q'`! -/
theorem prikry_denseBelow_goodReady [Countable M] {κ U : M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    {τ_κ τ_q0 τ_P₂_P : M} {τ_ps : Fin k → M}
    (hτ_κ : IsPName (prikryPoset hκ hωκ hU) τ_κ)
    (hτ_q0 : IsPName (prikryPoset hκ hωκ hU) τ_q0)
    (hτ_P₂_P : IsPName (prikryPoset hκ hωκ hU) τ_P₂_P)
    (hτ_ps : ∀ i : Fin k, IsPName (prikryPoset hκ hωκ hU) (τ_ps i))
    {p₁ q : M}
    (hp₁ : Forces (prikryPoset hκ hωκ hU) p₁ (koepkeGoodF φ_dec)
      (Fin.append ![Gdot (prikryPoset hκ hωκ hU), τ_κ, τ_q0, τ_P₂_P,
                    checkM (prikryPoset hκ hωκ hU) (omegaM M),
                    checkM (prikryPoset hκ hωκ hU) (succCardM (omegaM M)),
                    checkM (prikryPoset hκ hωκ hU) (succCardFnM κ),
                    checkM (prikryPoset hκ hωκ hU) (natToM M 2)] τ_ps))
    (hq_le : ple (prikryPoset hκ hωκ hU) q p₁) :
    ∃ q' : M, ple (prikryPoset hκ hωκ hU) q' q ∧
      GoodReadyM hκ hωκ hU φ_dec τ_q0 τ_P₂_P τ_ps q' := by
  classical
  let ℙ₁ := prikryPoset hκ hωκ hU
  have hκ_inacc : IsStronglyInaccessibleM κ := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  have hq_P : q ∈ₘ ℙ₁.P := ple_mem_left ℙ₁ hq_le
  obtain ⟨s, A, rfl, hs, hA_U, hA_sub, hall_sA⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hq_P
  let d := cardM s
  have hd_om : d ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  let d_lam := baseLam s
  have hd_lam := baseLam_spec hκ hs
  let ℙ_base := levyBasePoset hκ hs
  have hP_small : CardLtM ℙ_base.P d_lam := levyBasePoset_small hκ hs
  have hP_closed : IsKappaClosedM ℙ_base (succCardM (omegaM M)) := levyBasePoset_closed hκ hs
  -- Step 1: Build combined ambient space `Xfn t` and `ℙ₁`-name `τfn t` for `t ∈ₘ finSubM A`!
  let topOf : M → M := fun t => sUnionM (s ∪ₘ t)
  let colBd : M → M := fun t => powersetM ((topOf t ×ₘ topOf t) ×ₘ topOf t)
  let Xq : M → M := fun t => addM d (cardM t) ×ₘ colBd t
  let XD : M → M := fun t => (finSubM (topOf t) ×ₘ funsM (addM d (cardM t)) (colBd t)) ×ₘ natToM M 2
  let Xfn : M → M := fun t => (singM (emptyM M) ×ₘ Xq t) ∪ₘ (singM (succOrdM (emptyM M)) ×ₘ XD t)
  have htop_def : DefFn1 M topOf := DefFn1.comp (DefFn2.fix_left defFn2_unionM s) defFn1_sUnionM
  have hcolBd_def : DefFn1 M colBd :=
    (def_let1 htop_def 0
      (def_let2 defFn2_prodM 2 2
        (def_let2 defFn2_prodM 3 2
          (def_let1 defFn1_powersetM 4 (Definable.reindex (g := ![5, 1]) Def2.eq))))).iff_of_equiv fun xs => by
      simp [Fin.snoc, colBd]
  have hXq_def : DefFn1 M Xq :=
    (def_let1 (DefFn1.comp defFn1_cardM (DefFn2.fix_left defFn2_addM d)) 0
      (def_let1 hcolBd_def 0
        (def_let2 defFn2_prodM 2 3 (Definable.reindex (g := ![4, 1]) Def2.eq)))).iff_of_equiv fun xs => by
      simp [Fin.snoc, Xq]
  have hXD_def : DefFn1 M XD :=
    (def_let1 (DefFn1.comp htop_def defFn1_finSubM) 0
      (def_let1 (DefFn1.comp defFn1_cardM (DefFn2.fix_left defFn2_addM d)) 0
        (def_let1 hcolBd_def 0
          (def_let2 defFn2_funsM 3 4
            (def_let2 defFn2_prodM 2 5
              (def_letC (natToM M 2)
                (def_let2 defFn2_prodM 6 7 (Definable.reindex (g := ![8, 1]) Def2.eq)))))))).iff_of_equiv fun xs => by
      simp [Fin.snoc, XD]
  have hX_def : DefFn1 M Xfn :=
    (def_letC (singM (emptyM M))
      (def_let1 hXq_def 0
        (def_let2 defFn2_prodM 2 3
          (def_letC (singM (succOrdM (emptyM M)))
            (def_let1 hXD_def 0
              (def_let2 defFn2_prodM 5 6
                (def_let2 defFn2_unionM 4 7 (Definable.reindex (g := ![8, 1]) Def2.eq)))))))).iff_of_equiv fun xs => by
      simp [Fin.snoc, Xfn]
  have hX_lt : ∀ t : M, t ∈ₘ finSubM A → CardLtM (Xfn t) κ := fun t ht => by
    have ht_inacc : t ∈ₘ finSubM (inaccGtM κ) :=
      mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 hA_sub, (mem_finSubM.mp ht).2⟩
    have hst_inacc : (s ∪ₘ t) ∈ₘ finSubM (inaccGtM κ) := by
      have hsub : (s ∪ₘ t) ⊆ₘ inaccGtM κ := fun x hx =>
        (mem_unionM.mp hx).elim ((mem_finSubM.mp hs).1 x) ((mem_finSubM.mp ht_inacc).1 x)
      have hcard := (ordCollapseM_union_lt hκ hs ht_inacc (fun x y hx hy => hall_sA x y hx ((mem_finSubM.mp ht).1 y hy))).1
      exact mem_finSubM.mpr ⟨hsub, isFiniteM_iff_cardM_mem_omegaM.mpr
        (hcard ▸ addM_mem_omegaM hd_om (isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht).2))⟩
    have htop_κ : topOf t ∈ₘ κ := (sUnionM_finSub_inacc hκ hst_inacc).1
    have htop_lt : CardLtM (topOf t) κ := cardLtM_of_mem_cardinal hκ htop_κ
    have hcol_lt : CardLtM (colBd t) κ :=
      cardLtM_powerset_inacc hκ_inacc (cardLtM_prod hκ hωκ (cardLtM_prod hκ hωκ htop_lt htop_lt) htop_lt)
    have hN_om : addM d (cardM t) ∈ₘ omegaM M :=
      addM_mem_omegaM hd_om (isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht).2)
    have hN_lt : CardLtM (addM d (cardM t)) κ := cardLtM_of_mem_cardinal hκ (hκ.1.1.1 _ hωκ _ hN_om)
    have hXq_lt : CardLtM (Xq t) κ := cardLtM_prod hκ hωκ hN_lt hcol_lt
    have hfin_lt : CardLtM (finSubM (topOf t)) κ := by
      have hps_lt := cardLtM_powerset_inacc hκ_inacc htop_lt
      have hsub : finSubM (topOf t) ⊆ₘ powersetM (topOf t) := fun z hz => mem_powersetM.mpr (mem_finSubM.mp hz).1
      exact ⟨cardLeM_trans (cardLeM_of_subM hsub) hps_lt.1, fun heq =>
        hps_lt.2 (cardLeM_antisymm hps_lt.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) (cardLeM_of_subM hsub)))⟩
    have hfuns_lt : CardLtM (funsM (addM d (cardM t)) (colBd t)) κ := by
      have hps_lt := cardLtM_powerset_inacc hκ_inacc (cardLtM_prod hκ hωκ hN_lt hcol_lt)
      have hsub : funsM (addM d (cardM t)) (colBd t) ⊆ₘ powersetM (addM d (cardM t) ×ₘ colBd t) :=
        fun f hf => mem_powersetM.mpr (mem_funsM.mp hf).1
      exact ⟨cardLeM_trans (cardLeM_of_subM hsub) hps_lt.1, fun heq =>
        hps_lt.2 (cardLeM_antisymm hps_lt.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) (cardLeM_of_subM hsub)))⟩
    have h2_lt : CardLtM (natToM M 2) κ := cardLtM_of_mem_cardinal hκ (hκ.1.1.1 _ hωκ _ (natToM_mem_omegaM 2))
    have hXD_lt : CardLtM (XD t) κ := cardLtM_prod hκ hωκ (cardLtM_prod hκ hωκ hfin_lt hfuns_lt) h2_lt
    have hsing_lt : ∀ x : M, CardLtM (singM x) κ := fun x => by
      have h1_lt : CardLtM (succOrdM (emptyM M)) κ :=
        cardLtM_of_mem_cardinal hκ (hκ.1.1.1 _ hωκ _ (mem_omegaM_succ mem_omegaM_zero))
      have heq : CardEqM (singM x) (succOrdM (emptyM M)) := by
        have hfn : IsFuncM (singM (opairM x (emptyM M))) (singM x) (succOrdM (emptyM M)) := by
          refine ⟨fun p hp => ?_, fun a ha => ?_⟩
          · rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, mem_succOrdM.mpr (Or.inl rfl)⟩
          · rw [mem_singM.mp ha]
            exact ⟨emptyM M, mem_succOrdM.mpr (Or.inl rfl), mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩
        refine ⟨_, ⟨hfn, fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩, fun y hy => ?_⟩
        rcases mem_succOrdM.mp hy with rfl | h0
        · exact ⟨x, mem_singM.mpr rfl, appM_eq_of_mem hfn (mem_singM.mpr rfl)⟩
        · exact (notMem_emptyM y h0).elim
      exact ⟨cardLeM_trans (cardLeM_of_cardEqM heq) h1_lt.1, fun h => h1_lt.2 (cardEqM_trans (cardEqM_symm heq) h)⟩
    exact cardLtM_union hκ hωκ (cardLtM_prod hκ hωκ (hsing_lt _) hXq_lt) (cardLtM_prod hκ hωκ (hsing_lt _) hXD_lt)
  -- Build `τfn t` for each `t`!
  have hfor_mem_q0 : Def2 M (fun r x => Forces ℙ₁ r memFormula ![checkM ℙ₁ x, τ_q0]) := by
    have h0 := definable_forces ℙ₁ memFormula
    have h3 : Definable M (fun ys : Fin 4 → M => Forces ℙ₁ (ys 0) memFormula ![ys 2, ys 3]) :=
      Definable.iff_of_equiv (fun ys => by
        have hvec : (fun i : Fin 2 => ys ((![0, 2, 3] : Fin 3 → Fin 4) i.succ)) = ![ys 2, ys 3] := by
          funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
        simp only [Function.comp_apply, Matrix.cons_val_zero, hvec])
        (Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) h0)
    exact (def_let1 (defFn1_checkM ℙ₁) 1 (def_letC τ_q0 h3)).iff_of_equiv fun xs => by simp [Fin.snoc]
  have hfor_dec := def_forces_decMem ℙ₁ φ_dec τ_q0 τ_P₂_P τ_ps
  let tauPred : M → M → Prop := fun t z =>
    let a := fstM z; let r := sndM z
    (fstM a = emptyM M ∧ Forces ℙ₁ r memFormula ![checkM ℙ₁ (sndM a), τ_q0]) ∨
    (fstM a = succOrdM (emptyM M) ∧
      Forces ℙ₁ r (decMemF φ_dec)
        (Fin.append ![checkM ℙ₁ (fstM (fstM (sndM a))), checkM ℙ₁ (sndM (fstM (sndM a))),
                      checkM ℙ₁ (sndM (sndM a)), τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M),
                      checkM ℙ₁ (addM d (cardM t))] τ_ps))
  have htauPred_def : Def2 M tauPred := by
    have hb1 : Def2 M (fun _ z => fstM (fstM z) = emptyM M ∧ Forces ℙ₁ (sndM z) memFormula ![checkM ℙ₁ (sndM (fstM z)), τ_q0]) :=
      (Def2.of_def1_right (Def1.comp_fn (DefFn1.comp defFn1_fstM defFn1_fstM) (Def1.eq_const (emptyM M)))).and
        ((def_let1 defFn1_sndM 1 (def_let1 (DefFn1.comp defFn1_fstM defFn1_sndM) 1
          (Definable.reindex (g := ![2, 3]) hfor_mem_q0))).iff_of_equiv fun xs => by simp [Fin.snoc])
    have hb2 : Def2 M (fun t z => fstM (fstM z) = succOrdM (emptyM M) ∧
        Forces ℙ₁ (sndM z) (decMemF φ_dec)
          (Fin.append ![checkM ℙ₁ (fstM (fstM (sndM (fstM z)))), checkM ℙ₁ (sndM (fstM (sndM (fstM z)))),
                        checkM ℙ₁ (sndM (sndM (fstM z))), τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M),
                        checkM ℙ₁ (addM d (cardM t))] τ_ps)) :=
      (Def2.of_def1_right (Def1.comp_fn (DefFn1.comp defFn1_fstM defFn1_fstM) (Def1.eq_const (succOrdM (emptyM M))))).and
        ((def_let1 defFn1_sndM 1
          (def_let1 (DefFn1.comp defFn1_fstM defFn1_sndM) 1
            (def_let1 (DefFn1.comp defFn1_fstM defFn1_fstM) 3
              (def_let1 (DefFn1.comp defFn1_fstM defFn1_sndM) 3
                (def_let1 defFn1_sndM 3
                  (def_let1 (DefFn1.comp defFn1_cardM (DefFn2.fix_left defFn2_addM d)) 0
                    (Definable.reindex (g := ![2, 4, 5, 6, 7]) hfor_dec))))))).iff_of_equiv fun xs => by
          simp [Fin.snoc])
    exact hb1.or hb2
  let mapCheckPair : M → M := fun z => opairM (checkM ℙ₁ (fstM z)) (sndM z)
  have hmapCP_def : DefFn1 M mapCheckPair :=
    (def_let1 (DefFn1.comp defFn1_fstM (defFn1_checkM ℙ₁)) 0
      (def_let1 defFn1_sndM 0
        (def_let2 defFn2_opairM 2 3 (Definable.reindex (g := ![4, 1]) Def2.eq)))).iff_of_equiv fun xs => by
      simp [Fin.snoc, mapCheckPair]
  let τfn : M → M := fun t => imageM (sepM (Xfn t ×ₘ ℙ₁.P) (Def1.of_def2_left t htauPred_def)) hmapCP_def
  have hτ_def : DefFn1 M τfn := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 3 ∈ₘ (Xfn (xs 0) ×ₘ ℙ₁.P) ∧ tauPred (xs 0) (xs 3)) ∧ mapCheckPair (xs 3) = xs 2) :=
      (((def_let1 hX_def 0 (def_letC ℙ₁.P (def_let2 defFn2_prodM 4 5
          (Definable.reindex (g := ![3, 6]) Def2.mem)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) htauPred_def))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) hmapCP_def))
    have h3 : Def3 M (fun t S p => p ∈ₘ S ↔ ∃ z : M, (z ∈ₘ (Xfn t ×ₘ ℙ₁.P) ∧ tauPred t z) ∧ mapCheckPair z = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun t S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [τfn]; rw [mem_imageM]
        exact (exists_congr fun z => and_congr_left fun _ => mem_sepM _).trans (h p).symm
      · intro heq p; rw [← heq]; dsimp only [τfn]; rw [mem_imageM]
        exact exists_congr fun z => and_congr_left fun _ => mem_sepM _
  have hτ_name : ∀ t : M, IsPName ℙ₁ (τfn t) := fun t => by
    refine (isPName_iff ℙ₁).mpr fun p hp => ?_
    rcases (mem_imageM hmapCP_def).mp hp with ⟨z, hz, rfl⟩
    have hzP := ((mem_sepM _).mp hz).1
    rcases mem_prodM.mp hzP with ⟨a, _, r, hr, rfl⟩
    refine ⟨checkM ℙ₁ a, r, ?_, isPName_checkM ℙ₁ a, hr⟩
    dsimp only [mapCheckPair]; rw [fstM_opairM, sndM_opairM]
  have hτ_mkExt : ∀ (t : M) {H₁ : Set M} (hH₁ : IsGenericFilter ℙ₁ H₁) (x : ForcingExt ℙ₁ hH₁),
      x ∈ₘ mkExt ℙ₁ hH₁ ⟨τfn t, hτ_name t⟩ ↔
        ∃ a : M, a ∈ₘ Xfn t ∧ x = embedG ℙ₁ hH₁ a ∧
          ((fstM a = emptyM M ∧ embedG ℙ₁ hH₁ (sndM a) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩) ∨
           (fstM a = succOrdM (emptyM M) ∧
            (decMemF φ_dec).Realize Empty.elim
              (Fin.append ![embedG ℙ₁ hH₁ (fstM (fstM (sndM a))), embedG ℙ₁ hH₁ (sndM (fstM (sndM a))),
                            embedG ℙ₁ hH₁ (sndM (sndM a)), mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩,
                            mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩, embedG ℙ₁ hH₁ (omegaM M),
                            embedG ℙ₁ hH₁ (addM d (cardM t))] (fun i => mkExt ℙ₁ hH₁ ⟨τ_ps i, hτ_ps i⟩)))) := by
    intro t H₁ hH₁ x
    rw [memG_iff ℙ₁ hH₁]
    constructor
    · rintro ⟨π, r, hmem, hrH₁, rfl⟩
      rcases (mem_imageM hmapCP_def).mp hmem with ⟨z, hz, heq⟩
      obtain ⟨hz_prod, hz_pred⟩ := (mem_sepM _).mp hz
      rcases mem_prodM.mp hz_prod with ⟨a, haX, r', _, rfl⟩
      dsimp only [mapCheckPair] at heq
      rw [fstM_opairM, sndM_opairM] at heq
      obtain ⟨hπ_eq, hr_eq⟩ := opairM_inj heq
      subst hπ_eq; subst hr_eq
      dsimp only [tauPred] at hz_pred
      rw [fstM_opairM, sndM_opairM] at hz_pred
      refine ⟨a, haX, rfl, ?_⟩
      rcases hz_pred with ⟨hf0, hfm⟩ | ⟨hf1, hfd⟩
      · left; refine ⟨hf0, ?_⟩
        have hreal := (truth_lemma ℙ₁ hH₁ memFormula
          ![⟨checkM ℙ₁ (sndM a), isPName_checkM ℙ₁ _⟩, ⟨τ_q0, hτ_q0⟩]).mpr ⟨r', hrH₁, by
            convert hfm using 1; funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i⟩
        have hvec : (fun i : Fin 2 => mkExt ℙ₁ hH₁
            (![⟨checkM ℙ₁ (sndM a), isPName_checkM ℙ₁ _⟩, ⟨τ_q0, hτ_q0⟩] i)) =
            ![embedG ℙ₁ hH₁ (sndM a), mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩] := by
          funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
        rw [hvec, realize_memFormula] at hreal; exact hreal
      · right; refine ⟨hf1, ?_⟩
        let tup : Fin (7 + k) → PName ℙ₁ :=
          Fin.append ![⟨checkM ℙ₁ (fstM (fstM (sndM a))), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (sndM (fstM (sndM a))), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (sndM (sndM a)), isPName_checkM ℙ₁ _⟩,
                       ⟨τ_q0, hτ_q0⟩, ⟨τ_P₂_P, hτ_P₂_P⟩,
                       ⟨checkM ℙ₁ (omegaM M), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (addM d (cardM t)), isPName_checkM ℙ₁ _⟩] (fun i => ⟨τ_ps i, hτ_ps i⟩)
        have hreal := (truth_lemma ℙ₁ hH₁ (decMemF φ_dec) tup).mpr ⟨r', hrH₁, by
          convert hfd using 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [tup, Fin.append_left]
            refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
              (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => l.elim0))))))) j
          · simp only [tup, Fin.append_right]⟩
        have hvec : (fun i : Fin (7 + k) => mkExt ℙ₁ hH₁ (tup i)) =
            Fin.append ![embedG ℙ₁ hH₁ (fstM (fstM (sndM a))), embedG ℙ₁ hH₁ (sndM (fstM (sndM a))),
                         embedG ℙ₁ hH₁ (sndM (sndM a)), mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩,
                         mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩, embedG ℙ₁ hH₁ (omegaM M),
                         embedG ℙ₁ hH₁ (addM d (cardM t))] (fun i => mkExt ℙ₁ hH₁ ⟨τ_ps i, hτ_ps i⟩) := by
          funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [tup, Fin.append_left]
            refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
              (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => l.elim0))))))) j
          · simp only [tup, Fin.append_right]
        rwa [hvec] at hreal
    · rintro ⟨a, haX, rfl, hcase⟩
      rcases hcase with ⟨hf0, hmem_q0⟩ | ⟨hf1, hdec⟩
      · have hreal : memFormula.Realize Empty.elim
            (fun i : Fin 2 => mkExt ℙ₁ hH₁ (![⟨checkM ℙ₁ (sndM a), isPName_checkM ℙ₁ _⟩, ⟨τ_q0, hτ_q0⟩] i)) := by
          have hvec : (fun i : Fin 2 => mkExt ℙ₁ hH₁
              (![⟨checkM ℙ₁ (sndM a), isPName_checkM ℙ₁ _⟩, ⟨τ_q0, hτ_q0⟩] i)) =
              ![embedG ℙ₁ hH₁ (sndM a), mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩] := by
            funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
          rw [hvec, realize_memFormula]; exact hmem_q0
        obtain ⟨r, hrH₁, hfr⟩ := (truth_lemma ℙ₁ hH₁ memFormula _).mp hreal
        have hfr' : Forces ℙ₁ r memFormula ![checkM ℙ₁ (sndM a), τ_q0] := by
          convert hfr using 1; funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
        refine ⟨checkM ℙ₁ a, r, (mem_imageM hmapCP_def).mpr ⟨opairM a r, (mem_sepM _).mpr
          ⟨opairM_mem_prodM.mpr ⟨haX, hH₁.sub_P r hrH₁⟩, ?_⟩, ?_⟩, hrH₁, rfl⟩
        · dsimp only [tauPred]; rw [fstM_opairM, sndM_opairM]; exact Or.inl ⟨hf0, hfr'⟩
        · dsimp only [mapCheckPair]; rw [fstM_opairM, sndM_opairM]
      · let tup : Fin (7 + k) → PName ℙ₁ :=
          Fin.append ![⟨checkM ℙ₁ (fstM (fstM (sndM a))), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (sndM (fstM (sndM a))), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (sndM (sndM a)), isPName_checkM ℙ₁ _⟩,
                       ⟨τ_q0, hτ_q0⟩, ⟨τ_P₂_P, hτ_P₂_P⟩,
                       ⟨checkM ℙ₁ (omegaM M), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (addM d (cardM t)), isPName_checkM ℙ₁ _⟩] (fun i => ⟨τ_ps i, hτ_ps i⟩)
        have hvec : (fun i : Fin (7 + k) => mkExt ℙ₁ hH₁ (tup i)) =
            Fin.append ![embedG ℙ₁ hH₁ (fstM (fstM (sndM a))), embedG ℙ₁ hH₁ (sndM (fstM (sndM a))),
                         embedG ℙ₁ hH₁ (sndM (sndM a)), mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩,
                         mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩, embedG ℙ₁ hH₁ (omegaM M),
                         embedG ℙ₁ hH₁ (addM d (cardM t))] (fun i => mkExt ℙ₁ hH₁ ⟨τ_ps i, hτ_ps i⟩) := by
          funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [tup, Fin.append_left]
            refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
              (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => l.elim0))))))) j
          · simp only [tup, Fin.append_right]
        obtain ⟨r, hrH₁, hfr⟩ := (truth_lemma ℙ₁ hH₁ (decMemF φ_dec) tup).mp (hvec ▸ hdec)
        have hfr' : Forces ℙ₁ r (decMemF φ_dec)
            (Fin.append ![checkM ℙ₁ (fstM (fstM (sndM a))), checkM ℙ₁ (sndM (fstM (sndM a))),
                          checkM ℙ₁ (sndM (sndM a)), τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M),
                          checkM ℙ₁ (addM d (cardM t))] τ_ps) := by
          convert hfr using 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [tup, Fin.append_left]
            refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
              (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => l.elim0))))))) j
          · simp only [tup, Fin.append_right]
        refine ⟨checkM ℙ₁ a, r, (mem_imageM hmapCP_def).mpr ⟨opairM a r, (mem_sepM _).mpr
          ⟨opairM_mem_prodM.mpr ⟨haX, hH₁.sub_P r hrH₁⟩, ?_⟩, ?_⟩, hrH₁, rfl⟩
        · dsimp only [tauPred]; rw [fstM_opairM, sndM_opairM]; exact Or.inr ⟨hf1, hfr'⟩
        · dsimp only [mapCheckPair]; rw [fstM_opairM, sndM_opairM]
  have hτ_sub : ∀ t : M, t ∈ₘ finSubM A →
      Forces ℙ₁ (opairM (s ∪ₘ t) (A \ₘ strictBoundM t)) subFormula ![τfn t, checkM ℙ₁ (Xfn t)] := fun t ht => by
    obtain ⟨hpt_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hq_P ht
    have hvec_n : (fun i : Fin 2 => (![⟨τfn t, hτ_name t⟩, ⟨checkM ℙ₁ (Xfn t), isPName_checkM ℙ₁ _⟩] i : PName ℙ₁).1) =
        ![τfn t, checkM ℙ₁ (Xfn t)] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
    rw [← hvec_n]
    apply forces_of_forall_generic ℙ₁ hpt_P subFormula
    intro H₁ hH₁ _
    have hvec : (fun i : Fin 2 => mkExt ℙ₁ hH₁ (![⟨τfn t, hτ_name t⟩, ⟨checkM ℙ₁ (Xfn t), isPName_checkM ℙ₁ _⟩] i)) =
        ![mkExt ℙ₁ hH₁ ⟨τfn t, hτ_name t⟩, embedG ℙ₁ hH₁ (Xfn t)] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
    rw [hvec]
    simp only [subFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memF]
    intro x hx
    obtain ⟨a, haX, rfl, _⟩ := (hτ_mkExt t hH₁ x).mp hx
    exact (embedG_mem_iff ℙ₁ hH₁).mpr haX
  -- Step 2: Apply `prikry_pure_ext_decide_all_stems` ONCE!
  obtain ⟨B₁, Sfn, hB₁_U, hB₁_subA, hpB₁_P, hSfn_def, hSfn_spec⟩ :=
    prikry_pure_ext_decide_all_stems hκ hωκ hU hq_P hX_def hτ_def hX_lt (fun t _ => hτ_name t) hτ_sub
  have hB₁_sub_inacc : B₁ ⊆ₘ inaccGtM κ := subM_trans hB₁_subA hA_sub
  have hpB₁_le_q : ple ℙ₁ (opairM s B₁) (opairM s A) :=
    (pure_ext_mem_and_ple hκ hωκ hU hq_P hB₁_U hB₁_subA).2
  -- Step 3: Helper evaluating `koepkeGoodF` and `Sfn t` in ANY `H₁` containing `p_t := opairM (s ∪ₘ t) (B₁ \ₘ strictBoundM t)`!
  have hSfn_H₁ : ∀ {t : M} (ht : t ∈ₘ finSubM B₁) {H₁ : Set M} (hH₁ : IsGenericFilter ℙ₁ H₁),
      opairM (s ∪ₘ t) (B₁ \ₘ strictBoundM t) ∈ H₁ →
      let M₁' := ForcingExt ℙ₁ hH₁
      let κ_seq' := mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩
      let q0' := mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩
      let P₂_P' := mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩
      let ps' : Fin k → M₁' := fun i => mkExt ℙ₁ hH₁ ⟨τ_ps i, hτ_ps i⟩
      κ_seq' = prikrySeqM hκ hωκ hU hH₁ ∧
      levyCondCharF.Realize Empty.elim ![κ_seq', P₂_P', omegaM M₁', succCardM (omegaM M₁'), embedG ℙ₁ hH₁ (succCardFnM κ)] ∧
      q0' ∈ₘ P₂_P' ∧
      (noTailDenseF φ_dec).Realize Empty.elim (Fin.append ![κ_seq', q0', P₂_P', omegaM M₁', natToM M₁' 2] ps') ∧
      (downClosedF φ_dec).Realize Empty.elim (Fin.append ![P₂_P', omegaM M₁'] ps') ∧
      (∀ a : M, a ∈ₘ Xfn t → (a ∈ₘ Sfn t ↔
        (fstM a = emptyM M ∧ embedG ℙ₁ hH₁ (sndM a) ∈ₘ q0') ∨
        (fstM a = succOrdM (emptyM M) ∧
          (decMemF φ_dec).Realize Empty.elim
            (Fin.append ![embedG ℙ₁ hH₁ (fstM (fstM (sndM a))), embedG ℙ₁ hH₁ (sndM (fstM (sndM a))),
                          embedG ℙ₁ hH₁ (sndM (sndM a)), q0', P₂_P', omegaM M₁',
                          embedG ℙ₁ hH₁ (addM d (cardM t))] ps')))) := by
    intro t ht H₁ hH₁ hpt_H₁
    obtain ⟨hpt_P, hpt_le_B₁⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P ht
    have hp₁_H₁ : p₁ ∈ H₁ :=
      hH₁.upward hpt_H₁ (forces_mem_P ℙ₁ hp₁) (ℙ₁.trans _ _ _ hpt_le_B₁ (ℙ₁.trans _ _ _ hpB₁_le_q hq_le))
    -- Realize `koepkeGoodF` in `M₁'` via `truth_lemma`!
    let tupG : Fin (8 + k) → PName ℙ₁ :=
      Fin.append ![⟨Gdot ℙ₁, isPName_Gdot ℙ₁⟩, ⟨τ_κ, hτ_κ⟩, ⟨τ_q0, hτ_q0⟩, ⟨τ_P₂_P, hτ_P₂_P⟩,
                   ⟨checkM ℙ₁ (omegaM M), isPName_checkM ℙ₁ _⟩,
                   ⟨checkM ℙ₁ (succCardM (omegaM M)), isPName_checkM ℙ₁ _⟩,
                   ⟨checkM ℙ₁ (succCardFnM κ), isPName_checkM ℙ₁ _⟩,
                   ⟨checkM ℙ₁ (natToM M 2), isPName_checkM ℙ₁ _⟩] (fun i => ⟨τ_ps i, hτ_ps i⟩)
    have hgood := (truth_lemma ℙ₁ hH₁ (koepkeGoodF φ_dec) tupG).mpr ⟨p₁, hp₁_H₁, by
      convert hp₁ using 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [tupG, Fin.append_left]
        refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => l.elim0)))))))) j
      · simp only [tupG, Fin.append_right]⟩
    have hvecG : (fun i : Fin (8 + k) => mkExt ℙ₁ hH₁ (tupG i)) =
        Fin.append ![mkExt ℙ₁ hH₁ ⟨Gdot ℙ₁, isPName_Gdot ℙ₁⟩, mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩,
                     mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩, mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩,
                     omegaM (ForcingExt ℙ₁ hH₁), succCardM (omegaM (ForcingExt ℙ₁ hH₁)),
                     embedG ℙ₁ hH₁ (succCardFnM κ), natToM (ForcingExt ℙ₁ hH₁) 2]
          (fun i => mkExt ℙ₁ hH₁ ⟨τ_ps i, hτ_ps i⟩) := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [tupG, Fin.append_left]
        refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases (embedG_omegaM ℙ₁ hH₁) (Fin.cases (prikry_embedG_omega1 hκ hωκ hU hH₁)
            (Fin.cases rfl (Fin.cases (by
              show embedG ℙ₁ hH₁ (natToM M 2) = natToM (ForcingExt ℙ₁ hH₁) 2
              simp only [natToM, embedG_succOrdM, embedG_emptyM]) (fun l => l.elim0)))))))) j
      · simp only [tupG, Fin.append_right]
    rw [hvecG, realize_koepkeGoodF] at hgood
    obtain ⟨hpk, hlc, hq0_in, hntd, hdc⟩ := hgood
    -- Prove `mkExt τ_κ = prikrySeqM hH₁` from `hpk`!
    have hκ_eq : mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩ = prikrySeqM hκ hωκ hU hH₁ := by
      rw [realize_prikrySeqCharF] at hpk
      obtain ⟨h1, h2, hinc, hran⟩ := hpk
      have hfn : IsFuncM (mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩) (omegaM (ForcingExt ℙ₁ hH₁)) (prikrySetM hκ hωκ hU hH₁) := by
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · obtain ⟨i, y, hi, rfl⟩ := h1 p hp
          refine opairM_mem_prodM.mpr ⟨hi, ?_⟩
          rw [mem_prikrySetM_iff]
          obtain ⟨q_ext, hq_G, s', A', heq, hy⟩ := (hran y).mp ⟨i, hi, hp⟩
          rcases (mem_Gdot_iff ℙ₁ hH₁ q_ext).mp hq_G with ⟨p₀, hp₀H₁, rfl⟩
          obtain ⟨s₀, A₀, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hH₁.sub_P p₀ hp₀H₁)
          rw [embedG_opairM ℙ₁ hH₁] at heq
          obtain ⟨rfl, rfl⟩ := opairM_inj heq
          exact ⟨s₀, A₀, hp₀H₁, hy⟩
        · obtain ⟨y, hiy, hu⟩ := h2 i hi
          refine ⟨y, ?_, hiy, hu⟩
          rw [mem_prikrySetM_iff]
          obtain ⟨q_ext, hq_G, s', A', heq, hy⟩ := (hran y).mp ⟨i, hi, hiy⟩
          rcases (mem_Gdot_iff ℙ₁ hH₁ q_ext).mp hq_G with ⟨p₀, hp₀H₁, rfl⟩
          obtain ⟨s₀, A₀, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hH₁.sub_P p₀ hp₀H₁)
          rw [embedG_opairM ℙ₁ hH₁] at heq
          obtain ⟨rfl, rfl⟩ := opairM_inj heq
          exact ⟨s₀, A₀, hp₀H₁, hy⟩
      have hord_iso : IsOrdIsoM (mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩) (omegaM (ForcingExt ℙ₁ hH₁)) (prikrySetM hκ hωκ hU hH₁) := by
        refine ⟨omegaM_isOrdinal, ⟨⟨hfn, fun i hi j hj heq => ?_⟩, fun y hy => ?_⟩, fun i j hi hj => ?_⟩
        · rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hi) (isOrdinalM_mem omegaM_isOrdinal hj) with h | h | h
          · exact (mem_irreflM _ (heq ▸ hinc i j _ _ hi hj h (opairM_appM_mem hfn hi) (opairM_appM_mem hfn hj))).elim
          · exact h
          · exact (mem_irreflM _ (heq ▸ hinc j i _ _ hj hi h (opairM_appM_mem hfn hj) (opairM_appM_mem hfn hi))).elim
        · rcases (mem_prikrySetM_iff hκ hωκ hU hH₁ y).mp hy with ⟨s₀, A₀, hp₀H₁, hys₀⟩
          obtain ⟨i, hi, hiy⟩ := (hran y).mpr ⟨embedG ℙ₁ hH₁ (opairM s₀ A₀),
            (mem_Gdot_iff ℙ₁ hH₁ _).mpr ⟨opairM s₀ A₀, hp₀H₁, rfl⟩,
            embedG ℙ₁ hH₁ s₀, embedG ℙ₁ hH₁ A₀, embedG_opairM ℙ₁ hH₁ s₀ A₀, hys₀⟩
          exact ⟨i, hi, appM_eq_of_mem hfn hiy⟩
        · refine ⟨fun hij => hinc i j _ _ hi hj hij (opairM_appM_mem hfn hi) (opairM_appM_mem hfn hj), fun hlt => ?_⟩
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hi) (isOrdinalM_mem omegaM_isOrdinal hj) with h | rfl | h
          · exact h
          · exact (mem_irreflM _ hlt).elim
          · exact (mem_asymmM hlt (hinc j i _ _ hj hi h (opairM_appM_mem hfn hj) (opairM_appM_mem hfn hi))).elim
      exact (ordCollapseM_eq_of_isOrdIsoM ((embedG_isOrdinalM ℙ₁ hH₁).mpr hκ.1.1)
        (prikrySetM_sub_kappa hκ hωκ hU hH₁) hord_iso).symm
    -- Realize `τfn t = checkM (Sfn t)` in `M₁'`!
    have hSfn_eq : mkExt ℙ₁ hH₁ ⟨τfn t, hτ_name t⟩ = embedG ℙ₁ hH₁ (Sfn t) := by
      have hreal := (truth_lemma ℙ₁ hH₁ eqFormula
        ![⟨τfn t, hτ_name t⟩, ⟨checkM ℙ₁ (Sfn t), isPName_checkM ℙ₁ _⟩]).mpr ⟨_, hpt_H₁, by
          convert (hSfn_spec t ht).2 using 1
          funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i⟩
      have hvec : (fun i : Fin 2 => mkExt ℙ₁ hH₁
          (![⟨τfn t, hτ_name t⟩, ⟨checkM ℙ₁ (Sfn t), isPName_checkM ℙ₁ _⟩] i)) =
          ![mkExt ℙ₁ hH₁ ⟨τfn t, hτ_name t⟩, embedG ℙ₁ hH₁ (Sfn t)] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
      rw [hvec] at hreal
      simp only [eqFormula, BoundedFormula.realize_bdEqual] at hreal
      exact hreal
    refine ⟨hκ_eq, hlc, hq0_in, hntd, hdc, fun a haX => ?_⟩
    rw [← embedG_mem_iff ℙ₁ hH₁, ← hSfn_eq, hτ_mkExt t hH₁]
    constructor
    · rintro ⟨a', _, heq, hcase⟩
      obtain rfl := (embedG_inj ℙ₁ hH₁).mp heq
      rwa [embedG_omegaM ℙ₁ hH₁] at hcase
    · intro hcase
      exact ⟨a, haX, rfl, by rwa [embedG_omegaM ℙ₁ hH₁]⟩
  -- Step 4: Helper proving `levyCondCharF` matches `IsLevyCond` on coordinates `i ∈ₘ addM d (cardM t)` in `M₁'`!
  -- And helper extracting `u_init`, `qTail`, `DecM` and checking all hypotheses of `koepke_qTail_stabilize` + `koepke_ground_recursion`!
  -- Define `qHead t := { p ∈ₘ Xq t | opairM (emptyM M) p ∈ₘ Sfn t }`!
  let qHead : M → M := fun t => sepM (Xq t)
    (Def1.comp_fn (DefFn2.fix_left defFn2_opairM (emptyM M)) (Def1.mem_const (Sfn t)))
  have hqHead_def : DefFn1 M qHead := by
    have h3 : Def3 M (fun t S p => p ∈ₘ S ↔ p ∈ₘ Xq t ∧ opairM (emptyM M) p ∈ₘ Sfn t) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        (((def_let1 hXq_def 0 (Definable.reindex (g := ![2, 3]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
         ((def_letC (emptyM M) (def_let2 defFn2_opairM 3 2 (def_let1 hSfn_def 0
            (Definable.reindex (g := ![4, 5]) Def2.mem)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun t S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [qHead]; rw [mem_sepM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [qHead]; exact mem_sepM _
  -- Check `qHead t` properties for every `t ∈ₘ finSubM B₁` by taking ONE `H₁` containing `p_t`!
  have hqHead_spec : ∀ {t : M} (ht : t ∈ₘ finSubM B₁),
      IsFuncM (qHead t) (addM d (cardM t)) (colBd t) ∧
      (∀ i : M, i ∈ₘ d → IsLevyCond (baseCoordLam s i) (ordCollapseM s ⬝ₘ i) (qHead t ⬝ₘ i)) ∧
      (∀ j : M, j ∈ₘ cardM t →
        IsLevyCond (lamTail d_lam (ordCollapseM t) j) (ordCollapseM t ⬝ₘ j) (qHead t ⬝ₘ addM d j)) ∧
      (∀ i : M, i ∈ₘ addM d (cardM t) →
        Forces ℙ₁ (opairM (s ∪ₘ t) (B₁ \ₘ strictBoundM t)) extCoordSubF
          ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (qHead t ⬝ₘ i)]) := by
    intro t ht
    obtain ⟨hpt_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P ht
    have ht_inacc : t ∈ₘ finSubM (inaccGtM κ) :=
      mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 hB₁_sub_inacc, (mem_finSubM.mp ht).2⟩
    have hlt_st : ∀ x y : M, x ∈ₘ s → y ∈ₘ t → x ∈ₘ y := fun x y hx hy =>
      hall_sA x y hx (hB₁_subA y ((mem_finSubM.mp ht).1 y hy))
    have hoc_st := ordCollapseM_union_lt hκ hs ht_inacc hlt_st
    have hst_inacc : (s ∪ₘ t) ∈ₘ finSubM (inaccGtM κ) :=
      mem_finSubM.mpr ⟨fun x hx => (mem_unionM.mp hx).elim ((mem_finSubM.mp hs).1 x) ((mem_finSubM.mp ht_inacc).1 x),
        isFiniteM_iff_cardM_mem_omegaM.mpr
          (hoc_st.1 ▸ addM_mem_omegaM hd_om (isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht).2))⟩
    have hnt_om : cardM t ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht).2
    have hN_om : addM d (cardM t) ∈ₘ omegaM M := addM_mem_omegaM hd_om hnt_om
    -- Coordinate `lam` for `i ∈ₘ addM d (cardM t)`:
    have hlam_of_i : ∀ i : M, i ∈ₘ addM d (cardM t) →
        ∃ lam kap : M, IsRegularCardM lam ∧ omegaM M ∈ₘ lam ∧ lam ∈ₘ kap ∧ kap ∈ₘ κ ∧
          IsStronglyInaccessibleM kap ∧ kap = (ordCollapseM (s ∪ₘ t) ⬝ₘ i) ∧
          (i ∈ₘ d → lam = baseCoordLam s i ∧ kap = (ordCollapseM s ⬝ₘ i)) ∧
          (∀ j : M, j ∈ₘ cardM t → i = addM d j → lam = lamTail d_lam (ordCollapseM t) j ∧ kap = (ordCollapseM t ⬝ₘ j)) ∧
          (i = emptyM M → lam = succCardM (omegaM M)) ∧
          (∀ i' : M, i' ∈ₘ omegaM M → i = succOrdM i' → lam = succCardM (ordCollapseM (s ∪ₘ t) ⬝ₘ i')) := by
      intro i hi
      have hi_om : i ∈ₘ omegaM M := omegaM_isOrdinal.1 _ hN_om i hi
      have hst_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hst_inacc).1 (sepM_sub _)) (mem_finSubM.mp hst_inacc).2
      have hkap_st : (ordCollapseM (s ∪ₘ t) ⬝ₘ i) ∈ₘ (s ∪ₘ t) := appM_mem hst_iso.2.1.1.1 (hoc_st.1.symm ▸ hi)
      have hkap_in := mem_inaccGtM.mp ((mem_finSubM.mp hst_inacc).1 _ hkap_st)
      let lam := if i = emptyM M then succCardM (omegaM M) else succCardM (ordCollapseM (s ∪ₘ t) ⬝ₘ predOrdM i)
      have hlam_reg : IsRegularCardM lam ∧ omegaM M ∈ₘ lam ∧ lam ∈ₘ (ordCollapseM (s ∪ₘ t) ⬝ₘ i) := by
        dsimp only [lam]
        rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
        · simp only [↓reduceIte]
          have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
          exact ⟨succCardM_isRegular hω_inf, (succCardM_spec omegaM_isCardinal).2.2.1, hkap_in.2.2⟩
        · have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi')]
          have hi'_lt : i' ∈ₘ cardM (s ∪ₘ t) :=
            (isOrdinalM_mem omegaM_isOrdinal (hoc_st.1 ▸ hN_om)).1 _ (hoc_st.1.symm ▸ hi) _ (mem_succOrdM.mpr (Or.inl rfl))
          have hki'_in := mem_inaccGtM.mp ((mem_finSubM.mp hst_inacc).1 _ (appM_mem hst_iso.2.1.1.1 hi'_lt))
          have hlt := (hst_iso.2.2 i' (succOrdM i') hi'_lt (hoc_st.1.symm ▸ hi)).mp (mem_succOrdM.mpr (Or.inl rfl))
          exact ⟨succCardM_isRegular hki'_in.2.1.1.1,
            (succCardM_isRegular hki'_in.2.1.1.1).1.1.1.1 _ (succCardM_spec hki'_in.2.1.1.1.1).2.2.1 _ hki'_in.2.1.2.1,
            succCardM_mem_inacc hkap_in.2.1 hki'_in.2.1.1.1.1 hlt⟩
      refine ⟨lam, ordCollapseM (s ∪ₘ t) ⬝ₘ i, hlam_reg.1, hlam_reg.2.1, hlam_reg.2.2, hkap_in.1, hkap_in.2.1, rfl,
        fun hid => ⟨?_, hoc_st.2.1 i hid⟩, fun j hj hij => ⟨?_, hij ▸ hoc_st.2.2 j hj⟩,
        fun hi0 => by dsimp only [lam]; simp [hi0],
        fun i' hi' his => by
          dsimp only [lam]
          have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          rw [his]; simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi')]⟩
      · dsimp only [lam, baseCoordLam]
        rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
        · simp
        · have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          have hi'_d : i' ∈ₘ d := (isOrdinalM_mem omegaM_isOrdinal hd_om).1 _ hid _ (mem_succOrdM.mpr (Or.inl rfl))
          simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi'), hoc_st.2.1 i' hi'_d]
      · subst hij
        dsimp only [lam, lamTail, d_lam, baseLam]
        have hj_om := omegaM_isOrdinal.1 _ hnt_om j hj
        rcases omegaM_eq_zero_or_succ hj_om with rfl | ⟨j', hj', rfl⟩
        · rw [addM_zero]; simp only [↓reduceIte]
          rcases omegaM_eq_zero_or_succ hd_om with hd0 | ⟨d', hd', hds⟩
          · dsimp only [d] at hd0 ⊢; simp [hd0]
          · dsimp only [d] at hds ⊢
            have hne : cardM s ≠ emptyM M := fun h => notMem_emptyM d' (h ▸ hds ▸ mem_succOrdM.mpr (Or.inl rfl))
            simp only [hne, ↓reduceIte]
            rw [hds, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd'), hoc_st.2.1 d' (hds ▸ mem_succOrdM.mpr (Or.inl rfl))]
        · have hjne : succOrdM j' ≠ emptyM M := fun h => notMem_emptyM j' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          have hdjne : addM d (succOrdM j') ≠ emptyM M := fun h => by
            rw [addM_succ d hj'] at h; exact notMem_emptyM _ (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          simp only [hjne, hdjne, ↓reduceIte]
          rw [addM_succ d hj', predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal (addM_mem_omegaM hd_om hj')),
              predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hj'),
              hoc_st.2.2 j' ((isOrdinalM_mem omegaM_isOrdinal hnt_om).1 _ hj _ (mem_succOrdM.mpr (Or.inl rfl)))]
    -- Check `qHead t` inside ONE generic filter `H₁ ∋ p_t`!
    obtain ⟨H₁, hpt_H₁, hH₁⟩ := exists_generic_filter ℙ₁ hpt_P
    obtain ⟨hκ_eq, hlc, hq0_in, _, _, hSfn_iff⟩ := hSfn_H₁ ht hH₁ hpt_H₁
    rw [realize_levyCondCharF] at hlc
    have hq0_ch := (hlc (mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩)).mp hq0_in
    have hst_M₁ := prikrySeqM_of_cond_mem_G hκ hωκ hU hH₁ hpt_H₁
    -- For every `i ∈ₘ addM d (cardM t)`, `q0' ⬝ₘ embedG i` is `embedG c_i` for a unique `c_i ∈ₘ colBd t`!
    have hcoord_ex : ∀ i : M, i ∈ₘ addM d (cardM t) →
        ∃ c : M, c ∈ₘ colBd t ∧ opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ c) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ ∧
          (∀ lam kap : M, IsRegularCardM lam → lam ∈ₘ kap → kap ∈ₘ κ → kap = (ordCollapseM (s ∪ₘ t) ⬝ₘ i) →
            (i = emptyM M → lam = succCardM (omegaM M)) →
            (∀ i' : M, i' ∈ₘ omegaM M → i = succOrdM i' → lam = succCardM (ordCollapseM (s ∪ₘ t) ⬝ₘ i')) →
            IsLevyCond lam kap c) := by
      intro i hi
      obtain ⟨lam, kap, hlam_reg, _, hlam_kap, hkap_κ, hkap_inacc, hkap_eq, _, _, hlam0, hlams⟩ := hlam_of_i i hi
      have hi_om : i ∈ₘ omegaM M := omegaM_isOrdinal.1 _ hN_om i hi
      have hi_omE : embedG ℙ₁ hH₁ i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) :=
        embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hi_om
      obtain ⟨c_ext, hc_ext_mem, _⟩ := hq0_ch.2.1 (embedG ℙ₁ hH₁ i) hi_omE
      have hκi_eq : (mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩ ⬝ₘ embedG ℙ₁ hH₁ i) = embedG ℙ₁ hH₁ kap := by
        rw [hκ_eq, hkap_eq]; exact hst_M₁.1 i (hoc_st.1.symm ▸ hi)
      have hκi_mem : opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ kap) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩ := by
        rw [← hκi_eq, hκ_eq]
        exact opairM_appM_mem (prikrySeqM_strictInc hκ hωκ hU hH₁).1 hi_omE
      have hisLam : ((∀ z : ForcingExt ℙ₁ hH₁, ¬ z ∈ₘ embedG ℙ₁ hH₁ i) ∧ embedG ℙ₁ hH₁ lam = succCardM (omegaM (ForcingExt ℙ₁ hH₁))) ∨
          (∃ j : ForcingExt ℙ₁ hH₁, j ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) ∧
            (∀ z : ForcingExt ℙ₁ hH₁, z ∈ₘ embedG ℙ₁ hH₁ i ↔ z ∈ₘ j ∨ z = j) ∧
            ∃ kj : ForcingExt ℙ₁ hH₁, opairM j kj ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩ ∧
              opairM kj (embedG ℙ₁ hH₁ lam) ∈ₘ embedG ℙ₁ hH₁ (succCardFnM κ)) := by
        rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
        · left
          rw [embedG_emptyM ℙ₁ hH₁, hlam0 rfl, prikry_embedG_omega1 hκ hωκ hU hH₁]
          exact ⟨notMem_emptyM, rfl⟩
        · right
          refine ⟨embedG ℙ₁ hH₁ i', embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hi',
            fun z => by rw [embedG_succOrdM, mem_succOrdM, or_comm],
            embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ t) ⬝ₘ i'), ?_, ?_⟩
          · have hi'_st : i' ∈ₘ cardM (s ∪ₘ t) :=
              (isOrdinalM_mem omegaM_isOrdinal (hoc_st.1 ▸ hN_om)).1 _ (hoc_st.1.symm ▸ hi) _ (mem_succOrdM.mpr (Or.inl rfl))
            have h1 := hst_M₁.1 i' hi'_st
            rw [hκ_eq, ← h1]
            exact opairM_appM_mem (prikrySeqM_strictInc hκ hωκ hU hH₁).1 (embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hi')
          · have hi'_st : i' ∈ₘ cardM (s ∪ₘ t) :=
              (isOrdinalM_mem omegaM_isOrdinal (hoc_st.1 ▸ hN_om)).1 _ (hoc_st.1.symm ▸ hi) _ (mem_succOrdM.mpr (Or.inl rfl))
            have hst_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hst_inacc).1 (sepM_sub _)) (mem_finSubM.mp hst_inacc).2
            have hki'_in := (mem_finSubM.mp hst_inacc).1 _ (appM_mem hst_iso.2.1.1.1 hi'_st)
            rw [hlams i' hi' rfl, ← (succCardFnM_spec hκ_inacc).2 _ hki'_in, ← embedG_opairM ℙ₁ hH₁]
            exact (embedG_mem_iff ℙ₁ hH₁).mpr (opairM_appM_mem (succCardFnM_spec hκ_inacc).1 hki'_in)
      have hc_real := hq0_ch.2.2 (embedG ℙ₁ hH₁ i) c_ext (embedG ℙ₁ hH₁ kap) (embedG ℙ₁ hH₁ lam)
        hi_omE hc_ext_mem hκi_mem hisLam
      have hlamE : IsInfCardinalM (embedG ℙ₁ hH₁ lam) :=
        ⟨prikry_preserves_cardinals hκ hωκ hU hH₁ hlam_reg.1.1,
         by rw [← embedG_omegaM ℙ₁ hH₁]; exact (embedG_subM ℙ₁ hH₁).mpr hlam_reg.1.2⟩
      have hkapE : IsOrdinalM (embedG ℙ₁ hH₁ kap) := (embedG_isOrdinalM ℙ₁ hH₁).mpr hkap_inacc.1.1.1.1
      have hc_levyE : IsLevyCond (embedG ℙ₁ hH₁ lam) (embedG ℙ₁ hH₁ kap) c_ext :=
        (isLevyCond_iff_realize hlamE hkapE).mpr hc_real
      obtain ⟨c, hc_levy, rfl⟩ := prikry_isLevyCond_in_ground hκ hωκ hU hH₁
        hlam_reg.1 (hκ.1.1.1 _ hkap_κ _ hlam_kap) hkap_inacc.1.1.1.1 hkap_κ hc_levyE
      have hc_bd : c ∈ₘ colBd t := by
        have hst_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hst_inacc).1 (sepM_sub _)) (mem_finSubM.mp hst_inacc).2
        have hkap_sub_top : kap ⊆ₘ topOf t :=
          (sUnionM_finSub_inacc hκ hst_inacc).2.1 kap (hkap_eq ▸ appM_mem hst_iso.2.1.1.1 (hoc_st.1.symm ▸ hi))
        have hlam_sub_top : lam ⊆ₘ topOf t := subM_trans (hkap_inacc.1.1.1.1.1 _ hlam_kap) hkap_sub_top
        refine mem_powersetM.mpr fun p hp => ?_
        rcases mem_prodM.mp (hc_levy.1.1 p hp) with ⟨a, ha_dom, v, hv_kap, rfl⟩
        rcases mem_prodM.mp (hc_levy.2.1 a ha_dom) with ⟨α, hα, β, hβ, rfl⟩
        exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hkap_sub_top α hα, hlam_sub_top β hβ⟩, hkap_sub_top v hv_kap⟩
      refine ⟨c, hc_bd, hc_ext_mem, fun lam' kap' _ _ _ hkeq hl0 hls => ?_⟩
      have hk_same : kap' = kap := hkeq.trans hkap_eq.symm
      have hl_same : lam' = lam := by
        rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
        · exact (hl0 rfl).trans (hlam0 rfl).symm
        · exact (hls i' hi' rfl).trans (hlams i' hi' rfl).symm
      rw [hk_same, hl_same]; exact hc_levy
    have hqHead_fn : IsFuncM (qHead t) (addM d (cardM t)) (colBd t) := by
      refine ⟨fun p hp => ((mem_sepM _).mp hp).1, fun i hi => ?_⟩
      obtain ⟨c, hc_bd, hc_mem, _⟩ := hcoord_ex i hi
      have hpa : opairM (emptyM M) (opairM i c) ∈ₘ Xfn t :=
        mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, opairM_mem_prodM.mpr ⟨hi, hc_bd⟩⟩))
      have hin : opairM i c ∈ₘ qHead t := (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hi, hc_bd⟩,
        (hSfn_iff _ hpa).mpr (Or.inl ⟨fstM_opairM _ _, by rw [sndM_opairM, embedG_opairM]; exact hc_mem⟩)⟩
      refine ⟨c, hc_bd, hin, fun c' hc' => ?_⟩
      obtain ⟨hc'_Xq, hc'_S⟩ := (mem_sepM _).mp hc'
      have hpa' : opairM (emptyM M) (opairM i c') ∈ₘ Xfn t :=
        mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hc'_Xq⟩))
      rcases (hSfn_iff _ hpa').mp hc'_S with ⟨_, hmem'⟩ | ⟨h01, _⟩
      · rw [sndM_opairM, embedG_opairM] at hmem'
        have hi_omE : embedG ℙ₁ hH₁ i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) :=
          embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (omegaM_isOrdinal.1 _ hN_om i hi)
        obtain ⟨c₀, hc₀, hu⟩ := hq0_ch.2.1 (embedG ℙ₁ hH₁ i) hi_omE
        exact (embedG_inj ℙ₁ hH₁).mp ((hu _ hmem').trans (hu _ hc_mem).symm)
      · rw [fstM_opairM] at h01
        have hmem0 : emptyM M ∈ₘ succOrdM (emptyM M) := mem_succOrdM.mpr (Or.inl rfl)
        rw [← h01] at hmem0
        exact (notMem_emptyM _ hmem0).elim
    refine ⟨hqHead_fn, fun i hi => ?_, fun j hj => ?_, fun i hi => ?_⟩
    · have hiN : i ∈ₘ addM d (cardM t) := addM_le_right hd_om hnt_om i hi
      obtain ⟨lam, kap, hlam_reg, _, hlam_kap, hkap_κ, _, hkap_eq, hbase, _, hl0, hls⟩ := hlam_of_i i hiN
      obtain ⟨c, hc_bd, hc_mem, hc_levy⟩ := hcoord_ex i hiN
      have hpa : opairM (emptyM M) (opairM i c) ∈ₘ Xfn t :=
        mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, opairM_mem_prodM.mpr ⟨hiN, hc_bd⟩⟩))
      have hqeq : (qHead t ⬝ₘ i) = c := appM_eq_of_mem hqHead_fn ((mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hiN, hc_bd⟩,
        (hSfn_iff _ hpa).mpr (Or.inl ⟨fstM_opairM _ _, by rw [sndM_opairM, embedG_opairM]; exact hc_mem⟩)⟩)
      rw [hqeq, ← (hbase hi).1, ← (hbase hi).2]
      exact hc_levy lam kap hlam_reg hlam_kap hkap_κ hkap_eq hl0 hls
    · have hjN : addM d j ∈ₘ addM d (cardM t) := addM_strict_mono_right hd_om (omegaM_isOrdinal.1 _ hnt_om j hj) hnt_om hj
      obtain ⟨lam, kap, hlam_reg, _, hlam_kap, hkap_κ, _, hkap_eq, _, htail, hl0, hls⟩ := hlam_of_i (addM d j) hjN
      obtain ⟨c, hc_bd, hc_mem, hc_levy⟩ := hcoord_ex (addM d j) hjN
      have hpa : opairM (emptyM M) (opairM (addM d j) c) ∈ₘ Xfn t :=
        mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, opairM_mem_prodM.mpr ⟨hjN, hc_bd⟩⟩))
      have hqeq : (qHead t ⬝ₘ addM d j) = c := appM_eq_of_mem hqHead_fn ((mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hjN, hc_bd⟩,
        (hSfn_iff _ hpa).mpr (Or.inl ⟨fstM_opairM _ _, by rw [sndM_opairM, embedG_opairM]; exact hc_mem⟩)⟩)
      rw [hqeq, ← (htail j hj rfl).1, ← (htail j hj rfl).2]
      exact hc_levy lam kap hlam_reg hlam_kap hkap_κ hkap_eq hl0 hls
    · -- Prove `Forces ℙ₁ p_t extCoordSubF ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (qHead t ⬝ₘ i)]` via `forces_of_forall_generic`!
      have hvec_n : (fun l : Fin 3 => (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i, isPName_checkM ℙ₁ _⟩,
          ⟨checkM ℙ₁ (qHead t ⬝ₘ i), isPName_checkM ℙ₁ _⟩] l : PName ℙ₁).1) =
          ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (qHead t ⬝ₘ i)] := by
        funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
      rw [← hvec_n]
      apply forces_of_forall_generic ℙ₁ hpt_P extCoordSubF
      intro H₂ hH₂ hpt_H₂
      have hvec : (fun l : Fin 3 => mkExt ℙ₁ hH₂ (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i, isPName_checkM ℙ₁ _⟩,
          ⟨checkM ℙ₁ (qHead t ⬝ₘ i), isPName_checkM ℙ₁ _⟩] l)) =
          ![mkExt ℙ₁ hH₂ ⟨τ_q0, hτ_q0⟩, embedG ℙ₁ hH₂ i, embedG ℙ₁ hH₂ (qHead t ⬝ₘ i)] := by
        funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
      rw [hvec, realize_extCoordSubF]
      obtain ⟨_, _, _, _, _, hSfn_iff₂⟩ := hSfn_H₁ ht hH₂ hpt_H₂
      have hmem_qh := opairM_appM_mem hqHead_fn hi
      obtain ⟨hXq_m, hS_m⟩ := (mem_sepM _).mp hmem_qh
      have hpa : opairM (emptyM M) (opairM i (qHead t ⬝ₘ i)) ∈ₘ Xfn t :=
        mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hXq_m⟩))
      rcases (hSfn_iff₂ _ hpa).mp hS_m with ⟨_, hmem_q0₂⟩ | ⟨h01, _⟩
      · rw [sndM_opairM, embedG_opairM] at hmem_q0₂
        exact ⟨embedG ℙ₁ hH₂ (qHead t ⬝ₘ i), hmem_q0₂, subM_refl _⟩
      · rw [fstM_opairM] at h01
        have hmem0 : emptyM M ∈ₘ succOrdM (emptyM M) := mem_succOrdM.mpr (Or.inl rfl)
        rw [← h01] at hmem0
        exact (notMem_emptyM _ hmem0).elim
  -- Step 5: Define `u_init`, `qTail`, `DecM`, verify `koepke_qTail_stabilize` + `koepke_ground_recursion`!
  have hcard0 : cardM (emptyM M) = emptyM M := cardM_eq_self (omegaM_mem_isCardinal mem_omegaM_zero)
  have h0_fin : emptyM M ∈ₘ finSubM B₁ := mem_finSubM.mpr ⟨fun z hz => (notMem_emptyM z hz).elim,
    isFiniteM_iff_cardM_mem_omegaM.mpr (by rw [hcard0]; exact mem_omegaM_zero)⟩
  have hu0_sp := hqHead_spec h0_fin
  have hu_init_P : qHead (emptyM M) ∈ₘ ℙ_base.P := by
    rw [mem_levyBasePoset_iff hκ hs]
    have hadd0 : addM d (cardM (emptyM M)) = d := by rw [hcard0, addM_zero]
    refine ⟨⟨fun p hp => ?_, fun i hi => ?_⟩, hu0_sp.2.1⟩
    · rcases mem_prodM.mp (hu0_sp.1.1 p hp) with ⟨i, hi, c, _, rfl⟩
      have hi_d : i ∈ₘ d := hadd0 ▸ hi
      exact opairM_mem_prodM.mpr ⟨hi_d, baseCond_mem_baseAmb hκ hs hi_d (appM_eq_of_mem hu0_sp.1 hp ▸ hu0_sp.2.1 i hi_d)⟩
    · obtain ⟨c, _, hic, hu⟩ := hu0_sp.1.2 i (hadd0.symm ▸ hi)
      exact ⟨c, baseCond_mem_baseAmb hκ hs hi (appM_eq_of_mem hu0_sp.1 hic ▸ hu0_sp.2.1 i hi), hic, hu⟩
  let u_init := qHead (emptyM M)
  let ℙ_cone := conePoset ℙ_base hu_init_P
  have hP_cone_small : CardLtM ℙ_cone.P d_lam := conePoset_small ℙ_base hu_init_P hP_small
  have hP_cone_closed : IsKappaClosedM ℙ_cone (succCardM (omegaM M)) := conePoset_closed ℙ_base hu_init_P hP_closed
  -- Notice `qHead t ⬝ₘ i = u_init ⬝ₘ i` for every `t ∈ₘ finSubM B₁` and every `i ∈ₘ d`!
  have hqHead_eq_uinit : ∀ {t : M} (ht : t ∈ₘ finSubM B₁), ∀ i : M, i ∈ₘ d → (qHead t ⬝ₘ i) = (u_init ⬝ₘ i) := by
    intro t ht i hi
    obtain ⟨hpt_P, hpt_le⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P ht
    obtain ⟨H₁, hpt_H₁, hH₁⟩ := exists_generic_filter ℙ₁ hpt_P
    have hp0_H₁ : opairM (s ∪ₘ emptyM M) (B₁ \ₘ strictBoundM (emptyM M)) ∈ H₁ := by
      have h0eq : opairM (s ∪ₘ emptyM M) (B₁ \ₘ strictBoundM (emptyM M)) = opairM s B₁ := by
        congr 1
        · exact extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim id (fun h0 => (notMem_emptyM z h0).elim), Or.inl⟩
        · exact extM fun z => by
            rw [mem_sdiffM]; refine ⟨fun h => h.1, fun hz => ⟨hz, fun hsb => ?_⟩⟩
            exact (notMem_emptyM z ((strictBoundM_empty (M := M)).symm ▸ hsb))
      rw [h0eq]; exact hH₁.upward hpt_H₁ hpB₁_P hpt_le
    obtain ⟨_, hlc, hq0_in, _, _, hSfn_t⟩ := hSfn_H₁ ht hH₁ hpt_H₁
    obtain ⟨_, _, _, _, _, hSfn_0⟩ := hSfn_H₁ h0_fin hH₁ hp0_H₁
    have hqh_t := hqHead_spec ht
    have hnt_om := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht).2
    have hmt := (mem_sepM _).mp (opairM_appM_mem hqh_t.1 (addM_le_right hd_om hnt_om i hi))
    have hm0 := (mem_sepM _).mp (opairM_appM_mem hu0_sp.1 (by rw [hcard0, addM_zero]; exact hi))
    have hpat : opairM (emptyM M) (opairM i (qHead t ⬝ₘ i)) ∈ₘ Xfn t :=
      mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hmt.1⟩))
    have hpa0 : opairM (emptyM M) (opairM i (u_init ⬝ₘ i)) ∈ₘ Xfn (emptyM M) :=
      mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hm0.1⟩))
    have h1 : opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ (qHead t ⬝ₘ i)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ := by
      rcases (hSfn_t _ hpat).mp hmt.2 with ⟨_, h⟩ | ⟨h01, _⟩
      · rwa [sndM_opairM, embedG_opairM] at h
      · rw [fstM_opairM] at h01; exact (notMem_emptyM _ (h01 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    have h2 : opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ (u_init ⬝ₘ i)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ := by
      rcases (hSfn_0 _ hpa0).mp hm0.2 with ⟨_, h⟩ | ⟨h01, _⟩
      · rwa [sndM_opairM, embedG_opairM] at h
      · rw [fstM_opairM] at h01; exact (notMem_emptyM _ (h01 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    rw [realize_levyCondCharF] at hlc
    have hq0_ch := (hlc (mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩)).mp hq0_in
    obtain ⟨c₀, _, hu⟩ := hq0_ch.2.1 (embedG ℙ₁ hH₁ i)
      (embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (omegaM_isOrdinal.1 d hd_om i hi))
    exact (embedG_inj ℙ₁ hH₁).mp ((hu _ h1).trans (hu _ h2).symm)
  -- Define `qTail γ := mkFuncM (cardM (ranM γ)) (fun j => qHead (ranM γ) ⬝ₘ addM d j)`!
  let qTail : M → M := fun γ =>
    mkFuncM (cardM (ranM γ))
      (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM (qHead (ranM γ))))
  have hqTail_def : DefFn1 M qTail := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ cardM (ranM (xs 0)) ∧ opairM (xs 3) (qHead (ranM (xs 0)) ⬝ₘ addM d (xs 3)) = xs 2) :=
      ((def_let1 (DefFn1.comp defFn1_ranM defFn1_cardM) 0 (Definable.reindex (g := ![3, 4]) Def2.mem)).iff_of_equiv fun xs => by
        simp [Fin.snoc]; rfl).and
        ((def_let1 (DefFn1.comp defFn1_ranM hqHead_def) 0
          (def_let1 (DefFn2.fix_left defFn2_addM d) 3
            (def_let2 defFn2_appM 4 5
              (def_let2 defFn2_opairM 3 6 (Definable.reindex (g := ![7, 2]) Def2.eq))))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun γ S p => p ∈ₘ S ↔ ∃ j : M, j ∈ₘ cardM (ranM γ) ∧ opairM j (qHead (ranM γ) ⬝ₘ addM d j) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun γ S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [qTail]; rw [mem_mkFuncM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [qTail]; exact mem_mkFuncM _
  have hqTail_cond : ∀ k γ : M, k ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM k) B₁ →
      IsTailCond κ d_lam (succOrdM k) γ (qTail γ) ∧
      ∀ j : M, j ∈ₘ succOrdM k → (qTail γ ⬝ₘ j) = (qHead (ranM γ) ⬝ₘ addM d j) := fun k γ hk hγ => by
    obtain ⟨hran_fin, hcard_ran, hoc_ran⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans hB₁_sub_inacc (sepM_sub _)) hk hγ
    have hqh := hqHead_spec hran_fin
    have hval_col : ∀ j : M, j ∈ₘ cardM (ranM γ) → (qHead (ranM γ) ⬝ₘ addM d j) ∈ₘ colAllM κ := fun j hj => by
      have hc := hqh.2.2.1 j hj
      rw [hoc_ran] at hc
      have hj' : j ∈ₘ succOrdM k := hcard_ran ▸ hj
      have hγ_inacc : γ ∈ₘ incTuplesM (succOrdM k) (inaccGtM κ) :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hB₁_sub_inacc, (mem_incTuplesM.mp hγ).2⟩
      have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hk) hγ_inacc hj'
      have hlam_lt := lamTail_lt_entry (fun α hα => by
        rcases mem_ranM.mp hα with ⟨i, hi⟩
        have hαB₁ : α ∈ₘ B₁ := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ).1.1 _ hi)).2
        exact hd_lam.2.2 α (hB₁_sub_inacc α hαB₁) (fun x hx => hall_sA x α hx (hB₁_subA α hαB₁)))
        (mem_omegaM_succ hk) hγ_inacc hj'
      have hγj_in := mem_inaccGtM.mp (hB₁_sub_inacc _ (appM_mem (mem_incTuplesM.mp hγ).1 hj'))
      exact levyCond_mem_colAllM hκ hlam_reg.1 hγj_in.2.1 hγj_in.1 hlam_lt hc
    have hfn : IsFuncM (qTail γ) (succOrdM k) (colAllM κ) := by
      dsimp only [qTail]; rw [hcard_ran]
      exact isFuncM_mkFuncM _ fun j hj => hval_col j (hcard_ran.symm ▸ hj)
    have happ : ∀ j : M, j ∈ₘ succOrdM k → (qTail γ ⬝ₘ j) = (qHead (ranM γ) ⬝ₘ addM d j) := fun j hj => by
      dsimp only [qTail]; rw [hcard_ran]
      exact appM_mkFuncM (Y := colAllM κ) _ (fun i hi => hval_col i (hcard_ran.symm ▸ hi)) hj
    refine ⟨⟨hfn, fun j hj => ?_⟩, happ⟩
    rw [happ j hj]
    have hc := hqh.2.2.1 j (hcard_ran.symm ▸ hj)
    rwa [hoc_ran] at hc
  -- Step 6: Run `koepke_qTail_stabilize` on `(B₁, qTail)` → `B_q ∈ₘ U` (`B_q ⊆ₘ B₁`)!
  obtain ⟨B_q, hBq_U, hBq_subB₁, hBq_stab⟩ := koepke_qTail_stabilize hκ hωκ hU hB₁_U hB₁_sub_inacc
    hd_lam.1 (fun α hα => hd_lam.2.2 α (hB₁_sub_inacc α hα) (fun x hx => hall_sA x α hx (hB₁_subA α hα)))
    hqTail_def (fun k γ hk hγ => (hqTail_cond k γ hk hγ).1)
  -- Step 7: Build `DecM γ` on `γ ∈ₘ incTuplesM (succOrdM m) B_q`!
  -- `⟨⟨x_set, ⟨u, v⟩⟩, c⟩ ∈ DecM γ` iff:
  --  (1) `u ∈ₘ ℙ_base.P`, `v` is a tail cond extending `qTail γ`, and `opairM 1 ⟨⟨x_set, concatHeadTail d (cardM (ranM γ)) u v⟩, c⟩ ∈ₘ Sfn (ranM γ)`, OR
  --  (2) `c = 0` AND `∃ j ∈ₘ cardM (ranM γ), ¬ (∃ w, IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) w ∧ (v ⬝ₘ j) ⊆ₘ w ∧ (qTail γ ⬝ₘ j) ⊆ₘ w)`!
  -- Wait: notice `(v ⬝ₘ j)` and `(qTail γ ⬝ₘ j)` are compatible in `Col(lam, < γ ⬝ₘ j)` iff they agree on `dom (v ⬝ₘ j) ∩ₘ dom (qTail γ ⬝ₘ j)`!
  -- EVEN CLEANER: `∃ a ∈ₘ domM (v ⬝ₘ j), a ∈ₘ domM (qTail γ ⬝ₘ j) ∧ (v ⬝ₘ j) ⬝ₘ a ≠ (qTail γ ⬝ₘ j) ⬝ₘ a`!
  -- Check! That's a 1-line `Δ₀` compatibility test AND by `levyCol_union_compat` it is 100% EQUIVALENT to incompatibility!
  let decPred : M → M → Prop := fun γ p =>
    let t := ranM γ
    let n := cardM t
    let x_set := fstM (fstM p); let uv := sndM (fstM p); let u := fstM uv; let v := sndM uv; let c := sndM p
    ((∀ j : M, j ∈ₘ n → (qTail γ ⬝ₘ j) ⊆ₘ (v ⬝ₘ j)) ∧
      opairM (succOrdM (emptyM M)) (opairM (opairM x_set (concatHeadTail d n u v)) c) ∈ₘ Sfn t) ∨
    (c = emptyM M ∧ ∃ j : M, j ∈ₘ n ∧ ∃ a : M, a ∈ₘ domM (v ⬝ₘ j) ∧ a ∈ₘ domM (qTail γ ⬝ₘ j) ∧
      ((v ⬝ₘ j) ⬝ₘ a) ≠ ((qTail γ ⬝ₘ j) ⬝ₘ a))
  have hdecPred_def : Def2 M decPred := by
    -- Helper: `concatHeadTail d n u v` is definable in `(n, u, v)` (4-ary)!
    have hcht : Definable M (fun xs : Fin 4 → M => concatHeadTail d (xs 0) (xs 1) (xs 2) = xs 3) := by
      have h6 : Definable M (fun ys : Fin 6 → M => ys 5 ∈ₘ ys 0 ∧ opairM (addM d (ys 5)) (ys 2 ⬝ₘ ys 5) = ys 4) :=
        (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![5, 0]) Def2.mem)).and
          ((def_let1 (DefFn2.fix_left defFn2_addM d) 5
            (def_let2 defFn2_appM 2 5
              (def_let2 defFn2_opairM 6 7 (Definable.reindex (g := ![8, 4]) Def2.eq)))).iff_of_equiv fun ys => by
            simp [Fin.snoc]; rfl)
      have h5 : Definable M (fun ys : Fin 5 → M =>
          ys 4 ∈ₘ ys 3 ↔ (ys 4 ∈ₘ ys 1 ∨ ∃ j : M, j ∈ₘ ys 0 ∧ opairM (addM d j) (ys 2 ⬝ₘ j) = ys 4)) :=
        (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![4, 3]) Def2.mem)).iff
          ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![4, 1]) Def2.mem)).or
            ((Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl))
      exact (Definable.all h5).iff_of_equiv fun xs => by
        have h0 : ∀ p : M, (Fin.snoc xs p : Fin 5 → M) 0 = xs 0 := fun p => by simp [Fin.snoc]
        have h1 : ∀ p : M, (Fin.snoc xs p : Fin 5 → M) 1 = xs 1 := fun p => by simp [Fin.snoc]
        have h2 : ∀ p : M, (Fin.snoc xs p : Fin 5 → M) 2 = xs 2 := fun p => by simp [Fin.snoc]; rfl
        have h3 : ∀ p : M, (Fin.snoc xs p : Fin 5 → M) 3 = xs 3 := fun p => by simp [Fin.snoc]; rfl
        have h4 : ∀ p : M, (Fin.snoc xs p : Fin 5 → M) 4 = p := fun p => by simp [Fin.snoc]
        simp only [h0, h1, h2, h3, h4]
        constructor
        · intro h; apply extM; intro p; rw [mem_concatHeadTail]; exact (h p).symm
        · intro heq p; rw [← heq]; exact mem_concatHeadTail
    -- Vars on `ws : Fin 8 → M`: `0=t, 1=n, 2=qT, 3=x_set, 4=u, 5=v, 6=c, 7=S_t`
    have h8_b1 : Definable M (fun ws : Fin 8 → M =>
        (∀ j : M, j ∈ₘ ws 1 → (ws 2 ⬝ₘ j) ⊆ₘ (ws 5 ⬝ₘ j)) ∧
        opairM (succOrdM (emptyM M)) (opairM (opairM (ws 3) (concatHeadTail d (ws 1) (ws 4) (ws 5))) (ws 6)) ∈ₘ ws 7) := by
      have hall : Definable M (fun ws : Fin 8 → M => ∀ j : M, j ∈ₘ ws 1 → (ws 2 ⬝ₘ j) ⊆ₘ (ws 5 ⬝ₘ j)) := by
        have h9 : Definable M (fun zs : Fin 9 → M => zs 8 ∈ₘ zs 1 → (zs 2 ⬝ₘ zs 8) ⊆ₘ (zs 5 ⬝ₘ zs 8)) :=
          (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![8, 1]) Def2.mem)).imp
            ((def_let2 defFn2_appM 2 8 (def_let2 defFn2_appM 5 8
              (Definable.reindex (g := ![9, 10]) def2_subM))).iff_of_equiv fun zs => by simp [Fin.snoc]; rfl)
        exact (Definable.all h9).iff_of_equiv fun ws => by simp only [Fin.snoc]; rfl
      have hmem : Definable M (fun ws : Fin 8 → M =>
          opairM (succOrdM (emptyM M)) (opairM (opairM (ws 3) (concatHeadTail d (ws 1) (ws 4) (ws 5))) (ws 6)) ∈ₘ ws 7) :=
        (Definable.ex ((Definable.reindex (g := ![1, 4, 5, 8]) hcht).and
          (def_let2 defFn2_opairM 3 8
            (def_let2 defFn2_opairM 9 6
              (def_letC (succOrdM (emptyM M))
                (def_let2 defFn2_opairM 11 10 (Definable.reindex (g := ![12, 7]) Def2.mem))))))).iff_of_equiv fun ws => by
          simp [Fin.snoc]; rfl
      exact hall.and hmem
    have h8_b2 : Definable M (fun ws : Fin 8 → M =>
        ws 6 = emptyM M ∧ ∃ j : M, j ∈ₘ ws 1 ∧ ∃ a : M, a ∈ₘ domM (ws 5 ⬝ₘ j) ∧ a ∈ₘ domM (ws 2 ⬝ₘ j) ∧
          ((ws 5 ⬝ₘ j) ⬝ₘ a) ≠ ((ws 2 ⬝ₘ j) ⬝ₘ a)) := by
      -- Only 3 variables `(n, qT, v)`!
      have h3 : Definable M (fun as : Fin 3 → M =>
          ∃ j : M, j ∈ₘ as 0 ∧ ∃ a : M, a ∈ₘ domM (as 2 ⬝ₘ j) ∧ a ∈ₘ domM (as 1 ⬝ₘ j) ∧
            ((as 2 ⬝ₘ j) ⬝ₘ a) ≠ ((as 1 ⬝ₘ j) ⬝ₘ a)) := by
        have h5 : Definable M (fun bs : Fin 5 → M =>
            bs 4 ∈ₘ domM (bs 2 ⬝ₘ bs 3) ∧ bs 4 ∈ₘ domM (bs 1 ⬝ₘ bs 3) ∧ ((bs 2 ⬝ₘ bs 3) ⬝ₘ bs 4) ≠ ((bs 1 ⬝ₘ bs 3) ⬝ₘ bs 4)) :=
          (def_let2 defFn2_appM 2 3
            (def_let2 defFn2_appM 1 3
              (def_let1 defFn1_domM 5
                (def_let1 defFn1_domM 6
                  (def_let2 defFn2_appM 5 4
                    (def_let2 defFn2_appM 6 4
                      ((Definable.reindex (g := ![4, 7]) Def2.mem).and
                        ((Definable.reindex (g := ![4, 8]) Def2.mem).and
                          (Definable.reindex (g := ![9, 10]) Def2.eq).not)))))))).iff_of_equiv fun bs => by
            simp [Fin.snoc]; rfl
        have h4 : Definable M (fun bs : Fin 4 → M =>
            bs 3 ∈ₘ bs 0 ∧ ∃ a : M, a ∈ₘ domM (bs 2 ⬝ₘ bs 3) ∧ a ∈ₘ domM (bs 1 ⬝ₘ bs 3) ∧
              ((bs 2 ⬝ₘ bs 3) ⬝ₘ a) ≠ ((bs 1 ⬝ₘ bs 3) ⬝ₘ a)) :=
          (Definable.iff_of_equiv (fun bs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
            ((Definable.ex h5).iff_of_equiv fun bs => by simp only [Fin.snoc]; rfl)
        exact (Definable.ex h4).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
      exact (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![6]) (Def1.eq_const (emptyM M)))).and
        (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![1, 2, 5]) h3))
    exact (def_let1 defFn1_ranM 0
      (def_let1 defFn1_cardM 2
        (def_let1 hqTail_def 0
          (def_let1 (DefFn1.comp defFn1_fstM defFn1_fstM) 1
            (def_let1 (DefFn1.comp defFn1_fstM (DefFn1.comp defFn1_sndM defFn1_fstM)) 1
              (def_let1 (DefFn1.comp defFn1_fstM (DefFn1.comp defFn1_sndM defFn1_sndM)) 1
                (def_let1 defFn1_sndM 1
                  (def_let1 hSfn_def 2
                    (Definable.reindex (g := ![2, 3, 4, 5, 6, 7, 8, 9]) (h8_b1.or h8_b2)))))))))).iff_of_equiv fun xs => by
      simp [Fin.snoc, decPred]
  let DecAmb : M → M := fun γ =>
    (finSubM (topOf (ranM γ)) ×ₘ (ℙ_cone.P ×ₘ funsM (cardM (ranM γ)) (colAllM κ))) ×ₘ natToM M 2
  have hDecAmb_def : DefFn1 M DecAmb :=
    (def_let1 (DefFn1.comp defFn1_ranM (DefFn1.comp htop_def defFn1_finSubM)) 0
      (def_letC ℙ_cone.P
        (def_let1 (DefFn1.comp defFn1_ranM defFn1_cardM) 0
          (def_letC (colAllM κ)
            (def_let2 defFn2_funsM 4 5
              (def_let2 defFn2_prodM 3 6
                (def_let2 defFn2_prodM 2 7
                  (def_letC (natToM M 2)
                    (def_let2 defFn2_prodM 8 9 (Definable.reindex (g := ![10, 1]) Def2.eq)))))))))).iff_of_equiv fun xs => by
      simp [Fin.snoc, DecAmb]
  let DecM : M → M := fun γ => sepM (DecAmb γ) (Def1.of_def2_left γ hdecPred_def)
  have hDecM_def : DefFn1 M DecM := by
    have h3 : Def3 M (fun γ S p => p ∈ₘ S ↔ p ∈ₘ DecAmb γ ∧ decPred γ p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        (((def_let1 hDecAmb_def 0 (Definable.reindex (g := ![2, 3]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
         (Def3.of_def2_02 hdecPred_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun γ S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [DecM]; rw [mem_sepM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [DecM]; exact mem_sepM _
  -- Helper: given `γ ∈ₘ incTuplesM (succOrdM m) B₁`, `u ∈ₘ ℙ_cone.P`, `v` an `IsTailCond`,
  -- build `concatHeadTail d (succOrdM m) u v` inside `funsM (addM d (succOrdM m)) (colBd (ranM γ))`,
  -- and inside ANY `H₁ ∋ p_γ`, show splicing it onto `q0'` yields an element of `P₂_P'`!
  have hsplice_in_P₂ : ∀ {m γ u v : M} (hm : m ∈ₘ omegaM M) (hγ : γ ∈ₘ incTuplesM (succOrdM m) B₁),
      u ∈ₘ ℙ_base.P → IsTailCond κ d_lam (succOrdM m) γ v →
      concatHeadTail d (succOrdM m) u v ∈ₘ funsM (addM d (succOrdM m)) (colBd (ranM γ)) ∧
      ∀ {H₁ : Set M} (hH₁ : IsGenericFilter ℙ₁ H₁),
        opairM (s ∪ₘ ranM γ) (B₁ \ₘ strictBoundM (ranM γ)) ∈ H₁ →
        ∃ r : ForcingExt ℙ₁ hH₁, r ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩ ∧
          (∀ i : ForcingExt ℙ₁ hH₁, i ∈ₘ embedG ℙ₁ hH₁ (addM d (succOrdM m)) →
            ∀ w : ForcingExt ℙ₁ hH₁, opairM i w ∈ₘ r ↔ opairM i w ∈ₘ embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u v)) ∧
          (∀ i : ForcingExt ℙ₁ hH₁, i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) → ¬ i ∈ₘ embedG ℙ₁ hH₁ (addM d (succOrdM m)) →
            ∀ w : ForcingExt ℙ₁ hH₁, opairM i w ∈ₘ r ↔ opairM i w ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩) := by
    intro m γ u v hm hγ hu hv
    obtain ⟨hran_fin, hcard_ran, hoc_ran⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans hB₁_sub_inacc (sepM_sub _)) hm hγ
    have ht_inacc : ranM γ ∈ₘ finSubM (inaccGtM κ) :=
      mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp hran_fin).1 hB₁_sub_inacc, (mem_finSubM.mp hran_fin).2⟩
    have hoc_st := ordCollapseM_union_lt hκ hs ht_inacc (fun x y hx hy => hall_sA x y hx (hB₁_subA y ((mem_finSubM.mp hran_fin).1 y hy)))
    have hst_inacc : (s ∪ₘ ranM γ) ∈ₘ finSubM (inaccGtM κ) :=
      mem_finSubM.mpr ⟨fun x hx => (mem_unionM.mp hx).elim ((mem_finSubM.mp hs).1 x) ((mem_finSubM.mp ht_inacc).1 x),
        isFiniteM_iff_cardM_mem_omegaM.mpr (hoc_st.1 ▸ hcard_ran ▸ addM_mem_omegaM hd_om (mem_omegaM_succ hm))⟩
    have hγ_inacc : γ ∈ₘ incTuplesM (succOrdM m) (inaccGtM κ) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hB₁_sub_inacc, (mem_incTuplesM.mp hγ).2⟩
    have hu_col : ∀ i : M, i ∈ₘ d → (u ⬝ₘ i) ∈ₘ colBd (ranM γ) := fun i hi => by
      have hc := ((mem_levyBasePoset_iff hκ hs).mp hu).2 i hi
      have hsp := baseCoordLam_spec hκ hs hi
      have hs_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)) (mem_finSubM.mp hs).2
      have hσi_s : (ordCollapseM s ⬝ₘ i) ∈ₘ (s ∪ₘ ranM γ) := mem_unionM.mpr (Or.inl (appM_mem hs_iso.2.1.1.1 hi))
      have hσi_sub : (ordCollapseM s ⬝ₘ i) ⊆ₘ topOf (ranM γ) := (sUnionM_finSub_inacc hκ hst_inacc).2.1 _ hσi_s
      have hσi_ord : IsOrdinalM (ordCollapseM s ⬝ₘ i) :=
        (mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ (appM_mem hs_iso.2.1.1.1 hi))).2.1.1.1.1.1
      have hlam_sub : baseCoordLam s i ⊆ₘ topOf (ranM γ) := subM_trans (hσi_ord.1 _ hsp.2.2.2) hσi_sub
      refine mem_powersetM.mpr fun p hp => ?_
      rcases mem_prodM.mp (hc.1.1 p hp) with ⟨a, ha_dom, w, hw, rfl⟩
      rcases mem_prodM.mp (hc.2.1 a ha_dom) with ⟨α, hα, β, hβ, rfl⟩
      exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hσi_sub α hα, hlam_sub β hβ⟩, hσi_sub w hw⟩
    have hv_col : ∀ j : M, j ∈ₘ succOrdM m → (v ⬝ₘ j) ∈ₘ colBd (ranM γ) := fun j hj => by
      have hc := hv.2 j hj
      have hγj_st : (γ ⬝ₘ j) ∈ₘ (s ∪ₘ ranM γ) :=
        mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨j, opairM_appM_mem (mem_incTuplesM.mp hγ).1 hj⟩))
      have hγj_sub : (γ ⬝ₘ j) ⊆ₘ topOf (ranM γ) := (sUnionM_finSub_inacc hκ hst_inacc).2.1 _ hγj_st
      have hlam_lt := lamTail_lt_entry (fun α hα => by
        rcases mem_ranM.mp hα with ⟨i, hi⟩
        have hαB₁ : α ∈ₘ B₁ := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ).1.1 _ hi)).2
        exact hd_lam.2.2 α (hB₁_sub_inacc α hαB₁) (fun x hx => hall_sA x α hx (hB₁_subA α hαB₁)))
        (mem_omegaM_succ hm) hγ_inacc hj
      have hγj_ord : IsOrdinalM (γ ⬝ₘ j) :=
        (mem_inaccGtM.mp (hB₁_sub_inacc _ (appM_mem (mem_incTuplesM.mp hγ).1 hj))).2.1.1.1.1.1
      have hlam_sub : lamTail d_lam γ j ⊆ₘ topOf (ranM γ) := subM_trans (hγj_ord.1 _ hlam_lt) hγj_sub
      refine mem_powersetM.mpr fun p hp => ?_
      rcases mem_prodM.mp (hc.1.1 p hp) with ⟨a, ha_dom, w, hw, rfl⟩
      rcases mem_prodM.mp (hc.2.1 a ha_dom) with ⟨α, hα, β, hβ, rfl⟩
      exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hγj_sub α hα, hlam_sub β hβ⟩, hγj_sub w hw⟩
    have hu_fn : IsFuncM u d (colBd (ranM γ)) := by
      have h0 := ((mem_levyBasePoset_iff hκ hs).mp hu).1
      refine ⟨fun p hp => ?_, fun i hi => ?_⟩
      · rcases mem_prodM.mp (h0.1 p hp) with ⟨i, hi, c, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hi, appM_eq_of_mem h0 hp ▸ hu_col i hi⟩
      · obtain ⟨c, _, hic, huniq⟩ := h0.2 i hi
        exact ⟨c, appM_eq_of_mem h0 hic ▸ hu_col i hi, hic, huniq⟩
    have hv_fn : IsFuncM v (succOrdM m) (colBd (ranM γ)) := by
      refine ⟨fun p hp => ?_, fun j hj => ?_⟩
      · rcases mem_prodM.mp (hv.1.1 p hp) with ⟨j, hj, c, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hj, appM_eq_of_mem hv.1 hp ▸ hv_col j hj⟩
      · obtain ⟨c, _, hjc, huniq⟩ := hv.1.2 j hj
        exact ⟨c, appM_eq_of_mem hv.1 hjc ▸ hv_col j hj, hjc, huniq⟩
    have hcht_sp := concatHeadTail_isFuncM hd_om (mem_omegaM_succ hm) hu_fn hv_fn
    refine ⟨mem_funsM.mpr hcht_sp.1, fun {H₁} hH₁ hpt_H₁ => ?_⟩
    obtain ⟨hκ_eq, hlc, hq0_in, _, _, _⟩ := hSfn_H₁ hran_fin hH₁ hpt_H₁
    rw [realize_levyCondCharF] at hlc
    have hq0_ch := (hlc (mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩)).mp hq0_in
    let eN := embedG ℙ₁ hH₁ (addM d (succOrdM m))
    let eH := embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u v)
    let q0' := mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩
    let r := eH ∪ₘ restrictM q0' (omegaM (ForcingExt ℙ₁ hH₁) \ₘ eN)
    have hr_lt : ∀ i : ForcingExt ℙ₁ hH₁, i ∈ₘ eN → ∀ w : ForcingExt ℙ₁ hH₁, opairM i w ∈ₘ r ↔ opairM i w ∈ₘ eH := by
      intro i hi w; dsimp only [r]; rw [mem_unionM, mem_restrictM]
      constructor
      · rintro (h | ⟨_, a, ha, b, heq⟩)
        · exact h
        · obtain ⟨rfl, rfl⟩ := opairM_inj heq
          exact ((mem_sdiffM.mp ha).2 hi).elim
      · exact Or.inl
    have hr_ge : ∀ i : ForcingExt ℙ₁ hH₁, i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) → ¬ i ∈ₘ eN →
        ∀ w : ForcingExt ℙ₁ hH₁, opairM i w ∈ₘ r ↔ opairM i w ∈ₘ q0' := by
      intro i hi hni w; dsimp only [r]; rw [mem_unionM, mem_restrictM]
      constructor
      · rintro (h | ⟨hq, _⟩)
        · exfalso; exact hni (opairM_mem_prodM.mp (((embedG_isFuncM ℙ₁ hH₁).mpr hcht_sp.1).1 _ h)).1
        · exact hq
      · intro hq; exact Or.inr ⟨hq, i, mem_sdiffM.mpr ⟨hi, hni⟩, w, rfl⟩
    have hr_in : r ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩ := by
      rw [hlc]
      have heH_fn := (embedG_isFuncM ℙ₁ hH₁).mpr hcht_sp.1
      refine ⟨fun p hp => ?_, fun i hi => ?_, fun i c ki lam hi hic hki hlam => ?_⟩
      · rcases mem_unionM.mp hp with hpH | hpQ
        · rcases mem_prodM.mp (heH_fn.1 p hpH) with ⟨i, hi, w, _, rfl⟩
          have hi_om : i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) := by
            rw [← embedG_omegaM ℙ₁ hH₁]
            rcases (mem_embedG_iff ℙ₁ hH₁ i _).mp hi with ⟨i₀, hi₀, rfl⟩
            exact (embedG_mem_iff ℙ₁ hH₁).mpr (omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i₀ hi₀)
          exact ⟨i, w, hi_om, rfl⟩
        · exact hq0_ch.1 p ((mem_restrictM.mp hpQ).1)
      · by_cases hiN : i ∈ₘ eN
        · obtain ⟨w, _, hiw, huniq⟩ := heH_fn.2 i hiN
          exact ⟨w, (hr_lt i hiN w).mpr hiw, fun w' hw' => huniq w' ((hr_lt i hiN w').mp hw')⟩
        · obtain ⟨w, hiw, huniq⟩ := hq0_ch.2.1 i hi
          exact ⟨w, (hr_ge i hi hiN w).mpr hiw, fun w' hw' => huniq w' ((hr_ge i hi hiN w').mp hw')⟩
      · by_cases hiN : i ∈ₘ eN
        · have hicH : opairM i c ∈ₘ eH := (hr_lt i hiN c).mp hic
          rcases (mem_embedG_iff ℙ₁ hH₁ i _).mp hiN with ⟨i₀, hi₀, rfl⟩
          have hc_eq : c = embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u v ⬝ₘ i₀) :=
            (appM_eq_of_mem heH_fn hicH).symm.trans (embedG_appM ℙ₁ hH₁ hcht_sp.1 hi₀)
          have hst_M₁ := prikrySeqM_of_cond_mem_G hκ hωκ hU hH₁ hpt_H₁
          have hki_eq : ki = embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i₀) := by
            have h1 := hst_M₁.1 i₀ (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi₀)
            rw [← hκ_eq] at h1
            have hκfn := (prikrySeqM_strictInc hκ hωκ hU hH₁).1
            rw [← hκ_eq] at hκfn
            exact (appM_eq_of_mem hκfn hki).symm.trans h1
          have hi₀_om : i₀ ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i₀ hi₀
          have hlam_eq_M : ∃ lam₀ : M, IsRegularCardM lam₀ ∧ lam₀ ∈ₘ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i₀) ∧
              lam = embedG ℙ₁ hH₁ lam₀ ∧
              IsLevyCond lam₀ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i₀) (concatHeadTail d (succOrdM m) u v ⬝ₘ i₀) := by
            have hlam_val : lam = embedG ℙ₁ hH₁
                (if i₀ = emptyM M then succCardM (omegaM M) else succCardM (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ predOrdM i₀)) := by
              rcases hlam with ⟨hi0, rfl⟩ | ⟨j, hj, hisucc, kj, hjkj, hkjlam⟩
              · have hi₀0 : i₀ = emptyM M := eq_emptyM_iff.mpr fun z hz => hi0 (embedG ℙ₁ hH₁ z) ((embedG_mem_iff ℙ₁ hH₁).mpr hz)
                simp only [hi₀0, ↓reduceIte]; exact (prikry_embedG_omega1 hκ hωκ hU hH₁).symm
              · rcases omegaM_eq_zero_or_succ hi₀_om with rfl | ⟨i', hi', rfl⟩
                · exfalso; exact notMem_emptyM j (by
                    have h := (hisucc j).mpr (Or.inr rfl)
                    rwa [embedG_emptyM ℙ₁ hH₁] at h)
                · have hj_eq : j = embedG ℙ₁ hH₁ i' := by
                    have h1 : ∀ z, z ∈ₘ embedG ℙ₁ hH₁ (succOrdM i') ↔ z ∈ₘ succOrdM j := fun z =>
                      (hisucc z).trans (or_comm.trans mem_succOrdM.symm)
                    have h2 : embedG ℙ₁ hH₁ (succOrdM i') = succOrdM j := extM h1
                    rw [embedG_succOrdM] at h2
                    exact (succOrdM_inj ((embedG_isOrdinalM ℙ₁ hH₁).mpr (isOrdinalM_mem omegaM_isOrdinal hi'))
                      (isOrdinalM_mem omegaM_isOrdinal hj) h2).symm
                  subst hj_eq
                  have hi'_st : i' ∈ₘ cardM (s ∪ₘ ranM γ) :=
                    (isOrdinalM_mem omegaM_isOrdinal (hoc_st.1 ▸ hcard_ran ▸ addM_mem_omegaM hd_om (mem_omegaM_succ hm))).1
                      _ (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi₀) _ (mem_succOrdM.mpr (Or.inl rfl))
                  have hkj_eq : kj = embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i') := by
                    have h1 := hst_M₁.1 i' hi'_st
                    rw [← hκ_eq] at h1
                    have hκfn := (prikrySeqM_strictInc hκ hωκ hU hH₁).1
                    rw [← hκ_eq] at hκfn
                    exact (appM_eq_of_mem hκfn hjkj).symm.trans h1
                  rw [hkj_eq] at hkjlam
                  have hst_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hst_inacc).1 (sepM_sub _)) (mem_finSubM.mp hst_inacc).2
                  have hki'_in := (mem_finSubM.mp hst_inacc).1 _ (appM_mem hst_iso.2.1.1.1 hi'_st)
                  have hlam' : lam = embedG ℙ₁ hH₁ (succCardM (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i')) := by
                    have hfn := (embedG_isFuncM ℙ₁ hH₁).mpr (succCardFnM_spec hκ_inacc).1
                    have h1 := (appM_eq_of_mem hfn hkjlam).symm.trans (embedG_appM ℙ₁ hH₁ (succCardFnM_spec hκ_inacc).1 hki'_in)
                    rwa [(succCardFnM_spec hκ_inacc).2 _ hki'_in] at h1
                  have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
                  simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi')]; exact hlam'
            by_cases hid : i₀ ∈ₘ d
            · have hsp := baseCoordLam_spec hκ hs hid
              have hlam_eq_b : (if i₀ = emptyM M then succCardM (omegaM M) else succCardM (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ predOrdM i₀)) =
                  baseCoordLam s i₀ := by
                dsimp only [baseCoordLam]
                rcases omegaM_eq_zero_or_succ hi₀_om with rfl | ⟨i', hi', rfl⟩
                · simp
                · have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
                  have hi'_d : i' ∈ₘ d := (isOrdinalM_mem omegaM_isOrdinal hd_om).1 _ hid _ (mem_succOrdM.mpr (Or.inl rfl))
                  simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi'), hoc_st.2.1 i' hi'_d]
              refine ⟨baseCoordLam s i₀, hsp.1, hoc_st.2.1 i₀ hid ▸ hsp.2.2.2, hlam_eq_b ▸ hlam_val, ?_⟩
              rw [hoc_st.2.1 i₀ hid, hcht_sp.2.1 i₀ hid]
              exact ((mem_levyBasePoset_iff hκ hs).mp hu).2 i₀ hid
            · have hd_le : d ⊆ₘ i₀ := by
                rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd_om) (isOrdinalM_mem omegaM_isOrdinal hi₀_om) with h | h | h
                · exact (isOrdinalM_mem omegaM_isOrdinal hi₀_om).1 _ h
                · rw [h]; exact subM_refl _
                · exact (hid h).elim
              obtain ⟨j, hj_om, rfl⟩ := exists_addM_eq hd_om hi₀_om hd_le
              have hj_sm : j ∈ₘ succOrdM m := by
                rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with h | h | h
                · exact h
                · rw [h] at hi₀; exact (mem_irreflM _ hi₀).elim
                · exact (mem_asymmM hi₀ (addM_strict_mono_right hd_om (mem_omegaM_succ hm) hj_om h)).elim
              have hlam_eq_t : (if addM d j = emptyM M then succCardM (omegaM M) else succCardM (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ predOrdM (addM d j))) =
                  lamTail d_lam γ j := by
                dsimp only [lamTail, d_lam, baseLam]
                rcases omegaM_eq_zero_or_succ hj_om with rfl | ⟨j', hj', rfl⟩
                · rw [addM_zero]; simp only [↓reduceIte]
                  rcases omegaM_eq_zero_or_succ hd_om with hd0 | ⟨d', hd', hds⟩
                  · dsimp only [d] at hd0 ⊢; simp [hd0]
                  · dsimp only [d] at hds ⊢
                    have hne : cardM s ≠ emptyM M := fun h => notMem_emptyM d' (h ▸ hds ▸ mem_succOrdM.mpr (Or.inl rfl))
                    simp only [hne, ↓reduceIte]
                    rw [hds, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd'), hoc_st.2.1 d' (hds ▸ mem_succOrdM.mpr (Or.inl rfl))]
                · have hjne : succOrdM j' ≠ emptyM M := fun h => notMem_emptyM j' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
                  have hdjne : addM d (succOrdM j') ≠ emptyM M := fun h => by
                    rw [addM_succ d hj'] at h; exact notMem_emptyM _ (h ▸ mem_succOrdM.mpr (Or.inl rfl))
                  simp only [hjne, hdjne, ↓reduceIte]
                  rw [addM_succ d hj', predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal (addM_mem_omegaM hd_om hj')),
                      predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hj'),
                      hoc_st.2.2 j' (hcard_ran.symm ▸ (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 _ hj_sm _ (mem_succOrdM.mpr (Or.inl rfl))),
                      hoc_ran]
              have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hm) hγ_inacc hj_sm
              have hlam_lt := lamTail_lt_entry (fun α hα => by
                rcases mem_ranM.mp hα with ⟨l, hl⟩
                have hαB₁ : α ∈ₘ B₁ := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ).1.1 _ hl)).2
                exact hd_lam.2.2 α (hB₁_sub_inacc α hαB₁) (fun x hx => hall_sA x α hx (hB₁_subA α hαB₁)))
                (mem_omegaM_succ hm) hγ_inacc hj_sm
              have hkap_eq : (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ addM d j) = (γ ⬝ₘ j) := by
                rw [hoc_st.2.2 j (hcard_ran.symm ▸ hj_sm), hoc_ran]
              refine ⟨lamTail d_lam γ j, hlam_reg, hkap_eq ▸ hlam_lt, hlam_eq_t ▸ hlam_val, ?_⟩
              rw [hkap_eq, hcht_sp.2.2 j hj_sm]; exact hv.2 j hj_sm
          obtain ⟨lam₀, hlam₀_reg, hlam₀_lt, rfl, hc_levy⟩ := hlam_eq_M
          have hst_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hst_inacc).1 (sepM_sub _)) (mem_finSubM.mp hst_inacc).2
          have hkap_in := mem_inaccGtM.mp ((mem_finSubM.mp hst_inacc).1 _ (appM_mem hst_iso.2.1.1.1 (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi₀)))
          have hlamE : IsInfCardinalM (embedG ℙ₁ hH₁ lam₀) :=
            ⟨prikry_preserves_cardinals hκ hωκ hU hH₁ hlam₀_reg.1.1,
             by rw [← embedG_omegaM ℙ₁ hH₁]; exact (embedG_subM ℙ₁ hH₁).mpr hlam₀_reg.1.2⟩
          have hkapE : IsOrdinalM (embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i₀)) :=
            (embedG_isOrdinalM ℙ₁ hH₁).mpr hkap_in.2.1.1.1.1.1
          rw [hc_eq, hki_eq]
          exact (isLevyCond_iff_realize hlamE hkapE).mp
            ((prikry_embedG_isLevyCond hκ hωκ hU hH₁ hlam₀_reg.1 (hκ.1.1.1 _ hkap_in.1 _ hlam₀_lt)
              hkap_in.2.1.1.1.1.1 hkap_in.1).mpr hc_levy)
        · exact hq0_ch.2.2 i c ki lam hi ((hr_ge i hi hiN c).mp hic) hki hlam
    exact ⟨r, hr_in, hr_lt, hr_ge⟩
  -- Now finish `hDecM_dense` and `hDecM_down` cleanly using `hsplice_in_P₂`!
  have hDecM_dense : ∀ m γ x_set u v : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) B_q →
      x_set ∈ₘ finSubM (γ ⬝ₘ m) → u ∈ₘ ℙ_cone.P → IsTailCond κ d_lam (succOrdM m) γ v →
      ∃ u' v' c : M, u' ∈ₘ ℙ_cone.P ∧ ple ℙ_cone u' u ∧
        IsTailCond κ d_lam (succOrdM m) γ v' ∧
        (∀ j : M, j ∈ₘ succOrdM m → (v ⬝ₘ j) ⊆ₘ (v' ⬝ₘ j)) ∧
        c ∈ₘ natToM M 2 ∧ opairM (opairM x_set (opairM u' v')) c ∈ₘ DecM γ := by
    intro m γ x_set u v hm hγ hx_set hu hv
    have hγ_B₁ : γ ∈ₘ incTuplesM (succOrdM m) B₁ :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hBq_subB₁, (mem_incTuplesM.mp hγ).2⟩
    have hγ_inacc : γ ∈ₘ incTuplesM (succOrdM m) (inaccGtM κ) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ_B₁).1 hB₁_sub_inacc, (mem_incTuplesM.mp hγ_B₁).2⟩
    obtain ⟨hran_fin, hcard_ran, hoc_ran⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans hB₁_sub_inacc (sepM_sub _)) hm hγ_B₁
    have hqT_sp := hqTail_cond m γ hm hγ_B₁
    have htop_γ : (γ ⬝ₘ m) ⊆ₘ topOf (ranM γ) := fun z hz =>
      mem_sUnionM.mpr ⟨γ ⬝ₘ m, mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨m, opairM_appM_mem (mem_incTuplesM.mp hγ_B₁).1 (mem_succOrdM.mpr (Or.inl rfl))⟩)), hz⟩
    have hx_top : x_set ∈ₘ finSubM (topOf (ranM γ)) :=
      mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp hx_set).1 htop_γ, (mem_finSubM.mp hx_set).2⟩
    by_cases hinc : ∃ j : M, j ∈ₘ succOrdM m ∧ ∃ a : M, a ∈ₘ domM (v ⬝ₘ j) ∧ a ∈ₘ domM (qTail γ ⬝ₘ j) ∧
        ((v ⬝ₘ j) ⬝ₘ a) ≠ ((qTail γ ⬝ₘ j) ⬝ₘ a)
    · have h0_in_2 : emptyM M ∈ₘ natToM M 2 :=
        mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
      refine ⟨u, v, emptyM M, hu, ℙ_cone.refl u hu, hv, fun _ _ => subM_refl _,
        h0_in_2, (mem_sepM _).mpr ⟨?_, ?_⟩⟩
      · refine opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hx_top, opairM_mem_prodM.mpr ⟨hu, ?_⟩⟩, h0_in_2⟩
        rw [hcard_ran]; exact mem_funsM.mpr hv.1
      · dsimp only [decPred]
        rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran]
        exact Or.inr ⟨rfl, hinc⟩
    · push Not at hinc
      let v1Fn : M → M := fun j => (v ⬝ₘ j) ∪ₘ (qTail γ ⬝ₘ j)
      have hv1_def : DefFn1 M v1Fn :=
        (def_let1 (DefFn2.fix_left defFn2_appM v) 0
          (def_let1 (DefFn2.fix_left defFn2_appM (qTail γ)) 0
            (def_let2 defFn2_unionM 2 3 (Definable.reindex (g := ![4, 1]) Def2.eq)))).iff_of_equiv fun xs => by
          simp [Fin.snoc, v1Fn]
      have hv1_cond : ∀ j : M, j ∈ₘ succOrdM m → IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) (v1Fn j) := fun j hj => by
        have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hm) hγ_inacc hj
        have h1 := levyCol_union_compat hlam_reg.1
          ((mem_levyColPoset_iff hlam_reg.1).mpr (hv.2 j hj))
          ((mem_levyColPoset_iff hlam_reg.1).mpr (hqT_sp.1.2 j hj)) (hinc j hj)
        exact (mem_levyColPoset_iff hlam_reg.1).mp h1.1
      have hv1_col : ∀ j : M, j ∈ₘ succOrdM m → v1Fn j ∈ₘ colAllM κ := fun j hj => by
        have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hm) hγ_inacc hj
        have hlam_lt := lamTail_lt_entry (fun α hα => by
          rcases mem_ranM.mp hα with ⟨i, hi⟩
          have hαB₁ : α ∈ₘ B₁ := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ_B₁).1.1 _ hi)).2
          exact hd_lam.2.2 α (hB₁_sub_inacc α hαB₁) (fun x hx => hall_sA x α hx (hB₁_subA α hαB₁)))
          (mem_omegaM_succ hm) hγ_inacc hj
        have hγj_in := mem_inaccGtM.mp (hB₁_sub_inacc _ (appM_mem (mem_incTuplesM.mp hγ_B₁).1 hj))
        exact levyCond_mem_colAllM hκ hlam_reg.1 hγj_in.2.1 hγj_in.1 hlam_lt (hv1_cond j hj)
      let v₁ := mkFuncM (succOrdM m) hv1_def
      have hv₁_tc : IsTailCond κ d_lam (succOrdM m) γ v₁ :=
        ⟨isFuncM_mkFuncM hv1_def hv1_col, fun j hj => by rw [appM_mkFuncM hv1_def hv1_col hj]; exact hv1_cond j hj⟩
      have hv₁_app : ∀ j : M, j ∈ₘ succOrdM m → (v₁ ⬝ₘ j) = ((v ⬝ₘ j) ∪ₘ (qTail γ ⬝ₘ j)) := fun j hj =>
        appM_mkFuncM hv1_def hv1_col hj
      -- Take ONE generic filter `H₁` containing `p_γ := opairM (s ∪ₘ ranM γ) (B₁ \ₘ strictBoundM (ranM γ))`,
      -- apply `noTailDenseF` at index `addM d m`, pull `(u', v', c)` back to `M` via `prikry_isLevyCond_in_ground`!
      obtain ⟨hpγ_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P hran_fin
      obtain ⟨H₁, hpγ_H₁, hH₁⟩ := exists_generic_filter ℙ₁ hpγ_P
      obtain ⟨hκ_eq, hlc, hq0_in, hntd, _, hSfn_iff⟩ := hSfn_H₁ hran_fin hH₁ hpγ_H₁
      have hu_base : u ∈ₘ ℙ_base.P := ((mem_conePoset_iff ℙ_base hu_init_P).mp hu).1
      have hu_le_u0 : ple ℙ_base u u_init := ((mem_conePoset_iff ℙ_base hu_init_P).mp hu).2
      obtain ⟨hcht_mem, hspl⟩ := hsplice_in_P₂ hm hγ_B₁ hu_base hv₁_tc
      obtain ⟨r_u, hr_u_P₂, hr_u_lt, hr_u_ge⟩ := hspl hH₁ hpγ_H₁
      -- Check `r_u` extends `q0'` on ALL coordinates and agrees with `q0'` above `addM d m`!
      rw [realize_levyCondCharF] at hlc
      have hq0_ch := (hlc (mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩)).mp hq0_in
      have hru_ch := (hlc r_u).mp hr_u_P₂
      have hdm_om : addM d m ∈ₘ omegaM M := addM_mem_omegaM hd_om hm
      have hadd_succ : addM d (succOrdM m) = succOrdM (addM d m) := addM_succ d hm
      have hlt_iff : ∀ i : ForcingExt ℙ₁ hH₁,
          i ∈ₘ embedG ℙ₁ hH₁ (addM d (succOrdM m)) ↔ (i ∈ₘ embedG ℙ₁ hH₁ (addM d m) ∨ i = embedG ℙ₁ hH₁ (addM d m)) := by
        intro i; rw [hadd_succ, embedG_succOrdM, mem_succOrdM, or_comm]
      have hq0_le_ru : ∀ i c₁ c₂ : ForcingExt ℙ₁ hH₁, i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) →
          opairM i c₁ ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ → opairM i c₂ ∈ₘ r_u → c₁ ⊆ₘ c₂ := by
        intro i c₁ c₂ hi h1 h2
        by_cases hiN : i ∈ₘ embedG ℙ₁ hH₁ (addM d (succOrdM m))
        · rcases (mem_embedG_iff ℙ₁ hH₁ i _).mp hiN with ⟨i₀, hi₀, rfl⟩
          have hqH := hqHead_spec hran_fin
          have hqH_mem := opairM_appM_mem hqH.1 (hcard_ran.symm ▸ hi₀)
          have hmt := (mem_sepM _).mp hqH_mem
          have hpa : opairM (emptyM M) (opairM i₀ (qHead (ranM γ) ⬝ₘ i₀)) ∈ₘ Xfn (ranM γ) :=
            mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hmt.1⟩))
          have hq0_c : opairM (embedG ℙ₁ hH₁ i₀) (embedG ℙ₁ hH₁ (qHead (ranM γ) ⬝ₘ i₀)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ := by
            rcases (hSfn_iff _ hpa).mp hmt.2 with ⟨_, h⟩ | ⟨h01, _⟩
            · rwa [sndM_opairM, embedG_opairM] at h
            · rw [fstM_opairM] at h01; exact (notMem_emptyM _ (h01 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
          obtain ⟨_, _, huniq⟩ := hq0_ch.2.1 (embedG ℙ₁ hH₁ i₀) hi
          have hc₁_eq : c₁ = embedG ℙ₁ hH₁ (qHead (ranM γ) ⬝ₘ i₀) := (huniq _ h1).trans (huniq _ hq0_c).symm
          have hcht_fn := mem_funsM.mp hcht_mem
          have hc₂_eq : c₂ = embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u v₁ ⬝ₘ i₀) :=
            (appM_eq_of_mem ((embedG_isFuncM ℙ₁ hH₁).mpr hcht_fn) ((hr_u_lt _ hiN c₂).mp h2)).symm.trans
              (embedG_appM ℙ₁ hH₁ hcht_fn hi₀)
          rw [hc₁_eq, hc₂_eq, embedG_subM ℙ₁ hH₁]
          by_cases hid : i₀ ∈ₘ d
          · rw [hqHead_eq_uinit hran_fin i₀ hid]
            have hcht_i : (concatHeadTail d (succOrdM m) u v₁ ⬝ₘ i₀) = (u ⬝ₘ i₀) :=
              appM_eq_of_mem hcht_fn (mem_concatHeadTail.mpr (Or.inl (opairM_appM_mem ((mem_levyBasePoset_iff hκ hs).mp hu_base).1 hid)))
            rw [hcht_i]
            exact ((ple_levyBasePoset_iff hκ hs hu_base hu_init_P).mp hu_le_u0) i₀ hid
          · have hi₀_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i₀ hi₀
            have hd_le : d ⊆ₘ i₀ := by
              rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd_om) (isOrdinalM_mem omegaM_isOrdinal hi₀_om) with h | h | h
              · exact (isOrdinalM_mem omegaM_isOrdinal hi₀_om).1 _ h
              · rw [h]; exact subM_refl _
              · exact (hid h).elim
            obtain ⟨j, hj_om, rfl⟩ := exists_addM_eq hd_om hi₀_om hd_le
            have hj_sm : j ∈ₘ succOrdM m := by
              rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with h | h | h
              · exact h
              · rw [h] at hi₀; exact (mem_irreflM _ hi₀).elim
              · exact (mem_asymmM hi₀ (addM_strict_mono_right hd_om (mem_omegaM_succ hm) hj_om h)).elim
            rw [← hqT_sp.2 j hj_sm]
            have hcht_j : (concatHeadTail d (succOrdM m) u v₁ ⬝ₘ addM d j) = (v₁ ⬝ₘ j) :=
              appM_eq_of_mem hcht_fn (mem_concatHeadTail.mpr (Or.inr ⟨j, hj_sm, rfl⟩))
            rw [hcht_j, hv₁_app j hj_sm]
            exact fun z hz => mem_unionM.mpr (Or.inr hz)
        · have h2' := (hr_u_ge i hi hiN c₂).mp h2
          obtain ⟨_, _, huniq⟩ := hq0_ch.2.1 i hi
          rw [(huniq _ h1).trans (huniq _ h2').symm]; exact subM_refl _
      -- Apply `noTailDenseF` at `embedG (addM d m)`!
      rw [realize_noTailDenseF] at hntd
      have hdm_omE : embedG ℙ₁ hH₁ (addM d m) ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) :=
        embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hdm_om
      have hst_M₁ := prikrySeqM_of_cond_mem_G hκ hωκ hU hH₁ hpγ_H₁
      have ht_inacc : ranM γ ∈ₘ finSubM (inaccGtM κ) :=
        mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp hran_fin).1 hB₁_sub_inacc, (mem_finSubM.mp hran_fin).2⟩
      have hoc_st := ordCollapseM_union_lt hκ hs ht_inacc (fun x y hx hy => hall_sA x y hx (hB₁_subA y ((mem_finSubM.mp hran_fin).1 y hy)))
      have hkm_eq : opairM (embedG ℙ₁ hH₁ (addM d m)) (embedG ℙ₁ hH₁ (γ ⬝ₘ m)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩ := by
        have h1 := hst_M₁.1 (addM d m) (hoc_st.1.symm ▸ hcard_ran.symm ▸ addM_strict_mono_right hd_om hm (mem_omegaM_succ hm) (mem_succOrdM.mpr (Or.inl rfl)))
        rw [hoc_st.2.2 m (hcard_ran.symm ▸ mem_succOrdM.mpr (Or.inl rfl)), hoc_ran, ← hκ_eq] at h1
        rw [← h1, hκ_eq]; exact opairM_appM_mem (prikrySeqM_strictInc hκ hωκ hU hH₁).1 hdm_omE
      have hx_finE : embedG ℙ₁ hH₁ x_set ⊆ₘ embedG ℙ₁ hH₁ (γ ⬝ₘ m) ∧
          ∃ n : ForcingExt ℙ₁ hH₁, n ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) ∧
            ∃ g : ForcingExt ℙ₁ hH₁, IsFuncM g n (embedG ℙ₁ hH₁ x_set) ∧
              ∀ y : ForcingExt ℙ₁ hH₁, y ∈ₘ embedG ℙ₁ hH₁ x_set → ∃ j : ForcingExt ℙ₁ hH₁, j ∈ₘ n ∧ opairM j y ∈ₘ g := by
        obtain ⟨hxsub, hxfin⟩ := mem_finSubM.mp hx_set
        obtain ⟨g, hgbij⟩ := cardM_cardEq x_set
        refine ⟨(embedG_subM ℙ₁ hH₁).mpr hxsub, embedG ℙ₁ hH₁ (cardM x_set),
          embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (isFiniteM_iff_cardM_mem_omegaM.mp hxfin),
          embedG ℙ₁ hH₁ g, (embedG_isFuncM ℙ₁ hH₁).mpr hgbij.1.1, fun y hy => ?_⟩
        rcases (mem_embedG_iff ℙ₁ hH₁ y x_set).mp hy with ⟨y₀, hy₀, rfl⟩
        obtain ⟨j₀, hj₀, hgj₀⟩ := hgbij.2 y₀ hy₀
        exact ⟨embedG ℙ₁ hH₁ j₀, (embedG_mem_iff ℙ₁ hH₁).mpr hj₀,
               embedG_opairM ℙ₁ hH₁ j₀ y₀ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (hgj₀ ▸ opairM_appM_mem hgbij.1.1 hj₀)⟩
      obtain ⟨r', hr'_P₂, c_ext, hc_2, hru_le_r', hr'_tail, hr'_dec⟩ :=
        hntd (embedG ℙ₁ hH₁ (addM d m)) (embedG ℙ₁ hH₁ (γ ⬝ₘ m)) hdm_omE hkm_eq
          (embedG ℙ₁ hH₁ x_set) hx_finE r_u hr_u_P₂ hq0_le_ru
          (fun i hi hnot w => hr_u_ge i hi (fun hin => hnot ((hlt_iff i).mp hin)) w)
      -- Pull `c_ext` and `r' ↾ embedG (addM d (succOrdM m))` back into `M` via `prikry_no_new_bounded_func`!
      have hc_2' : c_ext ∈ₘ embedG ℙ₁ hH₁ (natToM M 2) := by
        simpa only [natToM, embedG_succOrdM, embedG_emptyM] using hc_2
      rcases (mem_embedG_iff ℙ₁ hH₁ c_ext (natToM M 2)).mp hc_2' with ⟨c, hc_M, rfl⟩
      have hr'_ch := (hlc r').mp hr'_P₂
      have hst_inacc : (s ∪ₘ ranM γ) ∈ₘ finSubM (inaccGtM κ) :=
        mem_finSubM.mpr ⟨fun x hx => (mem_unionM.mp hx).elim ((mem_finSubM.mp hs).1 x) ((mem_finSubM.mp ht_inacc).1 x),
          isFiniteM_iff_cardM_mem_omegaM.mpr (hoc_st.1 ▸ hcard_ran ▸ addM_mem_omegaM hd_om (mem_omegaM_succ hm))⟩
      have hr'_coord_M : ∀ i : M, i ∈ₘ addM d (succOrdM m) →
          ∃ w : M, w ∈ₘ colBd (ranM γ) ∧ opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ w) ∈ₘ r' ∧
            (i ∈ₘ d → IsLevyCond (baseCoordLam s i) (ordCollapseM s ⬝ₘ i) w ∧ (u ⬝ₘ i) ⊆ₘ w) ∧
            (∀ j : M, j ∈ₘ succOrdM m → i = addM d j →
              IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) w ∧ (v₁ ⬝ₘ j) ⊆ₘ w) := by
        intro i hi
        have hi_om : i ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i hi
        have hi_omE : embedG ℙ₁ hH₁ i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) :=
          embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hi_om
        obtain ⟨w_ext, hw_mem, _⟩ := hr'_ch.2.1 (embedG ℙ₁ hH₁ i) hi_omE
        have hst_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hst_inacc).1 (sepM_sub _)) (mem_finSubM.mp hst_inacc).2
        have hkap_st : (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i) ∈ₘ (s ∪ₘ ranM γ) := appM_mem hst_iso.2.1.1.1 (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi)
        have hkap_in := mem_inaccGtM.mp ((mem_finSubM.mp hst_inacc).1 _ hkap_st)
        let lam := if i = emptyM M then succCardM (omegaM M) else succCardM (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ predOrdM i)
        have hlam_reg : IsRegularCardM lam ∧ lam ∈ₘ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i) := by
          dsimp only [lam]
          rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
          · simp only [↓reduceIte]
            exact ⟨succCardM_isRegular ⟨omegaM_isCardinal, subM_refl _⟩, hkap_in.2.2⟩
          · have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
            simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi')]
            have hi'_st : i' ∈ₘ cardM (s ∪ₘ ranM γ) :=
              (isOrdinalM_mem omegaM_isOrdinal (hoc_st.1 ▸ hcard_ran ▸ addM_mem_omegaM hd_om (mem_omegaM_succ hm))).1
                _ (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi) _ (mem_succOrdM.mpr (Or.inl rfl))
            have hki'_in := mem_inaccGtM.mp ((mem_finSubM.mp hst_inacc).1 _ (appM_mem hst_iso.2.1.1.1 hi'_st))
            have hlt := (hst_iso.2.2 i' (succOrdM i') hi'_st (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi)).mp (mem_succOrdM.mpr (Or.inl rfl))
            exact ⟨succCardM_isRegular hki'_in.2.1.1.1, succCardM_mem_inacc hkap_in.2.1 hki'_in.2.1.1.1.1 hlt⟩
        have hκi_mem : opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩ := by
          have h1 := hst_M₁.1 i (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi)
          rw [hκ_eq, ← h1]; exact opairM_appM_mem (prikrySeqM_strictInc hκ hωκ hU hH₁).1 hi_omE
        have hisLam : ((∀ z : ForcingExt ℙ₁ hH₁, ¬ z ∈ₘ embedG ℙ₁ hH₁ i) ∧ embedG ℙ₁ hH₁ lam = succCardM (omegaM (ForcingExt ℙ₁ hH₁))) ∨
            (∃ j : ForcingExt ℙ₁ hH₁, j ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) ∧
              (∀ z : ForcingExt ℙ₁ hH₁, z ∈ₘ embedG ℙ₁ hH₁ i ↔ z ∈ₘ j ∨ z = j) ∧
              ∃ kj : ForcingExt ℙ₁ hH₁, opairM j kj ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_κ, hτ_κ⟩ ∧
                opairM kj (embedG ℙ₁ hH₁ lam) ∈ₘ embedG ℙ₁ hH₁ (succCardFnM κ)) := by
          rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
          · left; dsimp only [lam]; simp only [↓reduceIte]
            rw [embedG_emptyM ℙ₁ hH₁, prikry_embedG_omega1 hκ hωκ hU hH₁]; exact ⟨notMem_emptyM, rfl⟩
          · right
            have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
            have hi'_st : i' ∈ₘ cardM (s ∪ₘ ranM γ) :=
              (isOrdinalM_mem omegaM_isOrdinal (hoc_st.1 ▸ hcard_ran ▸ addM_mem_omegaM hd_om (mem_omegaM_succ hm))).1
                _ (hoc_st.1.symm ▸ hcard_ran.symm ▸ hi) _ (mem_succOrdM.mpr (Or.inl rfl))
            have hki'_in := (mem_finSubM.mp hst_inacc).1 _ (appM_mem hst_iso.2.1.1.1 hi'_st)
            refine ⟨embedG ℙ₁ hH₁ i', embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hi',
              fun z => by rw [embedG_succOrdM, mem_succOrdM, or_comm],
              embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i'), ?_, ?_⟩
            · have h1 := hst_M₁.1 i' hi'_st; rw [hκ_eq, ← h1]
              exact opairM_appM_mem (prikrySeqM_strictInc hκ hωκ hU hH₁).1 (embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hi')
            · dsimp only [lam]; simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi')]
              rw [← (succCardFnM_spec hκ_inacc).2 _ hki'_in, ← embedG_opairM ℙ₁ hH₁]
              exact (embedG_mem_iff ℙ₁ hH₁).mpr (opairM_appM_mem (succCardFnM_spec hκ_inacc).1 hki'_in)
        have hlamE : IsInfCardinalM (embedG ℙ₁ hH₁ lam) :=
          ⟨prikry_preserves_cardinals hκ hωκ hU hH₁ hlam_reg.1.1.1,
           by rw [← embedG_omegaM ℙ₁ hH₁]; exact (embedG_subM ℙ₁ hH₁).mpr hlam_reg.1.1.2⟩
        have hkapE : IsOrdinalM (embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i)) :=
          (embedG_isOrdinalM ℙ₁ hH₁).mpr hkap_in.2.1.1.1.1.1
        have hw_levyE : IsLevyCond (embedG ℙ₁ hH₁ lam) (embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i)) w_ext :=
          (isLevyCond_iff_realize hlamE hkapE).mpr
            (hr'_ch.2.2 (embedG ℙ₁ hH₁ i) w_ext (embedG ℙ₁ hH₁ (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i))
              (embedG ℙ₁ hH₁ lam) hi_omE hw_mem hκi_mem hisLam)
        obtain ⟨w, hw_levy, rfl⟩ := prikry_isLevyCond_in_ground hκ hωκ hU hH₁
          hlam_reg.1.1 (hκ.1.1.1 _ hkap_in.1 _ hlam_reg.2) hkap_in.2.1.1.1.1.1 hkap_in.1 hw_levyE
        have hw_bd : w ∈ₘ colBd (ranM γ) := by
          have hkap_sub : (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ i) ⊆ₘ topOf (ranM γ) :=
            (sUnionM_finSub_inacc hκ hst_inacc).2.1 _ hkap_st
          have hlam_sub : lam ⊆ₘ topOf (ranM γ) := subM_trans (hkap_in.2.1.1.1.1.1.1 _ hlam_reg.2) hkap_sub
          refine mem_powersetM.mpr fun p hp => ?_
          rcases mem_prodM.mp (hw_levy.1.1 p hp) with ⟨a, ha_dom, val, hval, rfl⟩
          rcases mem_prodM.mp (hw_levy.2.1 a ha_dom) with ⟨α, hα, β, hβ, rfl⟩
          exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hkap_sub α hα, hlam_sub β hβ⟩, hkap_sub val hval⟩
        have hcht_fn := mem_funsM.mp hcht_mem
        have hru_w : (concatHeadTail d (succOrdM m) u v₁ ⬝ₘ i) ⊆ₘ w := by
          have h1 : opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u v₁ ⬝ₘ i)) ∈ₘ r_u :=
            (hr_u_lt _ ((embedG_mem_iff ℙ₁ hH₁).mpr hi) _).mpr
              (embedG_opairM ℙ₁ hH₁ _ _ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (opairM_appM_mem hcht_fn hi))
          exact (embedG_subM ℙ₁ hH₁).mp (hru_le_r' _ _ _ hi_omE h1 hw_mem)
        refine ⟨w, hw_bd, hw_mem, fun hid => ⟨?_, ?_⟩, fun j hj hij => ⟨?_, ?_⟩⟩
        · have hlam_eq : lam = baseCoordLam s i := by
            dsimp only [lam, baseCoordLam]
            rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
            · simp
            · have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
              have hi'_d : i' ∈ₘ d := (isOrdinalM_mem omegaM_isOrdinal hd_om).1 _ hid _ (mem_succOrdM.mpr (Or.inl rfl))
              simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi'), hoc_st.2.1 i' hi'_d]
          rwa [← hlam_eq, ← hoc_st.2.1 i hid]
        · have hcht_i : (concatHeadTail d (succOrdM m) u v₁ ⬝ₘ i) = (u ⬝ₘ i) :=
            appM_eq_of_mem hcht_fn (mem_concatHeadTail.mpr (Or.inl (opairM_appM_mem ((mem_levyBasePoset_iff hκ hs).mp hu_base).1 hid)))
          rwa [← hcht_i]
        · subst hij
          have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
          have hlam_eq : lam = lamTail d_lam γ j := by
            dsimp only [lam, lamTail, d_lam, baseLam]
            rcases omegaM_eq_zero_or_succ hj_om with rfl | ⟨j', hj', rfl⟩
            · rw [addM_zero]; simp only [↓reduceIte]
              rcases omegaM_eq_zero_or_succ hd_om with hd0 | ⟨d', hd', hds⟩
              · dsimp only [d] at hd0 ⊢; simp [hd0]
              · dsimp only [d] at hds ⊢
                have hne : cardM s ≠ emptyM M := fun h => notMem_emptyM d' (h ▸ hds ▸ mem_succOrdM.mpr (Or.inl rfl))
                simp only [hne, ↓reduceIte]
                rw [hds, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd'), hoc_st.2.1 d' (hds ▸ mem_succOrdM.mpr (Or.inl rfl))]
            · have hjne : succOrdM j' ≠ emptyM M := fun h => notMem_emptyM j' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
              have hdjne : addM d (succOrdM j') ≠ emptyM M := fun h => by
                rw [addM_succ d hj'] at h; exact notMem_emptyM _ (h ▸ mem_succOrdM.mpr (Or.inl rfl))
              simp only [hjne, hdjne, ↓reduceIte]
              rw [addM_succ d hj', predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal (addM_mem_omegaM hd_om hj')),
                  predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hj'),
                  hoc_st.2.2 j' (hcard_ran.symm ▸ (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 _ hj _ (mem_succOrdM.mpr (Or.inl rfl))),
                  hoc_ran]
          have hkap_eq : (ordCollapseM (s ∪ₘ ranM γ) ⬝ₘ addM d j) = (γ ⬝ₘ j) := by
            rw [hoc_st.2.2 j (hcard_ran.symm ▸ hj), hoc_ran]
          rwa [← hlam_eq, ← hkap_eq]
        · subst hij
          have hcht_j : (concatHeadTail d (succOrdM m) u v₁ ⬝ₘ addM d j) = (v₁ ⬝ₘ j) :=
            appM_eq_of_mem hcht_fn (mem_concatHeadTail.mpr (Or.inr ⟨j, hj, rfl⟩))
          rwa [← hcht_j]
      -- Pull `restrictM r' (embedG (addM d (succOrdM m)))` back to `rHead : addM d (succOrdM m) → colBd (ranM γ)` in `M`!
      have hrHead_ext_fn : IsFuncM (restrictM r' (embedG ℙ₁ hH₁ (addM d (succOrdM m))))
          (embedG ℙ₁ hH₁ (addM d (succOrdM m))) (embedG ℙ₁ hH₁ (colBd (ranM γ))) := by
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · obtain ⟨hpr', a, haN, b, rfl⟩ := mem_restrictM.mp hp
          rcases (mem_embedG_iff ℙ₁ hH₁ a _).mp haN with ⟨i₀, hi₀, rfl⟩
          obtain ⟨w, hw_bd, hw_mem, _⟩ := hr'_coord_M i₀ hi₀
          have hi₀_omE : embedG ℙ₁ hH₁ i₀ ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) :=
            embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i₀ hi₀)
          obtain ⟨_, _, huniq⟩ := hr'_ch.2.1 _ hi₀_omE
          have hb_eq : b = embedG ℙ₁ hH₁ w := (huniq b hpr').trans (huniq _ hw_mem).symm
          exact opairM_mem_prodM.mpr ⟨haN, hb_eq ▸ (embedG_mem_iff ℙ₁ hH₁).mpr hw_bd⟩
        · rcases (mem_embedG_iff ℙ₁ hH₁ i _).mp hi with ⟨i₀, hi₀, rfl⟩
          obtain ⟨w, hw_bd, hw_mem, _⟩ := hr'_coord_M i₀ hi₀
          have hi₀_omE : embedG ℙ₁ hH₁ i₀ ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) :=
            embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i₀ hi₀)
          obtain ⟨_, _, huniq⟩ := hr'_ch.2.1 _ hi₀_omE
          exact ⟨embedG ℙ₁ hH₁ w, (embedG_mem_iff ℙ₁ hH₁).mpr hw_bd,
            mem_restrictM.mpr ⟨hw_mem, _, hi, _, rfl⟩,
            fun w' hw' => (huniq w' (mem_restrictM.mp hw').1).trans (huniq _ hw_mem).symm⟩
      have hN_lt_κ : CardLtM (addM d (succOrdM m)) κ :=
        cardLtM_of_mem_cardinal hκ (hκ.1.1.1 _ hωκ _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)))
      have hcol_lt_κ : CardLtM (colBd (ranM γ)) κ := by
        have htop_lt := cardLtM_of_mem_cardinal hκ (sUnionM_finSub_inacc hκ hst_inacc).1
        exact cardLtM_powerset_inacc hκ_inacc (cardLtM_prod hκ hωκ (cardLtM_prod hκ hωκ htop_lt htop_lt) htop_lt)
      obtain ⟨rHead, hrHead_fn, hrHead_eq⟩ := prikry_no_new_bounded_func hκ hωκ hU hH₁ hN_lt_κ hcol_lt_κ hrHead_ext_fn
      have hrHead_mem : ∀ i : M, i ∈ₘ addM d (succOrdM m) →
          opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ (rHead ⬝ₘ i)) ∈ₘ r' := fun i hi => by
        have h1 : opairM (embedG ℙ₁ hH₁ i) (embedG ℙ₁ hH₁ (rHead ⬝ₘ i)) ∈ₘ restrictM r' (embedG ℙ₁ hH₁ (addM d (succOrdM m))) := by
          rw [hrHead_eq, ← embedG_opairM ℙ₁ hH₁]; exact (embedG_mem_iff ℙ₁ hH₁).mpr (opairM_appM_mem hrHead_fn hi)
        exact (mem_restrictM.mp h1).1
      have hrHead_coord : ∀ i : M, i ∈ₘ addM d (succOrdM m) →
          (i ∈ₘ d → IsLevyCond (baseCoordLam s i) (ordCollapseM s ⬝ₘ i) (rHead ⬝ₘ i) ∧ (u ⬝ₘ i) ⊆ₘ (rHead ⬝ₘ i)) ∧
          (∀ j : M, j ∈ₘ succOrdM m → i = addM d j →
            IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) (rHead ⬝ₘ i) ∧ (v₁ ⬝ₘ j) ⊆ₘ (rHead ⬝ₘ i)) := fun i hi => by
        obtain ⟨w, _, hw_mem, h1, h2⟩ := hr'_coord_M i hi
        have hi_omE : embedG ℙ₁ hH₁ i ∈ₘ omegaM (ForcingExt ℙ₁ hH₁) :=
          embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i hi)
        obtain ⟨_, _, huniq⟩ := hr'_ch.2.1 _ hi_omE
        have hweq : (rHead ⬝ₘ i) = w := (embedG_inj ℙ₁ hH₁).mp ((huniq _ (hrHead_mem i hi)).trans (huniq _ hw_mem).symm)
        rw [hweq]; exact ⟨h1, h2⟩
      -- Split `rHead` into `u' := restrictM rHead d` and `v' := mkFuncM (succOrdM m) (fun j => rHead ⬝ₘ addM d j)`!
      let u' := restrictM rHead d
      have hu'_base : u' ∈ₘ ℙ_base.P := by
        rw [mem_levyBasePoset_iff hκ hs]
        have hd_sub : d ⊆ₘ addM d (succOrdM m) := addM_le_right hd_om (mem_omegaM_succ hm)
        have hu'_fn0 := isFuncM_restrict hrHead_fn hd_sub
        refine ⟨⟨fun p hp => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
        · rcases mem_prodM.mp (hu'_fn0.1 p hp) with ⟨i, hi, w, _, rfl⟩
          have hw_eq : (rHead ⬝ₘ i) = w := (appM_restrict hrHead_fn hd_sub hi).symm.trans (appM_eq_of_mem hu'_fn0 hp)
          exact opairM_mem_prodM.mpr ⟨hi, baseCond_mem_baseAmb hκ hs hi (hw_eq ▸ ((hrHead_coord i (hd_sub i hi)).1 hi).1)⟩
        · obtain ⟨w, _, hiw, huniq⟩ := hu'_fn0.2 i hi
          have hw_eq : (rHead ⬝ₘ i) = w := (appM_restrict hrHead_fn hd_sub hi).symm.trans (appM_eq_of_mem hu'_fn0 hiw)
          exact ⟨w, baseCond_mem_baseAmb hκ hs hi (hw_eq ▸ ((hrHead_coord i (hd_sub i hi)).1 hi).1), hiw, huniq⟩
        · rw [appM_restrict hrHead_fn hd_sub hi]; exact ((hrHead_coord i (hd_sub i hi)).1 hi).1
      have hu'_le_u : ple ℙ_base u' u := by
        rw [ple_levyBasePoset_iff hκ hs hu'_base hu_base]
        intro i hi
        rw [appM_restrict hrHead_fn (addM_le_right hd_om (mem_omegaM_succ hm)) hi]
        exact ((hrHead_coord i (addM_le_right hd_om (mem_omegaM_succ hm) i hi)).1 hi).2
      have hu'_cone : u' ∈ₘ ℙ_cone.P := (mem_conePoset_iff ℙ_base hu_init_P).mpr ⟨hu'_base, ℙ_base.trans u' u u_init hu'_le_u hu_le_u0⟩
      have hu'_le_cone : ple ℙ_cone u' u := (ple_conePoset_iff ℙ_base hu_init_P).mpr ⟨hu'_le_u, hu'_cone, hu⟩
      let v' := mkFuncM (succOrdM m) (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM rHead))
      have hv'_col : ∀ j : M, j ∈ₘ succOrdM m → (rHead ⬝ₘ addM d j) ∈ₘ colAllM κ := fun j hj => by
        have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hm) hγ_inacc hj
        have hlam_lt := lamTail_lt_entry (fun α hα => by
          rcases mem_ranM.mp hα with ⟨i, hi⟩
          have hαB₁ : α ∈ₘ B₁ := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ_B₁).1.1 _ hi)).2
          exact hd_lam.2.2 α (hB₁_sub_inacc α hαB₁) (fun x hx => hall_sA x α hx (hB₁_subA α hαB₁)))
          (mem_omegaM_succ hm) hγ_inacc hj
        have hγj_in := mem_inaccGtM.mp (hB₁_sub_inacc _ (appM_mem (mem_incTuplesM.mp hγ_B₁).1 hj))
        have hjN := addM_strict_mono_right hd_om (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) (mem_omegaM_succ hm) hj
        exact levyCond_mem_colAllM hκ hlam_reg.1 hγj_in.2.1 hγj_in.1 hlam_lt ((hrHead_coord _ hjN).2 j hj rfl).1
      have hv'_tc : IsTailCond κ d_lam (succOrdM m) γ v' :=
        ⟨isFuncM_mkFuncM _ hv'_col, fun j hj => by
          rw [appM_mkFuncM _ hv'_col hj]
          have hjN := addM_strict_mono_right hd_om (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) (mem_omegaM_succ hm) hj
          exact ((hrHead_coord _ hjN).2 j hj rfl).1⟩
      have hv'_ext_v1 : ∀ j : M, j ∈ₘ succOrdM m → (v₁ ⬝ₘ j) ⊆ₘ (v' ⬝ₘ j) := fun j hj => by
        rw [appM_mkFuncM _ hv'_col hj]
        have hjN := addM_strict_mono_right hd_om (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) (mem_omegaM_succ hm) hj
        exact ((hrHead_coord _ hjN).2 j hj rfl).2
      have hcht_eq_rHead : concatHeadTail d (succOrdM m) u' v' = rHead := by
        have hcht' := (hsplice_in_P₂ hm hγ_B₁ hu'_base hv'_tc).1
        refine isFuncM_ext (mem_funsM.mp hcht') hrHead_fn fun i hi => ?_
        by_cases hid : i ∈ₘ d
        · rw [appM_eq_of_mem (mem_funsM.mp hcht') (mem_concatHeadTail.mpr (Or.inl (opairM_appM_mem ((mem_levyBasePoset_iff hκ hs).mp hu'_base).1 hid))),
              appM_restrict hrHead_fn (addM_le_right hd_om (mem_omegaM_succ hm)) hid]
        · have hi_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i hi
          have hd_le : d ⊆ₘ i := by
            rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd_om) (isOrdinalM_mem omegaM_isOrdinal hi_om) with h | h | h
            · exact (isOrdinalM_mem omegaM_isOrdinal hi_om).1 _ h
            · rw [h]; exact subM_refl _
            · exact (hid h).elim
          obtain ⟨j, hj_om, rfl⟩ := exists_addM_eq hd_om hi_om hd_le
          have hj_sm : j ∈ₘ succOrdM m := by
            rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with h | h | h
            · exact h
            · rw [h] at hi; exact (mem_irreflM _ hi).elim
            · exact (mem_asymmM hi (addM_strict_mono_right hd_om (mem_omegaM_succ hm) hj_om h)).elim
          rw [appM_eq_of_mem (mem_funsM.mp hcht') (mem_concatHeadTail.mpr (Or.inr ⟨j, hj_sm, rfl⟩)),
              appM_mkFuncM _ hv'_col hj_sm]
      -- Verify `opairM 1 ⟨⟨x_set, rHead⟩, c⟩ ∈ₘ Sfn (ranM γ)` via `hSfn_iff` + `hr'_dec`!
      have hpa_D : opairM (succOrdM (emptyM M)) (opairM (opairM x_set rHead) c) ∈ₘ Xfn (ranM γ) := by
        refine mem_unionM.mpr (Or.inr (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
          opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hx_top, ?_⟩, hc_M⟩⟩))
        rw [hcard_ran]; exact mem_funsM.mpr hrHead_fn
      have hin_Sfn : opairM (succOrdM (emptyM M)) (opairM (opairM x_set rHead) c) ∈ₘ Sfn (ranM γ) := by
        refine (hSfn_iff _ hpa_D).mpr (Or.inr ⟨fstM_opairM _ _, ?_⟩)
        rw [sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran, realize_decMemF]
        refine ⟨r', hr'_P₂, fun i hi w => ?_, fun i hi hni w => hr'_tail i hi (fun h => hni ((hlt_iff i).mpr h)) w, hr'_dec⟩
        rw [← hrHead_eq, mem_restrictM]
        exact ⟨fun h => ⟨h, i, hi, w, rfl⟩, fun h => h.1⟩
      refine ⟨u', v', c, hu'_cone, hu'_le_cone, hv'_tc,
        fun j hj => subM_trans (fun z hz => mem_unionM.mpr (Or.inl hz)) (hv₁_app j hj ▸ hv'_ext_v1 j hj),
        hc_M, (mem_sepM _).mpr ⟨?_, ?_⟩⟩
      · refine opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hx_top, opairM_mem_prodM.mpr ⟨hu'_cone, ?_⟩⟩, hc_M⟩
        rw [hcard_ran]; exact mem_funsM.mpr hv'_tc.1
      · dsimp only [decPred]
        rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran, hcht_eq_rHead]
        exact Or.inl ⟨fun j hj => subM_trans (fun z hz => mem_unionM.mpr (Or.inr hz)) (hv₁_app j hj ▸ hv'_ext_v1 j hj), hin_Sfn⟩
  have hDecM_down : ∀ m γ x_set u v u' v' c : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) B_q →
      opairM (opairM x_set (opairM u v)) c ∈ₘ DecM γ →
      u' ∈ₘ ℙ_cone.P → ple ℙ_cone u' u → IsTailCond κ d_lam (succOrdM m) γ v' →
      (∀ j : M, j ∈ₘ succOrdM m → (v ⬝ₘ j) ⊆ₘ (v' ⬝ₘ j)) →
      opairM (opairM x_set (opairM u' v')) c ∈ₘ DecM γ := by
    intro m γ x_set u v u' v' c hm hγ hmem hu' hu'u hv' hv'v
    have hγ_B₁ : γ ∈ₘ incTuplesM (succOrdM m) B₁ :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hBq_subB₁, (mem_incTuplesM.mp hγ).2⟩
    obtain ⟨hran_fin, hcard_ran, _⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans hB₁_sub_inacc (sepM_sub _)) hm hγ_B₁
    obtain ⟨hamb, hpred⟩ := (mem_sepM _).mp hmem
    obtain ⟨h1, hc_M⟩ := opairM_mem_prodM.mp hamb
    obtain ⟨hx_top, huv_m⟩ := opairM_mem_prodM.mp h1
    obtain ⟨hu_cone, hv_funs⟩ := opairM_mem_prodM.mp huv_m
    refine (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hx_top,
      opairM_mem_prodM.mpr ⟨hu', hcard_ran.symm ▸ mem_funsM.mpr hv'.1⟩⟩, hc_M⟩, ?_⟩
    dsimp only [decPred] at hpred ⊢
    rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran] at hpred ⊢
    rcases hpred with ⟨hqT_v, hS_in⟩ | ⟨rfl, j, hj, a, hav, haq, hne⟩
    · left
      refine ⟨fun j hj => subM_trans (hqT_v j hj) (hv'v j hj), ?_⟩
      -- Use `downClosedF` in ONE generic filter `H₁ ∋ p_γ`!
      obtain ⟨hpγ_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P hran_fin
      obtain ⟨H₁, hpγ_H₁, hH₁⟩ := exists_generic_filter ℙ₁ hpγ_P
      obtain ⟨_, hlc, _, _, hdc, hSfn_iff⟩ := hSfn_H₁ hran_fin hH₁ hpγ_H₁
      have hu_base : u ∈ₘ ℙ_base.P := ((mem_conePoset_iff ℙ_base hu_init_P).mp hu_cone).1
      have hu'_base : u' ∈ₘ ℙ_base.P := ((mem_conePoset_iff ℙ_base hu_init_P).mp hu').1
      have hv_tc : IsTailCond κ d_lam (succOrdM m) γ v :=
        ⟨mem_funsM.mp (hcard_ran ▸ hv_funs), fun j hj => isLevyCond_of_sub (hv'v j hj) (hv'.2 j hj)⟩
      obtain ⟨hcht_mem, _⟩ := hsplice_in_P₂ hm hγ_B₁ hu_base hv_tc
      obtain ⟨hcht'_mem, hspl'⟩ := hsplice_in_P₂ hm hγ_B₁ hu'_base hv'
      have hpa : opairM (succOrdM (emptyM M)) (opairM (opairM x_set (concatHeadTail d (succOrdM m) u v)) c) ∈ₘ Xfn (ranM γ) :=
        mem_unionM.mpr (Or.inr (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
          opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hx_top, hcard_ran.symm ▸ hcht_mem⟩, hc_M⟩⟩))
      have hpa' : opairM (succOrdM (emptyM M)) (opairM (opairM x_set (concatHeadTail d (succOrdM m) u' v')) c) ∈ₘ Xfn (ranM γ) :=
        mem_unionM.mpr (Or.inr (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
          opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hx_top, hcard_ran.symm ▸ hcht'_mem⟩, hc_M⟩⟩))
      have hdec_old : (decMemF φ_dec).Realize Empty.elim
          (Fin.append ![embedG ℙ₁ hH₁ x_set, embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u v),
                        embedG ℙ₁ hH₁ c, mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩, mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩,
                        omegaM (ForcingExt ℙ₁ hH₁), embedG ℙ₁ hH₁ (addM d (succOrdM m))]
            (fun i => mkExt ℙ₁ hH₁ ⟨τ_ps i, hτ_ps i⟩)) := by
        rcases (hSfn_iff _ hpa).mp hS_in with ⟨h10, _⟩ | ⟨_, h⟩
        · rw [fstM_opairM] at h10; exact (notMem_emptyM _ (h10.symm ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
        · rw [sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran] at h; exact h
      rw [realize_decMemF] at hdec_old
      obtain ⟨r_old, hr_old_P₂, hr_old_lt, hr_old_ge, hφ_old⟩ := hdec_old
      obtain ⟨r_new, hr_new_P₂, hr_new_lt, hr_new_ge⟩ := hspl' hH₁ hpγ_H₁
      rw [realize_downClosedF] at hdc
      have hφ_new := hdc r_old r_new hr_old_P₂ hr_new_P₂ (fun i c₁ c₂ hi h1 h2 => by
        by_cases hiN : i ∈ₘ embedG ℙ₁ hH₁ (addM d (succOrdM m))
        · rcases (mem_embedG_iff ℙ₁ hH₁ i _).mp hiN with ⟨i₀, hi₀, rfl⟩
          have hc₁_eq : c₁ = embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u v ⬝ₘ i₀) :=
            (appM_eq_of_mem ((embedG_isFuncM ℙ₁ hH₁).mpr (mem_funsM.mp hcht_mem)) ((hr_old_lt _ hiN c₁).mp h1)).symm.trans
              (embedG_appM ℙ₁ hH₁ (mem_funsM.mp hcht_mem) hi₀)
          have hc₂_eq : c₂ = embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u' v' ⬝ₘ i₀) :=
            (appM_eq_of_mem ((embedG_isFuncM ℙ₁ hH₁).mpr (mem_funsM.mp hcht'_mem)) ((hr_new_lt _ hiN c₂).mp h2)).symm.trans
              (embedG_appM ℙ₁ hH₁ (mem_funsM.mp hcht'_mem) hi₀)
          rw [hc₁_eq, hc₂_eq, embedG_subM ℙ₁ hH₁]
          by_cases hid : i₀ ∈ₘ d
          · rw [appM_eq_of_mem (mem_funsM.mp hcht_mem) (mem_concatHeadTail.mpr (Or.inl (opairM_appM_mem ((mem_levyBasePoset_iff hκ hs).mp hu_base).1 hid))),
                appM_eq_of_mem (mem_funsM.mp hcht'_mem) (mem_concatHeadTail.mpr (Or.inl (opairM_appM_mem ((mem_levyBasePoset_iff hκ hs).mp hu'_base).1 hid)))]
            exact ((ple_levyBasePoset_iff hκ hs hu'_base hu_base).mp ((ple_conePoset_iff ℙ_base hu_init_P).mp hu'u).1) i₀ hid
          · have hi₀_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd_om (mem_omegaM_succ hm)) i₀ hi₀
            have hd_le : d ⊆ₘ i₀ := by
              rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd_om) (isOrdinalM_mem omegaM_isOrdinal hi₀_om) with h | h | h
              · exact (isOrdinalM_mem omegaM_isOrdinal hi₀_om).1 _ h
              · rw [h]; exact subM_refl _
              · exact (hid h).elim
            obtain ⟨j, hj_om, rfl⟩ := exists_addM_eq hd_om hi₀_om hd_le
            have hj_sm : j ∈ₘ succOrdM m := by
              rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with h | h | h
              · exact h
              · rw [h] at hi₀; exact (mem_irreflM _ hi₀).elim
              · exact (mem_asymmM hi₀ (addM_strict_mono_right hd_om (mem_omegaM_succ hm) hj_om h)).elim
            rw [appM_eq_of_mem (mem_funsM.mp hcht_mem) (mem_concatHeadTail.mpr (Or.inr ⟨j, hj_sm, rfl⟩)),
                appM_eq_of_mem (mem_funsM.mp hcht'_mem) (mem_concatHeadTail.mpr (Or.inr ⟨j, hj_sm, rfl⟩))]
            exact hv'v j hj_sm
        · have h1' := (hr_old_ge i hi hiN c₁).mp h1
          have h2' := (hr_new_ge i hi hiN c₂).mp h2
          rw [realize_levyCondCharF] at hlc
          obtain ⟨_, _, huniq⟩ := ((hlc _).mp (by
            obtain ⟨_, _, hq0_in', _, _, _⟩ := hSfn_H₁ hran_fin hH₁ hpγ_H₁; exact hq0_in')).2.1 i hi
          rw [(huniq _ h1').trans (huniq _ h2').symm]; exact subM_refl _)
        (embedG ℙ₁ hH₁ x_set) (embedG ℙ₁ hH₁ c) hφ_old
      refine (hSfn_iff _ hpa').mpr (Or.inr ⟨fstM_opairM _ _, ?_⟩)
      rw [sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran, realize_decMemF]
      exact ⟨r_new, hr_new_P₂, hr_new_lt, hr_new_ge, hφ_new⟩
    · right
      refine ⟨rfl, j, hj, a, ?_, haq, ?_⟩
      · rcases mem_domM.mp hav with ⟨w, hw⟩; exact mem_domM.mpr ⟨w, hv'v j hj _ hw⟩
      · rcases mem_domM.mp hav with ⟨w, hw⟩
        have hv_eq : ((v' ⬝ₘ j) ⬝ₘ a) = w := appM_eq_of_mem (hv'.2 j hj).1 (hv'v j hj _ hw)
        have hv0_eq : ((v ⬝ₘ j) ⬝ₘ a) = w := appM_eq_of_mem (isLevyCond_of_sub (hv'v j hj) (hv'.2 j hj)).1 hw
        rw [hv_eq, ← hv0_eq]; exact hne
  -- Step 8: Build `r_init` and `b_init` on `B_q` from stabilized `qTail`, then call `koepke_ground_recursion`!
  have hBq_sub_inacc : B_q ⊆ₘ inaccGtM κ := subM_trans hBq_subB₁ hB₁_sub_inacc
  obtain ⟨r_init, b_init, hrb_init_eval, hb_init_cond⟩ :=
    build_rInit_bInit hκ hU hBq_U hqTail_def
      (fun k γ hk hγ => (hqTail_cond k γ hk (mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hBq_subB₁, (mem_incTuplesM.mp hγ).2⟩)).1)
      hBq_stab
  -- Step 9: Run `koepke_ground_recursion` on `(B_q, u_init, r_init, b_init, ℙ_cone, DecM)`!
  obtain ⟨A_inf, u_star, r_star, b_star, tt_seq,
      hAinf_U, hAinf_subBq, hu_star_cone, hu_star_le, hrb_star, htt_star⟩ :=
    koepke_ground_recursion (ℙ_base := ℙ_cone) hκ hωκ hU hBq_U hBq_sub_inacc
      hd_lam.1 hd_lam.2.1
      (fun α hα => hd_lam.2.2 α (hBq_sub_inacc α hα) (fun x hx => hall_sA x α hx (hB₁_subA α (hBq_subB₁ α hα))))
      hP_cone_small hP_cone_closed hDecM_def hDecM_dense hDecM_down ℙ_cone.one_mem hb_init_cond
  -- Step 10: Intersect `A_lim := A_inf ∩ₘ limSetM κ A_inf ∈ₘ U` and verify `GoodReadyM (opairM s A_lim)`!
  let A_lim := A_inf ∩ₘ limSetM κ A_inf
  have hAlim_U : A_lim ∈ₘ U := inter_mem_U hκ hU.1 hAinf_U (limSetM_mem_U hκ hU hAinf_U)
  have hAlim_subAinf : A_lim ⊆ₘ A_inf := fun z hz => (mem_interM.mp hz).1
  have hAlim_subLim : A_lim ⊆ₘ limSetM κ A_inf := fun z hz => (mem_interM.mp hz).2
  have hAinf_subB₁ : A_inf ⊆ₘ B₁ := subM_trans hAinf_subBq hBq_subB₁
  have hAlim_subB₁ : A_lim ⊆ₘ B₁ := subM_trans hAlim_subAinf hAinf_subB₁
  have hAlim_subA : A_lim ⊆ₘ A := subM_trans hAlim_subB₁ hB₁_subA
  obtain ⟨hq'_P, hq'_le⟩ := pure_ext_mem_and_ple hκ hωκ hU hq_P hAlim_U hAlim_subA
  have hq'_le_B₁ : ple ℙ₁ (opairM s A_lim) (opairM s B₁) :=
    (pure_ext_mem_and_ple hκ hωκ hU hpB₁_P hAlim_U hAlim_subB₁).2
  refine ⟨opairM s A_lim, hq'_le, hq'_P, A_inf, u_star, r_star, b_star, tt_seq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact subM_trans hAinf_subBq hBq_sub_inacc
  · rw [sndM_opairM]; exact hAlim_subAinf
  · rw [sndM_opairM]; exact hAlim_subLim
  · rw [fstM_opairM]; exact fun x α hx hα => hall_sA x α hx (hB₁_subA α (hAinf_subB₁ α hα))
  · rw [fstM_opairM]
    have hu_fn := ((mem_levyBasePoset_iff hκ hs).mp ((mem_conePoset_iff ℙ_base hu_init_P).mp hu_star_cone).1).1
    exact ⟨fun p hp => by rcases mem_prodM.mp (hu_fn.1 p hp) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hp⟩⟩,
           fun i hi => let ⟨y, _, hiy, hu⟩ := hu_fn.2 i hi; ⟨y, mem_ranM.mpr ⟨i, hiy⟩, hiy, hu⟩⟩
  · -- Base coordinates `i ∈ₘ d`
    rw [fstM_opairM]
    intro i hi
    have hu_star_base : u_star ∈ₘ ℙ_base.P := ((mem_conePoset_iff ℙ_base hu_init_P).mp hu_star_cone).1
    have hu_star_le_u0 : ple ℙ_base u_star u_init := ((mem_conePoset_iff ℙ_base hu_init_P).mp hu_star_cone).2
    refine ⟨((mem_levyBasePoset_iff hκ hs).mp hu_star_base).2 i hi, ?_⟩
    have hsub_u : (u_init ⬝ₘ i) ⊆ₘ (u_star ⬝ₘ i) :=
      ((ple_levyBasePoset_iff hκ hs hu_star_base hu_init_P).mp hu_star_le_u0) i hi
    have hf0 := hu0_sp.2.2.2 i (by rw [hcard0, addM_zero]; exact hi)
    have h0eq : opairM (s ∪ₘ emptyM M) (B₁ \ₘ strictBoundM (emptyM M)) = opairM s B₁ := by
      congr 1
      · exact extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim id (fun h0 => (notMem_emptyM z h0).elim), Or.inl⟩
      · exact extM fun z => by
          rw [mem_sdiffM]; exact ⟨fun h => h.1, fun hz => ⟨hz, fun hsb => notMem_emptyM z ((strictBoundM_empty (M := M)).symm ▸ hsb)⟩⟩
    rw [h0eq] at hf0
    have hvec_n : (fun l : Fin 3 => (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i, isPName_checkM ℙ₁ _⟩,
        ⟨checkM ℙ₁ (u_star ⬝ₘ i), isPName_checkM ℙ₁ _⟩] l : PName ℙ₁).1) =
        ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (u_star ⬝ₘ i)] := by
      funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
    rw [← hvec_n]
    apply forces_of_forall_generic ℙ₁ hq'_P extCoordSubF
    intro H₁ hH₁ hq'_H₁
    have hvec : (fun l : Fin 3 => mkExt ℙ₁ hH₁ (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i, isPName_checkM ℙ₁ _⟩,
        ⟨checkM ℙ₁ (u_star ⬝ₘ i), isPName_checkM ℙ₁ _⟩] l)) =
        ![mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩, embedG ℙ₁ hH₁ i, embedG ℙ₁ hH₁ (u_star ⬝ₘ i)] := by
      funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
    rw [hvec, realize_extCoordSubF]
    have hreal := (truth_lemma ℙ₁ hH₁ extCoordSubF
      ![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i, isPName_checkM ℙ₁ _⟩, ⟨checkM ℙ₁ (u_init ⬝ₘ i), isPName_checkM ℙ₁ _⟩]).mpr
        ⟨opairM s B₁, hH₁.upward hq'_H₁ hpB₁_P hq'_le_B₁, by
          convert hf0 using 1; funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l⟩
    have hvec0 : (fun l : Fin 3 => mkExt ℙ₁ hH₁
        (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i, isPName_checkM ℙ₁ _⟩, ⟨checkM ℙ₁ (u_init ⬝ₘ i), isPName_checkM ℙ₁ _⟩] l)) =
        ![mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩, embedG ℙ₁ hH₁ i, embedG ℙ₁ hH₁ (u_init ⬝ₘ i)] := by
      funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
    rw [hvec0, realize_extCoordSubF] at hreal
    obtain ⟨c, hc_mem, hc_sub⟩ := hreal
    exact ⟨c, hc_mem, subM_trans hc_sub ((embedG_subM ℙ₁ hH₁).mpr hsub_u)⟩
  · -- Tail coordinates `j ∈ₘ ωₘ`
    rw [fstM_opairM]
    intro j γx hj hγx
    exact ⟨(hrb_star j hj γx hγx).2.2.1, (hrb_star j hj γx hγx).2.2.2⟩
  · -- Finite initial segments `γ ∈ₘ incTuplesM (succOrdM m) A_lim`
    rw [fstM_opairM, sndM_opairM]
    intro m γ hm hγ
    have hγ_Ainf : γ ∈ₘ incTuplesM (succOrdM m) A_inf :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hAlim_subAinf, (mem_incTuplesM.mp hγ).2⟩
    have hγ_Bq : γ ∈ₘ incTuplesM (succOrdM m) B_q :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ_Ainf).1 hAinf_subBq, (mem_incTuplesM.mp hγ_Ainf).2⟩
    have hγ_B₁ : γ ∈ₘ incTuplesM (succOrdM m) B₁ :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ_Bq).1 hBq_subB₁, (mem_incTuplesM.mp hγ_Bq).2⟩
    obtain ⟨hran_Alim, hcard_ran, hoc_ran⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans (subM_trans hAlim_subB₁ hB₁_sub_inacc) (sepM_sub _)) hm hγ
    have hran_B₁ : ranM γ ∈ₘ finSubM B₁ :=
      mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp hran_Alim).1 hAlim_subB₁, (mem_finSubM.mp hran_Alim).2⟩
    obtain ⟨hqγ_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hq'_P hran_Alim
    obtain ⟨hpγB₁_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P hran_B₁
    have hqγ_le_B₁ : ple ℙ₁ (opairM (s ∪ₘ ranM γ) (A_lim \ₘ strictBoundM (ranM γ)))
        (opairM (s ∪ₘ ranM γ) (B₁ \ₘ strictBoundM (ranM γ))) :=
      opairM_ple_prikryPoset hκ hωκ hU hqγ_P hpγB₁_P (subM_refl _)
        (fun z hz => mem_sdiffM.mpr ⟨hAlim_subB₁ z (mem_sdiffM.mp hz).1, (mem_sdiffM.mp hz).2⟩)
        (fun z hz => ((mem_sdiffM.mp hz).2 (mem_sdiffM.mp hz).1).elim)
    refine ⟨fun j hj => ?_, fun x_seq I hx_fn hx_int hI => ?_⟩
    · -- `r_star` is a Levy condition on `(lamTail d_lam γ j, γ ⬝ₘ j)` AND forces `extCoordSubF`!
      have hj_om : j ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      have hγj_Alim : (γ ⬝ₘ j) ∈ₘ A_lim := appM_mem (mem_incTuplesM.mp hγ).1 hj
      have hγj_lim := mem_limSetM.mp (hAlim_subLim _ hγj_Alim)
      -- Pick `x ∈ₘ A_inf` strictly between `{γ ⬝ₘ j' | j' ∈ₘ j}` and `γ ⬝ₘ j`!
      have hx_ex : ∃ x : M, x ∈ₘ A_inf ∧ x ∈ₘ (γ ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (γ ⬝ₘ j') ∈ₘ x := by
        rcases omegaM_eq_zero_or_succ hj_om with rfl | ⟨j', hj', rfl⟩
        · have h0_lt : emptyM M ∈ₘ (γ ⬝ₘ emptyM M) :=
            (mem_inaccGtM.mp (hB₁_sub_inacc _ (hAlim_subB₁ _ hγj_Alim))).2.1.1.1.1.1.1 _
              (mem_inaccGtM.mp (hB₁_sub_inacc _ (hAlim_subB₁ _ hγj_Alim))).2.1.2.1 _ mem_omegaM_zero
          obtain ⟨x, hxA, _, hxlt⟩ := hγj_lim.2 (emptyM M) h0_lt
          exact ⟨x, hxA, hxlt, fun j' hj' => (notMem_emptyM j' hj').elim⟩
        · have hj'_sm : j' ∈ₘ succOrdM m := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 _ hj _ (mem_succOrdM.mpr (Or.inl rfl))
          have hlt' : (γ ⬝ₘ j') ∈ₘ (γ ⬝ₘ succOrdM j') := (mem_incTuplesM.mp hγ).2 j' (succOrdM j') hj'_sm hj (mem_succOrdM.mpr (Or.inl rfl))
          obtain ⟨x, hxA, hgt, hxlt⟩ := hγj_lim.2 (γ ⬝ₘ j') hlt'
          refine ⟨x, hxA, hxlt, fun i hi => ?_⟩
          rcases mem_succOrdM.mp hi with rfl | hilt
          · exact hgt
          · exact (isOrdinalM_mem hκ.1.1 (hU.1.1 A_inf hAinf_U x hxA)).1 _ hgt _
              ((mem_incTuplesM.mp hγ).2 i j' ((isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 _ hj'_sm _ hilt) hj'_sm hilt)
      obtain ⟨x, hxA, hxlt, hxgt⟩ := hx_ex
      have hj_sub : j ⊆ₘ succOrdM m := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
      have hγp_inc : restrictM γ j ∈ₘ incTuplesM j A_inf :=
        mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub, fun i₁ i₂ h₁ h₂ h12 => by
          rw [appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub h₁, appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub h₂]
          exact (mem_incTuplesM.mp hγ_Ainf).2 i₁ i₂ (hj_sub i₁ h₁) (hj_sub i₂ h₂) h12⟩
      have hγx_inc : snocSeqM j (restrictM γ j) x ∈ₘ incTuplesM (succOrdM j) A_inf :=
        mem_incTuplesM.mpr (snocSeqM_strictInc hj_om (mem_incTuplesM.mp hγp_inc) hxA fun i hi => by
          rw [appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub hi]; exact hxgt i hi)
      have hres_sn : restrictM (snocSeqM j (restrictM γ j) x) j = restrictM γ j :=
        isFuncM_ext (isFuncM_restrict (mem_incTuplesM.mp hγx_inc).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)))
          (mem_incTuplesM.mp hγp_inc).1 fun i hi => by
          rw [appM_restrict (mem_incTuplesM.mp hγx_inc).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hi,
              appM_snocSeqM_lt hj_om (mem_incTuplesM.mp hγp_inc).1 hxA hi]
      have hrb := hrb_star j hj_om (snocSeqM j (restrictM γ j) x) hγx_inc
      rw [hres_sn, appM_snocSeqM_last hj_om (mem_incTuplesM.mp hγp_inc).1 hxA] at hrb
      have hlam_eq : lamTail d_lam (snocSeqM j (restrictM γ j) x) j = lamTail d_lam γ j :=
        lamTail_eq_of_agree hj_om fun i hi => by
          rw [appM_snocSeqM_lt hj_om (mem_incTuplesM.mp hγp_inc).1 hxA hi,
              appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub hi]
      have hb_levy : IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) x) :=
        hlam_eq ▸ hrb.2.2.2 (γ ⬝ₘ j) (hAlim_subAinf _ hγj_Alim) hxlt
      have hr_levy : IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j) := by
        rw [← hrb.2.2.1]; exact isLevyCond_of_sub (fun p hp => (mem_restrictM.mp hp).1) hb_levy
      -- Also `qHead (ranM γ) ⬝ₘ addM d j = qTail γ ⬝ₘ j = (r_init ⬝ₘ j) ⬝ₘ restrictM γ j ⊆ₘ (r_star ⬝ₘ j) ⬝ₘ restrictM γ j`!
      have hγ_res_sj : restrictM γ (succOrdM j) ∈ₘ incTuplesM (succOrdM j) B_q := by
        have hsub : succOrdM j ⊆ₘ succOrdM m := fun z hz => by
          rcases mem_succOrdM.mp hz with rfl | hlt
          · exact hj
          · exact hj_sub z hlt
        refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγ_Bq).1 hsub, fun i₁ i₂ h₁ h₂ h12 => ?_⟩
        rw [appM_restrict (mem_incTuplesM.mp hγ_Bq).1 hsub h₁, appM_restrict (mem_incTuplesM.mp hγ_Bq).1 hsub h₂]
        exact (mem_incTuplesM.mp hγ_Bq).2 i₁ i₂ (hsub i₁ h₁) (hsub i₂ h₂) h12
      have hres_sj_j : restrictM (restrictM γ (succOrdM j)) j = restrictM γ j := by
        have hsub : succOrdM j ⊆ₘ succOrdM m := fun z hz => by
          rcases mem_succOrdM.mp hz with rfl | hlt
          · exact hj
          · exact hj_sub z hlt
        exact isFuncM_ext (isFuncM_restrict (mem_incTuplesM.mp hγ_res_sj).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)))
          (isFuncM_restrict (mem_incTuplesM.mp hγ_Bq).1 hj_sub) fun i hi => by
          rw [appM_restrict (mem_incTuplesM.mp hγ_res_sj).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hi,
              appM_restrict (mem_incTuplesM.mp hγ_Bq).1 hsub (mem_succOrdM.mpr (Or.inr hi)),
              appM_restrict (mem_incTuplesM.mp hγ_Bq).1 hj_sub hi]
      have hqHead_eq_rinit : (qHead (ranM γ) ⬝ₘ addM d j) = ((r_init ⬝ₘ j) ⬝ₘ restrictM γ j) := by
        rw [← hres_sj_j, (hrb_init_eval j (restrictM γ (succOrdM j)) hj_om hγ_res_sj).1]
        -- Show `(qHead (ranM γ) ⬝ₘ addM d j) = (qTail (restrictM γ (succOrdM j)) ⬝ₘ j)` by evaluating BOTH in ONE `H₁`!
        obtain ⟨H₁, hqγ_H₁, hH₁⟩ := exists_generic_filter ℙ₁ hqγ_P
        have hpγB₁_H₁ : opairM (s ∪ₘ ranM γ) (B₁ \ₘ strictBoundM (ranM γ)) ∈ H₁ := hH₁.upward hqγ_H₁ hpγB₁_P hqγ_le_B₁
        have hγ_res_B₁ : restrictM γ (succOrdM j) ∈ₘ incTuplesM (succOrdM j) B₁ :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ_res_sj).1 hBq_subB₁, (mem_incTuplesM.mp hγ_res_sj).2⟩
        obtain ⟨hran_j_B₁, hcard_j, _⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans hB₁_sub_inacc (sepM_sub _)) hj_om hγ_res_B₁
        obtain ⟨hpjB₁_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P hran_j_B₁
        have hple_j : ple ℙ₁ (opairM (s ∪ₘ ranM γ) (B₁ \ₘ strictBoundM (ranM γ)))
            (opairM (s ∪ₘ ranM (restrictM γ (succOrdM j))) (B₁ \ₘ strictBoundM (ranM (restrictM γ (succOrdM j))))) := by
          have hran_j_sub : ranM (restrictM γ (succOrdM j)) ⊆ₘ ranM γ := fun y hy => by
            rcases mem_ranM.mp hy with ⟨i, hi⟩; exact mem_ranM.mpr ⟨i, (mem_restrictM.mp hi).1⟩
          refine opairM_ple_prikryPoset hκ hωκ hU hpγB₁_P hpjB₁_P
            (fun z hz => (mem_unionM.mp hz).elim (fun h => mem_unionM.mpr (Or.inl h)) (fun h => mem_unionM.mpr (Or.inr (hran_j_sub z h))))
            (fun z hz => mem_sdiffM.mpr ⟨(mem_sdiffM.mp hz).1, fun hsb => (mem_sdiffM.mp hz).2
              (strictBoundM_sub_of_sub hran_j_sub z hsb)⟩)
            (fun z hz => ?_)
          obtain ⟨hz1, hz2⟩ := mem_sdiffM.mp hz
          rcases mem_unionM.mp hz1 with hzs | hzγ
          · exact (hz2 (mem_unionM.mpr (Or.inl hzs))).elim
          · rcases mem_ranM.mp hzγ with ⟨i, hi⟩
            have hi_sm : i ∈ₘ succOrdM m := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ_B₁).1.1 _ hi)).1
            have hz_eq : z = (γ ⬝ₘ i) := (appM_eq_of_mem (mem_incTuplesM.mp hγ_B₁).1 hi).symm
            have hnot_i : ¬ (i ∈ₘ succOrdM j) := fun hisj =>
              hz2 (mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨i, mem_restrictM.mpr ⟨hi, i, hisj, z, rfl⟩⟩)))
            refine mem_sdiffM.mpr ⟨(mem_finSubM.mp hran_B₁).1 z hzγ, fun hsb => ?_⟩
            rcases mem_sUnionM.mp hsb with ⟨sb, hsb_img, hz_sb⟩
            rcases (mem_imageM defFn1_succOrdM).mp hsb_img with ⟨y, hy_ran, rfl⟩
            have hzy := mem_succOrdM.mp hz_sb
            rcases mem_ranM.mp hy_ran with ⟨i', hi'⟩
            have hi'_sj' : i' ∈ₘ succOrdM j := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ_res_B₁).1.1 _ hi')).1
            have hy_eq : y = (γ ⬝ₘ i') := (appM_eq_of_mem (mem_incTuplesM.mp hγ_B₁).1 (mem_restrictM.mp hi').1).symm
            have hi'_lt_i : i' ∈ₘ i := by
              rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ (mem_omegaM_succ hj_om) i' hi'_sj'))
                  (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i hi_sm)) with h | rfl | h
              · exact h
              · exact (hnot_i hi'_sj').elim
              · exact (hnot_i ((isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hj_om)).1 i' hi'_sj' i h)).elim
            have hy_lt_z : y ∈ₘ z := by
              rw [hy_eq, hz_eq]
              exact (mem_incTuplesM.mp hγ_B₁).2 i' i
                ((isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 i hi_sm i' hi'_lt_i) hi_sm hi'_lt_i
            rcases hzy with rfl | hlt
            · exact mem_irreflM _ hy_lt_z
            · exact mem_asymmM hlt hy_lt_z
        have hpjB₁_H₁ := hH₁.upward hpγB₁_H₁ hpjB₁_P hple_j
        obtain ⟨_, hlc, hq0_in, _, _, hSfn_γ⟩ := hSfn_H₁ hran_B₁ hH₁ hpγB₁_H₁
        obtain ⟨_, _, _, _, _, hSfn_j⟩ := hSfn_H₁ hran_j_B₁ hH₁ hpjB₁_H₁
        have hqh_γ := hqHead_spec hran_B₁
        have hqh_j := hqHead_spec hran_j_B₁
        have hdj_m : addM d j ∈ₘ addM d (cardM (ranM γ)) := by
          rw [hcard_ran]; exact addM_strict_mono_right hd_om hj_om (mem_omegaM_succ hm) hj
        have hdj_j : addM d j ∈ₘ addM d (cardM (ranM (restrictM γ (succOrdM j)))) := by
          rw [hcard_j]; exact addM_strict_mono_right hd_om hj_om (mem_omegaM_succ hj_om) (mem_succOrdM.mpr (Or.inl rfl))
        have hmγ := (mem_sepM _).mp (opairM_appM_mem hqh_γ.1 hdj_m)
        have hmj := (mem_sepM _).mp (opairM_appM_mem hqh_j.1 hdj_j)
        have h1 : opairM (embedG ℙ₁ hH₁ (addM d j)) (embedG ℙ₁ hH₁ (qHead (ranM γ) ⬝ₘ addM d j)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ := by
          rcases (hSfn_γ _ (mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hmγ.1⟩)))).mp hmγ.2 with ⟨_, h⟩ | ⟨h01, _⟩
          · rwa [sndM_opairM, embedG_opairM] at h
          · rw [fstM_opairM] at h01; exact (notMem_emptyM _ (h01 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
        have h2 : opairM (embedG ℙ₁ hH₁ (addM d j)) (embedG ℙ₁ hH₁ (qHead (ranM (restrictM γ (succOrdM j))) ⬝ₘ addM d j)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ := by
          rcases (hSfn_j _ (mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hmj.1⟩)))).mp hmj.2 with ⟨_, h⟩ | ⟨h01, _⟩
          · rwa [sndM_opairM, embedG_opairM] at h
          · rw [fstM_opairM] at h01; exact (notMem_emptyM _ (h01 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
        rw [realize_levyCondCharF] at hlc
        obtain ⟨_, _, huniq⟩ := ((hlc _).mp hq0_in).2.1 (embedG ℙ₁ hH₁ (addM d j))
          (embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (addM_mem_omegaM hd_om hj_om))
        rw [(hqTail_cond j _ hj_om hγ_res_B₁).2 j (mem_succOrdM.mpr (Or.inl rfl))]
        exact (embedG_inj ℙ₁ hH₁).mp ((huniq _ h1).trans (huniq _ h2).symm)
      have hsub_r : (qHead (ranM γ) ⬝ₘ addM d j) ⊆ₘ ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j) := by
        rw [hqHead_eq_rinit]; exact hrb.1
      refine ⟨hr_levy, ?_⟩
      have hf_qH := (hqHead_spec hran_B₁).2.2.2 (addM d j)
        (hcard_ran.symm ▸ addM_strict_mono_right hd_om hj_om (mem_omegaM_succ hm) hj)
      have hvec_n : (fun l : Fin 3 => (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ (addM d j), isPName_checkM ℙ₁ _⟩,
          ⟨checkM ℙ₁ ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j), isPName_checkM ℙ₁ _⟩] l : PName ℙ₁).1) =
          ![τ_q0, checkM ℙ₁ (addM d j), checkM ℙ₁ ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j)] := by
        funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
      rw [← hvec_n]
      apply forces_of_forall_generic ℙ₁ hqγ_P extCoordSubF
      intro H₁ hH₁ hqγ_H₁
      have hvec : (fun l : Fin 3 => mkExt ℙ₁ hH₁ (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ (addM d j), isPName_checkM ℙ₁ _⟩,
          ⟨checkM ℙ₁ ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j), isPName_checkM ℙ₁ _⟩] l)) =
          ![mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩, embedG ℙ₁ hH₁ (addM d j), embedG ℙ₁ hH₁ ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j)] := by
        funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
      rw [hvec, realize_extCoordSubF]
      have hreal := (truth_lemma ℙ₁ hH₁ extCoordSubF
        ![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ (addM d j), isPName_checkM ℙ₁ _⟩,
          ⟨checkM ℙ₁ (qHead (ranM γ) ⬝ₘ addM d j), isPName_checkM ℙ₁ _⟩]).mpr
        ⟨_, hH₁.upward hqγ_H₁ hpγB₁_P hqγ_le_B₁, by
          convert hf_qH using 1; funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l⟩
      have hvec0 : (fun l : Fin 3 => mkExt ℙ₁ hH₁
          (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ (addM d j), isPName_checkM ℙ₁ _⟩,
            ⟨checkM ℙ₁ (qHead (ranM γ) ⬝ₘ addM d j), isPName_checkM ℙ₁ _⟩] l)) =
          ![mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩, embedG ℙ₁ hH₁ (addM d j), embedG ℙ₁ hH₁ (qHead (ranM γ) ⬝ₘ addM d j)] := by
        funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
      rw [hvec0, realize_extCoordSubF] at hreal
      obtain ⟨c, hc_mem, hc_sub⟩ := hreal
      exact ⟨c, hc_mem, subM_trans hc_sub ((embedG_subM ℙ₁ hH₁).mpr hsub_r)⟩
    · -- `decMemF φ_dec` forced on `(u_head, x_img, (tt_seq ⬝ₘ m) ⬝ₘ I)`!
      obtain ⟨z, hz_inc, hg_eq, hx_eq, hsubImg_iff⟩ :=
        exists_interleave_z hm (fun a ha => isOrdinalM_mem hκ.1.1 (hU.1.1 A_inf hAinf_U a ha)) hγ_Ainf hx_fn hx_int
      have hdec_z := (htt_star m hm).2 z hz_inc I hI
      rw [hg_eq] at hdec_z
      obtain ⟨hamb_z, hpred_z⟩ := (mem_sepM _).mp hdec_z
      dsimp only [decPred] at hpred_z
      rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran] at hpred_z
      let v_z := glueTail (emptyM M) m (emptyM M) b_star z
      -- Notice for every `j ∈ₘ succOrdM m`, `v_z ⬝ₘ j = (b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)`
      -- AND `v_z ⬝ₘ j` extends `qTail γ ⬝ₘ j`, so Branch 2 of `hpred_z` is IMPOSSIBLE!
      have hγ_inacc : γ ∈ₘ incTuplesM (succOrdM m) (inaccGtM κ) :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ_B₁).1 hB₁_sub_inacc, (mem_incTuplesM.mp hγ_B₁).2⟩
      have hsn_Ainf : ∀ j : M, j ∈ₘ succOrdM m →
          snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) A_inf := fun j hj => by
        have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
        have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
        have hres : IsStrictIncSeqM j A_inf (restrictM γ j) :=
          ⟨isFuncM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub, fun i₁ i₂ h₁ h₂ h12 => by
            rw [appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub h₁, appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub h₂]
            exact (mem_incTuplesM.mp hγ_Ainf).2 i₁ i₂ (hj_sub i₁ h₁) (hj_sub i₂ h₂) h12⟩
        refine mem_incTuplesM.mpr (snocSeqM_strictInc hj_om hres (appM_mem hx_fn hj) fun i hi => ?_)
        rw [appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub hi]; exact (hx_int j hj).2 i hi
      have hb_col_j : ∀ j : M, j ∈ₘ succOrdM m →
          IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)) ∧
          ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)) ∈ₘ colAllM κ := fun j hj => by
        have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
        have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
        have hlam_eq : lamTail d_lam (snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)) j = lamTail d_lam γ j :=
          lamTail_eq_of_agree hj_om fun i hi => by
            rw [appM_snocSeqM_lt hj_om (isFuncM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub) (appM_mem hx_fn hj) hi,
                appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub hi]
        have hlc := (hrb_star j hj_om _ (hsn_Ainf j hj)).2.2.2 (γ ⬝ₘ j) (appM_mem (mem_incTuplesM.mp hγ_Ainf).1 hj)
          (by rw [appM_snocSeqM_last hj_om (isFuncM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub) (appM_mem hx_fn hj)]; exact (hx_int j hj).1)
        rw [hlam_eq] at hlc
        have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hm) hγ_inacc hj
        have hlam_lt := lamTail_lt_entry (fun α hα => by
          rcases mem_ranM.mp hα with ⟨i, hi⟩
          have hαB₁ : α ∈ₘ B₁ := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ_B₁).1.1 _ hi)).2
          exact hd_lam.2.2 α (hB₁_sub_inacc α hαB₁) (fun x hx => hall_sA x α hx (hB₁_subA α hαB₁)))
          (mem_omegaM_succ hm) hγ_inacc hj
        have hγj_in := mem_inaccGtM.mp (hB₁_sub_inacc _ (appM_mem (mem_incTuplesM.mp hγ_B₁).1 hj))
        exact ⟨hlc, levyCond_mem_colAllM hκ hlam_reg.1 hγj_in.2.1 hγj_in.1 hlam_lt hlc⟩
      have hvz_j : ∀ j : M, j ∈ₘ succOrdM m →
          (v_z ⬝ₘ j) = ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)) := fun j hj => by
        dsimp only [v_z]
        have h := appM_glueTail_ge (κ := κ) (k := emptyM M) (m := m) (v_low := emptyM M) (b_tail := b_star) (z := z)
          (fun _ _ h0 => (notMem_emptyM _ h0).elim)
          (fun j' hj' _ => by rw [hg_eq, hx_eq]; exact (hb_col_j j' hj').2) hj (notMem_emptyM j)
        rwa [hg_eq, hx_eq] at h
      have hvz_tc : IsTailCond κ d_lam (succOrdM m) γ v_z :=
        ⟨glueTail_isFuncM (fun _ _ h0 => (notMem_emptyM _ h0).elim)
          (fun j' hj' _ => by rw [hg_eq, hx_eq]; exact (hb_col_j j' hj').2),
         fun j hj => by rw [hvz_j j hj]; exact (hb_col_j j hj).1⟩
      -- Show `qTail γ ⬝ₘ j ⊆ₘ v_z ⬝ₘ j` for all `j ∈ₘ succOrdM m`, ruling out Branch 2 of `hpred_z`!
      have hqT_sub_vz : ∀ j : M, j ∈ₘ succOrdM m → (qTail γ ⬝ₘ j) ⊆ₘ (v_z ⬝ₘ j) := fun j hj => by
        have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
        have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
        have hsn_Bq : snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) B_q :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp (hsn_Ainf j hj)).1 hAinf_subBq, (mem_incTuplesM.mp (hsn_Ainf j hj)).2⟩
        have hres_sn : restrictM (snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)) j = restrictM γ j :=
          isFuncM_ext (isFuncM_restrict (mem_incTuplesM.mp (hsn_Ainf j hj)).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)))
            (isFuncM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub) fun i hi => by
            rw [appM_restrict (mem_incTuplesM.mp (hsn_Ainf j hj)).1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hi,
                appM_snocSeqM_lt hj_om (isFuncM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub) (appM_mem hx_fn hj) hi]
        have hb0_sub := (hrb_star j hj_om _ (hsn_Ainf j hj)).2.1
        rw [(hrb_init_eval j _ hj_om hsn_Bq).2] at hb0_sub
        -- Now `(qTail γ ⬝ₘ j) = (qTail (snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)) ⬝ₘ j)` via `qHead` agreement + `hBq_stab`!
        have hγ_res_sj : restrictM γ (succOrdM j) ∈ₘ incTuplesM (succOrdM j) B_q := by
          have hsub : succOrdM j ⊆ₘ succOrdM m := fun z hz => (mem_succOrdM.mp hz).elim (fun h => h ▸ hj) (hj_sub z)
          refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγ_Bq).1 hsub, fun i₁ i₂ h₁ h₂ h12 => ?_⟩
          rw [appM_restrict (mem_incTuplesM.mp hγ_Bq).1 hsub h₁, appM_restrict (mem_incTuplesM.mp hγ_Bq).1 hsub h₂]
          exact (mem_incTuplesM.mp hγ_Bq).2 i₁ i₂ (hsub i₁ h₁) (hsub i₂ h₂) h12
        have hqT_same1 : (qTail (restrictM γ (succOrdM j)) ⬝ₘ j) = (qTail (snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j)) ⬝ₘ j) :=
          hBq_stab j hj_om _ _ hγ_res_sj hsn_Bq fun i hi => by
            rw [appM_restrict (mem_incTuplesM.mp hγ_Bq).1 (fun z hz => (mem_succOrdM.mp hz).elim (fun h => h ▸ hj) (hj_sub z)) (mem_succOrdM.mpr (Or.inr hi)),
                appM_snocSeqM_lt hj_om (isFuncM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub) (appM_mem hx_fn hj) hi,
                appM_restrict (mem_incTuplesM.mp hγ_Ainf).1 hj_sub hi]
        have hqT_same2 : (qTail γ ⬝ₘ j) = (qTail (restrictM γ (succOrdM j)) ⬝ₘ j) := by
          rw [(hqTail_cond m γ hm hγ_B₁).2 j hj]
          -- Same 1-line `H₁` argument: both equal `q0' ⬝ₘ addM d j`!
          have hγ_res_B₁ : restrictM γ (succOrdM j) ∈ₘ incTuplesM (succOrdM j) B₁ :=
            mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ_res_sj).1 hBq_subB₁, (mem_incTuplesM.mp hγ_res_sj).2⟩
          obtain ⟨hran_j_B₁, hcard_j, _⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans hB₁_sub_inacc (sepM_sub _)) hj_om hγ_res_B₁
          obtain ⟨hpjB₁_P, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB₁_P hran_j_B₁
          obtain ⟨H₁, hqγ_H₁, hH₁⟩ := exists_generic_filter ℙ₁ hqγ_P
          have hpγB₁_H₁ := hH₁.upward hqγ_H₁ hpγB₁_P hqγ_le_B₁
          have hran_j_sub : ranM (restrictM γ (succOrdM j)) ⊆ₘ ranM γ := fun y hy => by
            rcases mem_ranM.mp hy with ⟨i, hi⟩; exact mem_ranM.mpr ⟨i, (mem_restrictM.mp hi).1⟩
          have hple_j : ple ℙ₁ (opairM (s ∪ₘ ranM γ) (B₁ \ₘ strictBoundM (ranM γ)))
              (opairM (s ∪ₘ ranM (restrictM γ (succOrdM j))) (B₁ \ₘ strictBoundM (ranM (restrictM γ (succOrdM j))))) := by
            refine opairM_ple_prikryPoset hκ hωκ hU hpγB₁_P hpjB₁_P
              (fun w hw => (mem_unionM.mp hw).elim (fun h => mem_unionM.mpr (Or.inl h)) (fun h => mem_unionM.mpr (Or.inr (hran_j_sub w h))))
              (fun w hw => mem_sdiffM.mpr ⟨(mem_sdiffM.mp hw).1, fun hsb => (mem_sdiffM.mp hw).2 (strictBoundM_sub_of_sub hran_j_sub w hsb)⟩)
              (fun w hw => ?_)
            obtain ⟨hw1, hw2⟩ := mem_sdiffM.mp hw
            rcases mem_unionM.mp hw1 with hws | hwγ
            · exact (hw2 (mem_unionM.mpr (Or.inl hws))).elim
            · rcases mem_ranM.mp hwγ with ⟨i, hi⟩
              have hi_sm := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ_B₁).1.1 _ hi)).1
              have hw_eq : w = (γ ⬝ₘ i) := (appM_eq_of_mem (mem_incTuplesM.mp hγ_B₁).1 hi).symm
              have hnot_i : ¬ (i ∈ₘ succOrdM j) := fun hisj =>
                hw2 (mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨i, mem_restrictM.mpr ⟨hi, i, hisj, w, rfl⟩⟩)))
              refine mem_sdiffM.mpr ⟨(mem_finSubM.mp hran_B₁).1 w hwγ, fun hsb => ?_⟩
              rcases mem_sUnionM.mp hsb with ⟨sb, hsb_img, hw_sb⟩
              rcases (mem_imageM defFn1_succOrdM).mp hsb_img with ⟨y, hy_ran, rfl⟩
              have hwy := mem_succOrdM.mp hw_sb
              rcases mem_ranM.mp hy_ran with ⟨i', hi'⟩
              have hi'_sj := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ_res_B₁).1.1 _ hi')).1
              have hy_eq : y = (γ ⬝ₘ i') := (appM_eq_of_mem (mem_incTuplesM.mp hγ_B₁).1 (mem_restrictM.mp hi').1).symm
              have hi'_lt_i : i' ∈ₘ i := by
                rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ (mem_omegaM_succ hj_om) i' hi'_sj))
                    (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i hi_sm)) with h | rfl | h
                · exact h
                · exact (hnot_i hi'_sj).elim
                · exact (hnot_i ((isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hj_om)).1 i' hi'_sj i h)).elim
              have hy_lt_w : y ∈ₘ w := by
                rw [hy_eq, hw_eq]
                exact (mem_incTuplesM.mp hγ_B₁).2 i' i
                  ((isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 i hi_sm i' hi'_lt_i) hi_sm hi'_lt_i
              rcases hwy with rfl | hlt
              · exact mem_irreflM _ hy_lt_w
              · exact mem_asymmM hlt hy_lt_w
          have hpjB₁_H₁ := hH₁.upward hpγB₁_H₁ hpjB₁_P hple_j
          obtain ⟨_, hlc, hq0_in, _, _, hSfn_γ⟩ := hSfn_H₁ hran_B₁ hH₁ hpγB₁_H₁
          obtain ⟨_, _, _, _, _, hSfn_j⟩ := hSfn_H₁ hran_j_B₁ hH₁ hpjB₁_H₁
          have hqh_γ := hqHead_spec hran_B₁
          have hqh_j := hqHead_spec hran_j_B₁
          have hmγ := (mem_sepM _).mp (opairM_appM_mem hqh_γ.1 (hcard_ran.symm ▸ addM_strict_mono_right hd_om hj_om (mem_omegaM_succ hm) hj))
          have hmj := (mem_sepM _).mp (opairM_appM_mem hqh_j.1 (hcard_j.symm ▸ addM_strict_mono_right hd_om hj_om (mem_omegaM_succ hj_om) (mem_succOrdM.mpr (Or.inl rfl))))
          have h1 : opairM (embedG ℙ₁ hH₁ (addM d j)) (embedG ℙ₁ hH₁ (qHead (ranM γ) ⬝ₘ addM d j)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ := by
            rcases (hSfn_γ _ (mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hmγ.1⟩)))).mp hmγ.2 with ⟨_, h⟩ | ⟨h01, _⟩
            · rwa [sndM_opairM, embedG_opairM] at h
            · rw [fstM_opairM] at h01; exact (notMem_emptyM _ (h01 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
          have h2 : opairM (embedG ℙ₁ hH₁ (addM d j)) (embedG ℙ₁ hH₁ (qHead (ranM (restrictM γ (succOrdM j))) ⬝ₘ addM d j)) ∈ₘ mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩ := by
            rcases (hSfn_j _ (mem_unionM.mpr (Or.inl (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hmj.1⟩)))).mp hmj.2 with ⟨_, h⟩ | ⟨h01, _⟩
            · rwa [sndM_opairM, embedG_opairM] at h
            · rw [fstM_opairM] at h01; exact (notMem_emptyM _ (h01 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
          rw [realize_levyCondCharF] at hlc
          obtain ⟨_, _, huniq⟩ := ((hlc _).mp hq0_in).2.1 (embedG ℙ₁ hH₁ (addM d j))
            (embedG_omegaM ℙ₁ hH₁ ▸ (embedG_mem_iff ℙ₁ hH₁).mpr (addM_mem_omegaM hd_om hj_om))
          rw [(hqTail_cond j _ hj_om hγ_res_B₁).2 j (mem_succOrdM.mpr (Or.inl rfl))]
          exact (embedG_inj ℙ₁ hH₁).mp ((huniq _ h1).trans (huniq _ h2).symm)
        rw [hqT_same2, hqT_same1, hvz_j j hj]
        exact hb0_sub
      have hS_in_z : opairM (succOrdM (emptyM M))
          (opairM (opairM (subImgM z I) (concatHeadTail d (succOrdM m) u_star v_z)) ((tt_seq ⬝ₘ m) ⬝ₘ I)) ∈ₘ Sfn (ranM γ) := by
        rcases hpred_z with ⟨_, hS_in⟩ | ⟨_, j, hj, a, hav, haq, hne⟩
        · exact hS_in
        · exfalso
          rcases mem_domM.mp haq with ⟨w, hw⟩
          have hw_vz : opairM a w ∈ₘ (v_z ⬝ₘ j) := hqT_sub_vz j hj _ hw
          have he1 : ((v_z ⬝ₘ j) ⬝ₘ a) = w := appM_eq_of_mem (hvz_tc.2 j hj).1 hw_vz
          have he2 : ((qTail γ ⬝ₘ j) ⬝ₘ a) = w := appM_eq_of_mem ((hqTail_cond m γ hm hγ_B₁).1.2 j hj).1 hw
          exact hne (he1.trans he2.symm)
      -- Now package `u_head := concatHeadTail d (succOrdM m) u_star v_z` and `x_img := subImgM z I`!
      refine ⟨concatHeadTail d (succOrdM m) u_star v_z, subImgM z I, fun p => ?_, hsubImg_iff I hI, ?_⟩
      · rw [mem_concatHeadTail]
        have hu_star_base : u_star ∈ₘ ℙ_base.P := ((mem_conePoset_iff ℙ_base hu_init_P).mp hu_star_cone).1
        have hu_star_fn := ((mem_levyBasePoset_iff hκ hs).mp hu_star_base).1
        constructor
        · rintro (hpu | ⟨j, hj, rfl⟩)
          · left; refine ⟨hpu, ?_⟩
            rcases mem_prodM.mp (hu_star_fn.1 p hpu) with ⟨i, hi, _, _, rfl⟩
            rwa [fstM_opairM]
          · right; exact ⟨j, hj, by rw [hvz_j j hj]⟩
        · rintro (⟨hpu, _⟩ | ⟨j, hj, rfl⟩)
          · exact Or.inl hpu
          · exact Or.inr ⟨j, hj, by rw [hvz_j j hj]⟩
      · -- Prove `Forces ℙ₁ q_γ (decMemF φ_dec) ...` via `forces_of_forall_generic` + `hSfn_H₁`!
        let tup : Fin (7 + k) → PName ℙ₁ :=
          Fin.append ![⟨checkM ℙ₁ (subImgM z I), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (concatHeadTail d (succOrdM m) u_star v_z), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ ((tt_seq ⬝ₘ m) ⬝ₘ I), isPName_checkM ℙ₁ _⟩,
                       ⟨τ_q0, hτ_q0⟩, ⟨τ_P₂_P, hτ_P₂_P⟩,
                       ⟨checkM ℙ₁ (omegaM M), isPName_checkM ℙ₁ _⟩,
                       ⟨checkM ℙ₁ (addM d (succOrdM m)), isPName_checkM ℙ₁ _⟩] (fun i => ⟨τ_ps i, hτ_ps i⟩)
        have hvec_n : (fun l : Fin (7 + k) => (tup l).1) =
            Fin.append ![checkM ℙ₁ (subImgM z I), checkM ℙ₁ (concatHeadTail d (succOrdM m) u_star v_z),
                         checkM ℙ₁ ((tt_seq ⬝ₘ m) ⬝ₘ I), τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M),
                         checkM ℙ₁ (addM d (succOrdM m))] τ_ps := by
          funext l; refine Fin.addCases (fun a => ?_) (fun b => ?_) l
          · simp only [tup, Fin.append_left]
            refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
              (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))))))) a
          · simp only [tup, Fin.append_right]
        rw [← hvec_n]
        apply forces_of_forall_generic ℙ₁ hqγ_P (decMemF φ_dec)
        intro H₁ hH₁ hqγ_H₁
        have hpγB₁_H₁ := hH₁.upward hqγ_H₁ hpγB₁_P hqγ_le_B₁
        obtain ⟨_, _, _, _, _, hSfn_iff⟩ := hSfn_H₁ hran_B₁ hH₁ hpγB₁_H₁
        have hpa : opairM (succOrdM (emptyM M))
            (opairM (opairM (subImgM z I) (concatHeadTail d (succOrdM m) u_star v_z)) ((tt_seq ⬝ₘ m) ⬝ₘ I)) ∈ₘ Xfn (ranM γ) := by
          obtain ⟨h1, hc_M⟩ := opairM_mem_prodM.mp hamb_z
          obtain ⟨hx_top, _⟩ := opairM_mem_prodM.mp h1
          have hcht_mem := (hsplice_in_P₂ hm hγ_B₁ ((mem_conePoset_iff ℙ_base hu_init_P).mp hu_star_cone).1 hvz_tc).1
          exact mem_unionM.mpr (Or.inr (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
            opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hx_top, hcard_ran.symm ▸ hcht_mem⟩, hc_M⟩⟩))
        rcases (hSfn_iff _ hpa).mp hS_in_z with ⟨h10, _⟩ | ⟨_, hdec⟩
        · rw [fstM_opairM] at h10; exact (notMem_emptyM _ (h10.symm ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
        · rw [sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, hcard_ran] at hdec
          have hvec : (fun l : Fin (7 + k) => mkExt ℙ₁ hH₁ (tup l)) =
              Fin.append ![embedG ℙ₁ hH₁ (subImgM z I), embedG ℙ₁ hH₁ (concatHeadTail d (succOrdM m) u_star v_z),
                           embedG ℙ₁ hH₁ ((tt_seq ⬝ₘ m) ⬝ₘ I), mkExt ℙ₁ hH₁ ⟨τ_q0, hτ_q0⟩,
                           mkExt ℙ₁ hH₁ ⟨τ_P₂_P, hτ_P₂_P⟩, omegaM (ForcingExt ℙ₁ hH₁),
                           embedG ℙ₁ hH₁ (addM d (succOrdM m))] (fun i => mkExt ℙ₁ hH₁ ⟨τ_ps i, hτ_ps i⟩) := by
            funext l; refine Fin.addCases (fun a => ?_) (fun b => ?_) l
            · simp only [tup, Fin.append_left]
              refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
                (Fin.cases rfl (Fin.cases (embedG_omegaM ℙ₁ hH₁) (Fin.cases rfl (fun l' => l'.elim0))))))) a
            · simp only [tup, Fin.append_right]
          rwa [hvec]

end Collapse
end Erdos623


