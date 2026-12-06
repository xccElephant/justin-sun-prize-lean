/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Claim27
public import Erdos474.Shelah88.PrelimForcing

/-!
# `[Sh88]` Claim 2.6 Algebra & Indiscernible Extraction (`Claim26Alg`)

Given a measurable cardinal `κ` with normal ultrafilter `U`, a clean Shelah iteration
`IsCleanShelahIterM κ Q` of length `κ`, a coloring specification `IsColorSpecM (P_κ) κ D`,
a club `C ⊆ κ`, an ordinal `α₀ < κ`, and a base condition `p₀ ∈ P_κ` with `domM p₀ ⊆ α₀`:

1. Constructs a surjection `valDec : ω₁ → valSpaceM M` and finite-condition decoder `condOf`.
2. Builds a countable (hence `≤ ω₁`) tagged algebra `S` on `κ` encoding:
   - 0-ary constants for `domM p₀`,
   - binary `opSB` enumerating `⋃_{u ∈ [ω₁]^{≤ 2}} N^β_u` for every square-bracket stage `β < κ`,
   - `2n`-ary `opP_n` and `(2n+3)`-ary `opD_n` testing membership in `P_κ` and `D`,
   - Skolem witness operations `opWK_n, opWL_n, opWU_n` for `D`-density.
3. Applies `measurable_indiscernible_system` to `C ∩ closure_points(S)` and extracts Clauses A–D
   (plus `IsColorSpecM (P_δ) δ D_δ`) for the resulting indiscernible system `(δ, θ, N, h)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Cardinality of `valSpaceM` and Surjection `valDec : ω₁ → valSpaceM` -/

lemma cardLeM_cohenCondsM : CardLeM (cohenCondsM M) (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω_le_ω₁ : CardLeM ω ω₁ := cardLeM_of_subM hω₁_inf.2
  have hI_le : CardLeM (imageM ω (DefFn2.fix_right defFn2_funsM (natToM M 2))) ω₁ :=
    cardLeM_trans (cardLeM_imageM (DefFn2.fix_right defFn2_funsM (natToM M 2)) fun _ => mem_imageM _) hω_le_ω₁
  refine cardLeM_sUnion hω₁_inf hI_le fun A hA => ?_
  rcases (mem_imageM _).mp hA with ⟨n, hn, rfl⟩
  have hn_fin : IsFiniteM n := isFiniteM_iff_cardM_mem_omegaM.mpr
    (by rw [cardM_eq_self (omegaM_mem_isCardinal hn)]; exact hn)
  have h2_fin : IsFiniteM (natToM M 2) := isFiniteM_iff_cardM_mem_omegaM.mpr
    (by rw [cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 2))]; exact natToM_mem_omegaM 2)
  have hpow_le : CardLeM (powersetM (prodM n (natToM M 2))) ω :=
    powersetM_countable_of_finite (isFiniteM_prod hn_fin h2_fin)
  have hfuns_sub : funsM n (natToM M 2) ⊆ₘ powersetM (prodM n (natToM M 2)) := fun f hf =>
    mem_powersetM.mpr (mem_funsM.mp hf).1
  exact cardLeM_trans (cardLeM_of_subM hfuns_sub) (cardLeM_trans hpow_le hω_le_ω₁)

lemma cardLeM_valSpaceM : CardLeM (valSpaceM M) (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hsb : CardLeM (sbCondsM M) ω₁ := cardLeM_finSubM hω₁_inf (cardLeM_refl ω₁)
  exact cardLeM_union hω₁_inf cardLeM_cohenCondsM hsb

/-- From `CardLeM Y X` and `y₀ ∈ Y`, construct an internal surjection `s : X → Y`. -/
lemma exists_surj_of_cardLeM {X Y y₀ : M} (hle : CardLeM Y X) (hy₀ : y₀ ∈ₘ Y) :
    ∃ s : M, IsFuncM s X Y ∧ ∀ y : M, y ∈ₘ Y → ∃ x : M, x ∈ₘ X ∧ (s ⬝ₘ x) = y := by
  obtain ⟨f, hf⟩ := hle
  have hrel : Def1 M (fun q =>
      opairM (sndM q) (fstM q) ∈ₘ f ∨ (¬ (fstM q ∈ₘ ranM f) ∧ sndM q = y₀)) := by
    have h1 : Def1 M (fun q => opairM (sndM q) (fstM q) ∈ₘ f) := by
      have h3 : Def3 M (fun q a b => sndM q = a ∧ fstM q = b ∧ opairM a b ∈ₘ f) := by
        have h3c : Def3 M (fun _ a b => opairM a b ∈ₘ f) := by
          have hd2 : Def2 M (fun a b => opairM a b ∈ₘ f) :=
            (Def2.ex_of_def3 (defFn2_opairM.and (Def3.of_def1_2 (Def1.mem_const f)))).iff_of_equiv
              fun a b => ⟨fun ⟨p, hp, hpf⟩ => hp ▸ hpf, fun h => ⟨opairM a b, rfl, h⟩⟩
          exact Def3.of_def2_12 hd2
        exact (Def3.of_def2_01 defFn1_sndM).and ((Def3.of_def2_02 defFn1_fstM).and h3c)
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun q =>
        ⟨fun ⟨a, b, ha, hb, hf'⟩ => ha ▸ hb ▸ hf', fun h => ⟨sndM q, fstM q, rfl, rfl, h⟩⟩
    have h2 : Def1 M (fun q => ¬ (fstM q ∈ₘ ranM f) ∧ sndM q = y₀) :=
      (Def1.comp_fn defFn1_fstM (Def1.mem_const (ranM f))).not.and
        (Def1.comp_fn defFn1_sndM (Def1.eq_const y₀))
    exact h1.or h2
  let s : M := sepM (prodM X Y) hrel
  have hs_fn : IsFuncM s X Y := by
    refine ⟨fun q hq => ((mem_sepM hrel).mp hq).1, fun x hx => ?_⟩
    by_cases hxr : x ∈ₘ ranM f
    · rcases mem_ranM.mp hxr with ⟨y, hyx⟩
      have hyY : y ∈ₘ Y := (opairM_mem_prodM.mp (hf.1.1 _ hyx)).1
      refine ⟨y, hyY, (mem_sepM hrel).mpr ⟨opairM_mem_prodM.mpr ⟨hx, hyY⟩,
          Or.inl (by simpa [fstM_opairM, sndM_opairM] using hyx)⟩, fun y' hy' => ?_⟩
      rcases (mem_sepM hrel).mp hy' with ⟨hprod, hcase⟩
      have hy'Y : y' ∈ₘ Y := (opairM_mem_prodM.mp hprod).2
      rcases hcase with h1 | ⟨hnot, _⟩
      · simp only [fstM_opairM, sndM_opairM] at h1
        exact hf.2 y' hy'Y y hyY ((appM_eq_of_mem hf.1 h1).trans (appM_eq_of_mem hf.1 hyx).symm)
      · simp only [fstM_opairM] at hnot; exact (hnot hxr).elim
    · refine ⟨y₀, hy₀, (mem_sepM hrel).mpr ⟨opairM_mem_prodM.mpr ⟨hx, hy₀⟩,
          Or.inr ⟨by simpa [fstM_opairM] using hxr, by simp [sndM_opairM]⟩⟩, fun y' hy' => ?_⟩
      rcases (mem_sepM hrel).mp hy' with ⟨_, hcase⟩
      rcases hcase with h1 | ⟨_, h2⟩
      · simp only [fstM_opairM, sndM_opairM] at h1
        exact (hxr (mem_ranM.mpr ⟨y', h1⟩)).elim
      · simpa [sndM_opairM] using h2
  exact ⟨s, hs_fn, fun y hy => ⟨f ⬝ₘ y, appM_mem hf.1 hy, appM_eq_of_mem hs_fn
    ((mem_sepM hrel).mpr ⟨opairM_mem_prodM.mpr ⟨appM_mem hf.1 hy, hy⟩,
      Or.inl (by simpa [fstM_opairM, sndM_opairM] using opairM_appM_mem hf.1 hy)⟩)⟩⟩

lemma exists_valDec :
    ∃ valDec : M, IsFuncM valDec (succCardM (omegaM M)) (valSpaceM M) ∧
      ∀ v : M, v ∈ₘ valSpaceM M → ∃ ι : M, ι ∈ₘ succCardM (omegaM M) ∧ (valDec ⬝ₘ ι) = v :=
  exists_surj_of_cardLeM cardLeM_valSpaceM (mem_unionM.mpr (Or.inl emptyM_mem_cohenCondsM))

/-! ### 2. Finite-Condition Decoding `condOf` and Tuple Packing -/

/-- Decode a finite partial function from a `2n`-tuple `t` (first `n` entries = coordinates,
last `n` entries = `valDec`-indices). -/
noncomputable def condOf (valDec n t : M) : M :=
  imageM n (defFn1_comp_pair (DefFn2.fix_left defFn2_appM t)
    (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_addM n) (DefFn2.fix_left defFn2_appM t))
      (DefFn2.fix_left defFn2_appM valDec)) defFn2_opairM)

lemma mem_condOf {valDec n t r : M} :
    r ∈ₘ condOf valDec n t ↔
      ∃ i : M, i ∈ₘ n ∧ r = opairM (t ⬝ₘ i) (valDec ⬝ₘ (t ⬝ₘ addM n i)) := by
  dsimp only [condOf]
  rw [mem_imageM]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma defFn2_condOf (valDec : M) : DefFn2 M (condOf valDec) := by
  have h3 : Def3 M (fun n t y => ∀ r : M, r ∈ₘ y ↔ ∃ i : M, i ∈ₘ n ∧ r = opairM (t ⬝ₘ i) (valDec ⬝ₘ (t ⬝ₘ addM n i))) := by
    have hbody : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ ∃ i : M, i ∈ₘ xs 0 ∧ xs 3 = opairM (xs 1 ⬝ₘ i) (valDec ⬝ₘ (xs 1 ⬝ₘ addM (xs 0) i))) := by
      have h9 : Definable M (fun ys : Fin 9 → M =>
          ys 4 ∈ₘ ys 0 ∧ (ys 1 ⬝ₘ ys 4) = ys 5 ∧ addM (ys 0) (ys 4) = ys 6 ∧
          (ys 1 ⬝ₘ ys 6) = ys 7 ∧ (valDec ⬝ₘ ys 7) = ys 8 ∧ opairM (ys 5) (ys 8) = ys 3) :=
        (Definable.mem 4 0).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)).and
            ((defFn2_addM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
                (((DefFn2.fix_left defFn2_appM valDec).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8)).and
                  (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 3))))))
      have hex := (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9))))).iff_of_equiv
        (Q := fun xs : Fin 4 → M => ∃ i : M, i ∈ₘ xs 0 ∧ xs 3 = opairM (xs 1 ⬝ₘ i) (valDec ⬝ₘ (xs 1 ⬝ₘ addM (xs 0) i))) fun xs =>
        ⟨fun ⟨i, a, b, c, d, h1, h2, h3, h4, h5, h6⟩ => by
           have h2' : (xs 1 ⬝ₘ i) = a := h2; have h3' : addM (xs 0) i = b := h3
           have h4' : (xs 1 ⬝ₘ b) = c := h4; have h5' : (valDec ⬝ₘ c) = d := h5
           exact ⟨i, h1, by rw [h2', h3', h4', h5']; exact h6.symm⟩,
         fun ⟨i, h1, heq⟩ => ⟨i, xs 1 ⬝ₘ i, addM (xs 0) i, xs 1 ⬝ₘ addM (xs 0) i, valDec ⬝ₘ (xs 1 ⬝ₘ addM (xs 0) i),
           h1, rfl, rfl, rfl, rfl, heq.symm⟩⟩
      exact (Definable.mem 3 2).iff hex
    exact Definable.all hbody
  exact h3.iff_of_equiv fun n t y =>
    ⟨fun h => extM fun r => mem_condOf.trans (h r).symm,
     fun h r => by rw [← h]; exact mem_condOf⟩

private lemma def1_of_pair_def2 {R : M → M → Prop} (hR : Def2 M R) :
    Def1 M (fun q => R (fstM q) (sndM q)) := by
  have h3 : Definable M (fun xs : Fin 3 → M => fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2 ∧ R (xs 1) (xs 2)) :=
    (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
      ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (hR.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))
  exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : fstM (xs 0) = a := h1; have h2' : sndM (xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
     fun h => ⟨fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩⟩

private lemma addM_split_omega {a b j : M} (_ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M)
    (hj : j ∈ₘ addM a b) : j ∈ₘ a ∨ ∃ i : M, i ∈ₘ b ∧ j = addM a i := by
  have hP : Def1 M (fun m => m ∈ₘ omegaM M → ∀ x : M, x ∈ₘ addM a m → x ∈ₘ a ∨ ∃ i : M, i ∈ₘ m ∧ x = addM a i) := by
    have hbody : Definable M (fun xs : Fin 2 → M =>
        xs 1 ∈ₘ addM a (xs 0) → xs 1 ∈ₘ a ∨ ∃ i : M, i ∈ₘ xs 0 ∧ xs 1 = addM a i) := by
      have h1 : Definable M (fun xs : Fin 2 → M => xs 1 ∈ₘ addM a (xs 0)) :=
        (Definable.ex (((DefFn2.fix_left defFn2_addM a).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (Definable.mem 1 2))).iff_of_equiv fun xs =>
          ⟨fun ⟨v, hv, h⟩ => by have hv' : addM a (xs 0) = v := hv; rw [hv']; exact h, fun h => ⟨addM a (xs 0), rfl, h⟩⟩
      have h2 : Definable M (fun xs : Fin 2 → M => xs 1 ∈ₘ a) := (Def1.mem_const a).reindex (fun _ : Fin 1 => 1)
      have h3 : Definable M (fun xs : Fin 2 → M => ∃ i : M, i ∈ₘ xs 0 ∧ xs 1 = addM a i) :=
        Definable.ex ((Definable.mem 2 0).and
          (((DefFn2.fix_left defFn2_addM a).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1)).iff_of_equiv fun _ => eq_comm))
      exact h1.imp (h2.or h3)
    exact (Def1.mem_const (omegaM M)).imp (Definable.all hbody)
  exact omegaM_ind hP
    (fun _ x hx => Or.inl (by rwa [addM_zero] at hx))
    (fun m hm ih _ x hx => by
      rw [addM_succ a hm] at hx
      rcases mem_succOrdM.mp hx with rfl | hlt
      · exact Or.inr ⟨m, mem_succOrdM.mpr (Or.inl rfl), rfl⟩
      · rcases ih hm x hlt with h1 | ⟨i, hi, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, mem_succOrdM.mpr (Or.inr hi), rfl⟩)
    b hb hb j hj

/-- Every `p ∈ finPartFunsM α` with `domM p ⊆ X` and `ω₁ ⊆ X` is decoded by `condOf valDec n t`
for `n = cardM (domM p) ∈ ω` and some `t ∈ funsM (doubleM n) X` whose second half lands in `ω₁`. -/
lemma exists_code_of_finPartFunsM {valDec α X p : M}
    (hval_surj : ∀ v : M, v ∈ₘ valSpaceM M → ∃ ι : M, ι ∈ₘ succCardM (omegaM M) ∧ (valDec ⬝ₘ ι) = v)
    (hα_ord : IsOrdinalM α) (hp : p ∈ₘ finPartFunsM α)
    (hdomX : domM p ⊆ₘ X) (hω₁X : succCardM (omegaM M) ⊆ₘ X) :
    let n := cardM (domM p)
    n ∈ₘ omegaM M ∧ ∃ t : M, t ∈ₘ funsM (doubleM n) X ∧
      (∀ i : M, i ∈ₘ n → (t ⬝ₘ i) ∈ₘ domM p) ∧
      (∀ i : M, i ∈ₘ n → (t ⬝ₘ addM n i) ∈ₘ succCardM (omegaM M)) ∧
      condOf valDec n t = p := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  set n := cardM (domM p)
  have hfin := domM_isFiniteM_of_finPartFunsM hp
  have hnω : n ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp hfin
  have hdom_sub := domM_sub_of_finPartFunsM hp
  have hsp := ordCollapseM_fin_dom hα_ord hdom_sub hfin
  set c := ordCollapseM (domM p)
  have hpre_rel : Def2 M (fun i ι => (valDec ⬝ₘ ι) = (p ⬝ₘ (c ⬝ₘ i))) := by
    have h4 : Definable M (fun xs : Fin 4 → M => (valDec ⬝ₘ xs 1) = xs 2 ∧ (c ⬝ₘ xs 0) = xs 3 ∧ (p ⬝ₘ xs 3) = xs 2) :=
      ((DefFn2.fix_left defFn2_appM valDec).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
        (((DefFn2.fix_left defFn2_appM c).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          ((DefFn2.fix_left defFn2_appM p).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
      ⟨fun ⟨v, ci, h1, h2, h3⟩ => by have h1' : (valDec ⬝ₘ xs 1) = v := h1; have h2' : (c ⬝ₘ xs 0) = ci := h2; have h3' : (p ⬝ₘ ci) = v := h3; dsimp only; rw [h1', ← h3', ← h2'],
       fun h => ⟨p ⬝ₘ (c ⬝ₘ xs 0), c ⬝ₘ xs 0, h, rfl, rfl⟩⟩
  let PreSet : M → M := fun i => sepM ω₁ (Def1.of_def2_left i hpre_rel)
  have hPre_def : DefFn1 M PreSet := by
    have h3 : Def3 M (fun i y ι => ι ∈ₘ y ↔ ι ∈ₘ ω₁ ∧ (valDec ⬝ₘ ι) = (p ⬝ₘ (c ⬝ₘ i))) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const ω₁)).and (Def3.of_def2_02 hpre_rel))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun i y =>
      ⟨fun h => extM fun ι => (mem_sepM _).trans (h ι).symm, fun h ι => by rw [← h]; exact mem_sepM _⟩
  have hPre_ne : ∀ A : M, A ∈ₘ imageM n hPre_def → ∃ ι : M, ι ∈ₘ A := fun A hA => by
    rcases (mem_imageM hPre_def).mp hA with ⟨i, hi, rfl⟩
    have hci : (c ⬝ₘ i) ∈ₘ domM p := appM_mem hsp.2.1.1.1 hi
    have hv : (p ⬝ₘ (c ⬝ₘ i)) ∈ₘ valSpaceM M := appM_mem (isFuncM_of_finPartFunsM hp) hci
    obtain ⟨ι, hιω₁, hιeq⟩ := hval_surj _ hv
    exact ⟨ι, (mem_sepM _).mpr ⟨hιω₁, hιeq⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hPre_ne
  have hrel_t : Def2 M (fun j y =>
      (j ∈ₘ n ∧ y = (c ⬝ₘ j)) ∨ (∃ i : M, i ∈ₘ n ∧ j = addM n i ∧ y = (ch ⬝ₘ PreSet i))) := by
    have h1 : Def2 M (fun j y => j ∈ₘ n ∧ y = (c ⬝ₘ j)) :=
      (Def2.of_def1_left (Def1.mem_const n)).and ((DefFn2.fix_left defFn2_appM c).iff_of_equiv fun _ _ => eq_comm)
    have h2 : Def2 M (fun j y => ∃ i : M, i ∈ₘ n ∧ j = addM n i ∧ y = (ch ⬝ₘ PreSet i)) :=
      Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const n)).and
        (((Def3.of_def2_02 ((DefFn2.fix_left defFn2_addM n).swap)).iff_of_equiv fun _ _ _ => eq_comm).and
          (Def3.of_def2_12 ((DefFn1.comp hPre_def (DefFn2.fix_left defFn2_appM ch)).swap.iff_of_equiv fun _ _ => eq_comm))))
    exact h1.or h2
  let t : M := sepM (prodM (doubleM n) X) (def1_of_pair_def2 hrel_t)
  have ht_fn : IsFuncM t (doubleM n) X := by
    refine ⟨fun q hq => ((mem_sepM _).mp hq).1, fun j hj => ?_⟩
    rcases addM_split_omega hnω hnω hj with hjn | ⟨i, hin, rfl⟩
    · have hcj : (c ⬝ₘ j) ∈ₘ X := hdomX _ (appM_mem hsp.2.1.1.1 hjn)
      refine ⟨c ⬝ₘ j, hcj, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hj, hcj⟩,
          by rw [fstM_opairM, sndM_opairM]; exact Or.inl ⟨hjn, rfl⟩⟩, fun y hy => ?_⟩
      rcases (mem_sepM _).mp hy with ⟨_, hc⟩
      rw [fstM_opairM, sndM_opairM] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨i, hin, heq, _⟩
      · rfl
      · exfalso
        have h1 : n ⊆ₘ addM n i := addM_le_right hnω (omegaM_isOrdinal.1 n hnω i hin)
        rw [heq] at hjn; exact mem_irreflM _ (h1 _ hjn)
    · have hpm : (ch ⬝ₘ PreSet i) ∈ₘ PreSet i := hch_mem _ ((mem_imageM hPre_def).mpr ⟨i, hin, rfl⟩)
      have hι_ω₁ : (ch ⬝ₘ PreSet i) ∈ₘ ω₁ := ((mem_sepM _).mp hpm).1
      refine ⟨ch ⬝ₘ PreSet i, hω₁X _ hι_ω₁, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hj, hω₁X _ hι_ω₁⟩,
          by rw [fstM_opairM, sndM_opairM]; exact Or.inr ⟨i, hin, rfl, rfl⟩⟩, fun y hy => ?_⟩
      rcases (mem_sepM _).mp hy with ⟨_, hc⟩
      rw [fstM_opairM, sndM_opairM] at hc
      rcases hc with ⟨hbad, _⟩ | ⟨i', hi', heq, rfl⟩
      · exfalso
        have h1 : n ⊆ₘ addM n i := addM_le_right hnω (omegaM_isOrdinal.1 n hnω i hin)
        exact mem_irreflM _ (h1 _ hbad)
      · have hii' : i = i' := addM_cancel_left hnω (omegaM_isOrdinal.1 n hnω i hin) (omegaM_isOrdinal.1 n hnω i' hi') heq
        rw [hii']
  have ht_lo : ∀ i : M, i ∈ₘ n → (t ⬝ₘ i) = (c ⬝ₘ i) := fun i hi => by
    have hi2 : i ∈ₘ doubleM n := addM_le_right hnω hnω i hi
    have hci : (c ⬝ₘ i) ∈ₘ X := hdomX _ (appM_mem hsp.2.1.1.1 hi)
    exact appM_eq_of_mem ht_fn ((mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hi2, hci⟩,
      by rw [fstM_opairM, sndM_opairM]; exact Or.inl ⟨hi, rfl⟩⟩)
  have ht_hi : ∀ i : M, i ∈ₘ n → (t ⬝ₘ addM n i) = (ch ⬝ₘ PreSet i) := fun i hi => by
    have hi2 : addM n i ∈ₘ doubleM n := addM_lt_addM_left hnω (omegaM_isOrdinal.1 n hnω i hi) hnω hi
    have hpm : (ch ⬝ₘ PreSet i) ∈ₘ PreSet i := hch_mem _ ((mem_imageM hPre_def).mpr ⟨i, hi, rfl⟩)
    have hι_ω₁ : (ch ⬝ₘ PreSet i) ∈ₘ ω₁ := ((mem_sepM _).mp hpm).1
    exact appM_eq_of_mem ht_fn ((mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hi2, hω₁X _ hι_ω₁⟩,
      by rw [fstM_opairM, sndM_opairM]; exact Or.inr ⟨i, hi, rfl, rfl⟩⟩)
  refine ⟨hnω, t, mem_funsM.mpr ht_fn,
    fun i hi => by rw [ht_lo i hi]; exact appM_mem hsp.2.1.1.1 hi,
    fun i hi => by rw [ht_hi i hi]; exact ((mem_sepM _).mp (hch_mem _ ((mem_imageM hPre_def).mpr ⟨i, hi, rfl⟩))).1,
    ?_⟩
  apply extM; intro r
  rw [mem_condOf]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [ht_lo i hi, ht_hi i hi]
    have hpm : (ch ⬝ₘ PreSet i) ∈ₘ PreSet i := hch_mem _ ((mem_imageM hPre_def).mpr ⟨i, hi, rfl⟩)
    rw [((mem_sepM _).mp hpm).2]
    exact opairM_appM_mem (isFuncM_of_finPartFunsM hp) (appM_mem hsp.2.1.1.1 hi)
  · intro hrp
    rcases mem_prodM.mp ((isFuncM_of_finPartFunsM hp).1 r hrp) with ⟨γ, hγ, v, _, rfl⟩
    have hv : v = (p ⬝ₘ γ) := (appM_eq_of_mem (isFuncM_of_finPartFunsM hp) hrp).symm
    obtain ⟨i, hi, hci⟩ := hsp.2.1.2 γ hγ
    refine ⟨i, hi, ?_⟩
    rw [ht_lo i hi, ht_hi i hi, hci, hv]
    have hpm : (ch ⬝ₘ PreSet i) ∈ₘ PreSet i := hch_mem _ ((mem_imageM hPre_def).mpr ⟨i, hi, rfl⟩)
    rw [((mem_sepM _).mp hpm).2, hci]

lemma condOf_compM_eq_pushCond {valDec n t f X Y : M}
    (hn : n ∈ₘ omegaM M) (hf_fn : IsFuncM f X Y)
    (ht_fn : IsFuncM t (doubleM n) X)
    (ht_hi_ω₁ : ∀ i : M, i ∈ₘ n → (t ⬝ₘ addM n i) ∈ₘ succCardM (omegaM M))
    (hf_fix_ω₁ : ∀ ι : M, ι ∈ₘ succCardM (omegaM M) → (f ⬝ₘ ι) = ι) :
    condOf valDec n (compM f t (doubleM n)) = pushCond f (condOf valDec n t) := by
  apply extM; intro r
  rw [mem_condOf, mem_pushCond]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi1 : i ∈ₘ doubleM n := addM_le_right hn hn i hi
    have hi2 : addM n i ∈ₘ doubleM n := addM_lt_addM_left hn (omegaM_isOrdinal.1 n hn i hi) hn hi
    rw [appM_compM ht_fn hf_fn hi1, appM_compM ht_fn hf_fn hi2, hf_fix_ω₁ _ (ht_hi_ω₁ i hi)]
    exact ⟨opairM (t ⬝ₘ i) (valDec ⬝ₘ (t ⬝ₘ addM n i)), mem_condOf.mpr ⟨i, hi, rfl⟩,
      by simp [fstM_opairM, sndM_opairM]⟩
  · rintro ⟨q, hq, rfl⟩
    rcases mem_condOf.mp hq with ⟨i, hi, rfl⟩
    have hi1 : i ∈ₘ doubleM n := addM_le_right hn hn i hi
    have hi2 : addM n i ∈ₘ doubleM n := addM_lt_addM_left hn (omegaM_isOrdinal.1 n hn i hi) hn hi
    refine ⟨i, hi, ?_⟩
    rw [appM_compM ht_fn hf_fn hi1, appM_compM ht_fn hf_fn hi2, hf_fix_ω₁ _ (ht_hi_ω₁ i hi),
        fstM_opairM, sndM_opairM]

/-- Prepend a finite prefix `pref ∈ funsM k X` to `t ∈ funsM m X`, producing `u ∈ funsM (addM k m) X`. -/
private lemma exists_prepend_tuple {k m X pref t : M}
    (hk : k ∈ₘ omegaM M) (hm : m ∈ₘ omegaM M)
    (hpref : IsFuncM pref k X) (ht : IsFuncM t m X) :
    ∃ u : M, IsFuncM u (addM k m) X ∧
      (∀ i : M, i ∈ₘ k → (u ⬝ₘ i) = (pref ⬝ₘ i)) ∧
      (∀ i : M, i ∈ₘ m → (u ⬝ₘ addM k i) = (t ⬝ₘ i)) := by
  have hrel : Def2 M (fun j y =>
      (j ∈ₘ k ∧ y = (pref ⬝ₘ j)) ∨ (∃ i : M, i ∈ₘ m ∧ j = addM k i ∧ y = (t ⬝ₘ i))) := by
    have h1 : Def2 M (fun j y => j ∈ₘ k ∧ y = (pref ⬝ₘ j)) :=
      (Def2.of_def1_left (Def1.mem_const k)).and ((DefFn2.fix_left defFn2_appM pref).iff_of_equiv fun _ _ => eq_comm)
    have h2 : Def2 M (fun j y => ∃ i : M, i ∈ₘ m ∧ j = addM k i ∧ y = (t ⬝ₘ i)) :=
      Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const m)).and
        (((Def3.of_def2_02 ((DefFn2.fix_left defFn2_addM k).swap)).iff_of_equiv fun _ _ _ => eq_comm).and
          (Def3.of_def2_12 ((DefFn2.fix_left defFn2_appM t).swap.iff_of_equiv fun _ _ => eq_comm))))
    exact h1.or h2
  let u := sepM (prodM (addM k m) X) (def1_of_pair_def2 hrel)
  have hu_fn : IsFuncM u (addM k m) X := by
    refine ⟨fun q hq => ((mem_sepM _).mp hq).1, fun j hj => ?_⟩
    rcases addM_split_omega hk hm hj with hjk | ⟨i, him, rfl⟩
    · refine ⟨pref ⬝ₘ j, appM_mem hpref hjk, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hj, appM_mem hpref hjk⟩,
          by rw [fstM_opairM, sndM_opairM]; exact Or.inl ⟨hjk, rfl⟩⟩, fun y hy => ?_⟩
      rcases (mem_sepM _).mp hy with ⟨_, hc⟩; rw [fstM_opairM, sndM_opairM] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨i, him, heq, _⟩
      · rfl
      · rw [heq] at hjk; exact (mem_irreflM _ (addM_le_right hk (omegaM_isOrdinal.1 m hm i him) _ hjk)).elim
    · refine ⟨t ⬝ₘ i, appM_mem ht him, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hj, appM_mem ht him⟩,
          by rw [fstM_opairM, sndM_opairM]; exact Or.inr ⟨i, him, rfl, rfl⟩⟩, fun y hy => ?_⟩
      rcases (mem_sepM _).mp hy with ⟨_, hc⟩; rw [fstM_opairM, sndM_opairM] at hc
      rcases hc with ⟨hbad, _⟩ | ⟨i', hi', heq, rfl⟩
      · exact (mem_irreflM _ (addM_le_right hk (omegaM_isOrdinal.1 m hm i him) _ hbad)).elim
      · rw [addM_cancel_left hk (omegaM_isOrdinal.1 m hm i him) (omegaM_isOrdinal.1 m hm i' hi') heq]
  exact ⟨u, hu_fn,
    fun i hi => appM_eq_of_mem hu_fn ((mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨addM_le_right hk hm i hi, appM_mem hpref hi⟩,
      by rw [fstM_opairM, sndM_opairM]; exact Or.inl ⟨hi, rfl⟩⟩),
    fun i hi => appM_eq_of_mem hu_fn ((mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨addM_lt_addM_left hk (omegaM_isOrdinal.1 m hm i hi) hm hi, appM_mem ht hi⟩,
      by rw [fstM_opairM, sndM_opairM]; exact Or.inr ⟨i, hi, rfl, rfl⟩⟩)⟩

/-! ### 3. Tagged Algebra `S` and Master Extraction Theorem (`claim26_indisc_algebra`) -/

private lemma cardLeM_subLe2M_omega1 :
    CardLeM (subLe2M (succCardM (omegaM M))) (succCardM (omegaM M)) := by
  set ω₁ := succCardM (omegaM M)
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 (omegaM M) hω₁_spec.2.2.1⟩
  have hsub : subLe2M ω₁ ⊆ₘ finSubM ω₁ := fun s hs => by
    rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact mem_finSubM.mpr ⟨emptyM_sub _, isFiniteM_empty⟩
    · exact mem_finSubM.mpr ⟨fun z hz => (mem_singM.mp hz) ▸ ha, isFiniteM_singM a⟩
    · have hp : pairM a b = insertM a (singM b) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
      exact mem_finSubM.mpr ⟨fun z hz => (mem_pairM.mp hz).elim (· ▸ ha) (· ▸ hb), hp ▸ isFiniteM_insert (isFiniteM_singM b)⟩
  exact cardLeM_trans (cardLeM_of_subM hsub) (cardLeM_finSubM hω₁_inf (cardLeM_refl ω₁))

private lemma inter_club_isClub {κ U C₁ C₂ : M}
    (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U)
    (hC₁ : IsClubM κ C₁) (hC₂ : IsClubM κ C₂) : IsClubM κ (C₁ ∩ₘ C₂) := by
  have h12U : (C₁ ∩ₘ C₂) ∈ₘ U := inter_mem_U hκ hU.1 (club_mem_normal hκ hU hC₁) (club_mem_normal hκ hU hC₂)
  refine ⟨fun x hx => hC₁.1 x (mem_interM.mp hx).1, fun α hα => ?_, fun γ hγ hγlim hcof => ?_⟩
  · have htail : (κ \ₘ succOrdM α) ∈ₘ U := tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hα)
    obtain ⟨β, hβ⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 h12U htail)
    rcases mem_interM.mp hβ with ⟨hβ12, hβT⟩
    have hβκ : β ∈ₘ κ := hC₁.1 β (mem_interM.mp hβ12).1
    refine ⟨β, hβ12, ?_⟩
    rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hα) (isOrdinalM_mem hκ.1.1 hβκ) with hlt | heq | hgt
    · exact hlt
    · exact ((mem_sdiffM.mp hβT).2 (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    · exact ((mem_sdiffM.mp hβT).2 (mem_succOrdM.mpr (Or.inr hgt))).elim
  · exact mem_interM.mpr
      ⟨hC₁.2.2 γ hγ hγlim fun α hαγ => by
         obtain ⟨β, hβ, h1, h2⟩ := hcof α hαγ; exact ⟨β, (mem_interM.mp hβ).1, h1, h2⟩,
       hC₂.2.2 γ hγ hγlim fun α hαγ => by
         obtain ⟨β, hβ, h1, h2⟩ := hcof α hαγ; exact ⟨β, (mem_interM.mp hβ).2, h1, h2⟩⟩

/-- Build a countable (`≤ ω₁`) family of tagged operations `F = {(arFn n, f_n) : n ∈ ω}` on `κ`
from definable `arFn` and `valFn`. -/
private lemma build_omega_op_family {κ : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (arFn : M → M) (valFn : M → M → M)
    (har : DefFn1 M arFn) (hval : DefFn2 M valFn)
    (harω : ∀ n : M, n ∈ₘ omegaM M → arFn n ∈ₘ omegaM M)
    (hvalκ : ∀ n t : M, n ∈ₘ omegaM M → t ∈ₘ funsM (arFn n) κ → valFn n t ∈ₘ κ) :
    ∃ F : M, IsTaggedOpsM κ F ∧ CardLeM F (succCardM (omegaM M)) ∧
      ∀ n : M, n ∈ₘ omegaM M → ∃ f : M, opairM (arFn n) f ∈ₘ F ∧
        IsFuncM f (funsM (arFn n) κ) κ ∧ ∀ t : M, t ∈ₘ funsM (arFn n) κ → (f ⬝ₘ t) = valFn n t := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have h0κ : emptyM M ∈ₘ κ := hκ.1.1.1 ω hωκ _ (natToM_mem_omegaM 0)
  let guardVal : M → M → M := fun n t => open Classical in if n ∈ₘ ω ∧ valFn n t ∈ₘ κ then valFn n t else emptyM M
  have hgv_def : DefFn2 M guardVal := by
    have hcond : Def2 M (fun n t => n ∈ₘ ω ∧ valFn n t ∈ₘ κ) :=
      (Def2.of_def1_left (Def1.mem_const ω)).and
        ((Def2.ex_of_def3 (hval.and (Def3.of_def1_2 (Def1.mem_const κ)))).iff_of_equiv fun n t =>
          ⟨fun ⟨v, hv, hvk⟩ => hv ▸ hvk, fun h => ⟨valFn n t, rfl, h⟩⟩)
    exact (((Def3.of_def2_01 hcond).and hval).or
      ((Def3.of_def2_01 hcond.not).and (Def3.of_def1_2 (Def1.eq_const (emptyM M))))).iff_of_equiv fun n t y => by
      dsimp only [guardVal]; split_ifs with hc <;> simp [hc, eq_comm]
  have hR : Def2 M (fun n f => IsFuncM f (funsM (arFn n) κ) κ ∧
      ∀ t : M, t ∈ₘ funsM (arFn n) κ → (f ⬝ₘ t) = guardVal n t) := by
    have h1 : Def2 M (fun n f => IsFuncM f (funsM (arFn n) κ) κ) :=
      (Definable.ex (((DefFn1.comp har (DefFn2.fix_right defFn2_funsM κ)).reindex
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        ((Def2.of_def3_third κ def3_isFuncM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))).iff_of_equiv fun xs =>
        ⟨fun ⟨A, hA, hf⟩ => by have hA' : funsM (arFn (xs 0)) κ = A := hA; dsimp only; rw [hA']; exact hf, fun hf => ⟨_, rfl, hf⟩⟩
    have h2 : Def2 M (fun n f => ∀ t : M, t ∈ₘ funsM (arFn n) κ → (f ⬝ₘ t) = guardVal n t) := by
      have ht : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ funsM (arFn (xs 0)) κ) :=
        (Definable.ex (((DefFn1.comp har (DefFn2.fix_right defFn2_funsM κ)).reindex
          (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and (Definable.mem 2 3))).iff_of_equiv fun xs =>
          ⟨fun ⟨A, hA, hm⟩ => by have hA' : funsM (arFn (xs 0)) κ = A := hA; rw [hA']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have heq : Definable M (fun xs : Fin 3 → M => (xs 1 ⬝ₘ xs 2) = guardVal (xs 0) (xs 2)) :=
        (Definable.ex ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
          (hgv_def.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)))).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨guardVal (xs 0) (xs 2), h, rfl⟩⟩
      exact Definable.all (ht.imp heq)
    exact h1.and h2
  have huniq : ∀ n : M, ∃! f : M, IsFuncM f (funsM (arFn n) κ) κ ∧
      ∀ t : M, t ∈ₘ funsM (arFn n) κ → (f ⬝ₘ t) = guardVal n t := fun n => by
    have hran : ∀ t : M, t ∈ₘ funsM (arFn n) κ → guardVal n t ∈ₘ κ := fun t _ => by
      dsimp only [guardVal]; split_ifs with hc; exact hc.2; exact h0κ
    refine ⟨mkFuncM (funsM (arFn n) κ) (DefFn2.fix_left hgv_def n),
      ⟨isFuncM_mkFuncM _ hran, fun t ht => appM_mkFuncM _ hran ht⟩,
      fun f' ⟨hf', hfeq⟩ => func_extM hf' (isFuncM_mkFuncM _ hran) fun t ht =>
        (hfeq t ht).trans (appM_mkFuncM _ hran ht).symm⟩
  obtain ⟨opFn, hop_def, hop_spec⟩ := defFn1_of_unique hR huniq
  let tagFn : M → M := fun n => opairM (arFn n) (opFn n)
  have htag_def : DefFn1 M tagFn := defFn1_comp_pair har hop_def defFn2_opairM
  let F := imageM ω htag_def
  refine ⟨F, fun p hp => ?_, ?_, fun n hn => ?_⟩
  · rcases (mem_imageM htag_def).mp hp with ⟨n, hn, rfl⟩
    rw [fstM_opairM, sndM_opairM]; exact ⟨harω n hn, (hop_spec n).1⟩
  · exact cardLeM_trans (cardLeM_imageM htag_def fun _ => mem_imageM _) (cardLeM_of_subM hω₁_inf.2)
  · refine ⟨opFn n, (mem_imageM htag_def).mpr ⟨n, hn, rfl⟩, (hop_spec n).1, fun t ht => ?_⟩
    have h1 := (hop_spec n).2 t ht
    dsimp only [guardVal] at h1
    simp only [hn, hvalκ n t hn ht, and_self, ↓reduceIte] at h1
    exact h1

/-- **Main Theorem of `Claim26Alg`**: given a measurable cardinal `κ` with normal ultrafilter `U`,
a clean Shelah iteration `Q` of length `κ`, a coloring specification `D` on `P_κ`, a club `C ⊆ κ`,
`α₀ < κ`, and `p₀ ∈ P_κ` with `domM p₀ ⊆ α₀`, extracts an indiscernible system `(δ, θ, N, h)` with
`δ ∈ C`, `α₀ < δ`, `IsColorSpecM (P_δ) δ D_δ`, and Clauses A–D! -/
theorem claim26_indisc_algebra {κ U Q D C α₀ p₀ : M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hQ : IsCleanShelahIterM κ Q)
    (hD : IsColorSpecM (iterPseq Q ⬝ₘ κ) κ D)
    (hC : IsClubM κ C) (hα₀ : α₀ ∈ₘ κ)
    (hp₀ : p₀ ∈ₘ (iterPseq Q ⬝ₘ κ)) (hp₀_dom : domM p₀ ⊆ₘ α₀) :
    ∃ δ θ N h : M,
      let ω₁ := succCardM (omegaM M)
      let Pδ := iterPseq Q ⬝ₘ δ
      let Dδ := D ∩ₘ prodM (prodM δ δ) (prodM (natToM M 3) Pδ)
      δ ∈ₘ C ∧ α₀ ∈ₘ δ ∧ IsLimitOrdM δ ∧
      IsColorSpecM Pδ δ Dδ ∧
      IsFuncM θ ω₁ δ ∧
      (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ → (θ ⬝ₘ ξ) ∈ₘ (θ ⬝ₘ ζ)) ∧
      (∀ γ : M, γ ∈ₘ δ → ∃ ξ : M, ξ ∈ₘ ω₁ ∧ γ ∈ₘ (θ ⬝ₘ ξ)) ∧
      IsFuncM N (subLe2M ω₁) (powersetM δ) ∧
      (∀ s : M, s ∈ₘ subLe2M ω₁ →
        ω₁ ⊆ₘ (N ⬝ₘ s) ∧ CardEqM (N ⬝ₘ s) ω₁ ∧ (∃ γ : M, γ ∈ₘ δ ∧ (N ⬝ₘ s) ⊆ₘ γ)) ∧
      (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → ((N ⬝ₘ s) ∩ₘ (N ⬝ₘ t)) = (N ⬝ₘ (s ∩ₘ t))) ∧
      (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
        let f := h ⬝ₘ opairM s t
        IsBijM f (N ⬝ₘ s) (N ⬝ₘ t) ∧
        (∀ x y : M, x ∈ₘ (N ⬝ₘ s) → y ∈ₘ (N ⬝ₘ s) → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y))) ∧
        (∀ x : M, x ∈ₘ (N ⬝ₘ emptyM M) → (f ⬝ₘ x) = x)) ∧
      (∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ x : M, x ∈ₘ (N ⬝ₘ s) → ((h ⬝ₘ opairM s s) ⬝ₘ x) = x) ∧
      (∀ s t u : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → u ∈ₘ subLe2M ω₁ →
        cardM s = cardM t → cardM t = cardM u → ∀ x : M, x ∈ₘ (N ⬝ₘ s) →
          ((h ⬝ₘ opairM t u) ⬝ₘ ((h ⬝ₘ opairM s t) ⬝ₘ x)) = ((h ⬝ₘ opairM s u) ⬝ₘ x)) ∧
      (∀ ξ₁ ζ₁ ξ₂ ζ₂ : M, ξ₁ ∈ₘ ω₁ → ζ₁ ∈ₘ ω₁ → ξ₂ ∈ₘ ω₁ → ζ₂ ∈ₘ ω₁ →
        ξ₁ ∈ₘ ζ₁ → ξ₂ ∈ₘ ζ₂ →
        (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ₁) →
          ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ξ₁) (singM ξ₂)) ⬝ₘ x)) ∧
        (∀ x : M, x ∈ₘ (N ⬝ₘ singM ζ₁) →
          ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ζ₁) (singM ζ₂)) ⬝ₘ x))) ∧
      (∀ ξ : M, ξ ∈ₘ ω₁ →
        (θ ⬝ₘ ξ) ∈ₘ (N ⬝ₘ singM ξ) ∧ (∀ y : M, y ∈ₘ (N ⬝ₘ emptyM M) → y ∈ₘ (θ ⬝ₘ ξ)) ∧
        (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ) → ¬ (x ∈ₘ (N ⬝ₘ emptyM M)) → (θ ⬝ₘ ξ) ⊆ₘ x)) ∧
      (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
        (θ ⬝ₘ ζ) ∈ₘ (N ⬝ₘ pairM ξ ζ) ∧ (∀ y : M, y ∈ₘ (N ⬝ₘ singM ξ) → y ∈ₘ (θ ⬝ₘ ζ)) ∧
        (∀ x : M, x ∈ₘ (N ⬝ₘ pairM ξ ζ) → ¬ (x ∈ₘ (N ⬝ₘ singM ξ)) → (θ ⬝ₘ ζ) ⊆ₘ x)) ∧
      (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ((h ⬝ₘ opairM (singM ξ) (singM ζ)) ⬝ₘ (θ ⬝ₘ ξ)) = (θ ⬝ₘ ζ)) ∧
      -- Clause A: `domM p₀ ⊆ N_∅`:
      domM p₀ ⊆ₘ (N ⬝ₘ emptyM M) ∧
      -- Clause B: `Pδ`-restriction closure under `N_s`:
      (∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ p : M, p ∈ₘ Pδ → restrictSet p (N ⬝ₘ s) ∈ₘ Pδ) ∧
      -- Clause C: `h_{s,t}`-invariance of `Pδ` and `Dδ`:
      (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
        ∀ p : M, p ∈ₘ Pδ → domM p ⊆ₘ (N ⬝ₘ s) → pushCond (h ⬝ₘ opairM s t) p ∈ₘ Pδ) ∧
      (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
        ∀ γ₁ γ₂ k p : M, γ₁ ∈ₘ (N ⬝ₘ s) → γ₂ ∈ₘ (N ⬝ₘ s) → k ∈ₘ natToM M 3 →
          p ∈ₘ Pδ → domM p ⊆ₘ (N ⬝ₘ s) →
          (opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ Dδ ↔
           opairM (opairM ((h ⬝ₘ opairM s t) ⬝ₘ γ₁) ((h ⬝ₘ opairM s t) ⬝ₘ γ₂))
             (opairM k (pushCond (h ⬝ₘ opairM s t) p)) ∈ₘ Dδ)) ∧
      -- Clause D: internal `Dδ`-density inside `N_s`:
      (∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ γ₁ γ₂ p : M, γ₁ ∈ₘ (N ⬝ₘ s) → γ₂ ∈ₘ (N ⬝ₘ s) →
        p ∈ₘ Pδ → domM p ⊆ₘ (N ⬝ₘ s) →
        ∃ q k : M, q ∈ₘ Pδ ∧ domM q ⊆ₘ (N ⬝ₘ s) ∧ pleIter q p ∧ k ∈ₘ natToM M 3 ∧
          opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ Dδ) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  set Pκ := iterPseq Q ⬝ₘ κ
  have hκ_inacc : IsStronglyInaccessibleM κ := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_lt_κ : ω₁ ∈ₘ κ := by
    rcases ord_trichotomy hω₁_spec.1.1 hκ.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpow_lt : CardLtM (powersetM ω) κ := hκ_inacc.2.2 ω hωκ
      have hω_in_cP : ω ∈ₘ cardM (powersetM ω) := by
        have := cardM_lt_iff.mpr (cardLtM_powerset ω); rwa [cardM_eq_self hω_inf.1] at this
      have hcP_lt_κ : cardM (powersetM ω) ∈ₘ κ := by rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hpow_lt
      rw [← heq] at hcP_lt_κ
      exact mem_irreflM ω (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) ω hω_in_cP)
    · exfalso; exact mem_irreflM ω (hω₁_spec.2.2.2 κ hgt hκ.1 ω hωκ)
  have hω₁_sub_κ : ω₁ ⊆ₘ κ := hκ.1.1.1 ω₁ hω₁_lt_κ
  have hω_sub_κ : ω ⊆ₘ κ := hκ.1.1.1 ω hωκ
  have h0κ : emptyM M ∈ₘ κ := hω_sub_κ _ (natToM_mem_omegaM 0)
  have h1κ : natToM M 1 ∈ₘ κ := hω_sub_κ _ (natToM_mem_omegaM 1)
  have h3_sub_κ : natToM M 3 ⊆ₘ κ := fun z hz => hω_sub_κ z (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 3) z hz)
  have h1ne0 : natToM M 1 ≠ emptyM M := fun h' =>
    notMem_emptyM (emptyM M) (by have hm : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h'] at hm)
  obtain ⟨valDec, _, hval_surj⟩ := exists_valDec (M := M)
  -- Part 1: 0-ary ops `S_dom` for `γ ∈ domM p₀`
  let mkConstOp : M → M := fun c => opairM (emptyM M) (singM (opairM (emptyM M) c))
  have hmkConstOp_def : DefFn1 M mkConstOp :=
    DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_opairM (emptyM M)) defFn1_singM)
      (DefFn2.fix_left defFn2_opairM (emptyM M))
  have hmkConstOp_ok : ∀ c : M, c ∈ₘ κ → fstM (mkConstOp c) ∈ₘ ω ∧
      IsFuncM (sndM (mkConstOp c)) (funsM (fstM (mkConstOp c)) κ) κ ∧
      ∀ t : M, t ∈ₘ funsM (emptyM M) κ → (sndM (mkConstOp c) ⬝ₘ t) = c := fun c hc => by
    have h0fun : funsM (emptyM M) κ = singM (emptyM M) := extM fun z => by
      rw [mem_funsM, mem_singM]; constructor
      · intro hf; exact extM fun r => ⟨fun hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨a, ha, _⟩; exact (notMem_emptyM a ha).elim, fun hr => (notMem_emptyM r hr).elim⟩
      · rintro rfl; exact ⟨fun r hr => (notMem_emptyM r hr).elim, fun a ha => (notMem_emptyM a ha).elim⟩
    have hfn : IsFuncM (singM (opairM (emptyM M) c)) (funsM (emptyM M) κ) κ := by
      rw [h0fun]; refine ⟨fun q hq => by rw [mem_singM.mp hq]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hc⟩,
        fun t ht => ⟨c, hc, by rw [mem_singM.mp ht]; exact mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
    refine ⟨by rw [fstM_opairM]; exact natToM_mem_omegaM 0, by rw [fstM_opairM, sndM_opairM]; exact hfn,
      fun t ht => by rw [sndM_opairM]; exact appM_eq_of_mem hfn (by rw [h0fun] at ht; rw [mem_singM.mp ht]; exact mem_singM.mpr rfl)⟩
  let S_dom : M := imageM (domM p₀) hmkConstOp_def
  have hS_dom_ops : IsTaggedOpsM κ S_dom := fun p hp => by
    rcases (mem_imageM hmkConstOp_def).mp hp with ⟨γ, hγ, rfl⟩
    exact ⟨(hmkConstOp_ok γ (hκ.1.1.1 α₀ hα₀ γ (hp₀_dom γ hγ))).1, (hmkConstOp_ok γ (hκ.1.1.1 α₀ hα₀ γ (hp₀_dom γ hγ))).2.1⟩
  have hS_dom_card : CardLeM S_dom ω₁ := by
    have hp₀f := ((hQ.1.2.2.2.2.2 κ (mem_succOrdM.mpr (Or.inl rfl)) p₀).mp hp₀).1
    have hdom_le : CardLeM (domM p₀) ω₁ := by
      have hcω := isFiniteM_iff_cardM_mem_omegaM.mp (domM_isFiniteM_of_finPartFunsM hp₀f)
      exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
        (cardLeM_of_subM (subM_trans (omegaM_isOrdinal.1 _ hcω) hω₁_inf.2))
    exact cardLeM_trans (cardLeM_imageM hmkConstOp_def fun _ => mem_imageM _) hdom_le
  -- Part 2: Binary op `opSB` enumerating `⋃_{u ∈ subLe2M ω₁} (sbN (data_β) ⬝ₘ u)` for every SB stage `β < κ`!
  have hSB_enum_ex : ∀ β : M, β ∈ₘ κ → ∃ e : M, e ∈ₘ funsM ω₁ κ ∧
      ((iterEseq Q ⬝ₘ β) = natToM M 1 → ∀ u : M, u ∈ₘ subLe2M ω₁ →
        ∀ x : M, x ∈ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ u) → ∃ ι : M, ι ∈ₘ ω₁ ∧ (e ⬝ₘ ι) = x) := by
    intro β hβ
    by_cases he1 : (iterEseq Q ⬝ₘ β) = natToM M 1
    · set Nβ := sbN (iterDseq Q ⬝ₘ β)
      have hSB := hQ.1.2.2.2.2.1 β hβ he1
      have hCl := hQ.2.2.2.2.2.1 β hβ he1
      let Uβ := sUnionM (imageM (subLe2M ω₁) (DefFn2.fix_left defFn2_appM Nβ))
      have hUβ_sub_κ : Uβ ⊆ₘ κ := fun x hx => by
        rcases mem_sUnionM.mp hx with ⟨A, hA, hxA⟩
        rcases (mem_imageM _).mp hA with ⟨u, hu, rfl⟩
        exact hκ.1.1.1 β hβ x (mem_powersetM.mp (appM_mem hSB.2.2.2.2.2.2.2.1 hu) x hxA)
      have hUβ_card : CardLeM Uβ ω₁ := by
        have hI_le : CardLeM (imageM (subLe2M ω₁) (DefFn2.fix_left defFn2_appM Nβ)) ω₁ :=
          cardLeM_trans (cardLeM_imageM (DefFn2.fix_left defFn2_appM Nβ) fun _ => mem_imageM _) cardLeM_subLe2M_omega1
        exact cardLeM_sUnion hω₁_inf hI_le fun A hA => by
          rcases (mem_imageM _).mp hA with ⟨u, hu, rfl⟩; exact hCl.2.2 u hu
      by_cases hUβ_ne : ∃ x₀ : M, x₀ ∈ₘ Uβ
      · obtain ⟨x₀, hx₀⟩ := hUβ_ne
        obtain ⟨e, he_fn, he_surj⟩ := exists_surj_of_cardLeM hUβ_card hx₀
        exact ⟨e, mem_funsM.mpr (isFuncM_cod_mono he_fn hUβ_sub_κ), fun _ u hu x hx =>
          he_surj x (mem_sUnionM.mpr ⟨Nβ ⬝ₘ u, (mem_imageM _).mpr ⟨u, hu, rfl⟩, hx⟩)⟩
      · exact ⟨mkFuncM ω₁ (DefFn1.const (emptyM M)),
          mem_funsM.mpr (isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0κ),
          fun _ u hu x hx => (hUβ_ne ⟨x, mem_sUnionM.mpr ⟨Nβ ⬝ₘ u, (mem_imageM _).mpr ⟨u, hu, rfl⟩, hx⟩⟩).elim⟩
    · exact ⟨mkFuncM ω₁ (DefFn1.const (emptyM M)),
        mem_funsM.mpr (isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0κ), fun h => (he1 h).elim⟩
  have hSBenum_rel : Def2 M (fun β e => e ∈ₘ funsM ω₁ κ ∧
      ((iterEseq Q ⬝ₘ β) = natToM M 1 → ∀ u : M, u ∈ₘ subLe2M ω₁ →
        ∀ x : M, x ∈ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ u) → ∃ ι : M, ι ∈ₘ ω₁ ∧ (e ⬝ₘ ι) = x)) := by
    have c1 : Def2 M (fun _ e => e ∈ₘ funsM ω₁ κ) := Def2.of_def1_right (Def1.mem_const (funsM ω₁ κ))
    have hc_e1 : Def2 M (fun β _ => (iterEseq Q ⬝ₘ β) = natToM M 1) :=
      Def2.of_def1_left (Def1.comp_fn (DefFn2.fix_left defFn2_appM (iterEseq Q)) (Def1.eq_const (natToM M 1)))
    have hNβ_def : DefFn1 M (fun β => sbN (iterDseq Q ⬝ₘ β)) :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM (iterDseq Q)) defFn1_sbN
    have hbody : Definable M (fun xs : Fin 4 → M =>
        xs 2 ∈ₘ subLe2M ω₁ → xs 3 ∈ₘ (sbN (iterDseq Q ⬝ₘ xs 0) ⬝ₘ xs 2) → ∃ ι : M, ι ∈ₘ ω₁ ∧ (xs 1 ⬝ₘ ι) = xs 3) := by
      have ha : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ subLe2M ω₁) :=
        (Def1.mem_const (subLe2M ω₁)).reindex (fun _ : Fin 1 => 2)
      have hb : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ (sbN (iterDseq Q ⬝ₘ xs 0) ⬝ₘ xs 2)) := by
        have h6 : Definable M (fun ys : Fin 6 → M => sbN (iterDseq Q ⬝ₘ ys 0) = ys 4 ∧ (ys 4 ⬝ₘ ys 2) = ys 5 ∧ ys 3 ∈ₘ ys 5) :=
          (hNβ_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5)).and
              (Definable.mem 3 5))
        exact (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : sbN (iterDseq Q ⬝ₘ xs 0) = a := h1; have h2' : (a ⬝ₘ xs 2) = b := h2; rw [h1', h2']; exact h3,
           fun h => ⟨sbN (iterDseq Q ⬝ₘ xs 0), sbN (iterDseq Q ⬝ₘ xs 0) ⬝ₘ xs 2, rfl, rfl, h⟩⟩
      have hc : Definable M (fun xs : Fin 4 → M => ∃ ι : M, ι ∈ₘ ω₁ ∧ (xs 1 ⬝ₘ ι) = xs 3) :=
        Definable.ex (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 4)).and
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 3)))
      exact ha.imp (hb.imp hc)
    have hall : Def2 M (fun β e => ∀ u : M, u ∈ₘ subLe2M ω₁ →
        ∀ x : M, x ∈ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ u) → ∃ ι : M, ι ∈ₘ ω₁ ∧ (e ⬝ₘ ι) = x) :=
      (Definable.all (Definable.all hbody)).iff_of_equiv fun xs =>
        ⟨fun h u hu x hx => h u x hu hx, fun h u x hu hx => h u hu x hx⟩
    exact c1.and (hc_e1.imp hall)
  let SBset : M → M := fun β => sepM (funsM ω₁ κ) (Def1.of_def2_left β hSBenum_rel)
  have hSBset_def : DefFn1 M SBset := by
    have h3 : Def3 M (fun β y e => e ∈ₘ y ↔ e ∈ₘ funsM ω₁ κ ∧
        (e ∈ₘ funsM ω₁ κ ∧ ((iterEseq Q ⬝ₘ β) = natToM M 1 → ∀ u : M, u ∈ₘ subLe2M ω₁ →
          ∀ x : M, x ∈ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ u) → ∃ ι : M, ι ∈ₘ ω₁ ∧ (e ⬝ₘ ι) = x))) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const (funsM ω₁ κ))).and (Def3.of_def2_02 hSBenum_rel))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun β y =>
      ⟨fun h => extM fun e => (mem_sepM _).trans (h e).symm, fun h e => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨chSB, _, hchSB_mem⟩ := choiceM (F := imageM κ hSBset_def) fun A hA => by
    rcases (mem_imageM hSBset_def).mp hA with ⟨β, hβ, rfl⟩
    obtain ⟨e, he1, he2⟩ := hSB_enum_ex β hβ
    exact ⟨e, (mem_sepM _).mpr ⟨he1, he1, he2⟩⟩
  let opSBFn : M → M := fun t => open Classical in
    if (t ⬝ₘ natToM M 1) ∈ₘ ω₁ then (chSB ⬝ₘ SBset (t ⬝ₘ emptyM M)) ⬝ₘ (t ⬝ₘ natToM M 1) else emptyM M
  have hopSB_def : DefFn1 M opSBFn := by
    have hc : Def1 M (fun t => (t ⬝ₘ natToM M 1) ∈ₘ ω₁) :=
      Def1.comp_fn (DefFn2.fix_right defFn2_appM (natToM M 1)) (Def1.mem_const ω₁)
    have hval : DefFn1 M (fun t => (chSB ⬝ₘ SBset (t ⬝ₘ emptyM M)) ⬝ₘ (t ⬝ₘ natToM M 1)) :=
      defFn1_comp_pair (DefFn1.comp (DefFn1.comp (DefFn2.fix_right defFn2_appM (emptyM M)) hSBset_def)
        (DefFn2.fix_left defFn2_appM chSB)) (DefFn2.fix_right defFn2_appM (natToM M 1)) defFn2_appM
    exact (((Def2.of_def1_left hc).and hval).or ((Def2.of_def1_left hc.not).and (DefFn1.const (emptyM M)))).iff_of_equiv
      fun t y => by dsimp only [opSBFn]; split_ifs with h1 <;> simp [h1, eq_comm]
  have hopSB_ran : ∀ t : M, t ∈ₘ funsM (natToM M 2) κ → opSBFn t ∈ₘ κ := fun t ht => by
    dsimp only [opSBFn]; split_ifs with h1
    · have h02 : emptyM M ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
      have hβ : (t ⬝ₘ emptyM M) ∈ₘ κ := appM_mem (mem_funsM.mp ht) h02
      have he := ((mem_sepM _).mp (hchSB_mem _ ((mem_imageM hSBset_def).mpr ⟨_, hβ, rfl⟩))).1
      exact appM_mem (mem_funsM.mp he) h1
    · exact h0κ
  let opSB := opairM (natToM M 2) (mkFuncM (funsM (natToM M 2) κ) hopSB_def)
  have hopSB_ok : IsTaggedOpsM κ (singM opSB) := fun p hp => by
    rw [mem_singM.mp hp, fstM_opairM, sndM_opairM]
    exact ⟨natToM_mem_omegaM 2, isFuncM_mkFuncM hopSB_def hopSB_ran⟩
  -- Part 3: Countable family `S_P` testing `condOf valDec n t ∈ Pκ`
  let valP : M → M → M := fun n t => open Classical in if condOf valDec n t ∈ₘ Pκ then natToM M 1 else emptyM M
  have hvalP_def : DefFn2 M valP := by
    have hc : Def2 M (fun n t => condOf valDec n t ∈ₘ Pκ) :=
      (Def2.ex_of_def3 ((defFn2_condOf valDec).and (Def3.of_def1_2 (Def1.mem_const Pκ)))).iff_of_equiv fun n t =>
        ⟨fun ⟨p, hp, h⟩ => hp ▸ h, fun h => ⟨condOf valDec n t, rfl, h⟩⟩
    exact (((Def3.of_def2_01 hc).and (Def3.of_def1_2 (Def1.eq_const (natToM M 1)))).or
      ((Def3.of_def2_01 hc.not).and (Def3.of_def1_2 (Def1.eq_const (emptyM M))))).iff_of_equiv fun n t y => by
      dsimp only [valP]; split_ifs with h1 <;> simp [h1, eq_comm]
  obtain ⟨S_P, hSP_ops, hSP_card, hSP_spec⟩ := build_omega_op_family hκ hωκ doubleM valP
    defFn1_doubleM hvalP_def (fun _ hn => doubleM_mem_omegaM hn)
    (fun _ _ _ _ => by dsimp only [valP]; split_ifs; exact h1κ; exact h0κ)
  -- Part 4: Countable family `S_D` testing `((t⬝0, t⬝1), (t⬝2, condOf valDec n (tail3 n t))) ∈ D`
  let tailOf : M → M → M → M := fun k n t =>
    mkFuncM (doubleM n) (DefFn1.comp (DefFn2.fix_left defFn2_addM k) (DefFn2.fix_left defFn2_appM t))
  have htailOf_def : ∀ k : M, DefFn2 M (tailOf k) := fun k => by
    have h3 : Def3 M (fun n t y => ∀ q : M, q ∈ₘ y ↔ ∃ i : M, i ∈ₘ doubleM n ∧ q = opairM i (t ⬝ₘ addM k i)) := by
      have hbody : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ xs 2 ↔ ∃ i : M, i ∈ₘ doubleM (xs 0) ∧ xs 3 = opairM i (xs 1 ⬝ₘ addM k i)) := by
        have h8 : Definable M (fun ys : Fin 8 → M =>
            doubleM (ys 0) = ys 5 ∧ ys 4 ∈ₘ ys 5 ∧ addM k (ys 4) = ys 6 ∧
            (ys 1 ⬝ₘ ys 6) = ys 7 ∧ opairM (ys 4) (ys 7) = ys 3) :=
          (defFn1_doubleM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5)).and
            ((Definable.mem 4 5).and
              (((DefFn2.fix_left defFn2_addM k).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 6)).and
                ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
                  (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 3)))))
        have hex := (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv
          (Q := fun xs : Fin 4 → M => ∃ i : M, i ∈ₘ doubleM (xs 0) ∧ xs 3 = opairM i (xs 1 ⬝ₘ addM k i)) fun xs =>
          ⟨fun ⟨i, d, a, b, h1, h2, h3, h4, h5⟩ => by
             have h1' : doubleM (xs 0) = d := h1; have h3' : addM k i = a := h3; have h4' : (xs 1 ⬝ₘ a) = b := h4
             exact ⟨i, h1'.symm ▸ h2, by rw [h3', h4']; exact h5.symm⟩,
           fun ⟨i, h2, heq⟩ => ⟨i, doubleM (xs 0), addM k i, xs 1 ⬝ₘ addM k i, rfl, h2, rfl, rfl, heq.symm⟩⟩
        exact (Definable.mem 3 2).iff hex
      exact Definable.all hbody
    exact h3.iff_of_equiv fun n t y =>
      ⟨fun h => extM fun q => by
         dsimp only [tailOf]; rw [mem_mkFuncM, h q]
         exact exists_congr fun i => and_congr_right fun _ => eq_comm,
       fun h q => by
         rw [← h]; dsimp only [tailOf]; rw [mem_mkFuncM]
         exact exists_congr fun i => and_congr_right fun _ => eq_comm⟩
  let valD : M → M → M := fun n t => open Classical in
    if opairM (opairM (t ⬝ₘ emptyM M) (t ⬝ₘ natToM M 1))
         (opairM (t ⬝ₘ natToM M 2) (condOf valDec n (tailOf (natToM M 3) n t))) ∈ₘ D
    then natToM M 1 else emptyM M
  have hvalD_def : DefFn2 M valD := by
    have hc : Def2 M (fun n t => opairM (opairM (t ⬝ₘ emptyM M) (t ⬝ₘ natToM M 1))
        (opairM (t ⬝ₘ natToM M 2) (condOf valDec n (tailOf (natToM M 3) n t))) ∈ₘ D) := by
      have h10 : Definable M (fun ys : Fin 10 → M =>
          (ys 1 ⬝ₘ emptyM M) = ys 2 ∧ (ys 1 ⬝ₘ natToM M 1) = ys 3 ∧ (ys 1 ⬝ₘ natToM M 2) = ys 4 ∧
          tailOf (natToM M 3) (ys 0) (ys 1) = ys 5 ∧ condOf valDec (ys 0) (ys 5) = ys 6 ∧
          opairM (ys 2) (ys 3) = ys 7 ∧ opairM (ys 4) (ys 6) = ys 8 ∧ opairM (ys 7) (ys 8) = ys 9 ∧ ys 9 ∈ₘ D) :=
        ((DefFn2.fix_right defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
          (((DefFn2.fix_right defFn2_appM (natToM M 1)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
            (((DefFn2.fix_right defFn2_appM (natToM M 2)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
              (((htailOf_def (natToM M 3)).reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 5)).and
                (((defFn2_condOf valDec).reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
                  ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 7)).and
                    ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 8)).and
                      ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 9)).and
                        ((Def1.mem_const D).reindex (fun _ : Fin 1 => 9)))))))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h10)))))))).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, c, tl, co, p1, p2, p3, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
           have h1' : (xs 1 ⬝ₘ emptyM M) = a := h1; have h2' : (xs 1 ⬝ₘ natToM M 1) = b := h2
           have h3' : (xs 1 ⬝ₘ natToM M 2) = c := h3; have h4' : tailOf (natToM M 3) (xs 0) (xs 1) = tl := h4
           have h5' : condOf valDec (xs 0) tl = co := h5; have h6' : opairM a b = p1 := h6
           have h7' : opairM c co = p2 := h7; have h8' : opairM p1 p2 = p3 := h8
           dsimp only; rw [h1', h2', h3', h4', h5', h6', h7', h8']; exact h9,
         fun hm => ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩⟩
    exact (((Def3.of_def2_01 hc).and (Def3.of_def1_2 (Def1.eq_const (natToM M 1)))).or
      ((Def3.of_def2_01 hc.not).and (Def3.of_def1_2 (Def1.eq_const (emptyM M))))).iff_of_equiv fun n t y => by
      dsimp only [valD]; split_ifs with h1 <;> simp [h1, eq_comm]
  obtain ⟨S_D, hSD_ops, hSD_card, hSD_spec⟩ := build_omega_op_family hκ hωκ
    (fun n => addM (natToM M 3) (doubleM n)) valD
    (DefFn1.comp defFn1_doubleM (DefFn2.fix_left defFn2_addM (natToM M 3))) hvalD_def
    (fun _ hn => addM_mem_omegaM (natToM_mem_omegaM 3) (doubleM_mem_omegaM hn))
    (fun _ _ _ _ => by dsimp only [valD]; split_ifs; exact h1κ; exact h0κ)
  -- Part 5: Skolem witness operations `S_WK`, `S_WL`, `S_WU` for `D`-density!
  let F2κ := sUnionM (imageM ω (DefFn1.comp defFn1_doubleM (DefFn2.fix_right defFn2_funsM κ)))
  let WitSpace := prodM (natToM M 3) (prodM ω F2κ)
  have hWit_rel : Def2 M (fun nt w =>
      let n := fstM nt; let t := sndM nt
      let k := fstM w; let m := fstM (sndM w); let u := sndM (sndM w)
      k ∈ₘ natToM M 3 ∧ m ∈ₘ ω ∧ u ∈ₘ funsM (doubleM m) κ ∧
      (condOf valDec n (tailOf (natToM M 2) n t) ∈ₘ Pκ →
        let q := condOf valDec m u
        q ∈ₘ Pκ ∧ pleIter q (condOf valDec n (tailOf (natToM M 2) n t)) ∧
        opairM (opairM (t ⬝ₘ emptyM M) (t ⬝ₘ natToM M 1)) (opairM k q) ∈ₘ D)) := by
    have hk : Def2 M (fun _ w => fstM w ∈ₘ natToM M 3) :=
      Def2.of_def1_right (Def1.comp_fn defFn1_fstM (Def1.mem_const (natToM M 3)))
    have hm : Def2 M (fun _ w => fstM (sndM w) ∈ₘ ω) :=
      Def2.of_def1_right (Def1.comp_fn (DefFn1.comp defFn1_sndM defFn1_fstM) (Def1.mem_const ω))
    have hu : Def2 M (fun _ w => sndM (sndM w) ∈ₘ funsM (doubleM (fstM (sndM w))) κ) := by
      have h1 : Def1 M (fun w => sndM (sndM w) ∈ₘ funsM (doubleM (fstM (sndM w))) κ) :=
        (Definable.ex (((DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_fstM) defFn1_doubleM)
          (DefFn2.fix_right defFn2_funsM κ)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
          (((DefFn1.comp defFn1_sndM defFn1_sndM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            (Definable.mem 2 1))) |> Definable.ex).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by
             have h1' : funsM (doubleM (fstM (sndM (xs 0)))) κ = a := h1; have h2' : sndM (sndM (xs 0)) = b := h2
             dsimp only; rw [h1', h2']; exact h3,
           fun h => ⟨_, _, rfl, rfl, h⟩⟩
      exact Def2.of_def1_right h1
    have hp_def : DefFn1 M (fun nt => condOf valDec (fstM nt) (tailOf (natToM M 2) (fstM nt) (sndM nt))) :=
      defFn1_comp_pair defFn1_fstM (defFn1_comp_pair defFn1_fstM defFn1_sndM (htailOf_def (natToM M 2))) (defFn2_condOf valDec)
    have hq_def : DefFn1 M (fun w => condOf valDec (fstM (sndM w)) (sndM (sndM w))) :=
      defFn1_comp_pair (DefFn1.comp defFn1_sndM defFn1_fstM) (DefFn1.comp defFn1_sndM defFn1_sndM) (defFn2_condOf valDec)
    have hhyp : Def2 M (fun nt _ => condOf valDec (fstM nt) (tailOf (natToM M 2) (fstM nt) (sndM nt)) ∈ₘ Pκ) :=
      Def2.of_def1_left (Def1.comp_fn hp_def (Def1.mem_const Pκ))
    have hqP : Def2 M (fun _ w => condOf valDec (fstM (sndM w)) (sndM (sndM w)) ∈ₘ Pκ) :=
      Def2.of_def1_right (Def1.comp_fn hq_def (Def1.mem_const Pκ))
    have hple : Def2 M (fun nt w => pleIter (condOf valDec (fstM (sndM w)) (sndM (sndM w)))
        (condOf valDec (fstM nt) (tailOf (natToM M 2) (fstM nt) (sndM nt)))) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          condOf valDec (fstM (xs 0)) (tailOf (natToM M 2) (fstM (xs 0)) (sndM (xs 0))) = xs 2 ∧
          condOf valDec (fstM (sndM (xs 1))) (sndM (sndM (xs 1))) = xs 3 ∧ pleIter (xs 3) (xs 2)) :=
        (hp_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((hq_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
            (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨p, q, h1, h2, h3⟩ => by
           have h1' : condOf valDec (fstM (xs 0)) (tailOf (natToM M 2) (fstM (xs 0)) (sndM (xs 0))) = p := h1
           have h2' : condOf valDec (fstM (sndM (xs 1))) (sndM (sndM (xs 1))) = q := h2
           dsimp only; rw [h1', h2']; exact h3,
         fun h => ⟨_, _, rfl, rfl, h⟩⟩
    have hDmem : Def2 M (fun nt w =>
        opairM (opairM (sndM nt ⬝ₘ emptyM M) (sndM nt ⬝ₘ natToM M 1))
          (opairM (fstM w) (condOf valDec (fstM (sndM w)) (sndM (sndM w)))) ∈ₘ D) := by
      have hpair1 : DefFn1 M (fun nt => opairM (sndM nt ⬝ₘ emptyM M) (sndM nt ⬝ₘ natToM M 1)) :=
        defFn1_comp_pair (DefFn1.comp defFn1_sndM (DefFn2.fix_right defFn2_appM (emptyM M)))
          (DefFn1.comp defFn1_sndM (DefFn2.fix_right defFn2_appM (natToM M 1))) defFn2_opairM
      have hpair2 : DefFn1 M (fun w => opairM (fstM w) (condOf valDec (fstM (sndM w)) (sndM (sndM w)))) :=
        defFn1_comp_pair defFn1_fstM hq_def defFn2_opairM
      have h5 : Definable M (fun xs : Fin 5 → M =>
          opairM (sndM (xs 0) ⬝ₘ emptyM M) (sndM (xs 0) ⬝ₘ natToM M 1) = xs 2 ∧
          opairM (fstM (xs 1)) (condOf valDec (fstM (sndM (xs 1))) (sndM (sndM (xs 1)))) = xs 3 ∧
          opairM (xs 2) (xs 3) = xs 4 ∧ xs 4 ∈ₘ D) :=
        (hpair1.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((hpair2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
            ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
              ((Def1.mem_const D).reindex (fun _ : Fin 1 => 4))))
      exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
           have h1' : opairM (sndM (xs 0) ⬝ₘ emptyM M) (sndM (xs 0) ⬝ₘ natToM M 1) = a := h1
           have h2' : opairM (fstM (xs 1)) (condOf valDec (fstM (sndM (xs 1))) (sndM (sndM (xs 1)))) = b := h2
           have h3' : opairM a b = c := h3
           dsimp only; rw [h1', h2', h3']; exact h4,
         fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩
    exact hk.and (hm.and (hu.and (hhyp.imp (hqP.and (hple.and hDmem)))))
  let F2plusκ := sUnionM (imageM ω (DefFn1.comp (DefFn1.comp defFn1_doubleM (DefFn2.fix_left defFn2_addM (natToM M 2)))
    (DefFn2.fix_right defFn2_funsM κ)))
  let WitSet : M → M := fun nt => sepM WitSpace (Def1.of_def2_left nt hWit_rel)
  have hWitSet_def : DefFn1 M WitSet := by
    have h3 : Def3 M (fun nt y w => w ∈ₘ y ↔ w ∈ₘ WitSpace ∧
        let n := fstM nt; let t := sndM nt
        let k := fstM w; let m := fstM (sndM w); let u := sndM (sndM w)
        k ∈ₘ natToM M 3 ∧ m ∈ₘ ω ∧ u ∈ₘ funsM (doubleM m) κ ∧
        (condOf valDec n (tailOf (natToM M 2) n t) ∈ₘ Pκ →
          let q := condOf valDec m u
          q ∈ₘ Pκ ∧ pleIter q (condOf valDec n (tailOf (natToM M 2) n t)) ∧
          opairM (opairM (t ⬝ₘ emptyM M) (t ⬝ₘ natToM M 1)) (opairM k q) ∈ₘ D)) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const WitSpace)).and (Def3.of_def2_02 hWit_rel))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun nt y =>
      ⟨fun h => extM fun w => (mem_sepM _).trans (h w).symm, fun h w => by rw [← h]; exact mem_sepM _⟩
  have hdomW_def : Def1 M (fun nt => sndM nt ∈ₘ funsM (addM (natToM M 2) (doubleM (fstM nt))) κ) := by
    have h3 : Definable M (fun xs : Fin 3 → M =>
        funsM (addM (natToM M 2) (doubleM (fstM (xs 0)))) κ = xs 1 ∧ sndM (xs 0) = xs 2 ∧ xs 2 ∈ₘ xs 1) :=
      ((DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_fstM defFn1_doubleM) (DefFn2.fix_left defFn2_addM (natToM M 2)))
        (DefFn2.fix_right defFn2_funsM κ)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
        ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and (Definable.mem 2 1))
    exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, h1, h2, h3⟩ => by
         have h1' : funsM (addM (natToM M 2) (doubleM (fstM (xs 0)))) κ = a := h1; have h2' : sndM (xs 0) = b := h2
         dsimp only; rw [h1', h2']; exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
  let DomW := sepM (prodM ω F2plusκ) hdomW_def
  obtain ⟨chW, _, hchW_mem⟩ := choiceM (F := imageM DomW hWitSet_def) fun A hA => by
    rcases (mem_imageM hWitSet_def).mp hA with ⟨nt, hnt, rfl⟩
    rcases (mem_sepM hdomW_def).mp hnt with ⟨hpr, ht_fn⟩
    rcases mem_prodM.mp hpr with ⟨n, hn, t, _, rfl⟩
    rw [fstM_opairM, sndM_opairM] at ht_fn
    have h0in : emptyM M ∈ₘ addM (natToM M 2) (doubleM n) :=
      addM_le_right (natToM_mem_omegaM 2) (doubleM_mem_omegaM hn) _ (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))
    have h1in : natToM M 1 ∈ₘ addM (natToM M 2) (doubleM n) :=
      addM_le_right (natToM_mem_omegaM 2) (doubleM_mem_omegaM hn) _ (mem_succOrdM.mpr (Or.inl rfl))
    have hγ₁ : (t ⬝ₘ emptyM M) ∈ₘ κ := appM_mem (mem_funsM.mp ht_fn) h0in
    have hγ₂ : (t ⬝ₘ natToM M 1) ∈ₘ κ := appM_mem (mem_funsM.mp ht_fn) h1in
    by_cases hpP : condOf valDec n (tailOf (natToM M 2) n t) ∈ₘ Pκ
    · obtain ⟨q, k, hqP, hqple, hk3, hqD⟩ := hD.2.2.2 _ _ _ hγ₁ hγ₂ hpP
      have hqpf := ((hQ.1.2.2.2.2.2 κ (mem_succOrdM.mpr (Or.inl rfl)) q).mp hqP).1
      obtain ⟨hmω, u, hu_fn, _, _, hu_eq⟩ :=
        exists_code_of_finPartFunsM hval_surj hκ.1.1 hqpf (domM_sub_of_finPartFunsM hqpf) hω₁_sub_κ
      set m := cardM (domM q)
      have huF : u ∈ₘ F2κ := mem_sUnionM.mpr ⟨funsM (doubleM m) κ, (mem_imageM _).mpr ⟨m, hmω, rfl⟩, hu_fn⟩
      let w := opairM k (opairM m u)
      have hwS : w ∈ₘ WitSpace := opairM_mem_prodM.mpr ⟨hk3, opairM_mem_prodM.mpr ⟨hmω, huF⟩⟩
      exact ⟨w, (mem_sepM _).mpr ⟨hwS, by
        dsimp only [w]; simp only [fstM_opairM, sndM_opairM]
        exact ⟨hk3, hmω, hu_fn, fun _ => ⟨hu_eq.symm ▸ hqP, hu_eq.symm ▸ hqple, hu_eq.symm ▸ hqD⟩⟩⟩⟩
    · have h0u : emptyM M ∈ₘ funsM (doubleM (emptyM M)) κ := by
        rw [doubleM_zero]; exact mem_funsM.mpr ⟨fun r hr => (notMem_emptyM r hr).elim, fun i hi => (notMem_emptyM i hi).elim⟩
      have huF : emptyM M ∈ₘ F2κ := mem_sUnionM.mpr ⟨funsM (doubleM (emptyM M)) κ, (mem_imageM _).mpr ⟨emptyM M, natToM_mem_omegaM 0, rfl⟩, h0u⟩
      have h03 : emptyM M ∈ₘ natToM M 3 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))))
      let w := opairM (emptyM M) (opairM (emptyM M) (emptyM M))
      have hwS : w ∈ₘ WitSpace := opairM_mem_prodM.mpr ⟨h03, opairM_mem_prodM.mpr ⟨natToM_mem_omegaM 0, huF⟩⟩
      exact ⟨w, (mem_sepM _).mpr ⟨hwS, by
        dsimp only [w]; simp only [fstM_opairM, sndM_opairM]
        exact ⟨h03, natToM_mem_omegaM 0, h0u, fun h => (hpP h).elim⟩⟩⟩
  let wOf : M → M → M := fun n t => chW ⬝ₘ WitSet (opairM n t)
  have hwOf_def : DefFn2 M wOf := by
    have h4 : Definable M (fun xs : Fin 4 → M => opairM (xs 0) (xs 1) = xs 3 ∧ (chW ⬝ₘ WitSet (xs 3)) = xs 2) :=
      (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
        ((DefFn1.comp hWitSet_def (DefFn2.fix_left defFn2_appM chW)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2))
    exact (Definable.ex h4).iff_of_equiv fun xs =>
      ⟨fun ⟨p, h1, h2⟩ => by have h1' : opairM (xs 0) (xs 1) = p := h1; dsimp only [wOf]; rw [h1']; exact h2,
       fun h => ⟨opairM (xs 0) (xs 1), rfl, h⟩⟩
  have hwOf_spec : ∀ n t : M, n ∈ₘ ω → t ∈ₘ funsM (addM (natToM M 2) (doubleM n)) κ →
      let w := wOf n t; let k := fstM w; let m := fstM (sndM w); let u := sndM (sndM w)
      k ∈ₘ natToM M 3 ∧ m ∈ₘ ω ∧ u ∈ₘ funsM (doubleM m) κ ∧
      (condOf valDec n (tailOf (natToM M 2) n t) ∈ₘ Pκ →
        let q := condOf valDec m u
        q ∈ₘ Pκ ∧ pleIter q (condOf valDec n (tailOf (natToM M 2) n t)) ∧
        opairM (opairM (t ⬝ₘ emptyM M) (t ⬝ₘ natToM M 1)) (opairM k q) ∈ₘ D) := fun n t hn ht => by
    have htF : t ∈ₘ F2plusκ := mem_sUnionM.mpr ⟨funsM (addM (natToM M 2) (doubleM n)) κ, (mem_imageM _).mpr ⟨n, hn, rfl⟩, ht⟩
    have hnt : opairM n t ∈ₘ DomW := (mem_sepM hdomW_def).mpr ⟨opairM_mem_prodM.mpr ⟨hn, htF⟩, by simp [fstM_opairM, sndM_opairM, ht]⟩
    have hm := ((mem_sepM _).mp (hchW_mem _ ((mem_imageM hWitSet_def).mpr ⟨opairM n t, hnt, rfl⟩))).2
    dsimp only [wOf, WitSet]
    simpa only [fstM_opairM, sndM_opairM] using hm
  let ar2 : M → M := fun n => addM (natToM M 2) (doubleM n)
  have har2_def : DefFn1 M ar2 := DefFn1.comp defFn1_doubleM (DefFn2.fix_left defFn2_addM (natToM M 2))
  have har2_ω : ∀ n : M, n ∈ₘ ω → ar2 n ∈ₘ ω := fun _ hn => addM_mem_omegaM (natToM_mem_omegaM 2) (doubleM_mem_omegaM hn)
  -- `S_WK`: `k = fstM (wOf n t)`
  have hWK_def : DefFn2 M (fun n t => fstM (wOf n t)) :=
    (Definable.ex ((hwOf_def.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
      (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))).iff_of_equiv fun xs =>
      ⟨fun ⟨w, h1, h2⟩ => by have h1' : wOf (xs 0) (xs 1) = w := h1; dsimp only; rw [h1']; exact h2, fun h => ⟨wOf (xs 0) (xs 1), rfl, h⟩⟩
  obtain ⟨S_WK, hSWK_ops, hSWK_card, hSWK_spec⟩ := build_omega_op_family hκ hωκ ar2 (fun n t => fstM (wOf n t))
    har2_def hWK_def har2_ω fun n t hn ht => h3_sub_κ _ (hwOf_spec n t hn ht).1
  -- `S_WL`: `m = fstM (sndM (wOf n t))`
  have hWL_def : DefFn2 M (fun n t => fstM (sndM (wOf n t))) :=
    (Definable.ex ((hwOf_def.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
      ((DefFn1.comp defFn1_sndM defFn1_fstM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))).iff_of_equiv fun xs =>
      ⟨fun ⟨w, h1, h2⟩ => by have h1' : wOf (xs 0) (xs 1) = w := h1; dsimp only; rw [h1']; exact h2, fun h => ⟨wOf (xs 0) (xs 1), rfl, h⟩⟩
  obtain ⟨S_WL, hSWL_ops, hSWL_card, hSWL_spec⟩ := build_omega_op_family hκ hωκ ar2 (fun n t => fstM (sndM (wOf n t)))
    har2_def hWL_def har2_ω fun n t hn ht => hω_sub_κ _ (hwOf_spec n t hn ht).2.1
  -- `S_WU`: arity `succOrdM (ar2 n)`, maps `t'` to `u ⬝ₘ (t' ⬝ₘ ar2 n)` (if `< 2m`, else `0`) where `t = restrictSet t' (ar2 n)`
  let valWU : M → M → M := fun n t' => open Classical in
    let w := wOf n (restrictSet t' (ar2 n))
    if (t' ⬝ₘ ar2 n) ∈ₘ doubleM (fstM (sndM w)) then sndM (sndM w) ⬝ₘ (t' ⬝ₘ ar2 n) else emptyM M
  have hWU_def : DefFn2 M valWU := by
    have h9 : Definable M (fun ys : Fin 9 → M =>
        ar2 (ys 0) = ys 3 ∧ (ys 1 ⬝ₘ ys 3) = ys 4 ∧ restrictSet (ys 1) (ys 3) = ys 5 ∧
        wOf (ys 0) (ys 5) = ys 6 ∧ doubleM (fstM (sndM (ys 6))) = ys 7 ∧
        (sndM (sndM (ys 6)) ⬝ₘ ys 4) = ys 8 ∧
        ((ys 4 ∈ₘ ys 7 ∧ ys 2 = ys 8) ∨ (¬ (ys 4 ∈ₘ ys 7) ∧ ys 2 = emptyM M))) := by
      have hdm : DefFn1 M (fun w => doubleM (fstM (sndM w))) :=
        DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_fstM) defFn1_doubleM
      have happ_ss : DefFn2 M (fun w j => sndM (sndM w) ⬝ₘ j) :=
        (Definable.ex (((DefFn1.comp defFn1_sndM defFn1_sndM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2)))).iff_of_equiv fun xs =>
          ⟨fun ⟨u, h1, h2⟩ => by have h1' : sndM (sndM (xs 0)) = u := h1; dsimp only; rw [h1']; exact h2, fun h => ⟨_, rfl, h⟩⟩
      exact (har2_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
          ((defFn2_restrictSet.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5)).and
            ((hwOf_def.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
              ((hdm.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
                ((happ_ss.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 8)).and
                  (((Definable.mem 4 7).and (Definable.eq 2 8)).or
                    ((Definable.mem 4 7).not.and ((Def1.eq_const (emptyM M)).reindex (fun _ : Fin 1 => 2)))))))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9)))))).iff_of_equiv fun xs =>
      ⟨fun ⟨a, j, t, w, dm, uj, h1, h2, h3, h4, h5, h6, h7⟩ => by
         have h1' : ar2 (xs 0) = a := h1; have h2' : (xs 1 ⬝ₘ a) = j := h2; have h3' : restrictSet (xs 1) a = t := h3
         have h4' : wOf (xs 0) t = w := h4; have h5' : doubleM (fstM (sndM w)) = dm := h5; have h6' : (sndM (sndM w) ⬝ₘ j) = uj := h6
         dsimp only [valWU]; rw [h1', h2', h3', h4', h5', h6']
         rcases h7 with ⟨hm, he⟩ | ⟨hm, he⟩
         · have hm' : j ∈ₘ dm := hm; have he' : xs 2 = uj := he; simp [hm', he']
         · have hm' : ¬ (j ∈ₘ dm) := hm; have he' : xs 2 = emptyM M := he; simp [hm', he'],
       fun he => ⟨ar2 (xs 0), xs 1 ⬝ₘ ar2 (xs 0), restrictSet (xs 1) (ar2 (xs 0)), wOf (xs 0) (restrictSet (xs 1) (ar2 (xs 0))),
         doubleM (fstM (sndM (wOf (xs 0) (restrictSet (xs 1) (ar2 (xs 0)))))),
         sndM (sndM (wOf (xs 0) (restrictSet (xs 1) (ar2 (xs 0))))) ⬝ₘ (xs 1 ⬝ₘ ar2 (xs 0)),
         rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only [valWU] at he; split_ifs at he with hc <;> [exact Or.inl ⟨hc, he.symm⟩; exact Or.inr ⟨hc, he.symm⟩]⟩⟩
  have hWU_ran : ∀ n t' : M, n ∈ₘ ω → t' ∈ₘ funsM (succOrdM (ar2 n)) κ → valWU n t' ∈ₘ κ := fun n t' hn ht' => by
    have hres : restrictSet t' (ar2 n) ∈ₘ funsM (ar2 n) κ := by
      have hf := mem_funsM.mp ht'
      refine mem_funsM.mpr ⟨fun q hq => ?_, fun i hi => ?_⟩
      · rcases mem_prodM.mp (hf.1 q (mem_restrictSet.mp hq).1) with ⟨a, _, b, hb, rfl⟩
        exact opairM_mem_prodM.mpr ⟨by simpa [fstM_opairM] using (mem_restrictSet.mp hq).2, hb⟩
      · obtain ⟨b, hb, hib, huniq⟩ := hf.2 i (mem_succOrdM.mpr (Or.inr hi))
        exact ⟨b, hb, mem_restrictSet.mpr ⟨hib, by simp [fstM_opairM, hi]⟩, fun y hy => huniq y (mem_restrictSet.mp hy).1⟩
    have hw := hwOf_spec n (restrictSet t' (ar2 n)) hn hres
    dsimp only [valWU]; split_ifs with hc
    · exact appM_mem (mem_funsM.mp hw.2.2.1) hc
    · exact h0κ
  obtain ⟨S_WU, hSWU_ops, hSWU_card, hSWU_spec⟩ := build_omega_op_family hκ hωκ
    (fun n => succOrdM (ar2 n)) valWU (DefFn1.comp har2_def defFn1_succOrdM) hWU_def
    (fun n hn => mem_omegaM_succ (har2_ω n hn)) hWU_ran
  -- Assemble `S` of cardinality `≤ ω₁`!
  let S := (((((S_dom ∪ₘ singM opSB) ∪ₘ S_P) ∪ₘ S_D) ∪ₘ S_WK) ∪ₘ S_WL) ∪ₘ S_WU
  have hS_ops : IsTaggedOpsM κ S := fun p hp => by
    simp only [S, mem_unionM] at hp
    rcases hp with (((((h | h) | h) | h) | h) | h) | h
    · exact hS_dom_ops p h
    · exact hopSB_ok p h
    · exact hSP_ops p h
    · exact hSD_ops p h
    · exact hSWK_ops p h
    · exact hSWL_ops p h
    · exact hSWU_ops p h
  have hS_card : CardLeM S ω₁ := by
    have hsing_le : CardLeM (singM opSB) ω₁ := by
      have hf : IsFuncM (singM (opairM opSB (emptyM M))) (singM opSB) ω₁ :=
        ⟨fun q hq => by rw [mem_singM.mp hq]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hω₁_inf.2 _ (natToM_mem_omegaM 0)⟩,
         fun x hx => ⟨emptyM M, hω₁_inf.2 _ (natToM_mem_omegaM 0), by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
           fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
      exact ⟨_, hf, fun x hx y hy _ => (mem_singM.mp hx).trans (mem_singM.mp hy).symm⟩
    exact cardLeM_union hω₁_inf (cardLeM_union hω₁_inf (cardLeM_union hω₁_inf (cardLeM_union hω₁_inf
      (cardLeM_union hω₁_inf (cardLeM_union hω₁_inf hS_dom_card hsing_le) hSP_card) hSD_card) hSWK_card) hSWL_card) hSWU_card
  have hS_lt_κ : CardLtM S κ := cardLtM_of_le_cardLtM hκ hS_card (cardLtM_of_mem_cardinal hκ hω₁_lt_κ)
  -- Intersect `C` with the club `C_cl` of closure points of `S` above `α₀ ∪ ω₁`!
  let α₁ := α₀ ∪ₘ ω₁
  have hα₁ : α₁ ∈ₘ κ := by
    rcases ord_union_eq_max (isOrdinalM_mem hκ.1.1 hα₀) hω₁_spec.1.1 with h' | h'
    · show α₀ ∪ₘ ω₁ ∈ₘ κ; rw [h']; exact hα₀
    · show α₀ ∪ₘ ω₁ ∈ₘ κ; rw [h']; exact hω₁_lt_κ
  obtain ⟨C_cl, hC_cl_club, hC_cl_spec⟩ : ∃ C_cl : M, IsClubM κ C_cl ∧
      ∀ γ : M, γ ∈ₘ C_cl → α₁ ∈ₘ γ ∧
        ∀ op : M, op ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM op) γ → (sndM op ⬝ₘ t) ∈ₘ γ :=
    ⟨_, closure_points_isClub hκ_inacc hS_lt_κ hS_ops α₁ hα₁, fun γ hγ => ((mem_sepM _).mp hγ).2⟩
  have hC_inter : IsClubM κ (C ∩ₘ C_cl) := inter_club_isClub hκ hU hC hC_cl_club
  -- Apply `measurable_indiscernible_system` to `(κ, U, S, C ∩ C_cl, α₀)`!
  obtain ⟨δ, θ, N, h, hδ_in, hα₀_δ, hInd⟩ :=
    measurable_indiscernible_system hκ hωκ hU hS_ops hS_card hC_inter hα₀
  have hδC : δ ∈ₘ C := (mem_interM.mp hδ_in).1
  have hδ_cl := hC_cl_spec δ (mem_interM.mp hδ_in).2
  have hδ_κ : δ ∈ₘ κ := hInd.1
  have hδ_lim : IsLimitOrdM δ := hInd.2.1
  have hδ_s : δ ∈ₘ succOrdM κ := mem_succOrdM.mpr (Or.inr hδ_κ)
  have hκ_s : κ ∈ₘ succOrdM κ := mem_succOrdM.mpr (Or.inl rfl)
  have hδ_sub_κ : δ ⊆ₘ κ := hκ.1.1.1 δ hδ_κ
  have hω₁_sub_δ : ω₁ ⊆ₘ δ := fun z hz =>
    hδ_lim.1.1 α₁ hδ_cl.1 z (mem_unionM.mpr (Or.inr hz))
  set Pδ := iterPseq Q ⬝ₘ δ
  set Dδ := D ∩ₘ prodM (prodM δ δ) (prodM (natToM M 3) Pδ)
  -- Helper: small finite prefix builders of length 2 and 3 into `X`!
  have hmk2 : ∀ X a b : M, a ∈ₘ X → b ∈ₘ X →
      ∃ pref : M, IsFuncM pref (natToM M 2) X ∧ (pref ⬝ₘ emptyM M) = a ∧ (pref ⬝ₘ natToM M 1) = b := fun X a b ha hb => by
    let gFn : M → M := open Classical in fun i => if i = emptyM M then a else b
    have hg_def : DefFn1 M gFn :=
      (((Def2.of_def1_left (Def1.eq_const (emptyM M))).and (DefFn1.const a)).or
        ((Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and (DefFn1.const b))).iff_of_equiv fun i y => by
        dsimp only [gFn]; split_ifs with h0 <;> simp [h0]
    have hg_ran : ∀ i : M, i ∈ₘ natToM M 2 → gFn i ∈ₘ X := fun i _ => by dsimp only [gFn]; split_ifs; exact ha; exact hb
    have h02 : emptyM M ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
    have h12 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
    refine ⟨mkFuncM (natToM M 2) hg_def, isFuncM_mkFuncM hg_def hg_ran, ?_, ?_⟩
    · rw [appM_mkFuncM hg_def hg_ran h02]; dsimp only [gFn]; simp
    · rw [appM_mkFuncM hg_def hg_ran h12]; dsimp only [gFn]; simp [h1ne0]
  have hmk3 : ∀ X a b c : M, a ∈ₘ X → b ∈ₘ X → c ∈ₘ X →
      ∃ pref : M, IsFuncM pref (natToM M 3) X ∧
        (pref ⬝ₘ emptyM M) = a ∧ (pref ⬝ₘ natToM M 1) = b ∧ (pref ⬝ₘ natToM M 2) = c := fun X a b c ha hb hc => by
    have h2ne0 : natToM M 2 ≠ emptyM M := fun h' =>
      notMem_emptyM (natToM M 1) (by have hm : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl); rwa [h'] at hm)
    have h2ne1 : natToM M 2 ≠ natToM M 1 := fun h' =>
      mem_irreflM (natToM M 1) (by have hm : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl); rwa [h'] at hm)
    let gFn : M → M := open Classical in fun i => if i = emptyM M then a else if i = natToM M 1 then b else c
    have hg_def : DefFn1 M gFn :=
      (((Def2.of_def1_left (Def1.eq_const (emptyM M))).and (DefFn1.const a)).or
        (((Def2.of_def1_left ((Def1.eq_const (emptyM M)).not.and (Def1.eq_const (natToM M 1)))).and (DefFn1.const b)).or
          ((Def2.of_def1_left ((Def1.eq_const (emptyM M)).not.and (Def1.eq_const (natToM M 1)).not)).and (DefFn1.const c)))).iff_of_equiv fun i y => by
        dsimp only [gFn]; by_cases h0 : i = emptyM M
        · simp [h0]
        · by_cases h1 : i = natToM M 1
          · simp [h1, h1ne0]
          · simp [h0, h1]
    have hg_ran : ∀ i : M, i ∈ₘ natToM M 3 → gFn i ∈ₘ X := fun i _ => by dsimp only [gFn]; split_ifs; exact ha; exact hb; exact hc
    have h03 : emptyM M ∈ₘ natToM M 3 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))))
    have h13 : natToM M 1 ∈ₘ natToM M 3 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
    have h23 : natToM M 2 ∈ₘ natToM M 3 := mem_succOrdM.mpr (Or.inl rfl)
    refine ⟨mkFuncM (natToM M 3) hg_def, isFuncM_mkFuncM hg_def hg_ran, ?_, ?_, ?_⟩
    · rw [appM_mkFuncM hg_def hg_ran h03]; dsimp only [gFn]; simp
    · rw [appM_mkFuncM hg_def hg_ran h13]; dsimp only [gFn]; simp [h1ne0]
    · rw [appM_mkFuncM hg_def hg_ran h23]; dsimp only [gFn]; simp [h2ne0, h2ne1]
  -- Shared Witness Lemma for any `S`-closed `X ⊆ δ` with `ω₁ ⊆ X` (proves BOTH `IsColorSpecM Pδ δ Dδ` AND Clause D!):
  have hWit_in_X : ∀ X : M, X ⊆ₘ δ → ω₁ ⊆ₘ X →
      (∀ op : M, op ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM op) X → (sndM op ⬝ₘ t) ∈ₘ X) →
      ∀ γ₁ γ₂ p : M, γ₁ ∈ₘ X → γ₂ ∈ₘ X → p ∈ₘ Pδ → domM p ⊆ₘ X →
        ∃ q k : M, q ∈ₘ Pδ ∧ domM q ⊆ₘ X ∧ pleIter q p ∧ k ∈ₘ natToM M 3 ∧
          opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ Dδ := by
    intro X hXδ hω₁X hXcl γ₁ γ₂ p hγ₁ hγ₂ hpδ hdomX
    have hXκ : X ⊆ₘ κ := subM_trans hXδ hδ_sub_κ
    have hpκ : p ∈ₘ Pκ := iter_sub_mono hQ.1 hδ_s hκ_s hδ_sub_κ hpδ
    have hpf := ((hQ.1.2.2.2.2.2 δ hδ_s p).mp hpδ).1
    obtain ⟨hnω, t₀, ht₀_fn, _, _, ht₀_eq⟩ := exists_code_of_finPartFunsM hval_surj hδ_lim.1 hpf hdomX hω₁X
    set n := cardM (domM p)
    obtain ⟨pref, hpref_fn, hpref0, hpref1⟩ := hmk2 X γ₁ γ₂ hγ₁ hγ₂
    obtain ⟨t, ht_fn, ht_pref, ht_tail⟩ :=
      exists_prepend_tuple (natToM_mem_omegaM 2) (doubleM_mem_omegaM hnω) hpref_fn (mem_funsM.mp ht₀_fn)
    have ht_κ : t ∈ₘ funsM (ar2 n) κ := mem_funsM.mpr (isFuncM_cod_mono ht_fn hXκ)
    have h02 : emptyM M ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
    have h12 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
    have ht0 : (t ⬝ₘ emptyM M) = γ₁ := (ht_pref _ h02).trans hpref0
    have ht1 : (t ⬝ₘ natToM M 1) = γ₂ := (ht_pref _ h12).trans hpref1
    have htail_eq : tailOf (natToM M 2) n t = t₀ := by
      have hfn1 : IsFuncM (tailOf (natToM M 2) n t) (doubleM n) X :=
        isFuncM_mkFuncM _ fun i hi => by rw [ht_tail i hi]; exact appM_mem (mem_funsM.mp ht₀_fn) hi
      exact func_extM hfn1 (mem_funsM.mp ht₀_fn) fun i hi =>
        (appM_mkFuncM _ (fun j hj => by rw [ht_tail j hj]; exact appM_mem (mem_funsM.mp ht₀_fn) hj) hi).trans (ht_tail i hi)
    have hw := hwOf_spec n t hnω ht_κ
    rw [htail_eq, ht₀_eq, ht0, ht1] at hw
    set k := fstM (wOf n t)
    set m := fstM (sndM (wOf n t))
    set u := sndM (sndM (wOf n t))
    set q := condOf valDec m u
    obtain ⟨hqκ, hqple, hqD⟩ := hw.2.2.2 hpκ
    -- Show `∀ j ∈ doubleM m, (u ⬝ₘ j) ∈ₘ X` via `S_WU`!
    obtain ⟨fWU, hfWU_mem, _, hfWU_app⟩ := hSWU_spec n hnω
    have hfWU_S : opairM (succOrdM (ar2 n)) fWU ∈ₘ S := by
      dsimp only [S]; exact mem_unionM.mpr (Or.inr hfWU_mem)
    have hu_in_X : ∀ j : M, j ∈ₘ doubleM m → (u ⬝ₘ j) ∈ₘ X := fun j hj => by
      have hjX : j ∈ₘ X := hω₁X j (hω₁_inf.2 j (omegaM_isOrdinal.1 _ (doubleM_mem_omegaM hw.2.1) j hj))
      let t' := insertM (opairM (ar2 n) j) t
      have ht'_fn : IsFuncM t' (succOrdM (ar2 n)) X := by
        refine ⟨fun r hr => ?_, fun a ha => ?_⟩
        · rcases mem_insertM.mp hr with rfl | hrt
          · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hjX⟩
          · rcases mem_prodM.mp (ht_fn.1 r hrt) with ⟨i, hi, v, hv, rfl⟩
            exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hi), hv⟩
        · rcases mem_succOrdM.mp ha with rfl | hal
          · refine ⟨j, hjX, mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
            rcases mem_insertM.mp hy with heq | hrt
            · exact (opairM_inj heq).2
            · exact (mem_irreflM _ (opairM_mem_prodM.mp (ht_fn.1 _ hrt)).1).elim
          · obtain ⟨v, hv, hav, huniq⟩ := ht_fn.2 a hal
            refine ⟨v, hv, mem_insertM.mpr (Or.inr hav), fun y hy => ?_⟩
            rcases mem_insertM.mp hy with heq | hrt
            · exact (mem_irreflM _ ((opairM_inj heq).1 ▸ hal)).elim
            · exact huniq y hrt
      have ht'_top : (t' ⬝ₘ ar2 n) = j := appM_eq_of_mem ht'_fn (mem_insertM.mpr (Or.inl rfl))
      have ht'_res : restrictSet t' (ar2 n) = t := extM fun r => by
        rw [mem_restrictSet]; constructor
        · rintro ⟨hr, hfst⟩
          rcases mem_insertM.mp hr with rfl | hrt
          · rw [fstM_opairM] at hfst; exact (mem_irreflM _ hfst).elim
          · exact hrt
        · intro hrt
          exact ⟨mem_insertM.mpr (Or.inr hrt), by
            rcases mem_prodM.mp (ht_fn.1 r hrt) with ⟨i, hi, _, _, rfl⟩; rwa [fstM_opairM]⟩
      have hcl_val := hXcl _ hfWU_S t' (by rw [fstM_opairM]; exact mem_funsM.mpr ht'_fn)
      rw [sndM_opairM] at hcl_val
      have ht'_κ : t' ∈ₘ funsM (succOrdM (ar2 n)) κ := mem_funsM.mpr (isFuncM_cod_mono ht'_fn hXκ)
      rw [hfWU_app t' ht'_κ] at hcl_val
      dsimp only [valWU] at hcl_val
      rw [ht'_top, ht'_res] at hcl_val
      simpa only [m, u, hj, ↓reduceIte] using hcl_val
    have hq_dom_X : domM q ⊆ₘ X := fun γ hγ => by
      rcases mem_domM.mp hγ with ⟨v, hv⟩
      rcases mem_condOf.mp hv with ⟨i, hi, heq⟩
      rw [(opairM_inj heq).1]
      exact hu_in_X i (addM_le_right hw.2.1 hw.2.1 i hi)
    have hqpf := ((hQ.1.2.2.2.2.2 κ hκ_s q).mp hqκ).1
    have hqδ : q ∈ₘ Pδ := by
      have h1 := restrictSet_ord_mem_iter hQ.1 hδ_s hκ_s hδ_sub_κ hqκ
      rwa [restrictSet_eq_self hqpf (subM_trans hq_dom_X hXδ)] at h1
    refine ⟨q, k, hqδ, hq_dom_X, hqple, hw.1, mem_interM.mpr ⟨hqD,
      opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hXδ γ₁ hγ₁, hXδ γ₂ hγ₂⟩, opairM_mem_prodM.mpr ⟨hw.1, hqδ⟩⟩⟩⟩
  -- Verify `IsColorSpecM Pδ δ Dδ`:
  have hDδ_spec : IsColorSpecM Pδ δ Dδ := by
    refine ⟨fun x hx => (mem_interM.mp hx).2, fun γ₁ γ₂ k p q hmem hqδ hple => ?_, fun γ₁ γ₂ k₁ k₂ p h1 h2 => ?_, fun γ₁ γ₂ p h1 h2 hpδ => ?_⟩
    · have hD1 := (mem_interM.mp hmem).1
      have hpr := opairM_mem_prodM.mp (mem_interM.mp hmem).2
      have hγ := opairM_mem_prodM.mp hpr.1
      have hk := (opairM_mem_prodM.mp hpr.2).1
      exact mem_interM.mpr ⟨hD.2.1 γ₁ γ₂ k p q hD1 (iter_sub_mono hQ.1 hδ_s hκ_s hδ_sub_κ hqδ) hple,
        opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr hγ, opairM_mem_prodM.mpr ⟨hk, hqδ⟩⟩⟩
    · exact hD.2.2.1 γ₁ γ₂ k₁ k₂ p (mem_interM.mp h1).1 (mem_interM.mp h2).1
    · have hpf := ((hQ.1.2.2.2.2.2 δ hδ_s p).mp hpδ).1
      obtain ⟨q, k, hqδ, _, hqple, hk3, hqD⟩ :=
        hWit_in_X δ (subM_refl δ) hω₁_sub_δ hδ_cl.2 γ₁ γ₂ p h1 h2 hpδ (domM_sub_of_finPartFunsM hpf)
      exact ⟨q, k, hqδ, hqple, hk3, hqD⟩
  -- Unpack `IsIndiscSystemM` fields:
  have hN_fn := hInd.2.2.2.2.2.1
  have hN_props := hInd.2.2.2.2.2.2.1
  have hh_props := hInd.2.2.2.2.2.2.2.2.1
  -- Clause A: `domM p₀ ⊆ N ⬝ₘ emptyM M`!
  have hClauseA : domM p₀ ⊆ₘ (N ⬝ₘ emptyM M) := fun γ hγ => by
    have hγκ : γ ∈ₘ κ := hκ.1.1.1 α₀ hα₀ γ (hp₀_dom γ hγ)
    have hop_S : mkConstOp γ ∈ₘ S := by
      dsimp only [S]
      exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl ((mem_imageM hmkConstOp_def).mpr ⟨γ, hγ, rfl⟩))))))))))))
    have h0f : emptyM M ∈ₘ funsM (fstM (mkConstOp γ)) (N ⬝ₘ emptyM M) := by
      rw [fstM_opairM]; exact mem_funsM.mpr ⟨fun r hr => (notMem_emptyM r hr).elim, fun i hi => (notMem_emptyM i hi).elim⟩
    have hcl := (hN_props (emptyM M) (emptyM_mem_subLe2M ω₁)).2.2.2 (mkConstOp γ) hop_S (emptyM M) h0f
    have h0fκ : emptyM M ∈ₘ funsM (emptyM M) κ := mem_funsM.mpr ⟨fun r hr => (notMem_emptyM r hr).elim, fun i hi => (notMem_emptyM i hi).elim⟩
    rwa [(hmkConstOp_ok γ hγκ).2.2 (emptyM M) h0fκ] at hcl
  -- Clause B: `Pδ`-restriction closure under `N_s`!
  have hClauseB : ∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ p : M, p ∈ₘ Pδ → restrictSet p (N ⬝ₘ s) ∈ₘ Pδ := by
    intro s hs p hpδ
    have hNsp := hN_props s hs
    have hNs_sub_δ : (N ⬝ₘ s) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn hs)
    have hNs_sub_κ : (N ⬝ₘ s) ⊆ₘ κ := subM_trans hNs_sub_δ hδ_sub_κ
    have hopSB_S : opSB ∈ₘ S := by
      dsimp only [S]
      exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))))))))))))
    have hp_spec := (hQ.1.2.2.2.2.2 δ hδ_s p).mp hpδ
    refine (hQ.1.2.2.2.2.2 δ hδ_s (restrictSet p (N ⬝ₘ s))).mpr ⟨restrictSet_mem_finPartFunsM hp_spec.1, fun β hβ => ?_⟩
    rw [domM_restrictSet hp_spec.1] at hβ
    rcases mem_interM.mp hβ with ⟨hβp, hβNs⟩
    have hβδ : β ∈ₘ δ := domM_sub_of_finPartFunsM hp_spec.1 β hβp
    have hβκ : β ∈ₘ κ := hδ_sub_κ β hβδ
    have happ : (restrictSet p (N ⬝ₘ s) ⬝ₘ β) = (p ⬝ₘ β) := appM_restrictSet hp_spec.1 hβp hβNs
    have hcoords := hp_spec.2 β hβp
    refine ⟨fun h0 => happ.symm ▸ hcoords.1 h0, fun h1 => ?_⟩
    -- Show `∀ u ∈ subLe2M ω₁, (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ u) ⊆ₘ (N ⬝ₘ s)` via `opSB`!
    have hNβ_sub : ∀ u : M, u ∈ₘ subLe2M ω₁ → (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ u) ⊆ₘ (N ⬝ₘ s) := fun u hu x hx => by
      have he_sp := ((mem_sepM _).mp (hchSB_mem _ ((mem_imageM hSBset_def).mpr ⟨β, hβκ, rfl⟩))).2.2 h1 u hu x hx
      obtain ⟨ι, hιω₁, hιeq⟩ := he_sp
      obtain ⟨t, ht_fn, ht0, ht1⟩ := hmk2 (N ⬝ₘ s) β ι hβNs (hNsp.1 ι hιω₁)
      have hcl := hNsp.2.2.2 opSB hopSB_S t (by rw [fstM_opairM]; exact mem_funsM.mpr ht_fn)
      rw [sndM_opairM, appM_mkFuncM hopSB_def hopSB_ran (mem_funsM.mpr (isFuncM_cod_mono ht_fn hNs_sub_κ))] at hcl
      dsimp only [opSBFn] at hcl
      rw [ht0, ht1] at hcl
      simp only [hιω₁, ↓reduceIte] at hcl
      rwa [hιeq] at hcl
    have hple_lift : ∀ r' : M, domM r' ⊆ₘ (N ⬝ₘ s) → pleIter (restrictSet p β) r' →
        pleIter (restrictSet (restrictSet p (N ⬝ₘ s)) β) r' := fun r' hr'dom hple => by
      have hr'p := hple.1
      have hres_pf : restrictSet p (N ⬝ₘ s) ∈ₘ finPartFunsM δ := restrictSet_mem_finPartFunsM hp_spec.1
      refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
      · have hγpb := hr'p γ hγ
        rw [domM_restrictSet hp_spec.1] at hγpb
        rw [domM_restrictSet hres_pf, domM_restrictSet hp_spec.1]
        exact mem_interM.mpr ⟨mem_interM.mpr ⟨(mem_interM.mp hγpb).1, hr'dom γ hγ⟩, (mem_interM.mp hγpb).2⟩
      · have hγpb := hr'p γ hγ
        rw [domM_restrictSet hp_spec.1] at hγpb
        have hγp := (mem_interM.mp hγpb).1
        have hγβ := (mem_interM.mp hγpb).2
        have hγr : γ ∈ₘ domM (restrictSet p (N ⬝ₘ s)) := by
          rw [domM_restrictSet hp_spec.1]; exact mem_interM.mpr ⟨hγp, hr'dom γ hγ⟩
        rw [appM_restrictSet hres_pf hγr hγβ, appM_restrictSet hp_spec.1 hγp (hr'dom γ hγ),
            ← appM_restrictSet hp_spec.1 hγp hγβ]
        exact hple.2 γ hγ
    have hvsb := hcoords.2 h1
    have hSBβ := hQ.1.2.2.2.2.1 β hβκ h1
    refine ⟨happ.symm ▸ hvsb.1, fun ξ hξ => ?_, fun ξ ζ hξ hζ hlt => ?_⟩
    · rw [happ] at hξ
      have hξ_ω₁ : ξ ∈ₘ ω₁ := (mem_sbCondsM.mp hvsb.1).1 ξ hξ
      exact hple_lift _ (subM_trans (hSBβ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ hξ_ω₁) (hNβ_sub _ (singM_mem_subLe2M hξ_ω₁))) (hvsb.2.1 ξ hξ)
    · rw [happ] at hξ hζ
      have hξ_ω₁ : ξ ∈ₘ ω₁ := (mem_sbCondsM.mp hvsb.1).1 ξ hξ
      have hζ_ω₁ : ζ ∈ₘ ω₁ := (mem_sbCondsM.mp hvsb.1).1 ζ hζ
      obtain ⟨q, q', hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9⟩ := hvsb.2.2 ξ ζ hξ hζ hlt
      exact ⟨q, q', hq1, hq2, hq3, hq4, hple_lift q (subM_trans hq3 (hNβ_sub _ (pairM_mem_subLe2M hξ_ω₁ hζ_ω₁))) hq5, hq6, hq7, hq8, hq9⟩
  -- Clause C1: `h_{s,t}`-invariance of `Pδ`!
  have hClauseC1 : ∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
      ∀ p : M, p ∈ₘ Pδ → domM p ⊆ₘ (N ⬝ₘ s) → pushCond (h ⬝ₘ opairM s t) p ∈ₘ Pδ := by
    intro s t hs ht hcard p hpδ hdomNs
    have hf_sp := hh_props s t hs ht hcard
    set f := h ⬝ₘ opairM s t
    have hNs_sub_δ : (N ⬝ₘ s) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn hs)
    have hNt_sub_δ : (N ⬝ₘ t) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn ht)
    have hNs_sub_κ : (N ⬝ₘ s) ⊆ₘ κ := subM_trans hNs_sub_δ hδ_sub_κ
    have hNt_sub_κ : (N ⬝ₘ t) ⊆ₘ κ := subM_trans hNt_sub_δ hδ_sub_κ
    have hω₁_N0 : ω₁ ⊆ₘ (N ⬝ₘ emptyM M) := (hN_props (emptyM M) (emptyM_mem_subLe2M ω₁)).1
    have hf_fix_ω₁ : ∀ ι : M, ι ∈ₘ ω₁ → (f ⬝ₘ ι) = ι := fun ι hι => hf_sp.2.2.1 ι (hω₁_N0 ι hι)
    have hpf := ((hQ.1.2.2.2.2.2 δ hδ_s p).mp hpδ).1
    obtain ⟨hnω, u, hu_fn, _, hu_hi, hu_eq⟩ :=
      exists_code_of_finPartFunsM hval_surj hδ_lim.1 hpf hdomNs (hN_props s hs).1
    set n := cardM (domM p)
    obtain ⟨fP, hfP_mem, _, hfP_app⟩ := hSP_spec n hnω
    have hfP_S : opairM (doubleM n) fP ∈ₘ S := by
      dsimp only [S]
      exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hfP_mem)))))))))
    have hcomm := hf_sp.2.2.2 _ hfP_S u (by rw [fstM_opairM]; exact hu_fn)
    rw [fstM_opairM, sndM_opairM] at hcomm
    have hu_κ : u ∈ₘ funsM (doubleM n) κ := mem_funsM.mpr (isFuncM_cod_mono (mem_funsM.mp hu_fn) hNs_sub_κ)
    have hfu_κ : compM f u (doubleM n) ∈ₘ funsM (doubleM n) κ :=
      mem_funsM.mpr (isFuncM_cod_mono (isFuncM_compM (mem_funsM.mp hu_fn) hf_sp.1.1.1) hNt_sub_κ)
    rw [hfP_app u hu_κ, hfP_app _ hfu_κ] at hcomm
    dsimp only [valP] at hcomm
    have hpκ : p ∈ₘ Pκ := iter_sub_mono hQ.1 hδ_s hκ_s hδ_sub_κ hpδ
    rw [hu_eq] at hcomm
    simp only [hpκ, ↓reduceIte] at hcomm
    rw [hf_fix_ω₁ (natToM M 1) (hω₁_inf.2 _ (natToM_mem_omegaM 1))] at hcomm
    have hpush_κ : pushCond f p ∈ₘ Pκ := by
      have heq := condOf_compM_eq_pushCond (valDec := valDec) hnω hf_sp.1.1.1 (mem_funsM.mp hu_fn) hu_hi hf_fix_ω₁
      rw [hu_eq] at heq
      rw [heq] at hcomm
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hcomm
      exact h1ne0 hcomm
    have hpush_pf := ((hQ.1.2.2.2.2.2 κ hκ_s (pushCond f p)).mp hpush_κ).1
    have hpush_dom : domM (pushCond f p) ⊆ₘ δ :=
      subM_trans (domM_pushCond_sub hpf hf_sp.1.1 hdomNs) hNt_sub_δ
    have h1 := restrictSet_ord_mem_iter hQ.1 hδ_s hκ_s hδ_sub_κ hpush_κ
    rwa [restrictSet_eq_self hpush_pf hpush_dom] at h1
  -- Clause C2: `h_{s,t}`-invariance of `Dδ`!
  have hClauseC2 : ∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
      ∀ γ₁ γ₂ k p : M, γ₁ ∈ₘ (N ⬝ₘ s) → γ₂ ∈ₘ (N ⬝ₘ s) → k ∈ₘ natToM M 3 →
        p ∈ₘ Pδ → domM p ⊆ₘ (N ⬝ₘ s) →
        (opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ Dδ ↔
         opairM (opairM ((h ⬝ₘ opairM s t) ⬝ₘ γ₁) ((h ⬝ₘ opairM s t) ⬝ₘ γ₂))
           (opairM k (pushCond (h ⬝ₘ opairM s t) p)) ∈ₘ Dδ) := by
    intro s t hs ht hcard γ₁ γ₂ k p hγ₁ hγ₂ hk3 hpδ hdomNs
    have hf_sp := hh_props s t hs ht hcard
    set f := h ⬝ₘ opairM s t
    have hNs_sub_δ : (N ⬝ₘ s) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn hs)
    have hNt_sub_δ : (N ⬝ₘ t) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn ht)
    have hNs_sub_κ : (N ⬝ₘ s) ⊆ₘ κ := subM_trans hNs_sub_δ hδ_sub_κ
    have hNt_sub_κ : (N ⬝ₘ t) ⊆ₘ κ := subM_trans hNt_sub_δ hδ_sub_κ
    have hω₁_N0 : ω₁ ⊆ₘ (N ⬝ₘ emptyM M) := (hN_props (emptyM M) (emptyM_mem_subLe2M ω₁)).1
    have hf_fix_ω₁ : ∀ ι : M, ι ∈ₘ ω₁ → (f ⬝ₘ ι) = ι := fun ι hι => hf_sp.2.2.1 ι (hω₁_N0 ι hι)
    have hk_ω₁ : k ∈ₘ ω₁ := hω₁_inf.2 k (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 3) k hk3)
    have hpush_δ : pushCond f p ∈ₘ Pδ := hClauseC1 s t hs ht hcard p hpδ hdomNs
    have hpf := ((hQ.1.2.2.2.2.2 δ hδ_s p).mp hpδ).1
    obtain ⟨hnω, u₀, hu₀_fn, _, hu₀_hi, hu₀_eq⟩ :=
      exists_code_of_finPartFunsM hval_surj hδ_lim.1 hpf hdomNs (hN_props s hs).1
    set n := cardM (domM p)
    obtain ⟨pref, hpref_fn, hpref0, hpref1, hpref2⟩ := hmk3 (N ⬝ₘ s) γ₁ γ₂ k hγ₁ hγ₂ ((hN_props s hs).1 k hk_ω₁)
    obtain ⟨u, hu_fn, hu_pref, hu_tail⟩ :=
      exists_prepend_tuple (natToM_mem_omegaM 3) (doubleM_mem_omegaM hnω) hpref_fn (mem_funsM.mp hu₀_fn)
    have h03 : emptyM M ∈ₘ natToM M 3 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))))
    have h13 : natToM M 1 ∈ₘ natToM M 3 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
    have h23 : natToM M 2 ∈ₘ natToM M 3 := mem_succOrdM.mpr (Or.inl rfl)
    have hu_t0 : (u ⬝ₘ emptyM M) = γ₁ := (hu_pref _ h03).trans hpref0
    have hu_t1 : (u ⬝ₘ natToM M 1) = γ₂ := (hu_pref _ h13).trans hpref1
    have hu_t2 : (u ⬝ₘ natToM M 2) = k := (hu_pref _ h23).trans hpref2
    have htail_u : tailOf (natToM M 3) n u = u₀ := by
      have hfn1 : IsFuncM (tailOf (natToM M 3) n u) (doubleM n) (N ⬝ₘ s) :=
        isFuncM_mkFuncM _ fun i hi => by rw [hu_tail i hi]; exact appM_mem (mem_funsM.mp hu₀_fn) hi
      exact func_extM hfn1 (mem_funsM.mp hu₀_fn) fun i hi =>
        (appM_mkFuncM _ (fun j hj => by rw [hu_tail j hj]; exact appM_mem (mem_funsM.mp hu₀_fn) hj) hi).trans (hu_tail i hi)
    set fu := compM f u (addM (natToM M 3) (doubleM n))
    have hfu_fn : IsFuncM fu (addM (natToM M 3) (doubleM n)) (N ⬝ₘ t) := isFuncM_compM hu_fn hf_sp.1.1.1
    have hfu_t0 : (fu ⬝ₘ emptyM M) = (f ⬝ₘ γ₁) := by
      rw [appM_compM hu_fn hf_sp.1.1.1 (addM_le_right (natToM_mem_omegaM 3) (doubleM_mem_omegaM hnω) _ h03), hu_t0]
    have hfu_t1 : (fu ⬝ₘ natToM M 1) = (f ⬝ₘ γ₂) := by
      rw [appM_compM hu_fn hf_sp.1.1.1 (addM_le_right (natToM_mem_omegaM 3) (doubleM_mem_omegaM hnω) _ h13), hu_t1]
    have hfu_t2 : (fu ⬝ₘ natToM M 2) = k := by
      rw [appM_compM hu_fn hf_sp.1.1.1 (addM_le_right (natToM_mem_omegaM 3) (doubleM_mem_omegaM hnω) _ h23), hu_t2, hf_fix_ω₁ k hk_ω₁]
    have htail_fu : tailOf (natToM M 3) n fu = compM f u₀ (doubleM n) := by
      have hfn_c : IsFuncM (compM f u₀ (doubleM n)) (doubleM n) (N ⬝ₘ t) := isFuncM_compM (mem_funsM.mp hu₀_fn) hf_sp.1.1.1
      have hran : ∀ i : M, i ∈ₘ doubleM n → (fu ⬝ₘ addM (natToM M 3) i) ∈ₘ (N ⬝ₘ t) := fun i hi =>
        appM_mem hfu_fn (addM_lt_addM_left (natToM_mem_omegaM 3) (omegaM_isOrdinal.1 _ (doubleM_mem_omegaM hnω) i hi) (doubleM_mem_omegaM hnω) hi)
      refine func_extM (isFuncM_mkFuncM _ hran) hfn_c fun i hi => ?_
      rw [appM_mkFuncM _ hran hi,
          appM_compM hu_fn hf_sp.1.1.1 (addM_lt_addM_left (natToM_mem_omegaM 3) (omegaM_isOrdinal.1 _ (doubleM_mem_omegaM hnω) i hi) (doubleM_mem_omegaM hnω) hi),
          hu_tail i hi, appM_compM (mem_funsM.mp hu₀_fn) hf_sp.1.1.1 hi]
    obtain ⟨fD, hfD_mem, _, hfD_app⟩ := hSD_spec n hnω
    have hfD_S : opairM (addM (natToM M 3) (doubleM n)) fD ∈ₘ S := by
      dsimp only [S]
      exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hfD_mem)))))))
    have hcomm := hf_sp.2.2.2 _ hfD_S u (by rw [fstM_opairM]; exact mem_funsM.mpr hu_fn)
    rw [fstM_opairM, sndM_opairM] at hcomm
    rw [hfD_app u (mem_funsM.mpr (isFuncM_cod_mono hu_fn hNs_sub_κ)),
        hfD_app fu (mem_funsM.mpr (isFuncM_cod_mono hfu_fn hNt_sub_κ))] at hcomm
    dsimp only [valD] at hcomm
    have hcond_fu := condOf_compM_eq_pushCond (valDec := valDec) hnω hf_sp.1.1.1 (mem_funsM.mp hu₀_fn) hu₀_hi hf_fix_ω₁
    rw [hu₀_eq] at hcond_fu
    rw [hu_t0, hu_t1, hu_t2, htail_u, hu₀_eq, hfu_t0, hfu_t1, hfu_t2, htail_fu, hcond_fu] at hcomm
    have hD_iff : opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ D ↔
        opairM (opairM (f ⬝ₘ γ₁) (f ⬝ₘ γ₂)) (opairM k (pushCond f p)) ∈ₘ D := by
      by_cases h1 : opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ D <;>
        by_cases h2 : opairM (opairM (f ⬝ₘ γ₁) (f ⬝ₘ γ₂)) (opairM k (pushCond f p)) ∈ₘ D
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hcomm
        rw [hf_fix_ω₁ (natToM M 1) (hω₁_inf.2 _ (natToM_mem_omegaM 1))] at hcomm
        exact (h1ne0 hcomm).elim
      · simp only [h1, h2, ↓reduceIte] at hcomm
        rw [hf_fix_ω₁ (emptyM M) (hω₁_inf.2 _ (natToM_mem_omegaM 0))] at hcomm
        exact (h1ne0 hcomm.symm).elim
      · simp [h1, h2]
    dsimp only [Dδ]
    rw [mem_interM, mem_interM]
    exact ⟨fun h' => ⟨hD_iff.mp h'.1, opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hNt_sub_δ _ (appM_mem hf_sp.1.1.1 hγ₁), hNt_sub_δ _ (appM_mem hf_sp.1.1.1 hγ₂)⟩, opairM_mem_prodM.mpr ⟨hk3, hpush_δ⟩⟩⟩,
           fun h' => ⟨hD_iff.mpr h'.1, opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hNs_sub_δ _ hγ₁, hNs_sub_δ _ hγ₂⟩, opairM_mem_prodM.mpr ⟨hk3, hpδ⟩⟩⟩⟩
  -- Clause D: internal `Dδ`-density inside `N_s`!
  have hClauseD : ∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ γ₁ γ₂ p : M, γ₁ ∈ₘ (N ⬝ₘ s) → γ₂ ∈ₘ (N ⬝ₘ s) →
      p ∈ₘ Pδ → domM p ⊆ₘ (N ⬝ₘ s) →
      ∃ q k : M, q ∈ₘ Pδ ∧ domM q ⊆ₘ (N ⬝ₘ s) ∧ pleIter q p ∧ k ∈ₘ natToM M 3 ∧
        opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ Dδ := fun s hs =>
    hWit_in_X (N ⬝ₘ s) (mem_powersetM.mp (appM_mem hN_fn hs)) (hN_props s hs).1 (hN_props s hs).2.2.2
  -- Assemble all conclusions!
  exact ⟨δ, θ, N, h, hδC, hα₀_δ, hδ_lim, hDδ_spec,
    hInd.2.2.1, hInd.2.2.2.1, hInd.2.2.2.2.1, hN_fn,
    fun s hs => ⟨(hN_props s hs).1, (hN_props s hs).2.1, (hN_props s hs).2.2.1⟩,
    hInd.2.2.2.2.2.2.2.1,
    fun s t hs ht hcard => ⟨(hh_props s t hs ht hcard).1, (hh_props s t hs ht hcard).2.1, (hh_props s t hs ht hcard).2.2.1⟩,
    hInd.2.2.2.2.2.2.2.2.2.1, hInd.2.2.2.2.2.2.2.2.2.2.1, hInd.2.2.2.2.2.2.2.2.2.2.2.1,
    fun ξ hξ => ⟨(hInd.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ hξ).1, (hInd.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ hξ).2.2.1, (hInd.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ hξ).2.2.2⟩,
    fun ξ ζ hξ hζ hlt => ⟨(hInd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ ζ hξ hζ hlt).1, (hInd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ ζ hξ hζ hlt).2.2.1, (hInd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ ζ hξ hζ hlt).2.2.2⟩,
    hInd.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hClauseA, hClauseB, hClauseC1, hClauseC2, hClauseD⟩

end Shelah88

end Erdos474
