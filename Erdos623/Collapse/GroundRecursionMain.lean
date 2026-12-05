/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.GroundRecursionStage

/-!
# Koepke §4 Backward Step, Stage Step, and Full Ground-Model `ω`-Recursion

This module proves the three main ground-model theorems inside `M ⊨ ZFC` (with normal
ultrafilter `U` on measurable `κ`):

1. **`koepke_backward_step`**: `BackInv (succOrdM k) → BackInv k` via `λ_k`-closure of
   `Col(λ_k, <γ_k)` and two applications of `rowbottom_levyCond_regressive`.
2. **`koepke_stage_step`**: one full stage `m ∈ₘ ωₘ` via `decideAllSubsets`, `omegaM_down_ind`,
   and `rowbottom_fin_hom`.
3. **`koepke_ground_recursion`**: `omega_rec` over `m ∈ₘ ωₘ`, `κ`-complete intersection
   `A_inf ∈ₘ U`, and `ω₁`-closed coordinatewise unions `u_star`, `r_star`, `b_star`, `tt_seq`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Definability Substitution Combinators -/

omit hM in
lemma def_let1 {k : ℕ} {f : M → M} (hf : DefFn1 M f) (i : Fin k)
    {P : (Fin (k + 1) → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => P (Fin.snoc xs (f (xs i)))) :=
  (Definable.ex ((Definable.reindex (g := ![i.castSucc, Fin.last k]) hf).and hP)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨y, hy, hPy⟩
      have h1 : f (xs i) = y := by simpa using hy
      rwa [h1]
    · intro h
      refine ⟨f (xs i), ?_, h⟩
      simp

omit hM in
lemma def_let2 {k : ℕ} {f : M → M → M} (hf : DefFn2 M f) (i j : Fin k)
    {P : (Fin (k + 1) → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => P (Fin.snoc xs (f (xs i) (xs j)))) :=
  (Definable.ex ((Definable.reindex (g := ![i.castSucc, j.castSucc, Fin.last k]) hf).and hP)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨y, hy, hPy⟩
      have h1 : f (xs i) (xs j) = y := by simpa using hy
      rwa [h1]
    · intro h
      refine ⟨f (xs i) (xs j), ?_, h⟩
      simp

omit hM in
lemma def_letC {k : ℕ} (c : M)
    {P : (Fin (k + 1) → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => P (Fin.snoc xs c)) :=
  (Definable.ex ((Definable.reindex (g := ![Fin.last k]) (Def1.eq_const c)).and hP)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨y, hy, hPy⟩
      have h1 : y = c := by simpa using hy
      rwa [← h1]
    · intro h
      refine ⟨c, ?_, h⟩
      simp

/-! ### 1. Extracting `(x_pre, w_up)` and Pointwise Function Update -/

/-- Extract the compressed upper tuple `w_up` of length `addM k (doubleM rem)` from a full
`2(m+1)`-tuple `z`: `j ∈ₘ k ↦ gProj m z ⬝ₘ j`, and `addM k r ↦ z ⬝ₘ addM (doubleM k) r`. -/
noncomputable def extractWup (k rem z : M) : M :=
  imageM k (defFn1_comp_pair Def2.eq
    (DefFn1.comp (DefFn1.comp defFn1_doubleM defFn1_succOrdM) (DefFn2.fix_left defFn2_appM z))
    defFn2_opairM) ∪ₘ
  imageM (doubleM rem) (defFn1_comp_pair (DefFn2.fix_left defFn2_addM k)
    (DefFn1.comp (DefFn2.fix_left defFn2_addM (doubleM k)) (DefFn2.fix_left defFn2_appM z))
    defFn2_opairM)

lemma extractWup_spec {k rem m A z : M} (hk : k ∈ₘ omegaM M) (hrem : rem ∈ₘ omegaM M)
    (hsum : addM k rem = succOrdM m) (hz : z ∈ₘ incTuplesM (doubleM (succOrdM m)) A) :
    extractWup k rem z ∈ₘ incTuplesM (addM k (doubleM rem)) A ∧
    (∀ j : M, j ∈ₘ k → (extractWup k rem z ⬝ₘ j) = (z ⬝ₘ succOrdM (doubleM j))) ∧
    (∀ r : M, r ∈ₘ doubleM rem → (extractWup k rem z ⬝ₘ addM k r) = (z ⬝ₘ addM (doubleM k) r)) := by
  have h2m : doubleM (succOrdM m) = addM (doubleM k) (doubleM rem) := by
    rw [← hsum, addM_doubleM_add hk hrem]
  have h2k_om := doubleM_mem_omegaM hk
  have h2rem_om := doubleM_mem_omegaM hrem
  have hzf := (mem_incTuplesM.mp hz).1
  have hfn : IsFuncM (extractWup k rem z) (addM k (doubleM rem)) A := by
    refine ⟨fun p hp => ?_, fun i hi => ?_⟩
    · dsimp only [extractWup] at hp
      rcases mem_unionM.mp hp with h1 | h2
      · rcases (mem_imageM _).mp h1 with ⟨j, hjk, rfl⟩
        have hjo := omegaM_isOrdinal.1 k hk j hjk
        have hlt : succOrdM (doubleM j) ∈ₘ doubleM (succOrdM m) := by
          rw [h2m]; exact (addM_le_right h2k_om h2rem_om) _ (succ_doubleM_lt_doubleM_of_lt hjo hk hjk)
        exact mem_prodM.mpr ⟨j, (addM_le_right hk h2rem_om) j hjk, z ⬝ₘ succOrdM (doubleM j), appM_mem hzf hlt, rfl⟩
      · rcases (mem_imageM _).mp h2 with ⟨r, hr, rfl⟩
        have hro := omegaM_isOrdinal.1 _ h2rem_om r hr
        exact mem_prodM.mpr ⟨addM k r, addM_lt_addM_left hk hro h2rem_om hr, z ⬝ₘ addM (doubleM k) r,
          appM_mem hzf (h2m.symm ▸ addM_lt_addM_left h2k_om hro h2rem_om hr), rfl⟩
    · have hi_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hk h2rem_om) i hi
      by_cases hik : i ∈ₘ k
      · have hio := omegaM_isOrdinal.1 k hk i hik
        have hlt : succOrdM (doubleM i) ∈ₘ doubleM (succOrdM m) := by
          rw [h2m]; exact (addM_le_right h2k_om h2rem_om) _ (succ_doubleM_lt_doubleM_of_lt hio hk hik)
        refine ⟨z ⬝ₘ succOrdM (doubleM i), appM_mem hzf hlt,
          mem_unionM.mpr (Or.inl ((mem_imageM _).mpr ⟨i, hik, rfl⟩)), fun y' hy' => ?_⟩
        rcases mem_unionM.mp hy' with h1 | h2
        · rcases (mem_imageM _).mp h1 with ⟨j, _, heq⟩
          obtain ⟨hji, hv⟩ := opairM_inj heq
          exact hv ▸ hji ▸ rfl
        · rcases (mem_imageM _).mp h2 with ⟨r, hr, heq⟩
          have hge := addM_le_right hk (omegaM_isOrdinal.1 _ h2rem_om r hr) i hik
          exact (mem_irreflM _ ((opairM_inj heq).1.symm ▸ hge)).elim
      · have hk_le : k ⊆ₘ i := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hk) (isOrdinalM_mem omegaM_isOrdinal hi_om) with h | h | h
          · exact (isOrdinalM_mem omegaM_isOrdinal hi_om).1 _ h
          · rw [h]; exact subM_refl _
          · exact (hik h).elim
        obtain ⟨r, hro, rfl⟩ := exists_addM_eq hk hi_om hk_le
        have hr_lt : r ∈ₘ doubleM rem := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hro) (isOrdinalM_mem omegaM_isOrdinal h2rem_om) with h | h | h
          · exact h
          · exact (mem_irreflM _ (h ▸ hi)).elim
          · exact (mem_asymmM hi (addM_lt_addM_left hk h2rem_om hro h)).elim
        refine ⟨z ⬝ₘ addM (doubleM k) r, appM_mem hzf (h2m.symm ▸ addM_lt_addM_left h2k_om hro h2rem_om hr_lt),
          mem_unionM.mpr (Or.inr ((mem_imageM _).mpr ⟨r, hr_lt, rfl⟩)), fun y' hy' => ?_⟩
        rcases mem_unionM.mp hy' with h1 | h2
        · rcases (mem_imageM _).mp h1 with ⟨j, hjk, heq⟩
          exact (hik ((opairM_inj heq).1 ▸ hjk)).elim
        · rcases (mem_imageM _).mp h2 with ⟨r', hr', heq⟩
          obtain ⟨ha, hv⟩ := opairM_inj heq
          have hrr' := addM_cancel_left hk (omegaM_isOrdinal.1 _ h2rem_om r' hr') hro ha
          exact hv ▸ hrr' ▸ rfl
  have happ1 : ∀ j : M, j ∈ₘ k → (extractWup k rem z ⬝ₘ j) = (z ⬝ₘ succOrdM (doubleM j)) := fun j hj =>
    appM_eq_of_mem hfn (mem_unionM.mpr (Or.inl ((mem_imageM _).mpr ⟨j, hj, rfl⟩)))
  have happ2 : ∀ r : M, r ∈ₘ doubleM rem → (extractWup k rem z ⬝ₘ addM k r) = (z ⬝ₘ addM (doubleM k) r) := fun r hr =>
    appM_eq_of_mem hfn (mem_unionM.mpr (Or.inr ((mem_imageM _).mpr ⟨r, hr, rfl⟩)))
  refine ⟨mem_incTuplesM.mpr ⟨hfn, fun i₁ i₂ hi₁ hi₂ hlt => ?_⟩, happ1, happ2⟩
  have hi₁_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hk h2rem_om) i₁ hi₁
  have hi₂_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hk h2rem_om) i₂ hi₂
  by_cases h2k : i₂ ∈ₘ k
  · have h1k : i₁ ∈ₘ k := (isOrdinalM_mem omegaM_isOrdinal hk).1 i₂ h2k i₁ hlt
    rw [happ1 i₁ h1k, happ1 i₂ h2k]
    have h1 := succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk i₁ h1k) (omegaM_isOrdinal.1 k hk i₂ h2k) hlt
    exact (mem_incTuplesM.mp hz).2 _ _
      (h2m.symm ▸ (addM_le_right h2k_om h2rem_om) _ (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk i₁ h1k) hk h1k))
      (h2m.symm ▸ (addM_le_right h2k_om h2rem_om) _ (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk i₂ h2k) hk h2k))
      (mem_succOrdM.mpr (Or.inr h1))
  · have hk_le2 : k ⊆ₘ i₂ := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hk) (isOrdinalM_mem omegaM_isOrdinal hi₂_om) with h | h | h
      · exact (isOrdinalM_mem omegaM_isOrdinal hi₂_om).1 _ h
      · rw [h]; exact subM_refl _
      · exact (h2k h).elim
    obtain ⟨r₂, hr₂o, rfl⟩ := exists_addM_eq hk hi₂_om hk_le2
    have hr₂_lt : r₂ ∈ₘ doubleM rem := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hr₂o) (isOrdinalM_mem omegaM_isOrdinal h2rem_om) with h | h | h
      · exact h
      · exact (mem_irreflM _ (h ▸ hi₂)).elim
      · exact (mem_asymmM hi₂ (addM_lt_addM_left hk h2rem_om hr₂o h)).elim
    rw [happ2 r₂ hr₂_lt]
    by_cases h1k : i₁ ∈ₘ k
    · rw [happ1 i₁ h1k]
      have h1lt : succOrdM (doubleM i₁) ∈ₘ doubleM k := succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk i₁ h1k) hk h1k
      exact (mem_incTuplesM.mp hz).2 _ _
        (h2m.symm ▸ (addM_le_right h2k_om h2rem_om) _ h1lt)
        (h2m.symm ▸ addM_lt_addM_left h2k_om hr₂o h2rem_om hr₂_lt)
        ((addM_le_right h2k_om hr₂o) _ h1lt)
    · have hk_le1 : k ⊆ₘ i₁ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hk) (isOrdinalM_mem omegaM_isOrdinal hi₁_om) with h | h | h
        · exact (isOrdinalM_mem omegaM_isOrdinal hi₁_om).1 _ h
        · rw [h]; exact subM_refl _
        · exact (h1k h).elim
      obtain ⟨r₁, hr₁o, rfl⟩ := exists_addM_eq hk hi₁_om hk_le1
      have hr₁₂ : r₁ ∈ₘ r₂ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hr₁o) (isOrdinalM_mem omegaM_isOrdinal hr₂o) with h | rfl | h
        · exact h
        · exact (mem_irreflM _ hlt).elim
        · exact (mem_asymmM hlt (addM_lt_addM_left hk hr₂o hr₁o h)).elim
      have hr₁_lt : r₁ ∈ₘ doubleM rem := (isOrdinalM_mem omegaM_isOrdinal h2rem_om).1 r₂ hr₂_lt r₁ hr₁₂
      rw [happ2 r₁ hr₁_lt]
      exact (mem_incTuplesM.mp hz).2 _ _
        (h2m.symm ▸ addM_lt_addM_left h2k_om hr₁o h2rem_om hr₁_lt)
        (h2m.symm ▸ addM_lt_addM_left h2k_om hr₂o h2rem_om hr₂_lt)
        (addM_lt_addM_left h2k_om hr₁o hr₂o hr₁₂)

lemma reassembleZ_extractWup {k rem m A z : M} (hk : k ∈ₘ omegaM M) (hrem : rem ∈ₘ omegaM M)
    (hm : m ∈ₘ omegaM M) (hsum : addM k rem = succOrdM m)
    (hA_ord : ∀ α : M, α ∈ₘ A → IsOrdinalM α) (hz : z ∈ₘ incTuplesM (doubleM (succOrdM m)) A) :
    reassembleZ k rem (restrictM (xProj m z) k) (extractWup k rem z) = z := by
  have hk_sub : k ⊆ₘ succOrdM m := hsum ▸ addM_le_right hk hrem
  have hx := xProj_inc hm hz
  have hw := extractWup_spec hk hrem hsum hz
  have h2m : doubleM (succOrdM m) = addM (doubleM k) (doubleM rem) := by rw [← hsum, addM_doubleM_add hk hrem]
  have h2k_om := doubleM_mem_omegaM hk
  have h2rem_om := doubleM_mem_omegaM hrem
  have hinter : ∀ j : M, j ∈ₘ k →
      (restrictM (xProj m z) k ⬝ₘ j) ∈ₘ (extractWup k rem z ⬝ₘ j) ∧
      ∀ j' : M, j' ∈ₘ j → (extractWup k rem z ⬝ₘ j') ∈ₘ (restrictM (xProj m z) k ⬝ₘ j) := fun j hj => by
    rw [appM_restrict (mem_incTuplesM.mp hx.1).1 hk_sub hj, hx.2 j (hk_sub j hj), hw.2.1 j hj]
    have hjo := omegaM_isOrdinal.1 k hk j hj
    refine ⟨(mem_incTuplesM.mp hz).2 _ _
        (doubleM_lt_doubleM_of_lt hjo (mem_omegaM_succ hm) (hk_sub j hj))
        (succ_doubleM_lt_doubleM_of_lt hjo (mem_omegaM_succ hm) (hk_sub j hj))
        (mem_succOrdM.mpr (Or.inl rfl)), fun j' hj' => ?_⟩
    have hj'k : j' ∈ₘ k := (isOrdinalM_mem omegaM_isOrdinal hk).1 j hj j' hj'
    rw [hw.2.1 j' hj'k]
    exact (mem_incTuplesM.mp hz).2 _ _
      (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j' hj'k) (mem_omegaM_succ hm) (hk_sub j' hj'k))
      (doubleM_lt_doubleM_of_lt hjo (mem_omegaM_succ hm) (hk_sub j hj))
      (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j' hj'k) hjo hj')
  have hreas := reassembleZ_spec hk hrem hsum hA_ord (isFuncM_restrict (mem_incTuplesM.mp hx.1).1 hk_sub) hw.1 hinter
  refine func_extM (mem_incTuplesM.mp hreas.1).1 (mem_incTuplesM.mp hz).1 fun i hi => ?_
  have hi_om := omegaM_isOrdinal.1 _ (doubleM_mem_omegaM (mem_omegaM_succ hm)) i hi
  by_cases hilt : i ∈ₘ doubleM k
  · rcases mem_doubleM_cases hk hilt with ⟨j, hjk, rfl | rfl⟩
    · rw [hreas.2.1 j hjk, appM_restrict (mem_incTuplesM.mp hx.1).1 hk_sub hjk, hx.2 j (hk_sub j hjk)]
    · rw [hreas.2.2.1 j hjk, hw.2.1 j hjk]
  · have h2k_le : doubleM k ⊆ₘ i := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h2k_om) (isOrdinalM_mem omegaM_isOrdinal hi_om) with h | h | h
      · exact (isOrdinalM_mem omegaM_isOrdinal hi_om).1 _ h
      · rw [h]; exact subM_refl _
      · exact (hilt h).elim
    obtain ⟨r, hro, rfl⟩ := exists_addM_eq h2k_om hi_om h2k_le
    have hr_lt : r ∈ₘ doubleM rem := by
      rw [h2m] at hi
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hro) (isOrdinalM_mem omegaM_isOrdinal h2rem_om) with h | h | h
      · exact h
      · exact (mem_irreflM _ (h ▸ hi)).elim
      · exact (mem_asymmM hi (addM_lt_addM_left h2k_om h2rem_om hro h)).elim
    rw [hreas.2.2.2 r hr_lt, hw.2.2 r hr_lt]

/-- Pointwise update of a set-function `f` at a single key `k` to value `val`
(works for any `f`, replacing any existing pair `(k, _)` with `(k, val)`). -/
noncomputable def updateFnM (k val f : M) : M :=
  insertM (opairM k val) (f \ₘ (singM k ×ₘ ranM f))

lemma appM_updateFnM_eq (k val f : M) : (updateFnM k val f ⬝ₘ k) = val := by
  have hmem : opairM k val ∈ₘ updateFnM k val f := mem_insertM.mpr (Or.inl rfl)
  have huniq : ∀ y : M, opairM k y ∈ₘ updateFnM k val f → y = val := fun y hy => by
    rcases mem_insertM.mp hy with heq | hdiff
    · exact (opairM_inj heq).2
    · exfalso
      obtain ⟨hf, hnot⟩ := mem_sdiffM.mp hdiff
      exact hnot (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, mem_ranM.mpr ⟨k, hf⟩⟩)
  exact appM_eq_of_unique hmem huniq

lemma appM_updateFnM_ne {k val f j : M} (hne : j ≠ k) :
    (updateFnM k val f ⬝ₘ j) = (f ⬝ₘ j) := by
  classical
  have hpred : (fun y : M => opairM j y ∈ₘ updateFnM k val f) = (fun y : M => opairM j y ∈ₘ f) := by
    funext y; apply propext
    constructor
    · intro hy
      rcases mem_insertM.mp hy with heq | hdiff
      · exact (hne (opairM_inj heq).1).elim
      · exact (mem_sdiffM.mp hdiff).1
    · intro hy
      exact mem_insertM.mpr (Or.inr (mem_sdiffM.mpr ⟨hy, fun hbad =>
        hne (mem_singM.mp (opairM_mem_prodM.mp hbad).1)⟩))
  exact congrArg (fun P : M → Prop => if h : ∃ b : M, P b ∧ ∀ b' : M, P b' → b' = b then Classical.choose h else emptyM M) hpred

/-- Clean `appM_updateFnM_ne` for functions `IsFuncM f D Y` (no uniqueness ambiguity). -/
lemma updateFnM_isFuncM {D Y k val f : M} (hf : IsFuncM f D Y) (hk : k ∈ₘ D) (hval : val ∈ₘ Y) :
    IsFuncM (updateFnM k val f) D Y := by
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · rcases mem_insertM.mp hp with rfl | hdiff
    · exact opairM_mem_prodM.mpr ⟨hk, hval⟩
    · exact hf.1 p (mem_sdiffM.mp hdiff).1
  · by_cases hjk : j = k
    · subst hjk
      refine ⟨val, hval, mem_insertM.mpr (Or.inl rfl), fun y' hy' => ?_⟩
      rcases mem_insertM.mp hy' with heq | hdiff
      · exact (opairM_inj heq).2
      · exact ((mem_sdiffM.mp hdiff).2 (opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
          mem_ranM.mpr ⟨j, (mem_sdiffM.mp hdiff).1⟩⟩)).elim
    · obtain ⟨y, hyY, hyf, hyu⟩ := hf.2 j hj
      refine ⟨y, hyY, mem_insertM.mpr (Or.inr (mem_sdiffM.mpr ⟨hyf, fun hbad =>
          hjk (mem_singM.mp (opairM_mem_prodM.mp hbad).1)⟩)), fun y' hy' => ?_⟩
      rcases mem_insertM.mp hy' with heq | hdiff
      · exact (hjk (opairM_inj heq).1).elim
      · exact hyu y' (mem_sdiffM.mp hdiff).1

/-- Definability of `reassembleZ k rem : M → M → M`. -/
lemma defFn2_reassembleZ (k rem : M) : DefFn2 M (reassembleZ k rem) := by
  have h1 : DefFn1 M (fun x_pre =>
      imageM k (defFn1_comp_pair defFn1_doubleM (DefFn2.fix_left defFn2_appM x_pre) defFn2_opairM)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ k ∧ opairM (doubleM (xs 3)) (xs 0 ⬝ₘ xs 3) = xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const k))).and
        ((def_let1 defFn1_doubleM 3
          (def_let2 defFn2_appM 0 3
            (Definable.reindex (g := ![4, 5, 2]) defFn2_opairM))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun x_pre S p =>
        p ∈ₘ S ↔ ∃ j : M, j ∈ₘ k ∧ opairM (doubleM j) (x_pre ⬝ₘ j) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun x_pre S => by
      constructor
      · intro h; apply extM; intro p; rw [mem_imageM]; exact (h p).symm
      · intro heq p; rw [← heq, mem_imageM]
  have h2 : DefFn1 M (fun w_up =>
      imageM k (defFn1_comp_pair (DefFn1.comp defFn1_doubleM defFn1_succOrdM)
        (DefFn2.fix_left defFn2_appM w_up) defFn2_opairM)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ k ∧ opairM (succOrdM (doubleM (xs 3))) (xs 0 ⬝ₘ xs 3) = xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const k))).and
        ((def_let1 (DefFn1.comp defFn1_doubleM defFn1_succOrdM) 3
          (def_let2 defFn2_appM 0 3
            (Definable.reindex (g := ![4, 5, 2]) defFn2_opairM))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun w_up S p =>
        p ∈ₘ S ↔ ∃ j : M, j ∈ₘ k ∧ opairM (succOrdM (doubleM j)) (w_up ⬝ₘ j) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun w_up S => by
      constructor
      · intro h; apply extM; intro p; rw [mem_imageM]; exact (h p).symm
      · intro heq p; rw [← heq, mem_imageM]
  have h3 : DefFn1 M (fun w_up =>
      imageM (doubleM rem) (defFn1_comp_pair (DefFn2.fix_left defFn2_addM (doubleM k))
        (DefFn1.comp (DefFn2.fix_left defFn2_addM k) (DefFn2.fix_left defFn2_appM w_up)) defFn2_opairM)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ doubleM rem ∧ opairM (addM (doubleM k) (xs 3)) (xs 0 ⬝ₘ addM k (xs 3)) = xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const (doubleM rem)))).and
        ((def_let1 (DefFn2.fix_left defFn2_addM (doubleM k)) 3
          (def_let1 (DefFn2.fix_left defFn2_addM k) 3
            (def_let2 defFn2_appM 0 5
              (Definable.reindex (g := ![4, 6, 2]) defFn2_opairM)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h3' : Def3 M (fun w_up S p =>
        p ∈ₘ S ↔ ∃ r : M, r ∈ₘ doubleM rem ∧ opairM (addM (doubleM k) r) (w_up ⬝ₘ addM k r) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3').iff_of_equiv fun w_up S => by
      constructor
      · intro h; apply extM; intro p; rw [mem_imageM]; exact (h p).symm
      · intro heq p; rw [← heq, mem_imageM]
  have h23 : DefFn1 M (fun w_up =>
      imageM k (defFn1_comp_pair (DefFn1.comp defFn1_doubleM defFn1_succOrdM)
        (DefFn2.fix_left defFn2_appM w_up) defFn2_opairM) ∪ₘ
      imageM (doubleM rem) (defFn1_comp_pair (DefFn2.fix_left defFn2_addM (doubleM k))
        (DefFn1.comp (DefFn2.fix_left defFn2_addM k) (DefFn2.fix_left defFn2_appM w_up)) defFn2_opairM)) :=
    defFn1_comp_pair h2 h3 defFn2_unionM
  have hcomb : DefFn2 M (fun x_pre w_up =>
      imageM k (defFn1_comp_pair defFn1_doubleM (DefFn2.fix_left defFn2_appM x_pre) defFn2_opairM) ∪ₘ
      (imageM k (defFn1_comp_pair (DefFn1.comp defFn1_doubleM defFn1_succOrdM)
        (DefFn2.fix_left defFn2_appM w_up) defFn2_opairM) ∪ₘ
       imageM (doubleM rem) (defFn1_comp_pair (DefFn2.fix_left defFn2_addM (doubleM k))
        (DefFn1.comp (DefFn2.fix_left defFn2_addM k) (DefFn2.fix_left defFn2_appM w_up)) defFn2_opairM))) :=
    (def_let1 h1 0
      (def_let1 h23 1
        (Definable.reindex (g := ![3, 4, 2]) defFn2_unionM))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  exact hcomb.iff_of_equiv fun x_pre w_up out => by
    dsimp only [reassembleZ]
    have hassoc : ∀ a b c : M, a ∪ₘ (b ∪ₘ c) = (a ∪ₘ b) ∪ₘ c := fun a b c => extM fun p => by
      simp [mem_unionM, or_assoc]
    rw [hassoc]

/-- Definability of `fun v_low z => glueTail k m v_low b_tail z`. -/
lemma defFn2_glueTail (k m b_tail : M) :
    DefFn2 M (fun v_low z => glueTail k m v_low b_tail z) := by
  have hval : Definable M (fun xs : Fin 5 → M =>
      xs 4 ∈ₘ succOrdM m ∧
        ((xs 4 ∈ₘ k ∧ opairM (xs 4) (xs 0 ⬝ₘ xs 4) = xs 3) ∨
         (¬ (xs 4 ∈ₘ k) ∧
           opairM (xs 4) ((b_tail ⬝ₘ xs 4) ⬝ₘ snocSeqM (xs 4) (restrictM (gProj m (xs 1)) (xs 4)) (xProj m (xs 1) ⬝ₘ xs 4)) = xs 3))) := by
    have hleft : Definable M (fun xs : Fin 5 → M =>
        xs 4 ∈ₘ k ∧ opairM (xs 4) (xs 0 ⬝ₘ xs 4) = xs 3) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const k))).and
        ((def_let2 defFn2_appM 0 4
          (Definable.reindex (g := ![4, 5, 3]) defFn2_opairM)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have hright : Definable M (fun xs : Fin 5 → M =>
        ¬ (xs 4 ∈ₘ k) ∧
          opairM (xs 4) ((b_tail ⬝ₘ xs 4) ⬝ₘ snocSeqM (xs 4) (restrictM (gProj m (xs 1)) (xs 4)) (xProj m (xs 1) ⬝ₘ xs 4)) = xs 3) := by
      have hbody : Definable M (fun xs : Fin 5 → M =>
          opairM (xs 4) ((b_tail ⬝ₘ xs 4) ⬝ₘ insertM (opairM (xs 4) (xProj m (xs 1) ⬝ₘ xs 4))
            (restrictM (gProj m (xs 1)) (xs 4))) = xs 3) :=
        (def_let1 (defFn1_gProj m) 1
          (def_let2 defFn2_restrictM 5 4
            (def_let1 (defFn1_xProj m) 1
              (def_let2 defFn2_appM 7 4
                (def_let2 defFn2_opairM 4 8
                  (def_let2 defFn2_insertM 9 6
                    (def_let1 (DefFn2.fix_left defFn2_appM b_tail) 4
                      (def_let2 defFn2_appM 11 10
                        (Definable.reindex (g := ![4, 12, 3]) defFn2_opairM))))))))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const k))).not).and
        (hbody.iff_of_equiv fun xs => by simp [snocSeqM])
    exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const (succOrdM m)))).and
      (hleft.or hright)
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 ↔ ∃ j : M, j ∈ₘ succOrdM m ∧
        ((j ∈ₘ k ∧ opairM j (xs 0 ⬝ₘ j) = xs 3) ∨
         (¬ (j ∈ₘ k) ∧
           opairM j ((b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m (xs 1)) j) (xProj m (xs 1) ⬝ₘ j)) = xs 3))) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
      ((Definable.ex hval).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  have hall : Def3 M (fun v_low z out =>
      ∀ p : M, p ∈ₘ out ↔ ∃ j : M, j ∈ₘ succOrdM m ∧
        ((j ∈ₘ k ∧ opairM j (v_low ⬝ₘ j) = p) ∨
         (¬ (j ∈ₘ k) ∧
           opairM j ((b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) = p))) :=
    (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact hall.iff_of_equiv fun v_low z out => by
    constructor
    · intro h; apply extM; intro p; dsimp only [glueTail]; rw [mem_mkFuncM]
      refine Iff.trans ?_ (h p).symm
      refine exists_congr fun j => and_congr_right fun _ => ?_
      split_ifs with hj
      · exact ⟨fun e => Or.inl ⟨hj, e⟩, fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn hj).elim)⟩
      · exact ⟨fun e => Or.inr ⟨hj, e⟩, fun h' => h'.elim (fun ⟨hp, _⟩ => (hj hp).elim) And.right⟩
    · intro heq p; rw [← heq]; dsimp only [glueTail]; rw [mem_mkFuncM]
      refine exists_congr fun j => and_congr_right fun _ => ?_
      split_ifs with hj
      · exact ⟨fun e => Or.inl ⟨hj, e⟩, fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn hj).elim)⟩
      · exact ⟨fun e => Or.inr ⟨hj, e⟩, fun h' => h'.elim (fun ⟨hp, _⟩ => (hj hp).elim) And.right⟩

/-! ### 2. Generic `κ`-Closed Transfinite Absorption Lemma -/

/-- Generic `lam`-closed transfinite absorption in a `⊆ₘ`-ordered forcing poset `ℚ`:
given `μ ∈ₘ lam`, `v0 ∈ₘ ℚ.P`, and a `Def3` step relation `Step idx v q` which is serial on
`idx ∈ₘ μ`, `v ∈ₘ ℚ.P` with `v0 ⊆ₘ v`, produces a condition `vStar ∈ₘ ℚ.P` with `v0 ⊆ₘ vStar`
and a chain `f : succOrdM μ → ℚ.P` whose final value `vStar = f ⬝ₘ μ` satisfies
`∀ idx ∈ₘ μ, ∃ v ∈ₘ ℚ.P, v ⊆ₘ f ⬝ₘ succOrdM idx ∧ f ⬝ₘ succOrdM idx ⊆ₘ vStar ∧ Step idx v (f ⬝ₘ succOrdM idx)`. -/
private lemma closed_transfinite_absorb {ℚ : ForcingPoset M} {lam μ v0 : M}
    (hℚ_cl : IsKappaClosedM ℚ lam)
    (hℚ_le : ∀ q p : M, q ∈ₘ ℚ.P → p ∈ₘ ℚ.P → (ple ℚ q p ↔ p ⊆ₘ q))
    (hμ_ord : IsOrdinalM μ) (hμ_lt : μ ∈ₘ lam)
    (hv0 : v0 ∈ₘ ℚ.P)
    {Step : M → M → M → Prop} (hStep_def : Def3 M Step)
    (hStep_ex : ∀ idx v : M, idx ∈ₘ μ → v ∈ₘ ℚ.P → v0 ⊆ₘ v →
      ∃ q : M, q ∈ₘ ℚ.P ∧ v ⊆ₘ q ∧ Step idx v q) :
    ∃ vStar : M, vStar ∈ₘ ℚ.P ∧ v0 ⊆ₘ vStar ∧
      ∀ idx : M, idx ∈ₘ μ → ∃ v q : M, v ∈ₘ ℚ.P ∧ q ∈ₘ ℚ.P ∧
        v0 ⊆ₘ v ∧ v ⊆ₘ q ∧ q ⊆ₘ vStar ∧ Step idx v q := by
  classical
  let fam := powersetM ℚ.P \ₘ singM (emptyM M)
  have hfam_ne : ∀ B : M, B ∈ₘ fam → ∃ q : M, q ∈ₘ B := fun B hB => by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hB).2 (mem_singM.mpr (eq_emptyM_iff.mpr hno))
  obtain ⟨ch, _, hch_mem⟩ := choiceM hfam_ne
  -- Definable step function `G : M → M` on bounded-domain approximations `g` with domain `α = domM g`:
  let SuccSet : M → M := fun g =>
    sepM ℚ.P (def1_of_def3_01 (predOrdM (domM g)) (g ⬝ₘ predOrdM (domM g))
      ((Def3.of_def2_12 def2_subM).and hStep_def))
  let LimSet : M → M := fun g =>
    sepM ℚ.P (by
      have h2 : Def2 M (fun q β => β ∈ₘ domM g → (g ⬝ₘ β) ⊆ₘ q) :=
        (Def2.of_def1_right (Def1.mem_const (domM g))).imp
          ((def_let1 (DefFn2.fix_left defFn2_appM g) 1
            (Definable.reindex (g := ![2, 0]) def2_subM)).iff_of_equiv fun xs => by simp [Fin.snoc])
      exact Def1.all_of_def2 h2)
  let G : M → M := fun g =>
    if domM g = emptyM M then v0
    else if ∃ β : M, IsOrdinalM β ∧ domM g = succOrdM β then ch ⬝ₘ SuccSet g
    else ch ⬝ₘ LimSet g
  have hSuccSet_def : DefFn1 M SuccSet := by
    have h3 : Def3 M (fun g S q =>
        q ∈ₘ S ↔ q ∈ₘ ℚ.P ∧ (g ⬝ₘ predOrdM (domM g)) ⊆ₘ q ∧ Step (predOrdM (domM g)) (g ⬝ₘ predOrdM (domM g)) q) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((def_let1 defFn1_domM 0
          (def_let1 defFn1_predOrdM 3
            (def_let2 defFn2_appM 0 4
              ((Definable.reindex (g := ![2]) (Def1.mem_const ℚ.P)).and
                ((Definable.reindex (g := ![5, 2]) def2_subM).and
                  (Definable.reindex (g := ![4, 5, 2]) hStep_def)))))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun g S => by
      constructor
      · intro h; apply extM; intro q; dsimp only [SuccSet]; rw [mem_sepM]; exact (h q).symm
      · intro heq q; rw [← heq]; dsimp only [SuccSet]; exact mem_sepM _
  have hLimSet_def : DefFn1 M LimSet := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ domM (xs 0) → (xs 0 ⬝ₘ xs 3) ⊆ₘ xs 2) :=
      (def_let1 defFn1_domM 0
        (Definable.reindex (g := ![3, 4]) Def2.mem)).iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) |>.imp
        ((def_let2 defFn2_appM 0 3
          (Definable.reindex (g := ![4, 2]) def2_subM)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun g S q =>
        q ∈ₘ S ↔ q ∈ₘ ℚ.P ∧ ∀ β : M, β ∈ₘ domM g → (g ⬝ₘ β) ⊆ₘ q) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Def3.of_def1_2 (Def1.mem_const ℚ.P)).and
          ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun g S => by
      constructor
      · intro h; apply extM; intro q; dsimp only [LimSet]; rw [mem_sepM]; exact (h q).symm
      · intro heq q; rw [← heq]; dsimp only [LimSet]; exact mem_sepM _
  have hG_def : DefFn1 M G := by
    have hc1 : Def1 M (fun g => domM g = emptyM M) :=
      Def1.comp_fn defFn1_domM (Def1.eq_const (emptyM M))
    have hc2 : Def1 M (fun g => ∃ β : M, IsOrdinalM β ∧ domM g = succOrdM β) := by
      have h2 : Def2 M (fun g β => IsOrdinalM β ∧ domM g = succOrdM β) :=
        (Def2.of_def1_right def1_isOrdinalM).and
          ((def_let1 defFn1_domM 0
            (def_let1 defFn1_succOrdM 1
              (Definable.reindex (g := ![2, 3]) Def2.eq))).iff_of_equiv fun xs => by simp [Fin.snoc])
      exact Def1.ex_of_def2 h2
    have hb1 : Def2 M (fun g y => domM g = emptyM M ∧ v0 = y) :=
      (Def2.of_def1_left hc1).and (Def2.of_def1_right ((Def1.eq_const v0).iff_of_equiv fun _ => eq_comm))
    have hb2 : Def2 M (fun g y => (¬ domM g = emptyM M) ∧ (∃ β : M, IsOrdinalM β ∧ domM g = succOrdM β) ∧ (ch ⬝ₘ SuccSet g) = y) :=
      (Def2.of_def1_left hc1.not).and ((Def2.of_def1_left hc2).and (DefFn1.comp hSuccSet_def (DefFn2.fix_left defFn2_appM ch)))
    have hb3 : Def2 M (fun g y => (¬ domM g = emptyM M) ∧ (¬ ∃ β : M, IsOrdinalM β ∧ domM g = succOrdM β) ∧ (ch ⬝ₘ LimSet g) = y) :=
      (Def2.of_def1_left hc1.not).and ((Def2.of_def1_left hc2.not).and (DefFn1.comp hLimSet_def (DefFn2.fix_left defFn2_appM ch)))
    exact (hb1.or (hb2.or hb3)).iff_of_equiv fun g y => by
      dsimp only [G]
      by_cases h1 : domM g = emptyM M
      · simp [h1]
      · by_cases h2 : ∃ β : M, IsOrdinalM β ∧ domM g = succOrdM β
        · simp [h1, h2]
        · simp [h1, h2]
  obtain ⟨f, hf⟩ := transfinite_rec hG_def (succOrdM μ) (isOrdinalM_succ hμ_ord)
  have hdom_fn : ∀ {h D Y : M}, IsFuncM h D Y → domM h = D := fun hfn => extM fun x => by
    rw [mem_domM]
    exact ⟨fun ⟨y, hy⟩ => (opairM_mem_prodM.mp (hfn.1 _ hy)).1,
           fun hx => let ⟨y, _, hy, _⟩ := hfn.2 x hx; ⟨y, hy⟩⟩
  have hsucc_ne0 : ∀ β : M, succOrdM β ≠ emptyM M := fun β h =>
    notMem_emptyM β (h ▸ mem_succOrdM.mpr (Or.inl rfl))
  have hInv_def : Def1 M (fun α => α ∈ₘ succOrdM μ →
      (f ⬝ₘ α) ∈ₘ ℚ.P ∧ v0 ⊆ₘ (f ⬝ₘ α) ∧ (∀ β : M, β ∈ₘ α → (f ⬝ₘ β) ⊆ₘ (f ⬝ₘ α))) := by
    have hp1 : Def1 M (fun α => (f ⬝ₘ α) ∈ₘ ℚ.P) := Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.mem_const ℚ.P)
    have hp2 : Def1 M (fun α => v0 ⊆ₘ (f ⬝ₘ α)) := Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.of_def2_left v0 def2_subM)
    have hp3 : Def1 M (fun α => ∀ β : M, β ∈ₘ α → (f ⬝ₘ β) ⊆ₘ (f ⬝ₘ α)) := by
      have h2 : Def2 M (fun α β => β ∈ₘ α → (f ⬝ₘ β) ⊆ₘ (f ⬝ₘ α)) :=
        Def2.mem.swap.imp
          ((def_let1 (DefFn2.fix_left defFn2_appM f) 1
            (def_let1 (DefFn2.fix_left defFn2_appM f) 0
              (Definable.reindex (g := ![2, 3]) def2_subM))).iff_of_equiv fun xs => by simp [Fin.snoc])
      exact Def1.all_of_def2 h2
    exact (Def1.mem_const (succOrdM μ)).imp (hp1.and (hp2.and hp3))
  have hInv : ∀ α : M, IsOrdinalM α → α ∈ₘ succOrdM μ →
      (f ⬝ₘ α) ∈ₘ ℚ.P ∧ v0 ⊆ₘ (f ⬝ₘ α) ∧ (∀ β : M, β ∈ₘ α → (f ⬝ₘ β) ⊆ₘ (f ⬝ₘ α)) :=
    ord_ind hInv_def fun α hα ih hα_lt => by
      have hdom_g : domM (restrictM f α) = α :=
        hdom_fn (isFuncM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt))
      have hfg : (f ⬝ₘ α) = G (restrictM f α) := hf.2.2 α hα_lt
      rcases ord_cases hα with rfl | ⟨β, hβ_ord, rfl⟩ | hlim
      · have hval : (f ⬝ₘ emptyM M) = v0 := by rw [hfg]; dsimp only [G]; simp [hdom_g]
        rw [hval]
        exact ⟨hv0, subM_refl v0, fun b hb => (notMem_emptyM b hb).elim⟩
      · have hβ_lt_μ : β ∈ₘ μ := by
          rcases mem_succOrdM.mp hα_lt with heq | hlt
          · exact heq ▸ mem_succOrdM.mpr (Or.inl rfl)
          · exact hμ_ord.1 _ hlt β (mem_succOrdM.mpr (Or.inl rfl))
        have hβ_in : β ∈ₘ succOrdM μ := mem_succOrdM.mpr (Or.inr hβ_lt_μ)
        have ihβ := ih β (mem_succOrdM.mpr (Or.inl rfl)) hβ_in
        have hne0 : domM (restrictM f (succOrdM β)) ≠ emptyM M := by rw [hdom_g]; exact hsucc_ne0 β
        have hexβ : ∃ b : M, IsOrdinalM b ∧ domM (restrictM f (succOrdM β)) = succOrdM b := ⟨β, hβ_ord, hdom_g⟩
        have hval : (f ⬝ₘ succOrdM β) = ch ⬝ₘ SuccSet (restrictM f (succOrdM β)) := by
          rw [hfg]; dsimp only [G]; simp [hne0, hexβ]
        have hpred : predOrdM (domM (restrictM f (succOrdM β))) = β := by rw [hdom_g, predOrdM_succ hβ_ord]
        have hgβ : (restrictM f (succOrdM β) ⬝ₘ β) = (f ⬝ₘ β) :=
          appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 _ hα_lt) (mem_succOrdM.mpr (Or.inl rfl))
        obtain ⟨q₀, hq₀P, hq₀_ext, hq₀_st⟩ := hStep_ex β (f ⬝ₘ β) hβ_lt_μ ihβ.1 ihβ.2.1
        have hS_fam : SuccSet (restrictM f (succOrdM β)) ∈ₘ fam := by
          refine mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h0 => ?_⟩
          have hq₀_mem : q₀ ∈ₘ SuccSet (restrictM f (succOrdM β)) := by
            dsimp only [SuccSet]; rw [mem_sepM, hpred, hgβ]; exact ⟨hq₀P, hq₀_ext, hq₀_st⟩
          exact notMem_emptyM q₀ (mem_singM.mp h0 ▸ hq₀_mem)
        have hch := hch_mem _ hS_fam
        rw [← hval] at hch
        dsimp only [SuccSet] at hch
        rw [mem_sepM, hpred, hgβ] at hch
        refine ⟨hch.1, subM_trans ihβ.2.1 hch.2.1, fun γ hγ => ?_⟩
        rcases mem_succOrdM.mp hγ with rfl | hγβ
        · exact hch.2.1
        · exact subM_trans (ihβ.2.2 γ hγβ) hch.2.1
      · have hne0 : domM (restrictM f α) ≠ emptyM M := by
          rw [hdom_g]; intro h; rcases hlim.2.1 with ⟨a, ha⟩; exact notMem_emptyM a (h ▸ ha)
        have hnosucc : ¬ ∃ β : M, IsOrdinalM β ∧ domM (restrictM f α) = succOrdM β := by
          rintro ⟨β, hβ_ord, heq⟩; rw [hdom_g] at heq
          obtain ⟨δ, hδ, hβδ⟩ := hlim.2.2 β (heq ▸ mem_succOrdM.mpr (Or.inl rfl))
          rw [heq] at hδ
          rcases mem_succOrdM.mp hδ with rfl | hδβ
          · exact mem_irreflM _ hβδ
          · exact mem_asymmM hβδ hδβ
        have hval : (f ⬝ₘ α) = ch ⬝ₘ LimSet (restrictM f α) := by
          rw [hfg]; dsimp only [G]; simp [hne0, hnosucc]
        have hα_lt_lam : α ∈ₘ lam := by
          rcases mem_succOrdM.mp hα_lt with rfl | hlt
          · exact hμ_lt
          · exact hℚ_cl.1.1.1.1 μ hμ_lt α hlt
        have hg_fn : IsFuncM (restrictM f α) α ℚ.P :=
          ⟨fun p hp => by
            rcases mem_prodM.mp ((isFuncM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt)).1 p hp) with ⟨β, hβα, y, _, rfl⟩
            have hy : y = (f ⬝ₘ β) := by
              have h1 := appM_eq_of_mem (isFuncM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt)) hp
              rw [appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt) hβα] at h1
              exact h1.symm
            exact opairM_mem_prodM.mpr ⟨hβα, hy ▸ (ih β hβα ((isOrdinalM_succ hμ_ord).1 α hα_lt β hβα)).1⟩,
           fun β hβα => by
            have h1 := (isFuncM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt)).2 β hβα
            obtain ⟨y, _, hyp, hyu⟩ := h1
            have hy : y = (f ⬝ₘ β) := by
              have h2 := appM_eq_of_mem (isFuncM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt)) hyp
              rw [appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt) hβα] at h2
              exact h2.symm
            exact ⟨y, hy ▸ (ih β hβα ((isOrdinalM_succ hμ_ord).1 α hα_lt β hβα)).1, hyp, hyu⟩⟩
        have hg_dec : ∀ β₁ β₂ : M, β₁ ∈ₘ α → β₂ ∈ₘ α → β₁ ∈ₘ β₂ →
            ple ℚ (restrictM f α ⬝ₘ β₂) (restrictM f α ⬝ₘ β₁) := fun β₁ β₂ h₁ h₂ hlt => by
          rw [appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt) h₁,
              appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt) h₂]
          exact (hℚ_le _ _ (ih β₂ h₂ ((isOrdinalM_succ hμ_ord).1 α hα_lt β₂ h₂)).1
            (ih β₁ h₁ ((isOrdinalM_succ hμ_ord).1 α hα_lt β₁ h₁)).1).mpr
            ((ih β₂ h₂ ((isOrdinalM_succ hμ_ord).1 α hα_lt β₂ h₂)).2.2 β₁ hlt)
        obtain ⟨q₀, hq₀P, hq₀_lb⟩ := hℚ_cl.2 α (restrictM f α) hα hα_lt_lam hg_fn hg_dec
        have hL_fam : LimSet (restrictM f α) ∈ₘ fam := by
          refine mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h0 => ?_⟩
          have hq₀_mem : q₀ ∈ₘ LimSet (restrictM f α) := by
            dsimp only [LimSet]; rw [mem_sepM, hdom_g]
            refine ⟨hq₀P, fun β hβα => ?_⟩
            have hple := hq₀_lb β hβα
            rw [appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt) hβα] at hple ⊢
            exact (hℚ_le q₀ (f ⬝ₘ β) hq₀P (ih β hβα ((isOrdinalM_succ hμ_ord).1 α hα_lt β hβα)).1).mp hple
          exact notMem_emptyM q₀ (mem_singM.mp h0 ▸ hq₀_mem)
        have hch := hch_mem _ hL_fam
        rw [← hval] at hch
        dsimp only [LimSet] at hch
        rw [mem_sepM, hdom_g] at hch
        have h0_lt_α : emptyM M ∈ₘ α := by
          rcases ord_trichotomy isOrdinalM_empty hα with h | h | h
          · exact h
          · exfalso; rcases hlim.2.1 with ⟨a, ha⟩; exact notMem_emptyM a (h ▸ ha)
          · exact (notMem_emptyM _ h).elim
        have h0_ext : (f ⬝ₘ emptyM M) ⊆ₘ (f ⬝ₘ α) := by
          have := hch.2 (emptyM M) h0_lt_α
          rwa [appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt) h0_lt_α] at this
        refine ⟨hch.1, subM_trans (ih (emptyM M) h0_lt_α ((isOrdinalM_succ hμ_ord).1 α hα_lt _ h0_lt_α)).2.1 h0_ext, fun β hβα => ?_⟩
        have := hch.2 β hβα
        rwa [appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 α hα_lt) hβα] at this
  have htop := hInv μ hμ_ord (mem_succOrdM.mpr (Or.inl rfl))
  refine ⟨f ⬝ₘ μ, htop.1, htop.2.1, fun idx hidx => ?_⟩
  have hidx_ord := isOrdinalM_mem hμ_ord hidx
  have hs_le : succOrdM idx ⊆ₘ μ := fun x hx => by
    rcases mem_succOrdM.mp hx with rfl | hlt; exact hidx; exact hμ_ord.1 idx hidx x hlt
  have hs_in : succOrdM idx ∈ₘ succOrdM μ := by
    rcases (ord_sub_iff (isOrdinalM_succ hidx_ord) hμ_ord).mp hs_le with h | h
    · exact mem_succOrdM.mpr (Or.inr h)
    · rw [h]; exact mem_succOrdM.mpr (Or.inl rfl)
  have hidx_inv := hInv idx hidx_ord (mem_succOrdM.mpr (Or.inr hidx))
  have hs_inv := hInv (succOrdM idx) (isOrdinalM_succ hidx_ord) hs_in
  have hdom_g : domM (restrictM f (succOrdM idx)) = succOrdM idx :=
    hdom_fn (isFuncM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 _ hs_in))
  have hne0 : domM (restrictM f (succOrdM idx)) ≠ emptyM M := by rw [hdom_g]; exact hsucc_ne0 idx
  have hexβ : ∃ b : M, IsOrdinalM b ∧ domM (restrictM f (succOrdM idx)) = succOrdM b := ⟨idx, hidx_ord, hdom_g⟩
  have hval : (f ⬝ₘ succOrdM idx) = ch ⬝ₘ SuccSet (restrictM f (succOrdM idx)) := by
    rw [hf.2.2 (succOrdM idx) hs_in]; dsimp only [G]; simp [hne0, hexβ]
  have hpred : predOrdM (domM (restrictM f (succOrdM idx))) = idx := by rw [hdom_g, predOrdM_succ hidx_ord]
  have hgβ : (restrictM f (succOrdM idx) ⬝ₘ idx) = (f ⬝ₘ idx) :=
    appM_restrict hf.2.1 ((isOrdinalM_succ hμ_ord).1 _ hs_in) (mem_succOrdM.mpr (Or.inl rfl))
  obtain ⟨q₀, hq₀P, hq₀_ext, hq₀_st⟩ := hStep_ex idx (f ⬝ₘ idx) hidx hidx_inv.1 hidx_inv.2.1
  have hS_fam : SuccSet (restrictM f (succOrdM idx)) ∈ₘ fam := by
    refine mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h0 => ?_⟩
    have hq₀_mem : q₀ ∈ₘ SuccSet (restrictM f (succOrdM idx)) := by
      dsimp only [SuccSet]; rw [mem_sepM, hpred, hgβ]; exact ⟨hq₀P, hq₀_ext, hq₀_st⟩
    exact notMem_emptyM q₀ (mem_singM.mp h0 ▸ hq₀_mem)
  have hch := hch_mem _ hS_fam
  rw [← hval] at hch
  dsimp only [SuccSet] at hch
  rw [mem_sepM, hpred, hgβ] at hch
  have hs_sub_top : (f ⬝ₘ succOrdM idx) ⊆ₘ (f ⬝ₘ μ) := by
    rcases (ord_sub_iff (isOrdinalM_succ hidx_ord) hμ_ord).mp hs_le with h | h
    · exact htop.2.2 (succOrdM idx) h
    · rw [h]; exact subM_refl _
  exact ⟨f ⬝ₘ idx, f ⬝ₘ succOrdM idx, hidx_inv.1, hs_inv.1, hidx_inv.2.1, hch.2.1, hs_sub_top, hch.2.2⟩

/-! ### 3. Backward Step `koepke_backward_step` (`BackInv (succOrdM k) → BackInv k`) -/

/-- **Backward Step**: given `BackInv (succOrdM k)` on `E`, absorbs all lower `(x_pre, u, v_low)`
into a single condition `vStar(w_up) ∈ Col(λ_k, <γ_k)` via `closed_transfinite_absorb`, then
applies `rowbottom_levyCond_regressive` twice (at `γ_k` and at `x_k`) to establish `BackInv k`. -/
theorem koepke_backward_step {κ U d_lam m A_prev u_prev r_prev b_prev : M}
    {ℙ_base : ForcingPoset M} {DecM : M → M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (_hA_U : A_prev ∈ₘ U) (hA_sub : A_prev ⊆ₘ inaccGtM κ)
    (hd_reg : IsRegularCardM d_lam) (hd_lt : ∀ α : M, α ∈ₘ A_prev → d_lam ∈ₘ α)
    (hP_small : CardLtM ℙ_base.P d_lam) (hDecM_def : DefFn1 M DecM)
    (hDecM_down : ∀ γ x_set u v u' v' c : M, γ ∈ₘ incTuplesM (succOrdM m) A_prev →
      opairM (opairM x_set (opairM u v)) c ∈ₘ DecM γ →
      u' ∈ₘ ℙ_base.P → ple ℙ_base u' u → IsTailCond κ d_lam (succOrdM m) γ v' →
      (∀ j : M, j ∈ₘ succOrdM m → (v ⬝ₘ j) ⊆ₘ (v' ⬝ₘ j)) →
      opairM (opairM x_set (opairM u' v')) c ∈ₘ DecM γ)
    (hm : m ∈ₘ omegaM M)
    (hb_prev_cond : ∀ j γx γj : M, j ∈ₘ succOrdM m → γx ∈ₘ incTuplesM (succOrdM j) A_prev →
      γj ∈ₘ A_prev → (γx ⬝ₘ j) ∈ₘ γj →
      IsLevyCond (lamTail d_lam γx j) γj ((b_prev ⬝ₘ j) ⬝ₘ γx) ∧
      restrictM ((b_prev ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j))
    {k E r_tail b_tail : M} (hk : k ∈ₘ succOrdM m)
    (hBack : BackInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base DecM (succOrdM k) E r_tail b_tail) :
    ∃ E₂ r_tail' b_tail' : M, BackInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base DecM k E₂ r_tail' b_tail' := by
  classical
  have hk_om : k ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) k hk
  have hsk_om : succOrdM k ∈ₘ omegaM M := mem_omegaM_succ hk_om
  have hk_le_sm : k ⊆ₘ succOrdM m := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 k hk
  have hsk_le_sm : succOrdM k ⊆ₘ succOrdM m := fun i hi => by
    rcases mem_succOrdM.mp hi with rfl | hlt; exact hk; exact hk_le_sm i hlt
  obtain ⟨rem, hrem_om, hsum⟩ := exists_addM_eq hk_om (mem_omegaM_succ hm) hk_le_sm
  have hrem_ne0 : rem ≠ emptyM M := fun h0 => by
    rw [h0, addM_zero] at hsum; exact mem_irreflM _ (hsum ▸ hk)
  obtain ⟨rem', hrem'_om, hrem_eq⟩ := (omegaM_eq_zero_or_succ hrem_om).resolve_left hrem_ne0
  let L := addM k (doubleM rem)
  have hL_om : L ∈ₘ omegaM M := addM_mem_omegaM hk_om (doubleM_mem_omegaM hrem_om)
  have h0_lt_2rem : emptyM M ∈ₘ doubleM rem := by
    rw [hrem_eq, doubleM_succ hrem'_om]
    have h0_le : emptyM M ∈ₘ succOrdM (doubleM rem') := by
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM hrem'_om)) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    exact mem_succOrdM.mpr (Or.inr h0_le)
  have h1_lt_2rem : succOrdM (emptyM M) ∈ₘ doubleM rem := by
    rw [hrem_eq, doubleM_succ hrem'_om]
    rcases ord_trichotomy (isOrdinalM_succ isOrdinalM_empty)
        (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM hrem'_om))) with h | h | h
    · exact mem_succOrdM.mpr (Or.inr h)
    · exact mem_succOrdM.mpr (Or.inl h)
    · rcases mem_succOrdM.mp h with heq | hlt
      · exact (notMem_emptyM _ (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
      · exact (notMem_emptyM _ hlt).elim
  have hk_lt_L : k ∈ₘ L := by
    have h := addM_lt_addM_left hk_om mem_omegaM_zero (doubleM_mem_omegaM hrem_om) h0_lt_2rem
    rwa [addM_zero] at h
  have hsk_lt_L : succOrdM k ∈ₘ L := by
    have h := addM_lt_addM_left hk_om (mem_omegaM_succ mem_omegaM_zero) (doubleM_mem_omegaM hrem_om) h1_lt_2rem
    rwa [addM_succ k mem_omegaM_zero, addM_zero] at h
  have hk_sub_L : k ⊆ₘ L := (isOrdinalM_mem omegaM_isOrdinal hL_om).1 k hk_lt_L
  have hsk_sub_L : succOrdM k ⊆ₘ L := (isOrdinalM_mem omegaM_isOrdinal hL_om).1 (succOrdM k) hsk_lt_L
  have hE_U := hBack.1
  have hE_sub := hBack.2.1
  have hA_ord : ∀ α : M, α ∈ₘ A_prev → IsOrdinalM α := fun α hα =>
    (mem_inaccGtM.mp (hA_sub α hα)).2.1.1.1.1.1
  have hE_ord : ∀ α : M, α ∈ₘ E → IsOrdinalM α := fun α hα => hA_ord α (hE_sub α hα)
  have hE_inacc : ∀ α : M, α ∈ₘ E → IsStronglyInaccessibleM α := fun α hα =>
    (mem_inaccGtM.mp (hA_sub α (hE_sub α hα))).2.1
  have hE_sub_κ : E ⊆ₘ κ := fun α hα => (mem_inaccGtM.mp (hA_sub α (hE_sub α hα))).1
  have hE_sub_inacc : E ⊆ₘ inaccGtM κ := subM_trans hE_sub hA_sub
  let PS := powersetM (succOrdM m)
  let two := natToM M 2
  -- Helper: for `w_up ∈ₘ incTuplesM L E`, `GoodVStar w_up v` asserts `v ∈ Col(λ_k, <γ_k)` extends
  -- `(b_prev ⬝ₘ k) ⬝ₘ (w_up ↾ k+1)` and absorbs every valid lower triple `(x_pre, u, v_low)`.
  let GoodVStar : M → M → Prop := fun w_up v =>
    IsLevyCond (lamTail d_lam w_up k) (w_up ⬝ₘ succOrdM k) v ∧
    ((b_prev ⬝ₘ k) ⬝ₘ restrictM w_up (succOrdM k)) ⊆ₘ v ∧
    ∀ x_pre : M, IsFuncM x_pre k (E ∩ₘ (w_up ⬝ₘ k)) →
      (∀ j : M, j ∈ₘ k → (x_pre ⬝ₘ j) ∈ₘ (w_up ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (w_up ⬝ₘ j') ∈ₘ (x_pre ⬝ₘ j)) →
      ∀ u : M, u ∈ₘ ℙ_base.P → ple ℙ_base u u_prev →
      ∀ v_low : M, IsTailCond κ d_lam k (restrictM w_up k) v_low →
        (∀ j : M, j ∈ₘ k → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM w_up j) (x_pre ⬝ₘ j)) ⊆ₘ (v_low ⬝ₘ j)) →
        ∃ u' : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
        ∃ v_low' : M, IsTailCond κ d_lam k (restrictM w_up k) v_low' ∧
          (∀ j : M, j ∈ₘ k → (v_low ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          ∃ tt : M, IsFuncM tt PS two ∧
            ∀ I : M, I ∈ₘ PS →
              opairM (opairM (subImgM (reassembleZ k rem x_pre w_up) I)
                (opairM u' (glueTail (succOrdM k) m (snocSeqM k v_low' v) b_tail (reassembleZ k rem x_pre w_up))))
                (tt ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem x_pre w_up))
  have hreas_def : DefFn2 M (reassembleZ k rem) := defFn2_reassembleZ k rem
  have hglue_def : DefFn2 M (fun a b => glueTail (succOrdM k) m a b_tail b) := defFn2_glueTail (succOrdM k) m b_tail
  -- Helper: `AbsOne w_up x_pre u v_low q` is definable (`Fin 5 → M`)!
  have hAbsOne_def : Definable M (fun xs : Fin 5 → M =>
      -- 0 = w_up, 1 = x_pre, 2 = u, 3 = v_low, 4 = q
      ∃ u' : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' (xs 2) ∧
      ∃ v_low' : M, IsTailCond κ d_lam k (restrictM (xs 0) k) v_low' ∧
        (∀ j : M, j ∈ₘ k → (xs 3 ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
        ∃ tt : M, IsFuncM tt PS two ∧
          ∀ I : M, I ∈ₘ PS →
            opairM (opairM (subImgM (reassembleZ k rem (xs 1) (xs 0)) I)
              (opairM u' (glueTail (succOrdM k) m (snocSeqM k v_low' (xs 4)) b_tail (reassembleZ k rem (xs 1) (xs 0)))))
              (tt ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem (xs 1) (xs 0)))) := by
    -- 9 vars: 0=w_up, 1=x_pre, 2=u, 3=v_low, 4=q, 5=u', 6=v_low', 7=tt, 8=I
    have h9 : Definable M (fun xs : Fin 9 → M =>
        xs 8 ∈ₘ PS →
          opairM (opairM (subImgM (reassembleZ k rem (xs 1) (xs 0)) (xs 8))
            (opairM (xs 5) (glueTail (succOrdM k) m (snocSeqM k (xs 6) (xs 4)) b_tail (reassembleZ k rem (xs 1) (xs 0)))))
            (xs 7 ⬝ₘ xs 8) ∈ₘ DecM (gProj m (reassembleZ k rem (xs 1) (xs 0)))) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![8]) (Def1.mem_const PS))).imp
        ((def_let2 hreas_def 1 0                          -- 9  = z
          (def_let2 defFn2_subImgM 9 8                    -- 10 = subImgM z I
            (def_let2 (defFn3_snocSeqM k) 6 4             -- 11 = snocSeqM k v_low' q
              (def_let2 hglue_def 11 9                    -- 12 = glueTail ...
                (def_let2 defFn2_opairM 5 12              -- 13 = opairM u' glueTail
                  (def_let2 defFn2_opairM 10 13           -- 14 = opairM subImg (...)
                    (def_let2 defFn2_appM 7 8             -- 15 = tt ⬝ₘ I
                      (def_let2 defFn2_opairM 14 15       -- 16 = opairM (...) (tt ⬝ₘ I)
                        (def_let1 (defFn1_gProj m) 9      -- 17 = gProj m z
                          (def_let1 hDecM_def 17          -- 18 = DecM (gProj m z)
                            (Definable.reindex (g := ![16, 18]) Def2.mem))))))))))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h8 : Definable M (fun xs : Fin 8 → M =>
        IsFuncM (xs 7) PS two ∧
          ∀ I : M, I ∈ₘ PS →
            opairM (opairM (subImgM (reassembleZ k rem (xs 1) (xs 0)) I)
              (opairM (xs 5) (glueTail (succOrdM k) m (snocSeqM k (xs 6) (xs 4)) b_tail (reassembleZ k rem (xs 1) (xs 0)))))
              (xs 7 ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem (xs 1) (xs 0)))) :=
      ((def_letC PS (def_letC two (Definable.reindex (g := ![7, 8, 9]) def3_isFuncM))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
        ((Definable.all h9).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have h7_ext : Definable M (fun xs : Fin 8 → M =>
        xs 7 ∈ₘ k → (xs 3 ⬝ₘ xs 7) ⊆ₘ (xs 6 ⬝ₘ xs 7)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7]) (Def1.mem_const k))).imp
        ((def_let2 defFn2_appM 3 7 (def_let2 defFn2_appM 6 7 (Definable.reindex (g := ![8, 9]) def2_subM))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h7 : Definable M (fun xs : Fin 7 → M =>
        IsTailCond κ d_lam k (restrictM (xs 0) k) (xs 6) ∧
        (∀ j : M, j ∈ₘ k → (xs 3 ⬝ₘ j) ⊆ₘ (xs 6 ⬝ₘ j)) ∧
        ∃ tt : M, IsFuncM tt PS two ∧
          ∀ I : M, I ∈ₘ PS →
            opairM (opairM (subImgM (reassembleZ k rem (xs 1) (xs 0)) I)
              (opairM (xs 5) (glueTail (succOrdM k) m (snocSeqM k (xs 6) (xs 4)) b_tail (reassembleZ k rem (xs 1) (xs 0)))))
              (tt ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem (xs 1) (xs 0)))) :=
      ((def_letC k (def_let2 defFn2_restrictM 0 7 (Definable.reindex (g := ![7, 8, 6]) (def3_isTailCond κ d_lam)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
        (((Definable.all h7_ext).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl).and
          ((Definable.ex h8).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))
    have h6 : Definable M (fun xs : Fin 6 → M =>
        xs 5 ∈ₘ ℙ_base.P ∧ ple ℙ_base (xs 5) (xs 2) ∧
        ∃ v_low' : M, IsTailCond κ d_lam k (restrictM (xs 0) k) v_low' ∧
          (∀ j : M, j ∈ₘ k → (xs 3 ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          ∃ tt : M, IsFuncM tt PS two ∧
            ∀ I : M, I ∈ₘ PS →
              opairM (opairM (subImgM (reassembleZ k rem (xs 1) (xs 0)) I)
                (opairM (xs 5) (glueTail (succOrdM k) m (snocSeqM k v_low' (xs 4)) b_tail (reassembleZ k rem (xs 1) (xs 0)))))
                (tt ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem (xs 1) (xs 0)))) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5]) (Def1.mem_const ℙ_base.P))).and
        (((def_let2 defFn2_opairM 5 2 (Definable.reindex (g := ![6]) (Def1.mem_const ℙ_base.le))).iff_of_equiv fun xs => by simp [Fin.snoc, ple]).and
          ((Definable.ex h7).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))
    exact (Definable.ex h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  -- Step 1: For every `w_up ∈ₘ incTuplesM L E`, `∃ v ∈ₘ colAllM κ, GoodVStar w_up v`.
  have hex_vStar : ∀ w_up : M, w_up ∈ₘ incTuplesM L E → ∃ v : M, v ∈ₘ colAllM κ ∧ GoodVStar w_up v := by
    intro w_up hw_up
    have hw_f := (mem_incTuplesM.mp hw_up).1
    have hw_inc := (mem_incTuplesM.mp hw_up).2
    have hgam_mem : (w_up ⬝ₘ succOrdM k) ∈ₘ E := appM_mem hw_f hsk_lt_L
    have hxk_mem : (w_up ⬝ₘ k) ∈ₘ E := appM_mem hw_f hk_lt_L
    have hxk_lt_gam : (w_up ⬝ₘ k) ∈ₘ (w_up ⬝ₘ succOrdM k) :=
      hw_inc k (succOrdM k) hk_lt_L hsk_lt_L (mem_succOrdM.mpr (Or.inl rfl))
    have hgam_inacc := hE_inacc _ hgam_mem
    have hgam_κ : (w_up ⬝ₘ succOrdM k) ∈ₘ κ := hE_sub_κ _ hgam_mem
    let lam_k := lamTail d_lam w_up k
    let gam_k := w_up ⬝ₘ succOrdM k
    have hlam_reg : IsRegularCardM lam_k := by
      rcases omegaM_eq_zero_or_succ hk_om with rfl | ⟨k', hk'_om, hk_eq⟩
      · simpa [lam_k, lamTail] using hd_reg
      · have hlam_eq : lam_k = succCardM (w_up ⬝ₘ k') := by
          dsimp only [lam_k, lamTail]; rw [hk_eq]
          have hne : succOrdM k' ≠ emptyM M := fun h => notMem_emptyM k' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hk'_om)]
        rw [hlam_eq]
        exact succCardM_isRegular (hE_inacc _ (appM_mem hw_f (hk_sub_L k' (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl))))).1.1
    have hlam_lt_gam : lam_k ∈ₘ gam_k := by
      rcases omegaM_eq_zero_or_succ hk_om with rfl | ⟨k', hk'_om, hk_eq⟩
      · simpa [lam_k, lamTail] using hd_lt gam_k (hE_sub _ hgam_mem)
      · have hlam_eq : lam_k = succCardM (w_up ⬝ₘ k') := by
          dsimp only [lam_k, lamTail]; rw [hk_eq]
          have hne : succOrdM k' ≠ emptyM M := fun h => notMem_emptyM k' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hk'_om)]
        rw [hlam_eq]
        exact succCardM_mem_inacc hgam_inacc (hE_inacc _ (appM_mem hw_f (hk_sub_L k' (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl))))).1.1.1
          (hw_inc k' (succOrdM k) (hk_sub_L k' (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl))) hsk_lt_L
            (mem_succOrdM.mpr (Or.inr (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl)))))
    -- Build `Low := { (x_pre, (u, v_low)) }` and prove `CardLtM Low lam_k`!
    have hXpre_def : Def1 M (fun x_pre => ∀ j : M, j ∈ₘ k →
        (x_pre ⬝ₘ j) ∈ₘ (w_up ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (w_up ⬝ₘ j') ∈ₘ (x_pre ⬝ₘ j)) := by
      have h3 : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ xs 1 → (w_up ⬝ₘ xs 2) ∈ₘ (xs 0 ⬝ₘ xs 1)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1]) Def2.mem)).imp
          ((def_let1 (DefFn2.fix_left defFn2_appM w_up) 2
            (def_let2 defFn2_appM 0 1 (Definable.reindex (g := ![3, 4]) Def2.mem))).iff_of_equiv fun xs => by simp [Fin.snoc])
      have h2 : Definable M (fun xs : Fin 2 → M =>
          xs 1 ∈ₘ k → ((xs 0 ⬝ₘ xs 1) ∈ₘ (w_up ⬝ₘ xs 1) ∧
            ∀ j' : M, j' ∈ₘ xs 1 → (w_up ⬝ₘ j') ∈ₘ (xs 0 ⬝ₘ xs 1))) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.mem_const k))).imp
          (((def_let2 defFn2_appM 0 1
              (def_let1 (DefFn2.fix_left defFn2_appM w_up) 1 (Definable.reindex (g := ![2, 3]) Def2.mem))).iff_of_equiv fun xs => by simp [Fin.snoc]).and
            ((Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))
      exact (Definable.all h2).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    let Xpre := sepM (funsM k (E ∩ₘ (w_up ⬝ₘ k))) hXpre_def
    have hUlow_def : Def1 M (fun u => ple ℙ_base u u_prev) :=
      (def_letC u_prev (def_let2 defFn2_opairM 0 1 (Definable.reindex (g := ![2]) (Def1.mem_const ℙ_base.le)))).iff_of_equiv fun xs => by
        simp [Fin.snoc, ple]
    let Ulow := sepM ℙ_base.P hUlow_def
    have hVlow_def : Def1 M (fun v_low => IsTailCond κ d_lam k (restrictM w_up k) v_low) :=
      def1_of_def3_01 k (restrictM w_up k) (def3_isTailCond κ d_lam)
    let Vlow := sepM (funsM k (colAllM κ)) hVlow_def
    have hLow_sub_def : Def1 M (fun p =>
        ∀ j : M, j ∈ₘ k →
          ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM w_up j) (fstM p ⬝ₘ j)) ⊆ₘ (sndM (sndM p) ⬝ₘ j)) := by
      have h2 : Definable M (fun xs : Fin 2 → M =>
          xs 1 ∈ₘ k →
            ((b_prev ⬝ₘ xs 1) ⬝ₘ snocSeqM (xs 1) (restrictM w_up (xs 1)) (fstM (xs 0) ⬝ₘ xs 1)) ⊆ₘ
              (sndM (sndM (xs 0)) ⬝ₘ xs 1)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.mem_const k))).imp
          ((def_let1 defFn1_fstM 0
            (def_let2 defFn2_appM 2 1
              (def_let2 defFn2_opairM 1 3
                (def_let1 (DefFn2.fix_left defFn2_restrictM w_up) 1
                  (def_let2 defFn2_insertM 4 5
                    (def_let1 (DefFn2.fix_left defFn2_appM b_prev) 1
                      (def_let2 defFn2_appM 7 6
                        (def_let1 (DefFn1.comp defFn1_sndM defFn1_sndM) 0
                          (def_let2 defFn2_appM 9 1
                            (Definable.reindex (g := ![8, 10]) def2_subM)))))))))).iff_of_equiv fun xs => by
            simp [Fin.snoc, snocSeqM])
      exact (Definable.all h2).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    let Low := sepM (Xpre ×ₘ (Ulow ×ₘ Vlow)) hLow_sub_def
    have hLow_small : CardLtM Low lam_k := by
      have hLow_le_prod : CardLeM Low (Xpre ×ₘ (Ulow ×ₘ Vlow)) := cardLeM_of_subM (sepM_sub hLow_sub_def)
      rcases omegaM_eq_zero_or_succ hk_om with hk0 | ⟨k', hk'_om, hk_eq⟩
      · have hlam0 : lam_k = d_lam := by dsimp only [lam_k, lamTail]; rw [hk0]; simp
        rw [hlam0]
        have hX0 : Xpre ⊆ₘ singM (emptyM M) := fun x hx => by
          have hf := mem_funsM.mp ((mem_sepM hXpre_def).mp hx).1
          rw [hk0] at hf
          exact mem_singM.mpr (extM fun p => ⟨fun hp => by
            rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, _⟩; exact (notMem_emptyM a ha).elim,
            fun hp => (notMem_emptyM _ hp).elim⟩)
        have hV0 : Vlow ⊆ₘ singM (emptyM M) := fun v hv => by
          have hf := mem_funsM.mp ((mem_sepM hVlow_def).mp hv).1
          rw [hk0] at hf
          exact mem_singM.mpr (extM fun p => ⟨fun hp => by
            rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, _⟩; exact (notMem_emptyM a ha).elim,
            fun hp => (notMem_emptyM _ hp).elim⟩)
        have hproj_def : DefFn1 M (fun p => fstM (sndM p)) := DefFn1.comp defFn1_sndM defFn1_fstM
        have hproj_mem : ∀ p : M, p ∈ₘ (Xpre ×ₘ (Ulow ×ₘ Vlow)) → fstM (sndM p) ∈ₘ ℙ_base.P := fun p hp => by
          rcases mem_prodM.mp hp with ⟨_, _, q, hq, rfl⟩
          rcases mem_prodM.mp hq with ⟨u, hu, _, _, rfl⟩
          rw [sndM_opairM, fstM_opairM]; exact ((mem_sepM hUlow_def).mp hu).1
        have hproj_fn : IsFuncM (mkFuncM (Xpre ×ₘ (Ulow ×ₘ Vlow)) hproj_def) (Xpre ×ₘ (Ulow ×ₘ Vlow)) ℙ_base.P :=
          isFuncM_mkFuncM hproj_def hproj_mem
        have hinj : CardLeM (Xpre ×ₘ (Ulow ×ₘ Vlow)) ℙ_base.P := by
          refine ⟨mkFuncM (Xpre ×ₘ (Ulow ×ₘ Vlow)) hproj_def, hproj_fn, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
          rcases mem_prodM.mp hp₁ with ⟨x₁, hx₁, q₁, hq₁, rfl⟩
          rcases mem_prodM.mp hq₁ with ⟨u₁, _, v₁, hv₁, rfl⟩
          rcases mem_prodM.mp hp₂ with ⟨x₂, hx₂, q₂, hq₂, rfl⟩
          rcases mem_prodM.mp hq₂ with ⟨u₂, _, v₂, hv₂, rfl⟩
          rw [appM_mkFuncM hproj_def hproj_mem hp₁, appM_mkFuncM hproj_def hproj_mem hp₂,
              sndM_opairM, sndM_opairM, fstM_opairM, fstM_opairM] at heq
          rw [mem_singM.mp (hX0 x₁ hx₁), mem_singM.mp (hX0 x₂ hx₂),
              mem_singM.mp (hV0 v₁ hv₁), mem_singM.mp (hV0 v₂ hv₂), heq]
        exact cardLtM_of_le_cardLtM hd_reg.1 (cardLeM_trans hLow_le_prod hinj) hP_small
      · have hlam_eq : lam_k = succCardM (w_up ⬝ₘ k') := by
          dsimp only [lam_k, lamTail]; rw [hk_eq]
          have hne : succOrdM k' ≠ emptyM M := fun h => notMem_emptyM k' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hk'_om)]
        rw [hlam_eq]
        have hk'_lt_k : k' ∈ₘ k := hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl)
        have hwk'_mem : (w_up ⬝ₘ k') ∈ₘ E := appM_mem hw_f (hk_sub_L k' hk'_lt_k)
        have hwk'_inacc := hE_inacc _ hwk'_mem
        have hwk'_inf := hwk'_inacc.1.1
        have hX_sub : Xpre ⊆ₘ funsM k (w_up ⬝ₘ k') := fun x hx => by
          obtain ⟨hxf, hxp⟩ := (mem_sepM hXpre_def).mp hx
          have hfn := mem_funsM.mp hxf
          have hwk_le : ∀ j : M, j ∈ₘ k → (w_up ⬝ₘ j) ⊆ₘ (w_up ⬝ₘ k') := fun j hj => by
            by_cases hjk' : j = k'
            · rw [hjk']; exact subM_refl _
            · have hlt : j ∈ₘ k' := by
                rw [hk_eq] at hj
                rcases mem_succOrdM.mp hj with h | h; exact (hjk' h).elim; exact h
              exact hwk'_inacc.1.1.1.1.1 _ (hw_inc j k' (hk_sub_L j hj) (hk_sub_L k' hk'_lt_k) hlt)
          refine mem_funsM.mpr ⟨fun p hp => ?_, fun j hj => ?_⟩
          · rcases mem_prodM.mp (hfn.1 p hp) with ⟨j, hj, y, _, rfl⟩
            have hy : y = (x ⬝ₘ j) := (appM_eq_of_mem hfn hp).symm
            exact opairM_mem_prodM.mpr ⟨hj, hy ▸ hwk_le j hj _ (hxp j hj).1⟩
          · obtain ⟨y, _, hp, hu⟩ := hfn.2 j hj
            have hy : y = (x ⬝ₘ j) := (appM_eq_of_mem hfn hp).symm
            exact ⟨y, hy ▸ hwk_le j hj _ (hxp j hj).1, hp, hu⟩
        have hX_le : CardLeM Xpre (w_up ⬝ₘ k') :=
          cardLeM_trans (cardLeM_of_subM hX_sub) (cardLeM_funsM_fin hwk'_inf hk_om)
        have hU_le : CardLeM Ulow (w_up ⬝ₘ k') :=
          cardLeM_trans (cardLeM_of_subM (sepM_sub hUlow_def))
            (cardLeM_trans hP_small.1 (cardLeM_of_subM (hwk'_inf.1.1.1 _ (hd_lt _ (hE_sub _ hwk'_mem)))))
        have hV_le : CardLeM Vlow (w_up ⬝ₘ k') := by
          have hw_k_inacc : restrictM w_up (succOrdM k') ∈ₘ incTuplesM (succOrdM k') (inaccGtM κ) := by
            have hsk'_L : succOrdM k' ⊆ₘ L := hk_eq ▸ hk_sub_L
            refine mem_incTuplesM.mpr ⟨isFuncM_restrict (isFuncM_cod_mono hw_f hE_sub_inacc) hsk'_L, fun i₁ i₂ hi₁ hi₂ hlt => ?_⟩
            rw [appM_restrict hw_f hsk'_L hi₁, appM_restrict hw_f hsk'_L hi₂]
            exact hw_inc i₁ i₂ (hsk'_L i₁ hi₁) (hsk'_L i₂ hi₂) hlt
          have hV_tail := cardLeM_tailCond_le hd_reg hk'_om hw_k_inacc fun α hα => by
            rcases mem_ranM.mp hα with ⟨i, hi⟩
            have hsk'_L : succOrdM k' ⊆ₘ L := hk_eq ▸ hk_sub_L
            have hi_in : i ∈ₘ succOrdM k' := (opairM_mem_prodM.mp ((isFuncM_restrict hw_f hsk'_L).1 _ hi)).1
            have hα_eq : α = (w_up ⬝ₘ i) := by
              have := appM_eq_of_mem (isFuncM_restrict hw_f hsk'_L) hi
              rw [appM_restrict hw_f hsk'_L hi_in] at this; exact this.symm
            exact hα_eq ▸ hd_lt _ (hE_sub _ (appM_mem hw_f (hsk'_L i hi_in)))
          have hwk'_eq : (restrictM w_up (succOrdM k') ⬝ₘ k') = (w_up ⬝ₘ k') :=
            appM_restrict hw_f (hk_eq ▸ hk_sub_L) (mem_succOrdM.mpr (Or.inl rfl))
          rw [hwk'_eq] at hV_tail
          have hV_eq : Vlow = sepM (funsM (succOrdM k') (colAllM κ))
              (def1_of_def3_01 (succOrdM k') (restrictM w_up (succOrdM k')) (def3_isTailCond κ d_lam)) := by
            apply extM; intro v; dsimp only [Vlow]; rw [mem_sepM, mem_sepM, hk_eq]
          rw [hV_eq]; exact hV_tail
        have hLow_le : CardLeM Low (w_up ⬝ₘ k') :=
          cardLeM_trans hLow_le_prod (cardLeM_prod_self hwk'_inf hX_le (cardLeM_prod_self hwk'_inf hU_le hV_le))
        exact cardLtM_of_le_cardLtM (succCardM_isRegular hwk'_inf).1 hLow_le
          (cardLtM_of_mem_cardinal (succCardM_isRegular hwk'_inf).1 (succCardM_spec hwk'_inf.1).2.2.1)
    -- Enumerate `Low` by `μ := cardM Low ∈ₘ lam_k`, and run `closed_transfinite_absorb`!
    let ℚ := levyColPoset (lam := lam_k) (μ := gam_k) hlam_reg.1
    have hℚ_cl : IsKappaClosedM ℚ lam_k := levyCol_isClosed hlam_reg
    obtain ⟨enum, henum_bij⟩ := cardM_cardEq Low
    let μ := cardM Low
    have hμ_card := cardM_isCardinal Low
    have hμ_lt_lam : μ ∈ₘ lam_k := by
      rcases ord_trichotomy hμ_card.1 hlam_reg.1.1.1 with h | heq | h
      · exact h
      · exact (hLow_small.2 (heq ▸ cardEqM_symm ⟨enum, henum_bij⟩)).elim
      · exact (hLow_small.2 (cardLeM_antisymm hLow_small.1
          (cardLeM_trans (cardLeM_of_subM (hμ_card.1.1 lam_k h)) ⟨enum, henum_bij.1⟩))).elim
    -- Initial condition `v0 := (b_prev ⬝ₘ k) ⬝ₘ restrictM w_up (succOrdM k) ∈ₘ ℚ.P`.
    have hw_sk_inc : restrictM w_up (succOrdM k) ∈ₘ incTuplesM (succOrdM k) A_prev := by
      refine mem_incTuplesM.mpr ⟨isFuncM_restrict (isFuncM_cod_mono hw_f hE_sub) hsk_sub_L, fun i₁ i₂ hi₁ hi₂ hlt => ?_⟩
      rw [appM_restrict hw_f hsk_sub_L hi₁, appM_restrict hw_f hsk_sub_L hi₂]
      exact hw_inc i₁ i₂ (hsk_sub_L i₁ hi₁) (hsk_sub_L i₂ hi₂) hlt
    have hlam_sk_eq : lamTail d_lam (restrictM w_up (succOrdM k)) k = lam_k := by
      dsimp only [lam_k, lamTail]
      split_ifs with h0
      · rfl
      · have hp_lt : predOrdM k ∈ₘ k := by
          rcases omegaM_eq_zero_or_succ hk_om with rfl | ⟨k', hk'_om, rfl⟩
          · exact (h0 rfl).elim
          · rw [predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hk'_om)]; exact mem_succOrdM.mpr (Or.inl rfl)
        rw [appM_restrict hw_f hsk_sub_L (mem_succOrdM.mpr (Or.inr hp_lt))]
    have hv0_spec := hb_prev_cond k (restrictM w_up (succOrdM k)) gam_k hk hw_sk_inc (hE_sub _ hgam_mem)
      (by rw [appM_restrict hw_f hsk_sub_L (mem_succOrdM.mpr (Or.inl rfl))]; exact hxk_lt_gam)
    rw [hlam_sk_eq] at hv0_spec
    let v0 := (b_prev ⬝ₘ k) ⬝ₘ restrictM w_up (succOrdM k)
    have hv0_P : v0 ∈ₘ ℚ.P := (mem_levyColPoset_iff hlam_reg.1).mpr hv0_spec.1
    -- Define `Step idx _ q` := `AbsOne w_up x_pre u v_low q` where `(x_pre, (u, v_low)) = enum ⬝ₘ idx`.
    let Step : M → M → M → Prop := fun idx _ q =>
      let trip := enum ⬝ₘ idx
      let x_pre := fstM trip
      let u := fstM (sndM trip)
      let v_low := sndM (sndM trip)
      ∃ u' : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
      ∃ v_low' : M, IsTailCond κ d_lam k (restrictM w_up k) v_low' ∧
        (∀ j : M, j ∈ₘ k → (v_low ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
        ∃ tt : M, IsFuncM tt PS two ∧
          ∀ I : M, I ∈ₘ PS →
            opairM (opairM (subImgM (reassembleZ k rem x_pre w_up) I)
              (opairM u' (glueTail (succOrdM k) m (snocSeqM k v_low' q) b_tail (reassembleZ k rem x_pre w_up))))
              (tt ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem x_pre w_up))
    have hStep_def : Def3 M Step :=
      (def_letC w_up                                                             -- 3 = w_up
        (def_let1 (DefFn2.fix_left defFn2_appM enum) 0                           -- 4 = enum ⬝ₘ idx
          (def_let1 defFn1_fstM 4                                                -- 5 = x_pre
            (def_let1 (DefFn1.comp defFn1_sndM defFn1_fstM) 4                    -- 6 = u
              (def_let1 (DefFn1.comp defFn1_sndM defFn1_sndM) 4                  -- 7 = v_low
                (Definable.reindex (g := ![3, 5, 6, 7, 2]) hAbsOne_def)))))).iff_of_equiv fun xs => by
        simp [Fin.snoc, Step]; rfl
    have hStep_ex : ∀ idx v : M, idx ∈ₘ μ → v ∈ₘ ℚ.P → v0 ⊆ₘ v →
        ∃ q : M, q ∈ₘ ℚ.P ∧ v ⊆ₘ q ∧ Step idx v q := by
      intro idx v hidx hv hv0_v
      have htrip_mem : (enum ⬝ₘ idx) ∈ₘ Low := appM_mem henum_bij.1.1 hidx
      obtain ⟨htrip_prod, htrip_ge⟩ := (mem_sepM hLow_sub_def).mp htrip_mem
      rcases mem_prodM.mp htrip_prod with ⟨x_pre, hx_pre, qpair, hqpair, htrip_eq⟩
      rcases mem_prodM.mp hqpair with ⟨u, hu, v_low, hv_low, hqpair_eq⟩
      have hx_eq : fstM (enum ⬝ₘ idx) = x_pre := by rw [htrip_eq, fstM_opairM]
      have hu_eq : fstM (sndM (enum ⬝ₘ idx)) = u := by rw [htrip_eq, sndM_opairM, hqpair_eq, fstM_opairM]
      have hv_eq : sndM (sndM (enum ⬝ₘ idx)) = v_low := by rw [htrip_eq, sndM_opairM, hqpair_eq, sndM_opairM]
      obtain ⟨hx_f, hx_inter⟩ := (mem_sepM hXpre_def).mp hx_pre
      obtain ⟨hu_P, hu_le⟩ := (mem_sepM hUlow_def).mp hu
      obtain ⟨_, hv_tc⟩ := (mem_sepM hVlow_def).mp hv_low
      have hreas := reassembleZ_spec hk_om hrem_om hsum hE_ord
        (isFuncM_cod_mono (mem_funsM.mp hx_f) fun a ha => (mem_interM.mp ha).1) hw_up hx_inter
      let z := reassembleZ k rem x_pre w_up
      have hg_k : ∀ j : M, j ∈ₘ k → (gProj m z ⬝ₘ j) = (w_up ⬝ₘ j) := fun j hj => by
        rw [(gProj_inc hm hreas.1).2 j (hk_le_sm j hj), hreas.2.2.1 j hj]
      have hg_at_k : (gProj m z ⬝ₘ k) = gam_k := by
        rw [(gProj_inc hm hreas.1).2 k hk]
        have h1 : succOrdM (doubleM k) = addM (doubleM k) (succOrdM (emptyM M)) := by
          rw [addM_succ (doubleM k) mem_omegaM_zero, addM_zero]
        have h2 : succOrdM k = addM k (succOrdM (emptyM M)) := by
          rw [addM_succ k mem_omegaM_zero, addM_zero]
        rw [h1, hreas.2.2.2 (succOrdM (emptyM M)) h1_lt_2rem, ← h2]
      have hx_at_k : (xProj m z ⬝ₘ k) = (w_up ⬝ₘ k) := by
        rw [(xProj_inc hm hreas.1).2 k hk]
        have h1 : doubleM k = addM (doubleM k) (emptyM M) := (addM_zero _).symm
        have h2 : k = addM k (emptyM M) := (addM_zero _).symm
        rw [h1, hreas.2.2.2 (emptyM M) h0_lt_2rem, ← h2]
      have hv_cond : IsLevyCond lam_k gam_k v := (mem_levyColPoset_iff hlam_reg.1).mp hv
      have hv_colAll : v ∈ₘ colAllM κ := levyCond_mem_colAllM hκ hlam_reg.1 hgam_inacc hgam_κ hlam_lt_gam hv_cond
      have hlam_eq_gz : ∀ j : M, j ∈ₘ succOrdM k → lamTail d_lam (gProj m z) j = lamTail d_lam w_up j := fun j hj => by
        apply lamTail_eq_of_agree (omegaM_isOrdinal.1 _ hsk_om j hj)
        intro i hi
        have hik : i ∈ₘ k := by
          rcases mem_succOrdM.mp hj with rfl | hjk
          · exact hi
          · exact (isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hjk i hi
        exact hg_k i hik
      have hlam_eq_rw : ∀ j : M, j ∈ₘ k → lamTail d_lam (restrictM w_up k) j = lamTail d_lam w_up j := fun j hj => by
        apply lamTail_eq_of_agree (omegaM_isOrdinal.1 k hk_om j hj)
        intro i hi
        exact appM_restrict hw_f hk_sub_L ((isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hj i hi)
      have hv_sk_tc : IsTailCond κ d_lam (succOrdM k) (gProj m z) (snocSeqM k v_low v) := by
        refine ⟨snocSeqM_isFuncM hk_om hv_tc.1 hv_colAll, fun j hj => ?_⟩
        rw [hlam_eq_gz j hj]
        rcases mem_succOrdM.mp hj with rfl | hlt
        · rw [appM_snocSeqM_last hk_om hv_tc.1 hv_colAll, hg_at_k]; exact hv_cond
        · rw [appM_snocSeqM_lt hk_om hv_tc.1 hv_colAll hlt, hg_k j hlt]
          have htc_j := hv_tc.2 j hlt
          rw [appM_restrict hw_f hk_sub_L hlt, hlam_eq_rw j hlt] at htc_j
          exact htc_j
      have hv_sk_ge : ∀ j : M, j ∈ₘ succOrdM k →
          ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) ⊆ₘ (snocSeqM k v_low v ⬝ₘ j) := fun j hj => by
        have hj_sub_sk : j ⊆ₘ succOrdM k := (isOrdinalM_mem omegaM_isOrdinal hsk_om).1 j hj
        have hres_j : restrictM (gProj m z) j = restrictM w_up j :=
          func_extM (isFuncM_restrict (mem_incTuplesM.mp (gProj_inc hm hreas.1).1).1 (subM_trans hj_sub_sk hsk_le_sm))
            (isFuncM_restrict hw_f (subM_trans hj_sub_sk hsk_sub_L))
            fun i hi => by
              have hik : i ∈ₘ k := by
                rcases mem_succOrdM.mp hj with rfl | hjk; exact hi
                exact (isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hjk i hi
              rw [appM_restrict (mem_incTuplesM.mp (gProj_inc hm hreas.1).1).1 (subM_trans hj_sub_sk hsk_le_sm) hi,
                  appM_restrict hw_f (subM_trans hj_sub_sk hsk_sub_L) hi, hg_k i hik]
        rcases mem_succOrdM.mp hj with rfl | hlt
        · rw [appM_snocSeqM_last hk_om hv_tc.1 hv_colAll, hres_j, hx_at_k]
          have hsn_eq : snocSeqM j (restrictM w_up j) (w_up ⬝ₘ j) = restrictM w_up (succOrdM j) :=
            func_extM (snocSeqM_isFuncM hk_om (isFuncM_restrict hw_f hk_sub_L) hxk_mem)
              (isFuncM_restrict hw_f hsk_sub_L) fun i hi => by
                rw [appM_restrict hw_f hsk_sub_L hi]
                rcases mem_succOrdM.mp hi with rfl | hik
                · exact appM_snocSeqM_last hk_om (isFuncM_restrict hw_f hk_sub_L) hxk_mem
                · rw [appM_snocSeqM_lt hk_om (isFuncM_restrict hw_f hk_sub_L) hxk_mem hik,
                      appM_restrict hw_f hk_sub_L hik]
          rw [hsn_eq]; exact hv0_v
        · rw [appM_snocSeqM_lt hk_om hv_tc.1 hv_colAll hlt, hres_j]
          have hxj : (xProj m z ⬝ₘ j) = (x_pre ⬝ₘ j) := by
            rw [(xProj_inc hm hreas.1).2 j (hk_le_sm j hlt), hreas.2.1 j hlt]
          rw [hxj]
          have hge := htrip_ge j hlt
          rwa [hx_eq, hv_eq] at hge
      obtain ⟨u', v_sk', tt, hu'_P, hu'_le, hv_sk'_tc, hv_sk'_ext, htt_f, htt_dec⟩ :=
        hBack.2.2.2 z u (snocSeqM k v_low v) hreas.1 hu_P hu_le hv_sk_tc hv_sk_ge
      let q := v_sk' ⬝ₘ k
      have hq_cond : IsLevyCond lam_k gam_k q := by
        have h := hv_sk'_tc.2 k (mem_succOrdM.mpr (Or.inl rfl))
        rwa [hlam_eq_gz k (mem_succOrdM.mpr (Or.inl rfl)), hg_at_k] at h
      have hv_q : v ⊆ₘ q := by
        have h := hv_sk'_ext k (mem_succOrdM.mpr (Or.inl rfl))
        rwa [appM_snocSeqM_last hk_om hv_tc.1 hv_colAll] at h
      refine ⟨q, (mem_levyColPoset_iff hlam_reg.1).mpr hq_cond, hv_q, ?_⟩
      dsimp only [Step]
      rw [hx_eq, hu_eq, hv_eq]
      let v_low' := restrictM v_sk' k
      have hv_low'_eq : snocSeqM k v_low' q = v_sk' :=
        func_extM (snocSeqM_isFuncM hk_om (isFuncM_restrict hv_sk'_tc.1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)))
          (appM_mem hv_sk'_tc.1 (mem_succOrdM.mpr (Or.inl rfl)))) hv_sk'_tc.1 fun j hj => by
            rcases mem_succOrdM.mp hj with rfl | hlt
            · exact appM_snocSeqM_last hk_om (isFuncM_restrict hv_sk'_tc.1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)))
                (appM_mem hv_sk'_tc.1 (mem_succOrdM.mpr (Or.inl rfl)))
            · rw [appM_snocSeqM_lt hk_om (isFuncM_restrict hv_sk'_tc.1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)))
                    (appM_mem hv_sk'_tc.1 (mem_succOrdM.mpr (Or.inl rfl))) hlt,
                  appM_restrict hv_sk'_tc.1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hlt]
      have hv_low'_tc : IsTailCond κ d_lam k (restrictM w_up k) v_low' := by
        refine ⟨isFuncM_restrict hv_sk'_tc.1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)), fun j hj => ?_⟩
        rw [appM_restrict hv_sk'_tc.1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hj,
            appM_restrict hw_f hk_sub_L hj, hlam_eq_rw j hj]
        have h := hv_sk'_tc.2 j (mem_succOrdM.mpr (Or.inr hj))
        rwa [hlam_eq_gz j (mem_succOrdM.mpr (Or.inr hj)), hg_k j hj] at h
      refine ⟨u', hu'_P, hu'_le, v_low', hv_low'_tc, fun j hj => ?_, tt, htt_f, ?_⟩
      · rw [appM_restrict hv_sk'_tc.1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hj]
        have h := hv_sk'_ext j (mem_succOrdM.mpr (Or.inr hj))
        rwa [appM_snocSeqM_lt hk_om hv_tc.1 hv_colAll hj] at h
      · rw [hv_low'_eq]; exact htt_dec
    obtain ⟨vStar, hvStar_P, hv0_vStar, habs⟩ :=
      closed_transfinite_absorb hℚ_cl (fun q p hq hp => ple_levyColPoset_iff hlam_reg.1 hq hp)
        hμ_card.1 hμ_lt_lam hv0_P hStep_def hStep_ex
    have hvStar_cond : IsLevyCond lam_k gam_k vStar := (mem_levyColPoset_iff hlam_reg.1).mp hvStar_P
    refine ⟨vStar, levyCond_mem_colAllM hκ hlam_reg.1 hgam_inacc hgam_κ hlam_lt_gam hvStar_cond,
            hvStar_cond, hv0_vStar, ?_⟩
    intro x_pre hx_f hx_inter u hu_P hu_le v_low hv_tc hv_ge
    let trip := opairM x_pre (opairM u v_low)
    have htrip_Low : trip ∈ₘ Low := by
      refine (mem_sepM hLow_sub_def).mpr ⟨opairM_mem_prodM.mpr ⟨(mem_sepM hXpre_def).mpr ⟨mem_funsM.mpr hx_f, hx_inter⟩,
        opairM_mem_prodM.mpr ⟨(mem_sepM hUlow_def).mpr ⟨hu_P, hu_le⟩,
          (mem_sepM hVlow_def).mpr ⟨mem_funsM.mpr hv_tc.1, hv_tc⟩⟩⟩, fun j hj => ?_⟩
      rw [fstM_opairM, sndM_opairM, sndM_opairM]; exact hv_ge j hj
    obtain ⟨idx, hidx_μ, hidx_eq⟩ := henum_bij.2 trip htrip_Low
    obtain ⟨_, q, _, hq_P, _, _, hq_vStar, hq_st⟩ := habs idx hidx_μ
    dsimp only [Step] at hq_st
    rw [hidx_eq, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at hq_st
    obtain ⟨u', hu'_P, hu'_le, v_low', hv_low'_tc, hv_low'_ext, tt, htt_f, htt_dec⟩ := hq_st
    refine ⟨u', hu'_P, hu'_le, v_low', hv_low'_tc, hv_low'_ext, tt, htt_f, fun I hI => ?_⟩
    let z := reassembleZ k rem x_pre w_up
    have hreas := reassembleZ_spec hk_om hrem_om hsum hE_ord (isFuncM_cod_mono hx_f fun a ha => (mem_interM.mp ha).1) hw_up hx_inter
    have hgz_inc : gProj m z ∈ₘ incTuplesM (succOrdM m) A_prev := by
      have h1 := (gProj_inc hm hreas.1).1
      exact mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp h1).1 hE_sub, (mem_incTuplesM.mp h1).2⟩
    have hgz_inacc : gProj m z ∈ₘ incTuplesM (succOrdM m) (inaccGtM κ) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hgz_inc).1 hA_sub, (mem_incTuplesM.mp hgz_inc).2⟩
    have hvStar_colAll : vStar ∈ₘ colAllM κ :=
      levyCond_mem_colAllM hκ hlam_reg.1 hgam_inacc hgam_κ hlam_lt_gam hvStar_cond
    have hg_k : ∀ j : M, j ∈ₘ k → (gProj m z ⬝ₘ j) = (w_up ⬝ₘ j) := fun j hj => by
      rw [(gProj_inc hm hreas.1).2 j (hk_le_sm j hj), hreas.2.2.1 j hj]
    have hg_at_k : (gProj m z ⬝ₘ k) = gam_k := by
      rw [(gProj_inc hm hreas.1).2 k hk]
      have h1 : succOrdM (doubleM k) = addM (doubleM k) (succOrdM (emptyM M)) := by
        rw [addM_succ (doubleM k) mem_omegaM_zero, addM_zero]
      have h2 : succOrdM k = addM k (succOrdM (emptyM M)) := by
        rw [addM_succ k mem_omegaM_zero, addM_zero]
      rw [h1, hreas.2.2.2 (succOrdM (emptyM M)) h1_lt_2rem, ← h2]
    have hbt_col : ∀ j : M, j ∈ₘ succOrdM m → ¬ (j ∈ₘ succOrdM k) →
        ((b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) ∈ₘ colAllM κ := fun j hj hjk => by
      have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      have hj_sub_sm : j ⊆ₘ succOrdM m := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
      have hgz_f := (mem_incTuplesM.mp (gProj_inc hm hreas.1).1).1
      have hxj_mem : (xProj m z ⬝ₘ j) ∈ₘ E := appM_mem (mem_incTuplesM.mp (xProj_inc hm hreas.1).1).1 hj
      have hγx_inc : snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) E := by
        have hres_inc : IsStrictIncSeqM j E (restrictM (gProj m z) j) :=
          ⟨isFuncM_restrict hgz_f hj_sub_sm,
           fun i₁ i₂ h₁ h₂ hlt => by
             rw [appM_restrict hgz_f hj_sub_sm h₁, appM_restrict hgz_f hj_sub_sm h₂]
             exact (mem_incTuplesM.mp (gProj_inc hm hreas.1).1).2 i₁ i₂ (hj_sub_sm i₁ h₁) (hj_sub_sm i₂ h₂) hlt⟩
        refine mem_incTuplesM.mpr (snocSeqM_strictInc hj_om hres_inc hxj_mem fun i hi => ?_)
        rw [appM_restrict hgz_f hj_sub_sm hi, (gProj_inc hm hreas.1).2 i (hj_sub_sm i hi), (xProj_inc hm hreas.1).2 j hj]
        exact (mem_incTuplesM.mp hreas.1).2 _ _
          (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) (mem_omegaM_succ hm) (hj_sub_sm i hi))
          (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
          (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) hj_om hi)
      have hγj_mem : (gProj m z ⬝ₘ j) ∈ₘ E := appM_mem hgz_f hj
      have hlt_xγ : (snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j) ⬝ₘ j) ∈ₘ (gProj m z ⬝ₘ j) := by
        rw [appM_snocSeqM_last hj_om (isFuncM_restrict hgz_f hj_sub_sm) hxj_mem,
            (xProj_inc hm hreas.1).2 j hj, (gProj_inc hm hreas.1).2 j hj]
        exact (mem_incTuplesM.mp hreas.1).2 _ _
          (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
          (succ_doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
          (mem_succOrdM.mpr (Or.inl rfl))
      have hc := (hBack.2.2.1 j hj hjk _ hγx_inc).2.2.2 _ hγj_mem hlt_xγ
      have hlam_eq : lamTail d_lam (snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) j = lamTail d_lam (gProj m z) j :=
        lamTail_eq_of_agree hj_om fun i hi => by
          rw [appM_snocSeqM_lt hj_om (isFuncM_restrict hgz_f hj_sub_sm) hxj_mem hi, appM_restrict hgz_f hj_sub_sm hi]
      rw [hlam_eq] at hc
      have hlam_reg_j := lamTail_isRegular hd_reg (mem_omegaM_succ hm) hgz_inacc hj
      have hlam_lt_j := lamTail_lt_entry (fun α hα => by
        rcases mem_ranM.mp hα with ⟨i, hi⟩
        exact hd_lt α (hE_sub α (opairM_mem_prodM.mp (hgz_f.1 _ hi)).2))
        (mem_omegaM_succ hm) hgz_inacc hj
      exact levyCond_mem_colAllM hκ hlam_reg_j.1 (hE_inacc _ hγj_mem) (hE_sub_κ _ hγj_mem) hlam_lt_j hc
    have hsn_fn := snocSeqM_isFuncM hk_om hv_low'_tc.1 hvStar_colAll
    have hsn_col : ∀ j : M, j ∈ₘ succOrdM m → j ∈ₘ succOrdM k → (snocSeqM k v_low' vStar ⬝ₘ j) ∈ₘ colAllM κ :=
      fun j _ hj => appM_mem hsn_fn hj
    have hglue_tc : IsTailCond κ d_lam (succOrdM m) (gProj m z)
        (glueTail (succOrdM k) m (snocSeqM k v_low' vStar) b_tail z) := by
      refine ⟨glueTail_isFuncM hsn_col hbt_col, fun j hj => ?_⟩
      by_cases hjsk : j ∈ₘ succOrdM k
      · rw [appM_glueTail_lt hsn_col hbt_col hj hjsk]
        have hlam_gz : lamTail d_lam (gProj m z) j = lamTail d_lam w_up j :=
          lamTail_eq_of_agree (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) fun i hi => by
            have hik : i ∈ₘ k := by
              rcases mem_succOrdM.mp hjsk with rfl | hjk; exact hi
              exact (isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hjk i hi
            exact hg_k i hik
        rw [hlam_gz]
        rcases mem_succOrdM.mp hjsk with rfl | hjk
        · rw [appM_snocSeqM_last hk_om hv_low'_tc.1 hvStar_colAll, hg_at_k]; exact hvStar_cond
        · rw [appM_snocSeqM_lt hk_om hv_low'_tc.1 hvStar_colAll hjk, hg_k j hjk]
          have h := hv_low'_tc.2 j hjk
          rw [appM_restrict hw_f hk_sub_L hjk, lamTail_eq_of_agree (omegaM_isOrdinal.1 k hk_om j hjk)
              (fun i hi => appM_restrict hw_f hk_sub_L ((isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hjk i hi))] at h
          exact h
      · rw [appM_glueTail_ge hsn_col hbt_col hj hjsk]
        have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
        have hj_sub_sm : j ⊆ₘ succOrdM m := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
        have hgz_f := (mem_incTuplesM.mp (gProj_inc hm hreas.1).1).1
        have hxj_mem : (xProj m z ⬝ₘ j) ∈ₘ E := appM_mem (mem_incTuplesM.mp (xProj_inc hm hreas.1).1).1 hj
        have hγx_inc : snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) E := by
          have hres_inc : IsStrictIncSeqM j E (restrictM (gProj m z) j) :=
            ⟨isFuncM_restrict hgz_f hj_sub_sm,
             fun i₁ i₂ h₁ h₂ hlt => by
               rw [appM_restrict hgz_f hj_sub_sm h₁, appM_restrict hgz_f hj_sub_sm h₂]
               exact (mem_incTuplesM.mp (gProj_inc hm hreas.1).1).2 i₁ i₂ (hj_sub_sm i₁ h₁) (hj_sub_sm i₂ h₂) hlt⟩
          refine mem_incTuplesM.mpr (snocSeqM_strictInc hj_om hres_inc hxj_mem fun i hi => ?_)
          rw [appM_restrict hgz_f hj_sub_sm hi, (gProj_inc hm hreas.1).2 i (hj_sub_sm i hi), (xProj_inc hm hreas.1).2 j hj]
          exact (mem_incTuplesM.mp hreas.1).2 _ _
            (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) (mem_omegaM_succ hm) (hj_sub_sm i hi))
            (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
            (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) hj_om hi)
        have hγj_mem : (gProj m z ⬝ₘ j) ∈ₘ E := appM_mem hgz_f hj
        have hlt_xγ : (snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j) ⬝ₘ j) ∈ₘ (gProj m z ⬝ₘ j) := by
          rw [appM_snocSeqM_last hj_om (isFuncM_restrict hgz_f hj_sub_sm) hxj_mem,
              (xProj_inc hm hreas.1).2 j hj, (gProj_inc hm hreas.1).2 j hj]
          exact (mem_incTuplesM.mp hreas.1).2 _ _
            (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
            (succ_doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
            (mem_succOrdM.mpr (Or.inl rfl))
        have hc := (hBack.2.2.1 j hj hjsk _ hγx_inc).2.2.2 _ hγj_mem hlt_xγ
        have hlam_eq : lamTail d_lam (snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) j = lamTail d_lam (gProj m z) j :=
          lamTail_eq_of_agree hj_om fun i hi => by
            rw [appM_snocSeqM_lt hj_om (isFuncM_restrict hgz_f hj_sub_sm) hxj_mem hi, appM_restrict hgz_f hj_sub_sm hi]
        rwa [hlam_eq] at hc
    refine hDecM_down (gProj m z) (subImgM z I) u'
      (glueTail (succOrdM k) m (snocSeqM k v_low' q) b_tail z) u'
      (glueTail (succOrdM k) m (snocSeqM k v_low' vStar) b_tail z) (tt ⬝ₘ I)
      hgz_inc (htt_dec I hI) hu'_P (ℙ_base.refl u' hu'_P) hglue_tc fun j hj => ?_
    have hq_colAll : q ∈ₘ colAllM κ :=
      levyCond_mem_colAllM hκ hlam_reg.1 hgam_inacc hgam_κ hlam_lt_gam ((mem_levyColPoset_iff hlam_reg.1).mp hq_P)
    have hsn_q := snocSeqM_isFuncM hk_om hv_low'_tc.1 hq_colAll
    have hsn_q_col : ∀ j : M, j ∈ₘ succOrdM m → j ∈ₘ succOrdM k → (snocSeqM k v_low' q ⬝ₘ j) ∈ₘ colAllM κ :=
      fun j _ hj => appM_mem hsn_q hj
    by_cases hjsk : j ∈ₘ succOrdM k
    · rw [appM_glueTail_lt hsn_q_col hbt_col hj hjsk, appM_glueTail_lt hsn_col hbt_col hj hjsk]
      rcases mem_succOrdM.mp hjsk with rfl | hjk
      · rw [appM_snocSeqM_last hk_om hv_low'_tc.1 hq_colAll, appM_snocSeqM_last hk_om hv_low'_tc.1 hvStar_colAll]
        exact hq_vStar
      · rw [appM_snocSeqM_lt hk_om hv_low'_tc.1 hq_colAll hjk, appM_snocSeqM_lt hk_om hv_low'_tc.1 hvStar_colAll hjk]
        exact subM_refl _
    · rw [appM_glueTail_ge hsn_q_col hbt_col hj hjsk, appM_glueTail_ge hsn_col hbt_col hj hjsk]
      exact subM_refl _
  -- Step 2: Uniformly pick `vStar : M → M` with `DefFn1 M vStar` via `choiceM` on `colAllM κ`!
  have hGoodVStar_def : Def2 M GoodVStar := by
    have hc1 : Def2 M (fun w_up v => IsLevyCond (lamTail d_lam w_up k) (w_up ⬝ₘ succOrdM k) v) :=
      (def_letC k
        (def_let2 (defFn2_lamTail d_lam) 0 2
          (def_let1 (DefFn2.fix_right defFn2_appM (succOrdM k)) 0
            (Definable.reindex (g := ![3, 4, 1]) def3_isLevyCond)))).iff_of_equiv fun xs => by
        simp [Fin.snoc]
    have hc2 : Def2 M (fun w_up v => ((b_prev ⬝ₘ k) ⬝ₘ restrictM w_up (succOrdM k)) ⊆ₘ v) :=
      (def_let1 (DefFn2.fix_right defFn2_restrictM (succOrdM k)) 0
        (def_let1 (DefFn2.fix_left defFn2_appM (b_prev ⬝ₘ k)) 2
          (Definable.reindex (g := ![3, 1]) def2_subM))).iff_of_equiv fun xs => by simp [Fin.snoc]
    -- Inner universal quantification over `(x_pre, u, v_low)` on `Fin 5 → M` (`0=w_up, 1=v, 2=x_pre, 3=u, 4=v_low`)
    have hx_fn : Definable M (fun xs : Fin 5 → M => IsFuncM (xs 2) k (E ∩ₘ (xs 0 ⬝ₘ k))) :=
      (def_letC k (def_let1 (DefFn2.fix_right defFn2_appM k) 0
        (def_let1 (DefFn2.fix_left defFn2_interM E) 6
          (Definable.reindex (g := ![2, 5, 7]) def3_isFuncM)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have hx_inter : Definable M (fun xs : Fin 5 → M =>
        ∀ j : M, j ∈ₘ k → (xs 2 ⬝ₘ j) ∈ₘ (xs 0 ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (xs 0 ⬝ₘ j') ∈ₘ (xs 2 ⬝ₘ j)) := by
      have h7 : Definable M (fun xs : Fin 7 → M => xs 6 ∈ₘ xs 5 → (xs 0 ⬝ₘ xs 6) ∈ₘ (xs 2 ⬝ₘ xs 5)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 5]) Def2.mem)).imp
          ((def_let2 defFn2_appM 0 6 (def_let2 defFn2_appM 2 5 (Definable.reindex (g := ![7, 8]) Def2.mem))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
      have h6 : Definable M (fun xs : Fin 6 → M =>
          xs 5 ∈ₘ k → ((xs 2 ⬝ₘ xs 5) ∈ₘ (xs 0 ⬝ₘ xs 5) ∧ ∀ j' : M, j' ∈ₘ xs 5 → (xs 0 ⬝ₘ j') ∈ₘ (xs 2 ⬝ₘ xs 5))) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5]) (Def1.mem_const k))).imp
          (((def_let2 defFn2_appM 2 5 (def_let2 defFn2_appM 0 5 (Definable.reindex (g := ![6, 7]) Def2.mem))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
            ((Definable.all h7).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))
      exact (Definable.all h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hu_ok : Definable M (fun xs : Fin 5 → M => xs 3 ∈ₘ ℙ_base.P ∧ ple ℙ_base (xs 3) u_prev) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const ℙ_base.P))).and
        ((def_letC u_prev (def_let2 defFn2_opairM 3 5 (Definable.reindex (g := ![6]) (Def1.mem_const ℙ_base.le)))).iff_of_equiv fun xs => by
          simp [Fin.snoc, ple]; rfl)
    have hv_tc : Definable M (fun xs : Fin 5 → M => IsTailCond κ d_lam k (restrictM (xs 0) k) (xs 4)) :=
      (def_letC k (def_let2 defFn2_restrictM 0 5 (Definable.reindex (g := ![5, 6, 4]) (def3_isTailCond κ d_lam)))).iff_of_equiv fun xs => by
        simp [Fin.snoc]; rfl
    have hv_ge : Definable M (fun xs : Fin 5 → M =>
        ∀ j : M, j ∈ₘ k → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (xs 0) j) (xs 2 ⬝ₘ j)) ⊆ₘ (xs 4 ⬝ₘ j)) := by
      have h6 : Definable M (fun xs : Fin 6 → M =>
          xs 5 ∈ₘ k → ((b_prev ⬝ₘ xs 5) ⬝ₘ snocSeqM (xs 5) (restrictM (xs 0) (xs 5)) (xs 2 ⬝ₘ xs 5)) ⊆ₘ (xs 4 ⬝ₘ xs 5)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5]) (Def1.mem_const k))).imp
          ((def_let2 defFn2_appM 2 5
            (def_let2 defFn2_opairM 5 6
              (def_let2 defFn2_restrictM 0 5
                (def_let2 defFn2_insertM 7 8
                  (def_let1 (DefFn2.fix_left defFn2_appM b_prev) 5
                    (def_let2 defFn2_appM 10 9
                      (def_let2 defFn2_appM 4 5
                        (Definable.reindex (g := ![11, 12]) def2_subM)))))))).iff_of_equiv fun xs => by
            simp [Fin.snoc, snocSeqM]; rfl)
      exact (Definable.all h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hbody5 : Definable M (fun xs : Fin 5 → M =>
        IsFuncM (xs 2) k (E ∩ₘ (xs 0 ⬝ₘ k)) →
        (∀ j : M, j ∈ₘ k → (xs 2 ⬝ₘ j) ∈ₘ (xs 0 ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (xs 0 ⬝ₘ j') ∈ₘ (xs 2 ⬝ₘ j)) →
        xs 3 ∈ₘ ℙ_base.P → ple ℙ_base (xs 3) u_prev →
        IsTailCond κ d_lam k (restrictM (xs 0) k) (xs 4) →
        (∀ j : M, j ∈ₘ k → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (xs 0) j) (xs 2 ⬝ₘ j)) ⊆ₘ (xs 4 ⬝ₘ j)) →
        ∃ u' : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' (xs 3) ∧
        ∃ v_low' : M, IsTailCond κ d_lam k (restrictM (xs 0) k) v_low' ∧
          (∀ j : M, j ∈ₘ k → (xs 4 ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          ∃ tt : M, IsFuncM tt PS two ∧
            ∀ I : M, I ∈ₘ PS →
              opairM (opairM (subImgM (reassembleZ k rem (xs 2) (xs 0)) I)
                (opairM u' (glueTail (succOrdM k) m (snocSeqM k v_low' (xs 1)) b_tail (reassembleZ k rem (xs 2) (xs 0)))))
                (tt ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem (xs 2) (xs 0)))) :=
      (((hx_fn.and hx_inter).and (hu_ok.and (hv_tc.and hv_ge))).imp
        ((Definable.reindex (g := ![0, 2, 3, 4, 1]) hAbsOne_def).iff_of_equiv fun xs => by
          dsimp only [Function.comp]
          have h0 : (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) 0 = 0 := rfl
          have h1 : (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) 1 = 2 := rfl
          have h2 : (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) 2 = 3 := rfl
          have h3 : (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) 3 = 4 := rfl
          have h4 : (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) 4 = 1 := rfl
          rw [h0, h1, h2, h3, h4])).iff_of_equiv fun xs => by
        exact ⟨fun h a b c d e f => h ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩, fun h ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ => h a b c d e f⟩
    have hc3 : Def2 M (fun w_up v =>
        ∀ x_pre : M, IsFuncM x_pre k (E ∩ₘ (w_up ⬝ₘ k)) →
          (∀ j : M, j ∈ₘ k → (x_pre ⬝ₘ j) ∈ₘ (w_up ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (w_up ⬝ₘ j') ∈ₘ (x_pre ⬝ₘ j)) →
          ∀ u : M, u ∈ₘ ℙ_base.P → ple ℙ_base u u_prev →
          ∀ v_low : M, IsTailCond κ d_lam k (restrictM w_up k) v_low →
            (∀ j : M, j ∈ₘ k → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM w_up j) (x_pre ⬝ₘ j)) ⊆ₘ (v_low ⬝ₘ j)) →
            ∃ u' : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
            ∃ v_low' : M, IsTailCond κ d_lam k (restrictM w_up k) v_low' ∧
              (∀ j : M, j ∈ₘ k → (v_low ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
              ∃ tt : M, IsFuncM tt PS two ∧
                ∀ I : M, I ∈ₘ PS →
                  opairM (opairM (subImgM (reassembleZ k rem x_pre w_up) I)
                    (opairM u' (glueTail (succOrdM k) m (snocSeqM k v_low' v) b_tail (reassembleZ k rem x_pre w_up))))
                    (tt ⬝ₘ I) ∈ₘ DecM (gProj m (reassembleZ k rem x_pre w_up))) :=
      (Definable.all (Definable.all (Definable.all hbody5))).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h x hx1 hx2 u hu1 hu2 vl hvl1 hvl2 => h x u vl hx1 hx2 hu1 hu2 hvl1 hvl2,
               fun h x u vl hx1 hx2 hu1 hu2 hvl1 hvl2 => h x hx1 hx2 u hu1 hu2 vl hvl1 hvl2⟩
    exact hc1.and (hc2.and hc3)
  let famC := powersetM (colAllM κ) \ₘ singM (emptyM M)
  have hfamC_ne : ∀ S : M, S ∈ₘ famC → ∃ v : M, v ∈ₘ S := fun S hS => by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hS).2 (mem_singM.mpr (eq_emptyM_iff.mpr hno))
  obtain ⟨chC, _, hchC_mem⟩ := choiceM hfamC_ne
  let GoodSet : M → M := fun w_up => sepM (colAllM κ) (Def1.of_def2_left w_up hGoodVStar_def)
  have hGoodSet_def : DefFn1 M GoodSet := by
    have h3 : Def3 M (fun w_up S v => v ∈ₘ S ↔ v ∈ₘ colAllM κ ∧ GoodVStar w_up v) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const (colAllM κ))).and (Def3.of_def2_02 hGoodVStar_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun w_up S => by
      constructor
      · intro h; apply extM; intro v; dsimp only [GoodSet]; rw [mem_sepM]; exact (h v).symm
      · intro heq v; rw [← heq]; dsimp only [GoodSet]; exact mem_sepM _
  let vStar : M → M := fun w_up => chC ⬝ₘ GoodSet w_up
  have hvStar_def : DefFn1 M vStar := DefFn1.comp hGoodSet_def (DefFn2.fix_left defFn2_appM chC)
  have hvStar_good : ∀ w_up : M, w_up ∈ₘ incTuplesM L E → GoodVStar w_up (vStar w_up) := fun w_up hw_up => by
    obtain ⟨v, hv_col, hv_good⟩ := hex_vStar w_up hw_up
    have hS_fam : GoodSet w_up ∈ₘ famC := by
      refine mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h0 => ?_⟩
      have hv_in : v ∈ₘ GoodSet w_up := (mem_sepM _).mpr ⟨hv_col, hv_good⟩
      exact notMem_emptyM v (mem_singM.mp h0 ▸ hv_in)
    exact ((mem_sepM _).mp (hchC_mem _ hS_fam)).2
  -- Step 3: First `rowbottom_levyCond_regressive` at `r = succOrdM k ∈ₘ L` stabilizes `vStar` above `γ_k`!
  obtain ⟨E₁, hE₁_U, hE₁_sub_E, hE₁_hom⟩ :=
    rowbottom_levyCond_regressive hκ hωκ hU hE_U (subM_trans hE_sub hA_sub) hsk_om hL_om hsk_lt_L hvStar_def
      fun w_up hw_up => by
        have hg := (hvStar_good w_up hw_up).1
        have hw_f := (mem_incTuplesM.mp hw_up).1
        have hw_inc := (mem_incTuplesM.mp hw_up).2
        have hw_inacc : w_up ∈ₘ incTuplesM L (inaccGtM κ) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono hw_f hE_sub_inacc, hw_inc⟩
        have hlam_reg : IsRegularCardM (lamTail d_lam w_up k) :=
          lamTail_isRegular hd_reg hL_om hw_inacc hk_lt_L
        have hlam_lt : lamTail d_lam w_up k ∈ₘ (w_up ⬝ₘ succOrdM k) := by
          rcases omegaM_eq_zero_or_succ hk_om with rfl | ⟨k', hk'_om, hk_eq⟩
          · simpa [lamTail] using hd_lt _ (hE_sub _ (appM_mem hw_f hsk_lt_L))
          · have hlam_eq : lamTail d_lam w_up k = succCardM (w_up ⬝ₘ k') := by
              dsimp only [lamTail]; rw [hk_eq]
              have hne : succOrdM k' ≠ emptyM M := fun h => notMem_emptyM k' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
              simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hk'_om)]
            rw [hlam_eq]
            exact succCardM_mem_inacc (hE_inacc _ (appM_mem hw_f hsk_lt_L))
              (hE_inacc _ (appM_mem hw_f (hk_sub_L k' (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl))))).1.1.1
              (hw_inc k' (succOrdM k) (hk_sub_L k' (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl))) hsk_lt_L
                (mem_succOrdM.mpr (Or.inr (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl)))))
        exact ⟨lamTail d_lam w_up k, hlam_reg.1, hlam_lt, hg⟩
  -- Define `b_k` on `incTuplesM (succOrdM k) E₁` via `defFn1_of_unique` + `mkFuncM`!
  have hb_rel_def : Def2 M (fun γx y =>
      (γx ∈ₘ incTuplesM (succOrdM k) E₁ ∧ ∃ w_up : M, w_up ∈ₘ incTuplesM L E₁ ∧ restrictM w_up (succOrdM k) = γx ∧ vStar w_up = y) ∨
      (¬ (γx ∈ₘ incTuplesM (succOrdM k) E₁) ∧ y = emptyM M)) := by
    have h3 : Definable M (fun xs : Fin 3 → M =>
        xs 2 ∈ₘ incTuplesM L E₁ ∧ restrictM (xs 2) (succOrdM k) = xs 0 ∧ vStar (xs 2) = xs 1) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const (incTuplesM L E₁)))).and
        (((def_let1 (DefFn2.fix_right defFn2_restrictM (succOrdM k)) 2 (Definable.reindex (g := ![3, 0]) Def2.eq)).iff_of_equiv fun xs => by simp [Fin.snoc]).and
          ((Definable.reindex (g := ![2, 1]) hvStar_def).iff_of_equiv fun xs => by simp))
    have hpos : Def2 M (fun γx y => γx ∈ₘ incTuplesM (succOrdM k) E₁ ∧
        ∃ w_up : M, w_up ∈ₘ incTuplesM L E₁ ∧ restrictM w_up (succOrdM k) = γx ∧ vStar w_up = y) :=
      (Def2.of_def1_left (Def1.mem_const (incTuplesM (succOrdM k) E₁))).and
        ((Definable.ex h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have hneg : Def2 M (fun γx y => ¬ (γx ∈ₘ incTuplesM (succOrdM k) E₁) ∧ y = emptyM M) :=
      (Def2.of_def1_left (Def1.mem_const (incTuplesM (succOrdM k) E₁)).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M)))
    exact hpos.or hneg
  have hb_rel_uniq : ∀ γx : M, ∃! y : M,
      (γx ∈ₘ incTuplesM (succOrdM k) E₁ ∧ ∃ w_up : M, w_up ∈ₘ incTuplesM L E₁ ∧ restrictM w_up (succOrdM k) = γx ∧ vStar w_up = y) ∨
      (¬ (γx ∈ₘ incTuplesM (succOrdM k) E₁) ∧ y = emptyM M) := fun γx => by
    by_cases hγx : γx ∈ₘ incTuplesM (succOrdM k) E₁
    · obtain ⟨w₀, hw₀, hres₀⟩ := exists_incTuple_ext hκ hωκ hU hE₁_U L hL_om (succOrdM k) γx hsk_om hsk_sub_L hγx
      refine ⟨vStar w₀, Or.inl ⟨hγx, w₀, hw₀, hres₀, rfl⟩, fun y hy => ?_⟩
      rcases hy with ⟨_, w₁, hw₁, hres₁, rfl⟩ | ⟨hno, _⟩
      · refine hE₁_hom w₁ w₀ hw₁ hw₀ fun j hj => ?_
        have h1 : (w₁ ⬝ₘ j) = (γx ⬝ₘ j) := by rw [← hres₁, appM_restrict (mem_incTuplesM.mp hw₁).1 hsk_sub_L hj]
        have h2 : (w₀ ⬝ₘ j) = (γx ⬝ₘ j) := by rw [← hres₀, appM_restrict (mem_incTuplesM.mp hw₀).1 hsk_sub_L hj]
        exact h1.trans h2.symm
      · exact (hno hγx).elim
    · refine ⟨emptyM M, Or.inr ⟨hγx, rfl⟩, fun y hy => ?_⟩
      rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hγx h).elim
      · rfl
  obtain ⟨bkFn, hbkFn_def, hbkFn_spec⟩ := defFn1_of_unique hb_rel_def hb_rel_uniq
  have hbkFn_eq : ∀ w_up : M, w_up ∈ₘ incTuplesM L E₁ → bkFn (restrictM w_up (succOrdM k)) = vStar w_up := fun w_up hw_up => by
    have hγx : restrictM w_up (succOrdM k) ∈ₘ incTuplesM (succOrdM k) E₁ := by
      refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L, fun i₁ i₂ h₁ h₂ hlt => ?_⟩
      rw [appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L h₁, appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L h₂]
      exact (mem_incTuplesM.mp hw_up).2 i₁ i₂ (hsk_sub_L i₁ h₁) (hsk_sub_L i₂ h₂) hlt
    rcases hbkFn_spec _ with ⟨_, w₁, hw₁, hres₁, heq₁⟩ | ⟨hno, _⟩
    · rw [← heq₁]
      refine hE₁_hom w₁ w_up hw₁ hw_up fun j hj => ?_
      rw [← appM_restrict (mem_incTuplesM.mp hw₁).1 hsk_sub_L hj, hres₁, appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L hj]
    · exact (hno hγx).elim
  have hbkFn_cond : ∀ γx γj : M, γx ∈ₘ incTuplesM (succOrdM k) E₁ → γj ∈ₘ E₁ → (γx ⬝ₘ k) ∈ₘ γj →
      IsLevyCond (lamTail d_lam γx k) γj (bkFn γx) ∧ ((b_prev ⬝ₘ k) ⬝ₘ γx) ⊆ₘ bkFn γx := fun γx γj hγx hγj hlt => by
    have hsn_inc : snocSeqM (succOrdM k) γx γj ∈ₘ incTuplesM (succOrdM (succOrdM k)) E₁ :=
      mem_incTuplesM.mpr (snocSeqM_strictInc hsk_om (mem_incTuplesM.mp hγx) hγj fun j hj => by
        rcases mem_succOrdM.mp hj with rfl | hjk; exact hlt
        exact (hE_ord γj (hE₁_sub_E γj hγj)).1 _ hlt _
          ((mem_incTuplesM.mp hγx).2 j k hj (mem_succOrdM.mpr (Or.inl rfl)) hjk))
    have hssk_sub_L : succOrdM (succOrdM k) ⊆ₘ L := fun i hi => by
      rcases mem_succOrdM.mp hi with rfl | hlt'; exact hsk_lt_L; exact hsk_sub_L i hlt'
    obtain ⟨w_up, hw_up, hres_ssk⟩ :=
      exists_incTuple_ext hκ hωκ hU hE₁_U L hL_om (succOrdM (succOrdM k)) _ (mem_omegaM_succ hsk_om) hssk_sub_L hsn_inc
    have hres_sk : restrictM w_up (succOrdM k) = γx :=
      func_extM (isFuncM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L) (mem_incTuplesM.mp hγx).1 fun j hj => by
        rw [appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L hj,
            ← appM_restrict (mem_incTuplesM.mp hw_up).1 hssk_sub_L (mem_succOrdM.mpr (Or.inr hj)), hres_ssk,
            appM_snocSeqM_lt hsk_om (mem_incTuplesM.mp hγx).1 hγj hj]
    have hwk_eq : (w_up ⬝ₘ succOrdM k) = γj := by
      rw [← appM_restrict (mem_incTuplesM.mp hw_up).1 hssk_sub_L (mem_succOrdM.mpr (Or.inl rfl)), hres_ssk,
          appM_snocSeqM_last hsk_om (mem_incTuplesM.mp hγx).1 hγj]
    have hlam_eq : lamTail d_lam w_up k = lamTail d_lam γx k :=
      lamTail_eq_of_agree hk_om fun i hi => by
        rw [← hres_sk, appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L (mem_succOrdM.mpr (Or.inr hi))]
    have hw_E : w_up ∈ₘ incTuplesM L E :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hw_up).1 hE₁_sub_E, (mem_incTuplesM.mp hw_up).2⟩
    have hg := hvStar_good w_up hw_E
    dsimp only [GoodVStar] at hg
    rw [hlam_eq, hwk_eq, hres_sk] at hg
    have hbk : bkFn γx = vStar w_up := by rw [← hres_sk, hbkFn_eq w_up hw_up]
    rw [hbk]
    exact ⟨hg.1, hg.2.1⟩
  let b_k := mkFuncM (incTuplesM (succOrdM k) E₁) hbkFn_def
  have hb_k_mem : ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM k) E₁ → bkFn γx ∈ₘ colAllM κ := fun γx hγx => by
    obtain ⟨w_up, hw_up, hres⟩ := exists_incTuple_ext hκ hωκ hU hE₁_U L hL_om (succOrdM k) γx hsk_om hsk_sub_L hγx
    have hγj_mem : (w_up ⬝ₘ succOrdM k) ∈ₘ E₁ := appM_mem (mem_incTuplesM.mp hw_up).1 hsk_lt_L
    have hlt : (γx ⬝ₘ k) ∈ₘ (w_up ⬝ₘ succOrdM k) := by
      rw [← hres, appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L (mem_succOrdM.mpr (Or.inl rfl))]
      exact (mem_incTuplesM.mp hw_up).2 k (succOrdM k) hk_lt_L hsk_lt_L (mem_succOrdM.mpr (Or.inl rfl))
    have hc := (hbkFn_cond γx _ hγx hγj_mem hlt).1
    have hγx_inacc : γx ∈ₘ incTuplesM (succOrdM k) (inaccGtM κ) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (subM_trans hE₁_sub_E hE_sub_inacc), (mem_incTuplesM.mp hγx).2⟩
    have hlam_reg := lamTail_isRegular hd_reg hsk_om hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
    have hlam_lt : lamTail d_lam γx k ∈ₘ (w_up ⬝ₘ succOrdM k) := by
      have hlt_x := lamTail_lt_entry (fun α hα => by
        rcases mem_ranM.mp hα with ⟨i, hi⟩
        exact hd_lt α (hE_sub α (hE₁_sub_E α (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγx).1.1 _ hi)).2)))
        hsk_om hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
      exact (hE_ord _ (hE₁_sub_E _ hγj_mem)).1 _ hlt _ hlt_x
    exact levyCond_mem_colAllM hκ hlam_reg.1 (hE_inacc _ (hE₁_sub_E _ hγj_mem)) (hE_sub_κ _ (hE₁_sub_E _ hγj_mem)) hlam_lt hc
  have hb_k_fn : IsFuncM b_k (incTuplesM (succOrdM k) E₁) (colAllM κ) := isFuncM_mkFuncM hbkFn_def hb_k_mem
  have hb_k_app : ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM k) E₁ → (b_k ⬝ₘ γx) = bkFn γx := fun γx hγx =>
    appM_mkFuncM hbkFn_def hb_k_mem hγx
  -- Step 4: Second `rowbottom_levyCond_regressive` at `r = k ∈ₘ succOrdM k` stabilizes `b_k ↾ (x_k × λ_k)`!
  let Rfn : M → M := fun γx => restrictM (bkFn γx) ((γx ⬝ₘ k) ×ₘ lamTail d_lam γx k)
  have hRfn_def : DefFn1 M Rfn :=
    defFn1_comp_pair hbkFn_def
      (defFn1_comp_pair (DefFn2.fix_right defFn2_appM k) (DefFn2.fix_right (defFn2_lamTail d_lam) k) defFn2_prodM)
      defFn2_restrictM
  obtain ⟨E₂, hE₂_U, hE₂_sub_E₁, hE₂_hom⟩ :=
    rowbottom_levyCond_regressive hκ hωκ hU hE₁_U (subM_trans hE₁_sub_E hE_sub_inacc) hk_om hsk_om
      (mem_succOrdM.mpr (Or.inl rfl)) hRfn_def fun γx hγx => by
        obtain ⟨w_up, hw_up, hres⟩ := exists_incTuple_ext hκ hωκ hU hE₁_U L hL_om (succOrdM k) γx hsk_om hsk_sub_L hγx
        have hγj_mem : (w_up ⬝ₘ succOrdM k) ∈ₘ E₁ := appM_mem (mem_incTuplesM.mp hw_up).1 hsk_lt_L
        have hlt : (γx ⬝ₘ k) ∈ₘ (w_up ⬝ₘ succOrdM k) := by
          rw [← hres, appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L (mem_succOrdM.mpr (Or.inl rfl))]
          exact (mem_incTuplesM.mp hw_up).2 k (succOrdM k) hk_lt_L hsk_lt_L (mem_succOrdM.mpr (Or.inl rfl))
        have hγx_inacc : γx ∈ₘ incTuplesM (succOrdM k) (inaccGtM κ) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (subM_trans hE₁_sub_E hE_sub_inacc), (mem_incTuplesM.mp hγx).2⟩
        have hlam_reg := lamTail_isRegular hd_reg hsk_om hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
        have hlam_lt := lamTail_lt_entry (fun α hα => by
          rcases mem_ranM.mp hα with ⟨i, hi⟩
          exact hd_lt α (hE_sub α (hE₁_sub_E α (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγx).1.1 _ hi)).2)))
          hsk_om hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
        exact ⟨lamTail d_lam γx k, hlam_reg.1, hlam_lt,
          levyCond_restrict_below hlam_reg.1 (hE_inacc _ (hE₁_sub_E _ (appM_mem (mem_incTuplesM.mp hγx).1 (mem_succOrdM.mpr (Or.inl rfl)))))
            (hE_ord _ (hE₁_sub_E _ hγj_mem)) hlt (hbkFn_cond γx _ hγx hγj_mem hlt).1⟩
  -- Define `r_k` on `incTuplesM k E₂` via `defFn1_of_unique` + `mkFuncM`!
  have hr_rel_def : Def2 M (fun γp y =>
      (γp ∈ₘ incTuplesM k E₂ ∧ ∃ γx : M, γx ∈ₘ incTuplesM (succOrdM k) E₂ ∧ restrictM γx k = γp ∧ Rfn γx = y) ∨
      (¬ (γp ∈ₘ incTuplesM k E₂) ∧ y = emptyM M)) := by
    have h3 : Definable M (fun xs : Fin 3 → M =>
        xs 2 ∈ₘ incTuplesM (succOrdM k) E₂ ∧ restrictM (xs 2) k = xs 0 ∧ Rfn (xs 2) = xs 1) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const (incTuplesM (succOrdM k) E₂)))).and
        (((def_let1 (DefFn2.fix_right defFn2_restrictM k) 2 (Definable.reindex (g := ![3, 0]) Def2.eq)).iff_of_equiv fun xs => by simp [Fin.snoc]).and
          ((Definable.reindex (g := ![2, 1]) hRfn_def).iff_of_equiv fun xs => by simp))
    have hpos : Def2 M (fun γp y => γp ∈ₘ incTuplesM k E₂ ∧
        ∃ γx : M, γx ∈ₘ incTuplesM (succOrdM k) E₂ ∧ restrictM γx k = γp ∧ Rfn γx = y) :=
      (Def2.of_def1_left (Def1.mem_const (incTuplesM k E₂))).and
        ((Definable.ex h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have hneg : Def2 M (fun γp y => ¬ (γp ∈ₘ incTuplesM k E₂) ∧ y = emptyM M) :=
      (Def2.of_def1_left (Def1.mem_const (incTuplesM k E₂)).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M)))
    exact hpos.or hneg
  have hr_rel_uniq : ∀ γp : M, ∃! y : M,
      (γp ∈ₘ incTuplesM k E₂ ∧ ∃ γx : M, γx ∈ₘ incTuplesM (succOrdM k) E₂ ∧ restrictM γx k = γp ∧ Rfn γx = y) ∨
      (¬ (γp ∈ₘ incTuplesM k E₂) ∧ y = emptyM M) := fun γp => by
    by_cases hγp : γp ∈ₘ incTuplesM k E₂
    · obtain ⟨γx₀, hγx₀, hres₀⟩ := exists_incTuple_ext hκ hωκ hU hE₂_U (succOrdM k) hsk_om k γp hk_om (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hγp
      refine ⟨Rfn γx₀, Or.inl ⟨hγp, γx₀, hγx₀, hres₀, rfl⟩, fun y hy => ?_⟩
      rcases hy with ⟨_, γx₁, hγx₁, hres₁, rfl⟩ | ⟨hno, _⟩
      · refine hE₂_hom γx₁ γx₀ hγx₁ hγx₀ fun j hj => ?_
        have h1 : (γx₁ ⬝ₘ j) = (γp ⬝ₘ j) := by rw [← hres₁, appM_restrict (mem_incTuplesM.mp hγx₁).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hj]
        have h2 : (γx₀ ⬝ₘ j) = (γp ⬝ₘ j) := by rw [← hres₀, appM_restrict (mem_incTuplesM.mp hγx₀).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hj]
        exact h1.trans h2.symm
      · exact (hno hγp).elim
    · refine ⟨emptyM M, Or.inr ⟨hγp, rfl⟩, fun y hy => ?_⟩
      rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hγp h).elim
      · rfl
  obtain ⟨rkFn, hrkFn_def, hrkFn_spec⟩ := defFn1_of_unique hr_rel_def hr_rel_uniq
  let r_k := mkFuncM (incTuplesM k E₂) hrkFn_def
  have hr_k_mem : ∀ γp : M, γp ∈ₘ incTuplesM k E₂ → rkFn γp ∈ₘ colAllM κ := fun γp hγp => by
    rcases hrkFn_spec γp with ⟨_, γx, hγx, _, heq⟩ | ⟨hno, _⟩
    · rw [← heq]
      have hγx_E₁ : γx ∈ₘ incTuplesM (succOrdM k) E₁ :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hE₂_sub_E₁, (mem_incTuplesM.mp hγx).2⟩
      obtain ⟨w_up, hw_up, hres⟩ := exists_incTuple_ext hκ hωκ hU hE₁_U L hL_om (succOrdM k) γx hsk_om hsk_sub_L hγx_E₁
      have hγj_mem : (w_up ⬝ₘ succOrdM k) ∈ₘ E₁ := appM_mem (mem_incTuplesM.mp hw_up).1 hsk_lt_L
      have hlt : (γx ⬝ₘ k) ∈ₘ (w_up ⬝ₘ succOrdM k) := by
        rw [← hres, appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L (mem_succOrdM.mpr (Or.inl rfl))]
        exact (mem_incTuplesM.mp hw_up).2 k (succOrdM k) hk_lt_L hsk_lt_L (mem_succOrdM.mpr (Or.inl rfl))
      have hγx_inacc : γx ∈ₘ incTuplesM (succOrdM k) (inaccGtM κ) :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx_E₁).1 (subM_trans hE₁_sub_E hE_sub_inacc), (mem_incTuplesM.mp hγx_E₁).2⟩
      have hlam_reg := lamTail_isRegular hd_reg hsk_om hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
      have hlam_lt := lamTail_lt_entry (fun α hα => by
        rcases mem_ranM.mp hα with ⟨i, hi⟩
        exact hd_lt α (hE_sub α (hE₁_sub_E α (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγx_E₁).1.1 _ hi)).2)))
        hsk_om hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
      have hxk_E₁ : (γx ⬝ₘ k) ∈ₘ E₁ := appM_mem (mem_incTuplesM.mp hγx_E₁).1 (mem_succOrdM.mpr (Or.inl rfl))
      have hrc := levyCond_restrict_below hlam_reg.1 (hE_inacc _ (hE₁_sub_E _ hxk_E₁))
        (hE_ord _ (hE₁_sub_E _ hγj_mem)) hlt (hbkFn_cond γx _ hγx_E₁ hγj_mem hlt).1
      exact levyCond_mem_colAllM hκ hlam_reg.1 (hE_inacc _ (hE₁_sub_E _ hxk_E₁)) (hE_sub_κ _ (hE₁_sub_E _ hxk_E₁)) hlam_lt hrc
    · exact (hno hγp).elim
  have hr_k_eq : ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM k) E₂ → (r_k ⬝ₘ restrictM γx k) = Rfn γx := fun γx hγx => by
    have hγp : restrictM γx k ∈ₘ incTuplesM k E₂ := by
      refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)), fun i₁ i₂ h₁ h₂ hlt => ?_⟩
      rw [appM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) h₁,
          appM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) h₂]
      exact (mem_incTuplesM.mp hγx).2 i₁ i₂ (mem_succOrdM.mpr (Or.inr h₁)) (mem_succOrdM.mpr (Or.inr h₂)) hlt
    rw [appM_mkFuncM hrkFn_def hr_k_mem hγp]
    rcases hrkFn_spec _ with ⟨_, γx₁, hγx₁, hres₁, heq₁⟩ | ⟨hno, _⟩
    · rw [← heq₁]
      refine hE₂_hom γx₁ γx hγx₁ hγx fun j hj => ?_
      rw [← appM_restrict (mem_incTuplesM.mp hγx₁).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hj, hres₁,
          appM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hj]
    · exact (hno hγp).elim
  -- Step 5: Assemble `r_tail' := updateFnM k r_k r_tail`, `b_tail' := updateFnM k b_k b_tail` and verify `BackInv k`!
  let r_tail' := updateFnM k r_k r_tail
  let b_tail' := updateFnM k b_k b_tail
  have hE₂_sub_E : E₂ ⊆ₘ E := subM_trans hE₂_sub_E₁ hE₁_sub_E
  have hE₂_sub_A : E₂ ⊆ₘ A_prev := subM_trans hE₂_sub_E hE_sub
  refine ⟨E₂, r_tail', b_tail', hE₂_U, hE₂_sub_A, ?_, ?_⟩
  · intro j hj hjk γx hγx
    by_cases hjeq : j = k
    · subst hjeq
      rw [appM_updateFnM_eq, appM_updateFnM_eq]
      have hγx_E₁ : γx ∈ₘ incTuplesM (succOrdM j) E₁ :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hE₂_sub_E₁, (mem_incTuplesM.mp hγx).2⟩
      have hγx_A : γx ∈ₘ incTuplesM (succOrdM j) A_prev :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hE₂_sub_A, (mem_incTuplesM.mp hγx).2⟩
      obtain ⟨w_up, hw_up, hres⟩ := exists_incTuple_ext hκ hωκ hU hE₁_U L hL_om (succOrdM j) γx hsk_om hsk_sub_L hγx_E₁
      have hγj0 : (w_up ⬝ₘ succOrdM j) ∈ₘ E₁ := appM_mem (mem_incTuplesM.mp hw_up).1 hsk_lt_L
      have hlt0 : (γx ⬝ₘ j) ∈ₘ (w_up ⬝ₘ succOrdM j) := by
        rw [← hres, appM_restrict (mem_incTuplesM.mp hw_up).1 hsk_sub_L (mem_succOrdM.mpr (Or.inl rfl))]
        exact (mem_incTuplesM.mp hw_up).2 j (succOrdM j) hk_lt_L hsk_lt_L (mem_succOrdM.mpr (Or.inl rfl))
      have hbp_sub : ((b_prev ⬝ₘ j) ⬝ₘ γx) ⊆ₘ (b_k ⬝ₘ γx) := by
        rw [hb_k_app γx hγx_E₁]; exact (hbkFn_cond γx _ hγx_E₁ hγj0 hlt0).2
      have hrp_eq := (hb_prev_cond j γx _ hj hγx_A (hE_sub _ (hE₁_sub_E _ hγj0)) hlt0).2
      have hrk_eq : (r_k ⬝ₘ restrictM γx j) = restrictM (b_k ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) := by
        rw [hr_k_eq γx hγx, hb_k_app γx hγx_E₁]
      refine ⟨?_, hbp_sub, hrk_eq.symm, fun γj hγj hlt => ?_⟩
      · rw [← hrp_eq, hrk_eq]
        exact fun p hp => (mem_sepM _).mpr ⟨hbp_sub p ((mem_sepM _).mp hp).1, ((mem_sepM _).mp hp).2⟩
      · rw [hb_k_app γx hγx_E₁]
        exact (hbkFn_cond γx γj hγx_E₁ (hE₂_sub_E₁ γj hγj) hlt).1
    · rw [appM_updateFnM_ne hjeq, appM_updateFnM_ne hjeq]
      have hj_not_sk : ¬ (j ∈ₘ succOrdM k) := fun h => by
        rcases mem_succOrdM.mp h with rfl | hlt; exact hjeq rfl; exact hjk hlt
      have hγx_E : γx ∈ₘ incTuplesM (succOrdM j) E :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hE₂_sub_E, (mem_incTuplesM.mp hγx).2⟩
      have hb := hBack.2.2.1 j hj hj_not_sk γx hγx_E
      exact ⟨hb.1, hb.2.1, hb.2.2.1, fun γj hγj hlt => hb.2.2.2 γj (hE₂_sub_E γj hγj) hlt⟩
  · intro z u v_low hz hu_P hu_le hv_tc hv_ge
    let w_up := extractWup k rem z
    let x_pre := restrictM (xProj m z) k
    have hw_spec := extractWup_spec hk_om hrem_om hsum hz
    have hreas_eq : reassembleZ k rem x_pre w_up = z :=
      reassembleZ_extractWup hk_om hrem_om hm hsum (fun α hα => hE_ord α (hE₂_sub_E α hα)) hz
    have hw_E₁ : w_up ∈ₘ incTuplesM L E₁ :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hw_spec.1).1 hE₂_sub_E₁, (mem_incTuplesM.mp hw_spec.1).2⟩
    have hw_E : w_up ∈ₘ incTuplesM L E :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hw_E₁).1 hE₁_sub_E, (mem_incTuplesM.mp hw_E₁).2⟩
    have hx_inc := xProj_inc hm hz
    have hg_inc := gProj_inc hm hz
    have hw_k_eq : ∀ j : M, j ∈ₘ k → (w_up ⬝ₘ j) = (gProj m z ⬝ₘ j) := fun j hj => by
      rw [hw_spec.2.1 j hj, hg_inc.2 j (hk_le_sm j hj)]
    have hw_at_k : (w_up ⬝ₘ k) = (xProj m z ⬝ₘ k) := by
      have h1 : k = addM k (emptyM M) := (addM_zero k).symm
      conv_lhs => rw [h1]
      rw [hw_spec.2.2 (emptyM M) h0_lt_2rem, addM_zero, hx_inc.2 k hk]
    have hres_wk : restrictM w_up k = restrictM (gProj m z) k :=
      func_extM (isFuncM_restrict (mem_incTuplesM.mp hw_spec.1).1 hk_sub_L)
        (isFuncM_restrict (mem_incTuplesM.mp hg_inc.1).1 hk_le_sm) fun j hj => by
          rw [appM_restrict (mem_incTuplesM.mp hw_spec.1).1 hk_sub_L hj,
              appM_restrict (mem_incTuplesM.mp hg_inc.1).1 hk_le_sm hj, hw_k_eq j hj]
    have hx_fn : IsFuncM x_pre k (E ∩ₘ (w_up ⬝ₘ k)) := by
      have hsub : IsFuncM x_pre k E₂ := isFuncM_restrict (mem_incTuplesM.mp hx_inc.1).1 hk_le_sm
      refine ⟨fun p hp => ?_, fun j hj => ?_⟩
      · rcases mem_prodM.mp (hsub.1 p hp) with ⟨j, hj, y, hyE₂, rfl⟩
        have hy : y = (xProj m z ⬝ₘ j) := by
          have := appM_eq_of_mem hsub hp
          rw [appM_restrict (mem_incTuplesM.mp hx_inc.1).1 hk_le_sm hj] at this; exact this.symm
        exact opairM_mem_prodM.mpr ⟨hj, mem_interM.mpr ⟨hE₂_sub_E y hyE₂,
          hy ▸ hw_at_k ▸ (mem_incTuplesM.mp hx_inc.1).2 j k (hk_le_sm j hj) hk hj⟩⟩
      · obtain ⟨y, hyE₂, hp, hu⟩ := hsub.2 j hj
        have hy : y = (xProj m z ⬝ₘ j) := by
          have := appM_eq_of_mem hsub hp
          rw [appM_restrict (mem_incTuplesM.mp hx_inc.1).1 hk_le_sm hj] at this; exact this.symm
        exact ⟨y, mem_interM.mpr ⟨hE₂_sub_E y hyE₂,
          hy ▸ hw_at_k ▸ (mem_incTuplesM.mp hx_inc.1).2 j k (hk_le_sm j hj) hk hj⟩, hp, hu⟩
    have hx_inter : ∀ j : M, j ∈ₘ k → (x_pre ⬝ₘ j) ∈ₘ (w_up ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (w_up ⬝ₘ j') ∈ₘ (x_pre ⬝ₘ j) := fun j hj => by
      rw [appM_restrict (mem_incTuplesM.mp hx_inc.1).1 hk_le_sm hj, hx_inc.2 j (hk_le_sm j hj), hw_spec.2.1 j hj]
      have hjo := omegaM_isOrdinal.1 k hk_om j hj
      refine ⟨(mem_incTuplesM.mp hz).2 _ _
          (doubleM_lt_doubleM_of_lt hjo (mem_omegaM_succ hm) (hk_le_sm j hj))
          (succ_doubleM_lt_doubleM_of_lt hjo (mem_omegaM_succ hm) (hk_le_sm j hj))
          (mem_succOrdM.mpr (Or.inl rfl)), fun j' hj' => ?_⟩
      have hj'k : j' ∈ₘ k := (isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hj j' hj'
      rw [hw_spec.2.1 j' hj'k]
      exact (mem_incTuplesM.mp hz).2 _ _
        (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk_om j' hj'k) (mem_omegaM_succ hm) (hk_le_sm j' hj'k))
        (doubleM_lt_doubleM_of_lt hjo (mem_omegaM_succ hm) (hk_le_sm j hj))
        (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk_om j' hj'k) hjo hj')
    have hv_tc_rw : IsTailCond κ d_lam k (restrictM w_up k) v_low := by
      refine ⟨hv_tc.1, fun j hj => ?_⟩
      have h := hv_tc.2 j hj
      rw [appM_restrict (mem_incTuplesM.mp hw_spec.1).1 hk_sub_L hj, hw_k_eq j hj]
      have hlam_eq : lamTail d_lam (restrictM w_up k) j = lamTail d_lam (gProj m z) j :=
        lamTail_eq_of_agree (omegaM_isOrdinal.1 k hk_om j hj) fun i hi => by
          rw [appM_restrict (mem_incTuplesM.mp hw_spec.1).1 hk_sub_L ((isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hj i hi),
              hw_k_eq i ((isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hj i hi)]
      rw [hlam_eq]; exact h
    have hv_ge_rw : ∀ j : M, j ∈ₘ k → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM w_up j) (x_pre ⬝ₘ j)) ⊆ₘ (v_low ⬝ₘ j) := fun j hj => by
      have hj_sub_k := (isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hj
      have hres_j : restrictM w_up j = restrictM (gProj m z) j :=
        func_extM (isFuncM_restrict (mem_incTuplesM.mp hw_spec.1).1 (subM_trans hj_sub_k hk_sub_L))
          (isFuncM_restrict (mem_incTuplesM.mp hg_inc.1).1 (subM_trans hj_sub_k hk_le_sm)) fun i hi => by
            rw [appM_restrict (mem_incTuplesM.mp hw_spec.1).1 (subM_trans hj_sub_k hk_sub_L) hi,
                appM_restrict (mem_incTuplesM.mp hg_inc.1).1 (subM_trans hj_sub_k hk_le_sm) hi, hw_k_eq i (hj_sub_k i hi)]
      rw [hres_j, appM_restrict (mem_incTuplesM.mp hx_inc.1).1 hk_le_sm hj]
      exact hv_ge j hj
    obtain ⟨u', hu'_P, hu'_le, v_low', hv_low'_tc, hv_low'_ext, tt, htt_f, htt_dec⟩ :=
      (hvStar_good w_up hw_E).2.2 x_pre hx_fn hx_inter u hu_P hu_le v_low hv_tc_rw hv_ge_rw
    have hv_low'_tc_gz : IsTailCond κ d_lam k (gProj m z) v_low' := by
      refine ⟨hv_low'_tc.1, fun j hj => ?_⟩
      have h := hv_low'_tc.2 j hj
      rw [appM_restrict (mem_incTuplesM.mp hw_spec.1).1 hk_sub_L hj, hw_k_eq j hj] at h
      have hlam_eq : lamTail d_lam (restrictM w_up k) j = lamTail d_lam (gProj m z) j :=
        lamTail_eq_of_agree (omegaM_isOrdinal.1 k hk_om j hj) fun i hi => by
          rw [appM_restrict (mem_incTuplesM.mp hw_spec.1).1 hk_sub_L ((isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hj i hi),
              hw_k_eq i ((isOrdinalM_mem omegaM_isOrdinal hk_om).1 j hj i hi)]
      rwa [hlam_eq] at h
    -- Show `glueTail (succOrdM k) m (snocSeqM k v_low' (vStar w_up)) b_tail z = glueTail k m v_low' b_tail' z`!
    have hsn_eq : snocSeqM k (restrictM (gProj m z) k) (xProj m z ⬝ₘ k) = restrictM w_up (succOrdM k) :=
      func_extM (snocSeqM_isFuncM hk_om (isFuncM_restrict (mem_incTuplesM.mp hg_inc.1).1 hk_le_sm)
          (appM_mem (mem_incTuplesM.mp hx_inc.1).1 hk))
        (isFuncM_restrict (mem_incTuplesM.mp hw_spec.1).1 hsk_sub_L) fun i hi => by
          rw [appM_restrict (mem_incTuplesM.mp hw_spec.1).1 hsk_sub_L hi]
          rcases mem_succOrdM.mp hi with rfl | hik
          · rw [appM_snocSeqM_last hk_om (isFuncM_restrict (mem_incTuplesM.mp hg_inc.1).1 hk_le_sm)
                  (appM_mem (mem_incTuplesM.mp hx_inc.1).1 hk), hw_at_k]
          · rw [appM_snocSeqM_lt hk_om (isFuncM_restrict (mem_incTuplesM.mp hg_inc.1).1 hk_le_sm)
                  (appM_mem (mem_incTuplesM.mp hx_inc.1).1 hk) hik,
                appM_restrict (mem_incTuplesM.mp hg_inc.1).1 hk_le_sm hik, hw_k_eq i hik]
    have hres_E₁ : restrictM w_up (succOrdM k) ∈ₘ incTuplesM (succOrdM k) E₁ := by
      refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hw_E₁).1 hsk_sub_L, fun i₁ i₂ h₁ h₂ hlt => ?_⟩
      rw [appM_restrict (mem_incTuplesM.mp hw_E₁).1 hsk_sub_L h₁, appM_restrict (mem_incTuplesM.mp hw_E₁).1 hsk_sub_L h₂]
      exact (mem_incTuplesM.mp hw_E₁).2 i₁ i₂ (hsk_sub_L i₁ h₁) (hsk_sub_L i₂ h₂) hlt
    have hvStar_eq_bk : vStar w_up = (b_k ⬝ₘ snocSeqM k (restrictM (gProj m z) k) (xProj m z ⬝ₘ k)) := by
      rw [hsn_eq, hb_k_app _ hres_E₁, hbkFn_eq w_up hw_E₁]
    have hvS_col : vStar w_up ∈ₘ colAllM κ := by
      rw [hvStar_eq_bk, hsn_eq]; exact appM_mem hb_k_fn hres_E₁
    have hglue_eq : glueTail (succOrdM k) m (snocSeqM k v_low' (vStar w_up)) b_tail z =
        glueTail k m v_low' b_tail' z := by
      apply extM; intro p
      dsimp only [glueTail]; rw [mem_mkFuncM, mem_mkFuncM]
      refine exists_congr fun j => and_congr_right fun hj => ?_
      by_cases hjk : j ∈ₘ k
      · have hjsk : j ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hjk)
        simp only [hjsk, hjk, ↓reduceIte]
        rw [appM_snocSeqM_lt hk_om hv_low'_tc.1 hvS_col hjk]
      · by_cases hjeq : j = k
        · subst hjeq
          have hjsk : j ∈ₘ succOrdM j := mem_succOrdM.mpr (Or.inl rfl)
          simp only [hjsk, hjk, ↓reduceIte]
          rw [appM_snocSeqM_last hk_om hv_low'_tc.1 hvS_col, hvStar_eq_bk]
          dsimp only [b_tail']; rw [appM_updateFnM_eq]
        · have hjsk : ¬ (j ∈ₘ succOrdM k) := fun h => by
            rcases mem_succOrdM.mp h with rfl | hlt; exact hjeq rfl; exact hjk hlt
          simp only [hjsk, hjk, ↓reduceIte]
          dsimp only [b_tail']; rw [appM_updateFnM_ne hjeq]
    refine ⟨u', v_low', tt, hu'_P, hu'_le, hv_low'_tc_gz, hv_low'_ext, htt_f, fun I hI => ?_⟩
    have hdec := htt_dec I hI
    rw [hreas_eq, hglue_eq] at hdec
    exact hdec

/-! ### 4. Stage Step `koepke_stage_step` -/

/-- **Stage Step** at `m ∈ₘ ωₘ`: given `(A_prev, u_prev, r_prev, b_prev)` satisfying `hb_prev_cond`
on `succOrdM m` and a dense downward-closed head-only decision relation `DecM`, produces
`A_next ∈ₘ U` (`A_next ⊆ₘ A_prev`), `u_next ≤ u_prev`, stabilized `r_tail`, `b_tail` on `succOrdM m`,
and a single truth table `tt_next : powersetM (succOrdM m) → 2` deciding ALL `2^{m+1}` subsets
`subImgM z I` uniformly over all `z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_next`! -/
theorem koepke_stage_step {κ U d_lam m A_prev u_prev r_prev b_prev : M}
    {ℙ_base : ForcingPoset M} {DecM : M → M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hA_U : A_prev ∈ₘ U) (hA_sub : A_prev ⊆ₘ inaccGtM κ)
    (hd_reg : IsRegularCardM d_lam) (hd_lt : ∀ α : M, α ∈ₘ A_prev → d_lam ∈ₘ α)
    (hP_small : CardLtM ℙ_base.P d_lam) (hDecM_def : DefFn1 M DecM)
    (hDecM_dense : ∀ γ x_set u v : M, γ ∈ₘ incTuplesM (succOrdM m) A_prev →
      x_set ∈ₘ finSubM (γ ⬝ₘ m) → u ∈ₘ ℙ_base.P → IsTailCond κ d_lam (succOrdM m) γ v →
      ∃ u' v' c : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
        IsTailCond κ d_lam (succOrdM m) γ v' ∧
        (∀ k : M, k ∈ₘ succOrdM m → (v ⬝ₘ k) ⊆ₘ (v' ⬝ₘ k)) ∧
        c ∈ₘ natToM M 2 ∧ opairM (opairM x_set (opairM u' v')) c ∈ₘ DecM γ)
    (hDecM_down : ∀ γ x_set u v u' v' c : M, γ ∈ₘ incTuplesM (succOrdM m) A_prev →
      opairM (opairM x_set (opairM u v)) c ∈ₘ DecM γ →
      u' ∈ₘ ℙ_base.P → ple ℙ_base u' u → IsTailCond κ d_lam (succOrdM m) γ v' →
      (∀ j : M, j ∈ₘ succOrdM m → (v ⬝ₘ j) ⊆ₘ (v' ⬝ₘ j)) →
      opairM (opairM x_set (opairM u' v')) c ∈ₘ DecM γ)
    (hm : m ∈ₘ omegaM M) (hu_prev : u_prev ∈ₘ ℙ_base.P)
    (hb_prev_cond : ∀ j γx γj : M, j ∈ₘ succOrdM m → γx ∈ₘ incTuplesM (succOrdM j) A_prev →
      γj ∈ₘ A_prev → (γx ⬝ₘ j) ∈ₘ γj →
      IsLevyCond (lamTail d_lam γx j) γj ((b_prev ⬝ₘ j) ⬝ₘ γx) ∧
      restrictM ((b_prev ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j)) :
    ∃ A_next u_next r_tail b_tail tt_next : M,
      A_next ∈ₘ U ∧ A_next ⊆ₘ A_prev ∧
      u_next ∈ₘ ℙ_base.P ∧ ple ℙ_base u_next u_prev ∧
      (∀ j : M, j ∈ₘ succOrdM m →
        ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) A_next →
          ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((r_tail ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ((b_prev ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((b_tail ⬝ₘ j) ⬝ₘ γx) ∧
          restrictM ((b_tail ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_tail ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ∀ γj : M, γj ∈ₘ A_next → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((b_tail ⬝ₘ j) ⬝ₘ γx)) ∧
      IsFuncM tt_next (powersetM (succOrdM m)) (natToM M 2) ∧
      ∀ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_next →
        ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
          opairM (opairM (subImgM z I) (opairM u_next (glueTail (emptyM M) m (emptyM M) b_tail z))) (tt_next ⬝ₘ I) ∈ₘ
            DecM (gProj m z) := by
  classical
  -- Step 1: Base case `BackInv (succOrdM m)` on `A_prev` via `decideAllSubsets`!
  have hBase : ∃ E r_tail b_tail : M,
      BackInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base DecM (succOrdM m) E r_tail b_tail := by
    refine ⟨A_prev, emptyM M, emptyM M, hA_U, subM_refl A_prev,
      fun j hj hnot => (hnot hj).elim, fun z u v_low hz hu_P _ hv_tc _ => ?_⟩
    have hz_inacc : z ∈ₘ incTuplesM (doubleM (succOrdM m)) (inaccGtM κ) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz).1 hA_sub, (mem_incTuplesM.mp hz).2⟩
    have hgz_A : gProj m z ∈ₘ incTuplesM (succOrdM m) A_prev := (gProj_inc hm hz).1
    obtain ⟨u', v', tt, hu'_P, hu'_le, hv'_tc, hv'_ext, htt_f, htt_dec⟩ :=
      decideAllSubsets hm hz_inacc
        (fun x_set u₀ v₀ hx hu₀ hv₀ _ => hDecM_dense (gProj m z) x_set u₀ v₀ hgz_A hx hu₀ hv₀)
        (fun x_set u₀ v₀ u₁ v₁ c hdec hu₁ hle hv₁ hext =>
          hDecM_down (gProj m z) x_set u₀ v₀ u₁ v₁ c hgz_A hdec hu₁ hle hv₁ hext)
        hu_P hv_tc
    have hglue_id : glueTail (succOrdM m) m v' (emptyM M) z = v' :=
      func_extM (glueTail_isFuncM (fun j hj _ => appM_mem hv'_tc.1 hj) (fun j hj hnot => (hnot hj).elim))
        hv'_tc.1 fun j hj => appM_glueTail_lt (fun i hi _ => appM_mem hv'_tc.1 hi) (fun i hi hnot => (hnot hi).elim) hj hj
    refine ⟨u', v', tt, hu'_P, hu'_le, hv'_tc, hv'_ext, htt_f, fun I hI => ?_⟩
    rw [hglue_id]; exact htt_dec I hI
  -- Step 2: Downward induction from `succOrdM m` to `emptyM M`!
  obtain ⟨E₀, r_tail, b_tail, hBack0⟩ :=
    omegaM_down_ind (def1_exists_backInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base hDecM_def)
      hm hBase fun k hk ⟨E, rt, bt, hBk⟩ =>
        koepke_backward_step hκ hωκ hU hA_U hA_sub hd_reg hd_lt hP_small hDecM_def hDecM_down hm hb_prev_cond hk hBk
  -- Step 3: At `k = emptyM M`, homogenize `(u', tt)` over `E₀` using `rowbottom_fin_hom`!
  let PS := powersetM (succOrdM m)
  let two := natToM M 2
  let CodeSpace := ℙ_base.P ×ₘ funsM PS two
  have hCode_lt_κ : CardLtM CodeSpace κ := by
    have hA_ne : ∃ α : M, α ∈ₘ A_prev := nonempty_of_mem_U hU.1 hA_U
    obtain ⟨α₀, hα₀⟩ := hA_ne
    have hα₀_inacc := (mem_inaccGtM.mp (hA_sub α₀ hα₀)).2.1
    have hα₀_κ : α₀ ∈ₘ κ := (mem_inaccGtM.mp (hA_sub α₀ hα₀)).1
    have hP_lt_κ : CardLtM ℙ_base.P κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_trans hP_small.1 (cardLeM_of_subM (hα₀_inacc.1.1.1.1.1 _ (hd_lt α₀ hα₀))))
        (cardLtM_of_mem_cardinal hκ hα₀_κ)
    have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
    have hPS_fin : IsFiniteM PS := isFiniteM_powerset_omegaM (mem_omegaM_succ hm)
    have hPS_lt_κ : CardLtM PS κ := by
      have hc := isFiniteM_iff_cardM_mem_omegaM.mp hPS_fin
      obtain ⟨e, he⟩ := cardEqM_symm (cardM_cardEq PS)
      have hle : CardLeM PS (omegaM M) :=
        cardLeM_trans ⟨e, he.1⟩ (cardLeM_of_subM (omegaM_isOrdinal.1 _ hc))
      exact cardLtM_of_le_cardLtM hκ hle (cardLtM_of_mem_cardinal hκ hωκ)
    have htwo_lt_κ : CardLtM two κ :=
      cardLtM_of_mem_cardinal hκ (hκ.1.1.1 _ hωκ _ (natToM_mem_omegaM 2))
    have hfuns_sub : funsM PS two ⊆ₘ powersetM (PS ×ₘ two) := fun f hf =>
      mem_powersetM.mpr (mem_funsM.mp hf).1
    have hfuns_lt_κ : CardLtM (funsM PS two) κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_of_subM hfuns_sub)
        (cardLtM_powerset_inacc hκ_inacc (cardLtM_prod hκ hωκ hPS_lt_κ htwo_lt_κ))
    exact cardLtM_prod hκ hωκ hP_lt_κ hfuns_lt_κ
  -- For each `z ∈ₘ incTuplesM (doubleM (succOrdM m)) E₀`, pick `(u', tt) ∈ₘ CodeSpace` witnessing `hBack0`!
  have hGoodCode_def : Def2 M (fun z p =>
      fstM p ∈ₘ ℙ_base.P ∧ ple ℙ_base (fstM p) u_prev ∧ IsFuncM (sndM p) PS two ∧
      ∀ I : M, I ∈ₘ PS →
        opairM (opairM (subImgM z I) (opairM (fstM p) (glueTail (emptyM M) m (emptyM M) b_tail z)))
          (sndM p ⬝ₘ I) ∈ₘ DecM (gProj m z)) := by
    have hglue0 := defFn2_glueTail (emptyM M) m b_tail
    have h3 : Definable M (fun xs : Fin 3 → M =>
        xs 2 ∈ₘ PS →
          opairM (opairM (subImgM (xs 0) (xs 2)) (opairM (fstM (xs 1)) (glueTail (emptyM M) m (emptyM M) b_tail (xs 0))))
            (sndM (xs 1) ⬝ₘ xs 2) ∈ₘ DecM (gProj m (xs 0))) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const PS))).imp
        ((def_let2 defFn2_subImgM 0 2                          -- 3  = subImgM z I
          (def_let1 defFn1_fstM 1                              -- 4  = fstM p
            (def_letC (emptyM M)                               -- 5  = emptyM M
              (def_let2 hglue0 5 0                             -- 6  = glueTail 0 m 0 b_tail z
                (def_let2 defFn2_opairM 4 6                    -- 7  = opairM (fstM p) glue
                  (def_let2 defFn2_opairM 3 7                  -- 8  = opairM subImg (...)
                    (def_let1 defFn1_sndM 1                    -- 9  = sndM p
                      (def_let2 defFn2_appM 9 2                -- 10 = sndM p ⬝ₘ I
                        (def_let2 defFn2_opairM 8 10           -- 11 = opairM (...) (sndM p ⬝ₘ I)
                          (def_let1 (defFn1_gProj m) 0         -- 12 = gProj m z
                            (def_let1 hDecM_def 12             -- 13 = DecM (gProj m z)
                              (Definable.reindex (g := ![11, 13]) Def2.mem)))))))))))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl)
    have hc1 : Def2 M (fun _ p => fstM p ∈ₘ ℙ_base.P) :=
      Def2.of_def1_right (Def1.comp_fn defFn1_fstM (Def1.mem_const ℙ_base.P))
    have hc2 : Def2 M (fun _ p => ple ℙ_base (fstM p) u_prev) :=
      Def2.of_def1_right ((def_let1 defFn1_fstM 0 (def_letC u_prev
        (def_let2 defFn2_opairM 1 2 (Definable.reindex (g := ![3]) (Def1.mem_const ℙ_base.le))))).iff_of_equiv fun xs => by
        simp [Fin.snoc, ple])
    have hc3 : Def2 M (fun _ p => IsFuncM (sndM p) PS two) :=
      Def2.of_def1_right ((def_let1 defFn1_sndM 0 (def_letC PS (def_letC two
        (Definable.reindex (g := ![1, 2, 3]) def3_isFuncM)))).iff_of_equiv fun xs => by simp [Fin.snoc])
    exact hc1.and (hc2.and (hc3.and ((Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)))
  let famCode := powersetM CodeSpace \ₘ singM (emptyM M)
  have hfamCode_ne : ∀ S : M, S ∈ₘ famCode → ∃ p : M, p ∈ₘ S := fun S hS => by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hS).2 (mem_singM.mpr (eq_emptyM_iff.mpr hno))
  obtain ⟨chCode, _, hchCode_mem⟩ := choiceM hfamCode_ne
  -- Fix a default element `p_def ∈ₘ CodeSpace` so `cFn : incTuplesM (2(m+1)) κ → CodeSpace` is total!
  have hCode_ne : ∃ p : M, p ∈ₘ CodeSpace := by
    have h0_two : emptyM M ∈ₘ two := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
    have hconst_fn : IsFuncM (mkFuncM PS (DefFn1.const (emptyM M))) PS two :=
      isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0_two
    exact ⟨opairM u_prev (mkFuncM PS (DefFn1.const (emptyM M))),
      opairM_mem_prodM.mpr ⟨hu_prev, mem_funsM.mpr hconst_fn⟩⟩
  obtain ⟨p_def, hp_def⟩ := hCode_ne
  let CodeSet : M → M := fun z => sepM CodeSpace (Def1.of_def2_left z hGoodCode_def)
  have hCodeSet_def : DefFn1 M CodeSet := by
    have h3 : Def3 M (fun z S p => p ∈ₘ S ↔ p ∈ₘ CodeSpace ∧
        fstM p ∈ₘ ℙ_base.P ∧ ple ℙ_base (fstM p) u_prev ∧ IsFuncM (sndM p) PS two ∧
        ∀ I : M, I ∈ₘ PS →
          opairM (opairM (subImgM z I) (opairM (fstM p) (glueTail (emptyM M) m (emptyM M) b_tail z)))
            (sndM p ⬝ₘ I) ∈ₘ DecM (gProj m z)) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const CodeSpace)).and (Def3.of_def2_02 hGoodCode_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun z S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [CodeSet]; rw [mem_sepM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [CodeSet]; exact mem_sepM _
  let cFn : M → M := fun z => if CodeSet z = emptyM M then p_def else chCode ⬝ₘ CodeSet z
  have hcFn_def : DefFn1 M cFn := by
    have hc0 : Def1 M (fun z => CodeSet z = emptyM M) := Def1.comp_fn hCodeSet_def (Def1.eq_const (emptyM M))
    have hb1 : Def2 M (fun z y => CodeSet z = emptyM M ∧ p_def = y) :=
      (Def2.of_def1_left hc0).and (Def2.of_def1_right ((Def1.eq_const p_def).iff_of_equiv fun _ => eq_comm))
    have hb2 : Def2 M (fun z y => (¬ CodeSet z = emptyM M) ∧ (chCode ⬝ₘ CodeSet z) = y) :=
      (Def2.of_def1_left hc0.not).and (DefFn1.comp hCodeSet_def (DefFn2.fix_left defFn2_appM chCode))
    exact (hb1.or hb2).iff_of_equiv fun z y => by
      dsimp only [cFn]
      by_cases h0 : CodeSet z = emptyM M <;> simp [h0]
  have hcFn_mem : ∀ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) κ → cFn z ∈ₘ CodeSpace := fun z _ => by
    dsimp only [cFn]
    by_cases h0 : CodeSet z = emptyM M
    · simp [h0, hp_def]
    · simp only [h0, ↓reduceIte]
      have hfam : CodeSet z ∈ₘ famCode :=
        mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => h0 (mem_singM.mp h)⟩
      exact sepM_sub _ _ (hchCode_mem _ hfam)
  let cMap := mkFuncM (incTuplesM (doubleM (succOrdM m)) κ) hcFn_def
  have hcMap_fn : IsFuncM cMap (incTuplesM (doubleM (succOrdM m)) κ) CodeSpace :=
    isFuncM_mkFuncM hcFn_def hcFn_mem
  obtain ⟨H, p_star, hH_U, hp_star_Code, hH_hom⟩ :=
    rowbottom_fin_hom hκ hU hCode_lt_κ (doubleM (succOrdM m)) (doubleM_mem_omegaM (mem_omegaM_succ hm)) cMap hcMap_fn
  let A_next := E₀ ∩ₘ H
  have hA_next_U : A_next ∈ₘ U := inter_mem_U hκ hU.1 hBack0.1 hH_U
  have hA_next_sub_E₀ : A_next ⊆ₘ E₀ := fun x hx => (mem_interM.mp hx).1
  have hA_next_sub_H : A_next ⊆ₘ H := fun x hx => (mem_interM.mp hx).2
  have hA_next_sub_κ : A_next ⊆ₘ κ := fun x hx =>
    (mem_inaccGtM.mp (hA_sub x (hBack0.2.1 x (hA_next_sub_E₀ x hx)))).1
  -- Pick one witness `z₀ ∈ₘ incTuplesM (doubleM (succOrdM m)) A_next` to certify `p_star`!
  have hEmpty_inc : emptyM M ∈ₘ incTuplesM (emptyM M) A_next :=
    mem_incTuplesM.mpr ⟨⟨fun p hp => (notMem_emptyM p hp).elim, fun x hx => (notMem_emptyM x hx).elim⟩,
      fun i _ hi => (notMem_emptyM i hi).elim⟩
  obtain ⟨z₀, hz₀_An, _⟩ := exists_incTuple_ext hκ hωκ hU hA_next_U (doubleM (succOrdM m))
    (doubleM_mem_omegaM (mem_omegaM_succ hm)) (emptyM M) (emptyM M) mem_omegaM_zero (emptyM_sub _) hEmpty_inc
  have hz₀_E₀ : z₀ ∈ₘ incTuplesM (doubleM (succOrdM m)) E₀ :=
    mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz₀_An).1 hA_next_sub_E₀, (mem_incTuplesM.mp hz₀_An).2⟩
  have hz₀_H : z₀ ∈ₘ incTuplesM (doubleM (succOrdM m)) H :=
    mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz₀_An).1 hA_next_sub_H, (mem_incTuplesM.mp hz₀_An).2⟩
  have hz₀_κ : z₀ ∈ₘ incTuplesM (doubleM (succOrdM m)) κ :=
    mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz₀_An).1 hA_next_sub_κ, (mem_incTuplesM.mp hz₀_An).2⟩
  have hCodeSet_ne : ∀ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) E₀ → CodeSet z ≠ emptyM M := fun z hz h0 => by
    have hv0_tc : IsTailCond κ d_lam (emptyM M) (gProj m z) (emptyM M) :=
      ⟨⟨fun p hp => (notMem_emptyM p hp).elim, fun x hx => (notMem_emptyM x hx).elim⟩,
       fun j hj => (notMem_emptyM j hj).elim⟩
    obtain ⟨u', v', tt, hu'_P, hu'_le, hv'_tc, _, htt_f, htt_dec⟩ :=
      hBack0.2.2.2 z u_prev (emptyM M) hz hu_prev (ℙ_base.refl u_prev hu_prev) hv0_tc (fun j hj => (notMem_emptyM j hj).elim)
    have hv'_eq : v' = emptyM M := extM fun p => ⟨fun hp => by
      rcases mem_prodM.mp (hv'_tc.1.1 p hp) with ⟨a, ha, _⟩; exact (notMem_emptyM a ha).elim,
      fun hp => (notMem_emptyM p hp).elim⟩
    rw [hv'_eq] at htt_dec
    have hmem : opairM u' tt ∈ₘ CodeSet z := by
      refine (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hu'_P, mem_funsM.mpr htt_f⟩, ?_⟩
      simp only [fstM_opairM, sndM_opairM]
      exact ⟨hu'_P, hu'_le, htt_f, htt_dec⟩
    exact notMem_emptyM _ (h0 ▸ hmem)
  have hp_star_good : ∀ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_next →
      fstM p_star ∈ₘ ℙ_base.P ∧ ple ℙ_base (fstM p_star) u_prev ∧ IsFuncM (sndM p_star) PS two ∧
      ∀ I : M, I ∈ₘ PS →
        opairM (opairM (subImgM z I) (opairM (fstM p_star) (glueTail (emptyM M) m (emptyM M) b_tail z)))
          (sndM p_star ⬝ₘ I) ∈ₘ DecM (gProj m z) := fun z hz => by
    have hz_E₀ : z ∈ₘ incTuplesM (doubleM (succOrdM m)) E₀ :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz).1 hA_next_sub_E₀, (mem_incTuplesM.mp hz).2⟩
    have hz_H : z ∈ₘ incTuplesM (doubleM (succOrdM m)) H :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz).1 hA_next_sub_H, (mem_incTuplesM.mp hz).2⟩
    have hz_κ : z ∈ₘ incTuplesM (doubleM (succOrdM m)) κ :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz).1 hA_next_sub_κ, (mem_incTuplesM.mp hz).2⟩
    have hceq : cFn z = p_star := by
      rw [← appM_mkFuncM hcFn_def hcFn_mem hz_κ]; exact hH_hom z hz_H
    have hne0 := hCodeSet_ne z hz_E₀
    have hfam : CodeSet z ∈ₘ famCode :=
      mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => hne0 (mem_singM.mp h)⟩
    have hch := hchCode_mem _ hfam
    have hval : cFn z = (chCode ⬝ₘ CodeSet z) := by dsimp only [cFn]; simp [hne0]
    rw [← hval, hceq] at hch
    exact ((mem_sepM _).mp hch).2
  have h0 := hp_star_good z₀ hz₀_An
  refine ⟨A_next, fstM p_star, r_tail, b_tail, sndM p_star, hA_next_U, subM_trans hA_next_sub_E₀ hBack0.2.1,
    h0.1, h0.2.1, fun j hj γx hγx => ?_, h0.2.2.1, fun z hz I hI => (hp_star_good z hz).2.2.2 I hI⟩
  have hγx_E₀ : γx ∈ₘ incTuplesM (succOrdM j) E₀ :=
    mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hA_next_sub_E₀, (mem_incTuplesM.mp hγx).2⟩
  have hb := hBack0.2.2.1 j hj (notMem_emptyM j) γx hγx_E₀
  exact ⟨hb.1, hb.2.1, hb.2.2.1, fun γj hγj hlt => hb.2.2.2 γj (hA_next_sub_E₀ γj hγj) hlt⟩

/-! ### 5. Full Ground-Model `ω`-Recursion `koepke_ground_recursion` -/

/-- A `⊆ₘ`-increasing `ωₘ`-chain of Levy conditions in `Col(lam, <γ)` (with `ωₘ ∈ₘ lam`,
`lam` regular) has its union `sUnionM` still in `Col(lam, <γ)`. -/
private lemma sUnion_omega_levyCond {lam γ F : M}
    (hlam_reg : IsRegularCardM lam) (hω_lt : omegaM M ∈ₘ lam)
    (hF_dom : IsFuncM F (omegaM M) (ranM F))
    (hF_cond : ∀ m : M, m ∈ₘ omegaM M → IsLevyCond lam γ (F ⬝ₘ m))
    (hF_mono : ∀ m₁ m₂ : M, m₁ ∈ₘ omegaM M → m₂ ∈ₘ omegaM M → m₁ ∈ₘ m₂ → (F ⬝ₘ m₁) ⊆ₘ (F ⬝ₘ m₂)) :
    IsLevyCond lam γ (sUnionM (ranM F)) := by
  let U := sUnionM (ranM F)
  have hmem_U : ∀ p : M, p ∈ₘ U ↔ ∃ m : M, m ∈ₘ omegaM M ∧ p ∈ₘ (F ⬝ₘ m) := fun p => by
    constructor
    · intro hp
      rcases mem_sUnionM.mp hp with ⟨c, hc, hpc⟩
      rcases mem_ranM.mp hc with ⟨m, hm⟩
      have hm_om : m ∈ₘ omegaM M := (opairM_mem_prodM.mp (hF_dom.1 _ hm)).1
      exact ⟨m, hm_om, (appM_eq_of_mem hF_dom hm) ▸ hpc⟩
    · rintro ⟨m, hm, hpm⟩
      exact mem_sUnionM.mpr ⟨F ⬝ₘ m, mem_ranM.mpr ⟨m, opairM_appM_mem hF_dom hm⟩, hpm⟩
  have hsub_prod : U ⊆ₘ (γ ×ₘ lam) ×ₘ γ := fun p hp => by
    rcases (hmem_U p).mp hp with ⟨m, hm, hpm⟩
    rcases mem_prodM.mp ((hF_cond m hm).1.1 p hpm) with ⟨a, ha, b, hb, rfl⟩
    exact opairM_mem_prodM.mpr ⟨(hF_cond m hm).2.1 a ha, hb⟩
  have hfn : IsFuncM U (domM U) γ := by
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · rcases (hmem_U p).mp hp with ⟨m, hm, hpm⟩
      rcases mem_prodM.mp ((hF_cond m hm).1.1 p hpm) with ⟨a, _, b, hb, rfl⟩
      exact opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨b, hp⟩, hb⟩
    · rcases mem_domM.mp ha with ⟨b, hab⟩
      rcases (hmem_U _).mp hab with ⟨m, hm, hpm⟩
      have hbγ : b ∈ₘ γ := (opairM_mem_prodM.mp ((hF_cond m hm).1.1 _ hpm)).2
      refine ⟨b, hbγ, hab, fun b' hb' => ?_⟩
      rcases (hmem_U _).mp hb' with ⟨m', hm', hpm'⟩
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal hm') with h | rfl | h
      · have h1 := hF_mono m m' hm hm' h _ hpm
        exact (appM_eq_of_mem (hF_cond m' hm').1 hpm').symm.trans (appM_eq_of_mem (hF_cond m' hm').1 h1)
      · exact (appM_eq_of_mem (hF_cond m hm).1 hpm').symm.trans (appM_eq_of_mem (hF_cond m hm).1 hpm)
      · have h1 := hF_mono m' m hm' hm h _ hpm'
        exact (appM_eq_of_mem (hF_cond m hm).1 h1).symm.trans (appM_eq_of_mem (hF_cond m hm).1 hpm)
  have hdom_sub : domM U ⊆ₘ γ ×ₘ lam := fun a ha => by
    rcases mem_domM.mp ha with ⟨b, hab⟩
    exact (opairM_mem_prodM.mp (hsub_prod _ hab)).1
  have hdom_lt : CardLtM (domM U) lam := by
    let doms := imageM (omegaM M) (DefFn1.comp (DefFn2.fix_left defFn2_appM F) defFn1_domM)
    have hdom_eq : domM U = sUnionM doms := extM fun a => by
      rw [mem_domM, mem_sUnionM]
      constructor
      · rintro ⟨b, hab⟩
        rcases (hmem_U _).mp hab with ⟨m, hm, hpm⟩
        exact ⟨domM (F ⬝ₘ m), (mem_imageM _).mpr ⟨m, hm, rfl⟩, mem_domM.mpr ⟨b, hpm⟩⟩
      · rintro ⟨D, hD, haD⟩
        rcases (mem_imageM _).mp hD with ⟨m, hm, rfl⟩
        rcases mem_domM.mp haD with ⟨b, hpm⟩
        exact ⟨b, (hmem_U _).mpr ⟨m, hm, hpm⟩⟩
    rw [hdom_eq]
    refine cardLtM_sUnion_of_regular hlam_reg ?_ fun D hD => ?_
    · exact cardLtM_of_le_cardLtM hlam_reg.1
        (cardLeM_imageM (DefFn1.comp (DefFn2.fix_left defFn2_appM F) defFn1_domM) fun _ => mem_imageM _)
        (cardLtM_of_mem_cardinal hlam_reg.1 hω_lt)
    · rcases (mem_imageM _).mp hD with ⟨m, hm, rfl⟩
      exact (hF_cond m hm).2.2.1
  have hreg_val : ∀ α β : M, opairM α β ∈ₘ domM U →
      (α = emptyM M ∧ (U ⬝ₘ opairM α β) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (U ⬝ₘ opairM α β) ∈ₘ α) := fun α β hab => by
    rcases mem_domM.mp hab with ⟨y, hy⟩
    rcases (hmem_U _).mp hy with ⟨m, hm, hpm⟩
    have h1 : (U ⬝ₘ opairM α β) = y := appM_eq_of_mem hfn hy
    have h2 : ((F ⬝ₘ m) ⬝ₘ opairM α β) = y := appM_eq_of_mem (hF_cond m hm).1 hpm
    rw [h1, ← h2]
    exact (hF_cond m hm).2.2.2 α β (mem_domM.mpr ⟨y, hpm⟩)
  exact ⟨hfn, hdom_sub, hdom_lt, hreg_val⟩

/-- **Full Ground-Model `ω`-Recursion (Koepke §4)**: inside `M ⊨ ZFC` with normal ultrafilter `U`
on measurable `κ`, given `A_init ∈ₘ U` (`A_init ⊆ₘ inaccGtM κ`), an `ω₁`-closed poset `ℙ_base` of
size `< d_lam`, an initial condition `(u_init, r_init, b_init)`, and a dense downward-closed head-only
decision family `DecM`, produces `A_inf ∈ₘ U` (`A_inf ⊆ₘ A_init`), `u_star ≤ u_init`, stabilized
`r_star`, `b_star` on all `j ∈ₘ ωₘ`, and truth tables `tt_seq` such that for EVERY `m ∈ₘ ωₘ`,
`z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_inf`, and `I ∈ₘ powersetM (succOrdM m)`:
`opairM (opairM (subImgM z I) (opairM u_star (glueTail 0 m 0 b_star z))) ((tt_seq ⬝ₘ m) ⬝ₘ I) ∈ₘ DecM (gProj m z)`! -/
theorem koepke_ground_recursion {κ U d_lam A_init u_init r_init b_init : M}
    {ℙ_base : ForcingPoset M} {DecM : M → M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hA_U : A_init ∈ₘ U) (hA_sub : A_init ⊆ₘ inaccGtM κ)
    (hd_reg : IsRegularCardM d_lam) (hd_gt_ω : omegaM M ∈ₘ d_lam)
    (hd_lt : ∀ α : M, α ∈ₘ A_init → d_lam ∈ₘ α)
    (hP_small : CardLtM ℙ_base.P d_lam)
    (hP_closed : IsKappaClosedM ℙ_base (succCardM (omegaM M)))
    (hDecM_def : DefFn1 M DecM)
    (hDecM_dense : ∀ m γ x_set u v : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) A_init →
      x_set ∈ₘ finSubM (γ ⬝ₘ m) → u ∈ₘ ℙ_base.P → IsTailCond κ d_lam (succOrdM m) γ v →
      ∃ u' v' c : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
        IsTailCond κ d_lam (succOrdM m) γ v' ∧
        (∀ k : M, k ∈ₘ succOrdM m → (v ⬝ₘ k) ⊆ₘ (v' ⬝ₘ k)) ∧
        c ∈ₘ natToM M 2 ∧ opairM (opairM x_set (opairM u' v')) c ∈ₘ DecM γ)
    (hDecM_down : ∀ m γ x_set u v u' v' c : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) A_init →
      opairM (opairM x_set (opairM u v)) c ∈ₘ DecM γ →
      u' ∈ₘ ℙ_base.P → ple ℙ_base u' u → IsTailCond κ d_lam (succOrdM m) γ v' →
      (∀ j : M, j ∈ₘ succOrdM m → (v ⬝ₘ j) ⊆ₘ (v' ⬝ₘ j)) →
      opairM (opairM x_set (opairM u' v')) c ∈ₘ DecM γ)
    (hu_init : u_init ∈ₘ ℙ_base.P)
    (hb_init_cond : ∀ j γx γj : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A_init →
      γj ∈ₘ A_init → (γx ⬝ₘ j) ∈ₘ γj →
      IsLevyCond (lamTail d_lam γx j) γj ((b_init ⬝ₘ j) ⬝ₘ γx) ∧
      restrictM ((b_init ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_init ⬝ₘ j) ⬝ₘ restrictM γx j)) :
    ∃ A_inf u_star r_star b_star tt_seq : M,
      A_inf ∈ₘ U ∧ A_inf ⊆ₘ A_init ∧
      u_star ∈ₘ ℙ_base.P ∧ ple ℙ_base u_star u_init ∧
      (∀ j : M, j ∈ₘ omegaM M →
        ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) A_inf →
          ((r_init ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((r_star ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ((b_init ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((b_star ⬝ₘ j) ⬝ₘ γx) ∧
          restrictM ((b_star ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_star ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ∀ γj : M, γj ∈ₘ A_inf → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((b_star ⬝ₘ j) ⬝ₘ γx)) ∧
      (∀ m : M, m ∈ₘ omegaM M →
        IsFuncM (tt_seq ⬝ₘ m) (powersetM (succOrdM m)) (natToM M 2) ∧
        ∀ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_inf →
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM z I) (opairM u_star (glueTail (emptyM M) m (emptyM M) b_star z)))
              ((tt_seq ⬝ₘ m) ⬝ₘ I) ∈ₘ DecM (gProj m z)) := by
  classical
  -- Step 1: Ambient set `StateAmb` containing all normalized stage states `opairM m (opairM (opairM A u) (opairM r (opairM b tt)))`!
  let AllTup := sUnionM (imageM (omegaM M) (DefFn2.fix_right defFn2_incTuplesM A_init))
  let MapAmb := powersetM (AllTup ×ₘ colAllM κ)
  let SeqAmb := funsM (omegaM M) MapAmb
  let TTAmb := powersetM (powersetM (omegaM M) ×ₘ natToM M 2)
  let StateAmb := omegaM M ×ₘ ((U ×ₘ ℙ_base.P) ×ₘ (SeqAmb ×ₘ (SeqAmb ×ₘ TTAmb)))
  -- Normalize any function `r` on `j ∈ₘ ωₘ` to live inside `SeqAmb` by intersecting each `r ⬝ₘ j` with `AllTup ×ₘ colAllM κ`.
  have hnorm_mem : ∀ r : M, ∃ r' : M, r' ∈ₘ SeqAmb ∧
      ∀ j : M, j ∈ₘ omegaM M → (r' ⬝ₘ j) = ((r ⬝ₘ j) ∩ₘ (AllTup ×ₘ colAllM κ)) := fun r => by
    let f : M → M := fun j => (r ⬝ₘ j) ∩ₘ (AllTup ×ₘ colAllM κ)
    have hf_def : DefFn1 M f :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM r) (DefFn2.fix_right defFn2_interM (AllTup ×ₘ colAllM κ))
    have hf_in : ∀ j : M, j ∈ₘ omegaM M → f j ∈ₘ MapAmb := fun j _ =>
      mem_powersetM.mpr fun p hp => (mem_interM.mp hp).2
    refine ⟨mkFuncM (omegaM M) hf_def, mem_funsM.mpr (isFuncM_mkFuncM hf_def hf_in),
      fun j hj => appM_mkFuncM hf_def hf_in hj⟩
  -- Helper: if `g` takes values in `colAllM κ` on `incTuplesM n A` (`A ⊆ₘ A_init`), then `(g ∩ₘ (AllTup ×ₘ colAllM κ)) ⬝ₘ t = g ⬝ₘ t`!
  have happ_inter_allTup : ∀ {n A g t : M}, n ∈ₘ omegaM M → A ⊆ₘ A_init → t ∈ₘ incTuplesM n A →
      (∀ y : M, opairM t y ∈ₘ g → y ∈ₘ colAllM κ) →
      ((g ∩ₘ (AllTup ×ₘ colAllM κ)) ⬝ₘ t) = (g ⬝ₘ t) := fun {n A g t} hn hA ht hcod => by
    have ht_all : t ∈ₘ AllTup :=
      mem_sUnionM.mpr ⟨incTuplesM n A_init, (mem_imageM _).mpr ⟨n, hn, rfl⟩,
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht).1 hA, (mem_incTuplesM.mp ht).2⟩⟩
    have hpred : (fun y : M => opairM t y ∈ₘ (g ∩ₘ (AllTup ×ₘ colAllM κ))) = (fun y : M => opairM t y ∈ₘ g) := by
      funext y; apply propext
      exact ⟨fun h => (mem_interM.mp h).1,
             fun h => mem_interM.mpr ⟨h, opairM_mem_prodM.mpr ⟨ht_all, hcod y h⟩⟩⟩
    exact congrArg (fun P : M → Prop => if h : ∃ b : M, P b ∧ ∀ b' : M, P b' → b' = b then Classical.choose h else emptyM M) hpred
  -- Helper: given `A ⊆ₘ A_init`, `r_prev, b_prev` satisfying `hb_cond` on `ωₘ`, and `r_tail, b_tail` on `succOrdM m`,
  -- build normalized `r_next, b_next ∈ₘ SeqAmb` preserving `hb_cond` on ALL `j ∈ₘ ωₘ`!
  have hmerge_seq : ∀ {m A r_prev b_prev r_tail b_tail : M}, m ∈ₘ omegaM M → A ∈ₘ U → A ⊆ₘ A_init →
      (∀ j γx γj : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A → γj ∈ₘ A → (γx ⬝ₘ j) ∈ₘ γj →
        IsLevyCond (lamTail d_lam γx j) γj ((b_prev ⬝ₘ j) ⬝ₘ γx) ∧
        restrictM ((b_prev ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j)) →
      (∀ j γx : M, j ∈ₘ succOrdM m → γx ∈ₘ incTuplesM (succOrdM j) A →
        ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((r_tail ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ((b_prev ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((b_tail ⬝ₘ j) ⬝ₘ γx) ∧
        restrictM ((b_tail ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_tail ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ∀ γj : M, γj ∈ₘ A → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((b_tail ⬝ₘ j) ⬝ₘ γx)) →
      ∃ r_next b_next : M, r_next ∈ₘ SeqAmb ∧ b_next ∈ₘ SeqAmb ∧
        (∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A →
          ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((r_next ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ((b_prev ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((b_next ⬝ₘ j) ⬝ₘ γx) ∧
          restrictM ((b_next ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_next ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ∀ γj : M, γj ∈ₘ A → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((b_next ⬝ₘ j) ⬝ₘ γx)) ∧
        (∀ j γx : M, j ∈ₘ succOrdM m → γx ∈ₘ incTuplesM (succOrdM j) A →
          ((b_next ⬝ₘ j) ⬝ₘ γx) = ((b_tail ⬝ₘ j) ⬝ₘ γx)) := by
    intro m A r_prev b_prev r_tail b_tail hm hA_U' hA_sub' hprev htail
    have hA_ord : ∀ α : M, α ∈ₘ A → IsOrdinalM α := fun α hα => (mem_inaccGtM.mp (hA_sub α (hA_sub' α hα))).2.1.1.1.1.1
    have hA_inacc : ∀ α : M, α ∈ₘ A → IsStronglyInaccessibleM α := fun α hα => (mem_inaccGtM.mp (hA_sub α (hA_sub' α hα))).2.1
    have hA_κ : A ⊆ₘ κ := fun α hα => (mem_inaccGtM.mp (hA_sub α (hA_sub' α hα))).1
    -- For each `j ∈ₘ ωₘ`, define clean `r_j : incTuplesM j A → colAllM κ` and `b_j : incTuplesM (succOrdM j) A → colAllM κ`!
    let mkR : M → M := fun j =>
      if j ∈ₘ succOrdM m then
        mkFuncM (incTuplesM j A) (DefFn2.fix_left defFn2_appM (r_tail ⬝ₘ j))
      else
        mkFuncM (incTuplesM j A) (DefFn2.fix_left defFn2_appM (r_prev ⬝ₘ j))
    let mkB : M → M := fun j =>
      if j ∈ₘ succOrdM m then
        mkFuncM (incTuplesM (succOrdM j) A) (DefFn2.fix_left defFn2_appM (b_tail ⬝ₘ j))
      else
        mkFuncM (incTuplesM (succOrdM j) A) (DefFn2.fix_left defFn2_appM (b_prev ⬝ₘ j))
    have hmkR_def : DefFn1 M mkR := by
      have hmk_fn : ∀ s : M, DefFn1 M (fun j => mkFuncM (incTuplesM j A) (DefFn2.fix_left defFn2_appM (s ⬝ₘ j))) := fun s => by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            xs 3 ∈ₘ incTuplesM (xs 0) A ∧ opairM (xs 3) ((s ⬝ₘ xs 0) ⬝ₘ xs 3) = xs 2) :=
          ((def_let1 (DefFn2.fix_right defFn2_incTuplesM A) 0 (Definable.reindex (g := ![3, 4]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
            ((def_let1 (DefFn2.fix_left defFn2_appM s) 0
              (def_let2 defFn2_appM 4 3 (Definable.reindex (g := ![3, 5, 2]) defFn2_opairM))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
        have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ γp : M, γp ∈ₘ incTuplesM j A ∧ opairM γp ((s ⬝ₘ j) ⬝ₘ γp) = p) :=
          (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
        exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
          constructor
          · intro h; apply extM; intro p; rw [mem_mkFuncM]; exact (h p).symm
          · intro heq p; rw [← heq, mem_mkFuncM]
      have hc : Def1 M (fun j => j ∈ₘ succOrdM m) := Def1.mem_const (succOrdM m)
      exact (((Def2.of_def1_left hc).and (hmk_fn r_tail)).or ((Def2.of_def1_left hc.not).and (hmk_fn r_prev))).iff_of_equiv fun j y => by
        dsimp only [mkR]; by_cases h : j ∈ₘ succOrdM m <;> simp [h]
    have hmkB_def : DefFn1 M mkB := by
      have hmk_fn : ∀ s : M, DefFn1 M (fun j => mkFuncM (incTuplesM (succOrdM j) A) (DefFn2.fix_left defFn2_appM (s ⬝ₘ j))) := fun s => by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            xs 3 ∈ₘ incTuplesM (succOrdM (xs 0)) A ∧ opairM (xs 3) ((s ⬝ₘ xs 0) ⬝ₘ xs 3) = xs 2) :=
          ((def_let1 (DefFn1.comp defFn1_succOrdM (DefFn2.fix_right defFn2_incTuplesM A)) 0
            (Definable.reindex (g := ![3, 4]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
            ((def_let1 (DefFn2.fix_left defFn2_appM s) 0
              (def_let2 defFn2_appM 4 3 (Definable.reindex (g := ![3, 5, 2]) defFn2_opairM))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
        have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ γx : M, γx ∈ₘ incTuplesM (succOrdM j) A ∧ opairM γx ((s ⬝ₘ j) ⬝ₘ γx) = p) :=
          (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
        exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
          constructor
          · intro h; apply extM; intro p; rw [mem_mkFuncM]; exact (h p).symm
          · intro heq p; rw [← heq, mem_mkFuncM]
      have hc : Def1 M (fun j => j ∈ₘ succOrdM m) := Def1.mem_const (succOrdM m)
      exact (((Def2.of_def1_left hc).and (hmk_fn b_tail)).or ((Def2.of_def1_left hc.not).and (hmk_fn b_prev))).iff_of_equiv fun j y => by
        dsimp only [mkB]; by_cases h : j ∈ₘ succOrdM m <;> simp [h]
    have hmkR_in : ∀ j : M, j ∈ₘ omegaM M → mkR j ∈ₘ MapAmb := fun j hj => by
      have hcol : ∀ γp : M, γp ∈ₘ incTuplesM j A →
          ((if j ∈ₘ succOrdM m then r_tail else r_prev) ⬝ₘ j) ⬝ₘ γp ∈ₘ colAllM κ := fun γp hγp => by
        obtain ⟨γx, hγx, hres⟩ := exists_incTuple_ext hκ hωκ hU hA_U' (succOrdM j) (mem_omegaM_succ hj) j γp hj
          (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hγp
        obtain ⟨γx', hγx', hres'⟩ := exists_incTuple_ext hκ hωκ hU hA_U' (succOrdM (succOrdM j)) (mem_omegaM_succ (mem_omegaM_succ hj))
          (succOrdM j) γx (mem_omegaM_succ hj) (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hγx
        have hγj_mem : (γx' ⬝ₘ succOrdM j) ∈ₘ A := appM_mem (mem_incTuplesM.mp hγx').1 (mem_succOrdM.mpr (Or.inl rfl))
        have hlt : (γx ⬝ₘ j) ∈ₘ (γx' ⬝ₘ succOrdM j) := by
          rw [← hres', appM_restrict (mem_incTuplesM.mp hγx').1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) (mem_succOrdM.mpr (Or.inl rfl))]
          exact (mem_incTuplesM.mp hγx').2 j (succOrdM j) (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))
            (mem_succOrdM.mpr (Or.inl rfl)) (mem_succOrdM.mpr (Or.inl rfl))
        have hγx_inacc : γx ∈ₘ incTuplesM (succOrdM j) (inaccGtM κ) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (subM_trans hA_sub' hA_sub), (mem_incTuplesM.mp hγx).2⟩
        have hlam_reg := lamTail_isRegular hd_reg (mem_omegaM_succ hj) hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
        have hlam_lt := lamTail_lt_entry (fun α hα => by
          rcases mem_ranM.mp hα with ⟨i, hi⟩
          exact hd_lt α (hA_sub' α (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγx).1.1 _ hi)).2))
          (mem_omegaM_succ hj) hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
        have hxj_mem : (γx ⬝ₘ j) ∈ₘ A := appM_mem (mem_incTuplesM.mp hγx).1 (mem_succOrdM.mpr (Or.inl rfl))
        rw [← hres]
        split_ifs with hjm
        · have ht := htail j γx hjm hγx
          rw [← ht.2.2.1]
          have hrc := levyCond_restrict_below hlam_reg.1 (hA_inacc _ hxj_mem) (hA_ord _ hγj_mem) hlt (ht.2.2.2 _ hγj_mem hlt)
          exact levyCond_mem_colAllM hκ hlam_reg.1 (hA_inacc _ hxj_mem) (hA_κ _ hxj_mem) hlam_lt hrc
        · have hp := hprev j γx _ hj hγx hγj_mem hlt
          rw [← hp.2]
          have hrc := levyCond_restrict_below hlam_reg.1 (hA_inacc _ hxj_mem) (hA_ord _ hγj_mem) hlt hp.1
          exact levyCond_mem_colAllM hκ hlam_reg.1 (hA_inacc _ hxj_mem) (hA_κ _ hxj_mem) hlam_lt hrc
      refine mem_powersetM.mpr fun p hp => ?_
      dsimp only [mkR] at hp
      by_cases hjm : j ∈ₘ succOrdM m
      · simp only [hjm, ↓reduceIte] at hp
        rcases (mem_mkFuncM _).mp hp with ⟨γp, hγp, rfl⟩
        have hγp_all : γp ∈ₘ AllTup := mem_sUnionM.mpr ⟨incTuplesM j A_init, (mem_imageM _).mpr ⟨j, hj, rfl⟩,
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγp).1 hA_sub', (mem_incTuplesM.mp hγp).2⟩⟩
        have hv := hcol γp hγp; simp only [hjm, ↓reduceIte] at hv
        exact opairM_mem_prodM.mpr ⟨hγp_all, hv⟩
      · simp only [hjm, ↓reduceIte] at hp
        rcases (mem_mkFuncM _).mp hp with ⟨γp, hγp, rfl⟩
        have hγp_all : γp ∈ₘ AllTup := mem_sUnionM.mpr ⟨incTuplesM j A_init, (mem_imageM _).mpr ⟨j, hj, rfl⟩,
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγp).1 hA_sub', (mem_incTuplesM.mp hγp).2⟩⟩
        have hv := hcol γp hγp; simp only [hjm, ↓reduceIte] at hv
        exact opairM_mem_prodM.mpr ⟨hγp_all, hv⟩
    have hmkB_in : ∀ j : M, j ∈ₘ omegaM M → mkB j ∈ₘ MapAmb := fun j hj => by
      have hcol : ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) A →
          ((if j ∈ₘ succOrdM m then b_tail else b_prev) ⬝ₘ j) ⬝ₘ γx ∈ₘ colAllM κ := fun γx hγx => by
        obtain ⟨γx', hγx', hres'⟩ := exists_incTuple_ext hκ hωκ hU hA_U' (succOrdM (succOrdM j)) (mem_omegaM_succ (mem_omegaM_succ hj))
          (succOrdM j) γx (mem_omegaM_succ hj) (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hγx
        have hγj_mem : (γx' ⬝ₘ succOrdM j) ∈ₘ A := appM_mem (mem_incTuplesM.mp hγx').1 (mem_succOrdM.mpr (Or.inl rfl))
        have hlt : (γx ⬝ₘ j) ∈ₘ (γx' ⬝ₘ succOrdM j) := by
          rw [← hres', appM_restrict (mem_incTuplesM.mp hγx').1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) (mem_succOrdM.mpr (Or.inl rfl))]
          exact (mem_incTuplesM.mp hγx').2 j (succOrdM j) (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))
            (mem_succOrdM.mpr (Or.inl rfl)) (mem_succOrdM.mpr (Or.inl rfl))
        have hγx_inacc : γx ∈ₘ incTuplesM (succOrdM j) (inaccGtM κ) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (subM_trans hA_sub' hA_sub), (mem_incTuplesM.mp hγx).2⟩
        have hlam_reg := lamTail_isRegular hd_reg (mem_omegaM_succ hj) hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
        have hlam_lt_x := lamTail_lt_entry (fun α hα => by
          rcases mem_ranM.mp hα with ⟨i, hi⟩
          exact hd_lt α (hA_sub' α (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγx).1.1 _ hi)).2))
          (mem_omegaM_succ hj) hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
        have hlam_lt := (hA_ord _ hγj_mem).1 _ hlt _ hlam_lt_x
        split_ifs with hjm
        · exact levyCond_mem_colAllM hκ hlam_reg.1 (hA_inacc _ hγj_mem) (hA_κ _ hγj_mem) hlam_lt ((htail j γx hjm hγx).2.2.2 _ hγj_mem hlt)
        · exact levyCond_mem_colAllM hκ hlam_reg.1 (hA_inacc _ hγj_mem) (hA_κ _ hγj_mem) hlam_lt (hprev j γx _ hj hγx hγj_mem hlt).1
      refine mem_powersetM.mpr fun p hp => ?_
      dsimp only [mkB] at hp
      by_cases hjm : j ∈ₘ succOrdM m
      · simp only [hjm, ↓reduceIte] at hp
        rcases (mem_mkFuncM _).mp hp with ⟨γx, hγx, rfl⟩
        have hγx_all : γx ∈ₘ AllTup := mem_sUnionM.mpr ⟨incTuplesM (succOrdM j) A_init, (mem_imageM _).mpr ⟨succOrdM j, mem_omegaM_succ hj, rfl⟩,
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hA_sub', (mem_incTuplesM.mp hγx).2⟩⟩
        have hv := hcol γx hγx; simp only [hjm, ↓reduceIte] at hv
        exact opairM_mem_prodM.mpr ⟨hγx_all, hv⟩
      · simp only [hjm, ↓reduceIte] at hp
        rcases (mem_mkFuncM _).mp hp with ⟨γx, hγx, rfl⟩
        have hγx_all : γx ∈ₘ AllTup := mem_sUnionM.mpr ⟨incTuplesM (succOrdM j) A_init, (mem_imageM _).mpr ⟨succOrdM j, mem_omegaM_succ hj, rfl⟩,
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hA_sub', (mem_incTuplesM.mp hγx).2⟩⟩
        have hv := hcol γx hγx; simp only [hjm, ↓reduceIte] at hv
        exact opairM_mem_prodM.mpr ⟨hγx_all, hv⟩
    let r_next := mkFuncM (omegaM M) hmkR_def
    let b_next := mkFuncM (omegaM M) hmkB_def
    have hr_app : ∀ j γp : M, j ∈ₘ omegaM M → γp ∈ₘ incTuplesM j A →
        ((r_next ⬝ₘ j) ⬝ₘ γp) = (if j ∈ₘ succOrdM m then ((r_tail ⬝ₘ j) ⬝ₘ γp) else ((r_prev ⬝ₘ j) ⬝ₘ γp)) := fun j γp hj hγp => by
      rw [appM_mkFuncM hmkR_def hmkR_in hj]
      dsimp only [mkR]
      by_cases hjm : j ∈ₘ succOrdM m
      · simp only [hjm, ↓reduceIte]
        have hmem := hmkR_in j hj; dsimp only [mkR] at hmem; simp only [hjm, ↓reduceIte] at hmem
        exact appM_mkFuncM (DefFn2.fix_left defFn2_appM (r_tail ⬝ₘ j)) (fun x hx => (opairM_mem_prodM.mp (mem_powersetM.mp hmem _ ((mem_mkFuncM _).mpr ⟨x, hx, rfl⟩))).2) hγp
      · simp only [hjm, ↓reduceIte]
        have hmem := hmkR_in j hj; dsimp only [mkR] at hmem; simp only [hjm, ↓reduceIte] at hmem
        exact appM_mkFuncM (DefFn2.fix_left defFn2_appM (r_prev ⬝ₘ j)) (fun x hx => (opairM_mem_prodM.mp (mem_powersetM.mp hmem _ ((mem_mkFuncM _).mpr ⟨x, hx, rfl⟩))).2) hγp
    have hb_app : ∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A →
        ((b_next ⬝ₘ j) ⬝ₘ γx) = (if j ∈ₘ succOrdM m then ((b_tail ⬝ₘ j) ⬝ₘ γx) else ((b_prev ⬝ₘ j) ⬝ₘ γx)) := fun j γx hj hγx => by
      rw [appM_mkFuncM hmkB_def hmkB_in hj]
      dsimp only [mkB]
      by_cases hjm : j ∈ₘ succOrdM m
      · simp only [hjm, ↓reduceIte]
        have hmem := hmkB_in j hj; dsimp only [mkB] at hmem; simp only [hjm, ↓reduceIte] at hmem
        exact appM_mkFuncM (DefFn2.fix_left defFn2_appM (b_tail ⬝ₘ j)) (fun x hx => (opairM_mem_prodM.mp (mem_powersetM.mp hmem _ ((mem_mkFuncM _).mpr ⟨x, hx, rfl⟩))).2) hγx
      · simp only [hjm, ↓reduceIte]
        have hmem := hmkB_in j hj; dsimp only [mkB] at hmem; simp only [hjm, ↓reduceIte] at hmem
        exact appM_mkFuncM (DefFn2.fix_left defFn2_appM (b_prev ⬝ₘ j)) (fun x hx => (opairM_mem_prodM.mp (mem_powersetM.mp hmem _ ((mem_mkFuncM _).mpr ⟨x, hx, rfl⟩))).2) hγx
    refine ⟨r_next, b_next, mem_funsM.mpr (isFuncM_mkFuncM hmkR_def hmkR_in),
      mem_funsM.mpr (isFuncM_mkFuncM hmkB_def hmkB_in), fun j γx hj hγx => ?_, fun j γx hjm hγx => ?_⟩
    · have hγp : restrictM γx j ∈ₘ incTuplesM j A := by
        refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)), fun i₁ i₂ h₁ h₂ hlt => ?_⟩
        rw [appM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) h₁,
            appM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) h₂]
        exact (mem_incTuplesM.mp hγx).2 i₁ i₂ (mem_succOrdM.mpr (Or.inr h₁)) (mem_succOrdM.mpr (Or.inr h₂)) hlt
      rw [hr_app j _ hj hγp, hb_app j γx hj hγx]
      by_cases hjm : j ∈ₘ succOrdM m
      · simp only [hjm, ↓reduceIte]; exact htail j γx hjm hγx
      · simp only [hjm, ↓reduceIte]
        obtain ⟨γx', hγx', hres'⟩ := exists_incTuple_ext hκ hωκ hU hA_U' (succOrdM (succOrdM j)) (mem_omegaM_succ (mem_omegaM_succ hj))
          (succOrdM j) γx (mem_omegaM_succ hj) (fun i hi => mem_succOrdM.mpr (Or.inr hi)) hγx
        have hγj0 : (γx' ⬝ₘ succOrdM j) ∈ₘ A := appM_mem (mem_incTuplesM.mp hγx').1 (mem_succOrdM.mpr (Or.inl rfl))
        have hlt0 : (γx ⬝ₘ j) ∈ₘ (γx' ⬝ₘ succOrdM j) := by
          rw [← hres', appM_restrict (mem_incTuplesM.mp hγx').1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) (mem_succOrdM.mpr (Or.inl rfl))]
          exact (mem_incTuplesM.mp hγx').2 j (succOrdM j) (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))
            (mem_succOrdM.mpr (Or.inl rfl)) (mem_succOrdM.mpr (Or.inl rfl))
        exact ⟨subM_refl _, subM_refl _, (hprev j γx _ hj hγx hγj0 hlt0).2,
               fun γj hγj hlt => (hprev j γx γj hj hγx hγj hlt).1⟩
    · rw [hb_app j γx (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hjm) hγx]; simp [hjm]
  -- Step 2: Define the stage-transition relation `StepStage st st'` on `StateAmb × StateAmb` and run `omega_rec`!
  -- State unpacking: `st = ⟨m, ⟨⟨A, u⟩, ⟨r, ⟨b, tt⟩⟩⟩⟩`.
  let getM : M → M := fun st => fstM st
  let getA : M → M := fun st => fstM (fstM (sndM st))
  let getU : M → M := fun st => sndM (fstM (sndM st))
  let getR : M → M := fun st => fstM (sndM (sndM st))
  let getB : M → M := fun st => fstM (sndM (sndM (sndM st)))
  let getTT : M → M := fun st => sndM (sndM (sndM (sndM st)))
  have hgetM_def : DefFn1 M getM := defFn1_fstM
  have hgetA_def : DefFn1 M getA := DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_fstM) defFn1_fstM
  have hgetU_def : DefFn1 M getU := DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_fstM) defFn1_sndM
  have hgetR_def : DefFn1 M getR := DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_fstM
  have hgetB_def : DefFn1 M getB := DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_fstM
  have hgetTT_def : DefFn1 M getTT := DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_sndM
  let GoodStage : M → Prop := fun st =>
    getM st ∈ₘ omegaM M ∧ getA st ∈ₘ U ∧ getA st ⊆ₘ A_init ∧ getU st ∈ₘ ℙ_base.P ∧
    (∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA st) →
      restrictM ((getB st ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((getR st ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
      ∀ γj : M, γj ∈ₘ getA st → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((getB st ⬝ₘ j) ⬝ₘ γx)) ∧
    IsFuncM (getTT st) (powersetM (succOrdM (getM st))) (natToM M 2) ∧
    ∀ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM (getM st))) (getA st) →
      ∀ I : M, I ∈ₘ powersetM (succOrdM (getM st)) →
        opairM (opairM (subImgM z I) (opairM (getU st) (glueTail (emptyM M) (getM st) (emptyM M) (getB st) z)))
          (getTT st ⬝ₘ I) ∈ₘ DecM (gProj (getM st) z)
  let StepStage : M → M → Prop := fun st st' =>
    st' ∈ₘ StateAmb ∧
    getM st' = succOrdM (getM st) ∧
    getA st' ⊆ₘ getA st ∧
    ple ℙ_base (getU st') (getU st) ∧
    (∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA st') →
      ((getR st ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((getR st' ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
      ((getB st ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((getB st' ⬝ₘ j) ⬝ₘ γx)) ∧
    GoodStage st'
  -- Prove `Def1 M GoodStage` and `Def2 M StepStage`!
  have hGoodStage_def : Def1 M GoodStage := by
    have hp1 : Def1 M (fun st => getM st ∈ₘ omegaM M ∧ getA st ∈ₘ U ∧ getA st ⊆ₘ A_init ∧ getU st ∈ₘ ℙ_base.P) :=
      (Def1.comp_fn hgetM_def (Def1.mem_const (omegaM M))).and
        ((Def1.comp_fn hgetA_def (Def1.mem_const U)).and
          ((Def1.comp_fn hgetA_def (Def1.of_def2_right A_init def2_subM)).and
            (Def1.comp_fn hgetU_def (Def1.mem_const ℙ_base.P))))
    have hp2 : Def1 M (fun st => ∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA st) →
        restrictM ((getB st ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((getR st ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ∀ γj : M, γj ∈ₘ getA st → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((getB st ⬝ₘ j) ⬝ₘ γx)) := by
      -- 0=st, 1=j, 2=γx, 3=γj
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 3 ∈ₘ getA (xs 0) ∧ (xs 2 ⬝ₘ xs 1) ∈ₘ xs 3) →
            IsLevyCond (lamTail d_lam (xs 2) (xs 1)) (xs 3) ((getB (xs 0) ⬝ₘ xs 1) ⬝ₘ xs 2)) :=
        (((def_let1 hgetA_def 0 (Definable.reindex (g := ![3, 4]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
          ((def_let2 defFn2_appM 2 1 (Definable.reindex (g := ![4, 3]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)).imp
          ((def_let2 (defFn2_lamTail d_lam) 2 1
            (def_let1 hgetB_def 0
              (def_let2 defFn2_appM 5 1
                (def_let2 defFn2_appM 6 2
                  (Definable.reindex (g := ![4, 3, 7]) def3_isLevyCond))))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
      have h3_eq : Definable M (fun xs : Fin 3 → M =>
          restrictM ((getB (xs 0) ⬝ₘ xs 1) ⬝ₘ xs 2) ((xs 2 ⬝ₘ xs 1) ×ₘ lamTail d_lam (xs 2) (xs 1)) =
            ((getR (xs 0) ⬝ₘ xs 1) ⬝ₘ restrictM (xs 2) (xs 1))) :=
        (def_let1 hgetB_def 0
          (def_let2 defFn2_appM 3 1
            (def_let2 defFn2_appM 4 2
              (def_let2 defFn2_appM 2 1
                (def_let2 (defFn2_lamTail d_lam) 2 1
                  (def_let2 defFn2_prodM 6 7
                    (def_let2 defFn2_restrictM 5 8
                      (def_let1 hgetR_def 0
                        (def_let2 defFn2_appM 10 1
                          (def_let2 defFn2_restrictM 2 1
                            (def_let2 defFn2_appM 11 12
                              (Definable.reindex (g := ![9, 13]) Def2.eq)))))))))))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl
      have h3 : Definable M (fun xs : Fin 3 → M =>
          xs 2 ∈ₘ incTuplesM (succOrdM (xs 1)) (getA (xs 0)) →
            restrictM ((getB (xs 0) ⬝ₘ xs 1) ⬝ₘ xs 2) ((xs 2 ⬝ₘ xs 1) ×ₘ lamTail d_lam (xs 2) (xs 1)) =
              ((getR (xs 0) ⬝ₘ xs 1) ⬝ₘ restrictM (xs 2) (xs 1)) ∧
            ∀ γj : M, γj ∈ₘ getA (xs 0) → (xs 2 ⬝ₘ xs 1) ∈ₘ γj →
              IsLevyCond (lamTail d_lam (xs 2) (xs 1)) γj ((getB (xs 0) ⬝ₘ xs 1) ⬝ₘ xs 2)) :=
        ((def_let1 defFn1_succOrdM 1
          (def_let1 hgetA_def 0
            (def_let2 defFn2_incTuplesM 3 4 (Definable.reindex (g := ![2, 5]) Def2.mem)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).imp
          (h3_eq.and ((Definable.all h4).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun h g h1 h2 => h g ⟨h1, h2⟩, fun h g ⟨h1, h2⟩ => h g h1 h2⟩))
      have h2 : Def2 M (fun st j => j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA st) →
          restrictM ((getB st ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((getR st ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ∀ γj : M, γj ∈ₘ getA st → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((getB st ⬝ₘ j) ⬝ₘ γx)) :=
        (Def2.of_def1_right (Def1.mem_const (omegaM M))).imp ((Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact Def1.all_of_def2 h2
    have hp3 : Def1 M (fun st => IsFuncM (getTT st) (powersetM (succOrdM (getM st))) (natToM M 2)) :=
      (def_let1 hgetTT_def 0
        (def_let1 (DefFn1.comp hgetM_def (DefFn1.comp defFn1_succOrdM defFn1_powersetM)) 0
          (def_letC (natToM M 2) (Definable.reindex (g := ![1, 2, 3]) def3_isFuncM)))).iff_of_equiv fun xs => by
        simp [Fin.snoc]
    -- 2-variable definability of `gProj m z` and `xProj m z` in `(m, z)`:
    have hgProj2_def : DefFn2 M (gProj (M := M)) := by
      -- 0=m, 1=z, 2=S, 3=p, 4=j
      have h5 : Definable M (fun xs : Fin 5 → M =>
          xs 4 ∈ₘ succOrdM (xs 0) ∧ opairM (xs 4) (xs 1 ⬝ₘ succOrdM (doubleM (xs 4))) = xs 3) :=
        ((def_let1 defFn1_succOrdM 0 (Definable.reindex (g := ![4, 5]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
          ((def_let1 (DefFn1.comp defFn1_doubleM defFn1_succOrdM) 4
            (def_let2 defFn2_appM 1 5
              (def_let2 defFn2_opairM 4 6 (Definable.reindex (g := ![7, 3]) Def2.eq)))).iff_of_equiv fun xs => by
            simp [Fin.snoc]; rfl)
      have h4 : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ xs 2 ↔ ∃ j : M, j ∈ₘ succOrdM (xs 0) ∧ opairM j (xs 1 ⬝ₘ succOrdM (doubleM j)) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
          ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      have h3 : Def3 M (fun m z S => ∀ p : M, p ∈ₘ S ↔
          ∃ j : M, j ∈ₘ succOrdM m ∧ opairM j (z ⬝ₘ succOrdM (doubleM j)) = p) :=
        (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact h3.iff_of_equiv fun m z S => by
        constructor
        · intro h; apply extM; intro p; dsimp only [gProj]; rw [mem_mkFuncM]; exact (h p).symm
        · intro heq p; rw [← heq]; dsimp only [gProj]; exact mem_mkFuncM _
    have hxProj2_def : DefFn2 M (xProj (M := M)) := by
      -- 0=m, 1=z, 2=S, 3=p, 4=j
      have h5 : Definable M (fun xs : Fin 5 → M =>
          xs 4 ∈ₘ succOrdM (xs 0) ∧ opairM (xs 4) (xs 1 ⬝ₘ doubleM (xs 4)) = xs 3) :=
        ((def_let1 defFn1_succOrdM 0 (Definable.reindex (g := ![4, 5]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
          ((def_let1 defFn1_doubleM 4
            (def_let2 defFn2_appM 1 5
              (def_let2 defFn2_opairM 4 6 (Definable.reindex (g := ![7, 3]) Def2.eq)))).iff_of_equiv fun xs => by
            simp [Fin.snoc]; rfl)
      have h4 : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ xs 2 ↔ ∃ j : M, j ∈ₘ succOrdM (xs 0) ∧ opairM j (xs 1 ⬝ₘ doubleM j) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
          ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      have h3 : Def3 M (fun m z S => ∀ p : M, p ∈ₘ S ↔
          ∃ j : M, j ∈ₘ succOrdM m ∧ opairM j (z ⬝ₘ doubleM j) = p) :=
        (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact h3.iff_of_equiv fun m z S => by
        constructor
        · intro h; apply extM; intro p; dsimp only [xProj]; rw [mem_mkFuncM]; exact (h p).symm
        · intro heq p; rw [← heq]; dsimp only [xProj]; exact mem_mkFuncM _
    -- Definability of `glueTail (emptyM M) m (emptyM M) b z = out` in `(m, b, z, out)`!
    have hglue0_def : Definable M (fun xs : Fin 4 → M =>
        glueTail (emptyM M) (xs 0) (emptyM M) (xs 1) (xs 2) = xs 3) := by
      -- 0=m, 1=b, 2=z, 3=out, 4=p, 5=j
      have h6 : Definable M (fun xs : Fin 6 → M =>
          xs 5 ∈ₘ succOrdM (xs 0) ∧
          opairM (xs 5) ((xs 1 ⬝ₘ xs 5) ⬝ₘ snocSeqM (xs 5) (restrictM (gProj (xs 0) (xs 2)) (xs 5))
            (xProj (xs 0) (xs 2) ⬝ₘ xs 5)) = xs 4) :=
        ((def_let1 defFn1_succOrdM 0 (Definable.reindex (g := ![5, 6]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
          ((def_let2 hgProj2_def 0 2
            (def_let2 defFn2_restrictM 6 5
              (def_let2 hxProj2_def 0 2
                (def_let2 defFn2_appM 8 5
                  (def_let2 defFn2_opairM 5 9
                    (def_let2 defFn2_insertM 10 7
                      (def_let2 defFn2_appM 1 5
                        (def_let2 defFn2_appM 12 11
                          (def_let2 defFn2_opairM 5 13
                            (Definable.reindex (g := ![14, 4]) Def2.eq)))))))))).iff_of_equiv fun xs => by
            simp [Fin.snoc, snocSeqM]; rfl)
      have h5 : Definable M (fun xs : Fin 5 → M =>
          xs 4 ∈ₘ xs 3 ↔ ∃ j : M, j ∈ₘ succOrdM (xs 0) ∧
            opairM j ((xs 1 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj (xs 0) (xs 2)) j) (xProj (xs 0) (xs 2) ⬝ₘ j)) = xs 4) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 3]) Def2.mem)).iff
          ((Definable.ex h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      have hall : Definable M (fun xs : Fin 4 → M =>
          ∀ p : M, p ∈ₘ xs 3 ↔ ∃ j : M, j ∈ₘ succOrdM (xs 0) ∧
            opairM j ((xs 1 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj (xs 0) (xs 2)) j) (xProj (xs 0) (xs 2) ⬝ₘ j)) = p) :=
        (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact hall.iff_of_equiv fun xs => by
        constructor
        · intro h; apply extM; intro p; dsimp only [glueTail]; rw [mem_mkFuncM]
          refine Iff.trans ?_ (h p).symm
          exact exists_congr fun j => and_congr_right fun _ => by simp [notMem_emptyM]
        · intro heq p; rw [← heq]; dsimp only [glueTail]; rw [mem_mkFuncM]
          exact exists_congr fun j => and_congr_right fun _ => by simp [notMem_emptyM]
    have hp4 : Def1 M (fun st => ∀ z : M, z ∈ₘ incTuplesM (doubleM (succOrdM (getM st))) (getA st) →
        ∀ I : M, I ∈ₘ powersetM (succOrdM (getM st)) →
          opairM (opairM (subImgM z I) (opairM (getU st) (glueTail (emptyM M) (getM st) (emptyM M) (getB st) z)))
            (getTT st ⬝ₘ I) ∈ₘ DecM (gProj (getM st) z)) := by
      -- 0=st, 1=z, 2=I
      have h3_body : Definable M (fun xs : Fin 3 → M =>
          opairM (opairM (subImgM (xs 1) (xs 2))
            (opairM (getU (xs 0)) (glueTail (emptyM M) (getM (xs 0)) (emptyM M) (getB (xs 0)) (xs 1))))
            (getTT (xs 0) ⬝ₘ xs 2) ∈ₘ DecM (gProj (getM (xs 0)) (xs 1))) := by
        have hstep : Definable M (fun xs : Fin 7 → M =>
            -- 0=st, 1=z, 2=I, 3=m, 4=b, 5=u, 6=glue
            opairM (opairM (subImgM (xs 1) (xs 2)) (opairM (xs 5) (xs 6)))
              (getTT (xs 0) ⬝ₘ xs 2) ∈ₘ DecM (gProj (xs 3) (xs 1))) :=
          (def_let2 defFn2_subImgM 1 2                      -- 7 = subImgM z I
            (def_let2 defFn2_opairM 5 6                     -- 8 = opairM u glue
              (def_let2 defFn2_opairM 7 8                   -- 9 = opairM subImg (...)
                (def_let1 hgetTT_def 0                      -- 10 = getTT st
                  (def_let2 defFn2_appM 10 2                -- 11 = tt ⬝ₘ I
                    (def_let2 defFn2_opairM 9 11            -- 12 = opairM (...) (tt ⬝ₘ I)
                      (def_let2 hgProj2_def 3 1             -- 13 = gProj m z
                        (def_let1 hDecM_def 13              -- 14 = DecM (gProj m z)
                          (Definable.reindex (g := ![12, 14]) Def2.mem))))))))).iff_of_equiv fun xs => by
            simp [Fin.snoc]; rfl
        have h6 : Definable M (fun xs : Fin 6 → M =>
            -- 0=st, 1=z, 2=I, 3=m, 4=b, 5=u
            ∃ g : M, glueTail (emptyM M) (xs 3) (emptyM M) (xs 4) (xs 1) = g ∧
              opairM (opairM (subImgM (xs 1) (xs 2)) (opairM (xs 5) g))
                (getTT (xs 0) ⬝ₘ xs 2) ∈ₘ DecM (gProj (xs 3) (xs 1))) :=
          (Definable.ex (((Definable.reindex (g := ![3, 4, 1, 6]) hglue0_def).iff_of_equiv fun xs => by
            dsimp only [Function.comp]
            have h0 : (![3, 4, 1, 6] : Fin 4 → Fin 7) 0 = 3 := rfl
            have h1 : (![3, 4, 1, 6] : Fin 4 → Fin 7) 1 = 4 := rfl
            have h2 : (![3, 4, 1, 6] : Fin 4 → Fin 7) 2 = 1 := rfl
            have h3 : (![3, 4, 1, 6] : Fin 4 → Fin 7) 3 = 6 := rfl
            rw [h0, h1, h2, h3]).and hstep)).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (def_let1 hgetM_def 0 (def_let1 hgetB_def 0 (def_let1 hgetU_def 0 h6))).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          constructor
          · rintro ⟨g, rfl, h⟩; exact h
          · intro h; exact ⟨_, rfl, h⟩
      have h3 : Definable M (fun xs : Fin 3 → M =>
          xs 2 ∈ₘ powersetM (succOrdM (getM (xs 0))) →
            opairM (opairM (subImgM (xs 1) (xs 2))
              (opairM (getU (xs 0)) (glueTail (emptyM M) (getM (xs 0)) (emptyM M) (getB (xs 0)) (xs 1))))
              (getTT (xs 0) ⬝ₘ xs 2) ∈ₘ DecM (gProj (getM (xs 0)) (xs 1))) :=
        ((def_let1 (DefFn1.comp hgetM_def (DefFn1.comp defFn1_succOrdM defFn1_powersetM)) 0
          (Definable.reindex (g := ![2, 3]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).imp h3_body
      have h2 : Def2 M (fun st z => z ∈ₘ incTuplesM (doubleM (succOrdM (getM st))) (getA st) →
          ∀ I : M, I ∈ₘ powersetM (succOrdM (getM st)) →
            opairM (opairM (subImgM z I) (opairM (getU st) (glueTail (emptyM M) (getM st) (emptyM M) (getB st) z)))
              (getTT st ⬝ₘ I) ∈ₘ DecM (gProj (getM st) z)) :=
        ((def_let1 (DefFn1.comp hgetM_def (DefFn1.comp defFn1_succOrdM defFn1_doubleM)) 0
          (def_let1 hgetA_def 0
            (def_let2 defFn2_incTuplesM 2 3 (Definable.reindex (g := ![1, 4]) Def2.mem)))).iff_of_equiv fun xs => by
          simp [Fin.snoc]).imp ((Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact Def1.all_of_def2 h2
    exact (hp1.and (hp2.and (hp3.and hp4))).iff_of_equiv fun st => by
      dsimp only [GoodStage]; tauto
  have hStepStage_def : Def2 M StepStage := by
    have hs1 : Def2 M (fun _ st' => st' ∈ₘ StateAmb) := Def2.of_def1_right (Def1.mem_const StateAmb)
    have hs2 : Def2 M (fun st st' => getM st' = succOrdM (getM st)) :=
      (def_let1 hgetM_def 1 (def_let1 (DefFn1.comp hgetM_def defFn1_succOrdM) 0
        (Definable.reindex (g := ![2, 3]) Def2.eq))).iff_of_equiv fun xs => by simp [Fin.snoc]
    have hs3 : Def2 M (fun st st' => getA st' ⊆ₘ getA st) :=
      (def_let1 hgetA_def 1 (def_let1 hgetA_def 0 (Definable.reindex (g := ![2, 3]) def2_subM))).iff_of_equiv fun xs => by
        simp [Fin.snoc]
    have hs4 : Def2 M (fun st st' => ple ℙ_base (getU st') (getU st)) :=
      (def_let1 hgetU_def 1 (def_let1 hgetU_def 0
        (def_let2 defFn2_opairM 2 3 (Definable.reindex (g := ![4]) (Def1.mem_const ℙ_base.le))))).iff_of_equiv fun xs => by
        simp [Fin.snoc, ple]
    have hs5 : Def2 M (fun st st' => ∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA st') →
        ((getR st ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((getR st' ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ((getB st ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((getB st' ⬝ₘ j) ⬝ₘ γx)) := by
      -- 0=st, 1=st', 2=j, 3=γx
      have h4_r : Definable M (fun xs : Fin 4 → M =>
          ((getR (xs 0) ⬝ₘ xs 2) ⬝ₘ restrictM (xs 3) (xs 2)) ⊆ₘ ((getR (xs 1) ⬝ₘ xs 2) ⬝ₘ restrictM (xs 3) (xs 2))) :=
        (def_let2 defFn2_restrictM 3 2
          (def_let1 hgetR_def 0 (def_let2 defFn2_appM 5 2 (def_let2 defFn2_appM 6 4
            (def_let1 hgetR_def 1 (def_let2 defFn2_appM 8 2 (def_let2 defFn2_appM 9 4
              (Definable.reindex (g := ![7, 10]) def2_subM)))))))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h4_b : Definable M (fun xs : Fin 4 → M =>
          ((getB (xs 0) ⬝ₘ xs 2) ⬝ₘ xs 3) ⊆ₘ ((getB (xs 1) ⬝ₘ xs 2) ⬝ₘ xs 3)) :=
        (def_let1 hgetB_def 0 (def_let2 defFn2_appM 4 2 (def_let2 defFn2_appM 5 3
          (def_let1 hgetB_def 1 (def_let2 defFn2_appM 7 2 (def_let2 defFn2_appM 8 3
            (Definable.reindex (g := ![6, 9]) def2_subM))))))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ incTuplesM (succOrdM (xs 2)) (getA (xs 1)) →
            ((getR (xs 0) ⬝ₘ xs 2) ⬝ₘ restrictM (xs 3) (xs 2)) ⊆ₘ ((getR (xs 1) ⬝ₘ xs 2) ⬝ₘ restrictM (xs 3) (xs 2)) ∧
            ((getB (xs 0) ⬝ₘ xs 2) ⬝ₘ xs 3) ⊆ₘ ((getB (xs 1) ⬝ₘ xs 2) ⬝ₘ xs 3)) :=
        ((def_let1 defFn1_succOrdM 2 (def_let1 hgetA_def 1
          (def_let2 defFn2_incTuplesM 4 5 (Definable.reindex (g := ![3, 6]) Def2.mem)))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl).imp (h4_r.and h4_b)
      have h3 : Definable M (fun xs : Fin 3 → M =>
          xs 2 ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM (xs 2)) (getA (xs 1)) →
            ((getR (xs 0) ⬝ₘ xs 2) ⬝ₘ restrictM γx (xs 2)) ⊆ₘ ((getR (xs 1) ⬝ₘ xs 2) ⬝ₘ restrictM γx (xs 2)) ∧
            ((getB (xs 0) ⬝ₘ xs 2) ⬝ₘ γx) ⊆ₘ ((getB (xs 1) ⬝ₘ xs 2) ⬝ₘ γx)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const (omegaM M)))).imp
          ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact (Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact hs1.and (hs2.and (hs3.and (hs4.and (hs5.and (Def2.of_def1_right hGoodStage_def)))))
  -- Step 3: Build initial stage `st₀` (at `m = emptyM M`) and step seriality via `koepke_stage_step` + `hmerge_seq`!
  have hst0_ex : ∃ st₀ : M, st₀ ∈ₘ StateAmb ∧ getM st₀ = emptyM M ∧
      ple ℙ_base (getU st₀) u_init ∧
      (∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA st₀) →
        ((r_init ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((getR st₀ ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ((b_init ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((getB st₀ ⬝ₘ j) ⬝ₘ γx)) ∧
      GoodStage st₀ := by
    obtain ⟨A₀, u₀, rt₀, bt₀, tt₀, hA₀_U, hA₀_sub, hu₀_P, hu₀_le, hrb₀, htt₀_f, htt₀_dec⟩ :=
      koepke_stage_step hκ hωκ hU hA_U hA_sub hd_reg hd_lt hP_small hDecM_def
        (fun γ x u v hγ => hDecM_dense (emptyM M) γ x u v mem_omegaM_zero hγ)
        (fun γ x u v u' v' c hγ => hDecM_down (emptyM M) γ x u v u' v' c mem_omegaM_zero hγ)
        mem_omegaM_zero hu_init
        (fun j γx γj hj hγx hγj hlt => hb_init_cond j γx γj (omegaM_isOrdinal.1 _ (mem_omegaM_succ mem_omegaM_zero) j hj) hγx hγj hlt)
    obtain ⟨r₀, b₀, hr₀_amb, hb₀_amb, hrb₀_all, hb₀_eq⟩ :=
      hmerge_seq mem_omegaM_zero hA₀_U hA₀_sub
        (fun j γx γj hj hγx hγj hlt => hb_init_cond j γx γj hj
          (mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hA₀_sub, (mem_incTuplesM.mp hγx).2⟩)
          (hA₀_sub γj hγj) hlt)
        (fun j γx hj hγx => hrb₀ j hj γx hγx)
    have htt₀_amb : tt₀ ∈ₘ TTAmb := mem_powersetM.mpr fun p hp => by
      rcases mem_prodM.mp (htt₀_f.1 p hp) with ⟨I, hI, c, hc, rfl⟩
      exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr (subM_trans (mem_powersetM.mp hI)
        (omegaM_isOrdinal.1 _ (mem_omegaM_succ mem_omegaM_zero))), hc⟩
    let st₀ := opairM (emptyM M) (opairM (opairM A₀ u₀) (opairM r₀ (opairM b₀ tt₀)))
    have hst₀_amb : st₀ ∈ₘ StateAmb := opairM_mem_prodM.mpr ⟨mem_omegaM_zero,
      opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hA₀_U, hu₀_P⟩,
        opairM_mem_prodM.mpr ⟨hr₀_amb, opairM_mem_prodM.mpr ⟨hb₀_amb, htt₀_amb⟩⟩⟩⟩
    have hM0 : getM st₀ = emptyM M := by dsimp only [getM, st₀]; rw [fstM_opairM]
    have hA0 : getA st₀ = A₀ := by dsimp only [getA, st₀]; rw [sndM_opairM, fstM_opairM, fstM_opairM]
    have hU0 : getU st₀ = u₀ := by dsimp only [getU, st₀]; rw [sndM_opairM, fstM_opairM, sndM_opairM]
    have hR0 : getR st₀ = r₀ := by dsimp only [getR, st₀]; rw [sndM_opairM, sndM_opairM, fstM_opairM]
    have hB0 : getB st₀ = b₀ := by dsimp only [getB, st₀]; rw [sndM_opairM, sndM_opairM, sndM_opairM, fstM_opairM]
    have hT0 : getTT st₀ = tt₀ := by dsimp only [getTT, st₀]; rw [sndM_opairM, sndM_opairM, sndM_opairM, sndM_opairM]
    refine ⟨st₀, hst₀_amb, hM0, hU0 ▸ hu₀_le, fun j hj γx hγx => ?_, ?_⟩
    · rw [hR0, hB0]; rw [hA0] at hγx
      exact ⟨(hrb₀_all j γx hj hγx).1, (hrb₀_all j γx hj hγx).2.1⟩
    · dsimp only [GoodStage]; rw [hM0, hA0, hU0, hR0, hB0, hT0]
      refine ⟨mem_omegaM_zero, hA₀_U, hA₀_sub, hu₀_P,
        fun j hj γx hγx => ⟨(hrb₀_all j γx hj hγx).2.2.1, (hrb₀_all j γx hj hγx).2.2.2⟩,
        htt₀_f, fun z hz I hI => ?_⟩
      have hglue_eq : glueTail (emptyM M) (emptyM M) (emptyM M) b₀ z = glueTail (emptyM M) (emptyM M) (emptyM M) bt₀ z := by
        apply extM; intro p; dsimp only [glueTail]; rw [mem_mkFuncM, mem_mkFuncM]
        refine exists_congr fun j => and_congr_right fun hj => ?_
        simp only [notMem_emptyM, ↓reduceIte]
        have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ mem_omegaM_zero) j hj
        have hsn_inc : snocSeqM j (restrictM (gProj (emptyM M) z) j) (xProj (emptyM M) z ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) A₀ := by
          have hg := gProj_inc mem_omegaM_zero hz
          have hx := xProj_inc mem_omegaM_zero hz
          have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ mem_omegaM_zero)).1 j hj
          have hres_inc : IsStrictIncSeqM j A₀ (restrictM (gProj (emptyM M) z) j) :=
            ⟨isFuncM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub, fun i₁ i₂ h₁ h₂ hlt => by
              rw [appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub h₁, appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub h₂]
              exact (mem_incTuplesM.mp hg.1).2 i₁ i₂ (hj_sub i₁ h₁) (hj_sub i₂ h₂) hlt⟩
          refine mem_incTuplesM.mpr (snocSeqM_strictInc hj_om hres_inc (appM_mem (mem_incTuplesM.mp hx.1).1 hj) fun i hi => ?_)
          rw [appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub hi, hg.2 i (hj_sub i hi), hx.2 j hj]
          exact (mem_incTuplesM.mp hz).2 _ _
            (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) (mem_omegaM_succ mem_omegaM_zero) (hj_sub i hi))
            (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ mem_omegaM_zero) hj)
            (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) hj_om hi)
        rw [hb₀_eq j _ hj hsn_inc]
      rw [hglue_eq]; exact htt₀_dec z hz I hI
  obtain ⟨st₀, hst₀_amb, hst₀_M, hst₀_U, hst₀_rb, hst₀_good⟩ := hst0_ex
  have hStep_serial : ∀ st : M, GoodStage st → ∃ st' : M, StepStage st st' := fun st hst => by
    let m' := succOrdM (getM st)
    have hm' : m' ∈ₘ omegaM M := mem_omegaM_succ hst.1
    have hA_sub_init : getA st ⊆ₘ A_init := hst.2.2.1
    obtain ⟨A', u', rt', bt', tt', hA'_U, hA'_sub, hu'_P, hu'_le, hrb', htt'_f, htt'_dec⟩ :=
      koepke_stage_step hκ hωκ hU hst.2.1 (subM_trans hA_sub_init hA_sub) hd_reg
        (fun α hα => hd_lt α (hA_sub_init α hα)) hP_small hDecM_def
        (fun γ x u v hγ => hDecM_dense m' γ x u v hm'
          (mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hA_sub_init, (mem_incTuplesM.mp hγ).2⟩))
        (fun γ x u v u₁ v₁ c hγ => hDecM_down m' γ x u v u₁ v₁ c hm'
          (mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hA_sub_init, (mem_incTuplesM.mp hγ).2⟩))
        hm' hst.2.2.2.1
        (fun j γx γj hj hγx hγj hlt => by
          have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm') j hj
          exact ⟨(hst.2.2.2.2.1 j hj_om γx hγx).2 γj hγj hlt, (hst.2.2.2.2.1 j hj_om γx hγx).1⟩)
    obtain ⟨r', b', hr'_amb, hb'_amb, hrb'_all, hb'_eq⟩ :=
      hmerge_seq hm' hA'_U (subM_trans hA'_sub hA_sub_init)
        (fun j γx γj hj hγx hγj hlt => by
          have hγx_st : γx ∈ₘ incTuplesM (succOrdM j) (getA st) :=
            mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hA'_sub, (mem_incTuplesM.mp hγx).2⟩
          exact ⟨(hst.2.2.2.2.1 j hj γx hγx_st).2 γj (hA'_sub γj hγj) hlt, (hst.2.2.2.2.1 j hj γx hγx_st).1⟩)
        (fun j γx hj hγx => hrb' j hj γx hγx)
    have htt'_amb : tt' ∈ₘ TTAmb := mem_powersetM.mpr fun p hp => by
      rcases mem_prodM.mp (htt'_f.1 p hp) with ⟨I, hI, c, hc, rfl⟩
      exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr (subM_trans (mem_powersetM.mp hI)
        (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm'))), hc⟩
    let st' := opairM m' (opairM (opairM A' u') (opairM r' (opairM b' tt')))
    have hst'_amb : st' ∈ₘ StateAmb := opairM_mem_prodM.mpr ⟨hm',
      opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hA'_U, hu'_P⟩,
        opairM_mem_prodM.mpr ⟨hr'_amb, opairM_mem_prodM.mpr ⟨hb'_amb, htt'_amb⟩⟩⟩⟩
    have hM' : getM st' = m' := by dsimp only [getM, st']; rw [fstM_opairM]
    have hA' : getA st' = A' := by dsimp only [getA, st']; rw [sndM_opairM, fstM_opairM, fstM_opairM]
    have hU' : getU st' = u' := by dsimp only [getU, st']; rw [sndM_opairM, fstM_opairM, sndM_opairM]
    have hR' : getR st' = r' := by dsimp only [getR, st']; rw [sndM_opairM, sndM_opairM, fstM_opairM]
    have hB' : getB st' = b' := by dsimp only [getB, st']; rw [sndM_opairM, sndM_opairM, sndM_opairM, fstM_opairM]
    have hT' : getTT st' = tt' := by dsimp only [getTT, st']; rw [sndM_opairM, sndM_opairM, sndM_opairM, sndM_opairM]
    refine ⟨st', hst'_amb, hM', hA' ▸ hA'_sub, hU' ▸ hu'_le, fun j hj γx hγx => ?_, ?_⟩
    · rw [hR', hB']; rw [hA'] at hγx
      exact ⟨(hrb'_all j γx hj hγx).1, (hrb'_all j γx hj hγx).2.1⟩
    · dsimp only [GoodStage]; rw [hM', hA', hU', hR', hB', hT']
      refine ⟨hm', hA'_U, subM_trans hA'_sub hA_sub_init, hu'_P,
        fun j hj γx hγx => ⟨(hrb'_all j γx hj hγx).2.2.1, (hrb'_all j γx hj hγx).2.2.2⟩,
        htt'_f, fun z hz I hI => ?_⟩
      have hglue_eq : glueTail (emptyM M) m' (emptyM M) b' z = glueTail (emptyM M) m' (emptyM M) bt' z := by
        apply extM; intro p; dsimp only [glueTail]; rw [mem_mkFuncM, mem_mkFuncM]
        refine exists_congr fun j => and_congr_right fun hj => ?_
        simp only [notMem_emptyM, ↓reduceIte]
        have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm') j hj
        have hsn_inc : snocSeqM j (restrictM (gProj m' z) j) (xProj m' z ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) A' := by
          have hg := gProj_inc hm' hz
          have hx := xProj_inc hm' hz
          have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm')).1 j hj
          have hres_inc : IsStrictIncSeqM j A' (restrictM (gProj m' z) j) :=
            ⟨isFuncM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub, fun i₁ i₂ h₁ h₂ hlt => by
              rw [appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub h₁, appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub h₂]
              exact (mem_incTuplesM.mp hg.1).2 i₁ i₂ (hj_sub i₁ h₁) (hj_sub i₂ h₂) hlt⟩
          refine mem_incTuplesM.mpr (snocSeqM_strictInc hj_om hres_inc (appM_mem (mem_incTuplesM.mp hx.1).1 hj) fun i hi => ?_)
          rw [appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub hi, hg.2 i (hj_sub i hi), hx.2 j hj]
          exact (mem_incTuplesM.mp hz).2 _ _
            (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) (mem_omegaM_succ hm') (hj_sub i hi))
            (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm') hj)
            (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) hj_om hi)
        rw [hb'_eq j _ hj hsn_inc]
      rw [hglue_eq]; exact htt'_dec z hz I hI
  -- Step 4: Run `omega_rec` with a choice function `chSt` on nonempty subsets of `StateAmb`!
  let famSt := powersetM StateAmb \ₘ singM (emptyM M)
  have hfamSt_ne : ∀ S : M, S ∈ₘ famSt → ∃ x : M, x ∈ₘ S := fun S hS => by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hS).2 (mem_singM.mpr (eq_emptyM_iff.mpr hno))
  obtain ⟨chSt, _, hchSt_mem⟩ := choiceM hfamSt_ne
  let NextSet : M → M := fun st => sepM StateAmb (Def1.of_def2_left st hStepStage_def)
  have hNextSet_def : DefFn1 M NextSet := by
    have h3 : Def3 M (fun st S st' => st' ∈ₘ S ↔ st' ∈ₘ StateAmb ∧ StepStage st st') :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const StateAmb)).and (Def3.of_def2_02 hStepStage_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun st S => by
      constructor
      · intro h; apply extM; intro x; dsimp only [NextSet]; rw [mem_sepM]; exact (h x).symm
      · intro heq x; rw [← heq]; dsimp only [NextSet]; exact mem_sepM _
  let H : M → M := fun st => chSt ⬝ₘ NextSet st
  have hH_def : DefFn1 M H := DefFn1.comp hNextSet_def (DefFn2.fix_left defFn2_appM chSt)
  obtain ⟨F, hF_fn, hF_0, hF_succ⟩ := omega_rec st₀ hH_def
  -- Prove by `omegaM_ind`: `∀ m ∈ₘ ωₘ, GoodStage (F ⬝ₘ m) ∧ getM (F ⬝ₘ m) = m ∧ StepStage (F ⬝ₘ m) (F ⬝ₘ succOrdM m)`!
  have hF_good_def : Def1 M (fun m => GoodStage (F ⬝ₘ m) ∧ getM (F ⬝ₘ m) = m) :=
    (Def1.comp_fn (DefFn2.fix_left defFn2_appM F) hGoodStage_def).and
      ((def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetM_def) 0
        (Definable.reindex (g := ![1, 0]) Def2.eq)).iff_of_equiv fun xs => by simp [Fin.snoc])
  have hF_good : ∀ m : M, m ∈ₘ omegaM M → GoodStage (F ⬝ₘ m) ∧ getM (F ⬝ₘ m) = m :=
    omegaM_ind hF_good_def (by rw [hF_0]; exact ⟨hst₀_good, hst₀_M⟩) fun m hm ih => by
      obtain ⟨st', hst'⟩ := hStep_serial (F ⬝ₘ m) ih.1
      have hfam : NextSet (F ⬝ₘ m) ∈ₘ famSt := by
        refine mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h0 => ?_⟩
        have hmem : st' ∈ₘ NextSet (F ⬝ₘ m) := (mem_sepM _).mpr ⟨hst'.1, hst'⟩
        exact notMem_emptyM st' (mem_singM.mp h0 ▸ hmem)
      have hch := ((mem_sepM _).mp (hchSt_mem _ hfam)).2
      rw [hF_succ m hm]
      exact ⟨hch.2.2.2.2.2, hch.2.1.trans (congrArg succOrdM ih.2)⟩
  have hF_step : ∀ m : M, m ∈ₘ omegaM M → StepStage (F ⬝ₘ m) (F ⬝ₘ succOrdM m) := fun m hm => by
    obtain ⟨st', hst'⟩ := hStep_serial (F ⬝ₘ m) (hF_good m hm).1
    have hfam : NextSet (F ⬝ₘ m) ∈ₘ famSt := by
      refine mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h0 => ?_⟩
      have hmem : st' ∈ₘ NextSet (F ⬝ₘ m) := (mem_sepM _).mpr ⟨hst'.1, hst'⟩
      exact notMem_emptyM st' (mem_singM.mp h0 ▸ hmem)
    rw [hF_succ m hm]
    exact ((mem_sepM _).mp (hchSt_mem _ hfam)).2
  -- Monotonicity across `m₁ ∈ₘ m₂ ∈ₘ ωₘ` by `omegaM_ind` on `m₂`!
  have hF_mono_def : ∀ m₁ : M, Def1 M (fun m₂ => m₁ ∈ₘ m₂ →
      getA (F ⬝ₘ m₂) ⊆ₘ getA (F ⬝ₘ m₁) ∧
      ple ℙ_base (getU (F ⬝ₘ m₂)) (getU (F ⬝ₘ m₁)) ∧
      ∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m₂)) →
        ((getR (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((getR (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ((getB (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((getB (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ γx)) := fun m₁ => by
    have h1 : Def1 M (fun m₂ => getA (F ⬝ₘ m₂) ⊆ₘ getA (F ⬝ₘ m₁)) :=
      Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetA_def) (Def1.of_def2_right (getA (F ⬝ₘ m₁)) def2_subM)
    have h2 : Def1 M (fun m₂ => ple ℙ_base (getU (F ⬝ₘ m₂)) (getU (F ⬝ₘ m₁))) :=
      (def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetU_def) 0
        (def_letC (getU (F ⬝ₘ m₁)) (def_let2 defFn2_opairM 1 2
          (Definable.reindex (g := ![3]) (Def1.mem_const ℙ_base.le))))).iff_of_equiv fun xs => by simp [Fin.snoc, ple]
    have h3 : Def1 M (fun m₂ => ∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m₂)) →
        ((getR (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((getR (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ((getB (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((getB (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ γx)) := by
      have h3r : Definable M (fun xs : Fin 3 → M =>
          ((getR (F ⬝ₘ m₁) ⬝ₘ xs 1) ⬝ₘ restrictM (xs 2) (xs 1)) ⊆ₘ ((getR (F ⬝ₘ xs 0) ⬝ₘ xs 1) ⬝ₘ restrictM (xs 2) (xs 1))) :=
        (def_let2 defFn2_restrictM 2 1
          (def_let1 (DefFn2.fix_left defFn2_appM (getR (F ⬝ₘ m₁))) 1 (def_let2 defFn2_appM 4 3
            (def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetR_def) 0
              (def_let2 defFn2_appM 6 1 (def_let2 defFn2_appM 7 3
                (Definable.reindex (g := ![5, 8]) def2_subM))))))).iff_of_equiv fun xs => by simp [Fin.snoc]
      have h3b : Definable M (fun xs : Fin 3 → M =>
          ((getB (F ⬝ₘ m₁) ⬝ₘ xs 1) ⬝ₘ xs 2) ⊆ₘ ((getB (F ⬝ₘ xs 0) ⬝ₘ xs 1) ⬝ₘ xs 2)) :=
        (def_let1 (DefFn2.fix_left defFn2_appM (getB (F ⬝ₘ m₁))) 1 (def_let2 defFn2_appM 3 2
          (def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetB_def) 0
            (def_let2 defFn2_appM 5 1 (def_let2 defFn2_appM 6 2
              (Definable.reindex (g := ![4, 7]) def2_subM)))))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h3i : Definable M (fun xs : Fin 3 → M =>
          xs 2 ∈ₘ incTuplesM (succOrdM (xs 1)) (getA (F ⬝ₘ xs 0)) →
            ((getR (F ⬝ₘ m₁) ⬝ₘ xs 1) ⬝ₘ restrictM (xs 2) (xs 1)) ⊆ₘ ((getR (F ⬝ₘ xs 0) ⬝ₘ xs 1) ⬝ₘ restrictM (xs 2) (xs 1)) ∧
            ((getB (F ⬝ₘ m₁) ⬝ₘ xs 1) ⬝ₘ xs 2) ⊆ₘ ((getB (F ⬝ₘ xs 0) ⬝ₘ xs 1) ⬝ₘ xs 2)) :=
        ((def_let1 defFn1_succOrdM 1 (def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetA_def) 0
          (def_let2 defFn2_incTuplesM 3 4 (Definable.reindex (g := ![2, 5]) Def2.mem)))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl).imp (h3r.and h3b)
      have h2' : Def2 M (fun m₂ j => j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m₂)) →
          ((getR (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((getR (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ((getB (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((getB (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ γx)) :=
        (Def2.of_def1_right (Def1.mem_const (omegaM M))).imp ((Definable.all h3i).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact Def1.all_of_def2 h2'
    exact (Def1.const_mem m₁).imp (h1.and (h2.and h3))
  have hF_mono : ∀ m₁ m₂ : M, m₁ ∈ₘ omegaM M → m₂ ∈ₘ omegaM M → m₁ ∈ₘ m₂ →
      getA (F ⬝ₘ m₂) ⊆ₘ getA (F ⬝ₘ m₁) ∧
      ple ℙ_base (getU (F ⬝ₘ m₂)) (getU (F ⬝ₘ m₁)) ∧
      ∀ j : M, j ∈ₘ omegaM M → ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m₂)) →
        ((getR (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((getR (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ((getB (F ⬝ₘ m₁) ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((getB (F ⬝ₘ m₂) ⬝ₘ j) ⬝ₘ γx) := fun m₁ m₂ hm₁ hm₂ =>
    omegaM_ind (hF_mono_def m₁) (fun h => (notMem_emptyM _ h).elim) (fun n hn ih hlt => by
      have hst := hF_step n hn
      rcases mem_succOrdM.mp hlt with rfl | hm₁n
      · exact ⟨hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1⟩
      · have ih' := ih hm₁n
        refine ⟨subM_trans hst.2.2.1 ih'.1, ℙ_base.trans _ _ _ hst.2.2.2.1 ih'.2.1, fun j hj γx hγx => ?_⟩
        have hγx_n : γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ n)) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 hst.2.2.1, (mem_incTuplesM.mp hγx).2⟩
        exact ⟨subM_trans (ih'.2.2 j hj γx hγx_n).1 (hst.2.2.2.2.1 j hj γx hγx).1,
               subM_trans (ih'.2.2 j hj γx hγx_n).2 (hst.2.2.2.2.1 j hj γx hγx).2⟩) m₂ hm₂
  -- Step 5: Take `A_inf`, `u_star`, `r_star`, `b_star`, `tt_seq`!
  let A_fam := imageM (omegaM M) (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetA_def)
  let A_inf := sInterM κ A_fam
  have hA_inf_U : A_inf ∈ₘ U := by
    refine sInter_mem_U hU.1 (fun B hB => ?_) ?_
    · rcases (mem_imageM _).mp hB with ⟨m, hm, rfl⟩; exact (hF_good m hm).1.2.1
    · exact cardLtM_of_le_cardLtM hκ
        (cardLeM_imageM (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetA_def) fun _ => mem_imageM _)
        (cardLtM_of_mem_cardinal hκ hωκ)
  have hA_inf_sub_m : ∀ m : M, m ∈ₘ omegaM M → A_inf ⊆ₘ getA (F ⬝ₘ m) := fun m hm α hα =>
    (mem_sInterM.mp hα).2 (getA (F ⬝ₘ m)) ((mem_imageM _).mpr ⟨m, hm, rfl⟩)
  have hA_inf_sub_init : A_inf ⊆ₘ A_init :=
    subM_trans (hA_inf_sub_m (emptyM M) mem_omegaM_zero) (hF_good (emptyM M) mem_omegaM_zero).1.2.2.1
  -- `u_star` by `ω₁`-closure of `ℙ_base`!
  let u_seq := mkFuncM (omegaM M) (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetU_def)
  have hu_seq_mem : ∀ m : M, m ∈ₘ omegaM M → getU (F ⬝ₘ m) ∈ₘ ℙ_base.P := fun m hm => (hF_good m hm).1.2.2.2.1
  have hu_seq_fn : IsFuncM u_seq (omegaM M) ℙ_base.P := isFuncM_mkFuncM _ hu_seq_mem
  have hu_seq_dec : ∀ m₁ m₂ : M, m₁ ∈ₘ omegaM M → m₂ ∈ₘ omegaM M → m₁ ∈ₘ m₂ → ple ℙ_base (u_seq ⬝ₘ m₂) (u_seq ⬝ₘ m₁) :=
    fun m₁ m₂ h₁ h₂ hlt => by
      rw [appM_mkFuncM _ hu_seq_mem h₁, appM_mkFuncM _ hu_seq_mem h₂]
      exact (hF_mono m₁ m₂ h₁ h₂ hlt).2.1
  obtain ⟨u_star, hu_star_P, hu_star_lb⟩ :=
    hP_closed.2 (omegaM M) u_seq omegaM_isOrdinal (succCardM_spec omegaM_isCardinal).2.2.1 hu_seq_fn hu_seq_dec
  have hu_star_le_m : ∀ m : M, m ∈ₘ omegaM M → ple ℙ_base u_star (getU (F ⬝ₘ m)) := fun m hm => by
    have h := hu_star_lb m hm; rwa [appM_mkFuncM _ hu_seq_mem hm] at h
  have hu_star_le_init : ple ℙ_base u_star u_init :=
    ℙ_base.trans u_star (getU (F ⬝ₘ emptyM M)) u_init (hu_star_le_m (emptyM M) mem_omegaM_zero) (hF_0 ▸ hst₀_U)
  -- `r_star` and `b_star` via coordinatewise `sUnionM` over `m ∈ₘ ωₘ`!
  let rStarVal : M → M → M := fun j γp =>
    sUnionM (imageM (omegaM M) (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetR_def)
      (DefFn1.comp (DefFn2.fix_right defFn2_appM j) (DefFn2.fix_right defFn2_appM γp))))
  let bStarVal : M → M → M := fun j γx =>
    sUnionM (imageM (omegaM M) (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetB_def)
      (DefFn1.comp (DefFn2.fix_right defFn2_appM j) (DefFn2.fix_right defFn2_appM γx))))
  have hrStarVal_def : DefFn2 M rStarVal := by
    -- `p ∈ₘ rStarVal j γp ↔ ∃ m ∈ₘ ωₘ, p ∈ₘ ((getR (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γp)`!
    have h5 : Definable M (fun xs : Fin 5 → M =>
        xs 4 ∈ₘ omegaM M ∧ xs 3 ∈ₘ ((getR (F ⬝ₘ xs 4) ⬝ₘ xs 0) ⬝ₘ xs 1)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const (omegaM M)))).and
        ((def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetR_def) 4
          (def_let2 defFn2_appM 5 0 (def_let2 defFn2_appM 6 1
            (Definable.reindex (g := ![3, 7]) Def2.mem)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ ∃ m : M, m ∈ₘ omegaM M ∧ xs 3 ∈ₘ ((getR (F ⬝ₘ m) ⬝ₘ xs 0) ⬝ₘ xs 1)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
        ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have hall : Def3 M (fun j γp out => ∀ p : M, p ∈ₘ out ↔ ∃ m : M, m ∈ₘ omegaM M ∧ p ∈ₘ ((getR (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γp)) :=
      (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact hall.iff_of_equiv fun j γp out => by
      have hmem : ∀ p : M, p ∈ₘ rStarVal j γp ↔ ∃ m : M, m ∈ₘ omegaM M ∧ p ∈ₘ ((getR (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γp) := fun p => by
        dsimp only [rStarVal]; rw [mem_sUnionM]
        constructor
        · rintro ⟨c, hc, hpc⟩; rcases (mem_imageM _).mp hc with ⟨m, hm, rfl⟩; exact ⟨m, hm, hpc⟩
        · rintro ⟨m, hm, hpm⟩; exact ⟨_, (mem_imageM _).mpr ⟨m, hm, rfl⟩, hpm⟩
      constructor
      · intro h; apply extM; intro p; rw [hmem]; exact (h p).symm
      · intro heq p; rw [← heq]; exact hmem p
  have hbStarVal_def : DefFn2 M bStarVal := by
    have h5 : Definable M (fun xs : Fin 5 → M =>
        xs 4 ∈ₘ omegaM M ∧ xs 3 ∈ₘ ((getB (F ⬝ₘ xs 4) ⬝ₘ xs 0) ⬝ₘ xs 1)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const (omegaM M)))).and
        ((def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetB_def) 4
          (def_let2 defFn2_appM 5 0 (def_let2 defFn2_appM 6 1
            (Definable.reindex (g := ![3, 7]) Def2.mem)))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ ∃ m : M, m ∈ₘ omegaM M ∧ xs 3 ∈ₘ ((getB (F ⬝ₘ m) ⬝ₘ xs 0) ⬝ₘ xs 1)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
        ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have hall : Def3 M (fun j γx out => ∀ p : M, p ∈ₘ out ↔ ∃ m : M, m ∈ₘ omegaM M ∧ p ∈ₘ ((getB (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γx)) :=
      (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact hall.iff_of_equiv fun j γx out => by
      have hmem : ∀ p : M, p ∈ₘ bStarVal j γx ↔ ∃ m : M, m ∈ₘ omegaM M ∧ p ∈ₘ ((getB (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γx) := fun p => by
        dsimp only [bStarVal]; rw [mem_sUnionM]
        constructor
        · rintro ⟨c, hc, hpc⟩; rcases (mem_imageM _).mp hc with ⟨m, hm, rfl⟩; exact ⟨m, hm, hpc⟩
        · rintro ⟨m, hm, hpm⟩; exact ⟨_, (mem_imageM _).mpr ⟨m, hm, rfl⟩, hpm⟩
      constructor
      · intro h; apply extM; intro p; rw [hmem]; exact (h p).symm
      · intro heq p; rw [← heq]; exact hmem p
  -- Assemble `r_star` and `b_star` on `omegaM M`!
  let rStarJ : M → M := fun j => mkFuncM (incTuplesM j A_inf) (DefFn2.fix_left hrStarVal_def j)
  let bStarJ : M → M := fun j => mkFuncM (incTuplesM (succOrdM j) A_inf) (DefFn2.fix_left hbStarVal_def j)
  have hrStarJ_def : DefFn1 M rStarJ := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ incTuplesM (xs 0) A_inf ∧ opairM (xs 3) (rStarVal (xs 0) (xs 3)) = xs 2) :=
      ((def_let1 (DefFn2.fix_right defFn2_incTuplesM A_inf) 0 (Definable.reindex (g := ![3, 4]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
        ((def_let2 hrStarVal_def 0 3 (def_let2 defFn2_opairM 3 4 (Definable.reindex (g := ![5, 2]) Def2.eq))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ γp : M, γp ∈ₘ incTuplesM j A_inf ∧ opairM γp (rStarVal j γp) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [rStarJ]; rw [mem_mkFuncM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [rStarJ]; exact mem_mkFuncM _
  have hbStarJ_def : DefFn1 M bStarJ := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ incTuplesM (succOrdM (xs 0)) A_inf ∧ opairM (xs 3) (bStarVal (xs 0) (xs 3)) = xs 2) :=
      ((def_let1 (DefFn1.comp defFn1_succOrdM (DefFn2.fix_right defFn2_incTuplesM A_inf)) 0
        (Definable.reindex (g := ![3, 4]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).and
        ((def_let2 hbStarVal_def 0 3 (def_let2 defFn2_opairM 3 4 (Definable.reindex (g := ![5, 2]) Def2.eq))).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ γx : M, γx ∈ₘ incTuplesM (succOrdM j) A_inf ∧ opairM γx (bStarVal j γx) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [bStarJ]; rw [mem_mkFuncM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [bStarJ]; exact mem_mkFuncM _
  let r_star := mkFuncM (omegaM M) hrStarJ_def
  let b_star := mkFuncM (omegaM M) hbStarJ_def
  let tt_seq := mkFuncM (omegaM M) (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetTT_def)
  -- Verify `bStarVal j γx` is a Levy condition for every `γj ∈ₘ A_inf` above `γx ⬝ₘ j`!
  have hbStarVal_cond : ∀ j γx γj : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A_inf →
      γj ∈ₘ A_inf → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj (bStarVal j γx) := fun j γx γj hj hγx hγj hlt => by
    have hγx_inacc : γx ∈ₘ incTuplesM (succOrdM j) (inaccGtM κ) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (subM_trans hA_inf_sub_init hA_sub), (mem_incTuplesM.mp hγx).2⟩
    have hlam_reg := lamTail_isRegular hd_reg (mem_omegaM_succ hj) hγx_inacc (mem_succOrdM.mpr (Or.inl rfl))
    have hω_lt_lam : omegaM M ∈ₘ lamTail d_lam γx j := by
      rcases omegaM_eq_zero_or_succ hj with rfl | ⟨j', hj', rfl⟩
      · rw [lamTail_zero]; exact hd_gt_ω
      · rw [lamTail_succ d_lam γx hj']
        have hγj'_inacc := (mem_inaccGtM.mp (hA_sub _ (hA_inf_sub_init _
          (appM_mem (mem_incTuplesM.mp hγx).1 (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))))))).2.1
        exact (succCardM_isRegular hγj'_inacc.1.1).1.1.1.1 _ (succCardM_spec hγj'_inacc.1.1.1).2.2.1 _
          (hγj'_inacc.1.1.1.1.1 _ (hd_lt _ (hA_inf_sub_init _
            (appM_mem (mem_incTuplesM.mp hγx).1 (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))))) _ hd_gt_ω)
    let fFn : M → M := fun m => (getB (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γx
    have hfFn_def : DefFn1 M fFn := DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM F) hgetB_def)
      (DefFn1.comp (DefFn2.fix_right defFn2_appM j) (DefFn2.fix_right defFn2_appM γx))
    let fSeq := mkFuncM (omegaM M) hfFn_def
    have hfSeq_mem : ∀ m : M, m ∈ₘ omegaM M → fFn m ∈ₘ ranM fSeq := fun m hm =>
      mem_ranM.mpr ⟨m, (mem_mkFuncM _).mpr ⟨m, hm, rfl⟩⟩
    have hfSeq_fn : IsFuncM fSeq (omegaM M) (ranM fSeq) := isFuncM_mkFuncM hfFn_def hfSeq_mem
    have hran_eq : ranM fSeq = imageM (omegaM M) hfFn_def := extM fun y => by
      rw [mem_ranM, mem_imageM]
      constructor
      · rintro ⟨m, hm⟩; rcases (mem_mkFuncM _).mp hm with ⟨m', hm', heq⟩
        exact ⟨m', hm', (opairM_inj heq).2⟩
      · rintro ⟨m, hm, rfl⟩; exact ⟨m, (mem_mkFuncM _).mpr ⟨m, hm, rfl⟩⟩
    have hcond := sUnion_omega_levyCond (γ := γj) hlam_reg hω_lt_lam hfSeq_fn
      (fun m hm => by
        rw [appM_mkFuncM hfFn_def hfSeq_mem hm]
        have hγx_m : γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m)) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (hA_inf_sub_m m hm), (mem_incTuplesM.mp hγx).2⟩
        exact ((hF_good m hm).1.2.2.2.2.1 j hj γx hγx_m).2 γj (hA_inf_sub_m m hm γj hγj) hlt)
      (fun m₁ m₂ h₁ h₂ hlt' => by
        rw [appM_mkFuncM hfFn_def hfSeq_mem h₁, appM_mkFuncM hfFn_def hfSeq_mem h₂]
        have hγx_m₂ : γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m₂)) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (hA_inf_sub_m m₂ h₂), (mem_incTuplesM.mp hγx).2⟩
        exact ((hF_mono m₁ m₂ h₁ h₂ hlt').2.2 j hj γx hγx_m₂).2)
    rwa [hran_eq] at hcond
  -- Helper evaluation lemmas for `r_star`, `b_star`, `tt_seq`!
  have hr_star_app : ∀ j γp : M, j ∈ₘ omegaM M → γp ∈ₘ incTuplesM j A_inf →
      ((r_star ⬝ₘ j) ⬝ₘ γp) = rStarVal j γp := fun j γp hj hγp => by
    have h1 : (r_star ⬝ₘ j) = rStarJ j :=
      appM_mkFuncM (Y := ranM r_star) hrStarJ_def (fun i hi => mem_ranM.mpr ⟨i, (mem_mkFuncM hrStarJ_def).mpr ⟨i, hi, rfl⟩⟩) hj
    rw [h1]
    exact appM_mkFuncM (Y := ranM (rStarJ j)) (DefFn2.fix_left hrStarVal_def j)
      (fun x hx => mem_ranM.mpr ⟨x, (mem_mkFuncM _).mpr ⟨x, hx, rfl⟩⟩) hγp
  have hb_star_app : ∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A_inf →
      ((b_star ⬝ₘ j) ⬝ₘ γx) = bStarVal j γx := fun j γx hj hγx => by
    have h1 : (b_star ⬝ₘ j) = bStarJ j :=
      appM_mkFuncM (Y := ranM b_star) hbStarJ_def (fun i hi => mem_ranM.mpr ⟨i, (mem_mkFuncM hbStarJ_def).mpr ⟨i, hi, rfl⟩⟩) hj
    rw [h1]
    exact appM_mkFuncM (Y := ranM (bStarJ j)) (DefFn2.fix_left hbStarVal_def j)
      (fun x hx => mem_ranM.mpr ⟨x, (mem_mkFuncM _).mpr ⟨x, hx, rfl⟩⟩) hγx
  have htt_seq_app : ∀ m : M, m ∈ₘ omegaM M → (tt_seq ⬝ₘ m) = getTT (F ⬝ₘ m) := fun m hm =>
    appM_mkFuncM (Y := ranM tt_seq) _ (fun i hi => mem_ranM.mpr ⟨i, (mem_mkFuncM _).mpr ⟨i, hi, rfl⟩⟩) hm
  have hb_m_sub_star : ∀ m j γx : M, m ∈ₘ omegaM M → j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A_inf →
      ((getB (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((b_star ⬝ₘ j) ⬝ₘ γx) := fun m j γx hm hj hγx p hp => by
    rw [hb_star_app j γx hj hγx]
    exact mem_sUnionM.mpr ⟨_, (mem_imageM _).mpr ⟨m, hm, rfl⟩, hp⟩
  have hr_m_sub_star : ∀ m j γp : M, m ∈ₘ omegaM M → j ∈ₘ omegaM M → γp ∈ₘ incTuplesM j A_inf →
      ((getR (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ γp) ⊆ₘ ((r_star ⬝ₘ j) ⬝ₘ γp) := fun m j γp hm hj hγp p hp => by
    rw [hr_star_app j γp hj hγp]
    exact mem_sUnionM.mpr ⟨_, (mem_imageM _).mpr ⟨m, hm, rfl⟩, hp⟩
  refine ⟨A_inf, u_star, r_star, b_star, tt_seq, hA_inf_U, hA_inf_sub_init, hu_star_P, hu_star_le_init, ?_, ?_⟩
  · intro j hj γx hγx
    have hγp : restrictM γx j ∈ₘ incTuplesM j A_inf := by
      refine mem_incTuplesM.mpr ⟨isFuncM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)), fun i₁ i₂ h₁ h₂ hlt => ?_⟩
      rw [appM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) h₁,
          appM_restrict (mem_incTuplesM.mp hγx).1 (fun i hi => mem_succOrdM.mpr (Or.inr hi)) h₂]
      exact (mem_incTuplesM.mp hγx).2 i₁ i₂ (mem_succOrdM.mpr (Or.inr h₁)) (mem_succOrdM.mpr (Or.inr h₂)) hlt
    have hγx_0 : γx ∈ₘ incTuplesM (succOrdM j) (getA st₀) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (hF_0 ▸ hA_inf_sub_m (emptyM M) mem_omegaM_zero), (mem_incTuplesM.mp hγx).2⟩
    refine ⟨subM_trans (hst₀_rb j hj γx hγx_0).1 (hF_0 ▸ hr_m_sub_star (emptyM M) j _ mem_omegaM_zero hj hγp),
            subM_trans (hst₀_rb j hj γx hγx_0).2 (hF_0 ▸ hb_m_sub_star (emptyM M) j γx mem_omegaM_zero hj hγx), ?_, ?_⟩
    · rw [hb_star_app j γx hj hγx, hr_star_app j _ hj hγp]
      apply extM; intro p; rw [mem_restrictM]; dsimp only [bStarVal, rStarVal]; rw [mem_sUnionM, mem_sUnionM]
      constructor
      · rintro ⟨⟨c, hc, hpc⟩, hdom⟩
        rcases (mem_imageM _).mp hc with ⟨m, hm, rfl⟩
        have hγx_m : γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m)) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (hA_inf_sub_m m hm), (mem_incTuplesM.mp hγx).2⟩
        have heq := ((hF_good m hm).1.2.2.2.2.1 j hj γx hγx_m).1
        refine ⟨_, (mem_imageM _).mpr ⟨m, hm, rfl⟩, ?_⟩
        rw [← heq]; exact mem_restrictM.mpr ⟨hpc, hdom⟩
      · rintro ⟨c, hc, hpc⟩
        rcases (mem_imageM _).mp hc with ⟨m, hm, rfl⟩
        have hγx_m : γx ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m)) :=
          mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγx).1 (hA_inf_sub_m m hm), (mem_incTuplesM.mp hγx).2⟩
        have heq := ((hF_good m hm).1.2.2.2.2.1 j hj γx hγx_m).1
        rw [← heq, mem_restrictM] at hpc
        exact ⟨⟨_, (mem_imageM _).mpr ⟨m, hm, rfl⟩, hpc.1⟩, hpc.2⟩
    · intro γj hγj hlt
      rw [hb_star_app j γx hj hγx]
      exact hbStarVal_cond j γx γj hj hγx hγj hlt
  · intro m hm
    have hgm := hF_good m hm
    rw [htt_seq_app m hm]
    refine ⟨by have h := hgm.1.2.2.2.2.2.1; rwa [hgm.2] at h, fun z hz I hI => ?_⟩
    have hz_m : z ∈ₘ incTuplesM (doubleM (succOrdM m)) (getA (F ⬝ₘ m)) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hz).1 (hA_inf_sub_m m hm), (mem_incTuplesM.mp hz).2⟩
    have hdec_m := hgm.1.2.2.2.2.2.2 z (hgm.2.symm ▸ hz_m) I (hgm.2.symm ▸ hI)
    rw [hgm.2] at hdec_m
    have hgz_init : gProj m z ∈ₘ incTuplesM (succOrdM m) A_init := by
      have hg := (gProj_inc hm hz).1
      exact mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hg).1 hA_inf_sub_init, (mem_incTuplesM.mp hg).2⟩
    have hgz_inacc : gProj m z ∈ₘ incTuplesM (succOrdM m) (inaccGtM κ) :=
      mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hgz_init).1 hA_sub, (mem_incTuplesM.mp hgz_init).2⟩
    -- Build `hglue_tc` for `b_star` and upgrade from `(getU (F ⬝ₘ m), glueTail 0 m 0 (getB (F ⬝ₘ m)) z)` via `hDecM_down`!
    have hsn_of_j : ∀ j : M, j ∈ₘ succOrdM m →
        snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) A_inf := fun j hj => by
      have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      have hg := gProj_inc hm hz
      have hx := xProj_inc hm hz
      have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
      have hres_inc : IsStrictIncSeqM j A_inf (restrictM (gProj m z) j) :=
        ⟨isFuncM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub, fun i₁ i₂ h₁ h₂ hlt => by
          rw [appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub h₁, appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub h₂]
          exact (mem_incTuplesM.mp hg.1).2 i₁ i₂ (hj_sub i₁ h₁) (hj_sub i₂ h₂) hlt⟩
      refine mem_incTuplesM.mpr (snocSeqM_strictInc hj_om hres_inc (appM_mem (mem_incTuplesM.mp hx.1).1 hj) fun i hi => ?_)
      rw [appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub hi, hg.2 i (hj_sub i hi), hx.2 j hj]
      exact (mem_incTuplesM.mp hz).2 _ _
        (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) (mem_omegaM_succ hm) (hj_sub i hi))
        (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
        (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 j hj_om i hi) hj_om hi)
    have hlt_of_j : ∀ j : M, j ∈ₘ succOrdM m →
        (snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j) ⬝ₘ j) ∈ₘ (gProj m z ⬝ₘ j) := fun j hj => by
      have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      have hg := gProj_inc hm hz
      have hx := xProj_inc hm hz
      have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
      rw [appM_snocSeqM_last hj_om (isFuncM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub) (appM_mem (mem_incTuplesM.mp hx.1).1 hj),
          hx.2 j hj, hg.2 j hj]
      exact (mem_incTuplesM.mp hz).2 _ _
        (doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
        (succ_doubleM_lt_doubleM_of_lt hj_om (mem_omegaM_succ hm) hj)
        (mem_succOrdM.mpr (Or.inl rfl))
    have hlam_of_j : ∀ j : M, j ∈ₘ succOrdM m →
        lamTail d_lam (snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) j = lamTail d_lam (gProj m z) j := fun j hj => by
      have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      have hg := gProj_inc hm hz
      have hx := xProj_inc hm hz
      have hj_sub := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
      exact lamTail_eq_of_agree hj_om fun i hi => by
        rw [appM_snocSeqM_lt hj_om (isFuncM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub) (appM_mem (mem_incTuplesM.mp hx.1).1 hj) hi,
            appM_restrict (mem_incTuplesM.mp hg.1).1 hj_sub hi]
    have hcol_of : ∀ (b : M),
        (∀ j : M, j ∈ₘ succOrdM m →
          IsLevyCond (lamTail d_lam (gProj m z) j) (gProj m z ⬝ₘ j)
            ((b ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j))) →
        ∀ j : M, j ∈ₘ succOrdM m → ¬ (j ∈ₘ emptyM M) →
          ((b ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) ∈ₘ colAllM κ := fun b hb j hj _ => by
      have hγj_mem : (gProj m z ⬝ₘ j) ∈ₘ A_inf := appM_mem (mem_incTuplesM.mp (gProj_inc hm hz).1).1 hj
      have hlam_reg := lamTail_isRegular hd_reg (mem_omegaM_succ hm) hgz_inacc hj
      have hlam_lt := lamTail_lt_entry (fun α hα => by
        rcases mem_ranM.mp hα with ⟨i, hi⟩
        exact hd_lt α (hA_inf_sub_init α (opairM_mem_prodM.mp ((mem_incTuplesM.mp (gProj_inc hm hz).1).1.1 _ hi)).2))
        (mem_omegaM_succ hm) hgz_inacc hj
      exact levyCond_mem_colAllM hκ hlam_reg.1
        (mem_inaccGtM.mp (hA_sub _ (hA_inf_sub_init _ hγj_mem))).2.1
        (mem_inaccGtM.mp (hA_sub _ (hA_inf_sub_init _ hγj_mem))).1 hlam_lt (hb j hj)
    have hb_star_levy : ∀ j : M, j ∈ₘ succOrdM m →
        IsLevyCond (lamTail d_lam (gProj m z) j) (gProj m z ⬝ₘ j)
          ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) := fun j hj => by
      have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      rw [hb_star_app j _ hj_om (hsn_of_j j hj), ← hlam_of_j j hj]
      exact hbStarVal_cond j _ (gProj m z ⬝ₘ j) hj_om (hsn_of_j j hj)
        (appM_mem (mem_incTuplesM.mp (gProj_inc hm hz).1).1 hj) (hlt_of_j j hj)
    have hb_m_levy : ∀ j : M, j ∈ₘ succOrdM m →
        IsLevyCond (lamTail d_lam (gProj m z) j) (gProj m z ⬝ₘ j)
          ((getB (F ⬝ₘ m) ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) := fun j hj => by
      have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      have hsn_m : snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j) ∈ₘ incTuplesM (succOrdM j) (getA (F ⬝ₘ m)) :=
        mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp (hsn_of_j j hj)).1 (hA_inf_sub_m m hm), (mem_incTuplesM.mp (hsn_of_j j hj)).2⟩
      rw [← hlam_of_j j hj]
      exact ((hgm.1.2.2.2.2.1 j hj_om _ hsn_m).2 (gProj m z ⬝ₘ j)
        (hA_inf_sub_m m hm _ (appM_mem (mem_incTuplesM.mp (gProj_inc hm hz).1).1 hj)) (hlt_of_j j hj))
    have hglue_star_tc : IsTailCond κ d_lam (succOrdM m) (gProj m z) (glueTail (emptyM M) m (emptyM M) b_star z) :=
      ⟨glueTail_isFuncM (fun j _ hj => (notMem_emptyM j hj).elim) (hcol_of b_star hb_star_levy),
       fun j hj => by
         rw [appM_glueTail_ge (fun i _ hi => (notMem_emptyM i hi).elim) (hcol_of b_star hb_star_levy) hj (notMem_emptyM j)]
         exact hb_star_levy j hj⟩
    refine hDecM_down m (gProj m z) (subImgM z I) (getU (F ⬝ₘ m))
      (glueTail (emptyM M) m (emptyM M) (getB (F ⬝ₘ m)) z) u_star
      (glueTail (emptyM M) m (emptyM M) b_star z) (getTT (F ⬝ₘ m) ⬝ₘ I)
      hm hgz_init hdec_m hu_star_P (hu_star_le_m m hm) hglue_star_tc fun j hj => ?_
    rw [appM_glueTail_ge (fun i _ hi => (notMem_emptyM i hi).elim) (hcol_of (getB (F ⬝ₘ m)) hb_m_levy) hj (notMem_emptyM j),
        appM_glueTail_ge (fun i _ hi => (notMem_emptyM i hi).elim) (hcol_of b_star hb_star_levy) hj (notMem_emptyM j)]
    exact hb_m_sub_star m j _ hm (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) (hsn_of_j j hj)

end Collapse
end Erdos623
