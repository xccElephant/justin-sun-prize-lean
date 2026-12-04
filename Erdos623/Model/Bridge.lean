/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Model.CardinalArith

/-!
# Internalized Combinatorial Bridges, Koepke Lemma 1.1 & Lemma 4.2 Inside Models of ZFC

For an arbitrary first-order model `M ⊨ ZFC`, this module formalizes:

1. **Internal arithmetic on `ωₘ`** (`addM`, `doubleM`, `triM`, `cantorM`) and finite-set helpers
   (`exists_surj_of_cardLeM`, `isFiniteM_sUnion_fin`, `exists_bound_of_fin_sub_omegaM`, `ordMinM`).
2. **Skolem-hull metatheory inside `M`**: `defFn1_hullM`, `hullM_finite_support`, and
   `cardLeM_hullM`.
3. **Internal Erdős #623 & Lee's ZFC Bridge**:
   - `E623M M` and `models_E623_iff : (M ⊨ E623_sentence) ↔ E623M M`
   - `FS_M`, `Fr_M`
   - `E623M_iff_FS1M`, `FS1M_iff_FSOmegaM`, `FSOmegaM_iff_FrOmegaM`, and `E623M_iff_FrOmegaM`.
4. **Internalized Koepke (1984) Lemma 1.1** (`koepke_lemma_1_1`), ready for `M5` (`Constructible/`).
5. **Internalized Koepke (1984) Lemma 4.2** (`StarPropertyM` and `starPropertyM_implies_E623M`),
   ready for `M6`–`M8` (`Forcing/`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623

namespace Model

open L_ZFC

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Small Utility Combinators & Projections -/

lemma isFuncM_ext {f g X Y₁ Y₂ : M} (hf : IsFuncM f X Y₁) (hg : IsFuncM g X Y₂)
    (hpt : ∀ a : M, a ∈ₘ X → (f ⬝ₘ a) = (g ⬝ₘ a)) : f = g := by
  apply extM; intro p
  constructor
  · intro hp
    rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, b, _, rfl⟩
    have hb : (f ⬝ₘ a) = b := appM_eq_of_mem hf hp
    rw [← hb, hpt a ha]
    exact opairM_appM_mem hg ha
  · intro hp
    rcases mem_prodM.mp (hg.1 p hp) with ⟨a, ha, b, _, rfl⟩
    have hb : (g ⬝ₘ a) = b := appM_eq_of_mem hg hp
    rw [← hb, ← hpt a ha]
    exact opairM_appM_mem hf ha

lemma appM_invFuncM_left {f X Y a : M} (hf : IsBijM f X Y) (ha : a ∈ₘ X) :
    (invFuncM f Y ⬝ₘ (f ⬝ₘ a)) = a := by
  have hinv := isBijM_invFuncM hf
  have hp : opairM (f ⬝ₘ a) a ∈ₘ invFuncM f Y := by
    refine (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨appM_mem hf.1.1 ha,
      mem_domM.mpr ⟨f ⬝ₘ a, opairM_appM_mem hf.1.1 ha⟩⟩, f ⬝ₘ a, a, rfl, opairM_appM_mem hf.1.1 ha⟩
  exact appM_eq_of_mem hinv.1.1 hp

lemma appM_invFuncM_right {f X Y b : M} (hf : IsBijM f X Y) (hb : b ∈ₘ Y) :
    (f ⬝ₘ (invFuncM f Y ⬝ₘ b)) = b := by
  obtain ⟨a, ha, hfa⟩ := hf.2 b hb
  rw [← hfa, appM_invFuncM_left hf ha]

omit hM in
lemma Def2.of_def3_second (c : M) {R : M → M → M → Prop} (hR : Def3 M R) :
    Def2 M (fun x z => R x c z) := by
  have h3 : Def3 M (fun x z y => R x y z) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) hR)
  exact Def2.of_def3_third c h3

omit hM in
lemma DefFn1.const (c : M) : DefFn1 M (fun _ : M => c) :=
  (Def2.of_def1_right (Def1.eq_const c)).iff_of_equiv fun _ _ => eq_comm

omit hM in
lemma DefFn1.comp2 {f g : M → M} {h : M → M → M}
    (hf : DefFn1 M f) (hg : DefFn1 M g) (hh : DefFn2 M h) :
    DefFn1 M (fun x => h (f x) (g x)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => f (xs 0) = xs 2 ∧ g (xs 0) = xs 3 ∧ h (xs 2) (xs 3) = xs 1) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hf)).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hg)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) hh)))
  have h3 : Def3 M (fun x y a => ∃ b, f x = a ∧ g x = b ∧ h a b = y) :=
    (Definable.ex h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      rfl
  exact (Def2.ex_of_def3 h3).iff_of_equiv fun x y =>
    ⟨fun ⟨a, b, ha, hb, hh'⟩ => by rw [← ha, ← hb] at hh'; exact hh',
     fun heq => ⟨f x, g x, rfl, rfl, heq⟩⟩

omit hM in
lemma DefFn2.diag_fn {h : M → M → M} (hh : DefFn2 M h) : DefFn1 M (fun x => h x x) :=
  Definable.iff_of_equiv (fun xs => by simp)
    (Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) hh)

omit hM in
lemma DefFn1.eq_self {f : M → M} (hf : DefFn1 M f) : Def1 M (fun x => f x = x) :=
  Definable.iff_of_equiv (fun xs => by simp)
    (Definable.reindex (g := (![0, 0] : Fin 2 → Fin 1)) hf)

omit hM in
lemma DefFn1.eq_fn {f g : M → M} (hf : DefFn1 M f) (hg : DefFn1 M g) :
    Def1 M (fun x => f x = g x) :=
  (Def1.ex_of_def2 (hf.and hg)).iff_of_equiv fun x =>
    ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨g x, h, rfl⟩⟩

/-- First projection of a Kuratowski ordered pair (`emptyM M` if not a pair). -/
noncomputable def fstM (p : M) : M :=
  open Classical in
  if h : ∃ a b : M, p = opairM a b then Classical.choose h else emptyM M

/-- Second projection of a Kuratowski ordered pair (`emptyM M` if not a pair). -/
noncomputable def sndM (p : M) : M :=
  open Classical in
  if h : ∃ b a : M, p = opairM a b then Classical.choose h else emptyM M

@[simp]
lemma fstM_opairM (a b : M) : fstM (opairM a b) = a := by
  dsimp only [fstM]
  have h : ∃ a' b' : M, opairM a b = opairM a' b' := ⟨a, b, rfl⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨b', hb'⟩ := Classical.choose_spec h
  exact (opairM_inj hb').1.symm

@[simp]
lemma sndM_opairM (a b : M) : sndM (opairM a b) = b := by
  dsimp only [sndM]
  have h : ∃ b' a' : M, opairM a b = opairM a' b' := ⟨b, a, rfl⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨a', ha'⟩ := Classical.choose_spec h
  exact (opairM_inj ha').2.symm

lemma defFn1_fstM : DefFn1 M (fstM (M := M)) := by
  have hrel : Def2 M (fun p a => ∃ b : M, opairM a b = p) :=
    Def2.ex_of_def3 (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM))
  have hex : Def1 M (fun p => ∃ a : M, ∃ b : M, opairM a b = p) := Def1.ex_of_def2 hrel
  refine (hrel.or ((Def2.of_def1_left hex.not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun p a => ?_
  dsimp only [fstM]
  by_cases h : ∃ a' b' : M, p = opairM a' b'
  · simp only [h, ↓reduceDIte]
    obtain ⟨b₀, hb₀⟩ := Classical.choose_spec h
    constructor
    · rintro (⟨b, hba⟩ | ⟨hnot, _⟩)
      · exact (opairM_inj (hb₀.symm.trans hba.symm)).1
      · exact (hnot ⟨Classical.choose h, b₀, hb₀.symm⟩).elim
    · rintro rfl; exact Or.inl ⟨b₀, hb₀.symm⟩
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (⟨b, hba⟩ | ⟨_, ha0⟩)
      · exact (h ⟨a, b, hba.symm⟩).elim
      · exact ha0.symm
    · rintro rfl; exact Or.inr ⟨fun ⟨a', b', hab⟩ => h ⟨a', b', hab.symm⟩, rfl⟩

lemma defFn1_sndM : DefFn1 M (sndM (M := M)) := by
  have hrel : Def2 M (fun p b => ∃ a : M, opairM a b = p) :=
    Def2.ex_of_def3 (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 1, 0] : Fin 3 → Fin 3)) defFn2_opairM))
  have hex : Def1 M (fun p => ∃ b : M, ∃ a : M, opairM a b = p) := Def1.ex_of_def2 hrel
  refine (hrel.or ((Def2.of_def1_left hex.not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun p b => ?_
  dsimp only [sndM]
  by_cases h : ∃ b' a' : M, p = opairM a' b'
  · simp only [h, ↓reduceDIte]
    obtain ⟨a₀, ha₀⟩ := Classical.choose_spec h
    constructor
    · rintro (⟨a, hab⟩ | ⟨hnot, _⟩)
      · exact (opairM_inj (ha₀.symm.trans hab.symm)).2
      · exact (hnot ⟨Classical.choose h, a₀, ha₀.symm⟩).elim
    · rintro rfl; exact Or.inl ⟨a₀, ha₀.symm⟩
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (⟨a, hab⟩ | ⟨_, hb0⟩)
      · exact (h ⟨b, a, hab.symm⟩).elim
      · exact hb0.symm
    · rintro rfl; exact Or.inr ⟨fun ⟨b', a', hab⟩ => h ⟨b', a', hab.symm⟩, rfl⟩

lemma defFn2_funsM : DefFn2 M (funsM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ IsFuncM (xs 3) (xs 0) (xs 1)) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 0, 1] : Fin 3 → Fin 4)) def3_isFuncM))
  exact (Definable.all h4).iff_of_equiv fun xs => by
    exact ⟨fun h => extM fun f => mem_funsM.trans (h f).symm,
           fun h f => by change f ∈ₘ xs 2 ↔ IsFuncM f (xs 0) (xs 1); rw [← h]; exact mem_funsM⟩

/-- Direct image `funcImgM f A = {f ⬝ₘ a | a ∈ₘ A}` of a set `A` under an internal function `f`. -/
noncomputable def funcImgM (f A : M) : M :=
  imageM A (DefFn2.fix_left defFn2_appM f)

@[simp]
lemma mem_funcImgM {f A y : M} :
    y ∈ₘ funcImgM f A ↔ ∃ a : M, a ∈ₘ A ∧ (f ⬝ₘ a) = y :=
  mem_imageM _

lemma defFn2_funcImgM : DefFn2 M (funcImgM (M := M)) := by
  have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 1 ∧ (ys 0 ⬝ₘ ys 4) = ys 3) :=
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)).and
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![0, 4, 3] : Fin 3 → Fin 5)) defFn2_appM))
  have h4_rhs : Definable M (fun xs : Fin 4 → M => ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = xs 3) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff h4_rhs
  exact (Definable.all h4).iff_of_equiv fun xs => by
    exact ⟨fun h => extM fun y => mem_funcImgM.trans (h y).symm,
           fun h y => by change y ∈ₘ xs 2 ↔ ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = y; rw [← h]; exact mem_funcImgM⟩

lemma zero_mem_of_ne_empty {α : M} (hα : IsOrdinalM α) (hne : α ≠ emptyM M) :
    emptyM M ∈ₘ α := by
  rcases ord_trichotomy isOrdinalM_empty hα with h | h | h
  · exact h
  · exact (hne h.symm).elim
  · exact (notMem_emptyM _ h).elim

lemma cardM_eq_self {κ : M} (hκ : IsCardinalM κ) : cardM κ = κ := by
  have h1 : CardEqM (cardM κ) κ := cardM_cardEq κ
  rcases ord_trichotomy (cardM_isCardinal κ).1 hκ.1 with hlt | heq | hgt
  · exact (hκ.2 (cardM κ) hlt h1).elim
  · exact heq
  · exact ((cardM_isCardinal κ).2 κ hgt (cardEqM_symm h1)).elim

lemma omegaM_mem_isCardinal {n : M} (hn : n ∈ₘ omegaM M) : IsCardinalM n := by
  classical
  have hP : Def1 M (fun k => IsCardinalM k) := def1_isCardinalM
  refine omegaM_ind hP ⟨isOrdinalM_empty, fun β hβ _ => (notMem_emptyM β hβ).elim⟩
    (fun k hk ih => ⟨isOrdinalM_succ ih.1, fun β hβ hbij => ?_⟩) n hn
  have hle : CardLeM (succOrdM k) k := by
    have hβk : β ⊆ₘ k := by
      rcases mem_succOrdM.mp hβ with hβeq | hβk
      · rw [hβeq]; exact subM_refl k
      · exact ih.1.1 β hβk
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hbij)) (cardLeM_of_subM hβk)
  obtain ⟨f, hf⟩ := hle
  -- `k` is a cardinal, and if `k = ∅ₘ` then `succOrdM ∅ₘ` has `∅ₘ` mapping into `∅ₘ`, impossible.
  rcases ord_cases ih.1 with hk0 | ⟨m, hm_ord, hkm⟩ | hlim
  · exact notMem_emptyM _ (hk0 ▸ appM_mem hf.1 (mem_succOrdM.mpr (Or.inl rfl)))
  · -- Swap `f ⬝ₘ k` with `m` inside `k = succOrdM m` to obtain an injection `k → m`, contradicting `ih`!
    set y := f ⬝ₘ k
    have hyk : y ∈ₘ k := appM_mem hf.1 (mem_succOrdM.mpr (Or.inl rfl))
    have hmk : m ∈ₘ k := hkm ▸ mem_succOrdM.mpr (Or.inl rfl)
    let g : M → M := fun x => if (f ⬝ₘ x) = m then y else f ⬝ₘ x
    have hg_def : DefFn1 M g := by
      have h1 : Def2 M (fun x z => (f ⬝ₘ x) = m ∧ z = y) :=
        (Def2.of_def1_left (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const m))).and
          (Def2.of_def1_right (Def1.eq_const y))
      have h2 : Def2 M (fun x z => ¬ ((f ⬝ₘ x) = m) ∧ (f ⬝ₘ x) = z) :=
        (Def2.of_def1_left (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const m)).not).and
          (DefFn2.fix_left defFn2_appM f)
      refine (h1.or h2).iff_of_equiv fun x z => ?_
      dsimp only [g]
      by_cases hx : (f ⬝ₘ x) = m <;> simp [hx, eq_comm]
    have hg_mem : ∀ x : M, x ∈ₘ k → g x ∈ₘ m := by
      intro x hxk
      dsimp only [g]
      have hxk' : x ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hxk)
      have hfx_ne_y : (f ⬝ₘ x) ≠ y := fun h =>
        mem_irreflM k (hf.2 x hxk' k (mem_succOrdM.mpr (Or.inl rfl)) h ▸ hxk)
      split_ifs with hfxm
      · have hym : y ≠ m := fun h => hfx_ne_y (hfxm.trans h.symm)
        rcases mem_succOrdM.mp (hkm ▸ hyk) with heq | hlt
        · exact (hym heq).elim
        · exact hlt
      · rcases mem_succOrdM.mp (hkm ▸ appM_mem hf.1 hxk') with heq | hlt
        · exact (hfxm heq).elim
        · exact hlt
    have hg_inj : CardLeM k m := by
      refine ⟨mkFuncM k hg_def, isFuncM_mkFuncM hg_def hg_mem, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩
      rw [appM_mkFuncM hg_def hg_mem hx₁, appM_mkFuncM hg_def hg_mem hx₂] at heq
      have hx₁' : x₁ ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hx₁)
      have hx₂' : x₂ ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hx₂)
      dsimp only [g] at heq
      by_cases h1 : (f ⬝ₘ x₁) = m <;> by_cases h2 : (f ⬝ₘ x₂) = m <;> simp only [h1, h2, ↓reduceIte] at heq
      · exact hf.2 x₁ hx₁' x₂ hx₂' (h1.trans h2.symm)
      · exact (mem_irreflM k (hf.2 x₂ hx₂' k (mem_succOrdM.mpr (Or.inl rfl)) heq.symm ▸ hx₂)).elim
      · exact (mem_irreflM k (hf.2 x₁ hx₁' k (mem_succOrdM.mpr (Or.inl rfl)) heq ▸ hx₁)).elim
      · exact hf.2 x₁ hx₁' x₂ hx₂' heq
    exact not_cardLeM_of_ord_lt ih hmk hg_inj
  · exact (omegaM_minimal hk hlim).elim

lemma alephOmegaM_isInfCardinal : IsInfCardinalM (alephOmegaM M) := by
  refine ⟨⟨alephOmegaM_isOrdinal, fun β hβ hbij => ?_⟩, ?_⟩
  · rcases mem_alephOmegaM_iff.mp hβ with ⟨n, hn, hβn⟩
    have hcard_n : IsCardinalM (alephSeqM M ⬝ₘ n) := alephSeqM_isCardinal hn
    have hle1 : CardLeM (alephOmegaM M) β := cardLeM_of_cardEqM (cardEqM_symm hbij)
    have hle2 : CardLeM (alephSeqM M ⬝ₘ n) (alephOmegaM M) :=
      cardLeM_of_subM (alephOmegaM_isOrdinal.1 _ (alephSeqM_mem_alephOmegaM hn))
    exact not_cardLeM_of_ord_lt hcard_n hβn (cardLeM_trans hle2 hle1)
  · exact alephOmegaM_isOrdinal.1 (omegaM M) (alephSeqM_zero (M := M) ▸ alephSeqM_mem_alephOmegaM mem_omegaM_zero)

/-! ### 1. Internal `ωₘ` Arithmetic & Finite-Set Helpers -/

/-- For each `a : M`, the internal function `n ↦ a + n` on `ωₘ`. -/
lemma addFuncM_exists (a : M) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧
      (F ⬝ₘ emptyM M) = a ∧
      ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n) :=
  omega_rec a defFn1_succOrdM

noncomputable def addFuncM (a : M) : M :=
  Classical.choose (addFuncM_exists a)

lemma addFuncM_isFunc (a : M) : IsFuncM (addFuncM a) (omegaM M) (ranM (addFuncM a)) :=
  (Classical.choose_spec (addFuncM_exists a)).1

lemma addFuncM_zero (a : M) : (addFuncM a ⬝ₘ emptyM M) = a :=
  (Classical.choose_spec (addFuncM_exists a)).2.1

lemma addFuncM_succ (a : M) {n : M} (hn : n ∈ₘ omegaM M) :
    (addFuncM a ⬝ₘ succOrdM n) = succOrdM (addFuncM a ⬝ₘ n) :=
  (Classical.choose_spec (addFuncM_exists a)).2.2 n hn

lemma addFuncM_unique {a F : M}
    (hF : IsFuncM F (omegaM M) (ranM F))
    (h0 : (F ⬝ₘ emptyM M) = a)
    (hs : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n)) :
    F = addFuncM a := by
  have hP : Def1 M (fun n => (F ⬝ₘ n) = (addFuncM a ⬝ₘ n)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_appM F) (DefFn2.fix_left defFn2_appM (addFuncM a))
  have hpt : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) = (addFuncM a ⬝ₘ n) := by
    refine omegaM_ind hP ?_ (fun n hn ih => ?_)
    · rw [h0, addFuncM_zero]
    · rw [hs n hn, addFuncM_succ a hn, ih]
  exact isFuncM_ext hF (addFuncM_isFunc a) hpt

/-- Internal addition `addM a b` for `b ∈ₘ ωₘ`. -/
noncomputable def addM (a b : M) : M :=
  addFuncM a ⬝ₘ b

lemma addM_zero (a : M) : addM a (emptyM M) = a := addFuncM_zero a

lemma addM_succ (a : M) {n : M} (hn : n ∈ₘ omegaM M) :
    addM a (succOrdM n) = succOrdM (addM a n) := addFuncM_succ a hn

lemma defFn1_addFuncM : DefFn1 M (addFuncM (M := M)) := by
  have h1 : Def1 M (fun F => IsFuncM F (omegaM M) (ranM F)) :=
    (Def1.ex_of_def2 (defFn1_ranM.and
      (Def2.of_def3_second (omegaM M) def3_isFuncM))).iff_of_equiv fun F =>
      ⟨fun ⟨R, hR, hf⟩ => hR ▸ hf, fun h => ⟨ranM F, rfl, h⟩⟩
  have h2 : Def2 M (fun a F => (F ⬝ₘ emptyM M) = a) :=
    (Def2.of_def3_second (emptyM M) defFn2_appM).swap
  have h3 : Def1 M (fun F => ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n)) := by
    apply Def1.all_of_def2
    have hLHS : DefFn2 M (fun F n => F ⬝ₘ succOrdM n) := by
      have h4 : Definable M (fun xs : Fin 4 → M => succOrdM (xs 1) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_succOrdM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_appM))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨succOrdM (xs 1), rfl, h⟩⟩
    have hRHS : DefFn2 M (fun F n => succOrdM (F ⬝ₘ n)) := by
      have h4 : Definable M (fun xs : Fin 4 → M => (xs 0 ⬝ₘ xs 1) = xs 3 ∧ succOrdM (xs 3) = xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) defFn1_succOrdM))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, hv, hs⟩ => hv ▸ hs, fun h => ⟨xs 0 ⬝ₘ xs 1, rfl, h⟩⟩
    have heq : Def2 M (fun F n => (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n)) :=
      (Def2.ex_of_def3 (hLHS.and hRHS)).iff_of_equiv fun F n =>
        ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨succOrdM (F ⬝ₘ n), h, rfl⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const (omegaM M))).imp heq
  refine ((Def2.of_def1_right h1).and (h2.and (Def2.of_def1_right h3))).iff_of_equiv fun a F => ?_
  exact ⟨fun ⟨hF, h0, hs⟩ => (addFuncM_unique hF h0 hs).symm,
         fun h => h ▸ ⟨addFuncM_isFunc a, addFuncM_zero a, fun _ hn => addFuncM_succ a hn⟩⟩

lemma defFn2_addM : DefFn2 M (addM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => addFuncM (xs 0) = xs 3 ∧ (xs 3 ⬝ₘ xs 1) = xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_addFuncM)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 1, 2] : Fin 3 → Fin 4)) defFn2_appM))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨F, hF, ha⟩ => by rw [← hF] at ha; exact ha, fun h => ⟨addFuncM (xs 0), rfl, h⟩⟩

lemma addM_mem_omegaM {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    addM a b ∈ₘ omegaM M := by
  have hP : Def1 M (fun n => addM a n ∈ₘ omegaM M) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_addM a) (Def1.mem_const (omegaM M))
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rwa [addM_zero]
  · rw [addM_succ a hn]; exact mem_omegaM_succ ih

lemma addM_zero_left {b : M} (hb : b ∈ₘ omegaM M) : addM (emptyM M) b = b := by
  have hP : Def1 M (fun n => addM (emptyM M) n = n) :=
    (DefFn2.fix_left defFn2_addM (emptyM M)).eq_self
  refine omegaM_ind hP (addM_zero _) (fun n hn ih => ?_) b hb
  rw [addM_succ _ hn, ih]

lemma addM_succ_left {a b : M} (hb : b ∈ₘ omegaM M) :
    addM (succOrdM a) b = succOrdM (addM a b) := by
  have hP : Def1 M (fun n => addM (succOrdM a) n = succOrdM (addM a n)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_addM (succOrdM a))
      (DefFn1.comp (DefFn2.fix_left defFn2_addM a) defFn1_succOrdM)
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rw [addM_zero, addM_zero]
  · rw [addM_succ _ hn, addM_succ _ hn, ih]

lemma addM_comm {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    addM a b = addM b a := by
  have hP : Def1 M (fun n => addM a n = addM n a) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_addM a) (DefFn2.fix_right defFn2_addM a)
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rw [addM_zero, addM_zero_left ha]
  · rw [addM_succ a hn, addM_succ_left ha, ih]

lemma addM_assoc {a b c : M} (hb : b ∈ₘ omegaM M) (hc : c ∈ₘ omegaM M) :
    addM (addM a b) c = addM a (addM b c) := by
  have hP : Def1 M (fun n => addM (addM a b) n = addM a (addM b n)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_addM (addM a b))
      (DefFn1.comp (DefFn2.fix_left defFn2_addM b) (DefFn2.fix_left defFn2_addM a))
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) c hc
  · rw [addM_zero, addM_zero]
  · rw [addM_succ _ hn, addM_succ b hn, addM_succ a (addM_mem_omegaM hb hn), ih]

lemma addM_le_right {a b : M} (_ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    a ⊆ₘ addM a b := by
  have hP : Def1 M (fun n => a ⊆ₘ addM a n) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_addM a) (Def1.of_def2_left a def2_subM)
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rw [addM_zero]; exact subM_refl a
  · rw [addM_succ a hn]; exact subM_trans ih (fun _ hz => mem_succOrdM.mpr (Or.inr hz))

lemma addM_le_left {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    b ⊆ₘ addM a b := by
  rw [addM_comm ha hb]; exact addM_le_right hb ha

lemma addM_lt_addM_left {a b₁ b₂ : M} (_ha : a ∈ₘ omegaM M)
    (_hb₁ : b₁ ∈ₘ omegaM M) (hb₂ : b₂ ∈ₘ omegaM M) (hlt : b₁ ∈ₘ b₂) :
    addM a b₁ ∈ₘ addM a b₂ := by
  have hP : Def1 M (fun n => b₁ ∈ₘ n → addM a b₁ ∈ₘ addM a n) :=
    (Def1.of_def2_left b₁ Def2.mem).imp
      (Def1.comp_fn (DefFn2.fix_left defFn2_addM a) (Def1.of_def2_left (addM a b₁) Def2.mem))
  refine omegaM_ind hP (fun h0 => (notMem_emptyM _ h0).elim) (fun n hn ih hlt' => ?_) b₂ hb₂ hlt
  rw [addM_succ a hn, mem_succOrdM]
  rcases mem_succOrdM.mp hlt' with rfl | hlt''
  · exact Or.inl rfl
  · exact Or.inr (ih hlt'')

lemma addM_cancel_left {a b₁ b₂ : M} (ha : a ∈ₘ omegaM M)
    (hb₁ : b₁ ∈ₘ omegaM M) (hb₂ : b₂ ∈ₘ omegaM M) (heq : addM a b₁ = addM a b₂) :
    b₁ = b₂ := by
  rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hb₁)
    (isOrdinalM_mem omegaM_isOrdinal hb₂) with hlt | rfl | hgt
  · exact (mem_irreflM _ (heq ▸ addM_lt_addM_left ha hb₁ hb₂ hlt)).elim
  · rfl
  · exact (mem_irreflM _ (heq.symm ▸ addM_lt_addM_left ha hb₂ hb₁ hgt)).elim

lemma addM_cancel_right {a₁ a₂ b : M} (ha₁ : a₁ ∈ₘ omegaM M) (ha₂ : a₂ ∈ₘ omegaM M)
    (hb : b ∈ₘ omegaM M) (heq : addM a₁ b = addM a₂ b) :
    a₁ = a₂ := by
  rw [addM_comm ha₁ hb, addM_comm ha₂ hb] at heq
  exact addM_cancel_left hb ha₁ ha₂ heq

/-- Internal doubling `doubleM n = n + n` on `ωₘ`. -/
noncomputable def doubleM (n : M) : M := addM n n

lemma doubleM_zero : doubleM (emptyM M) = emptyM M := addM_zero _

lemma doubleM_succ {n : M} (hn : n ∈ₘ omegaM M) :
    doubleM (succOrdM n) = succOrdM (succOrdM (doubleM n)) := by
  rw [doubleM, addM_succ _ hn, addM_succ_left hn, doubleM]

lemma doubleM_mem_omegaM {n : M} (hn : n ∈ₘ omegaM M) : doubleM n ∈ₘ omegaM M :=
  addM_mem_omegaM hn hn

lemma defFn1_doubleM : DefFn1 M (doubleM (M := M)) :=
  DefFn2.diag_fn (h := addM) defFn2_addM

lemma two_succ_le_next {i j : M} (_hi : i ∈ₘ omegaM M) (hj : j ∈ₘ omegaM M) (hij : i ∈ₘ j) :
    succOrdM (succOrdM (doubleM i)) ⊆ₘ succOrdM (doubleM j) := by
  have hP : Def1 M (fun n => i ∈ₘ n → succOrdM (succOrdM (doubleM i)) ⊆ₘ succOrdM (doubleM n)) :=
    (Def1.of_def2_left i Def2.mem).imp
      (Def1.comp_fn (DefFn1.comp defFn1_doubleM defFn1_succOrdM)
        (Def1.of_def2_left (succOrdM (succOrdM (doubleM i))) def2_subM))
  refine omegaM_ind hP (fun h0 => (notMem_emptyM _ h0).elim) (fun n hn ih hlt => ?_) j hj hij
  rw [doubleM_succ hn]
  rcases mem_succOrdM.mp hlt with rfl | hin
  · exact fun _ hz => mem_succOrdM.mpr (Or.inr hz)
  · exact subM_trans (ih hin) (fun _ hz => mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr hz))))

/-- Internal triangular numbers `triM n = 0 + 1 + ... + n` on `ωₘ`. -/
lemma triFuncM_exists :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧
      (F ⬝ₘ emptyM M) = opairM (emptyM M) (emptyM M) ∧
      ∀ n : M, n ∈ₘ omegaM M →
        (F ⬝ₘ succOrdM n) = opairM (succOrdM (fstM (F ⬝ₘ n)))
          (addM (sndM (F ⬝ₘ n)) (succOrdM (fstM (F ⬝ₘ n)))) := by
  let step : M → M := fun p => opairM (succOrdM (fstM p)) (addM (sndM p) (succOrdM (fstM p)))
  have hstep : DefFn1 M step := by
    have hf1 : DefFn1 M (fun p => succOrdM (fstM p)) := DefFn1.comp defFn1_fstM defFn1_succOrdM
    have hf2 : DefFn1 M (fun p => addM (sndM p) (succOrdM (fstM p))) :=
      DefFn1.comp2 defFn1_sndM hf1 defFn2_addM
    exact DefFn1.comp2 hf1 hf2 defFn2_opairM
  exact omega_rec (opairM (emptyM M) (emptyM M)) hstep

noncomputable def triM (n : M) : M :=
  sndM (Classical.choose (triFuncM_exists (M := M)) ⬝ₘ n)

lemma triM_fst {n : M} (hn : n ∈ₘ omegaM M) :
    fstM (Classical.choose (triFuncM_exists (M := M)) ⬝ₘ n) = n := by
  set F := Classical.choose (triFuncM_exists (M := M))
  have hspec := Classical.choose_spec (triFuncM_exists (M := M))
  have hP : Def1 M (fun k => fstM (F ⬝ₘ k) = k) :=
    (DefFn1.comp (DefFn2.fix_left defFn2_appM F) defFn1_fstM).eq_self
  refine omegaM_ind hP ?_ (fun k hk ih => ?_) n hn
  · rw [hspec.2.1, fstM_opairM]
  · rw [hspec.2.2 k hk, fstM_opairM, ih]

lemma triM_zero : triM (emptyM M) = emptyM M := by
  have hspec := Classical.choose_spec (triFuncM_exists (M := M))
  rw [triM, hspec.2.1, sndM_opairM]

lemma triM_succ {n : M} (hn : n ∈ₘ omegaM M) :
    triM (succOrdM n) = addM (triM n) (succOrdM n) := by
  have hspec := Classical.choose_spec (triFuncM_exists (M := M))
  rw [triM, hspec.2.2 n hn, sndM_opairM, triM_fst hn, triM]

lemma defFn1_triM : DefFn1 M (triM (M := M)) :=
  DefFn1.comp (f := fun n => Classical.choose (triFuncM_exists (M := M)) ⬝ₘ n)
    (DefFn2.fix_left defFn2_appM (Classical.choose (triFuncM_exists (M := M)))) defFn1_sndM

lemma triM_mem_omegaM {n : M} (hn : n ∈ₘ omegaM M) : triM n ∈ₘ omegaM M := by
  have hP : Def1 M (fun k => triM k ∈ₘ omegaM M) :=
    Def1.comp_fn defFn1_triM (Def1.mem_const (omegaM M))
  refine omegaM_ind hP ?_ (fun k hk ih => ?_) n hn
  · rw [triM_zero]; exact mem_omegaM_zero
  · rw [triM_succ hk]; exact addM_mem_omegaM ih (mem_omegaM_succ hk)

lemma triM_mono {m n : M} (hm : m ∈ₘ omegaM M) (hn : n ∈ₘ omegaM M) (hmn : m ⊆ₘ n) :
    triM m ⊆ₘ triM n := by
  have hP : Def1 M (fun k => m ⊆ₘ k → triM m ⊆ₘ triM k) :=
    (Def1.of_def2_left m def2_subM).imp
      (Def1.comp_fn defFn1_triM (Def1.of_def2_left (triM m) def2_subM))
  refine omegaM_ind hP (fun h0 => ?_) (fun k hk ih hsub => ?_) n hn hmn
  · have hm0 : m = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (h0 z hz)
    rw [hm0]; exact subM_refl _
  · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm)
      (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hsub with hlt | rfl
    · rw [triM_succ hk]
      have hmk : m ⊆ₘ k := by
        rcases mem_succOrdM.mp hlt with rfl | hmk
        · exact subM_refl m
        · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 m hmk
      exact subM_trans (ih hmk) (addM_le_right (triM_mem_omegaM hk) (mem_omegaM_succ hk))
    · exact subM_refl _

/-- Internal Cantor pairing `cantorM i k = k + triM (i + k)` on `ωₘ ×ₘ ωₘ`. -/
noncomputable def cantorM (i k : M) : M :=
  addM k (triM (addM i k))

lemma defFn2_cantorM : DefFn2 M (cantorM (M := M)) := by
  have h1 : DefFn2 M (fun i k => triM (addM i k)) := by
    have h4 : Definable M (fun xs : Fin 4 → M => addM (xs 0) (xs 1) = xs 3 ∧ triM (xs 3) = xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_addM)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) defFn1_triM))
    exact (Definable.ex h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨s, hs, ht⟩ => by rw [← hs] at ht; exact ht, fun h => ⟨addM (xs 0) (xs 1), rfl, h⟩⟩
  have h4 : Definable M (fun xs : Fin 4 → M => triM (addM (xs 0) (xs 1)) = xs 3 ∧ addM (xs 1) (xs 3) = xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) h1)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 3, 2] : Fin 3 → Fin 4)) defFn2_addM))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨t, ht, ha⟩ => by rw [← ht] at ha; exact ha,
           fun h => ⟨triM (addM (xs 0) (xs 1)), rfl, h⟩⟩

lemma cantorM_mem_omegaM {i k : M} (hi : i ∈ₘ omegaM M) (hk : k ∈ₘ omegaM M) :
    cantorM i k ∈ₘ omegaM M :=
  addM_mem_omegaM hk (triM_mem_omegaM (addM_mem_omegaM hi hk))

lemma cantorM_inj {i₁ k₁ i₂ k₂ : M} (hi₁ : i₁ ∈ₘ omegaM M) (hk₁ : k₁ ∈ₘ omegaM M)
    (hi₂ : i₂ ∈ₘ omegaM M) (hk₂ : k₂ ∈ₘ omegaM M)
    (heq : cantorM i₁ k₁ = cantorM i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  set s₁ := addM i₁ k₁
  set s₂ := addM i₂ k₂
  have hs₁ : s₁ ∈ₘ omegaM M := addM_mem_omegaM hi₁ hk₁
  have hs₂ : s₂ ∈ₘ omegaM M := addM_mem_omegaM hi₂ hk₂
  have hle_lt : ∀ a b : M, a ∈ₘ omegaM M → b ∈ₘ omegaM M →
      addM b (triM (addM a b)) ∈ₘ triM (succOrdM (addM a b)) := by
    intro a b ha hb
    set s := addM a b
    have hs : s ∈ₘ omegaM M := addM_mem_omegaM ha hb
    rw [addM_comm hb (triM_mem_omegaM hs), triM_succ hs]
    have hlt : b ∈ₘ succOrdM s := by
      rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hb)
        (isOrdinalM_mem omegaM_isOrdinal hs)).mp (addM_le_left ha hb) with h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
    exact addM_lt_addM_left (triM_mem_omegaM hs) hb (mem_omegaM_succ hs) hlt
  have hs_eq : s₁ = s₂ := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hs₁)
      (isOrdinalM_mem omegaM_isOrdinal hs₂) with hlt | heqs | hgt
    · exfalso
      have hsucc_le : succOrdM s₁ ⊆ₘ s₂ := by
        intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzs
        · exact hlt
        · exact (isOrdinalM_mem omegaM_isOrdinal hs₂).1 s₁ hlt z hzs
      have h1 : cantorM i₁ k₁ ∈ₘ triM (succOrdM s₁) := hle_lt i₁ k₁ hi₁ hk₁
      have h2 : triM (succOrdM s₁) ⊆ₘ triM s₂ := triM_mono (mem_omegaM_succ hs₁) hs₂ hsucc_le
      have h3 : triM s₂ ⊆ₘ cantorM i₂ k₂ := addM_le_left hk₂ (triM_mem_omegaM hs₂)
      exact mem_irreflM _ (heq ▸ h3 _ (h2 _ h1))
    · exact heqs
    · exfalso
      have hsucc_le : succOrdM s₂ ⊆ₘ s₁ := by
        intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzs
        · exact hgt
        · exact (isOrdinalM_mem omegaM_isOrdinal hs₁).1 s₂ hgt z hzs
      have h1 : cantorM i₂ k₂ ∈ₘ triM (succOrdM s₂) := hle_lt i₂ k₂ hi₂ hk₂
      have h2 : triM (succOrdM s₂) ⊆ₘ triM s₁ := triM_mono (mem_omegaM_succ hs₂) hs₁ hsucc_le
      have h3 : triM s₁ ⊆ₘ cantorM i₁ k₁ := addM_le_left hk₁ (triM_mem_omegaM hs₁)
      exact mem_irreflM _ (heq.symm ▸ h3 _ (h2 _ h1))
  have hk_eq : k₁ = k₂ := by
    have h' : addM k₁ (triM s₁) = addM k₂ (triM s₁) := by
      dsimp only [cantorM] at heq
      rw [show addM i₂ k₂ = s₁ from hs_eq.symm] at heq
      exact heq
    exact addM_cancel_right hk₁ hk₂ (triM_mem_omegaM hs₁) h'
  have hi_eq : i₁ = i₂ := by
    dsimp only [s₁, s₂] at hs_eq
    rw [hk_eq] at hs_eq
    exact addM_cancel_right hi₁ hi₂ hk₂ hs_eq
  exact ⟨hi_eq, hk_eq⟩

/-- Every nonempty set `Y` with `CardLeM Y X` admits a surjection `f : X → Y`. -/
lemma exists_surj_of_cardLeM {X Y : M} (hYX : CardLeM Y X) (hne : ∃ y : M, y ∈ₘ Y) :
    ∃ f : M, IsFuncM f X Y ∧ ∀ y : M, y ∈ₘ Y → ∃ x : M, x ∈ₘ X ∧ (f ⬝ₘ x) = y := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨g, hg⟩ := hYX
  let F : M → M := fun x =>
    if h : ∃ y : M, y ∈ₘ Y ∧ (g ⬝ₘ y) = x then Classical.choose h else y₀
  have hrel : Def2 M (fun x y => y ∈ₘ Y ∧ (g ⬝ₘ y) = x) :=
    (Def2.of_def1_right (Def1.mem_const Y)).and (DefFn2.fix_left defFn2_appM g).swap
  have hF_def : DefFn1 M F := by
    have hex : Def1 M (fun x => ∃ y : M, y ∈ₘ Y ∧ (g ⬝ₘ y) = x) := Def1.ex_of_def2 hrel
    refine (hrel.or ((Def2.of_def1_left hex.not).and
      (Def2.of_def1_right (Def1.eq_const y₀)))).iff_of_equiv fun x z => ?_
    dsimp only [F]
    by_cases h : ∃ y, y ∈ₘ Y ∧ (g ⬝ₘ y) = x
    · simp only [h, ↓reduceDIte]
      have hch := Classical.choose_spec h
      constructor
      · rintro (⟨hzY, hgz⟩ | ⟨hnot, _⟩)
        · exact hg.2 _ hch.1 _ hzY (hch.2.trans hgz.symm)
        · exact (hnot trivial).elim
      · rintro rfl; exact Or.inl hch
    · simp only [h, ↓reduceDIte]
      constructor
      · rintro (⟨hzY, hgz⟩ | ⟨_, hzy⟩)
        · exact (h ⟨z, hzY, hgz⟩).elim
        · exact hzy.symm
      · rintro rfl; exact Or.inr ⟨not_false, rfl⟩
  have hF_mem : ∀ x : M, x ∈ₘ X → F x ∈ₘ Y := by
    intro x _
    dsimp only [F]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hy₀
  refine ⟨mkFuncM X hF_def, isFuncM_mkFuncM hF_def hF_mem, fun y hy => ?_⟩
  refine ⟨g ⬝ₘ y, appM_mem hg.1 hy, ?_⟩
  rw [appM_mkFuncM hF_def hF_mem (appM_mem hg.1 hy)]
  dsimp only [F]
  have hex : ∃ y', y' ∈ₘ Y ∧ (g ⬝ₘ y') = (g ⬝ₘ y) := ⟨y, hy, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hg.2 _ (Classical.choose_spec hex).1 _ hy (Classical.choose_spec hex).2

/-- The union of a finite family of finite sets is finite. -/
lemma isFiniteM_sUnion_fin {I : M} (hI : IsFiniteM I) (hmem : ∀ A : M, A ∈ₘ I → IsFiniteM A) :
    IsFiniteM (sUnionM I) := by
  obtain ⟨n, hn, hbij⟩ := hI
  obtain ⟨f, hf⟩ := cardEqM_symm hbij
  have hP : Def1 M (fun k => ∀ g : M, IsFuncM g k I → IsFiniteM (sUnionM (ranM g))) := by
    apply Def1.all_of_def2
    have h1 : Def2 M (fun k g => IsFuncM g k I) :=
      Def2.of_def3_third I
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM))
    have h2 : Def1 M (fun g => IsFiniteM (sUnionM (ranM g))) :=
      Def1.comp_fn (DefFn1.comp defFn1_ranM defFn1_sUnionM) def1_isFiniteM
    exact h1.imp (Def2.of_def1_right h2)
  have hfin : IsFiniteM (sUnionM (ranM f)) := by
    refine omegaM_ind hP (fun g hg0 => ?_) (fun k hk ih g hg' => ?_) n hn f hf.1.1
    · have hrg : sUnionM (ranM g) = emptyM M := by
        apply eq_emptyM_iff.mpr; intro x hx
        rcases mem_sUnionM.mp hx with ⟨A, hA, _⟩
        rcases mem_ranM.mp hA with ⟨a, ha⟩
        exact notMem_emptyM a (opairM_mem_prodM.mp (hg0.1 _ ha)).1
      rw [hrg]; exact isFiniteM_empty
    · have hrest : IsFuncM (restrictM g k) k I :=
        isFuncM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz))
      have hsub_eq : sUnionM (ranM g) = sUnionM (ranM (restrictM g k)) ∪ₘ (g ⬝ₘ k) := by
        apply extM; intro x
        rw [mem_sUnionM, mem_unionM, mem_sUnionM]
        constructor
        · rintro ⟨A, hA, hxA⟩
          rcases mem_ranM.mp hA with ⟨a, ha⟩
          have ha_s : a ∈ₘ succOrdM k := (opairM_mem_prodM.mp (hg'.1 _ ha)).1
          have hga : (g ⬝ₘ a) = A := appM_eq_of_mem hg' ha
          rcases mem_succOrdM.mp ha_s with rfl | hak
          · exact Or.inr (hga.symm ▸ hxA)
          · refine Or.inl ⟨A, mem_ranM.mpr ⟨a, ?_⟩, hxA⟩
            rw [← hga, ← appM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak]
            exact opairM_appM_mem hrest hak
        · rintro (⟨A, hA, hxA⟩ | hxk)
          · rcases mem_ranM.mp hA with ⟨a, ha⟩
            have hak : a ∈ₘ k := (opairM_mem_prodM.mp (hrest.1 _ ha)).1
            have hga : (restrictM g k ⬝ₘ a) = A := appM_eq_of_mem hrest ha
            rw [appM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak] at hga
            exact ⟨A, mem_ranM.mpr ⟨a, hga ▸ opairM_appM_mem hg' (mem_succOrdM.mpr (Or.inr hak))⟩, hxA⟩
          · exact ⟨g ⬝ₘ k, mem_ranM.mpr ⟨k, opairM_appM_mem hg' (mem_succOrdM.mpr (Or.inl rfl))⟩, hxk⟩
      rw [hsub_eq]
      exact isFiniteM_union (ih _ hrest) (hmem _ (appM_mem hg' (mem_succOrdM.mpr (Or.inl rfl))))
  have hran : ranM f = I := by
    apply extM; intro A
    constructor
    · intro hA
      rcases mem_ranM.mp hA with ⟨a, ha⟩
      exact (opairM_mem_prodM.mp (hf.1.1.1 _ ha)).2
    · intro hA
      obtain ⟨a, ha, hfa⟩ := hf.2 A hA
      exact mem_ranM.mpr ⟨a, hfa ▸ opairM_appM_mem hf.1.1 ha⟩
  rwa [hran] at hfin

/-- Every finite subset of `ωₘ` has a strict upper bound in `ωₘ`. -/
lemma exists_bound_of_fin_sub_omegaM {A : M} (hA : A ∈ₘ finSubM (omegaM M)) :
    ∃ N : M, N ∈ₘ omegaM M ∧ ∀ a : M, a ∈ₘ A → a ∈ₘ N := by
  have hAsub : A ⊆ₘ omegaM M := (mem_finSubM.mp hA).1
  have hAfin : IsFiniteM A := (mem_finSubM.mp hA).2
  obtain ⟨k, hk, hbij⟩ := hAfin
  obtain ⟨f, hf⟩ := cardEqM_symm hbij
  have hP : Def1 M (fun n => ∀ g : M, IsFuncM g n (omegaM M) →
      ∃ N : M, N ∈ₘ omegaM M ∧ ∀ a : M, a ∈ₘ n → (g ⬝ₘ a) ∈ₘ N) := by
    apply Def1.all_of_def2
    have h1 : Def2 M (fun n g => IsFuncM g n (omegaM M)) :=
      Def2.of_def3_third (omegaM M)
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM))
    have h2 : Def2 M (fun n g => ∃ N, N ∈ₘ omegaM M ∧ ∀ a, a ∈ₘ n → (g ⬝ₘ a) ∈ₘ N) := by
      apply Def2.ex_of_def3
      refine (Def3.of_def1_2 (Def1.mem_const (omegaM M))).and ?_
      have h4_1 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)
      have h4_2 : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 3) ∈ₘ xs 2) := by
        have h5 : Definable M (fun ys : Fin 5 → M => (ys 1 ⬝ₘ ys 3) = ys 4 ∧ ys 4 ∈ₘ ys 2) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 3, 4] : Fin 3 → Fin 5)) defFn2_appM)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 2] : Fin 2 → Fin 5)) Def2.mem))
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 1 ⬝ₘ xs 3, rfl, h⟩⟩
      exact (Definable.all (h4_1.imp h4_2)).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact h1.imp h2
  have hf_om : IsFuncM f k (omegaM M) :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hf.1.1.1 p hp) with ⟨a, ha, b, hb, rfl⟩
      exact opairM_mem_prodM.mpr ⟨ha, hAsub b hb⟩,
     fun a ha => by
      obtain ⟨b, hb, hab, huniq⟩ := hf.1.1.2 a ha
      exact ⟨b, hAsub b hb, hab, huniq⟩⟩
  obtain ⟨N, hN, hbd⟩ := omegaM_ind hP
    (fun _ _ => ⟨emptyM M, mem_omegaM_zero, fun a ha => (notMem_emptyM a ha).elim⟩)
    (fun m _hm ih g hg' => by
      obtain ⟨N₁, hN₁, hbd₁⟩ := ih (restrictM g m)
        (isFuncM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)))
      have hgm : (g ⬝ₘ m) ∈ₘ omegaM M := appM_mem hg' (mem_succOrdM.mpr (Or.inl rfl))
      set N₂ := succOrdM (N₁ ∪ₘ (g ⬝ₘ m))
      have hN₂ : N₂ ∈ₘ omegaM M := by
        rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hN₁)
          (isOrdinalM_mem omegaM_isOrdinal hgm) with heq | heq
        · show succOrdM (N₁ ∪ₘ (g ⬝ₘ m)) ∈ₘ omegaM M
          rw [heq]; exact mem_omegaM_succ hN₁
        · show succOrdM (N₁ ∪ₘ (g ⬝ₘ m)) ∈ₘ omegaM M
          rw [heq]; exact mem_omegaM_succ hgm
      refine ⟨N₂, hN₂, fun a ha => ?_⟩
      rcases mem_succOrdM.mp ha with h_eq | ham
      · rw [h_eq]
        rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hN₁)
          (isOrdinalM_mem omegaM_isOrdinal hgm) with heq | heq
        · show (g ⬝ₘ m) ∈ₘ succOrdM (N₁ ∪ₘ (g ⬝ₘ m))
          rw [heq, mem_succOrdM]
          have hsub : (g ⬝ₘ m) ⊆ₘ N₁ := fun z hz => heq ▸ mem_unionM.mpr (Or.inr hz)
          rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hgm)
            (isOrdinalM_mem omegaM_isOrdinal hN₁)).mp hsub with hlt | heq'
          · exact Or.inr hlt
          · exact Or.inl heq'
        · show (g ⬝ₘ m) ∈ₘ succOrdM (N₁ ∪ₘ (g ⬝ₘ m))
          rw [heq]; exact mem_succOrdM.mpr (Or.inl rfl)
      · have hga : (g ⬝ₘ a) ∈ₘ N₁ := by
          rw [← appM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) ham]
          exact hbd₁ a ham
        exact mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inl hga)))) k hk f hf_om
  refine ⟨N, hN, fun a ha => ?_⟩
  obtain ⟨j, hj, hfj⟩ := hf.2 a ha
  exact hfj ▸ hbd j hj

/-- Disjoint union of finite sets of sizes `k, m ∈ₘ ωₘ` has size `addM k m`. -/
lemma cardEqM_union_disjoint_fin {A B k m : M} (hk : k ∈ₘ omegaM M) (hm : m ∈ₘ omegaM M)
    (hA : CardEqM A k) (hB : CardEqM B m) (hdisj : ∀ x : M, x ∈ₘ A → ¬ (x ∈ₘ B)) :
    CardEqM (A ∪ₘ B) (addM k m) := by
  classical
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  let h : M → M := fun x => if x ∈ₘ A then f ⬝ₘ x else addM k (g ⬝ₘ x)
  have hh_def : DefFn1 M h := by
    have h1 : Def2 M (fun x y => x ∈ₘ A ∧ (f ⬝ₘ x) = y) :=
      (Def2.of_def1_left (Def1.mem_const A)).and (DefFn2.fix_left defFn2_appM f)
    have h2 : Def2 M (fun x y => ¬ (x ∈ₘ A) ∧ addM k (g ⬝ₘ x) = y) :=
      (Def2.of_def1_left (Def1.mem_const A).not).and
        (DefFn1.comp (DefFn2.fix_left defFn2_appM g) (DefFn2.fix_left defFn2_addM k))
    refine (h1.or h2).iff_of_equiv fun x y => ?_
    dsimp only [h]
    by_cases hx : x ∈ₘ A <;> simp [hx]
  have hh_mem : ∀ x : M, x ∈ₘ (A ∪ₘ B) → h x ∈ₘ addM k m := by
    intro x hx
    dsimp only [h]
    split_ifs with hxA
    · exact addM_le_right hk hm _ (appM_mem hf.1.1 hxA)
    · have hxB : x ∈ₘ B := (mem_unionM.mp hx).resolve_left hxA
      have hgx : (g ⬝ₘ x) ∈ₘ m := appM_mem hg.1.1 hxB
      exact addM_lt_addM_left hk (omegaM_isOrdinal.1 m hm _ hgx) hm hgx
  refine ⟨mkFuncM (A ∪ₘ B) hh_def, ⟨isFuncM_mkFuncM hh_def hh_mem, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩,
    fun y hy => ?_⟩
  · rw [appM_mkFuncM hh_def hh_mem hx₁, appM_mkFuncM hh_def hh_mem hx₂] at heq
    dsimp only [h] at heq
    by_cases h1 : x₁ ∈ₘ A <;> by_cases h2 : x₂ ∈ₘ A <;> simp only [h1, h2, ↓reduceIte] at heq
    · exact hf.1.2 _ h1 _ h2 heq
    · exfalso
      have hx₂B : x₂ ∈ₘ B := (mem_unionM.mp hx₂).resolve_left h2
      have hlt1 : (f ⬝ₘ x₁) ∈ₘ k := appM_mem hf.1.1 h1
      have hle2 : k ⊆ₘ addM k (g ⬝ₘ x₂) :=
        addM_le_right hk (omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₂B))
      have hbad : (f ⬝ₘ x₁) ∈ₘ (f ⬝ₘ x₁) := by
        conv_rhs => rw [heq]
        exact hle2 _ hlt1
      exact mem_irreflM _ hbad
    · exfalso
      have hx₁B : x₁ ∈ₘ B := (mem_unionM.mp hx₁).resolve_left h1
      have hlt2 : (f ⬝ₘ x₂) ∈ₘ k := appM_mem hf.1.1 h2
      have hle1 : k ⊆ₘ addM k (g ⬝ₘ x₁) :=
        addM_le_right hk (omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₁B))
      have hbad : (f ⬝ₘ x₂) ∈ₘ (f ⬝ₘ x₂) := by
        conv_rhs => rw [← heq]
        exact hle1 _ hlt2
      exact mem_irreflM _ hbad
    · have hx₁B : x₁ ∈ₘ B := (mem_unionM.mp hx₁).resolve_left h1
      have hx₂B : x₂ ∈ₘ B := (mem_unionM.mp hx₂).resolve_left h2
      have hg1 : (g ⬝ₘ x₁) ∈ₘ omegaM M := omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₁B)
      have hg2 : (g ⬝ₘ x₂) ∈ₘ omegaM M := omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₂B)
      exact hg.1.2 _ hx₁B _ hx₂B (addM_cancel_left hk hg1 hg2 heq)
  · rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ (addM_mem_omegaM hk hm) y hy))
      (isOrdinalM_mem omegaM_isOrdinal hk) with hlt | rfl | hgt
    · obtain ⟨x, hxA, hfx⟩ := hf.2 y hlt
      refine ⟨x, mem_unionM.mpr (Or.inl hxA), ?_⟩
      rw [appM_mkFuncM hh_def hh_mem (mem_unionM.mpr (Or.inl hxA))]
      simp [h, hxA, hfx]
    · have hm_ne : emptyM M ∈ₘ m := by
        rcases ord_cases (isOrdinalM_mem omegaM_isOrdinal hm) with hm0 | ⟨m', hm', rfl⟩ | hlim
        · rw [hm0, addM_zero] at hy; exact (mem_irreflM _ hy).elim
        · exact zero_mem_of_ne_empty (isOrdinalM_succ hm') (fun h0 =>
            notMem_emptyM m' (h0 ▸ mem_succOrdM.mpr (Or.inl rfl)))
        · exact (omegaM_minimal hm hlim).elim
      obtain ⟨x, hxB, hgx⟩ := hg.2 (emptyM M) hm_ne
      refine ⟨x, mem_unionM.mpr (Or.inr hxB), ?_⟩
      rw [appM_mkFuncM hh_def hh_mem (mem_unionM.mpr (Or.inr hxB))]
      have hxA : ¬ (x ∈ₘ A) := fun hA => hdisj x hA hxB
      simp [h, hxA, hgx, addM_zero]
    · have hex_j : ∃ j : M, j ∈ₘ m ∧ addM k j = y := by
        have hP : Def1 M (fun n => ∀ z : M, k ∈ₘ z → z ∈ₘ addM k n → ∃ j : M, j ∈ₘ n ∧ addM k j = z) := by
          apply Def1.all_of_def2
          have h1 : Def2 M (fun n z => k ∈ₘ z ∧ z ∈ₘ addM k n) :=
            (Def2.of_def1_right (Def1.of_def2_left k Def2.mem)).and
              ((Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_addM k)).and
                (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun n z =>
                ⟨fun ⟨a, ha, hza⟩ => by dsimp only at ha; rwa [ha], fun hz => ⟨addM k n, rfl, hz⟩⟩)
          have h2 : Def2 M (fun n z => ∃ j, j ∈ₘ n ∧ addM k j = z) :=
            Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and
              (Def3.of_def2_12 (DefFn2.fix_left defFn2_addM k).swap))
          exact (h1.imp h2).iff_of_equiv fun _ _ => and_imp
        refine omegaM_ind hP (fun z hkz hz0 => ?_) (fun n hn ih z hkz hz' => ?_) m hm y hgt hy
        · rw [addM_zero] at hz0; exact (mem_asymmM hkz hz0).elim
        · rw [addM_succ k hn, mem_succOrdM] at hz'
          rcases hz' with rfl | hzn
          · exact ⟨n, mem_succOrdM.mpr (Or.inl rfl), rfl⟩
          · obtain ⟨j, hjn, hjz⟩ := ih z hkz hzn
            exact ⟨j, mem_succOrdM.mpr (Or.inr hjn), hjz⟩
      obtain ⟨j, hjm, hkj⟩ := hex_j
      obtain ⟨x, hxB, hgx⟩ := hg.2 j hjm
      refine ⟨x, mem_unionM.mpr (Or.inr hxB), ?_⟩
      rw [appM_mkFuncM hh_def hh_mem (mem_unionM.mpr (Or.inr hxB))]
      have hxA : ¬ (x ∈ₘ A) := fun hA => hdisj x hA hxB
      simp [h, hxA, hgx, hkj]

/-- Canonical `∈ₘ`-least ordinal `α` satisfying `R x α` (or `emptyM M` if none exists). -/
noncomputable def ordMinM (R : M → M → Prop) (hR : Def2 M R) (x : M) : M :=
  open Classical in
  if h : ∃ α : M, IsOrdinalM α ∧ R x α then
    Classical.choose (ord_least (Def1.of_def2_left x hR) h)
  else emptyM M

lemma ordMinM_spec {R : M → M → Prop} (hR : Def2 M R) {x : M}
    (h : ∃ α : M, IsOrdinalM α ∧ R x α) :
    IsOrdinalM (ordMinM R hR x) ∧ R x (ordMinM R hR x) ∧
      ∀ β : M, β ∈ₘ ordMinM R hR x → ¬ R x β := by
  dsimp only [ordMinM]
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (ord_least (Def1.of_def2_left x hR) h)

lemma defFn1_ordMinM {R : M → M → Prop} (hR : Def2 M R) :
    DefFn1 M (ordMinM R hR) := by
  have hmin : Def2 M (fun x y => IsOrdinalM y ∧ R x y ∧ ∀ β : M, β ∈ₘ y → ¬ R x β) := by
    have hno : Def2 M (fun x y => ∀ β : M, β ∈ₘ y → ¬ R x β) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02 hR).not)
    exact (Def2.of_def1_right def1_isOrdinalM).and (hR.and hno)
  have hex : Def1 M (fun x => ∃ α : M, IsOrdinalM α ∧ R x α) :=
    Def1.ex_of_def2 ((Def2.of_def1_right def1_isOrdinalM).and hR)
  refine (hmin.or ((Def2.of_def1_left hex.not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun x y => ?_
  dsimp only [ordMinM]
  by_cases h : ∃ α : M, IsOrdinalM α ∧ R x α
  · simp only [h, ↓reduceDIte]
    have hch := Classical.choose_spec (ord_least (Def1.of_def2_left x hR) h)
    constructor
    · rintro (⟨hy_ord, hRxy, hy_min⟩ | ⟨hnot, _⟩)
      · rcases ord_trichotomy hch.1 hy_ord with hlt | heq | hgt
        · exact (hy_min _ hlt hch.2.1).elim
        · exact heq
        · exact (hch.2.2 _ hgt hRxy).elim
      · exact (hnot trivial).elim
    · rintro rfl; exact Or.inl hch
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (⟨hy_ord, hRxy, _⟩ | ⟨_, hy0⟩)
      · exact (h ⟨y, hy_ord, hRxy⟩).elim
      · exact hy0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

/-! ### 2. Skolem-Hull Definability, Finite Support & Cardinality Bound -/

/-- Internal predicate asserting that `C` is closed under every finitary operation `f ∈ₘ Ops`. -/
def IsOpsClosedM (Ops C : M) : Prop :=
  ∀ f n t : M, f ∈ₘ Ops → n ∈ₘ omegaM M → IsFuncM t n C → t ∈ₘ domM f → (f ⬝ₘ t) ∈ₘ C

lemma def1_isOpsClosedM (Ops : M) : Def1 M (fun C => IsOpsClosedM Ops C) := by
  have hdom : Def2 M (fun f t => t ∈ₘ domM f) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
      fun f t => ⟨fun ⟨d, hd, htd⟩ => hd ▸ htd, fun h => ⟨domM f, rfl, h⟩⟩
  have h4_hyp : Definable M (fun xs : Fin 4 → M =>
      xs 1 ∈ₘ Ops ∧ xs 2 ∈ₘ omegaM M ∧ IsFuncM (xs 3) (xs 2) (xs 0) ∧ xs 3 ∈ₘ domM (xs 1)) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.mem_const Ops))).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM M)))).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2, 0] : Fin 3 → Fin 4)) def3_isFuncM)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) hdom))))
  have h4_concl : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 3) ∈ₘ xs 0) := by
    have h5 : Definable M (fun ys : Fin 5 → M => (ys 1 ⬝ₘ ys 3) = ys 4 ∧ ys 4 ∈ₘ ys 0) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![1, 3, 4] : Fin 3 → Fin 5)) defFn2_appM)).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem))
    exact (Definable.ex h5).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 1 ⬝ₘ xs 3, rfl, h⟩⟩
  have h3 : Definable M (fun xs : Fin 3 → M =>
      ∀ t, xs 1 ∈ₘ Ops → xs 2 ∈ₘ omegaM M → IsFuncM t (xs 2) (xs 0) → t ∈ₘ domM (xs 1) →
        (xs 1 ⬝ₘ t) ∈ₘ xs 0) :=
    (Definable.all (h4_hyp.imp h4_concl)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h t h1 h2 h3 h4 => h t ⟨h1, h2, h3, h4⟩,
             fun h t ⟨h1, h2, h3, h4⟩ => h t h1 h2 h3 h4⟩
  have h2 : Def2 M (fun C f => ∀ n t, f ∈ₘ Ops → n ∈ₘ omegaM M → IsFuncM t n C → t ∈ₘ domM f →
      (f ⬝ₘ t) ∈ₘ C) :=
    (Definable.all h3).iff_of_equiv fun xs => by simp [Fin.snoc]
  exact (Def1.all_of_def2 h2).iff_of_equiv fun C => Iff.rfl

lemma mem_hullM_iff_forall_closed {U Ops A y : M} (hOps : IsAlgOpsM U Ops) :
    y ∈ₘ hullM U Ops A ↔
      ∀ C : M, C ∈ₘ powersetM U → (A ∩ₘ U) ⊆ₘ C → IsOpsClosedM Ops C → y ∈ₘ C := by
  constructor
  · intro hy C _ hAC hC
    exact hullM_minimal hAC hC y hy
  · intro hall
    exact hall (hullM U Ops A) (mem_powersetM.mpr hullM_sub_U) subM_hullM
      (fun _ _ _ hf hn ht htdom => hullM_closed hOps hf hn ht htdom)

lemma defFn1_hullM {U Ops : M} (hOps : IsAlgOpsM U Ops) :
    DefFn1 M (fun A => hullM U Ops A) := by
  have hAU : Def2 M (fun A C => (A ∩ₘ U) ⊆ₘ C) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_right defFn2_interM U)).and
      (Def3.of_def2_12 def2_subM.swap))).iff_of_equiv fun A C =>
      ⟨fun ⟨I, hI, hIC⟩ => by dsimp only at hI; rwa [hI], fun h => ⟨A ∩ₘ U, rfl, h⟩⟩
  have h3_hyp : Def3 M (fun A _ C => C ∈ₘ powersetM U ∧ (A ∩ₘ U) ⊆ₘ C ∧ IsOpsClosedM Ops C) :=
    (Def3.of_def1_2 (Def1.mem_const (powersetM U))).and
      ((Def3.of_def2_02 hAU).and (Def3.of_def1_2 (def1_isOpsClosedM Ops)))
  have hmem : Def2 M (fun A y => y ∈ₘ hullM U Ops A) :=
    (Def2.all_of_def3 (h3_hyp.imp (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun A y =>
      ⟨fun h => (mem_hullM_iff_forall_closed hOps).mpr fun C h1 h2 h3 => h C ⟨h1, h2, h3⟩,
       fun h C ⟨h1, h2, h3⟩ => (mem_hullM_iff_forall_closed hOps).mp h C h1 h2 h3⟩
  have h3_ext : Def3 M (fun A H y => y ∈ₘ H ↔ y ∈ₘ hullM U Ops A) :=
    (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 hmem)
  exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun A H =>
    ⟨fun h => (extM h).symm, fun h y => by rw [h]⟩

/-- Finite-support property of `hullM`: every element of `hullM U Ops A` lies in `hullM U Ops B`
for some finite subset `B ⊆ₘ A ∩ₘ U`. -/
theorem hullM_finite_support {U Ops A y : M} (hOps : IsAlgOpsM U Ops)
    (hy : y ∈ₘ hullM U Ops A) :
    ∃ B : M, B ∈ₘ finSubM (A ∩ₘ U) ∧ y ∈ₘ hullM U Ops B := by
  have hmemH : Def2 M (fun x B => x ∈ₘ hullM U Ops B) :=
    (Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_hullM hOps)).and
      (Def3.of_def2_02 Def2.mem))).iff_of_equiv fun x B =>
      ⟨fun ⟨H, hH, hxH⟩ => by dsimp only at hH; rwa [hH], fun h => ⟨hullM U Ops B, rfl, h⟩⟩
  have hdefC : Def1 M (fun x => ∃ B : M, B ∈ₘ finSubM (A ∩ₘ U) ∧ x ∈ₘ hullM U Ops B) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (finSubM (A ∩ₘ U)))).and hmemH)
  set C := sepM U hdefC
  have hAC : (A ∩ₘ U) ⊆ₘ C := by
    intro a ha
    refine (mem_sepM hdefC).mpr ⟨(mem_interM.mp ha).2, singM a, ?_, ?_⟩
    · refine mem_finSubM.mpr ⟨fun z hz => (mem_singM.mp hz) ▸ ha, ?_⟩
      have hsing_eq : singM a = insertM a (emptyM M) := extM fun z => by
        rw [mem_singM, mem_insertM]; exact ⟨Or.inl, fun h => h.elim id (fun h0 => (notMem_emptyM _ h0).elim)⟩
      rw [hsing_eq]; exact isFiniteM_insert isFiniteM_empty
    · exact subM_hullM a (mem_interM.mpr ⟨mem_singM.mpr rfl, (mem_interM.mp ha).2⟩)
  have hC_closed : IsOpsClosedM Ops C := by
    intro f n t hf hn ht htdom
    let wit : M → M := fun j =>
      sepM (finSubM (A ∩ₘ U))
        (Def1.comp_fn (defFn1_hullM hOps) (Def1.of_def2_left (t ⬝ₘ j) Def2.mem))
    have hwit_mem : ∀ j B : M, B ∈ₘ wit j ↔ B ∈ₘ finSubM (A ∩ₘ U) ∧ (t ⬝ₘ j) ∈ₘ hullM U Ops B :=
      fun j B => mem_sepM _
    have hwit_def : DefFn1 M wit := by
      have htH : Def2 M (fun j H => (t ⬝ₘ j) ∈ₘ H) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM t)).and
          (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv fun j H =>
          ⟨fun ⟨v, hv, hvm⟩ => by dsimp only at hv; rwa [hv], fun h => ⟨t ⬝ₘ j, rfl, h⟩⟩
      have h2_in : Def2 M (fun j B => B ∈ₘ finSubM (A ∩ₘ U) ∧ (t ⬝ₘ j) ∈ₘ hullM U Ops B) :=
        (Def2.of_def1_right (Def1.mem_const (finSubM (A ∩ₘ U)))).and
        ((Def2.ex_of_def3 ((Def3.of_def2_02 htH).and
          (Def3.of_def2_12 (defFn1_hullM hOps)))).iff_of_equiv fun j B =>
          ⟨fun ⟨H, h1, h2⟩ => by dsimp only at h2; rwa [h2], fun h => ⟨hullM U Ops B, h, rfl⟩⟩)
      have h3_ext : Def3 M (fun j W B => B ∈ₘ W ↔ B ∈ₘ finSubM (A ∩ₘ U) ∧ (t ⬝ₘ j) ∈ₘ hullM U Ops B) :=
        (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 h2_in)
      exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun j W =>
        ⟨fun h => extM fun B => (hwit_mem j B).trans (h B).symm,
         fun h B => by rw [← h]; exact hwit_mem j B⟩
    set Fam := imageM n hwit_def
    have hFam_ne : ∀ W : M, W ∈ₘ Fam → ∃ B : M, B ∈ₘ W := by
      intro W hW
      rcases (mem_imageM hwit_def).mp hW with ⟨j, hj, rfl⟩
      obtain ⟨_, B, hBfin, htB⟩ := (mem_sepM hdefC).mp (appM_mem ht hj)
      exact ⟨B, (hwit_mem j B).mpr ⟨hBfin, htB⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
    have hpick_def : DefFn1 M (fun j => ch ⬝ₘ wit j) :=
      DefFn1.comp hwit_def (DefFn2.fix_left defFn2_appM ch)
    set I := imageM n hpick_def
    have hI_fin : IsFiniteM I := by
      have hsurj_fn : IsFuncM (mkFuncM n hpick_def) n I :=
        isFuncM_mkFuncM hpick_def fun j hj => (mem_imageM hpick_def).mpr ⟨j, hj, rfl⟩
      have hsurj : ∀ B : M, B ∈ₘ I → ∃ j : M, j ∈ₘ n ∧ (mkFuncM n hpick_def ⬝ₘ j) = B := by
        intro B hB
        rcases (mem_imageM hpick_def).mp hB with ⟨j, hj, rfl⟩
        exact ⟨j, hj, appM_mkFuncM hpick_def (fun j' hj' => (mem_imageM hpick_def).mpr ⟨j', hj', rfl⟩) hj⟩
      have hle : CardLeM I n := cardLeM_of_surj hsurj_fn hsurj
      have hcard_le : cardM I ⊆ₘ n := by
        rw [← cardM_eq_self (omegaM_mem_isCardinal hn)]; exact cardM_le_iff.mpr hle
      refine isFiniteM_iff_cardM_mem_omegaM.mpr ?_
      rcases (ord_sub_iff (cardM_isCardinal I).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp hcard_le with hlt | heq
      · exact omegaM_isOrdinal.1 n hn _ hlt
      · exact heq ▸ hn
    have hI_mem : ∀ B : M, B ∈ₘ I → B ∈ₘ finSubM (A ∩ₘ U) := by
      intro B hB
      rcases (mem_imageM hpick_def).mp hB with ⟨j, hj, rfl⟩
      have hwj : wit j ∈ₘ Fam := (mem_imageM hwit_def).mpr ⟨j, hj, rfl⟩
      exact ((hwit_mem j _).mp (hch_mem _ hwj)).1
    set B := sUnionM I
    have hB_fin : B ∈ₘ finSubM (A ∩ₘ U) := by
      refine mem_finSubM.mpr ⟨fun z hz => ?_, isFiniteM_sUnion_fin hI_fin fun B' hB' => (mem_finSubM.mp (hI_mem B' hB')).2⟩
      rcases mem_sUnionM.mp hz with ⟨B', hB', hzB'⟩
      exact (mem_finSubM.mp (hI_mem B' hB')).1 z hzB'
    have ht_in_hullB : IsFuncM t n (hullM U Ops B) := by
      have hpt : ∀ j : M, j ∈ₘ n → (t ⬝ₘ j) ∈ₘ hullM U Ops B := by
        intro j hj
        have hwj : wit j ∈ₘ Fam := (mem_imageM hwit_def).mpr ⟨j, hj, rfl⟩
        have hch_in : (ch ⬝ₘ wit j) ∈ₘ wit j := hch_mem _ hwj
        have ht_in : (t ⬝ₘ j) ∈ₘ hullM U Ops (ch ⬝ₘ wit j) := ((hwit_mem j _).mp hch_in).2
        have hsub : (ch ⬝ₘ wit j) ⊆ₘ B := fun z hz =>
          mem_sUnionM.mpr ⟨ch ⬝ₘ wit j, (mem_imageM hpick_def).mpr ⟨j, hj, rfl⟩, hz⟩
        exact hullM_mono hsub _ ht_in
      refine ⟨fun p hp => ?_, fun j hj => ?_⟩
      · rcases mem_prodM.mp (ht.1 p hp) with ⟨j, hj, v, _, rfl⟩
        have hv : (t ⬝ₘ j) = v := appM_eq_of_mem ht hp
        exact opairM_mem_prodM.mpr ⟨hj, hv ▸ hpt j hj⟩
      · obtain ⟨v, _, hjv, huniq⟩ := ht.2 j hj
        have hv : (t ⬝ₘ j) = v := appM_eq_of_mem ht hjv
        exact ⟨v, hv ▸ hpt j hj, hjv, huniq⟩
    have hft : (f ⬝ₘ t) ∈ₘ hullM U Ops B := hullM_closed hOps hf hn ht_in_hullB htdom
    exact (mem_sepM hdefC).mpr ⟨hullM_sub_U _ hft, B, hB_fin, hft⟩
  exact ((mem_sepM hdefC).mp (hullM_minimal hAC hC_closed y hy)).2

/-- Cardinality bound on finite tuples: if `IsInfCardinalM μ` and `CardLeM X μ`, then
`CardLeM (funsM n X) μ` for every `n ∈ₘ ωₘ`. -/
lemma cardLeM_funsM_fin {μ X n : M} (hμ : IsInfCardinalM μ) (hX : CardLeM X μ)
    (hn : n ∈ₘ omegaM M) : CardLeM (funsM n X) μ := by
  have hP : Def1 M (fun k => CardLeM (funsM k X) μ) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_funsM X) (Def1.of_def2_right μ def2_cardLeM)
  refine omegaM_ind hP ?_ (fun k hk ih => ?_) n hn
  · have hsub : funsM (emptyM M) X ⊆ₘ singM (emptyM M) := by
      intro f hf
      have hfn : IsFuncM f (emptyM M) X := mem_funsM.mp hf
      refine mem_singM.mpr (eq_emptyM_iff.mpr fun p hp => ?_)
      rcases mem_prodM.mp (hfn.1 p hp) with ⟨a, ha, _, _, _⟩
      exact notMem_emptyM a ha
    have h1 : CardLeM (singM (emptyM M)) μ := by
      have h0 : emptyM M ∈ₘ μ := zero_mem_of_ne_empty hμ.1.1 (fun h0 =>
        notMem_emptyM (emptyM M) (h0 ▸ hμ.2 (emptyM M) mem_omegaM_zero))
      refine ⟨mkFuncM (singM (emptyM M)) (DefFn1.const (emptyM M)),
        isFuncM_mkFuncM _ fun _ _ => h0, fun x₁ hx₁ x₂ hx₂ _ => ?_⟩
      rw [mem_singM.mp hx₁, mem_singM.mp hx₂]
    exact cardLeM_trans (cardLeM_of_subM hsub) h1
  · let split : M → M := fun t => opairM (restrictM t k) (t ⬝ₘ k)
    have hsplit_def : DefFn1 M split :=
      DefFn1.comp2 (DefFn2.fix_right defFn2_restrictM k) (DefFn2.fix_right defFn2_appM k) defFn2_opairM
    have hsplit_mem : ∀ t : M, t ∈ₘ funsM (succOrdM k) X → split t ∈ₘ (funsM k X ×ₘ X) := by
      intro t ht
      have ht_fn : IsFuncM t (succOrdM k) X := mem_funsM.mp ht
      exact opairM_mem_prodM.mpr
        ⟨mem_funsM.mpr (isFuncM_restrict ht_fn (fun _ hz => mem_succOrdM.mpr (Or.inr hz))),
         appM_mem ht_fn (mem_succOrdM.mpr (Or.inl rfl))⟩
    have hinj : CardLeM (funsM (succOrdM k) X) (funsM k X ×ₘ X) := by
      refine ⟨mkFuncM (funsM (succOrdM k) X) hsplit_def,
        isFuncM_mkFuncM hsplit_def hsplit_mem, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
      rw [appM_mkFuncM hsplit_def hsplit_mem ht₁, appM_mkFuncM hsplit_def hsplit_mem ht₂] at heq
      obtain ⟨hrest, hval⟩ := opairM_inj heq
      have ht₁_fn : IsFuncM t₁ (succOrdM k) X := mem_funsM.mp ht₁
      have ht₂_fn : IsFuncM t₂ (succOrdM k) X := mem_funsM.mp ht₂
      refine isFuncM_ext ht₁_fn ht₂_fn fun a ha => ?_
      rcases mem_succOrdM.mp ha with rfl | hak
      · exact hval
      · rw [← appM_restrict ht₁_fn (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak,
            ← appM_restrict ht₂_fn (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak, hrest]
    exact cardLeM_trans hinj (cardLeM_prod hμ ih hX)

/-- Cardinality bound on Skolem hulls: if `IsInfCardinalM μ`, `IsAlgOpsM U Ops`,
`CardLeM Ops μ`, and `CardLeM A μ`, then `CardLeM (hullM U Ops A) μ`. -/
theorem cardLeM_hullM {μ U Ops A : M} (hμ : IsInfCardinalM μ) (hOps : IsAlgOpsM U Ops)
    (hOps_le : CardLeM Ops μ) (hA_le : CardLeM A μ) :
    CardLeM (hullM U Ops A) μ := by
  set F := Classical.choose (hullSeqM_exists U Ops A)
  have hspec := Classical.choose_spec (hullSeqM_exists U Ops A)
  have hP : Def1 M (fun n => CardLeM (F ⬝ₘ n) μ) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_appM F) (Def1.of_def2_right μ def2_cardLeM)
  have hstage : ∀ n : M, n ∈ₘ omegaM M → CardLeM (F ⬝ₘ n) μ := by
    refine omegaM_ind hP ?_ (fun n hn ih => ?_)
    · rw [hspec.2.1]
      exact cardLeM_trans (cardLeM_of_subM fun _ h => (mem_interM.mp h).1) hA_le
    · rw [hspec.2.2 n hn]
      set H := F ⬝ₘ n
      have hfuns_def : DefFn1 M (fun k => funsM k H) := DefFn2.fix_right defFn2_funsM H
      set FamT := imageM (omegaM M) hfuns_def
      set T := sUnionM FamT
      have hFamT_le : CardLeM FamT μ := by
        have hsurj_fn : IsFuncM (mkFuncM (omegaM M) hfuns_def) (omegaM M) FamT :=
          isFuncM_mkFuncM hfuns_def fun k hk => (mem_imageM hfuns_def).mpr ⟨k, hk, rfl⟩
        have hle_om : CardLeM FamT (omegaM M) :=
          cardLeM_of_surj hsurj_fn fun S hS => by
            rcases (mem_imageM hfuns_def).mp hS with ⟨k, hk, rfl⟩
            exact ⟨k, hk, appM_mkFuncM hfuns_def (fun k' hk' => (mem_imageM hfuns_def).mpr ⟨k', hk', rfl⟩) hk⟩
        exact cardLeM_trans hle_om (cardLeM_of_subM hμ.2)
      have hT_le : CardLeM T μ := by
        refine cardLeM_sUnion hμ hFamT_le fun S hS => ?_
        rcases (mem_imageM hfuns_def).mp hS with ⟨k, hk, rfl⟩
        exact cardLeM_funsM_fin hμ ih hk
      have hPT_le : CardLeM (Ops ×ₘ T) μ := cardLeM_prod hμ hOps_le hT_le
      have hdom_def : Def1 M (fun p => sndM p ∈ₘ domM (fstM p)) := by
        have h3 : Def3 M (fun p d s => domM (fstM p) = d ∧ sndM p = s ∧ s ∈ₘ d) :=
          (Def3.of_def2_01 (DefFn1.comp defFn1_fstM defFn1_domM)).and
          ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 Def2.mem.swap))
        exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun p =>
          ⟨fun ⟨d, s, hd, hs, hsd⟩ => by rw [← hd, ← hs] at hsd; exact hsd,
           fun h => ⟨domM (fstM p), sndM p, rfl, rfl, h⟩⟩
      set Dom := sepM (Ops ×ₘ T) hdom_def
      have hDom_le : CardLeM Dom μ :=
        cardLeM_trans (cardLeM_of_subM fun _ h => ((mem_sepM hdom_def).mp h).1) hPT_le
      let evalPair : M → M := fun p => fstM p ⬝ₘ sndM p
      have heval_def : DefFn1 M evalPair := DefFn1.comp2 defFn1_fstM defFn1_sndM defFn2_appM
      set Img := imageM Dom heval_def
      have hImg_le : CardLeM Img μ := by
        have hsurj_fn : IsFuncM (mkFuncM Dom heval_def) Dom Img :=
          isFuncM_mkFuncM heval_def fun p hp => (mem_imageM heval_def).mpr ⟨p, hp, rfl⟩
        have hle_Dom : CardLeM Img Dom :=
          cardLeM_of_surj hsurj_fn fun y hy => by
            rcases (mem_imageM heval_def).mp hy with ⟨p, hp, rfl⟩
            exact ⟨p, hp, appM_mkFuncM heval_def (fun p' hp' => (mem_imageM heval_def).mpr ⟨p', hp', rfl⟩) hp⟩
        exact cardLeM_trans hle_Dom hDom_le
      have hstep_sub : algStepM U Ops H ⊆ₘ (H ∪ₘ Img) := by
        intro y hy
        rw [mem_algStepM hOps] at hy
        rw [mem_unionM]
        rcases hy with hyH | ⟨f, hf, k, hk, t, htH, htdom, rfl⟩
        · exact Or.inl hyH
        · right
          refine (mem_imageM heval_def).mpr ⟨opairM f t, ?_, by simp [evalPair]⟩
          refine (mem_sepM hdom_def).mpr ⟨opairM_mem_prodM.mpr ⟨hf, ?_⟩, ?_⟩
          · exact mem_sUnionM.mpr ⟨funsM k H, (mem_imageM hfuns_def).mpr ⟨k, hk, rfl⟩, mem_funsM.mpr htH⟩
          · simp only [fstM_opairM, sndM_opairM]; exact htdom
      exact cardLeM_trans (cardLeM_of_subM hstep_sub) (cardLeM_union hμ ih hImg_le)
  have hran_le : CardLeM (ranM F) μ := by
    have hle_om : CardLeM (ranM F) (omegaM M) :=
      cardLeM_of_surj hspec.1 fun S hS => by
        rcases mem_ranM.mp hS with ⟨n, hn⟩
        exact ⟨n, (opairM_mem_prodM.mp (hspec.1.1 _ hn)).1, appM_eq_of_mem hspec.1 hn⟩
    exact cardLeM_trans hle_om (cardLeM_of_subM hμ.2)
  refine cardLeM_sUnion hμ hran_le fun S hS => ?_
  rcases mem_ranM.mp hS with ⟨n, hn⟩
  have hnω : n ∈ₘ omegaM M := (opairM_mem_prodM.mp (hspec.1.1 _ hn)).1
  have hFn : (F ⬝ₘ n) = S := appM_eq_of_mem hspec.1 hn
  exact hFn ▸ hstage n hnω

/-! ### 3. Internal Erdős #623, `FS_M`, `Fr_M`, and Lee's ZFC Bridge -/

/-- Internalized statement of Erdős Problem #623 inside `M`. -/
def E623M (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : Prop :=
  ∀ X : M, CardEqM X (alephOmegaM M) →
    ∀ f : M, IsFuncM f (finSubM X) X →
      (∀ A : M, A ∈ₘ finSubM X → ¬ ((f ⬝ₘ A) ∈ₘ A)) →
      ∃ Y : M, Y ⊆ₘ X ∧ IsInfiniteM Y ∧
        ∀ A : M, A ∈ₘ finSubM X → A ⊆ₘ Y → ¬ ((f ⬝ₘ A) ∈ₘ Y)

/-- Exact correspondence between first-order satisfaction of `E623_sentence` and `E623M M`. -/
theorem models_E623_iff : (M ⊨ E623_sentence) ↔ E623M M := by
  simp only [E623_sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_ballF, realize_subF, realize_memF, realize_memOpairF,
    realize_isAlephOmegaF_iff, realize_cardEqF_iff, realize_isFinSubF_iff, realize_isFuncF_iff,
    realize_isInfiniteF_iff, z0, z1, z2, z3, Fin.snoc_last, Fin.snoc_castSucc]
  have hop : ∀ f A y : M, (∃ p, p ∈ₘ f ∧ ∃ s₁ s₂, (∀ z, z ∈ₘ s₁ ↔ z = A) ∧
      (∀ z, z ∈ₘ s₂ ↔ z = A ∨ z = y) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) ↔ opairM A y ∈ₘ f := by
    intro f A y
    constructor
    · rintro ⟨p, hpf, s₁, s₂, hs₁, hs₂, hp⟩
      have h1 : s₁ = singM A := extM fun z => (hs₁ z).trans mem_singM.symm
      have h2 : s₂ = pairM A y := extM fun z => (hs₂ z).trans mem_pairM.symm
      have hpeq : p = opairM A y := extM fun z => (hp z).trans (by rw [h1, h2, opairM, mem_pairM])
      exact hpeq ▸ hpf
    · intro hmem
      exact ⟨opairM A y, hmem, singM A, pairM A y, fun _ => mem_singM, fun _ => mem_pairM,
        fun _ => mem_pairM⟩
  constructor
  · intro h X hX f hf hanti
    have h4 : ∀ A : M, A ∈ₘ finSubM X → ∀ y : M,
        (∃ p, p ∈ₘ f ∧ ∃ s₁ s₂, (∀ z, z ∈ₘ s₁ ↔ z = A) ∧
          (∀ z, z ∈ₘ s₂ ↔ z = A ∨ z = y) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) → ¬ (y ∈ₘ A) := by
      intro A hA y hrel
      have hmem : opairM A y ∈ₘ f := (hop f A y).mp hrel
      exact (appM_eq_of_mem hf hmem) ▸ hanti A hA
    obtain ⟨Y, ⟨hYX, hYinf⟩, hYfree⟩ := h X ⟨alephOmegaM M, rfl, hX⟩ (finSubM X) rfl f hf h4
    refine ⟨Y, hYX, hYinf, fun A hA hAY => ?_⟩
    exact hYfree A hA hAY (f ⬝ₘ A) ((hop f A (f ⬝ₘ A)).mpr (opairM_appM_mem hf hA))
  · intro h X ⟨a, ha, hXa⟩ F hF f hf hanti
    subst ha; subst hF
    have hanti' : ∀ A : M, A ∈ₘ finSubM X → ¬ ((f ⬝ₘ A) ∈ₘ A) := fun A hA =>
      hanti A hA (f ⬝ₘ A) ((hop f A (f ⬝ₘ A)).mpr (opairM_appM_mem hf hA))
    obtain ⟨Y, hYX, hYinf, hYfree⟩ := h X hXa f hf hanti'
    refine ⟨Y, ⟨hYX, hYinf⟩, fun A hA hAY y hrel => ?_⟩
    exact (appM_eq_of_mem hf ((hop f A y).mp hrel)) ▸ hYfree A hA hAY

/-- `E623OnM κ`: Erdős #623 restricted to the specific carrier `κ`. -/
def E623OnM (κ : M) : Prop :=
  ∀ f : M, IsFuncM f (finSubM κ) κ →
    (∀ A : M, A ∈ₘ finSubM κ → ¬ ((f ⬝ₘ A) ∈ₘ A)) →
    ∃ Y : M, Y ⊆ₘ κ ∧ IsInfiniteM Y ∧
      ∀ A : M, A ∈ₘ finSubM κ → A ⊆ₘ Y → ¬ ((f ⬝ₘ A) ∈ₘ Y)

lemma isFiniteM_funcImgM {f A : M} (hA : IsFiniteM A) : IsFiniteM (funcImgM f A) := by
  obtain ⟨k, hk, hbij⟩ := hA
  have hsurj_fn : IsFuncM (mkFuncM A (DefFn2.fix_left defFn2_appM f)) A (funcImgM f A) :=
    isFuncM_mkFuncM _ fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩
  have hle : CardLeM (funcImgM f A) k :=
    cardLeM_trans (cardLeM_of_surj hsurj_fn fun y hy => by
      rcases mem_funcImgM.mp hy with ⟨a, ha, rfl⟩
      exact ⟨a, ha, appM_mkFuncM _ (fun a' ha' => mem_funcImgM.mpr ⟨a', ha', rfl⟩) ha⟩)
      (cardLeM_of_cardEqM hbij)
  have hc : cardM (funcImgM f A) ⊆ₘ k := by
    rw [← cardM_eq_self (omegaM_mem_isCardinal hk)]
    exact cardM_le_iff.mpr hle
  refine isFiniteM_iff_cardM_mem_omegaM.mpr ?_
  rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hk)).mp hc with hlt | heq
  · exact omegaM_isOrdinal.1 k hk _ hlt
  · exact heq ▸ hk

lemma E623M_iff_E623OnM : E623M M ↔ E623OnM (alephOmegaM M) := by
  constructor
  · intro h f hf hanti
    exact h (alephOmegaM M) (cardEqM_refl _) f hf hanti
  · intro h X hX f hf hanti
    obtain ⟨e, he⟩ := hX
    set eInv := invFuncM e (alephOmegaM M)
    have he_inv : IsBijM eInv (alephOmegaM M) X := isBijM_invFuncM he
    let gFn : M → M := fun B => e ⬝ₘ (f ⬝ₘ funcImgM eInv B)
    have hg_def : DefFn1 M gFn :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_funcImgM eInv)
        (DefFn2.fix_left defFn2_appM f)) (DefFn2.fix_left defFn2_appM e)
    have himg_fin : ∀ B : M, B ∈ₘ finSubM (alephOmegaM M) → funcImgM eInv B ∈ₘ finSubM X := by
      intro B hB
      have hBsub : B ⊆ₘ alephOmegaM M := (mem_finSubM.mp hB).1
      refine mem_finSubM.mpr ⟨fun x hx => ?_, isFiniteM_funcImgM (mem_finSubM.mp hB).2⟩
      rcases mem_funcImgM.mp hx with ⟨b, hb, rfl⟩
      exact appM_mem he_inv.1.1 (hBsub b hb)
    have hg_mem : ∀ B : M, B ∈ₘ finSubM (alephOmegaM M) → gFn B ∈ₘ alephOmegaM M := fun B hB =>
      appM_mem he.1.1 (appM_mem hf (himg_fin B hB))
    set g := mkFuncM (finSubM (alephOmegaM M)) hg_def
    have hg_fn : IsFuncM g (finSubM (alephOmegaM M)) (alephOmegaM M) := isFuncM_mkFuncM hg_def hg_mem
    have hg_anti : ∀ B : M, B ∈ₘ finSubM (alephOmegaM M) → ¬ ((g ⬝ₘ B) ∈ₘ B) := by
      intro B hB hmem
      rw [appM_mkFuncM hg_def hg_mem hB] at hmem
      set A := funcImgM eInv B
      have hA : A ∈ₘ finSubM X := himg_fin B hB
      have hfAX : (f ⬝ₘ A) ∈ₘ X := appM_mem hf hA
      have hinA : (f ⬝ₘ A) ∈ₘ A :=
        mem_funcImgM.mpr ⟨e ⬝ₘ (f ⬝ₘ A), hmem, appM_invFuncM_left he hfAX⟩
      exact hanti A hA hinA
    obtain ⟨Z, hZsub, hZinf, hZfree⟩ := h g hg_fn hg_anti
    set Y := funcImgM eInv Z
    have hYX : Y ⊆ₘ X := fun x hx => by
      rcases mem_funcImgM.mp hx with ⟨z, hz, rfl⟩
      exact appM_mem he_inv.1.1 (hZsub z hz)
    have hY_card : CardEqM Z Y := by
      refine ⟨mkFuncM Z (DefFn2.fix_left defFn2_appM eInv),
        ⟨isFuncM_mkFuncM _ fun z hz => mem_funcImgM.mpr ⟨z, hz, rfl⟩,
         fun z₁ hz₁ z₂ hz₂ heq => ?_⟩, fun y hy => ?_⟩
      · rw [appM_mkFuncM _ (fun z hz => mem_funcImgM.mpr ⟨z, hz, rfl⟩) hz₁,
            appM_mkFuncM _ (fun z hz => mem_funcImgM.mpr ⟨z, hz, rfl⟩) hz₂] at heq
        exact he_inv.1.2 _ (hZsub z₁ hz₁) _ (hZsub z₂ hz₂) heq
      · rcases mem_funcImgM.mp hy with ⟨z, hz, rfl⟩
        exact ⟨z, hz, appM_mkFuncM _ (fun z' hz' => mem_funcImgM.mpr ⟨z', hz', rfl⟩) hz⟩
    have hYinf : IsInfiniteM Y := by
      rw [isInfiniteM_iff_omegaM_le] at hZinf ⊢
      exact cardLeM_trans hZinf (cardLeM_of_cardEqM hY_card)
    refine ⟨Y, hYX, hYinf, fun A hA hAY hfAY => ?_⟩
    have hAsubX : A ⊆ₘ X := (mem_finSubM.mp hA).1
    set B := funcImgM e A
    have hBsubZ : B ⊆ₘ Z := by
      intro z hz
      rcases mem_funcImgM.mp hz with ⟨a, ha, rfl⟩
      rcases mem_funcImgM.mp (hAY a ha) with ⟨z', hz', ha_eq⟩
      rw [← ha_eq, appM_invFuncM_right he (hZsub z' hz')]
      exact hz'
    have hBfin : B ∈ₘ finSubM (alephOmegaM M) :=
      mem_finSubM.mpr ⟨subM_trans hBsubZ hZsub, isFiniteM_funcImgM (mem_finSubM.mp hA).2⟩
    have himgB : funcImgM eInv B = A := by
      apply extM; intro x
      rw [mem_funcImgM]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rcases mem_funcImgM.mp hb with ⟨a, ha, rfl⟩
        rwa [appM_invFuncM_left he (hAsubX a ha)]
      · intro hx
        exact ⟨e ⬝ₘ x, mem_funcImgM.mpr ⟨x, hx, rfl⟩, appM_invFuncM_left he (hAsubX x hx)⟩
    have hgBZ : (g ⬝ₘ B) ∈ₘ Z := by
      rw [appM_mkFuncM hg_def hg_mem hBfin]
      dsimp only [gFn]
      rw [himgB]
      rcases mem_funcImgM.mp hfAY with ⟨z, hz, heqz⟩
      rw [← heqz, appM_invFuncM_right he (hZsub z hz)]
      exact hz
    exact hZfree B hBfin hBsubZ hgBZ

/-- Internal free-set predicate `IsFreeForM F κ Y`: for every finite `A ⊆ₘ Y`,
`(F ⬝ₘ A) ∩ₘ (Y \ₘ A) = ∅ₘ`. -/
def IsFreeForM (F κ Y : M) : Prop :=
  Y ⊆ₘ κ ∧ ∀ A : M, A ∈ₘ finSubM κ → A ⊆ₘ Y →
    ∀ y : M, y ∈ₘ (F ⬝ₘ A) → y ∈ₘ Y → y ∈ₘ A

lemma IsFreeForM.mono {F κ Y Z : M} (hY : IsFreeForM F κ Y) (hZY : Z ⊆ₘ Y) :
    IsFreeForM F κ Z :=
  ⟨subM_trans hZY hY.1, fun A hA hAZ y hyF hyZ => hY.2 A hA (subM_trans hAZ hZY) y hyF (hZY y hyZ)⟩

/-- Internal free-set property `FS_M κ μ lam`. -/
def FS_M (κ μ lam : M) : Prop :=
  ∀ F : M, IsFuncM F (finSubM κ) (powersetM κ) →
    (∀ A : M, A ∈ₘ finSubM κ → CardLeM (F ⬝ₘ A) μ) →
    ∃ Y : M, CardEqM Y lam ∧ IsFreeForM F κ Y

/-- Internal algebraic free-subset predicate `IsFreeInM U Ops X`. -/
def IsFreeInM (U Ops X : M) : Prop :=
  ∀ x : M, x ∈ₘ X → ¬ (x ∈ₘ hullM U Ops (X \ₘ singM x))

lemma IsFreeInM.mono {U Ops X Y : M} (hX : IsFreeInM U Ops X) (hYX : Y ⊆ₘ X) :
    IsFreeInM U Ops Y := by
  intro y hyY hyH
  apply hX y (hYX y hyY)
  refine hullM_mono ?_ y hyH
  intro z hz
  exact mem_sdiffM.mpr ⟨hYX z (mem_sdiffM.mp hz).1, (mem_sdiffM.mp hz).2⟩

/-- Internal Koepke free-subset property `Fr_M κ μ lam`. -/
def Fr_M (κ μ lam : M) : Prop :=
  ∀ U Ops : M, κ ⊆ₘ U → IsAlgOpsM U Ops → CardLeM Ops μ →
    ∃ X : M, X ⊆ₘ κ ∧ CardLeM lam X ∧ IsFreeInM U Ops X

/-- Helper: every set `Y` with `CardLeM lam Y` has a subset `Z ⊆ₘ Y` with `CardEqM Z lam`. -/
lemma exists_subset_cardEqM {Y lam : M} (h : CardLeM lam Y) :
    ∃ Z : M, Z ⊆ₘ Y ∧ CardEqM Z lam := by
  obtain ⟨g, hg⟩ := h
  have hg_ran : IsFuncM g lam (ranM g) :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hg.1.1 p hp) with ⟨x, hx, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hx, mem_ranM.mpr ⟨x, hp⟩⟩,
     fun x hx => by
      obtain ⟨y, _, hxy, huniq⟩ := hg.1.2 x hx
      exact ⟨y, mem_ranM.mpr ⟨x, hxy⟩, hxy, huniq⟩⟩
  refine ⟨ranM g, fun y hy => ?_, cardEqM_symm ⟨g, ⟨hg_ran, hg.2⟩, fun y hy => ?_⟩⟩
  · rcases mem_ranM.mp hy with ⟨x, hx⟩
    exact (opairM_mem_prodM.mp (hg.1.1 _ hx)).2
  · rcases mem_ranM.mp hy with ⟨x, hx⟩
    exact ⟨x, (opairM_mem_prodM.mp (hg.1.1 _ hx)).1, appM_eq_of_mem hg_ran hx⟩

/-- Helper: a set `S` with `CardLeM S (natToM M 1)` has at most one element. -/
lemma subsingleton_of_cardLeM_one {S : M} (h : CardLeM S (natToM M 1)) :
    ∀ x y : M, x ∈ₘ S → y ∈ₘ S → x = y := by
  obtain ⟨f, hf⟩ := h
  intro x y hx hy
  have h1 : (f ⬝ₘ x) ∈ₘ succOrdM (emptyM M) := appM_mem hf.1 hx
  have h2 : (f ⬝ₘ y) ∈ₘ succOrdM (emptyM M) := appM_mem hf.1 hy
  have he1 : (f ⬝ₘ x) = emptyM M := by
    rcases mem_succOrdM.mp h1 with h | h
    · exact h
    · exact (notMem_emptyM _ h).elim
  have he2 : (f ⬝ₘ y) = emptyM M := by
    rcases mem_succOrdM.mp h2 with h | h
    · exact h
    · exact (notMem_emptyM _ h).elim
  exact hf.2 x hx y hy (he1.trans he2.symm)

/-- Internal Lee bridge step 1: `E623M M ↔ FS_M (alephOmegaM M) (natToM M 1) (omegaM M)`. -/
theorem E623M_iff_FS1M :
    E623M M ↔ FS_M (alephOmegaM M) (natToM M 1) (omegaM M) := by
  classical
  rw [E623M_iff_E623OnM]
  set κ := alephOmegaM M
  have hκ_inf : IsInfCardinalM κ := alephOmegaM_isInfCardinal
  constructor
  · intro hE F hF hF1
    have hκ_diff_ne : ∀ A : M, A ∈ₘ finSubM κ → ∃ α : M, IsOrdinalM α ∧ α ∈ₘ κ ∧ ¬ (α ∈ₘ A) := by
      intro A hA
      by_contra hnone
      push Not at hnone
      have hκsub : κ ⊆ₘ A := fun α hα => hnone α (isOrdinalM_mem hκ_inf.1.1 hα) hα
      have hκfin : IsFiniteM κ := isFiniteM_of_subM hκsub (mem_finSubM.mp hA).2
      exact (isInfiniteM_iff_omegaM_le.mpr (cardLeM_of_subM hκ_inf.2)) hκfin
    have hR1 : Def2 M (fun A α => α ∈ₘ (F ⬝ₘ A) ∧ ¬ (α ∈ₘ A)) :=
      ((Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM F)).and
        (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun A α =>
        ⟨fun ⟨S, hS, hαS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨F ⬝ₘ A, rfl, h⟩⟩).and
      Def2.mem.swap.not
    have hR2 : Def2 M (fun A α => α ∈ₘ κ ∧ ¬ (α ∈ₘ A)) :=
      (Def2.of_def1_right (Def1.mem_const κ)).and Def2.mem.swap.not
    let g1 := ordMinM _ hR1
    let g2 := ordMinM _ hR2
    have hex1 : Def1 M (fun A => ∃ α : M, IsOrdinalM α ∧ α ∈ₘ (F ⬝ₘ A) ∧ ¬ (α ∈ₘ A)) :=
      Def1.ex_of_def2 ((Def2.of_def1_right def1_isOrdinalM).and hR1)
    let gFn : M → M := fun A =>
      if ∃ α : M, IsOrdinalM α ∧ α ∈ₘ (F ⬝ₘ A) ∧ ¬ (α ∈ₘ A) then g1 A else g2 A
    have hg_def : DefFn1 M gFn := by
      refine (((Def2.of_def1_left hex1).and (defFn1_ordMinM hR1)).or
        ((Def2.of_def1_left hex1.not).and (defFn1_ordMinM hR2))).iff_of_equiv fun A y => ?_
      dsimp only [gFn, g1, g2]
      by_cases h : ∃ α : M, IsOrdinalM α ∧ α ∈ₘ (F ⬝ₘ A) ∧ ¬ (α ∈ₘ A) <;> simp [h]
    have hg_mem : ∀ A : M, A ∈ₘ finSubM κ → gFn A ∈ₘ κ ∧ ¬ (gFn A ∈ₘ A) := by
      intro A hA
      have hFA_sub : (F ⬝ₘ A) ⊆ₘ κ := mem_powersetM.mp (appM_mem hF hA)
      dsimp only [gFn]
      split_ifs with h
      · have hs := ordMinM_spec hR1 h
        exact ⟨hFA_sub _ hs.2.1.1, hs.2.1.2⟩
      · have hs := ordMinM_spec hR2 (hκ_diff_ne A hA)
        exact ⟨hs.2.1.1, hs.2.1.2⟩
    set g := mkFuncM (finSubM κ) hg_def
    have hg_fn : IsFuncM g (finSubM κ) κ := isFuncM_mkFuncM hg_def fun A hA => (hg_mem A hA).1
    have hg_anti : ∀ A : M, A ∈ₘ finSubM κ → ¬ ((g ⬝ₘ A) ∈ₘ A) := by
      intro A hA
      rw [appM_mkFuncM hg_def (fun A' hA' => (hg_mem A' hA').1) hA]
      exact (hg_mem A hA).2
    obtain ⟨Y, hYsub, hYinf, hYfree⟩ := hE g hg_fn hg_anti
    obtain ⟨Z, hZY, hZcard⟩ := exists_subset_cardEqM (isInfiniteM_iff_omegaM_le.mp hYinf)
    refine ⟨Z, hZcard, subM_trans hZY hYsub, fun A hA hAZ y hyF hyZ => ?_⟩
    by_contra hyA
    have hFA_sub : (F ⬝ₘ A) ⊆ₘ κ := mem_powersetM.mp (appM_mem hF hA)
    have hex : ∃ α : M, IsOrdinalM α ∧ α ∈ₘ (F ⬝ₘ A) ∧ ¬ (α ∈ₘ A) :=
      ⟨y, isOrdinalM_mem hκ_inf.1.1 (hFA_sub y hyF), hyF, hyA⟩
    have hgA_eq : (g ⬝ₘ A) = y := by
      rw [appM_mkFuncM hg_def (fun A' hA' => (hg_mem A' hA').1) hA]
      dsimp only [gFn]
      simp only [hex, ↓reduceIte]
      have hs := ordMinM_spec hR1 hex
      exact subsingleton_of_cardLeM_one (hF1 A hA) _ y hs.2.1.1 hyF
    exact hYfree A hA (subM_trans hAZ hZY) (hgA_eq.symm ▸ hZY y hyZ)
  · intro hFS f hf hanti
    let Ffn : M → M := fun A => singM (f ⬝ₘ A)
    have hF_def : DefFn1 M Ffn := DefFn1.comp (DefFn2.fix_left defFn2_appM f) defFn1_singM
    have hF_mem : ∀ A : M, A ∈ₘ finSubM κ → Ffn A ∈ₘ powersetM κ := fun A hA =>
      mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ appM_mem hf hA
    set F := mkFuncM (finSubM κ) hF_def
    have hF_fn : IsFuncM F (finSubM κ) (powersetM κ) := isFuncM_mkFuncM hF_def hF_mem
    have hF1 : ∀ A : M, A ∈ₘ finSubM κ → CardLeM (F ⬝ₘ A) (natToM M 1) := by
      intro A hA
      rw [appM_mkFuncM hF_def hF_mem hA]
      refine ⟨mkFuncM (Ffn A) (DefFn1.const (emptyM M)),
        isFuncM_mkFuncM _ fun _ _ => mem_succOrdM.mpr (Or.inl rfl),
        fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
    obtain ⟨Y, hYcard, hYfree⟩ := hFS F hF_fn hF1
    refine ⟨Y, hYfree.1, isInfiniteM_iff_omegaM_le.mpr (cardLeM_of_cardEqM (cardEqM_symm hYcard)),
      fun A hA hAY hfAY => ?_⟩
    have hfA_in : (f ⬝ₘ A) ∈ₘ (F ⬝ₘ A) := by
      rw [appM_mkFuncM hF_def hF_mem hA]; exact mem_singM.mpr rfl
    exact hanti A hA (hYfree.2 A hA hAY (f ⬝ₘ A) hfA_in hfAY)

/-! #### Order Collapse of Any Set of Ordinals -/

/-- `IsOrdIsoM f α S`: `f` is an order-isomorphism `(α, ∈ₘ) ≃o (S, ∈ₘ)` with `IsOrdinalM α`. -/
def IsOrdIsoM (f α S : M) : Prop :=
  IsOrdinalM α ∧ IsBijM f α S ∧
    ∀ a b : M, a ∈ₘ α → b ∈ₘ α → (a ∈ₘ b ↔ (f ⬝ₘ a) ∈ₘ (f ⬝ₘ b))

lemma def3_isOrdIsoM : Def3 M (IsOrdIsoM (M := M)) := by
  have h1 : Def3 M (fun _ α _ => IsOrdinalM α) := Def3.of_def1_1 def1_isOrdinalM
  have h2 : Def3 M (fun f α S => IsBijM f α S) := by
    -- `IsBijM f α S ↔ IsFuncM f α S ∧ (∀ a b, a ∈ₘ α → b ∈ₘ α → f ⬝ₘ a = f ⬝ₘ b → a = b) ∧ (∀ y, y ∈ₘ S → ∃ a, a ∈ₘ α ∧ f ⬝ₘ a = y)`.
    have hinj : Def3 M (fun f α _ => ∀ a b : M, a ∈ₘ α → b ∈ₘ α → (f ⬝ₘ a) = (f ⬝ₘ b) → a = b) := by
      have h5 : Definable M (fun ys : Fin 5 → M =>
          (ys 3 ∈ₘ ys 1 ∧ ys 4 ∈ₘ ys 1 ∧ (ys 0 ⬝ₘ ys 3) = (ys 0 ⬝ₘ ys 4)) → ys 3 = ys 4) := by
        have hfeq : Definable M (fun ys : Fin 5 → M => (ys 0 ⬝ₘ ys 3) = (ys 0 ⬝ₘ ys 4)) := by
          have h6 : Definable M (fun zs : Fin 6 → M => (zs 0 ⬝ₘ zs 3) = zs 5 ∧ (zs 0 ⬝ₘ zs 4) = zs 5) :=
            (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![0, 3, 5] : Fin 3 → Fin 6)) defFn2_appM)).and
            (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![0, 4, 5] : Fin 3 → Fin 6)) defFn2_appM))
          exact (Definable.ex h6).iff_of_equiv fun ys => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨ys 0 ⬝ₘ ys 4, h, rfl⟩⟩
        exact ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 5)) Def2.mem)).and
          ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)).and hfeq)).imp
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) Def2.eq))
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∀ b, xs 3 ∈ₘ xs 1 → b ∈ₘ xs 1 → (xs 0 ⬝ₘ xs 3) = (xs 0 ⬝ₘ b) → xs 3 = b) :=
        (Definable.all h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h b h1 h2 h3 => h b ⟨h1, h2, h3⟩, fun h b ⟨h1, h2, h3⟩ => h b h1 h2 h3⟩
      exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hsurj : Def3 M (fun f α S => ∀ y : M, y ∈ₘ S → ∃ a : M, a ∈ₘ α ∧ (f ⬝ₘ a) = y) := by
      have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 1 ∧ (ys 0 ⬝ₘ ys 4) = ys 3) :=
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![0, 4, 3] : Fin 3 → Fin 5)) defFn2_appM))
      have h4_ex : Definable M (fun xs : Fin 4 → M => ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = xs 3) :=
        (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 → ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).imp h4_ex
      exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact ((def3_isFuncM.and hinj).and hsurj).iff_of_equiv fun f α S =>
      ⟨fun ⟨⟨hf, hi⟩, hs⟩ => ⟨⟨hf, fun a₁ h₁ a₂ h₂ => hi a₁ a₂ h₁ h₂⟩, hs⟩,
       fun ⟨⟨hf, hi⟩, hs⟩ => ⟨⟨hf, fun a₁ a₂ h₁ h₂ => hi a₁ h₁ a₂ h₂⟩, hs⟩⟩
  have h3 : Def3 M (fun f α _ => ∀ a b : M, a ∈ₘ α → b ∈ₘ α → (a ∈ₘ b ↔ (f ⬝ₘ a) ∈ₘ (f ⬝ₘ b))) := by
    have hfm : Definable M (fun ys : Fin 5 → M => (ys 0 ⬝ₘ ys 3) ∈ₘ (ys 0 ⬝ₘ ys 4)) := by
      have h7 : Definable M (fun ws : Fin 7 → M =>
          (ws 0 ⬝ₘ ws 3) = ws 5 ∧ (ws 0 ⬝ₘ ws 4) = ws 6 ∧ ws 5 ∈ₘ ws 6) :=
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![0, 3, 5] : Fin 3 → Fin 7)) defFn2_appM)).and
        ((Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![0, 4, 6] : Fin 3 → Fin 7)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![5, 6] : Fin 2 → Fin 7)) Def2.mem)))
      have h6 : Definable M (fun zs : Fin 6 → M =>
          ∃ w, (zs 0 ⬝ₘ zs 3) = zs 5 ∧ (zs 0 ⬝ₘ zs 4) = w ∧ zs 5 ∈ₘ w) :=
        (Definable.ex h7).iff_of_equiv fun zs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h6).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, w, hv, hw, hvw⟩ => hv.symm ▸ hw.symm ▸ hvw,
               fun h => ⟨ys 0 ⬝ₘ ys 3, ys 0 ⬝ₘ ys 4, rfl, rfl, h⟩⟩
    have h5 : Definable M (fun ys : Fin 5 → M =>
        (ys 3 ∈ₘ ys 1 ∧ ys 4 ∈ₘ ys 1) → (ys 3 ∈ₘ ys 4 ↔ (ys 0 ⬝ₘ ys 3) ∈ₘ (ys 0 ⬝ₘ ys 4))) :=
      ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 5)) Def2.mem)).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem))).imp
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) Def2.mem)).iff hfm)
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ∀ b, xs 3 ∈ₘ xs 1 → b ∈ₘ xs 1 → (xs 3 ∈ₘ b ↔ (xs 0 ⬝ₘ xs 3) ∈ₘ (xs 0 ⬝ₘ b))) :=
      (Definable.all h5).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h b h1 h2 => h b ⟨h1, h2⟩, fun h b ⟨h1, h2⟩ => h b h1 h2⟩
    exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact h1.and (h2.and h3)

lemma isOrdIsoM_unique {S α₁ α₂ f₁ f₂ : M} (hS : ∀ x : M, x ∈ₘ S → IsOrdinalM x)
    (h1 : IsOrdIsoM f₁ α₁ S) (h2 : IsOrdIsoM f₂ α₂ S) : α₁ = α₂ ∧ f₁ = f₂ := by
  -- Compose `invFuncM f₂ S` with `f₁` to get an order isomorphism `α₁ ≃o α₂`, then `ord_eq_of_orderIso`!
  set g := compM (invFuncM f₂ S) f₁ α₁
  have hg_bij : IsBijM g α₁ α₂ := isBijM_compM h1.2.1 (isBijM_invFuncM h2.2.1)
  have hg_ord : ∀ a b : M, a ∈ₘ α₁ → b ∈ₘ α₁ → (a ∈ₘ b ↔ (g ⬝ₘ a) ∈ₘ (g ⬝ₘ b)) := by
    intro a b ha hb
    rw [appM_compM h1.2.1.1.1 (isBijM_invFuncM h2.2.1).1.1 ha,
        appM_compM h1.2.1.1.1 (isBijM_invFuncM h2.2.1).1.1 hb]
    have ha2 : (invFuncM f₂ S ⬝ₘ (f₁ ⬝ₘ a)) ∈ₘ α₂ :=
      appM_mem (isBijM_invFuncM h2.2.1).1.1 (appM_mem h1.2.1.1.1 ha)
    have hb2 : (invFuncM f₂ S ⬝ₘ (f₁ ⬝ₘ b)) ∈ₘ α₂ :=
      appM_mem (isBijM_invFuncM h2.2.1).1.1 (appM_mem h1.2.1.1.1 hb)
    rw [h1.2.2 a b ha hb, h2.2.2 _ _ ha2 hb2,
        appM_invFuncM_right h2.2.1 (appM_mem h1.2.1.1.1 ha),
        appM_invFuncM_right h2.2.1 (appM_mem h1.2.1.1.1 hb)]
  have hα : α₁ = α₂ := ord_eq_of_orderIso h1.1 h2.1 hg_bij fun a ha b hb => hg_ord a b ha hb
  subst hα
  -- Now prove `f₁ ⬝ₘ a = f₂ ⬝ₘ a` for all `a ∈ₘ α₁` by `ord_ind`!
  have hP : Def1 M (fun a => a ∈ₘ α₁ → (f₁ ⬝ₘ a) = (f₂ ⬝ₘ a)) :=
    (Def1.mem_const α₁).imp (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM f₁) (DefFn2.fix_left defFn2_appM f₂))
  have hpt : ∀ a : M, a ∈ₘ α₁ → (f₁ ⬝ₘ a) = (f₂ ⬝ₘ a) := by
    intro a ha
    refine ord_ind hP (fun β _ ih hβα => ?_) a (isOrdinalM_mem h1.1 ha) ha
    have h1β : (f₁ ⬝ₘ β) ∈ₘ S := appM_mem h1.2.1.1.1 hβα
    have h2β : (f₂ ⬝ₘ β) ∈ₘ S := appM_mem h2.2.1.1.1 hβα
    rcases ord_trichotomy (hS _ h1β) (hS _ h2β) with hlt | heq | hgt
    · obtain ⟨γ, hγα, hf₂γ⟩ := h2.2.1.2 (f₁ ⬝ₘ β) h1β
      have hγ_lt : γ ∈ₘ β := (h2.2.2 γ β hγα hβα).mpr (hf₂γ.symm ▸ hlt)
      have h1γ : (f₁ ⬝ₘ γ) = (f₂ ⬝ₘ γ) := ih γ hγ_lt hγα
      have hγeq : γ = β := h1.2.1.1.2 γ hγα β hβα (h1γ.trans hf₂γ)
      exact (mem_irreflM β (hγeq ▸ hγ_lt)).elim
    · exact heq
    · obtain ⟨γ, hγα, hf₁γ⟩ := h1.2.1.2 (f₂ ⬝ₘ β) h2β
      have hγ_lt : γ ∈ₘ β := (h1.2.2 γ β hγα hβα).mpr (hf₁γ.symm ▸ hgt)
      have h1γ : (f₁ ⬝ₘ γ) = (f₂ ⬝ₘ γ) := ih γ hγ_lt hγα
      have hγeq : γ = β := h2.2.1.1.2 γ hγα β hβα (h1γ.symm.trans hf₁γ)
      exact (mem_irreflM β (hγeq ▸ hγ_lt)).elim
  exact ⟨rfl, isFuncM_ext h1.2.1.1.1 h2.2.1.1.1 hpt⟩

/-- Canonical order-isomorphism `ordCollapseM S : otp(S) ≃o S` for any set of ordinals `S`
(returns `emptyM M` if `S` is not a set of ordinals). -/
noncomputable def ordCollapseM (S : M) : M :=
  open Classical in
  if h : ∃ f α : M, IsOrdIsoM f α S then Classical.choose h else emptyM M

lemma ordCollapseM_spec {β S : M} (hβ : IsOrdinalM β) (hS : S ⊆ₘ β) :
    ∃ α : M, IsOrdIsoM (ordCollapseM S) α S := by
  obtain ⟨α, f, hα, _, hfbij, hford⟩ := ord_subset_collapse hβ hS
  have hex : ∃ f' α' : M, IsOrdIsoM f' α' S := ⟨f, α, hα, hfbij, fun a b ha hb => hford a ha b hb⟩
  dsimp only [ordCollapseM]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma ordCollapseM_eq_of_isOrdIsoM {β S α f : M} (hβ : IsOrdinalM β) (hS : S ⊆ₘ β)
    (hf : IsOrdIsoM f α S) : ordCollapseM S = f := by
  obtain ⟨α', h'⟩ := ordCollapseM_spec hβ hS
  exact (isOrdIsoM_unique (fun x hx => isOrdinalM_mem hβ (hS x hx)) h' hf).2

lemma ordCollapseM_fin_dom {β S : M} (hβ : IsOrdinalM β) (hS : S ⊆ₘ β) (hfin : IsFiniteM S) :
    IsOrdIsoM (ordCollapseM S) (cardM S) S := by
  obtain ⟨α, hα⟩ := ordCollapseM_spec hβ hS
  have hcard : CardEqM α (cardM S) := cardEqM_trans ⟨_, hα.2.1⟩ (cardEqM_symm (cardM_cardEq S))
  have hc_om : cardM S ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hfin
  have hα_om : α ∈ₘ omegaM M := by
    rcases ord_trichotomy hα.1 omegaM_isOrdinal with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hinf : IsInfiniteM S := isInfiniteM_iff_omegaM_le.mpr
        (cardLeM_of_cardEqM (heq ▸ ⟨_, hα.2.1⟩))
      exact hinf hfin
    · exfalso
      have hinf : IsInfiniteM S := isInfiniteM_iff_omegaM_le.mpr
        (cardLeM_trans (cardLeM_of_subM (hα.1.1 _ hgt)) (cardLeM_of_cardEqM ⟨_, hα.2.1⟩))
      exact hinf hfin
  have heq : α = cardM S :=
    (cardEqM_iff_eq (omegaM_mem_isCardinal hα_om) (cardM_isCardinal S)).mp hcard
  exact heq ▸ hα

lemma defFn1_ordCollapseM_on (β : M) (hβ : IsOrdinalM β) :
    DefFn1 M (fun S => open Classical in if S ⊆ₘ β then ordCollapseM S else emptyM M) := by
  have hrel : Def2 M (fun S f => S ⊆ₘ β ∧ ∃ α : M, IsOrdIsoM f α S) :=
    (Def2.of_def1_left (Def1.of_def2_right β def2_subM)).and
      (Def2.ex_of_def3 (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) def3_isOrdIsoM)))
  refine (hrel.or ((Def2.of_def1_left (Def1.of_def2_right β def2_subM).not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun S f => ?_
  by_cases hS : S ⊆ₘ β
  · simp only [hS, ↓reduceIte]
    obtain ⟨α₀, h₀⟩ := ordCollapseM_spec hβ hS
    constructor
    · rintro (⟨_, α, hα⟩ | ⟨hnot, _⟩)
      · exact (isOrdIsoM_unique (fun x hx => isOrdinalM_mem hβ (hS x hx)) h₀ hα).2
      · exact (hnot trivial).elim
    · rintro rfl; exact Or.inl ⟨trivial, α₀, h₀⟩
  · simp only [hS, ↓reduceIte]
    constructor
    · rintro (⟨hS', _⟩ | ⟨_, hf0⟩)
      · exact hS'.elim
      · exact hf0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

/-- Internal Lee bridge step 2: `FS_M κ (natToM M 1) (omegaM M) ↔ FS_M κ (omegaM M) (omegaM M)`
for every infinite cardinal `κ`. -/
theorem FS1M_iff_FSOmegaM {κ : M} (hκ : IsInfCardinalM κ) :
    FS_M κ (natToM M 1) (omegaM M) ↔ FS_M κ (omegaM M) (omegaM M) := by
  classical
  constructor
  · intro hFS1 F hF hFcnt
    have h0κ : emptyM M ∈ₘ κ := zero_mem_of_ne_empty hκ.1.1 (fun h0 =>
      notMem_emptyM (emptyM M) (h0 ▸ hκ.2 (emptyM M) mem_omegaM_zero))
    -- Using `choiceM`, simultaneously choose for every `A ∈ₘ finSubM κ` a surjection `e_A : ωₘ → κ`
    -- covering `F ⬝ₘ A`.
    have happ3 : Def3 M (fun e y i => (e ⬝ₘ i) = y) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM)
    let covSet : M → M := fun A =>
      sepM (funsM (omegaM M) κ)
        (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const (F ⬝ₘ A))).imp
          (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const (omegaM M))).and happ3))))
    have hcov_mem : ∀ A e : M, e ∈ₘ covSet A ↔
        IsFuncM e (omegaM M) κ ∧ ∀ y : M, y ∈ₘ (F ⬝ₘ A) → ∃ i : M, i ∈ₘ omegaM M ∧ (e ⬝ₘ i) = y := by
      intro A e
      simp only [covSet, mem_sepM, mem_funsM]
    have hcov_def : DefFn1 M covSet := by
      have h3_in : Def3 M (fun A e y => y ∈ₘ (F ⬝ₘ A) → ∃ i : M, i ∈ₘ omegaM M ∧ (e ⬝ₘ i) = y) := by
        have hFA : Def2 M (fun A y => y ∈ₘ (F ⬝ₘ A)) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM F)).and
            (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun A y =>
            ⟨fun ⟨S, hS, hyS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨F ⬝ₘ A, rfl, h⟩⟩
        have hex : Def2 M (fun e y => ∃ i : M, i ∈ₘ omegaM M ∧ (e ⬝ₘ i) = y) :=
          Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const (omegaM M))).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM)))
        exact (Def3.of_def2_02 hFA).imp (Def3.of_def2_12 hex)
      have h2_cov : Def2 M (fun A e => IsFuncM e (omegaM M) κ ∧
          ∀ y : M, y ∈ₘ (F ⬝ₘ A) → ∃ i : M, i ∈ₘ omegaM M ∧ (e ⬝ₘ i) = y) :=
        (Def2.of_def1_right (Def1.mem_const (funsM (omegaM M) κ))).and (Def2.all_of_def3 h3_in) |>
          fun h => h.iff_of_equiv fun A e => by simp only [mem_funsM]
      have h3_ext : Def3 M (fun A W e => e ∈ₘ W ↔ IsFuncM e (omegaM M) κ ∧
          ∀ y : M, y ∈ₘ (F ⬝ₘ A) → ∃ i : M, i ∈ₘ omegaM M ∧ (e ⬝ₘ i) = y) :=
        (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 h2_cov)
      exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun A W =>
        ⟨fun h => extM fun e => (hcov_mem A e).trans (h e).symm,
         fun h e => by rw [← h]; exact hcov_mem A e⟩
    set CovFam := imageM (finSubM κ) hcov_def
    have hCovFam_ne : ∀ W : M, W ∈ₘ CovFam → ∃ e : M, e ∈ₘ W := by
      intro W hW
      rcases (mem_imageM hcov_def).mp hW with ⟨A, hA, rfl⟩
      have hFA_sub : (F ⬝ₘ A) ⊆ₘ κ := mem_powersetM.mp (appM_mem hF hA)
      by_cases hne : ∃ y : M, y ∈ₘ (F ⬝ₘ A)
      · obtain ⟨e, he_fn, he_surj⟩ := exists_surj_of_cardLeM (hFcnt A hA) hne
        refine ⟨e, (hcov_mem A e).mpr ⟨⟨fun p hp => ?_, fun i hi => ?_⟩, he_surj⟩⟩
        · rcases mem_prodM.mp (he_fn.1 p hp) with ⟨i, hi, y, hy, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, hFA_sub y hy⟩
        · obtain ⟨y, hy, hiy, huniq⟩ := he_fn.2 i hi
          exact ⟨y, hFA_sub y hy, hiy, huniq⟩
      · refine ⟨mkFuncM (omegaM M) (DefFn1.const (emptyM M)), (hcov_mem A _).mpr
          ⟨isFuncM_mkFuncM _ fun _ _ => h0κ, fun y hy => (hne ⟨y, hy⟩).elim⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hCovFam_ne
    -- Define `G : finSubM κ → powersetM κ` with `|G ⬝ₘ B| ≤ 1`:
    -- if `∃ i k ∈ₘ ωₘ, CardEqM B (cantorM i k)`, let `A_B := funcImgM (ordCollapseM B) k`
    -- and output `{ch ⬝ₘ covSet A_B ⬝ₘ i}`; else `∅ₘ`.
    let oc : M → M := fun B => if B ⊆ₘ κ then ordCollapseM B else emptyM M
    have hoc_def : DefFn1 M oc := defFn1_ordCollapseM_on κ hκ.1.1
    let enumA : M → M := fun A => ch ⬝ₘ covSet A
    have henum_def : DefFn1 M enumA := DefFn1.comp hcov_def (DefFn2.fix_left defFn2_appM ch)
    let Gfn : M → M := fun B =>
      if h : ∃ i k : M, i ∈ₘ omegaM M ∧ k ∈ₘ omegaM M ∧ CardEqM B (cantorM i k) then
        let i := Classical.choose h
        let k := Classical.choose (Classical.choose_spec h)
        singM (enumA (funcImgM (oc B) k) ⬝ₘ i)
      else emptyM M
    have hG_def : DefFn1 M Gfn := by
      have h4_eq : Definable M (fun xs : Fin 4 → M =>
          xs 2 ∈ₘ omegaM M ∧ xs 3 ∈ₘ omegaM M ∧ CardEqM (xs 0) (cantorM (xs 2) (xs 3)) ∧
          singM (enumA (funcImgM (oc (xs 0)) (xs 3)) ⬝ₘ xs 2) = xs 1) := by
        have hceq : Definable M (fun xs : Fin 4 → M => CardEqM (xs 0) (cantorM (xs 2) (xs 3))) := by
          have h5 : Definable M (fun ys : Fin 5 → M =>
              cantorM (ys 2) (ys 3) = ys 4 ∧ CardEqM (ys 0) (ys 4)) :=
            (Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![2, 3, 4] : Fin 3 → Fin 5)) defFn2_cantorM)).and
            (Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![0, 4] : Fin 2 → Fin 5)) def2_cardEqM))
          exact (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨c, hc, hce⟩ => hc ▸ hce, fun h => ⟨cantorM (xs 2) (xs 3), rfl, h⟩⟩
        have hval : Definable M (fun xs : Fin 4 → M =>
            singM (enumA (funcImgM (oc (xs 0)) (xs 3)) ⬝ₘ xs 2) = xs 1) := by
          -- Step 1: `A = funcImgM (oc (xs 0)) (xs 3)`
          have hA : Definable M (fun ys : Fin 5 → M => funcImgM (oc (ys 0)) (ys 3) = ys 4) := by
            have h6 : Definable M (fun zs : Fin 6 → M => oc (zs 0) = zs 5 ∧ funcImgM (zs 5) (zs 3) = zs 4) :=
              (Definable.iff_of_equiv (fun zs => by simp)
                (Definable.reindex (g := (![0, 5] : Fin 2 → Fin 6)) hoc_def)).and
              (Definable.iff_of_equiv (fun zs => by simp)
                (Definable.reindex (g := (![5, 3, 4] : Fin 3 → Fin 6)) defFn2_funcImgM))
            exact (Definable.ex h6).iff_of_equiv fun ys => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨o, ho, hf⟩ => ho ▸ hf, fun h => ⟨oc (ys 0), rfl, h⟩⟩
          -- Step 2: `singM (enumA (ys 4) ⬝ₘ ys 2) = ys 1`
          have hS : Definable M (fun ys : Fin 5 → M => singM (enumA (ys 4) ⬝ₘ ys 2) = ys 1) := by
            have h7 : Definable M (fun ws : Fin 7 → M =>
                enumA (ws 4) = ws 5 ∧ (ws 5 ⬝ₘ ws 2) = ws 6 ∧ singM (ws 6) = ws 1) :=
              (Definable.iff_of_equiv (fun ws => by simp)
                (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 7)) henum_def)).and
              ((Definable.iff_of_equiv (fun ws => by simp)
                (Definable.reindex (g := (![5, 2, 6] : Fin 3 → Fin 7)) defFn2_appM)).and
              (Definable.iff_of_equiv (fun ws => by simp)
                (Definable.reindex (g := (![6, 1] : Fin 2 → Fin 7)) defFn1_singM)))
            have h6 : Definable M (fun zs : Fin 6 → M =>
                ∃ v, enumA (zs 4) = zs 5 ∧ (zs 5 ⬝ₘ zs 2) = v ∧ singM v = zs 1) :=
              (Definable.ex h7).iff_of_equiv fun zs => by simp only [Fin.snoc]; rfl
            exact (Definable.ex h6).iff_of_equiv fun ys => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨e, v, he, hv, hs⟩ => by rw [← he] at hv; rw [← hv] at hs; exact hs,
                     fun h => ⟨enumA (ys 4), enumA (ys 4) ⬝ₘ ys 2, rfl, rfl, h⟩⟩
          exact (Definable.ex (hA.and hS)).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨A, hA', hS'⟩ => by rw [← hA'] at hS'; exact hS',
                   fun h => ⟨funcImgM (oc (xs 0)) (xs 3), rfl, h⟩⟩
        exact (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM M)))).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM M)))).and
            (hceq.and hval))
      have h3_ex : Def3 M (fun B y i => ∃ k, i ∈ₘ omegaM M ∧ k ∈ₘ omegaM M ∧
          CardEqM B (cantorM i k) ∧ singM (enumA (funcImgM (oc B) k) ⬝ₘ i) = y) :=
        (Definable.ex h4_eq).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have h2_pos : Def2 M (fun B y => ∃ i k, i ∈ₘ omegaM M ∧ k ∈ₘ omegaM M ∧
          CardEqM B (cantorM i k) ∧ singM (enumA (funcImgM (oc B) k) ⬝ₘ i) = y) :=
        Def2.ex_of_def3 h3_ex
      have h1_ex : Def1 M (fun B => ∃ i k, i ∈ₘ omegaM M ∧ k ∈ₘ omegaM M ∧
          CardEqM B (cantorM i k)) := by
        have h3c : Def3 M (fun B i k => i ∈ₘ omegaM M ∧ k ∈ₘ omegaM M ∧ CardEqM B (cantorM i k)) := by
          have h4c : Definable M (fun xs : Fin 4 → M =>
              cantorM (xs 1) (xs 2) = xs 3 ∧ CardEqM (xs 0) (xs 3)) :=
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) defFn2_cantorM)).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) def2_cardEqM))
          have h3ce : Def3 M (fun B i k => CardEqM B (cantorM i k)) :=
            (Definable.ex h4c).iff_of_equiv fun xs => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨c, hc, hce⟩ => hc ▸ hce, fun h => ⟨cantorM (xs 1) (xs 2), rfl, h⟩⟩
          exact (Def3.of_def1_1 (Def1.mem_const (omegaM M))).and
            ((Def3.of_def1_2 (Def1.mem_const (omegaM M))).and h3ce)
        exact Def1.ex_of_def2 (Def2.ex_of_def3 h3c)
      refine (h2_pos.or ((Def2.of_def1_left h1_ex.not).and
        (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun B y => ?_
      dsimp only [Gfn]
      by_cases h : ∃ i k : M, i ∈ₘ omegaM M ∧ k ∈ₘ omegaM M ∧ CardEqM B (cantorM i k)
      · simp only [h, ↓reduceDIte]
        set i₀ := Classical.choose h
        set k₀ := Classical.choose (Classical.choose_spec h)
        have hspec0 : i₀ ∈ₘ omegaM M ∧ k₀ ∈ₘ omegaM M ∧ CardEqM B (cantorM i₀ k₀) :=
          Classical.choose_spec (Classical.choose_spec h)
        constructor
        · rintro (⟨i, k, hi, hk, hce, hy⟩ | ⟨hnot, _⟩)
          · have hceq_c : CardEqM (cantorM i₀ k₀) (cantorM i k) :=
              cardEqM_trans (cardEqM_symm hspec0.2.2) hce
            have hcant_eq : cantorM i₀ k₀ = cantorM i k :=
              (cardEqM_iff_eq (omegaM_mem_isCardinal (cantorM_mem_omegaM hspec0.1 hspec0.2.1))
                (omegaM_mem_isCardinal (cantorM_mem_omegaM hi hk))).mp hceq_c
            obtain ⟨rfl, rfl⟩ := cantorM_inj hspec0.1 hspec0.2.1 hi hk hcant_eq
            exact hy
          · exact (hnot trivial).elim
        · rintro rfl; exact Or.inl ⟨i₀, k₀, hspec0.1, hspec0.2.1, hspec0.2.2, rfl⟩
      · simp only [h, ↓reduceDIte]
        constructor
        · rintro (⟨i, k, hi, hk, hce, _⟩ | ⟨_, hy0⟩)
          · exact (h ⟨i, k, hi, hk, hce⟩).elim
          · exact hy0.symm
        · rintro rfl; exact Or.inr ⟨not_false, rfl⟩
    have hG_mem : ∀ B : M, B ∈ₘ finSubM κ → Gfn B ∈ₘ powersetM κ ∧ CardLeM (Gfn B) (natToM M 1) := by
      intro B hB
      have hBsub : B ⊆ₘ κ := (mem_finSubM.mp hB).1
      dsimp only [Gfn]
      split_ifs with h
      · set i₀ := Classical.choose h
        set k₀ := Classical.choose (Classical.choose_spec h)
        have hspec0 : i₀ ∈ₘ omegaM M ∧ k₀ ∈ₘ omegaM M ∧ CardEqM B (cantorM i₀ k₀) :=
          Classical.choose_spec (Classical.choose_spec h)
        set A_B := funcImgM (oc B) k₀
        have hAB_fin : A_B ∈ₘ finSubM κ := by
          have hocB : oc B = ordCollapseM B := by simp [oc, hBsub]
          have hiso : IsOrdIsoM (ordCollapseM B) (cardM B) B :=
            ordCollapseM_fin_dom hκ.1.1 hBsub (mem_finSubM.mp hB).2
          have hcardB : cardM B = cantorM i₀ k₀ := by
            rw [← cardM_eq_self (omegaM_mem_isCardinal (cantorM_mem_omegaM hspec0.1 hspec0.2.1))]
            exact cardM_eq_iff.mpr hspec0.2.2
          have hk₀_le : k₀ ⊆ₘ cardM B := hcardB ▸ addM_le_right hspec0.2.1
            (triM_mem_omegaM (addM_mem_omegaM hspec0.1 hspec0.2.1))
          refine mem_finSubM.mpr ⟨fun x hx => ?_, isFiniteM_funcImgM ⟨k₀, hspec0.2.1, cardEqM_refl k₀⟩⟩
          rcases mem_funcImgM.mp hx with ⟨j, hj, rfl⟩
          rw [hocB]
          exact hBsub _ (appM_mem hiso.2.1.1.1 (hk₀_le j hj))
        have hcov_in : covSet A_B ∈ₘ CovFam := (mem_imageM hcov_def).mpr ⟨A_B, hAB_fin, rfl⟩
        have henum_fn : IsFuncM (enumA A_B) (omegaM M) κ := ((hcov_mem A_B _).mp (hch_mem _ hcov_in)).1
        refine ⟨mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ appM_mem henum_fn hspec0.1, ?_⟩
        refine ⟨mkFuncM (singM (enumA A_B ⬝ₘ i₀)) (DefFn1.const (emptyM M)),
          isFuncM_mkFuncM _ fun _ _ => mem_succOrdM.mpr (Or.inl rfl),
          fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
      · exact ⟨mem_powersetM.mpr fun _ h0 => (notMem_emptyM _ h0).elim,
          cardLeM_of_subM fun _ h0 => (notMem_emptyM _ h0).elim⟩
    set G := mkFuncM (finSubM κ) hG_def
    have hG_fn : IsFuncM G (finSubM κ) (powersetM κ) := isFuncM_mkFuncM hG_def fun B hB => (hG_mem B hB).1
    have hG1 : ∀ B : M, B ∈ₘ finSubM κ → CardLeM (G ⬝ₘ B) (natToM M 1) := fun B hB => by
      rw [appM_mkFuncM hG_def (fun B' hB' => (hG_mem B' hB').1) hB]
      exact (hG_mem B hB).2
    obtain ⟨Y, hYcard, hYfree⟩ := hFS1 G hG_fn hG1
    -- Take the strictly increasing `ωₘ`-initial segment `z : ωₘ → Y` via `ordCollapseM Y`!
    obtain ⟨α, hα⟩ := ordCollapseM_spec hκ.1.1 hYfree.1
    have hω_le_α : omegaM M ⊆ₘ α := by
      rcases ord_trichotomy omegaM_isOrdinal hα.1 with hlt | heq | hgt
      · exact hα.1.1 _ hlt
      · exact heq ▸ subM_refl α
      · exfalso
        have hYfin : IsFiniteM Y := ⟨α, hgt, cardEqM_symm ⟨_, hα.2.1⟩⟩
        exact (isInfiniteM_iff_omegaM_le.mpr (cardLeM_of_cardEqM (cardEqM_symm hYcard))) hYfin
    set z := restrictM (ordCollapseM Y) (omegaM M)
    have hz_fn : IsFuncM z (omegaM M) Y := isFuncM_restrict hα.2.1.1.1 hω_le_α
    have hz_ord : ∀ a b : M, a ∈ₘ omegaM M → b ∈ₘ omegaM M → (a ∈ₘ b ↔ (z ⬝ₘ a) ∈ₘ (z ⬝ₘ b)) := by
      intro a b ha hb
      rw [appM_restrict hα.2.1.1.1 hω_le_α ha, appM_restrict hα.2.1.1.1 hω_le_α hb]
      exact hα.2.2 a b (hω_le_α a ha) (hω_le_α b hb)
    have hz_inj : IsInjM z (omegaM M) Y := ⟨hz_fn, fun a ha b hb heq => by
      rw [appM_restrict hα.2.1.1.1 hω_le_α ha, appM_restrict hα.2.1.1.1 hω_le_α hb] at heq
      exact hα.2.1.1.2 a (hω_le_α a ha) b (hω_le_α b hb) heq⟩
    set Z := ranM z
    have hZY : Z ⊆ₘ Y := fun x hx => by
      rcases mem_ranM.mp hx with ⟨n, hn⟩
      exact (opairM_mem_prodM.mp (hz_fn.1 _ hn)).2
    have hZcard : CardEqM Z (omegaM M) := by
      have hz_ran : IsFuncM z (omegaM M) Z :=
        ⟨fun p hp => by
          rcases mem_prodM.mp (hz_fn.1 p hp) with ⟨a, ha, b, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩,
         fun a ha => by
          obtain ⟨b, _, hab, huniq⟩ := hz_fn.2 a ha
          exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩⟩
      exact cardEqM_symm ⟨z, ⟨hz_ran, hz_inj.2⟩, fun y hy => by
        rcases mem_ranM.mp hy with ⟨n, hn⟩
        exact ⟨n, (opairM_mem_prodM.mp (hz_fn.1 _ hn)).1, appM_eq_of_mem hz_ran hn⟩⟩
    refine ⟨Z, hZcard, subM_trans hZY hYfree.1, fun A hA hAZ y hyF hyZ => ?_⟩
    by_contra hyA
    have hcov_in : covSet A ∈ₘ CovFam := (mem_imageM hcov_def).mpr ⟨A, hA, rfl⟩
    obtain ⟨i, hi, hei⟩ := ((hcov_mem A _).mp (hch_mem _ hcov_in)).2 y hyF
    set k := cardM A
    have hk : k ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hA).2
    -- Collect the `z`-indices of `insertM y A` to find a strict upper bound `N ∈ₘ ωₘ`.
    set zInv := invFuncM z Z
    have hz_bij : IsBijM z (omegaM M) Z := by
      have hz_ran : IsFuncM z (omegaM M) Z :=
        ⟨fun p hp => by
          rcases mem_prodM.mp (hz_fn.1 p hp) with ⟨a, ha, b, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩,
         fun a ha => by
          obtain ⟨b, _, hab, huniq⟩ := hz_fn.2 a ha
          exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩⟩
      exact ⟨⟨hz_ran, hz_inj.2⟩, fun w hw => by
        rcases mem_ranM.mp hw with ⟨n, hn⟩
        exact ⟨n, (opairM_mem_prodM.mp (hz_fn.1 _ hn)).1, appM_eq_of_mem hz_ran hn⟩⟩
    have hzInv_bij : IsBijM zInv Z (omegaM M) := isBijM_invFuncM hz_bij
    set Idx := funcImgM zInv (insertM y A)
    have hIdx_fin : Idx ∈ₘ finSubM (omegaM M) := by
      refine mem_finSubM.mpr ⟨fun n hn => ?_, isFiniteM_funcImgM (isFiniteM_insert (mem_finSubM.mp hA).2)⟩
      rcases mem_funcImgM.mp hn with ⟨w, hw, rfl⟩
      rcases mem_insertM.mp hw with rfl | hwA
      · exact appM_mem hzInv_bij.1.1 hyZ
      · exact appM_mem hzInv_bij.1.1 (hAZ w hwA)
    obtain ⟨N, hN, hNbd⟩ := exists_bound_of_fin_sub_omegaM hIdx_fin
    -- Build `extra := {z ⬝ₘ (addM N j) | j ∈ₘ triM (addM i k)}` and `B := A ∪ₘ extra`.
    set m := triM (addM i k)
    have hm : m ∈ₘ omegaM M := triM_mem_omegaM (addM_mem_omegaM hi hk)
    let shZ : M → M := fun j => z ⬝ₘ addM N j
    have hshZ_def : DefFn1 M shZ :=
      DefFn1.comp (DefFn2.fix_left defFn2_addM N) (DefFn2.fix_left defFn2_appM z)
    set extra := imageM m hshZ_def
    have hextra_sub : extra ⊆ₘ Z := fun w hw => by
      rcases (mem_imageM hshZ_def).mp hw with ⟨j, hj, rfl⟩
      exact appM_mem hz_bij.1.1 (addM_mem_omegaM hN (omegaM_isOrdinal.1 m hm j hj))
    have hextra_gt : ∀ a w : M, a ∈ₘ insertM y A → w ∈ₘ extra → a ∈ₘ w := by
      intro a w ha hw
      rcases (mem_imageM hshZ_def).mp hw with ⟨j, hj, rfl⟩
      have haZ : a ∈ₘ Z := by
        rcases mem_insertM.mp ha with rfl | haA
        · exact hyZ
        · exact hAZ a haA
      set n_a := zInv ⬝ₘ a
      have hn_a : n_a ∈ₘ omegaM M := appM_mem hzInv_bij.1.1 haZ
      have hn_a_lt_N : n_a ∈ₘ N := hNbd n_a (mem_funcImgM.mpr ⟨a, ha, rfl⟩)
      have hj_om : j ∈ₘ omegaM M := omegaM_isOrdinal.1 m hm j hj
      have hN_le : N ⊆ₘ addM N j := addM_le_right hN hj_om
      have hn_a_lt : n_a ∈ₘ addM N j := hN_le n_a hn_a_lt_N
      have hza : (z ⬝ₘ n_a) = a := appM_invFuncM_right hz_bij haZ
      rw [← hza]
      exact (hz_ord n_a (addM N j) hn_a (addM_mem_omegaM hN hj_om)).mp hn_a_lt
    have hdisj : ∀ a : M, a ∈ₘ A → ¬ (a ∈ₘ extra) := fun a ha hwa =>
      mem_irreflM a (hextra_gt a a (mem_insertM.mpr (Or.inr ha)) hwa)
    have hextra_card : CardEqM extra m := by
      refine cardEqM_symm ⟨mkFuncM m hshZ_def,
        ⟨isFuncM_mkFuncM hshZ_def fun j hj => (mem_imageM hshZ_def).mpr ⟨j, hj, rfl⟩,
         fun j₁ hj₁ j₂ hj₂ heq => ?_⟩, fun w hw => ?_⟩
      · rw [appM_mkFuncM hshZ_def (fun j hj => (mem_imageM hshZ_def).mpr ⟨j, hj, rfl⟩) hj₁,
            appM_mkFuncM hshZ_def (fun j hj => (mem_imageM hshZ_def).mpr ⟨j, hj, rfl⟩) hj₂] at heq
        have hj₁ω := omegaM_isOrdinal.1 m hm j₁ hj₁
        have hj₂ω := omegaM_isOrdinal.1 m hm j₂ hj₂
        exact addM_cancel_left hN hj₁ω hj₂ω
          (hz_inj.2 _ (addM_mem_omegaM hN hj₁ω) _ (addM_mem_omegaM hN hj₂ω) heq)
      · rcases (mem_imageM hshZ_def).mp hw with ⟨j, hj, rfl⟩
        exact ⟨j, hj, appM_mkFuncM hshZ_def (fun j' hj' => (mem_imageM hshZ_def).mpr ⟨j', hj', rfl⟩) hj⟩
    set B := A ∪ₘ extra
    have hB_card : CardEqM B (cantorM i k) :=
      cardEqM_union_disjoint_fin hk hm (cardEqM_symm (cardM_cardEq A)) hextra_card hdisj
    have hB_subZ : B ⊆ₘ Z := fun w hw => by
      rcases mem_unionM.mp hw with hwA | hwE
      · exact hAZ w hwA
      · exact hextra_sub w hwE
    have hB_fin : B ∈ₘ finSubM κ :=
      mem_finSubM.mpr ⟨subM_trans hB_subZ (subM_trans hZY hYfree.1),
        ⟨cantorM i k, cantorM_mem_omegaM hi hk, hB_card⟩⟩
    have hy_not_B : ¬ (y ∈ₘ B) := by
      intro hyB
      rcases mem_unionM.mp hyB with hyA' | hyE
      · exact hyA hyA'
      · exact mem_irreflM y (hextra_gt y y (mem_insertM.mpr (Or.inl rfl)) hyE)
    -- Show `funcImgM (ordCollapseM B) k = A`!
    have hA_eq_init : funcImgM (ordCollapseM B) k = A := by
      have hisoB : IsOrdIsoM (ordCollapseM B) (cardM B) B :=
        ordCollapseM_fin_dom hκ.1.1 (mem_finSubM.mp hB_fin).1 (mem_finSubM.mp hB_fin).2
      have hisoA : IsOrdIsoM (ordCollapseM A) k A :=
        ordCollapseM_fin_dom hκ.1.1 (mem_finSubM.mp hA).1 (mem_finSubM.mp hA).2
      have hcardB : cardM B = cantorM i k := by
        rw [← cardM_eq_self (omegaM_mem_isCardinal (cantorM_mem_omegaM hi hk))]
        exact cardM_eq_iff.mpr hB_card
      have hk_le : k ⊆ₘ cardM B := hcardB ▸ addM_le_right hk hm
      -- Build an explicit order isomorphism `φ : cantorM i k ≃o B` agreeing with `ordCollapseM A` on `k`
      -- and with `shZ` on `[k, k + m)`!
      -- Even simpler: prove `∀ t ∈ₘ k, ordCollapseM B ⬝ₘ t = ordCollapseM A ⬝ₘ t` by `ord_ind`!
      have hP : Def1 M (fun t => t ∈ₘ k → (ordCollapseM B ⬝ₘ t) = (ordCollapseM A ⬝ₘ t)) :=
        (Def1.mem_const k).imp
          (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM (ordCollapseM B))
            (DefFn2.fix_left defFn2_appM (ordCollapseM A)))
      have hagree : ∀ t : M, t ∈ₘ k → (ordCollapseM B ⬝ₘ t) = (ordCollapseM A ⬝ₘ t) := by
        intro t ht
        refine ord_ind hP (fun u _ ih huk => ?_) t (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk t ht)) ht
        have huB : (ordCollapseM B ⬝ₘ u) ∈ₘ B := appM_mem hisoB.2.1.1.1 (hk_le u huk)
        have huA : (ordCollapseM A ⬝ₘ u) ∈ₘ A := appM_mem hisoA.2.1.1.1 huk
        have hord_uB : IsOrdinalM (ordCollapseM B ⬝ₘ u) :=
          isOrdinalM_mem hκ.1.1 ((mem_finSubM.mp hB_fin).1 _ huB)
        have hord_uA : IsOrdinalM (ordCollapseM A ⬝ₘ u) :=
          isOrdinalM_mem hκ.1.1 ((mem_finSubM.mp hA).1 _ huA)
        rcases ord_trichotomy hord_uB hord_uA with hlt | heq | hgt
        · -- `ordCollapseM B ⬝ₘ u ∈ₘ ordCollapseM A ⬝ₘ u ∈ₘ A`, so `ordCollapseM B ⬝ₘ u ∈ₘ A` (cannot be in `extra`!).
          have huB_in_A : (ordCollapseM B ⬝ₘ u) ∈ₘ A := by
            rcases mem_unionM.mp huB with h | hE
            · exact h
            · exact (mem_asymmM hlt (hextra_gt _ _ (mem_insertM.mpr (Or.inr huA)) hE)).elim
          obtain ⟨v, hvk, hvA⟩ := hisoA.2.1.2 _ huB_in_A
          have hv_lt : v ∈ₘ u := (hisoA.2.2 v u hvk huk).mpr (hvA.symm ▸ hlt)
          have hveq : (ordCollapseM B ⬝ₘ v) = (ordCollapseM A ⬝ₘ v) := ih v hv_lt hvk
          have hvu : v = u := hisoB.2.1.1.2 v (hk_le v hvk) u (hk_le u huk) (hveq.trans hvA)
          exact (mem_irreflM u (hvu ▸ hv_lt)).elim
        · exact heq
        · obtain ⟨v, hvB, hvBeq⟩ := hisoB.2.1.2 _ (mem_unionM.mpr (Or.inl huA))
          have hv_lt : v ∈ₘ u := (hisoB.2.2 v u hvB (hk_le u huk)).mpr (hvBeq.symm ▸ hgt)
          have hvk : v ∈ₘ k := (isOrdinalM_mem omegaM_isOrdinal hk).1 u huk v hv_lt
          have hveq : (ordCollapseM B ⬝ₘ v) = (ordCollapseM A ⬝ₘ v) := ih v hv_lt hvk
          have hvu : v = u := hisoA.2.1.1.2 v hvk u huk (hveq.symm.trans hvBeq)
          exact (mem_irreflM u (hvu ▸ hv_lt)).elim
      apply extM; intro x
      rw [mem_funcImgM]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [hagree t ht]; exact appM_mem hisoA.2.1.1.1 ht
      · intro hxA
        obtain ⟨t, ht, htx⟩ := hisoA.2.1.2 x hxA
        exact ⟨t, ht, (hagree t ht).trans htx⟩
    -- Compute `G ⬝ₘ B = singM y`, contradicting `hYfree`!
    have hy_in_GB : y ∈ₘ (G ⬝ₘ B) := by
      rw [appM_mkFuncM hG_def (fun B' hB' => (hG_mem B' hB').1) hB_fin]
      dsimp only [Gfn]
      have hex : ∃ i' k' : M, i' ∈ₘ omegaM M ∧ k' ∈ₘ omegaM M ∧ CardEqM B (cantorM i' k') :=
        ⟨i, k, hi, hk, hB_card⟩
      simp only [hex, ↓reduceDIte]
      set i₀ := Classical.choose hex
      set k₀ := Classical.choose (Classical.choose_spec hex)
      have hspec0 : i₀ ∈ₘ omegaM M ∧ k₀ ∈ₘ omegaM M ∧ CardEqM B (cantorM i₀ k₀) :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hcant_eq : cantorM i₀ k₀ = cantorM i k :=
        (cardEqM_iff_eq (omegaM_mem_isCardinal (cantorM_mem_omegaM hspec0.1 hspec0.2.1))
          (omegaM_mem_isCardinal (cantorM_mem_omegaM hi hk))).mp
          (cardEqM_trans (cardEqM_symm hspec0.2.2) hB_card)
      obtain ⟨hi_eq, hk_eq⟩ := cantorM_inj hspec0.1 hspec0.2.1 hi hk hcant_eq
      have hocB : oc B = ordCollapseM B := by simp [oc, (mem_finSubM.mp hB_fin).1]
      change y ∈ₘ singM (enumA (funcImgM (oc B) k₀) ⬝ₘ i₀)
      rw [hi_eq, hk_eq, hocB, hA_eq_init, mem_singM]
      exact hei.symm
    exact hy_not_B (hYfree.2 B hB_fin (subM_trans hB_subZ hZY) y hy_in_GB (hZY y hyZ))
  · intro hFSom F hF hF1
    refine hFSom F hF fun A hA => cardLeM_trans (hF1 A hA) (cardLeM_of_subM ?_)
    intro z hz
    rcases mem_succOrdM.mp hz with rfl | h0
    · exact mem_omegaM_zero
    · exact (notMem_emptyM z h0).elim

/-- Internal Lee bridge step 3: `FS_M κ μ lam ↔ Fr_M κ μ lam` for infinite cardinals `κ, μ`
(with `ωₘ ⊆ₘ μ` and `lam` arbitrary). -/
theorem FSOmegaM_iff_FrOmegaM {κ μ lam : M} (hκ : IsInfCardinalM κ) (hμ : IsInfCardinalM μ) :
    FS_M κ μ lam ↔ Fr_M κ μ lam := by
  classical
  have h0κ : emptyM M ∈ₘ κ := zero_mem_of_ne_empty hκ.1.1 (fun h0 =>
    notMem_emptyM (emptyM M) (h0 ▸ hκ.2 (emptyM M) mem_omegaM_zero))
  constructor
  · intro hFS U Ops hκU hOps hOps_le
    let Ffn : M → M := fun A => hullM U Ops A ∩ₘ κ
    have hF_def : DefFn1 M Ffn :=
      DefFn1.comp (defFn1_hullM hOps) (DefFn2.fix_right defFn2_interM κ)
    have hF_mem : ∀ A : M, A ∈ₘ finSubM κ → Ffn A ∈ₘ powersetM κ := fun _ _ =>
      mem_powersetM.mpr fun _ h => (mem_interM.mp h).2
    set F := mkFuncM (finSubM κ) hF_def
    have hF_fn : IsFuncM F (finSubM κ) (powersetM κ) := isFuncM_mkFuncM hF_def hF_mem
    have hF_le : ∀ A : M, A ∈ₘ finSubM κ → CardLeM (F ⬝ₘ A) μ := by
      intro A hA
      rw [appM_mkFuncM hF_def hF_mem hA]
      have hA_le : CardLeM A μ := by
        obtain ⟨k, hk, hbij⟩ := (mem_finSubM.mp hA).2
        exact cardLeM_trans (cardLeM_of_cardEqM hbij)
          (cardLeM_of_subM (subM_trans (omegaM_isOrdinal.1 k hk) hμ.2))
      exact cardLeM_trans (cardLeM_of_subM fun _ h => (mem_interM.mp h).1)
        (cardLeM_hullM hμ hOps hOps_le hA_le)
    obtain ⟨X, hXcard, hXfree⟩ := hFS F hF_fn hF_le
    refine ⟨X, hXfree.1, cardLeM_of_cardEqM (cardEqM_symm hXcard), fun x hx hxH => ?_⟩
    obtain ⟨B, hBfin, hxHB⟩ := hullM_finite_support hOps hxH
    have hBsub : B ⊆ₘ (X \ₘ singM x) := fun z hz => (mem_interM.mp ((mem_finSubM.mp hBfin).1 z hz)).1
    have hBsubX : B ⊆ₘ X := fun z hz => (mem_sdiffM.mp (hBsub z hz)).1
    have hBκ : B ∈ₘ finSubM κ := mem_finSubM.mpr ⟨subM_trans hBsubX hXfree.1, (mem_finSubM.mp hBfin).2⟩
    have hxFB : x ∈ₘ (F ⬝ₘ B) := by
      rw [appM_mkFuncM hF_def hF_mem hBκ]
      exact mem_interM.mpr ⟨hxHB, hXfree.1 x hx⟩
    have hxB : x ∈ₘ B := hXfree.2 B hBκ hBsubX x hxFB hx
    exact (mem_sdiffM.mp (hBsub x hxB)).2 (mem_singM.mpr rfl)
  · intro hFr F hF hF_le
    -- Simultaneously pick surjections `e_A : μ → κ` covering `F ⬝ₘ A` for every `A ∈ₘ finSubM κ`.
    have happ3 : Def3 M (fun e y α => (e ⬝ₘ α) = y) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM)
    let covSet : M → M := fun A =>
      sepM (funsM μ κ)
        (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const (F ⬝ₘ A))).imp
          (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const μ)).and happ3))))
    have hcov_mem : ∀ A e : M, e ∈ₘ covSet A ↔
        IsFuncM e μ κ ∧ ∀ y : M, y ∈ₘ (F ⬝ₘ A) → ∃ α : M, α ∈ₘ μ ∧ (e ⬝ₘ α) = y := by
      intro A e; simp only [covSet, mem_sepM, mem_funsM]
    have hcov_def : DefFn1 M covSet := by
      have h3_in : Def3 M (fun A e y => y ∈ₘ (F ⬝ₘ A) → ∃ α : M, α ∈ₘ μ ∧ (e ⬝ₘ α) = y) := by
        have hFA : Def2 M (fun A y => y ∈ₘ (F ⬝ₘ A)) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM F)).and
            (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun A y =>
            ⟨fun ⟨S, hS, hyS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨F ⬝ₘ A, rfl, h⟩⟩
        have hex : Def2 M (fun e y => ∃ α : M, α ∈ₘ μ ∧ (e ⬝ₘ α) = y) :=
          Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const μ)).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM)))
        exact (Def3.of_def2_02 hFA).imp (Def3.of_def2_12 hex)
      have h2_cov : Def2 M (fun A e => IsFuncM e μ κ ∧
          ∀ y : M, y ∈ₘ (F ⬝ₘ A) → ∃ α : M, α ∈ₘ μ ∧ (e ⬝ₘ α) = y) :=
        ((Def2.of_def1_right (Def1.mem_const (funsM μ κ))).and (Def2.all_of_def3 h3_in)).iff_of_equiv
          fun A e => by simp only [mem_funsM]
      have h3_ext : Def3 M (fun A W e => e ∈ₘ W ↔ IsFuncM e μ κ ∧
          ∀ y : M, y ∈ₘ (F ⬝ₘ A) → ∃ α : M, α ∈ₘ μ ∧ (e ⬝ₘ α) = y) :=
        (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 h2_cov)
      exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun A W =>
        ⟨fun h => extM fun e => (hcov_mem A e).trans (h e).symm,
         fun h e => by rw [← h]; exact hcov_mem A e⟩
    set CovFam := imageM (finSubM κ) hcov_def
    have hCovFam_ne : ∀ W : M, W ∈ₘ CovFam → ∃ e : M, e ∈ₘ W := by
      intro W hW
      rcases (mem_imageM hcov_def).mp hW with ⟨A, hA, rfl⟩
      have hFA_sub : (F ⬝ₘ A) ⊆ₘ κ := mem_powersetM.mp (appM_mem hF hA)
      by_cases hne : ∃ y : M, y ∈ₘ (F ⬝ₘ A)
      · obtain ⟨e, he_fn, he_surj⟩ := exists_surj_of_cardLeM (hF_le A hA) hne
        refine ⟨e, (hcov_mem A e).mpr ⟨⟨fun p hp => ?_, fun α hα => ?_⟩, he_surj⟩⟩
        · rcases mem_prodM.mp (he_fn.1 p hp) with ⟨α, hα, y, hy, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hα, hFA_sub y hy⟩
        · obtain ⟨y, hy, hαy, huniq⟩ := he_fn.2 α hα
          exact ⟨y, hFA_sub y hy, hαy, huniq⟩
      · refine ⟨mkFuncM μ (DefFn1.const (emptyM M)), (hcov_mem A _).mpr
          ⟨isFuncM_mkFuncM _ fun _ _ => h0κ, fun y hy => (hne ⟨y, hy⟩).elim⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hCovFam_ne
    let enumA : M → M := fun A => ch ⬝ₘ covSet A
    have henum_def : DefFn1 M enumA := DefFn1.comp hcov_def (DefFn2.fix_left defFn2_appM ch)
    -- For each pair `(n, α) ∈ₘ ωₘ ×ₘ μ`, build the `n`-ary operation `op(n, α) : funsM n κ → κ`
    -- sending `t ↦ enumA (ranM t) ⬝ₘ α`.
    let mkOp : M → M := fun p =>
      mkFuncM (funsM (fstM p) κ)
        (DefFn1.comp (DefFn1.comp defFn1_ranM henum_def) (DefFn2.fix_right defFn2_appM (sndM p)))
    have hmkOp_def : DefFn1 M mkOp := by
      have h3' : Def3 M (fun p f q => q ∈ₘ f ↔
          ∃ t, t ∈ₘ funsM (fstM p) κ ∧ opairM t (enumA (ranM t) ⬝ₘ sndM p) = q) := by
        have h4_t : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ funsM (fstM (xs 0)) κ) := by
          have h5 : Definable M (fun ys : Fin 5 → M =>
              funsM (fstM (ys 0)) κ = ys 4 ∧ ys 3 ∈ₘ ys 4) :=
            (Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![0, 4] : Fin 2 → Fin 5))
                (DefFn1.comp defFn1_fstM (DefFn2.fix_right defFn2_funsM κ)))).and
            (Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) Def2.mem))
          exact (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨funsM (fstM (xs 0)) κ, rfl, h⟩⟩
        have h4_op : Definable M (fun xs : Fin 4 → M =>
            opairM (xs 3) (enumA (ranM (xs 3)) ⬝ₘ sndM (xs 0)) = xs 2) := by
          have h6 : Definable M (fun zs : Fin 6 → M =>
              enumA (ranM (zs 3)) = zs 4 ∧ (zs 4 ⬝ₘ sndM (zs 0)) = zs 5 ∧ opairM (zs 3) (zs 5) = zs 2) := by
            have h3_app : Def3 M (fun e p v => (e ⬝ₘ sndM p) = v) := by
              have h4a : Definable M (fun as : Fin 4 → M => sndM (as 1) = as 3 ∧ (as 0 ⬝ₘ as 3) = as 2) :=
                (Definable.iff_of_equiv (fun as => by simp)
                  (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_sndM)).and
                (Definable.iff_of_equiv (fun as => by simp)
                  (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_appM))
              exact (Definable.ex h4a).iff_of_equiv fun as => by
                simp only [Fin.snoc]
                exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨sndM (as 1), rfl, h⟩⟩
            exact (Definable.iff_of_equiv (fun zs => by simp)
                (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 6)) (DefFn1.comp defFn1_ranM henum_def))).and
              ((Definable.iff_of_equiv (fun zs => by simp)
                (Definable.reindex (g := (![4, 0, 5] : Fin 3 → Fin 6)) h3_app)).and
              (Definable.iff_of_equiv (fun zs => by simp)
                (Definable.reindex (g := (![3, 5, 2] : Fin 3 → Fin 6)) defFn2_opairM)))
          have h5 : Definable M (fun ys : Fin 5 → M =>
              ∃ v, enumA (ranM (ys 3)) = ys 4 ∧ (ys 4 ⬝ₘ sndM (ys 0)) = v ∧ opairM (ys 3) v = ys 2) :=
            (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
          exact (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨e, v, he, hv, ho⟩ => by rw [← he] at hv; rw [← hv] at ho; exact ho,
                   fun h => ⟨enumA (ranM (xs 3)), enumA (ranM (xs 3)) ⬝ₘ sndM (xs 0), rfl, rfl, h⟩⟩
        have h3_rhs : Def3 M (fun p _ q =>
            ∃ t, t ∈ₘ funsM (fstM p) κ ∧ opairM t (enumA (ranM t) ⬝ₘ sndM p) = q) :=
          (Definable.ex (h4_t.and h4_op)).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Def3.of_def2_12 Def2.mem.swap).iff h3_rhs
      exact (Def2.all_of_def3 h3').iff_of_equiv fun p f =>
        ⟨fun h => extM fun q => (mem_mkFuncM _).trans (by
            simpa only [eq_comm] using (h q).symm),
         fun h q => by
            rw [← h, mem_mkFuncM]⟩
    set Ops := imageM (omegaM M ×ₘ μ) hmkOp_def
    have hmkOp_fn : ∀ n α : M, n ∈ₘ omegaM M → α ∈ₘ μ →
        IsFuncM (mkOp (opairM n α)) (funsM n κ) κ ∧
        ∀ t : M, t ∈ₘ funsM n κ → (mkOp (opairM n α) ⬝ₘ t) = (enumA (ranM t) ⬝ₘ α) := by
      intro n α hn hα
      have hmem_k : ∀ t : M, t ∈ₘ funsM n κ → (enumA (ranM t) ⬝ₘ α) ∈ₘ κ := by
        intro t ht
        have ht_fn : IsFuncM t n κ := mem_funsM.mp ht
        have hran_fin : ranM t ∈ₘ finSubM κ := by
          refine mem_finSubM.mpr ⟨fun y hy => ?_, ?_⟩
          · rcases mem_ranM.mp hy with ⟨j, hj⟩
            exact (opairM_mem_prodM.mp (ht_fn.1 _ hj)).2
          · have ht_ran : IsFuncM t n (ranM t) :=
              ⟨fun p hp => by
                rcases mem_prodM.mp (ht_fn.1 p hp) with ⟨j, hj, y, _, rfl⟩
                exact opairM_mem_prodM.mpr ⟨hj, mem_ranM.mpr ⟨j, hp⟩⟩,
               fun j hj => by
                obtain ⟨y, _, hjy, huniq⟩ := ht_fn.2 j hj
                exact ⟨y, mem_ranM.mpr ⟨j, hjy⟩, hjy, huniq⟩⟩
            have hle : CardLeM (ranM t) n := cardLeM_of_surj ht_ran fun y hy => by
              rcases mem_ranM.mp hy with ⟨j, hj⟩
              exact ⟨j, (opairM_mem_prodM.mp (ht_fn.1 _ hj)).1, appM_eq_of_mem ht_ran hj⟩
            have hc : cardM (ranM t) ⊆ₘ n := by
              rw [← cardM_eq_self (omegaM_mem_isCardinal hn)]; exact cardM_le_iff.mpr hle
            refine isFiniteM_iff_cardM_mem_omegaM.mpr ?_
            rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp hc with hlt | heq
            · exact omegaM_isOrdinal.1 n hn _ hlt
            · exact heq ▸ hn
        have hcov_in : covSet (ranM t) ∈ₘ CovFam := (mem_imageM hcov_def).mpr ⟨ranM t, hran_fin, rfl⟩
        exact appM_mem ((hcov_mem (ranM t) _).mp (hch_mem _ hcov_in)).1 hα
      have hfn : IsFuncM (mkOp (opairM n α)) (funsM n κ) κ := by
        dsimp only [mkOp]; rw [fstM_opairM, sndM_opairM]
        exact isFuncM_mkFuncM _ hmem_k
      refine ⟨hfn, fun t ht => ?_⟩
      dsimp only [mkOp]; rw [fstM_opairM, sndM_opairM]
      exact appM_mkFuncM _ hmem_k ht
    have hOps : IsAlgOpsM κ Ops := by
      intro f hf
      rcases (mem_imageM hmkOp_def).mp hf with ⟨p, hp, rfl⟩
      rcases mem_prodM.mp hp with ⟨n, hn, α, hα, rfl⟩
      exact ⟨n, hn, (hmkOp_fn n α hn hα).1⟩
    have hOps_le : CardLeM Ops μ := by
      have hsurj_fn : IsFuncM (mkFuncM (omegaM M ×ₘ μ) hmkOp_def) (omegaM M ×ₘ μ) Ops :=
        isFuncM_mkFuncM hmkOp_def fun p hp => (mem_imageM hmkOp_def).mpr ⟨p, hp, rfl⟩
      have hle_prod : CardLeM Ops (omegaM M ×ₘ μ) :=
        cardLeM_of_surj hsurj_fn fun f hf => by
          rcases (mem_imageM hmkOp_def).mp hf with ⟨p, hp, rfl⟩
          exact ⟨p, hp, appM_mkFuncM hmkOp_def (fun p' hp' => (mem_imageM hmkOp_def).mpr ⟨p', hp', rfl⟩) hp⟩
      exact cardLeM_trans hle_prod (cardLeM_prod hμ (cardLeM_of_subM hμ.2) (cardLeM_refl μ))
    obtain ⟨X, hXκ, hXlam, hXfree⟩ := hFr κ Ops (subM_refl κ) hOps hOps_le
    obtain ⟨Y, hYX, hYcard⟩ := exists_subset_cardEqM hXlam
    have hYfree : IsFreeInM κ Ops Y := hXfree.mono hYX
    refine ⟨Y, hYcard, subM_trans hYX hXκ, fun A hA hAY y hyF hyY => ?_⟩
    by_contra hyA
    have hcov_in : covSet A ∈ₘ CovFam := (mem_imageM hcov_def).mpr ⟨A, hA, rfl⟩
    obtain ⟨α, hα, heα⟩ := ((hcov_mem A _).mp (hch_mem _ hcov_in)).2 y hyF
    obtain ⟨n, hn, hbijA⟩ := (mem_finSubM.mp hA).2
    obtain ⟨t, ht_bij⟩ := cardEqM_symm hbijA
    have ht_ran : ranM t = A := by
      apply extM; intro a
      constructor
      · intro ha; rcases mem_ranM.mp ha with ⟨j, hj⟩
        exact (opairM_mem_prodM.mp (ht_bij.1.1.1 _ hj)).2
      · intro ha; obtain ⟨j, hj, htj⟩ := ht_bij.2 a ha
        exact mem_ranM.mpr ⟨j, htj ▸ opairM_appM_mem ht_bij.1.1 hj⟩
    have ht_hull : IsFuncM t n (hullM κ Ops (Y \ₘ singM y)) := by
      have hA_sub_hull : A ⊆ₘ hullM κ Ops (Y \ₘ singM y) := fun a ha =>
        subM_hullM a (mem_interM.mpr ⟨mem_sdiffM.mpr ⟨hAY a ha, fun heq => hyA ((mem_singM.mp heq) ▸ ha)⟩,
          (mem_finSubM.mp hA).1 a ha⟩)
      exact ⟨fun p hp => by
        rcases mem_prodM.mp (ht_bij.1.1.1 p hp) with ⟨j, hj, a, ha, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hj, hA_sub_hull a ha⟩,
       fun j hj => by
        obtain ⟨a, ha, hja, huniq⟩ := ht_bij.1.1.2 j hj
        exact ⟨a, hA_sub_hull a ha, hja, huniq⟩⟩
    have ht_funs : t ∈ₘ funsM n κ := mem_funsM.mpr
      ⟨fun p hp => by
        rcases mem_prodM.mp (ht_bij.1.1.1 p hp) with ⟨j, hj, a, ha, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hj, (mem_finSubM.mp hA).1 a ha⟩,
       fun j hj => by
        obtain ⟨a, ha, hja, huniq⟩ := ht_bij.1.1.2 j hj
        exact ⟨a, (mem_finSubM.mp hA).1 a ha, hja, huniq⟩⟩
    set fop := mkOp (opairM n α)
    have hfop_Ops : fop ∈ₘ Ops := (mem_imageM hmkOp_def).mpr ⟨opairM n α, opairM_mem_prodM.mpr ⟨hn, hα⟩, rfl⟩
    have ht_dom : t ∈ₘ domM fop := by
      rw [domM_eq_of_isFuncM (hmkOp_fn n α hn hα).1]; exact ht_funs
    have hy_in_hull : y ∈ₘ hullM κ Ops (Y \ₘ singM y) := by
      have hcl := hullM_closed hOps hfop_Ops hn ht_hull ht_dom
      rwa [(hmkOp_fn n α hn hα).2 t ht_funs, ht_ran, heα] at hcl
    exact hYfree y hyY hy_in_hull

/-- Combined internal Lee (2026) ZFC bridge:
`E623M M ↔ Fr_M (alephOmegaM M) (omegaM M) (omegaM M)`. -/
theorem E623M_iff_FrOmegaM :
    E623M M ↔ Fr_M (alephOmegaM M) (omegaM M) (omegaM M) :=
  E623M_iff_FS1M.trans
    ((FS1M_iff_FSOmegaM alephOmegaM_isInfCardinal).trans
      (FSOmegaM_iff_FrOmegaM alephOmegaM_isInfCardinal ⟨omegaM_isCardinal, subM_refl (omegaM M)⟩))

/-! ### 4. Internalized Koepke (1984) Lemma 1.1 -/

lemma defFn1_cardM : DefFn1 M (cardM (M := M)) :=
  ((Def2.of_def1_right def1_isCardinalM).and def2_cardEqM.swap).iff_of_equiv fun X _κ =>
    ⟨fun ⟨hκ, hEq⟩ => (cardEqM_iff_eq (cardM_isCardinal X) hκ).mp
        (cardEqM_trans (cardM_cardEq X) (cardEqM_symm hEq)),
     fun h => h ▸ ⟨cardM_isCardinal X, cardM_cardEq X⟩⟩

lemma cardM_sub_ord {α : M} (hα : IsOrdinalM α) : cardM α ⊆ₘ α := by
  rcases ord_trichotomy (cardM_isCardinal α).1 hα with hlt | heq | hgt
  · exact hα.1 _ hlt
  · rw [heq]; exact subM_refl α
  · exact (not_cardLeM_of_ord_lt (cardM_isCardinal α) hgt (cardLeM_of_cardEqM (cardM_cardEq α))).elim

/-- Relative freeness `IsRelFreeM U Ops P W`: `W` is free in `(U, Ops)` over parameter set `P`. -/
def IsRelFreeM (U Ops P W : M) : Prop :=
  ∀ w : M, w ∈ₘ W → ¬ (w ∈ₘ hullM U Ops (P ∪ₘ (W \ₘ singM w)))

lemma def2_isRelFreeM {U Ops : M} (hOps : IsAlgOpsM U Ops) :
    Def2 M (fun P W => IsRelFreeM U Ops P W) := by
  have hmemH : Def3 M (fun P W w => w ∈ₘ hullM U Ops (P ∪ₘ (W \ₘ singM w))) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 0 ∪ₘ (xs 1 \ₘ singM (xs 2))) = xs 3 ∧ xs 2 ∈ₘ hullM U Ops (xs 3)) := by
      have harg : Definable M (fun xs : Fin 4 → M => (xs 0 ∪ₘ (xs 1 \ₘ singM (xs 2))) = xs 3) := by
        have h6 : Definable M (fun zs : Fin 6 → M =>
            singM (zs 2) = zs 4 ∧ (zs 1 \ₘ zs 4) = zs 5 ∧ (zs 0 ∪ₘ zs 5) = zs 3) :=
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![2, 4] : Fin 2 → Fin 6)) defFn1_singM)).and
          ((Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![1, 4, 5] : Fin 3 → Fin 6)) defFn2_sdiffM)).and
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![0, 5, 3] : Fin 3 → Fin 6)) defFn2_unionM)))
        have h5 : Definable M (fun ys : Fin 5 → M =>
            ∃ d, singM (ys 2) = ys 4 ∧ (ys 1 \ₘ ys 4) = d ∧ (ys 0 ∪ₘ d) = ys 3) :=
          (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨s, d, hs, hd, hu⟩ => by rw [← hs] at hd; rw [← hd] at hu; exact hu,
                 fun h => ⟨singM (xs 2), xs 1 \ₘ singM (xs 2), rfl, rfl, h⟩⟩
      have hinh : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ hullM U Ops (xs 3)) := by
        have h5 : Definable M (fun ys : Fin 5 → M => hullM U Ops (ys 3) = ys 4 ∧ ys 2 ∈ₘ ys 4) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (defFn1_hullM hOps))).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5)) Def2.mem))
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨H, hH, hm⟩ => hH ▸ hm, fun h => ⟨hullM U Ops (xs 3), rfl, h⟩⟩
      exact harg.and hinh
    exact (Definable.ex h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨xs 0 ∪ₘ (xs 1 \ₘ singM (xs 2)), rfl, h⟩⟩
  exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp hmemH.not)

lemma hullM_ops_mono {U Ops₁ Ops₂ A : M} (hsub : Ops₁ ⊆ₘ Ops₂) (hOps₂ : IsAlgOpsM U Ops₂) :
    hullM U Ops₁ A ⊆ₘ hullM U Ops₂ A :=
  hullM_minimal subM_hullM fun _ _ _ hf hn ht htdom => hullM_closed hOps₂ (hsub _ hf) hn ht htdom

/-- Helper: `2`-tuple function `mkPairTuple a b : funsM (natToM M 2) U`. -/
noncomputable def mkPairTupleM (a b : M) : M :=
  pairM (opairM (emptyM M) a) (opairM (natToM M 1) b)

lemma isFuncM_mkPairTupleM {U a b : M} (ha : a ∈ₘ U) (hb : b ∈ₘ U) :
    IsFuncM (mkPairTupleM a b) (natToM M 2) U := by
  have h0in1 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
  have h1ne0 : natToM M 1 ≠ emptyM M := fun h0 => notMem_emptyM (emptyM M) (h0 ▸ h0in1)
  have h0in2 : emptyM M ∈ₘ natToM M 2 :=
    mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
  have h1in2 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · rcases mem_pairM.mp hp with rfl | rfl
    · exact opairM_mem_prodM.mpr ⟨h0in2, ha⟩
    · exact opairM_mem_prodM.mpr ⟨h1in2, hb⟩
  · rcases mem_succOrdM.mp hj with rfl | hj1
    · refine ⟨b, hb, mem_pairM.mpr (Or.inr rfl), fun y hy => ?_⟩
      rcases mem_pairM.mp hy with h | h
      · exact (h1ne0 (opairM_inj h).1).elim
      · exact (opairM_inj h).2
    · rcases mem_succOrdM.mp hj1 with rfl | hj0
      · refine ⟨a, ha, mem_pairM.mpr (Or.inl rfl), fun y hy => ?_⟩
        rcases mem_pairM.mp hy with h | h
        · exact (opairM_inj h).2
        · exact (h1ne0 (opairM_inj h).1.symm).elim
      · exact (notMem_emptyM j hj0).elim

lemma appM_mkPairTupleM_zero {U a b : M} (ha : a ∈ₘ U) (hb : b ∈ₘ U) :
    (mkPairTupleM a b ⬝ₘ emptyM M) = a :=
  appM_eq_of_mem (isFuncM_mkPairTupleM ha hb) (mem_pairM.mpr (Or.inl rfl))

lemma appM_mkPairTupleM_one {U a b : M} (ha : a ∈ₘ U) (hb : b ∈ₘ U) :
    (mkPairTupleM a b ⬝ₘ natToM M 1) = b :=
  appM_eq_of_mem (isFuncM_mkPairTupleM ha hb) (mem_pairM.mpr (Or.inr rfl))

/-- **Internalized Koepke (1984) Lemma 1.1**:
Assuming `Fr_M (alephOmegaM M) (omegaM M) (omegaM M)` inside `M ⊨ ZFC`, for ANY countable
finitary algebraic structure `(U, Ops)` containing `ℵ_ωₘ`, there exists a strictly increasing
`ωₘ`-sequence `x : ωₘ → ℵ_ωₘ` such that for every `i ∈ₘ ωₘ`:
1. `ωₘ ⊆ₘ x ⬝ₘ i` (every term is an infinite ordinal `< ℵ_ωₘ`),
2. `succCardM (cardM (x ⬝ₘ i)) ⊆ₘ x ⬝ₘ succOrdM i` (`|x_i|^+ ≤ x_{i+1}`),
3. `x` is strictly increasing on `ωₘ`, and
4. **Gap property**: no ordinal `δ ∈ [x_i, |x_i|^+)` lies in the hull of the strict tail
   `hullM U Ops (funcImgM x (omegaM M \ₘ succOrdM i))`. -/
theorem koepke_lemma_1_1
    (hFr : Fr_M (alephOmegaM M) (omegaM M) (omegaM M))
    {U Ops : M} (hκU : alephOmegaM M ⊆ₘ U) (hOps : IsAlgOpsM U Ops)
    (hOps_cnt : CardLeM Ops (omegaM M)) :
    ∃ x : M, IsFuncM x (omegaM M) (alephOmegaM M) ∧
      (∀ i : M, i ∈ₘ omegaM M → omegaM M ⊆ₘ (x ⬝ₘ i)) ∧
      (∀ i : M, i ∈ₘ omegaM M → succCardM (cardM (x ⬝ₘ i)) ⊆ₘ (x ⬝ₘ succOrdM i)) ∧
      (∀ i j : M, i ∈ₘ omegaM M → j ∈ₘ omegaM M → i ∈ₘ j → (x ⬝ₘ i) ∈ₘ (x ⬝ₘ j)) ∧
      (∀ i δ : M, i ∈ₘ omegaM M → (x ⬝ₘ i) ⊆ₘ δ → δ ∈ₘ succCardM (cardM (x ⬝ₘ i)) →
        ¬ (δ ∈ₘ hullM U Ops (funcImgM x (omegaM M \ₘ succOrdM i)))) := by
  classical
  set κ := alephOmegaM M
  have hκ_inf : IsInfCardinalM κ := alephOmegaM_isInfCardinal
  have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl (omegaM M)⟩
  have h0κ : emptyM M ∈ₘ κ := zero_mem_of_ne_empty hκ_inf.1.1 (fun h0 =>
    notMem_emptyM (emptyM M) (h0 ▸ hκ_inf.2 (emptyM M) mem_omegaM_zero))
  have h0U : emptyM M ∈ₘ U := hκU _ h0κ
  -- Step 1: Expand `Ops` with all constants `k ∈ₘ ωₘ` and bijection ops `op1, op2` for `δ ∈ₘ κ`.
  -- 1a. Constant `0`-ary operations for every `k ∈ₘ ωₘ`.
  let constOp : M → M := fun k => singM (opairM (emptyM M) k)
  have hconstOp_def : DefFn1 M constOp :=
    DefFn1.comp (DefFn2.fix_left defFn2_opairM (emptyM M)) defFn1_singM
  set Consts := imageM (omegaM M) hconstOp_def
  have hconstOp_fn : ∀ k : M, k ∈ₘ omegaM M →
      IsFuncM (constOp k) (funsM (emptyM M) U) U ∧ (constOp k ⬝ₘ emptyM M) = k := by
    intro k hk
    have hkU : k ∈ₘ U := hκU k (hκ_inf.2 k hk)
    have hfuns0 : funsM (emptyM M) U = singM (emptyM M) := by
      apply extM; intro f
      rw [mem_funsM, mem_singM]
      constructor
      · intro hf; apply eq_emptyM_iff.mpr; intro p hp
        rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, _, _, _⟩
        exact notMem_emptyM a ha
      · rintro rfl; exact ⟨fun _ h => (notMem_emptyM _ h).elim, fun a ha => (notMem_emptyM a ha).elim⟩
    have hfn : IsFuncM (constOp k) (funsM (emptyM M) U) U := by
      rw [hfuns0]
      refine ⟨fun p hp => (mem_singM.mp hp) ▸ opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hkU⟩,
        fun a ha => ?_⟩
      rw [mem_singM.mp ha]
      exact ⟨k, hkU, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩
    exact ⟨hfn, appM_eq_of_mem hfn (mem_singM.mpr rfl)⟩
  have hConsts_le : CardLeM Consts (omegaM M) :=
    cardLeM_of_surj (isFuncM_mkFuncM hconstOp_def fun k hk => (mem_imageM hconstOp_def).mpr ⟨k, hk, rfl⟩)
      fun f hf => by
        rcases (mem_imageM hconstOp_def).mp hf with ⟨k, hk, rfl⟩
        exact ⟨k, hk, appM_mkFuncM hconstOp_def (fun k' hk' => (mem_imageM hconstOp_def).mpr ⟨k', hk', rfl⟩) hk⟩
  -- 1b. Choose a bijection `π_δ : cardM δ ≃ₘ δ` for every `δ ∈ₘ κ`.
  have hbij2 : Def2 M (fun δ f => IsBijM f (cardM δ) δ) := by
    have hbij3 : Def3 M (fun f α S => IsBijM f α S) := by
      have hinj : Def3 M (fun f α _ => ∀ a b : M, a ∈ₘ α → b ∈ₘ α → (f ⬝ₘ a) = (f ⬝ₘ b) → a = b) := by
        have h5 : Definable M (fun ys : Fin 5 → M =>
            (ys 3 ∈ₘ ys 1 ∧ ys 4 ∈ₘ ys 1 ∧ (ys 0 ⬝ₘ ys 3) = (ys 0 ⬝ₘ ys 4)) → ys 3 = ys 4) := by
          have hfeq : Definable M (fun ys : Fin 5 → M => (ys 0 ⬝ₘ ys 3) = (ys 0 ⬝ₘ ys 4)) := by
            have h6 : Definable M (fun zs : Fin 6 → M => (zs 0 ⬝ₘ zs 3) = zs 5 ∧ (zs 0 ⬝ₘ zs 4) = zs 5) :=
              (Definable.iff_of_equiv (fun zs => by simp)
                (Definable.reindex (g := (![0, 3, 5] : Fin 3 → Fin 6)) defFn2_appM)).and
              (Definable.iff_of_equiv (fun zs => by simp)
                (Definable.reindex (g := (![0, 4, 5] : Fin 3 → Fin 6)) defFn2_appM))
            exact (Definable.ex h6).iff_of_equiv fun ys => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨ys 0 ⬝ₘ ys 4, h, rfl⟩⟩
          exact ((Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 5)) Def2.mem)).and
            ((Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)).and hfeq)).imp
            (Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) Def2.eq))
        have h4' : Definable M (fun xs : Fin 4 → M =>
            ∀ b, xs 3 ∈ₘ xs 1 → b ∈ₘ xs 1 → (xs 0 ⬝ₘ xs 3) = (xs 0 ⬝ₘ b) → xs 3 = b) :=
          (Definable.all h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun h b h1 h2 h3 => h b ⟨h1, h2, h3⟩, fun h b ⟨h1, h2, h3⟩ => h b h1 h2 h3⟩
        exact (Definable.all h4').iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have hsurj : Def3 M (fun f α S => ∀ y : M, y ∈ₘ S → ∃ a : M, a ∈ₘ α ∧ (f ⬝ₘ a) = y) := by
        have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 1 ∧ (ys 0 ⬝ₘ ys 4) = ys 3) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![0, 4, 3] : Fin 3 → Fin 5)) defFn2_appM))
        have h4_ex : Definable M (fun xs : Fin 4 → M => ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = xs 3) :=
          (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have h4' : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 → ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).imp h4_ex
        exact (Definable.all h4').iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact ((def3_isFuncM.and hinj).and hsurj).iff_of_equiv fun f α S =>
        ⟨fun ⟨⟨hf, hi⟩, hs⟩ => ⟨⟨hf, fun a₁ h₁ a₂ h₂ => hi a₁ a₂ h₁ h₂⟩, hs⟩,
         fun ⟨⟨hf, hi⟩, hs⟩ => ⟨⟨hf, fun a₁ a₂ h₁ h₂ => hi a₁ h₁ a₂ h₂⟩, hs⟩⟩
    have h3 : Def3 M (fun δ f c => cardM δ = c ∧ IsBijM f c δ) :=
      (Def3.of_def2_02 defFn1_cardM).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) hbij3))
    exact (Def2.ex_of_def3 h3).iff_of_equiv fun δ f =>
      ⟨fun ⟨c, hc, hb⟩ => hc ▸ hb, fun h => ⟨cardM δ, rfl, h⟩⟩
  let bijSet : M → M := fun δ => sepM (funsM (cardM δ) δ) (Def1.of_def2_left δ hbij2)
  have hbijSet_mem : ∀ δ f : M, f ∈ₘ bijSet δ ↔ IsBijM f (cardM δ) δ := fun δ f => by
    simp only [bijSet, mem_sepM, mem_funsM]
    exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩
  have hbijSet_def : DefFn1 M bijSet := by
    have h3 : Def3 M (fun δ W f => f ∈ₘ W ↔ IsBijM f (cardM δ) δ) :=
      (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 hbij2)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun δ W =>
      ⟨fun h => extM fun f => (hbijSet_mem δ f).trans (h f).symm,
       fun h f => by rw [← h]; exact hbijSet_mem δ f⟩
  set BijFam := imageM κ hbijSet_def
  have hBijFam_ne : ∀ W : M, W ∈ₘ BijFam → ∃ f : M, f ∈ₘ W := by
    intro W hW
    rcases (mem_imageM hbijSet_def).mp hW with ⟨δ, _, rfl⟩
    obtain ⟨f, hf⟩ := cardM_cardEq δ
    exact ⟨f, (hbijSet_mem δ f).mpr hf⟩
  obtain ⟨chB, _, hchB_mem⟩ := choiceM hBijFam_ne
  let piδ : M → M := fun δ => chB ⬝ₘ bijSet δ
  have hpiδ_def : DefFn1 M piδ := DefFn1.comp hbijSet_def (DefFn2.fix_left defFn2_appM chB)
  have hpiδ_bij : ∀ δ : M, δ ∈ₘ κ → IsBijM (piδ δ) (cardM δ) δ := fun δ hδ =>
    (hbijSet_mem δ _).mp (hchB_mem _ ((mem_imageM hbijSet_def).mpr ⟨δ, hδ, rfl⟩))
  -- 1c. Build the two binary operations `op1, op2 : funsM (natToM M 2) U → U`.
  let op1Fn : M → M := fun t =>
    if (t ⬝ₘ emptyM M) ∈ₘ κ ∧ (t ⬝ₘ natToM M 1) ∈ₘ cardM (t ⬝ₘ emptyM M) then
      piδ (t ⬝ₘ emptyM M) ⬝ₘ (t ⬝ₘ natToM M 1)
    else emptyM M
  let op2Fn : M → M := fun t =>
    if (t ⬝ₘ emptyM M) ∈ₘ κ ∧ (t ⬝ₘ natToM M 1) ∈ₘ (t ⬝ₘ emptyM M) then
      invFuncM (piδ (t ⬝ₘ emptyM M)) (t ⬝ₘ emptyM M) ⬝ₘ (t ⬝ₘ natToM M 1)
    else emptyM M
  have ht0_def : DefFn1 M (fun t => t ⬝ₘ emptyM M) := DefFn2.fix_right defFn2_appM (emptyM M)
  have ht1_def : DefFn1 M (fun t => t ⬝ₘ natToM M 1) := DefFn2.fix_right defFn2_appM (natToM M 1)
  have hop1_def : DefFn1 M op1Fn := by
    have hcond : Def1 M (fun t => (t ⬝ₘ emptyM M) ∈ₘ κ ∧ (t ⬝ₘ natToM M 1) ∈ₘ cardM (t ⬝ₘ emptyM M)) := by
      have h3 : Def3 M (fun t c v => cardM (t ⬝ₘ emptyM M) = c ∧ (t ⬝ₘ natToM M 1) = v ∧ v ∈ₘ c) :=
        (Def3.of_def2_01 (DefFn1.comp ht0_def defFn1_cardM)).and
        ((Def3.of_def2_02 ht1_def).and (Def3.of_def2_12 Def2.mem.swap))
      exact (Def1.comp_fn ht0_def (Def1.mem_const κ)).and
        ((Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun t =>
          ⟨fun ⟨c, v, hc, hv, hvc⟩ => by rw [← hc, ← hv] at hvc; exact hvc,
           fun h => ⟨cardM (t ⬝ₘ emptyM M), t ⬝ₘ natToM M 1, rfl, rfl, h⟩⟩)
    have hval : DefFn1 M (fun t => piδ (t ⬝ₘ emptyM M) ⬝ₘ (t ⬝ₘ natToM M 1)) :=
      DefFn1.comp2 (DefFn1.comp ht0_def hpiδ_def) ht1_def defFn2_appM
    refine (((Def2.of_def1_left hcond).and hval).or
      ((Def2.of_def1_left hcond.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun t y => ?_
    dsimp only [op1Fn]
    by_cases h : (t ⬝ₘ emptyM M) ∈ₘ κ ∧ (t ⬝ₘ natToM M 1) ∈ₘ cardM (t ⬝ₘ emptyM M) <;> simp [h, eq_comm]
  have hop2_def : DefFn1 M op2Fn := by
    have hcond : Def1 M (fun t => (t ⬝ₘ emptyM M) ∈ₘ κ ∧ (t ⬝ₘ natToM M 1) ∈ₘ (t ⬝ₘ emptyM M)) := by
      have h3 : Def3 M (fun t d v => (t ⬝ₘ emptyM M) = d ∧ (t ⬝ₘ natToM M 1) = v ∧ v ∈ₘ d) :=
        (Def3.of_def2_01 ht0_def).and ((Def3.of_def2_02 ht1_def).and (Def3.of_def2_12 Def2.mem.swap))
      exact (Def1.comp_fn ht0_def (Def1.mem_const κ)).and
        ((Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun t =>
          ⟨fun ⟨d, v, hd, hv, hvd⟩ => by rw [← hd, ← hv] at hvd; exact hvd,
           fun h => ⟨t ⬝ₘ emptyM M, t ⬝ₘ natToM M 1, rfl, rfl, h⟩⟩)
    -- `invFuncM (piδ d) d ⬝ₘ v = y` (when `d ∈ₘ κ ∧ v ∈ₘ d`) is equivalent to `y ∈ₘ cardM d ∧ (piδ d ⬝ₘ y) = v`!
    have hval_cond : Def2 M (fun t y =>
        ((t ⬝ₘ emptyM M) ∈ₘ κ ∧ (t ⬝ₘ natToM M 1) ∈ₘ (t ⬝ₘ emptyM M)) ∧
        y ∈ₘ cardM (t ⬝ₘ emptyM M) ∧ (piδ (t ⬝ₘ emptyM M) ⬝ₘ y) = (t ⬝ₘ natToM M 1)) := by
      have hmemc : Def2 M (fun t y => y ∈ₘ cardM (t ⬝ₘ emptyM M)) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn1.comp ht0_def defFn1_cardM)).and
          (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun t y =>
          ⟨fun ⟨c, hc, hyc⟩ => by dsimp only at hc; rwa [hc], fun h => ⟨cardM (t ⬝ₘ emptyM M), rfl, h⟩⟩
      have heqv : Def2 M (fun t y => (piδ (t ⬝ₘ emptyM M) ⬝ₘ y) = (t ⬝ₘ natToM M 1)) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            piδ (xs 0 ⬝ₘ emptyM M) = xs 2 ∧ (xs 0 ⬝ₘ natToM M 1) = xs 3 ∧ (xs 2 ⬝ₘ xs 1) = xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) (DefFn1.comp ht0_def hpiδ_def))).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) ht1_def)).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 1, 3] : Fin 3 → Fin 4)) defFn2_appM)))
        have h3 : Def3 M (fun t y p => ∃ v, piδ (t ⬝ₘ emptyM M) = p ∧ (t ⬝ₘ natToM M 1) = v ∧ (p ⬝ₘ y) = v) :=
          (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun t y =>
          ⟨fun ⟨p, v, hp, hv, ha⟩ => by rw [← hp, ← hv] at ha; exact ha,
           fun h => ⟨piδ (t ⬝ₘ emptyM M), t ⬝ₘ natToM M 1, rfl, rfl, h⟩⟩
      exact (Def2.of_def1_left hcond).and (hmemc.and heqv)
    refine (hval_cond.or ((Def2.of_def1_left hcond.not).and
      (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun t y => ?_
    dsimp only [op2Fn]
    by_cases h : (t ⬝ₘ emptyM M) ∈ₘ κ ∧ (t ⬝ₘ natToM M 1) ∈ₘ (t ⬝ₘ emptyM M)
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      have hbij := hpiδ_bij (t ⬝ₘ emptyM M) h.1
      have hinv := isBijM_invFuncM hbij
      constructor
      · rintro (⟨_, hyc, hpiy⟩ | ⟨hnot, _⟩)
        · rw [← hpiy, appM_invFuncM_left hbij hyc]
        · exact (hnot trivial).elim
      · rintro rfl
        exact Or.inl ⟨trivial, appM_mem hinv.1.1 h.2, appM_invFuncM_right hbij h.2⟩
    · simp only [h, ↓reduceIte]
      constructor
      · rintro (⟨h', _⟩ | ⟨_, hy0⟩)
        · exact h'.elim
        · exact hy0.symm
      · rintro rfl; exact Or.inr ⟨not_false, rfl⟩
  have hop1_mem : ∀ t : M, t ∈ₘ funsM (natToM M 2) U → op1Fn t ∈ₘ U := by
    intro t _
    dsimp only [op1Fn]
    split_ifs with h
    · exact hκU _ (hκ_inf.1.1.1 _ h.1 _ (appM_mem (hpiδ_bij _ h.1).1.1 h.2))
    · exact h0U
  have hop2_mem : ∀ t : M, t ∈ₘ funsM (natToM M 2) U → op2Fn t ∈ₘ U := by
    intro t _
    dsimp only [op2Fn]
    split_ifs with h
    · have hbij := hpiδ_bij _ h.1
      have hinv := isBijM_invFuncM hbij
      exact hκU _ (hκ_inf.1.1.1 _ h.1 _
        (cardM_sub_ord (isOrdinalM_mem hκ_inf.1.1 h.1) _ (appM_mem hinv.1.1 h.2)))
    · exact h0U
  set op1 := mkFuncM (funsM (natToM M 2) U) hop1_def
  set op2 := mkFuncM (funsM (natToM M 2) U) hop2_def
  have hop1_fn : IsFuncM op1 (funsM (natToM M 2) U) U := isFuncM_mkFuncM hop1_def hop1_mem
  have hop2_fn : IsFuncM op2 (funsM (natToM M 2) U) U := isFuncM_mkFuncM hop2_def hop2_mem
  set Ops' := (Ops ∪ₘ Consts) ∪ₘ pairM op1 op2
  have hOps_sub : Ops ⊆ₘ Ops' := fun f hf => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hf)))
  have hOps' : IsAlgOpsM U Ops' := by
    intro f hf
    rcases mem_unionM.mp hf with h1 | h2
    · rcases mem_unionM.mp h1 with hfO | hfC
      · exact hOps f hfO
      · rcases (mem_imageM hconstOp_def).mp hfC with ⟨k, hk, rfl⟩
        exact ⟨emptyM M, mem_omegaM_zero, (hconstOp_fn k hk).1⟩
    · rcases mem_pairM.mp h2 with rfl | rfl
      · exact ⟨natToM M 2, mem_omegaM_succ (mem_omegaM_succ mem_omegaM_zero), hop1_fn⟩
      · exact ⟨natToM M 2, mem_omegaM_succ (mem_omegaM_succ mem_omegaM_zero), hop2_fn⟩
  have hOps'_cnt : CardLeM Ops' (omegaM M) := by
    have hpair_le : CardLeM (pairM op1 op2) (omegaM M) := by
      have hfin : IsFiniteM (pairM op1 op2) := by
        have heq : pairM op1 op2 = insertM op1 (insertM op2 (emptyM M)) := extM fun z => by
          simp only [mem_pairM, mem_insertM]
          exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h')),
                 fun h => h.elim Or.inl (fun h' => h'.elim Or.inr (fun h0 => (notMem_emptyM _ h0).elim))⟩
        rw [heq]; exact isFiniteM_insert (isFiniteM_insert isFiniteM_empty)
      obtain ⟨k, hk, hbij⟩ := hfin
      exact cardLeM_trans (cardLeM_of_cardEqM hbij) (cardLeM_of_subM (omegaM_isOrdinal.1 k hk))
    exact cardLeM_union hω_inf (cardLeM_union hω_inf hOps_cnt hConsts_le) hpair_le
  -- Closure lemmas for `hullM U Ops' A` under `k ∈ₘ ωₘ`, `op1`, `op2`:
  have hconst_in_hull : ∀ A k : M, k ∈ₘ omegaM M → k ∈ₘ hullM U Ops' A := by
    intro A k hk
    have hf_in : constOp k ∈ₘ Ops' :=
      mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr ((mem_imageM hconstOp_def).mpr ⟨k, hk, rfl⟩))))
    have ht0 : IsFuncM (emptyM M) (emptyM M) (hullM U Ops' A) :=
      ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩
    have ht0_dom : emptyM M ∈ₘ domM (constOp k) := by
      rw [domM_eq_of_isFuncM (hconstOp_fn k hk).1, mem_funsM]
      exact ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩
    have hcl := hullM_closed hOps' hf_in mem_omegaM_zero ht0 ht0_dom
    rwa [(hconstOp_fn k hk).2] at hcl
  have hop1_in_hull : ∀ A δ ξ : M, δ ∈ₘ κ → ξ ∈ₘ cardM δ →
      δ ∈ₘ hullM U Ops' A → ξ ∈ₘ hullM U Ops' A → (piδ δ ⬝ₘ ξ) ∈ₘ hullM U Ops' A := by
    intro A δ ξ hδ hξ hδH hξH
    have hf_in : op1 ∈ₘ Ops' := mem_unionM.mpr (Or.inr (mem_pairM.mpr (Or.inl rfl)))
    have htH : IsFuncM (mkPairTupleM δ ξ) (natToM M 2) (hullM U Ops' A) :=
      isFuncM_mkPairTupleM hδH hξH
    have htU : mkPairTupleM δ ξ ∈ₘ funsM (natToM M 2) U :=
      mem_funsM.mpr (isFuncM_mkPairTupleM (hullM_sub_U _ hδH) (hullM_sub_U _ hξH))
    have htdom : mkPairTupleM δ ξ ∈ₘ domM op1 := by rw [domM_eq_of_isFuncM hop1_fn]; exact htU
    have hcl := hullM_closed hOps' hf_in (mem_omegaM_succ (mem_omegaM_succ mem_omegaM_zero)) htH htdom
    rw [appM_mkFuncM hop1_def hop1_mem htU] at hcl
    dsimp only [op1Fn] at hcl
    rw [appM_mkPairTupleM_zero (hullM_sub_U _ hδH) (hullM_sub_U _ hξH),
        appM_mkPairTupleM_one (hullM_sub_U _ hδH) (hullM_sub_U _ hξH)] at hcl
    simpa only [hδ, hξ, and_self, ↓reduceIte] using hcl
  have hop2_in_hull : ∀ A δ η : M, δ ∈ₘ κ → η ∈ₘ δ →
      δ ∈ₘ hullM U Ops' A → η ∈ₘ hullM U Ops' A →
      (invFuncM (piδ δ) δ ⬝ₘ η) ∈ₘ hullM U Ops' A := by
    intro A δ η hδ hη hδH hηH
    have hf_in : op2 ∈ₘ Ops' := mem_unionM.mpr (Or.inr (mem_pairM.mpr (Or.inr rfl)))
    have htH : IsFuncM (mkPairTupleM δ η) (natToM M 2) (hullM U Ops' A) :=
      isFuncM_mkPairTupleM hδH hηH
    have htU : mkPairTupleM δ η ∈ₘ funsM (natToM M 2) U :=
      mem_funsM.mpr (isFuncM_mkPairTupleM (hullM_sub_U _ hδH) (hullM_sub_U _ hηH))
    have htdom : mkPairTupleM δ η ∈ₘ domM op2 := by rw [domM_eq_of_isFuncM hop2_fn]; exact htU
    have hcl := hullM_closed hOps' hf_in (mem_omegaM_succ (mem_omegaM_succ mem_omegaM_zero)) htH htdom
    rw [appM_mkFuncM hop2_def hop2_mem htU] at hcl
    dsimp only [op2Fn] at hcl
    rw [appM_mkPairTupleM_zero (hullM_sub_U _ hδH) (hullM_sub_U _ hηH),
        appM_mkPairTupleM_one (hullM_sub_U _ hδH) (hullM_sub_U _ hηH)] at hcl
    simpa only [hδ, hη, and_self, ↓reduceIte] using hcl
  -- Step 2: Obtain an infinite `(U, Ops')`-free subset `V₀ ⊆ₘ κ` via `hFr`.
  obtain ⟨V₀, hV₀κ, hV₀ω, hV₀free⟩ := hFr U Ops' hκU hOps' hOps'_cnt
  have hV₀_inf : IsInfiniteM V₀ := isInfiniteM_iff_omegaM_le.mpr hV₀ω
  -- Step 3: Set up `Admissible` and minimal deterministic recursion via `well_order_exists`!
  -- State `s = opairM P V` with `P ⊆ₘ U`, `V ⊆ₘ κ` infinite, `IsRelFreeM U Ops' P V`.
  let Adm : M → M → M → M → Prop := fun s x F W =>
    F ∈ₘ finSubM (hullM U Ops' (fstM s ∪ₘ sndM s)) ∧
    W ⊆ₘ κ ∧ W ⊆ₘ hullM U Ops' (fstM s ∪ₘ sndM s) ∧ IsInfiniteM W ∧
    x ∈ₘ W ∧ IsRelFreeM U Ops' (fstM s ∪ₘ F) W
  -- Fix a bijection `wo : β ≃ₘ (powersetM U ×ₘ powersetM κ)` to pick canonical `(F, W)` witnesses!
  obtain ⟨β, hβ_ord, wo, hwo_bij⟩ := well_order_exists (powersetM U ×ₘ powersetM κ)
  have hAdm_def : Definable M (fun xs : Fin 4 → M => Adm (xs 0) (xs 1) (xs 2) (xs 3)) := by
    have hH_fn : DefFn1 M (fun s => hullM U Ops' (fstM s ∪ₘ sndM s)) :=
      DefFn1.comp (DefFn1.comp2 defFn1_fstM defFn1_sndM defFn2_unionM) (defFn1_hullM hOps')
    have hF_fin : Def2 M (fun s F => F ∈ₘ finSubM (hullM U Ops' (fstM s ∪ₘ sndM s))) := by
      have h3 : Def3 M (fun s F H => hullM U Ops' (fstM s ∪ₘ sndM s) = H ∧ F ⊆ₘ H ∧ IsFiniteM F) :=
        (Def3.of_def2_02 hH_fn).and ((Def3.of_def2_12 def2_subM).and (Def3.of_def1_1 def1_isFiniteM))
      exact (Def2.ex_of_def3 h3).iff_of_equiv fun s F =>
        ⟨fun ⟨H, hH, hsub, hfin⟩ => by rw [← hH] at hsub; exact mem_finSubM.mpr ⟨hsub, hfin⟩,
         fun h => ⟨hullM U Ops' (fstM s ∪ₘ sndM s), rfl, (mem_finSubM.mp h).1, (mem_finSubM.mp h).2⟩⟩
    have hW_subH : Def2 M (fun s W => W ⊆ₘ hullM U Ops' (fstM s ∪ₘ sndM s)) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 hH_fn).and (Def3.of_def2_12 def2_subM))).iff_of_equiv fun s W =>
        ⟨fun ⟨H, hH, hsub⟩ => by dsimp only at hH; rwa [hH], fun h => ⟨hullM U Ops' (fstM s ∪ₘ sndM s), rfl, h⟩⟩
    have hRelF : Def3 M (fun s F W => IsRelFreeM U Ops' (fstM s ∪ₘ F) W) := by
      have h4 : Definable M (fun ys : Fin 4 → M =>
          (fstM (ys 0) ∪ₘ ys 1) = ys 3 ∧ IsRelFreeM U Ops' (ys 3) (ys 2)) := by
        have hu : DefFn2 M (fun s F => fstM s ∪ₘ F) := by
          have h4u : Definable M (fun zs : Fin 4 → M => fstM (zs 0) = zs 3 ∧ (zs 3 ∪ₘ zs 1) = zs 2) :=
            (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_fstM)).and
            (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![3, 1, 2] : Fin 3 → Fin 4)) defFn2_unionM))
          exact (Definable.ex h4u).iff_of_equiv fun zs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, ha, hu'⟩ => ha ▸ hu', fun h => ⟨fstM (zs 0), rfl, h⟩⟩
        exact (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) hu)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (def2_isRelFreeM hOps')))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨Q, hQ, hr⟩ => hQ ▸ hr, fun h => ⟨fstM (xs 0) ∪ₘ xs 1, rfl, h⟩⟩
    exact (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hF_fin)).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.of_def2_right κ def2_subM))).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hW_subH)).and
      ((Definable.iff_of_equiv (fun xs => by simp [IsInfiniteM])
        (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) def1_isFiniteM.not)).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) Def2.mem)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) hRelF))))))
  have hExFW : Def2 M (fun s x => ∃ F W : M, Adm s x F W) := by
    have h3 : Def3 M (fun s x F => ∃ W : M, Adm s x F W) :=
      (Definable.ex hAdm_def).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact Def2.ex_of_def3 h3
  let minX : M → M := ordMinM (fun s x => ∃ F W : M, Adm s x F W) hExFW
  have hminX_def : DefFn1 M minX := defFn1_ordMinM hExFW
  -- Given `s`, pick the least `γ ∈ₘ β` such that `wo ⬝ₘ γ = opairM F W` satisfies `Adm s (minX s) F W`.
  have hWitOrd : Def2 M (fun s γ => γ ∈ₘ β ∧ Adm s (minX s) (fstM (wo ⬝ₘ γ)) (sndM (wo ⬝ₘ γ))) := by
    have h5 : Definable M (fun ys : Fin 5 → M =>
        minX (ys 0) = ys 2 ∧ fstM (wo ⬝ₘ ys 1) = ys 3 ∧ sndM (wo ⬝ₘ ys 1) = ys 4 ∧
        Adm (ys 0) (ys 2) (ys 3) (ys 4)) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5)) hminX_def)).and
      ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 5))
          (DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_fstM))).and
      ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5))
          (DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_sndM))).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![0, 2, 3, 4] : Fin 4 → Fin 5)) hAdm_def))))
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ∃ W, minX (xs 0) = xs 2 ∧ fstM (wo ⬝ₘ xs 1) = xs 3 ∧ sndM (wo ⬝ₘ xs 1) = W ∧
        Adm (xs 0) (xs 2) (xs 3) W) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h3 : Def3 M (fun s γ x =>
        ∃ F W, minX s = x ∧ fstM (wo ⬝ₘ γ) = F ∧ sndM (wo ⬝ₘ γ) = W ∧ Adm s x F W) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h2 : Def2 M (fun s γ => Adm s (minX s) (fstM (wo ⬝ₘ γ)) (sndM (wo ⬝ₘ γ))) :=
      (Def2.ex_of_def3 h3).iff_of_equiv fun s γ =>
        ⟨fun ⟨x, F, W, hx, hF, hW, hA⟩ => by rw [← hx, ← hF, ← hW] at hA; exact hA,
         fun h => ⟨minX s, fstM (wo ⬝ₘ γ), sndM (wo ⬝ₘ γ), rfl, rfl, rfl, h⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const β)).and h2
  let minIdx : M → M := ordMinM _ hWitOrd
  have hminIdx_def : DefFn1 M minIdx := defFn1_ordMinM hWitOrd
  let pickF : M → M := fun s => fstM (wo ⬝ₘ minIdx s)
  let pickW : M → M := fun s => sndM (wo ⬝ₘ minIdx s)
  have hpickF_def : DefFn1 M pickF :=
    DefFn1.comp (DefFn1.comp hminIdx_def (DefFn2.fix_left defFn2_appM wo)) defFn1_fstM
  have hpickW_def : DefFn1 M pickW :=
    DefFn1.comp (DefFn1.comp hminIdx_def (DefFn2.fix_left defFn2_appM wo)) defFn1_sndM
  let stepS : M → M := fun s => opairM (fstM s ∪ₘ pickF s) (pickW s \ₘ singM (minX s))
  have hstepS_def : DefFn1 M stepS :=
    DefFn1.comp2 (DefFn1.comp2 defFn1_fstM hpickF_def defFn2_unionM)
      (DefFn1.comp2 hpickW_def (DefFn1.comp hminX_def defFn1_singM) defFn2_sdiffM)
      defFn2_opairM
  -- Step 4: Run `omega_rec` from `s₀ = opairM ∅ₘ V₀`!
  obtain ⟨Sseq, hSseq_fn, hSseq_0, hSseq_succ⟩ := omega_rec (opairM (emptyM M) V₀) hstepS_def
  -- Prove the recursion invariant: for every `i ∈ₘ ωₘ`, `Sseq ⬝ₘ i = opairM P_i V_i` is valid!
  let GoodState : M → Prop := fun s =>
    fstM s ⊆ₘ U ∧ sndM s ⊆ₘ κ ∧ IsInfiniteM (sndM s) ∧ IsRelFreeM U Ops' (fstM s) (sndM s)
  have hGood_def : Def1 M GoodState := by
    have hrel_s : Def1 M (fun s => IsRelFreeM U Ops' (fstM s) (sndM s)) := by
      have h3 : Def3 M (fun s P V => fstM s = P ∧ sndM s = V ∧ IsRelFreeM U Ops' P V) :=
        (Def3.of_def2_01 defFn1_fstM).and ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 (def2_isRelFreeM hOps')))
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun s =>
        ⟨fun ⟨P, V, hP, hV, hr⟩ => by rw [← hP, ← hV] at hr; exact hr,
         fun h => ⟨fstM s, sndM s, rfl, rfl, h⟩⟩
    exact (Def1.comp_fn defFn1_fstM (Def1.of_def2_right U def2_subM)).and
      ((Def1.comp_fn defFn1_sndM (Def1.of_def2_right κ def2_subM)).and
      ((Def1.comp_fn defFn1_sndM def1_isFiniteM.not).and hrel_s))
  -- Core step lemma: from `GoodState s`, we get full minimality + gap + preservation!
  have hstep_good : ∀ s : M, GoodState s →
      Adm s (minX s) (pickF s) (pickW s) ∧
      (∀ y F W : M, y ∈ₘ minX s → ¬ Adm s y F W) ∧
      GoodState (stepS s) ∧
      hullM U Ops' (fstM (stepS s) ∪ₘ sndM (stepS s)) ⊆ₘ hullM U Ops' (fstM s ∪ₘ sndM s) ∧
      (∀ δ : M, minX s ⊆ₘ δ → δ ∈ₘ succCardM (cardM (minX s)) →
        ¬ (δ ∈ₘ hullM U Ops' (fstM (stepS s) ∪ₘ sndM (stepS s)))) := by
    intro s ⟨hPU, hVκ, hVinf, hrel⟩
    -- Nonemptiness of `Adm s`: take `F = ∅ₘ`, `W = sndM s`, and any `v ∈ₘ sndM s`!
    have hVne : ∃ v : M, v ∈ₘ sndM s := by
      by_contra hnone; push Not at hnone
      have h0 : sndM s = emptyM M := eq_emptyM_iff.mpr hnone
      exact hVinf (h0 ▸ isFiniteM_empty)
    obtain ⟨v₀, hv₀⟩ := hVne
    have hAdm_ex : ∃ α : M, IsOrdinalM α ∧ ∃ F W : M, Adm s α F W := by
      refine ⟨v₀, isOrdinalM_mem hκ_inf.1.1 (hVκ v₀ hv₀), emptyM M, sndM s, ?_, hVκ, ?_, hVinf, hv₀, ?_⟩
      · exact mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩
      · intro v hv
        exact subM_hullM v (mem_interM.mpr ⟨mem_unionM.mpr (Or.inr hv), hκU v (hVκ v hv)⟩)
      · intro w hw
        have hunion : (fstM s ∪ₘ emptyM M) = fstM s := extM fun z => by
          rw [mem_unionM]; exact ⟨fun h => h.elim id (fun h0 => (notMem_emptyM _ h0).elim), Or.inl⟩
        rw [hunion]; exact hrel w hw
    have hminX_sp := ordMinM_spec hExFW hAdm_ex
    obtain ⟨F₀, W₀, hAdm₀⟩ := hminX_sp.2.1
    have hF₀U : F₀ ⊆ₘ U := subM_trans (mem_finSubM.mp hAdm₀.1).1 hullM_sub_U
    obtain ⟨γ₀, hγ₀β, hwoγ₀⟩ := hwo_bij.2 (opairM F₀ W₀)
      (opairM_mem_prodM.mpr ⟨mem_powersetM.mpr hF₀U, mem_powersetM.mpr hAdm₀.2.1⟩)
    have hWit_ex : ∃ γ : M, IsOrdinalM γ ∧ γ ∈ₘ β ∧ Adm s (minX s) (fstM (wo ⬝ₘ γ)) (sndM (wo ⬝ₘ γ)) :=
      ⟨γ₀, isOrdinalM_mem hβ_ord hγ₀β, hγ₀β, by rw [hwoγ₀, fstM_opairM, sndM_opairM]; exact hAdm₀⟩
    have hAdm_pick : Adm s (minX s) (pickF s) (pickW s) := (ordMinM_spec hWitOrd hWit_ex).2.1.2
    have hmin_prop : ∀ y F W : M, y ∈ₘ minX s → ¬ Adm s y F W := fun y F W hy hA =>
      hminX_sp.2.2 y hy ⟨F, W, hA⟩
    -- Check `GoodState (stepS s)` and hull nesting!
    have hF_subH : pickF s ⊆ₘ hullM U Ops' (fstM s ∪ₘ sndM s) := (mem_finSubM.mp hAdm_pick.1).1
    have hW_subH : pickW s ⊆ₘ hullM U Ops' (fstM s ∪ₘ sndM s) := hAdm_pick.2.2.1
    have hstep_P : fstM (stepS s) = fstM s ∪ₘ pickF s := fstM_opairM _ _
    have hstep_V : sndM (stepS s) = pickW s \ₘ singM (minX s) := sndM_opairM _ _
    have hnext_inf : IsInfiniteM (pickW s \ₘ singM (minX s)) := by
      intro hfin
      have hsub : pickW s ⊆ₘ insertM (minX s) (pickW s \ₘ singM (minX s)) := by
        intro z hz
        by_cases hzx : z = minX s
        · exact mem_insertM.mpr (Or.inl hzx)
        · exact mem_insertM.mpr (Or.inr (mem_sdiffM.mpr ⟨hz, fun h => hzx (mem_singM.mp h)⟩))
      exact hAdm_pick.2.2.2.1 (isFiniteM_of_subM hsub (isFiniteM_insert hfin))
    have hnext_good : GoodState (stepS s) := by
      dsimp only [GoodState]
      rw [hstep_P, hstep_V]
      refine ⟨fun z hz => (mem_unionM.mp hz).elim (hPU z) (fun hF => hullM_sub_U z (hF_subH z hF)),
        fun z hz => hAdm_pick.2.1 z (mem_sdiffM.mp hz).1, hnext_inf, fun w hw hwH => ?_⟩
      apply hAdm_pick.2.2.2.2.2 w (mem_sdiffM.mp hw).1
      refine hullM_mono ?_ w hwH
      intro z hz
      rcases mem_unionM.mp hz with hP | hW
      · exact mem_unionM.mpr (Or.inl hP)
      · exact mem_unionM.mpr (Or.inr (mem_sdiffM.mpr ⟨(mem_sdiffM.mp (mem_sdiffM.mp hW).1).1, (mem_sdiffM.mp hW).2⟩))
    have hnext_hull_sub : hullM U Ops' (fstM (stepS s) ∪ₘ sndM (stepS s)) ⊆ₘ
        hullM U Ops' (fstM s ∪ₘ sndM s) := by
      rw [hstep_P, hstep_V]
      have hsub : (fstM s ∪ₘ pickF s ∪ₘ (pickW s \ₘ singM (minX s))) ⊆ₘ
          hullM U Ops' (fstM s ∪ₘ sndM s) := by
        intro z hz
        rcases mem_unionM.mp hz with hPF | hW
        · rcases mem_unionM.mp hPF with hP | hF
          · exact subM_hullM z (mem_interM.mpr ⟨mem_unionM.mpr (Or.inl hP), hPU z hP⟩)
          · exact hF_subH z hF
        · exact hW_subH z (mem_sdiffM.mp hW).1
      exact subM_trans (hullM_mono hsub) (by rw [hullM_idemp hOps']; exact subM_refl _)
    -- Gap property: no `δ ∈ [minX s, |minX s|^+)` lies in `hullM U Ops' (fstM (stepS s) ∪ₘ sndM (stepS s))`!
    have hgap : ∀ δ : M, minX s ⊆ₘ δ → δ ∈ₘ succCardM (cardM (minX s)) →
        ¬ (δ ∈ₘ hullM U Ops' (fstM (stepS s) ∪ₘ sndM (stepS s))) := by
      intro δ hxδ hδ_lt hδH
      rw [hstep_P, hstep_V] at hδH
      set x := minX s
      set F := pickF s
      set W := pickW s
      set P' := fstM s ∪ₘ F
      set V' := W \ₘ singM x
      have hxW : x ∈ₘ W := hAdm_pick.2.2.2.2.1
      have hxκ : x ∈ₘ κ := hAdm_pick.2.1 x hxW
      have hx_ord : IsOrdinalM x := isOrdinalM_mem hκ_inf.1.1 hxκ
      have hsuc_spec := succCardM_spec (cardM_isCardinal x)
      have hδ_ord : IsOrdinalM δ := isOrdinalM_mem hsuc_spec.1.1 hδ_lt
      -- First `δ ≠ x` by `IsRelFreeM U Ops' P' W`.
      have hδ_ne_x : δ ≠ x := fun heq => by
        subst heq; exact hAdm_pick.2.2.2.2.2 x hxW hδH
      have hx_lt_δ : x ∈ₘ δ := (ord_sub_iff hx_ord hδ_ord).mp hxδ |>.resolve_right hδ_ne_x.symm
      -- Show `δ ∈ₘ κ` (since `x ∈ₘ ℵ_n` → `|x| ⊆ₘ ℵ_n` → `|x|^+ ⊆ₘ ℵ_{n+1} ∈ₘ κ`).
      have hδκ : δ ∈ₘ κ := by
        rcases mem_alephOmegaM_iff.mp hxκ with ⟨n, hn, hxn⟩
        have hcn : cardM x ⊆ₘ (alephSeqM M ⬝ₘ n) := by
          rw [← cardM_eq_self (alephSeqM_isCardinal hn)]
          exact cardM_le_iff.mpr (cardLeM_of_subM ((alephSeqM_isCardinal hn).1.1 x hxn))
        have hsuc_le : succCardM (cardM x) ⊆ₘ (alephSeqM M ⬝ₘ succOrdM n) := by
          rw [alephSeqM_succ hn]
          rcases ord_trichotomy hsuc_spec.1.1 (succCardM_spec (alephSeqM_isCardinal hn)).1.1 with hlt | heq | hgt
          · exact (succCardM_spec (alephSeqM_isCardinal hn)).1.1.1 _ hlt
          · exact heq ▸ subM_refl _
          · exfalso
            have hle_c : (alephSeqM M ⬝ₘ n) ∈ₘ succCardM (cardM x) :=
              hsuc_spec.1.1.1 _ hgt _ (succCardM_spec (alephSeqM_isCardinal hn)).2.2.1
            have hsub_back : (alephSeqM M ⬝ₘ n) ⊆ₘ cardM x :=
              hsuc_spec.2.2.2 _ hle_c (alephSeqM_isCardinal hn)
            have heq_c : cardM x = (alephSeqM M ⬝ₘ n) := extM fun z => ⟨hcn z, hsub_back z⟩
            exact mem_irreflM _ (heq_c ▸ hgt)
        exact hκ_inf.1.1.1 _ (alephSeqM_mem_alephOmegaM (mem_omegaM_succ hn)) δ (hsuc_le δ hδ_lt)
      -- Show `cardM δ = cardM x`!
      have hcard_eq : cardM δ = cardM x := by
        have h1 : cardM x ⊆ₘ cardM δ := cardM_le_iff.mpr (cardLeM_of_subM hxδ)
        have h2 : cardM δ ⊆ₘ cardM x := by
          have hlt_c : cardM δ ∈ₘ succCardM (cardM x) := by
            rcases (ord_sub_iff (cardM_isCardinal δ).1 hδ_ord).mp (cardM_sub_ord hδ_ord) with hlt | heq
            · exact hsuc_spec.1.1.1 δ hδ_lt _ hlt
            · rw [heq]; exact hδ_lt
          exact hsuc_spec.2.2.2 _ hlt_c (cardM_isCardinal δ)
        exact extM fun z => ⟨h2 z, h1 z⟩
      -- Let `ξ := invFuncM (piδ δ) δ ⬝ₘ x ∈ₘ cardM δ = cardM x ⊆ₘ x`, so `ξ ∈ₘ x`!
      set ξ := invFuncM (piδ δ) δ ⬝ₘ x
      have hξ_card : ξ ∈ₘ cardM δ := appM_mem (isBijM_invFuncM (hpiδ_bij δ hδκ)).1.1 hx_lt_δ
      have hξ_lt_x : ξ ∈ₘ x := cardM_sub_ord hx_ord ξ (hcard_eq ▸ hξ_card)
      have hpi_ξ : (piδ δ ⬝ₘ ξ) = x := appM_invFuncM_right (hpiδ_bij δ hδκ) hx_lt_δ
      -- Extract finite support `F₁ ⊆ₘ V'` of `δ ∈ₘ hullM U Ops' (P' ∪ₘ V')`!
      obtain ⟨B, hBfin, hδB⟩ := hullM_finite_support hOps' hδH
      set F₁ := B ∩ₘ V'
      have hF₁_fin : IsFiniteM F₁ := isFiniteM_of_subM (fun _ h => (mem_interM.mp h).1) (mem_finSubM.mp hBfin).2
      have hB_sub : B ⊆ₘ (P' ∪ₘ F₁) := by
        intro z hz
        have hz1 : z ∈ₘ (P' ∪ₘ V') := (mem_interM.mp ((mem_finSubM.mp hBfin).1 z hz)).1
        rcases mem_unionM.mp hz1 with hP' | hV'
        · exact mem_unionM.mpr (Or.inl hP')
        · exact mem_unionM.mpr (Or.inr (mem_interM.mpr ⟨hz, hV'⟩))
      have hδPF₁ : δ ∈ₘ hullM U Ops' (P' ∪ₘ F₁) := hullM_mono hB_sub δ hδB
      -- Contradict minimality of `x` using `F_new := F ∪ₘ F₁`, `W_new := insertM ξ (V' \ₘ F₁)`!
      set F_new := F ∪ₘ F₁
      set W_new := insertM ξ (V' \ₘ F₁)
      apply hmin_prop ξ F_new W_new hξ_lt_x
      have hF₁_subH : F₁ ⊆ₘ hullM U Ops' (fstM s ∪ₘ sndM s) := fun z hz =>
        hW_subH z (mem_sdiffM.mp (mem_interM.mp hz).2).1
      have hF_new_fin : F_new ∈ₘ finSubM (hullM U Ops' (fstM s ∪ₘ sndM s)) :=
        mem_finSubM.mpr ⟨fun z hz => (mem_unionM.mp hz).elim (hF_subH z) (hF₁_subH z),
          isFiniteM_union (mem_finSubM.mp hAdm_pick.1).2 hF₁_fin⟩
      have hξ_in_H : ξ ∈ₘ hullM U Ops' (fstM s ∪ₘ sndM s) :=
        hop2_in_hull _ δ x hδκ hx_lt_δ
          (hnext_hull_sub δ (by rw [hstep_P, hstep_V]; exact hδH)) (hW_subH x hxW)
      have hW_new_κ : W_new ⊆ₘ κ := fun z hz => by
        rcases mem_insertM.mp hz with rfl | hz'
        · exact hκ_inf.1.1.1 x hxκ ξ hξ_lt_x
        · exact hAdm_pick.2.1 z (mem_sdiffM.mp (mem_sdiffM.mp hz').1).1
      have hW_new_H : W_new ⊆ₘ hullM U Ops' (fstM s ∪ₘ sndM s) := fun z hz => by
        rcases mem_insertM.mp hz with rfl | hz'
        · exact hξ_in_H
        · exact hW_subH z (mem_sdiffM.mp (mem_sdiffM.mp hz').1).1
      have hW_new_inf : IsInfiniteM W_new := by
        intro hfin
        have hV'_sub : V' ⊆ₘ (W_new ∪ₘ F₁) := by
          intro z hz
          by_cases hzF₁ : z ∈ₘ F₁
          · exact mem_unionM.mpr (Or.inr hzF₁)
          · exact mem_unionM.mpr (Or.inl (mem_insertM.mpr (Or.inr (mem_sdiffM.mpr ⟨hz, hzF₁⟩))))
        exact hnext_inf (isFiniteM_of_subM hV'_sub (isFiniteM_union hfin hF₁_fin))
      have hP_new_eq : (fstM s ∪ₘ F_new) = (P' ∪ₘ F₁) := extM fun z => by
        simp only [mem_unionM, F_new, P', or_assoc]
      have hW_new_rel : IsRelFreeM U Ops' (fstM s ∪ₘ F_new) W_new := by
        rw [hP_new_eq]
        intro w hw hwH
        rcases mem_insertM.mp hw with rfl | hw'
        · -- Case `w = ξ`: `P' ∪ₘ F₁ ∪ₘ (W_new \ₘ {ξ}) ⊆ₘ P' ∪ₘ V'`, so `x = op1(δ, ξ) ∈ₘ hull(P' ∪ₘ V')`!
          have hsub : ((P' ∪ₘ F₁) ∪ₘ (W_new \ₘ singM ξ)) ⊆ₘ (P' ∪ₘ V') := by
            intro z hz
            rcases mem_unionM.mp hz with hPF₁ | hW'
            · rcases mem_unionM.mp hPF₁ with hP' | hF₁z
              · exact mem_unionM.mpr (Or.inl hP')
              · exact mem_unionM.mpr (Or.inr (mem_interM.mp hF₁z).2)
            · have hz1 := (mem_sdiffM.mp hW').1
              have hzne : z ≠ ξ := fun heq => (mem_sdiffM.mp hW').2 (mem_singM.mpr heq)
              rcases mem_insertM.mp hz1 with heq | hzV'
              · exact (hzne heq).elim
              · exact mem_unionM.mpr (Or.inr (mem_sdiffM.mp hzV').1)
          have hξ_in : ξ ∈ₘ hullM U Ops' (P' ∪ₘ V') := hullM_mono hsub ξ hwH
          have hx_in : x ∈ₘ hullM U Ops' (P' ∪ₘ V') :=
            hpi_ξ ▸ hop1_in_hull (P' ∪ₘ V') δ ξ hδκ hξ_card hδH hξ_in
          exact hAdm_pick.2.2.2.2.2 x hxW hx_in
        · -- Case `w ∈ₘ V' \ₘ F₁`: every element of `(P' ∪ₘ F₁) ∪ₘ (W_new \ₘ {w})` lies in `hull(P' ∪ₘ (W \ₘ {w}))`!
          have hwV' : w ∈ₘ V' := (mem_sdiffM.mp hw').1
          have hw_not_F₁ : ¬ (w ∈ₘ F₁) := (mem_sdiffM.mp hw').2
          have hwW : w ∈ₘ W := (mem_sdiffM.mp hwV').1
          have hw_ne_x : w ≠ x := fun heq => (mem_sdiffM.mp hwV').2 (mem_singM.mpr heq)
          have hPF₁_sub : (P' ∪ₘ F₁) ⊆ₘ (P' ∪ₘ (W \ₘ singM w)) := by
            intro z hz
            rcases mem_unionM.mp hz with hP' | hF₁z
            · exact mem_unionM.mpr (Or.inl hP')
            · exact mem_unionM.mpr (Or.inr (mem_sdiffM.mpr
                ⟨(mem_sdiffM.mp (mem_interM.mp hF₁z).2).1, fun h => hw_not_F₁ ((mem_singM.mp h) ▸ hF₁z)⟩))
          have hδ_in_w : δ ∈ₘ hullM U Ops' (P' ∪ₘ (W \ₘ singM w)) := hullM_mono hPF₁_sub δ hδPF₁
          have hx_in_w : x ∈ₘ hullM U Ops' (P' ∪ₘ (W \ₘ singM w)) :=
            subM_hullM x (mem_interM.mpr ⟨mem_unionM.mpr (Or.inr (mem_sdiffM.mpr
              ⟨hxW, fun h => hw_ne_x (mem_singM.mp h).symm⟩)), hκU x hxκ⟩)
          have hξ_in_w : ξ ∈ₘ hullM U Ops' (P' ∪ₘ (W \ₘ singM w)) :=
            hop2_in_hull _ δ x hδκ hx_lt_δ hδ_in_w hx_in_w
          have hsub : ((P' ∪ₘ F₁) ∪ₘ (W_new \ₘ singM w)) ⊆ₘ hullM U Ops' (P' ∪ₘ (W \ₘ singM w)) := by
            intro z hz
            rcases mem_unionM.mp hz with hPF₁ | hWn
            · have hzU : z ∈ₘ U := by
                rcases mem_unionM.mp hPF₁ with hP' | hF₁z
                · exact (mem_unionM.mp hP').elim (hPU z) (fun hF => hullM_sub_U z (hF_subH z hF))
                · exact hullM_sub_U z (hF₁_subH z hF₁z)
              exact subM_hullM z (mem_interM.mpr ⟨hPF₁_sub z hPF₁, hzU⟩)
            · have hz1 := (mem_sdiffM.mp hWn).1
              have hzne := (mem_sdiffM.mp hWn).2
              rcases mem_insertM.mp hz1 with rfl | hzV'
              · exact hξ_in_w
              · have hzW : z ∈ₘ W := (mem_sdiffM.mp (mem_sdiffM.mp hzV').1).1
                exact subM_hullM z (mem_interM.mpr
                  ⟨mem_unionM.mpr (Or.inr (mem_sdiffM.mpr ⟨hzW, hzne⟩)), hκU z (hAdm_pick.2.1 z hzW)⟩)
          exact hAdm_pick.2.2.2.2.2 w hwW (hullM_idemp hOps' ▸ hullM_mono hsub w hwH)
      exact ⟨hF_new_fin, hW_new_κ, hW_new_H, hW_new_inf, mem_insertM.mpr (Or.inl rfl), hW_new_rel⟩
    exact ⟨hAdm_pick, hmin_prop, hnext_good, hnext_hull_sub, hgap⟩
  -- Induct on `i ∈ₘ ωₘ` to verify `GoodState (Sseq ⬝ₘ i)` for all `i ∈ₘ ωₘ`!
  have hSseq_good : ∀ i : M, i ∈ₘ omegaM M → GoodState (Sseq ⬝ₘ i) := by
    have hP : Def1 M (fun i => GoodState (Sseq ⬝ₘ i)) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_appM Sseq) hGood_def
    refine omegaM_ind hP ?_ (fun i hi ih => ?_)
    · rw [hSseq_0]; dsimp only [GoodState]; rw [fstM_opairM, sndM_opairM]
      refine ⟨fun _ h => (notMem_emptyM _ h).elim, hV₀κ, hV₀_inf, fun w hw hwH => ?_⟩
      apply hV₀free w hw
      refine hullM_mono ?_ w hwH
      intro z hz; exact (mem_unionM.mp hz).elim (fun h0 => (notMem_emptyM _ h0).elim) id
    · rw [hSseq_succ i hi]
      exact (hstep_good _ ih).2.2.1
  -- Hull monotonicity along `Sseq`: for `i ⊆ₘ j` in `ωₘ`, `hull(S_j) ⊆ₘ hull(S_i)`.
  have hSseq_hull_anti : ∀ i j : M, i ∈ₘ omegaM M → j ∈ₘ omegaM M → i ⊆ₘ j →
      hullM U Ops' (fstM (Sseq ⬝ₘ j) ∪ₘ sndM (Sseq ⬝ₘ j)) ⊆ₘ
      hullM U Ops' (fstM (Sseq ⬝ₘ i) ∪ₘ sndM (Sseq ⬝ₘ i)) := by
    intro i j hi hj
    have hH_fn : DefFn1 M (fun k => hullM U Ops' (fstM (Sseq ⬝ₘ k) ∪ₘ sndM (Sseq ⬝ₘ k))) :=
      DefFn1.comp (f := fun k => fstM (Sseq ⬝ₘ k) ∪ₘ sndM (Sseq ⬝ₘ k))
        (DefFn1.comp (f := fun k => Sseq ⬝ₘ k) (DefFn2.fix_left defFn2_appM Sseq)
          (DefFn1.comp2 defFn1_fstM defFn1_sndM defFn2_unionM))
        (defFn1_hullM hOps')
    have hP : Def1 M (fun k => i ⊆ₘ k →
        hullM U Ops' (fstM (Sseq ⬝ₘ k) ∪ₘ sndM (Sseq ⬝ₘ k)) ⊆ₘ
        hullM U Ops' (fstM (Sseq ⬝ₘ i) ∪ₘ sndM (Sseq ⬝ₘ i))) :=
      (Def1.of_def2_left i def2_subM).imp
        (Def1.comp_fn hH_fn (Def1.of_def2_right (hullM U Ops' (fstM (Sseq ⬝ₘ i) ∪ₘ sndM (Sseq ⬝ₘ i))) def2_subM))
    refine omegaM_ind hP (fun hsub => ?_) (fun k hk ih hsub => ?_) j hj
    · have hi0 : i = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (hsub z hz)
      rw [hi0]; exact subM_refl _
    · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hi)
        (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hsub with hlt | heq
      · have hik : i ⊆ₘ k := by
          rcases mem_succOrdM.mp hlt with rfl | hik
          · exact subM_refl i
          · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 i hik
        rw [hSseq_succ k hk]
        exact subM_trans (hstep_good _ (hSseq_good k hk)).2.2.2.1 (ih hik)
      · rw [heq]; exact subM_refl _
  -- Step 5: Define `x : ωₘ → κ` by `x ⬝ₘ i := minX (Sseq ⬝ₘ i)`!
  let xFn : M → M := fun i => minX (Sseq ⬝ₘ i)
  have hx_def : DefFn1 M xFn := DefFn1.comp (DefFn2.fix_left defFn2_appM Sseq) hminX_def
  have hx_mem : ∀ i : M, i ∈ₘ omegaM M → xFn i ∈ₘ κ := fun i hi => by
    have hst := hstep_good _ (hSseq_good i hi)
    exact hst.1.2.1 _ hst.1.2.2.2.2.1
  set x := mkFuncM (omegaM M) hx_def
  have hx_fn : IsFuncM x (omegaM M) κ := isFuncM_mkFuncM hx_def hx_mem
  have hx_app : ∀ i : M, i ∈ₘ omegaM M → (x ⬝ₘ i) = minX (Sseq ⬝ₘ i) :=
    fun i hi => appM_mkFuncM hx_def hx_mem hi
  -- Helper: `x ⬝ₘ j ∈ₘ hull(S_j)` for all `j ∈ₘ ωₘ`.
  have hx_in_hull : ∀ j : M, j ∈ₘ omegaM M →
      (x ⬝ₘ j) ∈ₘ hullM U Ops' (fstM (Sseq ⬝ₘ j) ∪ₘ sndM (Sseq ⬝ₘ j)) := fun j hj => by
    rw [hx_app j hj]
    have hst := hstep_good _ (hSseq_good j hj)
    exact hst.1.2.2.1 _ hst.1.2.2.2.2.1
  -- Property 1: `ωₘ ⊆ₘ x ⬝ₘ i` for every `i ∈ₘ ωₘ`.
  have h1 : ∀ i : M, i ∈ₘ omegaM M → omegaM M ⊆ₘ (x ⬝ₘ i) := by
    intro i hi
    have hst := hstep_good _ (hSseq_good i hi)
    have hx_ord : IsOrdinalM (x ⬝ₘ i) := isOrdinalM_mem hκ_inf.1.1 (appM_mem hx_fn hi)
    rcases ord_trichotomy omegaM_isOrdinal hx_ord with hlt | heq | hgt
    · exact hx_ord.1 _ hlt
    · exact heq ▸ subM_refl _
    · exfalso
      have hgap := hst.2.2.2.2 (x ⬝ₘ i) (hx_app i hi ▸ subM_refl _)
        (hx_app i hi ▸ (by
          -- `x_i ∈ₘ succCardM (cardM x_i)`! Wait: `x_i ∈ₘ ωₘ` → `cardM x_i = x_i`, `x_i ∈ₘ succCardM x_i`!
          have hcx : cardM (x ⬝ₘ i) = (x ⬝ₘ i) := cardM_eq_self (omegaM_mem_isCardinal hgt)
          rw [hcx]; exact (succCardM_spec (omegaM_mem_isCardinal hgt)).2.2.1))
      exact hgap (hconst_in_hull _ (x ⬝ₘ i) hgt)
  -- Property 2: `succCardM (cardM (x ⬝ₘ i)) ⊆ₘ x ⬝ₘ succOrdM i`!
  have h2 : ∀ i : M, i ∈ₘ omegaM M → succCardM (cardM (x ⬝ₘ i)) ⊆ₘ (x ⬝ₘ succOrdM i) := by
    intro i hi
    have hst_i := hstep_good _ (hSseq_good i hi)
    have hst_si := hstep_good _ (hSseq_good (succOrdM i) (mem_omegaM_succ hi))
    have hxi_ord : IsOrdinalM (x ⬝ₘ i) := isOrdinalM_mem hκ_inf.1.1 (appM_mem hx_fn hi)
    have hxni_ord : IsOrdinalM (x ⬝ₘ succOrdM i) := isOrdinalM_mem hκ_inf.1.1 (appM_mem hx_fn (mem_omegaM_succ hi))
    have hsuc_ord : IsOrdinalM (succCardM (cardM (x ⬝ₘ i))) := (succCardM_spec (cardM_isCardinal _)).1.1
    -- First show `x ⬝ₘ i ⊆ₘ x ⬝ₘ succOrdM i`: if `x_{i+1} ∈ₘ x_i`, then `Adm (S_i) x_{i+1} (F_i ∪ₘ F_{i+1}) W_{i+1}`!
    have hle_next : (x ⬝ₘ i) ⊆ₘ (x ⬝ₘ succOrdM i) := by
      rcases ord_trichotomy hxni_ord hxi_ord with hlt | heq | hgt
      · exfalso
        rw [hx_app i hi] at hlt
        rw [hx_app (succOrdM i) (mem_omegaM_succ hi)] at hlt
        set s := Sseq ⬝ₘ i
        have hs_next : Sseq ⬝ₘ succOrdM i = stepS s := hSseq_succ i hi
        have hAdm_next := hst_si.1
        rw [hs_next] at hAdm_next hlt
        apply hst_i.2.1 (minX (stepS s)) (pickF s ∪ₘ pickF (stepS s)) (pickW (stepS s)) hlt
        refine ⟨mem_finSubM.mpr ⟨fun z hz => (mem_unionM.mp hz).elim
            ((mem_finSubM.mp hst_i.1.1).1 z)
            (fun hz' => hst_i.2.2.2.1 z ((mem_finSubM.mp hAdm_next.1).1 z hz')),
            isFiniteM_union (mem_finSubM.mp hst_i.1.1).2 (mem_finSubM.mp hAdm_next.1).2⟩,
          hAdm_next.2.1, subM_trans hAdm_next.2.2.1 hst_i.2.2.2.1,
          hAdm_next.2.2.2.1, hAdm_next.2.2.2.2.1, ?_⟩
        have hP_eq : (fstM s ∪ₘ (pickF s ∪ₘ pickF (stepS s))) = (fstM (stepS s) ∪ₘ pickF (stepS s)) := by
          apply extM; intro z; simp only [mem_unionM, stepS, fstM_opairM, or_assoc]
        rw [hP_eq]; exact hAdm_next.2.2.2.2.2
      · exact heq ▸ subM_refl _
      · exact hxni_ord.1 _ hgt
    -- Now `x_{i+1} ∈ₘ hull(stepS (S_i))` cannot lie in `[x_i, |x_i|^+)` by `hst_i.2.2.2.2`!
    rcases ord_trichotomy hsuc_ord hxni_ord with hlt | heq | hgt
    · exact hxni_ord.1 _ hlt
    · exact heq ▸ subM_refl _
    · exfalso
      have hin : (x ⬝ₘ succOrdM i) ∈ₘ hullM U Ops' (fstM (stepS (Sseq ⬝ₘ i)) ∪ₘ sndM (stepS (Sseq ⬝ₘ i))) := by
        rw [← hSseq_succ i hi]; exact hx_in_hull (succOrdM i) (mem_omegaM_succ hi)
      exact hst_i.2.2.2.2 (x ⬝ₘ succOrdM i) (hx_app i hi ▸ hle_next) (hx_app i hi ▸ hgt) hin
  -- Helper: `x ⬝ₘ i ∈ₘ x ⬝ₘ succOrdM i` (immediate from `h2` since `x ⬝ₘ i ∈ₘ succCardM (cardM (x ⬝ₘ i))`!).
  have hstep_lt : ∀ i : M, i ∈ₘ omegaM M → (x ⬝ₘ i) ∈ₘ (x ⬝ₘ succOrdM i) := by
    intro i hi
    have hxi_in_suc : (x ⬝ₘ i) ∈ₘ succCardM (cardM (x ⬝ₘ i)) := by
      have hsuc := succCardM_spec (cardM_isCardinal (x ⬝ₘ i))
      rcases ord_trichotomy (isOrdinalM_mem hκ_inf.1.1 (appM_mem hx_fn hi)) hsuc.1.1 with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hce : CardEqM (succCardM (cardM (x ⬝ₘ i))) (cardM (x ⬝ₘ i)) :=
          heq ▸ cardEqM_symm (cardM_cardEq (x ⬝ₘ i))
        exact hsuc.1.2 _ hsuc.2.2.1 (cardEqM_symm hce)
      · exfalso
        exact not_cardLeM_of_ord_lt hsuc.1 hsuc.2.2.1
          (cardLeM_trans (cardLeM_of_subM ((isOrdinalM_mem hκ_inf.1.1 (appM_mem hx_fn hi)).1 _ hgt))
            (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq (x ⬝ₘ i)))))
    exact h2 i hi _ hxi_in_suc
  -- Property 3: `x` is strictly increasing on `ωₘ`.
  have h3 : ∀ i j : M, i ∈ₘ omegaM M → j ∈ₘ omegaM M → i ∈ₘ j → (x ⬝ₘ i) ∈ₘ (x ⬝ₘ j) := by
    intro i j hi hj hij
    have hP : Def1 M (fun k => i ∈ₘ k → (x ⬝ₘ i) ∈ₘ (x ⬝ₘ k)) :=
      (Def1.of_def2_left i Def2.mem).imp
        (Def1.comp_fn (DefFn2.fix_left defFn2_appM x) (Def1.of_def2_left (x ⬝ₘ i) Def2.mem))
    refine omegaM_ind hP (fun h0 => (notMem_emptyM _ h0).elim) (fun k hk ih hlt => ?_) j hj hij
    rcases mem_succOrdM.mp hlt with rfl | hik
    · exact hstep_lt i hi
    · exact (isOrdinalM_mem hκ_inf.1.1 (appM_mem hx_fn (mem_omegaM_succ hk))).1 _
        (hstep_lt k hk) _ (ih hik)
  -- Property 4: Gap property for `hullM U Ops (funcImgM x (omegaM M \ₘ succOrdM i))`!
  have h4 : ∀ i δ : M, i ∈ₘ omegaM M → (x ⬝ₘ i) ⊆ₘ δ → δ ∈ₘ succCardM (cardM (x ⬝ₘ i)) →
      ¬ (δ ∈ₘ hullM U Ops (funcImgM x (omegaM M \ₘ succOrdM i))) := by
    intro i δ hi hxδ hδ_lt hδ_hull
    have hst_i := hstep_good _ (hSseq_good i hi)
    -- Every `x ⬝ₘ j` (`i ∈ₘ j ∈ₘ ωₘ`) lies in `hull(S_{i+1}) = hull(stepS (S_i))`!
    have htail_sub : funcImgM x (omegaM M \ₘ succOrdM i) ⊆ₘ
        hullM U Ops' (fstM (stepS (Sseq ⬝ₘ i)) ∪ₘ sndM (stepS (Sseq ⬝ₘ i))) := by
      intro y hy
      rcases mem_funcImgM.mp hy with ⟨j, hj, rfl⟩
      have hjω : j ∈ₘ omegaM M := (mem_sdiffM.mp hj).1
      have hnot : ¬ (j ∈ₘ succOrdM i) := (mem_sdiffM.mp hj).2
      have hsi_le_j : succOrdM i ⊆ₘ j := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hi))
          (isOrdinalM_mem omegaM_isOrdinal hjω) with hlt | heq | hgt
        · exact (isOrdinalM_mem omegaM_isOrdinal hjω).1 _ hlt
        · exact heq ▸ subM_refl _
        · exfalso
          exact hnot hgt
      rw [← hSseq_succ i hi]
      exact hSseq_hull_anti (succOrdM i) j (mem_omegaM_succ hi) hjω hsi_le_j _ (hx_in_hull j hjω)
    have hδ_in_Ops' : δ ∈ₘ hullM U Ops' (fstM (stepS (Sseq ⬝ₘ i)) ∪ₘ sndM (stepS (Sseq ⬝ₘ i))) :=
      hullM_idemp hOps' ▸ hullM_mono htail_sub δ (hullM_ops_mono hOps_sub hOps' δ hδ_hull)
    exact hst_i.2.2.2.2 δ (hx_app i hi ▸ hxδ) (hx_app i hi ▸ hδ_lt) hδ_in_Ops'
  exact ⟨x, hx_fn, h1, h2, h3, h4⟩

/-! ### 5. Internalized Koepke (1984) Lemma 4.2 (`StarPropertyM → E623M`) -/

/-- Internalized Koepke (1984) partition property `(*)` on `(ℵ_{2i+2})_{i ∈ₘ ωₘ}` inside `M`. -/
def StarPropertyM (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : Prop :=
  ∀ f : M, IsFuncM f (finSubM (alephOmegaM M)) (natToM M 2) →
    ∃ C : M, IsFuncM C (omegaM M) (powersetM (alephOmegaM M)) ∧
      (∀ i : M, i ∈ₘ omegaM M →
        (C ⬝ₘ i) ⊆ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) ∧
        ∀ α : M, α ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) →
          ∃ x : M, x ∈ₘ (C ⬝ₘ i) ∧ α ⊆ₘ x) ∧
      (∀ n idx a b : M, n ∈ₘ omegaM M →
        IsFuncM idx n (omegaM M) →
        (∀ j k : M, j ∈ₘ n → k ∈ₘ n → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) →
        IsFuncM a n (alephOmegaM M) → IsFuncM b n (alephOmegaM M) →
        (∀ k : M, k ∈ₘ n → (a ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k))) →
        (∀ k : M, k ∈ₘ n → (b ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k))) →
        (f ⬝ₘ ranM a) = (f ⬝ₘ ranM b))

lemma alephSeqM_mono {m n : M} (hm : m ∈ₘ omegaM M) (hn : n ∈ₘ omegaM M) (hmn : m ⊆ₘ n) :
    (alephSeqM M ⬝ₘ m) ⊆ₘ (alephSeqM M ⬝ₘ n) := by
  have hP : Def1 M (fun k => m ⊆ₘ k → (alephSeqM M ⬝ₘ m) ⊆ₘ (alephSeqM M ⬝ₘ k)) :=
    (Def1.of_def2_left m def2_subM).imp
      (Def1.comp_fn (DefFn2.fix_left defFn2_appM (alephSeqM M))
        (Def1.of_def2_left (alephSeqM M ⬝ₘ m) def2_subM))
  refine omegaM_ind hP (fun h0 => ?_) (fun k hk ih hsub => ?_) n hn hmn
  · have hm0 : m = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (h0 z hz)
    rw [hm0]; exact subM_refl _
  · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm)
      (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hsub with hlt | heq
    · have hmk : m ⊆ₘ k := by
        rcases mem_succOrdM.mp hlt with rfl | hmk
        · exact subM_refl m
        · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 m hmk
      rw [alephSeqM_succ hk]
      have hks := succCardM_spec (alephSeqM_isCardinal hk)
      exact subM_trans (ih hmk) (hks.1.1.1 _ hks.2.2.1)
    · rw [heq]; exact subM_refl _

lemma alephSeqM_isInfCardinal {n : M} (hn : n ∈ₘ omegaM M) :
    IsInfCardinalM (alephSeqM M ⬝ₘ n) :=
  ⟨alephSeqM_isCardinal hn, by
    have h0sub : emptyM M ⊆ₘ n := fun _ h => (notMem_emptyM _ h).elim
    simpa [alephSeqM_zero] using alephSeqM_mono mem_omegaM_zero hn h0sub⟩

/-- **Internalized Koepke (1984) Lemma 4.2**: `StarPropertyM M → E623M M`. -/
theorem starPropertyM_implies_E623M (hStar : StarPropertyM M) : E623M M := by
  classical
  rw [E623M_iff_E623OnM]
  intro g hg hg_anti
  set κ := alephOmegaM M
  have hκ_inf : IsInfCardinalM κ := alephOmegaM_isInfCardinal
  -- Step 1: Define the 2-coloring `f : finSubM κ → natToM M 2` detecting whether `S` is non-free for `g`.
  have hBad_def : Def1 M (fun S => ∃ B : M, B ∈ₘ finSubM κ ∧ B ⊆ₘ S ∧ (g ⬝ₘ B) ∈ₘ S) := by
    have hgS : Def2 M (fun S B => (g ⬝ₘ B) ∈ₘ S) :=
      (Def2.ex_of_def3 ((Def3.of_def2_12 (DefFn2.fix_left defFn2_appM g)).and
        (Def3.of_def2_02 Def2.mem.swap))).iff_of_equiv fun S B =>
        ⟨fun ⟨v, hv, hvS⟩ => by dsimp only at hv; rwa [hv], fun h => ⟨g ⬝ₘ B, rfl, h⟩⟩
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (finSubM κ))).and
      (def2_subM.swap.and hgS))
  let fFn : M → M := fun S =>
    if ∃ B : M, B ∈ₘ finSubM κ ∧ B ⊆ₘ S ∧ (g ⬝ₘ B) ∈ₘ S then natToM M 1 else emptyM M
  have hf_def : DefFn1 M fFn := by
    refine (((Def2.of_def1_left hBad_def).and (Def2.of_def1_right (Def1.eq_const (natToM M 1)))).or
      ((Def2.of_def1_left hBad_def.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun S y => ?_
    dsimp only [fFn]
    by_cases h : ∃ B : M, B ∈ₘ finSubM κ ∧ B ⊆ₘ S ∧ (g ⬝ₘ B) ∈ₘ S
    · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false, eq_comm]
    · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
  have hf_mem : ∀ S : M, S ∈ₘ finSubM κ → fFn S ∈ₘ natToM M 2 := by
    intro S _
    dsimp only [fFn]
    split_ifs
    · exact mem_succOrdM.mpr (Or.inl rfl)
    · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
  set f := mkFuncM (finSubM κ) hf_def
  have hf_fn : IsFuncM f (finSubM κ) (natToM M 2) := isFuncM_mkFuncM hf_def hf_mem
  have hf_app : ∀ S : M, S ∈ₘ finSubM κ → (f ⬝ₘ S) = fFn S := fun S hS => appM_mkFuncM hf_def hf_mem hS
  -- Step 2: Apply `hStar` to obtain the homogeneous cofinal sequence `C`.
  obtain ⟨C, hC_fn, hC_cof, hC_hom⟩ := hStar f hf_fn
  -- Step 3: Trim each `C ⬝ₘ i` to `C' i := {x ∈ₘ C ⬝ₘ i | ℵ_{2i+1} ⊆ₘ x}`.
  let C' : M → M := fun i =>
    sepM (C ⬝ₘ i) (Def1.of_def2_left (alephSeqM M ⬝ₘ succOrdM (doubleM i)) def2_subM)
  have hC'_sub_C : ∀ i : M, C' i ⊆ₘ (C ⬝ₘ i) := fun _ _ hx => (mem_sepM _).mp hx |>.1
  have hC'_mem : ∀ i x : M, x ∈ₘ C' i ↔ x ∈ₘ (C ⬝ₘ i) ∧ (alephSeqM M ⬝ₘ succOrdM (doubleM i)) ⊆ₘ x :=
    fun _ _ => mem_sepM _
  have hC'_sub_top : ∀ i : M, i ∈ₘ omegaM M →
      C' i ⊆ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) := fun i hi =>
    subM_trans (hC'_sub_C i) (hC_cof i hi).1
  have hC'_sub_κ : ∀ i : M, i ∈ₘ omegaM M → C' i ⊆ₘ κ := fun i hi =>
    subM_trans (hC'_sub_top i hi)
      (hκ_inf.1.1.1 _ (alephSeqM_mem_alephOmegaM (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM hi)))))
  have hC'_cof : ∀ i : M, i ∈ₘ omegaM M →
      ∀ α : M, α ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) →
        ∃ x : M, x ∈ₘ C' i ∧ α ⊆ₘ x := by
    intro i hi α hα
    set m1 := succOrdM (doubleM i)
    have hm1 : m1 ∈ₘ omegaM M := mem_omegaM_succ (doubleM_mem_omegaM hi)
    have hμ1_lt : (alephSeqM M ⬝ₘ m1) ∈ₘ (alephSeqM M ⬝ₘ succOrdM m1) := by
      rw [alephSeqM_succ hm1]; exact (succCardM_spec (alephSeqM_isCardinal hm1)).2.2.1
    have hα_ord : IsOrdinalM α := isOrdinalM_mem (alephSeqM_isCardinal (mem_omegaM_succ hm1)).1 hα
    have hμ1_ord : IsOrdinalM (alephSeqM M ⬝ₘ m1) := (alephSeqM_isCardinal hm1).1
    set β := α ∪ₘ (alephSeqM M ⬝ₘ m1)
    have hβ_lt : β ∈ₘ (alephSeqM M ⬝ₘ succOrdM m1) := by
      dsimp only [β]
      rcases ord_union_eq_max hα_ord hμ1_ord with heq | heq
      · rw [heq]; exact hα
      · rw [heq]; exact hμ1_lt
    obtain ⟨x, hxC, hβx⟩ := (hC_cof i hi).2 β hβ_lt
    refine ⟨x, (hC'_mem i x).mpr ⟨hxC, fun z hz => hβx z (mem_unionM.mpr (Or.inr hz))⟩,
      fun z hz => hβx z (mem_unionM.mpr (Or.inl hz))⟩
  have hC'_card : ∀ i : M, i ∈ₘ omegaM M →
      CardEqM (C' i) (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) := by
    intro i hi
    set m1 := succOrdM (doubleM i)
    have hm1 : m1 ∈ₘ omegaM M := mem_omegaM_succ (doubleM_mem_omegaM hi)
    rw [alephSeqM_succ hm1]
    exact cofinal_succCardM_cardEq (alephSeqM_isInfCardinal hm1)
      (alephSeqM_succ hm1 ▸ hC'_sub_top i hi)
      (fun α hα => hC'_cof i hi α (alephSeqM_succ hm1 ▸ hα))
  have hC'_def : DefFn1 M C' := by
    have h2 : Def2 M (fun i x => x ∈ₘ (C ⬝ₘ i) ∧ (alephSeqM M ⬝ₘ succOrdM (doubleM i)) ⊆ₘ x) := by
      have h1 : Def2 M (fun i x => x ∈ₘ (C ⬝ₘ i)) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM C)).and
          (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun i x =>
          ⟨fun ⟨S, hS, hxS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨C ⬝ₘ i, rfl, h⟩⟩
      have h2' : Def2 M (fun i x => (alephSeqM M ⬝ₘ succOrdM (doubleM i)) ⊆ₘ x) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02
            (DefFn1.comp (DefFn1.comp defFn1_doubleM defFn1_succOrdM)
              (DefFn2.fix_left defFn2_appM (alephSeqM M)))).and
          (Def3.of_def2_12 def2_subM.swap))).iff_of_equiv fun i x =>
          ⟨fun ⟨μ, hμ, hsub⟩ => by dsimp only at hμ; rwa [hμ], fun h => ⟨alephSeqM M ⬝ₘ succOrdM (doubleM i), rfl, h⟩⟩
      exact h1.and h2'
    have h3 : Def3 M (fun i W x => x ∈ₘ W ↔ x ∈ₘ (C ⬝ₘ i) ∧ (alephSeqM M ⬝ₘ succOrdM (doubleM i)) ⊆ₘ x) :=
      (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 h2)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun i W =>
      ⟨fun h => extM fun x => (hC'_mem i x).trans (h x).symm,
       fun h x => by rw [← h]; exact hC'_mem i x⟩
  -- Step 4: Pick the least element `y ⬝ₘ i := min (C' i)` for each `i ∈ₘ ωₘ`, giving an infinite `Y = ranM y`.
  have hR_y : Def2 M (fun i x => x ∈ₘ C' i) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 hC'_def).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun i x =>
      ⟨fun ⟨S, hS, hxS⟩ => hS ▸ hxS, fun h => ⟨C' i, rfl, h⟩⟩
  let yFn : M → M := ordMinM (fun i x => x ∈ₘ C' i) hR_y
  have hy_def : DefFn1 M yFn := defFn1_ordMinM hR_y
  have hy_in_C' : ∀ i : M, i ∈ₘ omegaM M → yFn i ∈ₘ C' i := by
    intro i hi
    have h0_lt : emptyM M ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) :=
      zero_mem_of_ne_empty (alephSeqM_isCardinal (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM hi)))).1
        (fun h0 => notMem_emptyM _ (h0 ▸ (alephSeqM_isInfCardinal (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM hi)))).2 _ mem_omegaM_zero))
    obtain ⟨x, hxC', _⟩ := hC'_cof i hi (emptyM M) h0_lt
    exact (ordMinM_spec hR_y ⟨x, isOrdinalM_mem hκ_inf.1.1 (hC'_sub_κ i hi x hxC'), hxC'⟩).2.1
  set y := mkFuncM (omegaM M) hy_def
  have hy_fn : IsFuncM y (omegaM M) κ := isFuncM_mkFuncM hy_def fun i hi => hC'_sub_κ i hi _ (hy_in_C' i hi)
  have hy_app : ∀ i : M, i ∈ₘ omegaM M → (y ⬝ₘ i) ∈ₘ C' i := fun i hi => by
    rw [appM_mkFuncM hy_def (fun i' hi' => hC'_sub_κ i' hi' _ (hy_in_C' i' hi')) hi]
    exact hy_in_C' i hi
  have hy_mono : ∀ i j : M, i ∈ₘ omegaM M → j ∈ₘ omegaM M → i ∈ₘ j → (y ⬝ₘ i) ∈ₘ (y ⬝ₘ j) := by
    intro i j hi hj hij
    have h1 : (y ⬝ₘ i) ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) :=
      hC'_sub_top i hi _ (hy_app i hi)
    have h2 : (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM i))) ⊆ₘ (alephSeqM M ⬝ₘ succOrdM (doubleM j)) :=
      alephSeqM_mono (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM hi)))
        (mem_omegaM_succ (doubleM_mem_omegaM hj)) (two_succ_le_next hi hj hij)
    have h3 : (alephSeqM M ⬝ₘ succOrdM (doubleM j)) ⊆ₘ (y ⬝ₘ j) := ((hC'_mem j _).mp (hy_app j hj)).2
    exact h3 _ (h2 _ h1)
  have hy_inj : IsInjM y (omegaM M) κ := ⟨hy_fn, fun i hi j hj heq => by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hi) (isOrdinalM_mem omegaM_isOrdinal hj) with hlt | heq' | hgt
    · exact (mem_irreflM _ (heq ▸ hy_mono i j hi hj hlt)).elim
    · exact heq'
    · exact (mem_irreflM _ (heq.symm ▸ hy_mono j i hj hi hgt)).elim⟩
  set Y := ranM y
  have hYκ : Y ⊆ₘ κ := fun w hw => by
    rcases mem_ranM.mp hw with ⟨i, hi⟩
    exact (opairM_mem_prodM.mp (hy_fn.1 _ hi)).2
  have hy_bij : IsBijM y (omegaM M) Y := by
    have hy_ran : IsFuncM y (omegaM M) Y :=
      ⟨fun p hp => by
        rcases mem_prodM.mp (hy_fn.1 p hp) with ⟨i, hi, w, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hp⟩⟩,
       fun i hi => by
        obtain ⟨w, _, hiw, huniq⟩ := hy_fn.2 i hi
        exact ⟨w, mem_ranM.mpr ⟨i, hiw⟩, hiw, huniq⟩⟩
    exact ⟨⟨hy_ran, hy_inj.2⟩, fun w hw => by
      rcases mem_ranM.mp hw with ⟨i, hi⟩
      exact ⟨i, (opairM_mem_prodM.mp (hy_fn.1 _ hi)).1, appM_eq_of_mem hy_ran hi⟩⟩
  have hYinf : IsInfiniteM Y := isInfiniteM_iff_omegaM_le.mpr (cardLeM_of_cardEqM ⟨y, hy_bij⟩)
  -- Step 5: Core downward-avoiding induction on `m ∈ₘ ωₘ` with finite upper tail `T`!
  let AvoidProp : M → Prop := fun m =>
    ∀ idx T : M, IsFuncM idx m (omegaM M) →
      (∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) →
      T ∈ₘ finSubM κ →
      ∃ b : M, IsFuncM b m κ ∧
        (∀ k : M, k ∈ₘ m → (b ⬝ₘ k) ∈ₘ C' (idx ⬝ₘ k)) ∧
        (∀ k D : M, k ∈ₘ m → D ∈ₘ finSubM κ →
          (∀ d : M, d ∈ₘ D →
            (∃ j : M, j ∈ₘ k ∧ d ∈ₘ C' (idx ⬝ₘ j)) ∨
            (∃ j : M, j ∈ₘ m ∧ k ∈ₘ j ∧ d = (b ⬝ₘ j)) ∨
            d ∈ₘ T) →
          (g ⬝ₘ D) ≠ (b ⬝ₘ k))
  have hAvoid_def : Def1 M AvoidProp := by
    -- Every inner predicate is first-order definable!
    have hmono_idx : Def2 M (fun m idx => ∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) := by
      have h4_lt : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 2) ∈ₘ (xs 1 ⬝ₘ xs 3)) := by
        have h6 : Definable M (fun zs : Fin 6 → M =>
            (zs 1 ⬝ₘ zs 2) = zs 4 ∧ (zs 1 ⬝ₘ zs 3) = zs 5 ∧ zs 4 ∈ₘ zs 5) :=
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 6)) defFn2_appM)).and
          ((Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![1, 3, 5] : Fin 3 → Fin 6)) defFn2_appM)).and
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) Def2.mem)))
        have h5 : Definable M (fun ys : Fin 5 → M =>
            ∃ w, (ys 1 ⬝ₘ ys 2) = ys 4 ∧ (ys 1 ⬝ₘ ys 3) = w ∧ ys 4 ∈ₘ w) :=
          (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, w, hv, hw, hvw⟩ => hv.symm ▸ hw.symm ▸ hvw,
                 fun h => ⟨xs 1 ⬝ₘ xs 2, xs 1 ⬝ₘ xs 3, rfl, rfl, h⟩⟩
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 2 ∈ₘ xs 0 ∧ xs 3 ∈ₘ xs 0 ∧ xs 2 ∈ₘ xs 3) → (xs 1 ⬝ₘ xs 2) ∈ₘ (xs 1 ⬝ₘ xs 3)) :=
        ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 0] : Fin 2 → Fin 4)) Def2.mem)).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.mem)))).imp h4_lt
      have h3 : Def3 M (fun m idx j => ∀ k, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) :=
        (Definable.all h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h k h1 h2 h3 => h k ⟨h1, h2, h3⟩, fun h k ⟨h1, h2, h3⟩ => h k h1 h2 h3⟩
      exact Def2.all_of_def3 h3
    have hmemC' : Def3 M (fun idx j d => d ∈ₘ C' (idx ⬝ₘ j)) := by
      have h4 : Definable M (fun xs : Fin 4 → M => C' (xs 0 ⬝ₘ xs 1) = xs 3 ∧ xs 2 ∈ₘ xs 3) := by
        have hfn : DefFn2 M (fun idx j => C' (idx ⬝ₘ j)) := by
          have h4' : Definable M (fun as : Fin 4 → M => (as 0 ⬝ₘ as 1) = as 3 ∧ C' (as 3) = as 2) :=
            (Definable.iff_of_equiv (fun as => by simp)
              (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_appM)).and
            (Definable.iff_of_equiv (fun as => by simp)
              (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) hC'_def))
          exact (Definable.ex h4').iff_of_equiv fun as => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨i, hi, hc⟩ => hi ▸ hc, fun h => ⟨as 0 ⬝ₘ as 1, rfl, h⟩⟩
        exact (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) hfn)).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.mem))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨C' (xs 0 ⬝ₘ xs 1), rfl, h⟩⟩
    -- Build the inner `Fin 4` predicate on `(m, idx, T, b)`!
    have hb_inC' : Definable M (fun xs : Fin 4 → M =>
        ∀ k : M, k ∈ₘ xs 0 → (xs 3 ⬝ₘ k) ∈ₘ C' (xs 1 ⬝ₘ k)) := by
      have h5_concl : Definable M (fun ys : Fin 5 → M => (ys 3 ⬝ₘ ys 4) ∈ₘ C' (ys 1 ⬝ₘ ys 4)) := by
        have h6 : Definable M (fun zs : Fin 6 → M => (zs 3 ⬝ₘ zs 4) = zs 5 ∧ zs 5 ∈ₘ C' (zs 1 ⬝ₘ zs 4)) :=
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![3, 4, 5] : Fin 3 → Fin 6)) defFn2_appM)).and
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![1, 4, 5] : Fin 3 → Fin 6)) hmemC'))
        exact (Definable.ex h6).iff_of_equiv fun ys => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨ys 3 ⬝ₘ ys 4, rfl, h⟩⟩
      have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 0 → (ys 3 ⬝ₘ ys 4) ∈ₘ C' (ys 1 ⬝ₘ ys 4)) :=
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem)).imp h5_concl
      exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hb_avoid : Definable M (fun xs : Fin 4 → M =>
        ∀ k D : M, k ∈ₘ xs 0 → D ∈ₘ finSubM κ →
          (∀ d : M, d ∈ₘ D →
            (∃ j : M, j ∈ₘ k ∧ d ∈ₘ C' (xs 1 ⬝ₘ j)) ∨
            (∃ j : M, j ∈ₘ xs 0 ∧ k ∈ₘ j ∧ d = (xs 3 ⬝ₘ j)) ∨
            d ∈ₘ xs 2) →
          (g ⬝ₘ D) ≠ (xs 3 ⬝ₘ k)) := by
      -- Variables: `0=m, 1=idx, 2=T, 3=b, 4=k, 5=D, 6=d, 7=j`.
      have h7_left : Definable M (fun ws : Fin 7 → M => ∃ j : M, j ∈ₘ ws 4 ∧ ws 6 ∈ₘ C' (ws 1 ⬝ₘ j)) := by
        have h8 : Definable M (fun vs : Fin 8 → M => vs 7 ∈ₘ vs 4 ∧ vs 6 ∈ₘ C' (vs 1 ⬝ₘ vs 7)) :=
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![7, 4] : Fin 2 → Fin 8)) Def2.mem)).and
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![1, 7, 6] : Fin 3 → Fin 8)) hmemC'))
        exact (Definable.ex h8).iff_of_equiv fun ws => by simp only [Fin.snoc]; rfl
      have h7_mid : Definable M (fun ws : Fin 7 → M => ∃ j : M, j ∈ₘ ws 0 ∧ ws 4 ∈ₘ j ∧ ws 6 = (ws 3 ⬝ₘ j)) := by
        have h8 : Definable M (fun vs : Fin 8 → M => vs 7 ∈ₘ vs 0 ∧ vs 4 ∈ₘ vs 7 ∧ (vs 3 ⬝ₘ vs 7) = vs 6) :=
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![7, 0] : Fin 2 → Fin 8)) Def2.mem)).and
          ((Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![4, 7] : Fin 2 → Fin 8)) Def2.mem)).and
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![3, 7, 6] : Fin 3 → Fin 8)) defFn2_appM)))
        exact (Definable.ex h8).iff_of_equiv fun ws => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, h3.symm⟩, fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, h3.symm⟩⟩
      have h7_all_d : Definable M (fun ws : Fin 7 → M =>
          ws 6 ∈ₘ ws 5 →
            (∃ j : M, j ∈ₘ ws 4 ∧ ws 6 ∈ₘ C' (ws 1 ⬝ₘ j)) ∨
            (∃ j : M, j ∈ₘ ws 0 ∧ ws 4 ∈ₘ j ∧ ws 6 = (ws 3 ⬝ₘ j)) ∨
            ws 6 ∈ₘ ws 2) :=
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![6, 5] : Fin 2 → Fin 7)) Def2.mem)).imp
          (h7_left.or (h7_mid.or (Definable.iff_of_equiv (fun ws => by simp)
            (Definable.reindex (g := (![6, 2] : Fin 2 → Fin 7)) Def2.mem))))
      have h6_ok : Definable M (fun zs : Fin 6 → M =>
          ∀ d : M, d ∈ₘ zs 5 →
            (∃ j : M, j ∈ₘ zs 4 ∧ d ∈ₘ C' (zs 1 ⬝ₘ j)) ∨
            (∃ j : M, j ∈ₘ zs 0 ∧ zs 4 ∈ₘ j ∧ d = (zs 3 ⬝ₘ j)) ∨
            d ∈ₘ zs 2) :=
        (Definable.all h7_all_d).iff_of_equiv fun zs => by simp only [Fin.snoc]; rfl
      have h6_ne : Definable M (fun zs : Fin 6 → M => (g ⬝ₘ zs 5) ≠ (zs 3 ⬝ₘ zs 4)) := by
        have h7_eq : Definable M (fun ws : Fin 7 → M => (g ⬝ₘ ws 5) = ws 6 ∧ (ws 3 ⬝ₘ ws 4) = ws 6) :=
          (Definable.iff_of_equiv (fun ws => by simp)
            (Definable.reindex (g := (![5, 6] : Fin 2 → Fin 7)) (DefFn2.fix_left defFn2_appM g))).and
          (Definable.iff_of_equiv (fun ws => by simp)
            (Definable.reindex (g := (![3, 4, 6] : Fin 3 → Fin 7)) defFn2_appM))
        exact ((Definable.ex h7_eq).not).iff_of_equiv fun zs => by
          simp only [Fin.snoc]
          exact ⟨fun h heq => h ⟨zs 3 ⬝ₘ zs 4, heq, rfl⟩,
                 fun h ⟨v, h1, h2⟩ => h (h1.trans h2.symm)⟩
      have h6 : Definable M (fun zs : Fin 6 → M =>
          (zs 4 ∈ₘ zs 0 ∧ zs 5 ∈ₘ finSubM κ ∧
            ∀ d : M, d ∈ₘ zs 5 →
              (∃ j : M, j ∈ₘ zs 4 ∧ d ∈ₘ C' (zs 1 ⬝ₘ j)) ∨
              (∃ j : M, j ∈ₘ zs 0 ∧ zs 4 ∈ₘ j ∧ d = (zs 3 ⬝ₘ j)) ∨
              d ∈ₘ zs 2) →
          (g ⬝ₘ zs 5) ≠ (zs 3 ⬝ₘ zs 4)) :=
        ((Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 6)) Def2.mem)).and
          ((Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![5] : Fin 1 → Fin 6)) (Def1.mem_const (finSubM κ)))).and h6_ok)).imp h6_ne
      have h5 : Definable M (fun ys : Fin 5 → M =>
          ∀ D : M, ys 4 ∈ₘ ys 0 → D ∈ₘ finSubM κ →
            (∀ d : M, d ∈ₘ D →
              (∃ j : M, j ∈ₘ ys 4 ∧ d ∈ₘ C' (ys 1 ⬝ₘ j)) ∨
              (∃ j : M, j ∈ₘ ys 0 ∧ ys 4 ∈ₘ j ∧ d = (ys 3 ⬝ₘ j)) ∨
              d ∈ₘ ys 2) →
            (g ⬝ₘ D) ≠ (ys 3 ⬝ₘ ys 4)) :=
        (Definable.all h6).iff_of_equiv fun ys => by
          simp only [Fin.snoc]
          exact ⟨fun h D h1 h2 h3 => h D ⟨h1, h2, h3⟩, fun h D ⟨h1, h2, h3⟩ => h D h1 h2 h3⟩
      exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h4_b : Definable M (fun xs : Fin 4 → M =>
        IsFuncM (xs 3) (xs 0) κ ∧
        (∀ k : M, k ∈ₘ xs 0 → (xs 3 ⬝ₘ k) ∈ₘ C' (xs 1 ⬝ₘ k)) ∧
        (∀ k D : M, k ∈ₘ xs 0 → D ∈ₘ finSubM κ →
          (∀ d : M, d ∈ₘ D →
            (∃ j : M, j ∈ₘ k ∧ d ∈ₘ C' (xs 1 ⬝ₘ j)) ∨
            (∃ j : M, j ∈ₘ xs 0 ∧ k ∈ₘ j ∧ d = (xs 3 ⬝ₘ j)) ∨
            d ∈ₘ xs 2) →
          (g ⬝ₘ D) ≠ (xs 3 ⬝ₘ k))) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4))
          (Def2.of_def3_third κ def3_isFuncM))).and (hb_inC'.and hb_avoid)
    have h3_ex : Def3 M (fun m idx T =>
        ∃ b : M, IsFuncM b m κ ∧
          (∀ k : M, k ∈ₘ m → (b ⬝ₘ k) ∈ₘ C' (idx ⬝ₘ k)) ∧
          (∀ k D : M, k ∈ₘ m → D ∈ₘ finSubM κ →
            (∀ d : M, d ∈ₘ D →
              (∃ j : M, j ∈ₘ k ∧ d ∈ₘ C' (idx ⬝ₘ j)) ∨
              (∃ j : M, j ∈ₘ m ∧ k ∈ₘ j ∧ d = (b ⬝ₘ j)) ∨
              d ∈ₘ T) →
            (g ⬝ₘ D) ≠ (b ⬝ₘ k))) :=
      (Definable.ex h4_b).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h3_hyp : Def3 M (fun m idx T =>
        IsFuncM idx m (omegaM M) ∧
        (∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) ∧
        T ∈ₘ finSubM κ) :=
      (Def3.of_def2_01 (Def2.of_def3_third (omegaM M)
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM)))).and
      ((Def3.of_def2_01 hmono_idx).and (Def3.of_def1_2 (Def1.mem_const (finSubM κ))))
    have h2 : Def2 M (fun m idx => ∀ T : M, IsFuncM idx m (omegaM M) →
        (∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) →
        T ∈ₘ finSubM κ →
        ∃ b : M, IsFuncM b m κ ∧
          (∀ k : M, k ∈ₘ m → (b ⬝ₘ k) ∈ₘ C' (idx ⬝ₘ k)) ∧
          (∀ k D : M, k ∈ₘ m → D ∈ₘ finSubM κ →
            (∀ d : M, d ∈ₘ D →
              (∃ j : M, j ∈ₘ k ∧ d ∈ₘ C' (idx ⬝ₘ j)) ∨
              (∃ j : M, j ∈ₘ m ∧ k ∈ₘ j ∧ d = (b ⬝ₘ j)) ∨
              d ∈ₘ T) →
            (g ⬝ₘ D) ≠ (b ⬝ₘ k))) :=
      (Def2.all_of_def3 (h3_hyp.imp h3_ex)).iff_of_equiv fun m idx =>
        ⟨fun h T h1 h2 h3 => h T ⟨h1, h2, h3⟩, fun h T ⟨h1, h2, h3⟩ => h T h1 h2 h3⟩
    exact (Def1.all_of_def2 h2).iff_of_equiv fun m => Iff.rfl
  have hAvoid_all : ∀ m : M, m ∈ₘ omegaM M → AvoidProp m := by
    refine omegaM_ind hAvoid_def ?_ (fun m hm ih => ?_)
    · -- Base `m = ∅ₘ`: `b = ∅ₘ` works vacuously!
      intro idx T _ _ _
      refine ⟨emptyM M, ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩,
        fun _ h => (notMem_emptyM _ h).elim, fun _ _ h => (notMem_emptyM _ h).elim⟩
    · -- Step `m → succOrdM m`: pick `a_top ∈ₘ C' (idx ⬝ₘ m)` avoiding `g '' finSubM (μ ∪ₘ T)`, then recurse!
      intro idx T hidx hidx_mono hT
      have hidx_m : (idx ⬝ₘ m) ∈ₘ omegaM M := appM_mem hidx (mem_succOrdM.mpr (Or.inl rfl))
      set m1 := succOrdM (doubleM (idx ⬝ₘ m))
      have hm1 : m1 ∈ₘ omegaM M := mem_omegaM_succ (doubleM_mem_omegaM hidx_m)
      set μ := alephSeqM M ⬝ₘ m1
      have hμ_inf : IsInfCardinalM μ := alephSeqM_isInfCardinal hm1
      set U := μ ∪ₘ T
      have hU_sub_κ : U ⊆ₘ κ := fun z hz => by
        rcases mem_unionM.mp hz with hμz | hTz
        · exact hκ_inf.1.1.1 _ (alephSeqM_mem_alephOmegaM hm1) z hμz
        · exact (mem_finSubM.mp hT).1 z hTz
      have hT_le_μ : CardLeM T μ := by
        obtain ⟨r, hr, hbij⟩ := (mem_finSubM.mp hT).2
        exact cardLeM_trans (cardLeM_of_cardEqM hbij)
          (cardLeM_of_subM (subM_trans (omegaM_isOrdinal.1 r hr) hμ_inf.2))
      have hU_le_μ : CardLeM U μ := cardLeM_union hμ_inf (cardLeM_refl μ) hT_le_μ
      have hfinU_le_μ : CardLeM (finSubM U) μ := cardLeM_finSubM hμ_inf hU_le_μ
      set Bad := funcImgM g (finSubM U)
      have hBad_le_μ : CardLeM Bad μ := by
        have hsurj_fn : IsFuncM (mkFuncM (finSubM U) (DefFn2.fix_left defFn2_appM g)) (finSubM U) Bad :=
          isFuncM_mkFuncM _ fun D hD => mem_funcImgM.mpr ⟨D, hD, rfl⟩
        exact cardLeM_trans (cardLeM_of_surj hsurj_fn fun x hx => by
          rcases mem_funcImgM.mp hx with ⟨D, hD, rfl⟩
          exact ⟨D, hD, appM_mkFuncM _ (fun D' hD' => mem_funcImgM.mpr ⟨D', hD', rfl⟩) hD⟩) hfinU_le_μ
      have hex_top : ∃ a_top : M, a_top ∈ₘ C' (idx ⬝ₘ m) ∧ ¬ (a_top ∈ₘ Bad) := by
        by_contra hnone; push Not at hnone
        have hle_top : CardLeM (succCardM μ) μ := by
          have hC'_eq : CardEqM (C' (idx ⬝ₘ m)) (succCardM μ) :=
            alephSeqM_succ hm1 ▸ hC'_card (idx ⬝ₘ m) hidx_m
          exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hC'_eq))
            (cardLeM_trans (cardLeM_of_subM hnone) hBad_le_μ)
        exact not_cardLeM_of_ord_lt (succCardM_spec hμ_inf.1).1 (succCardM_spec hμ_inf.1).2.2.1 hle_top
      obtain ⟨a_top, ha_top_C', ha_top_not_Bad⟩ := hex_top
      have ha_top_κ : a_top ∈ₘ κ := hC'_sub_κ (idx ⬝ₘ m) hidx_m a_top ha_top_C'
      -- Apply IH to `(m, restrictM idx m, insertM a_top T)`!
      set idx' := restrictM idx m
      have hidx'_fn : IsFuncM idx' m (omegaM M) :=
        isFuncM_restrict hidx (fun _ hz => mem_succOrdM.mpr (Or.inr hz))
      have hidx'_mono : ∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx' ⬝ₘ j) ∈ₘ (idx' ⬝ₘ k) := by
        intro j k hj hk hjk
        rw [appM_restrict hidx (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hj,
            appM_restrict hidx (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hk]
        exact hidx_mono j k (mem_succOrdM.mpr (Or.inr hj)) (mem_succOrdM.mpr (Or.inr hk)) hjk
      have hT' : insertM a_top T ∈ₘ finSubM κ :=
        mem_finSubM.mpr ⟨fun z hz => (mem_insertM.mp hz).elim (· ▸ ha_top_κ) ((mem_finSubM.mp hT).1 z),
          isFiniteM_insert (mem_finSubM.mp hT).2⟩
      obtain ⟨b', hb'_fn, hb'_C', hb'_avoid⟩ := ih idx' (insertM a_top T) hidx'_fn hidx'_mono hT'
      -- Extend `b'` by `m ↦ a_top` to `b : succOrdM m → κ`!
      set b := insertM (opairM m a_top) b'
      have hb_fn : IsFuncM b (succOrdM m) κ := by
        refine ⟨fun p hp => ?_, fun k hk => ?_⟩
        · rcases mem_insertM.mp hp with rfl | hp'
          · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), ha_top_κ⟩
          · rcases mem_prodM.mp (hb'_fn.1 p hp') with ⟨j, hj, v, hv, rfl⟩
            exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hj), hv⟩
        · rcases mem_succOrdM.mp hk with hkeq | hkm
          · rw [hkeq]
            refine ⟨a_top, ha_top_κ, mem_insertM.mpr (Or.inl rfl), fun v hv => ?_⟩
            rcases mem_insertM.mp hv with heq | hv'
            · exact (opairM_inj heq).2
            · exact (mem_irreflM m (opairM_mem_prodM.mp (hb'_fn.1 _ hv')).1).elim
          · obtain ⟨v, hvκ, hkv, huniq⟩ := hb'_fn.2 k hkm
            refine ⟨v, hvκ, mem_insertM.mpr (Or.inr hkv), fun v' hv' => ?_⟩
            rcases mem_insertM.mp hv' with heq | hv''
            · exact (mem_irreflM m ((opairM_inj heq).1 ▸ hkm)).elim
            · exact huniq v' hv''
      have hb_top : (b ⬝ₘ m) = a_top := appM_eq_of_mem hb_fn (mem_insertM.mpr (Or.inl rfl))
      have hb_old : ∀ k : M, k ∈ₘ m → (b ⬝ₘ k) = (b' ⬝ₘ k) := fun k hk =>
        appM_eq_of_mem hb_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hb'_fn hk)))
      refine ⟨b, hb_fn, fun k hk => ?_, fun k D hk hD hD_ok => ?_⟩
      · rcases mem_succOrdM.mp hk with hkeq | hkm
        · rw [hkeq, hb_top]; exact ha_top_C'
        · rw [hb_old k hkm]
          have h := hb'_C' k hkm
          rwa [appM_restrict hidx (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hkm] at h
      · rcases mem_succOrdM.mp hk with hkeq | hkm
        · rw [hkeq] at hD_ok ⊢
          rw [hb_top]
          intro heq
          apply ha_top_not_Bad
          refine mem_funcImgM.mpr ⟨D, mem_finSubM.mpr ⟨fun d hd => ?_, (mem_finSubM.mp hD).2⟩, heq⟩
          rcases hD_ok d hd with ⟨j, hjm, hdC⟩ | ⟨j, hj_s, hmj, _⟩ | hdT
          · have hidx_j : (idx ⬝ₘ j) ∈ₘ omegaM M := appM_mem hidx (mem_succOrdM.mpr (Or.inr hjm))
            have hidx_lt : (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ m) :=
              hidx_mono j m (mem_succOrdM.mpr (Or.inr hjm)) (mem_succOrdM.mpr (Or.inl rfl)) hjm
            have hsub : (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (idx ⬝ₘ j)))) ⊆ₘ μ :=
              alephSeqM_mono (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM hidx_j))) hm1
                (two_succ_le_next hidx_j hidx_m hidx_lt)
            exact mem_unionM.mpr (Or.inl (hsub d (hC'_sub_top (idx ⬝ₘ j) hidx_j d hdC)))
          · rcases mem_succOrdM.mp hj_s with hjeq | hjm
            · exact (mem_irreflM m (hjeq ▸ hmj)).elim
            · exact (mem_asymmM hmj hjm).elim
          · exact mem_unionM.mpr (Or.inr hdT)
        · rw [hb_old k hkm]
          refine hb'_avoid k D hkm hD fun d hd => ?_
          rcases hD_ok d hd with ⟨j, hjk, hdC⟩ | ⟨j, hj_s, hkj, rfl⟩ | hdT
          · have hjm : j ∈ₘ m := (isOrdinalM_mem omegaM_isOrdinal hm).1 k hkm j hjk
            left; refine ⟨j, hjk, ?_⟩
            rwa [appM_restrict hidx (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hjm]
          · rcases mem_succOrdM.mp hj_s with hjeq | hjm
            · right; right; rw [hjeq, hb_top]; exact mem_insertM.mpr (Or.inl rfl)
            · right; left; exact ⟨j, hjm, hkj, hb_old j hjm⟩
          · right; right; exact mem_insertM.mpr (Or.inr hdT)
  -- Step 6: Show `Y = ranM y` is free for `g`!
  refine ⟨Y, hYκ, hYinf, fun B hB hBY hgBY => ?_⟩
  set S := insertM (g ⬝ₘ B) B
  have hS_sub_Y : S ⊆ₘ Y := fun z hz => (mem_insertM.mp hz).elim (· ▸ hgBY) (hBY z)
  have hS_fin : S ∈ₘ finSubM κ :=
    mem_finSubM.mpr ⟨subM_trans hS_sub_Y hYκ, isFiniteM_insert (mem_finSubM.mp hB).2⟩
  have hfS : (f ⬝ₘ S) = natToM M 1 := by
    rw [hf_app S hS_fin]
    dsimp only [fFn]
    have hbad : ∃ B' : M, B' ∈ₘ finSubM κ ∧ B' ⊆ₘ S ∧ (g ⬝ₘ B') ∈ₘ S :=
      ⟨B, hB, fun z hz => mem_insertM.mpr (Or.inr hz), mem_insertM.mpr (Or.inl rfl)⟩
    simp only [hbad, ↓reduceIte]
  -- Pull `S` back along `invFuncM y Y` to a finite set of indices `I ⊆ₘ ωₘ`, and collapse `I` via `ordCollapseM`!
  set yInv := invFuncM y Y
  have hyInv_bij : IsBijM yInv Y (omegaM M) := isBijM_invFuncM hy_bij
  set I := funcImgM yInv S
  have hI_sub : I ⊆ₘ omegaM M := fun i hi => by
    rcases mem_funcImgM.mp hi with ⟨s, hs, rfl⟩
    exact appM_mem hyInv_bij.1.1 (hS_sub_Y s hs)
  have hI_fin : IsFiniteM I := isFiniteM_funcImgM (mem_finSubM.mp hS_fin).2
  set n := cardM I
  have hn : n ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hI_fin
  set idx := ordCollapseM I
  have hidx_iso : IsOrdIsoM idx n I := ordCollapseM_fin_dom omegaM_isOrdinal hI_sub hI_fin
  have hidx_fn : IsFuncM idx n (omegaM M) :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hidx_iso.2.1.1.1.1 p hp) with ⟨k, hk, i, hi, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hk, hI_sub i hi⟩,
     fun k hk => by
      obtain ⟨i, hi, hki, huniq⟩ := hidx_iso.2.1.1.1.2 k hk
      exact ⟨i, hI_sub i hi, hki, huniq⟩⟩
  have hidx_mono : ∀ j k : M, j ∈ₘ n → k ∈ₘ n → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k) :=
    fun j k hj hk hjk => (hidx_iso.2.2 j k hj hk).mp hjk
  -- Define `a := compM y idx n : n → κ` with `ranM a = S`!
  set a := compM y idx n
  have ha_fn : IsFuncM a n κ := isFuncM_compM hidx_fn hy_fn
  have ha_in_C : ∀ k : M, k ∈ₘ n → (a ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k)) := by
    intro k hk
    rw [appM_compM hidx_fn hy_fn hk]
    exact hC'_sub_C _ _ (hy_app _ (appM_mem hidx_fn hk))
  have hran_a : ranM a = S := by
    apply extM; intro s
    constructor
    · intro hs
      rcases mem_ranM.mp hs with ⟨k, hk⟩
      have hkn : k ∈ₘ n := (opairM_mem_prodM.mp (ha_fn.1 _ hk)).1
      have hak : (a ⬝ₘ k) = s := appM_eq_of_mem ha_fn hk
      rw [← hak, appM_compM hidx_fn hy_fn hkn]
      have hiI : (idx ⬝ₘ k) ∈ₘ I := appM_mem hidx_iso.2.1.1.1 hkn
      rcases mem_funcImgM.mp hiI with ⟨s', hs', hs'eq⟩
      rwa [← hs'eq, appM_invFuncM_right hy_bij (hS_sub_Y s' hs')]
    · intro hs
      have hiI : (yInv ⬝ₘ s) ∈ₘ I := mem_funcImgM.mpr ⟨s, hs, rfl⟩
      obtain ⟨k, hkn, hidxk⟩ := hidx_iso.2.1.2 (yInv ⬝ₘ s) hiI
      refine mem_ranM.mpr ⟨k, ?_⟩
      have heq : (a ⬝ₘ k) = s := by
        rw [appM_compM hidx_fn hy_fn hkn, hidxk, appM_invFuncM_right hy_bij (hS_sub_Y s hs)]
      exact heq ▸ opairM_appM_mem ha_fn hkn
  -- Apply `hAvoid_all n hn` with `T = emptyM M` to obtain `b : n → κ`!
  obtain ⟨b, hb_fn, hb_C', hb_avoid⟩ := hAvoid_all n hn idx (emptyM M) hidx_fn hidx_mono
    (mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩)
  have hf_ran_b : (f ⬝ₘ ranM b) = natToM M 1 := by
    rw [← hfS, ← hran_a]
    exact (hC_hom n idx a b hn hidx_fn hidx_mono ha_fn hb_fn ha_in_C
      (fun k hk => hC'_sub_C _ _ (hb_C' k hk))).symm
  have hran_b_fin : ranM b ∈ₘ finSubM κ := by
    refine mem_finSubM.mpr ⟨fun w hw => ?_, ?_⟩
    · rcases mem_ranM.mp hw with ⟨k, hk⟩
      exact (opairM_mem_prodM.mp (hb_fn.1 _ hk)).2
    · have hb_ran : IsFuncM b n (ranM b) :=
        ⟨fun p hp => by
          rcases mem_prodM.mp (hb_fn.1 p hp) with ⟨k, hk, w, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hk, mem_ranM.mpr ⟨k, hp⟩⟩,
         fun k hk => by
          obtain ⟨w, _, hkw, huniq⟩ := hb_fn.2 k hk
          exact ⟨w, mem_ranM.mpr ⟨k, hkw⟩, hkw, huniq⟩⟩
      have hle : CardLeM (ranM b) n := cardLeM_of_surj hb_ran fun w hw => by
        rcases mem_ranM.mp hw with ⟨k, hk⟩
        exact ⟨k, (opairM_mem_prodM.mp (hb_fn.1 _ hk)).1, appM_eq_of_mem hb_ran hk⟩
      have hc : cardM (ranM b) ⊆ₘ n := by
        rw [← cardM_eq_self (omegaM_mem_isCardinal hn)]; exact cardM_le_iff.mpr hle
      refine isFiniteM_iff_cardM_mem_omegaM.mpr ?_
      rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp hc with hlt | heq
      · exact omegaM_isOrdinal.1 n hn _ hlt
      · exact heq ▸ hn
  rw [hf_app (ranM b) hran_b_fin] at hf_ran_b
  dsimp only [fFn] at hf_ran_b
  have hbad_b : ∃ D : M, D ∈ₘ finSubM κ ∧ D ⊆ₘ ranM b ∧ (g ⬝ₘ D) ∈ₘ ranM b := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hf_ran_b
    have h0in1 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
    exact notMem_emptyM (emptyM M) (hf_ran_b ▸ h0in1)
  obtain ⟨D, hD, hD_sub, hgD_ran⟩ := hbad_b
  rcases mem_ranM.mp hgD_ran with ⟨k, hkb⟩
  have hkn : k ∈ₘ n := (opairM_mem_prodM.mp (hb_fn.1 _ hkb)).1
  have hbk : (b ⬝ₘ k) = (g ⬝ₘ D) := appM_eq_of_mem hb_fn hkb
  refine hb_avoid k D hkn hD (fun d hd => ?_) hbk.symm
  rcases mem_ranM.mp (hD_sub d hd) with ⟨j, hjb⟩
  have hjn : j ∈ₘ n := (opairM_mem_prodM.mp (hb_fn.1 _ hjb)).1
  have hbj : (b ⬝ₘ j) = d := appM_eq_of_mem hb_fn hjb
  rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn) hjn)
      (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn) hkn) with hlt | rfl | hgt
  · exact Or.inl ⟨j, hlt, hbj ▸ hb_C' j hjn⟩
  · exact (hg_anti D hD ((hbk.symm.trans hbj) ▸ hd)).elim
  · exact Or.inr (Or.inl ⟨j, hjn, hgt, hbj.symm⟩)

end Model

end Erdos623
