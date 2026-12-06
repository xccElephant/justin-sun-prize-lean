/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.PrelimDef

/-!
# `[Sh88]` §2 Preliminary Forcing Closure & Extension Lemmas

Proves the core extension, chain-union, and `κ`-closure properties of `prelimPoset κ`:
- `plePrelim_comparable_of_compat`: compatible clean iterations are `plePrelim`-comparable.
- `iter_extend_cohen`: extends any clean iteration `(α, Q)` by one Cohen stage `e^α = 0`.
- `iter_extend_sb`: extends any clean iteration `(α, Q)` by one square-bracket stage `e^α = 1`.
- `iter_union_chain`: takes the clean union of any nonempty `plePrelim`-chain of clean iterations.
- `prelimPoset_kappaClosed`: `prelimPoset κ` is `κ`-closed for strongly inaccessible `κ`.
- `prelimPoset_dense_ge_ord` and `prelimPoset_dense_cohen_above`: cofinal density of lengths
  and Cohen stages below `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Compatibility and Comparability of Clean Iterations -/

lemma plePrelim_of_compat_le {α₁ Q₁ α₂ Q₂ α₃ Q₃ : M}
    (hQ₁ : IsCleanShelahIterM α₁ Q₁) (hQ₂ : IsCleanShelahIterM α₂ Q₂) (hQ₃ : IsCleanShelahIterM α₃ Q₃)
    (h13 : plePrelim (opairM α₃ Q₃) (opairM α₁ Q₁))
    (h23 : plePrelim (opairM α₃ Q₃) (opairM α₂ Q₂))
    (hα12 : α₁ ⊆ₘ α₂) :
    plePrelim (opairM α₂ Q₂) (opairM α₁ Q₁) := by
  have ha13 := plePrelim_app hQ₁ hQ₃ h13
  have ha23 := plePrelim_app hQ₂ hQ₃ h23
  refine ⟨by rw [fstM_opairM, fstM_opairM]; exact hα12, ?_, ?_, ?_⟩
  · rw [sndM_opairM, sndM_opairM]
    intro r hr
    rcases hQ₁.2.1 r hr with ⟨j, hj₁, rfl⟩
    have hj₂ : j ∈ₘ succOrdM α₂ := by
      rcases mem_succOrdM.mp hj₁ with rfl | hlt
      · rcases (ord_sub_iff hQ₁.1.1 hQ₂.1.1).mp hα12 with hl | he
        · exact mem_succOrdM.mpr (Or.inr hl)
        · exact mem_succOrdM.mpr (Or.inl he)
      · exact mem_succOrdM.mpr (Or.inr (hα12 j hlt))
    have heq : (iterPseq Q₁ ⬝ₘ j) = (iterPseq Q₂ ⬝ₘ j) :=
      (ha13.2.1 j hj₁).symm.trans (ha23.2.1 j hj₂)
    rw [heq]
    exact hQ₂.1.2.1 j hj₂
  · rw [sndM_opairM, sndM_opairM]
    intro r hr
    rcases mem_prodM.mp (hQ₁.1.2.2.2.1.1 r hr) with ⟨β, hβ₁, v, _, rfl⟩
    have hv : v = (iterEseq Q₁ ⬝ₘ β) := (appM_eq_of_mem hQ₁.1.2.2.2.1 hr).symm
    have hβ₂ : β ∈ₘ α₂ := hα12 β hβ₁
    have heq : (iterEseq Q₁ ⬝ₘ β) = (iterEseq Q₂ ⬝ₘ β) :=
      (ha13.2.2 β hβ₁).1.symm.trans (ha23.2.2 β hβ₂).1
    rw [hv, heq]
    exact opairM_appM_mem hQ₂.1.2.2.2.1 hβ₂
  · rw [sndM_opairM, sndM_opairM]
    intro r hr
    rcases hQ₁.2.2.2.1 r hr with ⟨β, hβ₁, rfl⟩
    have hβ₂ : β ∈ₘ α₂ := hα12 β hβ₁
    have heq : (iterDseq Q₁ ⬝ₘ β) = (iterDseq Q₂ ⬝ₘ β) :=
      (ha13.2.2 β hβ₁).2.symm.trans (ha23.2.2 β hβ₂).2
    rw [heq]
    exact hQ₂.2.2.1 β hβ₂

lemma plePrelim_comparable_of_compat {α₁ Q₁ α₂ Q₂ α₃ Q₃ : M}
    (hQ₁ : IsCleanShelahIterM α₁ Q₁) (hQ₂ : IsCleanShelahIterM α₂ Q₂) (hQ₃ : IsCleanShelahIterM α₃ Q₃)
    (h13 : plePrelim (opairM α₃ Q₃) (opairM α₁ Q₁))
    (h23 : plePrelim (opairM α₃ Q₃) (opairM α₂ Q₂)) :
    plePrelim (opairM α₂ Q₂) (opairM α₁ Q₁) ∨ plePrelim (opairM α₁ Q₁) (opairM α₂ Q₂) := by
  rcases ord_trichotomy hQ₁.1.1 hQ₂.1.1 with hlt | heq | hgt
  · exact Or.inl (plePrelim_of_compat_le hQ₁ hQ₂ hQ₃ h13 h23 (hQ₂.1.1.1 α₁ hlt))
  · exact Or.inl (plePrelim_of_compat_le hQ₁ hQ₂ hQ₃ h13 h23 (heq ▸ subM_refl _))
  · exact Or.inr (plePrelim_of_compat_le hQ₂ hQ₁ hQ₃ h23 h13 (hQ₁.1.1.1 α₂ hgt))

lemma plePrelim_eq_of_len_eq {α Q₁ Q₂ : M}
    (hQ₁ : IsCleanShelahIterM α Q₁) (hQ₂ : IsCleanShelahIterM α Q₂)
    (hle : plePrelim (opairM α Q₂) (opairM α Q₁)) : Q₁ = Q₂ := by
  have hle' := plePrelim_of_compat_le hQ₂ hQ₁ hQ₂ (plePrelim_refl _) hle (subM_refl α)
  rw [plePrelim, fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM] at hle hle'
  have hP : iterPseq Q₁ = iterPseq Q₂ := extM fun z => ⟨fun h => hle.2.1 z h, fun h => hle'.2.1 z h⟩
  have hE : iterEseq Q₁ = iterEseq Q₂ := extM fun z => ⟨fun h => hle.2.2.1 z h, fun h => hle'.2.2.1 z h⟩
  have hD : iterDseq Q₁ = iterDseq Q₂ := extM fun z => ⟨fun h => hle.2.2.2 z h, fun h => hle'.2.2.2 z h⟩
  rw [hQ₁.2.2.2.2.2.2, hQ₂.2.2.2.2.2.2, hP, hE, hD]

/-! ### 2. One-Step Extensions (`iter_extend_cohen` and `iter_extend_sb`) -/

lemma def1_cohenTopPred (Pα α : M) :
    Def1 M (fun p => restrictSet p α ∈ₘ Pα ∧ (α ∈ₘ domM p → (p ⬝ₘ α) ∈ₘ cohenCondsM M)) := by
  have c1 : Def1 M (fun p => restrictSet p α ∈ₘ Pα) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_restrictSet α) (Def1.mem_const Pα)
  have c2a : Def1 M (fun p => α ∈ₘ domM p) := by
    have h2 : Definable M (fun xs : Fin 2 → M => domM (xs 0) = xs 1 ∧ α ∈ₘ xs 1) :=
      Definable.and defFn1_domM ((Def1.of_def2_left α Def2.mem).reindex (fun _ : Fin 1 => 1))
    exact (Definable.ex h2).iff_of_equiv fun xs =>
      ⟨fun ⟨d, h1, h2⟩ => by have h1' : domM (xs 0) = d := h1; dsimp only; rw [h1']; exact h2,
       fun h => ⟨domM (xs 0), rfl, h⟩⟩
  have c2b : Def1 M (fun p => (p ⬝ₘ α) ∈ₘ cohenCondsM M) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_appM α) (Def1.mem_const (cohenCondsM M))
  exact c1.and (c2a.imp c2b)

/-- One-step Cohen extension of a clean iteration `(α, Q)`. -/
noncomputable def iterExtendCohen (α Q : M) : M :=
  let Pnext := sepM (finPartFunsM (succOrdM α)) (def1_cohenTopPred (iterPseq Q ⬝ₘ α) α)
  packIter (insertM (opairM (succOrdM α) Pnext) (iterPseq Q))
    (insertM (opairM α (emptyM M)) (iterEseq Q))
    (insertM (opairM α (emptyM M)) (iterDseq Q))

private lemma restrictSet_ord_eq_of_lt {α β p : M} (hα : IsOrdinalM α)
    (hp : p ∈ₘ finPartFunsM (succOrdM α)) (hβα : β ∈ₘ α) :
    restrictSet (restrictSet p α) β = restrictSet p β := by
  have _ := hp
  rw [restrictSet_restrictSet]
  congr 1
  exact extM fun z => by
    rw [mem_interM]
    exact ⟨fun h => h.2, fun hz => ⟨hα.1 β hβα z hz, hz⟩⟩

private lemma one_ne_empty : natToM M 1 ≠ emptyM M := fun h =>
  notMem_emptyM (natToM M 0) (by have hm : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h] at hm)

lemma iter_extend_cohen {α Q : M} (hQ : IsCleanShelahIterM α Q) :
    let Q' := iterExtendCohen α Q
    IsCleanShelahIterM (succOrdM α) Q' ∧
    plePrelim (opairM (succOrdM α) Q') (opairM α Q) ∧
    (iterEseq Q' ⬝ₘ α) = emptyM M := by
  set Pseq := iterPseq Q
  set eseq := iterEseq Q
  set dataseq := iterDseq Q
  set Pnext := sepM (finPartFunsM (succOrdM α)) (def1_cohenTopPred (Pseq ⬝ₘ α) α)
  set Pseq' := insertM (opairM (succOrdM α) Pnext) Pseq
  set eseq' := insertM (opairM α (emptyM M)) eseq
  set dataseq' := insertM (opairM α (emptyM M)) dataseq
  set Q' := iterExtendCohen α Q
  have hα_ord : IsOrdinalM α := hQ.1.1
  have hsα_ord : IsOrdinalM (succOrdM α) := isOrdinalM_succ hα_ord
  have hPseq'_eq : iterPseq Q' = Pseq' := by dsimp only [Q', iterExtendCohen]; exact iterPseq_pack _ _ _
  have heseq'_eq : iterEseq Q' = eseq' := by dsimp only [Q', iterExtendCohen]; exact iterEseq_pack _ _ _
  have hdataseq'_eq : iterDseq Q' = dataseq' := by dsimp only [Q', iterExtendCohen]; exact iterDseq_pack _ _ _
  -- Exact lookup for `Pseq'`:
  have hPseq'_uniq : ∀ j y : M, opairM j y ∈ₘ Pseq' →
      (j = succOrdM α ∧ y = Pnext) ∨ (j ∈ₘ succOrdM α ∧ y = (Pseq ⬝ₘ j)) := fun j y hm => by
    rcases mem_insertM.mp hm with heq | hmem
    · rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rcases hQ.2.1 _ hmem with ⟨j', hj', heq⟩
      rcases opairM_inj heq with ⟨rfl, rfl⟩
      exact Or.inr ⟨hj', rfl⟩
  have hPseq'_app_top : (Pseq' ⬝ₘ succOrdM α) = Pnext :=
    appM_eq_of_unique (mem_insertM.mpr (Or.inl rfl)) fun y hy => by
      rcases hPseq'_uniq _ y hy with ⟨_, rfl⟩ | ⟨hlt, _⟩
      · rfl
      · exact (mem_irreflM _ hlt).elim
  have hPseq'_app_lt : ∀ j : M, j ∈ₘ succOrdM α → (Pseq' ⬝ₘ j) = (Pseq ⬝ₘ j) := fun j hj =>
    appM_eq_of_unique (mem_insertM.mpr (Or.inr (hQ.1.2.1 j hj))) fun y hy => by
      rcases hPseq'_uniq j y hy with ⟨heq, _⟩ | ⟨_, rfl⟩
      · exact (mem_irreflM _ (heq ▸ hj)).elim
      · rfl
  -- Exact function property for `eseq'`:
  have heseq'_fn : IsFuncM eseq' (succOrdM α) (natToM M 2) := by
    refine ⟨fun r hr => ?_, fun β hβ => ?_⟩
    · rcases mem_insertM.mp hr with rfl | hmem
      · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl),
          mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))⟩
      · rcases mem_prodM.mp (hQ.1.2.2.2.1.1 r hmem) with ⟨β, hβ, v, hv, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hβ), hv⟩
    · rcases mem_succOrdM.mp hβ with rfl | hβα
      · refine ⟨emptyM M, mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))),
          mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
        rcases mem_insertM.mp hy with heq | hmem
        · exact (opairM_inj heq).2
        · exact (mem_irreflM _ (opairM_mem_prodM.mp (hQ.1.2.2.2.1.1 _ hmem)).1).elim
      · refine ⟨eseq ⬝ₘ β, appM_mem hQ.1.2.2.2.1 hβα,
          mem_insertM.mpr (Or.inr (opairM_appM_mem hQ.1.2.2.2.1 hβα)), fun y hy => ?_⟩
        rcases mem_insertM.mp hy with heq | hmem
        · exact (mem_irreflM α ((opairM_inj heq).1 ▸ hβα)).elim
        · exact (appM_eq_of_mem hQ.1.2.2.2.1 hmem).symm
  have heseq'_app_top : (eseq' ⬝ₘ α) = emptyM M :=
    appM_eq_of_mem heseq'_fn (mem_insertM.mpr (Or.inl rfl))
  have heseq'_app_lt : ∀ β : M, β ∈ₘ α → (eseq' ⬝ₘ β) = (eseq ⬝ₘ β) := fun β hβ =>
    appM_eq_of_mem heseq'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hQ.1.2.2.2.1 hβ)))
  -- Exact lookup for `dataseq'`:
  have hdataseq'_uniq : ∀ β y : M, opairM β y ∈ₘ dataseq' →
      (β = α ∧ y = emptyM M) ∨ (β ∈ₘ α ∧ y = (dataseq ⬝ₘ β)) := fun β y hm => by
    rcases mem_insertM.mp hm with heq | hmem
    · rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rcases hQ.2.2.2.1 _ hmem with ⟨β', hβ', heq⟩
      rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inr ⟨hβ', rfl⟩
  have hdataseq'_app_top : (dataseq' ⬝ₘ α) = emptyM M :=
    appM_eq_of_unique (mem_insertM.mpr (Or.inl rfl)) fun y hy => by
      rcases hdataseq'_uniq _ y hy with ⟨_, rfl⟩ | ⟨hlt, _⟩
      · rfl
      · exact (mem_irreflM _ hlt).elim
  have hdataseq'_app_lt : ∀ β : M, β ∈ₘ α → (dataseq' ⬝ₘ β) = (dataseq ⬝ₘ β) := fun β hβ =>
    appM_eq_of_unique (mem_insertM.mpr (Or.inr (hQ.2.2.1 β hβ))) fun y hy => by
      rcases hdataseq'_uniq β y hy with ⟨heq, _⟩ | ⟨_, rfl⟩
      · exact (mem_irreflM _ (heq ▸ hβ)).elim
      · rfl
  -- Verify `IsShelahIterM (succOrdM α) Q'`:
  have hSh' : IsShelahIterM (succOrdM α) Q' := by
    refine ⟨hsα_ord, fun j hj => ?_, fun j₁ j₂ hj₁ hm => ?_, ?_, fun β hβ he1 => ?_, fun j hj p => ?_⟩
    · rw [hPseq'_eq]
      rcases mem_succOrdM.mp hj with rfl | hlt
      · rw [hPseq'_app_top]; exact mem_insertM.mpr (Or.inl rfl)
      · rw [hPseq'_app_lt j hlt]; exact mem_insertM.mpr (Or.inr (hQ.1.2.1 j hlt))
    · rw [hPseq'_eq] at hm ⊢
      rcases hPseq'_uniq j₁ j₂ hm with ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩
      · exact hPseq'_app_top.symm
      · exact (hPseq'_app_lt j₁ hlt).symm
    · rw [heseq'_eq]; exact heseq'_fn
    · rw [heseq'_eq] at he1; rw [hPseq'_eq, hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with rfl | hβα
      · rw [heseq'_app_top] at he1; exact (one_ne_empty he1.symm).elim
      · rw [heseq'_app_lt β hβα] at he1
        rw [hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα]
        exact hQ.1.2.2.2.2.1 β hβα he1
    · rw [hPseq'_eq, heseq'_eq, hdataseq'_eq]
      rcases mem_succOrdM.mp hj with rfl | hjlt
      · rw [hPseq'_app_top]
        dsimp only [Pnext]
        rw [mem_sepM (def1_cohenTopPred (Pseq ⬝ₘ α) α)]
        constructor
        · rintro ⟨hpf, hrα, htop⟩
          refine ⟨hpf, fun β hβ => ?_⟩
          have hβs : β ∈ₘ succOrdM α := domM_sub_of_finPartFunsM hpf β hβ
          rcases mem_succOrdM.mp hβs with rfl | hβα
          · rw [heseq'_app_top]
            exact ⟨fun _ => htop hβ, fun h1 => (one_ne_empty h1.symm).elim⟩
          · rw [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα]
            have hβr : β ∈ₘ domM (restrictSet p α) := by
              rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hβ, hβα⟩
            have hcoords := ((hQ.1.2.2.2.2.2 α (mem_succOrdM.mpr (Or.inl rfl)) (restrictSet p α)).mp hrα).2 β hβr
            have happ : (restrictSet p α ⬝ₘ β) = (p ⬝ₘ β) := appM_restrictSet hpf hβ hβα
            have hrr := restrictSet_ord_eq_of_lt hα_ord hpf hβα
            refine ⟨fun h0 => happ ▸ hcoords.1 h0, fun h1 => ?_⟩
            have hv := hcoords.2 h1
            dsimp only [ValidSBCoordM] at hv ⊢
            rwa [happ, hrr] at hv
        · rintro ⟨hpf, hcoords⟩
          refine ⟨hpf, ?_, fun hαd => (hcoords α hαd).1 heseq'_app_top⟩
          refine (hQ.1.2.2.2.2.2 α (mem_succOrdM.mpr (Or.inl rfl)) (restrictSet p α)).mpr
            ⟨restrictSet_mem_finPartFunsM_of_sub hpf (subM_refl α), fun β hβr => ?_⟩
          rw [domM_restrictSet hpf] at hβr
          rcases mem_interM.mp hβr with ⟨hβp, hβα⟩
          have hc := hcoords β hβp
          rw [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα] at hc
          have happ : (restrictSet p α ⬝ₘ β) = (p ⬝ₘ β) := appM_restrictSet hpf hβp hβα
          have hrr := restrictSet_ord_eq_of_lt hα_ord hpf hβα
          refine ⟨fun h0 => happ.symm ▸ hc.1 h0, fun h1 => ?_⟩
          have hv := hc.2 h1
          dsimp only [ValidSBCoordM] at hv ⊢
          rw [happ, hrr]; exact hv
      · rw [hPseq'_app_lt j hjlt, hQ.1.2.2.2.2.2 j hjlt p]
        constructor
        · rintro ⟨hpf, hc⟩
          refine ⟨hpf, fun β hβ => ?_⟩
          have hβj : β ∈ₘ j := domM_sub_of_finPartFunsM hpf β hβ
          have hβα : β ∈ₘ α := by
            rcases mem_succOrdM.mp hjlt with rfl | hlt
            · exact hβj
            · exact hα_ord.1 j hlt β hβj
          have h1 := hc β hβ
          rwa [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα]
        · rintro ⟨hpf, hc⟩
          refine ⟨hpf, fun β hβ => ?_⟩
          have hβj : β ∈ₘ j := domM_sub_of_finPartFunsM hpf β hβ
          have hβα : β ∈ₘ α := by
            rcases mem_succOrdM.mp hjlt with rfl | hlt
            · exact hβj
            · exact hα_ord.1 j hlt β hβj
          have h1 := hc β hβ
          rwa [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα] at h1
  -- Verify `IsCleanShelahIterM (succOrdM α) Q'`:
  have hCl' : IsCleanShelahIterM (succOrdM α) Q' := by
    refine ⟨hSh', fun r hr => ?_, fun β hβ => ?_, fun r hr => ?_, fun β hβ he0 => ?_, fun β hβ he1 => ?_, ?_⟩
    · rw [hPseq'_eq] at hr ⊢
      rcases mem_insertM.mp hr with rfl | hm
      · exact ⟨succOrdM α, mem_succOrdM.mpr (Or.inl rfl), by rw [hPseq'_app_top]⟩
      · rcases hQ.2.1 r hm with ⟨j, hj, rfl⟩
        exact ⟨j, mem_succOrdM.mpr (Or.inr hj), by rw [hPseq'_app_lt j hj]⟩
    · rw [hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with rfl | hβα
      · rw [hdataseq'_app_top]; exact mem_insertM.mpr (Or.inl rfl)
      · rw [hdataseq'_app_lt β hβα]; exact mem_insertM.mpr (Or.inr (hQ.2.2.1 β hβα))
    · rw [hdataseq'_eq] at hr ⊢
      rcases mem_insertM.mp hr with rfl | hm
      · exact ⟨α, mem_succOrdM.mpr (Or.inl rfl), by rw [hdataseq'_app_top]⟩
      · rcases hQ.2.2.2.1 r hm with ⟨β, hβα, rfl⟩
        exact ⟨β, mem_succOrdM.mpr (Or.inr hβα), by rw [hdataseq'_app_lt β hβα]⟩
    · rw [heseq'_eq] at he0; rw [hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with rfl | hβα
      · exact hdataseq'_app_top
      · rw [heseq'_app_lt β hβα] at he0; rw [hdataseq'_app_lt β hβα]; exact hQ.2.2.2.2.1 β hβα he0
    · rw [heseq'_eq] at he1; rw [hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with rfl | hβα
      · rw [heseq'_app_top] at he1; exact (one_ne_empty he1.symm).elim
      · rw [heseq'_app_lt β hβα] at he1; rw [hdataseq'_app_lt β hβα]; exact hQ.2.2.2.2.2.1 β hβα he1
    · rw [hPseq'_eq, heseq'_eq, hdataseq'_eq]; rfl
  refine ⟨hCl', ?_, by rw [heseq'_eq]; exact heseq'_app_top⟩
  dsimp only [plePrelim]
  rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM, hPseq'_eq, heseq'_eq, hdataseq'_eq]
  exact ⟨fun z hz => mem_succOrdM.mpr (Or.inr hz),
    fun z hz => mem_insertM.mpr (Or.inr hz),
    fun z hz => mem_insertM.mpr (Or.inr hz),
    fun z hz => mem_insertM.mpr (Or.inr hz)⟩

lemma def1_sbTopPred (Pα data α : M) :
    Def1 M (fun p => restrictSet p α ∈ₘ Pα ∧ (α ∈ₘ domM p → ValidSBCoordM Pα data p α)) := by
  have c1 : Def1 M (fun p => restrictSet p α ∈ₘ Pα) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_restrictSet α) (Def1.mem_const Pα)
  have c2a : Def1 M (fun p => α ∈ₘ domM p) := by
    have h2 : Definable M (fun xs : Fin 2 → M => domM (xs 0) = xs 1 ∧ α ∈ₘ xs 1) :=
      Definable.and defFn1_domM ((Def1.of_def2_left α Def2.mem).reindex (fun _ : Fin 1 => 1))
    exact (Definable.ex h2).iff_of_equiv fun xs =>
      ⟨fun ⟨d, h1, h2⟩ => by have h1' : domM (xs 0) = d := h1; dsimp only; rw [h1']; exact h2,
       fun h => ⟨domM (xs 0), rfl, h⟩⟩
  have c2b : Def1 M (fun p => ValidSBCoordM Pα data p α) := by
    have h4 : Definable M (fun xs : Fin 4 → M => xs 1 = Pα ∧ xs 2 = data ∧ xs 3 = α ∧ ValidSBCoordM (xs 1) (xs 2) (xs 0) (xs 3)) :=
      ((Def1.eq_const Pα).reindex (fun _ : Fin 1 => 1)).and
        (((Def1.eq_const data).reindex (fun _ : Fin 1 => 2)).and
          (((Def1.eq_const α).reindex (fun _ : Fin 1 => 3)).and
            (def4_validSBCoordM.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 3))))
    exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, c, h1, h2, h3, hv⟩ => by
         have h1' : a = Pα := h1; have h2' : b = data := h2; have h3' : c = α := h3
         dsimp only; rwa [← h1', ← h2', ← h3'],
       fun hv => ⟨Pα, data, α, rfl, rfl, rfl, hv⟩⟩
  exact c1.and (c2a.imp c2b)

/-- One-step square-bracket extension of a clean iteration `(α, Q)` with stage data `data`. -/
noncomputable def iterExtendSB (α Q data : M) : M :=
  let Pnext := sepM (finPartFunsM (succOrdM α)) (def1_sbTopPred (iterPseq Q ⬝ₘ α) data α)
  packIter (insertM (opairM (succOrdM α) Pnext) (iterPseq Q))
    (insertM (opairM α (natToM M 1)) (iterEseq Q))
    (insertM (opairM α data) (iterDseq Q))

lemma iter_extend_sb {α Q data : M} (hQ : IsCleanShelahIterM α Q)
    (hSB : IsSBStageDataM (iterPseq Q ⬝ₘ α) α data)
    (hH_sub : sbH data ⊆ₘ prodM (prodM (subLe2M (succCardM (omegaM M))) (subLe2M (succCardM (omegaM M))))
      (powersetM (prodM α α)))
    (hpack : data = packSBData (sbD data) (sbE1 data) (sbE2 data) (sbTheta data) (sbN data) (sbH data) (sbR data))
    (hN_card : ∀ u : M, u ∈ₘ subLe2M (succCardM (omegaM M)) → CardLeM (sbN data ⬝ₘ u) (succCardM (omegaM M))) :
    let Q' := iterExtendSB α Q data
    IsCleanShelahIterM (succOrdM α) Q' ∧
    plePrelim (opairM (succOrdM α) Q') (opairM α Q) ∧
    (iterEseq Q' ⬝ₘ α) = natToM M 1 ∧
    (iterDseq Q' ⬝ₘ α) = data := by
  set Pseq := iterPseq Q
  set eseq := iterEseq Q
  set dataseq := iterDseq Q
  set Pnext := sepM (finPartFunsM (succOrdM α)) (def1_sbTopPred (Pseq ⬝ₘ α) data α)
  set Pseq' := insertM (opairM (succOrdM α) Pnext) Pseq
  set eseq' := insertM (opairM α (natToM M 1)) eseq
  set dataseq' := insertM (opairM α data) dataseq
  set Q' := iterExtendSB α Q data
  have hα_ord : IsOrdinalM α := hQ.1.1
  have hsα_ord : IsOrdinalM (succOrdM α) := isOrdinalM_succ hα_ord
  have hPseq'_eq : iterPseq Q' = Pseq' := by dsimp only [Q', iterExtendSB]; exact iterPseq_pack _ _ _
  have heseq'_eq : iterEseq Q' = eseq' := by dsimp only [Q', iterExtendSB]; exact iterEseq_pack _ _ _
  have hdataseq'_eq : iterDseq Q' = dataseq' := by dsimp only [Q', iterExtendSB]; exact iterDseq_pack _ _ _
  have hPseq'_uniq : ∀ j y : M, opairM j y ∈ₘ Pseq' →
      (j = succOrdM α ∧ y = Pnext) ∨ (j ∈ₘ succOrdM α ∧ y = (Pseq ⬝ₘ j)) := fun j y hm => by
    rcases mem_insertM.mp hm with heq | hmem
    · rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rcases hQ.2.1 _ hmem with ⟨j', hj', heq⟩
      rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inr ⟨hj', rfl⟩
  have hPseq'_app_top : (Pseq' ⬝ₘ succOrdM α) = Pnext :=
    appM_eq_of_unique (mem_insertM.mpr (Or.inl rfl)) fun y hy => by
      rcases hPseq'_uniq _ y hy with ⟨_, rfl⟩ | ⟨hlt, _⟩
      · rfl
      · exact (mem_irreflM _ hlt).elim
  have hPseq'_app_lt : ∀ j : M, j ∈ₘ succOrdM α → (Pseq' ⬝ₘ j) = (Pseq ⬝ₘ j) := fun j hj =>
    appM_eq_of_unique (mem_insertM.mpr (Or.inr (hQ.1.2.1 j hj))) fun y hy => by
      rcases hPseq'_uniq j y hy with ⟨heq, _⟩ | ⟨_, rfl⟩
      · exact (mem_irreflM _ (heq ▸ hj)).elim
      · rfl
  have heseq'_fn : IsFuncM eseq' (succOrdM α) (natToM M 2) := by
    refine ⟨fun r hr => ?_, fun β hβ => ?_⟩
    · rcases mem_insertM.mp hr with rfl | hmem
      · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), mem_succOrdM.mpr (Or.inl rfl)⟩
      · rcases mem_prodM.mp (hQ.1.2.2.2.1.1 r hmem) with ⟨β, hβ, v, hv, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hβ), hv⟩
    · rcases mem_succOrdM.mp hβ with rfl | hβα
      · refine ⟨natToM M 1, mem_succOrdM.mpr (Or.inl rfl), mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
        rcases mem_insertM.mp hy with heq | hmem
        · exact (opairM_inj heq).2
        · exact (mem_irreflM _ (opairM_mem_prodM.mp (hQ.1.2.2.2.1.1 _ hmem)).1).elim
      · refine ⟨eseq ⬝ₘ β, appM_mem hQ.1.2.2.2.1 hβα,
          mem_insertM.mpr (Or.inr (opairM_appM_mem hQ.1.2.2.2.1 hβα)), fun y hy => ?_⟩
        rcases mem_insertM.mp hy with heq | hmem
        · exact (mem_irreflM α ((opairM_inj heq).1 ▸ hβα)).elim
        · exact (appM_eq_of_mem hQ.1.2.2.2.1 hmem).symm
  have heseq'_app_top : (eseq' ⬝ₘ α) = natToM M 1 :=
    appM_eq_of_mem heseq'_fn (mem_insertM.mpr (Or.inl rfl))
  have heseq'_app_lt : ∀ β : M, β ∈ₘ α → (eseq' ⬝ₘ β) = (eseq ⬝ₘ β) := fun β hβ =>
    appM_eq_of_mem heseq'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hQ.1.2.2.2.1 hβ)))
  have hdataseq'_uniq : ∀ β y : M, opairM β y ∈ₘ dataseq' →
      (β = α ∧ y = data) ∨ (β ∈ₘ α ∧ y = (dataseq ⬝ₘ β)) := fun β y hm => by
    rcases mem_insertM.mp hm with heq | hmem
    · rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rcases hQ.2.2.2.1 _ hmem with ⟨β', hβ', heq⟩
      rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inr ⟨hβ', rfl⟩
  have hdataseq'_app_top : (dataseq' ⬝ₘ α) = data :=
    appM_eq_of_unique (mem_insertM.mpr (Or.inl rfl)) fun y hy => by
      rcases hdataseq'_uniq _ y hy with ⟨_, rfl⟩ | ⟨hlt, _⟩
      · rfl
      · exact (mem_irreflM _ hlt).elim
  have hdataseq'_app_lt : ∀ β : M, β ∈ₘ α → (dataseq' ⬝ₘ β) = (dataseq ⬝ₘ β) := fun β hβ =>
    appM_eq_of_unique (mem_insertM.mpr (Or.inr (hQ.2.2.1 β hβ))) fun y hy => by
      rcases hdataseq'_uniq β y hy with ⟨heq, _⟩ | ⟨_, rfl⟩
      · exact (mem_irreflM _ (heq ▸ hβ)).elim
      · rfl
  have hSh' : IsShelahIterM (succOrdM α) Q' := by
    refine ⟨hsα_ord, fun j hj => ?_, fun j₁ j₂ hj₁ hm => ?_, ?_, fun β hβ he1 => ?_, fun j hj p => ?_⟩
    · rw [hPseq'_eq]
      rcases mem_succOrdM.mp hj with rfl | hlt
      · rw [hPseq'_app_top]; exact mem_insertM.mpr (Or.inl rfl)
      · rw [hPseq'_app_lt j hlt]; exact mem_insertM.mpr (Or.inr (hQ.1.2.1 j hlt))
    · rw [hPseq'_eq] at hm ⊢
      rcases hPseq'_uniq j₁ j₂ hm with ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩
      · exact hPseq'_app_top.symm
      · exact (hPseq'_app_lt j₁ hlt).symm
    · rw [heseq'_eq]; exact heseq'_fn
    · rw [heseq'_eq] at he1; rw [hPseq'_eq, hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with hβα_eq | hβα
      · rw [hβα_eq, hPseq'_app_lt α (mem_succOrdM.mpr (Or.inl rfl)), hdataseq'_app_top]; exact hSB
      · rw [heseq'_app_lt β hβα] at he1
        rw [hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα]
        exact hQ.1.2.2.2.2.1 β hβα he1
    · rw [hPseq'_eq, heseq'_eq, hdataseq'_eq]
      rcases mem_succOrdM.mp hj with rfl | hjlt
      · rw [hPseq'_app_top]
        dsimp only [Pnext]
        rw [mem_sepM (def1_sbTopPred (Pseq ⬝ₘ α) data α)]
        constructor
        · rintro ⟨hpf, hrα, htop⟩
          refine ⟨hpf, fun β hβ => ?_⟩
          have hβs : β ∈ₘ succOrdM α := domM_sub_of_finPartFunsM hpf β hβ
          rcases mem_succOrdM.mp hβs with hβα_eq | hβα
          · rw [hβα_eq, heseq'_app_top, hPseq'_app_lt α (mem_succOrdM.mpr (Or.inl rfl)), hdataseq'_app_top]
            exact ⟨fun h0 => (one_ne_empty h0).elim, fun _ => htop (hβα_eq ▸ hβ)⟩
          · rw [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα]
            have hβr : β ∈ₘ domM (restrictSet p α) := by
              rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hβ, hβα⟩
            have hcoords := ((hQ.1.2.2.2.2.2 α (mem_succOrdM.mpr (Or.inl rfl)) (restrictSet p α)).mp hrα).2 β hβr
            have happ : (restrictSet p α ⬝ₘ β) = (p ⬝ₘ β) := appM_restrictSet hpf hβ hβα
            have hrr := restrictSet_ord_eq_of_lt hα_ord hpf hβα
            refine ⟨fun h0 => happ ▸ hcoords.1 h0, fun h1 => ?_⟩
            have hv := hcoords.2 h1
            dsimp only [ValidSBCoordM] at hv ⊢
            rwa [happ, hrr] at hv
        · rintro ⟨hpf, hcoords⟩
          refine ⟨hpf, ?_, fun hαd => ?_⟩
          · refine (hQ.1.2.2.2.2.2 α (mem_succOrdM.mpr (Or.inl rfl)) (restrictSet p α)).mpr
              ⟨restrictSet_mem_finPartFunsM_of_sub hpf (subM_refl α), fun β hβr => ?_⟩
            rw [domM_restrictSet hpf] at hβr
            rcases mem_interM.mp hβr with ⟨hβp, hβα⟩
            have hc := hcoords β hβp
            rw [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα] at hc
            have happ : (restrictSet p α ⬝ₘ β) = (p ⬝ₘ β) := appM_restrictSet hpf hβp hβα
            have hrr := restrictSet_ord_eq_of_lt hα_ord hpf hβα
            refine ⟨fun h0 => happ.symm ▸ hc.1 h0, fun h1 => ?_⟩
            have hv := hc.2 h1
            dsimp only [ValidSBCoordM] at hv ⊢
            rw [happ, hrr]; exact hv
          · have hc := (hcoords α hαd).2 heseq'_app_top
            rwa [hPseq'_app_lt α (mem_succOrdM.mpr (Or.inl rfl)), hdataseq'_app_top] at hc
      · rw [hPseq'_app_lt j hjlt, hQ.1.2.2.2.2.2 j hjlt p]
        constructor
        · rintro ⟨hpf, hc⟩
          refine ⟨hpf, fun β hβ => ?_⟩
          have hβj : β ∈ₘ j := domM_sub_of_finPartFunsM hpf β hβ
          have hβα : β ∈ₘ α := by
            rcases mem_succOrdM.mp hjlt with rfl | hlt
            · exact hβj
            · exact hα_ord.1 j hlt β hβj
          have h1 := hc β hβ
          rwa [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα]
        · rintro ⟨hpf, hc⟩
          refine ⟨hpf, fun β hβ => ?_⟩
          have hβj : β ∈ₘ j := domM_sub_of_finPartFunsM hpf β hβ
          have hβα : β ∈ₘ α := by
            rcases mem_succOrdM.mp hjlt with rfl | hlt
            · exact hβj
            · exact hα_ord.1 j hlt β hβj
          have h1 := hc β hβ
          rwa [heseq'_app_lt β hβα, hPseq'_app_lt β (mem_succOrdM.mpr (Or.inr hβα)), hdataseq'_app_lt β hβα] at h1
  have hCl' : IsCleanShelahIterM (succOrdM α) Q' := by
    refine ⟨hSh', fun r hr => ?_, fun β hβ => ?_, fun r hr => ?_, fun β hβ he0 => ?_, fun β hβ he1 => ?_, ?_⟩
    · rw [hPseq'_eq] at hr ⊢
      rcases mem_insertM.mp hr with rfl | hm
      · exact ⟨succOrdM α, mem_succOrdM.mpr (Or.inl rfl), by rw [hPseq'_app_top]⟩
      · rcases hQ.2.1 r hm with ⟨j, hj, rfl⟩
        exact ⟨j, mem_succOrdM.mpr (Or.inr hj), by rw [hPseq'_app_lt j hj]⟩
    · rw [hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with rfl | hβα
      · rw [hdataseq'_app_top]; exact mem_insertM.mpr (Or.inl rfl)
      · rw [hdataseq'_app_lt β hβα]; exact mem_insertM.mpr (Or.inr (hQ.2.2.1 β hβα))
    · rw [hdataseq'_eq] at hr ⊢
      rcases mem_insertM.mp hr with rfl | hm
      · exact ⟨α, mem_succOrdM.mpr (Or.inl rfl), by rw [hdataseq'_app_top]⟩
      · rcases hQ.2.2.2.1 r hm with ⟨β, hβα, rfl⟩
        exact ⟨β, mem_succOrdM.mpr (Or.inr hβα), by rw [hdataseq'_app_lt β hβα]⟩
    · rw [heseq'_eq] at he0; rw [hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with rfl | hβα
      · rw [heseq'_app_top] at he0; exact (one_ne_empty he0).elim
      · rw [heseq'_app_lt β hβα] at he0; rw [hdataseq'_app_lt β hβα]; exact hQ.2.2.2.2.1 β hβα he0
    · rw [heseq'_eq] at he1; rw [hdataseq'_eq]
      rcases mem_succOrdM.mp hβ with rfl | hβα
      · rw [hdataseq'_app_top]; exact ⟨hH_sub, hpack, hN_card⟩
      · rw [heseq'_app_lt β hβα] at he1; rw [hdataseq'_app_lt β hβα]; exact hQ.2.2.2.2.2.1 β hβα he1
    · rw [hPseq'_eq, heseq'_eq, hdataseq'_eq]; rfl
  refine ⟨hCl', ?_, by rw [heseq'_eq]; exact heseq'_app_top, by rw [hdataseq'_eq]; exact hdataseq'_app_top⟩
  dsimp only [plePrelim]
  rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM, hPseq'_eq, heseq'_eq, hdataseq'_eq]
  exact ⟨fun z hz => mem_succOrdM.mpr (Or.inr hz),
    fun z hz => mem_insertM.mpr (Or.inr hz),
    fun z hz => mem_insertM.mpr (Or.inr hz),
    fun z hz => mem_insertM.mpr (Or.inr hz)⟩

/-! ### 3. Union of a Nonempty `plePrelim`-Chain of Clean Iterations (`iter_union_chain`) -/

lemma defFn1_iterPseq_snd : DefFn1 M (fun r => iterPseq (sndM r)) :=
  (DefFn1.comp defFn1_sndM defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_iterEseq_snd : DefFn1 M (fun r => iterEseq (sndM r)) :=
  (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_iterDseq_snd : DefFn1 M (fun r => iterDseq (sndM r)) :=
  (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_iterPtop : DefFn1 M (fun r => iterPseq (sndM r) ⬝ₘ fstM r) :=
  DefFn1.comp2 defFn1_iterPseq_snd defFn1_fstM defFn2_appM

/-- Canonical limit-union of a set `C` of clean iterations when `α* = ⋃_{r ∈ C} fstM r` is not
attained in `C`. -/
noncomputable def iterUnionLimit (C : M) : M :=
  let αstar := sUnionM (imageM C defFn1_fstM)
  let Pseq_lt := sUnionM (imageM C defFn1_iterPseq_snd)
  let Ptop := sUnionM (imageM C defFn1_iterPtop)
  let eseq := sUnionM (imageM C defFn1_iterEseq_snd)
  let dataseq := sUnionM (imageM C defFn1_iterDseq_snd)
  packIter (insertM (opairM αstar Ptop) Pseq_lt) eseq dataseq

private lemma fin_sub_chain_bound {C A : M}
    (hC_ne : ∃ r : M, r ∈ₘ C)
    (hC_ord : ∀ r : M, r ∈ₘ C → IsOrdinalM (fstM r))
    (hA_fin : IsFiniteM A)
    (hA_sub : ∀ β : M, β ∈ₘ A → ∃ r : M, r ∈ₘ C ∧ β ∈ₘ fstM r) :
    ∃ r : M, r ∈ₘ C ∧ A ⊆ₘ fstM r := by
  have hP : Def1 M (fun n => ∀ A' : M, CardEqM A' n →
      (∀ β : M, β ∈ₘ A' → ∃ r : M, r ∈ₘ C ∧ β ∈ₘ fstM r) → ∃ r : M, r ∈ₘ C ∧ A' ⊆ₘ fstM r) := by
    -- Build via `ord_ind` / `omegaM_ind`: express directly in `n`
    have hmem_fst : Def2 M (fun β r => β ∈ₘ fstM r) := by
      have h3 : Definable M (fun ys : Fin 3 → M => fstM (ys 1) = ys 2 ∧ ys 0 ∈ₘ ys 2) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and (Definable.mem 0 2)
      exact (Definable.ex h3).iff_of_equiv fun ys =>
        ⟨fun ⟨a, h1, h2⟩ => by have h1' : fstM (ys 1) = a := h1; dsimp only; rw [h1']; exact h2,
         fun h => ⟨fstM (ys 1), rfl, h⟩⟩
    have hsub_fst : Def2 M (fun A' r => A' ⊆ₘ fstM r) := by
      have h3 : Definable M (fun ys : Fin 3 → M => fstM (ys 1) = ys 2 ∧ ys 0 ⊆ₘ ys 2) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2))
      exact (Definable.ex h3).iff_of_equiv fun ys =>
        ⟨fun ⟨a, h1, h2⟩ => by have h1' : fstM (ys 1) = a := h1; dsimp only; rw [h1']; exact h2,
         fun h => ⟨fstM (ys 1), rfl, h⟩⟩
    -- 0=n, 1=A'
    have hceq : Def2 M (fun A' n => CardEqM A' n) := by
      have h4 : Definable M (fun ys : Fin 4 → M => cardM (ys 0) = ys 2 ∧ cardM (ys 1) = ys 3 ∧ ys 2 = ys 3) :=
        (defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and (Definable.eq 2 3))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun ys =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by
           have h1' : cardM (ys 0) = a := h1; have h2' : cardM (ys 1) = b := h2
           exact cardM_eq_iff.mp (by rw [h1', h2']; exact h3),
         fun h => ⟨cardM (ys 0), cardM (ys 1), rfl, rfl, cardM_eq_iff.mpr h⟩⟩
    have hhyp : Def1 M (fun A' => ∀ β : M, β ∈ₘ A' → ∃ r : M, r ∈ₘ C ∧ β ∈ₘ fstM r) :=
      Definable.all ((Definable.mem 1 0).imp (Definable.ex (((Def1.mem_const C).reindex (fun _ : Fin 1 => 2)).and
        (hmem_fst.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))))
    have hconc : Def1 M (fun A' => ∃ r : M, r ∈ₘ C ∧ A' ⊆ₘ fstM r) :=
      Definable.ex (((Def1.mem_const C).reindex (fun _ : Fin 1 => 1)).and hsub_fst)
    exact Definable.all ((hceq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0)).imp
      ((hhyp.reindex (fun _ : Fin 1 => 1)).imp (hconc.reindex (fun _ : Fin 1 => 1))))
  obtain ⟨n, hnω, hAn⟩ := hA_fin
  refine omegaM_ind hP (fun A' hA0 _ => ?_) (fun k hk ih A' hAk hsub' => ?_) n hnω A hAn hA_sub
  · obtain ⟨r₀, hr₀⟩ := hC_ne
    refine ⟨r₀, hr₀, fun z hz => ?_⟩
    obtain ⟨f, hf⟩ := hA0
    exact (notMem_emptyM _ (appM_mem hf.1.1 hz)).elim
  · obtain ⟨f, hf⟩ := hAk
    have hkf : k ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inl rfl)
    obtain ⟨a₀, ha₀A, hfa₀⟩ := hf.2 k hkf
    let A₁ := A' \ₘ singM a₀
    have hA₁_fn_ran : ∀ z : M, z ∈ₘ A₁ → (f ⬝ₘ z) ∈ₘ k := fun z hz => by
      have hfs : (f ⬝ₘ z) ∈ₘ succOrdM k := appM_mem hf.1.1 (mem_sdiffM.mp hz).1
      rcases mem_succOrdM.mp hfs with heq | hlt
      · exfalso
        have hza : z = a₀ := hf.1.2 z (mem_sdiffM.mp hz).1 a₀ ha₀A (heq.trans hfa₀.symm)
        exact (mem_sdiffM.mp hz).2 (mem_singM.mpr hza)
      · exact hlt
    have hA₁_eq' : CardEqM A₁ k := by
      let g := mkFuncM A₁ (DefFn2.fix_left defFn2_appM f)
      have hg_fn : IsFuncM g A₁ k := isFuncM_mkFuncM (DefFn2.fix_left defFn2_appM f) hA₁_fn_ran
      refine ⟨g, ⟨hg_fn, fun x hx y hy heq => ?_⟩, fun y hy => ?_⟩
      · rw [appM_mkFuncM _ hA₁_fn_ran hx, appM_mkFuncM _ hA₁_fn_ran hy] at heq
        exact hf.1.2 x (mem_sdiffM.mp hx).1 y (mem_sdiffM.mp hy).1 heq
      · obtain ⟨x, hxA, hfx⟩ := hf.2 y (mem_succOrdM.mpr (Or.inr hy))
        have hxne : x ≠ a₀ := fun he => mem_irreflM k (hfx.symm.trans (he ▸ hfa₀) ▸ hy)
        have hx1 : x ∈ₘ A₁ := mem_sdiffM.mpr ⟨hxA, fun hs => hxne (mem_singM.mp hs)⟩
        exact ⟨x, hx1, (appM_mkFuncM _ hA₁_fn_ran hx1).trans hfx⟩
    obtain ⟨r₁, hr₁C, hr₁sub⟩ := ih A₁ hA₁_eq' fun β hβ => hsub' β (mem_sdiffM.mp hβ).1
    obtain ⟨r₂, hr₂C, ha₀r₂⟩ := hsub' a₀ ha₀A
    rcases ord_trichotomy (hC_ord r₁ hr₁C) (hC_ord r₂ hr₂C) with hlt | heq | hgt
    · refine ⟨r₂, hr₂C, fun z hz => ?_⟩
      by_cases hza : z = a₀
      · exact hza ▸ ha₀r₂
      · exact (hC_ord r₂ hr₂C).1 _ hlt z (hr₁sub z (mem_sdiffM.mpr ⟨hz, fun hs => hza (mem_singM.mp hs)⟩))
    · refine ⟨r₂, hr₂C, fun z hz => ?_⟩
      by_cases hza : z = a₀
      · exact hza ▸ ha₀r₂
      · exact heq ▸ hr₁sub z (mem_sdiffM.mpr ⟨hz, fun hs => hza (mem_singM.mp hs)⟩)
    · refine ⟨r₁, hr₁C, fun z hz => ?_⟩
      by_cases hza : z = a₀
      · exact (hC_ord r₁ hr₁C).1 _ hgt z (hza ▸ ha₀r₂)
      · exact hr₁sub z (mem_sdiffM.mpr ⟨hz, fun hs => hza (mem_singM.mp hs)⟩)

/-- **Clean Chain Union (`iter_union_chain`)**: every nonempty `plePrelim`-comparable set `C` of
clean iterations has a clean upper bound `(α*, QS)` with `α* = ⋃_{r ∈ C} fstM r`. -/
theorem iter_union_chain {C : M}
    (hC_ne : ∃ r : M, r ∈ₘ C)
    (hC_cl : ∀ r : M, r ∈ₘ C → ∃ α Q : M, r = opairM α Q ∧ IsCleanShelahIterM α Q)
    (hC_ch : ∀ r₁ r₂ : M, r₁ ∈ₘ C → r₂ ∈ₘ C → plePrelim r₁ r₂ ∨ plePrelim r₂ r₁) :
    let αstar := sUnionM (imageM C defFn1_fstM)
    ∃ Qstar : M, IsCleanShelahIterM αstar Qstar ∧
      ∀ r : M, r ∈ₘ C → plePrelim (opairM αstar Qstar) r := by
  set αstar := sUnionM (imageM C defFn1_fstM)
  have hC_ord : ∀ r : M, r ∈ₘ C → IsOrdinalM (fstM r) := fun r hr => by
    rcases hC_cl r hr with ⟨α, Q, rfl, hQ⟩; rw [fstM_opairM]; exact hQ.1.1
  have hαstar_ord : IsOrdinalM αstar := by
    apply isOrdinalM_sUnion
    intro a ha
    rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hr, rfl⟩
    exact hC_ord r hr
  have hfst_sub : ∀ r : M, r ∈ₘ C → fstM r ⊆ₘ αstar := fun r hr z hz =>
    mem_sUnionM.mpr ⟨fstM r, (mem_imageM defFn1_fstM).mpr ⟨r, hr, rfl⟩, hz⟩
  by_cases hatt : ∃ r : M, r ∈ₘ C ∧ fstM r = αstar
  · -- Case A: maximum length `αstar` is attained by some `r₀ = opairM αstar Q₀ ∈ C`!
    obtain ⟨r₀, hr₀C, hr₀len⟩ := hatt
    rcases hC_cl r₀ hr₀C with ⟨α₀, Q₀, rfl, hQ₀⟩
    rw [fstM_opairM] at hr₀len
    have hQ₀' : IsCleanShelahIterM αstar Q₀ := hr₀len ▸ hQ₀
    refine ⟨Q₀, hQ₀', fun r hr => ?_⟩
    rcases hC_cl r hr with ⟨α, Q, rfl, hQ⟩
    rcases hC_ch (opairM α₀ Q₀) (opairM α Q) hr₀C hr with hge | hle
    · rwa [hr₀len] at hge
    · have hsub1 : α₀ ⊆ₘ α := by simpa [plePrelim] using hle.1
      have hsub2 : α ⊆ₘ α₀ := by
        have h1 := hfst_sub (opairM α Q) hr
        rw [fstM_opairM, ← hr₀len] at h1; exact h1
      have hαeq : α = α₀ := extM fun z => ⟨fun h => hsub2 z h, fun h => hsub1 z h⟩
      subst hαeq
      have hQeq : Q₀ = Q := plePrelim_eq_of_len_eq hQ₀ hQ hle
      subst hQeq
      rw [hr₀len]; exact plePrelim_refl _
  · -- Case B: `∀ r ∈ C, fstM r ∈ₘ αstar`, so `αstar` is a limit ordinal and `iterUnionLimit C` works!
    have hfst_lt : ∀ r : M, r ∈ₘ C → fstM r ∈ₘ αstar := fun r hr => by
      rcases (ord_sub_iff (hC_ord r hr) hαstar_ord).mp (hfst_sub r hr) with hlt | heq
      · exact hlt
      · exact (hatt ⟨r, hr, heq⟩).elim
    set Pseq_lt := sUnionM (imageM C defFn1_iterPseq_snd)
    set Ptop := sUnionM (imageM C defFn1_iterPtop)
    set PseqS := insertM (opairM αstar Ptop) Pseq_lt
    set eseqS := sUnionM (imageM C defFn1_iterEseq_snd)
    set dataseqS := sUnionM (imageM C defFn1_iterDseq_snd)
    set QS := iterUnionLimit C
    have hPseqS_eq : iterPseq QS = PseqS := by dsimp only [QS, iterUnionLimit]; exact iterPseq_pack _ _ _
    have heseqS_eq : iterEseq QS = eseqS := by dsimp only [QS, iterUnionLimit]; exact iterEseq_pack _ _ _
    have hdataseqS_eq : iterDseq QS = dataseqS := by dsimp only [QS, iterUnionLimit]; exact iterDseq_pack _ _ _
    -- Helper: if `r₁, r₂ ∈ C` both cover `j` (or `β`), they agree!
    have hP_agree : ∀ r₁ r₂ j : M, r₁ ∈ₘ C → r₂ ∈ₘ C →
        j ∈ₘ succOrdM (fstM r₁) → j ∈ₘ succOrdM (fstM r₂) →
        (iterPseq (sndM r₁) ⬝ₘ j) = (iterPseq (sndM r₂) ⬝ₘ j) := fun r₁ r₂ j hr₁ hr₂ hj₁ hj₂ => by
      rcases hC_cl r₁ hr₁ with ⟨α₁, Q₁, rfl, hQ₁⟩
      rcases hC_cl r₂ hr₂ with ⟨α₂, Q₂, rfl, hQ₂⟩
      rw [fstM_opairM] at hj₁ hj₂; rw [sndM_opairM, sndM_opairM]
      rcases hC_ch _ _ hr₁ hr₂ with h12 | h21
      · exact (plePrelim_app hQ₂ hQ₁ h12).2.1 j hj₂
      · exact ((plePrelim_app hQ₁ hQ₂ h21).2.1 j hj₁).symm
    have hED_agree : ∀ r₁ r₂ β : M, r₁ ∈ₘ C → r₂ ∈ₘ C →
        β ∈ₘ fstM r₁ → β ∈ₘ fstM r₂ →
        (iterEseq (sndM r₁) ⬝ₘ β) = (iterEseq (sndM r₂) ⬝ₘ β) ∧
        (iterDseq (sndM r₁) ⬝ₘ β) = (iterDseq (sndM r₂) ⬝ₘ β) := fun r₁ r₂ β hr₁ hr₂ hβ₁ hβ₂ => by
      rcases hC_cl r₁ hr₁ with ⟨α₁, Q₁, rfl, hQ₁⟩
      rcases hC_cl r₂ hr₂ with ⟨α₂, Q₂, rfl, hQ₂⟩
      rw [fstM_opairM] at hβ₁ hβ₂; rw [sndM_opairM, sndM_opairM]
      rcases hC_ch _ _ hr₁ hr₂ with h12 | h21
      · exact (plePrelim_app hQ₂ hQ₁ h12).2.2 β hβ₂
      · have h := (plePrelim_app hQ₁ hQ₂ h21).2.2 β hβ₁; exact ⟨h.1.symm, h.2.symm⟩
    -- Uniqueness & application for `PseqS`:
    have hPseqS_uniq : ∀ j y : M, opairM j y ∈ₘ PseqS →
        (j = αstar ∧ y = Ptop) ∨ (∃ r : M, r ∈ₘ C ∧ j ∈ₘ succOrdM (fstM r) ∧ y = (iterPseq (sndM r) ⬝ₘ j)) := fun j y hm => by
      rcases mem_insertM.mp hm with heq | hlt
      · rcases opairM_inj heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · rcases mem_sUnionM.mp hlt with ⟨Ps, hPs, hmem⟩
        rcases (mem_imageM defFn1_iterPseq_snd).mp hPs with ⟨r, hrC, rfl⟩
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [sndM_opairM] at hmem
        rcases hQ.2.1 _ hmem with ⟨j', hj', heq⟩
        rcases opairM_inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨opairM α Q, hrC, by rw [fstM_opairM]; exact hj', by rw [sndM_opairM]⟩
    have hPseqS_app_top : (PseqS ⬝ₘ αstar) = Ptop :=
      appM_eq_of_unique (mem_insertM.mpr (Or.inl rfl)) fun y hy => by
        rcases hPseqS_uniq _ y hy with ⟨_, rfl⟩ | ⟨r, hrC, hjr, _⟩
        · rfl
        · exfalso
          have h1 := hfst_lt r hrC
          rcases mem_succOrdM.mp hjr with heq | hlt
          · exact mem_irreflM _ (heq ▸ h1)
          · exact mem_irreflM _ (hαstar_ord.1 _ h1 _ hlt)
    have hPseqS_app_lt : ∀ r j : M, r ∈ₘ C → j ∈ₘ succOrdM (fstM r) →
        (PseqS ⬝ₘ j) = (iterPseq (sndM r) ⬝ₘ j) := fun r j hrC hjr => by
      rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
      rw [fstM_opairM] at hjr; rw [sndM_opairM]
      have hmem : opairM j (iterPseq Q ⬝ₘ j) ∈ₘ PseqS :=
        mem_insertM.mpr (Or.inr (mem_sUnionM.mpr ⟨iterPseq Q,
          (mem_imageM defFn1_iterPseq_snd).mpr ⟨opairM α Q, hrC, by rw [sndM_opairM]⟩, hQ.1.2.1 j hjr⟩))
      refine appM_eq_of_unique hmem fun y hy => ?_
      rcases hPseqS_uniq j y hy with ⟨rfl, _⟩ | ⟨r₂, hr₂C, hj₂, rfl⟩
      · exfalso
        have h1 := hfst_lt (opairM α Q) hrC; rw [fstM_opairM] at h1
        rcases mem_succOrdM.mp hjr with heq | hlt
        · exact mem_irreflM _ (heq ▸ h1)
        · exact mem_irreflM _ (hαstar_ord.1 _ h1 _ hlt)
      · simpa [sndM_opairM] using (hP_agree (opairM α Q) r₂ j hrC hr₂C (by rw [fstM_opairM]; exact hjr) hj₂).symm
    -- `eseqS` is a function `αstar → 2`:
    have heseqS_fn : IsFuncM eseqS αstar (natToM M 2) := by
      refine ⟨fun z hz => ?_, fun β hβ => ?_⟩
      · rcases mem_sUnionM.mp hz with ⟨es, hes, hzm⟩
        rcases (mem_imageM defFn1_iterEseq_snd).mp hes with ⟨r, hrC, rfl⟩
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [sndM_opairM] at hzm
        rcases mem_prodM.mp (hQ.1.2.2.2.1.1 z hzm) with ⟨β, hβα, v, hv, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hfst_sub (opairM α Q) hrC β (by rw [fstM_opairM]; exact hβα), hv⟩
      · rcases mem_sUnionM.mp hβ with ⟨a, ha, hβa⟩
        rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [fstM_opairM] at hβa
        refine ⟨iterEseq Q ⬝ₘ β, appM_mem hQ.1.2.2.2.1 hβa,
          mem_sUnionM.mpr ⟨iterEseq Q, (mem_imageM defFn1_iterEseq_snd).mpr ⟨opairM α Q, hrC, by rw [sndM_opairM]⟩,
            opairM_appM_mem hQ.1.2.2.2.1 hβa⟩, fun y hy => ?_⟩
        rcases mem_sUnionM.mp hy with ⟨es₂, hes₂, hym⟩
        rcases (mem_imageM defFn1_iterEseq_snd).mp hes₂ with ⟨r₂, hr₂C, rfl⟩
        rcases hC_cl r₂ hr₂C with ⟨α₂, Q₂, rfl, hQ₂⟩
        rw [sndM_opairM] at hym
        have hβ₂ : β ∈ₘ α₂ := (opairM_mem_prodM.mp (hQ₂.1.2.2.2.1.1 _ hym)).1
        have hy₂ : y = (iterEseq Q₂ ⬝ₘ β) := (appM_eq_of_mem hQ₂.1.2.2.2.1 hym).symm
        rw [hy₂]
        simpa [sndM_opairM] using (hED_agree (opairM α Q) (opairM α₂ Q₂) β hrC hr₂C (by rw [fstM_opairM]; exact hβa) (by rw [fstM_opairM]; exact hβ₂)).1.symm
    have heseqS_app : ∀ r β : M, r ∈ₘ C → β ∈ₘ fstM r → (eseqS ⬝ₘ β) = (iterEseq (sndM r) ⬝ₘ β) := fun r β hrC hβr => by
      rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
      rw [fstM_opairM] at hβr; rw [sndM_opairM]
      exact appM_eq_of_mem heseqS_fn (mem_sUnionM.mpr ⟨iterEseq Q,
        (mem_imageM defFn1_iterEseq_snd).mpr ⟨opairM α Q, hrC, by rw [sndM_opairM]⟩,
        opairM_appM_mem hQ.1.2.2.2.1 hβr⟩)
    -- `dataseqS` lookup:
    have hdataseqS_app : ∀ r β : M, r ∈ₘ C → β ∈ₘ fstM r → (dataseqS ⬝ₘ β) = (iterDseq (sndM r) ⬝ₘ β) := fun r β hrC hβr => by
      rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
      rw [fstM_opairM] at hβr; rw [sndM_opairM]
      have hmem : opairM β (iterDseq Q ⬝ₘ β) ∈ₘ dataseqS :=
        mem_sUnionM.mpr ⟨iterDseq Q, (mem_imageM defFn1_iterDseq_snd).mpr ⟨opairM α Q, hrC, by rw [sndM_opairM]⟩, hQ.2.2.1 β hβr⟩
      refine appM_eq_of_unique hmem fun y hy => ?_
      rcases mem_sUnionM.mp hy with ⟨ds₂, hds₂, hym⟩
      rcases (mem_imageM defFn1_iterDseq_snd).mp hds₂ with ⟨r₂, hr₂C, rfl⟩
      rcases hC_cl r₂ hr₂C with ⟨α₂, Q₂, rfl, hQ₂⟩
      rw [sndM_opairM] at hym
      rcases hQ₂.2.2.2.1 _ hym with ⟨β', hβ', heq⟩
      rcases opairM_inj heq with ⟨rfl, rfl⟩
      simpa [sndM_opairM] using (hED_agree (opairM α Q) (opairM α₂ Q₂) β hrC hr₂C (by rw [fstM_opairM]; exact hβr) (by rw [fstM_opairM]; exact hβ')).2.symm
    -- Verify `IsShelahIterM αstar QS`:
    have hShS : IsShelahIterM αstar QS := by
      refine ⟨hαstar_ord, fun j hj => ?_, fun j₁ j₂ hj₁ hm => ?_, ?_, fun β hβ he1 => ?_, fun j hj p => ?_⟩
      · rw [hPseqS_eq]
        rcases mem_succOrdM.mp hj with rfl | hjlt
        · rw [hPseqS_app_top]; exact mem_insertM.mpr (Or.inl rfl)
        · rcases mem_sUnionM.mp hjlt with ⟨a, ha, hja⟩
          rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
          rw [hPseqS_app_lt r j hrC (mem_succOrdM.mpr (Or.inr hja))]
          rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
          rw [fstM_opairM] at hja; rw [sndM_opairM]
          exact mem_insertM.mpr (Or.inr (mem_sUnionM.mpr ⟨iterPseq Q,
            (mem_imageM defFn1_iterPseq_snd).mpr ⟨opairM α Q, hrC, by rw [sndM_opairM]⟩,
            hQ.1.2.1 j (mem_succOrdM.mpr (Or.inr hja))⟩))
      · rw [hPseqS_eq] at hm ⊢
        rcases hPseqS_uniq j₁ j₂ hm with ⟨rfl, rfl⟩ | ⟨r, hrC, hjr, rfl⟩
        · exact hPseqS_app_top.symm
        · exact (hPseqS_app_lt r j₁ hrC hjr).symm
      · rw [heseqS_eq]; exact heseqS_fn
      · rw [heseqS_eq] at he1; rw [hPseqS_eq, hdataseqS_eq]
        rcases mem_sUnionM.mp hβ with ⟨a, ha, hβa⟩
        rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
        rw [heseqS_app r β hrC hβa] at he1
        rw [hPseqS_app_lt r β hrC (mem_succOrdM.mpr (Or.inr hβa)), hdataseqS_app r β hrC hβa]
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [fstM_opairM] at hβa; rw [sndM_opairM] at he1 ⊢
        exact hQ.1.2.2.2.2.1 β hβa he1
      · rw [hPseqS_eq, heseqS_eq, hdataseqS_eq]
        rcases mem_succOrdM.mp hj with rfl | hjlt
        · rw [hPseqS_app_top]
          constructor
          · intro hp
            rcases mem_sUnionM.mp hp with ⟨Pt, hPt, hpPt⟩
            rcases (mem_imageM defFn1_iterPtop).mp hPt with ⟨r, hrC, rfl⟩
            rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
            rw [fstM_opairM, sndM_opairM] at hpPt
            rcases (hQ.1.2.2.2.2.2 α (mem_succOrdM.mpr (Or.inl rfl)) p).mp hpPt with ⟨hpf, hc⟩
            refine ⟨finPartFunsM_mono (by simpa using hfst_sub (opairM α Q) hrC) hpf, fun β hβ => ?_⟩
            have hβα : β ∈ₘ α := domM_sub_of_finPartFunsM hpf β hβ
            have := hc β hβ
            rwa [heseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα),
                 hPseqS_app_lt (opairM α Q) β hrC (by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inr hβα)),
                 hdataseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα), sndM_opairM]
          · rintro ⟨hpf, hc⟩
            have hdom_bd : ∀ β : M, β ∈ₘ domM p → ∃ r : M, r ∈ₘ C ∧ β ∈ₘ fstM r := fun β hβ => by
              rcases mem_sUnionM.mp (domM_sub_of_finPartFunsM hpf β hβ) with ⟨a, ha, hβa⟩
              rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
              exact ⟨r, hrC, hβa⟩
            obtain ⟨r, hrC, hdomr⟩ := fin_sub_chain_bound hC_ne hC_ord (domM_isFiniteM_of_finPartFunsM hpf) hdom_bd
            rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
            rw [fstM_opairM] at hdomr
            have hpf_α : p ∈ₘ finPartFunsM α := by
              rcases mem_finPartFunsM.mp hpf with ⟨hsub, hfin, hpf'⟩
              refine mem_finPartFunsM.mpr ⟨fun z hz => ?_, hfin, hpf'⟩
              rcases mem_prodM.mp (hsub z hz) with ⟨β, _, v, hv, rfl⟩
              exact opairM_mem_prodM.mpr ⟨hdomr β (mem_domM.mpr ⟨v, hz⟩), hv⟩
            have hp_Q : p ∈ₘ (iterPseq Q ⬝ₘ α) := by
              refine (hQ.1.2.2.2.2.2 α (mem_succOrdM.mpr (Or.inl rfl)) p).mpr ⟨hpf_α, fun β hβ => ?_⟩
              have hβα : β ∈ₘ α := hdomr β hβ
              have := hc β hβ
              rwa [heseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα),
                   hPseqS_app_lt (opairM α Q) β hrC (by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inr hβα)),
                   hdataseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα), sndM_opairM] at this
            exact mem_sUnionM.mpr ⟨iterPseq Q ⬝ₘ α,
              (mem_imageM defFn1_iterPtop).mpr ⟨opairM α Q, hrC, by rw [fstM_opairM, sndM_opairM]⟩, hp_Q⟩
        · rcases mem_sUnionM.mp hjlt with ⟨a, ha, hja⟩
          rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
          rw [hPseqS_app_lt r j hrC (mem_succOrdM.mpr (Or.inr hja))]
          rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
          rw [fstM_opairM] at hja; rw [sndM_opairM]
          rw [hQ.1.2.2.2.2.2 j (mem_succOrdM.mpr (Or.inr hja)) p]
          constructor
          · rintro ⟨hpf, hc⟩
            refine ⟨hpf, fun β hβ => ?_⟩
            have hβα : β ∈ₘ α := hQ.1.1.1 j hja β (domM_sub_of_finPartFunsM hpf β hβ)
            have h1 := hc β hβ
            rwa [heseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα),
                 hPseqS_app_lt (opairM α Q) β hrC (by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inr hβα)),
                 hdataseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα), sndM_opairM]
          · rintro ⟨hpf, hc⟩
            refine ⟨hpf, fun β hβ => ?_⟩
            have hβα : β ∈ₘ α := hQ.1.1.1 j hja β (domM_sub_of_finPartFunsM hpf β hβ)
            have h1 := hc β hβ
            rwa [heseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα),
                 hPseqS_app_lt (opairM α Q) β hrC (by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inr hβα)),
                 hdataseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα), sndM_opairM] at h1
    -- Verify `IsCleanShelahIterM αstar QS`:
    have hClS : IsCleanShelahIterM αstar QS := by
      refine ⟨hShS, fun z hz => ?_, fun β hβ => ?_, fun z hz => ?_, fun β hβ he0 => ?_, fun β hβ he1 => ?_, ?_⟩
      · rw [hPseqS_eq] at hz ⊢
        rcases mem_insertM.mp hz with rfl | hlt
        · exact ⟨αstar, mem_succOrdM.mpr (Or.inl rfl), by rw [hPseqS_app_top]⟩
        · rcases mem_sUnionM.mp hlt with ⟨Ps, hPs, hzm⟩
          rcases (mem_imageM defFn1_iterPseq_snd).mp hPs with ⟨r, hrC, rfl⟩
          rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
          rw [sndM_opairM] at hzm
          rcases hQ.2.1 z hzm with ⟨j, hj, rfl⟩
          have hj_lt : j ∈ₘ αstar := by
            have h1 := hfst_lt (opairM α Q) hrC; rw [fstM_opairM] at h1
            rcases mem_succOrdM.mp hj with rfl | hlt'
            · exact h1
            · exact hαstar_ord.1 α h1 j hlt'
          exact ⟨j, mem_succOrdM.mpr (Or.inr hj_lt), by
            rw [hPseqS_app_lt (opairM α Q) j hrC (by rw [fstM_opairM]; exact hj), sndM_opairM]⟩
      · rw [hdataseqS_eq]
        rcases mem_sUnionM.mp hβ with ⟨a, ha, hβa⟩
        rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
        rw [hdataseqS_app r β hrC hβa]
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [fstM_opairM] at hβa; rw [sndM_opairM]
        exact mem_sUnionM.mpr ⟨iterDseq Q, (mem_imageM defFn1_iterDseq_snd).mpr ⟨opairM α Q, hrC, by rw [sndM_opairM]⟩,
          hQ.2.2.1 β hβa⟩
      · rw [hdataseqS_eq] at hz ⊢
        rcases mem_sUnionM.mp hz with ⟨ds, hds, hzm⟩
        rcases (mem_imageM defFn1_iterDseq_snd).mp hds with ⟨r, hrC, rfl⟩
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [sndM_opairM] at hzm
        rcases hQ.2.2.2.1 z hzm with ⟨β, hβα, rfl⟩
        exact ⟨β, hfst_sub (opairM α Q) hrC β (by rw [fstM_opairM]; exact hβα), by
          rw [hdataseqS_app (opairM α Q) β hrC (by rw [fstM_opairM]; exact hβα), sndM_opairM]⟩
      · rw [heseqS_eq] at he0; rw [hdataseqS_eq]
        rcases mem_sUnionM.mp hβ with ⟨a, ha, hβa⟩
        rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
        rw [heseqS_app r β hrC hβa] at he0
        rw [hdataseqS_app r β hrC hβa]
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [fstM_opairM] at hβa; rw [sndM_opairM] at he0 ⊢
        exact hQ.2.2.2.2.1 β hβa he0
      · rw [heseqS_eq] at he1; rw [hdataseqS_eq]
        rcases mem_sUnionM.mp hβ with ⟨a, ha, hβa⟩
        rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
        rw [heseqS_app r β hrC hβa] at he1
        rw [hdataseqS_app r β hrC hβa]
        rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
        rw [fstM_opairM] at hβa; rw [sndM_opairM] at he1 ⊢
        exact hQ.2.2.2.2.2.1 β hβa he1
      · rw [hPseqS_eq, heseqS_eq, hdataseqS_eq]; rfl
    refine ⟨QS, hClS, fun r hrC => ?_⟩
    dsimp only [plePrelim]
    rw [fstM_opairM, sndM_opairM, hPseqS_eq, heseqS_eq, hdataseqS_eq]
    exact ⟨hfst_sub r hrC,
      fun z hz => mem_insertM.mpr (Or.inr (mem_sUnionM.mpr ⟨iterPseq (sndM r), (mem_imageM defFn1_iterPseq_snd).mpr ⟨r, hrC, rfl⟩, hz⟩)),
      fun z hz => mem_sUnionM.mpr ⟨iterEseq (sndM r), (mem_imageM defFn1_iterEseq_snd).mpr ⟨r, hrC, rfl⟩, hz⟩,
      fun z hz => mem_sUnionM.mpr ⟨iterDseq (sndM r), (mem_imageM defFn1_iterDseq_snd).mpr ⟨r, hrC, rfl⟩, hz⟩⟩

/-! ### 4. `κ`-Closure of `prelimPoset κ` and Density of Stages -/

/-- **`[Sh88]` §2 Claim 2.6 (`κ`-closure of `ℝ`)**: for strongly inaccessible `κ`,
`prelimPoset κ` is `κ`-closed. -/
theorem prelimPoset_kappaClosed {κ : M} (hκ_inacc : IsStronglyInaccessibleM κ) :
    IsKappaClosedM (prelimPoset hκ_inacc) κ := by
  refine ⟨hκ_inacc.1.1, fun γ s hγ_ord hγκ hs_fn hs_dec => ?_⟩
  by_cases hγ0 : γ = emptyM M
  · exact ⟨(prelimPoset hκ_inacc).one, (prelimPoset hκ_inacc).one_mem, fun α hα => (notMem_emptyM α (hγ0 ▸ hα)).elim⟩
  · have hγ_ne : ∃ i : M, i ∈ₘ γ := by
      by_contra h; apply hγ0; exact extM fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩
    let C := ranM s
    have hC_ne : ∃ r : M, r ∈ₘ C := by
      obtain ⟨i, hi⟩ := hγ_ne
      exact ⟨s ⬝ₘ i, mem_ranM.mpr ⟨i, opairM_appM_mem hs_fn hi⟩⟩
    have hC_cl : ∀ r : M, r ∈ₘ C → ∃ α Q : M, r = opairM α Q ∧ IsCleanShelahIterM α Q := fun r hr => by
      rcases mem_ranM.mp hr with ⟨i, hir⟩
      have hiγ : i ∈ₘ γ := (opairM_mem_prodM.mp (hs_fn.1 _ hir)).1
      have hrP : r ∈ₘ (prelimPoset hκ_inacc).P := appM_eq_of_mem hs_fn hir ▸ appM_mem hs_fn hiγ
      rcases (mem_prelimPoset_P hκ_inacc).mp hrP with ⟨α, Q, rfl, _, hcl⟩
      exact ⟨α, Q, rfl, hcl⟩
    have hC_ch : ∀ r₁ r₂ : M, r₁ ∈ₘ C → r₂ ∈ₘ C → plePrelim r₁ r₂ ∨ plePrelim r₂ r₁ := fun r₁ r₂ h1 h2 => by
      rcases mem_ranM.mp h1 with ⟨i₁, hi₁r⟩
      rcases mem_ranM.mp h2 with ⟨i₂, hi₂r⟩
      have hi₁ : i₁ ∈ₘ γ := (opairM_mem_prodM.mp (hs_fn.1 _ hi₁r)).1
      have hi₂ : i₂ ∈ₘ γ := (opairM_mem_prodM.mp (hs_fn.1 _ hi₂r)).1
      have hr₁ : r₁ = (s ⬝ₘ i₁) := (appM_eq_of_mem hs_fn hi₁r).symm
      have hr₂ : r₂ = (s ⬝ₘ i₂) := (appM_eq_of_mem hs_fn hi₂r).symm
      rw [hr₁, hr₂]
      rcases ord_trichotomy (isOrdinalM_mem hγ_ord hi₁) (isOrdinalM_mem hγ_ord hi₂) with hlt | heq | hgt
      · exact Or.inr ((ple_prelimPoset_iff hκ_inacc).mp (hs_dec i₁ i₂ hi₁ hi₂ hlt)).2.2
      · rw [heq]; exact Or.inl (plePrelim_refl _)
      · exact Or.inl ((ple_prelimPoset_iff hκ_inacc).mp (hs_dec i₂ i₁ hi₂ hi₁ hgt)).2.2
    obtain ⟨Qstar, hQstar_cl, hQstar_ge⟩ := iter_union_chain hC_ne hC_cl hC_ch
    set αstar := sUnionM (imageM C defFn1_fstM)
    -- Show `αstar ∈ₘ κ` by regularity of `κ`!
    have hlf_def : DefFn1 M (fun i => fstM (s ⬝ₘ i)) :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM s) defFn1_fstM
    have hlf_ran : ∀ i : M, i ∈ₘ γ → fstM (s ⬝ₘ i) ∈ₘ κ := fun i hi => by
      rcases (mem_prelimPoset_P hκ_inacc).mp (appM_mem hs_fn hi) with ⟨α, Q, heq, hακ, _⟩
      rw [heq, fstM_opairM]; exact hακ
    obtain ⟨δ, hδκ, hδbd⟩ := hκ_inacc.1.2 γ (mkFuncM γ hlf_def) hγκ (isFuncM_mkFuncM hlf_def hlf_ran)
    have hαstar_sub_δ : αstar ⊆ₘ δ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨a, ha, hza⟩
      rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
      rcases mem_ranM.mp hrC with ⟨i, hir⟩
      have hiγ : i ∈ₘ γ := (opairM_mem_prodM.mp (hs_fn.1 _ hir)).1
      have hre : r = (s ⬝ₘ i) := (appM_eq_of_mem hs_fn hir).symm
      have hlt : fstM r ∈ₘ δ := by
        have := hδbd i hiγ
        rwa [appM_mkFuncM hlf_def hlf_ran hiγ, ← hre] at this
      exact (isOrdinalM_mem hκ_inacc.1.1.1.1 hδκ).1 _ hlt z hza
    have hαstar_lt_κ : αstar ∈ₘ κ := by
      rcases (ord_sub_iff hQstar_cl.1.1 (isOrdinalM_mem hκ_inacc.1.1.1.1 hδκ)).mp hαstar_sub_δ with hlt | heq
      · exact hκ_inacc.1.1.1.1.1 δ hδκ αstar hlt
      · exact heq ▸ hδκ
    have hqP : opairM αstar Qstar ∈ₘ (prelimPoset hκ_inacc).P :=
      (mem_prelimPoset_P hκ_inacc).mpr ⟨αstar, Qstar, rfl, hαstar_lt_κ, hQstar_cl⟩
    refine ⟨opairM αstar Qstar, hqP, fun i hi => ?_⟩
    exact (ple_prelimPoset_iff hκ_inacc).mpr ⟨hqP, appM_mem hs_fn hi,
      hQstar_ge (s ⬝ₘ i) (mem_ranM.mpr ⟨i, opairM_appM_mem hs_fn hi⟩)⟩

/-- Density of lengths `< κ` in `prelimPoset κ`: for any `γ ∈ κ` and `r ∈ prelimPoset.P`,
there is an extension `r' ≤ r` with `γ ∈ fstM r'`. -/
theorem prelimPoset_dense_ge_ord {κ : M} (hκ_inacc : IsStronglyInaccessibleM κ)
    {γ r : M} (hγ : γ ∈ₘ κ) (hr : r ∈ₘ (prelimPoset hκ_inacc).P) :
    ∃ r' : M, r' ∈ₘ (prelimPoset hκ_inacc).P ∧ ple (prelimPoset hκ_inacc) r' r ∧ γ ∈ₘ fstM r' := by
  have hP : Def1 M (fun δ => δ ∈ₘ κ → ∀ r₀ : M, r₀ ∈ₘ (prelimPoset hκ_inacc).P →
      ∃ r' : M, r' ∈ₘ (prelimPoset hκ_inacc).P ∧ ple (prelimPoset hκ_inacc) r' r₀ ∧ δ ∈ₘ fstM r') := by
    have hmemF : Def2 M (fun δ r' => δ ∈ₘ fstM r') := by
      have h3 : Definable M (fun ys : Fin 3 → M => fstM (ys 1) = ys 2 ∧ ys 0 ∈ₘ ys 2) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and (Definable.mem 0 2)
      exact (Definable.ex h3).iff_of_equiv fun ys =>
        ⟨fun ⟨a, h1, h2⟩ => by have h1' : fstM (ys 1) = a := h1; dsimp only; rw [h1']; exact h2,
         fun h => ⟨fstM (ys 1), rfl, h⟩⟩
    exact (Def1.mem_const κ).imp (Definable.all (((Def1.mem_const (prelimPoset hκ_inacc).P).reindex (fun _ : Fin 1 => 1)).imp
      (Definable.ex (((Def1.mem_const (prelimPoset hκ_inacc).P).reindex (fun _ : Fin 1 => 2)).and
        (((def2_ple (prelimPoset hκ_inacc)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1)).and
          (hmemF.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)))))))
  refine ord_ind hP (fun δ hδ_ord ih hδκ r₀ hr₀ => ?_) γ (isOrdinalM_mem hκ_inacc.1.1.1.1 hγ) hγ r hr
  rcases ord_cases hδ_ord with rfl | ⟨η, hη_ord, rfl⟩ | hδ_lim
  · rcases (mem_prelimPoset_P hκ_inacc).mp hr₀ with ⟨α, Q, rfl, hακ, hQ⟩
    obtain ⟨hQ', hle', _⟩ := iter_extend_cohen hQ
    have hsακ : succOrdM α ∈ₘ κ := succOrdM_mem_of_infCardinal hκ_inacc.1.1 hακ
    have hr'P : opairM (succOrdM α) (iterExtendCohen α Q) ∈ₘ (prelimPoset hκ_inacc).P :=
      (mem_prelimPoset_P hκ_inacc).mpr ⟨succOrdM α, iterExtendCohen α Q, rfl, hsακ, hQ'⟩
    refine ⟨opairM (succOrdM α) (iterExtendCohen α Q), hr'P,
      (ple_prelimPoset_iff hκ_inacc).mpr ⟨hr'P, hr₀, hle'⟩, ?_⟩
    rw [fstM_opairM]
    rcases ord_trichotomy isOrdinalM_empty hQ.1.1 with hlt | heq | hgt
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
    · exact (notMem_emptyM _ hgt).elim
  · have hηκ : η ∈ₘ κ := hκ_inacc.1.1.1.1.1 _ hδκ η (mem_succOrdM.mpr (Or.inl rfl))
    obtain ⟨r₁, hr₁P, hle₁, hηr₁⟩ := ih η (mem_succOrdM.mpr (Or.inl rfl)) hηκ r₀ hr₀
    rcases (mem_prelimPoset_P hκ_inacc).mp hr₁P with ⟨α₁, Q₁, rfl, hα₁κ, hQ₁⟩
    rw [fstM_opairM] at hηr₁
    obtain ⟨hQ₂, hle₂, _⟩ := iter_extend_cohen hQ₁
    have hsα₁κ : succOrdM α₁ ∈ₘ κ := succOrdM_mem_of_infCardinal hκ_inacc.1.1 hα₁κ
    have hr₂P : opairM (succOrdM α₁) (iterExtendCohen α₁ Q₁) ∈ₘ (prelimPoset hκ_inacc).P :=
      (mem_prelimPoset_P hκ_inacc).mpr ⟨succOrdM α₁, iterExtendCohen α₁ Q₁, rfl, hsα₁κ, hQ₂⟩
    refine ⟨opairM (succOrdM α₁) (iterExtendCohen α₁ Q₁), hr₂P,
      (prelimPoset hκ_inacc).trans _ _ _ ((ple_prelimPoset_iff hκ_inacc).mpr ⟨hr₂P, hr₁P, hle₂⟩) hle₁, ?_⟩
    rw [fstM_opairM]
    have hsub := ord_succ_le_of_lt hη_ord hQ₁.1.1 hηr₁
    rcases (ord_sub_iff (isOrdinalM_succ hη_ord) hQ₁.1.1).mp hsub with hlt | heq
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
  · -- Limit `δ ∈ κ`: build a descending `δ`-sequence via `transfinite_rec` + `choiceM` + `prelimPoset_kappaClosed`, then extend once!
    set Pset := (prelimPoset hκ_inacc).P
    have hcl := prelimPoset_kappaClosed hκ_inacc
    obtain ⟨ch, _, hch_mem⟩ := choiceM (F := powersetM Pset \ₘ singM (emptyM M)) (fun A hA => by
      have hne : A ≠ emptyM M := fun h => (mem_sdiffM.mp hA).2 (mem_singM.mpr h)
      by_contra h
      exact hne (extM fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩))
    -- Definable candidate set `candSet f := {q ∈ Pset | (∀ ζ ∈ domM f, ple q (f ⬝ₘ ζ)) ∧ domM f ⊆ₘ fstM q}`
    have hcand_rel : Def2 M (fun f q => (∀ ζ : M, ζ ∈ₘ domM f → ple (prelimPoset hκ_inacc) q (f ⬝ₘ ζ)) ∧ domM f ⊆ₘ fstM q) := by
      have h1 : Def2 M (fun f q => ∀ ζ : M, ζ ∈ₘ domM f → ple (prelimPoset hκ_inacc) q (f ⬝ₘ ζ)) := by
        -- 0=f, 1=q, 2=ζ, 3=domM f, 4=f⬝ζ
        have hmemD : Definable M (fun ys : Fin 3 → M => ys 2 ∈ₘ domM (ys 0)) := by
          have h4 : Definable M (fun zs : Fin 4 → M => domM (zs 0) = zs 3 ∧ zs 2 ∈ₘ zs 3) :=
            (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and (Definable.mem 2 3)
          exact (Definable.ex h4).iff_of_equiv fun ys => ⟨fun ⟨d, h1, h2⟩ => h1 ▸ h2, fun h => ⟨domM (ys 0), rfl, h⟩⟩
        have hpleA : Definable M (fun ys : Fin 3 → M => ple (prelimPoset hκ_inacc) (ys 1) (ys 0 ⬝ₘ ys 2)) := by
          have h4 : Definable M (fun zs : Fin 4 → M => (zs 0 ⬝ₘ zs 2) = zs 3 ∧ ple (prelimPoset hκ_inacc) (zs 1) (zs 3)) :=
            (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
              ((def2_ple (prelimPoset hκ_inacc)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3))
          exact (Definable.ex h4).iff_of_equiv fun ys => ⟨fun ⟨v, h1, h2⟩ => h1 ▸ h2, fun h => ⟨ys 0 ⬝ₘ ys 2, rfl, h⟩⟩
        exact Definable.all (hmemD.imp hpleA)
      have h2 : Def2 M (fun f q => domM f ⊆ₘ fstM q) := by
        have h4 : Definable M (fun ys : Fin 4 → M => domM (ys 0) = ys 2 ∧ fstM (ys 1) = ys 3 ∧ ys 2 ⊆ₘ ys 3) :=
          (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
              (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))
        exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : domM (xs 0) = a := h1; have h2' : fstM (xs 1) = b := h2; dsimp only; rw [h1', h2']; exact h3,
           fun h => ⟨domM (xs 0), fstM (xs 1), rfl, rfl, h⟩⟩
      exact h1.and h2
    let candSet : M → M := fun f => sepM Pset (Def1.of_def2_left f hcand_rel)
    have hcand_def : DefFn1 M candSet := by
      have h3 : Def3 M (fun f y q => q ∈ₘ y ↔ q ∈ₘ Pset ∧ ((∀ ζ : M, ζ ∈ₘ domM f → ple (prelimPoset hκ_inacc) q (f ⬝ₘ ζ)) ∧ domM f ⊆ₘ fstM q)) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const Pset)).and (Def3.of_def2_02 hcand_rel))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun f y =>
        ⟨fun h => extM fun q => (mem_sepM (Def1.of_def2_left f hcand_rel)).trans (h q).symm,
         fun h q => by rw [← h]; exact mem_sepM (Def1.of_def2_left f hcand_rel)⟩
    let stepFn : M → M := fun f =>
      open Classical in
      if domM f = emptyM M then r₀
      else if candSet f = emptyM M then r₀
      else ch ⬝ₘ candSet f
    have hstep_def : DefFn1 M stepFn := by
      have hc0 : Def1 M (fun f => domM f = emptyM M) := Def1.comp_fn defFn1_domM (Def1.eq_const (emptyM M))
      have hc1 : Def1 M (fun f => candSet f = emptyM M) := Def1.comp_fn hcand_def (Def1.eq_const (emptyM M))
      have hch_c : DefFn1 M (fun f => ch ⬝ₘ candSet f) := DefFn1.comp hcand_def (DefFn2.fix_left defFn2_appM ch)
      exact (((Def2.of_def1_left hc0).and (Def2.of_def1_right (Def1.eq_const r₀))).or
        (((Def2.of_def1_left (hc0.not.and hc1)).and (Def2.of_def1_right (Def1.eq_const r₀))).or
          ((Def2.of_def1_left (hc0.not.and hc1.not)).and hch_c))).iff_of_equiv fun f y => by
        dsimp only [stepFn]
        by_cases h0 : domM f = emptyM M
        · simp [h0, eq_comm]
        · by_cases h1 : candSet f = emptyM M
          · simp [h0, h1, eq_comm]
          · simp [h0, h1, eq_comm]
    obtain ⟨seq, _, hseq_rf, hseq_eq⟩ := transfinite_rec hstep_def δ hδ_ord
    -- Prove by `ord_ind` on `ξ < δ`: `(seq ⬝ₘ ξ) ∈ₘ Pset`, `(∀ ζ ∈ ξ, ple (seq ⬝ₘ ξ) (seq ⬝ₘ ζ))`, `ξ ⊆ₘ fstM (seq ⬝ₘ ξ)`!
    have hI_def : Def1 M (fun ξ => ξ ∈ₘ δ →
        (seq ⬝ₘ ξ) ∈ₘ Pset ∧
        (∀ ζ : M, ζ ∈ₘ ξ → ple (prelimPoset hκ_inacc) (seq ⬝ₘ ξ) (seq ⬝ₘ ζ)) ∧
        ξ ⊆ₘ fstM (seq ⬝ₘ ξ)) := by
      have c1 : Def1 M (fun ξ => (seq ⬝ₘ ξ) ∈ₘ Pset) :=
        Def1.comp_fn (DefFn2.fix_left defFn2_appM seq) (Def1.mem_const Pset)
      have c2 : Def1 M (fun ξ => ∀ ζ : M, ζ ∈ₘ ξ → ple (prelimPoset hκ_inacc) (seq ⬝ₘ ξ) (seq ⬝ₘ ζ)) := by
        have h4 : Definable M (fun ys : Fin 4 → M => (seq ⬝ₘ ys 0) = ys 2 ∧ (seq ⬝ₘ ys 1) = ys 3 ∧ ple (prelimPoset hκ_inacc) (ys 2) (ys 3)) :=
          ((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            (((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
              ((def2_ple (prelimPoset hκ_inacc)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))
        have hpl := (Definable.ex (Definable.ex h4)).iff_of_equiv
          (Q := fun ys : Fin 2 → M => ple (prelimPoset hκ_inacc) (seq ⬝ₘ ys 0) (seq ⬝ₘ ys 1)) fun ys =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : (seq ⬝ₘ ys 0) = a := h1; have h2' : (seq ⬝ₘ ys 1) = b := h2; rw [h1', h2']; exact h3,
           fun h => ⟨seq ⬝ₘ ys 0, seq ⬝ₘ ys 1, rfl, rfl, h⟩⟩
        exact Definable.all ((Definable.mem 1 0).imp hpl)
      have c3 : Def1 M (fun ξ => ξ ⊆ₘ fstM (seq ⬝ₘ ξ)) := by
        have h2 : Definable M (fun ys : Fin 2 → M => fstM (seq ⬝ₘ ys 0) = ys 1 ∧ ys 0 ⊆ₘ ys 1) :=
          Definable.and (DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM) def2_subM
        exact (Definable.ex h2).iff_of_equiv fun xs =>
          ⟨fun ⟨a, h1, h2⟩ => by have h1' : fstM (seq ⬝ₘ xs 0) = a := h1; dsimp only; rw [h1']; exact h2,
           fun h => ⟨fstM (seq ⬝ₘ xs 0), rfl, h⟩⟩
      exact (Def1.mem_const δ).imp (c1.and (c2.and c3))
    have hdom_res : ∀ ξ : M, ξ ⊆ₘ δ → domM (restrictM seq ξ) = ξ := fun ξ hξ_sub => by
      have hrf := isFuncM_restrict hseq_rf hξ_sub
      exact extM fun a => by
        rw [mem_domM]
        exact ⟨fun ⟨b, hab⟩ => (opairM_mem_prodM.mp (hrf.1 _ hab)).1,
          fun ha => ⟨restrictM seq ξ ⬝ₘ a, opairM_appM_mem hrf ha⟩⟩
    have hI_all : ∀ ξ : M, IsOrdinalM ξ → ξ ∈ₘ δ →
        (seq ⬝ₘ ξ) ∈ₘ Pset ∧
        (∀ ζ : M, ζ ∈ₘ ξ → ple (prelimPoset hκ_inacc) (seq ⬝ₘ ξ) (seq ⬝ₘ ζ)) ∧
        ξ ⊆ₘ fstM (seq ⬝ₘ ξ) := ord_ind hI_def fun ξ hξ_ord ihξ hξδ => by
      have hξ_sub : ξ ⊆ₘ δ := hδ_ord.1 ξ hξδ
      have hres_dom : domM (restrictM seq ξ) = ξ := hdom_res ξ hξ_sub
      have hres_app : ∀ ζ : M, ζ ∈ₘ ξ → (restrictM seq ξ ⬝ₘ ζ) = (seq ⬝ₘ ζ) := fun ζ hζ =>
        appM_restrict hseq_rf hξ_sub hζ
      by_cases hξ0 : ξ = emptyM M
      · rw [hseq_eq ξ hξδ]
        dsimp only [stepFn]
        rw [hres_dom, hξ0]
        simp only [↓reduceIte]
        exact ⟨hr₀, fun ζ hζ => (notMem_emptyM ζ hζ).elim, emptyM_sub _⟩
      · -- `ξ > 0`: show `candSet (restrictM seq ξ)` is nonempty!
        have hres_fn : IsFuncM (restrictM seq ξ) ξ Pset := by
          have hrf := isFuncM_restrict hseq_rf hξ_sub
          refine ⟨fun z hz => ?_, fun ζ hζ => ?_⟩
          · rcases mem_prodM.mp (hrf.1 z hz) with ⟨ζ, hζ, v, _, rfl⟩
            have hv : v = (seq ⬝ₘ ζ) := (appM_eq_of_mem hrf hz).symm.trans (hres_app ζ hζ)
            exact opairM_mem_prodM.mpr ⟨hζ, hv ▸ (ihξ ζ hζ (hξ_sub ζ hζ)).1⟩
          · obtain ⟨v, _, hζv, huniq⟩ := hrf.2 ζ hζ
            have hv : v = (seq ⬝ₘ ζ) := (appM_eq_of_mem hrf hζv).symm.trans (hres_app ζ hζ)
            exact ⟨v, hv ▸ (ihξ ζ hζ (hξ_sub ζ hζ)).1, hζv, huniq⟩
        have hres_dec : ∀ α β : M, α ∈ₘ ξ → β ∈ₘ ξ → α ∈ₘ β →
            ple (prelimPoset hκ_inacc) (restrictM seq ξ ⬝ₘ β) (restrictM seq ξ ⬝ₘ α) := fun α β hα hβ hlt => by
          rw [hres_app β hβ, hres_app α hα]
          exact (ihξ β hβ (hξ_sub β hβ)).2.1 α hlt
        have hξκ : ξ ∈ₘ κ := hκ_inacc.1.1.1.1.1 δ hδκ ξ hξδ
        obtain ⟨q₀, hq₀P, hq₀le⟩ := hcl.2 ξ (restrictM seq ξ) hξ_ord hξκ hres_fn hres_dec
        obtain ⟨q₁, hq₁P, hq₁q₀, hξq₁⟩ := ih ξ hξδ hξκ q₀ hq₀P
        have hq₁_cand : q₁ ∈ₘ candSet (restrictM seq ξ) := by
          dsimp only [candSet]
          rw [mem_sepM, hres_dom]
          refine ⟨hq₁P, fun ζ hζ => ?_, ?_⟩
          · exact (prelimPoset hκ_inacc).trans _ _ _ hq₁q₀ (hq₀le ζ hζ)
          · rcases (mem_prelimPoset_P hκ_inacc).mp hq₁P with ⟨α₁, Q₁, rfl, _, hQ₁⟩
            rw [fstM_opairM] at hξq₁ ⊢
            exact hQ₁.1.1.1 ξ hξq₁
        have hcand_ne : candSet (restrictM seq ξ) ≠ emptyM M := fun h => notMem_emptyM q₁ (h ▸ hq₁_cand)
        have hcand_in : candSet (restrictM seq ξ) ∈ₘ (powersetM Pset \ₘ singM (emptyM M)) :=
          mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => hcand_ne (mem_singM.mp h)⟩
        have hpick : (ch ⬝ₘ candSet (restrictM seq ξ)) ∈ₘ candSet (restrictM seq ξ) := hch_mem _ hcand_in
        rw [hseq_eq ξ hξδ]
        dsimp only [stepFn]
        simp only [hres_dom, hξ0, hcand_ne, ↓reduceIte]
        have hp' := (mem_sepM (Def1.of_def2_left (restrictM seq ξ) hcand_rel)).mp hpick
        rw [hres_dom] at hp'
        refine ⟨hp'.1, fun ζ hζ => ?_, hp'.2.2⟩
        have h1 := hp'.2.1 ζ hζ
        rwa [hres_app ζ hζ] at h1
    -- Now `seq : δ → Pset` is descending of length `δ ∈ κ`!
    have hseq_fn : IsFuncM seq δ Pset := by
      refine ⟨fun z hz => ?_, fun ξ hξ => ?_⟩
      · rcases mem_prodM.mp (hseq_rf.1 z hz) with ⟨ξ, hξ, v, _, rfl⟩
        have hv : v = (seq ⬝ₘ ξ) := (appM_eq_of_mem hseq_rf hz).symm
        exact opairM_mem_prodM.mpr ⟨hξ, hv ▸ (hI_all ξ (isOrdinalM_mem hδ_ord hξ) hξ).1⟩
      · obtain ⟨v, _, hξv, huniq⟩ := hseq_rf.2 ξ hξ
        have hv : v = (seq ⬝ₘ ξ) := (appM_eq_of_mem hseq_rf hξv).symm
        exact ⟨v, hv ▸ (hI_all ξ (isOrdinalM_mem hδ_ord hξ) hξ).1, hξv, huniq⟩
    have hseq_dec : ∀ α β : M, α ∈ₘ δ → β ∈ₘ δ → α ∈ₘ β →
        ple (prelimPoset hκ_inacc) (seq ⬝ₘ β) (seq ⬝ₘ α) := fun α β _ hβ hlt =>
      (hI_all β (isOrdinalM_mem hδ_ord hβ) hβ).2.1 α hlt
    obtain ⟨q, hqP, hqle⟩ := hcl.2 δ seq hδ_ord hδκ hseq_fn hseq_dec
    have h0δ : emptyM M ∈ₘ δ := by
      obtain ⟨a, ha⟩ := hδ_lim.2.1
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem hδ_ord ha) with hlt | heq | hgt
      · exact hδ_ord.1 a ha _ hlt
      · exact heq ▸ ha
      · exact (notMem_emptyM _ hgt).elim
    have hq_le_r0 : ple (prelimPoset hκ_inacc) q r₀ := by
      have h1 := hqle (emptyM M) h0δ
      have hseq0 : (seq ⬝ₘ emptyM M) = r₀ := by
        rw [hseq_eq (emptyM M) h0δ]
        dsimp only [stepFn]
        simp only [hdom_res (emptyM M) (emptyM_sub δ), ↓reduceIte]
      rwa [hseq0] at h1
    have hδ_sub_q : δ ⊆ₘ fstM q := fun ξ hξ => by
      obtain ⟨η, hηδ, hξη⟩ := hδ_lim.2.2 ξ hξ
      have h1 := (hI_all η (isOrdinalM_mem hδ_ord hηδ) hηδ).2.2 ξ hξη
      exact ((ple_prelimPoset_iff hκ_inacc).mp (hqle η hηδ)).2.2.1 ξ h1
    rcases (mem_prelimPoset_P hκ_inacc).mp hqP with ⟨α, Q, rfl, hακ, hQ⟩
    rw [fstM_opairM] at hδ_sub_q
    obtain ⟨hQ', hle', _⟩ := iter_extend_cohen hQ
    have hsακ : succOrdM α ∈ₘ κ := succOrdM_mem_of_infCardinal hκ_inacc.1.1 hακ
    have hr'P : opairM (succOrdM α) (iterExtendCohen α Q) ∈ₘ (prelimPoset hκ_inacc).P :=
      (mem_prelimPoset_P hκ_inacc).mpr ⟨succOrdM α, iterExtendCohen α Q, rfl, hsακ, hQ'⟩
    refine ⟨opairM (succOrdM α) (iterExtendCohen α Q), hr'P,
      (prelimPoset hκ_inacc).trans _ _ _ ((ple_prelimPoset_iff hκ_inacc).mpr ⟨hr'P, hqP, hle'⟩) hq_le_r0, ?_⟩
    rw [fstM_opairM]
    rcases (ord_sub_iff hδ_ord hQ.1.1).mp hδ_sub_q with hlt | heq
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)

/-- Cofinal density of Cohen stages in `prelimPoset κ`: for every `γ ∈ κ` and `r ∈ prelimPoset.P`,
there is an extension `r' ≤ r` with a Cohen coordinate `β ∈ fstM r'` above `γ`. -/
theorem prelimPoset_dense_cohen_above {κ : M} (hκ_inacc : IsStronglyInaccessibleM κ)
    {γ r : M} (hγ : γ ∈ₘ κ) (hr : r ∈ₘ (prelimPoset hκ_inacc).P) :
    ∃ r' : M, r' ∈ₘ (prelimPoset hκ_inacc).P ∧ ple (prelimPoset hκ_inacc) r' r ∧
      ∃ β : M, β ∈ₘ fstM r' ∧ γ ∈ₘ β ∧ (iterEseq (sndM r') ⬝ₘ β) = emptyM M := by
  obtain ⟨r₁, hr₁P, hle₁, hγr₁⟩ := prelimPoset_dense_ge_ord hκ_inacc hγ hr
  rcases (mem_prelimPoset_P hκ_inacc).mp hr₁P with ⟨α₁, Q₁, rfl, hα₁κ, hQ₁⟩
  rw [fstM_opairM] at hγr₁
  obtain ⟨hQ₂, hle₂, he0⟩ := iter_extend_cohen hQ₁
  have hsα₁κ : succOrdM α₁ ∈ₘ κ := succOrdM_mem_of_infCardinal hκ_inacc.1.1 hα₁κ
  have hr₂P : opairM (succOrdM α₁) (iterExtendCohen α₁ Q₁) ∈ₘ (prelimPoset hκ_inacc).P :=
    (mem_prelimPoset_P hκ_inacc).mpr ⟨succOrdM α₁, iterExtendCohen α₁ Q₁, rfl, hsα₁κ, hQ₂⟩
  exact ⟨opairM (succOrdM α₁) (iterExtendCohen α₁ Q₁), hr₂P,
    (prelimPoset hκ_inacc).trans _ _ _ ((ple_prelimPoset_iff hκ_inacc).mpr ⟨hr₂P, hr₁P, hle₂⟩) hle₁,
    α₁, by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl), hγr₁, by rw [sndM_opairM]; exact he0⟩

end Shelah88

end Erdos474
