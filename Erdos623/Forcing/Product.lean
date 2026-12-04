/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Forcing.Cardinals

/-!
# Forcing Poset Isomorphisms, Product Forcing, Generic Factoring, and Easton Preservation

For any model `M ⊨ ZFC`, this module formalizes:

1. **Forcing Poset Isomorphisms** (`ForcingPosetIso ℙ ℚ`):
   - Pushing generic filters (`pushGenericG`, `isGenericFilter_push`)
   - Name transport (`mapName`, `mapName_checkM`, `forcesEq_mapName`, `forcesMem_mapName`)
   - `L_ZFC`-isomorphism of generic extensions (`forcingExtEquiv_of_iso : ForcingExt ℙ hG ≃[L_ZFC] ForcingExt ℚ ...`)
     commuting with `embedG`, preserving cardinals and regularity (`cardinal_iff_of_posetIso`,
     `regular_iff_of_posetIso`).
2. **Product Forcing** (`prodPoset ℙ₁ ℙ₂`):
   - Coordinatewise generic projections (`projLeftG`, `projRightG`, `isGenericFilter_projLeftG`,
     `isGenericFilter_projRightG`, `mem_prod_generic_iff`)
   - Symmetry isomorphism `prodPoset_symm : ForcingPosetIso (prodPoset ℙ₁ ℙ₂) (prodPoset ℙ₂ ℙ₁)`
   - Embedded poset `embedPoset ℙ₁ hG₁ ℙ₂ : ForcingPoset (ForcingExt ℙ₁ hG₁)` and generic
     factoring (`isGenericFilter_prod_right_in_ext`).
3. **Easton's Product Preservation Theorem** (`prod_cc_closed_func_covering` and
   `prod_cc_closed_preserves_regular`): if `ℙ₁` is `κ`-cc (`κ` regular) and `ℙ₂` is `lam`-closed
   (`lam` regular, `κ ⊆ₘ lam`), then `embedG (prodPoset ℙ₁ ℙ₂) hG lam` remains a regular cardinal
   in `ForcingExt (prodPoset ℙ₁ ℙ₂) hG`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Forcing

open L_ZFC Model

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Forcing Poset Isomorphisms and Extension Equivalence -/

/-- An internal isomorphism `e : ℙ.P ≃ₘ ℚ.P` between two forcing preorders inside `M`. -/
structure ForcingPosetIso (ℙ ℚ : ForcingPoset M) where
  e : M
  isBij : IsBijM e ℙ.P ℚ.P
  map_le : ∀ q p : M, q ∈ₘ ℙ.P → p ∈ₘ ℙ.P → (ple ℙ q p ↔ ple ℚ (e ⬝ₘ q) (e ⬝ₘ p))
  map_one : (e ⬝ₘ ℙ.one) = ℚ.one

namespace ForcingPosetIso

variable {ℙ ℚ : ForcingPoset M} (iso : ForcingPosetIso ℙ ℚ)

lemma map_mem {p : M} (hp : p ∈ₘ ℙ.P) : (iso.e ⬝ₘ p) ∈ₘ ℚ.P :=
  appM_mem iso.isBij.1.1 hp

/-- Inverse forcing poset isomorphism `ℚ ≃ ℙ`. -/
noncomputable def symm : ForcingPosetIso ℚ ℙ where
  e := invFuncM iso.e ℚ.P
  isBij := isBijM_invFuncM iso.isBij
  map_le := fun q p hq hp => by
    have hinv := isBijM_invFuncM iso.isBij
    rw [iso.map_le _ _ (appM_mem hinv.1.1 hq) (appM_mem hinv.1.1 hp),
        appM_invFuncM_right iso.isBij hq, appM_invFuncM_right iso.isBij hp]
  map_one := by
    rw [← iso.map_one, appM_invFuncM_left iso.isBij ℙ.one_mem]

/-- Push an `M`-generic filter `G` for `ℙ` along `iso` to a filter on `ℚ`. -/
def pushGenericG (G : Set M) : Set M :=
  {q : M | ∃ p : M, p ∈ G ∧ q = iso.e ⬝ₘ p}

lemma isGenericFilter_push {G : Set M} (hG : IsGenericFilter ℙ G) :
    IsGenericFilter ℚ (iso.pushGenericG G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨p, hpG, rfl⟩; exact iso.map_mem (hG.sub_P p hpG)
  · obtain ⟨p, hpG⟩ := hG.nonempty; exact ⟨iso.e ⬝ₘ p, p, hpG, rfl⟩
  · rintro q₁ q₂ ⟨p₁, hp₁G, rfl⟩ hq₂ hle
    obtain ⟨p₂, hp₂, hp₂eq⟩ := iso.isBij.2 q₂ hq₂
    have hleP : ple ℙ p₁ p₂ := (iso.map_le p₁ p₂ (hG.sub_P p₁ hp₁G) hp₂).mpr (hp₂eq.symm ▸ hle)
    exact ⟨p₂, hG.upward hp₁G hp₂ hleP, hp₂eq.symm⟩
  · rintro q₁ q₂ ⟨p₁, hp₁G, rfl⟩ ⟨p₂, hp₂G, rfl⟩
    obtain ⟨r, hrG, hrp₁, hrp₂⟩ := hG.compat hp₁G hp₂G
    exact ⟨iso.e ⬝ₘ r, ⟨r, hrG, rfl⟩,
      (iso.map_le r p₁ (hG.sub_P r hrG) (hG.sub_P p₁ hp₁G)).mp hrp₁,
      (iso.map_le r p₂ (hG.sub_P r hrG) (hG.sub_P p₂ hp₂G)).mp hrp₂⟩
  · intro D hD
    set E := sepM ℙ.P (Def1.comp_fn (DefFn2.fix_left defFn2_appM iso.e) (Def1.mem_const D))
    have hE_dense : IsDenseM ℙ E := by
      refine ⟨sepM_sub _, fun p hp => ?_⟩
      obtain ⟨q, hqD, hqp⟩ := hD.2 (iso.e ⬝ₘ p) (iso.map_mem hp)
      obtain ⟨r, hrP, hreq⟩ := iso.isBij.2 q (hD.1 q hqD)
      refine ⟨r, (mem_sepM _).mpr ⟨hrP, hreq.symm ▸ hqD⟩,
        (iso.map_le r p hrP hp).mpr (hreq.symm ▸ hqp)⟩
    obtain ⟨p, hpG, hpE⟩ := hG.generic E hE_dense
    exact ⟨iso.e ⬝ₘ p, ⟨p, hpG, rfl⟩, ((mem_sepM _).mp hpE).2⟩

/-- Recursion step transporting `ℙ`-names of stage `α` to `ℚ`-names along `iso.e`. -/
noncomputable def mapNameStep_inner (prev : M) (τ : M) : M :=
  imageM τ (DefFn1.comp2 (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM prev))
    (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM iso.e)) defFn2_opairM)

lemma defFn1_mapNameStep_inner (prev : M) : DefFn1 M (iso.mapNameStep_inner prev) := by
  let g : M → M := fun x => opairM (prev ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x)
  have hg : DefFn1 M g :=
    DefFn1.comp2 (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM prev))
      (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM iso.e)) defFn2_opairM
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 0 ∧ opairM (prev ⬝ₘ fstM (xs 3)) (iso.e ⬝ₘ sndM (xs 3)) = xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := ![3, 0]) Def2.mem)).and
    (Definable.iff_of_equiv (fun xs => by simp [g])
      (Definable.reindex (g := ![3, 2]) hg))
  have h3 : Def3 M (fun τ I z => z ∈ₘ I ↔
      ∃ x : M, x ∈ₘ τ ∧ opairM (prev ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = z) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  exact (Def2.all_of_def3 h3).iff_of_equiv fun τ I =>
    ⟨fun h => extM fun z => (mem_imageM hg).trans (h z).symm,
     fun h z => by rw [← h]; exact mem_imageM hg⟩

noncomputable def mapNameStep (f : M) : M :=
  mkFuncM (pNameStage ℙ (domM f)) (iso.defFn1_mapNameStep_inner (sUnionM (ranM f)))

lemma defFn1_mapNameStep : DefFn1 M iso.mapNameStep := by
  have hprev : DefFn1 M (fun f => sUnionM (ranM f)) := DefFn1.comp defFn1_ranM defFn1_sUnionM
  have hdomV : DefFn1 M (fun f => pNameStage ℙ (domM f)) := DefFn1.comp defFn1_domM (defFn1_pNameStage ℙ)
  have hval : Def3 M (fun f τ I => ∀ z : M, z ∈ₘ I ↔
      ∃ x : M, x ∈ₘ τ ∧ opairM (sUnionM (ranM f) ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = z) := by
    have h5_op : Definable M (fun ys : Fin 5 → M =>
        opairM (sUnionM (ranM (ys 0)) ⬝ₘ fstM (ys 4)) (iso.e ⬝ₘ sndM (ys 4)) = ys 3) := by
      have h8 : Definable M (fun ws : Fin 8 → M =>
          sUnionM (ranM (ws 0)) = ws 5 ∧ (ws 5 ⬝ₘ fstM (ws 4)) = ws 6 ∧
          (iso.e ⬝ₘ sndM (ws 4)) = ws 7 ∧ opairM (ws 6) (ws 7) = ws 3) := by
        have h3_appFst : Def3 M (fun P x v => (P ⬝ₘ fstM x) = v) := by
          have h4' : Definable M (fun as : Fin 4 → M => fstM (as 1) = as 3 ∧ (as 0 ⬝ₘ as 3) = as 2) :=
            (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![1, 3]) defFn1_fstM)).and
            (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 3, 2]) defFn2_appM))
          exact (Definable.ex h4').iff_of_equiv fun as => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, ha, hm⟩ => ha ▸ hm, fun h => ⟨fstM (as 1), rfl, h⟩⟩
        exact (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![0, 5]) hprev)).and
          ((Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![5, 4, 6]) h3_appFst)).and
          ((Definable.iff_of_equiv (fun ws => by simp)
            (Definable.reindex (g := ![4, 7]) (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM iso.e)))).and
          (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![6, 7, 3]) defFn2_opairM))))
      have h7 : Definable M (fun zs : Fin 7 → M =>
          ∃ w, sUnionM (ranM (zs 0)) = zs 5 ∧ (zs 5 ⬝ₘ fstM (zs 4)) = zs 6 ∧
          (iso.e ⬝ₘ sndM (zs 4)) = w ∧ opairM (zs 6) w = zs 3) :=
        (Definable.ex h8).iff_of_equiv fun zs => by simp only [Fin.snoc]; rfl
      have h6 : Definable M (fun zs : Fin 6 → M =>
          ∃ v w, sUnionM (ranM (zs 0)) = zs 5 ∧ (zs 5 ⬝ₘ fstM (zs 4)) = v ∧
          (iso.e ⬝ₘ sndM (zs 4)) = w ∧ opairM v w = zs 3) :=
        (Definable.ex h7).iff_of_equiv fun zs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h6).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨P, v, w, hP, hv, hw, ho⟩ => by rw [← hP] at hv; rw [← hv, ← hw] at ho; exact ho,
               fun h => ⟨sUnionM (ranM (ys 0)), sUnionM (ranM (ys 0)) ⬝ₘ fstM (ys 4),
                 iso.e ⬝ₘ sndM (ys 4), rfl, rfl, rfl, h⟩⟩
    have h5_mem : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 1) :=
      Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![4, 1]) Def2.mem)
    have h4_rhs : Definable M (fun xs : Fin 4 → M =>
        ∃ x : M, x ∈ₘ xs 1 ∧ opairM (sUnionM (ranM (xs 0)) ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = xs 3) :=
      (Definable.ex (h5_mem.and h5_op)).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ ∃ x : M, x ∈ₘ xs 1 ∧ opairM (sUnionM (ranM (xs 0)) ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = xs 3) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff h4_rhs
    exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h5_τV : Definable M (fun ys : Fin 5 → M => ys 3 ∈ₘ pNameStage ℙ (domM (ys 0))) := by
    have h6 : Definable M (fun zs : Fin 6 → M => pNameStage ℙ (domM (zs 0)) = zs 5 ∧ zs 3 ∈ₘ zs 5) :=
      (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![0, 5]) hdomV)).and
      (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![3, 5]) Def2.mem))
    exact (Definable.ex h6).iff_of_equiv fun ys => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨V, hV, hm⟩ => hV ▸ hm, fun h => ⟨pNameStage ℙ (domM (ys 0)), rfl, h⟩⟩
  have h5 : Definable M (fun ys : Fin 5 → M =>
      ys 3 ∈ₘ pNameStage ℙ (domM (ys 0)) ∧
      (∀ z : M, z ∈ₘ ys 4 ↔ ∃ x : M, x ∈ₘ ys 3 ∧ opairM (sUnionM (ranM (ys 0)) ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = z) ∧
      opairM (ys 3) (ys 4) = ys 2) :=
    h5_τV.and ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 3, 4]) hval)).and
      (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![3, 4, 2]) defFn2_opairM)))
  have h4 : Definable M (fun xs : Fin 4 → M =>
      ∃ I : M, xs 3 ∈ₘ pNameStage ℙ (domM (xs 0)) ∧
        (∀ z : M, z ∈ₘ I ↔ ∃ x : M, x ∈ₘ xs 3 ∧ opairM (sUnionM (ranM (xs 0)) ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = z) ∧
        opairM (xs 3) I = xs 2) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3_mem : Def3 M (fun f _ p =>
      ∃ τ I : M, τ ∈ₘ pNameStage ℙ (domM f) ∧
        (∀ z : M, z ∈ₘ I ↔ ∃ x : M, x ∈ₘ τ ∧ opairM (sUnionM (ranM f) ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = z) ∧
        opairM τ I = p) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3_ext : Def3 M (fun f g p => p ∈ₘ g ↔
      ∃ τ I : M, τ ∈ₘ pNameStage ℙ (domM f) ∧
        (∀ z : M, z ∈ₘ I ↔ ∃ x : M, x ∈ₘ τ ∧ opairM (sUnionM (ranM f) ⬝ₘ fstM x) (iso.e ⬝ₘ sndM x) = z) ∧
        opairM τ I = p) :=
    (Def3.of_def2_12 Def2.mem.swap).iff h3_mem
  exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun f g => by
    constructor
    · intro h
      apply extM; intro p
      rw [mapNameStep, mem_mkFuncM]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact (h _).mpr ⟨τ, _, hτ, fun z => mem_imageM _, rfl⟩
      · intro hp
        rcases (h p).mp hp with ⟨τ, I, hτ, hI, rfl⟩
        have hIeq : I = iso.mapNameStep_inner (sUnionM (ranM f)) τ :=
          extM fun z => (hI z).trans (mem_imageM _).symm
        exact ⟨τ, hτ, by rw [hIeq]⟩
    · rintro rfl p
      rw [mapNameStep, mem_mkFuncM]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact ⟨τ, _, hτ, fun z => mem_imageM _, rfl⟩
      · rintro ⟨τ, I, hτ, hI, rfl⟩
        have hIeq : I = iso.mapNameStep_inner (sUnionM (ranM f)) τ :=
          extM fun z => (hI z).trans (mem_imageM _).symm
        exact ⟨τ, hτ, by rw [hIeq]⟩

noncomputable def mapNameStage (α : M) : M :=
  open Classical in
  if h : IsOrdinalM α then
    Classical.choose (transfinite_rec iso.defFn1_mapNameStep (succOrdM α) (isOrdinalM_succ h)) ⬝ₘ α
  else emptyM M

lemma mapNameStage_eq {α F : M} (hα : IsOrdinalM α)
    (hF : IsApproxM iso.mapNameStep (succOrdM α) F) : iso.mapNameStage α = (F ⬝ₘ α) := by
  dsimp only [mapNameStage]
  simp only [hα, ↓reduceDIte]
  have hF' := Classical.choose_spec (transfinite_rec iso.defFn1_mapNameStep (succOrdM α) (isOrdinalM_succ hα))
  rw [isApproxM_unique hF' hF]

lemma defFn1_mapNameStage : DefFn1 M iso.mapNameStage := by
  have hpos : Def2 M (fun α y => ∃ F, IsApproxM iso.mapNameStep (succOrdM α) F ∧ (F ⬝ₘ α) = y) := by
    have h1 : Def3 M (fun α _ F => IsApproxM iso.mapNameStep (succOrdM α) F) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          succOrdM (xs 0) = xs 3 ∧ IsApproxM iso.mapNameStep (xs 3) (xs 2)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) defFn1_succOrdM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3, 2]) (isApproxM_def2 iso.defFn1_mapNameStep)))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨succOrdM (xs 0), rfl, h⟩⟩
    have h2 : Def3 M (fun α y F => (F ⬝ₘ α) = y) :=
      Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0, 1]) defFn2_appM)
    exact Def2.ex_of_def3 (h1.and h2)
  refine (((Def2.of_def1_left def1_isOrdinalM).and hpos).or
    ((Def2.of_def1_left def1_isOrdinalM.not).and
      (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α y => ?_
  classical
  dsimp only [mapNameStage]
  by_cases hα : IsOrdinalM α
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨_, F, hF, hFy⟩ | ⟨hnot, _⟩)
      · have hF' := Classical.choose_spec (transfinite_rec iso.defFn1_mapNameStep (succOrdM α) (isOrdinalM_succ hα))
        rw [isApproxM_unique hF' hF, hFy]
      · exact (hnot trivial).elim
    · rintro rfl
      exact Or.inl ⟨trivial, _, Classical.choose_spec
        (transfinite_rec iso.defFn1_mapNameStep (succOrdM α) (isOrdinalM_succ hα)), rfl⟩
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨hα', _⟩ | ⟨_, hy0⟩)
      · exact hα'.elim
      · exact hy0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

lemma defFn1_nameRank (ℙ' : ForcingPoset M) : DefFn1 M (nameRank ℙ') := by
  unfold nameRank; exact defFn1_ordMinM _

/-- Coherence and recursive equation for `iso.mapNameStage α`. -/
lemma mapNameStage_props : ∀ α : M, IsOrdinalM α →
    IsFuncM (iso.mapNameStage α) (pNameStage ℙ α) (ranM (iso.mapNameStage α)) ∧
    (∀ β : M, β ∈ₘ α → iso.mapNameStage β ⊆ₘ iso.mapNameStage α) ∧
    (∀ τ : M, τ ∈ₘ pNameStage ℙ α → ∀ z : M,
      z ∈ₘ (iso.mapNameStage α ⬝ₘ τ) ↔
        ∃ σ p : M, opairM σ p ∈ₘ τ ∧
          z = opairM (iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) (iso.e ⬝ₘ p)) := by
  have hP : Def1 M (fun α =>
      IsFuncM (iso.mapNameStage α) (pNameStage ℙ α) (ranM (iso.mapNameStage α)) ∧
      (∀ β : M, β ∈ₘ α → iso.mapNameStage β ⊆ₘ iso.mapNameStage α) ∧
      (∀ τ : M, τ ∈ₘ pNameStage ℙ α → ∀ z : M,
        z ∈ₘ (iso.mapNameStage α ⬝ₘ τ) ↔
          ∃ σ p : M, opairM σ p ∈ₘ τ ∧
            z = opairM (iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) (iso.e ⬝ₘ p))) := by
    have h1 : Def1 M (fun α => IsFuncM (iso.mapNameStage α) (pNameStage ℙ α) (ranM (iso.mapNameStage α))) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          iso.mapNameStage (xs 0) = xs 1 ∧ pNameStage ℙ (xs 0) = xs 2 ∧
          ranM (xs 1) = xs 3 ∧ IsFuncM (xs 1) (xs 2) (xs 3)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1]) iso.defFn1_mapNameStage)).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) (defFn1_pNameStage ℙ))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) defFn1_ranM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) def3_isFuncM))))
      have h3 : Def3 M (fun α c V => ∃ R, iso.mapNameStage α = c ∧ pNameStage ℙ α = V ∧ ranM c = R ∧ IsFuncM c V R) :=
        (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun α =>
        ⟨fun ⟨c, V, R, hc, hV, hR, hf⟩ => by rw [← hc] at hR hf; rw [← hV, ← hR] at hf; exact hf,
         fun h => ⟨iso.mapNameStage α, pNameStage ℙ α, ranM (iso.mapNameStage α), rfl, rfl, rfl, h⟩⟩
    have h2 : Def1 M (fun α => ∀ β : M, β ∈ₘ α → iso.mapNameStage β ⊆ₘ iso.mapNameStage α) := by
      have hsub : Def2 M (fun α β => iso.mapNameStage β ⊆ₘ iso.mapNameStage α) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            iso.mapNameStage (xs 1) = xs 2 ∧ iso.mapNameStage (xs 0) = xs 3 ∧ xs 2 ⊆ₘ xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) iso.defFn1_mapNameStage)).and
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) iso.defFn1_mapNameStage)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) def2_subM)))
        have h3 : Def3 M (fun α β a => ∃ b, iso.mapNameStage β = a ∧ iso.mapNameStage α = b ∧ a ⊆ₘ b) :=
          (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun α β =>
          ⟨fun ⟨a, b, ha, hb, h⟩ => by rw [← ha, ← hb] at h; exact h,
           fun h => ⟨iso.mapNameStage β, iso.mapNameStage α, rfl, rfl, h⟩⟩
      exact Def1.all_of_def2 (Def2.mem.swap.imp hsub)
    have h3 : Def1 M (fun α => ∀ τ : M, τ ∈ₘ pNameStage ℙ α → ∀ z : M,
        z ∈ₘ (iso.mapNameStage α ⬝ₘ τ) ↔
          ∃ σ p : M, opairM σ p ∈ₘ τ ∧
            z = opairM (iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) (iso.e ⬝ₘ p)) := by
      have hmσ : DefFn1 M (fun σ => iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) :=
        DefFn1.comp2 (DefFn1.comp (defFn1_nameRank ℙ) iso.defFn1_mapNameStage)
          (Def2.eq.iff_of_equiv fun _ _ => Iff.rfl) defFn2_appM
      have h3_lhs : Def3 M (fun α τ z => z ∈ₘ (iso.mapNameStage α ⬝ₘ τ)) := by
        have h5 : Definable M (fun ys : Fin 5 → M =>
            iso.mapNameStage (ys 0) = ys 3 ∧ (ys 3 ⬝ₘ ys 1) = ys 4 ∧ ys 2 ∈ₘ ys 4) :=
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 3]) iso.defFn1_mapNameStage)).and
          ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![3, 1, 4]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![2, 4]) Def2.mem)))
        have h4 : Definable M (fun xs : Fin 4 → M =>
            ∃ v, iso.mapNameStage (xs 0) = xs 3 ∧ (xs 3 ⬝ₘ xs 1) = v ∧ xs 2 ∈ₘ v) :=
          (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Definable.ex h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨c, v, hc, hv, hm⟩ => by rw [← hc] at hv; rw [← hv] at hm; exact hm,
                 fun h => ⟨iso.mapNameStage (xs 0), iso.mapNameStage (xs 0) ⬝ₘ xs 1, rfl, rfl, h⟩⟩
      have h2_rhs : Def2 M (fun τ z => ∃ σ p : M, opairM σ p ∈ₘ τ ∧
          z = opairM (iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) (iso.e ⬝ₘ p)) := by
        have h6 : Definable M (fun zs : Fin 6 → M =>
            opairM (zs 2) (zs 3) ∈ₘ zs 0 ∧ (iso.mapNameStage (nameRank ℙ (zs 2)) ⬝ₘ zs 2) = zs 4 ∧
            (iso.e ⬝ₘ zs 3) = zs 5 ∧ opairM (zs 4) (zs 5) = zs 1) :=
          (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![0, 2, 3]) def3_mem_opairM)).and
          ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![2, 4]) hmσ)).and
          ((Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := ![3, 5]) (DefFn2.fix_left defFn2_appM iso.e))).and
          (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![4, 5, 1]) defFn2_opairM))))
        have h5 : Definable M (fun ys : Fin 5 → M =>
            ∃ w, opairM (ys 2) (ys 3) ∈ₘ ys 0 ∧ (iso.mapNameStage (nameRank ℙ (ys 2)) ⬝ₘ ys 2) = ys 4 ∧
            (iso.e ⬝ₘ ys 3) = w ∧ opairM (ys 4) w = ys 1) :=
          (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
        have h4 : Definable M (fun xs : Fin 4 → M =>
            opairM (xs 2) (xs 3) ∈ₘ xs 0 ∧
            xs 1 = opairM (iso.mapNameStage (nameRank ℙ (xs 2)) ⬝ₘ xs 2) (iso.e ⬝ₘ xs 3)) :=
          (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨v, w, h1, h2, h3, h4⟩ => ⟨h1, by rw [← h2, ← h3] at h4; exact h4.symm⟩,
                   fun ⟨h1, h2⟩ => ⟨iso.mapNameStage (nameRank ℙ (xs 2)) ⬝ₘ xs 2, iso.e ⬝ₘ xs 3, h1, rfl, rfl, h2.symm⟩⟩
        have h3' : Def3 M (fun τ z σ => ∃ p : M, opairM σ p ∈ₘ τ ∧
            z = opairM (iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) (iso.e ⬝ₘ p)) :=
          (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact Def2.ex_of_def3 h3'
      have h2_memV : Def2 M (fun α τ => τ ∈ₘ pNameStage ℙ α) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
          fun α _τ => ⟨fun ⟨_V, hV, hm⟩ => hV ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
      exact Def1.all_of_def2 (h2_memV.imp (Def2.all_of_def3 (h3_lhs.iff (Def3.of_def2_12 h2_rhs))))
    exact h1.and (h2.and h3)
  refine ord_ind hP fun α hα ih => ?_
  obtain ⟨F, hF⟩ := transfinite_rec iso.defFn1_mapNameStep (succOrdM α) (isOrdinalM_succ hα)
  have hstage : ∀ β : M, β ∈ₘ succOrdM α → iso.mapNameStage β = (F ⬝ₘ β) := by
    intro β hβ
    have hβ_ord : IsOrdinalM β := isOrdinalM_mem (isOrdinalM_succ hα) hβ
    obtain ⟨Fβ, hFβ⟩ := transfinite_rec iso.defFn1_mapNameStep (succOrdM β) (isOrdinalM_succ hβ_ord)
    rw [iso.mapNameStage_eq hβ_ord hFβ]
    exact isApproxM_agree hFβ hF β (mem_succOrdM.mpr (Or.inl rfl)) hβ
  have hrest_fn := isFuncM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz))
  have hdom_rest : domM (restrictM F α) = α := domM_eq_of_isFuncM hrest_fn
  set prev := sUnionM (ranM (restrictM F α))
  have hmap_α : iso.mapNameStage α = mkFuncM (pNameStage ℙ α) (iso.defFn1_mapNameStep_inner prev) := by
    rw [hstage α (mem_succOrdM.mpr (Or.inl rfl)), hF.2.2 α (mem_succOrdM.mpr (Or.inl rfl))]
    dsimp only [mapNameStep]; rw [hdom_rest]
  have hprev_app : ∀ β σ : M, β ∈ₘ α → σ ∈ₘ pNameStage ℙ β →
      (prev ⬝ₘ σ) = (iso.mapNameStage β ⬝ₘ σ) := by
    intro β σ hβα hσβ
    have hmem : opairM σ (iso.mapNameStage β ⬝ₘ σ) ∈ₘ prev := by
      refine mem_sUnionM.mpr ⟨iso.mapNameStage β, ?_, opairM_appM_mem (ih β hβα).1 hσβ⟩
      rw [hstage β (mem_succOrdM.mpr (Or.inr hβα))]
      refine mem_ranM.mpr ⟨β, ?_⟩
      rw [← appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hβα]
      exact opairM_appM_mem hrest_fn hβα
    refine appM_eq_of_unique hmem fun v hv => ?_
    rcases mem_sUnionM.mp hv with ⟨S, hSran, hσv⟩
    rcases mem_ranM.mp hSran with ⟨γ, hγS⟩
    have hγα : γ ∈ₘ α := (opairM_mem_prodM.mp (hrest_fn.1 _ hγS)).1
    have hS_eq : S = iso.mapNameStage γ := by
      rw [hstage γ (mem_succOrdM.mpr (Or.inr hγα))]
      have h1 := appM_eq_of_mem hrest_fn hγS
      rw [appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hγα] at h1
      exact h1.symm
    rw [hS_eq] at hσv
    rcases ord_trichotomy (isOrdinalM_mem hα hγα) (isOrdinalM_mem hα hβα) with hlt | heq | hgt
    · exact (appM_eq_of_mem (ih β hβα).1 ((ih β hβα).2.1 γ hlt _ hσv)).symm
    · rw [heq] at hσv; exact (appM_eq_of_mem (ih β hβα).1 hσv).symm
    · have hp_γ : opairM σ (iso.mapNameStage β ⬝ₘ σ) ∈ₘ iso.mapNameStage γ :=
        (ih γ hγα).2.1 β hgt _ (opairM_appM_mem (ih β hβα).1 hσβ)
      exact (appM_eq_of_mem (ih γ hγα).1 hσv).symm.trans (appM_eq_of_mem (ih γ hγα).1 hp_γ)
  have hfn_α : IsFuncM (iso.mapNameStage α) (pNameStage ℙ α) (ranM (iso.mapNameStage α)) := by
    rw [hmap_α]
    exact isFuncM_mkFuncM _ fun τ hτ => mem_ranM.mpr ⟨τ, (mem_mkFuncM _).mpr ⟨τ, hτ, rfl⟩⟩
  have hval_α : ∀ τ : M, τ ∈ₘ pNameStage ℙ α → ∀ z : M,
      z ∈ₘ (iso.mapNameStage α ⬝ₘ τ) ↔
        ∃ σ p : M, opairM σ p ∈ₘ τ ∧
          z = opairM (iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) (iso.e ⬝ₘ p) := by
    intro τ hτ z
    have happ : (iso.mapNameStage α ⬝ₘ τ) = iso.mapNameStep_inner prev τ := by
      refine appM_eq_of_mem hfn_α ?_
      rw [hmap_α]; exact (mem_mkFuncM _).mpr ⟨τ, hτ, rfl⟩
    rw [happ, mapNameStep_inner, mem_imageM]
    have hprev_rk : ∀ σ p : M, opairM σ p ∈ₘ τ →
        (prev ⬝ₘ σ) = (iso.mapNameStage (nameRank ℙ σ) ⬝ₘ σ) := by
      intro σ p hσp
      rcases (mem_pNameStage ℙ hα).mp hτ _ hσp with ⟨σ', p', heq, ⟨β, hβα, hσβ⟩, _⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      have hσ_name : IsPName ℙ σ := ⟨β, isOrdinalM_mem hα hβα, hσβ⟩
      have hrk := nameRank_spec ℙ hσ_name
      rw [hprev_app β σ hβα hσβ]
      rcases ord_trichotomy hrk.1 (isOrdinalM_mem hα hβα) with hlt | heq' | hgt
      · exact appM_eq_of_mem (ih β hβα).1
          ((ih β hβα).2.1 _ hlt _ (opairM_appM_mem (ih _ (ord_mem_trans hα hlt hβα)).1 hrk.2.1))
      · rw [heq']
      · exact (hrk.2.2 β hgt hσβ).elim
    constructor
    · rintro ⟨x, hxτ, rfl⟩
      rcases (mem_pNameStage ℙ hα).mp hτ x hxτ with ⟨σ, p, rfl, _, _⟩
      rw [fstM_opairM, sndM_opairM, hprev_rk σ p hxτ]
      exact ⟨σ, p, hxτ, rfl⟩
    · rintro ⟨σ, p, hσp, rfl⟩
      refine ⟨opairM σ p, hσp, ?_⟩
      rw [fstM_opairM, sndM_opairM, hprev_rk σ p hσp]
  refine ⟨hfn_α, fun β hβα q hq => ?_, hval_α⟩
  rcases mem_prodM.mp ((ih β hβα).1.1 q hq) with ⟨τ, hτβ, v, _, rfl⟩
  have hv : (iso.mapNameStage β ⬝ₘ τ) = v := appM_eq_of_mem (ih β hβα).1 hq
  have hτα : τ ∈ₘ pNameStage ℙ α := pNameStage_mono ℙ (isOrdinalM_mem hα hβα) hα (hα.1 β hβα) τ hτβ
  have heqv : (iso.mapNameStage α ⬝ₘ τ) = v := by
    rw [← hv]; apply extM; intro z
    rw [hval_α τ hτα z, (ih β hβα).2.2 τ hτβ z]
  exact heqv ▸ opairM_appM_mem hfn_α hτα

/-- Canonical name transport `iso.mapName τ` along a forcing poset isomorphism `iso : ℙ ≃ ℚ`. -/
noncomputable def mapName (τ : M) : M :=
  iso.mapNameStage (nameRank ℙ τ) ⬝ₘ τ

lemma mem_mapName {τ z : M} (hτ : IsPName ℙ τ) :
    z ∈ₘ iso.mapName τ ↔ ∃ σ p : M, opairM σ p ∈ₘ τ ∧ z = opairM (iso.mapName σ) (iso.e ⬝ₘ p) :=
  (iso.mapNameStage_props (nameRank ℙ τ) (nameRank_spec ℙ hτ).1).2.2 τ (nameRank_spec ℙ hτ).2.1 z

lemma isPName_mapName {τ : M} (hτ : IsPName ℙ τ) : IsPName ℚ (iso.mapName τ) := by
  have hm_def : DefFn1 M iso.mapName :=
    DefFn1.comp2 (DefFn1.comp (defFn1_nameRank ℙ) iso.defFn1_mapNameStage)
      (Def2.eq.iff_of_equiv fun _ _ => Iff.rfl) defFn2_appM
  have hP : Def1 M (fun α => ∀ σ : M, σ ∈ₘ pNameStage ℙ α → IsPName ℚ (iso.mapName σ)) := by
    have hσV : Def2 M (fun α σ => σ ∈ₘ pNameStage ℙ α) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
        fun α _σ => ⟨fun ⟨_V, hV, hm⟩ => hV ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
    exact Def1.all_of_def2 (hσV.imp (Def2.of_def1_right (Def1.comp_fn hm_def (def1_isPName ℚ))))
  obtain ⟨α, hα, hτα⟩ := hτ
  refine ord_ind hP (fun γ hγ ih σ hσγ => ?_) α hα τ hτα
  have hσ : IsPName ℙ σ := ⟨γ, hγ, hσγ⟩
  refine (isPName_iff ℚ).mpr fun z hz => ?_
  rcases (iso.mem_mapName hσ).mp hz with ⟨σ', p, hσ'p, rfl⟩
  rcases (mem_pNameStage ℙ hγ).mp hσγ _ hσ'p with ⟨_, _, heq, ⟨δ, hδγ, hσ'δ⟩, hpP⟩
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  exact ⟨iso.mapName σ', iso.e ⬝ₘ p, rfl, ih δ hδγ σ' hσ'δ, iso.map_mem hpP⟩

lemma defFn1_mapName : DefFn1 M iso.mapName :=
  DefFn1.comp2 (DefFn1.comp (defFn1_nameRank ℙ) iso.defFn1_mapNameStage)
    (Def2.eq.iff_of_equiv fun _ _ => Iff.rfl) defFn2_appM

lemma mapName_checkM (x : M) : iso.mapName (checkM ℙ x) = checkM ℚ x := by
  have hP : Def1 M (fun α => ∀ y : M, rankM y = α → iso.mapName (checkM ℙ y) = checkM ℚ y) :=
    Def1.all_of_def2 (defFn1_rankM.swap.imp
      (Def2.of_def1_right (DefFn1.eq_fn (DefFn1.comp (defFn1_checkM ℙ) iso.defFn1_mapName) (defFn1_checkM ℚ))))
  refine ord_ind hP (fun α _ ih y hy => ?_) (rankM x) (rankM_isOrdinal x) x rfl
  apply extM; intro z
  rw [iso.mem_mapName (isPName_checkM ℙ y), mem_checkM ℚ]
  constructor
  · rintro ⟨σ, p, hσp, rfl⟩
    rcases (mem_checkM ℙ).mp hσp with ⟨w, hwy, heq⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    rw [ih (rankM w) (hy ▸ rankM_lt_of_mem hwy) w rfl, iso.map_one]
    exact ⟨w, hwy, rfl⟩
  · rintro ⟨w, hwy, rfl⟩
    refine ⟨checkM ℙ w, ℙ.one, (mem_checkM ℙ).mpr ⟨w, hwy, rfl⟩, ?_⟩
    rw [ih (rankM w) (hy ▸ rankM_lt_of_mem hwy) w rfl, iso.map_one]

lemma mapName_symm_mapName {τ : M} (hτ : IsPName ℙ τ) : iso.symm.mapName (iso.mapName τ) = τ := by
  have hP : Def1 M (fun α => ∀ σ : M, σ ∈ₘ pNameStage ℙ α → iso.symm.mapName (iso.mapName σ) = σ) := by
    have hσV : Def2 M (fun α σ => σ ∈ₘ pNameStage ℙ α) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
        fun α _σ => ⟨fun ⟨_V, hV, hm⟩ => hV ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
    exact Def1.all_of_def2 (hσV.imp (Def2.of_def1_right
      (DefFn1.comp iso.defFn1_mapName iso.symm.defFn1_mapName).eq_self))
  obtain ⟨α, hα, hτα⟩ := hτ
  refine ord_ind hP (fun γ hγ ih σ hσγ => ?_) α hα τ hτα
  have hσ : IsPName ℙ σ := ⟨γ, hγ, hσγ⟩
  apply extM; intro z
  rw [iso.symm.mem_mapName (iso.isPName_mapName hσ)]
  constructor
  · rintro ⟨σ', q, hσ'q, rfl⟩
    rcases (iso.mem_mapName hσ).mp hσ'q with ⟨σ₀, p, hσ₀p, heq⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    rcases (mem_pNameStage ℙ hγ).mp hσγ _ hσ₀p with ⟨_, _, heq', ⟨δ, hδγ, hσ₀δ⟩, hpP⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq'
    rw [ih δ hδγ σ₀ hσ₀δ, show iso.symm.e = invFuncM iso.e ℚ.P from rfl,
        appM_invFuncM_left iso.isBij hpP]
    exact hσ₀p
  · intro hzσ
    rcases (mem_pNameStage ℙ hγ).mp hσγ z hzσ with ⟨σ₀, p, rfl, ⟨δ, hδγ, hσ₀δ⟩, hpP⟩
    refine ⟨iso.mapName σ₀, iso.e ⬝ₘ p, (iso.mem_mapName hσ).mpr ⟨σ₀, p, hzσ, rfl⟩, ?_⟩
    rw [ih δ hδγ σ₀ hσ₀δ, show iso.symm.e = invFuncM iso.e ℚ.P from rfl,
        appM_invFuncM_left iso.isBij hpP]

lemma forcesEq_mapName {p σ τ : M} (hp : p ∈ₘ ℙ.P) (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    ForcesEq ℙ p σ τ ↔ ForcesEq ℚ (iso.e ⬝ₘ p) (iso.mapName σ) (iso.mapName τ) := by
  have hP : Def1 M (fun α => ∀ σ τ p : M,
      σ ∈ₘ pNameStage ℙ α → τ ∈ₘ pNameStage ℙ α → p ∈ₘ ℙ.P →
        (ForcesEq ℙ p σ τ ↔ ForcesEq ℚ (iso.e ⬝ₘ p) (iso.mapName σ) (iso.mapName τ))) := by
    have hmemV : Def2 M (fun α x => x ∈ₘ pNameStage ℙ α) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
        fun α _x => ⟨fun ⟨_V, hV, hm⟩ => hV ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
    have hfq : Def3 M (fun p σ τ => ForcesEq ℚ (iso.e ⬝ₘ p) (iso.mapName σ) (iso.mapName τ)) := by
      have h6 : Definable M (fun zs : Fin 6 → M =>
          (iso.e ⬝ₘ zs 0) = zs 3 ∧ iso.mapName (zs 1) = zs 4 ∧ iso.mapName (zs 2) = zs 5 ∧
          ForcesEq ℚ (zs 3) (zs 4) (zs 5)) :=
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := ![0, 3]) (DefFn2.fix_left defFn2_appM iso.e))).and
        ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![1, 4]) iso.defFn1_mapName)).and
        ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![2, 5]) iso.defFn1_mapName)).and
        (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![3, 4, 5]) (def3_forcesEq ℚ)))))
      have h5 : Definable M (fun ys : Fin 5 → M =>
          ∃ c, (iso.e ⬝ₘ ys 0) = ys 3 ∧ iso.mapName (ys 1) = ys 4 ∧ iso.mapName (ys 2) = c ∧
          ForcesEq ℚ (ys 3) (ys 4) c) :=
        (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∃ b c, (iso.e ⬝ₘ xs 0) = xs 3 ∧ iso.mapName (xs 1) = b ∧ iso.mapName (xs 2) = c ∧
          ForcesEq ℚ (xs 3) b c) :=
        (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨a, b, c, ha, hb, hc, hf⟩ => by rw [← ha, ← hb, ← hc] at hf; exact hf,
               fun h => ⟨iso.e ⬝ₘ xs 0, iso.mapName (xs 1), iso.mapName (xs 2), rfl, rfl, rfl, h⟩⟩
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 1 ∈ₘ pNameStage ℙ (xs 0) ∧ xs 2 ∈ₘ pNameStage ℙ (xs 0) ∧ xs 3 ∈ₘ ℙ.P) →
        (ForcesEq ℙ (xs 3) (xs 1) (xs 2) ↔ ForcesEq ℚ (iso.e ⬝ₘ xs 3) (iso.mapName (xs 1)) (iso.mapName (xs 2)))) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1]) hmemV)).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hmemV)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const ℙ.P))))).imp
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 1, 2]) (def3_forcesEq ℙ))).iff
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 1, 2]) hfq)))
    have h3 : Def3 M (fun α σ τ => ∀ p : M,
        σ ∈ₘ pNameStage ℙ α → τ ∈ₘ pNameStage ℙ α → p ∈ₘ ℙ.P →
          (ForcesEq ℙ p σ τ ↔ ForcesEq ℚ (iso.e ⬝ₘ p) (iso.mapName σ) (iso.mapName τ))) :=
      (Definable.all h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h p h1 h2 h3 => h p ⟨h1, h2, h3⟩, fun h p ⟨h1, h2, h3⟩ => h p h1 h2 h3⟩
    exact Def1.all_of_def2 (Def2.all_of_def3 h3)
  set α := nameRank ℙ σ ∪ₘ nameRank ℙ τ
  have hα : IsOrdinalM α := ord_union_isOrdinal (nameRank_spec ℙ hσ).1 (nameRank_spec ℙ hτ).1
  have hσα : σ ∈ₘ pNameStage ℙ α :=
    pNameStage_mono ℙ (nameRank_spec ℙ hσ).1 hα (fun z hz => mem_unionM.mpr (Or.inl hz)) σ (nameRank_spec ℙ hσ).2.1
  have hτα : τ ∈ₘ pNameStage ℙ α :=
    pNameStage_mono ℙ (nameRank_spec ℙ hτ).1 hα (fun z hz => mem_unionM.mpr (Or.inr hz)) τ (nameRank_spec ℙ hτ).2.1
  refine ord_ind hP (fun γ hγ ih σ τ p hσγ hτγ hpP => ?_) α hα σ τ p hσα hτα hp
  have hσ' : IsPName ℙ σ := ⟨γ, hγ, hσγ⟩
  have hτ' : IsPName ℙ τ := ⟨γ, hγ, hτγ⟩
  rw [forcesEq_iff ℙ hpP hσ' hτ', forcesEq_iff ℚ (iso.map_mem hpP) (iso.isPName_mapName hσ') (iso.isPName_mapName hτ')]
  have hsub : ∀ σ' s τ' t : M, opairM σ' s ∈ₘ σ → opairM τ' t ∈ₘ τ →
      ∀ r : M, r ∈ₘ ℙ.P →
        (ForcesEq ℙ r σ' τ' ↔ ForcesEq ℚ (iso.e ⬝ₘ r) (iso.mapName σ') (iso.mapName τ')) := by
    intro σ' s τ' t hσ's hτ't r hrP
    rcases (mem_pNameStage ℙ hγ).mp hσγ _ hσ's with ⟨_, _, heq1, ⟨δ₁, hδ₁γ, hσ'δ₁⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq1
    rcases (mem_pNameStage ℙ hγ).mp hτγ _ hτ't with ⟨_, _, heq2, ⟨δ₂, hδ₂γ, hτ'δ₂⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq2
    set δ := δ₁ ∪ₘ δ₂
    have hδ_ord : IsOrdinalM δ := ord_union_isOrdinal (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ hδ₂γ)
    have hδγ : δ ∈ₘ γ := by
      dsimp only [δ]
      rcases ord_union_eq_max (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ hδ₂γ) with heq | heq
      · rw [heq]; exact hδ₁γ
      · rw [heq]; exact hδ₂γ
    exact ih δ hδγ σ' τ' r
      (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₁γ) hδ_ord (fun z hz => mem_unionM.mpr (Or.inl hz)) _ hσ'δ₁)
      (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₂γ) hδ_ord (fun z hz => mem_unionM.mpr (Or.inr hz)) _ hτ'δ₂) hrP
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun σq sq hmem q hqp hqs => ?_, fun τq tq hmem q hqp hqt => ?_⟩
    · rcases (iso.mem_mapName hσ').mp hmem with ⟨σ', s, hσ's, heq⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      obtain ⟨q₀, hq₀P, hq₀eq⟩ := iso.isBij.2 q (ple_mem_left ℚ hqp)
      have hsP : s ∈ₘ ℙ.P := (isPName_of_mem ℙ hσ' hσ's).2
      obtain ⟨r, τ', t, hrq₀, hτ't, hrt, hfeq⟩ :=
        h1 σ' s hσ's q₀ ((iso.map_le q₀ p hq₀P hpP).mpr (hq₀eq.symm ▸ hqp))
          ((iso.map_le q₀ s hq₀P hsP).mpr (hq₀eq.symm ▸ hqs))
      have hrP : r ∈ₘ ℙ.P := ple_mem_left ℙ hrq₀
      have htP : t ∈ₘ ℙ.P := (isPName_of_mem ℙ hτ' hτ't).2
      exact ⟨iso.e ⬝ₘ r, iso.mapName τ', iso.e ⬝ₘ t,
        hq₀eq ▸ (iso.map_le r q₀ hrP hq₀P).mp hrq₀,
        (iso.mem_mapName hτ').mpr ⟨τ', t, hτ't, rfl⟩,
        (iso.map_le r t hrP htP).mp hrt,
        (hsub σ' s τ' t hσ's hτ't r hrP).mp hfeq⟩
    · rcases (iso.mem_mapName hτ').mp hmem with ⟨τ', t, hτ't, heq⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      obtain ⟨q₀, hq₀P, hq₀eq⟩ := iso.isBij.2 q (ple_mem_left ℚ hqp)
      have htP : t ∈ₘ ℙ.P := (isPName_of_mem ℙ hτ' hτ't).2
      obtain ⟨r, σ', s, hrq₀, hσ's, hrs, hfeq⟩ :=
        h2 τ' t hτ't q₀ ((iso.map_le q₀ p hq₀P hpP).mpr (hq₀eq.symm ▸ hqp))
          ((iso.map_le q₀ t hq₀P htP).mpr (hq₀eq.symm ▸ hqt))
      have hrP : r ∈ₘ ℙ.P := ple_mem_left ℙ hrq₀
      have hsP : s ∈ₘ ℙ.P := (isPName_of_mem ℙ hσ' hσ's).2
      exact ⟨iso.e ⬝ₘ r, iso.mapName σ', iso.e ⬝ₘ s,
        hq₀eq ▸ (iso.map_le r q₀ hrP hq₀P).mp hrq₀,
        (iso.mem_mapName hσ').mpr ⟨σ', s, hσ's, rfl⟩,
        (iso.map_le r s hrP hsP).mp hrs,
        forcesEq_symm ℚ ((hsub σ' s τ' t hσ's hτ't r hrP).mp (forcesEq_symm ℙ hfeq))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun σ' s hσ's q hqp hqs => ?_, fun τ' t hτ't q hqp hqt => ?_⟩
    · have hqP : q ∈ₘ ℙ.P := ple_mem_left ℙ hqp
      have hsP : s ∈ₘ ℙ.P := (isPName_of_mem ℙ hσ' hσ's).2
      obtain ⟨rq, τq, tq, hrqq, hmem, hrqtq, hfeq⟩ :=
        h1 (iso.mapName σ') (iso.e ⬝ₘ s) ((iso.mem_mapName hσ').mpr ⟨σ', s, hσ's, rfl⟩)
          (iso.e ⬝ₘ q) ((iso.map_le q p hqP hpP).mp hqp) ((iso.map_le q s hqP hsP).mp hqs)
      rcases (iso.mem_mapName hτ').mp hmem with ⟨τ', t, hτ't, heq⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      obtain ⟨r, hrP, hreq⟩ := iso.isBij.2 rq (ple_mem_left ℚ hrqq)
      have htP : t ∈ₘ ℙ.P := (isPName_of_mem ℙ hτ' hτ't).2
      exact ⟨r, τ', t, (iso.map_le r q hrP hqP).mpr (hreq.symm ▸ hrqq), hτ't,
        (iso.map_le r t hrP htP).mpr (hreq.symm ▸ hrqtq),
        (hsub σ' s τ' t hσ's hτ't r hrP).mpr (hreq.symm ▸ hfeq)⟩
    · have hqP : q ∈ₘ ℙ.P := ple_mem_left ℙ hqp
      have htP : t ∈ₘ ℙ.P := (isPName_of_mem ℙ hτ' hτ't).2
      obtain ⟨rq, σq, sq, hrqq, hmem, hrqsq, hfeq⟩ :=
        h2 (iso.mapName τ') (iso.e ⬝ₘ t) ((iso.mem_mapName hτ').mpr ⟨τ', t, hτ't, rfl⟩)
          (iso.e ⬝ₘ q) ((iso.map_le q p hqP hpP).mp hqp) ((iso.map_le q t hqP htP).mp hqt)
      rcases (iso.mem_mapName hσ').mp hmem with ⟨σ', s, hσ's, heq⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      obtain ⟨r, hrP, hreq⟩ := iso.isBij.2 rq (ple_mem_left ℚ hrqq)
      have hsP : s ∈ₘ ℙ.P := (isPName_of_mem ℙ hσ' hσ's).2
      exact ⟨r, σ', s, (iso.map_le r q hrP hqP).mpr (hreq.symm ▸ hrqq), hσ's,
        (iso.map_le r s hrP hsP).mpr (hreq.symm ▸ hrqsq),
        forcesEq_symm ℙ ((hsub σ' s τ' t hσ's hτ't r hrP).mpr (forcesEq_symm ℚ (hreq.symm ▸ hfeq)))⟩

lemma forcesMem_mapName {p σ τ : M} (hp : p ∈ₘ ℙ.P) (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    ForcesMem ℙ p σ τ ↔ ForcesMem ℚ (iso.e ⬝ₘ p) (iso.mapName σ) (iso.mapName τ) := by
  constructor
  · intro h
    refine ⟨iso.map_mem hp, iso.isPName_mapName hσ, iso.isPName_mapName hτ, fun q hqp => ?_⟩
    obtain ⟨q₀, hq₀P, hq₀eq⟩ := iso.isBij.2 q (ple_mem_left ℚ hqp)
    obtain ⟨r, π, s, hrq₀, hπs, hrs, hfeq⟩ := h.2.2.2 q₀ ((iso.map_le q₀ p hq₀P hp).mpr (hq₀eq.symm ▸ hqp))
    have hrP : r ∈ₘ ℙ.P := ple_mem_left ℙ hrq₀
    exact ⟨iso.e ⬝ₘ r, iso.mapName π, iso.e ⬝ₘ s,
      hq₀eq ▸ (iso.map_le r q₀ hrP hq₀P).mp hrq₀,
      (iso.mem_mapName hτ).mpr ⟨π, s, hπs, rfl⟩,
      (iso.map_le r s hrP (isPName_of_mem ℙ hτ hπs).2).mp hrs,
      (iso.forcesEq_mapName hrP hσ (isPName_of_mem ℙ hτ hπs).1).mp hfeq⟩
  · intro h
    refine ⟨hp, hσ, hτ, fun q hqp => ?_⟩
    have hqP : q ∈ₘ ℙ.P := ple_mem_left ℙ hqp
    obtain ⟨rq, πq, sq, hrqq, hmem, hrqsq, hfeq⟩ := h.2.2.2 (iso.e ⬝ₘ q) ((iso.map_le q p hqP hp).mp hqp)
    rcases (iso.mem_mapName hτ).mp hmem with ⟨π, s, hπs, heq⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    obtain ⟨r, hrP, hreq⟩ := iso.isBij.2 rq (ple_mem_left ℚ hrqq)
    exact ⟨r, π, s, (iso.map_le r q hrP hqP).mpr (hreq.symm ▸ hrqq), hπs,
      (iso.map_le r s hrP (isPName_of_mem ℙ hτ hπs).2).mpr (hreq.symm ▸ hrqsq),
      (iso.forcesEq_mapName hrP hσ (isPName_of_mem ℙ hτ hπs).1).mpr (hreq.symm ▸ hfeq)⟩

/-- `L_ZFC`-isomorphism `ForcingExt ℙ hG ≃[L_ZFC] ForcingExt ℚ (iso.isGenericFilter_push hG)`
induced by a forcing poset isomorphism `iso : ForcingPosetIso ℙ ℚ`. -/
noncomputable def forcingExtEquiv {G : Set M} (hG : IsGenericFilter ℙ G) :
    ForcingExt ℙ hG ≃[L_ZFC] ForcingExt ℚ (iso.isGenericFilter_push hG) := by
  let hG' := iso.isGenericFilter_push hG
  let fwd : ForcingExt ℙ hG → ForcingExt ℚ hG' :=
    Quotient.lift (fun σ : PName ℙ => mkExt ℚ hG' ⟨iso.mapName σ.1, iso.isPName_mapName σ.2⟩)
      (fun σ τ ⟨p, hpG, hfeq⟩ => (mkExt_eq_iff ℚ hG' _ _).mpr
        ⟨iso.e ⬝ₘ p, ⟨p, hpG, rfl⟩, (iso.forcesEq_mapName (hG.sub_P p hpG) σ.2 τ.2).mp hfeq⟩)
  let bwd : ForcingExt ℚ hG' → ForcingExt ℙ hG :=
    Quotient.lift (fun σ : PName ℚ => mkExt ℙ hG ⟨iso.symm.mapName σ.1, iso.symm.isPName_mapName σ.2⟩)
      (fun σ τ ⟨q, hqG', hfeq⟩ => (mkExt_eq_iff ℙ hG _ _).mpr <| by
        rcases hqG' with ⟨p, hpG, rfl⟩
        refine ⟨p, hpG, ?_⟩
        have h1 := (iso.symm.forcesEq_mapName (iso.map_mem (hG.sub_P p hpG)) σ.2 τ.2).mp hfeq
        rwa [show iso.symm.e = invFuncM iso.e ℚ.P from rfl,
             appM_invFuncM_left iso.isBij (hG.sub_P p hpG)] at h1)
  have hleft : Function.LeftInverse bwd fwd := fun a => by
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep a
    exact congrArg (mkExt ℙ hG) (Subtype.ext (iso.mapName_symm_mapName σ.2))
  have hright : Function.RightInverse bwd fwd := fun b => by
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep b
    have hsymm_eq : iso.symm.symm.mapName (iso.symm.mapName σ.1) = σ.1 :=
      iso.symm.mapName_symm_mapName σ.2
    have hinv_e : iso.symm.symm.e = iso.e :=
      isFuncM_ext iso.symm.symm.isBij.1.1 iso.isBij.1.1 fun p hp => by
        show invFuncM (invFuncM iso.e ℚ.P) ℙ.P ⬝ₘ p = iso.e ⬝ₘ p
        have h1 := appM_invFuncM_right iso.symm.isBij hp
        have h2 := appM_invFuncM_left iso.isBij hp
        exact iso.symm.isBij.1.2 _ (appM_mem (isBijM_invFuncM iso.symm.isBij).1.1 hp) _
          (iso.map_mem hp) (h1.trans h2.symm)
    have hsame : iso.symm.symm = iso := by
      cases iso
      simp only [symm, ForcingPosetIso.mk.injEq] at hinv_e ⊢
      exact hinv_e
    have hmap_eq : iso.mapName (iso.symm.mapName σ.1) = σ.1 :=
      (congrArg (fun k : ForcingPosetIso ℙ ℚ => k.mapName (iso.symm.mapName σ.1)) hsame.symm).trans hsymm_eq
    exact congrArg (mkExt ℚ hG') (Subtype.ext hmap_eq)
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_fun' := fun f _ => f.elim
      map_rel' := fun {l} R xs => ?_ }
  match l, R with
  | 2, PUnit.unit =>
    change memExt ℚ hG' (fwd (xs 0)) (fwd (xs 1)) ↔ memExt ℙ hG (xs 0) (xs 1)
    obtain ⟨σ, hσ⟩ := Quotient.exists_rep (xs 0)
    obtain ⟨τ, hτ⟩ := Quotient.exists_rep (xs 1)
    rw [← hσ, ← hτ]
    change (mkExt ℚ hG' ⟨iso.mapName σ.1, iso.isPName_mapName σ.2⟩ ∈ₘ
        mkExt ℚ hG' ⟨iso.mapName τ.1, iso.isPName_mapName τ.2⟩) ↔
      (mkExt ℙ hG σ ∈ₘ mkExt ℙ hG τ)
    rw [mkExt_mem_iff ℚ hG', mkExt_mem_iff ℙ hG]
    constructor
    · rintro ⟨q, ⟨p, hpG, rfl⟩, hfm⟩
      exact ⟨p, hpG, (iso.forcesMem_mapName (hG.sub_P p hpG) σ.2 τ.2).mpr hfm⟩
    · rintro ⟨p, hpG, hfm⟩
      exact ⟨iso.e ⬝ₘ p, ⟨p, hpG, rfl⟩, (iso.forcesMem_mapName (hG.sub_P p hpG) σ.2 τ.2).mp hfm⟩
  | 0, R => exact R.elim
  | 1, R => exact R.elim
  | _ + 3, R => exact R.elim

lemma forcingExtEquiv_embedG {G : Set M} (hG : IsGenericFilter ℙ G) (x : M) :
    iso.forcingExtEquiv hG (embedG ℙ hG x) = embedG ℚ (iso.isGenericFilter_push hG) x :=
  congrArg (mkExt ℚ (iso.isGenericFilter_push hG)) (Subtype.ext (iso.mapName_checkM x))

lemma forcingExtEquiv_mem_iff {G : Set M} (hG : IsGenericFilter ℙ G)
    (a b : ForcingExt ℙ hG) :
    iso.forcingExtEquiv hG a ∈ₘ iso.forcingExtEquiv hG b ↔ a ∈ₘ b := by
  have h := (iso.forcingExtEquiv hG).map_rel' memRel ![a, b]
  have hvec : (fun i : Fin 2 => iso.forcingExtEquiv hG (![a, b] i)) =
      ![iso.forcingExtEquiv hG a, iso.forcingExtEquiv hG b] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
  change Structure.RelMap memRel ![iso.forcingExtEquiv hG a, iso.forcingExtEquiv hG b] ↔
    Structure.RelMap memRel ![a, b]
  rw [← hvec]
  exact h

lemma cardinal_iff_of_posetIso {G : Set M} (hG : IsGenericFilter ℙ G) (lam : M) :
    IsCardinalM (embedG ℙ hG lam) ↔ IsCardinalM (embedG ℚ (iso.isGenericFilter_push hG) lam) := by
  let e := iso.forcingExtEquiv hG
  have h1 := StrongHomClass.realize_boundedFormula e (isCardinalF (n := 1) 0) (v := Empty.elim)
    (xs := ![embedG ℙ hG lam])
  have hvec : (e ∘ ![embedG ℙ hG lam]) = ![embedG ℚ (iso.isGenericFilter_push hG) lam] := by
    funext i; refine Fin.cases (iso.forcingExtEquiv_embedG hG lam) (fun j => j.elim0) i
  have h2 := realize_isCardinalF_iff (M := ForcingExt ℙ hG) (n := 1) 0 Empty.elim ![embedG ℙ hG lam]
  have h3 := realize_isCardinalF_iff (M := ForcingExt ℚ (iso.isGenericFilter_push hG)) (n := 1) 0
    Empty.elim ![embedG ℚ (iso.isGenericFilter_push hG) lam]
  rw [hvec, Subsingleton.elim (e ∘ Empty.elim) Empty.elim] at h1
  exact h2.symm.trans (h1.symm.trans h3)

end ForcingPosetIso

/-! ### 2. Product Forcing Poset `prodPoset`, Projections, and Generic Factoring -/

lemma def1_prodLe (ℙ₁ ℙ₂ : ForcingPoset M) :
    Def1 M (fun x => ple ℙ₁ (fstM (fstM x)) (fstM (sndM x)) ∧ ple ℙ₂ (sndM (fstM x)) (sndM (sndM x))) := by
  have h1 : Def1 M (fun x => ple ℙ₁ (fstM (fstM x)) (fstM (sndM x))) := by
    have h3 : Def3 M (fun x a b => fstM (fstM x) = a ∧ fstM (sndM x) = b ∧ ple ℙ₁ a b) :=
      (Def3.of_def2_01 (DefFn1.comp defFn1_fstM defFn1_fstM)).and
        ((Def3.of_def2_02 (DefFn1.comp defFn1_sndM defFn1_fstM)).and (Def3.of_def2_12 (def2_ple ℙ₁)))
    exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun x =>
      ⟨fun ⟨a, b, ha, hb, hle⟩ => by rw [← ha, ← hb] at hle; exact hle,
       fun h => ⟨fstM (fstM x), fstM (sndM x), rfl, rfl, h⟩⟩
  have h2 : Def1 M (fun x => ple ℙ₂ (sndM (fstM x)) (sndM (sndM x))) := by
    have h3 : Def3 M (fun x a b => sndM (fstM x) = a ∧ sndM (sndM x) = b ∧ ple ℙ₂ a b) :=
      (Def3.of_def2_01 (DefFn1.comp defFn1_fstM defFn1_sndM)).and
        ((Def3.of_def2_02 (DefFn1.comp defFn1_sndM defFn1_sndM)).and (Def3.of_def2_12 (def2_ple ℙ₂)))
    exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun x =>
      ⟨fun ⟨a, b, ha, hb, hle⟩ => by rw [← ha, ← hb] at hle; exact hle,
       fun h => ⟨sndM (fstM x), sndM (sndM x), rfl, rfl, h⟩⟩
  exact h1.and h2

/-- Product forcing preorder `prodPoset ℙ₁ ℙ₂` with carrier `ℙ₁.P ×ₘ ℙ₂.P` and coordinatewise order. -/
noncomputable def prodPoset (ℙ₁ ℙ₂ : ForcingPoset M) : ForcingPoset M where
  P := ℙ₁.P ×ₘ ℙ₂.P
  le := sepM ((ℙ₁.P ×ₘ ℙ₂.P) ×ₘ (ℙ₁.P ×ₘ ℙ₂.P)) (def1_prodLe ℙ₁ ℙ₂)
  one := opairM ℙ₁.one ℙ₂.one
  one_mem := opairM_mem_prodM.mpr ⟨ℙ₁.one_mem, ℙ₂.one_mem⟩
  le_sub := sepM_sub (def1_prodLe ℙ₁ ℙ₂)
  refl := fun p hp => by
    rcases mem_prodM.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    refine (mem_sepM (def1_prodLe ℙ₁ ℙ₂)).mpr ⟨opairM_mem_prodM.mpr ⟨hp, hp⟩, ?_, ?_⟩
    · simp only [fstM_opairM, sndM_opairM]; exact ple_refl ℙ₁ hp₁
    · simp only [fstM_opairM, sndM_opairM]; exact ple_refl ℙ₂ hp₂
  trans := fun p q r hpq hqr => by
    obtain ⟨hpq_prod, h1_pq, h2_pq⟩ := (mem_sepM (def1_prodLe ℙ₁ ℙ₂)).mp hpq
    obtain ⟨hqr_prod, h1_qr, h2_qr⟩ := (mem_sepM (def1_prodLe ℙ₁ ℙ₂)).mp hqr
    rw [fstM_opairM, sndM_opairM] at h1_pq h2_pq h1_qr h2_qr
    refine (mem_sepM (def1_prodLe ℙ₁ ℙ₂)).mpr ⟨opairM_mem_prodM.mpr
      ⟨(opairM_mem_prodM.mp hpq_prod).1, (opairM_mem_prodM.mp hqr_prod).2⟩, ?_, ?_⟩
    · rw [fstM_opairM, sndM_opairM]; exact ple_trans ℙ₁ h1_pq h1_qr
    · rw [fstM_opairM, sndM_opairM]; exact ple_trans ℙ₂ h2_pq h2_qr
  le_one := fun p hp => by
    rcases mem_prodM.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    refine (mem_sepM (def1_prodLe ℙ₁ ℙ₂)).mpr ⟨opairM_mem_prodM.mpr ⟨hp, opairM_mem_prodM.mpr ⟨ℙ₁.one_mem, ℙ₂.one_mem⟩⟩, ?_, ?_⟩
    · rw [fstM_opairM, sndM_opairM, fstM_opairM, fstM_opairM]; exact ple_one ℙ₁ hp₁
    · rw [fstM_opairM, sndM_opairM, sndM_opairM, sndM_opairM]; exact ple_one ℙ₂ hp₂

lemma ple_prodPoset_iff {ℙ₁ ℙ₂ : ForcingPoset M} {q₁ q₂ p₁ p₂ : M} :
    ple (prodPoset ℙ₁ ℙ₂) (opairM q₁ q₂) (opairM p₁ p₂) ↔ ple ℙ₁ q₁ p₁ ∧ ple ℙ₂ q₂ p₂ := by
  rw [ple, prodPoset, mem_sepM, opairM_mem_prodM, opairM_mem_prodM, opairM_mem_prodM]
  simp only [fstM_opairM, sndM_opairM]
  exact ⟨fun h => h.2, fun ⟨h1, h2⟩ =>
    ⟨⟨⟨ple_mem_left ℙ₁ h1, ple_mem_left ℙ₂ h2⟩, ⟨ple_mem_right ℙ₁ h1, ple_mem_right ℙ₂ h2⟩⟩, h1, h2⟩⟩

/-- Symmetry isomorphism `prodPoset ℙ₁ ℙ₂ ≃ prodPoset ℙ₂ ℙ₁`. -/
noncomputable def prodPoset_symm (ℙ₁ ℙ₂ : ForcingPoset M) :
    ForcingPosetIso (prodPoset ℙ₁ ℙ₂) (prodPoset ℙ₂ ℙ₁) where
  e := mkFuncM (ℙ₁.P ×ₘ ℙ₂.P) (DefFn1.comp2 defFn1_sndM defFn1_fstM defFn2_opairM)
  isBij := by
    have hsw_def : DefFn1 M (fun p => opairM (sndM p) (fstM p)) :=
      DefFn1.comp2 defFn1_sndM defFn1_fstM defFn2_opairM
    have hsw_mem : ∀ p : M, p ∈ₘ (ℙ₁.P ×ₘ ℙ₂.P) → opairM (sndM p) (fstM p) ∈ₘ (ℙ₂.P ×ₘ ℙ₁.P) := by
      intro p hp
      rcases mem_prodM.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      rw [fstM_opairM, sndM_opairM]; exact opairM_mem_prodM.mpr ⟨hp₂, hp₁⟩
    refine ⟨⟨isFuncM_mkFuncM hsw_def hsw_mem, fun x hx y hy heq => ?_⟩, fun q hq => ?_⟩
    · rw [appM_mkFuncM hsw_def hsw_mem hx, appM_mkFuncM hsw_def hsw_mem hy] at heq
      rcases mem_prodM.mp hx with ⟨x₁, _, x₂, _, rfl⟩
      rcases mem_prodM.mp hy with ⟨y₁, _, y₂, _, rfl⟩
      rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at heq
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      rfl
    · rcases mem_prodM.mp hq with ⟨q₂, hq₂, q₁, hq₁, rfl⟩
      refine ⟨opairM q₁ q₂, opairM_mem_prodM.mpr ⟨hq₁, hq₂⟩, ?_⟩
      rw [appM_mkFuncM hsw_def hsw_mem (opairM_mem_prodM.mpr ⟨hq₁, hq₂⟩), fstM_opairM, sndM_opairM]
  map_le := fun q p hq hp => by
    have hsw_def : DefFn1 M (fun x => opairM (sndM x) (fstM x)) :=
      DefFn1.comp2 defFn1_sndM defFn1_fstM defFn2_opairM
    have hsw_mem : ∀ x : M, x ∈ₘ (ℙ₁.P ×ₘ ℙ₂.P) → opairM (sndM x) (fstM x) ∈ₘ (ℙ₂.P ×ₘ ℙ₁.P) := by
      intro x hx
      rcases mem_prodM.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [fstM_opairM, sndM_opairM]; exact opairM_mem_prodM.mpr ⟨hx₂, hx₁⟩
    rcases mem_prodM.mp hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    rcases mem_prodM.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [appM_mkFuncM hsw_def hsw_mem hq, appM_mkFuncM hsw_def hsw_mem hp,
        fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM,
        ple_prodPoset_iff, ple_prodPoset_iff, and_comm]
  map_one := by
    have hsw_def : DefFn1 M (fun x => opairM (sndM x) (fstM x)) :=
      DefFn1.comp2 defFn1_sndM defFn1_fstM defFn2_opairM
    have hsw_mem : ∀ x : M, x ∈ₘ (ℙ₁.P ×ₘ ℙ₂.P) → opairM (sndM x) (fstM x) ∈ₘ (ℙ₂.P ×ₘ ℙ₁.P) := by
      intro x hx
      rcases mem_prodM.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [fstM_opairM, sndM_opairM]; exact opairM_mem_prodM.mpr ⟨hx₂, hx₁⟩
    change (mkFuncM (ℙ₁.P ×ₘ ℙ₂.P) hsw_def ⬝ₘ opairM ℙ₁.one ℙ₂.one) = opairM ℙ₂.one ℙ₁.one
    rw [appM_mkFuncM hsw_def hsw_mem (opairM_mem_prodM.mpr ⟨ℙ₁.one_mem, ℙ₂.one_mem⟩),
        fstM_opairM, sndM_opairM]

/-- Left projection `projLeftG G` of a generic filter `G` on `prodPoset ℙ₁ ℙ₂`. -/
def projLeftG (G : Set M) : Set M :=
  {p₁ : M | ∃ p₂ : M, opairM p₁ p₂ ∈ G}

/-- Right projection `projRightG G` of a generic filter `G` on `prodPoset ℙ₁ ℙ₂`. -/
def projRightG (G : Set M) : Set M :=
  {p₂ : M | ∃ p₁ : M, opairM p₁ p₂ ∈ G}

lemma mem_prod_generic_iff {ℙ₁ ℙ₂ : ForcingPoset M} {G : Set M}
    (hG : IsGenericFilter (prodPoset ℙ₁ ℙ₂) G) {p₁ p₂ : M} :
    opairM p₁ p₂ ∈ G ↔ p₁ ∈ projLeftG G ∧ p₂ ∈ projRightG G := by
  constructor
  · intro h; exact ⟨⟨p₂, h⟩, ⟨p₁, h⟩⟩
  · rintro ⟨⟨q₂, h1⟩, ⟨q₁, h2⟩⟩
    obtain ⟨r, hrG, hr1, hr2⟩ := hG.compat h1 h2
    rcases mem_prodM.mp (hG.sub_P r hrG) with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
    have hp₁ : p₁ ∈ₘ ℙ₁.P := (opairM_mem_prodM.mp (hG.sub_P _ h1)).1
    have hp₂ : p₂ ∈ₘ ℙ₂.P := (opairM_mem_prodM.mp (hG.sub_P _ h2)).2
    have hle1 : ple ℙ₁ r₁ p₁ := (ple_prodPoset_iff.mp hr1).1
    have hle2 : ple ℙ₂ r₂ p₂ := (ple_prodPoset_iff.mp hr2).2
    exact hG.upward hrG (opairM_mem_prodM.mpr ⟨hp₁, hp₂⟩) (ple_prodPoset_iff.mpr ⟨hle1, hle2⟩)

lemma isGenericFilter_projLeftG {ℙ₁ ℙ₂ : ForcingPoset M} {G : Set M}
    (hG : IsGenericFilter (prodPoset ℙ₁ ℙ₂) G) :
    IsGenericFilter ℙ₁ (projLeftG G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro p₁ ⟨p₂, h⟩; exact (opairM_mem_prodM.mp (hG.sub_P _ h)).1
  · exact ⟨ℙ₁.one, ℙ₂.one, hG.one_mem⟩
  · rintro p₁ q₁ ⟨p₂, h⟩ hq₁ hle
    have hp₂ : p₂ ∈ₘ ℙ₂.P := (opairM_mem_prodM.mp (hG.sub_P _ h)).2
    exact ⟨p₂, hG.upward h (opairM_mem_prodM.mpr ⟨hq₁, hp₂⟩) (ple_prodPoset_iff.mpr ⟨hle, ple_refl ℙ₂ hp₂⟩)⟩
  · rintro p₁ q₁ ⟨p₂, h1⟩ ⟨q₂, h2⟩
    obtain ⟨r, hrG, hr1, hr2⟩ := hG.compat h1 h2
    rcases mem_prodM.mp (hG.sub_P r hrG) with ⟨r₁, _, r₂, _, rfl⟩
    exact ⟨r₁, ⟨r₂, hrG⟩, (ple_prodPoset_iff.mp hr1).1, (ple_prodPoset_iff.mp hr2).1⟩
  · intro D hD
    have hDP_dense : IsDenseM (prodPoset ℙ₁ ℙ₂) (D ×ₘ ℙ₂.P) := by
      refine ⟨fun x hx => ?_, fun p hp => ?_⟩
      · rcases mem_prodM.mp hx with ⟨d, hd, q, hq, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hD.1 d hd, hq⟩
      · rcases mem_prodM.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        obtain ⟨q₁, hq₁D, hq₁p₁⟩ := hD.2 p₁ hp₁
        exact ⟨opairM q₁ p₂, opairM_mem_prodM.mpr ⟨hq₁D, hp₂⟩, ple_prodPoset_iff.mpr ⟨hq₁p₁, ple_refl ℙ₂ hp₂⟩⟩
    obtain ⟨r, hrG, hrDP⟩ := hG.generic (D ×ₘ ℙ₂.P) hDP_dense
    rcases mem_prodM.mp hrDP with ⟨d, hdD, p₂, _, rfl⟩
    exact ⟨d, ⟨p₂, hrG⟩, hdD⟩

lemma isGenericFilter_projRightG {ℙ₁ ℙ₂ : ForcingPoset M} {G : Set M}
    (hG : IsGenericFilter (prodPoset ℙ₁ ℙ₂) G) :
    IsGenericFilter ℙ₂ (projRightG G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro p₂ ⟨p₁, h⟩; exact (opairM_mem_prodM.mp (hG.sub_P _ h)).2
  · exact ⟨ℙ₂.one, ℙ₁.one, hG.one_mem⟩
  · rintro p₂ q₂ ⟨p₁, h⟩ hq₂ hle
    have hp₁ : p₁ ∈ₘ ℙ₁.P := (opairM_mem_prodM.mp (hG.sub_P _ h)).1
    exact ⟨p₁, hG.upward h (opairM_mem_prodM.mpr ⟨hp₁, hq₂⟩) (ple_prodPoset_iff.mpr ⟨ple_refl ℙ₁ hp₁, hle⟩)⟩
  · rintro p₂ q₂ ⟨p₁, h1⟩ ⟨q₁, h2⟩
    obtain ⟨r, hrG, hr1, hr2⟩ := hG.compat h1 h2
    rcases mem_prodM.mp (hG.sub_P r hrG) with ⟨r₁, _, r₂, _, rfl⟩
    exact ⟨r₂, ⟨r₁, hrG⟩, (ple_prodPoset_iff.mp hr1).2, (ple_prodPoset_iff.mp hr2).2⟩
  · intro D hD
    have hPD_dense : IsDenseM (prodPoset ℙ₁ ℙ₂) (ℙ₁.P ×ₘ D) := by
      refine ⟨fun x hx => ?_, fun p hp => ?_⟩
      · rcases mem_prodM.mp hx with ⟨q, hq, d, hd, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hq, hD.1 d hd⟩
      · rcases mem_prodM.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        obtain ⟨q₂, hq₂D, hq₂p₂⟩ := hD.2 p₂ hp₂
        exact ⟨opairM p₁ q₂, opairM_mem_prodM.mpr ⟨hp₁, hq₂D⟩, ple_prodPoset_iff.mpr ⟨ple_refl ℙ₁ hp₁, hq₂p₂⟩⟩
    obtain ⟨r, hrG, hrPD⟩ := hG.generic (ℙ₁.P ×ₘ D) hPD_dense
    rcases mem_prodM.mp hrPD with ⟨p₁, _, d, hdD, rfl⟩
    exact ⟨d, ⟨p₁, hrG⟩, hdD⟩

/-- Embed a ground-model forcing poset `ℙ₂` into the generic extension `ForcingExt ℙ₁ hG₁`. -/
noncomputable def embedPoset (ℙ₁ : ForcingPoset M) {G₁ : Set M} (hG₁ : IsGenericFilter ℙ₁ G₁)
    (ℙ₂ : ForcingPoset M) : ForcingPoset (ForcingExt ℙ₁ hG₁) where
  P := embedG ℙ₁ hG₁ ℙ₂.P
  le := embedG ℙ₁ hG₁ ℙ₂.le
  one := embedG ℙ₁ hG₁ ℙ₂.one
  one_mem := (embedG_mem_iff ℙ₁ hG₁).mpr ℙ₂.one_mem
  le_sub := embedG_prodM ℙ₁ hG₁ ℙ₂.P ℙ₂.P ▸ (embedG_subM ℙ₁ hG₁).mpr ℙ₂.le_sub
  refl := fun p' hp' => by
    rcases (mem_embedG_iff ℙ₁ hG₁ p' ℙ₂.P).mp hp' with ⟨p, hp, rfl⟩
    rw [← embedG_opairM ℙ₁ hG₁]
    exact (embedG_mem_iff ℙ₁ hG₁).mpr (ℙ₂.refl p hp)
  trans := fun p' q' r' hpq hqr => by
    have hpq_prod := (embedG_prodM ℙ₁ hG₁ ℙ₂.P ℙ₂.P ▸ (embedG_subM ℙ₁ hG₁).mpr ℙ₂.le_sub) _ hpq
    have hqr_prod := (embedG_prodM ℙ₁ hG₁ ℙ₂.P ℙ₂.P ▸ (embedG_subM ℙ₁ hG₁).mpr ℙ₂.le_sub) _ hqr
    rcases (mem_embedG_iff ℙ₁ hG₁ p' ℙ₂.P).mp (opairM_mem_prodM.mp hpq_prod).1 with ⟨p, _, rfl⟩
    rcases (mem_embedG_iff ℙ₁ hG₁ q' ℙ₂.P).mp (opairM_mem_prodM.mp hpq_prod).2 with ⟨q, _, rfl⟩
    rcases (mem_embedG_iff ℙ₁ hG₁ r' ℙ₂.P).mp (opairM_mem_prodM.mp hqr_prod).2 with ⟨r, _, rfl⟩
    rw [← embedG_opairM ℙ₁ hG₁] at hpq hqr ⊢
    exact (embedG_mem_iff ℙ₁ hG₁).mpr (ℙ₂.trans p q r ((embedG_mem_iff ℙ₁ hG₁).mp hpq) ((embedG_mem_iff ℙ₁ hG₁).mp hqr))
  le_one := fun p' hp' => by
    rcases (mem_embedG_iff ℙ₁ hG₁ p' ℙ₂.P).mp hp' with ⟨p, hp, rfl⟩
    rw [← embedG_opairM ℙ₁ hG₁]
    exact (embedG_mem_iff ℙ₁ hG₁).mpr (ℙ₂.le_one p hp)

/-- **Product Generic Factoring**: if `G` is `M`-generic for `prodPoset ℙ₁ ℙ₂`, then
`embedG ℙ₁ hG₁ '' projRightG G` is `(ForcingExt ℙ₁ hG₁)`-generic for `embedPoset ℙ₁ hG₁ ℙ₂`. -/
theorem isGenericFilter_prod_right_in_ext [Countable M] {ℙ₁ ℙ₂ : ForcingPoset M} {G : Set M}
    (hG : IsGenericFilter (prodPoset ℙ₁ ℙ₂) G) :
    IsGenericFilter (embedPoset ℙ₁ (isGenericFilter_projLeftG hG) ℙ₂)
      (embedG ℙ₁ (isGenericFilter_projLeftG hG) '' projRightG G) := by
  let hG₁ := isGenericFilter_projLeftG hG
  let hG₂ := isGenericFilter_projRightG hG
  let ℙ₂' := embedPoset ℙ₁ hG₁ ℙ₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p₂, hp₂, rfl⟩
    exact (embedG_mem_iff ℙ₁ hG₁).mpr (hG₂.sub_P p₂ hp₂)
  · obtain ⟨p₂, hp₂⟩ := hG₂.nonempty
    exact ⟨embedG ℙ₁ hG₁ p₂, p₂, hp₂, rfl⟩
  · rintro _ q' ⟨p₂, hp₂, rfl⟩ hq' hle
    rcases (mem_embedG_iff ℙ₁ hG₁ q' ℙ₂.P).mp hq' with ⟨q₂, hq₂, rfl⟩
    have hle2 : ple ℙ₂ p₂ q₂ := by
      change opairM (embedG ℙ₁ hG₁ p₂) (embedG ℙ₁ hG₁ q₂) ∈ₘ embedG ℙ₁ hG₁ ℙ₂.le at hle
      rw [← embedG_opairM ℙ₁ hG₁] at hle
      exact (embedG_mem_iff ℙ₁ hG₁).mp hle
    exact ⟨q₂, hG₂.upward hp₂ hq₂ hle2, rfl⟩
  · rintro _ _ ⟨p₂, hp₂, rfl⟩ ⟨q₂, hq₂, rfl⟩
    obtain ⟨r₂, hr₂, hrp, hrq⟩ := hG₂.compat hp₂ hq₂
    refine ⟨embedG ℙ₁ hG₁ r₂, ⟨r₂, hr₂, rfl⟩, ?_, ?_⟩
    · change opairM (embedG ℙ₁ hG₁ r₂) (embedG ℙ₁ hG₁ p₂) ∈ₘ embedG ℙ₁ hG₁ ℙ₂.le
      rw [← embedG_opairM ℙ₁ hG₁]; exact (embedG_mem_iff ℙ₁ hG₁).mpr hrp
    · change opairM (embedG ℙ₁ hG₁ r₂) (embedG ℙ₁ hG₁ q₂) ∈ₘ embedG ℙ₁ hG₁ ℙ₂.le
      rw [← embedG_opairM ℙ₁ hG₁]; exact (embedG_mem_iff ℙ₁ hG₁).mpr hrq
  · intro D' hD'
    obtain ⟨Ddot, rfl⟩ := Quotient.exists_rep D'
    change IsDenseM ℙ₂' (mkExt ℙ₁ hG₁ Ddot) at hD'
    -- First-order formula expressing `IsDenseM (P, le) D` in context `Fin 3` (`0 = P, 1 = le, 2 = D`)!
    let denseF : L_ZFC.BoundedFormula Empty 3 :=
      subF 2 0 ⊓ ballF 0 (bexF (2 : Fin 4) (memOpairF (1 : Fin 5) z0 z1))
    let tupD : Fin 3 → PName ℙ₁ :=
      ![⟨checkM ℙ₁ ℙ₂.P, isPName_checkM ℙ₁ ℙ₂.P⟩, ⟨checkM ℙ₁ ℙ₂.le, isPName_checkM ℙ₁ ℙ₂.le⟩, Ddot]
    have hreal_dense : ∀ {H : Set M} (hH : IsGenericFilter ℙ₁ H) (PA leA DA : ForcingExt ℙ₁ hH),
        denseF.Realize Empty.elim ![PA, leA, DA] ↔
          DA ⊆ₘ PA ∧ ∀ p : ForcingExt ℙ₁ hH, p ∈ₘ PA → ∃ q : ForcingExt ℙ₁ hH, q ∈ₘ DA ∧ opairM q p ∈ₘ leA := by
      intro H hH PA leA DA
      simp only [denseF, BoundedFormula.realize_inf, realize_subF, realize_ballF, realize_bexF,
        realize_memOpairF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
      refine and_congr Iff.rfl (forall₂_congr fun p _ => exists_congr fun q => and_congr_right fun _ => ?_)
      constructor
      · rintro ⟨pr, hpr, s₁, s₂, hs₁, hs₂, hp⟩
        have h1 : s₁ = singM q := extM fun z => (hs₁ z).trans mem_singM.symm
        have h2 : s₂ = pairM q p := extM fun z => (hs₂ z).trans mem_pairM.symm
        have hpeq : pr = opairM q p := extM fun z => (hp z).trans (by rw [h1, h2, opairM, mem_pairM])
        exact hpeq ▸ hpr
      · intro h; exact ⟨opairM q p, h, singM q, pairM q p, fun _ => mem_singM, fun _ => mem_pairM, fun _ => mem_pairM⟩
    have hrealD : denseF.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ₁ hG₁ (tupD i)) := by
      have hvec : (fun i : Fin 3 => mkExt ℙ₁ hG₁ (tupD i)) =
          ![embedG ℙ₁ hG₁ ℙ₂.P, embedG ℙ₁ hG₁ ℙ₂.le, mkExt ℙ₁ hG₁ Ddot] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
      rw [hvec, hreal_dense hG₁]; exact hD'
    obtain ⟨p₁, hp₁G₁, hp₁D⟩ := (truth_lemma ℙ₁ hG₁ denseF tupD).mp hrealD
    have hvalD : (fun i : Fin 3 => (tupD i).1) = ![checkM ℙ₁ ℙ₂.P, checkM ℙ₁ ℙ₂.le, Ddot.1] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hvalD] at hp₁D
    -- Define `E := {⟨q₁, q₂⟩ ∈ₘ ℙ₁.P ×ₘ ℙ₂.P | (ple ℙ₁ q₁ p₁ ∧ ForcesMem ℙ₁ q₁ (checkM ℙ₁ q₂) Ddot.1) ∨ ¬ compat ℙ₁ q₁ p₁}`!
    have hE_def : Def1 M (fun x =>
        (ple ℙ₁ (fstM x) p₁ ∧ ForcesMem ℙ₁ (fstM x) (checkM ℙ₁ (sndM x)) Ddot.1) ∨
        ¬ Forcing.compat ℙ₁ (fstM x) p₁) := by
      have hfm : Def1 M (fun x => ForcesMem ℙ₁ (fstM x) (checkM ℙ₁ (sndM x)) Ddot.1) := by
        have h3 : Def3 M (fun x q c => fstM x = q ∧ checkM ℙ₁ (sndM x) = c ∧ ForcesMem ℙ₁ q c Ddot.1) :=
          (Def3.of_def2_01 defFn1_fstM).and
            ((Def3.of_def2_02 (DefFn1.comp defFn1_sndM (defFn1_checkM ℙ₁))).and
              (Def3.of_def2_12 (Def2.of_def3_third Ddot.1 (def3_forcesMem ℙ₁))))
        exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun x =>
          ⟨fun ⟨q, c, hq, hc, hm⟩ => by rw [← hq, ← hc] at hm; exact hm,
           fun h => ⟨fstM x, checkM ℙ₁ (sndM x), rfl, rfl, h⟩⟩
      exact ((Def1.comp_fn defFn1_fstM (Def1.of_def2_right p₁ (def2_ple ℙ₁))).and hfm).or
        (Def1.comp_fn defFn1_fstM (Def1.of_def2_right p₁ (def2_compat ℙ₁))).not
    set E := sepM (ℙ₁.P ×ₘ ℙ₂.P) hE_def
    have hE_dense : IsDenseM (prodPoset ℙ₁ ℙ₂) E := by
      refine ⟨sepM_sub hE_def, fun r hr => ?_⟩
      rcases mem_prodM.mp hr with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      by_cases hc : Forcing.compat ℙ₁ r₁ p₁
      · obtain ⟨u₁, hu₁, hu₁r₁, hu₁p₁⟩ := hc
        obtain ⟨H₁, hu₁H₁, hH₁⟩ := exists_generic_filter ℙ₁ hu₁
        have hp₁H₁ : p₁ ∈ H₁ := hH₁.upward hu₁H₁ (hG₁.sub_P p₁ hp₁G₁) hu₁p₁
        have hD_H₁ : IsDenseM (embedPoset ℙ₁ hH₁ ℙ₂) (mkExt ℙ₁ hH₁ Ddot) := by
          have hreal : denseF.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ₁ hH₁ (tupD i)) := by
            rw [truth_lemma ℙ₁ hH₁ denseF tupD, hvalD]; exact ⟨p₁, hp₁H₁, hp₁D⟩
          have hvec : (fun i : Fin 3 => mkExt ℙ₁ hH₁ (tupD i)) =
              ![embedG ℙ₁ hH₁ ℙ₂.P, embedG ℙ₁ hH₁ ℙ₂.le, mkExt ℙ₁ hH₁ Ddot] := by
            funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
          rw [hvec, hreal_dense hH₁] at hreal
          exact hreal
        obtain ⟨q₂', hq₂'D, hq₂'le⟩ := hD_H₁.2 (embedG ℙ₁ hH₁ r₂) ((embedG_mem_iff ℙ₁ hH₁).mpr hr₂)
        rcases (mem_embedG_iff ℙ₁ hH₁ q₂' ℙ₂.P).mp (hD_H₁.1 q₂' hq₂'D) with ⟨q₂, hq₂P, rfl⟩
        have hq₂r₂ : ple ℙ₂ q₂ r₂ := by
          change opairM (embedG ℙ₁ hH₁ q₂) (embedG ℙ₁ hH₁ r₂) ∈ₘ embedG ℙ₁ hH₁ ℙ₂.le at hq₂'le
          rw [← embedG_opairM ℙ₁ hH₁] at hq₂'le
          exact (embedG_mem_iff ℙ₁ hH₁).mp hq₂'le
        obtain ⟨v₁, hv₁H₁, hv₁fm⟩ := (mkExt_mem_iff ℙ₁ hH₁ ⟨checkM ℙ₁ q₂, isPName_checkM ℙ₁ q₂⟩ Ddot).mp hq₂'D
        obtain ⟨q₁, hq₁H₁, hq₁u₁, hq₁v₁⟩ := hH₁.compat hu₁H₁ hv₁H₁
        refine ⟨opairM q₁ q₂, (mem_sepM hE_def).mpr ⟨opairM_mem_prodM.mpr ⟨hH₁.sub_P q₁ hq₁H₁, hq₂P⟩, Or.inl ?_⟩,
          ple_prodPoset_iff.mpr ⟨ple_trans ℙ₁ hq₁u₁ hu₁r₁, hq₂r₂⟩⟩
        rw [fstM_opairM, sndM_opairM]
        exact ⟨ple_trans ℙ₁ hq₁u₁ hu₁p₁, forcesMem_le ℙ₁ hq₁v₁ hv₁fm⟩
      · refine ⟨opairM r₁ r₂, (mem_sepM hE_def).mpr ⟨hr, Or.inr ?_⟩, ple_refl (prodPoset ℙ₁ ℙ₂) hr⟩
        rw [fstM_opairM]; exact hc
    obtain ⟨r, hrG, hrE⟩ := hG.generic E hE_dense
    rcases mem_prodM.mp (hG.sub_P r hrG) with ⟨q₁, _, q₂, _, rfl⟩
    have hsp := ((mem_sepM hE_def).mp hrE).2
    rw [fstM_opairM, sndM_opairM] at hsp
    rcases hsp with ⟨_, hfm⟩ | hnc
    · have hq₁G₁ : q₁ ∈ projLeftG G := ⟨q₂, hrG⟩
      have hq₂G₂ : q₂ ∈ projRightG G := ⟨q₁, hrG⟩
      exact ⟨embedG ℙ₁ hG₁ q₂, ⟨q₂, hq₂G₂, rfl⟩,
        (mkExt_mem_iff ℙ₁ hG₁ ⟨checkM ℙ₁ q₂, isPName_checkM ℙ₁ q₂⟩ Ddot).mpr ⟨q₁, hq₁G₁, hfm⟩⟩
    · obtain ⟨u₁, hu₁G₁, hu₁q₁, hu₁p₁⟩ := hG₁.compat ⟨q₂, hrG⟩ hp₁G₁
      exact (hnc ⟨u₁, hG₁.sub_P u₁ hu₁G₁, hu₁q₁, hu₁p₁⟩).elim

/-! ### 3. Easton's Product Cardinal Preservation (`prod_cc_closed_preserves_regular`) -/

/-- Helper: single-index maximal-antichain + descending `ℙ₂`-sequence covering step for
`prodPoset ℙ₁ ℙ₂` when `ℙ₁` is `κ`-cc and `ℙ₂` is `lam`-closed (`κ ⊆ₘ lam`). -/
lemma prod_cc_closed_single_cover [Countable M] {ℙ₁ ℙ₂ : ForcingPoset M}
    {κ lam fdot α B p₁ p₂ q₁ q₂ i : M}
    (hcc : IsKappaCCM ℙ₁ κ) (hcl : IsKappaClosedM ℙ₂ lam) (hκ_le : κ ⊆ₘ lam)
    (hfdot : IsPName (prodPoset ℙ₁ ℙ₂) fdot)
    (hp₀ : Forces (prodPoset ℙ₁ ℙ₂) (opairM p₁ p₂) funcFormula
      ![fdot, checkM (prodPoset ℙ₁ ℙ₂) α, checkM (prodPoset ℙ₁ ℙ₂) B])
    (hq₁ : ple ℙ₁ q₁ p₁) (hq₂ : ple ℙ₂ q₂ p₂) (hi : i ∈ₘ α) :
    ∃ r₂ S : M, ple ℙ₂ r₂ q₂ ∧ S ⊆ₘ B ∧ CardLtM S κ ∧
      ∀ u₁ : M, ple ℙ₁ u₁ q₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ S ∧
        Forces (prodPoset ℙ₁ ℙ₂) (opairM v₁ r₂) appCheckFormula
          ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) b] := by
  classical
  -- Well-order `ℙ₁.P ×ₘ (ℙ₂.P ×ₘ B)` to run a deterministic `transfinite_rec` of length `κ`!
  obtain ⟨θ, hθ_ord, wo, hwo_bij⟩ := well_order_exists (ℙ₁.P ×ₘ (ℙ₂.P ×ₘ B))
  -- Predicate `CanPick h idx`: `idx ∈ₘ θ`, `wo ⬝ₘ idx = ⟨a₁, ⟨r₂, b⟩⟩` has `a₁ ≤ q₁` incompatible with
  -- every previously picked `a₁(ζ)`, `r₂ ≤ q₂` below every previously picked `r₂(ζ)`, and `(a₁, r₂) ⊩* ḟ(ǐ) = b̌`!
  -- We encode active entries of `h` as `opairM (emptyM M) (opairM a₁ (opairM r₂ b))` (never `= emptyM M`!)
  -- and inactive entries as `emptyM M`.
  have hGood_def : Def2 M (fun h idx => idx ∈ₘ θ ∧
      ple ℙ₁ (fstM (wo ⬝ₘ idx)) q₁ ∧
      ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) q₂ ∧
      (∀ ζ : M, ζ ∈ₘ domM h → (h ⬝ₘ ζ) ≠ emptyM M →
        ¬ Forcing.compat ℙ₁ (fstM (wo ⬝ₘ idx)) (fstM (sndM (h ⬝ₘ ζ))) ∧
        ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) (fstM (sndM (sndM (h ⬝ₘ ζ))))) ∧
      Forces (prodPoset ℙ₁ ℙ₂) (opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))))
        appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) (sndM (sndM (wo ⬝ₘ idx)))]) := by
    have hA : DefFn1 M (fun idx => fstM (wo ⬝ₘ idx)) :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_fstM
    have hR : DefFn1 M (fun idx => fstM (sndM (wo ⬝ₘ idx))) :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_sndM) defFn1_fstM
    have hB : DefFn1 M (fun idx => sndM (sndM (wo ⬝ₘ idx))) :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_sndM) defFn1_sndM
    have h1 : Def1 M (fun idx => ple ℙ₁ (fstM (wo ⬝ₘ idx)) q₁) :=
      Def1.comp_fn hA (Def1.of_def2_right q₁ (def2_ple ℙ₁))
    have h2 : Def1 M (fun idx => ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) q₂) :=
      Def1.comp_fn hR (Def1.of_def2_right q₂ (def2_ple ℙ₂))
    have h3 : Def2 M (fun h idx => ∀ ζ : M, ζ ∈ₘ domM h → (h ⬝ₘ ζ) ≠ emptyM M →
        ¬ Forcing.compat ℙ₁ (fstM (wo ⬝ₘ idx)) (fstM (sndM (h ⬝ₘ ζ))) ∧
        ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) (fstM (sndM (sndM (h ⬝ₘ ζ))))) := by
      have hζdom : Def2 M (fun h ζ => ζ ∈ₘ domM h) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
          fun h _ζ => ⟨fun ⟨_d, hd, hm⟩ => hd ▸ hm, fun h' => ⟨domM h, rfl, h'⟩⟩
      have hne0 : Def2 M (fun h ζ => (h ⬝ₘ ζ) ≠ emptyM M) :=
        (Def2.of_def3_third (emptyM M) defFn2_appM).not
      have hbody : Def3 M (fun h idx ζ =>
          ¬ Forcing.compat ℙ₁ (fstM (wo ⬝ₘ idx)) (fstM (sndM (h ⬝ₘ ζ))) ∧
          ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) (fstM (sndM (sndM (h ⬝ₘ ζ))))) := by
        have h6 : Definable M (fun zs : Fin 6 → M =>
            (zs 0 ⬝ₘ zs 2) = zs 3 ∧ fstM (wo ⬝ₘ zs 1) = zs 4 ∧ fstM (sndM (wo ⬝ₘ zs 1)) = zs 5 ∧
            ¬ Forcing.compat ℙ₁ (zs 4) (fstM (sndM (zs 3))) ∧
            ple ℙ₂ (zs 5) (fstM (sndM (sndM (zs 3))))) := by
          have hnc : Def2 M (fun a v => ¬ Forcing.compat ℙ₁ a (fstM (sndM v))) :=
            ((Def2.ex_of_def3 ((Def3.of_def2_12 (DefFn1.comp defFn1_sndM defFn1_fstM)).and
              (Def3.of_def2_02 (def2_compat ℙ₁)))).iff_of_equiv fun _a v =>
              ⟨fun ⟨_x, hx, hc⟩ => by dsimp only at hx; rwa [hx], fun hc => ⟨fstM (sndM v), rfl, hc⟩⟩).not
          have hle2 : Def2 M (fun r v => ple ℙ₂ r (fstM (sndM (sndM v)))) :=
            (Def2.ex_of_def3 ((Def3.of_def2_12 (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_fstM)).and
              (Def3.of_def2_02 (def2_ple ℙ₂)))).iff_of_equiv fun _r v =>
              ⟨fun ⟨_x, hx, hl⟩ => by dsimp only at hx; rwa [hx], fun hl => ⟨fstM (sndM (sndM v)), rfl, hl⟩⟩
          exact (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![0, 2, 3]) defFn2_appM)).and
            ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![1, 4]) hA)).and
            ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![1, 5]) hR)).and
            ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![4, 3]) hnc)).and
            (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![5, 3]) hle2)))))
        have h5 : Definable M (fun ys : Fin 5 → M =>
            ∃ r, (ys 0 ⬝ₘ ys 2) = ys 3 ∧ fstM (wo ⬝ₘ ys 1) = ys 4 ∧ fstM (sndM (wo ⬝ₘ ys 1)) = r ∧
            ¬ Forcing.compat ℙ₁ (ys 4) (fstM (sndM (ys 3))) ∧ ple ℙ₂ r (fstM (sndM (sndM (ys 3))))) :=
          (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
        have h4 : Definable M (fun xs : Fin 4 → M =>
            ∃ a r, (xs 0 ⬝ₘ xs 2) = xs 3 ∧ fstM (wo ⬝ₘ xs 1) = a ∧ fstM (sndM (wo ⬝ₘ xs 1)) = r ∧
            ¬ Forcing.compat ℙ₁ a (fstM (sndM (xs 3))) ∧ ple ℙ₂ r (fstM (sndM (sndM (xs 3))))) :=
          (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Definable.ex h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, a, r, hv, ha, hr, h1', h2'⟩ => by
            rw [← hv, ← ha] at h1'
            rw [← hv, ← hr] at h2'
            exact ⟨h1', h2'⟩,
            fun ⟨h1', h2'⟩ => ⟨xs 0 ⬝ₘ xs 2, fstM (wo ⬝ₘ xs 1), fstM (sndM (wo ⬝ₘ xs 1)),
              rfl, rfl, rfl, h1', h2'⟩⟩
      exact (Def2.all_of_def3 (((Def3.of_def2_02 hζdom).and (Def3.of_def2_02 hne0)).imp hbody)).iff_of_equiv
        fun h idx => ⟨fun h' ζ h1' h2' => h' ζ ⟨h1', h2'⟩, fun h' ζ ⟨h1', h2'⟩ => h' ζ h1' h2'⟩
    have h4 : Def1 M (fun idx =>
        Forces (prodPoset ℙ₁ ℙ₂) (opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))))
          appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) (sndM (sndM (wo ⬝ₘ idx)))]) := by
      have h3' : Def3 M (fun idx q b =>
          opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))) = q ∧ sndM (sndM (wo ⬝ₘ idx)) = b ∧
          Forces (prodPoset ℙ₁ ℙ₂) q appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) b]) :=
        (Def3.of_def2_01 (DefFn1.comp2 hA hR defFn2_opairM)).and
          ((Def3.of_def2_02 hB).and
            (Def3.of_def2_12 (Def2.of_def3_second i (def3_forces_appCheck (prodPoset ℙ₁ ℙ₂) fdot))))
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3')).iff_of_equiv fun idx =>
        ⟨fun ⟨q, b, hq, hb, hf⟩ => by rw [← hq, ← hb] at hf; exact hf,
         fun h' => ⟨opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))), sndM (sndM (wo ⬝ₘ idx)), rfl, rfl, h'⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const θ)).and
      ((Def2.of_def1_right h1).and ((Def2.of_def1_right h2).and (h3.and (Def2.of_def1_right h4))))
  have hExGood : Def1 M (fun h => ∃ idx : M, IsOrdinalM idx ∧ idx ∈ₘ θ ∧
      ple ℙ₁ (fstM (wo ⬝ₘ idx)) q₁ ∧ ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) q₂ ∧
      (∀ ζ : M, ζ ∈ₘ domM h → (h ⬝ₘ ζ) ≠ emptyM M →
        ¬ Forcing.compat ℙ₁ (fstM (wo ⬝ₘ idx)) (fstM (sndM (h ⬝ₘ ζ))) ∧
        ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) (fstM (sndM (sndM (h ⬝ₘ ζ))))) ∧
      Forces (prodPoset ℙ₁ ℙ₂) (opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))))
        appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) (sndM (sndM (wo ⬝ₘ idx)))]) :=
    Def1.ex_of_def2 ((Def2.of_def1_right def1_isOrdinalM).and hGood_def)
  let stepFn : M → M := fun h =>
    if ∃ idx : M, IsOrdinalM idx ∧ idx ∈ₘ θ ∧
        ple ℙ₁ (fstM (wo ⬝ₘ idx)) q₁ ∧ ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) q₂ ∧
        (∀ ζ : M, ζ ∈ₘ domM h → (h ⬝ₘ ζ) ≠ emptyM M →
          ¬ Forcing.compat ℙ₁ (fstM (wo ⬝ₘ idx)) (fstM (sndM (h ⬝ₘ ζ))) ∧
          ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) (fstM (sndM (sndM (h ⬝ₘ ζ))))) ∧
        Forces (prodPoset ℙ₁ ℙ₂) (opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))))
          appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) (sndM (sndM (wo ⬝ₘ idx)))]
    then opairM (emptyM M) (wo ⬝ₘ ordMinM _ hGood_def h)
    else emptyM M
  have hstep_def : DefFn1 M stepFn := by
    have hpos : DefFn1 M (fun h => opairM (emptyM M) (wo ⬝ₘ ordMinM _ hGood_def h)) :=
      DefFn1.comp (DefFn1.comp (defFn1_ordMinM hGood_def) (DefFn2.fix_left defFn2_appM wo))
        (DefFn2.fix_left defFn2_opairM (emptyM M))
    refine (((Def2.of_def1_left hExGood).and hpos).or
      ((Def2.of_def1_left hExGood.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun h y => ?_
    dsimp only [stepFn]
    by_cases he : ∃ idx : M, IsOrdinalM idx ∧ idx ∈ₘ θ ∧
        ple ℙ₁ (fstM (wo ⬝ₘ idx)) q₁ ∧ ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) q₂ ∧
        (∀ ζ : M, ζ ∈ₘ domM h → (h ⬝ₘ ζ) ≠ emptyM M →
          ¬ Forcing.compat ℙ₁ (fstM (wo ⬝ₘ idx)) (fstM (sndM (h ⬝ₘ ζ))) ∧
          ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) (fstM (sndM (sndM (h ⬝ₘ ζ))))) ∧
        Forces (prodPoset ℙ₁ ℙ₂) (opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))))
          appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) (sndM (sndM (wo ⬝ₘ idx)))]
    · simp only [he, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    · simp only [he, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
  obtain ⟨H, hH⟩ := transfinite_rec hstep_def κ hcc.1.1.1
  -- Helper: whenever `H ⬝ₘ ξ ≠ emptyM M`, `H ⬝ₘ ξ = opairM ∅ₘ ⟨a₁, ⟨r₂, b⟩⟩` satisfies all properties!
  have hH_active : ∀ ξ : M, ξ ∈ₘ κ → (H ⬝ₘ ξ) ≠ emptyM M →
      sndM (H ⬝ₘ ξ) ∈ₘ (ℙ₁.P ×ₘ (ℙ₂.P ×ₘ B)) ∧
      ple ℙ₁ (fstM (sndM (H ⬝ₘ ξ))) q₁ ∧
      ple ℙ₂ (fstM (sndM (sndM (H ⬝ₘ ξ)))) q₂ ∧
      (∀ ζ : M, ζ ∈ₘ ξ → (H ⬝ₘ ζ) ≠ emptyM M →
        ¬ Forcing.compat ℙ₁ (fstM (sndM (H ⬝ₘ ξ))) (fstM (sndM (H ⬝ₘ ζ))) ∧
        ple ℙ₂ (fstM (sndM (sndM (H ⬝ₘ ξ)))) (fstM (sndM (sndM (H ⬝ₘ ζ))))) ∧
      Forces (prodPoset ℙ₁ ℙ₂) (opairM (fstM (sndM (H ⬝ₘ ξ))) (fstM (sndM (sndM (H ⬝ₘ ξ)))))
        appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) (sndM (sndM (sndM (H ⬝ₘ ξ))))] := by
    intro ξ hξ hne
    rw [hH.2.2 ξ hξ] at hne ⊢
    dsimp only [stepFn] at hne ⊢
    split_ifs at hne ⊢ with hex
    · have hsp := ordMinM_spec hGood_def hex
      have hdom : domM (restrictM H ξ) = ξ := domM_eq_of_isFuncM (isFuncM_restrict hH.2.1 (hcc.1.1.1.1 ξ hξ))
      rw [sndM_opairM]
      refine ⟨appM_mem hwo_bij.1.1 hsp.2.1.1, hsp.2.1.2.1, hsp.2.1.2.2.1, fun ζ hζ hζne => ?_, hsp.2.1.2.2.2.2⟩
      have h1 := hsp.2.1.2.2.2.1 ζ (hdom.symm ▸ hζ) (by rwa [appM_restrict hH.2.1 (hcc.1.1.1.1 ξ hξ) hζ])
      rwa [appM_restrict hH.2.1 (hcc.1.1.1.1 ξ hξ) hζ] at h1
    · exact (hne rfl).elim
  -- The recursion MUST hit `emptyM M` at some `δ ∈ₘ κ` (otherwise `a₁ : κ → ℙ₁.P` is an antichain of size `κ`!)!
  have hex_stop : ∃ δ : M, IsOrdinalM δ ∧ δ ∈ₘ κ ∧ (H ⬝ₘ δ) = emptyM M := by
    by_contra hnone; push Not at hnone
    have ha_def : DefFn1 M (fun ξ => fstM (sndM (H ⬝ₘ ξ))) :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_sndM) defFn1_fstM
    obtain ⟨AC, hAC_mem⟩ := image_exists ha_def κ
    have hAC_anti : IsAntichainM ℙ₁ AC := by
      refine ⟨fun x hx => ?_, fun x₁ x₂ hx₁ hx₂ hne => ?_⟩
      · rcases (hAC_mem x).mp hx with ⟨ξ, hξ, rfl⟩
        exact ple_mem_left ℙ₁ (hH_active ξ hξ (hnone ξ (isOrdinalM_mem hcc.1.1.1 hξ) hξ)).2.1
      · rcases (hAC_mem x₁).mp hx₁ with ⟨ξ₁, hξ₁, rfl⟩
        rcases (hAC_mem x₂).mp hx₂ with ⟨ξ₂, hξ₂, rfl⟩
        rcases ord_trichotomy (isOrdinalM_mem hcc.1.1.1 hξ₁) (isOrdinalM_mem hcc.1.1.1 hξ₂) with hlt | heq | hgt
        · exact fun hc => (hH_active ξ₂ hξ₂ (hnone ξ₂ (isOrdinalM_mem hcc.1.1.1 hξ₂) hξ₂)).2.2.2.1 ξ₁ hlt
            (hnone ξ₁ (isOrdinalM_mem hcc.1.1.1 hξ₁) hξ₁) |>.1 (compat_symm ℙ₁ hc)
        · exact (hne (by rw [heq])).elim
        · exact (hH_active ξ₁ hξ₁ (hnone ξ₁ (isOrdinalM_mem hcc.1.1.1 hξ₁) hξ₁)).2.2.2.1 ξ₂ hgt
            (hnone ξ₂ (isOrdinalM_mem hcc.1.1.1 hξ₂) hξ₂) |>.1
    have hκ_le_AC : CardLeM κ AC := by
      refine ⟨mkFuncM κ ha_def, isFuncM_mkFuncM ha_def fun ξ hξ => (hAC_mem _).mpr ⟨ξ, hξ, rfl⟩,
        fun ξ₁ hξ₁ ξ₂ hξ₂ heq => ?_⟩
      rw [appM_mkFuncM ha_def (fun ξ hξ => (hAC_mem _).mpr ⟨ξ, hξ, rfl⟩) hξ₁,
          appM_mkFuncM ha_def (fun ξ hξ => (hAC_mem _).mpr ⟨ξ, hξ, rfl⟩) hξ₂] at heq
      rcases ord_trichotomy (isOrdinalM_mem hcc.1.1.1 hξ₁) (isOrdinalM_mem hcc.1.1.1 hξ₂) with hlt | heq' | hgt
      · exfalso
        have hnc := (hH_active ξ₂ hξ₂ (hnone ξ₂ (isOrdinalM_mem hcc.1.1.1 hξ₂) hξ₂)).2.2.2.1 ξ₁ hlt
          (hnone ξ₁ (isOrdinalM_mem hcc.1.1.1 hξ₁) hξ₁) |>.1
        have hp1 := ple_mem_left ℙ₁ (hH_active ξ₁ hξ₁ (hnone ξ₁ (isOrdinalM_mem hcc.1.1.1 hξ₁) hξ₁)).2.1
        exact hnc ⟨fstM (sndM (H ⬝ₘ ξ₁)), hp1, by rw [← heq]; exact ple_refl ℙ₁ hp1, ple_refl ℙ₁ hp1⟩
      · exact heq'
      · exfalso
        have hnc := (hH_active ξ₁ hξ₁ (hnone ξ₁ (isOrdinalM_mem hcc.1.1.1 hξ₁) hξ₁)).2.2.2.1 ξ₂ hgt
          (hnone ξ₂ (isOrdinalM_mem hcc.1.1.1 hξ₂) hξ₂) |>.1
        have hp2 := ple_mem_left ℙ₁ (hH_active ξ₂ hξ₂ (hnone ξ₂ (isOrdinalM_mem hcc.1.1.1 hξ₂) hξ₂)).2.1
        exact hnc ⟨fstM (sndM (H ⬝ₘ ξ₂)), hp2, by rw [heq]; exact ple_refl ℙ₁ hp2, ple_refl ℙ₁ hp2⟩
    have hlt_κ := hcc.2 AC hAC_anti
    exact hlt_κ.2 (cardLeM_antisymm hlt_κ.1 hκ_le_AC)
  have hStop_def : Def1 M (fun δ => δ ∈ₘ κ ∧ (H ⬝ₘ δ) = emptyM M) :=
    (Def1.mem_const κ).and (Def1.comp_fn (DefFn2.fix_left defFn2_appM H) (Def1.eq_const (emptyM M)))
  obtain ⟨δ, hδ_ord, ⟨hδκ, hHδ0⟩, hδ_min⟩ := ord_least hStop_def hex_stop
  have hactive_lt : ∀ ζ : M, ζ ∈ₘ δ → (H ⬝ₘ ζ) ≠ emptyM M := fun ζ hζ h0 =>
    hδ_min ζ hζ ⟨hcc.1.1.1.1 δ hδκ ζ hζ, h0⟩
  -- Find a lower bound `r₂* ≤ q₂` below every `r₂(ζ)` (`ζ ∈ₘ δ`) using `hcl` (since `δ ∈ₘ κ ⊆ₘ lam`)!
  have hr₂_ex : ∃ r₂ : M, ple ℙ₂ r₂ q₂ ∧ ∀ ζ : M, ζ ∈ₘ δ → ple ℙ₂ r₂ (fstM (sndM (sndM (H ⬝ₘ ζ)))) := by
    by_cases hδ0 : δ = emptyM M
    · exact ⟨q₂, ple_refl ℙ₂ (ple_mem_left ℙ₂ hq₂), fun ζ hζ => (notMem_emptyM ζ (hδ0 ▸ hζ)).elim⟩
    · have h0δ : emptyM M ∈ₘ δ := zero_mem_of_ne_empty hδ_ord hδ0
      have hs_def : DefFn1 M (fun ζ => fstM (sndM (sndM (H ⬝ₘ ζ)))) :=
        DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_sndM) defFn1_sndM) defFn1_fstM
      have hs_mem : ∀ ζ : M, ζ ∈ₘ δ → fstM (sndM (sndM (H ⬝ₘ ζ))) ∈ₘ ℙ₂.P := fun ζ hζ =>
        ple_mem_left ℙ₂ (hH_active ζ (hcc.1.1.1.1 δ hδκ ζ hζ) (hactive_lt ζ hζ)).2.2.1
      set s := mkFuncM δ hs_def
      have hs_fn : IsFuncM s δ ℙ₂.P := isFuncM_mkFuncM hs_def hs_mem
      have hs_desc : ∀ ζ₁ ζ₂ : M, ζ₁ ∈ₘ δ → ζ₂ ∈ₘ δ → ζ₁ ∈ₘ ζ₂ → ple ℙ₂ (s ⬝ₘ ζ₂) (s ⬝ₘ ζ₁) := by
        intro ζ₁ ζ₂ hζ₁ hζ₂ hlt
        rw [appM_mkFuncM hs_def hs_mem hζ₁, appM_mkFuncM hs_def hs_mem hζ₂]
        exact (hH_active ζ₂ (hcc.1.1.1.1 δ hδκ ζ₂ hζ₂) (hactive_lt ζ₂ hζ₂)).2.2.2.1 ζ₁ hlt (hactive_lt ζ₁ hζ₁) |>.2
      obtain ⟨r₂, _, hr₂bd⟩ := hcl.2 δ s hδ_ord (hκ_le δ hδκ) hs_fn hs_desc
      have hr₂_le : ∀ ζ : M, ζ ∈ₘ δ → ple ℙ₂ r₂ (fstM (sndM (sndM (H ⬝ₘ ζ)))) := fun ζ hζ => by
        have h := hr₂bd ζ hζ
        rwa [appM_mkFuncM hs_def hs_mem hζ] at h
      exact ⟨r₂, ple_trans ℙ₂ (hr₂_le (emptyM M) h0δ)
        (hH_active (emptyM M) (hcc.1.1.1.1 δ hδκ _ h0δ) (hactive_lt _ h0δ)).2.2.1, hr₂_le⟩
  obtain ⟨r₂, hr₂q₂, hr₂bd⟩ := hr₂_ex
  -- Collect `S := {b(ζ) | ζ ∈ₘ δ} ⊆ₘ B`; `CardLtM S κ` because `CardLeM S δ` and `δ ∈ₘ κ`!
  have hb_def : DefFn1 M (fun ζ => sndM (sndM (sndM (H ⬝ₘ ζ)))) :=
    DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_sndM) defFn1_sndM) defFn1_sndM
  obtain ⟨S, hS_mem⟩ := image_exists hb_def δ
  have hS_sub : S ⊆ₘ B := fun b hb => by
    rcases (hS_mem b).mp hb with ⟨ζ, hζ, rfl⟩
    have hmem := (hH_active ζ (hcc.1.1.1.1 δ hδκ ζ hζ) (hactive_lt ζ hζ)).1
    rcases mem_prodM.mp hmem with ⟨_, _, pr, hpr, h1⟩
    rcases mem_prodM.mp hpr with ⟨_, _, b', hb', rfl⟩
    rw [h1, sndM_opairM, sndM_opairM]; exact hb'
  have hS_lt : CardLtM S κ := by
    have hS_le_δ : CardLeM S δ :=
      cardLeM_of_surj (isFuncM_mkFuncM hb_def fun ζ hζ => (hS_mem _).mpr ⟨ζ, hζ, rfl⟩) fun b hb => by
        rcases (hS_mem b).mp hb with ⟨ζ, hζ, rfl⟩
        exact ⟨ζ, hζ, appM_mkFuncM hb_def (fun ζ' hζ' => (hS_mem _).mpr ⟨ζ', hζ', rfl⟩) hζ⟩
    have hc_le : cardM S ⊆ₘ δ := by
      have h1 : cardM S ⊆ₘ cardM δ := cardM_le_iff.mpr hS_le_δ
      exact subM_trans h1 (cardM_sub_ord hδ_ord)
    have hc_lt : cardM S ∈ₘ κ := by
      rcases (ord_sub_iff (cardM_isCardinal S).1 hδ_ord).mp hc_le with hlt | heq
      · exact hcc.1.1.1.1 δ hδκ _ hlt
      · exact heq ▸ hδκ
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hcc.1.1]; exact hc_lt)
  refine ⟨r₂, S, hr₂q₂, hS_sub, hS_lt, fun u₁ hu₁q₁ => ?_⟩
  -- Since `H ⬝ₘ δ = emptyM M`, `u₁` MUST be compatible with some `a₁(ζ)` (`ζ ∈ₘ δ`)!
  have hex_compat : ∃ ζ : M, ζ ∈ₘ δ ∧ Forcing.compat ℙ₁ u₁ (fstM (sndM (H ⬝ₘ ζ))) := by
    by_contra hnone; push Not at hnone
    -- Otherwise extend `(u₁, r₂) ≤ (q₁, q₂) ≤ (p₁, p₂)` to decide `ḟ(ǐ) = b̌`, contradicting `H ⬝ₘ δ = ∅ₘ`!
    obtain ⟨r', b', hr'u, hb'B, hr'f⟩ := decide_appCheck_exists (prodPoset ℙ₁ ℙ₂) hfdot hp₀
      (ple_prodPoset_iff.mpr ⟨ple_trans ℙ₁ hu₁q₁ hq₁, ple_trans ℙ₂ hr₂q₂ hq₂⟩) hi
    rcases mem_prodM.mp (ple_mem_left (prodPoset ℙ₁ ℙ₂) hr'u) with ⟨a₁', ha₁'P, r₂', hr₂'P, rfl⟩
    obtain ⟨ha₁'u₁, hr₂'r₂⟩ := ple_prodPoset_iff.mp hr'u
    obtain ⟨idx₀, hidx₀θ, hwo₀⟩ := hwo_bij.2 (opairM a₁' (opairM r₂' b'))
      (opairM_mem_prodM.mpr ⟨ha₁'P, opairM_mem_prodM.mpr ⟨hr₂'P, hb'B⟩⟩)
    have hdom : domM (restrictM H δ) = δ := domM_eq_of_isFuncM (isFuncM_restrict hH.2.1 (hcc.1.1.1.1 δ hδκ))
    have hex_good : ∃ idx : M, IsOrdinalM idx ∧ idx ∈ₘ θ ∧
        ple ℙ₁ (fstM (wo ⬝ₘ idx)) q₁ ∧ ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) q₂ ∧
        (∀ ζ : M, ζ ∈ₘ domM (restrictM H δ) → (restrictM H δ ⬝ₘ ζ) ≠ emptyM M →
          ¬ Forcing.compat ℙ₁ (fstM (wo ⬝ₘ idx)) (fstM (sndM (restrictM H δ ⬝ₘ ζ))) ∧
          ple ℙ₂ (fstM (sndM (wo ⬝ₘ idx))) (fstM (sndM (sndM (restrictM H δ ⬝ₘ ζ))))) ∧
        Forces (prodPoset ℙ₁ ℙ₂) (opairM (fstM (wo ⬝ₘ idx)) (fstM (sndM (wo ⬝ₘ idx))))
          appCheckFormula ![fdot, checkM (prodPoset ℙ₁ ℙ₂) i, checkM (prodPoset ℙ₁ ℙ₂) (sndM (sndM (wo ⬝ₘ idx)))] := by
      refine ⟨idx₀, isOrdinalM_mem hθ_ord hidx₀θ, hidx₀θ, ?_, ?_, ?_, ?_⟩
      · rw [hwo₀, fstM_opairM]; exact ple_trans ℙ₁ ha₁'u₁ hu₁q₁
      · rw [hwo₀, sndM_opairM, fstM_opairM]; exact ple_trans ℙ₂ hr₂'r₂ hr₂q₂
      · intro ζ hζ _
        rw [hdom] at hζ
        rw [hwo₀, fstM_opairM, sndM_opairM, fstM_opairM, appM_restrict hH.2.1 (hcc.1.1.1.1 δ hδκ) hζ]
        refine ⟨fun ⟨w, hw, hwa, hwζ⟩ => hnone ζ hζ ⟨w, hw, ple_trans ℙ₁ hwa ha₁'u₁, hwζ⟩,
          ple_trans ℙ₂ hr₂'r₂ (hr₂bd ζ hζ)⟩
      · rw [hwo₀, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM]; exact hr'f
    rw [hH.2.2 δ hδκ] at hHδ0
    dsimp only [stepFn] at hHδ0
    simp only [hex_good, ↓reduceIte] at hHδ0
    have hne_op : singM (emptyM M) ∈ₘ opairM (emptyM M) (wo ⬝ₘ ordMinM _ hGood_def (restrictM H δ)) :=
      mem_pairM.mpr (Or.inl rfl)
    rw [hHδ0] at hne_op
    exact notMem_emptyM _ hne_op
  obtain ⟨ζ, hζδ, v₁, _, hv₁u₁, hv₁a₁⟩ := hex_compat
  have hact := hH_active ζ (hcc.1.1.1.1 δ hδκ ζ hζδ) (hactive_lt ζ hζδ)
  refine ⟨v₁, sndM (sndM (sndM (H ⬝ₘ ζ))), hv₁u₁, (hS_mem _).mpr ⟨ζ, hζδ, rfl⟩,
    forces_le (prodPoset ℙ₁ ℙ₂) (ple_prodPoset_iff.mpr ⟨hv₁a₁, hr₂bd ζ hζδ⟩) hact.2.2.2.2⟩

/-- **Easton's Product Covering Lemma**: if `ℙ₁` is `κ`-cc, `ℙ₂` is `lam`-closed (`κ ⊆ₘ lam`),
`α ∈ₘ lam` is an ordinal, and `f : embedG α → embedG B` in `ForcingExt (prodPoset ℙ₁ ℙ₂) hG`,
then there exists `F : α → powersetM B` in `M` with `|F ⬝ₘ i| < κ` and `(f ⬝ₘ embedG i) ∈ₘ embedG (F ⬝ₘ i)`. -/
theorem prod_cc_closed_func_covering [Countable M] {ℙ₁ ℙ₂ : ForcingPoset M} {G : Set M}
    (hG : IsGenericFilter (prodPoset ℙ₁ ℙ₂) G) {κ lam α B : M}
    (hcc : IsKappaCCM ℙ₁ κ) (hcl : IsKappaClosedM ℙ₂ lam) (hκ_le : κ ⊆ₘ lam)
    (hα_ord : IsOrdinalM α) (hα_lt : α ∈ₘ lam)
    {f : ForcingExt (prodPoset ℙ₁ ℙ₂) hG}
    (hf : IsFuncM f (embedG (prodPoset ℙ₁ ℙ₂) hG α) (embedG (prodPoset ℙ₁ ℙ₂) hG B)) :
    ∃ F : M, IsFuncM F α (powersetM B) ∧
      (∀ i : M, i ∈ₘ α → CardLtM (F ⬝ₘ i) κ) ∧
      (∀ i : M, i ∈ₘ α → (f ⬝ₘ embedG (prodPoset ℙ₁ ℙ₂) hG i) ∈ₘ embedG (prodPoset ℙ₁ ℙ₂) hG (F ⬝ₘ i)) := by
  let ℙ := prodPoset ℙ₁ ℙ₂
  obtain ⟨fdot, rfl⟩ := Quotient.exists_rep f
  change IsFuncM (mkExt ℙ hG fdot) (embedG ℙ hG α) (embedG ℙ hG B) at hf
  let tupF : Fin 3 → PName ℙ := ![fdot, ⟨checkM ℙ α, isPName_checkM ℙ α⟩, ⟨checkM ℙ B, isPName_checkM ℙ B⟩]
  have hrealF : funcFormula.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ hG (tupF i)) := by
    have hvec : (fun i : Fin 3 => mkExt ℙ hG (tupF i)) = ![mkExt ℙ hG fdot, embedG ℙ hG α, embedG ℙ hG B] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hvec, realize_funcFormula]; exact hf
  obtain ⟨p₀, hp₀G, hp₀F⟩ := (truth_lemma ℙ hG funcFormula tupF).mp hrealF
  have hvalF : (fun i : Fin 3 => (tupF i).1) = ![fdot.1, checkM ℙ α, checkM ℙ B] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [hvalF] at hp₀F
  rcases mem_prodM.mp (hG.sub_P p₀ hp₀G) with ⟨p₁, hp₁P, p₂, hp₂P, rfl⟩
  -- Define `D ⊆ₘ ℙ₂.P` dense below `p₂` deciding a covering `F : α → powersetM B`!
  have hCov_def : Def3 M (fun r₂ i S => S ∈ₘ powersetM B ∧ CardLtM S κ ∧
      ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ S ∧
        Forces ℙ (opairM v₁ r₂) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
    have h4_all : Def3 M (fun r₂ i S => ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ S ∧
        Forces ℙ (opairM v₁ r₂) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
      -- Variables: `0=r₂, 1=i, 2=S, 3=u₁, 4=v₁, 5=b`.
      have h6_f : Definable M (fun zs : Fin 6 → M =>
          Forces ℙ (opairM (zs 4) (zs 0)) appCheckFormula ![fdot.1, checkM ℙ (zs 1), checkM ℙ (zs 5)]) := by
        have h7 : Definable M (fun ws : Fin 7 → M =>
            opairM (ws 4) (ws 0) = ws 6 ∧
            Forces ℙ (ws 6) appCheckFormula ![fdot.1, checkM ℙ (ws 1), checkM ℙ (ws 5)]) :=
          (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![4, 0, 6]) defFn2_opairM)).and
          (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![6, 1, 5]) (def3_forces_appCheck ℙ fdot.1)))
        exact (Definable.ex h7).iff_of_equiv fun zs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨q, hq, hf'⟩ => hq ▸ hf', fun h' => ⟨opairM (zs 4) (zs 0), rfl, h'⟩⟩
      have h6 : Definable M (fun zs : Fin 6 → M =>
          ple ℙ₁ (zs 4) (zs 3) ∧ zs 5 ∈ₘ zs 2 ∧
          Forces ℙ (opairM (zs 4) (zs 0)) appCheckFormula ![fdot.1, checkM ℙ (zs 1), checkM ℙ (zs 5)]) :=
        (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![4, 3]) (def2_ple ℙ₁))).and
        ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![5, 2]) Def2.mem)).and h6_f)
      have h5 : Definable M (fun ys : Fin 5 → M =>
          ∃ b : M, ple ℙ₁ (ys 4) (ys 3) ∧ b ∈ₘ ys 2 ∧
          Forces ℙ (opairM (ys 4) (ys 0)) appCheckFormula ![fdot.1, checkM ℙ (ys 1), checkM ℙ b]) :=
        (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
      have h4_ex : Definable M (fun xs : Fin 4 → M =>
          ∃ v₁ b : M, ple ℙ₁ v₁ (xs 3) ∧ b ∈ₘ xs 2 ∧
          Forces ℙ (opairM v₁ (xs 0)) appCheckFormula ![fdot.1, checkM ℙ (xs 1), checkM ℙ b]) :=
        (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ple ℙ₁ (xs 3) p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ (xs 3) ∧ b ∈ₘ xs 2 ∧
          Forces ℙ (opairM v₁ (xs 0)) appCheckFormula ![fdot.1, checkM ℙ (xs 1), checkM ℙ b]) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3]) (Def1.of_def2_right p₁ (def2_ple ℙ₁)))).imp h4_ex
      exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Def3.of_def1_2 (Def1.mem_const (powersetM B))).and
      ((Def3.of_def1_2 (Def1.of_def2_right κ def2_cardLtM)).and h4_all)
  have hD_def : Def1 M (fun r₂ => ∃ F : M, F ∈ₘ funsM α (powersetM B) ∧
      ∀ i : M, i ∈ₘ α → (F ⬝ₘ i) ∈ₘ powersetM B ∧ CardLtM (F ⬝ₘ i) κ ∧
        ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ (F ⬝ₘ i) ∧
          Forces ℙ (opairM v₁ r₂) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
    have h3 : Def3 M (fun r₂ F i => (F ⬝ₘ i) ∈ₘ powersetM B ∧ CardLtM (F ⬝ₘ i) κ ∧
        ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ (F ⬝ₘ i) ∧
          Forces ℙ (opairM v₁ r₂) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 1 ⬝ₘ xs 2) = xs 3 ∧ (xs 3 ∈ₘ powersetM B ∧ CardLtM (xs 3) κ ∧
          ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ xs 3 ∧
            Forces ℙ (opairM v₁ (xs 0)) appCheckFormula ![fdot.1, checkM ℙ (xs 2), checkM ℙ b])) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_appM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 3]) hCov_def))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨S, hS, hc⟩ => hS ▸ hc, fun h' => ⟨xs 1 ⬝ₘ xs 2, rfl, h'⟩⟩
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (funsM α (powersetM B)))).and
      (Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const α)).imp h3)))
  set D := sepM ℙ₂.P hD_def
  -- Show `D` is dense below `p₂` in `ℙ₂` using `transfinite_rec` on `α ∈ₘ lam` + `prod_cc_closed_single_cover`!
  have hD_below : IsDenseBelowM ℙ₂ D p₂ := by
    refine ⟨sepM_sub hD_def, fun q₂ hq₂ hq₂p₂ => ?_⟩
    obtain ⟨θ, hθ_ord, wo, hwo_bij⟩ := well_order_exists (ℙ₂.P ×ₘ powersetM B)
    have hStep_rel : Def2 M (fun h idx => idx ∈ₘ θ ∧
        ple ℙ₂ (fstM (wo ⬝ₘ idx)) q₂ ∧
        (∀ j : M, j ∈ₘ domM h → ple ℙ₂ (fstM (wo ⬝ₘ idx)) (fstM (h ⬝ₘ j))) ∧
        (sndM (wo ⬝ₘ idx) ∈ₘ powersetM B ∧ CardLtM (sndM (wo ⬝ₘ idx)) κ ∧
          ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ sndM (wo ⬝ₘ idx) ∧
            Forces ℙ (opairM v₁ (fstM (wo ⬝ₘ idx))) appCheckFormula ![fdot.1, checkM ℙ (domM h), checkM ℙ b])) := by
      have hwo1 : DefFn1 M (fun idx => fstM (wo ⬝ₘ idx)) :=
        DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_fstM
      have hwo2 : DefFn1 M (fun idx => sndM (wo ⬝ₘ idx)) :=
        DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_sndM
      have hle_prev : Def2 M (fun h idx => ∀ j : M, j ∈ₘ domM h →
          ple ℙ₂ (fstM (wo ⬝ₘ idx)) (fstM (h ⬝ₘ j))) := by
        have hjdom : Def2 M (fun h j => j ∈ₘ domM h) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
            fun h _j => ⟨fun ⟨_d, hd, hm⟩ => hd ▸ hm, fun h' => ⟨domM h, rfl, h'⟩⟩
        have hfh : DefFn2 M (fun h j => fstM (h ⬝ₘ j)) := by
          have h4 : Definable M (fun as : Fin 4 → M => (as 0 ⬝ₘ as 1) = as 3 ∧ fstM (as 3) = as 2) :=
            (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 1, 3]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![3, 2]) defFn1_fstM))
          exact (Definable.ex h4).iff_of_equiv fun as => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨v, hv, hf'⟩ => hv ▸ hf', fun h' => ⟨as 0 ⬝ₘ as 1, rfl, h'⟩⟩
        have h3 : Def3 M (fun h idx j => ple ℙ₂ (fstM (wo ⬝ₘ idx)) (fstM (h ⬝ₘ j))) := by
          have h5 : Definable M (fun ys : Fin 5 → M =>
              fstM (wo ⬝ₘ ys 1) = ys 3 ∧ fstM (ys 0 ⬝ₘ ys 2) = ys 4 ∧ ple ℙ₂ (ys 3) (ys 4)) :=
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![1, 3]) hwo1)).and
            ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 2, 4]) hfh)).and
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![3, 4]) (def2_ple ℙ₂))))
          have h4 : Definable M (fun xs : Fin 4 → M =>
              ∃ v, fstM (wo ⬝ₘ xs 1) = xs 3 ∧ fstM (xs 0 ⬝ₘ xs 2) = v ∧ ple ℙ₂ (xs 3) v) :=
            (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
          exact (Definable.ex h4).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨r, v, hr, hv, hle⟩ => by rw [← hr, ← hv] at hle; exact hle,
                   fun h' => ⟨fstM (wo ⬝ₘ xs 1), fstM (xs 0 ⬝ₘ xs 2), rfl, rfl, h'⟩⟩
        exact Def2.all_of_def3 ((Def3.of_def2_02 hjdom).imp h3)
      have hcov_h : Def2 M (fun h idx =>
          sndM (wo ⬝ₘ idx) ∈ₘ powersetM B ∧ CardLtM (sndM (wo ⬝ₘ idx)) κ ∧
          ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ sndM (wo ⬝ₘ idx) ∧
            Forces ℙ (opairM v₁ (fstM (wo ⬝ₘ idx))) appCheckFormula ![fdot.1, checkM ℙ (domM h), checkM ℙ b]) := by
        have h5 : Definable M (fun ys : Fin 5 → M =>
            fstM (wo ⬝ₘ ys 1) = ys 2 ∧ domM (ys 0) = ys 3 ∧ sndM (wo ⬝ₘ ys 1) = ys 4 ∧
            (ys 4 ∈ₘ powersetM B ∧ CardLtM (ys 4) κ ∧
              ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ ys 4 ∧
                Forces ℙ (opairM v₁ (ys 2)) appCheckFormula ![fdot.1, checkM ℙ (ys 3), checkM ℙ b])) :=
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![1, 2]) hwo1)).and
          ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 3]) defFn1_domM)).and
          ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![1, 4]) hwo2)).and
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![2, 3, 4]) hCov_def))))
        have h4 : Definable M (fun xs : Fin 4 → M =>
            ∃ S, fstM (wo ⬝ₘ xs 1) = xs 2 ∧ domM (xs 0) = xs 3 ∧ sndM (wo ⬝ₘ xs 1) = S ∧
            (S ∈ₘ powersetM B ∧ CardLtM S κ ∧
              ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ S ∧
                Forces ℙ (opairM v₁ (xs 2)) appCheckFormula ![fdot.1, checkM ℙ (xs 3), checkM ℙ b])) :=
          (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have h3 : Def3 M (fun h idx r =>
            ∃ d S, fstM (wo ⬝ₘ idx) = r ∧ domM h = d ∧ sndM (wo ⬝ₘ idx) = S ∧
            (S ∈ₘ powersetM B ∧ CardLtM S κ ∧
              ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ S ∧
                Forces ℙ (opairM v₁ r) appCheckFormula ![fdot.1, checkM ℙ d, checkM ℙ b])) :=
          (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun h idx =>
          ⟨fun ⟨r, d, S, hr, hd, hS, hc⟩ => by rw [← hr, ← hd, ← hS] at hc; exact hc,
           fun h' => ⟨fstM (wo ⬝ₘ idx), domM h, sndM (wo ⬝ₘ idx), rfl, rfl, rfl, h'⟩⟩
      exact (Def2.of_def1_right (Def1.mem_const θ)).and
        ((Def2.of_def1_right (Def1.comp_fn hwo1 (Def1.of_def2_right q₂ (def2_ple ℙ₂)))).and
          (hle_prev.and hcov_h))
    let stepFn : M → M := fun h => wo ⬝ₘ ordMinM _ hStep_rel h
    have hstep_def : DefFn1 M stepFn :=
      DefFn1.comp (defFn1_ordMinM hStep_rel) (DefFn2.fix_left defFn2_appM wo)
    obtain ⟨H, hH⟩ := transfinite_rec hstep_def α hα_ord
    have hInv_def : Def1 M (fun i => i ∈ₘ α →
        ple ℙ₂ (fstM (H ⬝ₘ i)) q₂ ∧
        (∀ j : M, j ∈ₘ i → ple ℙ₂ (fstM (H ⬝ₘ i)) (fstM (H ⬝ₘ j))) ∧
        (sndM (H ⬝ₘ i) ∈ₘ powersetM B ∧ CardLtM (sndM (H ⬝ₘ i)) κ ∧
          ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ sndM (H ⬝ₘ i) ∧
            Forces ℙ (opairM v₁ (fstM (H ⬝ₘ i))) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b])) := by
      have hH1 : DefFn1 M (fun i => fstM (H ⬝ₘ i)) := DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_fstM
      have hH2 : DefFn1 M (fun i => sndM (H ⬝ₘ i)) := DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_sndM
      have h1 : Def1 M (fun i => ple ℙ₂ (fstM (H ⬝ₘ i)) q₂) :=
        Def1.comp_fn hH1 (Def1.of_def2_right q₂ (def2_ple ℙ₂))
      have h2 : Def1 M (fun i => ∀ j : M, j ∈ₘ i → ple ℙ₂ (fstM (H ⬝ₘ i)) (fstM (H ⬝ₘ j))) := by
        have hle : Def2 M (fun i j => ple ℙ₂ (fstM (H ⬝ₘ i)) (fstM (H ⬝ₘ j))) := by
          have h4 : Definable M (fun xs : Fin 4 → M =>
              fstM (H ⬝ₘ xs 0) = xs 2 ∧ fstM (H ⬝ₘ xs 1) = xs 3 ∧ ple ℙ₂ (xs 2) (xs 3)) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hH1)).and
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) hH1)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) (def2_ple ℙ₂))))
          have h3 : Def3 M (fun i j r => ∃ s, fstM (H ⬝ₘ i) = r ∧ fstM (H ⬝ₘ j) = s ∧ ple ℙ₂ r s) :=
            (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
          exact (Def2.ex_of_def3 h3).iff_of_equiv fun i j =>
            ⟨fun ⟨r, s, hr, hs, hle'⟩ => by rw [← hr, ← hs] at hle'; exact hle',
             fun h' => ⟨fstM (H ⬝ₘ i), fstM (H ⬝ₘ j), rfl, rfl, h'⟩⟩
        exact Def1.all_of_def2 (Def2.mem.swap.imp hle)
      have h3 : Def1 M (fun i => sndM (H ⬝ₘ i) ∈ₘ powersetM B ∧ CardLtM (sndM (H ⬝ₘ i)) κ ∧
          ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ sndM (H ⬝ₘ i) ∧
            Forces ℙ (opairM v₁ (fstM (H ⬝ₘ i))) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
        have h3' : Def3 M (fun i r S => fstM (H ⬝ₘ i) = r ∧ sndM (H ⬝ₘ i) = S ∧
            (S ∈ₘ powersetM B ∧ CardLtM S κ ∧
              ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ S ∧
                Forces ℙ (opairM v₁ r) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b])) :=
          (Def3.of_def2_01 hH1).and ((Def3.of_def2_02 hH2).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 0, 2]) hCov_def)))
        exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3')).iff_of_equiv fun i =>
          ⟨fun ⟨r, S, hr, hS, hc⟩ => by rw [← hr, ← hS] at hc; exact hc,
           fun h' => ⟨fstM (H ⬝ₘ i), sndM (H ⬝ₘ i), rfl, rfl, h'⟩⟩
      exact (Def1.mem_const α).imp (h1.and (h2.and h3))
    have hH_ok : ∀ i : M, i ∈ₘ α →
        ple ℙ₂ (fstM (H ⬝ₘ i)) q₂ ∧
        (∀ j : M, j ∈ₘ i → ple ℙ₂ (fstM (H ⬝ₘ i)) (fstM (H ⬝ₘ j))) ∧
        (sndM (H ⬝ₘ i) ∈ₘ powersetM B ∧ CardLtM (sndM (H ⬝ₘ i)) κ ∧
          ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ sndM (H ⬝ₘ i) ∧
            Forces ℙ (opairM v₁ (fstM (H ⬝ₘ i))) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
      intro i hi
      refine ord_ind hInv_def (fun δ hδ ih hδα => ?_) i (isOrdinalM_mem hα_ord hi) hi
      have hu_ex : ∃ u₂ : M, ple ℙ₂ u₂ q₂ ∧ ∀ j : M, j ∈ₘ δ → ple ℙ₂ u₂ (fstM (H ⬝ₘ j)) := by
        by_cases hδ0 : δ = emptyM M
        · exact ⟨q₂, ple_refl ℙ₂ hq₂, fun j hj => (notMem_emptyM j (hδ0 ▸ hj)).elim⟩
        · have h0δ : emptyM M ∈ₘ δ := zero_mem_of_ne_empty hδ hδ0
          have hs_def : DefFn1 M (fun j => fstM (H ⬝ₘ j)) := DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_fstM
          have hs_mem : ∀ j : M, j ∈ₘ δ → fstM (H ⬝ₘ j) ∈ₘ ℙ₂.P := fun j hj =>
            ple_mem_left ℙ₂ (ih j hj (hα_ord.1 δ hδα j hj)).1
          set s := mkFuncM δ hs_def
          have hs_fn : IsFuncM s δ ℙ₂.P := isFuncM_mkFuncM hs_def hs_mem
          have hs_desc : ∀ j₁ j₂ : M, j₁ ∈ₘ δ → j₂ ∈ₘ δ → j₁ ∈ₘ j₂ → ple ℙ₂ (s ⬝ₘ j₂) (s ⬝ₘ j₁) := by
            intro j₁ j₂ hj₁ hj₂ hlt
            rw [appM_mkFuncM hs_def hs_mem hj₁, appM_mkFuncM hs_def hs_mem hj₂]
            exact (ih j₂ hj₂ (hα_ord.1 δ hδα j₂ hj₂)).2.1 j₁ hlt
          obtain ⟨u₂, _, hu₂bd⟩ := hcl.2 δ s hδ (hcl.1.1.1.1 α hα_lt δ hδα) hs_fn hs_desc
          have hu_le : ∀ j : M, j ∈ₘ δ → ple ℙ₂ u₂ (fstM (H ⬝ₘ j)) := fun j hj => by
            have h := hu₂bd j hj; rwa [appM_mkFuncM hs_def hs_mem hj] at h
          exact ⟨u₂, ple_trans ℙ₂ (hu_le (emptyM M) h0δ) (ih (emptyM M) h0δ (hα_ord.1 δ hδα _ h0δ)).1, hu_le⟩
      obtain ⟨u₂, hu₂q₂, hu₂bd⟩ := hu_ex
      obtain ⟨r₂, S, hr₂u₂, hSB, hSlt, hScov⟩ := prod_cc_closed_single_cover hcc hcl hκ_le fdot.2 hp₀F
        (ple_refl ℙ₁ hp₁P) (ple_trans ℙ₂ hu₂q₂ hq₂p₂) hδα
      obtain ⟨idx₀, hidx₀θ, hwo₀⟩ := hwo_bij.2 (opairM r₂ S)
        (opairM_mem_prodM.mpr ⟨ple_mem_left ℙ₂ hr₂u₂, mem_powersetM.mpr hSB⟩)
      have hdom : domM (restrictM H δ) = δ := domM_eq_of_isFuncM (isFuncM_restrict hH.2.1 (hα_ord.1 δ hδα))
      have hex_good : ∃ idx : M, IsOrdinalM idx ∧ idx ∈ₘ θ ∧
          ple ℙ₂ (fstM (wo ⬝ₘ idx)) q₂ ∧
          (∀ j : M, j ∈ₘ domM (restrictM H δ) → ple ℙ₂ (fstM (wo ⬝ₘ idx)) (fstM (restrictM H δ ⬝ₘ j))) ∧
          (sndM (wo ⬝ₘ idx) ∈ₘ powersetM B ∧ CardLtM (sndM (wo ⬝ₘ idx)) κ ∧
            ∀ u₁ : M, ple ℙ₁ u₁ p₁ → ∃ v₁ b : M, ple ℙ₁ v₁ u₁ ∧ b ∈ₘ sndM (wo ⬝ₘ idx) ∧
              Forces ℙ (opairM v₁ (fstM (wo ⬝ₘ idx))) appCheckFormula
                ![fdot.1, checkM ℙ (domM (restrictM H δ)), checkM ℙ b]) := by
        refine ⟨idx₀, isOrdinalM_mem hθ_ord hidx₀θ, hidx₀θ, ?_, ?_, ?_⟩
        · rw [hwo₀, fstM_opairM]; exact ple_trans ℙ₂ hr₂u₂ hu₂q₂
        · intro j hj
          rw [hdom] at hj
          rw [hwo₀, fstM_opairM, appM_restrict hH.2.1 (hα_ord.1 δ hδα) hj]
          exact ple_trans ℙ₂ hr₂u₂ (hu₂bd j hj)
        · rw [hwo₀, fstM_opairM, sndM_opairM, hdom]
          exact ⟨mem_powersetM.mpr hSB, hSlt, hScov⟩
      have hsp := ordMinM_spec hStep_rel hex_good
      rw [hH.2.2 δ hδα]
      dsimp only [stepFn]
      refine ⟨hsp.2.1.2.1, fun j hj => ?_, ?_⟩
      · have h := hsp.2.1.2.2.1 j (hdom.symm ▸ hj)
        rwa [appM_restrict hH.2.1 (hα_ord.1 δ hδα) hj] at h
      · simpa only [hdom] using hsp.2.1.2.2.2
    -- Take a single lower bound `r₂* ≤ q₂` below all `fstM (H ⬝ₘ i)` (`i ∈ₘ α`)!
    have hr₂_ex : ∃ r₂ : M, ple ℙ₂ r₂ q₂ ∧ ∀ i : M, i ∈ₘ α → ple ℙ₂ r₂ (fstM (H ⬝ₘ i)) := by
      by_cases hα0 : α = emptyM M
      · exact ⟨q₂, ple_refl ℙ₂ hq₂, fun i hi => (notMem_emptyM i (hα0 ▸ hi)).elim⟩
      · have h0α : emptyM M ∈ₘ α := zero_mem_of_ne_empty hα_ord hα0
        have hs_def : DefFn1 M (fun i => fstM (H ⬝ₘ i)) := DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_fstM
        have hs_mem : ∀ i : M, i ∈ₘ α → fstM (H ⬝ₘ i) ∈ₘ ℙ₂.P := fun i hi => ple_mem_left ℙ₂ (hH_ok i hi).1
        set s := mkFuncM α hs_def
        have hs_fn : IsFuncM s α ℙ₂.P := isFuncM_mkFuncM hs_def hs_mem
        have hs_desc : ∀ i₁ i₂ : M, i₁ ∈ₘ α → i₂ ∈ₘ α → i₁ ∈ₘ i₂ → ple ℙ₂ (s ⬝ₘ i₂) (s ⬝ₘ i₁) := by
          intro i₁ i₂ hi₁ hi₂ hlt
          rw [appM_mkFuncM hs_def hs_mem hi₁, appM_mkFuncM hs_def hs_mem hi₂]
          exact (hH_ok i₂ hi₂).2.1 i₁ hlt
        obtain ⟨r₂, _, hr₂bd⟩ := hcl.2 α s hα_ord hα_lt hs_fn hs_desc
        have hr_le : ∀ i : M, i ∈ₘ α → ple ℙ₂ r₂ (fstM (H ⬝ₘ i)) := fun i hi => by
          have h := hr₂bd i hi; rwa [appM_mkFuncM hs_def hs_mem hi] at h
        exact ⟨r₂, ple_trans ℙ₂ (hr_le (emptyM M) h0α) (hH_ok (emptyM M) h0α).1, hr_le⟩
    obtain ⟨r₂, hr₂q₂, hr₂bd⟩ := hr₂_ex
    have hF_def : DefFn1 M (fun i => sndM (H ⬝ₘ i)) := DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_sndM
    have hF_mem : ∀ i : M, i ∈ₘ α → sndM (H ⬝ₘ i) ∈ₘ powersetM B := fun i hi => (hH_ok i hi).2.2.1
    set F := mkFuncM α hF_def
    have hF_fn : IsFuncM F α (powersetM B) := isFuncM_mkFuncM hF_def hF_mem
    refine ⟨r₂, (mem_sepM hD_def).mpr ⟨ple_mem_left ℙ₂ hr₂q₂, F, mem_funsM.mpr hF_fn, fun i hi => ?_⟩, hr₂q₂⟩
    rw [appM_mkFuncM hF_def hF_mem hi]
    refine ⟨(hH_ok i hi).2.2.1, (hH_ok i hi).2.2.2.1, fun u₁ hu₁p₁ => ?_⟩
    obtain ⟨v₁, b, hv₁u₁, hbS, hvf⟩ := (hH_ok i hi).2.2.2.2 u₁ hu₁p₁
    exact ⟨v₁, b, hv₁u₁, hbS,
      forces_le ℙ (ple_prodPoset_iff.mpr ⟨ple_refl ℙ₁ (ple_mem_left ℙ₁ hv₁u₁), hr₂bd i hi⟩) hvf⟩
  -- Meet `D` below `p₂` in `projRightG G`!
  have hG₁ := isGenericFilter_projLeftG hG
  have hG₂ := isGenericFilter_projRightG hG
  obtain ⟨r₂, hr₂G₂, hr₂D, _⟩ := hG₂.meets_denseBelow ℙ₂ ⟨p₁, hp₀G⟩ hD_below
  obtain ⟨F, hF_funs, hF_spec⟩ := ((mem_sepM hD_def).mp hr₂D).2
  have hF_fn : IsFuncM F α (powersetM B) := mem_funsM.mp hF_funs
  refine ⟨F, hF_fn, fun i hi => (hF_spec i hi).2.1, fun i hi => ?_⟩
  -- Meet the dense-below-`p₁` set in `ℙ₁` deciding `(f ⬝ₘ embedG i) ∈ₘ embedG (F ⬝ₘ i)`!
  have hE₁_def : Def1 M (fun v₁ => ∃ b : M, b ∈ₘ (F ⬝ₘ i) ∧
      Forces ℙ (opairM v₁ r₂) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
    have h2 : Def2 M (fun v₁ b => Forces ℙ (opairM v₁ r₂) appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) := by
      have h3 : Def3 M (fun v₁ b q => opairM v₁ r₂ = q ∧
          Forces ℙ q appCheckFormula ![fdot.1, checkM ℙ i, checkM ℙ b]) :=
        (Def3.of_def2_02 (DefFn2.fix_right defFn2_opairM r₂)).and
          (Def3.of_def2_12 (Def2.of_def3_second i (def3_forces_appCheck ℙ fdot.1)).swap)
      exact (Def2.ex_of_def3 h3).iff_of_equiv fun v₁ b =>
        ⟨fun ⟨q, hq, hf'⟩ => hq ▸ hf', fun h' => ⟨opairM v₁ r₂, rfl, h'⟩⟩
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (F ⬝ₘ i))).and h2)
  set E₁ := sepM ℙ₁.P hE₁_def
  have hE₁_below : IsDenseBelowM ℙ₁ E₁ p₁ := by
    refine ⟨sepM_sub hE₁_def, fun u₁ _ hu₁p₁ => ?_⟩
    obtain ⟨v₁, b, hv₁u₁, hbFi, hvf⟩ := (hF_spec i hi).2.2 u₁ hu₁p₁
    exact ⟨v₁, (mem_sepM hE₁_def).mpr ⟨ple_mem_left ℙ₁ hv₁u₁, b, hbFi, hvf⟩, hv₁u₁⟩
  obtain ⟨v₁, hv₁G₁, hv₁E₁, _⟩ := hG₁.meets_denseBelow ℙ₁ ⟨p₂, hp₀G⟩ hE₁_below
  obtain ⟨b, hbFi, hvf⟩ := ((mem_sepM hE₁_def).mp hv₁E₁).2
  have hv₁r₂G : opairM v₁ r₂ ∈ G := (mem_prod_generic_iff hG).mpr ⟨hv₁G₁, hr₂G₂⟩
  let tup : Fin 3 → PName ℙ := ![fdot, ⟨checkM ℙ i, isPName_checkM ℙ i⟩, ⟨checkM ℙ b, isPName_checkM ℙ b⟩]
  have hreal : appCheckFormula.Realize Empty.elim (fun k : Fin 3 => mkExt ℙ hG (tup k)) := by
    rw [truth_lemma ℙ hG appCheckFormula tup]
    refine ⟨opairM v₁ r₂, hv₁r₂G, ?_⟩
    have hval : (fun k : Fin 3 => (tup k).1) = ![fdot.1, checkM ℙ i, checkM ℙ b] := by
      funext k; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) k
    rwa [hval]
  have hvec : (fun k : Fin 3 => mkExt ℙ hG (tup k)) = ![mkExt ℙ hG fdot, embedG ℙ hG i, embedG ℙ hG b] := by
    funext k; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) k
  rw [hvec, realize_appCheckFormula] at hreal
  change (mkExt ℙ hG fdot ⬝ₘ embedG ℙ hG i) ∈ₘ embedG ℙ hG (F ⬝ₘ i)
  rw [appM_eq_of_mem hf hreal]
  exact (embedG_mem_iff ℙ hG).mpr hbFi

/-- **Easton's Product Preservation Theorem**: if `ℙ₁` is `κ`-cc, `ℙ₂` is `lam`-closed,
`lam` is regular in `M`, and `κ ⊆ₘ lam`, then `embedG (prodPoset ℙ₁ ℙ₂) hG lam` remains a
regular cardinal (in particular a cardinal) in `ForcingExt (prodPoset ℙ₁ ℙ₂) hG`. -/
theorem prod_cc_closed_preserves_regular [Countable M] {ℙ₁ ℙ₂ : ForcingPoset M} {G : Set M}
    (hG : IsGenericFilter (prodPoset ℙ₁ ℙ₂) G) {κ lam : M}
    (hcc : IsKappaCCM ℙ₁ κ) (hcl : IsKappaClosedM ℙ₂ lam)
    (hlam : IsRegularCardM lam) (hκ_le : κ ⊆ₘ lam) :
    IsRegularCardM (embedG (prodPoset ℙ₁ ℙ₂) hG lam) := by
  let ℙ := prodPoset ℙ₁ ℙ₂
  have hbound : ∀ α' f : ForcingExt ℙ hG, α' ∈ₘ embedG ℙ hG lam →
      IsFuncM f α' (embedG ℙ hG lam) →
      ∃ δ' : ForcingExt ℙ hG, δ' ∈ₘ embedG ℙ hG lam ∧ ∀ i : ForcingExt ℙ hG, i ∈ₘ α' → (f ⬝ₘ i) ∈ₘ δ' := by
    intro α' f hα' hf
    rcases (mem_embedG_iff ℙ hG α' lam).mp hα' with ⟨α, hα, rfl⟩
    obtain ⟨F, hF_fn, hF_lt, hF_cov⟩ := prod_cc_closed_func_covering hG hcc hcl hκ_le
      (isOrdinalM_mem hlam.1.1.1 hα) hα hf
    have hbd_i : ∀ i : M, i ∈ₘ α → ∃ δ : M, δ ∈ₘ lam ∧ ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ δ := by
      intro i hi
      have hFi_sub : (F ⬝ₘ i) ⊆ₘ lam := mem_powersetM.mp (appM_mem hF_fn hi)
      have hFi_lt_lam : cardM (F ⬝ₘ i) ∈ₘ lam := by
        have hlt_κ : cardM (F ⬝ₘ i) ∈ₘ κ := by
          rw [← cardM_eq_self hcc.1.1]; exact cardM_lt_iff.mpr (hF_lt i hi)
        exact hκ_le _ hlt_κ
      obtain ⟨e, he_bij⟩ := cardM_cardEq (F ⬝ₘ i)
      have he_lam : IsFuncM e (cardM (F ⬝ₘ i)) lam :=
        ⟨fun p hp => by
          rcases mem_prodM.mp (he_bij.1.1.1 p hp) with ⟨j, hj, y, hy, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hj, hFi_sub y hy⟩,
         fun j hj => by
          obtain ⟨y, hy, hjy, huniq⟩ := he_bij.1.1.2 j hj
          exact ⟨y, hFi_sub y hy, hjy, huniq⟩⟩
      obtain ⟨δ, hδ, hδbd⟩ := hlam.2 (cardM (F ⬝ₘ i)) e hFi_lt_lam he_lam
      refine ⟨δ, hδ, fun y hy => ?_⟩
      obtain ⟨j, hj, hej⟩ := he_bij.2 y hy
      exact hej ▸ hδbd j hj
    have hR : Def2 M (fun i δ => δ ∈ₘ lam ∧ ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ δ) := by
      have hFi : Def2 M (fun i y => y ∈ₘ (F ⬝ₘ i)) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM F)).and
          (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun i y =>
          ⟨fun ⟨S, hS, hyS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨F ⬝ₘ i, rfl, h⟩⟩
      have hall : Def2 M (fun i δ => ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ δ) :=
        Def2.all_of_def3 ((Def3.of_def2_02 hFi).imp (Def3.of_def2_12 Def2.mem.swap))
      exact (Def2.of_def1_right (Def1.mem_const lam)).and hall
    let supFi : M → M := ordMinM _ hR
    have hsup_def : DefFn1 M supFi := defFn1_ordMinM hR
    have hsup_mem : ∀ i : M, i ∈ₘ α → supFi i ∈ₘ lam := fun i hi => by
      obtain ⟨δ, hδ, hδbd⟩ := hbd_i i hi
      exact (ordMinM_spec hR ⟨δ, isOrdinalM_mem hlam.1.1.1 hδ, hδ, hδbd⟩).2.1.1
    have hsup_bd : ∀ i : M, i ∈ₘ α → ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ supFi i := fun i hi => by
      obtain ⟨δ, hδ, hδbd⟩ := hbd_i i hi
      exact (ordMinM_spec hR ⟨δ, isOrdinalM_mem hlam.1.1.1 hδ, hδ, hδbd⟩).2.1.2
    obtain ⟨δ, hδ, hδbd⟩ := hlam.2 α (mkFuncM α hsup_def) hα (isFuncM_mkFuncM hsup_def hsup_mem)
    refine ⟨embedG ℙ hG δ, (embedG_mem_iff ℙ hG).mpr hδ, fun i' hi' => ?_⟩
    rcases (mem_embedG_iff ℙ hG i' α).mp hi' with ⟨i, hi, rfl⟩
    rcases (mem_embedG_iff ℙ hG _ (F ⬝ₘ i)).mp (hF_cov i hi) with ⟨y, hyFi, hyeq⟩
    rw [hyeq, embedG_mem_iff ℙ hG]
    have h1 : y ∈ₘ supFi i := hsup_bd i hi y hyFi
    have h2 : supFi i ∈ₘ δ := by
      have h := hδbd i hi; rwa [appM_mkFuncM hsup_def hsup_mem hi] at h
    exact (isOrdinalM_mem hlam.1.1.1 hδ).1 _ h2 y h1
  have hcard : IsCardinalM (embedG ℙ hG lam) := by
    refine ⟨(embedG_isOrdinalM ℙ hG).mpr hlam.1.1.1, fun β' hβ' ⟨f, hf⟩ => ?_⟩
    obtain ⟨δ', hδ', hδbd⟩ := hbound β' f hβ' hf.1.1
    obtain ⟨i', hi', hfi'⟩ := hf.2 δ' hδ'
    exact mem_irreflM δ' (hfi' ▸ hδbd i' hi')
  refine ⟨⟨hcard, ?_⟩, hbound⟩
  rw [← embedG_omegaM ℙ hG]
  exact (embedG_subM ℙ hG).mpr hlam.1.2

end Forcing
end Erdos623

