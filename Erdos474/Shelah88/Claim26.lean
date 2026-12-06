/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Claim26Alg

/-!
# `[Sh88]` Claim 2.6: Square-Bracket Stage Data Construction (`claim26_sb_stage`)

Given a measurable cardinal `κ` with normal ultrafilter `U`, a clean Shelah iteration
`IsCleanShelahIterM κ Q`, a coloring specification `IsColorSpecM (P_κ) κ D`, a club `C ⊆ κ`,
an ordinal `α₀ < κ`, and a base condition `p₀ ∈ P_κ` with `domM p₀ ⊆ α₀`:

1. Calls `claim26_indisc_algebra` to extract `(δ, θ, N, h)` with Clauses A–D and `IsColorSpecM Pδ δ Dδ`.
2. Proves the one-step pair amalgamation lemma on `N_{ {0} }`, `N_{ {1} }`, `N_{ {0, 1} }`
   yielding exact boundary restrictions `restrictSet q₁ N_{ {0} } = p₁`,
   `restrictSet q₁ N_{ {1} } = pushCond h₀₁ p₂`, and swapped for `q₂`.
3. Executes finite descent on `Fin 3 × Fin 3` (`GoodPairs` cardinality minimization) to find
   `(r₀, e₁, e₂)` with `r₀ ≤ p₀` and `domM r₀ ⊆ N_{ {0} }`.
4. Transports `(r₀, q₁, q₂)` via `h_{{0, 1}, {ξ, ζ}}` to all `ξ < ζ < ω₁` and packages
   a complete clean square-bracket stage `data` satisfying `IsSBStageDataM Pδ δ data`!
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Small Helper Lemmas for Cardinality of Singletons/Pairs and `Fin 3` -/

private lemma cardM_sing_eq (a b : M) : cardM (singM a) = cardM (singM b) :=
  cardM_eq_iff.mpr ⟨mkFuncM (singM a) (DefFn1.const b),
    ⟨isFuncM_mkFuncM (DefFn1.const b) fun _ _ => mem_singM.mpr rfl,
     fun _ hx _ hy _ => (mem_singM.mp hx).trans (mem_singM.mp hy).symm⟩,
    fun _ hy => ⟨a, mem_singM.mpr rfl,
      (appM_mkFuncM (DefFn1.const b) (fun _ _ => mem_singM.mpr rfl) (mem_singM.mpr rfl)).trans (mem_singM.mp hy).symm⟩⟩

private lemma cardM_pair_eq {a b c d : M} (hab : a ≠ b) (hcd : c ≠ d) :
    cardM (pairM a b) = cardM (pairM c d) := by
  let gFn : M → M := open Classical in fun x => if x = a then c else d
  have hg_def : DefFn1 M gFn :=
    (((Def2.of_def1_left (Def1.eq_const a)).and (DefFn1.const c)).or
      ((Def2.of_def1_left (Def1.eq_const a).not).and (DefFn1.const d))).iff_of_equiv fun x y => by
      dsimp only [gFn]; split_ifs with h0 <;> simp [h0]
  have hg_ran : ∀ x : M, x ∈ₘ pairM a b → gFn x ∈ₘ pairM c d := fun x _ => by
    dsimp only [gFn]; split_ifs; exact mem_pairM.mpr (Or.inl rfl); exact mem_pairM.mpr (Or.inr rfl)
  have ha : (mkFuncM (pairM a b) hg_def ⬝ₘ a) = c := by
    rw [appM_mkFuncM hg_def hg_ran (mem_pairM.mpr (Or.inl rfl))]; dsimp only [gFn]; simp
  have hb : (mkFuncM (pairM a b) hg_def ⬝ₘ b) = d := by
    rw [appM_mkFuncM hg_def hg_ran (mem_pairM.mpr (Or.inr rfl))]; dsimp only [gFn]; simp [hab.symm]
  refine cardM_eq_iff.mpr ⟨mkFuncM (pairM a b) hg_def, ⟨isFuncM_mkFuncM hg_def hg_ran, fun x hx y hy heq => ?_⟩, fun y hy => ?_⟩
  · rcases mem_pairM.mp hx with rfl | rfl <;> rcases mem_pairM.mp hy with rfl | rfl
    · rfl
    · rw [ha, hb] at heq; exact (hcd heq).elim
    · rw [ha, hb] at heq; exact (hcd heq.symm).elim
    · rfl
  · rcases mem_pairM.mp hy with rfl | rfl
    · exact ⟨a, mem_pairM.mpr (Or.inl rfl), ha⟩
    · exact ⟨b, mem_pairM.mpr (Or.inr rfl), hb⟩

private lemma mem_threeM_iff_fin3 {k : M} :
    k ∈ₘ natToM M 3 ↔ ∃ i : Fin 3, k = natToM M i.val := by
  simp only [natToM, mem_succOrdM]
  constructor
  · rintro (rfl | rfl | rfl | h)
    · exact ⟨⟨2, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact (notMem_emptyM k h).elim
  · rintro ⟨⟨v, hv⟩, rfl⟩
    match v, hv with
    | 0, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inl rfl

private lemma fin3_mem_threeM (i : Fin 3) : natToM M i.val ∈ₘ natToM M 3 :=
  mem_threeM_iff_fin3.mpr ⟨i, rfl⟩

/-! ### 2. Main Theorem: `[Sh88]` Claim 2.6 (`claim26_sb_stage`) -/

/-- **Shelah (1988) Claim 2.6 (`claim26_sb_stage`)**:
from a measurable cardinal `κ` with normal ultrafilter `U`, a clean Shelah iteration `Q` of
length `κ`, a coloring specification `D` on `P_κ`, a club `C ⊆ κ`, `α₀ < κ`, and `p₀ ∈ P_κ`
with `domM p₀ ⊆ α₀`, constructs a limit ordinal `δ ∈ C` above `α₀` and a clean square-bracket
stage package `data` satisfying `IsSBStageDataM (P_δ) δ data` with `sbD data = D_δ` and
`pleIter (sbR data ⬝ₘ ξ) p₀` for all `ξ ∈ ω₁`! -/
theorem claim26_sb_stage {κ U Q D C α₀ p₀ : M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hQ : IsCleanShelahIterM κ Q)
    (hD : IsColorSpecM (iterPseq Q ⬝ₘ κ) κ D)
    (hC : IsClubM κ C) (hα₀ : α₀ ∈ₘ κ)
    (hp₀ : p₀ ∈ₘ (iterPseq Q ⬝ₘ κ)) (hp₀_dom : domM p₀ ⊆ₘ α₀) :
    ∃ δ data : M,
      let ω₁ := succCardM (omegaM M)
      let Pδ := iterPseq Q ⬝ₘ δ
      let Dδ := D ∩ₘ prodM (prodM δ δ) (prodM (natToM M 3) Pδ)
      δ ∈ₘ C ∧ α₀ ∈ₘ δ ∧ IsLimitOrdM δ ∧
      sbD data = Dδ ∧
      IsSBStageDataM Pδ δ data ∧
      sbH data ⊆ₘ prodM (prodM (subLe2M ω₁) (subLe2M ω₁)) (powersetM (prodM δ δ)) ∧
      data = packSBData (sbD data) (sbE1 data) (sbE2 data) (sbTheta data) (sbN data) (sbH data) (sbR data) ∧
      (∀ u : M, u ∈ₘ subLe2M ω₁ → CardLeM (sbN data ⬝ₘ u) ω₁) ∧
      (∀ ξ : M, ξ ∈ₘ ω₁ → pleIter (sbR data ⬝ₘ ξ) p₀) := by
  classical
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
  have h1ω₁ : natToM M 1 ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 1)
  have h0lt1 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
  have h0ne1 : emptyM M ≠ natToM M 1 := fun h' => mem_irreflM (emptyM M) (h' ▸ h0lt1)
  -- Step 1: Extract the indiscernible system `(δ, θ, N, h)` with Clauses A–D!
  obtain ⟨δ, θ, N, h, hδC, hα₀_δ, hδ_lim, hDδ_spec,
    hθ_fn, hθ_inc, hθ_cof, hN_fn, hN_props, hN_inter,
    hh_bij, hh_id, hh_comp, hh_pair_sing, hθ_sing, hθ_pair, hh_θ,
    hClauseA, hClauseB, hClauseC1, hClauseC2, hClauseD⟩ :=
    claim26_indisc_algebra hκ hωκ hU hQ hD hC hα₀ hp₀ hp₀_dom
  set Pδ := iterPseq Q ⬝ₘ δ
  set Dδ := D ∩ₘ prodM (prodM δ δ) (prodM (natToM M 3) Pδ)
  have hδ_κ : δ ∈ₘ κ := hC.1 δ hδC
  have hδ_s : δ ∈ₘ succOrdM κ := mem_succOrdM.mpr (Or.inr hδ_κ)
  have hκ_s : κ ∈ₘ succOrdM κ := mem_succOrdM.mpr (Or.inl rfl)
  have hδ_sub_κ : δ ⊆ₘ κ := hκ.1.1.1 δ hδ_κ
  -- Step 2: Clean `h` to `hClean` on `subLe2M ω₁ × subLe2M ω₁ → powersetM (δ × δ)`!
  let hCleanFn : M → M := open Classical in fun st =>
    if cardM (fstM st) = cardM (sndM st) then h ⬝ₘ st else emptyM M
  have hhClean_def : DefFn1 M hCleanFn := by
    have hcd : Def1 M (fun st => cardM (fstM st) = cardM (sndM st)) :=
      (Definable.ex (Definable.ex
        (((DefFn1.comp defFn1_fstM defFn1_cardM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
          (((DefFn1.comp defFn1_sndM defFn1_cardM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            (Definable.eq 1 2))))).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : cardM (fstM (xs 0)) = a := h1; have h2' : cardM (sndM (xs 0)) = b := h2; dsimp only; rw [h1', h2']; exact h3,
         fun he => ⟨cardM (fstM (xs 0)), cardM (sndM (xs 0)), rfl, rfl, he⟩⟩
    exact (((Def2.of_def1_left hcd).and (DefFn2.fix_left defFn2_appM h)).or
      ((Def2.of_def1_left hcd.not).and (DefFn1.const (emptyM M)))).iff_of_equiv fun st y => by
      dsimp only [hCleanFn]; split_ifs with hc <;> simp [hc]
  have hhClean_ran : ∀ st : M, st ∈ₘ prodM (subLe2M ω₁) (subLe2M ω₁) → hCleanFn st ∈ₘ powersetM (prodM δ δ) := fun st hst => by
    rcases mem_prodM.mp hst with ⟨s, hs, t, ht, rfl⟩
    dsimp only [hCleanFn]; rw [fstM_opairM, sndM_opairM]
    split_ifs with hcard
    · refine mem_powersetM.mpr fun q hq => ?_
      rcases mem_prodM.mp ((hh_bij s t hs ht hcard).1.1.1.1 q hq) with ⟨a, ha, b, hb, rfl⟩
      exact opairM_mem_prodM.mpr ⟨mem_powersetM.mp (appM_mem hN_fn hs) a ha, mem_powersetM.mp (appM_mem hN_fn ht) b hb⟩
    · exact mem_powersetM.mpr (emptyM_sub _)
  let hClean := mkFuncM (prodM (subLe2M ω₁) (subLe2M ω₁)) hhClean_def
  have hhClean_fn : IsFuncM hClean (prodM (subLe2M ω₁) (subLe2M ω₁)) (powersetM (prodM δ δ)) :=
    isFuncM_mkFuncM hhClean_def hhClean_ran
  have hhClean_app : ∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
      (hClean ⬝ₘ opairM s t) = (h ⬝ₘ opairM s t) := fun s t hs ht hcard => by
    rw [appM_mkFuncM hhClean_def hhClean_ran (opairM_mem_prodM.mpr ⟨hs, ht⟩)]
    dsimp only [hCleanFn]; rw [fstM_opairM, sndM_opairM]; simp [hcard]
  -- Useful abbreviations for `N_∅, N_{ {0} }, N_{ {1} }, N_{ {0, 1} }, h01, h10`!
  have hs0 : singM (emptyM M) ∈ₘ subLe2M ω₁ := singM_mem_subLe2M h0ω₁
  have hs1 : singM (natToM M 1) ∈ₘ subLe2M ω₁ := singM_mem_subLe2M h1ω₁
  have hp01 : pairM (emptyM M) (natToM M 1) ∈ₘ subLe2M ω₁ := pairM_mem_subLe2M h0ω₁ h1ω₁
  have he0 : emptyM M ∈ₘ subLe2M ω₁ := emptyM_mem_subLe2M ω₁
  set N0 := N ⬝ₘ emptyM M
  set Ns0 := N ⬝ₘ singM (emptyM M)
  set Ns1 := N ⬝ₘ singM (natToM M 1)
  set Np01 := N ⬝ₘ pairM (emptyM M) (natToM M 1)
  set h01 := h ⬝ₘ opairM (singM (emptyM M)) (singM (natToM M 1))
  set h10 := h ⬝ₘ opairM (singM (natToM M 1)) (singM (emptyM M))
  have hh01_sp := hh_bij _ _ hs0 hs1 (cardM_sing_eq _ _)
  have hh10_sp := hh_bij _ _ hs1 hs0 (cardM_sing_eq _ _)
  have hN0_sub_Ns0 : N0 ⊆ₘ Ns0 := fun x hx => by
    have hi := hN_inter (emptyM M) (singM (emptyM M)) he0 hs0
    have hem : (emptyM M ∩ₘ singM (emptyM M)) = emptyM M := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun h' => (notMem_emptyM z h').elim⟩
    rw [hem] at hi; exact (mem_interM.mp (hi.symm ▸ (show x ∈ₘ (N ⬝ₘ emptyM M) from hx))).2
  have hN0_sub_Ns1 : N0 ⊆ₘ Ns1 := fun x hx => by
    have hi := hN_inter (emptyM M) (singM (natToM M 1)) he0 hs1
    have hem : (emptyM M ∩ₘ singM (natToM M 1)) = emptyM M := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun h' => (notMem_emptyM z h').elim⟩
    rw [hem] at hi; exact (mem_interM.mp (hi.symm ▸ (show x ∈ₘ (N ⬝ₘ emptyM M) from hx))).2
  have hNs0_inter_Ns1 : (Ns0 ∩ₘ Ns1) = N0 := by
    have hi := hN_inter (singM (emptyM M)) (singM (natToM M 1)) hs0 hs1
    have hem : (singM (emptyM M) ∩ₘ singM (natToM M 1)) = emptyM M := extM fun z => by
      rw [mem_interM, mem_singM, mem_singM]; exact ⟨fun ⟨h1, h2⟩ => (h0ne1 (h1.symm.trans h2)).elim, fun h' => (notMem_emptyM z h').elim⟩
    rwa [hem] at hi
  have hNs0_sub_Np01 : Ns0 ⊆ₘ Np01 := fun x hx => by
    have hi := hN_inter (singM (emptyM M)) (pairM (emptyM M) (natToM M 1)) hs0 hp01
    have hem : (singM (emptyM M) ∩ₘ pairM (emptyM M) (natToM M 1)) = singM (emptyM M) := extM fun z => by
      rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inl h'⟩⟩
    rw [hem] at hi; exact (mem_interM.mp (hi.symm ▸ (show x ∈ₘ (N ⬝ₘ singM (emptyM M)) from hx))).2
  have hNs1_sub_Np01 : Ns1 ⊆ₘ Np01 := fun x hx => by
    have hi := hN_inter (singM (natToM M 1)) (pairM (emptyM M) (natToM M 1)) hs1 hp01
    have hem : (singM (natToM M 1) ∩ₘ pairM (emptyM M) (natToM M 1)) = singM (natToM M 1) := extM fun z => by
      rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inr h'⟩⟩
    rw [hem] at hi; exact (mem_interM.mp (hi.symm ▸ (show x ∈ₘ (N ⬝ₘ singM (natToM M 1)) from hx))).2
  have hNs0_sub_δ : Ns0 ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn hs0)
  have hNs1_sub_δ : Ns1 ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn hs1)
  -- Helper: `pushCond h10 (pushCond h01 x) = x` for `domM x ⊆ Ns0` and vice versa!
  have hpush_10_01 : ∀ x : M, x ∈ₘ Pδ → domM x ⊆ₘ Ns0 → pushCond h10 (pushCond h01 x) = x := fun x hx hdom => by
    have hxf := ((hQ.1.2.2.2.2.2 δ hδ_s x).mp hx).1
    rw [pushCond_comp hxf hdom fun a ha => hh_comp _ _ _ hs0 hs1 hs0 (cardM_sing_eq _ _) (cardM_sing_eq _ _) a ha]
    exact pushCond_id hxf hdom fun a ha => hh_id _ hs0 a ha
  have hpush_01_10 : ∀ x : M, x ∈ₘ Pδ → domM x ⊆ₘ Ns1 → pushCond h01 (pushCond h10 x) = x := fun x hx hdom => by
    have hxf := ((hQ.1.2.2.2.2.2 δ hδ_s x).mp hx).1
    rw [pushCond_comp hxf hdom fun a ha => hh_comp _ _ _ hs1 hs0 hs1 (cardM_sing_eq _ _) (cardM_sing_eq _ _) a ha]
    exact pushCond_id hxf hdom fun a ha => hh_id _ hs1 a ha
  -- Helper: `restrictSet (pushCond h01 x) N0 = restrictSet x N0` (and for `h10`)!
  have hres_push01_N0 : ∀ x : M, x ∈ₘ Pδ → domM x ⊆ₘ Ns0 → restrictSet (pushCond h01 x) N0 = restrictSet x N0 := fun x hx hdom => by
    have hxf := ((hQ.1.2.2.2.2.2 δ hδ_s x).mp hx).1
    have hsub_map : ∀ a : M, a ∈ₘ Ns0 → (a ∈ₘ N0 ↔ (h01 ⬝ₘ a) ∈ₘ N0) := fun a ha =>
      ⟨fun ha0 => (hh01_sp.2.2 a ha0).symm ▸ ha0, fun hfa0 => by
         have : (h01 ⬝ₘ (h01 ⬝ₘ a)) = (h01 ⬝ₘ a) := hh01_sp.2.2 _ hfa0
         exact hh01_sp.1.1.2 a ha (h01 ⬝ₘ a) (hN0_sub_Ns0 _ hfa0) this.symm ▸ hfa0⟩
    rw [← pushCond_restrictSet hxf hh01_sp.1.1 hdom hsub_map]
    exact pushCond_id (restrictSet_mem_finPartFunsM hxf)
      (by rw [domM_restrictSet hxf]; exact fun z hz => (mem_interM.mp hz).2)
      fun a ha => hh01_sp.2.2 a ha
  have hres_push10_N0 : ∀ x : M, x ∈ₘ Pδ → domM x ⊆ₘ Ns1 → restrictSet (pushCond h10 x) N0 = restrictSet x N0 := fun x hx hdom => by
    have hxf := ((hQ.1.2.2.2.2.2 δ hδ_s x).mp hx).1
    have hsub_map : ∀ a : M, a ∈ₘ Ns1 → (a ∈ₘ N0 ↔ (h10 ⬝ₘ a) ∈ₘ N0) := fun a ha =>
      ⟨fun ha0 => (hh10_sp.2.2 a ha0).symm ▸ ha0, fun hfa0 => by
         have : (h10 ⬝ₘ (h10 ⬝ₘ a)) = (h10 ⬝ₘ a) := hh10_sp.2.2 _ hfa0
         exact hh10_sp.1.1.2 a ha (h10 ⬝ₘ a) (hN0_sub_Ns1 _ hfa0) this.symm ▸ hfa0⟩
    rw [← pushCond_restrictSet hxf hh10_sp.1.1 hdom hsub_map]
    exact pushCond_id (restrictSet_mem_finPartFunsM hxf)
      (by rw [domM_restrictSet hxf]; exact fun z hz => (mem_interM.mp hz).2)
      fun a ha => hh10_sp.2.2 a ha
  -- Helper: join `x ∈ Pδ` (`domM x ⊆ Ns0`) and `y ∈ Pδ` (`domM y ⊆ Ns1`) agreeing on `N0` into `Pδ` with `domM ⊆ Np01`!
  have hjoin01 : ∀ x y : M, x ∈ₘ Pδ → y ∈ₘ Pδ → domM x ⊆ₘ Ns0 → domM y ⊆ₘ Ns1 →
      restrictSet x N0 = restrictSet y N0 →
      ∃ z : M, z ∈ₘ Pδ ∧ domM z ⊆ₘ Np01 ∧ pleIter z x ∧ pleIter z y := fun x y hx hy hdx hdy hag => by
    have hxf := ((hQ.1.2.2.2.2.2 δ hδ_s x).mp hx).1
    have hyf := ((hQ.1.2.2.2.2.2 δ hδ_s y).mp hy).1
    have hFsub : pairM x y ⊆ₘ Pδ := fun a ha => (mem_pairM.mp ha).elim (· ▸ hx) (· ▸ hy)
    have hFfin : IsFiniteM (pairM x y) := by
      have : pairM x y = insertM x (singM y) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
      rw [this]; exact isFiniteM_insert (isFiniteM_singM _)
    have hxy_eq : ∀ γ : M, γ ∈ₘ domM x → γ ∈ₘ domM y → (x ⬝ₘ γ) = (y ⬝ₘ γ) := fun γ h1 h2 => by
      have hγ0 : γ ∈ₘ N0 := hNs0_inter_Ns1 ▸ mem_interM.mpr ⟨hdx γ h1, hdy γ h2⟩
      rw [← appM_restrictSet hxf h1 hγ0, hag, appM_restrictSet hyf h2 hγ0]
    have hcomp : ∀ a₁ a₂ : M, a₁ ∈ₘ pairM x y → a₂ ∈ₘ pairM x y → ∀ γ : M, γ ∈ₘ domM a₁ → γ ∈ₘ domM a₂ →
        (a₁ ⬝ₘ γ) ⊆ₘ (a₂ ⬝ₘ γ) ∨ (a₂ ⬝ₘ γ) ⊆ₘ (a₁ ⬝ₘ γ) := fun a₁ a₂ h1 h2 γ hγ1 hγ2 => by
      rcases mem_pairM.mp h1 with rfl | rfl <;> rcases mem_pairM.mp h2 with rfl | rfl
      · exact Or.inl (subM_refl _)
      · rw [hxy_eq γ hγ1 hγ2]; exact Or.inl (subM_refl _)
      · rw [hxy_eq γ hγ2 hγ1]; exact Or.inl (subM_refl _)
      · exact Or.inl (subM_refl _)
    obtain ⟨hzP, hzge⟩ := unionFinConds_mem_iter hQ.1 hδ_s hFsub hFfin hcomp
    have hFpf : pairM x y ⊆ₘ finPartFunsM δ := fun a ha => ((hQ.1.2.2.2.2.2 δ hδ_s a).mp (hFsub a ha)).1
    obtain ⟨_, _, hzmax, _⟩ := unionFinConds_spec hFpf hFfin hcomp
    refine ⟨unionFinConds (pairM x y), hzP, fun γ hγ => ?_, hzge x (mem_pairM.mpr (Or.inl rfl)), hzge y (mem_pairM.mpr (Or.inr rfl))⟩
    obtain ⟨a, ha, hγa, _⟩ := hzmax γ hγ
    rcases mem_pairM.mp ha with rfl | rfl
    · exact hNs0_sub_Np01 γ (hdx γ hγa)
    · exact hNs1_sub_Np01 γ (hdy γ hγa)
  -- Helper: `pleIter (restrictSet a X) b` from `pleIter a b` and `domM b ⊆ X`!
  have hple_res_of_dom : ∀ a b X : M, a ∈ₘ Pδ → pleIter a b → domM b ⊆ₘ X → pleIter (restrictSet a X) b := fun a b X ha hple hdb => by
    have haf := ((hQ.1.2.2.2.2.2 δ hδ_s a).mp ha).1
    refine ⟨fun γ hγ => by rw [domM_restrictSet haf]; exact mem_interM.mpr ⟨hple.1 γ hγ, hdb γ hγ⟩,
      fun γ hγ => by rw [appM_restrictSet haf (hple.1 γ hγ) (hdb γ hγ)]; exact hple.2 γ hγ⟩
  -- Step 3: Define the `Finset (Fin 3 × Fin 3)` of good color pairs for any `p ∈ Pδ` with `domM p ⊆ Ns0`!
  let HasPair : M → Fin 3 × Fin 3 → Prop := fun p ij =>
    ∃ p₁ p₂ q₁ q₂ : M,
      p₁ ∈ₘ Pδ ∧ p₂ ∈ₘ Pδ ∧ domM p₁ ⊆ₘ Ns0 ∧ domM p₂ ⊆ₘ Ns0 ∧
      pleIter p₁ p ∧ pleIter p₂ p ∧
      q₁ ∈ₘ Pδ ∧ q₂ ∈ₘ Pδ ∧ domM q₁ ⊆ₘ Np01 ∧ domM q₂ ⊆ₘ Np01 ∧
      opairM (opairM (θ ⬝ₘ emptyM M) (θ ⬝ₘ natToM M 1)) (opairM (natToM M ij.1.val) q₁) ∈ₘ Dδ ∧
      opairM (opairM (θ ⬝ₘ emptyM M) (θ ⬝ₘ natToM M 1)) (opairM (natToM M ij.2.val) q₂) ∈ₘ Dδ ∧
      restrictSet q₁ Ns0 = p₁ ∧ restrictSet q₁ Ns1 = pushCond h01 p₂ ∧
      restrictSet q₂ Ns0 = p₂ ∧ restrictSet q₂ Ns1 = pushCond h01 p₁
  let GoodPairs : M → Finset (Fin 3 × Fin 3) := fun p =>
    open Classical in Finset.univ.filter (HasPair p)
  have hGood_nonempty : ∀ p : M, p ∈ₘ Pδ → domM p ⊆ₘ Ns0 → (GoodPairs p).Nonempty := by
    intro p hp hdp
    have hpf := ((hQ.1.2.2.2.2.2 δ hδ_s p).mp hp).1
    -- First extension: join `p` (in `Ns0`) and `pushCond h01 p` (in `Ns1`), extend inside `Np01` via Clause D!
    have hp_01 : pushCond h01 p ∈ₘ Pδ := hClauseC1 _ _ hs0 hs1 (cardM_sing_eq _ _) p hp hdp
    have hdp_01 : domM (pushCond h01 p) ⊆ₘ Ns1 := domM_pushCond_sub hpf hh01_sp.1.1 hdp
    obtain ⟨u₁₂, hu₁₂P, hu₁₂dom, hu₁₂_p, hu₁₂_p01⟩ := hjoin01 p (pushCond h01 p) hp hp_01 hdp hdp_01 (hres_push01_N0 p hp hdp).symm
    have hθ0_in : (θ ⬝ₘ emptyM M) ∈ₘ Np01 := hNs0_sub_Np01 _ (hθ_sing _ h0ω₁).1
    have hθ1_in : (θ ⬝ₘ natToM M 1) ∈ₘ Np01 := (hθ_pair _ _ h0ω₁ h1ω₁ h0lt1).1
    obtain ⟨q₁star, k₁, hq₁sP, hq₁sdom, hq₁sple, hk₁3, hq₁sD⟩ := hClauseD _ hp01 _ _ u₁₂ hθ0_in hθ1_in hu₁₂P hu₁₂dom
    have hq₁sf := ((hQ.1.2.2.2.2.2 δ hδ_s q₁star).mp hq₁sP).1
    set v₁ := restrictSet q₁star Ns0
    set v₂_raw := restrictSet q₁star Ns1
    have hv₁P : v₁ ∈ₘ Pδ := hClauseB _ hs0 q₁star hq₁sP
    have hv₂rP : v₂_raw ∈ₘ Pδ := hClauseB _ hs1 q₁star hq₁sP
    have hdv₁ : domM v₁ ⊆ₘ Ns0 := by rw [domM_restrictSet hq₁sf]; exact fun z hz => (mem_interM.mp hz).2
    have hdv₂r : domM v₂_raw ⊆ₘ Ns1 := by rw [domM_restrictSet hq₁sf]; exact fun z hz => (mem_interM.mp hz).2
    set v₂ := pushCond h10 v₂_raw
    have hv₂P : v₂ ∈ₘ Pδ := hClauseC1 _ _ hs1 hs0 (cardM_sing_eq _ _) v₂_raw hv₂rP hdv₂r
    have hv₂rf := ((hQ.1.2.2.2.2.2 δ hδ_s v₂_raw).mp hv₂rP).1
    have hdv₂ : domM v₂ ⊆ₘ Ns0 := domM_pushCond_sub hv₂rf hh10_sp.1.1 hdv₂r
    have hv₁_ge_p : pleIter v₁ p := hple_res_of_dom q₁star p Ns0 hq₁sP (pleIter_trans hq₁sple hu₁₂_p) hdp
    have hv₂r_ge_p01 : pleIter v₂_raw (pushCond h01 p) := hple_res_of_dom q₁star (pushCond h01 p) Ns1 hq₁sP (pleIter_trans hq₁sple hu₁₂_p01) hdp_01
    have hv₂_ge_p : pleIter v₂ p := by
      have h1 := pushCond_pleIter hv₂rf (pushCond_mem_finPartFunsM hpf hh01_sp.1.1 hdp hNs1_sub_δ) hh10_sp.1.1 hdv₂r hNs0_sub_δ hv₂r_ge_p01
      rwa [hpush_10_01 p hp hdp] at h1
    have hv_N0_eq : restrictSet v₁ N0 = restrictSet v₂ N0 := by
      rw [hres_push10_N0 v₂_raw hv₂rP hdv₂r]
      dsimp only [v₁, v₂_raw]; rw [restrictSet_restrictSet, restrictSet_restrictSet]
      congr 1
      apply extM; intro z; rw [mem_interM, mem_interM]
      exact ⟨fun h' => ⟨hN0_sub_Ns1 z h'.2, h'.2⟩, fun h' => ⟨hN0_sub_Ns0 z h'.2, h'.2⟩⟩
    -- Second extension (swapped!): join `v₂` (in `Ns0`) and `pushCond h01 v₁` (in `Ns1`), extend inside `Np01` via Clause D!
    have hv₁_01 : pushCond h01 v₁ ∈ₘ Pδ := hClauseC1 _ _ hs0 hs1 (cardM_sing_eq _ _) v₁ hv₁P hdv₁
    have hv₁f := ((hQ.1.2.2.2.2.2 δ hδ_s v₁).mp hv₁P).1
    have hdv₁_01 : domM (pushCond h01 v₁) ⊆ₘ Ns1 := domM_pushCond_sub hv₁f hh01_sp.1.1 hdv₁
    obtain ⟨w₁₂, hw₁₂P, hw₁₂dom, hw₁₂_v2, hw₁₂_v1⟩ :=
      hjoin01 v₂ (pushCond h01 v₁) hv₂P hv₁_01 hdv₂ hdv₁_01 (hv_N0_eq.symm.trans (hres_push01_N0 v₁ hv₁P hdv₁).symm)
    obtain ⟨q₂, k₂, hq₂P, hq₂dom, hq₂ple, hk₂3, hq₂D⟩ := hClauseD _ hp01 _ _ w₁₂ hθ0_in hθ1_in hw₁₂P hw₁₂dom
    have hq₂f := ((hQ.1.2.2.2.2.2 δ hδ_s q₂).mp hq₂P).1
    set p₂ := restrictSet q₂ Ns0
    set p₁_raw := restrictSet q₂ Ns1
    have hp₂P : p₂ ∈ₘ Pδ := hClauseB _ hs0 q₂ hq₂P
    have hp₁rP : p₁_raw ∈ₘ Pδ := hClauseB _ hs1 q₂ hq₂P
    have hdp₂ : domM p₂ ⊆ₘ Ns0 := by rw [domM_restrictSet hq₂f]; exact fun z hz => (mem_interM.mp hz).2
    have hdp₁r : domM p₁_raw ⊆ₘ Ns1 := by rw [domM_restrictSet hq₂f]; exact fun z hz => (mem_interM.mp hz).2
    set p₁ := pushCond h10 p₁_raw
    have hp₁P : p₁ ∈ₘ Pδ := hClauseC1 _ _ hs1 hs0 (cardM_sing_eq _ _) p₁_raw hp₁rP hdp₁r
    have hp₁rf := ((hQ.1.2.2.2.2.2 δ hδ_s p₁_raw).mp hp₁rP).1
    have hdp₁ : domM p₁ ⊆ₘ Ns0 := domM_pushCond_sub hp₁rf hh10_sp.1.1 hdp₁r
    have hp₂_ge_v2 : pleIter p₂ v₂ := hple_res_of_dom q₂ v₂ Ns0 hq₂P (pleIter_trans hq₂ple hw₁₂_v2) hdv₂
    have hp₁r_ge_v101 : pleIter p₁_raw (pushCond h01 v₁) := hple_res_of_dom q₂ (pushCond h01 v₁) Ns1 hq₂P (pleIter_trans hq₂ple hw₁₂_v1) hdv₁_01
    have hp₁_ge_v1 : pleIter p₁ v₁ := by
      have h1 := pushCond_pleIter hp₁rf (pushCond_mem_finPartFunsM hv₁f hh01_sp.1.1 hdv₁ hNs1_sub_δ) hh10_sp.1.1 hdp₁r hNs0_sub_δ hp₁r_ge_v101
      rwa [hpush_10_01 v₁ hv₁P hdv₁] at h1
    have hp₁_01_eq : pushCond h01 p₁ = p₁_raw := hpush_01_10 p₁_raw hp₁rP hdp₁r
    -- Amalgamate `F := {q₁star, p₁, pushCond h01 p₂}` via `unionFinConds_mem_iter` to get `q₁` with EXACT restrictions!
    set p₂_01 := pushCond h01 p₂
    have hp₂01P : p₂_01 ∈ₘ Pδ := hClauseC1 _ _ hs0 hs1 (cardM_sing_eq _ _) p₂ hp₂P hdp₂
    have hp₂f := ((hQ.1.2.2.2.2.2 δ hδ_s p₂).mp hp₂P).1
    have hp₁f := ((hQ.1.2.2.2.2.2 δ hδ_s p₁).mp hp₁P).1
    have hp₂01f := ((hQ.1.2.2.2.2.2 δ hδ_s p₂_01).mp hp₂01P).1
    have hdp₂01 : domM p₂_01 ⊆ₘ Ns1 := domM_pushCond_sub hp₂f hh01_sp.1.1 hdp₂
    have hp₂01_ge_v2r : pleIter p₂_01 v₂_raw := by
      have hv₂f := ((hQ.1.2.2.2.2.2 δ hδ_s v₂).mp hv₂P).1
      have h1 := pushCond_pleIter hp₂f hv₂f hh01_sp.1.1 hdp₂ hNs1_sub_δ hp₂_ge_v2
      rwa [hpush_01_10 v₂_raw hv₂rP hdv₂r] at h1
    have hp₁_p₂01_N0 : restrictSet p₁ N0 = restrictSet p₂_01 N0 := by
      rw [hres_push10_N0 p₁_raw hp₁rP hdp₁r, hres_push01_N0 p₂ hp₂P hdp₂]
      dsimp only [p₁_raw, p₂]; rw [restrictSet_restrictSet, restrictSet_restrictSet]
      congr 1
      apply extM; intro z; rw [mem_interM, mem_interM]
      exact ⟨fun h' => ⟨hN0_sub_Ns0 z h'.2, h'.2⟩, fun h' => ⟨hN0_sub_Ns1 z h'.2, h'.2⟩⟩
    have hp₁_p₂01_eq : ∀ γ : M, γ ∈ₘ domM p₁ → γ ∈ₘ domM p₂_01 → (p₁ ⬝ₘ γ) = (p₂_01 ⬝ₘ γ) := fun γ h1 h2 => by
      have hγ0 : γ ∈ₘ N0 := hNs0_inter_Ns1 ▸ mem_interM.mpr ⟨hdp₁ γ h1, hdp₂01 γ h2⟩
      rw [← appM_restrictSet hp₁f h1 hγ0, hp₁_p₂01_N0, appM_restrictSet hp₂01f h2 hγ0]
    let F := insertM q₁star (pairM p₁ p₂_01)
    have hFsub : F ⊆ₘ Pδ := fun a ha => by
      rcases mem_insertM.mp ha with rfl | hp'
      · exact hq₁sP
      · exact (mem_pairM.mp hp').elim (· ▸ hp₁P) (· ▸ hp₂01P)
    have hFfin : IsFiniteM F := by
      have : pairM p₁ p₂_01 = insertM p₁ (singM p₂_01) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
      dsimp only [F]; rw [this]; exact isFiniteM_insert (isFiniteM_insert (isFiniteM_singM _))
    have hFcomp : ∀ a₁ a₂ : M, a₁ ∈ₘ F → a₂ ∈ₘ F → ∀ γ : M, γ ∈ₘ domM a₁ → γ ∈ₘ domM a₂ →
        (a₁ ⬝ₘ γ) ⊆ₘ (a₂ ⬝ₘ γ) ∨ (a₂ ⬝ₘ γ) ⊆ₘ (a₁ ⬝ₘ γ) := fun a₁ a₂ h1 h2 γ hγ1 hγ2 => by
      have hq1_le_p1 : ∀ γ : M, γ ∈ₘ domM q₁star → γ ∈ₘ domM p₁ → (q₁star ⬝ₘ γ) ⊆ₘ (p₁ ⬝ₘ γ) := fun γ ha hb => by
        have hγv1 : γ ∈ₘ domM v₁ := by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨ha, hdp₁ γ hb⟩
        rw [← appM_restrictSet hq₁sf ha (hdp₁ γ hb)]; exact hp₁_ge_v1.2 γ hγv1
      have hq1_le_p201 : ∀ γ : M, γ ∈ₘ domM q₁star → γ ∈ₘ domM p₂_01 → (q₁star ⬝ₘ γ) ⊆ₘ (p₂_01 ⬝ₘ γ) := fun γ ha hb => by
        have hγv2 : γ ∈ₘ domM v₂_raw := by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨ha, hdp₂01 γ hb⟩
        rw [← appM_restrictSet hq₁sf ha (hdp₂01 γ hb)]; exact hp₂01_ge_v2r.2 γ hγv2
      rcases mem_insertM.mp h1 with rfl | hp1' <;> rcases mem_insertM.mp h2 with rfl | hp2'
      · exact Or.inl (subM_refl _)
      · rcases mem_pairM.mp hp2' with rfl | rfl
        · exact Or.inl (hq1_le_p1 γ hγ1 hγ2)
        · exact Or.inl (hq1_le_p201 γ hγ1 hγ2)
      · rcases mem_pairM.mp hp1' with rfl | rfl
        · exact Or.inr (hq1_le_p1 γ hγ2 hγ1)
        · exact Or.inr (hq1_le_p201 γ hγ2 hγ1)
      · rcases mem_pairM.mp hp1' with rfl | rfl <;> rcases mem_pairM.mp hp2' with rfl | rfl
        · exact Or.inl (subM_refl _)
        · rw [hp₁_p₂01_eq γ hγ1 hγ2]; exact Or.inl (subM_refl _)
        · rw [hp₁_p₂01_eq γ hγ2 hγ1]; exact Or.inl (subM_refl _)
        · exact Or.inl (subM_refl _)
    obtain ⟨hq₁P, hq₁ge⟩ := unionFinConds_mem_iter hQ.1 hδ_s hFsub hFfin hFcomp
    have hFpf : F ⊆ₘ finPartFunsM δ := fun a ha => ((hQ.1.2.2.2.2.2 δ hδ_s a).mp (hFsub a ha)).1
    obtain ⟨hq₁f, _, hq₁max, hq₁ub⟩ := unionFinConds_spec hFpf hFfin hFcomp
    set q₁ := unionFinConds F
    have hq₁dom : domM q₁ ⊆ₘ Np01 := fun γ hγ => by
      obtain ⟨a, ha, hγa, _⟩ := hq₁max γ hγ
      rcases mem_insertM.mp ha with rfl | hp'
      · exact hq₁sdom γ hγa
      · rcases mem_pairM.mp hp' with rfl | rfl
        · exact hNs0_sub_Np01 γ (hdp₁ γ hγa)
        · exact hNs1_sub_Np01 γ (hdp₂01 γ hγa)
    have hq₁_res0 : restrictSet q₁ Ns0 = p₁ := by
      apply finPartFunsM_ext (restrictSet_mem_finPartFunsM hq₁f) hp₁f
      · rw [domM_restrictSet hq₁f]; apply extM; intro γ; rw [mem_interM]; constructor
        · rintro ⟨hγq, hγ0⟩
          obtain ⟨a, ha, hγa, _⟩ := hq₁max γ hγq
          rcases mem_insertM.mp ha with rfl | hp'
          · exact hp₁_ge_v1.1 γ (by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨hγa, hγ0⟩)
          · rcases mem_pairM.mp hp' with rfl | rfl
            · exact hγa
            · have hγN0 : γ ∈ₘ N0 := hNs0_inter_Ns1 ▸ mem_interM.mpr ⟨hγ0, hdp₂01 γ hγa⟩
              have h1 : γ ∈ₘ domM (restrictSet p₂_01 N0) := by rw [domM_restrictSet hp₂01f]; exact mem_interM.mpr ⟨hγa, hγN0⟩
              rw [← hp₁_p₂01_N0, domM_restrictSet hp₁f] at h1; exact (mem_interM.mp h1).1
        · intro hγp1; exact ⟨(hq₁ge p₁ (mem_insertM.mpr (Or.inr (mem_pairM.mpr (Or.inl rfl))))).1 γ hγp1, hdp₁ γ hγp1⟩
      · intro γ hγ
        rw [domM_restrictSet hq₁f] at hγ
        have hγp1 : γ ∈ₘ domM p₁ := by
          obtain ⟨a, ha, hγa, _⟩ := hq₁max γ (mem_interM.mp hγ).1
          rcases mem_insertM.mp ha with rfl | hp'
          · exact hp₁_ge_v1.1 γ (by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨hγa, (mem_interM.mp hγ).2⟩)
          · rcases mem_pairM.mp hp' with rfl | rfl
            · exact hγa
            · have hγN0 : γ ∈ₘ N0 := hNs0_inter_Ns1 ▸ mem_interM.mpr ⟨(mem_interM.mp hγ).2, hdp₂01 γ hγa⟩
              have h1 : γ ∈ₘ domM (restrictSet p₂_01 N0) := by rw [domM_restrictSet hp₂01f]; exact mem_interM.mpr ⟨hγa, hγN0⟩
              rw [← hp₁_p₂01_N0, domM_restrictSet hp₁f] at h1; exact (mem_interM.mp h1).1
        rw [appM_restrictSet hq₁f (mem_interM.mp hγ).1 (mem_interM.mp hγ).2]
        apply extM; intro z; constructor
        · intro hz
          obtain ⟨a, ha, hγa, haeq⟩ := hq₁max γ (mem_interM.mp hγ).1
          rw [haeq] at hz
          rcases mem_insertM.mp ha with rfl | hp'
          · have hγv1 : γ ∈ₘ domM v₁ := by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨hγa, (mem_interM.mp hγ).2⟩
            rw [← appM_restrictSet hq₁sf hγa (mem_interM.mp hγ).2] at hz
            exact hp₁_ge_v1.2 γ hγv1 z hz
          · rcases mem_pairM.mp hp' with rfl | rfl
            · exact hz
            · rwa [hp₁_p₂01_eq γ hγp1 hγa]
        · exact (hq₁ub p₁ (mem_insertM.mpr (Or.inr (mem_pairM.mpr (Or.inl rfl))))).2 γ hγp1 z
    have hq₁_res1 : restrictSet q₁ Ns1 = p₂_01 := by
      apply finPartFunsM_ext (restrictSet_mem_finPartFunsM hq₁f) hp₂01f
      · rw [domM_restrictSet hq₁f]; apply extM; intro γ; rw [mem_interM]; constructor
        · rintro ⟨hγq, hγ1⟩
          obtain ⟨a, ha, hγa, _⟩ := hq₁max γ hγq
          rcases mem_insertM.mp ha with rfl | hp'
          · exact hp₂01_ge_v2r.1 γ (by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨hγa, hγ1⟩)
          · rcases mem_pairM.mp hp' with rfl | rfl
            · have hγN0 : γ ∈ₘ N0 := hNs0_inter_Ns1 ▸ mem_interM.mpr ⟨hdp₁ γ hγa, hγ1⟩
              have h1 : γ ∈ₘ domM (restrictSet p₁ N0) := by rw [domM_restrictSet hp₁f]; exact mem_interM.mpr ⟨hγa, hγN0⟩
              rw [hp₁_p₂01_N0, domM_restrictSet hp₂01f] at h1; exact (mem_interM.mp h1).1
            · exact hγa
        · intro hγp2; exact ⟨(hq₁ge p₂_01 (mem_insertM.mpr (Or.inr (mem_pairM.mpr (Or.inr rfl))))).1 γ hγp2, hdp₂01 γ hγp2⟩
      · intro γ hγ
        rw [domM_restrictSet hq₁f] at hγ
        have hγp2 : γ ∈ₘ domM p₂_01 := by
          obtain ⟨a, ha, hγa, _⟩ := hq₁max γ (mem_interM.mp hγ).1
          rcases mem_insertM.mp ha with rfl | hp'
          · exact hp₂01_ge_v2r.1 γ (by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨hγa, (mem_interM.mp hγ).2⟩)
          · rcases mem_pairM.mp hp' with rfl | rfl
            · have hγN0 : γ ∈ₘ N0 := hNs0_inter_Ns1 ▸ mem_interM.mpr ⟨hdp₁ γ hγa, (mem_interM.mp hγ).2⟩
              have h1 : γ ∈ₘ domM (restrictSet p₁ N0) := by rw [domM_restrictSet hp₁f]; exact mem_interM.mpr ⟨hγa, hγN0⟩
              rw [hp₁_p₂01_N0, domM_restrictSet hp₂01f] at h1; exact (mem_interM.mp h1).1
            · exact hγa
        rw [appM_restrictSet hq₁f (mem_interM.mp hγ).1 (mem_interM.mp hγ).2]
        apply extM; intro z; constructor
        · intro hz
          obtain ⟨a, ha, hγa, haeq⟩ := hq₁max γ (mem_interM.mp hγ).1
          rw [haeq] at hz
          rcases mem_insertM.mp ha with rfl | hp'
          · have hγv2 : γ ∈ₘ domM v₂_raw := by rw [domM_restrictSet hq₁sf]; exact mem_interM.mpr ⟨hγa, (mem_interM.mp hγ).2⟩
            rw [← appM_restrictSet hq₁sf hγa (mem_interM.mp hγ).2] at hz
            exact hp₂01_ge_v2r.2 γ hγv2 z hz
          · rcases mem_pairM.mp hp' with rfl | rfl
            · rwa [← hp₁_p₂01_eq γ hγa hγp2]
            · exact hz
        · exact (hq₁ub p₂_01 (mem_insertM.mpr (Or.inr (mem_pairM.mpr (Or.inr rfl))))).2 γ hγp2 z
    have hq₁D : opairM (opairM (θ ⬝ₘ emptyM M) (θ ⬝ₘ natToM M 1)) (opairM k₁ q₁) ∈ₘ Dδ :=
      hDδ_spec.2.1 _ _ _ _ _ hq₁sD hq₁P (hq₁ge q₁star (mem_insertM.mpr (Or.inl rfl)))
    obtain ⟨i₁, rfl⟩ := mem_threeM_iff_fin3.mp hk₁3
    obtain ⟨i₂, rfl⟩ := mem_threeM_iff_fin3.mp hk₂3
    refine ⟨(i₁, i₂), ?_⟩
    dsimp only [GoodPairs]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, p₁, p₂, q₁, q₂, hp₁P, hp₂P, hdp₁, hdp₂,
      pleIter_trans hp₁_ge_v1 hv₁_ge_p, pleIter_trans hp₂_ge_v2 hv₂_ge_p,
      hq₁P, hq₂P, hq₁dom, hq₂dom, hq₁D, hq₂D, hq₁_res0, hq₁_res1, rfl, hp₁_01_eq.symm⟩
  -- Step 4: Finite descent on `(GoodPairs r).card` below `p₀`!
  have hp₀_δ : p₀ ∈ₘ Pδ := by
    have hpf := ((hQ.1.2.2.2.2.2 κ hκ_s p₀).mp hp₀).1
    have h1 := restrictSet_ord_mem_iter hQ.1 hδ_s hκ_s hδ_sub_κ hp₀
    rwa [restrictSet_eq_self hpf (subM_trans hp₀_dom (hδ_lim.1.1 α₀ hα₀_δ))] at h1
  have hp₀_Ns0 : domM p₀ ⊆ₘ Ns0 := subM_trans hClauseA hN0_sub_Ns0
  have hex_card : ∃ k : ℕ, ∃ r : M, r ∈ₘ Pδ ∧ domM r ⊆ₘ Ns0 ∧ pleIter r p₀ ∧ (GoodPairs r).card = k :=
    ⟨(GoodPairs p₀).card, p₀, hp₀_δ, hp₀_Ns0, pleIter_refl p₀, rfl⟩
  let kmin := Nat.find hex_card
  obtain ⟨r₀, hr₀P, hr₀dom, hr₀_p₀, hr₀_card⟩ := Nat.find_spec hex_card
  obtain ⟨⟨i₁, i₂⟩, hi₁₂⟩ := hGood_nonempty r₀ hr₀P hr₀dom
  set e₁ := natToM M i₁.val
  set e₂ := natToM M i₂.val
  have hGood_all : ∀ p : M, p ∈ₘ Pδ → domM p ⊆ₘ Ns0 → pleIter p r₀ → HasPair p (i₁, i₂) := fun p hp hdp hpr0 => by
    have hsub : GoodPairs p ⊆ GoodPairs r₀ := fun ij hij => by
      dsimp only [GoodPairs] at hij ⊢
      rw [Finset.mem_filter] at hij ⊢
      obtain ⟨p₁, p₂, q₁, q₂, h1, h2, h3, h4, h5, h6, hrest⟩ := hij.2
      exact ⟨Finset.mem_univ _, p₁, p₂, q₁, q₂, h1, h2, h3, h4, pleIter_trans h5 hpr0, pleIter_trans h6 hpr0, hrest⟩
    have hle : kmin ≤ (GoodPairs p).card := Nat.find_min' hex_card ⟨p, hp, hdp, pleIter_trans hpr0 hr₀_p₀, rfl⟩
    have heq : GoodPairs p = GoodPairs r₀ := Finset.eq_of_subset_of_card_le hsub (hr₀_card ▸ hle)
    have hmem : (i₁, i₂) ∈ GoodPairs p := heq.symm ▸ hi₁₂
    dsimp only [GoodPairs] at hmem
    exact (Finset.mem_filter.mp hmem).2
  -- Step 5: Build `r : ω₁ → Pδ` by `r_ξ := pushCond h_{{0}, {ξ}} r₀`!
  let rFn : M → M := fun ξ => pushCond (hClean ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) r₀
  have hrFn_def : DefFn1 M rFn := by
    have h1 : DefFn1 M (fun ξ => hClean ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) :=
      DefFn1.comp (DefFn1.comp defFn1_singM (DefFn2.fix_left defFn2_opairM (singM (emptyM M))))
        (DefFn2.fix_left defFn2_appM hClean)
    exact DefFn1.comp h1 (DefFn2.fix_right defFn2_pushCond r₀)
  have hrFn_ran : ∀ ξ : M, ξ ∈ₘ ω₁ → rFn ξ ∈ₘ Pδ := fun ξ hξ => by
    dsimp only [rFn]
    rw [hhClean_app _ _ hs0 (singM_mem_subLe2M hξ) (cardM_sing_eq _ _)]
    exact hClauseC1 _ _ hs0 (singM_mem_subLe2M hξ) (cardM_sing_eq _ _) r₀ hr₀P hr₀dom
  let r := mkFuncM ω₁ hrFn_def
  have hr_fn : IsFuncM r ω₁ Pδ := isFuncM_mkFuncM hrFn_def hrFn_ran
  have hr_app : ∀ ξ : M, ξ ∈ₘ ω₁ → (r ⬝ₘ ξ) = pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) r₀ := fun ξ hξ => by
    rw [appM_mkFuncM hrFn_def hrFn_ran hξ]; dsimp only [rFn]
    rw [hhClean_app _ _ hs0 (singM_mem_subLe2M hξ) (cardM_sing_eq _ _)]
  have hr0f := ((hQ.1.2.2.2.2.2 δ hδ_s r₀).mp hr₀P).1
  have hr_0_eq : (r ⬝ₘ emptyM M) = r₀ := by
    rw [hr_app _ h0ω₁]
    exact pushCond_id hr0f hr₀dom fun a ha => hh_id _ hs0 a ha
  have hr_dom : ∀ ξ : M, ξ ∈ₘ ω₁ → domM (r ⬝ₘ ξ) ⊆ₘ (N ⬝ₘ singM ξ) := fun ξ hξ => by
    rw [hr_app ξ hξ]
    exact domM_pushCond_sub hr0f (hh_bij _ _ hs0 (singM_mem_subLe2M hξ) (cardM_sing_eq _ _)).1.1 hr₀dom
  have hr_push : ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ →
      pushCond (hClean ⬝ₘ opairM (singM ξ) (singM ζ)) (r ⬝ₘ ξ) = (r ⬝ₘ ζ) := fun ξ ζ hξ hζ => by
    rw [hhClean_app _ _ (singM_mem_subLe2M hξ) (singM_mem_subLe2M hζ) (cardM_sing_eq _ _),
        hr_app ξ hξ, hr_app ζ hζ]
    exact pushCond_comp hr0f hr₀dom fun a ha =>
      hh_comp _ _ _ hs0 (singM_mem_subLe2M hξ) (singM_mem_subLe2M hζ) (cardM_sing_eq _ _) (cardM_sing_eq _ _) a ha
  have hr_ge_p0 : ∀ ξ : M, ξ ∈ₘ ω₁ → pleIter (r ⬝ₘ ξ) p₀ := fun ξ hξ => by
    rw [hr_app ξ hξ]
    have h1 := hh_bij _ _ hs0 (singM_mem_subLe2M hξ) (cardM_sing_eq _ _)
    have hp0f := ((hQ.1.2.2.2.2.2 δ hδ_s p₀).mp hp₀_δ).1
    have hle := pushCond_pleIter hr0f hp0f h1.1.1 hr₀dom (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M hξ))) hr₀_p₀
    have hfix : pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) p₀ = p₀ :=
      pushCond_id hp0f hClauseA fun a ha => h1.2.2 a ha
    rwa [hfix] at hle
  -- Step 6: Transport `(q₁, q₂)` from `(0, 1)` to any `ξ < ζ < ω₁`!
  have hamalg : ∀ p : M, p ∈ₘ Pδ → domM p ⊆ₘ Ns0 → pleIter p (r ⬝ₘ emptyM M) →
      ∃ p₁ p₂ : M, p₁ ∈ₘ Pδ ∧ p₂ ∈ₘ Pδ ∧ domM p₁ ⊆ₘ Ns0 ∧ domM p₂ ⊆ₘ Ns0 ∧
        pleIter p₁ p ∧ pleIter p₂ p ∧
        ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
          ∃ q₁ q₂ : M, q₁ ∈ₘ Pδ ∧ q₂ ∈ₘ Pδ ∧
            domM q₁ ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧ domM q₂ ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧
            opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₁ q₁) ∈ₘ Dδ ∧
            opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₂ q₂) ∈ₘ Dδ ∧
            restrictSet q₁ (N ⬝ₘ singM ξ) = pushCond (hClean ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) p₁ ∧
            restrictSet q₁ (N ⬝ₘ singM ζ) = pushCond (hClean ⬝ₘ opairM (singM (emptyM M)) (singM ζ)) p₂ ∧
            restrictSet q₂ (N ⬝ₘ singM ξ) = pushCond (hClean ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) p₂ ∧
            restrictSet q₂ (N ⬝ₘ singM ζ) = pushCond (hClean ⬝ₘ opairM (singM (emptyM M)) (singM ζ)) p₁ := by
    intro p hp hdp hpr
    rw [hr_0_eq] at hpr
    obtain ⟨p₁, p₂, q₁, q₂, hp₁P, hp₂P, hdp₁, hdp₂, hp₁p, hp₂p, hq₁P, hq₂P, hq₁dom, hq₂dom,
      hq₁D, hq₂D, hq₁r0, hq₁r1, hq₂r0, hq₂r1⟩ := hGood_all p hp hdp hpr
    refine ⟨p₁, p₂, hp₁P, hp₂P, hdp₁, hdp₂, hp₁p, hp₂p, fun ξ ζ hξ hζ hlt => ?_⟩
    have hξneζ : ξ ≠ ζ := fun h' => mem_irreflM ξ (h' ▸ hlt)
    have hcard_p : cardM (pairM (emptyM M) (natToM M 1)) = cardM (pairM ξ ζ) := cardM_pair_eq h0ne1 hξneζ
    have hpξζ : pairM ξ ζ ∈ₘ subLe2M ω₁ := pairM_mem_subLe2M hξ hζ
    have hsξ : singM ξ ∈ₘ subLe2M ω₁ := singM_mem_subLe2M hξ
    have hsζ : singM ζ ∈ₘ subLe2M ω₁ := singM_mem_subLe2M hζ
    set f := h ⬝ₘ opairM (pairM (emptyM M) (natToM M 1)) (pairM ξ ζ)
    have hf_sp := hh_bij _ _ hp01 hpξζ hcard_p
    have hps := hh_pair_sing _ _ ξ ζ h0ω₁ h1ω₁ hξ hζ h0lt1 hlt
    have hfθ0 : (f ⬝ₘ (θ ⬝ₘ emptyM M)) = (θ ⬝ₘ ξ) :=
      (hps.1 _ (hθ_sing _ h0ω₁).1).trans (hh_θ _ ξ h0ω₁ hξ)
    have hfθ1 : (f ⬝ₘ (θ ⬝ₘ natToM M 1)) = (θ ⬝ₘ ζ) :=
      (hps.2 _ (hθ_sing _ h1ω₁).1).trans (hh_θ _ ζ h1ω₁ hζ)
    have hq₁f := ((hQ.1.2.2.2.2.2 δ hδ_s q₁).mp hq₁P).1
    have hq₂f := ((hQ.1.2.2.2.2.2 δ hδ_s q₂).mp hq₂P).1
    have hp₁f := ((hQ.1.2.2.2.2.2 δ hδ_s p₁).mp hp₁P).1
    have hp₂f := ((hQ.1.2.2.2.2.2 δ hδ_s p₂).mp hp₂P).1
    -- Helper: `a ∈ Ns0 ↔ f ⬝ₘ a ∈ N_{ {ξ} }` and `a ∈ Ns1 ↔ f ⬝ₘ a ∈ N_{ {ζ} }` for `a ∈ Np01`!
    have hmap0 : ∀ a : M, a ∈ₘ Np01 → (a ∈ₘ Ns0 ↔ (f ⬝ₘ a) ∈ₘ (N ⬝ₘ singM ξ)) := fun a ha => by
      have h0ξ := hh_bij _ _ hs0 hsξ (cardM_sing_eq _ _)
      constructor
      · intro ha0; rw [hps.1 a ha0]; exact appM_mem h0ξ.1.1.1 ha0
      · intro hfa
        obtain ⟨b, hb0, hfb⟩ := h0ξ.1.2 (f ⬝ₘ a) hfa
        have heq : (f ⬝ₘ b) = (f ⬝ₘ a) := (hps.1 b hb0).trans hfb
        exact hf_sp.1.1.2 b (hNs0_sub_Np01 b hb0) a ha heq ▸ hb0
    have hmap1 : ∀ a : M, a ∈ₘ Np01 → (a ∈ₘ Ns1 ↔ (f ⬝ₘ a) ∈ₘ (N ⬝ₘ singM ζ)) := fun a ha => by
      have h1ζ := hh_bij _ _ hs1 hsζ (cardM_sing_eq _ _)
      constructor
      · intro ha1; rw [hps.2 a ha1]; exact appM_mem h1ζ.1.1.1 ha1
      · intro hfa
        obtain ⟨b, hb1, hfb⟩ := h1ζ.1.2 (f ⬝ₘ a) hfa
        have heq : (f ⬝ₘ b) = (f ⬝ₘ a) := (hps.2 b hb1).trans hfb
        exact hf_sp.1.1.2 b (hNs1_sub_Np01 b hb1) a ha heq ▸ hb1
    have hpush_f_p : ∀ x : M, x ∈ₘ Pδ → domM x ⊆ₘ Ns0 →
        pushCond f x = pushCond (hClean ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) x := fun x hx hdx => by
      rw [hhClean_app _ _ hs0 hsξ (cardM_sing_eq _ _)]
      exact pushCond_congr ((hQ.1.2.2.2.2.2 δ hδ_s x).mp hx).1 fun a ha => hps.1 a (hdx a ha)
    have hpush_f_p01 : ∀ x : M, x ∈ₘ Pδ → domM x ⊆ₘ Ns0 →
        pushCond f (pushCond h01 x) = pushCond (hClean ⬝ₘ opairM (singM (emptyM M)) (singM ζ)) x := fun x hx hdx => by
      rw [hhClean_app _ _ hs0 hsζ (cardM_sing_eq _ _)]
      have hxf := ((hQ.1.2.2.2.2.2 δ hδ_s x).mp hx).1
      have hx01f := pushCond_mem_finPartFunsM hxf hh01_sp.1.1 hdx hNs1_sub_δ
      have hdx01 := domM_pushCond_sub hxf hh01_sp.1.1 hdx
      rw [pushCond_congr hx01f fun a ha => hps.2 a (hdx01 a ha)]
      exact pushCond_comp hxf hdx fun a ha =>
        hh_comp _ _ _ hs0 hs1 hsζ (cardM_sing_eq _ _) (cardM_sing_eq _ _) a ha
    have hθ0_Np : (θ ⬝ₘ emptyM M) ∈ₘ Np01 := hNs0_sub_Np01 _ (hθ_sing _ h0ω₁).1
    have hθ1_Np : (θ ⬝ₘ natToM M 1) ∈ₘ Np01 := (hθ_pair _ _ h0ω₁ h1ω₁ h0lt1).1
    refine ⟨pushCond f q₁, pushCond f q₂,
      hClauseC1 _ _ hp01 hpξζ hcard_p q₁ hq₁P hq₁dom,
      hClauseC1 _ _ hp01 hpξζ hcard_p q₂ hq₂P hq₂dom,
      domM_pushCond_sub hq₁f hf_sp.1.1 hq₁dom,
      domM_pushCond_sub hq₂f hf_sp.1.1 hq₂dom, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := (hClauseC2 _ _ hp01 hpξζ hcard_p _ _ e₁ q₁ hθ0_Np hθ1_Np (fin3_mem_threeM i₁) hq₁P hq₁dom).mp hq₁D
      rwa [hfθ0, hfθ1] at h1
    · have h2 := (hClauseC2 _ _ hp01 hpξζ hcard_p _ _ e₂ q₂ hθ0_Np hθ1_Np (fin3_mem_threeM i₂) hq₂P hq₂dom).mp hq₂D
      rwa [hfθ0, hfθ1] at h2
    · rw [← pushCond_restrictSet hq₁f hf_sp.1.1 hq₁dom hmap0, hq₁r0]; exact hpush_f_p p₁ hp₁P hdp₁
    · rw [← pushCond_restrictSet hq₁f hf_sp.1.1 hq₁dom hmap1, hq₁r1]; exact hpush_f_p01 p₂ hp₂P hdp₂
    · rw [← pushCond_restrictSet hq₂f hf_sp.1.1 hq₂dom hmap0, hq₂r0]; exact hpush_f_p p₂ hp₂P hdp₂
    · rw [← pushCond_restrictSet hq₂f hf_sp.1.1 hq₂dom hmap1, hq₂r1]; exact hpush_f_p01 p₁ hp₁P hdp₁
  -- Step 7: Package `data := packSBData Dδ e₁ e₂ θ N hClean r` and verify all fields!
  set data := packSBData Dδ e₁ e₂ θ N hClean r
  refine ⟨δ, data, hδC, hα₀_δ, hδ_lim, by simp [data, Dδ, Pδ], ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hδ_lim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [data] using hDδ_spec
    · simpa [data] using fin3_mem_threeM i₁
    · simpa [data] using fin3_mem_threeM i₂
    · simpa [data] using hθ_fn
    · simpa [data] using hθ_inc
    · simpa [data] using hθ_cof
    · simpa [data] using hN_fn
    · intro s hs; simpa [data] using (hN_props s hs).2.2
    · simpa [data] using hN_inter
    · intro s t hs ht hcard; dsimp only; rw [sbH_pack, sbN_pack, hhClean_app s t hs ht hcard]
      exact hh_bij s t hs ht hcard
    · intro s hs x hx; rw [sbH_pack, hhClean_app s s hs hs rfl]; exact hh_id s hs x (by simpa [data] using hx)
    · intro s t u hs ht hu hst htu x hx
      rw [sbH_pack, hhClean_app s t hs ht hst, hhClean_app t u ht hu htu, hhClean_app s u hs hu (hst.trans htu)]
      exact hh_comp s t u hs ht hu hst htu x (by simpa [data] using hx)
    · intro ξ₁ ζ₁ ξ₂ ζ₂ hξ₁ hζ₁ hξ₂ hζ₂ h1 h2
      have hne1 : ξ₁ ≠ ζ₁ := fun h' => mem_irreflM ξ₁ (h' ▸ h1)
      have hne2 : ξ₂ ≠ ζ₂ := fun h' => mem_irreflM ξ₂ (h' ▸ h2)
      rw [sbH_pack, sbN_pack,
          hhClean_app _ _ (pairM_mem_subLe2M hξ₁ hζ₁) (pairM_mem_subLe2M hξ₂ hζ₂) (cardM_pair_eq hne1 hne2),
          hhClean_app _ _ (singM_mem_subLe2M hξ₁) (singM_mem_subLe2M hξ₂) (cardM_sing_eq _ _),
          hhClean_app _ _ (singM_mem_subLe2M hζ₁) (singM_mem_subLe2M hζ₂) (cardM_sing_eq _ _)]
      exact hh_pair_sing ξ₁ ζ₁ ξ₂ ζ₂ hξ₁ hζ₁ hξ₂ hζ₂ h1 h2
    · simpa [data] using hθ_sing
    · simpa [data] using hθ_pair
    · intro ξ ζ hξ hζ; rw [sbH_pack, sbTheta_pack, hhClean_app _ _ (singM_mem_subLe2M hξ) (singM_mem_subLe2M hζ) (cardM_sing_eq _ _)]
      exact hh_θ ξ ζ hξ hζ
    · simpa [data] using hClauseB
    · intro s t hs ht hcard p hp hdp
      rw [sbH_pack, hhClean_app s t hs ht hcard]
      exact hClauseC1 s t hs ht hcard p hp (by simpa [data] using hdp)
    · intro s t hs ht hcard γ₁ γ₂ k p h1 h2 hk3 hp hdp
      rw [sbH_pack, sbD_pack, hhClean_app s t hs ht hcard]
      exact hClauseC2 s t hs ht hcard γ₁ γ₂ k p (by simpa [data] using h1) (by simpa [data] using h2) hk3 hp (by simpa [data] using hdp)
    · simpa [data] using hr_fn
    · simpa [data] using hr_dom
    · simpa [data] using hr_push
    · simpa [data] using hamalg
  · rw [sbH_pack]; exact hhClean_fn.1
  · simp [data]
  · intro u hu; rw [sbN_pack]; exact cardLeM_of_cardEqM (hN_props u hu).2.1
  · simpa [data] using hr_ge_p0

end Shelah88

end Erdos474
