/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.CombinatoricsM

/-!
# `[Sh88]` Fact 2.5: Every Shelah Iteration Satisfies the Countable Chain Condition

Proves `shelahIter_ccc`: for every `IsShelahIterM α Q` and every `j ∈ succOrdM α`, the forcing
poset `mkIterPoset hQ hj` satisfies the `ω₁`-chain condition (`IsKappaCCM (mkIterPoset hQ hj) ω₁`).

The proof proceeds by transfinite induction on `j ≤ α`:
- `j = 0`: `P_0 = {∅}` is trivially ccc.
- `j = β + 1`, `e^β = 0` (`ccc_step_cohen`): countable pigeonhole on `cohenCondsM` (`2^{<ω}`).
- `j` limit (`ccc_step_limit`): Shanin finite `Δ`-system on `domM (p_ξ) ∈ finSubM j` + tail amalgamation.
- `j = β + 1`, `e^β = 1` (`ccc_step_sb`, `[Sh88]` Fact 2.5): double `Δ`-system on `w_ξ` and
  `domM p'_ξ \ M(w_ξ)`, multi-block pullback via `pushM` and IH `P_{β₁}`-ccc, followed by
  `F_0 ∪ F_1 ∪ F_2 ∪ F_3` amalgamation (`Fact 2.2A`) and `extend_top_sb`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. General `ω₁`-cc Criterion and Cardinality Helpers -/

/-- A forcing poset `ℙ` satisfies `ω₁`-cc iff every function `f : S → ℙ.P` on an unbounded
`S ⊆ ω₁` has two distinct indices with compatible values. -/
lemma ccc_of_unb_compat (ℙ : ForcingPoset M)
    (h : ∀ f : M, IsFuncM f (succCardM (omegaM M)) ℙ.P →
      ∃ ξ₁ ξ₂ : M, ξ₁ ∈ₘ succCardM (omegaM M) ∧ ξ₂ ∈ₘ succCardM (omegaM M) ∧
        ξ₁ ≠ ξ₂ ∧ compat ℙ (f ⬝ₘ ξ₁) (f ⬝ₘ ξ₂)) :
    IsKappaCCM ℙ (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  refine ⟨⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩, fun A hA => ?_⟩
  by_contra hnot_lt
  -- `¬ CardLtM A ω₁` implies `ω₁ ⊆ₘ cardM A`, hence an injection `f : ω₁ ↪ A ⊆ ℙ.P`!
  have hle : CardLeM ω₁ A := by
    have hnot_in : ¬ (cardM A ∈ₘ ω₁) := fun hm => hnot_lt (cardM_lt_iff.mp (by rwa [cardM_eq_self hω₁_spec.1]))
    have hsub : ω₁ ⊆ₘ cardM A := by
      rcases ord_trichotomy hω₁_spec.1.1 (cardM_isCardinal A).1 with hlt | heq | hgt
      · exact (cardM_isCardinal A).1.1 ω₁ hlt
      · show succCardM (omegaM M) ⊆ₘ cardM A; rw [heq]; exact subM_refl _
      · exact (hnot_in hgt).elim
    exact cardM_le_iff.mp (by rw [cardM_eq_self hω₁_spec.1]; exact hsub)
  obtain ⟨f, hf_fn, hf_inj⟩ := hle
  have hf_P : IsFuncM f ω₁ ℙ.P :=
    ⟨fun r hr => by rcases mem_prodM.mp (hf_fn.1 r hr) with ⟨a, ha, b, hb, rfl⟩; exact opairM_mem_prodM.mpr ⟨ha, hA.1 b hb⟩,
     fun a ha => by obtain ⟨b, hb, hab, hu⟩ := hf_fn.2 a ha; exact ⟨b, hA.1 b hb, hab, hu⟩⟩
  obtain ⟨ξ₁, ξ₂, h1, h2, hne, hcomp⟩ := h f hf_P
  exact hA.2 (f ⬝ₘ ξ₁) (f ⬝ₘ ξ₂) (appM_mem hf_fn h1) (appM_mem hf_fn h2)
    (fun heq => hne (hf_inj ξ₁ h1 ξ₂ h2 heq)) hcomp

/-- Converse: if `ℙ` is `ω₁`-cc and `f : S → ℙ.P` on an unbounded `S ⊆ ω₁`, then two distinct
indices `ξ₁ < ξ₂` in `S` have compatible values in `ℙ`. -/
lemma unb_compat_of_ccc {ℙ : ForcingPoset M}
    (hccc : IsKappaCCM ℙ (succCardM (omegaM M)))
    {S f : M} (hS : IsUnbM (succCardM (omegaM M)) S) (hf : IsFuncM f S ℙ.P) :
    ∃ ξ₁ ξ₂ : M, ξ₁ ∈ₘ S ∧ ξ₂ ∈ₘ S ∧ ξ₁ ∈ₘ ξ₂ ∧ compat ℙ (f ⬝ₘ ξ₁) (f ⬝ₘ ξ₂) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  by_contra h
  push Not at h
  -- First, `f` must be injective on `S` (if `f ⬝ₘ ξ₁ = f ⬝ₘ ξ₂` for `ξ₁ < ξ₂`, they are compatible via `ple_refl`!).
  have hcompat_symm : ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ S → ξ₂ ∈ₘ S → ξ₁ ≠ ξ₂ → ¬ compat ℙ (f ⬝ₘ ξ₁) (f ⬝ₘ ξ₂) :=
    fun ξ₁ ξ₂ h1 h2 hne hc => by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ₁ h1)) (isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ₂ h2)) with hlt | heq | hgt
      · exact h ξ₁ ξ₂ h1 h2 hlt hc
      · exact hne heq
      · exact h ξ₂ ξ₁ h2 h1 hgt (compat_symm ℙ hc)
  have hf_inj : IsInjM f S (ranM f) :=
    ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨a, ha, b, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hr⟩⟩,
      fun a ha => by obtain ⟨b, _, hab, hu⟩ := hf.2 a ha; exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, hu⟩⟩,
     fun ξ₁ h1 ξ₂ h2 heq => by
       by_contra hne
       exact hcompat_symm ξ₁ ξ₂ h1 h2 hne ⟨f ⬝ₘ ξ₁, appM_mem hf h1, ple_refl ℙ (appM_mem hf h1),
         heq ▸ ple_refl ℙ (appM_mem hf h1)⟩⟩
  have hA_ac : IsAntichainM ℙ (ranM f) := by
    refine ⟨fun x hx => by rcases mem_ranM.mp hx with ⟨ξ, hξ⟩; exact (opairM_mem_prodM.mp (hf.1 _ hξ)).2,
      fun x y hx hy hne hc => ?_⟩
    rcases mem_ranM.mp hx with ⟨ξ₁, h1⟩
    rcases mem_ranM.mp hy with ⟨ξ₂, h2⟩
    have h1S := (opairM_mem_prodM.mp (hf.1 _ h1)).1
    have h2S := (opairM_mem_prodM.mp (hf.1 _ h2)).1
    have hx_eq := appM_eq_of_mem hf h1
    have hy_eq := appM_eq_of_mem hf h2
    have hξne : ξ₁ ≠ ξ₂ := fun he => hne (hx_eq.symm.trans (he ▸ hy_eq))
    exact hcompat_symm ξ₁ ξ₂ h1S h2S hξne (hx_eq ▸ hy_eq ▸ hc)
  have hlt := hccc.2 (ranM f) hA_ac
  have hle : CardLeM ω₁ (ranM f) :=
    cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (isUnbM_cardEq_omega1 hS))) ⟨f, hf_inj⟩
  exact mem_irreflM _ (cardM_le_iff.mpr hle _ (cardM_lt_iff.mpr hlt))

/-- `cohenCondsM M` (`2^{<ω}`) is countable (`CardLeM (cohenCondsM M) ω`). -/
lemma cohenCondsM_countable : CardLeM (cohenCondsM M) (omegaM M) := by
  set ω := omegaM M
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have h2_le : CardLeM (natToM M 2) ω := cardLeM_of_subM (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 2))
  -- Each `funsM n 2` (`n ∈ ω`) is finite (hence `≤ ω`), and `cohenCondsM = ⋃_{n ∈ ω} funsM n 2`!
  have hQ : Def1 M (fun n => IsFiniteM (funsM n (natToM M 2))) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_funsM (natToM M 2)) def1_isFiniteM
  have hfin_n : ∀ n : M, n ∈ₘ ω → IsFiniteM (funsM n (natToM M 2)) := fun n hn => by
    refine omegaM_ind hQ ?_ (fun k hk ih => ?_) n hn
    · have heq : funsM (emptyM M) (natToM M 2) = singM (emptyM M) := extM fun f => by
        rw [mem_funsM, mem_singM]
        constructor
        · intro hf; exact extM fun r => ⟨fun hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨a, ha, _, _, _⟩; exact (notMem_emptyM a ha).elim, fun hr => (notMem_emptyM r hr).elim⟩
        · rintro rfl; exact ⟨fun r hr => (notMem_emptyM r hr).elim, fun a ha => (notMem_emptyM a ha).elim⟩
      rw [heq]; exact isFiniteM_singM _
    · -- Injection `funsM (succOrdM k) 2 ↪ funsM k 2 × 2` via `f ↦ (restrictM f k, f ⬝ₘ k)`!
      have hpair_def : DefFn1 M (fun f => opairM (restrictM f k) (f ⬝ₘ k)) := by
        have h4 : Definable M (fun xs : Fin 4 → M => restrictM (xs 0) k = xs 2 ∧ (xs 0 ⬝ₘ k) = xs 3 ∧ opairM (xs 2) (xs 3) = xs 1) :=
          ((DefFn2.fix_right defFn2_restrictM k).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            (((DefFn2.fix_right defFn2_appM k).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
        exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : restrictM (xs 0) k = a := h1; have h2' : (xs 0 ⬝ₘ k) = b := h2; dsimp only; rw [h1', h2']; exact h3,
           fun h => ⟨restrictM (xs 0) k, xs 0 ⬝ₘ k, rfl, rfl, h⟩⟩
      have hran : ∀ f : M, f ∈ₘ funsM (succOrdM k) (natToM M 2) →
          opairM (restrictM f k) (f ⬝ₘ k) ∈ₘ prodM (funsM k (natToM M 2)) (natToM M 2) := fun f hf =>
        opairM_mem_prodM.mpr ⟨mem_funsM.mpr (isFuncM_restrict (mem_funsM.mp hf) (fun z hz => mem_succOrdM.mpr (Or.inr hz))),
          appM_mem (mem_funsM.mp hf) (mem_succOrdM.mpr (Or.inl rfl))⟩
      have hinj : CardLeM (funsM (succOrdM k) (natToM M 2)) (prodM (funsM k (natToM M 2)) (natToM M 2)) :=
        ⟨mkFuncM _ hpair_def, isFuncM_mkFuncM hpair_def hran, fun f₁ h1 f₂ h2 heq => by
          rw [appM_mkFuncM hpair_def hran h1, appM_mkFuncM hpair_def hran h2] at heq
          rcases opairM_inj heq with ⟨hrest, hval⟩
          apply func_extM (mem_funsM.mp h1) (mem_funsM.mp h2)
          intro i hi
          rcases mem_succOrdM.mp hi with rfl | hik
          · exact hval
          · rw [← appM_restrict (mem_funsM.mp h1) (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hik,
                ← appM_restrict (mem_funsM.mp h2) (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hik, hrest]⟩
      have h2_fin : IsFiniteM (natToM M 2) :=
        isFiniteM_iff_cardM_mem_omegaM.mpr (by rw [cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 2))]; exact natToM_mem_omegaM 2)
      exact isFiniteM_of_cardLeM hinj (isFiniteM_prod ih h2_fin)
  have himg_ran : ∀ n : M, n ∈ₘ ω → funsM n (natToM M 2) ∈ₘ imageM ω (DefFn2.fix_right defFn2_funsM (natToM M 2)) :=
    fun n hn => (mem_imageM _).mpr ⟨n, hn, rfl⟩
  have himg_le : CardLeM (imageM ω (DefFn2.fix_right defFn2_funsM (natToM M 2))) ω :=
    cardLeM_of_surj (isFuncM_mkFuncM (DefFn2.fix_right defFn2_funsM (natToM M 2)) himg_ran) fun A hA => by
      rcases (mem_imageM _).mp hA with ⟨n, hn, rfl⟩
      exact ⟨n, hn, appM_mkFuncM (DefFn2.fix_right defFn2_funsM (natToM M 2)) himg_ran hn⟩
  exact cardLeM_sUnion hω_inf himg_le fun A hA => by
    rcases (mem_imageM _).mp hA with ⟨n, hn, rfl⟩
    exact cardM_le_iff.mp (by rw [cardM_eq_self hω_inf.1]; exact omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp (hfin_n n hn)))

/-- Every finite set `F` has a countable powerset (`CardLeM (powersetM F) ω`). -/
lemma powersetM_countable_of_finite {F : M} (hF : IsFiniteM F) :
    CardLeM (powersetM F) (omegaM M) := by
  set ω := omegaM M
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  -- Map `A ∈ 𝒫(F)` injectively into `funsM (cardM F) 2` via `e : cardM F ≃ F`!
  obtain ⟨e, he⟩ := cardM_cardEq F
  have hcω : cardM F ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp hF
  have hQ : Def1 M (fun n => IsFiniteM (powersetM n)) := Def1.comp_fn defFn1_powersetM def1_isFiniteM
  have hfin_pow : IsFiniteM (powersetM (cardM F)) := by
    refine omegaM_ind hQ ?_ (fun k _ ih => ?_) (cardM F) hcω
    · have heq : powersetM (emptyM M) = singM (emptyM M) := extM fun z => by
        rw [mem_powersetM, mem_singM]
        exact ⟨fun h => extM fun w => ⟨fun hw => h w hw, fun hw => (notMem_emptyM w hw).elim⟩, fun h => h ▸ emptyM_sub _⟩
      rw [heq]; exact isFiniteM_singM _
    · -- `𝒫(succOrdM k) ↪ 𝒫(k) × 2` via `A ↦ (A ∩ k, if k ∈ A then 1 else 0)`!
      let indK : M → M := fun A => open Classical in if k ∈ₘ A then natToM M 1 else emptyM M
      have hindK_def : DefFn1 M indK :=
        (((Def2.of_def1_left (Def1.of_def2_left k Def2.mem)).and (DefFn1.const (natToM M 1))).or
          ((Def2.of_def1_left (Def1.of_def2_left k Def2.mem).not).and (DefFn1.const (emptyM M)))).iff_of_equiv fun A y => by
          dsimp only [indK]; by_cases h : k ∈ₘ A <;> simp [h]
      have hpair_def : DefFn1 M (fun A => opairM (A ∩ₘ k) (indK A)) := by
        have h4 : Definable M (fun xs : Fin 4 → M => (xs 0 ∩ₘ k) = xs 2 ∧ indK (xs 0) = xs 3 ∧ opairM (xs 2) (xs 3) = xs 1) :=
          ((DefFn2.fix_right defFn2_interM k).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            ((hindK_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
        exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : (xs 0 ∩ₘ k) = a := h1; have h2' : indK (xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
           fun h => ⟨xs 0 ∩ₘ k, indK (xs 0), rfl, rfl, h⟩⟩
      have h02 : emptyM M ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
      have h12 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
      have h1ne0 : natToM M 1 ≠ emptyM M := fun h => notMem_emptyM (natToM M 0) (by have hm : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h] at hm)
      have hran : ∀ A : M, A ∈ₘ powersetM (succOrdM k) →
          opairM (A ∩ₘ k) (indK A) ∈ₘ prodM (powersetM k) (natToM M 2) := fun A _ =>
        opairM_mem_prodM.mpr ⟨mem_powersetM.mpr fun z hz => (mem_interM.mp hz).2, by dsimp only [indK]; split_ifs <;> assumption⟩
      have hinj : CardLeM (powersetM (succOrdM k)) (prodM (powersetM k) (natToM M 2)) :=
        ⟨mkFuncM _ hpair_def, isFuncM_mkFuncM hpair_def hran, fun A₁ h1 A₂ h2 heq => by
          rw [appM_mkFuncM hpair_def hran h1, appM_mkFuncM hpair_def hran h2] at heq
          rcases opairM_inj heq with ⟨hint, hind⟩
          apply extM; intro z
          have hz1 : z ∈ₘ A₁ → z ∈ₘ succOrdM k := (mem_powersetM.mp h1) z
          have hz2 : z ∈ₘ A₂ → z ∈ₘ succOrdM k := (mem_powersetM.mp h2) z
          by_cases hzk : z = k
          · rw [hzk]
            dsimp only [indK] at hind
            by_cases hk1 : k ∈ₘ A₁ <;> by_cases hk2 : k ∈ₘ A₂ <;> simp [hk1, hk2] at hind ⊢
            · exact (h1ne0 hind).elim
            · exact (h1ne0 hind.symm).elim
          · constructor
            · intro hz
              have hzk' : z ∈ₘ k := (mem_succOrdM.mp (hz1 hz)).resolve_left hzk
              have : z ∈ₘ (A₁ ∩ₘ k) := mem_interM.mpr ⟨hz, hzk'⟩
              rw [hint] at this; exact (mem_interM.mp this).1
            · intro hz
              have hzk' : z ∈ₘ k := (mem_succOrdM.mp (hz2 hz)).resolve_left hzk
              have : z ∈ₘ (A₂ ∩ₘ k) := mem_interM.mpr ⟨hz, hzk'⟩
              rw [← hint] at this; exact (mem_interM.mp this).1⟩
      have h2_fin : IsFiniteM (natToM M 2) :=
        isFiniteM_iff_cardM_mem_omegaM.mpr (by rw [cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 2))]; exact natToM_mem_omegaM 2)
      exact isFiniteM_of_cardLeM hinj (isFiniteM_prod ih h2_fin)
  -- Transport `powersetM F ≃ powersetM (cardM F)` via `A ↦ {i ∈ cardM F | e ⬝ₘ i ∈ A}`!
  let pullDef : DefFn1 M (fun A => sepM (cardM F) (Def1.comp_fn (DefFn2.fix_left defFn2_appM e) (Def1.mem_const A))) := by
    have h3 : Def3 M (fun A y i => i ∈ₘ y ↔ i ∈ₘ cardM F ∧ (e ⬝ₘ i) ∈ₘ A) := by
      have hr : Def3 M (fun A _ i => i ∈ₘ cardM F ∧ (e ⬝ₘ i) ∈ₘ A) := by
        have h4 : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ cardM F ∧ (e ⬝ₘ xs 2) = xs 3 ∧ xs 3 ∈ₘ xs 0) :=
          ((Def1.mem_const (cardM F)).reindex (fun _ : Fin 1 => 2)).and
            (((DefFn2.fix_left defFn2_appM e).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
              (Definable.mem 3 0))
        exact (Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2, h3⟩ => by have h2' : (e ⬝ₘ xs 2) = v := h2; exact ⟨h1, h2' ▸ h3⟩,
           fun ⟨h1, h3⟩ => ⟨e ⬝ₘ xs 2, h1, rfl, h3⟩⟩
      exact (Def3.of_def2_12 Def2.mem.swap).iff hr
    exact (Def2.all_of_def3 h3).iff_of_equiv fun A y =>
      ⟨fun h => extM fun i => (mem_sepM _).trans (h i).symm,
       fun h i => by rw [← h]; exact mem_sepM _⟩
  have hpull_ran : ∀ A : M, A ∈ₘ powersetM F →
      sepM (cardM F) (Def1.comp_fn (DefFn2.fix_left defFn2_appM e) (Def1.mem_const A)) ∈ₘ powersetM (cardM F) :=
    fun _ _ => mem_powersetM.mpr (sepM_sub _)
  have hle_pow : CardLeM (powersetM F) (powersetM (cardM F)) :=
    ⟨mkFuncM _ pullDef, isFuncM_mkFuncM pullDef hpull_ran, fun A₁ h1 A₂ h2 heq => by
      rw [appM_mkFuncM pullDef hpull_ran h1, appM_mkFuncM pullDef hpull_ran h2] at heq
      apply extM; intro z
      constructor
      · intro hz
        obtain ⟨i, hi, rfl⟩ := he.2 z (mem_powersetM.mp h1 z hz)
        have : i ∈ₘ sepM (cardM F) (Def1.comp_fn (DefFn2.fix_left defFn2_appM e) (Def1.mem_const A₁)) :=
          (mem_sepM _).mpr ⟨hi, hz⟩
        rw [heq] at this; exact ((mem_sepM _).mp this).2
      · intro hz
        obtain ⟨i, hi, rfl⟩ := he.2 z (mem_powersetM.mp h2 z hz)
        have : i ∈ₘ sepM (cardM F) (Def1.comp_fn (DefFn2.fix_left defFn2_appM e) (Def1.mem_const A₂)) :=
          (mem_sepM _).mpr ⟨hi, hz⟩
        rw [← heq] at this; exact ((mem_sepM _).mp this).2⟩
  have hfin_F : IsFiniteM (powersetM F) := isFiniteM_of_cardLeM hle_pow hfin_pow
  exact cardM_le_iff.mp (by rw [cardM_eq_self hω_inf.1]; exact omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin_F))

/-! ### 2. Base Case (`j = 0`), Cohen Step (`e^β = 0`), and Limit Step -/

lemma ccc_step_zero {α Q : M} (hQ : IsShelahIterM α Q) (h0 : emptyM M ∈ₘ succOrdM α) :
    IsKappaCCM (mkIterPoset hQ h0) (succCardM (omegaM M)) := by
  apply ccc_of_unb_compat
  intro f hf
  have h0ω₁ : emptyM M ∈ₘ succCardM (omegaM M) :=
    (succCardM_spec (omegaM_isCardinal (M := M))).1.1.1 (omegaM M)
      (succCardM_spec (omegaM_isCardinal (M := M))).2.2.1 _ (natToM_mem_omegaM 0)
  have h1ω₁ : natToM M 1 ∈ₘ succCardM (omegaM M) :=
    (succCardM_spec (omegaM_isCardinal (M := M))).1.1.1 (omegaM M)
      (succCardM_spec (omegaM_isCardinal (M := M))).2.2.1 _ (natToM_mem_omegaM 1)
  have h1ne0 : emptyM M ≠ natToM M 1 := fun h =>
    notMem_emptyM (natToM M 0) (by have hm : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [← h] at hm)
  have huniq : ∀ p : M, p ∈ₘ (iterPseq Q ⬝ₘ emptyM M) → p = emptyM M := fun p hp => by
    have hpf := ((hQ.2.2.2.2.2 (emptyM M) h0 p).mp hp).1
    exact extM fun r => ⟨fun hr => by
      rcases mem_prodM.mp ((mem_finPartFunsM.mp hpf).1 r hr) with ⟨a, ha, _, _, _⟩
      exact (notMem_emptyM a ha).elim, fun hr => (notMem_emptyM r hr).elim⟩
  refine ⟨emptyM M, natToM M 1, h0ω₁, h1ω₁, h1ne0, emptyM M, emptyM_mem_iter hQ h0, ?_, ?_⟩
  · rw [huniq _ (appM_mem hf h0ω₁)]; exact ple_refl _ (emptyM_mem_iter hQ h0)
  · rw [huniq _ (appM_mem hf h1ω₁)]; exact ple_refl _ (emptyM_mem_iter hQ h0)

lemma ccc_step_cohen {α Q β : M} (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α)
    (he0 : (iterEseq Q ⬝ₘ β) = emptyM M)
    (hβ_s : β ∈ₘ succOrdM α) (hsβ : succOrdM β ∈ₘ succOrdM α)
    (ih : IsKappaCCM (mkIterPoset hQ hβ_s) (succCardM (omegaM M))) :
    IsKappaCCM (mkIterPoset hQ hsβ) (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  apply ccc_of_unb_compat
  intro f hf
  -- Classify each `ξ ∈ ω₁` by `valAt β (f ⬝ₘ ξ) ∈ cohenCondsM M` (taking `∅` if `β ∉ dom(f ⬝ₘ ξ)`)!
  let valFn : M → M := fun ξ => open Classical in if β ∈ₘ domM (f ⬝ₘ ξ) then ((f ⬝ₘ ξ) ⬝ₘ β) else emptyM M
  have hval_def : DefFn1 M valFn := by
    have hdom_d : Def1 M (fun ξ => β ∈ₘ domM (f ⬝ₘ ξ)) :=
      Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_appM f) defFn1_domM) (Def1.of_def2_left β Def2.mem)
    have happ_d : DefFn1 M (fun ξ => (f ⬝ₘ ξ) ⬝ₘ β) :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM β)
    exact (((Def2.of_def1_left hdom_d).and happ_d).or
      ((Def2.of_def1_left hdom_d.not).and (DefFn1.const (emptyM M)))).iff_of_equiv fun ξ y => by
      dsimp only [valFn]; by_cases h : β ∈ₘ domM (f ⬝ₘ ξ) <;> simp [h]
  have hval_ran : ∀ ξ : M, ξ ∈ₘ ω₁ → valFn ξ ∈ₘ cohenCondsM M := fun ξ hξ => by
    dsimp only [valFn]; split_ifs with hdom
    · exact (((hQ.2.2.2.2.2 (succOrdM β) hsβ _).mp (appM_mem hf hξ)).2 β hdom).1 he0
    · exact emptyM_mem_cohenCondsM
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_lim : IsLimitOrdM ω₁ :=
    ⟨hω₁_spec.1.1, ⟨emptyM M, hω₁_inf.2 _ (natToM_mem_omegaM 0)⟩,
      fun γ hγ => ⟨succOrdM γ, succOrdM_mem_of_infCardinal hω₁_inf hγ, mem_succOrdM.mpr (Or.inl rfl)⟩⟩
  obtain ⟨s, hs_coh, hS_unb⟩ :=
    pigeonhole_omega1_countable (isUnbM_self hω₁_lim) cohenCondsM_countable (isFuncM_mkFuncM hval_def hval_ran)
  set S := sepM ω₁ (Def1.comp_fn (DefFn2.fix_left defFn2_appM (mkFuncM ω₁ hval_def)) (Def1.eq_const s))
  -- Project `ξ ↦ restrictSet (f ⬝ₘ ξ) β ∈ P_β` on `S` and use IH `ih`!
  have hrest_def : DefFn1 M (fun ξ => restrictSet (f ⬝ₘ ξ) β) := by
    have h3 : Def3 M (fun ξ y r => r ∈ₘ y ↔ r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β) := by
      have hr : Def3 M (fun ξ _ r => r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β) := by
        have h4 : Definable M (fun xs : Fin 4 → M => (f ⬝ₘ xs 0) = xs 3 ∧ xs 2 ∈ₘ xs 3 ∧ fstM (xs 2) ∈ₘ β) :=
          ((DefFn2.fix_left defFn2_appM f).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            ((Definable.mem 2 3).and ((Def1.comp_fn defFn1_fstM (Def1.mem_const β)).reindex (fun _ : Fin 1 => 2)))
        exact (Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2, h3⟩ => by have h1' : (f ⬝ₘ xs 0) = v := h1; exact ⟨h1' ▸ h2, h3⟩,
           fun ⟨h2, h3⟩ => ⟨f ⬝ₘ xs 0, rfl, h2, h3⟩⟩
      exact (Def3.of_def2_12 Def2.mem.swap).iff hr
    exact (Def2.all_of_def3 h3).iff_of_equiv fun ξ y =>
      ⟨fun h => extM fun r => mem_restrictSet.trans (h r).symm,
       fun h r => by rw [← h]; exact mem_restrictSet⟩
  have hrest_ran : ∀ ξ : M, ξ ∈ₘ S → restrictSet (f ⬝ₘ ξ) β ∈ₘ (iterPseq Q ⬝ₘ β) := fun ξ hξ =>
    restrictSet_ord_mem_iter hQ hβ_s hsβ (fun z hz => mem_succOrdM.mpr (Or.inr hz)) (appM_mem hf (hS_unb.1 ξ hξ))
  obtain ⟨ξ₁, ξ₂, h1S, h2S, h12, q, hqP, hq1, hq2⟩ :=
    unb_compat_of_ccc ih hS_unb (isFuncM_mkFuncM hrest_def hrest_ran)
  have h1ω₁ := hS_unb.1 ξ₁ h1S
  have h2ω₁ := hS_unb.1 ξ₂ h2S
  rw [appM_mkFuncM hrest_def hrest_ran h1S] at hq1
  rw [appM_mkFuncM hrest_def hrest_ran h2S] at hq2
  have hq1_le : pleIter q (restrictSet (f ⬝ₘ ξ₁) β) := ((ple_mkIterPoset_iff hQ hβ_s).mp hq1).2.2
  have hq2_le : pleIter q (restrictSet (f ⬝ₘ ξ₂) β) := ((ple_mkIterPoset_iff hQ hβ_s).mp hq2).2.2
  obtain ⟨hu'P, hu'q, hu'β, hβ_dom⟩ := extend_top_cohen hQ hβ he0 hqP hs_coh
  set u' := q ∪ₘ singM (opairM β s)
  have hple_of : ∀ ξ : M, ξ ∈ₘ S → pleIter q (restrictSet (f ⬝ₘ ξ) β) → pleIter u' (f ⬝ₘ ξ) := fun ξ hξS hqξ => by
    have hξω₁ := hS_unb.1 ξ hξS
    have hpf := ((hQ.2.2.2.2.2 (succOrdM β) hsβ _).mp (appM_mem hf hξω₁)).1
    have hveq : valFn ξ = s := by
      have := ((mem_sepM _).mp hξS).2
      rwa [appM_mkFuncM hval_def hval_ran hξω₁] at this
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · rcases mem_succOrdM.mp (domM_sub_of_finPartFunsM hpf γ hγ) with rfl | hγlt
      · exact hβ_dom
      · exact hu'q.1 γ (hqξ.1 γ (by rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hγ, hγlt⟩))
    · rcases mem_succOrdM.mp (domM_sub_of_finPartFunsM hpf γ hγ) with rfl | hγlt
      · rw [hu'β]
        dsimp only [valFn] at hveq; simp only [hγ, ↓reduceIte] at hveq
        rw [hveq]; exact subM_refl s
      · have hγr : γ ∈ₘ domM (restrictSet (f ⬝ₘ ξ) β) := by rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hγ, hγlt⟩
        have h1 := subM_trans (hqξ.2 γ hγr) (hu'q.2 γ (hqξ.1 γ hγr))
        rwa [appM_restrictSet hpf hγ hγlt] at h1
  refine ⟨ξ₁, ξ₂, h1ω₁, h2ω₁, fun he => mem_irreflM ξ₁ (he ▸ h12), u', hu'P,
    (ple_mkIterPoset_iff hQ hsβ).mpr ⟨hu'P, appM_mem hf h1ω₁, hple_of ξ₁ h1S hq1_le⟩,
    (ple_mkIterPoset_iff hQ hsβ).mpr ⟨hu'P, appM_mem hf h2ω₁, hple_of ξ₂ h2S hq2_le⟩⟩

lemma ccc_step_limit {α Q j : M} (hQ : IsShelahIterM α Q)
    (hj : j ∈ₘ succOrdM α) (hj_lim : IsLimitOrdM j)
    (ih : ∀ β : M, β ∈ₘ j → ∀ hβ_s : β ∈ₘ succOrdM α,
      IsKappaCCM (mkIterPoset hQ hβ_s) (succCardM (omegaM M))) :
    IsKappaCCM (mkIterPoset hQ hj) (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hj_sub_α : j ⊆ₘ α := fun z hz => by
    rcases mem_succOrdM.mp hj with rfl | hjα
    · exact hz
    · exact hQ.1.1 j hjα z hz
  apply ccc_of_unb_compat
  intro f hf
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_lim : IsLimitOrdM ω₁ :=
    ⟨hω₁_spec.1.1, ⟨emptyM M, hω₁_inf.2 _ (natToM_mem_omegaM 0)⟩,
      fun γ hγ => ⟨succOrdM γ, succOrdM_mem_of_infCardinal hω₁_inf hγ, mem_succOrdM.mpr (Or.inl rfl)⟩⟩
  -- Apply `delta_system_fin_omega1` to `ξ ↦ domM (f ⬝ₘ ξ) ∈ finSubM j`!
  have hdom_def : DefFn1 M (fun ξ => domM (f ⬝ₘ ξ)) := DefFn1.comp (DefFn2.fix_left defFn2_appM f) defFn1_domM
  have hdom_ran : ∀ ξ : M, ξ ∈ₘ ω₁ → domM (f ⬝ₘ ξ) ∈ₘ finSubM j := fun ξ hξ => by
    have hpf := ((hQ.2.2.2.2.2 j hj _).mp (appM_mem hf hξ)).1
    exact mem_finSubM.mpr ⟨domM_sub_of_finPartFunsM hpf, domM_isFiniteM_of_finPartFunsM hpf⟩
  obtain ⟨S, wstar, hS_unb, _, hw_fin, hds⟩ :=
    delta_system_fin_omega1 (isUnbM_self hω₁_lim) (isFuncM_mkFuncM hdom_def hdom_ran)
  -- Since `wstar` is a finite subset of the limit ordinal `j`, `∃ β ∈ j, wstar ⊆ β`!
  have hex_β : ∃ β : M, β ∈ₘ j ∧ wstar ⊆ₘ β := by
    have hsu_ord : IsOrdinalM (sUnionM wstar) := isOrdinalM_sUnion fun a ha => isOrdinalM_mem hj_lim.1 ((mem_finSubM.mp hw_fin).1 a ha)
    have hsu_sub : sUnionM wstar ⊆ₘ j := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨a, ha, hza⟩
      exact hj_lim.1.1 a ((mem_finSubM.mp hw_fin).1 a ha) z hza
    -- Any finite set of ordinals `< j` (with `j` limit) has a strict upper bound in `j`!
    by_cases h0 : wstar = emptyM M
    · obtain ⟨β, hβj⟩ := hj_lim.2.1
      exact ⟨β, hβj, h0 ▸ emptyM_sub β⟩
    · -- Use `ordCollapseM wstar`: its max element is `< j`, so its successor (and next) is in `j`!
      have hcω : cardM wstar ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hw_fin).2
      have hspec := ordCollapseM_fin_dom hj_lim.1 (mem_finSubM.mp hw_fin).1 (mem_finSubM.mp hw_fin).2
      have hcne0 : cardM wstar ≠ emptyM M := fun he => by
        obtain ⟨a, ha⟩ : ∃ a : M, a ∈ₘ wstar := by
          by_contra hne; apply h0; exact extM fun z => ⟨fun hz => (hne ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩
        obtain ⟨i, hi, _⟩ := hspec.2.1.2 a ha
        exact notMem_emptyM i (he ▸ hi)
      have hpred : ∃ r : M, r ∈ₘ ω ∧ cardM wstar = succOrdM r := by
        have hP : Def1 M (fun k => k ≠ emptyM M → ∃ r : M, r ∈ₘ ω ∧ k = succOrdM r) :=
          (Def1.eq_const (emptyM M)).not.imp (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const ω)).and
            (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
        exact omegaM_ind hP (fun h => (h rfl).elim) (fun r hr _ _ => ⟨r, hr, rfl⟩) (cardM wstar) hcω hcne0
      obtain ⟨r, _, hceq⟩ := hpred
      have hrm : r ∈ₘ cardM wstar := hceq.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
      have hmax_w : (ordCollapseM wstar ⬝ₘ r) ∈ₘ wstar := appM_mem hspec.2.1.1.1 hrm
      have hmax_j : (ordCollapseM wstar ⬝ₘ r) ∈ₘ j := (mem_finSubM.mp hw_fin).1 _ hmax_w
      obtain ⟨β, hβj, hlt⟩ := hj_lim.2.2 _ hmax_j
      refine ⟨β, hβj, fun a ha => ?_⟩
      obtain ⟨i, hi, rfl⟩ := hspec.2.1.2 a ha
      rw [hceq] at hi
      rcases mem_succOrdM.mp hi with rfl | hir
      · exact hlt
      · have hilt := (hspec.2.2 i r (hceq.symm ▸ mem_succOrdM.mpr (Or.inr hir)) hrm).mp hir
        exact (isOrdinalM_mem hj_lim.1 hβj).1 _ hlt _ hilt
  obtain ⟨β, hβj, hw_sub_β⟩ := hex_β
  have hβ_s : β ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr (hj_sub_α β hβj))
  have hβ_sub_j : β ⊆ₘ j := hj_lim.1.1 β hβj
  -- Apply IH `ih β hβj` to `ξ ↦ restrictSet (f ⬝ₘ ξ) β` on `S`!
  have hrest_def : DefFn1 M (fun ξ => restrictSet (f ⬝ₘ ξ) β) := by
    have h3 : Def3 M (fun ξ y r => r ∈ₘ y ↔ r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β) := by
      have hr : Def3 M (fun ξ _ r => r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β) := by
        have h4 : Definable M (fun xs : Fin 4 → M => (f ⬝ₘ xs 0) = xs 3 ∧ xs 2 ∈ₘ xs 3 ∧ fstM (xs 2) ∈ₘ β) :=
          ((DefFn2.fix_left defFn2_appM f).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            ((Definable.mem 2 3).and ((Def1.comp_fn defFn1_fstM (Def1.mem_const β)).reindex (fun _ : Fin 1 => 2)))
        exact (Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2, h3⟩ => by have h1' : (f ⬝ₘ xs 0) = v := h1; exact ⟨h1' ▸ h2, h3⟩,
           fun ⟨h2, h3⟩ => ⟨f ⬝ₘ xs 0, rfl, h2, h3⟩⟩
      exact (Def3.of_def2_12 Def2.mem.swap).iff hr
    exact (Def2.all_of_def3 h3).iff_of_equiv fun ξ y =>
      ⟨fun h => extM fun r => mem_restrictSet.trans (h r).symm,
       fun h r => by rw [← h]; exact mem_restrictSet⟩
  have hrest_ran : ∀ ξ : M, ξ ∈ₘ S → restrictSet (f ⬝ₘ ξ) β ∈ₘ (iterPseq Q ⬝ₘ β) := fun ξ hξ =>
    restrictSet_ord_mem_iter hQ hβ_s hj hβ_sub_j (appM_mem hf (hS_unb.1 ξ hξ))
  obtain ⟨ξ₁, ξ₂, h1S, h2S, h12, q, hqP, hq1, hq2⟩ :=
    unb_compat_of_ccc (ih β hβj hβ_s) hS_unb (isFuncM_mkFuncM hrest_def hrest_ran)
  have h1ω₁ := hS_unb.1 ξ₁ h1S
  have h2ω₁ := hS_unb.1 ξ₂ h2S
  have hne12 : ξ₁ ≠ ξ₂ := fun he => mem_irreflM ξ₁ (he ▸ h12)
  rw [appM_mkFuncM hrest_def hrest_ran h1S] at hq1
  rw [appM_mkFuncM hrest_def hrest_ran h2S] at hq2
  have hq1_le : pleIter q (restrictSet (f ⬝ₘ ξ₁) β) := ((ple_mkIterPoset_iff hQ hβ_s).mp hq1).2.2
  have hq2_le : pleIter q (restrictSet (f ⬝ₘ ξ₂) β) := ((ple_mkIterPoset_iff hQ hβ_s).mp hq2).2.2
  -- Amalgamate `r₁ := q ∪ (p₁ ↾ (j \ β)) ∈ P_j`, then union with the disjoint tail `p₂ ↾ (j \ β)`!
  set p₁ := f ⬝ₘ ξ₁
  set p₂ := f ⬝ₘ ξ₂
  have hp₁ : p₁ ∈ₘ (iterPseq Q ⬝ₘ j) := appM_mem hf h1ω₁
  have hp₂ : p₂ ∈ₘ (iterPseq Q ⬝ₘ j) := appM_mem hf h2ω₁
  obtain ⟨hr₁P, hr₁q, hr₁p₁⟩ := amalgamate_tail_mem_iter hQ hβ_s hj hβ_sub_j hp₁ hqP hq1_le
  set r₁ := q ∪ₘ restrictSet p₁ (j \ₘ β)
  have hp₁f := ((hQ.2.2.2.2.2 j hj p₁).mp hp₁).1
  have hp₂f := ((hQ.2.2.2.2.2 j hj p₂).mp hp₂).1
  have hr₁f := ((hQ.2.2.2.2.2 j hj r₁).mp hr₁P).1
  have hqf := ((hQ.2.2.2.2.2 β hβ_s q).mp hqP).1
  have hdom_inter : (domM p₁ ∩ₘ domM p₂) = wstar := by
    have h := hds ξ₁ ξ₂ h1S h2S hne12
    rwa [appM_mkFuncM hdom_def hdom_ran h1ω₁, appM_mkFuncM hdom_def hdom_ran h2ω₁] at h
  -- `r₁` and `p₂ ↾ (j \ β)` have DISJOINT domains!
  have hdisj : ∀ γ : M, γ ∈ₘ domM r₁ → ¬ (γ ∈ₘ domM (restrictSet p₂ (j \ₘ β))) := fun γ hγr₁ hγt₂ => by
    rw [domM_restrictSet hp₂f] at hγt₂
    rcases mem_interM.mp hγt₂ with ⟨hγp₂, hγs⟩
    rcases mem_domM.mp hγr₁ with ⟨v, hγv⟩
    rcases mem_unionM.mp hγv with hq' | hp₁'
    · exact (mem_sdiffM.mp hγs).2 (domM_sub_of_finPartFunsM hqf γ (mem_domM.mpr ⟨v, hq'⟩))
    · have hγp₁ : γ ∈ₘ domM p₁ := mem_domM.mpr ⟨v, (mem_restrictSet.mp hp₁').1⟩
      have hγw : γ ∈ₘ wstar := hdom_inter ▸ mem_interM.mpr ⟨hγp₁, hγp₂⟩
      exact (mem_sdiffM.mp hγs).2 (hw_sub_β γ hγw)
  obtain ⟨hrf, hrdom, hrr₁, hrt₂⟩ :=
    disjoint_union_mem_finPartFunsM hr₁f (restrictSet_mem_finPartFunsM hp₂f) hdisj
  set r := r₁ ∪ₘ restrictSet p₂ (j \ₘ β)
  have hr_ge_r₁ : pleIter r r₁ :=
    ⟨fun γ hγ => by rw [hrdom]; exact mem_unionM.mpr (Or.inl hγ),
     fun γ hγ => by rw [hrr₁ γ hγ]; exact subM_refl _⟩
  have hr_ge_p₂ : pleIter r p₂ := by
    refine ⟨fun γ hγp₂ => ?_, fun γ hγp₂ => ?_⟩
    · by_cases hγβ : γ ∈ₘ β
      · rw [hrdom]; exact mem_unionM.mpr (Or.inl (hr₁q.1 γ (hq2_le.1 γ (by rw [domM_restrictSet hp₂f]; exact mem_interM.mpr ⟨hγp₂, hγβ⟩))))
      · rw [hrdom]; exact mem_unionM.mpr (Or.inr (by rw [domM_restrictSet hp₂f]; exact mem_interM.mpr ⟨hγp₂, mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hp₂f γ hγp₂, hγβ⟩⟩))
    · by_cases hγβ : γ ∈ₘ β
      · have hγr : γ ∈ₘ domM (restrictSet p₂ β) := by rw [domM_restrictSet hp₂f]; exact mem_interM.mpr ⟨hγp₂, hγβ⟩
        rw [hrr₁ γ (hr₁q.1 γ (hq2_le.1 γ hγr))]
        have h1 := subM_trans (hq2_le.2 γ hγr) (hr₁q.2 γ (hq2_le.1 γ hγr))
        rwa [appM_restrictSet hp₂f hγp₂ hγβ] at h1
      · have hγt : γ ∈ₘ domM (restrictSet p₂ (j \ₘ β)) := by
          rw [domM_restrictSet hp₂f]; exact mem_interM.mpr ⟨hγp₂, mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hp₂f γ hγp₂, hγβ⟩⟩
        rw [hrt₂ γ hγt, appM_restrictSet hp₂f hγp₂ (mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hp₂f γ hγp₂, hγβ⟩)]
        exact subM_refl _
  have hrP : r ∈ₘ (iterPseq Q ⬝ₘ j) := by
    refine (hQ.2.2.2.2.2 j hj r).mpr ⟨hrf, fun γ hγr => ?_⟩
    rw [hrdom] at hγr
    rcases mem_unionM.mp hγr with hγr₁ | hγt₂
    · have hrc := ((hQ.2.2.2.2.2 j hj r₁).mp hr₁P).2 γ hγr₁
      have hsub_le := pleIter_restrictSet_mono (X := γ) hrf hr₁f hr_ge_r₁
      refine ⟨fun h0 => (hrr₁ γ hγr₁).symm ▸ hrc.1 h0, fun h1 => ?_⟩
      have hv := hrc.2 h1; dsimp only [ValidSBCoordM] at hv ⊢; rw [hrr₁ γ hγr₁]
      refine ⟨hv.1, fun ξ hξ => pleIter_trans hsub_le (hv.2.1 ξ hξ), fun ξ ζ hξ hζ hlt => ?_⟩
      obtain ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, hle, hc₁, hc₂, hs₁, hs₂⟩ := hv.2.2 ξ ζ hξ hζ hlt
      exact ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, pleIter_trans hsub_le hle, hc₁, hc₂, hs₁, hs₂⟩
    · rw [domM_restrictSet hp₂f] at hγt₂
      rcases mem_interM.mp hγt₂ with ⟨hγp₂, hγs⟩
      have hγt₂' : γ ∈ₘ domM (restrictSet p₂ (j \ₘ β)) := by rw [domM_restrictSet hp₂f]; exact mem_interM.mpr ⟨hγp₂, hγs⟩
      have happ : (r ⬝ₘ γ) = (p₂ ⬝ₘ γ) := (hrt₂ γ hγt₂').trans (appM_restrictSet hp₂f hγp₂ hγs)
      have hpc := ((hQ.2.2.2.2.2 j hj p₂).mp hp₂).2 γ hγp₂
      have hsub_le := pleIter_restrictSet_mono (X := γ) hrf hp₂f hr_ge_p₂
      refine ⟨fun h0 => happ.symm ▸ hpc.1 h0, fun h1 => ?_⟩
      have hv := hpc.2 h1; dsimp only [ValidSBCoordM] at hv ⊢; rw [happ]
      refine ⟨hv.1, fun ξ hξ => pleIter_trans hsub_le (hv.2.1 ξ hξ), fun ξ ζ hξ hζ hlt => ?_⟩
      obtain ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, hle, hc₁, hc₂, hs₁, hs₂⟩ := hv.2.2 ξ ζ hξ hζ hlt
      exact ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, pleIter_trans hsub_le hle, hc₁, hc₂, hs₁, hs₂⟩
  exact ⟨ξ₁, ξ₂, h1ω₁, h2ω₁, hne12, r, hrP,
    (ple_mkIterPoset_iff hQ hj).mpr ⟨hrP, hp₁, pleIter_trans hr_ge_r₁ hr₁p₁⟩,
    (ple_mkIterPoset_iff hQ hj).mpr ⟨hrP, hp₂, hr_ge_p₂⟩⟩

/-! ### 3. Multi-Block Union `Mset` and Transport `pushM` for `[Sh88]` Fact 2.5 -/

/-- `Mset N w := ⋃_{s ∈ subLe2M w} (N ⬝ₘ s)`. -/
noncomputable def Mset (N w : M) : M :=
  sUnionM (imageM (subLe2M w) (DefFn2.fix_left defFn2_appM N))

lemma mem_Mset {N w γ : M} :
    γ ∈ₘ Mset N w ↔ ∃ s : M, s ∈ₘ subLe2M w ∧ γ ∈ₘ (N ⬝ₘ s) := by
  dsimp only [Mset]; rw [mem_sUnionM]
  constructor
  · rintro ⟨A, hA, hγA⟩; rcases (mem_imageM _).mp hA with ⟨s, hs, rfl⟩; exact ⟨s, hs, hγA⟩
  · rintro ⟨s, hs, hγs⟩; exact ⟨N ⬝ₘ s, (mem_imageM _).mpr ⟨s, hs, rfl⟩, hγs⟩

lemma subLe2M_mono {A B s : M} (hAB : A ⊆ₘ B) (hs : s ∈ₘ subLe2M A) : s ∈ₘ subLe2M B := by
  rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
  · exact emptyM_mem_subLe2M B
  · exact singM_mem_subLe2M (hAB a ha)
  · exact pairM_mem_subLe2M (hAB a ha) (hAB b hb)

lemma isFiniteM_subLe2M {w : M} (hw : IsFiniteM w) : IsFiniteM (subLe2M w) := by
  have hsub : subLe2M w ⊆ₘ powersetM w := fun s hs => mem_powersetM.mpr fun z hz => by
    rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact (notMem_emptyM z hz).elim
    · exact (mem_singM.mp hz) ▸ ha
    · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
  -- `subLe2M w` is a union of `{∅}`, `{ {a} | a ∈ w }`, and `{ {a, b} | (a, b) ∈ w × w }`, all finite!
  have h1 : IsFiniteM (singM (emptyM M)) := isFiniteM_singM _
  have h2_ran : ∀ a : M, a ∈ₘ w → singM a ∈ₘ imageM w defFn1_singM := fun a ha => (mem_imageM defFn1_singM).mpr ⟨a, ha, rfl⟩
  have h2 : IsFiniteM (imageM w defFn1_singM) :=
    isFiniteM_of_cardLeM (cardLeM_of_surj (isFuncM_mkFuncM defFn1_singM h2_ran) fun s hs => by
      rcases (mem_imageM defFn1_singM).mp hs with ⟨a, ha, rfl⟩; exact ⟨a, ha, appM_mkFuncM defFn1_singM h2_ran ha⟩) hw
  have hpair_def : DefFn1 M (fun q => pairM (fstM q) (sndM q)) := by
    have h4 : Definable M (fun xs : Fin 4 → M => fstM (xs 0) = xs 2 ∧ sndM (xs 0) = xs 3 ∧ pairM (xs 2) (xs 3) = xs 1) :=
      (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : fstM (xs 0) = a := h1; have h2' : sndM (xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
       fun h => ⟨fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩⟩
  have h3_ran : ∀ q : M, q ∈ₘ prodM w w → pairM (fstM q) (sndM q) ∈ₘ imageM (prodM w w) hpair_def :=
    fun q hq => (mem_imageM hpair_def).mpr ⟨q, hq, rfl⟩
  have h3 : IsFiniteM (imageM (prodM w w) hpair_def) :=
    isFiniteM_of_cardLeM (cardLeM_of_surj (isFuncM_mkFuncM hpair_def h3_ran) fun s hs => by
      rcases (mem_imageM hpair_def).mp hs with ⟨q, hq, rfl⟩; exact ⟨q, hq, appM_mkFuncM hpair_def h3_ran hq⟩) (isFiniteM_prod hw hw)
  have hcov : subLe2M w ⊆ₘ ((singM (emptyM M) ∪ₘ imageM w defFn1_singM) ∪ₘ imageM (prodM w w) hpair_def) := fun s hs => by
    rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_singM.mpr rfl))))
    · exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr ((mem_imageM defFn1_singM).mpr ⟨a, ha, rfl⟩))))
    · exact mem_unionM.mpr (Or.inr ((mem_imageM hpair_def).mpr ⟨opairM a b, opairM_mem_prodM.mpr ⟨ha, hb⟩, by rw [fstM_opairM, sndM_opairM]⟩))
  exact isFiniteM_of_subM hcov (isFiniteM_union (isFiniteM_union h1 h2) h3)

/-- Any `IsSBStageDataM P β data` has `Mset N w` bounded below `β` for every finite `w ⊆ ω₁`. -/
lemma Mset_bounded {P β data w : M} (hSB : IsSBStageDataM P β data)
    (hw : w ∈ₘ finSubM (succCardM (omegaM M))) :
    ∃ γ : M, γ ∈ₘ β ∧ Mset (sbN data) w ⊆ₘ γ := by
  have hβ_lim : IsLimitOrdM β := hSB.1
  have hbd := hSB.2.2.2.2.2.2.2.2.1
  have hw_sub := (mem_finSubM.mp hw).1
  have hfin_s : IsFiniteM (subLe2M w) := isFiniteM_subLe2M (mem_finSubM.mp hw).2
  -- Pick canonical least bound `< β` for each `s ∈ subLe2M w`, then take max over the finite set `subLe2M w`!
  have hQ : Def1 M (fun k => ∀ F : M, F ⊆ₘ subLe2M w → cardM F = k →
      ∃ γ : M, γ ∈ₘ β ∧ ∀ s : M, s ∈ₘ F → (sbN data ⬝ₘ s) ⊆ₘ γ) := by
    have hsub : Definable M (fun xs : Fin 2 → M => xs 1 ⊆ₘ subLe2M w) :=
      Def2.of_def1_right (Def1.of_def2_right (subLe2M w) def2_subM)
    have hcd : Definable M (fun xs : Fin 2 → M => cardM (xs 1) = xs 0) :=
      defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0)
    have hconcl : Definable M (fun xs : Fin 2 → M =>
        ∃ γ : M, γ ∈ₘ β ∧ ∀ s : M, s ∈ₘ xs 1 → (sbN data ⬝ₘ s) ⊆ₘ γ) := by
      have h5 : Definable M (fun ys : Fin 5 → M => (sbN data ⬝ₘ ys 3) = ys 4 ∧ ys 4 ⊆ₘ ys 2) :=
        ((DefFn2.fix_left defFn2_appM (sbN data)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 2))
      have hex := (Definable.ex h5).iff_of_equiv (Q := fun ys : Fin 4 → M => (sbN data ⬝ₘ ys 3) ⊆ₘ ys 2) fun ys =>
        ⟨fun ⟨v, h1, h2⟩ => by have h1' : (sbN data ⬝ₘ ys 3) = v := h1; exact h1' ▸ h2,
         fun h => ⟨sbN data ⬝ₘ ys 3, rfl, h⟩⟩
      exact Definable.ex (((Def1.mem_const β).reindex (fun _ : Fin 1 => 2)).and
        (Definable.all ((Definable.mem 3 1).imp hex)))
    exact Definable.all (hsub.imp (hcd.imp hconcl))
  obtain ⟨γ, hγβ, hγall⟩ := omegaM_ind hQ
    (fun F _ hF0 => by
      obtain ⟨γ₀, hγ₀⟩ := hβ_lim.2.1
      refine ⟨γ₀, hγ₀, fun s hs => ?_⟩
      obtain ⟨e, he⟩ := cardM_eq_iff.mp (hF0.trans (cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 0))).symm)
      exact (notMem_emptyM _ (appM_mem he.1.1 hs)).elim)
    (fun n hn ih F hFsub hFn => by
      have hneF : ∃ s : M, s ∈ₘ F := by
        by_contra h
        have h0 : F = emptyM M := extM fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩
        have h1 : succOrdM n = natToM M 0 := hFn.symm.trans (by rw [h0]; exact cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 0)))
        exact notMem_emptyM n (by show n ∈ₘ natToM M 0; rw [← h1]; exact mem_succOrdM.mpr (Or.inl rfl))
      obtain ⟨s₀, hs₀⟩ := hneF
      -- Use `F' := F \ {s₀}`, which has cardinality `n` via `cardEq`!
      have hF'c : cardM (F \ₘ singM s₀) = n := by
        have hfinF : IsFiniteM F := isFiniteM_iff_cardM_mem_omegaM.mpr (hFn.symm ▸ mem_omegaM_succ hn)
        have hfin' : IsFiniteM (F \ₘ singM s₀) := isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) hfinF
        obtain ⟨e, he⟩ := cardM_cardEq (F \ₘ singM s₀)
        set c' := cardM (F \ₘ singM s₀)
        have hc'ω : c' ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hfin'
        have hnot : ¬ (s₀ ∈ₘ (F \ₘ singM s₀)) := fun h => (mem_sdiffM.mp h).2 (mem_singM.mpr rfl)
        let e' := insertM (opairM c' s₀) e
        have he'_fn : IsFuncM e' (succOrdM c') F := by
          refine ⟨fun r hr => ?_, fun i hi => ?_⟩
          · rcases mem_insertM.mp hr with rfl | hre
            · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hs₀⟩
            · rcases mem_prodM.mp (he.1.1.1 r hre) with ⟨i, hi, y, hy, rfl⟩
              exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hi), (mem_sdiffM.mp hy).1⟩
          · rcases mem_succOrdM.mp hi with hic | hi'
            · rw [hic]; refine ⟨s₀, hs₀, mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
              rcases mem_insertM.mp hy with h1 | h2
              · exact (opairM_inj h1).2
              · exact (mem_irreflM c' (opairM_mem_prodM.mp (he.1.1.1 _ h2)).1).elim
            · obtain ⟨y, hy, hiy, hu⟩ := he.1.1.2 i hi'
              refine ⟨y, (mem_sdiffM.mp hy).1, mem_insertM.mpr (Or.inr hiy), fun y' hy' => ?_⟩
              rcases mem_insertM.mp hy' with h1 | h2
              · exact (mem_irreflM c' ((opairM_inj h1).1 ▸ hi')).elim
              · exact hu y' h2
        have he'_c : (e' ⬝ₘ c') = s₀ := appM_eq_of_mem he'_fn (mem_insertM.mpr (Or.inl rfl))
        have he'_lt : ∀ i : M, i ∈ₘ c' → (e' ⬝ₘ i) = (e ⬝ₘ i) := fun i hi =>
          appM_eq_of_mem he'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem he.1.1 hi)))
        have hbij : IsBijM e' (succOrdM c') F := by
          refine ⟨⟨he'_fn, fun i hi j hj heq => ?_⟩, fun y hy => ?_⟩
          · rcases mem_succOrdM.mp hi with hic | hi' <;> rcases mem_succOrdM.mp hj with hjc | hj'
            · exact hic.trans hjc.symm
            · rw [hic, he'_c, he'_lt j hj'] at heq; have hm := appM_mem he.1.1 hj'; rw [← heq] at hm; exact (hnot hm).elim
            · rw [hjc, he'_lt i hi', he'_c] at heq; have hm := appM_mem he.1.1 hi'; rw [heq] at hm; exact (hnot hm).elim
            · rw [he'_lt i hi', he'_lt j hj'] at heq; exact he.1.2 i hi' j hj' heq
          · by_cases hy0 : y = s₀
            · exact ⟨c', mem_succOrdM.mpr (Or.inl rfl), he'_c.trans hy0.symm⟩
            · obtain ⟨i, hi, rfl⟩ := he.2 y (mem_sdiffM.mpr ⟨hy, fun h => hy0 (mem_singM.mp h)⟩)
              exact ⟨i, mem_succOrdM.mpr (Or.inr hi), he'_lt i hi⟩
        have hceq : cardM F = succOrdM c' :=
          (cardM_eq_iff.mpr ⟨e', hbij⟩).symm.trans (cardM_eq_self (omegaM_mem_isCardinal (mem_omegaM_succ hc'ω)))
        rw [hFn] at hceq
        exact succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hc'ω) (isOrdinalM_mem omegaM_isOrdinal hn) hceq.symm
      obtain ⟨γ₁, hγ₁, h1all⟩ := ih (F \ₘ singM s₀) (fun z hz => hFsub z (mem_sdiffM.mp hz).1) hF'c
      obtain ⟨γ₂, hγ₂, h2sub⟩ := hbd s₀ (subLe2M_mono hw_sub (hFsub s₀ hs₀))
      refine ⟨γ₁ ∪ₘ γ₂, ?_, fun s hs => ?_⟩
      · rcases ord_union_eq_max (isOrdinalM_mem hβ_lim.1 hγ₁) (isOrdinalM_mem hβ_lim.1 hγ₂) with h | h <;> rwa [h]
      · by_cases hse : s = s₀
        · rw [hse]; exact fun z hz => mem_unionM.mpr (Or.inr (h2sub z hz))
        · exact fun z hz => mem_unionM.mpr (Or.inl (h1all s (mem_sdiffM.mpr ⟨hs, fun h => hse (mem_singM.mp h)⟩) z hz)))
    (cardM (subLe2M w)) (isFiniteM_iff_cardM_mem_omegaM.mp hfin_s) (subLe2M w) (subM_refl _) rfl
  exact ⟨γ, hγβ, fun z hz => by rcases mem_Mset.mp hz with ⟨s, hs, hzs⟩; exact hγall s hs z hzs⟩

/-- Restricting a condition `q ∈ P_β` to `Mset (sbN data) w` yields a condition in `P_β`. -/
lemma restrictSet_Mset_mem_iter {α Q β w q : M} (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α)
    (hβ_s : β ∈ₘ succOrdM α) (he1 : (iterEseq Q ⬝ₘ β) = natToM M 1)
    (hw : w ∈ₘ finSubM (succCardM (omegaM M))) (hq : q ∈ₘ (iterPseq Q ⬝ₘ β)) :
    restrictSet q (Mset (sbN (iterDseq Q ⬝ₘ β)) w) ∈ₘ (iterPseq Q ⬝ₘ β) := by
  set data := iterDseq Q ⬝ₘ β
  set N := sbN data
  have hSB : IsSBStageDataM (iterPseq Q ⬝ₘ β) β data := hQ.2.2.2.2.1 β hβ he1
  have hrest_cl := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqf := ((hQ.2.2.2.2.2 β hβ_s q).mp hq).1
  -- Build `F := {restrictSet q (N ⬝ₘ s) | s ∈ subLe2M w} ⊆ P_β`; its `unionFinConds` equals `restrictSet q (Mset N w)`!
  have hfn_def : DefFn1 M (fun s => restrictSet q (N ⬝ₘ s)) := by
    have h3 : Def3 M (fun s y r => r ∈ₘ y ↔ r ∈ₘ q ∧ fstM r ∈ₘ (N ⬝ₘ s)) := by
      have hr : Def3 M (fun s _ r => r ∈ₘ q ∧ fstM r ∈ₘ (N ⬝ₘ s)) := by
        have h5 : Definable M (fun xs : Fin 5 → M => (N ⬝ₘ xs 0) = xs 3 ∧ fstM (xs 2) = xs 4 ∧ xs 2 ∈ₘ q ∧ xs 4 ∈ₘ xs 3) :=
          ((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
              (((Def1.mem_const q).reindex (fun _ : Fin 1 => 2)).and (Definable.mem 4 3)))
        exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
          ⟨fun ⟨v, a, h1, h2, h3, h4⟩ => by have h1' : (N ⬝ₘ xs 0) = v := h1; have h2' : fstM (xs 2) = a := h2; exact ⟨h3, by rw [h1', h2']; exact h4⟩,
           fun ⟨h3, h4⟩ => ⟨N ⬝ₘ xs 0, fstM (xs 2), rfl, rfl, h3, h4⟩⟩
      exact (Def3.of_def2_12 Def2.mem.swap).iff hr
    exact (Def2.all_of_def3 h3).iff_of_equiv fun s y =>
      ⟨fun h => extM fun r => mem_restrictSet.trans (h r).symm,
       fun h r => by rw [← h]; exact mem_restrictSet⟩
  let F := imageM (subLe2M w) hfn_def
  have hF_sub : F ⊆ₘ (iterPseq Q ⬝ₘ β) := fun r hr => by
    rcases (mem_imageM hfn_def).mp hr with ⟨s, hs, rfl⟩
    exact hrest_cl s (subLe2M_mono (mem_finSubM.mp hw).1 hs) q hq
  have hF_ran : ∀ s : M, s ∈ₘ subLe2M w → restrictSet q (N ⬝ₘ s) ∈ₘ F := fun s hs => (mem_imageM hfn_def).mpr ⟨s, hs, rfl⟩
  have hF_fin : IsFiniteM F :=
    isFiniteM_of_cardLeM (cardLeM_of_surj (isFuncM_mkFuncM hfn_def hF_ran) fun r hr => by
      rcases (mem_imageM hfn_def).mp hr with ⟨s, hs, rfl⟩; exact ⟨s, hs, appM_mkFuncM hfn_def hF_ran hs⟩)
      (isFiniteM_subLe2M (mem_finSubM.mp hw).2)
  have hcomp : ∀ p₁ p₂ : M, p₁ ∈ₘ F → p₂ ∈ₘ F → ∀ γ : M, γ ∈ₘ domM p₁ → γ ∈ₘ domM p₂ →
      (p₁ ⬝ₘ γ) ⊆ₘ (p₂ ⬝ₘ γ) ∨ (p₂ ⬝ₘ γ) ⊆ₘ (p₁ ⬝ₘ γ) := fun p₁ p₂ h1 h2 γ hγ1 hγ2 => by
    rcases (mem_imageM hfn_def).mp h1 with ⟨s₁, _, rfl⟩
    rcases (mem_imageM hfn_def).mp h2 with ⟨s₂, _, rfl⟩
    rw [domM_restrictSet hqf] at hγ1 hγ2
    rw [appM_restrictSet hqf (mem_interM.mp hγ1).1 (mem_interM.mp hγ1).2,
        appM_restrictSet hqf (mem_interM.mp hγ2).1 (mem_interM.mp hγ2).2]
    exact Or.inl (subM_refl _)
  obtain ⟨huP, _⟩ := unionFinConds_mem_iter hQ hβ_s hF_sub hF_fin hcomp
  have hF_pf : F ⊆ₘ finPartFunsM β := fun r hr => ((hQ.2.2.2.2.2 β hβ_s r).mp (hF_sub r hr)).1
  obtain ⟨huf, hudom, humax, _⟩ := unionFinConds_spec hF_pf hF_fin hcomp
  have heq : unionFinConds F = restrictSet q (Mset N w) := by
    apply finPartFunsM_ext huf (restrictSet_mem_finPartFunsM hqf)
    · rw [hudom, domM_restrictSet hqf]
      apply extM; intro γ; rw [mem_sUnionM, mem_interM, mem_Mset]
      constructor
      · rintro ⟨A, hA, hγA⟩
        rcases (mem_imageM defFn1_domM).mp hA with ⟨r, hrF, rfl⟩
        rcases (mem_imageM hfn_def).mp hrF with ⟨s, hs, rfl⟩
        rw [domM_restrictSet hqf] at hγA
        exact ⟨(mem_interM.mp hγA).1, s, hs, (mem_interM.mp hγA).2⟩
      · rintro ⟨hγq, s, hs, hγs⟩
        exact ⟨domM (restrictSet q (N ⬝ₘ s)), (mem_imageM defFn1_domM).mpr ⟨_, hF_ran s hs, rfl⟩,
          by rw [domM_restrictSet hqf]; exact mem_interM.mpr ⟨hγq, hγs⟩⟩
    · intro γ hγ
      obtain ⟨r, hrF, hγr, hreq⟩ := humax γ hγ
      rcases (mem_imageM hfn_def).mp hrF with ⟨s, hs, rfl⟩
      rw [domM_restrictSet hqf] at hγr
      rw [hreq, appM_restrictSet hqf (mem_interM.mp hγr).1 (mem_interM.mp hγr).2,
          appM_restrictSet hqf (mem_interM.mp hγr).1 (mem_Mset.mpr ⟨s, hs, (mem_interM.mp hγr).2⟩)]
  exact heq ▸ huP

/-- Multi-block transport lemma: given two finite `w₁, w₂ ⊆ ω₁` with an order-preserving bijection
`σ : w₁ ≃ w₂` and a condition `r ∈ P_β` with `domM r ⊆ Mset N w₁`, there exists `r' ∈ P_β` with
`domM r' ⊆ Mset N w₂` whose restriction to `N_{σ '' s}` equals `pushCond h_{s, σ '' s} (r ↾ N_s)`
for every `s ∈ subLe2M w₁`! -/
lemma exists_pushM {α Q β w₁ w₂ σ r : M} (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α)
    (hβ_s : β ∈ₘ succOrdM α) (he1 : (iterEseq Q ⬝ₘ β) = natToM M 1)
    (hw₁ : w₁ ∈ₘ finSubM (succCardM (omegaM M))) (hw₂ : w₂ ∈ₘ finSubM (succCardM (omegaM M)))
    (hσ_bij : IsBijM σ w₁ w₂)
    (hσ_inc : ∀ a b : M, a ∈ₘ w₁ → b ∈ₘ w₁ → a ∈ₘ b → (σ ⬝ₘ a) ∈ₘ (σ ⬝ₘ b))
    (hr : r ∈ₘ (iterPseq Q ⬝ₘ β)) (_hr_dom : domM r ⊆ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₁) :
    ∃ r' : M, r' ∈ₘ (iterPseq Q ⬝ₘ β) ∧ domM r' ⊆ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₂ ∧
      ∀ s : M, s ∈ₘ subLe2M w₁ →
        let t := imageM s (DefFn2.fix_left defFn2_appM σ)
        restrictSet r' (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ t) =
          pushCond (sbH (iterDseq Q ⬝ₘ β) ⬝ₘ opairM s t) (restrictSet r (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ s)) := by
  set ω₁ := succCardM (omegaM M)
  set data := iterDseq Q ⬝ₘ β
  set N := sbN data
  set h := sbH data
  let imgσ : M → M := fun s => imageM s (DefFn2.fix_left defFn2_appM σ)
  have hSB : IsSBStageDataM (iterPseq Q ⬝ₘ β) β data := hQ.2.2.2.2.1 β hβ he1
  have hN_fn := hSB.2.2.2.2.2.2.2.1
  have hN_inter := hSB.2.2.2.2.2.2.2.2.2.1
  have hh_bij := hSB.2.2.2.2.2.2.2.2.2.2.1
  have hh_id := hSB.2.2.2.2.2.2.2.2.2.2.2.1
  have hh_compat := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrest_cl := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpush_cl := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrf := ((hQ.2.2.2.2.2 β hβ_s r).mp hr).1
  have hω₁_ord : IsOrdinalM ω₁ := (succCardM_spec (omegaM_isCardinal (M := M))).1.1
  have hw₁_sub := (mem_finSubM.mp hw₁).1
  have hw₂_sub := (mem_finSubM.mp hw₂).1
  have hImg_empty : imgσ (emptyM M) = emptyM M := extM fun y => by
    dsimp only [imgσ]; rw [mem_imageM]; exact ⟨fun ⟨a, ha, _⟩ => (notMem_emptyM a ha).elim, fun h => (notMem_emptyM y h).elim⟩
  have hImg_sing : ∀ a : M, imgσ (singM a) = singM (σ ⬝ₘ a) := fun a => extM fun y => by
    dsimp only [imgσ]; rw [mem_imageM, mem_singM]
    exact ⟨fun ⟨x, hx, he⟩ => he.symm.trans (by rw [mem_singM.mp hx]), fun hy => ⟨a, mem_singM.mpr rfl, hy.symm⟩⟩
  have hImg_pair : ∀ a b : M, imgσ (pairM a b) = pairM (σ ⬝ₘ a) (σ ⬝ₘ b) := fun a b => extM fun y => by
    dsimp only [imgσ]; rw [mem_imageM, mem_pairM]
    exact ⟨fun ⟨x, hx, he⟩ => (mem_pairM.mp hx).elim (fun h' => Or.inl (he.symm.trans (by rw [h']))) (fun h' => Or.inr (he.symm.trans (by rw [h']))),
           fun hy => hy.elim (fun h' => ⟨a, mem_pairM.mpr (Or.inl rfl), h'.symm⟩) (fun h' => ⟨b, mem_pairM.mpr (Or.inr rfl), h'.symm⟩)⟩
  have hImg_inter : ∀ s₁ s₂ : M, s₁ ∈ₘ subLe2M w₁ → s₂ ∈ₘ subLe2M w₁ →
      (imgσ s₁ ∩ₘ imgσ s₂) = imgσ (s₁ ∩ₘ s₂) := fun s₁ s₂ hs₁ hs₂ => extM fun y => by
    have hsub : ∀ u : M, u ∈ₘ subLe2M w₁ → u ⊆ₘ w₁ := fun u hu z hz => by
      rcases mem_subLe2M.mp hu with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · exact (notMem_emptyM z hz).elim
      · exact (mem_singM.mp hz) ▸ ha
      · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
    dsimp only [imgσ]; rw [mem_interM, mem_imageM, mem_imageM, mem_imageM]
    constructor
    · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, heq⟩⟩
      have haeq := hσ_bij.1.2 a₁ (hsub s₁ hs₁ a₁ ha₁) a₂ (hsub s₂ hs₂ a₂ ha₂) heq.symm
      exact ⟨a₁, mem_interM.mpr ⟨ha₁, haeq ▸ ha₂⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, (mem_interM.mp ha).1, rfl⟩, ⟨a, (mem_interM.mp ha).2, rfl⟩⟩
  have hImg_sub : ∀ s : M, s ∈ₘ subLe2M w₁ → imgσ s ∈ₘ subLe2M w₂ ∧ cardM s = cardM (imgσ s) := fun s hs => by
    have hs_sub : s ⊆ₘ w₁ := fun z hz => by
      rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · exact (notMem_emptyM z hz).elim
      · exact (mem_singM.mp hz) ▸ ha
      · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
    have hbij_s : IsBijM (restrictM σ s) s (imgσ s) := by
      have hfn : IsFuncM (restrictM σ s) s (imgσ s) := by
        have h1 := isFuncM_restrict hσ_bij.1.1 hs_sub
        refine ⟨fun q hq => ?_, fun a ha => ?_⟩
        · rcases mem_prodM.mp (h1.1 q hq) with ⟨a, ha, y, _, rfl⟩
          have hyeq := (appM_eq_of_mem h1 hq).symm.trans (appM_restrict hσ_bij.1.1 hs_sub ha)
          exact opairM_mem_prodM.mpr ⟨ha, (mem_imageM _).mpr ⟨a, ha, hyeq.symm⟩⟩
        · obtain ⟨y, _, hay, hu⟩ := h1.2 a ha
          have hyeq := (appM_eq_of_mem h1 hay).symm.trans (appM_restrict hσ_bij.1.1 hs_sub ha)
          exact ⟨y, (mem_imageM _).mpr ⟨a, ha, hyeq.symm⟩, hay, hu⟩
      refine ⟨⟨hfn, fun a ha b hb heq => ?_⟩, fun y hy => ?_⟩
      · rw [appM_restrict hσ_bij.1.1 hs_sub ha, appM_restrict hσ_bij.1.1 hs_sub hb] at heq
        exact hσ_bij.1.2 a (hs_sub a ha) b (hs_sub b hb) heq
      · rcases (mem_imageM _).mp hy with ⟨a, ha, rfl⟩
        exact ⟨a, ha, appM_restrict hσ_bij.1.1 hs_sub ha⟩
    refine ⟨?_, cardM_eq_iff.mpr ⟨_, hbij_s⟩⟩
    rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · rw [hImg_empty]; exact emptyM_mem_subLe2M w₂
    · rw [hImg_sing]; exact singM_mem_subLe2M (appM_mem hσ_bij.1.1 ha)
    · rw [hImg_pair]; exact pairM_mem_subLe2M (appM_mem hσ_bij.1.1 ha) (appM_mem hσ_bij.1.1 hb)
  have hAgree_sing : ∀ a s : M, a ∈ₘ w₁ → s ∈ₘ subLe2M w₁ → a ∈ₘ s →
      ∀ γ : M, γ ∈ₘ (N ⬝ₘ singM a) →
        ((h ⬝ₘ opairM s (imgσ s)) ⬝ₘ γ) = ((h ⬝ₘ opairM (singM a) (imgσ (singM a))) ⬝ₘ γ) := by
    intro a s ha hs ha_s γ hγu
    rw [hImg_sing]
    rcases mem_subLe2M.mp hs with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, d, hd, rfl⟩
    · exact (notMem_emptyM a ha_s).elim
    · rw [mem_singM.mp ha_s, hImg_sing]
    · rw [hImg_pair]
      rcases ord_trichotomy (isOrdinalM_mem hω₁_ord (hw₁_sub c hc)) (isOrdinalM_mem hω₁_ord (hw₁_sub d hd)) with hlt | heq | hgt
      · rcases mem_pairM.mp ha_s with rfl | rfl
        · exact (hh_compat a d (σ ⬝ₘ a) (σ ⬝ₘ d) (hw₁_sub a ha) (hw₁_sub d hd)
            (hw₂_sub _ (appM_mem hσ_bij.1.1 ha)) (hw₂_sub _ (appM_mem hσ_bij.1.1 hd)) hlt (hσ_inc a d ha hd hlt)).1 γ hγu
        · exact (hh_compat c a (σ ⬝ₘ c) (σ ⬝ₘ a) (hw₁_sub c hc) (hw₁_sub a ha)
            (hw₂_sub _ (appM_mem hσ_bij.1.1 hc)) (hw₂_sub _ (appM_mem hσ_bij.1.1 ha)) hlt (hσ_inc c a hc ha hlt)).2 γ hγu
      · have hac : a = c := (mem_pairM.mp ha_s).elim id (·.trans heq.symm)
        have hp1 : pairM c d = singM a := extM fun z => by rw [mem_pairM, mem_singM, ← heq, ← hac]; exact ⟨fun h => h.elim id id, Or.inl⟩
        have hp2 : pairM (σ ⬝ₘ c) (σ ⬝ₘ d) = singM (σ ⬝ₘ a) := extM fun z => by rw [mem_pairM, mem_singM, ← heq, ← hac]; exact ⟨fun h => h.elim id id, Or.inl⟩
        rw [hp1, hp2]
      · have hsw1 : pairM c d = pairM d c := extM fun z => by rw [mem_pairM, mem_pairM]; exact or_comm
        have hsw2 : pairM (σ ⬝ₘ c) (σ ⬝ₘ d) = pairM (σ ⬝ₘ d) (σ ⬝ₘ c) := extM fun z => by rw [mem_pairM, mem_pairM]; exact or_comm
        rw [hsw1, hsw2]
        rcases mem_pairM.mp ha_s with rfl | rfl
        · exact (hh_compat d a (σ ⬝ₘ d) (σ ⬝ₘ a) (hw₁_sub d hd) (hw₁_sub a ha)
            (hw₂_sub _ (appM_mem hσ_bij.1.1 hd)) (hw₂_sub _ (appM_mem hσ_bij.1.1 ha)) hgt (hσ_inc d a hd ha hgt)).2 γ hγu
        · exact (hh_compat a c (σ ⬝ₘ a) (σ ⬝ₘ c) (hw₁_sub a ha) (hw₁_sub c hc)
            (hw₂_sub _ (appM_mem hσ_bij.1.1 ha)) (hw₂_sub _ (appM_mem hσ_bij.1.1 hc)) hgt (hσ_inc a c ha hc hgt)).1 γ hγu
  have hAgree_sub : ∀ u s : M, u ∈ₘ subLe2M w₁ → s ∈ₘ subLe2M w₁ → u ⊆ₘ s →
      ∀ γ : M, γ ∈ₘ (N ⬝ₘ u) →
        ((h ⬝ₘ opairM s (imgσ s)) ⬝ₘ γ) = ((h ⬝ₘ opairM u (imgσ u)) ⬝ₘ γ) := by
    intro u s hu hs hus γ hγu
    have hs_ω := subLe2M_mono hw₁_sub hs
    have hts := hImg_sub s hs
    have hts_ω := subLe2M_mono hw₂_sub hts.1
    rcases mem_subLe2M.mp hu with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · rw [hImg_empty, (hh_bij s _ hs_ω hts_ω hts.2).2.2 γ hγu, hh_id _ (emptyM_mem_subLe2M ω₁) γ hγu]
    · exact hAgree_sing a s ha hs (hus a (mem_singM.mpr rfl)) γ hγu
    · by_cases hab : a = b
      · have hu_eq : pairM a b = singM a := extM fun z => by rw [mem_pairM, mem_singM, hab]; tauto
        rw [hu_eq] at hγu ⊢
        exact hAgree_sing a s ha hs (hus a (mem_pairM.mpr (Or.inl rfl))) γ hγu
      · have hs_eq : s = pairM a b := by
          have ha_s := hus a (mem_pairM.mpr (Or.inl rfl))
          have hb_s := hus b (mem_pairM.mpr (Or.inr rfl))
          rcases mem_subLe2M.mp hs with rfl | ⟨c, _, rfl⟩ | ⟨c, _, d, _, rfl⟩
          · exact (notMem_emptyM a ha_s).elim
          · exact (hab ((mem_singM.mp ha_s).trans (mem_singM.mp hb_s).symm)).elim
          · apply extM; intro z; rw [mem_pairM, mem_pairM]
            rcases mem_pairM.mp ha_s with rfl | rfl <;> rcases mem_pairM.mp hb_s with rfl | rfl
            · exact (hab rfl).elim
            · rfl
            · exact or_comm
            · exact (hab rfl).elim
        rw [hs_eq]
  -- Define `pieceOf s := pushCond (h ⬝ₘ opairM s (imgσ s)) (restrictSet r (N ⬝ₘ s))` and prove `DefFn1 M pieceOf`!
  let pieceOf : M → M := fun s => pushCond (h ⬝ₘ opairM s (imgσ s)) (restrictSet r (N ⬝ₘ s))
  have himg_def : DefFn1 M imgσ := by
    have h3 : Def3 M (fun s y b => b ∈ₘ y ↔ ∃ a : M, a ∈ₘ s ∧ (σ ⬝ₘ a) = b) := by
      have hr : Def3 M (fun s _ b => ∃ a : M, a ∈ₘ s ∧ (σ ⬝ₘ a) = b) :=
        Definable.ex ((Definable.mem 3 0).and
          ((DefFn2.fix_left defFn2_appM σ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))
      exact (Def3.of_def2_12 Def2.mem.swap).iff hr
    exact (Def2.all_of_def3 h3).iff_of_equiv fun s y =>
      ⟨fun hy => extM fun b => (mem_imageM _).trans (hy b).symm,
       fun heq b => by rw [← heq]; exact mem_imageM _⟩
  have hpiece_def : DefFn1 M pieceOf := by
    have h3 : Def3 M (fun s y z => z ∈ₘ y ↔ ∃ q : M, q ∈ₘ r ∧ fstM q ∈ₘ (N ⬝ₘ s) ∧
        opairM ((h ⬝ₘ opairM s (imgσ s)) ⬝ₘ fstM q) (sndM q) = z) := by
      have hr : Def3 M (fun s _ z => ∃ q : M, q ∈ₘ r ∧ fstM q ∈ₘ (N ⬝ₘ s) ∧
          opairM ((h ⬝ₘ opairM s (imgσ s)) ⬝ₘ fstM q) (sndM q) = z) := by
        -- 0=s, 1=_, 2=z, 3=q, 4=N⬝s, 5=imgσ s, 6=opair s 5, 7=h⬝6, 8=fst q, 9=7⬝8, 10=snd q
        have h11 : Definable M (fun xs : Fin 11 → M =>
            xs 3 ∈ₘ r ∧ (N ⬝ₘ xs 0) = xs 4 ∧ imgσ (xs 0) = xs 5 ∧ opairM (xs 0) (xs 5) = xs 6 ∧
            (h ⬝ₘ xs 6) = xs 7 ∧ fstM (xs 3) = xs 8 ∧ xs 8 ∈ₘ xs 4 ∧ (xs 7 ⬝ₘ xs 8) = xs 9 ∧
            sndM (xs 3) = xs 10 ∧ opairM (xs 9) (xs 10) = xs 2) :=
          ((Def1.mem_const r).reindex (fun _ : Fin 1 => 3)).and
            (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
              ((himg_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5)).and
                ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
                  (((DefFn2.fix_left defFn2_appM h).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
                    ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 8)).and
                      ((Definable.mem 8 4).and
                        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 9)).and
                          ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 10)).and
                            (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 2))))))))))
        exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h11)))))))).iff_of_equiv fun xs =>
          ⟨fun ⟨q, Ns, ts, st, hf, fq, hval, sq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
             have h1' : q ∈ₘ r := h1; have h2' : (N ⬝ₘ xs 0) = Ns := h2; have h3' : imgσ (xs 0) = ts := h3
             have h4' : opairM (xs 0) ts = st := h4; have h5' : (h ⬝ₘ st) = hf := h5
             have h6' : fstM q = fq := h6; have h7' : fq ∈ₘ Ns := h7; have h8' : (hf ⬝ₘ fq) = hval := h8
             have h9' : sndM q = sq := h9; have h10' : opairM hval sq = xs 2 := h10
             exact ⟨q, h1', by rw [h2', h6']; exact h7', by rw [h3', h4', h5', h6', h8', h9', h10']⟩,
           fun ⟨q, h1, h7, h10⟩ => ⟨q, N ⬝ₘ xs 0, imgσ (xs 0), opairM (xs 0) (imgσ (xs 0)),
             h ⬝ₘ opairM (xs 0) (imgσ (xs 0)), fstM q, (h ⬝ₘ opairM (xs 0) (imgσ (xs 0))) ⬝ₘ fstM q, sndM q,
             h1, rfl, rfl, rfl, rfl, rfl, h7, rfl, rfl, h10⟩⟩
      exact (Def3.of_def2_12 Def2.mem.swap).iff hr
    exact (Def2.all_of_def3 h3).iff_of_equiv fun s y =>
      ⟨fun hy => extM fun z => by
         dsimp only [pieceOf]; rw [mem_pushCond, hy z]
         exact ⟨fun ⟨q, hq, he⟩ => ⟨q, (mem_restrictSet.mp hq).1, (mem_restrictSet.mp hq).2, he⟩,
                fun ⟨q, h1, h2, he⟩ => ⟨q, mem_restrictSet.mpr ⟨h1, h2⟩, he⟩⟩,
       fun heq z => by
         rw [← heq]; dsimp only [pieceOf]; rw [mem_pushCond]
         exact ⟨fun ⟨q, hq, he⟩ => ⟨q, (mem_restrictSet.mp hq).1, (mem_restrictSet.mp hq).2, he⟩,
                fun ⟨q, h1, h2, he⟩ => ⟨q, mem_restrictSet.mpr ⟨h1, h2⟩, he⟩⟩⟩
  let F := imageM (subLe2M w₁) hpiece_def
  have hpiece_mem : ∀ s : M, s ∈ₘ subLe2M w₁ → pieceOf s ∈ₘ (iterPseq Q ⬝ₘ β) := fun s hs => by
    have hs_ω := subLe2M_mono hw₁_sub hs
    have hts := hImg_sub s hs
    have hts_ω := subLe2M_mono hw₂_sub hts.1
    have hr_s : restrictSet r (N ⬝ₘ s) ∈ₘ (iterPseq Q ⬝ₘ β) := hrest_cl s hs_ω r hr
    exact hpush_cl s (imgσ s) hs_ω hts_ω hts.2 _ hr_s (by rw [domM_restrictSet hrf]; exact fun z hz => (mem_interM.mp hz).2)
  have hF_sub : F ⊆ₘ (iterPseq Q ⬝ₘ β) := fun p hp => by
    rcases (mem_imageM hpiece_def).mp hp with ⟨s, hs, rfl⟩; exact hpiece_mem s hs
  have hF_ran : ∀ s : M, s ∈ₘ subLe2M w₁ → pieceOf s ∈ₘ F := fun s hs => (mem_imageM hpiece_def).mpr ⟨s, hs, rfl⟩
  have hF_fin : IsFiniteM F :=
    isFiniteM_of_cardLeM (cardLeM_of_surj (isFuncM_mkFuncM hpiece_def hF_ran) fun p hp => by
      rcases (mem_imageM hpiece_def).mp hp with ⟨s, hs, rfl⟩; exact ⟨s, hs, appM_mkFuncM hpiece_def hF_ran hs⟩)
      (isFiniteM_subLe2M (mem_finSubM.mp hw₁).2)
  -- Check pairwise agreement of all `pieceOf s₁`, `pieceOf s₂` on shared coordinates `γ`!
  have hpiece_agree : ∀ s₁ s₂ : M, s₁ ∈ₘ subLe2M w₁ → s₂ ∈ₘ subLe2M w₁ →
      ∀ γ : M, γ ∈ₘ domM (pieceOf s₁) → γ ∈ₘ domM (pieceOf s₂) → (pieceOf s₁ ⬝ₘ γ) = (pieceOf s₂ ⬝ₘ γ) := by
    intro s₁ s₂ hs₁ hs₂ γ hγ1 hγ2
    have h1_ω := subLe2M_mono hw₁_sub hs₁
    have h2_ω := subLe2M_mono hw₁_sub hs₂
    have ht1 := hImg_sub s₁ hs₁
    have ht2 := hImg_sub s₂ hs₂
    have ht1_ω := subLe2M_mono hw₂_sub ht1.1
    have ht2_ω := subLe2M_mono hw₂_sub ht2.1
    have hbij1 := (hh_bij s₁ (imgσ s₁) h1_ω ht1_ω ht1.2).1
    have hbij2 := (hh_bij s₂ (imgσ s₂) h2_ω ht2_ω ht2.2).1
    have hdom1 : domM (restrictSet r (N ⬝ₘ s₁)) ⊆ₘ (N ⬝ₘ s₁) := by rw [domM_restrictSet hrf]; exact fun z hz => (mem_interM.mp hz).2
    have hdom2 : domM (restrictSet r (N ⬝ₘ s₂)) ⊆ₘ (N ⬝ₘ s₂) := by rw [domM_restrictSet hrf]; exact fun z hz => (mem_interM.mp hz).2
    rcases (domM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij1.1 hdom1 γ).mp hγ1 with ⟨a₁, ha₁, hfa₁⟩
    rcases (domM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij2.1 hdom2 γ).mp hγ2 with ⟨a₂, ha₂, hfa₂⟩
    have hγ_t1 : γ ∈ₘ (N ⬝ₘ imgσ s₁) := hfa₁ ▸ appM_mem hbij1.1.1 (hdom1 a₁ ha₁)
    have hγ_t2 : γ ∈ₘ (N ⬝ₘ imgσ s₂) := hfa₂ ▸ appM_mem hbij2.1.1 (hdom2 a₂ ha₂)
    -- `γ ∈ N_{imgσ s₁} ∩ N_{imgσ s₂} = N_{imgσ (s₁ ∩ s₂)}`!
    let u := s₁ ∩ₘ s₂
    have hu : u ∈ₘ subLe2M w₁ := interM_mem_subLe2M hs₁ hs₂
    have hu_ω := subLe2M_mono hw₁_sub hu
    have htu := hImg_sub u hu
    have htu_ω := subLe2M_mono hw₂_sub htu.1
    have hbiju := (hh_bij u (imgσ u) hu_ω htu_ω htu.2).1
    have hγ_tu : γ ∈ₘ (N ⬝ₘ imgσ u) := by
      have : γ ∈ₘ ((N ⬝ₘ imgσ s₁) ∩ₘ (N ⬝ₘ imgσ s₂)) := mem_interM.mpr ⟨hγ_t1, hγ_t2⟩
      rwa [hN_inter _ _ ht1_ω ht2_ω, hImg_inter s₁ s₂ hs₁ hs₂] at this
    obtain ⟨a₀, ha₀, hfa₀⟩ := hbiju.2 γ hγ_tu
    have ha₀_eq1 : a₀ = a₁ := by
      have h1 := hAgree_sub u s₁ hu hs₁ (fun z hz => (mem_interM.mp hz).1) a₀ ha₀
      have ha₀_s1 : a₀ ∈ₘ (N ⬝ₘ s₁) := by
        have hsub : (N ⬝ₘ u) ⊆ₘ (N ⬝ₘ s₁) := by rw [← hN_inter s₁ s₂ h1_ω h2_ω]; exact fun z hz => (mem_interM.mp hz).1
        exact hsub a₀ ha₀
      exact hbij1.1.2 a₀ ha₀_s1 a₁ (hdom1 a₁ ha₁) (h1.trans (hfa₀.trans hfa₁.symm))
    have ha₀_eq2 : a₀ = a₂ := by
      have h2 := hAgree_sub u s₂ hu hs₂ (fun z hz => (mem_interM.mp hz).2) a₀ ha₀
      have ha₀_s2 : a₀ ∈ₘ (N ⬝ₘ s₂) := by
        have hsub : (N ⬝ₘ u) ⊆ₘ (N ⬝ₘ s₂) := by rw [← hN_inter s₁ s₂ h1_ω h2_ω]; exact fun z hz => (mem_interM.mp hz).2
        exact hsub a₀ ha₀
      exact hbij2.1.2 a₀ ha₀_s2 a₂ (hdom2 a₂ ha₂) (h2.trans (hfa₀.trans hfa₂.symm))
    have ha12 : a₁ = a₂ := ha₀_eq1.symm.trans ha₀_eq2
    have hNt1_β : (N ⬝ₘ imgσ s₁) ⊆ₘ β := mem_powersetM.mp (appM_mem hN_fn ht1_ω)
    have hNt2_β : (N ⬝ₘ imgσ s₂) ⊆ₘ β := mem_powersetM.mp (appM_mem hN_fn ht2_ω)
    rw [← hfa₁, appM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij1.1 hdom1 hNt1_β ha₁,
        hfa₁, ← hfa₂, appM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij2.1 hdom2 hNt2_β ha₂]
    rw [domM_restrictSet hrf] at ha₁ ha₂
    rw [appM_restrictSet hrf (mem_interM.mp ha₁).1 (mem_interM.mp ha₁).2,
        appM_restrictSet hrf (mem_interM.mp ha₂).1 (mem_interM.mp ha₂).2, ha12]
  have hcomp : ∀ p₁ p₂ : M, p₁ ∈ₘ F → p₂ ∈ₘ F → ∀ γ : M, γ ∈ₘ domM p₁ → γ ∈ₘ domM p₂ →
      (p₁ ⬝ₘ γ) ⊆ₘ (p₂ ⬝ₘ γ) ∨ (p₂ ⬝ₘ γ) ⊆ₘ (p₁ ⬝ₘ γ) := fun p₁ p₂ h1 h2 γ hγ1 hγ2 => by
    rcases (mem_imageM hpiece_def).mp h1 with ⟨s₁, hs₁, rfl⟩
    rcases (mem_imageM hpiece_def).mp h2 with ⟨s₂, hs₂, rfl⟩
    rw [hpiece_agree s₁ s₂ hs₁ hs₂ γ hγ1 hγ2]; exact Or.inl (subM_refl _)
  obtain ⟨hr'P, hr'_ge⟩ := unionFinConds_mem_iter hQ hβ_s hF_sub hF_fin hcomp
  have hF_pf : F ⊆ₘ finPartFunsM β := fun p hp => ((hQ.2.2.2.2.2 β hβ_s p).mp (hF_sub p hp)).1
  obtain ⟨hr'f, hr'dom, hr'max, _⟩ := unionFinConds_spec hF_pf hF_fin hcomp
  set r' := unionFinConds F
  refine ⟨r', hr'P, fun γ hγ => ?_, fun s hs => ?_⟩
  · rw [hr'dom] at hγ
    rcases mem_sUnionM.mp hγ with ⟨A, hA, hγA⟩
    rcases (mem_imageM defFn1_domM).mp hA with ⟨p, hpF, rfl⟩
    rcases (mem_imageM hpiece_def).mp hpF with ⟨s, hs, rfl⟩
    have hs_ω := subLe2M_mono hw₁_sub hs
    have hts := hImg_sub s hs
    have hts_ω := subLe2M_mono hw₂_sub hts.1
    have hbij := (hh_bij s (imgσ s) hs_ω hts_ω hts.2).1
    have hdom : domM (restrictSet r (N ⬝ₘ s)) ⊆ₘ (N ⬝ₘ s) := by rw [domM_restrictSet hrf]; exact fun z hz => (mem_interM.mp hz).2
    exact mem_Mset.mpr ⟨imgσ s, hts.1, domM_pushCond_sub (restrictSet_mem_finPartFunsM hrf) hbij.1 hdom γ hγA⟩
  · -- Show `restrictSet r' (N ⬝ₘ imgσ s) = pieceOf s`!
    have hs_ω := subLe2M_mono hw₁_sub hs
    have hts := hImg_sub s hs
    have hts_ω := subLe2M_mono hw₂_sub hts.1
    have hbij := (hh_bij s (imgσ s) hs_ω hts_ω hts.2).1
    have hdom : domM (restrictSet r (N ⬝ₘ s)) ⊆ₘ (N ⬝ₘ s) := by rw [domM_restrictSet hrf]; exact fun z hz => (mem_interM.mp hz).2
    have hps_pf : pieceOf s ∈ₘ finPartFunsM β := hF_pf _ (hF_ran s hs)
    have hge_s : pleIter r' (pieceOf s) := hr'_ge _ (hF_ran s hs)
    apply finPartFunsM_ext (restrictSet_mem_finPartFunsM hr'f) hps_pf
    · rw [domM_restrictSet hr'f]
      apply extM; intro γ; rw [mem_interM]
      constructor
      · rintro ⟨hγr', hγts⟩
        obtain ⟨p, hpF, hγp, _⟩ := hr'max γ hγr'
        rcases (mem_imageM hpiece_def).mp hpF with ⟨s₂, hs₂, rfl⟩
        have hs₂_ω := subLe2M_mono hw₁_sub hs₂
        have hts₂ := hImg_sub s₂ hs₂
        have hts₂_ω := subLe2M_mono hw₂_sub hts₂.1
        have hbij₂ := (hh_bij s₂ (imgσ s₂) hs₂_ω hts₂_ω hts₂.2).1
        have hdom₂ : domM (restrictSet r (N ⬝ₘ s₂)) ⊆ₘ (N ⬝ₘ s₂) := by rw [domM_restrictSet hrf]; exact fun z hz => (mem_interM.mp hz).2
        rcases (domM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij₂.1 hdom₂ γ).mp hγp with ⟨a₂, ha₂, hfa₂⟩
        have hγ_ts₂ : γ ∈ₘ (N ⬝ₘ imgσ s₂) := hfa₂ ▸ appM_mem hbij₂.1.1 (hdom₂ a₂ ha₂)
        let u := s ∩ₘ s₂
        have hu : u ∈ₘ subLe2M w₁ := interM_mem_subLe2M hs hs₂
        have hu_ω := subLe2M_mono hw₁_sub hu
        have htu := hImg_sub u hu
        have htu_ω := subLe2M_mono hw₂_sub htu.1
        have hbiju := (hh_bij u (imgσ u) hu_ω htu_ω htu.2).1
        have hγ_tu : γ ∈ₘ (N ⬝ₘ imgσ u) := by
          have : γ ∈ₘ ((N ⬝ₘ imgσ s) ∩ₘ (N ⬝ₘ imgσ s₂)) := mem_interM.mpr ⟨hγts, hγ_ts₂⟩
          rwa [hN_inter _ _ hts_ω hts₂_ω, hImg_inter s s₂ hs hs₂] at this
        obtain ⟨a₀, ha₀, hfa₀⟩ := hbiju.2 γ hγ_tu
        have ha₀_eq : a₀ = a₂ := by
          have h2 := hAgree_sub u s₂ hu hs₂ (fun z hz => (mem_interM.mp hz).2) a₀ ha₀
          have ha₀_s₂ : a₀ ∈ₘ (N ⬝ₘ s₂) := by
            have hsub : (N ⬝ₘ u) ⊆ₘ (N ⬝ₘ s₂) := by rw [← hN_inter s s₂ hs_ω hs₂_ω]; exact fun z hz => (mem_interM.mp hz).2
            exact hsub a₀ ha₀
          exact hbij₂.1.2 a₀ ha₀_s₂ a₂ (hdom₂ a₂ ha₂) (h2.trans (hfa₀.trans hfa₂.symm))
        have ha₀_s : a₀ ∈ₘ (N ⬝ₘ s) := by
          have hsub : (N ⬝ₘ u) ⊆ₘ (N ⬝ₘ s) := by rw [← hN_inter s s₂ hs_ω hs₂_ω]; exact fun z hz => (mem_interM.mp hz).1
          exact hsub a₀ ha₀
        rw [domM_restrictSet hrf] at ha₂
        refine (domM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij.1 hdom γ).mpr ⟨a₀, ?_, ?_⟩
        · rw [domM_restrictSet hrf]; exact mem_interM.mpr ⟨ha₀_eq ▸ (mem_interM.mp ha₂).1, ha₀_s⟩
        · exact (hAgree_sub u s hu hs (fun z hz => (mem_interM.mp hz).1) a₀ ha₀).trans hfa₀
      · intro hγs
        exact ⟨hge_s.1 γ hγs, domM_pushCond_sub (restrictSet_mem_finPartFunsM hrf) hbij.1 hdom γ hγs⟩
    · intro γ hγ
      rw [domM_restrictSet hr'f] at hγ
      rcases mem_interM.mp hγ with ⟨hγr', hγts⟩
      rw [appM_restrictSet hr'f hγr' hγts]
      obtain ⟨p, hpF, hγp, hpeq⟩ := hr'max γ hγr'
      rcases (mem_imageM hpiece_def).mp hpF with ⟨s₂, hs₂, rfl⟩
      have hγs : γ ∈ₘ domM (pieceOf s) := by
        -- Same membership proof as above:
        have hs₂_ω := subLe2M_mono hw₁_sub hs₂
        have hts₂ := hImg_sub s₂ hs₂
        have hts₂_ω := subLe2M_mono hw₂_sub hts₂.1
        have hbij₂ := (hh_bij s₂ (imgσ s₂) hs₂_ω hts₂_ω hts₂.2).1
        have hdom₂ : domM (restrictSet r (N ⬝ₘ s₂)) ⊆ₘ (N ⬝ₘ s₂) := by rw [domM_restrictSet hrf]; exact fun z hz => (mem_interM.mp hz).2
        rcases (domM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij₂.1 hdom₂ γ).mp hγp with ⟨a₂, ha₂, hfa₂⟩
        have hγ_ts₂ : γ ∈ₘ (N ⬝ₘ imgσ s₂) := hfa₂ ▸ appM_mem hbij₂.1.1 (hdom₂ a₂ ha₂)
        let u := s ∩ₘ s₂
        have hu : u ∈ₘ subLe2M w₁ := interM_mem_subLe2M hs hs₂
        have hu_ω := subLe2M_mono hw₁_sub hu
        have htu := hImg_sub u hu
        have htu_ω := subLe2M_mono hw₂_sub htu.1
        have hbiju := (hh_bij u (imgσ u) hu_ω htu_ω htu.2).1
        have hγ_tu : γ ∈ₘ (N ⬝ₘ imgσ u) := by
          have : γ ∈ₘ ((N ⬝ₘ imgσ s) ∩ₘ (N ⬝ₘ imgσ s₂)) := mem_interM.mpr ⟨hγts, hγ_ts₂⟩
          rwa [hN_inter _ _ hts_ω hts₂_ω, hImg_inter s s₂ hs hs₂] at this
        obtain ⟨a₀, ha₀, hfa₀⟩ := hbiju.2 γ hγ_tu
        have ha₀_eq : a₀ = a₂ := by
          have h2 := hAgree_sub u s₂ hu hs₂ (fun z hz => (mem_interM.mp hz).2) a₀ ha₀
          have ha₀_s₂ : a₀ ∈ₘ (N ⬝ₘ s₂) := by
            have hsub : (N ⬝ₘ u) ⊆ₘ (N ⬝ₘ s₂) := by rw [← hN_inter s s₂ hs_ω hs₂_ω]; exact fun z hz => (mem_interM.mp hz).2
            exact hsub a₀ ha₀
          exact hbij₂.1.2 a₀ ha₀_s₂ a₂ (hdom₂ a₂ ha₂) (h2.trans (hfa₀.trans hfa₂.symm))
        have ha₀_s : a₀ ∈ₘ (N ⬝ₘ s) := by
          have hsub : (N ⬝ₘ u) ⊆ₘ (N ⬝ₘ s) := by rw [← hN_inter s s₂ hs_ω hs₂_ω]; exact fun z hz => (mem_interM.mp hz).1
          exact hsub a₀ ha₀
        rw [domM_restrictSet hrf] at ha₂
        refine (domM_pushCond (restrictSet_mem_finPartFunsM hrf) hbij.1 hdom γ).mpr ⟨a₀, ?_, ?_⟩
        · rw [domM_restrictSet hrf]; exact mem_interM.mpr ⟨ha₀_eq ▸ (mem_interM.mp ha₂).1, ha₀_s⟩
        · exact (hAgree_sub u s hu hs (fun z hz => (mem_interM.mp hz).1) a₀ ha₀).trans hfa₀
      exact hpeq.trans (hpiece_agree s₂ s hs₂ hs γ hγp hγs)

end Shelah88

end Erdos474
