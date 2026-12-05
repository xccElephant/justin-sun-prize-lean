/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Prikry.Prikry

/-!
# Levy Collapse and Full-Support Levy Collapse Product (Koepke §4.1)

Inside any model `M ⊨ ZFC`:

1. **Single Levy collapse `levyColPoset lam μ : ForcingPoset M`** for regular `lam` and strongly
   inaccessible `μ` (`lam ∈ₘ μ`): bounded-domain functions `p : μ ×ₘ lam ⇀ μ` with `|domM p| < lam` and
   `p(α, ξ) < α` (for `α > 0`, and `p(0, ξ) = 0`), ordered by reverse inclusion.
   - `levyCol_isClosed`: `IsKappaClosedM (levyColPoset lam μ) lam`.
   - `levyCol_isMuCC`: `IsKappaCCM (levyColPoset lam μ) μ` (via Kunen's `lam`-stage closure argument).
   - `levyCol_cardLt_inacc`: if `μ ∈ₘ ν` with `ν` strongly inaccessible, `CardLtM (levyColPoset lam μ).P ν`.
   - `prod_small_cc`: product of a `< μ`-sized poset and a `μ`-c.c. poset is `μ`-c.c.
2. **Full-support Levy collapse product `levyProdPoset κ_seq : ForcingPoset M`** for a strictly
   increasing sequence `κ_seq : ωₘ → M` of strongly inaccessible cardinals `> ω₁` (`IsInaccSeqM κ_seq`):
   `∏_{i ∈ₘ ωₘ} Col(λ_i, <κ_i)` where `λ_0 = ω₁` and `λ_{i+1} = κ_i⁺`.
   - `levyProd_isOmega1Closed`: `IsKappaClosedM (levyProdPoset κ_seq) (succCardM (omegaM M))`.
   - `levyProd_factor_iso i`: `ForcingPosetIso (levyProdPoset κ_seq) (prodPoset (levyHeadPoset κ_seq i) (levyTailPoset κ_seq i))`.
   - `levyHead_isKappaICC i`: `IsKappaCCM (levyHeadPoset κ_seq i) (κ_seq ⬝ₘ i)`.
   - `levyTail_isKappaISuccClosed i`: `IsKappaClosedM (levyTailPoset κ_seq i) (succCardM (κ_seq ⬝ₘ i))`.
3. **Cardinal Structure in `M₂ := ForcingExt (levyProdPoset κ_seq) hG₂`**:
   - `levyProd_preserves_omega1`, `levyProd_preserves_kappa_i`, `levyProd_preserves_kappa_i_succ`.
   - `levyProd_collapses_between`: every ordinal strictly between `λ_i` and `κ_i` is collapsed.
   - **`levyProd_aleph_values`**: in `M₂`, `alephSeqM M₂ ⬝ₘ (2i + 2) = embedG (κ_seq ⬝ₘ i)`,
     `alephSeqM M₂ ⬝ₘ (2i + 3) = embedG (succCardM (κ_seq ⬝ₘ i))`, and
     `alephOmegaM M₂ = embedG (sUnionM (ranM κ_seq))`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Cardinal-Size Helpers for Regular & Strongly Inaccessible Cardinals -/

/-- A union of `< μ` sets each of size `< μ` has size `< μ` when `μ` is a regular cardinal. -/
lemma cardLtM_sUnion_of_regular {μ I : M} (hμ : IsRegularCardM μ)
    (hI : CardLtM I μ) (hmem : ∀ X : M, X ∈ₘ I → CardLtM X μ) :
    CardLtM (sUnionM I) μ := by
  have hI_lt : cardM I ∈ₘ μ := by rw [← cardM_eq_self hμ.1.1]; exact cardM_lt_iff.mpr hI
  obtain ⟨eI, heI⟩ := cardM_cardEq I
  -- `i ↦ cardM (eI ⬝ₘ i)` maps `cardM I → μ`, so by regularity of `μ` it is bounded by some `δ ∈ₘ μ`!
  let cFn : M → M := fun i => cardM (eI ⬝ₘ i)
  have hcFn_def : DefFn1 M cFn := DefFn1.comp (DefFn2.fix_left defFn2_appM eI) defFn1_cardM
  have hcFn_lt : ∀ i : M, i ∈ₘ cardM I → cFn i ∈ₘ μ := fun i hi => by
    rw [← cardM_eq_self hμ.1.1]; exact cardM_lt_iff.mpr (hmem _ (appM_mem heI.1.1 hi))
  obtain ⟨δ, hδμ, hδbd⟩ := hμ.2 (cardM I) (mkFuncM (cardM I) hcFn_def) hI_lt (isFuncM_mkFuncM hcFn_def hcFn_lt)
  -- Take `θ := max(cardM I, δ, ωₘ) < μ` if `ωₘ < μ`, or handle `μ = ωₘ` directly!
  by_cases hωμ : omegaM M ∈ₘ μ
  · -- Pick an infinite cardinal `θ ∈ₘ μ` with `cardM I ⊆ₘ θ` and `δ ⊆ₘ θ`:
    -- Specifically `θ := succCardM (cardM (cardM I ∪ₘ δ ∪ₘ omegaM M))`? No, `μ` might not be a limit cardinal (`μ` is only regular)!
    -- Simply take `θ := max(cardM I, cardM δ, omegaM M)`!
    have hδ_lt : cardM δ ∈ₘ μ := by
      have hsub : cardM δ ⊆ₘ δ := cardM_sub_ord (isOrdinalM_mem hμ.1.1.1 hδμ)
      rcases (ord_sub_iff (cardM_isCardinal δ).1 (isOrdinalM_mem hμ.1.1.1 hδμ)).mp hsub with h | h
      · exact hμ.1.1.1.1 δ hδμ _ h
      · rw [h]; exact hδμ
    have hex_θ : ∃ θ : M, IsInfCardinalM θ ∧ θ ∈ₘ μ ∧ CardLeM I θ ∧ ∀ X : M, X ∈ₘ I → CardLeM X θ := by
      have h1 : CardLeM I (cardM I) := cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq I))
      have h2 : ∀ X : M, X ∈ₘ I → CardLeM X δ := fun X hX => by
        obtain ⟨i, hi, heq⟩ := heI.2 X hX
        have hlt : cardM X ∈ₘ δ := by
          have h := hδbd i hi
          rw [appM_mkFuncM hcFn_def hcFn_lt hi] at h
          dsimp only [cFn] at h; rwa [heq] at h
        exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)))
          (cardLeM_of_subM ((isOrdinalM_mem hμ.1.1.1 hδμ).1 _ hlt))
      have h2' : ∀ X : M, X ∈ₘ I → CardLeM X (cardM δ) := fun X hX =>
        cardLeM_trans (h2 X hX) (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq δ)))
      have hIord := (cardM_isCardinal I).1
      have hδord := (cardM_isCardinal δ).1
      by_cases hIδ : cardM I ⊆ₘ cardM δ
      · by_cases hδω : cardM δ ⊆ₘ omegaM M
        · exact ⟨omegaM M, ⟨omegaM_isCardinal, subM_refl _⟩, hωμ,
            cardLeM_trans h1 (cardLeM_of_subM (subM_trans hIδ hδω)),
            fun X hX => cardLeM_trans (h2' X hX) (cardLeM_of_subM hδω)⟩
        · have hωδ : omegaM M ⊆ₘ cardM δ := by
            rcases ord_trichotomy omegaM_isOrdinal hδord with h | h | h
            · exact hδord.1 _ h
            · rw [h]; exact subM_refl _
            · exact (hδω (omegaM_isOrdinal.1 _ h)).elim
          exact ⟨cardM δ, ⟨cardM_isCardinal δ, hωδ⟩, hδ_lt,
            cardLeM_trans h1 (cardLeM_of_subM hIδ), h2'⟩
      · have hδI : cardM δ ⊆ₘ cardM I := by
          rcases ord_trichotomy hIord hδord with h | h | h
          · exact (hIδ (hδord.1 _ h)).elim
          · rw [h]; exact subM_refl _
          · exact hIord.1 _ h
        by_cases hIω : cardM I ⊆ₘ omegaM M
        · exact ⟨omegaM M, ⟨omegaM_isCardinal, subM_refl _⟩, hωμ,
            cardLeM_trans h1 (cardLeM_of_subM hIω),
            fun X hX => cardLeM_trans (h2' X hX) (cardLeM_of_subM (subM_trans hδI hIω))⟩
        · have hωI : omegaM M ⊆ₘ cardM I := by
            rcases ord_trichotomy omegaM_isOrdinal hIord with h | h | h
            · exact hIord.1 _ h
            · rw [h]; exact subM_refl _
            · exact (hIω (omegaM_isOrdinal.1 _ h)).elim
          exact ⟨cardM I, ⟨cardM_isCardinal I, hωI⟩, hI_lt, h1,
            fun X hX => cardLeM_trans (h2' X hX) (cardLeM_of_subM hδI)⟩
    obtain ⟨θ, hθinf, hθμ, hIθ, hXθ⟩ := hex_θ
    exact cardLtM_of_le_cardLtM hμ.1 (cardLeM_sUnion hθinf hIθ hXθ) (cardLtM_of_mem_cardinal hμ.1 hθμ)
  · -- Case `μ = omegaM M`: `I` is finite and every `X ∈ₘ I` is finite, so `sUnionM I` is finite!
    have hμeq : μ = omegaM M := by
      rcases ord_trichotomy omegaM_isOrdinal hμ.1.1.1 with h | h | h
      · exact (hωμ h).elim
      · exact h.symm
      · exact (mem_irreflM _ (hμ.1.2 μ h)).elim
    subst hμeq
    have hIfin : IsFiniteM I := isFiniteM_iff_cardM_mem_omegaM.mpr hI_lt
    have hXfin : ∀ X : M, X ∈ₘ I → IsFiniteM X := fun X hX =>
      isFiniteM_iff_cardM_mem_omegaM.mpr (by rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_lt_iff.mpr (hmem X hX))
    exact cardM_lt_iff.mp (by rw [cardM_eq_self omegaM_isCardinal]; exact isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_sUnion_fin hIfin hXfin))

/-- Monotonicity of `IsKappaClosedM` in `κ`: if `ℙ` is `κ₂`-closed and `κ₁ ⊆ₘ κ₂` with `κ₁` an
infinite cardinal, then `ℙ` is `κ₁`-closed. -/
lemma isKappaClosedM_mono {ℙ : ForcingPoset M} {κ₁ κ₂ : M}
    (hcl : IsKappaClosedM ℙ κ₂) (hκ₁ : IsInfCardinalM κ₁) (hle : κ₁ ⊆ₘ κ₂) :
    IsKappaClosedM ℙ κ₁ :=
  ⟨hκ₁, fun γ f hγord hγ hf hdec => hcl.2 γ f hγord (hle γ hγ) hf hdec⟩

/-- Every cardinal `< ν` has successor cardinal `< ν` when `ν` is strongly inaccessible. -/
lemma succCardM_mem_inacc {ν μ : M} (hν : IsStronglyInaccessibleM ν)
    (hμ_card : IsCardinalM μ) (hμν : μ ∈ₘ ν) : succCardM μ ∈ₘ ν := by
  have hsc := succCardM_spec hμ_card
  have hP_lt : cardM (powersetM μ) ∈ₘ ν := by
    rw [← cardM_eq_self hν.1.1.1]; exact cardM_lt_iff.mpr (hν.2.2 μ hμν)
  have hμ_lt_P : μ ∈ₘ cardM (powersetM μ) := by
    have h1 : cardM μ ∈ₘ cardM (powersetM μ) := cardM_lt_iff.mpr (cardLtM_powerset μ)
    rwa [cardM_eq_self hμ_card] at h1
  rcases ord_trichotomy hsc.1.1 hν.1.1.1.1 with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hsub := hsc.2.2.2 _ (heq.symm ▸ hP_lt) (cardM_isCardinal _)
    exact mem_irreflM _ (hsub _ hμ_lt_P)
  · exfalso
    have hsub := hsc.2.2.2 ν hgt hν.1.1.1
    exact mem_irreflM _ (hsub _ hμν)

/-- Any set of size `< ν` has powerset of size `< ν` when `ν` is strongly inaccessible. -/
lemma cardLtM_powerset_inacc {ν X : M} (hν : IsStronglyInaccessibleM ν) (hX : CardLtM X ν) :
    CardLtM (powersetM X) ν := by
  have hXc : cardM X ∈ₘ ν := by rw [← cardM_eq_self hν.1.1.1]; exact cardM_lt_iff.mpr hX
  obtain ⟨e, he⟩ := cardM_cardEq X
  -- Map `S ⊆ₘ X` injectively to `{i ∈ₘ cardM X | e ⬝ₘ i ∈ₘ S} ⊆ₘ cardM X`!
  let Φ : M → M := fun S => sepM (cardM X) (Def1.comp_fn (DefFn2.fix_left defFn2_appM e) (Def1.mem_const S))
  have hΦ_def : DefFn1 M Φ := by
    have h3 : Def3 M (fun S T i => i ∈ₘ T ↔ i ∈ₘ cardM X ∧ (e ⬝ₘ i) ∈ₘ S) := by
      have hem : Def3 M (fun S _ i => (e ⬝ₘ i) ∈ₘ S) := by
        have h4 : Definable M (fun xs : Fin 4 → M => (e ⬝ₘ xs 2) = xs 3 ∧ xs 3 ∈ₘ xs 0) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) (DefFn2.fix_left defFn2_appM e))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem))
        exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const (cardM X))).and hem)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun S T =>
      ⟨fun h => extM fun i => (mem_sepM _).trans (h i).symm, fun h i => by rw [← h]; exact mem_sepM _⟩
  have hle : CardLeM (powersetM X) (powersetM (cardM X)) := by
    refine ⟨mkFuncM (powersetM X) hΦ_def, isFuncM_mkFuncM hΦ_def fun _ _ => mem_powersetM.mpr (sepM_sub _),
      fun S₁ hS₁ S₂ hS₂ heq => ?_⟩
    rw [appM_mkFuncM hΦ_def (fun _ _ => mem_powersetM.mpr (sepM_sub _)) hS₁,
        appM_mkFuncM hΦ_def (fun _ _ => mem_powersetM.mpr (sepM_sub _)) hS₂] at heq
    apply extM; intro x
    by_cases hxX : x ∈ₘ X
    · obtain ⟨i, hi, rfl⟩ := he.2 x hxX
      have h1 : i ∈ₘ Φ S₁ ↔ i ∈ₘ Φ S₂ := by rw [heq]
      simp only [Φ, mem_sepM, hi, true_and] at h1
      exact h1
    · exact ⟨fun h => (hxX (mem_powersetM.mp hS₁ x h)).elim, fun h => (hxX (mem_powersetM.mp hS₂ x h)).elim⟩
  exact cardLtM_of_le_cardLtM hν.1.1 hle (hν.2.2 (cardM X) hXc)

/-- Product of a `< μ`-sized poset and a `μ`-c.c. poset is `μ`-c.c. when `μ` is regular! -/
lemma prod_small_cc {ℙ ℚ : ForcingPoset M} {μ : M} (hμ : IsRegularCardM μ)
    (hP_small : CardLtM ℙ.P μ) (hQ_cc : IsKappaCCM ℚ μ) :
    IsKappaCCM (prodPoset ℙ ℚ) μ := by
  refine ⟨hμ.1, fun A hA => ?_⟩
  -- For each `p ∈ₘ ℙ.P`, `A_p := {q ∈ₘ ℚ.P | opairM p q ∈ₘ A}` is an antichain in `ℚ`, hence `< μ`!
  let slice : M → M := fun p => sepM ℚ.P (Def1.comp_fn (DefFn2.fix_left defFn2_opairM p) (Def1.mem_const A))
  have hslice_def : DefFn1 M slice := by
    have h3 : Def3 M (fun p S q => q ∈ₘ S ↔ q ∈ₘ ℚ.P ∧ opairM p q ∈ₘ A) := by
      have hop : Def3 M (fun p _ q => opairM p q ∈ₘ A) := by
        have h4 : Definable M (fun xs : Fin 4 → M => opairM (xs 0) (xs 2) = xs 3 ∧ xs 3 ∈ₘ A) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 3]) defFn2_opairM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const A)))
        exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const ℚ.P)).and hop)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun p S =>
      ⟨fun h => extM fun q => (mem_sepM _).trans (h q).symm, fun h q => by rw [← h]; exact mem_sepM _⟩
  let fiber : M → M := fun p => singM p ×ₘ slice p
  have hfiber_def : DefFn1 M fiber := defFn1_comp_pair defFn1_singM hslice_def defFn2_prodM
  obtain ⟨Fcol, hFcol_mem⟩ := image_exists hfiber_def ℙ.P
  have hA_sub_U : A ⊆ₘ sUnionM Fcol := fun x hxA => by
    rcases mem_prodM.mp (hA.1 x hxA) with ⟨p, hp, q, hq, rfl⟩
    exact mem_sUnionM.mpr ⟨fiber p, (hFcol_mem _).mpr ⟨p, hp, rfl⟩,
      mem_prodM.mpr ⟨p, mem_singM.mpr rfl, q, (mem_sepM _).mpr ⟨hq, hxA⟩, rfl⟩⟩
  have hFcol_lt : CardLtM Fcol μ := cardLtM_of_le_cardLtM hμ.1 (cardLeM_imageM hfiber_def hFcol_mem) hP_small
  have hmem_lt : ∀ X : M, X ∈ₘ Fcol → CardLtM X μ := fun X hX => by
    rcases (hFcol_mem X).mp hX with ⟨p, hp, rfl⟩
    have hanti : IsAntichainM ℚ (slice p) := by
      refine ⟨sepM_sub _, fun q₁ q₂ hq₁ hq₂ hne ⟨r, hr, hr₁, hr₂⟩ => ?_⟩
      obtain ⟨hq₁Q, h1A⟩ := (mem_sepM _).mp hq₁
      obtain ⟨hq₂Q, h2A⟩ := (mem_sepM _).mp hq₂
      have hne' : opairM p q₁ ≠ opairM p q₂ := fun h => hne (opairM_inj h).2
      refine hA.2 _ _ h1A h2A hne' ⟨opairM p r, mem_prodM.mpr ⟨p, hp, r, hr, rfl⟩, ?_, ?_⟩
      · exact ple_prodPoset_iff.mpr ⟨ple_refl ℙ hp, hr₁⟩
      · exact ple_prodPoset_iff.mpr ⟨ple_refl ℙ hp, hr₂⟩
    have hsl_lt : CardLtM (slice p) μ := hQ_cc.2 (slice p) hanti
    have hfib_le : CardLeM (fiber p) (slice p) := by
      refine ⟨mkFuncM (fiber p) defFn1_sndM, isFuncM_mkFuncM defFn1_sndM fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩
      · rcases mem_prodM.mp hz with ⟨_, _, q, hq, rfl⟩; rw [sndM_opairM]; exact hq
      · rcases mem_prodM.mp hz₁ with ⟨p₁, hp₁, q₁, hq₁, rfl⟩
        rcases mem_prodM.mp hz₂ with ⟨p₂, hp₂, q₂, hq₂, rfl⟩
        rw [appM_mkFuncM defFn1_sndM (fun z hz => by rcases mem_prodM.mp hz with ⟨_, _, q, hq, rfl⟩; rw [sndM_opairM]; exact hq) hz₁,
            appM_mkFuncM defFn1_sndM (fun z hz => by rcases mem_prodM.mp hz with ⟨_, _, q, hq, rfl⟩; rw [sndM_opairM]; exact hq) hz₂,
            sndM_opairM, sndM_opairM] at heq
        rw [mem_singM.mp hp₁, mem_singM.mp hp₂, heq]
    exact cardLtM_of_le_cardLtM hμ.1 hfib_le hsl_lt
  exact cardLtM_of_le_cardLtM hμ.1 (cardLeM_of_subM hA_sub_U) (cardLtM_sUnion_of_regular hμ hFcol_lt hmem_lt)

/-! ### 1. Single Levy Collapse `levyColPoset lam μ` -/

/-- Predicate for conditions in the Levy collapse `Col(lam, <μ)`:
bounded-domain functions `p : μ ×ₘ lam ⇀ μ` with `|domM p| < lam` and `p(α, ξ) < α` (for `α > 0`,
or `p(0, ξ) = 0`). -/
def IsLevyCond (lam μ p : M) : Prop :=
  IsFuncM p (domM p) μ ∧ domM p ⊆ₘ (μ ×ₘ lam) ∧ CardLtM (domM p) lam ∧
    ∀ α ξ : M, opairM α ξ ∈ₘ domM p →
      (α = emptyM M ∧ (p ⬝ₘ opairM α ξ) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (p ⬝ₘ opairM α ξ) ∈ₘ α)

lemma def1_isLevyCond (lam μ : M) : Def1 M (IsLevyCond lam μ) := by
  have h1 : Def1 M (fun p => IsFuncM p (domM p) μ) := by
    have h2 : Definable M (fun xs : Fin 2 → M => domM (xs 0) = xs 1 ∧ IsFuncM (xs 0) (xs 1) μ) :=
      defFn1_domM.and (def2_of_def3_2 μ def3_isFuncM)
    exact (Definable.ex h2).iff_of_equiv fun xs => by simp [Fin.snoc]
  have h2 : Def1 M (fun p => domM p ⊆ₘ (μ ×ₘ lam)) :=
    Def1.comp_fn defFn1_domM (Def1.of_def2_right (μ ×ₘ lam) def2_subM)
  have h3 : Def1 M (fun p => CardLtM (domM p) lam) :=
    Def1.comp_fn defFn1_domM (Def1.of_def2_right lam def2_cardLtM)
  have h4 : Def1 M (fun p => ∀ α ξ : M, opairM α ξ ∈ₘ domM p →
      (α = emptyM M ∧ (p ⬝ₘ opairM α ξ) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (p ⬝ₘ opairM α ξ) ∈ₘ α)) := by
    have h3' : Definable M (fun xs : Fin 3 → M =>
        opairM (xs 1) (xs 2) ∈ₘ domM (xs 0) →
          (xs 1 = emptyM M ∧ (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) = emptyM M) ∨
          (emptyM M ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) ∈ₘ xs 1)) := by
      have hdom : Definable M (fun xs : Fin 3 → M => opairM (xs 1) (xs 2) ∈ₘ domM (xs 0)) := by
        have h5 : Definable M (fun xs : Fin 5 → M =>
            (opairM (xs 1) (xs 2) = xs 3 ∧ domM (xs 0) = xs 4) ∧ xs 3 ∈ₘ xs 4) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) defFn1_domM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
        have h4' := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hval0 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) = emptyM M) := by
        have h4' : Definable M (fun xs : Fin 4 → M =>
            opairM (xs 1) (xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = emptyM M) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) (def2_of_def3_2 (emptyM M) defFn2_appM)))
        exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hvallt : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) ∈ₘ xs 1) := by
        have h5 : Definable M (fun xs : Fin 5 → M =>
            (opairM (xs 1) (xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = xs 4) ∧ xs 4 ∈ₘ xs 1) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 4]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 1]) Def2.mem))
        have h4' := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact hdom.imp
        (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const (emptyM M)))).and hval0).or
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.const_mem (emptyM M)))).and hvallt))
    exact (Definable.all (Definable.all h3')).iff_of_equiv fun xs => by simp [Fin.snoc]
  exact h1.and (h2.and (h3.and h4))

/-- The Levy collapse forcing poset `Col(lam, <μ)` inside `M ⊨ ZFC`, ordered by reverse inclusion. -/
noncomputable def levyColPoset {lam μ : M} (hlam : IsInfCardinalM lam) : ForcingPoset M where
  P := sepM (powersetM ((μ ×ₘ lam) ×ₘ μ)) (def1_isLevyCond lam μ)
  le := sepM ((sepM (powersetM ((μ ×ₘ lam) ×ₘ μ)) (def1_isLevyCond lam μ)) ×ₘ
              (sepM (powersetM ((μ ×ₘ lam) ×ₘ μ)) (def1_isLevyCond lam μ)))
    (def1_of_def2_fst_snd def2_subM.swap)
  one := emptyM M
  le_sub := sepM_sub _
  one_mem := by
    rw [mem_sepM, mem_powersetM]
    have hdom0 : domM (emptyM M) = emptyM M := eq_emptyM_iff.mpr fun a ha => by
      rcases mem_domM.mp ha with ⟨b, hb⟩; exact notMem_emptyM _ hb
    refine ⟨fun _ h => (notMem_emptyM _ h).elim, ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim⟩,
      fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim, ?_, fun _ _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim⟩
    rw [hdom0]
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hlam.1, cardM_eq_self (omegaM_mem_isCardinal mem_omegaM_zero)]; exact hlam.2 _ mem_omegaM_zero)
  refl := fun p hp => by
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, p, hp, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact subM_refl p⟩
  trans := fun p q r hpq hqr => by
    obtain ⟨hpq_p, h1⟩ := (mem_sepM _).mp hpq
    obtain ⟨hqr_p, h2⟩ := (mem_sepM _).mp hqr
    rw [fstM_opairM, sndM_opairM] at h1 h2
    have hp : p ∈ₘ sepM (powersetM ((μ ×ₘ lam) ×ₘ μ)) (def1_isLevyCond lam μ) := by
      rcases mem_prodM.mp hpq_p with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hr : r ∈ₘ sepM (powersetM ((μ ×ₘ lam) ×ₘ μ)) (def1_isLevyCond lam μ) := by
      rcases mem_prodM.mp hqr_p with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, r, hr, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact subM_trans h2 h1⟩
  le_one := fun p hp => by
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨p, hp, emptyM M, ?_, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact fun _ h => (notMem_emptyM _ h).elim⟩
    rw [mem_sepM, mem_powersetM]
    have hdom0 : domM (emptyM M) = emptyM M := eq_emptyM_iff.mpr fun a ha => by
      rcases mem_domM.mp ha with ⟨b, hb⟩; exact notMem_emptyM _ hb
    refine ⟨fun _ h => (notMem_emptyM _ h).elim, ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim⟩,
      fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim, ?_, fun _ _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim⟩
    rw [hdom0]
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hlam.1, cardM_eq_self (omegaM_mem_isCardinal mem_omegaM_zero)]; exact hlam.2 _ mem_omegaM_zero)

lemma mem_levyColPoset_iff {lam μ p : M} (hlam : IsInfCardinalM lam) :
    p ∈ₘ (levyColPoset (μ := μ) hlam).P ↔ IsLevyCond lam μ p := by
  dsimp only [levyColPoset]; rw [mem_sepM, mem_powersetM]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro z hz
  rcases mem_prodM.mp (h.1.1 z hz) with ⟨a, ha, b, hb, rfl⟩
  exact mem_prodM.mpr ⟨a, h.2.1 a ha, b, hb, rfl⟩

lemma ple_levyColPoset_iff {lam μ q p : M} (hlam : IsInfCardinalM lam)
    (hq : q ∈ₘ (levyColPoset (μ := μ) hlam).P) (hp : p ∈ₘ (levyColPoset (μ := μ) hlam).P) :
    ple (levyColPoset (μ := μ) hlam) q p ↔ p ⊆ₘ q := by
  dsimp only [ple, levyColPoset]; rw [mem_sepM]
  refine ⟨fun h => ?_, fun h => ⟨mem_prodM.mpr ⟨q, hq, p, hp, rfl⟩, ?_⟩⟩
  · have h' := h.2; rwa [fstM_opairM, sndM_opairM] at h'
  · rwa [fstM_opairM, sndM_opairM]

/-- Size bound: if `lam ∈ₘ μ ∈ₘ ν` and `ν` is strongly inaccessible, then `|Col(lam, <μ)| < ν`. -/
lemma levyCol_cardLt_inacc {lam μ ν : M} (hlam : IsInfCardinalM lam)
    (hν : IsStronglyInaccessibleM ν) (hlam_lt : lam ∈ₘ ν) (hμ_lt : μ ∈ₘ ν) :
    CardLtM (levyColPoset (μ := μ) hlam).P ν := by
  have h1 : CardLtM ((μ ×ₘ lam) ×ₘ μ) ν :=
    cardLtM_prod hν.1.1 hν.2.1
      (cardLtM_prod hν.1.1 hν.2.1 (cardLtM_of_mem_cardinal hν.1.1 hμ_lt) (cardLtM_of_mem_cardinal hν.1.1 hlam_lt))
      (cardLtM_of_mem_cardinal hν.1.1 hμ_lt)
  exact cardLtM_of_le_cardLtM hν.1.1 (cardLeM_of_subM (sepM_sub (def1_isLevyCond lam μ))) (cardLtM_powerset_inacc hν h1)

/-- **`Col(lam, <μ)` is `lam`-closed** whenever `lam` is a regular cardinal. -/
theorem levyCol_isClosed {lam μ : M} (hlam : IsRegularCardM lam) :
    IsKappaClosedM (levyColPoset (μ := μ) hlam.1) lam := by
  let ℙ := levyColPoset (μ := μ) hlam.1
  refine ⟨hlam.1, fun γ f hγord hγ hf hdec => ?_⟩
  let q := sUnionM (ranM f)
  have hfi_cond : ∀ i : M, i ∈ₘ γ → IsLevyCond lam μ (f ⬝ₘ i) := fun i hi =>
    (mem_levyColPoset_iff hlam.1).mp (appM_mem hf hi)
  have hfi_sub_q : ∀ i : M, i ∈ₘ γ → (f ⬝ₘ i) ⊆ₘ q := fun i hi z hz =>
    mem_sUnionM.mpr ⟨f ⬝ₘ i, mem_ranM.mpr ⟨i, opairM_appM_mem hf hi⟩, hz⟩
  have hq_dom_eq : domM q = sUnionM (imageM (ranM f) defFn1_domM) := by
    apply extM; intro a
    rw [mem_domM, mem_sUnionM]
    constructor
    · rintro ⟨b, hb⟩
      rcases mem_sUnionM.mp hb with ⟨p, hp, hbp⟩
      exact ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, hp, rfl⟩, mem_domM.mpr ⟨b, hbp⟩⟩
    · rintro ⟨D, hD, haD⟩
      rcases (mem_imageM defFn1_domM).mp hD with ⟨p, hp, rfl⟩
      rcases mem_domM.mp haD with ⟨b, hbp⟩
      exact ⟨b, mem_sUnionM.mpr ⟨p, hp, hbp⟩⟩
  have hq_mem : q ∈ₘ ℙ.P := by
    rw [mem_levyColPoset_iff hlam.1]
    have hq_fn : IsFuncM q (domM q) μ := by
      refine ⟨fun z hz => ?_, fun a ha => ?_⟩
      · rcases mem_sUnionM.mp hz with ⟨p, hp, hzp⟩
        rcases mem_ranM.mp hp with ⟨i, hi⟩
        have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
        have hpeq : (f ⬝ₘ i) = p := appM_eq_of_mem hf hi
        rcases mem_prodM.mp ((hfi_cond i hiγ).1.1 z (hpeq.symm ▸ hzp)) with ⟨a, _, b, hbμ, rfl⟩
        exact mem_prodM.mpr ⟨a, mem_domM.mpr ⟨b, hz⟩, b, hbμ, rfl⟩
      · rcases mem_domM.mp ha with ⟨b, hab⟩
        rcases mem_sUnionM.mp hab with ⟨p, hp, habp⟩
        rcases mem_ranM.mp hp with ⟨i, hi⟩
        have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
        have hpeq : (f ⬝ₘ i) = p := appM_eq_of_mem hf hi
        have hbμ : b ∈ₘ μ := by
          rcases mem_prodM.mp ((hfi_cond i hiγ).1.1 _ (hpeq.symm ▸ habp)) with ⟨_, _, b', hb', heq⟩
          exact (opairM_inj heq).2 ▸ hb'
        refine ⟨b, hbμ, hab, fun b' hab' => ?_⟩
        rcases mem_sUnionM.mp hab' with ⟨p', hp', hab'p'⟩
        rcases mem_ranM.mp hp' with ⟨j, hj⟩
        have hjγ : j ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hj) with ⟨j', hj', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hj'
        have hp'eq : (f ⬝ₘ j) = p' := appM_eq_of_mem hf hj
        have h1 : opairM a b ∈ₘ (f ⬝ₘ i) := hpeq ▸ habp
        have h2 : opairM a b' ∈ₘ (f ⬝ₘ j) := hp'eq ▸ hab'p'
        rcases ord_trichotomy (isOrdinalM_mem hγord hiγ) (isOrdinalM_mem hγord hjγ) with hij | rfl | hji
        · have hsub : (f ⬝ₘ i) ⊆ₘ (f ⬝ₘ j) := (ple_levyColPoset_iff hlam.1 (appM_mem hf hjγ) (appM_mem hf hiγ)).mp (hdec i j hiγ hjγ hij)
          have hb_eq := appM_eq_of_mem (hfi_cond j hjγ).1 (hsub _ h1)
          exact (appM_eq_of_mem (hfi_cond j hjγ).1 h2).symm.trans hb_eq
        · exact (appM_eq_of_mem (hfi_cond i hiγ).1 h2).symm.trans (appM_eq_of_mem (hfi_cond i hiγ).1 h1)
        · have hsub : (f ⬝ₘ j) ⊆ₘ (f ⬝ₘ i) := (ple_levyColPoset_iff hlam.1 (appM_mem hf hiγ) (appM_mem hf hjγ)).mp (hdec j i hjγ hiγ hji)
          exact (appM_eq_of_mem (hfi_cond i hiγ).1 (hsub _ h2)).symm.trans (appM_eq_of_mem (hfi_cond i hiγ).1 h1)
    refine ⟨hq_fn, fun a ha => ?_, ?_, fun α ξ ha => ?_⟩
    · rcases mem_domM.mp ha with ⟨b, hab⟩
      rcases mem_sUnionM.mp hab with ⟨p, hp, habp⟩
      rcases mem_ranM.mp hp with ⟨i, hi⟩
      have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
      have hpeq : (f ⬝ₘ i) = p := appM_eq_of_mem hf hi
      exact (hfi_cond i hiγ).2.1 a (mem_domM.mpr ⟨b, hpeq ▸ habp⟩)
    · rw [hq_dom_eq]
      have hran_le : CardLeM (ranM f) γ :=
        cardLeM_of_surj (isFuncM_to_ranM hf) fun p hp => by
          rcases mem_ranM.mp hp with ⟨i, hi⟩
          have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
          exact ⟨i, hiγ, appM_eq_of_mem (isFuncM_to_ranM hf) hi⟩
      have hI_lt : CardLtM (imageM (ranM f) defFn1_domM) lam :=
        cardLtM_of_le_cardLtM hlam.1
          (cardLeM_trans (cardLeM_imageM defFn1_domM fun _ => mem_imageM defFn1_domM) hran_le)
          (cardLtM_of_mem_cardinal hlam.1 hγ)
      refine cardLtM_sUnion_of_regular hlam hI_lt fun D hD => ?_
      rcases (mem_imageM defFn1_domM).mp hD with ⟨p, hp, rfl⟩
      rcases mem_ranM.mp hp with ⟨i, hi⟩
      have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
      rw [← appM_eq_of_mem hf hi]; exact (hfi_cond i hiγ).2.2.1
    · rcases mem_domM.mp ha with ⟨b, hab⟩
      rcases mem_sUnionM.mp hab with ⟨p, hp, habp⟩
      rcases mem_ranM.mp hp with ⟨i, hi⟩
      have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
      have hpeq : (f ⬝ₘ i) = p := appM_eq_of_mem hf hi
      have hmemi : opairM (opairM α ξ) b ∈ₘ (f ⬝ₘ i) := hpeq ▸ habp
      have hval_eq : (q ⬝ₘ opairM α ξ) = ((f ⬝ₘ i) ⬝ₘ opairM α ξ) :=
        (appM_eq_of_mem hq_fn hab).trans (appM_eq_of_mem (hfi_cond i hiγ).1 hmemi).symm
      rw [hval_eq]
      exact (hfi_cond i hiγ).2.2.2 α ξ (mem_domM.mpr ⟨b, hmemi⟩)
  exact ⟨q, hq_mem, fun i hi => (ple_levyColPoset_iff hlam.1 hq_mem (appM_mem hf hi)).mpr (hfi_sub_q i hi)⟩

/-- Union of two compatible Levy conditions `p₁, p₂ ∈ Col(lam, <μ)` is a common extension! -/
lemma levyCol_union_compat {lam μ p₁ p₂ : M} (hlam : IsInfCardinalM lam)
    (hp₁ : p₁ ∈ₘ (levyColPoset (μ := μ) hlam).P) (hp₂ : p₂ ∈ₘ (levyColPoset (μ := μ) hlam).P)
    (hagr : ∀ a : M, a ∈ₘ domM p₁ → a ∈ₘ domM p₂ → (p₁ ⬝ₘ a) = (p₂ ⬝ₘ a)) :
    (p₁ ∪ₘ p₂) ∈ₘ (levyColPoset (μ := μ) hlam).P ∧
      ple (levyColPoset (μ := μ) hlam) (p₁ ∪ₘ p₂) p₁ ∧
      ple (levyColPoset (μ := μ) hlam) (p₁ ∪ₘ p₂) p₂ := by
  have hc₁ := (mem_levyColPoset_iff hlam).mp hp₁
  have hc₂ := (mem_levyColPoset_iff hlam).mp hp₂
  have hdom_eq : domM (p₁ ∪ₘ p₂) = (domM p₁ ∪ₘ domM p₂) := extM fun a => by
    rw [mem_domM, mem_unionM, mem_domM, mem_domM]
    exact ⟨fun ⟨b, hb⟩ => (mem_unionM.mp hb).elim (fun h => Or.inl ⟨b, h⟩) (fun h => Or.inr ⟨b, h⟩),
           fun h => h.elim (fun ⟨b, hb⟩ => ⟨b, mem_unionM.mpr (Or.inl hb)⟩) (fun ⟨b, hb⟩ => ⟨b, mem_unionM.mpr (Or.inr hb)⟩)⟩
  have hfn : IsFuncM (p₁ ∪ₘ p₂) (domM (p₁ ∪ₘ p₂)) μ := by
    refine ⟨fun z hz => ?_, fun a ha => ?_⟩
    · rcases mem_unionM.mp hz with h1 | h2
      · rcases mem_prodM.mp (hc₁.1.1 z h1) with ⟨a, ha, b, hb, rfl⟩
        exact mem_prodM.mpr ⟨a, hdom_eq.symm ▸ mem_unionM.mpr (Or.inl ha), b, hb, rfl⟩
      · rcases mem_prodM.mp (hc₂.1.1 z h2) with ⟨a, ha, b, hb, rfl⟩
        exact mem_prodM.mpr ⟨a, hdom_eq.symm ▸ mem_unionM.mpr (Or.inr ha), b, hb, rfl⟩
    · rcases mem_unionM.mp (hdom_eq ▸ ha) with ha1 | ha2
      · obtain ⟨b, hbμ, hmem, huniq⟩ := hc₁.1.2 a ha1
        refine ⟨b, hbμ, mem_unionM.mpr (Or.inl hmem), fun b' hb' => ?_⟩
        rcases mem_unionM.mp hb' with h1 | h2
        · exact huniq b' h1
        · have hb'_eq := appM_eq_of_mem hc₂.1 h2
          have hb_eq := appM_eq_of_mem hc₁.1 hmem
          exact hb'_eq.symm.trans ((hagr a ha1 (mem_domM.mpr ⟨b', h2⟩)).symm.trans hb_eq)
      · obtain ⟨b, hbμ, hmem, huniq⟩ := hc₂.1.2 a ha2
        refine ⟨b, hbμ, mem_unionM.mpr (Or.inr hmem), fun b' hb' => ?_⟩
        rcases mem_unionM.mp hb' with h1 | h2
        · have hb'_eq := appM_eq_of_mem hc₁.1 h1
          have hb_eq := appM_eq_of_mem hc₂.1 hmem
          exact hb'_eq.symm.trans ((hagr a (mem_domM.mpr ⟨b', h1⟩) ha2).trans hb_eq)
        · exact huniq b' h2
  have hmem : (p₁ ∪ₘ p₂) ∈ₘ (levyColPoset (μ := μ) hlam).P := by
    rw [mem_levyColPoset_iff hlam]
    refine ⟨hfn, fun a ha => (mem_unionM.mp (hdom_eq ▸ ha)).elim (hc₁.2.1 a) (hc₂.2.1 a), ?_, fun α ξ ha => ?_⟩
    · rw [hdom_eq]
      have h1 : cardM (domM p₁) ∈ₘ lam := by rw [← cardM_eq_self hlam.1]; exact cardM_lt_iff.mpr hc₁.2.2.1
      have h2 : cardM (domM p₂) ∈ₘ lam := by rw [← cardM_eq_self hlam.1]; exact cardM_lt_iff.mpr hc₂.2.2.1
      by_cases h12 : IsFiniteM (domM p₁) ∧ IsFiniteM (domM p₂)
      · exact cardM_lt_iff.mp (by rw [cardM_eq_self hlam.1]; exact hlam.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_union h12.1 h12.2)))
      · rcases ord_trichotomy (cardM_isCardinal (domM p₁)).1 (cardM_isCardinal (domM p₂)).1 with hlt | heq | hgt
        · have hinf2 : IsInfCardinalM (cardM (domM p₂)) := ⟨cardM_isCardinal _, by
            by_contra hnot
            have hfin2 : IsFiniteM (domM p₂) := isFiniteM_iff_cardM_mem_omegaM.mpr (by
              rcases ord_trichotomy (cardM_isCardinal (domM p₂)).1 omegaM_isOrdinal with h | h | h
              · exact h
              · exact (hnot (h ▸ subM_refl _)).elim
              · exact (hnot ((cardM_isCardinal _).1.1 _ h)).elim)
            have hfin1' : IsFiniteM (domM p₁) := isFiniteM_iff_cardM_mem_omegaM.mpr
              (omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin2) _ hlt)
            exact h12 ⟨hfin1', hfin2⟩⟩
          have hle : CardLeM (domM p₁ ∪ₘ domM p₂) (cardM (domM p₂)) :=
            cardLeM_union hinf2
              (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))) (cardLeM_of_subM ((cardM_isCardinal _).1.1 _ hlt)))
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
          exact cardLtM_of_le_cardLtM hlam hle (cardLtM_of_mem_cardinal hlam h2)
        · have hinf1 : IsInfCardinalM (cardM (domM p₁)) := ⟨cardM_isCardinal _, by
            by_contra hnot
            have hfin1' : IsFiniteM (domM p₁) := isFiniteM_iff_cardM_mem_omegaM.mpr (by
              rcases ord_trichotomy (cardM_isCardinal (domM p₁)).1 omegaM_isOrdinal with h | h | h
              · exact h
              · exact (hnot (h ▸ subM_refl _)).elim
              · exact (hnot ((cardM_isCardinal _).1.1 _ h)).elim)
            have hfin2 : IsFiniteM (domM p₂) := isFiniteM_iff_cardM_mem_omegaM.mpr (heq ▸ isFiniteM_iff_cardM_mem_omegaM.mp hfin1')
            exact h12 ⟨hfin1', hfin2⟩⟩
          have hle : CardLeM (domM p₁ ∪ₘ domM p₂) (cardM (domM p₁)) :=
            cardLeM_union hinf1
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
              (heq ▸ cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
          exact cardLtM_of_le_cardLtM hlam hle (cardLtM_of_mem_cardinal hlam h1)
        · have hinf1 : IsInfCardinalM (cardM (domM p₁)) := ⟨cardM_isCardinal _, by
            by_contra hnot
            have hfin1' : IsFiniteM (domM p₁) := isFiniteM_iff_cardM_mem_omegaM.mpr (by
              rcases ord_trichotomy (cardM_isCardinal (domM p₁)).1 omegaM_isOrdinal with h | h | h
              · exact h
              · exact (hnot (h ▸ subM_refl _)).elim
              · exact (hnot ((cardM_isCardinal _).1.1 _ h)).elim)
            have hfin2 : IsFiniteM (domM p₂) := isFiniteM_iff_cardM_mem_omegaM.mpr
              (omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin1') _ hgt)
            exact h12 ⟨hfin1', hfin2⟩⟩
          have hle : CardLeM (domM p₁ ∪ₘ domM p₂) (cardM (domM p₁)) :=
            cardLeM_union hinf1
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
              (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))) (cardLeM_of_subM ((cardM_isCardinal _).1.1 _ hgt)))
          exact cardLtM_of_le_cardLtM hlam hle (cardLtM_of_mem_cardinal hlam h1)
    · rcases mem_unionM.mp (hdom_eq ▸ ha) with ha1 | ha2
      · have heq : ((p₁ ∪ₘ p₂) ⬝ₘ opairM α ξ) = (p₁ ⬝ₘ opairM α ξ) :=
          appM_eq_of_mem hfn (mem_unionM.mpr (Or.inl (opairM_appM_mem hc₁.1 ha1)))
        rw [heq]; exact hc₁.2.2.2 α ξ ha1
      · have heq : ((p₁ ∪ₘ p₂) ⬝ₘ opairM α ξ) = (p₂ ⬝ₘ opairM α ξ) :=
          appM_eq_of_mem hfn (mem_unionM.mpr (Or.inr (opairM_appM_mem hc₂.1 ha2)))
        rw [heq]; exact hc₂.2.2.2 α ξ ha2
  exact ⟨hmem,
    (ple_levyColPoset_iff hlam hmem hp₁).mpr fun z hz => mem_unionM.mpr (Or.inl hz),
    (ple_levyColPoset_iff hlam hmem hp₂).mpr fun z hz => mem_unionM.mpr (Or.inr hz)⟩

/-- **`Col(lam, <μ)` has the `μ`-chain condition** whenever `lam` is regular, `μ` is strongly
inaccessible, and `lam ∈ₘ μ` (via Kunen's `lam`-stage closure argument). -/
theorem levyCol_isMuCC {lam μ : M} (hlam : IsRegularCardM lam)
    (hμ : IsStronglyInaccessibleM μ) (hlam_lt : lam ∈ₘ μ) :
    IsKappaCCM (levyColPoset (μ := μ) hlam.1) μ := by
  let ℙ := levyColPoset (μ := μ) hlam.1
  refine ⟨hμ.1.1, fun A hA => ?_⟩
  by_contra hnot_lt
  -- Choice function `ch` on nonempty subsets of `A`:
  let fam := powersetM A \ₘ singM (emptyM M)
  have hfam_ne : ∀ B : M, B ∈ₘ fam → ∃ p : M, p ∈ₘ B := fun B hB => by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hB).2 (mem_singM.mpr (eq_emptyM_iff.mpr hno))
  obtain ⟨ch, _, hch_mem⟩ := choiceM hfam_ne
  -- Uniform closure step `G(prev)`:
  -- `S_prev := sUnionM (ranM prev)`, `D_prev := sUnionM (imageM S_prev domM)`,
  -- `K_prev := {restrictM p D_prev | p ∈ₘ A}`, `G(prev) := S_prev ∪ₘ {ch ⬝ₘ {p ∈ₘ A | restrictM p D_prev = r} | r ∈ₘ K_prev}`!
  let Dof : M → M := fun S => sUnionM (imageM S defFn1_domM)
  have hDof_def : DefFn1 M Dof := by
    have himg : DefFn1 M (fun S => imageM S defFn1_domM) := by
      have h3 : Def3 M (fun S T d => d ∈ₘ T ↔ ∃ p : M, p ∈ₘ S ∧ domM p = d) := by
        have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 ∧ domM (xs 3) = xs 2) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) defFn1_domM))
        exact (Def3.of_def2_12 Def2.mem.swap).iff
          ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact (Def2.all_of_def3 h3).iff_of_equiv fun S T =>
        ⟨fun h => extM fun d => (mem_imageM defFn1_domM).trans (h d).symm,
         fun h d => by rw [← h]; exact mem_imageM defFn1_domM⟩
    exact (DefFn1.comp himg defFn1_sUnionM).iff_of_equiv fun _ _ => Iff.rfl
  let fibOf : M → M → M := fun D r =>
    sepM A (Def1.comp_fn (DefFn2.fix_right defFn2_restrictM D) (Def1.eq_const r))
  have hfib_def : DefFn2 M fibOf := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ A ∧ restrictM (xs 3) (xs 0) = xs 1) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const A))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0, 1]) defFn2_restrictM)))
    exact (Definable.all h4).iff_of_equiv fun xs => by
      simp [Fin.snoc]
      constructor
      · intro h; apply extM; intro p; rw [mem_sepM]; exact (h p).symm
      · intro h p; change p ∈ₘ xs 2 ↔ _; rw [← h, mem_sepM]
  let repsOf : M → M := fun D =>
    imageM (imageM A (DefFn2.fix_right defFn2_restrictM D))
      (DefFn1.comp (DefFn2.fix_left hfib_def D) (DefFn2.fix_left defFn2_appM ch))
  have hreps_def : DefFn1 M repsOf := by
    have hR : Def2 M (fun D Y => ∀ p : M, p ∈ₘ Y ↔ ∃ q : M, q ∈ₘ A ∧ (ch ⬝ₘ fibOf D (restrictM q D)) = p) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          (xs 2 ∈ₘ A ∧ restrictM (xs 2) (xs 0) = xs 3) ∧ (fibOf (xs 0) (xs 3) = xs 4 ∧ (ch ⬝ₘ xs 4) = xs 1)) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const A))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0, 3]) defFn2_restrictM))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 4]) hfib_def)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 1]) (DefFn2.fix_left defFn2_appM ch))))
      have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h2' : Def2 M (fun D p => ∃ q : M, q ∈ₘ A ∧ (ch ⬝ₘ fibOf D (restrictM q D)) = p) :=
        (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]
      have h3' : Def3 M (fun D Y p => p ∈ₘ Y ↔ ∃ q : M, q ∈ₘ A ∧ (ch ⬝ₘ fibOf D (restrictM q D)) = p) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) h2'))
      exact Def2.all_of_def3 h3'
    exact hR.iff_of_equiv fun D Y => by
      constructor
      · intro h; apply extM; intro p
        rw [mem_imageM]
        refine Iff.trans ?_ (h p).symm
        constructor
        · rintro ⟨r, hrK, rfl⟩
          rcases (mem_imageM _).mp hrK with ⟨q, hqA, rfl⟩
          exact ⟨q, hqA, rfl⟩
        · rintro ⟨q, hqA, rfl⟩
          exact ⟨restrictM q D, (mem_imageM _).mpr ⟨q, hqA, rfl⟩, rfl⟩
      · rintro rfl p
        rw [mem_imageM]
        constructor
        · rintro ⟨r, hrK, rfl⟩
          rcases (mem_imageM _).mp hrK with ⟨q, hqA, rfl⟩
          exact ⟨q, hqA, rfl⟩
        · rintro ⟨q, hqA, rfl⟩
          exact ⟨restrictM q D, (mem_imageM _).mpr ⟨q, hqA, rfl⟩, rfl⟩
  let Gstep : M → M := fun prev =>
    sUnionM (ranM prev) ∪ₘ repsOf (Dof (sUnionM (ranM prev)))
  have hG_def : DefFn1 M Gstep :=
    defFn1_comp_pair
      (DefFn1.comp defFn1_ranM defFn1_sUnionM)
      (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_ranM defFn1_sUnionM) hDof_def) hreps_def)
      defFn2_unionM
  obtain ⟨f, _, hf_fn, hf_rec⟩ := transfinite_rec hG_def lam hlam.1.1.1
  -- Invariant: for every `γ ∈ₘ lam`, `f ⬝ₘ γ ⊆ₘ A` and `CardLtM (f ⬝ₘ γ) μ`!
  have hf_inv : ∀ γ : M, γ ∈ₘ lam → (f ⬝ₘ γ) ⊆ₘ A ∧ CardLtM (f ⬝ₘ γ) μ := by
    have hP_inv : Def1 M (fun γ => γ ∈ₘ lam → (f ⬝ₘ γ) ⊆ₘ A ∧ CardLtM (f ⬝ₘ γ) μ) :=
      (Def1.mem_const lam).imp
        ((Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.of_def2_right A def2_subM)).and
          (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.of_def2_right μ def2_cardLtM)))
    intro γ hγ
    refine ord_ind hP_inv (fun β hβ ih hβlam => ?_) γ (isOrdinalM_mem hlam.1.1.1 hγ) hγ
    rw [hf_rec β hβlam]
    dsimp only [Gstep]
    let Sprev := sUnionM (ranM (restrictM f β))
    have hβ_sub_lam : β ⊆ₘ lam := hlam.1.1.1.1 β hβlam
    have hSprev_eq : ∀ p : M, p ∈ₘ Sprev ↔ ∃ α : M, α ∈ₘ β ∧ p ∈ₘ (f ⬝ₘ α) := fun p => by
      dsimp only [Sprev]; rw [mem_sUnionM]
      constructor
      · rintro ⟨X, hXran, hpX⟩
        rcases mem_ranM.mp hXran with ⟨α, hα⟩
        rcases mem_restrictM.mp hα with ⟨hαf, α', hα'β, X', heq⟩
        obtain ⟨rfl, rfl⟩ := opairM_inj heq
        have heq_f : (f ⬝ₘ α) = X := appM_eq_of_mem hf_fn hαf
        exact ⟨α, hα'β, heq_f.symm ▸ hpX⟩
      · rintro ⟨α, hαβ, hpα⟩
        exact ⟨f ⬝ₘ α, mem_ranM.mpr ⟨α, mem_restrictM.mpr ⟨opairM_appM_mem hf_fn (hβ_sub_lam α hαβ), α, hαβ, f ⬝ₘ α, rfl⟩⟩, hpα⟩
    have hSprev_sub : Sprev ⊆ₘ A := fun p hp => by
      rcases (hSprev_eq p).mp hp with ⟨α, hαβ, hpα⟩
      exact (ih α hαβ (hβ_sub_lam α hαβ)).1 p hpα
    have hSprev_lt : CardLtM Sprev μ := by
      have hran_lt : CardLtM (ranM (restrictM f β)) μ := by
        have hres_fn := isFuncM_restrict hf_fn hβ_sub_lam
        have hle : CardLeM (ranM (restrictM f β)) β :=
          cardLeM_of_surj (isFuncM_to_ranM hres_fn) fun X hX => by
            rcases mem_ranM.mp hX with ⟨α, hα⟩
            have hαβ : α ∈ₘ β := by rcases mem_prodM.mp (hres_fn.1 _ hα) with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
            exact ⟨α, hαβ, appM_eq_of_mem (isFuncM_to_ranM hres_fn) hα⟩
        exact cardLtM_of_le_cardLtM hμ.1.1 hle (cardLtM_of_mem_cardinal hμ.1.1 (hμ.1.1.1.1.1 lam hlam_lt β hβlam))
      refine cardLtM_sUnion_of_regular hμ.1 hran_lt fun X hX => ?_
      rcases mem_ranM.mp hX with ⟨α, hα⟩
      rcases mem_restrictM.mp hα with ⟨hαf, α', hα'β, X', heq⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      rw [← appM_eq_of_mem hf_fn hαf]
      exact (ih α hα'β (hβ_sub_lam α hα'β)).2
    -- `Dprev := Dof Sprev` has size `< μ`:
    let Dprev := Dof Sprev
    have hDprev_lt : CardLtM Dprev μ := by
      have himg_lt : CardLtM (imageM Sprev defFn1_domM) μ :=
        cardLtM_of_le_cardLtM hμ.1.1 (cardLeM_imageM defFn1_domM fun _ => mem_imageM defFn1_domM) hSprev_lt
      refine cardLtM_sUnion_of_regular hμ.1 himg_lt fun d hd => ?_
      rcases (mem_imageM defFn1_domM).mp hd with ⟨p, hpS, rfl⟩
      have hpc := (mem_levyColPoset_iff hlam.1).mp (hA.1 p (hSprev_sub p hpS))
      exact cardLtM_of_le_cardLtM hμ.1.1 hpc.2.2.1.1 (cardLtM_of_mem_cardinal hμ.1.1 hlam_lt)
    -- Every `r ∈ₘ K := {restrictM p Dprev | p ∈ₘ A}` is a subset of `Dprev ×ₘ δ` for some `δ ∈ₘ μ`!
    -- Bound `{fstM x | x ∈ₘ Dprev}` below `μ` by regularity of `μ`:
    have hDprev_sub : Dprev ⊆ₘ (μ ×ₘ lam) := fun x hx => by
      rcases mem_sUnionM.mp hx with ⟨d, hd, hxd⟩
      rcases (mem_imageM defFn1_domM).mp hd with ⟨p, hpS, rfl⟩
      exact ((mem_levyColPoset_iff hlam.1).mp (hA.1 p (hSprev_sub p hpS))).2.1 x hxd
    obtain ⟨eD, heD⟩ := cardM_cardEq Dprev
    have hcD_lt : cardM Dprev ∈ₘ μ := by rw [← cardM_eq_self hμ.1.1.1]; exact cardM_lt_iff.mpr hDprev_lt
    let fstFn : M → M := fun i => succOrdM (fstM (eD ⬝ₘ i))
    have hfstFn_def : DefFn1 M fstFn :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM eD) defFn1_fstM) defFn1_succOrdM
    have hfstFn_lt : ∀ i : M, i ∈ₘ cardM Dprev → fstFn i ∈ₘ μ := fun i hi => by
      rcases mem_prodM.mp (hDprev_sub _ (appM_mem heD.1.1 hi)) with ⟨α, hαμ, _, _, heq⟩
      dsimp only [fstFn]; rw [heq, fstM_opairM]
      exact succOrdM_mem_of_infCardinal hμ.1.1 hαμ
    obtain ⟨δ, hδμ, hδbd⟩ := hμ.1.2 (cardM Dprev) (mkFuncM (cardM Dprev) hfstFn_def) hcD_lt (isFuncM_mkFuncM hfstFn_def hfstFn_lt)
    let K := imageM A (DefFn2.fix_right defFn2_restrictM Dprev)
    have hK_sub_pow : K ⊆ₘ powersetM (Dprev ×ₘ δ) := fun r hr => by
      rcases (mem_imageM _).mp hr with ⟨p, hpA, rfl⟩
      rw [mem_powersetM]
      intro z hz
      rcases mem_restrictM.mp hz with ⟨hzp, x, hxD, b, rfl⟩
      have hpc := (mem_levyColPoset_iff hlam.1).mp (hA.1 p hpA)
      rcases mem_prodM.mp (hDprev_sub x hxD) with ⟨α, hαμ, ξ, hξlam, rfl⟩
      have hb_eq : (p ⬝ₘ opairM α ξ) = b := appM_eq_of_mem hpc.1 hzp
      have hb_lt_sα : b ∈ₘ succOrdM α := by
        rcases hpc.2.2.2 α ξ (mem_domM.mpr ⟨b, hzp⟩) with ⟨rfl, hb0⟩ | ⟨_, hlt⟩
        · rw [← hb_eq, hb0]; exact mem_succOrdM.mpr (Or.inl rfl)
        · rw [← hb_eq]; exact mem_succOrdM.mpr (Or.inr hlt)
      obtain ⟨i, hi, heqi⟩ := heD.2 (opairM α ξ) hxD
      have hsα_lt_δ : succOrdM α ∈ₘ δ := by
        have h := hδbd i hi
        rw [appM_mkFuncM hfstFn_def hfstFn_lt hi] at h
        dsimp only [fstFn] at h; rwa [heqi, fstM_opairM] at h
      exact mem_prodM.mpr ⟨opairM α ξ, hxD, b, (isOrdinalM_mem hμ.1.1.1.1 hδμ).1 _ hsα_lt_δ b hb_lt_sα, rfl⟩
    have hK_lt : CardLtM K μ :=
      cardLtM_of_le_cardLtM hμ.1.1 (cardLeM_of_subM hK_sub_pow)
        (cardLtM_powerset_inacc hμ (cardLtM_prod hμ.1.1 hμ.2.1 hDprev_lt (cardLtM_of_mem_cardinal hμ.1.1 hδμ)))
    have hreps_sub : repsOf Dprev ⊆ₘ A := fun p hp => by
      rcases (mem_imageM _).mp hp with ⟨r, hrK, rfl⟩
      rcases (mem_imageM _).mp hrK with ⟨q, hqA, rfl⟩
      have hfib_mem : fibOf Dprev (restrictM q Dprev) ∈ₘ fam := by
        rw [mem_sdiffM, mem_powersetM, mem_singM]
        refine ⟨sepM_sub _, fun hemp => ?_⟩
        have hq_in : q ∈ₘ fibOf Dprev (restrictM q Dprev) := (mem_sepM _).mpr ⟨hqA, rfl⟩
        rw [hemp] at hq_in; exact notMem_emptyM _ hq_in
      exact sepM_sub _ _ (hch_mem _ hfib_mem)
    have hreps_lt : CardLtM (repsOf Dprev) μ :=
      cardLtM_of_le_cardLtM hμ.1.1
        (cardLeM_imageM (DefFn1.comp (DefFn2.fix_left hfib_def Dprev) (DefFn2.fix_left defFn2_appM ch))
          fun _ => mem_imageM _) hK_lt
    refine ⟨fun p hp => (mem_unionM.mp hp).elim (hSprev_sub p) (hreps_sub p), ?_⟩
    -- Union of two `< μ`-sized sets has size `< μ` (since `μ` is regular):
    have hpair_lt : CardLtM (pairM Sprev (repsOf Dprev)) μ := by
      have hfin : IsFiniteM (pairM Sprev (repsOf Dprev)) := by
        have heq : pairM Sprev (repsOf Dprev) = insertM Sprev (insertM (repsOf Dprev) (emptyM M)) := extM fun z => by
          simp only [mem_pairM, mem_insertM]
          exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h')),
                 fun h => h.elim Or.inl (fun h' => h'.elim Or.inr (fun h0 => (notMem_emptyM _ h0).elim))⟩
        rw [heq]; exact isFiniteM_insert (isFiniteM_insert isFiniteM_empty)
      exact cardM_lt_iff.mp (by rw [cardM_eq_self hμ.1.1.1]; exact hμ.1.1.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin))
    have hu_eq : (Sprev ∪ₘ repsOf Dprev) = sUnionM (pairM Sprev (repsOf Dprev)) := by
      apply extM; intro z
      rw [mem_unionM, mem_sUnionM (x := pairM Sprev (repsOf Dprev))]
      exact ⟨fun h => h.elim (fun h1 => ⟨Sprev, mem_pairM.mpr (Or.inl rfl), h1⟩)
                             (fun h2 => ⟨repsOf Dprev, mem_pairM.mpr (Or.inr rfl), h2⟩),
             fun ⟨X, hX, hzX⟩ => (mem_pairM.mp hX).elim (· ▸ Or.inl hzX) (· ▸ Or.inr hzX)⟩
    rw [hu_eq]
    exact cardLtM_sUnion_of_regular hμ.1 hpair_lt fun X hX => (mem_pairM.mp hX).elim (· ▸ hSprev_lt) (· ▸ hreps_lt)
  -- Take `S := ⋃_{γ ∈ₘ lam} (f ⬝ₘ γ) ⊆ₘ A` (`|S| < μ`) and pick `q ∈ₘ A \ₘ S`!
  let S := sUnionM (ranM f)
  have hS_sub : S ⊆ₘ A := fun p hp => by
    rcases mem_sUnionM.mp hp with ⟨X, hXran, hpX⟩
    rcases mem_ranM.mp hXran with ⟨γ, hγ⟩
    have hγlam : γ ∈ₘ lam := by rcases mem_prodM.mp (hf_fn.1 _ hγ) with ⟨g, hg, _, _, heq⟩; exact (opairM_inj heq).1 ▸ hg
    exact (hf_inv γ hγlam).1 p ((appM_eq_of_mem hf_fn hγ).symm ▸ hpX)
  have hS_lt : CardLtM S μ := by
    have hran_le : CardLeM (ranM f) lam :=
      cardLeM_of_surj (isFuncM_to_ranM hf_fn) fun X hX => by
        rcases mem_ranM.mp hX with ⟨γ, hγ⟩
        have hγlam : γ ∈ₘ lam := by rcases mem_prodM.mp (hf_fn.1 _ hγ) with ⟨g, hg, _, _, heq⟩; exact (opairM_inj heq).1 ▸ hg
        exact ⟨γ, hγlam, appM_eq_of_mem (isFuncM_to_ranM hf_fn) hγ⟩
    refine cardLtM_sUnion_of_regular hμ.1
      (cardLtM_of_le_cardLtM hμ.1.1 hran_le (cardLtM_of_mem_cardinal hμ.1.1 hlam_lt)) fun X hX => ?_
    rcases mem_ranM.mp hX with ⟨γ, hγ⟩
    have hγlam : γ ∈ₘ lam := by rcases mem_prodM.mp (hf_fn.1 _ hγ) with ⟨g, hg, _, _, heq⟩; exact (opairM_inj heq).1 ▸ hg
    rw [← appM_eq_of_mem hf_fn hγ]; exact (hf_inv γ hγlam).2
  have hq_ex : ∃ q : M, q ∈ₘ A ∧ ¬ (q ∈ₘ S) := by
    by_contra hall; push Not at hall
    exact hnot_lt (cardLtM_of_le_cardLtM hμ.1.1 (cardLeM_of_subM hall) hS_lt)
  obtain ⟨q, hqA, hqnotS⟩ := hq_ex
  have hqc := (mem_levyColPoset_iff hlam.1).mp (hA.1 q hqA)
  -- For each `x ∈ₘ domM q ∩ₘ Dof S`, pick the least `β ∈ₘ lam` with `x ∈ₘ Dof (f ⬝ₘ β)`!
  let I := domM q ∩ₘ Dof S
  have hI_lt : CardLtM I lam := cardLtM_of_le_cardLtM hlam.1 (cardLeM_of_subM fun z hz => (mem_interM.mp hz).1) hqc.2.2.1
  have hhit_def : Def2 M (fun x β => β ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ β)) := by
    have h3 : Definable M (fun xs : Fin 3 → M => Dof (f ⬝ₘ xs 1) = xs 2 ∧ xs 0 ∈ₘ xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![1, 2]) (DefFn1.comp (DefFn2.fix_left defFn2_appM f) hDof_def))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) Def2.mem))
    exact (Def2.of_def1_right (Def1.mem_const lam)).and ((Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc])
  let minR : M → M → Prop := fun x β =>
    (∃ α : M, α ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ α)) ∧ ((β ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ β)) ∧ ∀ α : M, α ∈ₘ β → ¬ (α ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ α))) ∨
    (¬ ∃ α : M, α ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ α)) ∧ β = emptyM M
  have hminR_def : Def2 M minR := by
    have hex : Def1 M (fun x => ∃ α : M, α ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ α)) := Def1.ex_of_def2 hhit_def
    have hmin : Def2 M (fun x β => ∀ α : M, α ∈ₘ β → ¬ (α ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ α))) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hhit_def)).not)
    exact ((Def2.of_def1_left hex).and (hhit_def.and hmin)).or
      ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
  have hminR_ex : ∀ x : M, ∃! β : M, minR x β := fun x => by
    by_cases hex : ∃ α : M, α ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ α)
    · obtain ⟨α₀, hα₀⟩ := hex
      obtain ⟨β, hβord, hβp, hβmin⟩ := ord_least (Def1.of_def2_left x hhit_def) ⟨α₀, isOrdinalM_mem hlam.1.1.1 hα₀.1, hα₀⟩
      refine ⟨β, Or.inl ⟨⟨α₀, hα₀⟩, hβp, fun α hα => hβmin α hα⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨_, ⟨hβ'lam, hβ'x⟩, hβ'min⟩ | ⟨hno, _⟩
      · rcases ord_trichotomy (isOrdinalM_mem hlam.1.1.1 hβ'lam) hβord with h | h | h
        · exact (hβmin β' h ⟨hβ'lam, hβ'x⟩).elim
        · exact h
        · exact (hβ'min β h hβp).elim
      · exact (hno ⟨α₀, hα₀⟩).elim
    · refine ⟨emptyM M, Or.inr ⟨hex, rfl⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hex h).elim
      · rfl
  obtain ⟨βfn, hβfn_def, hβfn_spec⟩ := defFn1_of_unique hminR_def hminR_ex
  have hβfn_good : ∀ x : M, x ∈ₘ I → βfn x ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ βfn x) := fun x hxI => by
    have hxD : x ∈ₘ Dof S := (mem_interM.mp hxI).2
    rcases mem_sUnionM.mp hxD with ⟨d, hd, hxd⟩
    rcases (mem_imageM defFn1_domM).mp hd with ⟨p, hpS, rfl⟩
    rcases mem_sUnionM.mp hpS with ⟨X, hXran, hpX⟩
    rcases mem_ranM.mp hXran with ⟨α, hα⟩
    have hαlam : α ∈ₘ lam := by rcases mem_prodM.mp (hf_fn.1 _ hα) with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hex : ∃ α' : M, α' ∈ₘ lam ∧ x ∈ₘ Dof (f ⬝ₘ α') :=
      ⟨α, hαlam, mem_sUnionM.mpr ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, (appM_eq_of_mem hf_fn hα).symm ▸ hpX, rfl⟩, hxd⟩⟩
    rcases hβfn_spec x with ⟨_, h12, _⟩ | ⟨hno, _⟩
    · exact h12
    · exact (hno hex).elim
  -- Bound `{succOrdM (βfn x) | x ∈ₘ I}` below `lam` by regularity of `lam`!
  obtain ⟨eI, heI⟩ := cardM_cardEq I
  have hcI_lt : cardM I ∈ₘ lam := by rw [← cardM_eq_self hlam.1.1]; exact cardM_lt_iff.mpr hI_lt
  let gFn : M → M := fun i => succOrdM (βfn (eI ⬝ₘ i))
  have hgFn_def : DefFn1 M gFn := DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM eI) hβfn_def) defFn1_succOrdM
  have hgFn_lt : ∀ i : M, i ∈ₘ cardM I → gFn i ∈ₘ lam := fun i hi =>
    succOrdM_mem_of_infCardinal hlam.1 (hβfn_good _ (appM_mem heI.1.1 hi)).1
  obtain ⟨γ, hγlam, hγbd⟩ := hlam.2 (cardM I) (mkFuncM (cardM I) hgFn_def) hcI_lt (isFuncM_mkFuncM hgFn_def hgFn_lt)
  -- At stage `γ ∈ₘ lam`, `I ⊆ₘ Dprev(γ) := Dof (sUnionM (ranM (restrictM f γ)))`!
  let Sprevγ := sUnionM (ranM (restrictM f γ))
  let Dprevγ := Dof Sprevγ
  have hI_sub_Dprevγ : I ⊆ₘ Dprevγ := fun x hxI => by
    obtain ⟨i, hi, heqi⟩ := heI.2 x hxI
    have hlt : succOrdM (βfn x) ∈ₘ γ := by
      have h := hγbd i hi
      rw [appM_mkFuncM hgFn_def hgFn_lt hi] at h
      dsimp only [gFn] at h; rwa [heqi] at h
    have hβ_lt_γ : βfn x ∈ₘ γ := (isOrdinalM_mem hlam.1.1.1 hγlam).1 _ hlt _ (mem_succOrdM.mpr (Or.inl rfl))
    have hx_in := (hβfn_good x hxI).2
    rcases mem_sUnionM.mp hx_in with ⟨d, hd, hxd⟩
    rcases (mem_imageM defFn1_domM).mp hd with ⟨p, hpβ, rfl⟩
    have hpSprev : p ∈ₘ Sprevγ := mem_sUnionM.mpr
      ⟨f ⬝ₘ βfn x, mem_ranM.mpr ⟨βfn x, mem_restrictM.mpr ⟨opairM_appM_mem hf_fn (hβfn_good x hxI).1, βfn x, hβ_lt_γ, f ⬝ₘ βfn x, rfl⟩⟩, hpβ⟩
    exact mem_sUnionM.mpr ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, hpSprev, rfl⟩, hxd⟩
  -- Pick `p_r := ch ⬝ₘ fibOf Dprevγ (restrictM q Dprevγ) ∈ₘ f ⬝ₘ γ ⊆ₘ S`!
  let p_r := ch ⬝ₘ fibOf Dprevγ (restrictM q Dprevγ)
  have hfib_mem : fibOf Dprevγ (restrictM q Dprevγ) ∈ₘ fam := by
    rw [mem_sdiffM, mem_powersetM, mem_singM]
    refine ⟨sepM_sub _, fun hemp => ?_⟩
    have hq_in : q ∈ₘ fibOf Dprevγ (restrictM q Dprevγ) := (mem_sepM _).mpr ⟨hqA, rfl⟩
    rw [hemp] at hq_in; exact notMem_emptyM _ hq_in
  have hpr_spec := (mem_sepM _).mp (hch_mem _ hfib_mem)
  have hpr_A : p_r ∈ₘ A := hpr_spec.1
  have hpr_res : restrictM p_r Dprevγ = restrictM q Dprevγ := hpr_spec.2
  have hpr_in_fγ : p_r ∈ₘ (f ⬝ₘ γ) := by
    rw [hf_rec γ hγlam]
    exact mem_unionM.mpr (Or.inr ((mem_imageM _).mpr ⟨restrictM q Dprevγ, (mem_imageM _).mpr ⟨q, hqA, rfl⟩, rfl⟩))
  have hpr_in_S : p_r ∈ₘ S :=
    mem_sUnionM.mpr ⟨f ⬝ₘ γ, mem_ranM.mpr ⟨γ, opairM_appM_mem hf_fn hγlam⟩, hpr_in_fγ⟩
  have hne : p_r ≠ q := fun heq => hqnotS (heq ▸ hpr_in_S)
  -- Show `p_r` and `q` agree on `domM p_r ∩ₘ domM q ⊆ₘ I ⊆ₘ Dprevγ`!
  have hagr : ∀ a : M, a ∈ₘ domM p_r → a ∈ₘ domM q → (p_r ⬝ₘ a) = (q ⬝ₘ a) := fun a ha1 ha2 => by
    have haI : a ∈ₘ I := mem_interM.mpr ⟨ha2, mem_sUnionM.mpr ⟨domM p_r, (mem_imageM defFn1_domM).mpr ⟨p_r, hpr_in_S, rfl⟩, ha1⟩⟩
    have haD : a ∈ₘ Dprevγ := hI_sub_Dprevγ a haI
    have hprc := (mem_levyColPoset_iff hlam.1).mp (hA.1 p_r hpr_A)
    have h1 : opairM a (p_r ⬝ₘ a) ∈ₘ restrictM p_r Dprevγ :=
      mem_restrictM.mpr ⟨opairM_appM_mem hprc.1 ha1, a, haD, p_r ⬝ₘ a, rfl⟩
    rw [hpr_res] at h1
    exact (appM_eq_of_mem hqc.1 (mem_restrictM.mp h1).1).symm
  obtain ⟨hu_mem, hu_le1, hu_le2⟩ := levyCol_union_compat hlam.1 (hA.1 p_r hpr_A) (hA.1 q hqA) hagr
  exact hA.2 p_r q hpr_A hqA hne ⟨p_r ∪ₘ q, hu_mem, hu_le1, hu_le2⟩

/-! ### 2. Full-Support Levy Collapse Slice & Product Posets -/

/-- `IsInaccSeqM κ_seq`: `κ_seq` is a strictly increasing `ω`-sequence of strongly inaccessible
cardinals strictly above `ω₁`. -/
def IsInaccSeqM (κ_seq : M) : Prop :=
  IsStrictIncSeqM (omegaM M) (ranM κ_seq) κ_seq ∧
    ∀ i : M, i ∈ₘ omegaM M →
      IsStronglyInaccessibleM (κ_seq ⬝ₘ i) ∧ succCardM (omegaM M) ∈ₘ (κ_seq ⬝ₘ i)

/-- Predecessor on `ωₘ`: sends `succOrdM j ↦ j` and `∅ₘ ↦ ∅ₘ`. -/
noncomputable def predOrdM (n : M) : M := sUnionM n

lemma defFn1_predOrdM : DefFn1 M (predOrdM (M := M)) := defFn1_sUnionM

lemma predOrdM_succ {j : M} (hj : IsOrdinalM j) : predOrdM (succOrdM j) = j := by
  apply extM; intro x
  rw [predOrdM, mem_sUnionM]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases mem_succOrdM.mp hy with rfl | hyj
    · exact hxy
    · exact hj.1 y hyj x hxy
  · intro hxj
    exact ⟨j, mem_succOrdM.mpr (Or.inl rfl), hxj⟩

/-- Collapse parameter `λ_i` at index `i ∈ₘ ωₘ`: `λ_0 = ω₁` and `λ_{j+1} = κ_j⁺`. -/
noncomputable def levyLam (κ_seq i : M) : M :=
  open Classical in
  if i = emptyM M then succCardM (omegaM M) else succCardM (κ_seq ⬝ₘ predOrdM i)

lemma defFn1_levyLam (κ_seq : M) : DefFn1 M (levyLam κ_seq) := by
  have hsucc : DefFn1 M (fun i => succCardM (κ_seq ⬝ₘ predOrdM i)) :=
    DefFn1.comp (DefFn1.comp defFn1_predOrdM (DefFn2.fix_left defFn2_appM κ_seq)) defFn1_succCardM
  refine (((Def2.of_def1_left (Def1.eq_const (emptyM M))).and
      (Def2.of_def1_right (Def1.eq_const (succCardM (omegaM M))))).or
    ((Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and hsucc)).iff_of_equiv fun i v => ?_
  dsimp only [levyLam]; split_ifs with h
  · exact ⟨fun h' => h'.elim (fun ⟨_, e⟩ => e.symm) (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e.symm⟩⟩
  · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) And.right, fun e => Or.inr ⟨h, e⟩⟩

lemma levyLam_zero (κ_seq : M) : levyLam κ_seq (emptyM M) = succCardM (omegaM M) := by
  dsimp only [levyLam]; simp

lemma levyLam_succ (κ_seq : M) {j : M} (hj : j ∈ₘ omegaM M) :
    levyLam κ_seq (succOrdM j) = succCardM (κ_seq ⬝ₘ j) := by
  dsimp only [levyLam]
  have hne : succOrdM j ≠ emptyM M := fun h => notMem_emptyM j (h ▸ mem_succOrdM.mpr (Or.inl rfl))
  simp only [hne, ↓reduceIte]
  rw [predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hj)]

lemma levyLam_isRegular {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) :
    IsRegularCardM (levyLam κ_seq i) := by
  rcases omegaM_eq_zero_or_succ hi with rfl | ⟨j, hj, rfl⟩
  · rw [levyLam_zero]; exact succCardM_isRegular ⟨omegaM_isCardinal, subM_refl _⟩
  · rw [levyLam_succ κ_seq hj]; exact succCardM_isRegular (hκ.2 j hj).1.1.1

lemma levyLam_lt_kappa {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) :
    levyLam κ_seq i ∈ₘ (κ_seq ⬝ₘ i) := by
  rcases omegaM_eq_zero_or_succ hi with rfl | ⟨j, hj, rfl⟩
  · rw [levyLam_zero]; exact (hκ.2 (emptyM M) mem_omegaM_zero).2
  · rw [levyLam_succ κ_seq hj]
    exact succCardM_mem_inacc (hκ.2 (succOrdM j) (mem_omegaM_succ hj)).1
      (hκ.2 j hj).1.1.1.1 (hκ.1.2 j (succOrdM j) hj (mem_omegaM_succ hj) (mem_succOrdM.mpr (Or.inl rfl)))

lemma levyLam_mono {κ_seq i j : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) (hj : j ∈ₘ omegaM M)
    (hle : i ⊆ₘ j) : levyLam κ_seq i ⊆ₘ levyLam κ_seq j := by
  rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hi) (isOrdinalM_mem omegaM_isOrdinal hj)).mp hle with hlt | rfl
  · have h_lt : levyLam κ_seq i ∈ₘ levyLam κ_seq j := by
      have hne0 : j ≠ emptyM M := fun h => notMem_emptyM i (h ▸ hlt)
      obtain ⟨j', hj', rfl⟩ := (omegaM_eq_zero_or_succ hj).resolve_left hne0
      rw [levyLam_succ κ_seq hj']
      have hsc := succCardM_spec (hκ.2 j' hj').1.1.1.1
      rcases mem_succOrdM.mp hlt with rfl | hij'
      · exact hsc.1.1.1 _ hsc.2.2.1 _ (levyLam_lt_kappa hκ hj')
      · have h1 : levyLam κ_seq i ∈ₘ (κ_seq ⬝ₘ i) := levyLam_lt_kappa hκ hi
        have h2 : (κ_seq ⬝ₘ i) ∈ₘ (κ_seq ⬝ₘ j') := hκ.1.2 i j' hi hj' hij'
        exact hsc.1.1.1 _ hsc.2.2.1 _ ((hκ.2 j' hj').1.1.1.1.1.1 _ h2 _ h1)
    exact (levyLam_isRegular hκ hj).1.1.1.1 _ h_lt
  · exact subM_refl _

/-- Ambient universe containing all coordinate Levy collapse conditions `⋃_{i ∈ₘ ωₘ} Col(λ_i, <κ_i)`. -/
noncomputable def levyAmbientM (κ_seq : M) : M :=
  powersetM ((sUnionM (ranM κ_seq) ×ₘ sUnionM (ranM κ_seq)) ×ₘ sUnionM (ranM κ_seq))

lemma levyCond_mem_ambient {κ_seq i c : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M)
    (hc : IsLevyCond (levyLam κ_seq i) (κ_seq ⬝ₘ i) c) : c ∈ₘ levyAmbientM κ_seq := by
  rw [levyAmbientM, mem_powersetM]
  intro z hz
  rcases mem_prodM.mp (hc.1.1 z hz) with ⟨a, ha, b, hb, rfl⟩
  rcases mem_prodM.mp (hc.2.1 a ha) with ⟨α, hα, ξ, hξ, rfl⟩
  have hκi_ran : (κ_seq ⬝ₘ i) ∈ₘ ranM κ_seq := mem_ranM.mpr ⟨i, opairM_appM_mem hκ.1.1 hi⟩
  have hαU : α ∈ₘ sUnionM (ranM κ_seq) := mem_sUnionM.mpr ⟨κ_seq ⬝ₘ i, hκi_ran, hα⟩
  have hξU : ξ ∈ₘ sUnionM (ranM κ_seq) :=
    mem_sUnionM.mpr ⟨κ_seq ⬝ₘ i, hκi_ran, (hκ.2 i hi).1.1.1.1.1.1 _ (levyLam_lt_kappa hκ hi) _ hξ⟩
  have hbU : b ∈ₘ sUnionM (ranM κ_seq) := mem_sUnionM.mpr ⟨κ_seq ⬝ₘ i, hκi_ran, hb⟩
  exact mem_prodM.mpr ⟨opairM α ξ, mem_prodM.mpr ⟨α, hαU, ξ, hξU, rfl⟩, b, hbU, rfl⟩

/-- Predicate for conditions in the full-support Levy slice `∏_{j ∈ₘ I} Col(λ_j, <κ_j)`. -/
def IsLevySliceCond (κ_seq I p : M) : Prop :=
  IsFuncM p I (levyAmbientM κ_seq) ∧ ∀ j : M, j ∈ₘ I → IsLevyCond (levyLam κ_seq j) (κ_seq ⬝ₘ j) (p ⬝ₘ j)

lemma def2_isLevyCond_param (κ_seq : M) :
    Def2 M (fun j c => IsLevyCond (levyLam κ_seq j) (κ_seq ⬝ₘ j) c) := by
  -- Use `Definable` directly on `(j, c)` with `lam = levyLam κ_seq j` and `μ = κ_seq ⬝ₘ j`!
  have h3_isLevy : Def3 M (fun lam μ p => IsLevyCond lam μ p) := by
    have h1 : Def3 M (fun _ μ p => IsFuncM p (domM p) μ) := by
      have h4 : Definable M (fun xs : Fin 4 → M => domM (xs 2) = xs 3 ∧ IsFuncM (xs 2) (xs 3) (xs 1)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) defFn1_domM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 1]) def3_isFuncM))
      exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h2 : Def3 M (fun lam μ p => domM p ⊆ₘ (μ ×ₘ lam)) := by
      have h5 : Definable M (fun xs : Fin 5 → M => (domM (xs 2) = xs 3 ∧ (xs 1 ×ₘ xs 0) = xs 4) ∧ xs 3 ⊆ₘ xs 4) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) defFn1_domM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 0, 4]) defFn2_prodM))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) def2_subM))
      have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h3 : Def3 M (fun lam _ p => CardLtM (domM p) lam) := by
      have h4 : Definable M (fun xs : Fin 4 → M => domM (xs 2) = xs 3 ∧ CardLtM (xs 3) (xs 0)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) defFn1_domM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) def2_cardLtM))
      exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h4 : Def3 M (fun _ _ p => ∀ α ξ : M, opairM α ξ ∈ₘ domM p →
        (α = emptyM M ∧ (p ⬝ₘ opairM α ξ) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (p ⬝ₘ opairM α ξ) ∈ₘ α)) := by
      have h1_p : Def1 M (fun p => ∀ α ξ : M, opairM α ξ ∈ₘ domM p →
          (α = emptyM M ∧ (p ⬝ₘ opairM α ξ) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (p ⬝ₘ opairM α ξ) ∈ₘ α)) := by
        have h3' : Definable M (fun xs : Fin 3 → M =>
            opairM (xs 1) (xs 2) ∈ₘ domM (xs 0) →
              (xs 1 = emptyM M ∧ (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) = emptyM M) ∨
              (emptyM M ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) ∈ₘ xs 1)) := by
          have hdom : Definable M (fun xs : Fin 3 → M => opairM (xs 1) (xs 2) ∈ₘ domM (xs 0)) := by
            have h5 : Definable M (fun xs : Fin 5 → M => (opairM (xs 1) (xs 2) = xs 3 ∧ domM (xs 0) = xs 4) ∧ xs 3 ∈ₘ xs 4) :=
              ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
                (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) defFn1_domM))).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
            have h4' := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
            exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          have hval0 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) = emptyM M) := by
            have h4' : Definable M (fun xs : Fin 4 → M => opairM (xs 1) (xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = emptyM M) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) (def2_of_def3_2 (emptyM M) defFn2_appM)))
            exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          have hvallt : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) ∈ₘ xs 1) := by
            have h5 : Definable M (fun xs : Fin 5 → M => (opairM (xs 1) (xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = xs 4) ∧ xs 4 ∈ₘ xs 1) :=
              ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
                (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 4]) defFn2_appM))).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 1]) Def2.mem))
            have h4' := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
            exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          exact hdom.imp
            (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const (emptyM M)))).and hval0).or
              ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.const_mem (emptyM M)))).and hvallt))
        exact (Definable.all (Definable.all h3')).iff_of_equiv fun xs => by simp [Fin.snoc]
      exact Def3.of_def1_2 h1_p
    exact h1.and (h2.and (h3.and h4))
  have h4 : Definable M (fun xs : Fin 4 → M =>
      (levyLam κ_seq (xs 0) = xs 2 ∧ (κ_seq ⬝ₘ xs 0) = xs 3) ∧ IsLevyCond (xs 2) (xs 3) (xs 1)) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) (defFn1_levyLam κ_seq))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) (DefFn2.fix_left defFn2_appM κ_seq)))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 1]) h3_isLevy))
  have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  exact (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]

lemma def1_isLevySliceCond (κ_seq I : M) : Def1 M (IsLevySliceCond κ_seq I) := by
  have h1 : Def1 M (fun p => IsFuncM p I (levyAmbientM κ_seq)) := by
    have h3 : Definable M (fun xs : Fin 3 → M => (xs 1 = I ∧ xs 2 = levyAmbientM κ_seq) ∧ IsFuncM (xs 0) (xs 1) (xs 2)) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const I))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const (levyAmbientM κ_seq))))).and
      def3_isFuncM
    have h2 := (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.ex h2).iff_of_equiv fun xs => by simp [Fin.snoc]
  have h2 : Def1 M (fun p => ∀ j : M, j ∈ₘ I → IsLevyCond (levyLam κ_seq j) (κ_seq ⬝ₘ j) (p ⬝ₘ j)) := by
    have h3 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ xs 1) = xs 2 ∧ IsLevyCond (levyLam κ_seq (xs 1)) (κ_seq ⬝ₘ xs 1) (xs 2)) :=
      Definable.and defFn2_appM
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) (def2_isLevyCond_param κ_seq)))
    exact Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const I)).imp ((Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]))
  exact h1.and h2

/-- Ordering on `levySlicePoset κ_seq I`: coordinatewise reverse inclusion `∀ j ∈ₘ I, p ⬝ₘ j ⊆ₘ q ⬝ₘ j`. -/
def levySliceLe (I q p : M) : Prop :=
  ∀ j : M, j ∈ₘ I → (p ⬝ₘ j) ⊆ₘ (q ⬝ₘ j)

lemma def2_levySliceLe (I : M) : Def2 M (levySliceLe I) := by
  have h5 : Definable M (fun xs : Fin 5 → M => ((xs 1 ⬝ₘ xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 2) = xs 4) ∧ xs 3 ⊆ₘ xs 4) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_appM)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 4]) defFn2_appM))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) def2_subM))
  have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  have h3 : Def3 M (fun q p j => (p ⬝ₘ j) ⊆ₘ (q ⬝ₘ j)) := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  exact Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const I)).imp h3)

/-- The full-support Levy collapse slice poset `∏_{j ∈ₘ I} Col(λ_j, <κ_j)` for any `I ⊆ₘ ωₘ`. -/
noncomputable def levySlicePoset {κ_seq I : M} (hκ : IsInaccSeqM κ_seq) (hI : I ⊆ₘ omegaM M) :
    ForcingPoset M where
  P := sepM (funsM I (levyAmbientM κ_seq)) (def1_isLevySliceCond κ_seq I)
  le := sepM ((sepM (funsM I (levyAmbientM κ_seq)) (def1_isLevySliceCond κ_seq I)) ×ₘ
              (sepM (funsM I (levyAmbientM κ_seq)) (def1_isLevySliceCond κ_seq I)))
    (def1_of_def2_fst_snd (def2_levySliceLe I))
  one := mkFuncM I (DefFn1.const (emptyM M))
  le_sub := sepM_sub _
  one_mem := by
    have h0_cond : ∀ j : M, j ∈ₘ I → IsLevyCond (levyLam κ_seq j) (κ_seq ⬝ₘ j) (emptyM M) := fun j hj =>
      (mem_levyColPoset_iff (levyLam_isRegular hκ (hI j hj)).1).mp (levyColPoset (μ := κ_seq ⬝ₘ j) (levyLam_isRegular hκ (hI j hj)).1).one_mem
    have h0_amb : emptyM M ∈ₘ levyAmbientM κ_seq := by
      rw [levyAmbientM, mem_powersetM]; exact fun _ h => (notMem_emptyM _ h).elim
    have hfn : IsFuncM (mkFuncM I (DefFn1.const (emptyM M))) I (levyAmbientM κ_seq) :=
      isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0_amb
    rw [mem_sepM, mem_funsM]
    refine ⟨hfn, hfn, fun j hj => ?_⟩
    rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    exact h0_cond j hj
  refl := fun p hp => by
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, p, hp, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact fun _ _ => subM_refl _⟩
  trans := fun p q r hpq hqr => by
    obtain ⟨hpq_p, h1⟩ := (mem_sepM _).mp hpq
    obtain ⟨hqr_p, h2⟩ := (mem_sepM _).mp hqr
    rw [fstM_opairM, sndM_opairM] at h1 h2
    have hp : p ∈ₘ sepM (funsM I (levyAmbientM κ_seq)) (def1_isLevySliceCond κ_seq I) := by
      rcases mem_prodM.mp hpq_p with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hr : r ∈ₘ sepM (funsM I (levyAmbientM κ_seq)) (def1_isLevySliceCond κ_seq I) := by
      rcases mem_prodM.mp hqr_p with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, r, hr, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact fun j hj => subM_trans (h2 j hj) (h1 j hj)⟩
  le_one := fun p hp => by
    have h0_amb : emptyM M ∈ₘ levyAmbientM κ_seq := by
      rw [levyAmbientM, mem_powersetM]; exact fun _ h => (notMem_emptyM _ h).elim
    have hfn : IsFuncM (mkFuncM I (DefFn1.const (emptyM M))) I (levyAmbientM κ_seq) :=
      isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0_amb
    have hone : mkFuncM I (DefFn1.const (emptyM M)) ∈ₘ sepM (funsM I (levyAmbientM κ_seq)) (def1_isLevySliceCond κ_seq I) := by
      rw [mem_sepM, mem_funsM]
      refine ⟨hfn, hfn, fun j hj => ?_⟩
      rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
      exact (mem_levyColPoset_iff (levyLam_isRegular hκ (hI j hj)).1).mp
        (levyColPoset (μ := κ_seq ⬝ₘ j) (levyLam_isRegular hκ (hI j hj)).1).one_mem
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨p, hp, mkFuncM I (DefFn1.const (emptyM M)), hone, rfl⟩, ?_⟩
    rw [fstM_opairM, sndM_opairM]
    intro j hj
    rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    exact fun _ h => (notMem_emptyM _ h).elim

lemma mem_levySlicePoset_iff {κ_seq I p : M} (hκ : IsInaccSeqM κ_seq) (hI : I ⊆ₘ omegaM M) :
    p ∈ₘ (levySlicePoset hκ hI).P ↔ IsLevySliceCond κ_seq I p := by
  dsimp only [levySlicePoset]; rw [mem_sepM, mem_funsM]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma ple_levySlicePoset_iff {κ_seq I q p : M} (hκ : IsInaccSeqM κ_seq) (hI : I ⊆ₘ omegaM M)
    (hq : q ∈ₘ (levySlicePoset hκ hI).P) (hp : p ∈ₘ (levySlicePoset hκ hI).P) :
    ple (levySlicePoset hκ hI) q p ↔ ∀ j : M, j ∈ₘ I → (p ⬝ₘ j) ⊆ₘ (q ⬝ₘ j) := by
  dsimp only [ple, levySlicePoset]; rw [mem_sepM]
  refine ⟨fun h => ?_, fun h => ⟨mem_prodM.mpr ⟨q, hq, p, hp, rfl⟩, ?_⟩⟩
  · have h' := h.2; rwa [fstM_opairM, sndM_opairM] at h'
  · rwa [fstM_opairM, sndM_opairM]

/-- **Closure of any Levy slice**: if `θ` is regular and `θ ⊆ₘ levyLam κ_seq j` for all `j ∈ₘ I`,
then `levySlicePoset hκ hI` is `θ`-closed! -/
theorem levySlice_isClosed {κ_seq I θ : M} (hκ : IsInaccSeqM κ_seq) (hI : I ⊆ₘ omegaM M)
    (hθ : IsRegularCardM θ) (hθ_le : ∀ j : M, j ∈ₘ I → θ ⊆ₘ levyLam κ_seq j) :
    IsKappaClosedM (levySlicePoset hκ hI) θ := by
  let ℙ := levySlicePoset hκ hI
  refine ⟨hθ.1, fun γ f hγord hγ hf hdec => ?_⟩
  -- Define `q ⬝ₘ j := ⋃_{α ∈ₘ γ} ((f ⬝ₘ α) ⬝ₘ j)` for each `j ∈ₘ I`!
  let coordFn : M → M := fun j => sUnionM (imageM γ (DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM j)))
  have hcoord_def : DefFn1 M coordFn := by
    have h3 : Def3 M (fun j C z => z ∈ₘ C ↔ ∃ α : M, α ∈ₘ γ ∧ z ∈ₘ ((f ⬝ₘ α) ⬝ₘ j)) := by
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ γ ∧ xs 2 ∈ₘ ((f ⬝ₘ xs 3) ⬝ₘ xs 0)) := by
        have h6 : Definable M (fun xs : Fin 6 → M =>
            ((f ⬝ₘ xs 3) = xs 4 ∧ (xs 4 ⬝ₘ xs 0) = xs 5) ∧ xs 2 ∈ₘ xs 5) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) (DefFn2.fix_left defFn2_appM f))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0, 5]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 5]) Def2.mem))
        have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have hm := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const γ))).and hm
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j C => by
      constructor
      · intro h; apply extM; intro z
        rw [mem_sUnionM]
        refine Iff.trans ?_ (h z).symm
        constructor
        · rintro ⟨X, hX, hzX⟩; rcases (mem_imageM _).mp hX with ⟨α, hαγ, rfl⟩; exact ⟨α, hαγ, hzX⟩
        · rintro ⟨α, hαγ, hzα⟩; exact ⟨(f ⬝ₘ α) ⬝ₘ j, (mem_imageM _).mpr ⟨α, hαγ, rfl⟩, hzα⟩
      · rintro rfl z; rw [mem_sUnionM]
        exact ⟨fun ⟨X, hX, hzX⟩ => let ⟨α, hαγ, heq⟩ := (mem_imageM _).mp hX; ⟨α, hαγ, heq ▸ hzX⟩,
               fun ⟨α, hαγ, hzα⟩ => ⟨(f ⬝ₘ α) ⬝ₘ j, (mem_imageM _).mpr ⟨α, hαγ, rfl⟩, hzα⟩⟩
  -- For each `j ∈ₘ I`, `coordFn j` is a lower bound in `Col(λ_j, <κ_j)` (by `levyCol_isClosed`!)!
  have hcoord_good : ∀ j : M, j ∈ₘ I →
      IsLevyCond (levyLam κ_seq j) (κ_seq ⬝ₘ j) (coordFn j) ∧
      ∀ α : M, α ∈ₘ γ → ((f ⬝ₘ α) ⬝ₘ j) ⊆ₘ coordFn j := fun j hj => by
    have hlamj := levyLam_isRegular hκ (hI j hj)
    have hcl := isKappaClosedM_mono (levyCol_isClosed (μ := κ_seq ⬝ₘ j) hlamj) hθ.1 (hθ_le j hj)
    let fj := mkFuncM γ (DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM j))
    have hfj_val : ∀ α : M, α ∈ₘ γ → ((f ⬝ₘ α) ⬝ₘ j) ∈ₘ (levyColPoset (μ := κ_seq ⬝ₘ j) hlamj.1).P := fun α hα =>
      (mem_levyColPoset_iff hlamj.1).mpr (((mem_levySlicePoset_iff hκ hI).mp (appM_mem hf hα)).2 j hj)
    have hfj_fn : IsFuncM fj γ (levyColPoset (μ := κ_seq ⬝ₘ j) hlamj.1).P := isFuncM_mkFuncM _ hfj_val
    have hfj_dec : ∀ α β : M, α ∈ₘ γ → β ∈ₘ γ → α ∈ₘ β →
        ple (levyColPoset (μ := κ_seq ⬝ₘ j) hlamj.1) (fj ⬝ₘ β) (fj ⬝ₘ α) := fun α β hα hβ hαβ => by
      rw [appM_mkFuncM _ hfj_val hα, appM_mkFuncM _ hfj_val hβ,
          ple_levyColPoset_iff hlamj.1 (hfj_val β hβ) (hfj_val α hα)]
      exact ((ple_levySlicePoset_iff hκ hI (appM_mem hf hβ) (appM_mem hf hα)).mp (hdec α β hα hβ hαβ)) j hj
    -- Note `sUnionM (ranM fj) = coordFn j`, and `levyCol_isClosed` actually produces `sUnionM (ranM fj)`!
    -- Even better: `hcl.2` gives SOME `r ∈ₘ Col(λ_j, <κ_j)` with `coordFn j ⊆ₘ r`, so `coordFn j` is a subset of a valid condition!
    obtain ⟨r, hr_mem, hr_bd⟩ := hcl.2 γ fj hγord hγ hfj_fn hfj_dec
    have hrc := (mem_levyColPoset_iff hlamj.1).mp hr_mem
    have hc_sub_r : coordFn j ⊆ₘ r := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨X, hX, hzX⟩
      rcases (mem_imageM _).mp hX with ⟨α, hα, rfl⟩
      have hsub := (ple_levyColPoset_iff hlamj.1 hr_mem (hfj_val α hα)).mp (by
        have h := hr_bd α hα; rwa [appM_mkFuncM _ hfj_val hα] at h)
      exact hsub z hzX
    have hdom_sub : domM (coordFn j) ⊆ₘ domM r := fun a ha => by
      rcases mem_domM.mp ha with ⟨b, hb⟩; exact mem_domM.mpr ⟨b, hc_sub_r _ hb⟩
    have hc_fn : IsFuncM (coordFn j) (domM (coordFn j)) (κ_seq ⬝ₘ j) := by
      refine ⟨fun z hz => ?_, fun a ha => ?_⟩
      · rcases mem_prodM.mp (hrc.1.1 z (hc_sub_r z hz)) with ⟨a, _, b, hb, rfl⟩
        exact mem_prodM.mpr ⟨a, mem_domM.mpr ⟨b, hz⟩, b, hb, rfl⟩
      · rcases mem_domM.mp ha with ⟨b, hb⟩
        obtain ⟨b0, hb0μ, hb0r, huniq⟩ := hrc.1.2 a (hdom_sub a ha)
        have hbeq : b = b0 := huniq b (hc_sub_r _ hb)
        exact ⟨b, hbeq ▸ hb0μ, hb, fun b' hb' => (huniq b' (hc_sub_r _ hb')).trans hbeq.symm⟩
    refine ⟨⟨hc_fn, subM_trans hdom_sub hrc.2.1,
      cardLtM_of_le_cardLtM hlamj.1 (cardLeM_of_subM hdom_sub) hrc.2.2.1, fun α ξ ha => ?_⟩, fun α hα z hz =>
      mem_sUnionM.mpr ⟨(f ⬝ₘ α) ⬝ₘ j, (mem_imageM _).mpr ⟨α, hα, rfl⟩, hz⟩⟩
    have heq : (coordFn j ⬝ₘ opairM α ξ) = (r ⬝ₘ opairM α ξ) :=
      appM_eq_of_mem hrc.1 (hc_sub_r _ (opairM_appM_mem hc_fn ha)) |>.symm
    rw [heq]; exact hrc.2.2.2 α ξ (hdom_sub _ ha)
  let q := mkFuncM I hcoord_def
  have hq_val : ∀ j : M, j ∈ₘ I → coordFn j ∈ₘ levyAmbientM κ_seq := fun j hj =>
    levyCond_mem_ambient hκ (hI j hj) (hcoord_good j hj).1
  have hq_mem : q ∈ₘ ℙ.P := by
    rw [mem_levySlicePoset_iff hκ hI]
    refine ⟨isFuncM_mkFuncM hcoord_def hq_val, fun j hj => ?_⟩
    rw [appM_mkFuncM hcoord_def hq_val hj]
    exact (hcoord_good j hj).1
  refine ⟨q, hq_mem, fun α hα => (ple_levySlicePoset_iff hκ hI hq_mem (appM_mem hf hα)).mpr fun j hj => ?_⟩
  rw [appM_mkFuncM hcoord_def hq_val hj]
  exact (hcoord_good j hj).2 α hα

/-- **Disjoint-union factoring isomorphism** for `levySlicePoset`: whenever `I₁ ∩ₘ I₂ = ∅ₘ`,
`levySlicePoset (I₁ ∪ₘ I₂) ≅ prodPoset (levySlicePoset I₁) (levySlicePoset I₂)`. -/
noncomputable def levySlice_split_iso {κ_seq I₁ I₂ : M} (hκ : IsInaccSeqM κ_seq)
    (hI₁ : I₁ ⊆ₘ omegaM M) (hI₂ : I₂ ⊆ₘ omegaM M) (hdisj : ∀ j : M, j ∈ₘ I₁ → ¬ (j ∈ₘ I₂)) :
    ForcingPosetIso
      (levySlicePoset hκ (show (I₁ ∪ₘ I₂) ⊆ₘ omegaM M from fun j hj => (mem_unionM.mp hj).elim (hI₁ j) (hI₂ j)))
      (prodPoset (levySlicePoset hκ hI₁) (levySlicePoset hκ hI₂)) := by
  let hU : (I₁ ∪ₘ I₂) ⊆ₘ omegaM M := fun j hj => (mem_unionM.mp hj).elim (hI₁ j) (hI₂ j)
  let ℙ := levySlicePoset hκ hU
  let ℚ₁ := levySlicePoset hκ hI₁
  let ℚ₂ := levySlicePoset hκ hI₂
  let Φ : M → M := fun p => opairM (restrictM p I₁) (restrictM p I₂)
  have hΦ_def : DefFn1 M Φ :=
    defFn1_comp_pair (DefFn2.fix_right defFn2_restrictM I₁) (DefFn2.fix_right defFn2_restrictM I₂) defFn2_opairM
  have hI₁_sub : I₁ ⊆ₘ (I₁ ∪ₘ I₂) := fun j hj => mem_unionM.mpr (Or.inl hj)
  have hI₂_sub : I₂ ⊆ₘ (I₁ ∪ₘ I₂) := fun j hj => mem_unionM.mpr (Or.inr hj)
  have hΦ_val : ∀ p : M, p ∈ₘ ℙ.P → Φ p ∈ₘ (prodPoset ℚ₁ ℚ₂).P := fun p hp => by
    have hpc := (mem_levySlicePoset_iff hκ hU).mp hp
    refine mem_prodM.mpr ⟨restrictM p I₁, (mem_levySlicePoset_iff hκ hI₁).mpr ⟨isFuncM_restrict hpc.1 hI₁_sub, fun j hj => ?_⟩,
      restrictM p I₂, (mem_levySlicePoset_iff hκ hI₂).mpr ⟨isFuncM_restrict hpc.1 hI₂_sub, fun j hj => ?_⟩, rfl⟩
    · rw [appM_restrict hpc.1 hI₁_sub hj]; exact hpc.2 j (hI₁_sub j hj)
    · rw [appM_restrict hpc.1 hI₂_sub hj]; exact hpc.2 j (hI₂_sub j hj)
  refine ⟨mkFuncM ℙ.P hΦ_def, ⟨⟨isFuncM_mkFuncM hΦ_def hΦ_val, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩, fun y hy => ?_⟩,
    fun q p hq hp => ?_, ?_⟩
  · rw [appM_mkFuncM hΦ_def hΦ_val hp₁, appM_mkFuncM hΦ_def hΦ_val hp₂] at heq
    obtain ⟨heq₁, heq₂⟩ := opairM_inj heq
    have hc₁ := (mem_levySlicePoset_iff hκ hU).mp hp₁
    have hc₂ := (mem_levySlicePoset_iff hκ hU).mp hp₂
    refine func_extM hc₁.1 hc₂.1 fun j hj => ?_
    rcases mem_unionM.mp hj with h1 | h2
    · rw [← appM_restrict hc₁.1 hI₁_sub h1, ← appM_restrict hc₂.1 hI₁_sub h1, heq₁]
    · rw [← appM_restrict hc₁.1 hI₂_sub h2, ← appM_restrict hc₂.1 hI₂_sub h2, heq₂]
  · rcases mem_prodM.mp hy with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    have hc₁ := (mem_levySlicePoset_iff hκ hI₁).mp hp₁
    have hc₂ := (mem_levySlicePoset_iff hκ hI₂).mp hp₂
    let p := p₁ ∪ₘ p₂
    have hp_fn : IsFuncM p (I₁ ∪ₘ I₂) (levyAmbientM κ_seq) := by
      refine ⟨fun z hz => (mem_unionM.mp hz).elim
        (fun h => by rcases mem_prodM.mp (hc₁.1.1 z h) with ⟨a, ha, b, hb, rfl⟩; exact mem_prodM.mpr ⟨a, hI₁_sub a ha, b, hb, rfl⟩)
        (fun h => by rcases mem_prodM.mp (hc₂.1.1 z h) with ⟨a, ha, b, hb, rfl⟩; exact mem_prodM.mpr ⟨a, hI₂_sub a ha, b, hb, rfl⟩),
        fun j hj => ?_⟩
      rcases mem_unionM.mp hj with h1 | h2
      · obtain ⟨b, hb, hmem, huniq⟩ := hc₁.1.2 j h1
        refine ⟨b, hb, mem_unionM.mpr (Or.inl hmem), fun b' hb' => (mem_unionM.mp hb').elim (huniq b') fun h => ?_⟩
        rcases mem_prodM.mp (hc₂.1.1 _ h) with ⟨j', hj', _, _, heq⟩
        exact (hdisj j h1 ((opairM_inj heq).1 ▸ hj')).elim
      · obtain ⟨b, hb, hmem, huniq⟩ := hc₂.1.2 j h2
        refine ⟨b, hb, mem_unionM.mpr (Or.inr hmem), fun b' hb' => (mem_unionM.mp hb').elim (fun h => ?_) (huniq b')⟩
        rcases mem_prodM.mp (hc₁.1.1 _ h) with ⟨j', hj', _, _, heq⟩
        exact (hdisj j ((opairM_inj heq).1 ▸ hj') h2).elim
    have hp_mem : p ∈ₘ ℙ.P := by
      rw [mem_levySlicePoset_iff hκ hU]
      refine ⟨hp_fn, fun j hj => ?_⟩
      rcases mem_unionM.mp hj with h1 | h2
      · have heq : (p ⬝ₘ j) = (p₁ ⬝ₘ j) := appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inl (opairM_appM_mem hc₁.1 h1)))
        rw [heq]; exact hc₁.2 j h1
      · have heq : (p ⬝ₘ j) = (p₂ ⬝ₘ j) := appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inr (opairM_appM_mem hc₂.1 h2)))
        rw [heq]; exact hc₂.2 j h2
    refine ⟨p, hp_mem, ?_⟩
    rw [appM_mkFuncM hΦ_def hΦ_val hp_mem]
    have hr₁ : restrictM p I₁ = p₁ := func_extM (isFuncM_restrict hp_fn hI₁_sub) hc₁.1 fun j hj => by
      rw [appM_restrict hp_fn hI₁_sub hj]; exact appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inl (opairM_appM_mem hc₁.1 hj)))
    have hr₂ : restrictM p I₂ = p₂ := func_extM (isFuncM_restrict hp_fn hI₂_sub) hc₂.1 fun j hj => by
      rw [appM_restrict hp_fn hI₂_sub hj]; exact appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inr (opairM_appM_mem hc₂.1 hj)))
    dsimp only [Φ]; rw [hr₁, hr₂]
  · rw [appM_mkFuncM hΦ_def hΦ_val hq, appM_mkFuncM hΦ_def hΦ_val hp]
    dsimp only [Φ]
    rw [ple_prodPoset_iff, ple_levySlicePoset_iff hκ hU hq hp]
    have hqc := (mem_levySlicePoset_iff hκ hU).mp hq
    have hpc := (mem_levySlicePoset_iff hκ hU).mp hp
    have hq₁ : restrictM q I₁ ∈ₘ ℚ₁.P := by
      rcases mem_prodM.mp (hΦ_val q hq) with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hp₁ : restrictM p I₁ ∈ₘ ℚ₁.P := by
      rcases mem_prodM.mp (hΦ_val p hp) with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hq₂ : restrictM q I₂ ∈ₘ ℚ₂.P := by
      rcases mem_prodM.mp (hΦ_val q hq) with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    have hp₂ : restrictM p I₂ ∈ₘ ℚ₂.P := by
      rcases mem_prodM.mp (hΦ_val p hp) with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    rw [ple_levySlicePoset_iff hκ hI₁ hq₁ hp₁, ple_levySlicePoset_iff hκ hI₂ hq₂ hp₂]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [appM_restrict hpc.1 hI₁_sub hj, appM_restrict hqc.1 hI₁_sub hj]; exact h j (hI₁_sub j hj)
      · rw [appM_restrict hpc.1 hI₂_sub hj, appM_restrict hqc.1 hI₂_sub hj]; exact h j (hI₂_sub j hj)
    · rintro ⟨h1, h2⟩ j hj
      rcases mem_unionM.mp hj with hj1 | hj2
      · have := h1 j hj1; rwa [appM_restrict hpc.1 hI₁_sub hj1, appM_restrict hqc.1 hI₁_sub hj1] at this
      · have := h2 j hj2; rwa [appM_restrict hpc.1 hI₂_sub hj2, appM_restrict hqc.1 hI₂_sub hj2] at this
  · rw [appM_mkFuncM hΦ_def hΦ_val ℙ.one_mem]
    dsimp only [Φ]
    have h0_amb : emptyM M ∈ₘ levyAmbientM κ_seq := by
      rw [levyAmbientM, mem_powersetM]; exact fun _ h => (notMem_emptyM _ h).elim
    have hfn_U : IsFuncM ℙ.one (I₁ ∪ₘ I₂) (levyAmbientM κ_seq) := ((mem_levySlicePoset_iff hκ hU).mp ℙ.one_mem).1
    have hr₁ : restrictM ℙ.one I₁ = ℚ₁.one :=
      func_extM (isFuncM_restrict hfn_U hI₁_sub) ((mem_levySlicePoset_iff hκ hI₁).mp ℚ₁.one_mem).1 fun j hj => by
        rw [appM_restrict hfn_U hI₁_sub hj]
        change (mkFuncM (I₁ ∪ₘ I₂) (DefFn1.const (emptyM M)) ⬝ₘ j) = (mkFuncM I₁ (DefFn1.const (emptyM M)) ⬝ₘ j)
        rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) (hI₁_sub j hj),
            appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    have hr₂ : restrictM ℙ.one I₂ = ℚ₂.one :=
      func_extM (isFuncM_restrict hfn_U hI₂_sub) ((mem_levySlicePoset_iff hκ hI₂).mp ℚ₂.one_mem).1 fun j hj => by
        rw [appM_restrict hfn_U hI₂_sub hj]
        change (mkFuncM (I₁ ∪ₘ I₂) (DefFn1.const (emptyM M)) ⬝ₘ j) = (mkFuncM I₂ (DefFn1.const (emptyM M)) ⬝ₘ j)
        rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) (hI₂_sub j hj),
            appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    rw [hr₁, hr₂]; rfl

/-- Full-support Levy collapse product `levyProdPoset hκ := ∏_{i ∈ₘ ωₘ} Col(λ_i, <κ_i)`. -/
noncomputable def levyProdPoset {κ_seq : M} (hκ : IsInaccSeqM κ_seq) : ForcingPoset M :=
  levySlicePoset hκ (subM_refl (omegaM M))

/-- Head Levy collapse `levyHeadPoset hκ hi := ∏_{j ≤ i} Col(λ_j, <κ_j)`. -/
noncomputable def levyHeadPoset {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) : ForcingPoset M :=
  levySlicePoset hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi))

/-- Tail Levy collapse `levyTailPoset hκ hi := ∏_{j > i} Col(λ_j, <κ_j)`. -/
noncomputable def levyTailPoset {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (_hi : i ∈ₘ omegaM M) : ForcingPoset M :=
  levySlicePoset (I := omegaM M \ₘ succOrdM i) hκ (fun _ hj => (mem_sdiffM.mp hj).1)

lemma levyProd_isOmega1Closed {κ_seq : M} (hκ : IsInaccSeqM κ_seq) :
    IsKappaClosedM (levyProdPoset hκ) (succCardM (omegaM M)) :=
  levySlice_isClosed hκ (subM_refl _) (succCardM_isRegular ⟨omegaM_isCardinal, subM_refl _⟩) fun j hj => by
    rw [← levyLam_zero κ_seq]
    exact levyLam_mono hκ mem_omegaM_zero hj (fun _ h => (notMem_emptyM _ h).elim)

lemma levyTail_isKappaISuccClosed {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) :
    IsKappaClosedM (levyTailPoset hκ hi) (succCardM (κ_seq ⬝ₘ i)) :=
  levySlice_isClosed hκ (fun j hj => (mem_sdiffM.mp hj).1) (succCardM_isRegular (hκ.2 i hi).1.1.1) fun j hj => by
    obtain ⟨hjω, hjnot⟩ := mem_sdiffM.mp hj
    have hle : succOrdM i ⊆ₘ j := by
      rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hi)) (isOrdinalM_mem omegaM_isOrdinal hjω) with h | h | h
      · exact (isOrdinalM_mem omegaM_isOrdinal hjω).1 _ h
      · rw [h]; exact subM_refl _
      · exact (hjnot h).elim
    rw [← levyLam_succ κ_seq hi]
    exact levyLam_mono hκ (mem_omegaM_succ hi) hjω hle

/-- Factoring `levyProdPoset hκ ≅ prodPoset (levyHeadPoset hκ hi) (levyTailPoset hκ hi)`. -/
noncomputable def levyProd_factor_iso {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) :
    ForcingPosetIso (levyProdPoset hκ) (prodPoset (levyHeadPoset hκ hi) (levyTailPoset hκ hi)) := by
  have hunion : (succOrdM i ∪ₘ (omegaM M \ₘ succOrdM i)) = omegaM M := extM fun j => by
    rw [mem_unionM, mem_sdiffM]
    exact ⟨fun h => h.elim (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi) j) And.left,
           fun hj => by by_cases h : j ∈ₘ succOrdM i; exact Or.inl h; exact Or.inr ⟨hj, h⟩⟩
  have hdisj : ∀ j : M, j ∈ₘ succOrdM i → ¬ (j ∈ₘ (omegaM M \ₘ succOrdM i)) :=
    fun j hj h => (mem_sdiffM.mp h).2 hj
  have hiso := levySlice_split_iso hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi)) (fun j hj => (mem_sdiffM.mp hj).1) hdisj
  have hpos_eq : levySlicePoset hκ (show (succOrdM i ∪ₘ (omegaM M \ₘ succOrdM i)) ⊆ₘ omegaM M from
      fun j hj => (mem_unionM.mp hj).elim (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi) j) (fun h => (mem_sdiffM.mp h).1)) =
      levyProdPoset hκ := by
    dsimp only [levyProdPoset]; congr 1
  exact hpos_eq ▸ hiso

/-- `levyHeadPoset hκ hi` has the `κ_i`-chain condition! -/
theorem levyHead_isKappaICC {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) :
    IsKappaCCM (levyHeadPoset hκ hi) (κ_seq ⬝ₘ i) := by
  -- Factor `levyHeadPoset hκ hi ≅ prodPoset (levySlicePoset hκ i) (levySlicePoset hκ {i})`,
  -- show `|levySlicePoset hκ i| < κ_i` and `levySlicePoset hκ {i} ≅ Col(λ_i, <κ_i)` is `κ_i`-c.c.!
  have hi_sub : i ⊆ₘ omegaM M := omegaM_isOrdinal.1 i hi
  have hsing_sub : singM i ⊆ₘ omegaM M := fun j hj => (mem_singM.mp hj) ▸ hi
  have hdisj : ∀ j : M, j ∈ₘ i → ¬ (j ∈ₘ singM i) := fun j hj hs => mem_irreflM i ((mem_singM.mp hs) ▸ hj)
  have hunion : (i ∪ₘ singM i) = succOrdM i := extM fun j => by
    rw [mem_unionM, mem_singM, mem_succOrdM]; tauto
  have hiso_raw := levySlice_split_iso hκ hi_sub hsing_sub hdisj
  have hpos_eq : levySlicePoset hκ (show (i ∪ₘ singM i) ⊆ₘ omegaM M from
      fun j hj => (mem_unionM.mp hj).elim (hi_sub j) (hsing_sub j)) = levyHeadPoset hκ hi := by
    dsimp only [levyHeadPoset]; congr 1
  let iso_split : ForcingPosetIso (levyHeadPoset hκ hi)
      (prodPoset (levySlicePoset hκ hi_sub) (levySlicePoset hκ hsing_sub)) := hpos_eq ▸ hiso_raw
  -- Step 1: `CardLtM (levySlicePoset hκ hi_sub).P (κ_seq ⬝ₘ i)`!
  have hsmall : CardLtM (levySlicePoset hκ hi_sub).P (κ_seq ⬝ₘ i) := by
    have hκi := (hκ.2 i hi).1
    have hex_bound : ∃ μ : M, μ ∈ₘ (κ_seq ⬝ₘ i) ∧ ∀ j : M, j ∈ₘ i → (κ_seq ⬝ₘ j) ⊆ₘ μ := by
      rcases omegaM_eq_zero_or_succ hi with rfl | ⟨i', hi', rfl⟩
      · exact ⟨emptyM M, hκi.1.1.2 _ mem_omegaM_zero, fun _ h => (notMem_emptyM _ h).elim⟩
      · refine ⟨κ_seq ⬝ₘ i', hκ.1.2 i' (succOrdM i') hi' (mem_omegaM_succ hi') (mem_succOrdM.mpr (Or.inl rfl)), fun j hj => ?_⟩
        rcases mem_succOrdM.mp hj with rfl | hji'
        · exact subM_refl _
        · exact (hκ.2 i' hi').1.1.1.1.1.1 _ (hκ.1.2 j i' (omegaM_isOrdinal.1 _ hi' j hji') hi' hji')
    obtain ⟨μ, hμ_lt, hμ_bd⟩ := hex_bound
    let Box := powersetM ((μ ×ₘ μ) ×ₘ μ)
    have hp_sub : (levySlicePoset hκ hi_sub).P ⊆ₘ powersetM (i ×ₘ Box) := fun p hp => by
      have hpc := (mem_levySlicePoset_iff hκ hi_sub).mp hp
      rw [mem_powersetM]
      intro z hz
      rcases mem_prodM.mp (hpc.1.1 z hz) with ⟨j, hj, c, _, rfl⟩
      have hceq : (p ⬝ₘ j) = c := appM_eq_of_mem hpc.1 hz
      have hcj := hceq ▸ hpc.2 j hj
      refine mem_prodM.mpr ⟨j, hj, c, mem_powersetM.mpr fun w hw => ?_, rfl⟩
      rcases mem_prodM.mp (hcj.1.1 w hw) with ⟨a, ha, b, hb, rfl⟩
      rcases mem_prodM.mp (hcj.2.1 a ha) with ⟨α, hα, ξ, hξ, rfl⟩
      have hξκ : ξ ∈ₘ (κ_seq ⬝ₘ j) := (hκ.2 j (hi_sub j hj)).1.1.1.1.1.1 _ (levyLam_lt_kappa hκ (hi_sub j hj)) _ hξ
      exact mem_prodM.mpr ⟨opairM α ξ, mem_prodM.mpr ⟨α, hμ_bd j hj α hα, ξ, hμ_bd j hj ξ hξκ, rfl⟩,
        b, hμ_bd j hj b hb, rfl⟩
    have hBox_lt : CardLtM Box (κ_seq ⬝ₘ i) :=
      cardLtM_powerset_inacc hκi
        (cardLtM_prod hκi.1.1 hκi.2.1
          (cardLtM_prod hκi.1.1 hκi.2.1 (cardLtM_of_mem_cardinal hκi.1.1 hμ_lt) (cardLtM_of_mem_cardinal hκi.1.1 hμ_lt))
          (cardLtM_of_mem_cardinal hκi.1.1 hμ_lt))
    have hi_lt : CardLtM i (κ_seq ⬝ₘ i) := cardLtM_of_mem_cardinal hκi.1.1 (hκi.1.1.2 i hi)
    exact cardLtM_of_le_cardLtM hκi.1.1 (cardLeM_of_subM hp_sub)
      (cardLtM_powerset_inacc hκi (cardLtM_prod hκi.1.1 hκi.2.1 hi_lt hBox_lt))
  -- Step 2: `levySlicePoset hκ hsing_sub` is `κ_i`-c.c. (isomorphic to `Col(λ_i, <κ_i)` via `p ↦ p ⬝ₘ i`!)
  have hsing_cc : IsKappaCCM (levySlicePoset hκ hsing_sub) (κ_seq ⬝ₘ i) := by
    have hcol_cc := levyCol_isMuCC (levyLam_isRegular hκ hi) (hκ.2 i hi).1 (levyLam_lt_kappa hκ hi)
    refine ⟨(hκ.2 i hi).1.1.1, fun A hA => ?_⟩
    let ev : M → M := fun p => p ⬝ₘ i
    have hev_def : DefFn1 M ev := DefFn2.fix_right defFn2_appM i
    obtain ⟨B, hB_mem⟩ := image_exists hev_def A
    have hB_anti : IsAntichainM (levyColPoset (μ := κ_seq ⬝ₘ i) (levyLam_isRegular hκ hi).1) B := by
      refine ⟨fun c hc => ?_, fun c₁ c₂ hc₁ hc₂ hne ⟨r, hr, hr₁, hr₂⟩ => ?_⟩
      · rcases (hB_mem c).mp hc with ⟨p, hpA, rfl⟩
        exact (mem_levyColPoset_iff _).mpr (((mem_levySlicePoset_iff hκ hsing_sub).mp (hA.1 p hpA)).2 i (mem_singM.mpr rfl))
      · rcases (hB_mem c₁).mp hc₁ with ⟨p₁, hp₁A, rfl⟩
        rcases (hB_mem c₂).mp hc₂ with ⟨p₂, hp₂A, rfl⟩
        have hp_ne : p₁ ≠ p₂ := fun h => hne (h ▸ rfl)
        have hrc := (mem_levyColPoset_iff _).mp hr
        let q := mkFuncM (singM i) (DefFn1.const r)
        have hr_amb : r ∈ₘ levyAmbientM κ_seq := levyCond_mem_ambient hκ hi hrc
        have hq_mem : q ∈ₘ (levySlicePoset hκ hsing_sub).P := by
          rw [mem_levySlicePoset_iff hκ hsing_sub]
          refine ⟨isFuncM_mkFuncM _ fun _ _ => hr_amb, fun j hj => ?_⟩
          rw [mem_singM.mp hj, appM_mkFuncM _ (fun _ _ => hr_amb) (mem_singM.mpr rfl)]
          exact hrc
        refine hA.2 p₁ p₂ hp₁A hp₂A hp_ne ⟨q, hq_mem, ?_, ?_⟩
        · refine (ple_levySlicePoset_iff hκ hsing_sub hq_mem (hA.1 p₁ hp₁A)).mpr fun j hj => ?_
          rw [mem_singM.mp hj, appM_mkFuncM _ (fun _ _ => hr_amb) (mem_singM.mpr rfl)]
          exact (ple_levyColPoset_iff _ hr ((mem_levyColPoset_iff _).mpr (((mem_levySlicePoset_iff hκ hsing_sub).mp (hA.1 p₁ hp₁A)).2 i (mem_singM.mpr rfl)))).mp hr₁
        · refine (ple_levySlicePoset_iff hκ hsing_sub hq_mem (hA.1 p₂ hp₂A)).mpr fun j hj => ?_
          rw [mem_singM.mp hj, appM_mkFuncM _ (fun _ _ => hr_amb) (mem_singM.mpr rfl)]
          exact (ple_levyColPoset_iff _ hr ((mem_levyColPoset_iff _).mpr (((mem_levySlicePoset_iff hκ hsing_sub).mp (hA.1 p₂ hp₂A)).2 i (mem_singM.mpr rfl)))).mp hr₂
    have hA_le_B : CardLeM A B := by
      refine ⟨mkFuncM A hev_def, isFuncM_mkFuncM hev_def fun p hp => (hB_mem _).mpr ⟨p, hp, rfl⟩, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
      rw [appM_mkFuncM hev_def (fun p hp => (hB_mem _).mpr ⟨p, hp, rfl⟩) hp₁,
          appM_mkFuncM hev_def (fun p hp => (hB_mem _).mpr ⟨p, hp, rfl⟩) hp₂] at heq
      exact func_extM ((mem_levySlicePoset_iff hκ hsing_sub).mp (hA.1 p₁ hp₁)).1
        ((mem_levySlicePoset_iff hκ hsing_sub).mp (hA.1 p₂ hp₂)).1 fun j hj => (mem_singM.mp hj).symm ▸ heq
    exact cardLtM_of_le_cardLtM (hκ.2 i hi).1.1.1 hA_le_B (hcol_cc.2 B hB_anti)
  -- Step 3: Transport `μ`-c.c. back across `iso_split`!
  have hprod_cc := prod_small_cc (hκ.2 i hi).1.1 hsmall hsing_cc
  refine ⟨(hκ.2 i hi).1.1.1, fun A hA => ?_⟩
  let eFn : M → M := fun p => iso_split.e ⬝ₘ p
  have heFn_def : DefFn1 M eFn := DefFn2.fix_left defFn2_appM iso_split.e
  obtain ⟨B, hB_mem⟩ := image_exists heFn_def A
  have hB_anti : IsAntichainM (prodPoset (levySlicePoset hκ hi_sub) (levySlicePoset hκ hsing_sub)) B := by
    refine ⟨fun q hq => ?_, fun q₁ q₂ hq₁ hq₂ hne ⟨r, hr, hr₁, hr₂⟩ => ?_⟩
    · rcases (hB_mem q).mp hq with ⟨p, hpA, rfl⟩; exact iso_split.map_mem (hA.1 p hpA)
    · rcases (hB_mem q₁).mp hq₁ with ⟨p₁, hp₁A, rfl⟩
      rcases (hB_mem q₂).mp hq₂ with ⟨p₂, hp₂A, rfl⟩
      have hp_ne : p₁ ≠ p₂ := fun h => hne (h ▸ rfl)
      obtain ⟨r₀, hr₀, rfl⟩ := iso_split.isBij.2 r hr
      exact hA.2 p₁ p₂ hp₁A hp₂A hp_ne ⟨r₀, hr₀,
        (iso_split.map_le r₀ p₁ hr₀ (hA.1 p₁ hp₁A)).mpr hr₁,
        (iso_split.map_le r₀ p₂ hr₀ (hA.1 p₂ hp₂A)).mpr hr₂⟩
  have hA_le_B : CardLeM A B := by
    refine ⟨mkFuncM A heFn_def, isFuncM_mkFuncM heFn_def fun p hp => (hB_mem _).mpr ⟨p, hp, rfl⟩, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
    rw [appM_mkFuncM heFn_def (fun p hp => (hB_mem _).mpr ⟨p, hp, rfl⟩) hp₁,
        appM_mkFuncM heFn_def (fun p hp => (hB_mem _).mpr ⟨p, hp, rfl⟩) hp₂] at heq
    exact iso_split.isBij.1.2 p₁ (hA.1 p₁ hp₁) p₂ (hA.1 p₂ hp₂) heq
  exact cardLtM_of_le_cardLtM (hκ.2 i hi).1.1.1 hA_le_B (hprod_cc.2 B hB_anti)

/-! ### 3. Cardinal Structure & `ℵ`-Values in `M₂ := ForcingExt (levyProdPoset hκ) hG₂` -/

/-- `levyProdPoset` preserves `ω₁`. -/
theorem levyProd_preserves_omega1 [Countable M] {κ_seq : M} (hκ : IsInaccSeqM κ_seq)
    {G : Set M} (hG : IsGenericFilter (levyProdPoset hκ) G) :
    IsCardinalM (embedG (levyProdPoset hκ) hG (succCardM (omegaM M))) :=
  kappaClosed_preserves_cardinals_le (levyProdPoset hκ) hG (levyProd_isOmega1Closed hκ)
    (succCardM_spec (omegaM_isCardinal (M := M))).1 (subM_refl _)

/-- `levyProdPoset` preserves every `κ_i` as a cardinal. -/
theorem levyProd_preserves_kappa_i [Countable M] {κ_seq i : M} (hκ : IsInaccSeqM κ_seq)
    (hi : i ∈ₘ omegaM M) {G : Set M} (hG : IsGenericFilter (levyProdPoset hκ) G) :
    IsCardinalM (embedG (levyProdPoset hκ) hG (κ_seq ⬝ₘ i)) := by
  let iso := levyProd_factor_iso hκ hi
  rw [iso.cardinal_iff_of_posetIso hG (κ_seq ⬝ₘ i)]
  have hsc := succCardM_spec (hκ.2 i hi).1.1.1.1
  have htail_cl : IsKappaClosedM (levyTailPoset hκ hi) (κ_seq ⬝ₘ i) :=
    isKappaClosedM_mono (levyTail_isKappaISuccClosed hκ hi) (hκ.2 i hi).1.1.1 (hsc.1.1.1 _ hsc.2.2.1)
  exact (prod_cc_closed_preserves_regular (iso.isGenericFilter_push hG)
    (levyHead_isKappaICC hκ hi) htail_cl (hκ.2 i hi).1.1 (subM_refl _)).1.1

/-- `levyProdPoset` preserves every `κ_i⁺` as a cardinal. -/
theorem levyProd_preserves_kappa_i_succ [Countable M] {κ_seq i : M} (hκ : IsInaccSeqM κ_seq)
    (hi : i ∈ₘ omegaM M) {G : Set M} (hG : IsGenericFilter (levyProdPoset hκ) G) :
    IsCardinalM (embedG (levyProdPoset hκ) hG (succCardM (κ_seq ⬝ₘ i))) := by
  let iso := levyProd_factor_iso hκ hi
  rw [iso.cardinal_iff_of_posetIso hG (succCardM (κ_seq ⬝ₘ i))]
  have hsc := succCardM_spec (hκ.2 i hi).1.1.1.1
  exact (prod_cc_closed_preserves_regular (iso.isGenericFilter_push hG)
    (levyHead_isKappaICC hκ hi) (levyTail_isKappaISuccClosed hκ hi)
    (succCardM_isRegular (hκ.2 i hi).1.1.1) (hsc.1.1.1 _ hsc.2.2.1)).1.1

/-- `levyProdPoset` collapses every ordinal `α` with `levyLam κ_seq i ∈ₘ α ∈ₘ κ_seq ⬝ₘ i` to size `≤ levyLam κ_seq i`. -/
theorem levyProd_collapses_between [Countable M] {κ_seq i α : M} (hκ : IsInaccSeqM κ_seq)
    (hi : i ∈ₘ omegaM M) {G : Set M} (hG : IsGenericFilter (levyProdPoset hκ) G)
    (hgt : levyLam κ_seq i ∈ₘ α) (hlt : α ∈ₘ (κ_seq ⬝ₘ i)) :
    ¬ IsCardinalM (embedG (levyProdPoset hκ) hG α) := by
  let ℙ := levyProdPoset hκ
  let lam := levyLam κ_seq i
  have hlam := levyLam_isRegular hκ hi
  have hκi := (hκ.2 i hi).1
  have hαord : IsOrdinalM α := isOrdinalM_mem hκi.1.1.1.1 hlt
  have h0α : emptyM M ∈ₘ α := hαord.1 _ hgt _ (hlam.1.2 _ mem_omegaM_zero)
  -- Build the generic surjection `g : embedG lam ↠ embedG α` inside `ForcingExt ℙ hG` from `G(i)`!
  let Gcol : ForcingExt ℙ hG :=
    sUnionM (imageM (mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩) (DefFn2.fix_right defFn2_appM (embedG ℙ hG i)))
  have hGcol_mem : ∀ z : ForcingExt ℙ hG, z ∈ₘ Gcol ↔
      ∃ p : M, p ∈ G ∧ z ∈ₘ embedG ℙ hG (p ⬝ₘ i) := fun z => by
    dsimp only [Gcol]; rw [mem_sUnionM]
    constructor
    · rintro ⟨C, hCimg, hzC⟩
      rcases (mem_imageM _).mp hCimg with ⟨q, hqG, rfl⟩
      rcases (mem_Gdot_iff ℙ hG q).mp hqG with ⟨p, hpG, rfl⟩
      have hpc := (mem_levySlicePoset_iff hκ (subM_refl _)).mp (hG.sub_P p hpG)
      rw [embedG_appM ℙ hG hpc.1 hi] at hzC
      exact ⟨p, hpG, hzC⟩
    · rintro ⟨p, hpG, hzp⟩
      have hpc := (mem_levySlicePoset_iff hκ (subM_refl _)).mp (hG.sub_P p hpG)
      refine ⟨embedG ℙ hG (p ⬝ₘ i), (mem_imageM _).mpr ⟨embedG ℙ hG p, (mem_Gdot_iff ℙ hG _).mpr ⟨p, hpG, rfl⟩,
        embedG_appM ℙ hG hpc.1 hi⟩, hzp⟩
  -- Define `g(ξ) := Gcol ⬝ₘ opairM (embedG α) ξ` for `ξ ∈ₘ embedG lam` (with default `∅ₘ` if not in `domM Gcol`):
  let gFn : ForcingExt ℙ hG → ForcingExt ℙ hG := fun ξ =>
    open Classical in
    if opairM (embedG ℙ hG α) ξ ∈ₘ domM Gcol then Gcol ⬝ₘ opairM (embedG ℙ hG α) ξ else emptyM (ForcingExt ℙ hG)
  have hg_def : DefFn1 (ForcingExt ℙ hG) gFn := by
    have hcond : Def1 (ForcingExt ℙ hG) (fun ξ => opairM (embedG ℙ hG α) ξ ∈ₘ domM Gcol) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_opairM (embedG ℙ hG α)) (Def1.mem_const (domM Gcol))
    have hbr : DefFn1 (ForcingExt ℙ hG) (fun ξ => Gcol ⬝ₘ opairM (embedG ℙ hG α) ξ) :=
      DefFn1.comp (DefFn2.fix_left defFn2_opairM (embedG ℙ hG α)) (DefFn2.fix_left defFn2_appM Gcol)
    refine (((Def2.of_def1_left hcond).and hbr).or
      ((Def2.of_def1_left hcond.not).and (Def2.of_def1_right (Def1.eq_const (emptyM _))))).iff_of_equiv fun ξ v => ?_
    dsimp only [gFn]; split_ifs with h
    · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) (fun ⟨_, e⟩ => e.symm), fun e => Or.inr ⟨h, e.symm⟩⟩
  -- `Gcol` is single-valued (any two `p₁, p₂ ∈ G` have a common extension `r ∈ G`)!
  have hGcol_uniq : ∀ a b₁ b₂ : ForcingExt ℙ hG, opairM a b₁ ∈ₘ Gcol → opairM a b₂ ∈ₘ Gcol → b₁ = b₂ := by
    intro a b₁ b₂ h1 h2
    rcases (hGcol_mem _).mp h1 with ⟨p₁, hp₁G, hb₁⟩
    rcases (hGcol_mem _).mp h2 with ⟨p₂, hp₂G, hb₂⟩
    obtain ⟨r, hrG, hr₁, hr₂⟩ := hG.compat hp₁G hp₂G
    have hsub₁ := (ple_levySlicePoset_iff hκ (subM_refl _) (hG.sub_P r hrG) (hG.sub_P p₁ hp₁G)).mp hr₁ i hi
    have hsub₂ := (ple_levySlicePoset_iff hκ (subM_refl _) (hG.sub_P r hrG) (hG.sub_P p₂ hp₂G)).mp hr₂ i hi
    have hrc := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hG.sub_P r hrG)).2 i hi
    have hr1 : opairM a b₁ ∈ₘ embedG ℙ hG (r ⬝ₘ i) := (embedG_subM ℙ hG).mpr hsub₁ _ hb₁
    have hr2 : opairM a b₂ ∈ₘ embedG ℙ hG (r ⬝ₘ i) := (embedG_subM ℙ hG).mpr hsub₂ _ hb₂
    have hrfn : IsFuncM (embedG ℙ hG (r ⬝ₘ i)) (embedG ℙ hG (domM (r ⬝ₘ i))) (embedG ℙ hG (κ_seq ⬝ₘ i)) :=
      (embedG_isFuncM ℙ hG).mpr hrc.1
    exact (appM_eq_of_mem hrfn hr1).symm.trans (appM_eq_of_mem hrfn hr2)
  have hg_val : ∀ ξ : ForcingExt ℙ hG, ξ ∈ₘ embedG ℙ hG lam → gFn ξ ∈ₘ embedG ℙ hG α := fun ξ _ => by
    dsimp only [gFn]; split_ifs with h
    · rcases mem_domM.mp h with ⟨b, hb⟩
      have heq : (Gcol ⬝ₘ opairM (embedG ℙ hG α) ξ) = b := appM_eq_of_unique hb fun b' hb' => hGcol_uniq _ _ _ hb' hb
      rw [heq]
      rcases (hGcol_mem _).mp hb with ⟨p, hpG, hbp⟩
      have hpc := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hG.sub_P p hpG)).2 i hi
      rcases (mem_embedG_iff ℙ hG _ _).mp hbp with ⟨w, hwp, hweq⟩
      rcases mem_prodM.mp (hpc.1.1 w hwp) with ⟨a₀, ha₀, b₀, _, rfl⟩
      rw [embedG_opairM ℙ hG] at hweq
      obtain ⟨ha₀eq, hb₀eq⟩ := opairM_inj hweq
      rcases mem_prodM.mp (hpc.2.1 a₀ ha₀) with ⟨α₀, _, ξ₀, _, rfl⟩
      rw [embedG_opairM ℙ hG] at ha₀eq
      have hα₀ : α₀ = α := (embedG_inj ℙ hG).mp (opairM_inj ha₀eq).1.symm
      have hb₀_app : ((p ⬝ₘ i) ⬝ₘ opairM α₀ ξ₀) = b₀ := appM_eq_of_mem hpc.1 hwp
      rcases hpc.2.2.2 α₀ ξ₀ ha₀ with ⟨hα0, _⟩ | ⟨_, hltb⟩
      · exact (notMem_emptyM _ ((hα₀ ▸ hα0) ▸ h0α)).elim
      · rw [hb₀eq, ← hb₀_app, ← hα₀]; exact (embedG_mem_iff ℙ hG).mpr hltb
    · rw [← embedG_emptyM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr h0α
  have hg_surj : ∀ y : ForcingExt ℙ hG, y ∈ₘ embedG ℙ hG α →
      ∃ ξ : ForcingExt ℙ hG, ξ ∈ₘ embedG ℙ hG lam ∧ (mkFuncM (embedG ℙ hG lam) hg_def ⬝ₘ ξ) = y := by
    intro y hy
    rcases (mem_embedG_iff ℙ hG y α).mp hy with ⟨β, hβα, rfl⟩
    -- Density of `D_β := {p ∈ₘ ℙ.P | ∃ ξ ∈ₘ lam, opairM (opairM α ξ) β ∈ₘ (p ⬝ₘ i)}`:
    have hD_def : Def1 M (fun p => ∃ ξ : M, ξ ∈ₘ lam ∧ opairM (opairM α ξ) β ∈ₘ (p ⬝ₘ i)) := by
      have h2 : Def2 M (fun p ξ => opairM (opairM α ξ) β ∈ₘ (p ⬝ₘ i)) := by
        have h5 : Definable M (fun xs : Fin 5 → M =>
            ((opairM α (xs 1) = xs 2 ∧ opairM (xs 2) β = xs 3) ∧ (xs 0 ⬝ₘ i) = xs 4) ∧ xs 3 ∈ₘ xs 4) :=
          (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) (DefFn2.fix_left defFn2_opairM α))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) (DefFn2.fix_right defFn2_opairM β)))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) (DefFn2.fix_right defFn2_appM i)))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
        have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]
      exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const lam)).and h2)
    obtain ⟨D, hD_mem⟩ := sep_exists hD_def ℙ.P
    have hD_dense : IsDenseM ℙ D := by
      refine ⟨fun p hp => ((hD_mem p).mp hp).1, fun p hp => ?_⟩
      have hpc := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hp
      have hpi := hpc.2 i hi
      -- Pick `ξ ∈ₘ lam` with `opairM α ξ ∉ₘ domM (p ⬝ₘ i)` (exists since `|domM (p ⬝ₘ i)| < lam`!)
      let used := imageM (domM (p ⬝ₘ i)) defFn1_sndM
      have hused_lt : CardLtM used lam :=
        cardLtM_of_le_cardLtM hlam.1 (cardLeM_imageM defFn1_sndM fun _ => mem_imageM defFn1_sndM) hpi.2.2.1
      have hex_ξ : ∃ ξ : M, ξ ∈ₘ lam ∧ ¬ (ξ ∈ₘ used) := by
        by_contra hall; push Not at hall
        exact hused_lt.2 (cardLeM_antisymm hused_lt.1 (cardLeM_of_subM hall))
      obtain ⟨ξ, hξlam, hξunused⟩ := hex_ξ
      have hnot_dom : ¬ (opairM α ξ ∈ₘ domM (p ⬝ₘ i)) := fun h =>
        hξunused ((mem_imageM defFn1_sndM).mpr ⟨opairM α ξ, h, sndM_opairM α ξ⟩)
      -- Add `opairM (opairM α ξ) β` to `p ⬝ₘ i`!
      let c_sing := singM (opairM (opairM α ξ) β)
      have hcs_mem : c_sing ∈ₘ (levyColPoset (μ := κ_seq ⬝ₘ i) hlam.1).P := by
        rw [mem_levyColPoset_iff hlam.1]
        have hdom_cs : domM c_sing = singM (opairM α ξ) := extM fun a => by
          rw [mem_domM, mem_singM]
          exact ⟨fun ⟨b, hb⟩ => (opairM_inj (mem_singM.mp hb)).1, fun h => ⟨β, mem_singM.mpr (h ▸ rfl)⟩⟩
        have hcs_fn : IsFuncM c_sing (domM c_sing) (κ_seq ⬝ₘ i) := by
          refine ⟨fun z hz => ?_, fun a ha => ?_⟩
          · rw [mem_singM.mp hz]; exact mem_prodM.mpr ⟨opairM α ξ, hdom_cs.symm ▸ mem_singM.mpr rfl,
              β, hκi.1.1.1.1.1 α hlt β hβα, rfl⟩
          · have haeq : a = opairM α ξ := mem_singM.mp (hdom_cs ▸ ha)
            rw [haeq]
            exact ⟨β, hκi.1.1.1.1.1 α hlt β hβα, mem_singM.mpr rfl, fun b' hb' => (opairM_inj (mem_singM.mp hb')).2⟩
        refine ⟨hcs_fn, fun a ha => ?_, ?_, fun α' ξ' ha => ?_⟩
        · have haeq : a = opairM α ξ := mem_singM.mp (hdom_cs ▸ ha)
          rw [haeq]; exact mem_prodM.mpr ⟨α, hlt, ξ, hξlam, rfl⟩
        · rw [hdom_cs]
          have hfin : IsFiniteM (singM (opairM α ξ)) := by
            have : singM (opairM α ξ) = insertM (opairM α ξ) (emptyM M) := extM fun z => by
              rw [mem_singM, mem_insertM]; exact ⟨Or.inl, fun h => h.elim id (fun h0 => (notMem_emptyM _ h0).elim)⟩
            rw [this]; exact isFiniteM_insert isFiniteM_empty
          exact cardM_lt_iff.mp (by rw [cardM_eq_self hlam.1.1]; exact hlam.1.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin))
        · obtain ⟨rfl, rfl⟩ := opairM_inj (mem_singM.mp (hdom_cs ▸ ha))
          rw [appM_eq_of_mem hcs_fn (mem_singM.mpr rfl)]
          exact Or.inr ⟨h0α, hβα⟩
      have hpi_mem : (p ⬝ₘ i) ∈ₘ (levyColPoset (μ := κ_seq ⬝ₘ i) hlam.1).P := (mem_levyColPoset_iff hlam.1).mpr hpi
      obtain ⟨hu_mem, hu_le1, _⟩ := levyCol_union_compat hlam.1 hpi_mem hcs_mem fun a ha1 ha2 => by
        rcases mem_domM.mp ha2 with ⟨b, hb⟩
        exact (hnot_dom ((opairM_inj (mem_singM.mp hb)).1 ▸ ha1)).elim
      let c_new := (p ⬝ₘ i) ∪ₘ c_sing
      have hcn_cond := (mem_levyColPoset_iff hlam.1).mp hu_mem
      have hcn_amb : c_new ∈ₘ levyAmbientM κ_seq := levyCond_mem_ambient hκ hi hcn_cond
      let qFn : M → M := fun j => open Classical in if j = i then c_new else p ⬝ₘ j
      have hq_def : DefFn1 M qFn := by
        refine (((Def2.of_def1_left (Def1.eq_const i)).and (Def2.of_def1_right (Def1.eq_const c_new))).or
          ((Def2.of_def1_left (Def1.eq_const i).not).and (DefFn2.fix_left defFn2_appM p))).iff_of_equiv fun j v => ?_
        dsimp only [qFn]; split_ifs with h
        · exact ⟨fun h' => h'.elim (fun ⟨_, e⟩ => e.symm) (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e.symm⟩⟩
        · exact ⟨fun h' => h'.elim (fun ⟨hp', _⟩ => (h hp').elim) And.right, fun e => Or.inr ⟨h, e⟩⟩
      let q := mkFuncM (omegaM M) hq_def
      have hq_val : ∀ j : M, j ∈ₘ omegaM M → qFn j ∈ₘ levyAmbientM κ_seq := fun j hj => by
        dsimp only [qFn]; split_ifs with h
        · exact hcn_amb
        · exact appM_mem hpc.1 hj
      have hq_mem : q ∈ₘ ℙ.P := by
        change q ∈ₘ (levySlicePoset hκ (subM_refl (omegaM M))).P
        rw [mem_levySlicePoset_iff hκ (subM_refl _)]
        refine ⟨isFuncM_mkFuncM hq_def hq_val, fun j hj => ?_⟩
        rw [appM_mkFuncM hq_def hq_val hj]; dsimp only [qFn]; split_ifs with h
        · subst h; exact hcn_cond
        · exact hpc.2 j hj
      refine ⟨q, (hD_mem q).mpr ⟨hq_mem, ξ, hξlam, ?_⟩, (ple_levySlicePoset_iff hκ (subM_refl _) hq_mem hp).mpr fun j hj => ?_⟩
      · rw [appM_mkFuncM hq_def hq_val hi]; dsimp only [qFn]; simp only [↓reduceIte]
        exact mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))
      · rw [appM_mkFuncM hq_def hq_val hj]; dsimp only [qFn]; split_ifs with h
        · subst h; exact (ple_levyColPoset_iff hlam.1 hu_mem hpi_mem).mp hu_le1
        · exact subM_refl _
    obtain ⟨p, hpG, hpD⟩ := hG.generic D hD_dense
    obtain ⟨ξ, hξlam, hmem_pi⟩ := ((hD_mem p).mp hpD).2
    refine ⟨embedG ℙ hG ξ, (embedG_mem_iff ℙ hG).mpr hξlam, ?_⟩
    rw [appM_mkFuncM hg_def hg_val ((embedG_mem_iff ℙ hG).mpr hξlam)]
    have hpair_Gcol : opairM (opairM (embedG ℙ hG α) (embedG ℙ hG ξ)) (embedG ℙ hG β) ∈ₘ Gcol := by
      rw [← embedG_opairM ℙ hG, ← embedG_opairM ℙ hG]
      exact (hGcol_mem _).mpr ⟨p, hpG, (embedG_mem_iff ℙ hG).mpr hmem_pi⟩
    dsimp only [gFn]
    have hdom_in : opairM (embedG ℙ hG α) (embedG ℙ hG ξ) ∈ₘ domM Gcol := mem_domM.mpr ⟨embedG ℙ hG β, hpair_Gcol⟩
    simp only [hdom_in, ↓reduceIte]
    exact appM_eq_of_unique hpair_Gcol fun b' hb' => hGcol_uniq _ _ _ hb' hpair_Gcol
  -- Hence `CardLeM (embedG α) (embedG lam)` while `embedG lam ∈ₘ embedG α`, so `embedG α` is NOT a cardinal!
  intro hα_card
  have hle : CardLeM (embedG ℙ hG α) (embedG ℙ hG lam) :=
    cardLeM_of_surj (isFuncM_mkFuncM hg_def hg_val) hg_surj
  exact not_cardLeM_of_ord_lt hα_card ((embedG_mem_iff ℙ hG).mpr hgt) hle

/-- **Exact `ℵ`-values in `M₂ := ForcingExt (levyProdPoset hκ) hG₂`**:
for every `i ∈ₘ ωₘ`, `ℵ_{2i+2}^{M₂} = embedG (κ_seq ⬝ₘ i)`, `ℵ_{2i+3}^{M₂} = embedG (κ_seq ⬝ₘ i)⁺`,
and `ℵ_ω^{M₂} = embedG (sUnionM (ranM κ_seq))`! -/
theorem levyProd_aleph_values [Countable M] {κ_seq : M} (hκ : IsInaccSeqM κ_seq)
    {G : Set M} (hG : IsGenericFilter (levyProdPoset hκ) G) :
    (∀ i : M, i ∈ₘ omegaM M →
      (alephSeqM (ForcingExt (levyProdPoset hκ) hG) ⬝ₘ
        succOrdM (succOrdM (doubleM (embedG (levyProdPoset hκ) hG i)))) =
          embedG (levyProdPoset hκ) hG (κ_seq ⬝ₘ i) ∧
      (alephSeqM (ForcingExt (levyProdPoset hκ) hG) ⬝ₘ
        succOrdM (succOrdM (succOrdM (doubleM (embedG (levyProdPoset hκ) hG i))))) =
          embedG (levyProdPoset hκ) hG (succCardM (κ_seq ⬝ₘ i))) ∧
    alephOmegaM (ForcingExt (levyProdPoset hκ) hG) =
      embedG (levyProdPoset hκ) hG (sUnionM (ranM κ_seq)) := by
  let ℙ := levyProdPoset hκ
  -- Helper 1: `succCardM (embedG (levyLam κ_seq i)) = embedG (κ_seq ⬝ₘ i)` for every `i ∈ₘ ωₘ`!
  have hsucc_lam : ∀ i : M, i ∈ₘ omegaM M →
      succCardM (embedG ℙ hG (levyLam κ_seq i)) = embedG ℙ hG (κ_seq ⬝ₘ i) := by
    intro i hi
    have hlam_card : IsCardinalM (embedG ℙ hG (levyLam κ_seq i)) := by
      rcases omegaM_eq_zero_or_succ hi with rfl | ⟨j, hj, rfl⟩
      · rw [levyLam_zero]; exact levyProd_preserves_omega1 hκ hG
      · rw [levyLam_succ κ_seq hj]; exact levyProd_preserves_kappa_i_succ hκ hj hG
    have hκi_card : IsCardinalM (embedG ℙ hG (κ_seq ⬝ₘ i)) := levyProd_preserves_kappa_i hκ hi hG
    refine succCardM_unique (M := ForcingExt ℙ hG) (succCardM_spec hlam_card)
      ⟨hκi_card, hlam_card, (embedG_mem_iff ℙ hG).mpr (levyLam_lt_kappa hκ hi), fun c hc hccard => ?_⟩
    rcases (mem_embedG_iff ℙ hG c _).mp hc with ⟨c₀, hc₀, rfl⟩
    rcases ord_trichotomy (isOrdinalM_mem (hκ.2 i hi).1.1.1.1.1 hc₀) (levyLam_isRegular hκ hi).1.1.1 with h | h | h
    · exact ((embedG_isOrdinalM ℙ hG).mpr (levyLam_isRegular hκ hi).1.1.1).1 _ ((embedG_mem_iff ℙ hG).mpr h)
    · rw [h]; exact subM_refl _
    · exact (levyProd_collapses_between hκ hi hG h hc₀ hccard).elim
  -- Helper 2: `succCardM (embedG (κ_seq ⬝ₘ i)) = embedG (succCardM (κ_seq ⬝ₘ i))` for every `i ∈ₘ ωₘ`!
  have hsucc_κi : ∀ i : M, i ∈ₘ omegaM M →
      succCardM (embedG ℙ hG (κ_seq ⬝ₘ i)) = embedG ℙ hG (succCardM (κ_seq ⬝ₘ i)) := by
    intro i hi
    have hκi_card := levyProd_preserves_kappa_i hκ hi hG
    have hκis_card := levyProd_preserves_kappa_i_succ hκ hi hG
    have hscM := succCardM_spec (hκ.2 i hi).1.1.1.1
    refine succCardM_unique (M := ForcingExt ℙ hG) (succCardM_spec hκi_card)
      ⟨hκis_card, hκi_card, (embedG_mem_iff ℙ hG).mpr hscM.2.2.1, fun c hc hccard => ?_⟩
    rcases (mem_embedG_iff ℙ hG c _).mp hc with ⟨c₀, hc₀, rfl⟩
    exact (embedG_subM ℙ hG).mpr (hscM.2.2.2 c₀ hc₀ (embedG_isCardinalM_down ℙ hG hccard))
  -- Helper 3: `alephSeqM M₂ ⬝ₘ 1 = embedG (succCardM (omegaM M))`!
  have haleph1 : (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (emptyM (ForcingExt ℙ hG))) =
      embedG ℙ hG (succCardM (omegaM M)) := by
    rw [alephSeqM_succ mem_omegaM_zero, alephSeqM_zero, ← embedG_omegaM ℙ hG]
    have hscM := succCardM_spec (omegaM_isCardinal (M := M))
    refine succCardM_unique (M := ForcingExt ℙ hG) (succCardM_spec (by rw [embedG_omegaM ℙ hG]; exact omegaM_isCardinal))
      ⟨levyProd_preserves_omega1 hκ hG, by rw [embedG_omegaM ℙ hG]; exact omegaM_isCardinal,
       (embedG_mem_iff ℙ hG).mpr hscM.2.2.1, fun c hc hccard => ?_⟩
    rcases (mem_embedG_iff ℙ hG c _).mp hc with ⟨c₀, hc₀, rfl⟩
    exact (embedG_subM ℙ hG).mpr (hscM.2.2.2 c₀ hc₀ (embedG_isCardinalM_down ℙ hG hccard))
  -- Prove the `∀ i ∈ₘ omegaM M` formula by `omegaM_ind` in `ForcingExt ℙ hG`!
  have hall : ∀ i : M, i ∈ₘ omegaM M →
      (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (doubleM (embedG ℙ hG i)))) = embedG ℙ hG (κ_seq ⬝ₘ i) ∧
      (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (succOrdM (doubleM (embedG ℙ hG i))))) =
        embedG ℙ hG (succCardM (κ_seq ⬝ₘ i)) := by
    -- Lift to `∀ i' ∈ₘ omegaM (ForcingExt ℙ hG)`!
    have hP : Def1 (ForcingExt ℙ hG) (fun i' =>
        (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (doubleM i'))) = (embedG ℙ hG κ_seq ⬝ₘ i') ∧
        (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (succOrdM (doubleM i')))) =
          succCardM (embedG ℙ hG κ_seq ⬝ₘ i')) := by
      have hd2 : DefFn1 (ForcingExt ℙ hG) (fun i' => succOrdM (succOrdM (doubleM i'))) :=
        DefFn1.comp (DefFn1.comp defFn1_doubleM defFn1_succOrdM) defFn1_succOrdM
      have hd3 : DefFn1 (ForcingExt ℙ hG) (fun i' => succOrdM (succOrdM (succOrdM (doubleM i')))) :=
        DefFn1.comp hd2 defFn1_succOrdM
      have heq1 : Def1 (ForcingExt ℙ hG) (fun i' =>
          (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (doubleM i'))) = (embedG ℙ hG κ_seq ⬝ₘ i')) := by
        have h2 : Def2 (ForcingExt ℙ hG) (fun i' v =>
            (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (doubleM i'))) = v ∧ (embedG ℙ hG κ_seq ⬝ₘ i') = v) :=
          (DefFn1.comp hd2 (DefFn2.fix_left defFn2_appM (alephSeqM (ForcingExt ℙ hG)))).and
            (DefFn2.fix_left defFn2_appM (embedG ℙ hG κ_seq))
        exact (Def1.ex_of_def2 h2).iff_of_equiv fun i' =>
          ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨embedG ℙ hG κ_seq ⬝ₘ i', h, rfl⟩⟩
      have heq2 : Def1 (ForcingExt ℙ hG) (fun i' =>
          (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (succOrdM (doubleM i')))) =
            succCardM (embedG ℙ hG κ_seq ⬝ₘ i')) := by
        have h2 : Def2 (ForcingExt ℙ hG) (fun i' v =>
            (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (succOrdM (doubleM i')))) = v ∧
              succCardM (embedG ℙ hG κ_seq ⬝ₘ i') = v) :=
          (DefFn1.comp hd3 (DefFn2.fix_left defFn2_appM (alephSeqM (ForcingExt ℙ hG)))).and
            (DefFn1.comp (DefFn2.fix_left defFn2_appM (embedG ℙ hG κ_seq)) defFn1_succCardM)
        exact (Def1.ex_of_def2 h2).iff_of_equiv fun i' =>
          ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨succCardM (embedG ℙ hG κ_seq ⬝ₘ i'), h, rfl⟩⟩
      exact heq1.and heq2
    have hind : ∀ i' : ForcingExt ℙ hG, i' ∈ₘ omegaM (ForcingExt ℙ hG) →
        (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (doubleM i'))) = (embedG ℙ hG κ_seq ⬝ₘ i') ∧
        (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (succOrdM (doubleM i')))) =
          succCardM (embedG ℙ hG κ_seq ⬝ₘ i') := by
      refine omegaM_ind hP ?_ ?_
      · rw [doubleM_zero, alephSeqM_succ (mem_omegaM_succ mem_omegaM_zero), haleph1,
            ← embedG_emptyM ℙ hG, embedG_appM ℙ hG hκ.1.1 mem_omegaM_zero]
        have h0 := hsucc_lam (emptyM M) mem_omegaM_zero
        rw [levyLam_zero] at h0
        refine ⟨h0, ?_⟩
        rw [embedG_emptyM ℙ hG, alephSeqM_succ (mem_omegaM_succ (mem_omegaM_succ mem_omegaM_zero)),
            alephSeqM_succ (mem_omegaM_succ mem_omegaM_zero), haleph1, h0]
      · intro k' hk' ⟨ih1, ih2⟩
        rw [← embedG_omegaM ℙ hG] at hk'
        rcases (mem_embedG_iff ℙ hG k' (omegaM M)).mp hk' with ⟨k, hk, rfl⟩
        have h2k_om : doubleM (embedG ℙ hG k) ∈ₘ omegaM (ForcingExt ℙ hG) :=
          doubleM_mem_omegaM (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hk)
        have hd_succ : doubleM (succOrdM (embedG ℙ hG k)) = succOrdM (succOrdM (doubleM (embedG ℙ hG k))) :=
          doubleM_succ (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hk)
        have hpart1 : (alephSeqM (ForcingExt ℙ hG) ⬝ₘ succOrdM (succOrdM (doubleM (succOrdM (embedG ℙ hG k))))) =
            (embedG ℙ hG κ_seq ⬝ₘ succOrdM (embedG ℙ hG k)) := by
          rw [hd_succ, alephSeqM_succ (mem_omegaM_succ (mem_omegaM_succ (mem_omegaM_succ h2k_om))), ih2,
              embedG_appM ℙ hG hκ.1.1 hk, hsucc_κi k hk, ← embedG_succOrdM ℙ hG,
              embedG_appM ℙ hG hκ.1.1 (mem_omegaM_succ hk), ← levyLam_succ κ_seq hk]
          exact hsucc_lam (succOrdM k) (mem_omegaM_succ hk)
        refine ⟨hpart1, ?_⟩
        rw [alephSeqM_succ (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (mem_omegaM_succ (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hk))))), hpart1]
    intro i hi
    have hi' : embedG ℙ hG i ∈ₘ omegaM (ForcingExt ℙ hG) := by
      rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hi
    obtain ⟨h1, h2⟩ := hind (embedG ℙ hG i) hi'
    rw [embedG_appM ℙ hG hκ.1.1 hi] at h1 h2
    exact ⟨h1, h2.trans (hsucc_κi i hi)⟩
  refine ⟨hall, ?_⟩
  -- Show `alephOmegaM M₂ = embedG (sUnionM (ranM κ_seq))`!
  apply extM; intro x
  rw [mem_alephOmegaM_iff, mem_embedG_iff ℙ hG]
  constructor
  · rintro ⟨n', hn', hx⟩
    rw [← embedG_omegaM ℙ hG] at hn'
    rcases (mem_embedG_iff ℙ hG n' (omegaM M)).mp hn' with ⟨n, hn, rfl⟩
    -- Note `n ∈ₘ succOrdM (succOrdM (doubleM n))`!
    have hn_le_2n2 : embedG ℙ hG n ∈ₘ succOrdM (succOrdM (doubleM (embedG ℙ hG n))) := by
      have hsub : embedG ℙ hG n ⊆ₘ doubleM (embedG ℙ hG n) := by
        -- Prove `∀ m ∈ₘ ωₘ, m ⊆ₘ doubleM m`!
        have hPm : Def1 (ForcingExt ℙ hG) (fun m => m ⊆ₘ doubleM m) := by
          have h2 : Def2 (ForcingExt ℙ hG) (fun m d => doubleM m = d ∧ m ⊆ₘ d) :=
            defFn1_doubleM.and def2_subM
          exact (Def1.ex_of_def2 h2).iff_of_equiv fun m =>
            ⟨fun ⟨d, hd, hs⟩ => hd ▸ hs, fun hs => ⟨doubleM m, rfl, hs⟩⟩
        refine omegaM_ind hPm (fun _ h => (notMem_emptyM _ h).elim) (fun m hm ihm => ?_)
          (embedG ℙ hG n) (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn)
        rw [doubleM_succ hm]
        intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzm
        · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM hm))).mp ihm with h | h
          · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr h)))
          · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl h)))
        · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (ihm z hzm))))
      rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn))
          (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn)))).mp hsub with h | h
      · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr h)))
      · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl h)))
    have hlt_aleph : (alephSeqM (ForcingExt ℙ hG) ⬝ₘ embedG ℙ hG n) ⊆ₘ embedG ℙ hG (κ_seq ⬝ₘ n) := by
      rw [← (hall n hn).1]
      exact alephSeqM_mono (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn)
        (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn))))
        ((isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn))))).1 _ hn_le_2n2)
    have hxκn : x ∈ₘ embedG ℙ hG (κ_seq ⬝ₘ n) := hlt_aleph x hx
    rcases (mem_embedG_iff ℙ hG x _).mp hxκn with ⟨x₀, hx₀, rfl⟩
    exact ⟨x₀, mem_sUnionM.mpr ⟨κ_seq ⬝ₘ n, mem_ranM.mpr ⟨n, opairM_appM_mem hκ.1.1 hn⟩, hx₀⟩, rfl⟩
  · rintro ⟨x₀, hx₀, rfl⟩
    rcases mem_sUnionM.mp hx₀ with ⟨y, hyran, hx₀y⟩
    rcases mem_ranM.mp hyran with ⟨i, hi⟩
    have hiω : i ∈ₘ omegaM M := by rcases mem_prodM.mp (hκ.1.1.1 _ hi) with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hyeq : (κ_seq ⬝ₘ i) = y := appM_eq_of_mem hκ.1.1 hi
    refine ⟨succOrdM (succOrdM (doubleM (embedG ℙ hG i))),
      mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hiω))), ?_⟩
    rw [(hall i hiω).1, hyeq]
    exact (embedG_mem_iff ℙ hG).mpr hx₀y

end Collapse
end Erdos623
