/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.PrikryBridge

/-!
# Ground-Model Base Levy Poset & Prikry Absoluteness Helpers (`LevyBase`)

For a measurable cardinal `κ` with normal ultrafilter `U`, Prikry forcing `ℙ₁ := prikryPoset hκ hωκ hU`,
and any finite stem `s ∈ₘ finSubM (inaccGtM κ)` of cardinality `d := cardM s`:

1. **`succCardFnM κ`** and **`prikry_embedG_succCardM`**: cardinal successors below `κ` are
   preserved by `embedG ℙ₁ hG`.
2. **`prikry_embedG_isLevyCond`** and **`prikry_isLevyCond_in_ground`**: Levy collapse
   conditions below `κ` are absolute between `M` and `ForcingExt ℙ₁ hG` and add no new bounded
   conditions.
3. **`baseLam s`** and **`levyBasePoset hκ hs`**: the ground-model Levy product on the first `d`
   coordinates indexed by `ordCollapseM s`, proven to be `ω₁`-closed (`levyBasePoset_closed`)
   and strictly smaller than `baseLam s` (`levyBasePoset_small`).
4. **`concatHeadTail d u v`**: definable concatenation of a base condition `u` on `d` with a
   tail condition `v` on `n` into a single head condition on `addM d n`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Cardinal Successors and Levy Conditions under Prikry Forcing -/

/-- The ground-model cardinal-successor lookup table `α ↦ succCardM α` on `inaccGtM κ`. -/
noncomputable def succCardFnM (κ : M) : M :=
  mkFuncM (inaccGtM κ) defFn1_succCardM

lemma succCardFnM_spec {κ : M} (hκ : IsStronglyInaccessibleM κ) :
    IsFuncM (succCardFnM κ) (inaccGtM κ) κ ∧
      ∀ α : M, α ∈ₘ inaccGtM κ → (succCardFnM κ ⬝ₘ α) = succCardM α :=
  ⟨isFuncM_mkFuncM defFn1_succCardM (fun _ hα =>
      succCardM_mem_inacc hκ (mem_inaccGtM.mp hα).2.1.1.1.1 (mem_inaccGtM.mp hα).1),
   fun _ hα => appM_mkFuncM defFn1_succCardM (fun _ h =>
      succCardM_mem_inacc hκ (mem_inaccGtM.mp h).2.1.1.1.1 (mem_inaccGtM.mp h).1) hα⟩

/-- Prikry forcing preserves `succCardM α` for every cardinal `α ∈ₘ κ`! -/
lemma prikry_embedG_succCardM [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) {α : M} (hα_card : IsCardinalM α) :
    embedG (prikryPoset hκ hωκ hU) hG (succCardM α) =
      succCardM (embedG (prikryPoset hκ hωκ hU) hG α) := by
  let ℙ := prikryPoset hκ hωκ hU
  have hscM := succCardM_spec hα_card
  have hαE : IsCardinalM (embedG ℙ hG α) := prikry_preserves_cardinals hκ hωκ hU hG hα_card
  have hscE := succCardM_spec hαE
  have hcard : IsCardinalM (embedG ℙ hG (succCardM α)) :=
    prikry_preserves_cardinals hκ hωκ hU hG hscM.1
  have hα_lt : embedG ℙ hG α ∈ₘ embedG ℙ hG (succCardM α) :=
    (embedG_mem_iff ℙ hG).mpr hscM.2.2.1
  refine succCardM_unique (M := ForcingExt ℙ hG) ⟨hcard, hαE, hα_lt, fun c hc hccard => ?_⟩ hscE
  rcases (mem_embedG_iff ℙ hG c _).mp hc with ⟨c₀, hc₀, rfl⟩
  have hc₀_card : IsCardinalM c₀ := embedG_isCardinalM_down ℙ hG hccard
  exact (embedG_subM ℙ hG).mpr (hscM.2.2.2 c₀ hc₀ hc₀_card)

/-- For `lam, kap ∈ₘ κ`, `IsLevyCond` is absolute under `embedG` for Prikry forcing! -/
lemma prikry_embedG_isLevyCond [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) {lam kap c : M}
    (hlam_inf : IsInfCardinalM lam) (hlam_κ : lam ∈ₘ κ)
    (hkap_ord : IsOrdinalM kap) (hkap_κ : kap ∈ₘ κ) :
    IsLevyCond (embedG (prikryPoset hκ hωκ hU) hG lam) (embedG (prikryPoset hκ hωκ hU) hG kap)
      (embedG (prikryPoset hκ hωκ hU) hG c) ↔ IsLevyCond lam kap c := by
  let ℙ := prikryPoset hκ hωκ hU
  have hlamE : IsInfCardinalM (embedG ℙ hG lam) :=
    ⟨prikry_preserves_cardinals hκ hωκ hU hG hlam_inf.1,
     by rw [← embedG_omegaM ℙ hG]; exact (embedG_subM ℙ hG).mpr hlam_inf.2⟩
  have hkapE : IsOrdinalM (embedG ℙ hG kap) := (embedG_isOrdinalM ℙ hG).mpr hkap_ord
  rw [isLevyCond_iff_realize hlamE hkapE, isLevyCond_iff_realize hlam_inf hkap_ord]
  constructor
  · rintro ⟨hmem, huniq, μ_ext, hμ_lt, g_ext, hg_fn, hg_surj⟩
    refine ⟨fun p hp => ?_, fun a v₁ v₂ h1 h2 => ?_, ?_⟩
    · obtain ⟨αe, hαe, βe, hβe, ve, hve, hpeq⟩ := hmem (embedG ℙ hG p) ((embedG_mem_iff ℙ hG).mpr hp)
      rcases (mem_embedG_iff ℙ hG αe kap).mp hαe with ⟨α, hα, rfl⟩
      rcases (mem_embedG_iff ℙ hG βe lam).mp hβe with ⟨β, hβ, rfl⟩
      have hve_M : ∃ v : M, (((∀ z : M, ¬ z ∈ₘ α) ∧ (∀ z : M, ¬ z ∈ₘ v)) ∨ v ∈ₘ α) ∧ ve = embedG ℙ hG v := by
        rcases hve with ⟨hα0, hv0⟩ | hvα
        · refine ⟨emptyM M, Or.inl ⟨fun z hz => hα0 (embedG ℙ hG z) ((embedG_mem_iff ℙ hG).mpr hz), notMem_emptyM⟩, ?_⟩
          rw [embedG_emptyM ℙ hG]; exact eq_emptyM_iff.mpr hv0
        · rcases (mem_embedG_iff ℙ hG ve α).mp hvα with ⟨v, hvα', rfl⟩
          exact ⟨v, Or.inr hvα', rfl⟩
      obtain ⟨v, hv_ok, rfl⟩ := hve_M
      rw [← embedG_opairM ℙ hG, ← embedG_opairM ℙ hG] at hpeq
      exact ⟨α, hα, β, hβ, v, hv_ok, (embedG_inj ℙ hG).mp hpeq⟩
    · exact (embedG_inj ℙ hG).mp (huniq (embedG ℙ hG a) (embedG ℙ hG v₁) (embedG ℙ hG v₂)
        (embedG_opairM ℙ hG a v₁ ▸ (embedG_mem_iff ℙ hG).mpr h1)
        (embedG_opairM ℙ hG a v₂ ▸ (embedG_mem_iff ℙ hG).mpr h2))
    · rcases (mem_embedG_iff ℙ hG μ_ext lam).mp hμ_lt with ⟨μ, hμ, rfl⟩
      have hμ_κ : μ ∈ₘ κ := hκ.1.1.1 lam hlam_κ μ hμ
      -- Notice `c ⊆ₘ ((kap ×ₘ lam) ×ₘ kap)` so `|c| < κ` (since `κ` is strongly inaccessible)!
      have hc_sub : c ⊆ₘ ((kap ×ₘ lam) ×ₘ kap) := fun p hp => by
        obtain ⟨αe, hαe, βe, hβe, ve, hve, hpeq⟩ := hmem (embedG ℙ hG p) ((embedG_mem_iff ℙ hG).mpr hp)
        rcases (mem_embedG_iff ℙ hG αe kap).mp hαe with ⟨α, hα, rfl⟩
        rcases (mem_embedG_iff ℙ hG βe lam).mp hβe with ⟨β, hβ, rfl⟩
        have hv_kap : ∃ v : M, v ∈ₘ kap ∧ ve = embedG ℙ hG v := by
          rcases hve with ⟨hα0, hv0⟩ | hvα
          · have hα_eq : α = emptyM M := eq_emptyM_iff.mpr fun z hz => hα0 (embedG ℙ hG z) ((embedG_mem_iff ℙ hG).mpr hz)
            exact ⟨emptyM M, hα_eq ▸ hα, (eq_emptyM_iff.mpr hv0).trans (embedG_emptyM ℙ hG).symm⟩
          · rcases (mem_embedG_iff ℙ hG ve α).mp hvα with ⟨v, hvα', rfl⟩
            exact ⟨v, hkap_ord.1 α hα v hvα', rfl⟩
        obtain ⟨v, hv_k, rfl⟩ := hv_kap
        rw [← embedG_opairM ℙ hG, ← embedG_opairM ℙ hG] at hpeq
        rw [(embedG_inj ℙ hG).mp hpeq]
        exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hα, hβ⟩, hv_k⟩
      have hc_lt_κ : CardLtM c κ := by
        have h1 : CardLtM (kap ×ₘ lam) κ :=
          cardLtM_prod hκ hωκ (cardLtM_of_mem_cardinal hκ hkap_κ) (cardLtM_of_mem_cardinal hκ hlam_κ)
        have h2 : CardLtM ((kap ×ₘ lam) ×ₘ kap) κ :=
          cardLtM_prod hκ hωκ h1 (cardLtM_of_mem_cardinal hκ hkap_κ)
        exact ⟨cardLeM_trans (cardLeM_of_subM hc_sub) h2.1, fun heq =>
          h2.2 (cardLeM_antisymm h2.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) (cardLeM_of_subM hc_sub)))⟩
      obtain ⟨g, hg_fn_M, rfl⟩ := prikry_no_new_bounded_func hκ hωκ hU hG
        (cardLtM_of_mem_cardinal hκ hμ_κ) hc_lt_κ hg_fn
      refine ⟨μ, hμ, g, hg_fn_M, fun p hp => ?_⟩
      obtain ⟨ξe, hξe, hξp⟩ := hg_surj (embedG ℙ hG p) ((embedG_mem_iff ℙ hG).mpr hp)
      rcases (mem_embedG_iff ℙ hG ξe μ).mp hξe with ⟨ξ, hξ, rfl⟩
      exact ⟨ξ, hξ, (embedG_mem_iff ℙ hG).mp (embedG_opairM ℙ hG ξ p ▸ hξp)⟩
  · rintro ⟨hmem, huniq, μ, hμ, g, hg_fn, hg_surj⟩
    refine ⟨fun pe hpe => ?_, fun ae v₁e v₂e h1 h2 => ?_, ?_⟩
    · rcases (mem_embedG_iff ℙ hG pe c).mp hpe with ⟨p, hp, rfl⟩
      obtain ⟨α, hα, β, hβ, v, hv_ok, rfl⟩ := hmem p hp
      refine ⟨embedG ℙ hG α, (embedG_mem_iff ℙ hG).mpr hα,
              embedG ℙ hG β, (embedG_mem_iff ℙ hG).mpr hβ,
              embedG ℙ hG v, ?_, by rw [embedG_opairM, embedG_opairM]⟩
      rcases hv_ok with ⟨hα0, hv0⟩ | hvα
      · exact Or.inl ⟨fun z hz => by rcases (mem_embedG_iff ℙ hG z α).mp hz with ⟨w, hw, _⟩; exact hα0 w hw,
                      fun z hz => by rcases (mem_embedG_iff ℙ hG z v).mp hz with ⟨w, hw, _⟩; exact hv0 w hw⟩
      · exact Or.inr ((embedG_mem_iff ℙ hG).mpr hvα)
    · rcases (mem_embedG_iff ℙ hG _ c).mp h1 with ⟨p₁, hp₁, heq1⟩
      rcases (mem_embedG_iff ℙ hG _ c).mp h2 with ⟨p₂, hp₂, heq2⟩
      obtain ⟨α₁, _, β₁, _, v₁, _, rfl⟩ := hmem p₁ hp₁
      obtain ⟨α₂, _, β₂, _, v₂, _, rfl⟩ := hmem p₂ hp₂
      rw [embedG_opairM ℙ hG] at heq1 heq2
      obtain ⟨ha1, hv1⟩ := opairM_inj heq1
      obtain ⟨ha2, hv2⟩ := opairM_inj heq2
      have ha_eq : opairM α₁ β₁ = opairM α₂ β₂ := (embedG_inj ℙ hG).mp (ha1.symm.trans ha2)
      rw [hv1, hv2]; exact congrArg (embedG ℙ hG) (huniq (opairM α₁ β₁) v₁ v₂ hp₁ (ha_eq ▸ hp₂))
    · refine ⟨embedG ℙ hG μ, (embedG_mem_iff ℙ hG).mpr hμ,
              embedG ℙ hG g, (embedG_isFuncM ℙ hG).mpr hg_fn, fun pe hpe => ?_⟩
      rcases (mem_embedG_iff ℙ hG pe c).mp hpe with ⟨p, hp, rfl⟩
      obtain ⟨ξ, hξ, hξp⟩ := hg_surj p hp
      exact ⟨embedG ℙ hG ξ, (embedG_mem_iff ℙ hG).mpr hξ,
             embedG_opairM ℙ hG ξ p ▸ (embedG_mem_iff ℙ hG).mpr hξp⟩

/-- Every Levy condition in `ForcingExt ℙ₁ hG` below `embedG κ` already lies in the ground model `M`! -/
lemma prikry_isLevyCond_in_ground [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) {lam kap : M}
    (hlam_inf : IsInfCardinalM lam) (hlam_κ : lam ∈ₘ κ)
    (hkap_ord : IsOrdinalM kap) (hkap_κ : kap ∈ₘ κ)
    {c_ext : ForcingExt (prikryPoset hκ hωκ hU) hG}
    (hc : IsLevyCond (embedG (prikryPoset hκ hωκ hU) hG lam) (embedG (prikryPoset hκ hωκ hU) hG kap) c_ext) :
    ∃ c : M, IsLevyCond lam kap c ∧ c_ext = embedG (prikryPoset hκ hωκ hU) hG c := by
  let ℙ := prikryPoset hκ hωκ hU
  have hsub : c_ext ⊆ₘ embedG ℙ hG ((kap ×ₘ lam) ×ₘ kap) := fun p hp => by
    rcases mem_prodM.mp (hc.1.1 p hp) with ⟨a, ha_dom, v, hv_kap, rfl⟩
    have ha_kl : a ∈ₘ (embedG ℙ hG kap ×ₘ embedG ℙ hG lam) := hc.2.1 a ha_dom
    rw [embedG_prodM ℙ hG, embedG_prodM ℙ hG]
    exact opairM_mem_prodM.mpr ⟨ha_kl, hv_kap⟩
  have hbd_lt : CardLtM ((kap ×ₘ lam) ×ₘ kap) κ :=
    cardLtM_prod hκ hωκ
      (cardLtM_prod hκ hωκ (cardLtM_of_mem_cardinal hκ hkap_κ) (cardLtM_of_mem_cardinal hκ hlam_κ))
      (cardLtM_of_mem_cardinal hκ hkap_κ)
  obtain ⟨c, _, rfl⟩ := prikry_no_new_bounded_subset hκ hωκ hU hG hbd_lt hsub
  exact ⟨c, (prikry_embedG_isLevyCond hκ hωκ hU hG hlam_inf hlam_κ hkap_ord hkap_κ).mp hc, rfl⟩

/-! ### 2. Ground-Model Base Levy Poset `levyBasePoset` for a Prikry Stem `s` -/

/-- Upper bound cardinal `baseLam s`: `ω₁` if `s = ∅`, otherwise `succCardM (ordCollapseM s ⬝ₘ predOrdM (cardM s))`. -/
noncomputable def baseLam (s : M) : M :=
  open Classical in
  if cardM s = emptyM M then succCardM (omegaM M)
  else succCardM (ordCollapseM s ⬝ₘ predOrdM (cardM s))

/-- Coordinate parameter `baseCoordLam s i` for `i ∈ₘ cardM s`. -/
noncomputable def baseCoordLam (s i : M) : M :=
  open Classical in
  if i = emptyM M then succCardM (omegaM M)
  else succCardM (ordCollapseM s ⬝ₘ predOrdM i)

/-- Maximum element of `s` (or `emptyM M` if `s = ∅`). -/
noncomputable def baseTop (s : M) : M :=
  open Classical in
  if cardM s = emptyM M then emptyM M
  else (ordCollapseM s ⬝ₘ predOrdM (cardM s))

lemma baseLam_spec {κ s : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ)) :
    IsRegularCardM (baseLam s) ∧ omegaM M ∈ₘ baseLam s ∧
      ∀ α : M, α ∈ₘ inaccGtM κ → (∀ x : M, x ∈ₘ s → x ∈ₘ α) → baseLam s ∈ₘ α := by
  have hd_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  have hs_sub : s ⊆ₘ κ := subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have hiso := ordCollapseM_fin_dom hκ.1.1 hs_sub (mem_finSubM.mp hs).2
  dsimp only [baseLam]
  rcases omegaM_eq_zero_or_succ hd_om with hd0 | ⟨d', hd', hds⟩
  · simp only [hd0, ↓reduceIte]
    have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
    exact ⟨succCardM_isRegular hω_inf, (succCardM_spec omegaM_isCardinal).2.2.1,
      fun α hα _ => (mem_inaccGtM.mp hα).2.2⟩
  · have hne : cardM s ≠ emptyM M := fun h => by
      have : d' ∈ₘ emptyM M := h ▸ hds ▸ mem_succOrdM.mpr (Or.inl rfl)
      exact notMem_emptyM d' this
    simp only [hne, ↓reduceIte]
    rw [hds, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd')]
    have hd'_lt : d' ∈ₘ cardM s := hds ▸ mem_succOrdM.mpr (Or.inl rfl)
    have htop_s : (ordCollapseM s ⬝ₘ d') ∈ₘ s := appM_mem hiso.2.1.1.1 hd'_lt
    have htop_inacc : IsStronglyInaccessibleM (ordCollapseM s ⬝ₘ d') :=
      (mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ htop_s)).2.1
    have htop_inf : IsInfCardinalM (ordCollapseM s ⬝ₘ d') := htop_inacc.1.1
    refine ⟨succCardM_isRegular htop_inf,
      (succCardM_isRegular htop_inf).1.1.1.1 _ (succCardM_spec htop_inf.1).2.2.1 _ htop_inacc.2.1,
      fun α hα hall => succCardM_mem_inacc (mem_inaccGtM.mp hα).2.1 htop_inf.1 (hall _ htop_s)⟩

lemma baseCoordLam_spec {κ s i : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ))
    (hi : i ∈ₘ cardM s) :
    IsRegularCardM (baseCoordLam s i) ∧ omegaM M ∈ₘ baseCoordLam s i ∧
      succCardM (omegaM M) ⊆ₘ baseCoordLam s i ∧ baseCoordLam s i ∈ₘ (ordCollapseM s ⬝ₘ i) := by
  have hd_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  have hs_sub : s ⊆ₘ κ := subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have hiso := ordCollapseM_fin_dom hκ.1.1 hs_sub (mem_finSubM.mp hs).2
  have hi_om : i ∈ₘ omegaM M := omegaM_isOrdinal.1 _ hd_om i hi
  have hσi_s : (ordCollapseM s ⬝ₘ i) ∈ₘ s := appM_mem hiso.2.1.1.1 hi
  have hσi_inacc := mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ hσi_s)
  dsimp only [baseCoordLam]
  rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨i', hi', rfl⟩
  · simp only [↓reduceIte]
    have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
    exact ⟨succCardM_isRegular hω_inf, (succCardM_spec omegaM_isCardinal).2.2.1,
      subM_refl _, hσi_inacc.2.2⟩
  · have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
    simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi')]
    have hi'_d : i' ∈ₘ cardM s := (isOrdinalM_mem omegaM_isOrdinal hd_om).1 _ hi _ (mem_succOrdM.mpr (Or.inl rfl))
    have hσi'_s : (ordCollapseM s ⬝ₘ i') ∈ₘ s := appM_mem hiso.2.1.1.1 hi'_d
    have hσi'_inacc := mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ hσi'_s)
    have hσi'_inf : IsInfCardinalM (ordCollapseM s ⬝ₘ i') := hσi'_inacc.2.1.1.1
    have hlt : (ordCollapseM s ⬝ₘ i') ∈ₘ (ordCollapseM s ⬝ₘ succOrdM i') :=
      (hiso.2.2 i' (succOrdM i') hi'_d hi).mp (mem_succOrdM.mpr (Or.inl rfl))
    refine ⟨succCardM_isRegular hσi'_inf,
      (succCardM_isRegular hσi'_inf).1.1.1.1 _ (succCardM_spec hσi'_inf.1).2.2.1 _ hσi'_inacc.2.1.2.1,
      ?_, succCardM_mem_inacc hσi_inacc.2.1 hσi'_inf.1 hlt⟩
    have hω₁_lt : succCardM (omegaM M) ∈ₘ succCardM (ordCollapseM s ⬝ₘ i') :=
      (succCardM_isRegular hσi'_inf).1.1.1.1 _ (succCardM_spec hσi'_inf.1).2.2.1 _ hσi'_inacc.2.2
    exact (succCardM_isRegular hσi'_inf).1.1.1.1 _ hω₁_lt

/-- Ambient condition space for coordinates `< cardM s`. -/
noncomputable def baseAmb (s : M) : M :=
  powersetM ((baseTop s ×ₘ baseTop s) ×ₘ baseTop s)

lemma baseCond_mem_baseAmb {κ s i c : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ))
    (hi : i ∈ₘ cardM s) (hc : IsLevyCond (baseCoordLam s i) (ordCollapseM s ⬝ₘ i) c) :
    c ∈ₘ baseAmb s := by
  have hd_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  have hs_sub : s ⊆ₘ κ := subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have hiso := ordCollapseM_fin_dom hκ.1.1 hs_sub (mem_finSubM.mp hs).2
  rcases omegaM_eq_zero_or_succ hd_om with hd0 | ⟨d', hd', hds⟩
  · exact (notMem_emptyM i (hd0 ▸ hi)).elim
  · have hne : cardM s ≠ emptyM M := fun h => notMem_emptyM d' (h ▸ hds ▸ mem_succOrdM.mpr (Or.inl rfl))
    have htop_eq : baseTop s = (ordCollapseM s ⬝ₘ d') := by
      dsimp only [baseTop]; simp only [hne, ↓reduceIte]; rw [hds, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd')]
    have hd'_lt : d' ∈ₘ cardM s := hds ▸ mem_succOrdM.mpr (Or.inl rfl)
    have hσi_sub_top : (ordCollapseM s ⬝ₘ i) ⊆ₘ baseTop s := by
      rw [htop_eq]
      rcases mem_succOrdM.mp (hds ▸ hi) with rfl | hlt
      · exact subM_refl _
      · have hord : IsOrdinalM (ordCollapseM s ⬝ₘ d') :=
          (mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ (appM_mem hiso.2.1.1.1 hd'_lt))).2.1.1.1.1.1
        exact hord.1 _ ((hiso.2.2 i d' hi hd'_lt).mp hlt)
    have hlam_sub : baseCoordLam s i ⊆ₘ baseTop s := by
      have hlam_lt := (baseCoordLam_spec hκ hs hi).2.2.2
      have hσi_ord : IsOrdinalM (ordCollapseM s ⬝ₘ i) :=
        (mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ (appM_mem hiso.2.1.1.1 hi))).2.1.1.1.1.1
      exact subM_trans (hσi_ord.1 _ hlam_lt) hσi_sub_top
    refine mem_powersetM.mpr fun p hp => ?_
    rcases mem_prodM.mp (hc.1.1 p hp) with ⟨a, ha_dom, v, hv_σi, rfl⟩
    rcases mem_prodM.mp (hc.2.1 a ha_dom) with ⟨α, hα, β, hβ, rfl⟩
    exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hσi_sub_top α hα, hlam_sub β hβ⟩, hσi_sub_top v hv_σi⟩

/-- Ground-model base Levy product poset `levyBasePoset hκ hs` on coordinates `i ∈ₘ cardM s`. -/
noncomputable def levyBasePoset {κ s : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ)) :
    ForcingPoset M := by
  have hd_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  have hs_sub : s ⊆ₘ κ := subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have hiso := ordCollapseM_fin_dom hκ.1.1 hs_sub (mem_finSubM.mp hs).2
  let d := cardM s
  let σ := ordCollapseM s
  -- Build lookup function `lamFn : d → baseTop s` for `baseCoordLam s`
  have hlamFn_def : DefFn1 M (baseCoordLam s) := by
    have h0 : Def2 M (fun i y => i = emptyM M ∧ y = succCardM (omegaM M)) :=
      (Def2.of_def1_left (Def1.eq_const (emptyM M))).and (Def2.of_def1_right (Def1.eq_const (succCardM (omegaM M))))
    have hpos : Def2 M (fun i y => i ≠ emptyM M ∧ succCardM (σ ⬝ₘ predOrdM i) = y) :=
      (Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and
        (DefFn1.comp (DefFn1.comp defFn1_predOrdM (DefFn2.fix_left defFn2_appM σ)) defFn1_succCardM)
    exact (h0.or hpos).iff_of_equiv fun i y => by
      dsimp only [baseCoordLam, σ]
      by_cases hi0 : i = emptyM M <;> simp [hi0, eq_comm]
  have hP_def : Def1 M (fun u => ∀ i : M, i ∈ₘ d → IsLevyCond (baseCoordLam s i) (σ ⬝ₘ i) (u ⬝ₘ i)) := by
    have h2 : Def2 M (fun u i => i ∈ₘ d → IsLevyCond (baseCoordLam s i) (σ ⬝ₘ i) (u ⬝ₘ i)) :=
      (Def2.of_def1_right (Def1.mem_const d)).imp
        ((def_let1 hlamFn_def 1
          (def_let1 (DefFn2.fix_left defFn2_appM σ) 1
            (def_let2 defFn2_appM 0 1
              (Definable.reindex (g := ![2, 3, 4]) def3_isLevyCond)))).iff_of_equiv fun xs => by
          simp [Fin.snoc])
    exact Def1.all_of_def2 h2
  let P := sepM (funsM d (baseAmb s)) hP_def
  have hle_def : Def1 M (fun p => ∀ i : M, i ∈ₘ d → (sndM p ⬝ₘ i) ⊆ₘ (fstM p ⬝ₘ i)) := by
    have h2 : Def2 M (fun p i => i ∈ₘ d → (sndM p ⬝ₘ i) ⊆ₘ (fstM p ⬝ₘ i)) :=
      (Def2.of_def1_right (Def1.mem_const d)).imp
        ((def_let1 defFn1_sndM 0
          (def_let2 defFn2_appM 2 1
            (def_let1 defFn1_fstM 0
              (def_let2 defFn2_appM 4 1
                (Definable.reindex (g := ![3, 5]) def2_subM))))).iff_of_equiv fun xs => by
          simp [Fin.snoc])
    exact Def1.all_of_def2 h2
  let le := sepM (P ×ₘ P) hle_def
  let one := mkFuncM d (DefFn1.const (emptyM M))
  have hone_empty_cond : ∀ i : M, i ∈ₘ d → IsLevyCond (baseCoordLam s i) (σ ⬝ₘ i) (emptyM M) := fun i hi => by
    have hsp := baseCoordLam_spec hκ hs hi
    exact (mem_levyColPoset_iff hsp.1.1).mp (levyColPoset (μ := σ ⬝ₘ i) hsp.1.1).one_mem
  have hone_amb : ∀ i : M, i ∈ₘ d → emptyM M ∈ₘ baseAmb s := fun i hi =>
    baseCond_mem_baseAmb hκ hs hi (hone_empty_cond i hi)
  have hone_P : one ∈ₘ P := (mem_sepM hP_def).mpr
    ⟨mem_funsM.mpr (isFuncM_mkFuncM (DefFn1.const (emptyM M)) hone_amb), fun i hi => by
      rw [appM_mkFuncM (DefFn1.const (emptyM M)) hone_amb hi]; exact hone_empty_cond i hi⟩
  exact
    { P := P
      le := le
      one := one
      one_mem := hone_P
      le_sub := sepM_sub hle_def
      refl := fun u hu => (mem_sepM hle_def).mpr ⟨opairM_mem_prodM.mpr ⟨hu, hu⟩, fun i _ => by
        rw [fstM_opairM, sndM_opairM]; exact subM_refl _⟩
      trans := fun u v w huv hvw => by
        have h1 := (mem_sepM hle_def).mp huv
        have h2 := (mem_sepM hle_def).mp hvw
        refine (mem_sepM hle_def).mpr ⟨opairM_mem_prodM.mpr
          ⟨(opairM_mem_prodM.mp h1.1).1, (opairM_mem_prodM.mp h2.1).2⟩, fun i hi => ?_⟩
        rw [fstM_opairM, sndM_opairM]
        have hu1 := h1.2 i hi; rw [fstM_opairM, sndM_opairM] at hu1
        have hv2 := h2.2 i hi; rw [fstM_opairM, sndM_opairM] at hv2
        exact subM_trans hv2 hu1
      le_one := fun u hu => (mem_sepM hle_def).mpr ⟨opairM_mem_prodM.mpr ⟨hu, hone_P⟩, fun i hi => by
        rw [fstM_opairM, sndM_opairM, appM_mkFuncM (DefFn1.const (emptyM M)) hone_amb hi]
        exact fun z hz => (notMem_emptyM z hz).elim⟩ }

lemma mem_levyBasePoset_iff {κ s u : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ)) :
    u ∈ₘ (levyBasePoset hκ hs).P ↔
      IsFuncM u (cardM s) (baseAmb s) ∧
        ∀ i : M, i ∈ₘ cardM s → IsLevyCond (baseCoordLam s i) (ordCollapseM s ⬝ₘ i) (u ⬝ₘ i) := by
  dsimp only [levyBasePoset]
  rw [mem_sepM, mem_funsM]

lemma ple_levyBasePoset_iff {κ s u' u : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ))
    (hu' : u' ∈ₘ (levyBasePoset hκ hs).P) (hu : u ∈ₘ (levyBasePoset hκ hs).P) :
    ple (levyBasePoset hκ hs) u' u ↔ ∀ i : M, i ∈ₘ cardM s → (u ⬝ₘ i) ⊆ₘ (u' ⬝ₘ i) := by
  dsimp only [ple, levyBasePoset]
  rw [mem_sepM]
  refine ⟨fun h i hi => ?_, fun h => ⟨opairM_mem_prodM.mpr ⟨hu', hu⟩, fun i hi => ?_⟩⟩
  · have := h.2 i hi; rwa [fstM_opairM, sndM_opairM] at this
  · rw [fstM_opairM, sndM_opairM]; exact h i hi

/-- `levyBasePoset hκ hs` has cardinality strictly below `baseLam s`! -/
theorem levyBasePoset_small {κ s : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ)) :
    CardLtM (levyBasePoset hκ hs).P (baseLam s) := by
  have hd_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  have hs_sub : s ⊆ₘ κ := subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have hiso := ordCollapseM_fin_dom hκ.1.1 hs_sub (mem_finSubM.mp hs).2
  rcases omegaM_eq_zero_or_succ hd_om with hd0 | ⟨d', hd', hds⟩
  · -- `cardM s = 0`: every `u ∈ₘ P` is `emptyM M`, so `|P| ≤ 1 < ω₁ = baseLam s`!
    have hP_sub : (levyBasePoset hκ hs).P ⊆ₘ singM (emptyM M) := fun u hu => by
      have hu_fn := ((mem_levyBasePoset_iff hκ hs).mp hu).1
      refine mem_singM.mpr (eq_emptyM_iff.mpr fun p hp => ?_)
      rcases mem_prodM.mp (hu_fn.1 p hp) with ⟨i, hi, _, _, _⟩
      exact notMem_emptyM i (hd0 ▸ hi)
    have hlam_eq : baseLam s = succCardM (omegaM M) := by dsimp only [baseLam]; simp [hd0]
    rw [hlam_eq]
    have h1_lt : CardLtM (singM (emptyM M)) (succCardM (omegaM M)) := by
      have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
      have h1_mem : succOrdM (emptyM M) ∈ₘ succCardM (omegaM M) :=
        (succCardM_isRegular hω_inf).1.1.1.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 _ (mem_omegaM_succ mem_omegaM_zero)
      have heq : CardEqM (singM (emptyM M)) (succOrdM (emptyM M)) := by
        have hfn : IsFuncM (singM (opairM (emptyM M) (emptyM M))) (singM (emptyM M)) (succOrdM (emptyM M)) := by
          refine ⟨fun p hp => ?_, fun a ha => ?_⟩
          · rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, mem_succOrdM.mpr (Or.inl rfl)⟩
          · rw [mem_singM.mp ha]
            exact ⟨emptyM M, mem_succOrdM.mpr (Or.inl rfl), mem_singM.mpr rfl, fun b hb => (opairM_inj (mem_singM.mp hb)).2⟩
        refine ⟨singM (opairM (emptyM M) (emptyM M)), ⟨hfn, fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩, fun y hy => ?_⟩
        rcases mem_succOrdM.mp hy with rfl | hlt
        · exact ⟨emptyM M, mem_singM.mpr rfl, appM_eq_of_mem hfn (mem_singM.mpr rfl)⟩
        · exact (notMem_emptyM y hlt).elim
      have hsc_inf : IsInfCardinalM (succCardM (omegaM M)) := (succCardM_isRegular hω_inf).1
      have hlt := cardLtM_of_mem_cardinal hsc_inf h1_mem
      exact ⟨cardLeM_trans (cardLeM_of_cardEqM heq) hlt.1, fun h => hlt.2 (cardEqM_trans (cardEqM_symm heq) h)⟩
    exact ⟨cardLeM_trans (cardLeM_of_subM hP_sub) h1_lt.1, fun h =>
      h1_lt.2 (cardLeM_antisymm h1_lt.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm h)) (cardLeM_of_subM hP_sub)))⟩
  · -- `cardM s = succOrdM d'`: `top := ordCollapseM s ⬝ₘ d'` is strongly inaccessible, and `|P| ≤ top < succCardM top = baseLam s`!
    have hne : cardM s ≠ emptyM M := fun h => notMem_emptyM d' (h ▸ hds ▸ mem_succOrdM.mpr (Or.inl rfl))
    have htop_eq : baseTop s = (ordCollapseM s ⬝ₘ d') := by
      dsimp only [baseTop]; simp only [hne, ↓reduceIte]; rw [hds, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd')]
    have hlam_eq : baseLam s = succCardM (baseTop s) := by
      dsimp only [baseLam]; rw [htop_eq]; simp only [hne, ↓reduceIte]; rw [hds, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd')]
    have hd'_lt : d' ∈ₘ cardM s := hds ▸ mem_succOrdM.mpr (Or.inl rfl)
    have htop_inacc : IsStronglyInaccessibleM (baseTop s) := by
      rw [htop_eq]; exact (mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ (appM_mem hiso.2.1.1.1 hd'_lt))).2.1
    have htop_inf : IsInfCardinalM (baseTop s) := htop_inacc.1.1
    -- Define `U_col := sUnionM (imageM (baseTop s) (fun β => powersetM ((β ×ₘ β) ×ₘ β)))`!
    let boxFn : M → M := fun β => powersetM ((β ×ₘ β) ×ₘ β)
    have hboxFn_def' : DefFn1 M boxFn :=
      (def_let2 defFn2_prodM 0 0
        (def_let2 defFn2_prodM 2 0
          (def_let1 defFn1_powersetM 3 (Definable.reindex (g := ![4, 1]) Def2.eq)))).iff_of_equiv fun xs => by
        simp [Fin.snoc, boxFn]
    let U_col := sUnionM (imageM (baseTop s) hboxFn_def')
    -- Every coordinate value `u ⬝ₘ i` of any `u ∈ₘ P` belongs to `U_col`!
    have hP_sub_funs : (levyBasePoset hκ hs).P ⊆ₘ funsM (cardM s) U_col := fun u hu => by
      obtain ⟨hu_fn, hu_cond⟩ := (mem_levyBasePoset_iff hκ hs).mp hu
      refine mem_funsM.mpr ⟨fun p hp => ?_, fun i hi => ?_⟩
      · rcases mem_prodM.mp (hu_fn.1 p hp) with ⟨i, hi, c, _, rfl⟩
        have hc_eq : (u ⬝ₘ i) = c := appM_eq_of_mem hu_fn hp
        have hc_cond := hc_eq ▸ hu_cond i hi
        have hsp := baseCoordLam_spec hκ hs hi
        have hσi_inacc := (mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ (appM_mem hiso.2.1.1.1 hi))).2.1
        obtain ⟨β, hβ_σi, hc_box⟩ := levyCond_exists_box hsp.1.1 hσi_inacc hsp.2.2.2 hc_cond
        have hβ_top : β ∈ₘ baseTop s := by
          rcases mem_succOrdM.mp (hds ▸ hi) with rfl | hlt
          · rw [htop_eq]; exact hβ_σi
          · exact htop_inf.1.1.1 _ (htop_eq ▸ (hiso.2.2 i d' hi hd'_lt).mp hlt) β hβ_σi
        exact opairM_mem_prodM.mpr ⟨hi, mem_sUnionM.mpr ⟨boxFn β, (mem_imageM hboxFn_def').mpr ⟨β, hβ_top, rfl⟩, hc_box⟩⟩
      · obtain ⟨c, _, hic, huniq⟩ := hu_fn.2 i hi
        have hc_eq : (u ⬝ₘ i) = c := appM_eq_of_mem hu_fn hic
        have hc_cond := hc_eq ▸ hu_cond i hi
        have hsp := baseCoordLam_spec hκ hs hi
        have hσi_inacc := (mem_inaccGtM.mp ((mem_finSubM.mp hs).1 _ (appM_mem hiso.2.1.1.1 hi))).2.1
        obtain ⟨β, hβ_σi, hc_box⟩ := levyCond_exists_box hsp.1.1 hσi_inacc hsp.2.2.2 hc_cond
        have hβ_top : β ∈ₘ baseTop s := by
          rcases mem_succOrdM.mp (hds ▸ hi) with rfl | hlt
          · rw [htop_eq]; exact hβ_σi
          · exact htop_inf.1.1.1 _ (htop_eq ▸ (hiso.2.2 i d' hi hd'_lt).mp hlt) β hβ_σi
        exact ⟨c, mem_sUnionM.mpr ⟨boxFn β, (mem_imageM hboxFn_def').mpr ⟨β, hβ_top, rfl⟩, hc_box⟩, hic, huniq⟩
    -- Prove `CardLeM U_col (baseTop s)` using strong inaccessibility of `baseTop s`!
    have hU_le : CardLeM U_col (baseTop s) := by
      have hfam_le : ∀ B : M, B ∈ₘ imageM (baseTop s) hboxFn_def' → CardLeM B (baseTop s) := fun B hB => by
        rcases (mem_imageM hboxFn_def').mp hB with ⟨β, hβ, rfl⟩
        have h1 : CardLtM ((β ×ₘ β) ×ₘ β) (baseTop s) :=
          cardLtM_prod htop_inf htop_inacc.2.1
            (cardLtM_prod htop_inf htop_inacc.2.1 (cardLtM_of_mem_cardinal htop_inf hβ) (cardLtM_of_mem_cardinal htop_inf hβ))
            (cardLtM_of_mem_cardinal htop_inf hβ)
        exact (cardLtM_powerset_inacc htop_inacc h1).1
      have himg_le : CardLeM (imageM (baseTop s) hboxFn_def') (baseTop s) :=
        cardLeM_imageM hboxFn_def' (fun _ => mem_imageM hboxFn_def')
      exact cardLeM_sUnion htop_inf himg_le hfam_le
    -- Prove `CardLeM (funsM n U_col) (baseTop s)` for every `n ∈ₘ ωₘ` by `omegaM_ind`!
    have hfuns_le : ∀ n : M, n ∈ₘ omegaM M → CardLeM (funsM n U_col) (baseTop s) := by
      have hPind : Def1 M (fun n => CardLeM (funsM n U_col) (baseTop s)) :=
        Def1.comp_fn (DefFn2.fix_right defFn2_funsM U_col) (Def1.of_def2_right (baseTop s) def2_cardLeM)
      refine omegaM_ind hPind ?_ fun n hn ih => ?_
      · have h0_sub : funsM (emptyM M) U_col ⊆ₘ singM (emptyM M) := fun f hf =>
          mem_singM.mpr (eq_emptyM_iff.mpr fun p hp => by
            rcases mem_prodM.mp ((mem_funsM.mp hf).1 p hp) with ⟨i, hi, _, _, _⟩; exact notMem_emptyM i hi)
        have h0_le : CardLeM (singM (emptyM M)) (baseTop s) := by
          have h0_mem : emptyM M ∈ₘ baseTop s := htop_inf.1.1.1 _ htop_inacc.2.1 _ mem_omegaM_zero
          refine ⟨singM (opairM (emptyM M) (emptyM M)), ⟨fun p hp => ?_, fun a ha => ?_⟩, fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩
          · rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, h0_mem⟩
          · rw [mem_singM.mp ha]; exact ⟨emptyM M, h0_mem, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩
        exact cardLeM_trans (cardLeM_of_subM h0_sub) h0_le
      · let splitF : M → M := fun f => opairM (restrictM f n) (f ⬝ₘ n)
        have hsplit_def : DefFn1 M splitF :=
          (def_let1 (DefFn2.fix_right defFn2_restrictM n) 0
            (def_let1 (DefFn2.fix_right defFn2_appM n) 0
              (def_let2 defFn2_opairM 2 3 (Definable.reindex (g := ![4, 1]) Def2.eq)))).iff_of_equiv fun xs => by
            simp [Fin.snoc, splitF]
        have hsplit_in : ∀ f : M, f ∈ₘ funsM (succOrdM n) U_col → splitF f ∈ₘ (funsM n U_col ×ₘ U_col) := fun f hf => by
          have hfn := mem_funsM.mp hf
          exact opairM_mem_prodM.mpr ⟨mem_funsM.mpr (isFuncM_restrict hfn (fun z hz => mem_succOrdM.mpr (Or.inr hz))),
            appM_mem hfn (mem_succOrdM.mpr (Or.inl rfl))⟩
        have hinj : IsInjM (mkFuncM (funsM (succOrdM n) U_col) hsplit_def) (funsM (succOrdM n) U_col) (funsM n U_col ×ₘ U_col) := by
          refine ⟨isFuncM_mkFuncM hsplit_def hsplit_in, fun f₁ hf₁ f₂ hf₂ heq => ?_⟩
          rw [appM_mkFuncM hsplit_def hsplit_in hf₁, appM_mkFuncM hsplit_def hsplit_in hf₂] at heq
          obtain ⟨hres, hlast⟩ := opairM_inj heq
          have hfn₁ := mem_funsM.mp hf₁; have hfn₂ := mem_funsM.mp hf₂
          refine isFuncM_ext hfn₁ hfn₂ fun i hi => ?_
          rcases mem_succOrdM.mp hi with rfl | hlt
          · exact hlast
          · have hsub : n ⊆ₘ succOrdM n := fun z hz => mem_succOrdM.mpr (Or.inr hz)
            rw [← appM_restrict hfn₁ hsub hlt, ← appM_restrict hfn₂ hsub hlt, hres]
        exact cardLeM_trans ⟨_, hinj⟩ (cardLeM_prod htop_inf ih hU_le)
    have hP_le_top : CardLeM (levyBasePoset hκ hs).P (baseTop s) :=
      cardLeM_trans (cardLeM_of_subM hP_sub_funs) (hfuns_le (cardM s) hd_om)
    rw [hlam_eq]
    have hsc_inf : IsInfCardinalM (succCardM (baseTop s)) := (succCardM_isRegular htop_inf).1
    have htop_lt : CardLtM (baseTop s) (succCardM (baseTop s)) :=
      cardLtM_of_mem_cardinal hsc_inf (succCardM_spec htop_inf.1).2.2.1
    exact ⟨cardLeM_trans hP_le_top htop_lt.1, fun heq =>
      htop_lt.2 (cardLeM_antisymm htop_lt.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) hP_le_top))⟩

/-- `levyBasePoset hκ hs` is `ω₁`-closed! -/
theorem levyBasePoset_closed {κ s : M} (hκ : IsInfCardinalM κ) (hs : s ∈ₘ finSubM (inaccGtM κ)) :
    IsKappaClosedM (levyBasePoset hκ hs) (succCardM (omegaM M)) := by
  have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
  have hω₁_reg : IsRegularCardM (succCardM (omegaM M)) := succCardM_isRegular hω_inf
  refine ⟨hω₁_reg.1, fun γ f hγ_ord hγ_lt hf_fn hdesc => ?_⟩
  let wVal : M → M := fun i =>
    sUnionM (imageM γ (DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM i)))
  have hwVal_def : DefFn1 M wVal := by
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ γ ∧ xs 2 ∈ₘ ((f ⬝ₘ xs 3) ⬝ₘ xs 0)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const γ))).and
        ((def_let1 (DefFn2.fix_left defFn2_appM f) 3
          (def_let2 defFn2_appM 4 0 (Definable.reindex (g := ![2, 5]) Def2.mem))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun i S x => x ∈ₘ S ↔ ∃ α : M, α ∈ₘ γ ∧ x ∈ₘ ((f ⬝ₘ α) ⬝ₘ i)) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have hw_iff : ∀ i x : M, x ∈ₘ wVal i ↔ ∃ α : M, α ∈ₘ γ ∧ x ∈ₘ ((f ⬝ₘ α) ⬝ₘ i) := fun i x => by
      dsimp only [wVal]; rw [mem_sUnionM]
      constructor
      · rintro ⟨c, hc, hx⟩; rcases (mem_imageM _).mp hc with ⟨α, hα, rfl⟩; exact ⟨α, hα, hx⟩
      · rintro ⟨α, hα, hx⟩; exact ⟨(f ⬝ₘ α) ⬝ₘ i, (mem_imageM _).mpr ⟨α, hα, rfl⟩, hx⟩
    exact (Def2.all_of_def3 h3).iff_of_equiv fun i S => by
      constructor
      · intro h; apply extM; intro x; rw [hw_iff i x]; exact (h x).symm
      · intro heq x; rw [← heq, hw_iff i x]
  have hwVal_cond : ∀ i : M, i ∈ₘ cardM s → IsLevyCond (baseCoordLam s i) (ordCollapseM s ⬝ₘ i) (wVal i) := fun i hi => by
    have hsp := baseCoordLam_spec hκ hs hi
    have hγ_lt_lam : γ ∈ₘ baseCoordLam s i := hsp.2.2.1 γ hγ_lt
    let fi := mkFuncM γ (DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM i))
    have hfi_in : ∀ α : M, α ∈ₘ γ → ((f ⬝ₘ α) ⬝ₘ i) ∈ₘ (levyColPoset (μ := ordCollapseM s ⬝ₘ i) hsp.1.1).P := fun α hα =>
      (mem_levyColPoset_iff hsp.1.1).mpr (((mem_levyBasePoset_iff hκ hs).mp (appM_mem hf_fn hα)).2 i hi)
    have hfi_fn : IsFuncM fi γ (levyColPoset (μ := ordCollapseM s ⬝ₘ i) hsp.1.1).P :=
      isFuncM_mkFuncM _ hfi_in
    have hfi_desc : ∀ α β : M, α ∈ₘ γ → β ∈ₘ γ → α ∈ₘ β →
        ple (levyColPoset (μ := ordCollapseM s ⬝ₘ i) hsp.1.1) (fi ⬝ₘ β) (fi ⬝ₘ α) := fun α β hα hβ hαβ => by
      rw [appM_mkFuncM _ hfi_in hα, appM_mkFuncM _ hfi_in hβ,
          ple_levyColPoset_iff hsp.1.1 (hfi_in β hβ) (hfi_in α hα)]
      exact ((ple_levyBasePoset_iff hκ hs (appM_mem hf_fn hβ) (appM_mem hf_fn hα)).mp (hdesc α β hα hβ hαβ)) i hi
    have hcl := (levyCol_isClosed hsp.1 (μ := ordCollapseM s ⬝ₘ i)).2 γ fi hγ_ord hγ_lt_lam hfi_fn hfi_desc
    obtain ⟨q_i, hqi_P, hqi_le⟩ := hcl
    have hsub_qi : wVal i ⊆ₘ q_i := fun x hx => by
      rcases mem_sUnionM.mp hx with ⟨c, hc, hxc⟩
      rcases (mem_imageM _).mp hc with ⟨α, hα, rfl⟩
      have hfi_α : (fi ⬝ₘ α) = ((f ⬝ₘ α) ⬝ₘ i) := appM_mkFuncM _ hfi_in hα
      have hle_α := (ple_levyColPoset_iff hsp.1.1 hqi_P (hfi_in α hα)).mp (hfi_α ▸ hqi_le α hα)
      exact hle_α x hxc
    have hqi_c := (mem_levyColPoset_iff hsp.1.1).mp hqi_P
    have hdom_sub : domM (wVal i) ⊆ₘ domM q_i := fun a ha => by
      rcases mem_domM.mp ha with ⟨v, hv⟩; exact mem_domM.mpr ⟨v, hsub_qi _ hv⟩
    have hw_fn : IsFuncM (wVal i) (domM (wVal i)) (ordCollapseM s ⬝ₘ i) := by
      refine ⟨fun p hp => ?_, fun a ha => ?_⟩
      · rcases mem_prodM.mp (hqi_c.1.1 p (hsub_qi p hp)) with ⟨a, _, v, hv, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨v, hp⟩, hv⟩
      · rcases mem_domM.mp ha with ⟨v, hv⟩
        have hv_cod := (opairM_mem_prodM.mp (hqi_c.1.1 _ (hsub_qi _ hv))).2
        exact ⟨v, hv_cod, hv, fun v' hv' =>
          (appM_eq_of_mem hqi_c.1 (hsub_qi _ hv')).symm.trans (appM_eq_of_mem hqi_c.1 (hsub_qi _ hv))⟩
    exact ⟨hw_fn, subM_trans hdom_sub hqi_c.2.1,
      ⟨cardLeM_trans (cardLeM_of_subM hdom_sub) hqi_c.2.2.1.1, fun heq =>
        hqi_c.2.2.1.2 (cardLeM_antisymm hqi_c.2.2.1.1
          (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) (cardLeM_of_subM hdom_sub)))⟩,
      fun α β hab => by
        have heq : (q_i ⬝ₘ opairM α β) = (wVal i ⬝ₘ opairM α β) :=
          appM_eq_of_mem hqi_c.1 (hsub_qi _ (opairM_appM_mem hw_fn hab))
        rw [← heq]; exact hqi_c.2.2.2 α β (hdom_sub _ hab)⟩
  have hwVal_amb : ∀ i : M, i ∈ₘ cardM s → wVal i ∈ₘ baseAmb s := fun i hi =>
    baseCond_mem_baseAmb hκ hs hi (hwVal_cond i hi)
  let w := mkFuncM (cardM s) hwVal_def
  have hw_P : w ∈ₘ (levyBasePoset hκ hs).P :=
    (mem_levyBasePoset_iff hκ hs).mpr ⟨isFuncM_mkFuncM hwVal_def hwVal_amb, fun i hi => by
      rw [appM_mkFuncM hwVal_def hwVal_amb hi]; exact hwVal_cond i hi⟩
  refine ⟨w, hw_P, fun α hα => (ple_levyBasePoset_iff hκ hs hw_P (appM_mem hf_fn hα)).mpr fun i hi => ?_⟩
  rw [appM_mkFuncM hwVal_def hwVal_amb hi]
  intro x hx; exact mem_sUnionM.mpr ⟨(f ⬝ₘ α) ⬝ₘ i, (mem_imageM _).mpr ⟨α, hα, rfl⟩, hx⟩

/-! ### 3. Concatenation of Base Condition and Shifted Tail Condition -/

lemma defFn1_shiftPair (d v : M) : DefFn1 M (fun j => opairM (addM d j) (v ⬝ₘ j)) :=
  (def_let1 (DefFn2.fix_left defFn2_addM d) 0
    (def_let1 (DefFn2.fix_left defFn2_appM v) 0
      (def_let2 defFn2_opairM 2 3 (Definable.reindex (g := ![4, 1]) Def2.eq)))).iff_of_equiv fun xs => by
    simp [Fin.snoc]

/-- Concatenate a base function `u` on `d` with a tail function `v` on `n` into a single function
on `addM d n` (`i ∈ₘ d ↦ u ⬝ₘ i`, `addM d j ↦ v ⬝ₘ j`). -/
noncomputable def concatHeadTail (d n u v : M) : M :=
  u ∪ₘ imageM n (defFn1_shiftPair d v)

lemma mem_concatHeadTail {d n u v p : M} :
    p ∈ₘ concatHeadTail d n u v ↔ p ∈ₘ u ∨ ∃ j : M, j ∈ₘ n ∧ opairM (addM d j) (v ⬝ₘ j) = p := by
  dsimp only [concatHeadTail]
  rw [mem_unionM, mem_imageM (defFn1_shiftPair d v)]

lemma concatHeadTail_isFuncM {d n u v Y : M} (hd : d ∈ₘ omegaM M) (hn : n ∈ₘ omegaM M)
    (hu : IsFuncM u d Y) (hv : IsFuncM v n Y) :
    IsFuncM (concatHeadTail d n u v) (addM d n) Y ∧
      (∀ i : M, i ∈ₘ d → (concatHeadTail d n u v ⬝ₘ i) = (u ⬝ₘ i)) ∧
      (∀ j : M, j ∈ₘ n → (concatHeadTail d n u v ⬝ₘ addM d j) = (v ⬝ₘ j)) := by
  have hfn : IsFuncM (concatHeadTail d n u v) (addM d n) Y := by
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · rcases mem_concatHeadTail.mp hp with hpu | ⟨j, hj, rfl⟩
      · rcases mem_prodM.mp (hu.1 p hpu) with ⟨i, hi, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨addM_le_right hd hn i hi, hy⟩
      · exact opairM_mem_prodM.mpr ⟨addM_strict_mono_right hd (omegaM_isOrdinal.1 n hn j hj) hn hj, appM_mem hv hj⟩
    · by_cases had : a ∈ₘ d
      · refine ⟨u ⬝ₘ a, appM_mem hu had, mem_concatHeadTail.mpr (Or.inl (opairM_appM_mem hu had)), fun y hy => ?_⟩
        rcases mem_concatHeadTail.mp hy with hyu | ⟨j, hj, heq⟩
        · exact (appM_eq_of_mem hu hyu).symm
        · exfalso
          have h1 := (opairM_inj heq).1
          exact mem_irreflM _ (addM_le_right hd (omegaM_isOrdinal.1 n hn j hj) _ (h1 ▸ had))
      · have ha_om : a ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd hn) a ha
        have hd_le : d ⊆ₘ a := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd) (isOrdinalM_mem omegaM_isOrdinal ha_om) with h | h | h
          · exact (isOrdinalM_mem omegaM_isOrdinal ha_om).1 _ h
          · rw [h]; exact subM_refl _
          · exact (had h).elim
        obtain ⟨j, hj_om, rfl⟩ := exists_addM_eq hd ha_om hd_le
        have hj_n : j ∈ₘ n := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj_om) (isOrdinalM_mem omegaM_isOrdinal hn) with h | h | h
          · exact h
          · rw [h] at ha; exact (mem_irreflM _ ha).elim
          · exact (mem_asymmM ha (addM_strict_mono_right hd hn hj_om h)).elim
        refine ⟨v ⬝ₘ j, appM_mem hv hj_n, mem_concatHeadTail.mpr (Or.inr ⟨j, hj_n, rfl⟩), fun y hy => ?_⟩
        rcases mem_concatHeadTail.mp hy with hyu | ⟨j', hj', heq⟩
        · exact (had (opairM_mem_prodM.mp (hu.1 _ hyu)).1).elim
        · obtain ⟨h1, h2⟩ := opairM_inj heq
          have hj_eq : j' = j := addM_cancel_left hd (omegaM_isOrdinal.1 n hn j' hj') hj_om h1
          rw [← h2, hj_eq]
  refine ⟨hfn, fun i hi => appM_eq_of_mem hfn (mem_concatHeadTail.mpr (Or.inl (opairM_appM_mem hu hi))),
    fun j hj => appM_eq_of_mem hfn (mem_concatHeadTail.mpr (Or.inr ⟨j, hj, rfl⟩))⟩

lemma defFn2_concatHeadTail (d n : M) : DefFn2 M (fun u v => concatHeadTail d n u v) := by
  have h5 : Definable M (fun xs : Fin 5 → M =>
      xs 4 ∈ₘ n ∧ opairM (addM d (xs 4)) (xs 1 ⬝ₘ xs 4) = xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const n))).and
      ((def_let1 (DefFn2.fix_left defFn2_addM d) 4
        (def_let2 defFn2_appM 1 4
          (def_let2 defFn2_opairM 5 6 (Definable.reindex (g := ![7, 3]) Def2.eq)))).iff_of_equiv fun xs => by
        simp [Fin.snoc]; rfl)
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 ↔ (xs 3 ∈ₘ xs 0 ∨ ∃ j : M, j ∈ₘ n ∧ opairM (addM d j) (xs 1 ⬝ₘ j) = xs 3)) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).or
        ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))
  exact (Definable.all h4).iff_of_equiv fun xs => by
    have h0 : ∀ p : M, (Fin.snoc xs p : Fin 4 → M) 0 = xs 0 := fun p => by simp [Fin.snoc]
    have h1 : ∀ p : M, (Fin.snoc xs p : Fin 4 → M) 1 = xs 1 := fun p => by simp [Fin.snoc]
    have h2 : ∀ p : M, (Fin.snoc xs p : Fin 4 → M) 2 = xs 2 := fun p => by simp [Fin.snoc]; rfl
    have h3 : ∀ p : M, (Fin.snoc xs p : Fin 4 → M) 3 = p := fun p => by simp [Fin.snoc]
    simp only [h0, h1, h2, h3]
    constructor
    · intro h; apply extM; intro p; rw [mem_concatHeadTail]; exact (h p).symm
    · intro heq p; rw [← heq]; exact mem_concatHeadTail

end Collapse
end Erdos623
