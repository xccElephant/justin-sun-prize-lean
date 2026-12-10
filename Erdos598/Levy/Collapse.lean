/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos598.Forcing.Cardinals

/-!
# Levy Collapse `Col(ω₁, < κ)` Inside Models of ZFC

For any model `M ⊨ ZFC` and strongly inaccessible cardinal `κ` inside `M`, this module
constructs the internal Levy collapse forcing poset `levyCollPoset (omega1M M) κ` of
countable partial functions `p : (κ × ω₁) ⇀ κ` satisfying `p(α, ξ) ∈ α`, and proves:

1. **`ω₁`-closure** (`levyCollPoset_isKappaClosed`): `IsKappaClosedM ℙ (omega1M M)`.
2. **`κ`-chain condition** (`levyCollPoset_isKappaCC`): `IsKappaCCM ℙ κ` via an `ω₁`-length
   closing-off argument using regularity and strong-limit closure of `κ`.
3. **Collapse surjections** (`levyCollPoset_collapses`): for every `α ∈ₘ κ`,
   `CardLeM (embedG ℙ hG α) (embedG ℙ hG (omega1M M))` holds in `ForcingExt ℙ hG`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos598
namespace Levy

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. `ω₁` and Countability Helpers -/

/-- The first uncountable cardinal `ω₁ = (ωₘ)⁺` inside `M`. -/
noncomputable def omega1M (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  succCardM (omegaM M)

lemma omega1M_isRegular : IsRegularCardM (omega1M M) :=
  succCardM_isRegular ⟨omegaM_isCardinal, subM_refl _⟩

lemma omega1M_isInfCardinal : IsInfCardinalM (omega1M M) :=
  omega1M_isRegular.1

lemma omegaM_mem_omega1M : omegaM M ∈ₘ omega1M M :=
  (succCardM_spec omegaM_isCardinal).2.2.1

lemma cardLtM_omega1M_iff {X : M} :
    CardLtM X (omega1M M) ↔ CardLeM X (omegaM M) := by
  have hspec := succCardM_spec (M := M) omegaM_isCardinal
  rw [← cardM_lt_iff, omega1M, cardM_eq_self hspec.1, ← cardM_le_iff, cardM_eq_self omegaM_isCardinal]
  constructor
  · intro hlt
    exact hspec.2.2.2 (cardM X) hlt (cardM_isCardinal X)
  · intro hle
    rcases (ord_sub_iff (cardM_isCardinal X).1 omegaM_isOrdinal).mp hle with hlt | heq
    · exact hspec.1.1.1 _ hspec.2.2.1 _ hlt
    · rw [heq]; exact hspec.2.2.1

/-- Cantor's theorem inside `M`: `|X| < |𝒫(X)|`. -/
lemma cantorM_cardLt (X : M) : CardLtM X (powersetM X) := by
  have hle : CardLeM X (powersetM X) := by
    let s := mkFuncM X defFn1_singM
    have hs : IsFuncM s X (powersetM X) :=
      isFuncM_mkFuncM defFn1_singM fun x hx => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hx
    refine ⟨s, hs, fun x hx y hy heq => ?_⟩
    rw [appM_mkFuncM defFn1_singM (fun a ha => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ ha) hx,
        appM_mkFuncM defFn1_singM (fun a ha => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ ha) hy] at heq
    exact mem_singM.mp (heq ▸ mem_singM.mpr rfl)
  refine ⟨hle, fun ⟨f, hf_bij⟩ => ?_⟩
  have hdiag_def : Def1 M (fun x => ¬ (x ∈ₘ (f ⬝ₘ x))) :=
    ((Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM f).and Def2.mem)).iff_of_equiv fun x =>
      ⟨fun ⟨_, hy, hxy⟩ => by dsimp only at hy; exact hy ▸ hxy, fun h => ⟨f ⬝ₘ x, rfl, h⟩⟩).not
  set D := sepM X hdiag_def
  have hDP : D ∈ₘ powersetM X := mem_powersetM.mpr (sepM_sub hdiag_def)
  obtain ⟨x, hxX, hfx⟩ := hf_bij.2 D hDP
  by_cases hxD : x ∈ₘ D
  · exact ((mem_sepM hdiag_def).mp hxD).2 (hfx.symm ▸ hxD)
  · exact hxD ((mem_sepM hdiag_def).mpr ⟨hxX, fun h => hxD (hfx ▸ h)⟩)

/-- At a strongly inaccessible cardinal `κ > ω`, we have `ω₁ ∈ₘ κ`. -/
lemma omega1M_mem_of_strongLimit {κ : M} (hκ_card : IsCardinalM κ)
    (hκ_sl : ∀ δ : M, δ ∈ₘ κ → CardLtM (powersetM δ) κ)
    (hω_lt : omegaM M ∈ₘ κ) :
    omega1M M ∈ₘ κ := by
  have hP_lt : cardM (powersetM (omegaM M)) ∈ₘ κ := by
    rw [← cardM_eq_self hκ_card]; exact cardM_lt_iff.mpr (hκ_sl _ hω_lt)
  have hω_lt_P : omegaM M ∈ₘ cardM (powersetM (omegaM M)) := by
    have h1 := cardM_lt_iff.mpr (cantorM_cardLt (omegaM M))
    rwa [cardM_eq_self omegaM_isCardinal] at h1
  have hω₁_le_P : omega1M M ⊆ₘ cardM (powersetM (omegaM M)) := by
    rcases ord_trichotomy (omega1M_isInfCardinal (M := M)).1.1 (cardM_isCardinal (powersetM (omegaM M))).1 with hlt | heq | hgt
    · exact (cardM_isCardinal _).1.1 _ hlt
    · rw [heq]; exact subM_refl _
    · exfalso
      have hsub := (succCardM_spec omegaM_isCardinal).2.2.2 _ hgt (cardM_isCardinal _)
      exact mem_irreflM _ (hsub _ hω_lt_P)
  rcases (ord_sub_iff omega1M_isInfCardinal.1.1 (cardM_isCardinal _).1).mp hω₁_le_P with hlt | heq
  · exact hκ_card.1.1 _ hP_lt _ hlt
  · rw [heq]; exact hP_lt

/-! ### 2. The Levy Collapse Forcing Poset `levyCollPoset ω₁ κ` -/

/-- Predicate characterizing conditions in `Col(ω₁, < κ)`: countable partial functions
`p ⊆ (κ × ω₁) × κ` satisfying `p(α, ξ) ∈ α`. -/
def IsLevyCond (ω₁ κ p : M) : Prop :=
  p ⊆ₘ ((κ ×ₘ ω₁) ×ₘ κ) ∧
  (∀ u v : M, u ∈ₘ p → v ∈ₘ p → fstM u = fstM v → sndM u = sndM v) ∧
  CardLeM (domM p) (omegaM M) ∧
  (∀ u : M, u ∈ₘ p → sndM u ∈ₘ fstM (fstM u))

lemma def1_isLevyCond (ω₁ κ : M) : Def1 M (IsLevyCond ω₁ κ) := by
  have h1 : Def1 M (fun p => p ⊆ₘ ((κ ×ₘ ω₁) ×ₘ κ)) :=
    Def1.of_def2_right ((κ ×ₘ ω₁) ×ₘ κ) def2_subM
  have h2 : Def1 M (fun p => ∀ u v : M, u ∈ₘ p → v ∈ₘ p → fstM u = fstM v → sndM u = sndM v) := by
    have hfeq : Def2 M (fun u v => fstM u = fstM v) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12 defFn1_fstM))).iff_of_equiv
        fun u v => ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨fstM u, rfl, h.symm⟩⟩
    have hseq : Def2 M (fun u v => sndM u = sndM v) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 defFn1_sndM))).iff_of_equiv
        fun u v => ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨sndM u, rfl, h.symm⟩⟩
    exact Def1.all_of_def2 (Def2.all_of_def3
      ((Def3.of_def2_01 Def2.mem.swap).imp
        ((Def3.of_def2_02 Def2.mem.swap).imp
          ((Def3.of_def2_12 hfeq).imp (Def3.of_def2_12 hseq)))))
  have h3 : Def1 M (fun p => CardLeM (domM p) (omegaM M)) :=
    Def1.comp_fn defFn1_domM (Def1.of_def2_right (omegaM M) def2_cardLeM)
  have h4 : Def1 M (fun p => ∀ u : M, u ∈ₘ p → sndM u ∈ₘ fstM (fstM u)) := by
    have hff : DefFn1 M (fun u => fstM (fstM u)) := DefFn1.comp defFn1_fstM defFn1_fstM
    have hbd : Def1 M (fun u => sndM u ∈ₘ fstM (fstM u)) :=
      (Def1.ex_of_def2 (Def2.ex_of_def3
        ((Def3.of_def2_01 defFn1_sndM).and ((Def3.of_def2_02 hff).and (Def3.of_def2_12 Def2.mem))))).iff_of_equiv
        fun u => ⟨fun ⟨_, _, hs, hf, hm⟩ => by dsimp only at hs hf; rw [hs, hf]; exact hm,
          fun h => ⟨sndM u, fstM (fstM u), rfl, rfl, h⟩⟩
    exact Def1.all_of_def2 (Def2.mem.swap.imp (Def2.of_def1_right hbd))
  exact h1.and (h2.and (h3.and h4))

/-- The internal Levy collapse forcing poset `Col(ω₁, < κ)` inside `M`. -/
noncomputable def levyCollPoset (ω₁ κ : M) : ForcingPoset M :=
  let P := sepM (powersetM ((κ ×ₘ ω₁) ×ₘ κ)) (def1_isLevyCond ω₁ κ)
  have hle_pred : Def1 M (fun pair => sndM pair ⊆ₘ fstM pair) :=
    (Def1.ex_of_def2 (Def2.ex_of_def3
      ((Def3.of_def2_01 defFn1_sndM).and ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12 def2_subM))))).iff_of_equiv
      fun pair => ⟨fun ⟨_, _, hs, hf, hsub⟩ => hs ▸ hf ▸ hsub, fun h => ⟨sndM pair, fstM pair, rfl, rfl, h⟩⟩
  let le := sepM (P ×ₘ P) hle_pred
  have h0_mem : emptyM M ∈ₘ P := by
    refine (mem_sepM _).mpr ⟨mem_powersetM.mpr fun _ h => (notMem_emptyM _ h).elim,
      fun _ h => (notMem_emptyM _ h).elim,
      fun _ _ h => (notMem_emptyM _ h).elim, ?_,
      fun _ h => (notMem_emptyM _ h).elim⟩
    exact cardLeM_of_subM fun x hx => by
      rcases mem_domM.mp hx with ⟨_, h⟩; exact (notMem_emptyM _ h).elim
  { P := P
    le := le
    one := emptyM M
    one_mem := h0_mem
    le_sub := sepM_sub _
    refl := fun p hp => (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hp, hp⟩, by
      rw [fstM_opairM, sndM_opairM]; exact subM_refl p⟩
    trans := fun p q r hpq hqr => by
      obtain ⟨hpq_p, hqp⟩ := (mem_sepM _).mp hpq
      obtain ⟨hqr_p, hrq⟩ := (mem_sepM _).mp hqr
      rw [fstM_opairM, sndM_opairM] at hqp hrq
      exact (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr
        ⟨(opairM_mem_prodM.mp hpq_p).1, (opairM_mem_prodM.mp hqr_p).2⟩, by
        rw [fstM_opairM, sndM_opairM]; exact subM_trans hrq hqp⟩
    le_one := fun p hp => (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hp, h0_mem⟩, by
      rw [fstM_opairM, sndM_opairM]; exact fun _ h => (notMem_emptyM _ h).elim⟩ }

lemma mem_levyCollPoset {ω₁ κ p : M} :
    p ∈ₘ (levyCollPoset ω₁ κ).P ↔ IsLevyCond ω₁ κ p := by
  simp only [levyCollPoset, mem_sepM, mem_powersetM]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma ple_levyCollPoset {ω₁ κ q p : M} :
    ple (levyCollPoset ω₁ κ) q p ↔ IsLevyCond ω₁ κ q ∧ IsLevyCond ω₁ κ p ∧ p ⊆ₘ q := by
  simp only [ple, levyCollPoset, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM, mem_powersetM]
  constructor
  · rintro ⟨⟨⟨_, hq⟩, ⟨_, hp⟩⟩, hsub⟩; exact ⟨hq, hp, hsub⟩
  · rintro ⟨hq, hp, hsub⟩; exact ⟨⟨⟨hq.1, hq⟩, ⟨hp.1, hp⟩⟩, hsub⟩

lemma levyCond_singleValued {ω₁ κ p x y₁ y₂ : M} (hp : IsLevyCond ω₁ κ p)
    (h1 : opairM x y₁ ∈ₘ p) (h2 : opairM x y₂ ∈ₘ p) : y₁ = y₂ := by
  have h := hp.2.1 (opairM x y₁) (opairM x y₂) h1 h2 (by rw [fstM_opairM, fstM_opairM])
  rwa [sndM_opairM, sndM_opairM] at h

lemma levyCond_coord {ω₁ κ p α ξ γ : M} (hp : IsLevyCond ω₁ κ p)
    (h : opairM (opairM α ξ) γ ∈ₘ p) : α ∈ₘ κ ∧ ξ ∈ₘ ω₁ ∧ γ ∈ₘ α := by
  have hm := opairM_mem_prodM.mp (hp.1 _ h)
  have hd := opairM_mem_prodM.mp hm.1
  have hb := hp.2.2.2 _ h
  rw [fstM_opairM, fstM_opairM, sndM_opairM] at hb
  exact ⟨hd.1, hd.2, hb⟩

/-! ### 3. `ω₁`-Closure of `levyCollPoset (omega1M M) κ` -/

/-- `levyCollPoset (omega1M M) κ` is `ω₁`-closed inside `M`. -/
theorem levyCollPoset_isKappaClosed (κ : M) :
    IsKappaClosedM (levyCollPoset (omega1M M) κ) (omega1M M) := by
  refine ⟨omega1M_isInfCardinal, fun γ s hγ_ord hγ_lt hs_fn hs_desc => ?_⟩
  set ℙ := levyCollPoset (omega1M M) κ
  set q := sUnionM (ranM s)
  have hq_cond : IsLevyCond (omega1M M) κ q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_sUnionM.mp hu with ⟨p, hp, hup⟩
      rcases mem_ranM.mp hp with ⟨α, hαp⟩
      have hpP : p ∈ₘ ℙ.P := (opairM_mem_prodM.mp (hs_fn.1 _ hαp)).2
      exact (mem_levyCollPoset.mp hpP).1 u hup
    · intro u v hu hv hfeq
      rcases mem_sUnionM.mp hu with ⟨p₁, hp₁, hup₁⟩
      rcases mem_sUnionM.mp hv with ⟨p₂, hp₂, hvp₂⟩
      rcases mem_ranM.mp hp₁ with ⟨α₁, hα₁⟩
      rcases mem_ranM.mp hp₂ with ⟨α₂, hα₂⟩
      have hα₁γ : α₁ ∈ₘ γ := (opairM_mem_prodM.mp (hs_fn.1 _ hα₁)).1
      have hα₂γ : α₂ ∈ₘ γ := (opairM_mem_prodM.mp (hs_fn.1 _ hα₂)).1
      have hp₁_eq : p₁ = (s ⬝ₘ α₁) := (appM_eq_of_mem hs_fn hα₁).symm
      have hp₂_eq : p₂ = (s ⬝ₘ α₂) := (appM_eq_of_mem hs_fn hα₂).symm
      rcases ord_trichotomy (isOrdinalM_mem hγ_ord hα₁γ) (isOrdinalM_mem hγ_ord hα₂γ) with hlt | rfl | hgt
      · have hle := (ple_levyCollPoset.mp (hs_desc α₁ α₂ hα₁γ hα₂γ hlt))
        exact hle.1.2.1 u v (hle.2.2 u (hp₁_eq ▸ hup₁)) (hp₂_eq ▸ hvp₂) hfeq
      · exact (mem_levyCollPoset.mp (appM_mem hs_fn hα₁γ)).2.1 u v (hp₁_eq ▸ hup₁) (hp₂_eq ▸ hvp₂) hfeq
      · have hle := (ple_levyCollPoset.mp (hs_desc α₂ α₁ hα₂γ hα₁γ hgt))
        exact hle.1.2.1 u v (hp₁_eq ▸ hup₁) (hle.2.2 v (hp₂_eq ▸ hvp₂)) hfeq
    · -- `domM q ⊆ₘ sUnionM (imageM (ranM s) defFn1_domM)` is a countable union of countable sets!
      set I := imageM (ranM s) defFn1_domM
      have hsub_dom : domM q ⊆ₘ sUnionM I := by
        intro x hx
        rcases mem_domM.mp hx with ⟨y, hxy⟩
        rcases mem_sUnionM.mp hxy with ⟨p, hp, hxyp⟩
        exact mem_sUnionM.mpr ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, hp, rfl⟩,
          mem_domM.mpr ⟨y, hxyp⟩⟩
      have hγ_le_ω : CardLeM γ (omegaM M) := by
        rw [← cardLtM_omega1M_iff, ← cardM_lt_iff, cardM_eq_self omega1M_isInfCardinal.1]
        rcases (ord_sub_iff (cardM_isCardinal γ).1 hγ_ord).mp (cardM_sub_ord hγ_ord) with hlt | heq
        · exact omega1M_isInfCardinal.1.1.1 γ hγ_lt _ hlt
        · rw [heq]; exact hγ_lt
      have hI_le_ω : CardLeM I (omegaM M) := by
        have hg_def : DefFn1 M (fun α => domM (s ⬝ₘ α)) :=
          DefFn1.comp (DefFn2.fix_left defFn2_appM s) defFn1_domM
        have hg_mem : ∀ α : M, α ∈ₘ γ → domM (s ⬝ₘ α) ∈ₘ I := fun α hα =>
          (mem_imageM defFn1_domM).mpr ⟨s ⬝ₘ α, mem_ranM.mpr ⟨α, opairM_appM_mem hs_fn hα⟩, rfl⟩
        have hg_fn : IsFuncM (mkFuncM γ hg_def) γ I := isFuncM_mkFuncM hg_def hg_mem
        have hI_le_γ : CardLeM I γ := cardLeM_of_surj hg_fn fun d hd => by
          rcases (mem_imageM defFn1_domM).mp hd with ⟨p, hp, rfl⟩
          rcases mem_ranM.mp hp with ⟨α, hαp⟩
          have hαγ : α ∈ₘ γ := (opairM_mem_prodM.mp (hs_fn.1 _ hαp)).1
          exact ⟨α, hαγ, by rw [appM_mkFuncM hg_def hg_mem hαγ, appM_eq_of_mem hs_fn hαp]⟩
        exact cardLeM_trans hI_le_γ hγ_le_ω
      have hU_le_ω : CardLeM (sUnionM I) (omegaM M) := by
        refine cardLeM_sUnion ⟨omegaM_isCardinal, subM_refl _⟩ hI_le_ω fun d hd => ?_
        rcases (mem_imageM defFn1_domM).mp hd with ⟨p, hp, rfl⟩
        rcases mem_ranM.mp hp with ⟨α, hαp⟩
        exact (mem_levyCollPoset.mp (opairM_mem_prodM.mp (hs_fn.1 _ hαp)).2).2.2.1
      exact cardLeM_trans (cardLeM_of_subM hsub_dom) hU_le_ω
    · intro u hu
      rcases mem_sUnionM.mp hu with ⟨p, hp, hup⟩
      rcases mem_ranM.mp hp with ⟨α, hαp⟩
      exact (mem_levyCollPoset.mp (opairM_mem_prodM.mp (hs_fn.1 _ hαp)).2).2.2.2 u hup
  refine ⟨q, mem_levyCollPoset.mpr hq_cond, fun α hα => ?_⟩
  exact ple_levyCollPoset.mpr ⟨hq_cond, mem_levyCollPoset.mp (appM_mem hs_fn hα),
    fun u hu => mem_sUnionM.mpr ⟨s ⬝ₘ α, mem_ranM.mpr ⟨α, opairM_appM_mem hs_fn hα⟩, hu⟩⟩

/-! ### 4. `κ`-Chain Condition of `levyCollPoset (omega1M M) κ` at Strongly Inaccessible `κ` -/

/-- `levyCollPoset (omega1M M) κ` satisfies the `κ`-chain condition whenever `κ` is strongly
inaccessible (`IsRegularCardM κ`, strong limit, `ω ∈ₘ κ`). -/
theorem levyCollPoset_isKappaCC {κ : M} (hκ_reg : IsRegularCardM κ)
    (hκ_sl : ∀ δ : M, δ ∈ₘ κ → CardLtM (powersetM δ) κ)
    (hω_lt : omegaM M ∈ₘ κ) :
    IsKappaCCM (levyCollPoset (omega1M M) κ) κ := by
  set ω₁ := omega1M M
  set ℙ := levyCollPoset ω₁ κ
  have hω₁_lt_κ : ω₁ ∈ₘ κ := omega1M_mem_of_strongLimit hκ_reg.1.1 hκ_sl hω_lt
  refine ⟨hκ_reg.1, fun A hA_anti => ?_⟩
  by_contra hnot_lt
  -- Extract an injection `p : κ → A ⊆ ℙ.P`.
  have hκ_le_A : CardLeM κ A := by
    rcases ord_trichotomy (cardM_isCardinal A).1 hκ_reg.1.1.1 with hlt | heq | hgt
    · exact (hnot_lt (cardM_lt_iff.mp (by rw [cardM_eq_self hκ_reg.1.1]; exact hlt))).elim
    · exact cardLeM_of_cardEqM (cardEqM_symm (cardM_eq_iff.mp (by rw [cardM_eq_self hκ_reg.1.1]; exact heq)))
    · exact cardLeM_trans (cardLeM_of_subM ((cardM_isCardinal A).1.1 _ hgt))
        (cardLeM_of_cardEqM (cardM_cardEq A))
  obtain ⟨p, hp_inj⟩ := hκ_le_A
  have hp_mem : ∀ α : M, α ∈ₘ κ → (p ⬝ₘ α) ∈ₘ ℙ.P := fun α hα => hA_anti.1 _ (appM_mem hp_inj.1 hα)
  -- Step 1: For any `δ ∈ₘ κ`, `R δ := { r ∈ ℙ.P | domM r ⊆ₘ δ ×ₘ ω₁ }` has cardinality `< κ`.
  have hR_def2 : Def2 M (fun δ r => domM r ⊆ₘ (δ ×ₘ ω₁)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        domM (xs 1) = xs 2 ∧ (xs 0 ×ₘ ω₁) = xs 3 ∧ xs 2 ⊆ₘ xs 3) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![1, 2]) defFn1_domM)).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![0, 3]) (DefFn2.fix_right defFn2_prodM ω₁))).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![2, 3]) def2_subM)))
    have h3 : Def3 M (fun δ r d => ∃ B, domM r = d ∧ (δ ×ₘ ω₁) = B ∧ d ⊆ₘ B) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Def2.ex_of_def3 h3).iff_of_equiv fun δ r =>
      ⟨fun ⟨_, _, hd, hB, hs⟩ => hd ▸ hB ▸ hs, fun h => ⟨domM r, δ ×ₘ ω₁, rfl, rfl, h⟩⟩
  let R : M → M := fun δ => sepM ℙ.P (Def1.of_def2_left δ hR_def2)
  have hR_lt : ∀ δ : M, δ ∈ₘ κ → CardLtM (R δ) κ := by
    intro δ hδ
    have hδ_ord : IsOrdinalM δ := isOrdinalM_mem hκ_reg.1.1.1 hδ
    have hR_sub_pow : R δ ⊆ₘ powersetM ((δ ×ₘ ω₁) ×ₘ δ) := by
      intro r hr
      obtain ⟨hrP, hr_dom⟩ := (mem_sepM _).mp hr
      have hr_cond := mem_levyCollPoset.mp hrP
      refine mem_powersetM.mpr fun u hu => ?_
      rcases mem_prodM.mp (hr_cond.1 u hu) with ⟨x, _, γ, _, rfl⟩
      have hx_dom : x ∈ₘ domM r := mem_domM.mpr ⟨γ, hu⟩
      have hx_dω := hr_dom x hx_dom
      rcases mem_prodM.mp hx_dω with ⟨α, hαδ, ξ, hξω, rfl⟩
      have hγα := (levyCond_coord hr_cond hu).2.2
      exact opairM_mem_prodM.mpr ⟨hx_dω, hδ_ord.1 α hαδ γ hγα⟩
    set μ := δ ∪ₘ ω₁
    have hμ_ord : IsOrdinalM μ := ord_union_isOrdinal hδ_ord omega1M_isInfCardinal.1.1
    have hμ_lt_κ : μ ∈ₘ κ := by
      show (δ ∪ₘ ω₁) ∈ₘ κ
      rcases ord_union_eq_max hδ_ord omega1M_isInfCardinal.1.1 with heq | heq
      · rw [heq]; exact hδ
      · rw [heq]; exact hω₁_lt_κ
    have hμ_inf : IsInfCardinalM (cardM μ) := by
      have hω_le_μ : omegaM M ⊆ₘ μ := subM_trans omega1M_isInfCardinal.2
        fun z hz => mem_unionM.mpr (Or.inr hz)
      have hω_le_c : omegaM M ⊆ₘ cardM μ := by
        rw [← cardM_eq_self omegaM_isCardinal]
        exact cardM_le_iff.mpr (cardLeM_of_subM hω_le_μ)
      exact ⟨cardM_isCardinal μ, hω_le_c⟩
    have hbox_le_c : CardLeM ((δ ×ₘ ω₁) ×ₘ δ) (cardM μ) := by
      have hδ_le : CardLeM δ (cardM μ) :=
        cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl hz))
          (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ)))
      have hω₁_le : CardLeM ω₁ (cardM μ) :=
        cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inr hz))
          (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ)))
      exact cardLeM_prod hμ_inf (cardLeM_prod hμ_inf hδ_le hω₁_le) hδ_le
    have hpow_le : CardLeM (powersetM ((δ ×ₘ ω₁) ×ₘ δ)) (powersetM (cardM μ)) := by
      obtain ⟨e, he_inj⟩ := hbox_le_c
      have himg_def : DefFn1 M (fun S => funcImgM e S) := DefFn2.fix_left defFn2_funcImgM e
      have himg_mem : ∀ S : M, S ∈ₘ powersetM ((δ ×ₘ ω₁) ×ₘ δ) → funcImgM e S ∈ₘ powersetM (cardM μ) :=
        fun S hS => mem_powersetM.mpr fun y hy => by
          rcases mem_funcImgM.mp hy with ⟨x, hxS, rfl⟩
          exact appM_mem he_inj.1 (mem_powersetM.mp hS x hxS)
      refine ⟨mkFuncM (powersetM ((δ ×ₘ ω₁) ×ₘ δ)) himg_def, isFuncM_mkFuncM himg_def himg_mem,
        fun S₁ hS₁ S₂ hS₂ heq => ?_⟩
      rw [appM_mkFuncM himg_def himg_mem hS₁, appM_mkFuncM himg_def himg_mem hS₂] at heq
      refine extM fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · have hx1 : (e ⬝ₘ x) ∈ₘ funcImgM e S₂ := heq ▸ mem_funcImgM.mpr ⟨x, hx, rfl⟩
        rcases mem_funcImgM.mp hx1 with ⟨x', hx', hxe⟩
        exact (he_inj.2 x' (mem_powersetM.mp hS₂ x' hx') x (mem_powersetM.mp hS₁ x hx) hxe) ▸ hx'
      · have hx2 : (e ⬝ₘ x) ∈ₘ funcImgM e S₁ := heq.symm ▸ mem_funcImgM.mpr ⟨x, hx, rfl⟩
        rcases mem_funcImgM.mp hx2 with ⟨x', hx', hxe⟩
        exact (he_inj.2 x' (mem_powersetM.mp hS₁ x' hx') x (mem_powersetM.mp hS₂ x hx) hxe) ▸ hx'
    have hc_lt_κ : cardM μ ∈ₘ κ := by
      rcases (ord_sub_iff (cardM_isCardinal μ).1 hμ_ord).mp (cardM_sub_ord hμ_ord) with hlt | heq
      · exact hκ_reg.1.1.1.1 μ hμ_lt_κ _ hlt
      · rw [heq]; exact hμ_lt_κ
    have hP_lt_κ : CardLtM (powersetM (cardM μ)) κ := hκ_sl (cardM μ) hc_lt_κ
    have hR_le_P : CardLeM (R δ) (powersetM (cardM μ)) :=
      cardLeM_trans (cardLeM_of_subM hR_sub_pow) hpow_le
    rw [← cardM_lt_iff, cardM_eq_self hκ_reg.1.1]
    have h1 : cardM (powersetM (cardM μ)) ∈ₘ κ := by
      rw [← cardM_eq_self hκ_reg.1.1]; exact cardM_lt_iff.mpr hP_lt_κ
    have h2 : cardM (R δ) ⊆ₘ cardM (powersetM (cardM μ)) := cardM_le_iff.mpr hR_le_P
    rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal _).1).mp h2 with hlt | heq
    · exact hκ_reg.1.1.1.1 _ h1 _ hlt
    · rw [heq]; exact h1
  -- Step 2: `supDom q ∈ₘ κ` bounds the first coordinates of `domM q` for every `q ∈ₘ ℙ.P`.
  have hsupDom_rel : Def2 M (fun q η => η ∈ₘ κ ∧ domM q ⊆ₘ (η ×ₘ ω₁)) :=
    (Def2.of_def1_right (Def1.mem_const κ)).and hR_def2.swap
  let supDom : M → M := ordMinM _ hsupDom_rel
  have hsupDom_def : DefFn1 M supDom := defFn1_ordMinM hsupDom_rel
  have hsupDom_spec : ∀ q : M, q ∈ₘ ℙ.P → supDom q ∈ₘ κ ∧ domM q ⊆ₘ (supDom q ×ₘ ω₁) := by
    intro q hq
    have hq_cond := mem_levyCollPoset.mp hq
    have hdom_lt_κ : cardM (domM q) ∈ₘ κ := by
      have h1 : cardM (domM q) ⊆ₘ omegaM M := by
        rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr hq_cond.2.2.1
      rcases (ord_sub_iff (cardM_isCardinal _).1 omegaM_isOrdinal).mp h1 with hlt | heq
      · exact hκ_reg.1.1.1.1 _ hω_lt _ hlt
      · rw [heq]; exact hω_lt
    obtain ⟨e, he_bij⟩ := cardM_cardEq (domM q)
    let fFn : M → M := fun i => fstM (e ⬝ₘ i)
    have hfFn_def : DefFn1 M fFn := DefFn1.comp (DefFn2.fix_left defFn2_appM e) defFn1_fstM
    have hfFn_mem : ∀ i : M, i ∈ₘ cardM (domM q) → fFn i ∈ₘ κ := fun i hi => by
      rcases mem_domM.mp (appM_mem he_bij.1.1 hi) with ⟨γ, hγ⟩
      rcases mem_prodM.mp (opairM_mem_prodM.mp (hq_cond.1 _ hγ)).1 with ⟨α, hα, ξ, _, heq⟩
      dsimp only [fFn]; rw [heq, fstM_opairM]; exact hα
    obtain ⟨η, hηκ, hηbd⟩ := hκ_reg.2 (cardM (domM q)) (mkFuncM (cardM (domM q)) hfFn_def)
      hdom_lt_κ (isFuncM_mkFuncM hfFn_def hfFn_mem)
    have hex : ∃ η' : M, IsOrdinalM η' ∧ η' ∈ₘ κ ∧ domM q ⊆ₘ (η' ×ₘ ω₁) := by
      refine ⟨η, isOrdinalM_mem hκ_reg.1.1.1 hηκ, hηκ, fun x hx => ?_⟩
      rcases mem_domM.mp hx with ⟨γ, hγ⟩
      rcases mem_prodM.mp (opairM_mem_prodM.mp (hq_cond.1 _ hγ)).1 with ⟨α, _, ξ, hξ, rfl⟩
      obtain ⟨i, hi, hei⟩ := he_bij.2 (opairM α ξ) hx
      have h1 := hηbd i hi
      rw [appM_mkFuncM hfFn_def hfFn_mem hi] at h1
      dsimp only [fFn] at h1
      rw [hei, fstM_opairM] at h1
      exact opairM_mem_prodM.mpr ⟨h1, hξ⟩
    exact (ordMinM_spec hsupDom_rel hex).2.1
  -- Step 3: Define the closing-off operator `stepOrd δ ∈ₘ κ` for `δ ∈ₘ κ`.
  have hInS_def : Def3 M (fun δ r α => α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) := by
    have hrest : DefFn2 M (fun δ α => restrictM (p ⬝ₘ α) (δ ×ₘ ω₁)) := by
      have h5 : Definable M (fun ys : Fin 5 → M =>
          (p ⬝ₘ ys 1) = ys 3 ∧ (ys 0 ×ₘ ω₁) = ys 4 ∧ restrictM (ys 3) (ys 4) = ys 2) :=
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![1, 3]) (DefFn2.fix_left defFn2_appM p))).and
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![0, 4]) (DefFn2.fix_right defFn2_prodM ω₁))).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![3, 4, 2]) defFn2_restrictM)))
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∃ B, (p ⬝ₘ xs 1) = xs 3 ∧ (xs 0 ×ₘ ω₁) = B ∧ restrictM (xs 3) B = xs 2) :=
        (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨_, _, h1, h2, h3⟩ => h1 ▸ h2 ▸ h3,
               fun h => ⟨p ⬝ₘ xs 1, xs 0 ×ₘ ω₁, rfl, rfl, h⟩⟩
    have heq : Def3 M (fun δ r α => restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![0, 2, 1]) hrest)
    exact (Def3.of_def1_2 (Def1.mem_const κ)).and heq
  have hBd_def : Def3 M (fun δ r b => ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 3 ∈ₘ κ ∧ restrictM (p ⬝ₘ xs 3) (xs 0 ×ₘ ω₁) = xs 1) → xs 3 ∈ₘ xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![0, 1, 3]) hInS_def)).imp
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3, 2]) Def2.mem))
    exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have hHasBd_def : Def2 M (fun δ r => ∃ b : M, b ∈ₘ κ ∧
      ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) :=
    Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const κ)).and hBd_def)
  have hStep_rel : Def2 M (fun δ η => η ∈ₘ κ ∧ δ ∈ₘ η ∧
      ∀ r : M, r ∈ₘ ℙ.P → domM r ⊆ₘ (δ ×ₘ ω₁) →
        ((∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ b : M, b ∈ₘ η ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) ∧
        ((¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ α : M, α ∈ₘ η ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ η)) := by
    have h4_bd : Definable M (fun xs : Fin 4 → M =>
        ∃ b : M, b ∈ₘ xs 1 ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (xs 0 ×ₘ ω₁) = xs 2) → α ∈ₘ b) := by
      have h5 : Definable M (fun ys : Fin 5 → M =>
          ys 4 ∈ₘ ys 1 ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (ys 0 ×ₘ ω₁) = ys 2) → α ∈ₘ ys 4) :=
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![4, 1]) Def2.mem)).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![0, 2, 4]) hBd_def))
      exact (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h4_wit : Definable M (fun xs : Fin 4 → M =>
        ∃ α : M, α ∈ₘ xs 1 ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (xs 0 ×ₘ ω₁) = xs 2) ∧ supDom (p ⬝ₘ α) ∈ₘ xs 1) := by
      have hsupP : DefFn1 M (fun α => supDom (p ⬝ₘ α)) :=
        DefFn1.comp (DefFn2.fix_left defFn2_appM p) hsupDom_def
      have hsup_lt : Def2 M (fun α η => supDom (p ⬝ₘ α) ∈ₘ η) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 hsupP).and (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv
          fun α η => ⟨fun ⟨_, h1, h2⟩ => by dsimp only at h1; rw [h1]; exact h2,
            fun h => ⟨supDom (p ⬝ₘ α), rfl, h⟩⟩
      have h5 : Definable M (fun ys : Fin 5 → M =>
          ys 4 ∈ₘ ys 1 ∧ (ys 4 ∈ₘ κ ∧ restrictM (p ⬝ₘ ys 4) (ys 0 ×ₘ ω₁) = ys 2) ∧ supDom (p ⬝ₘ ys 4) ∈ₘ ys 1) :=
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![4, 1]) Def2.mem)).and
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![0, 2, 4]) hInS_def)).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := ![4, 1]) hsup_lt)))
      exact (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h3_r : Def3 M (fun δ η r => r ∈ₘ ℙ.P → domM r ⊆ₘ (δ ×ₘ ω₁) →
        ((∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ b : M, b ∈ₘ η ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) ∧
        ((¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ α : M, α ∈ₘ η ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ η)) := by
      have hhas : Def3 M (fun δ _ r => ∃ b : M, b ∈ₘ κ ∧
          ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) :=
        Def3.of_def2_02 hHasBd_def
      have hbd3 : Def3 M (fun δ η r => ∃ b : M, b ∈ₘ η ∧
          ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![0, 1, 2, 0]) h4_bd)
      have hwit3 : Def3 M (fun δ η r => ∃ α : M, α ∈ₘ η ∧
          (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ η) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![0, 1, 2, 0]) h4_wit)
      exact (Def3.of_def1_2 (Def1.mem_const ℙ.P)).imp
        ((Def3.of_def2_02 hR_def2).imp ((hhas.imp hbd3).and (hhas.not.imp hwit3)))
    exact (Def2.of_def1_right (Def1.mem_const κ)).and (Def2.mem.and (Def2.all_of_def3 h3_r))
  let stepOrd : M → M := ordMinM _ hStep_rel
  have hstepOrd_def : DefFn1 M stepOrd := defFn1_ordMinM hStep_rel
  have hstepOrd_spec : ∀ δ : M, δ ∈ₘ κ → stepOrd δ ∈ₘ κ ∧ δ ∈ₘ stepOrd δ ∧
      ∀ r : M, r ∈ₘ R δ →
        ((∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ b : M, b ∈ₘ stepOrd δ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) ∧
        ((¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ α : M, α ∈ₘ stepOrd δ ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧
            supDom (p ⬝ₘ α) ∈ₘ stepOrd δ) := by
    intro δ hδ
    -- For each `r ∈ₘ R δ`, pick an ordinal `val r ∈ₘ κ` bounding either a bound `b` or `(α, supDom(p α))`.
    have hVal_rel : Def2 M (fun r y => y ∈ₘ κ ∧
        ((∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ b : M, b ∈ₘ y ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) ∧
        ((¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ α : M, α ∈ₘ y ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ y)) := by
      have hhas1 : Def1 M (fun r => ∃ b : M, b ∈ₘ κ ∧
          ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) :=
        Def1.of_def2_left δ hHasBd_def
      have hbd2 : Def2 M (fun r y => ∃ b : M, b ∈ₘ y ∧
          ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) := by
        have hBd_rot : Def3 M (fun r b d =>
            ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (d ×ₘ ω₁) = r) → α ∈ₘ b) :=
          Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![2, 0, 1]) hBd_def)
        have hBd_δ : Def2 M (fun r b => ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) :=
          Def2.of_def3_third δ hBd_rot
        exact Def2.ex_of_def3 ((Def3.of_def2_12 Def2.mem.swap).and (Def3.of_def2_02 hBd_δ))
      have hwit2 : Def2 M (fun r y => ∃ α : M, α ∈ₘ y ∧
          (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ y) := by
        have hInS_rot : Def3 M (fun r α d => α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (d ×ₘ ω₁) = r) :=
          Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![2, 0, 1]) hInS_def)
        have hInS_δ : Def2 M (fun r α => α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) :=
          Def2.of_def3_third δ hInS_rot
        have hsupP : DefFn1 M (fun α => supDom (p ⬝ₘ α)) :=
          DefFn1.comp (DefFn2.fix_left defFn2_appM p) hsupDom_def
        have hsup_lt : Def2 M (fun α y => supDom (p ⬝ₘ α) ∈ₘ y) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 hsupP).and (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv
            fun α y => ⟨fun ⟨_, h1, h2⟩ => by dsimp only at h1; rw [h1]; exact h2,
              fun h => ⟨supDom (p ⬝ₘ α), rfl, h⟩⟩
        exact Def2.ex_of_def3 ((Def3.of_def2_12 Def2.mem.swap).and
          ((Def3.of_def2_02 hInS_δ).and (Def3.of_def2_12 hsup_lt.swap)))
      exact (Def2.of_def1_right (Def1.mem_const κ)).and
        (((Def2.of_def1_left hhas1).imp hbd2).and ((Def2.of_def1_left hhas1.not).imp hwit2))
    let val : M → M := ordMinM _ hVal_rel
    have hval_def : DefFn1 M val := defFn1_ordMinM hVal_rel
    have hsucc_κ : ∀ x : M, x ∈ₘ κ → succOrdM x ∈ₘ κ := fun x hx => by
      rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem hκ_reg.1.1.1 hx)) hκ_reg.1.1.1 with h | h | h
      · exact h
      · exfalso
        have hle_eq : CardLeM (succOrdM x) x := by
          by_cases hx_fin : x ∈ₘ omegaM M
          · exfalso; exact mem_asymmM hω_lt (h ▸ mem_omegaM_succ hx_fin)
          · have hω_le_x : omegaM M ⊆ₘ x := by
              rcases ord_trichotomy omegaM_isOrdinal (isOrdinalM_mem hκ_reg.1.1.1 hx) with h1 | h1 | h1
              · exact (isOrdinalM_mem hκ_reg.1.1.1 hx).1 _ h1
              · rw [h1]; exact subM_refl _
              · exact (hx_fin h1).elim
            have hcx_inf : IsInfCardinalM (cardM x) :=
              ⟨cardM_isCardinal x, by rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr (cardLeM_of_subM hω_le_x)⟩
            have hsing : CardLeM (singM x) (cardM x) := by
              have h0c : emptyM M ∈ₘ cardM x := hcx_inf.2 _ mem_omegaM_zero
              exact ⟨mkFuncM (singM x) (DefFn1.const (emptyM M)), isFuncM_mkFuncM _ fun _ _ => h0c,
                fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩
            have hsub : succOrdM x ⊆ₘ (singM x ∪ₘ x) := fun z hz =>
              (mem_succOrdM.mp hz).elim (fun h' => mem_unionM.mpr (Or.inl (mem_singM.mpr h')))
                (fun h' => mem_unionM.mpr (Or.inr h'))
            exact cardLeM_trans (cardLeM_of_subM hsub)
              (cardLeM_trans (cardLeM_union hcx_inf hsing (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq x))))
                (cardLeM_of_cardEqM (cardM_cardEq x)))
        exact not_cardLeM_of_ord_lt hκ_reg.1.1 hx (h ▸ hle_eq)
      · rcases mem_succOrdM.mp h with heq | hlt
        · exact (mem_irreflM _ (heq ▸ hx)).elim
        · exact (mem_asymmM hlt hx).elim
    have hval_spec : ∀ r : M, r ∈ₘ R δ → val r ∈ₘ κ ∧
        ((∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ b : M, b ∈ₘ val r ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) ∧
        ((¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
          ∃ α : M, α ∈ₘ val r ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ val r) := by
      intro r _
      have hex : ∃ y : M, IsOrdinalM y ∧ y ∈ₘ κ ∧
          ((∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
            ∃ b : M, b ∈ₘ y ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) ∧
          ((¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
            ∃ α : M, α ∈ₘ y ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ y) := by
        by_cases hbd : ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b
        · obtain ⟨b, hbκ, hball⟩ := hbd
          refine ⟨succOrdM b, isOrdinalM_succ (isOrdinalM_mem hκ_reg.1.1.1 hbκ), hsucc_κ b hbκ,
            fun _ => ⟨b, mem_succOrdM.mpr (Or.inl rfl), hball⟩, fun hno => (hno ⟨b, hbκ, hball⟩).elim⟩
        · have hexα : ∃ α : M, α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r := by
            by_contra hnone; push Not at hnone
            exact hbd ⟨emptyM M, hκ_reg.1.2 _ mem_omegaM_zero, fun α ⟨hακ, hr⟩ => (hnone α hακ hr).elim⟩
          obtain ⟨α, hακ, hαr⟩ := hexα
          have hsd := (hsupDom_spec (p ⬝ₘ α) (hp_mem α hακ)).1
          set m := α ∪ₘ supDom (p ⬝ₘ α)
          have hm_ord : IsOrdinalM m :=
            ord_union_isOrdinal (isOrdinalM_mem hκ_reg.1.1.1 hακ) (isOrdinalM_mem hκ_reg.1.1.1 hsd)
          have hm_κ : m ∈ₘ κ := by
            show (α ∪ₘ supDom (p ⬝ₘ α)) ∈ₘ κ
            rcases ord_union_eq_max (isOrdinalM_mem hκ_reg.1.1.1 hακ) (isOrdinalM_mem hκ_reg.1.1.1 hsd) with h | h
            · rw [h]; exact hακ
            · rw [h]; exact hsd
          refine ⟨succOrdM m, isOrdinalM_succ hm_ord, hsucc_κ m hm_κ, fun h => (hbd h).elim, fun _ => ?_⟩
          have hαm : α ∈ₘ succOrdM m := by
            rcases (ord_sub_iff (isOrdinalM_mem hκ_reg.1.1.1 hακ) hm_ord).mp
                (fun z hz => mem_unionM.mpr (Or.inl hz)) with hlt | heq
            · exact mem_succOrdM.mpr (Or.inr hlt)
            · exact mem_succOrdM.mpr (Or.inl heq)
          have hsdm : supDom (p ⬝ₘ α) ∈ₘ succOrdM m := by
            rcases (ord_sub_iff (isOrdinalM_mem hκ_reg.1.1.1 hsd) hm_ord).mp
                (fun z hz => mem_unionM.mpr (Or.inr hz)) with hlt | heq
            · exact mem_succOrdM.mpr (Or.inr hlt)
            · exact mem_succOrdM.mpr (Or.inl heq)
          exact ⟨α, hαm, ⟨hακ, hαr⟩, hsdm⟩
      exact (ordMinM_spec hVal_rel hex).2.1
    obtain ⟨e, he_bij⟩ := cardM_cardEq (R δ)
    have hR_card_lt : cardM (R δ) ∈ₘ κ := by
      rw [← cardM_eq_self hκ_reg.1.1]; exact cardM_lt_iff.mpr (hR_lt δ hδ)
    let fFn : M → M := fun i => val (e ⬝ₘ i)
    have hfFn_def : DefFn1 M fFn := DefFn1.comp (DefFn2.fix_left defFn2_appM e) hval_def
    have hfFn_mem : ∀ i : M, i ∈ₘ cardM (R δ) → fFn i ∈ₘ κ := fun i hi =>
      (hval_spec _ (appM_mem he_bij.1.1 hi)).1
    obtain ⟨η₁, hη₁κ, hη₁bd⟩ := hκ_reg.2 (cardM (R δ)) (mkFuncM (cardM (R δ)) hfFn_def)
      hR_card_lt (isFuncM_mkFuncM hfFn_def hfFn_mem)
    set η := succOrdM (δ ∪ₘ η₁)
    have hδη_ord : IsOrdinalM (δ ∪ₘ η₁) :=
      ord_union_isOrdinal (isOrdinalM_mem hκ_reg.1.1.1 hδ) (isOrdinalM_mem hκ_reg.1.1.1 hη₁κ)
    have hδη_κ : (δ ∪ₘ η₁) ∈ₘ κ := by
      rcases ord_union_eq_max (isOrdinalM_mem hκ_reg.1.1.1 hδ) (isOrdinalM_mem hκ_reg.1.1.1 hη₁κ) with h | h
      · rw [h]; exact hδ
      · rw [h]; exact hη₁κ
    have hη_κ : η ∈ₘ κ := hsucc_κ _ hδη_κ
    have hδ_lt_η : δ ∈ₘ η := by
      rcases (ord_sub_iff (isOrdinalM_mem hκ_reg.1.1.1 hδ) hδη_ord).mp
          (fun z hz => mem_unionM.mpr (Or.inl hz)) with hlt | heq
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
    have hη₁_sub_η : η₁ ⊆ₘ η := fun z hz =>
      mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inr hz)))
    have hex_step : ∃ η' : M, IsOrdinalM η' ∧ η' ∈ₘ κ ∧ δ ∈ₘ η' ∧
        ∀ r : M, r ∈ₘ ℙ.P → domM r ⊆ₘ (δ ×ₘ ω₁) →
          ((∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
            ∃ b : M, b ∈ₘ η' ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) ∧
          ((¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) → α ∈ₘ b) →
            ∃ α : M, α ∈ₘ η' ∧ (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) (δ ×ₘ ω₁) = r) ∧ supDom (p ⬝ₘ α) ∈ₘ η') := by
      refine ⟨η, isOrdinalM_succ hδη_ord, hη_κ, hδ_lt_η, fun r hrP hr_dom => ?_⟩
      have hrR : r ∈ₘ R δ := (mem_sepM _).mpr ⟨hrP, hr_dom⟩
      obtain ⟨i, hi, hei⟩ := he_bij.2 r hrR
      have hval_lt_η₁ : val r ∈ₘ η₁ := by
        have h := hη₁bd i hi
        rw [appM_mkFuncM hfFn_def hfFn_mem hi] at h
        dsimp only [fFn] at h; rwa [hei] at h
      have hval_sub_η : val r ⊆ₘ η :=
        subM_trans ((isOrdinalM_mem hκ_reg.1.1.1 hη₁κ).1 _ hval_lt_η₁) hη₁_sub_η
      have hsp := hval_spec r hrR
      exact ⟨fun hbd => let ⟨b, hb, hall⟩ := hsp.2.1 hbd; ⟨b, hval_sub_η b hb, hall⟩,
             fun hno => let ⟨α, hα, hαS, hsd⟩ := hsp.2.2 hno; ⟨α, hval_sub_η α hα, hαS, hval_sub_η _ hsd⟩⟩
    have hs := (ordMinM_spec hStep_rel hex_step).2.1
    exact ⟨hs.1, hs.2.1, fun r hr => hs.2.2 r ((mem_sepM _).mp hr).1 ((mem_sepM _).mp hr).2⟩
  -- Step 4: Transfinite recursion of length `ω₁`: `seq ξ = stepOrd (sUnionM (ranM (seq ↾ ξ)))`.
  let recG : M → M := fun h => stepOrd (sUnionM (ranM h))
  have hrecG_def : DefFn1 M recG :=
    DefFn1.comp (DefFn1.comp defFn1_ranM defFn1_sUnionM) hstepOrd_def
  obtain ⟨seq, hseq_ord, hseq_fn, hseq_rec⟩ := transfinite_rec hrecG_def ω₁ omega1M_isInfCardinal.1.1
  have hseq_lt_κ : ∀ ξ : M, ξ ∈ₘ ω₁ → (seq ⬝ₘ ξ) ∈ₘ κ := by
    have hP : Def1 M (fun ξ => ξ ∈ₘ ω₁ → (seq ⬝ₘ ξ) ∈ₘ κ) :=
      (Def1.mem_const ω₁).imp (Def1.comp_fn (DefFn2.fix_left defFn2_appM seq) (Def1.mem_const κ))
    intro ξ hξ
    refine ord_ind hP (fun ζ hζ ih hζω₁ => ?_) ξ (isOrdinalM_mem omega1M_isInfCardinal.1.1 hξ) hξ
    have hrest := isFuncM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ζ hζω₁)
    have hrest_κ : IsFuncM (restrictM seq ζ) ζ κ :=
      ⟨fun u hu => by
        rcases mem_prodM.mp (hrest.1 u hu) with ⟨ι, hι, y, _, rfl⟩
        have hy : y = (seq ⬝ₘ ι) := (appM_eq_of_mem hrest hu).symm.trans
          (appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ζ hζω₁) hι)
        exact opairM_mem_prodM.mpr ⟨hι, hy ▸ ih ι hι (omega1M_isInfCardinal.1.1.1 ζ hζω₁ ι hι)⟩,
       fun ι hι => by
        obtain ⟨y, _, hιy, huniq⟩ := hrest.2 ι hι
        have hy : y = (seq ⬝ₘ ι) := (appM_eq_of_mem hrest hιy).symm.trans
          (appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ζ hζω₁) hι)
        exact ⟨y, hy ▸ ih ι hι (omega1M_isInfCardinal.1.1.1 ζ hζω₁ ι hι), hιy, huniq⟩⟩
    obtain ⟨μ, hμκ, hμbd⟩ := hκ_reg.2 ζ (restrictM seq ζ)
      (hκ_reg.1.1.1.1 ω₁ hω₁_lt_κ ζ hζω₁) hrest_κ
    have hu_ord : IsOrdinalM (sUnionM (ranM (restrictM seq ζ))) := isOrdinalM_sUnion fun y hy => by
      rcases mem_ranM.mp hy with ⟨ι, hιy⟩
      exact isOrdinalM_mem hκ_reg.1.1.1 (opairM_mem_prodM.mp (hrest_κ.1 _ hιy)).2
    have hu_sub_μ : sUnionM (ranM (restrictM seq ζ)) ⊆ₘ μ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨y, hy, hzy⟩
      rcases mem_ranM.mp hy with ⟨ι, hιy⟩
      have hιζ := (opairM_mem_prodM.mp (hrest_κ.1 _ hιy)).1
      have hy_lt : y ∈ₘ μ := (appM_eq_of_mem hrest_κ hιy) ▸ hμbd ι hιζ
      exact (isOrdinalM_mem hκ_reg.1.1.1 hμκ).1 y hy_lt z hzy
    have hu_lt_κ : sUnionM (ranM (restrictM seq ζ)) ∈ₘ κ := by
      rcases (ord_sub_iff hu_ord (isOrdinalM_mem hκ_reg.1.1.1 hμκ)).mp hu_sub_μ with hlt | heq
      · exact hκ_reg.1.1.1.1 μ hμκ _ hlt
      · rw [heq]; exact hμκ
    rw [hseq_rec ζ hζω₁]; exact (hstepOrd_spec _ hu_lt_κ).1
  have hseq_mono : ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ ω₁ → ξ₂ ∈ₘ ω₁ → ξ₁ ∈ₘ ξ₂ → (seq ⬝ₘ ξ₁) ∈ₘ (seq ⬝ₘ ξ₂) := by
    intro ξ₁ ξ₂ hξ₁ hξ₂ hlt
    have hrest := isFuncM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂)
    have h1_sub : (seq ⬝ₘ ξ₁) ⊆ₘ sUnionM (ranM (restrictM seq ξ₂)) := fun z hz =>
      mem_sUnionM.mpr ⟨seq ⬝ₘ ξ₁, mem_ranM.mpr ⟨ξ₁, by
        have h := opairM_appM_mem hrest hlt
        rwa [appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂) hlt] at h⟩, hz⟩
    have hu_ord : IsOrdinalM (sUnionM (ranM (restrictM seq ξ₂))) := isOrdinalM_sUnion fun y hy => by
      rcases mem_ranM.mp hy with ⟨ι, hιy⟩
      have hιξ₂ := (opairM_mem_prodM.mp (hrest.1 _ hιy)).1
      have hy_eq : y = (seq ⬝ₘ ι) := (appM_eq_of_mem hrest hιy).symm.trans
        (appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂) hιξ₂)
      exact hy_eq ▸ isOrdinalM_mem hκ_reg.1.1.1 (hseq_lt_κ ι (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂ ι hιξ₂))
    have hu_lt_κ : sUnionM (ranM (restrictM seq ξ₂)) ∈ₘ κ := by
      have hrest_κ : IsFuncM (restrictM seq ξ₂) ξ₂ κ :=
        ⟨fun u hu => by
          rcases mem_prodM.mp (hrest.1 u hu) with ⟨ι, hι, y, _, rfl⟩
          have hy := (appM_eq_of_mem hrest hu).symm.trans
            (appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂) hι)
          exact opairM_mem_prodM.mpr ⟨hι, hy ▸ hseq_lt_κ ι (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂ ι hι)⟩,
         fun ι hι => by
          obtain ⟨y, _, hιy, huniq⟩ := hrest.2 ι hι
          have hy := (appM_eq_of_mem hrest hιy).symm.trans
            (appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂) hι)
          exact ⟨y, hy ▸ hseq_lt_κ ι (omega1M_isInfCardinal.1.1.1 ξ₂ hξ₂ ι hι), hιy, huniq⟩⟩
      obtain ⟨μ, hμκ, hμbd⟩ := hκ_reg.2 ξ₂ (restrictM seq ξ₂)
        (hκ_reg.1.1.1.1 ω₁ hω₁_lt_κ ξ₂ hξ₂) hrest_κ
      have hsub : sUnionM (ranM (restrictM seq ξ₂)) ⊆ₘ μ := fun z hz => by
        rcases mem_sUnionM.mp hz with ⟨y, hy, hzy⟩
        rcases mem_ranM.mp hy with ⟨ι, hιy⟩
        exact (isOrdinalM_mem hκ_reg.1.1.1 hμκ).1 y
          ((appM_eq_of_mem hrest_κ hιy) ▸ hμbd ι (opairM_mem_prodM.mp (hrest_κ.1 _ hιy)).1) z hzy
      rcases (ord_sub_iff hu_ord (isOrdinalM_mem hκ_reg.1.1.1 hμκ)).mp hsub with h | h
      · exact hκ_reg.1.1.1.1 μ hμκ _ h
      · rw [h]; exact hμκ
    have hu_lt_s2 : sUnionM (ranM (restrictM seq ξ₂)) ∈ₘ (seq ⬝ₘ ξ₂) := by
      rw [hseq_rec ξ₂ hξ₂]; exact (hstepOrd_spec _ hu_lt_κ).2.1
    rcases (ord_sub_iff (isOrdinalM_mem hκ_reg.1.1.1 (hseq_lt_κ ξ₁ hξ₁)) hu_ord).mp h1_sub with h | h
    · exact (isOrdinalM_mem hκ_reg.1.1.1 (hseq_lt_κ ξ₂ hξ₂)).1 _ hu_lt_s2 _ h
    · rw [h]; exact hu_lt_s2
  have hsucc_ω₁ : ∀ ξ : M, ξ ∈ₘ ω₁ → succOrdM ξ ∈ₘ ω₁ := fun ξ hξ => by
    rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem omega1M_isInfCardinal.1.1 hξ)) omega1M_isInfCardinal.1.1 with h | h | h
    · exact h
    · exfalso
      have hξ_le : CardLeM ξ (omegaM M) := by
        rw [← cardLtM_omega1M_iff, ← cardM_lt_iff, cardM_eq_self omega1M_isInfCardinal.1]
        rcases (ord_sub_iff (cardM_isCardinal ξ).1 (isOrdinalM_mem omega1M_isInfCardinal.1.1 hξ)).mp
            (cardM_sub_ord (isOrdinalM_mem omega1M_isInfCardinal.1.1 hξ)) with h1 | h1
        · exact omega1M_isInfCardinal.1.1.1 ξ hξ _ h1
        · rw [h1]; exact hξ
      have hsing : CardLeM (singM ξ) (omegaM M) :=
        ⟨mkFuncM (singM ξ) (DefFn1.const (emptyM M)), isFuncM_mkFuncM _ fun _ _ => mem_omegaM_zero,
          fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩
      have hsub : succOrdM ξ ⊆ₘ (singM ξ ∪ₘ ξ) := fun z hz =>
        (mem_succOrdM.mp hz).elim (fun h' => mem_unionM.mpr (Or.inl (mem_singM.mpr h')))
          (fun h' => mem_unionM.mpr (Or.inr h'))
      have hle : CardLeM (succOrdM ξ) (omegaM M) :=
        cardLeM_trans (cardLeM_of_subM hsub) (cardLeM_union ⟨omegaM_isCardinal, subM_refl _⟩ hsing hξ_le)
      rw [h] at hle
      exact not_cardLeM_of_ord_lt omega1M_isInfCardinal.1 omegaM_mem_omega1M hle
    · rcases mem_succOrdM.mp h with heq | hlt
      · exact (mem_irreflM _ (heq ▸ hξ)).elim
      · exact (mem_asymmM hlt hξ).elim
  have hseq_succ : ∀ ξ : M, ξ ∈ₘ ω₁ → (seq ⬝ₘ succOrdM ξ) = stepOrd (seq ⬝ₘ ξ) := by
    intro ξ hξ
    have hξs := hsucc_ω₁ ξ hξ
    rw [hseq_rec (succOrdM ξ) hξs]
    dsimp only [recG]
    congr 1
    have hrest := isFuncM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 (succOrdM ξ) hξs)
    refine extM fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases mem_sUnionM.mp hz with ⟨y, hy, hzy⟩
      rcases mem_ranM.mp hy with ⟨ι, hιy⟩
      have hιs := (opairM_mem_prodM.mp (hrest.1 _ hιy)).1
      have hy_eq : y = (seq ⬝ₘ ι) := (appM_eq_of_mem hrest hιy).symm.trans
        (appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 (succOrdM ξ) hξs) hιs)
      rw [hy_eq] at hzy
      rcases mem_succOrdM.mp hιs with rfl | hιξ
      · exact hzy
      · exact (isOrdinalM_mem hκ_reg.1.1.1 (hseq_lt_κ ξ hξ)).1 _
          (hseq_mono ι ξ (omega1M_isInfCardinal.1.1.1 ξ hξ ι hιξ) hξ hιξ) z hzy
    · exact mem_sUnionM.mpr ⟨seq ⬝ₘ ξ, mem_ranM.mpr ⟨ξ, by
        have h := opairM_appM_mem hrest (mem_succOrdM.mpr (Or.inl rfl))
        rwa [appM_restrict hseq_fn (omega1M_isInfCardinal.1.1.1 (succOrdM ξ) hξs)
          (mem_succOrdM.mpr (Or.inl rfl))] at h⟩, hz⟩
  -- Step 5: Let `δ* := sUnionM (ranM seq) ∈ₘ κ` and analyze `p ⬝ₘ δ*`.
  set δs := sUnionM (ranM seq)
  have hseq_fn_κ : IsFuncM seq ω₁ κ :=
    ⟨fun u hu => by
      rcases mem_prodM.mp (hseq_fn.1 u hu) with ⟨ξ, hξ, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hξ, (appM_eq_of_mem hseq_fn hu) ▸ hseq_lt_κ ξ hξ⟩,
     fun ξ hξ => by
      obtain ⟨y, _, hξy, huniq⟩ := hseq_fn.2 ξ hξ
      exact ⟨y, (appM_eq_of_mem hseq_fn hξy) ▸ hseq_lt_κ ξ hξ, hξy, huniq⟩⟩
  have hδs_ord : IsOrdinalM δs := isOrdinalM_sUnion fun y hy => by
    rcases mem_ranM.mp hy with ⟨ξ, hξy⟩
    exact isOrdinalM_mem hκ_reg.1.1.1 (opairM_mem_prodM.mp (hseq_fn_κ.1 _ hξy)).2
  have hδs_lt_κ : δs ∈ₘ κ := by
    obtain ⟨μ, hμκ, hμbd⟩ := hκ_reg.2 ω₁ seq hω₁_lt_κ hseq_fn_κ
    have hsub : δs ⊆ₘ μ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨y, hy, hzy⟩
      rcases mem_ranM.mp hy with ⟨ξ, hξy⟩
      exact (isOrdinalM_mem hκ_reg.1.1.1 hμκ).1 y
        ((appM_eq_of_mem hseq_fn_κ hξy) ▸ hμbd ξ (opairM_mem_prodM.mp (hseq_fn_κ.1 _ hξy)).1) z hzy
    rcases (ord_sub_iff hδs_ord (isOrdinalM_mem hκ_reg.1.1.1 hμκ)).mp hsub with hlt | heq
    · exact hκ_reg.1.1.1.1 μ hμκ _ hlt
    · rw [heq]; exact hμκ
  have hseq_sub_δs : ∀ ξ : M, ξ ∈ₘ ω₁ → (seq ⬝ₘ ξ) ⊆ₘ δs := fun ξ hξ z hz =>
    mem_sUnionM.mpr ⟨seq ⬝ₘ ξ, mem_ranM.mpr ⟨ξ, opairM_appM_mem hseq_fn_κ hξ⟩, hz⟩
  -- Look at `D := { u ∈ₘ domM (p ⬝ₘ δs) | fstM u ∈ₘ δs }`, countable!
  have hD_def : Def1 M (fun u => fstM u ∈ₘ δs) :=
    Def1.comp_fn defFn1_fstM (Def1.mem_const δs)
  set D := sepM (domM (p ⬝ₘ δs)) hD_def
  have hD_lt_ω₁ : cardM D ∈ₘ ω₁ := by
    show cardM D ∈ₘ omega1M M
    rw [← cardM_eq_self omega1M_isInfCardinal.1, cardM_lt_iff, cardLtM_omega1M_iff]
    exact cardLeM_trans (cardLeM_of_subM (sepM_sub hD_def))
      (mem_levyCollPoset.mp (hp_mem δs hδs_lt_κ)).2.2.1
  have hIdx_rel : Def2 M (fun u ξ => ξ ∈ₘ ω₁ ∧ fstM u ∈ₘ (seq ⬝ₘ ξ)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        fstM (xs 0) = xs 2 ∧ (seq ⬝ₘ xs 1) = xs 3 ∧ xs 2 ∈ₘ xs 3) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![0, 2]) defFn1_fstM)).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![1, 3]) (DefFn2.fix_left defFn2_appM seq))).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![2, 3]) Def2.mem)))
    have h3 : Def3 M (fun u ξ a => ∃ b, fstM u = a ∧ (seq ⬝ₘ ξ) = b ∧ a ∈ₘ b) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hmem : Def2 M (fun u ξ => fstM u ∈ₘ (seq ⬝ₘ ξ)) :=
      (Def2.ex_of_def3 h3).iff_of_equiv fun u ξ =>
        ⟨fun ⟨_, _, h1, h2, h3⟩ => h1 ▸ h2 ▸ h3, fun h => ⟨fstM u, seq ⬝ₘ ξ, rfl, rfl, h⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const ω₁)).and hmem
  let idxOf : M → M := ordMinM _ hIdx_rel
  have hidxOf_def : DefFn1 M idxOf := defFn1_ordMinM hIdx_rel
  have hidxOf_spec : ∀ u : M, u ∈ₘ D → idxOf u ∈ₘ ω₁ ∧ fstM u ∈ₘ (seq ⬝ₘ idxOf u) := by
    intro u hu
    have hfu_δs : fstM u ∈ₘ δs := ((mem_sepM hD_def).mp hu).2
    rcases mem_sUnionM.mp hfu_δs with ⟨y, hy, hfy⟩
    rcases mem_ranM.mp hy with ⟨ξ, hξy⟩
    have hξω₁ := (opairM_mem_prodM.mp (hseq_fn_κ.1 _ hξy)).1
    have hyeq : y = (seq ⬝ₘ ξ) := (appM_eq_of_mem hseq_fn_κ hξy).symm
    exact (ordMinM_spec hIdx_rel ⟨ξ, isOrdinalM_mem omega1M_isInfCardinal.1.1 hξω₁, hξω₁, hyeq ▸ hfy⟩).2.1
  obtain ⟨eD, heD_bij⟩ := cardM_cardEq D
  let gFn : M → M := fun i => idxOf (eD ⬝ₘ i)
  have hgFn_def : DefFn1 M gFn := DefFn1.comp (DefFn2.fix_left defFn2_appM eD) hidxOf_def
  have hgFn_mem : ∀ i : M, i ∈ₘ cardM D → gFn i ∈ₘ ω₁ := fun i hi =>
    (hidxOf_spec _ (appM_mem heD_bij.1.1 hi)).1
  obtain ⟨ξ₀, hξ₀ω₁, hξ₀bd⟩ := omega1M_isRegular.2 (cardM D) (mkFuncM (cardM D) hgFn_def)
    hD_lt_ω₁ (isFuncM_mkFuncM hgFn_def hgFn_mem)
  have hD_sub_ξ₀ : D ⊆ₘ ((seq ⬝ₘ ξ₀) ×ₘ ω₁) := by
    intro u hu
    have hu_dom : u ∈ₘ domM (p ⬝ₘ δs) := ((mem_sepM hD_def).mp hu).1
    rcases mem_domM.mp hu_dom with ⟨γ, hγ⟩
    rcases mem_prodM.mp (opairM_mem_prodM.mp ((mem_levyCollPoset.mp (hp_mem δs hδs_lt_κ)).1 _ hγ)).1 with
      ⟨α, _, ζ, hζ, rfl⟩
    obtain ⟨i, hi, hei⟩ := heD_bij.2 (opairM α ζ) hu
    have hidx_lt : idxOf (opairM α ζ) ∈ₘ ξ₀ := by
      have h := hξ₀bd i hi
      rw [appM_mkFuncM hgFn_def hgFn_mem hi] at h
      dsimp only [gFn] at h; rwa [hei] at h
    have hidx_mem := (hidxOf_spec _ hu).1
    have hα_in := (hidxOf_spec _ hu).2
    rw [fstM_opairM] at hα_in
    have hs_lt := hseq_mono _ ξ₀ hidx_mem hξ₀ω₁ hidx_lt
    exact opairM_mem_prodM.mpr ⟨(isOrdinalM_mem hκ_reg.1.1.1 (hseq_lt_κ ξ₀ hξ₀ω₁)).1 _ hs_lt α hα_in, hζ⟩
  -- Step 6: Restrict `p ⬝ₘ δs` to `seq ξ₀ × ω₁`, find an earlier `α ∈ seq(ξ₀ + 1)` with the same restriction,
  -- and combine `p ⬝ₘ α ∪ p ⬝ₘ δs` to contradict `IsAntichainM ℙ A`!
  set r := restrictM (p ⬝ₘ δs) ((seq ⬝ₘ ξ₀) ×ₘ ω₁)
  have hpδ_cond := mem_levyCollPoset.mp (hp_mem δs hδs_lt_κ)
  have hr_sub_pδ : r ⊆ₘ (p ⬝ₘ δs) := fun u hu => (mem_restrictM.mp hu).1
  have hr_cond : IsLevyCond ω₁ κ r := by
    refine ⟨subM_trans hr_sub_pδ hpδ_cond.1,
      fun u v hu hv hfeq => hpδ_cond.2.1 u v (hr_sub_pδ u hu) (hr_sub_pδ v hv) hfeq,
      cardLeM_trans (cardLeM_of_subM fun x hx => ?_) hpδ_cond.2.2.1,
      fun u hu => hpδ_cond.2.2.2 u (hr_sub_pδ u hu)⟩
    rcases mem_domM.mp hx with ⟨y, hxy⟩
    exact mem_domM.mpr ⟨y, hr_sub_pδ _ hxy⟩
  have hr_dom : domM r ⊆ₘ ((seq ⬝ₘ ξ₀) ×ₘ ω₁) := by
    intro x hx
    rcases mem_domM.mp hx with ⟨y, hxy⟩
    rcases (mem_restrictM.mp hxy).2 with ⟨a, ha, b, heq⟩
    obtain ⟨rfl, _⟩ := opairM_inj heq
    exact ha
  have hr_mem_R : r ∈ₘ R (seq ⬝ₘ ξ₀) := (mem_sepM _).mpr ⟨mem_levyCollPoset.mpr hr_cond, hr_dom⟩
  have hstep := (hstepOrd_spec (seq ⬝ₘ ξ₀) (hseq_lt_κ ξ₀ hξ₀ω₁)).2.2 r hr_mem_R
  rw [← hseq_succ ξ₀ hξ₀ω₁] at hstep
  have hunbd : ¬ ∃ b : M, b ∈ₘ κ ∧ ∀ α : M, (α ∈ₘ κ ∧ restrictM (p ⬝ₘ α) ((seq ⬝ₘ ξ₀) ×ₘ ω₁) = r) → α ∈ₘ b := by
    intro hbd
    obtain ⟨b, hb_lt, hball⟩ := hstep.1 hbd
    have hδs_lt_b : δs ∈ₘ b := hball δs ⟨hδs_lt_κ, rfl⟩
    have hb_in_δs : b ∈ₘ δs := hseq_sub_δs (succOrdM ξ₀) (hsucc_ω₁ ξ₀ hξ₀ω₁) b hb_lt
    exact mem_irreflM δs (hδs_ord.1 b hb_in_δs δs hδs_lt_b)
  obtain ⟨α, hα_lt, ⟨hακ, hα_rest⟩, hsd_lt⟩ := hstep.2 hunbd
  have hα_in_δs : α ∈ₘ δs := hseq_sub_δs (succOrdM ξ₀) (hsucc_ω₁ ξ₀ hξ₀ω₁) α hα_lt
  have hα_ne_δs : α ≠ δs := fun h => mem_irreflM δs (h ▸ hα_in_δs)
  have hp_ne : (p ⬝ₘ α) ≠ (p ⬝ₘ δs) := fun h => hα_ne_δs (hp_inj.2 α hακ δs hδs_lt_κ h)
  have hsd_in_δs : supDom (p ⬝ₘ α) ∈ₘ δs := hseq_sub_δs (succOrdM ξ₀) (hsucc_ω₁ ξ₀ hξ₀ω₁) _ hsd_lt
  have hdomα_sub_δs : domM (p ⬝ₘ α) ⊆ₘ (δs ×ₘ ω₁) := fun x hx => by
    have hx_sd := (hsupDom_spec (p ⬝ₘ α) (hp_mem α hακ)).2 x hx
    rcases mem_prodM.mp hx_sd with ⟨β, hβ, ζ, hζ, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hδs_ord.1 _ hsd_in_δs β hβ, hζ⟩
  -- `q := (p ⬝ₘ α) ∪ₘ (p ⬝ₘ δs)` is a common extension in `ℙ`!
  set q := (p ⬝ₘ α) ∪ₘ (p ⬝ₘ δs)
  have hpα_cond := mem_levyCollPoset.mp (hp_mem α hακ)
  have hq_cond : IsLevyCond ω₁ κ q := by
    refine ⟨fun u hu => (mem_unionM.mp hu).elim (hpα_cond.1 u) (hpδ_cond.1 u), ?_, ?_,
      fun u hu => (mem_unionM.mp hu).elim (hpα_cond.2.2.2 u) (hpδ_cond.2.2.2 u)⟩
    · intro u v hu hv hfeq
      have hpair_u : ∃ x y : M, u = opairM x y := by
        rcases mem_prodM.mp ((mem_unionM.mp hu).elim (hpα_cond.1 u) (hpδ_cond.1 u)) with ⟨x, _, y, _, rfl⟩
        exact ⟨x, y, rfl⟩
      have hpair_v : ∃ x y : M, v = opairM x y := by
        rcases mem_prodM.mp ((mem_unionM.mp hv).elim (hpα_cond.1 v) (hpδ_cond.1 v)) with ⟨x, _, y, _, rfl⟩
        exact ⟨x, y, rfl⟩
      rcases hpair_u with ⟨x₁, y₁, rfl⟩
      rcases hpair_v with ⟨x₂, y₂, rfl⟩
      rw [fstM_opairM, fstM_opairM] at hfeq
      subst hfeq
      rw [sndM_opairM, sndM_opairM]
      rcases mem_unionM.mp hu with huα | huδ <;> rcases mem_unionM.mp hv with hvα | hvδ
      · exact levyCond_singleValued hpα_cond huα hvα
      · have hx_domα : x₁ ∈ₘ domM (p ⬝ₘ α) := mem_domM.mpr ⟨y₁, huα⟩
        have hx_domδ : x₁ ∈ₘ domM (p ⬝ₘ δs) := mem_domM.mpr ⟨y₂, hvδ⟩
        have hx_in_D : x₁ ∈ₘ D := (mem_sepM hD_def).mpr ⟨hx_domδ, by
          rcases mem_prodM.mp (hdomα_sub_δs x₁ hx_domα) with ⟨β, hβ, _, _, rfl⟩
          rw [fstM_opairM]; exact hβ⟩
        have hx_ξ₀ : x₁ ∈ₘ ((seq ⬝ₘ ξ₀) ×ₘ ω₁) := hD_sub_ξ₀ x₁ hx_in_D
        have h1r : opairM x₁ y₁ ∈ₘ r := hα_rest ▸ mem_restrictM.mpr ⟨huα, x₁, hx_ξ₀, y₁, rfl⟩
        have h2r : opairM x₁ y₂ ∈ₘ r := mem_restrictM.mpr ⟨hvδ, x₁, hx_ξ₀, y₂, rfl⟩
        exact levyCond_singleValued hr_cond h1r h2r
      · have hx_domα : x₁ ∈ₘ domM (p ⬝ₘ α) := mem_domM.mpr ⟨y₂, hvα⟩
        have hx_domδ : x₁ ∈ₘ domM (p ⬝ₘ δs) := mem_domM.mpr ⟨y₁, huδ⟩
        have hx_in_D : x₁ ∈ₘ D := (mem_sepM hD_def).mpr ⟨hx_domδ, by
          rcases mem_prodM.mp (hdomα_sub_δs x₁ hx_domα) with ⟨β, hβ, _, _, rfl⟩
          rw [fstM_opairM]; exact hβ⟩
        have hx_ξ₀ : x₁ ∈ₘ ((seq ⬝ₘ ξ₀) ×ₘ ω₁) := hD_sub_ξ₀ x₁ hx_in_D
        have h1r : opairM x₁ y₁ ∈ₘ r := mem_restrictM.mpr ⟨huδ, x₁, hx_ξ₀, y₁, rfl⟩
        have h2r : opairM x₁ y₂ ∈ₘ r := hα_rest ▸ mem_restrictM.mpr ⟨hvα, x₁, hx_ξ₀, y₂, rfl⟩
        exact levyCond_singleValued hr_cond h1r h2r
      · exact levyCond_singleValued hpδ_cond huδ hvδ
    · have hdom_sub : domM q ⊆ₘ (domM (p ⬝ₘ α) ∪ₘ domM (p ⬝ₘ δs)) := fun x hx => by
        rcases mem_domM.mp hx with ⟨y, hxy⟩
        exact (mem_unionM.mp hxy).elim
          (fun h => mem_unionM.mpr (Or.inl (mem_domM.mpr ⟨y, h⟩)))
          (fun h => mem_unionM.mpr (Or.inr (mem_domM.mpr ⟨y, h⟩)))
      exact cardLeM_trans (cardLeM_of_subM hdom_sub)
        (cardLeM_union ⟨omegaM_isCardinal, subM_refl _⟩ hpα_cond.2.2.1 hpδ_cond.2.2.1)
  have hcompat : compat ℙ (p ⬝ₘ α) (p ⬝ₘ δs) :=
    ⟨q, mem_levyCollPoset.mpr hq_cond,
      ple_levyCollPoset.mpr ⟨hq_cond, hpα_cond, fun u hu => mem_unionM.mpr (Or.inl hu)⟩,
      ple_levyCollPoset.mpr ⟨hq_cond, hpδ_cond, fun u hu => mem_unionM.mpr (Or.inr hu)⟩⟩
  exact hA_anti.2 (p ⬝ₘ α) (p ⬝ₘ δs) (appM_mem hp_inj.1 hακ) (appM_mem hp_inj.1 hδs_lt_κ) hp_ne hcompat

/-! ### 5. Generic Collapse Surjections `ω₁ ↠ α` for All `α < κ` -/

/-- Helper: inserting a fresh coordinate `⟨⟨α, ξ⟩, γ⟩` into a Levy condition `p` produces a valid
stronger condition. -/
private lemma insertM_levyCond {ω₁ κ p α ξ γ : M}
    (hp : IsLevyCond ω₁ κ p) (hα : α ∈ₘ κ) (hξ : ξ ∈ₘ ω₁) (hγ : γ ∈ₘ α)
    (hγκ : γ ∈ₘ κ) (hfresh : ¬ (opairM α ξ ∈ₘ domM p)) :
    IsLevyCond ω₁ κ (insertM (opairM (opairM α ξ) γ) p) := by
  refine ⟨fun u hu => (mem_insertM.mp hu).elim
      (fun h => h ▸ opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hα, hξ⟩, hγκ⟩) (hp.1 u),
    fun u v hu hv hfeq => ?_, ?_,
    fun u hu => (mem_insertM.mp hu).elim
      (fun h => by rw [h, fstM_opairM, fstM_opairM, sndM_opairM]; exact hγ) (hp.2.2.2 u)⟩
  · rcases mem_insertM.mp hu with rfl | hup <;> rcases mem_insertM.mp hv with rfl | hvp
    · rfl
    · exfalso
      rcases mem_prodM.mp (hp.1 v hvp) with ⟨x, _, y, _, rfl⟩
      rw [fstM_opairM, fstM_opairM] at hfeq
      exact hfresh (mem_domM.mpr ⟨y, hfeq ▸ hvp⟩)
    · exfalso
      rcases mem_prodM.mp (hp.1 u hup) with ⟨x, _, y, _, rfl⟩
      rw [fstM_opairM, fstM_opairM] at hfeq
      exact hfresh (mem_domM.mpr ⟨y, hfeq.symm ▸ hup⟩)
    · exact hp.2.1 u v hup hvp hfeq
  · have hdom_sub : domM (insertM (opairM (opairM α ξ) γ) p) ⊆ₘ (singM (opairM α ξ) ∪ₘ domM p) := by
      intro x hx
      rcases mem_domM.mp hx with ⟨y, hxy⟩
      rcases mem_insertM.mp hxy with heq | hmem
      · exact mem_unionM.mpr (Or.inl (mem_singM.mpr (opairM_inj heq).1))
      · exact mem_unionM.mpr (Or.inr (mem_domM.mpr ⟨y, hmem⟩))
    have hsing : CardLeM (singM (opairM α ξ)) (omegaM M) :=
      ⟨mkFuncM (singM (opairM α ξ)) (DefFn1.const (emptyM M)),
        isFuncM_mkFuncM _ fun _ _ => mem_omegaM_zero,
        fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩
    exact cardLeM_trans (cardLeM_of_subM hdom_sub)
      (cardLeM_union ⟨omegaM_isCardinal, subM_refl _⟩ hsing hp.2.2.1)

/-- In any generic extension by `levyCollPoset (omega1M M) κ` (for an ordinal `κ`),
every ordinal `α ∈ₘ κ` is collapsed to have cardinality `≤ ω₁`. -/
theorem levyCollPoset_collapses {κ : M} (hκ_ord : IsOrdinalM κ)
    {G : Set M} (hG : IsGenericFilter (levyCollPoset (omega1M M) κ) G)
    {α : M} (hα : α ∈ₘ κ) :
    CardLeM (embedG (levyCollPoset (omega1M M) κ) hG α)
      (embedG (levyCollPoset (omega1M M) κ) hG (omega1M M)) := by
  set ω₁ := omega1M M
  set ℙ := levyCollPoset ω₁ κ
  by_cases hα0 : α = emptyM M
  · subst hα0
    exact cardLeM_of_subM fun z hz => by
      rw [embedG_emptyM] at hz; exact (notMem_emptyM z hz).elim
  · have h0α : emptyM M ∈ₘ α := zero_mem_of_ne_empty (isOrdinalM_mem hκ_ord hα) hα0
    have h0κ : emptyM M ∈ₘ κ := hκ_ord.1 α hα _ h0α
    -- Inside `ForcingExt ℙ hG`, extract `U := sUnionM Gdot` and slice at coordinate `embedG α`.
    set G_ext : ForcingExt ℙ hG := mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩
    set U : ForcingExt ℙ hG := sUnionM G_ext
    have hmem_U : ∀ x : ForcingExt ℙ hG, x ∈ₘ U ↔ ∃ p : M, p ∈ G ∧ x ∈ₘ embedG ℙ hG p := fun x => by
      rw [mem_sUnionM]
      constructor
      · rintro ⟨a, ha, hxa⟩
        rcases (mem_Gdot_iff ℙ hG a).mp ha with ⟨p, hpG, rfl⟩
        exact ⟨p, hpG, hxa⟩
      · rintro ⟨p, hpG, hxp⟩
        exact ⟨embedG ℙ hG p, (mem_Gdot_iff ℙ hG _).mpr ⟨p, hpG, rfl⟩, hxp⟩
    have hf_def : Def1 (ForcingExt ℙ hG) (fun pair =>
        opairM (opairM (embedG ℙ hG α) (fstM pair)) (sndM pair) ∈ₘ U) := by
      have hff : DefFn1 (ForcingExt ℙ hG) (fun pair =>
          opairM (opairM (embedG ℙ hG α) (fstM pair)) (sndM pair)) := by
        have h1 : DefFn1 (ForcingExt ℙ hG) (fun pair => opairM (embedG ℙ hG α) (fstM pair)) :=
          DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_opairM (embedG ℙ hG α))
        have h4 : Definable (ForcingExt ℙ hG) (fun xs : Fin 4 → ForcingExt ℙ hG =>
            opairM (embedG ℙ hG α) (fstM (xs 0)) = xs 2 ∧ sndM (xs 0) = xs 3 ∧ opairM (xs 2) (xs 3) = xs 1) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![0, 2]) h1)).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![0, 3]) defFn1_sndM)).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![2, 3, 1]) defFn2_opairM)))
        have h3 : Def3 (ForcingExt ℙ hG) (fun pair z a =>
            ∃ b, opairM (embedG ℙ hG α) (fstM pair) = a ∧ sndM pair = b ∧ opairM a b = z) :=
          (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun pair z =>
          ⟨fun ⟨_, _, h1', h2', h3'⟩ => by rw [← h1', ← h2'] at h3'; exact h3',
           fun h => ⟨opairM (embedG ℙ hG α) (fstM pair), sndM pair, rfl, rfl, h⟩⟩
      exact Def1.comp_fn hff (Def1.mem_const U)
    set f := sepM (embedG ℙ hG ω₁ ×ₘ embedG ℙ hG α) hf_def
    have hf_mem : ∀ ξ' γ' : ForcingExt ℙ hG,
        opairM ξ' γ' ∈ₘ f ↔ ξ' ∈ₘ embedG ℙ hG ω₁ ∧ γ' ∈ₘ embedG ℙ hG α ∧
          opairM (opairM (embedG ℙ hG α) ξ') γ' ∈ₘ U := fun ξ' γ' => by
      simp only [f, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM, and_assoc]
    -- Show `f` is a function `embedG ω₁ → embedG α`.
    have hf_fn : IsFuncM f (embedG ℙ hG ω₁) (embedG ℙ hG α) := by
      refine ⟨sepM_sub hf_def, fun ξ' hξ' => ?_⟩
      rcases (mem_embedG_iff ℙ hG ξ' ω₁).mp hξ' with ⟨ξ, hξω₁, rfl⟩
      -- Density of `D := { p ∈ ℙ.P | opairM α ξ ∈ₘ domM p }`.
      have hD_def : Def1 M (fun p => opairM α ξ ∈ₘ domM p) :=
        Def1.comp_fn defFn1_domM (Def1.const_mem (opairM α ξ))
      set D := sepM ℙ.P hD_def
      have hD_dense : IsDenseM ℙ D := by
        refine ⟨sepM_sub hD_def, fun p hp => ?_⟩
        by_cases hin : opairM α ξ ∈ₘ domM p
        · exact ⟨p, (mem_sepM hD_def).mpr ⟨hp, hin⟩, ple_refl ℙ hp⟩
        · have hq := insertM_levyCond (mem_levyCollPoset.mp hp) hα hξω₁ h0α h0κ hin
          refine ⟨insertM (opairM (opairM α ξ) (emptyM M)) p,
            (mem_sepM hD_def).mpr ⟨mem_levyCollPoset.mpr hq,
              mem_domM.mpr ⟨emptyM M, mem_insertM.mpr (Or.inl rfl)⟩⟩,
            ple_levyCollPoset.mpr ⟨hq, mem_levyCollPoset.mp hp, fun u hu => mem_insertM.mpr (Or.inr hu)⟩⟩
      obtain ⟨p, hpG, hpD⟩ := hG.generic D hD_dense
      rcases mem_domM.mp ((mem_sepM hD_def).mp hpD).2 with ⟨γ, hγp⟩
      have hγα := (levyCond_coord (mem_levyCollPoset.mp (hG.sub_P p hpG)) hγp).2.2
      have hpair_f : opairM (embedG ℙ hG ξ) (embedG ℙ hG γ) ∈ₘ f := (hf_mem _ _).mpr
        ⟨(embedG_mem_iff ℙ hG).mpr hξω₁, (embedG_mem_iff ℙ hG).mpr hγα, (hmem_U _).mpr
          ⟨p, hpG, by rw [← embedG_opairM, ← embedG_opairM]; exact (embedG_mem_iff ℙ hG).mpr hγp⟩⟩
      refine ⟨embedG ℙ hG γ, (embedG_mem_iff ℙ hG).mpr hγα, hpair_f, fun γ₂' hγ₂' => ?_⟩
      obtain ⟨_, hγ₂'α, hγ₂'U⟩ := (hf_mem _ _).mp hγ₂'
      rcases (mem_embedG_iff ℙ hG γ₂' α).mp hγ₂'α with ⟨γ₂, _, rfl⟩
      rcases (hmem_U _).mp hγ₂'U with ⟨p₂, hp₂G, hp₂m⟩
      rw [← embedG_opairM, ← embedG_opairM, embedG_mem_iff] at hp₂m
      obtain ⟨r, hrG, hrp, hrp₂⟩ := hG.compat hpG hp₂G
      have hr_cond := mem_levyCollPoset.mp (hG.sub_P r hrG)
      have h1r := (ple_levyCollPoset.mp hrp).2.2 _ hγp
      have h2r := (ple_levyCollPoset.mp hrp₂).2.2 _ hp₂m
      rw [levyCond_singleValued hr_cond h2r h1r]
    -- Show `f` is surjective onto `embedG α`.
    refine cardLeM_of_surj hf_fn fun γ' hγ' => ?_
    rcases (mem_embedG_iff ℙ hG γ' α).mp hγ' with ⟨γ, hγα, rfl⟩
    have hγκ : γ ∈ₘ κ := hκ_ord.1 α hα γ hγα
    -- Density of `E := { p ∈ ℙ.P | ∃ ξ ∈ₘ ω₁, opairM (opairM α ξ) γ ∈ₘ p }`.
    have hE_def : Def1 M (fun p => ∃ ξ : M, ξ ∈ₘ ω₁ ∧ opairM (opairM α ξ) γ ∈ₘ p) := by
      have hfn : DefFn1 M (fun ξ => opairM (opairM α ξ) γ) :=
        DefFn1.comp (DefFn2.fix_left defFn2_opairM α) (DefFn2.fix_right defFn2_opairM γ)
      have hmem : Def2 M (fun p ξ => opairM (opairM α ξ) γ ∈ₘ p) :=
        (Def2.ex_of_def3 ((Def3.of_def2_12 hfn).and (Def3.of_def2_02 Def2.mem.swap))).iff_of_equiv
          fun p ξ => ⟨fun ⟨_, h1, h2⟩ => by dsimp only at h1; rw [h1]; exact h2,
            fun h => ⟨opairM (opairM α ξ) γ, rfl, h⟩⟩
      exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const ω₁)).and hmem)
    set E := sepM ℙ.P hE_def
    have hE_dense : IsDenseM ℙ E := by
      refine ⟨sepM_sub hE_def, fun p hp => ?_⟩
      have hp_cond := mem_levyCollPoset.mp hp
      have hex_ξ : ∃ ξ : M, ξ ∈ₘ ω₁ ∧ ¬ (opairM α ξ ∈ₘ domM p) := by
        by_contra hnone; push Not at hnone
        have hle_ω₁ : CardLeM ω₁ (domM p) := by
          have hinj_def : DefFn1 M (fun ξ => opairM α ξ) := DefFn2.fix_left defFn2_opairM α
          refine ⟨mkFuncM ω₁ hinj_def, isFuncM_mkFuncM hinj_def hnone, fun ξ₁ hξ₁ ξ₂ hξ₂ heq => ?_⟩
          rw [appM_mkFuncM hinj_def hnone hξ₁, appM_mkFuncM hinj_def hnone hξ₂] at heq
          exact (opairM_inj heq).2
        have hω₁_le_ω : CardLeM ω₁ (omegaM M) := cardLeM_trans hle_ω₁ hp_cond.2.2.1
        exact not_cardLeM_of_ord_lt omega1M_isInfCardinal.1 omegaM_mem_omega1M hω₁_le_ω
      obtain ⟨ξ, hξω₁, hfresh⟩ := hex_ξ
      have hq := insertM_levyCond hp_cond hα hξω₁ hγα hγκ hfresh
      refine ⟨insertM (opairM (opairM α ξ) γ) p,
        (mem_sepM hE_def).mpr ⟨mem_levyCollPoset.mpr hq, ξ, hξω₁, mem_insertM.mpr (Or.inl rfl)⟩,
        ple_levyCollPoset.mpr ⟨hq, hp_cond, fun u hu => mem_insertM.mpr (Or.inr hu)⟩⟩
    obtain ⟨p, hpG, hpE⟩ := hG.generic E hE_dense
    obtain ⟨ξ, hξω₁, hγp⟩ := ((mem_sepM hE_def).mp hpE).2
    have hpair_f : opairM (embedG ℙ hG ξ) (embedG ℙ hG γ) ∈ₘ f := (hf_mem _ _).mpr
      ⟨(embedG_mem_iff ℙ hG).mpr hξω₁, (embedG_mem_iff ℙ hG).mpr hγα, (hmem_U _).mpr
        ⟨p, hpG, by rw [← embedG_opairM, ← embedG_opairM]; exact (embedG_mem_iff ℙ hG).mpr hγp⟩⟩
    exact ⟨embedG ℙ hG ξ, (embedG_mem_iff ℙ hG).mpr hξω₁, appM_eq_of_mem hf_fn hpair_f⟩

end Levy
end Erdos598
