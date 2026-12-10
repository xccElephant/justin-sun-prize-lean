/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos598.Model.Bridge

/-!
# Internal Set-Theoretic Formulation of Erdős Problem #598 (`E598M`)

Inside any model `M ⊨ ZFC`, defines:
- `countSubM m`: the set `[m]^{≤ω}` of all countable subsets of `m`;
- `kappa598M M`: the successor cardinal `(2^{ℵ₀})⁺` inside `M`;
- `E598OnM m` and `E598M M`: the internal Erdős #598 coloring property;
- `models_E598_iff`: `(M ⊨ E598_sentence) ↔ E598M M`;
- Bijection invariance (`E598OnM_of_cardEqM`) and vacuity below `κ` (`E598OnM_of_cardLtM`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos598
namespace Model

open L_ZFC

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-- The set `[m]^{≤ω}` of all countable subsets of `m` inside `M`. -/
noncomputable def countSubM (m : M) : M :=
  sepM (powersetM m) (Def1.of_def2_right (omegaM M) def2_cardLeM)

lemma mem_countSubM {m s : M} :
    s ∈ₘ countSubM m ↔ s ⊆ₘ m ∧ CardLeM s (omegaM M) := by
  simp only [countSubM, mem_sepM, mem_powersetM]

lemma defFn1_countSubM : DefFn1 M (countSubM (M := M)) := by
  have hmem : Def2 M (fun m s => s ⊆ₘ m ∧ CardLeM s (omegaM M)) :=
    (Def2.swap def2_subM).and (Def2.of_def1_right (Def1.of_def2_right (omegaM M) def2_cardLeM))
  have hspec : Def2 M (fun m C => ∀ s : M, s ∈ₘ C ↔ (s ⊆ₘ m ∧ CardLeM s (omegaM M))) :=
    Def2.all_of_def3 ((Def3.of_def2_12 (Def2.swap Def2.mem)).iff (Def3.of_def2_02 hmem))
  exact hspec.iff_of_equiv fun m C =>
    ⟨fun h => extM fun s => mem_countSubM.trans (h s).symm,
     fun h => by rw [← h]; exact fun s => mem_countSubM⟩

/-- The successor cardinal `κ = (2^{ℵ₀})⁺` inside `M`. -/
noncomputable def kappa598M (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  succCardM (cardM (powersetM (omegaM M)))

lemma kappa598M_isInfCardinal : IsInfCardinalM (kappa598M M) := by
  have hc_card : IsCardinalM (cardM (powersetM (omegaM M))) := cardM_isCardinal _
  have hspec := succCardM_spec hc_card
  have hω_le_P : CardLeM (omegaM M) (powersetM (omegaM M)) := by
    let s := mkFuncM (omegaM M) defFn1_singM
    have hs_fn : IsFuncM s (omegaM M) (powersetM (omegaM M)) :=
      isFuncM_mkFuncM defFn1_singM fun n hn => mem_powersetM.mpr fun z hz =>
        (mem_singM.mp hz) ▸ hn
    refine ⟨s, hs_fn, fun x hx y hy heq => ?_⟩
    rw [appM_mkFuncM defFn1_singM (fun n hn => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hn) hx,
        appM_mkFuncM defFn1_singM (fun n hn => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hn) hy] at heq
    exact mem_singM.mp (heq ▸ mem_singM.mpr rfl)
  have hω_le_c : omegaM M ⊆ₘ cardM (powersetM (omegaM M)) := by
    have h1 := cardM_le_iff.mpr hω_le_P
    rwa [cardM_eq_self omegaM_isCardinal] at h1
  exact ⟨hspec.1, subM_trans hω_le_c (hspec.1.1.1 _ hspec.2.2.1)⟩

/-- Erdős #598 coloring property for a single set `m` inside `M`. -/
def E598OnM (m : M) : Prop :=
  ∃ c : M, IsFuncM c (countSubM m) (kappa598M M) ∧
    ∀ X : M, X ⊆ₘ m → CardEqM X (kappa598M M) →
      ∀ γ : M, γ ∈ₘ kappa598M M → ∃ s : M, s ∈ₘ countSubM m ∧ s ⊆ₘ X ∧ (c ⬝ₘ s) = γ

/-- Internal Erdős Problem #598 inside `M`: `E598OnM m` holds for every infinite set `m`. -/
def E598M (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : Prop :=
  ∀ m : M, ¬ IsFiniteM m → E598OnM m

/-- Exact realization equivalence `(M ⊨ E598_sentence) ↔ E598M M` in ANY model `M ⊨ ZFC`! -/
theorem models_E598_iff : (M ⊨ E598_sentence) ↔ E598M M := by
  simp only [E598_sentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_isOmegaF_iff, realize_isPowerF,
    realize_isCardinalF_iff, realize_cardEqF_iff, realize_isSuccCardF_iff,
    realize_isInfiniteF_iff, realize_isCountSubF, realize_cardLeF_iff,
    realize_isFuncF_iff, realize_subF, realize_ballF, realize_bexF,
    realize_memOpairF_iff, z0, z1, z2, z3, z4, z5, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h m hm_inf
    have hP_eq : ∀ z : M, z ∈ₘ powersetM (omegaM M) ↔ z ⊆ₘ omegaM M := fun _ => mem_powersetM
    have hc_card : IsCardinalM (cardM (powersetM (omegaM M))) := cardM_isCardinal _
    have hc_eq : CardEqM (cardM (powersetM (omegaM M))) (powersetM (omegaM M)) :=
      cardM_cardEq (powersetM (omegaM M))
    have hκ_succ : IsSuccCardM (kappa598M M) (cardM (powersetM (omegaM M))) :=
      succCardM_spec hc_card
    have hC_eq : ∀ s : M, s ∈ₘ countSubM m ↔ s ⊆ₘ m ∧ CardLeM s (omegaM M) := fun _ => mem_countSubM
    obtain ⟨c, hc_fn, hc_hit⟩ := h (omegaM M) rfl (powersetM (omegaM M)) hP_eq
      (cardM (powersetM (omegaM M))) ⟨hc_card, hc_eq⟩ (kappa598M M) hκ_succ m hm_inf
      (countSubM m) hC_eq
    refine ⟨c, hc_fn, fun X hXm hXκ γ hγ => ?_⟩
    obtain ⟨s, hsC, hsX, hpair⟩ := hc_hit X ⟨hXm, hXκ⟩ γ hγ
    exact ⟨s, hsC, hsX, appM_eq_of_mem hc_fn hpair⟩
  · intro hE w hw P hP μ ⟨hμ_card, hμ_eq⟩ κ hκ_succ m hm_inf C hC
    subst hw
    have hPeq : P = powersetM (omegaM M) := extM fun z => (hP z).trans mem_powersetM.symm
    subst hPeq
    have hμeq : μ = cardM (powersetM (omegaM M)) := by
      have h1 := cardM_eq_iff.mpr hμ_eq
      rwa [cardM_eq_self hμ_card] at h1
    subst hμeq
    have hκeq : κ = kappa598M M :=
      succCardM_unique hκ_succ (succCardM_spec (cardM_isCardinal _))
    subst hκeq
    have hCeq : C = countSubM m := extM fun s => (hC s).trans mem_countSubM.symm
    subst hCeq
    obtain ⟨c, hc_fn, hc_hit⟩ := hE m hm_inf
    refine ⟨c, hc_fn, fun X ⟨hXm, hXκ⟩ γ hγ => ?_⟩
    obtain ⟨s, hsC, hsX, hcs⟩ := hc_hit X hXm hXκ γ hγ
    exact ⟨s, hsC, hsX, hcs ▸ opairM_appM_mem hc_fn hsC⟩

/-- `E598OnM` is invariant under internal bijections (`CardEqM`). -/
lemma E598OnM_of_cardEqM {m₁ m₂ : M} (heq : CardEqM m₁ m₂) (h : E598OnM m₁) : E598OnM m₂ := by
  obtain ⟨e, he_bij⟩ := heq
  obtain ⟨c, hc_fn, hc_hit⟩ := h
  let einv : M := invFuncM e m₂
  have heinv_bij : IsBijM einv m₂ m₁ := isBijM_invFuncM he_bij
  have himg_def : DefFn1 M (fun s => funcImgM einv s) := DefFn2.fix_left defFn2_funcImgM einv
  have himg_mem : ∀ s : M, s ∈ₘ countSubM m₂ → funcImgM einv s ∈ₘ countSubM m₁ := by
    intro s hs
    rcases mem_countSubM.mp hs with ⟨hsm₂, hscnt⟩
    refine mem_countSubM.mpr ⟨fun y hy => ?_, ?_⟩
    · rcases mem_funcImgM.mp hy with ⟨x, _, hxy⟩
      exact hxy ▸ appM_mem heinv_bij.1.1 (hsm₂ x ‹_›)
    · have hle : CardLeM (funcImgM einv s) s := by
        let r := mkFuncM s (DefFn2.fix_left defFn2_appM einv)
        have hr_fn : IsFuncM r s (funcImgM einv s) :=
          isFuncM_mkFuncM (DefFn2.fix_left defFn2_appM einv) fun x hx =>
            mem_funcImgM.mpr ⟨x, hx, rfl⟩
        exact cardLeM_of_surj hr_fn fun y hy => by
          rcases mem_funcImgM.mp hy with ⟨x, hx, rfl⟩
          exact ⟨x, hx, appM_mkFuncM (DefFn2.fix_left defFn2_appM einv)
            (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hx⟩
      exact cardLeM_trans hle hscnt
  let c' : M := mkFuncM (countSubM m₂) (DefFn1.comp himg_def (DefFn2.fix_left defFn2_appM c))
  have hc'_fn : IsFuncM c' (countSubM m₂) (kappa598M M) :=
    isFuncM_mkFuncM _ fun s hs => appM_mem hc_fn (himg_mem s hs)
  refine ⟨c', hc'_fn, fun X hXm₂ hXκ γ hγ => ?_⟩
  let X₁ : M := funcImgM einv X
  have hX₁_sub : X₁ ⊆ₘ m₁ := fun y hy => by
    rcases mem_funcImgM.mp hy with ⟨x, hxX, rfl⟩
    exact appM_mem heinv_bij.1.1 (hXm₂ x hxX)
  have hX₁_eq : CardEqM X₁ (kappa598M M) := by
    let r := mkFuncM X (DefFn2.fix_left defFn2_appM einv)
    have hr_fn : IsFuncM r X X₁ :=
      isFuncM_mkFuncM _ fun x hx => mem_funcImgM.mpr ⟨x, hx, rfl⟩
    have hr_bij : IsBijM r X X₁ :=
      ⟨⟨hr_fn, fun x₁ hx₁ x₂ hx₂ heq => by
          rw [appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hx₁,
              appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hx₂] at heq
          exact heinv_bij.1.2 x₁ (hXm₂ x₁ hx₁) x₂ (hXm₂ x₂ hx₂) heq⟩,
       fun y hy => by
          rcases mem_funcImgM.mp hy with ⟨x, hx, rfl⟩
          exact ⟨x, hx, appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hx⟩⟩
    exact cardEqM_trans (cardEqM_symm ⟨r, hr_bij⟩) hXκ
  obtain ⟨s₁, hs₁C, hs₁X₁, hcs₁⟩ := hc_hit X₁ hX₁_sub hX₁_eq γ hγ
  rcases mem_countSubM.mp hs₁C with ⟨hs₁m₁, hs₁cnt⟩
  let s₂ : M := funcImgM e s₁
  have hs₂_sub_X : s₂ ⊆ₘ X := fun z hz => by
    rcases mem_funcImgM.mp hz with ⟨y, hy, rfl⟩
    rcases mem_funcImgM.mp (hs₁X₁ y hy) with ⟨x, hxX, rfl⟩
    rwa [appM_invFuncM_right he_bij (hXm₂ x hxX)]
  have hs₂_cnt : CardLeM s₂ (omegaM M) := by
    let r := mkFuncM s₁ (DefFn2.fix_left defFn2_appM e)
    have hr_fn : IsFuncM r s₁ s₂ :=
      isFuncM_mkFuncM _ fun y hy => mem_funcImgM.mpr ⟨y, hy, rfl⟩
    have hle : CardLeM s₂ s₁ := cardLeM_of_surj hr_fn fun z hz => by
      rcases mem_funcImgM.mp hz with ⟨y, hy, rfl⟩
      exact ⟨y, hy, appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hy⟩
    exact cardLeM_trans hle hs₁cnt
  have hs₂C : s₂ ∈ₘ countSubM m₂ := mem_countSubM.mpr ⟨subM_trans hs₂_sub_X hXm₂, hs₂_cnt⟩
  have hback : funcImgM einv s₂ = s₁ := extM fun y => by
    rw [mem_funcImgM]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases mem_funcImgM.mp hz with ⟨y', hy', rfl⟩
      rwa [appM_invFuncM_left he_bij (hs₁m₁ y' hy')]
    · intro hy
      exact ⟨e ⬝ₘ y, mem_funcImgM.mpr ⟨y, hy, rfl⟩, appM_invFuncM_left he_bij (hs₁m₁ y hy)⟩
  refine ⟨s₂, hs₂C, hs₂_sub_X, ?_⟩
  rw [appM_mkFuncM _ (fun s hs => appM_mem hc_fn (himg_mem s hs)) hs₂C, hback, hcs₁]

/-- `E598OnM m` holds vacuously whenever `|m| < κ`. -/
lemma E598OnM_of_cardLtM {m : M} (hlt : CardLtM m (kappa598M M)) : E598OnM m := by
  let c : M := mkFuncM (countSubM m) (DefFn1.const (emptyM M))
  have h0_mem : emptyM M ∈ₘ kappa598M M :=
    kappa598M_isInfCardinal.2 (emptyM M) mem_omegaM_zero
  have hc_fn : IsFuncM c (countSubM m) (kappa598M M) :=
    isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0_mem
  refine ⟨c, hc_fn, fun X hXm hXκ => ?_⟩
  exfalso
  have hle : CardLeM (kappa598M M) m :=
    cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hXκ)) (cardLeM_of_subM hXm)
  have h1 : cardM m ∈ₘ cardM (kappa598M M) := cardM_lt_iff.mpr hlt
  have h2 : cardM (kappa598M M) ⊆ₘ cardM m := cardM_le_iff.mpr hle
  exact mem_irreflM _ (h2 _ h1)

/-- The set `[λ]^{ℵ₀-bd}` of all countable bounded subsets of an ordinal `λ` inside `M`. -/
noncomputable def bdCountSubM (lam : M) : M :=
  sepM (countSubM lam) (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const lam)).and def2_subM))

lemma mem_bdCountSubM {lam s : M} :
    s ∈ₘ bdCountSubM lam ↔ s ∈ₘ countSubM lam ∧ ∃ γ : M, γ ∈ₘ lam ∧ s ⊆ₘ γ := by
  simp only [bdCountSubM, mem_sepM]

end Model
end Erdos598
