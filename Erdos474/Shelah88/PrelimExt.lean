/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Claim26
public import Erdos474.Shelah88.Fact25Main

/-!
# `[Sh88]` Step-1 Generic Extension `M₁ = M[H]` by `prelimPoset κ` (`PrelimExt`)

For a countable model `M ⊨ ZFC` with strongly inaccessible `κ` and a generic filter `H` for
`ℝ := prelimPoset hκ_inacc`:

1. Proves `κ`-closure absoluteness lemmas under `embedG ℝ hH`:
   `embedG_powersetM_of_cardLt`, `embedG_succCardM_omegaM`, `embedG_finPartFunsM`,
   `embedG_isCleanShelahIterM`.
2. Constructs the length-`κ₁` generic Shelah iteration `Q_κ : M₁` via `iter_union_chain` on
   `H_M₁ := mkExt ℝ hH ⟨Gdot ℝ, isPName_Gdot ℝ⟩`, proving `IsCleanShelahIterM κ₁ Q_κ` and
   `IsKappaCCM (mkIterPoset hQ_κ.1 ...) (succCardM (omegaM M₁))` via `shelahIter_ccc`.
3. Proves `IsRegularCardM κ₁`, `succCardM (omegaM M₁) ∈ₘ κ₁`, and that the Cohen stages
   `C_cohen := {β ∈ κ₁ : (iterEseq Q_κ ⬝ₘ β) = emptyM M₁}` satisfy `CardEqM C_cohen κ₁`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. General & `κ`-Closure Absoluteness Under `embedG` -/

section Absoluteness

variable {κ : M} (hκ_inacc : IsStronglyInaccessibleM κ)
variable {H : Set M} (hH : IsGenericFilter (prelimPoset hκ_inacc) H)

local notation "ℝ" => prelimPoset hκ_inacc
local notation "M₁" => ForcingExt (prelimPoset hκ_inacc) hH
local notation "j" => embedG (prelimPoset hκ_inacc) hH

local instance : M₁ ⊨ ZFC := forcingExt_models_ZFC ℝ hH

lemma embedG_natToM (n : ℕ) : j (natToM M n) = natToM M₁ n := by
  induction n with
  | zero => exact embedG_emptyM ℝ hH
  | succ k ih => exact (embedG_succOrdM ℝ hH (natToM M k)).trans (congrArg succOrdM ih)

lemma embedG_interM (a b : M) : j (a ∩ₘ b) = (j a ∩ₘ j b) :=
  extM fun z => by
    rw [mem_interM, mem_embedG_iff ℝ hH, mem_embedG_iff ℝ hH, mem_embedG_iff ℝ hH]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, (mem_interM.mp hx).1, rfl⟩, ⟨x, (mem_interM.mp hx).2, rfl⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, heq⟩⟩
      exact ⟨x, mem_interM.mpr ⟨hx, (embedG_inj ℝ hH).mp heq ▸ hy⟩, rfl⟩

lemma embedG_opairM_mem_iff {r : M} {a b : M₁} :
    opairM a b ∈ₘ j r ↔ ∃ a₀ b₀ : M, opairM a₀ b₀ ∈ₘ r ∧ a = j a₀ ∧ b = j b₀ := by
  constructor
  · intro h
    rcases (mem_embedG_iff ℝ hH _ r).mp h with ⟨q, hqr, hqeq⟩
    have hsa : singM a ∈ₘ j q := hqeq ▸ mem_pairM.mpr (Or.inl rfl)
    rcases (mem_embedG_iff ℝ hH _ q).mp hsa with ⟨s₁, _, hs₁⟩
    have ha : a ∈ₘ j s₁ := hs₁ ▸ mem_singM.mpr rfl
    rcases (mem_embedG_iff ℝ hH _ s₁).mp ha with ⟨a₀, _, rfl⟩
    have hpb : pairM (j a₀) b ∈ₘ j q := hqeq ▸ mem_pairM.mpr (Or.inr rfl)
    rcases (mem_embedG_iff ℝ hH _ q).mp hpb with ⟨s₂, _, hs₂⟩
    have hb : b ∈ₘ j s₂ := hs₂ ▸ mem_pairM.mpr (Or.inr rfl)
    rcases (mem_embedG_iff ℝ hH _ s₂).mp hb with ⟨b₀, _, rfl⟩
    have hq_op : q = opairM a₀ b₀ := (embedG_inj ℝ hH).mp (hqeq.symm.trans (embedG_opairM ℝ hH a₀ b₀).symm)
    exact ⟨a₀, b₀, hq_op ▸ hqr, rfl, rfl⟩
  · rintro ⟨a₀, b₀, hmem, rfl, rfl⟩
    rw [← embedG_opairM ℝ hH]
    exact (embedG_mem_iff ℝ hH).mpr hmem

lemma embedG_domM (r : M) : j (domM r) = domM (j r) :=
  extM fun a => by
    rw [mem_domM, mem_embedG_iff ℝ hH]
    constructor
    · rintro ⟨a₀, ha₀, rfl⟩
      rcases mem_domM.mp ha₀ with ⟨b₀, hb₀⟩
      exact ⟨j b₀, (embedG_opairM ℝ hH a₀ b₀) ▸ (embedG_mem_iff ℝ hH).mpr hb₀⟩
    · rintro ⟨b, hab⟩
      rcases (embedG_opairM_mem_iff hκ_inacc hH).mp hab with ⟨a₀, b₀, hmem, rfl, _⟩
      exact ⟨a₀, mem_domM.mpr ⟨b₀, hmem⟩, rfl⟩

lemma embedG_appM_any (f a : M) : j (f ⬝ₘ a) = (j f ⬝ₘ j a) := by
  classical
  dsimp only [appM]
  split_ifs with h1 h2 h2
  · have hspec1 := Classical.choose_spec h1
    have hspec2 := Classical.choose_spec h2
    have hmem : opairM (j a) (j (Classical.choose h1)) ∈ₘ j f :=
      (embedG_opairM ℝ hH _ _) ▸ (embedG_mem_iff ℝ hH).mpr hspec1.1
    exact hspec2.2 _ hmem
  · exfalso
    obtain ⟨b, hab, huniq⟩ := h1
    apply h2
    refine ⟨j b, (embedG_opairM ℝ hH _ _) ▸ (embedG_mem_iff ℝ hH).mpr hab, fun b' hb' => ?_⟩
    rcases (embedG_opairM_mem_iff hκ_inacc hH).mp hb' with ⟨a₀, b₀, hmem, haeq, rfl⟩
    rw [← (embedG_inj ℝ hH).mp haeq] at hmem
    exact congrArg j (huniq b₀ hmem)
  · exfalso
    obtain ⟨b', hab', huniq'⟩ := h2
    rcases (embedG_opairM_mem_iff hκ_inacc hH).mp hab' with ⟨a₀, b₀, hmem, haeq, rfl⟩
    rw [← (embedG_inj ℝ hH).mp haeq] at hmem
    apply h1
    exact ⟨b₀, hmem, fun b₁ hb₁ => (embedG_inj ℝ hH).mp (huniq' (j b₁) ((embedG_opairM ℝ hH _ _) ▸ (embedG_mem_iff ℝ hH).mpr hb₁))⟩
  · exact embedG_emptyM ℝ hH

lemma embedG_pleIter {q p : M} : pleIter (j q) (j p) ↔ pleIter q p := by
  dsimp only [pleIter]
  rw [← embedG_domM hκ_inacc hH, ← embedG_domM hκ_inacc hH, embedG_subM ℝ hH]
  refine and_congr Iff.rfl ⟨fun h β hβ => ?_, fun h β hβ => ?_⟩
  · have h1 := h (j β) ((embedG_mem_iff ℝ hH).mpr hβ)
    rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, embedG_subM ℝ hH] at h1
    exact h1
  · rcases (mem_embedG_iff ℝ hH _ _).mp hβ with ⟨β₀, hβ₀, rfl⟩
    rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, embedG_subM ℝ hH]
    exact h β₀ hβ₀

lemma embedG_restrictSet {p X : M} (hp : ∀ r : M, r ∈ₘ p → ∃ a b : M, r = opairM a b) :
    j (restrictSet p X) = restrictSet (j p) (j X) :=
  extM fun z => by
    rw [mem_restrictSet, mem_embedG_iff ℝ hH]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases mem_restrictSet.mp hr with ⟨hrp, hfst⟩
      rcases hp r hrp with ⟨a, b, rfl⟩
      rw [fstM_opairM] at hfst
      rw [embedG_opairM ℝ hH]
      exact ⟨(embedG_opairM ℝ hH a b) ▸ (embedG_mem_iff ℝ hH).mpr hrp,
        by rw [fstM_opairM]; exact (embedG_mem_iff ℝ hH).mpr hfst⟩
    · rintro ⟨hzp, hfst⟩
      rcases (mem_embedG_iff ℝ hH z p).mp hzp with ⟨r, hrp, rfl⟩
      rcases hp r hrp with ⟨a, b, rfl⟩
      rw [embedG_opairM ℝ hH, fstM_opairM] at hfst
      exact ⟨opairM a b, mem_restrictSet.mpr ⟨hrp, by rw [fstM_opairM]; exact (embedG_mem_iff ℝ hH).mp hfst⟩, rfl⟩

lemma embedG_pushCond {f p : M} (hp : ∀ r : M, r ∈ₘ p → ∃ a b : M, r = opairM a b) :
    j (pushCond f p) = pushCond (j f) (j p) :=
  extM fun z => by
    rw [mem_pushCond, mem_embedG_iff ℝ hH]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases mem_pushCond.mp hr with ⟨q, hqp, rfl⟩
      rcases hp q hqp with ⟨a, b, rfl⟩
      rw [fstM_opairM, sndM_opairM]
      refine ⟨j (opairM a b), (embedG_mem_iff ℝ hH).mpr hqp, ?_⟩
      rw [embedG_opairM ℝ hH, fstM_opairM, sndM_opairM, embedG_opairM ℝ hH, embedG_appM_any hκ_inacc hH]
    · rintro ⟨q', hq', rfl⟩
      rcases (mem_embedG_iff ℝ hH q' p).mp hq' with ⟨q, hqp, rfl⟩
      rcases hp q hqp with ⟨a, b, rfl⟩
      rw [embedG_opairM ℝ hH, fstM_opairM, sndM_opairM, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH]
      exact ⟨opairM (f ⬝ₘ a) b, mem_pushCond.mpr ⟨opairM a b, hqp, by rw [fstM_opairM, sndM_opairM]⟩, rfl⟩

lemma embedG_isLimitOrdM {β : M} : IsLimitOrdM (j β) ↔ IsLimitOrdM β := by
  dsimp only [IsLimitOrdM]
  rw [embedG_isOrdinalM ℝ hH]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · rintro ⟨a, ha⟩; rcases (mem_embedG_iff ℝ hH a β).mp ha with ⟨a₀, ha₀, _⟩; exact ⟨a₀, ha₀⟩
    · rintro ⟨a₀, ha₀⟩; exact ⟨j a₀, (embedG_mem_iff ℝ hH).mpr ha₀⟩
  · constructor
    · intro h α hα
      obtain ⟨γ', hγ', hlt⟩ := h (j α) ((embedG_mem_iff ℝ hH).mpr hα)
      rcases (mem_embedG_iff ℝ hH γ' β).mp hγ' with ⟨γ, hγ, rfl⟩
      exact ⟨γ, hγ, (embedG_mem_iff ℝ hH).mp hlt⟩
    · intro h α' hα'
      rcases (mem_embedG_iff ℝ hH α' β).mp hα' with ⟨α, hα, rfl⟩
      obtain ⟨γ, hγ, hlt⟩ := h α hα
      exact ⟨j γ, (embedG_mem_iff ℝ hH).mpr hγ, (embedG_mem_iff ℝ hH).mpr hlt⟩

/-- `κ`-closure: `embedG` preserves `powersetM X` for every `X` with `CardLtM X κ`! -/
theorem embedG_powersetM_of_cardLt [Countable M] {X : M} (hX : CardLtM X κ) :
    j (powersetM X) = powersetM (j X) := by
  have hcl := prelimPoset_kappaClosed hκ_inacc
  have hcX_lt : cardM X ∈ₘ κ := by
    have h1 := cardM_lt_iff.mpr hX; rwa [cardM_eq_self hκ_inacc.1.1.1] at h1
  obtain ⟨e, he_bij⟩ := cardM_cardEq X
  apply extM; intro Y
  rw [mem_embedG_iff ℝ hH, mem_powersetM]
  constructor
  · rintro ⟨A, hA, rfl⟩; exact (embedG_subM ℝ hH).mpr (mem_powersetM.mp hA)
  · intro hYX
    have hej : IsBijM (j e) (j (cardM X)) (j X) := (embedG_isBijM ℝ hH).mpr he_bij
    -- Pull `Y ⊆ j X` back along `j e` to `Z ⊆ j (cardM X)`!
    let Z := sepM (j (cardM X)) (Def1.comp_fn (DefFn2.fix_left defFn2_appM (j e)) (Def1.mem_const Y))
    have hZ_sub : Z ⊆ₘ j (cardM X) := sepM_sub _
    obtain ⟨A₀, hA₀_sub, hZ_eq⟩ := kappaClosed_no_new_bounded_subset ℝ hH hcl (cardM_isCardinal X).1 hcX_lt hZ_sub
    let B := funcImgM e A₀
    have hB_sub : B ⊆ₘ X := fun x hx => by
      rcases mem_funcImgM.mp hx with ⟨a, ha, rfl⟩
      exact appM_mem he_bij.1.1 (hA₀_sub a ha)
    refine ⟨B, mem_powersetM.mpr hB_sub, extM fun x => ?_⟩
    rw [mem_embedG_iff ℝ hH]
    constructor
    · intro hxY
      obtain ⟨a', ha', ha'x⟩ := hej.2 x (hYX x hxY)
      have ha'Z : a' ∈ₘ Z := (mem_sepM _).mpr ⟨ha', ha'x.symm ▸ hxY⟩
      rw [hZ_eq, mem_embedG_iff ℝ hH] at ha'Z
      rcases ha'Z with ⟨a, haA₀, rfl⟩
      refine ⟨e ⬝ₘ a, mem_funcImgM.mpr ⟨a, haA₀, rfl⟩, ?_⟩
      rw [embedG_appM_any hκ_inacc hH]; exact ha'x.symm
    · rintro ⟨x₀, hx₀B, rfl⟩
      rcases mem_funcImgM.mp hx₀B with ⟨a, haA₀, rfl⟩
      have haZ : j a ∈ₘ Z := hZ_eq.symm ▸ (embedG_mem_iff ℝ hH).mpr haA₀
      have h1 := ((mem_sepM _).mp haZ).2
      rwa [← embedG_appM_any hκ_inacc hH] at h1

lemma embedG_succCardM_omegaM [Countable M] :
    j (succCardM (omegaM M)) = succCardM (omegaM M₁) := by
  have hcl := prelimPoset_kappaClosed hκ_inacc
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_lt_κ : ω₁ ∈ₘ κ := by
    rcases ord_trichotomy hω₁_spec.1.1 hκ_inacc.1.1.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpow_lt : CardLtM (powersetM ω) κ := hκ_inacc.2.2 ω hκ_inacc.2.1
      have hω_in_cP : ω ∈ₘ cardM (powersetM ω) := by
        have := cardM_lt_iff.mpr (cardLtM_powerset ω); rwa [cardM_eq_self hω_inf.1] at this
      have hcP_lt_κ : cardM (powersetM ω) ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hpow_lt
      rw [← heq] at hcP_lt_κ
      exact mem_irreflM ω (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) ω hω_in_cP)
    · exfalso; exact mem_irreflM ω (hω₁_spec.2.2.2 κ hgt hκ_inacc.1.1.1 ω hκ_inacc.2.1)
  have hω₁_card_M₁ : IsCardinalM (j ω₁) :=
    kappaClosed_preserves_cardinals_le ℝ hH hcl hω₁_spec.1 (hκ_inacc.1.1.1.1.1 ω₁ hω₁_lt_κ)
  have hω₁_M₁_spec := succCardM_spec (omegaM_isCardinal (M := M₁))
  have hω_lt_jω₁ : omegaM M₁ ∈ₘ j ω₁ := by
    rw [← embedG_omegaM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr hω₁_spec.2.2.1
  have h_le1 : succCardM (omegaM M₁) ⊆ₘ j ω₁ := by
    rcases ord_trichotomy hω₁_M₁_spec.1.1 hω₁_card_M₁.1 with hlt | heq | hgt
    · exact hω₁_card_M₁.1.1 _ hlt
    · rw [heq]; exact subM_refl _
    · exfalso; exact mem_irreflM _ (hω₁_M₁_spec.2.2.2 (j ω₁) hgt hω₁_card_M₁ _ hω_lt_jω₁)
  have h_le2 : j ω₁ ⊆ₘ succCardM (omegaM M₁) := by
    rcases ord_trichotomy hω₁_card_M₁.1 hω₁_M₁_spec.1.1 with hlt | heq | hgt
    · exact hω₁_M₁_spec.1.1.1 _ hlt
    · rw [heq]; exact subM_refl _
    · exfalso
      rcases (mem_embedG_iff ℝ hH _ ω₁).mp hgt with ⟨α, hαω₁, hαeq⟩
      have hα_card : IsCardinalM α := embedG_isCardinalM_down ℝ hH (hαeq ▸ hω₁_M₁_spec.1)
      have hα_le_ω : α ⊆ₘ ω := hω₁_spec.2.2.2 α hαω₁ hα_card
      have h1 : succCardM (omegaM M₁) ⊆ₘ omegaM M₁ := by
        rw [hαeq, ← embedG_omegaM ℝ hH]; exact (embedG_subM ℝ hH).mpr hα_le_ω
      exact mem_irreflM _ (h1 _ hω₁_M₁_spec.2.2.1)
  exact extM fun z => ⟨fun h => h_le2 z h, fun h => h_le1 z h⟩

lemma embedG_isFiniteM [Countable M] {A : M} : IsFiniteM (j A) ↔ IsFiniteM A := by
  constructor
  · rintro ⟨n', hn', ⟨f, hfbij⟩⟩
    rw [← embedG_omegaM ℝ hH, mem_embedG_iff ℝ hH] at hn'
    rcases hn' with ⟨n, hnω, rfl⟩
    have hcl := prelimPoset_kappaClosed hκ_inacc
    have hnκ : n ∈ₘ κ := hκ_inacc.1.1.2 n hnω
    obtain ⟨g, _, hgeq⟩ := kappaClosed_no_new_seq ℝ hH hcl (isOrdinalM_mem omegaM_isOrdinal hnω) hnκ (isBijM_invFuncM hfbij).1.1
    have hgbij : IsBijM g n A := (embedG_isBijM ℝ hH).mp (hgeq ▸ isBijM_invFuncM hfbij)
    exact ⟨n, hnω, cardEqM_symm ⟨g, hgbij⟩⟩
  · rintro ⟨n, hnω, ⟨f, hfbij⟩⟩
    exact ⟨j n, (embedG_omegaM ℝ hH) ▸ (embedG_mem_iff ℝ hH).mpr hnω, j f, (embedG_isBijM ℝ hH).mpr hfbij⟩

lemma embedG_cardLeM_of_cardLt [Countable M] {X Y : M} (hX : CardLtM X κ) :
    CardLeM (j X) (j Y) ↔ CardLeM X Y := by
  constructor
  · rintro ⟨f, hfinj⟩
    have hcl := prelimPoset_kappaClosed hκ_inacc
    have hcX_lt : cardM X ∈ₘ κ := by
      have h1 := cardM_lt_iff.mpr hX; rwa [cardM_eq_self hκ_inacc.1.1.1] at h1
    obtain ⟨e, he_bij⟩ := cardM_cardEq X
    have hej : IsBijM (j e) (j (cardM X)) (j X) := (embedG_isBijM ℝ hH).mpr he_bij
    have hcomp_fn : IsFuncM (compM f (j e) (j (cardM X))) (j (cardM X)) (j Y) := isFuncM_compM hej.1.1 hfinj.1
    obtain ⟨g, hg_fn, hgeq⟩ := kappaClosed_no_new_seq ℝ hH hcl (cardM_isCardinal X).1 hcX_lt hcomp_fn
    have hginj : IsInjM g (cardM X) Y := ⟨hg_fn, fun a ha b hb heq => by
      have h1 : (compM f (j e) (j (cardM X)) ⬝ₘ j a) = (compM f (j e) (j (cardM X)) ⬝ₘ j b) := by
        rw [hgeq, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, heq]
      rw [appM_compM hej.1.1 hfinj.1 ((embedG_mem_iff ℝ hH).mpr ha),
          appM_compM hej.1.1 hfinj.1 ((embedG_mem_iff ℝ hH).mpr hb)] at h1
      exact (embedG_inj ℝ hH).mp (hej.1.2 _ ((embedG_mem_iff ℝ hH).mpr ha) _ ((embedG_mem_iff ℝ hH).mpr hb)
        (hfinj.2 _ (appM_mem hej.1.1 ((embedG_mem_iff ℝ hH).mpr ha)) _ (appM_mem hej.1.1 ((embedG_mem_iff ℝ hH).mpr hb)) h1))⟩
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm ⟨e, he_bij⟩)) ⟨g, hginj⟩
  · rintro ⟨f, hfn, hinj⟩
    refine ⟨j f, (embedG_isFuncM ℝ hH).mpr hfn, fun a' ha' b' hb' heq => ?_⟩
    rcases (mem_embedG_iff ℝ hH a' X).mp ha' with ⟨a, ha, rfl⟩
    rcases (mem_embedG_iff ℝ hH b' X).mp hb' with ⟨b, hb, rfl⟩
    rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH] at heq
    exact congrArg j (hinj a ha b hb ((embedG_inj ℝ hH).mp heq))

lemma embedG_cardEqM_of_cardLt [Countable M] {X Y : M} (hX : CardLtM X κ) (hY : CardLtM Y κ) :
    CardEqM (j X) (j Y) ↔ CardEqM X Y :=
  ⟨fun h => cardLeM_antisymm ((embedG_cardLeM_of_cardLt hκ_inacc hH hX).mp (cardLeM_of_cardEqM h))
      ((embedG_cardLeM_of_cardLt hκ_inacc hH hY).mp (cardLeM_of_cardEqM (cardEqM_symm h))),
   fun ⟨f, hf⟩ => ⟨j f, (embedG_isBijM ℝ hH).mpr hf⟩⟩

lemma embedG_cohenCondsM [Countable M] : j (cohenCondsM M) = cohenCondsM M₁ := by
  have hcl := prelimPoset_kappaClosed hκ_inacc
  apply extM; intro s
  rw [mem_embedG_iff ℝ hH, mem_cohenCondsM]
  constructor
  · rintro ⟨s₀, hs₀, rfl⟩
    rcases mem_cohenCondsM.mp hs₀ with ⟨n, hn, hfn⟩
    exact ⟨j n, (embedG_omegaM ℝ hH) ▸ (embedG_mem_iff ℝ hH).mpr hn,
      by rw [← embedG_natToM hκ_inacc hH 2]; exact (embedG_isFuncM ℝ hH).mpr hfn⟩
  · rintro ⟨n', hn', hfn⟩
    rw [← embedG_omegaM ℝ hH, mem_embedG_iff ℝ hH] at hn'
    rcases hn' with ⟨n, hn, rfl⟩
    rw [← embedG_natToM hκ_inacc hH 2] at hfn
    obtain ⟨g, hg_fn, rfl⟩ := kappaClosed_no_new_seq ℝ hH hcl (isOrdinalM_mem omegaM_isOrdinal hn) (hκ_inacc.1.1.2 n hn) hfn
    exact ⟨g, mem_cohenCondsM.mpr ⟨n, hn, hg_fn⟩, rfl⟩

lemma embedG_sbCondsM [Countable M] : j (sbCondsM M) = sbCondsM M₁ := by
  have hcl := prelimPoset_kappaClosed hκ_inacc
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_lt : succCardM (omegaM M) ∈ₘ κ := by
    rcases ord_trichotomy hω₁_spec.1.1 hκ_inacc.1.1.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpow_lt : CardLtM (powersetM (omegaM M)) κ := hκ_inacc.2.2 _ hκ_inacc.2.1
      have hω_in_cP : omegaM M ∈ₘ cardM (powersetM (omegaM M)) := by
        have := cardM_lt_iff.mpr (cardLtM_powerset (omegaM M)); rwa [cardM_eq_self omegaM_isCardinal] at this
      have hcP_lt_κ : cardM (powersetM (omegaM M)) ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hpow_lt
      rw [← heq] at hcP_lt_κ
      exact mem_irreflM _ (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) _ hω_in_cP)
    · exfalso; exact mem_irreflM _ (hω₁_spec.2.2.2 κ hgt hκ_inacc.1.1.1 _ hκ_inacc.2.1)
  apply extM; intro w
  rw [mem_embedG_iff ℝ hH, mem_sbCondsM, ← embedG_succCardM_omegaM hκ_inacc hH]
  constructor
  · rintro ⟨w₀, hw₀, rfl⟩
    rcases mem_sbCondsM.mp hw₀ with ⟨hsub, hfin⟩
    exact ⟨(embedG_subM ℝ hH).mpr hsub, (embedG_isFiniteM hκ_inacc hH).mpr hfin⟩
  · rintro ⟨hsub, hfin⟩
    obtain ⟨w₀, hw₀_sub, rfl⟩ := kappaClosed_no_new_bounded_subset ℝ hH hcl hω₁_spec.1.1 hω₁_lt hsub
    exact ⟨w₀, mem_sbCondsM.mpr ⟨hw₀_sub, (embedG_isFiniteM hκ_inacc hH).mp hfin⟩, rfl⟩

lemma embedG_valSpaceM [Countable M] : j (valSpaceM M) = valSpaceM M₁ := by
  dsimp only [valSpaceM]
  rw [embedG_unionM ℝ hH, embedG_cohenCondsM hκ_inacc hH, embedG_sbCondsM hκ_inacc hH]

lemma embedG_subLe2M_omega1 [Countable M] :
    j (subLe2M (succCardM (omegaM M))) = subLe2M (succCardM (omegaM M₁)) := by
  rw [← embedG_succCardM_omegaM hκ_inacc hH]
  apply extM; intro s
  rw [mem_embedG_iff ℝ hH, mem_subLe2M]
  constructor
  · rintro ⟨s₀, hs₀, rfl⟩
    rcases mem_subLe2M.mp hs₀ with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact Or.inl (embedG_emptyM ℝ hH)
    · exact Or.inr (Or.inl ⟨j a, (embedG_mem_iff ℝ hH).mpr ha, embedG_singM ℝ hH a⟩)
    · exact Or.inr (Or.inr ⟨j a, (embedG_mem_iff ℝ hH).mpr ha, j b, (embedG_mem_iff ℝ hH).mpr hb, embedG_pairM ℝ hH a b⟩)
  · rintro (rfl | ⟨a', ha', rfl⟩ | ⟨a', ha', b', hb', rfl⟩)
    · exact ⟨emptyM M, emptyM_mem_subLe2M _, (embedG_emptyM ℝ hH).symm⟩
    · rcases (mem_embedG_iff ℝ hH a' _).mp ha' with ⟨a, ha, rfl⟩
      exact ⟨singM a, singM_mem_subLe2M ha, (embedG_singM ℝ hH a).symm⟩
    · rcases (mem_embedG_iff ℝ hH a' _).mp ha' with ⟨a, ha, rfl⟩
      rcases (mem_embedG_iff ℝ hH b' _).mp hb' with ⟨b, hb, rfl⟩
      exact ⟨pairM a b, pairM_mem_subLe2M ha hb, (embedG_pairM ℝ hH a b).symm⟩

lemma embedG_finPartFunsM [Countable M] {α : M} (hα : α ∈ₘ κ) :
    j (finPartFunsM α) = finPartFunsM (j α) := by
  have hα_lt : CardLtM α κ := cardLtM_of_mem_cardinal hκ_inacc.1.1 hα
  have hval_lt : CardLtM (valSpaceM M) κ := by
    have hω₁_lt : succCardM (omegaM M) ∈ₘ κ := by
      have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
      rcases ord_trichotomy hω₁_spec.1.1 hκ_inacc.1.1.1.1 with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hpow_lt : CardLtM (powersetM (omegaM M)) κ := hκ_inacc.2.2 _ hκ_inacc.2.1
        have hω_in_cP : omegaM M ∈ₘ cardM (powersetM (omegaM M)) := by
          have := cardM_lt_iff.mpr (cardLtM_powerset (omegaM M)); rwa [cardM_eq_self omegaM_isCardinal] at this
        have hcP_lt_κ : cardM (powersetM (omegaM M)) ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hpow_lt
        rw [← heq] at hcP_lt_κ
        exact mem_irreflM _ (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) _ hω_in_cP)
      · exfalso; exact mem_irreflM _ (hω₁_spec.2.2.2 κ hgt hκ_inacc.1.1.1 _ hκ_inacc.2.1)
    exact cardLtM_of_le_cardLtM hκ_inacc.1.1 cardLeM_valSpaceM (cardLtM_of_mem_cardinal hκ_inacc.1.1 hω₁_lt)
  have hprod_lt : CardLtM (prodM α (valSpaceM M)) κ := by
    let μ := cardM α ∪ₘ cardM (valSpaceM M) ∪ₘ omegaM M
    have hcα : cardM α ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hα_lt
    have hcv : cardM (valSpaceM M) ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hval_lt
    have hμκ : μ ∈ₘ κ := by
      change ((cardM α ∪ₘ cardM (valSpaceM M)) ∪ₘ omegaM M) ∈ₘ κ
      have h1 : (cardM α ∪ₘ cardM (valSpaceM M)) ∈ₘ κ := by
        rcases ord_union_eq_max (cardM_isCardinal α).1 (cardM_isCardinal (valSpaceM M)).1 with h | h <;> rw [h]
        · exact hcα
        · exact hcv
      rcases ord_union_eq_max (ord_union_isOrdinal (cardM_isCardinal α).1 (cardM_isCardinal (valSpaceM M)).1) omegaM_isOrdinal with h | h <;> rw [h]
      · exact h1
      · exact hκ_inacc.2.1
    have hμ_inf : IsInfCardinalM (cardM μ) := ⟨cardM_isCardinal μ, by
      rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inr hz))⟩
    have h1 : CardLeM α (cardM μ) := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq α)))
      (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hz))))
        (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ))))
    have h2 : CardLeM (valSpaceM M) (cardM μ) := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hz))))
        (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ))))
    exact cardLtM_of_le_cardLtM hκ_inacc.1.1 (cardLeM_trans (cardLeM_prod hμ_inf h1 h2)
      (cardLeM_of_cardEqM (cardM_cardEq μ))) (cardLtM_of_mem_cardinal hκ_inacc.1.1 hμκ)
  have hpow := embedG_powersetM_of_cardLt hκ_inacc hH hprod_lt
  rw [embedG_prodM ℝ hH, embedG_valSpaceM hκ_inacc hH] at hpow
  apply extM; intro p
  rw [mem_embedG_iff ℝ hH, mem_finPartFunsM]
  constructor
  · rintro ⟨p₀, hp₀, rfl⟩
    rcases mem_finPartFunsM.mp hp₀ with ⟨hsub, hfin, hp1, hp2⟩
    refine ⟨?_, (embedG_isFiniteM hκ_inacc hH).mpr hfin, fun r hr => ?_, fun a b₁ b₂ h1 h2 => ?_⟩
    · rw [← embedG_valSpaceM hκ_inacc hH, ← embedG_prodM ℝ hH]; exact (embedG_subM ℝ hH).mpr hsub
    · rcases (mem_embedG_iff ℝ hH r p₀).mp hr with ⟨r₀, hr₀, rfl⟩
      rcases hp1 r₀ hr₀ with ⟨a, b, rfl⟩
      exact ⟨j a, j b, embedG_opairM ℝ hH a b⟩
    · rcases (embedG_opairM_mem_iff hκ_inacc hH).mp h1 with ⟨a₁, x₁, hm1, rfl, rfl⟩
      rcases (embedG_opairM_mem_iff hκ_inacc hH).mp h2 with ⟨a₂, x₂, hm2, haeq, rfl⟩
      rw [(embedG_inj ℝ hH).mp haeq] at hm1
      exact congrArg j (hp2 a₂ x₁ x₂ hm1 hm2)
  · rintro ⟨hsub, hfin, hp1, hp2⟩
    have hp_in_pow : p ∈ₘ j (powersetM (prodM α (valSpaceM M))) := hpow.symm ▸ mem_powersetM.mpr hsub
    rcases (mem_embedG_iff ℝ hH p _).mp hp_in_pow with ⟨p₀, hp₀_pow, rfl⟩
    refine ⟨p₀, mem_finPartFunsM.mpr ⟨mem_powersetM.mp hp₀_pow, (embedG_isFiniteM hκ_inacc hH).mp hfin,
      fun r₀ hr₀ => ?_, fun a b₁ b₂ h1 h2 => ?_⟩, rfl⟩
    · rcases mem_prodM.mp (mem_powersetM.mp hp₀_pow r₀ hr₀) with ⟨a, _, b, _, rfl⟩
      exact ⟨a, b, rfl⟩
    · exact (embedG_inj ℝ hH).mp (hp2 (j a) (j b₁) (j b₂)
        ((embedG_opairM ℝ hH a b₁) ▸ (embedG_mem_iff ℝ hH).mpr h1)
        ((embedG_opairM ℝ hH a b₂) ▸ (embedG_mem_iff ℝ hH).mpr h2))

/-- Absoluteness of `IsCleanShelahIterM α Q` from `M` to `M₁` for every `α ∈ κ`! -/
theorem embedG_isCleanShelahIterM [Countable M] {α Q : M} (hα : α ∈ₘ κ) (hQ : IsCleanShelahIterM α Q) :
    IsCleanShelahIterM (j α) (j Q) := by
  have hω₁_lt : succCardM (omegaM M) ∈ₘ κ := by
    have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
    rcases ord_trichotomy hω₁_spec.1.1 hκ_inacc.1.1.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpow_lt : CardLtM (powersetM (omegaM M)) κ := hκ_inacc.2.2 _ hκ_inacc.2.1
      have hω_in_cP : omegaM M ∈ₘ cardM (powersetM (omegaM M)) := by
        have := cardM_lt_iff.mpr (cardLtM_powerset (omegaM M)); rwa [cardM_eq_self omegaM_isCardinal] at this
      have hcP_lt_κ : cardM (powersetM (omegaM M)) ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hpow_lt
      rw [← heq] at hcP_lt_κ
      exact mem_irreflM _ (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) _ hω_in_cP)
    · exfalso; exact mem_irreflM _ (hω₁_spec.2.2.2 κ hgt hκ_inacc.1.1.1 _ hκ_inacc.2.1)
  have hjQ_pack : j Q = packIter (j (iterPseq Q)) (j (iterEseq Q)) (j (iterDseq Q)) := by
    conv_lhs => rw [hQ.2.2.2.2.2.2]
    dsimp only [packIter]; rw [embedG_opairM ℝ hH, embedG_opairM ℝ hH]
  have hjPseq : iterPseq (j Q) = j (iterPseq Q) := by rw [hjQ_pack, iterPseq_pack]
  have hjEseq : iterEseq (j Q) = j (iterEseq Q) := by rw [hjQ_pack, iterEseq_pack]
  have hjDseq : iterDseq (j Q) = j (iterDseq Q) := by rw [hjQ_pack, iterDseq_pack]
  have hj_sb_pack : ∀ β : M, β ∈ₘ α → (iterEseq Q ⬝ₘ β) = natToM M 1 →
      let data := iterDseq Q ⬝ₘ β
      j data = packSBData (j (sbD data)) (j (sbE1 data)) (j (sbE2 data)) (j (sbTheta data)) (j (sbN data)) (j (sbH data)) (j (sbR data)) := fun β hβ he1 => by
    have hcl := hQ.2.2.2.2.2.1 β hβ he1
    dsimp only
    conv_lhs => rw [hcl.2.1]
    dsimp only [packSBData]; simp only [embedG_opairM ℝ hH]
  have hpf_pairs : ∀ {γ p : M}, p ∈ₘ finPartFunsM γ → ∀ r : M, r ∈ₘ p → ∃ a b : M, r = opairM a b :=
    fun hp => (mem_finPartFunsM.mp hp).2.2.1
  -- Verify `IsShelahIterM (j α) (j Q)`:
  have hSh : IsShelahIterM (j α) (j Q) := by
    refine ⟨(embedG_isOrdinalM ℝ hH).mpr hQ.1.1, fun i' hi' => ?_, fun i₁' i₂' hi₁' hm => ?_, ?_, fun β' hβ' he1' => ?_, fun i' hi' p' => ?_⟩
    · rw [← embedG_succOrdM ℝ hH, mem_embedG_iff ℝ hH] at hi'
      rcases hi' with ⟨i, hi, rfl⟩
      rw [hjPseq, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH]
      exact (embedG_mem_iff ℝ hH).mpr (hQ.1.2.1 i hi)
    · rw [← embedG_succOrdM ℝ hH, mem_embedG_iff ℝ hH] at hi₁'
      rcases hi₁' with ⟨i₁, hi₁, rfl⟩
      rw [hjPseq] at hm ⊢
      rcases (embedG_opairM_mem_iff hκ_inacc hH).mp hm with ⟨x, y, hxy, hx, rfl⟩
      rw [← (embedG_inj ℝ hH).mp hx] at hxy
      rw [← embedG_appM_any hκ_inacc hH]
      exact congrArg j (hQ.1.2.2.1 i₁ y hi₁ hxy)
    · rw [hjEseq, ← embedG_natToM hκ_inacc hH 2]
      exact (embedG_isFuncM ℝ hH).mpr hQ.1.2.2.2.1
    · rcases (mem_embedG_iff ℝ hH β' α).mp hβ' with ⟨β, hβ, rfl⟩
      rw [hjEseq, ← embedG_appM_any hκ_inacc hH, ← embedG_natToM hκ_inacc hH 1] at he1'
      have he1 : (iterEseq Q ⬝ₘ β) = natToM M 1 := (embedG_inj ℝ hH).mp he1'
      have hSB := hQ.1.2.2.2.2.1 β hβ he1
      have hβκ : β ∈ₘ κ := hκ_inacc.1.1.1.1.1 α hα β hβ
      have hβ_lt_κ : CardLtM β κ := cardLtM_of_mem_cardinal hκ_inacc.1.1 hβκ
      set data := iterDseq Q ⬝ₘ β
      have hpk := hj_sb_pack β hβ he1
      rw [hjPseq, hjDseq, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
      have hD_eq : sbD (j data) = j (sbD data) := by rw [hpk, sbD_pack]
      have hE1_eq : sbE1 (j data) = j (sbE1 data) := by rw [hpk, sbE1_pack]
      have hE2_eq : sbE2 (j data) = j (sbE2 data) := by rw [hpk, sbE2_pack]
      have hTh_eq : sbTheta (j data) = j (sbTheta data) := by rw [hpk, sbTheta_pack]
      have hN_eq : sbN (j data) = j (sbN data) := by rw [hpk, sbN_pack]
      have hH_eq : sbH (j data) = j (sbH data) := by rw [hpk, sbH_pack]
      have hR_eq : sbR (j data) = j (sbR data) := by rw [hpk, sbR_pack]
      have hPβ_pf : ∀ p : M, p ∈ₘ (iterPseq Q ⬝ₘ β) → p ∈ₘ finPartFunsM β := fun p hp =>
        ((hQ.1.2.2.2.2.2 β (mem_succOrdM.mpr (Or.inr hβ)) p).mp hp).1
      have hs_card : ∀ s t : M, s ∈ₘ subLe2M (succCardM (omegaM M)) → t ∈ₘ subLe2M (succCardM (omegaM M)) →
          (cardM (j s) = cardM (j t) ↔ cardM s = cardM t) := fun s t hs ht => by
        have hlt : ∀ u : M, u ∈ₘ subLe2M (succCardM (omegaM M)) → CardLtM u κ := fun u hu => by
          have hsub : u ⊆ₘ succCardM (omegaM M) := fun z hz => by
            rcases mem_subLe2M.mp hu with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
            · exact (notMem_emptyM z hz).elim
            · exact (mem_singM.mp hz) ▸ ha
            · exact (mem_pairM.mp hz).elim (· ▸ ha) (· ▸ hb)
          exact cardLtM_of_le_cardLtM hκ_inacc.1.1 (cardLeM_of_subM hsub) (cardLtM_of_mem_cardinal hκ_inacc.1.1 hω₁_lt)
        rw [cardM_eq_iff, cardM_eq_iff]
        exact embedG_cardEqM_of_cardLt hκ_inacc hH (hlt s hs) (hlt t ht)
      refine ⟨(embedG_isLimitOrdM hκ_inacc hH).mpr hSB.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `IsColorSpecM (j (Pseq ⬝ₘ β)) (j β) (j (sbD data))`:
        rw [hD_eq]
        refine ⟨by rw [← embedG_natToM hκ_inacc hH 3, ← embedG_prodM ℝ hH, ← embedG_prodM ℝ hH, ← embedG_prodM ℝ hH]; exact (embedG_subM ℝ hH).mpr hSB.2.1.1,
          fun γ₁' γ₂' k' p' q' hmem hq' hple => ?_, fun γ₁' γ₂' k₁' k₂' p' h1 h2 => ?_, fun γ₁' γ₂' p' h1 h2 hp' => ?_⟩
        · rcases (embedG_opairM_mem_iff hκ_inacc hH).mp hmem with ⟨a, b, hab, ha, hb⟩
          rcases (mem_embedG_iff ℝ hH q' _).mp hq' with ⟨q, hq, rfl⟩
          rcases mem_prodM.mp (hSB.2.1.1 _ hab) with ⟨ab, habp, kp, hkpp, h_eq⟩
          rcases mem_prodM.mp habp with ⟨γ₁, _, γ₂, _, rfl⟩
          rcases mem_prodM.mp hkpp with ⟨k, _, p, _, rfl⟩
          rcases opairM_inj h_eq with ⟨rfl, rfl⟩
          rw [embedG_opairM ℝ hH] at ha hb
          rcases opairM_inj ha with ⟨rfl, rfl⟩
          rcases opairM_inj hb with ⟨rfl, rfl⟩
          rw [← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]
          exact (embedG_mem_iff ℝ hH).mpr (hSB.2.1.2.1 γ₁ γ₂ k p q hab hq ((embedG_pleIter hκ_inacc hH).mp hple))
        · rcases (embedG_opairM_mem_iff hκ_inacc hH).mp h1 with ⟨a1, b1, hm1, ha1, hb1⟩
          rcases (embedG_opairM_mem_iff hκ_inacc hH).mp h2 with ⟨a2, b2, hm2, ha2, hb2⟩
          rcases mem_prodM.mp (hSB.2.1.1 _ hm1) with ⟨ab1, hab1, kp1, hkp1, he1'⟩
          rcases mem_prodM.mp hab1 with ⟨γ₁, _, γ₂, _, rfl⟩
          rcases mem_prodM.mp hkp1 with ⟨k₁, _, p₁, _, rfl⟩
          rcases opairM_inj he1' with ⟨rfl, rfl⟩
          rcases mem_prodM.mp (hSB.2.1.1 _ hm2) with ⟨ab2, hab2, kp2, hkp2, he2'⟩
          rcases mem_prodM.mp hab2 with ⟨γ₁', _, γ₂', _, rfl⟩
          rcases mem_prodM.mp hkp2 with ⟨k₂, _, p₂, _, rfl⟩
          rcases opairM_inj he2' with ⟨rfl, rfl⟩
          rw [embedG_opairM ℝ hH] at ha1 hb1 ha2 hb2
          rcases opairM_inj ha1 with ⟨rfl, rfl⟩; rcases opairM_inj hb1 with ⟨rfl, rfl⟩
          rcases opairM_inj ha2 with ⟨hγ1, hγ2⟩; rcases opairM_inj hb2 with ⟨rfl, hp12⟩
          rw [← (embedG_inj ℝ hH).mp hγ1, ← (embedG_inj ℝ hH).mp hγ2, ← (embedG_inj ℝ hH).mp hp12] at hm2
          exact congrArg j (hSB.2.1.2.2.1 γ₁ γ₂ k₁ k₂ p₁ hm1 hm2)
        · rcases (mem_embedG_iff ℝ hH γ₁' β).mp h1 with ⟨γ₁, hγ₁, rfl⟩
          rcases (mem_embedG_iff ℝ hH γ₂' β).mp h2 with ⟨γ₂, hγ₂, rfl⟩
          rcases (mem_embedG_iff ℝ hH p' _).mp hp' with ⟨p, hp, rfl⟩
          obtain ⟨q, k, hq, hple, hk, hmem⟩ := hSB.2.1.2.2.2 γ₁ γ₂ p hγ₁ hγ₂ hp
          exact ⟨j q, j k, (embedG_mem_iff ℝ hH).mpr hq, (embedG_pleIter hκ_inacc hH).mpr hple,
            (embedG_natToM hκ_inacc hH 3) ▸ (embedG_mem_iff ℝ hH).mpr hk,
            by rw [← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr hmem⟩
      · rw [hE1_eq, ← embedG_natToM hκ_inacc hH 3]; exact (embedG_mem_iff ℝ hH).mpr hSB.2.2.1
      · rw [hE2_eq, ← embedG_natToM hκ_inacc hH 3]; exact (embedG_mem_iff ℝ hH).mpr hSB.2.2.2.1
      · rw [hTh_eq, ← embedG_succCardM_omegaM hκ_inacc hH]; exact (embedG_isFuncM ℝ hH).mpr hSB.2.2.2.2.1
      · intro ξ' ζ' hξ' hζ' hlt
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at hξ' hζ'
        rcases hξ' with ⟨ξ, hξ, rfl⟩; rcases hζ' with ⟨ζ, hζ, rfl⟩
        rw [hTh_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        exact (embedG_mem_iff ℝ hH).mpr (hSB.2.2.2.2.2.1 ξ ζ hξ hζ ((embedG_mem_iff ℝ hH).mp hlt))
      · intro γ' hγ'
        rcases (mem_embedG_iff ℝ hH γ' β).mp hγ' with ⟨γ, hγ, rfl⟩
        obtain ⟨ξ, hξ, hlt⟩ := hSB.2.2.2.2.2.2.1 γ hγ
        exact ⟨j ξ, (embedG_succCardM_omegaM hκ_inacc hH) ▸ (embedG_mem_iff ℝ hH).mpr hξ,
          by rw [hTh_eq, ← embedG_appM_any hκ_inacc hH]; exact (embedG_mem_iff ℝ hH).mpr hlt⟩
      · rw [hN_eq, ← embedG_subLe2M_omega1 hκ_inacc hH, ← embedG_powersetM_of_cardLt hκ_inacc hH hβ_lt_κ]
        exact (embedG_isFuncM ℝ hH).mpr hSB.2.2.2.2.2.2.2.1
      · intro s' hs'
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs'
        rcases hs' with ⟨s, hs, rfl⟩
        obtain ⟨γ, hγ, hsub⟩ := hSB.2.2.2.2.2.2.2.2.1 s hs
        exact ⟨j γ, (embedG_mem_iff ℝ hH).mpr hγ,
          by rw [hN_eq, ← embedG_appM_any hκ_inacc hH]; exact (embedG_subM ℝ hH).mpr hsub⟩
      · intro s' t' hs' ht'
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs' ht'
        rcases hs' with ⟨s, hs, rfl⟩; rcases ht' with ⟨t, ht, rfl⟩
        rw [hN_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_interM hκ_inacc hH, ← embedG_interM hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        exact congrArg j (hSB.2.2.2.2.2.2.2.2.2.1 s t hs ht)
      · intro s' t' hs' ht' hcard
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs' ht'
        rcases hs' with ⟨s, hs, rfl⟩; rcases ht' with ⟨t, ht, rfl⟩
        have hcm := (hs_card s t hs ht).mp hcard
        have hsp := hSB.2.2.2.2.2.2.2.2.2.2.1 s t hs ht hcm
        dsimp only
        rw [hH_eq, hN_eq, ← embedG_opairM ℝ hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        refine ⟨(embedG_isBijM ℝ hH).mpr hsp.1, fun x' y' hx' hy' => ?_, fun x' hx' => ?_⟩
        · rcases (mem_embedG_iff ℝ hH x' _).mp hx' with ⟨x, hx, rfl⟩
          rcases (mem_embedG_iff ℝ hH y' _).mp hy' with ⟨y, hy, rfl⟩
          rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
              embedG_mem_iff ℝ hH, embedG_mem_iff ℝ hH]
          exact hsp.2.1 x y hx hy
        · rw [← embedG_emptyM ℝ hH, ← embedG_appM_any hκ_inacc hH, mem_embedG_iff ℝ hH] at hx'
          rcases hx' with ⟨x, hx, rfl⟩
          rw [← embedG_appM_any hκ_inacc hH]; exact congrArg j (hsp.2.2 x hx)
      · intro s' hs' x' hx'
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs'
        rcases hs' with ⟨s, hs, rfl⟩
        rw [hN_eq, ← embedG_appM_any hκ_inacc hH, mem_embedG_iff ℝ hH] at hx'
        rcases hx' with ⟨x, hx, rfl⟩
        rw [hH_eq, ← embedG_opairM ℝ hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        exact congrArg j (hSB.2.2.2.2.2.2.2.2.2.2.2.1 s hs x hx)
      · intro s' t' u' hs' ht' hu' hst htu x' hx'
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs' ht' hu'
        rcases hs' with ⟨s, hs, rfl⟩; rcases ht' with ⟨t, ht, rfl⟩; rcases hu' with ⟨u, hu, rfl⟩
        rw [hN_eq, ← embedG_appM_any hκ_inacc hH, mem_embedG_iff ℝ hH] at hx'
        rcases hx' with ⟨x, hx, rfl⟩
        rw [hH_eq, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        exact congrArg j (hSB.2.2.2.2.2.2.2.2.2.2.2.2.1 s t u hs ht hu ((hs_card s t hs ht).mp hst) ((hs_card t u ht hu).mp htu) x hx)
      · intro ξ₁' ζ₁' ξ₂' ζ₂' h1 h2 h3 h4 h12 h34
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at h1 h2 h3 h4
        rcases h1 with ⟨ξ₁, hξ₁, rfl⟩; rcases h2 with ⟨ζ₁, hζ₁, rfl⟩
        rcases h3 with ⟨ξ₂, hξ₂, rfl⟩; rcases h4 with ⟨ζ₂, hζ₂, rfl⟩
        have hps := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ₁ ζ₁ ξ₂ ζ₂ hξ₁ hζ₁ hξ₂ hζ₂ ((embedG_mem_iff ℝ hH).mp h12) ((embedG_mem_iff ℝ hH).mp h34)
        constructor
        · intro x' hx'
          rw [hN_eq, ← embedG_singM ℝ hH, ← embedG_appM_any hκ_inacc hH, mem_embedG_iff ℝ hH] at hx'
          rcases hx' with ⟨x, hx, rfl⟩
          rw [hH_eq, ← embedG_pairM ℝ hH, ← embedG_pairM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
          exact congrArg j (hps.1 x hx)
        · intro x' hx'
          rw [hN_eq, ← embedG_singM ℝ hH, ← embedG_appM_any hκ_inacc hH, mem_embedG_iff ℝ hH] at hx'
          rcases hx' with ⟨x, hx, rfl⟩
          rw [hH_eq, ← embedG_pairM ℝ hH, ← embedG_pairM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
          exact congrArg j (hps.2 x hx)
      · intro ξ' hξ'
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at hξ'
        rcases hξ' with ⟨ξ, hξ, rfl⟩
        have hts := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ hξ
        rw [hTh_eq, hN_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_singM ℝ hH, ← embedG_emptyM ℝ hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        refine ⟨(embedG_mem_iff ℝ hH).mpr hts.1, fun y' hy' => ?_, fun x' hx' hnx' => ?_⟩
        · rcases (mem_embedG_iff ℝ hH y' _).mp hy' with ⟨y, hy, rfl⟩
          exact (embedG_mem_iff ℝ hH).mpr (hts.2.1 y hy)
        · rcases (mem_embedG_iff ℝ hH x' _).mp hx' with ⟨x, hx, rfl⟩
          exact (embedG_subM ℝ hH).mpr (hts.2.2 x hx fun hm => hnx' ((embedG_mem_iff ℝ hH).mpr hm))
      · intro ξ' ζ' hξ' hζ' hlt
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at hξ' hζ'
        rcases hξ' with ⟨ξ, hξ, rfl⟩; rcases hζ' with ⟨ζ, hζ, rfl⟩
        have htp := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ ζ hξ hζ ((embedG_mem_iff ℝ hH).mp hlt)
        rw [hTh_eq, hN_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_pairM ℝ hH, ← embedG_singM ℝ hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        refine ⟨(embedG_mem_iff ℝ hH).mpr htp.1, fun y' hy' => ?_, fun x' hx' hnx' => ?_⟩
        · rcases (mem_embedG_iff ℝ hH y' _).mp hy' with ⟨y, hy, rfl⟩
          exact (embedG_mem_iff ℝ hH).mpr (htp.2.1 y hy)
        · rcases (mem_embedG_iff ℝ hH x' _).mp hx' with ⟨x, hx, rfl⟩
          exact (embedG_subM ℝ hH).mpr (htp.2.2 x hx fun hm => hnx' ((embedG_mem_iff ℝ hH).mpr hm))
      · intro ξ' ζ' hξ' hζ'
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at hξ' hζ'
        rcases hξ' with ⟨ξ, hξ, rfl⟩; rcases hζ' with ⟨ζ, hζ, rfl⟩
        rw [hH_eq, hTh_eq, ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        exact congrArg j (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ ζ hξ hζ)
      · intro s' hs' p' hp'
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs'
        rcases hs' with ⟨s, hs, rfl⟩
        rcases (mem_embedG_iff ℝ hH p' _).mp hp' with ⟨p, hp, rfl⟩
        rw [hN_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_restrictSet hκ_inacc hH (hpf_pairs (hPβ_pf p hp))]
        exact (embedG_mem_iff ℝ hH).mpr (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs p hp)
      · intro s' t' hs' ht' hcard p' hp' hdom'
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs' ht'
        rcases hs' with ⟨s, hs, rfl⟩; rcases ht' with ⟨t, ht, rfl⟩
        rcases (mem_embedG_iff ℝ hH p' _).mp hp' with ⟨p, hp, rfl⟩
        rw [hN_eq, ← embedG_domM hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, embedG_subM ℝ hH] at hdom'
        rw [hH_eq, ← embedG_opairM ℝ hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_pushCond hκ_inacc hH (hpf_pairs (hPβ_pf p hp))]
        exact (embedG_mem_iff ℝ hH).mpr (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t hs ht ((hs_card s t hs ht).mp hcard) p hp hdom')
      · intro s' t' hs' ht' hcard γ₁' γ₂' k' p' h1 h2 hk3 hp' hdom'
        rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hs' ht'
        rcases hs' with ⟨s, hs, rfl⟩; rcases ht' with ⟨t, ht, rfl⟩
        rw [hN_eq, ← embedG_appM_any hκ_inacc hH, mem_embedG_iff ℝ hH] at h1 h2
        rcases h1 with ⟨γ₁, hγ₁, rfl⟩; rcases h2 with ⟨γ₂, hγ₂, rfl⟩
        rw [← embedG_natToM hκ_inacc hH 3, mem_embedG_iff ℝ hH] at hk3
        rcases hk3 with ⟨k, hk, rfl⟩
        rcases (mem_embedG_iff ℝ hH p' _).mp hp' with ⟨p, hp, rfl⟩
        rw [hN_eq, ← embedG_domM hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, embedG_subM ℝ hH] at hdom'
        rw [hD_eq, hH_eq, ← embedG_opairM ℝ hH s t, ← embedG_appM_any hκ_inacc hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_pushCond hκ_inacc hH (hpf_pairs (hPβ_pf p hp)),
            ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH,
            ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH,
            embedG_mem_iff ℝ hH, embedG_mem_iff ℝ hH]
        exact hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t hs ht ((hs_card s t hs ht).mp hcard) γ₁ γ₂ k p hγ₁ hγ₂ hk hp hdom'
      · rw [hR_eq, ← embedG_succCardM_omegaM hκ_inacc hH]; exact (embedG_isFuncM ℝ hH).mpr hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · intro ξ' hξ'
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at hξ'
        rcases hξ' with ⟨ξ, hξ, rfl⟩
        rw [hR_eq, hN_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_domM hκ_inacc hH,
            ← embedG_singM ℝ hH, ← embedG_appM_any hκ_inacc hH, embedG_subM ℝ hH]
        exact hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ hξ
      · intro ξ' ζ' hξ' hζ'
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at hξ' hζ'
        rcases hξ' with ⟨ξ, hξ, rfl⟩; rcases hζ' with ⟨ζ, hζ, rfl⟩
        have hrξ := appM_mem hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hξ
        rw [hH_eq, hR_eq, ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_pushCond hκ_inacc hH (hpf_pairs (hPβ_pf _ hrξ))]
        exact congrArg j (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ ζ hξ hζ)
      · intro p' hp' hdom' hple'
        rcases (mem_embedG_iff ℝ hH p' _).mp hp' with ⟨p, hp, rfl⟩
        rw [hN_eq, ← embedG_emptyM ℝ hH, ← embedG_singM ℝ hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_domM hκ_inacc hH, embedG_subM ℝ hH] at hdom'
        rw [hR_eq, ← embedG_emptyM ℝ hH, ← embedG_appM_any hκ_inacc hH, embedG_pleIter hκ_inacc hH] at hple'
        obtain ⟨p₁, p₂, hp₁, hp₂, hd1, hd2, hpl1, hpl2, hqall⟩ :=
          hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp hdom' hple'
        refine ⟨j p₁, j p₂, (embedG_mem_iff ℝ hH).mpr hp₁, (embedG_mem_iff ℝ hH).mpr hp₂,
          by rw [hN_eq, ← embedG_emptyM ℝ hH, ← embedG_singM ℝ hH, ← embedG_appM_any hκ_inacc hH, ← embedG_domM hκ_inacc hH]; exact (embedG_subM ℝ hH).mpr hd1,
          by rw [hN_eq, ← embedG_emptyM ℝ hH, ← embedG_singM ℝ hH, ← embedG_appM_any hκ_inacc hH, ← embedG_domM hκ_inacc hH]; exact (embedG_subM ℝ hH).mpr hd2,
          (embedG_pleIter hκ_inacc hH).mpr hpl1, (embedG_pleIter hκ_inacc hH).mpr hpl2, fun ξ' ζ' hξ' hζ' hlt => ?_⟩
        rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff ℝ hH] at hξ' hζ'
        rcases hξ' with ⟨ξ, hξ, rfl⟩; rcases hζ' with ⟨ζ, hζ, rfl⟩
        obtain ⟨q₁, q₂, hq₁, hq₂, hqd1, hqd2, hqD1, hqD2, hr11, hr12, hr21, hr22⟩ :=
          hqall ξ ζ hξ hζ ((embedG_mem_iff ℝ hH).mp hlt)
        refine ⟨j q₁, j q₂, (embedG_mem_iff ℝ hH).mpr hq₁, (embedG_mem_iff ℝ hH).mpr hq₂,
          by rw [hN_eq, ← embedG_pairM ℝ hH, ← embedG_appM_any hκ_inacc hH, ← embedG_domM hκ_inacc hH]; exact (embedG_subM ℝ hH).mpr hqd1,
          by rw [hN_eq, ← embedG_pairM ℝ hH, ← embedG_appM_any hκ_inacc hH, ← embedG_domM hκ_inacc hH]; exact (embedG_subM ℝ hH).mpr hqd2,
          by rw [hD_eq, hE1_eq, hTh_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr hqD1,
          by rw [hD_eq, hE2_eq, hTh_eq, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr hqD2,
          ?_, ?_, ?_, ?_⟩
        · rw [hN_eq, hH_eq, ← embedG_emptyM ℝ hH, ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
              ← embedG_restrictSet hκ_inacc hH (hpf_pairs (hPβ_pf q₁ hq₁)),
              ← embedG_pushCond hκ_inacc hH (hpf_pairs (hPβ_pf p₁ hp₁))]; exact congrArg j hr11
        · rw [hN_eq, hH_eq, ← embedG_emptyM ℝ hH, ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
              ← embedG_restrictSet hκ_inacc hH (hpf_pairs (hPβ_pf q₁ hq₁)),
              ← embedG_pushCond hκ_inacc hH (hpf_pairs (hPβ_pf p₂ hp₂))]; exact congrArg j hr12
        · rw [hN_eq, hH_eq, ← embedG_emptyM ℝ hH, ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
              ← embedG_restrictSet hκ_inacc hH (hpf_pairs (hPβ_pf q₂ hq₂)),
              ← embedG_pushCond hκ_inacc hH (hpf_pairs (hPβ_pf p₂ hp₂))]; exact congrArg j hr21
        · rw [hN_eq, hH_eq, ← embedG_emptyM ℝ hH, ← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
              ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
              ← embedG_restrictSet hκ_inacc hH (hpf_pairs (hPβ_pf q₂ hq₂)),
              ← embedG_pushCond hκ_inacc hH (hpf_pairs (hPβ_pf p₁ hp₁))]; exact congrArg j hr22
    · -- Coordinate characterization of `iterPseq (j Q) ⬝ₘ i'`:
      rw [← embedG_succOrdM ℝ hH, mem_embedG_iff ℝ hH] at hi'
      rcases hi' with ⟨i, hi, rfl⟩
      have hiκ : i ∈ₘ κ := by
        rcases mem_succOrdM.mp hi with rfl | hlt
        · exact hα
        · exact hκ_inacc.1.1.1.1.1 α hα i hlt
      rw [hjPseq, hjEseq, hjDseq, ← embedG_appM_any hκ_inacc hH, ← embedG_finPartFunsM hκ_inacc hH hiκ]
      constructor
      · intro hp'
        rcases (mem_embedG_iff ℝ hH p' _).mp hp' with ⟨p, hp, rfl⟩
        have hsp := (hQ.1.2.2.2.2.2 i hi p).mp hp
        refine ⟨(embedG_mem_iff ℝ hH).mpr hsp.1, fun β' hβ' => ?_⟩
        rw [← embedG_domM hκ_inacc hH, mem_embedG_iff ℝ hH] at hβ'
        rcases hβ' with ⟨β, hβ, rfl⟩
        have hβi : β ∈ₘ i := domM_sub_of_finPartFunsM hsp.1 β hβ
        have hβα : β ∈ₘ α := by
          rcases mem_succOrdM.mp hi with rfl | hlt
          · exact hβi
          · exact hQ.1.1.1 i hlt β hβi
        have hc := hsp.2 β hβ
        rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH]
        refine ⟨fun he0' => ?_, fun he1' => ?_⟩
        · rw [← embedG_emptyM ℝ hH] at he0'
          rw [← embedG_cohenCondsM hκ_inacc hH]; exact (embedG_mem_iff ℝ hH).mpr (hc.1 ((embedG_inj ℝ hH).mp he0'))
        · rw [← embedG_natToM hκ_inacc hH 1] at he1'
          have he1 : (iterEseq Q ⬝ₘ β) = natToM M 1 := (embedG_inj ℝ hH).mp he1'
          have hv := hc.2 he1
          have hpk := hj_sb_pack β hβα he1
          set data := iterDseq Q ⬝ₘ β
          dsimp only [ValidSBCoordM]
          rw [hpk, sbD_pack, sbE1_pack, sbE2_pack, sbTheta_pack, sbN_pack, sbH_pack, sbR_pack,
              ← embedG_appM_any hκ_inacc hH]
          refine ⟨by rw [← embedG_sbCondsM hκ_inacc hH]; exact (embedG_mem_iff ℝ hH).mpr hv.1,
            fun ξ' hξ' => ?_, fun ξ' ζ' hξ' hζ' hlt => ?_⟩
          · rcases (mem_embedG_iff ℝ hH ξ' _).mp hξ' with ⟨ξ, hξ, rfl⟩
            rw [← embedG_appM_any hκ_inacc hH, ← embedG_restrictSet hκ_inacc hH (hpf_pairs hsp.1),
                embedG_pleIter hκ_inacc hH]
            exact hv.2.1 ξ hξ
          · rcases (mem_embedG_iff ℝ hH ξ' _).mp hξ' with ⟨ξ, hξ, rfl⟩
            rcases (mem_embedG_iff ℝ hH ζ' _).mp hζ' with ⟨ζ, hζ, rfl⟩
            obtain ⟨q, q', hq, hq', hqd, hqd', hpl, hD1, hD2, hr1, hr2⟩ := hv.2.2 ξ ζ hξ hζ ((embedG_mem_iff ℝ hH).mp hlt)
            have hqpf := ((hQ.1.2.2.2.2.2 β (mem_succOrdM.mpr (Or.inr hβα)) q).mp hq).1
            have hq'pf := ((hQ.1.2.2.2.2.2 β (mem_succOrdM.mpr (Or.inr hβα)) q').mp hq').1
            refine ⟨j q, j q', (embedG_mem_iff ℝ hH).mpr hq, (embedG_mem_iff ℝ hH).mpr hq',
              by rw [← embedG_domM hκ_inacc hH, ← embedG_pairM ℝ hH, ← embedG_appM_any hκ_inacc hH]; exact (embedG_subM ℝ hH).mpr hqd,
              by rw [← embedG_domM hκ_inacc hH, ← embedG_pairM ℝ hH, ← embedG_appM_any hκ_inacc hH]; exact (embedG_subM ℝ hH).mpr hqd',
              by rw [← embedG_restrictSet hκ_inacc hH (hpf_pairs hsp.1)]; exact (embedG_pleIter hκ_inacc hH).mpr hpl,
              hD1.imp (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr h')
                (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr h'),
              hD2.imp (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr h')
                (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH]; exact (embedG_mem_iff ℝ hH).mpr h'),
              ?_, ?_⟩
            · rw [← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
                  ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hq'pf),
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hqpf),
                  ← embedG_pushCond hκ_inacc hH (hpf_pairs (restrictSet_mem_finPartFunsM hqpf))]; exact congrArg j hr1
            · rw [← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
                  ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hq'pf),
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hqpf),
                  ← embedG_pushCond hκ_inacc hH (hpf_pairs (restrictSet_mem_finPartFunsM hqpf))]; exact congrArg j hr2
      · rintro ⟨hpf', hcoords'⟩
        rcases (mem_embedG_iff ℝ hH p' _).mp hpf' with ⟨p, hpf, rfl⟩
        refine (embedG_mem_iff ℝ hH).mpr ((hQ.1.2.2.2.2.2 i hi p).mpr ⟨hpf, fun β hβ => ?_⟩)
        have hβi : β ∈ₘ i := domM_sub_of_finPartFunsM hpf β hβ
        have hβα : β ∈ₘ α := by
          rcases mem_succOrdM.mp hi with rfl | hlt
          · exact hβi
          · exact hQ.1.1.1 i hlt β hβi
        have hc' := hcoords' (j β) (by rw [← embedG_domM hκ_inacc hH]; exact (embedG_mem_iff ℝ hH).mpr hβ)
        rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
            ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH] at hc'
        refine ⟨fun he0 => ?_, fun he1 => ?_⟩
        · have h1 := hc'.1 (he0 ▸ embedG_emptyM ℝ hH)
          rw [← embedG_cohenCondsM hκ_inacc hH] at h1; exact (embedG_mem_iff ℝ hH).mp h1
        · have hv' := hc'.2 (he1 ▸ embedG_natToM hκ_inacc hH 1)
          have hpk := hj_sb_pack β hβα he1
          set data := iterDseq Q ⬝ₘ β
          dsimp only [ValidSBCoordM] at hv' ⊢
          rw [hpk, sbD_pack, sbE1_pack, sbE2_pack, sbTheta_pack, sbN_pack, sbH_pack, sbR_pack,
              ← embedG_appM_any hκ_inacc hH] at hv'
          refine ⟨by have h1 := hv'.1; rw [← embedG_sbCondsM hκ_inacc hH] at h1; exact (embedG_mem_iff ℝ hH).mp h1,
            fun ξ hξ => ?_, fun ξ ζ hξ hζ hlt => ?_⟩
          · have h1 := hv'.2.1 (j ξ) ((embedG_mem_iff ℝ hH).mpr hξ)
            rwa [← embedG_appM_any hκ_inacc hH, ← embedG_restrictSet hκ_inacc hH (hpf_pairs hpf),
                 embedG_pleIter hκ_inacc hH] at h1
          · obtain ⟨q', q'', hq', hq'', hqd', hqd'', hpl', hD1', hD2', hr1', hr2'⟩ :=
              hv'.2.2 (j ξ) (j ζ) ((embedG_mem_iff ℝ hH).mpr hξ) ((embedG_mem_iff ℝ hH).mpr hζ) ((embedG_mem_iff ℝ hH).mpr hlt)
            rcases (mem_embedG_iff ℝ hH q' _).mp hq' with ⟨q, hq, rfl⟩
            rcases (mem_embedG_iff ℝ hH q'' _).mp hq'' with ⟨q₂, hq₂, rfl⟩
            have hqpf := ((hQ.1.2.2.2.2.2 β (mem_succOrdM.mpr (Or.inr hβα)) q).mp hq).1
            have hq₂pf := ((hQ.1.2.2.2.2.2 β (mem_succOrdM.mpr (Or.inr hβα)) q₂).mp hq₂).1
            refine ⟨q, q₂, hq, hq₂,
              by rw [← embedG_domM hκ_inacc hH, ← embedG_pairM ℝ hH, ← embedG_appM_any hκ_inacc hH, embedG_subM ℝ hH] at hqd'; exact hqd',
              by rw [← embedG_domM hκ_inacc hH, ← embedG_pairM ℝ hH, ← embedG_appM_any hκ_inacc hH, embedG_subM ℝ hH] at hqd''; exact hqd'',
              by rw [← embedG_restrictSet hκ_inacc hH (hpf_pairs hpf), embedG_pleIter hκ_inacc hH] at hpl'; exact hpl',
              hD1'.imp (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, embedG_mem_iff ℝ hH] at h'; exact h')
                (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, embedG_mem_iff ℝ hH] at h'; exact h'),
              hD2'.imp (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, embedG_mem_iff ℝ hH] at h'; exact h')
                (fun h' => by rw [← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, ← embedG_opairM ℝ hH, embedG_mem_iff ℝ hH] at h'; exact h'),
              ?_, ?_⟩
            · rw [← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
                  ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hq₂pf),
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hqpf),
                  ← embedG_pushCond hκ_inacc hH (hpf_pairs (restrictSet_mem_finPartFunsM hqpf))] at hr1'
              exact (embedG_inj ℝ hH).mp hr1'
            · rw [← embedG_singM ℝ hH, ← embedG_singM ℝ hH, ← embedG_opairM ℝ hH,
                  ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH, ← embedG_appM_any hκ_inacc hH,
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hq₂pf),
                  ← embedG_restrictSet hκ_inacc hH (hpf_pairs hqpf),
                  ← embedG_pushCond hκ_inacc hH (hpf_pairs (restrictSet_mem_finPartFunsM hqpf))] at hr2'
              exact (embedG_inj ℝ hH).mp hr2'
  -- Verify remaining cleanliness fields of `IsCleanShelahIterM (j α) (j Q)`:
  refine ⟨hSh, fun r' hr' => ?_, fun β' hβ' => ?_, fun r' hr' => ?_, fun β' hβ' he0' => ?_, fun β' hβ' he1' => ?_, ?_⟩
  · rw [hjPseq] at hr' ⊢
    rcases (mem_embedG_iff ℝ hH r' _).mp hr' with ⟨r, hr, rfl⟩
    rcases hQ.2.1 r hr with ⟨i, hi, rfl⟩
    exact ⟨j i, (embedG_succOrdM ℝ hH α) ▸ (embedG_mem_iff ℝ hH).mpr hi,
      by rw [embedG_opairM ℝ hH, embedG_appM_any hκ_inacc hH]⟩
  · rcases (mem_embedG_iff ℝ hH β' α).mp hβ' with ⟨β, hβ, rfl⟩
    rw [hjDseq, ← embedG_appM_any hκ_inacc hH, ← embedG_opairM ℝ hH]
    exact (embedG_mem_iff ℝ hH).mpr (hQ.2.2.1 β hβ)
  · rw [hjDseq] at hr' ⊢
    rcases (mem_embedG_iff ℝ hH r' _).mp hr' with ⟨r, hr, rfl⟩
    rcases hQ.2.2.2.1 r hr with ⟨β, hβ, rfl⟩
    exact ⟨j β, (embedG_mem_iff ℝ hH).mpr hβ, by rw [embedG_opairM ℝ hH, embedG_appM_any hκ_inacc hH]⟩
  · rcases (mem_embedG_iff ℝ hH β' α).mp hβ' with ⟨β, hβ, rfl⟩
    rw [hjEseq, ← embedG_appM_any hκ_inacc hH, ← embedG_emptyM ℝ hH] at he0'
    rw [hjDseq, ← embedG_appM_any hκ_inacc hH, ← embedG_emptyM ℝ hH]
    exact congrArg j (hQ.2.2.2.2.1 β hβ ((embedG_inj ℝ hH).mp he0'))
  · rcases (mem_embedG_iff ℝ hH β' α).mp hβ' with ⟨β, hβ, rfl⟩
    rw [hjEseq, ← embedG_appM_any hκ_inacc hH, ← embedG_natToM hκ_inacc hH 1] at he1'
    have he1 : (iterEseq Q ⬝ₘ β) = natToM M 1 := (embedG_inj ℝ hH).mp he1'
    have hcl := hQ.2.2.2.2.2.1 β hβ he1
    have hβκ : β ∈ₘ κ := hκ_inacc.1.1.1.1.1 α hα β hβ
    have hβ_lt : CardLtM β κ := cardLtM_of_mem_cardinal hκ_inacc.1.1 hβκ
    have hprodβ_lt : CardLtM (prodM β β) κ := by
      let μ := cardM β ∪ₘ omegaM M
      have hcβ : cardM β ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hβ_lt
      have hμκ : μ ∈ₘ κ := by
        rcases ord_union_eq_max (cardM_isCardinal β).1 omegaM_isOrdinal with h | h <;> show (cardM β ∪ₘ omegaM M) ∈ₘ κ <;> rw [h]
        · exact hcβ
        · exact hκ_inacc.2.1
      have hμ_inf : IsInfCardinalM (cardM μ) := ⟨cardM_isCardinal μ, by
        rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inr hz))⟩
      have h1 : CardLeM β (cardM μ) := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq β)))
        (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl hz))
          (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ))))
      exact cardLtM_of_le_cardLtM hκ_inacc.1.1 (cardLeM_trans (cardLeM_prod hμ_inf h1 h1)
        (cardLeM_of_cardEqM (cardM_cardEq μ))) (cardLtM_of_mem_cardinal hκ_inacc.1.1 hμκ)
    rw [hjDseq, ← embedG_appM_any hκ_inacc hH]
    have hpk := hj_sb_pack β hβ he1
    set data := iterDseq Q ⬝ₘ β
    refine ⟨?_, ?_, fun u' hu' => ?_⟩
    · rw [hpk, sbH_pack, ← embedG_subLe2M_omega1 hκ_inacc hH, ← embedG_prodM ℝ hH, ← embedG_prodM ℝ hH,
          ← embedG_powersetM_of_cardLt hκ_inacc hH hprodβ_lt, ← embedG_prodM ℝ hH]
      exact (embedG_subM ℝ hH).mpr hcl.1
    · rw [hpk]; simp only [sbD_pack, sbE1_pack, sbE2_pack, sbTheta_pack, sbN_pack, sbH_pack, sbR_pack]
    · rw [← embedG_subLe2M_omega1 hκ_inacc hH, mem_embedG_iff ℝ hH] at hu'
      rcases hu' with ⟨u, hu, rfl⟩
      rw [hpk, sbN_pack, ← embedG_appM_any hκ_inacc hH, ← embedG_succCardM_omegaM hκ_inacc hH]
      exact (embedG_cardLeM_of_cardLt hκ_inacc hH (cardLtM_of_le_cardLtM hκ_inacc.1.1 (hcl.2.2 u hu)
        (cardLtM_of_mem_cardinal hκ_inacc.1.1 hω₁_lt))).mpr (hcl.2.2 u hu)
  · rw [hjPseq, hjEseq, hjDseq]; exact hjQ_pack

/-! ### 2. Generic Length-`κ₁` Iteration `Q_κ` in `M₁` -/

/-- Any unbounded subset `S ⊆ lam` of a regular cardinal `lam` satisfies `CardEqM S lam`. -/
lemma cardEqM_of_unb_regular {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] {lam S : N}
    (hreg : IsRegularCardM lam) (hsub : S ⊆ₘ lam)
    (hunb : ∀ γ : N, γ ∈ₘ lam → ∃ β : N, β ∈ₘ S ∧ γ ∈ₘ β) :
    CardEqM S lam := by
  have hle1 : CardLeM S lam := cardLeM_of_subM hsub
  have hle2 : CardLeM lam S := by
    by_contra hnot
    have hlt : CardLtM S lam := by
      rcases ord_trichotomy (cardM_isCardinal S).1 hreg.1.1.1 with hl | he | hg
      · exact cardM_lt_iff.mp (by rw [cardM_eq_self hreg.1.1]; exact hl)
      · exact (hnot (cardLeM_of_cardEqM (he ▸ cardM_cardEq S))).elim
      · exact (hnot (cardLeM_trans (cardLeM_of_subM ((cardM_isCardinal S).1.1 _ hg))
          (cardLeM_of_cardEqM (cardM_cardEq S)))).elim
    have hcS_lt : cardM S ∈ₘ lam := by
      have h1 := cardM_lt_iff.mpr hlt; rwa [cardM_eq_self hreg.1.1] at h1
    obtain ⟨e, he_bij⟩ := cardM_cardEq S
    have he_lam : IsFuncM e (cardM S) lam := isFuncM_cod_mono he_bij.1.1 hsub
    obtain ⟨δ, hδlam, hδbd⟩ := hreg.2 (cardM S) e hcS_lt he_lam
    obtain ⟨β, hβS, hδβ⟩ := hunb δ hδlam
    obtain ⟨i, hi, heq⟩ := he_bij.2 β hβS
    exact mem_irreflM δ ((isOrdinalM_mem hreg.1.1.1 hδlam).1 β (heq ▸ hδbd i hi) δ hδβ)
  exact cardLeM_antisymm hle1 hle2

/-- The generic filter `H` viewed as an internal set `H_M₁ : M₁`. -/
noncomputable def HSetM1 : M₁ := mkExt ℝ hH ⟨Gdot ℝ, isPName_Gdot ℝ⟩

lemma mem_HSetM1_iff (r' : M₁) : r' ∈ₘ HSetM1 hκ_inacc hH ↔ ∃ r : M, r ∈ H ∧ r' = j r := by
  dsimp only [HSetM1]; exact mem_Gdot_iff ℝ hH r'

/-- **Step-1 Generic Iteration Assembly (`prelimExt_generic_iter`)**:
in `M₁ = ForcingExt (prelimPoset hκ_inacc) hH`, the generic filter `H_M₁` glues via
`iter_union_chain` into a clean length-`κ₁` Shelah iteration `Q_κ` such that:
1. `IsCleanShelahIterM (j κ) Q_κ`,
2. `mkIterPoset hQ_κ.1 ...` satisfies the `ω₁`-chain condition (`shelahIter_ccc`),
3. `j κ` is a regular cardinal `> succCardM (omegaM M₁)`,
4. `C_cohen := {β ∈ j κ : (iterEseq Q_κ ⬝ₘ β) = emptyM M₁}` satisfies `CardEqM C_cohen (j κ)`,
5. `u ∈ iterPseq Q_κ ⬝ₘ j κ ↔ ∃ r ∈ H, u ∈ j (iterPseq (sndM r) ⬝ₘ fstM r)`. -/
theorem prelimExt_generic_iter [Countable M] :
    ∃ Qκ : M₁,
      ∃ hQκ : IsCleanShelahIterM (j κ) Qκ,
        (∀ r : M, r ∈ H → plePrelim (opairM (j κ) Qκ) (j r)) ∧
        IsKappaCCM (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) (succCardM (omegaM M₁)) ∧
        IsRegularCardM (j κ) ∧
        succCardM (omegaM M₁) ∈ₘ j κ ∧
        CardEqM (sepM (j κ) (Def1.comp_fn (DefFn2.fix_left defFn2_appM (iterEseq Qκ)) (Def1.eq_const (emptyM M₁)))) (j κ) ∧
        (∀ u : M₁, u ∈ₘ (iterPseq Qκ ⬝ₘ j κ) ↔
          ∃ r : M, r ∈ H ∧ u ∈ₘ j (iterPseq (sndM r) ⬝ₘ fstM r)) := by
  set R := prelimPoset hκ_inacc
  set HM₁ := HSetM1 hκ_inacc hH
  have hcl := prelimPoset_kappaClosed hκ_inacc
  have hH_ne : ∃ r' : M₁, r' ∈ₘ HM₁ := ⟨j R.one, (mem_HSetM1_iff hκ_inacc hH _).mpr ⟨R.one, hH.one_mem, rfl⟩⟩
  have hH_cl : ∀ r' : M₁, r' ∈ₘ HM₁ → ∃ α' Q' : M₁, r' = opairM α' Q' ∧ IsCleanShelahIterM α' Q' := fun r' hr' => by
    rcases (mem_HSetM1_iff hκ_inacc hH r').mp hr' with ⟨r, hrH, rfl⟩
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r hrH) with ⟨α, Q, rfl, hακ, hQ⟩
    exact ⟨j α, j Q, embedG_opairM R hH α Q, embedG_isCleanShelahIterM hκ_inacc hH hακ hQ⟩
  have hH_ch : ∀ r₁' r₂' : M₁, r₁' ∈ₘ HM₁ → r₂' ∈ₘ HM₁ → plePrelim r₁' r₂' ∨ plePrelim r₂' r₁' := fun r₁' r₂' h1 h2 => by
    rcases (mem_HSetM1_iff hκ_inacc hH r₁').mp h1 with ⟨r₁, hr₁, rfl⟩
    rcases (mem_HSetM1_iff hκ_inacc hH r₂').mp h2 with ⟨r₂, hr₂, rfl⟩
    obtain ⟨r₃, hr₃H, h31, h32⟩ := hH.compat hr₁ hr₂
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r₁ hr₁) with ⟨α₁, Q₁, rfl, _, hQ₁⟩
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r₂ hr₂) with ⟨α₂, Q₂, rfl, _, hQ₂⟩
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r₃ hr₃H) with ⟨α₃, Q₃, rfl, _, hQ₃⟩
    have hcomp := plePrelim_comparable_of_compat hQ₁ hQ₂ hQ₃
      ((ple_prelimPoset_iff hκ_inacc).mp h31).2.2 ((ple_prelimPoset_iff hκ_inacc).mp h32).2.2
    have hlift : ∀ αa Qa αb Qb : M, IsCleanShelahIterM αa Qa → IsCleanShelahIterM αb Qb →
        plePrelim (opairM αb Qb) (opairM αa Qa) → plePrelim (j (opairM αb Qb)) (j (opairM αa Qa)) :=
      fun αa Qa αb Qb hQa hQb hle => by
        rw [embedG_opairM R hH, embedG_opairM R hH]
        have hQa_pk : j Qa = packIter (j (iterPseq Qa)) (j (iterEseq Qa)) (j (iterDseq Qa)) := by
          conv_lhs => rw [hQa.2.2.2.2.2.2]
          dsimp only [packIter]; rw [embedG_opairM R hH, embedG_opairM R hH]
        have hQb_pk : j Qb = packIter (j (iterPseq Qb)) (j (iterEseq Qb)) (j (iterDseq Qb)) := by
          conv_lhs => rw [hQb.2.2.2.2.2.2]
          dsimp only [packIter]; rw [embedG_opairM R hH, embedG_opairM R hH]
        dsimp only [plePrelim] at hle ⊢
        rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM] at hle ⊢
        rw [hQa_pk, hQb_pk, iterPseq_pack, iterPseq_pack, iterEseq_pack, iterEseq_pack, iterDseq_pack, iterDseq_pack]
        exact ⟨(embedG_subM R hH).mpr hle.1, (embedG_subM R hH).mpr hle.2.1,
               (embedG_subM R hH).mpr hle.2.2.1, (embedG_subM R hH).mpr hle.2.2.2⟩
    rcases hcomp with h | h
    · exact Or.inr (hlift α₁ Q₁ α₂ Q₂ hQ₁ hQ₂ h)
    · exact Or.inl (hlift α₂ Q₂ α₁ Q₁ hQ₂ hQ₁ h)
  have hlen_eq : sUnionM (imageM HM₁ defFn1_fstM) = j κ := by
    apply extM; intro γ'
    rw [mem_sUnionM, mem_embedG_iff R hH]
    constructor
    · rintro ⟨α', hα', hγα⟩
      rcases (mem_imageM defFn1_fstM).mp hα' with ⟨r', hr', rfl⟩
      rcases (mem_HSetM1_iff hκ_inacc hH r').mp hr' with ⟨r, hrH, rfl⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r hrH) with ⟨α, Q, rfl, hακ, _⟩
      rw [embedG_opairM R hH, fstM_opairM, mem_embedG_iff R hH] at hγα
      rcases hγα with ⟨γ, hγα, rfl⟩
      exact ⟨γ, hκ_inacc.1.1.1.1.1 α hακ γ hγα, rfl⟩
    · rintro ⟨γ, hγκ, rfl⟩
      have hD_def : Def1 M (fun r => γ ∈ₘ fstM r) := Def1.comp_fn defFn1_fstM (Def1.const_mem γ)
      set Dγ := sepM R.P hD_def
      have hD_dense : IsDenseM R Dγ := ⟨sepM_sub hD_def, fun r hr => by
        obtain ⟨r', hr'P, hle, hγr'⟩ := prelimPoset_dense_ge_ord hκ_inacc hγκ hr
        exact ⟨r', (mem_sepM hD_def).mpr ⟨hr'P, hγr'⟩, hle⟩⟩
      obtain ⟨r, hrH, hrD⟩ := hH.generic Dγ hD_dense
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r hrH) with ⟨α, Q, rfl, _, _⟩
      have hγα : γ ∈ₘ α := by simpa [fstM_opairM] using ((mem_sepM hD_def).mp hrD).2
      exact ⟨j α, (mem_imageM defFn1_fstM).mpr ⟨j (opairM α Q), (mem_HSetM1_iff hκ_inacc hH _).mpr ⟨opairM α Q, hrH, rfl⟩,
        by rw [embedG_opairM R hH, fstM_opairM]⟩, (embedG_mem_iff R hH).mpr hγα⟩
  obtain ⟨Qκ, hQκ_raw, hQκ_ge⟩ := iter_union_chain hH_ne hH_cl hH_ch
  rw [hlen_eq] at hQκ_raw hQκ_ge
  have hκ₁_card : IsCardinalM (j κ) := kappaClosed_preserves_cardinals_le R hH hcl hκ_inacc.1.1.1 (subM_refl κ)
  have hκ₁_inf : IsInfCardinalM (j κ) := ⟨hκ₁_card, (embedG_omegaM R hH) ▸ (embedG_subM R hH).mpr hκ_inacc.1.1.2⟩
  have hκ₁_reg : IsRegularCardM (j κ) := ⟨hκ₁_inf, fun γ' f' hγ' hf' => by
    rcases (mem_embedG_iff R hH γ' κ).mp hγ' with ⟨γ, hγκ, rfl⟩
    obtain ⟨g, hg_fn, rfl⟩ := kappaClosed_no_new_seq R hH hcl (isOrdinalM_mem hκ_inacc.1.1.1.1 hγκ) hγκ hf'
    obtain ⟨δ, hδκ, hδbd⟩ := hκ_inacc.1.2 γ g hγκ hg_fn
    refine ⟨j δ, (embedG_mem_iff R hH).mpr hδκ, fun α' hα' => ?_⟩
    rcases (mem_embedG_iff R hH α' γ).mp hα' with ⟨α, hαγ, rfl⟩
    rw [← embedG_appM_any hκ_inacc hH]; exact (embedG_mem_iff R hH).mpr (hδbd α hαγ)⟩
  have hω₁_lt_κ₁ : succCardM (omegaM M₁) ∈ₘ j κ := by
    rw [← embedG_succCardM_omegaM hκ_inacc hH, embedG_mem_iff R hH]
    have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
    rcases ord_trichotomy hω₁_spec.1.1 hκ_inacc.1.1.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpow_lt : CardLtM (powersetM (omegaM M)) κ := hκ_inacc.2.2 _ hκ_inacc.2.1
      have hω_in_cP : omegaM M ∈ₘ cardM (powersetM (omegaM M)) := by
        have := cardM_lt_iff.mpr (cardLtM_powerset (omegaM M)); rwa [cardM_eq_self omegaM_isCardinal] at this
      have hcP_lt_κ : cardM (powersetM (omegaM M)) ∈ₘ κ := by rw [← cardM_eq_self hκ_inacc.1.1.1]; exact cardM_lt_iff.mpr hpow_lt
      rw [← heq] at hcP_lt_κ
      exact mem_irreflM _ (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) _ hω_in_cP)
    · exfalso; exact mem_irreflM _ (hω₁_spec.2.2.2 κ hgt hκ_inacc.1.1.1 _ hκ_inacc.2.1)
  set C_cohen := sepM (j κ) (Def1.comp_fn (DefFn2.fix_left defFn2_appM (iterEseq Qκ)) (Def1.eq_const (emptyM M₁)))
  have hC_unb : ∀ γ' : M₁, γ' ∈ₘ j κ → ∃ β' : M₁, β' ∈ₘ C_cohen ∧ γ' ∈ₘ β' := fun γ' hγ' => by
    rcases (mem_embedG_iff R hH γ' κ).mp hγ' with ⟨γ, hγκ, rfl⟩
    have hDc_def : Def1 M (fun r => ∃ β : M, β ∈ₘ fstM r ∧ γ ∈ₘ β ∧ (iterEseq (sndM r) ⬝ₘ β) = emptyM M) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          fstM (xs 0) = xs 2 ∧ xs 1 ∈ₘ xs 2 ∧ γ ∈ₘ xs 1 ∧ iterEseq (sndM (xs 0)) = xs 3 ∧ (xs 3 ⬝ₘ xs 1) = emptyM M) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((Definable.mem 1 2).and
            (((Def1.const_mem γ).reindex (fun _ : Fin 1 => 1)).and
              ((defFn1_iterEseq_snd.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
                ((Def2.of_def3_third (emptyM M) defFn2_appM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1)))))
      exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs =>
        ⟨fun ⟨β, f, e, h1, h2, h3, h4, h5⟩ => by
           have h1' : fstM (xs 0) = f := h1; have h4' : iterEseq (sndM (xs 0)) = e := h4
           exact ⟨β, h1'.symm ▸ h2, h3, h4'.symm ▸ h5⟩,
         fun ⟨β, h2, h3, h5⟩ => ⟨β, fstM (xs 0), iterEseq (sndM (xs 0)), rfl, h2, h3, rfl, h5⟩⟩
    set Dc := sepM R.P hDc_def
    have hDc_dense : IsDenseM R Dc := ⟨sepM_sub hDc_def, fun r hr => by
      obtain ⟨r', hr'P, hle, β, hβ1, hβ2, hβ3⟩ := prelimPoset_dense_cohen_above hκ_inacc hγκ hr
      exact ⟨r', (mem_sepM hDc_def).mpr ⟨hr'P, β, hβ1, hβ2, hβ3⟩, hle⟩⟩
    obtain ⟨r, hrH, hrD⟩ := hH.generic Dc hDc_dense
    obtain ⟨β, hβr, hγβ, he0⟩ := ((mem_sepM hDc_def).mp hrD).2
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r hrH) with ⟨α, Q, rfl, hακ, hQ⟩
    rw [fstM_opairM] at hβr; rw [sndM_opairM] at he0
    have hge := plePrelim_app (embedG_isCleanShelahIterM hκ_inacc hH hακ hQ) hQκ_raw
      (by rw [← embedG_opairM R hH]; exact hQκ_ge (j (opairM α Q)) ((mem_HSetM1_iff hκ_inacc hH _).mpr ⟨opairM α Q, hrH, rfl⟩))
    have hβκ : β ∈ₘ κ := hκ_inacc.1.1.1.1.1 α hακ β hβr
    have hEQ : iterEseq (j Q) = j (iterEseq Q) := by
      conv_lhs => rw [hQ.2.2.2.2.2.2]
      dsimp only [packIter, iterEseq]; rw [embedG_opairM R hH, embedG_opairM R hH, sndM_opairM, fstM_opairM]
    refine ⟨j β, (mem_sepM _).mpr ⟨(embedG_mem_iff R hH).mpr hβκ, ?_⟩, (embedG_mem_iff R hH).mpr hγβ⟩
    rw [(hge.2.2 (j β) ((embedG_mem_iff R hH).mpr hβr)).1, hEQ, ← embedG_appM_any hκ_inacc hH, he0, embedG_emptyM R hH]
  have hC_cardEq : CardEqM C_cohen (j κ) := cardEqM_of_unb_regular hκ₁_reg (sepM_sub _) hC_unb
  have hPtop_iff : ∀ u : M₁, u ∈ₘ (iterPseq Qκ ⬝ₘ j κ) ↔
      ∃ r : M, r ∈ H ∧ u ∈ₘ j (iterPseq (sndM r) ⬝ₘ fstM r) := fun u => by
    constructor
    · intro hu
      have hpf := ((hQκ_raw.1.2.2.2.2.2 (j κ) (mem_succOrdM.mpr (Or.inl rfl)) u).mp hu).1
      have hdom_fin := domM_isFiniteM_of_finPartFunsM hpf
      have hdom_sub := domM_sub_of_finPartFunsM hpf
      have hbd : ∃ γ : M, γ ∈ₘ κ ∧ domM u ⊆ₘ j γ := by
        have hle_c : cardM (domM u) ∈ₘ j κ := hκ₁_inf.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp hdom_fin)
        obtain ⟨e, he_bij⟩ := cardM_cardEq (domM u)
        obtain ⟨δ', hδ', hδbd⟩ := hκ₁_reg.2 _ e hle_c (isFuncM_cod_mono he_bij.1.1 hdom_sub)
        rcases (mem_embedG_iff R hH δ' κ).mp hδ' with ⟨δ, hδκ, rfl⟩
        refine ⟨δ, hδκ, fun a ha => ?_⟩
        obtain ⟨i, hi, rfl⟩ := he_bij.2 a ha
        exact hδbd i hi
      obtain ⟨γ, hγκ, hdomγ⟩ := hbd
      have hD_def : Def1 M (fun r => γ ∈ₘ fstM r) := Def1.comp_fn defFn1_fstM (Def1.const_mem γ)
      obtain ⟨r, hrH, hrD⟩ := hH.generic (sepM R.P hD_def) ⟨sepM_sub hD_def, fun r₀ hr₀ => by
        obtain ⟨r', hr'P, hle, hγr'⟩ := prelimPoset_dense_ge_ord hκ_inacc hγκ hr₀
        exact ⟨r', (mem_sepM hD_def).mpr ⟨hr'P, hγr'⟩, hle⟩⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r hrH) with ⟨α, Q, rfl, hακ, hQ⟩
      have hγα : γ ∈ₘ α := by simpa [fstM_opairM] using ((mem_sepM hD_def).mp hrD).2
      have hdomα : domM u ⊆ₘ j α := subM_trans hdomγ ((embedG_subM R hH).mpr (hQ.1.1.1 γ hγα))
      have hu_α : u ∈ₘ (iterPseq Qκ ⬝ₘ j α) := by
        have h1 := restrictSet_ord_mem_iter hQκ_raw.1 (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff R hH).mpr hακ)))
          (mem_succOrdM.mpr (Or.inl rfl)) ((embedG_subM R hH).mpr (hκ_inacc.1.1.1.1.1 α hακ)) hu
        rwa [restrictSet_eq_self hpf hdomα] at h1
      have hge := plePrelim_app (embedG_isCleanShelahIterM hκ_inacc hH hακ hQ) hQκ_raw
        (by rw [← embedG_opairM R hH]; exact hQκ_ge (j (opairM α Q)) ((mem_HSetM1_iff hκ_inacc hH _).mpr ⟨opairM α Q, hrH, rfl⟩))
      have hPQ : iterPseq (j Q) = j (iterPseq Q) := by
        conv_lhs => rw [hQ.2.2.2.2.2.2]
        dsimp only [packIter, iterPseq]; rw [embedG_opairM R hH, fstM_opairM]
      refine ⟨opairM α Q, hrH, ?_⟩
      rw [fstM_opairM, sndM_opairM, embedG_appM_any hκ_inacc hH, ← hPQ, ← hge.2.1 (j α) (mem_succOrdM.mpr (Or.inl rfl))]
      exact hu_α
    · rintro ⟨r, hrH, hu⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r hrH) with ⟨α, Q, rfl, hακ, hQ⟩
      rw [fstM_opairM, sndM_opairM] at hu
      have hge := plePrelim_app (embedG_isCleanShelahIterM hκ_inacc hH hακ hQ) hQκ_raw
        (by rw [← embedG_opairM R hH]; exact hQκ_ge (j (opairM α Q)) ((mem_HSetM1_iff hκ_inacc hH _).mpr ⟨opairM α Q, hrH, rfl⟩))
      have hPQ : iterPseq (j Q) = j (iterPseq Q) := by
        conv_lhs => rw [hQ.2.2.2.2.2.2]
        dsimp only [packIter, iterPseq]; rw [embedG_opairM R hH, fstM_opairM]
      rw [embedG_appM_any hκ_inacc hH, ← hPQ, ← hge.2.1 (j α) (mem_succOrdM.mpr (Or.inl rfl))] at hu
      exact iter_sub_mono hQκ_raw.1 (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff R hH).mpr hακ)))
        (mem_succOrdM.mpr (Or.inl rfl)) ((embedG_subM R hH).mpr (hκ_inacc.1.1.1.1.1 α hακ)) hu
  exact ⟨Qκ, hQκ_raw,
    fun r hrH => hQκ_ge (j r) ((mem_HSetM1_iff hκ_inacc hH _).mpr ⟨r, hrH, rfl⟩),
    shelahIter_ccc hQκ_raw.1 (j κ) (mem_succOrdM.mpr (Or.inl rfl)),
    hκ₁_reg, hω₁_lt_κ₁, hC_cardEq, hPtop_iff⟩

end Absoluteness

end Shelah88

end Erdos474
