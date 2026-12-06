/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Fact25Main
public import Erdos474.Model.Collapse

/-!
# `[Sh88]` §2 Preliminary Forcing Poset `prelimPoset κ` (`ℝ`)

Defines the clean Shelah iteration predicate `IsCleanShelahIterM α Q`, proves closure of
`vonNeumannM κ` (`V_κ`) for strongly inaccessible `κ`, proves definability `def2_isCleanShelahIterM`,
and constructs the preliminary forcing poset `prelimPoset κ : ForcingPoset M` of initial segments
`(α, Q)` (`α < κ`) ordered by end-extension `plePrelim`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Strongly Inaccessible Closure of `vonNeumannM κ` (`V_κ`) -/

lemma ord_sub_vonNeumannM {α : M} (hα : IsOrdinalM α) : α ⊆ₘ vonNeumannM α := by
  have hQ : Def1 M (fun γ => γ ⊆ₘ vonNeumannM γ) := by
    have h2 : Definable M (fun xs : Fin 2 → M => vonNeumannM (xs 0) = xs 1 ∧ xs 0 ⊆ₘ xs 1) :=
      defFn1_vonNeumannM.and def2_subM
    exact (Definable.ex h2).iff_of_equiv fun xs =>
      ⟨fun ⟨v, h1, h2⟩ => by have h1' : vonNeumannM (xs 0) = v := h1; dsimp only; rw [h1']; exact h2,
       fun h => ⟨vonNeumannM (xs 0), rfl, h⟩⟩
  refine ord_ind hQ (fun γ hγ ih β hβ => ?_) α hα
  exact (mem_vonNeumannM hγ).mpr ⟨β, hβ, ih β hβ⟩

lemma mem_vonNeumannM_iff_rankM_lt {κ x : M} (hκ : IsLimitOrdM κ) :
    x ∈ₘ vonNeumannM κ ↔ rankM x ∈ₘ κ := by
  rw [mem_vonNeumannM hκ.1]
  constructor
  · rintro ⟨β, hβκ, hxβ⟩
    rcases ord_trichotomy (rankM_isOrdinal x) (isOrdinalM_mem hκ.1 hβκ) with hlt | heq | hgt
    · exact hκ.1.1 β hβκ _ hlt
    · exact heq ▸ hβκ
    · exact (rankM_minimal hgt hxβ).elim
  · intro hrk
    exact ⟨rankM x, hrk, subM_vonNeumannM_rankM x⟩

lemma ord_mem_vonNeumannM {κ α : M} (hκ : IsLimitOrdM κ) (hα : α ∈ₘ κ) :
    α ∈ₘ vonNeumannM κ :=
  (mem_vonNeumannM hκ.1).mpr ⟨α, hα, ord_sub_vonNeumannM (isOrdinalM_mem hκ.1 hα)⟩

lemma emptyM_mem_vonNeumannM {κ : M} (hκ : IsLimitOrdM κ) : emptyM M ∈ₘ vonNeumannM κ := by
  obtain ⟨β, hβ⟩ := hκ.2.1
  exact (mem_vonNeumannM hκ.1).mpr ⟨β, hβ, emptyM_sub _⟩

lemma subM_mem_vonNeumannM {κ x y : M} (hκ : IsLimitOrdM κ)
    (hy : y ∈ₘ vonNeumannM κ) (hxy : x ⊆ₘ y) : x ∈ₘ vonNeumannM κ := by
  rcases (mem_vonNeumannM hκ.1).mp hy with ⟨β, hβ, hyβ⟩
  exact (mem_vonNeumannM hκ.1).mpr ⟨β, hβ, subM_trans hxy hyβ⟩

lemma powersetM_mem_vonNeumannM {κ x : M} (hκ : IsLimitOrdM κ) (hx : x ∈ₘ vonNeumannM κ) :
    powersetM x ∈ₘ vonNeumannM κ := by
  rcases (mem_vonNeumannM hκ.1).mp hx with ⟨β, hβ, hxβ⟩
  obtain ⟨γ, hγκ, hβγ⟩ := hκ.2.2 β hβ
  refine (mem_vonNeumannM hκ.1).mpr ⟨γ, hγκ, fun z hz => ?_⟩
  exact (mem_vonNeumannM (isOrdinalM_mem hκ.1 hγκ)).mpr ⟨β, hβγ, subM_trans (mem_powersetM.mp hz) hxβ⟩

lemma pairM_mem_vonNeumannM {κ x y : M} (hκ : IsLimitOrdM κ)
    (hx : x ∈ₘ vonNeumannM κ) (hy : y ∈ₘ vonNeumannM κ) : pairM x y ∈ₘ vonNeumannM κ := by
  have hx' := (mem_vonNeumannM_iff_rankM_lt hκ).mp hx
  have hy' := (mem_vonNeumannM_iff_rankM_lt hκ).mp hy
  let m := rankM x ∪ₘ rankM y
  have hm_lt : m ∈ₘ κ := by
    rcases ord_union_eq_max (rankM_isOrdinal x) (rankM_isOrdinal y) with h | h
    · show rankM x ∪ₘ rankM y ∈ₘ κ; rw [h]; exact hx'
    · show rankM x ∪ₘ rankM y ∈ₘ κ; rw [h]; exact hy'
  obtain ⟨γ, hγκ, hmγ⟩ := hκ.2.2 m hm_lt
  refine (mem_vonNeumannM hκ.1).mpr ⟨γ, hγκ, fun z hz => ?_⟩
  rcases mem_pairM.mp hz with hzx | hzy
  · rw [hzx]
    have hsub : rankM x ⊆ₘ m := fun a ha => mem_unionM.mpr (Or.inl ha)
    exact (mem_vonNeumannM (isOrdinalM_mem hκ.1 hγκ)).mpr ⟨rankM x, by
      rcases (ord_sub_iff (rankM_isOrdinal x) (isOrdinalM_mem hκ.1 hm_lt)).mp hsub with hl | he
      · exact (isOrdinalM_mem hκ.1 hγκ).1 m hmγ _ hl
      · exact he ▸ hmγ, subM_vonNeumannM_rankM x⟩
  · rw [hzy]
    have hsub : rankM y ⊆ₘ m := fun a ha => mem_unionM.mpr (Or.inr ha)
    exact (mem_vonNeumannM (isOrdinalM_mem hκ.1 hγκ)).mpr ⟨rankM y, by
      rcases (ord_sub_iff (rankM_isOrdinal y) (isOrdinalM_mem hκ.1 hm_lt)).mp hsub with hl | he
      · exact (isOrdinalM_mem hκ.1 hγκ).1 m hmγ _ hl
      · exact he ▸ hmγ, subM_vonNeumannM_rankM y⟩

lemma singM_mem_vonNeumannM {κ x : M} (hκ : IsLimitOrdM κ) (hx : x ∈ₘ vonNeumannM κ) :
    singM x ∈ₘ vonNeumannM κ := pairM_mem_vonNeumannM hκ hx hx

lemma opairM_mem_vonNeumannM {κ x y : M} (hκ : IsLimitOrdM κ)
    (hx : x ∈ₘ vonNeumannM κ) (hy : y ∈ₘ vonNeumannM κ) : opairM x y ∈ₘ vonNeumannM κ :=
  pairM_mem_vonNeumannM hκ (singM_mem_vonNeumannM hκ hx) (pairM_mem_vonNeumannM hκ hx hy)

lemma unionM_mem_vonNeumannM {κ x y : M} (hκ : IsLimitOrdM κ)
    (hx : x ∈ₘ vonNeumannM κ) (hy : y ∈ₘ vonNeumannM κ) : (x ∪ₘ y) ∈ₘ vonNeumannM κ := by
  rcases (mem_vonNeumannM hκ.1).mp hx with ⟨α, hα, hxα⟩
  rcases (mem_vonNeumannM hκ.1).mp hy with ⟨β, hβ, hyβ⟩
  let m := α ∪ₘ β
  have hm : m ∈ₘ κ := by
    rcases ord_union_eq_max (isOrdinalM_mem hκ.1 hα) (isOrdinalM_mem hκ.1 hβ) with h | h
    · show α ∪ₘ β ∈ₘ κ; rw [h]; exact hα
    · show α ∪ₘ β ∈ₘ κ; rw [h]; exact hβ
  have hαm : α ⊆ₘ m := fun z hz => mem_unionM.mpr (Or.inl hz)
  have hβm : β ⊆ₘ m := fun z hz => mem_unionM.mpr (Or.inr hz)
  refine (mem_vonNeumannM hκ.1).mpr ⟨m, hm, fun z hz => ?_⟩
  rcases mem_unionM.mp hz with h1 | h2
  · exact vonNeumannM_mono (isOrdinalM_mem hκ.1 hα) (isOrdinalM_mem hκ.1 hm) hαm z (hxα z h1)
  · exact vonNeumannM_mono (isOrdinalM_mem hκ.1 hβ) (isOrdinalM_mem hκ.1 hm) hβm z (hyβ z h2)

lemma prodM_mem_vonNeumannM {κ x y : M} (hκ : IsLimitOrdM κ)
    (hx : x ∈ₘ vonNeumannM κ) (hy : y ∈ₘ vonNeumannM κ) : prodM x y ∈ₘ vonNeumannM κ := by
  have hu : (x ∪ₘ y) ∈ₘ vonNeumannM κ := unionM_mem_vonNeumannM hκ hx hy
  have hpp : powersetM (powersetM (x ∪ₘ y)) ∈ₘ vonNeumannM κ :=
    powersetM_mem_vonNeumannM hκ (powersetM_mem_vonNeumannM hκ hu)
  refine subM_mem_vonNeumannM hκ hpp fun r hr => ?_
  rcases mem_prodM.mp hr with ⟨a, ha, b, hb, rfl⟩
  exact mem_powersetM.mpr fun s hs => mem_powersetM.mpr fun z hz => by
    rcases mem_pairM.mp hs with rfl | rfl
    · exact mem_unionM.mpr (Or.inl ((mem_singM.mp hz) ▸ ha))
    · rcases mem_pairM.mp hz with rfl | rfl
      · exact mem_unionM.mpr (Or.inl ha)
      · exact mem_unionM.mpr (Or.inr hb)

lemma mem_vonNeumannM_of_sub_cardLt {κ X : M} (hκ_reg : IsRegularCardM κ)
    (hX_sub : X ⊆ₘ vonNeumannM κ) (hX_lt : CardLtM X κ) : X ∈ₘ vonNeumannM κ := by
  have hκ_lim : IsLimitOrdM κ :=
    ⟨hκ_reg.1.1.1, ⟨emptyM M, hκ_reg.1.2 _ (natToM_mem_omegaM 0)⟩,
      fun γ hγ => ⟨succOrdM γ, succOrdM_mem_of_infCardinal hκ_reg.1 hγ, mem_succOrdM.mpr (Or.inl rfl)⟩⟩
  have hc_lt : cardM X ∈ₘ κ := by
    have h1 := cardM_lt_iff.mpr hX_lt
    rwa [cardM_eq_self hκ_reg.1.1] at h1
  obtain ⟨e, he⟩ := cardM_cardEq X
  have hrf_def : DefFn1 M (fun i => rankM (e ⬝ₘ i)) := DefFn1.comp (DefFn2.fix_left defFn2_appM e) defFn1_rankM
  have hrf_ran : ∀ i : M, i ∈ₘ cardM X → rankM (e ⬝ₘ i) ∈ₘ κ := fun i hi =>
    (mem_vonNeumannM_iff_rankM_lt hκ_lim).mp (hX_sub _ (appM_mem he.1.1 hi))
  obtain ⟨δ, hδκ, hδbd⟩ := hκ_reg.2 (cardM X) (mkFuncM (cardM X) hrf_def) hc_lt (isFuncM_mkFuncM hrf_def hrf_ran)
  refine (mem_vonNeumannM hκ_lim.1).mpr ⟨δ, hδκ, fun z hz => ?_⟩
  obtain ⟨i, hi, rfl⟩ := he.2 z hz
  have hrlt : rankM (e ⬝ₘ i) ∈ₘ δ := by
    have := hδbd i hi
    rwa [appM_mkFuncM hrf_def hrf_ran hi] at this
  exact (mem_vonNeumannM (isOrdinalM_mem hκ_lim.1 hδκ)).mpr ⟨rankM (e ⬝ₘ i), hrlt, subM_vonNeumannM_rankM _⟩

lemma vonNeumannM_inacc_basics {κ : M} (hκ_inacc : IsStronglyInaccessibleM κ) :
    IsLimitOrdM κ ∧ omegaM M ∈ₘ vonNeumannM κ ∧ succCardM (omegaM M) ∈ₘ vonNeumannM κ ∧
    cohenCondsM M ∈ₘ vonNeumannM κ ∧ sbCondsM M ∈ₘ vonNeumannM κ ∧ valSpaceM M ∈ₘ vonNeumannM κ := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hκ_inf : IsInfCardinalM κ := hκ_inacc.1.1
  have hκ_lim : IsLimitOrdM κ :=
    ⟨hκ_inf.1.1, ⟨emptyM M, hκ_inf.2 _ (natToM_mem_omegaM 0)⟩,
      fun γ hγ => ⟨succOrdM γ, succOrdM_mem_of_infCardinal hκ_inf hγ, mem_succOrdM.mpr (Or.inl rfl)⟩⟩
  have hω_V : ω ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim hκ_inacc.2.1
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_lt_κ : ω₁ ∈ₘ κ := by
    rcases ord_trichotomy hω₁_spec.1.1 hκ_inf.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpow_lt : CardLtM (powersetM ω) κ := hκ_inacc.2.2 ω hκ_inacc.2.1
      have hω_in_cP : ω ∈ₘ cardM (powersetM ω) := by
        have := cardM_lt_iff.mpr (cardLtM_powerset ω); rwa [cardM_eq_self (omegaM_isCardinal (M := M))] at this
      have hcP_lt_κ : cardM (powersetM ω) ∈ₘ κ := by
        have := cardM_lt_iff.mpr hpow_lt; rwa [cardM_eq_self hκ_inf.1] at this
      rw [← heq] at hcP_lt_κ
      exact mem_irreflM ω (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) ω hω_in_cP)
    · exact (mem_irreflM ω (hω₁_spec.2.2.2 κ hgt hκ_inf.1 ω hκ_inacc.2.1)).elim
  have hω₁_V : ω₁ ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim hω₁_lt_κ
  have h2_V : natToM M 2 ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim (hκ_inf.2 _ (natToM_mem_omegaM 2))
  have hcoh_V : cohenCondsM M ∈ₘ vonNeumannM κ := by
    have hsub : cohenCondsM M ⊆ₘ powersetM (prodM ω (natToM M 2)) := fun s hs => by
      rcases mem_cohenCondsM.mp hs with ⟨n, hn, hfn⟩
      exact mem_powersetM.mpr fun r hr => by
        rcases mem_prodM.mp (hfn.1 r hr) with ⟨i, hi, b, hb, rfl⟩
        exact opairM_mem_prodM.mpr ⟨omegaM_isOrdinal.1 n hn i hi, hb⟩
    exact subM_mem_vonNeumannM hκ_lim (powersetM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hω_V h2_V)) hsub
  have hsb_V : sbCondsM M ∈ₘ vonNeumannM κ :=
    subM_mem_vonNeumannM hκ_lim (powersetM_mem_vonNeumannM hκ_lim hω₁_V)
      fun w hw => mem_powersetM.mpr (mem_sbCondsM.mp hw).1
  exact ⟨hκ_lim, hω_V, hω₁_V, hcoh_V, hsb_V, unionM_mem_vonNeumannM hκ_lim hcoh_V hsb_V⟩

/-! ### 2. Clean Shelah Iteration `IsCleanShelahIterM` and Membership in `V_κ` -/

/-- Clean Shelah iteration `IsCleanShelahIterM α Q`: `IsShelahIterM α Q` with exact functional
domains for `iterPseq Q` and `iterDseq Q` and clean stage data, guaranteeing `Q ∈ vonNeumannM κ`
for every `α ∈ κ`. -/
def IsCleanShelahIterM (α Q : M) : Prop :=
  let Pseq := iterPseq Q
  let eseq := iterEseq Q
  let dataseq := iterDseq Q
  IsShelahIterM α Q ∧
  (∀ r : M, r ∈ₘ Pseq → ∃ j : M, j ∈ₘ succOrdM α ∧ r = opairM j (Pseq ⬝ₘ j)) ∧
  (∀ β : M, β ∈ₘ α → opairM β (dataseq ⬝ₘ β) ∈ₘ dataseq) ∧
  (∀ r : M, r ∈ₘ dataseq → ∃ β : M, β ∈ₘ α ∧ r = opairM β (dataseq ⬝ₘ β)) ∧
  (∀ β : M, β ∈ₘ α → (eseq ⬝ₘ β) = emptyM M → (dataseq ⬝ₘ β) = emptyM M) ∧
  (∀ β : M, β ∈ₘ α → (eseq ⬝ₘ β) = natToM M 1 →
    (sbH (dataseq ⬝ₘ β)) ⊆ₘ prodM (prodM (subLe2M (succCardM (omegaM M))) (subLe2M (succCardM (omegaM M))))
      (powersetM (prodM β β)) ∧
    (dataseq ⬝ₘ β) = packSBData (sbD (dataseq ⬝ₘ β)) (sbE1 (dataseq ⬝ₘ β)) (sbE2 (dataseq ⬝ₘ β))
      (sbTheta (dataseq ⬝ₘ β)) (sbN (dataseq ⬝ₘ β)) (sbH (dataseq ⬝ₘ β)) (sbR (dataseq ⬝ₘ β)) ∧
    (∀ u : M, u ∈ₘ subLe2M (succCardM (omegaM M)) →
      CardLeM (sbN (dataseq ⬝ₘ β) ⬝ₘ u) (succCardM (omegaM M)))) ∧
  Q = packIter Pseq eseq dataseq

lemma cleanShelahIter_mem_vonNeumannM {κ α Q : M} (hκ_inacc : IsStronglyInaccessibleM κ)
    (hα : α ∈ₘ κ) (hQ : IsCleanShelahIterM α Q) : opairM α Q ∈ₘ vonNeumannM κ := by
  obtain ⟨hκ_lim, hω_V, hω₁_V, _, _, hval_V⟩ := vonNeumannM_inacc_basics hκ_inacc
  have hα_V : α ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim hα
  have hsα_lt : succOrdM α ∈ₘ κ := succOrdM_mem_of_infCardinal hκ_inacc.1.1 hα
  have hsα_V : succOrdM α ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim hsα_lt
  have h2_V : natToM M 2 ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim (hκ_inacc.1.1.2 _ (natToM_mem_omegaM 2))
  have h3_V : natToM M 3 ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim (hκ_inacc.1.1.2 _ (natToM_mem_omegaM 3))
  have hsub2_V : subLe2M (succCardM (omegaM M)) ∈ₘ vonNeumannM κ :=
    subM_mem_vonNeumannM hκ_lim (powersetM_mem_vonNeumannM hκ_lim hω₁_V) fun s hs =>
      mem_powersetM.mpr fun z hz => by
        rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · exact (notMem_emptyM z hz).elim
        · exact (mem_singM.mp hz) ▸ ha
        · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
  -- `iterPseq Q ⊆ prodM (succOrdM α) (powersetM (finPartFunsM α))` -> in `V_κ`!
  have hfinPF_V : finPartFunsM α ∈ₘ vonNeumannM κ :=
    subM_mem_vonNeumannM hκ_lim (powersetM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hα_V hval_V))
      fun p hp => mem_powersetM.mpr (mem_finPartFunsM.mp hp).1
  have hPseq_V : iterPseq Q ∈ₘ vonNeumannM κ :=
    subM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hsα_V (powersetM_mem_vonNeumannM hκ_lim hfinPF_V))
      fun r hr => by
        rcases hQ.2.1 r hr with ⟨j, hj, rfl⟩
        refine opairM_mem_prodM.mpr ⟨hj, mem_powersetM.mpr fun p hp => ?_⟩
        have hj_sub : j ⊆ₘ α := by
          rcases mem_succOrdM.mp hj with heq | hlt
          · rw [heq]; exact subM_refl α
          · exact (isOrdinalM_mem hκ_lim.1 hα).1 j hlt
        exact finPartFunsM_mono hj_sub ((hQ.1.2.2.2.2.2 j hj p).mp hp).1
  -- `iterEseq Q ⊆ prodM α 2` -> in `V_κ`!
  have hEseq_V : iterEseq Q ∈ₘ vonNeumannM κ :=
    subM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hα_V h2_V) hQ.1.2.2.2.1.1
  -- `iterDseq Q`: each value `dataseq ⬝ₘ β` (`β ∈ α`) is in `V_κ`, and `|iterDseq Q| ≤ |α| < κ`, so `iterDseq Q ∈ V_κ`!
  have hDseq_sub_V : iterDseq Q ⊆ₘ vonNeumannM κ := fun r hr => by
    rcases hQ.2.2.2.1 r hr with ⟨β, hβα, rfl⟩
    have hβ_lt : β ∈ₘ κ := hκ_lim.1.1 α hα β hβα
    have hβ_V : β ∈ₘ vonNeumannM κ := ord_mem_vonNeumannM hκ_lim hβ_lt
    have hdata_V : (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ := by
      have he_mem : (iterEseq Q ⬝ₘ β) ∈ₘ natToM M 2 := appM_mem hQ.1.2.2.2.1 hβα
      rcases mem_succOrdM.mp he_mem with he1 | he0'
      · have hSB := hQ.1.2.2.2.2.1 β hβα he1
        have hcl := hQ.2.2.2.2.2.1 β hβα he1
        have hPβ_V : (iterPseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          subM_mem_vonNeumannM hκ_lim hfinPF_V fun p hp =>
            finPartFunsM_mono ((isOrdinalM_mem hκ_lim.1 hα).1 β hβα)
              ((hQ.1.2.2.2.2.2 β (mem_succOrdM.mpr (Or.inr hβα)) p).mp hp).1
        have hD_V : sbD (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          subM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hβ_V hβ_V)
            (prodM_mem_vonNeumannM hκ_lim h3_V hPβ_V)) hSB.2.1.1
        have he1_V : sbE1 (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          ord_mem_vonNeumannM hκ_lim (hκ_inacc.1.1.2 _ (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 3) _ hSB.2.2.1))
        have he2_V : sbE2 (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          ord_mem_vonNeumannM hκ_lim (hκ_inacc.1.1.2 _ (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 3) _ hSB.2.2.2.1))
        have hθ_V : sbTheta (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          subM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hω₁_V hβ_V) hSB.2.2.2.2.1.1
        have hN_V : sbN (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          subM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hsub2_V (powersetM_mem_vonNeumannM hκ_lim hβ_V)) hSB.2.2.2.2.2.2.2.1.1
        have hH_V : sbH (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          subM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hsub2_V hsub2_V)
            (powersetM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hβ_V hβ_V))) hcl.1
        have hR_V : sbR (iterDseq Q ⬝ₘ β) ∈ₘ vonNeumannM κ :=
          subM_mem_vonNeumannM hκ_lim (prodM_mem_vonNeumannM hκ_lim hω₁_V hPβ_V) hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
        rw [hcl.2.1]
        exact opairM_mem_vonNeumannM hκ_lim hD_V (opairM_mem_vonNeumannM hκ_lim he1_V
          (opairM_mem_vonNeumannM hκ_lim he2_V (opairM_mem_vonNeumannM hκ_lim hθ_V
            (opairM_mem_vonNeumannM hκ_lim hN_V (opairM_mem_vonNeumannM hκ_lim hH_V hR_V)))))
      · rcases mem_succOrdM.mp he0' with he0 | hno
        · rw [hQ.2.2.2.2.1 β hβα he0]; exact emptyM_mem_vonNeumannM hκ_lim
        · exact (notMem_emptyM _ hno).elim
    exact opairM_mem_vonNeumannM hκ_lim hβ_V hdata_V
  have hDseq_card : CardLtM (iterDseq Q) κ := by
    have hf_ran : ∀ r : M, r ∈ₘ iterDseq Q → fstM r ∈ₘ α := fun r hr => by
      rcases hQ.2.2.2.1 r hr with ⟨β, hβα, rfl⟩; rw [fstM_opairM]; exact hβα
    have hle_α : CardLeM (iterDseq Q) α := ⟨mkFuncM (iterDseq Q) defFn1_fstM, isFuncM_mkFuncM defFn1_fstM hf_ran,
      fun r₁ h1 r₂ h2 heq => by
        rw [appM_mkFuncM defFn1_fstM hf_ran h1, appM_mkFuncM defFn1_fstM hf_ran h2] at heq
        rcases hQ.2.2.2.1 r₁ h1 with ⟨β₁, _, rfl⟩
        rcases hQ.2.2.2.1 r₂ h2 with ⟨β₂, _, rfl⟩
        rw [fstM_opairM, fstM_opairM] at heq; rw [heq]⟩
    have hα_lt : CardLtM α κ := by
      have hc_le : cardM α ⊆ₘ α := by
        have h1 := cardM_isCardinal α
        rcases ord_trichotomy h1.1 (isOrdinalM_mem hκ_lim.1 hα) with hlt | heq | hgt
        · exact (isOrdinalM_mem hκ_lim.1 hα).1 _ hlt
        · rw [heq]; exact subM_refl α
        · exact (h1.2 α hgt (cardEqM_symm (cardM_cardEq α))).elim
      have hc_lt : cardM α ∈ₘ κ := by
        rcases (ord_sub_iff (cardM_isCardinal α).1 (isOrdinalM_mem hκ_lim.1 hα)).mp hc_le with hl | he
        · exact hκ_lim.1.1 α hα _ hl
        · rw [he]; exact hα
      exact cardM_lt_iff.mp (by rwa [cardM_eq_self hκ_inacc.1.1.1])
    have hD_lt : cardM (iterDseq Q) ∈ₘ κ := by
      have h1 : cardM (iterDseq Q) ⊆ₘ cardM α := cardM_le_iff.mpr hle_α
      have h2 : cardM α ∈ₘ κ := by
        have h3 := cardM_lt_iff.mpr hα_lt
        rwa [cardM_eq_self hκ_inacc.1.1.1] at h3
      rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal α).1).mp h1 with hl | he
      · exact hκ_lim.1.1 _ h2 _ hl
      · rw [he]; exact h2
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hκ_inacc.1.1.1]; exact hD_lt)
  have hDseq_V : iterDseq Q ∈ₘ vonNeumannM κ := mem_vonNeumannM_of_sub_cardLt hκ_inacc.1 hDseq_sub_V hDseq_card
  have hQ_V : Q ∈ₘ vonNeumannM κ := by
    rw [hQ.2.2.2.2.2.2]
    exact opairM_mem_vonNeumannM hκ_lim hPseq_V (opairM_mem_vonNeumannM hκ_lim hEseq_V hDseq_V)
  exact opairM_mem_vonNeumannM hκ_lim hα_V hQ_V

/-! ### 3. End-Extension Order `plePrelim`, Empty Iteration, and Definability -/

/-- End-extension order on clean preliminary conditions `r = opairM α Q`: `r₂` is **stronger** than `r₁`. -/
def plePrelim (r₂ r₁ : M) : Prop :=
  fstM r₁ ⊆ₘ fstM r₂ ∧
  iterPseq (sndM r₁) ⊆ₘ iterPseq (sndM r₂) ∧
  iterEseq (sndM r₁) ⊆ₘ iterEseq (sndM r₂) ∧
  iterDseq (sndM r₁) ⊆ₘ iterDseq (sndM r₂)

lemma plePrelim_refl (r : M) : plePrelim r r :=
  ⟨subM_refl _, subM_refl _, subM_refl _, subM_refl _⟩

lemma plePrelim_trans {r₃ r₂ r₁ : M} (h1 : plePrelim r₃ r₂) (h2 : plePrelim r₂ r₁) : plePrelim r₃ r₁ :=
  ⟨subM_trans h2.1 h1.1, subM_trans h2.2.1 h1.2.1, subM_trans h2.2.2.1 h1.2.2.1, subM_trans h2.2.2.2 h1.2.2.2⟩

lemma plePrelim_app {α₁ Q₁ α₂ Q₂ : M}
    (hQ₁ : IsCleanShelahIterM α₁ Q₁) (hQ₂ : IsCleanShelahIterM α₂ Q₂)
    (hle : plePrelim (opairM α₂ Q₂) (opairM α₁ Q₁)) :
    α₁ ⊆ₘ α₂ ∧
    (∀ j : M, j ∈ₘ succOrdM α₁ → (iterPseq Q₂ ⬝ₘ j) = (iterPseq Q₁ ⬝ₘ j)) ∧
    (∀ β : M, β ∈ₘ α₁ → (iterEseq Q₂ ⬝ₘ β) = (iterEseq Q₁ ⬝ₘ β) ∧ (iterDseq Q₂ ⬝ₘ β) = (iterDseq Q₁ ⬝ₘ β)) := by
  rw [plePrelim, fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM] at hle
  refine ⟨hle.1, fun j hj => ?_, fun β hβ => ?_⟩
  · have hj₂ : j ∈ₘ succOrdM α₂ := by
      rcases mem_succOrdM.mp hj with rfl | hlt
      · rcases (ord_sub_iff hQ₁.1.1 hQ₂.1.1).mp hle.1 with hl | he
        · exact mem_succOrdM.mpr (Or.inr hl)
        · exact mem_succOrdM.mpr (Or.inl he)
      · exact mem_succOrdM.mpr (Or.inr (hle.1 j hlt))
    exact (hQ₂.1.2.2.1 j _ hj₂ (hle.2.1 _ (hQ₁.1.2.1 j hj))).symm
  · have hβ₂ : β ∈ₘ α₂ := hle.1 β hβ
    have he := appM_eq_of_mem hQ₂.1.2.2.2.1 (hle.2.2.1 _ (opairM_appM_mem hQ₁.1.2.2.2.1 hβ))
    have hd_mem : opairM β (iterDseq Q₁ ⬝ₘ β) ∈ₘ iterDseq Q₂ := hle.2.2.2 _ (hQ₁.2.2.1 β hβ)
    rcases hQ₂.2.2.2.1 _ hd_mem with ⟨β', _, hbe⟩
    rcases opairM_inj hbe with ⟨rfl, hdeq⟩
    exact ⟨he, hdeq.symm⟩

/-- The canonical length-0 clean Shelah iteration `iterEmpty`. -/
noncomputable def iterEmpty (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  packIter (singM (opairM (emptyM M) (singM (emptyM M)))) (emptyM M) (emptyM M)

lemma iterEmpty_clean : IsCleanShelahIterM (emptyM M) (iterEmpty M) := by
  have hP0_fn : IsFuncM (singM (opairM (emptyM M) (singM (emptyM M)))) (succOrdM (emptyM M)) (singM (singM (emptyM M))) :=
    ⟨fun r hr => by rw [mem_singM.mp hr]; exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), mem_singM.mpr rfl⟩,
     fun j hj => by
       have hj0 : j = emptyM M := (mem_succOrdM.mp hj).resolve_right (notMem_emptyM j)
       rw [hj0]; exact ⟨singM (emptyM M), mem_singM.mpr rfl, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
  have hP0_app : (singM (opairM (emptyM M) (singM (emptyM M))) ⬝ₘ emptyM M) = singM (emptyM M) :=
    appM_eq_of_mem hP0_fn (mem_singM.mpr rfl)
  refine ⟨⟨isOrdinalM_empty, fun j hj => ?_, fun j₁ j₂ hj₁ hm => ?_,
    ⟨fun r hr => (notMem_emptyM r (by simp [iterEmpty] at hr)).elim, fun β hβ => (notMem_emptyM β hβ).elim⟩,
    fun β hβ => (notMem_emptyM β hβ).elim, fun j hj p => ?_⟩,
    fun r hr => ⟨emptyM M, mem_succOrdM.mpr (Or.inl rfl), by
      dsimp only [iterEmpty] at hr ⊢; rw [iterPseq_pack] at hr ⊢; rw [hP0_app]; exact mem_singM.mp hr⟩,
    fun β hβ => (notMem_emptyM β hβ).elim,
    fun r hr => (notMem_emptyM r (by simp [iterEmpty] at hr)).elim,
    fun β hβ => (notMem_emptyM β hβ).elim,
    fun β hβ => (notMem_emptyM β hβ).elim, by dsimp only [iterEmpty]; rw [iterPseq_pack, iterEseq_pack, iterDseq_pack]⟩
  · have hj0 : j = emptyM M := (mem_succOrdM.mp hj).resolve_right (notMem_emptyM j)
    dsimp only [iterEmpty]; rw [iterPseq_pack, hj0, hP0_app]; exact mem_singM.mpr rfl
  · have hj0 : j₁ = emptyM M := (mem_succOrdM.mp hj₁).resolve_right (notMem_emptyM j₁)
    dsimp only [iterEmpty] at hm ⊢; rw [iterPseq_pack] at hm ⊢; rw [hj0, hP0_app]
    exact (opairM_inj (mem_singM.mp hm)).2
  · have hj0 : j = emptyM M := (mem_succOrdM.mp hj).resolve_right (notMem_emptyM j)
    dsimp only [iterEmpty]; rw [iterPseq_pack, hj0, hP0_app, mem_singM]
    constructor
    · rintro rfl
      exact ⟨emptyM_mem_finPartFunsM (emptyM M), fun β hβ => by rcases mem_domM.mp hβ with ⟨_, h⟩; exact (notMem_emptyM _ h).elim⟩
    · rintro ⟨hpf, _⟩
      exact extM fun r => ⟨fun hr => by rcases mem_prodM.mp ((mem_finPartFunsM.mp hpf).1 r hr) with ⟨a, ha, _, _, _⟩; exact (notMem_emptyM a ha).elim,
        fun hr => (notMem_emptyM r hr).elim⟩

lemma plePrelim_iterEmpty {α Q : M} (hQ : IsCleanShelahIterM α Q) :
    plePrelim (opairM α Q) (opairM (emptyM M) (iterEmpty M)) := by
  dsimp only [plePrelim, iterEmpty]
  rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM, iterPseq_pack, iterEseq_pack, iterDseq_pack]
  have h0s : emptyM M ∈ₘ succOrdM α := by
    rcases ord_trichotomy isOrdinalM_empty hQ.1.1 with hlt | heq | hgt
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
    · exact (notMem_emptyM _ hgt).elim
  have hP0_eq : (iterPseq Q ⬝ₘ emptyM M) = singM (emptyM M) := extM fun p => by
    rw [hQ.1.2.2.2.2.2 (emptyM M) h0s p, mem_singM]
    constructor
    · rintro ⟨hpf, _⟩
      exact extM fun r => ⟨fun hr => by rcases mem_prodM.mp ((mem_finPartFunsM.mp hpf).1 r hr) with ⟨a, ha, _, _, _⟩; exact (notMem_emptyM a ha).elim,
        fun hr => (notMem_emptyM r hr).elim⟩
    · rintro rfl
      exact ⟨emptyM_mem_finPartFunsM _, fun β hβ => by rcases mem_domM.mp hβ with ⟨_, h⟩; exact (notMem_emptyM _ h).elim⟩
  refine ⟨emptyM_sub α, fun r hr => ?_, emptyM_sub _, emptyM_sub _⟩
  rw [mem_singM.mp hr, ← hP0_eq]
  exact hQ.1.2.1 (emptyM M) h0s

lemma def2_plePrelim : Def2 M (plePrelim (M := M)) := by
  have hsub_of : ∀ (F : M → M), DefFn1 M F → Def2 M (fun r₂ r₁ => F r₁ ⊆ₘ F r₂) := fun F hF => by
    have h4 : Definable M (fun xs : Fin 4 → M => F (xs 1) = xs 2 ∧ F (xs 0) = xs 3 ∧ xs 2 ⊆ₘ xs 3) :=
      (hF.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
        ((hF.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : F (xs 1) = a := h1; have h2' : F (xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
       fun h' => ⟨F (xs 1), F (xs 0), rfl, rfl, h'⟩⟩
  have hP : DefFn1 M (fun r => iterPseq (sndM r)) :=
    (DefFn1.comp defFn1_sndM defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
  have hE : DefFn1 M (fun r => iterEseq (sndM r)) :=
    (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
  have hD : DefFn1 M (fun r => iterDseq (sndM r)) :=
    (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM).iff_of_equiv fun _ _ => Iff.rfl
  exact (hsub_of fstM defFn1_fstM).and ((hsub_of _ hP).and ((hsub_of _ hE).and (hsub_of _ hD)))

/-! ### 4. First-Order Definability of `IsCleanShelahIterM` and Construction of `prelimPoset κ` -/

lemma defFn2_restrictSet : DefFn2 M (restrictSet (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ xs 0 ∧ fstM (xs 3) ∈ₘ xs 1) := by
    have hfst : Definable M (fun xs : Fin 4 → M => fstM (xs 3) ∈ₘ xs 1) := by
      have h5 : Definable M (fun ys : Fin 5 → M => fstM (ys 3) = ys 4 ∧ ys 4 ∈ₘ ys 1) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and (Definable.mem 4 1)
      exact (Definable.ex h5).iff_of_equiv fun xs => ⟨fun ⟨a, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨fstM (xs 3), rfl, h'⟩⟩
    exact (Definable.mem 3 2).iff ((Definable.mem 3 0).and hfst)
  exact (Definable.all h4).iff_of_equiv fun xs =>
    ⟨fun h => extM fun r => mem_restrictSet.trans (h r).symm,
     fun h r => by change r ∈ₘ xs 2 ↔ r ∈ₘ xs 0 ∧ fstM r ∈ₘ xs 1; rw [← h]; exact mem_restrictSet⟩

lemma defFn2_pushCond : DefFn2 M (pushCond (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔
      ∃ q : M, q ∈ₘ xs 1 ∧ opairM (xs 0 ⬝ₘ fstM q) (sndM q) = xs 3) := by
    have h8 : Definable M (fun ys : Fin 8 → M =>
        -- 4=q, 5=fst q, 6=ys 0 ⬝ 5, 7=snd q
        ys 4 ∈ₘ ys 1 ∧ fstM (ys 4) = ys 5 ∧ (ys 0 ⬝ₘ ys 5) = ys 6 ∧ sndM (ys 4) = ys 7 ∧ opairM (ys 6) (ys 7) = ys 3) :=
      (Definable.mem 4 1).and
        ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
            ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7)).and
              (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 3)))))
    have hr := (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv
      (Q := fun xs : Fin 4 → M => ∃ q : M, q ∈ₘ xs 1 ∧ opairM (xs 0 ⬝ₘ fstM q) (sndM q) = xs 3) fun xs =>
      ⟨fun ⟨q, fq, v, sq, h1, h2, h3, h4, h5⟩ => by
         have h2' : fstM q = fq := h2; have h3' : (xs 0 ⬝ₘ fq) = v := h3; have h4' : sndM q = sq := h4
         exact ⟨q, h1, by rw [h2', h3', h4']; exact h5⟩,
       fun ⟨q, h1, h5⟩ => ⟨q, fstM q, xs 0 ⬝ₘ fstM q, sndM q, h1, rfl, rfl, rfl, h5⟩⟩
    exact (Definable.mem 3 2).iff hr
  exact (Definable.all h4).iff_of_equiv fun xs =>
    ⟨fun h => extM fun r => mem_pushCond.trans (h r).symm,
     fun h r => by change r ∈ₘ xs 2 ↔ ∃ q : M, q ∈ₘ xs 1 ∧ opairM (xs 0 ⬝ₘ fstM q) (sndM q) = r; rw [← h]; exact mem_pushCond⟩

lemma defFn1_finPartFunsM : DefFn1 M (finPartFunsM (M := M)) := by
  have h3 : Def3 M (fun α y p => p ∈ₘ y ↔ p ⊆ₘ prodM α (valSpaceM M) ∧ IsFiniteM p ∧ IsPartFuncM p) := by
    have hsub : Definable M (fun xs : Fin 3 → M => xs 2 ⊆ₘ prodM (xs 0) (valSpaceM M)) := by
      have h4 : Definable M (fun ys : Fin 4 → M => prodM (ys 0) (valSpaceM M) = ys 3 ∧ ys 2 ⊆ₘ ys 3) :=
        ((DefFn2.fix_right defFn2_prodM (valSpaceM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3))
      exact (Definable.ex h4).iff_of_equiv fun xs => ⟨fun ⟨v, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨prodM (xs 0) (valSpaceM M), rfl, h'⟩⟩
    exact (Def3.of_def2_12 Def2.mem.swap).iff
      (hsub.and ((def1_isFiniteM.reindex (fun _ : Fin 1 => 2)).and (def1_isPartFuncM.reindex (fun _ : Fin 1 => 2))))
  exact (Def2.all_of_def3 h3).iff_of_equiv fun α y =>
    ⟨fun h => extM fun p => mem_finPartFunsM.trans (h p).symm,
     fun h p => by rw [← h]; exact mem_finPartFunsM⟩

lemma def3_isColorSpecM : Def3 M (IsColorSpecM (M := M)) := by
  -- 0=P, 1=β, 2=D
  have c1 : Def3 M (fun P β D => D ⊆ₘ prodM (prodM β β) (prodM (natToM M 3) P)) := by
    have h6 : Definable M (fun xs : Fin 6 → M =>
        prodM (xs 1) (xs 1) = xs 3 ∧ prodM (natToM M 3) (xs 0) = xs 4 ∧ prodM (xs 3) (xs 4) = xs 5 ∧ xs 2 ⊆ₘ xs 5) :=
      (defFn2_prodM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
        (((DefFn2.fix_left defFn2_prodM (natToM M 3)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
          ((defFn2_prodM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)).and
            (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5))))
    exact (Definable.ex (Definable.ex (Definable.ex h6))).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
         have h1' : prodM (xs 1) (xs 1) = a := h1; have h2' : prodM (natToM M 3) (xs 0) = b := h2; have h3' : prodM a b = c := h3
         dsimp only; rw [h1', h2', h3']; exact h4,
       fun h' => ⟨prodM (xs 1) (xs 1), prodM (natToM M 3) (xs 0), prodM (prodM (xs 1) (xs 1)) (prodM (natToM M 3) (xs 0)), rfl, rfl, rfl, h'⟩⟩
  -- Reusable 5-arg predicate `memD D γ₁ γ₂ k p :↔ opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ D`
  have hmemD : Definable M (fun xs : Fin 5 → M => opairM (opairM (xs 1) (xs 2)) (opairM (xs 3) (xs 4)) ∈ₘ xs 0) := by
    have h8 : Definable M (fun ys : Fin 8 → M =>
        opairM (ys 1) (ys 2) = ys 5 ∧ opairM (ys 3) (ys 4) = ys 6 ∧ opairM (ys 5) (ys 6) = ys 7 ∧ ys 7 ∈ₘ ys 0) :=
      (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5)).and
        ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6)).and
          ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
            (Definable.mem 7 0)))
    exact (Definable.ex (Definable.ex (Definable.ex h8))).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
         have h1' : opairM (xs 1) (xs 2) = a := h1; have h2' : opairM (xs 3) (xs 4) = b := h2; have h3' : opairM a b = c := h3
         rw [h1', h2', h3']; exact h4,
       fun h' => ⟨opairM (xs 1) (xs 2), opairM (xs 3) (xs 4), opairM (opairM (xs 1) (xs 2)) (opairM (xs 3) (xs 4)), rfl, rfl, rfl, h'⟩⟩
  have c2 : Def3 M (fun P _ D => ∀ γ₁ γ₂ k p q : M, opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ D →
      q ∈ₘ P → pleIter q p → opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ D) :=
    Definable.all (Definable.all (Definable.all (Definable.all (Definable.all
      ((hmemD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 6)).imp
        ((Definable.mem 7 0).imp
          ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 6)).imp
            (hmemD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 7)))))))))
  have c3 : Def3 M (fun _ _ D => ∀ γ₁ γ₂ k₁ k₂ p : M, opairM (opairM γ₁ γ₂) (opairM k₁ p) ∈ₘ D →
      opairM (opairM γ₁ γ₂) (opairM k₂ p) ∈ₘ D → k₁ = k₂) :=
    Definable.all (Definable.all (Definable.all (Definable.all (Definable.all
      ((hmemD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 7)).imp
        ((hmemD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 7)).imp
          (Definable.eq 5 6)))))))
  have c4 : Def3 M (fun P β D => ∀ γ₁ γ₂ p : M, γ₁ ∈ₘ β → γ₂ ∈ₘ β → p ∈ₘ P →
      ∃ q k : M, q ∈ₘ P ∧ pleIter q p ∧ k ∈ₘ natToM M 3 ∧ opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ D) :=
    Definable.all (Definable.all (Definable.all ((Definable.mem 3 1).imp ((Definable.mem 4 1).imp ((Definable.mem 5 0).imp
      (Definable.ex (Definable.ex ((Definable.mem 6 0).and
        ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5)).and
          (((Def1.mem_const (natToM M 3)).reindex (fun _ : Fin 1 => 7)).and
            (hmemD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 6))))))))))))
  exact c1.and (c2.and (c3.and c4))

/-- Helper: unpack `data = (D, e₁, e₂, θ, N, h, r)` as 7 definable projections. -/
lemma defFn1_sbD : DefFn1 M (sbD (M := M)) :=
  defFn1_fstM.iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_sbE1 : DefFn1 M (sbE1 (M := M)) :=
  (DefFn1.comp defFn1_sndM defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_sbE2 : DefFn1 M (sbE2 (M := M)) :=
  (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_sbTheta : DefFn1 M (sbTheta (M := M)) :=
  (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_sbN : DefFn1 M (sbN (M := M)) :=
  (DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_sndM) defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_sbH : DefFn1 M (sbH (M := M)) :=
  (DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_sndM) defFn1_sndM) defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
lemma defFn1_sbR : DefFn1 M (sbR (M := M)) :=
  (DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_sndM) defFn1_sndM) defFn1_sndM).iff_of_equiv fun _ _ => Iff.rfl

lemma def4_validSBCoordM : Definable M (fun xs : Fin 4 → M => ValidSBCoordM (xs 0) (xs 1) (xs 2) (xs 3)) := by
  -- Introduce `D, e₁, e₂, θ, N, h, r, pβ, rβ` as 9 extra variables:
  -- 0=Pβ, 1=data, 2=p, 3=β | 4=D, 5=e₁, 6=e₂, 7=θ, 8=N, 9=h, 10=r, 11=p⬝β, 12=restrictSet p β
  have hmemD : Definable M (fun zs : Fin 5 → M => opairM (opairM (zs 1) (zs 2)) (opairM (zs 3) (zs 4)) ∈ₘ zs 0) := by
    have h8 : Definable M (fun ys : Fin 8 → M =>
        opairM (ys 1) (ys 2) = ys 5 ∧ opairM (ys 3) (ys 4) = ys 6 ∧ opairM (ys 5) (ys 6) = ys 7 ∧ ys 7 ∈ₘ ys 0) :=
      (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5)).and
        ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6)).and
          ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
            (Definable.mem 7 0)))
    exact (Definable.ex (Definable.ex (Definable.ex h8))).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by have h1' : opairM (xs 1) (xs 2) = a := h1; have h2' : opairM (xs 3) (xs 4) = b := h2; have h3' : opairM a b = c := h3; rw [h1', h2', h3']; exact h4,
       fun h' => ⟨_, _, _, rfl, rfl, rfl, h'⟩⟩
  have hbody : Definable M (fun xs : Fin 13 → M =>
      xs 11 ∈ₘ sbCondsM M ∧
      (∀ ξ : M, ξ ∈ₘ xs 11 → pleIter (xs 12) (xs 10 ⬝ₘ ξ)) ∧
      (∀ ξ ζ : M, ξ ∈ₘ xs 11 → ζ ∈ₘ xs 11 → ξ ∈ₘ ζ →
        ∃ q q' : M, q ∈ₘ xs 0 ∧ q' ∈ₘ xs 0 ∧
          domM q ⊆ₘ (xs 8 ⬝ₘ pairM ξ ζ) ∧ domM q' ⊆ₘ (xs 8 ⬝ₘ pairM ξ ζ) ∧
          pleIter (xs 12) q ∧
          (opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 5) q) ∈ₘ xs 4 ∨
           opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 6) q) ∈ₘ xs 4) ∧
          (opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 5) q') ∈ₘ xs 4 ∨
           opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 6) q') ∈ₘ xs 4) ∧
          restrictSet q' (xs 8 ⬝ₘ singM ξ) = pushCond (xs 9 ⬝ₘ opairM (singM ζ) (singM ξ)) (restrictSet q (xs 8 ⬝ₘ singM ζ)) ∧
          restrictSet q' (xs 8 ⬝ₘ singM ζ) = pushCond (xs 9 ⬝ₘ opairM (singM ξ) (singM ζ)) (restrictSet q (xs 8 ⬝ₘ singM ξ)))) := by
    have b1 : Definable M (fun xs : Fin 13 → M => xs 11 ∈ₘ sbCondsM M) :=
      (Def1.mem_const (sbCondsM M)).reindex (fun _ : Fin 1 => 11)
    have b2 : Definable M (fun xs : Fin 13 → M => ∀ ξ : M, ξ ∈ₘ xs 11 → pleIter (xs 12) (xs 10 ⬝ₘ ξ)) := by
      have h15 : Definable M (fun ys : Fin 15 → M => (ys 10 ⬝ₘ ys 13) = ys 14 ∧ pleIter (ys 12) (ys 14)) :=
        (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 14)).and
          (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 14))
      exact Definable.all ((Definable.mem 13 11).imp ((Definable.ex h15).iff_of_equiv fun ys =>
        ⟨fun ⟨v, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨ys 10 ⬝ₘ ys 13, rfl, h'⟩⟩))
    have b3 : Definable M (fun xs : Fin 13 → M => ∀ ξ ζ : M, ξ ∈ₘ xs 11 → ζ ∈ₘ xs 11 → ξ ∈ₘ ζ →
        ∃ q q' : M, q ∈ₘ xs 0 ∧ q' ∈ₘ xs 0 ∧
          domM q ⊆ₘ (xs 8 ⬝ₘ pairM ξ ζ) ∧ domM q' ⊆ₘ (xs 8 ⬝ₘ pairM ξ ζ) ∧
          pleIter (xs 12) q ∧
          (opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 5) q) ∈ₘ xs 4 ∨
           opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 6) q) ∈ₘ xs 4) ∧
          (opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 5) q') ∈ₘ xs 4 ∨
           opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 6) q') ∈ₘ xs 4) ∧
          restrictSet q' (xs 8 ⬝ₘ singM ξ) = pushCond (xs 9 ⬝ₘ opairM (singM ζ) (singM ξ)) (restrictSet q (xs 8 ⬝ₘ singM ζ)) ∧
          restrictSet q' (xs 8 ⬝ₘ singM ζ) = pushCond (xs 9 ⬝ₘ opairM (singM ξ) (singM ζ)) (restrictSet q (xs 8 ⬝ₘ singM ξ))) := by
      -- Inside `∀ ξ ζ`, bind `Npair, θξ, θζ, Nξ, Nζ, hζξ, hξζ` once (7 helper variables) so the inner body is tiny!
      -- Helper lemma: `∀ ξ ζ`, given `q, q'`, `domM q ⊆ Np`, `memD`, `restrictSet = pushCond` are all elementary!
      -- 13=ξ, 14=ζ, 15=q, 16=q'
      have hsub_dom : Definable M (fun ys : Fin 3 → M => domM (ys 0) ⊆ₘ (ys 1 ⬝ₘ ys 2)) := by
        have h5 : Definable M (fun zs : Fin 5 → M => domM (zs 0) = zs 3 ∧ (zs 1 ⬝ₘ zs 2) = zs 4 ∧ zs 3 ⊆ₘ zs 4) :=
          (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
              (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)))
        exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun ys =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : domM (ys 0) = a := h1; have h2' : (ys 1 ⬝ₘ ys 2) = b := h2; rw [h1', h2']; exact h3,
           fun h' => ⟨domM (ys 0), ys 1 ⬝ₘ ys 2, rfl, rfl, h'⟩⟩
      have hswap_eq : Definable M (fun ys : Fin 6 → M =>
          -- 0=q', 1=q, 2=N, 3=h, 4=ξ, 5=ζ
          restrictSet (ys 0) (ys 2 ⬝ₘ singM (ys 4)) = pushCond (ys 3 ⬝ₘ opairM (singM (ys 5)) (singM (ys 4))) (restrictSet (ys 1) (ys 2 ⬝ₘ singM (ys 5)))) := by
        -- 6=sing ξ, 7=sing ζ, 8=N⬝6, 9=N⬝7, 10=opair 7 6, 11=h⬝10, 12=restrictSet q' 8, 13=restrictSet q 9
        have h14 : Definable M (fun zs : Fin 14 → M =>
            singM (zs 4) = zs 6 ∧ singM (zs 5) = zs 7 ∧ (zs 2 ⬝ₘ zs 6) = zs 8 ∧ (zs 2 ⬝ₘ zs 7) = zs 9 ∧
            opairM (zs 7) (zs 6) = zs 10 ∧ (zs 3 ⬝ₘ zs 10) = zs 11 ∧
            restrictSet (zs 0) (zs 8) = zs 12 ∧ restrictSet (zs 1) (zs 9) = zs 13 ∧ pushCond (zs 11) (zs 13) = zs 12) :=
          (defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 6)).and
            ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 8)).and
                ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 9)).and
                  ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 10)).and
                    ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 11)).and
                      ((defFn2_restrictSet.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 12)).and
                        ((defFn2_restrictSet.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 13)).and
                          (defFn2_pushCond.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 12)))))))))
        exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h14)))))))).iff_of_equiv fun ys =>
          ⟨fun ⟨sξ, sζ, Nξ, Nζ, op, hf, r1, r2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
             have h1' : singM (ys 4) = sξ := h1; have h2' : singM (ys 5) = sζ := h2
             have h3' : (ys 2 ⬝ₘ sξ) = Nξ := h3; have h4' : (ys 2 ⬝ₘ sζ) = Nζ := h4
             have h5' : opairM sζ sξ = op := h5; have h6' : (ys 3 ⬝ₘ op) = hf := h6
             have h7' : restrictSet (ys 0) Nξ = r1 := h7; have h8' : restrictSet (ys 1) Nζ = r2 := h8
             have h9' : pushCond hf r2 = r1 := h9
             rw [h1', h2', h3', h4', h5', h6', h7', h8', h9'],
           fun heq => ⟨singM (ys 4), singM (ys 5), ys 2 ⬝ₘ singM (ys 4), ys 2 ⬝ₘ singM (ys 5),
             opairM (singM (ys 5)) (singM (ys 4)), ys 3 ⬝ₘ opairM (singM (ys 5)) (singM (ys 4)),
             restrictSet (ys 0) (ys 2 ⬝ₘ singM (ys 4)), restrictSet (ys 1) (ys 2 ⬝ₘ singM (ys 5)),
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, heq.symm⟩⟩
      have hdom_pair : Definable M (fun ys : Fin 4 → M => domM (ys 0) ⊆ₘ (ys 1 ⬝ₘ pairM (ys 2) (ys 3))) := by
        have h5 : Definable M (fun zs : Fin 5 → M => pairM (zs 2) (zs 3) = zs 4 ∧ domM (zs 0) ⊆ₘ (zs 1 ⬝ₘ zs 4)) :=
          (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
            (hsub_dom.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4))
        exact (Definable.ex h5).iff_of_equiv fun ys => ⟨fun ⟨p, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨pairM (ys 2) (ys 3), rfl, h'⟩⟩
      have hcol : Definable M (fun ys : Fin 6 → M =>
          -- 0=D, 1=θ, 2=ξ, 3=ζ, 4=e, 5=q
          opairM (opairM (ys 1 ⬝ₘ ys 2) (ys 1 ⬝ₘ ys 3)) (opairM (ys 4) (ys 5)) ∈ₘ ys 0) := by
        have h8 : Definable M (fun zs : Fin 8 → M => (zs 1 ⬝ₘ zs 2) = zs 6 ∧ (zs 1 ⬝ₘ zs 3) = zs 7 ∧
            opairM (opairM (zs 6) (zs 7)) (opairM (zs 4) (zs 5)) ∈ₘ zs 0) :=
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 6)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 7)).and
              (hmemD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 5)))
        exact (Definable.ex (Definable.ex h8)).iff_of_equiv fun ys =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : (ys 1 ⬝ₘ ys 2) = a := h1; have h2' : (ys 1 ⬝ₘ ys 3) = b := h2; rw [h1', h2']; exact h3,
           fun h' => ⟨ys 1 ⬝ₘ ys 2, ys 1 ⬝ₘ ys 3, rfl, rfl, h'⟩⟩
      -- Assemble on `Fin 17`: 0..12 + 13=ξ, 14=ζ, 15=q, 16=q'
      have hinner : Definable M (fun ys : Fin 17 → M =>
          ys 15 ∈ₘ ys 0 ∧ ys 16 ∈ₘ ys 0 ∧
          domM (ys 15) ⊆ₘ (ys 8 ⬝ₘ pairM (ys 13) (ys 14)) ∧ domM (ys 16) ⊆ₘ (ys 8 ⬝ₘ pairM (ys 13) (ys 14)) ∧
          pleIter (ys 12) (ys 15) ∧
          (opairM (opairM (ys 7 ⬝ₘ ys 13) (ys 7 ⬝ₘ ys 14)) (opairM (ys 5) (ys 15)) ∈ₘ ys 4 ∨
           opairM (opairM (ys 7 ⬝ₘ ys 13) (ys 7 ⬝ₘ ys 14)) (opairM (ys 6) (ys 15)) ∈ₘ ys 4) ∧
          (opairM (opairM (ys 7 ⬝ₘ ys 13) (ys 7 ⬝ₘ ys 14)) (opairM (ys 5) (ys 16)) ∈ₘ ys 4 ∨
           opairM (opairM (ys 7 ⬝ₘ ys 13) (ys 7 ⬝ₘ ys 14)) (opairM (ys 6) (ys 16)) ∈ₘ ys 4) ∧
          restrictSet (ys 16) (ys 8 ⬝ₘ singM (ys 13)) = pushCond (ys 9 ⬝ₘ opairM (singM (ys 14)) (singM (ys 13))) (restrictSet (ys 15) (ys 8 ⬝ₘ singM (ys 14))) ∧
          restrictSet (ys 16) (ys 8 ⬝ₘ singM (ys 14)) = pushCond (ys 9 ⬝ₘ opairM (singM (ys 13)) (singM (ys 14))) (restrictSet (ys 15) (ys 8 ⬝ₘ singM (ys 13)))) :=
        (Definable.mem 15 0).and ((Definable.mem 16 0).and
          ((hdom_pair.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14)).and
            ((hdom_pair.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14)).and
              ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 15)).and
                (((hcol.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 15)).or
                  (hcol.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 15))).and
                  (((hcol.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 16)).or
                    (hcol.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 16))).and
                    ((hswap_eq.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 9 | ⟨4, _⟩ => 13 | ⟨5, _⟩ => 14)).and
                      (hswap_eq.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 9 | ⟨4, _⟩ => 14 | ⟨5, _⟩ => 13)))))))))
      exact Definable.all (Definable.all ((Definable.mem 13 11).imp ((Definable.mem 14 11).imp ((Definable.mem 13 14).imp (Definable.ex (Definable.ex hinner))))))
    exact b1.and (b2.and b3)
  have h13 : Definable M (fun xs : Fin 13 → M =>
      sbD (xs 1) = xs 4 ∧ sbE1 (xs 1) = xs 5 ∧ sbE2 (xs 1) = xs 6 ∧ sbTheta (xs 1) = xs 7 ∧
      sbN (xs 1) = xs 8 ∧ sbH (xs 1) = xs 9 ∧ sbR (xs 1) = xs 10 ∧
      (xs 2 ⬝ₘ xs 3) = xs 11 ∧ restrictSet (xs 2) (xs 3) = xs 12 ∧
      (xs 11 ∈ₘ sbCondsM M ∧
        (∀ ξ : M, ξ ∈ₘ xs 11 → pleIter (xs 12) (xs 10 ⬝ₘ ξ)) ∧
        (∀ ξ ζ : M, ξ ∈ₘ xs 11 → ζ ∈ₘ xs 11 → ξ ∈ₘ ζ →
          ∃ q q' : M, q ∈ₘ xs 0 ∧ q' ∈ₘ xs 0 ∧
            domM q ⊆ₘ (xs 8 ⬝ₘ pairM ξ ζ) ∧ domM q' ⊆ₘ (xs 8 ⬝ₘ pairM ξ ζ) ∧
            pleIter (xs 12) q ∧
            (opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 5) q) ∈ₘ xs 4 ∨
             opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 6) q) ∈ₘ xs 4) ∧
            (opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 5) q') ∈ₘ xs 4 ∨
             opairM (opairM (xs 7 ⬝ₘ ξ) (xs 7 ⬝ₘ ζ)) (opairM (xs 6) q') ∈ₘ xs 4) ∧
            restrictSet q' (xs 8 ⬝ₘ singM ξ) = pushCond (xs 9 ⬝ₘ opairM (singM ζ) (singM ξ)) (restrictSet q (xs 8 ⬝ₘ singM ζ)) ∧
            restrictSet q' (xs 8 ⬝ₘ singM ζ) = pushCond (xs 9 ⬝ₘ opairM (singM ξ) (singM ζ)) (restrictSet q (xs 8 ⬝ₘ singM ξ))))) :=
    (defFn1_sbD.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
      ((defFn1_sbE1.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 5)).and
        ((defFn1_sbE2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 6)).and
          ((defFn1_sbTheta.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 7)).and
            ((defFn1_sbN.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 8)).and
              ((defFn1_sbH.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 9)).and
                ((defFn1_sbR.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 10)).and
                  ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 11)).and
                    ((defFn2_restrictSet.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 12)).and hbody))))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h13))))))))).iff_of_equiv fun xs =>
    ⟨fun ⟨D, e1, e2, θ, N, h, r, pβ, rβ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hb⟩ => by
       have h1' : sbD (xs 1) = D := h1; have h2' : sbE1 (xs 1) = e1 := h2; have h3' : sbE2 (xs 1) = e2 := h3
       have h4' : sbTheta (xs 1) = θ := h4; have h5' : sbN (xs 1) = N := h5; have h6' : sbH (xs 1) = h := h6
       have h7' : sbR (xs 1) = r := h7; have h8' : (xs 2 ⬝ₘ xs 3) = pβ := h8; have h9' : restrictSet (xs 2) (xs 3) = rβ := h9
       dsimp only [ValidSBCoordM]; rw [h1', h2', h3', h4', h5', h6', h7', h8', h9']; exact hb,
     fun hb => ⟨sbD (xs 1), sbE1 (xs 1), sbE2 (xs 1), sbTheta (xs 1), sbN (xs 1), sbH (xs 1), sbR (xs 1),
       xs 2 ⬝ₘ xs 3, restrictSet (xs 2) (xs 3), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb⟩⟩

private lemma def3_isBijM : Def3 M (IsBijM (M := M)) :=
  Def3.iff_of_equiv (fun f α A => by
    have := realize_isBijF_iff (M := M) (n := 3) 0 1 2 Empty.elim ![f, α, A]
    simpa using this) (Def3.of_formula (isBijF 0 1 2))

omit hM in
private lemma def3_fix_mid {R : M → M → M → Prop} (hR : Def3 M R) (c : M) :
    Def2 M (fun x z => R x c z) := by
  have h3 : Definable M (fun ys : Fin 3 → M => ys 2 = c ∧ R (ys 0) (ys 2) (ys 1)) :=
    ((Def1.eq_const c).reindex (fun _ : Fin 1 => 2)).and
      (hR.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1))
  exact (Definable.ex h3).iff_of_equiv fun xs =>
    ⟨fun ⟨v, h1, h2⟩ => by have h1' : v = c := h1; dsimp only; rwa [← h1'],
     fun h => ⟨c, rfl, h⟩⟩

omit hM in
private lemma def3_fix_right {R : M → M → M → Prop} (hR : Def3 M R) (c : M) :
    Def2 M (fun x y => R x y c) := by
  have h3 : Definable M (fun ys : Fin 3 → M => ys 2 = c ∧ R (ys 0) (ys 1) (ys 2)) :=
    ((Def1.eq_const c).reindex (fun _ : Fin 1 => 2)).and hR
  exact (Definable.ex h3).iff_of_equiv fun xs =>
    ⟨fun ⟨v, h1, h2⟩ => by have h1' : v = c := h1; dsimp only; rwa [← h1'],
     fun h => ⟨c, rfl, h⟩⟩

omit hM in
private lemma defFn2_eq_const {F : M → M → M} (hF : DefFn2 M F) (c : M) :
    Def2 M (fun x y => F x y = c) := def3_fix_right hF c

private lemma defFn3_hOp : Definable M (fun xs : Fin 4 → M => (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) = xs 3) := by
  have h5 : Definable M (fun ys : Fin 5 → M => opairM (ys 1) (ys 2) = ys 4 ∧ (ys 0 ⬝ₘ ys 4) = ys 3) :=
    (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 3))
  exact (Definable.ex h5).iff_of_equiv fun xs =>
    ⟨fun ⟨o, h1, h2⟩ => by have h1' : opairM (xs 1) (xs 2) = o := h1; rw [h1']; exact h2,
     fun h => ⟨opairM (xs 1) (xs 2), rfl, h⟩⟩

private lemma def3_memApp : Def3 M (fun x f a => x ∈ₘ (f ⬝ₘ a)) := by
  have h4 : Definable M (fun ys : Fin 4 → M => (ys 1 ⬝ₘ ys 2) = ys 3 ∧ ys 0 ∈ₘ ys 3) :=
    (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and (Definable.mem 0 3)
  exact (Definable.ex h4).iff_of_equiv fun xs =>
    ⟨fun ⟨v, h1, h2⟩ => by have h1' : (xs 1 ⬝ₘ xs 2) = v := h1; dsimp only; rw [h1']; exact h2,
     fun h => ⟨xs 1 ⬝ₘ xs 2, rfl, h⟩⟩

private lemma def3_domSubApp : Def3 M (fun p N s => domM p ⊆ₘ (N ⬝ₘ s)) := by
  have h5 : Definable M (fun ys : Fin 5 → M => domM (ys 0) = ys 3 ∧ (ys 1 ⬝ₘ ys 2) = ys 4 ∧ ys 3 ⊆ₘ ys 4) :=
    (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
      ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
        (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)))
  exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by
       have h1' : domM (xs 0) = a := h1; have h2' : (xs 1 ⬝ₘ xs 2) = b := h2
       dsimp only; rw [h1', h2']; exact h3,
     fun h => ⟨domM (xs 0), xs 1 ⬝ₘ xs 2, rfl, rfl, h⟩⟩

private lemma def2_cardEq : Def2 M (fun s t => cardM s = cardM t) := by
  have h4 : Definable M (fun ys : Fin 4 → M => cardM (ys 0) = ys 2 ∧ cardM (ys 1) = ys 3 ∧ ys 2 = ys 3) :=
    (defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
      ((defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and (Definable.eq 2 3))
  exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : cardM (xs 0) = a := h1; have h2' : cardM (xs 1) = b := h2; dsimp only; rw [h1', h2']; exact h3,
     fun h => ⟨cardM (xs 0), cardM (xs 1), rfl, rfl, h⟩⟩

private lemma def5_memD : Definable M (fun xs : Fin 5 → M => opairM (opairM (xs 1) (xs 2)) (opairM (xs 3) (xs 4)) ∈ₘ xs 0) := by
  have h8 : Definable M (fun ys : Fin 8 → M =>
      opairM (ys 1) (ys 2) = ys 5 ∧ opairM (ys 3) (ys 4) = ys 6 ∧ opairM (ys 5) (ys 6) = ys 7 ∧ ys 7 ∈ₘ ys 0) :=
    (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5)).and
      ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6)).and
        ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
          (Definable.mem 7 0)))
  exact (Definable.ex (Definable.ex (Definable.ex h8))).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
       have h1' : opairM (xs 1) (xs 2) = a := h1; have h2' : opairM (xs 3) (xs 4) = b := h2; have h3' : opairM a b = c := h3
       rw [h1', h2', h3']; exact h4,
     fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩

lemma def3_isSBStageDataM : Def3 M (IsSBStageDataM (M := M)) := by
  set ω₁ := succCardM (omegaM M)
  set S2 := subLe2M ω₁
  -- Work on `Fin 10 → M`: 0=P, 1=β, 2=data, 3=D, 4=e₁, 5=e₂, 6=θ, 7=N, 8=h, 9=r
  have h1 : Definable M (fun xs : Fin 10 → M => IsLimitOrdM (xs 1)) :=
    def1_isLimitOrdM.reindex (fun _ : Fin 1 => 1)
  have h2 : Definable M (fun xs : Fin 10 → M => IsColorSpecM (xs 0) (xs 1) (xs 3)) :=
    def3_isColorSpecM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)
  have h3 : Definable M (fun xs : Fin 10 → M => xs 4 ∈ₘ natToM M 3) :=
    (Def1.mem_const (natToM M 3)).reindex (fun _ : Fin 1 => 4)
  have h4 : Definable M (fun xs : Fin 10 → M => xs 5 ∈ₘ natToM M 3) :=
    (Def1.mem_const (natToM M 3)).reindex (fun _ : Fin 1 => 5)
  have h5 : Definable M (fun xs : Fin 10 → M => IsFuncM (xs 6) ω₁ (xs 1)) :=
    (def3_fix_mid def3_isFuncM ω₁).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 1)
  have h6 : Definable M (fun xs : Fin 10 → M => ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ → (xs 6 ⬝ₘ ξ) ∈ₘ (xs 6 ⬝ₘ ζ)) := by
    have h14 : Definable M (fun ys : Fin 14 → M => (ys 6 ⬝ₘ ys 10) = ys 12 ∧ (ys 6 ⬝ₘ ys 11) = ys 13 ∧ ys 12 ∈ₘ ys 13) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 12)).and
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 13)).and (Definable.mem 12 13))
    have hin : Definable M (fun ys : Fin 12 → M => (ys 6 ⬝ₘ ys 10) ∈ₘ (ys 6 ⬝ₘ ys 11)) :=
      (Definable.ex (Definable.ex h14)).iff_of_equiv fun ys =>
        ⟨fun ⟨a, b, ha, hb, hm⟩ => by have ha' : (ys 6 ⬝ₘ ys 10) = a := ha; have hb' : (ys 6 ⬝ₘ ys 11) = b := hb; rw [ha', hb']; exact hm,
         fun hm => ⟨ys 6 ⬝ₘ ys 10, ys 6 ⬝ₘ ys 11, rfl, rfl, hm⟩⟩
    exact Definable.all (Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 11)).imp ((Definable.mem 10 11).imp hin))))
  have h7 : Definable M (fun xs : Fin 10 → M => ∀ γ : M, γ ∈ₘ xs 1 → ∃ ξ : M, ξ ∈ₘ ω₁ ∧ γ ∈ₘ (xs 6 ⬝ₘ ξ)) :=
    Definable.all ((Definable.mem 10 1).imp (Definable.ex (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 11)).and
      (def3_memApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 11)))))
  have h8 : Definable M (fun xs : Fin 10 → M => IsFuncM (xs 7) S2 (powersetM (xs 1))) := by
    have h11 : Definable M (fun ys : Fin 11 → M => powersetM (ys 1) = ys 10 ∧ IsFuncM (ys 7) S2 (ys 10)) :=
      (defFn1_powersetM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 10)).and
        ((def3_fix_mid def3_isFuncM S2).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 10))
    exact (Definable.ex h11).iff_of_equiv fun xs => ⟨fun ⟨p, h1, h2⟩ => h1 ▸ h2, fun h => ⟨powersetM (xs 1), rfl, h⟩⟩
  have h9 : Definable M (fun xs : Fin 10 → M => ∀ s : M, s ∈ₘ S2 → ∃ γ : M, γ ∈ₘ xs 1 ∧ (xs 7 ⬝ₘ s) ⊆ₘ γ) := by
    have h13 : Definable M (fun ys : Fin 13 → M => (ys 7 ⬝ₘ ys 10) = ys 12 ∧ ys 12 ⊆ₘ ys 11) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 12)).and
        (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 11))
    have hsub : Definable M (fun ys : Fin 12 → M => (ys 7 ⬝ₘ ys 10) ⊆ₘ ys 11) :=
      (Definable.ex h13).iff_of_equiv fun ys => ⟨fun ⟨a, h1, h2⟩ => h1 ▸ h2, fun h => ⟨ys 7 ⬝ₘ ys 10, rfl, h⟩⟩
    exact Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp
      (Definable.ex ((Definable.mem 11 1).and hsub)))
  have h10 : Definable M (fun xs : Fin 10 → M => ∀ s t : M, s ∈ₘ S2 → t ∈ₘ S2 → ((xs 7 ⬝ₘ s) ∩ₘ (xs 7 ⬝ₘ t)) = (xs 7 ⬝ₘ (s ∩ₘ t))) := by
    have h16 : Definable M (fun ys : Fin 16 → M => (ys 7 ⬝ₘ ys 10) = ys 12 ∧ (ys 7 ⬝ₘ ys 11) = ys 13 ∧
        (ys 10 ∩ₘ ys 11) = ys 14 ∧ (ys 7 ⬝ₘ ys 14) = ys 15 ∧ (ys 12 ∩ₘ ys 13) = ys 15) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 12)).and
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 13)).and
          ((defFn2_interM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 14)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 14 | ⟨2, _⟩ => 15)).and
              (defFn2_interM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 15)))))
    have heq : Definable M (fun ys : Fin 12 → M => ((ys 7 ⬝ₘ ys 10) ∩ₘ (ys 7 ⬝ₘ ys 11)) = (ys 7 ⬝ₘ (ys 10 ∩ₘ ys 11))) :=
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex h16)))).iff_of_equiv fun ys =>
        ⟨fun ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ => by
           have h1' : (ys 7 ⬝ₘ ys 10) = a := h1; have h2' : (ys 7 ⬝ₘ ys 11) = b := h2
           have h3' : (ys 10 ∩ₘ ys 11) = c := h3; have h4' : (ys 7 ⬝ₘ c) = d := h4
           rw [h1', h2', h3', h4']; exact h5,
         fun h => ⟨ys 7 ⬝ₘ ys 10, ys 7 ⬝ₘ ys 11, ys 10 ∩ₘ ys 11, ys 7 ⬝ₘ (ys 10 ∩ₘ ys 11), rfl, rfl, rfl, rfl, h⟩⟩
    exact Definable.all (Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 11)).imp heq)))
  have h11 : Definable M (fun xs : Fin 10 → M => ∀ s t : M, s ∈ₘ S2 → t ∈ₘ S2 → cardM s = cardM t →
      let f := xs 8 ⬝ₘ opairM s t
      IsBijM f (xs 7 ⬝ₘ s) (xs 7 ⬝ₘ t) ∧
      (∀ x y : M, x ∈ₘ (xs 7 ⬝ₘ s) → y ∈ₘ (xs 7 ⬝ₘ s) → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y))) ∧
      (∀ x : M, x ∈ₘ (xs 7 ⬝ₘ emptyM M) → (f ⬝ₘ x) = x)) := by
    -- Inner predicate on `(f, Ns, Nt, N0)`: Fin 4 → M
    have h4 : Definable M (fun zs : Fin 4 → M => IsBijM (zs 0) (zs 1) (zs 2) ∧
        (∀ x y : M, x ∈ₘ zs 1 → y ∈ₘ zs 1 → (x ∈ₘ y ↔ (zs 0 ⬝ₘ x) ∈ₘ (zs 0 ⬝ₘ y))) ∧
        (∀ x : M, x ∈ₘ zs 3 → (zs 0 ⬝ₘ x) = x)) := by
      have p1 : Definable M (fun zs : Fin 4 → M => IsBijM (zs 0) (zs 1) (zs 2)) :=
        def3_isBijM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2)
      have p2 : Definable M (fun zs : Fin 4 → M => ∀ x y : M, x ∈ₘ zs 1 → y ∈ₘ zs 1 → (x ∈ₘ y ↔ (zs 0 ⬝ₘ x) ∈ₘ (zs 0 ⬝ₘ y))) := by
        have h8 : Definable M (fun ws : Fin 8 → M => (ws 0 ⬝ₘ ws 4) = ws 6 ∧ (ws 0 ⬝ₘ ws 5) = ws 7 ∧ ws 6 ∈ₘ ws 7) :=
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7)).and (Definable.mem 6 7))
        have hrhs : Definable M (fun ws : Fin 6 → M => (ws 0 ⬝ₘ ws 4) ∈ₘ (ws 0 ⬝ₘ ws 5)) :=
          (Definable.ex (Definable.ex h8)).iff_of_equiv fun ws =>
            ⟨fun ⟨a, b, ha, hb, hm⟩ => by have ha' : (ws 0 ⬝ₘ ws 4) = a := ha; have hb' : (ws 0 ⬝ₘ ws 5) = b := hb; rw [ha', hb']; exact hm,
             fun hm => ⟨ws 0 ⬝ₘ ws 4, ws 0 ⬝ₘ ws 5, rfl, rfl, hm⟩⟩
        exact Definable.all (Definable.all ((Definable.mem 4 1).imp ((Definable.mem 5 1).imp ((Definable.mem 4 5).iff hrhs))))
      have p3 : Definable M (fun zs : Fin 4 → M => ∀ x : M, x ∈ₘ zs 3 → (zs 0 ⬝ₘ x) = x) :=
        Definable.all ((Definable.mem 4 3).imp (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4)))
      exact p1.and (p2.and p3)
    have h16 : Definable M (fun ys : Fin 16 → M =>
        (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = ys 12 ∧ (ys 7 ⬝ₘ ys 10) = ys 13 ∧ (ys 7 ⬝ₘ ys 11) = ys 14 ∧ (ys 7 ⬝ₘ emptyM M) = ys 15 ∧
        IsBijM (ys 12) (ys 13) (ys 14) ∧
        (∀ x y : M, x ∈ₘ ys 13 → y ∈ₘ ys 13 → (x ∈ₘ y ↔ (ys 12 ⬝ₘ x) ∈ₘ (ys 12 ⬝ₘ y))) ∧
        (∀ x : M, x ∈ₘ ys 15 → (ys 12 ⬝ₘ x) = x)) :=
      (defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 11 | ⟨3, _⟩ => 12)).and
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 13)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 14)).and
            (((DefFn2.fix_right defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 15)).and
              (h4.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 14 | ⟨3, _⟩ => 15)))))
    have hbody : Definable M (fun ys : Fin 12 → M =>
        let f := ys 8 ⬝ₘ opairM (ys 10) (ys 11)
        IsBijM f (ys 7 ⬝ₘ ys 10) (ys 7 ⬝ₘ ys 11) ∧
        (∀ x y : M, x ∈ₘ (ys 7 ⬝ₘ ys 10) → y ∈ₘ (ys 7 ⬝ₘ ys 10) → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y))) ∧
        (∀ x : M, x ∈ₘ (ys 7 ⬝ₘ emptyM M) → (f ⬝ₘ x) = x)) :=
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex h16)))).iff_of_equiv fun ys =>
        ⟨fun ⟨f, Ns, Nt, N0, hf, hNs, hNt, hN0, hb⟩ => by
           have hf' : (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = f := hf; have hNs' : (ys 7 ⬝ₘ ys 10) = Ns := hNs
           have hNt' : (ys 7 ⬝ₘ ys 11) = Nt := hNt; have hN0' : (ys 7 ⬝ₘ emptyM M) = N0 := hN0
           dsimp only; rw [hf', hNs', hNt', hN0']; exact hb,
         fun hb => ⟨ys 8 ⬝ₘ opairM (ys 10) (ys 11), ys 7 ⬝ₘ ys 10, ys 7 ⬝ₘ ys 11, ys 7 ⬝ₘ emptyM M, rfl, rfl, rfl, rfl, hb⟩⟩
    exact Definable.all (Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 11)).imp
        ((def2_cardEq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11)).imp hbody))))
  have h12 : Definable M (fun xs : Fin 10 → M => ∀ s : M, s ∈ₘ S2 → ∀ x : M, x ∈ₘ (xs 7 ⬝ₘ s) → ((xs 8 ⬝ₘ opairM s s) ⬝ₘ x) = x) := by
    have h13 : Definable M (fun ys : Fin 13 → M => (ys 8 ⬝ₘ opairM (ys 10) (ys 10)) = ys 12 ∧ (ys 12 ⬝ₘ ys 11) = ys 11) :=
      (defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 10 | ⟨3, _⟩ => 12)).and
        (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 11))
    have heq : Definable M (fun ys : Fin 12 → M => ((ys 8 ⬝ₘ opairM (ys 10) (ys 10)) ⬝ₘ ys 11) = ys 11) :=
      (Definable.ex h13).iff_of_equiv fun ys => ⟨fun ⟨f, h1, h2⟩ => h1 ▸ h2, fun h => ⟨ys 8 ⬝ₘ opairM (ys 10) (ys 10), rfl, h⟩⟩
    exact Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp
      (Definable.all ((def3_memApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 10)).imp heq)))
  have h13 : Definable M (fun xs : Fin 10 → M => ∀ s t u : M, s ∈ₘ S2 → t ∈ₘ S2 → u ∈ₘ S2 →
      cardM s = cardM t → cardM t = cardM u → ∀ x : M, x ∈ₘ (xs 7 ⬝ₘ s) →
        ((xs 8 ⬝ₘ opairM t u) ⬝ₘ ((xs 8 ⬝ₘ opairM s t) ⬝ₘ x)) = ((xs 8 ⬝ₘ opairM s u) ⬝ₘ x)) := by
    have h19 : Definable M (fun ys : Fin 19 → M =>
        (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = ys 14 ∧ (ys 8 ⬝ₘ opairM (ys 11) (ys 12)) = ys 15 ∧
        (ys 8 ⬝ₘ opairM (ys 10) (ys 12)) = ys 16 ∧ (ys 14 ⬝ₘ ys 13) = ys 17 ∧ (ys 16 ⬝ₘ ys 13) = ys 18 ∧ (ys 15 ⬝ₘ ys 17) = ys 18) :=
      (defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 11 | ⟨3, _⟩ => 14)).and
        ((defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 12 | ⟨3, _⟩ => 15)).and
          ((defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 12 | ⟨3, _⟩ => 16)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 14 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 17)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 18)).and
                (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 17 | ⟨2, _⟩ => 18))))))
    have heq : Definable M (fun ys : Fin 14 → M =>
        ((ys 8 ⬝ₘ opairM (ys 11) (ys 12)) ⬝ₘ ((ys 8 ⬝ₘ opairM (ys 10) (ys 11)) ⬝ₘ ys 13)) = ((ys 8 ⬝ₘ opairM (ys 10) (ys 12)) ⬝ₘ ys 13)) :=
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h19))))).iff_of_equiv fun ys =>
        ⟨fun ⟨f1, f2, f3, a, b, h1, h2, h3, h4, h5, h6⟩ => by
           have h1' : (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = f1 := h1; have h2' : (ys 8 ⬝ₘ opairM (ys 11) (ys 12)) = f2 := h2
           have h3' : (ys 8 ⬝ₘ opairM (ys 10) (ys 12)) = f3 := h3; have h4' : (f1 ⬝ₘ ys 13) = a := h4; have h5' : (f3 ⬝ₘ ys 13) = b := h5
           rw [h1', h2', h3', h4', h5']; exact h6,
         fun h => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩⟩
    exact Definable.all (Definable.all (Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 11)).imp (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 12)).imp
        ((def2_cardEq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11)).imp
          ((def2_cardEq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 12)).imp
            (Definable.all ((def3_memApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 13 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 10)).imp heq)))))))))
  have h14 : Definable M (fun xs : Fin 10 → M => ∀ ξ₁ ζ₁ ξ₂ ζ₂ : M, ξ₁ ∈ₘ ω₁ → ζ₁ ∈ₘ ω₁ → ξ₂ ∈ₘ ω₁ → ζ₂ ∈ₘ ω₁ →
      ξ₁ ∈ₘ ζ₁ → ξ₂ ∈ₘ ζ₂ →
      (∀ x : M, x ∈ₘ (xs 7 ⬝ₘ singM ξ₁) →
        ((xs 8 ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((xs 8 ⬝ₘ opairM (singM ξ₁) (singM ξ₂)) ⬝ₘ x)) ∧
      (∀ x : M, x ∈ₘ (xs 7 ⬝ₘ singM ζ₁) →
        ((xs 8 ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((xs 8 ⬝ₘ opairM (singM ζ₁) (singM ζ₂)) ⬝ₘ x))) := by
    -- Helper on `(N, h, p₁, p₂, a, b)` (Fin 6): `∀ x, x ∈ₘ N ⬝ₘ singM a → (h ⬝ₘ opairM p₁ p₂) ⬝ₘ x = (h ⬝ₘ opairM (singM a) (singM b)) ⬝ₘ x`
    have hside : Definable M (fun zs : Fin 6 → M => ∀ x : M, x ∈ₘ (zs 0 ⬝ₘ singM (zs 4)) →
        ((zs 1 ⬝ₘ opairM (zs 2) (zs 3)) ⬝ₘ x) = ((zs 1 ⬝ₘ opairM (singM (zs 4)) (singM (zs 5))) ⬝ₘ x)) := by
      -- 6=x, 7=sing a, 8=sing b, 9=h⬝opair p1 p2, 10=h⬝opair 7 8, 11=9⬝x
      have h12' : Definable M (fun ws : Fin 12 → M => singM (ws 4) = ws 7 ∧ singM (ws 5) = ws 8 ∧
          (ws 1 ⬝ₘ opairM (ws 2) (ws 3)) = ws 9 ∧ (ws 1 ⬝ₘ opairM (ws 7) (ws 8)) = ws 10 ∧
          (ws 9 ⬝ₘ ws 6) = ws 11 ∧ (ws 10 ⬝ₘ ws 6) = ws 11) :=
        (defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7)).and
          ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 8)).and
            ((defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 9)).and
              ((defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 10)).and
                ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 11)).and
                  (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 11))))))
      have hmemS : Definable M (fun ws : Fin 7 → M => ws 6 ∈ₘ (ws 0 ⬝ₘ singM (ws 4))) := by
        have h8 : Definable M (fun us : Fin 8 → M => singM (us 4) = us 7 ∧ us 6 ∈ₘ (us 0 ⬝ₘ us 7)) :=
          (defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7)).and
            (def3_memApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 7))
        exact (Definable.ex h8).iff_of_equiv fun ws => ⟨fun ⟨s, h1, h2⟩ => h1 ▸ h2, fun h => ⟨singM (ws 4), rfl, h⟩⟩
      have heq : Definable M (fun ws : Fin 7 → M => ((ws 1 ⬝ₘ opairM (ws 2) (ws 3)) ⬝ₘ ws 6) = ((ws 1 ⬝ₘ opairM (singM (ws 4)) (singM (ws 5))) ⬝ₘ ws 6)) :=
        (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h12'))))).iff_of_equiv fun ws =>
          ⟨fun ⟨sa, sb, f1, f2, v, h1, h2, h3, h4, h5, h6⟩ => by
             have h1' : singM (ws 4) = sa := h1; have h2' : singM (ws 5) = sb := h2
             have h3' : (ws 1 ⬝ₘ opairM (ws 2) (ws 3)) = f1 := h3; have h4' : (ws 1 ⬝ₘ opairM sa sb) = f2 := h4
             have h5' : (f1 ⬝ₘ ws 6) = v := h5; have h6' : (f2 ⬝ₘ ws 6) = v := h6
             rw [h1', h2', h3', h4', h5', h6'],
           fun h => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h.symm⟩⟩
      exact Definable.all (hmemS.imp heq)
    -- Bind p1 = pair ξ1 ζ1, p2 = pair ξ2 ζ2 on Fin 16
    have h16 : Definable M (fun ys : Fin 16 → M => pairM (ys 10) (ys 11) = ys 14 ∧ pairM (ys 12) (ys 13) = ys 15 ∧
        (∀ x : M, x ∈ₘ (ys 7 ⬝ₘ singM (ys 10)) → ((ys 8 ⬝ₘ opairM (ys 14) (ys 15)) ⬝ₘ x) = ((ys 8 ⬝ₘ opairM (singM (ys 10)) (singM (ys 12))) ⬝ₘ x)) ∧
        (∀ x : M, x ∈ₘ (ys 7 ⬝ₘ singM (ys 11)) → ((ys 8 ⬝ₘ opairM (ys 14) (ys 15)) ⬝ₘ x) = ((ys 8 ⬝ₘ opairM (singM (ys 11)) (singM (ys 13))) ⬝ₘ x))) :=
      (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 14)).and
        ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 15)).and
          ((hside.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 14 | ⟨3, _⟩ => 15 | ⟨4, _⟩ => 10 | ⟨5, _⟩ => 12)).and
            (hside.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 14 | ⟨3, _⟩ => 15 | ⟨4, _⟩ => 11 | ⟨5, _⟩ => 13))))
    have hbody : Definable M (fun ys : Fin 14 → M =>
        (∀ x : M, x ∈ₘ (ys 7 ⬝ₘ singM (ys 10)) → ((ys 8 ⬝ₘ opairM (pairM (ys 10) (ys 11)) (pairM (ys 12) (ys 13))) ⬝ₘ x) = ((ys 8 ⬝ₘ opairM (singM (ys 10)) (singM (ys 12))) ⬝ₘ x)) ∧
        (∀ x : M, x ∈ₘ (ys 7 ⬝ₘ singM (ys 11)) → ((ys 8 ⬝ₘ opairM (pairM (ys 10) (ys 11)) (pairM (ys 12) (ys 13))) ⬝ₘ x) = ((ys 8 ⬝ₘ opairM (singM (ys 11)) (singM (ys 13))) ⬝ₘ x))) :=
      (Definable.ex (Definable.ex h16)).iff_of_equiv fun ys =>
        ⟨fun ⟨p1, p2, h1, h2, hb⟩ => by have h1' : pairM (ys 10) (ys 11) = p1 := h1; have h2' : pairM (ys 12) (ys 13) = p2 := h2; rw [h1', h2']; exact hb,
         fun hb => ⟨pairM (ys 10) (ys 11), pairM (ys 12) (ys 13), rfl, rfl, hb⟩⟩
    exact Definable.all (Definable.all (Definable.all (Definable.all
      (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 10)).imp (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 11)).imp
        (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 12)).imp (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 13)).imp
          ((Definable.mem 10 11).imp ((Definable.mem 12 13).imp hbody)))))))))
  -- Helper on `(v, A, B)` (Fin 3): `v ∈ₘ A ∧ (∀ y, y ∈ₘ B → y ∈ₘ v) ∧ (∀ x, x ∈ₘ A → ¬ x ∈ₘ B → v ⊆ₘ x)`
  have hminTri : Definable M (fun zs : Fin 3 → M => zs 0 ∈ₘ zs 1 ∧ (∀ y : M, y ∈ₘ zs 2 → y ∈ₘ zs 0) ∧
      (∀ x : M, x ∈ₘ zs 1 → ¬ (x ∈ₘ zs 2) → zs 0 ⊆ₘ x)) :=
    (Definable.mem 0 1).and
      ((Definable.all ((Definable.mem 3 2).imp (Definable.mem 3 0))).and
        (Definable.all ((Definable.mem 3 1).imp ((Definable.mem 3 2).not.imp
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3))))))
  have h15 : Definable M (fun xs : Fin 10 → M => ∀ ξ : M, ξ ∈ₘ ω₁ →
      (xs 6 ⬝ₘ ξ) ∈ₘ (xs 7 ⬝ₘ singM ξ) ∧ (∀ y : M, y ∈ₘ (xs 7 ⬝ₘ emptyM M) → y ∈ₘ (xs 6 ⬝ₘ ξ)) ∧
      (∀ x : M, x ∈ₘ (xs 7 ⬝ₘ singM ξ) → ¬ (x ∈ₘ (xs 7 ⬝ₘ emptyM M)) → (xs 6 ⬝ₘ ξ) ⊆ₘ x)) := by
    have h15' : Definable M (fun ys : Fin 15 → M =>
        (ys 6 ⬝ₘ ys 10) = ys 11 ∧ singM (ys 10) = ys 12 ∧ (ys 7 ⬝ₘ ys 12) = ys 13 ∧ (ys 7 ⬝ₘ emptyM M) = ys 14 ∧
        (ys 11 ∈ₘ ys 13 ∧ (∀ y : M, y ∈ₘ ys 14 → y ∈ₘ ys 11) ∧ (∀ x : M, x ∈ₘ ys 13 → ¬ (x ∈ₘ ys 14) → ys 11 ⊆ₘ x))) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 11)).and
        ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 12)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 13)).and
            (((DefFn2.fix_right defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 14)).and
              (hminTri.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 14)))))
    have hbody := (Definable.ex (Definable.ex (Definable.ex (Definable.ex h15')))).iff_of_equiv
      (Q := fun ys : Fin 11 → M => (ys 6 ⬝ₘ ys 10) ∈ₘ (ys 7 ⬝ₘ singM (ys 10)) ∧
        (∀ y : M, y ∈ₘ (ys 7 ⬝ₘ emptyM M) → y ∈ₘ (ys 6 ⬝ₘ ys 10)) ∧
        (∀ x : M, x ∈ₘ (ys 7 ⬝ₘ singM (ys 10)) → ¬ (x ∈ₘ (ys 7 ⬝ₘ emptyM M)) → (ys 6 ⬝ₘ ys 10) ⊆ₘ x)) fun ys =>
      ⟨fun ⟨v, s, A, B, h1, h2, h3, h4, hb⟩ => by
         have h1' : (ys 6 ⬝ₘ ys 10) = v := h1; have h2' : singM (ys 10) = s := h2
         have h3' : (ys 7 ⬝ₘ s) = A := h3; have h4' : (ys 7 ⬝ₘ emptyM M) = B := h4
         rw [h1', h2', h3', h4']; exact hb,
       fun hb => ⟨_, _, _, _, rfl, rfl, rfl, rfl, hb⟩⟩
    exact Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 10)).imp hbody)
  have h16 : Definable M (fun xs : Fin 10 → M => ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
      (xs 6 ⬝ₘ ζ) ∈ₘ (xs 7 ⬝ₘ pairM ξ ζ) ∧ (∀ y : M, y ∈ₘ (xs 7 ⬝ₘ singM ξ) → y ∈ₘ (xs 6 ⬝ₘ ζ)) ∧
      (∀ x : M, x ∈ₘ (xs 7 ⬝ₘ pairM ξ ζ) → ¬ (x ∈ₘ (xs 7 ⬝ₘ singM ξ)) → (xs 6 ⬝ₘ ζ) ⊆ₘ x)) := by
    have h17' : Definable M (fun ys : Fin 17 → M =>
        (ys 6 ⬝ₘ ys 11) = ys 12 ∧ pairM (ys 10) (ys 11) = ys 13 ∧ (ys 7 ⬝ₘ ys 13) = ys 14 ∧
        singM (ys 10) = ys 15 ∧ (ys 7 ⬝ₘ ys 15) = ys 16 ∧
        (ys 12 ∈ₘ ys 14 ∧ (∀ y : M, y ∈ₘ ys 16 → y ∈ₘ ys 12) ∧ (∀ x : M, x ∈ₘ ys 14 → ¬ (x ∈ₘ ys 16) → ys 12 ⊆ₘ x))) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 12)).and
        ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 13)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 14)).and
            ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 15)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 16)).and
                (hminTri.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 14 | ⟨2, _⟩ => 16))))))
    have hbody := (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h17'))))).iff_of_equiv
      (Q := fun ys : Fin 12 → M => (ys 6 ⬝ₘ ys 11) ∈ₘ (ys 7 ⬝ₘ pairM (ys 10) (ys 11)) ∧
        (∀ y : M, y ∈ₘ (ys 7 ⬝ₘ singM (ys 10)) → y ∈ₘ (ys 6 ⬝ₘ ys 11)) ∧
        (∀ x : M, x ∈ₘ (ys 7 ⬝ₘ pairM (ys 10) (ys 11)) → ¬ (x ∈ₘ (ys 7 ⬝ₘ singM (ys 10))) → (ys 6 ⬝ₘ ys 11) ⊆ₘ x)) fun ys =>
      ⟨fun ⟨v, p, A, s, B, h1, h2, h3, h4, h5, hb⟩ => by
         have h1' : (ys 6 ⬝ₘ ys 11) = v := h1; have h2' : pairM (ys 10) (ys 11) = p := h2
         have h3' : (ys 7 ⬝ₘ p) = A := h3; have h4' : singM (ys 10) = s := h4; have h5' : (ys 7 ⬝ₘ s) = B := h5
         rw [h1', h2', h3', h4', h5']; exact hb,
       fun hb => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hb⟩⟩
    exact Definable.all (Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 11)).imp ((Definable.mem 10 11).imp hbody))))
  have h17 : Definable M (fun xs : Fin 10 → M => ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ →
      ((xs 8 ⬝ₘ opairM (singM ξ) (singM ζ)) ⬝ₘ (xs 6 ⬝ₘ ξ)) = (xs 6 ⬝ₘ ζ)) := by
    have h17' : Definable M (fun ys : Fin 17 → M => singM (ys 10) = ys 12 ∧ singM (ys 11) = ys 13 ∧
        (ys 8 ⬝ₘ opairM (ys 12) (ys 13)) = ys 14 ∧ (ys 6 ⬝ₘ ys 10) = ys 15 ∧ (ys 6 ⬝ₘ ys 11) = ys 16 ∧ (ys 14 ⬝ₘ ys 15) = ys 16) :=
      (defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 12)).and
        ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 13)).and
          ((defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 15)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 16)).and
                (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 14 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 16))))))
    have heq := (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h17'))))).iff_of_equiv
      (Q := fun ys : Fin 12 → M => ((ys 8 ⬝ₘ opairM (singM (ys 10)) (singM (ys 11))) ⬝ₘ (ys 6 ⬝ₘ ys 10)) = (ys 6 ⬝ₘ ys 11)) fun ys =>
      ⟨fun ⟨s1, s2, f, a, b, h1, h2, h3, h4, h5, h6⟩ => by
         have h1' : singM (ys 10) = s1 := h1; have h2' : singM (ys 11) = s2 := h2
         have h3' : (ys 8 ⬝ₘ opairM s1 s2) = f := h3; have h4' : (ys 6 ⬝ₘ ys 10) = a := h4; have h5' : (ys 6 ⬝ₘ ys 11) = b := h5
         rw [h1', h2', h3', h4', h5']; exact h6,
       fun h => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩⟩
    exact Definable.all (Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 11)).imp heq)))
  have h18 : Definable M (fun xs : Fin 10 → M => ∀ s : M, s ∈ₘ S2 → ∀ p : M, p ∈ₘ xs 0 → restrictSet p (xs 7 ⬝ₘ s) ∈ₘ xs 0) := by
    have h14' : Definable M (fun ys : Fin 14 → M => (ys 7 ⬝ₘ ys 10) = ys 12 ∧ restrictSet (ys 11) (ys 12) = ys 13 ∧ ys 13 ∈ₘ ys 0) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 12)).and
        ((defFn2_restrictSet.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 13)).and (Definable.mem 13 0))
    have hm := (Definable.ex (Definable.ex h14')).iff_of_equiv
      (Q := fun ys : Fin 12 → M => restrictSet (ys 11) (ys 7 ⬝ₘ ys 10) ∈ₘ ys 0) fun ys =>
      ⟨fun ⟨Ns, r, h1, h2, h3⟩ => by have h1' : (ys 7 ⬝ₘ ys 10) = Ns := h1; have h2' : restrictSet (ys 11) Ns = r := h2; rw [h1', h2']; exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
    exact Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp (Definable.all ((Definable.mem 11 0).imp hm)))
  have h19 : Definable M (fun xs : Fin 10 → M => ∀ s t : M, s ∈ₘ S2 → t ∈ₘ S2 → cardM s = cardM t →
      ∀ p : M, p ∈ₘ xs 0 → domM p ⊆ₘ (xs 7 ⬝ₘ s) → pushCond (xs 8 ⬝ₘ opairM s t) p ∈ₘ xs 0) := by
    have h15' : Definable M (fun ys : Fin 15 → M =>
        (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = ys 13 ∧ pushCond (ys 13) (ys 12) = ys 14 ∧ ys 14 ∈ₘ ys 0) :=
      (defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 11 | ⟨3, _⟩ => 13)).and
        ((defFn2_pushCond.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 13 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 14)).and (Definable.mem 14 0))
    have hm := (Definable.ex (Definable.ex h15')).iff_of_equiv
      (Q := fun ys : Fin 13 → M => pushCond (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) (ys 12) ∈ₘ ys 0) fun ys =>
      ⟨fun ⟨f, q, h1, h2, h3⟩ => by have h1' : (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = f := h1; have h2' : pushCond f (ys 12) = q := h2; rw [h1', h2']; exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
    exact Definable.all (Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 11)).imp
        ((def2_cardEq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11)).imp
          (Definable.all ((Definable.mem 12 0).imp
            ((def3_domSubApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 10)).imp hm)))))))
  have h20 : Definable M (fun xs : Fin 10 → M => ∀ s t : M, s ∈ₘ S2 → t ∈ₘ S2 → cardM s = cardM t →
      ∀ γ₁ γ₂ k p : M, γ₁ ∈ₘ (xs 7 ⬝ₘ s) → γ₂ ∈ₘ (xs 7 ⬝ₘ s) → k ∈ₘ natToM M 3 →
        p ∈ₘ xs 0 → domM p ⊆ₘ (xs 7 ⬝ₘ s) →
        (opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ xs 3 ↔
         opairM (opairM ((xs 8 ⬝ₘ opairM s t) ⬝ₘ γ₁) ((xs 8 ⬝ₘ opairM s t) ⬝ₘ γ₂))
           (opairM k (pushCond (xs 8 ⬝ₘ opairM s t) p)) ∈ₘ xs 3)) := by
    -- 10=s, 11=t, 12=γ₁, 13=γ₂, 14=k, 15=p; bind 16=f, 17=f⬝γ₁, 18=f⬝γ₂, 19=pushCond f p
    have h20' : Definable M (fun ys : Fin 20 → M =>
        (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = ys 16 ∧ (ys 16 ⬝ₘ ys 12) = ys 17 ∧ (ys 16 ⬝ₘ ys 13) = ys 18 ∧
        pushCond (ys 16) (ys 15) = ys 19 ∧ opairM (opairM (ys 17) (ys 18)) (opairM (ys 14) (ys 19)) ∈ₘ ys 3) :=
      (defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 11 | ⟨3, _⟩ => 16)).and
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 17)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 18)).and
            ((defFn2_pushCond.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 19)).and
              (def5_memD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 17 | ⟨2, _⟩ => 18 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 19)))))
    have hrhs := (Definable.ex (Definable.ex (Definable.ex (Definable.ex h20')))).iff_of_equiv
      (Q := fun ys : Fin 16 → M => opairM (opairM ((ys 8 ⬝ₘ opairM (ys 10) (ys 11)) ⬝ₘ ys 12) ((ys 8 ⬝ₘ opairM (ys 10) (ys 11)) ⬝ₘ ys 13))
        (opairM (ys 14) (pushCond (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) (ys 15))) ∈ₘ ys 3) fun ys =>
      ⟨fun ⟨f, a, b, q, h1, h2, h3, h4, h5⟩ => by
         have h1' : (ys 8 ⬝ₘ opairM (ys 10) (ys 11)) = f := h1; have h2' : (f ⬝ₘ ys 12) = a := h2
         have h3' : (f ⬝ₘ ys 13) = b := h3; have h4' : pushCond f (ys 15) = q := h4
         rw [h1', h2', h3', h4']; exact h5,
       fun h => ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩⟩
    have hlhs : Definable M (fun ys : Fin 16 → M => opairM (opairM (ys 12) (ys 13)) (opairM (ys 14) (ys 15)) ∈ₘ ys 3) :=
      def5_memD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 15)
    exact Definable.all (Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 11)).imp
        ((def2_cardEq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11)).imp
          (Definable.all (Definable.all (Definable.all (Definable.all
            ((def3_memApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 10)).imp
              ((def3_memApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 13 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 10)).imp
                (((Def1.mem_const (natToM M 3)).reindex (fun _ : Fin 1 => 14)).imp
                  ((Definable.mem 15 0).imp
                    ((def3_domSubApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 10)).imp
                      (hlhs.iff hrhs))))))))))))))
  have h21 : Definable M (fun xs : Fin 10 → M => IsFuncM (xs 9) ω₁ (xs 0)) :=
    (def3_fix_mid def3_isFuncM ω₁).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 0)
  have h22 : Definable M (fun xs : Fin 10 → M => ∀ ξ : M, ξ ∈ₘ ω₁ → domM (xs 9 ⬝ₘ ξ) ⊆ₘ (xs 7 ⬝ₘ singM ξ)) := by
    have h13' : Definable M (fun ys : Fin 13 → M => (ys 9 ⬝ₘ ys 10) = ys 11 ∧ singM (ys 10) = ys 12 ∧ domM (ys 11) ⊆ₘ (ys 7 ⬝ₘ ys 12)) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 11)).and
        ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 12)).and
          (def3_domSubApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 12)))
    have hb := (Definable.ex (Definable.ex h13')).iff_of_equiv
      (Q := fun ys : Fin 11 → M => domM (ys 9 ⬝ₘ ys 10) ⊆ₘ (ys 7 ⬝ₘ singM (ys 10))) fun ys =>
      ⟨fun ⟨a, s, h1, h2, h3⟩ => by have h1' : (ys 9 ⬝ₘ ys 10) = a := h1; have h2' : singM (ys 10) = s := h2; rw [h1', h2']; exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
    exact Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 10)).imp hb)
  have h23 : Definable M (fun xs : Fin 10 → M => ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ →
      pushCond (xs 8 ⬝ₘ opairM (singM ξ) (singM ζ)) (xs 9 ⬝ₘ ξ) = (xs 9 ⬝ₘ ζ)) := by
    have h17' : Definable M (fun ys : Fin 17 → M => singM (ys 10) = ys 12 ∧ singM (ys 11) = ys 13 ∧
        (ys 8 ⬝ₘ opairM (ys 12) (ys 13)) = ys 14 ∧ (ys 9 ⬝ₘ ys 10) = ys 15 ∧ (ys 9 ⬝ₘ ys 11) = ys 16 ∧ pushCond (ys 14) (ys 15) = ys 16) :=
      (defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 12)).and
        ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 13)).and
          ((defFn3_hOp.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 15)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 16)).and
                (defFn2_pushCond.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 14 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 16))))))
    have hb := (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h17'))))).iff_of_equiv
      (Q := fun ys : Fin 12 → M => pushCond (ys 8 ⬝ₘ opairM (singM (ys 10)) (singM (ys 11))) (ys 9 ⬝ₘ ys 10) = (ys 9 ⬝ₘ ys 11)) fun ys =>
      ⟨fun ⟨s1, s2, f, a, b, h1, h2, h3, h4, h5, h6⟩ => by
         have h1' : singM (ys 10) = s1 := h1; have h2' : singM (ys 11) = s2 := h2
         have h3' : (ys 8 ⬝ₘ opairM s1 s2) = f := h3; have h4' : (ys 9 ⬝ₘ ys 10) = a := h4; have h5' : (ys 9 ⬝ₘ ys 11) = b := h5
         rw [h1', h2', h3', h4', h5']; exact h6,
       fun h => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩⟩
    exact Definable.all (Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 10)).imp
      (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 11)).imp hb)))
  have h24 : Definable M (fun xs : Fin 10 → M =>
      ∀ p : M, p ∈ₘ xs 0 → domM p ⊆ₘ (xs 7 ⬝ₘ singM (emptyM M)) → pleIter p (xs 9 ⬝ₘ emptyM M) →
        ∃ p₁ p₂ : M, p₁ ∈ₘ xs 0 ∧ p₂ ∈ₘ xs 0 ∧
          domM p₁ ⊆ₘ (xs 7 ⬝ₘ singM (emptyM M)) ∧ domM p₂ ⊆ₘ (xs 7 ⬝ₘ singM (emptyM M)) ∧
          pleIter p₁ p ∧ pleIter p₂ p ∧
          ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
            ∃ q₁ q₂ : M, q₁ ∈ₘ xs 0 ∧ q₂ ∈ₘ xs 0 ∧
              domM q₁ ⊆ₘ (xs 7 ⬝ₘ pairM ξ ζ) ∧ domM q₂ ⊆ₘ (xs 7 ⬝ₘ pairM ξ ζ) ∧
              opairM (opairM (xs 6 ⬝ₘ ξ) (xs 6 ⬝ₘ ζ)) (opairM (xs 4) q₁) ∈ₘ xs 3 ∧
              opairM (opairM (xs 6 ⬝ₘ ξ) (xs 6 ⬝ₘ ζ)) (opairM (xs 5) q₂) ∈ₘ xs 3 ∧
              restrictSet q₁ (xs 7 ⬝ₘ singM ξ) = pushCond (xs 8 ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) p₁ ∧
              restrictSet q₁ (xs 7 ⬝ₘ singM ζ) = pushCond (xs 8 ⬝ₘ opairM (singM (emptyM M)) (singM ζ)) p₂ ∧
              restrictSet q₂ (xs 7 ⬝ₘ singM ξ) = pushCond (xs 8 ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) p₂ ∧
              restrictSet q₂ (xs 7 ⬝ₘ singM ζ) = pushCond (xs 8 ⬝ₘ opairM (singM (emptyM M)) (singM ζ)) p₁) := by
    have hdom0 : Def2 M (fun p N => domM p ⊆ₘ (N ⬝ₘ singM (emptyM M))) :=
      (def3_fix_right def3_domSubApp (singM (emptyM M)))
    have hple0 : Def2 M (fun p r => pleIter p (r ⬝ₘ emptyM M)) := by
      have h3' : Definable M (fun zs : Fin 3 → M => (zs 1 ⬝ₘ emptyM M) = zs 2 ∧ pleIter (zs 0) (zs 2)) :=
        ((DefFn2.fix_right defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
          (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2))
      exact (Definable.ex h3').iff_of_equiv fun zs =>
        ⟨fun ⟨a, h1, h2⟩ => by have h1' : (zs 1 ⬝ₘ emptyM M) = a := h1; dsimp only; rw [h1']; exact h2,
         fun h => ⟨zs 1 ⬝ₘ emptyM M, rfl, h⟩⟩
    have hdomP : Definable M (fun zs : Fin 4 → M => domM (zs 0) ⊆ₘ (zs 1 ⬝ₘ pairM (zs 2) (zs 3))) := by
      have h5' : Definable M (fun us : Fin 5 → M => pairM (us 2) (us 3) = us 4 ∧ domM (us 0) ⊆ₘ (us 1 ⬝ₘ us 4)) :=
        (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
          (def3_domSubApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4))
      exact (Definable.ex h5').iff_of_equiv fun zs => ⟨fun ⟨pr, h1, h2⟩ => h1 ▸ h2, fun h => ⟨pairM (zs 2) (zs 3), rfl, h⟩⟩
    have hcol : Definable M (fun zs : Fin 6 → M => opairM (opairM (zs 1 ⬝ₘ zs 2) (zs 1 ⬝ₘ zs 3)) (opairM (zs 4) (zs 5)) ∈ₘ zs 0) := by
      have h8' : Definable M (fun us : Fin 8 → M => (us 1 ⬝ₘ us 2) = us 6 ∧ (us 1 ⬝ₘ us 3) = us 7 ∧
          opairM (opairM (us 6) (us 7)) (opairM (us 4) (us 5)) ∈ₘ us 0) :=
        (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 6)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 7)).and
            (def5_memD.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 5)))
      exact (Definable.ex (Definable.ex h8')).iff_of_equiv fun zs =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : (zs 1 ⬝ₘ zs 2) = a := h1; have h2' : (zs 1 ⬝ₘ zs 3) = b := h2; rw [h1', h2']; exact h3,
         fun h => ⟨_, _, rfl, rfl, h⟩⟩
    -- Helper on `(q, p', N, h, α)` (Fin 5): `restrictSet q (N ⬝ₘ singM α) = pushCond (h ⬝ₘ opairM (singM ∅) (singM α)) p'`
    have hresEq : Definable M (fun zs : Fin 5 → M =>
        restrictSet (zs 0) (zs 2 ⬝ₘ singM (zs 4)) = pushCond (zs 3 ⬝ₘ opairM (singM (emptyM M)) (singM (zs 4))) (zs 1)) := by
      -- 5=sing α, 6=N⬝5, 7=opair (sing ∅) 5, 8=h⬝7, 9=restrictSet q 6
      have h10' : Definable M (fun us : Fin 10 → M => singM (us 4) = us 5 ∧ (us 2 ⬝ₘ us 5) = us 6 ∧
          opairM (singM (emptyM M)) (us 5) = us 7 ∧ (us 3 ⬝ₘ us 7) = us 8 ∧
          restrictSet (us 0) (us 6) = us 9 ∧ pushCond (us 8) (us 1) = us 9) :=
        (defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
            (((DefFn2.fix_left defFn2_opairM (singM (emptyM M))).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8)).and
                ((defFn2_restrictSet.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 9)).and
                  (defFn2_pushCond.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 9))))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h10'))))).iff_of_equiv fun zs =>
        ⟨fun ⟨s, Ns, op, f, r0, h1, h2, h3, h4, h5, h6⟩ => by
           have h1' : singM (zs 4) = s := h1; have h2' : (zs 2 ⬝ₘ s) = Ns := h2
           have h3' : opairM (singM (emptyM M)) s = op := h3; have h4' : (zs 3 ⬝ₘ op) = f := h4
           have h5' : restrictSet (zs 0) Ns = r0 := h5; have h6' : pushCond f (zs 1) = r0 := h6
           rw [h1', h2', h3', h4', h5', h6'],
         fun h => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h.symm⟩⟩
    -- Variables: 0..9 + 10=p, 11=p₁, 12=p₂, 13=ξ, 14=ζ, 15=q₁, 16=q₂
    have hqInner : Definable M (fun ys : Fin 17 → M =>
        ys 15 ∈ₘ ys 0 ∧ ys 16 ∈ₘ ys 0 ∧
        domM (ys 15) ⊆ₘ (ys 7 ⬝ₘ pairM (ys 13) (ys 14)) ∧ domM (ys 16) ⊆ₘ (ys 7 ⬝ₘ pairM (ys 13) (ys 14)) ∧
        opairM (opairM (ys 6 ⬝ₘ ys 13) (ys 6 ⬝ₘ ys 14)) (opairM (ys 4) (ys 15)) ∈ₘ ys 3 ∧
        opairM (opairM (ys 6 ⬝ₘ ys 13) (ys 6 ⬝ₘ ys 14)) (opairM (ys 5) (ys 16)) ∈ₘ ys 3 ∧
        restrictSet (ys 15) (ys 7 ⬝ₘ singM (ys 13)) = pushCond (ys 8 ⬝ₘ opairM (singM (emptyM M)) (singM (ys 13))) (ys 11) ∧
        restrictSet (ys 15) (ys 7 ⬝ₘ singM (ys 14)) = pushCond (ys 8 ⬝ₘ opairM (singM (emptyM M)) (singM (ys 14))) (ys 12) ∧
        restrictSet (ys 16) (ys 7 ⬝ₘ singM (ys 13)) = pushCond (ys 8 ⬝ₘ opairM (singM (emptyM M)) (singM (ys 13))) (ys 12) ∧
        restrictSet (ys 16) (ys 7 ⬝ₘ singM (ys 14)) = pushCond (ys 8 ⬝ₘ opairM (singM (emptyM M)) (singM (ys 14))) (ys 11)) :=
      (Definable.mem 15 0).and ((Definable.mem 16 0).and
        ((hdomP.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14)).and
          ((hdomP.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14)).and
            ((hcol.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 15)).and
              ((hcol.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 13 | ⟨3, _⟩ => 14 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 16)).and
                ((hresEq.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 8 | ⟨4, _⟩ => 13)).and
                  ((hresEq.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 8 | ⟨4, _⟩ => 14)).and
                    ((hresEq.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 8 | ⟨4, _⟩ => 13)).and
                      (hresEq.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 8 | ⟨4, _⟩ => 14))))))))))
    have hallPair := Definable.all (Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 13)).imp
      (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 14)).imp ((Definable.mem 13 14).imp (Definable.ex (Definable.ex hqInner))))))
    have hpBody := (Definable.mem 11 0).and ((Definable.mem 12 0).and
      ((hdom0.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 7)).and
        ((hdom0.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 7)).and
          ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 10)).and
            ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 10)).and hallPair)))))
    exact Definable.all ((Definable.mem 10 0).imp
      ((hdom0.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 7)).imp
        ((hple0.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 9)).imp (Definable.ex (Definable.ex hpBody)))))
  have hall10 := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and (h10.and
    (h11.and (h12.and (h13.and (h14.and (h15.and (h16.and (h17.and (h18.and (h19.and (h20.and
      (h21.and (h22.and (h23.and h24))))))))))))))))))))))
  have hbind :=
    (defFn1_sbD.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
      ((defFn1_sbE1.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
        ((defFn1_sbE2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)).and
          ((defFn1_sbTheta.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6)).and
            ((defFn1_sbN.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 7)).and
              ((defFn1_sbH.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 8)).and
                ((defFn1_sbR.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 9)).and hall10))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex hbind))))))).iff_of_equiv fun xs =>
    ⟨fun ⟨D, e1, e2, θ, N, h, r, h1', h2', h3', h4', h5', h6', h7', hb⟩ => by
       have h1'' : sbD (xs 2) = D := h1'; have h2'' : sbE1 (xs 2) = e1 := h2'; have h3'' : sbE2 (xs 2) = e2 := h3'
       have h4'' : sbTheta (xs 2) = θ := h4'; have h5'' : sbN (xs 2) = N := h5'; have h6'' : sbH (xs 2) = h := h6'
       have h7'' : sbR (xs 2) = r := h7'
       dsimp only [IsSBStageDataM]; rw [h1'', h2'', h3'', h4'', h5'', h6'', h7'']; exact hb,
     fun hb => ⟨sbD (xs 2), sbE1 (xs 2), sbE2 (xs 2), sbTheta (xs 2), sbN (xs 2), sbH (xs 2), sbR (xs 2),
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb⟩⟩

private lemma defFn1_iterPseq : DefFn1 M (iterPseq (M := M)) :=
  defFn1_fstM.iff_of_equiv fun _ _ => Iff.rfl
private lemma defFn1_iterEseq : DefFn1 M (iterEseq (M := M)) :=
  (DefFn1.comp defFn1_sndM defFn1_fstM).iff_of_equiv fun _ _ => Iff.rfl
private lemma defFn1_iterDseq : DefFn1 M (iterDseq (M := M)) :=
  (DefFn1.comp defFn1_sndM defFn1_sndM).iff_of_equiv fun _ _ => Iff.rfl

lemma def2_isShelahIterM : Def2 M (IsShelahIterM (M := M)) := by
  -- 0=α, 1=Q, 2=Pseq, 3=eseq, 4=dataseq
  have c1 : Definable M (fun xs : Fin 5 → M => IsOrdinalM (xs 0)) :=
    def1_isOrdinalM.reindex (fun _ : Fin 1 => 0)
  have hmemSucc : Def2 M (fun j α => j ∈ₘ succOrdM α) := by
    have h3 : Definable M (fun ys : Fin 3 → M => succOrdM (ys 1) = ys 2 ∧ ys 0 ∈ₘ ys 2) :=
      (defFn1_succOrdM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and (Definable.mem 0 2)
    exact (Definable.ex h3).iff_of_equiv fun ys =>
      ⟨fun ⟨s, h1, h2⟩ => by have h1' : succOrdM (ys 1) = s := h1; dsimp only; rw [h1']; exact h2,
       fun h => ⟨succOrdM (ys 1), rfl, h⟩⟩
  have c2 : Definable M (fun xs : Fin 5 → M => ∀ j : M, j ∈ₘ succOrdM (xs 0) → opairM j (xs 2 ⬝ₘ j) ∈ₘ xs 2) := by
    have h7 : Definable M (fun ys : Fin 7 → M => (ys 2 ⬝ₘ ys 5) = ys 6 ∧ opairM (ys 5) (ys 6) ∈ₘ ys 2) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
        (def3_mem_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6))
    have hm := (Definable.ex h7).iff_of_equiv (Q := fun ys : Fin 6 → M => opairM (ys 5) (ys 2 ⬝ₘ ys 5) ∈ₘ ys 2) fun ys =>
      ⟨fun ⟨v, h1, h2⟩ => h1 ▸ h2, fun h => ⟨ys 2 ⬝ₘ ys 5, rfl, h⟩⟩
    exact Definable.all ((hmemSucc.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 0)).imp hm)
  have c3 : Definable M (fun xs : Fin 5 → M => ∀ j₁ j₂ : M, j₁ ∈ₘ succOrdM (xs 0) → opairM j₁ j₂ ∈ₘ xs 2 → j₂ = (xs 2 ⬝ₘ j₁)) :=
    Definable.all (Definable.all ((hmemSucc.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 0)).imp
      ((def3_mem_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).imp
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).iff_of_equiv fun _ => eq_comm))))
  have c4 : Definable M (fun xs : Fin 5 → M => IsFuncM (xs 3) (xs 0) (natToM M 2)) :=
    (def3_fix_right def3_isFuncM (natToM M 2)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0)
  have c5 : Definable M (fun xs : Fin 5 → M => ∀ β : M, β ∈ₘ xs 0 → (xs 3 ⬝ₘ β) = natToM M 1 →
      IsSBStageDataM (xs 2 ⬝ₘ β) β (xs 4 ⬝ₘ β)) := by
    have h8 : Definable M (fun ys : Fin 8 → M => (ys 2 ⬝ₘ ys 5) = ys 6 ∧ (ys 4 ⬝ₘ ys 5) = ys 7 ∧ IsSBStageDataM (ys 6) (ys 5) (ys 7)) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7)).and
          (def3_isSBStageDataM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7)))
    have hsb := (Definable.ex (Definable.ex h8)).iff_of_equiv
      (Q := fun ys : Fin 6 → M => IsSBStageDataM (ys 2 ⬝ₘ ys 5) (ys 5) (ys 4 ⬝ₘ ys 5)) fun ys =>
      ⟨fun ⟨P, d, h1, h2, h3⟩ => by have h1' : (ys 2 ⬝ₘ ys 5) = P := h1; have h2' : (ys 4 ⬝ₘ ys 5) = d := h2; rw [h1', h2']; exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
    exact Definable.all ((Definable.mem 5 0).imp
      (((defFn2_eq_const defFn2_appM (natToM M 1)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).imp hsb))
  have c6 : Definable M (fun xs : Fin 5 → M => ∀ j : M, j ∈ₘ succOrdM (xs 0) → ∀ p : M, p ∈ₘ (xs 2 ⬝ₘ j) ↔
      p ∈ₘ finPartFunsM j ∧
      ∀ β : M, β ∈ₘ domM p →
        ((xs 3 ⬝ₘ β) = emptyM M → (p ⬝ₘ β) ∈ₘ cohenCondsM M) ∧
        ((xs 3 ⬝ₘ β) = natToM M 1 → ValidSBCoordM (xs 2 ⬝ₘ β) (xs 4 ⬝ₘ β) p β)) := by
    -- 5=j, 6=p, 7=β
    have hfinPF : Definable M (fun ys : Fin 7 → M => ys 6 ∈ₘ finPartFunsM (ys 5)) := by
      have h8 : Definable M (fun zs : Fin 8 → M => finPartFunsM (zs 5) = zs 7 ∧ zs 6 ∈ₘ zs 7) :=
        (defFn1_finPartFunsM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7)).and (Definable.mem 6 7)
      exact (Definable.ex h8).iff_of_equiv fun ys => ⟨fun ⟨f, h1, h2⟩ => h1 ▸ h2, fun h => ⟨finPartFunsM (ys 5), rfl, h⟩⟩
    have hmemDom : Def2 M (fun β p => β ∈ₘ domM p) := by
      have h3 : Definable M (fun zs : Fin 3 → M => domM (zs 1) = zs 2 ∧ zs 0 ∈ₘ zs 2) :=
        (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and (Definable.mem 0 2)
      exact (Definable.ex h3).iff_of_equiv fun zs =>
        ⟨fun ⟨d, h1, h2⟩ => by have h1' : domM (zs 1) = d := h1; dsimp only; rw [h1']; exact h2,
         fun h => ⟨domM (zs 1), rfl, h⟩⟩
    have hcoh : Definable M (fun ys : Fin 8 → M => (ys 6 ⬝ₘ ys 7) ∈ₘ cohenCondsM M) := by
      have h9 : Definable M (fun zs : Fin 9 → M => (zs 6 ⬝ₘ zs 7) = zs 8 ∧ zs 8 ∈ₘ cohenCondsM M) :=
        (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8)).and
          ((Def1.mem_const (cohenCondsM M)).reindex (fun _ : Fin 1 => 8))
      exact (Definable.ex h9).iff_of_equiv fun ys => ⟨fun ⟨v, h1, h2⟩ => h1 ▸ h2, fun h => ⟨ys 6 ⬝ₘ ys 7, rfl, h⟩⟩
    have hvsb : Definable M (fun ys : Fin 8 → M => ValidSBCoordM (ys 2 ⬝ₘ ys 7) (ys 4 ⬝ₘ ys 7) (ys 6) (ys 7)) := by
      have h10 : Definable M (fun zs : Fin 10 → M => (zs 2 ⬝ₘ zs 7) = zs 8 ∧ (zs 4 ⬝ₘ zs 7) = zs 9 ∧ ValidSBCoordM (zs 8) (zs 9) (zs 6) (zs 7)) :=
        (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 9)).and
            (def4_validSBCoordM.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 7)))
      exact (Definable.ex (Definable.ex h10)).iff_of_equiv fun ys =>
        ⟨fun ⟨P, d, h1, h2, h3⟩ => by have h1' : (ys 2 ⬝ₘ ys 7) = P := h1; have h2' : (ys 4 ⬝ₘ ys 7) = d := h2; rw [h1', h2']; exact h3,
         fun h => ⟨_, _, rfl, rfl, h⟩⟩
    have hcoords : Definable M (fun ys : Fin 7 → M => ∀ β : M, β ∈ₘ domM (ys 6) →
        ((ys 3 ⬝ₘ β) = emptyM M → (ys 6 ⬝ₘ β) ∈ₘ cohenCondsM M) ∧
        ((ys 3 ⬝ₘ β) = natToM M 1 → ValidSBCoordM (ys 2 ⬝ₘ β) (ys 4 ⬝ₘ β) (ys 6) β)) :=
      Definable.all ((hmemDom.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 6)).imp
        ((((defFn2_eq_const defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7)).imp hcoh).and
          (((defFn2_eq_const defFn2_appM (natToM M 1)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7)).imp hvsb)))
    exact Definable.all ((hmemSucc.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 0)).imp
      (Definable.all ((def3_memApp.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5)).iff (hfinPF.and hcoords))))
  have h5_all := (defFn1_iterPseq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
    ((defFn1_iterEseq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
      ((defFn1_iterDseq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
        (c1.and (c2.and (c3.and (c4.and (c5.and c6)))))))
  exact (Definable.ex (Definable.ex (Definable.ex h5_all))).iff_of_equiv fun xs =>
    ⟨fun ⟨P, e, d, h1, h2, h3, hb⟩ => by
       have h1' : iterPseq (xs 1) = P := h1; have h2' : iterEseq (xs 1) = e := h2; have h3' : iterDseq (xs 1) = d := h3
       dsimp only [IsShelahIterM]; rw [h1', h2', h3']; exact hb,
     fun hb => ⟨iterPseq (xs 1), iterEseq (xs 1), iterDseq (xs 1), rfl, rfl, rfl, hb⟩⟩

lemma def2_isCleanShelahIterM : Def2 M (IsCleanShelahIterM (M := M)) := by
  set S2 := subLe2M (succCardM (omegaM M))
  set S2xS2 := prodM S2 S2
  -- 0=α, 1=Q, 2=Pseq, 3=eseq, 4=dataseq
  have hmemSucc : Def2 M (fun j α => j ∈ₘ succOrdM α) := by
    have h3 : Definable M (fun ys : Fin 3 → M => succOrdM (ys 1) = ys 2 ∧ ys 0 ∈ₘ ys 2) :=
      (defFn1_succOrdM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and (Definable.mem 0 2)
    exact (Definable.ex h3).iff_of_equiv fun ys =>
      ⟨fun ⟨s, h1, h2⟩ => by have h1' : succOrdM (ys 1) = s := h1; dsimp only; rw [h1']; exact h2,
       fun h => ⟨succOrdM (ys 1), rfl, h⟩⟩
  have h1 : Definable M (fun xs : Fin 5 → M => IsShelahIterM (xs 0) (xs 1)) :=
    def2_isShelahIterM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)
  have h2 : Definable M (fun xs : Fin 5 → M => ∀ r : M, r ∈ₘ xs 2 → ∃ j : M, j ∈ₘ succOrdM (xs 0) ∧ r = opairM j (xs 2 ⬝ₘ j)) := by
    have h8 : Definable M (fun ys : Fin 8 → M => (ys 2 ⬝ₘ ys 6) = ys 7 ∧ opairM (ys 6) (ys 7) = ys 5) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
        (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 5))
    have heq := (Definable.ex h8).iff_of_equiv (Q := fun ys : Fin 7 → M => ys 5 = opairM (ys 6) (ys 2 ⬝ₘ ys 6)) fun ys =>
      ⟨fun ⟨v, h1, h2⟩ => by have h1' : (ys 2 ⬝ₘ ys 6) = v := h1; rw [h1']; exact h2.symm,
       fun h => ⟨ys 2 ⬝ₘ ys 6, rfl, h.symm⟩⟩
    exact Definable.all ((Definable.mem 5 2).imp (Definable.ex
      ((hmemSucc.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 0)).and heq)))
  have h3 : Definable M (fun xs : Fin 5 → M => ∀ β : M, β ∈ₘ xs 0 → opairM β (xs 4 ⬝ₘ β) ∈ₘ xs 4) := by
    have h7 : Definable M (fun ys : Fin 7 → M => (ys 4 ⬝ₘ ys 5) = ys 6 ∧ opairM (ys 5) (ys 6) ∈ₘ ys 4) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
        (def3_mem_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6))
    have hm := (Definable.ex h7).iff_of_equiv (Q := fun ys : Fin 6 → M => opairM (ys 5) (ys 4 ⬝ₘ ys 5) ∈ₘ ys 4) fun ys =>
      ⟨fun ⟨v, h1, h2⟩ => h1 ▸ h2, fun h => ⟨ys 4 ⬝ₘ ys 5, rfl, h⟩⟩
    exact Definable.all ((Definable.mem 5 0).imp hm)
  have h4 : Definable M (fun xs : Fin 5 → M => ∀ r : M, r ∈ₘ xs 4 → ∃ β : M, β ∈ₘ xs 0 ∧ r = opairM β (xs 4 ⬝ₘ β)) := by
    have h8 : Definable M (fun ys : Fin 8 → M => (ys 4 ⬝ₘ ys 6) = ys 7 ∧ opairM (ys 6) (ys 7) = ys 5) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
        (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 5))
    have heq := (Definable.ex h8).iff_of_equiv (Q := fun ys : Fin 7 → M => ys 5 = opairM (ys 6) (ys 4 ⬝ₘ ys 6)) fun ys =>
      ⟨fun ⟨v, h1, h2⟩ => by have h1' : (ys 4 ⬝ₘ ys 6) = v := h1; rw [h1']; exact h2.symm,
       fun h => ⟨ys 4 ⬝ₘ ys 6, rfl, h.symm⟩⟩
    exact Definable.all ((Definable.mem 5 4).imp (Definable.ex ((Definable.mem 6 0).and heq)))
  have h5 : Definable M (fun xs : Fin 5 → M => ∀ β : M, β ∈ₘ xs 0 → (xs 3 ⬝ₘ β) = emptyM M → (xs 4 ⬝ₘ β) = emptyM M) :=
    Definable.all ((Definable.mem 5 0).imp
      (((defFn2_eq_const defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).imp
        ((defFn2_eq_const defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5))))
  have h6 : Definable M (fun xs : Fin 5 → M => ∀ β : M, β ∈ₘ xs 0 → (xs 3 ⬝ₘ β) = natToM M 1 →
      (sbH (xs 4 ⬝ₘ β)) ⊆ₘ prodM S2xS2 (powersetM (prodM β β)) ∧
      (xs 4 ⬝ₘ β) = packSBData (sbD (xs 4 ⬝ₘ β)) (sbE1 (xs 4 ⬝ₘ β)) (sbE2 (xs 4 ⬝ₘ β))
        (sbTheta (xs 4 ⬝ₘ β)) (sbN (xs 4 ⬝ₘ β)) (sbH (xs 4 ⬝ₘ β)) (sbR (xs 4 ⬝ₘ β)) ∧
      (∀ u : M, u ∈ₘ S2 → CardLeM (sbN (xs 4 ⬝ₘ β) ⬝ₘ u) (succCardM (omegaM M)))) := by
    have hsubH : Def2 M (fun d β => sbH d ⊆ₘ prodM S2xS2 (powersetM (prodM β β))) := by
      have h6' : Definable M (fun zs : Fin 6 → M => sbH (zs 0) = zs 2 ∧ prodM (zs 1) (zs 1) = zs 3 ∧
          powersetM (zs 3) = zs 4 ∧ prodM S2xS2 (zs 4) = zs 5 ∧ zs 2 ⊆ₘ zs 5) :=
        (defFn1_sbH.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((defFn2_prodM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
            ((defFn1_powersetM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
              (((DefFn2.fix_left defFn2_prodM S2xS2).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
                (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6')))).iff_of_equiv fun zs =>
        ⟨fun ⟨H, b2, pb, pr, h1, h2, h3, h4, h5⟩ => by
           have h1' : sbH (zs 0) = H := h1; have h2' : prodM (zs 1) (zs 1) = b2 := h2
           have h3' : powersetM b2 = pb := h3; have h4' : prodM S2xS2 pb = pr := h4
           dsimp only; rw [h1', h2', h3', h4']; exact h5,
         fun h => ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩⟩
    have hpack : Def1 M (fun d => d = packSBData (sbD d) (sbE1 d) (sbE2 d) (sbTheta d) (sbN d) (sbH d) (sbR d)) := by
      -- Notice `d = packSBData ...` iff `d = opairM (fstM d) (sndM d)` recursively 6 times!
      have hisOp : Def1 M (fun x => x = opairM (fstM x) (sndM x)) := by
        have h3 : Definable M (fun zs : Fin 3 → M => fstM (zs 0) = zs 1 ∧ sndM (zs 0) = zs 2 ∧ opairM (zs 1) (zs 2) = zs 0) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
            ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
              (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0)))
        exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun zs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : fstM (zs 0) = a := h1; have h2' : sndM (zs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3.symm,
           fun h => ⟨fstM (zs 0), sndM (zs 0), rfl, rfl, h.symm⟩⟩
      have h6op : Def1 M (fun d => d = opairM (fstM d) (sndM d) ∧ sndM d = opairM (fstM (sndM d)) (sndM (sndM d)) ∧
          sndM (sndM d) = opairM (fstM (sndM (sndM d))) (sndM (sndM (sndM d))) ∧
          sndM (sndM (sndM d)) = opairM (fstM (sndM (sndM (sndM d)))) (sndM (sndM (sndM (sndM d)))) ∧
          sndM (sndM (sndM (sndM d))) = opairM (fstM (sndM (sndM (sndM (sndM d))))) (sndM (sndM (sndM (sndM (sndM d))))) ∧
          sndM (sndM (sndM (sndM (sndM d)))) = opairM (fstM (sndM (sndM (sndM (sndM (sndM d)))))) (sndM (sndM (sndM (sndM (sndM (sndM d))))))) :=
        hisOp.and ((Def1.comp_fn defFn1_sndM hisOp).and
          ((Def1.comp_fn (DefFn1.comp defFn1_sndM defFn1_sndM) hisOp).and
            ((Def1.comp_fn (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) hisOp).and
              ((Def1.comp_fn (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_sndM) hisOp).and
                (Def1.comp_fn (DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) defFn1_sndM) defFn1_sndM) defFn1_sndM) hisOp)))))
      exact h6op.iff_of_equiv fun d => by
        constructor
        · rintro ⟨e1, e2, e3, e4, e5, e6⟩
          dsimp only [packSBData, sbD, sbE1, sbE2, sbTheta, sbN, sbH, sbR]
          rw [← e6, ← e5, ← e4, ← e3, ← e2, ← e1]
        · intro heq
          set a1 := sbD d; set a2 := sbE1 d; set a3 := sbE2 d
          set a4 := sbTheta d; set a5 := sbN d; set a6 := sbH d; set a7 := sbR d
          have hd : d = packSBData a1 a2 a3 a4 a5 a6 a7 := heq
          rw [hd]; simp [packSBData]
    have hNcard : Def1 M (fun d => ∀ u : M, u ∈ₘ S2 → CardLeM (sbN d ⬝ₘ u) (succCardM (omegaM M))) := by
      set ω₁ := succCardM (omegaM M)
      have hω₁_card : IsCardinalM ω₁ := (succCardM_spec (omegaM_isCardinal (M := M))).1
      have hcle : Def1 M (fun A => CardLeM A ω₁) :=
        (Def1.comp_fn defFn1_cardM (Def1.of_def2_right ω₁ def2_subM)).iff_of_equiv fun A => by
          have h := cardM_le_iff (X := A) (Y := ω₁); rw [cardM_eq_self hω₁_card] at h; exact h
      have h3 : Definable M (fun zs : Fin 3 → M => sbN (zs 0) = zs 2 ∧ CardLeM (zs 2 ⬝ₘ zs 1) ω₁) := by
        have h4 : Definable M (fun us : Fin 4 → M => (us 2 ⬝ₘ us 1) = us 3 ∧ CardLeM (us 3) ω₁) :=
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
            (hcle.reindex (fun _ : Fin 1 => 3))
        have hcl' := (Definable.ex h4).iff_of_equiv (Q := fun zs : Fin 3 → M => CardLeM (zs 2 ⬝ₘ zs 1) ω₁) fun zs =>
          ⟨fun ⟨v, hv, hc⟩ => by have hv' : (zs 2 ⬝ₘ zs 1) = v := hv; rw [hv']; exact hc,
           fun hc => ⟨zs 2 ⬝ₘ zs 1, rfl, hc⟩⟩
        exact (defFn1_sbN.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and hcl'
      have h2 := (Definable.ex h3).iff_of_equiv (Q := fun zs : Fin 2 → M => CardLeM (sbN (zs 0) ⬝ₘ zs 1) ω₁) fun zs =>
        ⟨fun ⟨N, hN, hc⟩ => by have hN' : sbN (zs 0) = N := hN; rw [hN']; exact hc,
         fun hc => ⟨sbN (zs 0), rfl, hc⟩⟩
      exact Definable.all (((Def1.mem_const S2).reindex (fun _ : Fin 1 => 1)).imp h2)
    have h7 : Definable M (fun ys : Fin 7 → M => (ys 4 ⬝ₘ ys 5) = ys 6 ∧
        sbH (ys 6) ⊆ₘ prodM S2xS2 (powersetM (prodM (ys 5) (ys 5))) ∧
        ys 6 = packSBData (sbD (ys 6)) (sbE1 (ys 6)) (sbE2 (ys 6)) (sbTheta (ys 6)) (sbN (ys 6)) (sbH (ys 6)) (sbR (ys 6)) ∧
        (∀ u : M, u ∈ₘ S2 → CardLeM (sbN (ys 6) ⬝ₘ u) (succCardM (omegaM M)))) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
        ((hsubH.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5)).and
          ((hpack.reindex (fun _ : Fin 1 => 6)).and (hNcard.reindex (fun _ : Fin 1 => 6))))
    have hbody := (Definable.ex h7).iff_of_equiv
      (Q := fun ys : Fin 6 → M => sbH (ys 4 ⬝ₘ ys 5) ⊆ₘ prodM S2xS2 (powersetM (prodM (ys 5) (ys 5))) ∧
        (ys 4 ⬝ₘ ys 5) = packSBData (sbD (ys 4 ⬝ₘ ys 5)) (sbE1 (ys 4 ⬝ₘ ys 5)) (sbE2 (ys 4 ⬝ₘ ys 5))
          (sbTheta (ys 4 ⬝ₘ ys 5)) (sbN (ys 4 ⬝ₘ ys 5)) (sbH (ys 4 ⬝ₘ ys 5)) (sbR (ys 4 ⬝ₘ ys 5)) ∧
        (∀ u : M, u ∈ₘ S2 → CardLeM (sbN (ys 4 ⬝ₘ ys 5) ⬝ₘ u) (succCardM (omegaM M)))) fun ys =>
      ⟨fun ⟨d, hd, hb⟩ => by have hd' : (ys 4 ⬝ₘ ys 5) = d := hd; rw [hd']; exact hb,
       fun hb => ⟨ys 4 ⬝ₘ ys 5, rfl, hb⟩⟩
    exact Definable.all ((Definable.mem 5 0).imp
      (((defFn2_eq_const defFn2_appM (natToM M 1)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).imp hbody))
  have h7 : Definable M (fun xs : Fin 5 → M => xs 1 = packIter (xs 2) (xs 3) (xs 4)) := by
    have h6' : Definable M (fun ys : Fin 6 → M => opairM (ys 3) (ys 4) = ys 5 ∧ opairM (ys 2) (ys 5) = ys 1) :=
      (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)).and
        (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 1))
    exact (Definable.ex h6').iff_of_equiv fun xs =>
      ⟨fun ⟨p, h1, h2⟩ => by have h1' : opairM (xs 3) (xs 4) = p := h1; dsimp only [packIter]; rw [h1']; exact h2.symm,
       fun h => ⟨opairM (xs 3) (xs 4), rfl, h.symm⟩⟩
  have h5_all := (defFn1_iterPseq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
    ((defFn1_iterEseq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
      ((defFn1_iterDseq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
        (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7))))))))
  exact (Definable.ex (Definable.ex (Definable.ex h5_all))).iff_of_equiv fun xs =>
    ⟨fun ⟨P, e, d, h1', h2', h3', hb⟩ => by
       have h1'' : iterPseq (xs 1) = P := h1'; have h2'' : iterEseq (xs 1) = e := h2'; have h3'' : iterDseq (xs 1) = d := h3'
       dsimp only [IsCleanShelahIterM]; rw [h1'', h2'', h3'']; exact hb,
     fun hb => ⟨iterPseq (xs 1), iterEseq (xs 1), iterDseq (xs 1), rfl, rfl, rfl, hb⟩⟩

lemma def1_isCleanIterPair : Def1 M (fun r => IsCleanShelahIterM (fstM r) (sndM r)) := by
  have h3 : Definable M (fun xs : Fin 3 → M => fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2 ∧ IsCleanShelahIterM (xs 1) (xs 2)) :=
    (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
      ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (def2_isCleanShelahIterM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))
  exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : fstM (xs 0) = a := h1; have h2' : sndM (xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
     fun h => ⟨fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩⟩

lemma def1_plePrelimPair : Def1 M (fun x => plePrelim (fstM x) (sndM x)) := by
  have h3 : Definable M (fun xs : Fin 3 → M => fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2 ∧ plePrelim (xs 1) (xs 2)) :=
    (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
      ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (def2_plePrelim.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))
  exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : fstM (xs 0) = a := h1; have h2' : sndM (xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
     fun h => ⟨fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩⟩

private lemma snd_mem_vonNeumannM_of_opair {κ α Q : M} (hκ : IsLimitOrdM κ)
    (h : opairM α Q ∈ₘ vonNeumannM κ) : Q ∈ₘ vonNeumannM κ := by
  have hrk : rankM (opairM α Q) ∈ₘ κ := (mem_vonNeumannM_iff_rankM_lt hκ).mp h
  have h1 : rankM (pairM α Q) ∈ₘ rankM (opairM α Q) := rankM_lt_of_mem (mem_pairM.mpr (Or.inr rfl))
  have h2 : rankM Q ∈ₘ rankM (pairM α Q) := rankM_lt_of_mem (mem_pairM.mpr (Or.inr rfl))
  have h3 : rankM Q ∈ₘ κ := hκ.1.1 _ hrk _ ((rankM_isOrdinal _).1 _ h1 _ h2)
  exact (mem_vonNeumannM_iff_rankM_lt hκ).mpr h3

/-- **`[Sh88]` §2 Preliminary Forcing Poset `prelimPoset κ` (`ℝ`)**:
the forcing notion of clean Shelah iterations `(α, Q)` of length `α < κ` ordered by end-extension `plePrelim`. -/
noncomputable def prelimPoset {κ : M} (hκ_inacc : IsStronglyInaccessibleM κ) : ForcingPoset M where
  P := sepM (prodM κ (vonNeumannM κ)) def1_isCleanIterPair
  le := sepM (prodM (sepM (prodM κ (vonNeumannM κ)) def1_isCleanIterPair)
      (sepM (prodM κ (vonNeumannM κ)) def1_isCleanIterPair)) def1_plePrelimPair
  one := opairM (emptyM M) (iterEmpty M)
  one_mem := by
    have h0κ : emptyM M ∈ₘ κ := hκ_inacc.1.1.2 _ (natToM_mem_omegaM 0)
    have hV : opairM (emptyM M) (iterEmpty M) ∈ₘ vonNeumannM κ :=
      cleanShelahIter_mem_vonNeumannM hκ_inacc h0κ iterEmpty_clean
    exact (mem_sepM def1_isCleanIterPair).mpr
      ⟨opairM_mem_prodM.mpr ⟨h0κ, snd_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1 hV⟩,
       by rw [fstM_opairM, sndM_opairM]; exact iterEmpty_clean⟩
  le_sub := sepM_sub _
  refl := fun r hr => (mem_sepM def1_plePrelimPair).mpr
    ⟨opairM_mem_prodM.mpr ⟨hr, hr⟩, by rw [fstM_opairM, sndM_opairM]; exact plePrelim_refl r⟩
  trans := fun r₃ r₂ r₁ h1 h2 => by
    have h1' := (mem_sepM def1_plePrelimPair).mp h1
    have h2' := (mem_sepM def1_plePrelimPair).mp h2
    rw [opairM_mem_prodM, fstM_opairM, sndM_opairM] at h1' h2'
    exact (mem_sepM def1_plePrelimPair).mpr
      ⟨opairM_mem_prodM.mpr ⟨h1'.1.1, h2'.1.2⟩, by rw [fstM_opairM, sndM_opairM]; exact plePrelim_trans h1'.2 h2'.2⟩
  le_one := fun r hr => by
    have hr' := (mem_sepM def1_isCleanIterPair).mp hr
    rcases mem_prodM.mp hr'.1 with ⟨α, hα, Q, hQ_V, rfl⟩
    rw [fstM_opairM, sndM_opairM] at hr'
    have h0κ : emptyM M ∈ₘ κ := hκ_inacc.1.1.2 _ (natToM_mem_omegaM 0)
    have hV0 : opairM (emptyM M) (iterEmpty M) ∈ₘ vonNeumannM κ :=
      cleanShelahIter_mem_vonNeumannM hκ_inacc h0κ iterEmpty_clean
    have h1mem : opairM (emptyM M) (iterEmpty M) ∈ₘ sepM (prodM κ (vonNeumannM κ)) def1_isCleanIterPair :=
      (mem_sepM def1_isCleanIterPair).mpr
        ⟨opairM_mem_prodM.mpr ⟨h0κ, snd_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1 hV0⟩,
         by rw [fstM_opairM, sndM_opairM]; exact iterEmpty_clean⟩
    exact (mem_sepM def1_plePrelimPair).mpr
      ⟨opairM_mem_prodM.mpr ⟨hr, h1mem⟩, by rw [fstM_opairM, sndM_opairM]; exact plePrelim_iterEmpty hr'.2⟩

lemma mem_prelimPoset_P {κ r : M} (hκ_inacc : IsStronglyInaccessibleM κ) :
    r ∈ₘ (prelimPoset hκ_inacc).P ↔ ∃ α Q : M, r = opairM α Q ∧ α ∈ₘ κ ∧ IsCleanShelahIterM α Q := by
  dsimp only [prelimPoset]
  rw [mem_sepM def1_isCleanIterPair]
  constructor
  · rintro ⟨hpr, hcl⟩
    rcases mem_prodM.mp hpr with ⟨α, hα, Q, _, rfl⟩
    rw [fstM_opairM, sndM_opairM] at hcl
    exact ⟨α, Q, rfl, hα, hcl⟩
  · rintro ⟨α, Q, rfl, hα, hcl⟩
    have hV := cleanShelahIter_mem_vonNeumannM hκ_inacc hα hcl
    exact ⟨opairM_mem_prodM.mpr ⟨hα, snd_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1 hV⟩,
      by rw [fstM_opairM, sndM_opairM]; exact hcl⟩

lemma ple_prelimPoset_iff {κ r₂ r₁ : M} (hκ_inacc : IsStronglyInaccessibleM κ) :
    ple (prelimPoset hκ_inacc) r₂ r₁ ↔
      r₂ ∈ₘ (prelimPoset hκ_inacc).P ∧ r₁ ∈ₘ (prelimPoset hκ_inacc).P ∧ plePrelim r₂ r₁ := by
  dsimp only [ple, prelimPoset]
  rw [mem_sepM def1_plePrelimPair, opairM_mem_prodM, fstM_opairM, sndM_opairM, and_assoc]

end Shelah88

end Erdos474
