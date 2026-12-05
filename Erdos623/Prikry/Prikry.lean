/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Prikry.NormalMeasure

/-!
# Prikry Forcing, the Prikry Lemma, and the Prikry Sequence (Koepke §3)

Given a model `M ⊨ ZFC`, a measurable cardinal `κ` in `M`, and a normal ultrafilter `U` on `κ`,
this module constructs Prikry forcing `prikryPoset κ U : ForcingPoset M` and proves:

1. `prikryPoset κ U` (stems `s ∈ₘ finSubM (inaccGtM κ)`, measure-1 reservoirs `A ∈ₘ U` above `s`).
2. **The Prikry Lemma (`prikry_lemma`)**: every formula is decided by a pure extension `(s, B)`.
3. **`prikry_decide_bounded_rel`**, **`prikry_no_new_bounded_subset`**, and
   **`prikry_no_new_bounded_func`**: Prikry forcing adds no new bounded subsets of `κ`.
4. **`prikry_kappaSucc_cc`**, **`prikry_preserves_cardinals`**, and **`prikry_preserves_inacc`**:
   Prikry forcing is `κ⁺`-c.c., preserves all cardinals, and preserves all strongly inaccessible
   cardinals `< κ`.
5. **The Prikry sequence `prikrySeqM` in `M₁ := ForcingExt (prikryPoset κ U) hG₁`**:
   a strictly increasing `ω`-sequence of strongly inaccessible cardinals `> ω₁`, cofinal in
   `embedG κ`, eventually inside `embedG A` for every `A ∈ₘ U`, together with the finite-initial-
   segment membership lemma `prikry_stem_init_mem_G` and uniform decision density
   `prikry_pure_ext_decide_all_stems` consumed by Koepke §4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Prikry

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Generic-Filter Characterization of Weak Forcing -/

/-- Semantic characterization of Kunen weak forcing over countable `M ⊨ ZFC`:
`p ⊩ φ(xs)` iff `φ(xs^G)` holds in `ForcingExt ℙ hG` for every generic `G ∋ p`. -/
lemma forces_iff_forall_generic [Countable M] (ℙ : ForcingPoset M) {k : ℕ}
    (φ : L_ZFC.BoundedFormula Empty k) (xs : Fin k → M) (hxs : ∀ i, IsPName ℙ (xs i))
    {p : M} (hp : p ∈ₘ ℙ.P) :
    Forces ℙ p φ xs ↔
      ∀ (G : Set M) (hG : IsGenericFilter ℙ G), p ∈ G →
        φ.Realize Empty.elim (fun i => mkExt ℙ hG ⟨xs i, hxs i⟩) := by
  constructor
  · intro hfor G hG hpG
    exact (truth_lemma ℙ hG φ (fun i => ⟨xs i, hxs i⟩)).mpr ⟨p, hpG, hfor⟩
  · intro hall
    refine forces_dense ℙ hp hxs fun q hqp => ?_
    obtain ⟨G, hqG, hG⟩ := exists_generic_filter ℙ (ple_mem_left ℙ hqp)
    have hpG : p ∈ G := hG.upward hqG hp hqp
    obtain ⟨r, hrG, hrf⟩ := (truth_lemma ℙ hG φ (fun i => ⟨xs i, hxs i⟩)).mp (hall G hG hpG)
    obtain ⟨w, hwG, hwr, hwq⟩ := hG.compat hrG hqG
    exact ⟨w, hwq, forces_le ℙ hwr hrf⟩

/-! ### 1. Finite Ordinal Bounds & Strongly Inaccessible Reservoir `inaccGtM` -/

/-- `strictBoundM s := ⋃_{α ∈ₘ s} succOrdM α`: for any finite set `s` of ordinals,
`strictBoundM s` is an ordinal strictly greater than every element of `s`. -/
noncomputable def strictBoundM (s : M) : M :=
  sUnionM (imageM s defFn1_succOrdM)

lemma defFn1_strictBoundM : DefFn1 M (strictBoundM (M := M)) := by
  have himg : DefFn1 M (fun s => imageM s defFn1_succOrdM) := by
    have h3 : Def3 M (fun s S y => y ∈ₘ S ↔ ∃ α : M, α ∈ₘ s ∧ succOrdM α = y) := by
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 ∧ succOrdM (xs 3) = xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) defFn1_succOrdM))
      exact (Def3.of_def2_12 Def2.mem.swap).iff
        ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun s S =>
      ⟨fun h => extM fun y => (mem_imageM defFn1_succOrdM).trans (h y).symm,
       fun h y => by rw [← h]; exact mem_imageM defFn1_succOrdM⟩
  exact (DefFn1.comp himg defFn1_sUnionM).iff_of_equiv fun _ _ => Iff.rfl

lemma mem_strictBoundM_of_mem {s α : M} (hα : α ∈ₘ s) : α ∈ₘ strictBoundM s :=
  mem_sUnionM.mpr ⟨succOrdM α, (mem_imageM defFn1_succOrdM).mpr ⟨α, hα, rfl⟩,
    mem_succOrdM.mpr (Or.inl rfl)⟩

lemma strictBoundM_isOrdinal {κ s : M} (hκ : IsOrdinalM κ) (hs : s ⊆ₘ κ) :
    IsOrdinalM (strictBoundM s) := by
  refine isOrdinalM_sUnion fun X hX => ?_
  rcases (mem_imageM defFn1_succOrdM).mp hX with ⟨α, hαs, rfl⟩
  exact isOrdinalM_succ (isOrdinalM_mem hκ (hs α hαs))

lemma strictBoundM_mem_regular {κ s : M} (hκ : IsRegularCardM κ) (hs : s ∈ₘ finSubM κ) :
    strictBoundM s ∈ₘ κ := by
  obtain ⟨hs_sub, hs_fin⟩ := mem_finSubM.mp hs
  have hiso : IsOrdIsoM (ordCollapseM s) (cardM s) s :=
    ordCollapseM_fin_dom hκ.1.1.1 hs_sub hs_fin
  have hc_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hs_fin
  have hc_lt : cardM s ∈ₘ κ := hκ.1.2 _ hc_om
  let f := mkFuncM (cardM s) (DefFn1.comp (DefFn2.fix_left defFn2_appM (ordCollapseM s)) defFn1_succOrdM)
  have hf_lt : ∀ i : M, i ∈ₘ cardM s → succOrdM (ordCollapseM s ⬝ₘ i) ∈ₘ κ := fun i hi =>
    succOrdM_mem_of_infCardinal hκ.1 (hs_sub _ (appM_mem hiso.2.1.1.1 hi))
  have hf_fn : IsFuncM f (cardM s) κ := isFuncM_mkFuncM _ hf_lt
  obtain ⟨δ, hδκ, hδbd⟩ := hκ.2 (cardM s) f hc_lt hf_fn
  have hsub_δ : strictBoundM s ⊆ₘ δ := by
    intro z hz
    rcases mem_sUnionM.mp hz with ⟨X, hX, hzX⟩
    rcases (mem_imageM defFn1_succOrdM).mp hX with ⟨α, hαs, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hiso.2.1.2 α hαs
    have hlt : succOrdM (ordCollapseM s ⬝ₘ i) ∈ₘ δ := by
      have h := hδbd i hi
      rwa [appM_mkFuncM _ hf_lt hi] at h
    exact (isOrdinalM_mem hκ.1.1.1 hδκ).1 _ hlt z hzX
  rcases (ord_sub_iff (strictBoundM_isOrdinal hκ.1.1.1 hs_sub) (isOrdinalM_mem hκ.1.1.1 hδκ)).mp hsub_δ with h | h
  · exact hκ.1.1.1.1 δ hδκ _ h
  · exact h ▸ hδκ

lemma lt_of_mem_sdiff_strictBoundM {κ s α y : M} (hκ : IsOrdinalM κ) (hs : s ⊆ₘ κ)
    (hα : α ∈ₘ s) (hy : y ∈ₘ (κ \ₘ strictBoundM s)) : α ∈ₘ y := by
  obtain ⟨hyκ, hnot⟩ := mem_sdiffM.mp hy
  have hα_sb : α ∈ₘ strictBoundM s := mem_strictBoundM_of_mem hα
  have hsb_ord : IsOrdinalM (strictBoundM s) := strictBoundM_isOrdinal hκ hs
  rcases ord_trichotomy hsb_ord (isOrdinalM_mem hκ hyκ) with hlt | heq | hgt
  · exact (isOrdinalM_mem hκ hyκ).1 _ hlt α hα_sb
  · exact heq ▸ hα_sb
  · exact (hnot hgt).elim

lemma strictBoundM_empty : strictBoundM (emptyM M) = emptyM M :=
  eq_emptyM_iff.mpr fun z hz => by
    rcases mem_sUnionM.mp hz with ⟨X, hX, _⟩
    rcases (mem_imageM defFn1_succOrdM).mp hX with ⟨α, hα, _⟩
    exact notMem_emptyM _ hα

lemma strictBoundM_sub_of_sub {s₁ s₂ : M} (h : s₁ ⊆ₘ s₂) :
    strictBoundM s₁ ⊆ₘ strictBoundM s₂ := fun z hz => by
  rcases mem_sUnionM.mp hz with ⟨X, hX, hzX⟩
  rcases (mem_imageM defFn1_succOrdM).mp hX with ⟨α, hα, rfl⟩
  exact mem_sUnionM.mpr ⟨succOrdM α, (mem_imageM defFn1_succOrdM).mpr ⟨α, h α hα, rfl⟩, hzX⟩

/-- `inaccGtM κ`: the set of strongly inaccessible cardinals `< κ` strictly greater than `ω₁`. -/
noncomputable def inaccGtM (κ : M) : M :=
  sepM κ (def1_isStronglyInaccessibleM.and (Def1.const_mem (succCardM (omegaM M))))

@[simp]
lemma mem_inaccGtM {κ α : M} :
    α ∈ₘ inaccGtM κ ↔ α ∈ₘ κ ∧ IsStronglyInaccessibleM α ∧ succCardM (omegaM M) ∈ₘ α :=
  mem_sepM _

lemma succCardM_omegaM_mem_inacc {κ : M} (hκ : IsStronglyInaccessibleM κ) :
    succCardM (omegaM M) ∈ₘ κ := by
  have hPω_lt : CardLtM (powersetM (omegaM M)) κ := hκ.2.2 (omegaM M) hκ.2.1
  have hsc := succCardM_spec (omegaM_isCardinal (M := M))
  have hω_lt_Pω : omegaM M ∈ₘ cardM (powersetM (omegaM M)) := by
    have h1 : cardM (omegaM M) ∈ₘ cardM (powersetM (omegaM M)) :=
      cardM_lt_iff.mpr (cardLtM_powerset (omegaM M))
    rwa [cardM_eq_self (omegaM_isCardinal (M := M))] at h1
  have hPω_lt_κ : cardM (powersetM (omegaM M)) ∈ₘ κ := by
    rw [← cardM_eq_self hκ.1.1.1]; exact cardM_lt_iff.mpr hPω_lt
  rcases ord_trichotomy hsc.1.1 hκ.1.1.1.1 with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hsub := hsc.2.2.2 _ (heq.symm ▸ hPω_lt_κ) (cardM_isCardinal _)
    exact mem_irreflM _ (hsub _ hω_lt_Pω)
  · exfalso
    have hsub := hsc.2.2.2 κ hgt hκ.1.1.1
    exact mem_irreflM _ (hsub _ hκ.2.1)

lemma inaccGtM_mem_U {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) : inaccGtM κ ∈ₘ U := by
  have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  have hω₁_lt : succCardM (omegaM M) ∈ₘ κ := succCardM_omegaM_mem_inacc hκ_inacc
  refine mem_U_of_sub hU.1
    (inter_mem_U hκ hU.1 (inacc_mem_normal hκ hωκ hU)
      (tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hω₁_lt)))
    (sepM_sub _) fun α hα => ?_
  obtain ⟨hαin, hαt⟩ := mem_interM.mp hα
  obtain ⟨hακ, hinacc⟩ := (mem_sepM _).mp hαin
  have hnot : ¬ (α ∈ₘ succOrdM (succCardM (omegaM M))) := (mem_sdiffM.mp hαt).2
  have hω₁α : succCardM (omegaM M) ∈ₘ α := by
    rcases ord_trichotomy (succCardM_spec omegaM_isCardinal).1.1 (isOrdinalM_mem hκ.1.1 hακ) with h | h | h
    · exact h
    · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
    · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
  exact mem_inaccGtM.mpr ⟨hακ, hinacc, hω₁α⟩

/-! ### 2. Prikry Forcing Poset `prikryPoset κ U` -/

/-- Predicate for Prikry forcing conditions `p = (s, A)`:
`s ∈ₘ finSubM (inaccGtM κ)`, `A ∈ₘ U`, `A ⊆ₘ inaccGtM κ`, and `∀ x ∈ₘ s, ∀ y ∈ₘ A, x ∈ₘ y`. -/
def IsPrikryCond (κ U p : M) : Prop :=
  ∃ s A : M, p = opairM s A ∧ s ∈ₘ finSubM (inaccGtM κ) ∧ A ∈ₘ U ∧ A ⊆ₘ inaccGtM κ ∧
    ∀ x y : M, x ∈ₘ s → y ∈ₘ A → x ∈ₘ y

lemma def1_isPrikryCond (κ U : M) : Def1 M (IsPrikryCond κ U) := by
  have h3 : Definable M (fun xs : Fin 3 → M =>
      ((xs 0 = opairM (xs 1) (xs 2) ∧ xs 1 ∈ₘ finSubM (inaccGtM κ)) ∧
        (xs 2 ∈ₘ U ∧ xs 2 ⊆ₘ inaccGtM κ)) ∧
      ∀ x y : M, x ∈ₘ xs 1 → y ∈ₘ xs 2 → x ∈ₘ y) := by
    have hord : Definable M (fun xs : Fin 3 → M => ∀ x y : M, x ∈ₘ xs 1 → y ∈ₘ xs 2 → x ∈ₘ y) := by
      have h5 : Definable M (fun xs : Fin 5 → M => (xs 3 ∈ₘ xs 1 ∧ xs 4 ∈ₘ xs 2) → xs 3 ∈ₘ xs 4) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 1]) Def2.mem)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 2]) Def2.mem))).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
      exact (Definable.all (Definable.all h5)).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h x y hx hy => h x y ⟨hx, hy⟩, fun h x y ⟨hx, hy⟩ => h x y hx hy⟩
    have hsub : Definable M (fun xs : Fin 3 → M => xs 2 ⊆ₘ inaccGtM κ) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![2]) (Def1.of_def2_right (inaccGtM κ) def2_subM))
    have heq_op : Definable M (fun xs : Fin 3 → M => xs 0 = opairM (xs 1) (xs 2)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 0]) defFn2_opairM)).iff_of_equiv
        fun _ => eq_comm
    exact ((heq_op.and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.mem_const (finSubM (inaccGtM κ)))))).and
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const U))).and hsub)).and hord
  have h2 : Definable M (fun xs : Fin 2 → M =>
      ∃ A : M, ((xs 0 = opairM (xs 1) A ∧ xs 1 ∈ₘ finSubM (inaccGtM κ)) ∧
        (A ∈ₘ U ∧ A ⊆ₘ inaccGtM κ)) ∧ ∀ x y : M, x ∈ₘ xs 1 → y ∈ₘ A → x ∈ₘ y) :=
    (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]
  exact (Definable.ex h2).iff_of_equiv fun xs => by
    simp [Fin.snoc]
    constructor
    · rintro ⟨s, A, ⟨⟨heq, hs⟩, hAU, hAsub⟩, hall⟩; exact ⟨s, A, heq, mem_finSubM.mpr hs, hAU, hAsub, hall⟩
    · rintro ⟨s, A, heq, hs, hAU, hAsub, hall⟩; exact ⟨s, A, ⟨⟨heq, mem_finSubM.mp hs⟩, hAU, hAsub⟩, hall⟩

/-- Helper: lift `Def2 M R` to `Def1 M (fun p => R (fstM p) (sndM p))`. -/
lemma def1_of_def2_fst_snd {R : M → M → Prop} (hR : Def2 M R) :
    Def1 M (fun p => R (fstM p) (sndM p)) := by
  have h3 : Definable M (fun xs : Fin 3 → M => (fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2) ∧ R (xs 1) (xs 2)) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1]) defFn1_fstM)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) defFn1_sndM))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) hR))
  have h2 := (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  exact (Definable.ex h2).iff_of_equiv fun xs => by simp [Fin.snoc]

/-- Prikry ordering relation: `(s₂, A₂) ≤ (s₁, A₁)` iff `s₁ ⊆ₘ s₂`, `A₂ ⊆ₘ A₁`, and `s₂ \ₘ s₁ ⊆ₘ A₁`. -/
def prikryLe (p₂ p₁ : M) : Prop :=
  fstM p₁ ⊆ₘ fstM p₂ ∧ sndM p₂ ⊆ₘ sndM p₁ ∧ (fstM p₂ \ₘ fstM p₁) ⊆ₘ sndM p₁

lemma def2_prikryLe : Def2 M (prikryLe (M := M)) := by
  have h1 : Def2 M (fun p₂ p₁ => fstM p₁ ⊆ₘ fstM p₂) := by
    have h4 : Definable M (fun xs : Fin 4 → M => (fstM (xs 1) = xs 2 ∧ fstM (xs 0) = xs 3) ∧ xs 2 ⊆ₘ xs 3) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) defFn1_fstM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) defFn1_fstM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) def2_subM))
    have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]
  have h2 : Def2 M (fun p₂ p₁ => sndM p₂ ⊆ₘ sndM p₁) := by
    have h4 : Definable M (fun xs : Fin 4 → M => (sndM (xs 0) = xs 2 ∧ sndM (xs 1) = xs 3) ∧ xs 2 ⊆ₘ xs 3) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) defFn1_sndM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) defFn1_sndM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) def2_subM))
    have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]
  have h3 : Def2 M (fun p₂ p₁ => (fstM p₂ \ₘ fstM p₁) ⊆ₘ sndM p₁) := by
    have h6 : Definable M (fun xs : Fin 6 → M =>
        ((fstM (xs 0) = xs 2 ∧ fstM (xs 1) = xs 3) ∧ ((xs 2 \ₘ xs 3) = xs 4 ∧ sndM (xs 1) = xs 5)) ∧ xs 4 ⊆ₘ xs 5) :=
      (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) defFn1_fstM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) defFn1_fstM))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 4]) defFn2_sdiffM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 5]) defFn1_sndM)))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) def2_subM))
    have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h3' := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.ex h3').iff_of_equiv fun xs => by simp [Fin.snoc]
  exact h1.and (h2.and h3)

/-- The Prikry forcing poset `prikryPoset κ U` for a measurable cardinal `κ` and normal
ultrafilter `U` on `κ` inside `M ⊨ ZFC`. -/
noncomputable def prikryPoset {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) : ForcingPoset M where
  P := sepM (finSubM (inaccGtM κ) ×ₘ U) (def1_isPrikryCond κ U)
  le := sepM ((sepM (finSubM (inaccGtM κ) ×ₘ U) (def1_isPrikryCond κ U)) ×ₘ
              (sepM (finSubM (inaccGtM κ) ×ₘ U) (def1_isPrikryCond κ U)))
    (def1_of_def2_fst_snd def2_prikryLe)
  one := opairM (emptyM M) (inaccGtM κ)
  le_sub := sepM_sub _
  one_mem := by
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨emptyM M, mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩,
        inaccGtM κ, inaccGtM_mem_U hκ hωκ hU, rfl⟩,
      emptyM M, inaccGtM κ, rfl,
      mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩,
      inaccGtM_mem_U hκ hωκ hU, subM_refl _, fun _ _ h => (notMem_emptyM _ h).elim⟩
  refl := fun p hp => by
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨p, hp, p, hp, rfl⟩, ?_⟩
    rw [fstM_opairM, sndM_opairM]
    exact ⟨subM_refl _, subM_refl _, fun z hz => ((mem_sdiffM.mp hz).2 (mem_sdiffM.mp hz).1).elim⟩
  trans := fun p q r hpq hqr => by
    obtain ⟨hpq_prod, h1⟩ := (mem_sepM _).mp hpq
    obtain ⟨hqr_prod, h2⟩ := (mem_sepM _).mp hqr
    have hp : p ∈ₘ sepM (finSubM (inaccGtM κ) ×ₘ U) (def1_isPrikryCond κ U) := by
      rcases mem_prodM.mp hpq_prod with ⟨a, ha, _, _, heq⟩
      exact (opairM_inj heq).1 ▸ ha
    have hr : r ∈ₘ sepM (finSubM (inaccGtM κ) ×ₘ U) (def1_isPrikryCond κ U) := by
      rcases mem_prodM.mp hqr_prod with ⟨_, _, b, hb, heq⟩
      exact (opairM_inj heq).2 ▸ hb
    rw [fstM_opairM, sndM_opairM] at h1 h2
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨p, hp, r, hr, rfl⟩, ?_⟩
    rw [fstM_opairM, sndM_opairM]
    refine ⟨subM_trans h2.1 h1.1, subM_trans h1.2.1 h2.2.1, fun z hz => ?_⟩
    obtain ⟨hzp, hnotr⟩ := mem_sdiffM.mp hz
    by_cases hzq : z ∈ₘ fstM q
    · exact h2.2.2 z (mem_sdiffM.mpr ⟨hzq, hnotr⟩)
    · exact h2.2.1 z (h1.2.2 z (mem_sdiffM.mpr ⟨hzp, hzq⟩))
  le_one := fun p hp => by
    obtain ⟨s, A, rfl, hs, _, hAsub, _⟩ := ((mem_sepM _).mp hp).2
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨opairM s A, hp, opairM (emptyM M) (inaccGtM κ), by
      rw [mem_sepM]
      exact ⟨mem_prodM.mpr ⟨emptyM M, mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩,
          inaccGtM κ, inaccGtM_mem_U hκ hωκ hU, rfl⟩,
        emptyM M, inaccGtM κ, rfl,
        mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩,
        inaccGtM_mem_U hκ hωκ hU, subM_refl _, fun _ _ h => (notMem_emptyM _ h).elim⟩, rfl⟩, ?_⟩
    dsimp only [prikryLe]
    rw [fstM_opairM, sndM_opairM, fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM]
    exact ⟨fun _ h => (notMem_emptyM _ h).elim, hAsub,
      fun z hz => (mem_finSubM.mp hs).1 z (mem_sdiffM.mp hz).1⟩

lemma mem_prikryPoset_iff {κ U p : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) :
    p ∈ₘ (prikryPoset hκ hωκ hU).P ↔ IsPrikryCond κ U p := by
  dsimp only [prikryPoset]; rw [mem_sepM]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨s, A, rfl, hs, hAU, _⟩
  exact mem_prodM.mpr ⟨s, hs, A, hAU, rfl⟩

lemma opairM_mem_prikryPoset {κ U s A : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) (hs : s ∈ₘ finSubM (inaccGtM κ))
    (hAU : A ∈ₘ U) (hAsub : A ⊆ₘ inaccGtM κ) (hall : ∀ x y : M, x ∈ₘ s → y ∈ₘ A → x ∈ₘ y) :
    opairM s A ∈ₘ (prikryPoset hκ hωκ hU).P :=
  (mem_prikryPoset_iff hκ hωκ hU).mpr ⟨s, A, rfl, hs, hAU, hAsub, hall⟩

lemma ple_prikryPoset_iff {κ U p₂ p₁ : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) (hp₂ : p₂ ∈ₘ (prikryPoset hκ hωκ hU).P)
    (hp₁ : p₁ ∈ₘ (prikryPoset hκ hωκ hU).P) :
    ple (prikryPoset hκ hωκ hU) p₂ p₁ ↔ prikryLe p₂ p₁ := by
  dsimp only [ple, prikryPoset]; rw [mem_sepM]
  refine ⟨fun h => ?_, fun h => ⟨mem_prodM.mpr ⟨p₂, hp₂, p₁, hp₁, rfl⟩, ?_⟩⟩
  · have h' := h.2; rwa [fstM_opairM, sndM_opairM] at h'
  · rwa [fstM_opairM, sndM_opairM]

lemma opairM_ple_prikryPoset {κ U s₂ A₂ s₁ A₁ : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U)
    (hp₂ : opairM s₂ A₂ ∈ₘ (prikryPoset hκ hωκ hU).P)
    (hp₁ : opairM s₁ A₁ ∈ₘ (prikryPoset hκ hωκ hU).P)
    (hs : s₁ ⊆ₘ s₂) (hA : A₂ ⊆ₘ A₁) (hdiff : (s₂ \ₘ s₁) ⊆ₘ A₁) :
    ple (prikryPoset hκ hωκ hU) (opairM s₂ A₂) (opairM s₁ A₁) := by
  rw [ple_prikryPoset_iff hκ hωκ hU hp₂ hp₁]
  dsimp only [prikryLe]; rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM]
  exact ⟨hs, hA, hdiff⟩

/-- Pure extension helper: `(s, B) ≤ (s, A)` whenever `B ⊆ₘ A` and `B ∈ₘ U`. -/
lemma pure_ext_mem_and_ple {κ U s A B : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U)
    (hp : opairM s A ∈ₘ (prikryPoset hκ hωκ hU).P)
    (hBU : B ∈ₘ U) (hBA : B ⊆ₘ A) :
    opairM s B ∈ₘ (prikryPoset hκ hωκ hU).P ∧
      ple (prikryPoset hκ hωκ hU) (opairM s B) (opairM s A) := by
  obtain ⟨s', A', heq, hs, _, hAsub, hall⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  have hq : opairM s B ∈ₘ (prikryPoset hκ hωκ hU).P :=
    opairM_mem_prikryPoset hκ hωκ hU hs hBU (subM_trans hBA hAsub)
      fun x y hx hy => hall x y hx (hBA y hy)
  exact ⟨hq, opairM_ple_prikryPoset hκ hωκ hU hq hp (subM_refl s) hBA
    fun z hz => ((mem_sdiffM.mp hz).2 (mem_sdiffM.mp hz).1).elim⟩

/-- Adding a finite set `t ∈ₘ finSubM A` to a condition `(s, A)` produces a valid extension
`(s ∪ₘ t, A \ₘ strictBoundM t) ≤ (s, A)`. -/
lemma stem_ext_mem_and_ple {κ U s A t : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U)
    (hp : opairM s A ∈ₘ (prikryPoset hκ hωκ hU).P)
    (ht : t ∈ₘ finSubM A) :
    opairM (s ∪ₘ t) (A \ₘ strictBoundM t) ∈ₘ (prikryPoset hκ hωκ hU).P ∧
      ple (prikryPoset hκ hωκ hU) (opairM (s ∪ₘ t) (A \ₘ strictBoundM t)) (opairM s A) := by
  have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  obtain ⟨s', A', heq, hs, hAU, hAsub, hall⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  obtain ⟨ht_sub_A, ht_fin⟩ := mem_finSubM.mp ht
  have ht_sub_κ : t ⊆ₘ κ := subM_trans ht_sub_A (hU.1.1 A hAU)
  have hsb_lt : strictBoundM t ∈ₘ κ :=
    strictBoundM_mem_regular hκ_inacc.1 (mem_finSubM.mpr ⟨ht_sub_κ, ht_fin⟩)
  have hB_eq : (A \ₘ strictBoundM t) = (A ∩ₘ (κ \ₘ strictBoundM t)) := extM fun z => by
    rw [mem_sdiffM, mem_interM, mem_sdiffM]
    exact ⟨fun ⟨hA, hnot⟩ => ⟨hA, hU.1.1 A hAU z hA, hnot⟩, fun ⟨hA, _, hnot⟩ => ⟨hA, hnot⟩⟩
  have hBU : (A \ₘ strictBoundM t) ∈ₘ U := by
    rw [hB_eq]; exact inter_mem_U hκ hU.1 hAU (tail_mem_U hκ hU.1 hsb_lt)
  have hBsubA : (A \ₘ strictBoundM t) ⊆ₘ A := fun z hz => (mem_sdiffM.mp hz).1
  have hst_fin : (s ∪ₘ t) ∈ₘ finSubM (inaccGtM κ) := mem_finSubM.mpr
    ⟨fun z hz => (mem_unionM.mp hz).elim ((mem_finSubM.mp hs).1 z) (fun h => hAsub z (ht_sub_A z h)),
     isFiniteM_union (mem_finSubM.mp hs).2 ht_fin⟩
  have hq : opairM (s ∪ₘ t) (A \ₘ strictBoundM t) ∈ₘ (prikryPoset hκ hωκ hU).P := by
    refine opairM_mem_prikryPoset hκ hωκ hU hst_fin hBU (subM_trans hBsubA hAsub) fun x y hx hy => ?_
    rcases mem_unionM.mp hx with hxs | hxt
    · exact hall x y hxs (hBsubA y hy)
    · exact lt_of_mem_sdiff_strictBoundM hκ.1.1 ht_sub_κ hxt
        (mem_sdiffM.mpr ⟨hU.1.1 A hAU y (hBsubA y hy), (mem_sdiffM.mp hy).2⟩)
  refine ⟨hq, opairM_ple_prikryPoset hκ hωκ hU hq hp (fun z hz => mem_unionM.mpr (Or.inl hz)) hBsubA fun z hz => ?_⟩
  obtain ⟨hzu, hnot⟩ := mem_sdiffM.mp hz
  rcases mem_unionM.mp hzu with hzs | hzt
  · exact (hnot hzs).elim
  · exact ht_sub_A z hzt

/-! ### 3. The Prikry Lemma -/

/-- **The Prikry Lemma**: for any formula `φ` of `L_ZFC`, `ℙ`-names `xs`, and Prikry condition
`(s, A)`, there exists a pure extension `(s, B) ≤ (s, A)` (`B ∈ₘ U`, `B ⊆ₘ A`) deciding `φ(xs)`. -/
theorem prikry_lemma {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {k : ℕ} (φ : L_ZFC.BoundedFormula Empty k)
    (xs : Fin k → M) (hxs : ∀ i, IsPName (prikryPoset hκ hωκ hU) (xs i))
    {s A : M} (hp : opairM s A ∈ₘ (prikryPoset hκ hωκ hU).P) :
    ∃ B : M, B ∈ₘ U ∧ B ⊆ₘ A ∧ opairM s B ∈ₘ (prikryPoset hκ hωκ hU).P ∧
      (Forces (prikryPoset hκ hωκ hU) (opairM s B) φ xs ∨
       Forces (prikryPoset hκ hωκ hU) (opairM s B) (∼ φ) xs) := by
  let ℙ := prikryPoset hκ hωκ hU
  have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  obtain ⟨s', A', heq, hs_fin, hAU, hAsub, hall_sA⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  have hfor_pos : Def1 M (fun p => Forces ℙ p φ xs) := def1_forces ℙ φ xs
  have hfor_neg : Def1 M (fun p => Forces ℙ p (∼ φ) xs) := def1_forces ℙ (∼ φ) xs
  have hmk_cond_def : DefFn2 M (fun t B => opairM (s ∪ₘ t) B) := by
    have h4 : Definable M (fun xs' : Fin 4 → M => (s ∪ₘ xs' 0) = xs' 3 ∧ opairM (xs' 3) (xs' 1) = xs' 2) :=
      (Definable.iff_of_equiv (fun xs' => by simp)
        (Definable.reindex (g := ![0, 3]) (DefFn2.fix_left defFn2_unionM s))).and
      (Definable.iff_of_equiv (fun xs' => by simp)
        (Definable.reindex (g := ![3, 1, 2]) defFn2_opairM))
    exact (Definable.ex h4).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
  let goodPos : M → M → Prop := fun t B =>
    t ∈ₘ finSubM A ∧ B ∈ₘ U ∧ B ⊆ₘ A ∧ opairM (s ∪ₘ t) B ∈ₘ ℙ.P ∧ Forces ℙ (opairM (s ∪ₘ t) B) φ xs
  let goodNeg : M → M → Prop := fun t B =>
    t ∈ₘ finSubM A ∧ B ∈ₘ U ∧ B ⊆ₘ A ∧ opairM (s ∪ₘ t) B ∈ₘ ℙ.P ∧ Forces ℙ (opairM (s ∪ₘ t) B) (∼ φ) xs
  have hmk_good_def : ∀ {P : M → Prop}, Def1 M P →
      Def2 M (fun t B => t ∈ₘ finSubM A ∧ B ∈ₘ U ∧ B ⊆ₘ A ∧ opairM (s ∪ₘ t) B ∈ₘ ℙ.P ∧ P (opairM (s ∪ₘ t) B)) := by
    intro P hP
    have hcomp : Def2 M (fun t B => opairM (s ∪ₘ t) B ∈ₘ ℙ.P ∧ P (opairM (s ∪ₘ t) B)) := by
      have h3 : Definable M (fun xs' : Fin 3 → M =>
          opairM (s ∪ₘ xs' 0) (xs' 1) = xs' 2 ∧ (xs' 2 ∈ₘ ℙ.P ∧ P (xs' 2))) :=
        Definable.and hmk_cond_def
          (Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![2]) ((Def1.mem_const ℙ.P).and hP)))
      exact (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]
    exact (Def2.of_def1_left (Def1.mem_const (finSubM A))).and
      ((Def2.of_def1_right (Def1.mem_const U)).and
        ((Def2.of_def1_right (Def1.of_def2_right A def2_subM)).and hcomp))
  have hgp_def : Def2 M goodPos := hmk_good_def hfor_pos
  have hgn_def : Def2 M goodNeg := hmk_good_def hfor_neg
  have hex_pos_def : Def1 M (fun t => ∃ B : M, goodPos t B) := Def1.ex_of_def2 hgp_def
  have hex_neg_def : Def1 M (fun t => ∃ B : M, goodNeg t B) := Def1.ex_of_def2 hgn_def
  let c0 := emptyM M
  let c1 := succOrdM c0
  let c2 := succOrdM c1
  let c3 := succOrdM c2
  have hc3_lt : CardLtM c3 κ :=
    cardLtM_of_mem_cardinal hκ (hκ.2 _ (mem_omegaM_succ (mem_omegaM_succ (mem_omegaM_succ mem_omegaM_zero))))
  let colFn : M → M := fun t => open Classical in
    if ∃ B : M, goodPos t B then c0 else if ∃ B : M, goodNeg t B then c1 else c2
  have hcol_def : DefFn1 M colFn := by
    refine (((Def2.of_def1_left hex_pos_def).and (Def2.of_def1_right (Def1.eq_const c0))).or
      ((Def2.of_def1_left hex_pos_def.not).and
        (((Def2.of_def1_left hex_neg_def).and (Def2.of_def1_right (Def1.eq_const c1))).or
          ((Def2.of_def1_left hex_neg_def.not).and (Def2.of_def1_right (Def1.eq_const c2)))))).iff_of_equiv fun t v => ?_
    dsimp only [colFn]
    split_ifs with h1 h2
    · exact ⟨fun h => h.elim (fun ⟨_, e⟩ => e.symm) (fun ⟨hn, _⟩ => (hn h1).elim), fun e => Or.inl ⟨h1, e.symm⟩⟩
    · exact ⟨fun h => h.elim (fun ⟨hp, _⟩ => (h1 hp).elim)
               (fun ⟨_, hr⟩ => hr.elim (fun ⟨_, e⟩ => e.symm) (fun ⟨hn, _⟩ => (hn h2).elim)),
             fun e => Or.inr ⟨h1, Or.inl ⟨h2, e.symm⟩⟩⟩
    · exact ⟨fun h => h.elim (fun ⟨hp, _⟩ => (h1 hp).elim)
               (fun ⟨_, hr⟩ => hr.elim (fun ⟨hp2, _⟩ => (h2 hp2).elim) (fun ⟨_, e⟩ => e.symm)),
             fun e => Or.inr ⟨h1, Or.inr ⟨h2, e.symm⟩⟩⟩
  have hcol_val : ∀ t : M, t ∈ₘ finSubM κ → colFn t ∈ₘ c3 := fun t _ => by
    dsimp only [colFn]; split_ifs
    · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))))
    · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
    · exact mem_succOrdM.mpr (Or.inl rfl)
  let colM := mkFuncM (finSubM κ) hcol_def
  have hcolM_fn : IsFuncM colM (finSubM κ) c3 := isFuncM_mkFuncM hcol_def hcol_val
  obtain ⟨H, hHU, hH_hom⟩ := rowbottom_all_fin_hom hκ hωκ hU hc3_lt hcolM_fn
  let Wfn : M → M := fun t =>
    open Classical in
    if ∃ B : M, goodPos t B then sepM U (Def1.of_def2_left t hgp_def)
    else if ∃ B : M, goodNeg t B then sepM U (Def1.of_def2_left t hgn_def)
    else singM A
  have hW_def : DefFn1 M Wfn := by
    have hWpos : DefFn1 M (fun t => sepM U (Def1.of_def2_left t hgp_def)) := by
      have h3 : Def3 M (fun t W B => B ∈ₘ W ↔ B ∈ₘ U ∧ goodPos t B) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const U)).and
            (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) hgp_def)))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun t W =>
        ⟨fun h => extM fun B => (mem_sepM _).trans (h B).symm, fun h B => by rw [← h]; exact mem_sepM _⟩
    have hWneg : DefFn1 M (fun t => sepM U (Def1.of_def2_left t hgn_def)) := by
      have h3 : Def3 M (fun t W B => B ∈ₘ W ↔ B ∈ₘ U ∧ goodNeg t B) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const U)).and
            (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) hgn_def)))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun t W =>
        ⟨fun h => extM fun B => (mem_sepM _).trans (h B).symm, fun h B => by rw [← h]; exact mem_sepM _⟩
    refine (((Def2.of_def1_left hex_pos_def).and hWpos).or
      ((Def2.of_def1_left hex_pos_def.not).and
        (((Def2.of_def1_left hex_neg_def).and hWneg).or
          ((Def2.of_def1_left hex_neg_def.not).and (Def2.of_def1_right (Def1.eq_const (singM A))))))).iff_of_equiv fun t W => ?_
    dsimp only [Wfn]
    split_ifs with h1 h2
    · exact ⟨fun h => h.elim And.right (fun ⟨hn, _⟩ => (hn h1).elim), fun e => Or.inl ⟨h1, e⟩⟩
    · exact ⟨fun h => h.elim (fun ⟨hp, _⟩ => (h1 hp).elim)
               (fun ⟨_, hr⟩ => hr.elim And.right (fun ⟨hn, _⟩ => (hn h2).elim)),
             fun e => Or.inr ⟨h1, Or.inl ⟨h2, e⟩⟩⟩
    · exact ⟨fun h => h.elim (fun ⟨hp, _⟩ => (h1 hp).elim)
               (fun ⟨_, hr⟩ => hr.elim (fun ⟨hp2, _⟩ => (h2 hp2).elim) (fun ⟨_, e⟩ => e.symm)),
             fun e => Or.inr ⟨h1, Or.inr ⟨h2, e.symm⟩⟩⟩
  obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def (finSubM κ)
  have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ B : M, B ∈ₘ W := fun W hW => by
    rcases (hWfam_mem W).mp hW with ⟨t, _, rfl⟩
    dsimp only [Wfn]; split_ifs with h1 h2
    · obtain ⟨B, hB⟩ := h1; exact ⟨B, (mem_sepM _).mpr ⟨hB.2.1, hB⟩⟩
    · obtain ⟨B, hB⟩ := h2; exact ⟨B, (mem_sepM _).mpr ⟨hB.2.1, hB⟩⟩
    · exact ⟨A, mem_singM.mpr rfl⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
  let Bfn : M → M := fun t => ch ⬝ₘ Wfn t
  have hBfn_def : DefFn1 M Bfn := DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)
  have hBfn_U : ∀ t : M, t ∈ₘ finSubM κ → Bfn t ∈ₘ U := fun t ht => by
    have hm := hch_mem (Wfn t) ((hWfam_mem _).mpr ⟨t, ht, rfl⟩)
    change Bfn t ∈ₘ Wfn t at hm
    dsimp only [Wfn] at hm; split_ifs at hm
    · exact ((mem_sepM _).mp hm).1
    · exact ((mem_sepM _).mp hm).1
    · exact (mem_singM.mp hm) ▸ hAU
  have hBfn_pos : ∀ t : M, t ∈ₘ finSubM κ → (∃ B : M, goodPos t B) → goodPos t (Bfn t) := fun t ht h1 => by
    have hm := hch_mem (Wfn t) ((hWfam_mem _).mpr ⟨t, ht, rfl⟩)
    change Bfn t ∈ₘ Wfn t at hm
    dsimp only [Wfn] at hm; split_ifs at hm
    exact ((mem_sepM _).mp hm).2
  have hBfn_neg : ∀ t : M, t ∈ₘ finSubM κ → ¬ (∃ B : M, goodPos t B) → (∃ B : M, goodNeg t B) →
      goodNeg t (Bfn t) := fun t ht h1 h2 => by
    have hm := hch_mem (Wfn t) ((hWfam_mem _).mpr ⟨t, ht, rfl⟩)
    change Bfn t ∈ₘ Wfn t at hm
    dsimp only [Wfn] at hm; split_ifs at hm
    exact ((mem_sepM _).mp hm).2
  let Cfn : M → M := fun α => sInterM κ (imageM (finSubM α) hBfn_def)
  have hCfn_def : DefFn1 M Cfn := by
    have hfin_def : DefFn1 M (finSubM (M := M)) := by
      have h3 : Def3 M (fun α F t => t ∈ₘ F ↔ t ⊆ₘ α ∧ IsFiniteM t) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 0]) def2_subM)).and
            (Def3.of_def1_2 def1_isFiniteM))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun α F =>
        ⟨fun h => extM fun t => mem_finSubM.trans (h t).symm, fun h t => by rw [← h]; exact mem_finSubM⟩
    have himg_def : DefFn1 M (fun F => imageM F hBfn_def) := by
      have h3 : Def3 M (fun F S B => B ∈ₘ S ↔ ∃ t : M, t ∈ₘ F ∧ Bfn t = B) := by
        have h4 : Definable M (fun xs' : Fin 4 → M => xs' 3 ∈ₘ xs' 0 ∧ Bfn (xs' 3) = xs' 2) :=
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![3, 2]) hBfn_def))
        exact (Def3.of_def2_12 Def2.mem.swap).iff
          ((Definable.ex h4).iff_of_equiv fun xs' => by simp only [Fin.snoc]; rfl)
      exact (Def2.all_of_def3 h3).iff_of_equiv fun F S =>
        ⟨fun h => extM fun B => (mem_imageM hBfn_def).trans (h B).symm,
         fun h B => by rw [← h]; exact mem_imageM hBfn_def⟩
    have hsint_def : DefFn1 M (fun S => sInterM κ S) := by
      have h4 : Definable M (fun xs' : Fin 4 → M => xs' 3 ∈ₘ xs' 0 → xs' 2 ∈ₘ xs' 3) :=
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem))
      have h3 : Def3 M (fun S I x => x ∈ₘ I ↔ x ∈ₘ κ ∧ ∀ B : M, B ∈ₘ S → x ∈ₘ B) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const κ)).and
            ((Definable.all h4).iff_of_equiv fun xs' => by simp only [Fin.snoc]; rfl))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun S I =>
        ⟨fun h => extM fun x => mem_sInterM.trans (h x).symm, fun h x => by rw [← h]; exact mem_sInterM⟩
    exact DefFn1.comp (DefFn1.comp hfin_def himg_def) hsint_def
  have hCfn_U : ∀ α : M, α ∈ₘ κ → Cfn α ∈ₘ U := fun α hακ => by
    have hSU : imageM (finSubM α) hBfn_def ⊆ₘ U := fun B hB => by
      rcases (mem_imageM hBfn_def).mp hB with ⟨t, ht, rfl⟩
      exact hBfn_U t (mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 (hκ.1.1.1 α hακ), (mem_finSubM.mp ht).2⟩)
    have hfin_lt : CardLtM (finSubM α) κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_of_subM fun t ht => mem_powersetM.mpr (mem_finSubM.mp ht).1)
        (hκ_inacc.2.2 α hακ)
    have hSlt : CardLtM (imageM (finSubM α) hBfn_def) κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_imageM hBfn_def fun _ => mem_imageM hBfn_def) hfin_lt
    exact sInter_mem_U hU.1 hSU hSlt
  let CM := mkFuncM κ hCfn_def
  have hCM_fn : IsFuncM CM κ U := isFuncM_mkFuncM hCfn_def hCfn_U
  let A' := (A ∩ₘ H) ∩ₘ diagInterM κ CM
  have hA'_U : A' ∈ₘ U := inter_mem_U hκ hU.1 (inter_mem_U hκ hU.1 hAU hHU) (diagInter_mem_normal hκ hU hCM_fn)
  have hA'_sub_A : A' ⊆ₘ A := fun z hz => (mem_interM.mp (mem_interM.mp hz).1).1
  have hA'_sub_H : A' ⊆ₘ H := fun z hz => (mem_interM.mp (mem_interM.mp hz).1).2
  have hA'_sub_D : A' ⊆ₘ diagInterM κ CM := fun z hz => (mem_interM.mp hz).2
  obtain ⟨hp', _⟩ := pure_ext_mem_and_ple hκ hωκ hU hp hA'_U hA'_sub_A
  have hdecide_from_witness : ∀ {ψ : L_ZFC.BoundedFormula Empty k} (n : M), n ∈ₘ omegaM M →
      (∀ t : M, t ∈ₘ finSubM A' → cardM t = n →
        Bfn t ∈ₘ U ∧ Bfn t ⊆ₘ A ∧ opairM (s ∪ₘ t) (Bfn t) ∈ₘ ℙ.P ∧ Forces ℙ (opairM (s ∪ₘ t) (Bfn t)) ψ xs) →
      Forces ℙ (opairM s A') ψ xs := by
    intro ψ n hn hall_n
    refine forces_dense ℙ hp' hxs fun q hqp => ?_
    have hq : q ∈ₘ ℙ.P := ple_mem_left ℙ hqp
    obtain ⟨s₂, E, rfl, hs₂, hEU, hEsub, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hq
    have hple := (ple_prikryPoset_iff hκ hωκ hU hq hp').mp hqp
    dsimp only [prikryLe] at hple
    rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM] at hple
    obtain ⟨hs_sub_s₂, hE_sub_A', hdiff_sub_A'⟩ := hple
    let t₁ := s₂ \ₘ s
    have ht₁_fin : t₁ ∈ₘ finSubM A' := mem_finSubM.mpr
      ⟨hdiff_sub_A', isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hs₂).2⟩
    have hc₁_om : cardM t₁ ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht₁_fin).2
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hc₁_om) (isOrdinalM_mem omegaM_isOrdinal hn) with hlt | heq | hgt
    · have hpad_ex : ∃ t_pad : M, t_pad ∈ₘ finSubM E ∧ cardM (t₁ ∪ₘ t_pad) = n := by
        have hP_pad : Def1 M (fun m => cardM t₁ ⊆ₘ m → ∃ t_pad : M, t_pad ∈ₘ finSubM E ∧ cardM (t₁ ∪ₘ t_pad) = m) := by
          have h2 : Def2 M (fun m tp => tp ∈ₘ finSubM E ∧ cardM (t₁ ∪ₘ tp) = m) :=
            (Def2.of_def1_right (Def1.mem_const (finSubM E))).and
              (DefFn1.comp (DefFn2.fix_left defFn2_unionM t₁) defFn1_cardM).swap
          exact (Def1.of_def2_left (cardM t₁) def2_subM).imp (Def1.ex_of_def2 h2)
        refine omegaM_ind hP_pad (fun h0 => ?_) (fun m hm ihm hsub => ?_) n hn ((isOrdinalM_mem omegaM_isOrdinal hn).1 _ hlt)
        · have hct0 : cardM t₁ = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM _ (h0 z hz)
          refine ⟨emptyM M, mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩, ?_⟩
          have hu : (t₁ ∪ₘ emptyM M) = t₁ := extM fun z => by
            rw [mem_unionM]; exact ⟨fun h => h.elim id (fun h0' => (notMem_emptyM _ h0').elim), Or.inl⟩
          rw [hu, hct0]
        · rcases (ord_sub_iff (cardM_isCardinal t₁).1 (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hm))).mp hsub with hlt' | heq'
          · have hsub_m : cardM t₁ ⊆ₘ m := by
              rcases mem_succOrdM.mp hlt' with rfl | hlt''
              · exact subM_refl _
              · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt''
            obtain ⟨tp, htp_fin, hctp⟩ := ihm hsub_m
            have htot_sub_κ : (t₁ ∪ₘ tp) ⊆ₘ κ := fun z hz => (mem_unionM.mp hz).elim
              (fun h => hU.1.1 A' hA'_U z ((mem_finSubM.mp ht₁_fin).1 z h))
              (fun h => hU.1.1 E hEU z ((mem_finSubM.mp htp_fin).1 z h))
            have hsb_lt : strictBoundM (t₁ ∪ₘ tp) ∈ₘ κ := strictBoundM_mem_regular hκ_inacc.1
              (mem_finSubM.mpr ⟨htot_sub_κ, isFiniteM_union (mem_finSubM.mp ht₁_fin).2 (mem_finSubM.mp htp_fin).2⟩)
            obtain ⟨α, hα⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 hEU (tail_mem_U hκ hU.1 hsb_lt))
            obtain ⟨hαE, hαt⟩ := mem_interM.mp hα
            have hα_not : ¬ (α ∈ₘ (t₁ ∪ₘ tp)) := fun hmem =>
              (mem_sdiffM.mp hαt).2 (mem_strictBoundM_of_mem hmem)
            refine ⟨insertM α tp, mem_finSubM.mpr
                ⟨fun z hz => (mem_insertM.mp hz).elim (· ▸ hαE) ((mem_finSubM.mp htp_fin).1 z),
                 isFiniteM_insert (mem_finSubM.mp htp_fin).2⟩, ?_⟩
            have hu_eq : (t₁ ∪ₘ insertM α tp) = insertM α (t₁ ∪ₘ tp) := extM fun z => by
              simp only [mem_unionM, mem_insertM]; tauto
            rw [hu_eq]
            obtain ⟨f, hfbij⟩ := cardM_cardEq (t₁ ∪ₘ tp)
            rw [hctp] at hfbij
            let g := insertM (opairM m α) f
            have hgbij : IsBijM g (succOrdM m) (insertM α (t₁ ∪ₘ tp)) := by
              have hm_not : ¬ (m ∈ₘ m) := mem_irreflM m
              have hfn : IsFuncM g (succOrdM m) (insertM α (t₁ ∪ₘ tp)) := by
                refine ⟨fun z hz => ?_, fun i hi => ?_⟩
                · rcases mem_insertM.mp hz with rfl | hzf
                  · exact mem_prodM.mpr ⟨m, mem_succOrdM.mpr (Or.inl rfl), α, mem_insertM.mpr (Or.inl rfl), rfl⟩
                  · rcases mem_prodM.mp (hfbij.1.1.1 z hzf) with ⟨i, hi, y, hy, rfl⟩
                    exact mem_prodM.mpr ⟨i, mem_succOrdM.mpr (Or.inr hi), y, mem_insertM.mpr (Or.inr hy), rfl⟩
                · rcases mem_succOrdM.mp hi with rfl | him
                  · refine ⟨α, mem_insertM.mpr (Or.inl rfl), mem_insertM.mpr (Or.inl rfl), fun y' hy' => ?_⟩
                    rcases mem_insertM.mp hy' with heq | hf'
                    · exact (opairM_inj heq).2
                    · rcases mem_prodM.mp (hfbij.1.1.1 _ hf') with ⟨j, hjm, _, _, heq⟩
                      exact (hm_not ((opairM_inj heq).1 ▸ hjm)).elim
                  · obtain ⟨y, hyt, hmem, huniq⟩ := hfbij.1.1.2 i him
                    refine ⟨y, mem_insertM.mpr (Or.inr hyt), mem_insertM.mpr (Or.inr hmem), fun y' hy' => ?_⟩
                    rcases mem_insertM.mp hy' with heq | hf'
                    · exact (hm_not ((opairM_inj heq).1 ▸ him)).elim
                    · exact huniq y' hf'
              refine ⟨⟨hfn, fun i₁ hi₁ i₂ hi₂ heq => ?_⟩, fun y hy => ?_⟩
              · have happ_m : (g ⬝ₘ m) = α := appM_eq_of_mem hfn (mem_insertM.mpr (Or.inl rfl))
                have happ_lt : ∀ i : M, i ∈ₘ m → (g ⬝ₘ i) = (f ⬝ₘ i) := fun i hi =>
                  appM_eq_of_mem hfn (mem_insertM.mpr (Or.inr (opairM_appM_mem hfbij.1.1 hi)))
                rcases mem_succOrdM.mp hi₁ with rfl | h1
                · rcases mem_succOrdM.mp hi₂ with rfl | h2
                  · rfl
                  · rw [happ_m, happ_lt i₂ h2] at heq; exact (hα_not (heq ▸ appM_mem hfbij.1.1 h2)).elim
                · rcases mem_succOrdM.mp hi₂ with rfl | h2
                  · rw [happ_m, happ_lt i₁ h1] at heq; exact (hα_not (heq.symm ▸ appM_mem hfbij.1.1 h1)).elim
                  · rw [happ_lt i₁ h1, happ_lt i₂ h2] at heq; exact hfbij.1.2 i₁ h1 i₂ h2 heq
              · rcases mem_insertM.mp hy with rfl | hyt
                · exact ⟨m, mem_succOrdM.mpr (Or.inl rfl), appM_eq_of_mem hfn (mem_insertM.mpr (Or.inl rfl))⟩
                · obtain ⟨i, him, hfi⟩ := hfbij.2 y hyt
                  exact ⟨i, mem_succOrdM.mpr (Or.inr him),
                    (appM_eq_of_mem hfn (mem_insertM.mpr (Or.inr (opairM_appM_mem hfbij.1.1 him)))).trans hfi⟩
            exact (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal (mem_omegaM_succ hm))).mp
              (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨g, hgbij⟩))
          · refine ⟨emptyM M, mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩, ?_⟩
            have hu : (t₁ ∪ₘ emptyM M) = t₁ := extM fun z => by
              rw [mem_unionM]; exact ⟨fun h => h.elim id (fun h0' => (notMem_emptyM _ h0').elim), Or.inl⟩
            rw [hu, heq']
      obtain ⟨t_pad, htp_fin, hcard_eq⟩ := hpad_ex
      let t₂ := t₁ ∪ₘ t_pad
      have ht₂_fin_A' : t₂ ∈ₘ finSubM A' := mem_finSubM.mpr
        ⟨fun z hz => (mem_unionM.mp hz).elim ((mem_finSubM.mp ht₁_fin).1 z) (fun h => hE_sub_A' z ((mem_finSubM.mp htp_fin).1 z h)),
         isFiniteM_union (mem_finSubM.mp ht₁_fin).2 (mem_finSubM.mp htp_fin).2⟩
      obtain ⟨hBt₂_U, _, hpt₂_mem, hpt₂_for⟩ := hall_n t₂ ht₂_fin_A' hcard_eq
      have hst₂_eq : (s ∪ₘ t₂) = (s₂ ∪ₘ t_pad) := extM fun z => by
        simp only [mem_unionM, t₂, t₁, mem_sdiffM]
        constructor
        · rintro (hzs | (⟨hzs₂, _⟩ | hztp))
          · exact Or.inl (hs_sub_s₂ z hzs)
          · exact Or.inl hzs₂
          · exact Or.inr hztp
        · rintro (hzs₂ | hztp)
          · by_cases hzs : z ∈ₘ s
            · exact Or.inl hzs
            · exact Or.inr (Or.inl ⟨hzs₂, hzs⟩)
          · exact Or.inr (Or.inr hztp)
      obtain ⟨hq_ext_mem, hq_ext_le⟩ := stem_ext_mem_and_ple hκ hωκ hU hq htp_fin
      let E' := (E \ₘ strictBoundM t_pad) ∩ₘ Bfn t₂
      have hE'_U : E' ∈ₘ U := inter_mem_U hκ hU.1
        ((mem_prikryPoset_iff hκ hωκ hU).mp hq_ext_mem |> fun ⟨_, _, he, _, hU', _⟩ => (opairM_inj he).2 ▸ hU')
        hBt₂_U
      obtain ⟨hr_mem, hr_le_qext⟩ := pure_ext_mem_and_ple hκ hωκ hU hq_ext_mem hE'_U (fun z hz => (mem_interM.mp hz).1)
      have hr_le_q : ple ℙ (opairM (s₂ ∪ₘ t_pad) E') (opairM s₂ E) := ple_trans ℙ hr_le_qext hq_ext_le
      have hr_le_pt₂ : ple ℙ (opairM (s₂ ∪ₘ t_pad) E') (opairM (s ∪ₘ t₂) (Bfn t₂)) := by
        rw [hst₂_eq]
        exact opairM_ple_prikryPoset hκ hωκ hU hr_mem (hst₂_eq ▸ hpt₂_mem) (subM_refl _)
          (fun z hz => (mem_interM.mp hz).2) fun z hz => ((mem_sdiffM.mp hz).2 (mem_sdiffM.mp hz).1).elim
      exact ⟨opairM (s₂ ∪ₘ t_pad) E', hr_le_q, forces_le ℙ hr_le_pt₂ hpt₂_for⟩
    · obtain ⟨hBt₁_U, _, hpt₁_mem, hpt₁_for⟩ := hall_n t₁ ht₁_fin heq
      have hst₁_eq : (s ∪ₘ t₁) = s₂ := extM fun z => by
        simp only [mem_unionM, t₁, mem_sdiffM]
        exact ⟨fun h => h.elim (hs_sub_s₂ z) And.left,
               fun h => by by_cases hs' : z ∈ₘ s; exact Or.inl hs'; exact Or.inr ⟨h, hs'⟩⟩
      let E' := E ∩ₘ Bfn t₁
      have hE'_U : E' ∈ₘ U := inter_mem_U hκ hU.1 hEU hBt₁_U
      obtain ⟨hr_mem, hr_le_q⟩ := pure_ext_mem_and_ple hκ hωκ hU hq hE'_U (fun z hz => (mem_interM.mp hz).1)
      have hr_le_pt₁ : ple ℙ (opairM s₂ E') (opairM (s ∪ₘ t₁) (Bfn t₁)) := by
        rw [hst₁_eq]
        exact opairM_ple_prikryPoset hκ hωκ hU hr_mem (hst₁_eq ▸ hpt₁_mem) (subM_refl _)
          (fun z hz => (mem_interM.mp hz).2) fun z hz => ((mem_sdiffM.mp hz).2 (mem_sdiffM.mp hz).1).elim
      exact ⟨opairM s₂ E', hr_le_q, forces_le ℙ hr_le_pt₁ hpt₁_for⟩
    · have ht₁_sub_κ : t₁ ⊆ₘ κ := subM_trans (mem_finSubM.mp ht₁_fin).1 (hU.1.1 A' hA'_U)
      have hiso : IsOrdIsoM (ordCollapseM t₁) (cardM t₁) t₁ :=
        ordCollapseM_fin_dom hκ.1.1 ht₁_sub_κ (mem_finSubM.mp ht₁_fin).2
      let oc := ordCollapseM t₁
      let t_init := imageM n (DefFn2.fix_left defFn2_appM oc)
      have hn_sub_c₁ : n ⊆ₘ cardM t₁ := (isOrdinalM_mem omegaM_isOrdinal hc₁_om).1 n hgt
      have ht_init_sub_t₁ : t_init ⊆ₘ t₁ := fun y hy => by
        rcases (mem_imageM _).mp hy with ⟨i, hi, rfl⟩
        exact appM_mem hiso.2.1.1.1 (hn_sub_c₁ i hi)
      have ht_init_fin_A' : t_init ∈ₘ finSubM A' := mem_finSubM.mpr
        ⟨subM_trans ht_init_sub_t₁ (mem_finSubM.mp ht₁_fin).1,
         isFiniteM_of_subM ht_init_sub_t₁ (mem_finSubM.mp ht₁_fin).2⟩
      have ht_init_card : cardM t_init = n := by
        have hres_fn0 : IsFuncM (restrictM oc n) n t₁ := isFuncM_restrict hiso.2.1.1.1 hn_sub_c₁
        have hbij : IsBijM (restrictM oc n) n t_init := by
          have hfn : IsFuncM (restrictM oc n) n t_init := by
            refine ⟨fun z hz => ?_, fun i hi => ?_⟩
            · rcases mem_restrictM.mp hz with ⟨hzoc, i, hi, y, rfl⟩
              have hy_eq : (oc ⬝ₘ i) = y := appM_eq_of_mem hiso.2.1.1.1 hzoc
              exact mem_prodM.mpr ⟨i, hi, y, (mem_imageM _).mpr ⟨i, hi, hy_eq⟩, rfl⟩
            · obtain ⟨y, _, hmem, huniq⟩ := hres_fn0.2 i hi
              have hy_eq : (oc ⬝ₘ i) = y := (appM_restrict hiso.2.1.1.1 hn_sub_c₁ hi).symm.trans (appM_eq_of_mem hres_fn0 hmem)
              exact ⟨y, (mem_imageM _).mpr ⟨i, hi, hy_eq⟩, hmem, huniq⟩
          refine ⟨⟨hfn, fun i₁ hi₁ i₂ hi₂ heq => ?_⟩, fun y hy => ?_⟩
          · rw [appM_restrict hiso.2.1.1.1 hn_sub_c₁ hi₁, appM_restrict hiso.2.1.1.1 hn_sub_c₁ hi₂] at heq
            exact hiso.2.1.1.2 i₁ (hn_sub_c₁ i₁ hi₁) i₂ (hn_sub_c₁ i₂ hi₂) heq
          · rcases (mem_imageM _).mp hy with ⟨i, hi, rfl⟩
            exact ⟨i, hi, appM_restrict hiso.2.1.1.1 hn_sub_c₁ hi⟩
        exact (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal hn)).mp
          (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨_, hbij⟩))
      obtain ⟨hBti_U, _, hpti_mem, hpti_for⟩ := hall_n t_init ht_init_fin_A' ht_init_card
      have htail_in_B : (s₂ \ₘ (s ∪ₘ t_init)) ⊆ₘ Bfn t_init := by
        intro γ hγ
        obtain ⟨hγs₂, hγnot⟩ := mem_sdiffM.mp hγ
        have hγt₁ : γ ∈ₘ t₁ := mem_sdiffM.mpr ⟨hγs₂, fun hs' => hγnot (mem_unionM.mpr (Or.inl hs'))⟩
        have hγA' : γ ∈ₘ A' := (mem_finSubM.mp ht₁_fin).1 γ hγt₁
        have hγD : γ ∈ₘ diagInterM κ CM := hA'_sub_D γ hγA'
        have hγκ : γ ∈ₘ κ := (mem_diagInterM.mp hγD).1
        obtain ⟨j, hjc₁, rfl⟩ := hiso.2.1.2 γ hγt₁
        have hj_not_n : ¬ (j ∈ₘ n) := fun hjn =>
          hγnot (mem_unionM.mpr (Or.inr ((mem_imageM _).mpr ⟨j, hjn, rfl⟩)))
        have hti_sub_γ : t_init ⊆ₘ (oc ⬝ₘ j) := by
          intro x hx
          rcases (mem_imageM _).mp hx with ⟨i, hin, rfl⟩
          have hij : i ∈ₘ j := by
            rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hc₁_om) (hn_sub_c₁ i hin))
                (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hc₁_om) hjc₁) with h | h | h
            · exact h
            · exact (hj_not_n (h ▸ hin)).elim
            · exact (hj_not_n ((isOrdinalM_mem omegaM_isOrdinal hn).1 i hin j h)).elim
          exact (hiso.2.2 i j (hn_sub_c₁ i hin) hjc₁).mp hij
        have hγ_inacc : IsStronglyInaccessibleM (oc ⬝ₘ j) := (mem_inaccGtM.mp (hAsub _ (hA'_sub_A _ hγA'))).2.1
        have hsb_lt_γ : strictBoundM t_init ∈ₘ (oc ⬝ₘ j) :=
          strictBoundM_mem_regular hγ_inacc.1 (mem_finSubM.mpr ⟨hti_sub_γ, (mem_finSubM.mp ht_init_fin_A').2⟩)
        have hγ_in_C : (oc ⬝ₘ j) ∈ₘ Cfn (strictBoundM t_init) := by
          have h := (mem_diagInterM.mp hγD).2 (strictBoundM t_init) hsb_lt_γ
          rwa [appM_mkFuncM hCfn_def hCfn_U (hκ.1.1.1 _ hγκ _ hsb_lt_γ)] at h
        have hti_in_fin : t_init ∈ₘ finSubM (strictBoundM t_init) := mem_finSubM.mpr
          ⟨fun x hx => mem_strictBoundM_of_mem hx, (mem_finSubM.mp ht_init_fin_A').2⟩
        exact (mem_sInterM.mp hγ_in_C).2 (Bfn t_init) ((mem_imageM hBfn_def).mpr ⟨t_init, hti_in_fin, rfl⟩)
      let E' := E ∩ₘ Bfn t_init
      have hE'_U : E' ∈ₘ U := inter_mem_U hκ hU.1 hEU hBti_U
      obtain ⟨hr_mem, hr_le_q⟩ := pure_ext_mem_and_ple hκ hωκ hU hq hE'_U (fun z hz => (mem_interM.mp hz).1)
      have hsti_sub_s₂ : (s ∪ₘ t_init) ⊆ₘ s₂ := fun z hz => (mem_unionM.mp hz).elim
        (hs_sub_s₂ z) (fun h => (mem_sdiffM.mp (ht_init_sub_t₁ z h)).1)
      have hr_le_pti : ple ℙ (opairM s₂ E') (opairM (s ∪ₘ t_init) (Bfn t_init)) :=
        opairM_ple_prikryPoset hκ hωκ hU hr_mem hpti_mem hsti_sub_s₂ (fun z hz => (mem_interM.mp hz).2) htail_in_B
      exact ⟨opairM s₂ E', hr_le_q, forces_le ℙ hr_le_pti hpti_for⟩
  have hdec_ex : ∃ q : M, ple ℙ q (opairM s A') ∧
      (Forces ℙ q φ xs ∨ Forces ℙ q (∼ φ) xs) := by
    by_cases hneg : Forces ℙ (opairM s A') (∼ φ) xs
    · exact ⟨opairM s A', ple_refl ℙ hp', Or.inr hneg⟩
    · -- `∼ φ` is `φ ⟹ ⊥`, so `Forces ℙ p (∼ φ) xs` is `p ∈ₘ ℙ.P ∧ ∀ q, q ≤ p → Forces ℙ q φ xs → False`!
      have hnot : ¬ ∀ q : M, ple ℙ q (opairM s A') → ¬ Forces ℙ q φ xs := fun hall =>
        hneg ⟨hp', fun q hqp hqf => hall q hqp hqf⟩
      push Not at hnot
      obtain ⟨q, hqle, hqf⟩ := hnot
      exact ⟨q, hqle, Or.inl hqf⟩
  obtain ⟨q, hqle, hqdec⟩ := hdec_ex
  have hq : q ∈ₘ ℙ.P := ple_mem_left ℙ hqle
  obtain ⟨s₀, D, rfl, hs₀, hDU, _, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hq
  have hple := (ple_prikryPoset_iff hκ hωκ hU hq hp').mp hqle
  dsimp only [prikryLe] at hple
  rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM] at hple
  obtain ⟨hs_sub_s₀, hD_sub_A', hdiff_sub_A'⟩ := hple
  let t₀ := s₀ \ₘ s
  have ht₀_fin_A' : t₀ ∈ₘ finSubM A' := mem_finSubM.mpr
    ⟨hdiff_sub_A', isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hs₀).2⟩
  have ht₀_fin_H : t₀ ∈ₘ finSubM H := mem_finSubM.mpr
    ⟨subM_trans (mem_finSubM.mp ht₀_fin_A').1 hA'_sub_H, (mem_finSubM.mp ht₀_fin_A').2⟩
  have ht₀_fin_κ : t₀ ∈ₘ finSubM κ := mem_finSubM.mpr
    ⟨subM_trans (mem_finSubM.mp ht₀_fin_A').1 (hU.1.1 A' hA'_U), (mem_finSubM.mp ht₀_fin_A').2⟩
  have hst₀_eq : (s ∪ₘ t₀) = s₀ := extM fun z => by
    simp only [mem_unionM, t₀, mem_sdiffM]
    exact ⟨fun h => h.elim (hs_sub_s₀ z) And.left,
           fun h => by by_cases hs' : z ∈ₘ s; exact Or.inl hs'; exact Or.inr ⟨h, hs'⟩⟩
  have hn_om : cardM t₀ ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp ht₀_fin_A').2
  refine ⟨A', hA'_U, hA'_sub_A, hp', ?_⟩
  rcases hqdec with hqpos | hqneg
  · have hgp₀ : ∃ B : M, goodPos t₀ B :=
      ⟨D, mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht₀_fin_A').1 hA'_sub_A, (mem_finSubM.mp ht₀_fin_A').2⟩,
       hDU, subM_trans hD_sub_A' hA'_sub_A, hst₀_eq.symm ▸ hq, hst₀_eq.symm ▸ hqpos⟩
    have hc_t₀ : (colM ⬝ₘ t₀) = c0 := by
      rw [appM_mkFuncM hcol_def hcol_val ht₀_fin_κ]; dsimp only [colFn]; split_ifs
      rfl
    refine Or.inl (hdecide_from_witness (cardM t₀) hn_om fun t ht hct => ?_)
    have ht_H : t ∈ₘ finSubM H := mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 hA'_sub_H, (mem_finSubM.mp ht).2⟩
    have ht_κ : t ∈ₘ finSubM κ := mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 (hU.1.1 A' hA'_U), (mem_finSubM.mp ht).2⟩
    have hc_t : (colM ⬝ₘ t) = c0 := (hH_hom t t₀ ht_H ht₀_fin_H hct).trans hc_t₀
    rw [appM_mkFuncM hcol_def hcol_val ht_κ] at hc_t
    have hex_t : ∃ B : M, goodPos t B := by
      dsimp only [colFn] at hc_t; split_ifs at hc_t with h1 h2
      · exact h1
      · have h01 : c0 ∈ₘ c1 := mem_succOrdM.mpr (Or.inl rfl)
        rw [hc_t] at h01; exact (notMem_emptyM c0 h01).elim
      · have h12 : c1 ∈ₘ c2 := mem_succOrdM.mpr (Or.inl rfl)
        rw [hc_t] at h12; exact (notMem_emptyM c1 h12).elim
    exact (hBfn_pos t ht_κ hex_t).2
  · by_cases hgp₀ : ∃ B : M, goodPos t₀ B
    · have hc_t₀ : (colM ⬝ₘ t₀) = c0 := by
        rw [appM_mkFuncM hcol_def hcol_val ht₀_fin_κ]; dsimp only [colFn]; split_ifs
        rfl
      refine Or.inl (hdecide_from_witness (cardM t₀) hn_om fun t ht hct => ?_)
      have ht_H : t ∈ₘ finSubM H := mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 hA'_sub_H, (mem_finSubM.mp ht).2⟩
      have ht_κ : t ∈ₘ finSubM κ := mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 (hU.1.1 A' hA'_U), (mem_finSubM.mp ht).2⟩
      have hc_t : (colM ⬝ₘ t) = c0 := (hH_hom t t₀ ht_H ht₀_fin_H hct).trans hc_t₀
      rw [appM_mkFuncM hcol_def hcol_val ht_κ] at hc_t
      have hex_t : ∃ B : M, goodPos t B := by
        dsimp only [colFn] at hc_t; split_ifs at hc_t with h1 h2
        · exact h1
        · have h01 : c0 ∈ₘ c1 := mem_succOrdM.mpr (Or.inl rfl)
          rw [hc_t] at h01; exact (notMem_emptyM c0 h01).elim
        · have h12 : c1 ∈ₘ c2 := mem_succOrdM.mpr (Or.inl rfl)
          rw [hc_t] at h12; exact (notMem_emptyM c1 h12).elim
      exact (hBfn_pos t ht_κ hex_t).2
    · have hgn₀ : ∃ B : M, goodNeg t₀ B :=
        ⟨D, mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht₀_fin_A').1 hA'_sub_A, (mem_finSubM.mp ht₀_fin_A').2⟩,
         hDU, subM_trans hD_sub_A' hA'_sub_A, hst₀_eq.symm ▸ hq, hst₀_eq.symm ▸ hqneg⟩
      have hc_t₀ : (colM ⬝ₘ t₀) = c1 := by
        rw [appM_mkFuncM hcol_def hcol_val ht₀_fin_κ]; dsimp only [colFn]; split_ifs
        rfl
      refine Or.inr (hdecide_from_witness (cardM t₀) hn_om fun t ht hct => ?_)
      have ht_H : t ∈ₘ finSubM H := mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 hA'_sub_H, (mem_finSubM.mp ht).2⟩
      have ht_κ : t ∈ₘ finSubM κ := mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 (hU.1.1 A' hA'_U), (mem_finSubM.mp ht).2⟩
      have hc_t : (colM ⬝ₘ t) = c1 := (hH_hom t t₀ ht_H ht₀_fin_H hct).trans hc_t₀
      rw [appM_mkFuncM hcol_def hcol_val ht_κ] at hc_t
      have hboth : ¬ (∃ B : M, goodPos t B) ∧ ∃ B : M, goodNeg t B := by
        dsimp only [colFn] at hc_t; split_ifs at hc_t with h1 h2
        · have h01 : c0 ∈ₘ c1 := mem_succOrdM.mpr (Or.inl rfl)
          rw [← hc_t] at h01; exact (notMem_emptyM c0 h01).elim
        · exact ⟨h1, h2⟩
        · have heq10 : c1 = c0 := succOrdM_inj (isOrdinalM_succ isOrdinalM_empty) isOrdinalM_empty hc_t
          have h01 : c0 ∈ₘ c1 := mem_succOrdM.mpr (Or.inl rfl)
          rw [heq10] at h01; exact (notMem_emptyM c0 h01).elim
      exact (hBfn_neg t ht_κ hboth.1 hboth.2).2

/-! ### 4. No New Bounded Subsets, `κ⁺`-c.c., Cardinal & Inaccessibility Preservation -/

/-- Formula `x₀ ⊆ x₁` in `L_ZFC`. -/
def subFormula : L_ZFC.BoundedFormula Empty 2 :=
  ∀' (memF (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega)) ⟹
      memF (Fin.mk 2 (by omega)) (Fin.mk 1 (by omega)))

/-- Formula `x₀ = x₁` in `L_ZFC`. -/
def eqFormula : L_ZFC.BoundedFormula Empty 2 :=
  Term.var (Sum.inr (Fin.mk 0 (by omega))) =' Term.var (Sum.inr (Fin.mk 1 (by omega)))

/-- Pure extension decides any `ℙ`-name for a subset of a ground-model set `X` of size `< κ`. -/
theorem prikry_decide_bounded_rel [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {X τ s A : M} (hXlt : CardLtM X κ)
    (hτ : IsPName (prikryPoset hκ hωκ hU) τ)
    (hp : opairM s A ∈ₘ (prikryPoset hκ hωκ hU).P)
    (hsub : Forces (prikryPoset hκ hωκ hU) (opairM s A) subFormula ![τ, checkM (prikryPoset hκ hωκ hU) X]) :
    ∃ B S₀ : M, B ∈ₘ U ∧ B ⊆ₘ A ∧ S₀ ⊆ₘ X ∧
      opairM s B ∈ₘ (prikryPoset hκ hωκ hU).P ∧
      Forces (prikryPoset hκ hωκ hU) (opairM s B) eqFormula ![τ, checkM (prikryPoset hκ hωκ hU) S₀] := by
  let ℙ := prikryPoset hκ hωκ hU
  let φ_mem : L_ZFC.BoundedFormula Empty 2 := memF (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))
  have hdec_def : Def2 M (fun x B =>
      B ∈ₘ U ∧ B ⊆ₘ A ∧ opairM s B ∈ₘ ℙ.P ∧
        (Forces ℙ (opairM s B) φ_mem ![checkM ℙ x, τ] ∨
         Forces ℙ (opairM s B) (∼ φ_mem) ![checkM ℙ x, τ])) := by
    have hfor2 : ∀ (ψ : L_ZFC.BoundedFormula Empty 2), Def2 M (fun p x => Forces ℙ p ψ ![checkM ℙ x, τ]) := by
      intro ψ
      have hfor3 := definable_forces ℙ ψ
      have h4 : Definable M (fun xs' : Fin 4 → M =>
          (checkM ℙ (xs' 1) = xs' 2 ∧ xs' 3 = τ) ∧ Forces ℙ (xs' 0) ψ ![xs' 2, xs' 3]) :=
        ((Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![1, 2]) (defFn1_checkM ℙ))).and
          (Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![3]) (Def1.eq_const τ)))).and
        (Definable.iff_of_equiv (fun xs' => by
          have hfin : (fun i : Fin 2 => xs' (![0, 2, 3] i.succ)) = ![xs' 2, xs' 3] := by
            ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
          show Forces ℙ (xs' (![0, 2, 3] 0)) ψ (fun i => xs' (![0, 2, 3] i.succ)) ↔ _
          rw [hfin]; rfl) (Definable.reindex (g := ![0, 2, 3]) hfor3))
      have h3 := (Definable.ex h4).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      exact (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]
    have hcomp : Def2 M (fun x B => opairM s B ∈ₘ ℙ.P ∧
        (Forces ℙ (opairM s B) φ_mem ![checkM ℙ x, τ] ∨
         Forces ℙ (opairM s B) (∼ φ_mem) ![checkM ℙ x, τ])) := by
      have h3 : Definable M (fun xs' : Fin 3 → M =>
          opairM s (xs' 1) = xs' 2 ∧ (xs' 2 ∈ₘ ℙ.P ∧
            (Forces ℙ (xs' 2) φ_mem ![checkM ℙ (xs' 0), τ] ∨
             Forces ℙ (xs' 2) (∼ φ_mem) ![checkM ℙ (xs' 0), τ]))) :=
        (Definable.iff_of_equiv (fun xs' => by simp)
          (Definable.reindex (g := ![1, 2]) (DefFn2.fix_left defFn2_opairM s))).and
        ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const ℙ.P))).and
          ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 0]) (hfor2 φ_mem))).or
            (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 0]) (hfor2 (∼ φ_mem))))))
      exact (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]
    exact (Def2.of_def1_right (Def1.mem_const U)).and
      ((Def2.of_def1_right (Def1.of_def2_right A def2_subM)).and hcomp)
  let Wfn : M → M := fun x => sepM U (Def1.of_def2_left x hdec_def)
  have hW_def : DefFn1 M Wfn := by
    have h3 : Def3 M (fun x W B => B ∈ₘ W ↔ B ∈ₘ U ∧
        (B ∈ₘ U ∧ B ⊆ₘ A ∧ opairM s B ∈ₘ ℙ.P ∧
          (Forces ℙ (opairM s B) φ_mem ![checkM ℙ x, τ] ∨
           Forces ℙ (opairM s B) (∼ φ_mem) ![checkM ℙ x, τ]))) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Def3.of_def1_2 (Def1.mem_const U)).and
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) hdec_def)))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun x W =>
      ⟨fun h => extM fun B => (mem_sepM _).trans (h B).symm, fun h B => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def X
  have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ B : M, B ∈ₘ W := fun W hW => by
    rcases (hWfam_mem W).mp hW with ⟨x, _, rfl⟩
    obtain ⟨B, hBU, hBA, hpB, hdec⟩ := prikry_lemma hκ hωκ hU φ_mem ![checkM ℙ x, τ]
      (fun i => Fin.cases (isPName_checkM ℙ x) (fun j => Fin.cases hτ (fun k => Fin.elim0 k) j) i) hp
    exact ⟨B, (mem_sepM _).mpr ⟨hBU, hBU, hBA, hpB, hdec⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
  let Bfn : M → M := fun x => ch ⬝ₘ Wfn x
  have hBfn_def : DefFn1 M Bfn := DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)
  obtain ⟨Bcol, hBcol_mem⟩ := image_exists hBfn_def X
  have hBcol_U : Bcol ⊆ₘ U := fun B hB => by
    rcases (hBcol_mem B).mp hB with ⟨x, hxX, rfl⟩
    exact ((mem_sepM _).mp (hch_mem (Wfn x) ((hWfam_mem _).mpr ⟨x, hxX, rfl⟩))).1
  have hBcol_lt : CardLtM Bcol κ := cardLtM_of_le_cardLtM hκ (cardLeM_imageM hBfn_def hBcol_mem) hXlt
  let B := A ∩ₘ sInterM κ Bcol
  have hAU : A ∈ₘ U := by
    obtain ⟨_, _, heq, _, hAU', _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
    exact (opairM_inj heq).2 ▸ hAU'
  have hBU : B ∈ₘ U := inter_mem_U hκ hU.1 hAU (sInter_mem_U hU.1 hBcol_U hBcol_lt)
  have hBA : B ⊆ₘ A := fun z hz => (mem_interM.mp hz).1
  obtain ⟨hpB, hpB_le_p⟩ := pure_ext_mem_and_ple hκ hωκ hU hp hBU hBA
  have hS₀_def : Def1 M (fun x => Forces ℙ (opairM s B) φ_mem ![checkM ℙ x, τ]) := by
    have hfor3 := definable_forces ℙ φ_mem
    have h4 : Definable M (fun xs' : Fin 4 → M =>
        ((xs' 1 = opairM s B ∧ checkM ℙ (xs' 0) = xs' 2) ∧ xs' 3 = τ) ∧
          Forces ℙ (xs' 1) φ_mem ![xs' 2, xs' 3]) :=
      (((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const (opairM s B)))).and
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) (defFn1_checkM ℙ)))).and
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![3]) (Def1.eq_const τ)))).and
      (Definable.iff_of_equiv (fun xs' => by
        have hfin : (fun i : Fin 2 => xs' (![1, 2, 3] i.succ)) = ![xs' 2, xs' 3] := by
          ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
        show Forces ℙ (xs' (![1, 2, 3] 0)) φ_mem (fun i => xs' (![1, 2, 3] i.succ)) ↔ _
        rw [hfin]; rfl) (Definable.reindex (g := ![1, 2, 3]) hfor3))
    have h3 := (Definable.ex h4).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
    have h2 := (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
    exact (Definable.ex h2).iff_of_equiv fun xs' => by simp [Fin.snoc]
  obtain ⟨S₀, hS₀_mem⟩ := sep_exists hS₀_def X
  have hS₀_sub : S₀ ⊆ₘ X := fun x hx => ((hS₀_mem x).mp hx).1
  refine ⟨B, S₀, hBU, hBA, hS₀_sub, hpB, ?_⟩
  rw [forces_iff_forall_generic ℙ eqFormula ![τ, checkM ℙ S₀]
    (fun i => Fin.cases hτ (fun j => Fin.cases (isPName_checkM ℙ S₀) (fun k => Fin.elim0 k) j) i) hpB]
  intro G hG hpBG
  have hpAG : opairM s A ∈ G := hG.upward hpBG hp hpB_le_p
  have hsub_ext : mkExt ℙ hG ⟨τ, hτ⟩ ⊆ₘ embedG ℙ hG X := by
    have hreal := (truth_lemma ℙ hG subFormula ![⟨τ, hτ⟩, ⟨checkM ℙ X, isPName_checkM ℙ X⟩]).mpr ⟨opairM s A, hpAG, by
      convert hsub using 1; ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i⟩
    intro a ha
    have h1 := hreal a
    simp only [BoundedFormula.Realize, memF] at h1
    exact h1 ha
  change mkExt ℙ hG ⟨τ, hτ⟩ = embedG ℙ hG S₀
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG]
  constructor
  · intro haτ
    rcases (mem_embedG_iff ℙ hG a X).mp (hsub_ext a haτ) with ⟨x, hxX, rfl⟩
    refine ⟨x, (hS₀_mem x).mpr ⟨hxX, ?_⟩, rfl⟩
    have hBx := ((mem_sepM _).mp (hch_mem (Wfn x) ((hWfam_mem _).mpr ⟨x, hxX, rfl⟩))).2
    have hB_sub_Bx : B ⊆ₘ Bfn x := fun z hz =>
      (mem_sInterM.mp (mem_interM.mp hz).2).2 (Bfn x) ((hBcol_mem _).mpr ⟨x, hxX, rfl⟩)
    have hpB_le_Bx : ple ℙ (opairM s B) (opairM s (Bfn x)) :=
      (pure_ext_mem_and_ple hκ hωκ hU hBx.2.2.1 hBU hB_sub_Bx).2
    rcases hBx.2.2.2 with hpos | hneg
    · exact forces_le ℙ hpB_le_Bx hpos
    · exfalso
      have hnegB : Forces ℙ (opairM s B) (∼ φ_mem) ![checkM ℙ x, τ] := forces_le ℙ hpB_le_Bx hneg
      have hreal := (truth_lemma ℙ hG (∼ φ_mem) ![⟨checkM ℙ x, isPName_checkM ℙ x⟩, ⟨τ, hτ⟩]).mpr ⟨opairM s B, hpBG, by
        convert hnegB using 1; ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i⟩
      have hnot : ¬ (embedG ℙ hG x ∈ₘ mkExt ℙ hG ⟨τ, hτ⟩) := by
        intro hm; exact hreal hm
      exact hnot haτ
  · rintro ⟨x, hxS₀, rfl⟩
    have hfor := ((hS₀_mem x).mp hxS₀).2
    have hreal := (truth_lemma ℙ hG φ_mem ![⟨checkM ℙ x, isPName_checkM ℙ x⟩, ⟨τ, hτ⟩]).mpr ⟨opairM s B, hpBG, by
      convert hfor using 1; ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i⟩
    exact hreal

/-- Prikry forcing adds no new subsets of any ground-model set `X` with `CardLtM X κ`. -/
theorem prikry_no_new_bounded_subset [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) {X : M} (hXlt : CardLtM X κ)
    {S : ForcingExt (prikryPoset hκ hωκ hU) hG} (hS : S ⊆ₘ embedG (prikryPoset hκ hωκ hU) hG X) :
    ∃ S₀ : M, S₀ ⊆ₘ X ∧ S = embedG (prikryPoset hκ hωκ hU) hG S₀ := by
  let ℙ := prikryPoset hκ hωκ hU
  obtain ⟨τ, rfl⟩ := Quotient.exists_rep S
  have hreal_sub : subFormula.Realize Empty.elim (fun i => mkExt ℙ hG (![τ, ⟨checkM ℙ X, isPName_checkM ℙ X⟩] i)) := by
    intro a ha
    exact hS a ha
  obtain ⟨p₀, hp₀G, hp₀for⟩ :=
    (truth_lemma ℙ hG subFormula ![τ, ⟨checkM ℙ X, isPName_checkM ℙ X⟩]).mp hreal_sub
  have hp₀for' : Forces ℙ p₀ subFormula ![τ.1, checkM ℙ X] := by
    convert hp₀for using 1; ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have hD_def : Def1 M (fun r => ∃ S₀ : M, S₀ ⊆ₘ X ∧ Forces ℙ r eqFormula ![τ.1, checkM ℙ S₀]) := by
    have hfor3 := definable_forces ℙ eqFormula
    have h3 : Definable M (fun xs' : Fin 3 → M =>
        (xs' 1 ⊆ₘ X ∧ checkM ℙ (xs' 1) = xs' 2) ∧ Forces ℙ (xs' 0) eqFormula ![τ.1, xs' 2]) := by
      have h4 : Definable M (fun xs' : Fin 4 → M =>
          ((xs' 1 ⊆ₘ X ∧ checkM ℙ (xs' 1) = xs' 2) ∧ xs' 3 = τ.1) ∧
            Forces ℙ (xs' 0) eqFormula ![xs' 3, xs' 2]) :=
        (((Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![1]) (Def1.of_def2_right X def2_subM))).and
          (Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![1, 2]) (defFn1_checkM ℙ)))).and
          (Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![3]) (Def1.eq_const τ.1)))).and
        (Definable.iff_of_equiv (fun xs' => by
          have hfin : (fun i : Fin 2 => xs' (![0, 3, 2] i.succ)) = ![xs' 3, xs' 2] := by
            ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
          show Forces ℙ (xs' (![0, 3, 2] 0)) eqFormula (fun i => xs' (![0, 3, 2] i.succ)) ↔ _
          rw [hfin]; rfl) (Definable.reindex (g := ![0, 3, 2]) hfor3))
      exact (Definable.ex h4).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
    have h2 := (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
    exact (Definable.ex h2).iff_of_equiv fun xs' => by simp [Fin.snoc]
  obtain ⟨D, hD_mem⟩ := sep_exists hD_def ℙ.P
  have hD_dense : IsDenseBelowM ℙ D p₀ := by
    refine ⟨fun r hr => ((hD_mem r).mp hr).1, fun q hq hqp₀ => ?_⟩
    obtain ⟨s, A, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hq
    obtain ⟨B, S₀, hBU, hBA, hS₀sub, hpB, hforEq⟩ :=
      prikry_decide_bounded_rel hκ hωκ hU hXlt τ.2 hq (forces_le ℙ hqp₀ hp₀for')
    exact ⟨opairM s B, (hD_mem _).mpr ⟨hpB, S₀, hS₀sub, hforEq⟩,
      (pure_ext_mem_and_ple hκ hωκ hU hq hBU hBA).2⟩
  obtain ⟨r, hrG, hrD, _⟩ := IsGenericFilter.meets_denseBelow ℙ hG hp₀G hD_dense
  obtain ⟨S₀, hS₀sub, hforEq⟩ := ((hD_mem r).mp hrD).2
  have hreal := (truth_lemma ℙ hG eqFormula ![τ, ⟨checkM ℙ S₀, isPName_checkM ℙ S₀⟩]).mpr ⟨r, hrG, by
    convert hforEq using 1; ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i⟩
  exact ⟨S₀, hS₀sub, hreal⟩

/-- Product of two sets of size `< κ` has size `< κ` for any uncountable cardinal `κ`. -/
lemma cardLtM_prod {κ X Y : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hX : CardLtM X κ) (hY : CardLtM Y κ) : CardLtM (X ×ₘ Y) κ := by
  have hX_lt : cardM X ∈ₘ κ := by rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hX
  have hY_lt : cardM Y ∈ₘ κ := by rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hY
  have hXord : IsOrdinalM (cardM X) := (cardM_isCardinal X).1
  have hYord : IsOrdinalM (cardM Y) := (cardM_isCardinal Y).1
  have hmax : ∃ μ : M, IsInfCardinalM μ ∧ μ ∈ₘ κ ∧ CardLeM X μ ∧ CardLeM Y μ := by
    by_cases h1 : cardM X ⊆ₘ cardM Y
    · by_cases h2 : cardM Y ⊆ₘ omegaM M
      · exact ⟨omegaM M, ⟨omegaM_isCardinal, subM_refl _⟩, hωκ,
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X))) (cardLeM_of_subM (subM_trans h1 h2)),
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Y))) (cardLeM_of_subM h2)⟩
      · have hωY : omegaM M ⊆ₘ cardM Y := by
          rcases ord_trichotomy omegaM_isOrdinal hYord with h | h | h
          · exact hYord.1 _ h
          · rw [h]; exact subM_refl _
          · exact (h2 (omegaM_isOrdinal.1 _ h)).elim
        exact ⟨cardM Y, ⟨cardM_isCardinal Y, hωY⟩, hY_lt,
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X))) (cardLeM_of_subM h1),
          cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Y))⟩
    · have hYX : cardM Y ⊆ₘ cardM X := by
        rcases ord_trichotomy hXord hYord with h | h | h
        · exact (h1 (hYord.1 _ h)).elim
        · rw [h]; exact subM_refl _
        · exact hXord.1 _ h
      by_cases h2 : cardM X ⊆ₘ omegaM M
      · exact ⟨omegaM M, ⟨omegaM_isCardinal, subM_refl _⟩, hωκ,
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X))) (cardLeM_of_subM h2),
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Y))) (cardLeM_of_subM (subM_trans hYX h2))⟩
      · have hωX : omegaM M ⊆ₘ cardM X := by
          rcases ord_trichotomy omegaM_isOrdinal hXord with h | h | h
          · exact hXord.1 _ h
          · rw [h]; exact subM_refl _
          · exact (h2 (omegaM_isOrdinal.1 _ h)).elim
        exact ⟨cardM X, ⟨cardM_isCardinal X, hωX⟩, hX_lt,
          cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)),
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Y))) (cardLeM_of_subM hYX)⟩
  obtain ⟨μ, hμinf, hμκ, hXμ, hYμ⟩ := hmax
  have hprod_le : CardLeM (X ×ₘ Y) (μ ×ₘ μ) := by
    obtain ⟨fx, hfx⟩ := hXμ
    obtain ⟨fy, hfy⟩ := hYμ
    let Φ : M → M := fun p => opairM (fx ⬝ₘ fstM p) (fy ⬝ₘ sndM p)
    have hΦ_def : DefFn1 M Φ :=
      defFn1_comp_pair
        (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM fx))
        (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM fy))
        defFn2_opairM
    have hΦ_val : ∀ p : M, p ∈ₘ (X ×ₘ Y) → Φ p ∈ₘ (μ ×ₘ μ) := fun p hp => by
      rcases mem_prodM.mp hp with ⟨a, ha, b, hb, rfl⟩
      dsimp only [Φ]; rw [fstM_opairM, sndM_opairM]
      exact mem_prodM.mpr ⟨fx ⬝ₘ a, appM_mem hfx.1 ha, fy ⬝ₘ b, appM_mem hfy.1 hb, rfl⟩
    refine ⟨mkFuncM (X ×ₘ Y) hΦ_def, isFuncM_mkFuncM hΦ_def hΦ_val, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
    rw [appM_mkFuncM hΦ_def hΦ_val hp₁, appM_mkFuncM hΦ_def hΦ_val hp₂] at heq
    rcases mem_prodM.mp hp₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_prodM.mp hp₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    dsimp only [Φ] at heq; rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at heq
    obtain ⟨h1, h2⟩ := opairM_inj heq
    rw [hfx.2 a₁ ha₁ a₂ ha₂ h1, hfy.2 b₁ hb₁ b₂ hb₂ h2]
  exact cardLtM_of_le_cardLtM hκ
    (cardLeM_trans hprod_le (cardLeM_of_cardEqM (hessenberg_mul μ hμinf)))
    (cardLtM_of_mem_cardinal hκ hμκ)

/-- Prikry forcing adds no new bounded functions `embedG X → embedG Y` when `|X|, |Y| < κ`. -/
theorem prikry_no_new_bounded_func [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) {X Y : M}
    (hXlt : CardLtM X κ) (hYlt : CardLtM Y κ)
    {f : ForcingExt (prikryPoset hκ hωκ hU) hG}
    (hf : IsFuncM f (embedG (prikryPoset hκ hωκ hU) hG X) (embedG (prikryPoset hκ hωκ hU) hG Y)) :
    ∃ f₀ : M, IsFuncM f₀ X Y ∧ f = embedG (prikryPoset hκ hωκ hU) hG f₀ := by
  let ℙ := prikryPoset hκ hωκ hU
  have hf_sub : f ⊆ₘ embedG ℙ hG (X ×ₘ Y) := by
    rw [embedG_prodM ℙ hG]
    exact hf.1
  obtain ⟨f₀, _, rfl⟩ := prikry_no_new_bounded_subset hκ hωκ hU hG (cardLtM_prod hκ hωκ hXlt hYlt) hf_sub
  exact ⟨f₀, (embedG_isFuncM ℙ hG).mp hf, rfl⟩

/-- Prikry forcing has the `κ⁺`-chain condition (conditions with equal stems are compatible). -/
theorem prikry_kappaSucc_cc {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) :
    IsKappaCCM (prikryPoset hκ hωκ hU) (succCardM κ) := by
  let ℙ := prikryPoset hκ hωκ hU
  refine ⟨(succCardM_isRegular hκ).1, fun A hA => ?_⟩
  have hsc := succCardM_spec hκ.1
  have hfst_val : ∀ p : M, p ∈ₘ A → fstM p ∈ₘ finSubM κ := fun p hp => by
    obtain ⟨s, B, rfl, hs, _, _, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hA.1 p hp)
    rw [fstM_opairM]
    exact mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp hs).1 (sepM_sub _), (mem_finSubM.mp hs).2⟩
  have hA_le_fin : CardLeM A (finSubM κ) := by
    refine ⟨mkFuncM A defFn1_fstM, isFuncM_mkFuncM defFn1_fstM hfst_val, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
    rw [appM_mkFuncM defFn1_fstM hfst_val hp₁, appM_mkFuncM defFn1_fstM hfst_val hp₂] at heq
    by_contra hne
    obtain ⟨s₁, B₁, rfl, hs₁, hB₁U, hB₁sub, hall₁⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hA.1 p₁ hp₁)
    obtain ⟨s₂, B₂, rfl, hs₂, hB₂U, hB₂sub, hall₂⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hA.1 p₂ hp₂)
    rw [fstM_opairM, fstM_opairM] at heq
    subst heq
    have hB₁₂U : (B₁ ∩ₘ B₂) ∈ₘ U := inter_mem_U hκ hU.1 hB₁U hB₂U
    obtain ⟨hq, hq_le₁⟩ := pure_ext_mem_and_ple hκ hωκ hU (hA.1 _ hp₁) hB₁₂U (fun z hz => (mem_interM.mp hz).1)
    have hq_le₂ : ple ℙ (opairM s₁ (B₁ ∩ₘ B₂)) (opairM s₁ B₂) :=
      (pure_ext_mem_and_ple hκ hωκ hU (hA.1 _ hp₂) hB₁₂U (fun z hz => (mem_interM.mp hz).2)).2
    exact hA.2 _ _ hp₁ hp₂ hne ⟨opairM s₁ (B₁ ∩ₘ B₂), hq, hq_le₁, hq_le₂⟩
  have hA_le_κ : CardLeM A κ := cardLeM_trans hA_le_fin (cardLeM_finSubM hκ (cardLeM_refl κ))
  have hc_le : cardM A ⊆ₘ κ := by
    rw [← cardM_eq_self hκ.1]; exact cardM_le_iff.mpr hA_le_κ
  have hc_lt : cardM A ∈ₘ succCardM κ := by
    rcases (ord_sub_iff (cardM_isCardinal A).1 hκ.1.1).mp hc_le with hlt | heq
    · exact hsc.1.1.1 κ hsc.2.2.1 _ hlt
    · exact heq ▸ hsc.2.2.1
  exact cardM_lt_iff.mp (by rw [cardM_eq_self hsc.1]; exact hc_lt)

/-- Prikry forcing preserves ALL cardinals of `M`! -/
theorem prikry_preserves_cardinals [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) {μ : M} (hμ : IsCardinalM μ) :
    IsCardinalM (embedG (prikryPoset hκ hωκ hU) hG μ) := by
  let ℙ := prikryPoset hκ hωκ hU
  rcases ord_trichotomy hμ.1 hκ.1.1 with hlt | heq | hgt
  · refine ⟨(embedG_isOrdinalM ℙ hG).mpr hμ.1, fun α hα ⟨f, hfbij⟩ => ?_⟩
    rcases (mem_embedG_iff ℙ hG α μ).mp hα with ⟨α₀, hα₀μ, rfl⟩
    have hα₀κ : α₀ ∈ₘ κ := hκ.1.1.1 μ hlt α₀ hα₀μ
    obtain ⟨f₀, _, rfl⟩ := prikry_no_new_bounded_func hκ hωκ hU hG
      (cardLtM_of_mem_cardinal hκ hα₀κ) (cardLtM_of_mem_cardinal hκ hlt) hfbij.1.1
    exact hμ.2 α₀ hα₀μ ⟨f₀, (embedG_isBijM ℙ hG).mp hfbij⟩
  · rw [heq]
    refine ⟨(embedG_isOrdinalM ℙ hG).mpr hκ.1.1, fun α hα ⟨f, hfbij⟩ => ?_⟩
    rcases (mem_embedG_iff ℙ hG α κ).mp hα with ⟨α₀, hα₀κ, rfl⟩
    have hsc_lt : succCardM (cardM α₀) ∈ₘ κ := by
      have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
      have hc_lt : cardM α₀ ∈ₘ κ := by
        rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr (cardLtM_of_mem_cardinal hκ hα₀κ)
      have hsc := succCardM_spec (cardM_isCardinal α₀)
      have hP_lt : cardM (powersetM (cardM α₀)) ∈ₘ κ := by
        rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr (hκ_inacc.2.2 _ hc_lt)
      have hc_lt_P : cardM α₀ ∈ₘ cardM (powersetM (cardM α₀)) := by
        have h1 : cardM (cardM α₀) ∈ₘ cardM (powersetM (cardM α₀)) :=
          cardM_lt_iff.mpr (cardLtM_powerset (cardM α₀))
        rwa [cardM_eq_self (cardM_isCardinal α₀)] at h1
      rcases ord_trichotomy hsc.1.1 hκ.1.1 with h | h | h
      · exact h
      · exfalso
        have hsub := hsc.2.2.2 _ (h.symm ▸ hP_lt) (cardM_isCardinal _)
        exact mem_irreflM _ (hsub _ hc_lt_P)
      · exfalso
        have hsub := hsc.2.2.2 κ h hκ.1
        exact mem_irreflM _ (hsub _ hc_lt)
    have hsc_card_ext : IsCardinalM (embedG ℙ hG (succCardM (cardM α₀))) := by
      have hsc := succCardM_spec (cardM_isCardinal α₀)
      refine ⟨(embedG_isOrdinalM ℙ hG).mpr hsc.1.1, fun β hβ ⟨g, hgbij⟩ => ?_⟩
      rcases (mem_embedG_iff ℙ hG β _).mp hβ with ⟨β₀, hβ₀, rfl⟩
      have hβ₀κ : β₀ ∈ₘ κ := hκ.1.1.1 _ hsc_lt β₀ hβ₀
      obtain ⟨g₀, _, rfl⟩ := prikry_no_new_bounded_func hκ hωκ hU hG
        (cardLtM_of_mem_cardinal hκ hβ₀κ) (cardLtM_of_mem_cardinal hκ hsc_lt) hgbij.1.1
      exact hsc.1.2 β₀ hβ₀ ⟨g₀, (embedG_isBijM ℙ hG).mp hgbij⟩
    have hsc := succCardM_spec (cardM_isCardinal α₀)
    have hα₀_lt_sc : cardM α₀ ∈ₘ succCardM (cardM α₀) := hsc.2.2.1
    have hle1 : CardLeM (embedG ℙ hG (succCardM (cardM α₀))) (embedG ℙ hG κ) :=
      cardLeM_of_subM (((embedG_isOrdinalM ℙ hG).mpr hκ.1.1).1 _ ((embedG_mem_iff ℙ hG).mpr hsc_lt))
    have hle2 : CardLeM (embedG ℙ hG (succCardM (cardM α₀))) (embedG ℙ hG α₀) :=
      cardLeM_trans hle1 (cardLeM_of_cardEqM (cardEqM_symm ⟨f, hfbij⟩))
    have hle3 : CardLeM (embedG ℙ hG α₀) (embedG ℙ hG (cardM α₀)) := by
      obtain ⟨e, hebij⟩ := cardM_cardEq α₀
      exact cardLeM_of_cardEqM (cardEqM_symm ⟨embedG ℙ hG e, (embedG_isBijM ℙ hG).mpr hebij⟩)
    exact not_cardLeM_of_ord_lt hsc_card_ext ((embedG_mem_iff ℙ hG).mpr hα₀_lt_sc) (cardLeM_trans hle2 hle3)
  · have hsc := succCardM_spec hκ.1
    have hsc_le_μ : succCardM κ ⊆ₘ μ := by
      rcases ord_trichotomy hsc.1.1 hμ.1 with h | h | h
      · exact hμ.1.1 _ h
      · rw [h]; exact subM_refl _
      · exfalso
        have hsub := hsc.2.2.2 μ h hμ
        exact mem_irreflM _ (hsub _ hgt)
    have hsc_reg : IsRegularCardM (succCardM κ) := succCardM_isRegular hκ
    exact kappaCC_preserves_cardinals_ge ℙ hG (prikry_kappaSucc_cc hκ hωκ hU) hsc_reg hμ hsc_le_μ

/-- Prikry forcing preserves every strongly inaccessible cardinal `α < κ`! -/
theorem prikry_preserves_inacc [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) {α : M} (hακ : α ∈ₘ κ)
    (hα : IsStronglyInaccessibleM α) :
    IsStronglyInaccessibleM (embedG (prikryPoset hκ hωκ hU) hG α) := by
  let ℙ := prikryPoset hκ hωκ hU
  have hα_card : IsCardinalM (embedG ℙ hG α) := prikry_preserves_cardinals hκ hωκ hU hG hα.1.1.1
  have hω_lt : omegaM (ForcingExt ℙ hG) ∈ₘ embedG ℙ hG α := by
    rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hα.2.1
  have hα_inf : IsInfCardinalM (embedG ℙ hG α) := ⟨hα_card, hα_card.1.1 _ hω_lt⟩
  refine ⟨⟨hα_inf, fun β f hβα hf => ?_⟩, hω_lt, fun μ hμα => ?_⟩
  · rcases (mem_embedG_iff ℙ hG β α).mp hβα with ⟨β₀, hβ₀α, rfl⟩
    have hβ₀κ : β₀ ∈ₘ κ := hκ.1.1.1 α hακ β₀ hβ₀α
    obtain ⟨f₀, hf₀, rfl⟩ := prikry_no_new_bounded_func hκ hωκ hU hG
      (cardLtM_of_mem_cardinal hκ hβ₀κ) (cardLtM_of_mem_cardinal hκ hακ) hf
    obtain ⟨δ, hδα, hδbd⟩ := hα.1.2 β₀ f₀ hβ₀α hf₀
    refine ⟨embedG ℙ hG δ, (embedG_mem_iff ℙ hG).mpr hδα, fun i hi => ?_⟩
    rcases (mem_embedG_iff ℙ hG i β₀).mp hi with ⟨i₀, hi₀, rfl⟩
    rw [embedG_appM ℙ hG hf₀ hi₀]
    exact (embedG_mem_iff ℙ hG).mpr (hδbd i₀ hi₀)
  · rcases (mem_embedG_iff ℙ hG μ α).mp hμα with ⟨μ₀, hμ₀α, rfl⟩
    have hμ₀κ : μ₀ ∈ₘ κ := hκ.1.1.1 α hακ μ₀ hμ₀α
    have hpow_eq : powersetM (embedG ℙ hG μ₀) = embedG ℙ hG (powersetM μ₀) := by
      apply extM; intro S
      rw [mem_powersetM, mem_embedG_iff ℙ hG]
      constructor
      · intro hS
        obtain ⟨S₀, hS₀sub, rfl⟩ := prikry_no_new_bounded_subset hκ hωκ hU hG (cardLtM_of_mem_cardinal hκ hμ₀κ) hS
        exact ⟨S₀, mem_powersetM.mpr hS₀sub, rfl⟩
      · rintro ⟨S₀, hS₀, rfl⟩
        exact (embedG_subM ℙ hG).mpr (mem_powersetM.mp hS₀)
    rw [hpow_eq]
    have hP_lt : CardLtM (powersetM μ₀) α := hα.2.2 μ₀ hμ₀α
    have hc_lt : cardM (powersetM μ₀) ∈ₘ α := by
      rw [← cardM_eq_self hα.1.1.1]; exact cardM_lt_iff.mpr hP_lt
    obtain ⟨e, hebij⟩ := cardM_cardEq (powersetM μ₀)
    have hle : CardLeM (embedG ℙ hG (powersetM μ₀)) (embedG ℙ hG (cardM (powersetM μ₀))) :=
      cardLeM_of_cardEqM (cardEqM_symm ⟨embedG ℙ hG e, (embedG_isBijM ℙ hG).mpr hebij⟩)
    have hc_le : cardM (embedG ℙ hG (powersetM μ₀)) ⊆ₘ embedG ℙ hG (cardM (powersetM μ₀)) :=
      subM_trans (cardM_le_iff.mpr hle) (cardM_sub_ord ((embedG_isOrdinalM ℙ hG).mpr (cardM_isCardinal _).1))
    have hc_lt_ext : cardM (embedG ℙ hG (powersetM μ₀)) ∈ₘ embedG ℙ hG α := by
      rcases (ord_sub_iff (cardM_isCardinal _).1 ((embedG_isOrdinalM ℙ hG).mpr (cardM_isCardinal _).1)).mp hc_le with h | h
      · exact hα_card.1.1 _ ((embedG_mem_iff ℙ hG).mpr hc_lt) _ h
      · exact h ▸ (embedG_mem_iff ℙ hG).mpr hc_lt
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hα_card]; exact hc_lt_ext)

/-- `embedG` preserves `succCardM (omegaM M)` under Prikry forcing! -/
lemma prikry_embedG_omega1 [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G : Set M}
    (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    embedG (prikryPoset hκ hωκ hU) hG (succCardM (omegaM M)) =
      succCardM (omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG)) := by
  let ℙ := prikryPoset hκ hωκ hU
  have hscM := succCardM_spec (omegaM_isCardinal (M := M))
  have hscE := succCardM_spec (omegaM_isCardinal (M := ForcingExt ℙ hG))
  have hcard : IsCardinalM (embedG ℙ hG (succCardM (omegaM M))) :=
    prikry_preserves_cardinals hκ hωκ hU hG hscM.1
  have hω_lt : omegaM (ForcingExt ℙ hG) ∈ₘ embedG ℙ hG (succCardM (omegaM M)) := by
    rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hscM.2.2.1
  refine succCardM_unique (M := ForcingExt ℙ hG) ⟨hcard, omegaM_isCardinal, hω_lt, fun c hc hccard => ?_⟩ hscE
  rcases (mem_embedG_iff ℙ hG c _).mp hc with ⟨c₀, hc₀, rfl⟩
  have hc₀_card : IsCardinalM c₀ := embedG_isCardinalM_down ℙ hG hccard
  have hsub := hscM.2.2.2 c₀ hc₀ hc₀_card
  rw [← embedG_omegaM ℙ hG]
  exact (embedG_subM ℙ hG).mpr hsub

/-! ### 5. The Prikry Generic Sequence & Uniform Decision Density (Koepke §3) -/

/-- The generic Prikry set `PrikrySet := ⋃ {fstM p | p ∈ₘ Gdot}` inside `ForcingExt ℙ hG`. -/
noncomputable def prikrySetM {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    ForcingExt (prikryPoset hκ hωκ hU) hG :=
  sUnionM (imageM (mkExt (prikryPoset hκ hωκ hU) hG ⟨Gdot (prikryPoset hκ hωκ hU), isPName_Gdot _⟩) defFn1_fstM)

/-- The canonical Prikry sequence `prikrySeqM := ordCollapseM prikrySetM` inside `ForcingExt ℙ hG`. -/
noncomputable def prikrySeqM {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    ForcingExt (prikryPoset hκ hωκ hU) hG :=
  ordCollapseM (prikrySetM hκ hωκ hU hG)

lemma mem_prikrySetM_iff {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G)
    (x : ForcingExt (prikryPoset hκ hωκ hU) hG) :
    x ∈ₘ prikrySetM hκ hωκ hU hG ↔
      ∃ s A : M, opairM s A ∈ G ∧ x ∈ₘ embedG (prikryPoset hκ hωκ hU) hG s := by
  let ℙ := prikryPoset hκ hωκ hU
  dsimp only [prikrySetM]
  rw [mem_sUnionM]
  constructor
  · rintro ⟨S, hSimg, hxS⟩
    rcases (mem_imageM defFn1_fstM).mp hSimg with ⟨q, hqGdot, rfl⟩
    rcases (mem_Gdot_iff ℙ hG q).mp hqGdot with ⟨p, hpG, rfl⟩
    obtain ⟨s, A, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P p hpG)
    rw [embedG_opairM ℙ hG, fstM_opairM] at hxS
    exact ⟨s, A, hpG, hxS⟩
  · rintro ⟨s, A, hpG, hxs⟩
    refine ⟨embedG ℙ hG s, (mem_imageM defFn1_fstM).mpr ⟨embedG ℙ hG (opairM s A),
      (mem_Gdot_iff ℙ hG _).mpr ⟨opairM s A, hpG, rfl⟩, ?_⟩, hxs⟩
    rw [embedG_opairM ℙ hG, fstM_opairM]

lemma prikrySetM_sub_inaccGtM {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    prikrySetM hκ hωκ hU hG ⊆ₘ embedG (prikryPoset hκ hωκ hU) hG (inaccGtM κ) := by
  intro x hx
  rcases (mem_prikrySetM_iff hκ hωκ hU hG x).mp hx with ⟨s, A, hpG, hxs⟩
  obtain ⟨s', A', heq, hs, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P _ hpG)
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  exact (embedG_subM _ hG).mpr (mem_finSubM.mp hs).1 x hxs

lemma prikrySetM_sub_kappa {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    prikrySetM hκ hωκ hU hG ⊆ₘ embedG (prikryPoset hκ hωκ hU) hG κ :=
  subM_trans (prikrySetM_sub_inaccGtM hκ hωκ hU hG) ((embedG_subM _ hG).mpr (sepM_sub _))

/-- For any condition `(s, A) ∈ G`, every element of `prikrySetM` either lies in `embedG s`
or lies in `embedG A` (and is strictly greater than every element of `embedG s`). -/
lemma mem_prikrySetM_of_cond_mem_G {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G)
    {s A : M} (hpG : opairM s A ∈ G)
    {x : ForcingExt (prikryPoset hκ hωκ hU) hG} (hx : x ∈ₘ prikrySetM hκ hωκ hU hG) :
    x ∈ₘ embedG (prikryPoset hκ hωκ hU) hG s ∨ x ∈ₘ embedG (prikryPoset hκ hωκ hU) hG A := by
  let ℙ := prikryPoset hκ hωκ hU
  rcases (mem_prikrySetM_iff hκ hωκ hU hG x).mp hx with ⟨s₁, A₁, hp₁G, hxs₁⟩
  obtain ⟨r, hrG, hr_le₁, hr_le⟩ := hG.compat hp₁G hpG
  obtain ⟨s₂, A₂, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P r hrG)
  have h1 := (ple_prikryPoset_iff hκ hωκ hU (hG.sub_P _ hrG) (hG.sub_P _ hp₁G)).mp hr_le₁
  have h2 := (ple_prikryPoset_iff hκ hωκ hU (hG.sub_P _ hrG) (hG.sub_P _ hpG)).mp hr_le
  dsimp only [prikryLe] at h1 h2
  rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM] at h1 h2
  have hxs₂ : x ∈ₘ embedG ℙ hG s₂ := (embedG_subM ℙ hG).mpr h1.1 x hxs₁
  rcases (mem_embedG_iff ℙ hG x s₂).mp hxs₂ with ⟨α, hαs₂, rfl⟩
  by_cases hαs : α ∈ₘ s
  · exact Or.inl ((embedG_mem_iff ℙ hG).mpr hαs)
  · exact Or.inr ((embedG_mem_iff ℙ hG).mpr (h2.2.2 α (mem_sdiffM.mpr ⟨hαs₂, hαs⟩)))

/-- The canonical Prikry sequence `prikrySeqM` has domain `omegaM M₁` and is an order isomorphism
onto `prikrySetM`. -/
theorem prikrySeqM_spec {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    IsOrdIsoM (prikrySeqM hκ hωκ hU hG) (omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG))
      (prikrySetM hκ hωκ hU hG) := by
  let ℙ := prikryPoset hκ hωκ hU
  have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  have hset_sub := prikrySetM_sub_kappa hκ hωκ hU hG
  obtain ⟨α, hiso⟩ := ordCollapseM_spec ((embedG_isOrdinalM ℙ hG).mpr hκ.1.1) hset_sub
  -- Show `α = omegaM M₁`:
  -- (1) `omegaM M₁ ⊆ₘ α`: for every `n ∈ₘ ωₘ`, `{p | n ∈ₘ cardM (fstM p)}` is dense in `ℙ`!
  have hω_sub_α : omegaM (ForcingExt ℙ hG) ⊆ₘ α := by
    intro i hi
    rw [← embedG_omegaM ℙ hG] at hi
    rcases (mem_embedG_iff ℙ hG i (omegaM M)).mp hi with ⟨n, hn, rfl⟩
    -- Density of `D_n := {p ∈ₘ ℙ.P | n ∈ₘ cardM (fstM p)}`:
    have hD_def : Def1 M (fun p => n ∈ₘ cardM (fstM p)) :=
      Def1.comp_fn (DefFn1.comp defFn1_fstM defFn1_cardM) (Def1.const_mem n)
    obtain ⟨D, hD_mem⟩ := sep_exists hD_def ℙ.P
    have hD_dense : IsDenseM ℙ D := by
      refine ⟨fun p hp => ((hD_mem p).mp hp).1, fun p hp => ?_⟩
      obtain ⟨s, A, rfl, hs, hAU, _, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
      -- Add `succOrdM n` elements from `A` to `s` by `omegaM_ind`!
      have hex_big : ∀ m : M, m ∈ₘ omegaM M → ∃ t : M, t ∈ₘ finSubM A ∧ m ⊆ₘ cardM (s ∪ₘ t) := by
        have hPm : Def1 M (fun m => ∃ t : M, t ∈ₘ finSubM A ∧ m ⊆ₘ cardM (s ∪ₘ t)) := by
          have h2 : Def2 M (fun m t => m ⊆ₘ cardM (s ∪ₘ t)) := by
            have h3 : Definable M (fun xs' : Fin 3 → M => cardM (s ∪ₘ xs' 1) = xs' 2 ∧ xs' 0 ⊆ₘ xs' 2) :=
              (Definable.iff_of_equiv (fun xs' => by simp)
                (Definable.reindex (g := ![1, 2]) (DefFn1.comp (DefFn2.fix_left defFn2_unionM s) defFn1_cardM))).and
              (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) def2_subM))
            exact (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]
          exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (finSubM A))).and h2)
        refine omegaM_ind hPm ⟨emptyM M, mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩,
          fun _ h => (notMem_emptyM _ h).elim⟩ fun m hm ⟨t, ht, hm_le⟩ => ?_
        have hst_sub_κ : (s ∪ₘ t) ⊆ₘ κ := fun z hz => (mem_unionM.mp hz).elim
          (fun h => sepM_sub _ z ((mem_finSubM.mp hs).1 z h))
          (fun h => hU.1.1 A hAU z ((mem_finSubM.mp ht).1 z h))
        have hst_fin : IsFiniteM (s ∪ₘ t) := isFiniteM_union (mem_finSubM.mp hs).2 (mem_finSubM.mp ht).2
        have hsb_lt : strictBoundM (s ∪ₘ t) ∈ₘ κ := strictBoundM_mem_regular hκ_inacc.1 (mem_finSubM.mpr ⟨hst_sub_κ, hst_fin⟩)
        obtain ⟨β, hβ⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 hAU (tail_mem_U hκ hU.1 hsb_lt))
        obtain ⟨hβA, hβt⟩ := mem_interM.mp hβ
        have hβ_not : ¬ (β ∈ₘ (s ∪ₘ t)) := fun hmem => (mem_sdiffM.mp hβt).2 (mem_strictBoundM_of_mem hmem)
        refine ⟨insertM β t, mem_finSubM.mpr
            ⟨fun z hz => (mem_insertM.mp hz).elim (· ▸ hβA) ((mem_finSubM.mp ht).1 z),
             isFiniteM_insert (mem_finSubM.mp ht).2⟩, ?_⟩
        have hu : (s ∪ₘ insertM β t) = insertM β (s ∪ₘ t) := extM fun z => by simp only [mem_unionM, mem_insertM]; tauto
        rw [hu]
        have hc_om : cardM (s ∪ₘ t) ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hst_fin
        have hc_ins : cardM (insertM β (s ∪ₘ t)) = succOrdM (cardM (s ∪ₘ t)) := by
          obtain ⟨f, hfbij⟩ := cardM_cardEq (s ∪ₘ t)
          let k := cardM (s ∪ₘ t)
          let g := insertM (opairM k β) f
          have hgbij : IsBijM g (succOrdM k) (insertM β (s ∪ₘ t)) := by
            have hk_not : ¬ (k ∈ₘ k) := mem_irreflM k
            have hfn : IsFuncM g (succOrdM k) (insertM β (s ∪ₘ t)) := by
              refine ⟨fun z hz => ?_, fun i hi => ?_⟩
              · rcases mem_insertM.mp hz with rfl | hzf
                · exact mem_prodM.mpr ⟨k, mem_succOrdM.mpr (Or.inl rfl), β, mem_insertM.mpr (Or.inl rfl), rfl⟩
                · rcases mem_prodM.mp (hfbij.1.1.1 z hzf) with ⟨i, hi, y, hy, rfl⟩
                  exact mem_prodM.mpr ⟨i, mem_succOrdM.mpr (Or.inr hi), y, mem_insertM.mpr (Or.inr hy), rfl⟩
              · rcases mem_succOrdM.mp hi with rfl | hik
                · refine ⟨β, mem_insertM.mpr (Or.inl rfl), mem_insertM.mpr (Or.inl rfl), fun y' hy' => ?_⟩
                  rcases mem_insertM.mp hy' with heq | hf'
                  · exact (opairM_inj heq).2
                  · rcases mem_prodM.mp (hfbij.1.1.1 _ hf') with ⟨j, hjk, _, _, heq⟩
                    have hkj : j = k := (opairM_inj heq).1.symm
                    rw [hkj] at hjk
                    exact (hk_not hjk).elim
                · obtain ⟨y, hyt, hmem, huniq⟩ := hfbij.1.1.2 i hik
                  refine ⟨y, mem_insertM.mpr (Or.inr hyt), mem_insertM.mpr (Or.inr hmem), fun y' hy' => ?_⟩
                  rcases mem_insertM.mp hy' with heq | hf'
                  · exact (hk_not ((opairM_inj heq).1 ▸ hik)).elim
                  · exact huniq y' hf'
            refine ⟨⟨hfn, fun i₁ hi₁ i₂ hi₂ heq => ?_⟩, fun y hy => ?_⟩
            · have happ_k : (g ⬝ₘ k) = β := appM_eq_of_mem hfn (mem_insertM.mpr (Or.inl rfl))
              have happ_lt : ∀ i : M, i ∈ₘ k → (g ⬝ₘ i) = (f ⬝ₘ i) := fun i hi =>
                appM_eq_of_mem hfn (mem_insertM.mpr (Or.inr (opairM_appM_mem hfbij.1.1 hi)))
              rcases mem_succOrdM.mp hi₁ with rfl | h1
              · rcases mem_succOrdM.mp hi₂ with rfl | h2
                · rfl
                · rw [happ_k, happ_lt i₂ h2] at heq; exact (hβ_not (heq ▸ appM_mem hfbij.1.1 h2)).elim
              · rcases mem_succOrdM.mp hi₂ with rfl | h2
                · rw [happ_k, happ_lt i₁ h1] at heq; exact (hβ_not (heq.symm ▸ appM_mem hfbij.1.1 h1)).elim
                · rw [happ_lt i₁ h1, happ_lt i₂ h2] at heq; exact hfbij.1.2 i₁ h1 i₂ h2 heq
            · rcases mem_insertM.mp hy with rfl | hyt
              · exact ⟨k, mem_succOrdM.mpr (Or.inl rfl), appM_eq_of_mem hfn (mem_insertM.mpr (Or.inl rfl))⟩
              · obtain ⟨i, hik, hfi⟩ := hfbij.2 y hyt
                exact ⟨i, mem_succOrdM.mpr (Or.inr hik),
                  (appM_eq_of_mem hfn (mem_insertM.mpr (Or.inr (opairM_appM_mem hfbij.1.1 hik)))).trans hfi⟩
          exact (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal (mem_omegaM_succ hc_om))).mp
            (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨g, hgbij⟩))
        rw [hc_ins]
        intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzm
        · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm) (cardM_isCardinal _).1).mp hm_le with h | h
          · exact mem_succOrdM.mpr (Or.inr h)
          · exact mem_succOrdM.mpr (Or.inl h)
        · exact mem_succOrdM.mpr (Or.inr (hm_le z hzm))
      obtain ⟨t, ht, hsn_le⟩ := hex_big (succOrdM n) (mem_omegaM_succ hn)
      obtain ⟨hq, hqle⟩ := stem_ext_mem_and_ple hκ hωκ hU hp ht
      refine ⟨opairM (s ∪ₘ t) (A \ₘ strictBoundM t), (hD_mem _).mpr ⟨hq, ?_⟩, hqle⟩
      rw [fstM_opairM]
      exact hsn_le n (mem_succOrdM.mpr (Or.inl rfl))
    obtain ⟨p, hpG, hpD⟩ := hG.generic D hD_dense
    obtain ⟨s, A, rfl, hs, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P p hpG)
    have hn_lt : n ∈ₘ cardM s := by have h := ((hD_mem _).mp hpD).2; rwa [fstM_opairM] at h
    have hs_sub_pset : embedG ℙ hG s ⊆ₘ prikrySetM hκ hωκ hU hG := fun x hx =>
      (mem_prikrySetM_iff hκ hωκ hU hG x).mpr ⟨s, A, hpG, hx⟩
    have hle_ext : CardLeM (embedG ℙ hG (succOrdM n)) α := by
      have h1 : CardLeM (succOrdM n) s :=
        cardLeM_trans (cardLeM_of_subM (fun z hz => (mem_succOrdM.mp hz).elim (· ▸ hn_lt)
            ((cardM_isCardinal s).1.1 n hn_lt z)))
          (cardLeM_of_cardEqM (cardM_cardEq s))
      obtain ⟨f, hfinj⟩ := h1
      have h2 : CardLeM (embedG ℙ hG (succOrdM n)) (embedG ℙ hG s) := by
        refine ⟨embedG ℙ hG f, (embedG_isFuncM ℙ hG).mpr hfinj.1, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
        rcases (mem_embedG_iff ℙ hG a₁ _).mp ha₁ with ⟨x₁, hx₁, rfl⟩
        rcases (mem_embedG_iff ℙ hG a₂ _).mp ha₂ with ⟨x₂, hx₂, rfl⟩
        rw [embedG_appM ℙ hG hfinj.1 hx₁, embedG_appM ℙ hG hfinj.1 hx₂] at heq
        rw [hfinj.2 x₁ hx₁ x₂ hx₂ ((embedG_inj ℙ hG).mp heq)]
      exact cardLeM_trans (cardLeM_trans h2 (cardLeM_of_subM hs_sub_pset))
        (cardLeM_of_cardEqM (cardEqM_symm ⟨_, hiso.2.1⟩))
    rcases ord_trichotomy ((embedG_isOrdinalM ℙ hG).mpr (isOrdinalM_mem omegaM_isOrdinal hn)) hiso.1 with h | h | h
    · exact h
    · exfalso
      have hle_n : CardLeM (embedG ℙ hG (succOrdM n)) (embedG ℙ hG n) := h ▸ hle_ext
      have hne_fin : IsCardinalM (embedG ℙ hG (succOrdM n)) := by
        rw [embedG_succOrdM ℙ hG]
        exact omegaM_mem_isCardinal (mem_omegaM_succ (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn))
      exact not_cardLeM_of_ord_lt hne_fin
        ((embedG_mem_iff ℙ hG).mpr (mem_succOrdM.mpr (Or.inl rfl))) hle_n
    · exfalso
      have hle_n : CardLeM (embedG ℙ hG (succOrdM n)) (embedG ℙ hG n) :=
        cardLeM_trans hle_ext (cardLeM_of_subM (((embedG_isOrdinalM ℙ hG).mpr (isOrdinalM_mem omegaM_isOrdinal hn)).1 α h))
      have hne_fin : IsCardinalM (embedG ℙ hG (succOrdM n)) := by
        rw [embedG_succOrdM ℙ hG]
        exact omegaM_mem_isCardinal (mem_omegaM_succ (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hn))
      exact not_cardLeM_of_ord_lt hne_fin
        ((embedG_mem_iff ℙ hG).mpr (mem_succOrdM.mpr (Or.inl rfl))) hle_n
  have hα_eq : α = omegaM (ForcingExt ℙ hG) := by
    rcases ord_trichotomy hiso.1 omegaM_isOrdinal with h | h | h
    · exact (mem_irreflM _ (hω_sub_α α h)).elim
    · exact h
    · exfalso
      let x := prikrySeqM hκ hωκ hU hG ⬝ₘ omegaM (ForcingExt ℙ hG)
      have hx_in : x ∈ₘ prikrySetM hκ hωκ hU hG := appM_mem hiso.2.1.1.1 h
      rcases (mem_prikrySetM_iff hκ hωκ hU hG x).mp hx_in with ⟨s, A, hpG, hxs⟩
      obtain ⟨s', A', heq, hs, _, _, hall_sA⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P _ hpG)
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      have hω_le_s : CardLeM (omegaM (ForcingExt ℙ hG)) (embedG ℙ hG s) := by
        let f := restrictM (prikrySeqM hκ hωκ hU hG) (omegaM (ForcingExt ℙ hG))
        have hres0 := isFuncM_restrict hiso.2.1.1.1 hω_sub_α
        have hval_s : ∀ i : ForcingExt ℙ hG, i ∈ₘ omegaM (ForcingExt ℙ hG) →
            (prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∈ₘ embedG ℙ hG s := fun i hi => by
          have hiα : i ∈ₘ α := hω_sub_α i hi
          have hy_in : (prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∈ₘ prikrySetM hκ hωκ hU hG := appM_mem hiso.2.1.1.1 hiα
          have hy_lt_x : (prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∈ₘ x := (hiso.2.2 i (omegaM (ForcingExt ℙ hG)) hiα h).mp hi
          rcases mem_prikrySetM_of_cond_mem_G hκ hωκ hU hG hpG hy_in with hys | hyA
          · exact hys
          · exfalso
            rcases (mem_embedG_iff ℙ hG x s).mp hxs with ⟨x₀, hx₀s, hx₀eq⟩
            rcases (mem_embedG_iff ℙ hG _ A).mp hyA with ⟨y₀, hy₀A, hy₀eq⟩
            have hx_lt_y : x ∈ₘ (prikrySeqM hκ hωκ hU hG ⬝ₘ i) := by
              rw [hx₀eq, hy₀eq]; exact (embedG_mem_iff ℙ hG).mpr (hall_sA x₀ y₀ hx₀s hy₀A)
            exact mem_asymmM hy_lt_x hx_lt_y
        have hfn : IsFuncM f (omegaM (ForcingExt ℙ hG)) (embedG ℙ hG s) := by
          refine ⟨fun z hz => ?_, fun i hi => ?_⟩
          · rcases mem_restrictM.mp hz with ⟨hzp, i, hi, y, rfl⟩
            have hy_eq : (prikrySeqM hκ hωκ hU hG ⬝ₘ i) = y := appM_eq_of_mem hiso.2.1.1.1 hzp
            exact mem_prodM.mpr ⟨i, hi, y, hy_eq ▸ hval_s i hi, rfl⟩
          · obtain ⟨y, _, hmem, huniq⟩ := hres0.2 i hi
            have hy_eq : (prikrySeqM hκ hωκ hU hG ⬝ₘ i) = y :=
              (appM_restrict hiso.2.1.1.1 hω_sub_α hi).symm.trans (appM_eq_of_mem hres0 hmem)
            exact ⟨y, hy_eq ▸ hval_s i hi, hmem, huniq⟩
        refine ⟨f, hfn, fun i₁ hi₁ i₂ hi₂ heq' => ?_⟩
        dsimp only [f, prikrySeqM] at heq'
        rw [appM_restrict hiso.2.1.1.1 hω_sub_α hi₁, appM_restrict hiso.2.1.1.1 hω_sub_α hi₂] at heq'
        exact hiso.2.1.1.2 i₁ (hω_sub_α i₁ hi₁) i₂ (hω_sub_α i₂ hi₂) heq'
      have hc_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
      obtain ⟨e, hebij⟩ := cardM_cardEq s
      have hle_om : CardLeM (omegaM (ForcingExt ℙ hG)) (embedG ℙ hG (cardM s)) :=
        cardLeM_trans hω_le_s (cardLeM_of_cardEqM (cardEqM_symm ⟨embedG ℙ hG e, (embedG_isBijM ℙ hG).mpr hebij⟩))
      exact not_cardLeM_of_ord_lt omegaM_isCardinal
        (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hc_om) hle_om
  exact hα_eq ▸ hiso

/-- The Prikry sequence is strictly increasing in `embedG (inaccGtM κ)`. -/
theorem prikrySeqM_strictInc {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    IsStrictIncSeqM (omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG))
      (embedG (prikryPoset hκ hωκ hU) hG (inaccGtM κ)) (prikrySeqM hκ hωκ hU hG) := by
  have hiso := prikrySeqM_spec hκ hωκ hU hG
  exact ⟨isFuncM_cod_mono hiso.2.1.1.1 (prikrySetM_sub_inaccGtM hκ hωκ hU hG),
    fun i j hi hj hij => (hiso.2.2 i j hi hj).mp hij⟩

/-- Every point of the Prikry sequence is a strongly inaccessible cardinal `> ω₁` in `M₁`! -/
theorem prikrySeqM_inacc [Countable M] {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    ∀ i : ForcingExt (prikryPoset hκ hωκ hU) hG,
      i ∈ₘ omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG) →
      IsStronglyInaccessibleM (prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∧
        succCardM (omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG)) ∈ₘ (prikrySeqM hκ hωκ hU hG ⬝ₘ i) := by
  let ℙ := prikryPoset hκ hωκ hU
  intro i hi
  have hmem : (prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∈ₘ embedG ℙ hG (inaccGtM κ) :=
    appM_mem (prikrySeqM_strictInc hκ hωκ hU hG).1 hi
  rcases (mem_embedG_iff ℙ hG _ (inaccGtM κ)).mp hmem with ⟨α, hα, heq⟩
  obtain ⟨hακ, hαinacc, hω₁α⟩ := mem_inaccGtM.mp hα
  rw [heq, ← prikry_embedG_omega1 hκ hωκ hU hG]
  exact ⟨prikry_preserves_inacc hκ hωκ hU hG hακ hαinacc, (embedG_mem_iff ℙ hG).mpr hω₁α⟩

/-- The Prikry sequence is cofinal in `embedG κ`: `sUnionM (ranM prikrySeqM) = embedG κ`. -/
theorem prikrySeqM_cofinal {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G) :
    sUnionM (ranM (prikrySeqM hκ hωκ hU hG)) = embedG (prikryPoset hκ hωκ hU) hG κ := by
  let ℙ := prikryPoset hκ hωκ hU
  have hiso := prikrySeqM_spec hκ hωκ hU hG
  apply extM; intro x
  rw [mem_sUnionM]
  constructor
  · rintro ⟨y, hyran, hxy⟩
    rcases mem_ranM.mp hyran with ⟨i, hi⟩
    rcases mem_prodM.mp (hiso.2.1.1.1.1 _ hi) with ⟨_, _, y', hy', heq⟩
    have hyκ : y ∈ₘ embedG ℙ hG κ := prikrySetM_sub_kappa hκ hωκ hU hG y ((opairM_inj heq).2 ▸ hy')
    exact ((embedG_isOrdinalM ℙ hG).mpr hκ.1.1).1 y hyκ x hxy
  · intro hxκ
    rcases (mem_embedG_iff ℙ hG x κ).mp hxκ with ⟨γ, hγκ, rfl⟩
    -- Density of `D_γ := {p ∈ₘ ℙ.P | ∃ α ∈ₘ fstM p, γ ∈ₘ α}`:
    have hD_def : Def1 M (fun p => ∃ α : M, α ∈ₘ fstM p ∧ γ ∈ₘ α) := by
      have h2 : Def2 M (fun p α => α ∈ₘ fstM p ∧ γ ∈ₘ α) := by
        have h3 : Definable M (fun xs' : Fin 3 → M => fstM (xs' 0) = xs' 2 ∧ xs' 1 ∈ₘ xs' 2) :=
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) defFn1_fstM)).and
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![1, 2]) Def2.mem))
        exact ((Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]).and
          (Def2.of_def1_right (Def1.const_mem γ))
      exact Def1.ex_of_def2 h2
    obtain ⟨D, hD_mem⟩ := sep_exists hD_def ℙ.P
    have hD_dense : IsDenseM ℙ D := by
      refine ⟨fun p hp => ((hD_mem p).mp hp).1, fun p hp => ?_⟩
      obtain ⟨s, A, rfl, _, hAU, _, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
      obtain ⟨α, hα⟩ := nonempty_of_mem_U hU.1
        (inter_mem_U hκ hU.1 hAU (tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hγκ)))
      obtain ⟨hαA, hαt⟩ := mem_interM.mp hα
      have hγα : γ ∈ₘ α := by
        have hnot := (mem_sdiffM.mp hαt).2
        rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hγκ) (isOrdinalM_mem hκ.1.1 (hU.1.1 A hAU α hαA)) with h | h | h
        · exact h
        · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
        · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
      have hsing_fin : singM α ∈ₘ finSubM A := mem_finSubM.mpr
        ⟨fun z hz => (mem_singM.mp hz) ▸ hαA, by
          have : singM α = insertM α (emptyM M) := extM fun z => by
            rw [mem_singM, mem_insertM]; exact ⟨Or.inl, fun h => h.elim id (fun h0 => (notMem_emptyM _ h0).elim)⟩
          rw [this]; exact isFiniteM_insert isFiniteM_empty⟩
      obtain ⟨hq, hqle⟩ := stem_ext_mem_and_ple hκ hωκ hU hp hsing_fin
      refine ⟨opairM (s ∪ₘ singM α) (A \ₘ strictBoundM (singM α)), (hD_mem _).mpr ⟨hq, α, ?_, hγα⟩, hqle⟩
      rw [fstM_opairM]; exact mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))
    obtain ⟨p, hpG, hpD⟩ := hG.generic D hD_dense
    obtain ⟨s, A, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P p hpG)
    obtain ⟨α, hαs, hγα⟩ := ((hD_mem _).mp hpD).2
    rw [fstM_opairM] at hαs
    have hα_pset : embedG ℙ hG α ∈ₘ prikrySetM hκ hωκ hU hG :=
      (mem_prikrySetM_iff hκ hωκ hU hG _).mpr ⟨s, A, hpG, (embedG_mem_iff ℙ hG).mpr hαs⟩
    obtain ⟨i, hi, heq⟩ := hiso.2.1.2 (embedG ℙ hG α) hα_pset
    exact ⟨embedG ℙ hG α, mem_ranM.mpr ⟨i, heq ▸ opairM_appM_mem hiso.2.1.1.1 hi⟩,
      (embedG_mem_iff ℙ hG).mpr hγα⟩

/-- For any `(s, A) ∈ G`, letting `d := cardM s`, the first `d` entries of `prikrySeqM` are `s`
(via `ordCollapseM s`) and every entry at index `i ≥ embedG d` belongs to `embedG A`! -/
theorem prikrySeqM_of_cond_mem_G {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G)
    {s A : M} (hpG : opairM s A ∈ G) :
    (∀ j : M, j ∈ₘ cardM s →
      (prikrySeqM hκ hωκ hU hG ⬝ₘ embedG (prikryPoset hκ hωκ hU) hG j) =
        embedG (prikryPoset hκ hωκ hU) hG (ordCollapseM s ⬝ₘ j)) ∧
    (∀ i : ForcingExt (prikryPoset hκ hωκ hU) hG,
      i ∈ₘ omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG) →
      ¬ (i ∈ₘ embedG (prikryPoset hκ hωκ hU) hG (cardM s)) →
      (prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∈ₘ embedG (prikryPoset hκ hωκ hU) hG A) := by
  let ℙ := prikryPoset hκ hωκ hU
  have hiso := prikrySeqM_spec hκ hωκ hU hG
  obtain ⟨s', A', heq, hs, _, _, hall_sA⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P _ hpG)
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  have hs_sub_κ : s ⊆ₘ κ := subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have hs_iso : IsOrdIsoM (ordCollapseM s) (cardM s) s :=
    ordCollapseM_fin_dom hκ.1.1 hs_sub_κ (mem_finSubM.mp hs).2
  have hd_om : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2
  -- First show `prikrySeqM ↾ embedG (cardM s) = embedG (ordCollapseM s)` by `omegaM_ind` on `j ∈ₘ cardM s`!
  -- Actually even cleaner: `embedG (ordCollapseM s)` is an order isomorphism `embedG (cardM s) → embedG s`,
  -- AND `embedG s` is an initial segment of `prikrySetM`!
  have hinit : ∀ x y : ForcingExt ℙ hG, x ∈ₘ prikrySetM hκ hωκ hU hG → y ∈ₘ embedG ℙ hG s → x ∈ₘ y →
      x ∈ₘ embedG ℙ hG s := by
    intro x y hx hy hxy
    rcases mem_prikrySetM_of_cond_mem_G hκ hωκ hU hG hpG hx with hxs | hxA
    · exact hxs
    · exfalso
      rcases (mem_embedG_iff ℙ hG x A).mp hxA with ⟨x₀, hx₀A, rfl⟩
      rcases (mem_embedG_iff ℙ hG y s).mp hy with ⟨y₀, hy₀s, rfl⟩
      have hyx : embedG ℙ hG y₀ ∈ₘ embedG ℙ hG x₀ := (embedG_mem_iff ℙ hG).mpr (hall_sA y₀ x₀ hy₀s hx₀A)
      exact mem_asymmM hxy hyx
  have hfirst : ∀ j : M, j ∈ₘ cardM s →
      (prikrySeqM hκ hωκ hU hG ⬝ₘ embedG ℙ hG j) = embedG ℙ hG (ordCollapseM s ⬝ₘ j) := by
    have hinv_init : ∀ i : ForcingExt ℙ hG, i ∈ₘ omegaM (ForcingExt ℙ hG) →
        ((prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∈ₘ embedG ℙ hG s ↔ i ∈ₘ embedG ℙ hG (cardM s)) := by
      -- Since `embedG s` is an initial segment of `prikrySetM`, its preimage under `prikrySeqM` is an initial segment `δ ⊆ₘ ωₘ`
      -- equinumerous with `embedG s ≃ embedG (cardM s)`, hence `δ = embedG (cardM s)`!
      let δ := sepM (omegaM (ForcingExt ℙ hG))
        (Def1.comp_fn (DefFn2.fix_left defFn2_appM (prikrySeqM hκ hωκ hU hG)) (Def1.mem_const (embedG ℙ hG s)))
      have hδ_ord : IsOrdinalM δ := by
        refine ⟨fun a ha b hba => ?_, fun a ha => omegaM_isOrdinal.2.1 a ((mem_sepM _).mp ha).1,
          fun a ha b hb c hc => omegaM_isOrdinal.2.2.1 a ((mem_sepM _).mp ha).1 b ((mem_sepM _).mp hb).1 c ((mem_sepM _).mp hc).1,
          fun a ha b hb => omegaM_isOrdinal.2.2.2 a ((mem_sepM _).mp ha).1 b ((mem_sepM _).mp hb).1⟩
        obtain ⟨haω, haS⟩ := (mem_sepM _).mp ha
        have hbω : b ∈ₘ omegaM (ForcingExt ℙ hG) := omegaM_isOrdinal.1 a haω b hba
        exact (mem_sepM _).mpr ⟨hbω, hinit _ _ (appM_mem hiso.2.1.1.1 hbω) haS ((hiso.2.2 b a hbω haω).mp hba)⟩
      have hδ_sub : δ ⊆ₘ omegaM (ForcingExt ℙ hG) := sepM_sub _
      have hδ_bij : IsBijM (restrictM (prikrySeqM hκ hωκ hU hG) δ) δ (embedG ℙ hG s) := by
        have hres0 := isFuncM_restrict hiso.2.1.1.1 hδ_sub
        have hfn : IsFuncM (restrictM (prikrySeqM hκ hωκ hU hG) δ) δ (embedG ℙ hG s) := by
          refine ⟨fun z hz => ?_, fun a ha => ?_⟩
          · rcases mem_restrictM.mp hz with ⟨hzp, a, ha, y, rfl⟩
            have hy_eq : (prikrySeqM hκ hωκ hU hG ⬝ₘ a) = y := appM_eq_of_mem hiso.2.1.1.1 hzp
            exact mem_prodM.mpr ⟨a, ha, y, hy_eq ▸ ((mem_sepM _).mp ha).2, rfl⟩
          · obtain ⟨y, _, hmem, huniq⟩ := hres0.2 a ha
            have hy_eq : (prikrySeqM hκ hωκ hU hG ⬝ₘ a) = y :=
              (appM_restrict hiso.2.1.1.1 hδ_sub ha).symm.trans (appM_eq_of_mem hres0 hmem)
            exact ⟨y, hy_eq ▸ ((mem_sepM _).mp ha).2, hmem, huniq⟩
        refine ⟨⟨hfn, fun a₁ ha₁ a₂ ha₂ heq' => ?_⟩, fun y hy => ?_⟩
        · rw [appM_restrict hiso.2.1.1.1 hδ_sub ha₁, appM_restrict hiso.2.1.1.1 hδ_sub ha₂] at heq'
          exact hiso.2.1.1.2 a₁ ((mem_sepM _).mp ha₁).1 a₂ ((mem_sepM _).mp ha₂).1 heq'
        · have hy_pset : y ∈ₘ prikrySetM hκ hωκ hU hG := (mem_prikrySetM_iff hκ hωκ hU hG y).mpr ⟨s, A, hpG, hy⟩
          obtain ⟨a, haω, haeq⟩ := hiso.2.1.2 y hy_pset
          have haδ : a ∈ₘ δ := (mem_sepM _).mpr ⟨haω, haeq.symm ▸ hy⟩
          exact ⟨a, haδ, (appM_restrict hiso.2.1.1.1 hδ_sub haδ).trans haeq⟩
      have hδ_eq : δ = embedG ℙ hG (cardM s) := by
        have hδ_lt_ω : δ ∈ₘ omegaM (ForcingExt ℙ hG) := by
          rcases (ord_sub_iff hδ_ord omegaM_isOrdinal).mp (sepM_sub _) with h | h
          · exact h
          · exfalso
            have hle : CardLeM (omegaM (ForcingExt ℙ hG)) (embedG ℙ hG (cardM s)) :=
              cardLeM_trans (cardLeM_of_cardEqM (h ▸ ⟨_, hδ_bij⟩))
                (cardLeM_of_cardEqM (cardEqM_symm ⟨embedG ℙ hG (ordCollapseM s), (embedG_isBijM ℙ hG).mpr hs_iso.2.1⟩))
            exact not_cardLeM_of_ord_lt omegaM_isCardinal
              (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hd_om) hle
        exact (cardEqM_iff_eq (omegaM_mem_isCardinal hδ_lt_ω)
          (omegaM_mem_isCardinal (by rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr hd_om))).mp
          (cardEqM_trans ⟨_, hδ_bij⟩ (cardEqM_symm ⟨embedG ℙ hG (ordCollapseM s), (embedG_isBijM ℙ hG).mpr hs_iso.2.1⟩))
      intro i hi
      rw [← hδ_eq]
      exact ⟨fun h => (mem_sepM _).mpr ⟨hi, h⟩, fun h => ((mem_sepM _).mp h).2⟩
    have hd_sub_ω : embedG ℙ hG (cardM s) ⊆ₘ omegaM (ForcingExt ℙ hG) := by
      rw [← embedG_omegaM ℙ hG]; exact (embedG_subM ℙ hG).mpr (omegaM_isOrdinal.1 _ hd_om)
    have hres_iso : IsOrdIsoM (restrictM (prikrySeqM hκ hωκ hU hG) (embedG ℙ hG (cardM s)))
        (embedG ℙ hG (cardM s)) (embedG ℙ hG s) := by
      have hres0 := isFuncM_restrict hiso.2.1.1.1 hd_sub_ω
      have hfn : IsFuncM (restrictM (prikrySeqM hκ hωκ hU hG) (embedG ℙ hG (cardM s)))
          (embedG ℙ hG (cardM s)) (embedG ℙ hG s) := by
        refine ⟨fun z hz => ?_, fun a ha => ?_⟩
        · rcases mem_restrictM.mp hz with ⟨hzp, a, ha, y, rfl⟩
          have hy_eq : (prikrySeqM hκ hωκ hU hG ⬝ₘ a) = y := appM_eq_of_mem hiso.2.1.1.1 hzp
          exact mem_prodM.mpr ⟨a, ha, y, hy_eq ▸ (hinv_init a (hd_sub_ω a ha)).mpr ha, rfl⟩
        · obtain ⟨y, _, hmem, huniq⟩ := hres0.2 a ha
          have hy_eq : (prikrySeqM hκ hωκ hU hG ⬝ₘ a) = y :=
            (appM_restrict hiso.2.1.1.1 hd_sub_ω ha).symm.trans (appM_eq_of_mem hres0 hmem)
          exact ⟨y, hy_eq ▸ (hinv_init a (hd_sub_ω a ha)).mpr ha, hmem, huniq⟩
      refine ⟨(embedG_isOrdinalM ℙ hG).mpr (cardM_isCardinal s).1,
        ⟨⟨hfn, fun a₁ ha₁ a₂ ha₂ heq' => ?_⟩, fun y hy => ?_⟩, fun a₁ a₂ ha₁ ha₂ => ?_⟩
      · rw [appM_restrict hiso.2.1.1.1 hd_sub_ω ha₁, appM_restrict hiso.2.1.1.1 hd_sub_ω ha₂] at heq'
        exact hiso.2.1.1.2 a₁ (hd_sub_ω a₁ ha₁) a₂ (hd_sub_ω a₂ ha₂) heq'
      · have hy_pset : y ∈ₘ prikrySetM hκ hωκ hU hG := (mem_prikrySetM_iff hκ hωκ hU hG y).mpr ⟨s, A, hpG, hy⟩
        obtain ⟨a, haω, haeq⟩ := hiso.2.1.2 y hy_pset
        have had : a ∈ₘ embedG ℙ hG (cardM s) := (hinv_init a haω).mp (haeq.symm ▸ hy)
        exact ⟨a, had, (appM_restrict hiso.2.1.1.1 hd_sub_ω had).trans haeq⟩
      · rw [appM_restrict hiso.2.1.1.1 hd_sub_ω ha₁, appM_restrict hiso.2.1.1.1 hd_sub_ω ha₂]
        exact hiso.2.2 a₁ a₂ (hd_sub_ω a₁ ha₁) (hd_sub_ω a₂ ha₂)
    have hemb_iso : IsOrdIsoM (embedG ℙ hG (ordCollapseM s)) (embedG ℙ hG (cardM s)) (embedG ℙ hG s) :=
      ⟨(embedG_isOrdinalM ℙ hG).mpr (cardM_isCardinal s).1, (embedG_isBijM ℙ hG).mpr hs_iso.2.1,
       fun a₁ a₂ ha₁ ha₂ => by
         rcases (mem_embedG_iff ℙ hG a₁ _).mp ha₁ with ⟨j₁, hj₁, rfl⟩
         rcases (mem_embedG_iff ℙ hG a₂ _).mp ha₂ with ⟨j₂, hj₂, rfl⟩
         rw [embedG_appM ℙ hG hs_iso.2.1.1.1 hj₁, embedG_appM ℙ hG hs_iso.2.1.1.1 hj₂,
             embedG_mem_iff ℙ hG, embedG_mem_iff ℙ hG]
         exact hs_iso.2.2 j₁ j₂ hj₁ hj₂⟩
    have huniq := (isOrdIsoM_unique (fun x hx => isOrdinalM_mem ((embedG_isOrdinalM ℙ hG).mpr hκ.1.1)
      ((embedG_subM ℙ hG).mpr hs_sub_κ x hx)) hres_iso hemb_iso).2
    intro j hj
    have hje : embedG ℙ hG j ∈ₘ embedG ℙ hG (cardM s) := (embedG_mem_iff ℙ hG).mpr hj
    have h1 := appM_restrict hiso.2.1.1.1 hd_sub_ω hje
    rw [← h1, huniq, embedG_appM ℙ hG hs_iso.2.1.1.1 hj]
  refine ⟨hfirst, fun i hi hi_not => ?_⟩
  rcases mem_prikrySetM_of_cond_mem_G hκ hωκ hU hG hpG (appM_mem hiso.2.1.1.1 hi) with hys | hyA
  · exfalso
    rcases (mem_embedG_iff ℙ hG _ s).mp hys with ⟨y₀, hy₀s, hy₀eq⟩
    obtain ⟨j, hj, rfl⟩ := hs_iso.2.1.2 y₀ hy₀s
    have hje : embedG ℙ hG j ∈ₘ omegaM (ForcingExt ℙ hG) := by
      rw [← embedG_omegaM ℙ hG]; exact (embedG_mem_iff ℙ hG).mpr (omegaM_isOrdinal.1 _ hd_om j hj)
    have heq_app : (prikrySeqM hκ hωκ hU hG ⬝ₘ i) = (prikrySeqM hκ hωκ hU hG ⬝ₘ embedG ℙ hG j) :=
      hy₀eq.trans (hfirst j hj).symm
    have hi_eq : i = embedG ℙ hG j := hiso.2.1.1.2 i hi _ hje heq_app
    exact hi_not (hi_eq ▸ (embedG_mem_iff ℙ hG).mpr hj)
  · exact hyA

/-- Measure-1 tail property: for every `A ∈ₘ U` (in `M`), there exists `d ∈ₘ omegaM M₁`
such that `prikrySeqM ⬝ₘ i ∈ₘ embedG A` for all `i ∈ₘ omegaM M₁` with `¬ (i ∈ₘ d)`. -/
theorem prikrySeqM_tail_mem {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G)
    {A : M} (hAU : A ∈ₘ U) :
    ∃ d : M, d ∈ₘ omegaM M ∧
      ∀ i : ForcingExt (prikryPoset hκ hωκ hU) hG,
        i ∈ₘ omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG) →
        ¬ (i ∈ₘ embedG (prikryPoset hκ hωκ hU) hG d) →
        (prikrySeqM hκ hωκ hU hG ⬝ₘ i) ∈ₘ embedG (prikryPoset hκ hωκ hU) hG A := by
  let ℙ := prikryPoset hκ hωκ hU
  have hD_def : Def1 M (fun p => sndM p ⊆ₘ A) :=
    Def1.comp_fn defFn1_sndM (Def1.of_def2_right A def2_subM)
  obtain ⟨D, hD_mem⟩ := sep_exists hD_def ℙ.P
  have hD_dense : IsDenseM ℙ D := by
    refine ⟨fun p hp => ((hD_mem p).mp hp).1, fun p hp => ?_⟩
    obtain ⟨s, B, rfl, _, hBU, _, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
    obtain ⟨hq, hqle⟩ := pure_ext_mem_and_ple hκ hωκ hU hp (inter_mem_U hκ hU.1 hBU hAU) (fun z hz => (mem_interM.mp hz).1)
    refine ⟨opairM s (B ∩ₘ A), (hD_mem _).mpr ⟨hq, ?_⟩, hqle⟩
    rw [sndM_opairM]; exact fun z hz => (mem_interM.mp hz).2
  obtain ⟨p, hpG, hpD⟩ := hG.generic D hD_dense
  obtain ⟨s, B, rfl, hs, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P p hpG)
  have hBA : B ⊆ₘ A := by have h := ((hD_mem _).mp hpD).2; rwa [sndM_opairM] at h
  refine ⟨cardM s, isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs).2, fun i hi hi_not => ?_⟩
  exact (embedG_subM ℙ hG).mpr hBA _ ((prikrySeqM_of_cond_mem_G hκ hωκ hU hG hpG).2 i hi hi_not)

/-- Finite initial-segment membership in `G`: if `opairM s₀ B₀ ∈ G` and `t ∈ₘ finSubM B₀`
forms the next `cardM t` points of `prikrySeqM` (i.e. `s₀ ∪ₘ t` is a finite initial segment
of `prikrySetM`), then `opairM (s₀ ∪ₘ t) (B₀ \ₘ strictBoundM t) ∈ G`! -/
theorem prikry_stem_init_mem_G {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {G : Set M} (hG : IsGenericFilter (prikryPoset hκ hωκ hU) G)
    {s₀ B₀ t : M} (hp₀G : opairM s₀ B₀ ∈ G) (ht : t ∈ₘ finSubM B₀)
    (ht_in_pset : embedG (prikryPoset hκ hωκ hU) hG t ⊆ₘ prikrySetM hκ hωκ hU hG)
    (hinit : ∀ x y : ForcingExt (prikryPoset hκ hωκ hU) hG,
      x ∈ₘ prikrySetM hκ hωκ hU hG → y ∈ₘ embedG (prikryPoset hκ hωκ hU) hG (s₀ ∪ₘ t) →
      x ∈ₘ y → x ∈ₘ embedG (prikryPoset hκ hωκ hU) hG (s₀ ∪ₘ t)) :
    opairM (s₀ ∪ₘ t) (B₀ \ₘ strictBoundM t) ∈ G := by
  let ℙ := prikryPoset hκ hωκ hU
  have hp₀ : opairM s₀ B₀ ∈ₘ ℙ.P := hG.sub_P _ hp₀G
  obtain ⟨hq_mem, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hp₀ ht
  -- Find a single condition `(s_big, C_big) ∈ G` below `(s₀, B₀)` with `s₀ ∪ₘ t ⊆ₘ s_big`!
  -- By finite induction on `cardM t` (since `t` is finite and each `α ∈ₘ t` lies in some stem in `G`)!
  have hex_big : ∃ s_big C_big : M, opairM s_big C_big ∈ G ∧ ple ℙ (opairM s_big C_big) (opairM s₀ B₀) ∧
      t ⊆ₘ s_big := by
    obtain ⟨ht_sub, ht_fin⟩ := mem_finSubM.mp ht
    -- Every `α ∈ₘ t` is in `prikrySetM`, hence in `fstM p_α` for some `p_α ∈ G`.
    -- Actually prove directly by induction on `n := cardM t ∈ₘ ωₘ`? Even easier: `t` is finite, so
    -- `{p ∈ₘ ℙ.P | t ⊆ₘ fstM p ∨ ¬ (∀ α ∈ₘ t, α ∈ₘ fstM p ∨ α ∈ₘ sndM p)}` — wait, we ALREADY know `ht_in_pset`!
    -- Just show `D := {p ∈ₘ ℙ.P | t ⊆ₘ fstM p ∨ ∃ α ∈ₘ t, ¬ (α ∈ₘ fstM p) ∧ ¬ (α ∈ₘ sndM p)}` is dense below `p₀`!
    have hD_def : Def1 M (fun p => t ⊆ₘ fstM p ∨ ∃ α : M, α ∈ₘ t ∧ ¬ (α ∈ₘ fstM p) ∧ ¬ (α ∈ₘ sndM p)) := by
      have h1 : Def1 M (fun p => t ⊆ₘ fstM p) :=
        Def1.comp_fn defFn1_fstM (Def1.of_def2_left t def2_subM)
      have h2 : Def2 M (fun p α => α ∈ₘ t ∧ ¬ (α ∈ₘ fstM p) ∧ ¬ (α ∈ₘ sndM p)) := by
        have hmf : Def2 M (fun p α => α ∈ₘ fstM p) := by
          have h3 : Definable M (fun xs' : Fin 3 → M => fstM (xs' 0) = xs' 2 ∧ xs' 1 ∈ₘ xs' 2) :=
            (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) defFn1_fstM)).and
            (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![1, 2]) Def2.mem))
          exact (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]
        have hms : Def2 M (fun p α => α ∈ₘ sndM p) := by
          have h3 : Definable M (fun xs' : Fin 3 → M => sndM (xs' 0) = xs' 2 ∧ xs' 1 ∈ₘ xs' 2) :=
            (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) defFn1_sndM)).and
            (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![1, 2]) Def2.mem))
          exact (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]
        exact (Def2.of_def1_right (Def1.mem_const t)).and (hmf.not.and hms.not)
      exact h1.or (Def1.ex_of_def2 h2)
    obtain ⟨D, hD_mem⟩ := sep_exists hD_def ℙ.P
    have hD_dense : IsDenseBelowM ℙ D (opairM s₀ B₀) := by
      refine ⟨fun p hp => ((hD_mem p).mp hp).1, fun q hq _ => ?_⟩
      obtain ⟨s₁, A₁, rfl, _, _, _, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hq
      by_cases hall : ∀ α : M, α ∈ₘ t → α ∈ₘ s₁ ∨ α ∈ₘ A₁
      · let t_new := t \ₘ s₁
        have htn_fin : t_new ∈ₘ finSubM A₁ := mem_finSubM.mpr
          ⟨fun α hα => (hall α (mem_sdiffM.mp hα).1).resolve_left (mem_sdiffM.mp hα).2,
           isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) ht_fin⟩
        obtain ⟨hr, hrle⟩ := stem_ext_mem_and_ple hκ hωκ hU hq htn_fin
        refine ⟨opairM (s₁ ∪ₘ t_new) (A₁ \ₘ strictBoundM t_new), (hD_mem _).mpr ⟨hr, Or.inl ?_⟩, hrle⟩
        rw [fstM_opairM]
        intro α hαt
        by_cases hαs₁ : α ∈ₘ s₁
        · exact mem_unionM.mpr (Or.inl hαs₁)
        · exact mem_unionM.mpr (Or.inr (mem_sdiffM.mpr ⟨hαt, hαs₁⟩))
      · push Not at hall
        obtain ⟨α, hαt, hns₁, hnA₁⟩ := hall
        refine ⟨opairM s₁ A₁, (hD_mem _).mpr ⟨hq, Or.inr ⟨α, hαt, ?_, ?_⟩⟩, ple_refl ℙ hq⟩
        · rw [fstM_opairM]; exact hns₁
        · rw [sndM_opairM]; exact hnA₁
    obtain ⟨r, hrG, hrD, hrle⟩ := IsGenericFilter.meets_denseBelow ℙ hG hp₀G hD_dense
    obtain ⟨s_big, C_big, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG.sub_P r hrG)
    rcases ((hD_mem _).mp hrD).2 with ht_sub_sbig | ⟨α, hαt, hns, hnC⟩
    · rw [fstM_opairM] at ht_sub_sbig
      exact ⟨s_big, C_big, hrG, hrle, ht_sub_sbig⟩
    · exfalso
      rw [fstM_opairM] at hns; rw [sndM_opairM] at hnC
      have hα_pset : embedG ℙ hG α ∈ₘ prikrySetM hκ hωκ hU hG := ht_in_pset _ ((embedG_mem_iff ℙ hG).mpr hαt)
      rcases mem_prikrySetM_of_cond_mem_G hκ hωκ hU hG hrG hα_pset with h | h
      · exact hns ((embedG_mem_iff ℙ hG).mp h)
      · exact hnC ((embedG_mem_iff ℙ hG).mp h)
  obtain ⟨s_big, C_big, hbigG, hbig_le₀, ht_sub_big⟩ := hex_big
  have hbig_mem : opairM s_big C_big ∈ₘ ℙ.P := hG.sub_P _ hbigG
  obtain ⟨_, _, heq_big, _, _, _, hall_big⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hbig_mem
  obtain ⟨rfl, rfl⟩ := opairM_inj heq_big
  have hple₀ := (ple_prikryPoset_iff hκ hωκ hU hbig_mem hp₀).mp hbig_le₀
  dsimp only [prikryLe] at hple₀
  rw [fstM_opairM, fstM_opairM, sndM_opairM, sndM_opairM] at hple₀
  obtain ⟨hs₀_sub_big, hC_sub_B₀, hdiff_sub_B₀⟩ := hple₀
  -- Show `(s_big, C_big) ≤ (s₀ ∪ₘ t, B₀ \ₘ strictBoundM t)`!
  have hs₀t_sub_big : (s₀ ∪ₘ t) ⊆ₘ s_big := fun z hz => (mem_unionM.mp hz).elim (hs₀_sub_big z) (ht_sub_big z)
  have hC_sub_B₀' : C_big ⊆ₘ (B₀ \ₘ strictBoundM t) := fun y hyC => by
    refine mem_sdiffM.mpr ⟨hC_sub_B₀ y hyC, fun hysb => ?_⟩
    rcases mem_sUnionM.mp hysb with ⟨X, hX, hyX⟩
    rcases (mem_imageM defFn1_succOrdM).mp hX with ⟨α, hαt, rfl⟩
    have hα_lt_y : α ∈ₘ y := hall_big α y (ht_sub_big α hαt) hyC
    rcases mem_succOrdM.mp hyX with rfl | hlt
    · exact mem_irreflM _ hα_lt_y
    · exact mem_asymmM hα_lt_y hlt
  have hdiff_sub_B₀' : (s_big \ₘ (s₀ ∪ₘ t)) ⊆ₘ (B₀ \ₘ strictBoundM t) := fun z hz => by
    obtain ⟨hzbig, hznot⟩ := mem_sdiffM.mp hz
    have hzB₀ : z ∈ₘ B₀ := hdiff_sub_B₀ z (mem_sdiffM.mpr ⟨hzbig, fun h => hznot (mem_unionM.mpr (Or.inl h))⟩)
    refine mem_sdiffM.mpr ⟨hzB₀, fun hzsb => ?_⟩
    rcases mem_sUnionM.mp hzsb with ⟨X, hX, hzX⟩
    rcases (mem_imageM defFn1_succOrdM).mp hX with ⟨α, hαt, rfl⟩
    rcases mem_succOrdM.mp hzX with rfl | hlt
    · exact hznot (mem_unionM.mpr (Or.inr hαt))
    · -- `z ∈ₘ α` with `z ∈ₘ prikrySetM` and `α ∈ₘ s₀ ∪ₘ t` ⇒ by `hinit`, `z ∈ₘ s₀ ∪ₘ t`, contradiction!
      have hz_pset : embedG ℙ hG z ∈ₘ prikrySetM hκ hωκ hU hG :=
        (mem_prikrySetM_iff hκ hωκ hU hG _).mpr ⟨s_big, C_big, hbigG, (embedG_mem_iff ℙ hG).mpr hzbig⟩
      have hα_in : embedG ℙ hG α ∈ₘ embedG ℙ hG (s₀ ∪ₘ t) :=
        (embedG_mem_iff ℙ hG).mpr (mem_unionM.mpr (Or.inr hαt))
      have hz_in := hinit _ _ hz_pset hα_in ((embedG_mem_iff ℙ hG).mpr hlt)
      exact hznot ((embedG_mem_iff ℙ hG).mp hz_in)
  have hle_target : ple ℙ (opairM s_big C_big) (opairM (s₀ ∪ₘ t) (B₀ \ₘ strictBoundM t)) :=
    opairM_ple_prikryPoset hκ hωκ hU hbig_mem hq_mem hs₀t_sub_big hC_sub_B₀' hdiff_sub_B₀'
  exact hG.upward hbigG hq_mem hle_target

/-- Uniform decision over all finite stem extensions (Koepke Lemma 3.1 / Theorem 3.2 engine):
given `DefFn1 M` families `Xfn` (`CardLtM (Xfn t) κ`) and `τfn` (`IsPName ℙ (τfn t)`) such that
`(s ∪ₘ t, A \ₘ strictBoundM t) ⊩ τfn t ⊆ checkM (Xfn t)` for all `t ∈ₘ finSubM A`, there exists a
pure extension `B ⊆ₘ A` (`B ∈ₘ U`) and a definable ground-model family `Sfn` (`Sfn t ⊆ₘ Xfn t`)
such that for EVERY `t ∈ₘ finSubM B`,
`(s ∪ₘ t, B \ₘ strictBoundM t) ⊩ τfn t = checkM (Sfn t)`! -/
theorem prikry_pure_ext_decide_all_stems [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {s A : M}
    (hp : opairM s A ∈ₘ (prikryPoset hκ hωκ hU).P)
    {Xfn τfn : M → M} (hX_def : DefFn1 M Xfn) (hτ_def : DefFn1 M τfn)
    (hX_lt : ∀ t : M, t ∈ₘ finSubM A → CardLtM (Xfn t) κ)
    (hτ_name : ∀ t : M, t ∈ₘ finSubM A → IsPName (prikryPoset hκ hωκ hU) (τfn t))
    (hτ_sub : ∀ t : M, t ∈ₘ finSubM A →
      Forces (prikryPoset hκ hωκ hU) (opairM (s ∪ₘ t) (A \ₘ strictBoundM t)) subFormula
        ![τfn t, checkM (prikryPoset hκ hωκ hU) (Xfn t)]) :
    ∃ (B : M) (Sfn : M → M), B ∈ₘ U ∧ B ⊆ₘ A ∧ opairM s B ∈ₘ (prikryPoset hκ hωκ hU).P ∧
      DefFn1 M Sfn ∧
      ∀ t : M, t ∈ₘ finSubM B →
        Sfn t ⊆ₘ Xfn t ∧
        Forces (prikryPoset hκ hωκ hU) (opairM (s ∪ₘ t) (B \ₘ strictBoundM t)) eqFormula
          ![τfn t, checkM (prikryPoset hκ hωκ hU) (Sfn t)] := by
  let ℙ := prikryPoset hκ hωκ hU
  have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  obtain ⟨s', A', heq, _, hAU, hAsub, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hp
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  -- For each `t ∈ₘ finSubM A`, choose `(B_t, S_t) ∈ₘ U ×ₘ powersetM (Xfn t)` witnessing `prikry_decide_bounded_rel`!
  let goodPair : M → M → Prop := fun t p =>
    fstM p ∈ₘ U ∧ fstM p ⊆ₘ (A \ₘ strictBoundM t) ∧ sndM p ⊆ₘ Xfn t ∧
      opairM (s ∪ₘ t) (fstM p) ∈ₘ ℙ.P ∧
      Forces ℙ (opairM (s ∪ₘ t) (fstM p)) eqFormula ![τfn t, checkM ℙ (sndM p)]
  have hgp_def : Def2 M goodPair := by
    have h1 : Def2 M (fun t p => fstM p ∈ₘ U) :=
      Def2.of_def1_right (Def1.comp_fn defFn1_fstM (Def1.mem_const U))
    have h2 : Def2 M (fun t p => fstM p ⊆ₘ (A \ₘ strictBoundM t)) := by
      have h4 : Definable M (fun xs' : Fin 4 → M =>
          (fstM (xs' 1) = xs' 2 ∧ (A \ₘ strictBoundM (xs' 0)) = xs' 3) ∧ xs' 2 ⊆ₘ xs' 3) :=
        ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![1, 2]) defFn1_fstM)).and
          (Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![0, 3]) (DefFn1.comp defFn1_strictBoundM (DefFn2.fix_left defFn2_sdiffM A))))).and
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 3]) def2_subM))
      have h3 := (Definable.ex h4).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      exact (Definable.ex h3).iff_of_equiv fun xs' => by simp [Fin.snoc]
    have h3 : Def2 M (fun t p => sndM p ⊆ₘ Xfn t) := by
      have h4 : Definable M (fun xs' : Fin 4 → M => (sndM (xs' 1) = xs' 2 ∧ Xfn (xs' 0) = xs' 3) ∧ xs' 2 ⊆ₘ xs' 3) :=
        ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![1, 2]) defFn1_sndM)).and
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 3]) hX_def))).and
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 3]) def2_subM))
      have h3' := (Definable.ex h4).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      exact (Definable.ex h3').iff_of_equiv fun xs' => by simp [Fin.snoc]
    have h4 : Def2 M (fun t p => opairM (s ∪ₘ t) (fstM p) ∈ₘ ℙ.P ∧
        Forces ℙ (opairM (s ∪ₘ t) (fstM p)) eqFormula ![τfn t, checkM ℙ (sndM p)]) := by
      have hfor3 := definable_forces ℙ eqFormula
      have h7 : Definable M (fun xs' : Fin 7 → M =>
          (((s ∪ₘ xs' 0) = xs' 2 ∧ fstM (xs' 1) = xs' 3) ∧
            (opairM (xs' 2) (xs' 3) = xs' 4 ∧ (τfn (xs' 0) = xs' 5 ∧ checkM ℙ (sndM (xs' 1)) = xs' 6))) ∧
          (xs' 4 ∈ₘ ℙ.P ∧ Forces ℙ (xs' 4) eqFormula ![xs' 5, xs' 6])) :=
        ((((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) (DefFn2.fix_left defFn2_unionM s))).and
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![1, 3]) defFn1_fstM))).and
          ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 3, 4]) defFn2_opairM)).and
            ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 5]) hτ_def)).and
              (Definable.iff_of_equiv (fun xs' => by simp)
                (Definable.reindex (g := ![1, 6]) (DefFn1.comp defFn1_sndM (defFn1_checkM ℙ))))))).and
          ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const ℙ.P))).and
            (Definable.iff_of_equiv (fun xs' => by
              have hfin : (fun i : Fin 2 => xs' (![4, 5, 6] i.succ)) = ![xs' 5, xs' 6] := by
                ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
              show Forces ℙ (xs' (![4, 5, 6] 0)) eqFormula (fun i => xs' (![4, 5, 6] i.succ)) ↔ _
              rw [hfin]; rfl) (Definable.reindex (g := ![4, 5, 6]) hfor3))))
      have h6 := (Definable.ex h7).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      have h5 := (Definable.ex h6).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      have h4' := (Definable.ex h5).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      have h3' := (Definable.ex h4').iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      exact (Definable.ex h3').iff_of_equiv fun xs' => by simp [Fin.snoc]
    exact h1.and (h2.and (h3.and h4))
  let Wfn : M → M := fun t => sepM (U ×ₘ powersetM (Xfn t)) (Def1.of_def2_left t hgp_def)
  have hW_def : DefFn1 M Wfn := by
    have h3 : Def3 M (fun t W p => p ∈ₘ W ↔ p ∈ₘ (U ×ₘ powersetM (Xfn t)) ∧ goodPair t p) := by
      have hmp : Def3 M (fun t _ p => p ∈ₘ (U ×ₘ powersetM (Xfn t))) := by
        have h4 : Definable M (fun xs' : Fin 4 → M => (U ×ₘ powersetM (Xfn (xs' 0))) = xs' 3 ∧ xs' 2 ∈ₘ xs' 3) :=
          (Definable.iff_of_equiv (fun xs' => by simp)
            (Definable.reindex (g := ![0, 3]) (DefFn1.comp (DefFn1.comp hX_def defFn1_powersetM) (DefFn2.fix_left defFn2_prodM U)))).and
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem))
        exact (Definable.ex h4).iff_of_equiv fun xs' => by simp [Fin.snoc]; rfl
      exact (Def3.of_def2_12 Def2.mem.swap).iff
        (hmp.and (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![0, 2]) hgp_def)))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun t W =>
      ⟨fun h => extM fun p => (mem_sepM _).trans (h p).symm, fun h p => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def (finSubM A)
  have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ p : M, p ∈ₘ W := fun W hW => by
    rcases (hWfam_mem W).mp hW with ⟨t, ht, rfl⟩
    obtain ⟨hqt_mem, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hp ht
    obtain ⟨Bt, St, hBtU, hBt_sub, hSt_sub, hpBt, hforEq⟩ :=
      prikry_decide_bounded_rel hκ hωκ hU (hX_lt t ht) (hτ_name t ht) hqt_mem (hτ_sub t ht)
    refine ⟨opairM Bt St, (mem_sepM _).mpr ⟨mem_prodM.mpr ⟨Bt, hBtU, St, mem_powersetM.mpr hSt_sub, rfl⟩, ?_⟩⟩
    dsimp only [goodPair]; rw [fstM_opairM, sndM_opairM]
    exact ⟨hBtU, hBt_sub, hSt_sub, hpBt, hforEq⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
  let Bfn : M → M := fun t => open Classical in if t ∈ₘ finSubM A then fstM (ch ⬝ₘ Wfn t) else A
  let Sfn : M → M := fun t => open Classical in if t ∈ₘ finSubM A then sndM (ch ⬝ₘ Wfn t) else emptyM M
  have hBfn_def : DefFn1 M Bfn := by
    have hf : DefFn1 M (fun t => fstM (ch ⬝ₘ Wfn t)) :=
      DefFn1.comp (DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)) defFn1_fstM
    refine (((Def2.of_def1_left (Def1.mem_const (finSubM A))).and hf).or
      ((Def2.of_def1_left (Def1.mem_const (finSubM A)).not).and (Def2.of_def1_right (Def1.eq_const A)))).iff_of_equiv fun t v => ?_
    dsimp only [Bfn]; split_ifs with h
    · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp', _⟩ => (h hp').elim) (fun ⟨_, e⟩ => e.symm), fun e => Or.inr ⟨h, e.symm⟩⟩
  have hSfn_def : DefFn1 M Sfn := by
    have hf : DefFn1 M (fun t => sndM (ch ⬝ₘ Wfn t)) :=
      DefFn1.comp (DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)) defFn1_sndM
    refine (((Def2.of_def1_left (Def1.mem_const (finSubM A))).and hf).or
      ((Def2.of_def1_left (Def1.mem_const (finSubM A)).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun t v => ?_
    dsimp only [Sfn]; split_ifs with h
    · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp', _⟩ => (h hp').elim) (fun ⟨_, e⟩ => e.symm), fun e => Or.inr ⟨h, e.symm⟩⟩
  have hch_good : ∀ t : M, t ∈ₘ finSubM A → goodPair t (ch ⬝ₘ Wfn t) := fun t ht =>
    ((mem_sepM _).mp (hch_mem (Wfn t) ((hWfam_mem _).mpr ⟨t, ht, rfl⟩))).2
  -- Diagonal intersection over `α ↦ ⋂_{t ∈ₘ finSubM α} Bfn t`!
  let Cfn : M → M := fun α => sInterM κ (imageM (finSubM α) hBfn_def)
  have hCfn_def : DefFn1 M Cfn := by
    have hfin_def : DefFn1 M (finSubM (M := M)) := by
      have h3 : Def3 M (fun α F t => t ∈ₘ F ↔ t ⊆ₘ α ∧ IsFiniteM t) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 0]) def2_subM)).and
            (Def3.of_def1_2 def1_isFiniteM))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun α F =>
        ⟨fun h => extM fun t => mem_finSubM.trans (h t).symm, fun h t => by rw [← h]; exact mem_finSubM⟩
    have himg_def : DefFn1 M (fun F => imageM F hBfn_def) := by
      have h3 : Def3 M (fun F S B => B ∈ₘ S ↔ ∃ t : M, t ∈ₘ F ∧ Bfn t = B) := by
        have h4 : Definable M (fun xs' : Fin 4 → M => xs' 3 ∈ₘ xs' 0 ∧ Bfn (xs' 3) = xs' 2) :=
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
          (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![3, 2]) hBfn_def))
        exact (Def3.of_def2_12 Def2.mem.swap).iff
          ((Definable.ex h4).iff_of_equiv fun xs' => by simp only [Fin.snoc]; rfl)
      exact (Def2.all_of_def3 h3).iff_of_equiv fun F S =>
        ⟨fun h => extM fun B => (mem_imageM hBfn_def).trans (h B).symm,
         fun h B => by rw [← h]; exact mem_imageM hBfn_def⟩
    have hsint_def : DefFn1 M (fun S => sInterM κ S) := by
      have h4 : Definable M (fun xs' : Fin 4 → M => xs' 3 ∈ₘ xs' 0 → xs' 2 ∈ₘ xs' 3) :=
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
        (Definable.iff_of_equiv (fun xs' => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem))
      have h3 : Def3 M (fun S I x => x ∈ₘ I ↔ x ∈ₘ κ ∧ ∀ B : M, B ∈ₘ S → x ∈ₘ B) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const κ)).and
            ((Definable.all h4).iff_of_equiv fun xs' => by simp only [Fin.snoc]; rfl))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun S I =>
        ⟨fun h => extM fun x => mem_sInterM.trans (h x).symm, fun h x => by rw [← h]; exact mem_sInterM⟩
    exact DefFn1.comp (DefFn1.comp hfin_def himg_def) hsint_def
  have hCfn_U : ∀ α : M, α ∈ₘ κ → Cfn α ∈ₘ U := fun α hακ => by
    have hSU : imageM (finSubM α) hBfn_def ⊆ₘ U := fun X hX => by
      rcases (mem_imageM hBfn_def).mp hX with ⟨t, _, rfl⟩
      dsimp only [Bfn]; split_ifs with h
      · exact (hch_good t h).1
      · exact hAU
    have hfin_lt : CardLtM (finSubM α) κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_of_subM fun t ht => mem_powersetM.mpr (mem_finSubM.mp ht).1)
        (hκ_inacc.2.2 α hακ)
    have hSlt : CardLtM (imageM (finSubM α) hBfn_def) κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_imageM hBfn_def fun _ => mem_imageM hBfn_def) hfin_lt
    exact sInter_mem_U hU.1 hSU hSlt
  let CM := mkFuncM κ hCfn_def
  have hCM_fn : IsFuncM CM κ U := isFuncM_mkFuncM hCfn_def hCfn_U
  let B := A ∩ₘ diagInterM κ CM
  have hBU : B ∈ₘ U := inter_mem_U hκ hU.1 hAU (diagInter_mem_normal hκ hU hCM_fn)
  have hBA : B ⊆ₘ A := fun z hz => (mem_interM.mp hz).1
  obtain ⟨hpB, _⟩ := pure_ext_mem_and_ple hκ hωκ hU hp hBU hBA
  refine ⟨B, Sfn, hBU, hBA, hpB, hSfn_def, fun t ht => ?_⟩
  have htA : t ∈ₘ finSubM A := mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp ht).1 hBA, (mem_finSubM.mp ht).2⟩
  have hgood := hch_good t htA
  have hSt_eq : Sfn t = sndM (ch ⬝ₘ Wfn t) := by dsimp only [Sfn]; split_ifs; rfl
  have hBt_eq : Bfn t = fstM (ch ⬝ₘ Wfn t) := by dsimp only [Bfn]; split_ifs; rfl
  rw [hSt_eq]
  refine ⟨hgood.2.2.1, ?_⟩
  obtain ⟨hqB_mem, _⟩ := stem_ext_mem_and_ple hκ hωκ hU hpB ht
  -- Show `(B \ₘ strictBoundM t) ⊆ₘ fstM (ch ⬝ₘ Wfn t)`!
  have hsub_Bt : (B \ₘ strictBoundM t) ⊆ₘ fstM (ch ⬝ₘ Wfn t) := by
    intro γ hγ
    obtain ⟨hγB, hγnot⟩ := mem_sdiffM.mp hγ
    have hγA : γ ∈ₘ A := (mem_interM.mp hγB).1
    have hγD : γ ∈ₘ diagInterM κ CM := (mem_interM.mp hγB).2
    have hγκ : γ ∈ₘ κ := (mem_diagInterM.mp hγD).1
    have ht_sub_κ : t ⊆ₘ κ := subM_trans (mem_finSubM.mp htA).1 (hU.1.1 A hAU)
    have hsb_ord : IsOrdinalM (strictBoundM t) := strictBoundM_isOrdinal hκ.1.1 ht_sub_κ
    have hγ_inacc : IsStronglyInaccessibleM γ := (mem_inaccGtM.mp (hAsub γ hγA)).2.1
    have ht_sub_γ : t ⊆ₘ γ := fun x hx =>
      lt_of_mem_sdiff_strictBoundM hκ.1.1 ht_sub_κ hx (mem_sdiffM.mpr ⟨hγκ, hγnot⟩)
    have hsb_lt_γ : strictBoundM t ∈ₘ γ :=
      strictBoundM_mem_regular hγ_inacc.1 (mem_finSubM.mpr ⟨ht_sub_γ, (mem_finSubM.mp ht).2⟩)
    have hγ_in_C : γ ∈ₘ Cfn (strictBoundM t) := by
      have h := (mem_diagInterM.mp hγD).2 (strictBoundM t) hsb_lt_γ
      rwa [appM_mkFuncM hCfn_def hCfn_U (hκ.1.1.1 γ hγκ _ hsb_lt_γ)] at h
    have ht_in_fin : t ∈ₘ finSubM (strictBoundM t) := mem_finSubM.mpr
      ⟨fun x hx => mem_strictBoundM_of_mem hx, (mem_finSubM.mp ht).2⟩
    have hγ_Bfn : γ ∈ₘ Bfn t :=
      (mem_sInterM.mp hγ_in_C).2 (Bfn t) ((mem_imageM hBfn_def).mpr ⟨t, ht_in_fin, rfl⟩)
    rwa [hBt_eq] at hγ_Bfn
  have hple_Bt : ple ℙ (opairM (s ∪ₘ t) (B \ₘ strictBoundM t)) (opairM (s ∪ₘ t) (fstM (ch ⬝ₘ Wfn t))) :=
    opairM_ple_prikryPoset hκ hωκ hU hqB_mem hgood.2.2.2.1 (subM_refl _) hsub_Bt
      fun z hz => ((mem_sdiffM.mp hz).2 (mem_sdiffM.mp hz).1).elim
  exact forces_le ℙ hple_Bt hgood.2.2.2.2

end Prikry
end Erdos623
