/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Forcing.Cardinals

/-!
# Normal Ultrafilters, Strong Inaccessibility, and Rowbottom Homogeneity Inside `M ⊨ ZFC`

For an arbitrary model `M ⊨ ZFC` containing a measurable cardinal `κ` (`IsMeasurableM κ`),
this module formalizes (clean-room, with zero ultrapowers needed):

1. Basic `κ`-complete ultrafilter lemmas (`inter_mem_U`, `sInter_mem_U`, `partition_mem_U`,
   `tail_mem_U`) and `measurable_isStronglyInaccessible`.
2. **Normal ultrafilters** `IsNormalUltrafilterM κ U` and **`exists_normal_ultrafilter`**
   via the least unbounded mod-`U₀` function.
3. **Diagonal intersection** `diagInterM κ A`, `diagInter_mem_normal`, `lim_mem_normal`, and
   **`inacc_mem_normal`** (`{α ∈ₘ κ | IsStronglyInaccessibleM α} ∈ₘ U` via club + Fodor).
4. **Rowbottom's Theorem** on `U`:
   - `rowbottom_fin_hom` (for `< κ`-valued colorings on strictly increasing `n`-tuples)
   - `rowbottom_all_fin_hom` (simultaneously for all finite sizes `n ∈ₘ ωₘ` on `finSubM H`)
   - `rowbottom_regressive_tail` (regressive functions `c(t) < t(r)` depend only on `t ↾ r`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474
namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Utility: Definable Function from Functional `Def2` -/

omit hM in
lemma defFn1_of_unique {R : M → M → Prop} (hR : Def2 M R) (hex : ∀ x : M, ∃! y : M, R x y) :
    ∃ f : M → M, DefFn1 M f ∧ ∀ x : M, R x (f x) :=
  ⟨fun x => Classical.choose (hex x).exists,
   hR.iff_of_equiv fun x _y =>
     ⟨fun h => (hex x).unique (Classical.choose_spec (hex x).exists) h,
      fun h => h ▸ Classical.choose_spec (hex x).exists⟩,
   fun x => Classical.choose_spec (hex x).exists⟩

omit hM in
lemma def1_of_def3_01 (a b : M) {R : M → M → M → Prop} (hR : Def3 M R) :
    Def1 M (fun c => R a b c) := by
  have h3 : Definable M (fun xs : Fin 3 → M => (xs 1 = a ∧ xs 2 = b) ∧ R (xs 1) (xs 2) (xs 0)) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const a))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const b)))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 0]) hR))
  have h2 : Definable M (fun xs : Fin 2 → M => ∃ y : M, (xs 1 = a ∧ y = b) ∧ R (xs 1) y (xs 0)) :=
    (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]
  exact (Definable.ex h2).iff_of_equiv fun xs => by
    simp [Fin.snoc]

omit hM in
lemma def2_of_def3_2 (c : M) {R : M → M → M → Prop} (hR : Def3 M R) :
    Def2 M (fun a b => R a b c) := by
  have h3 : Definable M (fun xs : Fin 3 → M => xs 2 = c ∧ R (xs 0) (xs 1) (xs 2)) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const c))).and
    hR
  exact (Definable.ex h3).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨z, hz, h⟩ => hz ▸ h, fun h => ⟨c, rfl, h⟩⟩

omit hM in
lemma defFn1_comp_pair {f g : M → M} {h : M → M → M}
    (hf : DefFn1 M f) (hg : DefFn1 M g) (hh : DefFn2 M h) :
    DefFn1 M (fun x => h (f x) (g x)) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      (f (xs 0) = xs 2 ∧ g (xs 0) = xs 3) ∧ h (xs 2) (xs 3) = xs 1) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hf)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) hg))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 1]) hh))
  exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hc⟩ => ha ▸ hb ▸ hc, fun hc => ⟨f (xs 0), g (xs 0), ⟨rfl, rfl⟩, hc⟩⟩

lemma isFuncM_cod_mono {f X Y Z : M} (hf : IsFuncM f X Y) (hYZ : Y ⊆ₘ Z) :
    IsFuncM f X Z := by
  refine ⟨fun z hz => ?_, fun a ha => ?_⟩
  · rcases mem_prodM.mp (hf.1 z hz) with ⟨a, ha, b, hb, rfl⟩
    exact mem_prodM.mpr ⟨a, ha, b, hYZ b hb, rfl⟩
  · obtain ⟨b, hb, hmem, huniq⟩ := hf.2 a ha
    exact ⟨b, hYZ b hb, hmem, huniq⟩

lemma isFuncM_to_ranM {f X Y : M} (hf : IsFuncM f X Y) : IsFuncM f X (ranM f) := by
  refine ⟨fun z hz => ?_, fun a ha => ?_⟩
  · rcases mem_prodM.mp (hf.1 z hz) with ⟨a, ha, b, _, rfl⟩
    exact mem_prodM.mpr ⟨a, ha, b, mem_ranM.mpr ⟨a, hz⟩, rfl⟩
  · obtain ⟨b, _, hmem, huniq⟩ := hf.2 a ha
    exact ⟨b, mem_ranM.mpr ⟨a, hmem⟩, hmem, huniq⟩

lemma omegaM_eq_zero_or_succ {n : M} (hn : n ∈ₘ omegaM M) :
    n = emptyM M ∨ ∃ k : M, k ∈ₘ omegaM M ∧ n = succOrdM k := by
  have hP : Def1 M (fun x => x = emptyM M ∨ ∃ k : M, k ∈ₘ omegaM M ∧ x = succOrdM k) :=
    (Def1.eq_const (emptyM M)).or
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
  exact omegaM_ind hP (Or.inl rfl) (fun k hk _ => Or.inr ⟨k, hk, rfl⟩) n hn

/-- Cantor's theorem inside `M`: `CardLtM X (powersetM X)`. -/
lemma cardLtM_powerset (X : M) : CardLtM X (powersetM X) := by
  refine ⟨⟨mkFuncM X defFn1_singM, isFuncM_mkFuncM defFn1_singM fun x hx =>
      mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hx,
      fun x₁ hx₁ x₂ hx₂ heq => ?_⟩, fun ⟨f, hfbij⟩ => ?_⟩
  · rw [appM_mkFuncM defFn1_singM (fun x hx => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hx) hx₁,
        appM_mkFuncM defFn1_singM (fun x hx => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hx) hx₂] at heq
    exact mem_singM.mp (heq ▸ mem_singM.mpr rfl)
  · have hdiag_def : Def1 M (fun x => ¬ (x ∈ₘ (f ⬝ₘ x))) := by
      have h2 : Def2 M (fun x v => (f ⬝ₘ x) = v ∧ x ∈ₘ v) :=
        (DefFn2.fix_left defFn2_appM f).and Def2.mem
      exact ((Def1.ex_of_def2 h2).iff_of_equiv fun x =>
        ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨f ⬝ₘ x, rfl, h⟩⟩).not
    obtain ⟨D, hD⟩ := sep_exists hdiag_def X
    have hD_pow : D ∈ₘ powersetM X := mem_powersetM.mpr fun x hx => ((hD x).mp hx).1
    obtain ⟨x₀, hx₀X, hfx₀⟩ := hfbij.2 D hD_pow
    by_cases hx₀D : x₀ ∈ₘ D
    · exact ((hD x₀).mp hx₀D).2 (hfx₀.symm ▸ hx₀D)
    · exact hx₀D ((hD x₀).mpr ⟨hx₀X, hfx₀.symm ▸ hx₀D⟩)

lemma cardLeM_imageM {f : M → M} (hf : DefFn1 M f) {X S : M}
    (hS : ∀ y : M, y ∈ₘ S ↔ ∃ x : M, x ∈ₘ X ∧ f x = y) :
    CardLeM S X :=
  cardLeM_of_surj (isFuncM_mkFuncM hf fun x hx => (hS _).mpr ⟨x, hx, rfl⟩) fun y hy => by
    rcases (hS y).mp hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, appM_mkFuncM hf (fun x' hx' => (hS _).mpr ⟨x', hx', rfl⟩) hx⟩

/-! ### 1. Strong Inaccessibility & `κ`-Complete Ultrafilter Helpers -/

/-- `IsStronglyInaccessibleM κ`: `κ` is an uncountable regular strong-limit cardinal. -/
def IsStronglyInaccessibleM (κ : M) : Prop :=
  IsRegularCardM κ ∧ omegaM M ∈ₘ κ ∧ ∀ μ : M, μ ∈ₘ κ → CardLtM (powersetM μ) κ

/-- Every infinite cardinal is a limit ordinal. -/
lemma isLimitOrdM_of_infCardinal {κ : M} (hκ : IsInfCardinalM κ) : IsLimitOrdM κ := by
  refine ⟨hκ.1.1, ⟨emptyM M, hκ.2 _ mem_omegaM_zero⟩, fun β hβ => ?_⟩
  by_cases hβω : β ∈ₘ omegaM M
  · exact ⟨succOrdM β, hκ.2 _ (mem_omegaM_succ hβω), mem_succOrdM.mpr (Or.inl rfl)⟩
  · have hβord : IsOrdinalM β := isOrdinalM_mem hκ.1.1 hβ
    have hωβ : omegaM M ⊆ₘ β := by
      rcases ord_trichotomy omegaM_isOrdinal hβord with h | h | h
      · exact hβord.1 _ h
      · rw [h]; exact subM_refl _
      · exact (hβω h).elim
    have hinf : IsInfCardinalM (cardM β) := ⟨cardM_isCardinal β, by
      rw [← cardM_eq_self omegaM_isCardinal]
      exact cardM_le_iff.mpr (cardLeM_of_subM hωβ)⟩
    have hsing : CardLeM (singM β) (cardM β) := by
      have h0c : emptyM M ∈ₘ cardM β := hinf.2 _ mem_omegaM_zero
      refine ⟨mkFuncM (singM β) (DefFn1.const (emptyM M)),
        isFuncM_mkFuncM _ fun _ _ => h0c,
        fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
    have hsub : succOrdM β ⊆ₘ (β ∪ₘ singM β) := fun z hz =>
      (mem_succOrdM.mp hz).elim (fun h => mem_unionM.mpr (Or.inr (mem_singM.mpr h)))
        (fun h => mem_unionM.mpr (Or.inl h))
    have hle : CardLeM (succOrdM β) β :=
      cardLeM_trans
        (cardLeM_trans (cardLeM_of_subM hsub)
          (cardLeM_union hinf (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq β))) hsing))
        (cardLeM_of_cardEqM (cardM_cardEq β))
    have hne : succOrdM β ≠ κ := fun h => not_cardLeM_of_ord_lt hκ.1 hβ (h ▸ hle)
    rcases ord_trichotomy (isOrdinalM_succ hβord) hκ.1.1 with h' | h' | h'
    · exact ⟨succOrdM β, h', mem_succOrdM.mpr (Or.inl rfl)⟩
    · exact (hne h').elim
    · rcases mem_succOrdM.mp h' with h'' | h''
      · exact (mem_irreflM _ (h'' ▸ hβ)).elim
      · exact (mem_asymmM h'' hβ).elim

/-- Every ordinal `< κ` has successor `< κ` when `κ` is an infinite cardinal. -/
lemma succOrdM_mem_of_infCardinal {κ α : M} (hκ : IsInfCardinalM κ) (hα : α ∈ₘ κ) :
    succOrdM α ∈ₘ κ := by
  obtain ⟨β, hβκ, hαβ⟩ := (isLimitOrdM_of_infCardinal hκ).2.2 α hα
  rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem hκ.1.1 hα)) (isOrdinalM_mem hκ.1.1 hβκ) with h | h | h
  · exact hκ.1.1.1 β hβκ _ h
  · exact h ▸ hβκ
  · rcases mem_succOrdM.mp h with h' | h'
    · exact (mem_irreflM _ (h' ▸ hαβ)).elim
    · exact (mem_asymmM h' hαβ).elim

/-- Generalized intersection `sInterM κ S = {x ∈ₘ κ | ∀ A ∈ₘ S, x ∈ₘ A}`. -/
noncomputable def sInterM (κ S : M) : M :=
  sepM κ (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const S)).imp Def2.mem))

@[simp]
lemma mem_sInterM {κ S x : M} :
    x ∈ₘ sInterM κ S ↔ x ∈ₘ κ ∧ ∀ A : M, A ∈ₘ S → x ∈ₘ A :=
  mem_sepM _

lemma sInter_mem_U {κ U S : M} (hU : IsKappaCompleteUltrafilterM κ U)
    (hSU : S ⊆ₘ U) (hSlt : CardLtM S κ) : sInterM κ S ∈ₘ U :=
  hU.2.2.2.2.2.2 S hSU hSlt

lemma inter_mem_U {κ U A B : M} (hκ : IsInfCardinalM κ) (hU : IsKappaCompleteUltrafilterM κ U)
    (hA : A ∈ₘ U) (hB : B ∈ₘ U) : (A ∩ₘ B) ∈ₘ U := by
  have hsub : pairM A B ⊆ₘ U := fun X hX => (mem_pairM.mp hX).elim (· ▸ hA) (· ▸ hB)
  have hfin : IsFiniteM (pairM A B) := by
    have heq : pairM A B = insertM A (insertM B (emptyM M)) := extM fun z => by
      simp only [mem_pairM, mem_insertM]
      exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h')),
             fun h => h.elim Or.inl (fun h' => h'.elim Or.inr (fun h0 => (notMem_emptyM _ h0).elim))⟩
    rw [heq]; exact isFiniteM_insert (isFiniteM_insert isFiniteM_empty)
  have hlt : CardLtM (pairM A B) κ := by
    have hc : cardM (pairM A B) ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hfin
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hκ.1]; exact hκ.2 _ hc)
  have hinter_eq : sInterM κ (pairM A B) = (A ∩ₘ B) := by
    apply extM; intro x
    rw [mem_sInterM, mem_interM]
    constructor
    · rintro ⟨_, hall⟩
      exact ⟨hall A (mem_pairM.mpr (Or.inl rfl)), hall B (mem_pairM.mpr (Or.inr rfl))⟩
    · rintro ⟨hxA, hxB⟩
      exact ⟨hU.1 A hA x hxA, fun X hX => (mem_pairM.mp hX).elim (· ▸ hxA) (· ▸ hxB)⟩
  rw [← hinter_eq]
  exact sInter_mem_U hU hsub hlt

lemma not_mem_U_of_sdiff_mem {κ U A : M} (hκ : IsInfCardinalM κ) (hU : IsKappaCompleteUltrafilterM κ U)
    (h : (κ \ₘ A) ∈ₘ U) : ¬ (A ∈ₘ U) := by
  intro hA
  have hinter : (A ∩ₘ (κ \ₘ A)) ∈ₘ U := inter_mem_U hκ hU hA h
  have hemp : (A ∩ₘ (κ \ₘ A)) = emptyM M := eq_emptyM_iff.mpr fun x hx =>
    (mem_sdiffM.mp (mem_interM.mp hx).2).2 (mem_interM.mp hx).1
  exact hU.2.1 (hemp ▸ hinter)

lemma nonempty_of_mem_U {κ U A : M} (hU : IsKappaCompleteUltrafilterM κ U) (hA : A ∈ₘ U) :
    ∃ x : M, x ∈ₘ A := by
  by_contra hnone; push Not at hnone
  exact hU.2.1 ((eq_emptyM_iff.mpr hnone) ▸ hA)

lemma mem_U_of_sub {κ U A B : M} (hU : IsKappaCompleteUltrafilterM κ U)
    (hA : A ∈ₘ U) (hB : B ⊆ₘ κ) (hAB : A ⊆ₘ B) : B ∈ₘ U :=
  hU.2.2.2.1 A hA B hB hAB

lemma cardLtM_of_le_cardLtM {κ X Y : M} (hκ : IsInfCardinalM κ)
    (hXY : CardLeM X Y) (hY : CardLtM Y κ) : CardLtM X κ := by
  have hc_le : cardM X ⊆ₘ cardM Y := cardM_le_iff.mpr hXY
  have hY_lt : cardM Y ∈ₘ κ := by
    rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hY
  have hc_lt : cardM X ∈ₘ κ := by
    rcases (ord_sub_iff (cardM_isCardinal X).1 (cardM_isCardinal Y).1).mp hc_le with hlt | heq
    · exact hκ.1.1.1 _ hY_lt _ hlt
    · exact heq ▸ hY_lt
  exact cardM_lt_iff.mp (by rw [cardM_eq_self hκ.1]; exact hc_lt)

lemma cardLtM_of_mem_cardinal {κ γ : M} (hκ : IsInfCardinalM κ) (hγ : γ ∈ₘ κ) :
    CardLtM γ κ := by
  have hle : cardM γ ⊆ₘ γ := cardM_sub_ord (isOrdinalM_mem hκ.1.1 hγ)
  have hlt : cardM γ ∈ₘ κ := by
    rcases (ord_sub_iff (cardM_isCardinal γ).1 (isOrdinalM_mem hκ.1.1 hγ)).mp hle with h | h
    · exact hκ.1.1.1 γ hγ _ h
    · rw [h]; exact hγ
  exact cardM_lt_iff.mp (by rw [cardM_eq_self hκ.1]; exact hlt)

lemma tail_mem_U {κ U γ : M} (hκ : IsInfCardinalM κ) (hU : IsKappaCompleteUltrafilterM κ U)
    (hγ : γ ∈ₘ κ) : (κ \ₘ γ) ∈ₘ U := by
  let complSing : M → M := fun β => κ \ₘ singM β
  have hcs_def : DefFn1 M complSing :=
    DefFn1.comp defFn1_singM (DefFn2.fix_left defFn2_sdiffM κ)
  obtain ⟨S, hS_mem⟩ := image_exists hcs_def γ
  have hSU : S ⊆ₘ U := by
    intro X hX
    rcases (hS_mem X).mp hX with ⟨β, hβγ, rfl⟩
    have hβκ : β ∈ₘ κ := hκ.1.1.1 γ hγ β hβγ
    rcases hU.2.2.2.2.1 (singM β) (fun z hz => (mem_singM.mp hz) ▸ hβκ) with h | h
    · exact (hU.2.2.2.2.2.1 β hβκ h).elim
    · exact h
  have hSlt : CardLtM S κ :=
    cardLtM_of_le_cardLtM hκ (cardLeM_imageM hcs_def hS_mem) (cardLtM_of_mem_cardinal hκ hγ)
  have heq : sInterM κ S = (κ \ₘ γ) := by
    apply extM; intro x
    rw [mem_sInterM, mem_sdiffM]
    refine and_congr_right fun hxκ => ⟨fun hall hxγ => ?_, fun hx_not X hX => ?_⟩
    · exact (mem_sdiffM.mp (hall (complSing x) ((hS_mem _).mpr ⟨x, hxγ, rfl⟩))).2 (mem_singM.mpr rfl)
    · rcases (hS_mem X).mp hX with ⟨β, hβγ, rfl⟩
      exact mem_sdiffM.mpr ⟨hxκ, fun h => hx_not ((mem_singM.mp h) ▸ hβγ)⟩
  rw [← heq]
  exact sInter_mem_U hU hSU hSlt

/-- Partition property of a `κ`-complete ultrafilter: every function `f : κ → lam` with
`CardLtM lam κ` is constant on a set in `U`. -/
lemma partition_mem_U {κ U lam f : M} (hκ : IsInfCardinalM κ)
    (hU : IsKappaCompleteUltrafilterM κ U) (hlam : CardLtM lam κ) (hf : IsFuncM f κ lam) :
    ∃ c : M, c ∈ₘ lam ∧ sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const c)) ∈ₘ U := by
  by_contra hnone; push Not at hnone
  let complFib : M → M := fun c =>
    κ \ₘ sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const c))
  have hcf_def : DefFn1 M complFib := by
    have h3 : Def3 M (fun c S x => x ∈ₘ S ↔ x ∈ₘ κ ∧ (f ⬝ₘ x) ≠ c) := by
      have hne : Def3 M (fun c _ x => (f ⬝ₘ x) ≠ c) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![2, 0]) (DefFn2.fix_left defFn2_appM f))).not
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const κ)).and hne)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun c S => by
      constructor
      · intro h
        apply extM; intro x
        rw [mem_sdiffM, mem_sepM]
        exact ⟨fun ⟨hxκ, hnot⟩ => (h x).mpr ⟨hxκ, fun heq => hnot ⟨hxκ, heq⟩⟩,
               fun hxS => let ⟨hxκ, hne⟩ := (h x).mp hxS; ⟨hxκ, fun ⟨_, heq⟩ => hne heq⟩⟩
      · rintro rfl x
        rw [mem_sdiffM, mem_sepM]
        exact ⟨fun ⟨hxκ, hnot⟩ => ⟨hxκ, fun heq => hnot ⟨hxκ, heq⟩⟩,
               fun ⟨hxκ, hne⟩ => ⟨hxκ, fun ⟨_, heq⟩ => hne heq⟩⟩
  obtain ⟨S, hS_mem⟩ := image_exists hcf_def lam
  have hSU : S ⊆ₘ U := by
    intro X hX
    rcases (hS_mem X).mp hX with ⟨c, hc, rfl⟩
    rcases hU.2.2.2.2.1 _ (sepM_sub _) with h | h
    · exact (hnone c hc h).elim
    · exact h
  have hSlt : CardLtM S κ := cardLtM_of_le_cardLtM hκ (cardLeM_imageM hcf_def hS_mem) hlam
  obtain ⟨x, hx⟩ := nonempty_of_mem_U hU (sInter_mem_U hU hSU hSlt)
  obtain ⟨hxκ, hall⟩ := mem_sInterM.mp hx
  have hfx_lam : (f ⬝ₘ x) ∈ₘ lam := appM_mem hf hxκ
  have hbad := hall (complFib (f ⬝ₘ x)) ((hS_mem _).mpr ⟨f ⬝ₘ x, hfx_lam, rfl⟩)
  exact (mem_sdiffM.mp hbad).2 ((mem_sepM _).mpr ⟨hxκ, rfl⟩)

/-- Every measurable cardinal is strongly inaccessible in `M ⊨ ZFC`. -/
theorem measurable_isStronglyInaccessible {κ : M} (hmeas : IsMeasurableM κ) :
    IsStronglyInaccessibleM κ := by
  obtain ⟨hκ, hωκ, U, hU⟩ := hmeas
  refine ⟨⟨hκ, fun α f hα hf => ?_⟩, hωκ, fun μ hμ => ?_⟩
  · let tailF : M → M := fun i => κ \ₘ succOrdM (f ⬝ₘ i)
    have htf_def : DefFn1 M tailF :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM f) defFn1_succOrdM)
        (DefFn2.fix_left defFn2_sdiffM κ)
    obtain ⟨S, hS_mem⟩ := image_exists htf_def α
    have hSU : S ⊆ₘ U := by
      intro X hX
      rcases (hS_mem X).mp hX with ⟨i, hi, rfl⟩
      exact tail_mem_U hκ hU (succOrdM_mem_of_infCardinal hκ (appM_mem hf hi))
    have hSlt : CardLtM S κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_imageM htf_def hS_mem) (cardLtM_of_mem_cardinal hκ hα)
    obtain ⟨δ, hδ⟩ := nonempty_of_mem_U hU (sInter_mem_U hU hSU hSlt)
    obtain ⟨hδκ, hall⟩ := mem_sInterM.mp hδ
    refine ⟨δ, hδκ, fun i hi => ?_⟩
    have hnot : ¬ (δ ∈ₘ succOrdM (f ⬝ₘ i)) :=
      (mem_sdiffM.mp (hall _ ((hS_mem _).mpr ⟨i, hi, rfl⟩))).2
    rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (appM_mem hf hi)) (isOrdinalM_mem hκ.1.1 hδκ) with hlt | heq | hgt
    · exact hlt
    · exact (hnot (mem_succOrdM.mpr (Or.inl heq.symm))).elim
    · exact (hnot (mem_succOrdM.mpr (Or.inr hgt))).elim
  · by_contra hnot
    have hle : CardLeM κ (powersetM μ) := by
      rcases ord_trichotomy hκ.1.1 (cardM_isCardinal (powersetM μ)).1 with hlt | heq | hgt
      · exact cardLeM_trans (cardLeM_of_subM ((cardM_isCardinal _).1.1 κ hlt))
          (cardLeM_of_cardEqM (cardM_cardEq (powersetM μ)))
      · exact cardLeM_of_cardEqM (heq ▸ cardM_cardEq (powersetM μ))
      · exact (hnot (cardM_lt_iff.mp (by rw [cardM_eq_self hκ.1]; exact hgt))).elim
    obtain ⟨g, hg⟩ := hle
    let fib : M → M := fun β =>
      sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM g) (Def1.const_mem β))
    have hfib_def : DefFn1 M fib := by
      have h3 : Def3 M (fun β S α => α ∈ₘ S ↔ α ∈ₘ κ ∧ β ∈ₘ (g ⬝ₘ α)) := by
        have hgm : Def3 M (fun β _ α => β ∈ₘ (g ⬝ₘ α)) := by
          have h4 : Definable M (fun xs : Fin 4 → M => (g ⬝ₘ xs 2) = xs 3 ∧ xs 0 ∈ₘ xs 3) :=
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![2, 3]) (DefFn2.fix_left defFn2_appM g))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) Def2.mem))
          exact (Definable.ex h4).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨g ⬝ₘ xs 2, rfl, h⟩⟩
        exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const κ)).and hgm)
      exact (Def2.all_of_def3 h3).iff_of_equiv fun β S =>
        ⟨fun h => extM fun α => (mem_sepM _).trans (h α).symm,
         fun h α => by rw [← h]; exact mem_sepM _⟩
    let pickA : M → M := fun β => open Classical in if fib β ∈ₘ U then fib β else κ \ₘ fib β
    have hpickA_def : DefFn1 M pickA := by
      have hcond : Def1 M (fun β => fib β ∈ₘ U) := Def1.comp_fn hfib_def (Def1.mem_const U)
      have hcompl : DefFn1 M (fun β => κ \ₘ fib β) := DefFn1.comp hfib_def (DefFn2.fix_left defFn2_sdiffM κ)
      refine (((Def2.of_def1_left hcond).and hfib_def).or
        ((Def2.of_def1_left hcond.not).and hcompl)).iff_of_equiv fun β X => ?_
      dsimp only [pickA]
      by_cases h : fib β ∈ₘ U
      · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
    obtain ⟨S, hS_mem⟩ := image_exists hpickA_def μ
    have hSU : S ⊆ₘ U := by
      intro X hX
      rcases (hS_mem X).mp hX with ⟨β, _, rfl⟩
      dsimp only [pickA]
      split_ifs with h
      · exact h
      · exact (hU.2.2.2.2.1 (fib β) (sepM_sub _)).resolve_left h
    have hSlt : CardLtM S κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_imageM hpickA_def hS_mem) (cardLtM_of_mem_cardinal hκ hμ)
    have hI_in_U : sInterM κ S ∈ₘ U := sInter_mem_U hU hSU hSlt
    obtain ⟨α₁, hα₁I⟩ := nonempty_of_mem_U hU hI_in_U
    have hα₁κ : α₁ ∈ₘ κ := (mem_sInterM.mp hα₁I).1
    have hcompl_α₁ : (κ \ₘ singM α₁) ∈ₘ U :=
      (hU.2.2.2.2.1 (singM α₁) (fun z hz => (mem_singM.mp hz) ▸ hα₁κ)).resolve_left (hU.2.2.2.2.2.1 α₁ hα₁κ)
    obtain ⟨α₂, hα₂⟩ := nonempty_of_mem_U hU (inter_mem_U hκ hU hI_in_U hcompl_α₁)
    obtain ⟨hα₂I, hα₂ne⟩ := mem_interM.mp hα₂
    have hα₂κ : α₂ ∈ₘ κ := (mem_sInterM.mp hα₂I).1
    have hne : α₂ ≠ α₁ := fun h => (mem_sdiffM.mp hα₂ne).2 (mem_singM.mpr h)
    have hgeq : (g ⬝ₘ α₁) = (g ⬝ₘ α₂) := by
      have hg₁ : (g ⬝ₘ α₁) ⊆ₘ μ := mem_powersetM.mp (appM_mem hg.1 hα₁κ)
      have hg₂ : (g ⬝ₘ α₂) ⊆ₘ μ := mem_powersetM.mp (appM_mem hg.1 hα₂κ)
      apply extM; intro β
      by_cases hβμ : β ∈ₘ μ
      · have h1 := (mem_sInterM.mp hα₁I).2 (pickA β) ((hS_mem _).mpr ⟨β, hβμ, rfl⟩)
        have h2 := (mem_sInterM.mp hα₂I).2 (pickA β) ((hS_mem _).mpr ⟨β, hβμ, rfl⟩)
        dsimp only [pickA] at h1 h2
        split_ifs at h1 h2
        · exact ⟨fun _ => ((mem_sepM _).mp h2).2, fun _ => ((mem_sepM _).mp h1).2⟩
        · exact ⟨fun h => ((mem_sdiffM.mp h1).2 ((mem_sepM _).mpr ⟨hα₁κ, h⟩)).elim,
                 fun h => ((mem_sdiffM.mp h2).2 ((mem_sepM _).mpr ⟨hα₂κ, h⟩)).elim⟩
      · exact ⟨fun h => (hβμ (hg₁ β h)).elim, fun h => (hβμ (hg₂ β h)).elim⟩
    exact hne (hg.2 α₂ hα₂κ α₁ hα₁κ hgeq.symm)

/-! ### 2. Normal Ultrafilters, Diagonal Intersection, and Strongly Inaccessible Measure-1 Set -/

/-- Definability of `{α | f ⬝ₘ α ∈ₘ α}`. -/
lemma def1_regressive_set (f : M) : Def1 M (fun α : M => (f ⬝ₘ α) ∈ₘ α) := by
  have h2 : Def2 M (fun α v => (f ⬝ₘ α) = v ∧ v ∈ₘ α) :=
    (DefFn2.fix_left defFn2_appM f).and Def2.mem.swap
  exact (Def1.ex_of_def2 h2).iff_of_equiv fun α =>
    ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨f ⬝ₘ α, rfl, h⟩⟩

/-- `IsNormalUltrafilterM κ U`: `U` is a `κ`-complete nonprincipal ultrafilter on `κ`
satisfying Fodor's pressing-down property. -/
def IsNormalUltrafilterM (κ U : M) : Prop :=
  IsKappaCompleteUltrafilterM κ U ∧
    ∀ f : M, IsFuncM f κ κ →
      sepM κ (def1_regressive_set f) ∈ₘ U →
      ∃ γ : M, γ ∈ₘ κ ∧
        sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const γ)) ∈ₘ U

/-- Pressing down on an arbitrary `A ∈ₘ U`: if `f : κ → κ` satisfies `∀ α ∈ₘ A, f ⬝ₘ α ∈ₘ α`,
then `f` is constant on some `B ⊆ₘ A` with `B ∈ₘ U`. -/
lemma normal_pressing_down {κ U f A : M} (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U)
    (hA : A ∈ₘ U) (hf : IsFuncM f κ κ) (hreg : ∀ α : M, α ∈ₘ A → (f ⬝ₘ α) ∈ₘ α) :
    ∃ γ B : M, γ ∈ₘ κ ∧ B ∈ₘ U ∧ B ⊆ₘ A ∧ ∀ α : M, α ∈ₘ B → (f ⬝ₘ α) = γ := by
  have hR : sepM κ (def1_regressive_set f) ∈ₘ U :=
    mem_U_of_sub hU.1 hA (sepM_sub _) fun α hα =>
      (mem_sepM _).mpr ⟨hU.1.1 A hA α hα, hreg α hα⟩
  obtain ⟨γ, hγκ, hF⟩ := hU.2 f hf hR
  refine ⟨γ, A ∩ₘ sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const γ)),
    hγκ, inter_mem_U hκ hU.1 hA hF, fun α hα => (mem_interM.mp hα).1, fun α hα => ?_⟩
  exact ((mem_sepM _).mp (mem_interM.mp hα).2).2

/-- Every measurable cardinal carries a normal ultrafilter in `M ⊨ ZFC`
(via a `<_{U₀}`-minimal unbounded mod-`U₀` function). -/
theorem exists_normal_ultrafilter {κ : M} (hmeas : IsMeasurableM κ) :
    ∃ U : M, IsNormalUltrafilterM κ U := by
  obtain ⟨hκ, hωκ, U₀, hU₀⟩ := hmeas
  have hgt_set_def : Def3 M (fun f γ S => ∀ α : M, α ∈ₘ S ↔ α ∈ₘ κ ∧ γ ∈ₘ (f ⬝ₘ α)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ κ ∧ xs 1 ∈ₘ (xs 0 ⬝ₘ xs 3)) := by
      have hgm : Definable M (fun xs : Fin 4 → M => xs 1 ∈ₘ (xs 0 ⬝ₘ xs 3)) := by
        have h5 : Definable M (fun xs : Fin 5 → M => (xs 0 ⬝ₘ xs 3) = xs 4 ∧ xs 1 ∈ₘ xs 4) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![0, 3, 4]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![1, 4]) Def2.mem))
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 0 ⬝ₘ xs 3, rfl, h⟩⟩
      exact (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
        ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![3]) (Def1.mem_const κ))).and hgm)
    exact (Definable.all h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]; rfl
  have hgt_in_U₀ : Def2 M (fun f γ => ∃ S : M, S ∈ₘ U₀ ∧ ∀ α : M, α ∈ₘ S ↔ α ∈ₘ κ ∧ γ ∈ₘ (f ⬝ₘ α)) :=
    Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const U₀)).and hgt_set_def)
  have hunb_def : Def1 M (fun f => ∀ γ : M, γ ∈ₘ κ →
      ∃ S : M, S ∈ₘ U₀ ∧ ∀ α : M, α ∈ₘ S ↔ α ∈ₘ κ ∧ γ ∈ₘ (f ⬝ₘ α)) :=
    Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const κ)).imp hgt_in_U₀)
  obtain ⟨Funb, hFunb_mem⟩ := sep_exists hunb_def (funsM κ κ)
  have hid_mem : idFuncM κ ∈ₘ Funb := by
    rw [hFunb_mem, mem_funsM]
    refine ⟨(isBijM_idFuncM κ).1.1, fun γ hγ => ?_⟩
    refine ⟨κ \ₘ succOrdM γ, tail_mem_U hκ hU₀ (succOrdM_mem_of_infCardinal hκ hγ), fun α => ?_⟩
    rw [mem_sdiffM]
    refine and_congr_right fun hακ => ?_
    have hid_app : (idFuncM κ ⬝ₘ α) = α := appM_mkFuncM Def2.eq (fun _ h => h) hακ
    rw [hid_app]
    constructor
    · intro hnot
      rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hγ) (isOrdinalM_mem hκ.1.1 hακ) with hlt | heq | hgt
      · exact hlt
      · exact (hnot (mem_succOrdM.mpr (Or.inl heq.symm))).elim
      · exact (hnot (mem_succOrdM.mpr (Or.inr hgt))).elim
    · intro hγα hmem
      rcases mem_succOrdM.mp hmem with heq | hlt
      · exact mem_irreflM _ (heq ▸ hγα)
      · exact mem_asymmM hγα hlt
  have hlt_set_def : Def3 M (fun g f S => ∀ α : M, α ∈ₘ S ↔ α ∈ₘ κ ∧ (g ⬝ₘ α) ∈ₘ (f ⬝ₘ α)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ κ ∧ (xs 0 ⬝ₘ xs 3) ∈ₘ (xs 1 ⬝ₘ xs 3)) := by
      have hgm : Definable M (fun xs : Fin 4 → M => (xs 0 ⬝ₘ xs 3) ∈ₘ (xs 1 ⬝ₘ xs 3)) := by
        have h6 : Definable M (fun xs : Fin 6 → M =>
            ((xs 0 ⬝ₘ xs 3) = xs 4 ∧ (xs 1 ⬝ₘ xs 3) = xs 5) ∧ xs 4 ∈ₘ xs 5) :=
          ((Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![0, 3, 4]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![1, 3, 5]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![4, 5]) Def2.mem))
        exact (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, w, ⟨hv, hw⟩, hm⟩ => hv ▸ hw ▸ hm,
                 fun h => ⟨xs 0 ⬝ₘ xs 3, xs 1 ⬝ₘ xs 3, ⟨rfl, rfl⟩, h⟩⟩
      exact (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
        ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![3]) (Def1.mem_const κ))).and hgm)
    exact (Definable.all h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]; rfl
  let ltU : M → M → Prop := fun g f =>
    ∃ S : M, S ∈ₘ U₀ ∧ ∀ α : M, α ∈ₘ S ↔ α ∈ₘ κ ∧ (g ⬝ₘ α) ∈ₘ (f ⬝ₘ α)
  have hltU_def : Def2 M ltU :=
    Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const U₀)).and hlt_set_def)
  have hex_min : ∃ f₀ : M, f₀ ∈ₘ Funb ∧ ∀ g : M, g ∈ₘ Funb → ¬ ltU g f₀ := by
    by_contra hno_min; push Not at hno_min
    let below : M → M := fun f => sepM Funb (Def1.of_def2_right f hltU_def)
    have hbelow_def : DefFn1 M below := by
      have h3 : Def3 M (fun f B g => g ∈ₘ B ↔ g ∈ₘ Funb ∧ ltU g f) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const Funb)).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![2, 0]) hltU_def)))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun f B =>
        ⟨fun h => extM fun g => (mem_sepM _).trans (h g).symm,
         fun h g => by rw [← h]; exact mem_sepM _⟩
    let fam := powersetM Funb \ₘ singM (emptyM M)
    have hfam_ne : ∀ B : M, B ∈ₘ fam → ∃ g : M, g ∈ₘ B := by
      intro B hB
      by_contra hnone; push Not at hnone
      exact (mem_sdiffM.mp hB).2 (mem_singM.mpr (eq_emptyM_iff.mpr hnone))
    obtain ⟨ch, _, hch_mem⟩ := choiceM hfam_ne
    let stepFn : M → M := fun f => ch ⬝ₘ below f
    have hstep_def : DefFn1 M stepFn :=
      DefFn1.comp hbelow_def (DefFn2.fix_left defFn2_appM ch)
    obtain ⟨seq, _, hseq_zero, hseq_succ⟩ := omega_rec (idFuncM κ) hstep_def
    have hseq_in : ∀ n : M, n ∈ₘ omegaM M → (seq ⬝ₘ n) ∈ₘ Funb := by
      intro n hn
      refine omegaM_ind (Def1.comp_fn (DefFn2.fix_left defFn2_appM seq) (Def1.mem_const Funb)) ?_ ?_ n hn
      · rw [hseq_zero]; exact hid_mem
      · intro k hk ih
        rw [hseq_succ k hk]
        change (ch ⬝ₘ below (seq ⬝ₘ k)) ∈ₘ Funb
        obtain ⟨g, hg_mem, hlt⟩ := hno_min (seq ⬝ₘ k) ih
        have hbel_mem : below (seq ⬝ₘ k) ∈ₘ fam := by
          rw [mem_sdiffM, mem_powersetM, mem_singM]
          refine ⟨sepM_sub _, fun hemp => ?_⟩
          have hg_in : g ∈ₘ below (seq ⬝ₘ k) := (mem_sepM _).mpr ⟨hg_mem, hlt⟩
          rw [hemp] at hg_in; exact notMem_emptyM _ hg_in
        exact sepM_sub _ _ (hch_mem _ hbel_mem)
    have hseq_lt : ∀ n : M, n ∈ₘ omegaM M → ltU (seq ⬝ₘ succOrdM n) (seq ⬝ₘ n) := by
      intro n hn
      rw [hseq_succ n hn]
      change ltU (ch ⬝ₘ below (seq ⬝ₘ n)) (seq ⬝ₘ n)
      obtain ⟨g, hg_mem, hlt⟩ := hno_min (seq ⬝ₘ n) (hseq_in n hn)
      have hbel_mem : below (seq ⬝ₘ n) ∈ₘ fam := by
        rw [mem_sdiffM, mem_powersetM, mem_singM]
        refine ⟨sepM_sub _, fun hemp => ?_⟩
        have hg_in : g ∈ₘ below (seq ⬝ₘ n) := (mem_sepM _).mpr ⟨hg_mem, hlt⟩
        rw [hemp] at hg_in; exact notMem_emptyM _ hg_in
      exact ((mem_sepM _).mp (hch_mem _ hbel_mem)).2
    let decR : M → M → Prop := fun n A =>
      ∀ α : M, α ∈ₘ A ↔ α ∈ₘ κ ∧ ((seq ⬝ₘ succOrdM n) ⬝ₘ α) ∈ₘ ((seq ⬝ₘ n) ⬝ₘ α)
    have hdecR_def : Def2 M decR := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ((seq ⬝ₘ succOrdM (xs 0)) = xs 2 ∧ (seq ⬝ₘ xs 0) = xs 3) ∧
            ∀ α : M, α ∈ₘ xs 1 ↔ α ∈ₘ κ ∧ (xs 2 ⬝ₘ α) ∈ₘ (xs 3 ⬝ₘ α)) :=
        ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![0, 2])
              (DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_appM seq)))).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![0, 3]) (DefFn2.fix_left defFn2_appM seq)))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![2, 3, 1]) hlt_set_def))
      have h3 : Definable M (fun xs : Fin 3 → M =>
          ∃ f : M, ((seq ⬝ₘ succOrdM (xs 0)) = xs 2 ∧ (seq ⬝ₘ xs 0) = f) ∧
            ∀ α : M, α ∈ₘ xs 1 ↔ α ∈ₘ κ ∧ (xs 2 ⬝ₘ α) ∈ₘ (f ⬝ₘ α)) :=
        (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h3).iff_of_equiv fun xs => by
        simp [Fin.snoc]; rfl
    have hdecR_ex : ∀ n : M, ∃! A : M, decR n A := by
      intro n
      have hP : Def1 M (fun α => ((seq ⬝ₘ succOrdM n) ⬝ₘ α) ∈ₘ ((seq ⬝ₘ n) ⬝ₘ α)) := by
        have h3 : Definable M (fun xs : Fin 3 → M =>
            (((seq ⬝ₘ succOrdM n) ⬝ₘ xs 0) = xs 1 ∧ ((seq ⬝ₘ n) ⬝ₘ xs 0) = xs 2) ∧ xs 1 ∈ₘ xs 2) :=
          ((Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![0, 1]) (DefFn2.fix_left defFn2_appM (seq ⬝ₘ succOrdM n)))).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![0, 2]) (DefFn2.fix_left defFn2_appM (seq ⬝ₘ n))))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) Def2.mem))
        exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, w, ⟨hv, hw⟩, hm⟩ => hv ▸ hw ▸ hm,
                 fun h => ⟨(seq ⬝ₘ succOrdM n) ⬝ₘ xs 0, (seq ⬝ₘ n) ⬝ₘ xs 0, ⟨rfl, rfl⟩, h⟩⟩
      obtain ⟨A, hA⟩ := sep_exists hP κ
      exact ⟨A, hA, fun A' hA' => extM fun α => (hA' α).trans (hA α).symm⟩
    obtain ⟨decFn, hdecFn_def, hdecFn_spec⟩ := defFn1_of_unique hdecR_def hdecR_ex
    obtain ⟨S, hS_mem⟩ := image_exists hdecFn_def (omegaM M)
    have hSU : S ⊆ₘ U₀ := by
      intro A hA
      rcases (hS_mem A).mp hA with ⟨n, hn, rfl⟩
      obtain ⟨A', hA'U, hA'spec⟩ := hseq_lt n hn
      have heq : decFn n = A' := extM fun α => (hdecFn_spec n α).trans (hA'spec α).symm
      exact heq ▸ hA'U
    have hSlt : CardLtM S κ :=
      cardLtM_of_le_cardLtM hκ (cardLeM_imageM hdecFn_def hS_mem) (cardLtM_of_mem_cardinal hκ hωκ)
    obtain ⟨α, hαI⟩ := nonempty_of_mem_U hU₀ (sInter_mem_U hU₀ hSU hSlt)
    obtain ⟨_, hall⟩ := mem_sInterM.mp hαI
    let evalα : M → M := fun n => (seq ⬝ₘ n) ⬝ₘ α
    have hevalα_def : DefFn1 M evalα :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM seq) (DefFn2.fix_right defFn2_appM α)
    obtain ⟨R, hR_mem⟩ := image_exists hevalα_def (omegaM M)
    have hR_ne : ∃ y : M, y ∈ₘ R := ⟨evalα (emptyM M), (hR_mem _).mpr ⟨emptyM M, mem_omegaM_zero, rfl⟩⟩
    obtain ⟨y, hyR, hdisj⟩ := regM hR_ne
    rcases (hR_mem y).mp hyR with ⟨n, hn, rfl⟩
    have hstep_mem : evalα (succOrdM n) ∈ₘ evalα n :=
      ((hdecFn_spec n α).mp (hall (decFn n) ((hS_mem _).mpr ⟨n, hn, rfl⟩))).2
    have hstep_in_R : evalα (succOrdM n) ∈ₘ R :=
      (hR_mem _).mpr ⟨succOrdM n, mem_omegaM_succ hn, rfl⟩
    exact hdisj (evalα (succOrdM n)) hstep_mem hstep_in_R
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := hex_min
  have hf₀_fn : IsFuncM f₀ κ κ := mem_funsM.mp ((hFunb_mem f₀).mp hf₀_mem).1
  have hf₀_unb : ∀ γ : M, γ ∈ₘ κ → ∃ S : M, S ∈ₘ U₀ ∧ ∀ α : M, α ∈ₘ S ↔ α ∈ₘ κ ∧ γ ∈ₘ (f₀ ⬝ₘ α) :=
    ((hFunb_mem f₀).mp hf₀_mem).2
  let preimg : M → M := fun X =>
    sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM f₀) (Def1.mem_const X))
  have hpre_def : DefFn1 M preimg := by
    have h3 : Def3 M (fun X P α => α ∈ₘ P ↔ α ∈ₘ κ ∧ (f₀ ⬝ₘ α) ∈ₘ X) := by
      have hgm : Def3 M (fun X _ α => (f₀ ⬝ₘ α) ∈ₘ X) := by
        have h4 : Definable M (fun xs : Fin 4 → M => (f₀ ⬝ₘ xs 2) = xs 3 ∧ xs 3 ∈ₘ xs 0) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![2, 3]) (DefFn2.fix_left defFn2_appM f₀))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem))
        exact (Definable.ex h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨f₀ ⬝ₘ xs 2, rfl, h⟩⟩
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const κ)).and hgm)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun X P =>
      ⟨fun h => extM fun α => (mem_sepM _).trans (h α).symm,
       fun h α => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨U, hU_mem⟩ := sep_exists (Def1.comp_fn hpre_def (Def1.mem_const U₀)) (powersetM κ)
  refine ⟨U, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A hA; exact mem_powersetM.mp ((hU_mem A).mp hA).1
  · intro h0
    have hpre0 : preimg (emptyM M) = emptyM M := eq_emptyM_iff.mpr fun α hα =>
      notMem_emptyM _ ((mem_sepM _).mp hα).2
    exact hU₀.2.1 (hpre0 ▸ ((hU_mem _).mp h0).2)
  · rw [hU_mem, mem_powersetM]
    refine ⟨subM_refl κ, ?_⟩
    have hpreκ : preimg κ = κ := extM fun α => by
      rw [mem_sepM]; exact ⟨fun h => h.1, fun h => ⟨h, appM_mem hf₀_fn h⟩⟩
    rw [hpreκ]; exact hU₀.2.2.1
  · intro A hA B hB hAB
    rw [hU_mem, mem_powersetM]
    refine ⟨hB, mem_U_of_sub hU₀ ((hU_mem A).mp hA).2 (sepM_sub _) fun α hα => ?_⟩
    have ⟨hακ, hfA⟩ := (mem_sepM _).mp hα
    exact (mem_sepM _).mpr ⟨hακ, hAB _ hfA⟩
  · intro A hA
    have hcompl_eq : preimg (κ \ₘ A) = (κ \ₘ preimg A) := extM fun α => by
      rw [mem_sepM, mem_sdiffM, mem_sdiffM, mem_sepM]
      refine and_congr_right fun hακ => ?_
      exact ⟨fun ⟨_, hnot⟩ ⟨_, hmem⟩ => hnot hmem, fun hnot => ⟨appM_mem hf₀_fn hακ, fun h => hnot ⟨hακ, h⟩⟩⟩
    rcases hU₀.2.2.2.2.1 (preimg A) (sepM_sub _) with h | h
    · exact Or.inl ((hU_mem A).mpr ⟨mem_powersetM.mpr hA, h⟩)
    · exact Or.inr ((hU_mem (κ \ₘ A)).mpr ⟨mem_powersetM.mpr fun z hz => (mem_sdiffM.mp hz).1, hcompl_eq ▸ h⟩)
  · intro γ hγκ hsing
    obtain ⟨S, hSU, hSspec⟩ := hf₀_unb γ hγκ
    obtain ⟨α, hα⟩ := nonempty_of_mem_U hU₀ (inter_mem_U hκ hU₀ ((hU_mem _).mp hsing).2 hSU)
    obtain ⟨h1, h2⟩ := mem_interM.mp hα
    have hfeq : (f₀ ⬝ₘ α) = γ := mem_singM.mp ((mem_sepM _).mp h1).2
    have hfgt : γ ∈ₘ (f₀ ⬝ₘ α) := ((hSspec α).mp h2).2
    exact mem_irreflM _ (hfeq ▸ hfgt)
  · intro S hSU hSlt
    rw [hU_mem, mem_powersetM]
    refine ⟨sepM_sub _, ?_⟩
    obtain ⟨T, hT_mem⟩ := image_exists hpre_def S
    have hTU₀ : T ⊆ₘ U₀ := by
      intro P hP
      rcases (hT_mem P).mp hP with ⟨A, hAS, rfl⟩
      exact ((hU_mem A).mp (hSU A hAS)).2
    have hTlt : CardLtM T κ := cardLtM_of_le_cardLtM hκ (cardLeM_imageM hpre_def hT_mem) hSlt
    have heq : preimg (sepM κ (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const S)).imp Def2.mem))) = sInterM κ T :=
      extM fun α => by
        rw [mem_sepM, mem_sInterM]
        refine and_congr_right fun hακ => ⟨fun hmem P hP => ?_, fun hall => ?_⟩
        · obtain ⟨_, hall'⟩ := (mem_sepM _).mp hmem
          rcases (hT_mem P).mp hP with ⟨A, hAS, rfl⟩
          exact (mem_sepM _).mpr ⟨hακ, hall' A hAS⟩
        · exact (mem_sepM _).mpr ⟨appM_mem hf₀_fn hακ, fun A hAS =>
            ((mem_sepM _).mp (hall (preimg A) ((hT_mem _).mpr ⟨A, hAS, rfl⟩))).2⟩
    rw [heq]; exact sInter_mem_U hU₀ hTU₀ hTlt
  · intro g hg hregU
    let R := sepM κ (def1_regressive_set g)
    have hpreR : preimg R ∈ₘ U₀ := ((hU_mem R).mp hregU).2
    let h := compM g f₀ κ
    have hh_fn : IsFuncM h κ κ := isFuncM_compM hf₀_fn hg
    have hh_lt : ltU h f₀ := by
      have hP : Def1 M (fun α => (h ⬝ₘ α) ∈ₘ (f₀ ⬝ₘ α)) := by
        have h3 : Definable M (fun xs : Fin 3 → M =>
            ((h ⬝ₘ xs 0) = xs 1 ∧ (f₀ ⬝ₘ xs 0) = xs 2) ∧ xs 1 ∈ₘ xs 2) :=
          ((Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![0, 1]) (DefFn2.fix_left defFn2_appM h))).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![0, 2]) (DefFn2.fix_left defFn2_appM f₀)))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) Def2.mem))
        exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, w, ⟨hv, hw⟩, hm⟩ => hv ▸ hw ▸ hm,
                 fun hm => ⟨h ⬝ₘ xs 0, f₀ ⬝ₘ xs 0, ⟨rfl, rfl⟩, hm⟩⟩
      obtain ⟨S, hS⟩ := sep_exists hP κ
      refine ⟨S, mem_U_of_sub hU₀ hpreR (fun α hα => ((hS α).mp hα).1) fun α hα => ?_, hS⟩
      obtain ⟨hακ, hfR⟩ := (mem_sepM _).mp hα
      rw [hS]; refine ⟨hακ, ?_⟩
      rw [appM_compM hf₀_fn hg hακ]
      exact ((mem_sepM _).mp hfR).2
    have hh_not_unb : ¬ (h ∈ₘ Funb) := fun hh_mem => hf₀_min h hh_mem hh_lt
    have hex_bdd : ∃ γ : M, γ ∈ₘ κ ∧
        ¬ ∃ S : M, S ∈ₘ U₀ ∧ ∀ α : M, α ∈ₘ S ↔ α ∈ₘ κ ∧ γ ∈ₘ (h ⬝ₘ α) := by
      by_contra hall; push Not at hall
      exact hh_not_unb ((hFunb_mem h).mpr ⟨mem_funsM.mpr hh_fn, hall⟩)
    obtain ⟨γ, hγκ, hnotgt⟩ := hex_bdd
    have hSlt_U₀ : sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM h) (Def1.mem_const (succOrdM γ))) ∈ₘ U₀ := by
      let Bgt := sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM h) (Def1.const_mem γ))
      have hBgt_not : ¬ (Bgt ∈ₘ U₀) := fun hB => hnotgt ⟨Bgt, hB, fun α => mem_sepM _⟩
      have hcompl : (κ \ₘ Bgt) ∈ₘ U₀ := (hU₀.2.2.2.2.1 Bgt (sepM_sub _)).resolve_left hBgt_not
      refine mem_U_of_sub hU₀ hcompl (sepM_sub _) fun α hα => ?_
      obtain ⟨hακ, hnot⟩ := mem_sdiffM.mp hα
      rw [mem_sepM]; refine ⟨hακ, ?_⟩
      rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (appM_mem hh_fn hακ)) (isOrdinalM_mem hκ.1.1 hγκ) with hlt | heq | hgt
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
      · exact (hnot ((mem_sepM _).mpr ⟨hακ, hgt⟩)).elim
    let C := sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM h) (Def1.mem_const (succOrdM γ)))
    let h'fn : M → M := fun α => open Classical in if α ∈ₘ C then h ⬝ₘ α else emptyM M
    have hh'_def : DefFn1 M h'fn := by
      refine (((Def2.of_def1_left (Def1.mem_const C)).and (DefFn2.fix_left defFn2_appM h)).or
        ((Def2.of_def1_left (Def1.mem_const C).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α v => ?_
      dsimp only [h'fn]
      by_cases hC : α ∈ₘ C
      · simp only [hC, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      · simp only [hC, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
    have h0_in : emptyM M ∈ₘ succOrdM γ := by
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem hκ.1.1 hγκ) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    let h' := mkFuncM κ hh'_def
    have hh'_fn : IsFuncM h' κ (succOrdM γ) := isFuncM_mkFuncM hh'_def fun α _ => by
      dsimp only [h'fn]; split_ifs with hC
      · exact ((mem_sepM _).mp hC).2
      · exact h0_in
    obtain ⟨δ, hδ_mem, hδ_U₀⟩ :=
      partition_mem_U hκ hU₀ (cardLtM_of_mem_cardinal hκ (succOrdM_mem_of_infCardinal hκ hγκ)) hh'_fn
    have hδκ : δ ∈ₘ κ := hκ.1.1.1 _ (succOrdM_mem_of_infCardinal hκ hγκ) _ hδ_mem
    refine ⟨δ, hδκ, (hU_mem _).mpr ⟨mem_powersetM.mpr (sepM_sub _), ?_⟩⟩
    refine mem_U_of_sub hU₀ (inter_mem_U hκ hU₀ hSlt_U₀ hδ_U₀) (sepM_sub _) fun α hα => ?_
    obtain ⟨hαC, hαδ⟩ := mem_interM.mp hα
    have hακ : α ∈ₘ κ := ((mem_sepM _).mp hαC).1
    have hval : (h' ⬝ₘ α) = δ := ((mem_sepM _).mp hαδ).2
    rw [appM_mkFuncM hh'_def (fun β _ => by
      dsimp only [h'fn]; split_ifs with hB
      · exact ((mem_sepM _).mp hB).2
      · exact h0_in) hακ] at hval
    dsimp only [h'fn] at hval
    split_ifs at hval with hC'
    · rw [appM_compM hf₀_fn hg hακ] at hval
      exact (mem_sepM _).mpr ⟨hακ, (mem_sepM _).mpr ⟨appM_mem hf₀_fn hακ, hval⟩⟩
    · exact (hC' hαC).elim

/-- Definability of `fun α β => β ∈ₘ α → α ∈ₘ A ⬝ₘ β`. -/
lemma def1_diagInter (A : M) : Def1 M (fun α => ∀ β : M, β ∈ₘ α → α ∈ₘ (A ⬝ₘ β)) := by
  have hmem : Def2 M (fun α β => α ∈ₘ (A ⬝ₘ β)) := by
    have h3 : Definable M (fun xs : Fin 3 → M => (A ⬝ₘ xs 1) = xs 2 ∧ xs 0 ∈ₘ xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![1, 2]) (DefFn2.fix_left defFn2_appM A))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) Def2.mem))
    exact (Definable.ex h3).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨A ⬝ₘ xs 1, rfl, h⟩⟩
  exact Def1.all_of_def2 (Def2.mem.swap.imp hmem)

/-- Diagonal intersection `diagInterM κ A = {α ∈ₘ κ | ∀ β ∈ₘ α, α ∈ₘ A ⬝ₘ β}`. -/
noncomputable def diagInterM (κ A : M) : M :=
  sepM κ (def1_diagInter A)

@[simp]
lemma mem_diagInterM {κ A α : M} :
    α ∈ₘ diagInterM κ A ↔ α ∈ₘ κ ∧ ∀ β : M, β ∈ₘ α → α ∈ₘ (A ⬝ₘ β) :=
  mem_sepM _

/-- Normal ultrafilters are closed under diagonal intersections. -/
theorem diagInter_mem_normal {κ U A : M} (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U)
    (hA : IsFuncM A κ U) : diagInterM κ A ∈ₘ U := by
  by_contra hnot
  have hC_in_U : (κ \ₘ diagInterM κ A) ∈ₘ U :=
    (hU.1.2.2.2.2.1 (diagInterM κ A) (sepM_sub _)).resolve_left hnot
  let badPred : M → M → Prop := fun α β => α ∈ₘ κ ∧ β ∈ₘ α ∧ ¬ (α ∈ₘ (A ⬝ₘ β))
  have hbad_def : Def2 M badPred := by
    have hnotmem : Def2 M (fun α β => ¬ (α ∈ₘ (A ⬝ₘ β))) := by
      have h3 : Definable M (fun xs : Fin 3 → M => (A ⬝ₘ xs 1) = xs 2 ∧ xs 0 ∈ₘ xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![1, 2]) (DefFn2.fix_left defFn2_appM A))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) Def2.mem))
      exact ((Definable.ex h3).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨A ⬝ₘ xs 1, rfl, h⟩⟩).not
    exact (Def2.of_def1_left (Def1.mem_const κ)).and (Def2.mem.swap.and hnotmem)
  let fR : M → M → Prop := fun α β =>
    (∃ γ : M, badPred α γ) ∧ (badPred α β ∧ ∀ δ : M, δ ∈ₘ β → ¬ badPred α δ) ∨
    (¬ ∃ γ : M, badPred α γ) ∧ β = emptyM M
  have hfR_def : Def2 M fR := by
    have hex_bad : Def1 M (fun α => ∃ γ : M, badPred α γ) := Def1.ex_of_def2 hbad_def
    have hmin_bad : Def2 M (fun α β => ∀ δ : M, δ ∈ₘ β → ¬ badPred α δ) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hbad_def)).not)
    exact ((Def2.of_def1_left hex_bad).and (hbad_def.and hmin_bad)).or
      ((Def2.of_def1_left hex_bad.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
  have hfR_ex : ∀ α : M, ∃! β : M, fR α β := by
    intro α
    by_cases hex : ∃ γ : M, badPred α γ
    · obtain ⟨γ₀, hγ₀_bad⟩ := hex
      have hακ : α ∈ₘ κ := hγ₀_bad.1
      have hαord : IsOrdinalM α := isOrdinalM_mem hκ.1.1 hακ
      obtain ⟨β, hβ_ord, hβ_bad, hβ_min⟩ := ord_least (Def1.of_def2_left α hbad_def)
        ⟨γ₀, isOrdinalM_mem hαord hγ₀_bad.2.1, hγ₀_bad⟩
      refine ⟨β, Or.inl ⟨⟨γ₀, hγ₀_bad⟩, hβ_bad, fun δ hδ => hβ_min δ hδ⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨_, hβ'_bad, hβ'_min⟩ | ⟨hno, _⟩
      · rcases ord_trichotomy (isOrdinalM_mem hαord hβ'_bad.2.1) hβ_ord with h | h | h
        · exact (hβ_min β' h hβ'_bad).elim
        · exact h
        · exact (hβ'_min β h hβ_bad).elim
      · exact (hno ⟨γ₀, hγ₀_bad⟩).elim
    · refine ⟨emptyM M, Or.inr ⟨hex, rfl⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hex h).elim
      · rfl
  obtain ⟨f, hf_def, hf_spec⟩ := defFn1_of_unique hfR_def hfR_ex
  have h0κ : emptyM M ∈ₘ κ := hκ.2 _ mem_omegaM_zero
  have hf_val_lt : ∀ α : M, α ∈ₘ κ → f α ∈ₘ κ := fun α hακ => by
    rcases hf_spec α with ⟨_, ⟨_, hβα, _⟩, _⟩ | ⟨_, h0⟩
    · exact hκ.1.1.1 α hακ _ hβα
    · exact h0 ▸ h0κ
  let fM := mkFuncM κ hf_def
  have hfM_fn : IsFuncM fM κ κ := isFuncM_mkFuncM hf_def hf_val_lt
  have hreg : ∀ α : M, α ∈ₘ (κ \ₘ diagInterM κ A) → (fM ⬝ₘ α) ∈ₘ α := by
    intro α hα
    obtain ⟨hακ, hnotD⟩ := mem_sdiffM.mp hα
    rw [appM_mkFuncM hf_def hf_val_lt hακ]
    have hex : ∃ β : M, badPred α β := by
      by_contra hno; push Not at hno
      exact hnotD (mem_diagInterM.mpr ⟨hακ, fun β hβα => by
        by_contra hnm; exact hno β ⟨hακ, hβα, hnm⟩⟩)
    rcases hf_spec α with ⟨_, hbad, _⟩ | ⟨hno, _⟩
    · exact hbad.2.1
    · exact (hno hex).elim
  obtain ⟨γ, B, hγκ, hBU, hBsub, hBconst⟩ := normal_pressing_down hκ hU hC_in_U hfM_fn hreg
  have hAγU : (A ⬝ₘ γ) ∈ₘ U := appM_mem hA hγκ
  obtain ⟨α, hα⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 hBU hAγU)
  obtain ⟨hαB, hαAγ⟩ := mem_interM.mp hα
  have hαC : α ∈ₘ (κ \ₘ diagInterM κ A) := hBsub α hαB
  have hακ : α ∈ₘ κ := (mem_sdiffM.mp hαC).1
  have hfeq : f α = γ := by
    have h1 := hBconst α hαB
    rwa [appM_mkFuncM hf_def hf_val_lt hακ] at h1
  have hex : ∃ β : M, badPred α β := by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hαC).2 (mem_diagInterM.mpr ⟨hακ, fun β hβα => by
      by_contra hnm; exact hno β ⟨hακ, hβα, hnm⟩⟩)
  rcases hf_spec α with ⟨_, hbad, _⟩ | ⟨hno, _⟩
  · exact hbad.2.2 (hfeq.symm ▸ hαAγ)
  · exact (hno hex).elim

/-- Definability of `IsRegularCardM` inside `M ⊨ ZFC`. -/
lemma def1_isRegularCardM : Def1 M (IsRegularCardM (M := M)) := by
  have hinf : Def1 M (IsInfCardinalM (M := M)) :=
    def1_isCardinalM.and (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).imp Def2.mem.swap))
  have h5 : Definable M (fun xs : Fin 5 → M =>
      xs 4 ∈ₘ xs 1 → (xs 2 ⬝ₘ xs 4) ∈ₘ xs 3) := by
    have h6 : Definable M (fun xs : Fin 6 → M => (xs 2 ⬝ₘ xs 4) = xs 5 ∧ xs 5 ∈ₘ xs 3) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 5]) defFn2_appM)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 3]) Def2.mem))
    have hlt : Definable M (fun xs : Fin 5 → M => (xs 2 ⬝ₘ xs 4) ∈ₘ xs 3) :=
      (Definable.ex h6).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 2 ⬝ₘ xs 4, rfl, h⟩⟩
    exact (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := ![4, 1]) Def2.mem)).imp hlt
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 0 ∧ ∀ i : M, i ∈ₘ xs 1 → (xs 2 ⬝ₘ i) ∈ₘ xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
    ((Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  have h3 : Definable M (fun xs : Fin 3 → M =>
      (xs 1 ∈ₘ xs 0 ∧ IsFuncM (xs 2) (xs 1) (xs 0)) →
        ∃ δ : M, δ ∈ₘ xs 0 ∧ ∀ i : M, i ∈ₘ xs 1 → (xs 2 ⬝ₘ i) ∈ₘ δ) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 0]) Def2.mem)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1, 0]) def3_isFuncM))).imp
    ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  have hreg : Def1 M (fun κ => ∀ α f : M, α ∈ₘ κ → IsFuncM f α κ →
      ∃ δ : M, δ ∈ₘ κ ∧ ∀ i : M, i ∈ₘ α → (f ⬝ₘ i) ∈ₘ δ) :=
    (Definable.all (Definable.all h3)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h α f hα hf => h α f ⟨hα, hf⟩, fun h α f ⟨hα, hf⟩ => h α f hα hf⟩
  exact hinf.and hreg

/-- Definability of `IsStronglyInaccessibleM` inside `M ⊨ ZFC`. -/
lemma def1_isStronglyInaccessibleM : Def1 M (IsStronglyInaccessibleM (M := M)) := by
  have hsl : Def1 M (fun κ => ∀ μ : M, μ ∈ₘ κ → CardLtM (powersetM μ) κ) := by
    have h2 : Def2 M (fun κ μ => CardLtM (powersetM μ) κ) := by
      have h3 : Definable M (fun xs : Fin 3 → M => powersetM (xs 1) = xs 2 ∧ CardLtM (xs 2) (xs 0)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) defFn1_powersetM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0]) def2_cardLtM))
      exact (Definable.ex h3).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨p, hp, hlt⟩ => hp ▸ hlt, fun h => ⟨powersetM (xs 1), rfl, h⟩⟩
    exact Def1.all_of_def2 (Def2.mem.swap.imp h2)
  exact def1_isRegularCardM.and ((Def1.const_mem (omegaM M)).and hsl)

/-- For any normal ultrafilter `U` on `κ` and any `A ∈ₘ U`, the set of limit points of `A`
in `κ` belongs to `U`. -/
lemma lim_mem_normal {κ U A : M} (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U)
    (hA : A ∈ₘ U) :
    sepM κ (Def1.all_of_def2 (Def2.mem.swap.imp
      (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const A)).and
        ((Def3.of_def2_12 Def2.mem).and (Def3.of_def2_02 Def2.mem.swap)))))) ∈ₘ U := by
  -- For each `γ ∈ₘ κ`, let `nextA(γ)` be the least `β ∈ₘ A` with `γ ∈ₘ β`, and set `B(γ) := κ \ₘ succOrdM (nextA γ)`.
  let nxtPred : M → M → Prop := fun γ β => γ ∈ₘ κ ∧ β ∈ₘ A ∧ γ ∈ₘ β
  have hnxt_def : Def2 M nxtPred :=
    (Def2.of_def1_left (Def1.mem_const κ)).and ((Def2.of_def1_right (Def1.mem_const A)).and Def2.mem)
  let nxtR : M → M → Prop := fun γ β =>
    (∃ δ : M, nxtPred γ δ) ∧ (nxtPred γ β ∧ ∀ δ : M, δ ∈ₘ β → ¬ nxtPred γ δ) ∨
    (¬ ∃ δ : M, nxtPred γ δ) ∧ β = emptyM M
  have hnxtR_def : Def2 M nxtR := by
    have hex : Def1 M (fun γ => ∃ δ : M, nxtPred γ δ) := Def1.ex_of_def2 hnxt_def
    have hmin : Def2 M (fun γ β => ∀ δ : M, δ ∈ₘ β → ¬ nxtPred γ δ) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hnxt_def)).not)
    exact ((Def2.of_def1_left hex).and (hnxt_def.and hmin)).or
      ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
  have hnxtR_ex : ∀ γ : M, ∃! β : M, nxtR γ β := by
    intro γ
    by_cases hex : ∃ δ : M, nxtPred γ δ
    · obtain ⟨δ₀, hδ₀⟩ := hex
      obtain ⟨β, hβ_ord, hβ_p, hβ_min⟩ := ord_least (Def1.of_def2_left γ hnxt_def)
        ⟨δ₀, isOrdinalM_mem hκ.1.1 (hU.1.1 A hA δ₀ hδ₀.2.1), hδ₀⟩
      refine ⟨β, Or.inl ⟨⟨δ₀, hδ₀⟩, hβ_p, fun δ hδ => hβ_min δ hδ⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨_, hβ'_p, hβ'_min⟩ | ⟨hno, _⟩
      · rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (hU.1.1 A hA β' hβ'_p.2.1)) hβ_ord with h | h | h
        · exact (hβ_min β' h hβ'_p).elim
        · exact h
        · exact (hβ'_min β h hβ_p).elim
      · exact (hno ⟨δ₀, hδ₀⟩).elim
    · refine ⟨emptyM M, Or.inr ⟨hex, rfl⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hex h).elim
      · rfl
  obtain ⟨nxt, hnxt_fn_def, hnxt_spec⟩ := defFn1_of_unique hnxtR_def hnxtR_ex
  have hnxt_good : ∀ γ : M, γ ∈ₘ κ → nxt γ ∈ₘ A ∧ γ ∈ₘ nxt γ := fun γ hγκ => by
    have hex : ∃ δ : M, nxtPred γ δ := by
      obtain ⟨δ, hδ⟩ := nonempty_of_mem_U hU.1
        (inter_mem_U hκ hU.1 hA (tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hγκ)))
      obtain ⟨hδA, hδt⟩ := mem_interM.mp hδ
      have hnot : ¬ (δ ∈ₘ succOrdM γ) := (mem_sdiffM.mp hδt).2
      have hγδ : γ ∈ₘ δ := by
        rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hγκ) (isOrdinalM_mem hκ.1.1 (hU.1.1 A hA δ hδA)) with h | h | h
        · exact h
        · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
        · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
      exact ⟨δ, hγκ, hδA, hγδ⟩
    rcases hnxt_spec γ with ⟨_, h, _⟩ | ⟨hno, _⟩
    · exact h.2
    · exact (hno hex).elim
  let Bfn : M → M := fun γ => κ \ₘ succOrdM (nxt γ)
  have hBfn_def : DefFn1 M Bfn :=
    DefFn1.comp (DefFn1.comp hnxt_fn_def defFn1_succOrdM) (DefFn2.fix_left defFn2_sdiffM κ)
  have hBfn_U : ∀ γ : M, γ ∈ₘ κ → Bfn γ ∈ₘ U := fun γ hγκ =>
    tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ (hU.1.1 A hA _ (hnxt_good γ hγκ).1))
  let BM := mkFuncM κ hBfn_def
  have hBM_fn : IsFuncM BM κ U := isFuncM_mkFuncM hBfn_def hBfn_U
  refine mem_U_of_sub hU.1 (diagInter_mem_normal hκ hU hBM_fn) (sepM_sub _) fun α hα => ?_
  obtain ⟨hακ, hall⟩ := mem_diagInterM.mp hα
  rw [mem_sepM]; refine ⟨hακ, fun γ hγα => ?_⟩
  have hγκ : γ ∈ₘ κ := hκ.1.1.1 α hακ γ hγα
  have hαB : α ∈ₘ Bfn γ := by
    have h1 := hall γ hγα
    rwa [appM_mkFuncM hBfn_def hBfn_U hγκ] at h1
  have hnot : ¬ (α ∈ₘ succOrdM (nxt γ)) := (mem_sdiffM.mp hαB).2
  have hnxt_lt : nxt γ ∈ₘ α := by
    rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (hU.1.1 A hA _ (hnxt_good γ hγκ).1))
        (isOrdinalM_mem hκ.1.1 hακ) with h | h | h
    · exact h
    · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
    · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
  exact ⟨nxt γ, (hnxt_good γ hγκ).1, (hnxt_good γ hγκ).2, hnxt_lt⟩

/-- For any normal ultrafilter `U` on a measurable cardinal `κ`, the set of strongly
inaccessible cardinals `< κ` belongs to `U`. -/
theorem inacc_mem_normal {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) :
    sepM κ def1_isStronglyInaccessibleM ∈ₘ U := by
  have hκ_inacc : IsStronglyInaccessibleM κ :=
    measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  -- Part A: Strong-limit cardinals `> ωₘ` form a set in `U` (diagonal intersection of `κ \ₘ succ(succCard(card(𝒫(μ))))`).
  let Bsl : M → M := fun μ => κ \ₘ succOrdM (succCardM (cardM (powersetM μ)))
  have hBsl_def : DefFn1 M Bsl :=
    DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_powersetM defFn1_cardM) defFn1_succCardM) defFn1_succOrdM)
      (DefFn2.fix_left defFn2_sdiffM κ)
  have hBsl_U : ∀ μ : M, μ ∈ₘ κ → Bsl μ ∈ₘ U := fun μ hμ => by
    have hplt : CardLtM (powersetM μ) κ := hκ_inacc.2.2 μ hμ
    have hc_card : IsCardinalM (cardM (powersetM μ)) := cardM_isCardinal (powersetM μ)
    have hsc := succCardM_spec hc_card
    have hc_lt_κ : cardM (powersetM μ) ∈ₘ κ := by
      rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hplt
    have hs_le : succCardM (cardM (powersetM μ)) ⊆ₘ κ := by
      rcases ord_trichotomy hsc.1.1 hκ.1.1 with h | h | h
      · exact hκ.1.1.1 _ h
      · rw [h]; exact subM_refl _
      · exfalso
        have hsub := hsc.2.2.2 κ h hκ.1
        exact mem_irreflM _ (hsub _ hc_lt_κ)
    have hs_lt : succCardM (cardM (powersetM μ)) ∈ₘ κ := by
      rcases (ord_sub_iff hsc.1.1 hκ.1.1).mp hs_le with h | h
      · exact h
      · exfalso
        have hPP_lt : CardLtM (powersetM (cardM (powersetM μ))) κ := hκ_inacc.2.2 _ hc_lt_κ
        have hcant : cardM (powersetM μ) ∈ₘ cardM (powersetM (cardM (powersetM μ))) := by
          have h1 : cardM (cardM (powersetM μ)) ∈ₘ cardM (powersetM (cardM (powersetM μ))) :=
            cardM_lt_iff.mpr (cardLtM_powerset (cardM (powersetM μ)))
          rwa [cardM_eq_self hc_card] at h1
        have h3 : cardM (powersetM (cardM (powersetM μ))) ∈ₘ κ := by
          rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hPP_lt
        have hsub := hsc.2.2.2 _ (h.symm ▸ h3) (cardM_isCardinal _)
        exact mem_irreflM _ (hsub _ hcant)
    exact tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hs_lt)
  let BM := mkFuncM κ hBsl_def
  have hBM_fn : IsFuncM BM κ U := isFuncM_mkFuncM hBsl_def hBsl_U
  let SL := diagInterM κ BM ∩ₘ (κ \ₘ succOrdM (omegaM M))
  have hSL_U : SL ∈ₘ U :=
    inter_mem_U hκ hU.1 (diagInter_mem_normal hκ hU hBM_fn)
      (tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hωκ))
  have hSL_props : ∀ α : M, α ∈ₘ SL →
      α ∈ₘ κ ∧ IsCardinalM α ∧ omegaM M ∈ₘ α ∧ ∀ μ : M, μ ∈ₘ α → CardLtM (powersetM μ) α := by
    intro α hα
    obtain ⟨hαD, hαω⟩ := mem_interM.mp hα
    obtain ⟨hακ, hall⟩ := mem_diagInterM.mp hαD
    have hαord : IsOrdinalM α := isOrdinalM_mem hκ.1.1 hακ
    have hω_lt_α : omegaM M ∈ₘ α := by
      have hnot : ¬ (α ∈ₘ succOrdM (omegaM M)) := (mem_sdiffM.mp hαω).2
      rcases ord_trichotomy omegaM_isOrdinal hαord with h | h | h
      · exact h
      · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
      · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
    have hsc_lt : ∀ μ : M, μ ∈ₘ α → succCardM (cardM (powersetM μ)) ∈ₘ α := fun μ hμα => by
      have hμκ : μ ∈ₘ κ := hκ.1.1.1 α hακ μ hμα
      have h1 : α ∈ₘ Bsl μ := by
        have h := hall μ hμα
        rwa [appM_mkFuncM hBsl_def hBsl_U hμκ] at h
      have hnot : ¬ (α ∈ₘ succOrdM (succCardM (cardM (powersetM μ)))) := (mem_sdiffM.mp h1).2
      have hsc := succCardM_spec (cardM_isCardinal (powersetM μ))
      rcases ord_trichotomy hsc.1.1 hαord with h | h | h
      · exact h
      · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
      · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
    have hαcard : IsCardinalM α := by
      refine ⟨hαord, fun μ hμα heq => ?_⟩
      have hs_lt : succCardM (cardM (powersetM μ)) ∈ₘ α := hsc_lt μ hμα
      have hsc := succCardM_spec (cardM_isCardinal (powersetM μ))
      have hle1 : CardLeM (succCardM (cardM (powersetM μ))) α := cardLeM_of_subM (hαord.1 _ hs_lt)
      have hle2 : CardLeM (succCardM (cardM (powersetM μ))) μ := cardLeM_trans hle1 (cardLeM_of_cardEqM (cardEqM_symm heq))
      have hlt1 : CardLtM μ (powersetM μ) := cardLtM_powerset μ
      have hle_p : CardLeM (powersetM μ) (succCardM (cardM (powersetM μ))) :=
        cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq (powersetM μ))))
          (cardLeM_of_subM (hsc.1.1.1 _ hsc.2.2.1))
      have hle3 : CardLeM (powersetM μ) μ := cardLeM_trans hle_p hle2
      exact hlt1.2 (cardLeM_antisymm hlt1.1 hle3)
    refine ⟨hακ, hαcard, hω_lt_α, fun μ hμα => ?_⟩
    have hs_lt : succCardM (cardM (powersetM μ)) ∈ₘ α := hsc_lt μ hμα
    have hsc := succCardM_spec (cardM_isCardinal (powersetM μ))
    have hlt_α : cardM (powersetM μ) ∈ₘ α := hαord.1 _ hs_lt _ hsc.2.2.1
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hαcard]; exact hlt_α)
  -- Part B: Regularity holds on a `U`-measure-1 set!
  by_contra hnot_inacc
  let InaccSet := sepM κ def1_isStronglyInaccessibleM
  have hSing_U : (SL ∩ₘ (κ \ₘ InaccSet)) ∈ₘ U :=
    inter_mem_U hκ hU.1 hSL_U ((hU.1.2.2.2.2.1 InaccSet (sepM_sub _)).resolve_left hnot_inacc)
  let Sing := SL ∩ₘ (κ \ₘ InaccSet)
  have hSing_unb : ∀ α : M, α ∈ₘ Sing →
      ∃ β f : M, β ∈ₘ α ∧ IsFuncM f β α ∧ ∀ δ : M, δ ∈ₘ α → ∃ i : M, i ∈ₘ β ∧ ¬ ((f ⬝ₘ i) ∈ₘ δ) := by
    intro α hα
    obtain ⟨hαSL, hαNot⟩ := mem_interM.mp hα
    obtain ⟨hακ, hαcard, hωα, hαsl⟩ := hSL_props α hαSL
    have hnotReg : ¬ IsRegularCardM α := fun hreg =>
      (mem_sdiffM.mp hαNot).2 ((mem_sepM _).mpr ⟨hακ, hreg, hωα, hαsl⟩)
    have hinfα : IsInfCardinalM α := ⟨hαcard, hαcard.1.1 _ hωα⟩
    by_contra hall; push Not at hall
    exact hnotReg ⟨hinfα, fun β f hβα hf => by
      obtain ⟨δ, hδα, hbd⟩ := hall β f hβα hf
      exact ⟨δ, hδα, hbd⟩⟩
  -- Define `cfPred α β ↔ α ∈ₘ Sing ∧ β ∈ₘ α ∧ ∃ f ∈ₘ funsM β α, f unbounded in α`:
  have hunb_fn_def : Def3 M (fun α β f =>
      IsFuncM f β α ∧ ∀ δ : M, δ ∈ₘ α → ∃ i : M, i ∈ₘ β ∧ ¬ ((f ⬝ₘ i) ∈ₘ δ)) := by
    have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ xs 1 ∧ ¬ ((xs 2 ⬝ₘ xs 4) ∈ₘ xs 3)) := by
      have h6 : Definable M (fun xs : Fin 6 → M => (xs 2 ⬝ₘ xs 4) = xs 5 ∧ xs 5 ∈ₘ xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 5]) defFn2_appM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 3]) Def2.mem))
      have hlt : Definable M (fun xs : Fin 5 → M => (xs 2 ⬝ₘ xs 4) ∈ₘ xs 3) :=
        (Definable.ex h6).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 2 ⬝ₘ xs 4, rfl, h⟩⟩
      exact (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![4, 1]) Def2.mem)).and hlt.not
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 0 → ∃ i : M, i ∈ₘ xs 1 ∧ ¬ ((xs 2 ⬝ₘ i) ∈ₘ xs 3)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
      ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1, 0]) def3_isFuncM)).and
      ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  let cfPred : M → M → Prop := fun α β =>
    α ∈ₘ Sing ∧ β ∈ₘ α ∧ ∃ f : M, IsFuncM f β α ∧ ∀ δ : M, δ ∈ₘ α → ∃ i : M, i ∈ₘ β ∧ ¬ ((f ⬝ₘ i) ∈ₘ δ)
  have hcfPred_def : Def2 M cfPred :=
    (Def2.of_def1_left (Def1.mem_const Sing)).and
      (Def2.mem.swap.and (Def2.ex_of_def3 hunb_fn_def))
  let cfR : M → M → Prop := fun α β =>
    (∃ γ : M, cfPred α γ) ∧ (cfPred α β ∧ ∀ δ : M, δ ∈ₘ β → ¬ cfPred α δ) ∨
    (¬ ∃ γ : M, cfPred α γ) ∧ β = emptyM M
  have hcfR_def : Def2 M cfR := by
    have hex : Def1 M (fun α => ∃ γ : M, cfPred α γ) := Def1.ex_of_def2 hcfPred_def
    have hmin : Def2 M (fun α β => ∀ δ : M, δ ∈ₘ β → ¬ cfPred α δ) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hcfPred_def)).not)
    exact ((Def2.of_def1_left hex).and (hcfPred_def.and hmin)).or
      ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
  have hcfR_ex : ∀ α : M, ∃! β : M, cfR α β := by
    intro α
    by_cases hex : ∃ γ : M, cfPred α γ
    · obtain ⟨γ₀, hγ₀⟩ := hex
      have hακ : α ∈ₘ κ := (hSL_props α (mem_interM.mp hγ₀.1).1).1
      have hαord : IsOrdinalM α := isOrdinalM_mem hκ.1.1 hακ
      obtain ⟨β, hβ_ord, hβ_p, hβ_min⟩ := ord_least (Def1.of_def2_left α hcfPred_def)
        ⟨γ₀, isOrdinalM_mem hαord hγ₀.2.1, hγ₀⟩
      refine ⟨β, Or.inl ⟨⟨γ₀, hγ₀⟩, hβ_p, fun δ hδ => hβ_min δ hδ⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨_, hβ'_p, hβ'_min⟩ | ⟨hno, _⟩
      · rcases ord_trichotomy (isOrdinalM_mem hαord hβ'_p.2.1) hβ_ord with h | h | h
        · exact (hβ_min β' h hβ'_p).elim
        · exact h
        · exact (hβ'_min β h hβ_p).elim
      · exact (hno ⟨γ₀, hγ₀⟩).elim
    · refine ⟨emptyM M, Or.inr ⟨hex, rfl⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hex h).elim
      · rfl
  obtain ⟨cfFn, hcfFn_def, hcfFn_spec⟩ := defFn1_of_unique hcfR_def hcfR_ex
  have h0κ : emptyM M ∈ₘ κ := hκ.2 _ mem_omegaM_zero
  have hcfFn_lt : ∀ α : M, α ∈ₘ κ → cfFn α ∈ₘ κ := fun α hακ => by
    rcases hcfFn_spec α with ⟨_, ⟨_, hβα, _⟩, _⟩ | ⟨_, h0⟩
    · exact hκ.1.1.1 α hακ _ hβα
    · exact h0 ▸ h0κ
  let cfM := mkFuncM κ hcfFn_def
  have hcfM_fn : IsFuncM cfM κ κ := isFuncM_mkFuncM hcfFn_def hcfFn_lt
  have hcfM_reg : ∀ α : M, α ∈ₘ Sing → (cfM ⬝ₘ α) ∈ₘ α := fun α hα => by
    have hακ : α ∈ₘ κ := (hSL_props α (mem_interM.mp hα).1).1
    rw [appM_mkFuncM hcfFn_def hcfFn_lt hακ]
    obtain ⟨β, f, hβα, hf, hunb⟩ := hSing_unb α hα
    rcases hcfFn_spec α with ⟨_, h, _⟩ | ⟨hno, _⟩
    · exact h.2.1
    · exact (hno ⟨β, hα, hβα, f, hf, hunb⟩).elim
  -- Press down `cfM` on `Sing ∈ₘ U` to a constant `β₀ ∈ₘ κ` on `S₁ ⊆ₘ Sing` (`S₁ ∈ₘ U`)!
  obtain ⟨β₀, S₁, hβ₀κ, hS₁_U, hS₁_sub, hS₁_const⟩ := normal_pressing_down hκ hU hSing_U hcfM_fn hcfM_reg
  -- For each `α ∈ₘ S₁`, the set `W(α) := {f ∈ₘ funsM β₀ α | f unbounded in α}` is nonempty.
  -- Choose `f_α ∈ₘ W(α)` uniformly via `choiceM`!
  let Wfn : M → M := fun α =>
    sepM (funsM β₀ α) (def1_of_def3_01 α β₀ hunb_fn_def)
  have hW_def : DefFn1 M Wfn := by
    have h3 : Def3 M (fun α W f => f ∈ₘ W ↔ f ∈ₘ funsM β₀ α ∧
        IsFuncM f β₀ α ∧ ∀ δ : M, δ ∈ₘ α → ∃ i : M, i ∈ₘ β₀ ∧ ¬ ((f ⬝ₘ i) ∈ₘ δ)) := by
      have hfm : Def3 M (fun α _ f => f ∈ₘ funsM β₀ α) := by
        have h4 : Definable M (fun xs : Fin 4 → M => funsM β₀ (xs 0) = xs 3 ∧ xs 2 ∈ₘ xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![0, 3]) (DefFn2.fix_left defFn2_funsM β₀))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem))
        exact (Definable.ex h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨F, hF, hm⟩ => hF ▸ hm, fun h => ⟨funsM β₀ (xs 0), rfl, h⟩⟩
      have hunb2 : Def3 M (fun α _ f => IsFuncM f β₀ α ∧ ∀ δ : M, δ ∈ₘ α → ∃ i : M, i ∈ₘ β₀ ∧ ¬ ((f ⬝ₘ i) ∈ₘ δ)) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            xs 3 = β₀ ∧ IsFuncM (xs 2) (xs 3) (xs 0) ∧
              ∀ δ : M, δ ∈ₘ xs 0 → ∃ i : M, i ∈ₘ xs 3 ∧ ¬ ((xs 2 ⬝ₘ i) ∈ₘ δ)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.eq_const β₀))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 2]) hunb_fn_def))
        exact (Definable.ex h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨b, hb, h⟩ => hb ▸ h, fun h => ⟨β₀, rfl, h⟩⟩
      exact (Def3.of_def2_12 Def2.mem.swap).iff (hfm.and hunb2)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun α W =>
      ⟨fun h => extM fun f => (mem_sepM _).trans (h f).symm,
       fun h f => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def S₁
  have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ f : M, f ∈ₘ W := by
    intro W hW
    rcases (hWfam_mem W).mp hW with ⟨α, hαS₁, rfl⟩
    have hαSing : α ∈ₘ Sing := hS₁_sub α hαS₁
    have hακ : α ∈ₘ κ := (hSL_props α (mem_interM.mp hαSing).1).1
    have hcf_eq : cfFn α = β₀ := by
      have h1 := hS₁_const α hαS₁
      rwa [appM_mkFuncM hcfFn_def hcfFn_lt hακ] at h1
    obtain ⟨β, f, hβα, hf, hunb⟩ := hSing_unb α hαSing
    rcases hcfFn_spec α with ⟨_, ⟨_, _, f', hf', hunb'⟩, _⟩ | ⟨hno, _⟩
    · rw [hcf_eq] at hf' hunb'
      exact ⟨f', (mem_sepM _).mpr ⟨mem_funsM.mpr hf', hf', hunb'⟩⟩
    · exact (hno ⟨β, hαSing, hβα, f, hf, hunb⟩).elim
  obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
  let pickF : M → M := fun α => ch ⬝ₘ Wfn α
  have hpickF_def : DefFn1 M pickF := DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)
  have hpickF_good : ∀ α : M, α ∈ₘ S₁ →
      IsFuncM (pickF α) β₀ α ∧ ∀ δ : M, δ ∈ₘ α → ∃ i : M, i ∈ₘ β₀ ∧ ¬ (((pickF α) ⬝ₘ i) ∈ₘ δ) :=
    fun α hα => ((mem_sepM _).mp (hch_mem (Wfn α) ((hWfam_mem _).mpr ⟨α, hα, rfl⟩))).2
  -- Now for each `i ∈ₘ β₀`, `α ↦ (pickF α) ⬝ₘ i` is regressive on `S₁`, so it is constant = `γ_i` on a set `B_i ∈ₘ U`!
  -- Define `valR i γ ↔ i ∈ₘ β₀ ∧ {α ∈ₘ S₁ | (pickF α) ⬝ₘ i = γ} ∈ₘ U` (unique since `U` is a proper filter!).
  have hfib_def : Def3 M (fun i γ B => ∀ α : M, α ∈ₘ B ↔ α ∈ₘ S₁ ∧ ((pickF α) ⬝ₘ i) = γ) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ S₁ ∧ ((pickF (xs 3)) ⬝ₘ xs 0) = xs 1) := by
      have heq : Definable M (fun xs : Fin 4 → M => ((pickF (xs 3)) ⬝ₘ xs 0) = xs 1) := by
        have h5 : Definable M (fun xs : Fin 5 → M => pickF (xs 3) = xs 4 ∧ (xs 4 ⬝ₘ xs 0) = xs 1) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) hpickF_def)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0, 1]) defFn2_appM))
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨f, hf, ha⟩ => hf ▸ ha, fun h => ⟨pickF (xs 3), rfl, h⟩⟩
      exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const S₁))).and heq)
    exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  let valR : M → M → Prop := fun i γ =>
    (i ∈ₘ β₀ ∧ γ ∈ₘ κ ∧ ∃ B : M, B ∈ₘ U ∧ ∀ α : M, α ∈ₘ B ↔ α ∈ₘ S₁ ∧ ((pickF α) ⬝ₘ i) = γ) ∨
    (¬ (i ∈ₘ β₀) ∧ γ = emptyM M)
  have hvalR_def : Def2 M valR :=
    ((Def2.of_def1_left (Def1.mem_const β₀)).and
      ((Def2.of_def1_right (Def1.mem_const κ)).and
        (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const U)).and hfib_def)))).or
    ((Def2.of_def1_left (Def1.mem_const β₀).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
  have hvalR_ex : ∀ i : M, ∃! γ : M, valR i γ := by
    intro i
    by_cases hi : i ∈ₘ β₀
    · -- Press down `g_i(α) := if α ∈ₘ S₁ then (pickF α) ⬝ₘ i else 0`!
      let giFn : M → M := fun α => open Classical in if α ∈ₘ S₁ then (pickF α) ⬝ₘ i else emptyM M
      have hgi_def : DefFn1 M giFn := by
        have happ : DefFn1 M (fun α => (pickF α) ⬝ₘ i) :=
          DefFn1.comp hpickF_def (DefFn2.fix_right defFn2_appM i)
        refine (((Def2.of_def1_left (Def1.mem_const S₁)).and happ).or
          ((Def2.of_def1_left (Def1.mem_const S₁).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α v => ?_
        dsimp only [giFn]
        by_cases h : α ∈ₘ S₁
        · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
        · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
      have hgi_lt : ∀ α : M, α ∈ₘ κ → giFn α ∈ₘ κ := fun α hακ => by
        dsimp only [giFn]; split_ifs with h
        · exact hκ.1.1.1 α hακ _ (appM_mem (hpickF_good α h).1 hi)
        · exact h0κ
      let giM := mkFuncM κ hgi_def
      have hgiM_fn : IsFuncM giM κ κ := isFuncM_mkFuncM hgi_def hgi_lt
      have hgiM_reg : ∀ α : M, α ∈ₘ S₁ → (giM ⬝ₘ α) ∈ₘ α := fun α hα => by
        rw [appM_mkFuncM hgi_def hgi_lt (hU.1.1 S₁ hS₁_U α hα)]
        dsimp only [giFn]; simp only [hα, ↓reduceIte]
        exact appM_mem (hpickF_good α hα).1 hi
      obtain ⟨γ, B, hγκ, hBU, hBsub, hBconst⟩ := normal_pressing_down hκ hU hS₁_U hgiM_fn hgiM_reg
      have hP : Def1 M (fun α => ((pickF α) ⬝ₘ i) = γ) :=
        Def1.comp_fn (DefFn1.comp hpickF_def (DefFn2.fix_right defFn2_appM i)) (Def1.eq_const γ)
      obtain ⟨B', hB'spec⟩ := sep_exists hP S₁
      have hB'U : B' ∈ₘ U := mem_U_of_sub hU.1 hBU
        (fun α hα => hU.1.1 S₁ hS₁_U α ((hB'spec α).mp hα).1) fun α hα => by
          have hαS₁ := hBsub α hα
          have h1 := hBconst α hα
          rw [appM_mkFuncM hgi_def hgi_lt (hU.1.1 S₁ hS₁_U α hαS₁)] at h1
          dsimp only [giFn] at h1; simp only [hαS₁, ↓reduceIte] at h1
          exact (hB'spec α).mpr ⟨hαS₁, h1⟩
      refine ⟨γ, Or.inl ⟨hi, hγκ, B', hB'U, hB'spec⟩, fun γ' hγ' => ?_⟩
      rcases hγ' with ⟨_, _, B₂, hB₂U, hB₂spec⟩ | ⟨hno, _⟩
      · obtain ⟨α, hα⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 hB'U hB₂U)
        obtain ⟨h1, h2⟩ := mem_interM.mp hα
        exact ((hB₂spec α).mp h2).2.symm.trans ((hB'spec α).mp h1).2
      · exact (hno hi).elim
    · refine ⟨emptyM M, Or.inr ⟨hi, rfl⟩, fun γ' hγ' => ?_⟩
      rcases hγ' with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hi h).elim
      · rfl
  obtain ⟨γfn, hγfn_def, hγfn_spec⟩ := defFn1_of_unique hvalR_def hvalR_ex
  have hγfn_lt : ∀ i : M, i ∈ₘ β₀ → γfn i ∈ₘ κ := fun i hi => by
    rcases hγfn_spec i with ⟨_, hlt, _⟩ | ⟨hno, _⟩
    · exact hlt
    · exact (hno hi).elim
  -- Bound `{γfn i | i ∈ₘ β₀}` strictly below `κ` using regularity of `κ`!
  let γM := mkFuncM β₀ hγfn_def
  have hγM_fn : IsFuncM γM β₀ κ := isFuncM_mkFuncM hγfn_def hγfn_lt
  obtain ⟨δ0, hδ0κ, hδ0bd⟩ := hκ_inacc.1.2 β₀ γM hβ₀κ hγM_fn
  let BfibR : M → M → Prop := fun i B =>
    ∀ α : M, α ∈ₘ B ↔ α ∈ₘ S₁ ∧ ((pickF α) ⬝ₘ i) = γfn i
  have hBfibR_def : Def2 M BfibR := by
    have h3 : Def3 M (fun i B g => γfn i = g ∧ ∀ α : M, α ∈ₘ B ↔ α ∈ₘ S₁ ∧ ((pickF α) ⬝ₘ i) = g) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hγfn_def)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 1]) hfib_def))
    exact (Def2.ex_of_def3 h3).iff_of_equiv fun i B =>
      ⟨fun ⟨g, hg, hall⟩ => fun α => by rw [hg]; exact hall α,
       fun h => ⟨γfn i, rfl, h⟩⟩
  have hBfibR_ex : ∀ i : M, ∃! B : M, BfibR i B := fun i => by
    have hP : Def1 M (fun α => ((pickF α) ⬝ₘ i) = γfn i) :=
      Def1.comp_fn (DefFn1.comp hpickF_def (DefFn2.fix_right defFn2_appM i)) (Def1.eq_const (γfn i))
    obtain ⟨B, hB⟩ := sep_exists hP S₁
    exact ⟨B, hB, fun B' hB' => extM fun α => (hB' α).trans (hB α).symm⟩
  obtain ⟨Bfib, hBfib_def, hBfib_spec⟩ := defFn1_of_unique hBfibR_def hBfibR_ex
  obtain ⟨Bcol, hBcol_mem⟩ := image_exists hBfib_def β₀
  have hBcol_U : Bcol ⊆ₘ U := fun B hB => by
    rcases (hBcol_mem B).mp hB with ⟨i, hi, rfl⟩
    rcases hγfn_spec i with ⟨_, _, B', hB'U, hB'spec⟩ | ⟨hno, _⟩
    · have heq : Bfib i = B' := extM fun α => (hBfib_spec i α).trans (hB'spec α).symm
      exact heq ▸ hB'U
    · exact (hno hi).elim
  have hBcol_lt : CardLtM Bcol κ :=
    cardLtM_of_le_cardLtM hκ (cardLeM_imageM hBfib_def hBcol_mem) (cardLtM_of_mem_cardinal hκ hβ₀κ)
  have hGood_U : (S₁ ∩ₘ (κ \ₘ succOrdM δ0) ∩ₘ sInterM κ Bcol) ∈ₘ U :=
    inter_mem_U hκ hU.1
      (inter_mem_U hκ hU.1 hS₁_U (tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hδ0κ)))
      (sInter_mem_U hU.1 hBcol_U hBcol_lt)
  obtain ⟨α, hα⟩ := nonempty_of_mem_U hU.1 hGood_U
  obtain ⟨hα12, hαI⟩ := mem_interM.mp hα
  obtain ⟨hαS₁, hαt⟩ := mem_interM.mp hα12
  have hακ : α ∈ₘ κ := hU.1.1 S₁ hS₁_U α hαS₁
  have hδ0_lt_α : δ0 ∈ₘ α := by
    have hnot : ¬ (α ∈ₘ succOrdM δ0) := (mem_sdiffM.mp hαt).2
    rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hδ0κ) (isOrdinalM_mem hκ.1.1 hακ) with h | h | h
    · exact h
    · exact (hnot (mem_succOrdM.mpr (Or.inl h.symm))).elim
    · exact (hnot (mem_succOrdM.mpr (Or.inr h))).elim
  obtain ⟨i, hi, hnot_lt⟩ := (hpickF_good α hαS₁).2 δ0 hδ0_lt_α
  have hαBi : α ∈ₘ Bfib i := (mem_sInterM.mp hαI).2 (Bfib i) ((hBcol_mem _).mpr ⟨i, hi, rfl⟩)
  have heq_val : ((pickF α) ⬝ₘ i) = γfn i := ((hBfib_spec i α).mp hαBi).2
  have hlt_δ0 : γfn i ∈ₘ δ0 := by
    have h := hδ0bd i hi
    rwa [appM_mkFuncM hγfn_def hγfn_lt hi] at h
  exact hnot_lt (heq_val.symm ▸ hlt_δ0)

/-! ### 3. Rowbottom's Theorem on a Normal Ultrafilter -/

/-- `IsStrictIncSeqM n A t`: `t` is a strictly `∈ₘ`-increasing function from `n` into `A`. -/
def IsStrictIncSeqM (n A t : M) : Prop :=
  IsFuncM t n A ∧ ∀ i j : M, i ∈ₘ n → j ∈ₘ n → i ∈ₘ j → (t ⬝ₘ i) ∈ₘ (t ⬝ₘ j)

lemma def3_isStrictIncSeqM : Def3 M (IsStrictIncSeqM (M := M)) := by
  have h5 : Definable M (fun xs : Fin 5 → M =>
      ((xs 3 ∈ₘ xs 0 ∧ xs 4 ∈ₘ xs 0) ∧ xs 3 ∈ₘ xs 4) → (xs 2 ⬝ₘ xs 3) ∈ₘ (xs 2 ⬝ₘ xs 4)) := by
    have h7 : Definable M (fun xs : Fin 7 → M =>
        ((xs 2 ⬝ₘ xs 3) = xs 5 ∧ (xs 2 ⬝ₘ xs 4) = xs 6) ∧ xs 5 ∈ₘ xs 6) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 5]) defFn2_appM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 6]) defFn2_appM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 6]) Def2.mem))
    have hlt : Definable M (fun xs : Fin 5 → M => (xs 2 ⬝ₘ xs 3) ∈ₘ (xs 2 ⬝ₘ xs 4)) :=
      (Definable.ex (Definable.ex h7)).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, w, ⟨hv, hw⟩, hm⟩ => hv ▸ hw ▸ hm,
               fun h => ⟨xs 2 ⬝ₘ xs 3, xs 2 ⬝ₘ xs 4, ⟨rfl, rfl⟩, h⟩⟩
    exact (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))).imp hlt
  have hinc : Def3 M (fun n _ t => ∀ i j : M, i ∈ₘ n → j ∈ₘ n → i ∈ₘ j → (t ⬝ₘ i) ∈ₘ (t ⬝ₘ j)) :=
    (Definable.all (Definable.all h5)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h i j hi hj hij => h i j ⟨⟨hi, hj⟩, hij⟩,
             fun h i j ⟨⟨hi, hj⟩, hij⟩ => h i j hi hj hij⟩
  exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0, 1]) def3_isFuncM)).and hinc

/-- `incTuplesM n A`: the set of strictly increasing functions `t : n → A`. -/
noncomputable def incTuplesM (n A : M) : M :=
  sepM (funsM n A) (def1_of_def3_01 n A def3_isStrictIncSeqM)

@[simp]
lemma mem_incTuplesM {n A t : M} :
    t ∈ₘ incTuplesM n A ↔ IsStrictIncSeqM n A t := by
  rw [incTuplesM, mem_sepM, mem_funsM]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma defFn2_incTuplesM : DefFn2 M (incTuplesM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 ↔ IsStrictIncSeqM (xs 0) (xs 1) (xs 3)) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 3]) def3_isStrictIncSeqM))
  exact (Definable.all h4).iff_of_equiv fun xs => by
    simp [Fin.snoc]
    constructor
    · intro h; apply extM; intro t; rw [mem_incTuplesM]; exact (h t).symm
    · intro h t; change t ∈ₘ xs 2 ↔ _; rw [← h, mem_incTuplesM]

/-- Prepending `α` at index `0` to a function `t` on `m ∈ₘ ωₘ`, shifting each `(j, v) ∈ₘ t`
to `(succOrdM j, v)`. -/
noncomputable def consSeqM (α t : M) : M :=
  insertM (opairM (emptyM M) α)
    (imageM t (defFn1_comp_pair (DefFn1.comp defFn1_fstM defFn1_succOrdM) defFn1_sndM defFn2_opairM))

lemma defFn2_consSeqM : DefFn2 M (consSeqM (M := M)) := by
  have hshift : DefFn1 M (fun p => opairM (succOrdM (fstM p)) (sndM p)) :=
    defFn1_comp_pair (DefFn1.comp defFn1_fstM defFn1_succOrdM) defFn1_sndM defFn2_opairM
  have himg_def : DefFn1 M (fun t => imageM t hshift) := by
    have h3 : Def3 M (fun t S y => y ∈ₘ S ↔ ∃ p : M, p ∈ₘ t ∧ opairM (succOrdM (fstM p)) (sndM p) = y) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ xs 0 ∧ opairM (succOrdM (fstM (xs 3))) (sndM (xs 3)) = xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) hshift))
      exact (Def3.of_def2_12 Def2.mem.swap).iff
        ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun t S =>
      ⟨fun h => extM fun y => (mem_imageM hshift).trans (h y).symm,
       fun h y => by rw [← h]; exact mem_imageM hshift⟩
  have h5 : Definable M (fun xs : Fin 5 → M =>
      (opairM (emptyM M) (xs 0) = xs 3 ∧ imageM (xs 1) hshift = xs 4) ∧ insertM (xs 3) (xs 4) = xs 2) :=
    ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![0, 3]) (DefFn2.fix_left defFn2_opairM (emptyM M)))).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![1, 4]) himg_def))).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := ![3, 4, 2]) defFn2_insertM))
  have h4 : Definable M (fun xs : Fin 4 → M =>
      ∃ b : M, (opairM (emptyM M) (xs 0) = xs 3 ∧ imageM (xs 1) hshift = b) ∧ insertM (xs 3) b = xs 2) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    simp [Fin.snoc]; rfl

lemma consSeqM_isFuncM {m A α t : M} (hm : m ∈ₘ omegaM M) (hα : α ∈ₘ A) (ht : IsFuncM t m A) :
    IsFuncM (consSeqM α t) (succOrdM m) A := by
  have h0m : emptyM M ∈ₘ succOrdM m := by
    rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
    · exact mem_succOrdM.mpr (Or.inr h)
    · exact mem_succOrdM.mpr (Or.inl h)
    · exact (notMem_emptyM _ h).elim
  have hsub : consSeqM α t ⊆ₘ (succOrdM m ×ₘ A) := by
    intro z hz
    rcases mem_insertM.mp (show z ∈ₘ insertM _ _ from hz) with rfl | himg
    · exact mem_prodM.mpr ⟨emptyM M, h0m, α, hα, rfl⟩
    · rcases (mem_imageM _).mp himg with ⟨p, hpt, rfl⟩
      rcases mem_prodM.mp (ht.1 p hpt) with ⟨j, hjm, v, hvA, rfl⟩
      rw [fstM_opairM, sndM_opairM]
      have hsj : succOrdM j ∈ₘ succOrdM m := by
        have hjm_ord : IsOrdinalM j := isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hjm
        rcases ord_trichotomy (isOrdinalM_succ hjm_ord) (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
        · exact mem_succOrdM.mpr (Or.inr h)
        · exact mem_succOrdM.mpr (Or.inl h)
        · rcases mem_succOrdM.mp h with heq | hlt
          · exact (mem_irreflM _ (heq ▸ hjm)).elim
          · exact (mem_asymmM hlt hjm).elim
      exact mem_prodM.mpr ⟨succOrdM j, hsj, v, hvA, rfl⟩
  refine ⟨hsub, fun i hi => ?_⟩
  by_cases hi0 : i = emptyM M
  · subst hi0
    refine ⟨α, hα, show opairM (emptyM M) α ∈ₘ insertM _ _ from mem_insertM.mpr (Or.inl rfl), fun v' hv' => ?_⟩
    rcases mem_insertM.mp (show opairM (emptyM M) v' ∈ₘ insertM _ _ from hv') with heq | himg
    · exact (opairM_inj heq).2
    · rcases (mem_imageM _).mp himg with ⟨p, _, heq⟩
      exact (notMem_emptyM _ ((opairM_inj heq).1 ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
  · have hi_om : i ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i hi
    obtain ⟨j, _, rfl⟩ := (omegaM_eq_zero_or_succ hi_om).resolve_left hi0
    have hjm : j ∈ₘ m := by
      rcases mem_succOrdM.mp hi with heq | hlt
      · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
      · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt j (mem_succOrdM.mpr (Or.inl rfl))
    obtain ⟨v, hvA, hjvt, huniq⟩ := ht.2 j hjm
    refine ⟨v, hvA, show opairM (succOrdM j) v ∈ₘ insertM _ _ from
      mem_insertM.mpr (Or.inr ((mem_imageM _).mpr ⟨opairM j v, hjvt, by rw [fstM_opairM, sndM_opairM]⟩)), fun v' hv' => ?_⟩
    rcases mem_insertM.mp (show opairM (succOrdM j) v' ∈ₘ insertM _ _ from hv') with heq | himg
    · exact (notMem_emptyM _ ((opairM_inj heq).1.symm ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    · rcases (mem_imageM _).mp himg with ⟨p, hpt, heq⟩
      rcases mem_prodM.mp (ht.1 p hpt) with ⟨j', hj', v'', _, rfl⟩
      rw [fstM_opairM, sndM_opairM] at heq
      obtain ⟨hsj_eq, hv_eq⟩ := opairM_inj heq
      have hjj' : j' = j := succOrdM_inj (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hj')
        (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hjm) hsj_eq
      exact hv_eq ▸ huniq v'' (hjj' ▸ hpt)

lemma appM_consSeqM_zero {m A α t : M} (hm : m ∈ₘ omegaM M) (hα : α ∈ₘ A) (ht : IsFuncM t m A) :
    (consSeqM α t ⬝ₘ emptyM M) = α :=
  appM_eq_of_mem (consSeqM_isFuncM hm hα ht) (show opairM (emptyM M) α ∈ₘ insertM _ _ from mem_insertM.mpr (Or.inl rfl))

lemma appM_consSeqM_succ {m A α t j : M} (hm : m ∈ₘ omegaM M) (hα : α ∈ₘ A) (ht : IsFuncM t m A)
    (hj : j ∈ₘ m) : (consSeqM α t ⬝ₘ succOrdM j) = (t ⬝ₘ j) :=
  appM_eq_of_mem (consSeqM_isFuncM hm hα ht)
    (show opairM (succOrdM j) (t ⬝ₘ j) ∈ₘ insertM _ _ from
      mem_insertM.mpr (Or.inr ((mem_imageM _).mpr
        ⟨opairM j (t ⬝ₘ j), opairM_appM_mem ht hj, by
          show opairM (succOrdM (fstM (opairM j (t ⬝ₘ j)))) (sndM (opairM j (t ⬝ₘ j))) = opairM (succOrdM j) (t ⬝ₘ j)
          rw [fstM_opairM, sndM_opairM]⟩)))

lemma consSeqM_strictInc {m A α t : M} (hm : m ∈ₘ omegaM M) (hα : α ∈ₘ A)
    (ht : IsStrictIncSeqM m A t) (hα_lt : ∀ j : M, j ∈ₘ m → α ∈ₘ (t ⬝ₘ j)) :
    IsStrictIncSeqM (succOrdM m) A (consSeqM α t) := by
  refine ⟨consSeqM_isFuncM hm hα ht.1, fun i₁ i₂ hi₁ hi₂ hlt => ?_⟩
  have hi₁_om : i₁ ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i₁ hi₁
  have hi₂_om : i₂ ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i₂ hi₂
  have hi₂_ne0 : i₂ ≠ emptyM M := fun h => notMem_emptyM _ (h ▸ hlt)
  obtain ⟨j₂, hj₂_om, rfl⟩ := (omegaM_eq_zero_or_succ hi₂_om).resolve_left hi₂_ne0
  have hj₂m : j₂ ∈ₘ m := by
    rcases mem_succOrdM.mp hi₂ with heq | hlt'
    · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
    · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt' j₂ (mem_succOrdM.mpr (Or.inl rfl))
  rw [appM_consSeqM_succ hm hα ht.1 hj₂m]
  rcases omegaM_eq_zero_or_succ hi₁_om with rfl | ⟨j₁, _, rfl⟩
  · rw [appM_consSeqM_zero hm hα ht.1]; exact hα_lt j₂ hj₂m
  · have hj₁m : j₁ ∈ₘ m := by
      rcases mem_succOrdM.mp hi₁ with heq | hlt'
      · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
      · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt' j₁ (mem_succOrdM.mpr (Or.inl rfl))
    rw [appM_consSeqM_succ hm hα ht.1 hj₁m]
    have hj₁_lt_j₂ : j₁ ∈ₘ j₂ := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hm _ hj₁m))
          (isOrdinalM_mem omegaM_isOrdinal hj₂_om) with h | h | h
      · exact h
      · exact (mem_irreflM _ (h ▸ hlt)).elim
      · have hs : succOrdM j₂ ∈ₘ succOrdM j₁ := by
          rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hj₂_om))
              (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hm _ hj₁m)) with h' | h' | h'
          · exact mem_succOrdM.mpr (Or.inr h')
          · exact mem_succOrdM.mpr (Or.inl h')
          · rcases mem_succOrdM.mp h' with heq | hlt'
            · exact (mem_irreflM _ (heq ▸ h)).elim
            · exact (mem_asymmM hlt' h).elim
        exact (mem_asymmM hlt hs).elim
    exact ht.2 j₁ j₂ hj₁m hj₂m hj₁_lt_j₂

/-- Tail of a sequence `t` on `succOrdM m`: `(tailSeqM m t) ⬝ₘ j = t ⬝ₘ succOrdM j` for `j ∈ₘ m`. -/
noncomputable def tailSeqM (m t : M) : M :=
  mkFuncM m (DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_appM t))

lemma tailSeqM_isFuncM {m A t : M} (hm : m ∈ₘ omegaM M) (ht : IsFuncM t (succOrdM m) A) :
    IsFuncM (tailSeqM m t) m A :=
  isFuncM_mkFuncM _ fun j hj => appM_mem ht (by
    rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hj))
        (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
    · exact mem_succOrdM.mpr (Or.inr h)
    · exact mem_succOrdM.mpr (Or.inl h)
    · rcases mem_succOrdM.mp h with heq | hlt
      · exact (mem_irreflM _ (heq ▸ hj)).elim
      · exact (mem_asymmM hlt hj).elim)

lemma appM_tailSeqM {m A t j : M} (hm : m ∈ₘ omegaM M) (ht : IsFuncM t (succOrdM m) A)
    (hj : j ∈ₘ m) : (tailSeqM m t ⬝ₘ j) = (t ⬝ₘ succOrdM j) :=
  appM_mkFuncM _ (fun j' hj' => appM_mem ht (by
    rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hj'))
        (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
    · exact mem_succOrdM.mpr (Or.inr h)
    · exact mem_succOrdM.mpr (Or.inl h)
    · rcases mem_succOrdM.mp h with heq | hlt
      · exact (mem_irreflM _ (heq ▸ hj')).elim
      · exact (mem_asymmM hlt hj').elim)) hj

lemma consSeqM_tailSeqM {m A t : M} (hm : m ∈ₘ omegaM M) (ht : IsFuncM t (succOrdM m) A) :
    consSeqM (t ⬝ₘ emptyM M) (tailSeqM m t) = t := by
  have h0m : emptyM M ∈ₘ succOrdM m := by
    rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
    · exact mem_succOrdM.mpr (Or.inr h)
    · exact mem_succOrdM.mpr (Or.inl h)
    · exact (notMem_emptyM _ h).elim
  have hfn : IsFuncM (consSeqM (t ⬝ₘ emptyM M) (tailSeqM m t)) (succOrdM m) A :=
    consSeqM_isFuncM hm (appM_mem ht h0m) (tailSeqM_isFuncM hm ht)
  refine func_extM hfn ht fun i hi => ?_
  have hi_om : i ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i hi
  rcases omegaM_eq_zero_or_succ hi_om with rfl | ⟨j, _, rfl⟩
  · exact appM_consSeqM_zero hm (appM_mem ht h0m) (tailSeqM_isFuncM hm ht)
  · have hjm : j ∈ₘ m := by
      rcases mem_succOrdM.mp hi with heq | hlt
      · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
      · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt j (mem_succOrdM.mpr (Or.inl rfl))
    rw [appM_consSeqM_succ hm (appM_mem ht h0m) (tailSeqM_isFuncM hm ht) hjm, appM_tailSeqM hm ht hjm]

/-- Rowbottom's Theorem (fixed arity `n ∈ₘ ωₘ`): for any normal ultrafilter `U` on `κ`,
`n ∈ₘ ωₘ`, `lam` with `CardLtM lam κ`, and `c : incTuplesM n κ → lam`, there exist `H ∈ₘ U`
and `v ∈ₘ lam` such that `c ⬝ₘ t = v` for every `t ∈ₘ incTuplesM n H`. -/
theorem rowbottom_fin_hom {κ U lam : M} (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U)
    (hlam : CardLtM lam κ) :
    ∀ n : M, n ∈ₘ omegaM M →
      ∀ c : M, IsFuncM c (incTuplesM n κ) lam →
        ∃ H v : M, H ∈ₘ U ∧ v ∈ₘ lam ∧ ∀ t : M, t ∈ₘ incTuplesM n H → (c ⬝ₘ t) = v := by
  have hP_def : Def1 M (fun n => ∀ c : M, IsFuncM c (incTuplesM n κ) lam →
      ∃ H v : M, H ∈ₘ U ∧ v ∈ₘ lam ∧ ∀ t : M, t ∈ₘ incTuplesM n H → (c ⬝ₘ t) = v) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 2 ∈ₘ U ∧ xs 3 ∈ₘ lam) ∧ ∀ t : M, t ∈ₘ incTuplesM (xs 0) (xs 2) → (xs 1 ⬝ₘ t) = xs 3) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          xs 4 ∈ₘ incTuplesM (xs 0) (xs 2) → (xs 1 ⬝ₘ xs 4) = xs 3) := by
        have h6 : Definable M (fun xs : Fin 6 → M => incTuplesM (xs 0) (xs 2) = xs 5 ∧ xs 4 ∈ₘ xs 5) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 5]) defFn2_incTuplesM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) Def2.mem))
        exact ((Definable.ex h6).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨incTuplesM (xs 0) (xs 2), rfl, h⟩⟩).imp
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 4, 3]) defFn2_appM))
      exact ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const U))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const lam)))).and
        ((Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have hfn_c : Def2 M (fun n c => IsFuncM c (incTuplesM n κ) lam) := by
      have h3 : Definable M (fun xs : Fin 3 → M =>
          incTuplesM (xs 0) κ = xs 2 ∧ IsFuncM (xs 1) (xs 2) lam) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![0, 2]) (DefFn2.fix_right defFn2_incTuplesM κ))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![1, 2]) (def2_of_def3_2 lam def3_isFuncM)))
      exact (Definable.ex h3).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨S, hS, hf⟩ => hS ▸ hf, fun h => ⟨incTuplesM (xs 0) κ, rfl, h⟩⟩
    exact Def1.all_of_def2 (hfn_c.imp ((Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨H, v, ⟨hHU, hv⟩, hall⟩ => ⟨H, v, hHU, hv, hall⟩,
             fun ⟨H, v, hHU, hv, hall⟩ => ⟨H, v, ⟨hHU, hv⟩, hall⟩⟩))
  refine omegaM_ind hP_def ?_ ?_
  · -- Base case `n = ∅ₘ`: `incTuplesM ∅ₘ κ = {∅ₘ}`!
    intro c hc
    have h0_in : emptyM M ∈ₘ incTuplesM (emptyM M) κ := mem_incTuplesM.mpr
      ⟨⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩,
       fun _ _ h => (notMem_emptyM _ h).elim⟩
    refine ⟨κ, c ⬝ₘ emptyM M, hU.1.2.2.1, appM_mem hc h0_in, fun t ht => ?_⟩
    have ht0 : t = emptyM M := eq_emptyM_iff.mpr fun z hz => by
      rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 z hz) with ⟨i, hi, _⟩
      exact notMem_emptyM _ hi
    rw [ht0]
  · -- Inductive step `n = succOrdM m`:
    intro m hm ih c hc
    -- For each `α ∈ₘ κ`, define `c_α : incTuplesM m κ → lam` by `c_α(t) = c(consSeqM α t)` if `∀ j ∈ₘ m, α ∈ₘ t ⬝ₘ j`, else `v₀`.
    -- Actually, we only need `c_α` on `incTuplesM m (κ \ₘ succOrdM α)` — extend by a default `v₀ ∈ₘ lam`!
    -- First obtain `v₀ ∈ₘ lam` (note `incTuplesM (succOrdM m) κ` is nonempty since `κ` is infinite!).
    have hlam_ne : ∃ v₀ : M, v₀ ∈ₘ lam := by
      -- Pick any strictly increasing `t : succOrdM m → κ`: just `idFuncM (succOrdM m)`!
      have hid_inc : idFuncM (succOrdM m) ∈ₘ incTuplesM (succOrdM m) κ := by
        rw [mem_incTuplesM]
        refine ⟨isFuncM_mkFuncM Def2.eq fun i hi => hκ.2 _ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i hi),
          fun i j hi hj hij => ?_⟩
        dsimp only [idFuncM]
        rw [appM_mkFuncM Def2.eq (fun _ h => h) hi, appM_mkFuncM Def2.eq (fun _ h => h) hj]
        exact hij
      exact ⟨c ⬝ₘ idFuncM (succOrdM m), appM_mem hc hid_inc⟩
    obtain ⟨v₀, hv₀⟩ := hlam_ne
    -- Define the uniform family `W(α) = {(H, v) ∈ₘ U ×ₘ lam | ∀ t ∈ₘ incTuplesM m (H \ₘ succOrdM α), c(consSeqM α t) = v}`!
    let goodPair : M → M → Prop := fun α p =>
      fstM p ∈ₘ U ∧ sndM p ∈ₘ lam ∧
        ∀ t : M, t ∈ₘ incTuplesM m (fstM p) → (∀ j : M, j ∈ₘ m → α ∈ₘ (t ⬝ₘ j)) →
          (c ⬝ₘ consSeqM α t) = sndM p
    have hgp_def : Def2 M goodPair := by
      have h3 : Definable M (fun xs : Fin 3 → M =>
          (xs 2 ∈ₘ incTuplesM m (fstM (xs 1)) ∧ ∀ j : M, j ∈ₘ m → xs 0 ∈ₘ (xs 2 ⬝ₘ j)) →
            (c ⬝ₘ consSeqM (xs 0) (xs 2)) = sndM (xs 1)) := by
        have hmem_inc : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ incTuplesM m (fstM (xs 1))) := by
          have h5 : Definable M (fun xs : Fin 5 → M =>
              (fstM (xs 1) = xs 3 ∧ incTuplesM m (xs 3) = xs 4) ∧ xs 2 ∈ₘ xs 4) :=
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) defFn1_fstM)).and
              (Definable.iff_of_equiv (fun xs => by simp)
                (Definable.reindex (g := ![3, 4]) (DefFn2.fix_left defFn2_incTuplesM m)))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4]) Def2.mem))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hm⟩ => ha ▸ hb ▸ hm,
                   fun h => ⟨fstM (xs 1), incTuplesM m (fstM (xs 1)), ⟨rfl, rfl⟩, h⟩⟩
        have hgt_all : Definable M (fun xs : Fin 3 → M => ∀ j : M, j ∈ₘ m → xs 0 ∈ₘ (xs 2 ⬝ₘ j)) := by
          have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ m → xs 0 ∈ₘ (xs 2 ⬝ₘ xs 3)) := by
            have h5 : Definable M (fun xs : Fin 5 → M => (xs 2 ⬝ₘ xs 3) = xs 4 ∧ xs 0 ∈ₘ xs 4) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 4]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) Def2.mem))
            exact (Definable.iff_of_equiv (fun xs => by simp)
                (Definable.reindex (g := ![3]) (Def1.mem_const m))).imp
              ((Definable.ex h5).iff_of_equiv fun xs => by
                simp only [Fin.snoc]
                exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 2 ⬝ₘ xs 3, rfl, h⟩⟩)
          exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have heq_c : Definable M (fun xs : Fin 3 → M => (c ⬝ₘ consSeqM (xs 0) (xs 2)) = sndM (xs 1)) := by
          have h5 : Definable M (fun xs : Fin 5 → M =>
              (consSeqM (xs 0) (xs 2) = xs 3 ∧ sndM (xs 1) = xs 4) ∧ (c ⬝ₘ xs 3) = xs 4) :=
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 3]) defFn2_consSeqM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 4]) defFn1_sndM))).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![3, 4]) (DefFn2.fix_left defFn2_appM c)))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hc'⟩ => ha ▸ hb ▸ hc',
                   fun h => ⟨consSeqM (xs 0) (xs 2), sndM (xs 1), ⟨rfl, rfl⟩, h⟩⟩
        exact (hmem_inc.and hgt_all).imp heq_c
      have hall_t : Def2 M (fun α p =>
          ∀ t : M, t ∈ₘ incTuplesM m (fstM p) → (∀ j : M, j ∈ₘ m → α ∈ₘ (t ⬝ₘ j)) →
            (c ⬝ₘ consSeqM α t) = sndM p) :=
        (Definable.all h3).iff_of_equiv fun xs => by simp [Fin.snoc]
      exact (Def2.of_def1_right (Def1.comp_fn defFn1_fstM (Def1.mem_const U))).and
        ((Def2.of_def1_right (Def1.comp_fn defFn1_sndM (Def1.mem_const lam))).and hall_t)
    -- Show `∀ α ∈ₘ κ, ∃ p ∈ₘ U ×ₘ lam, goodPair α p` using IH!
    have hex_good : ∀ α : M, α ∈ₘ κ → ∃ p : M, p ∈ₘ (U ×ₘ lam) ∧ goodPair α p := by
      intro α hακ
      let cαFn : M → M := fun t => open Classical in
        if ∀ j : M, j ∈ₘ m → α ∈ₘ (t ⬝ₘ j) then c ⬝ₘ consSeqM α t else v₀
      have hcα_def : DefFn1 M cαFn := by
        have hcond : Def1 M (fun t => ∀ j : M, j ∈ₘ m → α ∈ₘ (t ⬝ₘ j)) := by
          have h2 : Def2 M (fun t j => j ∈ₘ m → α ∈ₘ (t ⬝ₘ j)) := by
            have h3 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ xs 1) = xs 2 ∧ α ∈ₘ xs 2) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 2]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.const_mem α)))
            exact (Def2.of_def1_right (Def1.mem_const m)).imp ((Definable.ex h3).iff_of_equiv fun xs => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 0 ⬝ₘ xs 1, rfl, h⟩⟩)
          exact Def1.all_of_def2 h2
        have hbranch : DefFn1 M (fun t => c ⬝ₘ consSeqM α t) :=
          DefFn1.comp (DefFn2.fix_left defFn2_consSeqM α) (DefFn2.fix_left defFn2_appM c)
        refine (((Def2.of_def1_left hcond).and hbranch).or
          ((Def2.of_def1_left hcond.not).and (Def2.of_def1_right (Def1.eq_const v₀)))).iff_of_equiv fun t v => ?_
        dsimp only [cαFn]
        split_ifs with h
        · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun heq => Or.inl ⟨h, heq⟩⟩
        · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) (fun ⟨_, heq⟩ => heq.symm),
                 fun heq => Or.inr ⟨h, heq.symm⟩⟩
      have hcα_val : ∀ t : M, t ∈ₘ incTuplesM m κ → cαFn t ∈ₘ lam := fun t ht => by
        dsimp only [cαFn]; split_ifs with hgt
        · exact appM_mem hc (mem_incTuplesM.mpr (consSeqM_strictInc hm hακ (mem_incTuplesM.mp ht) hgt))
        · exact hv₀
      let cα := mkFuncM (incTuplesM m κ) hcα_def
      have hcα_fn : IsFuncM cα (incTuplesM m κ) lam := isFuncM_mkFuncM hcα_def hcα_val
      obtain ⟨Hα, vα, hHαU, hvα, hHα_hom⟩ := ih cα hcα_fn
      refine ⟨opairM Hα vα, mem_prodM.mpr ⟨Hα, hHαU, vα, hvα, rfl⟩, ?_, ?_, ?_⟩
      · rw [fstM_opairM]; exact hHαU
      · rw [sndM_opairM]; exact hvα
      · rw [fstM_opairM, sndM_opairM]
        intro t ht hgt
        have ht_κ : t ∈ₘ incTuplesM m κ := mem_incTuplesM.mpr
          ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht).1 (hU.1.1 Hα hHαU), (mem_incTuplesM.mp ht).2⟩
        have h1 := hHα_hom t ht
        rw [appM_mkFuncM hcα_def hcα_val ht_κ] at h1
        dsimp only [cαFn] at h1
        split_ifs at h1; exact h1
    -- Uniformly choose `p(α) = (H_α, v_α)` for each `α ∈ₘ κ` via `choiceM`!
    let Wfn : M → M := fun α => sepM (U ×ₘ lam) (Def1.of_def2_left α hgp_def)
    have hW_def : DefFn1 M Wfn := by
      have h3 : Def3 M (fun α W p => p ∈ₘ W ↔ p ∈ₘ (U ×ₘ lam) ∧ goodPair α p) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const (U ×ₘ lam))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hgp_def)))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun α W =>
        ⟨fun h => extM fun p => (mem_sepM _).trans (h p).symm,
         fun h p => by rw [← h]; exact mem_sepM _⟩
    obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def κ
    have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ p : M, p ∈ₘ W := by
      intro W hW
      rcases (hWfam_mem W).mp hW with ⟨α, hακ, rfl⟩
      obtain ⟨p, hp_mem, hgp⟩ := hex_good α hακ
      exact ⟨p, (mem_sepM _).mpr ⟨hp_mem, hgp⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
    let Hfn : M → M := fun α => fstM (ch ⬝ₘ Wfn α)
    let vfn : M → M := fun α => sndM (ch ⬝ₘ Wfn α)
    have hHfn_def : DefFn1 M Hfn := DefFn1.comp (DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)) defFn1_fstM
    have hvfn_def : DefFn1 M vfn := DefFn1.comp (DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)) defFn1_sndM
    have hch_good : ∀ α : M, α ∈ₘ κ → goodPair α (ch ⬝ₘ Wfn α) := fun α hακ =>
      ((mem_sepM _).mp (hch_mem (Wfn α) ((hWfam_mem _).mpr ⟨α, hακ, rfl⟩))).2
    let HM := mkFuncM κ hHfn_def
    have hHM_fn : IsFuncM HM κ U := isFuncM_mkFuncM hHfn_def fun α hακ => (hch_good α hακ).1
    let vM := mkFuncM κ hvfn_def
    have hvM_fn : IsFuncM vM κ lam := isFuncM_mkFuncM hvfn_def fun α hακ => (hch_good α hακ).2.1
    obtain ⟨v0, hv0lam, hB_U⟩ := partition_mem_U hκ hU.1 hlam hvM_fn
    let B := sepM κ (Def1.comp_fn (DefFn2.fix_left defFn2_appM vM) (Def1.eq_const v0))
    let H := B ∩ₘ diagInterM κ HM
    refine ⟨H, v0, inter_mem_U hκ hU.1 hB_U (diagInter_mem_normal hκ hU hHM_fn), hv0lam, fun t ht => ?_⟩
    have ht_inc : IsStrictIncSeqM (succOrdM m) H t := mem_incTuplesM.mp ht
    have h0m : emptyM M ∈ₘ succOrdM m := by
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    let α := t ⬝ₘ emptyM M
    have hαH : α ∈ₘ H := appM_mem ht_inc.1 h0m
    have hαB : α ∈ₘ B := (mem_interM.mp hαH).1
    have hακ : α ∈ₘ κ := ((mem_sepM _).mp hαB).1
    have hvα_eq : vfn α = v0 := by
      have h := ((mem_sepM _).mp hαB).2
      rwa [appM_mkFuncM hvfn_def (fun β hβ => (hch_good β hβ).2.1) hακ] at h
    let t' := tailSeqM m t
    have h0_lt_succ : ∀ j : M, j ∈ₘ m → emptyM M ∈ₘ succOrdM j := fun j hj => by
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hj) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    have hsj_in : ∀ j : M, j ∈ₘ m → succOrdM j ∈ₘ succOrdM m := fun j hj => by
      rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hj))
          (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · rcases mem_succOrdM.mp h with heq | hlt
        · exact (mem_irreflM _ (heq ▸ hj)).elim
        · exact (mem_asymmM hlt hj).elim
    have ht'_gt : ∀ j : M, j ∈ₘ m → α ∈ₘ (t' ⬝ₘ j) := fun j hj => by
      rw [appM_tailSeqM hm ht_inc.1 hj]
      exact ht_inc.2 (emptyM M) (succOrdM j) h0m (hsj_in j hj) (h0_lt_succ j hj)
    have ht'_inc_Hα : t' ∈ₘ incTuplesM m (Hfn α) := by
      rw [mem_incTuplesM]
      refine ⟨isFuncM_mkFuncM _ fun j hj => ?_, fun j₁ j₂ hj₁ hj₂ hlt => ?_⟩
      · have hvalH : (t ⬝ₘ succOrdM j) ∈ₘ H := appM_mem ht_inc.1 (hsj_in j hj)
        have hvalD : (t ⬝ₘ succOrdM j) ∈ₘ diagInterM κ HM := (mem_interM.mp hvalH).2
        have hα_lt : α ∈ₘ (t ⬝ₘ succOrdM j) := ht_inc.2 (emptyM M) (succOrdM j) h0m (hsj_in j hj) (h0_lt_succ j hj)
        have hmemHM : (t ⬝ₘ succOrdM j) ∈ₘ (HM ⬝ₘ α) := (mem_diagInterM.mp hvalD).2 α hα_lt
        rwa [appM_mkFuncM hHfn_def (fun β hβ => (hch_good β hβ).1) hακ] at hmemHM
      · rw [appM_tailSeqM hm ht_inc.1 hj₁, appM_tailSeqM hm ht_inc.1 hj₂]
        have hs_lt : succOrdM j₁ ∈ₘ succOrdM j₂ := by
          rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hj₁))
              (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm) hj₂) with h | h | h
          · exact mem_succOrdM.mpr (Or.inr h)
          · exact mem_succOrdM.mpr (Or.inl h)
          · rcases mem_succOrdM.mp h with heq | hlt'
            · exact (mem_irreflM _ (heq ▸ hlt)).elim
            · exact (mem_asymmM hlt' hlt).elim
        exact ht_inc.2 (succOrdM j₁) (succOrdM j₂) (hsj_in j₁ hj₁) (hsj_in j₂ hj₂) hs_lt
    have hcons : consSeqM α t' = t := consSeqM_tailSeqM hm ht_inc.1
    rw [← hcons, ← hvα_eq]
    exact (hch_good α hακ).2.2 t' ht'_inc_Hα ht'_gt

/-- Rowbottom's Theorem (all finite subsets simultaneously): for any normal ultrafilter `U` on `κ`,
`lam` with `CardLtM lam κ`, and `c : finSubM κ → lam`, there exists `H ∈ₘ U` such that
`c ⬝ₘ s₁ = c ⬝ₘ s₂` whenever `s₁, s₂ ∈ₘ finSubM H` have `cardM s₁ = cardM s₂`. -/
theorem rowbottom_all_fin_hom {κ U lam c : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) (hlam : CardLtM lam κ) (hc : IsFuncM c (finSubM κ) lam) :
    ∃ H : M, H ∈ₘ U ∧ ∀ s₁ s₂ : M, s₁ ∈ₘ finSubM H → s₂ ∈ₘ finSubM H →
      cardM s₁ = cardM s₂ → (c ⬝ₘ s₁) = (c ⬝ₘ s₂) := by
  let goodH : M → M → Prop := fun n H =>
    H ∈ₘ U ∧ ∃ v : M, v ∈ₘ lam ∧ ∀ t : M, t ∈ₘ incTuplesM n H → (c ⬝ₘ ranM t) = v
  have hgoodH_def : Def2 M goodH := by
    have h3 : Def3 M (fun n H v => v ∈ₘ lam ∧ ∀ t : M, t ∈ₘ incTuplesM n H → (c ⬝ₘ ranM t) = v) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ incTuplesM (xs 0) (xs 1) → (c ⬝ₘ ranM (xs 3)) = xs 2) := by
        have h5 : Definable M (fun xs : Fin 5 → M => incTuplesM (xs 0) (xs 1) = xs 4 ∧ xs 3 ∈ₘ xs 4) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 4]) defFn2_incTuplesM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
        have hcr : Definable M (fun xs : Fin 4 → M => (c ⬝ₘ ranM (xs 3)) = xs 2) := by
          have h5' : Definable M (fun xs : Fin 5 → M => ranM (xs 3) = xs 4 ∧ (c ⬝ₘ xs 4) = xs 2) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) defFn1_ranM)).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![4, 2]) (DefFn2.fix_left defFn2_appM c)))
          exact (Definable.ex h5').iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨r, hr, ha⟩ => hr ▸ ha, fun h => ⟨ranM (xs 3), rfl, h⟩⟩
        exact ((Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨incTuplesM (xs 0) (xs 1), rfl, h⟩⟩).imp hcr
      exact (Def3.of_def1_2 (Def1.mem_const lam)).and
        ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.of_def1_right (Def1.mem_const U)).and (Def2.ex_of_def3 h3)
  have hex_good : ∀ n : M, n ∈ₘ omegaM M → ∃ H : M, H ∈ₘ U ∧ goodH n H := by
    intro n hn
    have hcn_def : DefFn1 M (fun t => c ⬝ₘ ranM t) :=
      DefFn1.comp defFn1_ranM (DefFn2.fix_left defFn2_appM c)
    have hcn_val : ∀ t : M, t ∈ₘ incTuplesM n κ → (c ⬝ₘ ranM t) ∈ₘ lam := fun t ht => by
      have ht_fn := (mem_incTuplesM.mp ht).1
      have hran_sub : ranM t ⊆ₘ κ := fun y hy => by
        rcases mem_ranM.mp hy with ⟨i, hi⟩
        rcases mem_prodM.mp (ht_fn.1 _ hi) with ⟨_, _, y', hy', heq⟩
        exact (opairM_inj heq).2 ▸ hy'
      have hran_fin : IsFiniteM (ranM t) := by
        have hle : CardLeM (ranM t) n :=
          cardLeM_of_surj (isFuncM_to_ranM ht_fn) fun y hy => by
            rcases mem_ranM.mp hy with ⟨i, hi⟩
            have hi_dom : i ∈ₘ n := by
              rcases mem_prodM.mp (ht_fn.1 _ hi) with ⟨i', hi', _, _, heq⟩
              exact (opairM_inj heq).1 ▸ hi'
            exact ⟨i, hi_dom, appM_eq_of_mem (isFuncM_to_ranM ht_fn) hi⟩
        have hc_le : cardM (ranM t) ⊆ₘ n := subM_trans (cardM_le_iff.mpr hle)
          (cardM_sub_ord (isOrdinalM_mem omegaM_isOrdinal hn))
        have hc_om : cardM (ranM t) ∈ₘ omegaM M := by
          rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp hc_le with h | h
          · exact omegaM_isOrdinal.1 n hn _ h
          · exact h ▸ hn
        exact isFiniteM_iff_cardM_mem_omegaM.mpr hc_om
      exact appM_mem hc (mem_finSubM.mpr ⟨hran_sub, hran_fin⟩)
    let cn := mkFuncM (incTuplesM n κ) hcn_def
    have hcn_fn : IsFuncM cn (incTuplesM n κ) lam := isFuncM_mkFuncM hcn_def hcn_val
    obtain ⟨Hn, vn, hHnU, hvn, hHn_hom⟩ := rowbottom_fin_hom hκ hU hlam n hn cn hcn_fn
    refine ⟨Hn, hHnU, hHnU, vn, hvn, fun t ht => ?_⟩
    have ht_κ : t ∈ₘ incTuplesM n κ := mem_incTuplesM.mpr
      ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht).1 (hU.1.1 Hn hHnU), (mem_incTuplesM.mp ht).2⟩
    have h1 := hHn_hom t ht
    rwa [appM_mkFuncM hcn_def hcn_val ht_κ] at h1
  let Wfn : M → M := fun n => sepM U (Def1.of_def2_left n hgoodH_def)
  have hW_def : DefFn1 M Wfn := by
    have h3 : Def3 M (fun n W H => H ∈ₘ W ↔ H ∈ₘ U ∧ goodH n H) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Def3.of_def1_2 (Def1.mem_const U)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hgoodH_def)))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun n W =>
      ⟨fun h => extM fun H => (mem_sepM _).trans (h H).symm,
       fun h H => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def (omegaM M)
  have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ H : M, H ∈ₘ W := by
    intro W hW
    rcases (hWfam_mem W).mp hW with ⟨n, hn, rfl⟩
    obtain ⟨Hn, hHnU, hgn⟩ := hex_good n hn
    exact ⟨Hn, (mem_sepM _).mpr ⟨hHnU, hgn⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
  let Hfn : M → M := fun n => ch ⬝ₘ Wfn n
  have hHfn_def : DefFn1 M Hfn := DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)
  obtain ⟨Hcol, hHcol_mem⟩ := image_exists hHfn_def (omegaM M)
  have hHcol_U : Hcol ⊆ₘ U := fun X hX => by
    rcases (hHcol_mem X).mp hX with ⟨n, hn, rfl⟩
    exact ((mem_sepM _).mp (hch_mem (Wfn n) ((hWfam_mem _).mpr ⟨n, hn, rfl⟩))).1
  have hHcol_lt : CardLtM Hcol κ :=
    cardLtM_of_le_cardLtM hκ (cardLeM_imageM hHfn_def hHcol_mem) (cardLtM_of_mem_cardinal hκ hωκ)
  let H := sInterM κ Hcol
  have hHU : H ∈ₘ U := sInter_mem_U hU.1 hHcol_U hHcol_lt
  refine ⟨H, hHU, fun s₁ s₂ hs₁ hs₂ hceq => ?_⟩
  obtain ⟨hs₁_sub, hs₁_fin⟩ := mem_finSubM.mp hs₁
  obtain ⟨hs₂_sub, hs₂_fin⟩ := mem_finSubM.mp hs₂
  let n := cardM s₁
  have hn : n ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hs₁_fin
  have hgood_n : goodH n (Hfn n) :=
    ((mem_sepM _).mp (hch_mem (Wfn n) ((hWfam_mem _).mpr ⟨n, hn, rfl⟩))).2
  obtain ⟨_, vn, _, hvn_hom⟩ := hgood_n
  have hH_sub_Hn : H ⊆ₘ Hfn n := fun x hx =>
    (mem_sInterM.mp hx).2 (Hfn n) ((hHcol_mem _).mpr ⟨n, hn, rfl⟩)
  have hmk_inc : ∀ s : M, s ⊆ₘ H → IsFiniteM s → cardM s = n →
      ordCollapseM s ∈ₘ incTuplesM n (Hfn n) ∧ ranM (ordCollapseM s) = s := by
    intro s hs_sub hs_fin hcs
    have hs_sub_κ : s ⊆ₘ κ := subM_trans hs_sub (hU.1.1 H hHU)
    have hiso : IsOrdIsoM (ordCollapseM s) n s := hcs ▸ ordCollapseM_fin_dom hκ.1.1 hs_sub_κ hs_fin
    have hbij := hiso.2.1
    have hfn_Hn : IsFuncM (ordCollapseM s) n (Hfn n) :=
      isFuncM_cod_mono hbij.1.1 (subM_trans hs_sub hH_sub_Hn)
    refine ⟨mem_incTuplesM.mpr ⟨hfn_Hn, fun i j hi hj hij => (hiso.2.2 i j hi hj).mp hij⟩, ?_⟩
    apply extM; intro y
    rw [mem_ranM]
    constructor
    · rintro ⟨i, hi⟩
      rcases mem_prodM.mp (hbij.1.1.1 _ hi) with ⟨_, _, y', hy', heq⟩
      exact (opairM_inj heq).2 ▸ hy'
    · intro hy
      obtain ⟨i, hi, heq⟩ := hbij.2 y hy
      exact ⟨i, heq ▸ opairM_appM_mem hbij.1.1 hi⟩
  obtain ⟨ht₁, hr₁⟩ := hmk_inc s₁ hs₁_sub hs₁_fin rfl
  obtain ⟨ht₂, hr₂⟩ := hmk_inc s₂ hs₂_sub hs₂_fin hceq.symm
  rw [← hr₁, ← hr₂, hvn_hom _ ht₁, hvn_hom _ ht₂]

/-- Regressive-tail Rowbottom Lemma (used in Shelah `[Sh88]` Claim 2.7 indiscernible construction):
for any `r m ∈ₘ ωₘ` with `r ∈ₘ m` and any `c : incTuplesM m κ → κ` satisfying
`∀ t ∈ₘ incTuplesM m (κ \ₘ {∅ₘ}), (c ⬝ₘ t) ∈ₘ (t ⬝ₘ r)`, there exists `H ∈ₘ U` such that
for any `t₁, t₂ ∈ₘ incTuplesM m H` agreeing on `r`, `(c ⬝ₘ t₁) = (c ⬝ₘ t₂)`. -/
theorem rowbottom_regressive_tail {κ U : M} (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U) :
    ∀ r : M, r ∈ₘ omegaM M →
      ∀ m : M, m ∈ₘ omegaM M → r ∈ₘ m →
        ∀ c : M, IsFuncM c (incTuplesM m κ) κ →
          (∀ t : M, t ∈ₘ incTuplesM m (κ \ₘ singM (emptyM M)) → (c ⬝ₘ t) ∈ₘ (t ⬝ₘ r)) →
          ∃ H : M, H ∈ₘ U ∧ ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM m H → t₂ ∈ₘ incTuplesM m H →
            (∀ j : M, j ∈ₘ r → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) → (c ⬝ₘ t₁) = (c ⬝ₘ t₂) := by
  let Kpos := κ \ₘ singM (emptyM M)
  have hP_def : Def1 M (fun r => ∀ m : M, m ∈ₘ omegaM M → r ∈ₘ m →
      ∀ c : M, IsFuncM c (incTuplesM m κ) κ →
        (∀ t : M, t ∈ₘ incTuplesM m Kpos → (c ⬝ₘ t) ∈ₘ (t ⬝ₘ r)) →
        ∃ H : M, H ∈ₘ U ∧ ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM m H → t₂ ∈ₘ incTuplesM m H →
          (∀ j : M, j ∈ₘ r → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) → (c ⬝ₘ t₁) = (c ⬝ₘ t₂)) := by
    have h6 : Definable M (fun xs : Fin 6 → M =>
        ((xs 4 ∈ₘ incTuplesM (xs 1) (xs 3) ∧ xs 5 ∈ₘ incTuplesM (xs 1) (xs 3)) ∧
          ∀ j : M, j ∈ₘ xs 0 → (xs 4 ⬝ₘ j) = (xs 5 ⬝ₘ j)) →
          (xs 2 ⬝ₘ xs 4) = (xs 2 ⬝ₘ xs 5)) := by
      have hm4 : Definable M (fun xs : Fin 6 → M => xs 4 ∈ₘ incTuplesM (xs 1) (xs 3)) := by
        have h7 : Definable M (fun xs : Fin 7 → M => incTuplesM (xs 1) (xs 3) = xs 6 ∧ xs 4 ∈ₘ xs 6) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3, 6]) defFn2_incTuplesM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 6]) Def2.mem))
        exact (Definable.ex h7).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨incTuplesM (xs 1) (xs 3), rfl, h⟩⟩
      have hm5 : Definable M (fun xs : Fin 6 → M => xs 5 ∈ₘ incTuplesM (xs 1) (xs 3)) := by
        have h7 : Definable M (fun xs : Fin 7 → M => incTuplesM (xs 1) (xs 3) = xs 6 ∧ xs 5 ∈ₘ xs 6) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3, 6]) defFn2_incTuplesM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 6]) Def2.mem))
        exact (Definable.ex h7).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨incTuplesM (xs 1) (xs 3), rfl, h⟩⟩
      have hagr : Definable M (fun xs : Fin 6 → M => ∀ j : M, j ∈ₘ xs 0 → (xs 4 ⬝ₘ j) = (xs 5 ⬝ₘ j)) := by
        have h7 : Definable M (fun xs : Fin 7 → M => xs 6 ∈ₘ xs 0 → (xs 4 ⬝ₘ xs 6) = (xs 5 ⬝ₘ xs 6)) := by
          have h8 : Definable M (fun xs : Fin 8 → M => (xs 4 ⬝ₘ xs 6) = xs 7 ∧ (xs 5 ⬝ₘ xs 6) = xs 7) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 6, 7]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 6, 7]) defFn2_appM))
          exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 0]) Def2.mem)).imp
            ((Definable.ex h8).iff_of_equiv fun xs => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨xs 4 ⬝ₘ xs 6, rfl, h.symm⟩⟩)
        exact (Definable.all h7).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have hceq : Definable M (fun xs : Fin 6 → M => (xs 2 ⬝ₘ xs 4) = (xs 2 ⬝ₘ xs 5)) := by
        have h7 : Definable M (fun xs : Fin 7 → M => (xs 2 ⬝ₘ xs 4) = xs 6 ∧ (xs 2 ⬝ₘ xs 5) = xs 6) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 6]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 5, 6]) defFn2_appM))
        exact (Definable.ex h7).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨xs 2 ⬝ₘ xs 4, rfl, h.symm⟩⟩
      exact ((hm4.and hm5).and hagr).imp hceq
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ U ∧ ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM (xs 1) (xs 3) → t₂ ∈ₘ incTuplesM (xs 1) (xs 3) →
          (∀ j : M, j ∈ₘ xs 0 → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) → (xs 2 ⬝ₘ t₁) = (xs 2 ⬝ₘ t₂)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const U))).and
      ((Definable.all (Definable.all h6)).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h t₁ t₂ h1 h2 ha => h t₁ t₂ ⟨⟨h1, h2⟩, ha⟩,
               fun h t₁ t₂ ⟨⟨h1, h2⟩, ha⟩ => h t₁ t₂ h1 h2 ha⟩)
    have hreg : Def3 M (fun r m c => ∀ t : M, t ∈ₘ incTuplesM m Kpos → (c ⬝ₘ t) ∈ₘ (t ⬝ₘ r)) := by
      have h4' : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ incTuplesM (xs 1) Kpos → (xs 2 ⬝ₘ xs 3) ∈ₘ (xs 3 ⬝ₘ xs 0)) := by
        have hmt : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ incTuplesM (xs 1) Kpos) := by
          have h5 : Definable M (fun xs : Fin 5 → M => incTuplesM (xs 1) Kpos = xs 4 ∧ xs 3 ∈ₘ xs 4) :=
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![1, 4]) (DefFn2.fix_right defFn2_incTuplesM Kpos))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
          exact (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨incTuplesM (xs 1) Kpos, rfl, h⟩⟩
        have hlt : Definable M (fun xs : Fin 4 → M => (xs 2 ⬝ₘ xs 3) ∈ₘ (xs 3 ⬝ₘ xs 0)) := by
          have h6' : Definable M (fun xs : Fin 6 → M =>
              ((xs 2 ⬝ₘ xs 3) = xs 4 ∧ (xs 3 ⬝ₘ xs 0) = xs 5) ∧ xs 4 ∈ₘ xs 5) :=
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 4]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0, 5]) defFn2_appM))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) Def2.mem))
          exact (Definable.ex (Definable.ex h6')).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hm⟩ => ha ▸ hb ▸ hm,
                   fun h => ⟨xs 2 ⬝ₘ xs 3, xs 3 ⬝ₘ xs 0, ⟨rfl, rfl⟩, h⟩⟩
        exact hmt.imp hlt
      exact (Definable.all h4').iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hfn_c : Def3 M (fun _ m c => IsFuncM c (incTuplesM m κ) κ) := by
      have h4' : Definable M (fun xs : Fin 4 → M => incTuplesM (xs 1) κ = xs 3 ∧ IsFuncM (xs 2) (xs 3) κ) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![1, 3]) (DefFn2.fix_right defFn2_incTuplesM κ))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![2, 3]) (def2_of_def3_2 κ def3_isFuncM)))
      exact (Definable.ex h4').iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨S, hS, hf⟩ => hS ▸ hf, fun h => ⟨incTuplesM (xs 1) κ, rfl, h⟩⟩
    have h3 : Def3 M (fun r m c =>
        ((m ∈ₘ omegaM M ∧ r ∈ₘ m) ∧ (IsFuncM c (incTuplesM m κ) κ ∧
          ∀ t : M, t ∈ₘ incTuplesM m Kpos → (c ⬝ₘ t) ∈ₘ (t ⬝ₘ r))) →
        ∃ H : M, H ∈ₘ U ∧ ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM m H → t₂ ∈ₘ incTuplesM m H →
          (∀ j : M, j ∈ₘ r → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) → (c ⬝ₘ t₁) = (c ⬝ₘ t₂)) :=
      (((Def3.of_def1_1 (Def1.mem_const (omegaM M))).and (Def3.of_def2_01 Def2.mem)).and
        (hfn_c.and hreg)).imp ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Definable.all (Definable.all h3)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h m hm hrm c hc hrg => h m c ⟨⟨hm, hrm⟩, ⟨hc, hrg⟩⟩,
             fun h m c ⟨⟨hm, hrm⟩, ⟨hc, hrg⟩⟩ => h m hm hrm c hc hrg⟩
  refine omegaM_ind hP_def ?_ ?_
  · intro m hm h0m c hc hreg
    have hm_ne0 : m ≠ emptyM M := fun h => notMem_emptyM _ (h ▸ h0m)
    obtain ⟨m', hm', rfl⟩ := (omegaM_eq_zero_or_succ hm).resolve_left hm_ne0
    have h0κ : emptyM M ∈ₘ κ := hκ.2 _ mem_omegaM_zero
    let goodP : M → M → Prop := fun α p =>
      fstM p ∈ₘ U ∧ sndM p ∈ₘ α ∧
        ∀ t' : M, t' ∈ₘ incTuplesM m' (fstM p) → (∀ j : M, j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j)) →
          (c ⬝ₘ consSeqM α t') = sndM p
    have hgp_def : Def2 M goodP := by
      have h3 : Definable M (fun xs : Fin 3 → M =>
          (xs 2 ∈ₘ incTuplesM m' (fstM (xs 1)) ∧ ∀ j : M, j ∈ₘ m' → xs 0 ∈ₘ (xs 2 ⬝ₘ j)) →
            (c ⬝ₘ consSeqM (xs 0) (xs 2)) = sndM (xs 1)) := by
        have hmem_inc : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ incTuplesM m' (fstM (xs 1))) := by
          have h5 : Definable M (fun xs : Fin 5 → M =>
              (fstM (xs 1) = xs 3 ∧ incTuplesM m' (xs 3) = xs 4) ∧ xs 2 ∈ₘ xs 4) :=
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) defFn1_fstM)).and
              (Definable.iff_of_equiv (fun xs => by simp)
                (Definable.reindex (g := ![3, 4]) (DefFn2.fix_left defFn2_incTuplesM m')))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4]) Def2.mem))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hm⟩ => ha ▸ hb ▸ hm,
                   fun h => ⟨fstM (xs 1), incTuplesM m' (fstM (xs 1)), ⟨rfl, rfl⟩, h⟩⟩
        have hgt_all : Definable M (fun xs : Fin 3 → M => ∀ j : M, j ∈ₘ m' → xs 0 ∈ₘ (xs 2 ⬝ₘ j)) := by
          have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ m' → xs 0 ∈ₘ (xs 2 ⬝ₘ xs 3)) := by
            have h5 : Definable M (fun xs : Fin 5 → M => (xs 2 ⬝ₘ xs 3) = xs 4 ∧ xs 0 ∈ₘ xs 4) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 4]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) Def2.mem))
            exact (Definable.iff_of_equiv (fun xs => by simp)
                (Definable.reindex (g := ![3]) (Def1.mem_const m'))).imp
              ((Definable.ex h5).iff_of_equiv fun xs => by
                simp only [Fin.snoc]
                exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 2 ⬝ₘ xs 3, rfl, h⟩⟩)
          exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have heq_c : Definable M (fun xs : Fin 3 → M => (c ⬝ₘ consSeqM (xs 0) (xs 2)) = sndM (xs 1)) := by
          have h5 : Definable M (fun xs : Fin 5 → M =>
              (consSeqM (xs 0) (xs 2) = xs 3 ∧ sndM (xs 1) = xs 4) ∧ (c ⬝ₘ xs 3) = xs 4) :=
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 3]) defFn2_consSeqM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 4]) defFn1_sndM))).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![3, 4]) (DefFn2.fix_left defFn2_appM c)))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hc'⟩ => ha ▸ hb ▸ hc',
                   fun h => ⟨consSeqM (xs 0) (xs 2), sndM (xs 1), ⟨rfl, rfl⟩, h⟩⟩
        exact (hmem_inc.and hgt_all).imp heq_c
      have hsnd_lt : Def2 M (fun α p => sndM p ∈ₘ α) := by
        have h3' : Definable M (fun xs : Fin 3 → M => sndM (xs 1) = xs 2 ∧ xs 2 ∈ₘ xs 0) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) defFn1_sndM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0]) Def2.mem))
        exact (Definable.ex h3').iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨sndM (xs 1), rfl, h⟩⟩
      have hall_t : Def2 M (fun α p =>
          ∀ t' : M, t' ∈ₘ incTuplesM m' (fstM p) → (∀ j : M, j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j)) →
            (c ⬝ₘ consSeqM α t') = sndM p) :=
        (Definable.all h3).iff_of_equiv fun xs => by simp [Fin.snoc]
      exact (Def2.of_def1_right (Def1.comp_fn defFn1_fstM (Def1.mem_const U))).and (hsnd_lt.and hall_t)
    have hKpos_U : Kpos ∈ₘ U :=
      (hU.1.2.2.2.2.1 (singM (emptyM M)) (fun z hz => (mem_singM.mp hz) ▸ h0κ)).resolve_left
        (hU.1.2.2.2.2.2.1 (emptyM M) h0κ)
    have hex_good : ∀ α : M, α ∈ₘ Kpos → ∃ p : M, p ∈ₘ (U ×ₘ κ) ∧ goodP α p := by
      intro α hαpos
      obtain ⟨hακ, hαne0⟩ := mem_sdiffM.mp hαpos
      have h0α : emptyM M ∈ₘ α := by
        rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem hκ.1.1 hακ) with h | h | h
        · exact h
        · exact (hαne0 (mem_singM.mpr h.symm)).elim
        · exact (notMem_emptyM _ h).elim
      let cαFn : M → M := fun t' => open Classical in
        if ∀ j : M, j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j) then c ⬝ₘ consSeqM α t' else emptyM M
      have hcα_def : DefFn1 M cαFn := by
        have hcond : Def1 M (fun t' => ∀ j : M, j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j)) := by
          have h2 : Def2 M (fun t' j => j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j)) := by
            have h3 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ xs 1) = xs 2 ∧ α ∈ₘ xs 2) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 2]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.const_mem α)))
            exact (Def2.of_def1_right (Def1.mem_const m')).imp ((Definable.ex h3).iff_of_equiv fun xs => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 0 ⬝ₘ xs 1, rfl, h⟩⟩)
          exact Def1.all_of_def2 h2
        have hbranch : DefFn1 M (fun t' => c ⬝ₘ consSeqM α t') :=
          DefFn1.comp (DefFn2.fix_left defFn2_consSeqM α) (DefFn2.fix_left defFn2_appM c)
        refine (((Def2.of_def1_left hcond).and hbranch).or
          ((Def2.of_def1_left hcond.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun t' v => ?_
        dsimp only [cαFn]
        split_ifs with h
        · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun heq => Or.inl ⟨h, heq⟩⟩
        · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) (fun ⟨_, heq⟩ => heq.symm),
                 fun heq => Or.inr ⟨h, heq.symm⟩⟩
      have hcα_val : ∀ t' : M, t' ∈ₘ incTuplesM m' κ → cαFn t' ∈ₘ α := fun t' ht' => by
        dsimp only [cαFn]; split_ifs with hgt
        · have ht'_fn := (mem_incTuplesM.mp ht').1
          have ht'_Kpos : IsStrictIncSeqM m' Kpos t' := by
            have hval_Kpos : ∀ j : M, j ∈ₘ m' → (t' ⬝ₘ j) ∈ₘ Kpos := fun j hj =>
              mem_sdiffM.mpr ⟨appM_mem ht'_fn hj, fun h => notMem_emptyM _ ((mem_singM.mp h) ▸ hgt j hj)⟩
            refine ⟨⟨fun z hz => ?_, fun j hj => ?_⟩, (mem_incTuplesM.mp ht').2⟩
            · rcases mem_prodM.mp (ht'_fn.1 z hz) with ⟨j, hj, y, _, rfl⟩
              have hy_eq : (t' ⬝ₘ j) = y := appM_eq_of_mem ht'_fn hz
              exact mem_prodM.mpr ⟨j, hj, y, hy_eq ▸ hval_Kpos j hj, rfl⟩
            · obtain ⟨y, _, hmem, huniq⟩ := ht'_fn.2 j hj
              have hy_eq : (t' ⬝ₘ j) = y := appM_eq_of_mem ht'_fn hmem
              exact ⟨y, hy_eq ▸ hval_Kpos j hj, hmem, huniq⟩
          have ht_inc := consSeqM_strictInc hm' hαpos ht'_Kpos hgt
          have hlt := hreg (consSeqM α t') (mem_incTuplesM.mpr ht_inc)
          rwa [appM_consSeqM_zero hm' hαpos ht'_Kpos.1] at hlt
        · exact h0α
      let cα := mkFuncM (incTuplesM m' κ) hcα_def
      have hcα_fn : IsFuncM cα (incTuplesM m' κ) α := isFuncM_mkFuncM hcα_def hcα_val
      obtain ⟨Hα, vα, hHαU, hvα, hHα_hom⟩ := rowbottom_fin_hom hκ hU (cardLtM_of_mem_cardinal hκ hακ) m' hm' cα hcα_fn
      refine ⟨opairM Hα vα, mem_prodM.mpr ⟨Hα, hHαU, vα, hκ.1.1.1 α hακ vα hvα, rfl⟩, ?_, ?_, ?_⟩
      · rw [fstM_opairM]; exact hHαU
      · rw [sndM_opairM]; exact hvα
      · rw [fstM_opairM, sndM_opairM]
        intro t' ht' hgt
        have ht'_κ : t' ∈ₘ incTuplesM m' κ := mem_incTuplesM.mpr
          ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht').1 (hU.1.1 Hα hHαU), (mem_incTuplesM.mp ht').2⟩
        have h1 := hHα_hom t' ht'
        rw [appM_mkFuncM hcα_def hcα_val ht'_κ] at h1
        dsimp only [cαFn] at h1
        split_ifs at h1; exact h1
    let Wfn : M → M := fun α => sepM (U ×ₘ κ) (Def1.of_def2_left α hgp_def)
    have hW_def : DefFn1 M Wfn := by
      have h3 : Def3 M (fun α W p => p ∈ₘ W ↔ p ∈ₘ (U ×ₘ κ) ∧ goodP α p) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const (U ×ₘ κ))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hgp_def)))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun α W =>
        ⟨fun h => extM fun p => (mem_sepM _).trans (h p).symm,
         fun h p => by rw [← h]; exact mem_sepM _⟩
    obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def Kpos
    have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ p : M, p ∈ₘ W := by
      intro W hW
      rcases (hWfam_mem W).mp hW with ⟨α, hαpos, rfl⟩
      obtain ⟨p, hp, hgp⟩ := hex_good α hαpos
      exact ⟨p, (mem_sepM _).mpr ⟨hp, hgp⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
    let Hfn : M → M := fun α => open Classical in if α ∈ₘ Kpos then fstM (ch ⬝ₘ Wfn α) else κ
    let vfn : M → M := fun α => open Classical in if α ∈ₘ Kpos then sndM (ch ⬝ₘ Wfn α) else emptyM M
    have hHfn_def : DefFn1 M Hfn := by
      have hf : DefFn1 M (fun α => fstM (ch ⬝ₘ Wfn α)) :=
        DefFn1.comp (DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)) defFn1_fstM
      refine (((Def2.of_def1_left (Def1.mem_const Kpos)).and hf).or
        ((Def2.of_def1_left (Def1.mem_const Kpos).not).and (Def2.of_def1_right (Def1.eq_const κ)))).iff_of_equiv fun α v => ?_
      dsimp only [Hfn]; by_cases h : α ∈ₘ Kpos
      · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
    have hvfn_def : DefFn1 M vfn := by
      have hf : DefFn1 M (fun α => sndM (ch ⬝ₘ Wfn α)) :=
        DefFn1.comp (DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)) defFn1_sndM
      refine (((Def2.of_def1_left (Def1.mem_const Kpos)).and hf).or
        ((Def2.of_def1_left (Def1.mem_const Kpos).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α v => ?_
      dsimp only [vfn]; by_cases h : α ∈ₘ Kpos
      · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
    have hch_good : ∀ α : M, α ∈ₘ Kpos → goodP α (ch ⬝ₘ Wfn α) := fun α hα =>
      ((mem_sepM _).mp (hch_mem (Wfn α) ((hWfam_mem _).mpr ⟨α, hα, rfl⟩))).2
    have hHfn_U : ∀ α : M, α ∈ₘ κ → Hfn α ∈ₘ U := fun α _ => by
      dsimp only [Hfn]; split_ifs with h
      · exact (hch_good α h).1
      · exact hU.1.2.2.1
    have hvfn_lt : ∀ α : M, α ∈ₘ κ → vfn α ∈ₘ κ := fun α hακ => by
      dsimp only [vfn]; split_ifs with h
      · exact hκ.1.1.1 α hακ _ (hch_good α h).2.1
      · exact h0κ
    let HM := mkFuncM κ hHfn_def
    have hHM_fn : IsFuncM HM κ U := isFuncM_mkFuncM hHfn_def hHfn_U
    let vM := mkFuncM κ hvfn_def
    have hvM_fn : IsFuncM vM κ κ := isFuncM_mkFuncM hvfn_def hvfn_lt
    have hvM_reg : ∀ α : M, α ∈ₘ Kpos → (vM ⬝ₘ α) ∈ₘ α := fun α hα => by
      rw [appM_mkFuncM hvfn_def hvfn_lt (mem_sdiffM.mp hα).1]
      dsimp only [vfn]; simp only [hα, ↓reduceIte]
      exact (hch_good α hα).2.1
    obtain ⟨v0, B, _, hBU, hBsub, hBconst⟩ := normal_pressing_down hκ hU hKpos_U hvM_fn hvM_reg
    let H := B ∩ₘ diagInterM κ HM
    refine ⟨H, inter_mem_U hκ hU.1 hBU (diagInter_mem_normal hκ hU hHM_fn), fun t₁ t₂ ht₁ ht₂ _ => ?_⟩
    have heval : ∀ t : M, t ∈ₘ incTuplesM (succOrdM m') H → (c ⬝ₘ t) = v0 := by
      intro t ht
      have ht_inc := mem_incTuplesM.mp ht
      let α := t ⬝ₘ emptyM M
      have hαH : α ∈ₘ H := appM_mem ht_inc.1 h0m
      have hαB : α ∈ₘ B := (mem_interM.mp hαH).1
      have hαpos : α ∈ₘ Kpos := hBsub α hαB
      have hακ : α ∈ₘ κ := (mem_sdiffM.mp hαpos).1
      have hvα : sndM (ch ⬝ₘ Wfn α) = v0 := by
        have h := hBconst α hαB
        rw [appM_mkFuncM hvfn_def hvfn_lt hακ] at h
        dsimp only [vfn] at h; simp only [hαpos, ↓reduceIte] at h; exact h
      have hsj_in : ∀ j : M, j ∈ₘ m' → succOrdM j ∈ₘ succOrdM m' := fun j hj => by
        rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj))
            (isOrdinalM_mem omegaM_isOrdinal hm') with h | h | h
        · exact mem_succOrdM.mpr (Or.inr h)
        · exact mem_succOrdM.mpr (Or.inl h)
        · rcases mem_succOrdM.mp h with heq | hlt
          · exact (mem_irreflM _ (heq ▸ hj)).elim
          · exact (mem_asymmM hlt hj).elim
      have h0_lt_succ : ∀ j : M, j ∈ₘ m' → emptyM M ∈ₘ succOrdM j := fun j hj => by
        rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj) with h | h | h
        · exact mem_succOrdM.mpr (Or.inr h)
        · exact mem_succOrdM.mpr (Or.inl h)
        · exact (notMem_emptyM _ h).elim
      let t' := tailSeqM m' t
      have ht'_gt : ∀ j : M, j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j) := fun j hj => by
        rw [appM_tailSeqM hm' ht_inc.1 hj]
        exact ht_inc.2 (emptyM M) (succOrdM j) h0m (hsj_in j hj) (h0_lt_succ j hj)
      have ht'_inc : t' ∈ₘ incTuplesM m' (fstM (ch ⬝ₘ Wfn α)) := by
        rw [mem_incTuplesM]
        refine ⟨isFuncM_mkFuncM _ fun j hj => ?_, fun j₁ j₂ hj₁ hj₂ hlt => ?_⟩
        · have hvalD : (t ⬝ₘ succOrdM j) ∈ₘ diagInterM κ HM := (mem_interM.mp (appM_mem ht_inc.1 (hsj_in j hj))).2
          have hmemHM : (t ⬝ₘ succOrdM j) ∈ₘ (HM ⬝ₘ α) :=
            (mem_diagInterM.mp hvalD).2 α (ht_inc.2 (emptyM M) (succOrdM j) h0m (hsj_in j hj) (h0_lt_succ j hj))
          rw [appM_mkFuncM hHfn_def hHfn_U hακ] at hmemHM
          dsimp only [Hfn] at hmemHM; simp only [hαpos, ↓reduceIte] at hmemHM; exact hmemHM
        · rw [appM_tailSeqM hm' ht_inc.1 hj₁, appM_tailSeqM hm' ht_inc.1 hj₂]
          have hs_lt : succOrdM j₁ ∈ₘ succOrdM j₂ := by
            rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj₁))
                (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj₂) with h | h | h
            · exact mem_succOrdM.mpr (Or.inr h)
            · exact mem_succOrdM.mpr (Or.inl h)
            · rcases mem_succOrdM.mp h with heq | hlt'
              · exact (mem_irreflM _ (heq ▸ hlt)).elim
              · exact (mem_asymmM hlt' hlt).elim
          exact ht_inc.2 (succOrdM j₁) (succOrdM j₂) (hsj_in j₁ hj₁) (hsj_in j₂ hj₂) hs_lt
      rw [← consSeqM_tailSeqM hm' ht_inc.1, ← hvα]
      exact (hch_good α hαpos).2.2 t' ht'_inc ht'_gt
    rw [heval t₁ ht₁, heval t₂ ht₂]
  · intro r' hr' ih m hm hsr_m c hc hreg
    have hm_ne0 : m ≠ emptyM M := fun h => notMem_emptyM _ (h ▸ hsr_m)
    obtain ⟨m', hm', rfl⟩ := (omegaM_eq_zero_or_succ hm).resolve_left hm_ne0
    have hr'_m' : r' ∈ₘ m' := by
      rcases mem_succOrdM.mp hsr_m with heq | hlt
      · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
      · exact (isOrdinalM_mem omegaM_isOrdinal hm').1 _ hlt r' (mem_succOrdM.mpr (Or.inl rfl))
    have h0κ : emptyM M ∈ₘ κ := hκ.2 _ mem_omegaM_zero
    have hKpos_U : Kpos ∈ₘ U :=
      (hU.1.2.2.2.2.1 (singM (emptyM M)) (fun z hz => (mem_singM.mp hz) ▸ h0κ)).resolve_left
        (hU.1.2.2.2.2.2.1 (emptyM M) h0κ)
    let goodH : M → M → Prop := fun α H =>
      H ∈ₘ U ∧ ∀ t₁' t₂' : M, t₁' ∈ₘ incTuplesM m' H → t₂' ∈ₘ incTuplesM m' H →
        (∀ j : M, j ∈ₘ m' → α ∈ₘ (t₁' ⬝ₘ j)) → (∀ j : M, j ∈ₘ m' → α ∈ₘ (t₂' ⬝ₘ j)) →
        (∀ j : M, j ∈ₘ r' → (t₁' ⬝ₘ j) = (t₂' ⬝ₘ j)) →
        (c ⬝ₘ consSeqM α t₁') = (c ⬝ₘ consSeqM α t₂')
    have hgoodH_def : Def2 M goodH := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (((xs 2 ∈ₘ incTuplesM m' (xs 1) ∧ xs 3 ∈ₘ incTuplesM m' (xs 1)) ∧
            ((∀ j : M, j ∈ₘ m' → xs 0 ∈ₘ (xs 2 ⬝ₘ j)) ∧ (∀ j : M, j ∈ₘ m' → xs 0 ∈ₘ (xs 3 ⬝ₘ j)))) ∧
            ∀ j : M, j ∈ₘ r' → (xs 2 ⬝ₘ j) = (xs 3 ⬝ₘ j)) →
          (c ⬝ₘ consSeqM (xs 0) (xs 2)) = (c ⬝ₘ consSeqM (xs 0) (xs 3))) := by
        have hm2 : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ incTuplesM m' (xs 1)) := by
          have h5 : Definable M (fun xs : Fin 5 → M => incTuplesM m' (xs 1) = xs 4 ∧ xs 2 ∈ₘ xs 4) :=
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![1, 4]) (DefFn2.fix_left defFn2_incTuplesM m'))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4]) Def2.mem))
          exact (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨incTuplesM m' (xs 1), rfl, h⟩⟩
        have hm3 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ incTuplesM m' (xs 1)) := by
          have h5 : Definable M (fun xs : Fin 5 → M => incTuplesM m' (xs 1) = xs 4 ∧ xs 3 ∈ₘ xs 4) :=
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![1, 4]) (DefFn2.fix_left defFn2_incTuplesM m'))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
          exact (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨incTuplesM m' (xs 1), rfl, h⟩⟩
        have hgt2 : Definable M (fun xs : Fin 4 → M => ∀ j : M, j ∈ₘ m' → xs 0 ∈ₘ (xs 2 ⬝ₘ j)) := by
          have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ m' → xs 0 ∈ₘ (xs 2 ⬝ₘ xs 4)) := by
            have h6 : Definable M (fun xs : Fin 6 → M => (xs 2 ⬝ₘ xs 4) = xs 5 ∧ xs 0 ∈ₘ xs 5) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 5]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 5]) Def2.mem))
            exact (Definable.iff_of_equiv (fun xs => by simp)
                (Definable.reindex (g := ![4]) (Def1.mem_const m'))).imp
              ((Definable.ex h6).iff_of_equiv fun xs => by
                simp only [Fin.snoc]
                exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 2 ⬝ₘ xs 4, rfl, h⟩⟩)
          exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have hgt3 : Definable M (fun xs : Fin 4 → M => ∀ j : M, j ∈ₘ m' → xs 0 ∈ₘ (xs 3 ⬝ₘ j)) := by
          have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ m' → xs 0 ∈ₘ (xs 3 ⬝ₘ xs 4)) := by
            have h6 : Definable M (fun xs : Fin 6 → M => (xs 3 ⬝ₘ xs 4) = xs 5 ∧ xs 0 ∈ₘ xs 5) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 5]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 5]) Def2.mem))
            exact (Definable.iff_of_equiv (fun xs => by simp)
                (Definable.reindex (g := ![4]) (Def1.mem_const m'))).imp
              ((Definable.ex h6).iff_of_equiv fun xs => by
                simp only [Fin.snoc]
                exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 3 ⬝ₘ xs 4, rfl, h⟩⟩)
          exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have hagr : Definable M (fun xs : Fin 4 → M => ∀ j : M, j ∈ₘ r' → (xs 2 ⬝ₘ j) = (xs 3 ⬝ₘ j)) := by
          have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ r' → (xs 2 ⬝ₘ xs 4) = (xs 3 ⬝ₘ xs 4)) := by
            have h6 : Definable M (fun xs : Fin 6 → M => (xs 2 ⬝ₘ xs 4) = xs 5 ∧ (xs 3 ⬝ₘ xs 4) = xs 5) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 5]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 5]) defFn2_appM))
            exact (Definable.iff_of_equiv (fun xs => by simp)
                (Definable.reindex (g := ![4]) (Def1.mem_const r'))).imp
              ((Definable.ex h6).iff_of_equiv fun xs => by
                simp only [Fin.snoc]
                exact ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨xs 2 ⬝ₘ xs 4, rfl, h.symm⟩⟩)
          exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have hceq : Definable M (fun xs : Fin 4 → M =>
            (c ⬝ₘ consSeqM (xs 0) (xs 2)) = (c ⬝ₘ consSeqM (xs 0) (xs 3))) := by
          have h7 : Definable M (fun xs : Fin 7 → M =>
              ((consSeqM (xs 0) (xs 2) = xs 4 ∧ consSeqM (xs 0) (xs 3) = xs 5) ∧
                (c ⬝ₘ xs 4) = xs 6) ∧ (c ⬝ₘ xs 5) = xs 6) :=
            (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 4]) defFn2_consSeqM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 5]) defFn2_consSeqM))).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 6]) (DefFn2.fix_left defFn2_appM c)))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 6]) (DefFn2.fix_left defFn2_appM c)))
          exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨a, b, v, ⟨⟨ha, hb⟩, h1⟩, h2⟩ => ha ▸ hb ▸ h1.trans h2.symm,
                   fun h => ⟨consSeqM (xs 0) (xs 2), consSeqM (xs 0) (xs 3), c ⬝ₘ consSeqM (xs 0) (xs 2),
                     ⟨⟨rfl, rfl⟩, rfl⟩, h.symm⟩⟩
        exact (((hm2.and hm3).and (hgt2.and hgt3)).and hagr).imp hceq
      exact (Def2.of_def1_right (Def1.mem_const U)).and
        ((Definable.all (Definable.all h4)).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h t₁ t₂ h1 h2 hg1 hg2 ha => h t₁ t₂ ⟨⟨⟨h1, h2⟩, ⟨hg1, hg2⟩⟩, ha⟩,
                 fun h t₁ t₂ ⟨⟨⟨h1, h2⟩, ⟨hg1, hg2⟩⟩, ha⟩ => h t₁ t₂ h1 h2 hg1 hg2 ha⟩)
    have hex_good : ∀ α : M, α ∈ₘ Kpos → ∃ Hα : M, Hα ∈ₘ U ∧ goodH α Hα := by
      intro α hαpos
      have hακ : α ∈ₘ κ := (mem_sdiffM.mp hαpos).1
      let cαFn : M → M := fun t' => open Classical in
        if ∀ j : M, j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j) then c ⬝ₘ consSeqM α t' else emptyM M
      have hcα_def : DefFn1 M cαFn := by
        have hcond : Def1 M (fun t' => ∀ j : M, j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j)) := by
          have h2 : Def2 M (fun t' j => j ∈ₘ m' → α ∈ₘ (t' ⬝ₘ j)) := by
            have h3 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ xs 1) = xs 2 ∧ α ∈ₘ xs 2) :=
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 2]) defFn2_appM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.const_mem α)))
            exact (Def2.of_def1_right (Def1.mem_const m')).imp ((Definable.ex h3).iff_of_equiv fun xs => by
              simp only [Fin.snoc]
              exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 0 ⬝ₘ xs 1, rfl, h⟩⟩)
          exact Def1.all_of_def2 h2
        have hbranch : DefFn1 M (fun t' => c ⬝ₘ consSeqM α t') :=
          DefFn1.comp (DefFn2.fix_left defFn2_consSeqM α) (DefFn2.fix_left defFn2_appM c)
        refine (((Def2.of_def1_left hcond).and hbranch).or
          ((Def2.of_def1_left hcond.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun t' v => ?_
        dsimp only [cαFn]
        split_ifs with h
        · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun heq => Or.inl ⟨h, heq⟩⟩
        · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) (fun ⟨_, heq⟩ => heq.symm),
                 fun heq => Or.inr ⟨h, heq.symm⟩⟩
      have hcα_val : ∀ t' : M, t' ∈ₘ incTuplesM m' κ → cαFn t' ∈ₘ κ := fun t' ht' => by
        dsimp only [cαFn]; split_ifs with hgt
        · exact appM_mem hc (mem_incTuplesM.mpr (consSeqM_strictInc hm' hακ (mem_incTuplesM.mp ht') hgt))
        · exact h0κ
      let cα := mkFuncM (incTuplesM m' κ) hcα_def
      have hcα_fn : IsFuncM cα (incTuplesM m' κ) κ := isFuncM_mkFuncM hcα_def hcα_val
      have hcα_reg : ∀ t' : M, t' ∈ₘ incTuplesM m' Kpos → (cα ⬝ₘ t') ∈ₘ (t' ⬝ₘ r') := by
        intro t' ht'
        have ht'_κ : t' ∈ₘ incTuplesM m' κ := mem_incTuplesM.mpr
          ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht').1 (fun z hz => (mem_sdiffM.mp hz).1), (mem_incTuplesM.mp ht').2⟩
        rw [appM_mkFuncM hcα_def hcα_val ht'_κ]
        dsimp only [cαFn]; split_ifs with hgt
        · have ht_inc := consSeqM_strictInc hm' hαpos (mem_incTuplesM.mp ht') hgt
          have hlt := hreg (consSeqM α t') (mem_incTuplesM.mpr ht_inc)
          rwa [appM_consSeqM_succ hm' hαpos (mem_incTuplesM.mp ht').1 hr'_m'] at hlt
        · have htr_pos : (t' ⬝ₘ r') ∈ₘ Kpos := appM_mem (mem_incTuplesM.mp ht').1 hr'_m'
          obtain ⟨htr_κ, htr_ne0⟩ := mem_sdiffM.mp htr_pos
          rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem hκ.1.1 htr_κ) with h | h | h
          · exact h
          · exact (htr_ne0 (mem_singM.mpr h.symm)).elim
          · exact (notMem_emptyM _ h).elim
      obtain ⟨Hα, hHαU, hHα_dep⟩ := ih m' hm' hr'_m' cα hcα_fn hcα_reg
      refine ⟨Hα, hHαU, hHαU, fun t₁' t₂' ht₁' ht₂' hgt₁ hgt₂ hagr => ?_⟩
      have ht₁'_κ : t₁' ∈ₘ incTuplesM m' κ := mem_incTuplesM.mpr
        ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₁').1 (hU.1.1 Hα hHαU), (mem_incTuplesM.mp ht₁').2⟩
      have ht₂'_κ : t₂' ∈ₘ incTuplesM m' κ := mem_incTuplesM.mpr
        ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₂').1 (hU.1.1 Hα hHαU), (mem_incTuplesM.mp ht₂').2⟩
      have heq := hHα_dep t₁' t₂' ht₁' ht₂' hagr
      rw [appM_mkFuncM hcα_def hcα_val ht₁'_κ, appM_mkFuncM hcα_def hcα_val ht₂'_κ] at heq
      dsimp only [cαFn] at heq
      split_ifs at heq; exact heq
    let Wfn : M → M := fun α => sepM U (Def1.of_def2_left α hgoodH_def)
    have hW_def : DefFn1 M Wfn := by
      have h3 : Def3 M (fun α W H => H ∈ₘ W ↔ H ∈ₘ U ∧ goodH α H) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const U)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hgoodH_def)))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun α W =>
        ⟨fun h => extM fun H => (mem_sepM _).trans (h H).symm,
         fun h H => by rw [← h]; exact mem_sepM _⟩
    obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def Kpos
    have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ H : M, H ∈ₘ W := by
      intro W hW
      rcases (hWfam_mem W).mp hW with ⟨α, hαpos, rfl⟩
      obtain ⟨Hα, hHαU, hg⟩ := hex_good α hαpos
      exact ⟨Hα, (mem_sepM _).mpr ⟨hHαU, hg⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
    let Hfn : M → M := fun α => open Classical in if α ∈ₘ Kpos then ch ⬝ₘ Wfn α else κ
    have hHfn_def : DefFn1 M Hfn := by
      have hf : DefFn1 M (fun α => ch ⬝ₘ Wfn α) := DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)
      refine (((Def2.of_def1_left (Def1.mem_const Kpos)).and hf).or
        ((Def2.of_def1_left (Def1.mem_const Kpos).not).and (Def2.of_def1_right (Def1.eq_const κ)))).iff_of_equiv fun α v => ?_
      dsimp only [Hfn]; by_cases h : α ∈ₘ Kpos
      · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
    have hch_good : ∀ α : M, α ∈ₘ Kpos → goodH α (ch ⬝ₘ Wfn α) := fun α hα =>
      ((mem_sepM _).mp (hch_mem (Wfn α) ((hWfam_mem _).mpr ⟨α, hα, rfl⟩))).2
    have hHfn_U : ∀ α : M, α ∈ₘ κ → Hfn α ∈ₘ U := fun α _ => by
      dsimp only [Hfn]; split_ifs with h
      · exact (hch_good α h).1
      · exact hU.1.2.2.1
    let HM := mkFuncM κ hHfn_def
    have hHM_fn : IsFuncM HM κ U := isFuncM_mkFuncM hHfn_def hHfn_U
    let H := Kpos ∩ₘ diagInterM κ HM
    refine ⟨H, inter_mem_U hκ hU.1 hKpos_U (diagInter_mem_normal hκ hU hHM_fn), fun t₁ t₂ ht₁ ht₂ hagr => ?_⟩
    have ht₁_inc := mem_incTuplesM.mp ht₁
    have ht₂_inc := mem_incTuplesM.mp ht₂
    have h0m : emptyM M ∈ₘ succOrdM m' := by
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hm') with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    have h0sr : emptyM M ∈ₘ succOrdM r' := by
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hr') with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    let α := t₁ ⬝ₘ emptyM M
    have hα_eq : (t₂ ⬝ₘ emptyM M) = α := (hagr (emptyM M) h0sr).symm
    have hαpos : α ∈ₘ Kpos := (mem_interM.mp (appM_mem ht₁_inc.1 h0m)).1
    have hακ : α ∈ₘ κ := (mem_sdiffM.mp hαpos).1
    have hsj_in : ∀ j : M, j ∈ₘ m' → succOrdM j ∈ₘ succOrdM m' := fun j hj => by
      rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj))
          (isOrdinalM_mem omegaM_isOrdinal hm') with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · rcases mem_succOrdM.mp h with heq | hlt
        · exact (mem_irreflM _ (heq ▸ hj)).elim
        · exact (mem_asymmM hlt hj).elim
    have h0_lt_succ : ∀ j : M, j ∈ₘ m' → emptyM M ∈ₘ succOrdM j := fun j hj => by
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    have hmk_tail : ∀ t : M, IsStrictIncSeqM (succOrdM m') H t → (t ⬝ₘ emptyM M) = α →
        tailSeqM m' t ∈ₘ incTuplesM m' (ch ⬝ₘ Wfn α) ∧ ∀ j : M, j ∈ₘ m' → α ∈ₘ (tailSeqM m' t ⬝ₘ j) := by
      intro t ht ht0
      refine ⟨mem_incTuplesM.mpr ⟨isFuncM_mkFuncM _ fun j hj => ?_, fun j₁ j₂ hj₁ hj₂ hlt => ?_⟩, fun j hj => ?_⟩
      · have hvalD : (t ⬝ₘ succOrdM j) ∈ₘ diagInterM κ HM := (mem_interM.mp (appM_mem ht.1 (hsj_in j hj))).2
        have hα_lt : α ∈ₘ (t ⬝ₘ succOrdM j) := ht0 ▸ ht.2 (emptyM M) (succOrdM j) h0m (hsj_in j hj) (h0_lt_succ j hj)
        have hmemHM : (t ⬝ₘ succOrdM j) ∈ₘ (HM ⬝ₘ α) := (mem_diagInterM.mp hvalD).2 α hα_lt
        rw [appM_mkFuncM hHfn_def hHfn_U hακ] at hmemHM
        dsimp only [Hfn] at hmemHM; simp only [hαpos, ↓reduceIte] at hmemHM; exact hmemHM
      · rw [appM_tailSeqM hm' ht.1 hj₁, appM_tailSeqM hm' ht.1 hj₂]
        have hs_lt : succOrdM j₁ ∈ₘ succOrdM j₂ := by
          rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj₁))
              (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hm') hj₂) with h | h | h
          · exact mem_succOrdM.mpr (Or.inr h)
          · exact mem_succOrdM.mpr (Or.inl h)
          · rcases mem_succOrdM.mp h with heq | hlt'
            · exact (mem_irreflM _ (heq ▸ hlt)).elim
            · exact (mem_asymmM hlt' hlt).elim
        exact ht.2 (succOrdM j₁) (succOrdM j₂) (hsj_in j₁ hj₁) (hsj_in j₂ hj₂) hs_lt
      · rw [appM_tailSeqM hm' ht.1 hj]
        exact ht0 ▸ ht.2 (emptyM M) (succOrdM j) h0m (hsj_in j hj) (h0_lt_succ j hj)
    obtain ⟨ht₁'_inc, ht₁'_gt⟩ := hmk_tail t₁ ht₁_inc rfl
    obtain ⟨ht₂'_inc, ht₂'_gt⟩ := hmk_tail t₂ ht₂_inc hα_eq
    have hagr' : ∀ j : M, j ∈ₘ r' → (tailSeqM m' t₁ ⬝ₘ j) = (tailSeqM m' t₂ ⬝ₘ j) := fun j hj => by
      have hj_m' : j ∈ₘ m' := (isOrdinalM_mem omegaM_isOrdinal hm').1 _ hr'_m' j hj
      rw [appM_tailSeqM hm' ht₁_inc.1 hj_m', appM_tailSeqM hm' ht₂_inc.1 hj_m']
      have hsj_sr : succOrdM j ∈ₘ succOrdM r' := by
        rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hr') hj))
            (isOrdinalM_mem omegaM_isOrdinal hr') with h | h | h
        · exact mem_succOrdM.mpr (Or.inr h)
        · exact mem_succOrdM.mpr (Or.inl h)
        · rcases mem_succOrdM.mp h with heq | hlt
          · exact (mem_irreflM _ (heq ▸ hj)).elim
          · exact (mem_asymmM hlt hj).elim
      exact hagr (succOrdM j) hsj_sr
    rw [← consSeqM_tailSeqM hm' ht₁_inc.1, ← consSeqM_tailSeqM hm' ht₂_inc.1, hα_eq]
    exact (hch_good α hαpos).2 _ _ ht₁'_inc ht₂'_inc ht₁'_gt ht₂'_gt hagr'

end Shelah88
end Erdos474


