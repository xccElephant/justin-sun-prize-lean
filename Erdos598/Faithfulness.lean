/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos598.Combinatorics
public import Erdos598.Syntax
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.ZFC.Cardinal
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Soundness of `ZFC` in `ZFSet` and Exact Faithfulness of `E598_sentence` & `I1_sentence`

This module equips Mathlib's `ZFSet.{u}` with the canonical `L_ZFC`-structure `(· ∈ ·)` and
proves:

1. `zfSet_models_ZFC`: `ZFSet.{u} ⊨ ZFC`, giving unconditional `ZFC_consistent` and
   `exists_countable_ZFC_model`.
2. Full realization equivalences in `ZFSet.{u}` for all set-theoretic predicates defined in
   `Erdos598.Syntax`.
3. `erdos598_sentence_faithful`: `(ZFSet.{u} ⊨ E598_sentence) ↔ Erdos598Statement.{u}`.
4. `I1_sentence_faithful`: `(ZFSet.{u} ⊨ I1_sentence) ↔ ExistsI1.{u}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Cardinal Ordinal FirstOrder

universe u

namespace Erdos598

namespace L_ZFC

/-! ### 1. Canonical `L_ZFC`-Structure on `ZFSet` -/

/-- Canonical `L_ZFC`-structure on Mathlib's `ZFSet.{u}` interpreting `∈ₘ` as `ZFSet`'s membership. -/
instance zfSetStructure : L_ZFC.Structure ZFSet.{u} where
  funMap := fun f => PEmpty.elim f
  RelMap := fun {n} r xs =>
    match n, r with
    | 2, PUnit.unit => xs 0 ∈ xs 1

@[simp]
lemma zfSet_mem_iff (x y : ZFSet.{u}) : (x ∈ₘ y) ↔ x ∈ y := Iff.rfl

private lemma zfSet_mk_func_mem (F : ZFSet.{u}) (i : F.out.Type) :
    ZFSet.mk (F.out.Func i) ∈ F := by
  have h : ZFSet.mk (F.out.Func i) ∈ ZFSet.mk F.out :=
    ZFSet.mk_mem_iff.mpr ⟨i, PSet.Equiv.refl _⟩
  rwa [ZFSet.mk_out] at h

/-- Construct the graph of any Lean function `g : X → Y` on `ZFSet` elements as a `ZFSet`. -/
private noncomputable def zfGraph {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.{u} :=
  ZFSet.range fun i : X.out.Type =>
    ZFSet.pair (ZFSet.mk (X.out.Func i)) (g ⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩).1

private lemma mem_zfGraph_iff {X Y : ZFSet.{u}} (g : X → Y) (p : ZFSet.{u}) :
    p ∈ zfGraph g ↔ ∃ x : X, p = ZFSet.pair x.1 (g x).1 := by
  simp only [zfGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    have hx' := hx
    rw [← ZFSet.mk_out X, ← ZFSet.mk_out x, ZFSet.mk_mem_iff] at hx'
    rcases hx' with ⟨i, hi⟩
    have heq : ZFSet.mk (X.out.Func i) = x := by
      rw [← ZFSet.mk_out x]
      exact ZFSet.sound hi.symm
    refine ⟨i, ?_⟩
    have hsub : (⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩ : X) = ⟨x, hx⟩ :=
      Subtype.ext heq
    rw [hsub]
    exact congrArg (fun a => ZFSet.pair a _) heq

private lemma zfGraph_isFunc {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.IsFunc X Y (zfGraph g) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases (mem_zfGraph_iff g p).mp hp with ⟨x, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨x.2, (g x).2⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, (mem_zfGraph_iff g _).mpr ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    intro y hy
    rcases (mem_zfGraph_iff g _).mp hy with ⟨x', hx'⟩
    have hx_eq : x = x'.1 := (ZFSet.pair_inj.mp hx').1
    have hy_eq : y = (g x').1 := (ZFSet.pair_inj.mp hx').2
    have hsub : x' = ⟨x, hx⟩ := Subtype.ext hx_eq.symm
    rw [hy_eq, hsub]

/-- Extract the underlying Lean function `X → Y` from a `ZFSet` function `f`. -/
noncomputable def zfToFun {X Y f : ZFSet.{u}} (hf : ZFSet.IsFunc X Y f) : X → Y :=
  fun x =>
    have hex : ∃ y, ZFSet.pair x.1 y ∈ f := (hf.2 x.1 x.2).exists
    let y := Classical.choose hex
    have hyf : ZFSet.pair x.1 y ∈ f := Classical.choose_spec hex
    have hyY : y ∈ Y := (ZFSet.pair_mem_prod.mp (hf.1 hyf)).2
    ⟨y, hyY⟩

private lemma pair_mem_iff_zfToFun {X Y f : ZFSet.{u}} (hf : ZFSet.IsFunc X Y f)
    (x : X) (y : ZFSet.{u}) :
    ZFSet.pair x.1 y ∈ f ↔ y = (zfToFun hf x).1 := by
  have hspec : ZFSet.pair x.1 (zfToFun hf x).1 ∈ f :=
    Classical.choose_spec (hf.2 x.1 x.2).exists
  constructor
  · intro h
    exact (hf.2 x.1 x.2).unique h hspec
  · rintro rfl
    exact hspec

/-- Subsets of `X : ZFSet.{u}` correspond bijectively to elements of `ZFSet.powerset X`. -/
private noncomputable def zfOfSet {X : ZFSet.{u}} (S : Set X) : ZFSet.{u} :=
  X.sep fun x => ∃ hx : x ∈ X, ⟨x, hx⟩ ∈ S

private lemma mem_zfOfSet_iff {X : ZFSet.{u}} (S : Set X) (x : ZFSet.{u}) :
    x ∈ zfOfSet S ↔ ∃ hx : x ∈ X, ⟨x, hx⟩ ∈ S := by
  simp only [zfOfSet, ZFSet.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private lemma zfOfSet_subset {X : ZFSet.{u}} (S : Set X) : zfOfSet S ⊆ X :=
  fun _ hx => (mem_zfOfSet_iff S _).mp hx |>.1

/-- Convert `x : ZFSet.{u}` to a `Type u` via `Shrink x`. -/
private lemma card_le_iff_exists_inj {X Y : ZFSet.{u}} :
    X.card ≤ Y.card ↔ ∃ g : X → Y, Function.Injective g := by
  constructor
  · intro h
    have h' : #(Shrink.{u} X) ≤ #(Shrink.{u} Y) := h
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h'
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact ⟨fun x => eY.symm (f (eX x)),
      eY.symm.injective.comp (f.injective.comp eX.injective)⟩
  · rintro ⟨g, hg⟩
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact Cardinal.mk_le_of_injective (eY.injective.comp (hg.comp eX.symm.injective))

private lemma card_eq_iff_exists_bij {X Y : ZFSet.{u}} :
    X.card = Y.card ↔ ∃ g : X → Y, Function.Bijective g := by
  constructor
  · intro h
    have h' : #(Shrink.{u} X) = #(Shrink.{u} Y) := h
    obtain ⟨f⟩ := Cardinal.eq.mp h'
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    let e : X ≃ Y := eX.trans (f.trans eY.symm)
    exact ⟨e, e.bijective⟩
  · rintro ⟨g, hg⟩
    let e : X ≃ Y := Equiv.ofBijective g hg
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact Cardinal.mk_congr (eX.symm.trans (e.trans eY))

/-! ### 2. Realization of Set-Theoretic Predicates in `ZFSet` -/

lemma zfSet_opair_iff (p a b : ZFSet.{u}) :
    (∃ s₁ s₂ : ZFSet.{u},
      (∀ z, z ∈ s₁ ↔ z = a) ∧
      (∀ z, z ∈ s₂ ↔ z = a ∨ z = b) ∧
      (∀ z, z ∈ p ↔ z = s₁ ∨ z = s₂)) ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s₁, s₂, h₁, h₂, h₃⟩
    have hs₁ : s₁ = ({a} : ZFSet.{u}) := by ext z; simp [h₁]
    have hs₂ : s₂ = ({a, b} : ZFSet.{u}) := by ext z; simp [h₂]
    subst hs₁ hs₂
    ext z
    simp [ZFSet.pair, h₃]
  · rintro rfl
    refine ⟨{a}, {a, b}, ?_, ?_, ?_⟩
    · intro z; simp
    · intro z; simp
    · intro z; simp [ZFSet.pair]

@[simp]
lemma zfSet_realize_opairF {n : ℕ} (p a b : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (opairF p a b).Realize v xs ↔ xs p = ZFSet.pair (xs a) (xs b) := by
  simpa using zfSet_opair_iff (xs p) (xs a) (xs b)

@[simp]
lemma zfSet_realize_memOpairF {n : ℕ} (r a b : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (memOpairF r a b).Realize v xs ↔ ZFSet.pair (xs a) (xs b) ∈ xs r := by
  simp only [realize_memOpairF, zfSet_mem_iff, zfSet_opair_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro h; exact ⟨ZFSet.pair (xs a) (xs b), h, rfl⟩

@[simp]
lemma zfSet_realize_isFuncF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFuncF f X Y).Realize v xs ↔ ZFSet.IsFunc (xs X) (xs Y) (xs f) := by
  simp only [isFuncF, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, zfSet_realize_opairF,
    zfSet_realize_memOpairF, realize_eqF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc, ZFSet.IsFunc, ZFSet.subset_def, ZFSet.mem_prod]
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx => ?_⟩
    obtain ⟨y, _, hxy, huniq⟩ := htot x hx
    exact ⟨y, hxy, fun y' hy' => huniq y' hy'⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx => ?_⟩
    obtain ⟨y, hxy, huniq⟩ := htot x hx
    obtain ⟨_, _, b, hbY, heq⟩ := hsub (ZFSet.pair x y) hxy
    have hby : b = y := (ZFSet.pair_inj.mp heq).2.symm
    exact ⟨y, hby ▸ hbY, hxy, fun y' hxy' => huniq y' hxy'⟩

@[simp]
lemma zfSet_realize_isInjF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInjF f X Y).Realize v xs ↔
      ZFSet.IsFunc (xs X) (xs Y) (xs f) ∧
      ∀ x₁ ∈ xs X, ∀ x₂ ∈ xs X, ∀ y ∈ xs Y,
        ZFSet.pair x₁ y ∈ xs f → ZFSet.pair x₂ y ∈ xs f → x₁ = x₂ := by
  simp only [isInjF, BoundedFormula.realize_inf, zfSet_realize_isFuncF, realize_ballF,
    BoundedFormula.realize_imp, zfSet_realize_memOpairF, realize_eqF, zfSet_mem_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hf, hinj⟩
    exact ⟨hf, fun x₁ hx₁ x₂ hx₂ y hy h₁ h₂ => hinj x₁ hx₁ x₂ hx₂ y hy ⟨h₁, h₂⟩⟩
  · rintro ⟨hf, hinj⟩
    exact ⟨hf, fun x₁ hx₁ x₂ hx₂ y hy ⟨h₁, h₂⟩ => hinj x₁ hx₁ x₂ hx₂ y hy h₁ h₂⟩

@[simp]
lemma zfSet_realize_isBijF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isBijF f X Y).Realize v xs ↔
      ZFSet.IsFunc (xs X) (xs Y) (xs f) ∧
      (∀ x₁ ∈ xs X, ∀ x₂ ∈ xs X, ∀ y ∈ xs Y,
        ZFSet.pair x₁ y ∈ xs f → ZFSet.pair x₂ y ∈ xs f → x₁ = x₂) ∧
      (∀ y ∈ xs Y, ∃ x ∈ xs X, ZFSet.pair x y ∈ xs f) := by
  simp only [isBijF, BoundedFormula.realize_inf, zfSet_realize_isInjF, realize_ballF,
    realize_bexF, zfSet_realize_memOpairF, zfSet_mem_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  tauto

@[simp]
lemma zfSet_realize_cardLeF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardLeF X Y).Realize v xs ↔ (xs X).card ≤ (xs Y).card := by
  simp only [cardLeF, BoundedFormula.realize_ex, zfSet_realize_isInjF, z0,
    Fin.snoc_last, Fin.snoc_castSucc, card_le_iff_exists_inj]
  constructor
  · rintro ⟨f, hfn, hinj⟩
    refine ⟨zfToFun hfn, fun x₁ x₂ heq => Subtype.ext ?_⟩
    have h₁ : ZFSet.pair x₁.1 (zfToFun hfn x₁).1 ∈ f :=
      (pair_mem_iff_zfToFun hfn x₁ _).mpr rfl
    have h₂ : ZFSet.pair x₂.1 (zfToFun hfn x₁).1 ∈ f := by
      rw [heq]; exact (pair_mem_iff_zfToFun hfn x₂ _).mpr rfl
    exact hinj x₁.1 x₁.2 x₂.1 x₂.2 (zfToFun hfn x₁).1 (zfToFun hfn x₁).2 h₁ h₂
  · rintro ⟨g, hg⟩
    refine ⟨zfGraph g, zfGraph_isFunc g, fun x₁ hx₁ x₂ hx₂ y _ h₁ h₂ => ?_⟩
    rcases (mem_zfGraph_iff g _).mp h₁ with ⟨a₁, ha₁⟩
    rcases (mem_zfGraph_iff g _).mp h₂ with ⟨a₂, ha₂⟩
    have hx₁_eq : x₁ = a₁.1 := (ZFSet.pair_inj.mp ha₁).1
    have hy₁_eq : y = (g a₁).1 := (ZFSet.pair_inj.mp ha₁).2
    have hx₂_eq : x₂ = a₂.1 := (ZFSet.pair_inj.mp ha₂).1
    have hy₂_eq : y = (g a₂).1 := (ZFSet.pair_inj.mp ha₂).2
    have hga : g a₁ = g a₂ := Subtype.ext (hy₁_eq.symm.trans hy₂_eq)
    rw [hx₁_eq, hx₂_eq, hg hga]

@[simp]
lemma zfSet_realize_cardEqF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardEqF X Y).Realize v xs ↔ (xs X).card = (xs Y).card := by
  simp only [cardEqF, BoundedFormula.realize_ex, zfSet_realize_isBijF, z0,
    Fin.snoc_last, Fin.snoc_castSucc, card_eq_iff_exists_bij]
  constructor
  · rintro ⟨f, hfn, hinj, hsurj⟩
    refine ⟨zfToFun hfn, fun x₁ x₂ heq => Subtype.ext ?_, fun y => ?_⟩
    · have h₁ : ZFSet.pair x₁.1 (zfToFun hfn x₁).1 ∈ f :=
        (pair_mem_iff_zfToFun hfn x₁ _).mpr rfl
      have h₂ : ZFSet.pair x₂.1 (zfToFun hfn x₁).1 ∈ f := by
        rw [heq]; exact (pair_mem_iff_zfToFun hfn x₂ _).mpr rfl
      exact hinj x₁.1 x₁.2 x₂.1 x₂.2 (zfToFun hfn x₁).1 (zfToFun hfn x₁).2 h₁ h₂
    · obtain ⟨x, hxX, hxy⟩ := hsurj y.1 y.2
      exact ⟨⟨x, hxX⟩, Subtype.ext ((pair_mem_iff_zfToFun hfn ⟨x, hxX⟩ y.1).mp hxy).symm⟩
  · rintro ⟨g, hinj, hsurj⟩
    refine ⟨zfGraph g, zfGraph_isFunc g, fun x₁ _ x₂ _ y _ h₁ h₂ => ?_, fun y hyY => ?_⟩
    · rcases (mem_zfGraph_iff g _).mp h₁ with ⟨a₁, ha₁⟩
      rcases (mem_zfGraph_iff g _).mp h₂ with ⟨a₂, ha₂⟩
      have hga : g a₁ = g a₂ :=
        Subtype.ext ((ZFSet.pair_inj.mp ha₁).2.symm.trans (ZFSet.pair_inj.mp ha₂).2)
      rw [(ZFSet.pair_inj.mp ha₁).1, (ZFSet.pair_inj.mp ha₂).1, hinj hga]
    · obtain ⟨x, hx⟩ := hsurj ⟨y, hyY⟩
      exact ⟨x.1, x.2, (mem_zfGraph_iff g _).mpr ⟨x, by rw [congrArg Subtype.val hx]⟩⟩

@[simp]
lemma zfSet_realize_cardLtF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardLtF X Y).Realize v xs ↔ (xs X).card < (xs Y).card := by
  simp [cardLtF, lt_iff_le_and_ne]

@[simp]
lemma zfSet_realize_isTransitiveF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isTransitiveF x).Realize v xs ↔ (xs x).IsTransitive := by
  simp [isTransitiveF, ZFSet.IsTransitive, ZFSet.subset_def]

@[simp]
lemma zfSet_realize_isOrdinalF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isOrdinalF x).Realize v xs ↔ (xs x).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_trichotomous]
  simp only [isOrdinalF, BoundedFormula.realize_inf, zfSet_realize_isTransitiveF,
    realize_ballF, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, realize_memF, realize_eqF, zfSet_mem_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨htrans, _⟩, _⟩, htrich⟩
    refine ⟨htrans, Std.trichotomous_of_rel_or_eq_or_rel_swap (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rcases htrich a ha b hb with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h))⟩
  · rintro ⟨htrans, htrich⟩
    have hord : (xs x).IsOrdinal := ZFSet.isOrdinal_iff_trichotomous.mpr ⟨htrans, htrich⟩
    refine ⟨⟨⟨htrans, fun a _ => ZFSet.mem_irrefl a⟩,
      fun a _ b _ c hc ⟨hab, hbc⟩ => (hord.mem hc).mem_trans hab hbc⟩, fun a ha b hb => ?_⟩
    rcases ZFSet.IsOrdinal.mem_trichotomous (hord.mem ha) (hord.mem hb) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

@[simp]
lemma zfSet_realize_isLimitOrdF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isLimitOrdF x).Realize v xs ↔ (xs x).IsOrdinal ∧ Order.IsSuccLimit (xs x).rank := by
  simp only [isLimitOrdF, BoundedFormula.realize_inf, zfSet_realize_isOrdinalF,
    BoundedFormula.realize_ex, realize_ballF, realize_bexF, realize_memF, zfSet_mem_iff,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hord, ⟨a, ha⟩⟩, hopen⟩
    refine ⟨hord, ⟨?_, ?_⟩⟩
    · rw [isMin_iff_eq_bot, Ordinal.bot_eq_zero]
      intro h0
      have hxe : xs x = ∅ := by
        rw [← hord.toZFSet_rank_eq, h0, Ordinal.toZFSet_zero]
      rw [hxe] at ha
      exact ZFSet.notMem_empty a ha
    · intro b hb
      have hb_lt : b < (xs x).rank := lt_of_le_of_ne hb.le hb.ne
      have hb_mem : b.toZFSet ∈ xs x := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb_lt
      obtain ⟨c, hc, hbc⟩ := hopen b.toZFSet hb_mem
      have hc_ord : c.IsOrdinal := hord.mem hc
      have hlt₁ : b < c.rank := by
        rw [← Ordinal.rank_toZFSet b]
        exact (ZFSet.IsOrdinal.rank_lt_iff_mem (ZFSet.isOrdinal_toZFSet b) hc_ord).mpr hbc
      have hlt₂ : c.rank < (xs x).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem hc_ord hord).mpr hc
      exact not_lt_of_ge (hb.le_of_lt hlt₂) hlt₁
  · rintro ⟨hord, hlim⟩
    have hpos : 0 < (xs x).rank := by
      have hne : (xs x).rank ≠ 0 := by
        intro h0
        exact hlim.not_isMin (h0 ▸ isMin_bot)
      exact pos_iff_ne_zero.mpr hne
    refine ⟨⟨hord, ⟨(0 : Ordinal.{u}).toZFSet, ?_⟩⟩, ?_⟩
    · rw [← hord.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hpos
    · intro a ha
      have ha_ord : a.IsOrdinal := hord.mem ha
      have ha_lt : a.rank < (xs x).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord hord).mpr ha
      have hsucc_lt : a.rank + 1 < (xs x).rank := hlim.succ_lt ha_lt
      refine ⟨(a.rank + 1).toZFSet, ?_, ?_⟩
      · rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hsucc_lt
      · have hlt_a : a.rank < a.rank + 1 := Order.lt_succ a.rank
        have hmem_a : a.rank.toZFSet ∈ (a.rank + 1).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt_a
        rwa [ha_ord.toZFSet_rank_eq] at hmem_a

@[simp]
lemma zfSet_realize_isOmegaF {n : ℕ} (w : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isOmegaF w).Realize v xs ↔ xs w = (ω : Ordinal.{u}).toZFSet := by
  simp only [isOmegaF, BoundedFormula.realize_inf, zfSet_realize_isLimitOrdF, realize_ballF,
    BoundedFormula.realize_not, zfSet_mem_iff, z0, Fin.snoc_last]
  constructor
  · rintro ⟨⟨hord, hlim⟩, hmin⟩
    rw [← hord.toZFSet_rank_eq]
    congr 1
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hmem : (ω : Ordinal.{u}).toZFSet ∈ xs w := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      exact hmin _ hmem ⟨ZFSet.isOrdinal_toZFSet ω, by
        rw [Ordinal.rank_toZFSet]; exact Ordinal.isSuccLimit_omega0⟩
    · exact Ordinal.omega0_le_of_isSuccLimit hlim
  · intro hw
    rw [hw]
    refine ⟨⟨ZFSet.isOrdinal_toZFSet ω, by
      rw [Ordinal.rank_toZFSet]; exact Ordinal.isSuccLimit_omega0⟩, ?_⟩
    intro a ha ⟨ha_ord, ha_lim⟩
    have hlt : a.rank < ω := by
      rw [← Ordinal.rank_toZFSet (ω : Ordinal.{u})]
      exact (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord (ZFSet.isOrdinal_toZFSet ω)).mpr ha
    exact not_le_of_gt hlt (Ordinal.omega0_le_of_isSuccLimit ha_lim)

@[simp]
lemma zfSet_realize_isFiniteF {n : ℕ} (A : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFiniteF A).Realize v xs ↔ (xs A).card < ℵ₀ := by
  simp only [isFiniteF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_isOmegaF, realize_bexF, zfSet_realize_cardEqF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨_, rfl, k, hk, hcard⟩
    rw [Ordinal.mem_toZFSet_iff] at hk
    rcases hk with ⟨a, ha, rfl⟩
    rw [hcard, Ordinal.card_toZFSet]
    exact Ordinal.card_lt_aleph0.mpr ha
  · intro hlt
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
    refine ⟨(ω : Ordinal.{u}).toZFSet, rfl, (m : Ordinal.{u}).toZFSet, ?_, ?_⟩
    · rw [Ordinal.toZFSet_mem_toZFSet_iff]
      exact Ordinal.natCast_lt_omega0 m
    · rw [hm, Ordinal.card_toZFSet, Ordinal.card_nat]

@[simp]
lemma zfSet_realize_isInfiniteF {n : ℕ} (Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInfiniteF Y).Realize v xs ↔ ℵ₀ ≤ (xs Y).card := by
  simp [isInfiniteF]

@[simp]
lemma zfSet_realize_isCardinalF {n : ℕ} (k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isCardinalF k).Realize v xs ↔ (xs k).IsOrdinal ∧ (xs k).rank.IsInitial := by
  simp only [isCardinalF, BoundedFormula.realize_inf, zfSet_realize_isOrdinalF,
    realize_ballF, BoundedFormula.realize_not, zfSet_realize_cardEqF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hord, hinit⟩
    refine ⟨hord, ?_⟩
    rw [Ordinal.IsInitial]
    apply le_antisymm (Cardinal.ord_card_le _)
    by_contra hlt
    push Not at hlt
    have hmem : (xs k).rank.card.ord.toZFSet ∈ xs k := by
      have h1 : (xs k).rank.card.ord.toZFSet ∈ (xs k).rank.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      rwa [hord.toZFSet_rank_eq] at h1
    apply hinit _ hmem
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
    have h2 : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    exact h2.symm
  · rintro ⟨hord, hinit⟩
    refine ⟨hord, fun a ha hcard => ?_⟩
    have ha_ord : a.IsOrdinal := hord.mem ha
    have hlt : a.rank < (xs k).rank :=
      (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord hord).mpr ha
    have hcard_a : a.card = a.rank.card := by
      conv_lhs => rw [← ha_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hcard_k : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hc_eq : a.rank.card = (xs k).rank.card := by rw [← hcard_a, hcard, hcard_k]
    have hle : (xs k).rank ≤ a.rank := by
      rw [← hinit.ord_card, ← hc_eq]
      exact Cardinal.ord_card_le a.rank
    exact not_lt_of_ge hle hlt

@[simp]
lemma zfSet_realize_isInfCardinalF {n : ℕ} (k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInfCardinalF k).Realize v xs ↔
      (xs k).IsOrdinal ∧ (xs k).rank.IsInitial ∧ ℵ₀ ≤ (xs k).card := by
  simp only [isInfCardinalF, BoundedFormula.realize_inf, zfSet_realize_isCardinalF,
    BoundedFormula.realize_ex, zfSet_realize_isOmegaF, realize_subF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hord, hinit⟩, _, rfl, hsub⟩
    refine ⟨hord, hinit, ?_⟩
    have hle : (ω : Ordinal.{u}).toZFSet.card ≤ (xs k).card := ZFSet.card_mono hsub
    simpa [Ordinal.card_toZFSet] using hle
  · rintro ⟨hord, hinit, hinf⟩
    refine ⟨⟨hord, hinit⟩, (ω : Ordinal.{u}).toZFSet, rfl, ?_⟩
    have hle : ω ≤ (xs k).rank := by
      have hcard_k : (xs k).card = (xs k).rank.card := by
        conv_lhs => rw [← hord.toZFSet_rank_eq]
        exact Ordinal.card_toZFSet _
      have hcard : ℵ₀ ≤ (xs k).rank.card := hcard_k ▸ hinf
      calc ω = (ℵ₀ : Cardinal.{u}).ord := Cardinal.ord_aleph0.symm
        _ ≤ (xs k).rank.card.ord := Cardinal.ord_le_ord.mpr hcard
        _ ≤ (xs k).rank := Cardinal.ord_card_le _
    have hsub : (ω : Ordinal.{u}).toZFSet ⊆ (xs k).rank.toZFSet :=
      Ordinal.toZFSet_subset_toZFSet_iff.mpr hle
    rw [hord.toZFSet_rank_eq] at hsub
    exact fun z hz => hsub hz

@[simp]
lemma zfSet_realize_isSuccCardF {n : ℕ} (s k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isSuccCardF s k).Realize v xs ↔
      (xs s).IsOrdinal ∧ (xs k).IsOrdinal ∧ (xs s).rank.IsInitial ∧ (xs k).rank.IsInitial ∧
      (xs s).card = Order.succ (xs k).card := by
  simp only [isSuccCardF, BoundedFormula.realize_inf, zfSet_realize_isCardinalF,
    realize_memF, realize_ballF, BoundedFormula.realize_imp, realize_subF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨⟨hs_ord, hs_init⟩, ⟨hk_ord, hk_init⟩⟩, hks⟩, hmin⟩
    refine ⟨hs_ord, hk_ord, hs_init, hk_init, ?_⟩
    have hs_card : (xs s).card = (xs s).rank.card := by
      conv_lhs => rw [← hs_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hk_card : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hk_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hlt_rk : (xs k).rank < (xs s).rank :=
      (ZFSet.IsOrdinal.rank_lt_iff_mem hk_ord hs_ord).mpr hks
    have hlt_c : (xs k).card < (xs s).card := by
      rw [hs_card, hk_card]
      exact (hs_init.card_lt_card).mpr hlt_rk
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hsucc_lt : (Order.succ (xs k).card).ord < (xs s).rank := by
        rw [← hs_init.ord_card, ← hs_card]
        exact Cardinal.ord_lt_ord.mpr hgt
      have hmem : (Order.succ (xs k).card).ord.toZFSet ∈ xs s := by
        have h1 : (Order.succ (xs k).card).ord.toZFSet ∈ (xs s).rank.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hsucc_lt
        rwa [hs_ord.toZFSet_rank_eq] at h1
      have hsub := hmin _ hmem ⟨ZFSet.isOrdinal_toZFSet _, by
        rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _⟩
      have hle_c : Order.succ (xs k).card ≤ (xs k).card := by
        have h1 := ZFSet.card_mono hsub
        simp [Ordinal.card_toZFSet] at h1
      exact not_lt_of_ge hle_c (Order.lt_succ _)
    · exact Order.succ_le_of_lt hlt_c
  · rintro ⟨hs_ord, hk_ord, hs_init, hk_init, hsucc⟩
    have hs_card : (xs s).card = (xs s).rank.card := by
      conv_lhs => rw [← hs_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hk_card : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hk_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    refine ⟨⟨⟨⟨hs_ord, hs_init⟩, ⟨hk_ord, hk_init⟩⟩, ?_⟩, ?_⟩
    · rw [← ZFSet.IsOrdinal.rank_lt_iff_mem hk_ord hs_ord]
      rw [← hs_init.card_lt_card, ← hs_card, ← hk_card, hsucc]
      exact Order.lt_succ _
    · intro c hcs ⟨hc_ord, hc_init⟩
      have hlt_rk : c.rank < (xs s).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem hc_ord hs_ord).mpr hcs
      have hlt_c : c.rank.card < (xs s).card := by
        rw [hs_card]; exact (hs_init.card_lt_card).mpr hlt_rk
      rw [hsucc] at hlt_c
      have hle_c : c.rank.card ≤ (xs k).rank.card := by
        rw [← hk_card]; exact Order.le_of_lt_succ hlt_c
      have hle_rk : c.rank ≤ (xs k).rank := by
        rw [← hc_init.ord_card, ← hk_init.ord_card]
        exact Cardinal.ord_le_ord.mpr hle_c
      exact (ZFSet.IsOrdinal.rank_le_iff_subset hc_ord hk_ord).mp hle_rk

@[simp]
lemma zfSet_realize_isAlephOmegaF {n : ℕ} (k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isAlephOmegaF k).Realize v xs ↔ xs k = (ℵ_ (ω : Ordinal.{u})).ord.toZFSet := by
  simp only [isAlephOmegaF, BoundedFormula.realize_inf, zfSet_realize_isOrdinalF,
    BoundedFormula.realize_ex, zfSet_realize_isOmegaF, zfSet_realize_isFuncF,
    realize_emptyF, zfSet_realize_memOpairF, realize_ballF, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_isSuccOrdF, zfSet_realize_isSuccCardF,
    BoundedFormula.realize_iff, realize_memF, realize_bexF, zfSet_mem_iff,
    z0, z1, z2, z3, z4, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hk_ord, _, rfl, seq, ⟨⟨⟨hseq_fn, ⟨e, he_empty, he_val⟩⟩, hstep⟩, hunion⟩⟩
    have he_eq : e = (0 : Ordinal.{u}).toZFSet := by
      rw [Ordinal.toZFSet_zero]; ext z; simp [he_empty z]
    subst he_eq
    have hseq_nat : ∀ m : ℕ, ZFSet.pair (m : Ordinal.{u}).toZFSet
        (ℵ_ (m : Ordinal.{u})).ord.toZFSet ∈ seq := by
      intro m
      induction m with
      | zero =>
        simpa [Cardinal.aleph_zero, Cardinal.ord_aleph0] using he_val
      | succ m ih =>
        have hm_mem : (m : Ordinal.{u}).toZFSet ∈ (ω : Ordinal.{u}).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)
        have hm1_mem : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ (ω : Ordinal.{u}).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (m + 1))
        obtain ⟨c', hc'_mem, _⟩ := hseq_fn.2 _ hm1_mem
        have hsucc_ord : ∀ z : ZFSet.{u}, z ∈ ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ↔
            z ∈ (m : Ordinal.{u}).toZFSet ∨ z = (m : Ordinal.{u}).toZFSet := by
          intro z
          have : ((m + 1 : ℕ) : Ordinal.{u}) = (m : Ordinal.{u}) + 1 := by norm_cast
          rw [this, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff, or_comm]
        have ⟨hc'_ord, _, hc'_init, _, hc'_card⟩ :=
          hstep _ hm_mem _ hsucc_ord _ ih _ hc'_mem
        have hc'_eq : c' = (ℵ_ ((m + 1 : ℕ) : Ordinal.{u})).ord.toZFSet := by
          rw [← hc'_ord.toZFSet_rank_eq, ← hc'_init.ord_card]
          congr 1
          have h1 : c'.rank.card = c'.card := by
            conv_rhs => rw [← hc'_ord.toZFSet_rank_eq]
            exact (Ordinal.card_toZFSet _).symm
          rw [h1, hc'_card, Ordinal.card_toZFSet, Cardinal.card_ord, Cardinal.succ_aleph]
          norm_cast
        rwa [← hc'_eq]
    ext x
    rw [hunion x, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨m_set, hm_mem, c, hmc, hxc⟩
      rw [Ordinal.mem_toZFSet_iff] at hm_mem
      rcases hm_mem with ⟨a, ha, rfl⟩
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha
      have hc_eq : c = (ℵ_ (m : Ordinal.{u})).ord.toZFSet :=
        (hseq_fn.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)).unique hmc (hseq_nat m)
      rw [hc_eq, Ordinal.mem_toZFSet_iff] at hxc
      rcases hxc with ⟨β, hβ, rfl⟩
      refine ⟨β, lt_trans hβ ?_, rfl⟩
      exact Cardinal.ord_lt_ord.mpr (Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 m))
    · rintro ⟨β, hβ, rfl⟩
      have hβ_card : β.card < ℵ_ (ω : Ordinal.{u}) := Cardinal.lt_ord.mp hβ
      rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0] at hβ_card
      have hne_iio : Nonempty (Iio (ω : Ordinal.{u})) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
      have hbdd : BddAbove (Set.range fun a : Iio (ω : Ordinal.{u}) => ℵ_ a.1) :=
        ⟨ℵ_ ω, by rintro _ ⟨a, rfl⟩; exact Cardinal.aleph_le_aleph.mpr a.2.le⟩
      obtain ⟨⟨a, ha⟩, hlt⟩ := (lt_ciSup_iff hbdd).mp hβ_card
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha
      refine ⟨(m : Ordinal.{u}).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m),
        (ℵ_ (m : Ordinal.{u})).ord.toZFSet, hseq_nat m, ?_⟩
      rw [Ordinal.toZFSet_mem_toZFSet_iff]
      exact Cardinal.lt_ord.mpr hlt
  · intro hk_eq
    rw [hk_eq]
    refine ⟨ZFSet.isOrdinal_toZFSet _, (ω : Ordinal.{u}).toZFSet, rfl, ?_⟩
    let seq : ZFSet.{u} := ZFSet.range fun m : ℕ =>
      ZFSet.pair (m : Ordinal.{u}).toZFSet (ℵ_ (m : Ordinal.{u})).ord.toZFSet
    have hmem_seq : ∀ p : ZFSet.{u}, p ∈ seq ↔
        ∃ m : ℕ, p = ZFSet.pair (m : Ordinal.{u}).toZFSet (ℵ_ (m : Ordinal.{u})).ord.toZFSet :=
      fun p => by simp [seq, ZFSet.mem_range, eq_comm]
    have hseq_fn : ZFSet.IsFunc (ω : Ordinal.{u}).toZFSet (ℵ_ (ω : Ordinal.{u})).ord.toZFSet seq := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases (hmem_seq p).mp hp with ⟨m, rfl⟩
        exact ZFSet.pair_mem_prod.mpr
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m),
           Ordinal.toZFSet_mem_toZFSet_iff.mpr
             (Cardinal.ord_lt_ord.mpr (Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 m)))⟩
      · intro x hx
        rw [Ordinal.mem_toZFSet_iff] at hx
        rcases hx with ⟨a, ha, rfl⟩
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha
        refine ⟨(ℵ_ (m : Ordinal.{u})).ord.toZFSet, (hmem_seq _).mpr ⟨m, rfl⟩, ?_⟩
        intro y hy
        rcases (hmem_seq _).mp hy with ⟨m', hm'⟩
        have h1 : (m : Ordinal.{u}).toZFSet = (m' : Ordinal.{u}).toZFSet :=
          (ZFSet.pair_inj.mp hm').1
        have hm_eq : m = m' := Nat.cast_injective (Ordinal.toZFSet_injective h1)
        rw [(ZFSet.pair_inj.mp hm').2, hm_eq]
    refine ⟨seq, ⟨⟨⟨hseq_fn, ⟨∅, fun a => ZFSet.notMem_empty a, ?_⟩⟩, ?_⟩, ?_⟩⟩
    · have : (∅ : ZFSet.{u}) = ((0 : ℕ) : Ordinal.{u}).toZFSet := by simp
      rw [this]
      simpa [Cardinal.aleph_zero, Cardinal.ord_aleph0] using (hmem_seq _).mpr ⟨0, rfl⟩
    · intro x hx x' hx' c hc c' hc'
      rcases (hmem_seq _).mp hc with ⟨m, hm⟩
      rcases (hmem_seq _).mp hc' with ⟨m', hm'⟩
      have hx_eq : x = (m : Ordinal.{u}).toZFSet := (ZFSet.pair_inj.mp hm).1
      have hc_eq : c = (ℵ_ (m : Ordinal.{u})).ord.toZFSet := (ZFSet.pair_inj.mp hm).2
      have hx'_eq : x' = (m' : Ordinal.{u}).toZFSet := (ZFSet.pair_inj.mp hm').1
      have hc'_eq : c' = (ℵ_ (m' : Ordinal.{u})).ord.toZFSet := (ZFSet.pair_inj.mp hm').2
      have hm'_eq : m' = m + 1 := by
        have h1 : x' = ((m + 1 : ℕ) : Ordinal.{u}).toZFSet := by
          ext z
          rw [hx' z, hx_eq]
          have : ((m + 1 : ℕ) : Ordinal.{u}) = (m : Ordinal.{u}) + 1 := by norm_cast
          rw [this, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff, or_comm]
        exact Nat.cast_injective (Ordinal.toZFSet_injective (hx'_eq.symm.trans h1))
      rw [hc_eq, hc'_eq, hm'_eq]
      refine ⟨ZFSet.isOrdinal_toZFSet _, ZFSet.isOrdinal_toZFSet _,
        by rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _,
        by rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _, ?_⟩
      rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet, Cardinal.card_ord, Cardinal.card_ord,
        Cardinal.succ_aleph]
      norm_cast
    · intro x
      rw [Ordinal.mem_toZFSet_iff]
      constructor
      · rintro ⟨β, hβ, rfl⟩
        have hβ_card : β.card < ℵ_ (ω : Ordinal.{u}) := Cardinal.lt_ord.mp hβ
        rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0] at hβ_card
        have hne_iio : Nonempty (Iio (ω : Ordinal.{u})) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
        have hbdd : BddAbove (Set.range fun a : Iio (ω : Ordinal.{u}) => ℵ_ a.1) :=
          ⟨ℵ_ ω, by rintro _ ⟨a, rfl⟩; exact Cardinal.aleph_le_aleph.mpr a.2.le⟩
        obtain ⟨⟨a, ha⟩, hlt⟩ := (lt_ciSup_iff hbdd).mp hβ_card
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha
        refine ⟨(m : Ordinal.{u}).toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m),
          (ℵ_ (m : Ordinal.{u})).ord.toZFSet, (hmem_seq _).mpr ⟨m, rfl⟩, ?_⟩
        rw [Ordinal.toZFSet_mem_toZFSet_iff]
        exact Cardinal.lt_ord.mpr hlt
      · rintro ⟨m_set, _, c, hmc, hxc⟩
        rcases (hmem_seq _).mp hmc with ⟨m, hm⟩
        rw [(ZFSet.pair_inj.mp hm).2, Ordinal.mem_toZFSet_iff] at hxc
        rcases hxc with ⟨β, hβ, rfl⟩
        exact ⟨β, lt_trans hβ
          (Cardinal.ord_lt_ord.mpr (Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 m))), rfl⟩

@[simp]
lemma zfSet_realize_isFinSubF {n : ℕ} (P X : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFinSubF P X).Realize v xs ↔
      ∀ A : ZFSet.{u}, A ∈ xs P ↔ A ⊆ xs X ∧ A.card < ℵ₀ := by
  simp [isFinSubF, ZFSet.subset_def]

/-! ### 3. `ZFSet.{u}` Models All Axioms of `ZFC` -/

lemma zfSet_models_axExt : ZFSet.{u} ⊨ axExt := by
  simp only [axExt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subF, realize_eqF,
    zfSet_mem_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  intro x y ⟨hxy, hyx⟩
  ext z
  exact ⟨hxy z, hyx z⟩

lemma zfSet_models_axEmpty : ZFSet.{u} ⊨ axEmpty := by
  simp only [axEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_emptyF, zfSet_mem_iff, z0, Fin.snoc_last]
  exact ⟨∅, fun a => ZFSet.notMem_empty a⟩

lemma zfSet_models_axPair : ZFSet.{u} ⊨ axPair := by
  simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_pairF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro a b
  exact ⟨{a, b}, fun z => ZFSet.mem_pair⟩

lemma zfSet_models_axUnion : ZFSet.{u} ⊨ axUnion := by
  simp only [axUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_bexF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro x
  exact ⟨ZFSet.sUnion x, fun z => ZFSet.mem_sUnion⟩

lemma zfSet_models_axPower : ZFSet.{u} ⊨ axPower := by
  simp only [axPower, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_subF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro x
  exact ⟨ZFSet.powerset x, fun y => ZFSet.mem_powerset.trans ZFSet.subset_def⟩

lemma zfSet_models_axInf : ZFSet.{u} ⊨ axInf := by
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨ZFSet.omega, ⟨∅, fun a => ZFSet.notMem_empty a, ZFSet.omega_zero⟩, ?_⟩
  intro x hx
  refine ⟨insert x x, ?_, ZFSet.omega_succ hx⟩
  intro z
  rw [ZFSet.mem_insert_iff, or_comm]

lemma zfSet_models_axReg : ZFSet.{u} ⊨ axReg := by
  simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF,
    BoundedFormula.realize_not, realize_memF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro x ⟨y₀, hy₀⟩
  have hne : x ≠ ∅ := by
    intro h; subst h; exact ZFSet.notMem_empty y₀ hy₀
  obtain ⟨y, hyx, hdisj⟩ := ZFSet.regularity x hne
  refine ⟨y, hyx, fun z hzy hzx => ?_⟩
  have hmem : z ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨hzx, hzy⟩
  rw [hdisj] at hmem
  exact ZFSet.notMem_empty z hmem

lemma zfSet_models_axChoice : ZFSet.{u} ⊨ axChoice := by
  classical
  simp only [axChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_ballF, realize_bexF, zfSet_realize_opairF, zfSet_realize_memOpairF,
    realize_memF, realize_eqF, zfSet_mem_iff, z0, z1, z2, z3,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro F hFne
  let ch : ZFSet.{u} → ZFSet.{u} := fun A =>
    if h : ∃ y, y ∈ A then Classical.choose h else ∅
  have hch_mem : ∀ A, A ∈ F → ch A ∈ A := by
    intro A hAF
    have hex : ∃ y, y ∈ A := hFne A hAF
    dsimp only [ch]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let f : ZFSet.{u} := ZFSet.range fun i : F.out.Type =>
    ZFSet.pair (ZFSet.mk (F.out.Func i)) (ch (ZFSet.mk (F.out.Func i)))
  have hf_mem : ∀ p : ZFSet.{u}, p ∈ f ↔ ∃ A ∈ F, p = ZFSet.pair A (ch A) := by
    intro p
    simp only [f, ZFSet.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ZFSet.mk (F.out.Func i), zfSet_mk_func_mem F i, rfl⟩
    · rintro ⟨A, hAF, rfl⟩
      rw [← ZFSet.mk_out F, ← ZFSet.mk_out A, ZFSet.mk_mem_iff] at hAF
      rcases hAF with ⟨i, hi⟩
      have heq : ZFSet.mk (F.out.Func i) = A := by
        rw [← ZFSet.mk_out A]
        exact ZFSet.sound hi.symm
      exact ⟨i, by rw [heq]⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro A hAF
    refine ⟨ch A, hch_mem A hAF, (hf_mem _).mpr ⟨A, hAF, rfl⟩⟩
  · intro p hpf
    rcases (hf_mem p).mp hpf with ⟨A, hAF, rfl⟩
    exact ⟨A, hAF, ch A, hch_mem A hAF, rfl⟩
  · intro A _ y₁ y₂ ⟨h₁, h₂⟩
    rcases (hf_mem _).mp h₁ with ⟨A₁, _, heq₁⟩
    rcases (hf_mem _).mp h₂ with ⟨A₂, _, heq₂⟩
    have hA₁ : A = A₁ := (ZFSet.pair_inj.mp heq₁).1
    have hA₂ : A = A₂ := (ZFSet.pair_inj.mp heq₂).1
    have hy₁ : y₁ = ch A₁ := (ZFSet.pair_inj.mp heq₁).2
    have hy₂ : y₂ = ch A₂ := (ZFSet.pair_inj.mp heq₂).2
    rw [hy₁, hy₂, ← hA₁, ← hA₂]

lemma zfSet_models_axSep (n : ℕ) (φ : L_ZFC.Formula (Fin (n + 1))) :
    ZFSet.{u} ⊨ axSep n φ := by
  rw [axSep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_substVars, zfSet_mem_iff, z0, z1, z2]
  intro ps A
  let P : ZFSet.{u} → Prop := fun x =>
    φ.Realize (fun i : Fin (n + 1) => if h : i.1 < n then ps ⟨i.1, h⟩ else x)
  refine ⟨A.sep P, fun x => ?_⟩
  have hfun : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x ∘
      fun i : Fin (n + 1) =>
        if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 3)) else ⟨n + 2, by omega⟩) =
      (fun i : Fin (n + 1) => if h : i.1 < n then ps ⟨i.1, h⟩ else x) := by
    funext i
    dsimp only [Function.comp]
    split_ifs with h
    · simp only [Fin.snoc]
      have h1 : i.1 < n + 2 := by omega
      have h2 : i.1 < n + 1 := by omega
      simp [h1, h2, h]
      rfl
    · simp only [Fin.snoc]
      simp
  have hmemA : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z2 = A := by
    simp [z2]
  have hmemB : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z1 = A.sep P := by
    simp [z1]
  have hmemX : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z0 = x := by
    simp [z0]
  rw [hmemA, hmemB, hmemX, hfun]
  exact ZFSet.mem_sep

lemma zfSet_models_axRep (n : ℕ) (φ : L_ZFC.Formula (Fin (n + 2))) :
    ZFSet.{u} ⊨ axRep n φ := by
  rw [axRep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    realize_memF, realize_eqF, realize_substVars, zfSet_mem_iff, z0, z1, z2]
  intro ps A hfunc
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun x y =>
    φ.Realize (fun i : Fin (n + 2) =>
      if h : i.1 < n then ps ⟨i.1, h⟩ else if i.1 = n then x else y)
  have hR_eq : ∀ (B x y : ZFSet.{u}),
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y) x ∘
        fun i : Fin (n + 2) =>
          if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 4))
          else if h2 : i.1 = n then ⟨n + 3, by omega⟩ else ⟨n + 2, by omega⟩) ↔ R x y := by
    intro B x y
    apply Iff.of_eq
    congr 1
    funext i
    dsimp only [Function.comp]
    split_ifs with h h2
    · simp only [Fin.snoc]
      have h1 : i.1 < n + 3 := by omega
      have h3 : i.1 < n + 2 := by omega
      have h4 : i.1 < n + 1 := by omega
      simp [h1, h3, h4, h]
      rfl
    · simp only [Fin.snoc]
      simp
    · simp only [Fin.snoc]
      have h3 : n + 2 < n + 3 := by omega
      simp [h3]
  let Dom := {i : A.out.Type // ∃ y : ZFSet.{u}, R (ZFSet.mk (A.out.Func i)) y}
  let B : ZFSet.{u} := ZFSet.range fun d : Dom => Classical.choose d.2
  refine ⟨B, fun y => ?_⟩
  have hB_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z1 = B := by
    simp [z1]
  have hy_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z0 = y := by
    simp [z0]
  have hA_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z2 = A := by
    simp [z2]
  rw [hB_eq, hy_eq, hA_eq]
  simp_rw [hR_eq]
  have hR_func : ∀ x ∈ A, ∀ y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂ := by
    intro x hx y₁ y₂ h₁ h₂
    have hstep := hfunc x (by simpa [z0] using hx) y₁ y₂
    have heq₁ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 4))
          else if h2 : i.1 = n then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) =
        (fun i : Fin (n + 2) =>
          if h : i.1 < n then ps ⟨i.1, h⟩ else if i.1 = n then x else y₁) := by
      funext i
      dsimp only [Function.comp]
      split_ifs with h h2
      · simp only [Fin.snoc]
        have h1' : i.1 < n + 3 := by omega
        have h2' : i.1 < n + 2 := by omega
        have h3' : i.1 < n + 1 := by omega
        simp [h1', h2', h3', h]
        rfl
      · simp only [Fin.snoc]
        have h1' : n + 1 < n + 3 := by omega
        have h2' : n + 1 < n + 2 := by omega
        simp [h1', h2']
      · simp only [Fin.snoc]
        have h1' : n + 2 < n + 3 := by omega
        simp [h1']
    have heq₂ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 4))
          else if h2 : i.1 = n then ⟨n + 1, by omega⟩ else ⟨n + 3, by omega⟩) =
        (fun i : Fin (n + 2) =>
          if h : i.1 < n then ps ⟨i.1, h⟩ else if i.1 = n then x else y₂) := by
      funext i
      dsimp only [Function.comp]
      split_ifs with h h2
      · simp only [Fin.snoc]
        have h1' : i.1 < n + 3 := by omega
        have h2' : i.1 < n + 2 := by omega
        have h3' : i.1 < n + 1 := by omega
        simp [h1', h2', h3', h]
        rfl
      · simp only [Fin.snoc]
        have h1' : n + 1 < n + 3 := by omega
        have h2' : n + 1 < n + 2 := by omega
        simp [h1', h2']
      · simp only [Fin.snoc]
        simp
    rw [heq₁, heq₂] at hstep
    have hy1_eq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ :
        Fin (n + 4) → ZFSet.{u}) z1 = y₁ := by simp [z1]
    have hy2_eq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ :
        Fin (n + 4) → ZFSet.{u}) z0 = y₂ := by simp [z0]
    rw [hy1_eq, hy2_eq] at hstep
    exact hstep ⟨h₁, h₂⟩
  simp only [B, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i, hex⟩, rfl⟩
    exact ⟨ZFSet.mk (A.out.Func i), zfSet_mk_func_mem A i, Classical.choose_spec hex⟩
  · rintro ⟨x, hxA, hRxy⟩
    have hxA' := hxA
    rw [← ZFSet.mk_out A, ← ZFSet.mk_out x, ZFSet.mk_mem_iff] at hxA'
    rcases hxA' with ⟨i, hi⟩
    have heq : ZFSet.mk (A.out.Func i) = x := by
      rw [← ZFSet.mk_out x]
      exact ZFSet.sound hi.symm
    have hex : ∃ z, R (ZFSet.mk (A.out.Func i)) z := ⟨y, heq ▸ hRxy⟩
    refine ⟨⟨i, hex⟩, ?_⟩
    exact hR_func x hxA (Classical.choose hex) y (heq ▸ Classical.choose_spec hex) hRxy

/-- Mathlib's `ZFSet.{u}` is a model of the first-order theory `ZFC`. -/
instance zfSet_models_ZFC : ZFSet.{u} ⊨ ZFC := by
  rw [Theory.model_iff]
  intro ψ hψ
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hψ
  rcases hψ with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩
  · exact zfSet_models_axExt
  · exact zfSet_models_axEmpty
  · exact zfSet_models_axPair
  · exact zfSet_models_axUnion
  · exact zfSet_models_axPower
  · exact zfSet_models_axInf
  · exact zfSet_models_axReg
  · exact zfSet_models_axChoice
  · exact zfSet_models_axSep n φ
  · exact zfSet_models_axRep n φ

/-- Unconditional consistency of `ZFC` witnessed by `ZFSet.{0}`. -/
theorem ZFC_consistent : Consistent ZFC :=
  consistent_of_model ZFC ZFSet.{0}

/-- Existence of a countable model of `ZFC` in `Type 0`. -/
theorem exists_countable_ZFC_model :
    ∃ (M : Type 0) (_ : L_ZFC.Structure M), Nonempty M ∧ Countable M ∧ M ⊨ ZFC :=
  exists_countable_model_of_consistent Set.Subset.rfl ZFC_consistent

/-! ### 4. Faithfulness of `E598_sentence` in `ZFSet.{u}` -/

lemma zfSet_realize_isPowerF {n : ℕ} (P X : Fin n) (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isPowerF P X).Realize v xs ↔ xs P = (xs X).powerset := by
  simp only [realize_isPowerF, zfSet_mem_iff]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_powerset]
    exact h z
  · intro h z
    rw [h, ZFSet.mem_powerset]
    rfl

lemma zfSet_realize_isCountSubF {n : ℕ} (C m w : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isCountSubF C m w).Realize v xs ↔
      ∀ s : ZFSet.{u}, s ∈ xs C ↔ s ⊆ xs m ∧ s.card ≤ (xs w).card := by
  simp only [realize_isCountSubF, zfSet_realize_cardLeF, zfSet_mem_iff, z0,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h s; exact (h s).trans (by rfl)
  · intro h s; exact (h s).trans (by rfl)

private lemma zfSet_mk_shrink (X : ZFSet.{u}) : #(Shrink.{u} X) = X.card := by
  have h1 : Cardinal.lift.{u + 1, u} #(Shrink.{u} X) = #X := by
    have h := Cardinal.lift_mk_eq'.mpr ⟨(equivShrink X).symm⟩
    rwa [Cardinal.lift_id'.{u, u + 1}] at h
  have h2 : #X = Cardinal.lift.{u + 1, u} X.card := ZFSet.cardinalMk_coe_sort
  exact Cardinal.lift_inj.mp (h1.trans h2)

private lemma zfOfSet_card {X : ZFSet.{u}} (S : Set X) :
    Cardinal.lift.{u + 1, u} (zfOfSet S).card = #S := by
  have heq : (zfOfSet S : Type (u + 1)) ≃ S :=
    Equiv.ofBijective
      (fun y => ⟨⟨y.1, zfOfSet_subset S y.2⟩, ((mem_zfOfSet_iff S y.1).mp y.2).2⟩)
      ⟨fun a b hab => Subtype.ext (congrArg (fun z : S => z.1.1) hab),
       fun ⟨x, hxS⟩ => ⟨⟨x.1, (mem_zfOfSet_iff S x.1).mpr ⟨x.2, hxS⟩⟩, Subtype.ext (Subtype.ext rfl)⟩⟩
  rw [← ZFSet.cardinalMk_coe_sort, Cardinal.mk_congr heq]

/-- **Exact faithfulness of `E598_sentence`**: `ZFSet.{u} ⊨ E598_sentence` holds if and only if
the native Mathlib statement `Erdos598Statement.{u}` holds. -/
theorem erdos598_sentence_faithful :
    (ZFSet.{u} ⊨ E598_sentence) ↔ Erdos598Statement.{u} := by
  classical
  let ωZ : ZFSet.{u} := (ω : Ordinal.{u}).toZFSet
  let PZ : ZFSet.{u} := ωZ.powerset
  let μZ : ZFSet.{u} := (2 ^ ℵ₀ : Cardinal.{u}).ord.toZFSet
  let κZ : ZFSet.{u} := (kappa598.{u}).ord.toZFSet
  have hω_card : ωZ.card = ℵ₀ := by
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0]
  have hP_card : PZ.card = 2 ^ ℵ₀ := by
    rw [ZFSet.card_powerset, hω_card]
  have hμ_ord : μZ.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  have hμ_init : μZ.rank.IsInitial := by
    rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _
  have hμ_card : μZ.card = 2 ^ ℵ₀ := by
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
  have hκ_ord : κZ.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  have hκ_init : κZ.rank.IsInitial := by
    rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _
  have hκ_card : κZ.card = kappa598.{u} := by
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
  constructor
  · intro hsat
    simp only [Sentence.Realize, Formula.Realize, E598_sentence,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_ballF, realize_bexF, realize_subF,
      zfSet_realize_isOmegaF, zfSet_realize_isPowerF, zfSet_realize_isCardinalF,
      zfSet_realize_cardEqF, zfSet_realize_isSuccCardF, zfSet_realize_isInfiniteF,
      zfSet_realize_isCountSubF, zfSet_realize_isFuncF, zfSet_realize_memOpairF,
      zfSet_mem_iff, z0, z1, z2, z3, z4, z5, Fin.snoc_last, Fin.snoc_castSucc] at hsat
    intro m hm
    let mZ : ZFSet.{u} := (#m).ord.toZFSet
    have hmZ_card : mZ.card = #m := by rw [Ordinal.card_toZFSet, Cardinal.card_ord]
    have hmZ_inf : ℵ₀ ≤ mZ.card := hmZ_card ▸ Cardinal.infinite_iff.mp hm
    let CZ : ZFSet.{u} := mZ.powerset.sep fun s => s.card ≤ ωZ.card
    have hCZ : ∀ s : ZFSet.{u}, s ∈ CZ ↔ s ⊆ mZ ∧ s.card ≤ ωZ.card := fun s => by
      simp [CZ, ZFSet.mem_sep, ZFSet.mem_powerset]
    obtain ⟨cZ, hcZ_fn, hcZ_hit⟩ :=
      hsat ωZ rfl PZ rfl μZ ⟨⟨hμ_ord, hμ_init⟩, hμ_card.trans hP_card.symm⟩
        κZ ⟨hκ_ord, hμ_ord, hκ_init, hμ_init, hκ_card.trans (by rw [hμ_card]; rfl)⟩
        mZ hmZ_inf CZ hCZ
    obtain ⟨em⟩ := Cardinal.eq.mp ((zfSet_mk_shrink mZ).trans hmZ_card).symm
    obtain ⟨eκ⟩ := Cardinal.eq.mp ((zfSet_mk_shrink κZ).trans (hκ_card.trans (Cardinal.mk_out _).symm))
    let eM : m ≃ mZ := em.trans (equivShrink mZ).symm
    let toZSet : Set m → ZFSet.{u} := fun s => zfOfSet (eM '' s)
    have htoZ_sub : ∀ s : Set m, toZSet s ⊆ mZ := fun s => zfOfSet_subset _
    have htoZ_card : ∀ s : Set m, (toZSet s).card = #s := fun s => by
      have h1 : Cardinal.lift.{u + 1, u} (toZSet s).card = Cardinal.lift.{u + 1, u} #s := by
        rw [zfOfSet_card]
        have himg : #(eM '' s : Set mZ) = #(ULift.{u + 1} s) :=
          Cardinal.mk_congr (Equiv.ofBijective
            (fun y => ULift.up ⟨eM.symm y.1, by
              rcases y.2 with ⟨x, hx, hxy⟩
              simpa [← hxy] using hx⟩)
            ⟨fun a b hab => Subtype.ext (eM.symm.injective (congrArg (fun z : ULift.{u + 1} s => z.down.1) hab)),
             fun ⟨⟨x, hx⟩⟩ => ⟨⟨eM x, ⟨x, hx, rfl⟩⟩, by simp⟩⟩)
        rw [himg, Cardinal.mk_uLift]
      exact Cardinal.lift_inj.mp h1
    let c : { s : Set m // s.Countable } → (kappa598.{u}).out := fun s =>
      have hsCZ : toZSet s.1 ∈ CZ := (hCZ _).mpr ⟨htoZ_sub s.1, by
        rw [htoZ_card s.1, hω_card]
        exact Cardinal.mk_le_aleph0_iff.mpr s.2.to_subtype⟩
      eκ (equivShrink κZ (zfToFun hcZ_fn ⟨toZSet s.1, hsCZ⟩))
    refine ⟨c, fun X hX => ?_⟩
    apply Set.eq_univ_of_forall
    intro col
    let XZ : ZFSet.{u} := toZSet X
    have hXZ_sub : XZ ⊆ mZ := htoZ_sub X
    have hXZ_card : XZ.card = κZ.card := (htoZ_card X).trans (hX.trans hκ_card.symm)
    let γZ : κZ := (equivShrink κZ).symm (eκ.symm col)
    obtain ⟨sZ, hsZ_CZ, hsZ_sub, hpair⟩ := hcZ_hit XZ ⟨hXZ_sub, hXZ_card⟩ γZ.1 γZ.2
    let s : Set m := { x : m | (eM x).1 ∈ sZ }
    have hs_sub : s ⊆ X := by
      intro x hx
      have hxXZ : (eM x).1 ∈ XZ := hsZ_sub (eM x).1 hx
      rcases ((mem_zfOfSet_iff (eM '' X) (eM x).1).mp hxXZ).2 with ⟨x', hx'X, hx'eq⟩
      exact (eM.injective hx'eq) ▸ hx'X
    have htoZ_s : toZSet s = sZ := by
      ext z
      rw [mem_zfOfSet_iff]
      constructor
      · rintro ⟨hz, ⟨x, hx, hxeq⟩⟩
        have h1 : (eM x).1 = z := congrArg Subtype.val hxeq
        exact h1 ▸ hx
      · intro hz
        have hzm : z ∈ mZ := ((hCZ sZ).mp hsZ_CZ).1 hz
        refine ⟨hzm, ⟨eM.symm ⟨z, hzm⟩, ?_, eM.apply_symm_apply _⟩⟩
        show (eM (eM.symm ⟨z, hzm⟩)).1 ∈ sZ
        rw [eM.apply_symm_apply]; exact hz
    have hs_cnt : s.Countable := by
      have hle : #s ≤ ℵ₀ := by
        rw [← htoZ_card s, htoZ_s, ← hω_card]
        exact ((hCZ sZ).mp hsZ_CZ).2
      exact Cardinal.le_aleph0_iff_set_countable.mp hle
    refine ⟨⟨s, hs_cnt⟩, hs_sub, ?_⟩
    dsimp only [c]
    have hval : zfToFun hcZ_fn ⟨toZSet s, (hCZ _).mpr ⟨htoZ_sub s, by
        rw [htoZ_card s, hω_card]; exact Cardinal.mk_le_aleph0_iff.mpr hs_cnt.to_subtype⟩⟩ = γZ := by
      apply Subtype.ext
      have h1 := (pair_mem_iff_zfToFun hcZ_fn ⟨sZ, hsZ_CZ⟩ γZ.1).mp hpair
      have h2 : (⟨toZSet s, (hCZ _).mpr ⟨htoZ_sub s, by
          rw [htoZ_card s, hω_card]; exact Cardinal.mk_le_aleph0_iff.mpr hs_cnt.to_subtype⟩⟩ : CZ) =
        ⟨sZ, hsZ_CZ⟩ := Subtype.ext htoZ_s
      rw [h2]; exact h1.symm
    rw [hval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro hE
    simp only [Sentence.Realize, Formula.Realize, E598_sentence,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_ballF, realize_bexF, realize_subF,
      zfSet_realize_isOmegaF, zfSet_realize_isPowerF, zfSet_realize_isCardinalF,
      zfSet_realize_cardEqF, zfSet_realize_isSuccCardF, zfSet_realize_isInfiniteF,
      zfSet_realize_isCountSubF, zfSet_realize_isFuncF, zfSet_realize_memOpairF,
      zfSet_mem_iff, z0, z1, z2, z3, z4, z5, Fin.snoc_last, Fin.snoc_castSucc]
    rintro w rfl P rfl μ ⟨_, hμ_eq⟩ κ ⟨_, _, _, _, hκ_eq⟩ m hm_inf C hC
    have hκ_val : κ.card = kappa598.{u} := by
      rw [hκ_eq, hμ_eq, hP_card]; rfl
    let mT : Type u := Shrink.{u} m
    have : Infinite mT := Cardinal.infinite_iff.mpr (by rw [zfSet_mk_shrink]; exact hm_inf)
    obtain ⟨c, hc⟩ := hE mT
    obtain ⟨eκ⟩ := Cardinal.eq.mp ((Cardinal.mk_out kappa598.{u}).trans (hκ_val.symm.trans (zfSet_mk_shrink κ).symm))
    let eK : (kappa598.{u}).out ≃ κ := eκ.trans (equivShrink κ).symm
    let eM : m ≃ mT := equivShrink m
    let fromZ : ZFSet.{u} → Set mT := fun s => { y : mT | (eM.symm y).1 ∈ s }
    have hfromZ_card : ∀ s : ZFSet.{u}, s ⊆ m → #(fromZ s) = s.card := fun s hs => by
      have h1 : Cardinal.lift.{u + 1, u} #(fromZ s) = Cardinal.lift.{u + 1, u} s.card := by
        have he : fromZ s ≃ (s : Type (u + 1)) :=
          Equiv.ofBijective (fun y => ⟨(eM.symm y.1).1, y.2⟩)
            ⟨fun a b hab => Subtype.ext (eM.symm.injective (Subtype.ext (congrArg (fun p : s => p.1) hab))),
             fun ⟨z, hz⟩ => ⟨⟨eM ⟨z, hs hz⟩, by simp [fromZ, hz]⟩, Subtype.ext (by simp)⟩⟩
        simpa [ZFSet.cardinalMk_coe_sort] using Cardinal.lift_mk_eq'.mpr ⟨he⟩
      exact Cardinal.lift_inj.mp h1
    let gFun : C → κ := fun s =>
      have hs_sub : s.1 ⊆ m := ((hC s.1).mp s.2).1
      have hs_cnt : (fromZ s.1).Countable := by
        apply Cardinal.le_aleph0_iff_set_countable.mp
        rw [hfromZ_card s.1 hs_sub, ← hω_card]
        exact ((hC s.1).mp s.2).2
      eK (c ⟨fromZ s.1, hs_cnt⟩)
    refine ⟨zfGraph gFun, zfGraph_isFunc gFun, fun X ⟨hXm, hXκ⟩ γ hγ => ?_⟩
    have hFX_card : #(fromZ X) = kappa598.{u} := (hfromZ_card X hXm).trans (hXκ.trans hκ_val)
    have hsurj := hc (fromZ X) hFX_card
    have hmem : eK.symm ⟨γ, hγ⟩ ∈ c '' { s : { sub : Set mT // sub.Countable } | s.1 ⊆ fromZ X } := by
      rw [hsurj]; trivial
    rcases hmem with ⟨⟨t, ht_cnt⟩, ht_sub, hct⟩
    let sZ : ZFSet.{u} := zfOfSet (eM.symm '' t)
    have hsZ_sub_m : sZ ⊆ m := zfOfSet_subset _
    have hsZ_sub_X : sZ ⊆ X := by
      intro z hz
      rcases ((mem_zfOfSet_iff _ z).mp hz).2 with ⟨y, hyt, hyz⟩
      have h1 : (eM.symm y).1 = z := congrArg Subtype.val hyz
      exact h1 ▸ ht_sub hyt
    have hsZ_card : sZ.card = #t := by
      have h1 : Cardinal.lift.{u + 1, u} sZ.card = Cardinal.lift.{u + 1, u} #t := by
        rw [zfOfSet_card]
        have himg : #(eM.symm '' t : Set m) = #(ULift.{u + 1} t) :=
          Cardinal.mk_congr (Equiv.ofBijective
            (fun y => ULift.up ⟨eM y.1, by rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩)
            ⟨fun a b hab => Subtype.ext (eM.injective (congrArg (fun z : ULift.{u + 1} t => z.down.1) hab)),
             fun ⟨⟨x, hx⟩⟩ => ⟨⟨eM.symm x, ⟨x, hx, rfl⟩⟩, by simp⟩⟩)
        rw [himg, Cardinal.mk_uLift]
      exact Cardinal.lift_inj.mp h1
    have hsZ_C : sZ ∈ C := (hC sZ).mpr ⟨hsZ_sub_m, by
      rw [hsZ_card, hω_card]; exact Cardinal.mk_le_aleph0_iff.mpr ht_cnt.to_subtype⟩
    have hfromZ_sZ : fromZ sZ = t := by
      ext y
      simp only [fromZ, sZ, Set.mem_ofPred_eq, mem_zfOfSet_iff]
      constructor
      · rintro ⟨_, ⟨y', hy', hy'eq⟩⟩
        exact (eM.symm.injective hy'eq) ▸ hy'
      · intro hy
        exact ⟨(eM.symm y).2, ⟨y, hy, rfl⟩⟩
    refine ⟨sZ, hsZ_C, hsZ_sub_X, ?_⟩
    rw [mem_zfGraph_iff]
    refine ⟨⟨sZ, hsZ_C⟩, ?_⟩
    congr 1
    dsimp only [gFun]
    have hsub : (⟨fromZ sZ, by
        apply Cardinal.le_aleph0_iff_set_countable.mp
        rw [hfromZ_card sZ hsZ_sub_m, ← hω_card]
        exact ((hC sZ).mp hsZ_C).2⟩ : { s : Set mT // s.Countable }) = ⟨t, ht_cnt⟩ :=
      Subtype.ext hfromZ_sZ
    rw [hsub, hct, Equiv.apply_symm_apply]

/-! ### 5. Exact Faithfulness of `I1_sentence` in `ZFSet.{u}` -/

/-- Canonical `L_ZFC`-structure on the subtype `{x : ZFSet.{u} // x ∈ W}` for any `W : ZFSet.{u}`. -/
@[implicit_reducible]
def zfSetSubStructure (W : ZFSet.{u}) : L_ZFC.Structure {x : ZFSet.{u} // x ∈ W} where
  funMap := fun f => PEmpty.elim f
  RelMap := fun {n} r xs =>
    match n, r with
    | 2, PUnit.unit => (xs 0).1 ∈ (xs 1).1

/-- Native mathematical statement of the rank-into-rank axiom `I1` in `ZFSet.{u}`:
there exists a limit ordinal `λ` and a nontrivial elementary embedding
`j : (V_{λ+1}, ∈) → (V_{λ+1}, ∈)` for all first-order `L_ZFC`-formulas. -/
def ExistsI1 : Prop :=
  ∃ lam : Ordinal.{u}, Order.IsSuccLimit lam ∧
    let W := ZFSet.vonNeumann (lam + 1)
    letI : L_ZFC.Structure {x : ZFSet.{u} // x ∈ W} := zfSetSubStructure W
    ∃ j : {x : ZFSet.{u} // x ∈ W} → {x : ZFSet.{u} // x ∈ W},
      (∃ x, j x ≠ x) ∧
      ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → {x : ZFSet.{u} // x ∈ W}),
        φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (fun i => j (xs i))

/-- Extract the variable index `Fin n` of any `L_ZFC`-term in context `Empty ⊕ Fin n`. -/
private def zfTermIdx {n : ℕ} : L_ZFC.Term (Empty ⊕ Fin n) → Fin n
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i
  | .func f _ => PEmpty.elim f

private lemma zfTerm_realize {W : ZFSet.{u}} {n : ℕ}
    (t : L_ZFC.Term (Empty ⊕ Fin n)) (xs : Fin n → {x : ZFSet.{u} // x ∈ W}) :
    letI := zfSetSubStructure W
    t.realize (Sum.elim Empty.elim xs) = xs (zfTermIdx t) := by
  cases t with
  | var v =>
    cases v with
    | inl e => exact e.elim
    | inr i => rfl
  | func f _ => exact PEmpty.elim f

/-- Canonical `ZFSet`-encoding of natural numbers as von Neumann finite ordinals. -/
private def zfNat : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (zfNat n) (zfNat n)

private lemma zfNat_eq_toZFSet (n : ℕ) : zfNat.{u} n = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero => simp [zfNat]
  | succ n ih =>
    rw [zfNat, ih, Nat.cast_succ, Ordinal.toZFSet_add_one]

private lemma zfNat_mem_omega (n : ℕ) : zfNat.{u} n ∈ (ω : Ordinal.{u}).toZFSet := by
  rw [zfNat_eq_toZFSet]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

private lemma zfNat_mem_zfNat_iff {i j : ℕ} : zfNat.{u} i ∈ zfNat.{u} j ↔ i < j := by
  rw [zfNat_eq_toZFSet, zfNat_eq_toZFSet, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]

private lemma zfNat_inj {i j : ℕ} (h : zfNat.{u} i = zfNat.{u} j) : i = j := by
  rw [zfNat_eq_toZFSet, zfNat_eq_toZFSet] at h
  exact Nat.cast_inj.mp (Ordinal.toZFSet_injective h)

/-- Canonical `ZFSet`-encoding of `L_ZFC.BoundedFormula Empty n`. -/
private def zfEncode : ∀ {n : ℕ}, L_ZFC.BoundedFormula Empty n → ZFSet.{u}
  | n, .falsum => ZFSet.pair (zfNat 0) (ZFSet.pair (zfNat n) (zfNat 0))
  | n, .equal t₁ t₂ =>
      ZFSet.pair (zfNat 1) (ZFSet.pair (zfNat n) (ZFSet.pair (zfNat (zfTermIdx t₁)) (zfNat (zfTermIdx t₂))))
  | n, .rel (l := 2) _ ts =>
      ZFSet.pair (zfNat 2) (ZFSet.pair (zfNat n) (ZFSet.pair (zfNat (zfTermIdx (ts 0))) (zfNat (zfTermIdx (ts 1)))))
  | _, .rel (l := 0) r _ => PEmpty.elim r
  | _, .rel (l := 1) r _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | n, .imp φ ψ => ZFSet.pair (zfNat 3) (ZFSet.pair (zfNat n) (ZFSet.pair (zfEncode φ) (zfEncode ψ)))
  | n, .all φ => ZFSet.pair (zfNat 4) (ZFSet.pair (zfNat n) (zfEncode φ))

private lemma zfEncode_arity : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
    ∃ t p : ZFSet.{u}, zfEncode.{u} φ = ZFSet.pair t (ZFSet.pair (zfNat n) p)
  | _, .falsum => ⟨zfNat 0, zfNat 0, rfl⟩
  | _, .equal _ _ => ⟨zfNat 1, _, rfl⟩
  | _, .rel (l := 0) r _ => PEmpty.elim r
  | _, .rel (l := 1) r _ => PEmpty.elim r
  | _, .rel (l := 2) _ _ => ⟨zfNat 2, _, rfl⟩
  | _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | _, .imp _ _ => ⟨zfNat 3, _, rfl⟩
  | _, .all _ => ⟨zfNat 4, _, rfl⟩

private lemma zfEncode_arity_eq {n m : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (t p : ZFSet.{u})
    (h : zfEncode.{u} φ = ZFSet.pair t (ZFSet.pair (zfNat m) p)) : n = m := by
  obtain ⟨t', p', h'⟩ := zfEncode_arity.{u} φ
  have h1 := h'.symm.trans h
  rw [ZFSet.pair_inj, ZFSet.pair_inj] at h1
  exact zfNat_inj h1.2.1

private lemma zfTerm_ext {n : ℕ} {t₁ t₂ : L_ZFC.Term (Empty ⊕ Fin n)}
    (h : zfTermIdx t₁ = zfTermIdx t₂) : t₁ = t₂ := by
  cases t₁ with
  | var v₁ =>
    cases v₁ with
    | inl e => exact e.elim
    | inr i₁ =>
      cases t₂ with
      | var v₂ =>
        cases v₂ with
        | inl e => exact e.elim
        | inr i₂ => simp only [zfTermIdx] at h; rw [h]
      | func f _ => exact PEmpty.elim f
  | func f _ => exact PEmpty.elim f

private lemma zfEncode_tag_eq {n₁ n₂ : ℕ} {φ₁ : L_ZFC.BoundedFormula Empty n₁}
    {φ₂ : L_ZFC.BoundedFormula Empty n₂} (h : zfEncode.{u} φ₁ = zfEncode.{u} φ₂) : n₁ = n₂ := by
  obtain ⟨t₂, p₂, h₂⟩ := zfEncode_arity.{u} φ₂
  exact zfEncode_arity_eq φ₁ t₂ p₂ (h.trans h₂)

private lemma zfEncode_inj_same : ∀ {n : ℕ} {φ₁ φ₂ : L_ZFC.BoundedFormula Empty n},
    zfEncode.{u} φ₁ = zfEncode.{u} φ₂ → φ₁ = φ₂
  | _, .falsum, .falsum, _ => rfl
  | _, .equal t₁ t₂, .equal u₁ u₂, h => by
    simp only [zfEncode, ZFSet.pair_inj] at h
    rw [zfTerm_ext (Fin.ext (zfNat_inj h.2.2.1)), zfTerm_ext (Fin.ext (zfNat_inj h.2.2.2))]
  | _, .rel (l := 2) PUnit.unit ts₁, .rel (l := 2) PUnit.unit ts₂, h => by
    simp only [zfEncode, ZFSet.pair_inj] at h
    have hts : ts₁ = ts₂ := by
      funext k
      match k with
      | ⟨0, _⟩ => exact zfTerm_ext (Fin.ext (zfNat_inj h.2.2.1))
      | ⟨1, _⟩ => exact zfTerm_ext (Fin.ext (zfNat_inj h.2.2.2))
    rw [hts]
  | _, .imp φ₁ ψ₁, .imp φ₂ ψ₂, h => by
    simp only [zfEncode, ZFSet.pair_inj] at h
    rw [zfEncode_inj_same h.2.2.1, zfEncode_inj_same h.2.2.2]
  | _, .all φ₁, .all φ₂, h => by
    simp only [zfEncode, ZFSet.pair_inj] at h
    rw [zfEncode_inj_same h.2.2]
  | _, .rel (l := 0) r _, _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _, _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _, _, _ => PEmpty.elim r
  | _, _, .rel (l := 0) r _, _ => PEmpty.elim r
  | _, _, .rel (l := 1) r _, _ => PEmpty.elim r
  | _, _, .rel (l := _ + 3) r _, _ => PEmpty.elim r
  | _, .falsum, .equal _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .falsum, .rel (l := 2) _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .falsum, .imp _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .falsum, .all _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .equal _ _, .falsum, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .equal _ _, .rel (l := 2) _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .equal _ _, .imp _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .equal _ _, .all _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .rel (l := 2) _ _, .falsum, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .rel (l := 2) _ _, .equal _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .rel (l := 2) _ _, .imp _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .rel (l := 2) _ _, .all _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .imp _ _, .falsum, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .imp _ _, .equal _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .imp _ _, .rel (l := 2) _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .imp _ _, .all _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .all _, .falsum, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .all _, .equal _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .all _, .rel (l := 2) _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)
  | _, .all _, .imp _ _, h => by simp only [zfEncode, ZFSet.pair_inj] at h; exact absurd (zfNat_inj h.1) (by decide)

/-- Encode a finite tuple `xs : Fin n → {x : ZFSet.{u} // x ∈ W}` as a `ZFSet` function
`zfNat n → W`. -/
private noncomputable def zfTuple {W : ZFSet.{u}} {n : ℕ}
    (xs : Fin n → {x : ZFSet.{u} // x ∈ W}) : ZFSet.{u} :=
  ZFSet.range fun i : Fin n => ZFSet.pair (zfNat i.1) (xs i).1

private lemma mem_zfTuple_iff {W : ZFSet.{u}} {n : ℕ}
    (xs : Fin n → {x : ZFSet.{u} // x ∈ W}) (p : ZFSet.{u}) :
    p ∈ zfTuple xs ↔ ∃ i : Fin n, p = ZFSet.pair (zfNat i.1) (xs i).1 := by
  simp only [zfTuple, ZFSet.mem_range]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

private lemma zfTuple_isFunc {W : ZFSet.{u}} {n : ℕ}
    (xs : Fin n → {x : ZFSet.{u} // x ∈ W}) :
    ZFSet.IsFunc (zfNat n) W (zfTuple xs) := by
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · rcases (mem_zfTuple_iff xs p).mp hp with ⟨i, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨zfNat_mem_zfNat_iff.mpr i.2, (xs i).2⟩
  · rw [zfNat_eq_toZFSet] at ha
    have ha_ord : a.IsOrdinal := (ZFSet.isOrdinal_toZFSet _).mem ha
    have ha_lt : a.rank < (n : Ordinal.{u}) :=
      Ordinal.toZFSet_mem_toZFSet_iff.mp (by rwa [ha_ord.toZFSet_rank_eq])
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (ha_lt.trans (Ordinal.natCast_lt_omega0 n))
    have hkn : k < n := Nat.cast_lt.mp (hk ▸ ha_lt)
    have ha_eq : a = zfNat k := by rw [← ha_ord.toZFSet_rank_eq, hk, zfNat_eq_toZFSet]
    refine ⟨(xs ⟨k, hkn⟩).1, ?_, fun y hy => ?_⟩
    · exact (mem_zfTuple_iff xs _).mpr ⟨⟨k, hkn⟩, by rw [ha_eq]⟩
    · rcases (mem_zfTuple_iff xs _).mp hy with ⟨j, hj⟩
      rw [ZFSet.pair_inj, ha_eq] at hj
      have : (⟨k, hkn⟩ : Fin n) = j := Fin.ext (zfNat_inj hj.1)
      rw [this, hj.2]

private lemma zfTuple_snoc {W : ZFSet.{u}} {n : ℕ}
    (xs : Fin n → {x : ZFSet.{u} // x ∈ W}) (a : {x : ZFSet.{u} // x ∈ W}) :
    ∀ z : ZFSet.{u}, z ∈ zfTuple (Fin.snoc xs a) ↔
      z ∈ zfTuple xs ∨ z = ZFSet.pair (zfNat n) a.1 := by
  intro z
  rw [mem_zfTuple_iff, mem_zfTuple_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · right; simp [Fin.snoc_last]
    · intro j; left; exact ⟨j, by simp [Fin.snoc_castSucc]⟩
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨j.castSucc, by simp [Fin.snoc_castSucc]⟩
    · exact ⟨Fin.last n, by simp [Fin.snoc_last]⟩

private lemma zfSet_realize_opair3F {n : ℕ} (p a b c : Fin n)
    (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (opair3F p a b c).Realize v xs ↔
      xs p = ZFSet.pair (xs a) (ZFSet.pair (xs b) (xs c)) := by
  simp only [opair3F, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_opairF, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨q, rfl, hp⟩; exact hp
  · intro hp; exact ⟨ZFSet.pair (xs b) (xs c), rfl, hp⟩

private lemma zfSet_realize_opair4F {n : ℕ} (p a b c d : Fin n)
    (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (opair4F p a b c d).Realize v xs ↔
      xs p = ZFSet.pair (xs a) (ZFSet.pair (xs b) (ZFSet.pair (xs c) (xs d))) := by
  simp only [opair4F, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_opairF, zfSet_realize_opair3F, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨q, rfl, hp⟩; exact hp
  · intro hp; exact ⟨ZFSet.pair (xs c) (xs d), rfl, hp⟩

private lemma zfSet_realize_hasArityF {n : ℕ} (φ m : Fin n)
    (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (hasArityF φ m).Realize v xs ↔ ∃ t p : ZFSet.{u}, xs φ = ZFSet.pair t (ZFSet.pair (xs m) p) := by
  simp only [hasArityF, BoundedFormula.realize_ex, zfSet_realize_opair3F,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc]

private lemma zfSet_realize_isSnocF {n : ℕ} (s' s m a : Fin n)
    (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSnocF s' s m a).Realize v xs ↔
      ∀ z : ZFSet.{u}, z ∈ xs s' ↔ z ∈ xs s ∨ z = ZFSet.pair (xs m) (xs a) := by
  simp only [isSnocF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_memF, zfSet_realize_opairF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]

private lemma zfSet_realize_isSuccOrdF {n : ℕ} (s a : Fin n)
    (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSuccOrdF s a).Realize v xs ↔ xs s = insert (xs a) (xs a) := by
  simp only [realize_isSuccOrdF, zfSet_mem_iff]
  constructor
  · intro h; ext z; rw [ZFSet.mem_insert_iff, or_comm]; exact h z
  · intro h z; rw [h, ZFSet.mem_insert_iff, or_comm]

private lemma zfSet_realize_isUnionImgF {n : ℕ} (y V μ : Fin n)
    (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isUnionImgF y V μ).Realize v xs ↔
      ∀ z : ZFSet.{u}, z ∈ xs y ↔ ∃ α ∈ xs μ, ∃ w : ZFSet.{u}, ZFSet.pair α w ∈ xs V ∧ z ∈ w := by
  simp only [isUnionImgF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_bexF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_memOpairF, zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]

private lemma zfSet_realize_isVNSeqF_forward {k : ℕ} {V_i lam_i W_i : Fin k}
    {v : Empty → ZFSet.{u}} {xs : Fin k → ZFSet.{u}}
    (h : (isVNSeqF V_i lam_i W_i).Realize v xs) :
    (xs lam_i).IsOrdinal ∧ Order.IsSuccLimit (xs lam_i).rank ∧
      xs W_i = ZFSet.vonNeumann ((xs lam_i).rank + 1) := by
  simp only [isVNSeqF, BoundedFormula.realize_inf, zfSet_realize_isLimitOrdF,
    BoundedFormula.realize_ex, zfSet_realize_isSuccOrdF, zfSet_realize_isFuncF,
    realize_emptyF, zfSet_realize_memOpairF, realize_ballF, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, zfSet_realize_isPowerF, zfSet_realize_isUnionImgF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at h
  rcases h with ⟨⟨hlam_ord, hlam_lim⟩, lam1, hlam1_def, lam2,
    ⟨⟨⟨⟨⟨hlam2_def, ⟨R, hV_fn⟩⟩, ⟨e, he, hV0⟩⟩, hV_succ⟩, hV_lim⟩, hVW⟩⟩
  have he0 : e = ∅ := by ext z; simp [he z]
  subst he0; subst hlam1_def; subst hlam2_def
  set V := xs V_i
  set lam := xs lam_i
  set W := xs W_i
  have hlam1_eq : insert lam lam = (lam.rank + 1).toZFSet := by
    rw [Ordinal.toZFSet_add_one, hlam_ord.toZFSet_rank_eq]
  have hlam2_eq : insert (insert lam lam) (insert lam lam) = (lam.rank + 1 + 1).toZFSet := by
    rw [Ordinal.toZFSet_add_one, hlam1_eq]
  have hVN : ∀ α : Ordinal.{u}, α < lam.rank + 1 + 1 →
      ZFSet.pair α.toZFSet (ZFSet.vonNeumann α) ∈ V := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      have hα_mem : α.toZFSet ∈ insert (insert lam lam) (insert lam lam) := by
        rw [hlam2_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
      obtain ⟨y, hy, hy_uniq⟩ := hV_fn.2 α.toZFSet hα_mem
      suffices hyeq : y = ZFSet.vonNeumann α by rwa [← hyeq]
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hα_lim
      · rw [ZFSet.vonNeumann_zero]
        exact (hy_uniq ∅ (by simpa [Ordinal.toZFSet_zero] using hV0)).symm
      · have hβ_lt : β < lam.rank + 1 := by
          rw [Order.succ_eq_add_one] at hα
          have h1 : β + 1 ≤ lam.rank + 1 := Order.lt_succ_iff.mp hα
          exact lt_of_not_ge fun hge => not_lt_of_ge (h1.trans hge) (Order.lt_succ β)
        have hβ_mem : β.toZFSet ∈ insert lam lam := by
          rw [hlam1_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ_lt
        have hβV := ih β (Order.lt_succ β) (hβ_lt.trans (Order.lt_succ _))
        have hsucc_eq : (Order.succ β).toZFSet = insert β.toZFSet β.toZFSet := by
          rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
        have hy' : ZFSet.pair (insert β.toZFSet β.toZFSet) y ∈ V := by
          rwa [← hsucc_eq]
        have hpow := hV_succ β.toZFSet hβ_mem (insert β.toZFSet β.toZFSet) rfl
          (ZFSet.vonNeumann β) hβV y hy'
        rw [Order.succ_eq_add_one, ZFSet.vonNeumann_add_one]
        exact hpow
      · have hα_ord : α.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet α
        have hα_lim' : Order.IsSuccLimit α.toZFSet.rank := by
          rwa [Ordinal.rank_toZFSet]
        have hu := hV_lim α.toZFSet hα_mem ⟨hα_ord, hα_lim'⟩ y hy
        rw [ZFSet.vonNeumann_of_isSuccPrelimit hα_lim.isSuccPrelimit]
        ext z
        rw [hu z, ZFSet.mem_iUnion]
        constructor
        · rintro ⟨βZ, hβZ, w, hw, hzw⟩
          have hβ_ord : βZ.IsOrdinal := hα_ord.mem hβZ
          have hβ_lt : βZ.rank < α :=
            Ordinal.toZFSet_mem_toZFSet_iff.mp (by rwa [hβ_ord.toZFSet_rank_eq])
          have hβV := ih βZ.rank hβ_lt (hβ_lt.trans hα)
          have hβ_mem2 : βZ ∈ insert (insert lam lam) (insert lam lam) := by
            rw [hlam2_eq, ← hβ_ord.toZFSet_rank_eq]
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ_lt.trans hα)
          have hweq : w = ZFSet.vonNeumann βZ.rank := by
            obtain ⟨u, _, hu_uniq⟩ := hV_fn.2 βZ hβ_mem2
            have h1 : w = u := hu_uniq w hw
            have h2 : ZFSet.vonNeumann βZ.rank = u :=
              hu_uniq (ZFSet.vonNeumann βZ.rank) (by simpa [hβ_ord.toZFSet_rank_eq] using hβV)
            exact h1.trans h2.symm
          exact ⟨⟨βZ.rank, hβ_lt⟩, hweq ▸ hzw⟩
        · rintro ⟨⟨β, hβ_lt⟩, hzw⟩
          exact ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ_lt,
            ZFSet.vonNeumann β, ih β hβ_lt (hβ_lt.trans hα), hzw⟩
  have hV_top := hVN (lam.rank + 1) (Order.lt_succ (lam.rank + 1))
  rw [← hlam1_eq] at hV_top
  obtain ⟨u, _, hu_uniq⟩ := hV_fn.2 (insert lam lam) (ZFSet.mem_insert_iff.mpr (Or.inl rfl))
  exact ⟨hlam_ord, hlam_lim, (hu_uniq W hVW).trans (hu_uniq (ZFSet.vonNeumann (lam.rank + 1)) hV_top).symm⟩

private lemma zfSet_enc_mem_of_isFormClosedF {k : ℕ} {w_i n0_i n1_i n2_i n3_i n4_i Form_i : Fin k}
    {v : Empty → ZFSet.{u}} {xs : Fin k → ZFSet.{u}}
    (hw : xs w_i = (ω : Ordinal.{u}).toZFSet)
    (h0 : xs n0_i = zfNat 0) (h1 : xs n1_i = zfNat 1) (h2 : xs n2_i = zfNat 2)
    (h3 : xs n3_i = zfNat 3) (h4 : xs n4_i = zfNat 4)
    (hForm : (isFormClosedF w_i n0_i n1_i n2_i n3_i n4_i Form_i).Realize v xs) :
    ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n), zfEncode.{u} φ ∈ xs Form_i := by
  simp only [isFormClosedF, BoundedFormula.realize_inf, realize_ballF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    zfSet_realize_opair3F, zfSet_realize_opair4F, zfSet_realize_hasArityF,
    zfSet_realize_isSuccOrdF, realize_memF, zfSet_mem_iff,
    z0, z1, z2, z3, Fin.snoc_last, Fin.snoc_castSucc, hw, h0, h1, h2, h3, h4] at hForm
  rcases hForm with ⟨⟨⟨hF_falsum, hF_atom⟩, hF_imp⟩, hF_all⟩
  intro n φ
  induction φ with
  | @falsum m => exact hF_falsum (zfNat m) (zfNat_mem_omega m) (zfEncode .falsum) rfl
  | @equal m t₁ t₂ =>
    exact (hF_atom (zfNat m) (zfNat_mem_omega m)
      (zfNat (zfTermIdx t₁)) (zfNat_mem_zfNat_iff.mpr (zfTermIdx t₁).2)
      (zfNat (zfTermIdx t₂)) (zfNat_mem_zfNat_iff.mpr (zfTermIdx t₂).2)).1
      (zfEncode (.equal t₁ t₂)) rfl
  | @rel m l r ts =>
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | _ + 3, r => exact PEmpty.elim r
    | 2, PUnit.unit =>
      exact (hF_atom (zfNat m) (zfNat_mem_omega m)
        (zfNat (zfTermIdx (ts 0))) (zfNat_mem_zfNat_iff.mpr (zfTermIdx (ts 0)).2)
        (zfNat (zfTermIdx (ts 1))) (zfNat_mem_zfNat_iff.mpr (zfTermIdx (ts 1)).2)).2
        (zfEncode (.rel (l := 2) PUnit.unit ts)) rfl
  | @imp m φ ψ ih₁ ih₂ =>
    exact hF_imp (zfNat m) (zfNat_mem_omega m) (zfEncode φ) ih₁ (zfEncode ψ) ih₂
      ⟨zfEncode_arity φ, zfEncode_arity ψ⟩ (zfEncode (φ.imp ψ)) rfl
  | @all m φ ih =>
    exact hF_all (zfNat m) (zfNat_mem_omega m) (zfNat (m + 1)) rfl (zfEncode φ) ih
      (zfEncode_arity φ) (zfEncode φ.all) rfl

private lemma zfSet_sat_iff_of_isSatRelF {k : ℕ}
    {w_i n0_i n1_i n2_i n3_i n4_i W_i Form_i S_i : Fin k}
    {v : Empty → ZFSet.{u}} {xs : Fin k → ZFSet.{u}}
    (hw : xs w_i = (ω : Ordinal.{u}).toZFSet)
    (h0 : xs n0_i = zfNat 0) (h1 : xs n1_i = zfNat 1) (h2 : xs n2_i = zfNat 2)
    (h3 : xs n3_i = zfNat 3) (h4 : xs n4_i = zfNat 4)
    (hEnc : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n), zfEncode.{u} φ ∈ xs Form_i)
    (hSat : (isSatRelF w_i n0_i n1_i n2_i n3_i n4_i W_i Form_i S_i).Realize v xs)
    {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) :
    ∀ (as : Fin n → {x : ZFSet.{u} // x ∈ xs W_i}),
      ZFSet.pair (zfEncode.{u} φ) (zfTuple as) ∈ xs S_i ↔
        @BoundedFormula.Realize _ {x : ZFSet.{u} // x ∈ xs W_i} (zfSetSubStructure (xs W_i))
          _ _ φ Empty.elim as := by
  let _ : L_ZFC.Structure {x : ZFSet.{u} // x ∈ xs W_i} := zfSetSubStructure (xs W_i)
  simp only [isSatRelF, BoundedFormula.realize_inf, realize_ballF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_iff, BoundedFormula.realize_ex,
    zfSet_realize_isFuncF, zfSet_realize_opair3F, zfSet_realize_opair4F,
    zfSet_realize_hasArityF, zfSet_realize_isSuccOrdF, zfSet_realize_isSnocF,
    zfSet_realize_memOpairF, realize_memF, zfSet_mem_iff,
    z0, z1, z2, z3, z4, z5, z6, Fin.snoc_last, Fin.snoc_castSucc, hw, h0, h1, h2, h3, h4] at hSat
  rcases hSat with ⟨⟨⟨⟨hS_falsum, hS_eq⟩, hS_mem⟩, hS_imp⟩, hS_all⟩
  induction φ with
  | @falsum m =>
    intro as
    change ZFSet.pair (zfEncode.{u} (.falsum (n := m))) (zfTuple as) ∈ xs S_i ↔ False
    rw [iff_false]
    exact hS_falsum (zfNat m) (zfNat_mem_omega m) (zfTuple as) (zfTuple_isFunc as)
      (zfEncode (.falsum (n := m))) rfl
  | @equal m t₁ t₂ =>
    intro as
    have h := hS_eq (zfNat m) (zfNat_mem_omega m) (zfTuple as) (zfTuple_isFunc as)
      (zfNat (zfTermIdx t₁)) (zfNat_mem_zfNat_iff.mpr (zfTermIdx t₁).2)
      (zfNat (zfTermIdx t₂)) (zfNat_mem_zfNat_iff.mpr (zfTermIdx t₂).2)
      (zfEncode (.equal t₁ t₂)) rfl
    change ZFSet.pair (zfEncode.{u} (.equal t₁ t₂)) (zfTuple as) ∈ xs S_i ↔
      (t₁.realize (Sum.elim Empty.elim as) = t₂.realize (Sum.elim Empty.elim as))
    rw [h, zfTerm_realize, zfTerm_realize]
    constructor
    · rintro ⟨y, hy1, hy2⟩
      rcases (mem_zfTuple_iff as _).mp hy1 with ⟨i1, hi1⟩
      rcases (mem_zfTuple_iff as _).mp hy2 with ⟨i2, hi2⟩
      rw [ZFSet.pair_inj] at hi1 hi2
      have e1 : zfTermIdx t₁ = i1 := Fin.ext (zfNat_inj hi1.1)
      have e2 : zfTermIdx t₂ = i2 := Fin.ext (zfNat_inj hi2.1)
      exact Subtype.ext (by rw [e1, e2, ← hi1.2, ← hi2.2])
    · intro heq
      refine ⟨(as (zfTermIdx t₁)).1, (mem_zfTuple_iff as _).mpr ⟨zfTermIdx t₁, rfl⟩, ?_⟩
      rw [heq]; exact (mem_zfTuple_iff as _).mpr ⟨zfTermIdx t₂, rfl⟩
  | @rel m l r ts =>
    intro as
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | _ + 3, r => exact PEmpty.elim r
    | 2, PUnit.unit =>
      have h := hS_mem (zfNat m) (zfNat_mem_omega m) (zfTuple as) (zfTuple_isFunc as)
        (zfNat (zfTermIdx (ts 0))) (zfNat_mem_zfNat_iff.mpr (zfTermIdx (ts 0)).2)
        (zfNat (zfTermIdx (ts 1))) (zfNat_mem_zfNat_iff.mpr (zfTermIdx (ts 1)).2)
        (zfEncode (.rel (l := 2) PUnit.unit ts)) rfl
      change ZFSet.pair (zfEncode.{u} (.rel (l := 2) PUnit.unit ts)) (zfTuple as) ∈ xs S_i ↔
        ((ts 0).realize (Sum.elim Empty.elim as)).1 ∈ ((ts 1).realize (Sum.elim Empty.elim as)).1
      rw [h, zfTerm_realize, zfTerm_realize]
      constructor
      · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
        rcases (mem_zfTuple_iff as _).mp hx with ⟨i0, hi0⟩
        rcases (mem_zfTuple_iff as _).mp hy with ⟨i1, hi1⟩
        rw [ZFSet.pair_inj] at hi0 hi1
        have e0 : zfTermIdx (ts 0) = i0 := Fin.ext (zfNat_inj hi0.1)
        have e1 : zfTermIdx (ts 1) = i1 := Fin.ext (zfNat_inj hi1.1)
        rw [e0, e1, ← hi0.2, ← hi1.2]; exact hxy
      · intro hmem
        exact ⟨(as (zfTermIdx (ts 0))).1, (as (zfTermIdx (ts 1))).1,
          ⟨(mem_zfTuple_iff as _).mpr ⟨zfTermIdx (ts 0), rfl⟩,
           (mem_zfTuple_iff as _).mpr ⟨zfTermIdx (ts 1), rfl⟩⟩, hmem⟩
  | @imp m φ ψ ih₁ ih₂ =>
    intro as
    have h := hS_imp (zfNat m) (zfNat_mem_omega m) (zfTuple as) (zfTuple_isFunc as)
      (zfEncode φ) (hEnc φ) (zfEncode ψ) (hEnc ψ) ⟨zfEncode_arity φ, zfEncode_arity ψ⟩
      (zfEncode (φ.imp ψ)) rfl
    change ZFSet.pair (zfEncode.{u} (φ.imp ψ)) (zfTuple as) ∈ xs S_i ↔ _
    rw [h, BoundedFormula.realize_imp, ih₁ as, ih₂ as]
  | @all m φ ih =>
    intro as
    have h := hS_all (zfNat m) (zfNat_mem_omega m) (zfNat (m + 1)) rfl
      (zfTuple as) (zfTuple_isFunc as) (zfEncode φ) (hEnc φ) (zfEncode_arity φ)
      (zfEncode φ.all) rfl
    change ZFSet.pair (zfEncode.{u} φ.all) (zfTuple as) ∈ xs S_i ↔ _
    rw [h, BoundedFormula.realize_all]
    constructor
    · intro hall a
      exact (ih (Fin.snoc as a)).mp (hall a.1 a.2 (zfTuple (Fin.snoc as a)) (zfTuple_snoc as a))
    · intro hall a ha s' hs'
      have hs'_eq : s' = zfTuple (Fin.snoc as ⟨a, ha⟩) :=
        ZFSet.ext fun z => (hs' z).trans (zfTuple_snoc as ⟨a, ha⟩ z).symm
      rw [hs'_eq]
      exact (ih (Fin.snoc as ⟨a, ha⟩)).mpr (hall ⟨a, ha⟩)

private lemma zfSet_emb_of_isI1EmbF {k : ℕ} {w_i W_i Form_i S_i j_i : Fin k}
    {v : Empty → ZFSet.{u}} {xs : Fin k → ZFSet.{u}}
    (hw : xs w_i = (ω : Ordinal.{u}).toZFSet)
    (hEnc : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n), zfEncode.{u} φ ∈ xs Form_i)
    (hSat : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (as : Fin n → {x : ZFSet.{u} // x ∈ xs W_i}),
        ZFSet.pair (zfEncode.{u} φ) (zfTuple as) ∈ xs S_i ↔
          @BoundedFormula.Realize _ {x : ZFSet.{u} // x ∈ xs W_i} (zfSetSubStructure (xs W_i))
            _ _ φ Empty.elim as)
    (hEmb : (isI1EmbF w_i W_i Form_i S_i j_i).Realize v xs) :
    ∃ jFun : {x : ZFSet.{u} // x ∈ xs W_i} → {x : ZFSet.{u} // x ∈ xs W_i},
      (∃ x, jFun x ≠ x) ∧
      ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (as : Fin n → {x : ZFSet.{u} // x ∈ xs W_i}),
        @BoundedFormula.Realize _ {x : ZFSet.{u} // x ∈ xs W_i} (zfSetSubStructure (xs W_i))
          _ _ φ Empty.elim as ↔
        @BoundedFormula.Realize _ {x : ZFSet.{u} // x ∈ xs W_i} (zfSetSubStructure (xs W_i))
          _ _ φ Empty.elim (fun i => jFun (as i)) := by
  simp only [isI1EmbF, BoundedFormula.realize_inf, zfSet_realize_isFuncF,
    realize_bexF, BoundedFormula.realize_not, zfSet_realize_memOpairF,
    realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, zfSet_mem_iff,
    z0, z1, z2, z3, z4, Fin.snoc_last, Fin.snoc_castSucc, hw] at hEmb
  rcases hEmb with ⟨⟨hj_fn, ⟨x0, hx0W, hx0ne⟩⟩, hj_elem⟩
  let jFun : {x : ZFSet.{u} // x ∈ xs W_i} → {x : ZFSet.{u} // x ∈ xs W_i} := zfToFun hj_fn
  refine ⟨jFun, ?_, ?_⟩
  · refine ⟨⟨x0, hx0W⟩, fun heq => hx0ne ?_⟩
    exact (pair_mem_iff_zfToFun hj_fn ⟨x0, hx0W⟩ x0).mpr (congrArg Subtype.val heq).symm
  · intro n φ as
    rw [← hSat φ as, ← hSat φ (fun i => jFun (as i))]
    refine hj_elem (zfNat n) (zfNat_mem_omega n) (zfEncode φ) (hEnc φ)
      (zfTuple as) (zfTuple_isFunc as)
      (zfTuple (fun i => jFun (as i))) (zfTuple_isFunc _) ?_
    intro i _ x y ⟨hix, hxy⟩
    rcases (mem_zfTuple_iff as _).mp hix with ⟨m, hm⟩
    rw [ZFSet.pair_inj] at hm
    have hy_eq : y = (jFun (as m)).1 := (pair_mem_iff_zfToFun hj_fn (as m) y).mp (hm.2 ▸ hxy)
    rw [mem_zfTuple_iff]
    exact ⟨m, by rw [hm.1, hy_eq]⟩

private lemma zfSet_realize_I1_forward (hsat : ZFSet.{u} ⊨ I1_sentence) : ExistsI1.{u} := by
  simp only [Sentence.Realize, Formula.Realize, I1_sentence,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_isOmegaF, realize_emptyF, zfSet_realize_isSuccOrdF, zfSet_mem_iff,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc] at hsat
  rcases hsat with ⟨w, hw, n0, hn0, n1, hn1, n2, hn2, n3, hn3, n4, hn4,
    lam, V, W, hVN_real, Form, S, ⟨hForm_real, hSat_real⟩, j, hEmb_real⟩
  have hn0' : n0 = zfNat 0 := by ext z; simp [zfNat, hn0 z]
  have hn1' : n1 = zfNat 1 := by rw [hn1, hn0']; rfl
  have hn2' : n2 = zfNat 2 := by rw [hn2, hn1']; rfl
  have hn3' : n3 = zfNat 3 := by rw [hn3, hn2']; rfl
  have hn4' : n4 = zfNat 4 := by rw [hn4, hn3']; rfl
  obtain ⟨_, hlam_lim, hWeq⟩ := zfSet_realize_isVNSeqF_forward hVN_real
  have hEnc : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n), zfEncode.{u} φ ∈ Form := fun φ =>
    zfSet_enc_mem_of_isFormClosedF hw hn0' hn1' hn2' hn3' hn4' hForm_real φ
  have hSat : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (as : Fin n → {x : ZFSet.{u} // x ∈ W}),
      ZFSet.pair (zfEncode.{u} φ) (zfTuple as) ∈ S ↔
        @BoundedFormula.Realize _ {x : ZFSet.{u} // x ∈ W} (zfSetSubStructure W)
          _ _ φ Empty.elim as := fun φ as =>
    zfSet_sat_iff_of_isSatRelF hw hn0' hn1' hn2' hn3' hn4' hEnc hSat_real φ as
  have hEmb := zfSet_emb_of_isI1EmbF hw hEnc hSat hEmb_real
  have hW_eq : W = ZFSet.vonNeumann (lam.rank + 1) := hWeq
  have hlim' : Order.IsSuccLimit lam.rank := hlam_lim
  refine ⟨lam.rank, hlim', ?_⟩
  rw [← hW_eq]
  exact hEmb

private lemma zfSet_realize_isVNSeqF_of {k : ℕ} {V_i lam_i W_i : Fin k}
    {v : Empty → ZFSet.{u}} {xs : Fin k → ZFSet.{u}}
    {lam : Ordinal.{u}} (hlam_lim : Order.IsSuccLimit lam)
    (hlam_eq : xs lam_i = lam.toZFSet) (hW_eq : xs W_i = ZFSet.vonNeumann (lam + 1))
    (hV_eq : xs V_i =
      let domV : ZFSet.{u} := (lam + 1 + 1).toZFSet
      ZFSet.range fun i : domV.out.Type =>
        let a := ZFSet.mk (domV.out.Func i)
        ZFSet.pair a (ZFSet.vonNeumann a.rank)) :
    (isVNSeqF V_i lam_i W_i).Realize v xs := by
  let domV : ZFSet.{u} := (lam + 1 + 1).toZFSet
  let R_V : ZFSet.{u} := ZFSet.range fun i : domV.out.Type =>
    ZFSet.vonNeumann (ZFSet.mk (domV.out.Func i)).rank
  have hR_V : ∀ a ∈ domV, ZFSet.vonNeumann a.rank ∈ R_V := by
    intro a ha
    have h1 : ZFSet.mk a.out ∈ ZFSet.mk domV.out := by rwa [ZFSet.mk_out, ZFSet.mk_out]
    rcases ZFSet.mk_mem_iff.mp h1 with ⟨i, hi⟩
    have haeq : ZFSet.mk (domV.out.Func i) = a := (ZFSet.sound hi.symm).trans (ZFSet.mk_out a)
    exact ZFSet.mem_range.mpr ⟨i, by rw [haeq]⟩
  have hV_mem : ∀ p : ZFSet.{u}, p ∈ xs V_i ↔
      ∃ a ∈ domV, p = ZFSet.pair a (ZFSet.vonNeumann a.rank) := by
    intro p; rw [hV_eq]; simp only [ZFSet.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, zfSet_mk_func_mem domV i, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have h1 : ZFSet.mk a.out ∈ ZFSet.mk domV.out := by rwa [ZFSet.mk_out, ZFSet.mk_out]
      rcases ZFSet.mk_mem_iff.mp h1 with ⟨i, hi⟩
      have haeq : ZFSet.mk (domV.out.Func i) = a := (ZFSet.sound hi.symm).trans (ZFSet.mk_out a)
      exact ⟨i, by rw [haeq]⟩
  have hV_fn : ZFSet.IsFunc domV R_V (xs V_i) := by
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · rcases (hV_mem p).mp hp with ⟨a, ha, rfl⟩
      exact ZFSet.pair_mem_prod.mpr ⟨ha, hR_V a ha⟩
    · refine ⟨ZFSet.vonNeumann a.rank, (hV_mem _).mpr ⟨a, ha, rfl⟩, fun y hy => ?_⟩
      rcases (hV_mem _).mp hy with ⟨a', _, heq⟩
      rw [ZFSet.pair_inj] at heq
      rw [heq.1, heq.2]
  simp only [isVNSeqF, BoundedFormula.realize_inf, zfSet_realize_isLimitOrdF,
    BoundedFormula.realize_ex, zfSet_realize_isSuccOrdF, zfSet_realize_isFuncF,
    realize_emptyF, zfSet_realize_memOpairF, realize_ballF, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, zfSet_realize_isPowerF, zfSet_realize_isUnionImgF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, hlam_eq, hW_eq]
  have hlam1 : insert lam.toZFSet lam.toZFSet = (lam + 1).toZFSet :=
    (Ordinal.toZFSet_add_one lam).symm
  have hlam2 : insert (lam + 1).toZFSet (lam + 1).toZFSet = domV :=
    (Ordinal.toZFSet_add_one (lam + 1)).symm
  refine ⟨⟨ZFSet.isOrdinal_toZFSet lam, by rwa [Ordinal.rank_toZFSet]⟩,
    (lam + 1).toZFSet, hlam1.symm, domV,
    ⟨⟨⟨⟨⟨hlam2.symm, ⟨R_V, hV_fn⟩⟩, ⟨∅, fun a => ZFSet.notMem_empty a,
      (hV_mem _).mpr ⟨∅, by
        rw [← Ordinal.toZFSet_zero]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (hlam_lim.bot_lt.trans ((Order.lt_succ lam).trans (Order.lt_succ _))),
        by simp [ZFSet.vonNeumann_zero]⟩⟩⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · intro α hα β hβ va hva vb hvb
    have hα_ord := (ZFSet.isOrdinal_toZFSet _).mem hα
    have hβ_eq : β = (α.rank + 1).toZFSet := by
      rw [hβ, Ordinal.toZFSet_add_one, hα_ord.toZFSet_rank_eq]
    rcases (hV_mem _).mp hva with ⟨a', _, ha'⟩
    rw [ZFSet.pair_inj] at ha'
    rcases (hV_mem _).mp hvb with ⟨b', _, hb'⟩
    rw [ZFSet.pair_inj] at hb'
    rw [ha'.2, hb'.2, ← ha'.1, ← hb'.1, hβ_eq, Ordinal.rank_toZFSet, ZFSet.vonNeumann_add_one]
  · intro μ hμ ⟨hμ_ord, hμ_lim⟩ vμ hvμ z
    rcases (hV_mem _).mp hvμ with ⟨m', _, hm'⟩
    rw [ZFSet.pair_inj] at hm'
    rw [hm'.2, ← hm'.1, ZFSet.vonNeumann_of_isSuccPrelimit hμ_lim.isSuccPrelimit, ZFSet.mem_iUnion]
    constructor
    · rintro ⟨⟨α, hα⟩, hz⟩
      have hα_mem : α.toZFSet ∈ μ := by
        rw [← hμ_ord.toZFSet_rank_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
      have hα_dom : α.toZFSet ∈ domV := (ZFSet.isOrdinal_toZFSet _).isTransitive μ hμ hα_mem
      exact ⟨α.toZFSet, hα_mem, ZFSet.vonNeumann α,
        (hV_mem _).mpr ⟨α.toZFSet, hα_dom, by rw [Ordinal.rank_toZFSet]⟩, hz⟩
    · rintro ⟨αZ, hαZ, w, hw, hzw⟩
      rcases (hV_mem _).mp hw with ⟨a', _, ha'⟩
      rw [ZFSet.pair_inj] at ha'
      have hα_lt : αZ.rank < μ.rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem (hμ_ord.mem hαZ) hμ_ord).mpr hαZ
      exact ⟨⟨αZ.rank, hα_lt⟩, by simpa [ha'.1, ha'.2] using hzw⟩
  · exact (hV_mem _).mpr ⟨(lam + 1).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _),
      by rw [Ordinal.rank_toZFSet]⟩

private lemma zfSet_realize_I1_backward (hI1 : ExistsI1.{u}) : ZFSet.{u} ⊨ I1_sentence := by
  classical
  rcases hI1 with ⟨lam, hlam_lim, jFun, ⟨x0, hx0ne⟩, hj_elem⟩
  let W0 := ZFSet.vonNeumann (lam + 1)
  let _ : L_ZFC.Structure {x : ZFSet.{u} // x ∈ W0} := zfSetSubStructure W0
  let ωZ : ZFSet.{u} := (ω : Ordinal.{u}).toZFSet
  let domV : ZFSet.{u} := (lam + 1 + 1).toZFSet
  let V : ZFSet.{u} := ZFSet.range fun i : domV.out.Type =>
    let a := ZFSet.mk (domV.out.Func i)
    ZFSet.pair a (ZFSet.vonNeumann a.rank)
  let Form : ZFSet.{u} := ZFSet.range fun p : ULift.{u} (Σ n : ℕ, L_ZFC.BoundedFormula Empty n) =>
    zfEncode.{u} p.down.2
  have hForm_mem : ∀ c : ZFSet.{u}, c ∈ Form ↔
      ∃ (n : ℕ) (φ : L_ZFC.BoundedFormula Empty n), c = zfEncode.{u} φ := by
    intro c; simp only [Form, ZFSet.mem_range]
    constructor
    · rintro ⟨⟨⟨n, φ⟩⟩, rfl⟩; exact ⟨n, φ, rfl⟩
    · rintro ⟨n, φ, rfl⟩; exact ⟨⟨⟨n, φ⟩⟩, rfl⟩
  let S : ZFSet.{u} :=
    (Form.prod (ZFSet.iUnion fun n : ℕ => (ZFSet.prod (zfNat n) W0).powerset)).sep fun p =>
      ∃ (n : ℕ) (φ : L_ZFC.BoundedFormula Empty n) (as : Fin n → {x : ZFSet.{u} // x ∈ W0}),
        p = ZFSet.pair (zfEncode.{u} φ) (zfTuple as) ∧ φ.Realize Empty.elim as
  have hS_mem : ∀ c s : ZFSet.{u}, ZFSet.pair c s ∈ S ↔
      ∃ (n : ℕ) (φ : L_ZFC.BoundedFormula Empty n) (as : Fin n → {x : ZFSet.{u} // x ∈ W0}),
        c = zfEncode.{u} φ ∧ s = zfTuple as ∧ φ.Realize Empty.elim as := by
    intro c s
    simp only [S, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.mem_iUnion, ZFSet.mem_powerset,
      ZFSet.pair_inj]
    constructor
    · rintro ⟨_, n, φ, as, ⟨rfl, rfl⟩, hreal⟩; exact ⟨n, φ, as, rfl, rfl, hreal⟩
    · rintro ⟨n, φ, as, rfl, rfl, hreal⟩
      refine ⟨⟨(hForm_mem _).mpr ⟨n, φ, rfl⟩, n, (zfTuple_isFunc as).1⟩,
        n, φ, as, ⟨rfl, rfl⟩, hreal⟩
  have hS_enc : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n)
      (as : Fin n → {x : ZFSet.{u} // x ∈ W0}),
      ZFSet.pair (zfEncode.{u} φ) (zfTuple as) ∈ S ↔ φ.Realize Empty.elim as := by
    intro n φ as
    rw [hS_mem]
    constructor
    · rintro ⟨n', φ', as', heq_c, heq_s, hreal⟩
      have hn : n = n' := zfEncode_tag_eq heq_c
      subst hn
      have hφ' : φ = φ' := zfEncode_inj_same heq_c
      subst hφ'
      have has : as = as' := by
        funext i
        have hm : ZFSet.pair (zfNat i.1) (as i).1 ∈ zfTuple as' := by
          rw [← heq_s, mem_zfTuple_iff]; exact ⟨i, rfl⟩
        rcases (mem_zfTuple_iff as' _).mp hm with ⟨j, hj⟩
        rw [ZFSet.pair_inj] at hj
        have : i = j := Fin.ext (zfNat_inj hj.1)
        exact Subtype.ext (this ▸ hj.2)
      rwa [has]
    · intro hreal; exact ⟨n, φ, as, rfl, rfl, hreal⟩
  have hFunc_to_tuple : ∀ {n : ℕ} {s : ZFSet.{u}}, ZFSet.IsFunc (zfNat n) W0 s →
      ∃ as : Fin n → {x : ZFSet.{u} // x ∈ W0}, s = zfTuple as := by
    intro n s hs
    let as : Fin n → {x : ZFSet.{u} // x ∈ W0} := fun i =>
      zfToFun hs ⟨zfNat i.1, zfNat_mem_zfNat_iff.mpr i.2⟩
    refine ⟨as, ZFSet.ext fun p => ?_⟩
    rw [mem_zfTuple_iff]
    constructor
    · intro hp
      rcases ZFSet.mem_prod.mp (hs.1 hp) with ⟨a, ha, b, _, rfl⟩
      rw [zfNat_eq_toZFSet] at ha
      have ha_ord := (ZFSet.isOrdinal_toZFSet _).mem ha
      have ha_lt : a.rank < (n : Ordinal.{u}) :=
        Ordinal.toZFSet_mem_toZFSet_iff.mp (by rwa [ha_ord.toZFSet_rank_eq])
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (ha_lt.trans (Ordinal.natCast_lt_omega0 n))
      have hkn : k < n := Nat.cast_lt.mp (hk ▸ ha_lt)
      have ha_eq : a = zfNat k := by rw [← ha_ord.toZFSet_rank_eq, hk, zfNat_eq_toZFSet]
      subst ha_eq
      have hb_eq : b = (as ⟨k, hkn⟩).1 :=
        (pair_mem_iff_zfToFun hs ⟨zfNat k, zfNat_mem_zfNat_iff.mpr hkn⟩ b).mp hp
      exact ⟨⟨k, hkn⟩, by rw [hb_eq]⟩
    · rintro ⟨i, rfl⟩
      exact (pair_mem_iff_zfToFun hs ⟨zfNat i.1, zfNat_mem_zfNat_iff.mpr i.2⟩ (as i).1).mpr rfl
  have hmem_omega_nat : ∀ {m : ZFSet.{u}}, m ∈ ωZ → ∃ n : ℕ, m = zfNat n := by
    intro m hm
    have hm_ord := (ZFSet.isOrdinal_toZFSet _).mem hm
    have hm_lt : m.rank < ω :=
      Ordinal.toZFSet_mem_toZFSet_iff.mp (by rwa [hm_ord.toZFSet_rank_eq])
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hm_lt
    exact ⟨n, by rw [← hm_ord.toZFSet_rank_eq, hn, zfNat_eq_toZFSet]⟩
  have hTuple_dom_inj : ∀ {n₁ n₂ : ℕ} {a₁ : Fin n₁ → {x : ZFSet.{u} // x ∈ W0}}
      {a₂ : Fin n₂ → {x : ZFSet.{u} // x ∈ W0}}, zfTuple a₁ = zfTuple a₂ → n₁ = n₂ := by
    intro n₁ n₂ a₁ a₂ heq
    have hd1 := zfTuple_isFunc a₁
    have hd2 := zfTuple_isFunc a₂
    rw [heq] at hd1
    apply zfNat_inj
    ext a
    constructor
    · intro ha; obtain ⟨y, hy, _⟩ := hd1.2 a ha; exact (ZFSet.pair_mem_prod.mp (hd2.1 hy)).1
    · intro ha; obtain ⟨y, hy, _⟩ := hd2.2 a ha; exact (ZFSet.pair_mem_prod.mp (hd1.1 hy)).1
  simp only [Sentence.Realize, Formula.Realize, I1_sentence,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_isOmegaF, realize_emptyF, zfSet_realize_isSuccOrdF, zfSet_mem_iff,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨ωZ, rfl, zfNat 0, fun a => ZFSet.notMem_empty a, zfNat 1, rfl, zfNat 2, rfl,
    zfNat 3, rfl, zfNat 4, rfl, lam.toZFSet, V, W0,
    zfSet_realize_isVNSeqF_of hlam_lim rfl rfl rfl, Form, S, ⟨?_, ?_⟩, zfGraph jFun, ?_⟩
  · -- `isFormClosedF`
    simp only [isFormClosedF, BoundedFormula.realize_inf, realize_ballF,
      BoundedFormula.realize_all, BoundedFormula.realize_imp,
      zfSet_realize_opair3F, zfSet_realize_opair4F, zfSet_realize_hasArityF,
      zfSet_realize_isSuccOrdF, realize_memF, zfSet_mem_iff,
      z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro m hm c hc; obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      exact (hForm_mem c).mpr ⟨n, .falsum, hc⟩
    · intro m hm i hi j hj
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      obtain ⟨i', rfl⟩ := hmem_omega_nat ((ZFSet.isOrdinal_toZFSet _).isTransitive _ hm hi)
      obtain ⟨j', rfl⟩ := hmem_omega_nat ((ZFSet.isOrdinal_toZFSet _).isTransitive _ hm hj)
      have hi' : i' < n := zfNat_mem_zfNat_iff.mp hi
      have hj' : j' < n := zfNat_mem_zfNat_iff.mp hj
      exact ⟨fun c hc => (hForm_mem c).mpr ⟨n, .equal (bvar ⟨i', hi'⟩) (bvar ⟨j', hj'⟩), hc⟩,
        fun c hc => (hForm_mem c).mpr ⟨n, .rel (l := 2) PUnit.unit ![bvar ⟨i', hi'⟩, bvar ⟨j', hj'⟩], hc⟩⟩
    · intro m hm φZ hφZ ψZ hψZ ⟨⟨t1, p1, h1⟩, ⟨t2, p2, h2⟩⟩ c hc
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      rcases (hForm_mem φZ).mp hφZ with ⟨n1, φ, rfl⟩
      rcases (hForm_mem ψZ).mp hψZ with ⟨n2, ψ, rfl⟩
      have e1 : n1 = n := zfEncode_arity_eq φ t1 p1 h1
      have e2 : n2 = n := zfEncode_arity_eq ψ t2 p2 h2
      cases e1; cases e2
      exact (hForm_mem c).mpr ⟨n, φ.imp ψ, hc⟩
    · intro m hm m' hm' φZ hφZ ⟨t1, p1, h1⟩ c hc
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      have hm'_eq : m' = zfNat (n + 1) := hm'
      subst hm'_eq
      rcases (hForm_mem φZ).mp hφZ with ⟨n1, φ, rfl⟩
      have e1 : n1 = n + 1 := zfEncode_arity_eq φ t1 p1 h1
      cases e1
      exact (hForm_mem c).mpr ⟨n, φ.all, hc⟩
  · -- `isSatRelF`
    simp only [isSatRelF, BoundedFormula.realize_inf, realize_ballF,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_iff, BoundedFormula.realize_ex,
      zfSet_realize_isFuncF, zfSet_realize_opair3F, zfSet_realize_opair4F,
      zfSet_realize_hasArityF, zfSet_realize_isSuccOrdF, zfSet_realize_isSnocF,
      zfSet_realize_memOpairF, realize_memF, zfSet_mem_iff,
      z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro m hm s hs c hc
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      obtain ⟨as, rfl⟩ := hFunc_to_tuple hs
      rw [hc]
      exact (hS_enc (.falsum (n := n)) as).not.mpr id
    · intro m hm s hs i hi j hj c hc
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      obtain ⟨as, rfl⟩ := hFunc_to_tuple hs
      obtain ⟨i', rfl⟩ := hmem_omega_nat ((ZFSet.isOrdinal_toZFSet _).isTransitive _ hm hi)
      obtain ⟨j', rfl⟩ := hmem_omega_nat ((ZFSet.isOrdinal_toZFSet _).isTransitive _ hm hj)
      have hi' : i' < n := zfNat_mem_zfNat_iff.mp hi
      have hj' : j' < n := zfNat_mem_zfNat_iff.mp hj
      rw [hc]
      change ZFSet.pair (zfEncode.{u} (.equal (bvar ⟨i', hi'⟩) (bvar ⟨j', hj'⟩))) (zfTuple as) ∈ S ↔ _
      rw [hS_enc (.equal (bvar ⟨i', hi'⟩) (bvar ⟨j', hj'⟩)) as]
      change (as ⟨i', hi'⟩ = as ⟨j', hj'⟩) ↔ _
      constructor
      · intro h
        refine ⟨(as ⟨i', hi'⟩).1, (mem_zfTuple_iff as _).mpr ⟨⟨i', hi'⟩, rfl⟩, ?_⟩
        rw [h]; exact (mem_zfTuple_iff as _).mpr ⟨⟨j', hj'⟩, rfl⟩
      · rintro ⟨y, hy1, hy2⟩
        rcases (mem_zfTuple_iff as _).mp hy1 with ⟨a, ha⟩
        rcases (mem_zfTuple_iff as _).mp hy2 with ⟨b, hb⟩
        rw [ZFSet.pair_inj] at ha hb
        have ea : (⟨i', hi'⟩ : Fin n) = a := Fin.ext (zfNat_inj ha.1)
        have eb : (⟨j', hj'⟩ : Fin n) = b := Fin.ext (zfNat_inj hb.1)
        exact Subtype.ext (by rw [ea, eb, ← ha.2, ← hb.2])
    · intro m hm s hs i hi j hj c hc
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      obtain ⟨as, rfl⟩ := hFunc_to_tuple hs
      obtain ⟨i', rfl⟩ := hmem_omega_nat ((ZFSet.isOrdinal_toZFSet _).isTransitive _ hm hi)
      obtain ⟨j', rfl⟩ := hmem_omega_nat ((ZFSet.isOrdinal_toZFSet _).isTransitive _ hm hj)
      have hi' : i' < n := zfNat_mem_zfNat_iff.mp hi
      have hj' : j' < n := zfNat_mem_zfNat_iff.mp hj
      rw [hc]
      change ZFSet.pair (zfEncode.{u} (.rel (l := 2) PUnit.unit ![bvar ⟨i', hi'⟩, bvar ⟨j', hj'⟩]))
        (zfTuple as) ∈ S ↔ _
      rw [hS_enc (.rel (l := 2) PUnit.unit ![bvar ⟨i', hi'⟩, bvar ⟨j', hj'⟩]) as]
      change (as ⟨i', hi'⟩).1 ∈ (as ⟨j', hj'⟩).1 ↔ _
      constructor
      · intro hmem
        exact ⟨(as ⟨i', hi'⟩).1, (as ⟨j', hj'⟩).1,
          ⟨(mem_zfTuple_iff as _).mpr ⟨⟨i', hi'⟩, rfl⟩,
           (mem_zfTuple_iff as _).mpr ⟨⟨j', hj'⟩, rfl⟩⟩, hmem⟩
      · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
        rcases (mem_zfTuple_iff as _).mp hx with ⟨a, ha⟩
        rcases (mem_zfTuple_iff as _).mp hy with ⟨b, hb⟩
        rw [ZFSet.pair_inj] at ha hb
        have ea : (⟨i', hi'⟩ : Fin n) = a := Fin.ext (zfNat_inj ha.1)
        have eb : (⟨j', hj'⟩ : Fin n) = b := Fin.ext (zfNat_inj hb.1)
        rw [ea, eb, ← ha.2, ← hb.2]; exact hxy
    · intro m hm s hs φZ hφZ ψZ hψZ ⟨⟨t1, p1, h1⟩, ⟨t2, p2, h2⟩⟩ c hc
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      obtain ⟨as, rfl⟩ := hFunc_to_tuple hs
      rcases (hForm_mem φZ).mp hφZ with ⟨n1, φ, rfl⟩
      rcases (hForm_mem ψZ).mp hψZ with ⟨n2, ψ, rfl⟩
      have e1 : n1 = n := zfEncode_arity_eq φ t1 p1 h1
      have e2 : n2 = n := zfEncode_arity_eq ψ t2 p2 h2
      subst e1; subst e2
      rw [hc]
      change ZFSet.pair (zfEncode.{u} (φ.imp ψ)) (zfTuple as) ∈ S ↔ _
      rw [hS_enc (φ.imp ψ) as, hS_enc φ as, hS_enc ψ as, BoundedFormula.realize_imp]
    · intro m hm m' hm' s hs φZ hφZ ⟨t1, p1, h1⟩ c hc
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      have hm'_eq : m' = zfNat (n + 1) := hm'
      subst hm'_eq
      obtain ⟨as, rfl⟩ := hFunc_to_tuple hs
      rcases (hForm_mem φZ).mp hφZ with ⟨n1, φ, rfl⟩
      have e1 : n1 = n + 1 := zfEncode_arity_eq φ t1 p1 h1
      subst e1
      rw [hc]
      change ZFSet.pair (zfEncode.{u} φ.all) (zfTuple as) ∈ S ↔ _
      rw [hS_enc φ.all as, BoundedFormula.realize_all]
      constructor
      · intro hall a ha s' hs'
        have hs'_eq : s' = zfTuple (Fin.snoc as ⟨a, ha⟩) :=
          ZFSet.ext fun z => (hs' z).trans (zfTuple_snoc as ⟨a, ha⟩ z).symm
        rw [hs'_eq]; exact (hS_enc φ (Fin.snoc as ⟨a, ha⟩)).mpr (hall ⟨a, ha⟩)
      · intro hall a
        exact (hS_enc φ (Fin.snoc as a)).mp (hall a.1 a.2 (zfTuple (Fin.snoc as a)) (zfTuple_snoc as a))
  · -- `isI1EmbF`
    simp only [isI1EmbF, BoundedFormula.realize_inf, zfSet_realize_isFuncF,
      realize_bexF, BoundedFormula.realize_not, zfSet_realize_memOpairF,
      realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_iff, zfSet_mem_iff,
      z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨⟨zfGraph_isFunc jFun, ⟨x0.1, x0.2, fun hmem => ?_⟩⟩, ?_⟩
    · rcases (mem_zfGraph_iff jFun _).mp hmem with ⟨y, hy⟩
      rw [ZFSet.pair_inj] at hy
      have : y = x0 := Subtype.ext hy.1.symm
      exact hx0ne (Subtype.ext (this ▸ hy.2.symm))
    · intro m hm φZ hφZ s hs js hjs hcomp
      obtain ⟨n, rfl⟩ := hmem_omega_nat hm
      obtain ⟨as, rfl⟩ := hFunc_to_tuple hs
      obtain ⟨jas, rfl⟩ := hFunc_to_tuple hjs
      have hjas_eq : jas = fun i => jFun (as i) := by
        funext i
        have hp := hcomp (zfNat i.1) (zfNat_mem_zfNat_iff.mpr i.2) (as i).1 (jFun (as i)).1
          ⟨(mem_zfTuple_iff as _).mpr ⟨i, rfl⟩, (mem_zfGraph_iff jFun _).mpr ⟨as i, rfl⟩⟩
        rcases (mem_zfTuple_iff jas _).mp hp with ⟨k, hk⟩
        rw [ZFSet.pair_inj] at hk
        have : i = k := Fin.ext (zfNat_inj hk.1)
        exact Subtype.ext (this ▸ hk.2.symm)
      subst hjas_eq
      rcases (hForm_mem φZ).mp hφZ with ⟨n1, φ, rfl⟩
      by_cases hn : n1 = n
      · subst hn
        rw [hS_enc φ as, hS_enc φ (fun i => jFun (as i))]
        exact hj_elem φ as
      · constructor <;> intro h
        · rcases (hS_mem _ _).mp h with ⟨n2, φ2, as2, heq1, heq2, _⟩
          exact (hn ((zfEncode_tag_eq heq1).trans (hTuple_dom_inj heq2).symm)).elim
        · rcases (hS_mem _ _).mp h with ⟨n2, φ2, as2, heq1, heq2, _⟩
          exact (hn ((zfEncode_tag_eq heq1).trans (hTuple_dom_inj heq2).symm)).elim

/-- **Exact faithfulness of `I1_sentence`**: `ZFSet.{u} ⊨ I1_sentence` holds if and only if
the native rank-into-rank axiom `ExistsI1.{u}` holds. -/
theorem I1_sentence_faithful :
    (ZFSet.{u} ⊨ I1_sentence) ↔ ExistsI1.{u} :=
  ⟨zfSet_realize_I1_forward, zfSet_realize_I1_backward⟩

end L_ZFC
end Erdos598

