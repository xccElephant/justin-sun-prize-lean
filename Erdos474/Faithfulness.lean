/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Combinatorics
public import Erdos474.Syntax
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.ZFC.Cardinal
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Soundness of `ZFC` in `ZFSet` and Exact Faithfulness of `E474_sentence` & `MC_sentence`

This module equips Mathlib's `ZFSet.{u}` with the canonical `L_ZFC`-structure `(· ∈ ·)` and
proves:

1. `zfSet_models_ZFC`: `ZFSet.{u} ⊨ ZFC`, giving unconditional `ZFC_consistent` and
   `exists_countable_ZFC_model`.
2. Full realization equivalences in `ZFSet.{u}` for all set-theoretic predicates defined in
   `Erdos474.Syntax` (`isFuncF`, `isInjF`, `isBijF`, `cardLeF`, `cardEqF`, `cardLtF`,
   `isOrdinalF`, `isLimitOrdF`, `isOmegaF`, `isFiniteF`, `isCardinalF`, `isSuccCardF`,
   `isAlephOmegaF`, `isFinSubF`).
3. `erdos623_sentence_faithful`: `(ZFSet.{u} ⊨ E623_sentence) ↔ Erdos474Statement.{u}`.
4. `MC_sentence_faithful`: `(ZFSet.{u} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{u}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Cardinal Ordinal FirstOrder

universe u

namespace Erdos474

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

/-! ### 4. Faithfulness of `E474_sentence` and `MC_sentence` in `ZFSet.{u}` -/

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

lemma zfSet_realize_isPairs2F {n : ℕ} (U X : Fin n) (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isPairs2F U X).Realize v xs ↔
      ∀ p : ZFSet.{u}, p ∈ xs U ↔
        ∃ a ∈ xs X, ∃ b ∈ xs X, a ≠ b ∧ p = ({a, b} : ZFSet.{u}) := by
  simp only [realize_isPairs2F, zfSet_mem_iff]
  constructor
  · intro h p
    rw [h p]
    constructor
    · rintro ⟨a, ha, b, hb, hne, hp⟩
      refine ⟨a, ha, b, hb, hne, ?_⟩
      ext z; simp [hp z]
    · rintro ⟨a, ha, b, hb, hne, rfl⟩
      exact ⟨a, ha, b, hb, hne, fun z => by simp⟩
  · intro h p
    rw [h p]
    constructor
    · rintro ⟨a, ha, b, hb, hne, rfl⟩
      exact ⟨a, ha, b, hb, hne, fun z => by simp⟩
    · rintro ⟨a, ha, b, hb, hne, hp⟩
      refine ⟨a, ha, b, hb, hne, ?_⟩
      ext z; simp [hp z]

/-- The von Neumann ordinal `3 = {0, 1, 2}` in `ZFSet.{u}`. -/
def zfThree : ZFSet.{u} :=
  {∅, ({∅} : ZFSet.{u}), ({∅, ({∅} : ZFSet.{u})} : ZFSet.{u})}

lemma zfSet_realize_isThreeF {n : ℕ} (T : Fin n) (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isThreeF T).Realize v xs ↔ xs T = zfThree.{u} := by
  simp only [realize_isThreeF, zfSet_mem_iff]
  constructor
  · rintro ⟨z₀, z₁, z₂, hz₀, hz₁, hz₂, hT⟩
    have h0 : z₀ = ∅ := by ext w; simp [hz₀ w]
    subst h0
    have h1 : z₁ = ({∅} : ZFSet.{u}) := by ext w; simp [hz₁ w]
    subst h1
    have h2 : z₂ = ({∅, ({∅} : ZFSet.{u})} : ZFSet.{u}) := by
      ext w; simp [hz₂ w]
    subst h2
    ext w
    simp [hT w, zfThree, or_assoc]
  · intro h
    rw [h]
    refine ⟨∅, {∅}, {∅, ({∅} : ZFSet.{u})},
      fun w => ZFSet.notMem_empty w,
      fun w => by simp,
      fun w => by simp,
      fun w => by simp [zfThree, or_assoc]⟩

/-- Canonical bijection between `Fin 3` and the von Neumann ordinal `zfThree.{u}`. -/
noncomputable def fin3EquivZfThree : Fin 3 ≃ zfThree.{u} := by
  let z0 : ZFSet.{u} := ∅
  let z1 : ZFSet.{u} := {∅}
  let z2 : ZFSet.{u} := {∅, ({∅} : ZFSet.{u})}
  have h01 : z0 ≠ z1 := by
    intro h
    have hm : (∅ : ZFSet.{u}) ∈ z0 := by rw [h]; simp [z1]
    exact ZFSet.notMem_empty ∅ hm
  have h02 : z0 ≠ z2 := by
    intro h
    have hm : (∅ : ZFSet.{u}) ∈ z0 := by rw [h]; simp [z2]
    exact ZFSet.notMem_empty ∅ hm
  have h12 : z1 ≠ z2 := by
    intro h
    have hm : z1 ∈ z1 := by
      have : z1 ∈ z2 := by simp [z2, z1]
      rwa [← h] at this
    have h10 : z1 = z0 := by simpa [z1, z0] using hm
    exact h01 h10.symm
  have hmem : ∀ w : ZFSet.{u}, w ∈ zfThree.{u} ↔ w = z0 ∨ w = z1 ∨ w = z2 := by
    intro w; simp [zfThree, z0, z1, z2]
  refine Equiv.ofBijective
    (fun k : Fin 3 =>
      match k with
      | ⟨0, _⟩ => ⟨z0, (hmem z0).mpr (Or.inl rfl)⟩
      | ⟨1, _⟩ => ⟨z1, (hmem z1).mpr (Or.inr (Or.inl rfl))⟩
      | ⟨2, _⟩ => ⟨z2, (hmem z2).mpr (Or.inr (Or.inr rfl))⟩) ⟨?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [Subtype.mk.injEq] at hab <;> first
      | rfl | exact (h01 hab).elim | exact (h01 hab.symm).elim
      | exact (h02 hab).elim | exact (h02 hab.symm).elim
      | exact (h12 hab).elim | exact (h12 hab.symm).elim
  · rintro ⟨w, hw⟩
    rcases (hmem w).mp hw with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma zfSet_mk_shrink (X : ZFSet.{0}) : #(Shrink.{0} X) = X.card := by
  have h1 : Cardinal.lift.{1, 0} #(Shrink.{0} X) = #X := by simp
  have h2 : #X = Cardinal.lift.{1, 0} X.card := ZFSet.cardinalMk_coe_sort
  exact Cardinal.lift_inj.mp (h1.trans h2)

/-- **Exact faithfulness of `E474_sentence`**: `ZFSet.{0} ⊨ E474_sentence` holds if and only if
the native Mathlib statement `Erdos474Statement` holds. -/
theorem erdos474_sentence_faithful :
    (ZFSet.{0} ⊨ E474_sentence) ↔ Erdos474Statement := by
  classical
  let ωZ : ZFSet.{0} := (ω : Ordinal.{0}).toZFSet
  let PZ : ZFSet.{0} := ωZ.powerset
  have hωcard : ωZ.card = ℵ₀ := by
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0]
  have hPcard : PZ.card = 2 ^ ℵ₀ := by
    rw [ZFSet.card_powerset, hωcard]
  have hRcard : #(ℝ : Type 0) = #(Shrink.{0} PZ) := by
    rw [zfSet_mk_shrink PZ, hPcard]; exact Cardinal.mk_real
  constructor
  · intro hsat
    simp only [Sentence.Realize, Formula.Realize, E474_sentence,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_ballF, realize_bexF,
      realize_subF, realize_eqF, realize_pairF, zfSet_realize_isOmegaF, zfSet_realize_isPowerF,
      zfSet_realize_cardEqF, zfSet_realize_isPairs2F, zfSet_realize_isThreeF,
      zfSet_realize_isFuncF, zfSet_realize_cardLeF, zfSet_realize_memOpairF,
      zfSet_mem_iff, z0, z1, z2, z3, z4, z5, z6, Fin.snoc_last, Fin.snoc_castSucc] at hsat
    let UZ : ZFSet.{0} := PZ.powerset.sep fun p => ∃ a ∈ PZ, ∃ b ∈ PZ, a ≠ b ∧ p = ({a, b} : ZFSet.{0})
    have hUZ : ∀ p : ZFSet.{0}, p ∈ UZ ↔ ∃ a ∈ PZ, ∃ b ∈ PZ, a ≠ b ∧ p = ({a, b} : ZFSet.{0}) := by
      intro p
      simp only [UZ, ZFSet.mem_sep, ZFSet.mem_powerset]
      constructor
      · exact fun h => h.2
      · rintro ⟨a, ha, b, hb, hne, rfl⟩
        refine ⟨fun z hz => ?_, a, ha, b, hb, hne, rfl⟩
        rcases (by simpa using hz : z = a ∨ z = b) with rfl | rfl <;> assumption
    obtain ⟨c, hc_fn, hc_hit⟩ := hsat ωZ rfl PZ rfl PZ rfl UZ hUZ zfThree rfl
    obtain ⟨eR0⟩ := Cardinal.eq.mp hRcard
    let eR : ℝ ≃ PZ := eR0.trans (equivShrink PZ).symm
    refine erdos474_iff_symm_fn.mpr ?_
    let cFun : ℝ → ℝ → Fin 3 := fun x y =>
      if h : x = y then 0
      else
        have hne : (eR x).1 ≠ (eR y).1 := fun heq => h (eR.injective (Subtype.ext heq))
        have hpU : ({(eR x).1, (eR y).1} : ZFSet.{0}) ∈ UZ :=
          (hUZ _).mpr ⟨(eR x).1, (eR x).2, (eR y).1, (eR y).2, hne, rfl⟩
        let yval := Classical.choose (hc_fn.2 _ hpU)
        have hy_mem : ZFSet.pair ({(eR x).1, (eR y).1} : ZFSet.{0}) yval ∈ c :=
          (Classical.choose_spec (hc_fn.2 _ hpU)).1
        have hyT : yval ∈ zfThree.{0} := (ZFSet.pair_mem_prod.mp (hc_fn.1 hy_mem)).2
        fin3EquivZfThree.symm ⟨yval, hyT⟩
    have hcFun_val : ∀ x y : ℝ, x ≠ y → ∀ k : ZFSet.{0},
        ZFSet.pair ({(eR x).1, (eR y).1} : ZFSet.{0}) k ∈ c →
        ∀ hkT : k ∈ zfThree.{0}, cFun x y = fin3EquivZfThree.symm ⟨k, hkT⟩ := by
      intro x y hne k hk hkT
      simp only [cFun, dite_eq_right_of_eq_false (eq_false hne)]
      congr 1
      apply Subtype.ext
      have hpU : ({(eR x).1, (eR y).1} : ZFSet.{0}) ∈ UZ :=
        (hUZ _).mpr ⟨(eR x).1, (eR x).2, (eR y).1, (eR y).2,
          fun heq => hne (eR.injective (Subtype.ext heq)), rfl⟩
      exact ((Classical.choose_spec (hc_fn.2 _ hpU)).2 k hk).symm
    have hcFun_sym : ∀ x y : ℝ, cFun x y = cFun y x := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hyx : y ≠ x := Ne.symm hxy
        have hne : (eR x).1 ≠ (eR y).1 := fun heq => hxy (eR.injective (Subtype.ext heq))
        have hpU : ({(eR x).1, (eR y).1} : ZFSet.{0}) ∈ UZ :=
          (hUZ _).mpr ⟨(eR x).1, (eR x).2, (eR y).1, (eR y).2, hne, rfl⟩
        obtain ⟨k, hmem, _⟩ := hc_fn.2 _ hpU
        have hkT : k ∈ zfThree.{0} := (ZFSet.pair_mem_prod.mp (hc_fn.1 hmem)).2
        have h1 := hcFun_val x y hxy k hmem hkT
        have hpair : ({(eR x).1, (eR y).1} : ZFSet.{0}) = {(eR y).1, (eR x).1} := by
          ext z; simp [or_comm]
        have h2 := hcFun_val y x hyx k (hpair ▸ hmem) hkT
        exact h1.trans h2.symm
    refine ⟨cFun, hcFun_sym, fun A hA k => ?_⟩
    let AZ : ZFSet.{0} := PZ.sep fun z => ∃ x ∈ A, (eR x).1 = z
    have hAZ_sub : ∀ a : ZFSet.{0}, a ∈ AZ → a ∈ PZ := fun a ha => (ZFSet.mem_sep.mp ha).1
    have hAZ_unc : ¬ (AZ.card ≤ ωZ.card) := by
      intro hle
      rw [hωcard] at hle
      have hcnt : Countable (Shrink.{0} AZ) := by
        apply Cardinal.mk_le_aleph0_iff.mp
        rwa [zfSet_mk_shrink AZ]
      have hcntAZ : Countable AZ := (Equiv.countable_iff (equivShrink AZ)).mpr hcnt
      have hAcnt : A.Countable := by
        have hinj : Function.Injective (fun x : A => (⟨(eR x.1).1,
            ZFSet.mem_sep.mpr ⟨(eR x.1).2, x.1, x.2, rfl⟩⟩ : AZ)) := by
          intro x₁ x₂ heq
          have h1 : (eR x₁.1).1 = (eR x₂.1).1 := congrArg (fun z : AZ => z.1) heq
          exact Subtype.ext (eR.injective (Subtype.ext h1))
        exact Set.countable_coe_iff.mp (@Function.Injective.countable _ _ hcntAZ _ hinj)
      exact hA hAcnt
    obtain ⟨zx, hzx, zy, hzy, hzne, p, hp, hcp⟩ :=
      hc_hit AZ ⟨hAZ_sub, hAZ_unc⟩ (fin3EquivZfThree k).1 (fin3EquivZfThree k).2
    rcases (ZFSet.mem_sep.mp hzx).2 with ⟨x, hxA, hxEq⟩
    rcases (ZFSet.mem_sep.mp hzy).2 with ⟨y, hyA, hyEq⟩
    have hxy : x ≠ y := fun h => hzne (hxEq.symm.trans ((congrArg (fun r => (eR r).1) h).trans hyEq))
    have hpeq : p = ({(eR x).1, (eR y).1} : ZFSet.{0}) := by
      ext z; simp [hp z, hxEq, hyEq]
    subst hpeq
    refine ⟨x, hxA, y, hyA, hxy, ?_⟩
    have hval := hcFun_val x y hxy (fin3EquivZfThree k).1 hcp (fin3EquivZfThree k).2
    rw [hval]
    exact Equiv.symm_apply_apply fin3EquivZfThree k
  · intro hE474
    obtain ⟨c, hcsym, hc⟩ := erdos474_iff_symm_fn.mp hE474
    simp only [Sentence.Realize, Formula.Realize, E474_sentence,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_ballF, realize_bexF,
      realize_subF, realize_eqF, realize_pairF, zfSet_realize_isOmegaF, zfSet_realize_isPowerF,
      zfSet_realize_cardEqF, zfSet_realize_isPairs2F, zfSet_realize_isThreeF,
      zfSet_realize_isFuncF, zfSet_realize_cardLeF, zfSet_realize_memOpairF,
      zfSet_mem_iff, z0, z1, z2, z3, z4, z5, z6, Fin.snoc_last, Fin.snoc_castSucc]
    rintro ωZ' hω' PZ' hP' X hXcard U hU T hT'
    subst hω' hP' hT'
    have hXR : #(Shrink.{0} X) = #(ℝ : Type 0) := by
      rw [zfSet_mk_shrink X, hXcard, ← zfSet_mk_shrink PZ, ← hRcard]
    obtain ⟨eX0⟩ := Cardinal.eq.mp hXR
    let eX : X ≃ ℝ := (equivShrink X).trans eX0
    let colZ : ZFSet.{0} → ZFSet.{0} := fun p =>
      if h : ∃ a : X, ∃ b : X, p = ({a.1, b.1} : ZFSet.{0}) then
        let a := Classical.choose h
        let b := Classical.choose (Classical.choose_spec h)
        (fin3EquivZfThree (c (eX a) (eX b))).1
      else ∅
    have hcolZ_pair : ∀ (a b : X),
        colZ ({a.1, b.1} : ZFSet.{0}) = (fin3EquivZfThree (c (eX a) (eX b))).1 := by
      intro a b
      have hex : ∃ a' : X, ∃ b' : X, ({a.1, b.1} : ZFSet.{0}) = {a'.1, b'.1} := ⟨a, b, rfl⟩
      simp only [colZ, dite_eq_left_of_eq_true (eq_true hex)]
      set a' := Classical.choose hex
      set b' := Classical.choose (Classical.choose_spec hex)
      change (fin3EquivZfThree (c (eX a') (eX b'))).1 = (fin3EquivZfThree (c (eX a) (eX b))).1
      have hpeq : ({a.1, b.1} : ZFSet.{0}) = {a'.1, b'.1} :=
        Classical.choose_spec (Classical.choose_spec hex)
      have ha_mem : a.1 ∈ ({a'.1, b'.1} : ZFSet.{0}) := hpeq ▸ by simp
      have hb_mem : b.1 ∈ ({a'.1, b'.1} : ZFSet.{0}) := hpeq ▸ by simp
      have ha'_mem : a'.1 ∈ ({a.1, b.1} : ZFSet.{0}) := hpeq.symm ▸ by simp
      have hb'_mem : b'.1 ∈ ({a.1, b.1} : ZFSet.{0}) := hpeq.symm ▸ by simp
      rcases (by simpa using ha_mem : a.1 = a'.1 ∨ a.1 = b'.1) with ha1 | ha2
      · rcases (by simpa using hb_mem : b.1 = a'.1 ∨ b.1 = b'.1) with hb1 | hb2
        · have hab : a = b := Subtype.ext (ha1.trans hb1.symm)
          have ha'eq : a' = a := Subtype.ext ha1.symm
          have hb'eq : b' = a := by
            rcases (by simpa using hb'_mem : b'.1 = a.1 ∨ b'.1 = b.1) with h | h
            · exact Subtype.ext h
            · exact Subtype.ext (h.trans (congrArg Subtype.val hab.symm))
          rw [ha'eq, hb'eq, hab]
        · have ha'eq : a' = a := Subtype.ext ha1.symm
          have hb'eq : b' = b := Subtype.ext hb2.symm
          rw [ha'eq, hb'eq]
      · rcases (by simpa using hb_mem : b.1 = a'.1 ∨ b.1 = b'.1) with hb1 | hb2
        · have ha'eq : a' = b := Subtype.ext hb1.symm
          have hb'eq : b' = a := Subtype.ext ha2.symm
          rw [ha'eq, hb'eq, hcsym]
        · have hab : a = b := Subtype.ext (ha2.trans hb2.symm)
          have hb'eq : b' = a := Subtype.ext ha2.symm
          have ha'eq : a' = a := by
            rcases (by simpa using ha'_mem : a'.1 = a.1 ∨ a'.1 = b.1) with h | h
            · exact Subtype.ext h
            · exact Subtype.ext (h.trans (congrArg Subtype.val hab.symm))
          rw [ha'eq, hb'eq, hab]
    let cZ : ZFSet.{0} := (U.prod zfThree.{0}).sep fun q => ∃ p ∈ U, q = ZFSet.pair p (colZ p)
    refine ⟨cZ, ⟨?_, ?_⟩, ?_⟩
    · intro q hq
      exact (ZFSet.mem_sep.mp hq).1
    · intro p hpU
      rcases (hU p).mp hpU with ⟨a, ha, b, hb, _, rfl⟩
      have hcolT : colZ {a, b} ∈ zfThree.{0} := by
        rw [hcolZ_pair ⟨a, ha⟩ ⟨b, hb⟩]; exact (fin3EquivZfThree _).2
      refine ⟨colZ {a, b},
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hpU, hcolT⟩, {a, b}, hpU, rfl⟩,
        fun y hy => ?_⟩
      rcases (ZFSet.mem_sep.mp hy).2 with ⟨p', _, hpeq⟩
      obtain ⟨hp'eq, hyEq⟩ := ZFSet.pair_inj.mp hpeq
      rw [hyEq, ← hp'eq]
    · intro A ⟨hAX, hAunc⟩ k hkT
      let AR : Set ℝ := {r : ℝ | (eX.symm r).1 ∈ A}
      have hAR_unc : ¬ AR.Countable := by
        intro hcnt
        have hAle : A.card ≤ ℵ₀ := by
          have hinj : Function.Injective (fun a : A => (⟨eX ⟨a.1, hAX a.1 a.2⟩, by
              show (eX.symm (eX ⟨a.1, hAX a.1 a.2⟩)).1 ∈ A
              simp [a.2]⟩ : AR)) := by
            intro a₁ a₂ heq
            have h1 : eX ⟨a₁.1, hAX a₁.1 a₁.2⟩ = eX ⟨a₂.1, hAX a₂.1 a₂.2⟩ := congrArg Subtype.val heq
            exact Subtype.ext (congrArg (fun z : X => z.1) (eX.injective h1))
          have hcntAR : Countable AR := hcnt.to_subtype
          have hcntA : Countable A := @Function.Injective.countable _ _ hcntAR _ hinj
          have hcntSh : Countable (Shrink.{0} A) := (Equiv.countable_iff (equivShrink A)).mp hcntA
          rw [← zfSet_mk_shrink A]
          exact Cardinal.mk_le_aleph0_iff.mpr hcntSh
        exact hAunc (hωcard.symm ▸ hAle)
      let kf : Fin 3 := fin3EquivZfThree.symm ⟨k, hkT⟩
      obtain ⟨r₁, hr₁, r₂, hr₂, hrne, hrcol⟩ := hc AR hAR_unc kf
      let x := eX.symm r₁
      let y := eX.symm r₂
      have hxy : x.1 ≠ y.1 := fun heq => hrne (eX.symm.injective (Subtype.ext heq))
      have hpU : ({x.1, y.1} : ZFSet.{0}) ∈ U := (hU _).mpr ⟨x.1, x.2, y.1, y.2, hxy, rfl⟩
      refine ⟨x.1, hr₁, y.1, hr₂, hxy, {x.1, y.1}, fun z => by simp, ?_⟩
      have hcol_eq : colZ ({x.1, y.1} : ZFSet.{0}) = k := by
        rw [hcolZ_pair x y]
        simp only [x, y, Equiv.apply_symm_apply, hrcol, kf, Equiv.apply_symm_apply]
      rw [← hcol_eq]
      exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hpU, hcol_eq ▸ hkT⟩, {x.1, y.1}, hpU, rfl⟩

/-- Exact faithfulness of `MC_sentence`: `ZFSet.{u} ⊨ MC_sentence` holds if and only if
`ExistsMeasurableCardinal.{u}` holds. -/
theorem MC_sentence_faithful :
    (ZFSet.{u} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{u} := by
  classical
  simp only [MC_sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, zfSet_realize_isInfCardinalF, zfSet_realize_isOmegaF,
    realize_memF, realize_ballF, realize_subF, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_emptyF, BoundedFormula.realize_not,
    BoundedFormula.realize_sup, BoundedFormula.realize_iff, realize_singF,
    zfSet_realize_cardLtF, zfSet_mem_iff, z0, z1, z2, z3, z4,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨k, ⟨⟨hk_ord, hk_init, _⟩, ⟨_, rfl, hw_mem⟩⟩,
      U, ⟨⟨⟨⟨⟨⟨hU_sub, hU_empty⟩, hU_top⟩, hU_up⟩, hU_ultra⟩, hU_nonprin⟩, hU_comp⟩⟩
    set κ : Cardinal.{u} := k.card
    have hk_card_rk : k.rank.card = κ := by
      dsimp only [κ]
      conv_rhs => rw [← hk_ord.toZFSet_rank_eq]
      exact (Ordinal.card_toZFSet _).symm
    have hk_eq : k = κ.ord.toZFSet := by
      rw [← hk_ord.toZFSet_rank_eq, ← hk_init.ord_card, hk_card_rk]
    have hκ_unc : ℵ₀ < κ := by
      rw [← hk_card_rk]
      have hlt_rk : ω < k.rank := by
        rw [← Ordinal.rank_toZFSet (ω : Ordinal.{u})]
        exact (ZFSet.IsOrdinal.rank_lt_iff_mem (ZFSet.isOrdinal_toZFSet ω) hk_ord).mpr hw_mem
      rw [← Ordinal.card_omega0]
      exact (hk_init.card_lt_card).mpr hlt_rk
    -- Identify `κ.ord.ToType` with `k`
    let e : κ.ord.ToType ≃ k :=
      { toFun := fun a =>
          ⟨(Ordinal.ToType.toOrd a).1.toZFSet, by
            rw [hk_eq, Ordinal.toZFSet_mem_toZFSet_iff]
            exact (Ordinal.ToType.toOrd a).2⟩
        invFun := fun x =>
          Ordinal.ToType.mk ⟨x.1.rank, by
            have hlt : x.1.rank < k.rank :=
              (ZFSet.IsOrdinal.rank_lt_iff_mem (hk_ord.mem x.2) hk_ord).mpr x.2
            have hk_rk : k.rank = κ.ord := by rw [hk_eq, Ordinal.rank_toZFSet]
            exact hk_rk ▸ hlt⟩
        left_inv := fun a => by
          apply Ordinal.ToType.mk.symm.injective
          apply Subtype.ext
          simp [Ordinal.rank_toZFSet]
        right_inv := fun x => by
          apply Subtype.ext
          simpa using (hk_ord.mem x.2).toZFSet_rank_eq }
    let toZ : Set κ.ord.ToType → ZFSet.{u} := fun A =>
      zfOfSet (X := k) {x : k | e.symm x ∈ A}
    have hmem_toZ : ∀ (A : Set κ.ord.ToType) (a : κ.ord.ToType), (e a).1 ∈ toZ A ↔ a ∈ A := by
      intro A a
      simp only [toZ, mem_zfOfSet_iff]
      constructor
      · rintro ⟨_, h⟩; simpa using h
      · intro h; exact ⟨(e a).2, by simpa using h⟩
    have htoZ_inj : Function.Injective toZ := by
      intro A B hAB
      ext a
      rw [← hmem_toZ A a, ← hmem_toZ B a, hAB]
    let U' : Set (Set κ.ord.ToType) := {A | toZ A ∈ U}
    refine ⟨κ, hκ_unc, U', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ∅ ∉ U'
      intro hmem
      have hemp : ∀ z : ZFSet.{u}, z ∉ toZ ∅ := by
        intro z hz
        rcases (mem_zfOfSet_iff _ z).mp hz with ⟨_, h⟩
        exact h
      exact hU_empty (toZ ∅) hemp hmem
    · -- Set.univ ∈ U'
      have huniv : toZ Set.univ = k := by
        ext z
        simp only [toZ, mem_zfOfSet_iff, Set.mem_ofPred_eq, Set.mem_univ]
        exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
      change toZ Set.univ ∈ U
      rwa [huniv]
    · -- Upward closed
      intro A hAU B hAB
      apply hU_up (toZ A) hAU (toZ B)
      refine ⟨fun z hz => zfOfSet_subset _ hz, fun z hz => ?_⟩
      rcases (mem_zfOfSet_iff _ z).mp hz with ⟨hzk, hzA⟩
      exact (mem_zfOfSet_iff _ z).mpr ⟨hzk, hAB hzA⟩
    · -- Ultrafilter
      intro A
      rcases hU_ultra (toZ A) (fun z hz => zfOfSet_subset _ hz) with h | ⟨C, hC_spec, hCU⟩
      · exact Or.inl h
      · right
        have hC_eq : C = toZ Aᶜ := by
          ext z
          rw [hC_spec z]
          simp only [toZ, mem_zfOfSet_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
          constructor
          · rintro ⟨hzk, hnot⟩
            exact ⟨hzk, fun h => hnot ⟨hzk, h⟩⟩
          · rintro ⟨hzk, hnot⟩
            exact ⟨hzk, fun ⟨_, h⟩ => hnot h⟩
        change toZ Aᶜ ∈ U
        rwa [← hC_eq]
    · -- Nonprincipal
      intro a ha
      have hsing : ∀ z : ZFSet.{u}, z ∈ toZ {a} ↔ z = (e a).1 := by
        intro z
        simp only [toZ, mem_zfOfSet_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hzk, h⟩
          have : (⟨z, hzk⟩ : k) = e a := by rw [← h, e.apply_symm_apply]
          exact congrArg Subtype.val this
        · rintro rfl
          exact ⟨(e a).2, by simp⟩
      exact hU_nonprin (e a).1 (e a).2 (toZ {a}) hsing ha
    · -- κ-complete
      intro S hSU hScard
      let S₀ : ZFSet.{u} := (ZFSet.powerset k).sep fun A => ∃ A' ∈ S, toZ A' = A
      have hS₀_sub : ∀ A, A ∈ S₀ → A ∈ U := by
        intro A hA
        rcases (ZFSet.mem_sep.mp hA).2 with ⟨A', hA'S, rfl⟩
        exact hSU hA'S
      have hS₀_card : S₀.card < κ := by
        have hle : S₀.card ≤ #S := by
          have hinj : Function.Injective (fun x : Shrink.{u} S₀ =>
              let A := (equivShrink S₀).symm x
              have hA : ∃ A' ∈ S, toZ A' = A.1 := (ZFSet.mem_sep.mp A.2).2
              (⟨Classical.choose hA, (Classical.choose_spec hA).1⟩ : S)) := by
            intro x₁ x₂ heq
            have h1 := (Classical.choose_spec (ZFSet.mem_sep.mp ((equivShrink S₀).symm x₁).2).2).2
            have h2 := (Classical.choose_spec (ZFSet.mem_sep.mp ((equivShrink S₀).symm x₂).2).2).2
            have hch : Classical.choose (ZFSet.mem_sep.mp ((equivShrink S₀).symm x₁).2).2 =
                Classical.choose (ZFSet.mem_sep.mp ((equivShrink S₀).symm x₂).2).2 :=
              congrArg Subtype.val heq
            have hval : ((equivShrink S₀).symm x₁).1 = ((equivShrink S₀).symm x₂).1 := by
              rw [← h1, hch, h2]
            exact (equivShrink S₀).symm.injective (Subtype.ext hval)
          exact Cardinal.mk_le_of_injective hinj
        exact lt_of_le_of_lt hle hScard
      obtain ⟨I, hI_spec, hIU⟩ := hU_comp S₀ ⟨hS₀_sub, hS₀_card⟩
      have hI_eq : I = toZ (⋂₀ S) := by
        ext z
        rw [hI_spec z]
        simp only [toZ, mem_zfOfSet_iff, Set.mem_ofPred_eq, Set.mem_sInter]
        constructor
        · rintro ⟨hzk, hall⟩
          refine ⟨hzk, fun A' hA'S => ?_⟩
          have hA'mem : toZ A' ∈ S₀ :=
            ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (zfOfSet_subset _), A', hA'S, rfl⟩
          have hz := hall (toZ A') hA'mem
          rcases (mem_zfOfSet_iff _ z).mp hz with ⟨_, h⟩
          exact h
        · rintro ⟨hzk, hall⟩
          refine ⟨hzk, fun A hAS₀ => ?_⟩
          rcases (ZFSet.mem_sep.mp hAS₀).2 with ⟨A', hA'S, rfl⟩
          exact (mem_zfOfSet_iff _ z).mpr ⟨hzk, hall A' hA'S⟩
      change toZ (⋂₀ S) ∈ U
      rwa [← hI_eq]
  · rintro ⟨κ, hκ_unc, U', hU'_empty, hU'_top, hU'_up, hU'_ultra, hU'_nonprin, hU'_comp⟩
    let k : ZFSet.{u} := κ.ord.toZFSet
    have hk_ord : k.IsOrdinal := ZFSet.isOrdinal_toZFSet _
    have hk_init : k.rank.IsInitial := by rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _
    have hk_card : k.card = κ := by simp [k, Ordinal.card_toZFSet]
    let e : κ.ord.ToType ≃ k :=
      { toFun := fun a =>
          ⟨(Ordinal.ToType.toOrd a).1.toZFSet,
           Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.ToType.toOrd a).2⟩
        invFun := fun x =>
          Ordinal.ToType.mk ⟨x.1.rank, by
            have hlt := (ZFSet.IsOrdinal.rank_lt_iff_mem (hk_ord.mem x.2) hk_ord).mpr x.2
            simpa [k, Ordinal.rank_toZFSet] using hlt⟩
        left_inv := fun a => by
          apply Ordinal.ToType.mk.symm.injective
          apply Subtype.ext
          simp [Ordinal.rank_toZFSet]
        right_inv := fun x => by
          apply Subtype.ext
          simpa using (hk_ord.mem x.2).toZFSet_rank_eq }
    let fromZ : ZFSet.{u} → Set κ.ord.ToType := fun A => {a : κ.ord.ToType | (e a).1 ∈ A}
    let U : ZFSet.{u} := (ZFSet.powerset k).sep fun A => fromZ A ∈ U'
    have hmemU : ∀ A : ZFSet.{u}, A ∈ U ↔ A ⊆ k ∧ fromZ A ∈ U' := by
      intro A; simp [U, ZFSet.mem_sep, ZFSet.mem_powerset]
    refine ⟨k, ⟨⟨hk_ord, hk_init, by rw [hk_card]; exact le_of_lt hκ_unc⟩,
      ⟨(ω : Ordinal.{u}).toZFSet, rfl, ?_⟩⟩, U, ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [Ordinal.toZFSet_mem_toZFSet_iff, ← Cardinal.ord_aleph0]
      exact Cardinal.ord_lt_ord.mpr hκ_unc
    · intro A hAU z hz
      exact ((hmemU A).mp hAU).1 hz
    · intro z hz hmem
      have hfz : fromZ z = ∅ := by
        ext a; simp [fromZ, hz (e a).1]
      exact hU'_empty (hfz ▸ ((hmemU z).mp hmem).2)
    · rw [hmemU]
      refine ⟨fun _ h => h, ?_⟩
      have : fromZ k = Set.univ := by ext a; simp [fromZ]
      rwa [this]
    · intro A hAU B ⟨hBk, hAB⟩
      rw [hmemU]
      exact ⟨hBk, hU'_up (fromZ A) ((hmemU A).mp hAU).2 (fromZ B) fun a ha => hAB (e a).1 ha⟩
    · intro A hAk
      rcases hU'_ultra (fromZ A) with h | hc
      · exact Or.inl ((hmemU A).mpr ⟨hAk, h⟩)
      · right
        let C : ZFSet.{u} := k.sep fun x => x ∉ A
        refine ⟨C, fun x => ZFSet.mem_sep, (hmemU C).mpr ⟨fun _ hx => (ZFSet.mem_sep.mp hx).1, ?_⟩⟩
        have hC_eq : fromZ C = (fromZ A)ᶜ := by
          ext a; simp [fromZ, C]
        rwa [hC_eq]
    · intro a hak s hs hsU
      have hfs : fromZ s = {e.symm ⟨a, hak⟩} := by
        ext b
        simp only [fromZ, Set.mem_ofPred_eq, hs, Set.mem_singleton_iff]
        constructor
        · intro h
          have : e b = ⟨a, hak⟩ := Subtype.ext h
          rw [← this, e.symm_apply_apply]
        · rintro rfl; simp
      exact hU'_nonprin (e.symm ⟨a, hak⟩) (hfs ▸ ((hmemU s).mp hsU).2)
    · intro S ⟨hSU, hScard⟩
      let S' : Set (Set κ.ord.ToType) := fromZ '' (S : Set ZFSet.{u})
      have hS'_sub : S' ⊆ U' := by
        rintro _ ⟨A, hAS, rfl⟩
        exact ((hmemU A).mp (hSU A hAS)).2
      have hS'_card : #S' < κ := by
        have hle : #S' ≤ S.card := by
          let g : Shrink.{u} S → S' := fun x =>
            let A := (equivShrink S).symm x
            ⟨fromZ A.1, A.1, A.2, rfl⟩
          have hsurj : Function.Surjective g := by
            rintro ⟨_, A, hAS, rfl⟩
            exact ⟨equivShrink S ⟨A, hAS⟩, by simp [g]⟩
          exact Cardinal.mk_le_of_surjective hsurj
        exact lt_of_le_of_lt hle (hk_card ▸ hScard)
      let I : ZFSet.{u} := k.sep fun x => ∀ A ∈ S, x ∈ A
      refine ⟨I, fun x => ZFSet.mem_sep, (hmemU I).mpr ⟨fun _ hx => (ZFSet.mem_sep.mp hx).1, ?_⟩⟩
      have hI_eq : fromZ I = ⋂₀ S' := by
        ext a
        simp only [fromZ, I, S', Set.mem_ofPred_eq, ZFSet.mem_sep, (e a).2, true_and,
          Set.mem_sInter, Set.mem_image, forall_exists_index, and_imp]
        constructor
        · intro h _ A hAS rfl; exact h A hAS
        · intro h A hAS; exact h (fromZ A) A hAS rfl
      rw [hI_eq]
      exact hU'_comp S' hS'_sub hS'_card

end L_ZFC
end Erdos474
