/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos598.Constructible.Condensation
public import Erdos598.Faithfulness
public import Erdos598.Model.Erdos598M

/-!
# Direction 1: Positive Relative Consistency (`LModel M ⊨ ZFC + CH + E598`)

Proves `LModel_models_CH` via Gödel's Condensation Lemma (`condensation_L`), Levy reflection
(`levy_reflection_L`), and Mostowski collapse (`collapseMapM_spec`), then proves
`LModel_models_E598` directly inside `LModel M` via Skolem-hull tail-splitting colorings
and our Unified Surjection-Collapse argument, yielding:
- `LModel_models_E598 : LModel M ⊨ E598_sentence`,
- `erdos598_consistent_pos : Consistent ZFC → Consistent (insert E598_sentence ZFC)`,
- `erdos598_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E598_sentence)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos598
namespace Constructible

open L_ZFC Model

/-! ### 1. Basic Absoluteness Lemmas Between `LModel M` and `M` -/

section LModelAbs

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

local instance : LModel M ⊨ ZFC := LModel_models_ZFC

/-- For any set `A : LModel M` and any bounded formula `φ`, `realizeInM A φ xs` in `LModel M`
is equivalent to `realizeInM A.1 φ (fun i => (xs i).1)` in `M`! -/
lemma realizeInM_LModel_iff (A : LModel M) :
    ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → LModel M),
      realizeInM A φ xs ↔ realizeInM A.1 φ (fun i => (xs i).1)
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
      simp only [realizeInM, realizeInP]
      cases t₁ with
      | func f _ => exact f.elim
      | var v₁ => cases v₁ with
        | inl e => exact e.elim
        | inr i₁ => cases t₂ with
          | func f _ => exact f.elim
          | var v₂ => cases v₂ with
            | inl e => exact e.elim
            | inr i₂ => exact Subtype.ext_iff
  | _, .rel (l := 0) r _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _ => PEmpty.elim r
  | _, .rel (l := 2) _ ts, xs => by
      simp only [realizeInM, realizeInP]
      cases h0 : ts 0 with
      | func f _ => exact f.elim
      | var v₀ => cases v₀ with
        | inl e => exact e.elim
        | inr i₀ => cases h1 : ts 1 with
          | func f _ => exact f.elim
          | var v₁ => cases v₁ with
            | inl e => exact e.elim
            | inr i₁ => simp only [termVarIdx, LModel_mem_iff]
  | _, .rel (l := _ + 3) r _, _ => PEmpty.elim r
  | _, .imp φ ψ, xs =>
      imp_congr (realizeInM_LModel_iff A φ xs) (realizeInM_LModel_iff A ψ xs)
  | _, .all φ, xs => by
      simp only [realizeInM, realizeInP, LModel_mem_iff]
      constructor
      · intro h a ha
        have haL : InL a := InL_trans A.2 ha
        have h1 := (realizeInM_LModel_iff A φ (Fin.snoc (α := fun _ => LModel M) xs ⟨a, haL⟩)).mp (h ⟨a, haL⟩ ha)
        have hv : (fun i : Fin (_ + 1) => (Fin.snoc (α := fun _ => LModel M) xs ⟨a, haL⟩ i).1) =
            Fin.snoc (α := fun _ => M) (fun i => (xs i).1) a := by
          funext i; cases i using Fin.lastCases <;> simp
        rwa [hv] at h1
      · intro h a ha
        have h1 := h a.1 ha
        refine (realizeInM_LModel_iff A φ (Fin.snoc (α := fun _ => LModel M) xs a)).mpr ?_
        have hv : (fun i : Fin (_ + 1) => (Fin.snoc (α := fun _ => LModel M) xs a i).1) =
            Fin.snoc (α := fun _ => M) (fun i => (xs i).1) a.1 := by
          funext i; cases i using Fin.lastCases <;> simp
        rwa [hv]

lemma LModel_emptyM_val : (emptyM (LModel M)).1 = emptyM M :=
  extM fun x => by
    simp only [notMem_emptyM, iff_false]
    intro hx
    exact notMem_emptyM (M := LModel M) ⟨x, InL_trans (emptyM (LModel M)).2 hx⟩ hx

lemma LModel_opairM_val (a b : LModel M) : (opairM a b).1 = opairM a.1 b.1 := by
  have hsing : ∀ x : LModel M, (singM x).1 = singM x.1 := fun x => extM fun z => by
    rw [mem_singM]; constructor
    · intro hz
      have h := (mem_singM (M := LModel M)).mp (show (⟨z, InL_trans (singM x).2 hz⟩ : LModel M) ∈ₘ singM x from hz)
      exact congrArg Subtype.val h
    · rintro rfl; exact (mem_singM (M := LModel M)).mpr rfl
  have hpair : ∀ x y : LModel M, (pairM x y).1 = pairM x.1 y.1 := fun x y => extM fun z => by
    rw [mem_pairM]; constructor
    · intro hz
      have h := (mem_pairM (M := LModel M)).mp (show (⟨z, InL_trans (pairM x y).2 hz⟩ : LModel M) ∈ₘ pairM x y from hz)
      exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (mem_pairM (M := LModel M)).mpr (Or.inl rfl)
      · exact (mem_pairM (M := LModel M)).mpr (Or.inr rfl)
  rw [opairM, hpair, hsing, hpair]; rfl

lemma LModel_succOrdM_val (α : LModel M) : (succOrdM α).1 = succOrdM α.1 :=
  extM fun x => by
    rw [mem_succOrdM]; constructor
    · intro hx
      have h := (mem_succOrdM (M := LModel M)).mp (show (⟨x, InL_trans (succOrdM α).2 hx⟩ : LModel M) ∈ₘ succOrdM α from hx)
      exact h.imp (congrArg Subtype.val) id
    · rintro (rfl | hx)
      · exact (mem_succOrdM (M := LModel M)).mpr (Or.inl rfl)
      · exact (mem_succOrdM (M := LModel M)).mpr (Or.inr (show (⟨x, InL_trans α.2 hx⟩ : LModel M) ∈ₘ α from hx))

lemma LModel_isTransitiveM_iff (T : LModel M) : IsTransitiveM T ↔ IsTransitiveM T.1 := by
  constructor
  · intro h x hx y hy
    exact h ⟨x, InL_trans T.2 hx⟩ hx ⟨y, InL_trans (InL_trans T.2 hx) hy⟩ hy
  · intro h x hx y hy; exact h x.1 hx y.1 hy

lemma LModel_isOrdinalM_iff (α : LModel M) : IsOrdinalM α ↔ IsOrdinalM α.1 := by
  constructor
  · rintro ⟨htr, hirr, htrans, htri⟩
    refine ⟨(LModel_isTransitiveM_iff α).mp htr,
      fun a ha => hirr ⟨a, InL_trans α.2 ha⟩ ha,
      fun a ha b hb c hc hab hbc =>
        htrans ⟨a, InL_trans α.2 ha⟩ ha ⟨b, InL_trans α.2 hb⟩ hb ⟨c, InL_trans α.2 hc⟩ hc hab hbc,
      fun a ha b hb => by
        rcases htri ⟨a, InL_trans α.2 ha⟩ ha ⟨b, InL_trans α.2 hb⟩ hb with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (congrArg Subtype.val h2))
        · exact Or.inr (Or.inr h3)⟩
  · rintro ⟨htr, hirr, htrans, htri⟩
    refine ⟨(LModel_isTransitiveM_iff α).mpr htr,
      fun a ha => hirr a.1 ha,
      fun a ha b hb c hc hab hbc => htrans a.1 ha b.1 hb c.1 hc hab hbc,
      fun a ha b hb => by
        rcases htri a.1 ha b.1 hb with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Subtype.ext h2))
        · exact Or.inr (Or.inr h3)⟩

lemma LModel_appM_val {f X Y a : LModel M} (hf : IsFuncM f X Y) (ha : a ∈ₘ X) :
    (f ⬝ₘ a).1 = (f.1 ⬝ₘ a.1) := by
  have hfM : IsFuncM f.1 X.1 Y.1 := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · have hpL : InL p := InL_trans f.2 hp
      rcases mem_prodM.mp (hf.1 ⟨p, hpL⟩ hp) with ⟨u, hu, v, hv, hpeq⟩
      have hpeq' : p = opairM u.1 v.1 := (congrArg Subtype.val hpeq).trans (LModel_opairM_val u v)
      rw [hpeq']; exact opairM_mem_prodM.mpr ⟨hu, hv⟩
    · obtain ⟨y, hyY, hxy, huniq⟩ := hf.2 ⟨x, InL_trans X.2 hx⟩ hx
      refine ⟨y.1, hyY, LModel_opairM_val ⟨x, InL_trans X.2 hx⟩ y ▸ hxy, fun y' hy' => ?_⟩
      have hpL : InL (opairM x y') := InL_trans f.2 hy'
      have hy'L : InL y' := InL_trans (InL_trans hpL (mem_pairM.mpr (Or.inr rfl))) (mem_pairM.mpr (Or.inr rfl))
      have h' : opairM (⟨x, InL_trans X.2 hx⟩ : LModel M) ⟨y', hy'L⟩ ∈ₘ f := by
        show (opairM (⟨x, InL_trans X.2 hx⟩ : LModel M) ⟨y', hy'L⟩).1 ∈ₘ f.1
        rw [LModel_opairM_val]; exact hy'
      exact congrArg Subtype.val (huniq ⟨y', hy'L⟩ h')
  have hmem : opairM a.1 (f ⬝ₘ a).1 ∈ₘ f.1 := by
    rw [← LModel_opairM_val]; exact opairM_appM_mem hf ha
  exact (appM_eq_of_mem hfM hmem).symm

lemma LModel_isWellOrderM {U R : LModel M} (h : IsWellOrderM U.1 R.1) : IsWellOrderM U R := by
  refine ⟨fun p hp => ?_, fun x hx hxx => ?_, fun x y z hx hy hz hxy hyz => ?_,
    fun x y hx hy => ?_, fun S hS ⟨a₀, ha₀⟩ => ?_⟩
  · rcases mem_prodM.mp (h.1 p.1 hp) with ⟨a, ha, b, hb, hpeq⟩
    have haL : InL a := InL_trans U.2 ha
    have hbL : InL b := InL_trans U.2 hb
    refine mem_prodM.mpr ⟨⟨a, haL⟩, ha, ⟨b, hbL⟩, hb, Subtype.ext ?_⟩
    rw [LModel_opairM_val]; exact hpeq
  · rw [LModel_mem_iff, LModel_opairM_val] at hxx; exact h.2.1 x.1 hx hxx
  · rw [LModel_mem_iff, LModel_opairM_val] at hxy hyz ⊢
    exact h.2.2.1 x.1 y.1 z.1 hx hy hz hxy hyz
  · rcases h.2.2.2.1 x.1 y.1 hx hy with h1 | h2 | h3
    · exact Or.inl (by show (opairM x y).1 ∈ₘ R.1; rw [LModel_opairM_val]; exact h1)
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr (by show (opairM y x).1 ∈ₘ R.1; rw [LModel_opairM_val]; exact h3))
  · have hSsub : S.1 ⊆ₘ U.1 := fun x hx => hS ⟨x, InL_trans S.2 hx⟩ hx
    obtain ⟨m, hmS, hmin⟩ := h.2.2.2.2 S.1 hSsub ⟨a₀.1, ha₀⟩
    refine ⟨⟨m, InL_trans S.2 hmS⟩, hmS, fun y hy => ?_⟩
    rcases hmin y.1 hy with heq | hlt
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr (by show (opairM (⟨m, InL_trans S.2 hmS⟩ : LModel M) y).1 ∈ₘ R.1; rw [LModel_opairM_val]; exact hlt)

end LModelAbs

/-! ### 2. Uniqueness of Mostowski Collapse & Order-Embedding Lemmas -/

section CollapseAndOrder

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-- Predicate `IsCollapseM X T π`: `T` is transitive and `π : X ≃ₘ T` is an `∈ₘ`-isomorphism. -/
def IsCollapseM (X T π : M) : Prop :=
  IsTransitiveM T ∧ IsBijM π X T ∧
    (∀ a : M, a ∈ₘ X → ∀ b : M, b ∈ₘ X → (a ∈ₘ b ↔ (π ⬝ₘ a) ∈ₘ (π ⬝ₘ b)))

lemma isCollapseM_mem_app {X T π a y : M} (h : IsCollapseM X T π) (ha : a ∈ₘ X) :
    y ∈ₘ (π ⬝ₘ a) ↔ ∃ b : M, b ∈ₘ X ∧ b ∈ₘ a ∧ (π ⬝ₘ b) = y := by
  constructor
  · intro hy
    have hyT : y ∈ₘ T := h.1 (π ⬝ₘ a) (appM_mem h.2.1.1.1 ha) y hy
    obtain ⟨b, hbX, hby⟩ := h.2.1.2 y hyT
    exact ⟨b, hbX, (h.2.2 b hbX a ha).mpr (hby ▸ hy), hby⟩
  · rintro ⟨b, hbX, hba, rfl⟩
    exact (h.2.2 b hbX a ha).mp hba

/-- **Uniqueness of Mostowski Collapse** via Regularity (`axReg`): if `π₁ : X ≃ₘ T₁` and
`π₂ : X ≃ₘ T₂` are both collapses of `X`, then `π₁ = π₂` and `T₁ = T₂`! -/
lemma mostowski_collapse_unique {X T₁ π₁ T₂ π₂ : M}
    (h1 : IsCollapseM X T₁ π₁) (h2 : IsCollapseM X T₂ π₂) :
    π₁ = π₂ ∧ T₁ = T₂ := by
  have hag : ∀ a : M, a ∈ₘ X → (π₁ ⬝ₘ a) = (π₂ ⬝ₘ a) := by
    let hD_def : Def1 M (fun a => (π₁ ⬝ₘ a) ≠ (π₂ ⬝ₘ a)) :=
      (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM π₁) (DefFn2.fix_left defFn2_appM π₂)).not
    set D := sepM X hD_def
    have hD_empty : D = emptyM M := by
      by_contra hne
      have hreg := Theory.realize_sentence_of_mem ZFC (by simp [ZFC] : axReg ∈ ZFC) (M := M)
      rw [axReg, Sentence.Realize, Formula.Realize] at hreg
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
        realize_bexF, realize_memF, BoundedFormula.realize_not,
        z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hreg
      have hex : ∃ a : M, a ∈ₘ D := by
        by_contra hnone; push Not at hnone
        exact hne (eq_emptyM_iff.mpr hnone)
      obtain ⟨a, haD, hdisj⟩ := hreg D hex
      have haX : a ∈ₘ X := ((mem_sepM hD_def).mp haD).1
      have hne_a : (π₁ ⬝ₘ a) ≠ (π₂ ⬝ₘ a) := ((mem_sepM hD_def).mp haD).2
      apply hne_a
      refine extM fun y => ?_
      rw [isCollapseM_mem_app h1 haX, isCollapseM_mem_app h2 haX]
      constructor
      · rintro ⟨b, hbX, hba, rfl⟩
        have hnbD : ¬ (b ∈ₘ D) := fun hbD => hdisj b hba hbD
        have hb_eq : (π₁ ⬝ₘ b) = (π₂ ⬝ₘ b) := by
          by_contra hne_b; exact hnbD ((mem_sepM hD_def).mpr ⟨hbX, hne_b⟩)
        exact ⟨b, hbX, hba, hb_eq.symm⟩
      · rintro ⟨b, hbX, hba, rfl⟩
        have hnbD : ¬ (b ∈ₘ D) := fun hbD => hdisj b hba hbD
        have hb_eq : (π₁ ⬝ₘ b) = (π₂ ⬝ₘ b) := by
          by_contra hne_b; exact hnbD ((mem_sepM hD_def).mpr ⟨hbX, hne_b⟩)
        exact ⟨b, hbX, hba, hb_eq⟩
    intro a haX
    by_contra hne_a
    exact notMem_emptyM a (hD_empty ▸ (mem_sepM hD_def).mpr ⟨haX, hne_a⟩)
  have hπeq : π₁ = π₂ := isFuncM_ext h1.2.1.1.1 h2.2.1.1.1 hag
  have hTeq : T₁ = T₂ := extM fun y => by
    constructor
    · intro hy
      obtain ⟨a, haX, hya⟩ := h1.2.1.2 y hy
      rw [← hya, hag a haX]; exact appM_mem h2.2.1.1.1 haX
    · intro hy
      obtain ⟨a, haX, hya⟩ := h2.2.1.2 y hy
      rw [← hya, ← hag a haX]; exact appM_mem h1.2.1.1.1 haX
  exact ⟨hπeq, hTeq⟩

/-- Canonical Mostowski collapse map `collapseMapM X` (returns `emptyM M` if `X` is not extensional). -/
noncomputable def collapseMapM (X : M) : M :=
  open Classical in
  if h : IsExtensionalM X then (mostowski_collapse h).choose_spec.choose
  else emptyM M

lemma collapseMapM_spec {X : M} (hX : IsExtensionalM X) :
    ∃ T : M, IsCollapseM X T (collapseMapM X) := by
  dsimp only [collapseMapM]; rw [dite_eq_left_of_eq_true (eq_true hX)]
  generalize_proofs h1 h2
  have hs := Classical.choose_spec h2
  exact ⟨Classical.choose h1, hs.1, hs.2.1, hs.2.2.1⟩


end CollapseAndOrder

/-! ### 3. Continuum Hypothesis in `LModel M` via Condensation -/

section CHInL

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

local instance : LModel M ⊨ ZFC := LModel_models_ZFC

private lemma realizeInP_inf {N : Type*} [L_ZFC.Structure N] {P : N → Prop} {n : ℕ}
    (φ ψ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → N) :
    realizeInP P (φ ⊓ ψ) xs ↔ realizeInP P φ xs ∧ realizeInP P ψ xs := by
  change ((realizeInP P φ xs → (realizeInP P ψ xs → False)) → False) ↔ _
  tauto

private lemma realize_LModel_eq_realizeInP {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n)
    (xs : Fin n → LModel M) :
    φ.Realize Empty.elim xs ↔ realizeInP InL φ (fun i => (xs i).1) :=
  realize_subStructure InL φ xs

private lemma realize_sentence_empty {N : Type*} [L_ZFC.Structure N] (σ : L_ZFC.Sentence)
    (h : N ⊨ σ) : BoundedFormula.Realize (M := N) σ Empty.elim Fin.elim0 := by
  rw [Sentence.Realize, Formula.Realize] at h
  have hdef : (default : Empty → N) = Empty.elim := funext fun e => e.elim
  have h0 : (default : Fin 0 → N) = Fin.elim0 := funext fun k => k.elim0
  rw [hdef, h0] at h; exact h

private lemma hasSkolemOpsFor_mono {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {U R : N} {d₀ : N} {hWO : IsWellOrderM U R} {S₁ S₂ : N} (hsub : S₁ ⊆ₘ S₂) :
    ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
      HasSkolemOpsFor d₀ hWO S₁ φ → HasSkolemOpsFor d₀ hWO S₂ φ
  | _, .falsum, h => h
  | _, .equal _ _, h => h
  | _, .rel _ _, h => h
  | _, .imp φ ψ, h => ⟨hasSkolemOpsFor_mono hsub φ h.1, hasSkolemOpsFor_mono hsub ψ h.2⟩
  | _, .all φ, h => ⟨hsub _ h.1, hasSkolemOpsFor_mono hsub φ h.2⟩

private lemma exists_skOps_for_formula {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {U R : N} (d₀ : N) (hWO : IsWellOrderM U R) (hd₀ : d₀ ∈ₘ U)
    {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) :
    ∃ S : N, IsAlgOpsM U S ∧ CardLeM S (omegaM N) ∧ HasSkolemOpsFor d₀ hWO S φ := by
  refine ⟨listToSetM (skolemOpsList d₀ hWO φ),
    fun f hf => isAlgOpsM_skolemOpsList d₀ hWO hd₀ φ f (mem_listToSetM.mp hf), ?_,
    hasSkolemOpsFor_of_sub d₀ hWO φ fun f hf => mem_listToSetM.mpr hf⟩
  obtain ⟨k, hk, hbij⟩ := isFiniteM_listToSetM (skolemOpsList d₀ hWO φ)
  exact cardLeM_trans (cardLeM_of_cardEqM hbij) (cardLeM_of_subM (omegaM_isOrdinal.1 k hk))

/-- For any subset `a ⊆ ω` in `LModel M`, Condensation yields a countable ordinal `γ ∈ ω₁`
such that `a ∈ L_M γ` and `|L_M γ| ≤ ω` inside `LModel M`. -/
private lemma subset_omega_mem_countable_L (a : LModel M) (ha : a ⊆ₘ omegaM (LModel M)) :
    ∃ γ : LModel M, γ ∈ₘ succCardM (omegaM (LModel M)) ∧
      a ∈ₘ L_M (M := LModel M) γ ∧ CardLeM (L_M (M := LModel M) γ) (omegaM (LModel M)) := by
  let ωN : LModel M := omegaM (LModel M)
  let ω₁N : LModel M := succCardM ωN
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  -- 1. Reflect `{axExt, σ_L_ex, σ_VeqL, σ_succ}` into a level `U = L_M θ` containing `ωN` and `a`!
  let flist : List (Σ n : ℕ, L_ZFC.BoundedFormula Empty (n + 1)) :=
    allSubformulas axExt ++ allSubformulas σ_L_ex ++ allSubformulas σ_VeqL ++ allSubformulas σ_succ
  have hord_max : ∀ x y : M, IsOrdinalM x → IsOrdinalM y →
      ∃ c : M, IsOrdinalM c ∧ x ⊆ₘ c ∧ y ⊆ₘ c := fun x y hx hy => by
    rcases ord_trichotomy hx hy with hlt | rfl | hgt
    · exact ⟨y, hy, hy.1 x hlt, subM_refl y⟩
    · exact ⟨x, hx, subM_refl x, subM_refl x⟩
    · exact ⟨x, hx, subM_refl x, hx.1 y hgt⟩
  obtain ⟨α₀, hα₀, ha_le, hω_le⟩ := hord_max (birthL a.1) (birthL ωN.1)
    (birthL_spec a.2).1 (birthL_spec ωN.2).1
  obtain ⟨θ, hθ_lim, hα₀_lt, hrefl⟩ := levy_reflection_L flist hα₀
  have hθ_ord : IsOrdinalM θ := hθ_lim.1
  have ha_in_Lθ : a.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec a.2).1 hθ_ord (subM_trans ha_le (hθ_ord.1 α₀ hα₀_lt)) _ (birthL_spec a.2).2
  have hω_in_Lθ : ωN.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec ωN.2).1 hθ_ord (subM_trans hω_le (hθ_ord.1 α₀ hα₀_lt)) _ (birthL_spec ωN.2).2
  let U : LModel M := ⟨L_M θ, ⟨succOrdM θ, isOrdinalM_succ hθ_ord, L_M_mem_succ hθ_ord⟩⟩
  let RU : LModel M := ⟨woL_M θ, InL_woL_M hθ_ord⟩
  have hWO_U : IsWellOrderM U RU := LModel_isWellOrderM (woL_M_isWellOrder hθ_ord)
  have hU_tr : IsTransitiveM U := (LModel_isTransitiveM_iff U).mpr (L_M_isTransitive hθ_ord)
  have hωU : ωN ⊆ₘ U := hU_tr ωN hω_in_Lθ
  have haU : a ∈ₘ U := ha_in_Lθ
  have hU_abs : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
      (∀ p ∈ allSubformulas φ, p ∈ flist) →
      ∀ xs : Fin n → LModel M, (∀ i, xs i ∈ₘ U) →
      (realizeInM U φ xs ↔ φ.Realize Empty.elim xs) := fun φ hsub xs hxs => by
    rw [realizeInM_LModel_iff U φ xs, hrefl φ hsub (fun i => (xs i).1) hxs,
        ← realize_LModel_eq_realizeInP φ xs]
  have hU_axExt : realizeInM U axExt Fin.elim0 :=
    (hU_abs axExt (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty axExt (LModel_models_axExt (M := M)))
  have hU_ex : realizeInM U σ_L_ex Fin.elim0 :=
    (hU_abs σ_L_ex (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_L_ex (LModel_models_σ_L_ex (M := M)))
  have hU_veq : realizeInM U σ_VeqL Fin.elim0 :=
    (hU_abs σ_VeqL (fun p hp => List.mem_append_left _ (List.mem_append_right _ hp))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_VeqL (LModel_models_σ_VeqL (M := M)))
  have hU_succ : realizeInM U σ_succ Fin.elim0 :=
    (hU_abs σ_succ (fun p hp => List.mem_append_right _ hp)
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_succ (LModel_models_σ_succ (M := M)))
  -- 2. Build countable Skolem operations `Ops` on `U` containing `ωN` and Skolem witnesses!
  have hd₀_in : emptyM (LModel M) ∈ₘ U := hωU _ mem_omegaM_zero
  obtain ⟨S1, hS1a, hS1c, hS1s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in axExt
  obtain ⟨S2, hS2a, hS2c, hS2s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_L_ex
  obtain ⟨S3, hS3a, hS3c, hS3s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_VeqL
  obtain ⟨S4, hS4a, hS4c, hS4s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_succ
  let skOps : LModel M := ((S1 ∪ₘ S2) ∪ₘ S3) ∪ₘ S4
  have halg_union : ∀ A B : LModel M, IsAlgOpsM U A → IsAlgOpsM U B → IsAlgOpsM U (A ∪ₘ B) :=
    fun A B hA hB f hf => (mem_unionM.mp hf).elim (hA f) (hB f)
  have hsk_alg : IsAlgOpsM U skOps := halg_union _ _ (halg_union _ _ (halg_union _ _ hS1a hS2a) hS3a) hS4a
  have hsk_cnt : CardLeM skOps ωN :=
    cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf hS1c hS2c) hS3c) hS4c
  -- Take `H := hullM U skOps (insertM a ωN)`!
  let gen : LModel M := insertM a ωN
  have hgen_sub_U : gen ⊆ₘ U := fun z hz => by
    rcases mem_insertM.mp hz with rfl | hzω
    · exact haU
    · exact hωU z hzω
  have hgen_cnt : CardLeM gen ωN := by
    have hsing : CardLeM (singM a) ωN := by
      let f := singM (opairM a (emptyM (LModel M)))
      have hf : IsFuncM f (singM a) ωN :=
        ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, mem_omegaM_zero⟩,
         fun x hx => ⟨emptyM (LModel M), mem_omegaM_zero, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
           fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
      exact ⟨f, hf, fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
    have heq : gen = singM a ∪ₘ ωN := extM fun z => by simp [gen, mem_insertM, mem_unionM, mem_singM]
    rw [heq]; exact cardLeM_union hω_inf hsing (cardLeM_refl ωN)
  let H : LModel M := hullM U skOps gen
  have hgen_sub_H : gen ⊆ₘ H := fun z hz =>
    (mem_hullM_iff_forall_closed hsk_alg).mpr fun C _ hgenC _ => hgenC z (mem_interM.mpr ⟨hz, hgen_sub_U z hz⟩)
  have ha_in_H : a ∈ₘ H := hgen_sub_H a (mem_insertM.mpr (Or.inl rfl))
  have hω_sub_H : ωN ⊆ₘ H := fun n hn => hgen_sub_H n (mem_insertM.mpr (Or.inr hn))
  have hH_cnt : CardLeM H ωN := cardLeM_hullM hω_inf hsk_alg hsk_cnt hgen_cnt
  -- Tarski–Vaught reflection from `U` to `H` for `{axExt, σ_L_ex, σ_VeqL, σ_succ}`!
  have hH_axExt : realizeInM H axExt Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg axExt
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hf)))))) axExt hS1s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_axExt
  have hH_ex : realizeInM H σ_L_ex Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg σ_L_ex
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf)))))) σ_L_ex hS2s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_ex
  have hH_veq : realizeInM H σ_VeqL Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg σ_VeqL
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf)))) σ_VeqL hS3s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_veq
  have hH_succ : realizeInM H σ_succ Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg σ_succ
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inr hf)) σ_succ hS4s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_succ
  -- 3. `H` is extensional, so collapse `H` to transitive `T` via `collapseMapM H` inside `LModel M`!
  have hH_ext : IsExtensionalM H := fun x hx y hy hxy => by
    have hax := hH_axExt
    rw [axExt, realizeInM, realizeInP] at hax
    have h1 := hax x hx
    rw [realizeInP] at h1
    have h2 := h1 y hy
    rw [realizeInP, realizeInP_inf] at h2
    have hsub1 : realizeInP (fun z => z ∈ₘ H) (subF z1 z0) (Fin.snoc (Fin.snoc Fin.elim0 x) y) := by
      simp only [subF, ballF, realizeInP, z0, z1]
      intro z hz hzx; exact (hxy z hz).mp hzx
    have hsub2 : realizeInP (fun z => z ∈ₘ H) (subF z0 z1) (Fin.snoc (Fin.snoc Fin.elim0 x) y) := by
      simp only [subF, ballF, realizeInP, z0, z1]
      intro z hz hzy; exact (hxy z hz).mpr hzy
    have heq := h2 ⟨hsub1, hsub2⟩
    simpa only [eqF, Term.bdEqual, realizeInP, z0, z1, termVarIdx, Fin.snoc_last, Fin.snoc_castSucc] using heq
  obtain ⟨T, hcol⟩ := collapseMapM_spec hH_ext
  set π := collapseMapM H
  -- 4. By `condensation_L` applied INSIDE `LModel M`, `T = L_M γ`!
  have h0vec : (fun k : Fin 0 => π ⬝ₘ (Fin.elim0 k : LModel M)) = Fin.elim0 := funext fun k => k.elim0
  have hT_ex : realizeInM T σ_L_ex Fin.elim0 := by
    rw [← h0vec]
    exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_L_ex Fin.elim0 (fun k => k.elim0)).mp hH_ex
  have hT_veq : realizeInM T σ_VeqL Fin.elim0 := by
    rw [← h0vec]
    exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_VeqL Fin.elim0 (fun k => k.elim0)).mp hH_veq
  have hT_succ : realizeInM T σ_succ Fin.elim0 := by
    rw [← h0vec]
    exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_succ Fin.elim0 (fun k => k.elim0)).mp hH_succ
  obtain ⟨hγ_ord, _, hTeq, _⟩ := condensation_L (M := LModel M) hcol.1 hT_ex hT_veq hT_succ
  set γ : LModel M := sepM T def1_isOrdinalM
  have hT_cnt : CardLeM T ωN := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm ⟨π, hcol.2.1⟩)) hH_cnt
  have hγ_sub_T : γ ⊆ₘ T := fun z hz => ((mem_sepM def1_isOrdinalM).mp hz).1
  have hγ_cnt : CardLeM γ ωN := cardLeM_trans (cardLeM_of_subM hγ_sub_T) hT_cnt
  have hγ_lt_ω₁ : γ ∈ₘ ω₁N := by
    rcases ord_trichotomy hγ_ord hω₁_spec.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso; exact not_cardLeM_of_ord_lt hω₁_spec.1 hω₁_spec.2.2.1 (heq ▸ hγ_cnt)
    · exfalso
      exact not_cardLeM_of_ord_lt hω₁_spec.1 hω₁_spec.2.2.1
        (cardLeM_trans (cardLeM_of_subM (hγ_ord.1 ω₁N hgt)) hγ_cnt)
  -- 5. `π` fixes every `n ∈ₘ ωN` (by ordinal induction), hence fixes `a ⊆ ωN`!
  have hπ_fix_ω : ∀ n : LModel M, n ∈ₘ ωN → (π ⬝ₘ n) = n := by
    have hP : Def1 (LModel M) (fun n => n ∈ₘ ωN → (π ⬝ₘ n) = n) :=
      (Def1.mem_const ωN).imp ((DefFn2.fix_left defFn2_appM π).and Def2.eq |> fun _ => by
        exact (Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM π).and Def2.eq)).iff_of_equiv fun n =>
          ⟨fun ⟨y, hy1, hy2⟩ => by dsimp only at hy1; rw [hy1, ← hy2], fun h => ⟨n, h, rfl⟩⟩)
    refine fun n hn => ord_ind hP (fun α hα ih hαω => ?_) n (isOrdinalM_mem omegaM_isOrdinal hn) hn
    apply extM; intro y
    rw [isCollapseM_mem_app hcol (hω_sub_H α hαω)]
    constructor
    · rintro ⟨m, _, hmα, rfl⟩
      have hmω : m ∈ₘ ωN := omegaM_isOrdinal.1 α hαω m hmα
      rwa [ih m hmα hmω]
    · intro hyα
      have hyω : y ∈ₘ ωN := omegaM_isOrdinal.1 α hαω y hyα
      exact ⟨y, hω_sub_H y hyω, hyα, ih y hyα hyω⟩
  have hπ_fix_a : (π ⬝ₘ a) = a := by
    apply extM; intro y
    rw [isCollapseM_mem_app hcol ha_in_H]
    constructor
    · rintro ⟨m, _, hma, rfl⟩
      rwa [hπ_fix_ω m (ha m hma)]
    · intro hya
      have hyω : y ∈ₘ ωN := ha y hya
      exact ⟨y, hω_sub_H y hyω, hya, hπ_fix_ω y hyω⟩
  have ha_in_T : a ∈ₘ T := hπ_fix_a ▸ appM_mem hcol.2.1.1.1 ha_in_H
  refine ⟨γ, hγ_lt_ω₁, hTeq ▸ ha_in_T, hTeq ▸ hT_cnt⟩

/-- **Continuum Hypothesis in `LModel M`**: `|𝒫(ω)| = ω₁` inside `LModel M`. -/
theorem LModel_models_CH :
    CardEqM (powersetM (omegaM (LModel M))) (succCardM (omegaM (LModel M))) := by
  let ωN : LModel M := omegaM (LModel M)
  let ω₁N : LModel M := succCardM ωN
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁N := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ωN hω₁_spec.2.2.1⟩
  -- Lower bound `ω₁ ≤ |𝒫(ω)|` via Cantor's theorem (`|ω| < |𝒫(ω)|`)!
  have hlower : CardLeM ω₁N (powersetM ωN) := by
    have hω_lt_P : ωN ∈ₘ cardM (powersetM ωN) := by
      have hlt : CardLtM ωN (powersetM ωN) := by
        refine ⟨?_, fun hEq => ?_⟩
        · let s := mkFuncM ωN defFn1_singM
          have hs_fn : IsFuncM s ωN (powersetM ωN) :=
            isFuncM_mkFuncM defFn1_singM fun n hn => mem_powersetM.mpr fun z hz =>
              (mem_singM.mp hz) ▸ hn
          refine ⟨s, hs_fn, fun x hx y hy heq => ?_⟩
          rw [appM_mkFuncM defFn1_singM (fun n hn => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hn) hx,
              appM_mkFuncM defFn1_singM (fun n hn => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hn) hy] at heq
          exact mem_singM.mp (heq ▸ mem_singM.mpr rfl)
        · obtain ⟨f, hf_bij⟩ := hEq
          have hdiag_def : Def1 (LModel M) (fun x => ¬ (x ∈ₘ (f ⬝ₘ x))) :=
            (Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM f).and Def2.mem)).not.iff_of_equiv fun x => by
              constructor
              · intro h hx; exact h ⟨f ⬝ₘ x, rfl, hx⟩
              · rintro h ⟨y, hy, hxy⟩; dsimp only at hy; exact h (hy ▸ hxy)
          let D := sepM ωN hdiag_def
          have hDP : D ∈ₘ powersetM ωN := mem_powersetM.mpr fun z hz => ((mem_sepM hdiag_def).mp hz).1
          obtain ⟨d, hdω, hfd⟩ := hf_bij.2 D hDP
          have hiff : d ∈ₘ D ↔ ¬ (d ∈ₘ (f ⬝ₘ d)) := by
            rw [mem_sepM hdiag_def]; exact ⟨fun h => h.2, fun h => ⟨hdω, h⟩⟩
          rw [hfd] at hiff
          exact (iff_not_self hiff).elim
      have hlt' : cardM ωN ∈ₘ cardM (powersetM ωN) := cardM_lt_iff.mpr hlt
      rwa [cardM_eq_self hω_inf.1] at hlt'
    have hω₁_le_cP : ω₁N ⊆ₘ cardM (powersetM ωN) := by
      rcases ord_trichotomy hω₁_spec.1.1 (cardM_isCardinal (powersetM ωN)).1 with hlt | heq | hgt
      · exact (cardM_isCardinal (powersetM ωN)).1.1 _ hlt
      · change succCardM ωN ⊆ₘ _; rw [heq]; exact subM_refl _
      · exfalso
        have hle := hω₁_spec.2.2.2 (cardM (powersetM ωN)) hgt (cardM_isCardinal _)
        exact mem_irreflM ωN (hle ωN hω_lt_P)
    exact cardLeM_trans (cardLeM_of_subM hω₁_le_cP) (cardLeM_of_cardEqM (cardM_cardEq (powersetM ωN)))
  -- Upper bound `|𝒫(ω)| ≤ ω₁`: cover `𝒫(ω)` by `S := {L_M γ : γ ∈ ω₁ ∧ |L_M γ| ≤ ω}`!
  have hupper : CardLeM (powersetM ωN) ω₁N := by
    let Img : LModel M := imageM ω₁N (defFn1_L_M (M := LModel M))
    have hcnt_def : Def1 (LModel M) (fun T => CardLeM T ωN) := Def1.of_def2_right ωN def2_cardLeM
    let S : LModel M := sepM Img hcnt_def
    have hS_le_ω₁ : CardLeM S ω₁N := by
      have hImg_le : CardLeM Img ω₁N := by
        let F := mkFuncM ω₁N (defFn1_L_M (M := LModel M))
        have hF_range : ∀ γ : LModel M, γ ∈ₘ ω₁N → L_M (M := LModel M) γ ∈ₘ Img :=
          fun γ hγ => (mem_imageM (defFn1_L_M (M := LModel M))).mpr ⟨γ, hγ, rfl⟩
        exact cardLeM_of_surj (isFuncM_mkFuncM (defFn1_L_M (M := LModel M)) hF_range) fun T hT => by
          rcases (mem_imageM (defFn1_L_M (M := LModel M))).mp hT with ⟨γ, hγ, rfl⟩
          exact ⟨γ, hγ, appM_mkFuncM (defFn1_L_M (M := LModel M)) hF_range hγ⟩
      exact cardLeM_trans (cardLeM_of_subM fun T hT => ((mem_sepM hcnt_def).mp hT).1) hImg_le
    have hP_sub : powersetM ωN ⊆ₘ sUnionM S := fun a ha => by
      obtain ⟨γ, hγω₁, haL, hLcnt⟩ := subset_omega_mem_countable_L a (mem_powersetM.mp ha)
      exact mem_sUnionM.mpr ⟨L_M (M := LModel M) γ,
        (mem_sepM hcnt_def).mpr ⟨(mem_imageM (defFn1_L_M (M := LModel M))).mpr ⟨γ, hγω₁, rfl⟩, hLcnt⟩, haL⟩
    have hsU_le : CardLeM (sUnionM S) ω₁N :=
      cardLeM_sUnion hω₁_inf hS_le_ω₁ fun T hT =>
        cardLeM_trans ((mem_sepM hcnt_def).mp hT).2 (cardLeM_of_subM (hω₁_spec.1.1.1 ωN hω₁_spec.2.2.1))
    exact cardLeM_trans (cardLeM_of_subM hP_sub) hsU_le
  exact cardLeM_antisymm hupper hlower

end CHInL

/-! ### 4. Direction 1 (`LModel M ⊨ E598_sentence`) via Condensation & Tail-Splitting -/

section E598InL

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

local instance : LModel M ⊨ ZFC := LModel_models_ZFC

/-- First-order formula saying `v 0` is single-valued on ordered pairs (via `Δ₀` `memOpairD`). -/
def isSingleValuedF : L_ZFC.BoundedFormula Empty 1 :=
  ∀' (∀' (∀' ((relabelVars ![0, 1, 2] memOpairD ⊓ relabelVars ![0, 1, 3] memOpairD) ⟹ eqF 2 3)))

/-- First-order formula saying `v 0` surjects `v 1` onto `v 2` (via `Δ₀` `memOpairD`). -/
def isSurjF : L_ZFC.BoundedFormula Empty 3 :=
  ballF 2 (bexF 1 (relabelVars ![0, 4, 3] memOpairD))

private lemma cardLeM_imageM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {A : N} {f : N → N} (hf : DefFn1 N f) :
    CardLeM (imageM A hf) A := by
  let g := mkFuncM A hf
  have hg_fn : IsFuncM g A (imageM A hf) :=
    isFuncM_mkFuncM hf fun a ha => (mem_imageM hf).mpr ⟨a, ha, rfl⟩
  exact cardLeM_of_surj hg_fn fun y hy => by
    rcases (mem_imageM hf).mp hy with ⟨a, ha, rfl⟩
    exact ⟨a, ha, appM_mkFuncM hf (fun x hx => (mem_imageM hf).mpr ⟨x, hx, rfl⟩) ha⟩

/-- Cardinality bound for `defPowM`: for any infinite cardinal `κ` and `|X| ≤ κ`, `|defPowM X| ≤ κ`. -/
private lemma cardLeM_defPowM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {κ X : N} (hκ : IsInfCardinalM κ) (hX : CardLeM X κ) :
    CardLeM (defPowM X) κ := by
  have hω_le : CardLeM (omegaM N) κ := cardLeM_of_subM hκ.2
  have h0_le : CardLeM (stage0M X) κ := by
    have hins : CardLeM (insertM (emptyM N) X) κ := by
      have hsing : CardLeM (singM (emptyM N)) κ := by
        let s := singM (opairM (emptyM N) (emptyM N))
        have hs : IsFuncM s (singM (emptyM N)) κ :=
          ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hκ.2 _ mem_omegaM_zero⟩,
           fun x hx => ⟨emptyM N, hκ.2 _ mem_omegaM_zero, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
             fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
        exact ⟨s, hs, fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
      have heq : insertM (emptyM N) X = singM (emptyM N) ∪ₘ X :=
        extM fun z => by simp [mem_insertM, mem_unionM, mem_singM]
      rw [heq]; exact cardLeM_union hκ hsing hX
    have h3 : CardLeM (natToM N 3) κ :=
      cardLeM_trans (cardLeM_of_subM (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 3))) hω_le
    have hac : CardLeM (atomCodeSpace X) κ :=
      cardLeM_prod hκ h3 (cardLeM_prod hκ hω_le (cardLeM_prod hκ hω_le (cardLeM_prod hκ hω_le hins)))
    exact cardLeM_trans (cardLeM_imageM (DefFn2.fix_left defFn2_evalAtomCode X)) hac
  have h4 : CardLeM (natToM N 4) κ :=
    cardLeM_trans (cardLeM_of_subM (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 4))) hω_le
  have hstage_le : ∀ k : N, k ∈ₘ omegaM N → CardLeM (stageSeqM X ⬝ₘ k) κ := by
    have hP : Def1 N (fun k => CardLeM (stageSeqM X ⬝ₘ k) κ) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_appM (stageSeqM X)) (Def1.of_def2_right κ def2_cardLeM)
    apply omegaM_ind hP
    · rw [stageSeqM_zero]; exact h0_le
    · intro k hk ih
      rw [stageSeqM_succ X hk]
      exact cardLeM_trans (cardLeM_imageM (DefFn2.fix_left defFn2_evalStepCode X))
        (cardLeM_prod hκ h4 (cardLeM_prod hκ ih ih))
  have hran_le : CardLeM (ranM (stageSeqM X)) κ :=
    cardLeM_trans (cardLeM_of_surj (stageSeqM_isFunc X) fun y hy => by
      rcases mem_ranM.mp hy with ⟨k, hk⟩
      have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp ((stageSeqM_isFunc X).1 _ hk)).1
      exact ⟨k, hkω, appM_eq_of_mem (stageSeqM_isFunc X) hk⟩) hω_le
  have hrel_le : CardLeM (relDefM X) κ :=
    cardLeM_sUnion hκ hran_le fun S hS => by
      rcases mem_ranM.mp hS with ⟨k, hk⟩
      have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp ((stageSeqM_isFunc X).1 _ hk)).1
      rw [← appM_eq_of_mem (stageSeqM_isFunc X) hk]
      exact hstage_le k hkω
  exact cardLeM_trans (cardLeM_imageM _) (cardLeM_trans (cardLeM_of_subM (sepM_sub _)) hrel_le)

/-- Cardinality bound for the constructible hierarchy: for any infinite cardinal `κ` and any
ordinal `α` with `|α| ≤ κ`, `|L_M α| ≤ κ`. -/
private lemma cardLeM_L_M {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {κ α : N} (hκ : IsInfCardinalM κ) (hα : IsOrdinalM α) (hα_le : CardLeM α κ) :
    CardLeM (L_M α) κ := by
  have hP : Def1 N (fun β => CardLeM β κ → CardLeM (L_M β) κ) :=
    (Def1.of_def2_right κ def2_cardLeM).imp
      (Def1.comp_fn (defFn1_L_M (M := N)) (Def1.of_def2_right κ def2_cardLeM))
  refine ord_ind hP (fun β hβ ih hβ_le => ?_) α hα hα_le
  rcases ord_cases hβ with rfl | ⟨γ, hγ, rfl⟩ | hβ_lim
  · rw [L_M_zero]
    exact cardLeM_of_subM fun _ hx => (notMem_emptyM _ hx).elim
  · rw [L_M_succ hγ]
    exact cardLeM_defPowM hκ (ih γ (mem_succOrdM.mpr (Or.inl rfl))
      (cardLeM_trans (cardLeM_of_subM (fun _ hx => mem_succOrdM.mpr (Or.inr hx))) hβ_le))
  · rw [L_M_limit hβ_lim]
    have himg_le : CardLeM (imageM β (defFn1_L_M (M := N))) κ :=
      cardLeM_trans (cardLeM_imageM (defFn1_L_M (M := N))) hβ_le
    refine cardLeM_sUnion hκ himg_le fun B hB => ?_
    rcases (mem_imageM (defFn1_L_M (M := N))).mp hB with ⟨γ, hγβ, rfl⟩
    exact ih γ hγβ (cardLeM_trans (cardLeM_of_subM (hβ.1 γ hγβ)) hβ_le)

/-- Inside `LModel M`, `kappa598M (LModel M) = ω₂ = succCardM (succCardM ω)`. -/
private lemma LModel_kappa598M_eq :
    kappa598M (LModel M) = succCardM (succCardM (omegaM (LModel M))) := by
  unfold kappa598M
  have hCH := LModel_models_CH (M := M)
  have hω₁_card : IsCardinalM (succCardM (omegaM (LModel M))) :=
    (succCardM_spec omegaM_isCardinal).1
  have hc_eq : cardM (powersetM (omegaM (LModel M))) = succCardM (omegaM (LModel M)) := by
    have h1 := cardM_eq_iff.mpr hCH
    rwa [cardM_eq_self hω₁_card] at h1
  rw [hc_eq]

/-- General Condensation membership lemma inside `LModel M`: if `κ` is an infinite cardinal,
`A` is transitive with `|A| ≤ κ`, and `g ⊆ₘ A`, then `g ∈ₘ L_M (succCardM κ)`. -/
private lemma subset_trans_mem_L_succ {κ A g : LModel M}
    (hκ : IsInfCardinalM κ) (hA_tr : IsTransitiveM A) (hA_le : CardLeM A κ) (hgA : g ⊆ₘ A) :
    g ∈ₘ L_M (M := LModel M) (succCardM κ) := by
  let ωN : LModel M := omegaM (LModel M)
  let κ' : LModel M := succCardM κ
  have hκ'_spec := succCardM_spec hκ.1
  have hω_le_κ : CardLeM ωN κ := cardLeM_of_subM hκ.2
  let flist : List (Σ n : ℕ, L_ZFC.BoundedFormula Empty (n + 1)) :=
    allSubformulas axExt ++ allSubformulas σ_L_ex ++ allSubformulas σ_VeqL ++ allSubformulas σ_succ
  have hord_max : ∀ x y : M, IsOrdinalM x → IsOrdinalM y →
      ∃ c : M, IsOrdinalM c ∧ x ⊆ₘ c ∧ y ⊆ₘ c := fun x y hx hy => by
    rcases ord_trichotomy hx hy with hlt | rfl | hgt
    · exact ⟨y, hy, hy.1 x hlt, subM_refl y⟩
    · exact ⟨x, hx, subM_refl x, subM_refl x⟩
    · exact ⟨x, hx, subM_refl x, hx.1 y hgt⟩
  obtain ⟨α₀, hα₀, hg_le, hA_ord_le⟩ := hord_max (birthL g.1) (birthL A.1)
    (birthL_spec g.2).1 (birthL_spec A.2).1
  obtain ⟨α₁, hα₁, h01, hω_ord_le⟩ := hord_max α₀ (birthL ωN.1) hα₀ (birthL_spec ωN.2).1
  obtain ⟨θ, hθ_lim, hα₁_lt, hrefl⟩ := levy_reflection_L flist hα₁
  have hθ_ord : IsOrdinalM θ := hθ_lim.1
  have hg_in_Lθ : g.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec g.2).1 hθ_ord
      (subM_trans (subM_trans hg_le h01) (hθ_ord.1 α₁ hα₁_lt)) _ (birthL_spec g.2).2
  have hA_in_Lθ : A.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec A.2).1 hθ_ord
      (subM_trans (subM_trans hA_ord_le h01) (hθ_ord.1 α₁ hα₁_lt)) _ (birthL_spec A.2).2
  have hω_in_Lθ : ωN.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec ωN.2).1 hθ_ord
      (subM_trans hω_ord_le (hθ_ord.1 α₁ hα₁_lt)) _ (birthL_spec ωN.2).2
  let U : LModel M := ⟨L_M θ, ⟨succOrdM θ, isOrdinalM_succ hθ_ord, L_M_mem_succ hθ_ord⟩⟩
  let RU : LModel M := ⟨woL_M θ, InL_woL_M hθ_ord⟩
  have hWO_U : IsWellOrderM U RU := LModel_isWellOrderM (woL_M_isWellOrder hθ_ord)
  have hU_tr : IsTransitiveM U := (LModel_isTransitiveM_iff U).mpr (L_M_isTransitive hθ_ord)
  have hAU : A ⊆ₘ U := hU_tr A hA_in_Lθ
  have hωU : ωN ⊆ₘ U := hU_tr ωN hω_in_Lθ
  have hgU : g ∈ₘ U := hg_in_Lθ
  have hU_abs : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
      (∀ p ∈ allSubformulas φ, p ∈ flist) →
      ∀ xs : Fin n → LModel M, (∀ i, xs i ∈ₘ U) →
      (realizeInM U φ xs ↔ φ.Realize Empty.elim xs) := fun φ hsub xs hxs => by
    rw [realizeInM_LModel_iff U φ xs, hrefl φ hsub (fun i => (xs i).1) hxs,
        ← realize_LModel_eq_realizeInP φ xs]
  have hU_axExt : realizeInM U axExt Fin.elim0 :=
    (hU_abs axExt (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty axExt (LModel_models_axExt (M := M)))
  have hU_ex : realizeInM U σ_L_ex Fin.elim0 :=
    (hU_abs σ_L_ex (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_L_ex (LModel_models_σ_L_ex (M := M)))
  have hU_veq : realizeInM U σ_VeqL Fin.elim0 :=
    (hU_abs σ_VeqL (fun p hp => List.mem_append_left _ (List.mem_append_right _ hp))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_VeqL (LModel_models_σ_VeqL (M := M)))
  have hU_succ : realizeInM U σ_succ Fin.elim0 :=
    (hU_abs σ_succ (fun p hp => List.mem_append_right _ hp)
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_succ (LModel_models_σ_succ (M := M)))
  have hd₀_in : emptyM (LModel M) ∈ₘ U := hωU _ mem_omegaM_zero
  obtain ⟨S1, hS1a, hS1c, hS1s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in axExt
  obtain ⟨S2, hS2a, hS2c, hS2s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_L_ex
  obtain ⟨S3, hS3a, hS3c, hS3s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_VeqL
  obtain ⟨S4, hS4a, hS4c, hS4s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_succ
  let skOps : LModel M := ((S1 ∪ₘ S2) ∪ₘ S3) ∪ₘ S4
  have halg_union : ∀ B₁ B₂ : LModel M, IsAlgOpsM U B₁ → IsAlgOpsM U B₂ → IsAlgOpsM U (B₁ ∪ₘ B₂) :=
    fun B₁ B₂ h1 h2 f hf => (mem_unionM.mp hf).elim (h1 f) (h2 f)
  have hsk_alg : IsAlgOpsM U skOps := halg_union _ _ (halg_union _ _ (halg_union _ _ hS1a hS2a) hS3a) hS4a
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hsk_le_κ : CardLeM skOps κ :=
    cardLeM_trans (cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf hS1c hS2c) hS3c) hS4c) hω_le_κ
  let gen : LModel M := insertM g A
  have hgen_sub_U : gen ⊆ₘ U := fun z hz => by
    rcases mem_insertM.mp hz with rfl | hzA
    · exact hgU
    · exact hAU z hzA
  have hgen_le_κ : CardLeM gen κ := by
    have hsing : CardLeM (singM g) κ := by
      let f := singM (opairM g (emptyM (LModel M)))
      have hf : IsFuncM f (singM g) κ :=
        ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hκ.2 _ mem_omegaM_zero⟩,
         fun x hx => ⟨emptyM (LModel M), hκ.2 _ mem_omegaM_zero, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
           fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
      exact ⟨f, hf, fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
    have heq : gen = singM g ∪ₘ A := extM fun z => by simp [gen, mem_insertM, mem_unionM, mem_singM]
    rw [heq]; exact cardLeM_union hκ hsing hA_le
  let H : LModel M := hullM U skOps gen
  have hgen_sub_H : gen ⊆ₘ H := fun z hz =>
    (mem_hullM_iff_forall_closed hsk_alg).mpr fun C _ hgenC _ => hgenC z (mem_interM.mpr ⟨hz, hgen_sub_U z hz⟩)
  have hg_in_H : g ∈ₘ H := hgen_sub_H g (mem_insertM.mpr (Or.inl rfl))
  have hA_sub_H : A ⊆ₘ H := fun z hz => hgen_sub_H z (mem_insertM.mpr (Or.inr hz))
  have hH_le_κ : CardLeM H κ := cardLeM_hullM hκ hsk_alg hsk_le_κ hgen_le_κ
  have hH_axExt : realizeInM H axExt Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg axExt
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hf)))))) axExt hS1s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_axExt
  have hH_ex : realizeInM H σ_L_ex Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg σ_L_ex
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf)))))) σ_L_ex hS2s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_ex
  have hH_veq : realizeInM H σ_VeqL Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg σ_VeqL
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf)))) σ_VeqL hS3s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_veq
  have hH_succ : realizeInM H σ_succ Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hsk_alg σ_succ
      (hasSkolemOpsFor_mono (fun f hf => mem_unionM.mpr (Or.inr hf)) σ_succ hS4s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_succ
  have hH_ext : IsExtensionalM H := fun x hx y hy hxy => by
    have hax := hH_axExt
    rw [axExt, realizeInM, realizeInP] at hax
    have h1 := hax x hx; rw [realizeInP] at h1
    have h2 := h1 y hy; rw [realizeInP, realizeInP_inf] at h2
    have hsub1 : realizeInP (fun z => z ∈ₘ H) (subF z1 z0) (Fin.snoc (Fin.snoc Fin.elim0 x) y) := by
      simp only [subF, ballF, realizeInP, z0, z1]
      intro z hz hzx; exact (hxy z hz).mp hzx
    have hsub2 : realizeInP (fun z => z ∈ₘ H) (subF z0 z1) (Fin.snoc (Fin.snoc Fin.elim0 x) y) := by
      simp only [subF, ballF, realizeInP, z0, z1]
      intro z hz hzy; exact (hxy z hz).mpr hzy
    simpa only [eqF, Term.bdEqual, realizeInP, z0, z1, termVarIdx, Fin.snoc_last, Fin.snoc_castSucc] using h2 ⟨hsub1, hsub2⟩
  obtain ⟨T, hcol⟩ := collapseMapM_spec hH_ext
  set π := collapseMapM H
  have h0vec : (fun k : Fin 0 => π ⬝ₘ (Fin.elim0 k : LModel M)) = Fin.elim0 := funext fun k => k.elim0
  have hT_ex : realizeInM T σ_L_ex Fin.elim0 := by
    rw [← h0vec]
    exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_L_ex Fin.elim0 (fun k => k.elim0)).mp hH_ex
  have hT_veq : realizeInM T σ_VeqL Fin.elim0 := by
    rw [← h0vec]
    exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_VeqL Fin.elim0 (fun k => k.elim0)).mp hH_veq
  have hT_succ : realizeInM T σ_succ Fin.elim0 := by
    rw [← h0vec]
    exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_succ Fin.elim0 (fun k => k.elim0)).mp hH_succ
  obtain ⟨hγ_ord, _, hTeq, _⟩ := condensation_L (M := LModel M) hcol.1 hT_ex hT_veq hT_succ
  set γ : LModel M := sepM T def1_isOrdinalM
  -- Show `π` fixes every element of transitive `A ⊆ H` via `axReg`, hence `π(g) = g`!
  have hπ_fix_A : ∀ x : LModel M, x ∈ₘ A → (π ⬝ₘ x) = x := by
    let hD_def : Def1 (LModel M) (fun x => (π ⬝ₘ x) ≠ x) :=
      (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM π) Def2.eq).not
    set D := sepM A hD_def
    have hD_empty : D = emptyM (LModel M) := by
      by_contra hne
      have hreg := Theory.realize_sentence_of_mem ZFC (by simp [ZFC] : axReg ∈ ZFC) (M := LModel M)
      rw [axReg, Sentence.Realize, Formula.Realize] at hreg
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
        realize_bexF, realize_memF, BoundedFormula.realize_not,
        z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hreg
      have hex : ∃ a : LModel M, a ∈ₘ D := by
        by_contra hnone; push Not at hnone; exact hne (eq_emptyM_iff.mpr hnone)
      obtain ⟨a, haD, hdisj⟩ := hreg D hex
      have haA : a ∈ₘ A := ((mem_sepM hD_def).mp haD).1
      apply ((mem_sepM hD_def).mp haD).2
      refine extM fun y => ?_
      rw [isCollapseM_mem_app hcol (hA_sub_H a haA)]
      constructor
      · rintro ⟨b, _, hba, rfl⟩
        have hbA : b ∈ₘ A := hA_tr a haA b hba
        have hb_eq : (π ⬝ₘ b) = b := by
          by_contra hne_b; exact hdisj b hba ((mem_sepM hD_def).mpr ⟨hbA, hne_b⟩)
        rwa [hb_eq]
      · intro hya
        have hyA : y ∈ₘ A := hA_tr a haA y hya
        have hy_eq : (π ⬝ₘ y) = y := by
          by_contra hne_y; exact hdisj y hya ((mem_sepM hD_def).mpr ⟨hyA, hne_y⟩)
        exact ⟨y, hA_sub_H y hyA, hya, hy_eq⟩
    intro x hxA
    by_contra hne_x
    exact notMem_emptyM x (hD_empty ▸ (mem_sepM hD_def).mpr ⟨hxA, hne_x⟩)
  have hπ_g : (π ⬝ₘ g) = g := extM fun y => by
    rw [isCollapseM_mem_app hcol hg_in_H]
    constructor
    · rintro ⟨b, _, hbg, rfl⟩; rwa [hπ_fix_A b (hgA b hbg)]
    · intro hyg; exact ⟨y, hA_sub_H y (hgA y hyg), hyg, hπ_fix_A y (hgA y hyg)⟩
  have hg_in_Lγ : g ∈ₘ L_M (M := LModel M) γ := by
    rw [← hTeq, ← hπ_g]; exact appM_mem hcol.2.1.1.1 hg_in_H
  have hγ_lt : γ ∈ₘ κ' := by
    have hγ_le_T : CardLeM γ T := cardLeM_of_subM fun z hz => ((mem_sepM def1_isOrdinalM).mp hz).1
    have hT_le_H : CardLeM T H := cardLeM_of_cardEqM (cardEqM_symm ⟨π, hcol.2.1⟩)
    have hγ_le_κ : CardLeM γ κ := cardLeM_trans hγ_le_T (cardLeM_trans hT_le_H hH_le_κ)
    rcases ord_trichotomy hγ_ord hκ'_spec.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso; rw [heq] at hγ_le_κ
      have h1 : κ' ⊆ₘ κ := by
        have h := cardM_le_iff.mpr hγ_le_κ
        rwa [cardM_eq_self hκ'_spec.1, cardM_eq_self hκ.1] at h
      exact mem_irreflM κ (h1 κ hκ'_spec.2.2.1)
    · exfalso
      have h1 : κ' ⊆ₘ κ := by
        have h := cardM_le_iff.mpr (cardLeM_trans (cardLeM_of_subM (hγ_ord.1 κ' hgt)) hγ_le_κ)
        rwa [cardM_eq_self hκ'_spec.1, cardM_eq_self hκ.1] at h
      exact mem_irreflM κ (h1 κ hκ'_spec.2.2.1)
  exact L_M_mono hγ_ord hκ'_spec.1.1 (hκ'_spec.1.1.1 γ hγ_lt) g hg_in_Lγ

private lemma defFn1_comp2 {N : Type*} [L_ZFC.Structure N]
    {f g : N → N} {h : N → N → N} (hf : DefFn1 N f) (hg : DefFn1 N g) (hh : DefFn2 N h) :
    DefFn1 N (fun x => h (f x) (g x)) := by
  have h1 : Definable N (fun xs : Fin 4 → N =>
      f (xs 0) = xs 2 ∧ g (xs 0) = xs 3 ∧ h (xs 2) (xs 3) = xs 1) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hf).and
      ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hg).and
        (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) hh))
  exact (Definable.ex (Definable.ex h1)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      change f (xs 0) = a at ha
      change g (xs 0) = b at hb
      change h a b = xs 1 at hab
      dsimp only; rw [ha, hb]; exact hab
    · intro heq
      exact ⟨f (xs 0), g (xs 0), rfl, rfl, heq⟩

private lemma def2_comp_fn1 {N : Type*} [L_ZFC.Structure N]
    {f g : N → N} {R : N → N → Prop} (hf : DefFn1 N f) (hg : DefFn1 N g) (hR : Def2 N R) :
    Def2 N (fun x y => R (f x) (g y)) := by
  have h1 : Definable N (fun xs : Fin 4 → N =>
      f (xs 0) = xs 2 ∧ g (xs 1) = xs 3 ∧ R (xs 2) (xs 3)) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hf).and
      ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) hg).and
        (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) hR))
  exact (Definable.ex (Definable.ex h1)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨a, b, ha, hb, hr⟩
      change f (xs 0) = a at ha
      change g (xs 1) = b at hb
      change R a b at hr
      rw [ha, hb]; exact hr
    · intro hr
      exact ⟨f (xs 0), g (xs 1), rfl, rfl, hr⟩

/-- For any infinite cardinal `κ`, ordinal `δ ∈ μ ∈ succCardM κ`, and function `g : δ → μ`
inside `LModel M`, we have `g ∈ₘ L_M (succCardM κ)`. -/
private lemma surj_mem_L_succ {κ δ μ g : LModel M}
    (hκ : IsInfCardinalM κ) (hμ_ord : IsOrdinalM μ) (hδ_mem : δ ∈ₘ μ)
    (hμ_lt : μ ∈ₘ succCardM κ) (hg : IsFuncM g δ μ) :
    g ∈ₘ L_M (M := LModel M) (succCardM κ) := by
  have hκ'_spec := succCardM_spec hκ.1
  have hμ_le_κ : CardLeM μ κ := by
    have hc := cardM_isCardinal μ
    have hc_lt : cardM μ ∈ₘ succCardM κ := by
      rcases ord_trichotomy hc.1 hμ_ord with h | h | h
      · exact hκ'_spec.1.1.1 μ hμ_lt _ h
      · rwa [h]
      · exact (hc.2 μ h (cardEqM_symm (cardM_cardEq μ))).elim
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ)))
      (cardLeM_of_subM (hκ'_spec.2.2.2 (cardM μ) hc_lt hc))
  have hδ_le_κ : CardLeM δ κ := cardLeM_trans (cardLeM_of_subM (hμ_ord.1 δ hδ_mem)) hμ_le_κ
  have hg_le_κ : CardLeM g κ := by
    have hF_def : DefFn1 (LModel M) (fun x => opairM x (g ⬝ₘ x)) :=
      defFn1_comp2 Def2.eq (DefFn2.fix_left defFn2_appM g) defFn2_opairM
    let F := mkFuncM δ hF_def
    have hF_fn : IsFuncM F δ g :=
      isFuncM_mkFuncM hF_def fun x hx => opairM_appM_mem hg hx
    have hsurj : CardLeM g δ := cardLeM_of_surj hF_fn fun p hp => by
      rcases mem_prodM.mp (hg.1 p hp) with ⟨x, hxδ, y, _, rfl⟩
      have hy : (g ⬝ₘ x) = y := appM_eq_of_mem hg hp
      exact ⟨x, hxδ, by rw [appM_mkFuncM hF_def (fun a ha => opairM_appM_mem hg ha) hxδ, hy]⟩
    exact cardLeM_trans hsurj hδ_le_κ
  have hUg_le_κ : CardLeM (sUnionM g) κ := by
    refine cardLeM_sUnion hκ hg_le_κ fun p hp => ?_
    rcases mem_prodM.mp (hg.1 p hp) with ⟨x, _, y, _, rfl⟩
    have hp_le2 : CardLeM (opairM x y) (natToM (LModel M) 2) := by
      let qFn : LModel M → LModel M := fun k =>
        open Classical in if k = emptyM (LModel M) then singM x else pairM x y
      have hq_def : DefFn1 (LModel M) qFn :=
        (((Def2.of_def1_left (Def1.eq_const (emptyM (LModel M)))).and
          (Def2.of_def1_right (Def1.eq_const (singM x)))).or
         ((Def2.of_def1_left (Def1.eq_const (emptyM (LModel M))).not).and
          (Def2.of_def1_right (Def1.eq_const (pairM x y))))).iff_of_equiv fun k z => by
            dsimp only [qFn]; split_ifs with h <;> simp [h, eq_comm]
      have h0_mem : emptyM (LModel M) ∈ₘ natToM (LModel M) 2 := natToM_lt_of_lt (show 0 < 2 by omega)
      have h1_mem : natToM (LModel M) 1 ∈ₘ natToM (LModel M) 2 := natToM_lt_of_lt (show 1 < 2 by omega)
      have hq_range : ∀ k : LModel M, k ∈ₘ natToM (LModel M) 2 → qFn k ∈ₘ opairM x y := fun k _ => by
        dsimp only [qFn]; split_ifs
        · exact mem_pairM.mpr (Or.inl rfl)
        · exact mem_pairM.mpr (Or.inr rfl)
      have hq_fn : IsFuncM (mkFuncM (natToM (LModel M) 2) hq_def) (natToM (LModel M) 2) (opairM x y) :=
        isFuncM_mkFuncM hq_def hq_range
      refine cardLeM_of_surj hq_fn fun z hz => ?_
      rcases mem_pairM.mp hz with rfl | rfl
      · exact ⟨emptyM (LModel M), h0_mem, by rw [appM_mkFuncM hq_def hq_range h0_mem]; simp [qFn]⟩
      · have hne : natToM (LModel M) 1 ≠ emptyM (LModel M) := fun heq =>
          notMem_emptyM (emptyM (LModel M))
            (heq ▸ (mem_succOrdM.mpr (Or.inl rfl) : emptyM (LModel M) ∈ₘ natToM (LModel M) 1))
        exact ⟨natToM (LModel M) 1, h1_mem, by rw [appM_mkFuncM hq_def hq_range h1_mem]; simp [qFn, hne]⟩
    exact cardLeM_trans hp_le2 (cardLeM_trans (cardLeM_of_subM (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 2)))
      (cardLeM_of_subM hκ.2))
  let A : LModel M := (μ ∪ₘ g) ∪ₘ sUnionM g
  have hA_tr : IsTransitiveM A := fun a ha b hba => by
    rcases mem_unionM.mp ha with ha1 | haUg
    · rcases mem_unionM.mp ha1 with haμ | hag
      · exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (hμ_ord.1 a haμ b hba))))
      · exact mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨a, hag, hba⟩))
    · rcases mem_sUnionM.mp haUg with ⟨p, hpg, hap⟩
      rcases mem_prodM.mp (hg.1 p hpg) with ⟨x, hxδ, y, hyμ, rfl⟩
      rcases mem_pairM.mp hap with rfl | rfl
      · rw [mem_singM.mp hba]
        exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (hμ_ord.1 δ hδ_mem x hxδ))))
      · rcases mem_pairM.mp hba with hbx | hby
        · rw [hbx]; exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (hμ_ord.1 δ hδ_mem x hxδ))))
        · rw [hby]; exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hyμ)))
  have hA_le : CardLeM A κ := cardLeM_union hκ (cardLeM_union hκ hμ_le_κ hg_le_κ) hUg_le_κ
  have hgA : g ⊆ₘ A := fun p hp => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hp)))
  exact subset_trans_mem_L_succ hκ hA_tr hA_le hgA

private lemma realizeInP_relabelVars {N : Type*} [L_ZFC.Structure N]
    {P : N → Prop} {m k : ℕ} (g : Fin m → Fin k) (φ : L_ZFC.BoundedFormula Empty m)
    (xs : Fin k → N) (hxs : ∀ i, P (xs i)) :
    realizeInP P (relabelVars g φ) xs ↔ realizeInP P φ (xs ∘ g) := by
  let _ : L_ZFC.Structure {x : N // P x} := subStructure P
  let ys : Fin k → {x : N // P x} := fun i => ⟨xs i, hxs i⟩
  have h1 := realize_subStructure P (relabelVars g φ) ys
  have h2 := realize_subStructure P φ (ys ∘ g)
  have h3 := realize_relabelVars (M := {x : N // P x}) g φ ys
  exact h1.symm.trans (h3.trans h2)

/-- Helper: `isSingleValuedF` realized in a transitive set `T`. -/
private lemma realizeInM_isSingleValuedF {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {T f : N} (hT_tr : IsTransitiveM T) (hfT : f ∈ₘ T) :
    realizeInM T isSingleValuedF ![f] ↔
      ∀ x y₁ y₂ : N, x ∈ₘ T → y₁ ∈ₘ T → y₂ ∈ₘ T →
        opairM x y₁ ∈ₘ f → opairM x y₂ ∈ₘ f → y₁ = y₂ := by
  have hmem_abs : ∀ a b : N, a ∈ₘ T → b ∈ₘ T →
      (realizeInP (fun z => z ∈ₘ T) memOpairD ![f, a, b] ↔ opairM a b ∈ₘ f) := fun a b ha hb => by
    rw [isDelta0_memOpairD.abs (fun z => z ∈ₘ T) (fun x y hx hy => hT_tr x hx y hy)
      ![f, a, b] (fun k => by match k with | ⟨0, _⟩ => exact hfT | ⟨1, _⟩ => exact ha | ⟨2, _⟩ => exact hb)]
    exact realize_memOpairD f a b
  have hsnoc4 : ∀ x y₁ y₂ : N,
      Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) ![f] x) y₁) y₂ = ![f, x, y₁, y₂] :=
    fun x y₁ y₂ => by funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  simp only [isSingleValuedF, realizeInM, realizeInP, realizeInP_inf, eqF, Term.bdEqual, termVarIdx]
  constructor
  · intro h x y₁ y₂ hx hy₁ hy₂ h1 h2
    have hxs : ∀ i : Fin 4, (![f, x, y₁, y₂] i) ∈ₘ T := fun i => by
      match i with | ⟨0, _⟩ => exact hfT | ⟨1, _⟩ => exact hx | ⟨2, _⟩ => exact hy₁ | ⟨3, _⟩ => exact hy₂
    have hr := h x hx y₁ hy₁ y₂ hy₂
    rw [hsnoc4] at hr
    exact hr ⟨(realizeInP_relabelVars (P := fun z => z ∈ₘ T) (![0, 1, 2] : Fin 3 → Fin 4) memOpairD _ hxs).mpr (by
        have : (![f, x, y₁, y₂] ∘ (![0, 1, 2] : Fin 3 → Fin 4)) = ![f, x, y₁] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [this]; exact (hmem_abs x y₁ hx hy₁).mpr h1),
      (realizeInP_relabelVars (P := fun z => z ∈ₘ T) (![0, 1, 3] : Fin 3 → Fin 4) memOpairD _ hxs).mpr (by
        have : (![f, x, y₁, y₂] ∘ (![0, 1, 3] : Fin 3 → Fin 4)) = ![f, x, y₂] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [this]; exact (hmem_abs x y₂ hx hy₂).mpr h2)⟩
  · intro h x hx y₁ hy₁ y₂ hy₂
    rw [hsnoc4]
    rintro ⟨h1, h2⟩
    have hxs : ∀ i : Fin 4, (![f, x, y₁, y₂] i) ∈ₘ T := fun i => by
      match i with | ⟨0, _⟩ => exact hfT | ⟨1, _⟩ => exact hx | ⟨2, _⟩ => exact hy₁ | ⟨3, _⟩ => exact hy₂
    have h1' : opairM x y₁ ∈ₘ f := (hmem_abs x y₁ hx hy₁).mp (by
      have : (![f, x, y₁, y₂] ∘ (![0, 1, 2] : Fin 3 → Fin 4)) = ![f, x, y₁] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [← this]; exact (realizeInP_relabelVars (P := fun z => z ∈ₘ T) (![0, 1, 2] : Fin 3 → Fin 4) memOpairD _ hxs).mp h1)
    have h2' : opairM x y₂ ∈ₘ f := (hmem_abs x y₂ hx hy₂).mp (by
      have : (![f, x, y₁, y₂] ∘ (![0, 1, 3] : Fin 3 → Fin 4)) = ![f, x, y₂] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [← this]; exact (realizeInP_relabelVars (P := fun z => z ∈ₘ T) (![0, 1, 3] : Fin 3 → Fin 4) memOpairD _ hxs).mp h2)
    exact h x y₁ y₂ hx hy₁ hy₂ h1' h2'

/-- Helper: `isSurjF` realized in a transitive set `T`. -/
private lemma realizeInM_isSurjF {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {T f A B : N} (hT_tr : IsTransitiveM T) (hfT : f ∈ₘ T) (hAT : A ∈ₘ T) (hBT : B ∈ₘ T) :
    realizeInM T isSurjF ![f, A, B] ↔
      ∀ y : N, y ∈ₘ B → ∃ x : N, x ∈ₘ A ∧ opairM x y ∈ₘ f := by
  have hmem_abs : ∀ a b : N, a ∈ₘ T → b ∈ₘ T →
      (realizeInP (fun z => z ∈ₘ T) memOpairD ![f, a, b] ↔ opairM a b ∈ₘ f) := fun a b ha hb => by
    rw [isDelta0_memOpairD.abs (fun z => z ∈ₘ T) (fun x y hx hy => hT_tr x hx y hy)
      ![f, a, b] (fun k => by match k with | ⟨0, _⟩ => exact hfT | ⟨1, _⟩ => exact ha | ⟨2, _⟩ => exact hb)]
    exact realize_memOpairD f a b
  have hreal_mem : ∀ {k : ℕ} (i j : Fin k) (xs : Fin k → N),
      realizeInP (fun z => z ∈ₘ T) (memF i j) xs ↔ xs i ∈ₘ xs j := fun i j xs => by
    simp only [memF, Relations.boundedFormula₂, Relations.boundedFormula, realizeInP, termVarIdx]
    rfl
  have hreal_bex : ∀ {k : ℕ} (i : Fin k) (ψ : L_ZFC.BoundedFormula Empty (k + 1)) (xs : Fin k → N),
      realizeInP (fun z => z ∈ₘ T) (bexF i ψ) xs ↔
        ∃ a : N, a ∈ₘ T ∧ a ∈ₘ xs i ∧ realizeInP (fun z => z ∈ₘ T) ψ (Fin.snoc (α := fun _ => N) xs a) := fun i ψ xs => by
    simp only [bexF, realizeInP, realizeInP_inf, hreal_mem, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro h; by_contra hno; push Not at hno; exact h fun a ha ⟨hai, hψ⟩ => hno a ha hai hψ
    · rintro ⟨a, ha, hai, hψ⟩ hall; exact hall a ha ⟨hai, hψ⟩
  have hsnoc5 : ∀ y x : N,
      Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) ![f, A, B] y) x = ![f, A, B, y, x] := fun y x => by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  simp only [isSurjF, ballF, realizeInM, realizeInP, hreal_mem, hreal_bex, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h y hyB
    have hyT : y ∈ₘ T := hT_tr B hBT y hyB
    obtain ⟨x, hxT, hxA, hxy⟩ := h y hyT hyB
    rw [hsnoc5] at hxy
    have hxs : ∀ i : Fin 5, (![f, A, B, y, x] i) ∈ₘ T := fun i => by
      match i with | ⟨0, _⟩ => exact hfT | ⟨1, _⟩ => exact hAT | ⟨2, _⟩ => exact hBT | ⟨3, _⟩ => exact hyT | ⟨4, _⟩ => exact hxT
    have hvec : (![f, A, B, y, x] ∘ (![0, 4, 3] : Fin 3 → Fin 5)) = ![f, x, y] := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    exact ⟨x, hxA, (hmem_abs x y hxT hyT).mp (by rw [← hvec]; exact (realizeInP_relabelVars (P := fun z => z ∈ₘ T) (![0, 4, 3] : Fin 3 → Fin 5) memOpairD _ hxs).mp hxy)⟩
  · intro h y hyT hyB
    obtain ⟨x, hxA, hxy⟩ := h y hyB
    have hxT : x ∈ₘ T := hT_tr A hAT x hxA
    have hxs : ∀ i : Fin 5, (![f, A, B, y, x] i) ∈ₘ T := fun i => by
      match i with | ⟨0, _⟩ => exact hfT | ⟨1, _⟩ => exact hAT | ⟨2, _⟩ => exact hBT | ⟨3, _⟩ => exact hyT | ⟨4, _⟩ => exact hxT
    have hvec : (![f, A, B, y, x] ∘ (![0, 4, 3] : Fin 3 → Fin 5)) = ![f, x, y] := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    refine ⟨x, hxT, hxA, ?_⟩
    rw [hsnoc5]
    exact (realizeInP_relabelVars (P := fun z => z ∈ₘ T) (![0, 4, 3] : Fin 3 → Fin 5) memOpairD _ hxs).mpr (by rw [hvec]; exact (hmem_abs x y hxT hyT).mpr hxy)

/-- Upper elements of `s` strictly above `x`: `{y ∈ s : x ∈ y}`. -/
private noncomputable def upperM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] (s x : N) : N :=
  sepM s (Def1.of_def2_left x Def2.mem)

private lemma mem_upperM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] {s x y : N} :
    y ∈ₘ upperM s x ↔ y ∈ₘ s ∧ x ∈ₘ y :=
  mem_sepM _

private lemma defFn2_upperM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] :
    DefFn2 N (upperM (N := N)) := by
  have h1 : Definable N (fun xs : Fin 4 → N =>
      xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ xs 0 ∧ xs 1 ∈ₘ xs 3) := by
    have hL : Definable N (fun xs : Fin 4 → N => xs 3 ∈ₘ xs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have hR1 : Definable N (fun xs : Fin 4 → N => xs 3 ∈ₘ xs 0) :=
      Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem
    have hR2 : Definable N (fun xs : Fin 4 → N => xs 1 ∈ₘ xs 3) :=
      Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) Def2.mem
    exact (hL.imp (hR1.and hR2)).and ((hR1.and hR2).imp hL) |>.iff_of_equiv fun _ =>
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  exact (Definable.all h1).iff_of_equiv fun xs => by
    constructor
    · intro h
      refine extM fun y => mem_upperM.trans ?_
      have hy := h y
      change y ∈ₘ xs 2 ↔ y ∈ₘ xs 0 ∧ xs 1 ∈ₘ y at hy
      exact hy.symm
    · intro h y
      change y ∈ₘ xs 2 ↔ y ∈ₘ xs 0 ∧ xs 1 ∈ₘ y
      rw [← h]; exact mem_upperM

/-- Tail of a set of ordinals `s`: elements of `s` with only finitely many elements of `s` above them. -/
private noncomputable def tailM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] (s : N) : N :=
  sepM s (Def1.comp_fn (DefFn2.fix_left defFn2_upperM s) def1_isFiniteM)

private lemma mem_tailM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] {s x : N} :
    x ∈ₘ tailM s ↔ x ∈ₘ s ∧ IsFiniteM (upperM s x) :=
  mem_sepM _

private lemma defFn1_tailM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] :
    DefFn1 N (tailM (N := N)) := by
  have hfin : Def2 N (fun s x => IsFiniteM (upperM s x)) :=
    (Def2.ex_of_def3 (defFn2_upperM.and (Def3.of_def1_2 def1_isFiniteM))).iff_of_equiv fun s x =>
      ⟨fun ⟨u, hu, huf⟩ => by rw [hu]; exact huf, fun h => ⟨upperM s x, rfl, h⟩⟩
  have hspec : Def2 N (fun s T => ∀ x : N, x ∈ₘ T ↔ (x ∈ₘ s ∧ IsFiniteM (upperM s x))) :=
    Def2.all_of_def3 ((Def3.of_def2_12 (Def2.swap Def2.mem)).iff
      ((Def3.of_def2_02 (Def2.swap Def2.mem)).and (Def3.of_def2_02 hfin)))
  exact hspec.iff_of_equiv fun s T =>
    ⟨fun h => extM fun x => mem_tailM.trans (h x).symm,
     fun h x => by rw [← h]; exact mem_tailM⟩

/-- Head of a set of ordinals `s`: `s \ tailM s`. -/
private noncomputable def headM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] (s : N) : N :=
  s \ₘ tailM s

private lemma defFn1_headM {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] :
    DefFn1 N (headM (N := N)) :=
  defFn1_comp2 Def2.eq defFn1_tailM defFn2_sdiffM

/-- Helper: given an ordinal `γ` and a set `X₀ ⊆ γ` unbounded in `γ`, build a strictly increasing
`ω`-sequence in `X₀` above any starting ordinal `α₀ ∈ γ`. -/
private lemma exists_strictMono_seq {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {γ X₀ α₀ : N} (hγ : IsOrdinalM γ) (hX₀ : X₀ ⊆ₘ γ)
    (hunb : ∀ α : N, α ∈ₘ γ → ∃ x : N, x ∈ₘ X₀ ∧ α ∈ₘ x) (hα₀ : α₀ ∈ₘ γ) :
    ∃ f : N, IsFuncM f (omegaM N) X₀ ∧
      (∀ n : N, n ∈ₘ omegaM N → α₀ ∈ₘ (f ⬝ₘ n)) ∧
      (∀ m n : N, m ∈ₘ omegaM N → n ∈ₘ omegaM N → m ∈ₘ n → (f ⬝ₘ m) ∈ₘ (f ⬝ₘ n)) := by
  let step : N → N := fun α =>
    open Classical in
    if h : ∃ x : N, x ∈ₘ X₀ ∧ α ∈ₘ x then
      Classical.choose (ord_least (P := fun x => x ∈ₘ X₀ ∧ α ∈ₘ x)
        ((Def1.mem_const X₀).and (Def1.of_def2_left α Def2.mem))
        (by rcases h with ⟨x, hxX, hαx⟩; exact ⟨x, isOrdinalM_mem hγ (hX₀ x hxX), hxX, hαx⟩))
    else emptyM N
  have hstep_spec : ∀ α : N, α ∈ₘ γ →
      step α ∈ₘ X₀ ∧ α ∈ₘ step α ∧ ∀ z : N, z ∈ₘ X₀ → α ∈ₘ z → step α = z ∨ step α ∈ₘ z := by
    intro α hα
    have hex := hunb α hα
    dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hs := Classical.choose_spec (ord_least (P := fun x => x ∈ₘ X₀ ∧ α ∈ₘ x)
      ((Def1.mem_const X₀).and (Def1.of_def2_left α Def2.mem))
      (by rcases hex with ⟨x, hxX, hαx⟩; exact ⟨x, isOrdinalM_mem hγ (hX₀ x hxX), hxX, hαx⟩))
    refine ⟨hs.2.1.1, hs.2.1.2, fun z hzX hαz => ?_⟩
    rcases ord_trichotomy hs.1 (isOrdinalM_mem hγ (hX₀ z hzX)) with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq
    · exact (hs.2.2 z hgt ⟨hzX, hαz⟩).elim
  have hstep_def : DefFn1 N step := by
    have hP : Def2 N (fun α y =>
        ((∃ x : N, x ∈ₘ X₀ ∧ α ∈ₘ x) ∧ y ∈ₘ X₀ ∧ α ∈ₘ y ∧
          ∀ z : N, z ∈ₘ X₀ → α ∈ₘ z → ¬ (z ∈ₘ y)) ∨
        ((¬ ∃ x : N, x ∈ₘ X₀ ∧ α ∈ₘ x) ∧ y = emptyM N)) := by
      have hex_def : Def1 N (fun α => ∃ x : N, x ∈ₘ X₀ ∧ α ∈ₘ x) :=
        Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const X₀)).and Def2.mem)
      have hmin : Def2 N (fun α y => ∀ z : N, z ∈ₘ X₀ → α ∈ₘ z → ¬ (z ∈ₘ y)) :=
        Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const X₀)).imp
          ((Def3.of_def2_02 Def2.mem).imp (Def3.of_def2_12 (Def2.swap Def2.mem)).not))
      exact ((Def2.of_def1_left hex_def).and
        ((Def2.of_def1_right (Def1.mem_const X₀)).and (Def2.mem.and hmin))).or
        ((Def2.of_def1_left hex_def.not).and (Def2.of_def1_right (Def1.eq_const (emptyM N))))
    refine hP.iff_of_equiv fun α y => ?_
    constructor
    · rintro (⟨hex, hyX, hαy, hmin⟩ | ⟨hno, rfl⟩)
      · dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hs := Classical.choose_spec (ord_least (P := fun x => x ∈ₘ X₀ ∧ α ∈ₘ x)
          ((Def1.mem_const X₀).and (Def1.of_def2_left α Def2.mem))
          (by rcases hex with ⟨x, hxX, hαx⟩; exact ⟨x, isOrdinalM_mem hγ (hX₀ x hxX), hxX, hαx⟩))
        rcases ord_trichotomy hs.1 (isOrdinalM_mem hγ (hX₀ y hyX)) with hlt | heq | hgt
        · exact (hmin _ hs.2.1.1 hs.2.1.2 hlt).elim
        · exact heq
        · exact (hs.2.2 y hgt ⟨hyX, hαy⟩).elim
      · dsimp only [step]; rw [dite_eq_right_of_eq_false (eq_false hno)]
    · intro h
      by_cases hex : ∃ x : N, x ∈ₘ X₀ ∧ α ∈ₘ x
      · left
        have hstep_eq : y = Classical.choose (ord_least (P := fun x => x ∈ₘ X₀ ∧ α ∈ₘ x)
            ((Def1.mem_const X₀).and (Def1.of_def2_left α Def2.mem))
            (by rcases hex with ⟨x, hxX, hαx⟩; exact ⟨x, isOrdinalM_mem hγ (hX₀ x hxX), hxX, hαx⟩)) := by
          rw [← h]; dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hs := Classical.choose_spec (ord_least (P := fun x => x ∈ₘ X₀ ∧ α ∈ₘ x)
          ((Def1.mem_const X₀).and (Def1.of_def2_left α Def2.mem))
          (by rcases hex with ⟨x, hxX, hαx⟩; exact ⟨x, isOrdinalM_mem hγ (hX₀ x hxX), hxX, hαx⟩))
        rw [hstep_eq]
        exact ⟨hex, hs.2.1.1, hs.2.1.2, fun z hzX hαz hlt => hs.2.2 z hlt ⟨hzX, hαz⟩⟩
      · right; refine ⟨hex, ?_⟩
        rw [← h]; dsimp only [step]; rw [dite_eq_right_of_eq_false (eq_false hex)]
  obtain ⟨f, hf_fn, hf_zero, hf_succ⟩ := omega_rec (step α₀) hstep_def
  have hf_in_X₀ : ∀ n : N, n ∈ₘ omegaM N → (f ⬝ₘ n) ∈ₘ X₀ ∧ α₀ ∈ₘ (f ⬝ₘ n) := by
    have hP : Def1 N (fun n => (f ⬝ₘ n) ∈ₘ X₀ ∧ α₀ ∈ₘ (f ⬝ₘ n)) :=
      (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.mem_const X₀)).and
        (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.of_def2_left α₀ Def2.mem))
    apply omegaM_ind hP
    · rw [hf_zero]; exact ⟨(hstep_spec α₀ hα₀).1, (hstep_spec α₀ hα₀).2.1⟩
    · intro n hn ih
      rw [hf_succ n hn]
      have hs := hstep_spec (f ⬝ₘ n) (hX₀ _ ih.1)
      exact ⟨hs.1, (isOrdinalM_mem hγ (hX₀ _ hs.1)).1 _ hs.2.1 _ ih.2⟩
  have hf_mono : ∀ n : N, n ∈ₘ omegaM N → ∀ m : N, m ∈ₘ n → (f ⬝ₘ m) ∈ₘ (f ⬝ₘ n) := by
    have hP' : Def1 N (fun n => ∀ m : N, m ∈ₘ n → (f ⬝ₘ m) ∈ₘ (f ⬝ₘ n)) :=
      Def1.all_of_def2 ((Def2.swap Def2.mem).imp
        (def2_comp_fn1 (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_left defFn2_appM f) (Def2.swap Def2.mem)))
    apply omegaM_ind hP'
    · intro m hm; exact (notMem_emptyM m hm).elim
    · intro n hn ih m hm
      rw [hf_succ n hn]
      have hs := hstep_spec (f ⬝ₘ n) (hX₀ _ (hf_in_X₀ n hn).1)
      rcases mem_succOrdM.mp hm with rfl | hmn
      · exact hs.2.1
      · exact (isOrdinalM_mem hγ (hX₀ _ hs.1)).1 _ hs.2.1 _ (ih m hmn)
  have hf_isFunc : IsFuncM f (omegaM N) X₀ :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hf_fn.1 p hp) with ⟨n, hn, y, _, rfl⟩
      have hy : (f ⬝ₘ n) = y := appM_eq_of_mem hf_fn hp
      exact opairM_mem_prodM.mpr ⟨hn, hy ▸ (hf_in_X₀ n hn).1⟩,
     fun n hn => ⟨f ⬝ₘ n, (hf_in_X₀ n hn).1, opairM_appM_mem hf_fn hn,
       fun y hy => (appM_eq_of_mem hf_fn hy).symm⟩⟩
  exact ⟨f, hf_isFunc, fun n hn => (hf_in_X₀ n hn).2, fun m n _ hn hmn => hf_mono n hn m hmn⟩

/-- Sub-lemma 1: Reflect our 8 target formulas into a transitive level `U = L_M θ` containing `lam`
and build countable algebraic operations `Ops` on `U` with `ω ∪ {ω, ω₁} ⊆ hullM U Ops A`. -/
private lemma exists_E598_ops_in_L {lam : LModel M}
    (hω₂_le : succCardM (succCardM (omegaM (LModel M))) ⊆ₘ lam) :
    let ωN : LModel M := omegaM (LModel M)
    let ω₁N : LModel M := succCardM ωN
    ∃ U Ops : LModel M,
      IsTransitiveM U ∧ lam ⊆ₘ U ∧ IsAlgOpsM U Ops ∧ CardLeM Ops ωN ∧
      (∀ A : LModel M, ωN ⊆ₘ hullM U Ops A) ∧
      (∀ A : LModel M, ωN ∈ₘ hullM U Ops A) ∧
      (∀ A : LModel M, ω₁N ∈ₘ hullM U Ops A) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) axExt Fin.elim0) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) σ_L_ex Fin.elim0) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) σ_VeqL Fin.elim0) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) σ_succ Fin.elim0) ∧
      (∀ A : LModel M, ∀ xs : Fin 1 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops A) →
        (realizeInM (hullM U Ops A) isSingleValuedF xs ↔ realizeInM U isSingleValuedF xs)) ∧
      (∀ A : LModel M, ∀ xs : Fin 3 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops A) →
        (realizeInM (hullM U Ops A) isSurjF xs ↔ realizeInM U isSurjF xs)) ∧
      (∀ A : LModel M, ∀ xs : Fin 3 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops A) →
        (realizeInM (hullM U Ops A) memOpairD xs ↔ realizeInM U memOpairD xs)) ∧
      (∀ A : LModel M, ∀ xs : Fin 1 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops A) →
        (realizeInM (hullM U Ops A) isOrdinalD xs ↔ realizeInM U isOrdinalD xs)) := by
  let ωN : LModel M := omegaM (LModel M)
  let ω₁N : LModel M := succCardM ωN
  let ω₂N : LModel M := succCardM ω₁N
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₂_spec := succCardM_spec hω₁_spec.1
  let flist : List (Σ n : ℕ, L_ZFC.BoundedFormula Empty (n + 1)) :=
    allSubformulas axExt ++ allSubformulas σ_L_ex ++ allSubformulas σ_VeqL ++
    allSubformulas σ_succ ++ allSubformulas isSingleValuedF ++ allSubformulas isSurjF ++
    allSubformulas memOpairD ++ allSubformulas isOrdinalD
  obtain ⟨θ, hθ_lim, hlam_lt_θ, hrefl⟩ := levy_reflection_L flist (birthL_spec lam.2).1
  have hθ_ord : IsOrdinalM θ := hθ_lim.1
  have hlam_in_Lθ : lam.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec lam.2).1 hθ_ord (hθ_ord.1 _ hlam_lt_θ) _ (birthL_spec lam.2).2
  let U : LModel M := ⟨L_M θ, ⟨succOrdM θ, isOrdinalM_succ hθ_ord, L_M_mem_succ hθ_ord⟩⟩
  let RU : LModel M := ⟨woL_M θ, InL_woL_M hθ_ord⟩
  have hWO_U : IsWellOrderM U RU := LModel_isWellOrderM (woL_M_isWellOrder hθ_ord)
  have hU_tr : IsTransitiveM U := (LModel_isTransitiveM_iff U).mpr (L_M_isTransitive hθ_ord)
  have hlamU : lam ⊆ₘ U := hU_tr lam hlam_in_Lθ
  have hω₂U : ω₂N ⊆ₘ U := subM_trans hω₂_le hlamU
  have hω₁_in_U : ω₁N ∈ₘ U := hω₂U ω₁N hω₂_spec.2.2.1
  have hω_in_U : ωN ∈ₘ U := hω₂U ωN (hω₂_spec.1.1.1 ω₁N hω₂_spec.2.2.1 ωN hω₁_spec.2.2.1)
  have hωU : ωN ⊆ₘ U := hU_tr ωN hω_in_U
  have hd₀_in : emptyM (LModel M) ∈ₘ U := hωU _ mem_omegaM_zero
  have hU_abs : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
      (∀ p ∈ allSubformulas φ, p ∈ flist) →
      ∀ xs : Fin n → LModel M, (∀ i, xs i ∈ₘ U) →
      (realizeInM U φ xs ↔ φ.Realize Empty.elim xs) := fun φ hsub xs hxs => by
    rw [realizeInM_LModel_iff U φ xs, hrefl φ hsub (fun i => (xs i).1) hxs,
        ← realize_LModel_eq_realizeInP φ xs]
  have hU_axExt : realizeInM U axExt Fin.elim0 :=
    (hU_abs axExt (by intro p hp; simp [flist, hp]) Fin.elim0 (fun i => i.elim0)).mpr
      (realize_sentence_empty axExt (LModel_models_axExt (M := M)))
  have hU_ex : realizeInM U σ_L_ex Fin.elim0 :=
    (hU_abs σ_L_ex (by intro p hp; simp [flist, hp]) Fin.elim0 (fun i => i.elim0)).mpr
      (realize_sentence_empty σ_L_ex (LModel_models_σ_L_ex (M := M)))
  have hU_veq : realizeInM U σ_VeqL Fin.elim0 :=
    (hU_abs σ_VeqL (by intro p hp; simp [flist, hp]) Fin.elim0 (fun i => i.elim0)).mpr
      (realize_sentence_empty σ_VeqL (LModel_models_σ_VeqL (M := M)))
  have hU_succ : realizeInM U σ_succ Fin.elim0 :=
    (hU_abs σ_succ (by intro p hp; simp [flist, hp]) Fin.elim0 (fun i => i.elim0)).mpr
      (realize_sentence_empty σ_succ (LModel_models_σ_succ (M := M)))
  obtain ⟨S1, hS1a, hS1c, hS1s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in axExt
  obtain ⟨S2, hS2a, hS2c, hS2s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_L_ex
  obtain ⟨S3, hS3a, hS3c, hS3s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_VeqL
  obtain ⟨S4, hS4a, hS4c, hS4s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_succ
  obtain ⟨S5, hS5a, hS5c, hS5s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in isSingleValuedF
  obtain ⟨S6, hS6a, hS6c, hS6s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in isSurjF
  obtain ⟨S7, hS7a, hS7c, hS7s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in memOpairD
  obtain ⟨S8, hS8a, hS8c, hS8s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in isOrdinalD
  let constOp : LModel M → LModel M := fun c => singM (opairM (emptyM (LModel M)) c)
  have hconstOp_def : DefFn1 (LModel M) constOp :=
    DefFn1.comp (DefFn2.fix_left defFn2_opairM (emptyM (LModel M))) defFn1_singM
  have hfuns0 : funsM (emptyM (LModel M)) U = singM (emptyM (LModel M)) := extM fun s => by
    rw [mem_funsM, mem_singM]; constructor
    · intro hs; exact eq_emptyM_iff.mpr fun p hp => by
        rcases mem_prodM.mp (hs.1 p hp) with ⟨a, ha, _, _, _⟩; exact notMem_emptyM a ha
    · rintro rfl; exact ⟨fun _ hp => (notMem_emptyM _ hp).elim, fun a ha => (notMem_emptyM a ha).elim⟩
  have hconstOp_alg : ∀ c : LModel M, c ∈ₘ U →
      ∃ n : LModel M, n ∈ₘ ωN ∧ IsFuncM (constOp c) (funsM n U) U := fun c hcU =>
    ⟨emptyM (LModel M), mem_omegaM_zero, by
      rw [hfuns0]
      exact ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hcU⟩,
        fun x hx => ⟨c, hcU, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
          fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩⟩
  let constBase : LModel M := insertM ωN (insertM ω₁N ωN)
  have hconstBase_U : constBase ⊆ₘ U := fun z hz => by
    rcases mem_insertM.mp hz with rfl | hz1
    · exact hω_in_U
    · rcases mem_insertM.mp hz1 with rfl | hzω
      · exact hω₁_in_U
      · exact hωU z hzω
  let constOps : LModel M := imageM constBase hconstOp_def
  have hconstOps_alg : IsAlgOpsM U constOps := fun f hf => by
    rcases (mem_imageM hconstOp_def).mp hf with ⟨c, hc, rfl⟩
    exact hconstOp_alg c (hconstBase_U c hc)
  have hconstOps_cnt : CardLeM constOps ωN := by
    have hsing_le : ∀ a : LModel M, CardLeM (singM a) ωN := fun a => by
      let s := singM (opairM a (emptyM (LModel M)))
      have hs : IsFuncM s (singM a) ωN :=
        ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, mem_omegaM_zero⟩,
         fun x hx => ⟨emptyM (LModel M), mem_omegaM_zero, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
           fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
      exact ⟨s, hs, fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
    have hcb_eq : constBase = (singM ωN ∪ₘ singM ω₁N) ∪ₘ ωN := extM fun z => by
      simp [constBase, mem_insertM, mem_unionM, mem_singM, or_assoc]
    have hcb_cnt : CardLeM constBase ωN := by
      rw [hcb_eq]; exact cardLeM_union hω_inf (cardLeM_union hω_inf (hsing_le ωN) (hsing_le ω₁N)) (cardLeM_refl ωN)
    exact cardLeM_trans (cardLeM_imageM hconstOp_def) hcb_cnt
  let Ops : LModel M := (((((((S1 ∪ₘ S2) ∪ₘ S3) ∪ₘ S4) ∪ₘ S5) ∪ₘ S6) ∪ₘ S7) ∪ₘ S8) ∪ₘ constOps
  have halg_u : ∀ B₁ B₂ : LModel M, IsAlgOpsM U B₁ → IsAlgOpsM U B₂ → IsAlgOpsM U (B₁ ∪ₘ B₂) :=
    fun B₁ B₂ h1 h2 f hf => (mem_unionM.mp hf).elim (h1 f) (h2 f)
  have hOps_alg : IsAlgOpsM U Ops :=
    halg_u _ _ (halg_u _ _ (halg_u _ _ (halg_u _ _ (halg_u _ _ (halg_u _ _ (halg_u _ _ (halg_u _ _ hS1a hS2a) hS3a) hS4a) hS5a) hS6a) hS7a) hS8a) hconstOps_alg
  have hOps_cnt : CardLeM Ops ωN :=
    cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf
      (cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf hS1c hS2c) hS3c) hS4c) hS5c) hS6c) hS7c) hS8c) hconstOps_cnt
  have hconst_in : ∀ (A c : LModel M), c ∈ₘ constBase → c ∈ₘ hullM U Ops A := fun A c hc => by
    have hcop_mem : constOp c ∈ₘ Ops := mem_unionM.mpr (Or.inr ((mem_imageM hconstOp_def).mpr ⟨c, hc, rfl⟩))
    have h0fn : IsFuncM (emptyM (LModel M)) (emptyM (LModel M)) (hullM U Ops A) :=
      ⟨fun _ hp => (notMem_emptyM _ hp).elim, fun a ha => (notMem_emptyM a ha).elim⟩
    have h0dom : emptyM (LModel M) ∈ₘ domM (constOp c) := mem_domM.mpr ⟨c, mem_singM.mpr rfl⟩
    have hcfn : IsFuncM (constOp c) (singM (emptyM (LModel M))) U :=
      ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hconstBase_U c hc⟩,
       fun x hx => ⟨c, hconstBase_U c hc, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
         fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
    have hval : (constOp c ⬝ₘ emptyM (LModel M)) = c := appM_eq_of_mem hcfn (mem_singM.mpr rfl)
    rw [← hval]
    exact hullM_closed hOps_alg hcop_mem mem_omegaM_zero h0fn h0dom
  refine ⟨U, Ops, hU_tr, hlamU, hOps_alg, hOps_cnt,
    fun A n hn => hconst_in A n (mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr hn)))),
    fun A => hconst_in A ωN (mem_insertM.mpr (Or.inl rfl)),
    fun A => hconst_in A ω₁N (mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl)))),
    fun A => (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg axExt
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) axExt hS1s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_axExt,
    fun A => (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg σ_L_ex
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) σ_L_ex hS2s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_ex,
    fun A => (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg σ_VeqL
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) σ_VeqL hS3s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_veq,
    fun A => (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg σ_succ
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) σ_succ hS4s)
      Fin.elim0 (fun k => k.elim0)).mpr hU_succ,
    fun A xs hxs => tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg isSingleValuedF
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) isSingleValuedF hS5s) xs hxs,
    fun A xs hxs => tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg isSurjF
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) isSurjF hS6s) xs hxs,
    fun A xs hxs => tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg memOpairD
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) memOpairD hS7s) xs hxs,
    fun A xs hxs => tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg isOrdinalD
      (hasSkolemOpsFor_mono (by intro f hf; simp [Ops, mem_unionM, hf]) isOrdinalD hS8s) xs hxs⟩

/-- Sub-lemma 2 (Tail-Splitting Coloring): given `(U, Ops)` on a cardinal `lam ≥ ω₂` inside any
`N ⊨ ZFC`, there exists `c : countSubM lam → ω₂` such that if `c` omits `ξ₀ ∈ ω₂` on `[X]^{≤ω}`
for some `X ⊆ lam` of size `ω₂`, then there exists `X₀ ⊆ X` of size `ω₂` with `ξ₀ ∉ hullM U Ops X₀`. -/
private lemma tail_splitting_coloring {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {lam U Ops : N} (hlam_ord : IsOrdinalM lam) (hOps_alg : IsAlgOpsM U Ops)
    (hOps_cnt : CardLeM Ops (omegaM N)) :
    let ω₂N := succCardM (succCardM (omegaM N))
    ∃ c : N, IsFuncM c (countSubM lam) ω₂N ∧
      ∀ X ξ₀ : N, X ⊆ₘ lam → CardEqM X ω₂N → ξ₀ ∈ₘ ω₂N →
        (∀ s : N, s ∈ₘ countSubM lam → s ⊆ₘ X → (c ⬝ₘ s) ≠ ξ₀) →
        ∃ X₀ : N, X₀ ⊆ₘ X ∧ CardEqM X₀ ω₂N ∧ ¬ (ξ₀ ∈ₘ hullM U Ops X₀) := by
  let ωN : N := omegaM N
  let ω₁N : N := succCardM ωN
  let ω₂N : N := succCardM ω₁N
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁N := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ωN hω₁_spec.2.2.1⟩
  have hω₂_spec := succCardM_spec hω₁_inf.1
  have hω₂_inf : IsInfCardinalM ω₂N :=
    ⟨hω₂_spec.1, subM_trans hω₁_inf.2 (hω₂_spec.1.1.1 ω₁N hω₂_spec.2.2.1)⟩
  have hhit_def : Def2 N (fun f ξ => ∃ k : N, k ∈ₘ ωN ∧ (f ⬝ₘ k) = ξ) :=
    Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const ωN)).and
      ((Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM).iff_of_equiv fun _ => Iff.rfl))
  let surjSet : N → N := fun u =>
    sepM (funsM ωN ω₂N) (Def1.all_of_def2
      ((Def2.of_def1_right ((Def1.mem_const (hullM U Ops u)).and (Def1.mem_const ω₂N))).imp hhit_def))
  have hsurjSet_mem : ∀ u f : N, f ∈ₘ surjSet u ↔
      f ∈ₘ funsM ωN ω₂N ∧ ∀ ξ : N, ξ ∈ₘ hullM U Ops u → ξ ∈ₘ ω₂N →
        ∃ k : N, k ∈ₘ ωN ∧ (f ⬝ₘ k) = ξ := fun u f => by
    simp only [surjSet, mem_sepM]
    exact ⟨fun ⟨hf, h⟩ => ⟨hf, fun ξ a b => h ξ ⟨a, b⟩⟩, fun ⟨hf, h⟩ => ⟨hf, fun ξ ⟨a, b⟩ => h ξ a b⟩⟩
  have hsurjSet_def : DefFn1 N surjSet := by
    have hmem : Def2 N (fun u f => f ∈ₘ funsM ωN ω₂N ∧
        ∀ ξ : N, ξ ∈ₘ hullM U Ops u → ξ ∈ₘ ω₂N → ∃ k : N, k ∈ₘ ωN ∧ (f ⬝ₘ k) = ξ) := by
      have hξH : Def3 N (fun u _ ξ => ξ ∈ₘ hullM U Ops u) :=
        Def3.of_def2_02 ((Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_hullM hOps_alg)).and
          (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun u ξ =>
            ⟨fun ⟨H, hH, hξ⟩ => by dsimp only at hH; rwa [hH], fun h => ⟨hullM U Ops u, rfl, h⟩⟩)
      have hhit3 : Def3 N (fun _ f ξ => ∃ k : N, k ∈ₘ ωN ∧ (f ⬝ₘ k) = ξ) := Def3.of_def2_12 hhit_def
      exact ((Def2.of_def1_right (Def1.mem_const (funsM ωN ω₂N))).and
        (Def2.all_of_def3 ((hξH.and (Def3.of_def1_2 (Def1.mem_const ω₂N))).imp hhit3))).iff_of_equiv
        fun _ _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ξ a b => h2 ξ ⟨a, b⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ξ ⟨a, b⟩ => h2 ξ a b⟩⟩
    have hspec : Def2 N (fun u B => ∀ f : N, f ∈ₘ B ↔
        (f ∈ₘ funsM ωN ω₂N ∧ ∀ ξ : N, ξ ∈ₘ hullM U Ops u → ξ ∈ₘ ω₂N →
          ∃ k : N, k ∈ₘ ωN ∧ (f ⬝ₘ k) = ξ)) :=
      Def2.all_of_def3 ((Def3.of_def2_12 (Def2.swap Def2.mem)).iff (Def3.of_def2_02 hmem))
    exact hspec.iff_of_equiv fun u B =>
      ⟨fun h => extM fun f => (hsurjSet_mem u f).trans (h f).symm,
       fun h f => by rw [← h]; exact hsurjSet_mem u f⟩
  let Fam : N := imageM (countSubM lam) hsurjSet_def
  have hFam_ne : ∀ B : N, B ∈ₘ Fam → ∃ f : N, f ∈ₘ B := by
    intro B hB
    rcases (mem_imageM hsurjSet_def).mp hB with ⟨u, huC, rfl⟩
    have hH_cnt : CardLeM (hullM U Ops u) ωN :=
      cardLeM_hullM hω_inf hOps_alg hOps_cnt (mem_countSubM.mp huC).2
    let S := hullM U Ops u ∩ₘ ω₂N
    obtain ⟨g, hg_inj⟩ := cardLeM_trans (cardLeM_of_subM fun z hz => (mem_interM.mp hz).1) hH_cnt
    have h0_mem : emptyM N ∈ₘ ω₂N := hω₂_inf.2 _ mem_omegaM_zero
    let fFn : N → N := fun k =>
      open Classical in
      if h : ∃ ξ : N, ξ ∈ₘ S ∧ (g ⬝ₘ ξ) = k then Classical.choose h else emptyM N
    have hfFn_def : DefFn1 N fFn := by
      have hex_def : Def1 N (fun k => ∃ ξ : N, ξ ∈ₘ S ∧ (g ⬝ₘ ξ) = k) :=
        Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const S)).and (Def2.swap (DefFn2.fix_left defFn2_appM g)))
      have hrel : Def2 N (fun k y =>
          (y ∈ₘ S ∧ (g ⬝ₘ y) = k) ∨ (¬ (∃ ξ : N, ξ ∈ₘ S ∧ (g ⬝ₘ ξ) = k) ∧ y = emptyM N)) :=
        ((Def2.of_def1_right (Def1.mem_const S)).and (Def2.swap (DefFn2.fix_left defFn2_appM g))).or
          ((Def2.of_def1_left hex_def.not).and (Def2.of_def1_right (Def1.eq_const (emptyM N))))
      refine hrel.iff_of_equiv fun k y => ?_
      constructor
      · rintro (⟨hyS, hgy⟩ | ⟨hno, rfl⟩)
        · dsimp only [fFn]; rw [dite_eq_left_of_eq_true (eq_true ⟨y, hyS, hgy⟩)]
          have hc := Classical.choose_spec (show ∃ ξ : N, ξ ∈ₘ S ∧ (g ⬝ₘ ξ) = k from ⟨y, hyS, hgy⟩)
          exact hg_inj.2 _ hc.1 _ hyS (hc.2.trans hgy.symm)
        · dsimp only [fFn]; rw [dite_eq_right_of_eq_false (eq_false hno)]
      · intro h
        by_cases hex : ∃ ξ : N, ξ ∈ₘ S ∧ (g ⬝ₘ ξ) = k
        · left; rw [← h]; dsimp only [fFn]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
        · right; exact ⟨hex, by rw [← h]; dsimp only [fFn]; rw [dite_eq_right_of_eq_false (eq_false hex)]⟩
    have hfFn_mem : ∀ k : N, k ∈ₘ ωN → fFn k ∈ₘ ω₂N := fun k _ => by
      dsimp only [fFn]; split_ifs with h
      · exact (mem_interM.mp (Classical.choose_spec h).1).2
      · exact h0_mem
    let f : N := mkFuncM ωN hfFn_def
    have hf_fn : IsFuncM f ωN ω₂N := isFuncM_mkFuncM hfFn_def hfFn_mem
    refine ⟨f, (hsurjSet_mem u f).mpr ⟨mem_funsM.mpr hf_fn, fun ξ hξH hξω => ?_⟩⟩
    have hξS : ξ ∈ₘ S := mem_interM.mpr ⟨hξH, hξω⟩
    refine ⟨g ⬝ₘ ξ, appM_mem hg_inj.1 hξS, ?_⟩
    rw [appM_mkFuncM hfFn_def hfFn_mem (appM_mem hg_inj.1 hξS)]
    dsimp only [fFn]; rw [dite_eq_left_of_eq_true (eq_true ⟨ξ, hξS, rfl⟩)]
    have hc := Classical.choose_spec (show ∃ z : N, z ∈ₘ S ∧ (g ⬝ₘ z) = (g ⬝ₘ ξ) from ⟨ξ, hξS, rfl⟩)
    exact hg_inj.2 _ hc.1 _ hξS hc.2
  obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
  let cFn : N → N := fun s =>
    open Classical in
    if IsFiniteM (tailM s) then (ch ⬝ₘ surjSet (headM s)) ⬝ₘ cardM (tailM s) else emptyM N
  have hcFn_def : DefFn1 N cFn := by
    have hfin_s : Def1 N (fun s => IsFiniteM (tailM s)) := Def1.comp_fn defFn1_tailM def1_isFiniteM
    have hval_def : DefFn1 N (fun s => (ch ⬝ₘ surjSet (headM s)) ⬝ₘ cardM (tailM s)) :=
      defFn1_comp2 (DefFn1.comp (DefFn1.comp defFn1_headM hsurjSet_def) (DefFn2.fix_left defFn2_appM ch))
        (DefFn1.comp defFn1_tailM defFn1_cardM) defFn2_appM
    exact (((Def2.of_def1_left hfin_s).and hval_def).or
      ((Def2.of_def1_left hfin_s.not).and (Def2.of_def1_right (Def1.eq_const (emptyM N))))).iff_of_equiv
      fun s y => by dsimp only [cFn]; split_ifs with h <;> simp [h, eq_comm]
  have hcFn_mem : ∀ s : N, s ∈ₘ countSubM lam → cFn s ∈ₘ ω₂N := fun s hs => by
    dsimp only [cFn]; split_ifs with hfin
    · have hhead_C : headM s ∈ₘ countSubM lam := by
        rcases mem_countSubM.mp hs with ⟨hslam, hscnt⟩
        exact mem_countSubM.mpr ⟨fun z hz => hslam z (mem_sdiffM.mp hz).1,
          cardLeM_trans (cardLeM_of_subM fun z hz => (mem_sdiffM.mp hz).1) hscnt⟩
      have hf_fn : IsFuncM (ch ⬝ₘ surjSet (headM s)) ωN ω₂N :=
        mem_funsM.mp ((hsurjSet_mem (headM s) _).mp (hch_mem _ ((mem_imageM hsurjSet_def).mpr ⟨headM s, hhead_C, rfl⟩))).1
      obtain ⟨k, hkω, hbij⟩ := hfin
      have hcard_eq : cardM (tailM s) = k := by
        have h1 := cardM_eq_iff.mpr hbij
        rwa [cardM_eq_self (omegaM_mem_isCardinal hkω)] at h1
      rw [hcard_eq]; exact appM_mem hf_fn hkω
    · exact hω₂_inf.2 _ mem_omegaM_zero
  let c : N := mkFuncM (countSubM lam) hcFn_def
  refine ⟨c, isFuncM_mkFuncM hcFn_def hcFn_mem, fun X ξ₀ hXlam hXκ hξ₀ hno_hit => ?_⟩
  have hγ_def : Def1 N (fun β => CardEqM (X ∩ₘ β) ω₂N) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_interM X) (Def1.of_def2_right ω₂N def2_cardEqM)
  obtain ⟨γ, hγ_ord, hX₀_eq, hγ_min⟩ := ord_least hγ_def ⟨lam, hlam_ord, by
    have : X ∩ₘ lam = X := extM fun z => by rw [mem_interM]; exact ⟨fun h => h.1, fun hz => ⟨hz, hXlam z hz⟩⟩
    rw [this]; exact hXκ⟩
  let X₀ : N := X ∩ₘ γ
  have hX₀_sub_X : X₀ ⊆ₘ X := fun z hz => (mem_interM.mp hz).1
  have hX₀_sub_γ : X₀ ⊆ₘ γ := fun z hz => (mem_interM.mp hz).2
  have hX₀_sub_lam : X₀ ⊆ₘ lam := subM_trans hX₀_sub_X hXlam
  have hX₀_init_le : ∀ β : N, β ∈ₘ γ → CardLeM (X₀ ∩ₘ β) ω₁N := by
    intro β hβγ
    have hinter : X₀ ∩ₘ β = X ∩ₘ β := extM fun z => by
      simp only [X₀, mem_interM]
      exact ⟨fun ⟨⟨hx, _⟩, hb⟩ => ⟨hx, hb⟩, fun ⟨hx, hb⟩ => ⟨⟨hx, hγ_ord.1 β hβγ z hb⟩, hb⟩⟩
    rw [hinter]
    have hlt_ω₂ : CardLtM (X ∩ₘ β) ω₂N :=
      ⟨cardLeM_trans (cardLeM_of_subM fun z hz => (mem_interM.mp hz).1) (cardLeM_of_cardEqM hXκ), hγ_min β hβγ⟩
    have hc_lt : cardM (X ∩ₘ β) ∈ₘ ω₂N := by
      have h := cardM_lt_iff.mpr hlt_ω₂; rwa [cardM_eq_self hω₂_spec.1] at h
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (cardLeM_of_subM (hω₂_spec.2.2.2 _ hc_lt (cardM_isCardinal _)))
  have hγ_succ_mem : ∀ β : N, β ∈ₘ γ → succOrdM β ∈ₘ γ := by
    intro β hβγ
    rcases ord_trichotomy (isOrdinalM_succ (isOrdinalM_mem hγ_ord hβγ)) hγ_ord with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hX₀_split : X₀ ⊆ₘ (X₀ ∩ₘ β) ∪ₘ singM β := fun z hz => by
        rcases mem_succOrdM.mp (heq ▸ hX₀_sub_γ z hz) with rfl | hzβ
        · exact mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))
        · exact mem_unionM.mpr (Or.inl (mem_interM.mpr ⟨hz, hzβ⟩))
      have hsing_le : CardLeM (singM β) ω₁N := by
        let s := singM (opairM β (emptyM N))
        have hs : IsFuncM s (singM β) ω₁N :=
          ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hω₁_inf.2 _ mem_omegaM_zero⟩,
           fun x hx => ⟨emptyM N, hω₁_inf.2 _ mem_omegaM_zero, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
             fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
        exact ⟨s, hs, fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
      have h1 := cardM_le_iff.mpr (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hX₀_eq))
        (cardLeM_trans (cardLeM_of_subM hX₀_split) (cardLeM_union hω₁_inf (hX₀_init_le β hβγ) hsing_le)))
      rw [cardM_eq_self hω₂_spec.1, cardM_eq_self hω₁_spec.1] at h1
      exact mem_irreflM ω₁N (h1 ω₁N hω₂_spec.2.2.1)
    · exfalso
      rcases mem_succOrdM.mp hgt with h | h
      · exact mem_irreflM β (h ▸ hβγ)
      · exact mem_irreflM γ (hγ_ord.1 β hβγ γ h)
  have hX₀_unb : ∀ α : N, α ∈ₘ γ → ∃ x : N, x ∈ₘ X₀ ∧ α ∈ₘ x := by
    intro α hαγ
    by_contra hnone; push Not at hnone
    have hsub : X₀ ⊆ₘ X₀ ∩ₘ succOrdM α := fun x hx => by
      refine mem_interM.mpr ⟨hx, ?_⟩
      rcases ord_trichotomy (isOrdinalM_mem hγ_ord (hX₀_sub_γ x hx)) (isOrdinalM_mem hγ_ord hαγ) with hlt | heq | hgt
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
      · exact (hnone x hx hgt).elim
    have h1 := cardM_le_iff.mpr (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hX₀_eq))
      (cardLeM_trans (cardLeM_of_subM hsub) (hX₀_init_le (succOrdM α) (hγ_succ_mem α hαγ))))
    rw [cardM_eq_self hω₂_spec.1, cardM_eq_self hω₁_spec.1] at h1
    exact mem_irreflM ω₁N (h1 ω₁N hω₂_spec.2.2.1)
  have hcnt_bd : ∀ u : N, u ⊆ₘ X₀ → CardLeM u ωN → ∃ α : N, α ∈ₘ γ ∧ u ⊆ₘ α := by
    intro u huX₀ hucnt
    let su : N := sUnionM (imageM u defFn1_succOrdM)
    have hsu_sub_γ : su ⊆ₘ γ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨s, hs, hzs⟩
      rcases (mem_imageM defFn1_succOrdM).mp hs with ⟨x, hxu, rfl⟩
      exact hγ_ord.1 (succOrdM x) (hγ_succ_mem x (hX₀_sub_γ x (huX₀ x hxu))) z hzs
    have hsu_ord : IsOrdinalM su := by
      refine ⟨fun a ha b hba => ?_, fun a _ haa => mem_irreflM a haa,
        fun a _ b _ c hc hab hbc => hγ_ord.2.2.1 a (hsu_sub_γ a (by
          rcases mem_sUnionM.mp hc with ⟨s, hs, hcs⟩
          rcases (mem_imageM defFn1_succOrdM).mp hs with ⟨x, hxu, rfl⟩
          have hs_ord := isOrdinalM_succ (isOrdinalM_mem hγ_ord (hX₀_sub_γ x (huX₀ x hxu)))
          exact mem_sUnionM.mpr ⟨succOrdM x, hs, hs_ord.1 b (hs_ord.1 c hcs b hbc) a hab⟩))
          b (hγ_ord.1 c (hsu_sub_γ c hc) b hbc) c (hsu_sub_γ c hc) hab hbc,
        fun a ha b hb => ord_trichotomy (isOrdinalM_mem hγ_ord (hsu_sub_γ a ha)) (isOrdinalM_mem hγ_ord (hsu_sub_γ b hb))⟩
      rcases mem_sUnionM.mp ha with ⟨s, hs, has⟩
      rcases (mem_imageM defFn1_succOrdM).mp hs with ⟨x, hxu, rfl⟩
      exact mem_sUnionM.mpr ⟨succOrdM x, hs, (isOrdinalM_succ (isOrdinalM_mem hγ_ord (hX₀_sub_γ x (huX₀ x hxu)))).1 a has b hba⟩
    have hu_sub_su : u ⊆ₘ su := fun x hxu =>
      mem_sUnionM.mpr ⟨succOrdM x, (mem_imageM defFn1_succOrdM).mpr ⟨x, hxu, rfl⟩, mem_succOrdM.mpr (Or.inl rfl)⟩
    rcases ord_trichotomy hsu_ord hγ_ord with hlt | heq | hgt
    · exact ⟨su, hlt, hu_sub_su⟩
    · exfalso
      let cover : N := imageM u (DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_interM X₀))
      have hX₀_sub_cov : X₀ ⊆ₘ sUnionM cover := fun z hz => by
        rcases mem_sUnionM.mp (heq ▸ hX₀_sub_γ z hz) with ⟨s, hs, hzs⟩
        rcases (mem_imageM defFn1_succOrdM).mp hs with ⟨x, hxu, rfl⟩
        exact mem_sUnionM.mpr ⟨X₀ ∩ₘ succOrdM x, (mem_imageM _).mpr ⟨x, hxu, rfl⟩, mem_interM.mpr ⟨hz, hzs⟩⟩
      have hcov_le : CardLeM cover ω₁N :=
        cardLeM_trans (cardLeM_imageM _) (cardLeM_trans hucnt (cardLeM_of_subM hω₁_inf.2))
      have hX₀_le : CardLeM X₀ ω₁N :=
        cardLeM_trans (cardLeM_of_subM hX₀_sub_cov) (cardLeM_sUnion hω₁_inf hcov_le fun B hB => by
          rcases (mem_imageM _).mp hB with ⟨x, hxu, rfl⟩
          exact hX₀_init_le (succOrdM x) (hγ_succ_mem x (hX₀_sub_γ x (huX₀ x hxu))))
      have h1 := cardM_le_iff.mpr (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hX₀_eq)) hX₀_le)
      rw [cardM_eq_self hω₂_spec.1, cardM_eq_self hω₁_spec.1] at h1
      exact mem_irreflM ω₁N (h1 ω₁N hω₂_spec.2.2.1)
    · exfalso; exact mem_irreflM γ (hsu_sub_γ γ hgt)
  refine ⟨X₀, hX₀_sub_X, hX₀_eq, fun hξ₀_H => ?_⟩
  obtain ⟨u, hu_fin, hξ₀_u⟩ := hullM_finite_support hOps_alg hξ₀_H
  rcases mem_finSubM.mp hu_fin with ⟨hu_sub_inter, hu_isFin⟩
  have hu_sub_X₀ : u ⊆ₘ X₀ := fun z hz => (mem_interM.mp (hu_sub_inter z hz)).1
  have hu_cnt : CardLeM u ωN := by
    obtain ⟨k, hkω, hbij⟩ := hu_isFin
    exact cardLeM_trans (cardLeM_of_cardEqM hbij) (cardLeM_of_subM (omegaM_isOrdinal.1 k hkω))
  obtain ⟨α₁, hα₁γ, hu_bd⟩ := hcnt_bd u hu_sub_X₀ hu_cnt
  obtain ⟨fw, hfw_fn, hfw_gt, hfw_mono⟩ := exists_strictMono_seq hγ_ord hX₀_sub_γ hX₀_unb hα₁γ
  let w : N := ranM fw
  have hw_sub_X₀ : w ⊆ₘ X₀ := fun y hy => by
    rcases mem_ranM.mp hy with ⟨n, hn⟩
    have hnω : n ∈ₘ ωN := (opairM_mem_prodM.mp (hfw_fn.1 _ hn)).1
    rw [← appM_eq_of_mem hfw_fn hn]; exact appM_mem hfw_fn hnω
  have hw_cnt : CardLeM w ωN := by
    have hfw_w : IsFuncM fw ωN w :=
      ⟨fun p hp => by
        rcases mem_prodM.mp (hfw_fn.1 p hp) with ⟨n, hn, y, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hn, mem_ranM.mpr ⟨n, hp⟩⟩,
       fun n hn => ⟨fw ⬝ₘ n, mem_ranM.mpr ⟨n, opairM_appM_mem hfw_fn hn⟩, opairM_appM_mem hfw_fn hn,
         fun y hy => (appM_eq_of_mem hfw_fn hy).symm⟩⟩
    exact cardLeM_of_surj hfw_w fun y hy => by
      rcases mem_ranM.mp hy with ⟨n, hn⟩
      exact ⟨n, (opairM_mem_prodM.mp (hfw_fn.1 _ hn)).1, appM_eq_of_mem hfw_fn hn⟩
  let u' : N := u ∪ₘ w
  have hu'_sub_X₀ : u' ⊆ₘ X₀ := fun z hz => (mem_unionM.mp hz).elim (hu_sub_X₀ z) (hw_sub_X₀ z)
  have hu'_cnt : CardLeM u' ωN := cardLeM_union hω_inf hu_cnt hw_cnt
  have hu'_C : u' ∈ₘ countSubM lam := mem_countSubM.mpr ⟨subM_trans hu'_sub_X₀ hX₀_sub_lam, hu'_cnt⟩
  have hξ₀_u' : ξ₀ ∈ₘ hullM U Ops u' := hullM_mono (fun z hz => mem_unionM.mpr (Or.inl hz)) _ hξ₀_u
  have hf_spec := (hsurjSet_mem u' _).mp (hch_mem _ ((mem_imageM hsurjSet_def).mpr ⟨u', hu'_C, rfl⟩))
  obtain ⟨k, hkω, hfk⟩ := hf_spec.2 ξ₀ hξ₀_u' hξ₀
  obtain ⟨α₂, hα₂γ, hu'_bd⟩ := hcnt_bd u' hu'_sub_X₀ hu'_cnt
  obtain ⟨ft, hft_fn, hft_gt, hft_mono⟩ := exists_strictMono_seq hγ_ord hX₀_sub_γ hX₀_unb hα₂γ
  let t : N := funcImgM ft k
  have ht_sub_X₀ : t ⊆ₘ X₀ := fun y hy => by
    rcases mem_funcImgM.mp hy with ⟨j, hjk, rfl⟩
    exact appM_mem hft_fn (omegaM_isOrdinal.1 k hkω j hjk)
  have ht_eq_k : CardEqM t k := by
    let r := mkFuncM k (DefFn2.fix_left defFn2_appM ft)
    have hr_fn : IsFuncM r k t := isFuncM_mkFuncM _ fun j hj => mem_funcImgM.mpr ⟨j, hj, rfl⟩
    have hr_bij : IsBijM r k t :=
      ⟨⟨hr_fn, fun i hi j hj heq => by
          rw [appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hi,
              appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hj] at heq
          have hiω := omegaM_isOrdinal.1 k hkω i hi
          have hjω := omegaM_isOrdinal.1 k hkω j hj
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hiω) (isOrdinalM_mem omegaM_isOrdinal hjω) with hlt | he | hgt
          · exact (mem_irreflM _ (heq ▸ hft_mono i j hiω hjω hlt)).elim
          · exact he
          · exact (mem_irreflM _ (heq.symm ▸ hft_mono j i hjω hiω hgt)).elim⟩,
       fun y hy => by
          rcases mem_funcImgM.mp hy with ⟨j, hjk, rfl⟩
          exact ⟨j, hjk, appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hjk⟩⟩
    exact cardEqM_symm ⟨r, hr_bij⟩
  have ht_fin : IsFiniteM t := ⟨k, hkω, ht_eq_k⟩
  have ht_cnt : CardLeM t ωN :=
    cardLeM_trans (cardLeM_of_cardEqM ht_eq_k) (cardLeM_of_subM (omegaM_isOrdinal.1 k hkω))
  let s : N := u' ∪ₘ t
  have hs_sub_X : s ⊆ₘ X := fun z hz => hX₀_sub_X z ((mem_unionM.mp hz).elim (hu'_sub_X₀ z) (ht_sub_X₀ z))
  have hs_C : s ∈ₘ countSubM lam :=
    mem_countSubM.mpr ⟨subM_trans hs_sub_X hXlam, cardLeM_union hω_inf hu'_cnt ht_cnt⟩
  have htail_eq : tailM s = t := extM fun z => by
    rw [mem_tailM]
    constructor
    · rintro ⟨hzs, hup_fin⟩
      rcases mem_unionM.mp hzs with hzu' | hzt
      · exfalso
        rcases mem_unionM.mp hzu' with hzu | hzw
        · have hsub_up : w ⊆ₘ upperM s z := fun y hy => by
            rcases mem_ranM.mp hy with ⟨n, hn⟩
            have hnω : n ∈ₘ ωN := (opairM_mem_prodM.mp (hfw_fn.1 _ hn)).1
            have hy_eq : y = (fw ⬝ₘ n) := (appM_eq_of_mem hfw_fn hn).symm
            refine mem_upperM.mpr ⟨mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hy))), ?_⟩
            rw [hy_eq]
            exact (isOrdinalM_mem hγ_ord (hX₀_sub_γ _ (appM_mem hfw_fn hnω))).1 _ (hfw_gt n hnω) _ (hu_bd z hzu)
          have hω_le_w : CardLeM ωN w :=
            ⟨fw, ⟨fun p hp => by
              rcases mem_prodM.mp (hfw_fn.1 p hp) with ⟨n, hn, y, _, rfl⟩
              exact opairM_mem_prodM.mpr ⟨hn, mem_ranM.mpr ⟨n, hp⟩⟩,
              fun n hn => ⟨fw ⬝ₘ n, mem_ranM.mpr ⟨n, opairM_appM_mem hfw_fn hn⟩, opairM_appM_mem hfw_fn hn,
                fun y hy => (appM_eq_of_mem hfw_fn hy).symm⟩⟩,
              fun i hi j hj heq => by
                rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hi) (isOrdinalM_mem omegaM_isOrdinal hj) with hlt | he | hgt
                · exact (mem_irreflM _ (heq ▸ hfw_mono i j hi hj hlt)).elim
                · exact he
                · exact (mem_irreflM _ (heq.symm ▸ hfw_mono j i hj hi hgt)).elim⟩
          obtain ⟨m, hmω, hbij⟩ := hup_fin
          have h1 := cardM_le_iff.mpr (cardLeM_trans (cardLeM_trans hω_le_w (cardLeM_of_subM hsub_up)) (cardLeM_of_cardEqM hbij))
          rw [cardM_eq_self omegaM_isCardinal, cardM_eq_self (omegaM_mem_isCardinal hmω)] at h1
          exact mem_irreflM m (h1 m hmω)
        · rcases mem_ranM.mp hzw with ⟨n₀, hn₀⟩
          have hn₀ω : n₀ ∈ₘ ωN := (opairM_mem_prodM.mp (hfw_fn.1 _ hn₀)).1
          have hz_eq : z = (fw ⬝ₘ n₀) := (appM_eq_of_mem hfw_fn hn₀).symm
          let shFn : N → N := fun m => fw ⬝ₘ addM (succOrdM n₀) m
          have hsh_def : DefFn1 N shFn :=
            DefFn1.comp (DefFn2.fix_left defFn2_addM (succOrdM n₀)) (DefFn2.fix_left defFn2_appM fw)
          have hsh_mem : ∀ m : N, m ∈ₘ ωN → shFn m ∈ₘ upperM s z := fun m hm => by
            have hidx_ω : addM (succOrdM n₀) m ∈ₘ ωN := addM_mem_omegaM (mem_omegaM_succ hn₀ω) hm
            have hlt : n₀ ∈ₘ addM (succOrdM n₀) m :=
              (addM_le_right (mem_omegaM_succ hn₀ω) hm) n₀ (mem_succOrdM.mpr (Or.inl rfl))
            refine mem_upperM.mpr ⟨mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr
              (mem_ranM.mpr ⟨_, opairM_appM_mem hfw_fn hidx_ω⟩)))), ?_⟩
            rw [hz_eq]; exact hfw_mono n₀ (addM (succOrdM n₀) m) hn₀ω hidx_ω hlt
          let gsh := mkFuncM ωN hsh_def
          have hgsh_inj : IsInjM gsh ωN (upperM s z) :=
            ⟨isFuncM_mkFuncM hsh_def hsh_mem, fun m₁ hm₁ m₂ hm₂ heq => by
              rw [appM_mkFuncM hsh_def hsh_mem hm₁, appM_mkFuncM hsh_def hsh_mem hm₂] at heq
              dsimp only [shFn] at heq
              have h1ω := addM_mem_omegaM (mem_omegaM_succ hn₀ω) hm₁
              have h2ω := addM_mem_omegaM (mem_omegaM_succ hn₀ω) hm₂
              have heq_add : addM (succOrdM n₀) m₁ = addM (succOrdM n₀) m₂ := by
                rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h1ω) (isOrdinalM_mem omegaM_isOrdinal h2ω) with hlt | he | hgt
                · exact (mem_irreflM _ (heq ▸ hfw_mono _ _ h1ω h2ω hlt)).elim
                · exact he
                · exact (mem_irreflM _ (heq.symm ▸ hfw_mono _ _ h2ω h1ω hgt)).elim
              exact addM_cancel_left (mem_omegaM_succ hn₀ω) hm₁ hm₂ heq_add⟩
          obtain ⟨m, hmω, hbij⟩ := hup_fin
          have h1 := cardM_le_iff.mpr (cardLeM_trans ⟨gsh, hgsh_inj⟩ (cardLeM_of_cardEqM hbij))
          rw [cardM_eq_self omegaM_isCardinal, cardM_eq_self (omegaM_mem_isCardinal hmω)] at h1
          exact mem_irreflM m (h1 m hmω)
      · exact hzt
    · intro hzt
      refine ⟨mem_unionM.mpr (Or.inr hzt), isFiniteM_of_subM ?_ ht_fin⟩
      intro y hy
      rcases mem_upperM.mp hy with ⟨hys, hzy⟩
      rcases mem_unionM.mp hys with hyu' | hyt
      · exfalso
        rcases mem_funcImgM.mp hzt with ⟨j, hjk, rfl⟩
        have hjω := omegaM_isOrdinal.1 k hkω j hjk
        have hyz := (isOrdinalM_mem hγ_ord (hX₀_sub_γ _ (appM_mem hft_fn hjω))).1 _ (hft_gt j hjω) _ (hu'_bd y hyu')
        exact mem_irreflM y ((isOrdinalM_mem hγ_ord (hX₀_sub_γ y (hu'_sub_X₀ y hyu'))).1 _ hzy _ hyz)
      · exact hyt
  have hhead_eq : headM s = u' := extM fun z => by
    simp only [headM, mem_sdiffM, htail_eq, s, mem_unionM]
    constructor
    · rintro ⟨hzu' | hzt, hnt⟩
      · exact hzu'
      · exact (hnt hzt).elim
    · intro hzu'
      refine ⟨Or.inl hzu', fun hzt => ?_⟩
      rcases mem_funcImgM.mp hzt with ⟨j, hjk, rfl⟩
      have hjω := omegaM_isOrdinal.1 k hkω j hjk
      exact mem_irreflM α₂ ((isOrdinalM_mem hγ_ord hα₂γ).1 _ (hu'_bd _ hzu') _ (hft_gt j hjω))
  have hcard_tail : cardM (tailM s) = k := by
    rw [htail_eq]
    have h1 := cardM_eq_iff.mpr ht_eq_k
    rwa [cardM_eq_self (omegaM_mem_isCardinal hkω)] at h1
  have hcs : (c ⬝ₘ s) = ξ₀ := by
    rw [appM_mkFuncM hcFn_def hcFn_mem hs_C]
    dsimp only [cFn]
    split_ifs with h
    · rw [hhead_eq, hcard_tail, hfk]
    · exact (h (htail_eq ▸ ht_fin)).elim
  exact hno_hit s hs_C hs_sub_X hcs

/-- Sub-lemma 3 (Unified Surjection-Collapse Contradiction): inside `LModel M`, no elementary hull
`H = hullM U Ops X₀` of size `≥ ω₂` containing `ω ∪ {ω, ω₁}` can omit an element `ξ₀ ∈ ω₂`. -/
private lemma unified_surj_collapse_contra {U Ops X₀ ξ₀ : LModel M}
    (hU_tr : IsTransitiveM U) (hX₀_sub_U : X₀ ⊆ₘ U)
    (hX₀_eq : CardEqM X₀ (succCardM (succCardM (omegaM (LModel M)))))
    (hξ₀ : ξ₀ ∈ₘ succCardM (succCardM (omegaM (LModel M))))
    (hξ₀_not_H : ¬ (ξ₀ ∈ₘ hullM U Ops X₀))
    (hω_sub_H : omegaM (LModel M) ⊆ₘ hullM U Ops X₀)
    (hω_in_H : omegaM (LModel M) ∈ₘ hullM U Ops X₀)
    (hω₁_in_H : succCardM (omegaM (LModel M)) ∈ₘ hullM U Ops X₀)
    (hH_axExt : realizeInM (hullM U Ops X₀) axExt Fin.elim0)
    (hH_ex : realizeInM (hullM U Ops X₀) σ_L_ex Fin.elim0)
    (hH_veq : realizeInM (hullM U Ops X₀) σ_VeqL Fin.elim0)
    (hH_succ : realizeInM (hullM U Ops X₀) σ_succ Fin.elim0)
    (hTV_sv : ∀ xs : Fin 1 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops X₀) →
      (realizeInM (hullM U Ops X₀) isSingleValuedF xs ↔ realizeInM U isSingleValuedF xs))
    (hTV_surj : ∀ xs : Fin 3 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops X₀) →
      (realizeInM (hullM U Ops X₀) isSurjF xs ↔ realizeInM U isSurjF xs))
    (hTV_memOp : ∀ xs : Fin 3 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops X₀) →
      (realizeInM (hullM U Ops X₀) memOpairD xs ↔ realizeInM U memOpairD xs))
    (hTV_ord : ∀ xs : Fin 1 → LModel M, (∀ i, xs i ∈ₘ hullM U Ops X₀) →
      (realizeInM (hullM U Ops X₀) isOrdinalD xs ↔ realizeInM U isOrdinalD xs)) : False := by
  let ωN : LModel M := omegaM (LModel M)
  let ω₁N : LModel M := succCardM ωN
  let ω₂N : LModel M := succCardM ω₁N
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁N := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ωN hω₁_spec.2.2.1⟩
  have hω₂_spec := succCardM_spec hω₁_inf.1
  let H : LModel M := hullM U Ops X₀
  have hH_ext : IsExtensionalM H := fun x hx y hy hxy => by
    have hax := hH_axExt
    rw [axExt, realizeInM, realizeInP] at hax
    have h1 := hax x hx; rw [realizeInP] at h1
    have h2 := h1 y hy; rw [realizeInP, realizeInP_inf] at h2
    have hsub1 : realizeInP (fun z => z ∈ₘ H) (subF z1 z0) (Fin.snoc (Fin.snoc Fin.elim0 x) y) := by
      simp only [subF, ballF, realizeInP, z0, z1]; intro z hz hzx; exact (hxy z hz).mp hzx
    have hsub2 : realizeInP (fun z => z ∈ₘ H) (subF z0 z1) (Fin.snoc (Fin.snoc Fin.elim0 x) y) := by
      simp only [subF, ballF, realizeInP, z0, z1]; intro z hz hzy; exact (hxy z hz).mpr hzy
    simpa only [eqF, Term.bdEqual, realizeInP, z0, z1, termVarIdx, Fin.snoc_last, Fin.snoc_castSucc] using h2 ⟨hsub1, hsub2⟩
  obtain ⟨T, hcol⟩ := collapseMapM_spec hH_ext
  set π := collapseMapM H
  have h0vec : (fun k : Fin 0 => π ⬝ₘ (Fin.elim0 k : LModel M)) = Fin.elim0 := funext fun k => k.elim0
  have hT_ex : realizeInM T σ_L_ex Fin.elim0 := by
    rw [← h0vec]; exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_L_ex Fin.elim0 (fun k => k.elim0)).mp hH_ex
  have hT_veq : realizeInM T σ_VeqL Fin.elim0 := by
    rw [← h0vec]; exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_VeqL Fin.elim0 (fun k => k.elim0)).mp hH_veq
  have hT_succ : realizeInM T σ_succ Fin.elim0 := by
    rw [← h0vec]; exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_succ Fin.elim0 (fun k => k.elim0)).mp hH_succ
  obtain ⟨hα_ord, _, hTeq, _⟩ := condensation_L (M := LModel M) hcol.1 hT_ex hT_veq hT_succ
  set α : LModel M := sepM T def1_isOrdinalM
  have hω₂_sub_α : ω₂N ⊆ₘ α := by
    rcases ord_trichotomy hα_ord hω₂_spec.1.1 with hlt | heq | hgt
    · exfalso
      have hc := cardM_isCardinal α
      have hc_lt : cardM α ∈ₘ ω₂N := by
        rcases ord_trichotomy hc.1 hα_ord with h | h | h
        · exact hω₂_spec.1.1.1 α hlt _ h
        · rwa [h]
        · exact (hc.2 α h (cardEqM_symm (cardM_cardEq α))).elim
      have hα_le_ω₁ : CardLeM α ω₁N :=
        cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq α)))
          (cardLeM_of_subM (hω₂_spec.2.2.2 _ hc_lt hc))
      have hX₀_sub_H : X₀ ⊆ₘ H := fun z hz => subM_hullM z (mem_interM.mpr ⟨hz, hX₀_sub_U z hz⟩)
      have hω₂_le_ω₁ : CardLeM ω₂N ω₁N :=
        cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hX₀_eq))
          (cardLeM_trans (cardLeM_of_subM hX₀_sub_H)
            (cardLeM_trans (cardLeM_of_cardEqM ⟨π, hcol.2.1⟩) (hTeq ▸ cardLeM_L_M hω₁_inf hα_ord hα_le_ω₁)))
      have h1 := cardM_le_iff.mpr hω₂_le_ω₁
      rw [cardM_eq_self hω₂_spec.1, cardM_eq_self hω₁_spec.1] at h1
      exact mem_irreflM ω₁N (h1 ω₁N hω₂_spec.2.2.1)
    · rw [heq]; exact subM_refl _
    · exact hα_ord.1 ω₂N hgt
  -- Take `μ = min (ω₂N \ H)`.
  have hμ_def : Def1 (LModel M) (fun x => x ∈ₘ ω₂N ∧ ¬ (x ∈ₘ H)) :=
    (Def1.mem_const ω₂N).and (Def1.mem_const H).not
  obtain ⟨μ, hμ_ord, ⟨hμ_ω₂, hμ_not_H⟩, hμ_min⟩ := ord_least hμ_def
    ⟨ξ₀, isOrdinalM_mem hω₂_spec.1.1 hξ₀, hξ₀, hξ₀_not_H⟩
  have hμ_sub_H : μ ⊆ₘ H := fun ξ hξμ => by
    by_contra hnotH
    exact hμ_min ξ hξμ ⟨hω₂_spec.1.1.1 μ hμ_ω₂ ξ hξμ, hnotH⟩
  have hπ_fix_μ : ∀ ξ : LModel M, ξ ∈ₘ μ → (π ⬝ₘ ξ) = ξ := by
    have hP : Def1 (LModel M) (fun ξ => ξ ∈ₘ μ → (π ⬝ₘ ξ) = ξ) :=
      (Def1.mem_const μ).imp (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM π) Def2.eq)
    intro ξ hξμ
    refine ord_ind hP (fun α _ ih hαμ => ?_) ξ (isOrdinalM_mem hμ_ord hξμ) hξμ
    refine extM fun y => ?_
    rw [isCollapseM_mem_app hcol (hμ_sub_H α hαμ)]
    constructor
    · rintro ⟨b, _, hbα, rfl⟩; rwa [ih b hbα (hμ_ord.1 α hαμ b hbα)]
    · intro hyα; have hyμ := hμ_ord.1 α hαμ y hyα; exact ⟨y, hμ_sub_H y hyμ, hyα, ih y hyα hyμ⟩
  let j : LModel M := invFuncM π T
  have hj_bij : IsBijM j T H := isBijM_invFuncM hcol.2.1
  have hj_iso : ∀ x y : LModel M, x ∈ₘ T → y ∈ₘ T → (x ∈ₘ y ↔ (j ⬝ₘ x) ∈ₘ (j ⬝ₘ y)) := by
    intro x y hx hy
    have h1 := hcol.2.2 (j ⬝ₘ x) (appM_mem hj_bij.1.1 hx) (j ⬝ₘ y) (appM_mem hj_bij.1.1 hy)
    rw [appM_invFuncM_right hcol.2.1 hx, appM_invFuncM_right hcol.2.1 hy] at h1
    exact h1.symm
  have hj_fix_μ : ∀ ξ : LModel M, ξ ∈ₘ μ → (j ⬝ₘ ξ) = ξ := fun ξ hξμ => by
    have h1 := appM_invFuncM_left hcol.2.1 (hμ_sub_H ξ hξμ)
    rwa [hπ_fix_μ ξ hξμ] at h1
  have hμ_in_T : μ ∈ₘ T := ((mem_sepM def1_isOrdinalM).mp (hω₂_sub_α μ hμ_ω₂)).1
  have hjμ_in_H : (j ⬝ₘ μ) ∈ₘ H := appM_mem hj_bij.1.1 hμ_in_T
  have hμ_lt_jμ : μ ∈ₘ (j ⬝ₘ μ) := by
    have hjμ_ord : IsOrdinalM (j ⬝ₘ μ) := by
      have hT_ord : realizeInM T isOrdinalD ![μ] := by
        rw [realizeInM, isDelta0_isOrdinalD.abs (fun z => z ∈ₘ T) (fun x y hx hy => hcol.1 x hx y hy)
          ![μ] (fun k => by match k with | ⟨0, _⟩ => exact hμ_in_T)]
        exact (realize_isOrdinalD μ).mpr hμ_ord
      have hH_ord : realizeInM H isOrdinalD ![j ⬝ₘ μ] := by
        have h := (realizeInM_iso hj_bij hj_iso isOrdinalD ![μ]
          (fun k => by match k with | ⟨0, _⟩ => exact hμ_in_T)).mp hT_ord
        convert h using 1; funext k; match k with | ⟨0, _⟩ => rfl
      have hU_ord : realizeInM U isOrdinalD ![j ⬝ₘ μ] :=
        (hTV_ord ![j ⬝ₘ μ] (fun k => by match k with | ⟨0, _⟩ => exact hjμ_in_H)).mp hH_ord
      rw [realizeInM, isDelta0_isOrdinalD.abs (fun z => z ∈ₘ U) (fun x y hx hy => hU_tr x hx y hy)
        ![j ⬝ₘ μ] (fun k => by match k with | ⟨0, _⟩ => exact hullM_sub_U _ hjμ_in_H)] at hU_ord
      exact (realize_isOrdinalD (j ⬝ₘ μ)).mp hU_ord
    rcases ord_trichotomy hμ_ord hjμ_ord with hlt | heq | hgt
    · exact hlt
    · exact (hμ_not_H (heq ▸ hjμ_in_H)).elim
    · exfalso
      have heq := hj_bij.1.2 (j ⬝ₘ μ) (hcol.1 μ hμ_in_T _ hgt) μ hμ_in_T (hj_fix_μ (j ⬝ₘ μ) hgt)
      exact hμ_not_H (heq ▸ hjμ_in_H)
  have hω_lt_μ : ωN ∈ₘ μ := by
    rcases ord_trichotomy omegaM_isOrdinal hμ_ord with hlt | heq | hgt
    · exact hlt
    · exact (hμ_not_H (heq ▸ hω_in_H)).elim
    · exact (hμ_not_H (hω_sub_H μ hgt)).elim
  -- Build surjection `g : δ ↠ μ` with `δ ∈ μ` and `g ∈ T` in both cases (`μ < ω₁` or `ω₁ < μ < ω₂`).
  have hmk_surj : ∀ (δ : LModel M), IsInfCardinalM δ → δ ∈ₘ μ → μ ∈ₘ succCardM δ →
      succCardM δ ⊆ₘ α → ∃ g : LModel M, IsFuncM g δ μ ∧
        (∀ y : LModel M, y ∈ₘ μ → ∃ x : LModel M, x ∈ₘ δ ∧ (g ⬝ₘ x) = y) ∧ g ∈ₘ T := by
    intro δ hδ_inf hδμ hμ_lt hδs_sub
    have hδs := succCardM_spec hδ_inf.1
    have hμ_le : CardLeM μ δ := by
      have hc := cardM_isCardinal μ
      have hc_lt : cardM μ ∈ₘ succCardM δ := by
        rcases ord_trichotomy hc.1 hμ_ord with h | h | h
        · exact hδs.1.1.1 μ hμ_lt _ h
        · rwa [h]
        · exact (hc.2 μ h (cardEqM_symm (cardM_cardEq μ))).elim
      exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ)))
        (cardLeM_of_subM (hδs.2.2.2 _ hc_lt hc))
    obtain ⟨e, he_inj⟩ := hμ_le
    have h0μ : emptyM (LModel M) ∈ₘ μ := hμ_ord.1 ωN hω_lt_μ _ mem_omegaM_zero
    let gFn : LModel M → LModel M := fun n =>
      open Classical in
      if h : ∃ y : LModel M, y ∈ₘ μ ∧ (e ⬝ₘ y) = n then Classical.choose h else emptyM (LModel M)
    have hgFn_def : DefFn1 (LModel M) gFn := by
      have hex_def : Def1 (LModel M) (fun n => ∃ y : LModel M, y ∈ₘ μ ∧ (e ⬝ₘ y) = n) :=
        Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const μ)).and (Def2.swap (DefFn2.fix_left defFn2_appM e)))
      have hrel : Def2 (LModel M) (fun n y =>
          (y ∈ₘ μ ∧ (e ⬝ₘ y) = n) ∨ (¬ (∃ z : LModel M, z ∈ₘ μ ∧ (e ⬝ₘ z) = n) ∧ y = emptyM (LModel M))) :=
        ((Def2.of_def1_right (Def1.mem_const μ)).and (Def2.swap (DefFn2.fix_left defFn2_appM e))).or
          ((Def2.of_def1_left hex_def.not).and (Def2.of_def1_right (Def1.eq_const (emptyM (LModel M)))))
      refine hrel.iff_of_equiv fun n y => ?_
      constructor
      · rintro (⟨hyμ, hey⟩ | ⟨hno, rfl⟩)
        · dsimp only [gFn]; rw [dite_eq_left_of_eq_true (eq_true ⟨y, hyμ, hey⟩)]
          have hc := Classical.choose_spec (show ∃ z : LModel M, z ∈ₘ μ ∧ (e ⬝ₘ z) = n from ⟨y, hyμ, hey⟩)
          exact he_inj.2 _ hc.1 _ hyμ (hc.2.trans hey.symm)
        · dsimp only [gFn]; rw [dite_eq_right_of_eq_false (eq_false hno)]
      · intro h
        by_cases hex : ∃ z : LModel M, z ∈ₘ μ ∧ (e ⬝ₘ z) = n
        · left; rw [← h]; dsimp only [gFn]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
        · right; exact ⟨hex, by rw [← h]; dsimp only [gFn]; rw [dite_eq_right_of_eq_false (eq_false hex)]⟩
    have hgFn_mem : ∀ n : LModel M, n ∈ₘ δ → gFn n ∈ₘ μ := fun n _ => by
      dsimp only [gFn]; split_ifs with h; exact (Classical.choose_spec h).1; exact h0μ
    let g := mkFuncM δ hgFn_def
    have hg_fn : IsFuncM g δ μ := isFuncM_mkFuncM hgFn_def hgFn_mem
    have hg_in_T : g ∈ₘ T := by
      rw [hTeq]
      exact L_M_mono hδs.1.1 hα_ord hδs_sub g (surj_mem_L_succ hδ_inf hμ_ord hδμ hμ_lt hg_fn)
    refine ⟨g, hg_fn, fun y hyμ => ⟨e ⬝ₘ y, appM_mem he_inj.1 hyμ, ?_⟩, hg_in_T⟩
    rw [appM_mkFuncM hgFn_def hgFn_mem (appM_mem he_inj.1 hyμ)]
    dsimp only [gFn]; rw [dite_eq_left_of_eq_true (eq_true ⟨y, hyμ, rfl⟩)]
    have hc := Classical.choose_spec (show ∃ z : LModel M, z ∈ₘ μ ∧ (e ⬝ₘ z) = (e ⬝ₘ y) from ⟨y, hyμ, rfl⟩)
    exact he_inj.2 _ hc.1 _ hyμ hc.2
  have hδ_g : ∃ δ g : LModel M, δ ∈ₘ μ ∧ IsFuncM g δ μ ∧
      (∀ y : LModel M, y ∈ₘ μ → ∃ x : LModel M, x ∈ₘ δ ∧ (g ⬝ₘ x) = y) ∧ g ∈ₘ T := by
    rcases ord_trichotomy hμ_ord hω₁_spec.1.1 with hlt | heq | hgt
    · obtain ⟨g, hg1, hg2, hg3⟩ := hmk_surj ωN hω_inf hω_lt_μ hlt
        (subM_trans (hω₂_spec.1.1.1 ω₁N hω₂_spec.2.2.1) hω₂_sub_α)
      exact ⟨ωN, g, hω_lt_μ, hg1, hg2, hg3⟩
    · exact (hμ_not_H (heq ▸ hω₁_in_H)).elim
    · obtain ⟨g, hg1, hg2, hg3⟩ := hmk_surj ω₁N hω₁_inf hgt hμ_ω₂ hω₂_sub_α
      exact ⟨ω₁N, g, hgt, hg1, hg2, hg3⟩
  obtain ⟨δ, g, hδμ, hg_fn, hg_surj, hgT⟩ := hδ_g
  have hδT : δ ∈ₘ T := hcol.1 μ hμ_in_T δ hδμ
  have hT_surj : realizeInM T isSurjF ![g, δ, μ] :=
    (realizeInM_isSurjF hcol.1 hgT hδT hμ_in_T).mpr fun y hyμ => by
      obtain ⟨x, hxδ, hgx⟩ := hg_surj y hyμ
      exact ⟨x, hxδ, hgx ▸ opairM_appM_mem hg_fn hxδ⟩
  have hT_sv : realizeInM T isSingleValuedF ![g] :=
    (realizeInM_isSingleValuedF hcol.1 hgT).mpr fun x y₁ y₂ _ _ _ h1 h2 =>
      (appM_eq_of_mem hg_fn h1).symm.trans (appM_eq_of_mem hg_fn h2)
  have hjδ : (j ⬝ₘ δ) = δ := hj_fix_μ δ hδμ
  have hH_surj : realizeInM H isSurjF ![j ⬝ₘ g, δ, j ⬝ₘ μ] := by
    have h := (realizeInM_iso hj_bij hj_iso isSurjF ![g, δ, μ]
      (fun k => by match k with | ⟨0, _⟩ => exact hgT | ⟨1, _⟩ => exact hδT | ⟨2, _⟩ => exact hμ_in_T)).mp hT_surj
    convert h using 1; funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact hjδ.symm | ⟨2, _⟩ => rfl
  have hH_sv : realizeInM H isSingleValuedF ![j ⬝ₘ g] := by
    have h := (realizeInM_iso hj_bij hj_iso isSingleValuedF ![g]
      (fun k => by match k with | ⟨0, _⟩ => exact hgT)).mp hT_sv
    convert h using 1; funext k; match k with | ⟨0, _⟩ => rfl
  have hU_surj : realizeInM U isSurjF ![j ⬝ₘ g, δ, j ⬝ₘ μ] :=
    (hTV_surj ![j ⬝ₘ g, δ, j ⬝ₘ μ] (fun k => by match k with
      | ⟨0, _⟩ => exact appM_mem hj_bij.1.1 hgT | ⟨1, _⟩ => exact hμ_sub_H δ hδμ | ⟨2, _⟩ => exact hjμ_in_H)).mp hH_surj
  have hU_sv : realizeInM U isSingleValuedF ![j ⬝ₘ g] :=
    (hTV_sv ![j ⬝ₘ g] (fun k => by match k with | ⟨0, _⟩ => exact appM_mem hj_bij.1.1 hgT)).mp hH_sv
  have hjgU : (j ⬝ₘ g) ∈ₘ U := hullM_sub_U _ (appM_mem hj_bij.1.1 hgT)
  have hδU : δ ∈ₘ U := hullM_sub_U _ (hμ_sub_H δ hδμ)
  have hjμU : (j ⬝ₘ μ) ∈ₘ U := hullM_sub_U _ hjμ_in_H
  obtain ⟨x, hxδ, hpair_μ⟩ := (realizeInM_isSurjF hU_tr hjgU hδU hjμU).mp hU_surj μ hμ_lt_jμ
  have hxμ : x ∈ₘ μ := hμ_ord.1 δ hδμ x hxδ
  have hyμ : (g ⬝ₘ x) ∈ₘ μ := appM_mem hg_fn hxδ
  have hxT : x ∈ₘ T := hcol.1 μ hμ_in_T x hxμ
  have hyT : (g ⬝ₘ x) ∈ₘ T := hcol.1 μ hμ_in_T _ hyμ
  have hT_mem : realizeInM T memOpairD ![g, x, g ⬝ₘ x] := by
    rw [realizeInM, isDelta0_memOpairD.abs (fun z => z ∈ₘ T) (fun a b ha hb => hcol.1 a ha b hb)
      ![g, x, g ⬝ₘ x] (fun k => by match k with | ⟨0, _⟩ => exact hgT | ⟨1, _⟩ => exact hxT | ⟨2, _⟩ => exact hyT)]
    exact (realize_memOpairD g x (g ⬝ₘ x)).mpr (opairM_appM_mem hg_fn hxδ)
  have hH_mem : realizeInM H memOpairD ![j ⬝ₘ g, x, g ⬝ₘ x] := by
    have h := (realizeInM_iso hj_bij hj_iso memOpairD ![g, x, g ⬝ₘ x]
      (fun k => by match k with | ⟨0, _⟩ => exact hgT | ⟨1, _⟩ => exact hxT | ⟨2, _⟩ => exact hyT)).mp hT_mem
    convert h using 1; funext k; match k with
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj_fix_μ x hxμ).symm | ⟨2, _⟩ => exact (hj_fix_μ _ hyμ).symm
  have hU_mem : realizeInM U memOpairD ![j ⬝ₘ g, x, g ⬝ₘ x] :=
    (hTV_memOp ![j ⬝ₘ g, x, g ⬝ₘ x] (fun k => by match k with
      | ⟨0, _⟩ => exact appM_mem hj_bij.1.1 hgT | ⟨1, _⟩ => exact hμ_sub_H x hxμ | ⟨2, _⟩ => exact hμ_sub_H _ hyμ)).mp hH_mem
  have hpair_y : opairM x (g ⬝ₘ x) ∈ₘ (j ⬝ₘ g) := by
    rw [realizeInM, isDelta0_memOpairD.abs (fun z => z ∈ₘ U) (fun a b ha hb => hU_tr a ha b hb)
      ![j ⬝ₘ g, x, g ⬝ₘ x] (fun k => by match k with
        | ⟨0, _⟩ => exact hjgU | ⟨1, _⟩ => exact hullM_sub_U _ (hμ_sub_H x hxμ)
        | ⟨2, _⟩ => exact hullM_sub_U _ (hμ_sub_H _ hyμ))] at hU_mem
    exact (realize_memOpairD (j ⬝ₘ g) x (g ⬝ₘ x)).mp hU_mem
  have heq_yμ : (g ⬝ₘ x) = μ :=
    (realizeInM_isSingleValuedF hU_tr hjgU).mp hU_sv x (g ⬝ₘ x) μ
      (hullM_sub_U _ (hμ_sub_H x hxμ)) (hullM_sub_U _ (hμ_sub_H _ hyμ)) (hU_tr _ hjμU _ hμ_lt_jμ)
      hpair_y hpair_μ
  exact mem_irreflM μ (heq_yμ ▸ hyμ)

/-- **Direction 1 Core**: inside `LModel M`, `E598OnM lam` holds for every infinite cardinal `lam ≥ ω₂`. -/
private lemma LModel_E598OnM_cardinal {lam : LModel M}
    (hlam_card : IsInfCardinalM lam) (hω₂_le : succCardM (succCardM (omegaM (LModel M))) ⊆ₘ lam) :
    E598OnM lam := by
  have hκ_eq : kappa598M (LModel M) = succCardM (succCardM (omegaM (LModel M))) :=
    LModel_kappa598M_eq (M := M)
  obtain ⟨U, Ops, hU_tr, hlamU, hOps_alg, hOps_cnt,
    hω_sub, hω_in, hω₁_in, hH_ext, hH_ex, hH_veq, hH_succ,
    hTV_sv, hTV_surj, hTV_memOp, hTV_ord⟩ := exists_E598_ops_in_L (M := M) hω₂_le
  obtain ⟨c, hc_fn, hc_prop⟩ := tail_splitting_coloring hlam_card.1.1 hOps_alg hOps_cnt
  refine ⟨c, hκ_eq ▸ hc_fn, fun X hXlam hXκ ξ₀ hξ₀ => ?_⟩
  rw [hκ_eq] at hXκ hξ₀
  by_contra hno
  push Not at hno
  obtain ⟨X₀, hX₀_X, hX₀_eq, hξ₀_not_H⟩ := hc_prop X ξ₀ hXlam hXκ hξ₀ hno
  exact unified_surj_collapse_contra hU_tr (subM_trans (subM_trans hX₀_X hXlam) hlamU)
    hX₀_eq hξ₀ hξ₀_not_H (hω_sub X₀) (hω_in X₀) (hω₁_in X₀)
    (hH_ext X₀) (hH_ex X₀) (hH_veq X₀) (hH_succ X₀)
    (hTV_sv X₀) (hTV_surj X₀) (hTV_memOp X₀) (hTV_ord X₀)

/-- **Direction 1**: Gödel's constructible universe `LModel M` satisfies `E598_sentence`! -/
theorem LModel_models_E598 : LModel M ⊨ E598_sentence := by
  rw [models_E598_iff]
  intro m hm_inf
  let κ : LModel M := kappa598M (LModel M)
  have hκ_eq : κ = succCardM (succCardM (omegaM (LModel M))) := LModel_kappa598M_eq (M := M)
  let c : LModel M := cardM m
  have hc_card : IsCardinalM c := cardM_isCardinal m
  have hc_inf : IsInfCardinalM c := by
    refine ⟨hc_card, ?_⟩
    rcases ord_trichotomy omegaM_isOrdinal hc_card.1 with hlt | heq | hgt
    · exact hc_card.1.1 _ hlt
    · rw [heq]; exact subM_refl _
    · exfalso; exact hm_inf ⟨c, hgt, cardEqM_symm (cardM_cardEq m)⟩
  rcases ord_trichotomy hc_card.1 (kappa598M_isInfCardinal (M := LModel M)).1.1 with hlt | heq | hgt
  · have hcard_lt : CardLtM m κ := by
      have h1 : cardM m ∈ₘ cardM κ := by
        rw [cardM_eq_self (kappa598M_isInfCardinal (M := LModel M)).1]; exact hlt
      exact cardM_lt_iff.mp h1
    exact E598OnM_of_cardLtM hcard_lt
  · have hsub : succCardM (succCardM (omegaM (LModel M))) ⊆ₘ c := by
      rw [← hκ_eq]; change kappa598M (LModel M) ⊆ₘ c; rw [← heq]; exact subM_refl _
    exact E598OnM_of_cardEqM (cardM_cardEq m) (LModel_E598OnM_cardinal hc_inf hsub)
  · have hsub : succCardM (succCardM (omegaM (LModel M))) ⊆ₘ c := by
      rw [← hκ_eq]; exact hc_card.1.1 κ hgt
    exact E598OnM_of_cardEqM (cardM_cardEq m) (LModel_E598OnM_cardinal hc_inf hsub)

end E598InL

/-! ### 5. Main Theorems: Positive Relative Consistency & Unconditional Unrefutability -/

/-- **Positive Relative Consistency (Direction 1)**:
`Con(ZFC) → Con(ZFC + E598_sentence)` via Gödel's constructible universe `L`. -/
theorem erdos598_consistent_pos : Consistent ZFC → Consistent (insert E598_sentence ZFC) := by
  rintro ⟨M⟩
  have : Nonempty (LModel M) := ⟨⟨emptyM M, InL_empty⟩⟩
  have : LModel M ⊨ ZFC := LModel_models_ZFC
  have : LModel M ⊨ insert E598_sentence ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact LModel_models_E598 (M := M)
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert E598_sentence ZFC) (LModel M)

/-- **Unconditional Unrefutability (Direction 1)**:
`ZFC` does not prove `∼ E598_sentence` (unconditional, using `ZFC_consistent` from `ZFSet`). -/
theorem erdos598_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E598_sentence) := by
  rw [models_iff_not_consistent]
  intro hnot
  obtain ⟨M⟩ := erdos598_consistent_pos ZFC_consistent
  have hZ : M ⊨ ZFC := Theory.Model.mono (inferInstance : M ⊨ insert E598_sentence ZFC) (Set.subset_insert _ _)
  have hE : M ⊨ E598_sentence := Theory.realize_sentence_of_mem (insert E598_sentence ZFC) (Set.mem_insert _ _)
  have hnn : M ⊨ (∼ E598_sentence).not := fun h => h hE
  have hmod : M ⊨ insert (∼ E598_sentence).not ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact hnn
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact hnot (consistent_of_model (insert (∼ E598_sentence).not ZFC) M)

end Constructible
end Erdos598
