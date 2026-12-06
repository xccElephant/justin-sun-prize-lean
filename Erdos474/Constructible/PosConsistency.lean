/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Constructible.Condensation
public import Erdos474.Faithfulness
public import Erdos474.Model.Erdos474M

/-!
# Direction 1: Positive Relative Consistency (`LModel M ⊨ ZFC + CH + E474`)

Proves `LModel_models_CH` via Gödel's Condensation Lemma (`condensation_L`), Levy reflection
(`levy_reflection_L`), and Mostowski collapse (`collapseMapM_spec`), then applies internalized
Erdős (1954) / `[EHR65]` Theorem 17 (`ch_implies_E474M`) to conclude:
- `LModel_models_E474 : LModel M ⊨ E474_sentence`,
- `erdos474_consistent_pos : Consistent ZFC → Consistent (insert E474_sentence ZFC)`,
- `erdos474_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E474_sentence)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474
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

/-- **Direction 1**: Gödel's constructible universe `LModel M` models `E474_sentence`. -/
theorem LModel_models_E474 : LModel M ⊨ E474_sentence :=
  models_E474_iff.mpr (ch_implies_E474M (LModel_models_CH (M := M)))

end CHInL

/-! ### 4. Main Theorems: Positive Relative Consistency & Unrefutability -/

/-- **Direction 1 (Positive Relative Consistency)**: `Con(ZFC) → Con(ZFC + E474_sentence)`
(witnessed by Gödel's constructible universe `LModel M ⊨ ZFC + CH + E474`). -/
theorem erdos474_consistent_pos : Consistent ZFC → Consistent (insert E474_sentence ZFC) := by
  rintro ⟨M⟩
  have : Nonempty (LModel M) := ⟨⟨emptyM M, InL_empty⟩⟩
  have : LModel M ⊨ ZFC := LModel_models_ZFC
  have : LModel M ⊨ insert E474_sentence ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact LModel_models_E474 (M := M)
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert E474_sentence ZFC) (LModel M)

/-- **Direction 1 (Unconditional Unrefutability)**: `ZFC` does not refute `E474_sentence`. -/
theorem erdos474_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E474_sentence) := by
  rw [models_iff_not_consistent]
  intro hnot
  obtain ⟨M⟩ := erdos474_consistent_pos ZFC_consistent
  have hZ : M ⊨ ZFC := Theory.Model.mono (inferInstance : M ⊨ insert E474_sentence ZFC) (Set.subset_insert _ _)
  have hE : M ⊨ E474_sentence := Theory.realize_sentence_of_mem (insert E474_sentence ZFC) (Set.mem_insert _ _)
  have hnn : M ⊨ (∼ E474_sentence).not := fun h => h hE
  have hmod : M ⊨ insert (∼ E474_sentence).not ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact hnn
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact hnot (consistent_of_model (insert (∼ E474_sentence).not ZFC) M)

end Constructible
end Erdos474
