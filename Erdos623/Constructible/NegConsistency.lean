/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Faithfulness
public import Erdos623.Constructible.Condensation

/-!
# Koepke (1984) Theorem 2.1 in `L`: Unprovability & Relative Consistency of `¬ E623`

Working directly inside Gödel's constructible universe `LModel M` (which satisfies `ZFC` by
`LModel_models_ZFC`), we combine `koepke_lemma_1_1` (`M4`), `tarski_vaught_hull`,
`mostowski_collapse`, Lévy reflection (`levy_reflection_L`), and Gödel's Condensation Lemma
(`condensation_L`) to prove:

1. `LModel_not_models_E623 : ¬ (LModel M ⊨ E623_sentence)` (Koepke 1984, Theorem 2.1 in `L`).
2. `erdos623_consistent_neg : Consistent ZFC → Consistent (insert (∼ E623_sentence) ZFC)`.
3. `erdos623_not_provable : ¬ (ZFC ⊨ᵇ E623_sentence)` (unconditional via `ZFC_consistent`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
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

lemma def3_isCollapseM : Def3 M (IsCollapseM (M := M)) := by
  have htr : Def3 M (fun _ T _ => IsTransitiveM T) := Def3.of_def1_1 def1_isTransitiveM
  have hbij : Def3 M (fun X T π => IsBijM π X T) :=
    (Definable.of_boundedFormula (M := M) (isBijF (n := 3) 2 0 1)).iff_of_equiv fun xs =>
      realize_isBijF_iff (n := 3) 2 0 1 Empty.elim xs
  have hiso : Def3 M (fun X _ π => ∀ a b : M, a ∈ₘ X → b ∈ₘ X → (a ∈ₘ b ↔ (π ⬝ₘ a) ∈ₘ (π ⬝ₘ b))) := by
    have happ_mem : Definable M (fun xs : Fin 5 → M => (xs 2 ⬝ₘ xs 3) ∈ₘ (xs 2 ⬝ₘ xs 4)) := by
      have h7 : Definable M (fun ys : Fin 7 → M => (ys 2 ⬝ₘ ys 3) = ys 5 ∧ (ys 2 ⬝ₘ ys 4) = ys 6 ∧ ys 5 ∈ₘ ys 6) :=
        (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := (![2, 3, 5] : Fin 3 → Fin 7)) defFn2_appM)).and
        ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := (![2, 4, 6] : Fin 3 → Fin 7)) defFn2_appM)).and
         (Definable.mem 5 6))
      have h6 : Definable M (fun ys : Fin 6 → M => ∃ v, (ys 2 ⬝ₘ ys 3) = ys 5 ∧ (ys 2 ⬝ₘ ys 4) = v ∧ ys 5 ∈ₘ v) :=
        (Definable.ex h7).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h6).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨u, v, hu, hv, huv⟩ => hu.symm ▸ hv.symm ▸ huv, fun h => ⟨xs 2 ⬝ₘ xs 3, xs 2 ⬝ₘ xs 4, rfl, rfl, h⟩⟩
    have h5 : Definable M (fun xs : Fin 5 → M => (xs 3 ∈ₘ xs 0 ∧ xs 4 ∈ₘ xs 0) → (xs 3 ∈ₘ xs 4 ↔ (xs 2 ⬝ₘ xs 3) ∈ₘ (xs 2 ⬝ₘ xs 4))) :=
      ((Definable.mem 3 0).and (Definable.mem 4 0)).imp ((Definable.mem 3 4).iff happ_mem)
    have h4 : Definable M (fun xs : Fin 4 → M => ∀ b : M, xs 3 ∈ₘ xs 0 → b ∈ₘ xs 0 → (xs 3 ∈ₘ b ↔ (xs 2 ⬝ₘ xs 3) ∈ₘ (xs 2 ⬝ₘ b))) :=
      (Definable.all h5).iff_of_equiv fun xs => by
        simp only [Fin.snoc]; exact ⟨fun h b h1 h2 => h b ⟨h1, h2⟩, fun h b ⟨h1, h2⟩ => h b h1 h2⟩
    exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact (htr.and (hbij.and hiso)).iff_of_equiv fun X T π =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a ha b hb => h3 a b ha hb⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a b ha hb => h3 a ha b hb⟩⟩

lemma defFn1_collapseMapM : DefFn1 M (collapseMapM (M := M)) := by
  have hext : Def1 M (IsExtensionalM (M := M)) := by
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 → (xs 3 ∈ₘ xs 1 ↔ xs 3 ∈ₘ xs 2)) :=
      (Definable.mem 3 0).imp ((Definable.mem 3 1).iff (Definable.mem 3 2))
    have h3 : Def3 M (fun X a b => (a ∈ₘ X ∧ b ∈ₘ X ∧ ∀ z, z ∈ₘ X → (z ∈ₘ a ↔ z ∈ₘ b)) → a = b) :=
      ((Definable.mem 1 0).and ((Definable.mem 2 0).and ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))).imp
        (Definable.eq 1 2)
    exact Def1.all_of_def2 ((Def2.all_of_def3 h3).iff_of_equiv fun X a =>
      ⟨fun h ha b hb hz => h b ⟨ha, hb, hz⟩, fun h b ⟨ha, hb, hz⟩ => h ha b hb hz⟩)
  have hcol : Def2 M (fun X π => ∃ T : M, IsCollapseM X T π) :=
    Def2.ex_of_def3 (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) def3_isCollapseM))
  refine (((Def2.of_def1_left hext).and hcol).or
    ((Def2.of_def1_left hext.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun X π => ?_
  by_cases hX : IsExtensionalM X
  · simp only [eq_true hX, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨T, hT⟩
      obtain ⟨T₀, hT₀⟩ := collapseMapM_spec hX
      exact (mostowski_collapse_unique hT₀ hT).1
    · rintro rfl; exact collapseMapM_spec hX
  · simp only [eq_false hX, false_and, not_false_eq_true, true_and, false_or, collapseMapM, ↓reduceDIte, eq_comm]

/-- A Mostowski collapse maps every ordinal in `X` to an ordinal! -/
lemma isOrdinalM_collapse_app {X T π α : M} (hcol : IsCollapseM X T π)
    (hαX : α ∈ₘ X) (hα : IsOrdinalM α) : IsOrdinalM (π ⬝ₘ α) := by
  have hP : Def1 M (fun β => β ∈ₘ X → IsOrdinalM (π ⬝ₘ β)) :=
    (Def1.mem_const X).imp (Def1.comp_fn (DefFn2.fix_left defFn2_appM π) def1_isOrdinalM)
  refine ord_ind hP (fun β hβ ih hβX => ?_) α hα hαX
  refine ⟨fun u hu v hv => ?_, fun u hu huu => mem_irreflM u huu,
    fun u hu v hv w hw huv hvw => ?_, fun u hu v hv => ?_⟩
  · rcases (isCollapseM_mem_app hcol hβX).mp hu with ⟨b, hbX, hbβ, rfl⟩
    have hu_ord : IsOrdinalM (π ⬝ₘ b) := ih b hbβ hbX
    rcases (isCollapseM_mem_app hcol hbX).mp hv with ⟨c, hcX, hcb, rfl⟩
    exact (isCollapseM_mem_app hcol hβX).mpr ⟨c, hcX, hβ.1 b hbβ c hcb, rfl⟩
  · rcases (isCollapseM_mem_app hcol hβX).mp hu with ⟨a, haX, haβ, rfl⟩
    rcases (isCollapseM_mem_app hcol hβX).mp hv with ⟨b, hbX, hbβ, rfl⟩
    rcases (isCollapseM_mem_app hcol hβX).mp hw with ⟨c, hcX, hcβ, rfl⟩
    exact (hcol.2.2 a haX c hcX).mp
      (hβ.2.2.1 a haβ b hbβ c hcβ ((hcol.2.2 a haX b hbX).mpr huv) ((hcol.2.2 b hbX c hcX).mpr hvw))
  · rcases (isCollapseM_mem_app hcol hβX).mp hu with ⟨a, haX, haβ, rfl⟩
    rcases (isCollapseM_mem_app hcol hβX).mp hv with ⟨b, hbX, hbβ, rfl⟩
    rcases hβ.2.2.2 a haβ b hbβ with h1 | rfl | h3
    · exact Or.inl ((hcol.2.2 a haX b hbX).mp h1)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((hcol.2.2 b hbX a haX).mp h3))

/-- Every `LtL`-preserving function `f : L_M γ₁ → L_M γ₀` satisfies `z = f ⬝ₘ z ∨ LtL z (f ⬝ₘ z)`
for all `z ∈ₘ L_M γ₁` (no downward movement in `<_L`)! -/
lemma ltL_embedding_le {γ₁ γ₀ f : M} (hγ₁ : IsOrdinalM γ₁) (hγ₀ : IsOrdinalM γ₀)
    (hf_fn : IsFuncM f (L_M γ₁) (L_M γ₀))
    (hf_lt : ∀ a : M, a ∈ₘ L_M γ₁ → ∀ b : M, b ∈ₘ L_M γ₁ → (LtL a b ↔ LtL (f ⬝ₘ a) (f ⬝ₘ b)))
    {z : M} (hz : z ∈ₘ L_M γ₁) : z = (f ⬝ₘ z) ∨ LtL z (f ⬝ₘ z) := by
  have hmax : ∃ α : M, IsOrdinalM α ∧ L_M γ₁ ⊆ₘ L_M α ∧ L_M γ₀ ⊆ₘ L_M α := by
    rcases ord_trichotomy hγ₁ hγ₀ with hlt | rfl | hgt
    · exact ⟨γ₀, hγ₀, L_M_mono hγ₁ hγ₀ (hγ₀.1 γ₁ hlt), subM_refl _⟩
    · exact ⟨γ₁, hγ₁, subM_refl _, subM_refl _⟩
    · exact ⟨γ₁, hγ₁, subM_refl _, L_M_mono hγ₀ hγ₁ (hγ₁.1 γ₀ hgt)⟩
  rcases hmax with ⟨α, hα, hsub1, hsub0⟩
  have hS_def : Def1 M (fun a => opairM (f ⬝ₘ a) a ∈ₘ woL_M α) :=
    Def1.comp_fn (DefFn1.comp2 (DefFn2.fix_left defFn2_appM f) (Def2.eq (M := M)) defFn2_opairM)
      (Def1.mem_const (woL_M α))
  set S := sepM (L_M γ₁) hS_def
  by_contra hnot
  have hfz_lt : LtL (f ⬝ₘ z) z := by
    have hfzL : InL (f ⬝ₘ z) := ⟨γ₀, hγ₀, appM_mem hf_fn hz⟩
    have hzL : InL z := ⟨γ₁, hγ₁, hz⟩
    rcases ltL_trichotomy hzL hfzL with h1 | h2 | h3
    · exact (hnot (Or.inr h1)).elim
    · exact (hnot (Or.inl h2)).elim
    · exact h3
  have hzS : z ∈ₘ S := (mem_sepM hS_def).mpr ⟨hz, (ltL_iff_woL_M hα (hsub0 _ (appM_mem hf_fn hz)) (hsub1 _ hz)).mp hfz_lt⟩
  obtain ⟨m, hmS, hmin⟩ := (woL_M_isWellOrder hγ₁).2.2.2.2 S (fun a ha => ((mem_sepM hS_def).mp ha).1) ⟨z, hzS⟩
  have hm1 : m ∈ₘ L_M γ₁ := ((mem_sepM hS_def).mp hmS).1
  have hfm_lt_m : LtL (f ⬝ₘ m) m := ⟨α, hα, ((mem_sepM hS_def).mp hmS).2⟩
  -- Since `L_M γ₁` is an initial segment of `(InL, LtL)`, `f ⬝ₘ m ∈ₘ L_M γ₁`!
  have hfm1 : (f ⬝ₘ m) ∈ₘ L_M γ₁ := ltL_initial_seg hγ₁ hm1 ⟨γ₀, hγ₀, appM_mem hf_fn hm1⟩ hfm_lt_m
  -- Apply `hf_lt` to `LtL (f ⬝ₘ m) m`:
  have hffm_lt_fm : LtL (f ⬝ₘ (f ⬝ₘ m)) (f ⬝ₘ m) := (hf_lt _ hfm1 _ hm1).mp hfm_lt_m
  have hfmS : (f ⬝ₘ m) ∈ₘ S :=
    (mem_sepM hS_def).mpr ⟨hfm1, (ltL_iff_woL_M hα (hsub0 _ (appM_mem hf_fn hfm1)) (hsub1 _ hfm1)).mp hffm_lt_fm⟩
  rcases hmin (f ⬝ₘ m) hfmS with heq | hlt
  · rw [heq] at hfm_lt_m; exact ltL_irrefl m hfm_lt_m
  · exact ltL_irrefl m (ltL_trans ⟨γ₁, hγ₁, hlt⟩ hfm_lt_m)

end CollapseAndOrder

/-! ### 3. Koepke (1984) Theorem 2.1 Inside `LModel M` -/

/-- Auxiliary closed formula expressing single-valuedness of `f` (var `0`):
`∀ a b₁ b₂, (a, b₁) ∈ f ∧ (a, b₂) ∈ f → b₁ = b₂`. -/
def isSingleValuedF : L_ZFC.BoundedFormula Empty 1 :=
  ∀' (∀' (∀' ((relabelVars ![0, 1, 2] memOpairD ⊓ relabelVars ![0, 1, 3] memOpairD) ⟹ eqF 2 3)))

private lemma hasSkolemOpsFor_mono {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {U R : N} {d₀ : N} {hWO : IsWellOrderM U R} {Ops₁ Ops₂ : N} (hsub : Ops₁ ⊆ₘ Ops₂) :
    ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
      HasSkolemOpsFor d₀ hWO Ops₁ φ → HasSkolemOpsFor d₀ hWO Ops₂ φ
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

section KoepkeInL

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

/-- Reflection lemma in `LModel M`: produces a reflected level `U = L_M θ` and canonical
well-order `RU = woL_M θ` containing `alephOmegaM`, `omegaM`, and `alephSeqM`, and reflecting
all 7 formulas used in Koepke (1984) Theorem 2.1. -/
private lemma exists_reflected_L_level :
    ∃ U RU : LModel M,
      IsWellOrderM U RU ∧
      IsTransitiveM U ∧
      alephOmegaM (LModel M) ⊆ₘ U ∧
      omegaM (LModel M) ⊆ₘ U ∧
      alephSeqM (LModel M) ∈ₘ U ∧
      realizeInM U axExt Fin.elim0 ∧
      realizeInM U σ_L_ex Fin.elim0 ∧
      realizeInM U σ_VeqL Fin.elim0 ∧
      realizeInM U σ_succ Fin.elim0 ∧
      realizeInM U isSingleValuedF ![alephSeqM (LModel M)] ∧
      (∀ a b : LModel M, a ∈ₘ U → b ∈ₘ U → (realizeInM U ltLF ![a, b] ↔ LtL a.1 b.1)) := by
  let eN : LModel M := alephSeqM (LModel M)
  let κN : LModel M := alephOmegaM (LModel M)
  let ωN : LModel M := omegaM (LModel M)
  let flist : List (Σ n : ℕ, L_ZFC.BoundedFormula Empty (n + 1)) :=
    allSubformulas axExt ++ allSubformulas σ_L_ex ++ allSubformulas σ_VeqL ++
    allSubformulas σ_succ ++ allSubformulas ltLF ++ allSubformulas memOpairD ++
    allSubformulas isSingleValuedF
  have hord_max : ∀ a b : M, IsOrdinalM a → IsOrdinalM b →
      ∃ c : M, IsOrdinalM c ∧ a ⊆ₘ c ∧ b ⊆ₘ c := fun a b ha hb => by
    rcases ord_trichotomy ha hb with hlt | rfl | hgt
    · exact ⟨b, hb, hb.1 a hlt, subM_refl b⟩
    · exact ⟨a, ha, subM_refl a, subM_refl a⟩
    · exact ⟨a, ha, subM_refl a, ha.1 b hgt⟩
  obtain ⟨α₁, hα₁, he_le, hκ_le⟩ := hord_max (birthL eN.1) (birthL κN.1)
    (birthL_spec eN.2).1 (birthL_spec κN.2).1
  obtain ⟨α₀, hα₀, hα₁_le, hω_le⟩ := hord_max α₁ (birthL ωN.1) hα₁ (birthL_spec ωN.2).1
  obtain ⟨θ, hθ_lim, hα₀_lt, hrefl⟩ := levy_reflection_L flist hα₀
  have hθ_ord : IsOrdinalM θ := hθ_lim.1
  have he_in_Lθ : eN.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec eN.2).1 hθ_ord (subM_trans he_le (subM_trans hα₁_le (hθ_ord.1 α₀ hα₀_lt))) _ (birthL_spec eN.2).2
  have hκ_in_Lθ : κN.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec κN.2).1 hθ_ord (subM_trans hκ_le (subM_trans hα₁_le (hθ_ord.1 α₀ hα₀_lt))) _ (birthL_spec κN.2).2
  have hω_in_Lθ : ωN.1 ∈ₘ L_M θ :=
    L_M_mono (birthL_spec ωN.2).1 hθ_ord (subM_trans hω_le (hθ_ord.1 α₀ hα₀_lt)) _ (birthL_spec ωN.2).2
  let U : LModel M := ⟨L_M θ, ⟨succOrdM θ, isOrdinalM_succ hθ_ord, L_M_mem_succ hθ_ord⟩⟩
  let RU : LModel M := ⟨woL_M θ, InL_woL_M hθ_ord⟩
  have hWO_U : IsWellOrderM U RU := LModel_isWellOrderM (woL_M_isWellOrder hθ_ord)
  have hU_tr : IsTransitiveM U := (LModel_isTransitiveM_iff U).mpr (L_M_isTransitive hθ_ord)
  have hκU : κN ⊆ₘ U := hU_tr κN hκ_in_Lθ
  have hωU : ωN ⊆ₘ U := hU_tr ωN hω_in_Lθ
  have heU : eN ∈ₘ U := he_in_Lθ
  have hU_abs : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
      (∀ p ∈ allSubformulas φ, p ∈ flist) →
      ∀ xs : Fin n → LModel M, (∀ i, xs i ∈ₘ U) →
      (realizeInM U φ xs ↔ φ.Realize Empty.elim xs) := fun φ hsub xs hxs => by
    rw [realizeInM_LModel_iff U φ xs, hrefl φ hsub (fun i => (xs i).1) hxs,
        ← realize_LModel_eq_realizeInP φ xs]
  refine ⟨U, RU, hWO_U, hU_tr, hκU, hωU, heU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hU_abs axExt (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))))))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty axExt (LModel_models_axExt (M := M)))
  · exact (hU_abs σ_L_ex (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))))))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_L_ex (LModel_models_σ_L_ex (M := M)))
  · exact (hU_abs σ_VeqL (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hp)))))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_VeqL (LModel_models_σ_VeqL (M := M)))
  · exact (hU_abs σ_succ (fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hp))))
      Fin.elim0 (fun i => i.elim0)).mpr (realize_sentence_empty σ_succ (LModel_models_σ_succ (M := M)))
  · have hsub : ∀ p ∈ allSubformulas isSingleValuedF, p ∈ flist := fun p hp => List.mem_append_right _ hp
    rw [hU_abs isSingleValuedF hsub ![eN] (fun i => by match i with | ⟨0, _⟩ => exact heU)]
    simp only [isSingleValuedF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, realize_relabelVars, realize_eqF]
    intro a b1 b2 ⟨h1, h2⟩
    have h1' : opairM a b1 ∈ₘ eN := (realize_memOpairD (M := LModel M) eN a b1).mp (by
      convert h1 using 1; funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    have h2' : opairM a b2 ∈ₘ eN := (realize_memOpairD (M := LModel M) eN a b2).mp (by
      convert h2 using 1; funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    have he_fn := alephSeqM_isFunc (M := LModel M)
    exact (appM_eq_of_mem he_fn h1').symm.trans (appM_eq_of_mem he_fn h2')
  · intro a b ha hb
    have hsub : ∀ p ∈ allSubformulas ltLF, p ∈ flist := fun p hp =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
    rw [hU_abs ltLF hsub ![a, b] (fun i => by match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb)]
    exact LModel_realize_ltLF a b

/-- Setup lemma for Koepke (1984) Theorem 2.1 in `LModel M`:
produces a reflected level `U = L_M θ` and a countable algebra `Ops` on `U` whose hulls
are closed under `eN = alephSeqM`, all `k ∈ₘ ωN`, function application, and Tarski–Vaught
Skolem operations for `{axExt, σ_L_ex, σ_VeqL, σ_succ, ltLF, memOpairD, isSingleValuedF}`. -/
private lemma exists_koepke_setup_in_L :
    ∃ U Ops : LModel M,
      IsTransitiveM U ∧
      alephOmegaM (LModel M) ⊆ₘ U ∧
      omegaM (LModel M) ⊆ₘ U ∧
      alephSeqM (LModel M) ∈ₘ U ∧
      IsAlgOpsM U Ops ∧
      CardLeM Ops (omegaM (LModel M)) ∧
      realizeInM U axExt Fin.elim0 ∧
      realizeInM U σ_L_ex Fin.elim0 ∧
      realizeInM U σ_VeqL Fin.elim0 ∧
      realizeInM U σ_succ Fin.elim0 ∧
      realizeInM U isSingleValuedF ![alephSeqM (LModel M)] ∧
      (∀ a b : LModel M, a ∈ₘ U → b ∈ₘ U → (realizeInM U ltLF ![a, b] ↔ LtL a.1 b.1)) ∧
      (∀ A : LModel M, alephSeqM (LModel M) ∈ₘ hullM U Ops A) ∧
      (∀ A : LModel M, omegaM (LModel M) ⊆ₘ hullM U Ops A) ∧
      (∀ A k : LModel M, k ∈ₘ omegaM (LModel M) → (alephSeqM (LModel M) ⬝ₘ k) ∈ₘ hullM U Ops A) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) axExt Fin.elim0 ↔ realizeInM U axExt Fin.elim0) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) σ_L_ex Fin.elim0 ↔ realizeInM U σ_L_ex Fin.elim0) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) σ_VeqL Fin.elim0 ↔ realizeInM U σ_VeqL Fin.elim0) ∧
      (∀ A : LModel M, realizeInM (hullM U Ops A) σ_succ Fin.elim0 ↔ realizeInM U σ_succ Fin.elim0) ∧
      (∀ A : LModel M, ∀ xs : Fin 2 → LModel M, (∀ k, xs k ∈ₘ hullM U Ops A) →
        (realizeInM (hullM U Ops A) ltLF xs ↔ realizeInM U ltLF xs)) ∧
      (∀ A : LModel M, ∀ xs : Fin 3 → LModel M, (∀ k, xs k ∈ₘ hullM U Ops A) →
        (realizeInM (hullM U Ops A) memOpairD xs ↔ realizeInM U memOpairD xs)) ∧
      (∀ A : LModel M, ∀ xs : Fin 1 → LModel M, (∀ k, xs k ∈ₘ hullM U Ops A) →
        (realizeInM (hullM U Ops A) isSingleValuedF xs ↔ realizeInM U isSingleValuedF xs)) := by
  let eN : LModel M := alephSeqM (LModel M)
  let κN : LModel M := alephOmegaM (LModel M)
  let ωN : LModel M := omegaM (LModel M)
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  obtain ⟨U, RU, hWO_U, hU_tr, hκU, hωU, heU,
    hU_axExt, hU_σ_L_ex, hU_σ_VeqL, hU_σ_succ, hU_sv, hU_ltLF⟩ := exists_reflected_L_level (M := M)
  have hd₀_in : emptyM (LModel M) ∈ₘ U := hωU _ mem_omegaM_zero
  obtain ⟨S1, hS1a, hS1c, hS1s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in axExt
  obtain ⟨S2, hS2a, hS2c, hS2s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_L_ex
  obtain ⟨S3, hS3a, hS3c, hS3s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_VeqL
  obtain ⟨S4, hS4a, hS4c, hS4s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in σ_succ
  obtain ⟨S5, hS5a, hS5c, hS5s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in ltLF
  obtain ⟨S6, hS6a, hS6c, hS6s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in memOpairD
  obtain ⟨S7, hS7a, hS7c, hS7s⟩ := exists_skOps_for_formula (emptyM (LModel M)) hWO_U hd₀_in isSingleValuedF
  let skOps : LModel M := (((((S1 ∪ₘ S2) ∪ₘ S3) ∪ₘ S4) ∪ₘ S5) ∪ₘ S6) ∪ₘ S7
  have halg_union : ∀ A B : LModel M, IsAlgOpsM U A → IsAlgOpsM U B → IsAlgOpsM U (A ∪ₘ B) :=
    fun A B hA hB f hf => (mem_unionM.mp hf).elim (hA f) (hB f)
  have hsk_alg : IsAlgOpsM U skOps :=
    halg_union _ _ (halg_union _ _ (halg_union _ _ (halg_union _ _ (halg_union _ _ (halg_union _ _ hS1a hS2a) hS3a) hS4a) hS5a) hS6a) hS7a
  have hsk_cnt : CardLeM skOps ωN :=
    cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf (cardLeM_union hω_inf
      (cardLeM_union hω_inf (cardLeM_union hω_inf hS1c hS2c) hS3c) hS4c) hS5c) hS6c) hS7c
  let constOp : LModel M → LModel M := fun c => singM (opairM (emptyM (LModel M)) c)
  have hconstOp_def : DefFn1 (LModel M) constOp :=
    DefFn1.comp (DefFn2.fix_left defFn2_opairM (emptyM (LModel M))) defFn1_singM
  have hfuns0 : funsM (emptyM (LModel M)) U = singM (emptyM (LModel M)) := extM fun s => by
    rw [mem_funsM, mem_singM]; constructor
    · intro hs; exact eq_emptyM_iff.mpr fun p hp => by
        rcases mem_prodM.mp (hs.1 p hp) with ⟨a, ha, _, _, _⟩; exact notMem_emptyM a ha
    · rintro rfl; exact ⟨fun p hp => (notMem_emptyM p hp).elim, fun a ha => (notMem_emptyM a ha).elim⟩
  have hconstOp_fn : ∀ c : LModel M, c ∈ₘ U →
      IsFuncM (constOp c) (funsM (emptyM (LModel M)) U) U ∧ (constOp c ⬝ₘ emptyM (LModel M)) = c := fun c hc => by
    have hfn : IsFuncM (constOp c) (funsM (emptyM (LModel M)) U) U := by
      rw [hfuns0]
      refine ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hc⟩,
        fun a ha => ⟨c, hc, by rw [mem_singM.mp ha]; exact mem_singM.mpr rfl,
          fun v hv => (opairM_inj (mem_singM.mp hv)).2⟩⟩
    exact ⟨hfn, appM_eq_of_mem hfn (mem_singM.mpr rfl)⟩
  let constOps : LModel M := insertM (constOp eN) (imageM ωN hconstOp_def)
  have hconst_alg : IsAlgOpsM U constOps := fun f hf => by
    rcases mem_insertM.mp hf with rfl | himg
    · exact ⟨emptyM (LModel M), mem_omegaM_zero, (hconstOp_fn eN heU).1⟩
    · rcases (mem_imageM hconstOp_def).mp himg with ⟨k, hk, rfl⟩
      exact ⟨emptyM (LModel M), mem_omegaM_zero, (hconstOp_fn k (hωU k hk)).1⟩
  have hconst_cnt : CardLeM constOps ωN := by
    have himg_cnt : CardLeM (imageM ωN hconstOp_def) ωN :=
      cardLeM_of_surj (isFuncM_mkFuncM hconstOp_def fun k hk => (mem_imageM hconstOp_def).mpr ⟨k, hk, rfl⟩)
        fun y hy => by
          rcases (mem_imageM hconstOp_def).mp hy with ⟨k, hk, rfl⟩
          exact ⟨k, hk, appM_mkFuncM hconstOp_def (fun a ha => (mem_imageM hconstOp_def).mpr ⟨a, ha, rfl⟩) hk⟩
    have hsing_cnt : CardLeM (singM (constOp eN)) ωN := by
      refine cardLeM_trans (cardLeM_of_cardEqM ?_) (cardLeM_of_subM (omegaM_isOrdinal.1 (natToM (LModel M) 1) (natToM_mem_omegaM 1)))
      have hfn : IsFuncM (singM (opairM (constOp eN) (emptyM (LModel M)))) (singM (constOp eN)) (natToM (LModel M) 1) :=
        ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, mem_succOrdM.mpr (Or.inl rfl)⟩,
         fun a ha => ⟨emptyM (LModel M), mem_succOrdM.mpr (Or.inl rfl), by rw [mem_singM.mp ha]; exact mem_singM.mpr rfl,
           fun v hv => (opairM_inj (mem_singM.mp hv)).2⟩⟩
      refine ⟨singM (opairM (constOp eN) (emptyM (LModel M))), ⟨hfn, fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩, fun y hy => ?_⟩
      have hy0 : y = emptyM (LModel M) := (mem_succOrdM.mp hy).elim id fun h => (notMem_emptyM y h).elim
      subst hy0; exact ⟨constOp eN, mem_singM.mpr rfl, appM_eq_of_mem hfn (mem_singM.mpr rfl)⟩
    have heq : constOps = singM (constOp eN) ∪ₘ imageM ωN hconstOp_def := extM fun z => by
      simp only [constOps, mem_insertM, mem_unionM, mem_singM]
    rw [heq]; exact cardLeM_union hω_inf hsing_cnt himg_cnt
  let appVal : LModel M → LModel M := fun s =>
    open Classical in
    if ((s ⬝ₘ emptyM (LModel M)) ⬝ₘ (s ⬝ₘ natToM (LModel M) 1)) ∈ₘ U then
      (s ⬝ₘ emptyM (LModel M)) ⬝ₘ (s ⬝ₘ natToM (LModel M) 1)
    else emptyM (LModel M)
  have happVal_def : DefFn1 (LModel M) appVal := by
    have hraw : DefFn1 (LModel M) (fun s => (s ⬝ₘ emptyM (LModel M)) ⬝ₘ (s ⬝ₘ natToM (LModel M) 1)) :=
      DefFn1.comp2 (DefFn2.fix_right defFn2_appM (emptyM (LModel M)))
        (DefFn2.fix_right defFn2_appM (natToM (LModel M) 1)) defFn2_appM
    have hcond : Def1 (LModel M) (fun s => ((s ⬝ₘ emptyM (LModel M)) ⬝ₘ (s ⬝ₘ natToM (LModel M) 1)) ∈ₘ U) :=
      Def1.comp_fn hraw (Def1.mem_const U)
    refine (((Def2.of_def1_left hcond).and hraw).or
      ((Def2.of_def1_left hcond.not).and (Def2.of_def1_right (Def1.eq_const (emptyM (LModel M)))))).iff_of_equiv fun s y => ?_
    dsimp only [appVal]
    by_cases hc : ((s ⬝ₘ emptyM (LModel M)) ⬝ₘ (s ⬝ₘ natToM (LModel M) 1)) ∈ₘ U
    · simp only [eq_true hc, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    · simp only [eq_false hc, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
  let appOp : LModel M := mkFuncM (funsM (natToM (LModel M) 2) U) happVal_def
  have happOp_fn : IsFuncM appOp (funsM (natToM (LModel M) 2) U) U :=
    isFuncM_mkFuncM happVal_def fun s _ => by dsimp only [appVal]; split_ifs with hc; exact hc; exact hd₀_in
  have happOp_app : ∀ a b : LModel M, a ∈ₘ U → b ∈ₘ U → (a ⬝ₘ b) ∈ₘ U →
      (appOp ⬝ₘ mkPairTupleM a b) = (a ⬝ₘ b) := fun a b ha hb hab => by
    have ht : mkPairTupleM a b ∈ₘ funsM (natToM (LModel M) 2) U := mem_funsM.mpr (isFuncM_mkPairTupleM ha hb)
    rw [appM_mkFuncM happVal_def (fun s _ => by dsimp only [appVal]; split_ifs with hc; exact hc; exact hd₀_in) ht]
    dsimp only [appVal]
    rw [appM_mkPairTupleM_zero ha hb, appM_mkPairTupleM_one ha hb]
    simp only [eq_true hab, ↓reduceIte]
  let Ops : LModel M := (skOps ∪ₘ constOps) ∪ₘ singM appOp
  have hOps_alg : IsAlgOpsM U Ops := fun f hf => by
    rcases mem_unionM.mp hf with h12 | h3
    · rcases mem_unionM.mp h12 with h1 | h2
      · exact hsk_alg f h1
      · exact hconst_alg f h2
    · rw [mem_singM.mp h3]; exact ⟨natToM (LModel M) 2, natToM_mem_omegaM 2, happOp_fn⟩
  have hOps_cnt : CardLeM Ops ωN := by
    have hsing_cnt : CardLeM (singM appOp) ωN := by
      refine cardLeM_trans (cardLeM_of_cardEqM ?_) (cardLeM_of_subM (omegaM_isOrdinal.1 (natToM (LModel M) 1) (natToM_mem_omegaM 1)))
      have hfn : IsFuncM (singM (opairM appOp (emptyM (LModel M)))) (singM appOp) (natToM (LModel M) 1) :=
        ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, mem_succOrdM.mpr (Or.inl rfl)⟩,
         fun a ha => ⟨emptyM (LModel M), mem_succOrdM.mpr (Or.inl rfl), by rw [mem_singM.mp ha]; exact mem_singM.mpr rfl,
           fun v hv => (opairM_inj (mem_singM.mp hv)).2⟩⟩
      exact ⟨singM (opairM appOp (emptyM (LModel M))), ⟨hfn,
        fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩,
        fun y hy => by
          have hy0 : y = emptyM (LModel M) := (mem_succOrdM.mp hy).elim id fun h => (notMem_emptyM y h).elim
          subst hy0; exact ⟨appOp, mem_singM.mpr rfl, appM_eq_of_mem hfn (mem_singM.mpr rfl)⟩⟩
    exact cardLeM_union hω_inf (cardLeM_union hω_inf hsk_cnt hconst_cnt) hsing_cnt
  have hsk_sub_Ops : skOps ⊆ₘ Ops := fun f hf =>
    mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hf)))
  have hH_const : ∀ (A c : LModel M), constOp c ∈ₘ Ops → c ∈ₘ U → c ∈ₘ hullM U Ops A := fun A c hcOps hcU => by
    have ht : IsFuncM (emptyM (LModel M)) (emptyM (LModel M)) (hullM U Ops A) :=
      ⟨fun p hp => (notMem_emptyM p hp).elim, fun a ha => (notMem_emptyM a ha).elim⟩
    have hdom : emptyM (LModel M) ∈ₘ domM (constOp c) := by
      rw [domM_eq_of_isFuncM (hconstOp_fn c hcU).1, hfuns0]; exact mem_singM.mpr rfl
    rw [← (hconstOp_fn c hcU).2]
    exact hullM_closed hOps_alg hcOps mem_omegaM_zero ht hdom
  have he_in_H : ∀ A : LModel M, eN ∈ₘ hullM U Ops A := fun A =>
    hH_const A eN (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl)))))) heU
  have hω_sub_H : ∀ A : LModel M, ωN ⊆ₘ hullM U Ops A := fun A k hk =>
    hH_const A k (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr
      (mem_insertM.mpr (Or.inr ((mem_imageM hconstOp_def).mpr ⟨k, hk, rfl⟩))))))) (hωU k hk)
  have hek_in_H : ∀ A k : LModel M, k ∈ₘ ωN → (eN ⬝ₘ k) ∈ₘ hullM U Ops A := fun A k hk => by
    have hek_κ : (eN ⬝ₘ k) ∈ₘ κN := by
      have hsk := mem_omegaM_succ hk
      have hlt : (eN ⬝ₘ k) ∈ₘ (eN ⬝ₘ succOrdM k) := by
        change (alephSeqM (LModel M) ⬝ₘ k) ∈ₘ (alephSeqM (LModel M) ⬝ₘ succOrdM k)
        rw [alephSeqM_succ hk]
        exact (succCardM_spec (alephSeqM_isInfCardinal hk).1).2.2.1
      exact mem_sUnionM.mpr ⟨eN ⬝ₘ succOrdM k, mem_ranM.mpr ⟨succOrdM k, opairM_appM_mem (alephSeqM_isFunc (M := LModel M)) hsk⟩, hlt⟩
    have hek_U : (eN ⬝ₘ k) ∈ₘ U := hκU _ hek_κ
    have ht : IsFuncM (mkPairTupleM eN k) (natToM (LModel M) 2) (hullM U Ops A) :=
      isFuncM_mkPairTupleM (he_in_H A) (hω_sub_H A k hk)
    have hdom : mkPairTupleM eN k ∈ₘ domM appOp := by
      rw [domM_eq_of_isFuncM happOp_fn]; exact mem_funsM.mpr (isFuncM_mkPairTupleM heU (hωU k hk))
    rw [← happOp_app eN k heU (hωU k hk) hek_U]
    exact hullM_closed hOps_alg (mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))) (natToM_mem_omegaM 2) ht hdom
  refine ⟨U, Ops, hU_tr, hκU, hωU, heU, hOps_alg, hOps_cnt,
    hU_axExt, hU_σ_L_ex, hU_σ_VeqL, hU_σ_succ, hU_sv, hU_ltLF,
    he_in_H, hω_sub_H, hek_in_H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A; exact tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg axExt
      (hasSkolemOpsFor_mono (fun f hf => hsk_sub_Ops f (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr
        (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hf))))))))))))) axExt hS1s)
      Fin.elim0 (fun k => k.elim0)
  · intro A; exact tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg σ_L_ex
      (hasSkolemOpsFor_mono (fun f hf => hsk_sub_Ops f (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr
        (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf))))))))))))) σ_L_ex hS2s)
      Fin.elim0 (fun k => k.elim0)
  · intro A; exact tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg σ_VeqL
      (hasSkolemOpsFor_mono (fun f hf => hsk_sub_Ops f (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr
        (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf))))))))))) σ_VeqL hS3s)
      Fin.elim0 (fun k => k.elim0)
  · intro A; exact tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg σ_succ
      (hasSkolemOpsFor_mono (fun f hf => hsk_sub_Ops f (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr
        (Or.inl (mem_unionM.mpr (Or.inr hf))))))))) σ_succ hS4s)
      Fin.elim0 (fun k => k.elim0)
  · intro A xs hxs; exact tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg ltLF
      (hasSkolemOpsFor_mono (fun f hf => hsk_sub_Ops f (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf))))))) ltLF hS5s)
      xs hxs
  · intro A xs hxs; exact tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg memOpairD
      (hasSkolemOpsFor_mono (fun f hf => hsk_sub_Ops f (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hf))))) memOpairD hS6s)
      xs hxs
  · intro A xs hxs; exact tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg isSingleValuedF
      (hasSkolemOpsFor_mono (fun f hf => hsk_sub_Ops f (mem_unionM.mpr (Or.inr hf))) isSingleValuedF hS7s)
      xs hxs

/-- **Koepke (1984), Theorem 2.1 in Gödel's `L`**: for any model `M ⊨ ZFC`,
Erdős's partition property `E623_sentence` fails in `LModel M`! -/
theorem LModel_not_models_E623 : ¬ (LModel M ⊨ E623_sentence) := by
  intro hE623
  -- 1. Extract the free-set property `Fr_M (ℵ_ω) ω ω` inside `LModel M`!
  have hFr : Fr_M (alephOmegaM (LModel M)) (omegaM (LModel M)) (omegaM (LModel M)) :=
    E623M_iff_FrOmegaM.mp (models_E623_iff.mp hE623)
  let eN : LModel M := alephSeqM (LModel M)
  let κN : LModel M := alephOmegaM (LModel M)
  let ωN : LModel M := omegaM (LModel M)
  have hκ_inf : IsInfCardinalM κN := alephOmegaM_isInfCardinal
  -- 2–3. Obtain reflected `U = L_M θ` and countable `Ops`!
  obtain ⟨U, Ops, hU_tr, hκU, hωU, heU, hOps_alg, hOps_cnt,
    hU_axExt, hU_σ_L_ex, hU_σ_VeqL, hU_σ_succ, hU_sv, _hU_ltLF,
    he_in_H_gen, hω_sub_H_gen, hek_in_H_gen,
    hTV_ext, hTV_ex, hTV_veq, hTV_succ, hTV_lt, hTV_memOp, hTV_sv⟩ :=
    exists_koepke_setup_in_L (M := M)
  -- 4. Apply `koepke_lemma_1_1` inside `LModel M`!
  obtain ⟨x, hx_fn, hx_ω, _hx_step, _hx_mono, hx_gap⟩ := koepke_lemma_1_1 hFr hκU hOps_alg hOps_cnt
  -- 5. Define `H i := hullM U Ops (funcImgM x (ωN \ₘ i))` for `i ∈ₘ ωN`!
  let tailImg : LModel M → LModel M := fun i => funcImgM x (ωN \ₘ i)
  let H : LModel M → LModel M := fun i => hullM U Ops (tailImg i)
  have hH_def : DefFn1 (LModel M) H := by
    have hsd : DefFn1 (LModel M) (fun i => ωN \ₘ i) := DefFn2.fix_left defFn2_sdiffM ωN
    exact DefFn1.comp (DefFn1.comp hsd (DefFn2.fix_left defFn2_funcImgM x)) (defFn1_hullM hOps_alg)
  have he_in_H : ∀ i : LModel M, eN ∈ₘ H i := fun i => he_in_H_gen (tailImg i)
  have hω_sub_H : ∀ i : LModel M, ωN ⊆ₘ H i := fun i => hω_sub_H_gen (tailImg i)
  have hek_in_H : ∀ (i k : LModel M), k ∈ₘ ωN → (eN ⬝ₘ k) ∈ₘ H i := fun i k hk => hek_in_H_gen (tailImg i) k hk
  have hH_ext : ∀ i : LModel M, IsExtensionalM (H i) := fun i a ha b hb hab => by
    have hax : realizeInM (H i) axExt Fin.elim0 := (hTV_ext (tailImg i)).mpr hU_axExt
    rw [axExt, realizeInM, realizeInP] at hax
    have h1 := hax a ha
    rw [realizeInP] at h1
    have h2 := h1 b hb
    rw [realizeInP, realizeInP_inf] at h2
    have hsub1 : realizeInP (fun z => z ∈ₘ H i) (subF z1 z0) (Fin.snoc (Fin.snoc Fin.elim0 a) b) := by
      simp only [subF, ballF, realizeInP, z0, z1]
      intro z hz hza; exact (hab z hz).mp hza
    have hsub2 : realizeInP (fun z => z ∈ₘ H i) (subF z0 z1) (Fin.snoc (Fin.snoc Fin.elim0 a) b) := by
      simp only [subF, ballF, realizeInP, z0, z1]
      intro z hz hzb; exact (hab z hz).mpr hzb
    have heq := h2 ⟨hsub1, hsub2⟩
    simpa only [eqF, Term.bdEqual, realizeInP, z0, z1, termVarIdx, Fin.snoc_last, Fin.snoc_castSucc] using heq
  have hH_mono : ∀ i : LModel M, H (succOrdM i) ⊆ₘ H i := fun i =>
    hullM_mono fun y hy => by
      rcases mem_funcImgM.mp hy with ⟨j, hj, hjeq⟩
      rcases mem_sdiffM.mp hj with ⟨hjω, hjn⟩
      exact mem_funcImgM.mpr ⟨j, mem_sdiffM.mpr ⟨hjω, fun hji => hjn (mem_succOrdM.mpr (Or.inr hji))⟩, hjeq⟩
  -- 6. For each `i ∈ₘ ωN`, collapse `H i` via `collapseMapM (H i)`!
  let π : LModel M → LModel M := fun i => collapseMapM (H i)
  have hπ_def : DefFn1 (LModel M) π := DefFn1.comp hH_def defFn1_collapseMapM
  have hcol_spec : ∀ i : LModel M, ∃ T : LModel M, IsCollapseM (H i) T (π i) := fun i =>
    collapseMapM_spec (hH_ext i)
  have hcond : ∀ i : LModel M, ∀ T : LModel M, IsCollapseM (H i) T (π i) →
      ∃ γ : M, IsOrdinalM γ ∧ T.1 = L_M γ ∧
        (∀ a b : LModel M, a ∈ₘ T → b ∈ₘ T → (realizeInM T ltLF ![a, b] ↔ LtL a.1 b.1)) := fun i T hcol => by
    have h0vec : (fun k : Fin 0 => (Fin.elim0 k : LModel M).1) = Fin.elim0 := funext fun k => k.elim0
    have h0vec2 : (fun k : Fin 0 => π i ⬝ₘ (Fin.elim0 k : LModel M)) = Fin.elim0 := funext fun k => k.elim0
    have hT_ex : realizeInM T.1 σ_L_ex Fin.elim0 := by
      rw [← h0vec, ← realizeInM_LModel_iff T σ_L_ex Fin.elim0, ← h0vec2]
      exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_L_ex Fin.elim0 (fun k => k.elim0)).mp
        ((hTV_ex (tailImg i)).mpr hU_σ_L_ex)
    have hT_veq : realizeInM T.1 σ_VeqL Fin.elim0 := by
      rw [← h0vec, ← realizeInM_LModel_iff T σ_VeqL Fin.elim0, ← h0vec2]
      exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_VeqL Fin.elim0 (fun k => k.elim0)).mp
        ((hTV_veq (tailImg i)).mpr hU_σ_VeqL)
    have hT_succ : realizeInM T.1 σ_succ Fin.elim0 := by
      rw [← h0vec, ← realizeInM_LModel_iff T σ_succ Fin.elim0, ← h0vec2]
      exact (realizeInM_iso hcol.2.1 (fun x y hx hy => hcol.2.2 x hx y hy) σ_succ Fin.elim0 (fun k => k.elim0)).mp
        ((hTV_succ (tailImg i)).mpr hU_σ_succ)
    obtain ⟨hγ_ord, _, hTeq, hTlt⟩ := condensation_L ((LModel_isTransitiveM_iff T).mp hcol.1) hT_ex hT_veq hT_succ
    refine ⟨sepM T.1 def1_isOrdinalM, hγ_ord, hTeq, fun a b ha hb => ?_⟩
    rw [realizeInM_LModel_iff T ltLF (![a, b])]
    have hv : (fun k : Fin 2 => (![a, b] k).1) = ![a.1, b.1] := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hv]; exact hTlt a.1 b.1 ha hb
  -- 7. For every `i ∈ₘ ωN`, `(π (succOrdM i) ⬝ₘ eN).1 ≤_L (π i ⬝ₘ eN).1`!
  have he_decr : ∀ i : LModel M, i ∈ₘ ωN →
      (π (succOrdM i) ⬝ₘ eN).1 = (π i ⬝ₘ eN).1 ∨ LtL (π (succOrdM i) ⬝ₘ eN).1 (π i ⬝ₘ eN).1 := fun i _ => by
    obtain ⟨T₀, hcol₀⟩ := hcol_spec i
    obtain ⟨T₁, hcol₁⟩ := hcol_spec (succOrdM i)
    obtain ⟨γ₀, hγ₀, hT₀eq, hT₀lt⟩ := hcond i T₀ hcol₀
    obtain ⟨γ₁, hγ₁, hT₁eq, hT₁lt⟩ := hcond (succOrdM i) T₁ hcol₁
    have hj_val_def : DefFn1 (LModel M) (fun z => π i ⬝ₘ (invFuncM (π (succOrdM i)) T₁ ⬝ₘ z)) :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM (invFuncM (π (succOrdM i)) T₁)) (DefFn2.fix_left defFn2_appM (π i))
    let j : LModel M := mkFuncM T₁ hj_val_def
    have hj_fn : IsFuncM j T₁ T₀ := isFuncM_mkFuncM hj_val_def fun z hz => by
      have hinv_mem : (invFuncM (π (succOrdM i)) T₁ ⬝ₘ z) ∈ₘ H (succOrdM i) :=
        appM_mem (isBijM_invFuncM hcol₁.2.1).1.1 hz
      exact appM_mem hcol₀.2.1.1.1 (hH_mono i _ hinv_mem)
    have hj_app : ∀ z : LModel M, z ∈ₘ T₁ → (j ⬝ₘ z) = (π i ⬝ₘ (invFuncM (π (succOrdM i)) T₁ ⬝ₘ z)) := fun z hz =>
      appM_mkFuncM hj_val_def (fun w hw => appM_mem hcol₀.2.1.1.1 (hH_mono i _ (appM_mem (isBijM_invFuncM hcol₁.2.1).1.1 hw))) hz
    have hjM_fn : IsFuncM j.1 (L_M γ₁) (L_M γ₀) := by
      rw [← hT₁eq, ← hT₀eq]
      refine ⟨fun p hp => ?_, fun x hx => ?_⟩
      · rcases mem_prodM.mp (hj_fn.1 ⟨p, InL_trans j.2 hp⟩ hp) with ⟨u, hu, v, hv, hpeq⟩
        have hpeq' : p = opairM u.1 v.1 := (congrArg Subtype.val hpeq).trans (LModel_opairM_val u v)
        rw [hpeq']; exact opairM_mem_prodM.mpr ⟨hu, hv⟩
      · obtain ⟨y, hy, hxy, huniq⟩ := hj_fn.2 ⟨x, InL_trans T₁.2 hx⟩ hx
        refine ⟨y.1, hy, LModel_opairM_val ⟨x, InL_trans T₁.2 hx⟩ y ▸ hxy, fun y' hy' => ?_⟩
        have hy'L : InL y' := InL_trans (InL_trans (InL_trans j.2 hy') (mem_pairM.mpr (Or.inr rfl))) (mem_pairM.mpr (Or.inr rfl))
        have hmemL : opairM (⟨x, InL_trans T₁.2 hx⟩ : LModel M) ⟨y', hy'L⟩ ∈ₘ j := by
          show (opairM (⟨x, InL_trans T₁.2 hx⟩ : LModel M) ⟨y', hy'L⟩).1 ∈ₘ j.1
          rw [LModel_opairM_val]; exact hy'
        exact congrArg Subtype.val (huniq ⟨y', hy'L⟩ hmemL)
    have hjM_lt : ∀ a : M, a ∈ₘ L_M γ₁ → ∀ b : M, b ∈ₘ L_M γ₁ →
        (LtL a b ↔ LtL (j.1 ⬝ₘ a) (j.1 ⬝ₘ b)) := fun a ha b hb => by
      have haT : a ∈ₘ T₁.1 := hT₁eq.symm ▸ ha
      have hbT : b ∈ₘ T₁.1 := hT₁eq.symm ▸ hb
      let aL : LModel M := ⟨a, InL_trans T₁.2 haT⟩
      let bL : LModel M := ⟨b, InL_trans T₁.2 hbT⟩
      have ha_inv : (invFuncM (π (succOrdM i)) T₁ ⬝ₘ aL) ∈ₘ H (succOrdM i) :=
        appM_mem (isBijM_invFuncM hcol₁.2.1).1.1 (show aL ∈ₘ T₁ from haT)
      have hb_inv : (invFuncM (π (succOrdM i)) T₁ ⬝ₘ bL) ∈ₘ H (succOrdM i) :=
        appM_mem (isBijM_invFuncM hcol₁.2.1).1.1 (show bL ∈ₘ T₁ from hbT)
      have hja : (j.1 ⬝ₘ a) = (j ⬝ₘ aL).1 := (LModel_appM_val hj_fn (show aL ∈ₘ T₁ from haT)).symm
      have hjb : (j.1 ⬝ₘ b) = (j ⬝ₘ bL).1 := (LModel_appM_val hj_fn (show bL ∈ₘ T₁ from hbT)).symm
      rw [hja, hjb, ← hT₁lt aL bL haT hbT, ← hT₀lt (j ⬝ₘ aL) (j ⬝ₘ bL) (appM_mem hj_fn haT) (appM_mem hj_fn hbT)]
      have h1 := realizeInM_iso hcol₁.2.1 (fun x y hx hy => hcol₁.2.2 x hx y hy) ltLF
        ![invFuncM (π (succOrdM i)) T₁ ⬝ₘ aL, invFuncM (π (succOrdM i)) T₁ ⬝ₘ bL]
        (fun k => by match k with | ⟨0, _⟩ => exact ha_inv | ⟨1, _⟩ => exact hb_inv)
      have h1_vec : (fun k : Fin 2 => π (succOrdM i) ⬝ₘ ![invFuncM (π (succOrdM i)) T₁ ⬝ₘ aL, invFuncM (π (succOrdM i)) T₁ ⬝ₘ bL] k) =
          ![aL, bL] := by
        funext k; match k with
        | ⟨0, _⟩ => exact appM_invFuncM_right hcol₁.2.1 haT
        | ⟨1, _⟩ => exact appM_invFuncM_right hcol₁.2.1 hbT
      rw [h1_vec] at h1
      have h2 := realizeInM_iso hcol₀.2.1 (fun x y hx hy => hcol₀.2.2 x hx y hy) ltLF
        ![invFuncM (π (succOrdM i)) T₁ ⬝ₘ aL, invFuncM (π (succOrdM i)) T₁ ⬝ₘ bL]
        (fun k => by match k with | ⟨0, _⟩ => exact hH_mono i _ ha_inv | ⟨1, _⟩ => exact hH_mono i _ hb_inv)
      have h2_vec : (fun k : Fin 2 => π i ⬝ₘ ![invFuncM (π (succOrdM i)) T₁ ⬝ₘ aL, invFuncM (π (succOrdM i)) T₁ ⬝ₘ bL] k) =
          ![j ⬝ₘ aL, j ⬝ₘ bL] := by
        funext k; match k with
        | ⟨0, _⟩ => exact (hj_app aL haT).symm
        | ⟨1, _⟩ => exact (hj_app bL hbT).symm
      rw [h2_vec] at h2
      rw [← h1, ← h2]
      exact (hTV_lt (tailImg (succOrdM i)) _ (fun k => by match k with | ⟨0, _⟩ => exact ha_inv | ⟨1, _⟩ => exact hb_inv)).trans
        (hTV_lt (tailImg i) _ (fun k => by match k with | ⟨0, _⟩ => exact hH_mono i _ ha_inv | ⟨1, _⟩ => exact hH_mono i _ hb_inv)).symm
    have he1_in : (π (succOrdM i) ⬝ₘ eN).1 ∈ₘ L_M γ₁ := hT₁eq ▸ appM_mem hcol₁.2.1.1.1 (he_in_H (succOrdM i))
    have hje1 : (j.1 ⬝ₘ (π (succOrdM i) ⬝ₘ eN).1) = (π i ⬝ₘ eN).1 := by
      have h1 := (LModel_appM_val hj_fn (appM_mem hcol₁.2.1.1.1 (he_in_H (succOrdM i)))).symm
      rw [hj_app _ (appM_mem hcol₁.2.1.1.1 (he_in_H (succOrdM i))),
          appM_invFuncM_left hcol₁.2.1 (he_in_H (succOrdM i))] at h1
      exact h1
    simpa only [hje1] using ltL_embedding_le hγ₁ hγ₀ hjM_fn hjM_lt he1_in
  -- 8. Minimize `(π i ⬝ₘ eN).1` over `i ∈ₘ ωN` in `LtL`!
  let eImg_def : DefFn1 (LModel M) (fun i => π i ⬝ₘ eN) :=
    DefFn1.comp hπ_def (DefFn2.fix_right defFn2_appM eN)
  let E_N : LModel M := imageM ωN eImg_def
  have hE_ne : ∃ y : M, y ∈ₘ E_N.1 :=
    ⟨(π (emptyM (LModel M)) ⬝ₘ eN).1, (mem_imageM eImg_def).mpr ⟨emptyM (LModel M), mem_omegaM_zero, rfl⟩⟩
  obtain ⟨m, hmE, hm_min⟩ := ltL_least E_N.2 hE_ne
  rcases (mem_imageM eImg_def).mp (show (⟨m, InL_trans E_N.2 hmE⟩ : LModel M) ∈ₘ E_N from hmE) with ⟨i₀, hi₀, hm_eq⟩
  have hm_val : (π i₀ ⬝ₘ eN).1 = m := congrArg Subtype.val hm_eq
  have he_eq_step : (π (succOrdM i₀) ⬝ₘ eN) = (π i₀ ⬝ₘ eN) := by
    apply Subtype.ext
    rcases he_decr i₀ hi₀ with heq | hlt
    · exact heq
    · have hmem_next : (π (succOrdM i₀) ⬝ₘ eN).1 ∈ₘ E_N.1 :=
        (mem_imageM eImg_def).mpr ⟨succOrdM i₀, mem_omegaM_succ hi₀, rfl⟩
      rcases hm_min _ hmem_next with heq | hge
      · exact heq.trans hm_val.symm
      · exact (ltL_irrefl m (ltL_trans hge (hm_val ▸ hlt))).elim
  -- 9. Derive the contradiction at `i₀`!
  obtain ⟨T₀, hcol₀⟩ := hcol_spec i₀
  obtain ⟨T₁, hcol₁⟩ := hcol_spec (succOrdM i₀)
  -- 9a. `π i₀` and `π (succOrdM i₀)` fix every `k ∈ₘ ωN`!
  have hπ_fix_ω : ∀ (i : LModel M) (T : LModel M), IsCollapseM (H i) T (π i) →
      ∀ k : LModel M, k ∈ₘ ωN → (π i ⬝ₘ k) = k := fun i T hcol => by
    have hP : Def1 (LModel M) (fun k => (π i ⬝ₘ k) = k) :=
      DefFn1.eq_self (DefFn2.fix_left defFn2_appM (π i))
    refine fun k hk => omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
    · refine eq_emptyM_iff.mpr fun y hy => ?_
      rcases (isCollapseM_mem_app hcol (hω_sub_H i _ mem_omegaM_zero)).mp hy with ⟨b, _, hb0, _⟩
      exact notMem_emptyM b hb0
    · refine extM fun y => ?_
      rw [isCollapseM_mem_app hcol (hω_sub_H i _ (mem_omegaM_succ hn))]
      constructor
      · rintro ⟨b, _, hbsn, rfl⟩
        have hbω : b ∈ₘ ωN := omegaM_isOrdinal.1 (succOrdM n) (mem_omegaM_succ hn) b hbsn
        have hbeq : (π i ⬝ₘ b) = b := by
          rcases mem_succOrdM.mp hbsn with rfl | hbn
          · exact ih
          · -- Use strong induction? Even simpler: prove `∀ k ∈ ωN, (π i ⬝ₘ k) = k` by `ord_ind`!
            exact by
              have hord_ind : ∀ m : LModel M, IsOrdinalM m → m ∈ₘ ωN → (π i ⬝ₘ m) = m := fun m hm => by
                refine ord_ind ((Def1.mem_const ωN).imp hP) (fun α hα ihα hαω => extM fun z => ?_) m hm
                rw [isCollapseM_mem_app hcol (hω_sub_H i α hαω)]
                exact ⟨fun ⟨c, _, hcα, hcz⟩ => hcz ▸ (ihα c hcα (omegaM_isOrdinal.1 α hαω c hcα)).symm ▸ hcα,
                       fun hzα => ⟨z, hω_sub_H i z (omegaM_isOrdinal.1 α hαω z hzα), hzα,
                         ihα z hzα (omegaM_isOrdinal.1 α hαω z hzα)⟩⟩
              exact hord_ind b (isOrdinalM_mem omegaM_isOrdinal hbω) hbω
        rw [hbeq]; exact hbsn
      · intro hysn
        have hyω : y ∈ₘ ωN := omegaM_isOrdinal.1 (succOrdM n) (mem_omegaM_succ hn) y hysn
        have hyeq : (π i ⬝ₘ y) = y := by
          have hord_ind : ∀ m : LModel M, IsOrdinalM m → m ∈ₘ ωN → (π i ⬝ₘ m) = m := fun m hm => by
            refine ord_ind ((Def1.mem_const ωN).imp hP) (fun α hα ihα hαω => extM fun z => ?_) m hm
            rw [isCollapseM_mem_app hcol (hω_sub_H i α hαω)]
            exact ⟨fun ⟨c, _, hcα, hcz⟩ => hcz ▸ (ihα c hcα (omegaM_isOrdinal.1 α hαω c hcα)).symm ▸ hcα,
                   fun hzα => ⟨z, hω_sub_H i z (omegaM_isOrdinal.1 α hαω z hzα), hzα,
                     ihα z hzα (omegaM_isOrdinal.1 α hαω z hzα)⟩⟩
          exact hord_ind y (isOrdinalM_mem omegaM_isOrdinal hyω) hyω
        exact ⟨y, hω_sub_H i y hyω, hysn, hyeq⟩
  -- 9b. `π i₀ (eN ⬝ₘ k) = π (succOrdM i₀) (eN ⬝ₘ k)` for EVERY `k ∈ₘ ωN`!
  have hπ_eq_aleph : ∀ k : LModel M, k ∈ₘ ωN → (π i₀ ⬝ₘ (eN ⬝ₘ k)) = (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)) := fun k hk => by
    have hop_in_e : opairM k (eN ⬝ₘ k) ∈ₘ eN := opairM_appM_mem (alephSeqM_isFunc (M := LModel M)) hk
    have hU_memOp : realizeInM U memOpairD ![eN, k, eN ⬝ₘ k] := by
      have hU_tr' : ∀ a b : LModel M, a ∈ₘ U → b ∈ₘ a → b ∈ₘ U := fun a b ha hb => hU_tr a ha b hb
      exact (isDelta0_memOpairD.abs (fun z => z ∈ₘ U) hU_tr' ![eN, k, eN ⬝ₘ k]
        (fun j => by match j with
          | ⟨0, _⟩ => exact heU | ⟨1, _⟩ => exact hωU k hk
          | ⟨2, _⟩ => exact hullM_sub_U _ (hek_in_H i₀ k hk))).mpr
        ((realize_memOpairD (M := LModel M) eN k (eN ⬝ₘ k)).mpr hop_in_e)
    -- Push `memOpairD` into `T₀` and `T₁`, and `isSingleValuedF ![π i₀ ⬝ₘ eN]` into `T₀`!
    have hT0_op : opairM k (π i₀ ⬝ₘ (eN ⬝ₘ k)) ∈ₘ (π i₀ ⬝ₘ eN) := by
      have hH0 := (hTV_memOp (tailImg i₀)
        ![eN, k, eN ⬝ₘ k] (fun j => by match j with
          | ⟨0, _⟩ => exact he_in_H i₀ | ⟨1, _⟩ => exact hω_sub_H i₀ k hk | ⟨2, _⟩ => exact hek_in_H i₀ k hk)).mpr hU_memOp
      have hT0 := (realizeInM_iso hcol₀.2.1 (fun x y hx hy => hcol₀.2.2 x hx y hy) memOpairD
        ![eN, k, eN ⬝ₘ k] (fun j => by match j with
          | ⟨0, _⟩ => exact he_in_H i₀ | ⟨1, _⟩ => exact hω_sub_H i₀ k hk | ⟨2, _⟩ => exact hek_in_H i₀ k hk)).mp hH0
      have hvec : (fun j : Fin 3 => π i₀ ⬝ₘ ![eN, k, eN ⬝ₘ k] j) = ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k)] := by
        funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact hπ_fix_ω i₀ T₀ hcol₀ k hk | ⟨2, _⟩ => rfl
      rw [hvec] at hT0
      have hT0_tr' : ∀ a b : LModel M, a ∈ₘ T₀ → b ∈ₘ a → b ∈ₘ T₀ := fun a b ha hb => hcol₀.1 a ha b hb
      exact (realize_memOpairD (M := LModel M) _ _ _).mp
        ((isDelta0_memOpairD.abs (fun z => z ∈ₘ T₀) hT0_tr' ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k)]
          (fun j => by match j with
            | ⟨0, _⟩ => exact appM_mem hcol₀.2.1.1.1 (he_in_H i₀)
            | ⟨1, _⟩ => exact hπ_fix_ω i₀ T₀ hcol₀ k hk ▸ appM_mem hcol₀.2.1.1.1 (hω_sub_H i₀ k hk)
            | ⟨2, _⟩ => exact appM_mem hcol₀.2.1.1.1 (hek_in_H i₀ k hk))).mp hT0)
    have hT1_op : opairM k (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)) ∈ₘ (π i₀ ⬝ₘ eN) := by
      have hH1 := (hTV_memOp (tailImg (succOrdM i₀))
        ![eN, k, eN ⬝ₘ k] (fun j => by match j with
          | ⟨0, _⟩ => exact he_in_H (succOrdM i₀) | ⟨1, _⟩ => exact hω_sub_H (succOrdM i₀) k hk | ⟨2, _⟩ => exact hek_in_H (succOrdM i₀) k hk)).mpr hU_memOp
      have hT1 := (realizeInM_iso hcol₁.2.1 (fun x y hx hy => hcol₁.2.2 x hx y hy) memOpairD
        ![eN, k, eN ⬝ₘ k] (fun j => by match j with
          | ⟨0, _⟩ => exact he_in_H (succOrdM i₀) | ⟨1, _⟩ => exact hω_sub_H (succOrdM i₀) k hk | ⟨2, _⟩ => exact hek_in_H (succOrdM i₀) k hk)).mp hH1
      have hvec : (fun j : Fin 3 => π (succOrdM i₀) ⬝ₘ ![eN, k, eN ⬝ₘ k] j) =
          ![π i₀ ⬝ₘ eN, k, π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] := by
        funext j; match j with
        | ⟨0, _⟩ => exact he_eq_step
        | ⟨1, _⟩ => exact hπ_fix_ω (succOrdM i₀) T₁ hcol₁ k hk
        | ⟨2, _⟩ => rfl
      rw [hvec] at hT1
      have hT1_tr' : ∀ a b : LModel M, a ∈ₘ T₁ → b ∈ₘ a → b ∈ₘ T₁ := fun a b ha hb => hcol₁.1 a ha b hb
      have he_T1 : (π i₀ ⬝ₘ eN) ∈ₘ T₁ := by
        rw [← he_eq_step]; exact appM_mem hcol₁.2.1.1.1 (he_in_H (succOrdM i₀))
      have hk_T1 : k ∈ₘ T₁ := by
        rw [← hπ_fix_ω (succOrdM i₀) T₁ hcol₁ k hk]; exact appM_mem hcol₁.2.1.1.1 (hω_sub_H (succOrdM i₀) k hk)
      have hv_T1 : (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)) ∈ₘ T₁ := appM_mem hcol₁.2.1.1.1 (hek_in_H (succOrdM i₀) k hk)
      have hT1_real : memOpairD.Realize Empty.elim ![π i₀ ⬝ₘ eN, k, π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] :=
        (isDelta0_memOpairD.abs (fun z => z ∈ₘ T₁) hT1_tr' ![π i₀ ⬝ₘ eN, k, π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)]
          (fun j => by match j with | ⟨0, _⟩ => exact he_T1 | ⟨1, _⟩ => exact hk_T1 | ⟨2, _⟩ => exact hv_T1)).mp hT1
      exact (realize_memOpairD (M := LModel M) (π i₀ ⬝ₘ eN) k (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k))).mp hT1_real
    have hv1_T0 : (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)) ∈ₘ T₀ := by
      have hp_T0 : opairM k (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)) ∈ₘ T₀ :=
        hcol₀.1 _ (appM_mem hcol₀.2.1.1.1 (he_in_H i₀)) _ hT1_op
      exact hcol₀.1 _ (hcol₀.1 _ hp_T0 _ (mem_pairM.mpr (Or.inr rfl))) _ (mem_pairM.mpr (Or.inr rfl))
    have hT0_sv : realizeInM T₀ isSingleValuedF ![π i₀ ⬝ₘ eN] := by
      have hH0 := (hTV_sv (tailImg i₀)
        ![eN] (fun j => by match j with | ⟨0, _⟩ => exact he_in_H i₀)).mpr hU_sv
      have hT0 := (realizeInM_iso hcol₀.2.1 (fun x y hx hy => hcol₀.2.2 x hx y hy) isSingleValuedF
        ![eN] (fun j => by match j with | ⟨0, _⟩ => exact he_in_H i₀)).mp hH0
      convert hT0 using 1; funext j; match j with | ⟨0, _⟩ => rfl
    have hT0_tr' : ∀ a b : LModel M, a ∈ₘ T₀ → b ∈ₘ a → b ∈ₘ T₀ := fun a b ha hb => hcol₀.1 a ha b hb
    have hk_T0 : k ∈ₘ T₀ := hπ_fix_ω i₀ T₀ hcol₀ k hk ▸ appM_mem hcol₀.2.1.1.1 (hω_sub_H i₀ k hk)
    have hv0_T0 : (π i₀ ⬝ₘ (eN ⬝ₘ k)) ∈ₘ T₀ := appM_mem hcol₀.2.1.1.1 (hek_in_H i₀ k hk)
    have h1_inT0 : realizeInP (fun z => z ∈ₘ T₀) (relabelVars (![0, 1, 2] : Fin 3 → Fin 4) memOpairD)
        ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] := by
      refine ((IsDelta0.relabel (![0, 1, 2] : Fin 3 → Fin 4) isDelta0_memOpairD).abs (fun z => z ∈ₘ T₀) hT0_tr'
        ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)]
        (fun j => by match j with | ⟨0, _⟩ => exact appM_mem hcol₀.2.1.1.1 (he_in_H i₀) | ⟨1, _⟩ => exact hk_T0 | ⟨2, _⟩ => exact hv0_T0 | ⟨3, _⟩ => exact hv1_T0)).mpr ?_
      rw [realize_relabelVars]
      have hv : (![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] ∘ (![0, 1, 2] : Fin 3 → Fin 4)) =
          ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k)] := by
        funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hv]; exact (realize_memOpairD (M := LModel M) _ _ _).mpr hT0_op
    have h2_inT0 : realizeInP (fun z => z ∈ₘ T₀) (relabelVars (![0, 1, 3] : Fin 3 → Fin 4) memOpairD)
        ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] := by
      refine ((IsDelta0.relabel (![0, 1, 3] : Fin 3 → Fin 4) isDelta0_memOpairD).abs (fun z => z ∈ₘ T₀) hT0_tr'
        ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)]
        (fun j => by match j with | ⟨0, _⟩ => exact appM_mem hcol₀.2.1.1.1 (he_in_H i₀) | ⟨1, _⟩ => exact hk_T0 | ⟨2, _⟩ => exact hv0_T0 | ⟨3, _⟩ => exact hv1_T0)).mpr ?_
      rw [realize_relabelVars]
      have hv : (![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] ∘ (![0, 1, 3] : Fin 3 → Fin 4)) =
          ![π i₀ ⬝ₘ eN, k, π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] := by
        funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hv]; exact (realize_memOpairD (M := LModel M) _ _ _).mpr hT1_op
    rw [isSingleValuedF, realizeInM, realizeInP] at hT0_sv
    have hsv1 := hT0_sv k hk_T0
    rw [realizeInP] at hsv1
    have hsv2 := hsv1 (π i₀ ⬝ₘ (eN ⬝ₘ k)) hv0_T0
    rw [realizeInP] at hsv2
    have hsv3 := hsv2 (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)) hv1_T0
    rw [realizeInP] at hsv3
    have hvec4 : Fin.snoc (Fin.snoc (Fin.snoc ![π i₀ ⬝ₘ eN] k) (π i₀ ⬝ₘ (eN ⬝ₘ k))) (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)) =
        ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] := by
      funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    rw [hvec4] at hsv3
    have hconj : realizeInP (fun z => z ∈ₘ T₀) (relabelVars ![0, 1, 2] memOpairD ⊓ relabelVars ![0, 1, 3] memOpairD)
        ![π i₀ ⬝ₘ eN, k, π i₀ ⬝ₘ (eN ⬝ₘ k), π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k)] :=
      (realizeInP_inf _ _ _).mpr ⟨h1_inT0, h2_inT0⟩
    have heq := hsv3 hconj
    change (π i₀ ⬝ₘ (eN ⬝ₘ k)) = (π (succOrdM i₀) ⬝ₘ (eN ⬝ₘ k))
    exact heq
  -- 9c. Identify `k ∈ₘ ωN` with `eN ⬝ₘ k = succCardM (cardM (x ⬝ₘ i₀))`!
  set xi := x ⬝ₘ i₀
  have hxi_κ : xi ∈ₘ κN := appM_mem hx_fn hi₀
  have hxi_ord : IsOrdinalM xi := isOrdinalM_mem hκ_inf.1.1 hxi_κ
  have hcxi_lt_κ : cardM xi ∈ₘ κN := by
    have hle : cardM xi ⊆ₘ xi := cardM_sub_ord hxi_ord
    rcases (ord_sub_iff (cardM_isCardinal xi).1 hxi_ord).mp hle with hlt | heq
    · exact hκ_inf.1.1.1 xi hxi_κ (cardM xi) hlt
    · rw [heq]; exact hxi_κ
  have hex_k : ∃ k : LModel M, k ∈ₘ ωN ∧ (eN ⬝ₘ k) = succCardM (cardM xi) := by
    rcases mem_sUnionM.mp hcxi_lt_κ with ⟨S, hS, hcS⟩
    rcases mem_ranM.mp hS with ⟨n₀, hn₀_op⟩
    have hn₀ : n₀ ∈ₘ ωN := (opairM_mem_prodM.mp ((alephSeqM_isFunc (M := LModel M)).1 _ hn₀_op)).1
    have hS_eq : S = (eN ⬝ₘ n₀) := (appM_eq_of_mem (alephSeqM_isFunc (M := LModel M)) hn₀_op).symm
    rw [hS_eq] at hcS
    have hP : Def1 (LModel M) (fun n => n ∈ₘ ωN ∧ cardM xi ∈ₘ (eN ⬝ₘ n)) :=
      (Def1.mem_const ωN).and (Def1.comp_fn (DefFn2.fix_left defFn2_appM eN) (Def1.of_def2_left (cardM xi) Def2.mem))
    obtain ⟨n, hn_ord, ⟨hnω, hcn⟩, hn_min⟩ := ord_least hP ⟨n₀, isOrdinalM_mem omegaM_isOrdinal hn₀, hn₀, hcS⟩
    have hω_le_cxi : ωN ⊆ₘ cardM xi := by
      change omegaM (LModel M) ⊆ₘ cardM xi
      rw [← cardM_eq_self omegaM_isCardinal]
      exact cardM_le_iff.mpr (cardLeM_of_subM (hx_ω i₀ hi₀))
    have hn_ne0 : n ≠ emptyM (LModel M) := fun h0 => by
      rw [h0, alephSeqM_zero] at hcn
      exact mem_irreflM (cardM xi) (hω_le_cxi _ hcn)
    have hex_pred : ∃ m : LModel M, m ∈ₘ ωN ∧ n = succOrdM m := by
      have hQ : Def1 (LModel M) (fun k => k ≠ emptyM (LModel M) → ∃ m : LModel M, m ∈ₘ ωN ∧ k = succOrdM m) :=
        (Def1.eq_const (emptyM (LModel M))).not.imp
          (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const ωN)).and
            (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
      exact omegaM_ind hQ (fun h => (h rfl).elim) (fun m hm _ _ => ⟨m, hm, rfl⟩) n hnω hn_ne0
    rcases hex_pred with ⟨m, hmω, rfl⟩
    have hm_lt : m ∈ₘ succOrdM m := mem_succOrdM.mpr (Or.inl rfl)
    have hnot_m : ¬ (cardM xi ∈ₘ (eN ⬝ₘ m)) := fun hcm => hn_min m hm_lt ⟨hmω, hcm⟩
    have hem_le : (eN ⬝ₘ m) ⊆ₘ cardM xi := by
      rcases ord_trichotomy (alephSeqM_isInfCardinal hmω).1.1 (cardM_isCardinal xi).1 with hlt | heq | hgt
      · exact (cardM_isCardinal xi).1.1 _ hlt
      · rw [heq]; exact subM_refl _
      · exact (hnot_m hgt).elim
    have hcm_eq : cardM xi = (eN ⬝ₘ m) := by
      rcases (ord_sub_iff (alephSeqM_isInfCardinal hmω).1.1 (cardM_isCardinal xi).1).mp hem_le with hlt | heq
      · rw [alephSeqM_succ hmω] at hcn
        have hle2 := (succCardM_spec (alephSeqM_isInfCardinal hmω).1).2.2.2 (cardM xi) hcn (cardM_isCardinal xi)
        exact (mem_irreflM _ (hle2 _ hlt)).elim
      · exact heq.symm
    refine ⟨succOrdM m, hnω, ?_⟩
    rw [hcm_eq, alephSeqM_succ hmω]
  rcases hex_k with ⟨k, hkω, hμ_eq⟩
  set μ := eN ⬝ₘ k
  have hμ_card : IsCardinalM μ := (alephSeqM_isInfCardinal hkω).1
  have hμ_in_H0 : μ ∈ₘ H i₀ := hek_in_H i₀ k hkω
  have hμ_in_H1 : μ ∈ₘ H (succOrdM i₀) := hek_in_H (succOrdM i₀) k hkω
  have hxi_in_H0 : xi ∈ₘ H i₀ := by
    have hxi_gen : xi ∈ₘ tailImg i₀ :=
      mem_funcImgM.mpr ⟨i₀, mem_sdiffM.mpr ⟨hi₀, mem_irreflM i₀⟩, rfl⟩
    rw [mem_hullM_iff_forall_closed hOps_alg]
    intro C _ hAC _; exact hAC xi (mem_interM.mpr ⟨hxi_gen, hκU xi hxi_κ⟩)
  -- 9d. `xi ∈ₘ μ` (since `|xi| < μ` and `μ` is a cardinal), hence `π i₀ ⬝ₘ xi ∈ₘ π i₀ ⬝ₘ μ = π (succOrdM i₀) ⬝ₘ μ`!
  have hxi_lt_μ : xi ∈ₘ μ := by
    rcases ord_trichotomy hxi_ord hμ_card.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hlt : cardM xi ∈ₘ succCardM (cardM xi) := (succCardM_spec (cardM_isCardinal xi)).2.2.1
      rw [← hμ_eq] at hlt
      rw [heq, cardM_eq_self hμ_card] at hlt
      exact mem_irreflM μ hlt
    · exfalso
      have hle : CardLeM μ xi := cardLeM_of_subM (hxi_ord.1 μ hgt)
      have hle' : μ ⊆ₘ cardM xi := by rw [← cardM_eq_self hμ_card]; exact cardM_le_iff.mpr hle
      have hlt : cardM xi ∈ₘ μ := hμ_eq ▸ (succCardM_spec (cardM_isCardinal xi)).2.2.1
      exact mem_irreflM (cardM xi) (hle' _ hlt)
  have hπ0_xi_lt_π1_μ : (π i₀ ⬝ₘ xi) ∈ₘ (π (succOrdM i₀) ⬝ₘ μ) := by
    rw [← hπ_eq_aleph k hkω]
    exact (hcol₀.2.2 xi hxi_in_H0 μ hμ_in_H0).mp hxi_lt_μ
  -- 9e. Conversely, `π (succOrdM i₀) ⬝ₘ μ ⊆ₘ π i₀ ⬝ₘ xi` by `hx_gap` and `hπ1_le_π0`!
  have hπ1_le_π0 : ∀ δ : LModel M, IsOrdinalM δ → δ ∈ₘ H (succOrdM i₀) →
      (π (succOrdM i₀) ⬝ₘ δ) ⊆ₘ (π i₀ ⬝ₘ δ) := by
    have hP : Def1 (LModel M) (fun δ => δ ∈ₘ H (succOrdM i₀) → (π (succOrdM i₀) ⬝ₘ δ) ⊆ₘ (π i₀ ⬝ₘ δ)) :=
      (Def1.mem_const (H (succOrdM i₀))).imp
        ((Def1.ex_of_def2 (Def2.ex_of_def3
          ((Def3.of_def2_01 (DefFn2.fix_left defFn2_appM (π (succOrdM i₀)))).and
           ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM (π i₀))).and
            (Def3.of_def2_12 def2_subM))))).iff_of_equiv fun δ =>
          ⟨fun ⟨u, v, hu, hv, hs⟩ => by rw [← hu, ← hv] at hs; exact hs,
           fun hs => ⟨π (succOrdM i₀) ⬝ₘ δ, π i₀ ⬝ₘ δ, rfl, rfl, hs⟩⟩)
    refine fun δ hδ => ord_ind hP (fun α hα ih hαH1 y hy => ?_) δ hδ
    rcases (isCollapseM_mem_app hcol₁ hαH1).mp hy with ⟨β, hβH1, hβα, rfl⟩
    have hβ_le : (π (succOrdM i₀) ⬝ₘ β) ⊆ₘ (π i₀ ⬝ₘ β) := ih β hβα hβH1
    have hπ0_β_lt : (π i₀ ⬝ₘ β) ∈ₘ (π i₀ ⬝ₘ α) :=
      (hcol₀.2.2 β (hH_mono i₀ β hβH1) α (hH_mono i₀ α hαH1)).mp hβα
    have hord_π1β : IsOrdinalM (π (succOrdM i₀) ⬝ₘ β) := isOrdinalM_collapse_app hcol₁ hβH1 (isOrdinalM_mem hα hβα)
    have hord_π0β : IsOrdinalM (π i₀ ⬝ₘ β) := isOrdinalM_collapse_app hcol₀ (hH_mono i₀ β hβH1) (isOrdinalM_mem hα hβα)
    have hord_π0α : IsOrdinalM (π i₀ ⬝ₘ α) := isOrdinalM_collapse_app hcol₀ (hH_mono i₀ α hαH1) hα
    rcases (ord_sub_iff hord_π1β hord_π0β).mp hβ_le with hlt | heq
    · exact hord_π0α.1 (π i₀ ⬝ₘ β) hπ0_β_lt _ hlt
    · rw [heq]; exact hπ0_β_lt
  -- Now prove `π (succOrdM i₀) ⬝ₘ μ ⊆ₘ π i₀ ⬝ₘ xi` in 6 lines!
  have hπ1_μ_sub : (π (succOrdM i₀) ⬝ₘ μ) ⊆ₘ (π i₀ ⬝ₘ xi) := fun y hy => by
    rcases (isCollapseM_mem_app hcol₁ hμ_in_H1).mp hy with ⟨δ, hδH1, hδμ, rfl⟩
    have hδ_ord : IsOrdinalM δ := isOrdinalM_mem hμ_card.1 hδμ
    -- By `hx_gap`, `δ ∈ₘ xi`!
    have hδ_lt_xi : δ ∈ₘ xi := by
      rcases ord_trichotomy hδ_ord hxi_ord with hlt | heq | hgt
      · exact hlt
      · exact (hx_gap i₀ δ hi₀ (heq ▸ subM_refl δ) (hμ_eq ▸ hδμ) hδH1).elim
      · exact (hx_gap i₀ δ hi₀ (hδ_ord.1 xi hgt) (hμ_eq ▸ hδμ) hδH1).elim
    have hδ_le : (π (succOrdM i₀) ⬝ₘ δ) ⊆ₘ (π i₀ ⬝ₘ δ) := hπ1_le_π0 δ hδ_ord hδH1
    have hπ0_δ_lt : (π i₀ ⬝ₘ δ) ∈ₘ (π i₀ ⬝ₘ xi) :=
      (hcol₀.2.2 δ (hH_mono i₀ δ hδH1) xi hxi_in_H0).mp hδ_lt_xi
    have hord_π1δ : IsOrdinalM (π (succOrdM i₀) ⬝ₘ δ) := isOrdinalM_collapse_app hcol₁ hδH1 hδ_ord
    have hord_π0δ : IsOrdinalM (π i₀ ⬝ₘ δ) := isOrdinalM_collapse_app hcol₀ (hH_mono i₀ δ hδH1) hδ_ord
    have hord_π0xi : IsOrdinalM (π i₀ ⬝ₘ xi) := isOrdinalM_collapse_app hcol₀ hxi_in_H0 hxi_ord
    rcases (ord_sub_iff hord_π1δ hord_π0δ).mp hδ_le with hlt | heq
    · exact hord_π0xi.1 (π i₀ ⬝ₘ δ) hπ0_δ_lt _ hlt
    · rw [heq]; exact hπ0_δ_lt
  exact mem_irreflM (π i₀ ⬝ₘ xi) (hπ1_μ_sub _ hπ0_xi_lt_π1_μ)

end KoepkeInL

/-! ### 4. Main Theorems: Relative Consistency of `¬ E623` and Unconditional Unprovability -/

/-- **Relative Consistency of `¬ E623`**: if `ZFC` is consistent, then `ZFC + ¬ E623_sentence`
is consistent (witnessed by Gödel's constructible universe `LModel M`). -/
theorem erdos623_consistent_neg : Consistent ZFC → Consistent (insert (∼ E623_sentence) ZFC) := by
  rintro ⟨M⟩
  have : Nonempty (LModel M) := ⟨⟨emptyM M, InL_empty⟩⟩
  have : LModel M ⊨ ZFC := LModel_models_ZFC
  have : LModel M ⊨ insert (∼ E623_sentence) ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact LModel_not_models_E623 (M := M)
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert (∼ E623_sentence) ZFC) (LModel M)

/-- **Unconditional Unprovability of Erdős #623 in ZFC**: `ZFC ⊭ E623_sentence`. -/
theorem erdos623_not_provable : ¬ (ZFC ⊨ᵇ E623_sentence) := by
  rw [models_iff_not_consistent]
  exact not_not.mpr (erdos623_consistent_neg ZFC_consistent)

end Constructible
end Erdos623
