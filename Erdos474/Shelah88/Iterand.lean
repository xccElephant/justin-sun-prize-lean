/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Claim27

/-!
# `[Sh88]` §2 Iterand, Pure Ground-Model Conditions, and `Fact 2.2A`

Formalizes the concrete forcing iteration of Shelah (1988), *Was Sierpiński right? I*
(*Israel J. Math.* 62, §2, pp. 362–366), working directly with Shelah's dense subset
`P''_α` of pure ground-model finite partial functions ordered by coordinatewise inclusion:

- `cohenCondsM` (`2^{<ω}`), `sbCondsM` (`[ω₁]^{<ω}`), and `finPartFunsM α` (finite partial
  functions from `α` into `cohenCondsM ∪ sbCondsM`).
- Coordinatewise inclusion order `pleIter q p`, domain restriction `restrictSet p X`,
  bijection pushforward `pushCond f p`, and finite-chain union `unionFinConds F` (`Fact 2.2A`).
- `IsColorSpecM P β D`, `IsSBStageDataM P β data`, and `IsShelahIterM α Q`.
- `iterPoset Q j : ForcingPoset M`, restriction `restrictSet_mem_iter`, tail amalgamation
  `amalgamate_tail_mem_iter`, and top-coordinate square-bracket extension `extend_top_sb`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Condition Value Spaces and Finite Partial Functions -/

/-- `cohenCondsM` = `2^{<ω}` = `⋃_{n ∈ ω} funsM n 2`. -/
noncomputable def cohenCondsM (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  sUnionM (imageM (omegaM M) (DefFn2.fix_right defFn2_funsM (natToM M 2)))

lemma mem_cohenCondsM {s : M} :
    s ∈ₘ cohenCondsM M ↔ ∃ n : M, n ∈ₘ omegaM M ∧ IsFuncM s n (natToM M 2) := by
  dsimp only [cohenCondsM]
  rw [mem_sUnionM]
  constructor
  · rintro ⟨A, hA, hsA⟩
    rcases (mem_imageM _).mp hA with ⟨n, hn, rfl⟩
    exact ⟨n, hn, mem_funsM.mp hsA⟩
  · rintro ⟨n, hn, hs⟩
    exact ⟨funsM n (natToM M 2), (mem_imageM _).mpr ⟨n, hn, rfl⟩, mem_funsM.mpr hs⟩

lemma emptyM_mem_cohenCondsM : emptyM M ∈ₘ cohenCondsM M :=
  mem_cohenCondsM.mpr ⟨emptyM M, natToM_mem_omegaM 0,
    ⟨fun q hq => (notMem_emptyM q hq).elim, fun i hi => (notMem_emptyM i hi).elim⟩⟩

/-- `sbCondsM` = `[ω₁]^{<ω}` (finite subsets of `ω₁`). -/
noncomputable def sbCondsM (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  finSubM (succCardM (omegaM M))

lemma mem_sbCondsM {w : M} :
    w ∈ₘ sbCondsM M ↔ w ⊆ₘ succCardM (omegaM M) ∧ IsFiniteM w :=
  mem_finSubM

lemma emptyM_mem_sbCondsM : emptyM M ∈ₘ sbCondsM M :=
  mem_sbCondsM.mpr ⟨emptyM_sub _, isFiniteM_empty⟩

/-- Combined value space `cohenCondsM ∪ sbCondsM`. -/
noncomputable def valSpaceM (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  cohenCondsM M ∪ₘ sbCondsM M

/-- A set `p` is a partial function (functional set of ordered pairs): every `r ∈ p` is an
ordered pair and `(x, y₁) ∈ p ∧ (x, y₂) ∈ p → y₁ = y₂`. -/
def IsPartFuncM (p : M) : Prop :=
  (∀ r : M, r ∈ₘ p → ∃ a b : M, r = opairM a b) ∧
  (∀ a b₁ b₂ : M, opairM a b₁ ∈ₘ p → opairM a b₂ ∈ₘ p → b₁ = b₂)

/-- If `CardLeM A B` and `IsFiniteM B`, then `IsFiniteM A`. -/
lemma isFiniteM_of_cardLeM {A B : M} (hle : CardLeM A B) (hB : IsFiniteM B) : IsFiniteM A := by
  rw [isFiniteM_iff_cardM_mem_omegaM] at hB ⊢
  have hsub : cardM A ⊆ₘ cardM B := cardM_le_iff.mpr hle
  rcases (ord_sub_iff (cardM_isCardinal A).1 (cardM_isCardinal B).1).mp hsub with hlt | heq
  · exact omegaM_isOrdinal.1 (cardM B) hB (cardM A) hlt
  · exact heq.symm ▸ hB

lemma isFiniteM_singM (a : M) : IsFiniteM (singM a) := by
  have heq : singM a = insertM a (emptyM M) := extM fun z => by
    rw [mem_singM, mem_insertM]; exact ⟨Or.inl, fun h => h.elim id fun h' => (notMem_emptyM z h').elim⟩
  rw [heq]; exact isFiniteM_insert isFiniteM_empty

lemma def1_isPartFuncM : Def1 M (IsPartFuncM (M := M)) := by
  have c1 : Def1 M (fun p => ∀ r : M, r ∈ₘ p → ∃ a b : M, r = opairM a b) := by
    have h4 : Definable M (fun xs : Fin 4 → M => opairM (xs 2) (xs 3) = xs 1) :=
      defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)
    have hex : Definable M (fun xs : Fin 2 → M => ∃ a b : M, xs 1 = opairM a b) :=
      (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩⟩
    exact Definable.all ((Definable.mem 1 0).imp hex)
  have c2 : Def1 M (fun p => ∀ a b₁ b₂ : M, opairM a b₁ ∈ₘ p → opairM a b₂ ∈ₘ p → b₁ = b₂) := by
    have h6 : Definable M (fun xs : Fin 6 → M =>
        opairM (xs 1) (xs 2) = xs 4 ∧ opairM (xs 1) (xs 3) = xs 5 ∧ xs 4 ∈ₘ xs 0 ∧ xs 5 ∈ₘ xs 0) :=
      (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
        ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5)).and
          ((Definable.mem 4 0).and (Definable.mem 5 0)))
    have hprem : Definable M (fun xs : Fin 4 → M => opairM (xs 1) (xs 2) ∈ₘ xs 0 ∧ opairM (xs 1) (xs 3) ∈ₘ xs 0) :=
      (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs =>
        ⟨fun ⟨u, v, h1, h2, h3, h4⟩ => by
           have h1' : opairM (xs 1) (xs 2) = u := h1; have h2' : opairM (xs 1) (xs 3) = v := h2
           have h3' : u ∈ₘ xs 0 := h3; have h4' : v ∈ₘ xs 0 := h4
           exact ⟨h1' ▸ h3', h2' ▸ h4'⟩,
         fun ⟨h1, h2⟩ => ⟨opairM (xs 1) (xs 2), opairM (xs 1) (xs 3), rfl, rfl, h1, h2⟩⟩
    exact (Definable.all (Definable.all (Definable.all (hprem.imp (Definable.eq 2 3))))).iff_of_equiv fun xs =>
      ⟨fun h a b₁ b₂ h1 h2 => h a b₁ b₂ ⟨h1, h2⟩, fun h a b₁ b₂ ⟨h1, h2⟩ => h a b₁ b₂ h1 h2⟩
  exact c1.and c2

/-- `finPartFunsM α` = finite partial functions `p` with `domM p ⊆ α` and `ranM p ⊆ valSpaceM`. -/
noncomputable def finPartFunsM (α : M) : M :=
  sepM (finSubM (prodM α (valSpaceM M))) def1_isPartFuncM

lemma mem_finPartFunsM {α p : M} :
    p ∈ₘ finPartFunsM α ↔
      p ⊆ₘ prodM α (valSpaceM M) ∧ IsFiniteM p ∧ IsPartFuncM p := by
  dsimp only [finPartFunsM]
  rw [mem_sepM def1_isPartFuncM, mem_finSubM, and_assoc]

lemma isFuncM_of_finPartFunsM {α p : M} (hp : p ∈ₘ finPartFunsM α) :
    IsFuncM p (domM p) (valSpaceM M) := by
  rcases mem_finPartFunsM.mp hp with ⟨hsub, _, hpf⟩
  refine ⟨fun r hr => ?_, fun a ha => ?_⟩
  · rcases mem_prodM.mp (hsub r hr) with ⟨a, _, b, hb, rfl⟩
    exact opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨b, hr⟩, hb⟩
  · rcases mem_domM.mp ha with ⟨b, hab⟩
    exact ⟨b, (opairM_mem_prodM.mp (hsub _ hab)).2, hab, fun b' hb' => hpf.2 a b' b hb' hab⟩

lemma domM_sub_of_finPartFunsM {α p : M} (hp : p ∈ₘ finPartFunsM α) :
    domM p ⊆ₘ α := fun a ha => by
  rcases mem_domM.mp ha with ⟨b, hab⟩
  exact (opairM_mem_prodM.mp ((mem_finPartFunsM.mp hp).1 _ hab)).1

lemma domM_isFiniteM_of_finPartFunsM {α p : M} (hp : p ∈ₘ finPartFunsM α) :
    IsFiniteM (domM p) := by
  have hfin := (mem_finPartFunsM.mp hp).2.1
  have hf_ran : ∀ r : M, r ∈ₘ p → fstM r ∈ₘ domM p := fun r hr => by
    rcases (mem_finPartFunsM.mp hp).2.2.1 r hr with ⟨a, b, rfl⟩
    rw [fstM_opairM]; exact mem_domM.mpr ⟨b, hr⟩
  have hf_fn : IsFuncM (mkFuncM p defFn1_fstM) p (domM p) := isFuncM_mkFuncM defFn1_fstM hf_ran
  have hle : CardLeM (domM p) p := cardLeM_of_surj hf_fn fun a ha => by
    rcases mem_domM.mp ha with ⟨b, hab⟩
    exact ⟨opairM a b, hab, (appM_mkFuncM defFn1_fstM hf_ran hab).trans (fstM_opairM a b)⟩
  exact isFiniteM_of_cardLeM hle hfin

lemma emptyM_mem_finPartFunsM (α : M) : emptyM M ∈ₘ finPartFunsM α :=
  mem_finPartFunsM.mpr ⟨emptyM_sub _, isFiniteM_empty,
    ⟨fun r hr => (notMem_emptyM r hr).elim, fun _ _ _ h _ => (notMem_emptyM _ h).elim⟩⟩

lemma finPartFunsM_mono {α β p : M} (hαβ : α ⊆ₘ β) (hp : p ∈ₘ finPartFunsM α) :
    p ∈ₘ finPartFunsM β := by
  rcases mem_finPartFunsM.mp hp with ⟨hsub, hfin, hpf⟩
  exact mem_finPartFunsM.mpr ⟨fun r hr => by
    rcases mem_prodM.mp (hsub r hr) with ⟨a, ha, b, hb, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hαβ a ha, hb⟩, hfin, hpf⟩

lemma finPartFunsM_ext {α p q : M} (hp : p ∈ₘ finPartFunsM α) (hq : q ∈ₘ finPartFunsM α)
    (hdom : domM p = domM q) (happ : ∀ β : M, β ∈ₘ domM p → (p ⬝ₘ β) = (q ⬝ₘ β)) :
    p = q := by
  have hfp := isFuncM_of_finPartFunsM hp
  have hfq : IsFuncM q (domM p) (valSpaceM M) := hdom ▸ isFuncM_of_finPartFunsM hq
  exact func_extM hfp hfq happ

/-! ### 2. Coordinatewise Inclusion Order `pleIter`, Restriction `restrictSet`, and Pushforward `pushCond` -/

/-- Coordinatewise inclusion order on pure ground-model conditions: `q` is **stronger** than `p`. -/
def pleIter (q p : M) : Prop :=
  domM p ⊆ₘ domM q ∧ ∀ β : M, β ∈ₘ domM p → (p ⬝ₘ β) ⊆ₘ (q ⬝ₘ β)

lemma def2_pleIter : Def2 M (pleIter (M := M)) := by
  have c1 : Def2 M (fun q p => domM p ⊆ₘ domM q) := by
    have h4 : Definable M (fun xs : Fin 4 → M => domM (xs 1) = xs 2 ∧ domM (xs 0) = xs 3 ∧ xs 2 ⊆ₘ xs 3) :=
      (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
        ((defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
      ⟨fun ⟨d1, d2, h1, h2, h3⟩ => by have h1' : domM (xs 1) = d1 := h1; have h2' : domM (xs 0) = d2 := h2; dsimp only; rw [h1', h2']; exact h3,
       fun h => ⟨domM (xs 1), domM (xs 0), rfl, rfl, h⟩⟩
  have c2 : Def2 M (fun q p => ∀ β : M, β ∈ₘ domM p → (p ⬝ₘ β) ⊆ₘ (q ⬝ₘ β)) := by
    have h5 : Definable M (fun xs : Fin 5 → M =>
        (xs 1 ⬝ₘ xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 2) = xs 4 ∧ xs 3 ⊆ₘ xs 4) :=
      (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
        ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)))
    have hsub : Definable M (fun xs : Fin 3 → M => (xs 1 ⬝ₘ xs 2) ⊆ₘ (xs 0 ⬝ₘ xs 2)) :=
      (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
        ⟨fun ⟨v1, v2, h1, h2, h3⟩ => by have h1' : (xs 1 ⬝ₘ xs 2) = v1 := h1; have h2' : (xs 0 ⬝ₘ xs 2) = v2 := h2; rw [h1', h2']; exact h3,
         fun h => ⟨xs 1 ⬝ₘ xs 2, xs 0 ⬝ₘ xs 2, rfl, rfl, h⟩⟩
    have hdom : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ domM (xs 1)) := by
      have h4 : Definable M (fun ys : Fin 4 → M => domM (ys 1) = ys 3 ∧ ys 2 ∈ₘ ys 3) :=
        (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
          (Definable.mem 2 3)
      exact (Definable.ex h4).iff_of_equiv fun xs =>
        ⟨fun ⟨d, h1, h2⟩ => by have h1' : domM (xs 1) = d := h1; rw [h1']; exact h2,
         fun h => ⟨domM (xs 1), rfl, h⟩⟩
    exact Definable.all (hdom.imp hsub)
  exact c1.and c2

lemma pleIter_refl (p : M) : pleIter p p :=
  ⟨subM_refl _, fun _ _ => subM_refl _⟩

lemma pleIter_trans {r q p : M} (h1 : pleIter r q) (h2 : pleIter q p) : pleIter r p :=
  ⟨subM_trans h2.1 h1.1, fun β hβ => subM_trans (h2.2 β hβ) (h1.2 β (h2.1 β hβ))⟩

lemma pleIter_emptyM (p : M) : pleIter p (emptyM M) :=
  ⟨fun β hβ => by rcases mem_domM.mp hβ with ⟨_, h⟩; exact (notMem_emptyM _ h).elim,
   fun β hβ => by rcases mem_domM.mp hβ with ⟨_, h⟩; exact (notMem_emptyM _ h).elim⟩

/-- Restrict a partial function `p` to coordinates in `X`: `{(β, v) ∈ p | β ∈ X}`. -/
noncomputable def restrictSet (p X : M) : M :=
  sepM p (Def1.comp_fn defFn1_fstM (Def1.mem_const X))

lemma mem_restrictSet {p X r : M} :
    r ∈ₘ restrictSet p X ↔ r ∈ₘ p ∧ fstM r ∈ₘ X :=
  mem_sepM _

lemma opairM_mem_restrictSet {p X a b : M} :
    opairM a b ∈ₘ restrictSet p X ↔ opairM a b ∈ₘ p ∧ a ∈ₘ X := by
  rw [mem_restrictSet, fstM_opairM]

lemma domM_restrictSet {α p X : M} (_hp : p ∈ₘ finPartFunsM α) :
    domM (restrictSet p X) = (domM p ∩ₘ X) := extM fun a => by
  rw [mem_domM, mem_interM, mem_domM]
  constructor
  · rintro ⟨b, hab⟩
    rcases opairM_mem_restrictSet.mp hab with ⟨h1, h2⟩
    exact ⟨⟨b, h1⟩, h2⟩
  · rintro ⟨⟨b, h1⟩, h2⟩
    exact ⟨b, opairM_mem_restrictSet.mpr ⟨h1, h2⟩⟩

lemma restrictSet_mem_finPartFunsM {α p X : M} (hp : p ∈ₘ finPartFunsM α) :
    restrictSet p X ∈ₘ finPartFunsM α := by
  rcases mem_finPartFunsM.mp hp with ⟨hsub, hfin, hpf⟩
  have hsubp : restrictSet p X ⊆ₘ p := sepM_sub _
  exact mem_finPartFunsM.mpr ⟨subM_trans hsubp hsub, isFiniteM_of_subM hsubp hfin,
    ⟨fun r hr => hpf.1 r (hsubp r hr), fun a b₁ b₂ h1 h2 => hpf.2 a b₁ b₂ (hsubp _ h1) (hsubp _ h2)⟩⟩

lemma restrictSet_mem_finPartFunsM_of_sub {α β p X : M} (hp : p ∈ₘ finPartFunsM α) (hX : X ⊆ₘ β) :
    restrictSet p X ∈ₘ finPartFunsM β := by
  have hr : restrictSet p X ∈ₘ finPartFunsM α := restrictSet_mem_finPartFunsM hp
  rcases mem_finPartFunsM.mp hr with ⟨hsub, hfin, hpf⟩
  exact mem_finPartFunsM.mpr ⟨fun r hrm => by
    rcases mem_prodM.mp (hsub r hrm) with ⟨a, _, b, hb, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hX a (opairM_mem_restrictSet.mp hrm).2, hb⟩, hfin, hpf⟩

lemma appM_restrictSet {α p X β : M} (hp : p ∈ₘ finPartFunsM α)
    (hβp : β ∈ₘ domM p) (hβX : β ∈ₘ X) :
    (restrictSet p X ⬝ₘ β) = (p ⬝ₘ β) := by
  have hfr := isFuncM_of_finPartFunsM (restrictSet_mem_finPartFunsM (X := X) hp)
  have hfp := isFuncM_of_finPartFunsM hp
  have hmem : opairM β (p ⬝ₘ β) ∈ₘ restrictSet p X :=
    opairM_mem_restrictSet.mpr ⟨opairM_appM_mem hfp hβp, hβX⟩
  exact appM_eq_of_mem hfr hmem

lemma pleIter_restrictSet {α p X : M} (hp : p ∈ₘ finPartFunsM α) :
    pleIter p (restrictSet p X) := by
  refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
  · rw [domM_restrictSet hp] at hβ; exact (mem_interM.mp hβ).1
  · rw [domM_restrictSet hp] at hβ
    rcases mem_interM.mp hβ with ⟨h1, h2⟩
    rw [appM_restrictSet hp h1 h2]; exact subM_refl _

lemma pleIter_restrictSet_mono {α q p X : M}
    (hq : q ∈ₘ finPartFunsM α) (hp : p ∈ₘ finPartFunsM α) (hqp : pleIter q p) :
    pleIter (restrictSet q X) (restrictSet p X) := by
  refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
  · rw [domM_restrictSet hp] at hβ; rw [domM_restrictSet hq]
    exact mem_interM.mpr ⟨hqp.1 β (mem_interM.mp hβ).1, (mem_interM.mp hβ).2⟩
  · rw [domM_restrictSet hp] at hβ
    rcases mem_interM.mp hβ with ⟨h1, h2⟩
    rw [appM_restrictSet hp h1 h2, appM_restrictSet hq (hqp.1 β h1) h2]
    exact hqp.2 β h1

lemma restrictSet_restrictSet (p X Y : M) :
    restrictSet (restrictSet p X) Y = restrictSet p (X ∩ₘ Y) := extM fun r => by
  rw [mem_restrictSet, mem_restrictSet, mem_restrictSet, mem_interM, and_assoc]

lemma restrictSet_eq_self {α p X : M} (hp : p ∈ₘ finPartFunsM α) (hsub : domM p ⊆ₘ X) :
    restrictSet p X = p := extM fun r => by
  rw [mem_restrictSet]
  refine ⟨fun h => h.1, fun hr => ⟨hr, ?_⟩⟩
  rcases (mem_finPartFunsM.mp hp).2.2.1 r hr with ⟨a, b, rfl⟩
  rw [fstM_opairM]; exact hsub a (mem_domM.mpr ⟨b, hr⟩)

lemma defFn1_pushPair (f : M) : DefFn1 M (fun q => opairM (f ⬝ₘ fstM q) (sndM q)) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      (f ⬝ₘ fstM (xs 0)) = xs 2 ∧ sndM (xs 0) = xs 3 ∧ opairM (xs 2) (xs 3) = xs 1) :=
    ((DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM f)).reindex
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
      ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
        (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
  exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by
       have h1' : (f ⬝ₘ fstM (xs 0)) = a := h1; have h2' : sndM (xs 0) = b := h2; have h3' : opairM a b = xs 1 := h3
       dsimp only; rw [h1', h2', h3'],
     fun h => ⟨f ⬝ₘ fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩⟩

/-- Push a partial function `p` forward along a function `f` on its domain:
`{(f ⬝ₘ β, v) | (β, v) ∈ p}`. -/
noncomputable def pushCond (f p : M) : M :=
  imageM p (defFn1_pushPair f)

lemma mem_pushCond {f p r : M} :
    r ∈ₘ pushCond f p ↔ ∃ q : M, q ∈ₘ p ∧ opairM (f ⬝ₘ fstM q) (sndM q) = r :=
  mem_imageM (defFn1_pushPair f)

lemma opairM_mem_pushCond {α f X Y p b v : M}
    (hp : p ∈ₘ finPartFunsM α) (_hf : IsInjM f X Y) (_hdom : domM p ⊆ₘ X) :
    opairM b v ∈ₘ pushCond f p ↔ ∃ a : M, a ∈ₘ domM p ∧ (f ⬝ₘ a) = b ∧ opairM a v ∈ₘ p := by
  rw [mem_pushCond]
  constructor
  · rintro ⟨q, hqp, hqeq⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q hqp with ⟨a, v', rfl⟩
    rw [fstM_opairM, sndM_opairM] at hqeq
    rcases opairM_inj hqeq with ⟨hfa, rfl⟩
    exact ⟨a, mem_domM.mpr ⟨v', hqp⟩, hfa, hqp⟩
  · rintro ⟨a, _, hfa, hav⟩
    exact ⟨opairM a v, hav, by rw [fstM_opairM, sndM_opairM, hfa]⟩

lemma pushCond_mem_finPartFunsM {α β f X Y p : M}
    (hp : p ∈ₘ finPartFunsM α) (hf : IsInjM f X Y) (hdom : domM p ⊆ₘ X) (hY : Y ⊆ₘ β) :
    pushCond f p ∈ₘ finPartFunsM β := by
  rcases mem_finPartFunsM.mp hp with ⟨hsub, hfin, hpf⟩
  refine mem_finPartFunsM.mpr ⟨fun r hr => ?_, ?_, ⟨fun r hr => ?_, fun b v₁ v₂ h1 h2 => ?_⟩⟩
  · rcases mem_pushCond.mp hr with ⟨q, hqp, rfl⟩
    rcases hpf.1 q hqp with ⟨a, v, rfl⟩
    rw [fstM_opairM, sndM_opairM]
    have haX : a ∈ₘ X := hdom a (mem_domM.mpr ⟨v, hqp⟩)
    exact opairM_mem_prodM.mpr ⟨hY _ (appM_mem hf.1 haX), (opairM_mem_prodM.mp (hsub _ hqp)).2⟩
  · have hran : ∀ q : M, q ∈ₘ p → opairM (f ⬝ₘ fstM q) (sndM q) ∈ₘ pushCond f p := fun q hq =>
      mem_pushCond.mpr ⟨q, hq, rfl⟩
    have hfn : IsFuncM (mkFuncM p (defFn1_pushPair f)) p (pushCond f p) :=
      isFuncM_mkFuncM (defFn1_pushPair f) hran
    exact isFiniteM_of_cardLeM (cardLeM_of_surj hfn fun r hr => by
      rcases mem_pushCond.mp hr with ⟨q, hqp, rfl⟩
      exact ⟨q, hqp, appM_mkFuncM (defFn1_pushPair f) hran hqp⟩) hfin
  · rcases mem_pushCond.mp hr with ⟨q, _, rfl⟩
    exact ⟨f ⬝ₘ fstM q, sndM q, rfl⟩
  · rcases (opairM_mem_pushCond hp hf hdom).mp h1 with ⟨a₁, ha₁, hfa₁, hav₁⟩
    rcases (opairM_mem_pushCond hp hf hdom).mp h2 with ⟨a₂, ha₂, hfa₂, hav₂⟩
    have haeq : a₁ = a₂ := hf.2 a₁ (hdom a₁ ha₁) a₂ (hdom a₂ ha₂) (hfa₁.trans hfa₂.symm)
    exact hpf.2 a₁ v₁ v₂ hav₁ (haeq ▸ hav₂)

lemma domM_pushCond {α f X Y p : M}
    (hp : p ∈ₘ finPartFunsM α) (hf : IsInjM f X Y) (hdom : domM p ⊆ₘ X) :
    ∀ b : M, b ∈ₘ domM (pushCond f p) ↔ ∃ a : M, a ∈ₘ domM p ∧ (f ⬝ₘ a) = b := fun b => by
  rw [mem_domM]
  constructor
  · rintro ⟨v, hbv⟩
    rcases (opairM_mem_pushCond hp hf hdom).mp hbv with ⟨a, ha, hfa, _⟩
    exact ⟨a, ha, hfa⟩
  · rintro ⟨a, ha, hfa⟩
    rcases mem_domM.mp ha with ⟨v, hav⟩
    exact ⟨v, (opairM_mem_pushCond hp hf hdom).mpr ⟨a, ha, hfa, hav⟩⟩

lemma domM_pushCond_sub {α f X Y p : M}
    (hp : p ∈ₘ finPartFunsM α) (hf : IsInjM f X Y) (hdom : domM p ⊆ₘ X) :
    domM (pushCond f p) ⊆ₘ Y := fun b hb => by
  rcases (domM_pushCond hp hf hdom b).mp hb with ⟨a, ha, rfl⟩
  exact appM_mem hf.1 (hdom a ha)

lemma appM_pushCond {α β f X Y p a : M}
    (hp : p ∈ₘ finPartFunsM α) (hf : IsInjM f X Y) (hdom : domM p ⊆ₘ X) (hY : Y ⊆ₘ β)
    (ha : a ∈ₘ domM p) :
    (pushCond f p ⬝ₘ (f ⬝ₘ a)) = (p ⬝ₘ a) := by
  have hfp := isFuncM_of_finPartFunsM hp
  have hfq := isFuncM_of_finPartFunsM (pushCond_mem_finPartFunsM hp hf hdom hY)
  have hmem : opairM (f ⬝ₘ a) (p ⬝ₘ a) ∈ₘ pushCond f p :=
    (opairM_mem_pushCond hp hf hdom).mpr ⟨a, ha, rfl, opairM_appM_mem hfp ha⟩
  exact appM_eq_of_mem hfq hmem

lemma pushCond_pleIter {α β f X Y q p : M}
    (hq : q ∈ₘ finPartFunsM α) (hp : p ∈ₘ finPartFunsM α)
    (hf : IsInjM f X Y) (hdomq : domM q ⊆ₘ X) (hY : Y ⊆ₘ β)
    (hqp : pleIter q p) :
    pleIter (pushCond f q) (pushCond f p) := by
  have hdomp : domM p ⊆ₘ X := subM_trans hqp.1 hdomq
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases (domM_pushCond hp hf hdomp b).mp hb with ⟨a, ha, rfl⟩
    exact (domM_pushCond hq hf hdomq _).mpr ⟨a, hqp.1 a ha, rfl⟩
  · rcases (domM_pushCond hp hf hdomp b).mp hb with ⟨a, ha, rfl⟩
    rw [appM_pushCond hp hf hdomp hY ha, appM_pushCond hq hf hdomq hY (hqp.1 a ha)]
    exact hqp.2 a ha

lemma pushCond_id {α f X p : M}
    (hp : p ∈ₘ finPartFunsM α) (hdom : domM p ⊆ₘ X)
    (hid : ∀ a : M, a ∈ₘ X → (f ⬝ₘ a) = a) :
    pushCond f p = p := extM fun r => by
  rw [mem_pushCond]
  constructor
  · rintro ⟨q, hqp, rfl⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q hqp with ⟨a, v, rfl⟩
    rw [fstM_opairM, sndM_opairM, hid a (hdom a (mem_domM.mpr ⟨v, hqp⟩))]; exact hqp
  · intro hr
    rcases (mem_finPartFunsM.mp hp).2.2.1 r hr with ⟨a, v, rfl⟩
    exact ⟨opairM a v, hr, by rw [fstM_opairM, sndM_opairM, hid a (hdom a (mem_domM.mpr ⟨v, hr⟩))]⟩

lemma pushCond_comp {α f g X Y p : M}
    (hp : p ∈ₘ finPartFunsM α) (hdom : domM p ⊆ₘ X)
    (hfg : ∀ a : M, a ∈ₘ X → (g ⬝ₘ (f ⬝ₘ a)) = (Y ⬝ₘ a)) :
    pushCond g (pushCond f p) = pushCond Y p := extM fun r => by
  rw [mem_pushCond, mem_pushCond]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases mem_pushCond.mp hq with ⟨q₀, hq₀, rfl⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q₀ hq₀ with ⟨a, v, rfl⟩
    rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM]
    exact ⟨opairM a v, hq₀, by rw [fstM_opairM, sndM_opairM, hfg a (hdom a (mem_domM.mpr ⟨v, hq₀⟩))]⟩
  · rintro ⟨q₀, hq₀, rfl⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q₀ hq₀ with ⟨a, v, rfl⟩
    rw [fstM_opairM, sndM_opairM]
    refine ⟨opairM (f ⬝ₘ a) v, mem_pushCond.mpr ⟨opairM a v, hq₀, by rw [fstM_opairM, sndM_opairM]⟩, ?_⟩
    rw [fstM_opairM, sndM_opairM, hfg a (hdom a (mem_domM.mpr ⟨v, hq₀⟩))]

lemma pushCond_congr {α f g p : M}
    (hp : p ∈ₘ finPartFunsM α) (heq : ∀ a : M, a ∈ₘ domM p → (f ⬝ₘ a) = (g ⬝ₘ a)) :
    pushCond f p = pushCond g p := extM fun r => by
  rw [mem_pushCond, mem_pushCond]
  constructor
  · rintro ⟨q, hqp, rfl⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q hqp with ⟨a, v, rfl⟩
    refine ⟨opairM a v, hqp, ?_⟩
    rw [fstM_opairM, sndM_opairM, heq a (mem_domM.mpr ⟨v, hqp⟩)]
  · rintro ⟨q, hqp, rfl⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q hqp with ⟨a, v, rfl⟩
    refine ⟨opairM a v, hqp, ?_⟩
    rw [fstM_opairM, sndM_opairM, heq a (mem_domM.mpr ⟨v, hqp⟩)]

lemma pushCond_restrictSet {α f X Y Z W p : M}
    (hp : p ∈ₘ finPartFunsM α) (_hf : IsInjM f X Y) (hdom : domM p ⊆ₘ X)
    (hZW : ∀ a : M, a ∈ₘ X → (a ∈ₘ Z ↔ (f ⬝ₘ a) ∈ₘ W)) :
    pushCond f (restrictSet p Z) = restrictSet (pushCond f p) W := extM fun r => by
  rw [mem_pushCond, mem_restrictSet, mem_pushCond]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases mem_restrictSet.mp hq with ⟨hqp, hqZ⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q hqp with ⟨a, v, rfl⟩
    rw [fstM_opairM] at hqZ
    rw [fstM_opairM, sndM_opairM, fstM_opairM]
    exact ⟨⟨opairM a v, hqp, by rw [fstM_opairM, sndM_opairM]⟩,
      (hZW a (hdom a (mem_domM.mpr ⟨v, hqp⟩))).mp hqZ⟩
  · rintro ⟨⟨q, hqp, rfl⟩, hW⟩
    rcases (mem_finPartFunsM.mp hp).2.2.1 q hqp with ⟨a, v, rfl⟩
    rw [fstM_opairM, fstM_opairM] at hW
    exact ⟨opairM a v, opairM_mem_restrictSet.mpr ⟨hqp, (hZW a (hdom a (mem_domM.mpr ⟨v, hqp⟩))).mpr hW⟩,
      by rw [fstM_opairM, sndM_opairM]⟩

/-! ### 3. Finite Chain Union `unionFinConds` (`Fact 2.2A`) -/

noncomputable def unionValAt (F β : M) : M :=
  sUnionM (imageM (sepM F (Def1.comp_fn defFn1_domM (Def1.of_def2_left β Def2.mem)))
    (DefFn2.fix_right defFn2_appM β))

lemma defFn1_unionValAt (F : M) : DefFn1 M (unionValAt F) := by
  have hval : Def3 M (fun β y z => z ∈ₘ y ↔ ∃ p : M, p ∈ₘ F ∧ β ∈ₘ domM p ∧ z ∈ₘ (p ⬝ₘ β)) := by
    have hr : Def3 M (fun β _ z => ∃ p : M, p ∈ₘ F ∧ β ∈ₘ domM p ∧ z ∈ₘ (p ⬝ₘ β)) := by
      have h6 : Definable M (fun xs : Fin 6 → M =>
          xs 3 ∈ₘ F ∧ domM (xs 3) = xs 4 ∧ xs 0 ∈ₘ xs 4 ∧ (xs 3 ⬝ₘ xs 0) = xs 5 ∧ xs 2 ∈ₘ xs 5) :=
        ((Def1.mem_const F).reindex (fun _ : Fin 1 => 3)).and
          ((defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
            ((Definable.mem 0 4).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 5)).and
                (Definable.mem 2 5))))
      exact (Definable.ex (Definable.ex (Definable.ex h6))).iff_of_equiv fun xs =>
        ⟨fun ⟨p, d, v, h1, h2, h3, h4, h5⟩ => by
           have h1' : p ∈ₘ F := h1; have h2' : domM p = d := h2; have h3' : xs 0 ∈ₘ d := h3
           have h4' : (p ⬝ₘ xs 0) = v := h4; have h5' : xs 2 ∈ₘ v := h5
           exact ⟨p, h1', h2' ▸ h3', h4' ▸ h5'⟩,
         fun ⟨p, h1, h2, h3⟩ => ⟨p, domM p, p ⬝ₘ xs 0, h1, rfl, h2, rfl, h3⟩⟩
    exact (Def3.of_def2_12 Def2.mem.swap).iff hr
  exact (Def2.all_of_def3 hval).iff_of_equiv fun β y => by
    constructor
    · intro hy; apply extM; intro z; dsimp only [unionValAt]; rw [mem_sUnionM, hy z]
      constructor
      · rintro ⟨v, hv, hzv⟩
        rcases (mem_imageM _).mp hv with ⟨p, hp, rfl⟩
        exact ⟨p, ((mem_sepM _).mp hp).1, ((mem_sepM _).mp hp).2, hzv⟩
      · rintro ⟨p, hpF, hβp, hzv⟩
        exact ⟨p ⬝ₘ β, (mem_imageM _).mpr ⟨p, (mem_sepM _).mpr ⟨hpF, hβp⟩, rfl⟩, hzv⟩
    · intro heq z; rw [← heq]; dsimp only [unionValAt]; rw [mem_sUnionM]
      constructor
      · rintro ⟨v, hv, hzv⟩
        rcases (mem_imageM _).mp hv with ⟨p, hp, rfl⟩
        exact ⟨p, ((mem_sepM _).mp hp).1, ((mem_sepM _).mp hp).2, hzv⟩
      · rintro ⟨p, hpF, hβp, hzv⟩
        exact ⟨p ⬝ₘ β, (mem_imageM _).mpr ⟨p, (mem_sepM _).mpr ⟨hpF, hβp⟩, rfl⟩, hzv⟩

/-- Coordinatewise union of a finite set `F` of pairwise coordinatewise comparable conditions
in `finPartFunsM α`. -/
noncomputable def unionFinConds (F : M) : M :=
  mkFuncM (sUnionM (imageM F defFn1_domM)) (defFn1_unionValAt F)

/-- Helper: every finite nonempty chain of sets under `⊆ₘ` has a maximum element. -/
lemma fin_chain_has_max {S : M} (hfin : IsFiniteM S) (hne : ∃ x : M, x ∈ₘ S)
    (hchain : ∀ x y : M, x ∈ₘ S → y ∈ₘ S → x ⊆ₘ y ∨ y ⊆ₘ x) :
    ∃ m : M, m ∈ₘ S ∧ ∀ x : M, x ∈ₘ S → x ⊆ₘ m := by
  have hQ : Def1 M (fun k => ∀ f A : M, IsFuncM f k A →
      (∀ x : M, x ∈ₘ A → ∃ i : M, i ∈ₘ k ∧ (f ⬝ₘ i) = x) →
      (∃ x : M, x ∈ₘ A) →
      (∀ x y : M, x ∈ₘ A → y ∈ₘ A → x ⊆ₘ y ∨ y ⊆ₘ x) →
      ∃ m : M, m ∈ₘ A ∧ ∀ x : M, x ∈ₘ A → x ⊆ₘ m) := by
    -- 0=k, 1=f, 2=A
    have hfn : Definable M (fun xs : Fin 3 → M => IsFuncM (xs 1) (xs 0) (xs 2)) :=
      def3_isFuncM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2)
    have hsurj : Definable M (fun xs : Fin 3 → M => ∀ x : M, x ∈ₘ xs 2 → ∃ i : M, i ∈ₘ xs 0 ∧ (xs 1 ⬝ₘ i) = x) :=
      Definable.all ((Definable.mem 3 2).imp (Definable.ex ((Definable.mem 4 0).and
        (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 3)))))
    have hne_d : Definable M (fun xs : Fin 3 → M => ∃ x : M, x ∈ₘ xs 2) :=
      Definable.ex (Definable.mem 3 2)
    have hch : Definable M (fun xs : Fin 3 → M => ∀ x y : M, x ∈ₘ xs 2 → y ∈ₘ xs 2 → x ⊆ₘ y ∨ y ⊆ₘ x) :=
      Definable.all (Definable.all ((Definable.mem 3 2).imp ((Definable.mem 4 2).imp
        ((def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).or
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3))))))
    have hmax : Definable M (fun xs : Fin 3 → M => ∃ m : M, m ∈ₘ xs 2 ∧ ∀ x : M, x ∈ₘ xs 2 → x ⊆ₘ m) :=
      Definable.ex ((Definable.mem 3 2).and (Definable.all ((Definable.mem 4 2).imp
        (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3)))))
    exact Definable.all (Definable.all (hfn.imp (hsurj.imp (hne_d.imp (hch.imp hmax)))))
  obtain ⟨f₀, hf₀⟩ := cardM_cardEq S
  exact omegaM_ind hQ
    (fun f A _ hsurj ⟨x, hx⟩ _ => by
      obtain ⟨i, hi, _⟩ := hsurj x hx; exact (notMem_emptyM i hi).elim)
    (fun n hn ih f A hf hsurj _ hch => by
      have hfn_mem : (f ⬝ₘ n) ∈ₘ A := appM_mem hf (mem_succOrdM.mpr (Or.inl rfl))
      by_cases hn0 : n = emptyM M
      · refine ⟨f ⬝ₘ n, hfn_mem, fun x hx => ?_⟩
        obtain ⟨i, hi, rfl⟩ := hsurj x hx
        rcases mem_succOrdM.mp hi with rfl | hlt
        · exact subM_refl _
        · exact (notMem_emptyM i (hn0 ▸ hlt)).elim
      · let A' := ranM (restrictM f n)
        have hf' : IsFuncM (restrictM f n) n A' := by
          have hr := isFuncM_restrict hf (fun i hi => mem_succOrdM.mpr (Or.inr hi))
          exact ⟨fun q hq => by rcases mem_prodM.mp (hr.1 q hq) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hq⟩⟩,
            fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hr.2 i hi; exact ⟨y, mem_ranM.mpr ⟨i, hiy⟩, hiy, hu⟩⟩
        have hA'_sub : A' ⊆ₘ A := fun y hy => by
          rcases mem_ranM.mp hy with ⟨i, hiy⟩
          exact (opairM_mem_prodM.mp ((isFuncM_restrict hf (fun j hj => mem_succOrdM.mpr (Or.inr hj))).1 _ hiy)).2
        have h0n : emptyM M ∈ₘ n := by
          rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hn) with hlt | heq | hgt
          · exact hlt
          · exact (hn0 heq.symm).elim
          · exact (notMem_emptyM _ hgt).elim
        obtain ⟨m', hm', hm'_max⟩ := ih (restrictM f n) A' hf'
          (fun y hy => by
            rcases mem_ranM.mp hy with ⟨i, hiy⟩
            have hi := (opairM_mem_prodM.mp (hf'.1 _ hiy)).1
            exact ⟨i, hi, appM_eq_of_mem hf' hiy⟩)
          ⟨restrictM f n ⬝ₘ emptyM M, appM_mem hf' h0n⟩
          (fun a b ha hb => hch a b (hA'_sub a ha) (hA'_sub b hb))
        have hA_cov : ∀ x : M, x ∈ₘ A → x = (f ⬝ₘ n) ∨ x ∈ₘ A' := fun x hx => by
          obtain ⟨i, hi, rfl⟩ := hsurj x hx
          rcases mem_succOrdM.mp hi with rfl | hin
          · exact Or.inl rfl
          · exact Or.inr (by rw [← appM_restrict hf (fun j hj => mem_succOrdM.mpr (Or.inr hj)) hin]; exact appM_mem hf' hin)
        rcases hch (f ⬝ₘ n) m' hfn_mem (hA'_sub m' hm') with hle | hge
        · exact ⟨m', hA'_sub m' hm', fun x hx => (hA_cov x hx).elim (· ▸ hle) (hm'_max x)⟩
        · exact ⟨f ⬝ₘ n, hfn_mem, fun x hx => (hA_cov x hx).elim (· ▸ subM_refl _) (fun hx' => subM_trans (hm'_max x hx') hge)⟩)
    (cardM S) (isFiniteM_iff_cardM_mem_omegaM.mp hfin) f₀ S hf₀.1.1
    (fun x hx => hf₀.2 x hx) hne hchain

lemma unionFinConds_spec {α F : M}
    (hF_sub : F ⊆ₘ finPartFunsM α) (hF_fin : IsFiniteM F)
    (hcomp : ∀ p₁ p₂ : M, p₁ ∈ₘ F → p₂ ∈ₘ F → ∀ β : M, β ∈ₘ domM p₁ → β ∈ₘ domM p₂ →
      (p₁ ⬝ₘ β) ⊆ₘ (p₂ ⬝ₘ β) ∨ (p₂ ⬝ₘ β) ⊆ₘ (p₁ ⬝ₘ β)) :
    unionFinConds F ∈ₘ finPartFunsM α ∧
    domM (unionFinConds F) = sUnionM (imageM F defFn1_domM) ∧
    (∀ β : M, β ∈ₘ domM (unionFinConds F) →
      ∃ p : M, p ∈ₘ F ∧ β ∈ₘ domM p ∧ (unionFinConds F ⬝ₘ β) = (p ⬝ₘ β)) ∧
    (∀ p : M, p ∈ₘ F → pleIter (unionFinConds F) p) := by
  set D := sUnionM (imageM F defFn1_domM)
  have hD_sub : D ⊆ₘ α := fun β hβ => by
    rcases mem_sUnionM.mp hβ with ⟨A, hA, hβA⟩
    rcases (mem_imageM defFn1_domM).mp hA with ⟨p, hpF, rfl⟩
    exact domM_sub_of_finPartFunsM (hF_sub p hpF) β hβA
  have hD_fin : IsFiniteM D := by
    have himg_ran : ∀ p : M, p ∈ₘ F → domM p ∈ₘ imageM F defFn1_domM := fun p hp =>
      (mem_imageM defFn1_domM).mpr ⟨p, hp, rfl⟩
    have himg_fin : IsFiniteM (imageM F defFn1_domM) :=
      isFiniteM_of_cardLeM (cardLeM_of_surj (isFuncM_mkFuncM defFn1_domM himg_ran) fun A hA => by
        rcases (mem_imageM defFn1_domM).mp hA with ⟨p, hpF, rfl⟩
        exact ⟨p, hpF, appM_mkFuncM defFn1_domM himg_ran hpF⟩) hF_fin
    exact isFiniteM_sUnion_fin himg_fin fun A hA => by
      rcases (mem_imageM defFn1_domM).mp hA with ⟨p, hpF, rfl⟩
      exact domM_isFiniteM_of_finPartFunsM (hF_sub p hpF)
  -- For each `β ∈ D`, the chain `{p ⬝ₘ β | p ∈ F ∧ β ∈ domM p}` has a max element `p* ⬝ₘ β`!
  have hmax_at : ∀ β : M, β ∈ₘ D →
      ∃ p : M, p ∈ₘ F ∧ β ∈ₘ domM p ∧ unionValAt F β = (p ⬝ₘ β) := fun β hβ => by
    let Fβ := sepM F (Def1.comp_fn defFn1_domM (Def1.of_def2_left β Def2.mem))
    let Vβ := imageM Fβ (DefFn2.fix_right defFn2_appM β)
    have hFβ_fin : IsFiniteM Fβ := isFiniteM_of_subM (sepM_sub _) hF_fin
    have hVβ_ran : ∀ p : M, p ∈ₘ Fβ → (p ⬝ₘ β) ∈ₘ Vβ := fun p hp => (mem_imageM _).mpr ⟨p, hp, rfl⟩
    have hVβ_fin : IsFiniteM Vβ :=
      isFiniteM_of_cardLeM (cardLeM_of_surj (isFuncM_mkFuncM (DefFn2.fix_right defFn2_appM β) hVβ_ran) fun v hv => by
        rcases (mem_imageM _).mp hv with ⟨p, hp, rfl⟩
        exact ⟨p, hp, appM_mkFuncM (DefFn2.fix_right defFn2_appM β) hVβ_ran hp⟩) hFβ_fin
    have hVβ_ne : ∃ v : M, v ∈ₘ Vβ := by
      rcases mem_sUnionM.mp hβ with ⟨A, hA, hβA⟩
      rcases (mem_imageM defFn1_domM).mp hA with ⟨p, hpF, rfl⟩
      exact ⟨p ⬝ₘ β, (mem_imageM _).mpr ⟨p, (mem_sepM _).mpr ⟨hpF, hβA⟩, rfl⟩⟩
    have hVβ_ch : ∀ v₁ v₂ : M, v₁ ∈ₘ Vβ → v₂ ∈ₘ Vβ → v₁ ⊆ₘ v₂ ∨ v₂ ⊆ₘ v₁ := fun v₁ v₂ hv₁ hv₂ => by
      rcases (mem_imageM _).mp hv₁ with ⟨p₁, hp₁, rfl⟩
      rcases (mem_imageM _).mp hv₂ with ⟨p₂, hp₂, rfl⟩
      exact hcomp p₁ p₂ ((mem_sepM _).mp hp₁).1 ((mem_sepM _).mp hp₂).1 β ((mem_sepM _).mp hp₁).2 ((mem_sepM _).mp hp₂).2
    obtain ⟨m, hmV, hm_max⟩ := fin_chain_has_max hVβ_fin hVβ_ne hVβ_ch
    rcases (mem_imageM _).mp hmV with ⟨p, hp, rfl⟩
    refine ⟨p, ((mem_sepM _).mp hp).1, ((mem_sepM _).mp hp).2, extM fun z => ?_⟩
    dsimp only [unionValAt]; rw [mem_sUnionM]
    exact ⟨fun ⟨v, hv, hzv⟩ => hm_max v hv z hzv, fun hz => ⟨p ⬝ₘ β, hmV, hz⟩⟩
  have hu_ran : ∀ β : M, β ∈ₘ D → unionValAt F β ∈ₘ valSpaceM M := fun β hβ => by
    obtain ⟨p, hpF, hβp, heq⟩ := hmax_at β hβ
    rw [heq]; exact appM_mem (isFuncM_of_finPartFunsM (hF_sub p hpF)) hβp
  have hu_fn : IsFuncM (unionFinConds F) D (valSpaceM M) :=
    isFuncM_mkFuncM (defFn1_unionValAt F) hu_ran
  have hu_dom : domM (unionFinConds F) = D := extM fun β => by
    rw [mem_domM]
    constructor
    · rintro ⟨v, hβv⟩; exact (opairM_mem_prodM.mp (hu_fn.1 _ hβv)).1
    · intro hβ; exact ⟨unionFinConds F ⬝ₘ β, opairM_appM_mem hu_fn hβ⟩
  have hu_fin : IsFiniteM (unionFinConds F) := by
    have hpair_def : DefFn1 M (fun β => opairM β (unionFinConds F ⬝ₘ β)) := by
      have h3 : Definable M (fun xs : Fin 3 → M => (unionFinConds F ⬝ₘ xs 0) = xs 2 ∧ opairM (xs 0) (xs 2) = xs 1) :=
        ((DefFn2.fix_left defFn2_appM (unionFinConds F)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1))
      exact (Definable.ex h3).iff_of_equiv fun xs =>
        ⟨fun ⟨v, h1, h2⟩ => by have h1' : (unionFinConds F ⬝ₘ xs 0) = v := h1; dsimp only; rw [h1']; exact h2,
         fun h => ⟨unionFinConds F ⬝ₘ xs 0, rfl, h⟩⟩
    have hpair_ran : ∀ β : M, β ∈ₘ D → opairM β (unionFinConds F ⬝ₘ β) ∈ₘ unionFinConds F := fun β hβ =>
      opairM_appM_mem hu_fn hβ
    have hfn := isFuncM_mkFuncM hpair_def hpair_ran
    exact isFiniteM_of_cardLeM (cardLeM_of_surj hfn fun r hr => by
      rcases mem_prodM.mp (hu_fn.1 r hr) with ⟨β, hβ, v, _, rfl⟩
      exact ⟨β, hβ, (appM_mkFuncM hpair_def hpair_ran hβ).trans (by rw [appM_eq_of_mem hu_fn hr])⟩) hD_fin
  have hu_mem : unionFinConds F ∈ₘ finPartFunsM α := mem_finPartFunsM.mpr
    ⟨fun r hr => by rcases mem_prodM.mp (hu_fn.1 r hr) with ⟨β, hβ, v, hv, rfl⟩; exact opairM_mem_prodM.mpr ⟨hD_sub β hβ, hv⟩,
     hu_fin,
     ⟨fun r hr => by rcases mem_prodM.mp (hu_fn.1 r hr) with ⟨β, _, v, _, rfl⟩; exact ⟨β, v, rfl⟩,
      fun β v₁ v₂ h1 h2 => (appM_eq_of_mem hu_fn h1).symm.trans (appM_eq_of_mem hu_fn h2)⟩⟩
  refine ⟨hu_mem, hu_dom, fun β hβ => ?_, fun p hpF => ?_⟩
  · rw [hu_dom] at hβ
    obtain ⟨p, hpF, hβp, heq⟩ := hmax_at β hβ
    refine ⟨p, hpF, hβp, (appM_mkFuncM (defFn1_unionValAt F) hu_ran hβ).trans heq⟩
  · refine ⟨fun β hβ => by rw [hu_dom]; exact mem_sUnionM.mpr ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, hpF, rfl⟩, hβ⟩,
      fun β hβ => ?_⟩
    have hβD : β ∈ₘ D := mem_sUnionM.mpr ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, hpF, rfl⟩, hβ⟩
    change (p ⬝ₘ β) ⊆ₘ (mkFuncM D (defFn1_unionValAt F) ⬝ₘ β)
    rw [appM_mkFuncM (defFn1_unionValAt F) hu_ran hβD]
    exact fun z hz => mem_sUnionM.mpr ⟨p ⬝ₘ β, (mem_imageM _).mpr ⟨p, (mem_sepM _).mpr ⟨hpF, hβ⟩, rfl⟩, hz⟩

/-! ### 4. Coloring Specs, Square-Bracket Stage Data, and Shelah Iterations -/

/-- A forcing-independent coloring specification `D ⊆ (β × β) × (3 × P)` encoding
`p ⊩_P "d(γ₁, γ₂) = k"`. -/
def IsColorSpecM (P β D : M) : Prop :=
  D ⊆ₘ prodM (prodM β β) (prodM (natToM M 3) P) ∧
  (∀ γ₁ γ₂ k p q : M, opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ D → q ∈ₘ P → pleIter q p →
    opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ D) ∧
  (∀ γ₁ γ₂ k₁ k₂ p : M, opairM (opairM γ₁ γ₂) (opairM k₁ p) ∈ₘ D →
    opairM (opairM γ₁ γ₂) (opairM k₂ p) ∈ₘ D → k₁ = k₂) ∧
  (∀ γ₁ γ₂ p : M, γ₁ ∈ₘ β → γ₂ ∈ₘ β → p ∈ₘ P →
    ∃ q k : M, q ∈ₘ P ∧ pleIter q p ∧ k ∈ₘ natToM M 3 ∧ opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ D)

/-- Accessors for a packed 7-tuple `data = (D, (e₁, (e₂, (θ, (N, (h, r))))))`. -/
noncomputable def packSBData (D e₁ e₂ θ N h r : M) : M :=
  opairM D (opairM e₁ (opairM e₂ (opairM θ (opairM N (opairM h r)))))

noncomputable def sbD (data : M) : M := fstM data
noncomputable def sbE1 (data : M) : M := fstM (sndM data)
noncomputable def sbE2 (data : M) : M := fstM (sndM (sndM data))
noncomputable def sbTheta (data : M) : M := fstM (sndM (sndM (sndM data)))
noncomputable def sbN (data : M) : M := fstM (sndM (sndM (sndM (sndM data))))
noncomputable def sbH (data : M) : M := fstM (sndM (sndM (sndM (sndM (sndM data)))))
noncomputable def sbR (data : M) : M := sndM (sndM (sndM (sndM (sndM (sndM data)))))

@[simp] lemma sbD_pack (D e₁ e₂ θ N h r : M) : sbD (packSBData D e₁ e₂ θ N h r) = D := by
  simp [sbD, packSBData]
@[simp] lemma sbE1_pack (D e₁ e₂ θ N h r : M) : sbE1 (packSBData D e₁ e₂ θ N h r) = e₁ := by
  simp [sbE1, packSBData]
@[simp] lemma sbE2_pack (D e₁ e₂ θ N h r : M) : sbE2 (packSBData D e₁ e₂ θ N h r) = e₂ := by
  simp [sbE2, packSBData]
@[simp] lemma sbTheta_pack (D e₁ e₂ θ N h r : M) : sbTheta (packSBData D e₁ e₂ θ N h r) = θ := by
  simp [sbTheta, packSBData]
@[simp] lemma sbN_pack (D e₁ e₂ θ N h r : M) : sbN (packSBData D e₁ e₂ θ N h r) = N := by
  simp [sbN, packSBData]
@[simp] lemma sbH_pack (D e₁ e₂ θ N h r : M) : sbH (packSBData D e₁ e₂ θ N h r) = h := by
  simp [sbH, packSBData]
@[simp] lemma sbR_pack (D e₁ e₂ θ N h r : M) : sbR (packSBData D e₁ e₂ θ N h r) = r := by
  simp [sbR, packSBData]

/-- Complete specification of a square-bracket stage (`e^β = 1`, `[Sh88]` §2(6)(i)–(vii)). -/
def IsSBStageDataM (P β data : M) : Prop :=
  let ω₁ := succCardM (omegaM M)
  let D := sbD data
  let e₁ := sbE1 data
  let e₂ := sbE2 data
  let θ := sbTheta data
  let N := sbN data
  let h := sbH data
  let r := sbR data
  IsLimitOrdM β ∧
  IsColorSpecM P β D ∧
  e₁ ∈ₘ natToM M 3 ∧ e₂ ∈ₘ natToM M 3 ∧
  IsFuncM θ ω₁ β ∧
  (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ → (θ ⬝ₘ ξ) ∈ₘ (θ ⬝ₘ ζ)) ∧
  (∀ γ : M, γ ∈ₘ β → ∃ ξ : M, ξ ∈ₘ ω₁ ∧ γ ∈ₘ (θ ⬝ₘ ξ)) ∧
  IsFuncM N (subLe2M ω₁) (powersetM β) ∧
  (∀ s : M, s ∈ₘ subLe2M ω₁ → ∃ γ : M, γ ∈ₘ β ∧ (N ⬝ₘ s) ⊆ₘ γ) ∧
  (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → ((N ⬝ₘ s) ∩ₘ (N ⬝ₘ t)) = (N ⬝ₘ (s ∩ₘ t))) ∧
  (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
    let f := h ⬝ₘ opairM s t
    IsBijM f (N ⬝ₘ s) (N ⬝ₘ t) ∧
    (∀ x y : M, x ∈ₘ (N ⬝ₘ s) → y ∈ₘ (N ⬝ₘ s) → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y))) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ emptyM M) → (f ⬝ₘ x) = x)) ∧
  (∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ x : M, x ∈ₘ (N ⬝ₘ s) → ((h ⬝ₘ opairM s s) ⬝ₘ x) = x) ∧
  (∀ s t u : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → u ∈ₘ subLe2M ω₁ →
    cardM s = cardM t → cardM t = cardM u → ∀ x : M, x ∈ₘ (N ⬝ₘ s) →
      ((h ⬝ₘ opairM t u) ⬝ₘ ((h ⬝ₘ opairM s t) ⬝ₘ x)) = ((h ⬝ₘ opairM s u) ⬝ₘ x)) ∧
  (∀ ξ₁ ζ₁ ξ₂ ζ₂ : M, ξ₁ ∈ₘ ω₁ → ζ₁ ∈ₘ ω₁ → ξ₂ ∈ₘ ω₁ → ζ₂ ∈ₘ ω₁ →
    ξ₁ ∈ₘ ζ₁ → ξ₂ ∈ₘ ζ₂ →
    (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ₁) →
      ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ξ₁) (singM ξ₂)) ⬝ₘ x)) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ singM ζ₁) →
      ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ζ₁) (singM ζ₂)) ⬝ₘ x))) ∧
  (∀ ξ : M, ξ ∈ₘ ω₁ →
    (θ ⬝ₘ ξ) ∈ₘ (N ⬝ₘ singM ξ) ∧ (∀ y : M, y ∈ₘ (N ⬝ₘ emptyM M) → y ∈ₘ (θ ⬝ₘ ξ)) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ) → ¬ (x ∈ₘ (N ⬝ₘ emptyM M)) → (θ ⬝ₘ ξ) ⊆ₘ x)) ∧
  (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
    (θ ⬝ₘ ζ) ∈ₘ (N ⬝ₘ pairM ξ ζ) ∧ (∀ y : M, y ∈ₘ (N ⬝ₘ singM ξ) → y ∈ₘ (θ ⬝ₘ ζ)) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ pairM ξ ζ) → ¬ (x ∈ₘ (N ⬝ₘ singM ξ)) → (θ ⬝ₘ ζ) ⊆ₘ x)) ∧
  (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ((h ⬝ₘ opairM (singM ξ) (singM ζ)) ⬝ₘ (θ ⬝ₘ ξ)) = (θ ⬝ₘ ζ)) ∧
  -- `P`-restriction and `h_{s, t}`-invariance of `P` and `D`:
  (∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ p : M, p ∈ₘ P → restrictSet p (N ⬝ₘ s) ∈ₘ P) ∧
  (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
    ∀ p : M, p ∈ₘ P → domM p ⊆ₘ (N ⬝ₘ s) → pushCond (h ⬝ₘ opairM s t) p ∈ₘ P) ∧
  (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
    ∀ γ₁ γ₂ k p : M, γ₁ ∈ₘ (N ⬝ₘ s) → γ₂ ∈ₘ (N ⬝ₘ s) → k ∈ₘ natToM M 3 →
      p ∈ₘ P → domM p ⊆ₘ (N ⬝ₘ s) →
      (opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ D ↔
       opairM (opairM ((h ⬝ₘ opairM s t) ⬝ₘ γ₁) ((h ⬝ₘ opairM s t) ⬝ₘ γ₂))
         (opairM k (pushCond (h ⬝ₘ opairM s t) p)) ∈ₘ D)) ∧
  -- Base conditions `r_ξ ∈ P ∩ N_{ {ξ} }` and amalgamation `(6)(vi)`:
  IsFuncM r ω₁ P ∧
  (∀ ξ : M, ξ ∈ₘ ω₁ → domM (r ⬝ₘ ξ) ⊆ₘ (N ⬝ₘ singM ξ)) ∧
  (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ →
    pushCond (h ⬝ₘ opairM (singM ξ) (singM ζ)) (r ⬝ₘ ξ) = (r ⬝ₘ ζ)) ∧
  (∀ p : M, p ∈ₘ P → domM p ⊆ₘ (N ⬝ₘ singM (emptyM M)) → pleIter p (r ⬝ₘ emptyM M) →
    ∃ p₁ p₂ : M, p₁ ∈ₘ P ∧ p₂ ∈ₘ P ∧
      domM p₁ ⊆ₘ (N ⬝ₘ singM (emptyM M)) ∧ domM p₂ ⊆ₘ (N ⬝ₘ singM (emptyM M)) ∧
      pleIter p₁ p ∧ pleIter p₂ p ∧
      ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
        ∃ q₁ q₂ : M, q₁ ∈ₘ P ∧ q₂ ∈ₘ P ∧
          domM q₁ ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧ domM q₂ ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧
          opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₁ q₁) ∈ₘ D ∧
          opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₂ q₂) ∈ₘ D ∧
          restrictSet q₁ (N ⬝ₘ singM ξ) = pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) p₁ ∧
          restrictSet q₁ (N ⬝ₘ singM ζ) = pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM ζ)) p₂ ∧
          restrictSet q₂ (N ⬝ₘ singM ξ) = pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM ξ)) p₂ ∧
          restrictSet q₂ (N ⬝ₘ singM ζ) = pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM ζ)) p₁)

/-- Local validity of a condition `p ∈ finPartFunsM j` at a square-bracket coordinate `β < j`
with prior poset `Pβ` and stage data `data`. -/
def ValidSBCoordM (Pβ data p β : M) : Prop :=
  let D := sbD data
  let e₁ := sbE1 data
  let e₂ := sbE2 data
  let θ := sbTheta data
  let N := sbN data
  let h := sbH data
  let r := sbR data
  (p ⬝ₘ β) ∈ₘ sbCondsM M ∧
  (∀ ξ : M, ξ ∈ₘ (p ⬝ₘ β) → pleIter (restrictSet p β) (r ⬝ₘ ξ)) ∧
  (∀ ξ ζ : M, ξ ∈ₘ (p ⬝ₘ β) → ζ ∈ₘ (p ⬝ₘ β) → ξ ∈ₘ ζ →
    ∃ q q' : M, q ∈ₘ Pβ ∧ q' ∈ₘ Pβ ∧
      domM q ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧ domM q' ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧
      pleIter (restrictSet p β) q ∧
      (opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₁ q) ∈ₘ D ∨
       opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₂ q) ∈ₘ D) ∧
      (opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₁ q') ∈ₘ D ∨
       opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₂ q') ∈ₘ D) ∧
      restrictSet q' (N ⬝ₘ singM ξ) = pushCond (h ⬝ₘ opairM (singM ζ) (singM ξ)) (restrictSet q (N ⬝ₘ singM ζ)) ∧
      restrictSet q' (N ⬝ₘ singM ζ) = pushCond (h ⬝ₘ opairM (singM ξ) (singM ζ)) (restrictSet q (N ⬝ₘ singM ξ)))

/-- Packed Shelah iteration `Q = (Pseq, (eseq, dataseq))` of ordinal length `α`. -/
noncomputable def packIter (Pseq eseq dataseq : M) : M :=
  opairM Pseq (opairM eseq dataseq)

noncomputable def iterPseq (Q : M) : M := fstM Q
noncomputable def iterEseq (Q : M) : M := fstM (sndM Q)
noncomputable def iterDseq (Q : M) : M := sndM (sndM Q)

@[simp] lemma iterPseq_pack (Pseq eseq dataseq : M) : iterPseq (packIter Pseq eseq dataseq) = Pseq := by
  simp [iterPseq, packIter]
@[simp] lemma iterEseq_pack (Pseq eseq dataseq : M) : iterEseq (packIter Pseq eseq dataseq) = eseq := by
  simp [iterEseq, packIter]
@[simp] lemma iterDseq_pack (Pseq eseq dataseq : M) : iterDseq (packIter Pseq eseq dataseq) = dataseq := by
  simp [iterDseq, packIter]

/-- `IsShelahIterM α Q`: `Q` is a valid Shelah (1988) §2 finite-support iteration of length `α`. -/
def IsShelahIterM (α Q : M) : Prop :=
  let Pseq := iterPseq Q
  let eseq := iterEseq Q
  let dataseq := iterDseq Q
  IsOrdinalM α ∧
  (∀ j : M, j ∈ₘ succOrdM α → opairM j (Pseq ⬝ₘ j) ∈ₘ Pseq) ∧
  (∀ j₁ j₂ : M, j₁ ∈ₘ succOrdM α → opairM j₁ j₂ ∈ₘ Pseq → j₂ = (Pseq ⬝ₘ j₁)) ∧
  IsFuncM eseq α (natToM M 2) ∧
  (∀ β : M, β ∈ₘ α → (eseq ⬝ₘ β) = natToM M 1 →
    IsSBStageDataM (Pseq ⬝ₘ β) β (dataseq ⬝ₘ β)) ∧
  (∀ j : M, j ∈ₘ succOrdM α → ∀ p : M, p ∈ₘ (Pseq ⬝ₘ j) ↔
    p ∈ₘ finPartFunsM j ∧
    ∀ β : M, β ∈ₘ domM p →
      ((eseq ⬝ₘ β) = emptyM M → (p ⬝ₘ β) ∈ₘ cohenCondsM M) ∧
      ((eseq ⬝ₘ β) = natToM M 1 → ValidSBCoordM (Pseq ⬝ₘ β) (dataseq ⬝ₘ β) p β))

/-! ### 5. Poset Instance `mkIterPoset`, Restriction, Tail Amalgamation, and `Fact 2.2A` -/

lemma emptyM_mem_iter {α Q j : M} (hQ : IsShelahIterM α Q) (hj : j ∈ₘ succOrdM α) :
    emptyM M ∈ₘ (iterPseq Q ⬝ₘ j) :=
  (hQ.2.2.2.2.2 j hj (emptyM M)).mpr ⟨emptyM_mem_finPartFunsM j, fun β hβ => by
    rcases mem_domM.mp hβ with ⟨_, h⟩; exact (notMem_emptyM _ h).elim⟩

lemma def1_pleIterPair : Def1 M (fun r => pleIter (fstM r) (sndM r)) := by
  have h4 : Definable M (fun xs : Fin 3 → M => fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2 ∧ pleIter (xs 1) (xs 2)) :=
    (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
      ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))
  exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : fstM (xs 0) = a := h1; have h2' : sndM (xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
     fun h => ⟨fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩⟩

/-- The forcing poset `(P_j, pleIter, ∅)` at stage `j ≤ α` of a valid Shelah iteration `Q`. -/
noncomputable def mkIterPoset {α Q j : M} (hQ : IsShelahIterM α Q) (hj : j ∈ₘ succOrdM α) :
    ForcingPoset M where
  P := iterPseq Q ⬝ₘ j
  le := sepM (prodM (iterPseq Q ⬝ₘ j) (iterPseq Q ⬝ₘ j)) def1_pleIterPair
  one := emptyM M
  one_mem := emptyM_mem_iter hQ hj
  le_sub := sepM_sub _
  refl := fun p hp => (mem_sepM def1_pleIterPair).mpr ⟨opairM_mem_prodM.mpr ⟨hp, hp⟩, by rw [fstM_opairM, sndM_opairM]; exact pleIter_refl p⟩
  trans := fun p q r h1 h2 => by
    have h1' := (mem_sepM def1_pleIterPair).mp h1
    have h2' := (mem_sepM def1_pleIterPair).mp h2
    rw [opairM_mem_prodM] at h1' h2'
    rw [fstM_opairM, sndM_opairM] at h1' h2'
    exact (mem_sepM def1_pleIterPair).mpr ⟨opairM_mem_prodM.mpr ⟨h1'.1.1, h2'.1.2⟩,
      by rw [fstM_opairM, sndM_opairM]; exact pleIter_trans h1'.2 h2'.2⟩
  le_one := fun p hp => (mem_sepM def1_pleIterPair).mpr ⟨opairM_mem_prodM.mpr ⟨hp, emptyM_mem_iter hQ hj⟩,
    by rw [fstM_opairM, sndM_opairM]; exact pleIter_emptyM p⟩

lemma ple_mkIterPoset_iff {α Q j q p : M} (hQ : IsShelahIterM α Q) (hj : j ∈ₘ succOrdM α) :
    ple (mkIterPoset hQ hj) q p ↔ q ∈ₘ (iterPseq Q ⬝ₘ j) ∧ p ∈ₘ (iterPseq Q ⬝ₘ j) ∧ pleIter q p := by
  dsimp only [ple, mkIterPoset]
  rw [mem_sepM def1_pleIterPair, opairM_mem_prodM, fstM_opairM, sndM_opairM, and_assoc]

lemma iter_sub_mono {α Q j₁ j₂ p : M} (hQ : IsShelahIterM α Q)
    (hj₁ : j₁ ∈ₘ succOrdM α) (hj₂ : j₂ ∈ₘ succOrdM α) (hsub : j₁ ⊆ₘ j₂)
    (hp : p ∈ₘ (iterPseq Q ⬝ₘ j₁)) : p ∈ₘ (iterPseq Q ⬝ₘ j₂) := by
  rcases (hQ.2.2.2.2.2 j₁ hj₁ p).mp hp with ⟨hpf, hcoords⟩
  exact (hQ.2.2.2.2.2 j₂ hj₂ p).mpr ⟨finPartFunsM_mono hsub hpf, hcoords⟩

lemma restrictSet_ord_mem_iter {α Q j₁ j₂ p : M} (hQ : IsShelahIterM α Q)
    (hj₁ : j₁ ∈ₘ succOrdM α) (hj₂ : j₂ ∈ₘ succOrdM α) (_hsub : j₁ ⊆ₘ j₂)
    (hp : p ∈ₘ (iterPseq Q ⬝ₘ j₂)) :
    restrictSet p j₁ ∈ₘ (iterPseq Q ⬝ₘ j₁) := by
  rcases (hQ.2.2.2.2.2 j₂ hj₂ p).mp hp with ⟨hpf, hcoords⟩
  have hr_pf : restrictSet p j₁ ∈ₘ finPartFunsM j₁ := restrictSet_mem_finPartFunsM_of_sub hpf (subM_refl j₁)
  refine (hQ.2.2.2.2.2 j₁ hj₁ (restrictSet p j₁)).mpr ⟨hr_pf, fun β hβ => ?_⟩
  rw [domM_restrictSet hpf] at hβ
  rcases mem_interM.mp hβ with ⟨hβp, hβj₁⟩
  have hβ_sub : β ⊆ₘ j₁ := (isOrdinalM_mem (isOrdinalM_succ hQ.1) hj₁).1 β hβj₁
  have hrr : restrictSet (restrictSet p j₁) β = restrictSet p β := by
    rw [restrictSet_restrictSet]
    congr 1
    exact extM fun z => by rw [mem_interM]; exact ⟨fun h => h.2, fun hz => ⟨hβ_sub z hz, hz⟩⟩
  have happ : (restrictSet p j₁ ⬝ₘ β) = (p ⬝ₘ β) := appM_restrictSet hpf hβp hβj₁
  refine ⟨fun h0 => happ ▸ (hcoords β hβp).1 h0, fun h1 => ?_⟩
  have hv := (hcoords β hβp).2 h1
  dsimp only [ValidSBCoordM] at hv ⊢
  rw [happ, hrr]; exact hv

/-- Disjoint union of two partial functions with disjoint domains. -/
lemma disjoint_union_mem_finPartFunsM {α p₁ p₂ : M}
    (hp₁ : p₁ ∈ₘ finPartFunsM α) (hp₂ : p₂ ∈ₘ finPartFunsM α)
    (hdisj : ∀ β : M, β ∈ₘ domM p₁ → ¬ (β ∈ₘ domM p₂)) :
    (p₁ ∪ₘ p₂) ∈ₘ finPartFunsM α ∧
    domM (p₁ ∪ₘ p₂) = (domM p₁ ∪ₘ domM p₂) ∧
    (∀ β : M, β ∈ₘ domM p₁ → ((p₁ ∪ₘ p₂) ⬝ₘ β) = (p₁ ⬝ₘ β)) ∧
    (∀ β : M, β ∈ₘ domM p₂ → ((p₁ ∪ₘ p₂) ⬝ₘ β) = (p₂ ⬝ₘ β)) := by
  rcases mem_finPartFunsM.mp hp₁ with ⟨hsub₁, hfin₁, hpf₁⟩
  rcases mem_finPartFunsM.mp hp₂ with ⟨hsub₂, hfin₂, hpf₂⟩
  have hpf : IsPartFuncM (p₁ ∪ₘ p₂) :=
    ⟨fun r hr => (mem_unionM.mp hr).elim (hpf₁.1 r) (hpf₂.1 r),
     fun a b₁ b₂ h1 h2 => by
       rcases mem_unionM.mp h1 with h1a | h1b <;> rcases mem_unionM.mp h2 with h2a | h2b
       · exact hpf₁.2 a b₁ b₂ h1a h2a
       · exact (hdisj a (mem_domM.mpr ⟨b₁, h1a⟩) (mem_domM.mpr ⟨b₂, h2b⟩)).elim
       · exact (hdisj a (mem_domM.mpr ⟨b₂, h2a⟩) (mem_domM.mpr ⟨b₁, h1b⟩)).elim
       · exact hpf₂.2 a b₁ b₂ h1b h2b⟩
  have hmem : (p₁ ∪ₘ p₂) ∈ₘ finPartFunsM α := mem_finPartFunsM.mpr
    ⟨fun r hr => (mem_unionM.mp hr).elim (hsub₁ r) (hsub₂ r), isFiniteM_union hfin₁ hfin₂, hpf⟩
  have hdom : domM (p₁ ∪ₘ p₂) = (domM p₁ ∪ₘ domM p₂) := extM fun a => by
    rw [mem_domM, mem_unionM, mem_domM, mem_domM]
    exact ⟨fun ⟨b, hb⟩ => (mem_unionM.mp hb).elim (fun h => Or.inl ⟨b, h⟩) (fun h => Or.inr ⟨b, h⟩),
           fun h => h.elim (fun ⟨b, hb⟩ => ⟨b, mem_unionM.mpr (Or.inl hb)⟩) (fun ⟨b, hb⟩ => ⟨b, mem_unionM.mpr (Or.inr hb)⟩)⟩
  have hfu := isFuncM_of_finPartFunsM hmem
  refine ⟨hmem, hdom, fun β hβ => ?_, fun β hβ => ?_⟩
  · exact appM_eq_of_mem hfu (mem_unionM.mpr (Or.inl (opairM_appM_mem (isFuncM_of_finPartFunsM hp₁) hβ)))
  · exact appM_eq_of_mem hfu (mem_unionM.mpr (Or.inr (opairM_appM_mem (isFuncM_of_finPartFunsM hp₂) hβ)))

/-- Tail amalgamation (complete embedding reduction `P_{j₁} ⋖ P_{j₂}`): if `p ∈ P_{j₂}` and
`q ∈ P_{j₁}` extends `p ↾ j₁`, then `q ∪ (p ↾ (j₂ \ j₁)) ∈ P_{j₂}` extends both `q` and `p`. -/
lemma amalgamate_tail_mem_iter {α Q j₁ j₂ p q : M} (hQ : IsShelahIterM α Q)
    (hj₁ : j₁ ∈ₘ succOrdM α) (hj₂ : j₂ ∈ₘ succOrdM α) (hsub : j₁ ⊆ₘ j₂)
    (hp : p ∈ₘ (iterPseq Q ⬝ₘ j₂)) (hq : q ∈ₘ (iterPseq Q ⬝ₘ j₁))
    (hqp : pleIter q (restrictSet p j₁)) :
    let r := q ∪ₘ restrictSet p (j₂ \ₘ j₁)
    r ∈ₘ (iterPseq Q ⬝ₘ j₂) ∧ pleIter r q ∧ pleIter r p := by
  rcases (hQ.2.2.2.2.2 j₂ hj₂ p).mp hp with ⟨hpf, hpcoords⟩
  rcases (hQ.2.2.2.2.2 j₁ hj₁ q).mp hq with ⟨hqf, hqcoords⟩
  have hqf₂ : q ∈ₘ finPartFunsM j₂ := finPartFunsM_mono hsub hqf
  have hpt_f : restrictSet p (j₂ \ₘ j₁) ∈ₘ finPartFunsM j₂ := restrictSet_mem_finPartFunsM hpf
  have hdisj : ∀ β : M, β ∈ₘ domM q → ¬ (β ∈ₘ domM (restrictSet p (j₂ \ₘ j₁))) := fun β hβq hβt => by
    rw [domM_restrictSet hpf] at hβt
    exact (mem_sdiffM.mp (mem_interM.mp hβt).2).2 (domM_sub_of_finPartFunsM hqf β hβq)
  obtain ⟨hrf, hrdom, hrq, hrt⟩ := disjoint_union_mem_finPartFunsM hqf₂ hpt_f hdisj
  set r := q ∪ₘ restrictSet p (j₂ \ₘ j₁)
  have hr_ge_q : pleIter r q :=
    ⟨fun β hβ => by rw [hrdom]; exact mem_unionM.mpr (Or.inl hβ),
     fun β hβ => by rw [hrq β hβ]; exact subM_refl _⟩
  have hr_ge_p : pleIter r p := by
    refine ⟨fun β hβp => ?_, fun β hβp => ?_⟩
    · by_cases hβj₁ : β ∈ₘ j₁
      · rw [hrdom]; exact mem_unionM.mpr (Or.inl (hqp.1 β (by rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hβp, hβj₁⟩)))
      · rw [hrdom]; exact mem_unionM.mpr (Or.inr (by rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hβp, mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hpf β hβp, hβj₁⟩⟩))
    · by_cases hβj₁ : β ∈ₘ j₁
      · have hβr : β ∈ₘ domM (restrictSet p j₁) := by rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hβp, hβj₁⟩
        rw [hrq β (hqp.1 β hβr)]
        have h1 := hqp.2 β hβr
        rwa [appM_restrictSet hpf hβp hβj₁] at h1
      · have hβt : β ∈ₘ domM (restrictSet p (j₂ \ₘ j₁)) := by
          rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hβp, mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hpf β hβp, hβj₁⟩⟩
        rw [hrt β hβt, appM_restrictSet hpf hβp (mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hpf β hβp, hβj₁⟩)]
        exact subM_refl _
  refine ⟨(hQ.2.2.2.2.2 j₂ hj₂ r).mpr ⟨hrf, fun β hβr => ?_⟩, hr_ge_q, hr_ge_p⟩
  rw [hrdom] at hβr
  rcases mem_unionM.mp hβr with hβq | hβt
  · have hβj₁ : β ∈ₘ j₁ := domM_sub_of_finPartFunsM hqf β hβq
    have hβ_sub : β ⊆ₘ j₁ := (isOrdinalM_mem (isOrdinalM_succ hQ.1) hj₁).1 β hβj₁
    have hrr : restrictSet r β = restrictSet q β := extM fun z => by
      rw [mem_restrictSet, mem_restrictSet]; dsimp only [r]; rw [mem_unionM]
      constructor
      · rintro ⟨hzq | hzt, hzβ⟩
        · exact ⟨hzq, hzβ⟩
        · exfalso; rcases mem_restrictSet.mp hzt with ⟨_, hzs⟩
          exact (mem_sdiffM.mp hzs).2 (hβ_sub _ hzβ)
      · rintro ⟨hzq, hzβ⟩; exact ⟨Or.inl hzq, hzβ⟩
    refine ⟨fun h0 => (hrq β hβq).symm ▸ (hqcoords β hβq).1 h0, fun h1 => ?_⟩
    have hv := (hqcoords β hβq).2 h1
    dsimp only [ValidSBCoordM] at hv ⊢
    rw [hrq β hβq, hrr]; exact hv
  · rw [domM_restrictSet hpf] at hβt
    rcases mem_interM.mp hβt with ⟨hβp, hβs⟩
    have hβt' : β ∈ₘ domM (restrictSet p (j₂ \ₘ j₁)) := by rw [domM_restrictSet hpf]; exact mem_interM.mpr ⟨hβp, hβs⟩
    have happ : (r ⬝ₘ β) = (p ⬝ₘ β) := (hrt β hβt').trans (appM_restrictSet hpf hβp hβs)
    refine ⟨fun h0 => happ.symm ▸ (hpcoords β hβp).1 h0, fun h1 => ?_⟩
    have hv := (hpcoords β hβp).2 h1
    have hrβ_ge_pβ : pleIter (restrictSet r β) (restrictSet p β) := pleIter_restrictSet_mono hrf hpf hr_ge_p
    dsimp only [ValidSBCoordM] at hv ⊢
    rw [happ]
    refine ⟨hv.1, fun ξ hξ => pleIter_trans hrβ_ge_pβ (hv.2.1 ξ hξ), fun ξ ζ hξ hζ hlt => ?_⟩
    obtain ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, hle, hc₁, hc₂, hs₁, hs₂⟩ := hv.2.2 ξ ζ hξ hζ hlt
    exact ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, pleIter_trans hrβ_ge_pβ hle, hc₁, hc₂, hs₁, hs₂⟩

/-- **`[Sh88]` Fact 2.2A**: if `F ⊆ P_j` is a finite set of conditions that are pairwise
coordinatewise comparable at every shared coordinate, then `unionFinConds F ∈ P_j` is a
common extension of all `p ∈ F`. -/
theorem unionFinConds_mem_iter {α Q j F : M} (hQ : IsShelahIterM α Q) (hj : j ∈ₘ succOrdM α)
    (hF_sub : F ⊆ₘ (iterPseq Q ⬝ₘ j)) (hF_fin : IsFiniteM F)
    (hcomp : ∀ p₁ p₂ : M, p₁ ∈ₘ F → p₂ ∈ₘ F → ∀ β : M, β ∈ₘ domM p₁ → β ∈ₘ domM p₂ →
      (p₁ ⬝ₘ β) ⊆ₘ (p₂ ⬝ₘ β) ∨ (p₂ ⬝ₘ β) ⊆ₘ (p₁ ⬝ₘ β)) :
    unionFinConds F ∈ₘ (iterPseq Q ⬝ₘ j) ∧ ∀ p : M, p ∈ₘ F → pleIter (unionFinConds F) p := by
  have hF_pf : F ⊆ₘ finPartFunsM j := fun p hp => ((hQ.2.2.2.2.2 j hj p).mp (hF_sub p hp)).1
  obtain ⟨huf, _, humax, huge⟩ := unionFinConds_spec hF_pf hF_fin hcomp
  refine ⟨(hQ.2.2.2.2.2 j hj (unionFinConds F)).mpr ⟨huf, fun β hβ => ?_⟩, huge⟩
  obtain ⟨p, hpF, hβp, hmaxeq⟩ := humax β hβ
  have hpc := ((hQ.2.2.2.2.2 j hj p).mp (hF_sub p hpF)).2 β hβp
  have hu_ge_p : pleIter (restrictSet (unionFinConds F) β) (restrictSet p β) :=
    pleIter_restrictSet_mono huf (hF_pf p hpF) (huge p hpF)
  refine ⟨fun h0 => hmaxeq.symm ▸ hpc.1 h0, fun h1 => ?_⟩
  have hv := hpc.2 h1
  dsimp only [ValidSBCoordM] at hv ⊢
  rw [hmaxeq]
  refine ⟨hv.1, fun ξ hξ => pleIter_trans hu_ge_p (hv.2.1 ξ hξ), fun ξ ζ hξ hζ hlt => ?_⟩
  obtain ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, hle, hc₁, hc₂, hs₁, hs₂⟩ := hv.2.2 ξ ζ hξ hζ hlt
  exact ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, pleIter_trans hu_ge_p hle, hc₁, hc₂, hs₁, hs₂⟩

/-- Extending a condition `u ∈ P_β` at a top square-bracket coordinate `β` (`e^β = 1`) with a
witnessed `w ∈ sbCondsM`. -/
lemma extend_top_sb {α Q β u w : M} (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α)
    (he1 : (iterEseq Q ⬝ₘ β) = natToM M 1)
    (hu : u ∈ₘ (iterPseq Q ⬝ₘ β)) (hw : w ∈ₘ sbCondsM M)
    (hr_all : ∀ ξ : M, ξ ∈ₘ w → pleIter u (sbR (iterDseq Q ⬝ₘ β) ⬝ₘ ξ))
    (hpairs : ∀ ξ ζ : M, ξ ∈ₘ w → ζ ∈ₘ w → ξ ∈ₘ ζ →
      ∃ q q' : M, q ∈ₘ (iterPseq Q ⬝ₘ β) ∧ q' ∈ₘ (iterPseq Q ⬝ₘ β) ∧
        domM q ⊆ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ pairM ξ ζ) ∧
        domM q' ⊆ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ pairM ξ ζ) ∧
        pleIter u q ∧
        (opairM (opairM (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ξ) (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ζ))
            (opairM (sbE1 (iterDseq Q ⬝ₘ β)) q) ∈ₘ sbD (iterDseq Q ⬝ₘ β) ∨
         opairM (opairM (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ξ) (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ζ))
            (opairM (sbE2 (iterDseq Q ⬝ₘ β)) q) ∈ₘ sbD (iterDseq Q ⬝ₘ β)) ∧
        (opairM (opairM (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ξ) (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ζ))
            (opairM (sbE1 (iterDseq Q ⬝ₘ β)) q') ∈ₘ sbD (iterDseq Q ⬝ₘ β) ∨
         opairM (opairM (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ξ) (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ ζ))
            (opairM (sbE2 (iterDseq Q ⬝ₘ β)) q') ∈ₘ sbD (iterDseq Q ⬝ₘ β)) ∧
        restrictSet q' (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ singM ξ) =
          pushCond (sbH (iterDseq Q ⬝ₘ β) ⬝ₘ opairM (singM ζ) (singM ξ))
            (restrictSet q (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ singM ζ)) ∧
        restrictSet q' (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ singM ζ) =
          pushCond (sbH (iterDseq Q ⬝ₘ β) ⬝ₘ opairM (singM ξ) (singM ζ))
            (restrictSet q (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ singM ξ))) :
    let u' := u ∪ₘ singM (opairM β w)
    u' ∈ₘ (iterPseq Q ⬝ₘ succOrdM β) ∧ pleIter u' u ∧ (u' ⬝ₘ β) = w ∧ β ∈ₘ domM u' := by
  have hsβ : succOrdM β ∈ₘ succOrdM α := by
    have hsub := ord_succ_le_of_lt (isOrdinalM_mem hQ.1 hβ) hQ.1 hβ
    rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hQ.1 hβ)) hQ.1).mp hsub with hlt | heq
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
  have hβ_s : β ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr hβ)
  rcases (hQ.2.2.2.2.2 β hβ_s u).mp hu with ⟨huf, hucoords⟩
  have huf' : u ∈ₘ finPartFunsM (succOrdM β) := finPartFunsM_mono (fun z hz => mem_succOrdM.mpr (Or.inr hz)) huf
  have hsw_f : singM (opairM β w) ∈ₘ finPartFunsM (succOrdM β) := mem_finPartFunsM.mpr
    ⟨fun r hr => by rw [mem_singM.mp hr]; exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), mem_unionM.mpr (Or.inr hw)⟩,
     isFiniteM_singM _,
     ⟨fun r hr => ⟨β, w, mem_singM.mp hr⟩,
      fun a b₁ b₂ h1 h2 => (opairM_inj (mem_singM.mp h1)).2.trans (opairM_inj (mem_singM.mp h2)).2.symm⟩⟩
  have hdom_sw : domM (singM (opairM β w)) = singM β := extM fun a => by
    rw [mem_domM, mem_singM]
    exact ⟨fun ⟨b, hb⟩ => (opairM_inj (mem_singM.mp hb)).1, fun h => ⟨w, mem_singM.mpr (by rw [h])⟩⟩
  have hdisj : ∀ γ : M, γ ∈ₘ domM u → ¬ (γ ∈ₘ domM (singM (opairM β w))) := fun γ hγu hγs => by
    rw [hdom_sw, mem_singM] at hγs
    exact mem_irreflM β (hγs ▸ domM_sub_of_finPartFunsM huf γ hγu)
  obtain ⟨hu'f, hu'dom, hu'u, hu's⟩ := disjoint_union_mem_finPartFunsM huf' hsw_f hdisj
  set u' := u ∪ₘ singM (opairM β w)
  have hβ_in : β ∈ₘ domM u' := by rw [hu'dom, hdom_sw]; exact mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))
  have hu'β : (u' ⬝ₘ β) = w := by
    have h1 := hu's β (by rw [hdom_sw]; exact mem_singM.mpr rfl)
    have h2 : (singM (opairM β w) ⬝ₘ β) = w := appM_eq_of_mem (isFuncM_of_finPartFunsM hsw_f) (mem_singM.mpr rfl)
    exact h1.trans h2
  have hru'_β : restrictSet u' β = u := extM fun r => by
    rw [mem_restrictSet]; dsimp only [u']; rw [mem_unionM, mem_singM]
    constructor
    · rintro ⟨hru | rfl, hrβ⟩
      · exact hru
      · rw [fstM_opairM] at hrβ; exact (mem_irreflM β hrβ).elim
    · intro hru
      rcases (mem_finPartFunsM.mp huf).2.2.1 r hru with ⟨γ, v, rfl⟩
      rw [fstM_opairM]; exact ⟨Or.inl hru, domM_sub_of_finPartFunsM huf γ (mem_domM.mpr ⟨v, hru⟩)⟩
  have h0ne1 : natToM M 1 ≠ emptyM M := fun h =>
    notMem_emptyM (natToM M 0) (by have hm : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h] at hm)
  refine ⟨(hQ.2.2.2.2.2 (succOrdM β) hsβ u').mpr ⟨hu'f, fun γ hγ => ?_⟩,
    ⟨fun γ hγ => by rw [hu'dom]; exact mem_unionM.mpr (Or.inl hγ), fun γ hγ => by rw [hu'u γ hγ]; exact subM_refl _⟩,
    hu'β, hβ_in⟩
  rw [hu'dom, hdom_sw] at hγ
  rcases mem_unionM.mp hγ with hγu | hγβ
  · have hγlt : γ ∈ₘ β := domM_sub_of_finPartFunsM huf γ hγu
    have hru'_γ : restrictSet u' γ = restrictSet u γ := by
      have hsub : γ ⊆ₘ β := (isOrdinalM_mem hQ.1 hβ).1 γ hγlt
      have : restrictSet (restrictSet u' β) γ = restrictSet u' γ := by
        rw [restrictSet_restrictSet]; congr 1
        exact extM fun z => by rw [mem_interM]; exact ⟨fun h => h.2, fun hz => ⟨hsub z hz, hz⟩⟩
      rw [← this, hru'_β]
    refine ⟨fun h0 => (hu'u γ hγu).symm ▸ (hucoords γ hγu).1 h0, fun h1 => ?_⟩
    have hv := (hucoords γ hγu).2 h1
    dsimp only [ValidSBCoordM] at hv ⊢
    rw [hu'u γ hγu, hru'_γ]; exact hv
  · rw [mem_singM.mp hγβ]
    refine ⟨fun h0 => (h0ne1 (he1.symm.trans h0)).elim, fun _ => ?_⟩
    dsimp only [ValidSBCoordM]
    rw [hu'β, hru'_β]
    exact ⟨hw, hr_all, hpairs⟩

/-- Extending a condition `u ∈ P_β` at a top Cohen coordinate `β` (`e^β = 0`) with `s ∈ cohenCondsM`. -/
lemma extend_top_cohen {α Q β u s : M} (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α)
    (he0 : (iterEseq Q ⬝ₘ β) = emptyM M)
    (hu : u ∈ₘ (iterPseq Q ⬝ₘ β)) (hs : s ∈ₘ cohenCondsM M) :
    let u' := u ∪ₘ singM (opairM β s)
    u' ∈ₘ (iterPseq Q ⬝ₘ succOrdM β) ∧ pleIter u' u ∧ (u' ⬝ₘ β) = s ∧ β ∈ₘ domM u' := by
  have hsβ : succOrdM β ∈ₘ succOrdM α := by
    have hsub := ord_succ_le_of_lt (isOrdinalM_mem hQ.1 hβ) hQ.1 hβ
    rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hQ.1 hβ)) hQ.1).mp hsub with hlt | heq
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
  have hβ_s : β ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr hβ)
  rcases (hQ.2.2.2.2.2 β hβ_s u).mp hu with ⟨huf, hucoords⟩
  have huf' : u ∈ₘ finPartFunsM (succOrdM β) := finPartFunsM_mono (fun z hz => mem_succOrdM.mpr (Or.inr hz)) huf
  have hsw_f : singM (opairM β s) ∈ₘ finPartFunsM (succOrdM β) := mem_finPartFunsM.mpr
    ⟨fun r hr => by rw [mem_singM.mp hr]; exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), mem_unionM.mpr (Or.inl hs)⟩,
     isFiniteM_singM _,
     ⟨fun r hr => ⟨β, s, mem_singM.mp hr⟩,
      fun a b₁ b₂ h1 h2 => (opairM_inj (mem_singM.mp h1)).2.trans (opairM_inj (mem_singM.mp h2)).2.symm⟩⟩
  have hdom_sw : domM (singM (opairM β s)) = singM β := extM fun a => by
    rw [mem_domM, mem_singM]
    exact ⟨fun ⟨b, hb⟩ => (opairM_inj (mem_singM.mp hb)).1, fun h => ⟨s, mem_singM.mpr (by rw [h])⟩⟩
  have hdisj : ∀ γ : M, γ ∈ₘ domM u → ¬ (γ ∈ₘ domM (singM (opairM β s))) := fun γ hγu hγs => by
    rw [hdom_sw, mem_singM] at hγs
    exact mem_irreflM β (hγs ▸ domM_sub_of_finPartFunsM huf γ hγu)
  obtain ⟨hu'f, hu'dom, hu'u, hu's⟩ := disjoint_union_mem_finPartFunsM huf' hsw_f hdisj
  set u' := u ∪ₘ singM (opairM β s)
  have hβ_in : β ∈ₘ domM u' := by rw [hu'dom, hdom_sw]; exact mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))
  have hu'β : (u' ⬝ₘ β) = s := (hu's β (by rw [hdom_sw]; exact mem_singM.mpr rfl)).trans
    (appM_eq_of_mem (isFuncM_of_finPartFunsM hsw_f) (mem_singM.mpr rfl))
  have hru'_β : restrictSet u' β = u := extM fun r => by
    rw [mem_restrictSet]; dsimp only [u']; rw [mem_unionM, mem_singM]
    constructor
    · rintro ⟨hru | rfl, hrβ⟩
      · exact hru
      · rw [fstM_opairM] at hrβ; exact (mem_irreflM β hrβ).elim
    · intro hru
      rcases (mem_finPartFunsM.mp huf).2.2.1 r hru with ⟨γ, v, rfl⟩
      rw [fstM_opairM]; exact ⟨Or.inl hru, domM_sub_of_finPartFunsM huf γ (mem_domM.mpr ⟨v, hru⟩)⟩
  have h0ne1 : natToM M 1 ≠ emptyM M := fun h =>
    notMem_emptyM (natToM M 0) (by have hm : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h] at hm)
  refine ⟨(hQ.2.2.2.2.2 (succOrdM β) hsβ u').mpr ⟨hu'f, fun γ hγ => ?_⟩,
    ⟨fun γ hγ => by rw [hu'dom]; exact mem_unionM.mpr (Or.inl hγ), fun γ hγ => by rw [hu'u γ hγ]; exact subM_refl _⟩,
    hu'β, hβ_in⟩
  rw [hu'dom, hdom_sw] at hγ
  rcases mem_unionM.mp hγ with hγu | hγβ
  · have hγlt : γ ∈ₘ β := domM_sub_of_finPartFunsM huf γ hγu
    have hru'_γ : restrictSet u' γ = restrictSet u γ := by
      have hsub : γ ⊆ₘ β := (isOrdinalM_mem hQ.1 hβ).1 γ hγlt
      have : restrictSet (restrictSet u' β) γ = restrictSet u' γ := by
        rw [restrictSet_restrictSet]; congr 1
        exact extM fun z => by rw [mem_interM]; exact ⟨fun h => h.2, fun hz => ⟨hsub z hz, hz⟩⟩
      rw [← this, hru'_β]
    refine ⟨fun h0 => (hu'u γ hγu).symm ▸ (hucoords γ hγu).1 h0, fun h1 => ?_⟩
    have hv := (hucoords γ hγu).2 h1
    dsimp only [ValidSBCoordM] at hv ⊢
    rw [hu'u γ hγu, hru'_γ]; exact hv
  · rw [mem_singM.mp hγβ]
    refine ⟨fun _ => hu'β.symm ▸ hs, fun h1 => (h0ne1 (h1.symm.trans he0)).elim⟩

end Shelah88

end Erdos474
