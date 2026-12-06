/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.PrelimExt
public import Erdos474.Model.Erdos474M

/-!
# `[Sh88]` Claim 2.6 Reflection & Coloring-Catching (`CatchColor`)

Proves `prelimExt_catches_colorSpec`: in the Step-1 generic extension `M₁ = M[H]` by
`prelimPoset hκ_inacc`, for every coloring specification `E_M₁` on `ℙ_κ = iterPseq Q_κ ⬝ₘ j κ`
and every condition `p₀_M₁ ∈ ℙ_κ.P`, there exists a square-bracket stage `δ < j κ` of `Q_κ`
whose stage data `data = iterDseq Q_κ ⬝ₘ δ` satisfies:
1. `(iterEseq Q_κ ⬝ₘ δ) = natToM M₁ 1`,
2. `∀ ξ ∈ ω₁, pleIter (sbR data ⬝ₘ ξ) p₀_M₁`,
3. Every `((γ₁, γ₂), (k, q)) ∈ sbD data` agrees with `E_M₁` densely below `q` in `ℙ_κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Parameter-Free First-Order Formulas for `allColorMemF` and `colorSpecH_F` -/

/-- `allColorMemF` (4 free vars: `0=E, 1=γ₁, 2=γ₂, 3=A`):
`∀ kq ∈ₘ A, opairM (opairM γ₁ γ₂) kq ∈ₘ E`. -/
def allColorMemF : L_ZFC.BoundedFormula Empty 4 :=
  ballF 3 (BoundedFormula.ex (opairF (Fin.last 5) 1 2 ⊓ memOpairF 0 (Fin.last 5) (Fin.last 4).castSucc))

lemma realize_allColorMemF {A : Type*} [L_ZFC.Structure A] [A ⊨ ZFC] (E γ₁ γ₂ S : A) :
    allColorMemF.Realize Empty.elim ![E, γ₁, γ₂, S] ↔
      ∀ kq : A, kq ∈ₘ S → opairM (opairM γ₁ γ₂) kq ∈ₘ E := by
  have hop : ∀ (p a b : A), (∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = a) ∧
      (∀ w, w ∈ₘ s₂ ↔ w = a ∨ w = b) ∧ (∀ w, w ∈ₘ p ↔ w = s₁ ∨ w = s₂)) ↔ p = opairM a b := fun p a b => by
    constructor
    · rintro ⟨s₁, s₂, h1, h2, h3⟩
      have hs₁ : s₁ = singM a := extM fun w => (h1 w).trans mem_singM.symm
      have hs₂ : s₂ = pairM a b := extM fun w => (h2 w).trans mem_pairM.symm
      exact extM fun w => by rw [h3 w, hs₁, hs₂, opairM, mem_pairM]
    · rintro rfl; exact ⟨singM a, pairM a b, fun _ => mem_singM, fun _ => mem_pairM, fun _ => mem_pairM⟩
  simp only [allColorMemF, realize_ballF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_opairF, realize_memOpairF, hop]
  constructor
  · intro h kq hkq
    obtain ⟨p, hp, ⟨q, hqE, hqeq⟩⟩ := h kq hkq
    have h0 : Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) ![E, γ₁, γ₂, S] kq) p (0 : Fin 6) = E := rfl
    have h1 : Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) ![E, γ₁, γ₂, S] kq) p (1 : Fin 6) = γ₁ := rfl
    have h2 : Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) ![E, γ₁, γ₂, S] kq) p (2 : Fin 6) = γ₂ := rfl
    have h4 : Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) ![E, γ₁, γ₂, S] kq) p (Fin.last 4).castSucc = kq := rfl
    have h5 : Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) ![E, γ₁, γ₂, S] kq) p (Fin.last 5) = p := rfl
    rw [h5, h1, h2] at hp; rw [h0] at hqE; rw [h5, h4] at hqeq
    rwa [hqeq, hp] at hqE
  · intro h kq hkq
    refine ⟨opairM γ₁ γ₂, ?_, ⟨opairM (opairM γ₁ γ₂) kq, ?_, ?_⟩⟩
    · show opairM γ₁ γ₂ = opairM γ₁ γ₂; rfl
    · show opairM (opairM γ₁ γ₂) kq ∈ₘ E; exact h kq hkq
    · show opairM (opairM γ₁ γ₂) kq = opairM (opairM γ₁ γ₂) kq; rfl

/-- `pleIterF q p`: `∀ a v, opairM a v ∈ p → ∃ w, opairM a w ∈ q ∧ v ⊆ w`. -/
def pleIterF {n : ℕ} (q p : Fin n) : L_ZFC.BoundedFormula Empty n :=
  BoundedFormula.all (BoundedFormula.all
    (memOpairF p.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)) ⟹
      BoundedFormula.ex (memOpairF q.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) ⊓
        subF (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))

lemma realize_pleIterF {A : Type*} [L_ZFC.Structure A] [A ⊨ ZFC] {n : ℕ} (q p : Fin n)
    (xs : Fin n → A) (hq : IsPartFuncM (xs q)) (hp : IsPartFuncM (xs p)) :
    (pleIterF q p).Realize Empty.elim xs ↔ pleIter (xs q) (xs p) := by
  have hop : ∀ (r a b : A), (∃ z, z ∈ₘ r ∧ ∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = a) ∧
      (∀ w, w ∈ₘ s₂ ↔ w = a ∨ w = b) ∧ (∀ w, w ∈ₘ z ↔ w = s₁ ∨ w = s₂)) ↔ opairM a b ∈ₘ r := fun r a b => by
    constructor
    · rintro ⟨z, hzr, s₁, s₂, h1, h2, h3⟩
      have hs₁ : s₁ = singM a := extM fun w => (h1 w).trans mem_singM.symm
      have hs₂ : s₂ = pairM a b := extM fun w => (h2 w).trans mem_pairM.symm
      have hzeq : z = opairM a b := extM fun w => by rw [h3 w, hs₁, hs₂, opairM, mem_pairM]
      exact hzeq ▸ hzr
    · intro h; exact ⟨opairM a b, h, singM a, pairM a b, fun _ => mem_singM, fun _ => mem_pairM, fun _ => mem_pairM⟩
  simp only [pleIterF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memOpairF, realize_subF,
    Fin.snoc_last, Fin.snoc_castSucc, hop]
  have happ_of : ∀ {r a b : A}, IsPartFuncM r → opairM a b ∈ₘ r → (r ⬝ₘ a) = b := fun {r a b} hr hab => by
    classical
    dsimp only [appM]
    have hex : ∃ y : A, opairM a y ∈ₘ r ∧ ∀ y' : A, opairM a y' ∈ₘ r → y' = y :=
      ⟨b, hab, fun y' hy' => hr.2 a y' b hy' hab⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hr.2 a _ b (Classical.choose_spec hex).1 hab
  have hmem_app : ∀ {r a : A}, IsPartFuncM r → a ∈ₘ domM r → opairM a (r ⬝ₘ a) ∈ₘ r := fun {r a} hr ha => by
    rcases mem_domM.mp ha with ⟨b, hab⟩
    rwa [happ_of hr hab]
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases mem_domM.mp ha with ⟨v, hav⟩
      obtain ⟨w, haw, _⟩ := h a v hav
      exact mem_domM.mpr ⟨w, haw⟩
    · obtain ⟨w, haw, hvw⟩ := h a (xs p ⬝ₘ a) (hmem_app hp ha)
      rw [happ_of hq haw]; exact hvw
  · rintro ⟨hdom, hsub⟩ a v hav
    have ha : a ∈ₘ domM (xs p) := mem_domM.mpr ⟨v, hav⟩
    have hv : (xs p ⬝ₘ a) = v := happ_of hp hav
    exact ⟨xs q ⬝ₘ a, hmem_app hq (hdom a ha), hv ▸ hsub a ha⟩

/-- `memPtopF Hset u`: `∃ r ∈ Hset, ∃ α Q Pseq R P, r = (α, Q) ∧ Q = (Pseq, R) ∧ (α, P) ∈ Pseq ∧ u ∈ P`. -/
def memPtopF {n : ℕ} (Hset u : Fin n) : L_ZFC.BoundedFormula Empty n :=
  bexF Hset (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
    (opairF (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 2)).castSucc.castSucc.castSucc ⊓
     opairF (Fin.last (n + 2)).castSucc.castSucc.castSucc
        (Fin.last (n + 3)).castSucc.castSucc
        (Fin.last (n + 4)).castSucc ⊓
     memOpairF (Fin.last (n + 3)).castSucc.castSucc
        (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 5)) ⊓
     memF u.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (n + 5))))))))

lemma realize_memPtopF {A : Type*} [L_ZFC.Structure A] [A ⊨ ZFC] {n : ℕ} (Hset u : Fin n)
    (xs : Fin n → A)
    (hH_cl : ∀ r : A, r ∈ₘ xs Hset → ∃ α Q : A, r = opairM α Q ∧ IsCleanShelahIterM α Q) :
    (memPtopF Hset u).Realize Empty.elim xs ↔
      ∃ r : A, r ∈ₘ xs Hset ∧ xs u ∈ₘ (iterPseq (sndM r) ⬝ₘ fstM r) := by
  have hop : ∀ (p a b : A), (∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = a) ∧
      (∀ w, w ∈ₘ s₂ ↔ w = a ∨ w = b) ∧ (∀ w, w ∈ₘ p ↔ w = s₁ ∨ w = s₂)) ↔ p = opairM a b := fun p a b => by
    constructor
    · rintro ⟨s₁, s₂, h1, h2, h3⟩
      have hs₁ : s₁ = singM a := extM fun w => (h1 w).trans mem_singM.symm
      have hs₂ : s₂ = pairM a b := extM fun w => (h2 w).trans mem_pairM.symm
      exact extM fun w => by rw [h3 w, hs₁, hs₂, opairM, mem_pairM]
    · rintro rfl; exact ⟨singM a, pairM a b, fun _ => mem_singM, fun _ => mem_pairM, fun _ => mem_pairM⟩
  have hmop : ∀ (r a b : A), (∃ z, z ∈ₘ r ∧ ∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = a) ∧
      (∀ w, w ∈ₘ s₂ ↔ w = a ∨ w = b) ∧ (∀ w, w ∈ₘ z ↔ w = s₁ ∨ w = s₂)) ↔ opairM a b ∈ₘ r := fun r a b => by
    constructor
    · rintro ⟨z, hzr, h⟩; exact ((hop z a b).mp h) ▸ hzr
    · intro h; exact ⟨opairM a b, h, (hop _ a b).mpr rfl⟩
  simp only [memPtopF, realize_bexF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_opairF, realize_memOpairF, realize_memF, Fin.snoc_last, Fin.snoc_castSucc, hop]
  constructor
  · rintro ⟨r, hr, α, Q, Pseq, R, P, ⟨⟨⟨hr_eq, hQ_eq⟩, ⟨_, hαP, rfl⟩⟩, huP⟩⟩
    rcases hH_cl r hr with ⟨α', Q', hr', hQ'⟩
    rw [hr_eq] at hr'
    rcases opairM_inj hr' with ⟨rfl, rfl⟩
    have hPseq_eq : Pseq = iterPseq Q := by rw [hQ_eq, iterPseq, fstM_opairM]
    rw [hPseq_eq] at hαP
    have hPeq : P = (iterPseq Q ⬝ₘ α) := hQ'.1.2.2.1 α P (mem_succOrdM.mpr (Or.inl rfl)) hαP
    refine ⟨r, hr, ?_⟩
    rw [hr_eq, fstM_opairM, sndM_opairM, ← hPeq]; exact huP
  · rintro ⟨r, hr, hu⟩
    rcases hH_cl r hr with ⟨α, Q, rfl, hQ⟩
    rw [fstM_opairM, sndM_opairM] at hu
    refine ⟨opairM α Q, hr, α, Q, iterPseq Q, opairM (iterEseq Q) (iterDseq Q), iterPseq Q ⬝ₘ α,
      ⟨⟨⟨rfl, hQ.2.2.2.2.2.2⟩, ⟨_, hQ.1.2.1 α (mem_succOrdM.mpr (Or.inl rfl)), rfl⟩⟩, hu⟩⟩

/-- `colorSpecH_F` (3 free vars: `0=Hset, 1=κset, 2=Eset`):
asserts functionality + density of `Eset` on `Ptop(Hset) × κset`. -/
def colorSpecH_F : L_ZFC.BoundedFormula Empty 3 :=
  -- Part 1 (functionality): ∀ γ₁ γ₂ k₁ k₂ p, ((γ₁,γ₂),(k₁,p)) ∈ E → ((γ₁,γ₂),(k₂,p)) ∈ E → k₁ = k₂
  (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
    ((BoundedFormula.ex (opairF 8 3 4 ⊓ BoundedFormula.ex (opairF 9 5 7 ⊓ memOpairF 2 8 9))) ⟹
     (BoundedFormula.ex (opairF 8 3 4 ⊓ BoundedFormula.ex (opairF 9 6 7 ⊓ memOpairF 2 8 9))) ⟹
     eqF 5 6)))))) ⊓
  -- Part 2 (density): ∃ T, isThreeF T ∧ ∀ γ₁ ∈ κset, ∀ γ₂ ∈ κset, ∀ p, memPtopF Hset p →
  --   ∃ q, memPtopF Hset q ∧ pleIterF q p ∧ ∃ k ∈ T, ((γ₁,γ₂),(k,q)) ∈ E
  (BoundedFormula.ex (isThreeF 3 ⊓
    ballF 1 (ballF 1 (BoundedFormula.all
      (memPtopF 0 6 ⟹
        BoundedFormula.ex (memPtopF 0 7 ⊓ pleIterF 7 6 ⊓
          bexF 3 (BoundedFormula.ex (opairF 9 4 5 ⊓ BoundedFormula.ex (opairF 10 8 7 ⊓ memOpairF 2 9 10)))))))))

lemma realize_colorSpecH_F {A : Type*} [L_ZFC.Structure A] [A ⊨ ZFC] (Hset κset Eset : A)
    (hH_cl : ∀ r : A, r ∈ₘ Hset → ∃ α Q : A, r = opairM α Q ∧ IsCleanShelahIterM α Q)
    (Ptop : A) (hPtop : ∀ u : A, u ∈ₘ Ptop ↔ ∃ r : A, r ∈ₘ Hset ∧ u ∈ₘ (iterPseq (sndM r) ⬝ₘ fstM r))
    (hPtop_pf : ∀ u : A, u ∈ₘ Ptop → IsPartFuncM u) :
    colorSpecH_F.Realize Empty.elim ![Hset, κset, Eset] ↔
      (∀ γ₁ γ₂ k₁ k₂ p : A,
        opairM (opairM γ₁ γ₂) (opairM k₁ p) ∈ₘ Eset →
        opairM (opairM γ₁ γ₂) (opairM k₂ p) ∈ₘ Eset → k₁ = k₂) ∧
      (∀ γ₁ γ₂ p : A, γ₁ ∈ₘ κset → γ₂ ∈ₘ κset → p ∈ₘ Ptop →
        ∃ q k : A, q ∈ₘ Ptop ∧ pleIter q p ∧ k ∈ₘ natToM A 3 ∧
          opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ Eset) := by
  have hmem_pair : ∀ (E a b c d : A),
      (∃ p₁, (∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = a) ∧ (∀ w, w ∈ₘ s₂ ↔ w = a ∨ w = b) ∧ (∀ w, w ∈ₘ p₁ ↔ w = s₁ ∨ w = s₂)) ∧
        ∃ p₂, (∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = c) ∧ (∀ w, w ∈ₘ s₂ ↔ w = c ∨ w = d) ∧ (∀ w, w ∈ₘ p₂ ↔ w = s₁ ∨ w = s₂)) ∧
          ∃ z, z ∈ₘ E ∧ ∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = p₁) ∧ (∀ w, w ∈ₘ s₂ ↔ w = p₁ ∨ w = p₂) ∧ (∀ w, w ∈ₘ z ↔ w = s₁ ∨ w = s₂)) ↔
      opairM (opairM a b) (opairM c d) ∈ₘ E := fun E a b c d => by
    have hop : ∀ (p x y : A), (∃ s₁ s₂, (∀ w, w ∈ₘ s₁ ↔ w = x) ∧
        (∀ w, w ∈ₘ s₂ ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ₘ p ↔ w = s₁ ∨ w = s₂)) ↔ p = opairM x y := fun p x y => by
      constructor
      · rintro ⟨s₁, s₂, h1, h2, h3⟩
        have hs₁ : s₁ = singM x := extM fun w => (h1 w).trans mem_singM.symm
        have hs₂ : s₂ = pairM x y := extM fun w => (h2 w).trans mem_pairM.symm
        exact extM fun w => by rw [h3 w, hs₁, hs₂, opairM, mem_pairM]
      · rintro rfl; exact ⟨singM x, pairM x y, fun _ => mem_singM, fun _ => mem_pairM, fun _ => mem_pairM⟩
    constructor
    · rintro ⟨p₁, hp₁, p₂, hp₂, z, hzE, hz⟩
      rw [(hop p₁ a b).mp hp₁, (hop p₂ c d).mp hp₂] at hz
      rwa [(hop z _ _).mp hz] at hzE
    · intro h
      exact ⟨opairM a b, (hop _ a b).mpr rfl, opairM c d, (hop _ c d).mpr rfl,
        opairM (opairM a b) (opairM c d), h, (hop _ _ _).mpr rfl⟩
  have h3_iff : ∀ T : A, (isThreeF (0 : Fin 1)).Realize Empty.elim ![T] ↔ T = natToM A 3 := fun T => by
    have := realize_isThreeF_iff (M := A) (0 : Fin 1) Empty.elim ![T]
    simpa [threeM] using this
  simp only [colorSpecH_F, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_ballF, realize_bexF,
    realize_eqF, realize_opairF, realize_memOpairF, realize_isThreeF_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h γ₁ γ₂ k₁ k₂ p h1 h2
      have h' := h γ₁ γ₂ k₁ k₂ p
      exact h' ((hmem_pair Eset γ₁ γ₂ k₁ p).mpr h1) ((hmem_pair Eset γ₁ γ₂ k₂ p).mpr h2)
    · intro h γ₁ γ₂ k₁ k₂ p h1 h2
      exact h γ₁ γ₂ k₁ k₂ p ((hmem_pair Eset γ₁ γ₂ k₁ p).mp h1) ((hmem_pair Eset γ₁ γ₂ k₂ p).mp h2)
  · constructor
    · rintro ⟨T, hT, hall⟩ γ₁ γ₂ p h1 h2 hp
      have hTeq : T = natToM A 3 := by simpa [threeM] using hT
      have h' := hall γ₁ h1 γ₂ h2 p
      have hp_real : (memPtopF (0 : Fin 7) (6 : Fin 7)).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![Hset, κset, Eset] T) γ₁) γ₂) p) := by
        rw [realize_memPtopF _ _ _ hH_cl]
        exact (hPtop p).mp hp
      obtain ⟨q, ⟨hq_real, hple_real⟩, k, hkT, hmem_real⟩ := h' hp_real
      have hqP : q ∈ₘ Ptop := by
        rw [realize_memPtopF _ _ _ hH_cl] at hq_real
        exact (hPtop q).mpr hq_real
      have hple : pleIter q p := by
        rw [realize_pleIterF (q := (7 : Fin 8)) (p := (6 : Fin 8)) _ (hPtop_pf q hqP) (hPtop_pf p hp)] at hple_real
        exact hple_real
      have hmem : opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ Eset := (hmem_pair Eset γ₁ γ₂ k q).mp hmem_real
      exact ⟨q, k, hqP, hple, hTeq ▸ hkT, hmem⟩
    · intro h
      refine ⟨natToM A 3, by simp [threeM], fun γ₁ h1 γ₂ h2 p hp_real => ?_⟩
      have hpP : p ∈ₘ Ptop := by
        rw [realize_memPtopF _ _ _ hH_cl] at hp_real
        exact (hPtop p).mpr hp_real
      obtain ⟨q, k, hqP, hple, hk3, hmem⟩ := h γ₁ γ₂ p h1 h2 hpP
      refine ⟨q, ⟨?_, ?_⟩, k, hk3, ?_⟩
      · rw [realize_memPtopF _ _ _ hH_cl]; exact (hPtop q).mp hqP
      · rw [realize_pleIterF (q := (7 : Fin 8)) (p := (6 : Fin 8)) _ (hPtop_pf q hqP) (hPtop_pf p hpP)]
        exact hple
      · exact (hmem_pair Eset γ₁ γ₂ k q).mpr hmem

/-! ### 2. Countable Maximal Antichain Lemma Inside Any Model `N ⊨ ZFC` -/

/-- Inside any `N ⊨ ZFC`, given a `ω₁`-cc poset `ℙ` and a dense subset `S ⊆ ℙ.P`,
there exists a maximal antichain `A ⊆ S` of `ℙ` with `CardLeM A (omegaM N)`. -/
lemma exists_countable_max_antichain {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    (ℙ : ForcingPoset N) (hcc : IsKappaCCM ℙ (succCardM (omegaM N)))
    {S : N} (hS : IsDenseM ℙ S) :
    ∃ A : N, A ⊆ₘ S ∧ CardLeM A (omegaM N) ∧
      (∀ p q : N, p ∈ₘ A → q ∈ₘ A → p ≠ q → ¬ compat ℙ p q) ∧
      (∀ u : N, u ∈ₘ ℙ.P → ∃ q : N, q ∈ₘ A ∧ compat ℙ u q) := by
  obtain ⟨θ, hθ_ord, e, he_bij⟩ := well_order_exists S
  -- Transfinite recursion on `θ`: at step `i < θ`, pick `1` iff `e ⬝ₘ i` is incompatible with all earlier chosen `e ⬝ₘ j` (`j < i`)!
  have hGood_def : Def1 N (fun f =>
      ∀ j : N, j ∈ₘ domM f → (f ⬝ₘ j) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ domM f) (e ⬝ₘ j)) := by
    have h4 : Definable N (fun xs : Fin 4 → N =>
        -- 0=f, 1=j, 2=domM f, 3=e ⬝ₘ 2
        domM (xs 0) = xs 2 ∧ (e ⬝ₘ xs 2) = xs 3 ∧
        (xs 1 ∈ₘ xs 2 → (xs 0 ⬝ₘ xs 1) = natToM N 1 → ¬ compat ℙ (xs 3) (e ⬝ₘ xs 1))) := by
      have hnotc : Definable N (fun xs : Fin 4 → N => ¬ compat ℙ (xs 3) (e ⬝ₘ xs 1)) :=
        ((Definable.ex (((DefFn2.fix_left defFn2_appM e).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
          ((def2_compat ℙ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)))).iff_of_equiv fun xs =>
          ⟨fun ⟨v, hv, hc⟩ => by have hv' : (e ⬝ₘ xs 1) = v := hv; rw [hv']; exact hc, fun hc => ⟨e ⬝ₘ xs 1, rfl, hc⟩⟩).not
      have hf1 : Definable N (fun xs : Fin 4 → N => (xs 0 ⬝ₘ xs 1) = natToM N 1) :=
        (Def2.of_def3_third (natToM N 1) defFn2_appM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)
      exact (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (((DefFn2.fix_left defFn2_appM e).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
          ((Definable.mem 1 2).imp (hf1.imp hnotc)))
    have h2 : Definable N (fun xs : Fin 2 → N =>
        xs 1 ∈ₘ domM (xs 0) → (xs 0 ⬝ₘ xs 1) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ domM (xs 0)) (e ⬝ₘ xs 1)) :=
      (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨d, ed, h1, h2, h3⟩ => by have h1' : domM (xs 0) = d := h1; have h2' : (e ⬝ₘ d) = ed := h2; rw [h1', h2']; exact h3,
         fun h => ⟨domM (xs 0), e ⬝ₘ domM (xs 0), rfl, rfl, h⟩⟩
    exact Definable.all h2
  let stepFn : N → N := open Classical in fun f =>
    if ∀ j : N, j ∈ₘ domM f → (f ⬝ₘ j) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ domM f) (e ⬝ₘ j)
    then natToM N 1 else emptyM N
  have hstep_def : DefFn1 N stepFn :=
    (((Def2.of_def1_left hGood_def).and (DefFn1.const (natToM N 1))).or
      ((Def2.of_def1_left hGood_def.not).and (DefFn1.const (emptyM N)))).iff_of_equiv fun f y => by
      classical
      dsimp only [stepFn]
      by_cases hc : ∀ j : N, j ∈ₘ domM f → (f ⬝ₘ j) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ domM f) (e ⬝ₘ j)
      · rw [ite_eq_left_iff.mpr fun h => (h hc).elim]; exact ⟨fun h => h.elim (fun a => a.2) (fun b => (b.1 hc).elim), fun h => Or.inl ⟨hc, h⟩⟩
      · rw [ite_eq_right_iff.mpr fun h => (hc h).elim]; exact ⟨fun h => h.elim (fun a => (hc a.1).elim) (fun b => b.2), fun h => Or.inr ⟨hc, h⟩⟩
  obtain ⟨g, _, hg_fn, hg_rec⟩ := transfinite_rec hstep_def θ hθ_ord
  have hdom_res : ∀ i : N, i ∈ₘ θ → domM (restrictM g i) = i := fun i hi => by
    have hrf := isFuncM_restrict hg_fn (hθ_ord.1 i hi)
    exact extM fun x => by
      rw [mem_domM]
      exact ⟨fun ⟨y, hxy⟩ => (opairM_mem_prodM.mp (hrf.1 _ hxy)).1,
        fun hx => ⟨restrictM g i ⬝ₘ x, opairM_appM_mem hrf hx⟩⟩
  have h1ne0 : natToM N 1 ≠ emptyM N := fun h' =>
    notMem_emptyM (emptyM N) (by have hm : emptyM N ∈ₘ natToM N 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h'] at hm)
  have hg_iff : ∀ i : N, i ∈ₘ θ →
      ((g ⬝ₘ i) = natToM N 1 ↔ ∀ j : N, j ∈ₘ i → (g ⬝ₘ j) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ i) (e ⬝ₘ j)) := fun i hi => by
    classical
    rw [hg_rec i hi]; dsimp only [stepFn]; rw [hdom_res i hi]
    have heq : (∀ j : N, j ∈ₘ i → (restrictM g i ⬝ₘ j) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ i) (e ⬝ₘ j)) ↔
        (∀ j : N, j ∈ₘ i → (g ⬝ₘ j) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ i) (e ⬝ₘ j)) := by
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [appM_restrict hg_fn (hθ_ord.1 i hi) hj]
    rw [heq]
    by_cases hc : ∀ j : N, j ∈ₘ i → (g ⬝ₘ j) = natToM N 1 → ¬ compat ℙ (e ⬝ₘ i) (e ⬝ₘ j)
    · rw [ite_eq_left_iff.mpr fun h => (h hc).elim]; exact iff_of_true rfl hc
    · rw [ite_eq_right_iff.mpr fun h => (hc h).elim]; exact iff_of_false h1ne0.symm hc
  let I := sepM θ (Def1.comp_fn (DefFn2.fix_left defFn2_appM g) (Def1.eq_const (natToM N 1)))
  let A := funcImgM e I
  have hA_sub_S : A ⊆ₘ S := fun x hx => by
    rcases mem_funcImgM.mp hx with ⟨i, hi, rfl⟩
    exact appM_mem he_bij.1.1 ((mem_sepM _).mp hi).1
  have hA_ac : ∀ p q : N, p ∈ₘ A → q ∈ₘ A → p ≠ q → ¬ compat ℙ p q := fun p q hp hq hne => by
    rcases mem_funcImgM.mp hp with ⟨i, hi, rfl⟩
    rcases mem_funcImgM.mp hq with ⟨j, hj, rfl⟩
    have hi' := (mem_sepM _).mp hi; have hj' := (mem_sepM _).mp hj
    rcases ord_trichotomy (isOrdinalM_mem hθ_ord hi'.1) (isOrdinalM_mem hθ_ord hj'.1) with hlt | heq | hgt
    · exact fun hc => (hg_iff j hj'.1).mp hj'.2 i hlt hi'.2 (compat_symm ℙ hc)
    · exact (hne (congrArg (fun x => e ⬝ₘ x) heq)).elim
    · exact (hg_iff i hi'.1).mp hi'.2 j hgt hj'.2
  have hA_max : ∀ u : N, u ∈ₘ ℙ.P → ∃ q : N, q ∈ₘ A ∧ compat ℙ u q := fun u hu => by
    obtain ⟨v, hvS, hvu⟩ := hS.2 u hu
    obtain ⟨i, hiθ, hev⟩ := he_bij.2 v hvS
    by_cases hi1 : (g ⬝ₘ i) = natToM N 1
    · exact ⟨v, hev ▸ mem_funcImgM.mpr ⟨i, (mem_sepM _).mpr ⟨hiθ, hi1⟩, rfl⟩, v, hS.1 v hvS, hvu, ℙ.refl v (hS.1 v hvS)⟩
    · have hnot := (hg_iff i hiθ).not.mp hi1
      push Not at hnot
      obtain ⟨j, hji, hj1, hcomp⟩ := hnot
      have hjθ : j ∈ₘ θ := hθ_ord.1 i hiθ j hji
      obtain ⟨w, hwP, hwe1, hwe2⟩ := hcomp
      rw [hev] at hwe1
      exact ⟨e ⬝ₘ j, mem_funcImgM.mpr ⟨j, (mem_sepM _).mpr ⟨hjθ, hj1⟩, rfl⟩,
        w, hwP, ℙ.trans w v u hwe1 hvu, hwe2⟩
  have hA_cnt : CardLeM A (omegaM N) := by
    have hlt := hcc.2 A ⟨subM_trans hA_sub_S hS.1, hA_ac⟩
    have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := N))
    have hc_lt : cardM A ∈ₘ succCardM (omegaM N) := by
      have h1 := cardM_lt_iff.mpr hlt; rwa [cardM_eq_self hω₁_spec.1] at h1
    have hc_le : cardM A ⊆ₘ omegaM N := hω₁_spec.2.2.2 (cardM A) hc_lt (cardM_isCardinal A)
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq A))) (cardLeM_of_subM hc_le)
  exact ⟨A, hA_sub_S, hA_cnt, hA_ac, hA_max⟩

/-! ### 3. Step-1 Reflection and Coloring Catching (`prelimExt_catches_colorSpec`) -/

section CatchColor

variable [Countable M] {κ U : M}
  (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)

omit [Countable M] in
private lemma fst_mem_vonNeumannM_of_opair {κ a b : M} (hκ : IsLimitOrdM κ)
    (h : opairM a b ∈ₘ vonNeumannM κ) : a ∈ₘ vonNeumannM κ := by
  have hrk : rankM (opairM a b) ∈ₘ κ := (mem_vonNeumannM_iff_rankM_lt hκ).mp h
  have h1 : rankM (singM a) ∈ₘ rankM (opairM a b) := rankM_lt_of_mem (mem_pairM.mpr (Or.inl rfl))
  have h2 : rankM a ∈ₘ rankM (singM a) := rankM_lt_of_mem (mem_singM.mpr rfl)
  exact (mem_vonNeumannM_iff_rankM_lt hκ).mpr (hκ.1.1 _ hrk _ ((rankM_isOrdinal _).1 _ h1 _ h2))

omit [Countable M] in
private lemma snd_mem_vonNeumannM_of_opair {κ a b : M} (hκ : IsLimitOrdM κ)
    (h : opairM a b ∈ₘ vonNeumannM κ) : b ∈ₘ vonNeumannM κ := by
  have hrk : rankM (opairM a b) ∈ₘ κ := (mem_vonNeumannM_iff_rankM_lt hκ).mp h
  have h1 : rankM (pairM a b) ∈ₘ rankM (opairM a b) := rankM_lt_of_mem (mem_pairM.mpr (Or.inr rfl))
  have h2 : rankM b ∈ₘ rankM (pairM a b) := rankM_lt_of_mem (mem_pairM.mpr (Or.inr rfl))
  exact (mem_vonNeumannM_iff_rankM_lt hκ).mpr (hκ.1.1 _ hrk _ ((rankM_isOrdinal _).1 _ h1 _ h2))

/-- One-step `M`-decision of a pair `(γ₁, γ₂) ∈ κ × κ` below any `r ≤_ℝ r₀` where `r₀` forces
`colorSpecH_F`: produces `r' ≤_ℝ r` and an antichain `A ⊆ 3 × P_{fstM r'}` maximal in `P_{fstM r'}`
with `r' ⊩_ℝ allColorMemF ![τ_E, checkM γ₁, checkM γ₂, checkM A]`! -/
lemma exists_decide_pair_prelim
    {hκ_inacc : IsStronglyInaccessibleM κ}
    {r₀ : M} {τE : PName (prelimPoset hκ_inacc)}
    {tupE : Fin 3 → PName (prelimPoset hκ_inacc)}
    (htup0 : tupE 0 = ⟨Gdot (prelimPoset hκ_inacc), isPName_Gdot _⟩)
    (htup1 : tupE 1 = ⟨checkM (prelimPoset hκ_inacc) κ, isPName_checkM _ κ⟩)
    (htup2 : tupE 2 = τE)
    (hr₀F : Forces (prelimPoset hκ_inacc) r₀ colorSpecH_F (fun i : Fin 3 => (tupE i).1))
    {r γ₁ γ₂ : M} (hr : ple (prelimPoset hκ_inacc) r r₀) (hγ₁ : γ₁ ∈ₘ κ) (hγ₂ : γ₂ ∈ₘ κ) :
    ∃ r' A : M,
      ple (prelimPoset hκ_inacc) r' r ∧
      let P' := iterPseq (sndM r') ⬝ₘ fstM r'
      A ⊆ₘ prodM (natToM M 3) P' ∧
      (∀ k₁ k₂ q : M, opairM k₁ q ∈ₘ A → opairM k₂ q ∈ₘ A → k₁ = k₂) ∧
      (∀ k₁ q₁ k₂ q₂ : M, opairM k₁ q₁ ∈ₘ A → opairM k₂ q₂ ∈ₘ A → q₁ ≠ q₂ →
        ¬ ∃ w : M, w ∈ₘ P' ∧ pleIter w q₁ ∧ pleIter w q₂) ∧
      (∀ u : M, u ∈ₘ P' → ∃ k q : M, opairM k q ∈ₘ A ∧ ∃ w : M, w ∈ₘ P' ∧ pleIter w u ∧ pleIter w q) ∧
      Forces (prelimPoset hκ_inacc) r' allColorMemF
        ![τE.1, checkM (prelimPoset hκ_inacc) γ₁, checkM (prelimPoset hκ_inacc) γ₂, checkM (prelimPoset hκ_inacc) A] := by
  have hrP : r ∈ₘ (prelimPoset hκ_inacc).P := ple_mem_left (prelimPoset hκ_inacc) hr
  obtain ⟨H', hrH', hH'⟩ := exists_generic_filter (prelimPoset hκ_inacc) hrP
  have hr₀H' : r₀ ∈ H' := hH'.upward hrH' (ple_mem_right (prelimPoset hκ_inacc) hr) hr
  let : ForcingExt (prelimPoset hκ_inacc) hH' ⊨ ZFC := forcingExt_models_ZFC (prelimPoset hκ_inacc) hH'
  set j' := embedG (prelimPoset hκ_inacc) hH'
  obtain ⟨Qκ, hQκ, hQκ_ge, hcc, hκ₁_reg, _, _, hPtop_iff⟩ := prelimExt_generic_iter hκ_inacc hH'
  set Pκ' := iterPseq Qκ ⬝ₘ j' κ
  set E' := mkExt (prelimPoset hκ_inacc) hH' τE
  have hH_cl : ∀ r' : ForcingExt (prelimPoset hκ_inacc) hH', r' ∈ₘ HSetM1 hκ_inacc hH' →
      ∃ α' Q' : ForcingExt (prelimPoset hκ_inacc) hH', r' = opairM α' Q' ∧ IsCleanShelahIterM α' Q' := fun r' hr' => by
    rcases (mem_HSetM1_iff hκ_inacc hH' r').mp hr' with ⟨x, hxH, rfl⟩
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH'.sub_P x hxH) with ⟨α, Q, rfl, hακ, hQ⟩
    exact ⟨j' α, j' Q, embedG_opairM (prelimPoset hκ_inacc) hH' α Q, embedG_isCleanShelahIterM hκ_inacc hH' hακ hQ⟩
  have hPtop_H : ∀ u : ForcingExt (prelimPoset hκ_inacc) hH', u ∈ₘ Pκ' ↔
      ∃ r' : ForcingExt (prelimPoset hκ_inacc) hH', r' ∈ₘ HSetM1 hκ_inacc hH' ∧ u ∈ₘ (iterPseq (sndM r') ⬝ₘ fstM r') := fun u => by
    rw [hPtop_iff u]; constructor
    · rintro ⟨x, hxH, hu⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH'.sub_P x hxH) with ⟨α, Q, rfl, _, hQ⟩
      rw [fstM_opairM, sndM_opairM] at hu
      refine ⟨j' (opairM α Q), (mem_HSetM1_iff hκ_inacc hH' _).mpr ⟨opairM α Q, hxH, rfl⟩, ?_⟩
      have hPQ : iterPseq (j' Q) = j' (iterPseq Q) := by
        conv_lhs => rw [hQ.2.2.2.2.2.2]
        dsimp only [packIter, iterPseq, j']; rw [embedG_opairM (prelimPoset hκ_inacc) hH', fstM_opairM]
      dsimp only [j'] at hPQ ⊢
      rw [embedG_opairM (prelimPoset hκ_inacc) hH', fstM_opairM, sndM_opairM, hPQ, ← embedG_appM_any hκ_inacc hH']
      exact hu
    · rintro ⟨r', hr', hu⟩
      rcases (mem_HSetM1_iff hκ_inacc hH' r').mp hr' with ⟨x, hxH, rfl⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH'.sub_P x hxH) with ⟨α, Q, rfl, _, hQ⟩
      have hPQ : iterPseq (j' Q) = j' (iterPseq Q) := by
        conv_lhs => rw [hQ.2.2.2.2.2.2]
        dsimp only [packIter, iterPseq, j']; rw [embedG_opairM (prelimPoset hκ_inacc) hH', fstM_opairM]
      dsimp only [j'] at hPQ hu
      rw [embedG_opairM (prelimPoset hκ_inacc) hH', fstM_opairM, sndM_opairM, hPQ, ← embedG_appM_any hκ_inacc hH'] at hu
      exact ⟨opairM α Q, hxH, by rw [fstM_opairM, sndM_opairM]; exact hu⟩
  have hPκ'_pf : ∀ u : ForcingExt (prelimPoset hκ_inacc) hH', u ∈ₘ Pκ' → IsPartFuncM u := fun u hu =>
    (mem_finPartFunsM.mp ((hQκ.1.2.2.2.2.2 (j' κ) (mem_succOrdM.mpr (Or.inl rfl)) u).mp hu).1).2.2
  have hE'_spec : (∀ a b k₁ k₂ p : ForcingExt (prelimPoset hκ_inacc) hH',
        opairM (opairM a b) (opairM k₁ p) ∈ₘ E' →
        opairM (opairM a b) (opairM k₂ p) ∈ₘ E' → k₁ = k₂) ∧
      (∀ a b p : ForcingExt (prelimPoset hκ_inacc) hH', a ∈ₘ j' κ → b ∈ₘ j' κ → p ∈ₘ Pκ' →
        ∃ q k : ForcingExt (prelimPoset hκ_inacc) hH', q ∈ₘ Pκ' ∧ pleIter q p ∧ k ∈ₘ natToM (ForcingExt (prelimPoset hκ_inacc) hH') 3 ∧
          opairM (opairM a b) (opairM k q) ∈ₘ E') := by
    have hreal : colorSpecH_F.Realize Empty.elim (fun i : Fin 3 => mkExt (prelimPoset hκ_inacc) hH' (tupE i)) :=
      (truth_lemma (prelimPoset hκ_inacc) hH' colorSpecH_F tupE).mpr ⟨r₀, hr₀H', hr₀F⟩
    have hvec : (fun i : Fin 3 => mkExt (prelimPoset hκ_inacc) hH' (tupE i)) = ![HSetM1 hκ_inacc hH', j' κ, E'] := by
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))) i
      · change mkExt (prelimPoset hκ_inacc) hH' (tupE 0) = HSetM1 hκ_inacc hH'; rw [htup0]; rfl
      · change mkExt (prelimPoset hκ_inacc) hH' (tupE 1) = j' κ; rw [htup1]; rfl
      · change mkExt (prelimPoset hκ_inacc) hH' (tupE 2) = E'; rw [htup2]
    have hreal' : colorSpecH_F.Realize Empty.elim ![HSetM1 hκ_inacc hH', j' κ, E'] :=
      Eq.mp (congrArg (colorSpecH_F.Realize Empty.elim) hvec) hreal
    exact (realize_colorSpecH_F _ _ _ hH_cl Pκ' hPtop_H hPκ'_pf).mp hreal'
  have hκ_inf : IsInfCardinalM κ := hκ_inacc.1.1
  have hω_lt_κ : omegaM M ∈ₘ κ := hκ_inacc.2.1
  -- Build a countable maximal antichain `A' ⊆ S' := {q ∈ Pκ' : ∃ k ∈ 3, ((j' γ₁, j' γ₂), (k, q)) ∈ E'}`!
  set ℙκ' := mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))
  have hS'_def : Def1 (ForcingExt (prelimPoset hκ_inacc) hH') (fun q => ∃ k : ForcingExt (prelimPoset hκ_inacc) hH', k ∈ₘ natToM (ForcingExt (prelimPoset hκ_inacc) hH') 3 ∧
      opairM (opairM (j' γ₁) (j' γ₂)) (opairM k q) ∈ₘ E') := by
    have h3 : Def2 (ForcingExt (prelimPoset hκ_inacc) hH') (fun q k => k ∈ₘ natToM (ForcingExt (prelimPoset hκ_inacc) hH') 3 ∧
        opairM (opairM (j' γ₁) (j' γ₂)) (opairM k q) ∈ₘ E') := by
      have hm : Def2 (ForcingExt (prelimPoset hκ_inacc) hH') (fun q k => opairM (opairM (j' γ₁) (j' γ₂)) (opairM k q) ∈ₘ E') :=
        (Definable.ex (Definable.ex
          ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2)).and
            (((DefFn2.fix_left defFn2_opairM (opairM (j' γ₁) (j' γ₂))).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
              ((Def1.mem_const E').reindex (fun _ : Fin 1 => 3)))))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : opairM (xs 1) (xs 0) = a := h1; have h2' : opairM (opairM (j' γ₁) (j' γ₂)) a = b := h2; dsimp only; rw [h1', h2']; exact h3,
           fun h => ⟨_, _, rfl, rfl, h⟩⟩
      exact (Def2.of_def1_right (Def1.mem_const (natToM (ForcingExt (prelimPoset hκ_inacc) hH') 3))).and hm
    exact Def1.ex_of_def2 h3
  let S' := sepM Pκ' hS'_def
  have hS'_dense : IsDenseM ℙκ' S' := ⟨sepM_sub hS'_def, fun u hu => by
    obtain ⟨q, k, hqP, hqple, hk3, hqE⟩ := hE'_spec.2 (j' γ₁) (j' γ₂) u
      ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hγ₁) ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hγ₂) hu
    exact ⟨q, (mem_sepM hS'_def).mpr ⟨hqP, k, hk3, hqE⟩,
      (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hqP, hu, hqple⟩⟩⟩
  obtain ⟨A', hA'_sub, hA'_cnt, hA'_ac, hA'_max⟩ := exists_countable_max_antichain ℙκ' hcc hS'_dense
  -- Bound `⋃_{q ∈ A'} domM q ⊆ j' β` for some `β ∈ κ`!
  let Udom := sUnionM (imageM A' defFn1_domM)
  have hUdom_sub : Udom ⊆ₘ j' κ := fun x hx => by
    rcases mem_sUnionM.mp hx with ⟨d, hd, hxd⟩
    rcases (mem_imageM defFn1_domM).mp hd with ⟨q, hqA, rfl⟩
    have hqP : q ∈ₘ Pκ' := hS'_dense.1 q (hA'_sub q hqA)
    exact domM_sub_of_finPartFunsM ((hQκ.1.2.2.2.2.2 (j' κ) (mem_succOrdM.mpr (Or.inl rfl)) q).mp hqP).1 x hxd
  have hUdom_cnt : CardLeM Udom (omegaM (ForcingExt (prelimPoset hκ_inacc) hH')) := by
    have hω_inf : IsInfCardinalM (omegaM (ForcingExt (prelimPoset hκ_inacc) hH')) := ⟨omegaM_isCardinal, subM_refl _⟩
    have hI_le : CardLeM (imageM A' defFn1_domM) (omegaM (ForcingExt (prelimPoset hκ_inacc) hH')) :=
      cardLeM_trans (cardLeM_imageM defFn1_domM fun _ => mem_imageM _) hA'_cnt
    refine cardLeM_sUnion hω_inf hI_le fun d hd => ?_
    rcases (mem_imageM defFn1_domM).mp hd with ⟨q, hqA, rfl⟩
    have hqP : q ∈ₘ Pκ' := hS'_dense.1 q (hA'_sub q hqA)
    have hfin := domM_isFiniteM_of_finPartFunsM ((hQκ.1.2.2.2.2.2 (j' κ) (mem_succOrdM.mpr (Or.inl rfl)) q).mp hqP).1
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (cardLeM_of_subM (omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin)))
  have hUdom_lt : cardM Udom ∈ₘ j' κ := by
    have h1 : cardM Udom ⊆ₘ omegaM (ForcingExt (prelimPoset hκ_inacc) hH') := by
      rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr hUdom_cnt
    have hω_lt : omegaM (ForcingExt (prelimPoset hκ_inacc) hH') ∈ₘ j' κ := by
      rw [← embedG_omegaM (prelimPoset hκ_inacc) hH']; exact (embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hω_lt_κ
    rcases (ord_sub_iff (cardM_isCardinal Udom).1 omegaM_isOrdinal).mp h1 with hl | he
    · exact hκ₁_reg.1.1.1.1 _ hω_lt _ hl
    · exact he ▸ hω_lt
  obtain ⟨eU, heU_bij⟩ := cardM_cardEq Udom
  obtain ⟨β', hβ'κ, hβ'bd⟩ := hκ₁_reg.2 _ eU hUdom_lt (isFuncM_cod_mono heU_bij.1.1 hUdom_sub)
  rcases (mem_embedG_iff (prelimPoset hκ_inacc) hH' β' κ).mp hβ'κ with ⟨β, hβκ, rfl⟩
  -- Pick `r₁ ∈ H'` extending `r` with `β ∈ fstM r₁`!
  have hDβ_def : Def1 M (fun x => β ∈ₘ fstM x) := Def1.comp_fn defFn1_fstM (Def1.const_mem β)
  obtain ⟨rβ, hrβH', hrβD⟩ := hH'.generic (sepM (prelimPoset hκ_inacc).P hDβ_def) ⟨sepM_sub hDβ_def, fun x hx => by
    obtain ⟨x', hx'P, hle, hβx'⟩ := prelimPoset_dense_ge_ord hκ_inacc hβκ hx
    exact ⟨x', (mem_sepM hDβ_def).mpr ⟨hx'P, hβx'⟩, hle⟩⟩
  obtain ⟨r₁, hr₁H', hr₁r, hr₁β⟩ := hH'.compat hrH' hrβH'
  rcases (mem_prelimPoset_P hκ_inacc).mp (hH'.sub_P r₁ hr₁H') with ⟨α₁, Q₁, rfl, hα₁κ, hQ₁⟩
  have hβα₁ : β ∈ₘ α₁ := by
    have h := ((ple_prelimPoset_iff hκ_inacc).mp hr₁β).2.2.1 β ((mem_sepM hDβ_def).mp hrβD).2
    rwa [fstM_opairM] at h
  -- Show `A' ⊆ j' (iterPseq Q₁ ⬝ₘ α₁)` and form `E_pair' ⊆ j' (prodM 3 P₁)`!
  have hge₁ := plePrelim_app (embedG_isCleanShelahIterM hκ_inacc hH' hα₁κ hQ₁) hQκ
    (by rw [← embedG_opairM (prelimPoset hκ_inacc) hH']; exact hQκ_ge (opairM α₁ Q₁) hr₁H')
  have hPQ₁ : iterPseq (j' Q₁) = j' (iterPseq Q₁) := by
    conv_lhs => rw [hQ₁.2.2.2.2.2.2]; dsimp only [packIter, iterPseq, j']; rw [embedG_opairM (prelimPoset hκ_inacc) hH', fstM_opairM]
    rfl
  have hP₁_eq : (iterPseq Qκ ⬝ₘ j' α₁) = j' (iterPseq Q₁ ⬝ₘ α₁) := by
    rw [hge₁.2.1 (j' α₁) (mem_succOrdM.mpr (Or.inl rfl)), hPQ₁, ← embedG_appM_any hκ_inacc hH']
  have hA'_in_P₁ : A' ⊆ₘ j' (iterPseq Q₁ ⬝ₘ α₁) := fun q hqA => by
    rw [← hP₁_eq]
    have hqP : q ∈ₘ Pκ' := hS'_dense.1 q (hA'_sub q hqA)
    have hqpf := ((hQκ.1.2.2.2.2.2 (j' κ) (mem_succOrdM.mpr (Or.inl rfl)) q).mp hqP).1
    have hqdom : domM q ⊆ₘ j' α₁ := fun a ha => by
      have haU : a ∈ₘ Udom := mem_sUnionM.mpr ⟨domM q, (mem_imageM defFn1_domM).mpr ⟨q, hqA, rfl⟩, ha⟩
      obtain ⟨i, hi, rfl⟩ := heU_bij.2 a haU
      exact (isOrdinalM_mem hκ₁_reg.1.1.1 ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hα₁κ)).1 (j' β) ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hβα₁) _ (hβ'bd i hi)
    have h1 := restrictSet_ord_mem_iter hQκ.1 (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hα₁κ)))
      (mem_succOrdM.mpr (Or.inl rfl)) ((embedG_subM (prelimPoset hκ_inacc) hH').mpr (hκ_inf.1.1.1 α₁ hα₁κ)) hqP
    rwa [restrictSet_eq_self hqpf hqdom] at h1
  -- Form `E_pair' := sepM (prodM (natToM M' 3) A') (fun p => opairM (opairM (j' γ₁) (j' γ₂)) p ∈ₘ E')`!
  have hEp_def : Def1 (ForcingExt (prelimPoset hκ_inacc) hH') (fun p => opairM (opairM (j' γ₁) (j' γ₂)) p ∈ₘ E') :=
    Def1.comp_fn (DefFn2.fix_left defFn2_opairM (opairM (j' γ₁) (j' γ₂))) (Def1.mem_const E')
  let Ep' := sepM (prodM (natToM (ForcingExt (prelimPoset hκ_inacc) hH') 3) A') hEp_def
  have hEp'_sub : Ep' ⊆ₘ j' (prodM (natToM M 3) (iterPseq Q₁ ⬝ₘ α₁)) := fun p hp => by
    dsimp only [j']; rw [embedG_prodM (prelimPoset hκ_inacc) hH', embedG_natToM hκ_inacc hH' 3]
    rcases mem_prodM.mp ((mem_sepM hEp_def).mp hp).1 with ⟨k, hk, q, hq, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hk, hA'_in_P₁ q hq⟩
  -- Since `prodM 3 (iterPseq Q₁ ⬝ₘ α₁) ∈ V_κ`, it has cardinality `< κ`, so `Ep' = j' A` for some `A ∈ M`!
  have hprod_lt : CardLtM (prodM (natToM M 3) (iterPseq Q₁ ⬝ₘ α₁)) κ := by
    have hV := cleanShelahIter_mem_vonNeumannM hκ_inacc hα₁κ hQ₁
    have hQ₁V := snd_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1 hV
    have hPseqV := fst_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1
      (by rwa [hQ₁.2.2.2.2.2.2] at hQ₁V)
    have hα₁P_V : opairM α₁ (iterPseq Q₁ ⬝ₘ α₁) ∈ₘ vonNeumannM κ :=
      (mem_vonNeumannM_iff_rankM_lt (vonNeumannM_inacc_basics hκ_inacc).1).mpr
        (hκ_inf.1.1.1 _ ((mem_vonNeumannM_iff_rankM_lt (vonNeumannM_inacc_basics hκ_inacc).1).mp hPseqV) _
          (rankM_lt_of_mem (hQ₁.1.2.1 α₁ (mem_succOrdM.mpr (Or.inl rfl)))))
    have hP₁V : (iterPseq Q₁ ⬝ₘ α₁) ∈ₘ vonNeumannM κ :=
      snd_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1 hα₁P_V
    have h3V : natToM M 3 ∈ₘ vonNeumannM κ :=
      ord_mem_vonNeumannM (vonNeumannM_inacc_basics hκ_inacc).1 (hκ_inf.2 _ (natToM_mem_omegaM 3))
    have hprV := prodM_mem_vonNeumannM (vonNeumannM_inacc_basics hκ_inacc).1 h3V hP₁V
    have hrank_lt : rankM (prodM (natToM M 3) (iterPseq Q₁ ⬝ₘ α₁)) ∈ₘ κ :=
      (mem_vonNeumannM_iff_rankM_lt (vonNeumannM_inacc_basics hκ_inacc).1).mp hprV
    have hsubV : prodM (natToM M 3) (iterPseq Q₁ ⬝ₘ α₁) ⊆ₘ vonNeumannM (rankM (prodM (natToM M 3) (iterPseq Q₁ ⬝ₘ α₁))) :=
      subM_vonNeumannM_rankM _
    -- Prove `∀ β < κ, CardLtM (vonNeumannM β) κ` by `ord_ind` using `V_β = ⋃_{η < β} 𝒫(V_η)`!
    have hV_card : ∀ β : M, IsOrdinalM β → β ∈ₘ κ → CardLtM (vonNeumannM β) κ := by
      have hP : Def1 M (fun β => β ∈ₘ κ → CardLtM (vonNeumannM β) κ) :=
        (Def1.mem_const κ).imp (Def1.comp_fn defFn1_vonNeumannM (Def1.of_def2_right κ def2_cardLtM))
      refine ord_ind hP fun β hβ_ord ih hβκ => ?_
      have hPV_def : DefFn1 M (fun η => powersetM (vonNeumannM η)) :=
        DefFn1.comp defFn1_vonNeumannM defFn1_powersetM
      have hVeq : vonNeumannM β = sUnionM (imageM β hPV_def) := extM fun x => by
        rw [mem_vonNeumannM hβ_ord, mem_sUnionM]; constructor
        · rintro ⟨η, hηβ, hxη⟩
          exact ⟨powersetM (vonNeumannM η), (mem_imageM hPV_def).mpr ⟨η, hηβ, rfl⟩, mem_powersetM.mpr hxη⟩
        · rintro ⟨P, hP, hxP⟩
          rcases (mem_imageM hPV_def).mp hP with ⟨η, hηβ, rfl⟩
          exact ⟨η, hηβ, mem_powersetM.mp hxP⟩
      rw [hVeq]
      have hpow_lt_fn : ∀ η : M, η ∈ₘ β → cardM (powersetM (vonNeumannM η)) ∈ₘ κ := fun η hηβ => by
        have hηlt := ih η hηβ (hκ_inf.1.1.1 β hβκ η hηβ)
        have hc : cardM (vonNeumannM η) ∈ₘ κ := by rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hηlt
        have hpow_lt := hκ_inacc.2.2 _ hc
        obtain ⟨e, he_bij⟩ := cardM_cardEq (vonNeumannM η)
        have hpow_eq : CardEqM (powersetM (vonNeumannM η)) (powersetM (cardM (vonNeumannM η))) := by
          let Φ := mkFuncM (powersetM (vonNeumannM η)) (DefFn2.fix_left defFn2_funcImgM (invFuncM e (vonNeumannM η)))
          have hinv := isBijM_invFuncM he_bij
          have hΦ_ran : ∀ X : M, X ∈ₘ powersetM (vonNeumannM η) → funcImgM (invFuncM e (vonNeumannM η)) X ∈ₘ powersetM (cardM (vonNeumannM η)) :=
            fun X hX => mem_powersetM.mpr fun z hz => by rcases mem_funcImgM.mp hz with ⟨x, hx, rfl⟩; exact appM_mem hinv.1.1 (mem_powersetM.mp hX x hx)
          refine ⟨Φ, ⟨isFuncM_mkFuncM _ hΦ_ran, fun X₁ h1 X₂ h2 heq => ?_⟩, fun Y hY => ?_⟩
          · rw [appM_mkFuncM _ hΦ_ran h1, appM_mkFuncM _ hΦ_ran h2] at heq
            apply extM; intro x; constructor
            · intro hx1; have hm : (invFuncM e (vonNeumannM η) ⬝ₘ x) ∈ₘ funcImgM (invFuncM e (vonNeumannM η)) X₂ := heq ▸ mem_funcImgM.mpr ⟨x, hx1, rfl⟩
              rcases mem_funcImgM.mp hm with ⟨y, hy2, hyx⟩
              exact hinv.1.2 y (mem_powersetM.mp h2 y hy2) x (mem_powersetM.mp h1 x hx1) hyx ▸ hy2
            · intro hx2; have hm : (invFuncM e (vonNeumannM η) ⬝ₘ x) ∈ₘ funcImgM (invFuncM e (vonNeumannM η)) X₁ := heq.symm ▸ mem_funcImgM.mpr ⟨x, hx2, rfl⟩
              rcases mem_funcImgM.mp hm with ⟨y, hy1, hyx⟩
              exact hinv.1.2 y (mem_powersetM.mp h1 y hy1) x (mem_powersetM.mp h2 x hx2) hyx ▸ hy1
          · have hfe : funcImgM e Y ∈ₘ powersetM (vonNeumannM η) :=
              mem_powersetM.mpr fun x hx => by rcases mem_funcImgM.mp hx with ⟨a, ha, rfl⟩; exact appM_mem he_bij.1.1 (mem_powersetM.mp hY a ha)
            refine ⟨funcImgM e Y, hfe, ?_⟩
            rw [appM_mkFuncM _ hΦ_ran hfe]
            apply extM; intro a; rw [mem_funcImgM]; constructor
            · rintro ⟨x, hx, rfl⟩; rcases mem_funcImgM.mp hx with ⟨b, hb, rfl⟩
              rwa [appM_invFuncM_left he_bij (mem_powersetM.mp hY b hb)]
            · intro haY; exact ⟨e ⬝ₘ a, mem_funcImgM.mpr ⟨a, haY, rfl⟩, appM_invFuncM_left he_bij (mem_powersetM.mp hY a haY)⟩
        have hlt' := cardLtM_of_le_cardLtM hκ_inf (cardLeM_of_cardEqM hpow_eq) hpow_lt
        rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hlt'
      have hcPV_def : DefFn1 M (fun η => cardM (powersetM (vonNeumannM η))) :=
        DefFn1.comp hPV_def defFn1_cardM
      obtain ⟨μ, hμκ, hμbd⟩ := hκ_inacc.1.2 β (mkFuncM β hcPV_def) hβκ (isFuncM_mkFuncM hcPV_def hpow_lt_fn)
      -- Let `θ := cardM (omegaM M ∪ₘ μ ∪ₘ β)`: an infinite cardinal `< κ` bounding both `|imageM β hPV_def|` and every `|P|`!
      set U₀ := (omegaM M ∪ₘ μ) ∪ₘ β
      have hU₀_ord : IsOrdinalM U₀ := ord_union_isOrdinal (ord_union_isOrdinal omegaM_isOrdinal (isOrdinalM_mem hκ_inf.1.1 hμκ)) hβ_ord
      have hU₀_lt : U₀ ∈ₘ κ := by
        have hor : ∀ a b : M, a ∈ₘ κ → b ∈ₘ κ → (a ∪ₘ b) ∈ₘ κ := fun a b ha hb => by
          rcases ord_trichotomy (isOrdinalM_mem hκ_inf.1.1 ha) (isOrdinalM_mem hκ_inf.1.1 hb) with h1 | h1 | h1
          · have hm : a ∪ₘ b = b := extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim (fun hz => (isOrdinalM_mem hκ_inf.1.1 hb).1 _ h1 _ hz) id, Or.inr⟩
            rwa [hm]
          · have hm : a ∪ₘ b = b := extM fun z => by rw [mem_unionM, h1]; exact ⟨fun h => h.elim id id, Or.inl⟩
            rwa [hm]
          · have hm : a ∪ₘ b = a := extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim id (fun hz => (isOrdinalM_mem hκ_inf.1.1 ha).1 _ h1 _ hz), Or.inl⟩
            rwa [hm]
        exact hor _ _ (hor _ _ hω_lt_κ hμκ) hβκ
      set θ := cardM U₀
      have hθ_inf : IsInfCardinalM θ := ⟨cardM_isCardinal U₀, by
        rw [← cardM_eq_self omegaM_isCardinal]
        exact cardM_le_iff.mpr (cardLeM_of_subM fun x hx => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hx))))⟩
      have hθ_lt : θ ∈ₘ κ := by
        rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr (cardLtM_of_mem_cardinal hκ_inf hU₀_lt)
      have hI_le : CardLeM (imageM β hPV_def) θ :=
        cardLeM_trans (cardLeM_imageM hPV_def fun _ => mem_imageM _)
          (cardLeM_trans (cardLeM_of_subM fun x hx => mem_unionM.mpr (Or.inr hx))
            (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq U₀))))
      have hU_le : CardLeM (sUnionM (imageM β hPV_def)) θ := by
        refine cardLeM_sUnion hθ_inf hI_le fun P hP => ?_
        rcases (mem_imageM hPV_def).mp hP with ⟨η, hηβ, rfl⟩
        have hlt := hμbd η hηβ; rw [appM_mkFuncM hcPV_def hpow_lt_fn hηβ] at hlt
        exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
          (cardLeM_trans (cardLeM_of_subM (fun x hx => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr ((isOrdinalM_mem hκ_inf.1.1 hμκ).1 _ hlt x hx))))))
            (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq U₀))))
      exact cardLtM_of_le_cardLtM hκ_inf hU_le (cardLtM_of_mem_cardinal hκ_inf hθ_lt)
    exact cardLtM_of_le_cardLtM hκ_inf (cardLeM_of_subM hsubV)
      (hV_card _ (isOrdinalM_mem hκ_inf.1.1 hrank_lt) hrank_lt)
  have hEp'_in := (embedG_powersetM_of_cardLt hκ_inacc hH' hprod_lt).symm ▸ mem_powersetM.mpr hEp'_sub
  rcases (mem_embedG_iff (prelimPoset hκ_inacc) hH' Ep' _).mp hEp'_in with ⟨A, hA_pow, hEp'_eq⟩
  have hA_sub₁ : A ⊆ₘ prodM (natToM M 3) (iterPseq Q₁ ⬝ₘ α₁) := mem_powersetM.mp hA_pow
  -- By `truth_lemma` on `allColorMemF` in `M'`, pick `r₂ ∈ H'` forcing `allColorMemF`!
  have hall_real : allColorMemF.Realize Empty.elim ![E', j' γ₁, j' γ₂, j' A] := by
    rw [realize_allColorMemF]; intro kq hkq
    dsimp only [j'] at hkq; rw [← hEp'_eq] at hkq; exact ((mem_sepM hEp_def).mp hkq).2
  let tupA : Fin 4 → PName (prelimPoset hκ_inacc) := ![τE, ⟨checkM (prelimPoset hκ_inacc) γ₁, isPName_checkM _ γ₁⟩, ⟨checkM (prelimPoset hκ_inacc) γ₂, isPName_checkM _ γ₂⟩, ⟨checkM (prelimPoset hκ_inacc) A, isPName_checkM _ A⟩]
  have hvecA : (fun i : Fin 4 => mkExt (prelimPoset hκ_inacc) hH' (tupA i)) = ![E', j' γ₁, j' γ₂, j' A] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
  have hvalA : (fun i : Fin 4 => (tupA i).1) = ![τE.1, checkM (prelimPoset hκ_inacc) γ₁, checkM (prelimPoset hκ_inacc) γ₂, checkM (prelimPoset hκ_inacc) A] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
  obtain ⟨r₂, hr₂H', hr₂F⟩ := (truth_lemma (prelimPoset hκ_inacc) hH' allColorMemF tupA).mp (hvecA.symm ▸ hall_real)
  rw [hvalA] at hr₂F
  -- Take `r' ∈ H'` extending both `r₁` (hence `r`) and `r₂`!
  obtain ⟨r', hr'H', hr'1, hr'2⟩ := hH'.compat hr₁H' hr₂H'
  rcases (mem_prelimPoset_P hκ_inacc).mp (hH'.sub_P r' hr'H') with ⟨α', Q', rfl, hα'κ, hQ'⟩
  have hple_1' := plePrelim_app hQ₁ hQ' ((ple_prelimPoset_iff hκ_inacc).mp hr'1).2.2
  have hP₁_sub' : (iterPseq Q₁ ⬝ₘ α₁) ⊆ₘ (iterPseq Q' ⬝ₘ α') := fun q hq => by
    rw [← hple_1'.2.1 α₁ (mem_succOrdM.mpr (Or.inl rfl))] at hq
    rcases (ord_sub_iff hQ₁.1.1 hQ'.1.1).mp hple_1'.1 with hl | he
    · exact iter_sub_mono hQ'.1 (mem_succOrdM.mpr (Or.inr hl)) (mem_succOrdM.mpr (Or.inl rfl)) hple_1'.1 hq
    · exact he ▸ hq
  have hge' := plePrelim_app (embedG_isCleanShelahIterM hκ_inacc hH' hα'κ hQ') hQκ
    (by rw [← embedG_opairM (prelimPoset hκ_inacc) hH']; exact hQκ_ge (opairM α' Q') hr'H')
  have hPQ' : iterPseq (j' Q') = j' (iterPseq Q') := by
    conv_lhs => rw [hQ'.2.2.2.2.2.2]; dsimp only [packIter, iterPseq, j']; rw [embedG_opairM (prelimPoset hκ_inacc) hH', fstM_opairM]
    rfl
  have hP'_eq : (iterPseq Qκ ⬝ₘ j' α') = j' (iterPseq Q' ⬝ₘ α') := by
    rw [hge'.2.1 (j' α') (mem_succOrdM.mpr (Or.inl rfl)), hPQ', ← embedG_appM_any hκ_inacc hH']
  have hP'_sub_Pκ' : j' (iterPseq Q' ⬝ₘ α') ⊆ₘ Pκ' := fun u hu => by
    rw [← hP'_eq] at hu
    exact iter_sub_mono hQκ.1 (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hα'κ)))
      (mem_succOrdM.mpr (Or.inl rfl)) ((embedG_subM (prelimPoset hκ_inacc) hH').mpr (hκ_inf.1.1.1 α' hα'κ)) hu
  have hA_sub' : A ⊆ₘ prodM (natToM M 3) (iterPseq Q' ⬝ₘ α') := fun z hz => by
    rcases mem_prodM.mp (hA_sub₁ z hz) with ⟨k, hk, q, hq, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hk, hP₁_sub' q hq⟩
  refine ⟨opairM α' Q', A, (prelimPoset hκ_inacc).trans _ _ _ hr'1 hr₁r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fstM_opairM, sndM_opairM]; exact hA_sub'
  · intro k₁ k₂ q h1 h2
    have hm1 : opairM (j' k₁) (j' q) ∈ₘ Ep' := hEp'_eq.symm ▸ (embedG_opairM (prelimPoset hκ_inacc) hH' k₁ q) ▸ (embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr h1
    have hm2 : opairM (j' k₂) (j' q) ∈ₘ Ep' := hEp'_eq.symm ▸ (embedG_opairM (prelimPoset hκ_inacc) hH' k₂ q) ▸ (embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr h2
    exact (embedG_inj (prelimPoset hκ_inacc) hH').mp (hE'_spec.1 _ _ _ _ _ ((mem_sepM hEp_def).mp hm1).2 ((mem_sepM hEp_def).mp hm2).2)
  · rw [fstM_opairM, sndM_opairM]
    intro k₁ q₁ k₂ q₂ h1 h2 hne ⟨w, hwP', hw1, hw2⟩
    have hm1 : opairM (j' k₁) (j' q₁) ∈ₘ Ep' := hEp'_eq.symm ▸ (embedG_opairM (prelimPoset hκ_inacc) hH' k₁ q₁) ▸ (embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr h1
    have hm2 : opairM (j' k₂) (j' q₂) ∈ₘ Ep' := hEp'_eq.symm ▸ (embedG_opairM (prelimPoset hκ_inacc) hH' k₂ q₂) ▸ (embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr h2
    have hq1A : j' q₁ ∈ₘ A' := (opairM_mem_prodM.mp ((mem_sepM hEp_def).mp hm1).1).2
    have hq2A : j' q₂ ∈ₘ A' := (opairM_mem_prodM.mp ((mem_sepM hEp_def).mp hm2).1).2
    have hwPκ : j' w ∈ₘ Pκ' := hP'_sub_Pκ' (j' w) ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hwP')
    exact hA'_ac (j' q₁) (j' q₂) hq1A hq2A (fun h' => hne ((embedG_inj (prelimPoset hκ_inacc) hH').mp h'))
      ⟨j' w, hwPκ,
        (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hwPκ, hS'_dense.1 _ (hA'_sub _ hq1A), (embedG_pleIter hκ_inacc hH').mpr hw1⟩,
        (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hwPκ, hS'_dense.1 _ (hA'_sub _ hq2A), (embedG_pleIter hκ_inacc hH').mpr hw2⟩⟩
  · rw [fstM_opairM, sndM_opairM]
    intro u hu
    have huκ : j' u ∈ₘ Pκ' := hP'_sub_Pκ' (j' u) ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hu)
    obtain ⟨q', hq'A, w', hw'Pκ, hw'u, hw'q⟩ := hA'_max (j' u) huκ
    obtain ⟨k', hk'3, hq'E⟩ := ((mem_sepM hS'_def).mp (hA'_sub q' hq'A)).2
    have hkq_Ep : opairM k' q' ∈ₘ Ep' := (mem_sepM hEp_def).mpr ⟨opairM_mem_prodM.mpr ⟨hk'3, hq'A⟩, hq'E⟩
    rw [hEp'_eq] at hkq_Ep
    rcases (embedG_opairM_mem_iff hκ_inacc hH').mp hkq_Ep with ⟨k, q, hkqA, rfl, rfl⟩
    have hw'res : restrictSet w' (j' α') ∈ₘ j' (iterPseq Q' ⬝ₘ α') := by
      rw [← hP'_eq]
      exact restrictSet_ord_mem_iter hQκ.1 (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff (prelimPoset hκ_inacc) hH').mpr hα'κ)))
        (mem_succOrdM.mpr (Or.inl rfl)) ((embedG_subM (prelimPoset hκ_inacc) hH').mpr (hκ_inf.1.1.1 α' hα'κ)) hw'Pκ
    rcases (mem_embedG_iff (prelimPoset hκ_inacc) hH' _ _).mp hw'res with ⟨w, hwP', hweq⟩
    have hw'pf := ((hQκ.1.2.2.2.2.2 (j' κ) (mem_succOrdM.mpr (Or.inl rfl)) w').mp hw'Pκ).1
    have hupf := ((hQ'.1.2.2.2.2.2 α' (mem_succOrdM.mpr (Or.inl rfl)) u).mp hu).1
    have hqpf := ((hQ'.1.2.2.2.2.2 α' (mem_succOrdM.mpr (Or.inl rfl)) q).mp (opairM_mem_prodM.mp (hA_sub' _ hkqA)).2).1
    have hple_res : ∀ x : M, x ∈ₘ finPartFunsM α' → pleIter w' (j' x) → pleIter w x := fun x hxf hpl => by
      refine (embedG_pleIter hκ_inacc hH').mp ?_
      rw [← hweq]
      have hdomx : domM (j' x) ⊆ₘ j' α' := by
        rw [← embedG_domM hκ_inacc hH']; exact (embedG_subM (prelimPoset hκ_inacc) hH').mpr (domM_sub_of_finPartFunsM hxf)
      refine ⟨fun a ha => by rw [domM_restrictSet hw'pf]; exact mem_interM.mpr ⟨hpl.1 a ha, hdomx a ha⟩,
        fun a ha => by rw [appM_restrictSet hw'pf (hpl.1 a ha) (hdomx a ha)]; exact hpl.2 a ha⟩
    exact ⟨k, q, hkqA, w, hwP',
      hple_res u hupf ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hw'u).2.2,
      hple_res q hqpf ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hw'q).2.2⟩
  · exact forces_le (prelimPoset hκ_inacc) hr'2 hr₂F

/-- Helper: maximal antichain `A ⊆ 3 × P_α` in `P_α` extends to a maximal antichain in `P_β`
for any `α ⊆ β ≤ κ` in a Shelah iteration `Q`! -/
private lemma max_antichain_lift {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {α β γ Q A : N} (hQ : IsShelahIterM γ Q)
    (hα : α ∈ₘ succOrdM γ) (hβ : β ∈ₘ succOrdM γ) (hαβ : α ⊆ₘ β)
    (_hA_sub : A ⊆ₘ prodM (natToM N 3) (iterPseq Q ⬝ₘ α))
    (hA_max : ∀ u : N, u ∈ₘ (iterPseq Q ⬝ₘ α) → ∃ k q : N, opairM k q ∈ₘ A ∧
      ∃ w : N, w ∈ₘ (iterPseq Q ⬝ₘ α) ∧ pleIter w u ∧ pleIter w q) :
    ∀ u : N, u ∈ₘ (iterPseq Q ⬝ₘ β) → ∃ k q : N, opairM k q ∈ₘ A ∧
      ∃ w : N, w ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter w u ∧ pleIter w q := fun u hu => by
  have hres : restrictSet u α ∈ₘ (iterPseq Q ⬝ₘ α) := restrictSet_ord_mem_iter hQ hα hβ hαβ hu
  obtain ⟨k, q, hkqA, w₀, hw₀α, hw₀u, hw₀q⟩ := hA_max (restrictSet u α) hres
  obtain ⟨hwβ, hww₀, hwu⟩ := amalgamate_tail_mem_iter hQ hα hβ hαβ hu hw₀α hw₀u
  exact ⟨k, q, hkqA, w₀ ∪ₘ restrictSet u (β \ₘ α), hwβ, hwu, pleIter_trans hww₀ hw₀q⟩

omit [Countable M] in
private lemma def4_forces_allColorMemF (ℙ : ForcingPoset M) (τ : M) :
    Definable M (fun xs : Fin 4 → M =>
      Forces ℙ (xs 0) allColorMemF ![τ, checkM ℙ (xs 1), checkM ℙ (xs 2), checkM ℙ (xs 3)]) := by
  let F : (Fin 5 → M) → Prop := fun zs => Forces ℙ (zs 0) allColorMemF (fun i : Fin 4 => zs i.succ)
  have hF_def : Definable M F := definable_forces ℙ allColorMemF
  let idx : Fin 5 → Fin 8 := ![0, 4, 5, 6, 7]
  have h8 : Definable M (fun ys : Fin 8 → M =>
      ys 4 = τ ∧ checkM ℙ (ys 1) = ys 5 ∧ checkM ℙ (ys 2) = ys 6 ∧ checkM ℙ (ys 3) = ys 7 ∧
      F (fun i : Fin 5 => ys (idx i))) :=
    ((Def1.eq_const τ).reindex (fun _ : Fin 1 => 4)).and
      (((defFn1_checkM ℙ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 5)).and
        (((defFn1_checkM ℙ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6)).and
          (((defFn1_checkM ℙ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7)).and
            (hF_def.reindex idx))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv fun xs =>
    ⟨fun ⟨e, c1, c2, c3, h1, h2, h3, h4, h5⟩ => by
       have h1' : e = τ := h1; have h2' : checkM ℙ (xs 1) = c1 := h2
       have h3' : checkM ℙ (xs 2) = c2 := h3; have h4' : checkM ℙ (xs 3) = c3 := h4
       have hvec : (fun i : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs e) c1) c2) c3 : Fin 8 → M) (idx i.succ)) =
           ![τ, checkM ℙ (xs 1), checkM ℙ (xs 2), checkM ℙ (xs 3)] := by
         funext i
         refine Fin.cases h1' (Fin.cases h2'.symm (Fin.cases h3'.symm (Fin.cases h4'.symm (fun k => k.elim0)))) i
       have h5' : Forces ℙ (xs 0) allColorMemF (fun i : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs e) c1) c2) c3 : Fin 8 → M) (idx i.succ)) := h5
       rwa [hvec] at h5',
     fun hF => ⟨τ, checkM ℙ (xs 1), checkM ℙ (xs 2), checkM ℙ (xs 3), rfl, rfl, rfl, rfl, by
       have hvec : (fun i : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs τ) (checkM ℙ (xs 1))) (checkM ℙ (xs 2))) (checkM ℙ (xs 3)) : Fin 8 → M) (idx i.succ)) =
           ![τ, checkM ℙ (xs 1), checkM ℙ (xs 2), checkM ℙ (xs 3)] := by
         funext i
         refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
       change Forces ℙ (xs 0) allColorMemF _
       rwa [hvec]⟩⟩

include hκ hωκ hU in
/-- **Main Theorem of `CatchColor` (`prelimExt_catches_colorSpec`)**:
in `M₁ = ForcingExt (prelimPoset hκ_inacc) hH`, every coloring specification `E_M₁` on
`iterPseq Q_κ ⬝ₘ j κ` and every condition `p₀_M₁ ∈ iterPseq Q_κ ⬝ₘ j κ` is caught at a
square-bracket stage `δ < j κ` of `Q_κ`! -/
theorem prelimExt_catches_colorSpec
    {hκ_inacc : IsStronglyInaccessibleM κ}
    {H : Set M} (hH : IsGenericFilter (prelimPoset hκ_inacc) H)
    {Qκ : ForcingExt (prelimPoset hκ_inacc) hH}
    (hQκ : IsCleanShelahIterM (embedG (prelimPoset hκ_inacc) hH κ) Qκ)
    (hQκ_ge : ∀ r : M, r ∈ H → plePrelim (opairM (embedG (prelimPoset hκ_inacc) hH κ) Qκ) (embedG (prelimPoset hκ_inacc) hH r))
    (hPtop_iff : ∀ u : ForcingExt (prelimPoset hκ_inacc) hH,
      u ∈ₘ (iterPseq Qκ ⬝ₘ embedG (prelimPoset hκ_inacc) hH κ) ↔
        ∃ r : M, r ∈ H ∧ u ∈ₘ embedG (prelimPoset hκ_inacc) hH (iterPseq (sndM r) ⬝ₘ fstM r))
    {E_M₁ p₀_M₁ : ForcingExt (prelimPoset hκ_inacc) hH}
    (hE : IsColorSpecM (iterPseq Qκ ⬝ₘ embedG (prelimPoset hκ_inacc) hH κ) (embedG (prelimPoset hκ_inacc) hH κ) E_M₁)
    (hp₀_M₁ : p₀_M₁ ∈ₘ (iterPseq Qκ ⬝ₘ embedG (prelimPoset hκ_inacc) hH κ)) :
    letI : ForcingExt (prelimPoset hκ_inacc) hH ⊨ ZFC := forcingExt_models_ZFC (prelimPoset hκ_inacc) hH
    ∃ δ data : ForcingExt (prelimPoset hκ_inacc) hH,
      δ ∈ₘ embedG (prelimPoset hκ_inacc) hH κ ∧
      (iterEseq Qκ ⬝ₘ δ) = natToM (ForcingExt (prelimPoset hκ_inacc) hH) 1 ∧
      (iterDseq Qκ ⬝ₘ δ) = data ∧
      (∀ ξ : ForcingExt (prelimPoset hκ_inacc) hH, ξ ∈ₘ succCardM (omegaM (ForcingExt (prelimPoset hκ_inacc) hH)) →
        pleIter (sbR data ⬝ₘ ξ) p₀_M₁) ∧
      (∀ γ₁ γ₂ k q : ForcingExt (prelimPoset hκ_inacc) hH,
        opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ sbD data →
        ∀ u : ForcingExt (prelimPoset hκ_inacc) hH, u ∈ₘ (iterPseq Qκ ⬝ₘ embedG (prelimPoset hκ_inacc) hH κ) →
          pleIter u q →
          ∃ w : ForcingExt (prelimPoset hκ_inacc) hH, w ∈ₘ (iterPseq Qκ ⬝ₘ embedG (prelimPoset hκ_inacc) hH κ) ∧
            pleIter w u ∧ opairM (opairM γ₁ γ₂) (opairM k w) ∈ₘ E_M₁) := by
  classical
  let : ForcingExt (prelimPoset hκ_inacc) hH ⊨ ZFC := forcingExt_models_ZFC (prelimPoset hκ_inacc) hH
  set R := prelimPoset hκ_inacc
  set j := embedG R hH
  set Pκ := iterPseq Qκ ⬝ₘ j κ
  -- Step 1: Lift `p₀_M₁` to `p₀ ∈ P_{fstM r_p}` and `E_M₁` to `τE : PName R` forced by `r_E ∈ H`!
  obtain ⟨r_p, hr_pH, hp₀_in⟩ := (hPtop_iff p₀_M₁).mp hp₀_M₁
  rcases (mem_embedG_iff R hH p₀_M₁ _).mp hp₀_in with ⟨p₀, hp₀_rp, hp₀_eq⟩
  obtain ⟨τE, hτE_eq⟩ := Quotient.exists_rep E_M₁
  have hH_cl : ∀ r' : ForcingExt R hH, r' ∈ₘ HSetM1 hκ_inacc hH →
      ∃ α' Q' : ForcingExt R hH, r' = opairM α' Q' ∧ IsCleanShelahIterM α' Q' := fun r' hr' => by
    rcases (mem_HSetM1_iff hκ_inacc hH r').mp hr' with ⟨x, hxH, rfl⟩
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P x hxH) with ⟨α, Q, rfl, hακ, hQ⟩
    exact ⟨j α, j Q, embedG_opairM R hH α Q, embedG_isCleanShelahIterM hκ_inacc hH hακ hQ⟩
  have hPtop_H : ∀ u : ForcingExt R hH, u ∈ₘ Pκ ↔
      ∃ r' : ForcingExt R hH, r' ∈ₘ HSetM1 hκ_inacc hH ∧ u ∈ₘ (iterPseq (sndM r') ⬝ₘ fstM r') := fun u => by
    rw [hPtop_iff u]; constructor
    · rintro ⟨x, hxH, hu⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P x hxH) with ⟨α, Q, rfl, _, hQ⟩
      rw [fstM_opairM, sndM_opairM] at hu
      refine ⟨j (opairM α Q), (mem_HSetM1_iff hκ_inacc hH _).mpr ⟨opairM α Q, hxH, rfl⟩, ?_⟩
      have hPQ : iterPseq (j Q) = j (iterPseq Q) := by
        conv_lhs => rw [hQ.2.2.2.2.2.2]
        dsimp only [packIter, iterPseq, j]; rw [embedG_opairM R hH, fstM_opairM]
      dsimp only [j] at hPQ ⊢
      rw [embedG_opairM R hH, fstM_opairM, sndM_opairM, hPQ, ← embedG_appM_any hκ_inacc hH]
      exact hu
    · rintro ⟨r', hr', hu⟩
      rcases (mem_HSetM1_iff hκ_inacc hH r').mp hr' with ⟨x, hxH, rfl⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P x hxH) with ⟨α, Q, rfl, _, hQ⟩
      have hPQ : iterPseq (j Q) = j (iterPseq Q) := by
        conv_lhs => rw [hQ.2.2.2.2.2.2]
        dsimp only [packIter, iterPseq, j]; rw [embedG_opairM R hH, fstM_opairM]
      dsimp only [j] at hPQ hu
      rw [embedG_opairM R hH, fstM_opairM, sndM_opairM, hPQ, ← embedG_appM_any hκ_inacc hH] at hu
      exact ⟨opairM α Q, hxH, by rw [fstM_opairM, sndM_opairM]; exact hu⟩
  have hPκ_pf : ∀ u : ForcingExt R hH, u ∈ₘ Pκ → IsPartFuncM u := fun u hu =>
    (mem_finPartFunsM.mp ((hQκ.1.2.2.2.2.2 (j κ) (mem_succOrdM.mpr (Or.inl rfl)) u).mp hu).1).2.2
  let tupE : Fin 3 → PName R := ![⟨Gdot R, isPName_Gdot R⟩, ⟨checkM R κ, isPName_checkM R κ⟩, τE]
  have hvecE : (fun i : Fin 3 => mkExt R hH (tupE i)) = ![HSetM1 hκ_inacc hH, j κ, E_M₁] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases hτE_eq (fun k => k.elim0))) i
  have hrealE : colorSpecH_F.Realize Empty.elim ![HSetM1 hκ_inacc hH, j κ, E_M₁] :=
    (realize_colorSpecH_F _ _ _ hH_cl Pκ hPtop_H hPκ_pf).mpr ⟨hE.2.2.1, hE.2.2.2⟩
  obtain ⟨r_E, hr_EH, hr_EF⟩ := (truth_lemma R hH colorSpecH_F tupE).mp (hvecE.symm ▸ hrealE)
  obtain ⟨r₀, hr₀H, hr₀_rp, hr₀_rE⟩ := hH.compat hr_pH hr_EH
  have hr₀F : Forces R r₀ colorSpecH_F (fun i : Fin 3 => (tupE i).1) := forces_le R hr₀_rE hr_EF
  have hp₀_in_r₀ : p₀ ∈ₘ (iterPseq (sndM r₀) ⬝ₘ fstM r₀) := by
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r_p hr_pH) with ⟨α_p, Q_p, rfl, _, hQ_p⟩
    rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r₀ hr₀H) with ⟨α₀, Q₀, hr₀eq, _, hQ₀⟩
    rw [fstM_opairM, sndM_opairM] at hp₀_rp
    rw [hr₀eq] at hr₀_rp ⊢; rw [fstM_opairM, sndM_opairM]
    have happ := plePrelim_app hQ_p hQ₀ ((ple_prelimPoset_iff hκ_inacc).mp hr₀_rp).2.2
    rw [← happ.2.1 α_p (mem_succOrdM.mpr (Or.inl rfl))] at hp₀_rp
    rcases (ord_sub_iff hQ_p.1.1 hQ₀.1.1).mp happ.1 with hl | he
    · exact iter_sub_mono hQ₀.1 (mem_succOrdM.mpr (Or.inr hl)) (mem_succOrdM.mpr (Or.inl rfl)) happ.1 hp₀_rp
    · exact he ▸ hp₀_rp
  -- Step 2: Define `DenseCatch ⊆ R.P` in `M`!
  -- `r ∈ DenseCatch` iff `∃ δ ∈ fstM r, (iterEseq (sndM r) ⬝ₘ δ) = 1 ∧ (∀ ξ ∈ ω₁, pleIter (sbR data ⬝ₘ ξ) p₀) ∧`
  -- `∀ γ₁ γ₂ k q, ((γ₁, γ₂), (k, q)) ∈ sbD data → ∃ A ∈ powersetM (3 × P_δ), A maximal in P_δ ∧ (∀ k' q', (k', q') ∈ A → compat_{P_δ}(q, q') → k' = k) ∧ Forces R r allColorMemF ![τE.1, checkM γ₁, checkM γ₂, checkM A]`!
  let CatchPred : M → Prop := fun r =>
    ∃ δ : M, δ ∈ₘ fstM r ∧ (iterEseq (sndM r) ⬝ₘ δ) = natToM M 1 ∧
      (∀ ξ : M, ξ ∈ₘ succCardM (omegaM M) → pleIter (sbR (iterDseq (sndM r) ⬝ₘ δ) ⬝ₘ ξ) p₀) ∧
      ∀ γ₁ γ₂ k q : M, opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ sbD (iterDseq (sndM r) ⬝ₘ δ) →
        ∃ A : M, A ⊆ₘ prodM (natToM M 3) (iterPseq (sndM r) ⬝ₘ δ) ∧
          (∀ u : M, u ∈ₘ (iterPseq (sndM r) ⬝ₘ δ) →
            ∃ k' q' : M, opairM k' q' ∈ₘ A ∧ ∃ w : M, w ∈ₘ (iterPseq (sndM r) ⬝ₘ δ) ∧ pleIter w u ∧ pleIter w q') ∧
          (∀ k' q' : M, opairM k' q' ∈ₘ A →
            (∃ w : M, w ∈ₘ (iterPseq (sndM r) ⬝ₘ δ) ∧ pleIter w q ∧ pleIter w q') → k' = k) ∧
          Forces R r allColorMemF ![τE.1, checkM R γ₁, checkM R γ₂, checkM R A]
  have hCatch_def : Def1 M CatchPred := by
    have hF_all := def4_forces_allColorMemF R τE.1
    -- Build `Def5` for the inner `∃ A` body over `(0=r, 1=Pδ, 2=γ₁, 3=γ₂, 4=k, 5=q)`!
    have hexA : Definable M (fun xs : Fin 6 → M =>
        ∃ A : M, A ⊆ₘ prodM (natToM M 3) (xs 1) ∧
          (∀ u : M, u ∈ₘ xs 1 → ∃ k' q' : M, opairM k' q' ∈ₘ A ∧ ∃ w : M, w ∈ₘ xs 1 ∧ pleIter w u ∧ pleIter w q') ∧
          (∀ k' q' : M, opairM k' q' ∈ₘ A → (∃ w : M, w ∈ₘ xs 1 ∧ pleIter w (xs 5) ∧ pleIter w q') → k' = xs 4) ∧
          Forces R (xs 0) allColorMemF ![τE.1, checkM R (xs 2), checkM R (xs 3), checkM R A]) := by
      -- 6=A
      have hc1 : Definable M (fun ys : Fin 7 → M => ys 6 ⊆ₘ prodM (natToM M 3) (ys 1)) :=
        (Definable.ex (((DefFn2.fix_left defFn2_prodM (natToM M 3)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 7)).and
          (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)))).iff_of_equiv fun ys =>
          ⟨fun ⟨pr, hpr, hs⟩ => by have hpr' : prodM (natToM M 3) (ys 1) = pr := hpr; rw [hpr']; exact hs,
           fun hs => ⟨_, rfl, hs⟩⟩
      have hmop : Definable M (fun zs : Fin 3 → M => opairM (zs 0) (zs 1) ∈ₘ zs 2) :=
        (Definable.ex ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
          (Definable.mem 3 2))).iff_of_equiv fun zs =>
          ⟨fun ⟨p, hp, hm⟩ => by have hp' : opairM (zs 0) (zs 1) = p := hp; rw [hp']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have hc2 : Definable M (fun ys : Fin 7 → M => ∀ u : M, u ∈ₘ ys 1 →
          ∃ k' q' : M, opairM k' q' ∈ₘ ys 6 ∧ ∃ w : M, w ∈ₘ ys 1 ∧ pleIter w u ∧ pleIter w q') :=
        Definable.all ((Definable.mem 7 1).imp
          (Definable.ex (Definable.ex
            ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 6)).and
              (Definable.ex ((Definable.mem 10 1).and
                ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 7)).and
                  (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 9)))))))))
      have hc3 : Definable M (fun ys : Fin 7 → M => ∀ k' q' : M, opairM k' q' ∈ₘ ys 6 →
          (∃ w : M, w ∈ₘ ys 1 ∧ pleIter w (ys 5) ∧ pleIter w q') → k' = ys 4) :=
        Definable.all (Definable.all
          ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 6)).imp
            ((Definable.ex ((Definable.mem 9 1).and
              ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 5)).and
                (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 8))))).imp
              (Definable.eq 7 4))))
      have hc4 : Definable M (fun ys : Fin 7 → M =>
          Forces R (ys 0) allColorMemF ![τE.1, checkM R (ys 2), checkM R (ys 3), checkM R (ys 6)]) :=
        hF_all.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 6)
      exact Definable.ex (hc1.and (hc2.and (hc3.and hc4)))
    -- Combine for `(0=r, 1=δ, 2=data, 3=Pδ)`:
    have hbody : Definable M (fun xs : Fin 4 → M =>
        xs 1 ∈ₘ fstM (xs 0) ∧ (iterEseq (sndM (xs 0)) ⬝ₘ xs 1) = natToM M 1 ∧
        (iterDseq (sndM (xs 0)) ⬝ₘ xs 1) = xs 2 ∧ (iterPseq (sndM (xs 0)) ⬝ₘ xs 1) = xs 3 ∧
        (∀ ξ : M, ξ ∈ₘ succCardM (omegaM M) → pleIter (sbR (xs 2) ⬝ₘ ξ) p₀) ∧
        ∀ γ₁ γ₂ k q : M, opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ sbD (xs 2) →
          ∃ A : M, A ⊆ₘ prodM (natToM M 3) (xs 3) ∧
            (∀ u : M, u ∈ₘ xs 3 → ∃ k' q' : M, opairM k' q' ∈ₘ A ∧ ∃ w : M, w ∈ₘ xs 3 ∧ pleIter w u ∧ pleIter w q') ∧
            (∀ k' q' : M, opairM k' q' ∈ₘ A → (∃ w : M, w ∈ₘ xs 3 ∧ pleIter w q ∧ pleIter w q') → k' = k) ∧
            Forces R (xs 0) allColorMemF ![τE.1, checkM R γ₁, checkM R γ₂, checkM R A]) := by
      have b1 : Definable M (fun xs : Fin 4 → M => xs 1 ∈ₘ fstM (xs 0)) :=
        (Definable.ex ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and (Definable.mem 1 4))).iff_of_equiv fun xs =>
          ⟨fun ⟨f, hf, hm⟩ => by have hf' : fstM (xs 0) = f := hf; rw [hf']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have b2 : Definable M (fun xs : Fin 4 → M => (iterEseq (sndM (xs 0)) ⬝ₘ xs 1) = natToM M 1) :=
        (Definable.ex ((defFn1_iterEseq_snd.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
          ((Def2.of_def3_third (natToM M 1) defFn2_appM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 1)))).iff_of_equiv fun xs =>
          ⟨fun ⟨e, he, hm⟩ => by have he' : iterEseq (sndM (xs 0)) = e := he; rw [he']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have b3 : Definable M (fun xs : Fin 4 → M => (iterDseq (sndM (xs 0)) ⬝ₘ xs 1) = xs 2) :=
        (Definable.ex ((defFn1_iterDseq_snd.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2)))).iff_of_equiv fun xs =>
          ⟨fun ⟨d, hd, hm⟩ => by have hd' : iterDseq (sndM (xs 0)) = d := hd; rw [hd']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have b4 : Definable M (fun xs : Fin 4 → M => (iterPseq (sndM (xs 0)) ⬝ₘ xs 1) = xs 3) :=
        (Definable.ex ((defFn1_iterPseq_snd.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)))).iff_of_equiv fun xs =>
          ⟨fun ⟨ps, hps, hm⟩ => by have hps' : iterPseq (sndM (xs 0)) = ps := hps; rw [hps']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have b5 : Definable M (fun xs : Fin 4 → M => ∀ ξ : M, ξ ∈ₘ succCardM (omegaM M) → pleIter (sbR (xs 2) ⬝ₘ ξ) p₀) := by
        have hpl : Definable M (fun ys : Fin 5 → M => pleIter (sbR (ys 2) ⬝ₘ ys 4) p₀) :=
          (Definable.ex (Definable.ex
            ((defFn1_sbR.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6)).and
                ((Def1.of_def2_right p₀ def2_pleIter).reindex (fun _ : Fin 1 => 6)))))).iff_of_equiv fun ys =>
            ⟨fun ⟨sr, v, h1, h2, h3⟩ => by have h1' : sbR (ys 2) = sr := h1; have h2' : (sr ⬝ₘ ys 4) = v := h2; rw [h1', h2']; exact h3,
             fun h => ⟨_, _, rfl, rfl, h⟩⟩
        exact Definable.all (((Def1.mem_const (succCardM (omegaM M))).reindex (fun _ : Fin 1 => 4)).imp hpl)
      have b6 : Definable M (fun xs : Fin 4 → M =>
          ∀ γ₁ γ₂ k q : M, opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ sbD (xs 2) →
            ∃ A : M, A ⊆ₘ prodM (natToM M 3) (xs 3) ∧
              (∀ u : M, u ∈ₘ xs 3 → ∃ k' q' : M, opairM k' q' ∈ₘ A ∧ ∃ w : M, w ∈ₘ xs 3 ∧ pleIter w u ∧ pleIter w q') ∧
              (∀ k' q' : M, opairM k' q' ∈ₘ A → (∃ w : M, w ∈ₘ xs 3 ∧ pleIter w q ∧ pleIter w q') → k' = k) ∧
              Forces R (xs 0) allColorMemF ![τE.1, checkM R γ₁, checkM R γ₂, checkM R A]) := by
        -- 4=γ₁, 5=γ₂, 6=k, 7=q
        have hmemD : Definable M (fun ys : Fin 8 → M => opairM (opairM (ys 4) (ys 5)) (opairM (ys 6) (ys 7)) ∈ₘ sbD (ys 2)) :=
          (Definable.ex (Definable.ex (Definable.ex (Definable.ex
            ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 8)).and
              ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 9)).and
                ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 10)).and
                  ((defFn1_sbD.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 11)).and
                    (Definable.mem 10 11))))))))).iff_of_equiv fun ys =>
            ⟨fun ⟨p1, p2, p3, Dd, h1, h2, h3, h4, h5⟩ => by
               have h1' : opairM (ys 4) (ys 5) = p1 := h1; have h2' : opairM (ys 6) (ys 7) = p2 := h2
               have h3' : opairM p1 p2 = p3 := h3; have h4' : sbD (ys 2) = Dd := h4
               rw [h1', h2', h3', h4']; exact h5,
             fun h => ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩⟩
        exact Definable.all (Definable.all (Definable.all (Definable.all (hmemD.imp
          (hexA.reindex (fun i : Fin 6 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 7))))))
      exact b1.and (b2.and (b3.and (b4.and (b5.and b6))))
    exact (Definable.ex (Definable.ex (Definable.ex hbody))).iff_of_equiv fun xs =>
      ⟨fun ⟨δ, data, Pδ, h1, h2, h3, h4, h5, h6⟩ => by
         have h3' : (iterDseq (sndM (xs 0)) ⬝ₘ δ) = data := h3; have h4' : (iterPseq (sndM (xs 0)) ⬝ₘ δ) = Pδ := h4
         exact ⟨δ, h1, h2, h3'.symm ▸ h5, h3'.symm ▸ h4'.symm ▸ h6⟩,
       fun ⟨δ, h1, h2, h5, h6⟩ => ⟨δ, iterDseq (sndM (xs 0)) ⬝ₘ δ, iterPseq (sndM (xs 0)) ⬝ₘ δ, h1, h2, rfl, rfl, h5, h6⟩⟩
  set DenseCatch := sepM R.P hCatch_def
  -- Step 3: Prove `DenseCatch` is dense below `r₀` in `R` via the length-`κ` descending recursion + `claim26_sb_stage`!
  have hDense_below : IsDenseBelowM R DenseCatch r₀ := by
    refine ⟨sepM_sub hCatch_def, fun r_base hr_baseP hbase_r0 => ?_⟩
    -- Pick a bijection `e : κ ≃ₘ prodM κ κ` via `hessenberg_mul κ hκ`!
    obtain ⟨e, he_bij⟩ := cardEqM_symm (hessenberg_mul κ hκ)
    -- `GoodStep r β rA`: `rA = opairM r' A` where `r' ≤ r`, `fstM r ∈ fstM r'`, and `A` decides `e ⬝ₘ β`!
    let GoodStep : M → M → M → Prop := fun r β rA =>
      let r' := fstM rA; let A := sndM rA
      let γ₁ := fstM (e ⬝ₘ β); let γ₂ := sndM (e ⬝ₘ β)
      let P' := iterPseq (sndM r') ⬝ₘ fstM r'
      r' ∈ₘ R.P ∧ ple R r' r ∧ fstM r ∈ₘ fstM r' ∧
      A ⊆ₘ prodM (natToM M 3) P' ∧
      (∀ k₁ k₂ q : M, opairM k₁ q ∈ₘ A → opairM k₂ q ∈ₘ A → k₁ = k₂) ∧
      (∀ k₁ q₁ k₂ q₂ : M, opairM k₁ q₁ ∈ₘ A → opairM k₂ q₂ ∈ₘ A → q₁ ≠ q₂ →
        ¬ ∃ w : M, w ∈ₘ P' ∧ pleIter w q₁ ∧ pleIter w q₂) ∧
      (∀ u : M, u ∈ₘ P' → ∃ k q : M, opairM k q ∈ₘ A ∧ ∃ w : M, w ∈ₘ P' ∧ pleIter w u ∧ pleIter w q) ∧
      Forces R r' allColorMemF ![τE.1, checkM R γ₁, checkM R γ₂, checkM R A]
    have hGoodStep_ex : ∀ r β : M, ple R r r₀ → β ∈ₘ κ → ∃ rA : M, rA ∈ₘ prodM R.P (vonNeumannM κ) ∧ GoodStep r β rA := fun r β hrr0 hβκ => by
      have hpr := appM_mem he_bij.1.1 hβκ
      rcases mem_prodM.mp hpr with ⟨γ₁, hγ₁, γ₂, hγ₂, heq⟩
      have hγ₁eq : fstM (e ⬝ₘ β) = γ₁ := by rw [heq, fstM_opairM]
      have hγ₂eq : sndM (e ⬝ₘ β) = γ₂ := by rw [heq, sndM_opairM]
      -- First extend `r` by one Cohen step so `fstM r ∈ fstM r₁`!
      rcases (mem_prelimPoset_P hκ_inacc).mp (ple_mem_left R hrr0) with ⟨αr, Qr, rfl, hαrκ, hQr⟩
      obtain ⟨hQr', hle_c, _⟩ := iter_extend_cohen hQr
      have hsαrκ : succOrdM αr ∈ₘ κ := succOrdM_mem_of_infCardinal hκ hαrκ
      set r₁ := opairM (succOrdM αr) (iterExtendCohen αr Qr)
      have hr₁P : r₁ ∈ₘ R.P := (mem_prelimPoset_P hκ_inacc).mpr ⟨succOrdM αr, iterExtendCohen αr Qr, rfl, hsαrκ, hQr'⟩
      have hr₁r : ple R r₁ (opairM αr Qr) := (ple_prelimPoset_iff hκ_inacc).mpr ⟨hr₁P, ple_mem_left R hrr0, hle_c⟩
      obtain ⟨r', A, hr'r1, hA1, hA2, hA3, hA4, hA5⟩ :=
        exists_decide_pair_prelim (rfl : tupE 0 = _) (rfl : tupE 1 = _) (rfl : tupE 2 = _)
          hr₀F (R.trans _ _ _ hr₁r hrr0) hγ₁ hγ₂
      have hr'P : r' ∈ₘ R.P := ple_mem_left R hr'r1
      rcases (mem_prelimPoset_P hκ_inacc).mp hr'P with ⟨α', Q', rfl, hα'κ, hQ'⟩
      have hlt : fstM (opairM αr Qr) ∈ₘ fstM (opairM α' Q') := by
        rw [fstM_opairM, fstM_opairM]
        have h1 := ((ple_prelimPoset_iff hκ_inacc).mp hr'r1).2.2.1 αr (by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl))
        rwa [fstM_opairM] at h1
      -- Show `A ∈ vonNeumannM κ` since `A ⊆ 3 × P_{α'} ∈ V_κ`!
      have hA_V : A ∈ₘ vonNeumannM κ := by
        have hV := cleanShelahIter_mem_vonNeumannM hκ_inacc hα'κ hQ'
        have hQ'V := snd_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1 hV
        have hPseqV := fst_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1 (by rwa [hQ'.2.2.2.2.2.2] at hQ'V)
        have hP'V := snd_mem_vonNeumannM_of_opair (vonNeumannM_inacc_basics hκ_inacc).1
          ((mem_vonNeumannM_iff_rankM_lt (vonNeumannM_inacc_basics hκ_inacc).1).mpr
            (hκ.1.1.1 _ ((mem_vonNeumannM_iff_rankM_lt (vonNeumannM_inacc_basics hκ_inacc).1).mp hPseqV) _
              (rankM_lt_of_mem (hQ'.1.2.1 α' (mem_succOrdM.mpr (Or.inl rfl))))))
        have h3V := ord_mem_vonNeumannM (vonNeumannM_inacc_basics hκ_inacc).1 (hκ.2 _ (natToM_mem_omegaM 3))
        exact subM_mem_vonNeumannM (vonNeumannM_inacc_basics hκ_inacc).1
          (prodM_mem_vonNeumannM (vonNeumannM_inacc_basics hκ_inacc).1 h3V hP'V) (by simpa [fstM_opairM, sndM_opairM] using hA1)
      refine ⟨opairM (opairM α' Q') A, opairM_mem_prodM.mpr ⟨hr'P, hA_V⟩, ?_⟩
      dsimp only [GoodStep]; rw [fstM_opairM, sndM_opairM, hγ₁eq, hγ₂eq]
      exact ⟨hr'P, R.trans _ _ _ hr'r1 hr₁r, hlt, hA1, hA2, hA3, hA4, hA5⟩
    -- Build definable choice for `GoodStep` and run `transfinite_rec` of length `κ`!
    have hGoodStep_def : Def3 M GoodStep := by
      have hF_all := def4_forces_allColorMemF R τE.1
      -- 0=r, 1=β, 2=rA, 3=r', 4=A, 5=P', 6=γ₁, 7=γ₂
      have hmop : Definable M (fun zs : Fin 3 → M => opairM (zs 0) (zs 1) ∈ₘ zs 2) :=
        (Definable.ex ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
          (Definable.mem 3 2))).iff_of_equiv fun zs =>
          ⟨fun ⟨p, hp, hm⟩ => by have hp' : opairM (zs 0) (zs 1) = p := hp; rw [hp']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have h8 : Definable M (fun ys : Fin 8 → M =>
          fstM (ys 2) = ys 3 ∧ sndM (ys 2) = ys 4 ∧ (iterPseq (sndM (ys 3)) ⬝ₘ fstM (ys 3)) = ys 5 ∧
          fstM (e ⬝ₘ ys 1) = ys 6 ∧ sndM (e ⬝ₘ ys 1) = ys 7 ∧
          ys 3 ∈ₘ R.P ∧ ple R (ys 3) (ys 0) ∧ fstM (ys 0) ∈ₘ fstM (ys 3) ∧
          ys 4 ⊆ₘ prodM (natToM M 3) (ys 5) ∧
          (∀ k₁ k₂ q : M, opairM k₁ q ∈ₘ ys 4 → opairM k₂ q ∈ₘ ys 4 → k₁ = k₂) ∧
          (∀ k₁ q₁ k₂ q₂ : M, opairM k₁ q₁ ∈ₘ ys 4 → opairM k₂ q₂ ∈ₘ ys 4 → q₁ ≠ q₂ →
            ¬ ∃ w : M, w ∈ₘ ys 5 ∧ pleIter w q₁ ∧ pleIter w q₂) ∧
          (∀ u : M, u ∈ₘ ys 5 → ∃ k q : M, opairM k q ∈ₘ ys 4 ∧ ∃ w : M, w ∈ₘ ys 5 ∧ pleIter w u ∧ pleIter w q) ∧
          Forces R (ys 3) allColorMemF ![τE.1, checkM R (ys 6), checkM R (ys 7), checkM R (ys 4)]) := by
        have p1 : Definable M (fun ys : Fin 8 → M => fstM (ys 2) = ys 3) :=
          defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)
        have p2 : Definable M (fun ys : Fin 8 → M => sndM (ys 2) = ys 4) :=
          defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)
        have p3 : Definable M (fun ys : Fin 8 → M => (iterPseq (sndM (ys 3)) ⬝ₘ fstM (ys 3)) = ys 5) :=
          defFn1_iterPtop.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)
        have p4 : Definable M (fun ys : Fin 8 → M => fstM (e ⬝ₘ ys 1) = ys 6) :=
          (DefFn1.comp (DefFn2.fix_left defFn2_appM e) defFn1_fstM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 6)
        have p5 : Definable M (fun ys : Fin 8 → M => sndM (e ⬝ₘ ys 1) = ys 7) :=
          (DefFn1.comp (DefFn2.fix_left defFn2_appM e) defFn1_sndM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 7)
        have c1 : Definable M (fun ys : Fin 8 → M => ys 3 ∈ₘ R.P) := (Def1.mem_const R.P).reindex (fun _ : Fin 1 => 3)
        have c2 : Definable M (fun ys : Fin 8 → M => ple R (ys 3) (ys 0)) :=
          (def2_ple R).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0)
        have c3 : Definable M (fun ys : Fin 8 → M => fstM (ys 0) ∈ₘ fstM (ys 3)) :=
          (Definable.ex (Definable.ex
            ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 8)).and
              ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 9)).and
                (Definable.mem 8 9))))).iff_of_equiv fun ys =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : fstM (ys 0) = a := h1; have h2' : fstM (ys 3) = b := h2; rw [h1', h2']; exact h3,
             fun h => ⟨_, _, rfl, rfl, h⟩⟩
        have c4 : Definable M (fun ys : Fin 8 → M => ys 4 ⊆ₘ prodM (natToM M 3) (ys 5)) :=
          (Definable.ex (((DefFn2.fix_left defFn2_prodM (natToM M 3)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 8)).and
            (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 8)))).iff_of_equiv fun ys =>
            ⟨fun ⟨pr, h1, h2⟩ => by have h1' : prodM (natToM M 3) (ys 5) = pr := h1; rw [h1']; exact h2, fun h => ⟨_, rfl, h⟩⟩
        have c5 : Definable M (fun ys : Fin 8 → M => ∀ k₁ k₂ q : M, opairM k₁ q ∈ₘ ys 4 → opairM k₂ q ∈ₘ ys 4 → k₁ = k₂) :=
          Definable.all (Definable.all (Definable.all
            ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 4)).imp
              ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 4)).imp (Definable.eq 8 9)))))
        have c6 : Definable M (fun ys : Fin 8 → M => ∀ k₁ q₁ k₂ q₂ : M, opairM k₁ q₁ ∈ₘ ys 4 → opairM k₂ q₂ ∈ₘ ys 4 → q₁ ≠ q₂ →
            ¬ ∃ w : M, w ∈ₘ ys 5 ∧ pleIter w q₁ ∧ pleIter w q₂) :=
          Definable.all (Definable.all (Definable.all (Definable.all
            ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 4)).imp
              ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 4)).imp
                ((Definable.eq 9 11).not.imp
                  ((Definable.ex ((Definable.mem 12 5).and
                    ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 9)).and
                      (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 11))))).not)))))))
        have c7 : Definable M (fun ys : Fin 8 → M => ∀ u : M, u ∈ₘ ys 5 →
            ∃ k q : M, opairM k q ∈ₘ ys 4 ∧ ∃ w : M, w ∈ₘ ys 5 ∧ pleIter w u ∧ pleIter w q) :=
          Definable.all ((Definable.mem 8 5).imp
            (Definable.ex (Definable.ex
              ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 4)).and
                (Definable.ex ((Definable.mem 11 5).and
                  ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 8)).and
                    (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 10)))))))))
        have c8 : Definable M (fun ys : Fin 8 → M =>
            Forces R (ys 3) allColorMemF ![τE.1, checkM R (ys 6), checkM R (ys 7), checkM R (ys 4)]) :=
          hF_all.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 4)
        exact p1.and (p2.and (p3.and (p4.and (p5.and (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and c8)))))))))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8))))).iff_of_equiv fun xs =>
        ⟨fun ⟨r', A, P', γ₁, γ₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ => by
           have h1' : fstM (xs 2) = r' := h1; have h2' : sndM (xs 2) = A := h2
           have h3' : (iterPseq (sndM r') ⬝ₘ fstM r') = P' := h3
           have h4' : fstM (e ⬝ₘ xs 1) = γ₁ := h4; have h5' : sndM (e ⬝ₘ xs 1) = γ₂ := h5
           dsimp only [GoodStep]; rw [h1', h2', h3', h4', h5']
           exact ⟨h6, h7, h8, h9, h10, h11, h12, h13⟩,
         fun ⟨h6, h7, h8, h9, h10, h11, h12, h13⟩ =>
           ⟨fstM (xs 2), sndM (xs 2), iterPseq (sndM (fstM (xs 2))) ⬝ₘ fstM (fstM (xs 2)),
            fstM (e ⬝ₘ xs 1), sndM (e ⬝ₘ xs 1), rfl, rfl, rfl, rfl, rfl, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩
    -- Obtain a choice function `ch` on nonempty subsets of `prodM R.P (vonNeumannM κ)`!
    let Space := prodM R.P (vonNeumannM κ)
    obtain ⟨ch, _, hch_mem⟩ := choiceM (F := powersetM Space \ₘ singM (emptyM M)) fun X hX => by
      have hne : X ≠ emptyM M := fun h => (mem_sdiffM.mp hX).2 (mem_singM.mpr h)
      by_contra h; exact hne (extM fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩)
    -- Step function for length-`κ` recursion `seq : κ → Space` (`fstM (seq ⬝ₘ β) = r_β`, `sndM (seq ⬝ₘ β) = A_{β-1}` at successors):
    -- - `domM f = 0`: `(r_base, ∅)`
    -- - `domM f = succOrdM β`: pick `ch (sepM Space (GoodStep (fstM (f ⬝ₘ β)) β))`
    -- - `domM f` limit: `(opairM (⋃_{i ∈ domM f} fstM (fstM (f ⬝ₘ i))) (iterUnionLimit (imageM (ranM f) fstM)), ∅)`!
    let candOf : M → M → M := fun r β => sepM Space (def1_of_def3_01 r β hGoodStep_def)
    have hcandOf_def : DefFn2 M candOf := by
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ Space ∧ GoodStep (xs 0) (xs 1) (xs 3)) :=
        (Definable.mem 3 2).iff (((Def1.mem_const Space).reindex (fun _ : Fin 1 => 3)).and
          (hGoodStep_def.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)))
      exact (Definable.all h4).iff_of_equiv fun xs =>
        ⟨fun h => extM fun z => (mem_sepM _).trans (h z).symm,
         fun h z => by
           have hz : z ∈ₘ xs 2 ↔ z ∈ₘ Space ∧ GoodStep (xs 0) (xs 1) z := by rw [← h]; exact mem_sepM _
           exact hz⟩
    let limCond : M → M := fun f =>
      let C := imageM (ranM f) defFn1_fstM
      opairM (opairM (sUnionM (imageM C defFn1_fstM)) (iterUnionLimit C)) (emptyM M)
    have hlimCond_def : DefFn1 M limCond := by
      have hC : DefFn1 M (fun f => imageM (ranM f) defFn1_fstM) := by
        have h3 : Def3 M (fun f y z => z ∈ₘ y ↔ ∃ p : M, p ∈ₘ ranM f ∧ fstM p = z) :=
          (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02
            ((Definable.ex ((Definable.ex ((defFn1_ranM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (Definable.mem 2 3))).and (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1)))).iff_of_equiv fun xs =>
              ⟨fun ⟨p, ⟨R', hR', hp⟩, hfp⟩ => ⟨p, hR' ▸ hp, hfp⟩, fun ⟨p, hp, hfp⟩ => ⟨p, ⟨_, rfl, hp⟩, hfp⟩⟩))
        exact (Def2.all_of_def3 h3).iff_of_equiv fun f y =>
          ⟨fun h => extM fun z => (mem_imageM defFn1_fstM).trans (h z).symm,
           fun h z => by rw [← h]; exact mem_imageM defFn1_fstM⟩
      have hImgOf : ∀ {g : M → M} (hg : DefFn1 M g), DefFn1 M (fun X => imageM X hg) := fun {g} hg => by
        have h3 : Def3 M (fun X y z => z ∈ₘ y ↔ ∃ p : M, p ∈ₘ X ∧ g p = z) :=
          (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02
            (Definable.ex ((Definable.mem 2 0).and (hg.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1)))))
        exact (Def2.all_of_def3 h3).iff_of_equiv fun X y =>
          ⟨fun h => extM fun z => (mem_imageM hg).trans (h z).symm, fun h z => by rw [← h]; exact mem_imageM hg⟩
      have hIUL : DefFn1 M iterUnionLimit := by
        have hα : DefFn1 M (fun C => sUnionM (imageM C defFn1_fstM)) := DefFn1.comp (hImgOf defFn1_fstM) defFn1_sUnionM
        have hPlt : DefFn1 M (fun C => sUnionM (imageM C defFn1_iterPseq_snd)) := DefFn1.comp (hImgOf defFn1_iterPseq_snd) defFn1_sUnionM
        have hPtop : DefFn1 M (fun C => sUnionM (imageM C defFn1_iterPtop)) := DefFn1.comp (hImgOf defFn1_iterPtop) defFn1_sUnionM
        have hEs : DefFn1 M (fun C => sUnionM (imageM C defFn1_iterEseq_snd)) := DefFn1.comp (hImgOf defFn1_iterEseq_snd) defFn1_sUnionM
        have hDs : DefFn1 M (fun C => sUnionM (imageM C defFn1_iterDseq_snd)) := DefFn1.comp (hImgOf defFn1_iterDseq_snd) defFn1_sUnionM
        have hPseq : DefFn1 M (fun C => insertM (opairM (sUnionM (imageM C defFn1_fstM)) (sUnionM (imageM C defFn1_iterPtop)))
            (sUnionM (imageM C defFn1_iterPseq_snd))) :=
          defFn1_comp_pair (defFn1_comp_pair hα hPtop defFn2_opairM) hPlt defFn2_insertM
        exact defFn1_comp_pair hPseq (defFn1_comp_pair hEs hDs defFn2_opairM) defFn2_opairM
      have hαC : DefFn1 M (fun f => sUnionM (imageM (imageM (ranM f) defFn1_fstM) defFn1_fstM)) :=
        DefFn1.comp (DefFn1.comp hC (hImgOf defFn1_fstM)) defFn1_sUnionM
      exact defFn1_comp_pair (defFn1_comp_pair hαC (DefFn1.comp hC hIUL) defFn2_opairM) (DefFn1.const (emptyM M)) defFn2_opairM
    let recStep : M → M := fun f =>
      if domM f = emptyM M then opairM r_base (emptyM M)
      else if h : ∃ β : M, domM f = succOrdM β then
        let β := Classical.choose h
        let S := candOf (fstM (f ⬝ₘ β)) β
        if S = emptyM M then opairM r_base (emptyM M) else ch ⬝ₘ S
      else limCond f
    have hrecStep_def : DefFn1 M recStep := by
      have c0 : Def1 M (fun f => domM f = emptyM M) := Def1.comp_fn defFn1_domM (Def1.eq_const (emptyM M))
      have cSucc : Def1 M (fun f => ∃ β : M, domM f = succOrdM β) :=
        Def1.ex_of_def2 ((Definable.ex ((defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (defFn1_succOrdM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))).iff_of_equiv fun xs =>
          ⟨fun ⟨d, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨domM (xs 0), rfl, h.symm⟩⟩)
      have hsuccVal : Def2 M (fun f y => ∃ β : M, domM f = succOrdM β ∧
          ((candOf (fstM (f ⬝ₘ β)) β = emptyM M ∧ y = opairM r_base (emptyM M)) ∨
           (candOf (fstM (f ⬝ₘ β)) β ≠ emptyM M ∧ y = (ch ⬝ₘ candOf (fstM (f ⬝ₘ β)) β)))) := by
        -- 0=f, 1=y, 2=β, 3=domM f, 4=f⬝β, 5=fstM 4, 6=candOf 5 β, 7=ch⬝6
        have h8 : Definable M (fun ys : Fin 8 → M =>
            domM (ys 0) = ys 3 ∧ succOrdM (ys 2) = ys 3 ∧ (ys 0 ⬝ₘ ys 2) = ys 4 ∧
            fstM (ys 4) = ys 5 ∧ candOf (ys 5) (ys 2) = ys 6 ∧ (ch ⬝ₘ ys 6) = ys 7 ∧
            ((ys 6 = emptyM M ∧ ys 1 = opairM r_base (emptyM M)) ∨ (ys 6 ≠ emptyM M ∧ ys 1 = ys 7))) :=
          (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            ((defFn1_succOrdM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
                ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
                  ((hcandOf_def.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 6)).and
                    (((DefFn2.fix_left defFn2_appM ch).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
                      ((((Def1.eq_const (emptyM M)).reindex (fun _ : Fin 1 => 6)).and ((Def1.eq_const (opairM r_base (emptyM M))).reindex (fun _ : Fin 1 => 1))).or
                        (((Def1.eq_const (emptyM M)).not.reindex (fun _ : Fin 1 => 6)).and (Definable.eq 1 7))))))))
        exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))))).iff_of_equiv fun xs =>
          ⟨fun ⟨β, d, fb, r, S, chS, h1, h2, h3, h4, h5, h6, h7⟩ => by
             have h1' : domM (xs 0) = d := h1; have h2' : succOrdM β = d := h2; have h3' : (xs 0 ⬝ₘ β) = fb := h3
             have h4' : fstM fb = r := h4; have h5' : candOf r β = S := h5; have h6' : (ch ⬝ₘ S) = chS := h6
             exact ⟨β, h1'.trans h2'.symm, by rw [h3', h4', h5', h6']; exact h7⟩,
           fun ⟨β, hdom, h7⟩ => ⟨β, domM (xs 0), xs 0 ⬝ₘ β, fstM (xs 0 ⬝ₘ β), candOf (fstM (xs 0 ⬝ₘ β)) β,
             ch ⬝ₘ candOf (fstM (xs 0 ⬝ₘ β)) β, rfl, hdom.symm, rfl, rfl, rfl, rfl, h7⟩⟩
      exact (((Def2.of_def1_left c0).and (DefFn1.const (opairM r_base (emptyM M)))).or
        (((Def2.of_def1_left c0.not).and hsuccVal).or
          ((Def2.of_def1_left (c0.not.and cSucc.not)).and hlimCond_def))).iff_of_equiv fun f y => by
        dsimp only [recStep]
        by_cases h0 : domM f = emptyM M
        · rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
          exact ⟨fun h => h.elim (fun a => a.2) (fun b => b.elim (fun c => (c.1 h0).elim) (fun c => (c.1.1 h0).elim)),
                 fun h => Or.inl ⟨h0, h⟩⟩
        · by_cases hs : ∃ β : M, domM f = succOrdM β
          · have hβ_uniq : ∀ β₁ β₂ : M, domM f = succOrdM β₁ → domM f = succOrdM β₂ → β₁ = β₂ := fun β₁ β₂ e1 e2 => by
              have h := e1.symm.trans e2
              have h1 : β₁ ∈ₘ succOrdM β₂ := h ▸ mem_succOrdM.mpr (Or.inl rfl)
              have h2 : β₂ ∈ₘ succOrdM β₁ := h.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
              rcases mem_succOrdM.mp h1 with rfl | hl1
              · rfl
              · rcases mem_succOrdM.mp h2 with rfl | hl2
                · rfl
                · exact (mem_asymmM hl1 hl2).elim
            rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, dite_eq_left_of_eq_true (eq_true hs)]
            constructor
            · rintro (⟨hb, _⟩ | ⟨_, β, hβeq, hcase⟩ | ⟨⟨_, hns⟩, _⟩)
              · exact (h0 hb).elim
              · have hch : β = Classical.choose hs := hβ_uniq β _ hβeq (Classical.choose_spec hs)
                rw [hch] at hcase
                rcases hcase with ⟨hS0, hy⟩ | ⟨hSne, hy⟩
                · rw [ite_eq_left_iff.mpr fun h => (h hS0).elim]; exact hy.symm
                · rw [ite_eq_right_iff.mpr fun h => (hSne h).elim]; exact hy.symm
              · exact (hns hs).elim
            · intro hy
              refine Or.inr (Or.inl ⟨h0, Classical.choose hs, Classical.choose_spec hs, ?_⟩)
              by_cases hS0 : candOf (fstM (f ⬝ₘ Classical.choose hs)) (Classical.choose hs) = emptyM M
              · rw [ite_eq_left_iff.mpr fun h => (h hS0).elim] at hy; exact Or.inl ⟨hS0, hy.symm⟩
              · rw [ite_eq_right_iff.mpr fun h => (hS0 h).elim] at hy; exact Or.inr ⟨hS0, hy.symm⟩
          · rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, dite_eq_right_of_eq_false (eq_false hs)]
            constructor
            · rintro (⟨hb, _⟩ | ⟨_, β, hβ, _⟩ | ⟨_, heq⟩)
              · exact (h0 hb).elim
              · exact (hs ⟨β, hβ⟩).elim
              · exact heq
            · intro heq; exact Or.inr (Or.inr ⟨⟨h0, hs⟩, heq⟩)
    obtain ⟨seq, _, hseq_fn, hseq_rec⟩ := transfinite_rec hrecStep_def κ hκ.1.1
    have hdom_res : ∀ β : M, β ∈ₘ κ → domM (restrictM seq β) = β := fun β hβ => by
      have hrf := isFuncM_restrict hseq_fn (hκ.1.1.1 β hβ)
      exact extM fun x => by
        rw [mem_domM]
        exact ⟨fun ⟨y, hxy⟩ => (opairM_mem_prodM.mp (hrf.1 _ hxy)).1,
          fun hx => ⟨restrictM seq β ⬝ₘ x, opairM_appM_mem hrf hx⟩⟩
    -- Prove by `ord_ind` on `β < κ`:
    -- (1) `fstM (seq ⬝ₘ β) ∈ R.P ∧ ple R (fstM (seq ⬝ₘ β)) r_base`
    -- (2) `∀ γ < β, ple R (fstM (seq ⬝ₘ β)) (fstM (seq ⬝ₘ γ)) ∧ fstM (fstM (seq ⬝ₘ γ)) ∈ fstM (fstM (seq ⬝ₘ β))`
    -- (3) if `β = succOrdM γ` then `GoodStep (fstM (seq ⬝ₘ γ)) γ (seq ⬝ₘ β)`
    -- (4) if `IsLimitOrdM β` then `fstM (fstM (seq ⬝ₘ β)) = ⋃_{γ < β} fstM (fstM (seq ⬝ₘ γ))`!
    let InvSeq : M → Prop := fun β => β ∈ₘ κ →
      fstM (seq ⬝ₘ β) ∈ₘ R.P ∧ ple R (fstM (seq ⬝ₘ β)) r_base ∧
      (∀ γ : M, γ ∈ₘ β → ple R (fstM (seq ⬝ₘ β)) (fstM (seq ⬝ₘ γ)) ∧ fstM (fstM (seq ⬝ₘ γ)) ∈ₘ fstM (fstM (seq ⬝ₘ β))) ∧
      (∀ γ : M, β = succOrdM γ → GoodStep (fstM (seq ⬝ₘ γ)) γ (seq ⬝ₘ β)) ∧
      (IsLimitOrdM β → ∀ x : M, x ∈ₘ fstM (fstM (seq ⬝ₘ β)) ↔ ∃ γ : M, γ ∈ₘ β ∧ x ∈ₘ fstM (fstM (seq ⬝ₘ γ)))
    have hInv_def : Def1 M InvSeq := by
      let rAt : M → M := fun β => fstM (seq ⬝ₘ β)
      have hrAt_def : DefFn1 M rAt := DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM
      let lAt : M → M := fun β => fstM (rAt β)
      have hlAt_def : DefFn1 M lAt := DefFn1.comp hrAt_def defFn1_fstM
      have i1 : Def1 M (fun β => rAt β ∈ₘ R.P) := Def1.comp_fn hrAt_def (Def1.mem_const R.P)
      have i2 : Def1 M (fun β => ple R (rAt β) r_base) := Def1.comp_fn hrAt_def (Def1.of_def2_right r_base (def2_ple R))
      have i3 : Def1 M (fun β => ∀ γ : M, γ ∈ₘ β → ple R (rAt β) (rAt γ) ∧ lAt γ ∈ₘ lAt β) := by
        have hp : Def2 M (fun β γ => ple R (rAt β) (rAt γ)) :=
          (Definable.ex (Definable.ex
            ((hrAt_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
              ((hrAt_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
                ((def2_ple R).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))))).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : rAt (xs 0) = a := h1; have h2' : rAt (xs 1) = b := h2; dsimp only; rw [h1', h2']; exact h3,
             fun h => ⟨_, _, rfl, rfl, h⟩⟩
        have hl : Def2 M (fun β γ => lAt γ ∈ₘ lAt β) :=
          (Definable.ex (Definable.ex
            ((hlAt_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
              ((hlAt_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
                (Definable.mem 3 2))))).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : lAt (xs 0) = a := h1; have h2' : lAt (xs 1) = b := h2; dsimp only; rw [h1', h2']; exact h3,
             fun h => ⟨_, _, rfl, rfl, h⟩⟩
        exact Def1.all_of_def2 (Def2.mem.swap.imp (hp.and hl))
      have i4 : Def1 M (fun β => ∀ γ : M, β = succOrdM γ → GoodStep (rAt γ) γ (seq ⬝ₘ β)) := by
        have hg : Def2 M (fun β γ => GoodStep (rAt γ) γ (seq ⬝ₘ β)) :=
          (Definable.ex (Definable.ex
            ((hrAt_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
              (((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
                (hGoodStep_def.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)))))).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : rAt (xs 1) = a := h1; have h2' : (seq ⬝ₘ xs 0) = b := h2; dsimp only; rw [h1', h2']; exact h3,
             fun h => ⟨_, _, rfl, rfl, h⟩⟩
        exact Def1.all_of_def2 ((defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm).imp hg)
      have i5 : Def1 M (fun β => IsLimitOrdM β → ∀ x : M, x ∈ₘ lAt β ↔ ∃ γ : M, γ ∈ₘ β ∧ x ∈ₘ lAt γ) := by
        have hxl : Def2 M (fun β x => x ∈ₘ lAt β) :=
          (Definable.ex ((hlAt_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and (Definable.mem 1 2))).iff_of_equiv fun xs =>
            ⟨fun ⟨a, h1, h2⟩ => by have h1' : lAt (xs 0) = a := h1; dsimp only; rw [h1']; exact h2, fun h => ⟨_, rfl, h⟩⟩
        have hr : Def2 M (fun β x => ∃ γ : M, γ ∈ₘ β ∧ x ∈ₘ lAt γ) :=
          Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 hxl.swap))
        exact def1_isLimitOrdM.imp (Def1.all_of_def2 (hxl.iff hr))
      exact (Def1.mem_const κ).imp (i1.and (i2.and (i3.and (i4.and i5))))
    have hInv_all : ∀ β : M, IsOrdinalM β → InvSeq β := ord_ind hInv_def fun β hβ_ord ih hβκ => by
      have hres_dom := hdom_res β hβκ
      have hres_app : ∀ γ : M, γ ∈ₘ β → (restrictM seq β ⬝ₘ γ) = (seq ⬝ₘ γ) := fun γ hγ =>
        appM_restrict hseq_fn (hκ.1.1.1 β hβκ) hγ
      rcases ord_cases hβ_ord with rfl | ⟨η, hη_ord, rfl⟩ | hβ_lim
      · rw [hseq_rec (emptyM M) hβκ]; dsimp only [recStep]
        rw [hres_dom]; simp only [↓reduceIte, fstM_opairM]
        refine ⟨hr_baseP, R.refl r_base hr_baseP, fun γ hγ => (notMem_emptyM γ hγ).elim,
          fun γ heq => (notMem_emptyM γ (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim,
          fun hlim => by obtain ⟨a, ha⟩ := hlim.2.1; exact (notMem_emptyM a ha).elim⟩
      · have hηκ : η ∈ₘ κ := hκ.1.1.1 _ hβκ η (mem_succOrdM.mpr (Or.inl rfl))
        have hih := ih η (mem_succOrdM.mpr (Or.inl rfl)) hηκ
        have hsne0 : succOrdM η ≠ emptyM M := fun h => notMem_emptyM η (h ▸ mem_succOrdM.mpr (Or.inl rfl))
        have hex_s : ∃ γ : M, domM (restrictM seq (succOrdM η)) = succOrdM γ := ⟨η, hres_dom⟩
        have hch_eq : Classical.choose hex_s = η := by
          have h1 : succOrdM η = succOrdM (Classical.choose hex_s) := hres_dom.symm.trans (Classical.choose_spec hex_s)
          have hm1 : η ∈ₘ succOrdM (Classical.choose hex_s) := by
            have h0 : η ∈ₘ succOrdM η := mem_succOrdM.mpr (Or.inl rfl)
            rwa [h1] at h0
          have hm2 : Classical.choose hex_s ∈ₘ succOrdM η := by
            have h0 : Classical.choose hex_s ∈ₘ succOrdM (Classical.choose hex_s) := mem_succOrdM.mpr (Or.inl rfl)
            rwa [← h1] at h0
          rcases mem_succOrdM.mp hm1 with he | hl1
          · exact he.symm
          · rcases mem_succOrdM.mp hm2 with he | hl2
            · exact he
            · exact (mem_asymmM hl1 hl2).elim
        obtain ⟨rA₀, hrA₀_sp, hrA₀_good⟩ := hGoodStep_ex (fstM (seq ⬝ₘ η)) η (R.trans _ _ _ hih.2.1 hbase_r0) hηκ
        have hcand_ne : candOf (fstM (seq ⬝ₘ η)) η ≠ emptyM M := fun h0 =>
          notMem_emptyM rA₀ (h0 ▸ (mem_sepM _).mpr ⟨hrA₀_sp, hrA₀_good⟩)
        have hcand_in : candOf (fstM (seq ⬝ₘ η)) η ∈ₘ (powersetM Space \ₘ singM (emptyM M)) :=
          mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => hcand_ne (mem_singM.mp h)⟩
        have hpick := (mem_sepM _).mp (hch_mem _ hcand_in)
        have hseq_eq : (seq ⬝ₘ succOrdM η) = (ch ⬝ₘ candOf (fstM (seq ⬝ₘ η)) η) := by
          rw [hseq_rec (succOrdM η) hβκ]; dsimp only [recStep]
          rw [ite_eq_right_iff.mpr fun h => (hsne0 (hres_dom.symm.trans h)).elim, dite_eq_left_of_eq_true (eq_true hex_s),
              hch_eq, hres_app η (mem_succOrdM.mpr (Or.inl rfl)), ite_eq_right_iff.mpr fun h => (hcand_ne h).elim]
        have hgs : GoodStep (fstM (seq ⬝ₘ η)) η (seq ⬝ₘ succOrdM η) := hseq_eq ▸ hpick.2
        refine ⟨hgs.1, R.trans _ _ _ hgs.2.1 hih.2.1, fun γ hγ => ?_, fun γ heq => ?_, fun hlim => ?_⟩
        · rcases mem_succOrdM.mp hγ with rfl | hlt
          · exact ⟨hgs.2.1, hgs.2.2.1⟩
          · have h1 := hih.2.2.1 γ hlt
            refine ⟨R.trans _ _ _ hgs.2.1 h1.1, ?_⟩
            rcases (mem_prelimPoset_P hκ_inacc).mp hgs.1 with ⟨αs, Qs, heqs, _, hQs⟩
            have hlt2 : fstM (fstM (seq ⬝ₘ η)) ∈ₘ αs := by
              have h2 := hgs.2.2.1; rw [heqs, fstM_opairM] at h2; exact h2
            rw [heqs, fstM_opairM]
            exact hQs.1.1.1 _ hlt2 _ h1.2
        · have hγη : γ = η := by
            have hm1 : η ∈ₘ succOrdM γ := by rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
            have hm2 : γ ∈ₘ succOrdM η := by rw [heq]; exact mem_succOrdM.mpr (Or.inl rfl)
            rcases mem_succOrdM.mp hm1 with h' | hl1
            · exact h'.symm
            · rcases mem_succOrdM.mp hm2 with h' | hl2
              · exact h'
              · exact (mem_asymmM hl1 hl2).elim
          rw [hγη]; exact hgs
        · obtain ⟨γ, hγ1, hγ2⟩ := hlim.2.2 η (mem_succOrdM.mpr (Or.inl rfl))
          rcases mem_succOrdM.mp hγ1 with heq | hlt
          · exact (mem_irreflM η (heq ▸ hγ2)).elim
          · exact (mem_asymmM hlt hγ2).elim
      · -- Limit `β ∈ κ`: `seq ⬝ₘ β = limCond (restrictM seq β)`!
        have hβne0 : β ≠ emptyM M := fun h => by obtain ⟨a, ha⟩ := hβ_lim.2.1; exact notMem_emptyM a (h ▸ ha)
        have hnot_succ : ¬ ∃ γ : M, β = succOrdM γ := fun ⟨γ, hγ⟩ => by
          obtain ⟨δ, hδ1, hδ2⟩ := hβ_lim.2.2 γ (hγ ▸ mem_succOrdM.mpr (Or.inl rfl))
          rw [hγ] at hδ1
          rcases mem_succOrdM.mp hδ1 with heq | hlt
          · exact mem_irreflM γ (heq ▸ hδ2)
          · exact mem_asymmM hlt hδ2
        have hseq_eq : (seq ⬝ₘ β) = limCond (restrictM seq β) := by
          rw [hseq_rec β hβκ]; dsimp only [recStep]
          have hne_d : domM (restrictM seq β) ≠ emptyM M := fun h => hβne0 (hres_dom.symm.trans h)
          have hns_d : ¬ ∃ γ : M, domM (restrictM seq β) = succOrdM γ := fun ⟨γ, hγ⟩ => hnot_succ ⟨γ, hres_dom.symm.trans hγ⟩
          rw [ite_eq_right_iff.mpr fun h => (hne_d h).elim, dite_eq_right_of_eq_false (eq_false hns_d)]
        set C := imageM (ranM (restrictM seq β)) defFn1_fstM
        have hmem_C : ∀ r : M, r ∈ₘ C ↔ ∃ γ : M, γ ∈ₘ β ∧ r = fstM (seq ⬝ₘ γ) := fun r => by
          dsimp only [C]; rw [mem_imageM]
          constructor
          · rintro ⟨p, hp, rfl⟩
            rcases mem_ranM.mp hp with ⟨γ, hγp⟩
            have hrf := isFuncM_restrict hseq_fn (hκ.1.1.1 β hβκ)
            have hγβ : γ ∈ₘ β := (opairM_mem_prodM.mp (hrf.1 _ hγp)).1
            have hpeq : p = (seq ⬝ₘ γ) := (appM_eq_of_mem hrf hγp).symm.trans (hres_app γ hγβ)
            exact ⟨γ, hγβ, congrArg fstM hpeq⟩
          · rintro ⟨γ, hγβ, rfl⟩
            have hrf := isFuncM_restrict hseq_fn (hκ.1.1.1 β hβκ)
            refine ⟨seq ⬝ₘ γ, mem_ranM.mpr ⟨γ, ?_⟩, rfl⟩
            rw [← hres_app γ hγβ]; exact opairM_appM_mem hrf hγβ
        have hC_ne : ∃ r : M, r ∈ₘ C := by obtain ⟨γ, hγ⟩ := hβ_lim.2.1; exact ⟨fstM (seq ⬝ₘ γ), (hmem_C _).mpr ⟨γ, hγ, rfl⟩⟩
        have hC_cl : ∀ r : M, r ∈ₘ C → ∃ α Q : M, r = opairM α Q ∧ IsCleanShelahIterM α Q := fun r hr => by
          rcases (hmem_C r).mp hr with ⟨γ, hγβ, rfl⟩
          rcases (mem_prelimPoset_P hκ_inacc).mp (ih γ hγβ (hκ.1.1.1 β hβκ γ hγβ)).1 with ⟨α, Q, heq, _, hQ⟩
          exact ⟨α, Q, heq, hQ⟩
        have hC_ch : ∀ r₁ r₂ : M, r₁ ∈ₘ C → r₂ ∈ₘ C → plePrelim r₁ r₂ ∨ plePrelim r₂ r₁ := fun r₁ r₂ h1 h2 => by
          rcases (hmem_C r₁).mp h1 with ⟨γ₁, hγ₁, rfl⟩
          rcases (hmem_C r₂).mp h2 with ⟨γ₂, hγ₂, rfl⟩
          rcases ord_trichotomy (isOrdinalM_mem hβ_ord hγ₁) (isOrdinalM_mem hβ_ord hγ₂) with hl | he | hg
          · exact Or.inr ((ple_prelimPoset_iff hκ_inacc).mp ((ih γ₂ hγ₂ (hκ.1.1.1 β hβκ γ₂ hγ₂)).2.2.1 γ₁ hl).1).2.2
          · rw [he]; exact Or.inl (plePrelim_refl _)
          · exact Or.inl ((ple_prelimPoset_iff hκ_inacc).mp ((ih γ₁ hγ₁ (hκ.1.1.1 β hβκ γ₁ hγ₁)).2.2.1 γ₂ hg).1).2.2
        -- Note `αstar = sUnionM (imageM C defFn1_fstM)` is NOT attained in `C` because `γ ↦ fstM (seq ⬝ₘ γ)` is strictly increasing!
        set αstar := sUnionM (imageM C defFn1_fstM)
        have hαstar_iff : ∀ x : M, x ∈ₘ αstar ↔ ∃ γ : M, γ ∈ₘ β ∧ x ∈ₘ fstM (fstM (seq ⬝ₘ γ)) := fun x => by
          dsimp only [αstar]; rw [mem_sUnionM]; constructor
          · rintro ⟨a, ha, hxa⟩
            rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hrC, rfl⟩
            rcases (hmem_C r).mp hrC with ⟨γ, hγβ, rfl⟩
            exact ⟨γ, hγβ, hxa⟩
          · rintro ⟨γ, hγβ, hx⟩
            exact ⟨fstM (fstM (seq ⬝ₘ γ)), (mem_imageM defFn1_fstM).mpr ⟨fstM (seq ⬝ₘ γ), (hmem_C _).mpr ⟨γ, hγβ, rfl⟩, rfl⟩, hx⟩
        have hnot_att : ¬ ∃ r : M, r ∈ₘ C ∧ fstM r = αstar := fun ⟨r, hrC, hreq⟩ => by
          rcases (hmem_C r).mp hrC with ⟨γ, hγβ, rfl⟩
          obtain ⟨δ, hδβ, hγδ⟩ := hβ_lim.2.2 γ hγβ
          have hlt := ((ih δ hδβ (hκ.1.1.1 β hβκ δ hδβ)).2.2.1 γ hγδ).2
          have hmem : fstM (fstM (seq ⬝ₘ γ)) ∈ₘ αstar := (hαstar_iff _).mpr ⟨δ, hδβ, hlt⟩
          rw [← hreq] at hmem; exact mem_irreflM _ hmem
        obtain ⟨Qstar, hQstar_cl, hQstar_ge⟩ := iter_union_chain hC_ne hC_cl hC_ch
        have hQstar_eq : Qstar = iterUnionLimit C := by
          have hP_lt_eq : ∀ r j : M, r ∈ₘ C → j ∈ₘ succOrdM (fstM r) →
              (iterPseq Qstar ⬝ₘ j) = (iterPseq (sndM r) ⬝ₘ j) := fun r j hrC hjr => by
            rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
            rw [fstM_opairM] at hjr; rw [sndM_opairM]
            exact (plePrelim_app hQ hQstar_cl (hQstar_ge (opairM α Q) hrC)).2.1 j hjr
          have hED_eq : ∀ r δ : M, r ∈ₘ C → δ ∈ₘ fstM r →
              (iterEseq Qstar ⬝ₘ δ) = (iterEseq (sndM r) ⬝ₘ δ) ∧
              (iterDseq Qstar ⬝ₘ δ) = (iterDseq (sndM r) ⬝ₘ δ) := fun r δ hrC hδr => by
            rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
            rw [fstM_opairM] at hδr; rw [sndM_opairM]
            exact (plePrelim_app hQ hQstar_cl (hQstar_ge (opairM α Q) hrC)).2.2 δ hδr
          have hE_eq : iterEseq Qstar = sUnionM (imageM C defFn1_iterEseq_snd) := extM fun z => by
            rw [mem_sUnionM]; constructor
            · intro hz
              rcases mem_prodM.mp (hQstar_cl.1.2.2.2.1.1 z hz) with ⟨δ, hδ, v, _, rfl⟩
              have hv : v = (iterEseq Qstar ⬝ₘ δ) := (appM_eq_of_mem hQstar_cl.1.2.2.2.1 hz).symm
              rcases (hαstar_iff δ).mp hδ with ⟨γ, hγβ, hδγ⟩
              have hrC : fstM (seq ⬝ₘ γ) ∈ₘ C := (hmem_C _).mpr ⟨γ, hγβ, rfl⟩
              rcases hC_cl _ hrC with ⟨α, Q, heq, hQ⟩
              rw [heq, fstM_opairM] at hδγ
              refine ⟨iterEseq Q, (mem_imageM defFn1_iterEseq_snd).mpr ⟨fstM (seq ⬝ₘ γ), hrC, by rw [heq, sndM_opairM]⟩, ?_⟩
              rw [hv, (hED_eq _ δ hrC (by rw [heq, fstM_opairM]; exact hδγ)).1, heq, sndM_opairM]
              exact opairM_appM_mem hQ.1.2.2.2.1 hδγ
            · rintro ⟨es, hes, hzes⟩
              rcases (mem_imageM defFn1_iterEseq_snd).mp hes with ⟨r, hrC, rfl⟩
              simpa only [sndM_opairM] using (hQstar_ge r hrC).2.2.1 z hzes
          have hD_eq : iterDseq Qstar = sUnionM (imageM C defFn1_iterDseq_snd) := extM fun z => by
            rw [mem_sUnionM]; constructor
            · intro hz
              rcases hQstar_cl.2.2.2.1 z hz with ⟨δ, hδ, rfl⟩
              rcases (hαstar_iff δ).mp hδ with ⟨γ, hγβ, hδγ⟩
              have hrC : fstM (seq ⬝ₘ γ) ∈ₘ C := (hmem_C _).mpr ⟨γ, hγβ, rfl⟩
              rcases hC_cl _ hrC with ⟨α, Q, heq, hQ⟩
              rw [heq, fstM_opairM] at hδγ
              refine ⟨iterDseq Q, (mem_imageM defFn1_iterDseq_snd).mpr ⟨fstM (seq ⬝ₘ γ), hrC, by rw [heq, sndM_opairM]⟩, ?_⟩
              rw [(hED_eq _ δ hrC (by rw [heq, fstM_opairM]; exact hδγ)).2, heq, sndM_opairM]
              exact hQ.2.2.1 δ hδγ
            · rintro ⟨ds, hds, hzds⟩
              rcases (mem_imageM defFn1_iterDseq_snd).mp hds with ⟨r, hrC, rfl⟩
              simpa only [sndM_opairM] using (hQstar_ge r hrC).2.2.2 z hzds
          have hPtop_eq : (iterPseq Qstar ⬝ₘ αstar) = sUnionM (imageM C defFn1_iterPtop) := extM fun p => by
            rw [mem_sUnionM]; constructor
            · intro hp
              have hpf := ((hQstar_cl.1.2.2.2.2.2 αstar (mem_succOrdM.mpr (Or.inl rfl)) p).mp hp).1
              have hfin := domM_isFiniteM_of_finPartFunsM hpf
              have hbd : ∃ γ : M, γ ∈ₘ β ∧ domM p ⊆ₘ fstM (fstM (seq ⬝ₘ γ)) := by
                have hP' : Def1 M (fun n => ∀ A' : M, CardEqM A' n → A' ⊆ₘ αstar → ∃ γ : M, γ ∈ₘ β ∧ A' ⊆ₘ fstM (fstM (seq ⬝ₘ γ))) := by
                  have hsub_l : Def2 M (fun A' γ => A' ⊆ₘ fstM (fstM (seq ⬝ₘ γ))) :=
                    (Definable.ex (((DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM) defFn1_fstM).reindex
                      (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
                      (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)))).iff_of_equiv fun xs =>
                      ⟨fun ⟨a, h1, h2⟩ => by have h1' : fstM (fstM (seq ⬝ₘ xs 1)) = a := h1; dsimp only; rw [h1']; exact h2,
                       fun h => ⟨_, rfl, h⟩⟩
                  exact Definable.all ((def2_cardEqM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0)).imp
                    (((Def1.of_def2_right αstar def2_subM).reindex (fun _ : Fin 1 => 1)).imp
                      (Definable.ex (((Def1.mem_const β).reindex (fun _ : Fin 1 => 2)).and
                        (hsub_l.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2))))))
                obtain ⟨n, hnω, hcardn⟩ := hfin
                refine omegaM_ind hP' (fun A' h0 _ => by
                  obtain ⟨γ₀, hγ₀⟩ := hβ_lim.2.1; refine ⟨γ₀, hγ₀, fun z hz => ?_⟩
                  obtain ⟨f, hf⟩ := h0; exact (notMem_emptyM _ (appM_mem hf.1.1 hz)).elim)
                  (fun k hk ih' A' hAk hAsub => by
                    obtain ⟨f, hf⟩ := hAk
                    obtain ⟨a₀, ha₀A, hfa₀⟩ := hf.2 k (mem_succOrdM.mpr (Or.inl rfl))
                    let A₁ := A' \ₘ singM a₀
                    have hA₁_ran : ∀ z : M, z ∈ₘ A₁ → (f ⬝ₘ z) ∈ₘ k := fun z hz => by
                      rcases mem_succOrdM.mp (appM_mem hf.1.1 (mem_sdiffM.mp hz).1) with heq | hlt
                      · exact ((mem_sdiffM.mp hz).2 (mem_singM.mpr (hf.1.2 z (mem_sdiffM.mp hz).1 a₀ ha₀A (heq.trans hfa₀.symm)))).elim
                      · exact hlt
                    have hA₁_eq : CardEqM A₁ k :=
                      ⟨mkFuncM A₁ (DefFn2.fix_left defFn2_appM f),
                        ⟨isFuncM_mkFuncM _ hA₁_ran, fun x hx y hy heq => by
                          rw [appM_mkFuncM _ hA₁_ran hx, appM_mkFuncM _ hA₁_ran hy] at heq
                          exact hf.1.2 x (mem_sdiffM.mp hx).1 y (mem_sdiffM.mp hy).1 heq⟩,
                        fun y hy => by
                          obtain ⟨x, hxA, hfx⟩ := hf.2 y (mem_succOrdM.mpr (Or.inr hy))
                          have hne : x ≠ a₀ := fun he => mem_irreflM k (hfx.symm.trans (he ▸ hfa₀) ▸ hy)
                          have hx1 : x ∈ₘ A₁ := mem_sdiffM.mpr ⟨hxA, fun hs => hne (mem_singM.mp hs)⟩
                          exact ⟨x, hx1, (appM_mkFuncM _ hA₁_ran hx1).trans hfx⟩⟩
                    obtain ⟨γ₁, hγ₁β, hsub1⟩ := ih' A₁ hA₁_eq fun z hz => hAsub z (mem_sdiffM.mp hz).1
                    obtain ⟨γ₂, hγ₂β, ha₀2⟩ := (hαstar_iff a₀).mp (hAsub a₀ ha₀A)
                    rcases ord_trichotomy (isOrdinalM_mem hβ_ord hγ₁β) (isOrdinalM_mem hβ_ord hγ₂β) with hl | he | hg
                    · refine ⟨γ₂, hγ₂β, fun z hz => ?_⟩
                      by_cases hza : z = a₀
                      · exact hza ▸ ha₀2
                      · exact ((ple_prelimPoset_iff hκ_inacc).mp ((ih γ₂ hγ₂β (hκ.1.1.1 β hβκ γ₂ hγ₂β)).2.2.1 γ₁ hl).1).2.2.1 z (hsub1 z (mem_sdiffM.mpr ⟨hz, fun hs => hza (mem_singM.mp hs)⟩))
                    · refine ⟨γ₂, hγ₂β, fun z hz => ?_⟩
                      by_cases hza : z = a₀
                      · exact hza ▸ ha₀2
                      · exact he ▸ hsub1 z (mem_sdiffM.mpr ⟨hz, fun hs => hza (mem_singM.mp hs)⟩)
                    · refine ⟨γ₁, hγ₁β, fun z hz => ?_⟩
                      by_cases hza : z = a₀
                      · exact ((ple_prelimPoset_iff hκ_inacc).mp ((ih γ₁ hγ₁β (hκ.1.1.1 β hβκ γ₁ hγ₁β)).2.2.1 γ₂ hg).1).2.2.1 z (hza ▸ ha₀2)
                      · exact hsub1 z (mem_sdiffM.mpr ⟨hz, fun hs => hza (mem_singM.mp hs)⟩))
                  n hnω (domM p) hcardn (domM_sub_of_finPartFunsM hpf)
              obtain ⟨γ, hγβ, hdomγ⟩ := hbd
              have hrC : fstM (seq ⬝ₘ γ) ∈ₘ C := (hmem_C _).mpr ⟨γ, hγβ, rfl⟩
              rcases hC_cl _ hrC with ⟨α, Q, heq, hQ⟩
              rw [heq, fstM_opairM] at hdomγ
              have hα_lt : α ∈ₘ αstar := by
                rcases (ord_sub_iff hQ.1.1 hQstar_cl.1.1).mp (by have h := (hQstar_ge _ hrC).1; rw [fstM_opairM, heq, fstM_opairM] at h; exact h) with hl | he
                · exact hl
                · exact (hnot_att ⟨_, hrC, by rw [heq, fstM_opairM]; exact he⟩).elim
              have hpα : p ∈ₘ (iterPseq Qstar ⬝ₘ α) := by
                have h1 := restrictSet_ord_mem_iter hQstar_cl.1 (mem_succOrdM.mpr (Or.inr hα_lt))
                  (mem_succOrdM.mpr (Or.inl rfl)) (hQstar_cl.1.1.1 α hα_lt) hp
                rwa [restrictSet_eq_self hpf hdomγ] at h1
              rw [hP_lt_eq _ α hrC (by rw [heq, fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl))] at hpα
              exact ⟨iterPseq (sndM (fstM (seq ⬝ₘ γ))) ⬝ₘ fstM (fstM (seq ⬝ₘ γ)),
                (mem_imageM defFn1_iterPtop).mpr ⟨fstM (seq ⬝ₘ γ), hrC, rfl⟩, by rw [heq, fstM_opairM]; rwa [heq] at hpα⟩
            · rintro ⟨Pt, hPt, hpPt⟩
              rcases (mem_imageM defFn1_iterPtop).mp hPt with ⟨r, hrC, rfl⟩
              rcases hC_cl r hrC with ⟨α, Q, rfl, hQ⟩
              rw [fstM_opairM, sndM_opairM] at hpPt
              have hα_lt : α ∈ₘ αstar := by
                rcases (ord_sub_iff hQ.1.1 hQstar_cl.1.1).mp (by have h := (hQstar_ge _ hrC).1; rw [fstM_opairM, fstM_opairM] at h; exact h) with hl | he
                · exact hl
                · exact (hnot_att ⟨_, hrC, by rw [fstM_opairM]; exact he⟩).elim
              have hPα := hP_lt_eq _ α hrC (by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl))
              rw [sndM_opairM] at hPα; rw [← hPα] at hpPt
              exact iter_sub_mono hQstar_cl.1 (mem_succOrdM.mpr (Or.inr hα_lt)) (mem_succOrdM.mpr (Or.inl rfl)) (hQstar_cl.1.1.1 α hα_lt) hpPt
          have hP_eq : iterPseq Qstar = insertM (opairM αstar (sUnionM (imageM C defFn1_iterPtop))) (sUnionM (imageM C defFn1_iterPseq_snd)) := extM fun z => by
            rw [mem_insertM, mem_sUnionM]; constructor
            · intro hz
              rcases hQstar_cl.2.1 z hz with ⟨j, hj, rfl⟩
              rcases mem_succOrdM.mp hj with rfl | hjlt
              · exact Or.inl (congrArg (opairM αstar) hPtop_eq)
              · rcases (hαstar_iff j).mp hjlt with ⟨γ, hγβ, hjγ⟩
                have hrC : fstM (seq ⬝ₘ γ) ∈ₘ C := (hmem_C _).mpr ⟨γ, hγβ, rfl⟩
                rcases hC_cl _ hrC with ⟨α, Q, heq, hQ⟩
                rw [heq, fstM_opairM] at hjγ
                refine Or.inr ⟨iterPseq Q, (mem_imageM defFn1_iterPseq_snd).mpr ⟨fstM (seq ⬝ₘ γ), hrC, by rw [heq, sndM_opairM]⟩, ?_⟩
                rw [hP_lt_eq _ j hrC (by rw [heq, fstM_opairM]; exact mem_succOrdM.mpr (Or.inr hjγ)), heq, sndM_opairM]
                exact hQ.1.2.1 j (mem_succOrdM.mpr (Or.inr hjγ))
            · rintro (rfl | ⟨Ps, hPs, hzPs⟩)
              · rw [← hPtop_eq]; exact hQstar_cl.1.2.1 αstar (mem_succOrdM.mpr (Or.inl rfl))
              · rcases (mem_imageM defFn1_iterPseq_snd).mp hPs with ⟨r, hrC, rfl⟩
                simpa only [sndM_opairM] using (hQstar_ge r hrC).2.1 z hzPs
          dsimp only [iterUnionLimit]; rw [hQstar_cl.2.2.2.2.2.2, hP_eq, hE_eq, hD_eq]
        have hαstar_lt_κ : αstar ∈ₘ κ := by
          have hl_def : DefFn1 M (fun γ => fstM (fstM (seq ⬝ₘ γ))) :=
            DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM) defFn1_fstM
          have hl_ran : ∀ γ : M, γ ∈ₘ β → fstM (fstM (seq ⬝ₘ γ)) ∈ₘ κ := fun γ hγ => by
            rcases (mem_prelimPoset_P hκ_inacc).mp (ih γ hγ (hκ.1.1.1 β hβκ γ hγ)).1 with ⟨α, Q, heq, hακ, _⟩
            rw [heq, fstM_opairM]; exact hακ
          obtain ⟨δ, hδκ, hδbd⟩ := hκ_inacc.1.2 β (mkFuncM β hl_def) hβκ (isFuncM_mkFuncM hl_def hl_ran)
          have hsub : αstar ⊆ₘ δ := fun x hx => by
            rcases (hαstar_iff x).mp hx with ⟨γ, hγβ, hxγ⟩
            have hlt : fstM (fstM (seq ⬝ₘ γ)) ∈ₘ δ := by have h := hδbd γ hγβ; rwa [appM_mkFuncM hl_def hl_ran hγβ] at h
            exact (isOrdinalM_mem hκ.1.1 hδκ).1 _ hlt x hxγ
          rcases (ord_sub_iff hQstar_cl.1.1 (isOrdinalM_mem hκ.1.1 hδκ)).mp hsub with hl | he
          · exact hκ.1.1.1 δ hδκ _ hl
          · change sUnionM (imageM C defFn1_fstM) ∈ₘ κ; rw [he]; exact hδκ
        have hrβ_eq : fstM (seq ⬝ₘ β) = opairM αstar Qstar := by
          rw [hseq_eq]; dsimp only [limCond]; rw [fstM_opairM, hQstar_eq]
        have hrβ_P : fstM (seq ⬝ₘ β) ∈ₘ R.P := by
          rw [hrβ_eq]; exact (mem_prelimPoset_P hκ_inacc).mpr ⟨αstar, Qstar, rfl, hαstar_lt_κ, hQstar_cl⟩
        have hple_γ : ∀ γ : M, γ ∈ₘ β → ple R (fstM (seq ⬝ₘ β)) (fstM (seq ⬝ₘ γ)) ∧ fstM (fstM (seq ⬝ₘ γ)) ∈ₘ fstM (fstM (seq ⬝ₘ β)) := fun γ hγ => by
          have hrC : fstM (seq ⬝ₘ γ) ∈ₘ C := (hmem_C _).mpr ⟨γ, hγ, rfl⟩
          refine ⟨(ple_prelimPoset_iff hκ_inacc).mpr ⟨hrβ_P, (ih γ hγ (hκ.1.1.1 β hβκ γ hγ)).1, by rw [hrβ_eq]; exact hQstar_ge _ hrC⟩, ?_⟩
          rw [hrβ_eq, fstM_opairM]
          obtain ⟨δ, hδβ, hγδ⟩ := hβ_lim.2.2 γ hγ
          exact (hαstar_iff _).mpr ⟨δ, hδβ, ((ih δ hδβ (hκ.1.1.1 β hβκ δ hδβ)).2.2.1 γ hγδ).2⟩
        obtain ⟨γ₀, hγ₀⟩ := hβ_lim.2.1
        refine ⟨hrβ_P, R.trans _ _ _ (hple_γ γ₀ hγ₀).1 (ih γ₀ hγ₀ (hκ.1.1.1 β hβκ γ₀ hγ₀)).2.1, hple_γ,
          fun γ heq => (hnot_succ ⟨γ, heq⟩).elim,
          fun _ x => by rw [hrβ_eq, fstM_opairM]; exact hαstar_iff x⟩
    let rAt : M → M := fun β => fstM (seq ⬝ₘ β)
    have hrAt_def : DefFn1 M rAt := DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM
    let C_all := imageM κ hrAt_def
    have hCall_ne : ∃ r : M, r ∈ₘ C_all := ⟨rAt (emptyM M), (mem_imageM hrAt_def).mpr ⟨emptyM M, hκ.2 _ (natToM_mem_omegaM 0), rfl⟩⟩
    have hCall_cl : ∀ r : M, r ∈ₘ C_all → ∃ α Q : M, r = opairM α Q ∧ IsCleanShelahIterM α Q := fun r hr => by
      rcases (mem_imageM hrAt_def).mp hr with ⟨β, hβκ, rfl⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp (hInv_all β (isOrdinalM_mem hκ.1.1 hβκ) hβκ).1 with ⟨α, Q, heq, _, hQ⟩
      exact ⟨α, Q, heq, hQ⟩
    have hCall_ch : ∀ r₁ r₂ : M, r₁ ∈ₘ C_all → r₂ ∈ₘ C_all → plePrelim r₁ r₂ ∨ plePrelim r₂ r₁ := fun r₁ r₂ h1 h2 => by
      rcases (mem_imageM hrAt_def).mp h1 with ⟨β₁, hβ₁, rfl⟩
      rcases (mem_imageM hrAt_def).mp h2 with ⟨β₂, hβ₂, rfl⟩
      rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hβ₁) (isOrdinalM_mem hκ.1.1 hβ₂) with hl | he | hg
      · exact Or.inr ((ple_prelimPoset_iff hκ_inacc).mp ((hInv_all β₂ (isOrdinalM_mem hκ.1.1 hβ₂) hβ₂).2.2.1 β₁ hl).1).2.2
      · rw [he]; exact Or.inl (plePrelim_refl _)
      · exact Or.inl ((ple_prelimPoset_iff hκ_inacc).mp ((hInv_all β₁ (isOrdinalM_mem hκ.1.1 hβ₁) hβ₁).2.2.1 β₂ hg).1).2.2
    have hle_len : ∀ β : M, IsOrdinalM β → β ∈ₘ κ → β ⊆ₘ fstM (rAt β) := by
      have hP' : Def1 M (fun β => β ∈ₘ κ → β ⊆ₘ fstM (rAt β)) :=
        (Def1.mem_const κ).imp ((Definable.ex (((DefFn1.comp hrAt_def defFn1_fstM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
          def2_subM)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, h1, h2⟩ => by have h1' : fstM (rAt (xs 0)) = a := h1; dsimp only; rw [h1']; exact h2, fun h => ⟨_, rfl, h⟩⟩)
      refine ord_ind hP' fun β hβ_ord ih hβκ x hx => ?_
      have h1 := ((hInv_all β hβ_ord hβκ).2.2.1 x hx).2
      have h2 := ih x hx (hκ.1.1.1 β hβκ x hx)
      rcases (mem_prelimPoset_P hκ_inacc).mp (hInv_all β hβ_ord hβκ).1 with ⟨α, Q, heq, _, hQ⟩
      dsimp only [rAt]; rw [heq, fstM_opairM] at h1 ⊢
      rcases (ord_sub_iff (isOrdinalM_mem hβ_ord hx) (isOrdinalM_mem hQ.1.1 h1)).mp h2 with hl | he
      · exact hQ.1.1.1 _ h1 x hl
      · exact he ▸ h1
    have hUlen_eq : sUnionM (imageM C_all defFn1_fstM) = κ := extM fun x => by
      rw [mem_sUnionM]; constructor
      · rintro ⟨a, ha, hxa⟩
        rcases (mem_imageM defFn1_fstM).mp ha with ⟨r, hr, rfl⟩
        rcases (mem_imageM hrAt_def).mp hr with ⟨β, hβκ, rfl⟩
        rcases (mem_prelimPoset_P hκ_inacc).mp (hInv_all β (isOrdinalM_mem hκ.1.1 hβκ) hβκ).1 with ⟨α, Q, heq, hακ, _⟩
        dsimp only [rAt] at hxa; rw [heq, fstM_opairM] at hxa; exact hκ.1.1.1 α hακ x hxa
      · intro hxκ
        have hsx := succOrdM_mem_of_infCardinal hκ hxκ
        exact ⟨fstM (rAt (succOrdM x)), (mem_imageM defFn1_fstM).mpr ⟨rAt (succOrdM x), (mem_imageM hrAt_def).mpr ⟨succOrdM x, hsx, rfl⟩, rfl⟩,
          hle_len (succOrdM x) (isOrdinalM_succ (isOrdinalM_mem hκ.1.1 hxκ)) hsx x (mem_succOrdM.mpr (Or.inl rfl))⟩
    obtain ⟨Q_all, hQall_cl, hQall_ge⟩ := iter_union_chain hCall_ne hCall_cl hCall_ch
    rw [hUlen_eq] at hQall_cl hQall_ge
    set P_all := iterPseq Q_all ⬝ₘ κ
    set invE := invFuncM e (prodM κ κ)
    have hinvE_bij : IsBijM invE (prodM κ κ) κ := isBijM_invFuncM he_bij
    let Aof : M → M → M := fun γ₁ γ₂ => sndM (seq ⬝ₘ succOrdM (invE ⬝ₘ opairM γ₁ γ₂))
    have hAof_spec : ∀ γ₁ γ₂ : M, γ₁ ∈ₘ κ → γ₂ ∈ₘ κ →
        let β := invE ⬝ₘ opairM γ₁ γ₂
        let r' := rAt (succOrdM β)
        let P' := iterPseq (sndM r') ⬝ₘ fstM r'
        β ∈ₘ κ ∧ GoodStep (rAt β) β (seq ⬝ₘ succOrdM β) ∧
        Aof γ₁ γ₂ ⊆ₘ prodM (natToM M 3) P' ∧
        (∀ k₁ k₂ q : M, opairM k₁ q ∈ₘ Aof γ₁ γ₂ → opairM k₂ q ∈ₘ Aof γ₁ γ₂ → k₁ = k₂) ∧
        (∀ k₁ q₁ k₂ q₂ : M, opairM k₁ q₁ ∈ₘ Aof γ₁ γ₂ → opairM k₂ q₂ ∈ₘ Aof γ₁ γ₂ → q₁ ≠ q₂ →
          ¬ ∃ w : M, w ∈ₘ P' ∧ pleIter w q₁ ∧ pleIter w q₂) ∧
        (∀ u : M, u ∈ₘ P' → ∃ k q : M, opairM k q ∈ₘ Aof γ₁ γ₂ ∧ ∃ w : M, w ∈ₘ P' ∧ pleIter w u ∧ pleIter w q) ∧
        Forces R r' allColorMemF ![τE.1, checkM R γ₁, checkM R γ₂, checkM R (Aof γ₁ γ₂)] := fun γ₁ γ₂ hγ₁ hγ₂ => by
      have hβκ : (invE ⬝ₘ opairM γ₁ γ₂) ∈ₘ κ := appM_mem hinvE_bij.1.1 (opairM_mem_prodM.mpr ⟨hγ₁, hγ₂⟩)
      have hsβκ : succOrdM (invE ⬝ₘ opairM γ₁ γ₂) ∈ₘ κ := succOrdM_mem_of_infCardinal hκ hβκ
      have hgs := (hInv_all (succOrdM (invE ⬝ₘ opairM γ₁ γ₂)) (isOrdinalM_succ (isOrdinalM_mem hκ.1.1 hβκ)) hsβκ).2.2.2.1 _ rfl
      have heβ : (e ⬝ₘ (invE ⬝ₘ opairM γ₁ γ₂)) = opairM γ₁ γ₂ := appM_invFuncM_right he_bij (opairM_mem_prodM.mpr ⟨hγ₁, hγ₂⟩)
      have hgs' := hgs
      dsimp only [GoodStep] at hgs'
      rw [heβ, fstM_opairM, sndM_opairM] at hgs'
      exact ⟨hβκ, hgs, hgs'.2.2.2.1, hgs'.2.2.2.2.1, hgs'.2.2.2.2.2.1, hgs'.2.2.2.2.2.2.1, hgs'.2.2.2.2.2.2.2⟩
    have hDall_pred : Def1 M (fun z =>
        let γ₁ := fstM (fstM z); let γ₂ := sndM (fstM z); let k := fstM (sndM z); let p := sndM (sndM z)
        ∀ k' q' : M, opairM k' q' ∈ₘ Aof γ₁ γ₂ → (∃ w : M, w ∈ₘ P_all ∧ pleIter w p ∧ pleIter w q') → k' = k) := by
      have hA_def : DefFn1 M (fun z => sndM (seq ⬝ₘ succOrdM (invE ⬝ₘ opairM (fstM (fstM z)) (sndM (fstM z))))) :=
        DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn1.comp
          (defFn1_comp_pair (DefFn1.comp defFn1_fstM defFn1_fstM) (DefFn1.comp defFn1_fstM defFn1_sndM) defFn2_opairM)
          (DefFn2.fix_left defFn2_appM invE)) defFn1_succOrdM)
          (DefFn2.fix_left defFn2_appM seq)) defFn1_sndM
      have hmop : Definable M (fun zs : Fin 3 → M => opairM (zs 0) (zs 1) ∈ₘ zs 2) :=
        (Definable.ex ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
          (Definable.mem 3 2))).iff_of_equiv fun zs =>
          ⟨fun ⟨p, hp, hm⟩ => by have hp' : opairM (zs 0) (zs 1) = p := hp; rw [hp']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      have h4 : Definable M (fun ys : Fin 4 → M =>
          sndM (seq ⬝ₘ succOrdM (invE ⬝ₘ opairM (fstM (fstM (ys 0))) (sndM (fstM (ys 0))))) = ys 1 ∧
          fstM (sndM (ys 0)) = ys 2 ∧ sndM (sndM (ys 0)) = ys 3 ∧
          ∀ k' q' : M, opairM k' q' ∈ₘ ys 1 → (∃ w : M, w ∈ₘ P_all ∧ pleIter w (ys 3) ∧ pleIter w q') → k' = ys 2) :=
        (hA_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
          (((DefFn1.comp defFn1_sndM defFn1_fstM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            (((DefFn1.comp defFn1_sndM defFn1_sndM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (Definable.all (Definable.all
                ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 1)).imp
                  ((Definable.ex (((Def1.mem_const P_all).reindex (fun _ : Fin 1 => 6)).and
                    ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 3)).and
                      (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5))))).imp
                    (Definable.eq 4 2)))))))
      exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs =>
        ⟨fun ⟨A, k, p, h1, h2, h3, h4⟩ => by
           have h1' : Aof (fstM (fstM (xs 0))) (sndM (fstM (xs 0))) = A := h1
           have h2' : fstM (sndM (xs 0)) = k := h2; have h3' : sndM (sndM (xs 0)) = p := h3
           dsimp only; rw [h1', h2', h3']; exact h4,
         fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩
    let D_all := sepM (prodM (prodM κ κ) (prodM (natToM M 3) P_all)) hDall_pred
    have hmem_Dall : ∀ γ₁ γ₂ k p : M, opairM (opairM γ₁ γ₂) (opairM k p) ∈ₘ D_all ↔
        γ₁ ∈ₘ κ ∧ γ₂ ∈ₘ κ ∧ k ∈ₘ natToM M 3 ∧ p ∈ₘ P_all ∧
        ∀ k' q' : M, opairM k' q' ∈ₘ Aof γ₁ γ₂ → (∃ w : M, w ∈ₘ P_all ∧ pleIter w p ∧ pleIter w q') → k' = k := fun γ₁ γ₂ k p => by
      dsimp only [D_all]; rw [mem_sepM hDall_pred, opairM_mem_prodM, opairM_mem_prodM, opairM_mem_prodM]
      simp only [fstM_opairM, sndM_opairM, and_assoc]
    have hDall_spec : IsColorSpecM P_all κ D_all := by
      have hA_max_all : ∀ γ₁ γ₂ u : M, γ₁ ∈ₘ κ → γ₂ ∈ₘ κ → u ∈ₘ P_all →
          ∃ k q : M, opairM k q ∈ₘ Aof γ₁ γ₂ ∧ ∃ w : M, w ∈ₘ P_all ∧ pleIter w u ∧ pleIter w q := fun γ₁ γ₂ u hγ₁ hγ₂ hu => by
        have hsp := hAof_spec γ₁ γ₂ hγ₁ hγ₂
        set β := invE ⬝ₘ opairM γ₁ γ₂
        have hsβκ : succOrdM β ∈ₘ κ := succOrdM_mem_of_infCardinal hκ hsp.1
        have hrC : rAt (succOrdM β) ∈ₘ C_all := (mem_imageM hrAt_def).mpr ⟨succOrdM β, hsβκ, rfl⟩
        rcases hCall_cl _ hrC with ⟨α', Q', heq, hQ'⟩
        have hα'κ : α' ∈ₘ κ := by
          have hrP : opairM α' Q' ∈ₘ R.P := by dsimp only [rAt] at heq; rw [← heq]; exact hsp.2.1.1
          rcases (mem_prelimPoset_P hκ_inacc).mp hrP with ⟨a1, _, he, hlt, _⟩
          have ha : α' = a1 := (opairM_inj he).1; rwa [ha]
        have happ := plePrelim_app hQ' hQall_cl (heq ▸ hQall_ge _ hrC)
        have hP'eq : (iterPseq Q_all ⬝ₘ α') = (iterPseq (sndM (rAt (succOrdM β))) ⬝ₘ fstM (rAt (succOrdM β))) := by
          rw [heq, fstM_opairM, sndM_opairM]; exact happ.2.1 α' (mem_succOrdM.mpr (Or.inl rfl))
        exact max_antichain_lift hQall_cl.1 (mem_succOrdM.mpr (Or.inr hα'κ)) (mem_succOrdM.mpr (Or.inl rfl))
          (hκ.1.1.1 α' hα'κ) (hP'eq.symm ▸ hsp.2.2.1) (hP'eq.symm ▸ hsp.2.2.2.2.2.1) u hu
      refine ⟨sepM_sub hDall_pred, fun γ₁ γ₂ k p q hm hq hple => ?_, fun γ₁ γ₂ k₁ k₂ p h1 h2 => ?_, fun γ₁ γ₂ p h1 h2 hp => ?_⟩
      · rcases (hmem_Dall γ₁ γ₂ k p).mp hm with ⟨h1, h2, hk, _, hall⟩
        exact (hmem_Dall γ₁ γ₂ k q).mpr ⟨h1, h2, hk, hq, fun k' q' hkq ⟨w, hw, hwq, hwq'⟩ =>
          hall k' q' hkq ⟨w, hw, pleIter_trans hwq hple, hwq'⟩⟩
      · rcases (hmem_Dall γ₁ γ₂ k₁ p).mp h1 with ⟨hγ₁, hγ₂, _, hp, hall1⟩
        rcases (hmem_Dall γ₁ γ₂ k₂ p).mp h2 with ⟨_, _, _, _, hall2⟩
        obtain ⟨k', q', hkq, w, hw, hwp, hwq'⟩ := hA_max_all γ₁ γ₂ p hγ₁ hγ₂ hp
        exact (hall1 k' q' hkq ⟨w, hw, hwp, hwq'⟩).symm.trans (hall2 k' q' hkq ⟨w, hw, hwp, hwq'⟩)
      · obtain ⟨k, q, hkq, w, hw, hwp, hwq⟩ := hA_max_all γ₁ γ₂ p h1 h2 hp
        have hsp := hAof_spec γ₁ γ₂ h1 h2
        have hk3 : k ∈ₘ natToM M 3 := (opairM_mem_prodM.mp (hsp.2.2.1 _ hkq)).1
        refine ⟨w, k, hw, hwp, hk3, (hmem_Dall γ₁ γ₂ k w).mpr ⟨h1, h2, hk3, hw, fun k' q' hkq' ⟨v, hv, hvw, hvq'⟩ => ?_⟩⟩
        set β := invE ⬝ₘ opairM γ₁ γ₂
        have hsβκ : succOrdM β ∈ₘ κ := succOrdM_mem_of_infCardinal hκ hsp.1
        have hrC : rAt (succOrdM β) ∈ₘ C_all := (mem_imageM hrAt_def).mpr ⟨succOrdM β, hsβκ, rfl⟩
        rcases hCall_cl _ hrC with ⟨α', Q', heq, hQ'⟩
        have hα'κ : α' ∈ₘ κ := by
          have hrP : opairM α' Q' ∈ₘ R.P := by dsimp only [rAt] at heq; rw [← heq]; exact hsp.2.1.1
          rcases (mem_prelimPoset_P hκ_inacc).mp hrP with ⟨a1, _, he, hlt, _⟩
          have ha : α' = a1 := (opairM_inj he).1; rwa [ha]
        have happ := plePrelim_app hQ' hQall_cl (heq ▸ hQall_ge _ hrC)
        have hP'eq : (iterPseq Q_all ⬝ₘ α') = (iterPseq (sndM (rAt (succOrdM β))) ⬝ₘ fstM (rAt (succOrdM β))) := by
          rw [heq, fstM_opairM, sndM_opairM]; exact happ.2.1 α' (mem_succOrdM.mpr (Or.inl rfl))
        have hv_res : restrictSet v α' ∈ₘ (iterPseq (sndM (rAt (succOrdM β))) ⬝ₘ fstM (rAt (succOrdM β))) := by
          rw [← hP'eq]; exact restrictSet_ord_mem_iter hQall_cl.1 (mem_succOrdM.mpr (Or.inr hα'κ)) (mem_succOrdM.mpr (Or.inl rfl)) (hκ.1.1.1 α' hα'κ) hv
        have hvpf := ((hQall_cl.1.2.2.2.2.2 κ (mem_succOrdM.mpr (Or.inl rfl)) v).mp hv).1
        have hple_res : ∀ x : M, x ∈ₘ (iterPseq (sndM (rAt (succOrdM β))) ⬝ₘ fstM (rAt (succOrdM β))) → pleIter v x → pleIter (restrictSet v α') x := fun x hx hpl => by
          have hxpf := ((hQ'.1.2.2.2.2.2 α' (mem_succOrdM.mpr (Or.inl rfl)) x).mp (by rwa [heq, fstM_opairM, sndM_opairM] at hx)).1
          have hdx := domM_sub_of_finPartFunsM hxpf
          exact ⟨fun a ha => by rw [domM_restrictSet hvpf]; exact mem_interM.mpr ⟨hpl.1 a ha, hdx a ha⟩,
            fun a ha => by rw [appM_restrictSet hvpf (hpl.1 a ha) (hdx a ha)]; exact hpl.2 a ha⟩
        have hqeq : q' = q := by
          by_contra hne
          exact hsp.2.2.2.2.1 k' q' k q hkq' hkq hne ⟨restrictSet v α', hv_res,
            hple_res q' (opairM_mem_prodM.mp (hsp.2.2.1 _ hkq')).2 hvq',
            hple_res q (opairM_mem_prodM.mp (hsp.2.2.1 _ hkq)).2 (pleIter_trans hvw hwq)⟩
        exact hsp.2.2.2.1 k' k q (hqeq ▸ hkq') hkq
    have hCfix_def : Def1 M (fun δ => fstM (rAt δ) = δ) := (DefFn1.comp hrAt_def defFn1_fstM).eq_self
    let C_fix := sepM κ hCfix_def
    have hCfix_club : IsClubM κ C_fix := by
      refine ⟨sepM_sub hCfix_def, fun α hα => ?_, fun γ hγ hγlim hcof => ?_⟩
      · let stepL : M → M := fun x => fstM (rAt x)
        have hstepL_def : DefFn1 M stepL := DefFn1.comp hrAt_def defFn1_fstM
        have hstepL_ran : ∀ x : M, x ∈ₘ κ → stepL x ∈ₘ κ ∧ x ⊆ₘ stepL x := fun x hx => by
          rcases (mem_prelimPoset_P hκ_inacc).mp (hInv_all x (isOrdinalM_mem hκ.1.1 hx) hx).1 with ⟨αx, Qx, heq, hαxκ, _⟩
          exact ⟨by dsimp only [stepL, rAt]; rw [heq, fstM_opairM]; exact hαxκ, hle_len x (isOrdinalM_mem hκ.1.1 hx) hx⟩
        let fStep : M → M := fun f =>
          if domM f = emptyM M then succOrdM α
          else if h : ∃ n : M, domM f = succOrdM n then stepL (f ⬝ₘ Classical.choose h) else emptyM M
        have hfStep_def : DefFn1 M fStep := by
          have c0 : Def1 M (fun f => domM f = emptyM M) := Def1.comp_fn defFn1_domM (Def1.eq_const (emptyM M))
          have cS : Def1 M (fun f => ∃ n : M, domM f = succOrdM n) :=
            Def1.ex_of_def2 ((Definable.ex ((defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
              (defFn1_succOrdM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))).iff_of_equiv fun xs =>
              ⟨fun ⟨d, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, rfl, h.symm⟩⟩)
          have hSv : Def2 M (fun f y => ∃ n : M, domM f = succOrdM n ∧ stepL (f ⬝ₘ n) = y) :=
            Def2.ex_of_def3 (((Definable.ex ((defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (defFn1_succOrdM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))).and
              (Definable.ex ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
                (hstepL_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1))))).iff_of_equiv fun xs =>
                ⟨fun ⟨⟨d, h1, h2⟩, ⟨v, h3, h4⟩⟩ => ⟨h1.trans h2.symm, by have h3' : (xs 0 ⬝ₘ xs 2) = v := h3; rw [h3']; exact h4⟩,
                 fun ⟨h1, h2⟩ => ⟨⟨domM (xs 0), rfl, h1.symm⟩, ⟨xs 0 ⬝ₘ xs 2, rfl, h2⟩⟩⟩)
          exact (((Def2.of_def1_left c0).and (DefFn1.const (succOrdM α))).or
            (((Def2.of_def1_left c0.not).and hSv).or
              ((Def2.of_def1_left (c0.not.and cS.not)).and (DefFn1.const (emptyM M))))).iff_of_equiv fun f y => by
            dsimp only [fStep]; by_cases h0 : domM f = emptyM M
            · rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
              exact ⟨fun h => h.elim (fun a => a.2) (fun b => b.elim (fun c => (c.1 h0).elim) (fun c => (c.1.1 h0).elim)),
                     fun h => Or.inl ⟨h0, h⟩⟩
            · by_cases hs : ∃ n : M, domM f = succOrdM n
              · rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, dite_eq_left_of_eq_true (eq_true hs)]
                constructor
                · rintro (⟨hb, _⟩ | ⟨_, n, hn, hy⟩ | ⟨⟨_, hns⟩, _⟩)
                  · exact (h0 hb).elim
                  · have heq : n = Classical.choose hs := by
                      have h := hn.symm.trans (Classical.choose_spec hs)
                      have hm1 : n ∈ₘ succOrdM (Classical.choose hs) := h ▸ mem_succOrdM.mpr (Or.inl rfl)
                      have hm2 : Classical.choose hs ∈ₘ succOrdM n := h.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
                      rcases mem_succOrdM.mp hm1 with rfl | hl1
                      · rfl
                      · rcases mem_succOrdM.mp hm2 with rfl | hl2
                        · rfl
                        · exact (mem_asymmM hl1 hl2).elim
                    rwa [heq] at hy
                  · exact (hns hs).elim
                · intro hy; exact Or.inr (Or.inl ⟨h0, Classical.choose hs, Classical.choose_spec hs, hy⟩)
              · rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, dite_eq_right_of_eq_false (eq_false hs)]
                exact ⟨fun h => h.elim (fun a => (h0 a.1).elim) (fun b => b.elim (fun ⟨_, n, hn, _⟩ => (hs ⟨n, hn⟩).elim) (fun c => c.2)),
                       fun h => Or.inr (Or.inr ⟨⟨h0, hs⟩, h⟩)⟩
        obtain ⟨it, _, hit_fn, hit_rec⟩ := transfinite_rec hfStep_def (omegaM M) omegaM_isOrdinal
        have hdom_it : ∀ n : M, n ∈ₘ omegaM M → domM (restrictM it n) = n := fun n hn => by
          have hrf := isFuncM_restrict hit_fn (omegaM_isOrdinal.1 n hn)
          exact extM fun x => by rw [mem_domM]; exact ⟨fun ⟨y, hxy⟩ => (opairM_mem_prodM.mp (hrf.1 _ hxy)).1, fun hx => ⟨_, opairM_appM_mem hrf hx⟩⟩
        have hit_0 : (it ⬝ₘ emptyM M) = succOrdM α := by
          rw [hit_rec (emptyM M) (natToM_mem_omegaM 0)]; dsimp only [fStep]
          have hd0 : domM (restrictM it (emptyM M)) = emptyM M := hdom_it (emptyM M) (natToM_mem_omegaM 0)
          rw [hd0]; exact ite_eq_left_iff.mpr fun h => (h rfl).elim
        have hit_succ : ∀ n : M, n ∈ₘ omegaM M → (it ⬝ₘ succOrdM n) = stepL (it ⬝ₘ n) := fun n hn => by
          rw [hit_rec (succOrdM n) (mem_omegaM_succ hn)]; dsimp only [fStep]
          have hne : succOrdM n ≠ emptyM M := fun h => notMem_emptyM n (h ▸ mem_succOrdM.mpr (Or.inl rfl))
          have hex : ∃ m : M, domM (restrictM it (succOrdM n)) = succOrdM m := ⟨n, hdom_it _ (mem_omegaM_succ hn)⟩
          have hch : Classical.choose hex = n := by
            have h := (hdom_it _ (mem_omegaM_succ hn)).symm.trans (Classical.choose_spec hex)
            have hm1 : n ∈ₘ succOrdM (Classical.choose hex) := by
              have h0 : n ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inl rfl)
              rwa [h] at h0
            have hm2 : Classical.choose hex ∈ₘ succOrdM n := by
              have h0 : Classical.choose hex ∈ₘ succOrdM (Classical.choose hex) := mem_succOrdM.mpr (Or.inl rfl)
              rwa [← h] at h0
            rcases mem_succOrdM.mp hm1 with he | hl1
            · exact he.symm
            · rcases mem_succOrdM.mp hm2 with he | hl2
              · exact he
              · exact (mem_asymmM hl1 hl2).elim
          have hne_d : domM (restrictM it (succOrdM n)) ≠ emptyM M := fun h => hne ((hdom_it _ (mem_omegaM_succ hn)).symm.trans h)
          rw [ite_eq_right_iff.mpr fun h => (hne_d h).elim,
              dite_eq_left_of_eq_true (eq_true hex), hch,
              appM_restrict hit_fn (omegaM_isOrdinal.1 _ (mem_omegaM_succ hn)) (mem_succOrdM.mpr (Or.inl rfl))]
        have hit_κ : ∀ n : M, n ∈ₘ omegaM M → (it ⬝ₘ n) ∈ₘ κ := by
          have hP' : Def1 M (fun n => (it ⬝ₘ n) ∈ₘ κ) := Def1.comp_fn (DefFn2.fix_left defFn2_appM it) (Def1.mem_const κ)
          exact omegaM_ind hP' (hit_0.symm ▸ succOrdM_mem_of_infCardinal hκ hα)
            fun n hn ih => (hit_succ n hn).symm ▸ (hstepL_ran _ ih).1
        have hit_inc : ∀ n : M, n ∈ₘ omegaM M → (it ⬝ₘ n) ⊆ₘ (it ⬝ₘ succOrdM n) := fun n hn =>
          (hit_succ n hn).symm ▸ (hstepL_ran _ (hit_κ n hn)).2
        let δ := sUnionM (ranM it)
        have hδ_ord : IsOrdinalM δ := isOrdinalM_sUnion fun a ha => by
          rcases mem_ranM.mp ha with ⟨n, hna⟩
          have hnω := (opairM_mem_prodM.mp (hit_fn.1 _ hna)).1
          exact isOrdinalM_mem hκ.1.1 (appM_eq_of_mem hit_fn hna ▸ hit_κ n hnω)
        have hδκ : δ ∈ₘ κ := by
          have hit_fnκ : IsFuncM it (omegaM M) κ :=
            ⟨fun q hq => by rcases mem_prodM.mp (hit_fn.1 q hq) with ⟨n, hn, v, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hn, (appM_eq_of_mem hit_fn hq).symm ▸ hit_κ n hn⟩,
             fun n hn => by obtain ⟨v, _, hnv, hu⟩ := hit_fn.2 n hn; exact ⟨v, (appM_eq_of_mem hit_fn hnv).symm ▸ hit_κ n hn, hnv, hu⟩⟩
          obtain ⟨γ, hγκ, hγbd⟩ := hκ_inacc.1.2 (omegaM M) it hωκ hit_fnκ
          have hsub : δ ⊆ₘ γ := fun x hx => by
            rcases mem_sUnionM.mp hx with ⟨a, ha, hxa⟩
            rcases mem_ranM.mp ha with ⟨n, hna⟩
            have hnω := (opairM_mem_prodM.mp (hit_fn.1 _ hna)).1
            exact (isOrdinalM_mem hκ.1.1 hγκ).1 a (appM_eq_of_mem hit_fn hna ▸ hγbd n hnω) x hxa
          rcases (ord_sub_iff hδ_ord (isOrdinalM_mem hκ.1.1 hγκ)).mp hsub with hl | he
          · exact hκ.1.1.1 γ hγκ _ hl
          · exact he ▸ hγκ
        have hα_lt_δ : α ∈ₘ δ := mem_sUnionM.mpr ⟨succOrdM α, mem_ranM.mpr ⟨emptyM M, hit_0 ▸ opairM_appM_mem hit_fn (natToM_mem_omegaM 0)⟩, mem_succOrdM.mpr (Or.inl rfl)⟩
        by_cases hδ_lim : IsLimitOrdM δ
        · refine ⟨δ, (mem_sepM hCfix_def).mpr ⟨hδκ, extM fun x => ?_⟩, hα_lt_δ⟩
          rw [(hInv_all δ hδ_ord hδκ).2.2.2.2 hδ_lim x]; constructor
          · rintro ⟨γ, hγδ, hxγ⟩
            rcases mem_sUnionM.mp hγδ with ⟨a, ha, hγa⟩
            rcases mem_ranM.mp ha with ⟨n, hna⟩
            have hnω := (opairM_mem_prodM.mp (hit_fn.1 _ hna)).1
            have haeq : a = (it ⬝ₘ n) := (appM_eq_of_mem hit_fn hna).symm
            rw [haeq] at hγa
            have hlt := ((hInv_all _ (isOrdinalM_mem hκ.1.1 (hit_κ n hnω)) (hit_κ n hnω)).2.2.1 γ hγa).2
            have hx_sn : x ∈ₘ (it ⬝ₘ succOrdM n) := by
              rw [hit_succ n hnω]; exact (isOrdinalM_mem hκ.1.1 (hstepL_ran _ (hit_κ n hnω)).1).1 _ hlt x hxγ
            exact mem_sUnionM.mpr ⟨it ⬝ₘ succOrdM n, mem_ranM.mpr ⟨succOrdM n, opairM_appM_mem hit_fn (mem_omegaM_succ hnω)⟩, hx_sn⟩
          · intro hxδ
            obtain ⟨γ, hγδ, hxγ⟩ := hδ_lim.2.2 x hxδ
            exact ⟨γ, hγδ, hle_len γ (isOrdinalM_mem hδ_ord hγδ) (hκ.1.1.1 δ hδκ γ hγδ) x hxγ⟩
        · have hstab : ∃ n : M, n ∈ₘ omegaM M ∧ stepL (it ⬝ₘ n) = (it ⬝ₘ n) := by
            by_contra hnone; push Not at hnone
            apply hδ_lim; refine ⟨hδ_ord, ⟨α, hα_lt_δ⟩, fun x hxδ => ?_⟩
            rcases mem_sUnionM.mp hxδ with ⟨a, ha, hxa⟩
            rcases mem_ranM.mp ha with ⟨n, hna⟩
            have hnω := (opairM_mem_prodM.mp (hit_fn.1 _ hna)).1
            have haeq : a = (it ⬝ₘ n) := (appM_eq_of_mem hit_fn hna).symm; rw [haeq] at hxa
            have hlt : (it ⬝ₘ n) ∈ₘ (it ⬝ₘ succOrdM n) := by
              rcases (ord_sub_iff (isOrdinalM_mem hκ.1.1 (hit_κ n hnω)) (isOrdinalM_mem hκ.1.1 (hit_κ _ (mem_omegaM_succ hnω)))).mp (hit_inc n hnω) with hl | he
              · exact hl
              · exact (hnone n hnω ((hit_succ n hnω).symm.trans he.symm)).elim
            exact ⟨it ⬝ₘ n, mem_sUnionM.mpr ⟨it ⬝ₘ succOrdM n, mem_ranM.mpr ⟨succOrdM n, opairM_appM_mem hit_fn (mem_omegaM_succ hnω)⟩, hlt⟩, hxa⟩
          obtain ⟨n, hnω, hst⟩ := hstab
          have hα_lt_n : α ∈ₘ (it ⬝ₘ n) := by
            have hP' : Def1 M (fun k => α ∈ₘ (it ⬝ₘ k)) := Def1.comp_fn (DefFn2.fix_left defFn2_appM it) (Def1.const_mem α)
            exact omegaM_ind hP' (hit_0.symm ▸ mem_succOrdM.mpr (Or.inl rfl)) (fun k hk ih => hit_inc k hk α ih) n hnω
          exact ⟨it ⬝ₘ n, (mem_sepM hCfix_def).mpr ⟨hit_κ n hnω, hst⟩, hα_lt_n⟩
      · refine (mem_sepM hCfix_def).mpr ⟨hγ, extM fun x => ?_⟩
        rw [(hInv_all γ hγlim.1 hγ).2.2.2.2 hγlim x]; constructor
        · rintro ⟨η, hηγ, hxη⟩
          obtain ⟨δ, hδC, hηδ, hδγ⟩ := hcof η hηγ
          have hδeq := ((mem_sepM hCfix_def).mp hδC).2
          have hlt := ((hInv_all δ (isOrdinalM_mem hγlim.1 hδγ) (hκ.1.1.1 γ hγ δ hδγ)).2.2.1 η hηδ).2
          rw [hδeq] at hlt
          exact hγlim.1.1 δ hδγ x ((isOrdinalM_mem hγlim.1 hδγ).1 _ hlt x hxη)
        · intro hxγ
          obtain ⟨η, hηγ, hxη⟩ := hγlim.2.2 x hxγ
          exact ⟨η, hηγ, hle_len η (isOrdinalM_mem hγlim.1 hηγ) (hκ.1.1.1 γ hγ η hηγ) x hxη⟩
    let opPairFn : M → M := fun t => invE ⬝ₘ opairM (t ⬝ₘ emptyM M) (t ⬝ₘ natToM M 1)
    have hopPair_def : DefFn1 M opPairFn :=
      DefFn1.comp (defFn1_comp_pair (DefFn2.fix_right defFn2_appM (emptyM M)) (DefFn2.fix_right defFn2_appM (natToM M 1)) defFn2_opairM)
        (DefFn2.fix_left defFn2_appM invE)
    have hopPair_ran : ∀ t : M, t ∈ₘ funsM (natToM M 2) κ → opPairFn t ∈ₘ κ := fun t ht => by
      have h02 : emptyM M ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
      have h12 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
      exact appM_mem hinvE_bij.1.1 (opairM_mem_prodM.mpr ⟨appM_mem (mem_funsM.mp ht) h02, appM_mem (mem_funsM.mp ht) h12⟩)
    let opPair := opairM (natToM M 2) (mkFuncM (funsM (natToM M 2) κ) hopPair_def)
    have hS1_ops : ∀ p : M, p ∈ₘ singM opPair → fstM p ∈ₘ omegaM M ∧ IsFuncM (sndM p) (funsM (fstM p) κ) κ := fun p hp => by
      rw [mem_singM.mp hp, fstM_opairM, sndM_opairM]; exact ⟨natToM_mem_omegaM 2, isFuncM_mkFuncM hopPair_def hopPair_ran⟩
    have hS1_lt : CardLtM (singM opPair) κ := by
      have h1 : CardEqM (singM opPair) (natToM M 1) :=
        ⟨mkFuncM (singM opPair) (DefFn1.const (emptyM M)),
          ⟨isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => mem_succOrdM.mpr (Or.inl rfl),
           fun _ ha _ hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩,
          fun y hy => ⟨opPair, mem_singM.mpr rfl,
            (appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => mem_succOrdM.mpr (Or.inl rfl)) (mem_singM.mpr rfl)).trans
              (by rcases mem_succOrdM.mp hy with rfl | h0; rfl; exact (notMem_emptyM y h0).elim)⟩⟩
      exact cardLtM_of_le_cardLtM hκ (cardLeM_of_cardEqM h1) (cardLtM_of_mem_cardinal hκ (hκ.2 _ (natToM_mem_omegaM 1)))
    have hαb_lt : fstM r_base ∈ₘ κ := by
      rcases (mem_prelimPoset_P hκ_inacc).mp hr_baseP with ⟨αb, Qb, rfl, hαbκ, _⟩; rwa [fstM_opairM]
    obtain ⟨C_pair, hCpair_club, hCpair_spec⟩ : ∃ C_pair : M, IsClubM κ C_pair ∧
        ∀ γ : M, γ ∈ₘ C_pair → fstM r_base ∈ₘ γ ∧
          ∀ p : M, p ∈ₘ singM opPair → ∀ t : M, t ∈ₘ funsM (fstM p) γ → (sndM p ⬝ₘ t) ∈ₘ γ :=
      ⟨_, closure_points_isClub hκ_inacc hS1_lt hS1_ops (fstM r_base) hαb_lt, fun γ hγ => ((mem_sepM _).mp hγ).2⟩
    have hC_inter : IsClubM κ (C_fix ∩ₘ C_pair) := by
      have h12U : (C_fix ∩ₘ C_pair) ∈ₘ U := inter_mem_U hκ hU.1 (club_mem_normal hκ hU hCfix_club) (club_mem_normal hκ hU hCpair_club)
      refine ⟨fun x hx => hCfix_club.1 x (mem_interM.mp hx).1, fun α hα => ?_, fun γ hγ hγlim hcof => mem_interM.mpr
        ⟨hCfix_club.2.2 γ hγ hγlim fun α hαγ => by obtain ⟨β, hβ, h1, h2⟩ := hcof α hαγ; exact ⟨β, (mem_interM.mp hβ).1, h1, h2⟩,
         hCpair_club.2.2 γ hγ hγlim fun α hαγ => by obtain ⟨β, hβ, h1, h2⟩ := hcof α hαγ; exact ⟨β, (mem_interM.mp hβ).2, h1, h2⟩⟩⟩
      obtain ⟨β, hβ⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 h12U (tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hα)))
      rcases mem_interM.mp hβ with ⟨hβ12, hβT⟩
      have hβκ := hCfix_club.1 β (mem_interM.mp hβ12).1
      refine ⟨β, hβ12, ?_⟩
      rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hα) (isOrdinalM_mem hκ.1.1 hβκ) with hlt | heq | hgt
      · exact hlt
      · exact ((mem_sdiffM.mp hβT).2 (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
      · exact ((mem_sdiffM.mp hβT).2 (mem_succOrdM.mpr (Or.inr hgt))).elim
    have hp₀_in_base : p₀ ∈ₘ (iterPseq (sndM r_base) ⬝ₘ fstM r_base) := by
      rcases (mem_prelimPoset_P hκ_inacc).mp (ple_mem_right R hbase_r0) with ⟨α₀, Q₀, hr₀eq, _, hQ₀⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp hr_baseP with ⟨αb, Qb, hrbeq, _, hQb⟩
      rw [hr₀eq, fstM_opairM, sndM_opairM] at hp₀_in_r₀
      rw [hrbeq, fstM_opairM, sndM_opairM]
      have happ := plePrelim_app hQ₀ hQb ((ple_prelimPoset_iff hκ_inacc).mp (hr₀eq ▸ hrbeq ▸ hbase_r0)).2.2
      rw [← happ.2.1 α₀ (mem_succOrdM.mpr (Or.inl rfl))] at hp₀_in_r₀
      rcases (ord_sub_iff hQ₀.1.1 hQb.1.1).mp happ.1 with hl | he
      · exact iter_sub_mono hQb.1 (mem_succOrdM.mpr (Or.inr hl)) (mem_succOrdM.mpr (Or.inl rfl)) happ.1 hp₀_in_r₀
      · exact he ▸ hp₀_in_r₀
    have hp₀_in_all : p₀ ∈ₘ P_all := by
      have hr0_eq : rAt (emptyM M) = r_base := by
        dsimp only [rAt]; rw [hseq_rec (emptyM M) (hκ.2 _ (natToM_mem_omegaM 0))]; dsimp only [recStep]
        rw [hdom_res (emptyM M) (hκ.2 _ (natToM_mem_omegaM 0))]; simp
      have hrbC : r_base ∈ₘ C_all := hr0_eq ▸ (mem_imageM hrAt_def).mpr ⟨emptyM M, hκ.2 _ (natToM_mem_omegaM 0), rfl⟩
      rcases (mem_prelimPoset_P hκ_inacc).mp hr_baseP with ⟨αb, Qb, hrbeq, hαbκ, hQb⟩
      have happ := plePrelim_app hQb hQall_cl (hrbeq ▸ hQall_ge _ hrbC)
      rw [hrbeq, fstM_opairM, sndM_opairM] at hp₀_in_base
      rw [← happ.2.1 αb (mem_succOrdM.mpr (Or.inl rfl))] at hp₀_in_base
      exact iter_sub_mono hQall_cl.1 (mem_succOrdM.mpr (Or.inr hαbκ)) (mem_succOrdM.mpr (Or.inl rfl)) (hκ.1.1.1 αb hαbκ) hp₀_in_base
    have hp₀_dom_b : domM p₀ ⊆ₘ fstM r_base := by
      rcases (mem_prelimPoset_P hκ_inacc).mp hr_baseP with ⟨αb, Qb, hrbeq, _, hQb⟩
      have hp' : p₀ ∈ₘ (iterPseq Qb ⬝ₘ αb) := by rw [hrbeq, fstM_opairM, sndM_opairM] at hp₀_in_base; exact hp₀_in_base
      rw [hrbeq, fstM_opairM]
      exact domM_sub_of_finPartFunsM ((hQb.1.2.2.2.2.2 αb (mem_succOrdM.mpr (Or.inl rfl)) p₀).mp hp').1
    obtain ⟨δ, data, hδC, _, hδ_lim, hsbD_eq, hSB_data, hH_sub, hpack, hN_card, hr_ge_p0⟩ :=
      claim26_sb_stage hκ hωκ hU hQall_cl hDall_spec hC_inter hαb_lt hp₀_in_all hp₀_dom_b
    have hδκ : δ ∈ₘ κ := hC_inter.1 δ hδC
    have hδ_fix : fstM (rAt δ) = δ := ((mem_sepM hCfix_def).mp (mem_interM.mp hδC).1).2
    have hδ_pair := (hCpair_spec δ (mem_interM.mp hδC).2).2
    rcases (mem_prelimPoset_P hκ_inacc).mp (hInv_all δ hδ_lim.1 hδκ).1 with ⟨αδ, Qδ, hrδ_eq, _, hQδ⟩
    have hαδ_eq : αδ = δ := by dsimp only [rAt] at hδ_fix; rw [hrδ_eq, fstM_opairM] at hδ_fix; exact hδ_fix
    rw [hαδ_eq] at hrδ_eq hQδ
    have hQδ_ge := plePrelim_app hQδ hQall_cl (hrδ_eq ▸ hQall_ge (rAt δ) ((mem_imageM hrAt_def).mpr ⟨δ, hδκ, rfl⟩))
    have hPδ_eq : (iterPseq Qδ ⬝ₘ δ) = (iterPseq Q_all ⬝ₘ δ) := (hQδ_ge.2.1 δ (mem_succOrdM.mpr (Or.inl rfl))).symm
    obtain ⟨hQstar_cl, hle_sb, he1_star, hd_star⟩ :=
      iter_extend_sb hQδ (hPδ_eq.symm ▸ hSB_data) hH_sub hpack hN_card
    set r_star := opairM (succOrdM δ) (iterExtendSB δ Qδ data)
    have hrstar_P : r_star ∈ₘ R.P :=
      (mem_prelimPoset_P hκ_inacc).mpr ⟨succOrdM δ, iterExtendSB δ Qδ data, rfl, succOrdM_mem_of_infCardinal hκ hδκ, hQstar_cl⟩
    have hrstar_rδ : ple R r_star (rAt δ) :=
      (ple_prelimPoset_iff hκ_inacc).mpr ⟨hrstar_P, (hInv_all δ hδ_lim.1 hδκ).1, by dsimp only [rAt]; rw [hrδ_eq]; exact hle_sb⟩
    have hrstar_base : ple R r_star r_base := R.trans _ _ _ hrstar_rδ (hInv_all δ hδ_lim.1 hδκ).2.1
    refine ⟨r_star, (mem_sepM hCatch_def).mpr ⟨hrstar_P, ⟨δ, ?_, ?_, ?_, ?_⟩⟩, hrstar_base⟩
    · dsimp only [r_star]; rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl)
    · dsimp only [r_star]; rw [sndM_opairM]; exact he1_star
    · dsimp only [r_star]; rw [sndM_opairM, hd_star]; exact hr_ge_p0
    · dsimp only [r_star]; rw [sndM_opairM, hd_star, hsbD_eq]
      intro γ₁ γ₂ k q hmem
      rcases mem_interM.mp hmem with ⟨hD1, hpr⟩
      have hγ₁δ : γ₁ ∈ₘ δ := (opairM_mem_prodM.mp (opairM_mem_prodM.mp hpr).1).1
      have hγ₂δ : γ₂ ∈ₘ δ := (opairM_mem_prodM.mp (opairM_mem_prodM.mp hpr).1).2
      have hβδ : (invE ⬝ₘ opairM γ₁ γ₂) ∈ₘ δ := by
        have h1ne0 : natToM M 1 ≠ emptyM M := fun h' => notMem_emptyM (emptyM M) (by have hm : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h'] at hm)
        let gFn : M → M := fun i => if i = emptyM M then γ₁ else γ₂
        have hg_def : DefFn1 M gFn :=
          (((Def2.of_def1_left (Def1.eq_const (emptyM M))).and (DefFn1.const γ₁)).or
            ((Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and (DefFn1.const γ₂))).iff_of_equiv fun i y => by
            dsimp only [gFn]; split_ifs with h0 <;> simp [h0]
        have hg_ran : ∀ i : M, i ∈ₘ natToM M 2 → gFn i ∈ₘ δ := fun i _ => by dsimp only [gFn]; split_ifs; exact hγ₁δ; exact hγ₂δ
        let t := mkFuncM (natToM M 2) hg_def
        have ht_fn : IsFuncM t (natToM M 2) δ := isFuncM_mkFuncM hg_def hg_ran
        have hcl := hδ_pair opPair (mem_singM.mpr rfl) t (by rw [fstM_opairM]; exact mem_funsM.mpr ht_fn)
        rw [sndM_opairM, appM_mkFuncM hopPair_def hopPair_ran (mem_funsM.mpr (isFuncM_cod_mono ht_fn (hκ.1.1.1 δ hδκ)))] at hcl
        dsimp only [opPairFn] at hcl
        have h02 : emptyM M ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
        have h12 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
        rw [appM_mkFuncM hg_def hg_ran h02, appM_mkFuncM hg_def hg_ran h12] at hcl
        dsimp only [gFn] at hcl; simpa [h1ne0] using hcl
      set β := invE ⬝ₘ opairM γ₁ γ₂
      have hsβδ : succOrdM β ∈ₘ δ := by
        obtain ⟨η, hηδ, hβη⟩ := hδ_lim.2.2 β hβδ
        have hsub := ord_succ_le_of_lt (isOrdinalM_mem hδ_lim.1 hβδ) (isOrdinalM_mem hδ_lim.1 hηδ) hβη
        rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hδ_lim.1 hβδ)) (isOrdinalM_mem hδ_lim.1 hηδ)).mp hsub with hl | he
        · exact hδ_lim.1.1 η hηδ _ hl
        · exact he ▸ hηδ
      have hsp := hAof_spec γ₁ γ₂ (hκ.1.1.1 δ hδκ γ₁ hγ₁δ) (hκ.1.1.1 δ hδκ γ₂ hγ₂δ)
      have hrδ_sβ := (hInv_all δ hδ_lim.1 hδκ).2.2.1 (succOrdM β) hsβδ
      have hPstar_δ : (iterPseq (iterExtendSB δ Qδ data) ⬝ₘ δ) = (iterPseq Qδ ⬝ₘ δ) :=
        (plePrelim_app hQδ hQstar_cl hle_sb).2.1 δ (mem_succOrdM.mpr (Or.inl rfl))
      rcases (mem_prelimPoset_P hκ_inacc).mp (hInv_all (succOrdM β) (isOrdinalM_succ (isOrdinalM_mem hδ_lim.1 hβδ)) (hκ.1.1.1 δ hδκ _ hsβδ)).1 with ⟨αs, Qs, hrs_eq, _, hQs⟩
      have hle_sδ := plePrelim_app hQs hQδ ((ple_prelimPoset_iff hκ_inacc).mp (hrδ_eq ▸ hrs_eq ▸ hrδ_sβ.1)).2.2
      have hαs_lt_δ : αs ∈ₘ δ := by rw [hrs_eq, hrδ_eq, fstM_opairM, fstM_opairM] at hrδ_sβ; exact hrδ_sβ.2
      have hPs_eq : (iterPseq Qδ ⬝ₘ αs) = (iterPseq Qs ⬝ₘ αs) := hle_sδ.2.1 αs (mem_succOrdM.mpr (Or.inl rfl))
      have hPs_sub_Pδ : (iterPseq Qs ⬝ₘ αs) ⊆ₘ (iterPseq Qδ ⬝ₘ δ) := fun x hx =>
        iter_sub_mono hQδ.1 (mem_succOrdM.mpr (Or.inr hαs_lt_δ)) (mem_succOrdM.mpr (Or.inl rfl)) (hδ_lim.1.1 αs hαs_lt_δ) (hPs_eq.symm ▸ hx)
      rw [hPstar_δ]
      refine ⟨Aof γ₁ γ₂, fun z hz => ?_, ?_, ?_, ?_⟩
      · rcases mem_prodM.mp (hsp.2.2.1 z hz) with ⟨a, ha, b, hb, rfl⟩
        dsimp only [rAt] at hb; rw [hrs_eq, fstM_opairM, sndM_opairM] at hb
        exact opairM_mem_prodM.mpr ⟨ha, hPs_sub_Pδ b hb⟩
      · intro u hu
        have hAsub_s : Aof γ₁ γ₂ ⊆ₘ prodM (natToM M 3) (iterPseq Qs ⬝ₘ αs) := by
          have h1 := hsp.2.2.1; dsimp only [rAt] at h1; rwa [hrs_eq, fstM_opairM, sndM_opairM] at h1
        have hAmax_s : ∀ u' : M, u' ∈ₘ (iterPseq Qs ⬝ₘ αs) →
            ∃ k' q' : M, opairM k' q' ∈ₘ Aof γ₁ γ₂ ∧ ∃ w : M, w ∈ₘ (iterPseq Qs ⬝ₘ αs) ∧ pleIter w u' ∧ pleIter w q' := by
          have h1 := hsp.2.2.2.2.2.1; dsimp only [rAt] at h1; rwa [hrs_eq, fstM_opairM, sndM_opairM] at h1
        exact max_antichain_lift hQδ.1 (mem_succOrdM.mpr (Or.inr hαs_lt_δ)) (mem_succOrdM.mpr (Or.inl rfl)) (hδ_lim.1.1 αs hαs_lt_δ)
          (by rw [hPs_eq]; exact hAsub_s) (by rw [hPs_eq]; exact hAmax_s) u hu
      · intro k' q' hkq' ⟨w, hwδ, hwq, hwq'⟩
        have hw_all : w ∈ₘ P_all := iter_sub_mono hQall_cl.1 (mem_succOrdM.mpr (Or.inr hδκ)) (mem_succOrdM.mpr (Or.inl rfl)) (hκ.1.1.1 δ hδκ) (hPδ_eq ▸ hwδ)
        exact ((hmem_Dall γ₁ γ₂ k q).mp hD1).2.2.2.2 k' q' hkq' ⟨w, hw_all, hwq, hwq'⟩
      · exact forces_le R (R.trans _ _ _ hrstar_rδ hrδ_sβ.1) hsp.2.2.2.2.2.2
  -- Step 4: By `hH.meets_denseBelow R`, extract `r_star ∈ H ∩ DenseCatch` and conclude!
  obtain ⟨r_star, hr_starH, hr_starD, _⟩ := hH.meets_denseBelow R hr₀H hDense_below
  obtain ⟨δ₀, hδ₀_len, he1_0, hr_ge_0, hD_0⟩ := ((mem_sepM hCatch_def).mp hr_starD).2
  rcases (mem_prelimPoset_P hκ_inacc).mp (hH.sub_P r_star hr_starH) with ⟨α_s, Q_s, rfl, hα_sκ, hQ_s⟩
  rw [fstM_opairM] at hδ₀_len; rw [sndM_opairM] at he1_0 hr_ge_0 hD_0
  have hδ₀κ : δ₀ ∈ₘ κ := hκ.1.1.1 α_s hα_sκ δ₀ hδ₀_len
  have hQ_s_M₁ := embedG_isCleanShelahIterM hκ_inacc hH hα_sκ hQ_s
  have hge_s := plePrelim_app hQ_s_M₁ hQκ (by rw [← embedG_opairM R hH]; exact hQκ_ge (opairM α_s Q_s) hr_starH)
  have hPQ_s : iterPseq (j Q_s) = j (iterPseq Q_s) := by
    conv_lhs => rw [hQ_s.2.2.2.2.2.2]; dsimp only [packIter, iterPseq, j]; rw [embedG_opairM R hH, fstM_opairM]
    rfl
  have hEQ_s : iterEseq (j Q_s) = j (iterEseq Q_s) := by
    conv_lhs => rw [hQ_s.2.2.2.2.2.2]; dsimp only [packIter, iterEseq, j]; rw [embedG_opairM R hH, embedG_opairM R hH, sndM_opairM, fstM_opairM]
    rfl
  have hDQ_s : iterDseq (j Q_s) = j (iterDseq Q_s) := by
    conv_lhs => rw [hQ_s.2.2.2.2.2.2]; dsimp only [packIter, iterDseq, j]; rw [embedG_opairM R hH, embedG_opairM R hH, sndM_opairM, sndM_opairM]
    rfl
  set data₀ := iterDseq Q_s ⬝ₘ δ₀
  have hdata_eq : (iterDseq Qκ ⬝ₘ j δ₀) = j data₀ := by
    rw [(hge_s.2.2 (j δ₀) ((embedG_mem_iff R hH).mpr hδ₀_len)).2, hDQ_s, ← embedG_appM_any hκ_inacc hH]
  have he1_M₁ : (iterEseq Qκ ⬝ₘ j δ₀) = natToM (ForcingExt R hH) 1 := by
    rw [(hge_s.2.2 (j δ₀) ((embedG_mem_iff R hH).mpr hδ₀_len)).1, hEQ_s, ← embedG_appM_any hκ_inacc hH, he1_0, embedG_natToM hκ_inacc hH 1]
  have hpk_data : j data₀ = packSBData (j (sbD data₀)) (j (sbE1 data₀)) (j (sbE2 data₀)) (j (sbTheta data₀)) (j (sbN data₀)) (j (sbH data₀)) (j (sbR data₀)) := by
    have hcl := hQ_s.2.2.2.2.2.1 δ₀ hδ₀_len he1_0
    conv_lhs => dsimp only [data₀]; rw [hcl.2.1]
    dsimp only [packSBData, j]; simp only [embedG_opairM R hH]
    rfl
  refine ⟨j δ₀, j data₀, (embedG_mem_iff R hH).mpr hδ₀κ, he1_M₁, hdata_eq, fun ξ' hξ' => ?_, fun γ₁' γ₂' k' q' hmem u hu hple => ?_⟩
  · rw [← embedG_succCardM_omegaM hκ_inacc hH, mem_embedG_iff R hH] at hξ'
    rcases hξ' with ⟨ξ, hξ, rfl⟩
    rw [hpk_data, sbR_pack, ← embedG_appM_any hκ_inacc hH, hp₀_eq, embedG_pleIter hκ_inacc hH]
    exact hr_ge_0 ξ hξ
  · rw [hpk_data, sbD_pack] at hmem
    rcases (embedG_opairM_mem_iff hκ_inacc hH).mp hmem with ⟨a, b, hab, ha, hb⟩
    have hSB₀ := hQ_s.1.2.2.2.2.1 δ₀ hδ₀_len he1_0
    rcases mem_prodM.mp (hSB₀.2.1.1 _ hab) with ⟨ab, habp, kp, hkpp, h_eq⟩
    rcases mem_prodM.mp habp with ⟨γ₁, _, γ₂, _, rfl⟩
    rcases mem_prodM.mp hkpp with ⟨k, _, q, _, rfl⟩
    rcases opairM_inj h_eq with ⟨rfl, rfl⟩
    rw [embedG_opairM R hH] at ha hb
    rcases opairM_inj ha with ⟨rfl, rfl⟩; rcases opairM_inj hb with ⟨rfl, rfl⟩
    obtain ⟨A, hAsub, hAmax, hAcol, hAF⟩ := hD_0 γ₁ γ₂ k q hab
    let tupA : Fin 4 → PName R := ![τE, ⟨checkM R γ₁, isPName_checkM R γ₁⟩, ⟨checkM R γ₂, isPName_checkM R γ₂⟩, ⟨checkM R A, isPName_checkM R A⟩]
    have hvecA : (fun i : Fin 4 => mkExt R hH (tupA i)) = ![E_M₁, j γ₁, j γ₂, j A] := by
      funext i; refine Fin.cases hτE_eq (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
    have hvalA : (fun i : Fin 4 => (tupA i).1) = ![τE.1, checkM R γ₁, checkM R γ₂, checkM R A] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
    have hA_in_E : ∀ kq : ForcingExt R hH, kq ∈ₘ j A → opairM (opairM (j γ₁) (j γ₂)) kq ∈ₘ E_M₁ := by
      have hreal := (truth_lemma R hH allColorMemF tupA).mpr ⟨opairM α_s Q_s, hr_starH, hvalA.symm ▸ hAF⟩
      rw [hvecA, realize_allColorMemF] at hreal; exact hreal
    have hPδ_eq_M₁ : (iterPseq Qκ ⬝ₘ j δ₀) = j (iterPseq Q_s ⬝ₘ δ₀) := by
      rw [hge_s.2.1 (j δ₀) (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff R hH).mpr hδ₀_len))), hPQ_s, ← embedG_appM_any hκ_inacc hH]
    have hA_sub_M₁ : j A ⊆ₘ prodM (natToM (ForcingExt R hH) 3) (iterPseq Qκ ⬝ₘ j δ₀) := by
      rw [hPδ_eq_M₁, ← embedG_natToM hκ_inacc hH 3, ← embedG_prodM R hH]; exact (embedG_subM R hH).mpr hAsub
    have hA_max_M₁ : ∀ u' : ForcingExt R hH, u' ∈ₘ (iterPseq Qκ ⬝ₘ j δ₀) →
        ∃ k' q' : ForcingExt R hH, opairM k' q' ∈ₘ j A ∧
          ∃ w' : ForcingExt R hH, w' ∈ₘ (iterPseq Qκ ⬝ₘ j δ₀) ∧ pleIter w' u' ∧ pleIter w' q' := fun u' hu' => by
      rw [hPδ_eq_M₁] at hu' ⊢
      rcases (mem_embedG_iff R hH u' _).mp hu' with ⟨u₀, hu₀, rfl⟩
      obtain ⟨k', q', hkq', w₀, hw₀, hwu, hwq⟩ := hAmax u₀ hu₀
      exact ⟨j k', j q', (embedG_opairM R hH k' q') ▸ (embedG_mem_iff R hH).mpr hkq',
        j w₀, (embedG_mem_iff R hH).mpr hw₀, (embedG_pleIter hκ_inacc hH).mpr hwu, (embedG_pleIter hκ_inacc hH).mpr hwq⟩
    obtain ⟨k', q', hkq', w, hwPκ, hwu, hwq'⟩ :=
      max_antichain_lift hQκ.1 (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff R hH).mpr hδ₀κ)))
        (mem_succOrdM.mpr (Or.inl rfl)) ((embedG_subM R hH).mpr (hκ.1.1.1 δ₀ hδ₀κ)) hA_sub_M₁ hA_max_M₁ u hu
    have hk'eq : k' = j k := by
      rcases (embedG_opairM_mem_iff hκ_inacc hH).mp hkq' with ⟨k₀', q₀', hkq₀', rfl, rfl⟩
      have hwres : restrictSet w (j δ₀) ∈ₘ j (iterPseq Q_s ⬝ₘ δ₀) := by
        rw [← hPδ_eq_M₁]
        exact restrictSet_ord_mem_iter hQκ.1 (mem_succOrdM.mpr (Or.inr ((embedG_mem_iff R hH).mpr hδ₀κ)))
          (mem_succOrdM.mpr (Or.inl rfl)) ((embedG_subM R hH).mpr (hκ.1.1.1 δ₀ hδ₀κ)) hwPκ
      rcases (mem_embedG_iff R hH _ _).mp hwres with ⟨w₀, hw₀δ, hweq⟩
      have hwpf := ((hQκ.1.2.2.2.2.2 (j κ) (mem_succOrdM.mpr (Or.inl rfl)) w).mp hwPκ).1
      have hple_res : ∀ x : M, x ∈ₘ (iterPseq Q_s ⬝ₘ δ₀) → pleIter w (j x) → pleIter w₀ x := fun x hx hpl => by
        refine (embedG_pleIter hκ_inacc hH).mp ?_
        rw [← hweq]
        have hxpf := ((hQ_s.1.2.2.2.2.2 δ₀ (mem_succOrdM.mpr (Or.inr hδ₀_len)) x).mp hx).1
        have hdx : domM (j x) ⊆ₘ j δ₀ := by rw [← embedG_domM hκ_inacc hH]; exact (embedG_subM R hH).mpr (domM_sub_of_finPartFunsM hxpf)
        exact ⟨fun a ha => by rw [domM_restrictSet hwpf]; exact mem_interM.mpr ⟨hpl.1 a ha, hdx a ha⟩,
          fun a ha => by rw [appM_restrictSet hwpf (hpl.1 a ha) (hdx a ha)]; exact hpl.2 a ha⟩
      exact congrArg j (hAcol k₀' q₀' hkq₀' ⟨w₀, hw₀δ,
        hple_res q (opairM_mem_prodM.mp (opairM_mem_prodM.mp (hSB₀.2.1.1 _ hab)).2).2 (pleIter_trans hwu hple),
        hple_res q₀' (opairM_mem_prodM.mp (hAsub _ hkq₀')).2 hwq'⟩)
    refine ⟨w, hwPκ, hwu, ?_⟩
    dsimp only [j] at hk'eq; rw [← hk'eq]
    exact hE.2.1 (j γ₁) (j γ₂) k' q' w (hA_in_E (opairM k' q') hkq') hwPκ hwq'

end CatchColor

end Shelah88

end Erdos474

