/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.HomogModel

/-!
# Prikry–Levy Ground-Model Transfer Bridge (`PrikryBridge`)

This module connects the Prikry forcing `ℙ₁ := prikryPoset hκ hωκ hU` over a countable
model `M ⊨ ZFC` (with measurable cardinal `κ` and normal ultrafilter `U`) to the
ground-model recursion `koepke_ground_recursion` and the Levy-product homogeneity theorem
`pStar_forces_homogForSeq` in `M₁ := ForcingExt ℙ₁ hG₁`:

1. **Formula embedding (`embedBF` / `embedFormula`)**: embeds any `L_ZFC.Formula (Fin (k + 3))`
   extracted from `def3_forces_appCheck ℙ₂ fdot` into `L_ZFC.BoundedFormula Empty m` at arbitrary
   slot indices, yielding the modular transfer formula `koepkeGoodF` and decision-membership
   formula `decMemF`.
2. **Ground-model base forcing (`levyBasePoset`)**: for any stem `s ∈ₘ finSubM (inaccGtM κ)`
   of size `d := cardM s` with `d_lam := baseLam s`, constructs the `ω₁`-closed forcing
   `levyBasePoset` of cardinality `< d_lam` and proves `prikry_embedG_succCardM` and
   `prikry_embedG_isLevyCond`.
3. **Dense-below-`p₁` ground witness construction (`prikry_build_koepke_witness`)**: given
   `p₁` forcing `koepkeGoodF`, extends any `opairM s A ≤ p₁` to `opairM s A_lim ≤ opairM s A`
   by combining `prikry_pure_ext_decide_all_stems`, `koepke_qTail_stabilize`,
   `koepke_ground_recursion`, and `lim_mem_normal`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Embedding `L_ZFC.Formula` into `L_ZFC.BoundedFormula Empty m` -/

/-- Lift a variable map `g : α ⊕ Fin l → Fin m` under a binder to `α ⊕ Fin (l + 1) → Fin (m + 1)`. -/
def liftSum {α : Type*} {l m : ℕ} (g : α ⊕ Fin l → Fin m) : α ⊕ Fin (l + 1) → Fin (m + 1)
  | .inl a => (g (.inl a)).castSucc
  | .inr i => Fin.lastCases (Fin.last m) (fun j => (g (.inr j)).castSucc) i

/-- Relabel free/bound variables of a term via `g : α ⊕ Fin l → Fin m`. -/
def embedTerm {α : Type*} {l m : ℕ} (g : α ⊕ Fin l → Fin m) :
    L_ZFC.Term (α ⊕ Fin l) → L_ZFC.Term (Empty ⊕ Fin m)
  | .var s => .var (.inr (g s))
  | .func f _ => f.elim

/-- Embed any bounded formula with free variables `α` via `g : α ⊕ Fin l → Fin m`. -/
def embedBF {α : Type*} : {l m : ℕ} → (α ⊕ Fin l → Fin m) →
    L_ZFC.BoundedFormula α l → L_ZFC.BoundedFormula Empty m
  | _, _, _, .falsum => .falsum
  | _, _, g, .equal t₁ t₂ => .equal (embedTerm g t₁) (embedTerm g t₂)
  | _, _, g, .rel R ts => .rel R (fun i => embedTerm g (ts i))
  | _, _, g, .imp φ ψ => .imp (embedBF g φ) (embedBF g ψ)
  | _, _, g, .all φ => .all (embedBF (liftSum g) φ)

/-- Embed an `L_ZFC.Formula α` (`l = 0`) into `L_ZFC.BoundedFormula Empty m`. -/
def embedFormula {α : Type*} {m : ℕ} (g : α → Fin m) (φ : L_ZFC.Formula α) :
    L_ZFC.BoundedFormula Empty m :=
  embedBF (Sum.elim g Fin.elim0) φ

omit hM in
lemma realize_embedTerm {α : Type*} {l m : ℕ} (g : α ⊕ Fin l → Fin m)
    (t : L_ZFC.Term (α ⊕ Fin l)) (v : Fin m → M) :
    (embedTerm g t).realize (Sum.elim Empty.elim v) =
      t.realize (Sum.elim (fun a => v (g (.inl a))) (fun i => v (g (.inr i)))) := by
  cases t with
  | var s => cases s <;> rfl
  | func f _ => exact f.elim

omit hM in
lemma realize_embedBF {α : Type*} {l : ℕ} (φ : L_ZFC.BoundedFormula α l) :
    ∀ {m : ℕ} (g : α ⊕ Fin l → Fin m) (v : Fin m → M),
      (embedBF g φ).Realize Empty.elim v ↔
        φ.Realize (fun a => v (g (.inl a))) (fun i => v (g (.inr i))) := by
  induction φ with
  | falsum => intro m g v; rfl
  | equal t₁ t₂ => intro m g v; simp only [embedBF, BoundedFormula.Realize, realize_embedTerm]
  | rel R ts => intro m g v; simp only [embedBF, BoundedFormula.Realize, realize_embedTerm]
  | imp φ ψ ihφ ihψ => intro m g v; simp only [embedBF, BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih =>
    intro m g v
    simp only [embedBF, BoundedFormula.realize_all]
    refine forall_congr' fun a => (ih (liftSum g) (Fin.snoc v a)).trans ?_
    have h1 : (fun x => (Fin.snoc v a : Fin (m + 1) → M) (liftSum g (.inl x))) = fun x => v (g (.inl x)) := by
      funext x; simp [liftSum, Fin.snoc_castSucc]
    have h2 : (fun i => (Fin.snoc v a : Fin (m + 1) → M) (liftSum g (.inr i))) =
        Fin.snoc (fun i => v (g (.inr i))) a := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [liftSum, Fin.snoc_last]
      | cast j => simp [liftSum, Fin.snoc_castSucc]
    rw [h1, h2]

omit hM in
lemma realize_embedFormula {α : Type*} {m : ℕ} (g : α → Fin m)
    (φ : L_ZFC.Formula α) (v : Fin m → M) :
    (embedFormula g φ).Realize Empty.elim v ↔ φ.Realize (v ∘ g) := by
  have h1 := realize_embedBF (M := M) φ (Sum.elim g Fin.elim0) v
  have h0 : (fun i : Fin 0 => v (Sum.elim g Fin.elim0 (.inr i))) = default := by funext i; exact i.elim0
  exact h1.trans (by rw [Formula.Realize, h0]; rfl)

/-- Relabel bound variables of an `Empty`-free bounded formula via `g : Fin m → Fin m'`. -/
def relabelEmpty {m m' : ℕ} (g : Fin m → Fin m') (φ : L_ZFC.BoundedFormula Empty m) :
    L_ZFC.BoundedFormula Empty m' :=
  embedBF (Sum.elim Empty.elim g) φ

omit hM in
lemma realize_relabelEmpty {m m' : ℕ} (g : Fin m → Fin m')
    (φ : L_ZFC.BoundedFormula Empty m) (v : Fin m' → M) :
    (relabelEmpty g φ).Realize Empty.elim v ↔ φ.Realize Empty.elim (v ∘ g) := by
  have h1 := realize_embedBF (M := M) φ (Sum.elim Empty.elim g) v
  have he : (fun e : Empty => v (Sum.elim Empty.elim g (.inl e))) = Empty.elim := by funext e; exact e.elim
  exact h1.trans (by rw [he]; rfl)

/-! ### 2. Modular First-Order Transfer Formulas (`koepkeGoodF`, `decMemF`) -/

/-- `isLamF i κ_seq ω ω₁ scFn lam`: expresses `lam = levyLam κ_seq i` using `ω₁` and `scFn`. -/
def isLamF {n : ℕ} (i κ_seq ω ω₁ scFn lam : Fin n) : L_ZFC.BoundedFormula Empty n :=
  (emptyF i ⊓ eqF lam ω₁) ⊔
  bexF ω (isSuccOrdF i.castSucc (Fin.last n) ⊓
    ∃' (memOpairF κ_seq.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)) ⊓
        memOpairF scFn.castSucc.castSucc (Fin.last (n + 1)) lam.castSucc.castSucc))

lemma realize_isLamF {n : ℕ} (i κ_seq ω ω₁ scFn lam : Fin n) (xs : Fin n → M) :
    (isLamF i κ_seq ω ω₁ scFn lam).Realize Empty.elim xs ↔
      ((∀ z : M, ¬ z ∈ₘ xs i) ∧ xs lam = xs ω₁) ∨
      (∃ j : M, j ∈ₘ xs ω ∧ (∀ z : M, z ∈ₘ xs i ↔ z ∈ₘ j ∨ z = j) ∧
        ∃ kj : M, opairM j kj ∈ₘ xs κ_seq ∧ opairM kj (xs lam) ∈ₘ xs scFn) := by
  simp only [isLamF, BoundedFormula.realize_sup, BoundedFormula.realize_inf, realize_emptyF,
    realize_eqF, realize_bexF, realize_isSuccOrdF, BoundedFormula.realize_ex, realize_memOpairF_iff,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- `isLevyCondF lam kap c`: characterizes `IsLevyCond lam kap c` when `lam` is an infinite cardinal
and `kap` is an ordinal. -/
def isLevyCondF {n : ℕ} (lam kap c : Fin n) : L_ZFC.BoundedFormula Empty n :=
  -- (1) Every `p ∈ c` has the form `⟨⟨α, β⟩, v⟩` with `α ∈ kap`, `β ∈ lam`, `(α = ∅ ∧ v = ∅) ∨ v ∈ α`
  ballF c (bexF kap.castSucc (bexF lam.castSucc.castSucc (∃' (
    ((emptyF (Fin.last (n + 1)).castSucc.castSucc ⊓ emptyF (Fin.last (n + 3))) ⊔
     memF (Fin.last (n + 3)) (Fin.last (n + 1)).castSucc.castSucc) ⊓
    ∃' (opairF (Fin.last (n + 4)) (Fin.last (n + 1)).castSucc.castSucc.castSucc
           (Fin.last (n + 2)).castSucc.castSucc ⊓
         opairF (Fin.last n).castSucc.castSucc.castSucc.castSucc (Fin.last (n + 4))
           (Fin.last (n + 3)).castSucc))))) ⊓
  -- (2) `c` is single-valued
  ∀' (∀' (∀' ((memOpairF c.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc ⊓
               memOpairF c.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))) ⟹
               eqF (Fin.last (n + 1)).castSucc (Fin.last (n + 2))))) ⊓
  -- (3) `∃ μ ∈ lam, ∃ g, IsFuncM g μ c ∧ ∀ p ∈ c, ∃ ξ ∈ μ, ⟨ξ, p⟩ ∈ g`
  bexF lam (∃' (isFuncF (Fin.last (n + 1)) (Fin.last n).castSucc c.castSucc.castSucc ⊓
    ballF c.castSucc.castSucc (bexF (Fin.last n).castSucc.castSucc
      (memOpairF (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc))))

lemma realize_isLevyCondF {n : ℕ} (lam kap c : Fin n) (xs : Fin n → M) :
    (isLevyCondF lam kap c).Realize Empty.elim xs ↔
      (∀ p : M, p ∈ₘ xs c → ∃ α : M, α ∈ₘ xs kap ∧ ∃ β : M, β ∈ₘ xs lam ∧
        ∃ v : M, (((∀ z : M, ¬ z ∈ₘ α) ∧ (∀ z : M, ¬ z ∈ₘ v)) ∨ v ∈ₘ α) ∧
          p = opairM (opairM α β) v) ∧
      (∀ a v₁ v₂ : M, opairM a v₁ ∈ₘ xs c → opairM a v₂ ∈ₘ xs c → v₁ = v₂) ∧
      (∃ μ : M, μ ∈ₘ xs lam ∧ ∃ g : M, IsFuncM g μ (xs c) ∧
        ∀ p : M, p ∈ₘ xs c → ∃ ξ : M, ξ ∈ₘ μ ∧ opairM ξ p ∈ₘ g) := by
  dsimp only [isLevyCondF]
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf]
  have h1 : (ballF c (bexF kap.castSucc (bexF lam.castSucc.castSucc (∃' (
      ((emptyF (Fin.last (n + 1)).castSucc.castSucc ⊓ emptyF (Fin.last (n + 3))) ⊔
       memF (Fin.last (n + 3)) (Fin.last (n + 1)).castSucc.castSucc) ⊓
      ∃' (opairF (Fin.last (n + 4)) (Fin.last (n + 1)).castSucc.castSucc.castSucc
             (Fin.last (n + 2)).castSucc.castSucc ⊓
           opairF (Fin.last n).castSucc.castSucc.castSucc.castSucc (Fin.last (n + 4))
             (Fin.last (n + 3)).castSucc)))))).Realize Empty.elim xs ↔
      (∀ p : M, p ∈ₘ xs c → ∃ α : M, α ∈ₘ xs kap ∧ ∃ β : M, β ∈ₘ xs lam ∧
        ∃ v : M, (((∀ z : M, ¬ z ∈ₘ α) ∧ (∀ z : M, ¬ z ∈ₘ v)) ∨ v ∈ₘ α) ∧
          p = opairM (opairM α β) v) := by
    simp only [realize_ballF, realize_bexF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, realize_emptyF, realize_memF, realize_opairF_iff,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine forall_congr' fun p => imp_congr_right fun _ =>
      exists_congr fun α => and_congr_right fun _ =>
      exists_congr fun β => and_congr_right fun _ =>
      exists_congr fun v => and_congr_right fun _ => ?_
    exact ⟨fun ⟨ab, hab, hp⟩ => hab ▸ hp, fun hp => ⟨opairM α β, rfl, hp⟩⟩
  have h2 : (∀' (∀' (∀' ((memOpairF c.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc ⊓
                 memOpairF c.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))) ⟹
                 eqF (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))).Realize Empty.elim xs ↔
      (∀ a v₁ v₂ : M, opairM a v₁ ∈ₘ xs c → opairM a v₂ ∈ₘ xs c → v₁ = v₂) := by
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_memOpairF_iff, realize_eqF, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun h a v₁ v₂ h1 h2 => h a v₁ v₂ ⟨h1, h2⟩, fun h a v₁ v₂ ⟨h1, h2⟩ => h a v₁ v₂ h1 h2⟩
  have h3 : (bexF lam (∃' (isFuncF (Fin.last (n + 1)) (Fin.last n).castSucc c.castSucc.castSucc ⊓
      ballF c.castSucc.castSucc (bexF (Fin.last n).castSucc.castSucc
        (memOpairF (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc))))).Realize
        Empty.elim xs ↔
      (∃ μ : M, μ ∈ₘ xs lam ∧ ∃ g : M, IsFuncM g μ (xs c) ∧
        ∀ p : M, p ∈ₘ xs c → ∃ ξ : M, ξ ∈ₘ μ ∧ opairM ξ p ∈ₘ g) := by
    simp only [realize_bexF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_isFuncF_iff, realize_ballF, realize_memOpairF_iff, Fin.snoc_last, Fin.snoc_castSucc]
  rw [h1, h2, h3]; tauto

lemma isLevyCond_iff_realize {lam kap c : M} (hlam : IsInfCardinalM lam) (hkap : IsOrdinalM kap) :
    IsLevyCond lam kap c ↔
      (∀ p : M, p ∈ₘ c → ∃ α : M, α ∈ₘ kap ∧ ∃ β : M, β ∈ₘ lam ∧
        ∃ v : M, (((∀ z : M, ¬ z ∈ₘ α) ∧ (∀ z : M, ¬ z ∈ₘ v)) ∨ v ∈ₘ α) ∧
          p = opairM (opairM α β) v) ∧
      (∀ a v₁ v₂ : M, opairM a v₁ ∈ₘ c → opairM a v₂ ∈ₘ c → v₁ = v₂) ∧
      (∃ μ : M, μ ∈ₘ lam ∧ ∃ g : M, IsFuncM g μ c ∧
        ∀ p : M, p ∈ₘ c → ∃ ξ : M, ξ ∈ₘ μ ∧ opairM ξ p ∈ₘ g) := by
  constructor
  · rintro ⟨hfn, hdom_sub, hlt_lam, hlt_val⟩
    refine ⟨fun p hp => ?_, fun a v₁ v₂ h1 h2 => (appM_eq_of_mem hfn h1).symm.trans (appM_eq_of_mem hfn h2), ?_⟩
    · rcases mem_prodM.mp (hfn.1 p hp) with ⟨a, ha_dom, v, _, rfl⟩
      rcases mem_prodM.mp (hdom_sub a ha_dom) with ⟨α, hα, β, hβ, rfl⟩
      have hv_eq : (c ⬝ₘ opairM α β) = v := appM_eq_of_mem hfn hp
      refine ⟨α, hα, β, hβ, v, ?_, rfl⟩
      rcases hlt_val α β ha_dom with ⟨rfl, hv0⟩ | ⟨_, hvα⟩
      · exact Or.inl ⟨notMem_emptyM, (hv_eq.symm.trans hv0) ▸ notMem_emptyM⟩
      · exact Or.inr (hv_eq ▸ hvα)
    · let mkPair : M → M := fun a => opairM a (c ⬝ₘ a)
      have hmkPair_def : DefFn1 M mkPair :=
        (def_let1 (DefFn2.fix_left defFn2_appM c) 0
          (def_let2 defFn2_opairM 0 2 (Definable.reindex (g := ![3, 1]) Def2.eq))).iff_of_equiv fun xs => by
          simp [Fin.snoc, mkPair]
      have hcd : CardLeM c (domM c) :=
        cardLeM_imageM hmkPair_def fun p => by
          constructor
          · intro hp
            rcases mem_prodM.mp (hfn.1 p hp) with ⟨a, ha, v, _, rfl⟩
            exact ⟨a, ha, by dsimp only [mkPair]; rw [appM_eq_of_mem hfn hp]⟩
          · rintro ⟨a, ha, rfl⟩
            exact opairM_appM_mem hfn ha
      have hclt : CardLtM c lam :=
        ⟨cardLeM_trans hcd hlt_lam.1, fun heq =>
          hlt_lam.2 (cardLeM_antisymm hlt_lam.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) hcd))⟩
      have hμ_lt : cardM c ∈ₘ lam := by
        have := cardM_lt_iff.mpr hclt; rwa [cardM_eq_self hlam.1] at this
      obtain ⟨g, hgbij⟩ := cardM_cardEq c
      exact ⟨cardM c, hμ_lt, g, hgbij.1.1, fun p hp =>
        let ⟨ξ, hξ, hgξ⟩ := hgbij.2 p hp; ⟨ξ, hξ, hgξ ▸ opairM_appM_mem hgbij.1.1 hξ⟩⟩
  · rintro ⟨hmem, huniq, μ, hμ_lam, g, hg_fn, hg_surj⟩
    have hdom_sub : domM c ⊆ₘ (kap ×ₘ lam) := fun a ha => by
      rcases mem_domM.mp ha with ⟨v, hv⟩
      obtain ⟨α, hα, β, hβ, v', _, heq⟩ := hmem _ hv
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      exact opairM_mem_prodM.mpr ⟨hα, hβ⟩
    have hv_kap : ∀ α v : M, α ∈ₘ kap → (((∀ z : M, ¬ z ∈ₘ α) ∧ (∀ z : M, ¬ z ∈ₘ v)) ∨ v ∈ₘ α) → v ∈ₘ kap := by
      intro α v hα hv
      rcases hv with ⟨hα0, hv0⟩ | hvα
      · have he1 : α = emptyM M := eq_emptyM_iff.mpr hα0
        have he2 : v = emptyM M := eq_emptyM_iff.mpr hv0
        rwa [he2, ← he1]
      · exact hkap.1 α hα v hvα
    have hfn : IsFuncM c (domM c) kap := by
      refine ⟨fun p hp => ?_, fun a ha => ?_⟩
      · obtain ⟨α, hα, β, hβ, v, hvα, rfl⟩ := hmem p hp
        exact opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨v, hp⟩, hv_kap α v hα hvα⟩
      · rcases mem_domM.mp ha with ⟨v, hv⟩
        obtain ⟨α, hα, _, _, v', hv'α, heq⟩ := hmem _ hv
        obtain ⟨_, hv_eq⟩ := opairM_inj heq
        subst hv_eq
        exact ⟨v, hv_kap α v hα hv'α, hv, fun v₂ hv₂ => huniq a v₂ v hv₂ hv⟩
    have hlt_val : ∀ α β : M, opairM α β ∈ₘ domM c →
        (α = emptyM M ∧ (c ⬝ₘ opairM α β) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (c ⬝ₘ opairM α β) ∈ₘ α) := fun α β hab => by
      have hp := opairM_appM_mem hfn hab
      obtain ⟨α', hα', β', _, v', hv'α', heq⟩ := hmem _ hp
      obtain ⟨heq1, heq2⟩ := opairM_inj heq
      obtain ⟨rfl, rfl⟩ := opairM_inj heq1
      rw [heq2]
      rcases hv'α' with ⟨hα0, hv0⟩ | hvα
      · exact Or.inl ⟨eq_emptyM_iff.mpr hα0, eq_emptyM_iff.mpr hv0⟩
      · refine Or.inr ⟨?_, hvα⟩
        rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem hkap hα') with h | h | h
        · exact h
        · exact (notMem_emptyM v' (h ▸ hvα)).elim
        · exact (notMem_emptyM α h).elim
    have hle_c : CardLeM (domM c) c :=
      cardLeM_imageM defFn1_fstM fun a => by
        rw [mem_domM]
        exact ⟨fun ⟨v, hv⟩ => ⟨opairM a v, hv, fstM_opairM a v⟩,
               fun ⟨p, hp, hpa⟩ => by
                 obtain ⟨α, _, β, _, v, _, rfl⟩ := hmem p hp
                 rw [fstM_opairM] at hpa; exact ⟨v, hpa ▸ hp⟩⟩
    have hc_le_μ : CardLeM c μ :=
      cardLeM_of_surj hg_fn fun p hp =>
        let ⟨ξ, hξ, hξp⟩ := hg_surj p hp; ⟨ξ, hξ, appM_eq_of_mem hg_fn hξp⟩
    have hμ_lt_lam : CardLtM μ lam := cardLtM_of_mem_cardinal hlam hμ_lam
    have hle_μ : CardLeM (domM c) μ := cardLeM_trans hle_c hc_le_μ
    have hlt_lam : CardLtM (domM c) lam :=
      ⟨cardLeM_trans hle_μ hμ_lt_lam.1, fun heq =>
        hμ_lt_lam.2 (cardLeM_antisymm hμ_lt_lam.1 (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) hle_μ))⟩
    exact ⟨hfn, hdom_sub, hlt_lam, hlt_val⟩

/-! ### 3. The 5 Transfer Clauses of `koepkeGoodF` -/

/-- Clause 1 (`prikrySeqCharF`): `0=G_set, 1=κ_seq, 2=ω`.
`κ_seq` is a strictly increasing function on `ω` whose range is `⋃ { fstM p | p ∈ G_set }`. -/
def prikrySeqCharF : L_ZFC.BoundedFormula Empty 3 :=
  -- `κ_seq` is a function with domain `ω`
  ballF 1 (bexF 2 (∃' (opairF 3 4 5))) ⊓
  ballF 2 (∃' (memOpairF 1 3 4 ⊓ ∀' (memOpairF 1 3 5 ⟹ eqF 5 4))) ⊓
  -- `κ_seq` is strictly increasing on `ω`
  ballF 2 (ballF 2 (∀' (∀' ((memF 3 4 ⊓ memOpairF 1 3 5 ⊓ memOpairF 1 4 6) ⟹ memF 5 6)))) ⊓
  -- `∀ α, (∃ i ∈ ω, ⟨i, α⟩ ∈ κ_seq) ↔ (∃ p ∈ G_set, ∃ s A, p = ⟨s, A⟩ ∧ α ∈ s)`
  ∀' (bexF 2 (memOpairF 1 4 3) ⇔ bexF 0 (∃' (∃' (opairF 4 5 6 ⊓ memF 3 5))))

lemma realize_prikrySeqCharF (G_set κ_seq ω : M) :
    prikrySeqCharF.Realize Empty.elim ![G_set, κ_seq, ω] ↔
      (∀ p : M, p ∈ₘ κ_seq → ∃ i y : M, i ∈ₘ ω ∧ p = opairM i y) ∧
      (∀ i : M, i ∈ₘ ω → ∃ y : M, opairM i y ∈ₘ κ_seq ∧ ∀ y' : M, opairM i y' ∈ₘ κ_seq → y' = y) ∧
      (∀ i j xi xj : M, i ∈ₘ ω → j ∈ₘ ω → i ∈ₘ j → opairM i xi ∈ₘ κ_seq → opairM j xj ∈ₘ κ_seq → xi ∈ₘ xj) ∧
      (∀ α : M, (∃ i : M, i ∈ₘ ω ∧ opairM i α ∈ₘ κ_seq) ↔
        ∃ p : M, p ∈ₘ G_set ∧ ∃ s A : M, p = opairM s A ∧ α ∈ₘ s) := by
  dsimp only [prikrySeqCharF]
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf]
  have h1 : (ballF (n := 3) 1 (bexF 2 (∃' (opairF 3 4 5)))).Realize Empty.elim ![G_set, κ_seq, ω] ↔
      (∀ p : M, p ∈ₘ κ_seq → ∃ i y : M, i ∈ₘ ω ∧ p = opairM i y) := by
    simp only [realize_ballF, realize_bexF, BoundedFormula.realize_ex, realize_opairF_iff]
    exact forall_congr' fun p => imp_congr_right fun _ => exists_congr fun i =>
      ⟨fun ⟨hi, y, hp⟩ => ⟨y, hi, hp⟩, fun ⟨y, hi, hp⟩ => ⟨hi, y, hp⟩⟩
  have h2 : (ballF (n := 3) 2 (∃' (memOpairF 1 3 4 ⊓ ∀' (memOpairF 1 3 5 ⟹ eqF 5 4)))).Realize
      Empty.elim ![G_set, κ_seq, ω] ↔
      (∀ i : M, i ∈ₘ ω → ∃ y : M, opairM i y ∈ₘ κ_seq ∧ ∀ y' : M, opairM i y' ∈ₘ κ_seq → y' = y) := by
    simp only [realize_ballF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memOpairF_iff, realize_eqF]; rfl
  have h3 : (ballF (n := 3) 2 (ballF 2 (∀' (∀' ((memF 3 4 ⊓ memOpairF 1 3 5 ⊓ memOpairF 1 4 6) ⟹ memF 5 6))))).Realize
      Empty.elim ![G_set, κ_seq, ω] ↔
      (∀ i j xi xj : M, i ∈ₘ ω → j ∈ₘ ω → i ∈ₘ j → opairM i xi ∈ₘ κ_seq → opairM j xj ∈ₘ κ_seq → xi ∈ₘ xj) := by
    simp only [realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, realize_memF, realize_memOpairF_iff]
    exact ⟨fun h i j xi xj hi hj hij hxi hxj => h i hi j hj xi xj ⟨⟨hij, hxi⟩, hxj⟩,
           fun h i hi j hj xi xj ⟨⟨hij, hxi⟩, hxj⟩ => h i j xi xj hi hj hij hxi hxj⟩
  have h4 : (∀' (bexF (n := 4) 2 (memOpairF 1 4 3) ⇔ bexF 0 (∃' (∃' (opairF 4 5 6 ⊓ memF 3 5))))).Realize
      Empty.elim ![G_set, κ_seq, ω] ↔
      (∀ α : M, (∃ i : M, i ∈ₘ ω ∧ opairM i α ∈ₘ κ_seq) ↔
        ∃ p : M, p ∈ₘ G_set ∧ ∃ s A : M, p = opairM s A ∧ α ∈ₘ s) := by
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_bexF,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memOpairF_iff,
      realize_opairF_iff, realize_memF]; rfl
  rw [h1, h2, h3, h4]; tauto

/-- Clause 2 (`levyCondCharF`): `0=κ_seq, 1=P₂_P, 2=ω, 3=ω₁, 4=scFn`.
`r ∈ P₂_P` iff `r` is a function with domain `ω` whose coordinate `r ⬝ₘ i` satisfies
`isLevyCondF (levyLam κ_seq i) (κ_seq ⬝ₘ i) (r ⬝ₘ i)` for every `i ∈ ω`. -/
def levyCondCharF : L_ZFC.BoundedFormula Empty 5 :=
  ∀' (memF 5 1 ⇔
    (ballF 5 (bexF 2 (∃' (opairF 6 7 8))) ⊓
     ballF 2 (∃' (memOpairF 5 6 7 ⊓ ∀' (memOpairF 5 6 8 ⟹ eqF 8 7))) ⊓
     ballF 2 (∀' (∀' (∀' ((memOpairF 5 6 7 ⊓ memOpairF 0 6 8 ⊓ isLamF 6 0 2 3 4 9) ⟹
       isLevyCondF 9 8 7))))))

lemma realize_levyCondCharF (κ_seq P₂_P ω ω₁ scFn : M) :
    levyCondCharF.Realize Empty.elim ![κ_seq, P₂_P, ω, ω₁, scFn] ↔
      ∀ r : M, r ∈ₘ P₂_P ↔
        ((∀ p : M, p ∈ₘ r → ∃ i c : M, i ∈ₘ ω ∧ p = opairM i c) ∧
         (∀ i : M, i ∈ₘ ω → ∃ c : M, opairM i c ∈ₘ r ∧ ∀ c' : M, opairM i c' ∈ₘ r → c' = c) ∧
         (∀ i c ki lam : M, i ∈ₘ ω → opairM i c ∈ₘ r → opairM i ki ∈ₘ κ_seq →
           (((∀ z : M, ¬ z ∈ₘ i) ∧ lam = ω₁) ∨
            (∃ j : M, j ∈ₘ ω ∧ (∀ z : M, z ∈ₘ i ↔ z ∈ₘ j ∨ z = j) ∧
              ∃ kj : M, opairM j kj ∈ₘ κ_seq ∧ opairM kj lam ∈ₘ scFn)) →
           (∀ p : M, p ∈ₘ c → ∃ α : M, α ∈ₘ ki ∧ ∃ β : M, β ∈ₘ lam ∧
              ∃ v : M, (((∀ z : M, ¬ z ∈ₘ α) ∧ (∀ z : M, ¬ z ∈ₘ v)) ∨ v ∈ₘ α) ∧
                p = opairM (opairM α β) v) ∧
           (∀ a v₁ v₂ : M, opairM a v₁ ∈ₘ c → opairM a v₂ ∈ₘ c → v₁ = v₂) ∧
           (∃ μ : M, μ ∈ₘ lam ∧ ∃ g : M, IsFuncM g μ c ∧
              ∀ p : M, p ∈ₘ c → ∃ ξ : M, ξ ∈ₘ μ ∧ opairM ξ p ∈ₘ g))) := by
  dsimp only [levyCondCharF]
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun r => ?_
  rw [BoundedFormula.realize_iff, realize_memF]
  refine iff_congr Iff.rfl ?_
  have hsn : Fin.snoc ![κ_seq, P₂_P, ω, ω₁, scFn] r = ![κ_seq, P₂_P, ω, ω₁, scFn, r] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))) i
  rw [hsn, BoundedFormula.realize_inf, BoundedFormula.realize_inf]
  have h1 : (ballF (n := 6) 5 (bexF 2 (∃' (opairF 6 7 8)))).Realize Empty.elim ![κ_seq, P₂_P, ω, ω₁, scFn, r] ↔
      (∀ p : M, p ∈ₘ r → ∃ i c : M, i ∈ₘ ω ∧ p = opairM i c) := by
    simp only [realize_ballF, realize_bexF, BoundedFormula.realize_ex, realize_opairF_iff]
    exact forall_congr' fun p => imp_congr_right fun _ => exists_congr fun i =>
      ⟨fun ⟨hi, c, hp⟩ => ⟨c, hi, hp⟩, fun ⟨c, hi, hp⟩ => ⟨hi, c, hp⟩⟩
  have h2 : (ballF (n := 6) 2 (∃' (memOpairF 5 6 7 ⊓ ∀' (memOpairF 5 6 8 ⟹ eqF 8 7)))).Realize
      Empty.elim ![κ_seq, P₂_P, ω, ω₁, scFn, r] ↔
      (∀ i : M, i ∈ₘ ω → ∃ c : M, opairM i c ∈ₘ r ∧ ∀ c' : M, opairM i c' ∈ₘ r → c' = c) := by
    simp only [realize_ballF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memOpairF_iff, realize_eqF]; rfl
  have h3 : (ballF (n := 6) 2 (∀' (∀' (∀' ((memOpairF 5 6 7 ⊓ memOpairF 0 6 8 ⊓ isLamF 6 0 2 3 4 9) ⟹
      isLevyCondF 9 8 7))))).Realize Empty.elim ![κ_seq, P₂_P, ω, ω₁, scFn, r] ↔
      (∀ i c ki lam : M, i ∈ₘ ω → opairM i c ∈ₘ r → opairM i ki ∈ₘ κ_seq →
        (((∀ z : M, ¬ z ∈ₘ i) ∧ lam = ω₁) ∨
         (∃ j : M, j ∈ₘ ω ∧ (∀ z : M, z ∈ₘ i ↔ z ∈ₘ j ∨ z = j) ∧
           ∃ kj : M, opairM j kj ∈ₘ κ_seq ∧ opairM kj lam ∈ₘ scFn)) →
        (∀ p : M, p ∈ₘ c → ∃ α : M, α ∈ₘ ki ∧ ∃ β : M, β ∈ₘ lam ∧
           ∃ v : M, (((∀ z : M, ¬ z ∈ₘ α) ∧ (∀ z : M, ¬ z ∈ₘ v)) ∨ v ∈ₘ α) ∧
             p = opairM (opairM α β) v) ∧
        (∀ a v₁ v₂ : M, opairM a v₁ ∈ₘ c → opairM a v₂ ∈ₘ c → v₁ = v₂) ∧
        (∃ μ : M, μ ∈ₘ lam ∧ ∃ g : M, IsFuncM g μ c ∧
           ∀ p : M, p ∈ₘ c → ∃ ξ : M, ξ ∈ₘ μ ∧ opairM ξ p ∈ₘ g)) := by
    simp only [realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, realize_memOpairF_iff, realize_isLamF, realize_isLevyCondF]
    exact ⟨fun h i c ki lam hi hc hki hlam => h i hi c ki lam ⟨⟨hc, hki⟩, hlam⟩,
           fun h i hi c ki lam ⟨⟨hc, hki⟩, hlam⟩ => h i c ki lam hi hc hki hlam⟩
  rw [h1, h2, h3]; tauto

/-- Helper: `coordExtF r₁ r₂ ω` expresses `∀ i ∈ ω, ∀ c₁ c₂, ⟨i, c₁⟩ ∈ r₁ → ⟨i, c₂⟩ ∈ r₂ → c₁ ⊆ c₂`. -/
def coordExtF {n : ℕ} (r₁ r₂ ω : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ballF ω (∀' (∀' ((memOpairF r₁.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc ⊓
                    memOpairF r₂.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))) ⟹
                    subF (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))

lemma realize_coordExtF {n : ℕ} (r₁ r₂ ω : Fin n) (xs : Fin n → M) :
    (coordExtF r₁ r₂ ω).Realize Empty.elim xs ↔
      ∀ i c₁ c₂ : M, i ∈ₘ xs ω → opairM i c₁ ∈ₘ xs r₁ → opairM i c₂ ∈ₘ xs r₂ → c₁ ⊆ₘ c₂ := by
  simp only [coordExtF, realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_memOpairF_iff, realize_subF, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h i c₁ c₂ hi h1 h2 => h i hi c₁ c₂ ⟨h1, h2⟩,
         fun h i hi c₁ c₂ ⟨h1, h2⟩ => h i c₁ c₂ hi h1 h2⟩

/-- Helper: `tailAgreeF r₁ r₂ m ω` expresses `∀ i ∈ ω, ¬ (i ∈ m ∨ i = m) → ∀ c, ⟨i, c⟩ ∈ r₁ ↔ ⟨i, c⟩ ∈ r₂`. -/
def tailAgreeF {n : ℕ} (r₁ r₂ m ω : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ballF ω (∼ (memF (Fin.last n) m.castSucc ⊔ eqF (Fin.last n) m.castSucc) ⟹
    ∀' (memOpairF r₁.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)) ⇔
        memOpairF r₂.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))))

lemma realize_tailAgreeF {n : ℕ} (r₁ r₂ m ω : Fin n) (xs : Fin n → M) :
    (tailAgreeF r₁ r₂ m ω).Realize Empty.elim xs ↔
      ∀ i : M, i ∈ₘ xs ω → ¬ (i ∈ₘ xs m ∨ i = xs m) →
        ∀ c : M, opairM i c ∈ₘ xs r₁ ↔ opairM i c ∈ₘ xs r₂ := by
  simp only [tailAgreeF, realize_ballF, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_sup, realize_memF, realize_eqF, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_memOpairF_iff, Fin.snoc_last, Fin.snoc_castSucc]

/-- Helper: `isFinSubOfF x_set kap ω` expresses `x_set ⊆ kap ∧ ∃ n ∈ ω, ∃ g, IsFuncM g n x_set ∧ surj`. -/
def isFinSubOfF {n : ℕ} (x_set kap ω : Fin n) : L_ZFC.BoundedFormula Empty n :=
  subF x_set kap ⊓
  bexF ω (∃' (isFuncF (Fin.last (n + 1)) (Fin.last n).castSucc x_set.castSucc.castSucc ⊓
    ballF x_set.castSucc.castSucc (bexF (Fin.last n).castSucc.castSucc
      (memOpairF (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc))))

lemma realize_isFinSubOfF {n : ℕ} (x_set kap ω : Fin n) (xs : Fin n → M) :
    (isFinSubOfF x_set kap ω).Realize Empty.elim xs ↔
      xs x_set ⊆ₘ xs kap ∧ ∃ k : M, k ∈ₘ xs ω ∧ ∃ g : M, IsFuncM g k (xs x_set) ∧
        ∀ y : M, y ∈ₘ xs x_set → ∃ j : M, j ∈ₘ k ∧ opairM j y ∈ₘ g := by
  simp only [isFinSubOfF, BoundedFormula.realize_inf, realize_subF, realize_bexF,
    BoundedFormula.realize_ex, realize_isFuncF_iff, realize_ballF, realize_memOpairF_iff,
    Fin.snoc_last, Fin.snoc_castSucc]; rfl

/-- Helper: given `φ_dec : L_ZFC.Formula (Fin (k + 3))` (parameters `0..k-1`, args `k=r, k+1=x_set, k+2=c`),
embed `φ_dec` at slots `r_idx, x_idx, c_idx` with parameters starting at offset `pOff`. -/
def embedDecF {k m : ℕ} (pOff : ℕ) (hOff : pOff + k ≤ m) (r_idx x_idx c_idx : Fin m)
    (φ_dec : L_ZFC.Formula (Fin (k + 3))) : L_ZFC.BoundedFormula Empty m :=
  embedFormula (fun idx : Fin (k + 3) =>
    if h : idx.1 < k then ⟨pOff + idx.1, by omega⟩
    else if idx.1 = k then r_idx
    else if idx.1 = k + 1 then x_idx
    else c_idx) φ_dec

omit hM in
lemma realize_embedDecF {k m : ℕ} (pOff : ℕ) (hOff : pOff + k ≤ m) (r_idx x_idx c_idx : Fin m)
    (φ_dec : L_ZFC.Formula (Fin (k + 3))) (v : Fin m → M) :
    (embedDecF pOff hOff r_idx x_idx c_idx φ_dec).Realize Empty.elim v ↔
      φ_dec.Realize (Fin.append (fun i : Fin k => v ⟨pOff + i.1, by omega⟩) ![v r_idx, v x_idx, v c_idx]) := by
  rw [embedDecF, realize_embedFormula]
  refine iff_of_eq (congrArg φ_dec.Realize ?_)
  funext idx
  by_cases h1 : idx.1 < k
  · have he : idx = Fin.castAdd 3 ⟨idx.1, h1⟩ := Fin.ext rfl
    rw [he, Fin.append_left]
    simp [Function.comp_apply, h1]
  · have hcases : idx.1 = k ∨ idx.1 = k + 1 ∨ idx.1 = k + 2 := by omega
    rcases hcases with h | h | h
    · have he : idx = Fin.natAdd k (0 : Fin 3) := Fin.ext (by simp [h])
      rw [he, Fin.append_right]; simp [Function.comp_apply]
    · have he : idx = Fin.natAdd k (1 : Fin 3) := Fin.ext (by simp [h])
      rw [he, Fin.append_right]; simp [Function.comp_apply]
    · have he : idx = Fin.natAdd k (2 : Fin 3) := Fin.ext (by simp [h])
      rw [he, Fin.append_right]; simp [Function.comp_apply]

private lemma fin_snoc_lt {α : Type*} {n : ℕ} (v : Fin n → α) (a : α) (i : ℕ) (h : i < n) :
    (Fin.snoc v a : Fin (n + 1) → α) ⟨i, by omega⟩ = v ⟨i, h⟩ := by
  have he : (⟨i, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, h⟩ := Fin.ext rfl
  rw [he, Fin.snoc_castSucc]

private lemma fin_snoc_eq {α : Type*} {n : ℕ} (v : Fin n → α) (a : α) (i : ℕ) (h : i = n) :
    (Fin.snoc v a : Fin (n + 1) → α) ⟨i, by omega⟩ = a := by
  have he : (⟨i, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext h
  rw [he, Fin.snoc_last]

private lemma fin_append_natAdd {α : Type*} {n k : ℕ} (u : Fin n → α) (ps : Fin k → α) (i : Fin k) :
    Fin.append u ps ⟨n + i.1, by omega⟩ = ps i :=
  Fin.append_right u ps i

/-- Clause 3 (`noTailDenseF`): arity `5 + k` (`0=κ_seq, 1=q0, 2=P₂_P, 3=ω, 4=two, 5..5+k-1=ps`). -/
def noTailDenseF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3))) :
    L_ZFC.BoundedFormula Empty (5 + k) :=
  -- `5+k = m, 6+k = km, 7+k = x_set, 8+k = u, 9+k = u', 10+k = c`
  ballF ⟨3, by omega⟩ (∀' (memOpairF ⟨0, by omega⟩ ⟨5 + k, by omega⟩ ⟨6 + k, by omega⟩ ⟹
    ∀' (isFinSubOfF ⟨7 + k, by omega⟩ ⟨6 + k, by omega⟩ ⟨3, by omega⟩ ⟹
      ballF ⟨2, by omega⟩ ((coordExtF ⟨1, by omega⟩ ⟨8 + k, by omega⟩ ⟨3, by omega⟩ ⊓
                            tailAgreeF ⟨8 + k, by omega⟩ ⟨1, by omega⟩ ⟨5 + k, by omega⟩ ⟨3, by omega⟩) ⟹
        bexF ⟨2, by omega⟩ (bexF ⟨4, by omega⟩ (
          coordExtF ⟨8 + k, by omega⟩ ⟨9 + k, by omega⟩ ⟨3, by omega⟩ ⊓
          tailAgreeF ⟨9 + k, by omega⟩ ⟨1, by omega⟩ ⟨5 + k, by omega⟩ ⟨3, by omega⟩ ⊓
          embedDecF 5 (by omega) ⟨9 + k, by omega⟩ ⟨7 + k, by omega⟩ ⟨10 + k, by omega⟩ φ_dec))))))

lemma realize_noTailDenseF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    (κ_seq q0 P₂_P ω two : M) (ps : Fin k → M) :
    (noTailDenseF φ_dec).Realize Empty.elim (Fin.append ![κ_seq, q0, P₂_P, ω, two] ps) ↔
      ∀ m km : M, m ∈ₘ ω → opairM m km ∈ₘ κ_seq →
        ∀ x_set : M, (x_set ⊆ₘ km ∧ ∃ n : M, n ∈ₘ ω ∧ ∃ g : M, IsFuncM g n x_set ∧
          ∀ y : M, y ∈ₘ x_set → ∃ j : M, j ∈ₘ n ∧ opairM j y ∈ₘ g) →
        ∀ u : M, u ∈ₘ P₂_P →
          (∀ i c₁ c₂ : M, i ∈ₘ ω → opairM i c₁ ∈ₘ q0 → opairM i c₂ ∈ₘ u → c₁ ⊆ₘ c₂) →
          (∀ i : M, i ∈ₘ ω → ¬ (i ∈ₘ m ∨ i = m) → ∀ c : M, opairM i c ∈ₘ u ↔ opairM i c ∈ₘ q0) →
        ∃ u' : M, u' ∈ₘ P₂_P ∧ ∃ c : M, c ∈ₘ two ∧
          (∀ i c₁ c₂ : M, i ∈ₘ ω → opairM i c₁ ∈ₘ u → opairM i c₂ ∈ₘ u' → c₁ ⊆ₘ c₂) ∧
          (∀ i : M, i ∈ₘ ω → ¬ (i ∈ₘ m ∨ i = m) → ∀ d : M, opairM i d ∈ₘ u' ↔ opairM i d ∈ₘ q0) ∧
          φ_dec.Realize (Fin.append ps ![u', x_set, c]) := by
  dsimp only [noTailDenseF]
  simp only [realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_bexF, realize_memOpairF_iff, realize_isFinSubOfF,
    realize_coordExtF, realize_tailAgreeF, realize_embedDecF]
  have h5_0 : (Fin.append ![κ_seq, q0, P₂_P, ω, two] ps) ⟨0, by omega⟩ = κ_seq :=
    Fin.append_left ![κ_seq, q0, P₂_P, ω, two] ps (0 : Fin 5)
  have h5_1 : (Fin.append ![κ_seq, q0, P₂_P, ω, two] ps) ⟨1, by omega⟩ = q0 :=
    Fin.append_left ![κ_seq, q0, P₂_P, ω, two] ps (1 : Fin 5)
  have h5_2 : (Fin.append ![κ_seq, q0, P₂_P, ω, two] ps) ⟨2, by omega⟩ = P₂_P :=
    Fin.append_left ![κ_seq, q0, P₂_P, ω, two] ps (2 : Fin 5)
  have h5_3 : (Fin.append ![κ_seq, q0, P₂_P, ω, two] ps) ⟨3, by omega⟩ = ω :=
    Fin.append_left ![κ_seq, q0, P₂_P, ω, two] ps (3 : Fin 5)
  have h5_4 : (Fin.append ![κ_seq, q0, P₂_P, ω, two] ps) ⟨4, by omega⟩ = two :=
    Fin.append_left ![κ_seq, q0, P₂_P, ω, two] ps (4 : Fin 5)
  simp (discharger := omega) only [fin_snoc_lt, fin_snoc_eq, fin_append_natAdd,
    h5_0, h5_1, h5_2, h5_3, h5_4]
  constructor
  · intro h m km hm hkm x_set hx u hu h1 h2
    obtain ⟨u', hu', c, hc, ⟨h3, h4⟩, h5⟩ := h m hm km hkm x_set hx u hu ⟨h1, h2⟩
    exact ⟨u', hu', c, hc, h3, h4, h5⟩
  · intro h m hm km hkm x_set hx u hu ⟨h1, h2⟩
    obtain ⟨u', hu', c, hc, h3, h4, h5⟩ := h m km hm hkm x_set hx u hu h1 h2
    exact ⟨u', hu', c, hc, ⟨h3, h4⟩, h5⟩

/-- Clause 4 (`downClosedF`): arity `2 + k` (`0=P₂_P, 1=ω, 2..2+k-1=ps`). -/
def downClosedF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3))) :
    L_ZFC.BoundedFormula Empty (2 + k) :=
  -- `2+k = r, 3+k = r', 4+k = x_set, 5+k = c`
  ballF ⟨0, by omega⟩ (ballF ⟨0, by omega⟩ (
    coordExtF ⟨2 + k, by omega⟩ ⟨3 + k, by omega⟩ ⟨1, by omega⟩ ⟹
      ∀' (∀' (embedDecF 2 (by omega) ⟨2 + k, by omega⟩ ⟨4 + k, by omega⟩ ⟨5 + k, by omega⟩ φ_dec ⟹
              embedDecF 2 (by omega) ⟨3 + k, by omega⟩ ⟨4 + k, by omega⟩ ⟨5 + k, by omega⟩ φ_dec))))

lemma realize_downClosedF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    (P₂_P ω : M) (ps : Fin k → M) :
    (downClosedF φ_dec).Realize Empty.elim (Fin.append ![P₂_P, ω] ps) ↔
      ∀ r r' : M, r ∈ₘ P₂_P → r' ∈ₘ P₂_P →
        (∀ i c₁ c₂ : M, i ∈ₘ ω → opairM i c₁ ∈ₘ r → opairM i c₂ ∈ₘ r' → c₁ ⊆ₘ c₂) →
        ∀ x_set c : M, φ_dec.Realize (Fin.append ps ![r, x_set, c]) →
          φ_dec.Realize (Fin.append ps ![r', x_set, c]) := by
  dsimp only [downClosedF]
  simp only [realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_coordExtF, realize_embedDecF]
  have h2_0 : (Fin.append ![P₂_P, ω] ps) ⟨0, by omega⟩ = P₂_P := Fin.append_left ![P₂_P, ω] ps (0 : Fin 2)
  have h2_1 : (Fin.append ![P₂_P, ω] ps) ⟨1, by omega⟩ = ω := Fin.append_left ![P₂_P, ω] ps (1 : Fin 2)
  simp (discharger := omega) only [fin_snoc_lt, fin_snoc_eq, fin_append_natAdd, h2_0, h2_1]
  exact ⟨fun h r r' hr hr' hle x_set c hφ => h r hr r' hr' hle x_set c hφ,
         fun h r hr r' hr' hle x_set c hφ => h r r' hr hr' hle x_set c hφ⟩

/-- Combined transfer formula `koepkeGoodF φ_dec` of arity `8 + k`:
`0=G_set, 1=κ_seq, 2=q0, 3=P₂_P, 4=ω, 5=ω₁, 6=scFn, 7=two, 8..8+k-1=ps`. -/
def koepkeGoodF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3))) :
    L_ZFC.BoundedFormula Empty (8 + k) :=
  relabelEmpty ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩] prikrySeqCharF ⊓
  relabelEmpty ![⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] levyCondCharF ⊓
  memF ⟨2, by omega⟩ ⟨3, by omega⟩ ⊓
  relabelEmpty (fun i : Fin (5 + k) =>
    if i.1 < 5 then
      match i.1 with
      | 0 => ⟨1, by omega⟩
      | 1 => ⟨2, by omega⟩
      | 2 => ⟨3, by omega⟩
      | 3 => ⟨4, by omega⟩
      | _ => ⟨7, by omega⟩
    else ⟨3 + i.1, by omega⟩) (noTailDenseF φ_dec) ⊓
  relabelEmpty (fun i : Fin (2 + k) =>
    if i.1 < 2 then
      match i.1 with
      | 0 => ⟨3, by omega⟩
      | _ => ⟨4, by omega⟩
    else ⟨6 + i.1, by omega⟩) (downClosedF φ_dec)

omit hM in
lemma realize_koepkeGoodF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    (G_set κ_seq q0 P₂_P ω ω₁ scFn two : M) (ps : Fin k → M) :
    (koepkeGoodF φ_dec).Realize Empty.elim (Fin.append ![G_set, κ_seq, q0, P₂_P, ω, ω₁, scFn, two] ps) ↔
      prikrySeqCharF.Realize Empty.elim ![G_set, κ_seq, ω] ∧
      levyCondCharF.Realize Empty.elim ![κ_seq, P₂_P, ω, ω₁, scFn] ∧
      q0 ∈ₘ P₂_P ∧
      (noTailDenseF φ_dec).Realize Empty.elim (Fin.append ![κ_seq, q0, P₂_P, ω, two] ps) ∧
      (downClosedF φ_dec).Realize Empty.elim (Fin.append ![P₂_P, ω] ps) := by
  dsimp only [koepkeGoodF]
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_inf, realize_relabelEmpty, realize_relabelEmpty,
      realize_relabelEmpty, realize_relabelEmpty, realize_memF]
  set v := Fin.append ![G_set, κ_seq, q0, P₂_P, ω, ω₁, scFn, two] ps
  have hv_l : ∀ j : Fin 8, v (Fin.castAdd k j) = ![G_set, κ_seq, q0, P₂_P, ω, ω₁, scFn, two] j :=
    Fin.append_left ![G_set, κ_seq, q0, P₂_P, ω, ω₁, scFn, two] ps
  have h1 : v ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩] = ![G_set, κ_seq, ω] := by
    funext i; refine Fin.cases (hv_l 0) (Fin.cases (hv_l 1) (Fin.cases (hv_l 4) (fun j => j.elim0))) i
  have h2 : v ∘ ![⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] =
      ![κ_seq, P₂_P, ω, ω₁, scFn] := by
    funext i; refine Fin.cases (hv_l 1) (Fin.cases (hv_l 3) (Fin.cases (hv_l 4) (Fin.cases (hv_l 5) (Fin.cases (hv_l 6) (fun j => j.elim0))))) i
  have h3 : v ⟨2, by omega⟩ = q0 := hv_l 2
  have h4 : v ⟨3, by omega⟩ = P₂_P := hv_l 3
  have h5 : (v ∘ fun i : Fin (5 + k) =>
      if i.1 < 5 then
        match i.1 with
        | 0 => ⟨1, by omega⟩
        | 1 => ⟨2, by omega⟩
        | 2 => ⟨3, by omega⟩
        | 3 => ⟨4, by omega⟩
        | _ => ⟨7, by omega⟩
      else ⟨3 + i.1, by omega⟩) = Fin.append ![κ_seq, q0, P₂_P, ω, two] ps := by
    funext i
    by_cases hi : i.1 < 5
    · have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 := by omega
      rcases hc with h | h | h | h | h
      · have he : i = Fin.castAdd k (0 : Fin 5) := Fin.ext (by simp [h])
        rw [he, Fin.append_left]; exact hv_l 1
      · have he : i = Fin.castAdd k (1 : Fin 5) := Fin.ext (by simp [h])
        rw [he, Fin.append_left]; exact hv_l 2
      · have he : i = Fin.castAdd k (2 : Fin 5) := Fin.ext (by simp [h])
        rw [he, Fin.append_left]; exact hv_l 3
      · have he : i = Fin.castAdd k (3 : Fin 5) := Fin.ext (by simp [h])
        rw [he, Fin.append_left]; exact hv_l 4
      · have he : i = Fin.castAdd k (4 : Fin 5) := Fin.ext (by simp [h])
        rw [he, Fin.append_left]; exact hv_l 7
    · have he : i = Fin.natAdd 5 ⟨i.1 - 5, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he, Fin.append_right]
      simp only [Function.comp_apply, Fin.val_natAdd, show ¬ (5 + (i.1 - 5) < 5) by omega, ↓reduceIte]
      have he2 : (⟨3 + (5 + (i.1 - 5)), by omega⟩ : Fin (8 + k)) = Fin.natAdd 8 ⟨i.1 - 5, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he2]; exact Fin.append_right ![G_set, κ_seq, q0, P₂_P, ω, ω₁, scFn, two] ps ⟨i.1 - 5, by omega⟩
  have h6 : (v ∘ fun i : Fin (2 + k) =>
      if i.1 < 2 then
        match i.1 with
        | 0 => ⟨3, by omega⟩
        | _ => ⟨4, by omega⟩
      else ⟨6 + i.1, by omega⟩) = Fin.append ![P₂_P, ω] ps := by
    funext i
    by_cases hi : i.1 < 2
    · have hc : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases hc with h | h
      · have he : i = Fin.castAdd k (0 : Fin 2) := Fin.ext (by simp [h])
        rw [he, Fin.append_left]; exact hv_l 3
      · have he : i = Fin.castAdd k (1 : Fin 2) := Fin.ext (by simp [h])
        rw [he, Fin.append_left]; exact hv_l 4
    · have he : i = Fin.natAdd 2 ⟨i.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he, Fin.append_right]
      simp only [Function.comp_apply, Fin.val_natAdd, show ¬ (2 + (i.1 - 2) < 2) by omega, ↓reduceIte]
      have he2 : (⟨6 + (2 + (i.1 - 2)), by omega⟩ : Fin (8 + k)) = Fin.natAdd 8 ⟨i.1 - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he2]; exact Fin.append_right ![G_set, κ_seq, q0, P₂_P, ω, ω₁, scFn, two] ps ⟨i.1 - 2, by omega⟩
  rw [h1, h2, h3, h4, h5, h6]; tauto

/-- Decision-membership formula `decMemF φ_dec` of arity `7 + k`:
`0=x_set, 1=u_head, 2=c, 3=q0, 4=P₂_P, 5=ω, 6=N, 7..7+k-1=ps`. -/
def decMemF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3))) :
    L_ZFC.BoundedFormula Empty (7 + k) :=
  -- `7 + k = r`
  bexF ⟨4, by omega⟩ (
    ballF ⟨6, by omega⟩ (∀' (memOpairF ⟨7 + k, by omega⟩ ⟨8 + k, by omega⟩ ⟨9 + k, by omega⟩ ⇔
                             memOpairF ⟨1, by omega⟩ ⟨8 + k, by omega⟩ ⟨9 + k, by omega⟩)) ⊓
    ballF ⟨5, by omega⟩ ((∼ (memF ⟨8 + k, by omega⟩ ⟨6, by omega⟩)) ⟹
      ∀' (memOpairF ⟨7 + k, by omega⟩ ⟨8 + k, by omega⟩ ⟨9 + k, by omega⟩ ⇔
          memOpairF ⟨3, by omega⟩ ⟨8 + k, by omega⟩ ⟨9 + k, by omega⟩)) ⊓
    embedDecF 7 (by omega) ⟨7 + k, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ φ_dec)

lemma realize_decMemF {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    (x_set u_head c q0 P₂_P ω N : M) (ps : Fin k → M) :
    (decMemF φ_dec).Realize Empty.elim (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ↔
      ∃ r : M, r ∈ₘ P₂_P ∧
        (∀ i : M, i ∈ₘ N → ∀ w : M, opairM i w ∈ₘ r ↔ opairM i w ∈ₘ u_head) ∧
        (∀ i : M, i ∈ₘ ω → ¬ i ∈ₘ N → ∀ w : M, opairM i w ∈ₘ r ↔ opairM i w ∈ₘ q0) ∧
        φ_dec.Realize (Fin.append ps ![r, x_set, c]) := by
  dsimp only [decMemF]
  simp only [realize_bexF, BoundedFormula.realize_inf, realize_ballF, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_iff,
    realize_memOpairF_iff, realize_memF, realize_embedDecF]
  have h0 : (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ⟨0, by omega⟩ = x_set :=
    Fin.append_left ![x_set, u_head, c, q0, P₂_P, ω, N] ps (0 : Fin 7)
  have h1 : (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ⟨1, by omega⟩ = u_head :=
    Fin.append_left ![x_set, u_head, c, q0, P₂_P, ω, N] ps (1 : Fin 7)
  have h2 : (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ⟨2, by omega⟩ = c :=
    Fin.append_left ![x_set, u_head, c, q0, P₂_P, ω, N] ps (2 : Fin 7)
  have h3 : (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ⟨3, by omega⟩ = q0 :=
    Fin.append_left ![x_set, u_head, c, q0, P₂_P, ω, N] ps (3 : Fin 7)
  have h4 : (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ⟨4, by omega⟩ = P₂_P :=
    Fin.append_left ![x_set, u_head, c, q0, P₂_P, ω, N] ps (4 : Fin 7)
  have h5 : (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ⟨5, by omega⟩ = ω :=
    Fin.append_left ![x_set, u_head, c, q0, P₂_P, ω, N] ps (5 : Fin 7)
  have h6 : (Fin.append ![x_set, u_head, c, q0, P₂_P, ω, N] ps) ⟨6, by omega⟩ = N :=
    Fin.append_left ![x_set, u_head, c, q0, P₂_P, ω, N] ps (6 : Fin 7)
  simp (discharger := omega) only [fin_snoc_lt, fin_snoc_eq, fin_append_natAdd,
    h0, h1, h2, h3, h4, h5, h6]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  tauto

end Collapse
end Erdos623
