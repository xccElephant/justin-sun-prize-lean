/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.KoepkeHomog

/-!
# Koepke §4 Ground-Model Homogeneity Recursion Inside `M ⊨ ZFC`

Given a measurable cardinal `κ` with normal ultrafilter `U` inside `M ⊨ ZFC`, this module
implements the purely ground-model homogeneity recursion of Koepke (1984) Theorem 4.3:

1. **`rowbottom_levyCond_regressive`**: any definable family `F` on `incTuplesM m κ` sending
   each `t ∈ₘ incTuplesM m B_in` (`B_in ⊆ₘ inaccGtM κ`) to a Levy condition in `Col(lam, <t ⬝ₘ r)`
   (`lam ∈ₘ t ⬝ₘ r`) depends only on `t ↾ r` on some `H ∈ₘ U`.
2. **`koepke_qM_stabilize`**: thins `B_base ∈ₘ U` to `B_q ∈ₘ U` on which `qM(γ_0, ..., γ_k) ⬝ₘ (d + k)`
   depends only on `(γ_0, ..., γ_{k-1})` and has domain bounded below every `x ∈ B_q` above `γ_{k-1}`.
3. **`koepke_stage_step`** (backward finite induction via `omegaM_down_ind`, `λ_{d+k}`-closure,
   `rowbottom_levyCond_regressive`, and `rowbottom_fin_hom`) and **`koepke_ground_recursion`**
   (`omega_rec` + `κ`-completeness + `ω₁`-closure).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Universal Levy-Condition Box `colAllM` & `rowbottom_levyCond_regressive` -/

/-- The ground-model set `colAllM κ := ⋃_{β ∈ₘ κ} powersetM ((β ×ₘ β) ×ₘ β)` containing every
bounded Levy collapse condition below `κ`. -/
noncomputable def colAllM (κ : M) : M :=
  sUnionM (imageM κ (DefFn1.comp (defFn1_comp_pair (defFn1_comp_pair Def2.eq Def2.eq defFn2_prodM) Def2.eq defFn2_prodM) defFn1_powersetM))

lemma levyCond_exists_box {lam γ c : M} (hlam : IsInfCardinalM lam)
    (hγ : IsStronglyInaccessibleM γ) (hlam_lt : lam ∈ₘ γ) (hc : IsLevyCond lam γ c) :
    ∃ β : M, β ∈ₘ γ ∧ c ∈ₘ powersetM ((β ×ₘ β) ×ₘ β) := by
  obtain ⟨e, he⟩ := cardM_cardEq (domM c)
  have hcd_lt : cardM (domM c) ∈ₘ γ := by
    have h1 : cardM (domM c) ∈ₘ lam := by rw [← cardM_eq_self hlam.1]; exact cardM_lt_iff.mpr hc.2.2.1
    exact hγ.1.1.1.1.1 lam hlam_lt _ h1
  let fstFn : M → M := fun i => succOrdM (fstM (e ⬝ₘ i))
  have hfst_def : DefFn1 M fstFn := DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM e) defFn1_fstM) defFn1_succOrdM
  have hfst_lt : ∀ i : M, i ∈ₘ cardM (domM c) → fstFn i ∈ₘ γ := fun i hi => by
    rcases mem_prodM.mp (hc.2.1 _ (appM_mem he.1.1 hi)) with ⟨α, hαγ, _, _, heq⟩
    dsimp only [fstFn]; rw [heq, fstM_opairM]
    exact succOrdM_mem_of_infCardinal hγ.1.1 hαγ
  obtain ⟨δ, hδγ, hδbd⟩ := hγ.1.2 (cardM (domM c)) (mkFuncM (cardM (domM c)) hfst_def) hcd_lt (isFuncM_mkFuncM hfst_def hfst_lt)
  let β := δ ∪ₘ lam
  have hβγ : β ∈ₘ γ := by
    dsimp only [β]
    rcases ord_union_eq_max (isOrdinalM_mem hγ.1.1.1.1 hδγ) hlam.1.1 with heq | heq
    · rw [heq]; exact hδγ
    · rw [heq]; exact hlam_lt
  refine ⟨β, hβγ, mem_powersetM.mpr fun z hz => ?_⟩
  rcases mem_prodM.mp (hc.1.1 z hz) with ⟨a, ha, b, _, rfl⟩
  rcases mem_prodM.mp (hc.2.1 a ha) with ⟨α, _, ξ, hξ, rfl⟩
  obtain ⟨i, hi, heqi⟩ := he.2 (opairM α ξ) ha
  have hsα_lt_δ : succOrdM α ∈ₘ δ := by
    have h := hδbd i hi; rw [appM_mkFuncM hfst_def hfst_lt hi] at h
    dsimp only [fstFn] at h; rwa [heqi, fstM_opairM] at h
  have hα_lt_δ : α ∈ₘ δ := (isOrdinalM_mem hγ.1.1.1.1 hδγ).1 _ hsα_lt_δ α (mem_succOrdM.mpr (Or.inl rfl))
  have hb_eq : (c ⬝ₘ opairM α ξ) = b := appM_eq_of_mem hc.1 hz
  have hb_lt_δ : b ∈ₘ δ := by
    rcases hc.2.2.2 α ξ ha with ⟨rfl, hb0⟩ | ⟨_, hlt⟩
    · rw [← hb_eq, hb0]; exact hα_lt_δ
    · exact (isOrdinalM_mem hγ.1.1.1.1 hδγ).1 α hα_lt_δ b (hb_eq ▸ hlt)
  exact mem_prodM.mpr ⟨opairM α ξ,
    mem_prodM.mpr ⟨α, mem_unionM.mpr (Or.inl hα_lt_δ), ξ, mem_unionM.mpr (Or.inr hξ), rfl⟩,
    b, mem_unionM.mpr (Or.inl hb_lt_δ), rfl⟩

lemma levyCond_mem_colAllM {κ lam γ c : M} (hκ : IsInfCardinalM κ) (hlam : IsInfCardinalM lam)
    (hγ : IsStronglyInaccessibleM γ) (hγκ : γ ∈ₘ κ) (hlam_lt : lam ∈ₘ γ) (hc : IsLevyCond lam γ c) :
    c ∈ₘ colAllM κ := by
  obtain ⟨β, hβγ, hcbox⟩ := levyCond_exists_box hlam hγ hlam_lt hc
  exact mem_sUnionM.mpr ⟨powersetM ((β ×ₘ β) ×ₘ β), (mem_imageM _).mpr ⟨β, hκ.1.1.1 γ hγκ β hβγ, rfl⟩, hcbox⟩

/-- **Rowbottom Regressive-Tail Lemma for Levy Conditions**:
if `r ∈ₘ m ∈ₘ ωₘ`, `B_in ∈ₘ U` (`B_in ⊆ₘ inaccGtM κ`), and `F : M → M` (`DefFn1 M F`) maps
every `t ∈ₘ incTuplesM m B_in` to a Levy condition in `Col(lam, <t ⬝ₘ r)` for some infinite
cardinal `lam ∈ₘ (t ⬝ₘ r)`, then there exists `H ∈ₘ U` (`H ⊆ₘ B_in`) such that `F t₁ = F t₂`
whenever `t₁, t₂ ∈ₘ incTuplesM m H` agree on `r`. -/
theorem rowbottom_levyCond_regressive {κ U B_in r m : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hB_U : B_in ∈ₘ U) (hB_sub : B_in ⊆ₘ inaccGtM κ)
    (hr : r ∈ₘ omegaM M) (hm : m ∈ₘ omegaM M) (hrm : r ∈ₘ m)
    {F : M → M} (hF_def : DefFn1 M F)
    (hF_cond : ∀ t : M, t ∈ₘ incTuplesM m B_in →
      ∃ lam : M, IsInfCardinalM lam ∧ lam ∈ₘ (t ⬝ₘ r) ∧ IsLevyCond lam (t ⬝ₘ r) (F t)) :
    ∃ H : M, H ∈ₘ U ∧ H ⊆ₘ B_in ∧
      ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM m H → t₂ ∈ₘ incTuplesM m H →
        (∀ j : M, j ∈ₘ r → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) → F t₁ = F t₂ := by
  have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  let Box : M → M := fun β => powersetM ((β ×ₘ β) ×ₘ β)
  have hBox_def : DefFn1 M Box :=
    DefFn1.comp (defFn1_comp_pair (defFn1_comp_pair Def2.eq Def2.eq defFn2_prodM) Def2.eq defFn2_prodM) defFn1_powersetM
  -- Uniformly choose for each `β ∈ₘ κ` a bijection `enc β : Box β ≃ cardM (Box β)` via `choiceM`!
  have hbij3 : Def3 M (fun X Y f => IsBijM f X Y) := by
    have hinj : Def3 M (fun X Y f => IsInjM f X Y) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          ((xs 3 ∈ₘ xs 0 ∧ xs 4 ∈ₘ xs 0) ∧ (xs 2 ⬝ₘ xs 3) = (xs 2 ⬝ₘ xs 4)) → xs 3 = xs 4) := by
        have h6 : Definable M (fun xs : Fin 6 → M => (xs 2 ⬝ₘ xs 3) = xs 5 ∧ (xs 2 ⬝ₘ xs 4) = xs 5) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 5]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 5]) defFn2_appM))
        exact (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem))).and
          ((Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; exact eq_comm)).imp
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.eq))
      have hall : Def3 M (fun X _ f => ∀ a : M, a ∈ₘ X → ∀ b : M, b ∈ₘ X → (f ⬝ₘ a) = (f ⬝ₘ b) → a = b) :=
        (Definable.all (Definable.all h5)).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h a ha b hb heq => h a b ⟨⟨ha, hb⟩, heq⟩, fun h a b ⟨⟨ha, hb⟩, heq⟩ => h a ha b hb heq⟩
      exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0, 1]) def3_isFuncM)).and hall
    have hsurj : Def3 M (fun X Y f => ∀ b : M, b ∈ₘ Y → ∃ a : M, a ∈ₘ X ∧ (f ⬝ₘ a) = b) := by
      have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ xs 0 ∧ (xs 2 ⬝ₘ xs 4) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 3]) defFn2_appM))
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 1 → ∃ a : M, a ∈ₘ xs 0 ∧ (xs 2 ⬝ₘ a) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 1]) Def2.mem)).imp
          ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact hinj.and hsurj
  let BijOf : M → M := fun β => sepM (funsM (Box β) (cardM (Box β))) (def1_of_def3_01 (Box β) (cardM (Box β)) hbij3)
  have hBijOf_def : DefFn1 M BijOf := by
    have h3 : Def3 M (fun β S f => f ∈ₘ S ↔ f ∈ₘ funsM (Box β) (cardM (Box β)) ∧ IsBijM f (Box β) (cardM (Box β))) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          (Box (xs 0) = xs 3 ∧ cardM (Box (xs 0)) = xs 4) ∧
          (xs 2 ∈ₘ funsM (xs 3) (xs 4) ∧ IsBijM (xs 2) (xs 3) (xs 4))) := by
        have hfm : Definable M (fun xs : Fin 5 → M => xs 2 ∈ₘ funsM (xs 3) (xs 4)) := by
          have h6 : Definable M (fun xs : Fin 6 → M => funsM (xs 3) (xs 4) = xs 5 ∧ xs 2 ∈ₘ xs 5) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 5]) defFn2_funsM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 5]) Def2.mem))
          exact (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) hBox_def)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) (DefFn1.comp hBox_def defFn1_cardM)))).and
          (hfm.and (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 2]) hbij3)))
      have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun β S =>
      ⟨fun h => extM fun f => (mem_sepM _).trans (h f).symm, fun h f => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨Bfam, hBfam_mem⟩ := image_exists hBijOf_def κ
  have hBfam_ne : ∀ S : M, S ∈ₘ Bfam → ∃ f : M, f ∈ₘ S := fun S hS => by
    rcases (hBfam_mem S).mp hS with ⟨β, _, rfl⟩
    obtain ⟨f, hfbij⟩ := cardEqM_symm (cardM_cardEq (Box β))
    exact ⟨f, (mem_sepM _).mpr ⟨mem_funsM.mpr hfbij.1.1, hfbij⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hBfam_ne
  let enc : M → M := fun β => ch ⬝ₘ BijOf β
  have henc_def : DefFn1 M enc := DefFn1.comp hBijOf_def (DefFn2.fix_left defFn2_appM ch)
  have henc_bij : ∀ β : M, β ∈ₘ κ → IsBijM (enc β) (Box β) (cardM (Box β)) := fun β hβ =>
    ((mem_sepM _).mp (hch_mem (BijOf β) ((hBfam_mem _).mpr ⟨β, hβ, rfl⟩))).2
  -- Define `β(t)` = least ordinal `β ∈ₘ κ` with `F t ∈ₘ Box β` (or `∅ₘ` if none)!
  have hboxPred : Def2 M (fun t β => β ∈ₘ κ ∧ F t ∈ₘ Box β) := by
    have h4 : Definable M (fun xs : Fin 4 → M => (F (xs 0) = xs 2 ∧ Box (xs 1) = xs 3) ∧ xs 2 ∈ₘ xs 3) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hF_def)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) hBox_def))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem))
    have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Def2.of_def1_right (Def1.mem_const κ)).and ((Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc])
  let βR : M → M → Prop := fun t β =>
    (∃ α : M, α ∈ₘ κ ∧ F t ∈ₘ Box α) ∧ ((β ∈ₘ κ ∧ F t ∈ₘ Box β) ∧ ∀ α : M, α ∈ₘ β → ¬ (α ∈ₘ κ ∧ F t ∈ₘ Box α)) ∨
    (¬ ∃ α : M, α ∈ₘ κ ∧ F t ∈ₘ Box α) ∧ β = emptyM M
  have hβR_def : Def2 M βR := by
    have hex : Def1 M (fun t => ∃ α : M, α ∈ₘ κ ∧ F t ∈ₘ Box α) := Def1.ex_of_def2 hboxPred
    have hmin : Def2 M (fun t β => ∀ α : M, α ∈ₘ β → ¬ (α ∈ₘ κ ∧ F t ∈ₘ Box α)) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hboxPred)).not)
    exact ((Def2.of_def1_left hex).and (hboxPred.and hmin)).or
      ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
  have hβR_ex : ∀ t : M, ∃! β : M, βR t β := fun t => by
    by_cases hex : ∃ α : M, α ∈ₘ κ ∧ F t ∈ₘ Box α
    · obtain ⟨α₀, hα₀⟩ := hex
      obtain ⟨β, hβord, hβp, hβmin⟩ := ord_least (Def1.of_def2_left t hboxPred) ⟨α₀, isOrdinalM_mem hκ.1.1 hα₀.1, hα₀⟩
      refine ⟨β, Or.inl ⟨⟨α₀, hα₀⟩, hβp, fun α hα => hβmin α hα⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨_, ⟨hβ'κ, hβ'F⟩, hβ'min⟩ | ⟨hno, _⟩
      · rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hβ'κ) hβord with h | h | h
        · exact (hβmin β' h ⟨hβ'κ, hβ'F⟩).elim
        · exact h
        · exact (hβ'min β h hβp).elim
      · exact (hno ⟨α₀, hα₀⟩).elim
    · refine ⟨emptyM M, Or.inr ⟨hex, rfl⟩, fun β' hβ' => ?_⟩
      rcases hβ' with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hex h).elim
      · rfl
  obtain ⟨βfn, hβfn_def, hβfn_spec⟩ := defFn1_of_unique hβR_def hβR_ex
  have h0κ : emptyM M ∈ₘ κ := hκ.2 _ mem_omegaM_zero
  -- On `t ∈ₘ incTuplesM m B_in`: `βfn t ∈ₘ (t ⬝ₘ r)` AND `F t ∈ₘ Box (βfn t)` AND `(enc (βfn t) ⬝ₘ F t) ∈ₘ (t ⬝ₘ r)`!
  have hgood_t : ∀ t : M, t ∈ₘ incTuplesM m B_in →
      βfn t ∈ₘ (t ⬝ₘ r) ∧ F t ∈ₘ Box (βfn t) ∧ (enc (βfn t) ⬝ₘ F t) ∈ₘ (t ⬝ₘ r) := by
    intro t ht
    obtain ⟨lam, hlam, hlam_lt, hFt⟩ := hF_cond t ht
    have htr_inacc := mem_inaccGtM.mp (hB_sub _ (appM_mem (mem_incTuplesM.mp ht).1 hrm))
    obtain ⟨β₀, hβ₀_lt, hFt_box⟩ := levyCond_exists_box hlam htr_inacc.2.1 hlam_lt hFt
    have hβ₀κ : β₀ ∈ₘ κ := hκ.1.1.1 _ htr_inacc.1 β₀ hβ₀_lt
    rcases hβfn_spec t with ⟨_, ⟨hβκ, hβbox⟩, hβmin⟩ | ⟨hno, _⟩
    · have hβ_le_β₀ : βfn t ⊆ₘ β₀ := by
        rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 hβκ) (isOrdinalM_mem hκ.1.1 hβ₀κ) with h | h | h
        · exact (isOrdinalM_mem hκ.1.1 hβ₀κ).1 _ h
        · rw [h]; exact subM_refl _
        · exact (hβmin β₀ h ⟨hβ₀κ, hFt_box⟩).elim
      have hβ_lt_tr : βfn t ∈ₘ (t ⬝ₘ r) := by
        rcases (ord_sub_iff (isOrdinalM_mem hκ.1.1 hβκ) (isOrdinalM_mem hκ.1.1 hβ₀κ)).mp hβ_le_β₀ with h | h
        · exact htr_inacc.2.1.1.1.1.1.1 β₀ hβ₀_lt _ h
        · exact h ▸ hβ₀_lt
      have hBox_lt : cardM (Box (βfn t)) ∈ₘ (t ⬝ₘ r) := by
        rw [← cardM_eq_self htr_inacc.2.1.1.1.1]
        exact cardM_lt_iff.mpr (cardLtM_powerset_inacc htr_inacc.2.1
          (cardLtM_prod htr_inacc.2.1.1.1 htr_inacc.2.1.2.1
            (cardLtM_prod htr_inacc.2.1.1.1 htr_inacc.2.1.2.1
              (cardLtM_of_mem_cardinal htr_inacc.2.1.1.1 hβ_lt_tr)
              (cardLtM_of_mem_cardinal htr_inacc.2.1.1.1 hβ_lt_tr))
            (cardLtM_of_mem_cardinal htr_inacc.2.1.1.1 hβ_lt_tr)))
      have hcode_mem : (enc (βfn t) ⬝ₘ F t) ∈ₘ cardM (Box (βfn t)) := appM_mem (henc_bij (βfn t) hβκ).1.1 hβbox
      exact ⟨hβ_lt_tr, hβbox, htr_inacc.2.1.1.1.1.1.1 _ hBox_lt _ hcode_mem⟩
    · exact (hno ⟨β₀, hβ₀κ, hFt_box⟩).elim
  -- Apply `rowbottom_regressive_tail` to `c1(t) = if t ∈ₘ incTuplesM m B_in then βfn t else 0`
  -- and `c2(t) = if t ∈ₘ incTuplesM m B_in then enc (βfn t) ⬝ₘ F t else 0`!
  let Kpos := κ \ₘ singM (emptyM M)
  have h0_lt_Kpos : ∀ x : M, x ∈ₘ Kpos → emptyM M ∈ₘ x := fun x hx => by
    obtain ⟨hxκ, hne⟩ := mem_sdiffM.mp hx
    rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem hκ.1.1 hxκ) with h | h | h
    · exact h
    · exact (hne (mem_singM.mpr h.symm)).elim
    · exact (notMem_emptyM _ h).elim
  let c1Fn : M → M := fun t => open Classical in if t ∈ₘ incTuplesM m B_in then βfn t else emptyM M
  have hc1_def : DefFn1 M c1Fn := by
    refine (((Def2.of_def1_left (Def1.mem_const (incTuplesM m B_in))).and hβfn_def).or
      ((Def2.of_def1_left (Def1.mem_const (incTuplesM m B_in)).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun t v => ?_
    dsimp only [c1Fn]; split_ifs with h
    · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) (fun ⟨_, e⟩ => e.symm), fun e => Or.inr ⟨h, e.symm⟩⟩
  have hc1_val : ∀ t : M, t ∈ₘ incTuplesM m κ → c1Fn t ∈ₘ κ := fun t _ => by
    dsimp only [c1Fn]; split_ifs with h
    · have htr := mem_inaccGtM.mp (hB_sub _ (appM_mem (mem_incTuplesM.mp h).1 hrm))
      exact hκ.1.1.1 _ htr.1 _ (hgood_t t h).1
    · exact h0κ
  let c1 := mkFuncM (incTuplesM m κ) hc1_def
  obtain ⟨H₁, hH₁U, hH₁_dep⟩ := rowbottom_regressive_tail hκ hU r hr m hm hrm c1 (isFuncM_mkFuncM hc1_def hc1_val) fun t ht => by
    have htκ : t ∈ₘ incTuplesM m κ := mem_incTuplesM.mpr
      ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht).1 (fun z hz => (mem_sdiffM.mp hz).1), (mem_incTuplesM.mp ht).2⟩
    rw [appM_mkFuncM hc1_def hc1_val htκ]; dsimp only [c1Fn]; split_ifs with h
    · exact (hgood_t t h).1
    · exact h0_lt_Kpos _ (appM_mem (mem_incTuplesM.mp ht).1 hrm)
  let codeFn : M → M := fun t => enc (βfn t) ⬝ₘ F t
  have hcode_def : DefFn1 M codeFn := defFn1_comp_pair (DefFn1.comp hβfn_def henc_def) hF_def defFn2_appM
  let c2Fn : M → M := fun t => open Classical in if t ∈ₘ incTuplesM m B_in then codeFn t else emptyM M
  have hc2_def : DefFn1 M c2Fn := by
    refine (((Def2.of_def1_left (Def1.mem_const (incTuplesM m B_in))).and hcode_def).or
      ((Def2.of_def1_left (Def1.mem_const (incTuplesM m B_in)).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun t v => ?_
    dsimp only [c2Fn]; split_ifs with h
    · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) (fun ⟨_, e⟩ => e.symm), fun e => Or.inr ⟨h, e.symm⟩⟩
  have hc2_val : ∀ t : M, t ∈ₘ incTuplesM m κ → c2Fn t ∈ₘ κ := fun t _ => by
    dsimp only [c2Fn]; split_ifs with h
    · have htr := mem_inaccGtM.mp (hB_sub _ (appM_mem (mem_incTuplesM.mp h).1 hrm))
      exact hκ.1.1.1 _ htr.1 _ (hgood_t t h).2.2
    · exact h0κ
  let c2 := mkFuncM (incTuplesM m κ) hc2_def
  obtain ⟨H₂, hH₂U, hH₂_dep⟩ := rowbottom_regressive_tail hκ hU r hr m hm hrm c2 (isFuncM_mkFuncM hc2_def hc2_val) fun t ht => by
    have htκ : t ∈ₘ incTuplesM m κ := mem_incTuplesM.mpr
      ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht).1 (fun z hz => (mem_sdiffM.mp hz).1), (mem_incTuplesM.mp ht).2⟩
    rw [appM_mkFuncM hc2_def hc2_val htκ]; dsimp only [c2Fn]; split_ifs with h
    · exact (hgood_t t h).2.2
    · exact h0_lt_Kpos _ (appM_mem (mem_incTuplesM.mp ht).1 hrm)
  let H := (B_in ∩ₘ H₁) ∩ₘ H₂
  refine ⟨H, inter_mem_U hκ hU.1 (inter_mem_U hκ hU.1 hB_U hH₁U) hH₂U,
    fun z hz => (mem_interM.mp (mem_interM.mp hz).1).1, fun t₁ t₂ ht₁ ht₂ hagr => ?_⟩
  have hsubB : H ⊆ₘ B_in := fun z hz => (mem_interM.mp (mem_interM.mp hz).1).1
  have hsub1 : H ⊆ₘ H₁ := fun z hz => (mem_interM.mp (mem_interM.mp hz).1).2
  have hsub2 : H ⊆ₘ H₂ := fun z hz => (mem_interM.mp hz).2
  have ht₁B : t₁ ∈ₘ incTuplesM m B_in := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₁).1 hsubB, (mem_incTuplesM.mp ht₁).2⟩
  have ht₂B : t₂ ∈ₘ incTuplesM m B_in := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₂).1 hsubB, (mem_incTuplesM.mp ht₂).2⟩
  have ht₁1 : t₁ ∈ₘ incTuplesM m H₁ := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₁).1 hsub1, (mem_incTuplesM.mp ht₁).2⟩
  have ht₂1 : t₂ ∈ₘ incTuplesM m H₁ := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₂).1 hsub1, (mem_incTuplesM.mp ht₂).2⟩
  have ht₁2 : t₁ ∈ₘ incTuplesM m H₂ := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₁).1 hsub2, (mem_incTuplesM.mp ht₁).2⟩
  have ht₂2 : t₂ ∈ₘ incTuplesM m H₂ := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₂).1 hsub2, (mem_incTuplesM.mp ht₂).2⟩
  have ht₁κ : t₁ ∈ₘ incTuplesM m κ := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₁B).1 (hU.1.1 B_in hB_U), (mem_incTuplesM.mp ht₁).2⟩
  have ht₂κ : t₂ ∈ₘ incTuplesM m κ := mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp ht₂B).1 (hU.1.1 B_in hB_U), (mem_incTuplesM.mp ht₂).2⟩
  have hβ_eq : βfn t₁ = βfn t₂ := by
    have h := hH₁_dep t₁ t₂ ht₁1 ht₂1 hagr
    rw [appM_mkFuncM hc1_def hc1_val ht₁κ, appM_mkFuncM hc1_def hc1_val ht₂κ] at h
    dsimp only [c1Fn] at h; split_ifs at h; exact h
  have hcode_eq : (enc (βfn t₁) ⬝ₘ F t₁) = (enc (βfn t₂) ⬝ₘ F t₂) := by
    have h := hH₂_dep t₁ t₂ ht₁2 ht₂2 hagr
    rw [appM_mkFuncM hc2_def hc2_val ht₁κ, appM_mkFuncM hc2_def hc2_val ht₂κ] at h
    dsimp only [c2Fn] at h; split_ifs at h; exact h
  rw [← hβ_eq] at hcode_eq
  have hβ₁κ : βfn t₁ ∈ₘ κ := hκ.1.1.1 _ (mem_inaccGtM.mp (hB_sub _ (appM_mem (mem_incTuplesM.mp ht₁B).1 hrm))).1 _ (hgood_t t₁ ht₁B).1
  exact (henc_bij (βfn t₁) hβ₁κ).1.2 (F t₁) (hgood_t t₁ ht₁B).2.1 (F t₂) (hβ_eq ▸ (hgood_t t₂ ht₂B).2.1) hcode_eq

/-! ### 2. Tail Levy Conditions, `qTail` Stabilization, and Finite-Subset Decision -/

/-- Levy parameter at tail index `k`: `d_lam` if `k = 0`, else `succCardM (γ ⬝ₘ predOrdM k)`. -/
noncomputable def lamTail (d_lam γ k : M) : M :=
  open Classical in
  if k = emptyM M then d_lam else succCardM (γ ⬝ₘ predOrdM k)

lemma defFn2_lamTail (d_lam : M) : DefFn2 M (lamTail d_lam) := by
  have hbr : DefFn2 M (fun γ k => succCardM (γ ⬝ₘ predOrdM k)) := by
    have h5 : Definable M (fun xs : Fin 5 → M => (predOrdM (xs 1) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = xs 4) ∧ succCardM (xs 4) = xs 2) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) defFn1_predOrdM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 4]) defFn2_appM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 2]) defFn1_succCardM))
    have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  refine (((Def3.of_def1_1 (Def1.eq_const (emptyM M))).and (Def3.of_def1_2 (Def1.eq_const d_lam))).or
    ((Def3.of_def1_1 (Def1.eq_const (emptyM M)).not).and hbr)).iff_of_equiv fun _ y z => by
    dsimp only [lamTail]; split_ifs with h
    · exact ⟨fun h' => h'.elim (fun ⟨_, e⟩ => e.symm) (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e.symm⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) And.right, fun e => Or.inr ⟨h, e⟩⟩

lemma lamTail_zero (d_lam γ : M) : lamTail d_lam γ (emptyM M) = d_lam := by
  dsimp only [lamTail]; simp

lemma lamTail_succ (d_lam γ : M) {k : M} (hk : k ∈ₘ omegaM M) :
    lamTail d_lam γ (succOrdM k) = succCardM (γ ⬝ₘ k) := by
  dsimp only [lamTail]
  have hne : succOrdM k ≠ emptyM M := fun h => notMem_emptyM k (h ▸ mem_succOrdM.mpr (Or.inl rfl))
  simp only [hne, ↓reduceIte]
  rw [predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hk)]

lemma lamTail_eq_of_agree {d_lam γ₁ γ₂ k : M} (hk : k ∈ₘ omegaM M)
    (hagr : ∀ j : M, j ∈ₘ k → (γ₁ ⬝ₘ j) = (γ₂ ⬝ₘ j)) :
    lamTail d_lam γ₁ k = lamTail d_lam γ₂ k := by
  rcases omegaM_eq_zero_or_succ hk with rfl | ⟨k', hk', rfl⟩
  · rw [lamTail_zero, lamTail_zero]
  · rw [lamTail_succ d_lam γ₁ hk', lamTail_succ d_lam γ₂ hk', hagr k' (mem_succOrdM.mpr (Or.inl rfl))]

lemma lamTail_isRegular {κ d_lam m γ k : M} (hd : IsRegularCardM d_lam)
    (hm : m ∈ₘ omegaM M) (hγ : γ ∈ₘ incTuplesM m (inaccGtM κ)) (hk : k ∈ₘ m) :
    IsRegularCardM (lamTail d_lam γ k) := by
  have hk_om : k ∈ₘ omegaM M := omegaM_isOrdinal.1 m hm k hk
  rcases omegaM_eq_zero_or_succ hk_om with rfl | ⟨k', hk', rfl⟩
  · rw [lamTail_zero]; exact hd
  · rw [lamTail_succ d_lam γ hk']
    have hk'm : k' ∈ₘ m := (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hk k' (mem_succOrdM.mpr (Or.inl rfl))
    exact succCardM_isRegular (mem_inaccGtM.mp (appM_mem (mem_incTuplesM.mp hγ).1 hk'm)).2.1.1.1

lemma lamTail_lt_entry {κ d_lam m γ k : M} (hd_lt : ∀ α : M, α ∈ₘ ranM γ → d_lam ∈ₘ α)
    (hm : m ∈ₘ omegaM M) (hγ : γ ∈ₘ incTuplesM m (inaccGtM κ)) (hk : k ∈ₘ m) :
    lamTail d_lam γ k ∈ₘ (γ ⬝ₘ k) := by
  have hk_om : k ∈ₘ omegaM M := omegaM_isOrdinal.1 m hm k hk
  rcases omegaM_eq_zero_or_succ hk_om with rfl | ⟨k', hk', rfl⟩
  · rw [lamTail_zero]; exact hd_lt _ (mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_incTuplesM.mp hγ).1 hk⟩)
  · rw [lamTail_succ d_lam γ hk']
    have hk'm : k' ∈ₘ m := (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hk k' (mem_succOrdM.mpr (Or.inl rfl))
    have hγk_inacc := (mem_inaccGtM.mp (appM_mem (mem_incTuplesM.mp hγ).1 hk)).2.1
    have hγk'_card := (mem_inaccGtM.mp (appM_mem (mem_incTuplesM.mp hγ).1 hk'm)).2.1.1.1.1
    exact succCardM_mem_inacc hγk_inacc hγk'_card ((mem_incTuplesM.mp hγ).2 k' (succOrdM k') hk'm hk (mem_succOrdM.mpr (Or.inl rfl)))

/-- Tail Levy condition `v` of length `len` for tuple `γ` (`v : len → colAllM κ` with
`∀ k ∈ₘ len, IsLevyCond (lamTail d_lam γ k) (γ ⬝ₘ k) (v ⬝ₘ k)`). -/
def IsTailCond (κ d_lam len γ v : M) : Prop :=
  IsFuncM v len (colAllM κ) ∧ ∀ k : M, k ∈ₘ len → IsLevyCond (lamTail d_lam γ k) (γ ⬝ₘ k) (v ⬝ₘ k)

lemma def3_isLevyCond : Def3 M (IsLevyCond (M := M)) := by
  have h1 : Def3 M (fun _ μ p => IsFuncM p (domM p) μ) := by
    have h4 : Definable M (fun xs : Fin 4 → M => domM (xs 2) = xs 3 ∧ IsFuncM (xs 2) (xs 3) (xs 1)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) defFn1_domM)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 1]) def3_isFuncM))
    exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  have h2 : Def3 M (fun lam μ p => domM p ⊆ₘ (μ ×ₘ lam)) := by
    have h5 : Definable M (fun xs : Fin 5 → M => (domM (xs 2) = xs 3 ∧ (xs 1 ×ₘ xs 0) = xs 4) ∧ xs 3 ⊆ₘ xs 4) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) defFn1_domM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 0, 4]) defFn2_prodM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) def2_subM))
    have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  have h3 : Def3 M (fun lam _ p => CardLtM (domM p) lam) := by
    have h4 : Definable M (fun xs : Fin 4 → M => domM (xs 2) = xs 3 ∧ CardLtM (xs 3) (xs 0)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) defFn1_domM)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) def2_cardLtM))
    exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  have h4 : Def3 M (fun _ _ p => ∀ α ξ : M, opairM α ξ ∈ₘ domM p →
      (α = emptyM M ∧ (p ⬝ₘ opairM α ξ) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (p ⬝ₘ opairM α ξ) ∈ₘ α)) := by
    have h1_p : Def1 M (fun p => ∀ α ξ : M, opairM α ξ ∈ₘ domM p →
        (α = emptyM M ∧ (p ⬝ₘ opairM α ξ) = emptyM M) ∨ (emptyM M ∈ₘ α ∧ (p ⬝ₘ opairM α ξ) ∈ₘ α)) := by
      have h3' : Definable M (fun xs : Fin 3 → M =>
          opairM (xs 1) (xs 2) ∈ₘ domM (xs 0) →
            (xs 1 = emptyM M ∧ (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) = emptyM M) ∨
            (emptyM M ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) ∈ₘ xs 1)) := by
        have hdom : Definable M (fun xs : Fin 3 → M => opairM (xs 1) (xs 2) ∈ₘ domM (xs 0)) := by
          have h5 : Definable M (fun xs : Fin 5 → M => (opairM (xs 1) (xs 2) = xs 3 ∧ domM (xs 0) = xs 4) ∧ xs 3 ∈ₘ xs 4) :=
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) defFn1_domM))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
          have h4' := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have hval0 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) = emptyM M) := by
          have h4' : Definable M (fun xs : Fin 4 → M => opairM (xs 1) (xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = emptyM M) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) (def2_of_def3_2 (emptyM M) defFn2_appM)))
          exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have hvallt : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ opairM (xs 1) (xs 2)) ∈ₘ xs 1) := by
          have h5 : Definable M (fun xs : Fin 5 → M => (opairM (xs 1) (xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = xs 4) ∧ xs 4 ∈ₘ xs 1) :=
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_opairM)).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 4]) defFn2_appM))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 1]) Def2.mem))
          have h4' := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact hdom.imp
          (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const (emptyM M)))).and hval0).or
            ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.const_mem (emptyM M)))).and hvallt))
      exact (Definable.all (Definable.all h3')).iff_of_equiv fun xs => by simp [Fin.snoc]
    exact Def3.of_def1_2 h1_p
  exact h1.and (h2.and (h3.and h4))

lemma def3_isTailCond (κ d_lam : M) : Def3 M (IsTailCond κ d_lam) := by
  have h1 : Def3 M (fun len _ v => IsFuncM v len (colAllM κ)) :=
    Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0]) (def2_of_def3_2 (colAllM κ) def3_isFuncM))
  have h2 : Def3 M (fun len γ v => ∀ k : M, k ∈ₘ len → IsLevyCond (lamTail d_lam γ k) (γ ⬝ₘ k) (v ⬝ₘ k)) := by
    have h7 : Definable M (fun xs : Fin 7 → M =>
        ((lamTail d_lam (xs 1) (xs 3) = xs 4 ∧ (xs 1 ⬝ₘ xs 3) = xs 5) ∧ (xs 2 ⬝ₘ xs 3) = xs 6) ∧
        IsLevyCond (xs 4) (xs 5) (xs 6)) :=
      (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3, 4]) (defFn2_lamTail d_lam))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3, 5]) defFn2_appM))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 6]) defFn2_appM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5, 6]) def3_isLevyCond))
    have h6 : Definable M (fun xs : Fin 6 → M =>
        (lamTail d_lam (xs 1) (xs 3) = xs 4 ∧ (xs 1 ⬝ₘ xs 3) = xs 5) ∧ IsLevyCond (xs 4) (xs 5) (xs 2 ⬝ₘ xs 3)) :=
      (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h5 : Definable M (fun xs : Fin 5 → M =>
        lamTail d_lam (xs 1) (xs 3) = xs 4 ∧ IsLevyCond (xs 4) (xs 1 ⬝ₘ xs 3) (xs 2 ⬝ₘ xs 3)) :=
      (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 0 → IsLevyCond (lamTail d_lam (xs 1) (xs 3)) (xs 1 ⬝ₘ xs 3) (xs 2 ⬝ₘ xs 3)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
        ((Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact h1.and h2

/-- Appending `x` at index `k` to a function `γ_pre` on `k ∈ₘ ωₘ`:
`snocSeqM k γ_pre x := insertM (opairM k x) γ_pre`. -/
noncomputable def snocSeqM (k γ_pre x : M) : M :=
  insertM (opairM k x) γ_pre

lemma defFn3_snocSeqM (k : M) : DefFn2 M (snocSeqM k) := by
  have h4 : Definable M (fun xs : Fin 4 → M => opairM k (xs 1) = xs 3 ∧ insertM (xs 3) (xs 0) = xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) (DefFn2.fix_left defFn2_opairM k))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0, 2]) defFn2_insertM))
  exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl

lemma snocSeqM_isFuncM {k A γ_pre x : M} (hk : k ∈ₘ omegaM M) (hγ : IsFuncM γ_pre k A) (hx : x ∈ₘ A) :
    IsFuncM (snocSeqM k γ_pre x) (succOrdM k) A := by
  have hk_not : ¬ (k ∈ₘ k) := mem_irreflM k
  refine ⟨fun z hz => ?_, fun i hi => ?_⟩
  · rcases mem_insertM.mp hz with rfl | hzg
    · exact mem_prodM.mpr ⟨k, mem_succOrdM.mpr (Or.inl rfl), x, hx, rfl⟩
    · rcases mem_prodM.mp (hγ.1 z hzg) with ⟨i, hi, y, hy, rfl⟩
      exact mem_prodM.mpr ⟨i, mem_succOrdM.mpr (Or.inr hi), y, hy, rfl⟩
  · rcases mem_succOrdM.mp hi with rfl | hik
    · refine ⟨x, hx, mem_insertM.mpr (Or.inl rfl), fun y' hy' => ?_⟩
      rcases mem_insertM.mp hy' with heq | hg'
      · exact (opairM_inj heq).2
      · rcases mem_prodM.mp (hγ.1 _ hg') with ⟨j, hjk, _, _, heq⟩
        have hkj : j = i := (opairM_inj heq).1.symm
        rw [hkj] at hjk; exact (hk_not hjk).elim
    · obtain ⟨y, hyA, hmem, huniq⟩ := hγ.2 i hik
      refine ⟨y, hyA, mem_insertM.mpr (Or.inr hmem), fun y' hy' => ?_⟩
      rcases mem_insertM.mp hy' with heq | hg'
      · exact (hk_not ((opairM_inj heq).1 ▸ hik)).elim
      · exact huniq y' hg'

lemma appM_snocSeqM_last {k A γ_pre x : M} (hk : k ∈ₘ omegaM M) (hγ : IsFuncM γ_pre k A) (hx : x ∈ₘ A) :
    (snocSeqM k γ_pre x ⬝ₘ k) = x :=
  appM_eq_of_mem (snocSeqM_isFuncM hk hγ hx) (mem_insertM.mpr (Or.inl rfl))

lemma appM_snocSeqM_lt {k A γ_pre x j : M} (hk : k ∈ₘ omegaM M) (hγ : IsFuncM γ_pre k A) (hx : x ∈ₘ A)
    (hj : j ∈ₘ k) : (snocSeqM k γ_pre x ⬝ₘ j) = (γ_pre ⬝ₘ j) :=
  appM_eq_of_mem (snocSeqM_isFuncM hk hγ hx) (mem_insertM.mpr (Or.inr (opairM_appM_mem hγ hj)))

lemma snocSeqM_strictInc {k A γ_pre x : M} (hk : k ∈ₘ omegaM M) (hγ : IsStrictIncSeqM k A γ_pre)
    (hx : x ∈ₘ A) (hgt : ∀ j : M, j ∈ₘ k → (γ_pre ⬝ₘ j) ∈ₘ x) :
    IsStrictIncSeqM (succOrdM k) A (snocSeqM k γ_pre x) := by
  refine ⟨snocSeqM_isFuncM hk hγ.1 hx, fun i₁ i₂ hi₁ hi₂ hlt => ?_⟩
  rcases mem_succOrdM.mp hi₂ with hi₂k | hi₂k
  · rw [hi₂k, appM_snocSeqM_last hk hγ.1 hx]
    rcases mem_succOrdM.mp hi₁ with hi₁k | hi₁k
    · exact (mem_irreflM _ (hi₁k.trans hi₂k.symm ▸ hlt)).elim
    · rw [appM_snocSeqM_lt hk hγ.1 hx hi₁k]; exact hgt i₁ hi₁k
  · have hi₁k : i₁ ∈ₘ k := (isOrdinalM_mem omegaM_isOrdinal hk).1 i₂ hi₂k i₁ hlt
    rw [appM_snocSeqM_lt hk hγ.1 hx hi₁k, appM_snocSeqM_lt hk hγ.1 hx hi₂k]
    exact hγ.2 i₁ i₂ hi₁k hi₂k hlt

lemma restrictM_snocSeqM {k A γ_pre x : M} (hk : k ∈ₘ omegaM M) (hγ : IsFuncM γ_pre k A) (hx : x ∈ₘ A) :
    restrictM (snocSeqM k γ_pre x) k = γ_pre :=
  func_extM (isFuncM_restrict (snocSeqM_isFuncM hk hγ hx) (fun _ hj => mem_succOrdM.mpr (Or.inr hj))) hγ fun j hj => by
    rw [appM_restrict (snocSeqM_isFuncM hk hγ hx) (fun _ h => mem_succOrdM.mpr (Or.inr h)) hj, appM_snocSeqM_lt hk hγ hx hj]

lemma snocSeqM_restrictM {k A γ : M} (hk : k ∈ₘ omegaM M) (hγ : IsFuncM γ (succOrdM k) A) :
    snocSeqM k (restrictM γ k) (γ ⬝ₘ k) = γ :=
  func_extM (snocSeqM_isFuncM hk (isFuncM_restrict hγ (fun _ h => mem_succOrdM.mpr (Or.inr h)))
    (appM_mem hγ (mem_succOrdM.mpr (Or.inl rfl)))) hγ fun j hj => by
    rcases mem_succOrdM.mp hj with rfl | hjk
    · exact appM_snocSeqM_last hk (isFuncM_restrict hγ (fun _ h => mem_succOrdM.mpr (Or.inr h)))
        (appM_mem hγ (mem_succOrdM.mpr (Or.inl rfl)))
    · rw [appM_snocSeqM_lt hk (isFuncM_restrict hγ (fun _ h => mem_succOrdM.mpr (Or.inr h)))
        (appM_mem hγ (mem_succOrdM.mpr (Or.inl rfl))) hjk,
        appM_restrict hγ (fun _ h => mem_succOrdM.mpr (Or.inr h)) hjk]

/-- **`qTail` Stabilization Lemma**: given coherent `qTail : incTuplesM (m+1) B_base → TailCond`,
there exists `B_q ∈ₘ U` (`B_q ⊆ₘ B_base`) such that for EVERY `k ∈ₘ ωₘ`, `(qTail γ) ⬝ₘ k`
depends ONLY on `restrictM γ k` (for all `γ ∈ₘ incTuplesM (succOrdM k) B_q`)! -/
theorem koepke_qTail_stabilize {κ U B_base d_lam : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hB_U : B_base ∈ₘ U) (hB_sub : B_base ⊆ₘ inaccGtM κ)
    (hd_reg : IsRegularCardM d_lam) (hd_lt : ∀ α : M, α ∈ₘ B_base → d_lam ∈ₘ α)
    {qTail : M → M} (hqTail_def : DefFn1 M qTail)
    (hqTail_cond : ∀ k γ : M, k ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM k) B_base →
      IsTailCond κ d_lam (succOrdM k) γ (qTail γ)) :
    ∃ B_q : M, B_q ∈ₘ U ∧ B_q ⊆ₘ B_base ∧
      ∀ k : M, k ∈ₘ omegaM M →
        ∀ γ₁ γ₂ : M, γ₁ ∈ₘ incTuplesM (succOrdM k) B_q → γ₂ ∈ₘ incTuplesM (succOrdM k) B_q →
          (∀ j : M, j ∈ₘ k → (γ₁ ⬝ₘ j) = (γ₂ ⬝ₘ j)) →
          ((qTail γ₁) ⬝ₘ k) = ((qTail γ₂) ⬝ₘ k) := by
  let goodH : M → M → Prop := fun k H =>
    H ∈ₘ U ∧ H ⊆ₘ B_base ∧ ∀ γ₁ γ₂ : M, γ₁ ∈ₘ incTuplesM (succOrdM k) H → γ₂ ∈ₘ incTuplesM (succOrdM k) H →
      (∀ j : M, j ∈ₘ k → (γ₁ ⬝ₘ j) = (γ₂ ⬝ₘ j)) → ((qTail γ₁) ⬝ₘ k) = ((qTail γ₂) ⬝ₘ k)
  have hgoodH_def : Def2 M goodH := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ((xs 2 ∈ₘ incTuplesM (succOrdM (xs 0)) (xs 1) ∧ xs 3 ∈ₘ incTuplesM (succOrdM (xs 0)) (xs 1)) ∧
          ∀ j : M, j ∈ₘ xs 0 → (xs 2 ⬝ₘ j) = (xs 3 ⬝ₘ j)) →
        ((qTail (xs 2)) ⬝ₘ xs 0) = ((qTail (xs 3)) ⬝ₘ xs 0)) := by
      have hm2 : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ incTuplesM (succOrdM (xs 0)) (xs 1)) := by
        have h6 : Definable M (fun xs : Fin 6 → M => (succOrdM (xs 0) = xs 4 ∧ incTuplesM (xs 4) (xs 1) = xs 5) ∧ xs 2 ∈ₘ xs 5) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) defFn1_succOrdM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 1, 5]) defFn2_incTuplesM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 5]) Def2.mem))
        have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hm3 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ incTuplesM (succOrdM (xs 0)) (xs 1)) := by
        have h6 : Definable M (fun xs : Fin 6 → M => (succOrdM (xs 0) = xs 4 ∧ incTuplesM (xs 4) (xs 1) = xs 5) ∧ xs 3 ∈ₘ xs 5) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) defFn1_succOrdM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 1, 5]) defFn2_incTuplesM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 5]) Def2.mem))
        have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hagr : Definable M (fun xs : Fin 4 → M => ∀ j : M, j ∈ₘ xs 0 → (xs 2 ⬝ₘ j) = (xs 3 ⬝ₘ j)) := by
        have h6 : Definable M (fun xs : Fin 6 → M => (xs 2 ⬝ₘ xs 4) = xs 5 ∧ (xs 3 ⬝ₘ xs 4) = xs 5) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 5]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 5]) defFn2_appM))
        have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ xs 0 → (xs 2 ⬝ₘ xs 4) = (xs 3 ⬝ₘ xs 4)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem)).imp
            ((Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; exact eq_comm)
        exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have hqeq : Definable M (fun xs : Fin 4 → M => ((qTail (xs 2)) ⬝ₘ xs 0) = ((qTail (xs 3)) ⬝ₘ xs 0)) := by
        have h7 : Definable M (fun xs : Fin 7 → M =>
            ((qTail (xs 2) = xs 4 ∧ qTail (xs 3) = xs 5) ∧ (xs 4 ⬝ₘ xs 0) = xs 6) ∧ (xs 5 ⬝ₘ xs 0) = xs 6) :=
          (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4]) hqTail_def)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 5]) hqTail_def))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0, 6]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 0, 6]) defFn2_appM))
        have h6 : Definable M (fun xs : Fin 6 → M =>
            (qTail (xs 2) = xs 4 ∧ qTail (xs 3) = xs 5) ∧ (xs 4 ⬝ₘ xs 0) = (xs 5 ⬝ₘ xs 0)) :=
          (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have h5 : Definable M (fun xs : Fin 5 → M =>
            qTail (xs 2) = xs 4 ∧ (xs 4 ⬝ₘ xs 0) = (qTail (xs 3) ⬝ₘ xs 0)) :=
          (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact ((hm2.and hm3).and hagr).imp hqeq
    have h3 : Definable M (fun xs : Fin 3 → M =>
        ∀ γ₂ : M, ((xs 2 ∈ₘ incTuplesM (succOrdM (xs 0)) (xs 1) ∧ γ₂ ∈ₘ incTuplesM (succOrdM (xs 0)) (xs 1)) ∧
          ∀ j : M, j ∈ₘ xs 0 → (xs 2 ⬝ₘ j) = (γ₂ ⬝ₘ j)) →
        ((qTail (xs 2)) ⬝ₘ xs 0) = ((qTail γ₂) ⬝ₘ xs 0)) :=
      (Definable.all h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Def2.of_def1_right (Def1.mem_const U)).and
      ((Def2.of_def1_right (Def1.of_def2_right B_base def2_subM)).and
        ((Definable.all h3).iff_of_equiv fun xs => by simp [Fin.snoc]))
  let Wfn : M → M := fun k => sepM U (Def1.of_def2_left k hgoodH_def)
  have hW_def : DefFn1 M Wfn := by
    have h3 : Def3 M (fun k W H => H ∈ₘ W ↔ H ∈ₘ U ∧ goodH k H) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const U)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hgoodH_def)))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun k W =>
      ⟨fun h => extM fun H => (mem_sepM _).trans (h H).symm, fun h H => by rw [← h]; exact mem_sepM _⟩
  obtain ⟨Wfam, hWfam_mem⟩ := image_exists hW_def (omegaM M)
  have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ H : M, H ∈ₘ W := fun W hW => by
    rcases (hWfam_mem W).mp hW with ⟨k, hk, rfl⟩
    obtain ⟨Hk, hHkU, hHk_sub, hHk_dep⟩ :=
      rowbottom_levyCond_regressive hκ hωκ hU hB_U hB_sub hk (mem_omegaM_succ hk) (mem_succOrdM.mpr (Or.inl rfl))
        (DefFn1.comp hqTail_def (DefFn2.fix_right defFn2_appM k)) fun γ hγ => by
          have hγ_inacc : γ ∈ₘ incTuplesM (succOrdM k) (inaccGtM κ) :=
            mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ).1 hB_sub, (mem_incTuplesM.mp hγ).2⟩
          have hd_ran : ∀ α : M, α ∈ₘ ranM γ → d_lam ∈ₘ α := fun α hα => by
            rcases mem_ranM.mp hα with ⟨j, hj⟩
            exact hd_lt α (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ).1.1 _ hj)).2
          exact ⟨lamTail d_lam γ k, (lamTail_isRegular hd_reg (mem_omegaM_succ hk) hγ_inacc (mem_succOrdM.mpr (Or.inl rfl))).1,
            lamTail_lt_entry hd_ran (mem_omegaM_succ hk) hγ_inacc (mem_succOrdM.mpr (Or.inl rfl)),
            (hqTail_cond k γ hk hγ).2 k (mem_succOrdM.mpr (Or.inl rfl))⟩
    exact ⟨Hk, (mem_sepM _).mpr ⟨hHkU, hHkU, hHk_sub, hHk_dep⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
  let Hfn : M → M := fun k => ch ⬝ₘ Wfn k
  have hHfn_def : DefFn1 M Hfn := DefFn1.comp hW_def (DefFn2.fix_left defFn2_appM ch)
  obtain ⟨Hcol, hHcol_mem⟩ := image_exists hHfn_def (omegaM M)
  have hHcol_U : Hcol ⊆ₘ U := fun X hX => by
    rcases (hHcol_mem X).mp hX with ⟨k, hk, rfl⟩
    exact ((mem_sepM _).mp (hch_mem (Wfn k) ((hWfam_mem _).mpr ⟨k, hk, rfl⟩))).1
  have hHcol_lt : CardLtM Hcol κ :=
    cardLtM_of_le_cardLtM hκ (cardLeM_imageM hHfn_def hHcol_mem) (cardLtM_of_mem_cardinal hκ hωκ)
  let B_q := B_base ∩ₘ sInterM κ Hcol
  refine ⟨B_q, inter_mem_U hκ hU.1 hB_U (sInter_mem_U hU.1 hHcol_U hHcol_lt),
    fun z hz => (mem_interM.mp hz).1, fun k hk γ₁ γ₂ hγ₁ hγ₂ hagr => ?_⟩
  have hsub_Hk : B_q ⊆ₘ Hfn k := fun z hz =>
    (mem_sInterM.mp (mem_interM.mp hz).2).2 (Hfn k) ((hHcol_mem _).mpr ⟨k, hk, rfl⟩)
  have hgoodk := ((mem_sepM _).mp (hch_mem (Wfn k) ((hWfam_mem _).mpr ⟨k, hk, rfl⟩))).2
  exact hgoodk.2.2 γ₁ γ₂
    (mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ₁).1 hsub_Hk, (mem_incTuplesM.mp hγ₁).2⟩)
    (mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ₂).1 hsub_Hk, (mem_incTuplesM.mp hγ₂).2⟩) hagr

/-! ### 3. Interleaved Tuples, All-Subsets Decision, and One-Stage Backward Induction -/

/-- Even projection `xProj m z` (`j ↦ z ⬝ₘ doubleM j` on `succOrdM m`). -/
noncomputable def xProj (m z : M) : M :=
  mkFuncM (succOrdM m) (DefFn1.comp defFn1_doubleM (DefFn2.fix_left defFn2_appM z))

/-- Odd projection `gProj m z` (`j ↦ z ⬝ₘ succOrdM (doubleM j)` on `succOrdM m`). -/
noncomputable def gProj (m z : M) : M :=
  mkFuncM (succOrdM m) (DefFn1.comp (DefFn1.comp defFn1_doubleM defFn1_succOrdM) (DefFn2.fix_left defFn2_appM z))

/-- Image `{z ⬝ₘ doubleM j | j ∈ₘ I}` for a subset `I ⊆ₘ succOrdM m`. -/
noncomputable def subImgM (z I : M) : M :=
  imageM I (DefFn1.comp defFn1_doubleM (DefFn2.fix_left defFn2_appM z))

lemma defFn2_subImgM : DefFn2 M (subImgM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ ∃ j : M, j ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ doubleM j) = xs 3) := by
    have h6 : Definable M (fun xs : Fin 6 → M => (xs 4 ∈ₘ xs 1 ∧ doubleM (xs 4) = xs 5) ∧ (xs 0 ⬝ₘ xs 5) = xs 3) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 1]) Def2.mem)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) defFn1_doubleM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 5, 3]) defFn2_appM))
    have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
      ((Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
  exact (Definable.all h4).iff_of_equiv fun xs => by
    simp [Fin.snoc]
    constructor
    · intro h; apply extM; intro y; rw [subImgM, mem_imageM]; exact (h y).symm
    · intro h y; change y ∈ₘ xs 2 ↔ _; rw [← h, subImgM, mem_imageM]

lemma doubleM_lt_doubleM_of_lt {a b : M} (_ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) (hab : a ∈ₘ b) :
    doubleM a ∈ₘ doubleM b := by
  have hP : Def1 M (fun k => a ∈ₘ k → doubleM a ∈ₘ doubleM k) :=
    (Def1.const_mem a).imp (Def1.comp_fn defFn1_doubleM (Def1.const_mem (doubleM a)))
  refine omegaM_ind hP (fun h => (notMem_emptyM _ h).elim) (fun k hk ih hlt => ?_) b hb hab
  rw [doubleM_succ hk]
  rcases mem_succOrdM.mp hlt with rfl | hak
  · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
  · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (ih hak))))

lemma succ_doubleM_lt_doubleM_of_lt {a b : M} (_ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) (hab : a ∈ₘ b) :
    succOrdM (doubleM a) ∈ₘ doubleM b := by
  have hP : Def1 M (fun k => a ∈ₘ k → succOrdM (doubleM a) ∈ₘ doubleM k) :=
    (Def1.const_mem a).imp (Def1.comp_fn defFn1_doubleM (Def1.const_mem (succOrdM (doubleM a))))
  refine omegaM_ind hP (fun h => (notMem_emptyM _ h).elim) (fun k hk ih hlt => ?_) b hb hab
  rw [doubleM_succ hk]
  rcases mem_succOrdM.mp hlt with rfl | hak
  · exact mem_succOrdM.mpr (Or.inl rfl)
  · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (ih hak))))

lemma xProj_inc {m A z : M} (hm : m ∈ₘ omegaM M)
    (hz : z ∈ₘ incTuplesM (doubleM (succOrdM m)) A) :
    xProj m z ∈ₘ incTuplesM (succOrdM m) A ∧
    ∀ j : M, j ∈ₘ succOrdM m → (xProj m z ⬝ₘ j) = (z ⬝ₘ doubleM j) := by
  have hzf := (mem_incTuplesM.mp hz).1
  have hval : ∀ j : M, j ∈ₘ succOrdM m → (z ⬝ₘ doubleM j) ∈ₘ A := fun j hj =>
    appM_mem hzf (doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) (mem_omegaM_succ hm) hj)
  refine ⟨mem_incTuplesM.mpr ⟨isFuncM_mkFuncM _ hval, fun j₁ j₂ hj₁ hj₂ hlt => ?_⟩, fun j hj => appM_mkFuncM _ hval hj⟩
  dsimp only [xProj]
  rw [appM_mkFuncM _ hval hj₁, appM_mkFuncM _ hval hj₂]
  have hj₁o := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₁ hj₁
  have hj₂o := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₂ hj₂
  exact (mem_incTuplesM.mp hz).2 _ _
    (doubleM_lt_doubleM_of_lt hj₁o (mem_omegaM_succ hm) hj₁)
    (doubleM_lt_doubleM_of_lt hj₂o (mem_omegaM_succ hm) hj₂)
    (doubleM_lt_doubleM_of_lt hj₁o hj₂o hlt)

lemma gProj_inc {m A z : M} (hm : m ∈ₘ omegaM M)
    (hz : z ∈ₘ incTuplesM (doubleM (succOrdM m)) A) :
    gProj m z ∈ₘ incTuplesM (succOrdM m) A ∧
    ∀ j : M, j ∈ₘ succOrdM m → (gProj m z ⬝ₘ j) = (z ⬝ₘ succOrdM (doubleM j)) := by
  have hzf := (mem_incTuplesM.mp hz).1
  have hval : ∀ j : M, j ∈ₘ succOrdM m → (z ⬝ₘ succOrdM (doubleM j)) ∈ₘ A := fun j hj =>
    appM_mem hzf (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) (mem_omegaM_succ hm) hj)
  refine ⟨mem_incTuplesM.mpr ⟨isFuncM_mkFuncM _ hval, fun j₁ j₂ hj₁ hj₂ hlt => ?_⟩, fun j hj => appM_mkFuncM _ hval hj⟩
  dsimp only [gProj]
  rw [appM_mkFuncM _ hval hj₁, appM_mkFuncM _ hval hj₂]
  have hj₁o := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₁ hj₁
  have hj₂o := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₂ hj₂
  have hlt1 : succOrdM (doubleM j₁) ∈ₘ doubleM j₂ := succ_doubleM_lt_doubleM_of_lt hj₁o hj₂o hlt
  have hlt2 : succOrdM (doubleM j₁) ∈ₘ succOrdM (doubleM j₂) := mem_succOrdM.mpr (Or.inr hlt1)
  exact (mem_incTuplesM.mp hz).2 _ _
    (succ_doubleM_lt_doubleM_of_lt hj₁o (mem_omegaM_succ hm) hj₁)
    (succ_doubleM_lt_doubleM_of_lt hj₂o (mem_omegaM_succ hm) hj₂) hlt2

lemma defFn1_xProj (m : M) : DefFn1 M (xProj m) := by
  have h3 : Def3 M (fun z f p => p ∈ₘ f ↔ ∃ j : M, j ∈ₘ succOrdM m ∧ opairM j (z ⬝ₘ doubleM j) = p) := by
    have h6 : Definable M (fun xs : Fin 6 → M =>
        ((xs 3 ∈ₘ succOrdM m ∧ doubleM (xs 3) = xs 4) ∧ (xs 0 ⬝ₘ xs 4) = xs 5) ∧ opairM (xs 3) (xs 5) = xs 2) :=
      (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const (succOrdM m)))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) defFn1_doubleM))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4, 5]) defFn2_appM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 5, 2]) defFn2_opairM))
    have h5 : Definable M (fun xs : Fin 5 → M => (xs 3 ∈ₘ succOrdM m ∧ doubleM (xs 3) = xs 4) ∧ opairM (xs 3) (xs 0 ⬝ₘ xs 4) = xs 2) :=
      (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ succOrdM m ∧ opairM (xs 3) (xs 0 ⬝ₘ doubleM (xs 3)) = xs 2) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have hr : Def3 M (fun z _ p => ∃ j : M, j ∈ₘ succOrdM m ∧ opairM j (z ⬝ₘ doubleM j) = p) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Def3.of_def2_12 Def2.mem.swap).iff hr
  exact (Def2.all_of_def3 h3).iff_of_equiv fun z f => by
    constructor
    · intro h; apply extM; intro p; rw [xProj, mem_mkFuncM]; exact (h p).symm
    · rintro rfl p; rw [xProj, mem_mkFuncM]

lemma defFn1_gProj (m : M) : DefFn1 M (gProj m) := by
  have h3 : Def3 M (fun z f p => p ∈ₘ f ↔ ∃ j : M, j ∈ₘ succOrdM m ∧ opairM j (z ⬝ₘ succOrdM (doubleM j)) = p) := by
    have h6 : Definable M (fun xs : Fin 6 → M =>
        ((xs 3 ∈ₘ succOrdM m ∧ succOrdM (doubleM (xs 3)) = xs 4) ∧ (xs 0 ⬝ₘ xs 4) = xs 5) ∧ opairM (xs 3) (xs 5) = xs 2) :=
      (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const (succOrdM m)))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) (DefFn1.comp defFn1_doubleM defFn1_succOrdM)))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4, 5]) defFn2_appM))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 5, 2]) defFn2_opairM))
    have h5 : Definable M (fun xs : Fin 5 → M => (xs 3 ∈ₘ succOrdM m ∧ succOrdM (doubleM (xs 3)) = xs 4) ∧ opairM (xs 3) (xs 0 ⬝ₘ xs 4) = xs 2) :=
      (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ succOrdM m ∧ opairM (xs 3) (xs 0 ⬝ₘ succOrdM (doubleM (xs 3))) = xs 2) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have hr : Def3 M (fun z _ p => ∃ j : M, j ∈ₘ succOrdM m ∧ opairM j (z ⬝ₘ succOrdM (doubleM j)) = p) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Def3.of_def2_12 Def2.mem.swap).iff hr
  exact (Def2.all_of_def3 h3).iff_of_equiv fun z f => by
    constructor
    · intro h; apply extM; intro p; rw [gProj, mem_mkFuncM]; exact (h p).symm
    · rintro rfl p; rw [gProj, mem_mkFuncM]

lemma isFiniteM_powerset_omegaM {n : M} (hn : n ∈ₘ omegaM M) : IsFiniteM (powersetM n) := by
  have hP : Def1 M (fun k => IsFiniteM (powersetM k)) := Def1.comp_fn defFn1_powersetM def1_isFiniteM
  refine omegaM_ind hP ?_ ?_ n hn
  · have h0 : powersetM (emptyM M) = insertM (emptyM M) (emptyM M) := extM fun X => by
      rw [mem_powersetM, mem_insertM]
      exact ⟨fun h => Or.inl (eq_emptyM_iff.mpr fun z hz => notMem_emptyM _ (h z hz)),
             fun h => h.elim (fun he z hz => (notMem_emptyM _ (he ▸ hz)).elim) (fun h0 => (notMem_emptyM _ h0).elim)⟩
    rw [h0]; exact isFiniteM_insert isFiniteM_empty
  · intro k hk ih
    have hsplit : powersetM (succOrdM k) = (powersetM k ∪ₘ imageM (powersetM k) (DefFn2.fix_left defFn2_insertM k)) := by
      apply extM; intro X
      rw [mem_powersetM, mem_unionM, mem_powersetM, mem_imageM]
      constructor
      · intro hX
        by_cases hkX : k ∈ₘ X
        · refine Or.inr ⟨X \ₘ singM k, mem_powersetM.mpr fun z hz => ?_, ?_⟩
          · obtain ⟨hzX, hzk⟩ := mem_sdiffM.mp hz
            exact (mem_succOrdM.mp (hX z hzX)).resolve_left (fun h => hzk (mem_singM.mpr h))
          · apply extM; intro z; rw [mem_insertM, mem_sdiffM, mem_singM]
            exact ⟨fun h => h.elim (· ▸ hkX) And.left, fun hzX => by by_cases hzk : z = k; exact Or.inl hzk; exact Or.inr ⟨hzX, hzk⟩⟩
        · exact Or.inl fun z hz => (mem_succOrdM.mp (hX z hz)).resolve_left (fun h => hkX (h ▸ hz))
      · rintro (hX | ⟨Y, hY, rfl⟩) z hz
        · exact mem_succOrdM.mpr (Or.inr (hX z hz))
        · exact (mem_insertM.mp hz).elim (fun h => mem_succOrdM.mpr (Or.inl h)) (fun h => mem_succOrdM.mpr (Or.inr (mem_powersetM.mp hY z h)))
    rw [hsplit]
    have himg_fin : IsFiniteM (imageM (powersetM k) (DefFn2.fix_left defFn2_insertM k)) := by
      have hle : CardLeM (imageM (powersetM k) (DefFn2.fix_left defFn2_insertM k)) (powersetM k) :=
        cardLeM_imageM (DefFn2.fix_left defFn2_insertM k) fun _ => mem_imageM _
      have hc := isFiniteM_iff_cardM_mem_omegaM.mp ih
      have hc_le : cardM (imageM (powersetM k) (DefFn2.fix_left defFn2_insertM k)) ⊆ₘ cardM (powersetM k) := cardM_le_iff.mpr hle
      exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
        rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal _).1).mp hc_le with h | h
        · exact omegaM_isOrdinal.1 _ hc _ h
        · exact h ▸ hc)
    exact isFiniteM_union ih himg_fin

/-- **All-Subsets Decision Helper**: given a dense, downward-closed decision relation `D` on
`finSubM (γ ⬝ₘ m) ×ₘ (ℙ_base.P ×ₘ TailCond) ×ₘ 2`, any starting `(u₀, v₀)` extends to `(u', v')`
and a truth-table `tt : powersetM (succOrdM m) → natToM M 2` deciding ALL `2^{m+1}` subsets
`subImgM z I` simultaneously! -/
lemma decideAllSubsets {κ d_lam m z D : M} {ℙ_base : ForcingPoset M}
    (hm : m ∈ₘ omegaM M) (hB : z ∈ₘ incTuplesM (doubleM (succOrdM m)) (inaccGtM κ))
    (hD_dense : ∀ x_set u v : M, x_set ∈ₘ finSubM (gProj m z ⬝ₘ m) →
      u ∈ₘ ℙ_base.P → IsTailCond κ d_lam (succOrdM m) (gProj m z) v →
      (∀ k : M, k ∈ₘ succOrdM m → True) →
      ∃ u' v' c : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
        IsTailCond κ d_lam (succOrdM m) (gProj m z) v' ∧
        (∀ k : M, k ∈ₘ succOrdM m → (v ⬝ₘ k) ⊆ₘ (v' ⬝ₘ k)) ∧
        c ∈ₘ natToM M 2 ∧ opairM (opairM x_set (opairM u' v')) c ∈ₘ D)
    (hD_down : ∀ x_set u v u' v' c : M,
      opairM (opairM x_set (opairM u v)) c ∈ₘ D →
      u' ∈ₘ ℙ_base.P → ple ℙ_base u' u →
      IsTailCond κ d_lam (succOrdM m) (gProj m z) v' →
      (∀ k : M, k ∈ₘ succOrdM m → (v ⬝ₘ k) ⊆ₘ (v' ⬝ₘ k)) →
      opairM (opairM x_set (opairM u' v')) c ∈ₘ D)
    {u₀ v₀ : M} (hu₀ : u₀ ∈ₘ ℙ_base.P) (hv₀ : IsTailCond κ d_lam (succOrdM m) (gProj m z) v₀) :
    ∃ u' v' tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u₀ ∧
      IsTailCond κ d_lam (succOrdM m) (gProj m z) v' ∧
      (∀ k : M, k ∈ₘ succOrdM m → (v₀ ⬝ₘ k) ⊆ₘ (v' ⬝ₘ k)) ∧
      IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
      ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
        opairM (opairM (subImgM z I) (opairM u' v')) (tt ⬝ₘ I) ∈ₘ D := by
  let γ := gProj m z
  have hγ_inc := gProj_inc hm hB
  have hγ_sub_κ : γ ⬝ₘ m ∈ₘ κ := (mem_inaccGtM.mp (appM_mem (mem_incTuplesM.mp hγ_inc.1).1 (mem_succOrdM.mpr (Or.inl rfl)))).1
  have hsubImg_fin : ∀ I : M, I ∈ₘ powersetM (succOrdM m) → subImgM z I ∈ₘ finSubM (γ ⬝ₘ m) := by
    intro I hI
    have hI_sub : I ⊆ₘ succOrdM m := mem_powersetM.mp hI
    have hI_fin : IsFiniteM I := isFiniteM_of_subM hI_sub (isFiniteM_iff_cardM_mem_omegaM.mpr
      (by rw [cardM_eq_self (omegaM_mem_isCardinal (mem_omegaM_succ hm))]; exact mem_omegaM_succ hm))
    refine mem_finSubM.mpr ⟨fun y hy => ?_, ?_⟩
    · rcases (mem_imageM _).mp hy with ⟨j, hjI, rfl⟩
      have hj : j ∈ₘ succOrdM m := hI_sub j hjI
      have hjo := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
      rw [hγ_inc.2 m (mem_succOrdM.mpr (Or.inl rfl))]
      have hlt : doubleM j ∈ₘ succOrdM (doubleM m) := by
        rcases mem_succOrdM.mp hj with rfl | hjm
        · exact mem_succOrdM.mpr (Or.inl rfl)
        · exact mem_succOrdM.mpr (Or.inr (doubleM_lt_doubleM_of_lt hjo hm hjm))
      exact (mem_incTuplesM.mp hB).2 _ _
        (doubleM_lt_doubleM_of_lt hjo (mem_omegaM_succ hm) hj)
        (succ_doubleM_lt_doubleM_of_lt hm (mem_omegaM_succ hm) (mem_succOrdM.mpr (Or.inl rfl))) hlt
    · have hle : CardLeM (subImgM z I) I :=
        cardLeM_imageM (DefFn1.comp defFn1_doubleM (DefFn2.fix_left defFn2_appM z)) fun _ => mem_imageM _
      have hc := isFiniteM_iff_cardM_mem_omegaM.mp hI_fin
      have hc_le : cardM (subImgM z I) ⊆ₘ cardM I := cardM_le_iff.mpr hle
      exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
        rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal _).1).mp hc_le with h | h
        · exact omegaM_isOrdinal.1 _ hc _ h
        · exact h ▸ hc)
  -- Enumerate `powersetM (succOrdM m)` by `N := cardM (powersetM (succOrdM m)) ∈ₘ ωₘ`, then `omegaM_ind`!
  let PS := powersetM (succOrdM m)
  have hPS_fin : IsFiniteM PS := isFiniteM_powerset_omegaM (mem_omegaM_succ hm)
  let N := cardM PS
  have hN_om : N ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hPS_fin
  obtain ⟨enum, henum⟩ := cardM_cardEq PS
  -- Prove by `omegaM_ind` on `n ∈ₘ ωₘ`: if `n ⊆ₘ N`, then `∃ u' v' f_tt, ...` deciding `enum ⬝ₘ i` for all `i ∈ₘ n`!
  have hStep : ∀ n : M, n ∈ₘ omegaM M → n ⊆ₘ N →
      ∃ u' v' f_tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u₀ ∧
        IsTailCond κ d_lam (succOrdM m) γ v' ∧
        (∀ k : M, k ∈ₘ succOrdM m → (v₀ ⬝ₘ k) ⊆ₘ (v' ⬝ₘ k)) ∧
        IsFuncM f_tt n (natToM M 2) ∧
        ∀ i : M, i ∈ₘ n → opairM (opairM (subImgM z (enum ⬝ₘ i)) (opairM u' v')) (f_tt ⬝ₘ i) ∈ₘ D := by
    have hP : Def1 M (fun n => n ⊆ₘ N →
        ∃ u' v' f_tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u₀ ∧
          IsTailCond κ d_lam (succOrdM m) γ v' ∧
          (∀ k : M, k ∈ₘ succOrdM m → (v₀ ⬝ₘ k) ⊆ₘ (v' ⬝ₘ k)) ∧
          IsFuncM f_tt n (natToM M 2) ∧
          ∀ i : M, i ∈ₘ n → opairM (opairM (subImgM z (enum ⬝ₘ i)) (opairM u' v')) (f_tt ⬝ₘ i) ∈ₘ D) := by
      -- Vars `0=n, 1=u', 2=v', 3=f_tt`:
      have hv_ext : Definable M (fun xs : Fin 4 → M => ∀ k : M, k ∈ₘ succOrdM m → (v₀ ⬝ₘ k) ⊆ₘ (xs 2 ⬝ₘ k)) := by
        have h7 : Definable M (fun xs : Fin 7 → M => ((v₀ ⬝ₘ xs 4) = xs 5 ∧ (xs 2 ⬝ₘ xs 4) = xs 6) ∧ xs 5 ⊆ₘ xs 6) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) (DefFn2.fix_left defFn2_appM v₀))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 6]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 6]) def2_subM))
        have h6 := (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ succOrdM m → (v₀ ⬝ₘ xs 4) ⊆ₘ (xs 2 ⬝ₘ xs 4)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const (succOrdM m)))).imp
            ((Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
        exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have hdec_all : Definable M (fun xs : Fin 4 → M =>
          ∀ i : M, i ∈ₘ xs 0 → opairM (opairM (subImgM z (enum ⬝ₘ i)) (opairM (xs 1) (xs 2))) (xs 3 ⬝ₘ i) ∈ₘ D) := by
        have hsub_enum : DefFn1 M (fun i => subImgM z (enum ⬝ₘ i)) :=
          DefFn1.comp (DefFn2.fix_left defFn2_appM enum) (DefFn2.fix_left defFn2_subImgM z)
        have h5 : Definable M (fun xs : Fin 5 → M =>
            xs 4 ∈ₘ xs 0 → opairM (opairM (subImgM z (enum ⬝ₘ xs 4)) (opairM (xs 1) (xs 2))) (xs 3 ⬝ₘ xs 4) ∈ₘ D) := by
          have hpair : DefFn2 M (fun a b => opairM a b) := defFn2_opairM
          have h9 : Definable M (fun xs : Fin 9 → M =>
              ((subImgM z (enum ⬝ₘ xs 4) = xs 5 ∧ opairM (xs 1) (xs 2) = xs 6) ∧
               (opairM (xs 5) (xs 6) = xs 7 ∧ (xs 3 ⬝ₘ xs 4) = xs 8)) ∧ opairM (xs 7) (xs 8) ∈ₘ D) := by
            have hopD : Def2 M (fun a b => opairM a b ∈ₘ D) := by
              have h3 : Definable M (fun ys : Fin 3 → M => opairM (ys 0) (ys 1) = ys 2 ∧ ys 2 ∈ₘ D) :=
                Definable.and defFn2_opairM (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const D)))
              exact (Definable.ex h3).iff_of_equiv fun ys => by simp [Fin.snoc]
            exact (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) hsub_enum)).and
                (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 6]) hpair))).and
              ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 6, 7]) hpair)).and
                (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 8]) defFn2_appM)))).and
              (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 8]) hopD))
          have h8 : Definable M (fun xs : Fin 8 → M =>
              ((subImgM z (enum ⬝ₘ xs 4) = xs 5 ∧ opairM (xs 1) (xs 2) = xs 6) ∧ opairM (xs 5) (xs 6) = xs 7) ∧
              opairM (xs 7) (xs 3 ⬝ₘ xs 4) ∈ₘ D) := (Definable.ex h9).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          have h7 : Definable M (fun xs : Fin 7 → M =>
              (subImgM z (enum ⬝ₘ xs 4) = xs 5 ∧ opairM (xs 1) (xs 2) = xs 6) ∧
              opairM (opairM (xs 5) (xs 6)) (xs 3 ⬝ₘ xs 4) ∈ₘ D) := (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          have h6 : Definable M (fun xs : Fin 6 → M =>
              subImgM z (enum ⬝ₘ xs 4) = xs 5 ∧
              opairM (opairM (xs 5) (opairM (xs 1) (xs 2))) (xs 3 ⬝ₘ xs 4) ∈ₘ D) := (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
          exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem)).imp
            ((Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
        exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M =>
          xs 1 ∈ₘ ℙ_base.P ∧ ple ℙ_base (xs 1) u₀ ∧
          IsTailCond κ d_lam (succOrdM m) γ (xs 2) ∧
          (∀ k : M, k ∈ₘ succOrdM m → (v₀ ⬝ₘ k) ⊆ₘ (xs 2 ⬝ₘ k)) ∧
          IsFuncM (xs 3) (xs 0) (natToM M 2) ∧
          ∀ i : M, i ∈ₘ xs 0 → opairM (opairM (subImgM z (enum ⬝ₘ i)) (opairM (xs 1) (xs 2))) (xs 3 ⬝ₘ i) ∈ₘ D) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.mem_const ℙ_base.P))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.of_def2_right u₀ (def2_ple ℙ_base)))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (def1_of_def3_01 (succOrdM m) γ (def3_isTailCond κ d_lam)))).and
        (hv_ext.and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) (def2_of_def3_2 (natToM M 2) def3_isFuncM))).and
        hdec_all))))
      have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h2 := (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Def1.of_def2_right N def2_subM).imp ((Definable.ex h2).iff_of_equiv fun xs => by simp [Fin.snoc])
    refine omegaM_ind hP ?_ ?_
    · intro _
      exact ⟨u₀, v₀, emptyM M, hu₀, ple_refl ℙ_base hu₀, hv₀, fun _ _ => subM_refl _,
        ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩,
        fun _ h => (notMem_emptyM _ h).elim⟩
    · intro n hn ih hsn_sub
      have hn_sub : n ⊆ₘ N := fun i hi => hsn_sub i (mem_succOrdM.mpr (Or.inr hi))
      have hnN : n ∈ₘ N := hsn_sub n (mem_succOrdM.mpr (Or.inl rfl))
      obtain ⟨u₁, v₁, f₁, hu₁, hu₁_le, hv₁, hv₁_le, hf₁, hf₁_dec⟩ := ih hn_sub
      obtain ⟨u₂, v₂, c, hu₂, hu₂_le, hv₂, hv₂_le, hc2, hdec_n⟩ :=
        hD_dense (subImgM z (enum ⬝ₘ n)) u₁ v₁ (hsubImg_fin _ (appM_mem henum.1.1 hnN)) hu₁ hv₁ (fun _ _ => trivial)
      let f₂ := snocSeqM n f₁ c
      refine ⟨u₂, v₂, f₂, hu₂, ple_trans ℙ_base hu₂_le hu₁_le, hv₂,
        fun k hk => subM_trans (hv₁_le k hk) (hv₂_le k hk), snocSeqM_isFuncM hn hf₁ hc2, fun i hi => ?_⟩
      rcases mem_succOrdM.mp hi with rfl | hin
      · rw [appM_snocSeqM_last hn hf₁ hc2]; exact hdec_n
      · rw [appM_snocSeqM_lt hn hf₁ hc2 hin]
        exact hD_down _ u₁ v₁ u₂ v₂ (f₁ ⬝ₘ i) (hf₁_dec i hin) hu₂ hu₂_le hv₂ hv₂_le
  obtain ⟨u', v', f_tt, hu', hu'_le, hv', hv'_le, hf_tt, hf_dec⟩ := hStep N hN_om (subM_refl N)
  -- Compose `f_tt` with `invFuncM enum PS` to get `tt : PS → natToM M 2`!
  let tt := compM f_tt (invFuncM enum PS) PS
  have hinv_bij : IsBijM (invFuncM enum PS) PS N := isBijM_invFuncM henum
  refine ⟨u', v', tt, hu', hu'_le, hv', hv'_le, isFuncM_compM hinv_bij.1.1 hf_tt, fun I hI => ?_⟩
  obtain ⟨i, hiN, rfl⟩ := henum.2 I hI
  have hinv_app : (invFuncM enum PS ⬝ₘ (enum ⬝ₘ i)) = i := by
    have hmem : opairM (enum ⬝ₘ i) i ∈ₘ invFuncM enum PS := by
      rw [invFuncM, mem_sepM]
      exact ⟨mem_prodM.mpr ⟨enum ⬝ₘ i, hI, i, mem_domM.mpr ⟨enum ⬝ₘ i, opairM_appM_mem henum.1.1 hiN⟩, rfl⟩,
        enum ⬝ₘ i, i, rfl, opairM_appM_mem henum.1.1 hiN⟩
    exact appM_eq_of_mem hinv_bij.1.1 hmem
  rw [appM_compM hinv_bij.1.1 hf_tt hI, hinv_app]
  exact hf_dec i hiN

end Collapse
end Erdos623
