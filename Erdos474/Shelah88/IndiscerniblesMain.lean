/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Indiscernibles

/-!
# Proof of Measurable-Cardinal Indiscernible Systems (`[Sh88]` Claim 2.7)

Combines `rowbottom_all_fin_hom`, `rowbottom_regressive_tail`, `club_mem_normal`,
`closure_points_isClub`, and `exists_tagged_closure` to prove `measurable_indiscernible_system`:
for any measurable cardinal `κ` with normal ultrafilter `U`, any tagged algebra `(κ, S)` of
cardinality `≤ ω₁`, any club `C ⊆ κ`, and any `α₀ < κ`, there exists a full `[Sh88]` Claim 2.7
indiscernible system `(δ, θ, N, h)` with `δ ∈ C` and `α₀ < δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Homogeneous, Regressive-Constant, Closed Measure-1 Set `H₁ ∈ U` -/

/-- Helper: given a finite subset `s ∈ finSubM κ` and `t = ordCollapseM s`, `t ∈ incTuplesM (cardM s) κ`
and `ranM t = s`. -/
lemma ordCollapseM_mem_incTuplesM {κ s : M} (hκ : IsOrdinalM κ) (hs : s ∈ₘ finSubM κ) :
    ordCollapseM s ∈ₘ incTuplesM (cardM s) κ ∧ ranM (ordCollapseM s) = s := by
  obtain ⟨hs_sub, hs_fin⟩ := mem_finSubM.mp hs
  have hspec := ordCollapseM_fin_dom hκ hs_sub hs_fin
  have hcs_ω : cardM s ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hs_fin
  have hran : ranM (ordCollapseM s) = s := by
    apply extM; intro y
    rw [mem_ranM]
    constructor
    · rintro ⟨i, hiy⟩
      exact (opairM_mem_prodM.mp (hspec.2.1.1.1.1 _ hiy)).2
    · intro hys
      obtain ⟨i, hi, heq⟩ := hspec.2.1.2 y hys
      exact ⟨i, heq ▸ opairM_appM_mem hspec.2.1.1.1 hi⟩
  have hfn_κ : IsFuncM (ordCollapseM s) (cardM s) κ :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hspec.2.1.1.1.1 p hp) with ⟨i, hi, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, hs_sub y hy⟩,
     fun i hi => by
      obtain ⟨y, hy, hiy, huniq⟩ := hspec.2.1.1.1.2 i hi
      exact ⟨y, hs_sub y hy, hiy, huniq⟩⟩
  refine ⟨mem_incTuplesM.mpr ⟨hfn_κ, fun i j hi hj hij => (hspec.2.2 i j hi hj).mp hij⟩, hran⟩

/-- Uniqueness of strictly increasing enumeration: if `t ∈ incTuplesM n H`, then `ordCollapseM (ranM t) = t`
and `cardM (ranM t) = n`. -/
lemma ordCollapseM_ranM_incTuplesM {κ H n t : M} (hκ : IsOrdinalM κ) (hH : H ⊆ₘ κ)
    (hn : n ∈ₘ omegaM M) (ht : t ∈ₘ incTuplesM n H) :
    ordCollapseM (ranM t) = t ∧ cardM (ranM t) = n := by
  obtain ⟨ht_fn, ht_inc⟩ := mem_incTuplesM.mp ht
  have hran_sub : ranM t ⊆ₘ κ := fun y hy => by
    rcases mem_ranM.mp hy with ⟨i, hiy⟩
    exact hH y (opairM_mem_prodM.mp (ht_fn.1 _ hiy)).2
  have ht_ran : IsFuncM t n (ranM t) :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (ht_fn.1 p hp) with ⟨i, hi, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hp⟩⟩,
     fun i hi => by
      obtain ⟨y, _, hiy, huniq⟩ := ht_fn.2 i hi
      exact ⟨y, mem_ranM.mpr ⟨i, hiy⟩, hiy, huniq⟩⟩
  have ht_inj : IsInjM t n (ranM t) := ⟨ht_ran, fun i hi j hj heq => by
    rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn) hi)
        (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn) hj) with hlt | rfl | hgt
    · exact (mem_irreflM _ (heq ▸ ht_inc i j hi hj hlt)).elim
    · rfl
    · exact (mem_irreflM _ (heq ▸ ht_inc j i hj hi hgt)).elim⟩
  have ht_bij : IsBijM t n (ranM t) := ⟨ht_inj, fun y hy => by
    rcases mem_ranM.mp hy with ⟨i, hiy⟩
    exact ⟨i, (opairM_mem_prodM.mp (ht_fn.1 _ hiy)).1, appM_eq_of_mem ht_ran hiy⟩⟩
  have hiso : IsOrdIsoM t n (ranM t) :=
    ⟨isOrdinalM_mem omegaM_isOrdinal hn, ht_bij, fun i j hi hj =>
      ⟨fun hij => ht_inc i j hi hj hij, fun hlt => by
        rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn) hi)
            (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn) hj) with h | rfl | h
        · exact h
        · exact (mem_irreflM _ hlt).elim
        · have hrev := ht_inc j i hj hi h
          have hti_ord := isOrdinalM_mem hκ (hH _ (appM_mem ht_fn hi))
          exact (mem_irreflM _ (hti_ord.1 _ hrev _ hlt)).elim⟩⟩
  have hcol_eq := ordCollapseM_eq_of_isOrdIsoM hκ hran_sub hiso
  have hcard : cardM (ranM t) = n := by
    have hce : CardEqM (ranM t) n := cardEqM_symm ⟨t, ht_bij⟩
    exact (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal hn)).mp
      (cardEqM_trans (cardM_cardEq _) hce)
  exact ⟨hcol_eq, hcard⟩

/-- Produces a measure-1 set `H₁ ∈ U` inside `C`, above `α₀`, closed under all `T`,
completely homogeneous for all equality/membership relations between `T`-operations on
strictly increasing tuples, and satisfying regressive-tail constancy for every `(p, r)`. -/
lemma exists_hom_regressive_set {κ U T C α₀ : M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hT_ops : IsTaggedOpsM κ T) (hT_card : CardLeM T (succCardM (omegaM M)))
    (hC : IsClubM κ C) (hα₀ : α₀ ∈ₘ κ) :
    ∃ H₁ : M, H₁ ∈ₘ U ∧ H₁ ⊆ₘ C ∧
      (∀ γ : M, γ ∈ₘ H₁ → α₀ ∈ₘ γ ∧ γ ≠ emptyM M ∧
        ∀ p : M, p ∈ₘ T → ∀ t : M, t ∈ₘ funsM (fstM p) γ → (sndM p ⬝ₘ t) ∈ₘ γ) ∧
      (∀ p₁ p₂ n t₁ t₂ : M, p₁ ∈ₘ T → p₂ ∈ₘ T → n ∈ₘ omegaM M →
        fstM p₁ = n → fstM p₂ = n →
        t₁ ∈ₘ incTuplesM n H₁ → t₂ ∈ₘ incTuplesM n H₁ →
        ((sndM p₁ ⬝ₘ t₁) = (sndM p₂ ⬝ₘ t₁) ↔ (sndM p₁ ⬝ₘ t₂) = (sndM p₂ ⬝ₘ t₂)) ∧
        ((sndM p₁ ⬝ₘ t₁) ∈ₘ (sndM p₂ ⬝ₘ t₁) ↔ (sndM p₁ ⬝ₘ t₂) ∈ₘ (sndM p₂ ⬝ₘ t₂))) ∧
      (∀ p r t₁ t₂ : M, p ∈ₘ T → r ∈ₘ fstM p →
        t₁ ∈ₘ incTuplesM (fstM p) H₁ → t₂ ∈ₘ incTuplesM (fstM p) H₁ →
        (sndM p ⬝ₘ t₁) ∈ₘ (t₁ ⬝ₘ r) →
        (∀ j : M, j ∈ₘ r → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) →
        (sndM p ⬝ₘ t₁) = (sndM p ⬝ₘ t₂)) := by
  have hκ_inacc : IsStronglyInaccessibleM κ := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_lt_κ : ω₁ ∈ₘ κ := by
    rcases ord_trichotomy hω₁_spec.1.1 hκ.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      -- `κ` is strongly inaccessible so `|𝒫(ω)| < κ`, while `ω₁ ≤ |𝒫(ω)|`!
      have hpow_lt : CardLtM (powersetM ω) κ := hκ_inacc.2.2 ω hωκ
      have hω_lt_P : CardLtM ω (powersetM ω) := cardLtM_powerset ω
      have hω_in_cP : ω ∈ₘ cardM (powersetM ω) := by
        have := cardM_lt_iff.mpr hω_lt_P; rwa [cardM_eq_self hω_inf.1] at this
      have hcP_lt_κ : cardM (powersetM ω) ∈ₘ κ := by
        rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hpow_lt
      rw [← heq] at hcP_lt_κ
      have hle := hω₁_spec.2.2.2 (cardM (powersetM ω)) hcP_lt_κ (cardM_isCardinal _)
      exact mem_irreflM ω (hle ω hω_in_cP)
    · exfalso
      have hle := hω₁_spec.2.2.2 κ hgt hκ.1
      exact mem_irreflM ω (hle ω hωκ)
  have hT_lt_κ : CardLtM T κ := cardLtM_of_le_cardLtM hκ hT_card (cardLtM_of_mem_cardinal hκ hω₁_lt_κ)
  -- Step 1: Build coloring `col : finSubM κ → powersetM ((T × T) × 2)` recording equality & membership on `ordCollapseM s`!
  let Base := prodM (prodM T T) (natToM M 2)
  let Lam := powersetM Base
  have hBase_le_ω₁ : CardLeM Base ω₁ :=
    cardLeM_prod hω₁_inf (cardLeM_prod hω₁_inf hT_card hT_card)
      (cardLeM_of_subM (subM_trans (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 2)) hω₁_inf.2))
  have hLam_lt_κ : CardLtM Lam κ := by
    have hBase_lt : CardLtM Base κ := cardLtM_of_le_cardLtM hκ hBase_le_ω₁ (cardLtM_of_mem_cardinal hκ hω₁_lt_κ)
    have hcB : cardM Base ∈ₘ κ := by rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hBase_lt
    have hpow_c := hκ_inacc.2.2 _ hcB
    obtain ⟨e, he_bij⟩ := cardM_cardEq Base
    have hmap : DefFn1 M (fun A => funcImgM (invFuncM e Base) A) :=
      DefFn2.fix_left defFn2_funcImgM (invFuncM e Base)
    have hrange : ∀ A : M, A ∈ₘ powersetM Base →
        funcImgM (invFuncM e Base) A ∈ₘ powersetM (cardM Base) := fun A hA =>
      mem_powersetM.mpr fun z hz => by
        rcases mem_funcImgM.mp hz with ⟨a, haA, rfl⟩
        exact appM_mem (isBijM_invFuncM he_bij).1.1 (mem_powersetM.mp hA a haA)
    let Φ := mkFuncM (powersetM Base) hmap
    have hΦ_inj : IsInjM Φ (powersetM Base) (powersetM (cardM Base)) := by
      refine ⟨isFuncM_mkFuncM hmap hrange, fun A₁ hA₁ A₂ hA₂ heq => ?_⟩
      rw [appM_mkFuncM hmap hrange hA₁, appM_mkFuncM hmap hrange hA₂] at heq
      apply extM; intro a
      constructor
      · intro ha1
        have hm : (invFuncM e Base ⬝ₘ a) ∈ₘ funcImgM (invFuncM e Base) A₂ :=
          heq ▸ mem_funcImgM.mpr ⟨a, ha1, rfl⟩
        rcases mem_funcImgM.mp hm with ⟨b, hb2, hba⟩
        exact (isBijM_invFuncM he_bij).1.2 b (mem_powersetM.mp hA₂ b hb2) a (mem_powersetM.mp hA₁ a ha1) hba ▸ hb2
      · intro ha2
        have hm : (invFuncM e Base ⬝ₘ a) ∈ₘ funcImgM (invFuncM e Base) A₁ :=
          heq.symm ▸ mem_funcImgM.mpr ⟨a, ha2, rfl⟩
        rcases mem_funcImgM.mp hm with ⟨b, hb1, hba⟩
        exact (isBijM_invFuncM he_bij).1.2 b (mem_powersetM.mp hA₁ b hb1) a (mem_powersetM.mp hA₂ a ha2) hba ▸ hb1
    exact cardLtM_of_le_cardLtM hκ ⟨Φ, hΦ_inj⟩ hpow_c
  -- Define `colRel s q`: `∃ t, t ∈ incTuplesM (cardM s) κ ∧ ranM t = s ∧ ...` (uniquely picks `t = ordCollapseM s`)!
  have hcolRel_def : Def2 M (fun s q =>
      ∃ t : M, t ∈ₘ incTuplesM (cardM s) κ ∧ ranM t = s ∧
        fstM (fstM (fstM q)) = cardM s ∧ fstM (sndM (fstM q)) = cardM s ∧
        ((sndM q = emptyM M ∧ (sndM (fstM (fstM q)) ⬝ₘ t) = (sndM (sndM (fstM q)) ⬝ₘ t)) ∨
         (sndM q = natToM M 1 ∧ (sndM (fstM (fstM q)) ⬝ₘ t) ∈ₘ (sndM (sndM (fstM q)) ⬝ₘ t)))) := by
    -- 0=s, 1=q, 2=t, 3=cardM s, 4=fst q, 5=fst 4 (p₁), 6=snd 4 (p₂), 7=snd 5 (f₁), 8=snd 6 (f₂), 9=f₁⬝t, 10=f₂⬝t, 11=snd q, 12=incTuplesM 3 κ
    have hbody : Definable M (fun xs : Fin 13 → M =>
        cardM (xs 0) = xs 3 ∧ incTuplesM (xs 3) κ = xs 12 ∧ xs 2 ∈ₘ xs 12 ∧ ranM (xs 2) = xs 0 ∧
        fstM (xs 1) = xs 4 ∧ fstM (xs 4) = xs 5 ∧ sndM (xs 4) = xs 6 ∧
        fstM (xs 5) = xs 3 ∧ fstM (xs 6) = xs 3 ∧
        sndM (xs 5) = xs 7 ∧ sndM (xs 6) = xs 8 ∧
        (xs 7 ⬝ₘ xs 2) = xs 9 ∧ (xs 8 ⬝ₘ xs 2) = xs 10 ∧ sndM (xs 1) = xs 11 ∧
        ((xs 11 = emptyM M ∧ xs 9 = xs 10) ∨ (xs 11 = natToM M 1 ∧ xs 9 ∈ₘ xs 10))) := by
      have c1 : Definable M (fun xs : Fin 13 → M => cardM (xs 0) = xs 3) :=
        defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)
      have c2 : Definable M (fun xs : Fin 13 → M => incTuplesM (xs 3) κ = xs 12) :=
        (DefFn2.fix_right defFn2_incTuplesM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 12)
      have c3 : Definable M (fun xs : Fin 13 → M => xs 2 ∈ₘ xs 12) := Definable.mem 2 12
      have c4 : Definable M (fun xs : Fin 13 → M => ranM (xs 2) = xs 0) :=
        defFn1_ranM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0)
      have c5 : Definable M (fun xs : Fin 13 → M => fstM (xs 1) = xs 4) :=
        defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)
      have c6 : Definable M (fun xs : Fin 13 → M => fstM (xs 4) = xs 5) :=
        defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)
      have c7 : Definable M (fun xs : Fin 13 → M => sndM (xs 4) = xs 6) :=
        defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 6)
      have c8 : Definable M (fun xs : Fin 13 → M => fstM (xs 5) = xs 3) :=
        defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3)
      have c9 : Definable M (fun xs : Fin 13 → M => fstM (xs 6) = xs 3) :=
        defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 3)
      have c10 : Definable M (fun xs : Fin 13 → M => sndM (xs 5) = xs 7) :=
        defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7)
      have c11 : Definable M (fun xs : Fin 13 → M => sndM (xs 6) = xs 8) :=
        defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 8)
      have c12 : Definable M (fun xs : Fin 13 → M => (xs 7 ⬝ₘ xs 2) = xs 9) :=
        defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 9)
      have c13 : Definable M (fun xs : Fin 13 → M => (xs 8 ⬝ₘ xs 2) = xs 10) :=
        defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 10)
      have c14 : Definable M (fun xs : Fin 13 → M => sndM (xs 1) = xs 11) :=
        defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 11)
      have c15 : Definable M (fun xs : Fin 13 → M =>
          (xs 11 = emptyM M ∧ xs 9 = xs 10) ∨ (xs 11 = natToM M 1 ∧ xs 9 ∈ₘ xs 10)) :=
        (((Def1.eq_const (emptyM M)).reindex (fun _ : Fin 1 => 11)).and (Definable.eq 9 10)).or
          (((Def1.eq_const (natToM M 1)).reindex (fun _ : Fin 1 => 11)).and (Definable.mem 9 10))
      exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and (c8.and (c9.and (c10.and
        (c11.and (c12.and (c13.and (c14.and c15)))))))))))))
    -- Quantify out 11 existential variables (indices 12 down to 2)
    have hex11 := Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex hbody))))))))))
    exact hex11.iff_of_equiv fun xs => by
      constructor
      · rintro ⟨t, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
        have h1' : cardM (xs 0) = v3 := h1
        have h2' : incTuplesM v3 κ = v12 := h2
        have h3' : t ∈ₘ v12 := h3
        have h4' : ranM t = xs 0 := h4
        have h5' : fstM (xs 1) = v4 := h5
        have h6' : fstM v4 = v5 := h6
        have h7' : sndM v4 = v6 := h7
        have h8' : fstM v5 = v3 := h8
        have h9' : fstM v6 = v3 := h9
        have h10' : sndM v5 = v7 := h10
        have h11' : sndM v6 = v8 := h11
        have h12' : (v7 ⬝ₘ t) = v9 := h12
        have h13' : (v8 ⬝ₘ t) = v10 := h13
        have h14' : sndM (xs 1) = v11 := h14
        have h15' : (v11 = emptyM M ∧ v9 = v10) ∨ (v11 = natToM M 1 ∧ v9 ∈ₘ v10) := h15
        refine ⟨t, by rw [h1', h2']; exact h3', h4', by rw [h5', h6', h8', h1'], by rw [h5', h7', h9', h1'], ?_⟩
        rw [h14', h5', h6', h7', h10', h11', h12', h13']; exact h15'
      · rintro ⟨t, ht, hran, hp1, hp2, htag⟩
        exact ⟨t, cardM (xs 0), fstM (xs 1), fstM (fstM (xs 1)), sndM (fstM (xs 1)),
          sndM (fstM (fstM (xs 1))), sndM (sndM (fstM (xs 1))),
          sndM (fstM (fstM (xs 1))) ⬝ₘ t, sndM (sndM (fstM (xs 1))) ⬝ₘ t,
          sndM (xs 1), incTuplesM (cardM (xs 0)) κ,
          rfl, rfl, ht, hran, rfl, rfl, rfl, hp1, hp2, rfl, rfl, rfl, rfl, rfl, htag⟩
  let colFn : M → M := fun s => sepM Base (Def1.of_def2_left s hcolRel_def)
  have hcolFn_def : DefFn1 M colFn := by
    have h3 : Def3 M (fun s y q => q ∈ₘ y ↔ q ∈ₘ Base ∧
        ∃ t : M, t ∈ₘ incTuplesM (cardM s) κ ∧ ranM t = s ∧
          fstM (fstM (fstM q)) = cardM s ∧ fstM (sndM (fstM q)) = cardM s ∧
          ((sndM q = emptyM M ∧ (sndM (fstM (fstM q)) ⬝ₘ t) = (sndM (sndM (fstM q)) ⬝ₘ t)) ∨
           (sndM q = natToM M 1 ∧ (sndM (fstM (fstM q)) ⬝ₘ t) ∈ₘ (sndM (sndM (fstM q)) ⬝ₘ t)))) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const Base)).and (Def3.of_def2_02 hcolRel_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun s y =>
      ⟨fun h => extM fun q => (mem_sepM (Def1.of_def2_left s hcolRel_def)).trans (h q).symm,
       fun h q => by rw [← h]; exact mem_sepM (Def1.of_def2_left s hcolRel_def)⟩
  let col := mkFuncM (finSubM κ) hcolFn_def
  have hcol_range : ∀ s : M, s ∈ₘ finSubM κ → colFn s ∈ₘ Lam := fun s _ =>
    mem_powersetM.mpr (sepM_sub _)
  have hcol_fn : IsFuncM col (finSubM κ) Lam := isFuncM_mkFuncM hcolFn_def hcol_range
  obtain ⟨H₀, hH₀_U, hH₀_hom⟩ := rowbottom_all_fin_hom hκ hωκ hU hLam_lt_κ hcol_fn
  -- Step 2: For each `(p, r) ∈ T × ω` with `r ∈ fstM p`, obtain `H_{p, r} ∈ U` via `rowbottom_regressive_tail`!
  let Kpos := κ \ₘ singM (emptyM M)
  have hRegEx : ∀ pr : M, pr ∈ₘ prodM T ω → ∃ H : M, H ∈ₘ U ∧
      (sndM pr ∈ₘ fstM (fstM pr) →
        ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM (fstM (fstM pr)) H → t₂ ∈ₘ incTuplesM (fstM (fstM pr)) H →
          (sndM (fstM pr) ⬝ₘ t₁) ∈ₘ (t₁ ⬝ₘ sndM pr) →
          (∀ j : M, j ∈ₘ sndM pr → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) →
          (sndM (fstM pr) ⬝ₘ t₁) = (sndM (fstM pr) ⬝ₘ t₂)) := by
    intro pr hpr
    rcases mem_prodM.mp hpr with ⟨p, hpT, r, hrω, rfl⟩
    simp only [fstM_opairM, sndM_opairM]
    by_cases hrm : r ∈ₘ fstM p
    · have hmω : fstM p ∈ₘ ω := (hT_ops p hpT).1
      -- Truncated regressive coloring `c(t) := if (sndM p ⬝ₘ t) ∈ (t ⬝ₘ r) then sndM p ⬝ₘ t else ∅`!
      let cVal : M → M := fun t =>
        open Classical in
        if (sndM p ⬝ₘ t) ∈ₘ (t ⬝ₘ r) then (sndM p ⬝ₘ t) else emptyM M
      have hcVal_def : DefFn1 M cVal := by
        have hcond : Def1 M (fun t => (sndM p ⬝ₘ t) ∈ₘ (t ⬝ₘ r)) := by
          have h3 : Definable M (fun xs : Fin 3 → M => (sndM p ⬝ₘ xs 0) = xs 1 ∧ (xs 0 ⬝ₘ r) = xs 2 ∧ xs 1 ∈ₘ xs 2) :=
            ((DefFn2.fix_left defFn2_appM (sndM p)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
              (((DefFn2.fix_right defFn2_appM r).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
                (Definable.mem 1 2))
          exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by
               have h1' : (sndM p ⬝ₘ xs 0) = a := h1
               have h2' : (xs 0 ⬝ₘ r) = b := h2
               have h3' : a ∈ₘ b := h3
               dsimp only; rw [h1', h2']; exact h3',
             fun h => ⟨sndM p ⬝ₘ xs 0, xs 0 ⬝ₘ r, rfl, rfl, h⟩⟩
        exact (((Def2.of_def1_left hcond).and (DefFn2.fix_left defFn2_appM (sndM p))).or
          ((Def2.of_def1_left hcond.not).and
            (Def2.of_def1_right ((Def1.eq_const (emptyM M)).iff_of_equiv fun _ => eq_comm)))).iff_of_equiv fun t y => by
          dsimp only [cVal]
          by_cases hc : (sndM p ⬝ₘ t) ∈ₘ (t ⬝ₘ r)
          · simp [hc]
          · simp [hc, eq_comm]
      have h0κ : emptyM M ∈ₘ κ := hκ.2 _ (natToM_mem_omegaM 0)
      have hc_range : ∀ t : M, t ∈ₘ incTuplesM (fstM p) κ → cVal t ∈ₘ κ := fun t ht => by
        dsimp only [cVal]
        split_ifs with hc
        · exact appM_mem (hT_ops p hpT).2 (mem_funsM.mpr (mem_incTuplesM.mp ht).1)
        · exact h0κ
      let c := mkFuncM (incTuplesM (fstM p) κ) hcVal_def
      have hc_fn : IsFuncM c (incTuplesM (fstM p) κ) κ := isFuncM_mkFuncM hcVal_def hc_range
      have hc_reg : ∀ t : M, t ∈ₘ incTuplesM (fstM p) Kpos → (c ⬝ₘ t) ∈ₘ (t ⬝ₘ r) := fun t ht => by
        have ht_κ : t ∈ₘ incTuplesM (fstM p) κ :=
          mem_incTuplesM.mpr ⟨⟨fun q hq => by
              rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 q hq) with ⟨i, hi, y, hy, rfl⟩
              exact opairM_mem_prodM.mpr ⟨hi, (mem_sdiffM.mp hy).1⟩,
            fun i hi => by
              obtain ⟨y, hy, hiy, huniq⟩ := (mem_incTuplesM.mp ht).1.2 i hi
              exact ⟨y, (mem_sdiffM.mp hy).1, hiy, huniq⟩⟩, (mem_incTuplesM.mp ht).2⟩
        rw [appM_mkFuncM hcVal_def hc_range ht_κ]
        dsimp only [cVal]
        split_ifs with hc
        · exact hc
        · have htr_pos : (t ⬝ₘ r) ∈ₘ Kpos := appM_mem (mem_incTuplesM.mp ht).1 hrm
          have htr_ord : IsOrdinalM (t ⬝ₘ r) := isOrdinalM_mem hκ.1.1 (mem_sdiffM.mp htr_pos).1
          rcases ord_trichotomy isOrdinalM_empty htr_ord with hlt | heq | hgt
          · exact hlt
          · exact ((mem_sdiffM.mp htr_pos).2 (mem_singM.mpr heq.symm)).elim
          · exact (notMem_emptyM _ hgt).elim
      obtain ⟨H, hHU, hHconst⟩ := rowbottom_regressive_tail hκ hU r hrω (fstM p) hmω hrm c hc_fn hc_reg
      have hH_sub_κ : H ⊆ₘ κ := hU.1.1 H hHU
      -- Intersect with `H₀` so homogeneity ensures `(sndM p ⬝ₘ t₁) ∈ (t₁ ⬝ₘ r) ↔ (sndM p ⬝ₘ t₂) ∈ (t₂ ⬝ₘ r)`!
      -- Wait: if `(sndM p ⬝ₘ t₁) ∈ (t₁ ⬝ₘ r)`, then `c(t₁) = sndM p ⬝ₘ t₁`; and if `c(t₂) = c(t₁)`, what if `(sndM p ⬝ₘ t₂) ∉ (t₂ ⬝ₘ r)`?
      -- By homogeneity of `H₀`: compare `t₁` and `t₂` using `H ∩ H₀`! Even simpler: apply `hH₀_hom`!
      -- Wait: `(sndM p ⬝ₘ t) ∈ (t ⬝ₘ r)` is ALREADY decided uniformly on `H₀`? Only if `tagProj ∈ T`, which we don't assume in `exists_hom_regressive_set`!
      -- Easy: use `rowbottom_fin_hom` on the 2-valued indicator `t ↦ if (sndM p ⬝ₘ t) ∈ (t ⬝ₘ r) then 1 else 0`!
      let indVal : M → M := fun t =>
        open Classical in
        if (sndM p ⬝ₘ t) ∈ₘ (t ⬝ₘ r) then natToM M 1 else emptyM M
      have hindVal_def : DefFn1 M indVal := by
        have hcond : Def1 M (fun t => (sndM p ⬝ₘ t) ∈ₘ (t ⬝ₘ r)) := by
          have h3 : Definable M (fun xs : Fin 3 → M => (sndM p ⬝ₘ xs 0) = xs 1 ∧ (xs 0 ⬝ₘ r) = xs 2 ∧ xs 1 ∈ₘ xs 2) :=
            ((DefFn2.fix_left defFn2_appM (sndM p)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
              (((DefFn2.fix_right defFn2_appM r).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
                (Definable.mem 1 2))
          exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by
               have h1' : (sndM p ⬝ₘ xs 0) = a := h1
               have h2' : (xs 0 ⬝ₘ r) = b := h2
               have h3' : a ∈ₘ b := h3
               dsimp only; rw [h1', h2']; exact h3',
             fun h => ⟨sndM p ⬝ₘ xs 0, xs 0 ⬝ₘ r, rfl, rfl, h⟩⟩
        exact (((Def2.of_def1_left hcond).and
              (Def2.of_def1_right ((Def1.eq_const (natToM M 1)).iff_of_equiv fun _ => eq_comm))).or
            ((Def2.of_def1_left hcond.not).and
              (Def2.of_def1_right ((Def1.eq_const (emptyM M)).iff_of_equiv fun _ => eq_comm)))).iff_of_equiv fun t y => by
          dsimp only [indVal]
          by_cases hc : (sndM p ⬝ₘ t) ∈ₘ (t ⬝ₘ r)
          · simp [hc, eq_comm]
          · simp [hc, eq_comm]
      have hind_range : ∀ t : M, t ∈ₘ incTuplesM (fstM p) κ → indVal t ∈ₘ natToM M 2 := fun t _ => by
        dsimp only [indVal]
        split_ifs
        · exact mem_succOrdM.mpr (Or.inl rfl)
        · exact mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
      have h2_lt_κ : CardLtM (natToM M 2) κ :=
        cardLtM_of_mem_cardinal hκ (hκ.1.1.1 ω hωκ _ (natToM_mem_omegaM 2))
      obtain ⟨H', v', hH'U, _, hH'hom⟩ := rowbottom_fin_hom hκ hU h2_lt_κ (fstM p) hmω
        (mkFuncM (incTuplesM (fstM p) κ) hindVal_def) (isFuncM_mkFuncM hindVal_def hind_range)
      refine ⟨H ∩ₘ H', inter_mem_U hκ hU.1 hHU hH'U, fun _ t₁ t₂ ht₁ ht₂ hreg₁ hag => ?_⟩
      have hsub_inc : ∀ t A B : M, A ⊆ₘ B → t ∈ₘ incTuplesM (fstM p) A → t ∈ₘ incTuplesM (fstM p) B :=
        fun t A B hAB ht => mem_incTuplesM.mpr
          ⟨⟨fun q hq => by
              rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 q hq) with ⟨i, hi, y, hy, rfl⟩
              exact opairM_mem_prodM.mpr ⟨hi, hAB y hy⟩,
            fun i hi => by
              obtain ⟨y, hy, hiy, huniq⟩ := (mem_incTuplesM.mp ht).1.2 i hi
              exact ⟨y, hAB y hy, hiy, huniq⟩⟩, (mem_incTuplesM.mp ht).2⟩
      have ht₁H : t₁ ∈ₘ incTuplesM (fstM p) H := hsub_inc t₁ _ H (fun _ h => (mem_interM.mp h).1) ht₁
      have ht₂H : t₂ ∈ₘ incTuplesM (fstM p) H := hsub_inc t₂ _ H (fun _ h => (mem_interM.mp h).1) ht₂
      have ht₁H' : t₁ ∈ₘ incTuplesM (fstM p) H' := hsub_inc t₁ _ H' (fun _ h => (mem_interM.mp h).2) ht₁
      have ht₂H' : t₂ ∈ₘ incTuplesM (fstM p) H' := hsub_inc t₂ _ H' (fun _ h => (mem_interM.mp h).2) ht₂
      have ht₁κ : t₁ ∈ₘ incTuplesM (fstM p) κ := hsub_inc t₁ H κ hH_sub_κ ht₁H
      have ht₂κ : t₂ ∈ₘ incTuplesM (fstM p) κ := hsub_inc t₂ H κ hH_sub_κ ht₂H
      have hreg₂ : (sndM p ⬝ₘ t₂) ∈ₘ (t₂ ⬝ₘ r) := by
        have h1 := (hH'hom t₁ ht₁H').trans (hH'hom t₂ ht₂H').symm
        rw [appM_mkFuncM hindVal_def hind_range ht₁κ, appM_mkFuncM hindVal_def hind_range ht₂κ] at h1
        dsimp only [indVal] at h1
        by_contra hnot
        simp only [hreg₁, ↓reduceIte, hnot] at h1
        have h0in1 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
        exact notMem_emptyM (emptyM M) (h1 ▸ h0in1)
      have hceq := hHconst t₁ t₂ ht₁H ht₂H hag
      rw [appM_mkFuncM hcVal_def hc_range ht₁κ, appM_mkFuncM hcVal_def hc_range ht₂κ] at hceq
      simpa [cVal, hreg₁, hreg₂] using hceq
    · exact ⟨κ, hU.1.2.2.1, fun h => (hrm h).elim⟩
  -- Collect one `H_{p, r} ∈ U` per `(p, r) ∈ T × ω` via Choice, and intersect with `H₀`, `C`, `C_cl`, `Kpos`!
  have hgoodReg_def : Def2 M (fun pr H => H ∈ₘ U ∧
      (sndM pr ∈ₘ fstM (fstM pr) →
        ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM (fstM (fstM pr)) H → t₂ ∈ₘ incTuplesM (fstM (fstM pr)) H →
          (sndM (fstM pr) ⬝ₘ t₁) ∈ₘ (t₁ ⬝ₘ sndM pr) →
          (∀ j : M, j ∈ₘ sndM pr → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) →
          (sndM (fstM pr) ⬝ₘ t₁) = (sndM (fstM pr) ⬝ₘ t₂))) := by
    -- Definable predicate on `(pr, H)`!
    have h4 : Definable M (fun xs : Fin 4 → M =>
        -- 0=pr, 1=H, 2=t₁, 3=t₂
        sndM (xs 0) ∈ₘ fstM (fstM (xs 0)) →
        xs 2 ∈ₘ incTuplesM (fstM (fstM (xs 0))) (xs 1) →
        xs 3 ∈ₘ incTuplesM (fstM (fstM (xs 0))) (xs 1) →
        (sndM (fstM (xs 0)) ⬝ₘ xs 2) ∈ₘ (xs 2 ⬝ₘ sndM (xs 0)) →
        (∀ j : M, j ∈ₘ sndM (xs 0) → (xs 2 ⬝ₘ j) = (xs 3 ⬝ₘ j)) →
        (sndM (fstM (xs 0)) ⬝ₘ xs 2) = (sndM (fstM (xs 0)) ⬝ₘ xs 3)) := by
      have ha : Definable M (fun xs : Fin 4 → M => sndM (xs 0) ∈ₘ fstM (fstM (xs 0))) := by
        have h7 : Definable M (fun ys : Fin 7 → M =>
            fstM (ys 0) = ys 4 ∧ fstM (ys 4) = ys 5 ∧ sndM (ys 0) = ys 6 ∧ ys 6 ∈ₘ ys 5) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
              ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6)).and
                (Definable.mem 6 5)))
        exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : fstM (xs 0) = a := h1; have h2' : fstM a = b := h2
             have h3' : sndM (xs 0) = c := h3; have h4' : c ∈ₘ b := h4
             rw [h3', h1', h2']; exact h4',
           fun h => ⟨fstM (xs 0), fstM (fstM (xs 0)), sndM (xs 0), rfl, rfl, rfl, h⟩⟩
      have hinc2 : Definable M (fun xs : Fin 4 → M =>
          xs 2 ∈ₘ incTuplesM (fstM (fstM (xs 0))) (xs 1)) := by
        have h7 : Definable M (fun ys : Fin 7 → M =>
            fstM (ys 0) = ys 4 ∧ fstM (ys 4) = ys 5 ∧ incTuplesM (ys 5) (ys 1) = ys 6 ∧ ys 2 ∈ₘ ys 6) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
              ((defFn2_incTuplesM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 6)).and
                (Definable.mem 2 6)))
        exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : fstM (xs 0) = a := h1; have h2' : fstM a = b := h2
             have h3' : incTuplesM b (xs 1) = c := h3; have h4' : xs 2 ∈ₘ c := h4
             rw [h1', h2', h3']; exact h4',
           fun h => ⟨fstM (xs 0), fstM (fstM (xs 0)), incTuplesM (fstM (fstM (xs 0))) (xs 1), rfl, rfl, rfl, h⟩⟩
      have hinc3 : Definable M (fun xs : Fin 4 → M =>
          xs 3 ∈ₘ incTuplesM (fstM (fstM (xs 0))) (xs 1)) := by
        have h7 : Definable M (fun ys : Fin 7 → M =>
            fstM (ys 0) = ys 4 ∧ fstM (ys 4) = ys 5 ∧ incTuplesM (ys 5) (ys 1) = ys 6 ∧ ys 3 ∈ₘ ys 6) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
              ((defFn2_incTuplesM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 6)).and
                (Definable.mem 3 6)))
        exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : fstM (xs 0) = a := h1; have h2' : fstM a = b := h2
             have h3' : incTuplesM b (xs 1) = c := h3; have h4' : xs 3 ∈ₘ c := h4
             rw [h1', h2', h3']; exact h4',
           fun h => ⟨fstM (xs 0), fstM (fstM (xs 0)), incTuplesM (fstM (fstM (xs 0))) (xs 1), rfl, rfl, rfl, h⟩⟩
      have hreg : Definable M (fun xs : Fin 4 → M => (sndM (fstM (xs 0)) ⬝ₘ xs 2) ∈ₘ (xs 2 ⬝ₘ sndM (xs 0))) := by
        have h9 : Definable M (fun ys : Fin 9 → M =>
            fstM (ys 0) = ys 4 ∧ sndM (ys 4) = ys 5 ∧ (ys 5 ⬝ₘ ys 2) = ys 6 ∧
            sndM (ys 0) = ys 7 ∧ (ys 2 ⬝ₘ ys 7) = ys 8 ∧ ys 6 ∈ₘ ys 8) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 6)).and
                ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 7)).and
                  ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8)).and
                    (Definable.mem 6 8)))))
        exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9))))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6⟩ => by
             have h1' : fstM (xs 0) = a := h1; have h2' : sndM a = b := h2
             have h3' : (b ⬝ₘ xs 2) = c := h3; have h4' : sndM (xs 0) = d := h4
             have h5' : (xs 2 ⬝ₘ d) = e := h5; have h6' : c ∈ₘ e := h6
             rw [h1', h2', h3', h4', h5']; exact h6',
           fun h => ⟨fstM (xs 0), sndM (fstM (xs 0)), sndM (fstM (xs 0)) ⬝ₘ xs 2,
             sndM (xs 0), xs 2 ⬝ₘ sndM (xs 0), rfl, rfl, rfl, rfl, rfl, h⟩⟩
      have hag : Definable M (fun xs : Fin 4 → M => ∀ j : M, j ∈ₘ sndM (xs 0) → (xs 2 ⬝ₘ j) = (xs 3 ⬝ₘ j)) := by
        have h5a : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ sndM (ys 0)) := by
          have h6 : Definable M (fun zs : Fin 6 → M => sndM (zs 0) = zs 5 ∧ zs 4 ∈ₘ zs 5) :=
            (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5)).and (Definable.mem 4 5)
          exact (Definable.ex h6).iff_of_equiv fun ys => ⟨fun ⟨_a, h1, h2⟩ => h1 ▸ h2, fun h => ⟨sndM (ys 0), rfl, h⟩⟩
        have h5b : Definable M (fun ys : Fin 5 → M => (ys 2 ⬝ₘ ys 4) = (ys 3 ⬝ₘ ys 4)) := by
          have h6 : Definable M (fun zs : Fin 6 → M => (zs 2 ⬝ₘ zs 4) = zs 5 ∧ (zs 3 ⬝ₘ zs 4) = zs 5) :=
            (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)).and
              (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5))
          exact (Definable.ex h6).iff_of_equiv fun ys =>
            ⟨fun ⟨_a, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨ys 2 ⬝ₘ ys 4, rfl, h.symm⟩⟩
        exact Definable.all (h5a.imp h5b)
      have heq : Definable M (fun xs : Fin 4 → M => (sndM (fstM (xs 0)) ⬝ₘ xs 2) = (sndM (fstM (xs 0)) ⬝ₘ xs 3)) := by
        have h7 : Definable M (fun ys : Fin 7 → M =>
            fstM (ys 0) = ys 4 ∧ sndM (ys 4) = ys 5 ∧ (ys 5 ⬝ₘ ys 2) = ys 6 ∧ (ys 5 ⬝ₘ ys 3) = ys 6) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 6)).and
                (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 6))))
        exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : fstM (xs 0) = a := h1; have h2' : sndM a = b := h2
             have h3' : (b ⬝ₘ xs 2) = c := h3; have h4' : (b ⬝ₘ xs 3) = c := h4
             rw [h1', h2', h3', h4'],
           fun h => ⟨fstM (xs 0), sndM (fstM (xs 0)), sndM (fstM (xs 0)) ⬝ₘ xs 2, rfl, rfl, rfl, h.symm⟩⟩
      exact ha.imp (hinc2.imp (hinc3.imp (hreg.imp (hag.imp heq))))
    have hall : Def2 M (fun pr H =>
        sndM pr ∈ₘ fstM (fstM pr) →
          ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM (fstM (fstM pr)) H → t₂ ∈ₘ incTuplesM (fstM (fstM pr)) H →
            (sndM (fstM pr) ⬝ₘ t₁) ∈ₘ (t₁ ⬝ₘ sndM pr) →
            (∀ j : M, j ∈ₘ sndM pr → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) →
            (sndM (fstM pr) ⬝ₘ t₁) = (sndM (fstM pr) ⬝ₘ t₂)) :=
      (Definable.all (Definable.all h4)).iff_of_equiv fun xs =>
        ⟨fun h hrm t₁ t₂ ht₁ ht₂ hr hag => h t₁ t₂ hrm ht₁ ht₂ hr hag,
         fun h t₁ t₂ hrm ht₁ ht₂ hr hag => h hrm t₁ t₂ ht₁ ht₂ hr hag⟩
    exact (Def2.of_def1_right (Def1.mem_const U)).and hall
  let Wfn : M → M := fun pr => sepM U (Def1.of_def2_left pr hgoodReg_def)
  have hWfn_def : DefFn1 M Wfn := by
    have h3 : Def3 M (fun pr y H => H ∈ₘ y ↔ H ∈ₘ U ∧
        H ∈ₘ U ∧ (sndM pr ∈ₘ fstM (fstM pr) →
          ∀ t₁ t₂ : M, t₁ ∈ₘ incTuplesM (fstM (fstM pr)) H → t₂ ∈ₘ incTuplesM (fstM (fstM pr)) H →
            (sndM (fstM pr) ⬝ₘ t₁) ∈ₘ (t₁ ⬝ₘ sndM pr) →
            (∀ j : M, j ∈ₘ sndM pr → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) →
            (sndM (fstM pr) ⬝ₘ t₁) = (sndM (fstM pr) ⬝ₘ t₂))) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const U)).and (Def3.of_def2_02 hgoodReg_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun pr y =>
      ⟨fun h => extM fun H => (mem_sepM (Def1.of_def2_left pr hgoodReg_def)).trans (h H).symm,
       fun h H => by rw [← h]; exact mem_sepM (Def1.of_def2_left pr hgoodReg_def)⟩
  let Wfam := imageM (prodM T ω) hWfn_def
  have hWfam_ne : ∀ W : M, W ∈ₘ Wfam → ∃ H : M, H ∈ₘ W := fun W hW => by
    rcases (mem_imageM hWfn_def).mp hW with ⟨pr, hpr, rfl⟩
    obtain ⟨H, hHU, hHreg⟩ := hRegEx pr hpr
    exact ⟨H, (mem_sepM _).mpr ⟨hHU, hHU, hHreg⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hWfam_ne
  let Hfn : M → M := fun pr => ch ⬝ₘ Wfn pr
  have hHfn_def : DefFn1 M Hfn := DefFn1.comp hWfn_def (DefFn2.fix_left defFn2_appM ch)
  let Hcol := imageM (prodM T ω) hHfn_def
  have hHcol_U : Hcol ⊆ₘ U := fun H hH => by
    rcases (mem_imageM hHfn_def).mp hH with ⟨pr, hpr, rfl⟩
    exact ((mem_sepM _).mp (hch_mem _ ((mem_imageM hWfn_def).mpr ⟨pr, hpr, rfl⟩))).1
  have hHcol_lt : CardLtM Hcol κ :=
    cardLtM_of_le_cardLtM hκ
      (cardLeM_trans (cardLeM_imageM hHfn_def (fun _ => mem_imageM _))
        (cardLeM_prod hω₁_inf hT_card (cardLeM_of_subM hω₁_inf.2)))
      (cardLtM_of_mem_cardinal hκ hω₁_lt_κ)
  have hHreg_U : sInterM κ Hcol ∈ₘ U := sInter_mem_U hU.1 hHcol_U hHcol_lt
  -- Step 3: Intersect with `H₀`, `C`, `closure_points(T, α₀)`, and `Kpos`!
  have hC_U : C ∈ₘ U := club_mem_normal hκ hU hC
  have hCl_U_ex : ∃ ClSet : M, ClSet ∈ₘ U ∧
      ∀ γ : M, γ ∈ₘ ClSet → α₀ ∈ₘ γ ∧
        ∀ p : M, p ∈ₘ T → ∀ t : M, t ∈ₘ funsM (fstM p) γ → (sndM p ⬝ₘ t) ∈ₘ γ := by
    have hCl_club := closure_points_isClub hκ_inacc hT_lt_κ hT_ops α₀ hα₀
    exact ⟨_, club_mem_normal hκ hU hCl_club, fun γ hγ => ((mem_sepM _).mp hγ).2⟩
  obtain ⟨ClSet, hCl_U, hCl_mem⟩ := hCl_U_ex
  have hKpos_U : Kpos ∈ₘ U :=
    tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ (hκ.2 _ (natToM_mem_omegaM 0))) |> fun h =>
      mem_U_of_sub hU.1 h (fun _ hx => (mem_sdiffM.mp hx).1) fun x hx =>
        mem_sdiffM.mpr ⟨(mem_sdiffM.mp hx).1, fun h0 => (mem_sdiffM.mp hx).2 (mem_singM.mp h0 ▸ mem_succOrdM.mpr (Or.inl rfl))⟩
  let H₁ := (((H₀ ∩ₘ sInterM κ Hcol) ∩ₘ C) ∩ₘ ClSet) ∩ₘ Kpos
  have hH₁_U : H₁ ∈ₘ U :=
    inter_mem_U hκ hU.1 (inter_mem_U hκ hU.1 (inter_mem_U hκ hU.1 (inter_mem_U hκ hU.1 hH₀_U hHreg_U) hC_U) hCl_U) hKpos_U
  have hH₁_sub_H₀ : H₁ ⊆ₘ H₀ := fun x hx => (mem_interM.mp (mem_interM.mp (mem_interM.mp (mem_interM.mp hx).1).1).1).1
  have hH₁_sub_reg : H₁ ⊆ₘ sInterM κ Hcol := fun x hx => (mem_interM.mp (mem_interM.mp (mem_interM.mp (mem_interM.mp hx).1).1).1).2
  have hH₁_sub_C : H₁ ⊆ₘ C := fun x hx => (mem_interM.mp (mem_interM.mp (mem_interM.mp hx).1).1).2
  have hH₁_sub_κ : H₁ ⊆ₘ κ := hU.1.1 H₁ hH₁_U
  refine ⟨H₁, hH₁_U, hH₁_sub_C, ?_, ?_, ?_⟩
  · intro γ hγ
    have hγCl := hCl_mem γ (mem_interM.mp (mem_interM.mp hγ).1).2
    have hγPos := (mem_sdiffM.mp (mem_interM.mp hγ).2).2
    exact ⟨hγCl.1, fun h0 => hγPos (mem_singM.mpr h0), hγCl.2⟩
  · -- Homogeneity on `H₁ ⊆ H₀`!
    intro p₁ p₂ n t₁ t₂ hp₁ hp₂ hn hp₁n hp₂n ht₁ ht₂
    have hsub_inc : ∀ t A B : M, A ⊆ₘ B → t ∈ₘ incTuplesM n A → t ∈ₘ incTuplesM n B :=
      fun t A B hAB ht => mem_incTuplesM.mpr
        ⟨⟨fun q hq => by
            rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 q hq) with ⟨i, hi, y, hy, rfl⟩
            exact opairM_mem_prodM.mpr ⟨hi, hAB y hy⟩,
          fun i hi => by
            obtain ⟨y, hy, hiy, huniq⟩ := (mem_incTuplesM.mp ht).1.2 i hi
            exact ⟨y, hAB y hy, hiy, huniq⟩⟩, (mem_incTuplesM.mp ht).2⟩
    have ht₁κ : t₁ ∈ₘ incTuplesM n κ := hsub_inc t₁ H₁ κ hH₁_sub_κ ht₁
    have ht₂κ : t₂ ∈ₘ incTuplesM n κ := hsub_inc t₂ H₁ κ hH₁_sub_κ ht₂
    obtain ⟨hcol1, hcard1⟩ := ordCollapseM_ranM_incTuplesM hκ.1.1 hH₁_sub_κ hn ht₁
    obtain ⟨hcol2, hcard2⟩ := ordCollapseM_ranM_incTuplesM hκ.1.1 hH₁_sub_κ hn ht₂
    have hs₁_fin : ranM t₁ ∈ₘ finSubM H₀ := mem_finSubM.mpr
      ⟨fun y hy => by
        rcases mem_ranM.mp hy with ⟨i, hiy⟩
        exact hH₁_sub_H₀ y (opairM_mem_prodM.mp ((mem_incTuplesM.mp ht₁).1.1 _ hiy)).2,
       isFiniteM_iff_cardM_mem_omegaM.mpr (hcard1.symm ▸ hn)⟩
    have hs₂_fin : ranM t₂ ∈ₘ finSubM H₀ := mem_finSubM.mpr
      ⟨fun y hy => by
        rcases mem_ranM.mp hy with ⟨i, hiy⟩
        exact hH₁_sub_H₀ y (opairM_mem_prodM.mp ((mem_incTuplesM.mp ht₂).1.1 _ hiy)).2,
       isFiniteM_iff_cardM_mem_omegaM.mpr (hcard2.symm ▸ hn)⟩
    have hs₁_κ : ranM t₁ ∈ₘ finSubM κ := mem_finSubM.mpr
      ⟨fun y hy => hU.1.1 H₀ hH₀_U y ((mem_finSubM.mp hs₁_fin).1 y hy), (mem_finSubM.mp hs₁_fin).2⟩
    have hs₂_κ : ranM t₂ ∈ₘ finSubM κ := mem_finSubM.mpr
      ⟨fun y hy => hU.1.1 H₀ hH₀_U y ((mem_finSubM.mp hs₂_fin).1 y hy), (mem_finSubM.mp hs₂_fin).2⟩
    have hceq : colFn (ranM t₁) = colFn (ranM t₂) := by
      have h1 := hH₀_hom (ranM t₁) (ranM t₂) hs₁_fin hs₂_fin (hcard1.trans hcard2.symm)
      rwa [appM_mkFuncM hcolFn_def hcol_range hs₁_κ, appM_mkFuncM hcolFn_def hcol_range hs₂_κ] at h1
    have huniq_t : ∀ (t t' : M), t ∈ₘ incTuplesM n H₁ → t' ∈ₘ incTuplesM n κ → ranM t' = ranM t → t' = t := by
      intro t t' ht ht' hreq
      have h1 := (ordCollapseM_ranM_incTuplesM hκ.1.1 hH₁_sub_κ hn ht).1
      have h2 := (ordCollapseM_ranM_incTuplesM hκ.1.1 (subM_refl κ) hn ht').1
      rw [← h2, hreq, h1]
    have h0ne1 : emptyM M ≠ natToM M 1 := fun h => by
      have h0in1 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
      exact notMem_emptyM (emptyM M) (h.symm ▸ h0in1)
    constructor
    · -- Equality equivalence (tag = 0)
      let q := opairM (opairM p₁ p₂) (emptyM M)
      have hqB : q ∈ₘ Base := opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hp₁, hp₂⟩,
        mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))⟩
      have hiff : q ∈ₘ colFn (ranM t₁) ↔ q ∈ₘ colFn (ranM t₂) := by rw [hceq]
      simp only [colFn, mem_sepM, hqB, true_and, q, fstM_opairM, sndM_opairM, hcard1, hcard2, hp₁n, hp₂n,
        h0ne1, false_and, or_false] at hiff
      constructor
      · intro heq1
        obtain ⟨t', ht', hreq, heq2⟩ := hiff.mp ⟨t₁, ht₁κ, rfl, heq1⟩
        rwa [huniq_t t₂ t' ht₂ ht' hreq] at heq2
      · intro heq2
        obtain ⟨t', ht', hreq, heq1⟩ := hiff.mpr ⟨t₂, ht₂κ, rfl, heq2⟩
        rwa [huniq_t t₁ t' ht₁ ht' hreq] at heq1
    · -- Membership equivalence (tag = 1)
      let q := opairM (opairM p₁ p₂) (natToM M 1)
      have hqB : q ∈ₘ Base := opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hp₁, hp₂⟩,
        mem_succOrdM.mpr (Or.inl rfl)⟩
      have hiff : q ∈ₘ colFn (ranM t₁) ↔ q ∈ₘ colFn (ranM t₂) := by rw [hceq]
      simp only [colFn, mem_sepM, hqB, true_and, q, fstM_opairM, sndM_opairM, hcard1, hcard2, hp₁n, hp₂n,
        h0ne1.symm, false_and, false_or] at hiff
      constructor
      · intro hmem1
        obtain ⟨t', ht', hreq, hmem2⟩ := hiff.mp ⟨t₁, ht₁κ, rfl, hmem1⟩
        rwa [huniq_t t₂ t' ht₂ ht' hreq] at hmem2
      · intro hmem2
        obtain ⟨t', ht', hreq, hmem1⟩ := hiff.mpr ⟨t₂, ht₂κ, rfl, hmem2⟩
        rwa [huniq_t t₁ t' ht₁ ht' hreq] at hmem1
  · -- Regressive-tail constancy on `H₁ ⊆ sInterM κ Hcol`!
    intro p r t₁ t₂ hpT hr ht₁ ht₂ hreg hag
    have hrω : r ∈ₘ ω := omegaM_isOrdinal.1 (fstM p) (hT_ops p hpT).1 r hr
    have hpr_mem : opairM p r ∈ₘ prodM T ω := opairM_mem_prodM.mpr ⟨hpT, hrω⟩
    have hHpr_col : Hfn (opairM p r) ∈ₘ Hcol := (mem_imageM hHfn_def).mpr ⟨opairM p r, hpr_mem, rfl⟩
    have hH₁_sub_Hpr : H₁ ⊆ₘ Hfn (opairM p r) := fun x hx =>
      (mem_sInterM.mp (hH₁_sub_reg x hx)).2 (Hfn (opairM p r)) hHpr_col
    have hHpr_good := ((mem_sepM (Def1.of_def2_left (opairM p r) hgoodReg_def)).mp
      (hch_mem _ ((mem_imageM hWfn_def).mpr ⟨opairM p r, hpr_mem, rfl⟩))).2.2
    have hsub_inc : ∀ t : M, t ∈ₘ incTuplesM (fstM p) H₁ →
        t ∈ₘ incTuplesM (fstM p) (ch ⬝ₘ Wfn (opairM p r)) :=
      fun t ht => mem_incTuplesM.mpr
        ⟨⟨fun q hq => by
            rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 q hq) with ⟨i, hi, y, hy, rfl⟩
            exact opairM_mem_prodM.mpr ⟨hi, hH₁_sub_Hpr y hy⟩,
          fun i hi => by
            obtain ⟨y, hy, hiy, huniq⟩ := (mem_incTuplesM.mp ht).1.2 i hi
            exact ⟨y, hH₁_sub_Hpr y hy, hiy, huniq⟩⟩, (mem_incTuplesM.mp ht).2⟩
    have h1 := hHpr_good (by simpa [fstM_opairM, sndM_opairM] using hr) t₁ t₂
      (by simpa [Wfn, fstM_opairM] using hsub_inc t₁ ht₁)
      (by simpa [Wfn, fstM_opairM] using hsub_inc t₂ ht₂)
      (by simpa [fstM_opairM, sndM_opairM] using hreg)
      (by simpa [sndM_opairM] using hag)
    simpa [fstM_opairM] using h1

/-! ### 2. Constructing `ω₁` Increasing `ω`-Blocks Inside an Unbounded `H₁ ⊆ κ` -/

/-- Given an unbounded `H₁ ⊆ κ` (`κ` regular `> ω₁`), builds `B : ω₁ → (ω → H₁)` whose ranges
form `ω₁` strictly increasing `ω`-blocks of elements of `H₁`, with supremum `δ ∈ κ` a limit ordinal
of cofinality `ω₁`. -/
lemma exists_omega_blocks {κ H₁ : M} (hκ_reg : IsRegularCardM κ)
    (hω₁κ : succCardM (omegaM M) ∈ₘ κ) (hH₁_sub : H₁ ⊆ₘ κ)
    (hH₁_unb : ∀ γ : M, γ ∈ₘ κ → ∃ η : M, η ∈ₘ H₁ ∧ γ ∈ₘ η) :
    let ω := omegaM M
    let ω₁ := succCardM ω
    ∃ B δ : M,
      IsFuncM B ω₁ (funsM ω H₁) ∧
      δ ∈ₘ κ ∧ IsLimitOrdM δ ∧
      (∀ α : M, α ∈ₘ ω₁ → (B ⬝ₘ α) ∈ₘ incTuplesM ω H₁) ∧
      (∀ α₁ α₂ m n : M, α₁ ∈ₘ ω₁ → α₂ ∈ₘ ω₁ → α₁ ∈ₘ α₂ → m ∈ₘ ω → n ∈ₘ ω →
        ((B ⬝ₘ α₁) ⬝ₘ m) ∈ₘ ((B ⬝ₘ α₂) ⬝ₘ n)) ∧
      (∀ α m : M, α ∈ₘ ω₁ → m ∈ₘ ω → ((B ⬝ₘ α) ⬝ₘ m) ∈ₘ δ) ∧
      (∀ γ : M, γ ∈ₘ δ → ∃ α : M, α ∈ₘ ω₁ ∧ γ ∈ₘ ((B ⬝ₘ α) ⬝ₘ emptyM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hκ := hκ_reg.1
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_ord : IsOrdinalM ω₁ := hω₁_spec.1.1
  have hω_lt_κ : ω ∈ₘ κ := hκ.1.1.1 ω₁ hω₁κ ω hω₁_spec.2.2.1
  -- `nextH γ := min {η ∈ H₁ : γ ∈ η}`
  let nextH : M → M := ordMinM (fun γ η => η ∈ₘ H₁ ∧ γ ∈ₘ η)
    ((Def2.of_def1_right (Def1.mem_const H₁)).and Def2.mem)
  have hnextH_def : DefFn1 M nextH :=
    defFn1_ordMinM ((Def2.of_def1_right (Def1.mem_const H₁)).and Def2.mem)
  have hnextH_spec : ∀ γ : M, γ ∈ₘ κ → nextH γ ∈ₘ H₁ ∧ γ ∈ₘ nextH γ := fun γ hγ => by
    obtain ⟨η, hηH, hγη⟩ := hH₁_unb γ hγ
    exact (ordMinM_spec ((Def2.of_def1_right (Def1.mem_const H₁)).and Def2.mem)
      ⟨η, isOrdinalM_mem hκ.1.1 (hH₁_sub η hηH), hηH, hγη⟩).2.1
  -- `blockFrom γ` is the `ω`-sequence starting at `nextH γ` and iterating `nextH`!
  -- Define `blockFrom` via `sepM` using uniqueness of `IsApproxM`? Even simpler: `omega_rec` is unique!
  have hblock_spec : ∀ γ : M, γ ∈ₘ κ →
      ∃! b : M, IsFuncM b ω H₁ ∧ (b ⬝ₘ emptyM M) = nextH γ ∧
        ∀ n : M, n ∈ₘ ω → (b ⬝ₘ succOrdM n) = nextH (b ⬝ₘ n) := by
    intro γ hγ
    obtain ⟨b, hb_fn, hb0, hbs⟩ := omega_rec (nextH γ) hnextH_def
    have hb_in : ∀ n : M, n ∈ₘ ω → (b ⬝ₘ n) ∈ₘ H₁ := by
      have hQ : Def1 M (fun n => (b ⬝ₘ n) ∈ₘ H₁) :=
        Def1.comp_fn (DefFn2.fix_left defFn2_appM b) (Def1.mem_const H₁)
      exact omegaM_ind hQ (hb0.symm ▸ (hnextH_spec γ hγ).1) fun n hn ih => by
        rw [hbs n hn]; exact (hnextH_spec _ (hH₁_sub _ ih)).1
    have hb_H₁ : IsFuncM b ω H₁ :=
      ⟨fun q hq => by
        rcases mem_prodM.mp (hb_fn.1 q hq) with ⟨n, hn, y, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hn, (appM_eq_of_mem hb_fn hq).symm ▸ hb_in n hn⟩,
       fun n hn => by
        obtain ⟨y, _, hny, huniq⟩ := hb_fn.2 n hn
        exact ⟨y, (appM_eq_of_mem hb_fn hny).symm ▸ hb_in n hn, hny, huniq⟩⟩
    refine ⟨b, ⟨hb_H₁, hb0, hbs⟩, fun b' ⟨hb'_fn, hb'0, hb's⟩ => ?_⟩
    apply func_extM hb'_fn hb_H₁
    have hQ : Def1 M (fun n => (b' ⬝ₘ n) = (b ⬝ₘ n)) := by
      have h3 : Definable M (fun xs : Fin 2 → M => (b' ⬝ₘ xs 0) = xs 1 ∧ (b ⬝ₘ xs 0) = xs 1) :=
        (DefFn2.fix_left defFn2_appM b').and (DefFn2.fix_left defFn2_appM b)
      exact (Definable.ex h3).iff_of_equiv fun xs =>
        ⟨fun ⟨_v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨b' ⬝ₘ xs 0, rfl, h.symm⟩⟩
    exact omegaM_ind hQ (hb'0.trans hb0.symm) fun n hn ih => by rw [hb's n hn, hbs n hn, ih]
  -- Define `stepB hist := blockFrom (sUnionM (sUnionM (imageM (ranM hist) ranM)))`!
  let supHist : M → M := fun hist =>
    sUnionM (imageM (ranM hist) (DefFn1.comp defFn1_ranM defFn1_sUnionM))
  have hsupHist_def : DefFn1 M supHist := by
    have hR : DefFn1 M (fun f => sUnionM (ranM f)) := DefFn1.comp defFn1_ranM defFn1_sUnionM
    have himg : DefFn1 M (fun hist => imageM (ranM hist) hR) := by
      have h3 : Def3 M (fun hist y z => z ∈ₘ y ↔ ∃ f : M, f ∈ₘ ranM hist ∧ sUnionM (ranM f) = z) := by
        have hr : Def3 M (fun hist _ z => ∃ f : M, f ∈ₘ ranM hist ∧ sUnionM (ranM f) = z) := by
          have h5 : Definable M (fun xs : Fin 5 → M =>
              ranM (xs 0) = xs 4 ∧ xs 3 ∈ₘ xs 4 ∧ sUnionM (ranM (xs 3)) = xs 2) :=
            (defFn1_ranM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
              ((Definable.mem 3 4).and
                (hR.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
            ⟨fun ⟨f, _R, hR', hf, hs⟩ => ⟨f, hR' ▸ hf, hs⟩,
             fun ⟨f, hf, hs⟩ => ⟨f, ranM (xs 0), rfl, hf, hs⟩⟩
        exact (Def3.of_def2_12 Def2.mem.swap).iff hr
      exact (Def2.all_of_def3 h3).iff_of_equiv fun hist y =>
        ⟨fun h => extM fun z => (mem_imageM hR).trans (h z).symm,
         fun h z => by rw [← h]; exact mem_imageM hR⟩
    exact DefFn1.comp himg defFn1_sUnionM
  have hblockRel_def : Def2 M (fun γ b =>
      (γ ∈ₘ κ ∧ IsFuncM b ω H₁ ∧ (b ⬝ₘ emptyM M) = nextH γ ∧
        ∀ n : M, n ∈ₘ ω → (b ⬝ₘ succOrdM n) = nextH (b ⬝ₘ n)) ∨
      (¬ (γ ∈ₘ κ) ∧ b = emptyM M)) := by
    have h1 : Def2 M (fun γ b =>
        γ ∈ₘ κ ∧ IsFuncM b ω H₁ ∧ (b ⬝ₘ emptyM M) = nextH γ ∧
          ∀ n : M, n ∈ₘ ω → (b ⬝ₘ succOrdM n) = nextH (b ⬝ₘ n)) := by
      have ha : Def2 M (fun γ _ => γ ∈ₘ κ) := Def2.of_def1_left (Def1.mem_const κ)
      have hb : Def2 M (fun _ b => IsFuncM b ω H₁) :=
        Def2.of_def1_right (Def1.of_def2_right ω (Def2.of_def3_third H₁ def3_isFuncM))
      have hc : Def2 M (fun γ b => (b ⬝ₘ emptyM M) = nextH γ) := by
        have h3 : Definable M (fun xs : Fin 3 → M => (xs 1 ⬝ₘ emptyM M) = xs 2 ∧ nextH (xs 0) = xs 2) :=
          ((DefFn2.fix_right defFn2_appM (emptyM M)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
            (hnextH_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2))
        exact (Definable.ex h3).iff_of_equiv fun xs =>
          ⟨fun ⟨_v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨xs 1 ⬝ₘ emptyM M, rfl, h.symm⟩⟩
      have hd : Def2 M (fun _ b => ∀ n : M, n ∈ₘ ω → (b ⬝ₘ succOrdM n) = nextH (b ⬝ₘ n)) := by
        have hbody : Definable M (fun xs : Fin 3 → M =>
            xs 2 ∈ₘ ω → (xs 1 ⬝ₘ succOrdM (xs 2)) = nextH (xs 1 ⬝ₘ xs 2)) := by
          have h6 : Definable M (fun ys : Fin 6 → M =>
              succOrdM (ys 2) = ys 3 ∧ (ys 1 ⬝ₘ ys 2) = ys 4 ∧ nextH (ys 4) = ys 5 ∧ (ys 1 ⬝ₘ ys 3) = ys 5) :=
            (defFn1_succOrdM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
                ((hnextH_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
                  (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5))))
          have hconcl : Definable M (fun xs : Fin 3 → M => (xs 1 ⬝ₘ succOrdM (xs 2)) = nextH (xs 1 ⬝ₘ xs 2)) :=
            (Definable.ex (Definable.ex (Definable.ex h6))).iff_of_equiv fun xs =>
              ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
                 have h1' : succOrdM (xs 2) = a := h1; have h2' : (xs 1 ⬝ₘ xs 2) = b := h2
                 have h3' : nextH b = c := h3; have h4' : (xs 1 ⬝ₘ a) = c := h4
                 rw [h1', h2', h3', h4'],
               fun h => ⟨succOrdM (xs 2), xs 1 ⬝ₘ xs 2, nextH (xs 1 ⬝ₘ xs 2), rfl, rfl, rfl, h⟩⟩
          exact ((Def1.mem_const ω).reindex (fun _ : Fin 1 => 2)).imp hconcl
        exact Definable.all hbody
      exact ha.and (hb.and (hc.and hd))
    have h2 : Def2 M (fun γ b => ¬ (γ ∈ₘ κ) ∧ b = emptyM M) :=
      (Def2.of_def1_left (Def1.mem_const κ).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M)))
    exact h1.or h2
  have hblock_uniq : ∀ γ : M, ∃! b : M,
      (γ ∈ₘ κ ∧ IsFuncM b ω H₁ ∧ (b ⬝ₘ emptyM M) = nextH γ ∧
        ∀ n : M, n ∈ₘ ω → (b ⬝ₘ succOrdM n) = nextH (b ⬝ₘ n)) ∨
      (¬ (γ ∈ₘ κ) ∧ b = emptyM M) := fun γ => by
    by_cases hγκ : γ ∈ₘ κ
    · obtain ⟨b, hb, hbu⟩ := hblock_spec γ hγκ
      exact ⟨b, Or.inl ⟨hγκ, hb⟩, fun b' h => h.elim (fun h1 => hbu b' h1.2) (fun h2 => (h2.1 hγκ).elim)⟩
    · exact ⟨emptyM M, Or.inr ⟨hγκ, rfl⟩, fun b' h => h.elim (fun h1 => (hγκ h1.1).elim) (fun h2 => h2.2)⟩
  obtain ⟨blockFn, hblockFn_def, hblockFn_all⟩ := defFn1_of_unique hblockRel_def hblock_uniq
  have hblockFn_spec : ∀ γ : M, γ ∈ₘ κ →
      IsFuncM (blockFn γ) ω H₁ ∧ (blockFn γ ⬝ₘ emptyM M) = nextH γ ∧
      ∀ n : M, n ∈ₘ ω → (blockFn γ ⬝ₘ succOrdM n) = nextH (blockFn γ ⬝ₘ n) := fun γ hγ =>
    (hblockFn_all γ).elim (fun h1 => h1.2) (fun h2 => (h2.1 hγ).elim)
  -- Apply `transfinite_rec` on `ω₁` with `G hist := blockFn (supHist hist)`!
  obtain ⟨B, hB⟩ := transfinite_rec (DefFn1.comp hsupHist_def hblockFn_def) ω₁ hω₁_ord
  -- Induct on `α ∈ ω₁` to prove `sUnionM (ranM (B ⬝ₘ α)) ∈ₘ κ` and `supHist (restrictM B α) ∈ₘ κ`!
  have hB_bd : ∀ α : M, α ∈ₘ ω₁ → supHist (restrictM B α) ∈ₘ κ ∧ sUnionM (ranM (B ⬝ₘ α)) ∈ₘ κ := by
    have hQ : Def1 M (fun α => α ∈ₘ ω₁ → supHist (restrictM B α) ∈ₘ κ ∧ sUnionM (ranM (B ⬝ₘ α)) ∈ₘ κ) :=
      (Def1.mem_const ω₁).imp
        ((Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_restrictM B) hsupHist_def) (Def1.mem_const κ)).and
          (Def1.comp_fn (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM B) defFn1_ranM) defFn1_sUnionM)
            (Def1.mem_const κ)))
    refine fun α hα => ord_ind hQ (fun β hβ ih hβω₁ => ?_) α (isOrdinalM_mem hω₁_ord hα) hα
    -- 1. `supHist (restrictM B β) ∈ₘ κ`: it is the union of `{sUnionM (ranM (B ⬝ₘ γ)) : γ ∈ β}`, bounded by regularity of `κ`!
    have hsup_κ : supHist (restrictM B β) ∈ₘ κ := by
      have hf_def : DefFn1 M (fun γ => sUnionM (ranM (B ⬝ₘ γ))) :=
        DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM B) defFn1_ranM) defFn1_sUnionM
      have hf_range : ∀ γ : M, γ ∈ₘ β → sUnionM (ranM (B ⬝ₘ γ)) ∈ₘ κ :=
        fun γ hγ => (ih γ hγ (hω₁_ord.1 β hβω₁ γ hγ)).2
      have hβ_lt_κ : β ∈ₘ κ := hκ.1.1.1 ω₁ hω₁κ β hβω₁
      obtain ⟨μ, hμκ, hμbd⟩ := hκ_reg.2 β (mkFuncM β hf_def) hβ_lt_κ (isFuncM_mkFuncM hf_def hf_range)
      have hsub_μ : supHist (restrictM B β) ⊆ₘ μ := fun z hz => by
        rcases mem_sUnionM.mp hz with ⟨S, hS, hzS⟩
        rcases (mem_imageM _).mp hS with ⟨b, hb, rfl⟩
        rcases mem_ranM.mp hb with ⟨γ, hγb⟩
        rcases mem_restrictM.mp hγb with ⟨hBγ, u, huβ, v, heq⟩
        have hγu : γ = u := (opairM_inj heq).1
        have hγβ : γ ∈ₘ β := hγu ▸ huβ
        have hbeq : b = (B ⬝ₘ γ) := (appM_eq_of_mem hB.2.1 hBγ).symm
        have hlt : sUnionM (ranM b) ∈ₘ μ := by
          have h1 := hμbd γ hγβ
          rw [appM_mkFuncM hf_def hf_range hγβ] at h1
          rwa [hbeq]
        exact (isOrdinalM_mem hκ.1.1 hμκ).1 _ hlt z hzS
      have hsup_ord : IsOrdinalM (supHist (restrictM B β)) := isOrdinalM_sUnion fun S hS => by
        rcases (mem_imageM _).mp hS with ⟨b, hb, rfl⟩
        rcases mem_ranM.mp hb with ⟨γ, hγb⟩
        rcases mem_restrictM.mp hγb with ⟨hBγ, u, huβ, _, heq⟩
        have hγβ : γ ∈ₘ β := (opairM_inj heq).1 ▸ huβ
        have hbeq : b = (B ⬝ₘ γ) := (appM_eq_of_mem hB.2.1 hBγ).symm
        exact isOrdinalM_mem hκ.1.1 (hbeq ▸ (ih γ hγβ (hω₁_ord.1 β hβω₁ γ hγβ)).2)
      rcases (ord_sub_iff hsup_ord (isOrdinalM_mem hκ.1.1 hμκ)).mp hsub_μ with hlt | heq
      · exact hκ.1.1.1 μ hμκ _ hlt
      · exact heq ▸ hμκ
    -- 2. Since `B ⬝ₘ β = blockFn (supHist (restrictM B β)) : ω → H₁ ⊆ κ`, its supremum is `< κ` by regularity of `κ`!
    have hBβ_eq : (B ⬝ₘ β) = blockFn (supHist (restrictM B β)) := hB.2.2 β hβω₁
    have hBβ_fn : IsFuncM (B ⬝ₘ β) ω H₁ := hBβ_eq ▸ (hblockFn_spec _ hsup_κ).1
    have hBβ_κ : IsFuncM (B ⬝ₘ β) ω κ :=
      ⟨fun q hq => by
        rcases mem_prodM.mp (hBβ_fn.1 q hq) with ⟨n, hn, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hn, hH₁_sub y hy⟩,
       fun n hn => by
        obtain ⟨y, hy, hny, huniq⟩ := hBβ_fn.2 n hn
        exact ⟨y, hH₁_sub y hy, hny, huniq⟩⟩
    obtain ⟨μ, hμκ, hμbd⟩ := hκ_reg.2 ω (B ⬝ₘ β) hω_lt_κ hBβ_κ
    have hsub_μ : sUnionM (ranM (B ⬝ₘ β)) ⊆ₘ μ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨y, hy, hzy⟩
      rcases mem_ranM.mp hy with ⟨n, hny⟩
      have hnω : n ∈ₘ ω := (opairM_mem_prodM.mp (hBβ_κ.1 _ hny)).1
      exact (isOrdinalM_mem hκ.1.1 hμκ).1 y ((appM_eq_of_mem hBβ_κ hny).symm ▸ hμbd n hnω) z hzy
    have hs_ord : IsOrdinalM (sUnionM (ranM (B ⬝ₘ β))) := isOrdinalM_sUnion fun y hy => by
      rcases mem_ranM.mp hy with ⟨n, hny⟩
      exact isOrdinalM_mem hκ.1.1 (opairM_mem_prodM.mp (hBβ_κ.1 _ hny)).2
    refine ⟨hsup_κ, ?_⟩
    rcases (ord_sub_iff hs_ord (isOrdinalM_mem hκ.1.1 hμκ)).mp hsub_μ with hlt | heq
    · exact hκ.1.1.1 μ hμκ _ hlt
    · exact heq ▸ hμκ
  have hB_props : ∀ α : M, α ∈ₘ ω₁ →
      IsFuncM (B ⬝ₘ α) ω H₁ ∧
      ((B ⬝ₘ α) ⬝ₘ emptyM M) = nextH (supHist (restrictM B α)) ∧
      (∀ n : M, n ∈ₘ ω → ((B ⬝ₘ α) ⬝ₘ succOrdM n) = nextH ((B ⬝ₘ α) ⬝ₘ n)) := fun α hα => by
    rw [hB.2.2 α hα]; exact hblockFn_spec _ (hB_bd α hα).1
  have hB_inc : ∀ α : M, α ∈ₘ ω₁ → (B ⬝ₘ α) ∈ₘ incTuplesM ω H₁ := fun α hα => by
    obtain ⟨hfn, _, hsucc⟩ := hB_props α hα
    refine mem_incTuplesM.mpr ⟨hfn, ?_⟩
    have hQ : Def1 M (fun n => ∀ m : M, m ∈ₘ n → ((B ⬝ₘ α) ⬝ₘ m) ∈ₘ ((B ⬝ₘ α) ⬝ₘ n)) := by
      have h2 : Def2 M (fun n m => m ∈ₘ n → ((B ⬝ₘ α) ⬝ₘ m) ∈ₘ ((B ⬝ₘ α) ⬝ₘ n)) := by
        have hc : Def2 M (fun n m => ((B ⬝ₘ α) ⬝ₘ m) ∈ₘ ((B ⬝ₘ α) ⬝ₘ n)) := by
          have h4 : Definable M (fun xs : Fin 4 → M => ((B ⬝ₘ α) ⬝ₘ xs 1) = xs 2 ∧ ((B ⬝ₘ α) ⬝ₘ xs 0) = xs 3 ∧ xs 2 ∈ₘ xs 3) :=
            ((DefFn2.fix_left defFn2_appM (B ⬝ₘ α)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
              (((DefFn2.fix_left defFn2_appM (B ⬝ₘ α)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
                (Definable.mem 2 3))
          exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by
               have h1' : ((B ⬝ₘ α) ⬝ₘ xs 1) = a := h1; have h2' : ((B ⬝ₘ α) ⬝ₘ xs 0) = b := h2
               have h3' : a ∈ₘ b := h3; rw [← h1', ← h2'] at h3'; exact h3',
             fun h => ⟨(B ⬝ₘ α) ⬝ₘ xs 1, (B ⬝ₘ α) ⬝ₘ xs 0, rfl, rfl, h⟩⟩
        exact Def2.mem.swap.imp hc
      exact Def1.all_of_def2 h2
    intro i j _ hj hij
    refine omegaM_ind hQ (fun _ hm => (notMem_emptyM _ hm).elim) (fun n hn ih m hm => ?_) j hj i hij
    have hstep : ((B ⬝ₘ α) ⬝ₘ n) ∈ₘ ((B ⬝ₘ α) ⬝ₘ succOrdM n) := by
      rw [hsucc n hn]
      exact (hnextH_spec _ (hH₁_sub _ (appM_mem hfn hn))).2
    rcases mem_succOrdM.mp hm with rfl | hmn
    · exact hstep
    · exact (isOrdinalM_mem hκ.1.1 (hH₁_sub _ (appM_mem hfn (mem_omegaM_succ hn)))).1 _ hstep _ (ih m hmn)
  have hB_order : ∀ α₁ α₂ m n : M, α₁ ∈ₘ ω₁ → α₂ ∈ₘ ω₁ → α₁ ∈ₘ α₂ → m ∈ₘ ω → n ∈ₘ ω →
      ((B ⬝ₘ α₁) ⬝ₘ m) ∈ₘ ((B ⬝ₘ α₂) ⬝ₘ n) := by
    intro α₁ α₂ m n hα₁ hα₂ h12 hm hn
    -- `(B ⬝ₘ α₁) ⬝ₘ m ∈ₘ (B ⬝ₘ α₁) ⬝ₘ (m + 1) ⊆ₘ sUnionM (ranM (B ⬝ₘ α₁)) ⊆ₘ supHist (restrictM B α₂) ∈ₘ (B ⬝ₘ α₂) ⬝ₘ 0 ≤ (B ⬝ₘ α₂) ⬝ₘ n`!
    have h1 : ((B ⬝ₘ α₁) ⬝ₘ m) ∈ₘ sUnionM (ranM (B ⬝ₘ α₁)) := by
      have hlt := (mem_incTuplesM.mp (hB_inc α₁ hα₁)).2 m (succOrdM m) hm (mem_omegaM_succ hm) (mem_succOrdM.mpr (Or.inl rfl))
      exact mem_sUnionM.mpr ⟨(B ⬝ₘ α₁) ⬝ₘ succOrdM m,
        mem_ranM.mpr ⟨succOrdM m, opairM_appM_mem (hB_props α₁ hα₁).1 (mem_omegaM_succ hm)⟩, hlt⟩
    have h2 : ((B ⬝ₘ α₁) ⬝ₘ m) ∈ₘ supHist (restrictM B α₂) :=
      mem_sUnionM.mpr ⟨sUnionM (ranM (B ⬝ₘ α₁)),
        (mem_imageM _).mpr ⟨B ⬝ₘ α₁, mem_ranM.mpr ⟨α₁, mem_restrictM.mpr ⟨opairM_appM_mem hB.2.1 hα₁, α₁, h12, B ⬝ₘ α₁, rfl⟩⟩, rfl⟩, h1⟩
    have h3 : supHist (restrictM B α₂) ∈ₘ ((B ⬝ₘ α₂) ⬝ₘ emptyM M) := by
      rw [(hB_props α₂ hα₂).2.1]; exact (hnextH_spec _ (hB_bd α₂ hα₂).1).2
    have h4 : ((B ⬝ₘ α₁) ⬝ₘ m) ∈ₘ ((B ⬝ₘ α₂) ⬝ₘ emptyM M) :=
      (isOrdinalM_mem hκ.1.1 (hH₁_sub _ (appM_mem (hB_props α₂ hα₂).1 (natToM_mem_omegaM 0)))).1 _ h3 _ h2
    rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hn) with h0n | heq | hgt
    · have h0lt := (mem_incTuplesM.mp (hB_inc α₂ hα₂)).2 (emptyM M) n (natToM_mem_omegaM 0) hn h0n
      exact (isOrdinalM_mem hκ.1.1 (hH₁_sub _ (appM_mem (hB_props α₂ hα₂).1 hn))).1 _ h0lt _ h4
    · exact heq ▸ h4
    · exact (notMem_emptyM _ hgt).elim
  -- Define `δ := supHist B`!
  let δ := supHist B
  have hδ_κ : δ ∈ₘ κ := by
    have hf_def : DefFn1 M (fun α => sUnionM (ranM (B ⬝ₘ α))) :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM B) defFn1_ranM) defFn1_sUnionM
    have hf_range : ∀ α : M, α ∈ₘ ω₁ → sUnionM (ranM (B ⬝ₘ α)) ∈ₘ κ := fun α hα => (hB_bd α hα).2
    obtain ⟨μ, hμκ, hμbd⟩ := hκ_reg.2 ω₁ (mkFuncM ω₁ hf_def) hω₁κ (isFuncM_mkFuncM hf_def hf_range)
    have hsub_μ : δ ⊆ₘ μ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨S, hS, hzS⟩
      rcases (mem_imageM _).mp hS with ⟨b, hb, rfl⟩
      rcases mem_ranM.mp hb with ⟨α, hαb⟩
      have hαω₁ : α ∈ₘ ω₁ := (opairM_mem_prodM.mp (hB.2.1.1 _ hαb)).1
      have hbeq : b = (B ⬝ₘ α) := (appM_eq_of_mem hB.2.1 hαb).symm
      have hlt : sUnionM (ranM b) ∈ₘ μ := by
        have h1 := hμbd α hαω₁; rw [appM_mkFuncM hf_def hf_range hαω₁] at h1; rwa [hbeq]
      exact (isOrdinalM_mem hκ.1.1 hμκ).1 _ hlt z hzS
    have hδ_ord : IsOrdinalM δ := isOrdinalM_sUnion fun S hS => by
      rcases (mem_imageM _).mp hS with ⟨b, hb, rfl⟩
      rcases mem_ranM.mp hb with ⟨α, hαb⟩
      have hαω₁ : α ∈ₘ ω₁ := (opairM_mem_prodM.mp (hB.2.1.1 _ hαb)).1
      exact isOrdinalM_mem hκ.1.1 ((appM_eq_of_mem hB.2.1 hαb).symm ▸ (hB_bd α hαω₁).2)
    rcases (ord_sub_iff hδ_ord (isOrdinalM_mem hκ.1.1 hμκ)).mp hsub_μ with hlt | heq
    · exact hκ.1.1.1 μ hμκ _ hlt
    · exact heq ▸ hμκ
  have hB_lt_δ : ∀ α m : M, α ∈ₘ ω₁ → m ∈ₘ ω → ((B ⬝ₘ α) ⬝ₘ m) ∈ₘ δ := fun α m hα hm => by
    have hlt := (mem_incTuplesM.mp (hB_inc α hα)).2 m (succOrdM m) hm (mem_omegaM_succ hm) (mem_succOrdM.mpr (Or.inl rfl))
    have h1 : ((B ⬝ₘ α) ⬝ₘ m) ∈ₘ sUnionM (ranM (B ⬝ₘ α)) :=
      mem_sUnionM.mpr ⟨(B ⬝ₘ α) ⬝ₘ succOrdM m,
        mem_ranM.mpr ⟨succOrdM m, opairM_appM_mem (hB_props α hα).1 (mem_omegaM_succ hm)⟩, hlt⟩
    exact mem_sUnionM.mpr ⟨sUnionM (ranM (B ⬝ₘ α)),
      (mem_imageM _).mpr ⟨B ⬝ₘ α, mem_ranM.mpr ⟨α, opairM_appM_mem hB.2.1 hα⟩, rfl⟩, h1⟩
  have hB_cof : ∀ γ : M, γ ∈ₘ δ → ∃ α : M, α ∈ₘ ω₁ ∧ γ ∈ₘ ((B ⬝ₘ α) ⬝ₘ emptyM M) := fun γ hγ => by
    rcases mem_sUnionM.mp hγ with ⟨S, hS, hγS⟩
    rcases (mem_imageM _).mp hS with ⟨b, hb, rfl⟩
    rcases mem_ranM.mp hb with ⟨α, hαb⟩
    have hαω₁ : α ∈ₘ ω₁ := (opairM_mem_prodM.mp (hB.2.1.1 _ hαb)).1
    have hbeq : b = (B ⬝ₘ α) := (appM_eq_of_mem hB.2.1 hαb).symm
    rcases mem_sUnionM.mp (hbeq ▸ hγS) with ⟨y, hy, hγy⟩
    rcases mem_ranM.mp hy with ⟨m, hmy⟩
    have hmω : m ∈ₘ ω := (opairM_mem_prodM.mp ((hB_props α hαω₁).1.1 _ hmy)).1
    have hyeq : y = ((B ⬝ₘ α) ⬝ₘ m) := (appM_eq_of_mem (hB_props α hαω₁).1 hmy).symm
    have hsα_ω₁ : succOrdM α ∈ₘ ω₁ := by
      have hα_lt : α ∈ₘ ω₁ := hαω₁
      exact succOrdM_mem_of_infCardinal ⟨hω₁_spec.1, hω₁_ord.1 ω hω₁_spec.2.2.1⟩ hα_lt
    refine ⟨succOrdM α, hsα_ω₁, ?_⟩
    have hlt := hB_order α (succOrdM α) m (emptyM M) hαω₁ hsα_ω₁ (mem_succOrdM.mpr (Or.inl rfl)) hmω (natToM_mem_omegaM 0)
    exact (isOrdinalM_mem hκ.1.1 (hH₁_sub _ (appM_mem (hB_props _ hsα_ω₁).1 (natToM_mem_omegaM 0)))).1 _ hlt γ (hyeq ▸ hγy)
  have hδ_lim : IsLimitOrdM δ :=
    ⟨isOrdinalM_mem hκ.1.1 hδ_κ,
     ⟨(B ⬝ₘ emptyM M) ⬝ₘ emptyM M, hB_lt_δ (emptyM M) (emptyM M) (hω₁_ord.1 ω hω₁_spec.2.2.1 _ (natToM_mem_omegaM 0)) (natToM_mem_omegaM 0)⟩,
     fun γ hγ => by
       obtain ⟨α, hα, hγα⟩ := hB_cof γ hγ
       exact ⟨(B ⬝ₘ α) ⬝ₘ emptyM M, hB_lt_δ α (emptyM M) hα (natToM_mem_omegaM 0), hγα⟩⟩
  have hB_funs : IsFuncM B ω₁ (funsM ω H₁) :=
    ⟨fun q hq => by
      rcases mem_prodM.mp (hB.2.1.1 q hq) with ⟨α, hα, b, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hα, mem_funsM.mpr ((appM_eq_of_mem hB.2.1 hq).symm ▸ (hB_props α hα).1)⟩,
     fun α hα => by
      obtain ⟨b, _, hαb, huniq⟩ := hB.2.1.2 α hα
      exact ⟨b, mem_funsM.mpr ((appM_eq_of_mem hB.2.1 hαb).symm ▸ (hB_props α hα).1), hαb, huniq⟩⟩
  exact ⟨B, δ, hB_funs, hδ_κ, hδ_lim, hB_inc, hB_order, hB_lt_δ, hB_cof⟩

end Shelah88

end Erdos474
