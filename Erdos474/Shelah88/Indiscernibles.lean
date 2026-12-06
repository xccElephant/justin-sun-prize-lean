/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.NormalMeasure

/-!
# Measurable-Cardinal Indiscernible Systems (`[Sh88]` Claim 2.7)

Formalizes Claim 2.7 of Shelah (1988), *Was Sierpiński right? I* (*Israel J. Math.* 62, §2,
p. 368), for a measurable cardinal `κ` with normal ultrafilter `U`:

Given any algebra `(κ, Ops)` of cardinality `≤ ω₁`, any club `C ⊆ κ`, and any `α₀ < κ`,
we construct a limit ordinal `δ ∈ C` above `α₀` of cofinality `ω₁`, a strictly increasing
cofinal sequence `θ : ω₁ → δ`, a family of `Ops`-closed subsets `N : [ω₁]^{≤ 2} → 𝒫(δ)` of
cardinality `ω₁` containing `ω₁`, and a coherent family of order-preserving `Ops`-isomorphisms
`h_{s, t} : N_s ≃ N_t` satisfying:
- `N_s ∩ N_t = N_{s ∩ t}`,
- `h_{s, t}` fixes `N_∅` (hence `ω₁`), commutes with every `f ∈ Ops`, is functorial, and
  restricts compatibly to subsets,
- `θ_ξ = min(N_{ {ξ} } \ N_∅)` and `θ_ζ = min(N_{ {ξ, ζ} } \ N_{ {ξ} })` for `ξ < ζ < ω₁`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Clubs Belong to Any Normal Ultrafilter -/

/-- A subset `C ⊆ κ` is a club in `κ` if it is unbounded in `κ` and closed under suprema
of nonempty bounded subsets below `κ`. -/
def IsClubM (κ C : M) : Prop :=
  C ⊆ₘ κ ∧
  (∀ α : M, α ∈ₘ κ → ∃ β : M, β ∈ₘ C ∧ α ∈ₘ β) ∧
  (∀ γ : M, γ ∈ₘ κ → IsLimitOrdM γ →
    (∀ α : M, α ∈ₘ γ → ∃ β : M, β ∈ₘ C ∧ α ∈ₘ β ∧ β ∈ₘ γ) → γ ∈ₘ C)

/-- Every club `C` in a measurable cardinal `κ` belongs to every normal ultrafilter `U` on `κ`. -/
theorem club_mem_normal {κ U C : M} (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U)
    (hC : IsClubM κ C) : C ∈ₘ U := by
  -- For each `α ∈ κ`, let `A α := {γ ∈ κ : ∃ β ∈ C, α ∈ β ∧ β ∈ γ}` (a tail of `κ`, hence in `U`!).
  -- Its diagonal intersection is contained in `{γ ∈ κ : lim(γ) → γ ∈ C}`, and `lim_mem_normal` finishes!
  let nextC : M → M := fun α =>
    ordMinM (fun a β => β ∈ₘ C ∧ a ∈ₘ β)
      ((Def2.of_def1_right (Def1.mem_const C)).and Def2.mem) α
  have hnextC_def : DefFn1 M nextC :=
    defFn1_ordMinM ((Def2.of_def1_right (Def1.mem_const C)).and Def2.mem)
  have hnextC_spec : ∀ α : M, α ∈ₘ κ → nextC α ∈ₘ C ∧ α ∈ₘ nextC α := fun α hα => by
    obtain ⟨β, hβC, hαβ⟩ := hC.2.1 α hα
    have hsp := ordMinM_spec ((Def2.of_def1_right (Def1.mem_const C)).and Def2.mem)
      ⟨β, isOrdinalM_mem hκ.1.1 (hC.1 β hβC), hβC, hαβ⟩
    exact hsp.2.1
  let tailFn : M → M := fun α => κ \ₘ succOrdM (nextC α)
  have htailFn_def : DefFn1 M tailFn :=
    DefFn1.comp (DefFn1.comp hnextC_def defFn1_succOrdM) (DefFn2.fix_left defFn2_sdiffM κ)
  have htailFn_U : ∀ α : M, α ∈ₘ κ → tailFn α ∈ₘ U := fun α hα => by
    have hnκ : nextC α ∈ₘ κ := hC.1 _ (hnextC_spec α hα).1
    have hsnκ : succOrdM (nextC α) ∈ₘ κ := succOrdM_mem_of_infCardinal hκ hnκ
    exact tail_mem_U hκ hU.1 hsnκ
  let A : M := mkFuncM κ htailFn_def
  have hA_fn : IsFuncM A κ U := isFuncM_mkFuncM htailFn_def htailFn_U
  have hD_U : diagInterM κ A ∈ₘ U := diagInter_mem_normal hκ hU hA_fn
  have hLim_U : sepM κ def1_isLimitOrdM ∈ₘ U := by
    have hL := lim_mem_normal hκ hU hU.1.2.2.1
    have hPos : (κ \ₘ succOrdM (emptyM M)) ∈ₘ U :=
      tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ (hκ.2 _ (natToM_mem_omegaM 0)))
    refine mem_U_of_sub hU.1 (inter_mem_U hκ hU.1 hL hPos) (sepM_sub _) fun γ hγ => ?_
    rcases mem_interM.mp hγ with ⟨hγL, hγP⟩
    rcases (mem_sepM _).mp hγL with ⟨hγκ, hγunb⟩
    have hγord : IsOrdinalM γ := isOrdinalM_mem hκ.1.1 hγκ
    have h0inγ : emptyM M ∈ₘ γ := by
      have hnot := (mem_sdiffM.mp hγP).2
      rcases ord_trichotomy isOrdinalM_empty hγord with hlt | heq | hgt
      · exact hlt
      · exact (hnot (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
      · exact (notMem_emptyM γ hgt).elim
    exact (mem_sepM def1_isLimitOrdM).mpr ⟨hγκ, hγord, ⟨emptyM M, h0inγ⟩, fun y hy => by
      obtain ⟨z, _, hyz, hzγ⟩ := hγunb y hy
      exact ⟨z, hzγ, hyz⟩⟩
  have hInt_U : (diagInterM κ A ∩ₘ sepM κ def1_isLimitOrdM) ∈ₘ U :=
    inter_mem_U hκ hU.1 hD_U hLim_U
  refine mem_U_of_sub hU.1 hInt_U hC.1 fun γ hγ => ?_
  rcases mem_interM.mp hγ with ⟨hγD, hγL⟩
  rcases (mem_sepM def1_isLimitOrdM).mp hγL with ⟨hγκ, hγlim⟩
  refine hC.2.2 γ hγκ hγlim fun α hαγ => ?_
  have hακ : α ∈ₘ κ := hκ.1.1.1 γ hγκ α hαγ
  have hγ_tail : γ ∈ₘ (A ⬝ₘ α) := (mem_diagInterM.mp hγD).2 α hαγ
  rw [appM_mkFuncM htailFn_def htailFn_U hακ] at hγ_tail
  have hnot_le : ¬ (γ ∈ₘ succOrdM (nextC α)) := (mem_sdiffM.mp hγ_tail).2
  have hn_lt_γ : nextC α ∈ₘ γ := by
    have hγ_ord := isOrdinalM_mem hκ.1.1 hγκ
    have hn_ord := isOrdinalM_mem hκ.1.1 (hC.1 _ (hnextC_spec α hακ).1)
    rcases ord_trichotomy hn_ord hγ_ord with hlt | heq | hgt
    · exact hlt
    · exact (hnot_le (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    · exact (hnot_le (mem_succOrdM.mpr (Or.inr hgt))).elim
  exact ⟨nextC α, (hnextC_spec α hακ).1, (hnextC_spec α hακ).2, hn_lt_γ⟩

/-- Closure points of a family of `≤ ω₁` finitary operations on a strongly inaccessible `κ`
form a club in `κ`. -/
lemma closure_points_isClub {κ S : M} (hκ_inacc : IsStronglyInaccessibleM κ)
    (hS_card : CardLtM S κ)
    (hS_ops : ∀ p : M, p ∈ₘ S → fstM p ∈ₘ omegaM M ∧ IsFuncM (sndM p) (funsM (fstM p) κ) κ)
    (α₀ : M) (hα₀ : α₀ ∈ₘ κ) :
    let hP : Def1 M (fun γ => α₀ ∈ₘ γ ∧
        ∀ p : M, p ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM p) γ → (sndM p ⬝ₘ t) ∈ₘ γ) := by
      have h1 : Def1 M (fun γ => α₀ ∈ₘ γ) := Def1.const_mem α₀
      have h2 : Def1 M (fun γ => ∀ p : M, p ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM p) γ → (sndM p ⬝ₘ t) ∈ₘ γ) := by
        have h3 : Def3 M (fun γ p t => p ∈ₘ S → t ∈ₘ funsM (fstM p) γ → (sndM p ⬝ₘ t) ∈ₘ γ) := by
          have hpS : Def3 M (fun _ p _ => p ∈ₘ S) := Def3.of_def1_1 (Def1.mem_const S)
          have htf : Def3 M (fun γ p t => t ∈ₘ funsM (fstM p) γ) := by
            have h4 : Definable M (fun xs : Fin 4 → M => fstM (xs 1) = xs 3 ∧ xs 2 ∈ₘ funsM (xs 3) (xs 0)) := by
              have ha : Definable M (fun xs : Fin 4 → M => fstM (xs 1) = xs 3) :=
                defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)
              have hb : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ funsM (xs 3) (xs 0)) := by
                have h5 : Definable M (fun ys : Fin 5 → M => funsM (ys 3) (ys 0) = ys 4 ∧ ys 2 ∈ₘ ys 4) :=
                  (defFn2_funsM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 4)).and
                    (Definable.mem 2 4)
                exact (Definable.ex h5).iff_of_equiv fun xs =>
                  ⟨fun ⟨_F, hF, hm⟩ => hF ▸ hm,
                   fun hm => ⟨funsM (xs 3) (xs 0), rfl, hm⟩⟩
              exact ha.and hb
            exact (Definable.ex h4).iff_of_equiv fun xs =>
              ⟨fun ⟨k, hk, hm⟩ => by change xs 2 ∈ₘ funsM (fstM (xs 1)) (xs 0); exact hk ▸ hm,
               fun hm => ⟨fstM (xs 1), rfl, hm⟩⟩
          have happ : Def3 M (fun γ p t => (sndM p ⬝ₘ t) ∈ₘ γ) := by
            have h5 : Definable M (fun xs : Fin 5 → M =>
                sndM (xs 1) = xs 3 ∧ (xs 3 ⬝ₘ xs 2) = xs 4 ∧ xs 4 ∈ₘ xs 0) :=
              (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
                ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
                  (Definable.mem 4 0))
            exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
              ⟨fun ⟨f, y, h1, h2, h3⟩ => by
                 have h1' : sndM (xs 1) = f := h1
                 have h2' : (f ⬝ₘ xs 2) = y := h2
                 have h3' : y ∈ₘ xs 0 := h3
                 change (sndM (xs 1) ⬝ₘ xs 2) ∈ₘ xs 0; rw [h1', h2']; exact h3',
               fun hm => ⟨sndM (xs 1), sndM (xs 1) ⬝ₘ xs 2, rfl, rfl, hm⟩⟩
          exact hpS.imp (htf.imp happ)
        exact Def1.all_of_def2 ((Def2.all_of_def3 h3).iff_of_equiv fun γ p =>
          ⟨fun h hp t ht => h t hp ht, fun h t hp ht => h hp t ht⟩)
      exact h1.and h2
    IsClubM κ (sepM κ hP) := by
  intro hP
  have hκ_inf : IsInfCardinalM κ := hκ_inacc.1.1
  have hκ_reg : IsRegularCardM κ := hκ_inacc.1
  have hω_lt_κ : omegaM M ∈ₘ κ := hκ_inacc.2.1
  refine ⟨sepM_sub hP, ?_, ?_⟩
  · -- Unboundedness: starting from `β₀ = succOrdM (α₀ ∪ₘ α)`, iterate `β ↦ nextStep β` `ω` times and take `sUnionM`!
    intro α hα
    -- Step relation `StepR β γ`: `γ ∈ κ ∧ β ∈ γ ∧ ∀ p ∈ S, ∀ t ∈ funsM (fstM p) β, sndM p ⬝ₘ t ∈ γ`.
    have hStepR : Def2 M (fun β γ => γ ∈ₘ κ ∧ β ∈ₘ γ ∧
        ∀ p : M, p ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM p) β → (sndM p ⬝ₘ t) ∈ₘ γ) := by
      have hbody : Definable M (fun xs : Fin 4 → M =>
          -- xs 0 = β, xs 1 = γ, xs 2 = p, xs 3 = t
          xs 2 ∈ₘ S → xs 3 ∈ₘ funsM (fstM (xs 2)) (xs 0) → (sndM (xs 2) ⬝ₘ xs 3) ∈ₘ xs 1) := by
        have hpS : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ S) :=
          (Def1.mem_const S).reindex (fun _ : Fin 1 => 2)
        have htf : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ funsM (fstM (xs 2)) (xs 0)) := by
          have h5 : Definable M (fun ys : Fin 5 → M => fstM (ys 2) = ys 4 ∧ ys 3 ∈ₘ funsM (ys 4) (ys 0)) := by
            have ha : Definable M (fun ys : Fin 5 → M => fstM (ys 2) = ys 4) :=
              defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)
            have hb : Definable M (fun ys : Fin 5 → M => ys 3 ∈ₘ funsM (ys 4) (ys 0)) := by
              have h6 : Definable M (fun zs : Fin 6 → M => funsM (zs 4) (zs 0) = zs 5 ∧ zs 3 ∈ₘ zs 5) :=
                (defFn2_funsM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 5)).and
                  (Definable.mem 3 5)
              exact (Definable.ex h6).iff_of_equiv fun ys =>
                ⟨fun ⟨_F, hF, hm⟩ => hF ▸ hm,
                 fun hm => ⟨funsM (ys 4) (ys 0), rfl, hm⟩⟩
            exact ha.and hb
          exact (Definable.ex h5).iff_of_equiv fun xs =>
            ⟨fun ⟨_k, hk, hm⟩ => hk ▸ hm,
             fun hm => ⟨fstM (xs 2), rfl, hm⟩⟩
        have happ : Definable M (fun xs : Fin 4 → M => (sndM (xs 2) ⬝ₘ xs 3) ∈ₘ xs 1) := by
          have h6 : Definable M (fun zs : Fin 6 → M =>
              sndM (zs 2) = zs 4 ∧ (zs 4 ⬝ₘ zs 3) = zs 5 ∧ zs 5 ∈ₘ zs 1) :=
            (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5)).and
                (Definable.mem 5 1))
          exact (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs =>
            ⟨fun ⟨f, y, h1, h2, h3⟩ => by
               have h1' : sndM (xs 2) = f := h1
               have h2' : (f ⬝ₘ xs 3) = y := h2
               have h3' : y ∈ₘ xs 1 := h3
               change (sndM (xs 2) ⬝ₘ xs 3) ∈ₘ xs 1; rw [h1', h2']; exact h3',
             fun hm => ⟨sndM (xs 2), sndM (xs 2) ⬝ₘ xs 3, rfl, rfl, hm⟩⟩
        exact hpS.imp (htf.imp happ)
      have hall : Def2 M (fun β γ => ∀ p : M, p ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM p) β → (sndM p ⬝ₘ t) ∈ₘ γ) :=
        (Definable.all (Definable.all hbody)).iff_of_equiv fun xs =>
          ⟨fun h p hp t ht => h p t hp ht, fun h p t hp ht => h p hp t ht⟩
      exact (Def2.of_def1_right (Def1.mem_const κ)).and (Def2.mem.and hall)
    have hStep_ex : ∀ β : M, β ∈ₘ κ → ∃ γ : M, IsOrdinalM γ ∧
        γ ∈ₘ κ ∧ β ∈ₘ γ ∧ ∀ p : M, p ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM p) β → (sndM p ⬝ₘ t) ∈ₘ γ := by
      intro β hβ
      -- Bound the set `W := {sndM p ⬝ₘ t : (p, t) ∈ Dom}` where `Dom ⊆ S × ⋃_{k ∈ ω} funsM k β` has card `< κ`!
      let Fβ := sUnionM (imageM (omegaM M) (DefFn2.fix_right defFn2_funsM β))
      have hFβ_lt : CardLtM Fβ κ := by
        -- Each `funsM k β ⊆ powersetM (k × β)` has card `< κ` since `|k × β| < κ` and `κ` is strongly inaccessible!
        have hmem_im : ∀ X : M, X ∈ₘ imageM (omegaM M) (DefFn2.fix_right defFn2_funsM β) → CardLtM X κ := by
          intro X hX
          rcases (mem_imageM (DefFn2.fix_right defFn2_funsM β)).mp hX with ⟨k, hk, rfl⟩
          have hk_lt : CardLtM k κ := cardLtM_of_mem_cardinal hκ_inf (hκ_inf.1.1.1 _ hω_lt_κ k hk)
          have hβ_lt : CardLtM β κ := cardLtM_of_mem_cardinal hκ_inf hβ
          -- `cardM (k × β) ∈ₘ κ`, so `|𝒫(k × β)| < κ`!
          have hprod_lt : CardLtM (prodM k β) κ := by
            let μ := cardM k ∪ₘ cardM β ∪ₘ omegaM M
            have hμ_lt : μ ∈ₘ κ := by
              change ((cardM k ∪ₘ cardM β) ∪ₘ omegaM M) ∈ₘ κ
              have hck : cardM k ∈ₘ κ := by rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hk_lt
              have hcβ : cardM β ∈ₘ κ := by rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hβ_lt
              have h1 : (cardM k ∪ₘ cardM β) ∈ₘ κ := by
                rcases ord_union_eq_max (cardM_isCardinal k).1 (cardM_isCardinal β).1 with h | h
                · rw [h]; exact hck
                · rw [h]; exact hcβ
              rcases ord_union_eq_max (ord_union_isOrdinal (cardM_isCardinal k).1 (cardM_isCardinal β).1) omegaM_isOrdinal with h | h
              · rw [h]; exact h1
              · rw [h]; exact hω_lt_κ
            have hμ_inf : IsInfCardinalM (cardM μ) := by
              have hωμ : omegaM M ⊆ₘ μ := fun z hz => mem_unionM.mpr (Or.inr hz)
              have hωc : omegaM M ⊆ₘ cardM μ := by
                rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr (cardLeM_of_subM hωμ)
              exact ⟨cardM_isCardinal μ, hωc⟩
            have hk_le : CardLeM k (cardM μ) :=
              cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq k)))
                (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hz))))
                  (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ))))
            have hβ_le : CardLeM β (cardM μ) :=
              cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq β)))
                (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hz))))
                  (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq μ))))
            have hp_le : CardLeM (prodM k β) (cardM μ) := cardLeM_prod hμ_inf hk_le hβ_le
            have hcμ_lt : cardM μ ∈ₘ κ := by
              have hsub : cardM μ ⊆ₘ μ := cardM_sub_ord (isOrdinalM_mem hκ_inf.1.1 hμ_lt)
              rcases (ord_sub_iff (cardM_isCardinal μ).1 (isOrdinalM_mem hκ_inf.1.1 hμ_lt)).mp hsub with hlt | heq
              · exact hκ_inf.1.1.1 μ hμ_lt _ hlt
              · rw [heq]; exact hμ_lt
            exact cardLtM_of_le_cardLtM hκ_inf hp_le (cardLtM_of_mem_cardinal hκ_inf hcμ_lt)
          have hpow_lt : CardLtM (powersetM (prodM k β)) κ := by
            have hcp : cardM (prodM k β) ∈ₘ κ := by rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hprod_lt
            have hpow_c : CardLtM (powersetM (cardM (prodM k β))) κ := hκ_inacc.2.2 _ hcp
            obtain ⟨e, he_bij⟩ := cardM_cardEq (prodM k β)
            have hmap : DefFn1 M (fun A => funcImgM (invFuncM e (prodM k β)) A) :=
              DefFn2.fix_left defFn2_funcImgM (invFuncM e (prodM k β))
            have hrange : ∀ A : M, A ∈ₘ powersetM (prodM k β) →
                funcImgM (invFuncM e (prodM k β)) A ∈ₘ powersetM (cardM (prodM k β)) := fun A hA =>
              mem_powersetM.mpr fun z hz => by
                rcases mem_funcImgM.mp hz with ⟨a, haA, rfl⟩
                exact appM_mem (isBijM_invFuncM he_bij).1.1 (mem_powersetM.mp hA a haA)
            let Φ := mkFuncM (powersetM (prodM k β)) hmap
            have hΦ_inj : IsInjM Φ (powersetM (prodM k β)) (powersetM (cardM (prodM k β))) := by
              refine ⟨isFuncM_mkFuncM hmap hrange, fun A₁ hA₁ A₂ hA₂ heq => ?_⟩
              rw [appM_mkFuncM hmap hrange hA₁, appM_mkFuncM hmap hrange hA₂] at heq
              apply extM; intro a
              constructor
              · intro ha1
                have hm : (invFuncM e (prodM k β) ⬝ₘ a) ∈ₘ funcImgM (invFuncM e (prodM k β)) A₂ :=
                  heq ▸ mem_funcImgM.mpr ⟨a, ha1, rfl⟩
                rcases mem_funcImgM.mp hm with ⟨b, hb2, hba⟩
                exact (isBijM_invFuncM he_bij).1.2 b (mem_powersetM.mp hA₂ b hb2) a (mem_powersetM.mp hA₁ a ha1) hba ▸ hb2
              · intro ha2
                have hm : (invFuncM e (prodM k β) ⬝ₘ a) ∈ₘ funcImgM (invFuncM e (prodM k β)) A₁ :=
                  heq.symm ▸ mem_funcImgM.mpr ⟨a, ha2, rfl⟩
                rcases mem_funcImgM.mp hm with ⟨b, hb1, hba⟩
                exact (isBijM_invFuncM he_bij).1.2 b (mem_powersetM.mp hA₁ b hb1) a (mem_powersetM.mp hA₂ a ha2) hba ▸ hb1
            exact cardLtM_of_le_cardLtM hκ_inf ⟨Φ, hΦ_inj⟩ hpow_c
          exact cardLtM_of_le_cardLtM hκ_inf (cardLeM_of_subM fun f hf => mem_powersetM.mpr (mem_funsM.mp hf).1) hpow_lt
        -- `Fβ = ⋃_{k ∈ ω} funsM k β` is a union of `ω < κ` sets of card `< κ`; by regularity of `κ`, `|Fβ| < κ`!
        let cFn : M → M := fun k => cardM (funsM k β)
        have hcFn_def : DefFn1 M cFn := DefFn1.comp (DefFn2.fix_right defFn2_funsM β) defFn1_cardM
        let cf := mkFuncM (omegaM M) hcFn_def
        have hcf_range : ∀ k : M, k ∈ₘ omegaM M → cFn k ∈ₘ κ := fun k hk => by
          rw [← cardM_eq_self hκ_inf.1]
          exact cardM_lt_iff.mpr (hmem_im _ ((mem_imageM _).mpr ⟨k, hk, rfl⟩))
        obtain ⟨μ₀, hμ₀κ, hμ₀bd⟩ := hκ_reg.2 (omegaM M) cf hω_lt_κ (isFuncM_mkFuncM hcFn_def hcf_range)
        let μ := cardM (μ₀ ∪ₘ omegaM M)
        have hμ_lt : μ ∈ₘ κ := by
          have hu : (μ₀ ∪ₘ omegaM M) ∈ₘ κ := by
            rcases ord_union_eq_max (isOrdinalM_mem hκ_inf.1.1 hμ₀κ) omegaM_isOrdinal with h | h
            · rw [h]; exact hμ₀κ
            · rw [h]; exact hω_lt_κ
          change cardM (μ₀ ∪ₘ omegaM M) ∈ₘ κ
          have hsub := cardM_sub_ord (isOrdinalM_mem hκ_inf.1.1 hu)
          rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem hκ_inf.1.1 hu)).mp hsub with hlt | heq
          · exact hκ_inf.1.1.1 _ hu _ hlt
          · rw [heq]; exact hu
        have hμ_inf : IsInfCardinalM μ :=
          ⟨cardM_isCardinal _, by rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inr hz))⟩
        have hI_le : CardLeM (imageM (omegaM M) (DefFn2.fix_right defFn2_funsM β)) μ :=
          cardLeM_trans (cardLeM_imageM (DefFn2.fix_right defFn2_funsM β) (fun _ => mem_imageM _)) (cardLeM_of_subM hμ_inf.2)
        have hFβ_le_μ : CardLeM Fβ μ := cardLeM_sUnion hμ_inf hI_le fun X hX => by
          rcases (mem_imageM _).mp hX with ⟨k, hk, rfl⟩
          have hck_lt : cardM (funsM k β) ∈ₘ μ₀ := by
            have := hμ₀bd k hk
            rwa [appM_mkFuncM hcFn_def hcf_range hk] at this
          exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
            (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl ((isOrdinalM_mem hκ_inf.1.1 hμ₀κ).1 _ hck_lt z hz)))
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))))
        exact cardLtM_of_le_cardLtM hκ_inf hFβ_le_μ (cardLtM_of_mem_cardinal hκ_inf hμ_lt)
      -- Now `|S × Fβ| < κ`, so map `q ∈ S × Fβ` to `sndM (fstM q) ⬝ₘ sndM q` (or `emptyM` if not in domain), and bound by `hκ_reg`!
      have hDom_lt : CardLtM (prodM S Fβ) κ := by
        have hcS : cardM S ∈ₘ κ := by rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hS_card
        have hcF : cardM Fβ ∈ₘ κ := by rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hFβ_lt
        let μ := cardM ((cardM S ∪ₘ cardM Fβ) ∪ₘ omegaM M)
        have hμ_lt : μ ∈ₘ κ := by
          have h1 : (cardM S ∪ₘ cardM Fβ) ∈ₘ κ := by
            rcases ord_union_eq_max (cardM_isCardinal S).1 (cardM_isCardinal Fβ).1 with h | h
            · rw [h]; exact hcS
            · rw [h]; exact hcF
          have h2 : ((cardM S ∪ₘ cardM Fβ) ∪ₘ omegaM M) ∈ₘ κ := by
            rcases ord_union_eq_max (ord_union_isOrdinal (cardM_isCardinal S).1 (cardM_isCardinal Fβ).1) omegaM_isOrdinal with h | h
            · rw [h]; exact h1
            · rw [h]; exact hω_lt_κ
          change cardM ((cardM S ∪ₘ cardM Fβ) ∪ₘ omegaM M) ∈ₘ κ
          have hsub := cardM_sub_ord (isOrdinalM_mem hκ_inf.1.1 h2)
          rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem hκ_inf.1.1 h2)).mp hsub with hlt | heq
          · exact hκ_inf.1.1.1 _ h2 _ hlt
          · rw [heq]; exact h2
        have hμ_inf : IsInfCardinalM μ :=
          ⟨cardM_isCardinal _, by rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_le_iff.mpr (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inr hz))⟩
        have hS_le : CardLeM S μ :=
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq S)))
            (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hz))))
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))))
        have hF_le : CardLeM Fβ μ :=
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Fβ)))
            (cardLeM_trans (cardLeM_of_subM fun z hz => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hz))))
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))))
        exact cardLtM_of_le_cardLtM hκ_inf (cardLeM_prod hμ_inf hS_le hF_le) (cardLtM_of_mem_cardinal hκ_inf hμ_lt)
      obtain ⟨eD, heD_bij⟩ := cardM_cardEq (prodM S Fβ)
      have hμD : cardM (prodM S Fβ) ∈ₘ κ := by rw [← cardM_eq_self hκ_inf.1]; exact cardM_lt_iff.mpr hDom_lt
      let evalDom : M → M := fun q =>
        open Classical in
        if (sndM (fstM q) ⬝ₘ sndM q) ∈ₘ κ then (sndM (fstM q) ⬝ₘ sndM q) else emptyM M
      have hevalDom_def : DefFn1 M evalDom := by
        have hraw : DefFn1 M (fun q => sndM (fstM q) ⬝ₘ sndM q) := by
          have h4 : Definable M (fun xs : Fin 4 → M =>
              fstM (xs 0) = xs 2 ∧ sndM (xs 2) = xs 3 ∧ (xs 3 ⬝ₘ sndM (xs 0)) = xs 1) := by
            have ha : Definable M (fun xs : Fin 4 → M => fstM (xs 0) = xs 2) :=
              defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)
            have hb : Definable M (fun xs : Fin 4 → M => sndM (xs 2) = xs 3) :=
              defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)
            have hc : Definable M (fun xs : Fin 4 → M => (xs 3 ⬝ₘ sndM (xs 0)) = xs 1) := by
              have h5 : Definable M (fun ys : Fin 5 → M => sndM (ys 0) = ys 4 ∧ (ys 3 ⬝ₘ ys 4) = ys 1) :=
                (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
                  (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 1))
              exact (Definable.ex h5).iff_of_equiv fun xs =>
                ⟨fun ⟨s, h1, h2⟩ => by
                   have h1' : sndM (xs 0) = s := h1
                   have h2' : (xs 3 ⬝ₘ s) = xs 1 := h2
                   change (xs 3 ⬝ₘ sndM (xs 0)) = xs 1; rwa [h1'],
                 fun h => ⟨sndM (xs 0), rfl, h⟩⟩
            exact ha.and (hb.and hc)
          exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by
               have h1' : fstM (xs 0) = a := h1
               have h2' : sndM a = b := h2
               have h3' : (b ⬝ₘ sndM (xs 0)) = xs 1 := h3
               change (sndM (fstM (xs 0)) ⬝ₘ sndM (xs 0)) = xs 1; rw [h1', h2']; exact h3',
             fun h => ⟨fstM (xs 0), sndM (fstM (xs 0)), rfl, rfl, h⟩⟩
        have hcond : Def1 M (fun q => (sndM (fstM q) ⬝ₘ sndM q) ∈ₘ κ) :=
          Def1.comp_fn hraw (Def1.mem_const κ)
        exact (((Def2.of_def1_left hcond).and hraw).or
          ((Def2.of_def1_left hcond.not).and
            (Def2.of_def1_right ((Def1.eq_const (emptyM M)).iff_of_equiv fun _ => eq_comm)))).iff_of_equiv fun q y => by
          dsimp only [evalDom]
          by_cases hc : (sndM (fstM q) ⬝ₘ sndM q) ∈ₘ κ
          · simp [hc]
          · simp [hc, eq_comm]
      have hcomp_def : DefFn1 M (fun i => evalDom (eD ⬝ₘ i)) :=
        DefFn1.comp (DefFn2.fix_left defFn2_appM eD) hevalDom_def
      have h0κ : emptyM M ∈ₘ κ := hκ_inf.1.1.1 _ hω_lt_κ _ (natToM_mem_omegaM 0)
      have hcomp_range : ∀ i : M, i ∈ₘ cardM (prodM S Fβ) → evalDom (eD ⬝ₘ i) ∈ₘ κ := fun i _ => by
        dsimp only [evalDom]; split_ifs with hc; exact hc; exact h0κ
      obtain ⟨δ₁, hδ₁κ, hδ₁bd⟩ := hκ_reg.2 (cardM (prodM S Fβ)) (mkFuncM (cardM (prodM S Fβ)) hcomp_def)
        hμD (isFuncM_mkFuncM hcomp_def hcomp_range)
      let γ := succOrdM (δ₁ ∪ₘ β)
      have hu_κ : (δ₁ ∪ₘ β) ∈ₘ κ := by
        rcases ord_union_eq_max (isOrdinalM_mem hκ_inf.1.1 hδ₁κ) (isOrdinalM_mem hκ_inf.1.1 hβ) with h | h
        · rw [h]; exact hδ₁κ
        · rw [h]; exact hβ
      have hγκ : γ ∈ₘ κ := succOrdM_mem_of_infCardinal hκ_inf hu_κ
      have hβ_lt_γ : β ∈ₘ γ := by
        change β ∈ₘ succOrdM (δ₁ ∪ₘ β)
        rcases ord_union_eq_max (isOrdinalM_mem hκ_inf.1.1 hδ₁κ) (isOrdinalM_mem hκ_inf.1.1 hβ) with h | h
        · have hsub : β ⊆ₘ δ₁ := fun z hz => by have : z ∈ₘ (δ₁ ∪ₘ β) := mem_unionM.mpr (Or.inr hz); rwa [h] at this
          rcases (ord_sub_iff (isOrdinalM_mem hκ_inf.1.1 hβ) (isOrdinalM_mem hκ_inf.1.1 hδ₁κ)).mp hsub with hlt | heq
          · rw [h]; exact mem_succOrdM.mpr (Or.inr hlt)
          · rw [h, heq]; exact mem_succOrdM.mpr (Or.inl rfl)
        · rw [h]; exact mem_succOrdM.mpr (Or.inl rfl)
      refine ⟨γ, isOrdinalM_mem hκ_inf.1.1 hγκ, hγκ, hβ_lt_γ, fun p hpS t ht => ?_⟩
      have ht_Fβ : t ∈ₘ Fβ := mem_sUnionM.mpr ⟨funsM (fstM p) β,
        (mem_imageM _).mpr ⟨fstM p, (hS_ops p hpS).1, rfl⟩, ht⟩
      obtain ⟨i, hi, hei⟩ := heD_bij.2 (opairM p t) (opairM_mem_prodM.mpr ⟨hpS, ht_Fβ⟩)
      have ht_κ : t ∈ₘ funsM (fstM p) κ := mem_funsM.mpr
        ⟨fun r hr => by
          rcases mem_prodM.mp ((mem_funsM.mp ht).1 r hr) with ⟨a, ha, b, hb, rfl⟩
          exact opairM_mem_prodM.mpr ⟨ha, hκ_inf.1.1.1 β hβ b hb⟩,
         fun a ha => by
          obtain ⟨b, hb, hab, huniq⟩ := (mem_funsM.mp ht).2 a ha
          exact ⟨b, hκ_inf.1.1.1 β hβ b hb, hab, huniq⟩⟩
      have hval_κ : (sndM p ⬝ₘ t) ∈ₘ κ := appM_mem (hS_ops p hpS).2 ht_κ
      have hlt_δ₁ : (sndM p ⬝ₘ t) ∈ₘ δ₁ := by
        have h1 := hδ₁bd i hi
        rw [appM_mkFuncM hcomp_def hcomp_range hi, hei] at h1
        simpa [evalDom, fstM_opairM, sndM_opairM, hval_κ] using h1
      change (sndM p ⬝ₘ t) ∈ₘ succOrdM (δ₁ ∪ₘ β)
      rcases ord_union_eq_max (isOrdinalM_mem hκ_inf.1.1 hδ₁κ) (isOrdinalM_mem hκ_inf.1.1 hβ) with h | h
      · rw [h]; exact mem_succOrdM.mpr (Or.inr hlt_δ₁)
      · have hsub : δ₁ ⊆ₘ β := fun z hz => by have : z ∈ₘ (δ₁ ∪ₘ β) := mem_unionM.mpr (Or.inl hz); rwa [h] at this
        rw [h]; exact mem_succOrdM.mpr (Or.inr (hsub _ hlt_δ₁))
    -- Now iterate `stepFn := ordMinM _ hStepR` `ω` times starting from `β₀ := succOrdM (α₀ ∪ₘ α)`!
    let stepFn : M → M := ordMinM _ hStepR
    have hstepFn_def : DefFn1 M stepFn := defFn1_ordMinM hStepR
    have hβ₀_κ : succOrdM (α₀ ∪ₘ α) ∈ₘ κ := by
      have hu : (α₀ ∪ₘ α) ∈ₘ κ := by
        rcases ord_union_eq_max (isOrdinalM_mem hκ_inf.1.1 hα₀) (isOrdinalM_mem hκ_inf.1.1 hα) with h | h
        · rw [h]; exact hα₀
        · rw [h]; exact hα
      exact succOrdM_mem_of_infCardinal hκ_inf hu
    obtain ⟨seq, hseq_fn, hseq_zero, hseq_succ⟩ := omega_rec (succOrdM (α₀ ∪ₘ α)) hstepFn_def
    have hseq_in_κ : ∀ n : M, n ∈ₘ omegaM M → (seq ⬝ₘ n) ∈ₘ κ := by
      have hQ : Def1 M (fun n => (seq ⬝ₘ n) ∈ₘ κ) :=
        Def1.comp_fn (DefFn2.fix_left defFn2_appM seq) (Def1.mem_const κ)
      exact omegaM_ind hQ (hseq_zero.symm ▸ hβ₀_κ) fun n hn ih => by
        rw [hseq_succ n hn]
        exact (ordMinM_spec hStepR (hStep_ex _ ih)).2.1.1
    have hseq_κ : IsFuncM seq (omegaM M) κ :=
      ⟨fun r hr => by
        rcases mem_prodM.mp (hseq_fn.1 r hr) with ⟨n, hn, y, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hn, (appM_eq_of_mem hseq_fn hr).symm ▸ hseq_in_κ n hn⟩,
       fun n hn => by
        obtain ⟨y, _, hny, huniq⟩ := hseq_fn.2 n hn
        exact ⟨y, (appM_eq_of_mem hseq_fn hny).symm ▸ hseq_in_κ n hn, hny, huniq⟩⟩
    obtain ⟨δ_bd, hδ_bdκ, hseq_lt_bd⟩ := hκ_reg.2 (omegaM M) seq hω_lt_κ hseq_κ
    let β := sUnionM (ranM seq)
    have hβ_ord : IsOrdinalM β := isOrdinalM_sUnion fun y hy => by
      rcases mem_ranM.mp hy with ⟨n, hny⟩
      have hn : n ∈ₘ omegaM M := (opairM_mem_prodM.mp (hseq_κ.1 _ hny)).1
      exact isOrdinalM_mem hκ_inf.1.1 ((appM_eq_of_mem hseq_κ hny).symm ▸ hseq_in_κ n hn)
    have hβ_sub_bd : β ⊆ₘ δ_bd := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨y, hy, hzy⟩
      rcases mem_ranM.mp hy with ⟨n, hny⟩
      have hn : n ∈ₘ omegaM M := (opairM_mem_prodM.mp (hseq_κ.1 _ hny)).1
      exact (isOrdinalM_mem hκ_inf.1.1 hδ_bdκ).1 y ((appM_eq_of_mem hseq_κ hny).symm ▸ hseq_lt_bd n hn) z hzy
    have hβ_κ : β ∈ₘ κ := by
      rcases (ord_sub_iff hβ_ord (isOrdinalM_mem hκ_inf.1.1 hδ_bdκ)).mp hβ_sub_bd with hlt | heq
      · exact hκ_inf.1.1.1 δ_bd hδ_bdκ _ hlt
      · exact heq ▸ hδ_bdκ
    have hseq_lt_β : ∀ n : M, n ∈ₘ omegaM M → (seq ⬝ₘ n) ∈ₘ β := fun n hn => by
      have hsn_in_ran : (seq ⬝ₘ succOrdM n) ∈ₘ ranM seq :=
        mem_ranM.mpr ⟨succOrdM n, opairM_appM_mem hseq_κ (mem_omegaM_succ hn)⟩
      have hlt : (seq ⬝ₘ n) ∈ₘ (seq ⬝ₘ succOrdM n) := by
        rw [hseq_succ n hn]
        exact (ordMinM_spec hStepR (hStep_ex _ (hseq_in_κ n hn))).2.1.2.1
      exact mem_sUnionM.mpr ⟨seq ⬝ₘ succOrdM n, hsn_in_ran, hlt⟩
    have h0_lt_β : succOrdM (α₀ ∪ₘ α) ∈ₘ β := hseq_zero ▸ hseq_lt_β (emptyM M) (natToM_mem_omegaM 0)
    have hα₀_lt_β : α₀ ∈ₘ β := by
      have hsub : α₀ ⊆ₘ (α₀ ∪ₘ α) := fun z hz => mem_unionM.mpr (Or.inl hz)
      have h1 : (α₀ ∪ₘ α) ∈ₘ β := hβ_ord.1 _ h0_lt_β _ (mem_succOrdM.mpr (Or.inl rfl))
      rcases (ord_sub_iff (isOrdinalM_mem hκ_inf.1.1 hα₀) (ord_union_isOrdinal (isOrdinalM_mem hκ_inf.1.1 hα₀) (isOrdinalM_mem hκ_inf.1.1 hα))).mp hsub with hlt | heq
      · exact hβ_ord.1 _ h1 _ hlt
      · exact heq ▸ h1
    have hα_lt_β : α ∈ₘ β := by
      have hsub : α ⊆ₘ (α₀ ∪ₘ α) := fun z hz => mem_unionM.mpr (Or.inr hz)
      have h1 : (α₀ ∪ₘ α) ∈ₘ β := hβ_ord.1 _ h0_lt_β _ (mem_succOrdM.mpr (Or.inl rfl))
      rcases (ord_sub_iff (isOrdinalM_mem hκ_inf.1.1 hα) (ord_union_isOrdinal (isOrdinalM_mem hκ_inf.1.1 hα₀) (isOrdinalM_mem hκ_inf.1.1 hα))).mp hsub with hlt | heq
      · exact hβ_ord.1 _ h1 _ hlt
      · exact heq ▸ h1
    refine ⟨β, (mem_sepM hP).mpr ⟨hβ_κ, hα₀_lt_β, fun p hpS t ht => ?_⟩, hα_lt_β⟩
    -- Every `t : k → β` has image contained in `seq ⬝ₘ n` for some `n ∈ ω`!
    have hseq_mono : ∀ m n : M, m ∈ₘ omegaM M → n ∈ₘ omegaM M → m ⊆ₘ n → (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n) := by
      have hQ : Def1 M (fun n => ∀ m : M, m ∈ₘ omegaM M → m ⊆ₘ n → (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n)) := by
        have h2 : Def2 M (fun n m => m ∈ₘ omegaM M → m ⊆ₘ n → (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n)) := by
          have ha : Def2 M (fun _ m => m ∈ₘ omegaM M) := Def2.of_def1_right (Def1.mem_const (omegaM M))
          have hb : Def2 M (fun n m => m ⊆ₘ n) := def2_subM.swap
          have hc : Def2 M (fun n m => (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n)) := by
            have h4 : Definable M (fun xs : Fin 4 → M => (seq ⬝ₘ xs 1) = xs 2 ∧ (seq ⬝ₘ xs 0) = xs 3 ∧ xs 2 ⊆ₘ xs 3) :=
              ((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
                (((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
                  (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))
            exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
              ⟨fun ⟨a, b, h1, h2, h3⟩ => by
                 have h1' : (seq ⬝ₘ xs 1) = a := h1
                 have h2' : (seq ⬝ₘ xs 0) = b := h2
                 have h3' : a ⊆ₘ b := h3
                 change (seq ⬝ₘ xs 1) ⊆ₘ (seq ⬝ₘ xs 0); rw [h1', h2']; exact h3',
               fun h => ⟨seq ⬝ₘ xs 1, seq ⬝ₘ xs 0, rfl, rfl, h⟩⟩
          exact ha.imp (hb.imp hc)
        exact Def1.all_of_def2 h2
      intro m n hm hn hmn
      refine omegaM_ind hQ ?_ ?_ n hn m hm hmn
      · intro m' _ hm'0
        have : m' = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (hm'0 z hz)
        rw [this]; exact subM_refl _
      · intro k hk ih m' hm' hm'sk
        rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm') (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hm'sk with hlt | heq
        · have hle : m' ⊆ₘ k := by
            rcases mem_succOrdM.mp hlt with heq' | hmk
            · rw [heq']; exact subM_refl k
            · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 m' hmk
          have hstep : (seq ⬝ₘ k) ⊆ₘ (seq ⬝ₘ succOrdM k) := by
            have hlt' : (seq ⬝ₘ k) ∈ₘ (seq ⬝ₘ succOrdM k) := by
              rw [hseq_succ k hk]
              exact (ordMinM_spec hStepR (hStep_ex _ (hseq_in_κ k hk))).2.1.2.1
            exact (isOrdinalM_mem hκ_inf.1.1 (hseq_in_κ _ (mem_omegaM_succ hk))).1 _ hlt'
          exact subM_trans (ih m' hm' hle) hstep
        · rw [heq]; exact subM_refl _
    have ht_in_n : ∃ n : M, n ∈ₘ omegaM M ∧ t ∈ₘ funsM (fstM p) (seq ⬝ₘ n) := by
      have ht_fn : IsFuncM t (fstM p) β := mem_funsM.mp ht
      have hQ : Def1 M (fun k => ∀ f : M, IsFuncM f k β → ∃ n : M, n ∈ₘ omegaM M ∧ ∀ i : M, i ∈ₘ k → (f ⬝ₘ i) ∈ₘ (seq ⬝ₘ n)) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            xs 3 ∈ₘ xs 0 → (xs 1 ⬝ₘ xs 3) ∈ₘ (seq ⬝ₘ xs 2)) := by
          have ha : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0) := Definable.mem 3 0
          have hb : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 3) ∈ₘ (seq ⬝ₘ xs 2)) := by
            have h6 : Definable M (fun zs : Fin 6 → M => (zs 1 ⬝ₘ zs 3) = zs 4 ∧ (seq ⬝ₘ zs 2) = zs 5 ∧ zs 4 ∈ₘ zs 5) :=
              (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
                (((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)).and
                  (Definable.mem 4 5))
            exact (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs =>
              ⟨fun ⟨a, b, h1, h2, h3⟩ => by
                 have h1' : (xs 1 ⬝ₘ xs 3) = a := h1
                 have h2' : (seq ⬝ₘ xs 2) = b := h2
                 have h3' : a ∈ₘ b := h3
                 change (xs 1 ⬝ₘ xs 3) ∈ₘ (seq ⬝ₘ xs 2); rw [h1', h2']; exact h3',
               fun h => ⟨xs 1 ⬝ₘ xs 3, seq ⬝ₘ xs 2, rfl, rfl, h⟩⟩
          exact ha.imp hb
        have h3 : Def3 M (fun k f n => n ∈ₘ omegaM M ∧ ∀ i : M, i ∈ₘ k → (f ⬝ₘ i) ∈ₘ (seq ⬝ₘ n)) :=
          (Def3.of_def1_2 (Def1.mem_const (omegaM M))).and (Definable.all h4)
        have h2 : Def2 M (fun k f => IsFuncM f k β → ∃ n : M, n ∈ₘ omegaM M ∧ ∀ i : M, i ∈ₘ k → (f ⬝ₘ i) ∈ₘ (seq ⬝ₘ n)) :=
          ((Def2.of_def3_third β def3_isFuncM).swap).imp (Def2.ex_of_def3 h3)
        exact Def1.all_of_def2 h2
      obtain ⟨n, hn, hbd⟩ := omegaM_ind hQ
        (fun f _ => ⟨emptyM M, natToM_mem_omegaM 0, fun i hi => (notMem_emptyM i hi).elim⟩)
        (fun m hm ih f hf => by
          obtain ⟨n₁, hn₁, hbd1⟩ := ih (restrictM f m) (isFuncM_restrict hf fun z hz => mem_succOrdM.mpr (Or.inr hz))
          have hfm_β : (f ⬝ₘ m) ∈ₘ β := appM_mem hf (mem_succOrdM.mpr (Or.inl rfl))
          rcases mem_sUnionM.mp hfm_β with ⟨y, hy, hfmy⟩
          rcases mem_ranM.mp hy with ⟨n₂, hn₂y⟩
          have hn₂ : n₂ ∈ₘ omegaM M := (opairM_mem_prodM.mp (hseq_κ.1 _ hn₂y)).1
          have hfm_n₂ : (f ⬝ₘ m) ∈ₘ (seq ⬝ₘ n₂) := (appM_eq_of_mem hseq_κ hn₂y).symm ▸ hfmy
          let n := n₁ ∪ₘ n₂
          have hn_ω : n ∈ₘ omegaM M := by
            change (n₁ ∪ₘ n₂) ∈ₘ omegaM M
            rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hn₁) (isOrdinalM_mem omegaM_isOrdinal hn₂) with h | h
            · rw [h]; exact hn₁
            · rw [h]; exact hn₂
          refine ⟨n, hn_ω, fun i hi => ?_⟩
          rcases mem_succOrdM.mp hi with rfl | him
          · exact hseq_mono n₂ n hn₂ hn_ω (fun z hz => mem_unionM.mpr (Or.inr hz)) _ hfm_n₂
          · have h1 : (f ⬝ₘ i) ∈ₘ (seq ⬝ₘ n₁) := by
              rw [← appM_restrict hf (fun z hz => mem_succOrdM.mpr (Or.inr hz)) him]
              exact hbd1 i him
            exact hseq_mono n₁ n hn₁ hn_ω (fun z hz => mem_unionM.mpr (Or.inl hz)) _ h1)
        (fstM p) (hS_ops p hpS).1 t ht_fn
      refine ⟨n, hn, mem_funsM.mpr ⟨fun r hr => ?_, fun i hi => ?_⟩⟩
      · rcases mem_prodM.mp (ht_fn.1 r hr) with ⟨i, hi, y, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hi, (appM_eq_of_mem ht_fn hr).symm ▸ hbd i hi⟩
      · obtain ⟨y, _, hiy, huniq⟩ := ht_fn.2 i hi
        exact ⟨y, (appM_eq_of_mem ht_fn hiy).symm ▸ hbd i hi, hiy, huniq⟩
    obtain ⟨n, hn, htn⟩ := ht_in_n
    have hval_sn : (sndM p ⬝ₘ t) ∈ₘ (seq ⬝ₘ succOrdM n) := by
      rw [hseq_succ n hn]
      exact (ordMinM_spec hStepR (hStep_ex _ (hseq_in_κ n hn))).2.1.2.2 p hpS t htn
    exact hβ_ord.1 _ (hseq_lt_β (succOrdM n) (mem_omegaM_succ hn)) _ hval_sn
  · -- Closure at limit ordinals `< κ`!
    intro γ hγκ hγlim hunb
    refine (mem_sepM hP).mpr ⟨hγκ, ?_, ?_⟩
    · -- `α₀ ∈ₘ γ`: wait — only true if `α₀ ∈ₘ γ`! Note `C` restricted to `> α₀` IS closed at limits
      -- ONLY because every `β ∈ C` already has `α₀ ∈ β`, and `γ` is a limit of elements of `C`!
      obtain ⟨e₀, he₀⟩ := hγlim.2.1
      obtain ⟨β, hβC, _, hβγ⟩ := hunb e₀ he₀
      have hαβ : α₀ ∈ₘ β := ((mem_sepM hP).mp hβC).2.1
      exact (isOrdinalM_mem hκ_inf.1.1 hγκ).1 β hβγ α₀ hαβ
    · intro p hpS t ht
      -- `t : k → γ` is a finite function into limit ordinal `γ`, so `ranM t ⊆ β` for some `β ∈ C ∩ γ`!
      have hkω : fstM p ∈ₘ omegaM M := (hS_ops p hpS).1
      have ht_fn : IsFuncM t (fstM p) γ := mem_funsM.mp ht
      -- `sUnionM (ranM t) ∈ₘ γ` since `ranM t` is a finite set of ordinals `< γ` and `γ` is a limit!
      have hran_bd : ∃ η : M, η ∈ₘ γ ∧ ∀ i : M, i ∈ₘ fstM p → (t ⬝ₘ i) ∈ₘ η := by
        have hQ : Def1 M (fun k => ∀ f : M, IsFuncM f k γ → ∃ η : M, η ∈ₘ γ ∧ ∀ i : M, i ∈ₘ k → (f ⬝ₘ i) ∈ₘ η) := by
          have h4 : Definable M (fun xs : Fin 4 → M =>
              -- xs 0 = k, xs 1 = f, xs 2 = η, xs 3 = i
              xs 3 ∈ₘ xs 0 → (xs 1 ⬝ₘ xs 3) ∈ₘ xs 2) := by
            have ha : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0) := Definable.mem 3 0
            have hb : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 3) ∈ₘ xs 2) := by
              have h5 : Definable M (fun ys : Fin 5 → M => (ys 1 ⬝ₘ ys 3) = ys 4 ∧ ys 4 ∈ₘ ys 2) :=
                (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
                  (Definable.mem 4 2)
              exact (Definable.ex h5).iff_of_equiv fun xs =>
                ⟨fun ⟨v, hv, hm⟩ => by
                   have hv' : (xs 1 ⬝ₘ xs 3) = v := hv
                   have hm' : v ∈ₘ xs 2 := hm
                   change (xs 1 ⬝ₘ xs 3) ∈ₘ xs 2; rwa [hv'],
                 fun hm => ⟨xs 1 ⬝ₘ xs 3, rfl, hm⟩⟩
            exact ha.imp hb
          have h3 : Def3 M (fun k f η => η ∈ₘ γ ∧ ∀ i : M, i ∈ₘ k → (f ⬝ₘ i) ∈ₘ η) :=
            (Def3.of_def1_2 (Def1.mem_const γ)).and (Definable.all h4)
          have h2 : Def2 M (fun k f => IsFuncM f k γ → ∃ η : M, η ∈ₘ γ ∧ ∀ i : M, i ∈ₘ k → (f ⬝ₘ i) ∈ₘ η) :=
            ((Def2.of_def3_third γ def3_isFuncM).swap).imp (Def2.ex_of_def3 h3)
          exact Def1.all_of_def2 h2
        refine omegaM_ind hQ ?_ ?_ (fstM p) hkω t ht_fn
        · intro f _
          obtain ⟨η₀, hη₀⟩ := hγlim.2.1
          exact ⟨η₀, hη₀, fun i hi => (notMem_emptyM i hi).elim⟩
        · intro m hm ih f hf
          have hfr : IsFuncM (restrictM f m) m γ := isFuncM_restrict hf (fun z hz => mem_succOrdM.mpr (Or.inr hz))
          obtain ⟨η₁, hη₁, hbd1⟩ := ih (restrictM f m) hfr
          have hfm : (f ⬝ₘ m) ∈ₘ γ := appM_mem hf (mem_succOrdM.mpr (Or.inl rfl))
          obtain ⟨η₂, hη₂, hlt₂⟩ := hγlim.2.2 (η₁ ∪ₘ (f ⬝ₘ m)) (by
            rcases ord_union_eq_max (isOrdinalM_mem hγlim.1 hη₁) (isOrdinalM_mem hγlim.1 hfm) with h | h
            · rw [h]; exact hη₁
            · rw [h]; exact hfm)
          refine ⟨η₂, hη₂, fun i hi => ?_⟩
          rcases mem_succOrdM.mp hi with rfl | him
          · rcases ord_union_eq_max (isOrdinalM_mem hγlim.1 hη₁) (isOrdinalM_mem hγlim.1 hfm) with h | h
            · have hsub : (f ⬝ₘ i) ⊆ₘ η₁ := fun z hz => by
                have : z ∈ₘ (η₁ ∪ₘ (f ⬝ₘ i)) := mem_unionM.mpr (Or.inr hz)
                rwa [h] at this
              rcases (ord_sub_iff (isOrdinalM_mem hγlim.1 hfm) (isOrdinalM_mem hγlim.1 hη₁)).mp hsub with hlt | heq
              · exact (isOrdinalM_mem hγlim.1 hη₂).1 η₁ (h ▸ hlt₂) _ hlt
              · rw [heq]; exact h ▸ hlt₂
            · exact h ▸ hlt₂
          · have h1 : (f ⬝ₘ i) ∈ₘ η₁ := by
              rw [← appM_restrict hf (fun z hz => mem_succOrdM.mpr (Or.inr hz)) him]
              exact hbd1 i him
            rcases ord_union_eq_max (isOrdinalM_mem hγlim.1 hη₁) (isOrdinalM_mem hγlim.1 hfm) with h | h
            · exact (isOrdinalM_mem hγlim.1 hη₂).1 η₁ (h ▸ hlt₂) _ h1
            · have hsub : η₁ ⊆ₘ (f ⬝ₘ m) := fun z hz => by
                have : z ∈ₘ (η₁ ∪ₘ (f ⬝ₘ m)) := mem_unionM.mpr (Or.inl hz)
                rwa [h] at this
              exact (isOrdinalM_mem hγlim.1 hη₂).1 _ (h ▸ hlt₂) _ (hsub _ h1)
      obtain ⟨η, hηγ, htη⟩ := hran_bd
      obtain ⟨β, hβC, hηβ, hβγ⟩ := hunb η hηγ
      have ht_β : t ∈ₘ funsM (fstM p) β := mem_funsM.mpr
        ⟨fun q hq => by
          rcases mem_prodM.mp (ht_fn.1 q hq) with ⟨i, hi, y, _, rfl⟩
          have hy : y = (t ⬝ₘ i) := (appM_eq_of_mem ht_fn hq).symm
          exact opairM_mem_prodM.mpr ⟨hi, (isOrdinalM_mem hγlim.1 hβγ).1 η hηβ y (hy ▸ htη i hi)⟩,
         fun i hi => by
          obtain ⟨y, _, hiy, huniq⟩ := ht_fn.2 i hi
          have hy : y = (t ⬝ₘ i) := (appM_eq_of_mem ht_fn hiy).symm
          exact ⟨y, (isOrdinalM_mem hγlim.1 hβγ).1 η hηβ y (hy ▸ htη i hi), hiy, huniq⟩⟩
      exact hγlim.1.1 β hβγ _ (((mem_sepM hP).mp hβC).2.2 p hpS t ht_β)

/-! ### 2. Index Set `[X]^{≤ 2}`, Tagged Operations, and Indiscernible Systems -/

lemma def1_isSubLe2 (X : M) :
    Def1 M (fun s => s = emptyM M ∨ (∃ a : M, a ∈ₘ X ∧ s = singM a) ∨
        (∃ a : M, a ∈ₘ X ∧ ∃ b : M, b ∈ₘ X ∧ s = pairM a b)) := by
  have hpeq : Def3 M (fun s a b => s = pairM a b) :=
    (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0)).iff_of_equiv
      fun xs => by simp [eq_comm]
  exact (Def1.eq_const (emptyM M)).or
    ((Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const X)).and
        (defFn1_singM.swap.iff_of_equiv fun _ _ => eq_comm))).or
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const X)).and
        (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const X)).and hpeq)))))

/-- The set `[X]^{≤ 2}` of subsets of `X` of cardinality at most `2`. -/
noncomputable def subLe2M (X : M) : M :=
  sepM (powersetM X) (def1_isSubLe2 X)

lemma mem_subLe2M {X s : M} :
    s ∈ₘ subLe2M X ↔
      s = emptyM M ∨ (∃ a : M, a ∈ₘ X ∧ s = singM a) ∨
        (∃ a : M, a ∈ₘ X ∧ ∃ b : M, b ∈ₘ X ∧ s = pairM a b) := by
  rw [subLe2M, mem_sepM, mem_powersetM]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact emptyM_sub X
    · intro z hz; exact (mem_singM.mp hz) ▸ ha
    · intro z hz; rcases mem_pairM.mp hz with rfl | rfl <;> assumption

lemma emptyM_mem_subLe2M (X : M) : emptyM M ∈ₘ subLe2M X :=
  mem_subLe2M.mpr (Or.inl rfl)

lemma singM_mem_subLe2M {X a : M} (ha : a ∈ₘ X) : singM a ∈ₘ subLe2M X :=
  mem_subLe2M.mpr (Or.inr (Or.inl ⟨a, ha, rfl⟩))

lemma pairM_mem_subLe2M {X a b : M} (ha : a ∈ₘ X) (hb : b ∈ₘ X) : pairM a b ∈ₘ subLe2M X :=
  mem_subLe2M.mpr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩))

lemma interM_mem_subLe2M {X s t : M} (hs : s ∈ₘ subLe2M X) (_ht : t ∈ₘ subLe2M X) :
    (s ∩ₘ t) ∈ₘ subLe2M X := by
  rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
  · have : (emptyM M ∩ₘ t) = emptyM M := extM fun z => by simp [mem_interM, notMem_emptyM]
    rw [this]; exact emptyM_mem_subLe2M X
  · by_cases hat : a ∈ₘ t
    · have : (singM a ∩ₘ t) = singM a := extM fun z => by
        rw [mem_interM, mem_singM]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hat⟩⟩
      rw [this]; exact singM_mem_subLe2M ha
    · have : (singM a ∩ₘ t) = emptyM M := extM fun z => by
        rw [mem_interM, mem_singM]; exact ⟨fun ⟨h1, h2⟩ => (hat (h1 ▸ h2)).elim, fun h => (notMem_emptyM z h).elim⟩
      rw [this]; exact emptyM_mem_subLe2M X
  · by_cases hat : a ∈ₘ t
    · by_cases hbt : b ∈ₘ t
      · have : (pairM a b ∩ₘ t) = pairM a b := extM fun z => by
          rw [mem_interM, mem_pairM]; exact ⟨fun h => h.1, fun h => ⟨h, h.elim (fun h1 => h1 ▸ hat) (fun h2 => h2 ▸ hbt)⟩⟩
        rw [this]; exact pairM_mem_subLe2M ha hb
      · have : (pairM a b ∩ₘ t) = singM a := extM fun z => by
          rw [mem_interM, mem_pairM, mem_singM]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hzb => (hbt (hzb ▸ h2)).elim), fun h => ⟨Or.inl h, h ▸ hat⟩⟩
        rw [this]; exact singM_mem_subLe2M ha
    · by_cases hbt : b ∈ₘ t
      · have : (pairM a b ∩ₘ t) = singM b := extM fun z => by
          rw [mem_interM, mem_pairM, mem_singM]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hza => (hat (hza ▸ h2)).elim) id, fun h => ⟨Or.inr h, h ▸ hbt⟩⟩
        rw [this]; exact singM_mem_subLe2M hb
      · have : (pairM a b ∩ₘ t) = emptyM M := extM fun z => by
          rw [mem_interM, mem_pairM]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hza => (hat (hza ▸ h2)).elim) (fun hzb => (hbt (hzb ▸ h2)).elim),
                 fun h => (notMem_emptyM z h).elim⟩
        rw [this]; exact emptyM_mem_subLe2M X

/-- A set `S` of arity-tagged finitary operations on `κ`: each `p ∈ S` is `opairM k f`
with `k ∈ ω` and `IsFuncM f (funsM k κ) κ`. -/
def IsTaggedOpsM (κ S : M) : Prop :=
  ∀ p : M, p ∈ₘ S → fstM p ∈ₘ omegaM M ∧ IsFuncM (sndM p) (funsM (fstM p) κ) κ

/-- A `[Sh88]` Claim 2.7 indiscernible system `(δ, θ, N, h)` for a tagged algebra `(κ, S)`:
- `δ ∈ κ` is a limit ordinal of cofinality `ω₁`,
- `θ : ω₁ → δ` is strictly increasing and cofinal in `δ`,
- `N : [ω₁]^{≤ 2} → 𝒫(δ)` assigns `S`-closed subsets of `δ` of cardinality `ω₁` containing `ω₁`,
- `h` assigns order-preserving `S`-isomorphisms `h_{s, t} : N_s ≃ N_t` for `|s| = |t|`,
- `N_s ∩ N_t = N_{s ∩ t}`, `θ_ξ = min(N_{ {ξ} } \ N_∅)`, and `θ_ζ = min(N_{ {ξ, ζ} } \ N_{ {ξ} })`. -/
def IsIndiscSystemM (κ S δ θ N h : M) : Prop :=
  let ω₁ := succCardM (omegaM M)
  δ ∈ₘ κ ∧ IsLimitOrdM δ ∧
  IsFuncM θ ω₁ δ ∧
  (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ → (θ ⬝ₘ ξ) ∈ₘ (θ ⬝ₘ ζ)) ∧
  (∀ γ : M, γ ∈ₘ δ → ∃ ξ : M, ξ ∈ₘ ω₁ ∧ γ ∈ₘ (θ ⬝ₘ ξ)) ∧
  IsFuncM N (subLe2M ω₁) (powersetM δ) ∧
  (∀ s : M, s ∈ₘ subLe2M ω₁ →
    ω₁ ⊆ₘ (N ⬝ₘ s) ∧ CardEqM (N ⬝ₘ s) ω₁ ∧
    (∃ γ : M, γ ∈ₘ δ ∧ (N ⬝ₘ s) ⊆ₘ γ) ∧
    (∀ p : M, p ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM p) (N ⬝ₘ s) → (sndM p ⬝ₘ t) ∈ₘ (N ⬝ₘ s))) ∧
  (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ →
    ((N ⬝ₘ s) ∩ₘ (N ⬝ₘ t)) = (N ⬝ₘ (s ∩ₘ t))) ∧
  (∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
    let f := h ⬝ₘ opairM s t
    IsBijM f (N ⬝ₘ s) (N ⬝ₘ t) ∧
    (∀ x y : M, x ∈ₘ (N ⬝ₘ s) → y ∈ₘ (N ⬝ₘ s) → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y))) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ emptyM M) → (f ⬝ₘ x) = x) ∧
    (∀ p : M, p ∈ₘ S → ∀ a : M, a ∈ₘ funsM (fstM p) (N ⬝ₘ s) →
      (f ⬝ₘ (sndM p ⬝ₘ a)) = (sndM p ⬝ₘ compM f a (fstM p)))) ∧
  (∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ x : M, x ∈ₘ (N ⬝ₘ s) → ((h ⬝ₘ opairM s s) ⬝ₘ x) = x) ∧
  (∀ s t u : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → u ∈ₘ subLe2M ω₁ →
    cardM s = cardM t → cardM t = cardM u →
    ∀ x : M, x ∈ₘ (N ⬝ₘ s) →
      ((h ⬝ₘ opairM t u) ⬝ₘ ((h ⬝ₘ opairM s t) ⬝ₘ x)) = ((h ⬝ₘ opairM s u) ⬝ₘ x)) ∧
  (∀ ξ₁ ζ₁ ξ₂ ζ₂ : M, ξ₁ ∈ₘ ω₁ → ζ₁ ∈ₘ ω₁ → ξ₂ ∈ₘ ω₁ → ζ₂ ∈ₘ ω₁ →
    ξ₁ ∈ₘ ζ₁ → ξ₂ ∈ₘ ζ₂ →
    (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ₁) →
      ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ξ₁) (singM ξ₂)) ⬝ₘ x)) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ singM ζ₁) →
      ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ζ₁) (singM ζ₂)) ⬝ₘ x))) ∧
  (∀ ξ : M, ξ ∈ₘ ω₁ →
    (θ ⬝ₘ ξ) ∈ₘ (N ⬝ₘ singM ξ) ∧ ¬ ((θ ⬝ₘ ξ) ∈ₘ (N ⬝ₘ emptyM M)) ∧
    (∀ y : M, y ∈ₘ (N ⬝ₘ emptyM M) → y ∈ₘ (θ ⬝ₘ ξ)) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ) → ¬ (x ∈ₘ (N ⬝ₘ emptyM M)) → (θ ⬝ₘ ξ) ⊆ₘ x)) ∧
  (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
    (θ ⬝ₘ ζ) ∈ₘ (N ⬝ₘ pairM ξ ζ) ∧ ¬ ((θ ⬝ₘ ζ) ∈ₘ (N ⬝ₘ singM ξ)) ∧
    (∀ y : M, y ∈ₘ (N ⬝ₘ singM ξ) → y ∈ₘ (θ ⬝ₘ ζ)) ∧
    (∀ x : M, x ∈ₘ (N ⬝ₘ pairM ξ ζ) → ¬ (x ∈ₘ (N ⬝ₘ singM ξ)) → (θ ⬝ₘ ζ) ⊆ₘ x)) ∧
  (∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ →
    ((h ⬝ₘ opairM (singM ξ) (singM ζ)) ⬝ₘ (θ ⬝ₘ ξ)) = (θ ⬝ₘ ζ))

/-! ### 3. Composition-Closed Algebra of Tagged Operations (`exists_tagged_closure`) -/

lemma def1_tagComp (κ m g fs : M) :
    Def1 M (fun q => ∃ u : M, u ∈ₘ funsM m κ ∧
      (∀ i : M, i ∈ₘ m → opairM (fstM q) (u ⬝ₘ i) ∈ₘ sndM (fs ⬝ₘ i)) ∧
      opairM u (sndM q) ∈ₘ g) := by
  have hbody : Definable M (fun xs : Fin 3 → M =>
      xs 2 ∈ₘ m → opairM (fstM (xs 0)) (xs 1 ⬝ₘ xs 2) ∈ₘ sndM (fs ⬝ₘ xs 2)) := by
    have ha : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ m) :=
      (Def1.mem_const m).reindex (fun _ : Fin 1 => 2)
    have hb : Definable M (fun xs : Fin 3 → M =>
        opairM (fstM (xs 0)) (xs 1 ⬝ₘ xs 2) ∈ₘ sndM (fs ⬝ₘ xs 2)) := by
      have h7 : Definable M (fun ys : Fin 7 → M =>
          fstM (ys 0) = ys 3 ∧ (ys 1 ⬝ₘ ys 2) = ys 4 ∧ opairM (ys 3) (ys 4) = ys 5 ∧
          sndM (fs ⬝ₘ ys 2) = ys 6 ∧ ys 5 ∈ₘ ys 6) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4)).and
            ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)).and
              (((DefFn1.comp (DefFn2.fix_left defFn2_appM fs) defFn1_sndM).reindex
                  (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6)).and
                (Definable.mem 5 6))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7)))).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ => by
           have h1' : fstM (xs 0) = a := h1
           have h2' : (xs 1 ⬝ₘ xs 2) = b := h2
           have h3' : opairM a b = c := h3
           have h4' : sndM (fs ⬝ₘ xs 2) = d := h4
           have h5' : c ∈ₘ d := h5
           rw [← h4', ← h3', ← h1', ← h2'] at h5'; exact h5',
         fun h => ⟨fstM (xs 0), xs 1 ⬝ₘ xs 2, opairM (fstM (xs 0)) (xs 1 ⬝ₘ xs 2),
           sndM (fs ⬝ₘ xs 2), rfl, rfl, rfl, rfl, h⟩⟩
    exact ha.imp hb
  have h2 : Def2 M (fun q u => u ∈ₘ funsM m κ ∧
      (∀ i : M, i ∈ₘ m → opairM (fstM q) (u ⬝ₘ i) ∈ₘ sndM (fs ⬝ₘ i)) ∧
      opairM u (sndM q) ∈ₘ g) := by
    have h2a : Def2 M (fun _ u => u ∈ₘ funsM m κ) := Def2.of_def1_right (Def1.mem_const (funsM m κ))
    have h2b : Def2 M (fun q u => ∀ i : M, i ∈ₘ m → opairM (fstM q) (u ⬝ₘ i) ∈ₘ sndM (fs ⬝ₘ i)) :=
      Definable.all hbody
    have h2c : Def2 M (fun q u => opairM u (sndM q) ∈ₘ g) := by
      have h4 : Definable M (fun ys : Fin 4 → M => sndM (ys 0) = ys 2 ∧ opairM (ys 1) (ys 2) = ys 3 ∧ ys 3 ∈ₘ g) :=
        (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
            ((Def1.mem_const g).reindex (fun _ : Fin 1 => 3)))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by
           have h1' : sndM (xs 0) = a := h1
           have h2' : opairM (xs 1) a = b := h2
           have h3' : b ∈ₘ g := h3
           rw [← h2', ← h1'] at h3'; exact h3',
         fun h => ⟨sndM (xs 0), opairM (xs 1) (sndM (xs 0)), rfl, rfl, h⟩⟩
    exact h2a.and (h2b.and h2c)
  exact Def1.ex_of_def2 h2

/-- `tagCompFn κ m g k fs` is the `k`-ary composition `t ↦ g (fun i < m => sndM (fs i) t)`. -/
noncomputable def tagCompFn (κ m g k fs : M) : M :=
  sepM (prodM (funsM k κ) κ) (def1_tagComp κ m g fs)

lemma tagCompFn_spec {κ m g k fs : M}
    (hg : IsFuncM g (funsM m κ) κ)
    (hfs : ∀ i : M, i ∈ₘ m → IsFuncM (sndM (fs ⬝ₘ i)) (funsM k κ) κ) :
    IsFuncM (tagCompFn κ m g k fs) (funsM k κ) κ ∧
    ∀ t : M, t ∈ₘ funsM k κ →
      ∃ u : M, u ∈ₘ funsM m κ ∧
        (∀ i : M, i ∈ₘ m → (u ⬝ₘ i) = ((sndM (fs ⬝ₘ i)) ⬝ₘ t)) ∧
        (tagCompFn κ m g k fs ⬝ₘ t) = (g ⬝ₘ u) := by
  have hmem_tc : ∀ q : M, q ∈ₘ tagCompFn κ m g k fs ↔
      q ∈ₘ prodM (funsM k κ) κ ∧ ∃ u : M, u ∈ₘ funsM m κ ∧
        (∀ i : M, i ∈ₘ m → opairM (fstM q) (u ⬝ₘ i) ∈ₘ sndM (fs ⬝ₘ i)) ∧
        opairM u (sndM q) ∈ₘ g := fun _ => mem_sepM _
  have hex_u : ∀ t : M, t ∈ₘ funsM k κ →
      ∃ u : M, u ∈ₘ funsM m κ ∧ ∀ i : M, i ∈ₘ m → (u ⬝ₘ i) = ((sndM (fs ⬝ₘ i)) ⬝ₘ t) := by
    intro t ht
    have hfn_def : DefFn1 M (fun i => (sndM (fs ⬝ₘ i)) ⬝ₘ t) :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM fs) defFn1_sndM)
        (DefFn2.fix_right defFn2_appM t)
    have hrange : ∀ i : M, i ∈ₘ m → ((sndM (fs ⬝ₘ i)) ⬝ₘ t) ∈ₘ κ :=
      fun i hi => appM_mem (hfs i hi) ht
    let u := mkFuncM m hfn_def
    exact ⟨u, mem_funsM.mpr (isFuncM_mkFuncM hfn_def hrange),
      fun i hi => appM_mkFuncM hfn_def hrange hi⟩
  have hfn : IsFuncM (tagCompFn κ m g k fs) (funsM k κ) κ := by
    refine ⟨fun q hq => ((hmem_tc q).mp hq).1, fun t ht => ?_⟩
    obtain ⟨u, hu, hu_app⟩ := hex_u t ht
    have hgu : (g ⬝ₘ u) ∈ₘ κ := appM_mem hg hu
    refine ⟨g ⬝ₘ u, hgu, (hmem_tc _).mpr ⟨opairM_mem_prodM.mpr ⟨ht, hgu⟩, u, hu,
      fun i hi => by
        rw [fstM_opairM, hu_app i hi]; exact opairM_appM_mem (hfs i hi) ht,
      by rw [sndM_opairM]; exact opairM_appM_mem hg hu⟩, fun y hy => ?_⟩
    rcases (hmem_tc _).mp hy with ⟨_, u', hu', hu'i, hu'g⟩
    simp only [fstM_opairM, sndM_opairM] at hu'i hu'g
    have hu_eq : u' = u := func_extM (mem_funsM.mp hu') (mem_funsM.mp hu) fun i hi => by
      rw [hu_app i hi]; exact (appM_eq_of_mem (hfs i hi) (hu'i i hi)).symm
    rw [hu_eq] at hu'g
    exact (appM_eq_of_mem hg hu'g).symm
  refine ⟨hfn, fun t ht => ?_⟩
  obtain ⟨u, hu, hu_app⟩ := hex_u t ht
  refine ⟨u, hu, hu_app, appM_eq_of_mem hfn ((hmem_tc _).mpr ⟨opairM_mem_prodM.mpr ⟨ht, appM_mem hg hu⟩,
    u, hu, fun i hi => by rw [fstM_opairM, hu_app i hi]; exact opairM_appM_mem (hfs i hi) ht,
    by rw [sndM_opairM]; exact opairM_appM_mem hg hu⟩)⟩

/-- Given `S` of tagged finitary operations on `κ` with `|S| ≤ ω₁`, there exists an algebra
`T ⊇ S` of tagged finitary operations on `κ` with `|T| ≤ ω₁`, containing all projections
`tagProj k i`, all constants `tagConst k γ` (`γ ∈ ω₁`), and closed under `tagCompFn`. -/
lemma exists_tagged_closure {κ S : M} (_hκ : IsInfCardinalM κ) (_hωκ : omegaM M ∈ₘ κ)
    (hω₁κ : succCardM (omegaM M) ⊆ₘ κ)
    (hS_ops : IsTaggedOpsM κ S) (hS_card : CardLeM S (succCardM (omegaM M))) :
    ∃ T : M, S ⊆ₘ T ∧ IsTaggedOpsM κ T ∧ CardLeM T (succCardM (omegaM M)) ∧
      (∀ k i : M, k ∈ₘ omegaM M → i ∈ₘ k →
        ∃ f : M, opairM k f ∈ₘ T ∧ ∀ t : M, t ∈ₘ funsM k κ → (f ⬝ₘ t) = (t ⬝ₘ i)) ∧
      (∀ k γ : M, k ∈ₘ omegaM M → γ ∈ₘ succCardM (omegaM M) →
        ∃ f : M, opairM k f ∈ₘ T ∧ ∀ t : M, t ∈ₘ funsM k κ → (f ⬝ₘ t) = γ) ∧
      (∀ p k fs : M, p ∈ₘ T → k ∈ₘ omegaM M → fs ∈ₘ funsM (fstM p) T →
        (∀ i : M, i ∈ₘ fstM p → fstM (fs ⬝ₘ i) = k) →
        opairM k (tagCompFn κ (fstM p) (sndM p) k fs) ∈ₘ T) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  -- Build base generators `Projs` (`(k, i) ↦ opairM k (fun t => t ⬝ₘ i)`) and `Consts` (`(k, γ) ↦ opairM k (fun _ => γ)`).
  have hproj_pred : ∀ q : M, Def1 M (fun p => sndM p = (fstM p ⬝ₘ sndM q)) := fun q => by
    have h3 : Definable M (fun xs : Fin 3 → M =>
        fstM (xs 0) = xs 1 ∧ (xs 1 ⬝ₘ sndM q) = xs 2 ∧ sndM (xs 0) = xs 2) :=
      (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
        (((DefFn2.fix_right defFn2_appM (sndM q)).reindex
            (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
          (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)))
    exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
      ⟨fun ⟨t, y, h1, h2, h3⟩ => by
         have h1' : fstM (xs 0) = t := h1
         have h2' : (t ⬝ₘ sndM q) = y := h2
         have h3' : sndM (xs 0) = y := h3
         change sndM (xs 0) = (fstM (xs 0) ⬝ₘ sndM q); rw [h3', ← h2', ← h1'],
       fun h => ⟨fstM (xs 0), sndM (xs 0), rfl, h.symm, rfl⟩⟩
  have hproj_def : DefFn1 M (fun q => opairM (fstM q)
      (sepM (prodM (funsM (fstM q) κ) κ) (hproj_pred q))) := by
    -- We prove `DefFn1` via `y = opairM (fstM q) f` where `f` is uniquely characterized by its members!
    have h4 : Definable M (fun xs : Fin 4 → M =>
        -- xs 0 = q, xs 1 = f, xs 2 = p (pair (t, v)), xs 3 = ...
        xs 2 ∈ₘ xs 1 ↔ xs 2 ∈ₘ prodM (funsM (fstM (xs 0)) κ) κ ∧ sndM (xs 2) = (fstM (xs 2) ⬝ₘ sndM (xs 0))) := by
      have hl : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ xs 1) := Definable.mem 2 1
      have hr1 : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ prodM (funsM (fstM (xs 0)) κ) κ) := by
        have h7 : Definable M (fun ys : Fin 7 → M =>
            fstM (ys 0) = ys 4 ∧ funsM (ys 4) κ = ys 5 ∧ prodM (ys 5) κ = ys 6 ∧ ys 2 ∈ₘ ys 6) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            (((DefFn2.fix_right defFn2_funsM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
              (((DefFn2.fix_right defFn2_prodM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6)).and
                (Definable.mem 2 6)))
        exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : fstM (xs 0) = a := h1
             have h2' : funsM a κ = b := h2
             have h3' : prodM b κ = c := h3
             have h4' : xs 2 ∈ₘ c := h4
             rw [← h3', ← h2', ← h1'] at h4'; exact h4',
           fun h => ⟨fstM (xs 0), funsM (fstM (xs 0)) κ, prodM (funsM (fstM (xs 0)) κ) κ, rfl, rfl, rfl, h⟩⟩
      have hr2 : Definable M (fun xs : Fin 4 → M => sndM (xs 2) = (fstM (xs 2) ⬝ₘ sndM (xs 0))) := by
        have h7 : Definable M (fun ys : Fin 7 → M =>
            sndM (ys 2) = ys 4 ∧ fstM (ys 2) = ys 5 ∧ sndM (ys 0) = ys 6 ∧ (ys 5 ⬝ₘ ys 6) = ys 4) :=
          (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
            ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)).and
              ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6)).and
                (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 4))))
        exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : sndM (xs 2) = a := h1
             have h2' : fstM (xs 2) = b := h2
             have h3' : sndM (xs 0) = c := h3
             have h4' : (b ⬝ₘ c) = a := h4
             rw [h1', ← h4', ← h2', ← h3'],
           fun h => ⟨sndM (xs 2), fstM (xs 2), sndM (xs 0), rfl, rfl, rfl, h.symm⟩⟩
      exact hl.iff (hr1.and hr2)
    have hfn_eq : Def2 M (fun q f => ∀ p : M, p ∈ₘ f ↔
        p ∈ₘ prodM (funsM (fstM q) κ) κ ∧ sndM p = (fstM p ⬝ₘ sndM q)) :=
      (Definable.all (Definable.all h4)).iff_of_equiv fun xs =>
        ⟨fun h p => h p p, fun h p _ => h p⟩
    have h4' : Definable M (fun xs : Fin 4 → M =>
        fstM (xs 0) = xs 2 ∧ (∀ p : M, p ∈ₘ xs 3 ↔
          p ∈ₘ prodM (funsM (fstM (xs 0)) κ) κ ∧ sndM p = (fstM p ⬝ₘ sndM (xs 0))) ∧
        opairM (xs 2) (xs 3) = xs 1) :=
      (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        ((hfn_eq.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
    exact (Definable.ex (Definable.ex h4')).iff_of_equiv fun xs =>
      ⟨fun ⟨a, f, h1, h2, h3⟩ => by
         have h1' : fstM (xs 0) = a := h1
         have h3' : opairM a f = xs 1 := h3
         have hfeq : f = sepM (prodM (funsM (fstM (xs 0)) κ) κ) (hproj_pred (xs 0)) :=
           extM fun p => (show p ∈ₘ f ↔ p ∈ₘ prodM (funsM (fstM (xs 0)) κ) κ ∧ sndM p = (fstM p ⬝ₘ sndM (xs 0)) from h2 p).trans
             (mem_sepM (hproj_pred (xs 0))).symm
         rw [← h3', ← h1', hfeq],
       fun h => ⟨fstM (xs 0), sepM (prodM (funsM (fstM (xs 0)) κ) κ) (hproj_pred (xs 0)),
         rfl, fun p => mem_sepM (hproj_pred (xs 0)), h⟩⟩
  have hconst_def : DefFn1 M (fun q => opairM (fstM q) (prodM (funsM (fstM q) κ) (singM (sndM q)))) := by
    have h6 : Definable M (fun xs : Fin 6 → M =>
        fstM (xs 0) = xs 2 ∧ funsM (xs 2) κ = xs 3 ∧ singM (sndM (xs 0)) = xs 4 ∧
        prodM (xs 3) (xs 4) = xs 5 ∧ opairM (xs 2) (xs 5) = xs 1) :=
      (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (((DefFn2.fix_right defFn2_funsM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
          (((DefFn1.comp defFn1_sndM defFn1_singM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((defFn2_prodM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)).and
              (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 1)))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ => by
         have h1' : fstM (xs 0) = a := h1
         have h2' : funsM a κ = b := h2
         have h3' : singM (sndM (xs 0)) = c := h3
         have h4' : prodM b c = d := h4
         have h5' : opairM a d = xs 1 := h5
         rw [← h5', ← h4', ← h3', ← h2', ← h1'],
       fun h => ⟨fstM (xs 0), funsM (fstM (xs 0)) κ, singM (sndM (xs 0)),
         prodM (funsM (fstM (xs 0)) κ) (singM (sndM (xs 0))), rfl, rfl, rfl, rfl, h⟩⟩
  let Consts := imageM (prodM ω ω₁) hconst_def
  -- Keep only valid pairs `(k, i)` with `i ∈ k` in `Projs'`!
  have hProjDom_def : Def1 M (fun q => ∃ k i : M, fstM q = k ∧ sndM q = i ∧ i ∈ₘ k) := by
    have h3 : Definable M (fun xs : Fin 3 → M => fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2 ∧ xs 2 ∈ₘ xs 1) :=
      (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
        ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (Definable.mem 2 1))
    exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs => Iff.rfl
  let ProjDom := sepM (prodM ω ω) hProjDom_def
  let Projs' := imageM ProjDom hproj_def
  let S₀ := (S ∪ₘ Projs') ∪ₘ Consts
  have hS₀_ops : IsTaggedOpsM κ S₀ := by
    intro p hp
    rcases mem_unionM.mp hp with h12 | h3
    · rcases mem_unionM.mp h12 with h1 | h2
      · exact hS_ops p h1
      · rcases (mem_imageM hproj_def).mp h2 with ⟨q, hq, rfl⟩
        rcases (mem_sepM _).mp hq with ⟨hqprod, k, i, hfk, hsi, hik⟩
        have hfk' : fstM q = k := hfk
        have hsi' : sndM q = i := hsi
        have hik' : i ∈ₘ k := hik
        rcases mem_prodM.mp hqprod with ⟨k', hk', i', _, rfl⟩
        rw [fstM_opairM] at hfk'; rw [sndM_opairM] at hsi'; subst hfk'; subst hsi'
        rw [fstM_opairM, sndM_opairM, fstM_opairM]
        refine ⟨hk', fun r hr => ((mem_sepM _).mp hr).1, fun t ht => ?_⟩
        have hti : (t ⬝ₘ i') ∈ₘ κ := appM_mem (mem_funsM.mp ht) hik'
        refine ⟨t ⬝ₘ i', hti, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨ht, hti⟩,
          by simp [fstM_opairM, sndM_opairM]⟩, fun y hy => ?_⟩
        have h2 := ((mem_sepM _).mp hy).2
        simpa [fstM_opairM, sndM_opairM] using h2
    · rcases (mem_imageM hconst_def).mp h3 with ⟨q, hq, rfl⟩
      rcases mem_prodM.mp hq with ⟨k, hk, γ, hγ, rfl⟩
      rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM]
      have hγκ : γ ∈ₘ κ := hω₁κ γ hγ
      refine ⟨hk, fun r hr => ?_, fun t ht => ?_⟩
      · rcases mem_prodM.mp hr with ⟨t, ht, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨ht, (mem_singM.mp hy) ▸ hγκ⟩
      · refine ⟨γ, hγκ, opairM_mem_prodM.mpr ⟨ht, mem_singM.mpr rfl⟩,
          fun y hy => mem_singM.mp (opairM_mem_prodM.mp hy).2⟩
  have hS₀_card : CardLeM S₀ ω₁ := by
    have hP_le : CardLeM Projs' ω₁ :=
      cardLeM_trans (cardLeM_imageM hproj_def (fun _ => mem_imageM _))
        (cardLeM_trans (cardLeM_of_subM (sepM_sub _))
          (cardLeM_prod hω₁_inf (cardLeM_of_subM hω₁_inf.2) (cardLeM_of_subM hω₁_inf.2)))
    have hC_le : CardLeM Consts ω₁ :=
      cardLeM_trans (cardLeM_imageM hconst_def (fun _ => mem_imageM _))
        (cardLeM_prod hω₁_inf (cardLeM_of_subM hω₁_inf.2) (cardLeM_refl ω₁))
    exact cardLeM_union hω₁_inf (cardLeM_union hω₁_inf hS_card hP_le) hC_le
  -- Helper: `|funsM m X| ≤ ω₁` for any `m ∈ₘ ω` and `CardLeM X ω₁`!
  have hfuns_le_ω₁ : ∀ X : M, CardLeM X ω₁ → ∀ m : M, m ∈ₘ ω → CardLeM (funsM m X) ω₁ := by
    intro X hX
    have hQ : Def1 M (fun m => CardLeM (funsM m X) ω₁) :=
      Def1.comp_fn (DefFn2.fix_right defFn2_funsM X) (Def1.of_def2_right ω₁ def2_cardLeM)
    refine omegaM_ind hQ ?_ ?_
    · -- `funsM ∅ X = {∅}`
      have hsub : funsM (emptyM M) X ⊆ₘ singM (emptyM M) := fun f hf =>
        mem_singM.mpr (eq_emptyM_iff.mpr fun p hp => by
          rcases mem_prodM.mp ((mem_funsM.mp hf).1 p hp) with ⟨a, ha, _, _, _⟩
          exact notMem_emptyM a ha)
      have hsing : CardLeM (singM (emptyM M)) ω₁ := by
        let g := singM (opairM (emptyM M) (emptyM M))
        have hg : IsFuncM g (singM (emptyM M)) ω₁ :=
          ⟨fun p hp => by rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hω₁_inf.2 _ (natToM_mem_omegaM 0)⟩,
           fun a ha => ⟨emptyM M, hω₁_inf.2 _ (natToM_mem_omegaM 0), by rw [mem_singM.mp ha]; exact mem_singM.mpr rfl,
             fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
        exact ⟨g, hg, fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩
      exact cardLeM_trans (cardLeM_of_subM hsub) hsing
    · intro m hm ih
      -- Inject `funsM (succOrdM m) X` into `funsM m X × X` via `f ↦ (restrictM f m, f ⬝ₘ m)`!
      have hmap_def : DefFn1 M (fun f => opairM (restrictM f m) (f ⬝ₘ m)) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            restrictM (xs 0) m = xs 2 ∧ (xs 0 ⬝ₘ m) = xs 3 ∧ opairM (xs 2) (xs 3) = xs 1) :=
          ((DefFn2.fix_right defFn2_restrictM m).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            (((DefFn2.fix_right defFn2_appM m).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
        exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by
             have h1' : restrictM (xs 0) m = a := h1
             have h2' : (xs 0 ⬝ₘ m) = b := h2
             have h3' : opairM a b = xs 1 := h3
             rw [← h3', ← h1', ← h2'],
           fun h => ⟨restrictM (xs 0) m, xs 0 ⬝ₘ m, rfl, rfl, h⟩⟩
      have hrange : ∀ f : M, f ∈ₘ funsM (succOrdM m) X → opairM (restrictM f m) (f ⬝ₘ m) ∈ₘ prodM (funsM m X) X := fun f hf => by
        have hfn := mem_funsM.mp hf
        exact opairM_mem_prodM.mpr ⟨mem_funsM.mpr (isFuncM_restrict hfn fun z hz => mem_succOrdM.mpr (Or.inr hz)),
          appM_mem hfn (mem_succOrdM.mpr (Or.inl rfl))⟩
      let Φ := mkFuncM (funsM (succOrdM m) X) hmap_def
      have hΦ_inj : IsInjM Φ (funsM (succOrdM m) X) (prodM (funsM m X) X) := by
        refine ⟨isFuncM_mkFuncM hmap_def hrange, fun f₁ hf₁ f₂ hf₂ heq => ?_⟩
        rw [appM_mkFuncM hmap_def hrange hf₁, appM_mkFuncM hmap_def hrange hf₂] at heq
        obtain ⟨hres, hval⟩ := opairM_inj heq
        apply func_extM (mem_funsM.mp hf₁) (mem_funsM.mp hf₂)
        intro i hi
        rcases mem_succOrdM.mp hi with rfl | him
        · exact hval
        · rw [← appM_restrict (mem_funsM.mp hf₁) (fun z hz => mem_succOrdM.mpr (Or.inr hz)) him,
              ← appM_restrict (mem_funsM.mp hf₂) (fun z hz => mem_succOrdM.mpr (Or.inr hz)) him, hres]
      exact cardLeM_trans ⟨Φ, hΦ_inj⟩ (cardLeM_prod hω₁_inf ih hX)
  -- Definability of `tagCompTriple (p, (k, fs)) = opairM k (tagCompFn κ (fstM p) (sndM p) k fs)`!
  let tagCompTriple : M → M := fun tr =>
    opairM (fstM (sndM tr))
      (tagCompFn κ (fstM (fstM tr)) (sndM (fstM tr)) (fstM (sndM tr)) (sndM (sndM tr)))
  have htagComp_def : DefFn1 M tagCompTriple := by
    -- Express `y = opairM k h` where `k = fstM (sndM tr)` and `h = tagCompFn ...` via 6-ary definable predicate!
    have hmem_h : Definable M (fun xs : Fin 6 → M =>
        -- 0=m, 1=g, 2=k, 3=fs, 4=h, 5=q
        xs 5 ∈ₘ xs 4 ↔
          xs 5 ∈ₘ prodM (funsM (xs 2) κ) κ ∧
          ∃ u : M, u ∈ₘ funsM (xs 0) κ ∧
            (∀ i : M, i ∈ₘ xs 0 → opairM (fstM (xs 5)) (u ⬝ₘ i) ∈ₘ sndM (xs 3 ⬝ₘ i)) ∧
            opairM u (sndM (xs 5)) ∈ₘ xs 1) := by
      have hl : Definable M (fun xs : Fin 6 → M => xs 5 ∈ₘ xs 4) := Definable.mem 5 4
      have hr1 : Definable M (fun xs : Fin 6 → M => xs 5 ∈ₘ prodM (funsM (xs 2) κ) κ) := by
        have h8 : Definable M (fun ys : Fin 8 → M =>
            funsM (ys 2) κ = ys 6 ∧ prodM (ys 6) κ = ys 7 ∧ ys 5 ∈ₘ ys 7) :=
          ((DefFn2.fix_right defFn2_funsM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6)).and
            (((DefFn2.fix_right defFn2_prodM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
              (Definable.mem 5 7))
        exact (Definable.ex (Definable.ex h8)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by
             have h1' : funsM (xs 2) κ = a := h1
             have h2' : prodM a κ = b := h2
             have h3' : xs 5 ∈ₘ b := h3
             rw [← h2', ← h1'] at h3'; exact h3',
           fun h => ⟨funsM (xs 2) κ, prodM (funsM (xs 2) κ) κ, rfl, rfl, h⟩⟩
      have hr2 : Definable M (fun xs : Fin 6 → M =>
          ∃ u : M, u ∈ₘ funsM (xs 0) κ ∧
            (∀ i : M, i ∈ₘ xs 0 → opairM (fstM (xs 5)) (u ⬝ₘ i) ∈ₘ sndM (xs 3 ⬝ₘ i)) ∧
            opairM u (sndM (xs 5)) ∈ₘ xs 1) := by
        -- xs : Fin 6 → M, bind u at 6 (Fin 7 → M)!
        have hu1 : Definable M (fun ys : Fin 7 → M => ys 6 ∈ₘ funsM (ys 0) κ) := by
          have h8 : Definable M (fun zs : Fin 8 → M => funsM (zs 0) κ = zs 7 ∧ zs 6 ∈ₘ zs 7) :=
            ((DefFn2.fix_right defFn2_funsM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 7)).and
              (Definable.mem 6 7)
          exact (Definable.ex h8).iff_of_equiv fun ys =>
            ⟨fun ⟨_a, h1, h2⟩ => h1 ▸ h2, fun h => ⟨funsM (ys 0) κ, rfl, h⟩⟩
        have hu2 : Definable M (fun ys : Fin 7 → M =>
            ∀ i : M, i ∈ₘ ys 0 → opairM (fstM (ys 5)) (ys 6 ⬝ₘ i) ∈ₘ sndM (ys 3 ⬝ₘ i)) := by
          -- bind i at 7 (Fin 8 → M)!
          have h8a : Definable M (fun zs : Fin 8 → M => zs 7 ∈ₘ zs 0) := Definable.mem 7 0
          have h8b : Definable M (fun zs : Fin 8 → M =>
              opairM (fstM (zs 5)) (zs 6 ⬝ₘ zs 7) ∈ₘ sndM (zs 3 ⬝ₘ zs 7)) := by
            have h13 : Definable M (fun ws : Fin 13 → M =>
                -- 8=fstM(ws 5), 9=ws 6 ⬝ ws 7, 10=opair 8 9, 11=ws 3 ⬝ ws 7, 12=sndM 11
                fstM (ws 5) = ws 8 ∧ (ws 6 ⬝ₘ ws 7) = ws 9 ∧ opairM (ws 8) (ws 9) = ws 10 ∧
                (ws 3 ⬝ₘ ws 7) = ws 11 ∧ sndM (ws 11) = ws 12 ∧ ws 10 ∈ₘ ws 12) :=
              (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 8)).and
                ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 9)).and
                  ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 10)).and
                    ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 11)).and
                      ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 12)).and
                        (Definable.mem 10 12)))))
            exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h13))))).iff_of_equiv fun zs =>
              ⟨fun ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6⟩ => by
                 have h1' : fstM (zs 5) = a := h1
                 have h2' : (zs 6 ⬝ₘ zs 7) = b := h2
                 have h3' : opairM a b = c := h3
                 have h4' : (zs 3 ⬝ₘ zs 7) = d := h4
                 have h5' : sndM d = e := h5
                 have h6' : c ∈ₘ e := h6
                 rw [← h5', ← h4', ← h3', ← h2', ← h1'] at h6'; exact h6',
               fun h => ⟨fstM (zs 5), zs 6 ⬝ₘ zs 7, opairM (fstM (zs 5)) (zs 6 ⬝ₘ zs 7),
                 zs 3 ⬝ₘ zs 7, sndM (zs 3 ⬝ₘ zs 7), rfl, rfl, rfl, rfl, rfl, h⟩⟩
          exact Definable.all (h8a.imp h8b)
        have hu3 : Definable M (fun ys : Fin 7 → M => opairM (ys 6) (sndM (ys 5)) ∈ₘ ys 1) := by
          have h9 : Definable M (fun zs : Fin 9 → M =>
              sndM (zs 5) = zs 7 ∧ opairM (zs 6) (zs 7) = zs 8 ∧ zs 8 ∈ₘ zs 1) :=
            (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7)).and
              ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8)).and
                (Definable.mem 8 1))
          exact (Definable.ex (Definable.ex h9)).iff_of_equiv fun ys =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by
               have h1' : sndM (ys 5) = a := h1
               have h2' : opairM (ys 6) a = b := h2
               have h3' : b ∈ₘ ys 1 := h3
               rw [← h2', ← h1'] at h3'; exact h3',
             fun h => ⟨sndM (ys 5), opairM (ys 6) (sndM (ys 5)), rfl, rfl, h⟩⟩
        exact Definable.ex (hu1.and (hu2.and hu3))
      exact hl.iff (hr1.and hr2)
    have htc5 : Definable M (fun xs : Fin 5 → M => tagCompFn κ (xs 0) (xs 1) (xs 2) (xs 3) = xs 4) :=
      (Definable.all hmem_h).iff_of_equiv fun xs =>
        ⟨fun h => extM fun q => (mem_sepM (def1_tagComp κ (xs 0) (xs 1) (xs 3))).trans (h q).symm,
         fun h q => by
           change q ∈ₘ xs 4 ↔ _
           rw [← h, tagCompFn, mem_sepM (def1_tagComp κ (xs 0) (xs 1) (xs 3))]
           exact Iff.rfl⟩
    -- Now compose with `fstM/sndM` on `tr`!
    have h9 : Definable M (fun xs : Fin 9 → M =>
        -- 0=tr, 1=y, 2=fst tr, 3=snd tr, 4=fst 2, 5=snd 2, 6=fst 3, 7=snd 3, 8=tagCompFn 4 5 6 7
        fstM (xs 0) = xs 2 ∧ sndM (xs 0) = xs 3 ∧ fstM (xs 2) = xs 4 ∧ sndM (xs 2) = xs 5 ∧
        fstM (xs 3) = xs 6 ∧ sndM (xs 3) = xs 7 ∧
        tagCompFn κ (xs 4) (xs 5) (xs 6) (xs 7) = xs 8 ∧ opairM (xs 6) (xs 8) = xs 1) :=
      (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
            ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)).and
              ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 6)).and
                ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7)).and
                  ((htc5.reindex (fun i : Fin 5 => match i with
                      | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 8)).and
                    (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 1))))))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9))))))).iff_of_equiv
      fun xs =>
        ⟨fun ⟨a, b, c, d, e, f, h, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
           have h1' : fstM (xs 0) = a := h1
           have h2' : sndM (xs 0) = b := h2
           have h3' : fstM a = c := h3
           have h4' : sndM a = d := h4
           have h5' : fstM b = e := h5
           have h6' : sndM b = f := h6
           have h7' : tagCompFn κ c d e f = h := h7
           have h8' : opairM e h = xs 1 := h8
           dsimp only [tagCompTriple]
           rw [h1', h2', h3', h4', h5', h6', h7', h8'],
         fun hy => ⟨fstM (xs 0), sndM (xs 0), fstM (fstM (xs 0)), sndM (fstM (xs 0)),
           fstM (sndM (xs 0)), sndM (sndM (xs 0)),
           tagCompFn κ (fstM (fstM (xs 0))) (sndM (fstM (xs 0))) (fstM (sndM (xs 0))) (sndM (sndM (xs 0))),
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, hy⟩⟩
  -- Define `clStep X := X ∪ imageM (Dom X) tagCompTriple` where `Dom X = { (p, (k, fs)) ∈ X × (ω × ⋃_{m ∈ ω} funsM m X) : fs ∈ funsM (fstM p) X ∧ ∀ i ∈ fstM p, fstM (fs i) = k }`!
  let allFuns : M → M := fun X => sUnionM (imageM ω (DefFn2.fix_right defFn2_funsM X))
  have hallFuns_def : DefFn1 M allFuns := by
    have h2 : Def2 M (fun X y => ∀ f : M, f ∈ₘ y ↔ ∃ m : M, m ∈ₘ ω ∧ f ∈ₘ funsM m X) := by
      have h3 : Def3 M (fun X y f => f ∈ₘ y ↔ ∃ m : M, m ∈ₘ ω ∧ f ∈ₘ funsM m X) := by
        have hl : Def3 M (fun _ y f => f ∈ₘ y) := Def3.of_def2_12 Def2.mem.swap
        have hr : Def3 M (fun X _ f => ∃ m : M, m ∈ₘ ω ∧ f ∈ₘ funsM m X) := by
          have h5 : Definable M (fun xs : Fin 5 → M =>
              xs 3 ∈ₘ ω ∧ funsM (xs 3) (xs 0) = xs 4 ∧ xs 2 ∈ₘ xs 4) :=
            ((Def1.mem_const ω).reindex (fun _ : Fin 1 => 3)).and
              ((defFn2_funsM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 4)).and
                (Definable.mem 2 4))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
            ⟨fun ⟨m, _F, hm, hF, hf⟩ => ⟨m, hm, hF ▸ hf⟩,
             fun ⟨m, hm, hf⟩ => ⟨m, funsM m (xs 0), hm, rfl, hf⟩⟩
        exact hl.iff hr
      exact Def2.all_of_def3 h3
    exact h2.iff_of_equiv fun X y =>
      ⟨fun h => extM fun f => by
         dsimp only [allFuns]
         rw [mem_sUnionM, h f]
         constructor
         · rintro ⟨A, hA, hf⟩; rcases (mem_imageM _).mp hA with ⟨m, hm, rfl⟩; exact ⟨m, hm, hf⟩
         · rintro ⟨m, hm, hf⟩; exact ⟨funsM m X, (mem_imageM _).mpr ⟨m, hm, rfl⟩, hf⟩,
       fun hy f => by
         rw [← hy]
         dsimp only [allFuns]
         rw [mem_sUnionM]
         constructor
         · rintro ⟨A, hA, hf⟩; rcases (mem_imageM _).mp hA with ⟨m, hm, rfl⟩; exact ⟨m, hm, hf⟩
         · rintro ⟨m, hm, hf⟩; exact ⟨funsM m X, (mem_imageM _).mpr ⟨m, hm, rfl⟩, hf⟩⟩
  have hcompDom_rel : Def2 M (fun X tr =>
      tr ∈ₘ prodM X (prodM ω (allFuns X)) ∧
      sndM (sndM tr) ∈ₘ funsM (fstM (fstM tr)) X ∧
      ∀ i : M, i ∈ₘ fstM (fstM tr) → fstM (sndM (sndM tr) ⬝ₘ i) = fstM (sndM tr)) := by
    have h1 : Def2 M (fun X tr => tr ∈ₘ prodM X (prodM ω (allFuns X))) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          allFuns (xs 0) = xs 2 ∧ prodM ω (xs 2) = xs 3 ∧ prodM (xs 0) (xs 3) = xs 4 ∧ xs 1 ∈ₘ xs 4) :=
        (hallFuns_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (((DefFn2.fix_left defFn2_prodM ω).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            ((defFn2_prodM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
              (Definable.mem 1 4)))
      exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
           have h1' : allFuns (xs 0) = a := h1
           have h2' : prodM ω a = b := h2
           have h3' : prodM (xs 0) b = c := h3
           have h4' : xs 1 ∈ₘ c := h4
           rw [← h3', ← h2', ← h1'] at h4'; exact h4',
         fun h => ⟨allFuns (xs 0), prodM ω (allFuns (xs 0)), prodM (xs 0) (prodM ω (allFuns (xs 0))), rfl, rfl, rfl, h⟩⟩
    have h2 : Def2 M (fun X tr => sndM (sndM tr) ∈ₘ funsM (fstM (fstM tr)) X) := by
      have h7 : Definable M (fun xs : Fin 7 → M =>
          fstM (xs 1) = xs 2 ∧ fstM (xs 2) = xs 3 ∧ sndM (xs 1) = xs 4 ∧ sndM (xs 4) = xs 5 ∧
          funsM (xs 3) (xs 0) = xs 6 ∧ xs 5 ∈ₘ xs 6) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
          ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
              ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
                ((defFn2_funsM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 6)).and
                  (Definable.mem 5 6)))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7))))).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6⟩ => by
           have h1' : fstM (xs 1) = a := h1
           have h2' : fstM a = b := h2
           have h3' : sndM (xs 1) = c := h3
           have h4' : sndM c = d := h4
           have h5' : funsM b (xs 0) = e := h5
           have h6' : d ∈ₘ e := h6
           rw [← h5', ← h4', ← h3', ← h2', ← h1'] at h6'; exact h6',
         fun h => ⟨fstM (xs 1), fstM (fstM (xs 1)), sndM (xs 1), sndM (sndM (xs 1)),
           funsM (fstM (fstM (xs 1))) (xs 0), rfl, rfl, rfl, rfl, rfl, h⟩⟩
    have h3 : Def2 M (fun _ tr => ∀ i : M, i ∈ₘ fstM (fstM tr) → fstM (sndM (sndM tr) ⬝ₘ i) = fstM (sndM tr)) := by
      have hbody : Definable M (fun xs : Fin 3 → M =>
          -- 0=_, 1=tr, 2=i
          xs 2 ∈ₘ fstM (fstM (xs 1)) → fstM (sndM (sndM (xs 1)) ⬝ₘ xs 2) = fstM (sndM (xs 1))) := by
        have ha : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ fstM (fstM (xs 1))) := by
          have h5 : Definable M (fun ys : Fin 5 → M => fstM (ys 1) = ys 3 ∧ fstM (ys 3) = ys 4 ∧ ys 2 ∈ₘ ys 4) :=
            (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
              ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
                (Definable.mem 2 4))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by
               have h1' : fstM (xs 1) = a := h1
               have h2' : fstM a = b := h2
               have h3' : xs 2 ∈ₘ b := h3
               rw [← h2', ← h1'] at h3'; exact h3',
             fun h => ⟨fstM (xs 1), fstM (fstM (xs 1)), rfl, rfl, h⟩⟩
        have hb : Definable M (fun xs : Fin 3 → M => fstM (sndM (sndM (xs 1)) ⬝ₘ xs 2) = fstM (sndM (xs 1))) := by
          have h7 : Definable M (fun ys : Fin 7 → M =>
              sndM (ys 1) = ys 3 ∧ fstM (ys 3) = ys 4 ∧ sndM (ys 3) = ys 5 ∧
              (ys 5 ⬝ₘ ys 2) = ys 6 ∧ fstM (ys 6) = ys 4) :=
            (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
              ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
                ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).and
                  ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 6)).and
                    (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 4)))))
          exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7)))).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ => by
               have h1' : sndM (xs 1) = a := h1
               have h2' : fstM a = b := h2
               have h3' : sndM a = c := h3
               have h4' : (c ⬝ₘ xs 2) = d := h4
               have h5' : fstM d = b := h5
               rw [h1', h2', ← h5', ← h4', ← h3'],
             fun h => ⟨sndM (xs 1), fstM (sndM (xs 1)), sndM (sndM (xs 1)),
               sndM (sndM (xs 1)) ⬝ₘ xs 2, rfl, rfl, rfl, rfl, h⟩⟩
        exact ha.imp hb
      exact Definable.all hbody
    exact h1.and (h2.and h3)
  let compDom : M → M := fun X => sepM (prodM X (prodM ω (allFuns X))) (Def1.of_def2_left X hcompDom_rel)
  have hcompDom_def : DefFn1 M compDom := by
    have hB : DefFn1 M (fun X => prodM X (prodM ω (allFuns X))) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          allFuns (xs 0) = xs 2 ∧ prodM ω (xs 2) = xs 3 ∧ prodM (xs 0) (xs 3) = xs 1) :=
        (hallFuns_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (((DefFn2.fix_left defFn2_prodM ω).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            (defFn2_prodM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by
           have h1' : allFuns (xs 0) = a := h1
           have h2' : prodM ω a = b := h2
           have h3' : prodM (xs 0) b = xs 1 := h3
           rw [← h3', ← h2', ← h1'],
         fun h => ⟨allFuns (xs 0), prodM ω (allFuns (xs 0)), rfl, rfl, h⟩⟩
    have h3 : Def3 M (fun X y z => z ∈ₘ y ↔
        z ∈ₘ prodM X (prodM ω (allFuns X)) ∧
        (z ∈ₘ prodM X (prodM ω (allFuns X)) ∧
          sndM (sndM z) ∈ₘ funsM (fstM (fstM z)) X ∧
          ∀ i : M, i ∈ₘ fstM (fstM z) → fstM (sndM (sndM z) ⬝ₘ i) = fstM (sndM z))) := by
      have hzB : Def3 M (fun X _ z => z ∈ₘ prodM X (prodM ω (allFuns X))) := by
        have hd2 : Def2 M (fun X z => z ∈ₘ prodM X (prodM ω (allFuns X))) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 hB).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun X z =>
            ⟨fun ⟨_b, hb, hz⟩ => by dsimp only at hb; rwa [hb], fun hz => ⟨_, rfl, hz⟩⟩
        exact Def3.of_def2_02 hd2
      exact (Def3.of_def2_12 Def2.mem.swap).iff (hzB.and (Def3.of_def2_02 hcompDom_rel))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun X y =>
      ⟨fun h => extM fun z => (mem_sepM (Def1.of_def2_left X hcompDom_rel)).trans (h z).symm,
       fun h z => by rw [← h]; exact mem_sepM (Def1.of_def2_left X hcompDom_rel)⟩
  let clStep : M → M := fun X => X ∪ₘ imageM (compDom X) htagComp_def
  have hclStep_def : DefFn1 M clStep := by
    have himg : DefFn1 M (fun X => imageM (compDom X) htagComp_def) := by
      have h3 : Def3 M (fun X y z => z ∈ₘ y ↔ ∃ tr : M, tr ∈ₘ compDom X ∧ tagCompTriple tr = z) := by
        have hr : Def3 M (fun X _ z => ∃ tr : M, tr ∈ₘ compDom X ∧ tagCompTriple tr = z) := by
          have h5 : Definable M (fun xs : Fin 5 → M =>
              compDom (xs 0) = xs 4 ∧ xs 3 ∈ₘ xs 4 ∧ tagCompTriple (xs 3) = xs 2) :=
            (hcompDom_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
              ((Definable.mem 3 4).and
                (htagComp_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
            ⟨fun ⟨tr, _D, hD, htr, htc⟩ => ⟨tr, hD ▸ htr, htc⟩,
             fun ⟨tr, htr, htc⟩ => ⟨tr, compDom (xs 0), rfl, htr, htc⟩⟩
        exact (Def3.of_def2_12 Def2.mem.swap).iff hr
      exact (Def2.all_of_def3 h3).iff_of_equiv fun X y =>
        ⟨fun h => extM fun z => (mem_imageM htagComp_def).trans (h z).symm,
         fun h z => by rw [← h, mem_imageM htagComp_def]⟩
    exact DefFn1.comp2 (Def2.eq) himg defFn2_unionM
  obtain ⟨seq, hseq_fn, hseq_zero, hseq_succ⟩ := omega_rec S₀ hclStep_def
  let T := sUnionM (ranM seq)
  have hseq_props : ∀ n : M, n ∈ₘ ω → IsTaggedOpsM κ (seq ⬝ₘ n) ∧ CardLeM (seq ⬝ₘ n) ω₁ := by
    have hQ : Def1 M (fun n => IsTaggedOpsM κ (seq ⬝ₘ n) ∧ CardLeM (seq ⬝ₘ n) ω₁) := by
      -- Prove via direct `omegaM_ind` using definable `IsTaggedOpsM` + `CardLeM`!
      have h1 : Def1 M (fun n => IsTaggedOpsM κ (seq ⬝ₘ n)) := by
        have h2 : Def2 M (fun n p => p ∈ₘ (seq ⬝ₘ n) → fstM p ∈ₘ ω ∧ IsFuncM (sndM p) (funsM (fstM p) κ) κ) := by
          have ha : Def2 M (fun n p => p ∈ₘ (seq ⬝ₘ n)) :=
            (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM seq)).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
              fun n p => ⟨fun ⟨_s, hs, hp⟩ => by dsimp only at hs; rwa [hs], fun hp => ⟨_, rfl, hp⟩⟩
          have hb : Def1 M (fun p => fstM p ∈ₘ ω ∧ IsFuncM (sndM p) (funsM (fstM p) κ) κ) := by
            have hb1 : Def1 M (fun p => fstM p ∈ₘ ω) := Def1.comp_fn defFn1_fstM (Def1.mem_const ω)
            have hb2 : Def1 M (fun p => IsFuncM (sndM p) (funsM (fstM p) κ) κ) := by
              have h4 : Definable M (fun xs : Fin 4 → M =>
                  fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2 ∧ funsM (xs 1) κ = xs 3 ∧ IsFuncM (xs 2) (xs 3) κ) :=
                (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
                  ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
                    (((DefFn2.fix_right defFn2_funsM κ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
                      ((Def2.of_def3_third κ def3_isFuncM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3))))
              exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs =>
                ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
                   have h1' : fstM (xs 0) = a := h1
                   have h2' : sndM (xs 0) = b := h2
                   have h3' : funsM a κ = c := h3
                   have h4' : IsFuncM b c κ := h4
                   rw [← h3', ← h2', ← h1'] at h4'; exact h4',
                 fun h => ⟨fstM (xs 0), sndM (xs 0), funsM (fstM (xs 0)) κ, rfl, rfl, rfl, h⟩⟩
            exact hb1.and hb2
          exact ha.imp (Def2.of_def1_right hb)
        exact Def1.all_of_def2 h2
      have h2 : Def1 M (fun n => CardLeM (seq ⬝ₘ n) ω₁) :=
        Def1.comp_fn (DefFn2.fix_left defFn2_appM seq) (Def1.of_def2_right ω₁ def2_cardLeM)
      exact h1.and h2
    refine omegaM_ind hQ ⟨hseq_zero.symm ▸ hS₀_ops, hseq_zero.symm ▸ hS₀_card⟩ fun n hn ih => ?_
    rw [hseq_succ n hn]
    set X := seq ⬝ₘ n
    obtain ⟨hX_ops, hX_card⟩ := ih
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases mem_unionM.mp hq with hqX | hqI
      · exact hX_ops q hqX
      · rcases (mem_imageM htagComp_def).mp hqI with ⟨tr, htr, rfl⟩
        rcases (mem_sepM _).mp htr with ⟨hprod, _, hfs_mem, hfs_arity⟩
        rcases mem_prodM.mp hprod with ⟨p, hpX, kf, hkf, rfl⟩
        rcases mem_prodM.mp hkf with ⟨k, hkω, fs, _, rfl⟩
        simp only [tagCompTriple, fstM_opairM, sndM_opairM] at hfs_mem hfs_arity ⊢
        refine ⟨hkω, (tagCompFn_spec (hX_ops p hpX).2 fun i hi => ?_).1⟩
        have hfsi_X : (fs ⬝ₘ i) ∈ₘ X := appM_mem (mem_funsM.mp hfs_mem) hi
        have hfsi_op := (hX_ops _ hfsi_X).2
        rwa [hfs_arity i hi] at hfsi_op
    · -- `CardLeM (clStep X) ω₁`!
      have hallF_le : CardLeM (allFuns X) ω₁ :=
        cardLeM_sUnion hω₁_inf
          (cardLeM_trans (cardLeM_imageM (DefFn2.fix_right defFn2_funsM X) (fun _ => mem_imageM _))
            (cardLeM_of_subM hω₁_inf.2))
          fun A hA => by
            rcases (mem_imageM _).mp hA with ⟨m, hm, rfl⟩
            exact hfuns_le_ω₁ X hX_card m hm
      have hdom_le : CardLeM (compDom X) ω₁ :=
        cardLeM_trans (cardLeM_of_subM (sepM_sub _))
          (cardLeM_prod hω₁_inf hX_card (cardLeM_prod hω₁_inf (cardLeM_of_subM hω₁_inf.2) hallF_le))
      exact cardLeM_union hω₁_inf hX_card
        (cardLeM_trans (cardLeM_imageM htagComp_def (fun _ => mem_imageM _)) hdom_le)
  have hseq_mono : ∀ m n : M, m ∈ₘ ω → n ∈ₘ ω → m ⊆ₘ n → (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n) := by
    have hQ : Def1 M (fun n => ∀ m : M, m ∈ₘ ω → m ⊆ₘ n → (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n)) := by
      have h2 : Def2 M (fun n m => m ∈ₘ ω → m ⊆ₘ n → (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n)) := by
        have hc : Def2 M (fun n m => (seq ⬝ₘ m) ⊆ₘ (seq ⬝ₘ n)) := by
          have h4 : Definable M (fun xs : Fin 4 → M => (seq ⬝ₘ xs 1) = xs 2 ∧ (seq ⬝ₘ xs 0) = xs 3 ∧ xs 2 ⊆ₘ xs 3) :=
            ((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
              (((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
                (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))
          exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, h1, h2, h3⟩ => by
               have h1' : (seq ⬝ₘ xs 1) = a := h1
               have h2' : (seq ⬝ₘ xs 0) = b := h2
               have h3' : a ⊆ₘ b := h3
               rw [← h1', ← h2'] at h3'; exact h3',
             fun h => ⟨seq ⬝ₘ xs 1, seq ⬝ₘ xs 0, rfl, rfl, h⟩⟩
        exact (Def2.of_def1_right (Def1.mem_const ω)).imp (def2_subM.swap.imp hc)
      exact Def1.all_of_def2 h2
    intro m n hm hn hmn
    refine omegaM_ind hQ ?_ ?_ n hn m hm hmn
    · intro m' _ hm'0
      have : m' = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (hm'0 z hz)
      rw [this]; exact subM_refl _
    · intro k hk ih m' hm' hm'sk
      rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm') (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hm'sk with hlt | heq
      · have hle : m' ⊆ₘ k := by
          rcases mem_succOrdM.mp hlt with heq' | hmk
          · rw [heq']; exact subM_refl k
          · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 m' hmk
        have hstep : (seq ⬝ₘ k) ⊆ₘ (seq ⬝ₘ succOrdM k) := by
          rw [hseq_succ k hk]; exact fun z hz => mem_unionM.mpr (Or.inl hz)
        exact subM_trans (ih m' hm' hle) hstep
      · rw [heq]; exact subM_refl _
  have hS₀_sub_T : S₀ ⊆ₘ T := fun p hp =>
    mem_sUnionM.mpr ⟨seq ⬝ₘ emptyM M, mem_ranM.mpr ⟨emptyM M, opairM_appM_mem hseq_fn (natToM_mem_omegaM 0)⟩, hseq_zero.symm ▸ hp⟩
  refine ⟨T, fun p hp => hS₀_sub_T p (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hp)))), ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsTaggedOpsM κ T`
    intro p hp
    rcases mem_sUnionM.mp hp with ⟨X, hX, hpX⟩
    rcases mem_ranM.mp hX with ⟨n, hnX⟩
    have hn : n ∈ₘ ω := (opairM_mem_prodM.mp (hseq_fn.1 _ hnX)).1
    exact (hseq_props n hn).1 p ((appM_eq_of_mem hseq_fn hnX).symm ▸ hpX)
  · -- `CardLeM T ω₁`
    have hran_le : CardLeM (ranM seq) ω₁ :=
      cardLeM_trans (cardLeM_of_surj hseq_fn fun X hX => by
        rcases mem_ranM.mp hX with ⟨n, hnX⟩
        exact ⟨n, (opairM_mem_prodM.mp (hseq_fn.1 _ hnX)).1, appM_eq_of_mem hseq_fn hnX⟩)
        (cardLeM_of_subM hω₁_inf.2)
    exact cardLeM_sUnion hω₁_inf hran_le fun X hX => by
      rcases mem_ranM.mp hX with ⟨n, hnX⟩
      have hn : n ∈ₘ ω := (opairM_mem_prodM.mp (hseq_fn.1 _ hnX)).1
      exact (appM_eq_of_mem hseq_fn hnX).symm ▸ (hseq_props n hn).2
  · -- Projections!
    intro k i hk hi
    have hq_dom : opairM k i ∈ₘ ProjDom :=
      (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hk, omegaM_isOrdinal.1 k hk i hi⟩,
        k, i, by simp [fstM_opairM], by simp [sndM_opairM], hi⟩
    let f := sepM (prodM (funsM (fstM (opairM k i)) κ) κ) (hproj_pred (opairM k i))
    have hmem : opairM k f ∈ₘ Projs' :=
      (mem_imageM hproj_def).mpr ⟨opairM k i, hq_dom, by simp [f, fstM_opairM]⟩
    have hmemT : opairM k f ∈ₘ T := hS₀_sub_T _ (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hmem))))
    refine ⟨f, hmemT, fun t ht => ?_⟩
    have hfn : IsFuncM f (funsM k κ) κ := by
      have h1 := (hS₀_ops _ (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hmem))))).2
      simpa [fstM_opairM, sndM_opairM] using h1
    apply appM_eq_of_mem hfn
    exact (mem_sepM (hproj_pred (opairM k i))).mpr
      ⟨by rw [fstM_opairM]; exact opairM_mem_prodM.mpr ⟨ht, appM_mem (mem_funsM.mp ht) hi⟩,
       by simp [fstM_opairM, sndM_opairM]⟩
  · -- Constants `< ω₁`!
    intro k γ hk hγ
    have hmem : opairM k (prodM (funsM k κ) (singM γ)) ∈ₘ Consts :=
      (mem_imageM hconst_def).mpr ⟨opairM k γ, opairM_mem_prodM.mpr ⟨hk, hγ⟩, by simp [fstM_opairM, sndM_opairM]⟩
    have hmemT : opairM k (prodM (funsM k κ) (singM γ)) ∈ₘ T := hS₀_sub_T _ (mem_unionM.mpr (Or.inr hmem))
    refine ⟨prodM (funsM k κ) (singM γ), hmemT, fun t ht => ?_⟩
    have hfn : IsFuncM (prodM (funsM k κ) (singM γ)) (funsM k κ) κ := by
      have h1 := (hS₀_ops _ (mem_unionM.mpr (Or.inr hmem))).2
      simpa [fstM_opairM, sndM_opairM] using h1
    exact appM_eq_of_mem hfn (opairM_mem_prodM.mpr ⟨ht, mem_singM.mpr rfl⟩)
  · -- Closed under `tagCompFn`!
    intro p k fs hpT hkω hfs hfs_ar
    rcases mem_sUnionM.mp hpT with ⟨Xp, hXp, hpXp⟩
    rcases mem_ranM.mp hXp with ⟨np, hnp⟩
    have hnp_ω : np ∈ₘ ω := (opairM_mem_prodM.mp (hseq_fn.1 _ hnp)).1
    have hp_np : p ∈ₘ (seq ⬝ₘ np) := (appM_eq_of_mem hseq_fn hnp).symm ▸ hpXp
    have hmω : fstM p ∈ₘ ω := (hseq_props np hnp_ω).1 p hp_np |>.1
    -- All `fs ⬝ₘ i` (`i ∈ fstM p`) lie in `seq ⬝ₘ N` for a single `N ∈ ω`!
    have hex_N : ∃ N : M, N ∈ₘ ω ∧ np ⊆ₘ N ∧ ∀ i : M, i ∈ₘ fstM p → (fs ⬝ₘ i) ∈ₘ (seq ⬝ₘ N) := by
      have hQ : Def1 M (fun m => ∀ g : M, IsFuncM g m T →
          ∃ N : M, N ∈ₘ ω ∧ np ⊆ₘ N ∧ ∀ i : M, i ∈ₘ m → (g ⬝ₘ i) ∈ₘ (seq ⬝ₘ N)) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            xs 3 ∈ₘ xs 0 → (xs 1 ⬝ₘ xs 3) ∈ₘ (seq ⬝ₘ xs 2)) := by
          have hb : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 3) ∈ₘ (seq ⬝ₘ xs 2)) := by
            have h6 : Definable M (fun zs : Fin 6 → M => (zs 1 ⬝ₘ zs 3) = zs 4 ∧ (seq ⬝ₘ zs 2) = zs 5 ∧ zs 4 ∈ₘ zs 5) :=
              (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
                (((DefFn2.fix_left defFn2_appM seq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)).and
                  (Definable.mem 4 5))
            exact (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs =>
              ⟨fun ⟨a, b, h1, h2, h3⟩ => by
                 have h1' : (xs 1 ⬝ₘ xs 3) = a := h1
                 have h2' : (seq ⬝ₘ xs 2) = b := h2
                 have h3' : a ∈ₘ b := h3
                 rw [← h1', ← h2'] at h3'; exact h3',
               fun h => ⟨xs 1 ⬝ₘ xs 3, seq ⬝ₘ xs 2, rfl, rfl, h⟩⟩
          exact (Definable.mem 3 0).imp hb
        have h3 : Def3 M (fun m g N => N ∈ₘ ω ∧ np ⊆ₘ N ∧ ∀ i : M, i ∈ₘ m → (g ⬝ₘ i) ∈ₘ (seq ⬝ₘ N)) :=
          (Def3.of_def1_2 (Def1.mem_const ω)).and
            ((Def3.of_def1_2 (Def1.of_def2_left np def2_subM)).and (Definable.all h4))
        exact Def1.all_of_def2 (((Def2.of_def3_third T def3_isFuncM).swap).imp (Def2.ex_of_def3 h3))
      exact omegaM_ind hQ
        (fun _ _ => ⟨np, hnp_ω, subM_refl np, fun i hi => (notMem_emptyM i hi).elim⟩)
        (fun m hm ih g hg => by
          obtain ⟨N₁, hN₁ω, hnpN₁, hbd1⟩ := ih (restrictM g m) (isFuncM_restrict hg fun z hz => mem_succOrdM.mpr (Or.inr hz))
          have hgmT : (g ⬝ₘ m) ∈ₘ T := appM_mem hg (mem_succOrdM.mpr (Or.inl rfl))
          rcases mem_sUnionM.mp hgmT with ⟨Y, hY, hgmY⟩
          rcases mem_ranM.mp hY with ⟨N₂, hN₂Y⟩
          have hN₂ω : N₂ ∈ₘ ω := (opairM_mem_prodM.mp (hseq_fn.1 _ hN₂Y)).1
          have hgmN₂ : (g ⬝ₘ m) ∈ₘ (seq ⬝ₘ N₂) := (appM_eq_of_mem hseq_fn hN₂Y).symm ▸ hgmY
          let N := N₁ ∪ₘ N₂
          have hNω : N ∈ₘ ω := by
            change (N₁ ∪ₘ N₂) ∈ₘ ω
            rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hN₁ω) (isOrdinalM_mem omegaM_isOrdinal hN₂ω) with h | h
            · rw [h]; exact hN₁ω
            · rw [h]; exact hN₂ω
          refine ⟨N, hNω, subM_trans hnpN₁ (fun z hz => mem_unionM.mpr (Or.inl hz)), fun i hi => ?_⟩
          rcases mem_succOrdM.mp hi with rfl | him
          · exact hseq_mono N₂ N hN₂ω hNω (fun z hz => mem_unionM.mpr (Or.inr hz)) _ hgmN₂
          · have h1 : (g ⬝ₘ i) ∈ₘ (seq ⬝ₘ N₁) := by
              rw [← appM_restrict hg (fun z hz => mem_succOrdM.mpr (Or.inr hz)) him]
              exact hbd1 i him
            exact hseq_mono N₁ N hN₁ω hNω (fun z hz => mem_unionM.mpr (Or.inl hz)) _ h1)
        (fstM p) hmω fs (mem_funsM.mp hfs)
    obtain ⟨N, hNω, hnpN, hfs_N⟩ := hex_N
    have hp_N : p ∈ₘ (seq ⬝ₘ N) := hseq_mono np N hnp_ω hNω hnpN p hp_np
    have hfs_funsN : fs ∈ₘ funsM (fstM p) (seq ⬝ₘ N) := mem_funsM.mpr
      ⟨fun r hr => by
        rcases mem_prodM.mp ((mem_funsM.mp hfs).1 r hr) with ⟨i, hi, y, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hi, (appM_eq_of_mem (mem_funsM.mp hfs) hr).symm ▸ hfs_N i hi⟩,
       fun i hi => by
        obtain ⟨y, _, hiy, huniq⟩ := (mem_funsM.mp hfs).2 i hi
        exact ⟨y, (appM_eq_of_mem (mem_funsM.mp hfs) hiy).symm ▸ hfs_N i hi, hiy, huniq⟩⟩
    have htr_dom : opairM p (opairM k fs) ∈ₘ compDom (seq ⬝ₘ N) := by
      have hfs_all : fs ∈ₘ allFuns (seq ⬝ₘ N) :=
        mem_sUnionM.mpr ⟨funsM (fstM p) (seq ⬝ₘ N), (mem_imageM _).mpr ⟨fstM p, hmω, rfl⟩, hfs_funsN⟩
      have hprod : opairM p (opairM k fs) ∈ₘ prodM (seq ⬝ₘ N) (prodM ω (allFuns (seq ⬝ₘ N))) :=
        opairM_mem_prodM.mpr ⟨hp_N, opairM_mem_prodM.mpr ⟨hkω, hfs_all⟩⟩
      exact (mem_sepM _).mpr ⟨hprod, hprod, by simpa [fstM_opairM, sndM_opairM] using hfs_funsN,
        by simpa [fstM_opairM, sndM_opairM] using hfs_ar⟩
    have hmem_sN : opairM k (tagCompFn κ (fstM p) (sndM p) k fs) ∈ₘ (seq ⬝ₘ succOrdM N) := by
      rw [hseq_succ N hNω]
      exact mem_unionM.mpr (Or.inr ((mem_imageM htagComp_def).mpr
        ⟨opairM p (opairM k fs), htr_dom, by simp [tagCompTriple, fstM_opairM, sndM_opairM]⟩))
    exact mem_sUnionM.mpr ⟨seq ⬝ₘ succOrdM N,
      mem_ranM.mpr ⟨succOrdM N, opairM_appM_mem hseq_fn (mem_omegaM_succ hNω)⟩, hmem_sN⟩

end Shelah88

end Erdos474

