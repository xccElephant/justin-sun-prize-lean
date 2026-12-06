/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Fact25

/-!
# `[Sh88]` Fact 2.5 Assembly (`ccc_step_sb`) and Master Theorem `shelahIter_ccc`

Assembles the double `Δ`-system + countable pigeonhole + `P_{β₁}`-ccc pullback + `sb_amalgamate_pair`
to prove `ccc_step_sb` (`[Sh88]` Fact 2.5), and completes the transfinite induction `shelahIter_ccc`
proving that every Shelah (1988) §2 iteration satisfies the `ω₁`-chain condition.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Helper: Finite Subset Bound in a Limit Ordinal -/

private lemma exists_bound_finSub_lim {β A : M} (hβ : IsLimitOrdM β)
    (hA : A ∈ₘ finSubM β) : ∃ γ : M, γ ∈ₘ β ∧ A ⊆ₘ γ := by
  by_cases h0 : A = emptyM M
  · obtain ⟨γ, hγ⟩ := hβ.2.1; exact ⟨γ, hγ, h0 ▸ emptyM_sub γ⟩
  · have hcω : cardM A ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hA).2
    have hspec := ordCollapseM_fin_dom hβ.1 (mem_finSubM.mp hA).1 (mem_finSubM.mp hA).2
    have hcne0 : cardM A ≠ emptyM M := fun he => by
      obtain ⟨a, ha⟩ : ∃ a : M, a ∈ₘ A := by
        by_contra hne; apply h0; exact extM fun z => ⟨fun hz => (hne ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩
      obtain ⟨i, hi, _⟩ := hspec.2.1.2 a ha
      exact notMem_emptyM i (he ▸ hi)
    have hpred : ∃ r : M, r ∈ₘ omegaM M ∧ cardM A = succOrdM r := by
      have hP : Def1 M (fun k => k ≠ emptyM M → ∃ r : M, r ∈ₘ omegaM M ∧ k = succOrdM r) :=
        (Def1.eq_const (emptyM M)).not.imp (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
          (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
      exact omegaM_ind hP (fun h => (h rfl).elim) (fun r hr _ _ => ⟨r, hr, rfl⟩) (cardM A) hcω hcne0
    obtain ⟨r, _, hceq⟩ := hpred
    have hrm : r ∈ₘ cardM A := hceq.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
    have hmax_β : (ordCollapseM A ⬝ₘ r) ∈ₘ β := (mem_finSubM.mp hA).1 _ (appM_mem hspec.2.1.1.1 hrm)
    obtain ⟨γ, hγβ, hlt⟩ := hβ.2.2 _ hmax_β
    refine ⟨γ, hγβ, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hspec.2.1.2 a ha
    rw [hceq] at hi
    rcases mem_succOrdM.mp hi with rfl | hir
    · exact hlt
    · exact (isOrdinalM_mem hβ.1 hγβ).1 _ hlt _ ((hspec.2.2 i r (hceq.symm ▸ mem_succOrdM.mpr (Or.inr hir)) hrm).mp hir)

/-! ### 2. `[Sh88]` Fact 2.5: Square-Bracket Successor Step (`ccc_step_sb`) -/

theorem ccc_step_sb {α Q β : M} (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α)
    (he1 : (iterEseq Q ⬝ₘ β) = natToM M 1)
    (hβ_s : β ∈ₘ succOrdM α) (hsβ : succOrdM β ∈ₘ succOrdM α)
    (ih : ∀ γ : M, γ ∈ₘ β → ∀ hγ_s : γ ∈ₘ succOrdM α,
      IsKappaCCM (mkIterPoset hQ hγ_s) (succCardM (omegaM M))) :
    IsKappaCCM (mkIterPoset hQ hsβ) (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  set data := iterDseq Q ⬝ₘ β
  set θ := sbTheta data
  set N := sbN data
  set h := sbH data
  have hSB : IsSBStageDataM (iterPseq Q ⬝ₘ β) β data := hQ.2.2.2.2.1 β hβ he1
  have hβ_lim := hSB.1
  have hθ_fn := hSB.2.2.2.2.1
  have hθ_inc := hSB.2.2.2.2.2.1
  have hθ_cof := hSB.2.2.2.2.2.2.1
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_ord : IsOrdinalM ω₁ := hω₁_spec.1.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_lim : IsLimitOrdM ω₁ :=
    ⟨hω₁_ord, ⟨emptyM M, hω₁_inf.2 _ (natToM_mem_omegaM 0)⟩,
      fun γ hγ => ⟨succOrdM γ, succOrdM_mem_of_infCardinal hω₁_inf hγ, mem_succOrdM.mpr (Or.inl rfl)⟩⟩
  apply ccc_of_unb_compat
  intro f hf
  -- Step 1: First `Δ`-system on `w_ξ := sbSupp N β (f ⬝ₘ ξ) ∈ finSubM ω₁`, thinned to strictly increasing non-root blocks!
  have hwFn_def : DefFn1 M (fun ξ => sbSupp N β (f ⬝ₘ ξ)) :=
    DefFn1.comp (DefFn2.fix_left defFn2_appM f) (defFn1_sbSupp N β)
  have hwFn_ran : ∀ ξ : M, ξ ∈ₘ ω₁ → sbSupp N β (f ⬝ₘ ξ) ∈ₘ finSubM ω₁ := fun ξ hξ =>
    (sbSupp_spec hQ hβ hsβ he1 (appM_mem hf hξ)).1
  let Wseq := mkFuncM ω₁ hwFn_def
  have hWseq_fn : IsFuncM Wseq ω₁ (finSubM ω₁) := isFuncM_mkFuncM hwFn_def hwFn_ran
  have hWseq_app : ∀ ξ : M, ξ ∈ₘ ω₁ → (Wseq ⬝ₘ ξ) = sbSupp N β (f ⬝ₘ ξ) := fun ξ hξ =>
    appM_mkFuncM hwFn_def hwFn_ran hξ
  obtain ⟨S₁, wstar, hS₁_unb, _, hwstar_fin, hds₁⟩ :=
    delta_system_fin_omega1 (isUnbM_self hω₁_lim) hWseq_fn
  obtain ⟨S₂, hS₂_unb, hS₂_sub₁, hinc₂⟩ :=
    thin_inc_finSub_omega1 hS₁_unb (isFuncM_restrict hWseq_fn hS₁_unb.1)
      (fun ξ₁ ξ₂ h1 h2 hne => by
        rw [appM_restrict hWseq_fn hS₁_unb.1 h1, appM_restrict hWseq_fn hS₁_unb.1 h2]
        exact hds₁ ξ₁ ξ₂ h1 h2 hne)
  -- Drop `min S₂` so EVERY `ξ ∈ S₂'` has a strictly smaller `ξ' ∈ S₂`, hence `wstar ⊆ Wseq ⬝ₘ ξ` AND `∀ a ∈ wstar, ∀ b ∈ (Wseq ⬝ₘ ξ) \ wstar, a ∈ b`!
  obtain ⟨ξ_init, hξ_init, _⟩ := hS₂_unb.2 (emptyM M) (hω₁_inf.2 _ (natToM_mem_omegaM 0))
  let S₂' := sepM S₂ (Def1.of_def2_left ξ_init Def2.mem)
  have hS₂'_unb : IsUnbM ω₁ S₂' := ⟨subM_trans (sepM_sub _) hS₂_unb.1, fun γ hγ => by
    let g := γ ∪ₘ ξ_init
    have hg : g ∈ₘ ω₁ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₂_unb.1 _ hξ_init)) with h' | h'
      · show γ ∪ₘ ξ_init ∈ₘ ω₁; rw [h']; exact hγ
      · show γ ∪ₘ ξ_init ∈ₘ ω₁; rw [h']; exact hS₂_unb.1 _ hξ_init
    obtain ⟨ξ, hξS₂, hgξ⟩ := hS₂_unb.2 g hg
    have hξ_ord := isOrdinalM_mem hω₁_ord (hS₂_unb.1 ξ hξS₂)
    have hγξ : γ ∈ₘ ξ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₂_unb.1 _ hξ_init)) with h' | h'
      · exact h' ▸ hgξ
      · have hsub : γ ⊆ₘ ξ_init := fun z hz => by have : z ∈ₘ g := mem_unionM.mpr (Or.inl hz); show z ∈ₘ ξ_init; rwa [← h']
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₂_unb.1 _ hξ_init))).mp hsub with hl | he
        · exact hξ_ord.1 _ (h' ▸ hgξ) γ hl
        · exact he.symm ▸ (h' ▸ hgξ)
    have hiξ : ξ_init ∈ₘ ξ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₂_unb.1 _ hξ_init)) with h' | h'
      · have hsub : ξ_init ⊆ₘ γ := fun z hz => by have : z ∈ₘ g := mem_unionM.mpr (Or.inr hz); show z ∈ₘ γ; rwa [← h']
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord (hS₂_unb.1 _ hξ_init)) (isOrdinalM_mem hω₁_ord hγ)).mp hsub with hl | he
        · exact hξ_ord.1 _ (h' ▸ hgξ) ξ_init hl
        · exact he.symm ▸ (h' ▸ hgξ)
      · exact h' ▸ hgξ
    exact ⟨ξ, (mem_sepM _).mpr ⟨hξS₂, hiξ⟩, hγξ⟩⟩
  have hS₂'_sub₂ : S₂' ⊆ₘ S₂ := sepM_sub _
  have hwstar_sub_all : ∀ ξ : M, ξ ∈ₘ S₂' → wstar ⊆ₘ (Wseq ⬝ₘ ξ) := fun ξ hξ => by
    have hξS₂ := hS₂'_sub₂ ξ hξ
    have hne : ξ_init ≠ ξ := fun he => mem_irreflM ξ_init (he ▸ ((mem_sepM _).mp hξ).2)
    have h1 := hds₁ ξ_init ξ (hS₂_sub₁ _ hξ_init) (hS₂_sub₁ ξ hξS₂) hne
    exact fun a ha => (mem_interM.mp (h1.symm ▸ ha)).2
  have hinit_all : ∀ ξ : M, ξ ∈ₘ S₂' → ∀ a b : M, a ∈ₘ wstar → b ∈ₘ ((Wseq ⬝ₘ ξ) \ₘ wstar) → a ∈ₘ b := fun ξ hξ a b ha hb => by
    have hξS₂ := hS₂'_sub₂ ξ hξ
    have hlt : ξ_init ∈ₘ ξ := ((mem_sepM _).mp hξ).2
    have hne : ξ_init ≠ ξ := fun he => mem_irreflM ξ_init (he ▸ hlt)
    have ha_init : a ∈ₘ (Wseq ⬝ₘ ξ_init) := (mem_interM.mp ((hds₁ ξ_init ξ (hS₂_sub₁ _ hξ_init) (hS₂_sub₁ ξ hξS₂) hne).symm ▸ ha)).1
    have hinc := hinc₂ ξ_init ξ hξ_init hξS₂ hlt b
    rw [appM_restrict hWseq_fn hS₁_unb.1 (hS₂_sub₁ _ hξ_init), appM_restrict hWseq_fn hS₁_unb.1 (hS₂_sub₁ ξ hξS₂)] at hinc
    exact (hinc hb).2 a ha_init
  -- Step 2: Fix `astar = cardM (Wseq ⬝ₘ ξ \ wstar) ∈ ω`, `β ∈ domM (f ⬝ₘ ξ)`, `(f ⬝ₘ ξ ⬝ₘ β) ∩ wstar`, and index subset `K ⊆ astar` by countable pigeonhole!
  have hcd_def : DefFn1 M (fun ξ => cardM ((Wseq ⬝ₘ ξ) \ₘ wstar)) :=
    DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM Wseq) (DefFn2.fix_right defFn2_sdiffM wstar)) defFn1_cardM
  have hcd_ran : ∀ ξ : M, ξ ∈ₘ S₂' → cardM ((Wseq ⬝ₘ ξ) \ₘ wstar) ∈ₘ ω := fun ξ hξ =>
    isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp (appM_mem hWseq_fn (hS₂'_unb.1 ξ hξ))).2)
  obtain ⟨astar, ha_ω, hS₃a_unb⟩ := pigeonhole_omega1 hS₂'_unb (isFuncM_mkFuncM hcd_def hcd_ran)
  set S₃a := sepM S₂' (Def1.comp_fn (DefFn2.fix_left defFn2_appM (mkFuncM S₂' hcd_def)) (Def1.eq_const astar))
  -- Fix `β ∈ domM (f ⬝ₘ ξ)` (`0` or `1` in `ω`)!
  let bitFn : M → M := fun ξ => open Classical in if β ∈ₘ domM (f ⬝ₘ ξ) then natToM M 1 else emptyM M
  have hbit_def : DefFn1 M bitFn := by
    have hdom_d : Def1 M (fun ξ => β ∈ₘ domM (f ⬝ₘ ξ)) :=
      Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_appM f) defFn1_domM) (Def1.of_def2_left β Def2.mem)
    exact (((Def2.of_def1_left hdom_d).and (DefFn1.const (natToM M 1))).or
      ((Def2.of_def1_left hdom_d.not).and (DefFn1.const (emptyM M)))).iff_of_equiv fun ξ y => by
      dsimp only [bitFn]; by_cases h' : β ∈ₘ domM (f ⬝ₘ ξ) <;> simp [h']
  have hbit_ran : ∀ ξ : M, ξ ∈ₘ S₃a → bitFn ξ ∈ₘ ω := fun ξ _ => by
    dsimp only [bitFn]; split_ifs; exact natToM_mem_omegaM 1; exact natToM_mem_omegaM 0
  obtain ⟨bit, _, hS₃b_unb⟩ := pigeonhole_omega1 hS₃a_unb (isFuncM_mkFuncM hbit_def hbit_ran)
  set S₃b := sepM S₃a (Def1.comp_fn (DefFn2.fix_left defFn2_appM (mkFuncM S₃a hbit_def)) (Def1.eq_const bit))
  -- Fix `((f ⬝ₘ ξ) ⬝ₘ β) ∩ wstar ∈ powersetM wstar` (countable since `wstar` is finite)!
  have hrt_def : DefFn1 M (fun ξ => ((f ⬝ₘ ξ) ⬝ₘ β) ∩ₘ wstar) :=
    DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM β)) (DefFn2.fix_right defFn2_interM wstar)
  have hrt_ran : ∀ ξ : M, ξ ∈ₘ S₃b → (((f ⬝ₘ ξ) ⬝ₘ β) ∩ₘ wstar) ∈ₘ powersetM wstar :=
    fun _ _ => mem_powersetM.mpr fun z hz => (mem_interM.mp hz).2
  obtain ⟨rt_ws, _, hS₃c_unb⟩ :=
    pigeonhole_omega1_countable hS₃b_unb (powersetM_countable_of_finite (mem_finSubM.mp hwstar_fin).2) (isFuncM_mkFuncM hrt_def hrt_ran)
  set S₃c := sepM S₃b (Def1.comp_fn (DefFn2.fix_left defFn2_appM (mkFuncM S₃b hrt_def)) (Def1.eq_const rt_ws))
  -- Fix index subset `K_ξ := {k ∈ astar | ∃ t ∈ incTuplesM astar ω₁, ranM t = (Wseq ⬝ₘ ξ) \ wstar ∧ (t ⬝ₘ k) ∈ (f ⬝ₘ ξ) ⬝ₘ β} ∈ powersetM astar`!
  have hidx_pred : Def2 M (fun ξ k => k ∈ₘ astar ∧
      ∃ t : M, t ∈ₘ incTuplesM astar ω₁ ∧ ranM t = ((Wseq ⬝ₘ ξ) \ₘ wstar) ∧ (t ⬝ₘ k) ∈ₘ ((f ⬝ₘ ξ) ⬝ₘ β)) := by
    have h9 : Definable M (fun xs : Fin 8 → M =>
        -- 0=ξ, 1=k, 2=t, 3=Wseq⬝ξ, 4=3 \ wstar, 5=t⬝k, 6=f⬝ξ, 7=6⬝β
        xs 2 ∈ₘ incTuplesM astar ω₁ ∧ (Wseq ⬝ₘ xs 0) = xs 3 ∧ (xs 3 \ₘ wstar) = xs 4 ∧ ranM (xs 2) = xs 4 ∧
        (xs 2 ⬝ₘ xs 1) = xs 5 ∧ (f ⬝ₘ xs 0) = xs 6 ∧ (xs 6 ⬝ₘ β) = xs 7 ∧ xs 5 ∈ₘ xs 7) :=
      ((Def1.mem_const (incTuplesM astar ω₁)).reindex (fun _ : Fin 1 => 2)).and
        (((DefFn2.fix_left defFn2_appM Wseq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (((DefFn2.fix_right defFn2_sdiffM wstar).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
            ((defFn1_ranM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 5)).and
                (((DefFn2.fix_left defFn2_appM f).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6)).and
                  (((DefFn2.fix_right defFn2_appM β).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
                    (Definable.mem 5 7)))))))
    have hex := (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9)))))).iff_of_equiv
      (Q := fun xs : Fin 2 → M => ∃ t : M, t ∈ₘ incTuplesM astar ω₁ ∧ ranM t = ((Wseq ⬝ₘ xs 0) \ₘ wstar) ∧ (t ⬝ₘ xs 1) ∈ₘ ((f ⬝ₘ xs 0) ⬝ₘ β)) fun xs =>
      ⟨fun ⟨t, W, d, tk, fx, fxb, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
         have h2' : (Wseq ⬝ₘ xs 0) = W := h2; have h3' : (W \ₘ wstar) = d := h3; have h4' : ranM t = d := h4
         have h5' : (t ⬝ₘ xs 1) = tk := h5; have h6' : (f ⬝ₘ xs 0) = fx := h6; have h7' : (fx ⬝ₘ β) = fxb := h7
         exact ⟨t, h1, by rw [h2', h3', h4'], by rw [h5', h6', h7']; exact h8⟩,
       fun ⟨t, h1, h4, h8⟩ => ⟨t, Wseq ⬝ₘ xs 0, (Wseq ⬝ₘ xs 0) \ₘ wstar, t ⬝ₘ xs 1, f ⬝ₘ xs 0, (f ⬝ₘ xs 0) ⬝ₘ β,
         h1, rfl, rfl, h4, rfl, rfl, rfl, h8⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const astar)).and hex
  let idxFn : M → M := fun ξ => sepM astar (Def1.of_def2_left ξ hidx_pred)
  have hidx_def : DefFn1 M idxFn := by
    have h3 : Def3 M (fun ξ y k => k ∈ₘ y ↔ k ∈ₘ astar ∧
        (k ∈ₘ astar ∧ ∃ t : M, t ∈ₘ incTuplesM astar ω₁ ∧ ranM t = ((Wseq ⬝ₘ ξ) \ₘ wstar) ∧ (t ⬝ₘ k) ∈ₘ ((f ⬝ₘ ξ) ⬝ₘ β))) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const astar)).and (Def3.of_def2_02 hidx_pred))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun ξ y =>
      ⟨fun hy => extM fun k => (mem_sepM _).trans (hy k).symm,
       fun heq k => by rw [← heq]; exact mem_sepM _⟩
  have hidx_ran : ∀ ξ : M, ξ ∈ₘ S₃c → idxFn ξ ∈ₘ powersetM astar := fun _ _ => mem_powersetM.mpr (sepM_sub _)
  have ha_fin : IsFiniteM astar := isFiniteM_iff_cardM_mem_omegaM.mpr
    (by rw [cardM_eq_self (omegaM_mem_isCardinal ha_ω)]; exact ha_ω)
  obtain ⟨K_idx, _, hS₃_unb⟩ :=
    pigeonhole_omega1_countable hS₃c_unb (powersetM_countable_of_finite ha_fin) (isFuncM_mkFuncM hidx_def hidx_ran)
  set S₃ := sepM S₃c (Def1.comp_fn (DefFn2.fix_left defFn2_appM (mkFuncM S₃c hidx_def)) (Def1.eq_const K_idx))
  have hS₃_sub₃c : S₃ ⊆ₘ S₃c := sepM_sub _
  have hS₃_sub₃b : S₃ ⊆ₘ S₃b := subM_trans hS₃_sub₃c (sepM_sub _)
  have hS₃_sub₃a : S₃ ⊆ₘ S₃a := subM_trans hS₃_sub₃b (sepM_sub _)
  have hS₃_sub₂' : S₃ ⊆ₘ S₂' := subM_trans hS₃_sub₃a (sepM_sub _)
  have hS₃_sub₂ : S₃ ⊆ₘ S₂ := subM_trans hS₃_sub₂' hS₂'_sub₂
  have hS₃_sub₁ : S₃ ⊆ₘ S₁ := subM_trans hS₃_sub₂ hS₂_sub₁
  have hS₃_card : ∀ ξ : M, ξ ∈ₘ S₃ → cardM ((Wseq ⬝ₘ ξ) \ₘ wstar) = astar := fun ξ hξ => by
    have h1 := ((mem_sepM _).mp (hS₃_sub₃a ξ hξ)).2
    rwa [appM_mkFuncM hcd_def hcd_ran (hS₃_sub₂' ξ hξ)] at h1
  -- Step 3: Second `Δ`-system on `outDom ξ := (domM (f ⬝ₘ ξ) ∩ₘ β) \ₘ Mset N (Wseq ⬝ₘ ξ) ∈ finSubM β`!
  let outDom : M → M := fun ξ => (domM (f ⬝ₘ ξ) ∩ₘ β) \ₘ Mset N (Wseq ⬝ₘ ξ)
  have houtDom_def : DefFn1 M outDom := by
    have hMset_def : DefFn1 M (fun w => Mset N w) := by
      have h3 : Def3 M (fun w y γ => γ ∈ₘ y ↔ ∃ s : M, s ∈ₘ subLe2M w ∧ γ ∈ₘ (N ⬝ₘ s)) := by
        have hr : Def3 M (fun w _ γ => ∃ s : M, s ∈ₘ subLe2M w ∧ γ ∈ₘ (N ⬝ₘ s)) := by
          -- 0=w, 1=_, 2=γ, 3=s, 4=N⬝s
          have h5 : Definable M (fun xs : Fin 5 → M =>
              (xs 3 = emptyM M ∨ (∃ a : M, a ∈ₘ xs 0 ∧ xs 3 = singM a) ∨ (∃ a b : M, a ∈ₘ xs 0 ∧ b ∈ₘ xs 0 ∧ xs 3 = pairM a b)) ∧
              (N ⬝ₘ xs 3) = xs 4 ∧ xs 2 ∈ₘ xs 4) := by
            have hc1 : Definable M (fun xs : Fin 5 → M => xs 3 = emptyM M) :=
              (Def1.eq_const (emptyM M)).reindex (fun _ : Fin 1 => 3)
            have hc2 : Definable M (fun xs : Fin 5 → M => ∃ a : M, a ∈ₘ xs 0 ∧ xs 3 = singM a) :=
              Definable.ex ((Definable.mem 5 0).and
                ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3)).iff_of_equiv fun _ => eq_comm))
            have hc3 : Definable M (fun xs : Fin 5 → M => ∃ a b : M, a ∈ₘ xs 0 ∧ b ∈ₘ xs 0 ∧ xs 3 = pairM a b) :=
              Definable.ex (Definable.ex ((Definable.mem 5 0).and ((Definable.mem 6 0).and
                ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 3)).iff_of_equiv fun _ => eq_comm))))
            exact (hc1.or (hc2.or hc3)).and
              (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
                (Definable.mem 2 4))
          exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
            ⟨fun ⟨s, Ns, hs, hN, hγ⟩ => by
               have hN' : (N ⬝ₘ s) = Ns := hN
               have hs' : s ∈ₘ subLe2M (xs 0) := mem_subLe2M.mpr (by
                 rcases hs with h1 | h2 | ⟨a, b, ha, hb, h3⟩
                 · exact Or.inl h1
                 · exact Or.inr (Or.inl h2)
                 · exact Or.inr (Or.inr ⟨a, ha, b, hb, h3⟩))
               exact ⟨s, hs', hN'.symm ▸ hγ⟩,
             fun ⟨s, hs, hγ⟩ => ⟨s, N ⬝ₘ s, by
               rcases mem_subLe2M.mp hs with h1 | h2 | ⟨a, ha, b, hb, h3⟩
               · exact Or.inl h1
               · exact Or.inr (Or.inl h2)
               · exact Or.inr (Or.inr ⟨a, b, ha, hb, h3⟩), rfl, hγ⟩⟩
        exact (Def3.of_def2_12 Def2.mem.swap).iff hr
      exact (Def2.all_of_def3 h3).iff_of_equiv fun w y =>
        ⟨fun hy => extM fun γ => mem_Mset.trans (hy γ).symm,
         fun heq γ => by rw [← heq]; exact mem_Mset⟩
    have h1 : DefFn1 M (fun ξ => domM (f ⬝ₘ ξ) ∩ₘ β) :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM f) defFn1_domM) (DefFn2.fix_right defFn2_interM β)
    have h2 : DefFn1 M (fun ξ => Mset N (Wseq ⬝ₘ ξ)) :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM Wseq) hMset_def
    have h4 : Definable M (fun xs : Fin 4 → M => (domM (f ⬝ₘ xs 0) ∩ₘ β) = xs 2 ∧ Mset N (Wseq ⬝ₘ xs 0) = xs 3 ∧ (xs 2 \ₘ xs 3) = xs 1) :=
      (h1.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        ((h2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (defFn2_sdiffM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, h1', h2', h3'⟩ => by
         have ha : (domM (f ⬝ₘ xs 0) ∩ₘ β) = a := h1'; have hb : Mset N (Wseq ⬝ₘ xs 0) = b := h2'
         dsimp only [outDom]; rw [ha, hb]; exact h3',
       fun h' => ⟨domM (f ⬝ₘ xs 0) ∩ₘ β, Mset N (Wseq ⬝ₘ xs 0), rfl, rfl, h'⟩⟩
  have houtDom_ran : ∀ ξ : M, ξ ∈ₘ S₃ → outDom ξ ∈ₘ finSubM β := fun ξ hξ => by
    have hpf := ((hQ.2.2.2.2.2 (succOrdM β) hsβ _).mp (appM_mem hf (hS₃_unb.1 ξ hξ))).1
    exact mem_finSubM.mpr ⟨fun z hz => (mem_interM.mp (mem_sdiffM.mp hz).1).2,
      isFiniteM_of_subM (fun z hz => (mem_interM.mp (mem_sdiffM.mp hz).1).1) (domM_isFiniteM_of_finPartFunsM hpf)⟩
  obtain ⟨S₄, dstar, hS₄_unb, hS₄_sub₃, hdstar_fin, hds₄⟩ :=
    delta_system_fin_omega1 hS₃_unb (isFuncM_mkFuncM houtDom_def houtDom_ran)
  -- Step 4: Pick `β₀ ∈ β` strictly above `dstar` and `Mset N wstar`, then pick `ξ_bot` so `β₀ ∈ θ ⬝ₘ b` for all `ξ ∈ S₅` and `b ∈ Wseq ⬝ₘ ξ \ wstar`!
  obtain ⟨γ_d, hγd_β, hd_sub⟩ := exists_bound_finSub_lim hβ_lim hdstar_fin
  obtain ⟨γ_ws, hγws_β, hws_sub⟩ := Mset_bounded hSB hwstar_fin
  let β₀ := γ_d ∪ₘ γ_ws
  have hβ₀_lt : β₀ ∈ₘ β := by
    rcases ord_union_eq_max (isOrdinalM_mem hβ_lim.1 hγd_β) (isOrdinalM_mem hβ_lim.1 hγws_β) with h' | h'
    · show γ_d ∪ₘ γ_ws ∈ₘ β; rw [h']; exact hγd_β
    · show γ_d ∪ₘ γ_ws ∈ₘ β; rw [h']; exact hγws_β
  have hdstar_sub_β₀ : dstar ⊆ₘ β₀ := fun z hz => mem_unionM.mpr (Or.inl (hd_sub z hz))
  have hMws_sub_β₀ : Mset N wstar ⊆ₘ β₀ := fun z hz => mem_unionM.mpr (Or.inr (hws_sub z hz))
  obtain ⟨ξ_min, hξmin_ω₁, hβ₀_lt_θ⟩ := hθ_cof β₀ hβ₀_lt
  obtain ⟨ξ_bot, hξbot_S₄, hξmin_lt_bot⟩ := hS₄_unb.2 ξ_min hξmin_ω₁
  let S₅ := sepM S₄ (Def1.of_def2_left ξ_bot Def2.mem)
  have hS₅_sub₄ : S₅ ⊆ₘ S₄ := sepM_sub _
  have hS₅_sub₃ : S₅ ⊆ₘ S₃ := subM_trans hS₅_sub₄ hS₄_sub₃
  have hS₅_unb : IsUnbM ω₁ S₅ := ⟨subM_trans hS₅_sub₄ hS₄_unb.1, fun γ hγ => by
    let g := γ ∪ₘ ξ_bot
    have hg : g ∈ₘ ω₁ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₄_unb.1 _ hξbot_S₄)) with h' | h'
      · show γ ∪ₘ ξ_bot ∈ₘ ω₁; rw [h']; exact hγ
      · show γ ∪ₘ ξ_bot ∈ₘ ω₁; rw [h']; exact hS₄_unb.1 _ hξbot_S₄
    obtain ⟨ξ, hξS₄, hgξ⟩ := hS₄_unb.2 g hg
    have hξ_ord := isOrdinalM_mem hω₁_ord (hS₄_unb.1 ξ hξS₄)
    have hγξ : γ ∈ₘ ξ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₄_unb.1 _ hξbot_S₄)) with h' | h'
      · exact h' ▸ hgξ
      · have hsub : γ ⊆ₘ ξ_bot := fun z hz => by have : z ∈ₘ g := mem_unionM.mpr (Or.inl hz); show z ∈ₘ ξ_bot; rwa [← h']
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₄_unb.1 _ hξbot_S₄))).mp hsub with hl | he
        · exact hξ_ord.1 _ (h' ▸ hgξ) γ hl
        · exact he.symm ▸ (h' ▸ hgξ)
    have hbξ : ξ_bot ∈ₘ ξ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord hγ) (isOrdinalM_mem hω₁_ord (hS₄_unb.1 _ hξbot_S₄)) with h' | h'
      · have hsub : ξ_bot ⊆ₘ γ := fun z hz => by have : z ∈ₘ g := mem_unionM.mpr (Or.inr hz); show z ∈ₘ γ; rwa [← h']
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord (hS₄_unb.1 _ hξbot_S₄)) (isOrdinalM_mem hω₁_ord hγ)).mp hsub with hl | he
        · exact hξ_ord.1 _ (h' ▸ hgξ) ξ_bot hl
        · exact he.symm ▸ (h' ▸ hgξ)
      · exact h' ▸ hgξ
    exact ⟨ξ, (mem_sepM _).mpr ⟨hξS₄, hbξ⟩, hγξ⟩⟩
  -- For EVERY `ξ ∈ S₅` and `b ∈ (Wseq ⬝ₘ ξ) \ wstar`, `β₀ ∈ θ ⬝ₘ b`, hence `Mset N (Wseq ⬝ₘ ξ) ∩ β₀ ⊆ Mset N wstar`!
  have hθ_above_all : ∀ ξ b : M, ξ ∈ₘ S₅ → b ∈ₘ ((Wseq ⬝ₘ ξ) \ₘ wstar) → β₀ ∈ₘ (θ ⬝ₘ b) := fun ξ b hξ hb => by
    have hlt_bot : ξ_bot ∈ₘ ξ := ((mem_sepM _).mp hξ).2
    have hinc := hinc₂ ξ_bot ξ (hS₃_sub₂ _ (hS₄_sub₃ _ hξbot_S₄)) (hS₃_sub₂ ξ (hS₅_sub₃ ξ hξ)) hlt_bot b
    rw [appM_restrict hWseq_fn hS₁_unb.1 (hS₃_sub₁ _ (hS₄_sub₃ _ hξbot_S₄)),
        appM_restrict hWseq_fn hS₁_unb.1 (hS₃_sub₁ ξ (hS₅_sub₃ ξ hξ))] at hinc
    have hbot_lt_b : ξ_bot ∈ₘ b := (hinc hb).1
    have hb_ω₁ : b ∈ₘ ω₁ := (mem_finSubM.mp (appM_mem hWseq_fn (hS₅_unb.1 ξ hξ))).1 b (mem_sdiffM.mp hb).1
    have hmin_lt_b : ξ_min ∈ₘ b := (isOrdinalM_mem hω₁_ord hb_ω₁).1 ξ_bot hbot_lt_b ξ_min hξmin_lt_bot
    have hθ_lt := hθ_inc ξ_min b hξmin_ω₁ hb_ω₁ hmin_lt_b
    exact (isOrdinalM_mem hβ_lim.1 (appM_mem hθ_fn hb_ω₁)).1 _ hθ_lt β₀ hβ₀_lt_θ
  have hM_β₀_all : ∀ ξ γ : M, ξ ∈ₘ S₅ → γ ∈ₘ Mset N (Wseq ⬝ₘ ξ) → γ ∈ₘ β₀ → γ ∈ₘ Mset N wstar := fun ξ γ hξ hγM hγβ₀ => by
    have hwξ := appM_mem hWseq_fn (hS₅_unb.1 ξ hξ)
    have hws_sub_ξ := hwstar_sub_all ξ (hS₃_sub₂' ξ (hS₅_sub₃ ξ hξ))
    have hinit_ξ := hinit_all ξ (hS₃_sub₂' ξ (hS₅_sub₃ ξ hξ))
    rcases mem_Mset.mp hγM with ⟨s, hs, hγs⟩
    rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact mem_Mset.mpr ⟨emptyM M, emptyM_mem_subLe2M wstar, hγs⟩
    · by_cases haws : a ∈ₘ wstar
      · exact mem_Mset.mpr ⟨singM a, singM_mem_subLe2M haws, hγs⟩
      · have ha_ω₁ := (mem_finSubM.mp hwξ).1 a ha
        have hβlt := hθ_above_all ξ a hξ (mem_sdiffM.mpr ⟨ha, haws⟩)
        have hγlt : γ ∈ₘ (θ ⬝ₘ a) := (isOrdinalM_mem hβ_lim.1 (appM_mem hθ_fn ha_ω₁)).1 β₀ hβlt γ hγβ₀
        have hγ0 : γ ∈ₘ (N ⬝ₘ emptyM M) := by
          by_contra hnot
          exact mem_irreflM γ ((hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha_ω₁).2.2 γ hγs hnot γ hγlt)
        exact mem_Mset.mpr ⟨emptyM M, emptyM_mem_subLe2M wstar, hγ0⟩
    · by_cases haws : a ∈ₘ wstar <;> by_cases hbws : b ∈ₘ wstar
      · exact mem_Mset.mpr ⟨pairM a b, pairM_mem_subLe2M haws hbws, hγs⟩
      · have ha_ω₁ := (mem_finSubM.mp hwξ).1 a ha; have hb_ω₁ := (mem_finSubM.mp hwξ).1 b hb
        have hab : a ∈ₘ b := hinit_ξ a b haws (mem_sdiffM.mpr ⟨hb, hbws⟩)
        have hβlt := hθ_above_all ξ b hξ (mem_sdiffM.mpr ⟨hb, hbws⟩)
        have hγlt : γ ∈ₘ (θ ⬝ₘ b) := (isOrdinalM_mem hβ_lim.1 (appM_mem hθ_fn hb_ω₁)).1 β₀ hβlt γ hγβ₀
        have hγa : γ ∈ₘ (N ⬝ₘ singM a) := by
          by_contra hnot
          exact mem_irreflM γ ((hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b ha_ω₁ hb_ω₁ hab).2.2 γ hγs hnot γ hγlt)
        exact mem_Mset.mpr ⟨singM a, singM_mem_subLe2M haws, hγa⟩
      · have ha_ω₁ := (mem_finSubM.mp hwξ).1 a ha; have hb_ω₁ := (mem_finSubM.mp hwξ).1 b hb
        have hba : b ∈ₘ a := hinit_ξ b a hbws (mem_sdiffM.mpr ⟨ha, haws⟩)
        have hβlt := hθ_above_all ξ a hξ (mem_sdiffM.mpr ⟨ha, haws⟩)
        have hγlt : γ ∈ₘ (θ ⬝ₘ a) := (isOrdinalM_mem hβ_lim.1 (appM_mem hθ_fn ha_ω₁)).1 β₀ hβlt γ hγβ₀
        have hsw : pairM a b = pairM b a := extM fun z => by rw [mem_pairM, mem_pairM]; exact or_comm
        have hγb : γ ∈ₘ (N ⬝ₘ singM b) := by
          by_contra hnot
          exact mem_irreflM γ ((hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b a hb_ω₁ ha_ω₁ hba).2.2 γ (hsw ▸ hγs) hnot γ hγlt)
        exact mem_Mset.mpr ⟨singM b, singM_mem_subLe2M hbws, hγb⟩
      · have ha_ω₁ := (mem_finSubM.mp hwξ).1 a ha; have hb_ω₁ := (mem_finSubM.mp hwξ).1 b hb
        -- Both `a, b ∈ Wseq ⬝ₘ ξ \ wstar`; order them so `x ≤ y`, then `γ < θ_y` pushes `γ ∈ N_{ {x} }`, and `γ < θ_x` pushes `γ ∈ N_∅`!
        have hord_ab : ∀ x y : M, x ∈ₘ ((Wseq ⬝ₘ ξ) \ₘ wstar) → y ∈ₘ ((Wseq ⬝ₘ ξ) \ₘ wstar) →
            x ∈ₘ y → γ ∈ₘ (N ⬝ₘ pairM x y) → γ ∈ₘ (N ⬝ₘ emptyM M) := fun x y hx hy hxy hγxy => by
          have hxω := (mem_finSubM.mp hwξ).1 x (mem_sdiffM.mp hx).1
          have hyω := (mem_finSubM.mp hwξ).1 y (mem_sdiffM.mp hy).1
          have hγlty : γ ∈ₘ (θ ⬝ₘ y) := (isOrdinalM_mem hβ_lim.1 (appM_mem hθ_fn hyω)).1 β₀ (hθ_above_all ξ y hξ hy) γ hγβ₀
          have hγx : γ ∈ₘ (N ⬝ₘ singM x) := by
            by_contra hnot; exact mem_irreflM γ ((hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x y hxω hyω hxy).2.2 γ hγxy hnot γ hγlty)
          have hγltx : γ ∈ₘ (θ ⬝ₘ x) := (isOrdinalM_mem hβ_lim.1 (appM_mem hθ_fn hxω)).1 β₀ (hθ_above_all ξ x hξ hx) γ hγβ₀
          by_contra hnot; exact mem_irreflM γ ((hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hxω).2.2 γ hγx hnot γ hγltx)
        rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ha_ω₁) (isOrdinalM_mem hω₁_ord hb_ω₁) with hlt | heq | hgt
        · exact mem_Mset.mpr ⟨emptyM M, emptyM_mem_subLe2M wstar, hord_ab a b (mem_sdiffM.mpr ⟨ha, haws⟩) (mem_sdiffM.mpr ⟨hb, hbws⟩) hlt hγs⟩
        · have hp : pairM a b = singM a := extM fun z => by rw [mem_pairM, mem_singM, heq]; exact ⟨fun h' => h'.elim id id, Or.inl⟩
          have hγlta : γ ∈ₘ (θ ⬝ₘ a) := (isOrdinalM_mem hβ_lim.1 (appM_mem hθ_fn ha_ω₁)).1 β₀ (hθ_above_all ξ a hξ (mem_sdiffM.mpr ⟨ha, haws⟩)) γ hγβ₀
          have hγ0 : γ ∈ₘ (N ⬝ₘ emptyM M) := by
            by_contra hnot; exact mem_irreflM γ ((hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha_ω₁).2.2 γ (hp ▸ hγs) hnot γ hγlta)
          exact mem_Mset.mpr ⟨emptyM M, emptyM_mem_subLe2M wstar, hγ0⟩
        · have hsw : pairM a b = pairM b a := extM fun z => by rw [mem_pairM, mem_pairM]; exact or_comm
          exact mem_Mset.mpr ⟨emptyM M, emptyM_mem_subLe2M wstar, hord_ab b a (mem_sdiffM.mpr ⟨hb, hbws⟩) (mem_sdiffM.mpr ⟨ha, haws⟩) hgt (hsw ▸ hγs)⟩
  -- Step 5: Pick one fixed `ξ₀ ∈ S₅` and `β₁ ∈ β` strictly above `β₀` and `Mset N (Wseq ⬝ₘ ξ₀)`!
  obtain ⟨ξ₀, hξ₀_S₅, _⟩ := hS₅_unb.2 (emptyM M) (hω₁_inf.2 _ (natToM_mem_omegaM 0))
  set w₀ := Wseq ⬝ₘ ξ₀
  have hw₀ : w₀ ∈ₘ finSubM ω₁ := appM_mem hWseq_fn (hS₅_unb.1 ξ₀ hξ₀_S₅)
  obtain ⟨γ_0, hγ0_β, hM0_sub⟩ := Mset_bounded hSB hw₀
  let β₁ := β₀ ∪ₘ γ_0
  have hβ₁_lt : β₁ ∈ₘ β := by
    rcases ord_union_eq_max (isOrdinalM_mem hβ_lim.1 hβ₀_lt) (isOrdinalM_mem hβ_lim.1 hγ0_β) with h' | h'
    · show β₀ ∪ₘ γ_0 ∈ₘ β; rw [h']; exact hβ₀_lt
    · show β₀ ∪ₘ γ_0 ∈ₘ β; rw [h']; exact hγ0_β
  have hβ₀_sub_β₁ : β₀ ⊆ₘ β₁ := fun z hz => mem_unionM.mpr (Or.inl hz)
  have hM0_sub_β₁ : Mset N w₀ ⊆ₘ β₁ := fun z hz => mem_unionM.mpr (Or.inr (hM0_sub z hz))
  have hβ₁_s : β₁ ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr (hQ.1.1 β hβ β₁ hβ₁_lt))
  have hβ₁_sub_β : β₁ ⊆ₘ β := (isOrdinalM_mem hQ.1 hβ).1 β₁ hβ₁_lt
  have hβ₀_s : β₀ ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr (hQ.1.1 β hβ β₀ hβ₀_lt))
  have hβ₀_sub_β : β₀ ⊆ₘ β := (isOrdinalM_mem hQ.1 hβ).1 β₀ hβ₀_lt
  -- For EVERY `ξ ∈ S₅`, there exists `pb ∈ P_{β₁}` agreeing with `pushM(p'_ξ ↾ M(w_ξ))` on `M(w₀)` and extending `p'_ξ ↾ β₀`!
  -- Build a `Def2` relation `IsPB ξ pb` and pick `pbSeq : S₅ → P_{β₁}` via `choiceM`!
  have hpb_exists : ∀ ξ : M, ξ ∈ₘ S₅ →
      ∃ pb : M, pb ∈ₘ (iterPseq Q ⬝ₘ β₁) ∧ pleIter pb (restrictSet (f ⬝ₘ ξ) β₀) ∧
        let w := Wseq ⬝ₘ ξ
        let σ := compM (ordCollapseM w₀) (invFuncM (ordCollapseM w) w) w
        ∀ s : M, s ∈ₘ subLe2M w →
          let t := imageM s (DefFn2.fix_left defFn2_appM σ)
          restrictSet pb (N ⬝ₘ t) =
            pushCond (h ⬝ₘ opairM s t) (restrictSet (restrictSet (f ⬝ₘ ξ) β) (N ⬝ₘ s)) := by
    intro ξ hξ
    set w := Wseq ⬝ₘ ξ
    have hw : w ∈ₘ finSubM ω₁ := appM_mem hWseq_fn (hS₅_unb.1 ξ hξ)
    have hws_ξ := hwstar_sub_all ξ (hS₃_sub₂' ξ (hS₅_sub₃ ξ hξ))
    have hws_0 := hwstar_sub_all ξ₀ (hS₃_sub₂' ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅))
    have hinit_ξ := hinit_all ξ (hS₃_sub₂' ξ (hS₅_sub₃ ξ hξ))
    have hinit_0 := hinit_all ξ₀ (hS₃_sub₂' ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅))
    have hcard_ξ0 : cardM (w \ₘ wstar) = cardM (w₀ \ₘ wstar) :=
      (hS₃_card ξ (hS₅_sub₃ ξ hξ)).trans (hS₃_card ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)).symm
    have hσ := ordIsoFin_fixes_init hw hw₀ hws_ξ hws_0 hinit_ξ hinit_0 hcard_ξ0
    set σ := compM (ordCollapseM w₀) (invFuncM (ordCollapseM w) w) w
    set p' := restrictSet (f ⬝ₘ ξ) β
    have hp'P : p' ∈ₘ (iterPseq Q ⬝ₘ β) := restrictSet_ord_mem_iter hQ hβ_s hsβ (fun z hz => mem_succOrdM.mpr (Or.inr hz)) (appM_mem hf (hS₅_unb.1 ξ hξ))
    have hp'f := ((hQ.2.2.2.2.2 β hβ_s p').mp hp'P).1
    set r_M := restrictSet p' (Mset N w)
    have hr_MP : r_M ∈ₘ (iterPseq Q ⬝ₘ β) := restrictSet_Mset_mem_iter hQ hβ hβ_s he1 hw hp'P
    have hr_Mf := ((hQ.2.2.2.2.2 β hβ_s r_M).mp hr_MP).1
    obtain ⟨r', hr'P, hr'_dom, hr'_spec⟩ := exists_pushM hQ hβ hβ_s he1 hw hw₀ hσ.1 hσ.2.1 hr_MP
      (by rw [domM_restrictSet hp'f]; exact fun z hz => (mem_interM.mp hz).2)
    have hr'f := ((hQ.2.2.2.2.2 β hβ_s r').mp hr'P).1
    have hr'_fix_ws : restrictSet r' (Mset N wstar) = restrictSet r_M (Mset N wstar) :=
      (pushM_props hQ hβ hβ_s he1 hw hw₀ hws_ξ hσ.1 hσ.2.2.1 hr_MP hr_MP hr'P hr'P hr'_dom hr'_spec hr'_spec).2
    -- Also take `p_bot := restrictSet p' β₀ ∈ P_β` (equals `restrictSet (f ⬝ₘ ξ) β₀`)!
    set p_bot := restrictSet (f ⬝ₘ ξ) β₀
    have hp_bot_eq : p_bot = restrictSet p' β₀ := by
      dsimp only [p_bot, p']; rw [restrictSet_restrictSet]; congr 1
      exact extM fun z => by rw [mem_interM]; exact ⟨fun hz => ⟨hβ₀_sub_β z hz, hz⟩, fun h' => h'.2⟩
    have hp_botP : p_bot ∈ₘ (iterPseq Q ⬝ₘ β) :=
      iter_sub_mono hQ hβ₀_s hβ_s hβ₀_sub_β (restrictSet_ord_mem_iter hQ hβ₀_s hsβ (fun z hz => mem_succOrdM.mpr (Or.inr (hβ₀_sub_β z hz))) (appM_mem hf (hS₅_unb.1 ξ hξ)))
    have hp_botf := ((hQ.2.2.2.2.2 β hβ_s p_bot).mp hp_botP).1
    -- `r'` and `p_bot` AGREE IDENTICALLY on every shared coordinate `γ` (since `γ ∈ M(w₀) ∩ β₀ ⊆ M(wstar)`)!
    have hr'_pbot_eq : ∀ γ : M, γ ∈ₘ domM r' → γ ∈ₘ domM p_bot → (r' ⬝ₘ γ) = (p_bot ⬝ₘ γ) := fun γ hγ1 hγ2 => by
      have hγβ₀ : γ ∈ₘ β₀ := by rw [hp_bot_eq, domM_restrictSet hp'f] at hγ2; exact (mem_interM.mp hγ2).2
      have hγws : γ ∈ₘ Mset N wstar := hM_β₀_all ξ₀ γ hξ₀_S₅ (hr'_dom γ hγ1) hγβ₀
      have hγp' : γ ∈ₘ domM p' := by rw [hp_bot_eq, domM_restrictSet hp'f] at hγ2; exact (mem_interM.mp hγ2).1
      have hγMw : γ ∈ₘ Mset N w := by rcases mem_Mset.mp hγws with ⟨s, hs, hzs⟩; exact mem_Mset.mpr ⟨s, subLe2M_mono hws_ξ hs, hzs⟩
      have hγrM : γ ∈ₘ domM r_M := by rw [domM_restrictSet hp'f]; exact mem_interM.mpr ⟨hγp', hγMw⟩
      rw [← appM_restrictSet hr'f hγ1 hγws, hr'_fix_ws, appM_restrictSet hr_Mf hγrM hγws,
          appM_restrictSet hp'f hγp' hγMw, hp_bot_eq, appM_restrictSet hp'f hγp' hγβ₀]
    have hF_sub : pairM r' p_bot ⊆ₘ (iterPseq Q ⬝ₘ β) := fun x hx => (mem_pairM.mp hx).elim (· ▸ hr'P) (· ▸ hp_botP)
    have hF_fin : IsFiniteM (pairM r' p_bot) := by
      have : pairM r' p_bot = insertM r' (singM p_bot) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
      rw [this]; exact isFiniteM_insert (isFiniteM_singM _)
    have hF_comp : ∀ x₁ x₂ : M, x₁ ∈ₘ pairM r' p_bot → x₂ ∈ₘ pairM r' p_bot → ∀ γ : M, γ ∈ₘ domM x₁ → γ ∈ₘ domM x₂ →
        (x₁ ⬝ₘ γ) ⊆ₘ (x₂ ⬝ₘ γ) ∨ (x₂ ⬝ₘ γ) ⊆ₘ (x₁ ⬝ₘ γ) := fun x₁ x₂ h1 h2 γ hγ1 hγ2 => by
      rcases mem_pairM.mp h1 with rfl | rfl <;> rcases mem_pairM.mp h2 with rfl | rfl
      · exact Or.inl (subM_refl _)
      · rw [hr'_pbot_eq γ hγ1 hγ2]; exact Or.inl (subM_refl _)
      · rw [hr'_pbot_eq γ hγ2 hγ1]; exact Or.inl (subM_refl _)
      · exact Or.inl (subM_refl _)
    obtain ⟨hpbP_β, hpb_ge⟩ := unionFinConds_mem_iter hQ hβ_s hF_sub hF_fin hF_comp
    have hF_pf : pairM r' p_bot ⊆ₘ finPartFunsM β := fun x hx => ((hQ.2.2.2.2.2 β hβ_s x).mp (hF_sub x hx)).1
    obtain ⟨hpbf, _, hpb_max, _⟩ := unionFinConds_spec hF_pf hF_fin hF_comp
    set pb := unionFinConds (pairM r' p_bot)
    have hpb_dom_β₁ : domM pb ⊆ₘ β₁ := fun γ hγ => by
      obtain ⟨x, hx, hγx, _⟩ := hpb_max γ hγ
      rcases mem_pairM.mp hx with rfl | rfl
      · exact hM0_sub_β₁ γ (hr'_dom γ hγx)
      · rw [hp_bot_eq, domM_restrictSet hp'f] at hγx; exact hβ₀_sub_β₁ γ (mem_interM.mp hγx).2
    have hpbP_β₁ : pb ∈ₘ (iterPseq Q ⬝ₘ β₁) := by
      have h1 := restrictSet_ord_mem_iter hQ hβ₁_s hβ_s hβ₁_sub_β hpbP_β
      rwa [restrictSet_eq_self hpbf hpb_dom_β₁] at h1
    refine ⟨pb, hpbP_β₁, hpb_ge p_bot (mem_pairM.mpr (Or.inr rfl)), fun s hs => ?_⟩
    set t := imageM s (DefFn2.fix_left defFn2_appM σ)
    have ht_sub_M0 : (N ⬝ₘ t) ⊆ₘ Mset N w₀ := fun z hz => by
      have ht_w0 : t ∈ₘ subLe2M w₀ := by
        rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · have : t = emptyM M := extM fun y => by dsimp only [t]; rw [mem_imageM]; exact ⟨fun ⟨x, hx, _⟩ => (notMem_emptyM x hx).elim, fun h' => (notMem_emptyM y h').elim⟩
          rw [this]; exact emptyM_mem_subLe2M w₀
        · have : t = singM (σ ⬝ₘ a) := extM fun y => by dsimp only [t]; rw [mem_imageM, mem_singM]; exact ⟨fun ⟨x, hx, he⟩ => he.symm.trans (by rw [mem_singM.mp hx]), fun hy => ⟨a, mem_singM.mpr rfl, hy.symm⟩⟩
          rw [this]; exact singM_mem_subLe2M (appM_mem hσ.1.1.1 ha)
        · have : t = pairM (σ ⬝ₘ a) (σ ⬝ₘ b) := extM fun y => by dsimp only [t]; rw [mem_imageM, mem_pairM]; exact ⟨fun ⟨x, hx, he⟩ => (mem_pairM.mp hx).elim (fun h' => Or.inl (he.symm.trans (by rw [h']))) (fun h' => Or.inr (he.symm.trans (by rw [h']))), fun hy => hy.elim (fun h' => ⟨a, mem_pairM.mpr (Or.inl rfl), h'.symm⟩) (fun h' => ⟨b, mem_pairM.mpr (Or.inr rfl), h'.symm⟩)⟩
          rw [this]; exact pairM_mem_subLe2M (appM_mem hσ.1.1.1 ha) (appM_mem hσ.1.1.1 hb)
      exact mem_Mset.mpr ⟨t, ht_w0, hz⟩
    -- Show `restrictSet pb (N ⬝ₘ t) = restrictSet r' (N ⬝ₘ t)` (and `restrictSet r_M (N ⬝ₘ s) = restrictSet p' (N ⬝ₘ s)`)!
    have hpb_eq_r' : restrictSet pb (N ⬝ₘ t) = restrictSet r' (N ⬝ₘ t) := by
      apply finPartFunsM_ext (restrictSet_mem_finPartFunsM hpbf) (restrictSet_mem_finPartFunsM hr'f)
      · rw [domM_restrictSet hpbf, domM_restrictSet hr'f]
        apply extM; intro γ; rw [mem_interM, mem_interM]
        constructor
        · rintro ⟨hγpb, hγt⟩
          obtain ⟨x, hx, hγx, _⟩ := hpb_max γ hγpb
          rcases mem_pairM.mp hx with rfl | rfl
          · exact ⟨hγx, hγt⟩
          · -- `γ ∈ domM p_bot ∩ N_t ⊆ β₀ ∩ M(w₀) ⊆ M(wstar)`, so `γ ∈ domM (r_M ↾ M(wstar)) = domM (r' ↾ M(wstar))`!
            have hγβ₀ : γ ∈ₘ β₀ := by rw [hp_bot_eq, domM_restrictSet hp'f] at hγx; exact (mem_interM.mp hγx).2
            have hγp' : γ ∈ₘ domM p' := by rw [hp_bot_eq, domM_restrictSet hp'f] at hγx; exact (mem_interM.mp hγx).1
            have hγws : γ ∈ₘ Mset N wstar := hM_β₀_all ξ₀ γ hξ₀_S₅ (ht_sub_M0 γ hγt) hγβ₀
            have hγMw : γ ∈ₘ Mset N w := by rcases mem_Mset.mp hγws with ⟨u, hu, hzu⟩; exact mem_Mset.mpr ⟨u, subLe2M_mono hws_ξ hu, hzu⟩
            have hγrM : γ ∈ₘ domM (restrictSet r_M (Mset N wstar)) := by
              rw [domM_restrictSet hr_Mf, domM_restrictSet hp'f]; exact mem_interM.mpr ⟨mem_interM.mpr ⟨hγp', hγMw⟩, hγws⟩
            rw [← hr'_fix_ws, domM_restrictSet hr'f] at hγrM
            exact ⟨(mem_interM.mp hγrM).1, hγt⟩
        · rintro ⟨hγr', hγt⟩; exact ⟨(hpb_ge r' (mem_pairM.mpr (Or.inl rfl))).1 γ hγr', hγt⟩
      · intro γ hγ
        rw [domM_restrictSet hpbf] at hγ
        rcases mem_interM.mp hγ with ⟨hγpb, hγt⟩
        have hγr' : γ ∈ₘ domM r' := by
          obtain ⟨x, hx, hγx, _⟩ := hpb_max γ hγpb
          rcases mem_pairM.mp hx with rfl | rfl
          · exact hγx
          · have hγβ₀ : γ ∈ₘ β₀ := by rw [hp_bot_eq, domM_restrictSet hp'f] at hγx; exact (mem_interM.mp hγx).2
            have hγp' : γ ∈ₘ domM p' := by rw [hp_bot_eq, domM_restrictSet hp'f] at hγx; exact (mem_interM.mp hγx).1
            have hγws : γ ∈ₘ Mset N wstar := hM_β₀_all ξ₀ γ hξ₀_S₅ (ht_sub_M0 γ hγt) hγβ₀
            have hγMw : γ ∈ₘ Mset N w := by rcases mem_Mset.mp hγws with ⟨u, hu, hzu⟩; exact mem_Mset.mpr ⟨u, subLe2M_mono hws_ξ hu, hzu⟩
            have hγrM : γ ∈ₘ domM (restrictSet r_M (Mset N wstar)) := by
              rw [domM_restrictSet hr_Mf, domM_restrictSet hp'f]; exact mem_interM.mpr ⟨mem_interM.mpr ⟨hγp', hγMw⟩, hγws⟩
            rw [← hr'_fix_ws, domM_restrictSet hr'f] at hγrM; exact (mem_interM.mp hγrM).1
        rw [appM_restrictSet hpbf hγpb hγt, appM_restrictSet hr'f hγr' hγt]
        obtain ⟨x, hx, hγx, hxeq⟩ := hpb_max γ hγpb
        rcases mem_pairM.mp hx with rfl | rfl
        · exact hxeq
        · exact hxeq.trans (hr'_pbot_eq γ hγr' hγx).symm
    have hrM_s : restrictSet r_M (N ⬝ₘ s) = restrictSet p' (N ⬝ₘ s) := by
      dsimp only [r_M]; rw [restrictSet_restrictSet]; congr 1
      exact extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨mem_Mset.mpr ⟨s, hs, hz⟩, hz⟩⟩
    dsimp only; rw [hpb_eq_r', hr'_spec s hs, hrM_s]
  -- Pick `pbSeq : S₅ → P_{β₁}` via `choiceM` (using the `Def2` property of `pb`)!
  let IsPB : M → M → Prop := fun ξ pb => pb ∈ₘ (iterPseq Q ⬝ₘ β₁) ∧ pleIter pb (restrictSet (f ⬝ₘ ξ) β₀) ∧
    ∃ σ : M, IsFuncM σ (Wseq ⬝ₘ ξ) w₀ ∧ (∀ a b : M, a ∈ₘ (Wseq ⬝ₘ ξ) → b ∈ₘ (Wseq ⬝ₘ ξ) → a ∈ₘ b → (σ ⬝ₘ a) ∈ₘ (σ ⬝ₘ b)) ∧
      (∀ y : M, y ∈ₘ w₀ → ∃ a : M, a ∈ₘ (Wseq ⬝ₘ ξ) ∧ (σ ⬝ₘ a) = y) ∧
      ∀ s : M, s ∈ₘ subLe2M (Wseq ⬝ₘ ξ) →
        let t := imageM s (DefFn2.fix_left defFn2_appM σ)
        restrictSet pb (N ⬝ₘ t) = pushCond (h ⬝ₘ opairM s t) (restrictSet (restrictSet (f ⬝ₘ ξ) β) (N ⬝ₘ s))
  -- Note: `σ` is the UNIQUE order-preserving bijection `Wseq ⬝ₘ ξ ≃ w₀`, so it automatically equals `compM (ordCollapseM w₀) (invFuncM (ordCollapseM w) w) w`!
  have hIsPB_def : Def2 M IsPB := by
    have c1 : Def2 M (fun _ pb => pb ∈ₘ (iterPseq Q ⬝ₘ β₁)) := Def2.of_def1_right (Def1.mem_const (iterPseq Q ⬝ₘ β₁))
    have hrest_β₀ : DefFn1 M (fun ξ => restrictSet (f ⬝ₘ ξ) β₀) := by
      have h3 : Def3 M (fun ξ y r => r ∈ₘ y ↔ r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β₀) := by
        have hr : Def3 M (fun ξ _ r => r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β₀) := by
          have h4 : Definable M (fun xs : Fin 4 → M => (f ⬝ₘ xs 0) = xs 3 ∧ xs 2 ∈ₘ xs 3 ∧ fstM (xs 2) ∈ₘ β₀) :=
            ((DefFn2.fix_left defFn2_appM f).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              ((Definable.mem 2 3).and ((Def1.comp_fn defFn1_fstM (Def1.mem_const β₀)).reindex (fun _ : Fin 1 => 2)))
          exact (Definable.ex h4).iff_of_equiv fun xs =>
            ⟨fun ⟨v, h1, h2, h3⟩ => by have h1' : (f ⬝ₘ xs 0) = v := h1; exact ⟨h1' ▸ h2, h3⟩,
             fun ⟨h2, h3⟩ => ⟨f ⬝ₘ xs 0, rfl, h2, h3⟩⟩
        exact (Def3.of_def2_12 Def2.mem.swap).iff hr
      exact (Def2.all_of_def3 h3).iff_of_equiv fun ξ y =>
        ⟨fun hy => extM fun r => mem_restrictSet.trans (hy r).symm, fun heq r => by rw [← heq]; exact mem_restrictSet⟩
    have c2 : Def2 M (fun ξ pb => pleIter pb (restrictSet (f ⬝ₘ ξ) β₀)) := by
      have h3 : Definable M (fun xs : Fin 3 → M => restrictSet (f ⬝ₘ xs 0) β₀ = xs 2 ∧ pleIter (xs 1) (xs 2)) :=
        (hrest_β₀.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2))
      exact (Definable.ex h3).iff_of_equiv fun xs =>
        ⟨fun ⟨v, h1, h2⟩ => by have h1' : restrictSet (f ⬝ₘ xs 0) β₀ = v := h1; dsimp only; rw [h1']; exact h2,
         fun h' => ⟨restrictSet (f ⬝ₘ xs 0) β₀, rfl, h'⟩⟩
    have c3 : Def2 M (fun ξ pb => ∃ σ : M, IsFuncM σ (Wseq ⬝ₘ ξ) w₀ ∧
        (∀ a b : M, a ∈ₘ (Wseq ⬝ₘ ξ) → b ∈ₘ (Wseq ⬝ₘ ξ) → a ∈ₘ b → (σ ⬝ₘ a) ∈ₘ (σ ⬝ₘ b)) ∧
        (∀ y : M, y ∈ₘ w₀ → ∃ a : M, a ∈ₘ (Wseq ⬝ₘ ξ) ∧ (σ ⬝ₘ a) = y) ∧
        ∀ s : M, s ∈ₘ subLe2M (Wseq ⬝ₘ ξ) →
          let t := imageM s (DefFn2.fix_left defFn2_appM σ)
          restrictSet pb (N ⬝ₘ t) = pushCond (h ⬝ₘ opairM s t) (restrictSet (restrictSet (f ⬝ₘ ξ) β) (N ⬝ₘ s))) := by
      -- Introduce `w := Wseq ⬝ₘ ξ` and `p' := restrictSet (f ⬝ₘ ξ) β` as bound variables!
      -- 0=ξ, 1=pb, 2=σ, 3=w, 4=p'
      have hrest_β : DefFn1 M (fun ξ => restrictSet (f ⬝ₘ ξ) β) := by
        have h3 : Def3 M (fun ξ y r => r ∈ₘ y ↔ r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β) := by
          have hr : Def3 M (fun ξ _ r => r ∈ₘ (f ⬝ₘ ξ) ∧ fstM r ∈ₘ β) := by
            have h4 : Definable M (fun xs : Fin 4 → M => (f ⬝ₘ xs 0) = xs 3 ∧ xs 2 ∈ₘ xs 3 ∧ fstM (xs 2) ∈ₘ β) :=
              ((DefFn2.fix_left defFn2_appM f).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
                ((Definable.mem 2 3).and ((Def1.comp_fn defFn1_fstM (Def1.mem_const β)).reindex (fun _ : Fin 1 => 2)))
            exact (Definable.ex h4).iff_of_equiv fun xs =>
              ⟨fun ⟨v, h1, h2, h3⟩ => by have h1' : (f ⬝ₘ xs 0) = v := h1; exact ⟨h1' ▸ h2, h3⟩,
               fun ⟨h2, h3⟩ => ⟨f ⬝ₘ xs 0, rfl, h2, h3⟩⟩
          exact (Def3.of_def2_12 Def2.mem.swap).iff hr
        exact (Def2.all_of_def3 h3).iff_of_equiv fun ξ y =>
          ⟨fun hy => extM fun r => mem_restrictSet.trans (hy r).symm, fun heq r => by rw [← heq]; exact mem_restrictSet⟩
      have hfn : Definable M (fun xs : Fin 5 → M => IsFuncM (xs 2) (xs 3) w₀) :=
        (Def2.of_def3_third w₀ def3_isFuncM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)
      have hinc : Definable M (fun xs : Fin 5 → M => ∀ a b : M, a ∈ₘ xs 3 → b ∈ₘ xs 3 → a ∈ₘ b → (xs 2 ⬝ₘ a) ∈ₘ (xs 2 ⬝ₘ b)) := by
        have h9 : Definable M (fun ys : Fin 9 → M => (ys 2 ⬝ₘ ys 5) = ys 7 ∧ (ys 2 ⬝ₘ ys 6) = ys 8 ∧ ys 7 ∈ₘ ys 8) :=
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 8)).and (Definable.mem 7 8))
        have hex := (Definable.ex (Definable.ex h9)).iff_of_equiv (Q := fun ys : Fin 7 → M => (ys 2 ⬝ₘ ys 5) ∈ₘ (ys 2 ⬝ₘ ys 6)) fun ys =>
          ⟨fun ⟨u, v, h1, h2, h3⟩ => by have h1' : (ys 2 ⬝ₘ ys 5) = u := h1; have h2' : (ys 2 ⬝ₘ ys 6) = v := h2; rw [h1', h2']; exact h3,
           fun h' => ⟨ys 2 ⬝ₘ ys 5, ys 2 ⬝ₘ ys 6, rfl, rfl, h'⟩⟩
        exact Definable.all (Definable.all ((Definable.mem 5 3).imp ((Definable.mem 6 3).imp ((Definable.mem 5 6).imp hex))))
      have hsurj : Definable M (fun xs : Fin 5 → M => ∀ y : M, y ∈ₘ w₀ → ∃ a : M, a ∈ₘ xs 3 ∧ (xs 2 ⬝ₘ a) = y) :=
        Definable.all (((Def1.mem_const w₀).reindex (fun _ : Fin 1 => 5)).imp
          (Definable.ex ((Definable.mem 6 3).and (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 5)))))
      have hall_s : Definable M (fun xs : Fin 5 → M => ∀ s : M, s ∈ₘ subLe2M (xs 3) →
          let t := imageM s (DefFn2.fix_left defFn2_appM (xs 2))
          restrictSet (xs 1) (N ⬝ₘ t) = pushCond (h ⬝ₘ opairM s t) (restrictSet (xs 4) (N ⬝ₘ s))) := by
        -- 5=s, 6=t, 7=Ns, 8=Nt, 9=opair s t, 10=h ⬝ₘ 9
        have hsubLe : Definable M (fun ys : Fin 6 → M => ys 5 ∈ₘ subLe2M (ys 3)) := by
          have c1 : Definable M (fun ys : Fin 6 → M => ys 5 = emptyM M) := (Def1.eq_const (emptyM M)).reindex (fun _ : Fin 1 => 5)
          have c2 : Definable M (fun ys : Fin 6 → M => ∃ a : M, a ∈ₘ ys 3 ∧ ys 5 = singM a) :=
            Definable.ex ((Definable.mem 6 3).and ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5)).iff_of_equiv fun _ => eq_comm))
          have c3 : Definable M (fun ys : Fin 6 → M => ∃ a b : M, a ∈ₘ ys 3 ∧ b ∈ₘ ys 3 ∧ ys 5 = pairM a b) :=
            Definable.ex (Definable.ex ((Definable.mem 6 3).and ((Definable.mem 7 3).and
              ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 5)).iff_of_equiv fun _ => eq_comm))))
          exact (c1.or (c2.or c3)).iff_of_equiv fun ys => by
            rw [mem_subLe2M]
            constructor
            · rintro (h1 | h2 | ⟨a, b, ha, hb, h3⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨a, ha, b, hb, h3⟩)
            · rintro (h1 | h2 | ⟨a, ha, b, hb, h3⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨a, b, ha, hb, h3⟩)
        have heq_cond : Definable M (fun ys : Fin 6 → M =>
            let t := imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2))
            restrictSet (ys 1) (N ⬝ₘ t) = pushCond (h ⬝ₘ opairM (ys 5) t) (restrictSet (ys 4) (N ⬝ₘ ys 5))) := by
          -- Express `t = imageM s σ` and `∀ r, r ∈ restrictSet pb Nt ↔ r ∈ pushCond hf (restrictSet p' Ns)`!
          have ht_eq : Definable M (fun zs : Fin 11 → M => ∀ y : M, y ∈ₘ zs 6 ↔ ∃ a : M, a ∈ₘ zs 5 ∧ (zs 2 ⬝ₘ a) = y) :=
            Definable.all ((Definable.mem 11 6).iff (Definable.ex ((Definable.mem 12 5).and
              (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 12 | ⟨2, _⟩ => 11)))))
          have hmem_eq : Definable M (fun zs : Fin 11 → M => ∀ r : M, (r ∈ₘ zs 1 ∧ fstM r ∈ₘ zs 8) ↔
              ∃ q : M, q ∈ₘ zs 4 ∧ fstM q ∈ₘ zs 7 ∧ opairM (zs 10 ⬝ₘ fstM q) (sndM q) = r) := by
            -- 11=r
            have hl : Definable M (fun ws : Fin 12 → M => ws 11 ∈ₘ ws 1 ∧ fstM (ws 11) ∈ₘ ws 8) := by
              have h13 : Definable M (fun us : Fin 13 → M => fstM (us 11) = us 12 ∧ us 12 ∈ₘ us 8) :=
                (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 12)).and (Definable.mem 12 8)
              exact (Definable.mem 11 1).and ((Definable.ex h13).iff_of_equiv fun ws => ⟨fun ⟨a, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨fstM (ws 11), rfl, h'⟩⟩)
            have hr : Definable M (fun ws : Fin 12 → M => ∃ q : M, q ∈ₘ ws 4 ∧ fstM q ∈ₘ ws 7 ∧ opairM (ws 10 ⬝ₘ fstM q) (sndM q) = ws 11) := by
              -- 12=q, 13=fst q, 14=10⬝13, 15=snd q
              have h16 : Definable M (fun us : Fin 16 → M =>
                  us 12 ∈ₘ us 4 ∧ fstM (us 12) = us 13 ∧ us 13 ∈ₘ us 7 ∧ (us 10 ⬝ₘ us 13) = us 14 ∧
                  sndM (us 12) = us 15 ∧ opairM (us 14) (us 15) = us 11) :=
                (Definable.mem 12 4).and
                  ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 13)).and
                    ((Definable.mem 13 7).and
                      ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 14)).and
                        ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 15)).and
                          (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 14 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 11))))))
              exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h16)))).iff_of_equiv fun ws =>
                ⟨fun ⟨q, fq, hfq, sq, h1, h2, h3, h4, h5, h6⟩ => by
                   have h2' : fstM q = fq := h2; have h4' : (ws 10 ⬝ₘ fq) = hfq := h4; have h5' : sndM q = sq := h5
                   exact ⟨q, h1, h2' ▸ h3, by rw [h2', h4', h5']; exact h6⟩,
                 fun ⟨q, h1, h3, h6⟩ => ⟨q, fstM q, ws 10 ⬝ₘ fstM q, sndM q, h1, rfl, h3, rfl, rfl, h6⟩⟩
            exact Definable.all (hl.iff hr)
          have h11 : Definable M (fun zs : Fin 11 → M =>
              (∀ y : M, y ∈ₘ zs 6 ↔ ∃ a : M, a ∈ₘ zs 5 ∧ (zs 2 ⬝ₘ a) = y) ∧
              (N ⬝ₘ zs 5) = zs 7 ∧ (N ⬝ₘ zs 6) = zs 8 ∧ opairM (zs 5) (zs 6) = zs 9 ∧ (h ⬝ₘ zs 9) = zs 10 ∧
              (∀ r : M, (r ∈ₘ zs 1 ∧ fstM r ∈ₘ zs 8) ↔ ∃ q : M, q ∈ₘ zs 4 ∧ fstM q ∈ₘ zs 7 ∧ opairM (zs 10 ⬝ₘ fstM q) (sndM q) = r)) :=
            ht_eq.and
              (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7)).and
                (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 8)).and
                  ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 9)).and
                    (((DefFn2.fix_left defFn2_appM h).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 10)).and hmem_eq))))
          exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h11))))).iff_of_equiv fun ys => by
            constructor
            · rintro ⟨t, Ns, Nt, st, hf', ht, hNs, hNt, hst, hhf, hmeq⟩
              have ht' : t = imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2)) := extM fun y => (ht y).trans (mem_imageM _).symm
              have hNs' : (N ⬝ₘ ys 5) = Ns := hNs; have hNt' : (N ⬝ₘ t) = Nt := hNt
              have hst' : opairM (ys 5) t = st := hst; have hhf' : (h ⬝ₘ st) = hf' := hhf
              dsimp only; rw [← ht']; apply extM; intro r
              have hmeq' : (r ∈ₘ ys 1 ∧ fstM r ∈ₘ Nt) ↔
                  ∃ q : M, q ∈ₘ ys 4 ∧ fstM q ∈ₘ Ns ∧ opairM (hf' ⬝ₘ fstM q) (sndM q) = r := hmeq r
              rw [mem_restrictSet, mem_pushCond, hNt', hmeq']
              exact ⟨fun ⟨q, h1, h2, h3⟩ => ⟨q, mem_restrictSet.mpr ⟨h1, hNs' ▸ h2⟩, by rw [hst', hhf']; exact h3⟩,
                     fun ⟨q, hq, h3⟩ => ⟨q, (mem_restrictSet.mp hq).1, hNs'.symm ▸ (mem_restrictSet.mp hq).2, by rw [← hhf', ← hst']; exact h3⟩⟩
            · intro heq
              refine ⟨imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2)), N ⬝ₘ ys 5,
                N ⬝ₘ imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2)), opairM (ys 5) (imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2))),
                h ⬝ₘ opairM (ys 5) (imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2))),
                fun y => mem_imageM (DefFn2.fix_left defFn2_appM (ys 2)), rfl, rfl, rfl, rfl, fun r => ?_⟩
              have h1 : r ∈ₘ restrictSet (ys 1) (N ⬝ₘ imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2))) ↔
                  r ∈ₘ pushCond (h ⬝ₘ opairM (ys 5) (imageM (ys 5) (DefFn2.fix_left defFn2_appM (ys 2)))) (restrictSet (ys 4) (N ⬝ₘ ys 5)) := by rw [heq]
              rw [mem_restrictSet, mem_pushCond] at h1
              exact h1.trans ⟨fun ⟨q, hq, h3⟩ => ⟨q, (mem_restrictSet.mp hq).1, (mem_restrictSet.mp hq).2, h3⟩,
                              fun ⟨q, h1', h2', h3⟩ => ⟨q, mem_restrictSet.mpr ⟨h1', h2'⟩, h3⟩⟩
        exact Definable.all (hsubLe.imp heq_cond)
      have h5 : Definable M (fun xs : Fin 5 → M =>
          (Wseq ⬝ₘ xs 0) = xs 3 ∧ restrictSet (f ⬝ₘ xs 0) β = xs 4 ∧
          IsFuncM (xs 2) (xs 3) w₀ ∧ (∀ a b : M, a ∈ₘ xs 3 → b ∈ₘ xs 3 → a ∈ₘ b → (xs 2 ⬝ₘ a) ∈ₘ (xs 2 ⬝ₘ b)) ∧
          (∀ y : M, y ∈ₘ w₀ → ∃ a : M, a ∈ₘ xs 3 ∧ (xs 2 ⬝ₘ a) = y) ∧
          (∀ s : M, s ∈ₘ subLe2M (xs 3) →
            let t := imageM s (DefFn2.fix_left defFn2_appM (xs 2))
            restrictSet (xs 1) (N ⬝ₘ t) = pushCond (h ⬝ₘ opairM s t) (restrictSet (xs 4) (N ⬝ₘ s)))) :=
        ((DefFn2.fix_left defFn2_appM Wseq).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          ((hrest_β.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            (hfn.and (hinc.and (hsurj.and hall_s))))
      exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs =>
        ⟨fun ⟨σ, w, p', h1, h2, h3, h4, h5, h6⟩ => by
           have h1' : (Wseq ⬝ₘ xs 0) = w := h1; have h2' : restrictSet (f ⬝ₘ xs 0) β = p' := h2
           exact ⟨σ, h1'.symm ▸ h3, h1'.symm ▸ h4, h1'.symm ▸ h5, h1'.symm ▸ h2'.symm ▸ h6⟩,
         fun ⟨σ, h3, h4, h5, h6⟩ => ⟨σ, Wseq ⬝ₘ xs 0, restrictSet (f ⬝ₘ xs 0) β, rfl, rfl, h3, h4, h5, h6⟩⟩
    exact c1.and (c2.and c3)
  let PBset : M → M := fun ξ => sepM (iterPseq Q ⬝ₘ β₁) (Def1.of_def2_left ξ hIsPB_def)
  have hPBset_def : DefFn1 M PBset := by
    have h3 : Def3 M (fun ξ y pb => pb ∈ₘ y ↔ pb ∈ₘ (iterPseq Q ⬝ₘ β₁) ∧ IsPB ξ pb) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const (iterPseq Q ⬝ₘ β₁))).and (Def3.of_def2_02 hIsPB_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun ξ y =>
      ⟨fun hy => extM fun pb => (mem_sepM _).trans (hy pb).symm, fun heq pb => by rw [← heq]; exact mem_sepM _⟩
  have hPB_ne : ∀ A : M, A ∈ₘ imageM S₅ hPBset_def → ∃ pb : M, pb ∈ₘ A := fun A hA => by
    rcases (mem_imageM hPBset_def).mp hA with ⟨ξ, hξ, rfl⟩
    obtain ⟨pb, hpbP, hpb_bot, hpb_sp⟩ := hpb_exists ξ hξ
    have hw := appM_mem hWseq_fn (hS₅_unb.1 ξ hξ)
    have hσ := ordIsoFin_fixes_init hw hw₀ (hwstar_sub_all ξ (hS₃_sub₂' ξ (hS₅_sub₃ ξ hξ)))
      (hwstar_sub_all ξ₀ (hS₃_sub₂' ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)))
      (hinit_all ξ (hS₃_sub₂' ξ (hS₅_sub₃ ξ hξ))) (hinit_all ξ₀ (hS₃_sub₂' ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)))
      ((hS₃_card ξ (hS₅_sub₃ ξ hξ)).trans (hS₃_card ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)).symm)
    exact ⟨pb, (mem_sepM _).mpr ⟨hpbP, hpbP, hpb_bot, _, hσ.1.1.1, hσ.2.1, hσ.1.2, hpb_sp⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hPB_ne
  let pbFn : M → M := fun ξ => ch ⬝ₘ PBset ξ
  have hpbFn_def : DefFn1 M pbFn := DefFn1.comp hPBset_def (DefFn2.fix_left defFn2_appM ch)
  have hpbFn_ran : ∀ ξ : M, ξ ∈ₘ S₅ → pbFn ξ ∈ₘ (iterPseq Q ⬝ₘ β₁) := fun ξ hξ =>
    ((mem_sepM _).mp (hch_mem _ ((mem_imageM hPBset_def).mpr ⟨ξ, hξ, rfl⟩))).1
  have hpbFn_spec : ∀ ξ : M, ξ ∈ₘ S₅ → IsPB ξ (pbFn ξ) := fun ξ hξ =>
    ((mem_sepM _).mp (hch_mem _ ((mem_imageM hPBset_def).mpr ⟨ξ, hξ, rfl⟩))).2
  -- Step 6: Apply IH (`P_{β₁}` is ccc!) to `pbFn` on `S₅`, obtain `ξ₁ < ξ₂` and `q ∈ P_{β₁}`, and call `sb_amalgamate_pair`!
  obtain ⟨ξ₁, ξ₂, h1S₅, h2S₅, h12, q, hqP, hq1, hq2⟩ :=
    unb_compat_of_ccc (ih β₁ hβ₁_lt hβ₁_s) hS₅_unb (isFuncM_mkFuncM hpbFn_def hpbFn_ran)
  rw [appM_mkFuncM hpbFn_def hpbFn_ran h1S₅] at hq1
  rw [appM_mkFuncM hpbFn_def hpbFn_ran h2S₅] at hq2
  have hq_pb1 : pleIter q (pbFn ξ₁) := ((ple_mkIterPoset_iff hQ hβ₁_s).mp hq1).2.2
  have hq_pb2 : pleIter q (pbFn ξ₂) := ((ple_mkIterPoset_iff hQ hβ₁_s).mp hq2).2.2
  have h1ω₁ := hS₅_unb.1 ξ₁ h1S₅; have h2ω₁ := hS₅_unb.1 ξ₂ h2S₅
  have hne12 : ξ₁ ≠ ξ₂ := fun he => mem_irreflM ξ₁ (he ▸ h12)
  have hpb1 := hpbFn_spec ξ₁ h1S₅
  have hpb2 := hpbFn_spec ξ₂ h2S₅
  -- Uniqueness of order-preserving bijection `σ` in `hpb1`/`hpb2` shows `σ = compM (ordCollapseM w₀) (invFuncM (ordCollapseM w) w) w`!
  have hσ_uniq : ∀ (w σ : M), w ∈ₘ finSubM ω₁ →
      IsFuncM σ w w₀ → (∀ a b : M, a ∈ₘ w → b ∈ₘ w → a ∈ₘ b → (σ ⬝ₘ a) ∈ₘ (σ ⬝ₘ b)) →
      (∀ y : M, y ∈ₘ w₀ → ∃ a : M, a ∈ₘ w ∧ (σ ⬝ₘ a) = y) →
      cardM w = cardM w₀ →
      σ = compM (ordCollapseM w₀) (invFuncM (ordCollapseM w) w) w := fun w σ hw hfn hinc hsurj hcw => by
    have hspw := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw).1 (mem_finSubM.mp hw).2
    have hsp0 := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw₀).1 (mem_finSubM.mp hw₀).2
    set τ := compM (ordCollapseM w₀) (invFuncM (ordCollapseM w) w) w
    have hτ_bij : IsBijM τ w w₀ := isBijM_compM (isBijM_invFuncM hspw.2.1) (hcw ▸ hsp0.2.1)
    have hτ_inc : ∀ a b : M, a ∈ₘ w → b ∈ₘ w → a ∈ₘ b → (τ ⬝ₘ a) ∈ₘ (τ ⬝ₘ b) := fun a b ha hb hab => by
      obtain ⟨i, hi, rfl⟩ := hspw.2.1.2 a ha; obtain ⟨j, hj, rfl⟩ := hspw.2.1.2 b hb
      rw [appM_compM (isBijM_invFuncM hspw.2.1).1.1 (hcw ▸ hsp0.2.1.1.1) ha,
          appM_compM (isBijM_invFuncM hspw.2.1).1.1 (hcw ▸ hsp0.2.1.1.1) hb,
          appM_invFuncM_left hspw.2.1 hi, appM_invFuncM_left hspw.2.1 hj]
      exact (hsp0.2.2 i j (hcw ▸ hi) (hcw ▸ hj)).mp ((hspw.2.2 i j hi hj).mpr hab)
    have hσ_inj : IsInjM σ w w₀ := ⟨hfn, fun a ha b hb heq => by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw).1 a ha))
        (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw).1 b hb)) with hl | h' | hg
      · exact (mem_irreflM _ (heq ▸ hinc a b ha hb hl)).elim
      · exact h'
      · exact (mem_irreflM _ (heq.symm ▸ hinc b a hb ha hg)).elim⟩
    apply func_extM hfn hτ_bij.1.1
    by_contra hne; push Not at hne
    have hD : Def1 M (fun x => x ∈ₘ w ∧ (σ ⬝ₘ x) ≠ (τ ⬝ₘ x)) :=
      (Def1.mem_const w).and
        (((Definable.ex ((DefFn2.fix_left defFn2_appM σ).and (DefFn2.fix_left defFn2_appM τ))).iff_of_equiv fun xs =>
          ⟨fun ⟨_v, h1, h2⟩ => h1.trans h2.symm, fun h' => ⟨σ ⬝ₘ xs 0, rfl, h'.symm⟩⟩).not)
    obtain ⟨x₀, _, ⟨hx₀, hx₀ne⟩, hmin⟩ := ord_least hD (by
      obtain ⟨x, hx, h'⟩ := hne; exact ⟨x, isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw).1 x hx), hx, h'⟩)
    rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₀).1 _ (appM_mem hfn hx₀)))
      (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₀).1 _ (appM_mem hτ_bij.1.1 hx₀))) with hl | he | hg
    · obtain ⟨x', hx', hx'eq⟩ := hτ_bij.2 (σ ⬝ₘ x₀) (appM_mem hfn hx₀)
      have hx'lt : x' ∈ₘ x₀ := by
        rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw).1 x' hx'))
          (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw).1 x₀ hx₀)) with h1 | h2 | h3
        · exact h1
        · exact (mem_irreflM _ (h2 ▸ hx'eq.symm ▸ hl)).elim
        · exact (mem_irreflM _ ((isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₀).1 _ (appM_mem hτ_bij.1.1 hx'))).1 _ (hτ_inc x₀ x' hx₀ hx' h3) _ (hx'eq.symm ▸ hl))).elim
      have heq' : (σ ⬝ₘ x') = (τ ⬝ₘ x') := by by_contra hn; exact hmin x' hx'lt ⟨hx', hn⟩
      exact mem_irreflM x₀ ((hσ_inj.2 x' hx' x₀ hx₀ (heq'.trans hx'eq)) ▸ hx'lt)
    · exact hx₀ne he
    · obtain ⟨x', hx', hx'eq⟩ := hsurj (τ ⬝ₘ x₀) (appM_mem hτ_bij.1.1 hx₀)
      have hx'lt : x' ∈ₘ x₀ := by
        rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw).1 x' hx'))
          (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw).1 x₀ hx₀)) with h1 | h2 | h3
        · exact h1
        · exact (mem_irreflM _ (h2 ▸ hx'eq.symm ▸ hg)).elim
        · exact (mem_irreflM _ ((isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₀).1 _ (appM_mem hfn hx'))).1 _ (hinc x₀ x' hx₀ hx' h3) _ (hx'eq.symm ▸ hg))).elim
      have heq' : (σ ⬝ₘ x') = (τ ⬝ₘ x') := by by_contra hn; exact hmin x' hx'lt ⟨hx', hn⟩
      exact mem_irreflM x₀ ((hτ_bij.1.2 x' hx' x₀ hx₀ (heq'.symm.trans hx'eq)) ▸ hx'lt)
  obtain ⟨σ₁, hσ1_fn, hσ1_inc, hσ1_surj, hpb1_sp⟩ := hpb1.2.2
  obtain ⟨σ₂, hσ2_fn, hσ2_inc, hσ2_surj, hpb2_sp⟩ := hpb2.2.2
  have hw₁ : (Wseq ⬝ₘ ξ₁) ∈ₘ finSubM ω₁ := appM_mem hWseq_fn h1ω₁
  have hw₂ : (Wseq ⬝ₘ ξ₂) ∈ₘ finSubM ω₁ := appM_mem hWseq_fn h2ω₁
  have hcw10 : cardM (Wseq ⬝ₘ ξ₁) = cardM w₀ := cardM_eq_iff.mpr ⟨σ₁, ⟨hσ1_fn, fun a ha b hb he => by
    rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 a ha))
      (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 b hb)) with hl | h' | hg
    · exact (mem_irreflM _ (he ▸ hσ1_inc a b ha hb hl)).elim
    · exact h'
    · exact (mem_irreflM _ (he.symm ▸ hσ1_inc b a hb ha hg)).elim⟩, hσ1_surj⟩
  have hcw20 : cardM (Wseq ⬝ₘ ξ₂) = cardM w₀ := cardM_eq_iff.mpr ⟨σ₂, ⟨hσ2_fn, fun a ha b hb he => by
    rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₂).1 a ha))
      (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₂).1 b hb)) with hl | h' | hg
    · exact (mem_irreflM _ (he ▸ hσ2_inc a b ha hb hl)).elim
    · exact h'
    · exact (mem_irreflM _ (he.symm ▸ hσ2_inc b a hb ha hg)).elim⟩, hσ2_surj⟩
  have hσ1_eq := hσ_uniq (Wseq ⬝ₘ ξ₁) σ₁ hw₁ hσ1_fn hσ1_inc hσ1_surj hcw10
  have hσ2_eq := hσ_uniq (Wseq ⬝ₘ ξ₂) σ₂ hw₂ hσ2_fn hσ2_inc hσ2_surj hcw20
  rw [hσ1_eq] at hpb1_sp; rw [hσ2_eq] at hpb2_sp
  have h10_ne : natToM M 1 ≠ emptyM M := fun h' =>
    notMem_emptyM (natToM M 0) (by have hm : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h'] at hm)
  have hdom_iff : β ∈ₘ domM (f ⬝ₘ ξ₁) ↔ β ∈ₘ domM (f ⬝ₘ ξ₂) := by
    have hb1 := ((mem_sepM _).mp (hS₃_sub₃b ξ₁ (hS₅_sub₃ ξ₁ h1S₅))).2
    have hb2 := ((mem_sepM _).mp (hS₃_sub₃b ξ₂ (hS₅_sub₃ ξ₂ h2S₅))).2
    rw [appM_mkFuncM hbit_def hbit_ran (hS₃_sub₃a ξ₁ (hS₅_sub₃ ξ₁ h1S₅))] at hb1
    rw [appM_mkFuncM hbit_def hbit_ran (hS₃_sub₃a ξ₂ (hS₅_sub₃ ξ₂ h2S₅))] at hb2
    have heq := hb1.trans hb2.symm
    dsimp only [bitFn] at heq
    by_cases h1 : β ∈ₘ domM (f ⬝ₘ ξ₁) <;> by_cases h2 : β ∈ₘ domM (f ⬝ₘ ξ₂) <;> simp [h1, h2] at heq ⊢
    · exact h10_ne heq
    · exact h10_ne heq.symm
  have hrt_eq : (((f ⬝ₘ ξ₁) ⬝ₘ β) ∩ₘ wstar) = (((f ⬝ₘ ξ₂) ⬝ₘ β) ∩ₘ wstar) := by
    have hr1 := ((mem_sepM _).mp (hS₃_sub₃c ξ₁ (hS₅_sub₃ ξ₁ h1S₅))).2
    have hr2 := ((mem_sepM _).mp (hS₃_sub₃c ξ₂ (hS₅_sub₃ ξ₂ h2S₅))).2
    rw [appM_mkFuncM hrt_def hrt_ran (hS₃_sub₃b ξ₁ (hS₅_sub₃ ξ₁ h1S₅))] at hr1
    rw [appM_mkFuncM hrt_def hrt_ran (hS₃_sub₃b ξ₂ (hS₅_sub₃ ξ₂ h2S₅))] at hr2
    exact hr1.trans hr2.symm
  have hidx_iff : ∀ k : M, k ∈ₘ cardM ((Wseq ⬝ₘ ξ₁) \ₘ wstar) →
      (ordCollapseM ((Wseq ⬝ₘ ξ₁) \ₘ wstar) ⬝ₘ k ∈ₘ ((f ⬝ₘ ξ₁) ⬝ₘ β) ↔
       ordCollapseM ((Wseq ⬝ₘ ξ₂) \ₘ wstar) ⬝ₘ k ∈ₘ ((f ⬝ₘ ξ₂) ⬝ₘ β)) := fun k hk => by
    have hc1 := hS₃_card ξ₁ (hS₅_sub₃ ξ₁ h1S₅)
    have hc2 := hS₃_card ξ₂ (hS₅_sub₃ ξ₂ h2S₅)
    have hk_a : k ∈ₘ astar := hc1 ▸ hk
    have hi1 := ((mem_sepM _).mp (hS₅_sub₃ ξ₁ h1S₅)).2
    have hi2 := ((mem_sepM _).mp (hS₅_sub₃ ξ₂ h2S₅)).2
    rw [appM_mkFuncM hidx_def hidx_ran (hS₃_sub₃c ξ₁ (hS₅_sub₃ ξ₁ h1S₅))] at hi1
    rw [appM_mkFuncM hidx_def hidx_ran (hS₃_sub₃c ξ₂ (hS₅_sub₃ ξ₂ h2S₅))] at hi2
    have hmem_iff : ∀ ξ : M, ξ ∈ₘ S₅ →
        (k ∈ₘ idxFn ξ ↔ ordCollapseM ((Wseq ⬝ₘ ξ) \ₘ wstar) ⬝ₘ k ∈ₘ ((f ⬝ₘ ξ) ⬝ₘ β)) := fun ξ hξ => by
      have hc := hS₃_card ξ (hS₅_sub₃ ξ hξ)
      have hw := appM_mem hWseq_fn (hS₅_unb.1 ξ hξ)
      have hd_fin : ((Wseq ⬝ₘ ξ) \ₘ wstar) ∈ₘ finSubM ω₁ := mem_finSubM.mpr
        ⟨fun z hz => (mem_finSubM.mp hw).1 z (mem_sdiffM.mp hz).1,
         isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hw).2⟩
      obtain ⟨hoc_inc, hoc_ran⟩ := ordCollapseM_mem_incTuplesM hω₁_ord hd_fin
      rw [hc] at hoc_inc
      dsimp only [idxFn]; rw [mem_sepM]
      constructor
      · rintro ⟨_, _, t, ht_inc, ht_ran, htk⟩
        have hteq : t = ordCollapseM ((Wseq ⬝ₘ ξ) \ₘ wstar) := by
          rw [← ht_ran]; exact (ordCollapseM_ranM_incTuplesM hω₁_ord (subM_refl ω₁) ha_ω ht_inc).1.symm
        exact hteq ▸ htk
      · intro htk
        exact ⟨hk_a, hk_a, ordCollapseM ((Wseq ⬝ₘ ξ) \ₘ wstar), hoc_inc, hoc_ran, htk⟩
    rw [← hmem_iff ξ₁ h1S₅, ← hmem_iff ξ₂ h2S₅, hi1, hi2]
  have hsep12 : ∀ a b : M, a ∈ₘ (Wseq ⬝ₘ ξ₁) → b ∈ₘ ((Wseq ⬝ₘ ξ₂) \ₘ wstar) → a ∈ₘ b := fun a b ha hb => by
    have hinc := hinc₂ ξ₁ ξ₂ (hS₃_sub₂ ξ₁ (hS₅_sub₃ ξ₁ h1S₅)) (hS₃_sub₂ ξ₂ (hS₅_sub₃ ξ₂ h2S₅)) h12 b
    rw [appM_restrict hWseq_fn hS₁_unb.1 (hS₃_sub₁ ξ₁ (hS₅_sub₃ ξ₁ h1S₅)),
        appM_restrict hWseq_fn hS₁_unb.1 (hS₃_sub₁ ξ₂ (hS₅_sub₃ ξ₂ h2S₅))] at hinc
    exact (hinc hb).2 a ha
  have hdisj_out : ∀ γ : M, γ ∈ₘ domM (restrictSet (f ⬝ₘ ξ₁) β) → γ ∈ₘ domM (restrictSet (f ⬝ₘ ξ₂) β) →
      ¬ (γ ∈ₘ Mset N (Wseq ⬝ₘ ξ₁)) → ¬ (γ ∈ₘ Mset N (Wseq ⬝ₘ ξ₂)) → γ ∈ₘ β₀ := fun γ h1 h2 hn1 hn2 => by
    have hpf1 := ((hQ.2.2.2.2.2 (succOrdM β) hsβ _).mp (appM_mem hf h1ω₁)).1
    have hpf2 := ((hQ.2.2.2.2.2 (succOrdM β) hsβ _).mp (appM_mem hf h2ω₁)).1
    rw [domM_restrictSet hpf1] at h1; rw [domM_restrictSet hpf2] at h2
    have hd_eq := hds₄ ξ₁ ξ₂ (hS₅_sub₄ ξ₁ h1S₅) (hS₅_sub₄ ξ₂ h2S₅) hne12
    rw [appM_mkFuncM houtDom_def houtDom_ran (hS₅_sub₃ ξ₁ h1S₅),
        appM_mkFuncM houtDom_def houtDom_ran (hS₅_sub₃ ξ₂ h2S₅)] at hd_eq
    have hin : γ ∈ₘ dstar := hd_eq ▸ mem_interM.mpr ⟨mem_sdiffM.mpr ⟨h1, hn1⟩, mem_sdiffM.mpr ⟨h2, hn2⟩⟩
    exact hdstar_sub_β₀ γ hin
  refine ⟨ξ₁, ξ₂, h1ω₁, h2ω₁, hne12, sb_amalgamate_pair hQ hβ hβ_s hsβ he1 hβ₀_lt hβ₁_lt hβ₀_sub_β₁
    (appM_mem hf h1ω₁) (appM_mem hf h2ω₁) hw₁ hw₂ hw₀
    (hwstar_sub_all ξ₁ (hS₃_sub₂' ξ₁ (hS₅_sub₃ ξ₁ h1S₅))) (hwstar_sub_all ξ₂ (hS₃_sub₂' ξ₂ (hS₅_sub₃ ξ₂ h2S₅)))
    (hwstar_sub_all ξ₀ (hS₃_sub₂' ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)))
    (hinit_all ξ₁ (hS₃_sub₂' ξ₁ (hS₅_sub₃ ξ₁ h1S₅))) (hinit_all ξ₂ (hS₃_sub₂' ξ₂ (hS₅_sub₃ ξ₂ h2S₅)))
    (hinit_all ξ₀ (hS₃_sub₂' ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)))
    hsep12
    ((hS₃_card ξ₁ (hS₅_sub₃ ξ₁ h1S₅)).trans (hS₃_card ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)).symm)
    ((hS₃_card ξ₂ (hS₅_sub₃ ξ₂ h2S₅)).trans (hS₃_card ξ₀ (hS₅_sub₃ ξ₀ hξ₀_S₅)).symm)
    rfl rfl
    (fun γ h1 h2 => hM_β₀_all ξ₁ γ h1S₅ h1 h2) (fun γ h1 h2 => hM_β₀_all ξ₂ γ h2S₅ h1 h2)
    (fun γ h1 h2 => hM_β₀_all ξ₀ γ hξ₀_S₅ h1 h2) hM0_sub_β₁
    (fun γ hγ => (hWseq_app ξ₁ h1ω₁).symm ▸ (sbSupp_spec hQ hβ hsβ he1 (appM_mem hf h1ω₁)).2.2 γ hγ)
    (fun γ hγ => (hWseq_app ξ₂ h2ω₁).symm ▸ (sbSupp_spec hQ hβ hsβ he1 (appM_mem hf h2ω₁)).2.2 γ hγ)
    hdisj_out
    (fun h' => (hWseq_app ξ₁ h1ω₁).symm ▸ (sbSupp_spec hQ hβ hsβ he1 (appM_mem hf h1ω₁)).2.1 h')
    (fun h' => (hWseq_app ξ₂ h2ω₁).symm ▸ (sbSupp_spec hQ hβ hsβ he1 (appM_mem hf h2ω₁)).2.1 h')
    hdom_iff (fun _ => hrt_eq) (fun _ => hidx_iff)
    (iter_sub_mono hQ hβ₁_s hβ_s hβ₁_sub_β hpb1.1) (iter_sub_mono hQ hβ₁_s hβ_s hβ₁_sub_β hpb2.1)
    hMws_sub_β₀
    (fun b hb => (mem_unionM.mp hb).elim (hθ_above_all ξ₁ b h1S₅) (hθ_above_all ξ₂ b h2S₅))
    hpb1_sp hpb2_sp hqP hq_pb1 hq_pb2
    (pleIter_trans hq_pb1 hpb1.2.1) (pleIter_trans hq_pb2 hpb2.2.1)⟩

/-! ### 3. Master Theorem: Every Shelah (1988) Iteration Satisfies `ω₁`-cc (`shelahIter_ccc`) -/

/-- **`[Sh88]` Fact 2.5 (Master CCC Theorem)**: for any valid Shelah (1988) §2 iteration
`IsShelahIterM α Q` and any stage `j ≤ α`, `mkIterPoset hQ hj` satisfies the `ω₁`-chain condition. -/
theorem shelahIter_ccc {α Q : M} (hQ : IsShelahIterM α Q) :
    ∀ j : M, ∀ hj : j ∈ₘ succOrdM α, IsKappaCCM (mkIterPoset hQ hj) (succCardM (omegaM M)) := by
  set ω₁ := succCardM (omegaM M)
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 (omegaM M) hω₁_spec.2.2.1⟩
  -- Express `IsKappaCCM (mkIterPoset hQ hj) ω₁` as a `Def1 M` predicate in `j` for `ord_ind`!
  let CCCAt : M → Prop := fun j => j ∈ₘ succOrdM α →
    ∀ A : M, A ⊆ₘ (iterPseq Q ⬝ₘ j) →
      (∀ p q : M, p ∈ₘ A → q ∈ₘ A → p ≠ q → ¬ ∃ r : M, r ∈ₘ (iterPseq Q ⬝ₘ j) ∧ pleIter r p ∧ pleIter r q) →
      cardM A ∈ₘ ω₁
  have hCCCAt_def : Def1 M CCCAt := by
    -- 0=j, 1=A, 2=P_j
    have hbody : Definable M (fun xs : Fin 3 → M =>
        xs 1 ⊆ₘ xs 2 →
        (∀ p q : M, p ∈ₘ xs 1 → q ∈ₘ xs 1 → p ≠ q → ¬ ∃ r : M, r ∈ₘ xs 2 ∧ pleIter r p ∧ pleIter r q) →
        cardM (xs 1) ∈ₘ ω₁) := by
      have hcomp : Definable M (fun ys : Fin 5 → M => ∃ r : M, r ∈ₘ ys 2 ∧ pleIter r (ys 3) ∧ pleIter r (ys 4)) :=
        Definable.ex ((Definable.mem 5 2).and
          ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3)).and
            (def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 4))))
      have hac : Definable M (fun xs : Fin 3 → M =>
          ∀ p q : M, p ∈ₘ xs 1 → q ∈ₘ xs 1 → p ≠ q → ¬ ∃ r : M, r ∈ₘ xs 2 ∧ pleIter r p ∧ pleIter r q) :=
        Definable.all (Definable.all ((Definable.mem 3 1).imp ((Definable.mem 4 1).imp ((Definable.eq 3 4).not.imp hcomp.not))))
      have hcard : Definable M (fun xs : Fin 3 → M => cardM (xs 1) ∈ₘ ω₁) :=
        (Def1.comp_fn defFn1_cardM (Def1.mem_const ω₁)).reindex (fun _ : Fin 1 => 1)
      exact (def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).imp (hac.imp hcard)
    have hex : Definable M (fun xs : Fin 2 → M =>
        xs 1 ⊆ₘ (iterPseq Q ⬝ₘ xs 0) →
        (∀ p q : M, p ∈ₘ xs 1 → q ∈ₘ xs 1 → p ≠ q → ¬ ∃ r : M, r ∈ₘ (iterPseq Q ⬝ₘ xs 0) ∧ pleIter r p ∧ pleIter r q) →
        cardM (xs 1) ∈ₘ ω₁) :=
      (Definable.ex (((DefFn2.fix_left defFn2_appM (iterPseq Q)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and hbody)).iff_of_equiv fun xs =>
        ⟨fun ⟨P, hP, hb⟩ => by have hP' : (iterPseq Q ⬝ₘ xs 0) = P := hP; rw [hP']; exact hb,
         fun hb => ⟨iterPseq Q ⬝ₘ xs 0, rfl, hb⟩⟩
    exact (Def1.mem_const (succOrdM α)).imp (Definable.all hex)
  have hCCCAt_iff : ∀ j : M, ∀ hj : j ∈ₘ succOrdM α, CCCAt j ↔ IsKappaCCM (mkIterPoset hQ hj) ω₁ := fun j hj => by
    constructor
    · intro hC
      refine ⟨hω₁_inf, fun A hA => ?_⟩
      have hlt : cardM A ∈ₘ ω₁ := hC hj A hA.1 fun p q hp hq hne ⟨r, hrP, hrp, hrq⟩ =>
        hA.2 p q hp hq hne ⟨r, hrP, (ple_mkIterPoset_iff hQ hj).mpr ⟨hrP, hA.1 p hp, hrp⟩,
          (ple_mkIterPoset_iff hQ hj).mpr ⟨hrP, hA.1 q hq, hrq⟩⟩
      exact cardM_lt_iff.mp (by rw [cardM_eq_self hω₁_spec.1]; exact hlt)
    · intro hcc _ A hAsub hAac
      have hlt := hcc.2 A ⟨hAsub, fun p q hp hq hne ⟨r, hrP, hrp, hrq⟩ =>
        hAac p q hp hq hne ⟨r, hrP, ((ple_mkIterPoset_iff hQ hj).mp hrp).2.2, ((ple_mkIterPoset_iff hQ hj).mp hrq).2.2⟩⟩
      have h1 := cardM_lt_iff.mpr hlt
      rwa [cardM_eq_self hω₁_spec.1] at h1
  have hall : ∀ j : M, IsOrdinalM j → CCCAt j := ord_ind hCCCAt_def fun j hj_ord ih => by
    intro hj
    refine ((hCCCAt_iff j hj).mpr ?_) hj
    rcases ord_cases hj_ord with rfl | ⟨β, hβ_ord, rfl⟩ | hj_lim
    · exact ccc_step_zero hQ hj
    · have hβ_α : β ∈ₘ α := by
        rcases mem_succOrdM.mp hj with heq | hlt
        · exact heq ▸ mem_succOrdM.mpr (Or.inl rfl)
        · exact hQ.1.1 (succOrdM β) hlt β (mem_succOrdM.mpr (Or.inl rfl))
      have hβ_s : β ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr hβ_α)
      have he_mem : (iterEseq Q ⬝ₘ β) ∈ₘ natToM M 2 := appM_mem hQ.2.2.2.1 hβ_α
      rcases mem_succOrdM.mp he_mem with he1 | he0'
      · exact ccc_step_sb hQ hβ_α he1 hβ_s hj fun γ hγβ hγ_s =>
          (hCCCAt_iff γ hγ_s).mp (ih γ (mem_succOrdM.mpr (Or.inr hγβ)))
      · rcases mem_succOrdM.mp he0' with he0 | hno
        · exact ccc_step_cohen hQ hβ_α he0 hβ_s hj ((hCCCAt_iff β hβ_s).mp (ih β (mem_succOrdM.mpr (Or.inl rfl))))
        · exact (notMem_emptyM _ hno).elim
    · exact ccc_step_limit hQ hj hj_lim fun β hβj hβ_s => (hCCCAt_iff β hβ_s).mp (ih β hβj)
  exact fun j hj => (hCCCAt_iff j hj).mp (hall j (isOrdinalM_mem (isOrdinalM_succ hQ.1) hj))

end Shelah88

end Erdos474

