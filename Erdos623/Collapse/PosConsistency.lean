/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.PrikryDense

/-!
# Positive Consistency & Unrefutability of Erdős Problem #623 (`PosConsistency`)

Completes Direction 2 (Koepke 1984 / Komjáth 1988, assuming a measurable cardinal):

1. `prikry_levy_shiftedStarPropertyM`: inside a countable ground model `M ⊨ ZFC` with a
   measurable cardinal `κ`, Prikry forcing `ℙ₁ := prikryPoset hκ hωκ hU` followed by the
   Easton/Levy collapse product `ℙ₂ := levyProdPoset hκ_seq` yields a generic extension
   `M₂ ⊨ ZFC` satisfying `ShiftedStarPropertyM M₂`.
2. `prikry_levy_models_E623`: consequently `M₂ ⊨ E623_sentence`.
3. `erdos623_consistent_pos`: `Consistent (insert MC_sentence ZFC) → Consistent (insert E623_sentence ZFC)`.
4. `erdos623_not_refutable`: `Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ ∼ E623_sentence)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. `ShiftedStarPropertyM` in the Two-Step Prikry + Levy-Product Extension -/

/-- Helper: in `M₁ := ForcingExt ℙ₁ hG₁`, `prikrySeqM` satisfies `IsInaccSeqM`. -/
lemma prikrySeqM_isInaccSeqM [Countable M] {κ U : M} (hκ : IsInfCardinalM κ)
    (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U) {G₁ : Set M}
    (hG₁ : IsGenericFilter (prikryPoset hκ hωκ hU) G₁) :
    IsInaccSeqM (prikrySeqM hκ hωκ hU hG₁) := by
  have hst := prikrySeqM_strictInc hκ hωκ hU hG₁
  have hfn_ran : IsFuncM (prikrySeqM hκ hωκ hU hG₁) (omegaM (ForcingExt (prikryPoset hκ hωκ hU) hG₁))
      (ranM (prikrySeqM hκ hωκ hU hG₁)) := by
    refine ⟨fun p hp => ?_, fun i hi => ?_⟩
    · rcases mem_prodM.mp (hst.1.1 p hp) with ⟨i, hi, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hp⟩⟩
    · obtain ⟨y, _, hiy, hu⟩ := hst.1.2 i hi
      exact ⟨y, mem_ranM.mpr ⟨i, hiy⟩, hiy, hu⟩
  exact ⟨⟨hfn_ran, hst.2⟩, prikrySeqM_inacc hκ hωκ hU hG₁⟩

/-- **Main Direction 2 Model Theorem**: over any countable `M ⊨ ZFC` with measurable cardinal `κ`
and normal ultrafilter `U`, the two-step generic extension `M₂ := ForcingExt ℙ₂ hG₂` over
`M₁ := ForcingExt ℙ₁ hG₁` satisfies `ShiftedStarPropertyM M₂`! -/
theorem prikry_levy_shiftedStarPropertyM [Countable M] {κ U : M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    {G₁ : Set M} (hG₁ : IsGenericFilter (prikryPoset hκ hωκ hU) G₁)
    {G₂ : Set (ForcingExt (prikryPoset hκ hωκ hU) hG₁)}
    (hG₂ : IsGenericFilter (levyProdPoset (prikrySeqM_isInaccSeqM hκ hωκ hU hG₁)) G₂) :
    ShiftedStarPropertyM (ForcingExt (levyProdPoset (prikrySeqM_isInaccSeqM hκ hωκ hU hG₁)) hG₂) := by
  classical
  let ℙ₁ := prikryPoset hκ hωκ hU
  let M₁ := ForcingExt ℙ₁ hG₁
  have hκ_seq : IsInaccSeqM (prikrySeqM hκ hωκ hU hG₁) := prikrySeqM_isInaccSeqM hκ hωκ hU hG₁
  let κ_seq : M₁ := prikrySeqM hκ hωκ hU hG₁
  let ℙ₂ := levyProdPoset hκ_seq
  let M₂ := ForcingExt ℙ₂ hG₂
  have hκ_inacc : IsStronglyInaccessibleM κ := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  intro f hf
  -- Step 1: Pick a `ℙ₂`-name `fdot` for `f` and `p₀ ∈ G₂` forcing `funcFormula` on `fdot`!
  obtain ⟨⟨fdot, hfdot⟩, rfl⟩ : ∃ τ : PName ℙ₂, mkExt ℙ₂ hG₂ τ = f :=
    Quotient.inductionOn f fun τ => ⟨τ, rfl⟩
  have haw_eq : alephOmegaM M₂ = embedG ℙ₂ hG₂ (sUnionM (ranM κ_seq)) :=
    (levyProd_aleph_values hκ_seq hG₂).2
  have hfin_eq : finSubM (alephOmegaM M₂) = embedG ℙ₂ hG₂ (finSubM (sUnionM (ranM κ_seq))) := by
    rw [haw_eq]
    have hcl := levyProd_isOmega1Closed hκ_seq
    apply extM; intro x
    rw [mem_finSubM, mem_embedG_iff]
    constructor
    · rintro ⟨hxsub, hxfin⟩
      obtain ⟨g, hgbij⟩ := cardM_cardEq x
      have hcard_om : cardM x ∈ₘ omegaM M₂ := isFiniteM_iff_cardM_mem_omegaM.mp hxfin
      rw [← embedG_omegaM ℙ₂ hG₂] at hcard_om
      rcases (mem_embedG_iff ℙ₂ hG₂ _ (omegaM M₁)).mp hcard_om with ⟨n₀, hn₀, hcard_eq⟩
      have hω_inf : IsInfCardinalM (omegaM M₁) := ⟨omegaM_isCardinal, subM_refl _⟩
      have hn₀_lt_ω₁ : n₀ ∈ₘ succCardM (omegaM M₁) :=
        (succCardM_isRegular hω_inf).1.1.1.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 n₀ hn₀
      have hg_fn : IsFuncM g (embedG ℙ₂ hG₂ n₀) (embedG ℙ₂ hG₂ (sUnionM (ranM κ_seq))) :=
        isFuncM_cod_mono (hcard_eq ▸ hgbij.1.1) hxsub
      obtain ⟨g₀, hg₀_fn, hg_eq⟩ := kappaClosed_no_new_seq ℙ₂ hG₂ hcl (isOrdinalM_mem omegaM_isOrdinal hn₀) hn₀_lt_ω₁ hg_fn
      refine ⟨ranM g₀, mem_finSubM.mpr ⟨fun y hy => ?_, ?_⟩, ?_⟩
      · rcases mem_ranM.mp hy with ⟨j, hj⟩; exact (opairM_mem_prodM.mp (hg₀_fn.1 _ hj)).2
      · have hle : CardLeM (ranM g₀) n₀ :=
          cardLeM_imageM (DefFn2.fix_left defFn2_appM g₀) fun y => by
            rw [mem_ranM]
            exact ⟨fun ⟨j, hj⟩ => ⟨j, (opairM_mem_prodM.mp (hg₀_fn.1 _ hj)).1, appM_eq_of_mem hg₀_fn hj⟩,
                   fun ⟨j, hj, hjy⟩ => ⟨j, hjy ▸ opairM_appM_mem hg₀_fn hj⟩⟩
        have hc_le : cardM (ranM g₀) ⊆ₘ n₀ := by
          have := cardM_le_iff.mpr hle; rwa [cardM_eq_self (omegaM_mem_isCardinal hn₀)] at this
        exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
          rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn₀)).mp hc_le with h | h
          · exact omegaM_isOrdinal.1 n₀ hn₀ _ h
          · exact h ▸ hn₀)
      · apply extM; intro y
        rw [mem_embedG_iff]
        constructor
        · intro hyx
          obtain ⟨j, hj, hgj⟩ := hgbij.2 y hyx
          rw [hcard_eq] at hj
          rcases (mem_embedG_iff ℙ₂ hG₂ j n₀).mp hj with ⟨j₀, hj₀, rfl⟩
          refine ⟨g₀ ⬝ₘ j₀, mem_ranM.mpr ⟨j₀, opairM_appM_mem hg₀_fn hj₀⟩, ?_⟩
          rw [← hgj, hg_eq, embedG_appM ℙ₂ hG₂ hg₀_fn hj₀]
        · rintro ⟨y₀, hy₀, rfl⟩
          rcases mem_ranM.mp hy₀ with ⟨j₀, hj₀⟩
          have hj₀_n := (opairM_mem_prodM.mp (hg₀_fn.1 _ hj₀)).1
          have hy_eq : y₀ = (g₀ ⬝ₘ j₀) := (appM_eq_of_mem hg₀_fn hj₀).symm
          rw [hy_eq, ← embedG_appM ℙ₂ hG₂ hg₀_fn hj₀_n, ← hg_eq]
          exact appM_mem hgbij.1.1 (hcard_eq.symm ▸ (embedG_mem_iff ℙ₂ hG₂).mpr hj₀_n)
    · rintro ⟨x₀, hx₀, rfl⟩
      obtain ⟨hxsub, hxfin⟩ := mem_finSubM.mp hx₀
      obtain ⟨g, hgbij⟩ := cardM_cardEq x₀
      refine ⟨(embedG_subM ℙ₂ hG₂).mpr hxsub, isFiniteM_iff_cardM_mem_omegaM.mpr ?_⟩
      have hcard_eq : cardM (embedG ℙ₂ hG₂ x₀) = embedG ℙ₂ hG₂ (cardM x₀) :=
        (cardEqM_iff_eq (cardM_isCardinal _)
          (omegaM_mem_isCardinal (embedG_omegaM ℙ₂ hG₂ ▸ (embedG_mem_iff ℙ₂ hG₂).mpr (isFiniteM_iff_cardM_mem_omegaM.mp hxfin)))).mp
          (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨embedG ℙ₂ hG₂ g, (embedG_isBijM ℙ₂ hG₂).mpr hgbij⟩))
      rw [hcard_eq, ← embedG_omegaM ℙ₂ hG₂]
      exact (embedG_mem_iff ℙ₂ hG₂).mpr (isFiniteM_iff_cardM_mem_omegaM.mp hxfin)
  have h2_eq : natToM M₂ 2 = embedG ℙ₂ hG₂ (natToM M₁ 2) := by
    simp only [natToM, embedG_succOrdM]; rw [embedG_emptyM ℙ₂ hG₂]
  have hf' : IsFuncM (mkExt ℙ₂ hG₂ ⟨fdot, hfdot⟩)
      (embedG ℙ₂ hG₂ (finSubM (sUnionM (ranM κ_seq)))) (embedG ℙ₂ hG₂ (natToM M₁ 2)) := by
    rwa [hfin_eq, h2_eq] at hf
  let tupF : Fin 3 → PName ℙ₂ :=
    ![⟨fdot, hfdot⟩, ⟨checkM ℙ₂ (finSubM (sUnionM (ranM κ_seq))), isPName_checkM ℙ₂ _⟩,
      ⟨checkM ℙ₂ (natToM M₁ 2), isPName_checkM ℙ₂ _⟩]
  have hvecF : (fun i : Fin 3 => mkExt ℙ₂ hG₂ (tupF i)) =
      ![mkExt ℙ₂ hG₂ ⟨fdot, hfdot⟩, embedG ℙ₂ hG₂ (finSubM (sUnionM (ranM κ_seq))),
        embedG ℙ₂ hG₂ (natToM M₁ 2)] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  obtain ⟨p₀, hp₀G₂, hp₀_for⟩ := (truth_lemma ℙ₂ hG₂ funcFormula tupF).mp (by rw [hvecF, realize_funcFormula]; exact hf')
  have hp₀_func : Forces ℙ₂ p₀ funcFormula
      ![fdot, checkM ℙ₂ (finSubM (sUnionM (ranM κ_seq))), checkM ℙ₂ (natToM M₁ 2)] := by
    convert hp₀_for using 1
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  -- Step 2: Define `D₂ := { r ∈ₘ ℙ₂.P | Forces ℙ₂ r homogForSeqFormula ![fdot, check κ_seq, check ωₘ] }` in `M₁`!
  have hD₂_def : Def1 M₁ (fun r => Forces ℙ₂ r homogForSeqFormula ![fdot, checkM ℙ₂ κ_seq, checkM ℙ₂ (omegaM M₁)]) :=
    def1_forces ℙ₂ homogForSeqFormula ![fdot, checkM ℙ₂ κ_seq, checkM ℙ₂ (omegaM M₁)]
  let D₂ := sepM ℙ₂.P hD₂_def
  -- Step 3: Prove `IsDenseBelowM ℙ₂ D₂ p₀`!
  have hD₂_dense : IsDenseBelowM ℙ₂ D₂ p₀ := by
    refine ⟨sepM_sub hD₂_def, fun p _ hpp₀ => ?_⟩
    -- (a) Apply `levyProd_no_tail_lemma` in `M₁` to get `q0 ≤ p`!
    obtain ⟨q0, hq0_P, hq0_le_p, hq0_notail⟩ := levyProd_no_tail_lemma hκ_seq hfdot hp₀_func hpp₀
    have hq0_func : Forces ℙ₂ q0 funcFormula
        ![fdot, checkM ℙ₂ (finSubM (sUnionM (ranM κ_seq))), checkM ℙ₂ (natToM M₁ 2)] :=
      forces_le ℙ₂ (ℙ₂.trans q0 p p₀ hq0_le_p hpp₀) hp₀_func
    -- (b) Unpack `def3_forces_appCheck ℙ₂ fdot` into `(k, ps, φ_dec)`!
    obtain ⟨k, ps, φ_dec, hφ_dec⟩ := def3_forces_appCheck ℙ₂ fdot
    -- (c) Verify `koepkeGoodF φ_dec` holds in `M₁`!
    have hgood_M₁ : (koepkeGoodF φ_dec).Realize Empty.elim
        (Fin.append ![mkExt ℙ₁ hG₁ ⟨Gdot ℙ₁, isPName_Gdot ℙ₁⟩, κ_seq, q0, ℙ₂.P,
                      omegaM M₁, succCardM (omegaM M₁), embedG ℙ₁ hG₁ (succCardFnM κ), natToM M₁ 2] ps) := by
      rw [realize_koepkeGoodF]
      refine ⟨?_, ?_, hq0_P, ?_, ?_⟩
      · -- Clause 1: `prikrySeqCharF`
        rw [realize_prikrySeqCharF]
        have hiso := prikrySeqM_spec hκ hωκ hU hG₁
        refine ⟨fun p hp => ?_, fun i hi => ?_, fun i j xi xj hi hj hij hxi hxj => ?_, fun α => ?_⟩
        · rcases mem_prodM.mp (hiso.2.1.1.1.1 p hp) with ⟨i, hi, y, _, rfl⟩; exact ⟨i, y, hi, rfl⟩
        · obtain ⟨y, _, hiy, hu⟩ := hiso.2.1.1.1.2 i hi; exact ⟨y, hiy, hu⟩
        · rw [← appM_eq_of_mem hiso.2.1.1.1 hxi, ← appM_eq_of_mem hiso.2.1.1.1 hxj]
          exact (hiso.2.2 i j hi hj).mp hij
        · constructor
          · rintro ⟨i, hi, hiα⟩
            have hα_in : α ∈ₘ prikrySetM hκ hωκ hU hG₁ := (opairM_mem_prodM.mp (hiso.2.1.1.1.1 _ hiα)).2
            rcases (mem_prikrySetM_iff hκ hωκ hU hG₁ α).mp hα_in with ⟨s, A, hpG₁, hαs⟩
            exact ⟨embedG ℙ₁ hG₁ (opairM s A), (mem_Gdot_iff ℙ₁ hG₁ _).mpr ⟨opairM s A, hpG₁, rfl⟩,
              embedG ℙ₁ hG₁ s, embedG ℙ₁ hG₁ A, embedG_opairM ℙ₁ hG₁ s A, hαs⟩
          · rintro ⟨p_ext, hpG, s_ext, A_ext, rfl, hαs⟩
            rcases (mem_Gdot_iff ℙ₁ hG₁ _).mp hpG with ⟨p₀, hp₀G₁, heq⟩
            obtain ⟨s₀, A₀, rfl, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG₁.sub_P p₀ hp₀G₁)
            rw [embedG_opairM ℙ₁ hG₁] at heq
            obtain ⟨rfl, rfl⟩ := opairM_inj heq
            have hα_pset : α ∈ₘ prikrySetM hκ hωκ hU hG₁ :=
              (mem_prikrySetM_iff hκ hωκ hU hG₁ α).mpr ⟨s₀, A₀, hp₀G₁, hαs⟩
            obtain ⟨i, hi, hiα⟩ := hiso.2.1.2 α hα_pset
            exact ⟨i, hi, hiα ▸ opairM_appM_mem hiso.2.1.1.1 hi⟩
      · -- Clause 2: `levyCondCharF`
        rw [realize_levyCondCharF]
        intro r
        dsimp only [ℙ₂, levyProdPoset]
        rw [mem_levySlicePoset_iff hκ_seq (subM_refl _)]
        have hlam_char : ∀ i lam : M₁, i ∈ₘ omegaM M₁ →
            ((((∀ z : M₁, ¬ z ∈ₘ i) ∧ lam = succCardM (omegaM M₁)) ∨
              (∃ j : M₁, j ∈ₘ omegaM M₁ ∧ (∀ z : M₁, z ∈ₘ i ↔ z ∈ₘ j ∨ z = j) ∧
                ∃ kj : M₁, opairM j kj ∈ₘ κ_seq ∧ opairM kj lam ∈ₘ embedG ℙ₁ hG₁ (succCardFnM κ))) ↔
              lam = levyLam κ_seq i) := fun i lam hi => by
          dsimp only [levyLam]
          rcases omegaM_eq_zero_or_succ hi with rfl | ⟨j, hj, rfl⟩
          · simp only [↓reduceIte]
            constructor
            · rintro (⟨_, rfl⟩ | ⟨j, _, hsucc, _⟩)
              · rfl
              · exact (notMem_emptyM j ((hsucc j).mpr (Or.inr rfl))).elim
            · rintro rfl; exact Or.inl ⟨notMem_emptyM, rfl⟩
          · have hne : succOrdM j ≠ emptyM M₁ := fun h => notMem_emptyM j (h ▸ mem_succOrdM.mpr (Or.inl rfl))
            simp only [hne, ↓reduceIte, predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hj)]
            have hκj_in : (κ_seq ⬝ₘ j) ∈ₘ embedG ℙ₁ hG₁ (inaccGtM κ) :=
              appM_mem (prikrySeqM_strictInc hκ hωκ hU hG₁).1 hj
            rcases (mem_embedG_iff ℙ₁ hG₁ _ (inaccGtM κ)).mp hκj_in with ⟨α, hα_in, hκj_eq⟩
            have hsc_val : (embedG ℙ₁ hG₁ (succCardFnM κ) ⬝ₘ (κ_seq ⬝ₘ j)) = succCardM (κ_seq ⬝ₘ j) := by
              rw [hκj_eq, embedG_appM ℙ₁ hG₁ (succCardFnM_spec hκ_inacc).1 hα_in,
                  (succCardFnM_spec hκ_inacc).2 α hα_in,
                  prikry_embedG_succCardM hκ hωκ hU hG₁ (mem_inaccGtM.mp hα_in).2.1.1.1.1]
            constructor
            · rintro (⟨h0, _⟩ | ⟨j', hj', hsucc, kj, hjkj, hkjlam⟩)
              · exact (h0 j (mem_succOrdM.mpr (Or.inl rfl))).elim
              · have hj_eq : j' = j :=
                  succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hj') (isOrdinalM_mem omegaM_isOrdinal hj)
                    (extM fun z => (mem_succOrdM.trans or_comm).trans (hsucc z).symm)
                subst hj_eq
                have hkj_eq' : kj = (κ_seq ⬝ₘ j') := (appM_eq_of_mem hκ_seq.1.1 hjkj).symm
                rw [hkj_eq'] at hkjlam
                have hfn := (embedG_isFuncM ℙ₁ hG₁).mpr (succCardFnM_spec hκ_inacc).1
                exact (appM_eq_of_mem hfn hkjlam).symm.trans hsc_val
            · rintro rfl
              right
              refine ⟨j, hj, fun z => mem_succOrdM.trans or_comm, κ_seq ⬝ₘ j, opairM_appM_mem hκ_seq.1.1 hj, ?_⟩
              rw [← hsc_val]
              have hfn := (embedG_isFuncM ℙ₁ hG₁).mpr (succCardFnM_spec hκ_inacc).1
              exact opairM_appM_mem hfn (hκj_eq.symm ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hα_in)
        constructor
        · rintro ⟨hr_fn, hr_cond⟩
          refine ⟨fun p hp => ?_, fun i hi => ?_, fun i c ki lam hi hic hki hlam => ?_⟩
          · rcases mem_prodM.mp (hr_fn.1 p hp) with ⟨i, hi, c, _, rfl⟩; exact ⟨i, c, hi, rfl⟩
          · obtain ⟨c, _, hic, hu⟩ := hr_fn.2 i hi; exact ⟨c, hic, hu⟩
          · have hc_eq : c = (r ⬝ₘ i) := (appM_eq_of_mem hr_fn hic).symm
            have hki_eq : ki = (κ_seq ⬝ₘ i) := (appM_eq_of_mem hκ_seq.1.1 hki).symm
            have hlam_eq : lam = levyLam κ_seq i := (hlam_char i lam hi).mp hlam
            rw [hc_eq, hki_eq, hlam_eq]
            exact (isLevyCond_iff_realize (levyLam_isRegular hκ_seq hi).1 (hκ_seq.2 i hi).1.1.1.1.1).mp (hr_cond i hi)
        · rintro ⟨hr1, hr2, hr3⟩
          have hr_cond_at : ∀ i c : M₁, i ∈ₘ omegaM M₁ → opairM i c ∈ₘ r → IsLevyCond (levyLam κ_seq i) (κ_seq ⬝ₘ i) c :=
            fun i c hi hic => (isLevyCond_iff_realize (levyLam_isRegular hκ_seq hi).1 (hκ_seq.2 i hi).1.1.1.1.1).mpr
              (hr3 i c (κ_seq ⬝ₘ i) (levyLam κ_seq i) hi hic (opairM_appM_mem hκ_seq.1.1 hi) ((hlam_char i _ hi).mpr rfl))
          have hr_fn : IsFuncM r (omegaM M₁) (levyAmbientM κ_seq) := by
            refine ⟨fun p hp => ?_, fun i hi => ?_⟩
            · obtain ⟨i, c, hi, rfl⟩ := hr1 p hp
              exact opairM_mem_prodM.mpr ⟨hi, levyCond_mem_ambient hκ_seq hi (hr_cond_at i c hi hp)⟩
            · obtain ⟨c, hic, hu⟩ := hr2 i hi
              exact ⟨c, levyCond_mem_ambient hκ_seq hi (hr_cond_at i c hi hic), hic, hu⟩
          exact ⟨hr_fn, fun i hi => hr_cond_at i (r ⬝ₘ i) hi (opairM_appM_mem hr_fn hi)⟩
      · -- Clause 4: `noTailDenseF`
        rw [realize_noTailDenseF]
        intro m km hm hkm x_set hx_fin u hu hq0_u hu_tail
        have hkm_eq : km = (κ_seq ⬝ₘ m) := (appM_eq_of_mem hκ_seq.1.1 hkm).symm
        have hx_in_fin : x_set ∈ₘ finSubM (κ_seq ⬝ₘ m) := by
          obtain ⟨hxsub, n, hn, g, hg_fn, hg_surj⟩ := hx_fin
          refine mem_finSubM.mpr ⟨hkm_eq ▸ hxsub, isFiniteM_iff_cardM_mem_omegaM.mpr ?_⟩
          have hle : CardLeM x_set n := cardLeM_of_surj hg_fn fun y hy =>
            let ⟨j, hj, hjy⟩ := hg_surj y hy; ⟨j, hj, appM_eq_of_mem hg_fn hjy⟩
          have hc_le : cardM x_set ⊆ₘ n := by
            have := cardM_le_iff.mpr hle; rwa [cardM_eq_self (omegaM_mem_isCardinal hn)] at this
          rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp hc_le with h | h
          · exact omegaM_isOrdinal.1 n hn _ h
          · exact h ▸ hn
        have hu_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hu
        have hq0_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hq0_P
        have hsm_sub' : succOrdM m ⊆ₘ omegaM M₁ := fun i hi => omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i hi
        have hu_head_P : restrictM u (succOrdM m) ∈ₘ (levyHeadPoset hκ_seq hm).P := by
          dsimp only [levyHeadPoset]; rw [mem_levySlicePoset_iff hκ_seq hsm_sub']
          exact ⟨isFuncM_restrict hu_sl.1 hsm_sub', fun i hi => by rw [appM_restrict hu_sl.1 hsm_sub' hi]; exact hu_sl.2 i (hsm_sub' i hi)⟩
        have hq0_head_P : restrictM q0 (succOrdM m) ∈ₘ (levyHeadPoset hκ_seq hm).P := by
          dsimp only [levyHeadPoset]; rw [mem_levySlicePoset_iff hκ_seq hsm_sub']
          exact ⟨isFuncM_restrict hq0_sl.1 hsm_sub', fun i hi => by rw [appM_restrict hq0_sl.1 hsm_sub' hi]; exact hq0_sl.2 i (hsm_sub' i hi)⟩
        have hu_le_q0_head : ple (levyHeadPoset hκ_seq hm) (restrictM u (succOrdM m)) (restrictM q0 (succOrdM m)) := by
          dsimp only [levyHeadPoset]; rw [ple_levySlicePoset_iff hκ_seq hsm_sub' hu_head_P hq0_head_P]
          intro i hi
          rw [appM_restrict hq0_sl.1 hsm_sub' hi, appM_restrict hu_sl.1 hsm_sub' hi]
          exact hq0_u i _ _ (hsm_sub' i hi) (opairM_appM_mem hq0_sl.1 (hsm_sub' i hi)) (opairM_appM_mem hu_sl.1 (hsm_sub' i hi))
        obtain ⟨u'_head, c, hu'_head_P, hu'_le_u_head, hc_2, hu'_for⟩ :=
          hq0_notail m hm x_set (restrictM u (succOrdM m)) hx_in_fin hu_head_P hu_le_q0_head
        let u' := u'_head ∪ₘ restrictM q0 (omegaM M₁ \ₘ succOrdM m)
        have hu'_P : u' ∈ₘ ℙ₂.P := forces_mem_P ℙ₂ hu'_for
        have hu'_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hu'_P
        have hu'_head_sl := (mem_levySlicePoset_iff hκ_seq hsm_sub').mp hu'_head_P
        refine ⟨u', hu'_P, c, hc_2, fun i c₁ c₂ hi h1 h2 => ?_, fun i hi hnot w => ?_, (hφ_dec ![u', x_set, c]).mp hu'_for⟩
        · by_cases hism : i ∈ₘ succOrdM m
          · have h1_h : opairM i c₁ ∈ₘ restrictM u (succOrdM m) := mem_restrictM.mpr ⟨h1, i, hism, c₁, rfl⟩
            have h2_h : opairM i c₂ ∈ₘ u'_head := by
              rcases mem_unionM.mp h2 with h | h
              · exact h
              · exfalso
                obtain ⟨_, a, ha, b, heq⟩ := mem_restrictM.mp h
                obtain ⟨rfl, rfl⟩ := opairM_inj heq
                exact (mem_sdiffM.mp ha).2 hism
            have hle_i := ((ple_levySlicePoset_iff hκ_seq hsm_sub' hu'_head_P hu_head_P).mp hu'_le_u_head) i hism
            rw [← appM_eq_of_mem (isFuncM_restrict hu_sl.1 hsm_sub') h1_h,
                ← appM_eq_of_mem hu'_head_sl.1 h2_h]
            exact hle_i
          · have hnot' : ¬ (i ∈ₘ m ∨ i = m) := fun h => hism (mem_succOrdM.mpr (h.elim Or.inr Or.inl))
            have h1_q0 : opairM i c₁ ∈ₘ q0 := (hu_tail i hi hnot' c₁).mp h1
            have h2_q0 : opairM i c₂ ∈ₘ q0 := by
              rcases mem_unionM.mp h2 with h | h
              · exact (hism (opairM_mem_prodM.mp (hu'_head_sl.1.1 _ h)).1).elim
              · exact (mem_restrictM.mp h).1
            rw [(appM_eq_of_mem hq0_sl.1 h1_q0).symm.trans (appM_eq_of_mem hq0_sl.1 h2_q0)]
            exact subM_refl _
        · have hism : ¬ (i ∈ₘ succOrdM m) := fun h => hnot ((mem_succOrdM.mp h).elim Or.inr Or.inl)
          dsimp only [u']; rw [mem_unionM, mem_restrictM]
          constructor
          · rintro (h | ⟨hq, _⟩)
            · exact (hism (opairM_mem_prodM.mp (hu'_head_sl.1.1 _ h)).1).elim
            · exact hq
          · intro hq; exact Or.inr ⟨hq, i, mem_sdiffM.mpr ⟨hi, hism⟩, w, rfl⟩
      · -- Clause 5: `downClosedF`
        rw [realize_downClosedF]
        intro r r' hr hr' hle x_set c hφ
        have hr_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hr
        have hr'_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hr'
        have hr'r : ple ℙ₂ r' r := by
          dsimp only [ℙ₂, levyProdPoset]
          rw [ple_levySlicePoset_iff hκ_seq (subM_refl _) hr' hr]
          intro i hi; exact hle i _ _ hi (opairM_appM_mem hr_sl.1 hi) (opairM_appM_mem hr'_sl.1 hi)
        exact (hφ_dec ![r', x_set, c]).mp (forces_le ℙ₂ hr'r ((hφ_dec ![r, x_set, c]).mpr hφ))
    -- (d) Pick `ℙ₁`-names for `κ_seq, q0, ℙ₂.P, ps` and `p₁ ∈ G₁` forcing `koepkeGoodF φ_dec`!
    obtain ⟨⟨τ_κ, hτ_κ⟩, hτ_κ_eq⟩ : ∃ τ : PName ℙ₁, mkExt ℙ₁ hG₁ τ = κ_seq := Quotient.inductionOn κ_seq fun τ => ⟨τ, rfl⟩
    obtain ⟨⟨τ_q0, hτ_q0⟩, hτ_q0_eq⟩ : ∃ τ : PName ℙ₁, mkExt ℙ₁ hG₁ τ = q0 := Quotient.inductionOn q0 fun τ => ⟨τ, rfl⟩
    obtain ⟨⟨τ_P₂_P, hτ_P₂_P⟩, hτ_P₂_eq⟩ : ∃ τ : PName ℙ₁, mkExt ℙ₁ hG₁ τ = ℙ₂.P := Quotient.inductionOn ℙ₂.P fun τ => ⟨τ, rfl⟩
    have hps_ex : ∀ i : Fin k, ∃ τ : PName ℙ₁, mkExt ℙ₁ hG₁ τ = ps i := fun i => Quotient.inductionOn (ps i) fun τ => ⟨τ, rfl⟩
    let τ_ps_pn : Fin k → PName ℙ₁ := fun i => Classical.choose (hps_ex i)
    let τ_ps : Fin k → M := fun i => (τ_ps_pn i).1
    have hτ_ps : ∀ i : Fin k, IsPName ℙ₁ (τ_ps i) := fun i => (τ_ps_pn i).2
    have hτ_ps_eq : ∀ i : Fin k, mkExt ℙ₁ hG₁ (τ_ps_pn i) = ps i := fun i => Classical.choose_spec (hps_ex i)
    let tupG : Fin (8 + k) → PName ℙ₁ :=
      Fin.append ![⟨Gdot ℙ₁, isPName_Gdot ℙ₁⟩, ⟨τ_κ, hτ_κ⟩, ⟨τ_q0, hτ_q0⟩, ⟨τ_P₂_P, hτ_P₂_P⟩,
                   ⟨checkM ℙ₁ (omegaM M), isPName_checkM ℙ₁ _⟩,
                   ⟨checkM ℙ₁ (succCardM (omegaM M)), isPName_checkM ℙ₁ _⟩,
                   ⟨checkM ℙ₁ (succCardFnM κ), isPName_checkM ℙ₁ _⟩,
                   ⟨checkM ℙ₁ (natToM M 2), isPName_checkM ℙ₁ _⟩] τ_ps_pn
    have hvecG : (fun i : Fin (8 + k) => mkExt ℙ₁ hG₁ (tupG i)) =
        Fin.append ![mkExt ℙ₁ hG₁ ⟨Gdot ℙ₁, isPName_Gdot ℙ₁⟩, κ_seq, q0, ℙ₂.P,
                     omegaM M₁, succCardM (omegaM M₁), embedG ℙ₁ hG₁ (succCardFnM κ), natToM M₁ 2] ps := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [tupG, Fin.append_left]
        refine Fin.cases rfl (Fin.cases hτ_κ_eq (Fin.cases hτ_q0_eq (Fin.cases hτ_P₂_eq
          (Fin.cases (embedG_omegaM ℙ₁ hG₁) (Fin.cases (prikry_embedG_omega1 hκ hωκ hU hG₁)
            (Fin.cases rfl (Fin.cases (by
              show embedG ℙ₁ hG₁ (natToM M 2) = natToM M₁ 2
              simp only [natToM, embedG_succOrdM]; rw [embedG_emptyM ℙ₁ hG₁]) (fun l => l.elim0)))))))) j
      · simp only [tupG, Fin.append_right]; exact hτ_ps_eq j
    obtain ⟨p₁, hp₁G₁, hp₁_for⟩ := (truth_lemma ℙ₁ hG₁ (koepkeGoodF φ_dec) tupG).mp (hvecG ▸ hgood_M₁)
    have hp₁ : Forces ℙ₁ p₁ (koepkeGoodF φ_dec)
        (Fin.append ![Gdot ℙ₁, τ_κ, τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (succCardM (omegaM M)),
                      checkM ℙ₁ (succCardFnM κ), checkM ℙ₁ (natToM M 2)] τ_ps) := by
      convert hp₁_for using 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [tupG, Fin.append_left]
        refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => l.elim0)))))))) j
      · simp only [tupG, Fin.append_right]; rfl
    -- (e) Intersect `D_ready := { q ∈ₘ ℙ₁.P | GoodReadyM q }` with `G₁`!
    have hD_ready_def := def1_goodReadyM hκ hωκ hU φ_dec τ_q0 τ_P₂_P τ_ps
    let D_ready := sepM ℙ₁.P hD_ready_def
    have hD_ready_dense : IsDenseBelowM ℙ₁ D_ready p₁ :=
      ⟨sepM_sub hD_ready_def, fun q _ hqp₁ => by
        obtain ⟨q', hq'q, hgood⟩ := prikry_denseBelow_goodReady hκ hωκ hU φ_dec hτ_κ hτ_q0 hτ_P₂_P hτ_ps hp₁ hqp₁
        exact ⟨q', (mem_sepM hD_ready_def).mpr ⟨hgood.1, hgood⟩, hq'q⟩⟩
    obtain ⟨q_ready, hq_ready_G₁, hq_ready_D, _⟩ := hG₁.meets_denseBelow ℙ₁ hp₁G₁ hD_ready_dense
    have hGR := ((mem_sepM hD_ready_def).mp hq_ready_D).2
    obtain ⟨s₁, A_lim, rfl, hs₁, _, _, hall_s₁⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp (hG₁.sub_P q_ready hq_ready_G₁)
    obtain ⟨_, A_inf, u_star, r_star, b_star, tt_seq, hAinf_inacc, hAlim_subAinf, hAlim_subLim, hall_s₁Ainf,
      hu_star_fn, hu_star_sp, hrb_star_sp, hseg_sp⟩ := hGR
    simp only [fstM_opairM, sndM_opairM] at hAlim_subAinf hAlim_subLim hall_s₁Ainf hu_star_fn hu_star_sp hrb_star_sp hseg_sp
    -- (f) Transfer `(d, A_inf, u_star, r_star, b_star, tt_seq)` into `M₁` via `embedG ℙ₁ hG₁`
    --     and apply `pStar_forces_homogForSeq` in `M₁`!
    let d₀ : M := cardM s₁
    have hd₀_om : d₀ ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hs₁).2
    have hprikry_s₁ := prikrySeqM_of_cond_mem_G hκ hωκ hU hG₁ hq_ready_G₁
    -- Helper: for any `m ∈ₘ ωₘ`, the tail `γ_M := (κ_seq ⬝ₘ (d + j))_{j ≤ m}` lives in `M` as `γ₀ ∈ₘ incTuplesM (succOrdM m) A_lim`
    -- AND `opairM (s₁ ∪ₘ ranM γ₀) (A_lim \ₘ strictBoundM (ranM γ₀)) ∈ G₁`!
    have htail_in_G₁ : ∀ m : M, m ∈ₘ omegaM M →
        ∃ γ₀ : M, γ₀ ∈ₘ incTuplesM (succOrdM m) A_lim ∧
          (∀ j : M, j ∈ₘ succOrdM m → (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ j)) = embedG ℙ₁ hG₁ (γ₀ ⬝ₘ j)) ∧
          opairM (s₁ ∪ₘ ranM γ₀) (A_lim \ₘ strictBoundM (ranM γ₀)) ∈ G₁ := by
      intro m hm
      let γExt := mkFuncM (embedG ℙ₁ hG₁ (succOrdM m))
        (DefFn1.comp (DefFn2.fix_left defFn2_addM (embedG ℙ₁ hG₁ d₀)) (DefFn2.fix_left defFn2_appM κ_seq))
      have hγExt_in : ∀ j : M₁, j ∈ₘ embedG ℙ₁ hG₁ (succOrdM m) →
          (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) j) ∈ₘ embedG ℙ₁ hG₁ A_lim := fun j hj => by
        rcases (mem_embedG_iff ℙ₁ hG₁ j (succOrdM m)).mp hj with ⟨j₀, hj₀, rfl⟩
        have hj₀_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₀ hj₀
        have hdj_om : addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ j₀) ∈ₘ omegaM M₁ := by
          rw [← embedG_addM ℙ₁ hG₁ hd₀_om hj₀_om, ← embedG_omegaM ℙ₁ hG₁]
          exact (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om hj₀_om)
        have hnot_lt : ¬ (addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ j₀) ∈ₘ embedG ℙ₁ hG₁ d₀) := by
          rw [← embedG_addM ℙ₁ hG₁ hd₀_om hj₀_om, embedG_mem_iff ℙ₁ hG₁]
          exact fun h => mem_irreflM _ (addM_le_right hd₀_om hj₀_om _ h)
        exact hprikry_s₁.2 _ hdj_om hnot_lt
      have hγExt_fn : IsFuncM γExt (embedG ℙ₁ hG₁ (succOrdM m)) (embedG ℙ₁ hG₁ A_lim) :=
        isFuncM_mkFuncM _ hγExt_in
      have hsm_lt_κ : CardLtM (succOrdM m) κ :=
        cardLtM_of_mem_cardinal hκ (hκ.1.1.1 _ hωκ _ (mem_omegaM_succ hm))
      have hAlim_lt_κ : CardLtM A_lim κ → False → False := fun _ h => h
      clear hAlim_lt_κ
      -- Notice `γExt` has bounded range `< κ` because `κ_seq ⬝ₘ (d + m) ∈ₘ embedG κ`, so `γExt` maps into `embedG (succOrdM α_top)` (`α_top < κ`)!
      have htop_mem : (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ m)) ∈ₘ embedG ℙ₁ hG₁ A_lim :=
        hγExt_in (embedG ℙ₁ hG₁ m) ((embedG_mem_iff ℙ₁ hG₁).mpr (mem_succOrdM.mpr (Or.inl rfl)))
      rcases (mem_embedG_iff ℙ₁ hG₁ _ A_lim).mp htop_mem with ⟨α_top, hα_top_Alim, hα_top_eq⟩
      have hα_top_κ : α_top ∈ₘ κ := (mem_inaccGtM.mp (hAinf_inacc _ (hAlim_subAinf _ hα_top_Alim))).1
      have hγExt_bd : IsFuncM γExt (embedG ℙ₁ hG₁ (succOrdM m)) (embedG ℙ₁ hG₁ (succOrdM α_top)) := by
        refine ⟨fun p hp => ?_, fun j hj => ?_⟩
        · rcases mem_prodM.mp (hγExt_fn.1 p hp) with ⟨j, hj, y, _, rfl⟩
          have hy_eq : y = (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) j) :=
            (appM_eq_of_mem hγExt_fn hp).symm.trans (appM_mkFuncM _ hγExt_in hj)
          rcases (mem_embedG_iff ℙ₁ hG₁ j (succOrdM m)).mp hj with ⟨j₀, hj₀, rfl⟩
          have hj₀_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₀ hj₀
          refine opairM_mem_prodM.mpr ⟨hj, ?_⟩
          rw [hy_eq, embedG_succOrdM, mem_succOrdM]
          rcases mem_succOrdM.mp hj₀ with rfl | hlt
          · exact Or.inl hα_top_eq
          · right; rw [← hα_top_eq]
            have h1 := addM_strict_mono_right hd₀_om hj₀_om hm hlt
            rw [← embedG_addM ℙ₁ hG₁ hd₀_om hj₀_om, ← embedG_addM ℙ₁ hG₁ hd₀_om hm]
            exact hκ_seq.1.2 _ _
              (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om hj₀_om))
              (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om hm))
              ((embedG_mem_iff ℙ₁ hG₁).mpr h1)
        · obtain ⟨y, _, hjy, huniq⟩ := hγExt_fn.2 j hj
          have hy_eq : y = (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) j) :=
            (appM_eq_of_mem hγExt_fn hjy).symm.trans (appM_mkFuncM _ hγExt_in hj)
          rcases (mem_embedG_iff ℙ₁ hG₁ j (succOrdM m)).mp hj with ⟨j₀, hj₀, rfl⟩
          have hj₀_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₀ hj₀
          refine ⟨y, ?_, hjy, huniq⟩
          rw [hy_eq, embedG_succOrdM, mem_succOrdM]
          rcases mem_succOrdM.mp hj₀ with rfl | hlt
          · exact Or.inl hα_top_eq
          · right; rw [← hα_top_eq]
            have h1 := addM_strict_mono_right hd₀_om hj₀_om hm hlt
            rw [← embedG_addM ℙ₁ hG₁ hd₀_om hj₀_om, ← embedG_addM ℙ₁ hG₁ hd₀_om hm]
            exact hκ_seq.1.2 _ _
              (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om hj₀_om))
              (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om hm))
              ((embedG_mem_iff ℙ₁ hG₁).mpr h1)
      have hsα_lt_κ : CardLtM (succOrdM α_top) κ :=
        cardLtM_of_mem_cardinal hκ (succOrdM_mem_of_infCardinal hκ hα_top_κ)
      obtain ⟨γ₀, hγ₀_fn_bd, hγExt_eq⟩ := prikry_no_new_bounded_func hκ hωκ hU hG₁ hsm_lt_κ hsα_lt_κ hγExt_bd
      have hγ₀_val : ∀ j : M, j ∈ₘ succOrdM m →
          (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ j)) = embedG ℙ₁ hG₁ (γ₀ ⬝ₘ j) := fun j hj => by
        rw [← appM_mkFuncM (Y := embedG ℙ₁ hG₁ A_lim) _ hγExt_in ((embedG_mem_iff ℙ₁ hG₁).mpr hj)]
        change (γExt ⬝ₘ embedG ℙ₁ hG₁ j) = embedG ℙ₁ hG₁ (γ₀ ⬝ₘ j)
        rw [hγExt_eq, embedG_appM ℙ₁ hG₁ hγ₀_fn_bd hj]
      have hγ₀_inc : γ₀ ∈ₘ incTuplesM (succOrdM m) A_lim := by
        refine mem_incTuplesM.mpr ⟨⟨fun p hp => ?_, fun j hj => ?_⟩, fun i₁ i₂ h₁ h₂ h12 => ?_⟩
        · rcases mem_prodM.mp (hγ₀_fn_bd.1 p hp) with ⟨j, hj, y, _, rfl⟩
          have hy_eq : y = (γ₀ ⬝ₘ j) := (appM_eq_of_mem hγ₀_fn_bd hp).symm
          have hy_Alim : y ∈ₘ A_lim := (embedG_mem_iff ℙ₁ hG₁).mp (by
            rw [hy_eq, ← hγ₀_val j hj]; exact hγExt_in _ ((embedG_mem_iff ℙ₁ hG₁).mpr hj))
          exact opairM_mem_prodM.mpr ⟨hj, hy_Alim⟩
        · obtain ⟨y, _, hjy, huniq⟩ := hγ₀_fn_bd.2 j hj
          have hy_eq : y = (γ₀ ⬝ₘ j) := (appM_eq_of_mem hγ₀_fn_bd hjy).symm
          have hy_Alim : y ∈ₘ A_lim := (embedG_mem_iff ℙ₁ hG₁).mp (by
            rw [hy_eq, ← hγ₀_val j hj]; exact hγExt_in _ ((embedG_mem_iff ℙ₁ hG₁).mpr hj))
          exact ⟨y, hy_Alim, hjy, huniq⟩
        · rw [← embedG_mem_iff ℙ₁ hG₁, ← hγ₀_val i₁ h₁, ← hγ₀_val i₂ h₂]
          have h1_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i₁ h₁
          have h2_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) i₂ h₂
          rw [← embedG_addM ℙ₁ hG₁ hd₀_om h1_om, ← embedG_addM ℙ₁ hG₁ hd₀_om h2_om]
          exact hκ_seq.1.2 _ _
            (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om h1_om))
            (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om h2_om))
            ((embedG_mem_iff ℙ₁ hG₁).mpr (addM_strict_mono_right hd₀_om h1_om h2_om h12))
      obtain ⟨hran_Alim, _, _⟩ := ordCollapseM_ranM_incTuple hκ (subM_trans (subM_trans hAlim_subAinf hAinf_inacc) (sepM_sub _)) hm hγ₀_inc
      -- Apply `prikry_stem_init_mem_G`!
      have hG₁_mem : opairM (s₁ ∪ₘ ranM γ₀) (A_lim \ₘ strictBoundM (ranM γ₀)) ∈ G₁ := by
        refine prikry_stem_init_mem_G hκ hωκ hU hG₁ hq_ready_G₁ hran_Alim (fun x hx => ?_) (fun x y hx hy hxy => ?_)
        · rcases (mem_embedG_iff ℙ₁ hG₁ x (ranM γ₀)).mp hx with ⟨x₀, hx₀, rfl⟩
          rcases mem_ranM.mp hx₀ with ⟨j, hj⟩
          have hj_sm := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ₀_inc).1.1 _ hj)).1
          have hx₀_eq : x₀ = (γ₀ ⬝ₘ j) := (appM_eq_of_mem (mem_incTuplesM.mp hγ₀_inc).1 hj).symm
          rw [hx₀_eq, ← hγ₀_val j hj_sm]
          have hj_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj_sm
          exact appM_mem (prikrySeqM_spec hκ hωκ hU hG₁).2.1.1.1
            (embedG_addM ℙ₁ hG₁ hd₀_om hj_om ▸ embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (addM_mem_omegaM hd₀_om hj_om))
        · have hiso := prikrySeqM_spec hκ hωκ hU hG₁
          obtain ⟨ix, hix, rfl⟩ := hiso.2.1.2 x hx
          rcases (mem_embedG_iff ℙ₁ hG₁ y (s₁ ∪ₘ ranM γ₀)).mp hy with ⟨y₀, hy₀, rfl⟩
          -- `y₀ ∈ₘ s₁ ∪ₘ ranM γ₀` means `embedG y₀ = κ_seq ⬝ₘ iy` for some `iy ∈ₘ embedG (addM d₀ (succOrdM m))`,
          -- hence `ix ∈ₘ iy ∈ₘ embedG (addM d₀ (succOrdM m))`, so `κ_seq ⬝ₘ ix ∈ₘ embedG (s₁ ∪ₘ ranM γ₀)`!
          have hiy_ex : ∃ iy₀ : M, iy₀ ∈ₘ addM d₀ (succOrdM m) ∧ (κ_seq ⬝ₘ embedG ℙ₁ hG₁ iy₀) = embedG ℙ₁ hG₁ y₀ := by
            rcases mem_unionM.mp hy₀ with hys | hyγ
            · have hs_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hs₁).1 (sepM_sub _)) (mem_finSubM.mp hs₁).2
              obtain ⟨i₀, hi₀, hi₀y⟩ := hs_iso.2.1.2 y₀ hys
              refine ⟨i₀, addM_le_right hd₀_om (mem_omegaM_succ hm) i₀ hi₀, ?_⟩
              rw [hprikry_s₁.1 i₀ hi₀, hi₀y]
            · rcases mem_ranM.mp hyγ with ⟨j₀, hj₀⟩
              have hj₀_sm := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ₀_inc).1.1 _ hj₀)).1
              have hj₀_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₀ hj₀_sm
              refine ⟨addM d₀ j₀, addM_strict_mono_right hd₀_om hj₀_om (mem_omegaM_succ hm) hj₀_sm, ?_⟩
              rw [embedG_addM ℙ₁ hG₁ hd₀_om hj₀_om, hγ₀_val j₀ hj₀_sm, appM_eq_of_mem (mem_incTuplesM.mp hγ₀_inc).1 hj₀]
          obtain ⟨iy₀, hiy₀, hiy_eq⟩ := hiy_ex
          have hiy_om : embedG ℙ₁ hG₁ iy₀ ∈ₘ omegaM M₁ :=
            embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr (omegaM_isOrdinal.1 _ (addM_mem_omegaM hd₀_om (mem_omegaM_succ hm)) iy₀ hiy₀)
          have hix_lt_iy : ix ∈ₘ embedG ℙ₁ hG₁ iy₀ := (hiso.2.2 ix _ hix hiy_om).mpr (hiy_eq.symm ▸ hxy)
          rcases (mem_embedG_iff ℙ₁ hG₁ ix iy₀).mp hix_lt_iy with ⟨ix₀, hix₀, rfl⟩
          have hix₀_N : ix₀ ∈ₘ addM d₀ (succOrdM m) :=
            (isOrdinalM_mem omegaM_isOrdinal (addM_mem_omegaM hd₀_om (mem_omegaM_succ hm))).1 iy₀ hiy₀ ix₀ hix₀
          by_cases hixd : ix₀ ∈ₘ d₀
          · rw [hprikry_s₁.1 ix₀ hixd]
            have hs_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hs₁).1 (sepM_sub _)) (mem_finSubM.mp hs₁).2
            exact (embedG_mem_iff ℙ₁ hG₁).mpr (mem_unionM.mpr (Or.inl (appM_mem hs_iso.2.1.1.1 hixd)))
          · have hix₀_om := omegaM_isOrdinal.1 _ (addM_mem_omegaM hd₀_om (mem_omegaM_succ hm)) ix₀ hix₀_N
            have hd_le : d₀ ⊆ₘ ix₀ := by
              rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd₀_om) (isOrdinalM_mem omegaM_isOrdinal hix₀_om) with h | h | h
              · exact (isOrdinalM_mem omegaM_isOrdinal hix₀_om).1 _ h
              · rw [h]; exact subM_refl _
              · exact (hixd h).elim
            obtain ⟨j₀, hj₀_om, rfl⟩ := exists_addM_eq hd₀_om hix₀_om hd_le
            have hj₀_sm : j₀ ∈ₘ succOrdM m := by
              rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj₀_om) (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with h | h | h
              · exact h
              · rw [h] at hix₀_N; exact (mem_irreflM _ hix₀_N).elim
              · exact (mem_asymmM hix₀_N (addM_strict_mono_right hd₀_om (mem_omegaM_succ hm) hj₀_om h)).elim
            rw [embedG_addM ℙ₁ hG₁ hd₀_om hj₀_om, hγ₀_val j₀ hj₀_sm]
            exact (embedG_mem_iff ℙ₁ hG₁).mpr (mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨j₀, opairM_appM_mem (mem_incTuplesM.mp hγ₀_inc).1 hj₀_sm⟩)))
      exact ⟨γ₀, hγ₀_inc, hγ₀_val, hG₁_mem⟩
    -- Helper: `levyLam κ_seq (embedG i₀)` matches `embedG (baseCoordLam s₁ i₀)` (for `i₀ ∈ₘ d₀`)
    -- and `embedG (lamTail (baseLam s₁) γ₀ j₀)` (for `addM d₀ j₀`)!
    have hlam_base_eq : ∀ i₀ : M, i₀ ∈ₘ d₀ →
        levyLam κ_seq (embedG ℙ₁ hG₁ i₀) = embedG ℙ₁ hG₁ (baseCoordLam s₁ i₀) := fun i₀ hi₀ => by
      have hi₀_om := omegaM_isOrdinal.1 d₀ hd₀_om i₀ hi₀
      dsimp only [levyLam, baseCoordLam]
      rcases omegaM_eq_zero_or_succ hi₀_om with rfl | ⟨i', hi', rfl⟩
      · rw [embedG_emptyM ℙ₁ hG₁]; dsimp only [M₁]; simp only [↓reduceIte]; exact (prikry_embedG_omega1 hκ hωκ hU hG₁).symm
      · have hne : succOrdM i' ≠ emptyM M := fun h => notMem_emptyM i' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
        have hneE : embedG ℙ₁ hG₁ (succOrdM i') ≠ emptyM M₁ := fun h => by
          have hm : embedG ℙ₁ hG₁ i' ∈ₘ embedG ℙ₁ hG₁ (succOrdM i') := (embedG_mem_iff ℙ₁ hG₁).mpr (mem_succOrdM.mpr (Or.inl rfl))
          exact notMem_emptyM _ (h ▸ hm)
        have hi'_d : i' ∈ₘ d₀ := (isOrdinalM_mem omegaM_isOrdinal hd₀_om).1 _ hi₀ _ (mem_succOrdM.mpr (Or.inl rfl))
        have hs_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hs₁).1 (sepM_sub _)) (mem_finSubM.mp hs₁).2
        have hcard_i' : IsCardinalM (ordCollapseM s₁ ⬝ₘ i') :=
          (mem_inaccGtM.mp ((mem_finSubM.mp hs₁).1 _ (appM_mem hs_iso.2.1.1.1 hi'_d))).2.1.1.1.1
        simp only [hne, hneE, ↓reduceIte]
        rw [embedG_succOrdM ℙ₁ hG₁, predOrdM_succ ((embedG_isOrdinalM ℙ₁ hG₁).mpr (isOrdinalM_mem omegaM_isOrdinal hi')),
            predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hi'),
            hprikry_s₁.1 i' hi'_d, prikry_embedG_succCardM hκ hωκ hU hG₁ hcard_i']
    have hlam_tail_eq : ∀ {m γ₀ : M}, m ∈ₘ omegaM M → γ₀ ∈ₘ incTuplesM (succOrdM m) A_lim →
        (∀ j : M, j ∈ₘ succOrdM m → (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ j)) = embedG ℙ₁ hG₁ (γ₀ ⬝ₘ j)) →
        ∀ j₀ : M, j₀ ∈ₘ succOrdM m →
          levyLam κ_seq (addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ j₀)) = embedG ℙ₁ hG₁ (lamTail (baseLam s₁) γ₀ j₀) := by
      intro m γ₀ hm hγ₀ hval j₀ hj₀
      have hj₀_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j₀ hj₀
      dsimp only [levyLam, lamTail, baseLam]
      rcases omegaM_eq_zero_or_succ hj₀_om with rfl | ⟨j', hj', rfl⟩
      · rw [embedG_emptyM ℙ₁ hG₁, addM_zero]; simp only [↓reduceIte]
        rcases omegaM_eq_zero_or_succ hd₀_om with hd0 | ⟨d', hd', hds⟩
        · dsimp only [d₀] at hd0 ⊢
          simp only [hd0, ↓reduceIte]; rw [embedG_emptyM ℙ₁ hG₁]; dsimp only [M₁]; simp only [↓reduceIte]
          exact (prikry_embedG_omega1 hκ hωκ hU hG₁).symm
        · dsimp only [d₀] at hds ⊢
          have hne : cardM s₁ ≠ emptyM M := fun h => notMem_emptyM d' (h ▸ hds ▸ mem_succOrdM.mpr (Or.inl rfl))
          have hneE : embedG ℙ₁ hG₁ (cardM s₁) ≠ emptyM M₁ := fun h => by
            have hm : embedG ℙ₁ hG₁ d' ∈ₘ embedG ℙ₁ hG₁ (cardM s₁) := (embedG_mem_iff ℙ₁ hG₁).mpr (hds ▸ mem_succOrdM.mpr (Or.inl rfl))
            exact notMem_emptyM _ (h ▸ hm)
          have hd'_d : d' ∈ₘ cardM s₁ := hds ▸ mem_succOrdM.mpr (Or.inl rfl)
          have hs_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hs₁).1 (sepM_sub _)) (mem_finSubM.mp hs₁).2
          have hcard_d' : IsCardinalM (ordCollapseM s₁ ⬝ₘ d') :=
            (mem_inaccGtM.mp ((mem_finSubM.mp hs₁).1 _ (appM_mem hs_iso.2.1.1.1 hd'_d))).2.1.1.1.1
          simp only [hne, hneE, ↓reduceIte]
          rw [hds, embedG_succOrdM ℙ₁ hG₁, predOrdM_succ ((embedG_isOrdinalM ℙ₁ hG₁).mpr (isOrdinalM_mem omegaM_isOrdinal hd')),
              predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hd'),
              hprikry_s₁.1 d' hd'_d, prikry_embedG_succCardM hκ hωκ hU hG₁ hcard_d']
      · have hjne : succOrdM j' ≠ emptyM M := fun h => notMem_emptyM j' (h ▸ mem_succOrdM.mpr (Or.inl rfl))
        have hdjne : addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ (succOrdM j')) ≠ emptyM M₁ := fun h => by
          rw [embedG_succOrdM ℙ₁ hG₁, addM_succ _ (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hj')] at h
          exact notMem_emptyM _ (h ▸ mem_succOrdM.mpr (Or.inl rfl))
        have hj'_sm : j' ∈ₘ succOrdM m := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 _ hj₀ _ (mem_succOrdM.mpr (Or.inl rfl))
        have hcard_j' : IsCardinalM (γ₀ ⬝ₘ j') :=
          (mem_inaccGtM.mp (hAinf_inacc _ (hAlim_subAinf _ (appM_mem (mem_incTuplesM.mp hγ₀).1 hj'_sm)))).2.1.1.1.1
        simp only [hjne, hdjne, ↓reduceIte]
        rw [embedG_succOrdM ℙ₁ hG₁, addM_succ _ (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hj'),
            predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal (addM_mem_omegaM
              (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hd₀_om)
              (embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hj'))),
            predOrdM_succ (isOrdinalM_mem omegaM_isOrdinal hj'),
            hval j' hj'_sm, prikry_embedG_succCardM hκ hωκ hU hG₁ hcard_j']
    -- Now verify all 5 hypotheses of `pStar_forces_homogForSeq` in `M₁` for `(embedG d₀, embedG A_inf, embedG u_star, embedG r_star, embedG b_star, embedG tt_seq)`!
    have hd₁ : embedG ℙ₁ hG₁ d₀ ∈ₘ omegaM M₁ := embedG_omegaM ℙ₁ hG₁ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hd₀_om
    -- Helper: `r_star` and `b_star` are ground-model functions; evaluate `embedG` on them via `mkFuncM` wrappers in `M`!
    -- Even better: pass `embedG u_star`, `embedG r_star`, `embedG b_star`, `embedG tt_seq`?
    -- Wait: `(embedG u_star) ⬝ₘ embedG i₀` only needs `u_star` to be `IsFuncM` on `d₀` — wait: in `GoodReadyM`, `u_star`, `r_star`, `b_star`, `tt_seq`
    -- might not have `IsFuncM` recorded, so let's build clean `IsFuncM` wrappers `uWrap`, `rWrap`, `bWrap`, `ttWrap` in `M` (10 lines each), OR
    -- even simpler: `embedG_appM_any` — wait, `embedG` is an elementary embedding of `Δ₀` formulas? NO: `opairM i y ∈ₘ u` IS `Δ₀` (`embedG_mem_iff` + `embedG_opairM`),
    -- so if `u` has a unique value `y` at `i` in `M`, does `embedG u` have the same unique value `embedG y` at `embedG i`?
    -- YES!! For ANY `f, a : M`: `opairM (embedG a) y' ∈ₘ embedG f ↔ ∃ y, y' = embedG y ∧ opairM a y ∈ₘ f`!!
    -- SO **`embedG ℙ₁ hG₁ (f ⬝ₘ a) = (embedG ℙ₁ hG₁ f ⬝ₘ embedG ℙ₁ hG₁ a)` FOR EVERY `f, a : M` WITH ZERO `IsFuncM` HYPOTHESIS!!**
    have hembed_app_any : ∀ f a : M, (embedG ℙ₁ hG₁ f ⬝ₘ embedG ℙ₁ hG₁ a) = embedG ℙ₁ hG₁ (f ⬝ₘ a) := fun f a => by
      have hop_in : ∀ b : M₁, opairM (embedG ℙ₁ hG₁ a) b ∈ₘ embedG ℙ₁ hG₁ f →
          ∃ b₀ : M, b = embedG ℙ₁ hG₁ b₀ ∧ opairM a b₀ ∈ₘ f := fun b hb => by
        rcases (mem_embedG_iff ℙ₁ hG₁ _ f).mp hb with ⟨p, hpf, hp_eq⟩
        have h1 : b ∈ₘ pairM (embedG ℙ₁ hG₁ a) b := mem_pairM.mpr (Or.inr rfl)
        have h2 : pairM (embedG ℙ₁ hG₁ a) b ∈ₘ embedG ℙ₁ hG₁ p := hp_eq ▸ mem_pairM.mpr (Or.inr rfl)
        rcases (mem_embedG_iff ℙ₁ hG₁ _ p).mp h2 with ⟨q, _, hq_eq⟩
        rcases (mem_embedG_iff ℙ₁ hG₁ b q).mp (hq_eq ▸ h1) with ⟨b₀, _, rfl⟩
        rw [← embedG_opairM ℙ₁ hG₁] at hp_eq
        exact ⟨b₀, rfl, ((embedG_inj ℙ₁ hG₁).mp hp_eq) ▸ hpf⟩
      dsimp only [appM]
      have hiff : (∃ b : M₁, opairM (embedG ℙ₁ hG₁ a) b ∈ₘ embedG ℙ₁ hG₁ f ∧ ∀ b' : M₁, opairM (embedG ℙ₁ hG₁ a) b' ∈ₘ embedG ℙ₁ hG₁ f → b' = b) ↔
          (∃ b : M, opairM a b ∈ₘ f ∧ ∀ b' : M, opairM a b' ∈ₘ f → b' = b) := by
        constructor
        · rintro ⟨b, hb, hu⟩
          obtain ⟨b₀, rfl, hb₀f⟩ := hop_in b hb
          exact ⟨b₀, hb₀f, fun b' hb' => (embedG_inj ℙ₁ hG₁).mp (hu _ (embedG_opairM ℙ₁ hG₁ a b' ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hb'))⟩
        · rintro ⟨b, hb, hu⟩
          refine ⟨embedG ℙ₁ hG₁ b, embedG_opairM ℙ₁ hG₁ a b ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hb, fun b' hb' => ?_⟩
          obtain ⟨b₀, rfl, hb₀f⟩ := hop_in b' hb'
          exact congrArg (embedG ℙ₁ hG₁) (hu b₀ hb₀f)
      by_cases hM_ex : ∃ b : M, opairM a b ∈ₘ f ∧ ∀ b' : M, opairM a b' ∈ₘ f → b' = b
      · have hE_ex : ∃ b : ForcingExt ℙ₁ hG₁, opairM (embedG ℙ₁ hG₁ a) b ∈ₘ embedG ℙ₁ hG₁ f ∧
            ∀ b' : ForcingExt ℙ₁ hG₁, opairM (embedG ℙ₁ hG₁ a) b' ∈ₘ embedG ℙ₁ hG₁ f → b' = b := hiff.mpr hM_ex
        simp only [hM_ex, hE_ex, ↓reduceDIte]
        have hspM := Classical.choose_spec hM_ex
        have hspE := Classical.choose_spec hE_ex
        exact (hspE.2 (embedG ℙ₁ hG₁ (Classical.choose hM_ex))
          (embedG_opairM ℙ₁ hG₁ a _ ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hspM.1)).symm
      · have hE_not : ¬ ∃ b : ForcingExt ℙ₁ hG₁, opairM (embedG ℙ₁ hG₁ a) b ∈ₘ embedG ℙ₁ hG₁ f ∧
            ∀ b' : ForcingExt ℙ₁ hG₁, opairM (embedG ℙ₁ hG₁ a) b' ∈ₘ embedG ℙ₁ hG₁ f → b' = b :=
          fun h => hM_ex (hiff.mp h)
        simp only [hM_ex, hE_not, ↓reduceDIte]
        exact (embedG_emptyM ℙ₁ hG₁).symm
    -- Also helper: `embedG ℙ₁ hG₁` preserves `restrictM` and `snocSeqM`!
    have hembed_res : ∀ f X : M, restrictM (embedG ℙ₁ hG₁ f) (embedG ℙ₁ hG₁ X) = embedG ℙ₁ hG₁ (restrictM f X) := fun f X =>
      extM fun z => by
        rw [mem_restrictM]; rw [mem_embedG_iff ℙ₁ hG₁ z (restrictM f X)]
        constructor
        · rintro ⟨hzf, a, haX, b, rfl⟩
          rcases (mem_embedG_iff ℙ₁ hG₁ a X).mp haX with ⟨a₀, ha₀X, rfl⟩
          rcases (mem_embedG_iff ℙ₁ hG₁ _ f).mp hzf with ⟨p, hpf, hp_eq⟩
          have h1 : b ∈ₘ pairM (embedG ℙ₁ hG₁ a₀) b := mem_pairM.mpr (Or.inr rfl)
          have h2 : pairM (embedG ℙ₁ hG₁ a₀) b ∈ₘ embedG ℙ₁ hG₁ p := hp_eq ▸ mem_pairM.mpr (Or.inr rfl)
          rcases (mem_embedG_iff ℙ₁ hG₁ _ p).mp h2 with ⟨q, _, hq_eq⟩
          rcases (mem_embedG_iff ℙ₁ hG₁ b q).mp (hq_eq ▸ h1) with ⟨b₀, _, rfl⟩
          rw [← embedG_opairM ℙ₁ hG₁] at hp_eq
          exact ⟨opairM a₀ b₀, mem_restrictM.mpr ⟨((embedG_inj ℙ₁ hG₁).mp hp_eq) ▸ hpf, a₀, ha₀X, b₀, rfl⟩, (embedG_opairM ℙ₁ hG₁ a₀ b₀).symm⟩
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hpf, a₀, ha₀X, b₀, rfl⟩ := mem_restrictM.mp hp
          exact ⟨(embedG_mem_iff ℙ₁ hG₁).mpr hpf, embedG ℙ₁ hG₁ a₀, (embedG_mem_iff ℙ₁ hG₁).mpr ha₀X, embedG ℙ₁ hG₁ b₀, embedG_opairM ℙ₁ hG₁ a₀ b₀⟩
    have hembed_snoc : ∀ j γp x : M,
        snocSeqM (embedG ℙ₁ hG₁ j) (embedG ℙ₁ hG₁ γp) (embedG ℙ₁ hG₁ x) = embedG ℙ₁ hG₁ (snocSeqM j γp x) := fun j γp x => by
      dsimp only [snocSeqM]
      apply extM; intro z
      rw [mem_insertM]; rw [mem_embedG_iff ℙ₁ hG₁ z (insertM (opairM j x) γp)]
      constructor
      · rintro (rfl | hz)
        · exact ⟨opairM j x, mem_insertM.mpr (Or.inl rfl), (embedG_opairM ℙ₁ hG₁ j x).symm⟩
        · rcases (mem_embedG_iff ℙ₁ hG₁ z γp).mp hz with ⟨z₀, hz₀, rfl⟩
          exact ⟨z₀, mem_insertM.mpr (Or.inr hz₀), rfl⟩
      · rintro ⟨z₀, hz₀, rfl⟩
        rcases mem_insertM.mp hz₀ with rfl | hzγ
        · exact Or.inl (embedG_opairM ℙ₁ hG₁ j x)
        · exact Or.inr ((embedG_mem_iff ℙ₁ hG₁).mpr hzγ)
    -- Helper: `mkFuncM (embedG j) (fun i => κ_seq ⬝ₘ addM (embedG d₀) i) = embedG (restrictM γ₀ j)` when `j ∈ₘ succOrdM m`!
    have hγTail_eq : ∀ {m γ₀ j : M}, m ∈ₘ omegaM M → γ₀ ∈ₘ incTuplesM (succOrdM m) A_lim →
        (∀ i : M, i ∈ₘ succOrdM m → (κ_seq ⬝ₘ addM (embedG ℙ₁ hG₁ d₀) (embedG ℙ₁ hG₁ i)) = embedG ℙ₁ hG₁ (γ₀ ⬝ₘ i)) →
        j ∈ₘ succOrdM m →
        mkFuncM (embedG ℙ₁ hG₁ j) (DefFn1.comp (DefFn2.fix_left defFn2_addM (embedG ℙ₁ hG₁ d₀)) (DefFn2.fix_left defFn2_appM κ_seq)) =
          embedG ℙ₁ hG₁ (restrictM γ₀ j) := by
      intro m γ₀ j hm hγ₀ hval hj
      have hj_sub : j ⊆ₘ succOrdM m := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)).1 j hj
      have hres_fn := isFuncM_restrict (mem_incTuplesM.mp hγ₀).1 hj_sub
      apply extM; intro z
      rw [mem_mkFuncM, mem_embedG_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases (mem_embedG_iff ℙ₁ hG₁ i j).mp hi with ⟨i₀, hi₀, rfl⟩
        rw [hval i₀ (hj_sub i₀ hi₀), ← embedG_opairM ℙ₁ hG₁]
        exact ⟨opairM i₀ (γ₀ ⬝ₘ i₀), mem_restrictM.mpr ⟨opairM_appM_mem (mem_incTuplesM.mp hγ₀).1 (hj_sub i₀ hi₀), i₀, hi₀, _, rfl⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨hpγ, i₀, hi₀, y₀, rfl⟩ := mem_restrictM.mp hp
        have hy_eq : y₀ = (γ₀ ⬝ₘ i₀) := (appM_eq_of_mem (mem_incTuplesM.mp hγ₀).1 hpγ).symm
        refine ⟨embedG ℙ₁ hG₁ i₀, (embedG_mem_iff ℙ₁ hG₁).mpr hi₀, ?_⟩
        rw [hval i₀ (hj_sub i₀ hi₀), ← hy_eq, embedG_opairM ℙ₁ hG₁]
    -- Now invoke `pStar_forces_homogForSeq` in `M₁`!
    obtain ⟨p_star, hp_star_P, hp_star_le_q0, hp_star_for⟩ :=
      pStar_forces_homogForSeq hκ_seq hfdot hq0_P hq0_func hd₁
        (A₀ := embedG ℙ₁ hG₁ A_inf) (u_star := embedG ℙ₁ hG₁ u_star)
        (r_star := embedG ℙ₁ hG₁ r_star) (b_star := embedG ℙ₁ hG₁ b_star) (tt_seq := embedG ℙ₁ hG₁ tt_seq)
        -- (1) Cofinality of `embedG A_inf` in `κ_seq ⬝ₘ (d + i)`!
        (fun i α hi hα => by
          rw [← embedG_omegaM ℙ₁ hG₁] at hi
          rcases (mem_embedG_iff ℙ₁ hG₁ i (omegaM M)).mp hi with ⟨i₀, hi₀, rfl⟩
          obtain ⟨γ₀, hγ₀_inc, hγ₀_val, _⟩ := htail_in_G₁ i₀ hi₀
          rw [hγ₀_val i₀ (mem_succOrdM.mpr (Or.inl rfl))] at hα ⊢
          rcases (mem_embedG_iff ℙ₁ hG₁ α _).mp hα with ⟨α₀, hα₀, rfl⟩
          have hγi_Alim : (γ₀ ⬝ₘ i₀) ∈ₘ A_lim := appM_mem (mem_incTuplesM.mp hγ₀_inc).1 (mem_succOrdM.mpr (Or.inl rfl))
          obtain ⟨x₀, hx₀A, hαx, hxlt⟩ := (mem_limSetM.mp (hAlim_subLim _ hγi_Alim)).2 α₀ hα₀
          have hα_sub_x : α₀ ⊆ₘ x₀ := (isOrdinalM_mem hκ.1.1 (mem_inaccGtM.mp (hAinf_inacc _ hx₀A)).1).1 _ hαx
          exact ⟨embedG ℙ₁ hG₁ x₀, (embedG_mem_iff ℙ₁ hG₁).mpr hx₀A, (embedG_subM ℙ₁ hG₁).mpr hα_sub_x, (embedG_mem_iff ℙ₁ hG₁).mpr hxlt⟩)
        -- (2) `u_star` extends `q0` on `d`!
        (fun i hi => by
          rcases (mem_embedG_iff ℙ₁ hG₁ i d₀).mp hi with ⟨i₀, hi₀, rfl⟩
          obtain ⟨hlevy_i, hfor_i⟩ := hu_star_sp i₀ hi₀
          rw [hlam_base_eq i₀ hi₀, hprikry_s₁.1 i₀ hi₀, hembed_app_any u_star i₀]
          have hsp := baseCoordLam_spec hκ hs₁ hi₀
          have hs_iso := ordCollapseM_fin_dom hκ.1.1 (subM_trans (mem_finSubM.mp hs₁).1 (sepM_sub _)) (mem_finSubM.mp hs₁).2
          have hσi_in := mem_inaccGtM.mp ((mem_finSubM.mp hs₁).1 _ (appM_mem hs_iso.2.1.1.1 hi₀))
          refine ⟨(prikry_embedG_isLevyCond hκ hωκ hU hG₁ hsp.1.1 (hκ.1.1.1 _ hσi_in.1 _ hsp.2.2.2)
            hσi_in.2.1.1.1.1.1 hσi_in.1).mpr hlevy_i, ?_⟩
          have hreal := (truth_lemma ℙ₁ hG₁ extCoordSubF
            ![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i₀, isPName_checkM ℙ₁ _⟩,
              ⟨checkM ℙ₁ (u_star ⬝ₘ i₀), isPName_checkM ℙ₁ _⟩]).mpr ⟨opairM s₁ A_lim, hq_ready_G₁, by
                convert hfor_i using 1; funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l⟩
          have hvec : (fun l : Fin 3 => mkExt ℙ₁ hG₁
              (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ i₀, isPName_checkM ℙ₁ _⟩,
                ⟨checkM ℙ₁ (u_star ⬝ₘ i₀), isPName_checkM ℙ₁ _⟩] l)) =
              ![q0, embedG ℙ₁ hG₁ i₀, embedG ℙ₁ hG₁ (u_star ⬝ₘ i₀)] := by
            funext l; refine Fin.cases hτ_q0_eq (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
          rw [hvec, realize_extCoordSubF] at hreal
          obtain ⟨c, hc_q0, hc_sub⟩ := hreal
          have hq0_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hq0_P
          rwa [appM_eq_of_mem hq0_sl.1 hc_q0])
        -- (3) `r_star` extends `q0` on `d + j`!
        (fun j hj => by
          rw [← embedG_omegaM ℙ₁ hG₁] at hj
          rcases (mem_embedG_iff ℙ₁ hG₁ j (omegaM M)).mp hj with ⟨j₀, hj₀, rfl⟩
          obtain ⟨γ₀, hγ₀_inc, hγ₀_val, hγ₀_G₁⟩ := htail_in_G₁ j₀ hj₀
          obtain ⟨hlevy_r, hfor_r⟩ := (hseg_sp j₀ γ₀ hj₀ hγ₀_inc).1 j₀ (mem_succOrdM.mpr (Or.inl rfl))
          dsimp only
          rw [hγTail_eq hj₀ hγ₀_inc hγ₀_val (mem_succOrdM.mpr (Or.inl rfl)),
              hlam_tail_eq hj₀ hγ₀_inc hγ₀_val j₀ (mem_succOrdM.mpr (Or.inl rfl)),
              hγ₀_val j₀ (mem_succOrdM.mpr (Or.inl rfl)),
              hembed_app_any r_star j₀, hembed_app_any (r_star ⬝ₘ j₀) (restrictM γ₀ j₀)]
          have hγ₀_inacc : γ₀ ∈ₘ incTuplesM (succOrdM j₀) (inaccGtM κ) :=
            mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ₀_inc).1 (subM_trans hAlim_subAinf hAinf_inacc), (mem_incTuplesM.mp hγ₀_inc).2⟩
          have hd_lam := baseLam_spec hκ hs₁
          have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hj₀) hγ₀_inacc (mem_succOrdM.mpr (Or.inl rfl))
          have hlam_lt := lamTail_lt_entry (fun α hα => by
            rcases mem_ranM.mp hα with ⟨l, hl⟩
            have hαAlim : α ∈ₘ A_lim := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ₀_inc).1.1 _ hl)).2
            exact hd_lam.2.2 α (hAinf_inacc α (hAlim_subAinf α hαAlim)) (fun x hx => hall_s₁ x α hx hαAlim))
            (mem_omegaM_succ hj₀) hγ₀_inacc (mem_succOrdM.mpr (Or.inl rfl))
          have hγj_in := mem_inaccGtM.mp (hAinf_inacc _ (hAlim_subAinf _ (appM_mem (mem_incTuplesM.mp hγ₀_inc).1 (mem_succOrdM.mpr (Or.inl rfl)))))
          refine ⟨(prikry_embedG_isLevyCond hκ hωκ hU hG₁ hlam_reg.1 (hκ.1.1.1 _ hγj_in.1 _ hlam_lt)
            hγj_in.2.1.1.1.1.1 hγj_in.1).mpr hlevy_r, ?_⟩
          have hreal := (truth_lemma ℙ₁ hG₁ extCoordSubF
            ![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ (addM d₀ j₀), isPName_checkM ℙ₁ _⟩,
              ⟨checkM ℙ₁ ((r_star ⬝ₘ j₀) ⬝ₘ restrictM γ₀ j₀), isPName_checkM ℙ₁ _⟩]).mpr ⟨_, hγ₀_G₁, by
                convert hfor_r using 1; funext l; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l⟩
          have hvec : (fun l : Fin 3 => mkExt ℙ₁ hG₁
              (![⟨τ_q0, hτ_q0⟩, ⟨checkM ℙ₁ (addM d₀ j₀), isPName_checkM ℙ₁ _⟩,
                ⟨checkM ℙ₁ ((r_star ⬝ₘ j₀) ⬝ₘ restrictM γ₀ j₀), isPName_checkM ℙ₁ _⟩] l)) =
              ![q0, embedG ℙ₁ hG₁ (addM d₀ j₀), embedG ℙ₁ hG₁ ((r_star ⬝ₘ j₀) ⬝ₘ restrictM γ₀ j₀)] := by
            funext l; refine Fin.cases hτ_q0_eq (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))) l
          rw [hvec, realize_extCoordSubF] at hreal
          obtain ⟨c, hc_q0, hc_sub⟩ := hreal
          have hq0_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hq0_P
          rw [← embedG_addM ℙ₁ hG₁ hd₀_om hj₀, appM_eq_of_mem hq0_sl.1 hc_q0]
          exact hc_sub)
        -- (4) `b_star` restricts below `x` to `r_star`!
        (fun j x hj hxA hxlt hxgt => by
          rw [← embedG_omegaM ℙ₁ hG₁] at hj
          rcases (mem_embedG_iff ℙ₁ hG₁ j (omegaM M)).mp hj with ⟨j₀, hj₀, rfl⟩
          rcases (mem_embedG_iff ℙ₁ hG₁ x A_inf).mp hxA with ⟨x₀, hx₀A, rfl⟩
          obtain ⟨γ₀, hγ₀_inc, hγ₀_val, _⟩ := htail_in_G₁ j₀ hj₀
          dsimp only
          rw [hγTail_eq hj₀ hγ₀_inc hγ₀_val (mem_succOrdM.mpr (Or.inl rfl)),
              hlam_tail_eq hj₀ hγ₀_inc hγ₀_val j₀ (mem_succOrdM.mpr (Or.inl rfl)),
              hγ₀_val j₀ (mem_succOrdM.mpr (Or.inl rfl)),
              hembed_snoc j₀ (restrictM γ₀ j₀) x₀,
              hembed_app_any b_star j₀, hembed_app_any (b_star ⬝ₘ j₀) (snocSeqM j₀ (restrictM γ₀ j₀) x₀),
              hembed_app_any r_star j₀, hembed_app_any (r_star ⬝ₘ j₀) (restrictM γ₀ j₀)]
          have hj₀_sub : j₀ ⊆ₘ succOrdM j₀ := fun z hz => mem_succOrdM.mpr (Or.inr hz)
          have hγ₀_Ainf : γ₀ ∈ₘ incTuplesM (succOrdM j₀) A_inf :=
            mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ₀_inc).1 hAlim_subAinf, (mem_incTuplesM.mp hγ₀_inc).2⟩
          have hres_inc : IsStrictIncSeqM j₀ A_inf (restrictM γ₀ j₀) :=
            ⟨isFuncM_restrict (mem_incTuplesM.mp hγ₀_Ainf).1 hj₀_sub, fun i₁ i₂ h₁ h₂ h12 => by
              rw [appM_restrict (mem_incTuplesM.mp hγ₀_Ainf).1 hj₀_sub h₁, appM_restrict (mem_incTuplesM.mp hγ₀_Ainf).1 hj₀_sub h₂]
              exact (mem_incTuplesM.mp hγ₀_Ainf).2 i₁ i₂ (hj₀_sub i₁ h₁) (hj₀_sub i₂ h₂) h12⟩
          have hγx_inc : snocSeqM j₀ (restrictM γ₀ j₀) x₀ ∈ₘ incTuplesM (succOrdM j₀) A_inf :=
            mem_incTuplesM.mpr (snocSeqM_strictInc hj₀ hres_inc hx₀A fun i hi => by
              rw [appM_restrict (mem_incTuplesM.mp hγ₀_Ainf).1 hj₀_sub hi]
              have h := hxgt (embedG ℙ₁ hG₁ i) ((embedG_mem_iff ℙ₁ hG₁).mpr hi)
              rw [hγ₀_val i (hj₀_sub i hi)] at h
              exact (embedG_mem_iff ℙ₁ hG₁).mp h)
          have hres_sn : restrictM (snocSeqM j₀ (restrictM γ₀ j₀) x₀) j₀ = restrictM γ₀ j₀ :=
            isFuncM_ext (isFuncM_restrict (mem_incTuplesM.mp hγx_inc).1 hj₀_sub) hres_inc.1 fun i hi => by
              rw [appM_restrict (mem_incTuplesM.mp hγx_inc).1 hj₀_sub hi, appM_snocSeqM_lt hj₀ hres_inc.1 hx₀A hi]
          have hlam_eq : lamTail (baseLam s₁) (snocSeqM j₀ (restrictM γ₀ j₀) x₀) j₀ = lamTail (baseLam s₁) γ₀ j₀ :=
            lamTail_eq_of_agree hj₀ fun i hi => by
              rw [appM_snocSeqM_lt hj₀ hres_inc.1 hx₀A hi, appM_restrict (mem_incTuplesM.mp hγ₀_Ainf).1 hj₀_sub hi]
          have hrb := hrb_star_sp j₀ (snocSeqM j₀ (restrictM γ₀ j₀) x₀) hj₀ hγx_inc
          rw [hres_sn, appM_snocSeqM_last hj₀ hres_inc.1 hx₀A, hlam_eq] at hrb
          have hx₀_lt : x₀ ∈ₘ (γ₀ ⬝ₘ j₀) := by
            rw [hγ₀_val j₀ (mem_succOrdM.mpr (Or.inl rfl))] at hxlt
            exact (embedG_mem_iff ℙ₁ hG₁).mp hxlt
          have hγj_Ainf : (γ₀ ⬝ₘ j₀) ∈ₘ A_inf := hAlim_subAinf _ (appM_mem (mem_incTuplesM.mp hγ₀_inc).1 (mem_succOrdM.mpr (Or.inl rfl)))
          have hγ₀_inacc : γ₀ ∈ₘ incTuplesM (succOrdM j₀) (inaccGtM κ) :=
            mem_incTuplesM.mpr ⟨isFuncM_cod_mono (mem_incTuplesM.mp hγ₀_Ainf).1 hAinf_inacc, (mem_incTuplesM.mp hγ₀_Ainf).2⟩
          have hd_lam := baseLam_spec hκ hs₁
          have hlam_reg := lamTail_isRegular hd_lam.1 (mem_omegaM_succ hj₀) hγ₀_inacc (mem_succOrdM.mpr (Or.inl rfl))
          have hlam_lt := lamTail_lt_entry (fun α hα => by
            rcases mem_ranM.mp hα with ⟨l, hl⟩
            have hαAlim : α ∈ₘ A_lim := (opairM_mem_prodM.mp ((mem_incTuplesM.mp hγ₀_inc).1.1 _ hl)).2
            exact hd_lam.2.2 α (hAinf_inacc α (hAlim_subAinf α hαAlim)) (fun y hy => hall_s₁ y α hy hαAlim))
            (mem_omegaM_succ hj₀) hγ₀_inacc (mem_succOrdM.mpr (Or.inl rfl))
          have hγj_in := mem_inaccGtM.mp (hAinf_inacc _ hγj_Ainf)
          refine ⟨(prikry_embedG_isLevyCond hκ hωκ hU hG₁ hlam_reg.1 (hκ.1.1.1 _ hγj_in.1 _ hlam_lt)
            hγj_in.2.1.1.1.1.1 hγj_in.1).mpr (hrb.2 _ hγj_Ainf hx₀_lt), ?_⟩
          rw [← embedG_prodM ℙ₁ hG₁, hembed_res, hrb.1])
        -- (5) Decision forcing `hdec_forces`!
        (fun m x_seq I hm hx_fn hx_ord hI r hr_P hr_u hr_b hr_tail => by
          rw [← embedG_omegaM ℙ₁ hG₁] at hm
          rcases (mem_embedG_iff ℙ₁ hG₁ m (omegaM M)).mp hm with ⟨m₀, hm₀, rfl⟩
          obtain ⟨γ₀, hγ₀_inc, hγ₀_val, hγ₀_G₁⟩ := htail_in_G₁ m₀ hm₀
          -- Pull `x_seq : embedG (succOrdM m₀) → embedG A_inf` and `I ⊆ₘ embedG (succOrdM m₀)` back to `M`!
          rw [← embedG_succOrdM ℙ₁ hG₁] at hx_fn hx_ord hI hr_b
          have hsm_lt_κ : CardLtM (succOrdM m₀) κ :=
            cardLtM_of_mem_cardinal hκ (hκ.1.1.1 _ hωκ _ (mem_omegaM_succ hm₀))
          have hx_bd : IsFuncM x_seq (embedG ℙ₁ hG₁ (succOrdM m₀)) (embedG ℙ₁ hG₁ (γ₀ ⬝ₘ m₀)) := by
            refine ⟨fun p hp => ?_, fun j hj => ?_⟩
            · rcases mem_prodM.mp (hx_fn.1 p hp) with ⟨j, hj, y, _, rfl⟩
              have hy_eq : y = (x_seq ⬝ₘ j) := (appM_eq_of_mem hx_fn hp).symm
              rcases (mem_embedG_iff ℙ₁ hG₁ j (succOrdM m₀)).mp hj with ⟨j₀, hj₀, rfl⟩
              have hlt1 := (hx_ord (embedG ℙ₁ hG₁ j₀) hj).1
              rw [hγ₀_val j₀ hj₀] at hlt1
              refine opairM_mem_prodM.mpr ⟨hj, ?_⟩
              rw [hy_eq]
              rcases mem_succOrdM.mp hj₀ with rfl | hlt
              · exact hlt1
              · have hγm_ord : IsOrdinalM (embedG ℙ₁ hG₁ (γ₀ ⬝ₘ m₀)) :=
                  (embedG_isOrdinalM ℙ₁ hG₁).mpr (mem_inaccGtM.mp (hAinf_inacc _ (hAlim_subAinf _ (appM_mem (mem_incTuplesM.mp hγ₀_inc).1 (mem_succOrdM.mpr (Or.inl rfl)))))).2.1.1.1.1.1
                exact hγm_ord.1 _ ((embedG_mem_iff ℙ₁ hG₁).mpr ((mem_incTuplesM.mp hγ₀_inc).2 j₀ m₀ hj₀ (mem_succOrdM.mpr (Or.inl rfl)) hlt)) _ hlt1
            · obtain ⟨y, _, hjy, huniq⟩ := hx_fn.2 j hj
              have hy_eq : y = (x_seq ⬝ₘ j) := (appM_eq_of_mem hx_fn hjy).symm
              rcases (mem_embedG_iff ℙ₁ hG₁ j (succOrdM m₀)).mp hj with ⟨j₀, hj₀, rfl⟩
              have hlt1 := (hx_ord (embedG ℙ₁ hG₁ j₀) hj).1
              rw [hγ₀_val j₀ hj₀] at hlt1
              refine ⟨y, ?_, hjy, huniq⟩
              rw [hy_eq]
              rcases mem_succOrdM.mp hj₀ with rfl | hlt
              · exact hlt1
              · have hγm_ord : IsOrdinalM (embedG ℙ₁ hG₁ (γ₀ ⬝ₘ m₀)) :=
                  (embedG_isOrdinalM ℙ₁ hG₁).mpr (mem_inaccGtM.mp (hAinf_inacc _ (hAlim_subAinf _ (appM_mem (mem_incTuplesM.mp hγ₀_inc).1 (mem_succOrdM.mpr (Or.inl rfl)))))).2.1.1.1.1.1
                exact hγm_ord.1 _ ((embedG_mem_iff ℙ₁ hG₁).mpr ((mem_incTuplesM.mp hγ₀_inc).2 j₀ m₀ hj₀ (mem_succOrdM.mpr (Or.inl rfl)) hlt)) _ hlt1
          have hγm_κ : (γ₀ ⬝ₘ m₀) ∈ₘ κ := (mem_inaccGtM.mp (hAinf_inacc _ (hAlim_subAinf _ (appM_mem (mem_incTuplesM.mp hγ₀_inc).1 (mem_succOrdM.mpr (Or.inl rfl)))))).1
          obtain ⟨x_seq₀, hx₀_bd, hx_eq⟩ := prikry_no_new_bounded_func hκ hωκ hU hG₁ hsm_lt_κ (cardLtM_of_mem_cardinal hκ hγm_κ) hx_bd
          obtain ⟨I₀, hI₀_sub, hI_eq⟩ := prikry_no_new_bounded_subset hκ hωκ hU hG₁ hsm_lt_κ (mem_powersetM.mp hI)
          have hx₀_Ainf : IsFuncM x_seq₀ (succOrdM m₀) A_inf :=
            (embedG_isFuncM ℙ₁ hG₁).mp (hx_eq ▸ hx_fn)
          have hx₀_ord : ∀ j : M, j ∈ₘ succOrdM m₀ →
              (x_seq₀ ⬝ₘ j) ∈ₘ (γ₀ ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (γ₀ ⬝ₘ j') ∈ₘ (x_seq₀ ⬝ₘ j) := fun j hj => by
            have h := hx_ord (embedG ℙ₁ hG₁ j) ((embedG_mem_iff ℙ₁ hG₁).mpr hj)
            rw [hx_eq, embedG_appM ℙ₁ hG₁ hx₀_Ainf hj, hγ₀_val j hj] at h
            refine ⟨(embedG_mem_iff ℙ₁ hG₁).mp h.1, fun j' hj' => ?_⟩
            have hj'_sm := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm₀)).1 j hj j' hj'
            have h2 := h.2 (embedG ℙ₁ hG₁ j') ((embedG_mem_iff ℙ₁ hG₁).mpr hj')
            rw [hγ₀_val j' hj'_sm] at h2
            exact (embedG_mem_iff ℙ₁ hG₁).mp h2
          obtain ⟨u_head, x_img, hu_head_iff, hx_img_iff, hfor_dec⟩ :=
            (hseg_sp m₀ γ₀ hm₀ hγ₀_inc).2 x_seq₀ I₀ hx₀_Ainf hx₀_ord (mem_powersetM.mpr hI₀_sub)
          -- Evaluate `hfor_dec` in `M₁` via `truth_lemma` at `G₁`!
          let tupD : Fin (7 + k) → PName ℙ₁ :=
            Fin.append ![⟨checkM ℙ₁ x_img, isPName_checkM ℙ₁ _⟩,
                         ⟨checkM ℙ₁ u_head, isPName_checkM ℙ₁ _⟩,
                         ⟨checkM ℙ₁ ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀), isPName_checkM ℙ₁ _⟩,
                         ⟨τ_q0, hτ_q0⟩, ⟨τ_P₂_P, hτ_P₂_P⟩,
                         ⟨checkM ℙ₁ (omegaM M), isPName_checkM ℙ₁ _⟩,
                         ⟨checkM ℙ₁ (addM d₀ (succOrdM m₀)), isPName_checkM ℙ₁ _⟩] τ_ps_pn
          have hreal := (truth_lemma ℙ₁ hG₁ (decMemF φ_dec) tupD).mpr ⟨_, hγ₀_G₁, by
            convert hfor_dec using 1; funext l; refine Fin.addCases (fun a => ?_) (fun b => ?_) l
            · simp only [tupD, Fin.append_left]
              refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
                (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l' => l'.elim0))))))) a
            · simp only [tupD, Fin.append_right]; rfl⟩
          have hvecD : (fun l : Fin (7 + k) => mkExt ℙ₁ hG₁ (tupD l)) =
              Fin.append ![embedG ℙ₁ hG₁ x_img, embedG ℙ₁ hG₁ u_head,
                           embedG ℙ₁ hG₁ ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀), q0, ℙ₂.P, omegaM M₁,
                           embedG ℙ₁ hG₁ (addM d₀ (succOrdM m₀))] ps := by
            funext l; refine Fin.addCases (fun a => ?_) (fun b => ?_) l
            · simp only [tupD, Fin.append_left]
              refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases hτ_q0_eq
                (Fin.cases hτ_P₂_eq (Fin.cases (embedG_omegaM ℙ₁ hG₁) (Fin.cases rfl (fun l' => l'.elim0))))))) a
            · simp only [tupD, Fin.append_right]; exact hτ_ps_eq b
          rw [hvecD, realize_decMemF] at hreal
          obtain ⟨r₀, hr₀_P₂, hr₀_lt, hr₀_ge, hφ_r₀⟩ := hreal
          -- By `hφ_dec`, `r₀` forces `appCheckFormula` on `(embedG x_img, embedG ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀))`!
          have hr₀_for : Forces ℙ₂ r₀ appCheckFormula
              ![fdot, checkM ℙ₂ (embedG ℙ₁ hG₁ x_img), checkM ℙ₂ (embedG ℙ₁ hG₁ ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀))] :=
            (hφ_dec ![r₀, embedG ℙ₁ hG₁ x_img, embedG ℙ₁ hG₁ ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀)]).mpr hφ_r₀
          -- Show `embedG x_img = imageM I (x_seq ⬝ₘ ·)`, `embedG ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀) = (embedG tt_seq ⬝ₘ embedG m₀) ⬝ₘ I`,
          -- AND `ple ℙ₂ r r₀`!
          have hximg_eq : embedG ℙ₁ hG₁ x_img = imageM I (DefFn2.fix_left defFn2_appM x_seq) := extM fun a => by
            rw [mem_embedG_iff, mem_imageM]
            constructor
            · rintro ⟨a₀, ha₀, rfl⟩
              obtain ⟨j₀, hj₀, rfl⟩ := (hx_img_iff a₀).mp ha₀
              refine ⟨embedG ℙ₁ hG₁ j₀, hI_eq ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hj₀, ?_⟩
              rw [hx_eq, embedG_appM ℙ₁ hG₁ hx₀_Ainf (hI₀_sub j₀ hj₀)]
            · rintro ⟨j, hjI, rfl⟩
              rcases (mem_embedG_iff ℙ₁ hG₁ j I₀).mp (hI_eq ▸ hjI) with ⟨j₀, hj₀, rfl⟩
              refine ⟨x_seq₀ ⬝ₘ j₀, (hx_img_iff _).mpr ⟨j₀, hj₀, rfl⟩, ?_⟩
              rw [hx_eq, embedG_appM ℙ₁ hG₁ hx₀_Ainf (hI₀_sub j₀ hj₀)]
          have htt_eq : embedG ℙ₁ hG₁ ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀) = ((embedG ℙ₁ hG₁ tt_seq ⬝ₘ embedG ℙ₁ hG₁ m₀) ⬝ₘ I) := by
            rw [hI_eq, hembed_app_any tt_seq m₀, hembed_app_any (tt_seq ⬝ₘ m₀) I₀]
          have hr_le_r₀ : ple ℙ₂ r r₀ := by
            dsimp only [ℙ₂, levyProdPoset]
            rw [ple_levySlicePoset_iff hκ_seq (subM_refl _) hr_P hr₀_P₂]
            have hr₀_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hr₀_P₂
            have hq0_sl := (mem_levySlicePoset_iff hκ_seq (subM_refl _)).mp hq0_P
            intro i hi
            by_cases hiN : i ∈ₘ embedG ℙ₁ hG₁ (addM d₀ (succOrdM m₀))
            · have hr₀_uh : opairM i (r₀ ⬝ₘ i) ∈ₘ embedG ℙ₁ hG₁ u_head :=
                (hr₀_lt i hiN (r₀ ⬝ₘ i)).mp (opairM_appM_mem hr₀_sl.1 hi)
              rcases (mem_embedG_iff ℙ₁ hG₁ _ u_head).mp hr₀_uh with ⟨p, hp_uh, hp_eq⟩
              rcases (hu_head_iff p).mp hp_uh with ⟨hp_u, hfst_d⟩ | ⟨j₀, hj₀, rfl⟩
              · -- Base coordinate `i ∈ₘ embedG d₀`:
                rcases (mem_embedG_iff ℙ₁ hG₁ i _).mp hiN with ⟨i₀, hi₀, rfl⟩
                have hi₀_eq : fstM p = i₀ := by
                  have h1 : fstM (embedG ℙ₁ hG₁ p) = embedG ℙ₁ hG₁ i₀ := by rw [← hp_eq, fstM_opairM]
                  -- Since `hp_eq : opairM (embedG i₀) (r₀ ⬝ₘ embedG i₀) = embedG p`, `p` is an opair `opairM i₀ c₀`!
                  have h2 : (r₀ ⬝ₘ embedG ℙ₁ hG₁ i₀) ∈ₘ pairM (embedG ℙ₁ hG₁ i₀) (r₀ ⬝ₘ embedG ℙ₁ hG₁ i₀) := mem_pairM.mpr (Or.inr rfl)
                  have h3 : pairM (embedG ℙ₁ hG₁ i₀) (r₀ ⬝ₘ embedG ℙ₁ hG₁ i₀) ∈ₘ embedG ℙ₁ hG₁ p := hp_eq ▸ mem_pairM.mpr (Or.inr rfl)
                  rcases (mem_embedG_iff ℙ₁ hG₁ _ p).mp h3 with ⟨q, _, hq_eq⟩
                  rcases (mem_embedG_iff ℙ₁ hG₁ _ q).mp (hq_eq ▸ h2) with ⟨c₀, _, hc₀_eq⟩
                  rw [hc₀_eq, ← embedG_opairM ℙ₁ hG₁] at hp_eq
                  rw [← (embedG_inj ℙ₁ hG₁).mp hp_eq, fstM_opairM]
                have hi₀_d : i₀ ∈ₘ d₀ := hi₀_eq ▸ hfst_d
                have hu_base_i : (r₀ ⬝ₘ embedG ℙ₁ hG₁ i₀) = (embedG ℙ₁ hG₁ u_star ⬝ₘ embedG ℙ₁ hG₁ i₀) := by
                  have h1 : opairM (embedG ℙ₁ hG₁ i₀) (r₀ ⬝ₘ embedG ℙ₁ hG₁ i₀) ∈ₘ embedG ℙ₁ hG₁ u_star :=
                    hp_eq ▸ (embedG_mem_iff ℙ₁ hG₁).mpr hp_u
                  exact (appM_eq_of_mem ((embedG_isFuncM ℙ₁ hG₁).mpr hu_star_fn) h1).symm
                rw [hu_base_i]; exact hr_u (embedG ℙ₁ hG₁ i₀) ((embedG_mem_iff ℙ₁ hG₁).mpr hi₀_d)
              · -- Tail coordinate `i = addM (embedG d₀) (embedG j₀)`:
                rw [embedG_opairM ℙ₁ hG₁] at hp_eq
                obtain ⟨rfl, hr₀_eq⟩ := opairM_inj hp_eq
                have hj₀_om := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm₀) j₀ hj₀
                rw [hr₀_eq, embedG_addM ℙ₁ hG₁ hd₀_om hj₀_om]
                have hb_sub := hr_b (embedG ℙ₁ hG₁ j₀) ((embedG_mem_iff ℙ₁ hG₁).mpr hj₀)
                dsimp only at hb_sub
                rw [hγTail_eq hm₀ hγ₀_inc hγ₀_val hj₀, hx_eq, embedG_appM ℙ₁ hG₁ hx₀_Ainf hj₀,
                    hembed_snoc j₀ (restrictM γ₀ j₀) (x_seq₀ ⬝ₘ j₀),
                    hembed_app_any b_star j₀, hembed_app_any (b_star ⬝ₘ j₀) _] at hb_sub
                exact hb_sub
            · have hiN' : ¬ (i ∈ₘ addM (embedG ℙ₁ hG₁ d₀) (succOrdM (embedG ℙ₁ hG₁ m₀))) := by
                rwa [← embedG_succOrdM ℙ₁ hG₁, ← embedG_addM ℙ₁ hG₁ hd₀_om (mem_omegaM_succ hm₀)]
              have hr₀_q0 : opairM i (r₀ ⬝ₘ i) ∈ₘ q0 := (hr₀_ge i hi hiN (r₀ ⬝ₘ i)).mp (opairM_appM_mem hr₀_sl.1 hi)
              rw [← appM_eq_of_mem hq0_sl.1 hr₀_q0]
              exact hr_tail i hi hiN'
          rw [← hximg_eq, ← htt_eq]
          exact forces_le ℙ₂ hr_le_r₀ hr₀_for)
    exact ⟨p_star, (mem_sepM hD₂_def).mpr ⟨hp_star_P, hp_star_for⟩, ℙ₂.trans p_star q0 p hp_star_le_q0 hq0_le_p⟩
  -- Step 4: Intersect `D₂` with `G₂`, apply Truth Lemma + `homogForSeqM_implies_shiftedStarFor`!
  obtain ⟨r, hrG₂, hrD₂, _⟩ := hG₂.meets_denseBelow ℙ₂ hp₀G₂ hD₂_dense
  have hr_for := ((mem_sepM hD₂_def).mp hrD₂).2
  let tupH : Fin 3 → PName ℙ₂ :=
    ![⟨fdot, hfdot⟩, ⟨checkM ℙ₂ κ_seq, isPName_checkM ℙ₂ _⟩, ⟨checkM ℙ₂ (omegaM M₁), isPName_checkM ℙ₂ _⟩]
  have hvecH : (fun i : Fin 3 => mkExt ℙ₂ hG₂ (tupH i)) =
      ![mkExt ℙ₂ hG₂ ⟨fdot, hfdot⟩, embedG ℙ₂ hG₂ κ_seq, omegaM M₂] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases (embedG_omegaM ℙ₂ hG₂) (fun j => j.elim0))) i
  have hHom : HomogForSeqM (mkExt ℙ₂ hG₂ ⟨fdot, hfdot⟩) (embedG ℙ₂ hG₂ κ_seq) (omegaM M₂) := by
    have hreal := (truth_lemma ℙ₂ hG₂ homogForSeqFormula tupH).mpr ⟨r, hrG₂, by
      convert hr_for using 1; funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i⟩
    rwa [hvecH, realize_homogForSeqFormula] at hreal
  exact homogForSeqM_implies_shiftedStarFor hκ_seq hG₂ hf hHom

/-! ### 2. `E623M`, Positive Relative Consistency, and Unrefutability in `ZFC` -/

/-- The two-step Prikry + Levy-product generic extension `M₂` satisfies `E623M M₂`
(and hence `M₂ ⊨ E623_sentence`). -/
theorem prikry_levy_models_E623 [Countable M] {κ U : M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    {G₁ : Set M} (hG₁ : IsGenericFilter (prikryPoset hκ hωκ hU) G₁)
    {G₂ : Set (ForcingExt (prikryPoset hκ hωκ hU) hG₁)}
    (hG₂ : IsGenericFilter (levyProdPoset (prikrySeqM_isInaccSeqM hκ hωκ hU hG₁)) G₂) :
    ForcingExt (levyProdPoset (prikrySeqM_isInaccSeqM hκ hωκ hU hG₁)) hG₂ ⊨ E623_sentence :=
  models_E623_iff.mpr (shiftedStarPropertyM_implies_E623M (prikry_levy_shiftedStarPropertyM hκ hωκ hU hG₁ hG₂))

/-- **Direction 2 (Positive Relative Consistency of Erdős Problem #623)**:
assuming `ZFC + MC` is consistent, `ZFC + E623_sentence` is consistent! -/
theorem erdos623_consistent_pos :
    Consistent (insert MC_sentence ZFC) → Consistent (insert E623_sentence ZFC) := by
  intro hMC_cons
  have hZFC_sub : ZFC ⊆ insert MC_sentence ZFC := Set.subset_insert MC_sentence ZFC
  obtain ⟨M, _, _, _, hM_MC⟩ := exists_countable_model_of_consistent hZFC_sub hMC_cons
  have : M ⊨ ZFC := Theory.Model.mono hM_MC hZFC_sub
  have hMC : M ⊨ MC_sentence := Theory.realize_sentence_of_mem (insert MC_sentence ZFC) (Set.mem_insert _ _)
  obtain ⟨κ, hmeas⟩ := models_MC_iff.mp hMC
  obtain ⟨U, hU⟩ := exists_normal_ultrafilter hmeas
  let ℙ₁ := prikryPoset hmeas.1 hmeas.2.1 hU
  obtain ⟨G₁, _, hG₁⟩ := exists_generic_filter ℙ₁ ℙ₁.one_mem
  let M₁ := ForcingExt ℙ₁ hG₁
  let ℙ₂ := levyProdPoset (prikrySeqM_isInaccSeqM hmeas.1 hmeas.2.1 hU hG₁)
  obtain ⟨G₂, _, hG₂⟩ := exists_generic_filter ℙ₂ ℙ₂.one_mem
  let M₂ := ForcingExt ℙ₂ hG₂
  have hM₂_E623 : M₂ ⊨ E623_sentence := prikry_levy_models_E623 hmeas.1 hmeas.2.1 hU hG₁ hG₂
  have : M₂ ⊨ insert E623_sentence ZFC := by
    refine ⟨fun φ hφ => ?_⟩
    rcases Set.mem_insert_iff.mp hφ with rfl | hZ
    · exact hM₂_E623
    · exact Theory.realize_sentence_of_mem ZFC hZ
  exact consistent_of_model (insert E623_sentence ZFC) M₂

/-- **Direction 2 (Unrefutability of Erdős Problem #623 from `ZFC`)**:
assuming `ZFC + MC` is consistent, `ZFC` does not refute `E623_sentence`! -/
theorem erdos623_not_refutable :
    Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ ∼ E623_sentence) := by
  intro hMC_cons href
  have hpos := erdos623_consistent_pos hMC_cons
  obtain ⟨M⟩ := hpos
  have : M ⊨ ZFC := Theory.Model.mono (inferInstance : M ⊨ insert E623_sentence ZFC) (Set.subset_insert _ _)
  have hE : M ⊨ E623_sentence := Theory.realize_sentence_of_mem (insert E623_sentence ZFC) (Set.mem_insert _ _)
  have hnotE : M ⊨ ∼ E623_sentence := href.realize_sentence M
  exact (BoundedFormula.realize_not.mp hnotE) hE

end Collapse
end Erdos623
