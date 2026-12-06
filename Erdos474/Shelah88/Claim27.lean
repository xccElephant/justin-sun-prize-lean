/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.IndiscerniblesBuild

/-!
# `[Sh88]` Claim 2.7: Measurable-Cardinal Indiscernible Systems (`measurable_indiscernible_system`)

Proves `elim_one_block`, `regressive_below_block`, and the main theorem
`measurable_indiscernible_system`, completing the full proof of Claim 2.7 of Shelah (1988),
*Was Sierpiński right? I* (*Israel J. Math.* 62, §2, p. 368).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Finite Order-Preserving Replacement Helper -/

/-- Given finite `U ⊆ κ`, disjoint `M₁, M₂ ∈ finSubM κ` of equal cardinality, builds an
order-preserving bijection `g` on `U` that fixes `U \ M₁` and maps `M₁` order-preservingly
onto `M₂`, provided every element of `U \ M₁` has the exact same order relation to `M₁` and `M₂`. -/
private lemma mk_block_replace_map {κ U M₁ M₂ : M}
    (hκ : IsOrdinalM κ) (hU : U ⊆ₘ κ)
    (hM₁_sub : M₁ ⊆ₘ U) (hM₁_fin : IsFiniteM M₁)
    (hM₂_sub : M₂ ⊆ₘ κ) (hM₂_fin : IsFiniteM M₂)
    (hcard : cardM M₁ = cardM M₂)
    (hord : ∀ a b₁ b₂ : M, a ∈ₘ (U \ₘ M₁) → b₁ ∈ₘ M₁ → b₂ ∈ₘ M₂ →
      (a ∈ₘ b₁ ↔ a ∈ₘ b₂) ∧ (b₁ ∈ₘ a ↔ b₂ ∈ₘ a)) :
    ∃ g : M, IsFuncM g U κ ∧
      (∀ a : M, a ∈ₘ (U \ₘ M₁) → (g ⬝ₘ a) = a) ∧
      (∀ b : M, b ∈ₘ M₁ → (g ⬝ₘ b) ∈ₘ M₂) ∧
      (∀ x y : M, x ∈ₘ U → y ∈ₘ U → x ∈ₘ y → (g ⬝ₘ x) ∈ₘ (g ⬝ₘ y)) := by
  have hM₁_κ : M₁ ⊆ₘ κ := subM_trans hM₁_sub hU
  have hsp₁ := ordCollapseM_fin_dom hκ hM₁_κ hM₁_fin
  have hsp₂ := ordCollapseM_fin_dom hκ hM₂_sub hM₂_fin
  let φ := compM (ordCollapseM M₂) (invFuncM (ordCollapseM M₁) M₁) M₁
  have hφ_bij : IsBijM φ M₁ M₂ := by
    have hinv := isBijM_invFuncM hsp₁.2.1
    have hsp₂' : IsBijM (ordCollapseM M₂) (cardM M₁) M₂ := hcard ▸ hsp₂.2.1
    refine ⟨⟨isFuncM_compM hinv.1.1 hsp₂'.1.1, fun a ha b hb heq => ?_⟩, fun y hy => ?_⟩
    · rw [appM_compM hinv.1.1 hsp₂'.1.1 ha, appM_compM hinv.1.1 hsp₂'.1.1 hb] at heq
      exact hinv.1.2 a ha b hb (hsp₂'.1.2 _ (appM_mem hinv.1.1 ha) _ (appM_mem hinv.1.1 hb) heq)
    · obtain ⟨i, hi, hyi⟩ := hsp₂'.2 y hy
      obtain ⟨a, ha, hai⟩ := hinv.2 i hi
      exact ⟨a, ha, by rw [appM_compM hinv.1.1 hsp₂'.1.1 ha, hai, hyi]⟩
  have hφ_inc : ∀ b₁ b₂ : M, b₁ ∈ₘ M₁ → b₂ ∈ₘ M₁ → b₁ ∈ₘ b₂ → (φ ⬝ₘ b₁) ∈ₘ (φ ⬝ₘ b₂) := by
    intro b₁ b₂ hb₁ hb₂ h12
    have hinv := isBijM_invFuncM hsp₁.2.1
    have hsp₂' : IsFuncM (ordCollapseM M₂) (cardM M₁) M₂ := hcard ▸ hsp₂.2.1.1.1
    rw [appM_compM hinv.1.1 hsp₂' hb₁, appM_compM hinv.1.1 hsp₂' hb₂]
    set i₁ := invFuncM (ordCollapseM M₁) M₁ ⬝ₘ b₁
    set i₂ := invFuncM (ordCollapseM M₁) M₁ ⬝ₘ b₂
    have hi₁ : i₁ ∈ₘ cardM M₁ := appM_mem hinv.1.1 hb₁
    have hi₂ : i₂ ∈ₘ cardM M₁ := appM_mem hinv.1.1 hb₂
    have hi12 : i₁ ∈ₘ i₂ := by
      have heq1 : (ordCollapseM M₁ ⬝ₘ i₁) = b₁ := appM_invFuncM_right hsp₁.2.1 hb₁
      have heq2 : (ordCollapseM M₁ ⬝ₘ i₂) = b₂ := appM_invFuncM_right hsp₁.2.1 hb₂
      exact (hsp₁.2.2 i₁ i₂ hi₁ hi₂).mpr (by rw [heq1, heq2]; exact h12)
    exact (hsp₂.2.2 i₁ i₂ (hcard ▸ hi₁) (hcard ▸ hi₂)).mp hi12
  -- Glue `φ` on `M₁` with `id` on `U \ M₁`!
  have hg_rel : Def1 M (fun q =>
      (fstM q ∈ₘ M₁ ∧ opairM (fstM q) (sndM q) ∈ₘ φ) ∨ (fstM q ∈ₘ (U \ₘ M₁) ∧ sndM q = fstM q)) := by
    have h1 : Def1 M (fun q => fstM q ∈ₘ M₁ ∧ opairM (fstM q) (sndM q) ∈ₘ φ) := by
      have ha : Def1 M (fun q => fstM q ∈ₘ M₁) := Def1.comp_fn defFn1_fstM (Def1.mem_const M₁)
      have hb : Def1 M (fun q => opairM (fstM q) (sndM q) ∈ₘ φ) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2 ∧ opairM (xs 1) (xs 2) = xs 3 ∧ xs 3 ∈ₘ φ) :=
          (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
            ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
              ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
                ((Def1.mem_const φ).reindex (fun _ : Fin 1 => 3))))
        exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : fstM (xs 0) = a := h1; have h2' : sndM (xs 0) = b := h2
             have h3' : opairM a b = c := h3; have h4' : c ∈ₘ φ := h4
             rw [← h3', ← h1', ← h2'] at h4'; exact h4',
           fun h => ⟨fstM (xs 0), sndM (xs 0), opairM (fstM (xs 0)) (sndM (xs 0)), rfl, rfl, rfl, h⟩⟩
      exact ha.and hb
    have h2 : Def1 M (fun q => fstM q ∈ₘ (U \ₘ M₁) ∧ sndM q = fstM q) := by
      have ha : Def1 M (fun q => fstM q ∈ₘ (U \ₘ M₁)) := Def1.comp_fn defFn1_fstM (Def1.mem_const (U \ₘ M₁))
      have hb : Def1 M (fun q => sndM q = fstM q) := by
        have h2' : Definable M (fun xs : Fin 2 → M => sndM (xs 0) = xs 1 ∧ fstM (xs 0) = xs 1) :=
          defFn1_sndM.and defFn1_fstM
        exact (Definable.ex h2').iff_of_equiv fun xs =>
          ⟨fun ⟨_v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨sndM (xs 0), rfl, h.symm⟩⟩
      exact ha.and hb
    exact h1.or h2
  let g := sepM (prodM U κ) hg_rel
  have hg_fn : IsFuncM g U κ := by
    refine ⟨fun q hq => ((mem_sepM hg_rel).mp hq).1, fun a ha => ?_⟩
    by_cases haM : a ∈ₘ M₁
    · have hφa : (φ ⬝ₘ a) ∈ₘ M₂ := appM_mem hφ_bij.1.1 haM
      refine ⟨φ ⬝ₘ a, hM₂_sub _ hφa, (mem_sepM hg_rel).mpr ⟨opairM_mem_prodM.mpr ⟨ha, hM₂_sub _ hφa⟩,
          Or.inl ⟨by rw [fstM_opairM]; exact haM, by rw [fstM_opairM, sndM_opairM]; exact opairM_appM_mem hφ_bij.1.1 haM⟩⟩,
        fun y hy => ?_⟩
      rcases ((mem_sepM hg_rel).mp hy).2 with ⟨_, hφy⟩ | ⟨hdiff, _⟩
      · rw [fstM_opairM, sndM_opairM] at hφy; exact (appM_eq_of_mem hφ_bij.1.1 hφy).symm
      · rw [fstM_opairM] at hdiff; exact ((mem_sdiffM.mp hdiff).2 haM).elim
    · have had : a ∈ₘ (U \ₘ M₁) := mem_sdiffM.mpr ⟨ha, haM⟩
      refine ⟨a, hU a ha, (mem_sepM hg_rel).mpr ⟨opairM_mem_prodM.mpr ⟨ha, hU a ha⟩,
          Or.inr ⟨by rw [fstM_opairM]; exact had, by rw [fstM_opairM, sndM_opairM]⟩⟩,
        fun y hy => ?_⟩
      rcases ((mem_sepM hg_rel).mp hy).2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [fstM_opairM] at h1; exact (haM h1).elim
      · rw [fstM_opairM, sndM_opairM] at h2; exact h2
  have hg_fix : ∀ a : M, a ∈ₘ (U \ₘ M₁) → (g ⬝ₘ a) = a := fun a ha =>
    appM_eq_of_mem hg_fn ((mem_sepM hg_rel).mpr ⟨opairM_mem_prodM.mpr ⟨(mem_sdiffM.mp ha).1, hU a (mem_sdiffM.mp ha).1⟩,
      Or.inr ⟨by rw [fstM_opairM]; exact ha, by rw [fstM_opairM, sndM_opairM]⟩⟩)
  have hg_phi : ∀ b : M, b ∈ₘ M₁ → (g ⬝ₘ b) = (φ ⬝ₘ b) := fun b hb =>
    appM_eq_of_mem hg_fn ((mem_sepM hg_rel).mpr ⟨opairM_mem_prodM.mpr ⟨hM₁_sub b hb, hM₂_sub _ (appM_mem hφ_bij.1.1 hb)⟩,
      Or.inl ⟨by rw [fstM_opairM]; exact hb, by rw [fstM_opairM, sndM_opairM]; exact opairM_appM_mem hφ_bij.1.1 hb⟩⟩)
  refine ⟨g, hg_fn, hg_fix, fun b hb => hg_phi b hb ▸ appM_mem hφ_bij.1.1 hb, fun x y hx hy hxy => ?_⟩
  by_cases hxM : x ∈ₘ M₁ <;> by_cases hyM : y ∈ₘ M₁
  · rw [hg_phi x hxM, hg_phi y hyM]; exact hφ_inc x y hxM hyM hxy
  · have hyd : y ∈ₘ (U \ₘ M₁) := mem_sdiffM.mpr ⟨hy, hyM⟩
    rw [hg_phi x hxM, hg_fix y hyd]
    exact (hord y x (φ ⬝ₘ x) hyd hxM (appM_mem hφ_bij.1.1 hxM)).2.mp hxy
  · have hxd : x ∈ₘ (U \ₘ M₁) := mem_sdiffM.mpr ⟨hx, hxM⟩
    rw [hg_fix x hxd, hg_phi y hyM]
    exact (hord x y (φ ⬝ₘ y) hxd hyM (appM_mem hφ_bij.1.1 hyM)).1.mp hxy
  · rw [hg_fix x (mem_sdiffM.mpr ⟨hx, hxM⟩), hg_fix y (mem_sdiffM.mpr ⟨hy, hyM⟩)]; exact hxy


private lemma isFiniteM_singM (a : M) : IsFiniteM (singM a) := by
  have heq : singM a = insertM a (emptyM M) := extM fun z => by
    rw [mem_singM, mem_insertM]; exact ⟨Or.inl, fun h => h.elim id fun h0 => (notMem_emptyM z h0).elim⟩
  rw [heq]; exact isFiniteM_insert isFiniteM_empty

private lemma not_cardLeM_fin_sdiff {A w : M} (hA : IsFiniteM A) (hw : w ∈ₘ A) :
    ¬ CardLeM A (A \ₘ singM w) := by
  intro hle
  have hcm_ω : cardM A ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hA
  have hne0 : cardM A ≠ emptyM M := fun h0 => by
    obtain ⟨f, hf⟩ := cardM_cardEq A; obtain ⟨i, hi, _⟩ := hf.2 w hw; exact notMem_emptyM i (h0 ▸ hi)
  have hpred : ∃ r : M, r ∈ₘ omegaM M ∧ cardM A = succOrdM r := by
    have hQ' : Def1 M (fun k => k ≠ emptyM M → ∃ r : M, r ∈ₘ omegaM M ∧ k = succOrdM r) :=
      (Def1.eq_const (emptyM M)).not.imp (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
    exact omegaM_ind hQ' (fun h => (h rfl).elim) (fun r hr _ _ => ⟨r, hr, rfl⟩) _ hcm_ω hne0
  obtain ⟨r, hrω, hceq⟩ := hpred
  obtain ⟨e, he_bij⟩ := cardM_cardEq A
  obtain ⟨i₀, hi₀, hei₀⟩ := he_bij.2 w hw
  let sw : M → M := fun y => open Classical in if (invFuncM e A ⬝ₘ y) = r then i₀ else (invFuncM e A ⬝ₘ y)
  have hsw_def : DefFn1 M sw := by
    have hcond : Def1 M (fun y => (invFuncM e A ⬝ₘ y) = r) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_appM (invFuncM e A)) (Def1.eq_const r)
    exact (((Def2.of_def1_left hcond).and (Def2.of_def1_right ((Def1.eq_const i₀).iff_of_equiv fun _ => eq_comm))).or
        ((Def2.of_def1_left hcond.not).and (DefFn2.fix_left defFn2_appM (invFuncM e A)))).iff_of_equiv fun y z => by
      dsimp only [sw]; by_cases hc : (invFuncM e A ⬝ₘ y) = r <;> simp [hc, eq_comm]
  have hsw_range : ∀ y : M, y ∈ₘ (A \ₘ singM w) → sw y ∈ₘ r := fun y hy => by
    have hyA := (mem_sdiffM.mp hy).1; have hyw : y ≠ w := fun e' => (mem_sdiffM.mp hy).2 (mem_singM.mpr e')
    have hiy : (invFuncM e A ⬝ₘ y) ∈ₘ succOrdM r := hceq ▸ appM_mem (isBijM_invFuncM he_bij).1.1 hyA
    have hiy_ne : (invFuncM e A ⬝ₘ y) ≠ i₀ := fun e' => hyw (by rw [← appM_invFuncM_right he_bij hyA, e', hei₀])
    dsimp only [sw]; split_ifs with h1
    · exact (mem_succOrdM.mp (hceq ▸ hi₀)).elim (fun hri => (hiy_ne (h1.trans hri.symm)).elim) id
    · exact (mem_succOrdM.mp hiy).elim (fun h1' => (h1 h1').elim) id
  have hsw_inj : IsInjM (mkFuncM (A \ₘ singM w) hsw_def) (A \ₘ singM w) r := by
    refine ⟨isFuncM_mkFuncM hsw_def hsw_range, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
    rw [appM_mkFuncM hsw_def hsw_range hy₁, appM_mkFuncM hsw_def hsw_range hy₂] at heq
    have hy₁A := (mem_sdiffM.mp hy₁).1; have hy₂A := (mem_sdiffM.mp hy₂).1
    have hne₁ : (invFuncM e A ⬝ₘ y₁) ≠ i₀ := fun e' => (mem_sdiffM.mp hy₁).2 (mem_singM.mpr (by rw [← appM_invFuncM_right he_bij hy₁A, e', hei₀]))
    have hne₂ : (invFuncM e A ⬝ₘ y₂) ≠ i₀ := fun e' => (mem_sdiffM.mp hy₂).2 (mem_singM.mpr (by rw [← appM_invFuncM_right he_bij hy₂A, e', hei₀]))
    dsimp only [sw] at heq; split_ifs at heq with h1 h2 h2
    · exact (isBijM_invFuncM he_bij).1.2 y₁ hy₁A y₂ hy₂A (h1.trans h2.symm)
    · exact (hne₂ heq.symm).elim
    · exact (hne₁ heq).elim
    · exact (isBijM_invFuncM he_bij).1.2 y₁ hy₁A y₂ hy₂A heq
  have hcontr : CardLeM (succOrdM r) r :=
    cardLeM_trans (cardLeM_of_cardEqM (hceq ▸ cardM_cardEq A)) (cardLeM_trans hle ⟨_, hsw_inj⟩)
  exact not_cardLeM_of_ord_lt (omegaM_mem_isCardinal (mem_omegaM_succ hrω)) (mem_succOrdM.mpr (Or.inl rfl)) hcontr

/-! ### 2. Block Elimination (`elim_one_block`) and Regressive Truncation (`regressive_below_block`) -/

/-- **One-block elimination**: if `A₀ < A₁ < A₂` in `H₁`, `A₀` contains an `ω`-block `e₀` cofinal
in `A₀`, `A₁ = ranM e₁` is an `ω`-block, and `B ⊆ H₁` avoids `A₁` (every `b ∈ B` is either `< A₁`
or `> A₁`), then `evalTM κ T (A₀ ∪ A₁ ∪ A₂) ∩ evalTM κ T B ⊆ evalTM κ T (A₀ ∪ A₂)`. -/
private lemma elim_one_block {κ H₁ T A₀ A₁ A₂ B e₀ e₁ x : M}
    (hκ : IsInfCardinalM κ) (hH₁_sub : H₁ ⊆ₘ κ)
    (hT_ops : IsTaggedOpsM κ T)
    (hProj : ∀ m i : M, m ∈ₘ omegaM M → i ∈ₘ m →
      ∃ f : M, opairM m f ∈ₘ T ∧ ∀ u : M, u ∈ₘ funsM m κ → (f ⬝ₘ u) = (u ⬝ₘ i))
    (hComp : ∀ q m fs : M, q ∈ₘ T → m ∈ₘ omegaM M → fs ∈ₘ funsM (fstM q) T →
      (∀ i : M, i ∈ₘ fstM q → fstM (fs ⬝ₘ i) = m) →
      opairM m (tagCompFn κ (fstM q) (sndM q) m fs) ∈ₘ T)
    (hHom : ∀ p₁ p₂ n t₁ t₂ : M, p₁ ∈ₘ T → p₂ ∈ₘ T → n ∈ₘ omegaM M →
      fstM p₁ = n → fstM p₂ = n →
      t₁ ∈ₘ incTuplesM n H₁ → t₂ ∈ₘ incTuplesM n H₁ →
      ((sndM p₁ ⬝ₘ t₁) = (sndM p₂ ⬝ₘ t₁) ↔ (sndM p₁ ⬝ₘ t₂) = (sndM p₂ ⬝ₘ t₂)) ∧
      ((sndM p₁ ⬝ₘ t₁) ∈ₘ (sndM p₂ ⬝ₘ t₁) ↔ (sndM p₁ ⬝ₘ t₂) ∈ₘ (sndM p₂ ⬝ₘ t₂)))
    (hA₀ : A₀ ⊆ₘ H₁) (hA₁ : A₁ ⊆ₘ H₁) (hA₂ : A₂ ⊆ₘ H₁) (hB : B ⊆ₘ H₁)
    (he₀ : e₀ ∈ₘ incTuplesM (omegaM M) κ) (he₀_sub : ranM e₀ ⊆ₘ A₀)
    (he₀_cof : ∀ a : M, a ∈ₘ A₀ → ∃ n : M, n ∈ₘ omegaM M ∧ a ∈ₘ (e₀ ⬝ₘ n))
    (he₁ : e₁ ∈ₘ incTuplesM (omegaM M) κ) (hA₁_eq : A₁ = ranM e₁)
    (h01 : ∀ a b : M, a ∈ₘ A₀ → b ∈ₘ A₁ → a ∈ₘ b)
    (h12 : ∀ a b : M, a ∈ₘ A₁ → b ∈ₘ A₂ → a ∈ₘ b)
    (hB_sep : ∀ b : M, b ∈ₘ B → (∀ a : M, a ∈ₘ A₁ → b ∈ₘ a) ∨ (∀ a : M, a ∈ₘ A₁ → a ∈ₘ b))
    (hxA : x ∈ₘ evalTM κ T ((A₀ ∪ₘ A₁) ∪ₘ A₂))
    (hxB : x ∈ₘ evalTM κ T B) :
    x ∈ₘ evalTM κ T (A₀ ∪ₘ A₂) := by
  have hA012_H₁ : ((A₀ ∪ₘ A₁) ∪ₘ A₂) ⊆ₘ H₁ := fun z hz =>
    (mem_unionM.mp hz).elim (fun h => (mem_unionM.mp h).elim (hA₀ z) (hA₁ z)) (hA₂ z)
  have hA02_H₁ : (A₀ ∪ₘ A₂) ⊆ₘ H₁ := fun z hz => (mem_unionM.mp hz).elim (hA₀ z) (hA₂ z)
  have hsub_inc : ∀ {n X Y t : M}, X ⊆ₘ Y → t ∈ₘ incTuplesM n X → t ∈ₘ incTuplesM n Y :=
    fun hXY ht => mem_incTuplesM.mpr
      ⟨⟨fun r hr => by rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hXY y hy⟩,
        fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := (mem_incTuplesM.mp ht).1.2 i hi; exact ⟨y, hXY y hy, hiy, hu⟩⟩, (mem_incTuplesM.mp ht).2⟩
  rcases (mem_evalTM hT_ops (subM_trans hA012_H₁ hH₁_sub)).mp hxA with ⟨p, hpT, u, hu_inc, hpx⟩
  rcases (mem_evalTM hT_ops (subM_trans hB hH₁_sub)).mp hxB with ⟨q, hqT, v, hv_inc, hqx⟩
  have hkω : fstM p ∈ₘ omegaM M := (hT_ops p hpT).1
  have hlω : fstM q ∈ₘ omegaM M := (hT_ops q hqT).1
  have hu_fin : ranM u ∈ₘ finSubM ((A₀ ∪ₘ A₁) ∪ₘ A₂) := mem_finSubM.mpr
    ⟨fun y hy => by rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact (opairM_mem_prodM.mp ((mem_incTuplesM.mp hu_inc).1.1 _ hiy)).2,
     isFiniteM_iff_cardM_mem_omegaM.mpr ((ordCollapseM_ranM_incTuplesM hκ.1.1 (subM_trans hA012_H₁ hH₁_sub) hkω hu_inc).2.symm ▸ hkω)⟩
  have hv_fin : ranM v ∈ₘ finSubM B := mem_finSubM.mpr
    ⟨fun y hy => by rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact (opairM_mem_prodM.mp ((mem_incTuplesM.mp hv_inc).1.1 _ hiy)).2,
     isFiniteM_iff_cardM_mem_omegaM.mpr ((ordCollapseM_ranM_incTuplesM hκ.1.1 (subM_trans hB hH₁_sub) hlω hv_inc).2.symm ▸ hlω)⟩
  let M₁ := ranM u ∩ₘ A₁
  have hM₁_fin_e₁ : M₁ ∈ₘ finSubM (ranM e₁) := mem_finSubM.mpr
    ⟨fun z hz => hA₁_eq ▸ (mem_interM.mp hz).2,
     isFiniteM_of_subM (fun z hz => (mem_interM.mp hz).1) (mem_finSubM.mp hu_fin).2⟩
  have hmω : cardM M₁ ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hM₁_fin_e₁).2
  -- Step 1: Pick `M' ⊆ A₁` of size `cardM M₁` strictly above `M₁`!
  obtain ⟨M', hM'_fin, hM'_card, hM'_above⟩ := exists_fin_above_in_block hκ.1.1 he₁ hmω hM₁_fin_e₁
  have hM'_sub_A₁ : M' ⊆ₘ A₁ := hA₁_eq.symm ▸ (mem_finSubM.mp hM'_fin).1
  -- Build order-preserving map `φ` on `W := ranM u ∪ ranM v` fixing `W \ M₁` and mapping `M₁ ≃ M'`!
  let W := ranM u ∪ₘ ranM v
  have hW_H₁ : W ⊆ₘ H₁ := fun z hz => (mem_unionM.mp hz).elim
    (fun h => hA012_H₁ z ((mem_finSubM.mp hu_fin).1 z h)) (fun h => hB z ((mem_finSubM.mp hv_fin).1 z h))
  have hW_κ : W ⊆ₘ κ := subM_trans hW_H₁ hH₁_sub
  have hW_fin : IsFiniteM W := isFiniteM_union (mem_finSubM.mp hu_fin).2 (mem_finSubM.mp hv_fin).2
  have hB_disj_A₁ : ∀ b a : M, b ∈ₘ B → a ∈ₘ A₁ → b ≠ a := fun b a hb ha heq => by
    rcases hB_sep b hb with hlt | hgt
    · exact mem_irreflM a (heq ▸ hlt a ha)
    · exact mem_irreflM a (heq ▸ hgt a ha)
  have hord_W : ∀ a b₁ b₂ : M, a ∈ₘ (W \ₘ M₁) → b₁ ∈ₘ M₁ → b₂ ∈ₘ M' →
      (a ∈ₘ b₁ ↔ a ∈ₘ b₂) ∧ (b₁ ∈ₘ a ↔ b₂ ∈ₘ a) := by
    intro a b₁ b₂ ha hb₁ hb₂
    have hb₁A : b₁ ∈ₘ A₁ := (mem_interM.mp hb₁).2
    have hb₂A : b₂ ∈ₘ A₁ := hM'_sub_A₁ b₂ hb₂
    rcases mem_unionM.mp (mem_sdiffM.mp ha).1 with hau | hav
    · rcases mem_unionM.mp ((mem_finSubM.mp hu_fin).1 a hau) with ha01 | ha2
      · rcases mem_unionM.mp ha01 with ha0 | ha1
        · have h1 := h01 a b₁ ha0 hb₁A; have h2 := h01 a b₂ ha0 hb₂A
          exact ⟨⟨fun _ => h2, fun _ => h1⟩,
            ⟨fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hA₀ a ha0))).1 b₁ h a h1)).elim,
             fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hA₀ a ha0))).1 b₂ h a h2)).elim⟩⟩
        · exact ((mem_sdiffM.mp ha).2 (mem_interM.mpr ⟨hau, ha1⟩)).elim
      · have h1 := h12 b₁ a hb₁A ha2; have h2 := h12 b₂ a hb₂A ha2
        exact ⟨⟨fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hA₂ a ha2))).1 b₁ h1 a h)).elim,
                fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hA₂ a ha2))).1 b₂ h2 a h)).elim⟩,
               ⟨fun _ => h2, fun _ => h1⟩⟩
    · rcases hB_sep a ((mem_finSubM.mp hv_fin).1 a hav) with hlt | hgt
      · have h1 := hlt b₁ hb₁A; have h2 := hlt b₂ hb₂A
        exact ⟨⟨fun _ => h2, fun _ => h1⟩,
          ⟨fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hB a ((mem_finSubM.mp hv_fin).1 a hav)))).1 b₁ h a h1)).elim,
           fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hB a ((mem_finSubM.mp hv_fin).1 a hav)))).1 b₂ h a h2)).elim⟩⟩
      · have h1 := hgt b₁ hb₁A; have h2 := hgt b₂ hb₂A
        exact ⟨⟨fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hB a ((mem_finSubM.mp hv_fin).1 a hav)))).1 b₁ h1 a h)).elim,
                fun h => (mem_irreflM a ((isOrdinalM_mem hκ.1.1 (hH₁_sub a (hB a ((mem_finSubM.mp hv_fin).1 a hav)))).1 b₂ h2 a h)).elim⟩,
               ⟨fun _ => h2, fun _ => h1⟩⟩
  obtain ⟨φ, hφ_fn, hφ_fix, hφ_M', hφ_inc⟩ := mk_block_replace_map hκ.1.1 hW_κ
    (fun z hz => mem_unionM.mpr (Or.inl (mem_interM.mp hz).1)) (mem_finSubM.mp hM₁_fin_e₁).2
    (subM_trans hM'_sub_A₁ (subM_trans hA₁ hH₁_sub)) (mem_finSubM.mp hM'_fin).2 hM'_card.symm hord_W
  -- Show `sndM p ⬝ₘ (compM φ u k) = sndM p ⬝ₘ u` using homogeneity of `H₁` on `w := ordCollapseM W`!
  obtain ⟨hw_κ, hw_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 (mem_finSubM.mpr ⟨hW_κ, hW_fin⟩)
  have hKW : cardM W ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hW_fin
  have hu_sub_W : ranM u ⊆ₘ ranM (ordCollapseM W) := hw_ran.symm ▸ fun z hz => mem_unionM.mpr (Or.inl hz)
  have hv_sub_W : ranM v ⊆ₘ ranM (ordCollapseM W) := hw_ran.symm ▸ fun z hz => mem_unionM.mpr (Or.inr hz)
  obtain ⟨p', hp'T, hfp', hp'eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hpT rfl hKW (hsub_inc (subM_trans hA012_H₁ hH₁_sub) hu_inc) hw_κ hu_sub_W
  obtain ⟨q', hq'T, hfq', hq'eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hqT rfl hKW (hsub_inc (subM_trans hB hH₁_sub) hv_inc) hw_κ hv_sub_W
  have hid_eq : ∀ (k' t' : M), t' ∈ₘ incTuplesM k' κ → ranM t' ⊆ₘ ranM (ordCollapseM W) →
      compM (mkFuncM (ranM (ordCollapseM W)) Def2.eq) t' k' = t' := fun k' t' ht' hsub' => by
    obtain ⟨hf, _⟩ := mem_incTuplesM.mp ht'
    have hfW : IsFuncM t' k' (ranM (ordCollapseM W)) :=
      ⟨fun a ha => by rcases mem_prodM.mp (hf.1 a ha) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub' y (mem_ranM.mpr ⟨i, ha⟩)⟩,
       fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hf.2 i hi; exact ⟨y, hsub' y (mem_ranM.mpr ⟨i, hiy⟩), hiy, hu⟩⟩
    apply func_extM (isFuncM_compM hfW (isFuncM_mkFuncM Def2.eq fun z hz => hW_κ z (hw_ran ▸ hz))) hf
    intro i hi
    rw [appM_compM hfW (isFuncM_mkFuncM Def2.eq fun z hz => hW_κ z (hw_ran ▸ hz)) hi,
        appM_mkFuncM Def2.eq (fun z hz => hW_κ z (hw_ran ▸ hz)) (appM_mem hfW hi)]
  have hpeq_id : (sndM p' ⬝ₘ ordCollapseM W) = x := by
    have h := hp'eq (mkFuncM (ranM (ordCollapseM W)) Def2.eq) (isFuncM_mkFuncM Def2.eq fun z hz => hW_κ z (hw_ran ▸ hz))
    rw [hid_eq _ _ hw_κ (subM_refl _), hid_eq _ _ (hsub_inc (subM_trans hA012_H₁ hH₁_sub) hu_inc) hu_sub_W] at h
    exact h.trans hpx
  have hqeq_id : (sndM q' ⬝ₘ ordCollapseM W) = x := by
    have h := hq'eq (mkFuncM (ranM (ordCollapseM W)) Def2.eq) (isFuncM_mkFuncM Def2.eq fun z hz => hW_κ z (hw_ran ▸ hz))
    rw [hid_eq _ _ hw_κ (subM_refl _), hid_eq _ _ (hsub_inc (subM_trans hB hH₁_sub) hv_inc) hv_sub_W] at h
    exact h.trans hqx
  have hw_H₁ : ordCollapseM W ∈ₘ incTuplesM (cardM W) H₁ := by
    obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hw_κ
    exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hW_H₁ y (hw_ran ▸ mem_ranM.mpr ⟨i, hr⟩)⟩,
      fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hf.2 i hi; exact ⟨y, hW_H₁ y (hw_ran ▸ mem_ranM.mpr ⟨i, hiy⟩), hiy, hu⟩⟩, hinc⟩
  have hφ_H₁ : IsFuncM φ W H₁ :=
    ⟨fun r hr => by
      rcases mem_prodM.mp (hφ_fn.1 r hr) with ⟨a, ha, y, _, rfl⟩
      have hyeq : y = (φ ⬝ₘ a) := (appM_eq_of_mem hφ_fn hr).symm
      rw [hyeq]; refine opairM_mem_prodM.mpr ⟨ha, ?_⟩
      by_cases haM : a ∈ₘ M₁
      · exact hA₁ _ (hM'_sub_A₁ _ (hφ_M' a haM))
      · rw [hφ_fix a (mem_sdiffM.mpr ⟨ha, haM⟩)]; exact hW_H₁ a ha,
     fun a ha => by
      obtain ⟨y, _, hay, hu⟩ := hφ_fn.2 a ha
      have hyeq : y = (φ ⬝ₘ a) := (appM_eq_of_mem hφ_fn hay).symm
      refine ⟨y, ?_, hay, hu⟩
      rw [hyeq]
      by_cases haM : a ∈ₘ M₁
      · exact hA₁ _ (hM'_sub_A₁ _ (hφ_M' a haM))
      · rw [hφ_fix a (mem_sdiffM.mpr ⟨ha, haM⟩)]; exact hW_H₁ a ha⟩
  have hw_W : ordCollapseM W ∈ₘ incTuplesM (cardM W) W := by
    obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hw_κ
    exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hw_ran ▸ mem_ranM.mpr ⟨i, hr⟩⟩,
      fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hf.2 i hi; exact ⟨y, hw_ran ▸ mem_ranM.mpr ⟨i, hiy⟩, hiy, hu⟩⟩, hinc⟩
  have hφw_H₁ : compM φ (ordCollapseM W) (cardM W) ∈ₘ incTuplesM (cardM W) H₁ :=
    compM_mem_incTuplesM hφ_H₁ hφ_inc hw_W
  have hφv_eq : compM φ v (fstM q) = v := by
    obtain ⟨hv_fn, _⟩ := mem_incTuplesM.mp hv_inc
    have hv_W : IsFuncM v (fstM q) W :=
      ⟨fun r hr => by rcases mem_prodM.mp (hv_fn.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨i, hr⟩))⟩,
       fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hv_fn.2 i hi; exact ⟨y, mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨i, hiy⟩)), hiy, hu⟩⟩
    apply func_extM (isFuncM_compM hv_W hφ_fn) (mem_incTuplesM.mp (hsub_inc (subM_trans hB hH₁_sub) hv_inc)).1
    intro i hi
    rw [appM_compM hv_W hφ_fn hi]
    have hviB : (v ⬝ₘ i) ∈ₘ B := appM_mem hv_fn hi
    have hviW : (v ⬝ₘ i) ∈ₘ W := mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨i, opairM_appM_mem hv_fn hi⟩))
    exact hφ_fix _ (mem_sdiffM.mpr ⟨hviW, fun hM => hB_disj_A₁ _ _ hviB (mem_interM.mp hM).2 rfl⟩)
  let u' := compM φ u (fstM p)
  have hu'_eq_x : (sndM p ⬝ₘ u') = x := by
    have h1 := (hHom p' q' (cardM W) (ordCollapseM W) (compM φ (ordCollapseM W) (cardM W))
      hp'T hq'T hKW hfp' hfq' hw_H₁ hφw_H₁).1.mp (hpeq_id.trans hqeq_id.symm)
    rw [hp'eq φ (hw_ran.symm ▸ hφ_fn), hq'eq φ (hw_ran.symm ▸ hφ_fn), hφv_eq] at h1
    exact h1.trans hqx
  -- Step 2: Pick `M'' ⊆ A₀` of size `cardM M₁` strictly above `ranM u ∩ A₀`!
  -- Since `e₀` is cofinal in `A₀`, find an element `e₀ ⬝ₘ n*` strictly above `ranM u ∩ A₀`!
  have hex_M'' : ∃ M'' : M, M'' ∈ₘ finSubM (ranM e₀) ∧ cardM M'' = cardM M₁ ∧
      ∀ a b : M, a ∈ₘ (ranM u ∩ₘ A₀) → b ∈ₘ M'' → a ∈ₘ b := by
    let F₀ := ranM u ∩ₘ A₀
    have hF₀_fin : IsFiniteM F₀ := isFiniteM_of_subM (fun _ h => (mem_interM.mp h).1) (mem_finSubM.mp hu_fin).2
    have hF₀_κ : F₀ ⊆ₘ κ := fun z hz => hH₁_sub z (hA₀ z (mem_interM.mp hz).2)
    have hcF₀ : cardM F₀ ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hF₀_fin
    -- Pick a single `e₀ ⬝ₘ n₀` strictly above all of `F₀`, then use `exists_fin_above_in_block` on `{e₀ ⬝ₘ n₀}`!
    have hex_top : ∃ n₀ : M, n₀ ∈ₘ omegaM M ∧ ∀ a : M, a ∈ₘ F₀ → a ∈ₘ (e₀ ⬝ₘ n₀) := by
      by_cases h0 : cardM F₀ = emptyM M
      · refine ⟨emptyM M, natToM_mem_omegaM 0, fun a ha => ?_⟩
        obtain ⟨i, hi, _⟩ := (ordCollapseM_fin_dom hκ.1.1 hF₀_κ hF₀_fin).2.1.2 a ha
        exact (notMem_emptyM i (h0 ▸ hi)).elim
      · have hpred : ∃ r : M, r ∈ₘ omegaM M ∧ cardM F₀ = succOrdM r := by
          have hQ' : Def1 M (fun k => k ≠ emptyM M → ∃ r : M, r ∈ₘ omegaM M ∧ k = succOrdM r) :=
            (Def1.eq_const (emptyM M)).not.imp (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
              (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
          exact omegaM_ind hQ' (fun h => (h rfl).elim) (fun r hr _ _ => ⟨r, hr, rfl⟩) _ hcF₀ h0
        obtain ⟨r, _, hceq⟩ := hpred
        have hsp := ordCollapseM_fin_dom hκ.1.1 hF₀_κ hF₀_fin
        have hrmax : r ∈ₘ cardM F₀ := hceq.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
        have hmax_A₀ : (ordCollapseM F₀ ⬝ₘ r) ∈ₘ A₀ := (mem_interM.mp (appM_mem hsp.2.1.1.1 hrmax)).2
        obtain ⟨n₀, hn₀, hlt⟩ := he₀_cof _ hmax_A₀
        refine ⟨n₀, hn₀, fun a ha => ?_⟩
        obtain ⟨i, hi, haeq⟩ := hsp.2.1.2 a ha
        rw [hceq] at hi
        rcases mem_succOrdM.mp hi with rfl | hir
        · rw [← haeq]; exact hlt
        · have hilt : a ∈ₘ (ordCollapseM F₀ ⬝ₘ r) := by
            rw [← haeq]; exact (hsp.2.2 i r (hceq.symm ▸ mem_succOrdM.mpr (Or.inr hir)) hrmax).mp hir
          exact (isOrdinalM_mem hκ.1.1 (appM_mem (mem_incTuplesM.mp he₀).1 hn₀)).1 _ hlt a hilt
    obtain ⟨n₀, hn₀, htop⟩ := hex_top
    have hsing_fin : singM (e₀ ⬝ₘ n₀) ∈ₘ finSubM (ranM e₀) := mem_finSubM.mpr
      ⟨fun z hz => (mem_singM.mp hz) ▸ mem_ranM.mpr ⟨n₀, opairM_appM_mem (mem_incTuplesM.mp he₀).1 hn₀⟩,
       isFiniteM_singM _⟩
    obtain ⟨M'', hM''fin, hM''card, hM''ab⟩ := exists_fin_above_in_block hκ.1.1 he₀ hmω hsing_fin
    refine ⟨M'', hM''fin, hM''card, fun a b ha hb => ?_⟩
    have h1 := htop a ha
    have h2 := hM''ab (e₀ ⬝ₘ n₀) b (mem_singM.mpr rfl) hb
    have hb_κ : b ∈ₘ κ := hH₁_sub b (hA₀ b (he₀_sub b ((mem_finSubM.mp hM''fin).1 b hb)))
    exact (isOrdinalM_mem hκ.1.1 hb_κ).1 _ h2 a h1
  obtain ⟨M'', hM''fin, hM''card, hM''ab⟩ := hex_M''
  have hM''sub_A₀ : M'' ⊆ₘ A₀ := subM_trans (mem_finSubM.mp hM''fin).1 he₀_sub
  -- Step 3: On `Z := ranM u ∪ ranM u'`, replace `M₁ ∪ M'` by `M'' ∪ M₁` via ONE call to `mk_block_replace_map`!
  have huW_fn : IsFuncM u (fstM p) W := by
    obtain ⟨hufn, _⟩ := mem_incTuplesM.mp hu_inc
    exact ⟨fun r hr => by rcases mem_prodM.mp (hufn.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_unionM.mpr (Or.inl (mem_ranM.mpr ⟨i, hr⟩))⟩,
      fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hufn.2 i hi; exact ⟨y, mem_unionM.mpr (Or.inl (mem_ranM.mpr ⟨i, hiy⟩)), hiy, hu⟩⟩
  have hu'_inc : u' ∈ₘ incTuplesM (fstM p) H₁ := compM_mem_incTuplesM hφ_H₁ hφ_inc
    (mem_incTuplesM.mpr ⟨huW_fn, (mem_incTuplesM.mp hu_inc).2⟩)
  have hu'_app : ∀ i : M, i ∈ₘ fstM p → (u' ⬝ₘ i) = (φ ⬝ₘ (u ⬝ₘ i)) := fun i hi =>
    appM_compM huW_fn hφ_fn hi
  have hu'_ran : ranM u' = (ranM u \ₘ M₁) ∪ₘ M' := by
    obtain ⟨hufn, _⟩ := mem_incTuplesM.mp hu_inc
    obtain ⟨hu'fn, _⟩ := mem_incTuplesM.mp hu'_inc
    apply extM; intro z
    rw [mem_ranM, mem_unionM, mem_sdiffM]
    constructor
    · rintro ⟨i, hiz⟩
      have hi : i ∈ₘ fstM p := (opairM_mem_prodM.mp (hu'fn.1 _ hiz)).1
      have hzeq : z = (φ ⬝ₘ (u ⬝ₘ i)) := (appM_eq_of_mem hu'fn hiz).symm.trans (hu'_app i hi)
      have hui_ran : (u ⬝ₘ i) ∈ₘ ranM u := mem_ranM.mpr ⟨i, opairM_appM_mem hufn hi⟩
      rw [hzeq]
      by_cases hM : (u ⬝ₘ i) ∈ₘ M₁
      · exact Or.inr (hφ_M' _ hM)
      · rw [hφ_fix _ (mem_sdiffM.mpr ⟨mem_unionM.mpr (Or.inl hui_ran), hM⟩)]
        exact Or.inl ⟨hui_ran, hM⟩
    · rintro (⟨hzu, hznot⟩ | hzM')
      · rcases mem_ranM.mp hzu with ⟨i, hiz⟩
        have hi : i ∈ₘ fstM p := (opairM_mem_prodM.mp (hufn.1 _ hiz)).1
        have huieq : (u ⬝ₘ i) = z := appM_eq_of_mem hufn hiz
        have hu'eq : (u' ⬝ₘ i) = z := by
          rw [hu'_app i hi, huieq, hφ_fix z (mem_sdiffM.mpr ⟨mem_unionM.mpr (Or.inl hzu), hznot⟩)]
        exact ⟨i, hu'eq ▸ opairM_appM_mem hu'fn hi⟩
      · -- `φ` maps `M₁` bijectively onto `M'` (since `φ` is strictly increasing on `M₁` and `|M₁| = |M'|` finite!)
        have hM₁_ran_sub : funcImgM φ M₁ ⊆ₘ M' := fun y hy => by
          rcases mem_funcImgM.mp hy with ⟨b, hb, rfl⟩; exact hφ_M' b hb
        have hM₁_inj : IsInjM (restrictM φ M₁) M₁ (funcImgM φ M₁) := by
          have hr_fn : IsFuncM (restrictM φ M₁) M₁ (funcImgM φ M₁) :=
            ⟨fun r hr => by
              rcases mem_restrictM.mp hr with ⟨hrφ, b, hb, y, rfl⟩
              have hyeq : y = (φ ⬝ₘ b) := (appM_eq_of_mem hφ_fn hrφ).symm
              exact opairM_mem_prodM.mpr ⟨hb, mem_funcImgM.mpr ⟨b, hb, hyeq.symm⟩⟩,
             fun b hb => ⟨φ ⬝ₘ b, mem_funcImgM.mpr ⟨b, hb, rfl⟩,
               mem_restrictM.mpr ⟨opairM_appM_mem hφ_fn (mem_unionM.mpr (Or.inl (mem_interM.mp hb).1)), b, hb, φ ⬝ₘ b, rfl⟩,
               fun y hy => (appM_eq_of_mem hφ_fn (mem_restrictM.mp hy).1).symm⟩⟩
          refine ⟨hr_fn, fun b₁ hb₁ b₂ hb₂ heq => ?_⟩
          have h1 : (restrictM φ M₁ ⬝ₘ b₁) = (φ ⬝ₘ b₁) := appM_restrict hφ_fn (fun b hb => mem_unionM.mpr (Or.inl (mem_interM.mp hb).1)) hb₁
          have h2 : (restrictM φ M₁ ⬝ₘ b₂) = (φ ⬝ₘ b₂) := appM_restrict hφ_fn (fun b hb => mem_unionM.mpr (Or.inl (mem_interM.mp hb).1)) hb₂
          rw [h1, h2] at heq
          rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (hW_κ b₁ (mem_unionM.mpr (Or.inl (mem_interM.mp hb₁).1))))
              (isOrdinalM_mem hκ.1.1 (hW_κ b₂ (mem_unionM.mpr (Or.inl (mem_interM.mp hb₂).1)))) with hlt | rfl | hgt
          · exact (mem_irreflM _ (heq ▸ hφ_inc b₁ b₂ (mem_unionM.mpr (Or.inl (mem_interM.mp hb₁).1)) (mem_unionM.mpr (Or.inl (mem_interM.mp hb₂).1)) hlt)).elim
          · rfl
          · exact (mem_irreflM _ (heq ▸ hφ_inc b₂ b₁ (mem_unionM.mpr (Or.inl (mem_interM.mp hb₂).1)) (mem_unionM.mpr (Or.inl (mem_interM.mp hb₁).1)) hgt)).elim
        have hM₁_eq_img : CardEqM M₁ (funcImgM φ M₁) :=
          ⟨restrictM φ M₁, hM₁_inj, fun y hy => by
            rcases mem_funcImgM.mp hy with ⟨b, hb, rfl⟩
            exact ⟨b, hb, appM_restrict hφ_fn (fun a ha => mem_unionM.mpr (Or.inl (mem_interM.mp ha).1)) hb⟩⟩
        have himg_eq_M' : funcImgM φ M₁ = M' := by
          by_contra hne
          have hpro : ∃ w : M, w ∈ₘ M' ∧ ¬ (w ∈ₘ funcImgM φ M₁) := by
            by_contra hall
            exact hne (extM fun w => ⟨fun hw => hM₁_ran_sub w hw, fun hw => by by_contra hnot; exact hall ⟨w, hw, hnot⟩⟩)
          obtain ⟨w, hwM', hwnot⟩ := hpro
          have hsub_sdiff : funcImgM φ M₁ ⊆ₘ (M' \ₘ singM w) := fun y hy =>
            mem_sdiffM.mpr ⟨hM₁_ran_sub y hy, fun h => hwnot (mem_singM.mp h ▸ hy)⟩
          have hcard_eq : cardM (funcImgM φ M₁) = cardM M' := by
            rw [hM'_card]
            exact (cardEqM_iff_eq (cardM_isCardinal _) (cardM_isCardinal _)).mp
              (cardEqM_trans (cardM_cardEq _) (cardEqM_trans (cardEqM_symm hM₁_eq_img) (cardEqM_symm (cardM_cardEq _))))
          have hle_sdiff : CardLeM M' (M' \ₘ singM w) :=
            cardLeM_trans (cardLeM_of_cardEqM (cardEqM_trans (cardEqM_symm (cardM_cardEq M'))
              (cardEqM_trans (hcard_eq ▸ cardM_cardEq (funcImgM φ M₁)) (cardEqM_refl _)))) (cardLeM_of_subM hsub_sdiff)
          exact not_cardLeM_fin_sdiff (mem_finSubM.mp hM'_fin).2 hwM' hle_sdiff
        rcases mem_funcImgM.mp (himg_eq_M'.symm ▸ hzM') with ⟨b, hbM₁, hbz⟩
        rcases mem_ranM.mp (mem_interM.mp hbM₁).1 with ⟨i, hib⟩
        have hi : i ∈ₘ fstM p := (opairM_mem_prodM.mp (hufn.1 _ hib)).1
        have huieq : (u ⬝ₘ i) = b := appM_eq_of_mem hufn hib
        have hu'eq : (u' ⬝ₘ i) = z := by rw [hu'_app i hi, huieq, hbz]
        exact ⟨i, hu'eq ▸ opairM_appM_mem hu'fn hi⟩
  -- Now set `Z := ranM u ∪ ranM u' = (ranM u \ M₁) ∪ (M₁ ∪ M')` and replace `M₁ ∪ M'` by `M'' ∪ M₁`!
  let Z := ranM u ∪ₘ ranM u'
  have hZ_eq : Z = (ranM u \ₘ M₁) ∪ₘ (M₁ ∪ₘ M') := extM fun z => by
    rw [mem_unionM, hu'_ran, mem_unionM, mem_unionM, mem_unionM, mem_sdiffM]
    by_cases hM : z ∈ₘ M₁ <;> by_cases hu : z ∈ₘ ranM u <;> simp [hM, hu]
    exact (hu (mem_interM.mp hM).1).elim
  have hZ_H₁ : Z ⊆ₘ H₁ := fun z hz => (mem_unionM.mp hz).elim
    (fun h => hA012_H₁ z ((mem_finSubM.mp hu_fin).1 z h))
    (fun h => by rcases mem_ranM.mp h with ⟨i, hi⟩; exact (opairM_mem_prodM.mp ((mem_incTuplesM.mp hu'_inc).1.1 _ hi)).2)
  have hZ_κ : Z ⊆ₘ κ := subM_trans hZ_H₁ hH₁_sub
  have hZ_fin : IsFiniteM Z := by
    rw [hZ_eq]
    exact isFiniteM_union (isFiniteM_of_subM (fun _ h => (mem_sdiffM.mp h).1) (mem_finSubM.mp hu_fin).2)
      (isFiniteM_union (mem_finSubM.mp hM₁_fin_e₁).2 (mem_finSubM.mp hM'_fin).2)
  -- `cardM (M₁ ∪ M') = cardM (M'' ∪ M₁)` (both are disjoint unions of two finite sets of size `cardM M₁`)!
  have hcard_pair : cardM (M₁ ∪ₘ M') = cardM (M'' ∪ₘ M₁) := by
    have hdisj1 : ∀ z : M, ¬ (z ∈ₘ M₁ ∧ z ∈ₘ M') := fun z ⟨h1, h2⟩ => mem_irreflM z (hM'_above z z h1 h2)
    have hdisj2 : ∀ z : M, ¬ (z ∈ₘ M'' ∧ z ∈ₘ M₁) := fun z ⟨h1, h2⟩ =>
      mem_irreflM z (h01 z z (hM''sub_A₀ z h1) (mem_interM.mp h2).2)
    obtain ⟨f₁, hf₁⟩ := (cardEqM_iff_eq (cardM_isCardinal M₁) (cardM_isCardinal M'')).mpr hM''card.symm |> fun h =>
      cardEqM_trans (cardEqM_symm (cardM_cardEq M₁)) (cardEqM_trans h (cardM_cardEq M''))
    obtain ⟨f₂, hf₂⟩ := (cardEqM_iff_eq (cardM_isCardinal M') (cardM_isCardinal M₁)).mpr hM'_card |> fun h =>
      cardEqM_trans (cardEqM_symm (cardM_cardEq M')) (cardEqM_trans h (cardM_cardEq M₁))
    -- Glue `f₁ : M₁ ≃ M''` and `f₂ : M' ≃ M₁` into `f₁ ∪ f₂ : (M₁ ∪ M') ≃ (M'' ∪ M₁)`!
    let f := f₁ ∪ₘ f₂
    have hf_fn : IsFuncM f (M₁ ∪ₘ M') (M'' ∪ₘ M₁) :=
      ⟨fun r hr => (mem_unionM.mp hr).elim
        (fun h => by rcases mem_prodM.mp (hf₁.1.1.1 r h) with ⟨a, ha, b, hb, rfl⟩; exact opairM_mem_prodM.mpr ⟨mem_unionM.mpr (Or.inl ha), mem_unionM.mpr (Or.inl hb)⟩)
        (fun h => by rcases mem_prodM.mp (hf₂.1.1.1 r h) with ⟨a, ha, b, hb, rfl⟩; exact opairM_mem_prodM.mpr ⟨mem_unionM.mpr (Or.inr ha), mem_unionM.mpr (Or.inr hb)⟩),
       fun a ha => (mem_unionM.mp ha).elim
        (fun ha1 => by
          obtain ⟨b, hb, hab, hu⟩ := hf₁.1.1.2 a ha1
          refine ⟨b, mem_unionM.mpr (Or.inl hb), mem_unionM.mpr (Or.inl hab), fun y hy => ?_⟩
          rcases mem_unionM.mp hy with h1 | h2
          · exact hu y h1
          · exact (hdisj1 a ⟨ha1, (opairM_mem_prodM.mp (hf₂.1.1.1 _ h2)).1⟩).elim)
        (fun ha2 => by
          obtain ⟨b, hb, hab, hu⟩ := hf₂.1.1.2 a ha2
          refine ⟨b, mem_unionM.mpr (Or.inr hb), mem_unionM.mpr (Or.inr hab), fun y hy => ?_⟩
          rcases mem_unionM.mp hy with h1 | h2
          · exact (hdisj1 a ⟨(opairM_mem_prodM.mp (hf₁.1.1.1 _ h1)).1, ha2⟩).elim
          · exact hu y h2)⟩
    have hf_bij : IsBijM f (M₁ ∪ₘ M') (M'' ∪ₘ M₁) := by
      refine ⟨⟨hf_fn, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩, fun y hy => ?_⟩
      · have happ1 : ∀ a : M, a ∈ₘ M₁ → (f ⬝ₘ a) = (f₁ ⬝ₘ a) := fun a ha =>
          appM_eq_of_mem hf_fn (mem_unionM.mpr (Or.inl (opairM_appM_mem hf₁.1.1 ha)))
        have happ2 : ∀ a : M, a ∈ₘ M' → (f ⬝ₘ a) = (f₂ ⬝ₘ a) := fun a ha =>
          appM_eq_of_mem hf_fn (mem_unionM.mpr (Or.inr (opairM_appM_mem hf₂.1.1 ha)))
        rcases mem_unionM.mp ha₁ with h1 | h1 <;> rcases mem_unionM.mp ha₂ with h2 | h2
        · rw [happ1 a₁ h1, happ1 a₂ h2] at heq; exact hf₁.1.2 a₁ h1 a₂ h2 heq
        · rw [happ1 a₁ h1, happ2 a₂ h2] at heq; exact (hdisj2 _ ⟨heq ▸ appM_mem hf₁.1.1 h1, appM_mem hf₂.1.1 h2⟩).elim
        · rw [happ2 a₁ h1, happ1 a₂ h2] at heq; exact (hdisj2 _ ⟨appM_mem hf₁.1.1 h2, heq ▸ appM_mem hf₂.1.1 h1⟩).elim
        · rw [happ2 a₁ h1, happ2 a₂ h2] at heq; exact hf₂.1.2 a₁ h1 a₂ h2 heq
      · rcases mem_unionM.mp hy with hy1 | hy2
        · obtain ⟨a, ha, hfa⟩ := hf₁.2 y hy1
          exact ⟨a, mem_unionM.mpr (Or.inl ha), (appM_eq_of_mem hf_fn (mem_unionM.mpr (Or.inl (opairM_appM_mem hf₁.1.1 ha)))).trans hfa⟩
        · obtain ⟨a, ha, hfa⟩ := hf₂.2 y hy2
          exact ⟨a, mem_unionM.mpr (Or.inr ha), (appM_eq_of_mem hf_fn (mem_unionM.mpr (Or.inr (opairM_appM_mem hf₂.1.1 ha)))).trans hfa⟩
    exact (cardEqM_iff_eq (cardM_isCardinal _) (cardM_isCardinal _)).mp
      (cardEqM_trans (cardM_cardEq _) (cardEqM_trans ⟨f, hf_bij⟩ (cardEqM_symm (cardM_cardEq _))))
  have hord_Z : ∀ a b₁ b₂ : M, a ∈ₘ (Z \ₘ (M₁ ∪ₘ M')) → b₁ ∈ₘ (M₁ ∪ₘ M') → b₂ ∈ₘ (M'' ∪ₘ M₁) →
      (a ∈ₘ b₁ ↔ a ∈ₘ b₂) ∧ (b₁ ∈ₘ a ↔ b₂ ∈ₘ a) := by
    intro a b₁ b₂ ha hb₁ hb₂
    have ha_u : a ∈ₘ ranM u ∧ ¬ (a ∈ₘ M₁) := by
      have h1 := (mem_sdiffM.mp ha).1; have h2 := (mem_sdiffM.mp ha).2
      rw [hZ_eq] at h1
      rcases mem_unionM.mp h1 with h | h
      · exact mem_sdiffM.mp h
      · exact (h2 h).elim
    rcases mem_unionM.mp ((mem_finSubM.mp hu_fin).1 a ha_u.1) with ha01 | ha2
    · rcases mem_unionM.mp ha01 with ha0 | ha1
      · have h1 : a ∈ₘ b₁ := (mem_unionM.mp hb₁).elim (fun h => h01 a b₁ ha0 (mem_interM.mp h).2) (fun h => h01 a b₁ ha0 (hM'_sub_A₁ b₁ h))
        have h2 : a ∈ₘ b₂ := (mem_unionM.mp hb₂).elim (fun h => hM''ab a b₂ (mem_interM.mpr ⟨ha_u.1, ha0⟩) h) (fun h => h01 a b₂ ha0 (mem_interM.mp h).2)
        have ha_ord := isOrdinalM_mem hκ.1.1 (hH₁_sub a (hA₀ a ha0))
        exact ⟨⟨fun _ => h2, fun _ => h1⟩,
          ⟨fun h => (mem_irreflM a (ha_ord.1 b₁ h a h1)).elim, fun h => (mem_irreflM a (ha_ord.1 b₂ h a h2)).elim⟩⟩
      · exact (ha_u.2 (mem_interM.mpr ⟨ha_u.1, ha1⟩)).elim
    · have h1 : b₁ ∈ₘ a := (mem_unionM.mp hb₁).elim (fun h => h12 b₁ a (mem_interM.mp h).2 ha2) (fun h => h12 b₁ a (hM'_sub_A₁ b₁ h) ha2)
      have h2 : b₂ ∈ₘ a := (mem_unionM.mp hb₂).elim
        (fun h => by
          -- `b₂ ∈ A₀ < A₁ < a ∈ A₂`! Pick any `e₁ ⬝ₘ 0 ∈ A₁`!
          have he10 : (e₁ ⬝ₘ emptyM M) ∈ₘ A₁ := hA₁_eq.symm ▸ mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_incTuplesM.mp he₁).1 (natToM_mem_omegaM 0)⟩
          exact (isOrdinalM_mem hκ.1.1 (hH₁_sub a (hA₂ a ha2))).1 _ (h12 _ a he10 ha2) b₂ (h01 b₂ _ (hM''sub_A₀ b₂ h) he10))
        (fun h => h12 b₂ a (mem_interM.mp h).2 ha2)
      have ha_ord := isOrdinalM_mem hκ.1.1 (hH₁_sub a (hA₂ a ha2))
      exact ⟨⟨fun h => (mem_irreflM a (ha_ord.1 b₁ h1 a h)).elim, fun h => (mem_irreflM a (ha_ord.1 b₂ h2 a h)).elim⟩,
             ⟨fun _ => h2, fun _ => h1⟩⟩
  have hM1M'_sub_Z : (M₁ ∪ₘ M') ⊆ₘ Z := fun z hz => hZ_eq.symm ▸ mem_unionM.mpr (Or.inr hz)
  have hM''M1_sub_κ : (M'' ∪ₘ M₁) ⊆ₘ κ := fun z hz =>
    (mem_unionM.mp hz).elim (fun h => hH₁_sub z (hA₀ z (hM''sub_A₀ z h))) (fun h => hH₁_sub z (hA₁ z (mem_interM.mp h).2))
  obtain ⟨ψ, hψ_fn, hψ_fix, hψ_img, hψ_inc⟩ := mk_block_replace_map hκ.1.1 hZ_κ
    hM1M'_sub_Z (isFiniteM_union (mem_finSubM.mp hM₁_fin_e₁).2 (mem_finSubM.mp hM'_fin).2)
    hM''M1_sub_κ (isFiniteM_union (mem_finSubM.mp hM''fin).2 (mem_finSubM.mp hM₁_fin_e₁).2)
    hcard_pair hord_Z
  -- Check that `ψ` maps `M₁` into `M''` and `M'` into `M₁` (in fact `compM ψ u' k = u`)!
  have hψ_M₁_M'' : ∀ b : M, b ∈ₘ M₁ → (ψ ⬝ₘ b) ∈ₘ M'' := fun b hb => by
    -- If `ψ ⬝ₘ b ∈ M₁`, then since `b < M'` and `ψ` is strictly increasing on `M₁ ∪ M'`,
    -- `ψ` maps all `cardM M'` elements of `M'` STRICTLY ABOVE `ψ ⬝ₘ b ∈ M₁`, hence into `M₁ \ {ψ ⬝ₘ b}` (cardinality `< cardM M₁ = cardM M'`), contradiction!
    rcases mem_unionM.mp (hψ_img b (mem_unionM.mpr (Or.inl hb))) with h | h
    · exact h
    · exfalso
      have hsub_M₁ : funcImgM ψ M' ⊆ₘ (M₁ \ₘ singM (ψ ⬝ₘ b)) := fun y hy => by
        rcases mem_funcImgM.mp hy with ⟨c, hc, rfl⟩
        have hlt : (ψ ⬝ₘ b) ∈ₘ (ψ ⬝ₘ c) := hψ_inc b c (hM1M'_sub_Z b (mem_unionM.mpr (Or.inl hb)))
          (hM1M'_sub_Z c (mem_unionM.mpr (Or.inr hc))) (hM'_above b c hb hc)
        have hc_in : (ψ ⬝ₘ c) ∈ₘ M₁ := (mem_unionM.mp (hψ_img c (mem_unionM.mpr (Or.inr hc)))).elim
          (fun hc'' => (mem_irreflM (ψ ⬝ₘ b) ((isOrdinalM_mem hκ.1.1 (hH₁_sub _ (hA₁ _ (mem_interM.mp h).2))).1 _ (h01 _ _ (hM''sub_A₀ _ hc'') (mem_interM.mp h).2) _ hlt)).elim) id
        exact mem_sdiffM.mpr ⟨hc_in, fun heq => mem_irreflM _ (mem_singM.mp heq ▸ hlt)⟩
      -- `|M'| = |funcImgM ψ M'| ≤ |M₁ \ {ψ b}| < |M₁| = |M'|`!
      have hM'_inj : CardLeM M' (M₁ \ₘ singM (ψ ⬝ₘ b)) := by
        let r := restrictM ψ M'
        have hr_fn : IsFuncM r M' (M₁ \ₘ singM (ψ ⬝ₘ b)) :=
          ⟨fun q hq => by
            rcases mem_restrictM.mp hq with ⟨hqψ, c, hc, y, rfl⟩
            have hyeq : y = (ψ ⬝ₘ c) := (appM_eq_of_mem hψ_fn hqψ).symm
            exact opairM_mem_prodM.mpr ⟨hc, hsub_M₁ y (mem_funcImgM.mpr ⟨c, hc, hyeq.symm⟩)⟩,
           fun c hc => ⟨ψ ⬝ₘ c, hsub_M₁ _ (mem_funcImgM.mpr ⟨c, hc, rfl⟩),
             mem_restrictM.mpr ⟨opairM_appM_mem hψ_fn (hM1M'_sub_Z c (mem_unionM.mpr (Or.inr hc))), c, hc, ψ ⬝ₘ c, rfl⟩,
             fun y hy => (appM_eq_of_mem hψ_fn (mem_restrictM.mp hy).1).symm⟩⟩
        refine ⟨r, hr_fn, fun c₁ hc₁ c₂ hc₂ heq => ?_⟩
        rw [appM_restrict hψ_fn (fun c hc => hM1M'_sub_Z c (mem_unionM.mpr (Or.inr hc))) hc₁,
            appM_restrict hψ_fn (fun c hc => hM1M'_sub_Z c (mem_unionM.mpr (Or.inr hc))) hc₂] at heq
        rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (hH₁_sub c₁ (hA₁ c₁ (hM'_sub_A₁ c₁ hc₁))))
            (isOrdinalM_mem hκ.1.1 (hH₁_sub c₂ (hA₁ c₂ (hM'_sub_A₁ c₂ hc₂)))) with hlt | rfl | hgt
        · exact (mem_irreflM _ (heq ▸ hψ_inc c₁ c₂ (hM1M'_sub_Z c₁ (mem_unionM.mpr (Or.inr hc₁))) (hM1M'_sub_Z c₂ (mem_unionM.mpr (Or.inr hc₂))) hlt)).elim
        · rfl
        · exact (mem_irreflM _ (heq ▸ hψ_inc c₂ c₁ (hM1M'_sub_Z c₂ (mem_unionM.mpr (Or.inr hc₂))) (hM1M'_sub_Z c₁ (mem_unionM.mpr (Or.inr hc₁))) hgt)).elim
      have hM₁_eq_M' : CardEqM M₁ M' :=
        cardEqM_trans (cardEqM_symm (cardM_cardEq M₁)) (hM'_card ▸ cardM_cardEq M')
      exact not_cardLeM_fin_sdiff (mem_finSubM.mp hM₁_fin_e₁).2 h (cardLeM_trans (cardLeM_of_cardEqM hM₁_eq_M') hM'_inj)
  -- Symmetrically `ψ` maps `M'` into `M₁`, hence `ψ` maps `M'` onto `M₁` order-preservingly, hence `compM ψ u' k = u`!
  have hψ_M'_M₁ : ∀ c : M, c ∈ₘ M' → (ψ ⬝ₘ c) ∈ₘ M₁ := fun c hc => by
    rcases mem_unionM.mp (hψ_img c (mem_unionM.mpr (Or.inr hc))) with h | h
    · exfalso
      -- If `ψ ⬝ₘ c ∈ M''`, then `M₁` maps into `M'' \ {ψ ⬝ₘ c}` (since `M₁ < c`), impossible by same finiteness!
      have hsub_M'' : funcImgM ψ M₁ ⊆ₘ (M'' \ₘ singM (ψ ⬝ₘ c)) := fun y hy => by
        rcases mem_funcImgM.mp hy with ⟨b, hb, rfl⟩
        have hlt := hψ_inc b c (hM1M'_sub_Z b (mem_unionM.mpr (Or.inl hb))) (hM1M'_sub_Z c (mem_unionM.mpr (Or.inr hc))) (hM'_above b c hb hc)
        exact mem_sdiffM.mpr ⟨hψ_M₁_M'' b hb, fun heq => mem_irreflM _ (mem_singM.mp heq ▸ hlt)⟩
      have hM₁_inj : CardLeM M₁ (M'' \ₘ singM (ψ ⬝ₘ c)) := by
        let r := restrictM ψ M₁
        have hr_fn : IsFuncM r M₁ (M'' \ₘ singM (ψ ⬝ₘ c)) :=
          ⟨fun q hq => by
            rcases mem_restrictM.mp hq with ⟨hqψ, b, hb, y, rfl⟩
            exact opairM_mem_prodM.mpr ⟨hb, hsub_M'' y (mem_funcImgM.mpr ⟨b, hb, (appM_eq_of_mem hψ_fn hqψ)⟩)⟩,
           fun b hb => ⟨ψ ⬝ₘ b, hsub_M'' _ (mem_funcImgM.mpr ⟨b, hb, rfl⟩),
             mem_restrictM.mpr ⟨opairM_appM_mem hψ_fn (hM1M'_sub_Z b (mem_unionM.mpr (Or.inl hb))), b, hb, ψ ⬝ₘ b, rfl⟩,
             fun y hy => (appM_eq_of_mem hψ_fn (mem_restrictM.mp hy).1).symm⟩⟩
        refine ⟨r, hr_fn, fun b₁ hb₁ b₂ hb₂ heq => ?_⟩
        rw [appM_restrict hψ_fn (fun b hb => hM1M'_sub_Z b (mem_unionM.mpr (Or.inl hb))) hb₁,
            appM_restrict hψ_fn (fun b hb => hM1M'_sub_Z b (mem_unionM.mpr (Or.inl hb))) hb₂] at heq
        rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (hH₁_sub b₁ (hA₁ b₁ (mem_interM.mp hb₁).2)))
            (isOrdinalM_mem hκ.1.1 (hH₁_sub b₂ (hA₁ b₂ (mem_interM.mp hb₂).2))) with hlt | rfl | hgt
        · exact (mem_irreflM _ (heq ▸ hψ_inc b₁ b₂ (hM1M'_sub_Z b₁ (mem_unionM.mpr (Or.inl hb₁))) (hM1M'_sub_Z b₂ (mem_unionM.mpr (Or.inl hb₂))) hlt)).elim
        · rfl
        · exact (mem_irreflM _ (heq ▸ hψ_inc b₂ b₁ (hM1M'_sub_Z b₂ (mem_unionM.mpr (Or.inl hb₂))) (hM1M'_sub_Z b₁ (mem_unionM.mpr (Or.inl hb₁))) hgt)).elim
      have hM''_eq_M₁ : CardEqM M'' M₁ :=
        cardEqM_trans (cardEqM_symm (cardM_cardEq M'')) (hM''card ▸ cardM_cardEq M₁)
      exact not_cardLeM_fin_sdiff (mem_finSubM.mp hM''fin).2 h (cardLeM_trans (cardLeM_of_cardEqM hM''_eq_M₁) hM₁_inj)
    · exact h
  -- Hence `ψ ∘ φ` is a strictly increasing map `M₁ → M₁`, so by ordinal induction `ψ (φ b) = b` for all `b ∈ M₁`!
  have hψφ_id : ∀ b : M, b ∈ₘ M₁ → (ψ ⬝ₘ (φ ⬝ₘ b)) = b := by
    have hsp := ordCollapseM_fin_dom hκ.1.1 (subM_trans (fun _ h => (mem_interM.mp h).2) (subM_trans hA₁ hH₁_sub)) (mem_finSubM.mp hM₁_fin_e₁).2
    -- Induct on `i ∈ cardM M₁` to prove `(ψ ⬝ₘ (φ ⬝ₘ (ordCollapseM M₁ ⬝ₘ i))) = (ordCollapseM M₁ ⬝ₘ i)`!
    -- Even simpler: `ordCollapseM M₁` and `i ↦ ψ (φ (ordCollapseM M₁ ⬝ₘ i))` are both strictly increasing `cardM M₁ → M₁`, hence equal!
    have hmono : ∀ i j : M, i ∈ₘ cardM M₁ → j ∈ₘ cardM M₁ → i ∈ₘ j →
        (ψ ⬝ₘ (φ ⬝ₘ (ordCollapseM M₁ ⬝ₘ i))) ∈ₘ (ψ ⬝ₘ (φ ⬝ₘ (ordCollapseM M₁ ⬝ₘ j))) := fun i j hi hj hij => by
      have hbi := appM_mem hsp.2.1.1.1 hi; have hbj := appM_mem hsp.2.1.1.1 hj
      have h12 := (hsp.2.2 i j hi hj).mp hij
      have hφ12 := hφ_inc _ _ (mem_unionM.mpr (Or.inl (mem_interM.mp hbi).1)) (mem_unionM.mpr (Or.inl (mem_interM.mp hbj).1)) h12
      exact hψ_inc _ _ (hM1M'_sub_Z _ (mem_unionM.mpr (Or.inr (hφ_M' _ hbi))))
        (hM1M'_sub_Z _ (mem_unionM.mpr (Or.inr (hφ_M' _ hbj)))) hφ12
    -- Any strictly increasing function `f : m → m` (`m ∈ ω`) is the identity (by downward induction / `j ≤ f j` and `f (m-1) < m`)!
    let fFn : M → M := fun i => invFuncM (ordCollapseM M₁) M₁ ⬝ₘ (ψ ⬝ₘ (φ ⬝ₘ (ordCollapseM M₁ ⬝ₘ i)))
    have hfFn_def : DefFn1 M fFn :=
      DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM (ordCollapseM M₁))
        (DefFn2.fix_left defFn2_appM φ)) (DefFn2.fix_left defFn2_appM ψ))
        (DefFn2.fix_left defFn2_appM (invFuncM (ordCollapseM M₁) M₁))
    have hf_lt : ∀ i : M, i ∈ₘ cardM M₁ → fFn i ∈ₘ cardM M₁ := fun i hi =>
      appM_mem (isBijM_invFuncM hsp.2.1).1.1 (hψ_M'_M₁ _ (hφ_M' _ (appM_mem hsp.2.1.1.1 hi)))
    have hf_inc : ∀ i j : M, i ∈ₘ cardM M₁ → j ∈ₘ cardM M₁ → i ∈ₘ j → fFn i ∈ₘ fFn j := fun i j hi hj hij => by
      have h1 := hmono i j hi hj hij
      have h2 := appM_invFuncM_right hsp.2.1 (hψ_M'_M₁ _ (hφ_M' _ (appM_mem hsp.2.1.1.1 hi)))
      have h3 := appM_invFuncM_right hsp.2.1 (hψ_M'_M₁ _ (hφ_M' _ (appM_mem hsp.2.1.1.1 hj)))
      exact (hsp.2.2 (fFn i) (fFn j) (hf_lt i hi) (hf_lt j hj)).mpr (by rw [h2, h3]; exact h1)
    -- `i ⊆ fFn i` by induction on `i ∈ cardM M₁`, and `fFn i ⊆ i` by downward induction (if `i ∈ fFn i` then `cardM M₁` embeds into `cardM M₁ \ ...`, i.e. by induction on `k := cardM M₁ - i` or simply: `fFn` is a bijection `cardM M₁ → cardM M₁` so `fFn` is an `IsOrdIsoM` onto `cardM M₁`, hence `fFn = id` by `ordCollapseM_eq_of_isOrdIsoM`!)!
    have hf_ge : ∀ i : M, i ∈ₘ cardM M₁ → i ⊆ₘ fFn i := by
      have hQ : Def1 M (fun i => i ∈ₘ cardM M₁ → i ⊆ₘ fFn i) :=
        (Def1.mem_const (cardM M₁)).imp
          ((Def1.ex_of_def2 (hfFn_def.and def2_subM)).iff_of_equiv fun i =>
            ⟨fun ⟨v, hv, hsub⟩ => hv ▸ hsub, fun h => ⟨fFn i, rfl, h⟩⟩)
      exact fun i hi => ord_ind hQ (fun j _ ih hj => fun a ha => by
        have haM : a ∈ₘ cardM M₁ := (isOrdinalM_mem omegaM_isOrdinal hmω).1 j hj a ha
        have h1 : a ⊆ₘ fFn a := ih a ha haM
        have h2 : fFn a ∈ₘ fFn j := hf_inc a j haM hj ha
        rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω a haM))
            (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω _ (hf_lt a haM)))).mp h1 with hlt | heq
        · exact (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω _ (hf_lt j hj))).1 _ h2 a hlt
        · exact heq ▸ h2) i (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω i hi)) hi
    have hf_eq_id : ∀ i : M, i ∈ₘ cardM M₁ → fFn i = i := fun i hi => by
      -- Prove `¬ (i ∈ₘ fFn i)` by showing `i ∈ₘ fFn i` implies `∀ k, i + k ∈ fFn (i + k)` -> contradicts `fFn (cardM M₁ - 1) < cardM M₁`!
      -- Equivalently, prove `∀ j ∈ cardM M₁, fFn j ⊆ j` by showing `j ∈ fFn j → succOrdM j ∈ cardM M₁ ∧ succOrdM j ∈ fFn (succOrdM j)`!
      by_contra hne
      have hlt : i ∈ₘ fFn i :=
        ((ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω i hi))
          (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω _ (hf_lt i hi)))).mp (hf_ge i hi)).resolve_right (Ne.symm hne)
      -- By induction on `n ∈ ω`, `n ∈ₘ cardM M₁ → i ⊆ n → n ∈ fFn n` -> contradicts `n` reaching `cardM M₁`!
      have hstep_all : ∀ j : M, j ∈ₘ cardM M₁ → j ∈ₘ fFn j → succOrdM j ∈ₘ cardM M₁ ∧ succOrdM j ∈ₘ fFn (succOrdM j) := by
        intro j hj hjl
        have hsj_le : succOrdM j ⊆ₘ fFn j := fun z hz =>
          (mem_succOrdM.mp hz).elim (fun h => h ▸ hjl)
            (fun hzj => (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω _ (hf_lt j hj))).1 j hjl z hzj)
        have hsj_lt : succOrdM j ∈ₘ cardM M₁ := by
          rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω j hj)))
              (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω _ (hf_lt j hj)))).mp hsj_le with h1 | h2
          · exact (isOrdinalM_mem omegaM_isOrdinal hmω).1 _ (hf_lt j hj) _ h1
          · exact h2 ▸ hf_lt j hj
        have hlt2 : fFn j ∈ₘ fFn (succOrdM j) := hf_inc j (succOrdM j) hj hsj_lt (mem_succOrdM.mpr (Or.inl rfl))
        refine ⟨hsj_lt, ?_⟩
        rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω j hj)))
            (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω _ (hf_lt j hj)))).mp hsj_le with h1 | h2
        · exact (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω _ (hf_lt _ hsj_lt))).1 _ hlt2 _ h1
        · exact h2 ▸ hlt2
      have hP_def : Def1 M (fun k => i ∈ₘ k → k ⊆ₘ cardM M₁ → ∃ j : M, j ∈ₘ cardM M₁ ∧ k ⊆ₘ succOrdM j ∧ j ∈ₘ fFn j) := by
        have h2 : Def2 M (fun k j => j ∈ₘ cardM M₁ ∧ k ⊆ₘ succOrdM j ∧ j ∈ₘ fFn j) := by
          have c1 : Def2 M (fun _ j => j ∈ₘ cardM M₁) := Def2.of_def1_right (Def1.mem_const (cardM M₁))
          have c2 : Def2 M (fun k j => k ⊆ₘ succOrdM j) :=
            (Def2.ex_of_def3 ((Def3.of_def2_12 defFn1_succOrdM).and (Def3.of_def2_02 def2_subM))).iff_of_equiv fun k j =>
              ⟨fun ⟨_s, hs, hsub⟩ => hs ▸ hsub, fun h => ⟨succOrdM j, rfl, h⟩⟩
          have c3 : Def2 M (fun _ j => j ∈ₘ fFn j) := Def2.of_def1_right (
            (Def1.ex_of_def2 (hfFn_def.and Def2.mem)).iff_of_equiv fun j =>
              ⟨fun ⟨_v, hv, hm⟩ => hv ▸ hm, fun h => ⟨fFn j, rfl, h⟩⟩)
          exact c1.and (c2.and c3)
        exact (Def1.const_mem i).imp ((Def1.of_def2_right (cardM M₁) def2_subM).imp (Def1.ex_of_def2 h2))
      obtain ⟨j, hjM, hMsub, hjl⟩ := omegaM_ind hP_def
        (fun h => (notMem_emptyM i h).elim)
        (fun k hk ih hik hsk => by
          rcases mem_succOrdM.mp hik with rfl | hik'
          · exact ⟨i, hi, subM_refl (succOrdM i), hlt⟩
          · obtain ⟨j, hjM, hksub, hjl⟩ := ih hik' (fun z hz => hsk z (mem_succOrdM.mpr (Or.inr hz)))
            obtain ⟨hsjM, hsjl⟩ := hstep_all j hjM hjl
            refine ⟨succOrdM j, hsjM, fun z hz => ?_, hsjl⟩
            rcases mem_succOrdM.mp hz with rfl | hzk
            · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hk)
                (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ hmω j hjM)))).mp hksub with h1 | h2
              · exact mem_succOrdM.mpr (Or.inr h1)
              · exact h2 ▸ mem_succOrdM.mpr (Or.inl rfl)
            · exact mem_succOrdM.mpr (Or.inr (hksub z hzk)))
        (cardM M₁) hmω hi (subM_refl _)
      obtain ⟨hsjM, _⟩ := hstep_all j hjM hjl
      exact mem_irreflM (succOrdM j) (hMsub _ hsjM)
    intro b hb
    obtain ⟨i, hi, hbi⟩ := hsp.2.1.2 b hb
    have h1 := hf_eq_id i hi
    have h2 := appM_invFuncM_right hsp.2.1 (hψ_M'_M₁ _ (hφ_M' _ (appM_mem hsp.2.1.1.1 hi)))
    rw [← hbi]; dsimp only [fFn] at h1; rw [← h2, h1]
  -- Now apply homogeneity of `H₁` on `z := ordCollapseM Z` and `compM ψ z (cardM Z)`!
  obtain ⟨hz_κ, hz_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 (mem_finSubM.mpr ⟨hZ_κ, hZ_fin⟩)
  have hKZ : cardM Z ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hZ_fin
  have hu_sub_Z : ranM u ⊆ₘ ranM (ordCollapseM Z) := hz_ran.symm ▸ fun z hz => mem_unionM.mpr (Or.inl hz)
  have hu'_sub_Z : ranM u' ⊆ₘ ranM (ordCollapseM Z) := hz_ran.symm ▸ fun z hz => mem_unionM.mpr (Or.inr hz)
  obtain ⟨p₁, hp₁T, hfp₁, hp₁eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hpT rfl hKZ (hsub_inc (subM_trans hA012_H₁ hH₁_sub) hu_inc) hz_κ hu_sub_Z
  obtain ⟨p₂, hp₂T, hfp₂, hp₂eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hpT rfl hKZ (hsub_inc hH₁_sub hu'_inc) hz_κ hu'_sub_Z
  have hidZ : ∀ (k' t' : M), t' ∈ₘ incTuplesM k' κ → ranM t' ⊆ₘ ranM (ordCollapseM Z) →
      compM (mkFuncM (ranM (ordCollapseM Z)) Def2.eq) t' k' = t' := fun k' t' ht' hsub' => by
    obtain ⟨hf, _⟩ := mem_incTuplesM.mp ht'
    have hfZ : IsFuncM t' k' (ranM (ordCollapseM Z)) :=
      ⟨fun a ha => by rcases mem_prodM.mp (hf.1 a ha) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub' y (mem_ranM.mpr ⟨i, ha⟩)⟩,
       fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hf.2 i hi; exact ⟨y, hsub' y (mem_ranM.mpr ⟨i, hiy⟩), hiy, hu⟩⟩
    apply func_extM (isFuncM_compM hfZ (isFuncM_mkFuncM Def2.eq fun z hz => hZ_κ z (hz_ran ▸ hz))) hf
    intro i hi
    rw [appM_compM hfZ (isFuncM_mkFuncM Def2.eq fun z hz => hZ_κ z (hz_ran ▸ hz)) hi,
        appM_mkFuncM Def2.eq (fun z hz => hZ_κ z (hz_ran ▸ hz)) (appM_mem hfZ hi)]
  have hp₁_id : (sndM p₁ ⬝ₘ ordCollapseM Z) = x := by
    have h := hp₁eq (mkFuncM (ranM (ordCollapseM Z)) Def2.eq) (isFuncM_mkFuncM Def2.eq fun z hz => hZ_κ z (hz_ran ▸ hz))
    rw [hidZ _ _ hz_κ (subM_refl _), hidZ _ _ (hsub_inc (subM_trans hA012_H₁ hH₁_sub) hu_inc) hu_sub_Z] at h
    exact h.trans hpx
  have hp₂_id : (sndM p₂ ⬝ₘ ordCollapseM Z) = x := by
    have h := hp₂eq (mkFuncM (ranM (ordCollapseM Z)) Def2.eq) (isFuncM_mkFuncM Def2.eq fun z hz => hZ_κ z (hz_ran ▸ hz))
    rw [hidZ _ _ hz_κ (subM_refl _), hidZ _ _ (hsub_inc hH₁_sub hu'_inc) hu'_sub_Z] at h
    exact h.trans hu'_eq_x
  have hψ_H₁ : IsFuncM ψ Z H₁ :=
    ⟨fun r hr => by
      rcases mem_prodM.mp (hψ_fn.1 r hr) with ⟨a, ha, y, _, rfl⟩
      have hyeq : y = (ψ ⬝ₘ a) := (appM_eq_of_mem hψ_fn hr).symm
      rw [hyeq]; refine opairM_mem_prodM.mpr ⟨ha, ?_⟩
      by_cases haM : a ∈ₘ (M₁ ∪ₘ M')
      · exact (mem_unionM.mp (hψ_img a haM)).elim (fun h => hA₀ _ (hM''sub_A₀ _ h)) (fun h => hA₁ _ (mem_interM.mp h).2)
      · rw [hψ_fix a (mem_sdiffM.mpr ⟨ha, haM⟩)]; exact hZ_H₁ a ha,
     fun a ha => by
      obtain ⟨y, _, hay, hu⟩ := hψ_fn.2 a ha
      have hyeq : y = (ψ ⬝ₘ a) := (appM_eq_of_mem hψ_fn hay).symm
      refine ⟨y, ?_, hay, hu⟩; rw [hyeq]
      by_cases haM : a ∈ₘ (M₁ ∪ₘ M')
      · exact (mem_unionM.mp (hψ_img a haM)).elim (fun h => hA₀ _ (hM''sub_A₀ _ h)) (fun h => hA₁ _ (mem_interM.mp h).2)
      · rw [hψ_fix a (mem_sdiffM.mpr ⟨ha, haM⟩)]; exact hZ_H₁ a ha⟩
  have hz_Z : ordCollapseM Z ∈ₘ incTuplesM (cardM Z) Z := by
    obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hz_κ
    exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hz_ran ▸ mem_ranM.mpr ⟨i, hr⟩⟩,
      fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hf.2 i hi; exact ⟨y, hz_ran ▸ mem_ranM.mpr ⟨i, hiy⟩, hiy, hu⟩⟩, hinc⟩
  have hz_H₁ : ordCollapseM Z ∈ₘ incTuplesM (cardM Z) H₁ := hsub_inc hZ_H₁ hz_Z
  have hψz_H₁ : compM ψ (ordCollapseM Z) (cardM Z) ∈ₘ incTuplesM (cardM Z) H₁ :=
    compM_mem_incTuplesM hψ_H₁ hψ_inc hz_Z
  -- `compM ψ u' (fstM p) = u`!
  have hψu'_eq_u : compM ψ u' (fstM p) = u := by
    obtain ⟨hufn, _⟩ := mem_incTuplesM.mp hu_inc
    obtain ⟨hu'fn, _⟩ := mem_incTuplesM.mp hu'_inc
    have hu'Z : IsFuncM u' (fstM p) Z :=
      ⟨fun r hr => by rcases mem_prodM.mp (hu'fn.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨i, hr⟩))⟩,
       fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hu'fn.2 i hi; exact ⟨y, mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨i, hiy⟩)), hiy, hu⟩⟩
    apply func_extM (isFuncM_compM hu'Z hψ_fn) (mem_incTuplesM.mp (hsub_inc (subM_trans hA012_H₁ hH₁_sub) hu_inc)).1
    intro i hi
    rw [appM_compM hu'Z hψ_fn hi, hu'_app i hi]
    have hui_ran : (u ⬝ₘ i) ∈ₘ ranM u := mem_ranM.mpr ⟨i, opairM_appM_mem hufn hi⟩
    by_cases hM : (u ⬝ₘ i) ∈ₘ M₁
    · exact hψφ_id _ hM
    · rw [hφ_fix _ (mem_sdiffM.mpr ⟨mem_unionM.mpr (Or.inl hui_ran), hM⟩)]
      have hnotM : ¬ ((u ⬝ₘ i) ∈ₘ (M₁ ∪ₘ M')) := fun h =>
        (mem_unionM.mp h).elim hM (fun hM' => hM (mem_interM.mpr ⟨hui_ran, hM'_sub_A₁ _ hM'⟩))
      exact hψ_fix _ (mem_sdiffM.mpr ⟨mem_unionM.mpr (Or.inl hui_ran), hnotM⟩)
  -- `compM ψ u (fstM p) ∈ incTuplesM (fstM p) (A₀ ∪ A₂)`!
  have hψu_inc : compM ψ u (fstM p) ∈ₘ incTuplesM (fstM p) (A₀ ∪ₘ A₂) := by
    obtain ⟨hufn, huinc⟩ := mem_incTuplesM.mp hu_inc
    have huZ : IsFuncM u (fstM p) Z :=
      ⟨fun r hr => by rcases mem_prodM.mp (hufn.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_unionM.mpr (Or.inl (mem_ranM.mpr ⟨i, hr⟩))⟩,
       fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hufn.2 i hi; exact ⟨y, mem_unionM.mpr (Or.inl (mem_ranM.mpr ⟨i, hiy⟩)), hiy, hu⟩⟩
    have hψ_u_A02 : ∀ i : M, i ∈ₘ fstM p → (ψ ⬝ₘ (u ⬝ₘ i)) ∈ₘ (A₀ ∪ₘ A₂) := fun i hi => by
      have hui_ran : (u ⬝ₘ i) ∈ₘ ranM u := mem_ranM.mpr ⟨i, opairM_appM_mem hufn hi⟩
      by_cases hM : (u ⬝ₘ i) ∈ₘ M₁
      · exact mem_unionM.mpr (Or.inl (hM''sub_A₀ _ (hψ_M₁_M'' _ hM)))
      · have hnotM : ¬ ((u ⬝ₘ i) ∈ₘ (M₁ ∪ₘ M')) := fun h =>
          (mem_unionM.mp h).elim hM (fun hM' => hM (mem_interM.mpr ⟨hui_ran, hM'_sub_A₁ _ hM'⟩))
        rw [hψ_fix _ (mem_sdiffM.mpr ⟨mem_unionM.mpr (Or.inl hui_ran), hnotM⟩)]
        rcases mem_unionM.mp (appM_mem hufn hi) with h01' | h2
        · rcases mem_unionM.mp h01' with h0 | h1
          · exact mem_unionM.mpr (Or.inl h0)
          · exact (hM (mem_interM.mpr ⟨hui_ran, h1⟩)).elim
        · exact mem_unionM.mpr (Or.inr h2)
    have hcomp_fn : IsFuncM (compM ψ u (fstM p)) (fstM p) (A₀ ∪ₘ A₂) := by
      have hc := isFuncM_compM huZ hψ_fn
      refine ⟨fun r hr => ?_, fun i hi => ?_⟩
      · rcases mem_prodM.mp (hc.1 r hr) with ⟨i, hi, y, _, rfl⟩
        have hy : y = (ψ ⬝ₘ (u ⬝ₘ i)) := (appM_eq_of_mem hc hr).symm.trans (appM_compM huZ hψ_fn hi)
        exact opairM_mem_prodM.mpr ⟨hi, hy ▸ hψ_u_A02 i hi⟩
      · obtain ⟨y, _, hiy, hu⟩ := hc.2 i hi
        have hy : y = (ψ ⬝ₘ (u ⬝ₘ i)) := (appM_eq_of_mem hc hiy).symm.trans (appM_compM huZ hψ_fn hi)
        exact ⟨y, hy ▸ hψ_u_A02 i hi, hiy, hu⟩
    refine mem_incTuplesM.mpr ⟨hcomp_fn, fun i j hi hj hij => ?_⟩
    rw [appM_compM huZ hψ_fn hi, appM_compM huZ hψ_fn hj]
    exact hψ_inc _ _ (appM_mem huZ hi) (appM_mem huZ hj) (huinc i j hi hj hij)
  have hfinal := (hHom p₁ p₂ (cardM Z) (ordCollapseM Z) (compM ψ (ordCollapseM Z) (cardM Z))
    hp₁T hp₂T hKZ hfp₁ hfp₂ hz_H₁ hψz_H₁).1.mp (hp₁_id.trans hp₂_id.symm)
  rw [hp₁eq ψ (hz_ran.symm ▸ hψ_fn), hp₂eq ψ (hz_ran.symm ▸ hψ_fn), hψu'_eq_u, hpx] at hfinal
  exact (mem_evalTM hT_ops (subM_trans hA02_H₁ hH₁_sub)).mpr ⟨p, hpT, compM ψ u (fstM p), hψu_inc, hfinal⟩

/-- **Regressive truncation below a block**: if `A₀ < A₁` in `H₁`, `e₀` is an `ω`-block cofinal in
`A₀`, and `x ∈ evalTM κ T (A₀ ∪ A₁)` satisfies `x < min(A₁)`, then `x ∈ evalTM κ T A₀`! -/
private lemma regressive_below_block {κ H₁ T A₀ A₁ e₀ x b₀ : M}
    (hκ : IsInfCardinalM κ) (hH₁_sub : H₁ ⊆ₘ κ)
    (hT_ops : IsTaggedOpsM κ T)
    (hReg : ∀ p r t₁ t₂ : M, p ∈ₘ T → r ∈ₘ fstM p →
      t₁ ∈ₘ incTuplesM (fstM p) H₁ → t₂ ∈ₘ incTuplesM (fstM p) H₁ →
      (sndM p ⬝ₘ t₁) ∈ₘ (t₁ ⬝ₘ r) →
      (∀ j : M, j ∈ₘ r → (t₁ ⬝ₘ j) = (t₂ ⬝ₘ j)) →
      (sndM p ⬝ₘ t₁) = (sndM p ⬝ₘ t₂))
    (hA₀ : A₀ ⊆ₘ H₁) (hA₁ : A₁ ⊆ₘ H₁)
    (he₀ : e₀ ∈ₘ incTuplesM (omegaM M) κ) (he₀_sub : ranM e₀ ⊆ₘ A₀)
    (he₀_cof : ∀ a : M, a ∈ₘ A₀ → ∃ n : M, n ∈ₘ omegaM M ∧ a ∈ₘ (e₀ ⬝ₘ n))
    (_h01 : ∀ a b : M, a ∈ₘ A₀ → b ∈ₘ A₁ → a ∈ₘ b)
    (hb₀ : ∀ b : M, b ∈ₘ A₁ → b₀ ⊆ₘ b)
    (hx : x ∈ₘ evalTM κ T (A₀ ∪ₘ A₁)) (hx_lt : x ∈ₘ b₀) :
    x ∈ₘ evalTM κ T A₀ := by
  have hA01_H₁ : (A₀ ∪ₘ A₁) ⊆ₘ H₁ := fun z hz => (mem_unionM.mp hz).elim (hA₀ z) (hA₁ z)
  rcases (mem_evalTM hT_ops (subM_trans hA01_H₁ hH₁_sub)).mp hx with ⟨p, hpT, u, hu_inc, hpx⟩
  obtain ⟨hufn, huinc⟩ := mem_incTuplesM.mp hu_inc
  have hkω : fstM p ∈ₘ omegaM M := (hT_ops p hpT).1
  by_cases hhit : ∃ i : M, i ∈ₘ fstM p ∧ (u ⬝ₘ i) ∈ₘ A₁
  · -- Pick the LEAST `r ∈ fstM p` with `u ⬝ₘ r ∈ A₁`!
    have hr_def : Def1 M (fun i => i ∈ₘ fstM p ∧ (u ⬝ₘ i) ∈ₘ A₁) :=
      (Def1.mem_const (fstM p)).and (Def1.comp_fn (DefFn2.fix_left defFn2_appM u) (Def1.mem_const A₁))
    obtain ⟨r, hr_ord, ⟨hr_k, hur_A₁⟩, hr_min⟩ := ord_least hr_def
      (by obtain ⟨i, hi, hi1⟩ := hhit; exact ⟨i, isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hkω) hi, hi, hi1⟩)
    -- Every `j ∈ r` has `u ⬝ₘ j ∈ A₀`, and every `j ∈ fstM p` with `r ⊆ j` has `u ⬝ₘ j ∈ A₁`!
    have hlt_A₀ : ∀ j : M, j ∈ₘ r → (u ⬝ₘ j) ∈ₘ A₀ := fun j hj => by
      have hjk : j ∈ₘ fstM p := (isOrdinalM_mem omegaM_isOrdinal hkω).1 r hr_k j hj
      exact (mem_unionM.mp (appM_mem hufn hjk)).elim id fun h1 => (hr_min j hj ⟨hjk, h1⟩).elim
    -- Pick a tail of `e₀` strictly above all `{u ⬝ₘ j : j ∈ r}` to replace the tail `u ⬝ₘ [r, fstM p)` inside `A₀`!
    have hex_n₀ : ∃ n₀ : M, n₀ ∈ₘ omegaM M ∧ ∀ j : M, j ∈ₘ r → (u ⬝ₘ j) ∈ₘ (e₀ ⬝ₘ n₀) := by
      by_cases hr0 : r = emptyM M
      · exact ⟨emptyM M, natToM_mem_omegaM 0, fun j hj => (notMem_emptyM j (hr0 ▸ hj)).elim⟩
      · have hrω : r ∈ₘ omegaM M := omegaM_isOrdinal.1 (fstM p) hkω r hr_k
        have hpred : ∃ r' : M, r' ∈ₘ omegaM M ∧ r = succOrdM r' := by
          have hQ' : Def1 M (fun k => k ≠ emptyM M → ∃ r' : M, r' ∈ₘ omegaM M ∧ k = succOrdM r') :=
            (Def1.eq_const (emptyM M)).not.imp (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
              (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
          exact omegaM_ind hQ' (fun h => (h rfl).elim) (fun a ha _ _ => ⟨a, ha, rfl⟩) r hrω hr0
        obtain ⟨r', _, hreq⟩ := hpred
        have hr'r : r' ∈ₘ r := hreq.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
        obtain ⟨n₀, hn₀, hlt0⟩ := he₀_cof _ (hlt_A₀ r' hr'r)
        refine ⟨n₀, hn₀, fun j hj => ?_⟩
        rw [hreq] at hj
        rcases mem_succOrdM.mp hj with rfl | hjr'
        · exact hlt0
        · have hjlt := huinc j r' ((isOrdinalM_mem omegaM_isOrdinal hkω).1 r hr_k j (hreq.symm ▸ mem_succOrdM.mpr (Or.inr hjr')))
            ((isOrdinalM_mem omegaM_isOrdinal hkω).1 r hr_k r' hr'r) hjr'
          exact (isOrdinalM_mem hκ.1.1 (appM_mem (mem_incTuplesM.mp he₀).1 hn₀)).1 _ hlt0 _ hjlt
    obtain ⟨n₀, hn₀, htop⟩ := hex_n₀
    -- Define `u₂ : fstM p → A₀` agreeing with `u` on `r`, and mapping `j ≥ r` to `e₀ ⬝ₘ (n₀ + j)`!
    -- Even simpler: use `exists_fin_above_in_block` on `{e₀ ⬝ₘ n₀}` with `m = fstM p`, take `ordCollapseM M' : fstM p → M'`, and glue `u ↾ r` with `ordCollapseM M' ↾ (fstM p \ r)`!
    have hsing_fin : singM (e₀ ⬝ₘ n₀) ∈ₘ finSubM (ranM e₀) := mem_finSubM.mpr
      ⟨fun z hz => (mem_singM.mp hz) ▸ mem_ranM.mpr ⟨n₀, opairM_appM_mem (mem_incTuplesM.mp he₀).1 hn₀⟩,
       isFiniteM_singM _⟩
    obtain ⟨M', hM'fin, hM'card, hM'ab⟩ := exists_fin_above_in_block hκ.1.1 he₀ hkω hsing_fin
    have hM'sub_A₀ : M' ⊆ₘ A₀ := subM_trans (mem_finSubM.mp hM'fin).1 he₀_sub
    have hM'sub_κ : M' ⊆ₘ κ := subM_trans hM'sub_A₀ (subM_trans hA₀ hH₁_sub)
    have hsp' := ordCollapseM_fin_dom hκ.1.1 hM'sub_κ (mem_finSubM.mp hM'fin).2
    let tail := ordCollapseM M'
    have htail_fn : IsFuncM tail (fstM p) A₀ := by
      have h1 : IsFuncM tail (fstM p) M' := hM'card ▸ hsp'.2.1.1.1
      exact ⟨fun q hq => by rcases mem_prodM.mp (h1.1 q hq) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hM'sub_A₀ y hy⟩,
        fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := h1.2 i hi; exact ⟨y, hM'sub_A₀ y hy, hiy, hu⟩⟩
    have hu₂_def : DefFn1 M (fun i => open Classical in if i ∈ₘ r then (u ⬝ₘ i) else (tail ⬝ₘ i)) := by
      have hcond : Def1 M (fun i => i ∈ₘ r) := Def1.mem_const r
      exact (((Def2.of_def1_left hcond).and (DefFn2.fix_left defFn2_appM u)).or
        ((Def2.of_def1_left hcond.not).and (DefFn2.fix_left defFn2_appM tail))).iff_of_equiv fun i y => by
        by_cases hc : i ∈ₘ r <;> simp [hc]
    have hu₂_range : ∀ i : M, i ∈ₘ fstM p → (open Classical in if i ∈ₘ r then (u ⬝ₘ i) else (tail ⬝ₘ i)) ∈ₘ A₀ := fun i hi => by
      by_cases hc : i ∈ₘ r
      · simp [hc, hlt_A₀ i hc]
      · simp [hc, appM_mem htail_fn hi]
    let u₂ := mkFuncM (fstM p) hu₂_def
    have hu₂_inc : u₂ ∈ₘ incTuplesM (fstM p) A₀ := by
      refine mem_incTuplesM.mpr ⟨isFuncM_mkFuncM hu₂_def hu₂_range, fun i j hi hj hij => ?_⟩
      rw [appM_mkFuncM hu₂_def hu₂_range hi, appM_mkFuncM hu₂_def hu₂_range hj]
      by_cases hir : i ∈ₘ r <;> by_cases hjr : j ∈ₘ r
      · simp only [hir, hjr, ↓reduceIte]; exact huinc i j hi hj hij
      · simp only [hir, hjr, ↓reduceIte]
        have h1 := htop i hir
        have h2 := hM'ab (e₀ ⬝ₘ n₀) (tail ⬝ₘ j) (mem_singM.mpr rfl) (appM_mem (hM'card ▸ hsp'.2.1.1.1) hj)
        exact (isOrdinalM_mem hκ.1.1 (hH₁_sub _ (hA₀ _ (appM_mem htail_fn hj)))).1 _ h2 _ h1
      · exfalso; exact hir (hr_ord.1 j hjr i hij)
      · simp only [hir, hjr, ↓reduceIte]
        exact (hsp'.2.2 i j (hM'card.symm ▸ hi) (hM'card.symm ▸ hj)).mp hij
    have hu_H₁ : u ∈ₘ incTuplesM (fstM p) H₁ := mem_incTuplesM.mpr
      ⟨⟨fun q hq => by rcases mem_prodM.mp (hufn.1 q hq) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hA01_H₁ y hy⟩,
        fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := hufn.2 i hi; exact ⟨y, hA01_H₁ y hy, hiy, hu⟩⟩, huinc⟩
    have hu₂_H₁ : u₂ ∈ₘ incTuplesM (fstM p) H₁ := by
      obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hu₂_inc
      exact mem_incTuplesM.mpr ⟨⟨fun q hq => by rcases mem_prodM.mp (hf.1 q hq) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hA₀ y hy⟩,
        fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := hf.2 i hi; exact ⟨y, hA₀ y hy, hiy, hu⟩⟩, hinc⟩
    have hx_reg : (sndM p ⬝ₘ u) ∈ₘ (u ⬝ₘ r) := by
      rw [hpx]; exact hb₀ (u ⬝ₘ r) hur_A₁ x hx_lt
    have hag : ∀ j : M, j ∈ₘ r → (u ⬝ₘ j) = (u₂ ⬝ₘ j) := fun j hj => by
      have hjk : j ∈ₘ fstM p := (isOrdinalM_mem omegaM_isOrdinal hkω).1 r hr_k j hj
      rw [appM_mkFuncM hu₂_def hu₂_range hjk]; simp [hj]
    have heq := hReg p r u u₂ hpT hr_k hu_H₁ hu₂_H₁ hx_reg hag
    exact (mem_evalTM hT_ops (subM_trans hA₀ hH₁_sub)).mpr ⟨p, hpT, u₂, hu₂_inc, heq.symm.trans hpx⟩
  · -- `ranM u ⊆ A₀` already!
    have hu_A₀ : u ∈ₘ incTuplesM (fstM p) A₀ := by
      refine mem_incTuplesM.mpr ⟨⟨fun q hq => ?_, fun i hi => ?_⟩, huinc⟩
      · rcases mem_prodM.mp (hufn.1 q hq) with ⟨i, hi, y, hy, rfl⟩
        have hy0 : y ∈ₘ A₀ := (mem_unionM.mp hy).elim id fun h1 =>
          (hhit ⟨i, hi, (appM_eq_of_mem hufn hq).symm ▸ h1⟩).elim
        exact opairM_mem_prodM.mpr ⟨hi, hy0⟩
      · obtain ⟨y, hy, hiy, hu⟩ := hufn.2 i hi
        have hy0 : y ∈ₘ A₀ := (mem_unionM.mp hy).elim id fun h1 =>
          (hhit ⟨i, hi, (appM_eq_of_mem hufn hiy).symm ▸ h1⟩).elim
        exact ⟨y, hy0, hiy, hu⟩
    exact (mem_evalTM hT_ops (subM_trans hA₀ hH₁_sub)).mpr ⟨p, hpT, u, hu_A₀, hpx⟩

/-- Every `evalIsoM` map is a `T`-homomorphism on all `a ∈ funsM (fstM p) (evalTM κ T A)`! -/
private lemma evalIsoM_hom {κ H₁ T A B g : M}
    (hκ : IsInfCardinalM κ) (hH₁_sub : H₁ ⊆ₘ κ)
    (hT_ops : IsTaggedOpsM κ T)
    (hProj : ∀ k i : M, k ∈ₘ omegaM M → i ∈ₘ k →
      ∃ f : M, opairM k f ∈ₘ T ∧ ∀ t : M, t ∈ₘ funsM k κ → (f ⬝ₘ t) = (t ⬝ₘ i))
    (hComp : ∀ q m fs : M, q ∈ₘ T → m ∈ₘ omegaM M →
      fs ∈ₘ funsM (fstM q) T → (∀ i : M, i ∈ₘ fstM q → fstM (fs ⬝ₘ i) = m) →
      opairM m (tagCompFn κ (fstM q) (sndM q) m fs) ∈ₘ T)
    (hA : A ⊆ₘ H₁) (hB : B ⊆ₘ H₁)
    (hg_bij : IsBijM g A B)
    (hg_inc : ∀ a₁ a₂ : M, a₁ ∈ₘ A → a₂ ∈ₘ A → a₁ ∈ₘ a₂ → (g ⬝ₘ a₁) ∈ₘ (g ⬝ₘ a₂))
    {Φ : M} (hΦ_fn : IsFuncM Φ (evalTM κ T A) (evalTM κ T B))
    (hΦ_app : ∀ p t : M, p ∈ₘ T → t ∈ₘ incTuplesM (fstM p) A →
      (Φ ⬝ₘ (sndM p ⬝ₘ t)) = (sndM p ⬝ₘ compM g t (fstM p)))
    {p a : M} (hp : p ∈ₘ T) (ha : a ∈ₘ funsM (fstM p) (evalTM κ T A)) :
    (Φ ⬝ₘ (sndM p ⬝ₘ a)) = (sndM p ⬝ₘ compM Φ a (fstM p)) := by
  set ω := omegaM M
  have hAκ : A ⊆ₘ κ := subM_trans hA hH₁_sub
  have hBκ : B ⊆ₘ κ := subM_trans hB hH₁_sub
  have hmω : fstM p ∈ₘ ω := (hT_ops p hp).1
  have ha_fn : IsFuncM a (fstM p) (evalTM κ T A) := mem_funsM.mp ha
  -- Collect a single finite `W ⊆ A` simultaneously representing all `a ⬝ₘ i` (`i ∈ fstM p`)!
  have hQ : Def1 M (fun k => ∀ v : M, IsFuncM v k (evalTM κ T A) →
      ∃ W : M, W ∈ₘ finSubM A ∧ ∀ i : M, i ∈ₘ k →
        ∃ q : M, q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (v ⬝ₘ i)) := by
    have hbody : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 0 → ∃ t q : M, t ∈ₘ incTuplesM (cardM (xs 2)) A ∧ ranM t = xs 2 ∧
          q ∈ₘ T ∧ fstM q = cardM (xs 2) ∧ (sndM q ⬝ₘ t) = (xs 1 ⬝ₘ xs 3)) := by
      have h8 : Definable M (fun ys : Fin 8 → M =>
          cardM (ys 2) = ys 6 ∧ incTuplesM (ys 6) A = ys 7 ∧ ys 4 ∈ₘ ys 7 ∧ ranM (ys 4) = ys 2 ∧
          ys 5 ∈ₘ T ∧ fstM (ys 5) = ys 6 ∧ (sndM (ys 5) ⬝ₘ ys 4) = (ys 1 ⬝ₘ ys 3)) := by
        have c7 : Definable M (fun ys : Fin 8 → M => (sndM (ys 5) ⬝ₘ ys 4) = (ys 1 ⬝ₘ ys 3)) := by
          have h10 : Definable M (fun zs : Fin 10 → M =>
              sndM (zs 5) = zs 8 ∧ (zs 8 ⬝ₘ zs 4) = zs 9 ∧ (zs 1 ⬝ₘ zs 3) = zs 9) :=
            (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 8)).and
              ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 9)).and
                (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 9)))
          exact (Definable.ex (Definable.ex h10)).iff_of_equiv fun ys =>
            ⟨fun ⟨f, val, h1, h2, h3⟩ => by
               have h1' : sndM (ys 5) = f := h1; have h2' : (f ⬝ₘ ys 4) = val := h2; have h3' : (ys 1 ⬝ₘ ys 3) = val := h3
               rw [h1', h2', h3'],
             fun h => ⟨sndM (ys 5), sndM (ys 5) ⬝ₘ ys 4, rfl, rfl, h.symm⟩⟩
        exact (defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6)).and
          (((DefFn2.fix_right defFn2_incTuplesM A).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
            ((Definable.mem 4 7).and
              ((defFn1_ranM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 2)).and
                (((Def1.mem_const T).reindex (fun _ : Fin 1 => 5)).and
                  ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6)).and c7)))))
      have hex := (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv
        (Q := fun xs => ∃ t q : M, t ∈ₘ incTuplesM (cardM (xs 2)) A ∧ ranM t = xs 2 ∧
          q ∈ₘ T ∧ fstM q = cardM (xs 2) ∧ (sndM q ⬝ₘ t) = (xs 1 ⬝ₘ xs 3)) fun xs =>
        ⟨fun ⟨t, q, c, I, h1, h2, h3, h4, h5, h6, h7⟩ => by
           have h1' : cardM (xs 2) = c := h1; have h2' : incTuplesM c A = I := h2
           have h3' : t ∈ₘ I := h3; have h4' : ranM t = xs 2 := h4
           have h5' : q ∈ₘ T := h5; have h6' : fstM q = c := h6; have h7' : (sndM q ⬝ₘ t) = (xs 1 ⬝ₘ xs 3) := h7
           exact ⟨t, q, by rw [h1', h2']; exact h3', h4', h5', by rw [h6', h1'], h7'⟩,
         fun ⟨t, q, h3, h4, h5, h6, h7⟩ =>
           ⟨t, q, cardM (xs 2), incTuplesM (cardM (xs 2)) A, rfl, rfl, h3, h4, h5, h6, h7⟩⟩
      exact (Definable.mem 3 0).imp hex
    have h3 : Def3 M (fun m v W => W ∈ₘ finSubM A ∧ ∀ i : M, i ∈ₘ m →
        ∃ q : M, q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (v ⬝ₘ i)) :=
      (((Def1.mem_const (finSubM A)).reindex (fun _ : Fin 1 => 2)).and (Definable.all hbody)).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨hW, hall⟩
          refine ⟨hW, fun i hi => ?_⟩
          obtain ⟨t, q, ht, hran, hq, hfq, hval⟩ := hall i hi
          have hcW_ω : cardM (xs 2) ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hW).2
          have ht_eq : t = ordCollapseM (xs 2) := by
            have hran' : ranM t = xs 2 := hran
            rw [← hran']; exact (ordCollapseM_ranM_incTuplesM hκ.1.1 hAκ hcW_ω ht).1.symm
          exact ⟨q, hq, hfq, ht_eq ▸ hval⟩
        · rintro ⟨hW, hall⟩
          refine ⟨hW, fun i hi => ?_⟩
          obtain ⟨q, hq, hfq, hval⟩ := hall i hi
          have hWκ : xs 2 ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hAκ z ((mem_finSubM.mp hW).1 z hz), (mem_finSubM.mp hW).2⟩
          obtain ⟨hcol_inc, hcol_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hWκ
          have hcol_A : ordCollapseM (xs 2) ∈ₘ incTuplesM (cardM (xs 2)) A := by
            obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hcol_inc
            refine mem_incTuplesM.mpr ⟨⟨fun r hr => ?_, fun j hj => ?_⟩, hinc⟩
            · rcases mem_prodM.mp (hf.1 r hr) with ⟨j, hj, y, _, rfl⟩
              have hyW : y ∈ₘ xs 2 := hcol_ran ▸ mem_ranM.mpr ⟨j, hr⟩
              exact opairM_mem_prodM.mpr ⟨hj, (mem_finSubM.mp hW).1 y hyW⟩
            · obtain ⟨y, _, hjy, huniq⟩ := hf.2 j hj
              have hyW : y ∈ₘ xs 2 := hcol_ran ▸ mem_ranM.mpr ⟨j, hjy⟩
              exact ⟨y, (mem_finSubM.mp hW).1 y hyW, hjy, huniq⟩
          exact ⟨ordCollapseM (xs 2), q, hcol_A, hcol_ran, hq, hfq, hval⟩
    exact Def1.all_of_def2 (((Def2.of_def3_third (evalTM κ T A) def3_isFuncM).swap).imp (Def2.ex_of_def3 h3))
  have hid_fn : ∀ (W : M), W ⊆ₘ κ → IsFuncM (mkFuncM W Def2.eq) W κ := fun W hW =>
    isFuncM_mkFuncM Def2.eq fun z hz => hW z hz
  have hid_app : ∀ (W z : M), W ⊆ₘ κ → z ∈ₘ W → (mkFuncM W Def2.eq ⬝ₘ z) = z := fun W z hW hz =>
    appM_mkFuncM Def2.eq (fun x hx => hW x hx) hz
  have hid_comp : ∀ (W k' t' : M), W ⊆ₘ κ → t' ∈ₘ incTuplesM k' κ → ranM t' ⊆ₘ W →
      compM (mkFuncM W Def2.eq) t' k' = t' := fun W k' t' hW ht' hsub => by
    obtain ⟨ht_fn, _⟩ := mem_incTuplesM.mp ht'
    have ht_W : IsFuncM t' k' W :=
      ⟨fun q hq => by rcases mem_prodM.mp (ht_fn.1 q hq) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y (mem_ranM.mpr ⟨i, hq⟩)⟩,
       fun i hi => by obtain ⟨y, _, hiy, hu⟩ := ht_fn.2 i hi; exact ⟨y, hsub y (mem_ranM.mpr ⟨i, hiy⟩), hiy, hu⟩⟩
    apply func_extM (isFuncM_compM ht_W (hid_fn W hW)) ht_fn
    intro i hi; rw [appM_compM ht_W (hid_fn W hW) hi, hid_app W _ hW (appM_mem ht_W hi)]
  obtain ⟨W, hW, hW_all⟩ := omegaM_ind hQ
    (fun _ _ => ⟨emptyM M, mem_finSubM.mpr ⟨emptyM_sub A, isFiniteM_empty⟩, fun i hi => (notMem_emptyM i hi).elim⟩)
    (fun m hm ih v hv => by
      obtain ⟨W₁, hW₁, hW₁_all⟩ := ih (restrictM v m) (isFuncM_restrict hv fun z hz => mem_succOrdM.mpr (Or.inr hz))
      have hvm : (v ⬝ₘ m) ∈ₘ evalTM κ T A := appM_mem hv (mem_succOrdM.mpr (Or.inl rfl))
      rcases (mem_evalTM hT_ops hAκ).mp hvm with ⟨qm, hqmT, tm, htm_inc, htm_eq⟩
      have hW₂_fin : ranM tm ∈ₘ finSubM A := by
        obtain ⟨hfn, _⟩ := mem_incTuplesM.mp htm_inc
        have hsub : ranM tm ⊆ₘ A := fun y hy => by
          rcases mem_ranM.mp hy with ⟨j, hjy⟩; exact (opairM_mem_prodM.mp (hfn.1 _ hjy)).2
        have hc := (ordCollapseM_ranM_incTuplesM hκ.1.1 hAκ (hT_ops qm hqmT).1 htm_inc).2
        exact mem_finSubM.mpr ⟨hsub, isFiniteM_iff_cardM_mem_omegaM.mpr (hc.symm ▸ (hT_ops qm hqmT).1)⟩
      let W := W₁ ∪ₘ ranM tm
      have hW_fin : W ∈ₘ finSubM A := mem_finSubM.mpr
        ⟨fun z hz => (mem_unionM.mp hz).elim ((mem_finSubM.mp hW₁).1 z) ((mem_finSubM.mp hW₂_fin).1 z),
         isFiniteM_union (mem_finSubM.mp hW₁).2 (mem_finSubM.mp hW₂_fin).2⟩
      have hWκ : W ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hAκ z ((mem_finSubM.mp hW_fin).1 z hz), (mem_finSubM.mp hW_fin).2⟩
      have hW₁κ : W₁ ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hAκ z ((mem_finSubM.mp hW₁).1 z hz), (mem_finSubM.mp hW₁).2⟩
      obtain ⟨hw_inc, hw_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hWκ
      obtain ⟨hw₁_inc, hw₁_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hW₁κ
      have hKω : cardM W ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hW_fin).2
      have hWsubκ : ranM (ordCollapseM W) ⊆ₘ κ := hw_ran.symm ▸ (mem_finSubM.mp hWκ).1
      refine ⟨W, hW_fin, fun i hi => ?_⟩
      rcases mem_succOrdM.mp hi with rfl | him
      · have htm_κ : tm ∈ₘ incTuplesM (fstM qm) κ := by
          obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp htm_inc
          exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨x, hx, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hx, hAκ y hy⟩,
            fun x hx => by obtain ⟨y, hy, hxy, hu⟩ := hf.2 x hx; exact ⟨y, hAκ y hy, hxy, hu⟩⟩, hinc⟩
        have htm_sub : ranM tm ⊆ₘ ranM (ordCollapseM W) := by rw [hw_ran]; exact fun z hz => mem_unionM.mpr (Or.inr hz)
        obtain ⟨q', hq'T, hfq', hq'eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hqmT rfl hKω htm_κ hw_inc htm_sub
        have h1 := hq'eq (mkFuncM (ranM (ordCollapseM W)) Def2.eq) (hid_fn _ hWsubκ)
        rw [hid_comp _ _ _ hWsubκ hw_inc (subM_refl _), hid_comp _ _ _ hWsubκ htm_κ htm_sub] at h1
        exact ⟨q', hq'T, hfq', h1.trans htm_eq⟩
      · obtain ⟨qi, hqiT, hfqi, hqieq⟩ := hW₁_all i him
        have hw₁_sub : ranM (ordCollapseM W₁) ⊆ₘ ranM (ordCollapseM W) := by rw [hw₁_ran, hw_ran]; exact fun z hz => mem_unionM.mpr (Or.inl hz)
        obtain ⟨q', hq'T, hfq', hq'eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hqiT hfqi hKω hw₁_inc hw_inc hw₁_sub
        have h1 := hq'eq (mkFuncM (ranM (ordCollapseM W)) Def2.eq) (hid_fn _ hWsubκ)
        rw [hid_comp _ _ _ hWsubκ hw_inc (subM_refl _), hid_comp _ _ _ hWsubκ hw₁_inc hw₁_sub] at h1
        rw [appM_restrict hv (fun z hz => mem_succOrdM.mpr (Or.inr hz)) him] at hqieq
        exact ⟨q', hq'T, hfq', h1.trans hqieq⟩)
    (fstM p) hmω a ha_fn
  -- Pick `fs : fstM p → T` via Choice!
  have hsel_def : Def2 M (fun i q => q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (a ⬝ₘ i)) := by
    have c1 : Def2 M (fun _ q => q ∈ₘ T ∧ fstM q = cardM W) :=
      Def2.of_def1_right ((Def1.mem_const T).and (Def1.comp_fn defFn1_fstM (Def1.eq_const (cardM W))))
    have c2 : Def2 M (fun i q => (sndM q ⬝ₘ ordCollapseM W) = (a ⬝ₘ i)) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          sndM (xs 1) = xs 2 ∧ (xs 2 ⬝ₘ ordCollapseM W) = xs 3 ∧ (a ⬝ₘ xs 0) = xs 3) :=
        (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
          (((DefFn2.fix_right defFn2_appM (ordCollapseM W)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            ((DefFn2.fix_left defFn2_appM a).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨f, val, h1, h2, h3⟩ => by
           have h1' : sndM (xs 1) = f := h1; have h2' : (f ⬝ₘ ordCollapseM W) = val := h2; have h3' : (a ⬝ₘ xs 0) = val := h3
           dsimp only; rw [h1', h2', h3'],
         fun h => ⟨sndM (xs 1), a ⬝ₘ xs 0, rfl, h, rfl⟩⟩
    exact (c1.and c2).iff_of_equiv fun _ _ => and_assoc
  let Sfn : M → M := fun i => sepM T (Def1.of_def2_left i hsel_def)
  have hSfn_def : DefFn1 M Sfn := by
    have h3 : Def3 M (fun i y q => q ∈ₘ y ↔ q ∈ₘ T ∧
        q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (a ⬝ₘ i)) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const T)).and (Def3.of_def2_02 hsel_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun i y =>
      ⟨fun h => extM fun q => (mem_sepM (Def1.of_def2_left i hsel_def)).trans (h q).symm,
       fun h q => by rw [← h]; exact mem_sepM (Def1.of_def2_left i hsel_def)⟩
  have hFam_ne : ∀ S : M, S ∈ₘ imageM (fstM p) hSfn_def → ∃ q : M, q ∈ₘ S := fun S hS => by
    rcases (mem_imageM hSfn_def).mp hS with ⟨i, hi, rfl⟩
    obtain ⟨q, hqT, hfq, hqeq⟩ := hW_all i hi
    exact ⟨q, (mem_sepM _).mpr ⟨hqT, hqT, hfq, hqeq⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
  let fFn : M → M := fun i => ch ⬝ₘ Sfn i
  have hfFn_def : DefFn1 M fFn := DefFn1.comp hSfn_def (DefFn2.fix_left defFn2_appM ch)
  have hf_range : ∀ i : M, i ∈ₘ fstM p → fFn i ∈ₘ T := fun i hi =>
    ((mem_sepM _).mp (hch_mem _ ((mem_imageM hSfn_def).mpr ⟨i, hi, rfl⟩))).1
  let fs := mkFuncM (fstM p) hfFn_def
  have hfs_fn : IsFuncM fs (fstM p) T := isFuncM_mkFuncM hfFn_def hf_range
  have hfs_spec : ∀ i : M, i ∈ₘ fstM p →
      (fs ⬝ₘ i) ∈ₘ T ∧ fstM (fs ⬝ₘ i) = cardM W ∧ (sndM (fs ⬝ₘ i) ⬝ₘ ordCollapseM W) = (a ⬝ₘ i) := fun i hi => by
    rw [appM_mkFuncM hfFn_def hf_range hi]
    exact ((mem_sepM _).mp (hch_mem _ ((mem_imageM hSfn_def).mpr ⟨i, hi, rfl⟩))).2
  have hKω : cardM W ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hW).2
  have hWκ : W ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hAκ z ((mem_finSubM.mp hW).1 z hz), (mem_finSubM.mp hW).2⟩
  obtain ⟨hw_κ, hw_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hWκ
  have hw_A : ordCollapseM W ∈ₘ incTuplesM (cardM W) A := by
    obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hw_κ
    exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, (mem_finSubM.mp hW).1 y (hw_ran ▸ mem_ranM.mpr ⟨i, hr⟩)⟩,
      fun i hi => by obtain ⟨y, _, hiy, hu⟩ := hf.2 i hi; exact ⟨y, (mem_finSubM.mp hW).1 y (hw_ran ▸ mem_ranM.mpr ⟨i, hiy⟩), hiy, hu⟩⟩, hinc⟩
  have hgw_B : compM g (ordCollapseM W) (cardM W) ∈ₘ incTuplesM (cardM W) B :=
    compM_mem_incTuplesM hg_bij.1.1 hg_inc hw_A
  have hgw_κ : compM g (ordCollapseM W) (cardM W) ∈ₘ funsM (cardM W) κ := by
    obtain ⟨hf, _⟩ := mem_incTuplesM.mp hgw_B
    exact mem_funsM.mpr ⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hBκ y hy⟩,
      fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := hf.2 i hi; exact ⟨y, hBκ y hy, hiy, hu⟩⟩
  have hcomp_T : opairM (cardM W) (tagCompFn κ (fstM p) (sndM p) (cardM W) fs) ∈ₘ T :=
    hComp p (cardM W) fs hp hKω (mem_funsM.mpr hfs_fn) (fun i hi => (hfs_spec i hi).2.1)
  have htc := tagCompFn_spec (hT_ops p hp).2 fun i hi => by
    have h1 := (hT_ops _ (appM_mem hfs_fn hi)).2
    rwa [(hfs_spec i hi).2.1] at h1
  have h1 : (tagCompFn κ (fstM p) (sndM p) (cardM W) fs ⬝ₘ ordCollapseM W) = (sndM p ⬝ₘ a) := by
    obtain ⟨u', hu', hu'_app, htc_eq⟩ := htc.2 (ordCollapseM W) (mem_funsM.mpr (mem_incTuplesM.mp hw_κ).1)
    rw [htc_eq]
    have haκ : IsFuncM a (fstM p) κ :=
      ⟨fun r hr => by rcases mem_prodM.mp (ha_fn.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, ((mem_sepM (def1_evalTM T A)).mp hy).1⟩,
       fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := ha_fn.2 i hi; exact ⟨y, ((mem_sepM (def1_evalTM T A)).mp hy).1, hiy, hu⟩⟩
    have hu'_eq : u' = a := func_extM (mem_funsM.mp hu') haκ fun i hi => by
      rw [hu'_app i hi]; exact (hfs_spec i hi).2.2
    rw [hu'_eq]
  have h2 : (tagCompFn κ (fstM p) (sndM p) (cardM W) fs ⬝ₘ compM g (ordCollapseM W) (cardM W)) =
      (sndM p ⬝ₘ compM Φ a (fstM p)) := by
    obtain ⟨u', hu', hu'_app, htc_eq⟩ := htc.2 (compM g (ordCollapseM W) (cardM W)) hgw_κ
    rw [htc_eq]
    have hΦa_fn : IsFuncM (compM Φ a (fstM p)) (fstM p) κ := by
      have hc := isFuncM_compM ha_fn hΦ_fn
      exact ⟨fun r hr => by rcases mem_prodM.mp (hc.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, ((mem_sepM (def1_evalTM T B)).mp hy).1⟩,
        fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := hc.2 i hi; exact ⟨y, ((mem_sepM (def1_evalTM T B)).mp hy).1, hiy, hu⟩⟩
    have hu'_eq : u' = compM Φ a (fstM p) := func_extM (mem_funsM.mp hu') hΦa_fn fun i hi => by
      rw [hu'_app i hi, appM_compM ha_fn hΦ_fn hi, ← (hfs_spec i hi).2.2]
      have hq_T := (hfs_spec i hi).1
      have hfq := (hfs_spec i hi).2.1
      have h3 := hΦ_app (fs ⬝ₘ i) (ordCollapseM W) hq_T (by rw [hfq]; exact hw_A)
      rw [hfq] at h3
      exact h3.symm
    rw [hu'_eq]
  have h4 := hΦ_app _ (ordCollapseM W) hcomp_T (by rw [fstM_opairM]; exact hw_A)
  rw [fstM_opairM, sndM_opairM, h1, h2] at h4
  exact h4

/-! ### 3. Main Theorem: `[Sh88]` Claim 2.7 (`measurable_indiscernible_system`) -/

/-- **Shelah (1988) Claim 2.7 (`measurable_indiscernible_system`)**:
for any measurable cardinal `κ` with normal ultrafilter `U`, any tagged finitary algebra
`(κ, S)` of cardinality `≤ ω₁`, any club `C ⊆ κ`, and any `α₀ < κ`, there exists a
full indiscernible system `(δ, θ, N, h)` with `δ ∈ C` and `α₀ < δ`. -/
theorem measurable_indiscernible_system {κ U S C α₀ : M}
    (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    (hS_ops : IsTaggedOpsM κ S) (hS_card : CardLeM S (succCardM (omegaM M)))
    (hC : IsClubM κ C) (hα₀ : α₀ ∈ₘ κ) :
    ∃ δ θ N h : M, δ ∈ₘ C ∧ α₀ ∈ₘ δ ∧ IsIndiscSystemM κ S δ θ N h := by
  have hκ_inacc : IsStronglyInaccessibleM κ := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_ord : IsOrdinalM ω₁ := hω₁_spec.1.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_ord.1 ω hω₁_spec.2.2.1⟩
  have hω₁_lt_κ : ω₁ ∈ₘ κ := by
    rcases ord_trichotomy hω₁_ord hκ.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hpow_lt : CardLtM (powersetM ω) κ := hκ_inacc.2.2 ω hωκ
      have hω_in_cP : ω ∈ₘ cardM (powersetM ω) := by
        have := cardM_lt_iff.mpr (cardLtM_powerset ω); rwa [cardM_eq_self hω_inf.1] at this
      have hcP_lt_κ : cardM (powersetM ω) ∈ₘ κ := by rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hpow_lt
      rw [← heq] at hcP_lt_κ
      exact mem_irreflM ω (hω₁_spec.2.2.2 _ hcP_lt_κ (cardM_isCardinal _) ω hω_in_cP)
    · exfalso; exact mem_irreflM ω (hω₁_spec.2.2.2 κ hgt hκ.1 ω hωκ)
  have hω₁_sub_κ : ω₁ ⊆ₘ κ := hκ.1.1.1 ω₁ hω₁_lt_κ
  -- Step 1: Close `S` to `T`, get homogeneous/regressive/closed `H₁ ∈ U`, and build `ω₁` blocks `B` with supremum `δ`!
  obtain ⟨T, hST, hT_ops, hT_card, hProj, hConst, hComp⟩ :=
    exists_tagged_closure hκ hωκ hω₁_sub_κ hS_ops hS_card
  obtain ⟨H₁, hH₁_U, hH₁_sub_C, hH₁_cl, hHom, hReg⟩ :=
    exists_hom_regressive_set hκ hωκ hU hT_ops hT_card hC hα₀
  have hH₁_sub_κ : H₁ ⊆ₘ κ := hU.1.1 H₁ hH₁_U
  have hH₁_unb : ∀ γ : M, γ ∈ₘ κ → ∃ η : M, η ∈ₘ H₁ ∧ γ ∈ₘ η := fun γ hγ => by
    have htail : (κ \ₘ succOrdM γ) ∈ₘ U := tail_mem_U hκ hU.1 (succOrdM_mem_of_infCardinal hκ hγ)
    obtain ⟨η, hη⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 hH₁_U htail)
    rcases mem_interM.mp hη with ⟨hηH, hηT⟩
    have hη_ord := isOrdinalM_mem hκ.1.1 (hH₁_sub_κ η hηH)
    have hγ_ord := isOrdinalM_mem hκ.1.1 hγ
    refine ⟨η, hηH, ?_⟩
    rcases ord_trichotomy hγ_ord hη_ord with hlt | heq | hgt
    · exact hlt
    · exact ((mem_sdiffM.mp hηT).2 (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    · exact ((mem_sdiffM.mp hηT).2 (mem_succOrdM.mpr (Or.inr hgt))).elim
  obtain ⟨B, δ, hB_fn, hδ_κ, hδ_lim, hB_inc, hB_ord, hB_lt_δ, hB_cof⟩ :=
    exists_omega_blocks hκ_inacc.1 hω₁_lt_κ hH₁_sub_κ hH₁_unb
  have hδ_in_C : δ ∈ₘ C := hC.2.2 δ hδ_κ hδ_lim fun γ hγ => by
    obtain ⟨α, hα, hγα⟩ := hB_cof γ hγ
    exact ⟨(B ⬝ₘ α) ⬝ₘ emptyM M, hH₁_sub_C _ (appM_mem (mem_funsM.mp (appM_mem hB_fn hα)) (natToM_mem_omegaM 0)),
      hγα, hB_lt_δ α (emptyM M) hα (natToM_mem_omegaM 0)⟩
  have hα₀_lt_δ : α₀ ∈ₘ δ := by
    have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
    have hb00 : ((B ⬝ₘ emptyM M) ⬝ₘ emptyM M) ∈ₘ H₁ :=
      appM_mem (mem_funsM.mp (appM_mem hB_fn h0ω₁)) (natToM_mem_omegaM 0)
    exact hδ_lim.1.1 _ (hB_lt_δ (emptyM M) (emptyM M) h0ω₁ (natToM_mem_omegaM 0)) α₀ (hH₁_cl _ hb00).1
  -- Step 2: Order-preserving shift `sh : ω₁ → ω₁ \ {0}` (`ξ ↦ succOrdM ξ` if `ξ ∈ ω` else `ξ`)!
  let sh : M → M := fun ξ => open Classical in if ξ ∈ₘ ω then succOrdM ξ else ξ
  have hsh_def : DefFn1 M sh := by
    have hcond : Def1 M (fun ξ => ξ ∈ₘ ω) := Def1.mem_const ω
    exact (((Def2.of_def1_left hcond).and defFn1_succOrdM).or
      ((Def2.of_def1_left hcond.not).and Def2.eq)).iff_of_equiv fun ξ y => by
      dsimp only [sh]; by_cases hc : ξ ∈ₘ ω <;> simp [hc]
  have hsh_mem : ∀ ξ : M, ξ ∈ₘ ω₁ → sh ξ ∈ₘ ω₁ ∧ emptyM M ∈ₘ sh ξ := fun ξ hξ => by
    dsimp only [sh]; split_ifs with hc
    · refine ⟨hω₁_inf.2 _ (mem_omegaM_succ hc), ?_⟩
      rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hc) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact h ▸ mem_succOrdM.mpr (Or.inl rfl)
      · exact (notMem_emptyM _ h).elim
    · refine ⟨hξ, ?_⟩
      rcases ord_trichotomy omegaM_isOrdinal (isOrdinalM_mem hω₁_ord hξ) with h | heq | h
      · exact (isOrdinalM_mem hω₁_ord hξ).1 ω h _ (natToM_mem_omegaM 0)
      · exact heq ▸ natToM_mem_omegaM 0
      · exact (hc h).elim
  have hsh_mono : ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ → sh ξ ∈ₘ sh ζ := fun ξ ζ hξ hζ hlt => by
    dsimp only [sh]; split_ifs with h1 h2 h2
    · have hsub := ord_succ_le_of_lt (isOrdinalM_mem omegaM_isOrdinal h1) (isOrdinalM_mem omegaM_isOrdinal h2) hlt
      rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal h1)) (isOrdinalM_mem omegaM_isOrdinal h2)).mp hsub with hlt' | heq'
      · exact mem_succOrdM.mpr (Or.inr hlt')
      · exact heq' ▸ mem_succOrdM.mpr (Or.inl rfl)
    · have hζ_ge : ω ⊆ₘ ζ := by
        rcases ord_trichotomy omegaM_isOrdinal (isOrdinalM_mem hω₁_ord hζ) with h | heq | h
        · exact (isOrdinalM_mem hω₁_ord hζ).1 ω h
        · show ω ⊆ₘ ζ; rw [← heq]; exact subM_refl ω
        · exact (h2 h).elim
      exact hζ_ge _ (mem_omegaM_succ h1)
    · exfalso; exact h1 (omegaM_isOrdinal.1 ζ h2 ξ hlt)
    · exact hlt
  -- Step 3: Define `θ : ω₁ → δ` by `θ ⬝ₘ ξ = (B ⬝ₘ sh ξ) ⬝ₘ 0`!
  let θFn : M → M := fun ξ => (B ⬝ₘ sh ξ) ⬝ₘ emptyM M
  have hθFn_def : DefFn1 M θFn :=
    DefFn1.comp (DefFn1.comp hsh_def (DefFn2.fix_left defFn2_appM B)) (DefFn2.fix_right defFn2_appM (emptyM M))
  have hθ_range : ∀ ξ : M, ξ ∈ₘ ω₁ → θFn ξ ∈ₘ δ := fun ξ hξ =>
    hB_lt_δ (sh ξ) (emptyM M) (hsh_mem ξ hξ).1 (natToM_mem_omegaM 0)
  let θ := mkFuncM ω₁ hθFn_def
  have hθ_fn : IsFuncM θ ω₁ δ := isFuncM_mkFuncM hθFn_def hθ_range
  have hθ_app : ∀ ξ : M, ξ ∈ₘ ω₁ → (θ ⬝ₘ ξ) = ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) := fun ξ hξ =>
    appM_mkFuncM hθFn_def hθ_range hξ
  have hθ_inc : ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ → (θ ⬝ₘ ξ) ∈ₘ (θ ⬝ₘ ζ) := fun ξ ζ hξ hζ hlt => by
    rw [hθ_app ξ hξ, hθ_app ζ hζ]
    exact hB_ord (sh ξ) (sh ζ) (emptyM M) (emptyM M) (hsh_mem ξ hξ).1 (hsh_mem ζ hζ).1
      (hsh_mono ξ ζ hξ hζ hlt) (natToM_mem_omegaM 0) (natToM_mem_omegaM 0)
  have hθ_cof : ∀ γ : M, γ ∈ₘ δ → ∃ ξ : M, ξ ∈ₘ ω₁ ∧ γ ∈ₘ (θ ⬝ₘ ξ) := fun γ hγ => by
    obtain ⟨α, hα, hγα⟩ := hB_cof γ hγ
    have hsα : succOrdM α ∈ₘ ω₁ := succOrdM_mem_of_infCardinal hω₁_inf hα
    refine ⟨succOrdM α, hsα, ?_⟩
    rw [hθ_app _ hsα]
    have hlt_sh : α ∈ₘ sh (succOrdM α) := by
      dsimp only [sh]; split_ifs with hc
      · exact (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hc)).1 (succOrdM α) (mem_succOrdM.mpr (Or.inl rfl)) α (mem_succOrdM.mpr (Or.inl rfl))
      · exact mem_succOrdM.mpr (Or.inl rfl)
    have hlt := hB_ord α (sh (succOrdM α)) (emptyM M) (emptyM M) hα (hsh_mem _ hsα).1 hlt_sh (natToM_mem_omegaM 0) (natToM_mem_omegaM 0)
    exact (isOrdinalM_mem hδ_lim.1 (hB_lt_δ _ _ (hsh_mem _ hsα).1 (natToM_mem_omegaM 0))).1 _ hlt γ hγα
  -- Step 4: Define `Gen s := ranM (B ⬝ₘ 0) ∪ ⋃_{ξ ∈ s} ranM (B ⬝ₘ sh ξ)` and `N ⬝ₘ s := evalTM κ T (Gen s)`!
  let I₀ := ranM (B ⬝ₘ emptyM M)
  let blockOf : M → M := fun ξ => ranM (B ⬝ₘ sh ξ)
  have hblockOf_def : DefFn1 M blockOf :=
    DefFn1.comp (DefFn1.comp hsh_def (DefFn2.fix_left defFn2_appM B)) defFn1_ranM
  let Gen : M → M := fun s => I₀ ∪ₘ sUnionM (imageM s hblockOf_def)
  have hGen_def : DefFn1 M Gen := by
    have himg : DefFn1 M (fun s => imageM s hblockOf_def) := by
      have h3 : Def3 M (fun s y z => z ∈ₘ y ↔ ∃ ξ : M, ξ ∈ₘ s ∧ blockOf ξ = z) := by
        have hr : Def3 M (fun s _ z => ∃ ξ : M, ξ ∈ₘ s ∧ blockOf ξ = z) := by
          have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 ∧ blockOf (xs 3) = xs 2) :=
            (Definable.mem 3 0).and (hblockOf_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2))
          exact Definable.ex h4
        exact (Def3.of_def2_12 Def2.mem.swap).iff hr
      exact (Def2.all_of_def3 h3).iff_of_equiv fun s y =>
        ⟨fun h => extM fun z => (mem_imageM hblockOf_def).trans (h z).symm,
         fun h z => by rw [← h]; exact mem_imageM hblockOf_def⟩
    exact DefFn1.comp (DefFn1.comp himg defFn1_sUnionM) (DefFn2.fix_left defFn2_unionM I₀)
  have hGen_empty : Gen (emptyM M) = I₀ := extM fun z => by
    dsimp only [Gen]; rw [mem_unionM, mem_sUnionM]
    exact ⟨fun h => h.elim id fun ⟨_, hA, _⟩ => by
      rcases (mem_imageM hblockOf_def).mp hA with ⟨ξ, hξ, _⟩; exact (notMem_emptyM ξ hξ).elim, Or.inl⟩
  have hGen_sing : ∀ ξ : M, Gen (singM ξ) = I₀ ∪ₘ blockOf ξ := fun ξ => extM fun z => by
    dsimp only [Gen]; rw [mem_unionM, mem_unionM, mem_sUnionM]
    constructor
    · rintro (h | ⟨A, hA, hz⟩)
      · exact Or.inl h
      · rcases (mem_imageM hblockOf_def).mp hA with ⟨a, ha, rfl⟩
        exact Or.inr ((mem_singM.mp ha) ▸ hz)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨blockOf ξ, (mem_imageM hblockOf_def).mpr ⟨ξ, mem_singM.mpr rfl, rfl⟩, h⟩
  have hGen_pair : ∀ ξ ζ : M, Gen (pairM ξ ζ) = (I₀ ∪ₘ blockOf ξ) ∪ₘ blockOf ζ := fun ξ ζ => extM fun z => by
    dsimp only [Gen]; rw [mem_unionM, mem_unionM, mem_unionM, mem_sUnionM]
    constructor
    · rintro (h | ⟨A, hA, hz⟩)
      · exact Or.inl (Or.inl h)
      · rcases (mem_imageM hblockOf_def).mp hA with ⟨a, ha, rfl⟩
        rcases mem_pairM.mp ha with rfl | rfl
        · exact Or.inl (Or.inr hz)
        · exact Or.inr hz
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨blockOf ξ, (mem_imageM hblockOf_def).mpr ⟨ξ, mem_pairM.mpr (Or.inl rfl), rfl⟩, h⟩
      · exact Or.inr ⟨blockOf ζ, (mem_imageM hblockOf_def).mpr ⟨ζ, mem_pairM.mpr (Or.inr rfl), rfl⟩, h⟩
  have hBlock_H₁ : ∀ α : M, α ∈ₘ ω₁ → ranM (B ⬝ₘ α) ⊆ₘ H₁ := fun α hα z hz => by
    rcases mem_ranM.mp hz with ⟨n, hnz⟩
    exact (opairM_mem_prodM.mp ((mem_funsM.mp (appM_mem hB_fn hα)).1 _ hnz)).2
  have hBlock_inc_κ : ∀ α : M, α ∈ₘ ω₁ → (B ⬝ₘ α) ∈ₘ incTuplesM ω κ := fun α hα => by
    obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp (hB_inc α hα)
    exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨n, hn, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hn, hH₁_sub_κ y hy⟩,
      fun n hn => by obtain ⟨y, hy, hny, hu⟩ := hf.2 n hn; exact ⟨y, hH₁_sub_κ y hy, hny, hu⟩⟩, hinc⟩
  have hBlock_card : ∀ α : M, α ∈ₘ ω₁ → CardLeM (ranM (B ⬝ₘ α)) ω₁ := fun α hα => by
    have hfn := mem_funsM.mp (appM_mem hB_fn hα)
    have hfn_ran : IsFuncM (B ⬝ₘ α) ω (ranM (B ⬝ₘ α)) :=
      ⟨fun r hr => by rcases mem_prodM.mp (hfn.1 r hr) with ⟨n, hn, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hn, mem_ranM.mpr ⟨n, hr⟩⟩,
       fun n hn => by obtain ⟨y, _, hny, hu⟩ := hfn.2 n hn; exact ⟨y, mem_ranM.mpr ⟨n, hny⟩, hny, hu⟩⟩
    exact cardLeM_trans (cardLeM_of_surj hfn_ran fun y hy => by
      rcases mem_ranM.mp hy with ⟨n, hny⟩; exact ⟨n, (opairM_mem_prodM.mp (hfn.1 _ hny)).1, appM_eq_of_mem hfn_ran hny⟩)
      (cardLeM_of_subM hω₁_inf.2)
  have hGen_H₁ : ∀ s : M, s ∈ₘ subLe2M ω₁ → Gen s ⊆ₘ H₁ := fun s hs z hz => by
    rcases mem_unionM.mp hz with h0 | h1
    · exact hBlock_H₁ (emptyM M) (hω₁_inf.2 _ (natToM_mem_omegaM 0)) z h0
    · rcases mem_sUnionM.mp h1 with ⟨A, hA, hzA⟩
      rcases (mem_imageM hblockOf_def).mp hA with ⟨ξ, hξ, rfl⟩
      have hξ_ω₁ : ξ ∈ₘ ω₁ := by
        rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · exact (notMem_emptyM ξ hξ).elim
        · exact (mem_singM.mp hξ) ▸ ha
        · rcases mem_pairM.mp hξ with rfl | rfl <;> assumption
      exact hBlock_H₁ (sh ξ) (hsh_mem ξ hξ_ω₁).1 z hzA
  have hGen_card : ∀ s : M, s ∈ₘ subLe2M ω₁ → CardLeM (Gen s) ω₁ := fun s hs => by
    have hI₀_c : CardLeM I₀ ω₁ := hBlock_card (emptyM M) (hω₁_inf.2 _ (natToM_mem_omegaM 0))
    rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · rw [hGen_empty]; exact hI₀_c
    · rw [hGen_sing]; exact cardLeM_union hω₁_inf hI₀_c (hBlock_card (sh a) (hsh_mem a ha).1)
    · rw [hGen_pair]
      exact cardLeM_union hω₁_inf (cardLeM_union hω₁_inf hI₀_c (hBlock_card (sh a) (hsh_mem a ha).1))
        (hBlock_card (sh b) (hsh_mem b hb).1)
  have hGen_bd : ∀ s : M, s ∈ₘ subLe2M ω₁ → ∃ γ : M, γ ∈ₘ δ ∧ evalTM κ T (Gen s) ⊆ₘ γ := fun s hs => by
    -- Pick `α* ∈ ω₁` strictly above `0` and all `sh ξ` (`ξ ∈ s`), take `γ = (B ⬝ₘ α*) ⬝ₘ 0 ∈ H₁ ∩ δ`!
    have hex_α : ∃ α : M, α ∈ₘ ω₁ ∧ emptyM M ∈ₘ α ∧ ∀ ξ : M, ξ ∈ₘ s → sh ξ ∈ₘ α := by
      rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · exact ⟨natToM M 1, hω₁_inf.2 _ (natToM_mem_omegaM 1), mem_succOrdM.mpr (Or.inl rfl), fun _ h => (notMem_emptyM _ h).elim⟩
      · exact ⟨succOrdM (sh a), succOrdM_mem_of_infCardinal hω₁_inf (hsh_mem a ha).1,
          (isOrdinalM_mem hω₁_ord (succOrdM_mem_of_infCardinal hω₁_inf (hsh_mem a ha).1)).1 (sh a) (mem_succOrdM.mpr (Or.inl rfl)) _ (hsh_mem a ha).2,
          fun ξ hξ => (mem_singM.mp hξ) ▸ mem_succOrdM.mpr (Or.inl rfl)⟩
      · let m := sh a ∪ₘ sh b
        have hm_ω₁ : m ∈ₘ ω₁ := by
          rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord (hsh_mem a ha).1) (isOrdinalM_mem hω₁_ord (hsh_mem b hb).1) with h | h
          · show sh a ∪ₘ sh b ∈ₘ ω₁; rw [h]; exact (hsh_mem a ha).1
          · show sh a ∪ₘ sh b ∈ₘ ω₁; rw [h]; exact (hsh_mem b hb).1
        refine ⟨succOrdM m, succOrdM_mem_of_infCardinal hω₁_inf hm_ω₁, ?_, fun ξ hξ => ?_⟩
        · have h0m : emptyM M ∈ₘ m := mem_unionM.mpr (Or.inl (hsh_mem a ha).2)
          exact mem_succOrdM.mpr (Or.inr h0m)
        · rcases mem_pairM.mp hξ with hξa | hξb
          · rw [hξa]
            rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord (hsh_mem a ha).1) (isOrdinalM_mem hω₁_ord (hsh_mem b hb).1) with h | h
            · exact mem_succOrdM.mpr (Or.inl h.symm)
            · have hsub : sh a ⊆ₘ sh b := fun z hz => by have : z ∈ₘ m := mem_unionM.mpr (Or.inl hz); show z ∈ₘ sh b; rwa [← h]
              rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord (hsh_mem a ha).1) (isOrdinalM_mem hω₁_ord (hsh_mem b hb).1)).mp hsub with hlt | heq
              · exact mem_succOrdM.mpr (Or.inr (by show sh a ∈ₘ sh a ∪ₘ sh b; rw [h]; exact hlt))
              · exact mem_succOrdM.mpr (Or.inl (h.trans heq.symm).symm)
          · rw [hξb]
            rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord (hsh_mem a ha).1) (isOrdinalM_mem hω₁_ord (hsh_mem b hb).1) with h | h
            · have hsub : sh b ⊆ₘ sh a := fun z hz => by have : z ∈ₘ m := mem_unionM.mpr (Or.inr hz); show z ∈ₘ sh a; rwa [← h]
              rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord (hsh_mem b hb).1) (isOrdinalM_mem hω₁_ord (hsh_mem a ha).1)).mp hsub with hlt | heq
              · exact mem_succOrdM.mpr (Or.inr (by show sh b ∈ₘ sh a ∪ₘ sh b; rw [h]; exact hlt))
              · exact mem_succOrdM.mpr (Or.inl (h.trans heq.symm).symm)
            · exact mem_succOrdM.mpr (Or.inl h.symm)
    obtain ⟨α, hα, h0α, hsα⟩ := hex_α
    let γ := (B ⬝ₘ α) ⬝ₘ emptyM M
    have hγ_H₁ : γ ∈ₘ H₁ := appM_mem (mem_funsM.mp (appM_mem hB_fn hα)) (natToM_mem_omegaM 0)
    have hγ_δ : γ ∈ₘ δ := hB_lt_δ α (emptyM M) hα (natToM_mem_omegaM 0)
    have hGen_sub_γ : Gen s ⊆ₘ γ := fun z hz => by
      rcases mem_unionM.mp hz with h0 | h1
      · rcases mem_ranM.mp h0 with ⟨n, hnz⟩
        have hnω := (opairM_mem_prodM.mp ((mem_funsM.mp (appM_mem hB_fn (hω₁_inf.2 _ (natToM_mem_omegaM 0)))).1 _ hnz)).1
        have hzeq := appM_eq_of_mem (mem_funsM.mp (appM_mem hB_fn (hω₁_inf.2 _ (natToM_mem_omegaM 0)))) hnz
        exact hzeq ▸ hB_ord (emptyM M) α n (emptyM M) (hω₁_inf.2 _ (natToM_mem_omegaM 0)) hα h0α hnω (natToM_mem_omegaM 0)
      · rcases mem_sUnionM.mp h1 with ⟨A, hA, hzA⟩
        rcases (mem_imageM hblockOf_def).mp hA with ⟨ξ, hξ, rfl⟩
        have hξ_ω₁ : ξ ∈ₘ ω₁ := by
          rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · exact (notMem_emptyM ξ hξ).elim
          · exact (mem_singM.mp hξ) ▸ ha
          · rcases mem_pairM.mp hξ with rfl | rfl <;> assumption
        rcases mem_ranM.mp hzA with ⟨n, hnz⟩
        have hnω := (opairM_mem_prodM.mp ((mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ_ω₁).1)).1 _ hnz)).1
        have hzeq := appM_eq_of_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ_ω₁).1)) hnz
        exact hzeq ▸ hB_ord (sh ξ) α n (emptyM M) (hsh_mem ξ hξ_ω₁).1 hα (hsα ξ hξ) hnω (natToM_mem_omegaM 0)
    refine ⟨γ, hγ_δ, fun x hx => ?_⟩
    rcases (mem_evalTM hT_ops (subM_trans (hGen_H₁ s hs) hH₁_sub_κ)).mp hx with ⟨p, hpT, t, ht, rfl⟩
    have ht_γ : t ∈ₘ funsM (fstM p) γ := mem_funsM.mpr
      ⟨fun r hr => by rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hGen_sub_γ y hy⟩,
       fun i hi => by obtain ⟨y, hy, hiy, hu⟩ := (mem_incTuplesM.mp ht).1.2 i hi; exact ⟨y, hGen_sub_γ y hy, hiy, hu⟩⟩
    exact (hH₁_cl γ hγ_H₁).2.2 p hpT t ht_γ
  -- Build `N := mkFuncM (subLe2M ω₁) (fun s => evalTM κ T (Gen s))`!
  have hNFn_def : DefFn1 M (fun s => evalTM κ T (Gen s)) := by
    have hev_def : DefFn1 M (fun A => evalTM κ T A) := by
      have h3 : Def3 M (fun A y x => x ∈ₘ y ↔ x ∈ₘ κ ∧ ∃ p : M, p ∈ₘ T ∧ ∃ t : M, t ∈ₘ incTuplesM (fstM p) A ∧ (sndM p ⬝ₘ t) = x) := by
        have hr : Def3 M (fun A _ x => ∃ p : M, p ∈ₘ T ∧ ∃ t : M, t ∈ₘ incTuplesM (fstM p) A ∧ (sndM p ⬝ₘ t) = x) := by
          have h6 : Definable M (fun xs : Fin 6 → M =>
              -- 0=A, 1=_, 2=x, 3=p, 4=t, 5=incTuplesM (fstM p) A
              xs 3 ∈ₘ T ∧ incTuplesM (fstM (xs 3)) (xs 0) = xs 5 ∧ xs 4 ∈ₘ xs 5 ∧ (sndM (xs 3) ⬝ₘ xs 4) = xs 2) := by
            have c2 : Definable M (fun xs : Fin 6 → M => incTuplesM (fstM (xs 3)) (xs 0) = xs 5) := by
              have h7 : Definable M (fun ys : Fin 7 → M => fstM (ys 3) = ys 6 ∧ incTuplesM (ys 6) (ys 0) = ys 5) :=
                (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 6)).and
                  (defFn2_incTuplesM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 5))
              exact (Definable.ex h7).iff_of_equiv fun xs =>
                ⟨fun ⟨k, h1, h2⟩ => by have h1' : fstM (xs 3) = k := h1; have h2' : incTuplesM k (xs 0) = xs 5 := h2; rw [h1', h2'],
                 fun h => ⟨fstM (xs 3), rfl, h⟩⟩
            have c4 : Definable M (fun xs : Fin 6 → M => (sndM (xs 3) ⬝ₘ xs 4) = xs 2) := by
              have h7 : Definable M (fun ys : Fin 7 → M => sndM (ys 3) = ys 6 ∧ (ys 6 ⬝ₘ ys 4) = ys 2) :=
                (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 6)).and
                  (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 2))
              exact (Definable.ex h7).iff_of_equiv fun xs =>
                ⟨fun ⟨f, h1, h2⟩ => by have h1' : sndM (xs 3) = f := h1; have h2' : (f ⬝ₘ xs 4) = xs 2 := h2; rw [h1', h2'],
                 fun h => ⟨sndM (xs 3), rfl, h⟩⟩
            exact ((Def1.mem_const T).reindex (fun _ : Fin 1 => 3)).and (c2.and ((Definable.mem 4 5).and c4))
          exact (Definable.ex (Definable.ex (Definable.ex h6))).iff_of_equiv fun xs =>
            ⟨fun ⟨p, t, I, h1, h2, h3, h4⟩ => by
               have h1' : p ∈ₘ T := h1; have h2' : incTuplesM (fstM p) (xs 0) = I := h2
               have h3' : t ∈ₘ I := h3; have h4' : (sndM p ⬝ₘ t) = xs 2 := h4
               exact ⟨p, h1', t, h2' ▸ h3', h4'⟩,
             fun ⟨p, hp, t, ht, hx⟩ => ⟨p, t, incTuplesM (fstM p) (xs 0), hp, rfl, ht, hx⟩⟩
        exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const κ)).and hr)
      exact (Def2.all_of_def3 h3).iff_of_equiv fun A y =>
        ⟨fun h => extM fun x => (mem_sepM (def1_evalTM T A)).trans (h x).symm,
         fun h x => by rw [← h]; exact mem_sepM (def1_evalTM T A)⟩
    exact DefFn1.comp hGen_def hev_def
  have hN_range : ∀ s : M, s ∈ₘ subLe2M ω₁ → evalTM κ T (Gen s) ∈ₘ powersetM δ := fun s hs => by
    obtain ⟨γ, hγδ, hsub⟩ := hGen_bd s hs
    exact mem_powersetM.mpr fun x hx => hδ_lim.1.1 γ hγδ x (hsub x hx)
  let N := mkFuncM (subLe2M ω₁) hNFn_def
  have hN_fn : IsFuncM N (subLe2M ω₁) (powersetM δ) := isFuncM_mkFuncM hNFn_def hN_range
  have hN_app : ∀ s : M, s ∈ₘ subLe2M ω₁ → (N ⬝ₘ s) = evalTM κ T (Gen s) := fun s hs =>
    appM_mkFuncM hNFn_def hN_range hs
  -- Step 5: Verify `N_s` properties (`ω₁ ⊆ N_s`, `|N_s| = ω₁`, bounded in `δ`, `S`-closed)!
  have hN_props : ∀ s : M, s ∈ₘ subLe2M ω₁ →
      ω₁ ⊆ₘ (N ⬝ₘ s) ∧ CardEqM (N ⬝ₘ s) ω₁ ∧
      (∃ γ : M, γ ∈ₘ δ ∧ (N ⬝ₘ s) ⊆ₘ γ) ∧
      (∀ p : M, p ∈ₘ S → ∀ t : M, t ∈ₘ funsM (fstM p) (N ⬝ₘ s) → (sndM p ⬝ₘ t) ∈ₘ (N ⬝ₘ s)) := fun s hs => by
    rw [hN_app s hs]
    have hprops := evalTM_props hκ hω₁_sub_κ hT_ops hT_card hProj hConst hComp
      (subM_trans (hGen_H₁ s hs) hH₁_sub_κ) (hGen_card s hs)
    exact ⟨hprops.1, hprops.2.2.1, hGen_bd s hs, fun p hpS t ht => hprops.2.2.2 p (hST p hpS) t ht⟩
  -- Step 6: Intersection property `(N ⬝ₘ s) ∩ (N ⬝ₘ t) = N ⬝ₘ (s ∩ t)` via `elim_one_block`!
  have hBlock_ord_lt : ∀ α₁ α₂ : M, α₁ ∈ₘ ω₁ → α₂ ∈ₘ ω₁ → α₁ ∈ₘ α₂ →
      ∀ a b : M, a ∈ₘ ranM (B ⬝ₘ α₁) → b ∈ₘ ranM (B ⬝ₘ α₂) → a ∈ₘ b := fun α₁ α₂ hα₁ hα₂ hlt a b ha hb => by
    rcases mem_ranM.mp ha with ⟨m, hm⟩
    rcases mem_ranM.mp hb with ⟨n, hn⟩
    have hmω := (opairM_mem_prodM.mp ((mem_funsM.mp (appM_mem hB_fn hα₁)).1 _ hm)).1
    have hnω := (opairM_mem_prodM.mp ((mem_funsM.mp (appM_mem hB_fn hα₂)).1 _ hn)).1
    rw [← appM_eq_of_mem (mem_funsM.mp (appM_mem hB_fn hα₁)) hm,
        ← appM_eq_of_mem (mem_funsM.mp (appM_mem hB_fn hα₂)) hn]
    exact hB_ord α₁ α₂ m n hα₁ hα₂ hlt hmω hnω
  have hBlock_cof : ∀ α : M, α ∈ₘ ω₁ → ∀ a : M, a ∈ₘ ranM (B ⬝ₘ α) →
      ∃ n : M, n ∈ₘ ω ∧ a ∈ₘ ((B ⬝ₘ α) ⬝ₘ n) := fun α hα a ha => by
    rcases mem_ranM.mp ha with ⟨m, hm⟩
    have hfn := mem_funsM.mp (appM_mem hB_fn hα)
    have hmω := (opairM_mem_prodM.mp (hfn.1 _ hm)).1
    refine ⟨succOrdM m, mem_omegaM_succ hmω, ?_⟩
    rw [← appM_eq_of_mem hfn hm]
    exact (mem_incTuplesM.mp (hB_inc α hα)).2 m (succOrdM m) hmω (mem_omegaM_succ hmω) (mem_succOrdM.mpr (Or.inl rfl))
  have hGen_sep : ∀ t ξ : M, t ∈ₘ subLe2M ω₁ → ξ ∈ₘ ω₁ → ¬ (ξ ∈ₘ t) →
      ∀ b : M, b ∈ₘ Gen t → (∀ a : M, a ∈ₘ blockOf ξ → b ∈ₘ a) ∨ (∀ a : M, a ∈ₘ blockOf ξ → a ∈ₘ b) :=
    fun t ξ ht hξ hnot b hb => by
      rcases mem_unionM.mp hb with h0 | h1
      · exact Or.inl fun a ha => hBlock_ord_lt (emptyM M) (sh ξ) (hω₁_inf.2 _ (natToM_mem_omegaM 0))
          (hsh_mem ξ hξ).1 (hsh_mem ξ hξ).2 b a h0 ha
      · rcases mem_sUnionM.mp h1 with ⟨A, hA, hbA⟩
        rcases (mem_imageM hblockOf_def).mp hA with ⟨ζ, hζt, rfl⟩
        have hζ : ζ ∈ₘ ω₁ := by
          rcases mem_subLe2M.mp ht with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, c, hc, rfl⟩
          · exact (notMem_emptyM ζ hζt).elim
          · exact (mem_singM.mp hζt) ▸ ha
          · rcases mem_pairM.mp hζt with rfl | rfl <;> assumption
        rcases ord_trichotomy (isOrdinalM_mem hω₁_ord hζ) (isOrdinalM_mem hω₁_ord hξ) with hlt | heq | hgt
        · exact Or.inl fun a ha => hBlock_ord_lt (sh ζ) (sh ξ) (hsh_mem ζ hζ).1 (hsh_mem ξ hξ).1
            (hsh_mono ζ ξ hζ hξ hlt) b a hbA ha
        · exact (hnot (heq ▸ hζt)).elim
        · exact Or.inr fun a ha => hBlock_ord_lt (sh ξ) (sh ζ) (hsh_mem ξ hξ).1 (hsh_mem ζ hζ).1
            (hsh_mono ξ ζ hξ hζ hgt) a b ha hbA
  have hEval_mono : ∀ A₁ A₂ : M, A₁ ⊆ₘ H₁ → A₂ ⊆ₘ H₁ → A₁ ⊆ₘ A₂ →
      evalTM κ T A₁ ⊆ₘ evalTM κ T A₂ := fun A₁ A₂ hA₁ hA₂ hsub x hx => by
    rcases (mem_evalTM hT_ops (subM_trans hA₁ hH₁_sub_κ)).mp hx with ⟨p, hp, u, hu, rfl⟩
    refine (mem_evalTM hT_ops (subM_trans hA₂ hH₁_sub_κ)).mpr ⟨p, hp, u, ?_, rfl⟩
    obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hu
    exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y hy⟩,
      fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hf.2 i hi; exact ⟨y, hsub y hy, hiy, huniq⟩⟩, hinc⟩
  have hElim_sing : ∀ ξ t x : M, ξ ∈ₘ ω₁ → t ∈ₘ subLe2M ω₁ → ¬ (ξ ∈ₘ t) →
      x ∈ₘ evalTM κ T (Gen (singM ξ)) → x ∈ₘ evalTM κ T (Gen t) → x ∈ₘ evalTM κ T (Gen (emptyM M)) :=
    fun ξ t x hξ ht hnot hx1 hx2 => by
      have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
      have heq1 : ((I₀ ∪ₘ blockOf ξ) ∪ₘ emptyM M) = Gen (singM ξ) := extM fun z => by
        rw [hGen_sing, mem_unionM]; exact ⟨fun h => h.elim id (fun h => (notMem_emptyM z h).elim), Or.inl⟩
      have heq2 : (I₀ ∪ₘ emptyM M) = Gen (emptyM M) := extM fun z => by
        rw [hGen_empty, mem_unionM]; exact ⟨fun h => h.elim id (fun h => (notMem_emptyM z h).elim), Or.inl⟩
      rw [← heq2]
      exact elim_one_block hκ hH₁_sub_κ hT_ops hProj hComp hHom
        (hBlock_H₁ _ h0ω₁) (hBlock_H₁ _ (hsh_mem ξ hξ).1) (emptyM_sub H₁) (hGen_H₁ t ht)
        (hBlock_inc_κ _ h0ω₁) (subM_refl I₀) (hBlock_cof _ h0ω₁)
        (hBlock_inc_κ _ (hsh_mem ξ hξ).1) rfl
        (hBlock_ord_lt _ _ h0ω₁ (hsh_mem ξ hξ).1 (hsh_mem ξ hξ).2)
        (fun _ _ _ h => (notMem_emptyM _ h).elim)
        (hGen_sep t ξ ht hξ hnot) (heq1.symm ▸ hx1) hx2
  have hElim_pair_left : ∀ a b t x : M, a ∈ₘ ω₁ → b ∈ₘ ω₁ → a ∈ₘ b → t ∈ₘ subLe2M ω₁ → ¬ (a ∈ₘ t) →
      x ∈ₘ evalTM κ T (Gen (pairM a b)) → x ∈ₘ evalTM κ T (Gen t) → x ∈ₘ evalTM κ T (Gen (singM b)) :=
    fun a b t x ha hb hab ht hnot hx1 hx2 => by
      have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
      rw [hGen_pair] at hx1; rw [hGen_sing]
      exact elim_one_block hκ hH₁_sub_κ hT_ops hProj hComp hHom
        (hBlock_H₁ _ h0ω₁) (hBlock_H₁ _ (hsh_mem a ha).1) (hBlock_H₁ _ (hsh_mem b hb).1) (hGen_H₁ t ht)
        (hBlock_inc_κ _ h0ω₁) (subM_refl I₀) (hBlock_cof _ h0ω₁)
        (hBlock_inc_κ _ (hsh_mem a ha).1) rfl
        (hBlock_ord_lt _ _ h0ω₁ (hsh_mem a ha).1 (hsh_mem a ha).2)
        (hBlock_ord_lt _ _ (hsh_mem a ha).1 (hsh_mem b hb).1 (hsh_mono a b ha hb hab))
        (hGen_sep t a ht ha hnot) hx1 hx2
  have hElim_pair_right : ∀ a b t x : M, a ∈ₘ ω₁ → b ∈ₘ ω₁ → a ∈ₘ b → t ∈ₘ subLe2M ω₁ → ¬ (b ∈ₘ t) →
      x ∈ₘ evalTM κ T (Gen (pairM a b)) → x ∈ₘ evalTM κ T (Gen t) → x ∈ₘ evalTM κ T (Gen (singM a)) :=
    fun a b t x ha hb hab ht hnot hx1 hx2 => by
      have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
      have heq1 : (((I₀ ∪ₘ blockOf a) ∪ₘ blockOf b) ∪ₘ emptyM M) = Gen (pairM a b) := extM fun z => by
        rw [hGen_pair, mem_unionM]; exact ⟨fun h => h.elim id (fun h => (notMem_emptyM z h).elim), Or.inl⟩
      have heq2 : ((I₀ ∪ₘ blockOf a) ∪ₘ emptyM M) = Gen (singM a) := extM fun z => by
        rw [hGen_sing, mem_unionM]; exact ⟨fun h => h.elim id (fun h => (notMem_emptyM z h).elim), Or.inl⟩
      have hA₀_H₁ : (I₀ ∪ₘ blockOf a) ⊆ₘ H₁ := fun z hz =>
        (mem_unionM.mp hz).elim (hBlock_H₁ _ h0ω₁ z) (hBlock_H₁ _ (hsh_mem a ha).1 z)
      have hA₀_cof : ∀ y : M, y ∈ₘ (I₀ ∪ₘ blockOf a) → ∃ n : M, n ∈ₘ ω ∧ y ∈ₘ ((B ⬝ₘ sh a) ⬝ₘ n) := fun y hy => by
        rcases mem_unionM.mp hy with h0 | ha'
        · exact ⟨emptyM M, natToM_mem_omegaM 0, hBlock_ord_lt _ _ h0ω₁ (hsh_mem a ha).1 (hsh_mem a ha).2 y _ h0
            (mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem a ha).1)) (natToM_mem_omegaM 0)⟩)⟩
        · exact hBlock_cof _ (hsh_mem a ha).1 y ha'
      have h01 : ∀ y z : M, y ∈ₘ (I₀ ∪ₘ blockOf a) → z ∈ₘ blockOf b → y ∈ₘ z := fun y z hy hz =>
        (mem_unionM.mp hy).elim
          (fun h0 => hBlock_ord_lt _ _ h0ω₁ (hsh_mem b hb).1 (hsh_mem b hb).2 y z h0 hz)
          (fun ha' => hBlock_ord_lt _ _ (hsh_mem a ha).1 (hsh_mem b hb).1 (hsh_mono a b ha hb hab) y z ha' hz)
      rw [← heq2]
      exact elim_one_block hκ hH₁_sub_κ hT_ops hProj hComp hHom
        hA₀_H₁ (hBlock_H₁ _ (hsh_mem b hb).1) (emptyM_sub H₁) (hGen_H₁ t ht)
        (hBlock_inc_κ _ (hsh_mem a ha).1) (fun z hz => mem_unionM.mpr (Or.inr hz)) hA₀_cof
        (hBlock_inc_κ _ (hsh_mem b hb).1) rfl h01 (fun _ _ _ h => (notMem_emptyM _ h).elim)
        (hGen_sep t b ht hb hnot) (heq1.symm ▸ hx1) hx2
  have hN_inter : ∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ →
      ((N ⬝ₘ s) ∩ₘ (N ⬝ₘ t)) = (N ⬝ₘ (s ∩ₘ t)) := fun s t hs ht => by
    have hst : (s ∩ₘ t) ∈ₘ subLe2M ω₁ := interM_mem_subLe2M hs ht
    rw [hN_app s hs, hN_app t ht, hN_app (s ∩ₘ t) hst]
    apply extM; intro x; rw [mem_interM]
    constructor
    · rintro ⟨hxs, hxt⟩
      rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · have : (emptyM M ∩ₘ t) = emptyM M := extM fun z => by rw [mem_interM]; exact ⟨fun h => h.1, fun h => (notMem_emptyM z h).elim⟩
        rwa [this]
      · by_cases hat : a ∈ₘ t
        · have : (singM a ∩ₘ t) = singM a := extM fun z => by rw [mem_interM, mem_singM]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hat⟩⟩
          rwa [this]
        · have : (singM a ∩ₘ t) = emptyM M := extM fun z => by rw [mem_interM, mem_singM]; exact ⟨fun ⟨h1, h2⟩ => (hat (h1 ▸ h2)).elim, fun h => (notMem_emptyM z h).elim⟩
          rw [this]; exact hElim_sing a t x ha ht hat hxs hxt
      · by_cases hab_eq : a = b
        · have hp : pairM a b = singM a := extM fun z => by rw [mem_pairM, mem_singM, hab_eq]; tauto
          rw [hp] at hxs ⊢
          by_cases hat : a ∈ₘ t
          · have : (singM a ∩ₘ t) = singM a := extM fun z => by rw [mem_interM, mem_singM]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hat⟩⟩
            rwa [this]
          · have : (singM a ∩ₘ t) = emptyM M := extM fun z => by rw [mem_interM, mem_singM]; exact ⟨fun ⟨h1, h2⟩ => (hat (h1 ▸ h2)).elim, fun h => (notMem_emptyM z h).elim⟩
            rw [this]; exact hElim_sing a t x ha ht hat hxs hxt
        · -- WLOG order `a, b` via trichotomy!
          have hpair_case : ∀ u v : M, u ∈ₘ ω₁ → v ∈ₘ ω₁ → u ∈ₘ v →
              x ∈ₘ evalTM κ T (Gen (pairM u v)) → x ∈ₘ evalTM κ T (Gen (pairM u v ∩ₘ t)) :=
            fun u v hu hv huv hxu => by
              by_cases hut : u ∈ₘ t <;> by_cases hvt : v ∈ₘ t
              · have : (pairM u v ∩ₘ t) = pairM u v := extM fun z => by
                  rw [mem_interM, mem_pairM]; exact ⟨fun h => h.1, fun h => ⟨h, h.elim (· ▸ hut) (· ▸ hvt)⟩⟩
                rwa [this]
              · have : (pairM u v ∩ₘ t) = singM u := extM fun z => by
                  rw [mem_interM, mem_pairM, mem_singM]
                  exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun he => (hvt (he ▸ h2)).elim), fun h => ⟨Or.inl h, h ▸ hut⟩⟩
                rw [this]; exact hElim_pair_right u v t x hu hv huv ht hvt hxu hxt
              · have : (pairM u v ∩ₘ t) = singM v := extM fun z => by
                  rw [mem_interM, mem_pairM, mem_singM]
                  exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun he => (hut (he ▸ h2)).elim) id, fun h => ⟨Or.inr h, h ▸ hvt⟩⟩
                rw [this]; exact hElim_pair_left u v t x hu hv huv ht hut hxu hxt
              · have : (pairM u v ∩ₘ t) = emptyM M := extM fun z => by
                  rw [mem_interM, mem_pairM]
                  exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun he => (hut (he ▸ h2)).elim) (fun he => (hvt (he ▸ h2)).elim), fun h => (notMem_emptyM z h).elim⟩
                rw [this]
                have hx_v := hElim_pair_left u v t x hu hv huv ht hut hxu hxt
                exact hElim_sing v t x hv ht hvt hx_v hxt
          rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ha) (isOrdinalM_mem hω₁_ord hb) with hlt | heq | hgt
          · exact hpair_case a b ha hb hlt hxs
          · exact (hab_eq heq).elim
          · have hsw : pairM a b = pairM b a := extM fun z => by rw [mem_pairM, mem_pairM]; exact or_comm
            rw [hsw] at hxs ⊢; exact hpair_case b a hb ha hgt hxs
    · intro hx
      have hsub : ∀ u v : M, u ⊆ₘ v → Gen u ⊆ₘ Gen v := fun u v huv z hz => by
        rcases mem_unionM.mp hz with h0 | h1
        · exact mem_unionM.mpr (Or.inl h0)
        · rcases mem_sUnionM.mp h1 with ⟨A, hA, hzA⟩
          rcases (mem_imageM hblockOf_def).mp hA with ⟨ξ, hξu, rfl⟩
          exact mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨blockOf ξ, (mem_imageM hblockOf_def).mpr ⟨ξ, huv ξ hξu, rfl⟩, hzA⟩))
      exact ⟨hEval_mono _ _ (hGen_H₁ _ hst) (hGen_H₁ s hs) (hsub _ _ fun z hz => (mem_interM.mp hz).1) x hx,
             hEval_mono _ _ (hGen_H₁ _ hst) (hGen_H₁ t ht) (hsub _ _ fun z hz => (mem_interM.mp hz).2) x hx⟩
  -- Step 7: Uniqueness of order-preserving bijections between subsets of `δ`, and construction of `h`!
  let IsOrdIsoOn : M → M → M → Prop := fun f X Y =>
    IsFuncM f X Y ∧
    (∀ y : M, y ∈ₘ Y → ∃ x : M, x ∈ₘ X ∧ (f ⬝ₘ x) = y) ∧
    (∀ x₁ x₂ : M, x₁ ∈ₘ X → x₂ ∈ₘ X → x₁ ∈ₘ x₂ → (f ⬝ₘ x₁) ∈ₘ (f ⬝ₘ x₂))
  have hOrdIso_bij : ∀ f X Y : M, X ⊆ₘ δ → Y ⊆ₘ δ → IsOrdIsoOn f X Y →
      IsBijM f X Y ∧ ∀ x₁ x₂ : M, x₁ ∈ₘ X → x₂ ∈ₘ X → (x₁ ∈ₘ x₂ ↔ (f ⬝ₘ x₁) ∈ₘ (f ⬝ₘ x₂)) :=
    fun f X Y hX hY ⟨hfn, hsurj, hinc⟩ => by
      have hinj : IsInjM f X Y := ⟨hfn, fun x₁ hx₁ x₂ hx₂ heq => by
        rcases ord_trichotomy (isOrdinalM_mem hδ_lim.1 (hX x₁ hx₁)) (isOrdinalM_mem hδ_lim.1 (hX x₂ hx₂)) with hlt | h | hgt
        · exact (mem_irreflM _ (heq ▸ hinc x₁ x₂ hx₁ hx₂ hlt)).elim
        · exact h
        · exact (mem_irreflM _ (heq.symm ▸ hinc x₂ x₁ hx₂ hx₁ hgt)).elim⟩
      refine ⟨⟨hinj, hsurj⟩, fun x₁ x₂ hx₁ hx₂ => ⟨hinc x₁ x₂ hx₁ hx₂, fun hflt => ?_⟩⟩
      rcases ord_trichotomy (isOrdinalM_mem hδ_lim.1 (hX x₁ hx₁)) (isOrdinalM_mem hδ_lim.1 (hX x₂ hx₂)) with hlt | heq | hgt
      · exact hlt
      · exact (mem_irreflM _ (heq ▸ hflt)).elim
      · have hrev := hinc x₂ x₁ hx₂ hx₁ hgt
        exact (mem_irreflM _ ((isOrdinalM_mem hδ_lim.1 (hY _ (appM_mem hfn hx₂))).1 _ hflt _ hrev)).elim
  have hOrdIso_uniq : ∀ f₁ f₂ X Y : M, X ⊆ₘ δ → Y ⊆ₘ δ →
      IsOrdIsoOn f₁ X Y → IsOrdIsoOn f₂ X Y → f₁ = f₂ := fun f₁ f₂ X Y hX hY h1 h2 => by
    apply func_extM h1.1 h2.1
    by_contra hne
    push Not at hne
    have hD : Def1 M (fun x => x ∈ₘ X ∧ (f₁ ⬝ₘ x) ≠ (f₂ ⬝ₘ x)) :=
      (Def1.mem_const X).and
        (((Definable.ex ((DefFn2.fix_left defFn2_appM f₁).and (DefFn2.fix_left defFn2_appM f₂))).iff_of_equiv fun xs =>
          ⟨fun ⟨_v, ha, hb⟩ => ha.trans hb.symm, fun h => ⟨f₁ ⬝ₘ xs 0, rfl, h.symm⟩⟩).not)
    obtain ⟨x₀, _, ⟨hx₀X, hx₀ne⟩, hmin⟩ := ord_least hD (by
      obtain ⟨x, hxX, hne'⟩ := hne; exact ⟨x, isOrdinalM_mem hδ_lim.1 (hX x hxX), hxX, hne'⟩)
    rcases ord_trichotomy (isOrdinalM_mem hδ_lim.1 (hY _ (appM_mem h1.1 hx₀X)))
      (isOrdinalM_mem hδ_lim.1 (hY _ (appM_mem h2.1 hx₀X))) with hlt | heq | hgt
    · obtain ⟨x', hx'X, hx'eq⟩ := h2.2.1 (f₁ ⬝ₘ x₀) (appM_mem h1.1 hx₀X)
      have hx'lt : x' ∈ₘ x₀ := ((hOrdIso_bij f₂ X Y hX hY h2).2 x' x₀ hx'X hx₀X).mpr (hx'eq.symm ▸ hlt)
      have hf1eq : (f₁ ⬝ₘ x') = (f₂ ⬝ₘ x') := by by_contra hne'; exact hmin x' hx'lt ⟨hx'X, hne'⟩
      have hx'eq0 : x' = x₀ := (hOrdIso_bij f₁ X Y hX hY h1).1.1.2 x' hx'X x₀ hx₀X (hf1eq.trans hx'eq)
      exact mem_irreflM x₀ (hx'eq0 ▸ hx'lt)
    · exact hx₀ne heq
    · obtain ⟨x', hx'X, hx'eq⟩ := h1.2.1 (f₂ ⬝ₘ x₀) (appM_mem h2.1 hx₀X)
      have hx'lt : x' ∈ₘ x₀ := ((hOrdIso_bij f₁ X Y hX hY h1).2 x' x₀ hx'X hx₀X).mpr (hx'eq.symm ▸ hgt)
      have hf1eq : (f₁ ⬝ₘ x') = (f₂ ⬝ₘ x') := by by_contra hne'; exact hmin x' hx'lt ⟨hx'X, hne'⟩
      have hx'eq0 : x' = x₀ := (hOrdIso_bij f₂ X Y hX hY h2).1.1.2 x' hx'X x₀ hx₀X (hf1eq.symm.trans hx'eq)
      exact mem_irreflM x₀ (hx'eq0 ▸ hx'lt)
  -- Helper: order-preserving generator bijection `mkBlockBij` between `I₀`, `I₀ ∪ blockOf ξ`, or `I₀ ∪ blockOf ξ₁ ∪ blockOf ξ₂`!
  have hBlock_bij : ∀ α₁ α₂ : M, α₁ ∈ₘ ω₁ → α₂ ∈ₘ ω₁ →
      ∃ g : M, IsBijM g (ranM (B ⬝ₘ α₁)) (ranM (B ⬝ₘ α₂)) ∧
        (∀ n : M, n ∈ₘ ω → (g ⬝ₘ ((B ⬝ₘ α₁) ⬝ₘ n)) = ((B ⬝ₘ α₂) ⬝ₘ n)) ∧
        (∀ x y : M, x ∈ₘ ranM (B ⬝ₘ α₁) → y ∈ₘ ranM (B ⬝ₘ α₁) → x ∈ₘ y → (g ⬝ₘ x) ∈ₘ (g ⬝ₘ y)) :=
    fun α₁ α₂ hα₁ hα₂ => by
      have hf₁ := mem_funsM.mp (appM_mem hB_fn hα₁)
      have hf₂ := mem_funsM.mp (appM_mem hB_fn hα₂)
      have hinc₁ := (mem_incTuplesM.mp (hB_inc α₁ hα₁)).2
      have hinc₂ := (mem_incTuplesM.mp (hB_inc α₂ hα₂)).2
      have hbij₁ : IsBijM (B ⬝ₘ α₁) ω (ranM (B ⬝ₘ α₁)) :=
        ⟨⟨⟨fun r hr => by rcases mem_prodM.mp (hf₁.1 r hr) with ⟨n, hn, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hn, mem_ranM.mpr ⟨n, hr⟩⟩,
           fun n hn => by obtain ⟨y, _, hny, hu⟩ := hf₁.2 n hn; exact ⟨y, mem_ranM.mpr ⟨n, hny⟩, hny, hu⟩⟩,
          fun m hm n hn heq => by
            rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal hn) with hlt | h | hgt
            · exact (mem_irreflM _ (heq ▸ hinc₁ m n hm hn hlt)).elim
            · exact h
            · exact (mem_irreflM _ (heq.symm ▸ hinc₁ n m hn hm hgt)).elim⟩,
         fun y hy => by rcases mem_ranM.mp hy with ⟨n, hny⟩; exact ⟨n, (opairM_mem_prodM.mp (hf₁.1 _ hny)).1, appM_eq_of_mem hf₁ hny⟩⟩
      have hbij₂ : IsBijM (B ⬝ₘ α₂) ω (ranM (B ⬝ₘ α₂)) :=
        ⟨⟨⟨fun r hr => by rcases mem_prodM.mp (hf₂.1 r hr) with ⟨n, hn, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hn, mem_ranM.mpr ⟨n, hr⟩⟩,
           fun n hn => by obtain ⟨y, _, hny, hu⟩ := hf₂.2 n hn; exact ⟨y, mem_ranM.mpr ⟨n, hny⟩, hny, hu⟩⟩,
          fun m hm n hn heq => by
            rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal hn) with hlt | h | hgt
            · exact (mem_irreflM _ (heq ▸ hinc₂ m n hm hn hlt)).elim
            · exact h
            · exact (mem_irreflM _ (heq.symm ▸ hinc₂ n m hn hm hgt)).elim⟩,
         fun y hy => by rcases mem_ranM.mp hy with ⟨n, hny⟩; exact ⟨n, (opairM_mem_prodM.mp (hf₂.1 _ hny)).1, appM_eq_of_mem hf₂ hny⟩⟩
      let g := compM (B ⬝ₘ α₂) (invFuncM (B ⬝ₘ α₁) (ranM (B ⬝ₘ α₁))) (ranM (B ⬝ₘ α₁))
      have hg_bij : IsBijM g (ranM (B ⬝ₘ α₁)) (ranM (B ⬝ₘ α₂)) := isBijM_compM (isBijM_invFuncM hbij₁) hbij₂
      have hg_app : ∀ n : M, n ∈ₘ ω → (g ⬝ₘ ((B ⬝ₘ α₁) ⬝ₘ n)) = ((B ⬝ₘ α₂) ⬝ₘ n) := fun n hn => by
        have hmem : ((B ⬝ₘ α₁) ⬝ₘ n) ∈ₘ ranM (B ⬝ₘ α₁) := appM_mem hbij₁.1.1 hn
        rw [appM_compM (isBijM_invFuncM hbij₁).1.1 hbij₂.1.1 hmem, appM_invFuncM_left hbij₁ hn]
      refine ⟨g, hg_bij, hg_app, fun x y hx hy hxy => ?_⟩
      obtain ⟨m, hm, rfl⟩ := hbij₁.2 x hx
      obtain ⟨n, hn, rfl⟩ := hbij₁.2 y hy
      rw [hg_app m hm, hg_app n hn]
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal hn) with hlt | heq | hgt
      · exact hinc₂ m n hm hn hlt
      · exact (mem_irreflM _ (heq ▸ hxy)).elim
      · exact (mem_irreflM _ ((isOrdinalM_mem hκ.1.1 (hH₁_sub_κ _ (appM_mem hf₁ hn))).1 _ hxy _ (hinc₁ n m hn hm hgt))).elim
  have hUnion_bij : ∀ A₁ A₂ B₁ B₂ g₁ g₂ : M,
      (∀ a : M, a ∈ₘ A₁ → IsOrdinalM a) →
      (∀ a₁ a₂ : M, a₁ ∈ₘ A₁ → a₂ ∈ₘ A₂ → a₁ ∈ₘ a₂) →
      (∀ b₁ b₂ : M, b₁ ∈ₘ B₁ → b₂ ∈ₘ B₂ → b₁ ∈ₘ b₂) →
      IsBijM g₁ A₁ B₁ → IsBijM g₂ A₂ B₂ →
      (∀ x y : M, x ∈ₘ A₁ → y ∈ₘ A₁ → x ∈ₘ y → (g₁ ⬝ₘ x) ∈ₘ (g₁ ⬝ₘ y)) →
      (∀ x y : M, x ∈ₘ A₂ → y ∈ₘ A₂ → x ∈ₘ y → (g₂ ⬝ₘ x) ∈ₘ (g₂ ⬝ₘ y)) →
      ∃ g : M, IsBijM g (A₁ ∪ₘ A₂) (B₁ ∪ₘ B₂) ∧
        (∀ x : M, x ∈ₘ A₁ → (g ⬝ₘ x) = (g₁ ⬝ₘ x)) ∧
        (∀ x : M, x ∈ₘ A₂ → (g ⬝ₘ x) = (g₂ ⬝ₘ x)) ∧
        (∀ x y : M, x ∈ₘ (A₁ ∪ₘ A₂) → y ∈ₘ (A₁ ∪ₘ A₂) → x ∈ₘ y → (g ⬝ₘ x) ∈ₘ (g ⬝ₘ y)) :=
    fun A₁ A₂ B₁ B₂ g₁ g₂ hA₁_ord hAord hBord hbij₁ hbij₂ hinc₁ hinc₂ => by
      have hdisjA : ∀ x : M, x ∈ₘ A₁ → ¬ (x ∈ₘ A₂) := fun x h1 h2 => mem_irreflM x (hAord x x h1 h2)
      have hdisjB : ∀ y : M, y ∈ₘ B₁ → ¬ (y ∈ₘ B₂) := fun y h1 h2 => mem_irreflM y (hBord y y h1 h2)
      let gFn : M → M := fun x => open Classical in if x ∈ₘ A₁ then (g₁ ⬝ₘ x) else (g₂ ⬝ₘ x)
      have hgFn_def : DefFn1 M gFn :=
        (((Def2.of_def1_left (Def1.mem_const A₁)).and (DefFn2.fix_left defFn2_appM g₁)).or
          ((Def2.of_def1_left (Def1.mem_const A₁).not).and (DefFn2.fix_left defFn2_appM g₂))).iff_of_equiv fun x y => by
          dsimp only [gFn]; by_cases hx : x ∈ₘ A₁ <;> simp [hx]
      have hg_ran : ∀ x : M, x ∈ₘ (A₁ ∪ₘ A₂) → gFn x ∈ₘ (B₁ ∪ₘ B₂) := fun x hx => by
        dsimp only [gFn]; split_ifs with h1
        · exact mem_unionM.mpr (Or.inl (appM_mem hbij₁.1.1 h1))
        · exact mem_unionM.mpr (Or.inr (appM_mem hbij₂.1.1 ((mem_unionM.mp hx).resolve_left h1)))
      let g := mkFuncM (A₁ ∪ₘ A₂) hgFn_def
      have hg_fn : IsFuncM g (A₁ ∪ₘ A₂) (B₁ ∪ₘ B₂) := isFuncM_mkFuncM hgFn_def hg_ran
      have hg₁ : ∀ x : M, x ∈ₘ A₁ → (g ⬝ₘ x) = (g₁ ⬝ₘ x) := fun x hx => by
        rw [appM_mkFuncM hgFn_def hg_ran (mem_unionM.mpr (Or.inl hx))]; dsimp only [gFn]; simp [hx]
      have hg₂ : ∀ x : M, x ∈ₘ A₂ → (g ⬝ₘ x) = (g₂ ⬝ₘ x) := fun x hx => by
        have hnot : ¬ (x ∈ₘ A₁) := fun h1 => hdisjA x h1 hx
        rw [appM_mkFuncM hgFn_def hg_ran (mem_unionM.mpr (Or.inr hx))]; dsimp only [gFn]; simp [hnot]
      have hg_inj : IsInjM g (A₁ ∪ₘ A₂) (B₁ ∪ₘ B₂) := ⟨hg_fn, fun x hx y hy heq => by
        rcases mem_unionM.mp hx with hx1 | hx2 <;> rcases mem_unionM.mp hy with hy1 | hy2
        · rw [hg₁ x hx1, hg₁ y hy1] at heq; exact hbij₁.1.2 x hx1 y hy1 heq
        · rw [hg₁ x hx1, hg₂ y hy2] at heq; exact (hdisjB _ (appM_mem hbij₁.1.1 hx1) (heq ▸ appM_mem hbij₂.1.1 hy2)).elim
        · rw [hg₂ x hx2, hg₁ y hy1] at heq; exact (hdisjB _ (appM_mem hbij₁.1.1 hy1) (heq.symm ▸ appM_mem hbij₂.1.1 hx2)).elim
        · rw [hg₂ x hx2, hg₂ y hy2] at heq; exact hbij₂.1.2 x hx2 y hy2 heq⟩
      have hg_surj : ∀ y : M, y ∈ₘ (B₁ ∪ₘ B₂) → ∃ x : M, x ∈ₘ (A₁ ∪ₘ A₂) ∧ (g ⬝ₘ x) = y := fun y hy => by
        rcases mem_unionM.mp hy with hy1 | hy2
        · obtain ⟨x, hx, rfl⟩ := hbij₁.2 y hy1; exact ⟨x, mem_unionM.mpr (Or.inl hx), hg₁ x hx⟩
        · obtain ⟨x, hx, rfl⟩ := hbij₂.2 y hy2; exact ⟨x, mem_unionM.mpr (Or.inr hx), hg₂ x hx⟩
      refine ⟨g, ⟨hg_inj, hg_surj⟩, hg₁, hg₂, fun x y hx hy hxy => ?_⟩
      rcases mem_unionM.mp hx with hx1 | hx2 <;> rcases mem_unionM.mp hy with hy1 | hy2
      · rw [hg₁ x hx1, hg₁ y hy1]; exact hinc₁ x y hx1 hy1 hxy
      · rw [hg₁ x hx1, hg₂ y hy2]; exact hBord _ _ (appM_mem hbij₁.1.1 hx1) (appM_mem hbij₂.1.1 hy2)
      · exact (mem_irreflM y ((hA₁_ord y hy1).1 x hxy y (hAord y x hy1 hx2))).elim
      · rw [hg₂ x hx2, hg₂ y hy2]; exact hinc₂ x y hx2 hy2 hxy
  -- Build generator bijections for the three cardinalities (0, 1, 2)!
  have hId_I₀ : IsBijM (mkFuncM I₀ Def2.eq) I₀ I₀ ∧
      (∀ x : M, x ∈ₘ I₀ → (mkFuncM I₀ Def2.eq ⬝ₘ x) = x) ∧
      (∀ x y : M, x ∈ₘ I₀ → y ∈ₘ I₀ → x ∈ₘ y → (mkFuncM I₀ Def2.eq ⬝ₘ x) ∈ₘ (mkFuncM I₀ Def2.eq ⬝ₘ y)) := by
    have hfn : IsFuncM (mkFuncM I₀ Def2.eq) I₀ I₀ := isFuncM_mkFuncM Def2.eq fun _ hx => hx
    have happ : ∀ x : M, x ∈ₘ I₀ → (mkFuncM I₀ Def2.eq ⬝ₘ x) = x := fun x hx => appM_mkFuncM Def2.eq (fun _ h => h) hx
    exact ⟨⟨⟨hfn, fun x hx y hy heq => by rwa [happ x hx, happ y hy] at heq⟩, fun y hy => ⟨y, hy, happ y hy⟩⟩,
      happ, fun x y hx hy hxy => by rwa [happ x hx, happ y hy]⟩
  have hGen_sing_bij : ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ →
      ∃ g : M, IsBijM g (Gen (singM ξ)) (Gen (singM ζ)) ∧
        (∀ x : M, x ∈ₘ I₀ → (g ⬝ₘ x) = x) ∧
        (∀ n : M, n ∈ₘ ω → (g ⬝ₘ ((B ⬝ₘ sh ξ) ⬝ₘ n)) = ((B ⬝ₘ sh ζ) ⬝ₘ n)) ∧
        (∀ x y : M, x ∈ₘ Gen (singM ξ) → y ∈ₘ Gen (singM ξ) → x ∈ₘ y → (g ⬝ₘ x) ∈ₘ (g ⬝ₘ y)) :=
    fun ξ ζ hξ hζ => by
      have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
      obtain ⟨gb, hgb_bij, hgb_app, hgb_inc⟩ := hBlock_bij (sh ξ) (sh ζ) (hsh_mem ξ hξ).1 (hsh_mem ζ hζ).1
      rw [hGen_sing, hGen_sing]
      obtain ⟨g, hg_bij, hg1, hg2, hg_inc⟩ := hUnion_bij I₀ (blockOf ξ) I₀ (blockOf ζ) (mkFuncM I₀ Def2.eq) gb
        (fun a ha => isOrdinalM_mem hκ.1.1 (hH₁_sub_κ a (hBlock_H₁ _ h0ω₁ a ha)))
        (hBlock_ord_lt _ _ h0ω₁ (hsh_mem ξ hξ).1 (hsh_mem ξ hξ).2)
        (hBlock_ord_lt _ _ h0ω₁ (hsh_mem ζ hζ).1 (hsh_mem ζ hζ).2)
        hId_I₀.1 hgb_bij hId_I₀.2.2 hgb_inc
      exact ⟨g, hg_bij, fun x hx => (hg1 x hx).trans (hId_I₀.2.1 x hx),
        fun n hn => (hg2 _ (mem_ranM.mpr ⟨n, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ).1)) hn⟩)).trans (hgb_app n hn),
        hg_inc⟩
  have hGen_pair_bij : ∀ ξ₁ ζ₁ ξ₂ ζ₂ : M, ξ₁ ∈ₘ ω₁ → ζ₁ ∈ₘ ω₁ → ξ₂ ∈ₘ ω₁ → ζ₂ ∈ₘ ω₁ →
      ξ₁ ∈ₘ ζ₁ → ξ₂ ∈ₘ ζ₂ →
      ∃ g : M, IsBijM g (Gen (pairM ξ₁ ζ₁)) (Gen (pairM ξ₂ ζ₂)) ∧
        (∀ x : M, x ∈ₘ I₀ → (g ⬝ₘ x) = x) ∧
        (∀ n : M, n ∈ₘ ω → (g ⬝ₘ ((B ⬝ₘ sh ξ₁) ⬝ₘ n)) = ((B ⬝ₘ sh ξ₂) ⬝ₘ n)) ∧
        (∀ n : M, n ∈ₘ ω → (g ⬝ₘ ((B ⬝ₘ sh ζ₁) ⬝ₘ n)) = ((B ⬝ₘ sh ζ₂) ⬝ₘ n)) ∧
        (∀ x y : M, x ∈ₘ Gen (pairM ξ₁ ζ₁) → y ∈ₘ Gen (pairM ξ₁ ζ₁) → x ∈ₘ y → (g ⬝ₘ x) ∈ₘ (g ⬝ₘ y)) :=
    fun ξ₁ ζ₁ ξ₂ ζ₂ hξ₁ hζ₁ hξ₂ hζ₂ h1 h2 => by
      have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
      obtain ⟨g1, hg1_bij, hg1_I₀, hg1_ξ, hg1_inc⟩ := hGen_sing_bij ξ₁ ξ₂ hξ₁ hξ₂
      obtain ⟨gb, hgb_bij, hgb_app, hgb_inc⟩ := hBlock_bij (sh ζ₁) (sh ζ₂) (hsh_mem ζ₁ hζ₁).1 (hsh_mem ζ₂ hζ₂).1
      rw [hGen_sing, hGen_sing] at hg1_bij
      rw [hGen_sing] at hg1_inc
      rw [hGen_pair, hGen_pair]
      have hord1 : ∀ x y : M, x ∈ₘ (I₀ ∪ₘ blockOf ξ₁) → y ∈ₘ blockOf ζ₁ → x ∈ₘ y := fun x y hx hy =>
        (mem_unionM.mp hx).elim
          (fun h0 => hBlock_ord_lt _ _ h0ω₁ (hsh_mem ζ₁ hζ₁).1 (hsh_mem ζ₁ hζ₁).2 x y h0 hy)
          (fun hξ => hBlock_ord_lt _ _ (hsh_mem ξ₁ hξ₁).1 (hsh_mem ζ₁ hζ₁).1 (hsh_mono ξ₁ ζ₁ hξ₁ hζ₁ h1) x y hξ hy)
      have hord2 : ∀ x y : M, x ∈ₘ (I₀ ∪ₘ blockOf ξ₂) → y ∈ₘ blockOf ζ₂ → x ∈ₘ y := fun x y hx hy =>
        (mem_unionM.mp hx).elim
          (fun h0 => hBlock_ord_lt _ _ h0ω₁ (hsh_mem ζ₂ hζ₂).1 (hsh_mem ζ₂ hζ₂).2 x y h0 hy)
          (fun hξ => hBlock_ord_lt _ _ (hsh_mem ξ₂ hξ₂).1 (hsh_mem ζ₂ hζ₂).1 (hsh_mono ξ₂ ζ₂ hξ₂ hζ₂ h2) x y hξ hy)
      obtain ⟨g, hg_bij, hgl, hgr, hg_inc⟩ := hUnion_bij (I₀ ∪ₘ blockOf ξ₁) (blockOf ζ₁) (I₀ ∪ₘ blockOf ξ₂) (blockOf ζ₂)
        g1 gb
        (fun a ha => isOrdinalM_mem hκ.1.1 (hH₁_sub_κ a ((mem_unionM.mp ha).elim (hBlock_H₁ _ h0ω₁ a) (hBlock_H₁ _ (hsh_mem ξ₁ hξ₁).1 a))))
        hord1 hord2 hg1_bij hgb_bij hg1_inc hgb_inc
      exact ⟨g, hg_bij,
        fun x hx => (hgl x (mem_unionM.mpr (Or.inl hx))).trans (hg1_I₀ x hx),
        fun n hn => (hgl _ (mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨n, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ₁ hξ₁).1)) hn⟩)))).trans (hg1_ξ n hn),
        fun n hn => (hgr _ (mem_ranM.mpr ⟨n, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ζ₁ hζ₁).1)) hn⟩)).trans (hgb_app n hn),
        hg_inc⟩
  -- For any `s, t ∈ subLe2M ω₁` with `cardM s = cardM t`, we get a generator bijection fixing `I₀`!
  have hEx_gen_bij : ∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
      ∃ g : M, IsBijM g (Gen s) (Gen t) ∧ (∀ x : M, x ∈ₘ I₀ → (g ⬝ₘ x) = x) ∧
        (∀ x y : M, x ∈ₘ Gen s → y ∈ₘ Gen s → x ∈ₘ y → (g ⬝ₘ x) ∈ₘ (g ⬝ₘ y)) := fun s t hs ht hct => by
    -- Helper: classify cardinality of `s ∈ subLe2M ω₁` as `0`, `1`, or `2`!
    have hcard0 : cardM (emptyM M) = natToM M 0 := cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 0))
    have hcard1 : ∀ a : M, cardM (singM a) = natToM M 1 := fun a => by
      have h1 : IsBijM (mkFuncM (natToM M 1) (DefFn1.const a)) (natToM M 1) (singM a) :=
        ⟨⟨isFuncM_mkFuncM (DefFn1.const a) (fun _ _ => mem_singM.mpr rfl), fun x hx y hy _ => by
          rcases mem_succOrdM.mp hx with rfl | h; rcases mem_succOrdM.mp hy with rfl | h'; rfl; exact (notMem_emptyM _ h').elim; exact (notMem_emptyM _ h).elim⟩,
         fun y hy => ⟨emptyM M, mem_succOrdM.mpr (Or.inl rfl), (appM_mkFuncM (DefFn1.const a) (fun _ _ => mem_singM.mpr rfl) (mem_succOrdM.mpr (Or.inl rfl))).trans (mem_singM.mp hy).symm⟩⟩
      exact (cardM_eq_iff.mpr ⟨_, h1⟩).symm.trans (cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 1)))
    have hcard2 : ∀ a b : M, a ≠ b → cardM (pairM a b) = natToM M 2 := fun a b hab => by
      let fFn : M → M := fun i => open Classical in if i = emptyM M then a else b
      have hf_def : DefFn1 M fFn :=
        (((Def2.of_def1_left (Def1.eq_const (emptyM M))).and (DefFn1.const a)).or
          ((Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and (DefFn1.const b))).iff_of_equiv fun i y => by
          dsimp only [fFn]; by_cases hi : i = emptyM M <;> simp [hi]
      have h02 : natToM M 0 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
      have h12 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
      have h1ne0 : natToM M 1 ≠ emptyM M := fun h => notMem_emptyM (natToM M 0) (by have h01 : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [h] at h01)
      have hf_ran : ∀ i : M, i ∈ₘ natToM M 2 → fFn i ∈ₘ pairM a b := fun i _ => by
        dsimp only [fFn]; split_ifs <;> exact mem_pairM.mpr (by tauto)
      have hbij : IsBijM (mkFuncM (natToM M 2) hf_def) (natToM M 2) (pairM a b) := by
        have ha0 : (mkFuncM (natToM M 2) hf_def ⬝ₘ natToM M 0) = a := by
          rw [appM_mkFuncM hf_def hf_ran h02]; dsimp only [fFn]; simp [natToM]
        have hb1 : (mkFuncM (natToM M 2) hf_def ⬝ₘ natToM M 1) = b := by
          rw [appM_mkFuncM hf_def hf_ran h12]; dsimp only [fFn]; simp [h1ne0]
        refine ⟨⟨isFuncM_mkFuncM hf_def hf_ran, fun x hx y hy heq => ?_⟩, fun z hz => ?_⟩
        · rcases mem_succOrdM.mp hx with rfl | hx' <;> rcases mem_succOrdM.mp hy with rfl | hy'
          · rfl
          · rcases mem_succOrdM.mp hy' with rfl | hy''; rw [hb1, ha0] at heq; exact (hab heq.symm).elim; exact (notMem_emptyM _ hy'').elim
          · rcases mem_succOrdM.mp hx' with rfl | hx''; rw [ha0, hb1] at heq; exact (hab heq).elim; exact (notMem_emptyM _ hx'').elim
          · rcases mem_succOrdM.mp hx' with rfl | hx''; rcases mem_succOrdM.mp hy' with rfl | hy''; rfl
            exact (notMem_emptyM _ hy'').elim; exact (notMem_emptyM _ hx'').elim
        · rcases mem_pairM.mp hz with rfl | rfl
          · exact ⟨natToM M 0, h02, ha0⟩
          · exact ⟨natToM M 1, h12, hb1⟩
      exact (cardM_eq_iff.mpr ⟨_, hbij⟩).symm.trans (cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 2)))
    have h01 : natToM M 0 ≠ natToM M 1 := fun h => notMem_emptyM (natToM M 0) (by have hm : natToM M 0 ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl); rw [← h] at hm; exact hm)
    have h02 : natToM M 0 ≠ natToM M 2 := fun h => notMem_emptyM (natToM M 1) (by have hm : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl); rw [← h] at hm; exact hm)
    have h12 : natToM M 1 ≠ natToM M 2 := fun h => mem_irreflM (natToM M 1) (by have hm : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl); rwa [← h] at hm)
    -- Normalize any `u ∈ subLe2M ω₁` into one of the three strict forms!
    have hnorm : ∀ u : M, u ∈ₘ subLe2M ω₁ →
        (u = emptyM M ∧ cardM u = natToM M 0) ∨
        (∃ a : M, a ∈ₘ ω₁ ∧ u = singM a ∧ cardM u = natToM M 1) ∨
        (∃ a b : M, a ∈ₘ ω₁ ∧ b ∈ₘ ω₁ ∧ a ∈ₘ b ∧ u = pairM a b ∧ cardM u = natToM M 2) := fun u hu => by
      rcases mem_subLe2M.mp hu with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · exact Or.inl ⟨rfl, hcard0⟩
      · exact Or.inr (Or.inl ⟨a, ha, rfl, hcard1 a⟩)
      · rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ha) (isOrdinalM_mem hω₁_ord hb) with hlt | heq | hgt
        · exact Or.inr (Or.inr ⟨a, b, ha, hb, hlt, rfl, hcard2 a b (fun h => mem_irreflM a (h ▸ hlt))⟩)
        · have hp : pairM a b = singM a := extM fun z => by rw [mem_pairM, mem_singM, heq]; tauto
          exact Or.inr (Or.inl ⟨a, ha, hp, hp ▸ hcard1 a⟩)
        · have hsw : pairM a b = pairM b a := extM fun z => by rw [mem_pairM, mem_pairM]; exact or_comm
          exact Or.inr (Or.inr ⟨b, a, hb, ha, hgt, hsw, hsw ▸ hcard2 b a (fun h => mem_irreflM b (h ▸ hgt))⟩)
    rcases hnorm s hs with ⟨rfl, hcs⟩ | ⟨a, ha, rfl, hcs⟩ | ⟨a, b, ha, hb, hab, rfl, hcs⟩ <;>
    rcases hnorm t ht with ⟨rfl, hct'⟩ | ⟨c, hc, rfl, hct'⟩ | ⟨c, d, hc, hd, hcd, rfl, hct'⟩
    · rw [hGen_empty]; exact ⟨mkFuncM I₀ Def2.eq, hId_I₀⟩
    · exact (h01 (hcs.symm.trans (hct.trans hct'))).elim
    · exact (h02 (hcs.symm.trans (hct.trans hct'))).elim
    · exact (h01.symm (hcs.symm.trans (hct.trans hct'))).elim
    · obtain ⟨g, hbij, hI₀, _, hinc⟩ := hGen_sing_bij a c ha hc; exact ⟨g, hbij, hI₀, hinc⟩
    · exact (h12 (hcs.symm.trans (hct.trans hct'))).elim
    · exact (h02.symm (hcs.symm.trans (hct.trans hct'))).elim
    · exact (h12.symm (hcs.symm.trans (hct.trans hct'))).elim
    · obtain ⟨g, hbij, hI₀, _, _, hinc⟩ := hGen_pair_bij a b c d ha hb hc hd hab hcd; exact ⟨g, hbij, hI₀, hinc⟩
  -- Build the internal function `h` on `D = {(s, t) ∈ subLe2M ω₁ × subLe2M ω₁ : cardM s = cardM t}` via `sepM`!
  have hD_def : Def1 M (fun st => cardM (fstM st) = cardM (sndM st)) := by
    have h3 : Definable M (fun xs : Fin 3 → M => cardM (fstM (xs 0)) = xs 1 ∧ cardM (sndM (xs 0)) = xs 2 ∧ xs 1 = xs 2) :=
      ((DefFn1.comp defFn1_fstM defFn1_cardM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
        (((DefFn1.comp defFn1_sndM defFn1_cardM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (Definable.eq 1 2))
    exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
      ⟨fun ⟨c1, c2, h1, h2, h3⟩ => by have h1' : cardM (fstM (xs 0)) = c1 := h1; have h2' : cardM (sndM (xs 0)) = c2 := h2; have h3' : c1 = c2 := h3; dsimp only; rw [h1', h2', h3'],
       fun h => ⟨cardM (fstM (xs 0)), cardM (sndM (xs 0)), rfl, rfl, h⟩⟩
  let D := sepM (prodM (subLe2M ω₁) (subLe2M ω₁)) hD_def
  have hmem_D : ∀ s t : M, opairM s t ∈ₘ D ↔ s ∈ₘ subLe2M ω₁ ∧ t ∈ₘ subLe2M ω₁ ∧ cardM s = cardM t := fun s t => by
    dsimp only [D]; rw [mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM]; tauto
  have hPair_def : Def1 M (fun q => IsOrdIsoOn (sndM q) (N ⬝ₘ fstM (fstM q)) (N ⬝ₘ sndM (fstM q))) := by
    let Nfst : M → M := fun q => N ⬝ₘ fstM (fstM q)
    let Nsnd : M → M := fun q => N ⬝ₘ sndM (fstM q)
    have hNfst : DefFn1 M Nfst := DefFn1.comp (DefFn1.comp defFn1_fstM defFn1_fstM) (DefFn2.fix_left defFn2_appM N)
    have hNsnd : DefFn1 M Nsnd := DefFn1.comp (DefFn1.comp defFn1_fstM defFn1_sndM) (DefFn2.fix_left defFn2_appM N)
    have h4_def : Definable M (fun ys : Fin 4 → M =>
        -- 0=q, 1=f=snd q, 2=X=Nfst q, 3=Y=Nsnd q
        sndM (ys 0) = ys 1 ∧ Nfst (ys 0) = ys 2 ∧ Nsnd (ys 0) = ys 3 ∧ IsOrdIsoOn (ys 1) (ys 2) (ys 3)) := by
      have c_fn : Definable M (fun ys : Fin 4 → M => IsFuncM (ys 1) (ys 2) (ys 3)) :=
        def3_isFuncM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)
      have c_surj : Definable M (fun ys : Fin 4 → M => ∀ y : M, y ∈ₘ ys 3 → ∃ x : M, x ∈ₘ ys 2 ∧ (ys 1 ⬝ₘ x) = y) := by
        have h6 : Definable M (fun zs : Fin 6 → M => zs 5 ∈ₘ zs 2 ∧ (zs 1 ⬝ₘ zs 5) = zs 4) :=
          (Definable.mem 5 2).and (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 4))
        exact Definable.all ((Definable.mem 4 3).imp (Definable.ex h6))
      have c_inc : Definable M (fun ys : Fin 4 → M =>
          ∀ x₁ x₂ : M, x₁ ∈ₘ ys 2 → x₂ ∈ₘ ys 2 → x₁ ∈ₘ x₂ → (ys 1 ⬝ₘ x₁) ∈ₘ (ys 1 ⬝ₘ x₂)) := by
        have h8 : Definable M (fun zs : Fin 8 → M =>
            (zs 1 ⬝ₘ zs 4) = zs 6 ∧ (zs 1 ⬝ₘ zs 5) = zs 7 ∧ zs 6 ∈ₘ zs 7) :=
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7)).and
              (Definable.mem 6 7))
        have hex := (Definable.ex (Definable.ex h8)).iff_of_equiv (Q := fun zs : Fin 6 → M => (zs 1 ⬝ₘ zs 4) ∈ₘ (zs 1 ⬝ₘ zs 5)) fun zs =>
          ⟨fun ⟨v1, v2, h1, h2, h3⟩ => by have h1' : (zs 1 ⬝ₘ zs 4) = v1 := h1; have h2' : (zs 1 ⬝ₘ zs 5) = v2 := h2; rw [h1', h2']; exact h3,
           fun h => ⟨zs 1 ⬝ₘ zs 4, zs 1 ⬝ₘ zs 5, rfl, rfl, h⟩⟩
        exact Definable.all (Definable.all ((Definable.mem 4 2).imp ((Definable.mem 5 2).imp ((Definable.mem 4 5).imp hex))))
      exact (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
        ((hNfst.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((hNsnd.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            (c_fn.and (c_surj.and c_inc))))
    exact (Definable.ex (Definable.ex (Definable.ex h4_def))).iff_of_equiv fun xs =>
      ⟨fun ⟨f, X, Y, h1, h2, h3, h4⟩ => by
         have h1' : sndM (xs 0) = f := h1; have h2' : Nfst (xs 0) = X := h2; have h3' : Nsnd (xs 0) = Y := h3
         dsimp only [Nfst, Nsnd] at h2' h3' ⊢; rw [h1', h2', h3']; exact h4,
       fun h => ⟨sndM (xs 0), Nfst (xs 0), Nsnd (xs 0), rfl, rfl, rfl, h⟩⟩
  let h := sepM (prodM D (powersetM (prodM δ δ))) hPair_def
  have hh_fn : IsFuncM h D (powersetM (prodM δ δ)) := by
    refine ⟨fun q hq => ((mem_sepM hPair_def).mp hq).1, fun st hst => ?_⟩
    rcases mem_prodM.mp ((mem_sepM _).mp hst).1 with ⟨s, hs, t, ht, rfl⟩
    have hct : cardM s = cardM t := ((hmem_D s t).mp hst).2.2
    obtain ⟨g, hg_bij, _, hg_inc⟩ := hEx_gen_bij s t hs ht hct
    have hspec := evalIsoM_spec hκ hH₁_sub_κ hT_ops hProj hComp hHom (hGen_H₁ s hs) (hGen_H₁ t ht) hg_bij hg_inc
    set Φ := evalIsoM κ T (Gen s) (Gen t) g
    have hNs_sub : (N ⬝ₘ s) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn hs)
    have hNt_sub : (N ⬝ₘ t) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn ht)
    have hΦ_iso : IsOrdIsoOn Φ (N ⬝ₘ s) (N ⬝ₘ t) := by
      rw [hN_app s hs, hN_app t ht]
      exact ⟨hspec.1.1.1, hspec.1.2, fun x y hx hy hxy => (hspec.2.2 x y hx hy).mp hxy⟩
    have hΦ_pow : Φ ∈ₘ powersetM (prodM δ δ) := mem_powersetM.mpr fun r hr => by
      rcases mem_prodM.mp (hΦ_iso.1.1 r hr) with ⟨x, hx, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hNs_sub x hx, hNt_sub y hy⟩
    refine ⟨Φ, hΦ_pow, (mem_sepM hPair_def).mpr ⟨opairM_mem_prodM.mpr ⟨hst, hΦ_pow⟩, ?_⟩, fun Φ' hΦ' => ?_⟩
    · rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM]; exact hΦ_iso
    · have h' := ((mem_sepM hPair_def).mp hΦ').2
      rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at h'
      exact hOrdIso_uniq Φ' Φ (N ⬝ₘ s) (N ⬝ₘ t) hNs_sub hNt_sub h' hΦ_iso
  have hh_eq_of_iso : ∀ s t Φ : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
      IsOrdIsoOn Φ (N ⬝ₘ s) (N ⬝ₘ t) → (h ⬝ₘ opairM s t) = Φ := fun s t Φ hs ht hct hΦ => by
    have hNs_sub : (N ⬝ₘ s) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn hs)
    have hNt_sub : (N ⬝ₘ t) ⊆ₘ δ := mem_powersetM.mp (appM_mem hN_fn ht)
    have hΦ_pow : Φ ∈ₘ powersetM (prodM δ δ) := mem_powersetM.mpr fun r hr => by
      rcases mem_prodM.mp (hΦ.1.1 r hr) with ⟨x, hx, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hNs_sub x hx, hNt_sub y hy⟩
    exact appM_eq_of_mem hh_fn ((mem_sepM hPair_def).mpr
      ⟨opairM_mem_prodM.mpr ⟨(hmem_D s t).mpr ⟨hs, ht, hct⟩, hΦ_pow⟩, by
        rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM]; exact hΦ⟩)
  have hh_eq_evalIso : ∀ s t g : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
      IsBijM g (Gen s) (Gen t) →
      (∀ x y : M, x ∈ₘ Gen s → y ∈ₘ Gen s → x ∈ₘ y → (g ⬝ₘ x) ∈ₘ (g ⬝ₘ y)) →
      (h ⬝ₘ opairM s t) = evalIsoM κ T (Gen s) (Gen t) g := fun s t g hs ht hct hgb hgi => by
    have hspec := evalIsoM_spec hκ hH₁_sub_κ hT_ops hProj hComp hHom (hGen_H₁ s hs) (hGen_H₁ t ht) hgb hgi
    exact hh_eq_of_iso s t _ hs ht hct (by rw [hN_app s hs, hN_app t ht]; exact ⟨hspec.1.1.1, hspec.1.2, fun x y hx hy hxy => (hspec.2.2 x y hx hy).mp hxy⟩)
  -- Step 8: Verify all `IsIndiscSystemM` clauses for `(δ, θ, N, h)`!
  have hh_main : ∀ s t : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → cardM s = cardM t →
      let f := h ⬝ₘ opairM s t
      IsBijM f (N ⬝ₘ s) (N ⬝ₘ t) ∧
      (∀ x y : M, x ∈ₘ (N ⬝ₘ s) → y ∈ₘ (N ⬝ₘ s) → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y))) ∧
      (∀ x : M, x ∈ₘ (N ⬝ₘ emptyM M) → (f ⬝ₘ x) = x) ∧
      (∀ p : M, p ∈ₘ S → ∀ a : M, a ∈ₘ funsM (fstM p) (N ⬝ₘ s) →
        (f ⬝ₘ (sndM p ⬝ₘ a)) = (sndM p ⬝ₘ compM f a (fstM p))) := fun s t hs ht hct => by
    obtain ⟨g, hgb, hgI₀, hgi⟩ := hEx_gen_bij s t hs ht hct
    have hspec := evalIsoM_spec hκ hH₁_sub_κ hT_ops hProj hComp hHom (hGen_H₁ s hs) (hGen_H₁ t ht) hgb hgi
    have hfeq := hh_eq_evalIso s t g hs ht hct hgb hgi
    dsimp only; rw [hfeq, hN_app s hs, hN_app t ht, hN_app (emptyM M) (emptyM_mem_subLe2M ω₁)]
    refine ⟨hspec.1, hspec.2.2, fun x hx => ?_, fun p hpS a ha =>
      evalIsoM_hom hκ hH₁_sub_κ hT_ops hProj hComp (hGen_H₁ s hs) (hGen_H₁ t ht) hgb hgi hspec.1.1.1 hspec.2.1 (hST p hpS) ha⟩
    rw [hGen_empty] at hx
    rcases (mem_evalTM hT_ops (subM_trans (hBlock_H₁ (emptyM M) (hω₁_inf.2 _ (natToM_mem_omegaM 0))) hH₁_sub_κ)).mp hx with ⟨p, hpT, u, hu, rfl⟩
    have hu_s : u ∈ₘ incTuplesM (fstM p) (Gen s) := by
      obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hu
      exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_unionM.mpr (Or.inl hy)⟩,
        fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hf.2 i hi; exact ⟨y, mem_unionM.mpr (Or.inl hy), hiy, huniq⟩⟩, hinc⟩
    rw [hspec.2.1 p u hpT hu_s]
    have hgu : compM g u (fstM p) = u := by
      have huf := (mem_incTuplesM.mp hu_s).1
      have hu_t : IsFuncM u (fstM p) (Gen t) := by
        obtain ⟨hf, _⟩ := mem_incTuplesM.mp hu
        exact ⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, mem_unionM.mpr (Or.inl hy)⟩,
          fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hf.2 i hi; exact ⟨y, mem_unionM.mpr (Or.inl hy), hiy, huniq⟩⟩
      apply func_extM (isFuncM_compM huf hgb.1.1) hu_t
      intro i hi
      rw [appM_compM huf hgb.1.1 hi]
      exact hgI₀ _ (appM_mem (mem_incTuplesM.mp hu).1 hi)
    rw [hgu]
  have hh_id : ∀ s : M, s ∈ₘ subLe2M ω₁ → ∀ x : M, x ∈ₘ (N ⬝ₘ s) → ((h ⬝ₘ opairM s s) ⬝ₘ x) = x := fun s hs x hx => by
    have hid_iso : IsOrdIsoOn (mkFuncM (N ⬝ₘ s) Def2.eq) (N ⬝ₘ s) (N ⬝ₘ s) :=
      ⟨isFuncM_mkFuncM Def2.eq fun _ h => h,
       fun y hy => ⟨y, hy, appM_mkFuncM Def2.eq (fun _ h => h) hy⟩,
       fun a b ha hb hab => by rwa [appM_mkFuncM Def2.eq (fun _ h => h) ha, appM_mkFuncM Def2.eq (fun _ h => h) hb]⟩
    rw [hh_eq_of_iso s s _ hs hs rfl hid_iso, appM_mkFuncM Def2.eq (fun _ h => h) hx]
  have hh_comp : ∀ s t u : M, s ∈ₘ subLe2M ω₁ → t ∈ₘ subLe2M ω₁ → u ∈ₘ subLe2M ω₁ →
      cardM s = cardM t → cardM t = cardM u → ∀ x : M, x ∈ₘ (N ⬝ₘ s) →
        ((h ⬝ₘ opairM t u) ⬝ₘ ((h ⬝ₘ opairM s t) ⬝ₘ x)) = ((h ⬝ₘ opairM s u) ⬝ₘ x) := fun s t u hs ht hu hst htu x hx => by
    have h1 := hh_main s t hs ht hst
    have h2 := hh_main t u ht hu htu
    have hcomp_iso : IsOrdIsoOn (compM (h ⬝ₘ opairM t u) (h ⬝ₘ opairM s t) (N ⬝ₘ s)) (N ⬝ₘ s) (N ⬝ₘ u) :=
      ⟨isFuncM_compM h1.1.1.1 h2.1.1.1,
       fun z hz => by
         obtain ⟨y, hy, rfl⟩ := h2.1.2 z hz
         obtain ⟨a, ha, rfl⟩ := h1.1.2 y hy
         exact ⟨a, ha, appM_compM h1.1.1.1 h2.1.1.1 ha⟩,
       fun a b ha hb hab => by
         rw [appM_compM h1.1.1.1 h2.1.1.1 ha, appM_compM h1.1.1.1 h2.1.1.1 hb]
         exact (h2.2.1 _ _ (appM_mem h1.1.1.1 ha) (appM_mem h1.1.1.1 hb)).mp ((h1.2.1 a b ha hb).mp hab)⟩
    rw [hh_eq_of_iso s u _ hs hu (hst.trans htu) hcomp_iso, appM_compM h1.1.1.1 h2.1.1.1 hx]
  have hh_compat : ∀ ξ₁ ζ₁ ξ₂ ζ₂ : M, ξ₁ ∈ₘ ω₁ → ζ₁ ∈ₘ ω₁ → ξ₂ ∈ₘ ω₁ → ζ₂ ∈ₘ ω₁ →
      ξ₁ ∈ₘ ζ₁ → ξ₂ ∈ₘ ζ₂ →
      (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ₁) →
        ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ξ₁) (singM ξ₂)) ⬝ₘ x)) ∧
      (∀ x : M, x ∈ₘ (N ⬝ₘ singM ζ₁) →
        ((h ⬝ₘ opairM (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂)) ⬝ₘ x) = ((h ⬝ₘ opairM (singM ζ₁) (singM ζ₂)) ⬝ₘ x)) :=
    fun ξ₁ ζ₁ ξ₂ ζ₂ hξ₁ hζ₁ hξ₂ hζ₂ h1 h2 => by
      obtain ⟨gp, hgp_bij, hgp_I₀, hgp_ξ, hgp_ζ, hgp_inc⟩ := hGen_pair_bij ξ₁ ζ₁ ξ₂ ζ₂ hξ₁ hζ₁ hξ₂ hζ₂ h1 h2
      obtain ⟨gξ, hgξ_bij, hgξ_I₀, hgξ_ξ, hgξ_inc⟩ := hGen_sing_bij ξ₁ ξ₂ hξ₁ hξ₂
      obtain ⟨gζ, hgζ_bij, hgζ_I₀, hgζ_ζ, hgζ_inc⟩ := hGen_sing_bij ζ₁ ζ₂ hζ₁ hζ₂
      have hcard_p : cardM (pairM ξ₁ ζ₁) = cardM (pairM ξ₂ ζ₂) := by
        have h1' : ξ₁ ≠ ζ₁ := fun he => mem_irreflM ξ₁ (he ▸ h1)
        have h2' : ξ₂ ≠ ζ₂ := fun he => mem_irreflM ξ₂ (he ▸ h2)
        let F : M → M := fun a => open Classical in if a = ξ₁ then ξ₂ else ζ₂
        have hF : DefFn1 M F :=
          (((Def2.of_def1_left (Def1.eq_const ξ₁)).and (DefFn1.const ξ₂)).or
            ((Def2.of_def1_left (Def1.eq_const ξ₁).not).and (DefFn1.const ζ₂))).iff_of_equiv fun a y => by
            dsimp only [F]; by_cases ha : a = ξ₁ <;> simp [ha]
        have hf : IsBijM (mkFuncM (pairM ξ₁ ζ₁) hF) (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂) := by
          have hFr : ∀ a : M, a ∈ₘ pairM ξ₁ ζ₁ → F a ∈ₘ pairM ξ₂ ζ₂ := fun a _ => by dsimp only [F]; split_ifs <;> exact mem_pairM.mpr (by tauto)
          have hF1 : (mkFuncM (pairM ξ₁ ζ₁) hF ⬝ₘ ξ₁) = ξ₂ := by rw [appM_mkFuncM hF hFr (mem_pairM.mpr (Or.inl rfl))]; dsimp only [F]; simp
          have hF2 : (mkFuncM (pairM ξ₁ ζ₁) hF ⬝ₘ ζ₁) = ζ₂ := by rw [appM_mkFuncM hF hFr (mem_pairM.mpr (Or.inr rfl))]; dsimp only [F]; simp [h1'.symm]
          refine ⟨⟨isFuncM_mkFuncM hF hFr, fun a ha b hb heq => ?_⟩, fun y hy => ?_⟩
          · rcases mem_pairM.mp ha with rfl | rfl <;> rcases mem_pairM.mp hb with rfl | rfl
            · rfl
            · rw [hF1, hF2] at heq; exact (h2' heq).elim
            · rw [hF2, hF1] at heq; exact (h2' heq.symm).elim
            · rfl
          · rcases mem_pairM.mp hy with rfl | rfl
            · exact ⟨ξ₁, mem_pairM.mpr (Or.inl rfl), hF1⟩
            · exact ⟨ζ₁, mem_pairM.mpr (Or.inr rfl), hF2⟩
        exact cardM_eq_iff.mpr ⟨_, hf⟩
      have hcard_s : ∀ a b : M, cardM (singM a) = cardM (singM b) := fun a b => cardM_eq_iff.mpr ⟨mkFuncM (singM a) (DefFn1.const b),
        ⟨isFuncM_mkFuncM (DefFn1.const b) (fun _ _ => mem_singM.mpr rfl),
         fun x hx y hy _ => (mem_singM.mp hx).trans (mem_singM.mp hy).symm⟩,
        fun y hy => ⟨a, mem_singM.mpr rfl, (appM_mkFuncM (DefFn1.const b) (fun _ _ => mem_singM.mpr rfl) (mem_singM.mpr rfl)).trans (mem_singM.mp hy).symm⟩⟩
      have hpeq := hh_eq_evalIso (pairM ξ₁ ζ₁) (pairM ξ₂ ζ₂) gp (pairM_mem_subLe2M hξ₁ hζ₁) (pairM_mem_subLe2M hξ₂ hζ₂) hcard_p hgp_bij hgp_inc
      have hξeq := hh_eq_evalIso (singM ξ₁) (singM ξ₂) gξ (singM_mem_subLe2M hξ₁) (singM_mem_subLe2M hξ₂) (hcard_s ξ₁ ξ₂) hgξ_bij hgξ_inc
      have hζeq := hh_eq_evalIso (singM ζ₁) (singM ζ₂) gζ (singM_mem_subLe2M hζ₁) (singM_mem_subLe2M hζ₂) (hcard_s ζ₁ ζ₂) hgζ_bij hgζ_inc
      have hsp := evalIsoM_spec hκ hH₁_sub_κ hT_ops hProj hComp hHom (hGen_H₁ _ (pairM_mem_subLe2M hξ₁ hζ₁)) (hGen_H₁ _ (pairM_mem_subLe2M hξ₂ hζ₂)) hgp_bij hgp_inc
      have hsξ := evalIsoM_spec hκ hH₁_sub_κ hT_ops hProj hComp hHom (hGen_H₁ _ (singM_mem_subLe2M hξ₁)) (hGen_H₁ _ (singM_mem_subLe2M hξ₂)) hgξ_bij hgξ_inc
      have hsζ := evalIsoM_spec hκ hH₁_sub_κ hT_ops hProj hComp hHom (hGen_H₁ _ (singM_mem_subLe2M hζ₁)) (hGen_H₁ _ (singM_mem_subLe2M hζ₂)) hgζ_bij hgζ_inc
      constructor
      · intro x hx
        rw [hN_app _ (singM_mem_subLe2M hξ₁)] at hx
        rcases (mem_evalTM hT_ops (subM_trans (hGen_H₁ _ (singM_mem_subLe2M hξ₁)) hH₁_sub_κ)).mp hx with ⟨p, hpT, u, hu, rfl⟩
        have hu_p : u ∈ₘ incTuplesM (fstM p) (Gen (pairM ξ₁ ζ₁)) := by
          obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hu
          have hsub : Gen (singM ξ₁) ⊆ₘ Gen (pairM ξ₁ ζ₁) := by rw [hGen_sing, hGen_pair]; exact fun z hz => mem_unionM.mpr (Or.inl hz)
          exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y hy⟩,
            fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hf.2 i hi; exact ⟨y, hsub y hy, hiy, huniq⟩⟩, hinc⟩
        rw [hpeq, hξeq, hsp.2.1 p u hpT hu_p, hsξ.2.1 p u hpT hu]
        congr 1
        have hcomp_eq : compM gp u (fstM p) = compM gξ u (fstM p) := by
          have hf1 := isFuncM_compM (mem_incTuplesM.mp hu_p).1 hgp_bij.1.1
          have hf2 := isFuncM_compM (mem_incTuplesM.mp hu).1 hgξ_bij.1.1
          have hf2' : IsFuncM (compM gξ u (fstM p)) (fstM p) (Gen (pairM ξ₂ ζ₂)) := by
            have hsub : Gen (singM ξ₂) ⊆ₘ Gen (pairM ξ₂ ζ₂) := by rw [hGen_sing, hGen_pair]; exact fun z hz => mem_unionM.mpr (Or.inl hz)
            exact ⟨fun r hr => by rcases mem_prodM.mp (hf2.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y hy⟩,
              fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hf2.2 i hi; exact ⟨y, hsub y hy, hiy, huniq⟩⟩
          apply func_extM hf1 hf2'
          intro i hi
          rw [appM_compM (mem_incTuplesM.mp hu_p).1 hgp_bij.1.1 hi, appM_compM (mem_incTuplesM.mp hu).1 hgξ_bij.1.1 hi]
          have hy := appM_mem (mem_incTuplesM.mp hu).1 hi
          rw [hGen_sing] at hy
          rcases mem_unionM.mp hy with h0 | h1'
          · rw [hgp_I₀ _ h0, hgξ_I₀ _ h0]
          · rcases mem_ranM.mp h1' with ⟨n, hn⟩
            have hnω := (opairM_mem_prodM.mp ((mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ₁ hξ₁).1)).1 _ hn)).1
            have hyeq := appM_eq_of_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ₁ hξ₁).1)) hn
            rw [← hyeq, hgp_ξ n hnω, hgξ_ξ n hnω]
        rw [hcomp_eq]
      · intro x hx
        rw [hN_app _ (singM_mem_subLe2M hζ₁)] at hx
        rcases (mem_evalTM hT_ops (subM_trans (hGen_H₁ _ (singM_mem_subLe2M hζ₁)) hH₁_sub_κ)).mp hx with ⟨p, hpT, u, hu, rfl⟩
        have hu_p : u ∈ₘ incTuplesM (fstM p) (Gen (pairM ξ₁ ζ₁)) := by
          obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hu
          have hsub : Gen (singM ζ₁) ⊆ₘ Gen (pairM ξ₁ ζ₁) := by
            rw [hGen_sing, hGen_pair]; exact fun z hz => (mem_unionM.mp hz).elim (fun h0 => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl h0)))) (fun h1' => mem_unionM.mpr (Or.inr h1'))
          exact mem_incTuplesM.mpr ⟨⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y hy⟩,
            fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hf.2 i hi; exact ⟨y, hsub y hy, hiy, huniq⟩⟩, hinc⟩
        rw [hpeq, hζeq, hsp.2.1 p u hpT hu_p, hsζ.2.1 p u hpT hu]
        congr 1
        have hcomp_eq : compM gp u (fstM p) = compM gζ u (fstM p) := by
          have hf1 := isFuncM_compM (mem_incTuplesM.mp hu_p).1 hgp_bij.1.1
          have hf2 := isFuncM_compM (mem_incTuplesM.mp hu).1 hgζ_bij.1.1
          have hf2' : IsFuncM (compM gζ u (fstM p)) (fstM p) (Gen (pairM ξ₂ ζ₂)) := by
            have hsub : Gen (singM ζ₂) ⊆ₘ Gen (pairM ξ₂ ζ₂) := by
              rw [hGen_sing, hGen_pair]; exact fun z hz => (mem_unionM.mp hz).elim (fun h0 => mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl h0)))) (fun h1' => mem_unionM.mpr (Or.inr h1'))
            exact ⟨fun r hr => by rcases mem_prodM.mp (hf2.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y hy⟩,
              fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hf2.2 i hi; exact ⟨y, hsub y hy, hiy, huniq⟩⟩
          apply func_extM hf1 hf2'
          intro i hi
          rw [appM_compM (mem_incTuplesM.mp hu_p).1 hgp_bij.1.1 hi, appM_compM (mem_incTuplesM.mp hu).1 hgζ_bij.1.1 hi]
          have hy := appM_mem (mem_incTuplesM.mp hu).1 hi
          rw [hGen_sing] at hy
          rcases mem_unionM.mp hy with h0 | h1'
          · rw [hgp_I₀ _ h0, hgζ_I₀ _ h0]
          · rcases mem_ranM.mp h1' with ⟨n, hn⟩
            have hnω := (opairM_mem_prodM.mp ((mem_funsM.mp (appM_mem hB_fn (hsh_mem ζ₁ hζ₁).1)).1 _ hn)).1
            have hyeq := appM_eq_of_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ζ₁ hζ₁).1)) hn
            rw [← hyeq, hgp_ζ n hnω, hgζ_ζ n hnω]
        rw [hcomp_eq]
  -- Step 9: `θ_ξ = min(N_{ {ξ} } \ N_∅)`, `θ_ζ = min(N_{ {ξ, ζ} } \ N_{ {ξ} })`, and `h_{{ξ},{ζ}}(θ_ξ) = θ_ζ`!
  have hθ_min_sing : ∀ ξ : M, ξ ∈ₘ ω₁ →
      (θ ⬝ₘ ξ) ∈ₘ (N ⬝ₘ singM ξ) ∧ ¬ ((θ ⬝ₘ ξ) ∈ₘ (N ⬝ₘ emptyM M)) ∧
      (∀ y : M, y ∈ₘ (N ⬝ₘ emptyM M) → y ∈ₘ (θ ⬝ₘ ξ)) ∧
      (∀ x : M, x ∈ₘ (N ⬝ₘ singM ξ) → ¬ (x ∈ₘ (N ⬝ₘ emptyM M)) → (θ ⬝ₘ ξ) ⊆ₘ x) := fun ξ hξ => by
    have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
    rw [hN_app _ (singM_mem_subLe2M hξ), hN_app _ (emptyM_mem_subLe2M ω₁), hθ_app ξ hξ]
    have hθ_H₁ : ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) ∈ₘ H₁ :=
      appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ).1)) (natToM_mem_omegaM 0)
    have hθ_in_Gen : ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) ∈ₘ Gen (singM ξ) := by
      rw [hGen_sing]; exact mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ).1)) (natToM_mem_omegaM 0)⟩))
    have hθ_in_N : ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) ∈ₘ evalTM κ T (Gen (singM ξ)) :=
      (evalTM_props hκ hω₁_sub_κ hT_ops hT_card hProj hConst hComp
        (subM_trans (hGen_H₁ _ (singM_mem_subLe2M hξ)) hH₁_sub_κ) (hGen_card _ (singM_mem_subLe2M hξ))).2.1 _ hθ_in_Gen
    have hbelow : ∀ y : M, y ∈ₘ evalTM κ T (Gen (emptyM M)) → y ∈ₘ ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) := fun y hy => by
      rw [hGen_empty] at hy
      rcases (mem_evalTM hT_ops (subM_trans (hBlock_H₁ _ h0ω₁) hH₁_sub_κ)).mp hy with ⟨p, hpT, u, hu, rfl⟩
      have hu_lt : u ∈ₘ funsM (fstM p) ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) := by
        obtain ⟨hf, _⟩ := mem_incTuplesM.mp hu
        have hI₀_lt : ∀ z : M, z ∈ₘ I₀ → z ∈ₘ ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) := fun z hz =>
          hBlock_ord_lt _ _ h0ω₁ (hsh_mem ξ hξ).1 (hsh_mem ξ hξ).2 z _ hz
            (mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ).1)) (natToM_mem_omegaM 0)⟩)
        exact mem_funsM.mpr ⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, z, hz, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hI₀_lt z hz⟩,
          fun i hi => by obtain ⟨z, hz, hiz, huniq⟩ := hf.2 i hi; exact ⟨z, hI₀_lt z hz, hiz, huniq⟩⟩
      exact (hH₁_cl _ hθ_H₁).2.2 p hpT u hu_lt
    refine ⟨hθ_in_N, fun hmem => mem_irreflM _ (hbelow _ hmem), hbelow, fun x hx hnot => ?_⟩
    have hx_ord : IsOrdinalM x := isOrdinalM_mem hκ.1.1 ((mem_sepM (def1_evalTM T _)).mp hx).1
    have hθ_ord : IsOrdinalM ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) := isOrdinalM_mem hκ.1.1 (hH₁_sub_κ _ hθ_H₁)
    rcases ord_trichotomy hθ_ord hx_ord with hlt | heq | hgt
    · exact hx_ord.1 _ hlt
    · exact heq ▸ subM_refl _
    · exfalso; apply hnot
      rw [hGen_sing] at hx; rw [hGen_empty]
      have hb₀ : ∀ b : M, b ∈ₘ blockOf ξ → ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) ⊆ₘ b := fun b hb => by
        rcases mem_ranM.mp hb with ⟨n, hn⟩
        have hfn := mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ).1)
        have hnω := (opairM_mem_prodM.mp (hfn.1 _ hn)).1
        rw [← appM_eq_of_mem hfn hn]
        rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hnω) with hlt' | heq' | hgt'
        · exact (isOrdinalM_mem hκ.1.1 (hH₁_sub_κ _ (appM_mem hfn hnω))).1 _
            ((mem_incTuplesM.mp (hB_inc (sh ξ) (hsh_mem ξ hξ).1)).2 (emptyM M) n (natToM_mem_omegaM 0) hnω hlt')
        · rw [heq']; exact subM_refl _
        · exact (notMem_emptyM _ hgt').elim
      exact regressive_below_block hκ hH₁_sub_κ hT_ops hReg
        (hBlock_H₁ _ h0ω₁) (hBlock_H₁ _ (hsh_mem ξ hξ).1)
        (hBlock_inc_κ _ h0ω₁) (subM_refl I₀) (hBlock_cof _ h0ω₁)
        (hBlock_ord_lt _ _ h0ω₁ (hsh_mem ξ hξ).1 (hsh_mem ξ hξ).2) hb₀ hx hgt
  have hθ_min_pair : ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ → ξ ∈ₘ ζ →
      (θ ⬝ₘ ζ) ∈ₘ (N ⬝ₘ pairM ξ ζ) ∧ ¬ ((θ ⬝ₘ ζ) ∈ₘ (N ⬝ₘ singM ξ)) ∧
      (∀ y : M, y ∈ₘ (N ⬝ₘ singM ξ) → y ∈ₘ (θ ⬝ₘ ζ)) ∧
      (∀ x : M, x ∈ₘ (N ⬝ₘ pairM ξ ζ) → ¬ (x ∈ₘ (N ⬝ₘ singM ξ)) → (θ ⬝ₘ ζ) ⊆ₘ x) := fun ξ ζ hξ hζ hlt => by
    have h0ω₁ : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ (natToM_mem_omegaM 0)
    rw [hN_app _ (pairM_mem_subLe2M hξ hζ), hN_app _ (singM_mem_subLe2M hξ), hθ_app ζ hζ]
    have hθ_H₁ : ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) ∈ₘ H₁ :=
      appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ζ hζ).1)) (natToM_mem_omegaM 0)
    have hθ_in_Gen : ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) ∈ₘ Gen (pairM ξ ζ) := by
      rw [hGen_pair]; exact mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ζ hζ).1)) (natToM_mem_omegaM 0)⟩))
    have hθ_in_N : ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) ∈ₘ evalTM κ T (Gen (pairM ξ ζ)) :=
      (evalTM_props hκ hω₁_sub_κ hT_ops hT_card hProj hConst hComp
        (subM_trans (hGen_H₁ _ (pairM_mem_subLe2M hξ hζ)) hH₁_sub_κ) (hGen_card _ (pairM_mem_subLe2M hξ hζ))).2.1 _ hθ_in_Gen
    have hbelow : ∀ y : M, y ∈ₘ evalTM κ T (Gen (singM ξ)) → y ∈ₘ ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) := fun y hy => by
      rcases (mem_evalTM hT_ops (subM_trans (hGen_H₁ _ (singM_mem_subLe2M hξ)) hH₁_sub_κ)).mp hy with ⟨p, hpT, u, hu, rfl⟩
      have hGen_lt : ∀ z : M, z ∈ₘ Gen (singM ξ) → z ∈ₘ ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) := fun z hz => by
        rw [hGen_sing] at hz
        have hmem_ζ : ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) ∈ₘ blockOf ζ :=
          mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ζ hζ).1)) (natToM_mem_omegaM 0)⟩
        exact (mem_unionM.mp hz).elim
          (fun h0 => hBlock_ord_lt _ _ h0ω₁ (hsh_mem ζ hζ).1 (hsh_mem ζ hζ).2 z _ h0 hmem_ζ)
          (fun h1 => hBlock_ord_lt _ _ (hsh_mem ξ hξ).1 (hsh_mem ζ hζ).1 (hsh_mono ξ ζ hξ hζ hlt) z _ h1 hmem_ζ)
      have hu_lt : u ∈ₘ funsM (fstM p) ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) := by
        obtain ⟨hf, _⟩ := mem_incTuplesM.mp hu
        exact mem_funsM.mpr ⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, z, hz, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hGen_lt z hz⟩,
          fun i hi => by obtain ⟨z, hz, hiz, huniq⟩ := hf.2 i hi; exact ⟨z, hGen_lt z hz, hiz, huniq⟩⟩
      exact (hH₁_cl _ hθ_H₁).2.2 p hpT u hu_lt
    refine ⟨hθ_in_N, fun hmem => mem_irreflM _ (hbelow _ hmem), hbelow, fun x hx hnot => ?_⟩
    have hx_ord : IsOrdinalM x := isOrdinalM_mem hκ.1.1 ((mem_sepM (def1_evalTM T _)).mp hx).1
    have hθ_ord : IsOrdinalM ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) := isOrdinalM_mem hκ.1.1 (hH₁_sub_κ _ hθ_H₁)
    rcases ord_trichotomy hθ_ord hx_ord with hlt' | heq | hgt
    · exact hx_ord.1 _ hlt'
    · exact heq ▸ subM_refl _
    · exfalso; apply hnot
      rw [hGen_pair] at hx; rw [hGen_sing]
      have hA₀_H₁ : (I₀ ∪ₘ blockOf ξ) ⊆ₘ H₁ := fun z hz =>
        (mem_unionM.mp hz).elim (hBlock_H₁ _ h0ω₁ z) (hBlock_H₁ _ (hsh_mem ξ hξ).1 z)
      have hA₀_cof : ∀ y : M, y ∈ₘ (I₀ ∪ₘ blockOf ξ) → ∃ n : M, n ∈ₘ ω ∧ y ∈ₘ ((B ⬝ₘ sh ξ) ⬝ₘ n) := fun y hy => by
        rcases mem_unionM.mp hy with h0 | h1
        · exact ⟨emptyM M, natToM_mem_omegaM 0, hBlock_ord_lt _ _ h0ω₁ (hsh_mem ξ hξ).1 (hsh_mem ξ hξ).2 y _ h0
            (mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ).1)) (natToM_mem_omegaM 0)⟩)⟩
        · exact hBlock_cof _ (hsh_mem ξ hξ).1 y h1
      have h01 : ∀ y z : M, y ∈ₘ (I₀ ∪ₘ blockOf ξ) → z ∈ₘ blockOf ζ → y ∈ₘ z := fun y z hy hz =>
        (mem_unionM.mp hy).elim
          (fun h0 => hBlock_ord_lt _ _ h0ω₁ (hsh_mem ζ hζ).1 (hsh_mem ζ hζ).2 y z h0 hz)
          (fun h1 => hBlock_ord_lt _ _ (hsh_mem ξ hξ).1 (hsh_mem ζ hζ).1 (hsh_mono ξ ζ hξ hζ hlt) y z h1 hz)
      have hb₀ : ∀ b : M, b ∈ₘ blockOf ζ → ((B ⬝ₘ sh ζ) ⬝ₘ emptyM M) ⊆ₘ b := fun b hb => by
        rcases mem_ranM.mp hb with ⟨n, hn⟩
        have hfn := mem_funsM.mp (appM_mem hB_fn (hsh_mem ζ hζ).1)
        have hnω := (opairM_mem_prodM.mp (hfn.1 _ hn)).1
        rw [← appM_eq_of_mem hfn hn]
        rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal hnω) with hlt'' | heq' | hgt'
        · exact (isOrdinalM_mem hκ.1.1 (hH₁_sub_κ _ (appM_mem hfn hnω))).1 _
            ((mem_incTuplesM.mp (hB_inc (sh ζ) (hsh_mem ζ hζ).1)).2 (emptyM M) n (natToM_mem_omegaM 0) hnω hlt'')
        · rw [heq']; exact subM_refl _
        · exact (notMem_emptyM _ hgt').elim
      exact regressive_below_block hκ hH₁_sub_κ hT_ops hReg
        hA₀_H₁ (hBlock_H₁ _ (hsh_mem ζ hζ).1)
        (hBlock_inc_κ _ (hsh_mem ξ hξ).1) (fun z hz => mem_unionM.mpr (Or.inr hz)) hA₀_cof
        h01 hb₀ hx hgt
  have hh_θ : ∀ ξ ζ : M, ξ ∈ₘ ω₁ → ζ ∈ₘ ω₁ →
      ((h ⬝ₘ opairM (singM ξ) (singM ζ)) ⬝ₘ (θ ⬝ₘ ξ)) = (θ ⬝ₘ ζ) := fun ξ ζ hξ hζ => by
    obtain ⟨g, hgb, _, hg_app, hgi⟩ := hGen_sing_bij ξ ζ hξ hζ
    have hcard_s : cardM (singM ξ) = cardM (singM ζ) := cardM_eq_iff.mpr ⟨mkFuncM (singM ξ) (DefFn1.const ζ),
      ⟨isFuncM_mkFuncM (DefFn1.const ζ) (fun _ _ => mem_singM.mpr rfl),
       fun x hx y hy _ => (mem_singM.mp hx).trans (mem_singM.mp hy).symm⟩,
      fun y hy => ⟨ξ, mem_singM.mpr rfl, (appM_mkFuncM (DefFn1.const ζ) (fun _ _ => mem_singM.mpr rfl) (mem_singM.mpr rfl)).trans (mem_singM.mp hy).symm⟩⟩
    have hspec := evalIsoM_spec hκ hH₁_sub_κ hT_ops hProj hComp hHom (hGen_H₁ _ (singM_mem_subLe2M hξ)) (hGen_H₁ _ (singM_mem_subLe2M hζ)) hgb hgi
    rw [hh_eq_evalIso (singM ξ) (singM ζ) g (singM_mem_subLe2M hξ) (singM_mem_subLe2M hζ) hcard_s hgb hgi,
        hθ_app ξ hξ, hθ_app ζ hζ]
    obtain ⟨pr, hprT, hpr_app⟩ := hProj (natToM M 1) (emptyM M) (natToM_mem_omegaM 1) (mem_succOrdM.mpr (Or.inl rfl))
    have h01 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
    let u := mkFuncM (natToM M 1) (DefFn1.const ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M))
    have hθ_in_Gen : ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) ∈ₘ Gen (singM ξ) := by
      rw [hGen_sing]; exact mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨emptyM M, opairM_appM_mem (mem_funsM.mp (appM_mem hB_fn (hsh_mem ξ hξ).1)) (natToM_mem_omegaM 0)⟩))
    have hu_inc : u ∈ₘ incTuplesM (natToM M 1) (Gen (singM ξ)) := mem_incTuplesM.mpr
      ⟨isFuncM_mkFuncM (DefFn1.const _) (fun _ _ => hθ_in_Gen),
       fun i j hi hj hij => by
         rcases mem_succOrdM.mp hi with rfl | h; rcases mem_succOrdM.mp hj with rfl | h'
         · exact (mem_irreflM _ hij).elim
         · exact (notMem_emptyM _ h').elim
         · exact (notMem_emptyM _ h).elim⟩
    have hu_κ : u ∈ₘ funsM (natToM M 1) κ := mem_funsM.mpr (isFuncM_mkFuncM (DefFn1.const _) (fun _ _ => hH₁_sub_κ _ (hGen_H₁ _ (singM_mem_subLe2M hξ) _ hθ_in_Gen)))
    have hgu_κ : compM g u (natToM M 1) ∈ₘ funsM (natToM M 1) κ := by
      have hc := isFuncM_compM (mem_incTuplesM.mp hu_inc).1 hgb.1.1
      exact mem_funsM.mpr ⟨fun r hr => by rcases mem_prodM.mp (hc.1 r hr) with ⟨i, hi, y, hy, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hH₁_sub_κ y (hGen_H₁ _ (singM_mem_subLe2M hζ) y hy)⟩,
        fun i hi => by obtain ⟨y, hy, hiy, huniq⟩ := hc.2 i hi; exact ⟨y, hH₁_sub_κ y (hGen_H₁ _ (singM_mem_subLe2M hζ) y hy), hiy, huniq⟩⟩
    have hu0 : (u ⬝ₘ emptyM M) = ((B ⬝ₘ sh ξ) ⬝ₘ emptyM M) := appM_mkFuncM (DefFn1.const _) (fun _ _ => hθ_in_Gen) h01
    have h1 := hspec.2.1 (opairM (natToM M 1) pr) u hprT (by rw [fstM_opairM]; exact hu_inc)
    rw [fstM_opairM, sndM_opairM, hpr_app u hu_κ, hpr_app _ hgu_κ,
        appM_compM (mem_incTuplesM.mp hu_inc).1 hgb.1.1 h01, hu0, hg_app (emptyM M) (natToM_mem_omegaM 0)] at h1
    exact h1
  exact ⟨δ, θ, N, h, hδ_in_C, hα₀_lt_δ,
    hδ_κ, hδ_lim, hθ_fn, hθ_inc, hθ_cof, hN_fn, hN_props, hN_inter,
    hh_main, hh_id, hh_comp, hh_compat, hθ_min_sing, hθ_min_pair, hh_θ⟩

end Shelah88

end Erdos474

