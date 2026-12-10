/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos598.Constructible.PosConsistency
public import Erdos598.I1.I1Model
public import Erdos598.Levy.Collapse

/-!
# Direction 2: Negative Relative Consistency from `I1` and Independence of Erdős #598

Combines the internal rank-into-rank analysis (`I1Model.bounded_range_partition`) with the
Levy collapse `Col(ω₁, < κ₀)` (`Levy.Collapse`) and cardinal preservation (`Forcing.Cardinals`):

1. `levyExt_kappa598M_eq`: in `M[G]` for `ℙ = levyCollPoset (omega1M M) E.crit`,
   `kappa598M (ForcingExt ℙ hG) = embedG ℙ hG E.crit` (`2^{ℵ₀} = ω₁` and `(2^{ℵ₀})⁺ = κ₀`).
2. `levyExt_not_E598M` / `levyExt_models_not_E598`: `M[G] ⊨ ∼ E598_sentence` (witnessed by
   `m = embedG E.lam`, using `κ₀`-cc covering + `ω₁`-closure + `I1` bounded-range partition).
3. `erdos598_consistent_neg`: `Consistent (insert I1_sentence ZFC) → Consistent (insert (∼ E598_sentence) ZFC)`.
4. `erdos598_not_provable`: `Consistent (insert I1_sentence ZFC) → ¬ (ZFC ⊨ᵇ E598_sentence)`.
5. `erdos598_independent`: `Consistent (insert I1_sentence ZFC) → ¬ (ZFC ⊨ᵇ E598_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E598_sentence)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos598
namespace Levy

open L_ZFC Model Forcing I1 Constructible

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Small `embedG` Preservation Helpers -/

private lemma embedG_isInjM (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {f X Y : M} (hf : IsInjM f X Y) :
    IsInjM (embedG ℙ hG f) (embedG ℙ hG X) (embedG ℙ hG Y) := by
  refine ⟨(embedG_isFuncM ℙ hG).mpr hf.1, fun a₁' ha₁' a₂' ha₂' heq => ?_⟩
  rcases (mem_embedG_iff ℙ hG a₁' X).mp ha₁' with ⟨a₁, ha₁, rfl⟩
  rcases (mem_embedG_iff ℙ hG a₂' X).mp ha₂' with ⟨a₂, ha₂, rfl⟩
  rw [embedG_appM ℙ hG hf.1 ha₁, embedG_appM ℙ hG hf.1 ha₂] at heq
  rw [hf.2 a₁ ha₁ a₂ ha₂ ((embedG_inj ℙ hG).mp heq)]

private lemma embedG_cardLeM (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {X Y : M} (h : CardLeM X Y) :
    CardLeM (embedG ℙ hG X) (embedG ℙ hG Y) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨embedG ℙ hG f, embedG_isInjM ℙ hG hf⟩

private lemma embedG_cardEqM (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {X Y : M} (h : CardEqM X Y) :
    CardEqM (embedG ℙ hG X) (embedG ℙ hG Y) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨embedG ℙ hG f, (embedG_isBijM ℙ hG).mpr hf⟩

private lemma embedG_ranM (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {f X Y : M} (hf : IsFuncM f X Y) :
    embedG ℙ hG (ranM f) = ranM (embedG ℙ hG f) := by
  apply extM; intro y'
  rw [mem_embedG_iff ℙ hG, mem_ranM]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases mem_ranM.mp hy with ⟨x, hxy⟩
    exact ⟨embedG ℙ hG x, embedG_opairM ℙ hG x y ▸ (embedG_mem_iff ℙ hG).mpr hxy⟩
  · rintro ⟨x', hx'y'⟩
    rcases (mem_embedG_iff ℙ hG (opairM x' y') f).mp hx'y' with ⟨p, hpf, hpeq⟩
    rcases mem_prodM.mp (hf.1 p hpf) with ⟨x, _, y, _, rfl⟩
    rw [embedG_opairM] at hpeq
    obtain ⟨_, hy_eq⟩ := opairM_inj hpeq
    exact ⟨y, mem_ranM.mpr ⟨x, hpf⟩, hy_eq⟩

/-! ### 2. Cardinal Arithmetic in the Levy Collapse Extension -/

/-- In the Levy collapse extension by `Col(ω₁, < E.crit)`, we have `2^{ℵ₀} = ω₁` and
`kappa598M (ForcingExt ℙ hG) = embedG ℙ hG E.crit`. -/
theorem levyExt_kappa598M_eq [Countable M] (E : I1EmbeddingM M)
    {G : Set M} (hG : IsGenericFilter (levyCollPoset (omega1M M) E.crit) G) :
    kappa598M (ForcingExt (levyCollPoset (omega1M M) E.crit) hG) =
      embedG (levyCollPoset (omega1M M) E.crit) hG E.crit := by
  set ω₁ := omega1M M
  set κ₀ := E.crit
  set ℙ := levyCollPoset ω₁ κ₀
  have hcl : IsKappaClosedM ℙ ω₁ := levyCollPoset_isKappaClosed κ₀
  have hcc : IsKappaCCM ℙ κ₀ :=
    levyCollPoset_isKappaCC E.crit_isRegularCard (fun _ h => E.crit_strongLimit h) E.omega_lt_crit
  have hω₁_lt_κ₀ : ω₁ ∈ₘ κ₀ :=
    omega1M_mem_of_strongLimit E.crit_isRegularCard.1.1 (fun _ h => E.crit_strongLimit h) E.omega_lt_crit
  -- 1. `ω₁` and `κ₀` are preserved as cardinals in `ForcingExt ℙ hG`.
  have hω₁_card : IsCardinalM (embedG ℙ hG ω₁) :=
    kappaClosed_preserves_cardinals_le ℙ hG hcl omega1M_isInfCardinal.1 (subM_refl _)
  have hκ₀_card : IsCardinalM (embedG ℙ hG κ₀) :=
    kappaCC_preserves_cardinals_ge ℙ hG hcc E.crit_isRegularCard E.crit_isRegularCard.1.1 (subM_refl _)
  -- 2. `𝒫(ω)` has no new elements in `ForcingExt ℙ hG` (by `ω₁`-closure).
  have hPω_eq : powersetM (omegaM (ForcingExt ℙ hG)) = embedG ℙ hG (powersetM (omegaM M)) := by
    apply extM; intro X
    rw [mem_powersetM, mem_embedG_iff ℙ hG]
    constructor
    · intro hX
      rw [← embedG_omegaM ℙ hG] at hX
      obtain ⟨A, hA, rfl⟩ := kappaClosed_no_new_bounded_subset ℙ hG hcl omegaM_isOrdinal omegaM_mem_omega1M hX
      exact ⟨A, mem_powersetM.mpr hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      rw [← embedG_omegaM ℙ hG]
      exact (embedG_subM ℙ hG).mpr (mem_powersetM.mp hA)
  -- 3. `cardM (𝒫(ω)) = embedG ℙ hG ω₁` in `ForcingExt ℙ hG`.
  have hcP_eq : cardM (powersetM (omegaM (ForcingExt ℙ hG))) = embedG ℙ hG ω₁ := by
    have hP_lt_κ₀ : cardM (powersetM (omegaM M)) ∈ₘ κ₀ := by
      have h := cardM_lt_iff.mpr (E.crit_strongLimit E.omega_lt_crit)
      rwa [cardM_eq_self E.crit_isRegularCard.1.1] at h
    have hle_ω₁ : CardLeM (powersetM (omegaM (ForcingExt ℙ hG))) (embedG ℙ hG ω₁) := by
      rw [hPω_eq]
      exact cardLeM_trans
        (cardLeM_of_cardEqM (cardEqM_symm (embedG_cardEqM ℙ hG (cardM_cardEq (powersetM (omegaM M))))))
        (levyCollPoset_collapses E.crit_spec.1 hG hP_lt_κ₀)
    have hcP_sub_ω₁ : cardM (powersetM (omegaM (ForcingExt ℙ hG))) ⊆ₘ embedG ℙ hG ω₁ := by
      have h := cardM_le_iff.mpr hle_ω₁
      rwa [cardM_eq_self hω₁_card] at h
    have hω_lt_cP : omegaM (ForcingExt ℙ hG) ∈ₘ cardM (powersetM (omegaM (ForcingExt ℙ hG))) := by
      have h := cardM_lt_iff.mpr (cantorM_cardLt (omegaM (ForcingExt ℙ hG)))
      rwa [cardM_eq_self omegaM_isCardinal] at h
    have hω₁_sub_cP : embedG ℙ hG ω₁ ⊆ₘ cardM (powersetM (omegaM (ForcingExt ℙ hG))) := by
      rcases ord_trichotomy hω₁_card.1 (cardM_isCardinal _).1 with hlt | heq | hgt
      · exact (cardM_isCardinal _).1.1 _ hlt
      · rw [heq]; exact subM_refl _
      · exfalso
        rcases (mem_embedG_iff ℙ hG _ ω₁).mp hgt with ⟨μ, hμω₁, hμeq⟩
        have hμ_card : IsCardinalM μ := embedG_isCardinalM_down ℙ hG (hμeq ▸ cardM_isCardinal _)
        have hμ_sub_ω : μ ⊆ₘ omegaM M := (succCardM_spec omegaM_isCardinal).2.2.2 μ hμω₁ hμ_card
        have hsub : cardM (powersetM (omegaM (ForcingExt ℙ hG))) ⊆ₘ omegaM (ForcingExt ℙ hG) := by
          rw [hμeq, ← embedG_omegaM ℙ hG]; exact (embedG_subM ℙ hG).mpr hμ_sub_ω
        exact mem_irreflM _ (hsub _ hω_lt_cP)
    exact extM fun z => ⟨fun hz => hcP_sub_ω₁ z hz, fun hz => hω₁_sub_cP z hz⟩
  -- 4. `IsSuccCardM (embedG ℙ hG κ₀) (embedG ℙ hG ω₁)` in `ForcingExt ℙ hG`.
  have hsucc_κ₀ : IsSuccCardM (embedG ℙ hG κ₀) (embedG ℙ hG ω₁) := by
    refine ⟨hκ₀_card, hω₁_card, (embedG_mem_iff ℙ hG).mpr hω₁_lt_κ₀, fun μ' hμ' hμ'_card => ?_⟩
    rcases (mem_embedG_iff ℙ hG μ' κ₀).mp hμ' with ⟨μ, hμκ₀, rfl⟩
    exact (cardLeM_iff_subM hμ'_card hω₁_card).mp (levyCollPoset_collapses E.crit_spec.1 hG hμκ₀)
  unfold kappa598M
  rw [hcP_eq]
  exact succCardM_unique (succCardM_spec hω₁_card) hsucc_κ₀

/-! ### 3. Failure of `E598M` in the Levy Collapse Extension -/

/-- Inside the Levy collapse extension `ForcingExt (levyCollPoset (omega1M M) E.crit) hG`,
Erdős Problem #598 fails at `m = embedG E.lam`. -/
theorem levyExt_not_E598M [Countable M] (E : I1EmbeddingM M)
    {G : Set M} (hG : IsGenericFilter (levyCollPoset (omega1M M) E.crit) G) :
    ¬ E598M (ForcingExt (levyCollPoset (omega1M M) E.crit) hG) := by
  set ω₁ := omega1M M
  set κ₀ := E.crit
  set ℙ := levyCollPoset ω₁ κ₀
  have hcl : IsKappaClosedM ℙ ω₁ := levyCollPoset_isKappaClosed κ₀
  have hcc : IsKappaCCM ℙ κ₀ :=
    levyCollPoset_isKappaCC E.crit_isRegularCard (fun _ h => E.crit_strongLimit h) E.omega_lt_crit
  have hκ_eq : kappa598M (ForcingExt ℙ hG) = embedG ℙ hG κ₀ := levyExt_kappa598M_eq E hG
  intro hE598
  -- `embedG E.lam` is infinite.
  have hlam_inf : ¬ IsFiniteM (embedG ℙ hG E.lam) := by
    intro hfin
    have hω_sub_lam : omegaM M ⊆ₘ E.lam :=
      E.hlam_lim.1.1 _ (E.hlam_lim.1.1 _ E.crit_spec.2.1 _ E.omega_lt_crit)
    have hω_le_lam' : omegaM (ForcingExt ℙ hG) ⊆ₘ embedG ℙ hG E.lam := by
      rw [← embedG_omegaM ℙ hG]; exact (embedG_subM ℙ hG).mpr hω_sub_lam
    have hω_le_card : omegaM (ForcingExt ℙ hG) ⊆ₘ cardM (embedG ℙ hG E.lam) := by
      rw [← cardM_eq_self omegaM_isCardinal]
      exact cardM_le_iff.mpr (cardLeM_of_subM hω_le_lam')
    have hcard_lt : cardM (embedG ℙ hG E.lam) ∈ₘ omegaM (ForcingExt ℙ hG) :=
      isFiniteM_iff_cardM_mem_omegaM.mp hfin
    exact mem_irreflM _ (hω_le_card _ hcard_lt)
  obtain ⟨c, hc_fn, hc_hit⟩ := hE598 (embedG ℙ hG E.lam) hlam_inf
  rw [hκ_eq] at hc_fn hc_hit
  -- Every `s ∈ bdCountSubM E.lam` embeds into `countSubM (embedG E.lam)`.
  have hbd_sub : embedG ℙ hG (bdCountSubM E.lam) ⊆ₘ countSubM (embedG ℙ hG E.lam) := by
    intro s' hs'
    rcases (mem_embedG_iff ℙ hG s' (bdCountSubM E.lam)).mp hs' with ⟨s, hs, rfl⟩
    rcases mem_countSubM.mp (mem_bdCountSubM.mp hs).1 with ⟨hs_lam, hs_cnt⟩
    refine mem_countSubM.mpr ⟨(embedG_subM ℙ hG).mpr hs_lam, ?_⟩
    rw [← embedG_omegaM ℙ hG]
    exact embedG_cardLeM ℙ hG hs_cnt
  -- Restrict `c` to `embedG (bdCountSubM E.lam)` and apply `κ₀`-cc covering!
  set c' := restrictM c (embedG ℙ hG (bdCountSubM E.lam))
  have hc'_fn : IsFuncM c' (embedG ℙ hG (bdCountSubM E.lam)) (embedG ℙ hG κ₀) :=
    isFuncM_restrict hc_fn hbd_sub
  obtain ⟨F, hF_fn, hF_lt, hF_cov⟩ := kappaCC_func_covering ℙ hG hcc hc'_fn
  -- Bound each `F ⬝ₘ s` (`|F ⬝ₘ s| < κ₀`) by an ordinal `g ⬝ₘ s ∈ₘ κ₀` using regularity of `κ₀`.
  have hBd_rel : Def2 M (fun s δ => δ ∈ₘ κ₀ ∧ (F ⬝ₘ s) ⊆ₘ δ) := by
    have hsub : Def2 M (fun s δ => (F ⬝ₘ s) ⊆ₘ δ) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM F)).and
        (Def3.of_def2_12 def2_subM.swap))).iff_of_equiv fun s δ =>
        ⟨fun ⟨_, h1, h2⟩ => by dsimp only at h1; rw [h1]; exact h2, fun h => ⟨F ⬝ₘ s, rfl, h⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const κ₀)).and hsub
  let gFn : M → M := ordMinM _ hBd_rel
  have hgFn_def : DefFn1 M gFn := defFn1_ordMinM hBd_rel
  have hgFn_spec : ∀ s : M, s ∈ₘ bdCountSubM E.lam → gFn s ∈ₘ κ₀ ∧ (F ⬝ₘ s) ⊆ₘ gFn s := by
    intro s hs
    have hFs_sub : (F ⬝ₘ s) ⊆ₘ κ₀ := mem_powersetM.mp (appM_mem hF_fn hs)
    have hFs_card_lt : cardM (F ⬝ₘ s) ∈ₘ κ₀ := by
      have h := cardM_lt_iff.mpr (hF_lt s hs)
      rwa [cardM_eq_self E.crit_isRegularCard.1.1] at h
    obtain ⟨e, he_bij⟩ := cardM_cardEq (F ⬝ₘ s)
    have he_κ₀ : IsFuncM e (cardM (F ⬝ₘ s)) κ₀ :=
      ⟨fun u hu => by
        rcases mem_prodM.mp (he_bij.1.1.1 u hu) with ⟨i, hi, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hi, hFs_sub y hy⟩,
       fun i hi => by
        obtain ⟨y, hy, hiy, huniq⟩ := he_bij.1.1.2 i hi
        exact ⟨y, hFs_sub y hy, hiy, huniq⟩⟩
    obtain ⟨δ, hδκ₀, hδbd⟩ := E.crit_isRegularCard.2 (cardM (F ⬝ₘ s)) e hFs_card_lt he_κ₀
    have hFs_sub_δ : (F ⬝ₘ s) ⊆ₘ δ := fun y hy => by
      obtain ⟨i, hi, hei⟩ := he_bij.2 y hy
      exact hei ▸ hδbd i hi
    exact (ordMinM_spec hBd_rel ⟨δ, isOrdinalM_mem E.crit_spec.1 hδκ₀, hδκ₀, hFs_sub_δ⟩).2.1
  set g := mkFuncM (bdCountSubM E.lam) hgFn_def
  have hg_fn : IsFuncM g (bdCountSubM E.lam) κ₀ :=
    isFuncM_mkFuncM hgFn_def fun s hs => (hgFn_spec s hs).1
  -- Apply the `I1` Bounded-Range Partition Theorem to `g` inside `M`!
  obtain ⟨X, γ_bd, η, hγ_lam, hX_sub, hX_eq, hη_lt, hhit_bd⟩ := E.bounded_range_partition hg_fn
  -- Inside `ForcingExt ℙ hG`, ask `c` to hit color `embedG η` on `embedG X`.
  have hX_sub_lam : X ⊆ₘ E.lam := subM_trans hX_sub (E.hlam_lim.1.1 γ_bd hγ_lam)
  obtain ⟨s', hs'_cnt, hs'_sub, hc_eq⟩ := hc_hit (embedG ℙ hG X)
    ((embedG_subM ℙ hG).mpr hX_sub_lam) (embedG_cardEqM ℙ hG hX_eq)
    (embedG ℙ hG η) ((embedG_mem_iff ℙ hG).mpr hη_lt)
  -- Pull `s' ∈ countSubM (embedG X)` back to `M` using `ω₁`-closure!
  have hs'_ground : ∃ s : M, s ∈ₘ countSubM X ∧ s' = embedG ℙ hG s := by
    by_cases hse : s' = emptyM (ForcingExt ℙ hG)
    · refine ⟨emptyM M, mem_countSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim,
        cardLeM_of_subM fun _ h => (notMem_emptyM _ h).elim⟩, ?_⟩
      rw [embedG_emptyM, hse]
    · have hne : ∃ a : ForcingExt ℙ hG, a ∈ₘ s' := by
        by_contra hnone; push Not at hnone; exact hse (eq_emptyM_iff.mpr hnone)
      have hs'_le_ω : CardLeM s' (omegaM (ForcingExt ℙ hG)) := (mem_countSubM.mp hs'_cnt).2
      obtain ⟨f', hf'_fn, hf'_surj⟩ := exists_surj_of_cardLeM hs'_le_ω hne
      have hf'_to_X : IsFuncM f' (embedG ℙ hG (omegaM M)) (embedG ℙ hG X) := by
        rw [embedG_omegaM ℙ hG]
        exact ⟨fun u hu => by
            rcases mem_prodM.mp (hf'_fn.1 u hu) with ⟨n, hn, y, hy, rfl⟩
            exact opairM_mem_prodM.mpr ⟨hn, hs'_sub y hy⟩,
          fun n hn => by
            obtain ⟨y, hy, hny, huniq⟩ := hf'_fn.2 n hn
            exact ⟨y, hs'_sub y hy, hny, huniq⟩⟩
      obtain ⟨f, hf_fn, hfeq⟩ := kappaClosed_no_new_seq ℙ hG hcl omegaM_isOrdinal omegaM_mem_omega1M hf'_to_X
      set s := ranM f
      have hs_sub_X : s ⊆ₘ X := fun y hy => by
        rcases mem_ranM.mp hy with ⟨n, hny⟩
        exact (opairM_mem_prodM.mp (hf_fn.1 _ hny)).2
      have hs_cnt : CardLeM s (omegaM M) := by
        have hf_ran : IsFuncM f (omegaM M) s :=
          ⟨fun u hu => by
              rcases mem_prodM.mp (hf_fn.1 u hu) with ⟨n, hn, y, _, rfl⟩
              exact opairM_mem_prodM.mpr ⟨hn, mem_ranM.mpr ⟨n, hu⟩⟩,
            fun n hn => by
              obtain ⟨y, _, hny, huniq⟩ := hf_fn.2 n hn
              exact ⟨y, mem_ranM.mpr ⟨n, hny⟩, hny, huniq⟩⟩
        exact cardLeM_of_surj hf_ran fun y hy => by
          rcases mem_ranM.mp hy with ⟨n, hny⟩
          exact ⟨n, (opairM_mem_prodM.mp (hf_fn.1 _ hny)).1, appM_eq_of_mem hf_ran hny⟩
      have hs'_eq : s' = embedG ℙ hG s := by
        rw [embedG_ranM ℙ hG hf_fn, ← hfeq]
        refine extM fun y => ⟨fun hy => ?_, fun hy => ?_⟩
        · obtain ⟨n, hn, hfn⟩ := hf'_surj y hy
          exact mem_ranM.mpr ⟨n, hfn ▸ opairM_appM_mem hf'_fn hn⟩
        · rcases mem_ranM.mp hy with ⟨n, hny⟩
          exact (opairM_mem_prodM.mp (hf'_fn.1 _ hny)).2
      exact ⟨s, mem_countSubM.mpr ⟨hs_sub_X, hs_cnt⟩, hs'_eq⟩
  obtain ⟨s, hs_X, rfl⟩ := hs'_ground
  -- Now `s ∈ bdCountSubM E.lam`, so `c ⬝ₘ embedG s ∈ embedG (F ⬝ₘ s) ⊆ embedG (g ⬝ₘ s) ⊆ embedG η`!
  have hs_bd : s ∈ₘ bdCountSubM E.lam := by
    rcases mem_countSubM.mp hs_X with ⟨hsX, hscnt⟩
    exact mem_bdCountSubM.mpr
      ⟨mem_countSubM.mpr ⟨subM_trans hsX hX_sub_lam, hscnt⟩, γ_bd, hγ_lam, subM_trans hsX hX_sub⟩
  have hc'_app : (c' ⬝ₘ embedG ℙ hG s) = (c ⬝ₘ embedG ℙ hG s) :=
    appM_restrict hc_fn hbd_sub ((embedG_mem_iff ℙ hG).mpr hs_bd)
  have hmem_Fs : (c ⬝ₘ embedG ℙ hG s) ∈ₘ embedG ℙ hG (F ⬝ₘ s) := by
    rw [← hc'_app]; exact hF_cov s hs_bd
  have hg_app : (g ⬝ₘ s) = gFn s :=
    appM_mkFuncM hgFn_def (fun t ht => (hgFn_spec t ht).1) hs_bd
  have hFs_sub_g : (F ⬝ₘ s) ⊆ₘ (g ⬝ₘ s) := hg_app ▸ (hgFn_spec s hs_bd).2
  have hg_lt_η : (g ⬝ₘ s) ∈ₘ η := hhit_bd s hs_X
  have hFs_sub_η : (F ⬝ₘ s) ⊆ₘ η :=
    subM_trans hFs_sub_g ((isOrdinalM_mem E.crit_spec.1 hη_lt).1 _ hg_lt_η)
  have hmem_η : (c ⬝ₘ embedG ℙ hG s) ∈ₘ embedG ℙ hG η :=
    (embedG_subM ℙ hG).mpr hFs_sub_η _ hmem_Fs
  rw [hc_eq] at hmem_η
  exact mem_irreflM _ hmem_η

/-- `ForcingExt (levyCollPoset (omega1M M) E.crit) hG` models `∼ E598_sentence`. -/
theorem levyExt_models_not_E598 [Countable M] (E : I1EmbeddingM M)
    {G : Set M} (hG : IsGenericFilter (levyCollPoset (omega1M M) E.crit) G) :
    ForcingExt (levyCollPoset (omega1M M) E.crit) hG ⊨ ∼ E598_sentence := by
  intro hE
  exact levyExt_not_E598M E hG (models_E598_iff.mp hE)

/-! ### 4. Main Theorems: Negative Relative Consistency & Independence of Erdős #598 -/

/-- **Negative Relative Consistency (Direction 2)**:
`Con(ZFC + I1) → Con(ZFC + ¬ E598_sentence)` via Levy collapse `Col(ω₁, < crit(j))`. -/
theorem erdos598_consistent_neg :
    Consistent (insert I1_sentence ZFC) → Consistent (insert (∼ E598_sentence) ZFC) := by
  intro hConI1
  obtain ⟨M, hStr, hNe, hCnt, hModI1⟩ :=
    exists_countable_model_of_consistent (Set.subset_insert I1_sentence ZFC) hConI1
  let _ : L_ZFC.Structure M := hStr
  have : Nonempty M := hNe
  have : Countable M := hCnt
  have : M ⊨ ZFC := Theory.Model.mono hModI1 (Set.subset_insert I1_sentence ZFC)
  have hI1 : M ⊨ I1_sentence :=
    @Theory.realize_sentence_of_mem _ _ _ _ hModI1 _ (Set.mem_insert I1_sentence ZFC)
  obtain ⟨E⟩ := extract_I1EmbeddingM hI1
  set ℙ := levyCollPoset (omega1M M) E.crit
  obtain ⟨G, _, hG⟩ := exists_generic_filter ℙ ℙ.one_mem
  have : Nonempty (ForcingExt ℙ hG) := ⟨embedG ℙ hG (emptyM M)⟩
  have : ForcingExt ℙ hG ⊨ ZFC := forcingExt_models_ZFC ℙ hG
  have : ForcingExt ℙ hG ⊨ insert (∼ E598_sentence) ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact levyExt_models_not_E598 E hG
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert (∼ E598_sentence) ZFC) (ForcingExt ℙ hG)

/-- **Unprovability from ZFC (Direction 2)**:
assuming `Consistent (insert I1_sentence ZFC)`, `ZFC` does not prove `E598_sentence`. -/
theorem erdos598_not_provable (hConI1 : Consistent (insert I1_sentence ZFC)) :
    ¬ (ZFC ⊨ᵇ E598_sentence) := by
  rw [models_iff_not_consistent]
  intro hnot
  exact hnot (erdos598_consistent_neg hConI1)

/-- **Independence of Erdős Problem #598 from ZFC**:
assuming `Consistent (insert I1_sentence ZFC)`, `E598_sentence` is neither provable nor
refutable in `ZFC`. -/
theorem erdos598_independent (hConI1 : Consistent (insert I1_sentence ZFC)) :
    ¬ (ZFC ⊨ᵇ E598_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E598_sentence) :=
  ⟨erdos598_not_provable hConI1, erdos598_not_refutable⟩

end Levy
end Erdos598
