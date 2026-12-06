/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.Iterand

/-!
# Internal `ω₁`-Combinatorics (`pigeonhole_omega1`, `delta_system_fin_omega1`, `ccc_unb_seq`)

Provides self-contained internal `M ⊨ ZFC` combinatorial tools used in `[Sh88]` Fact 2.5 and Claim 2.6:
- `IsUnbM ω₁ S`: `S ⊆ ω₁` is unbounded in `ω₁` (equivalently `|S| = ω₁`).
- `pigeonhole_omega1`: partitioning an unbounded `S ⊆ ω₁` into countably many pieces yields an
  unbounded piece (by regularity of `ω₁`).
- `delta_system_fin_omega1`: Shanin's finite `Δ`-system lemma on `ω₁` (unbounded `S' ⊆ S` with
  pairwise intersection equal to a finite root `w*`).
- `thin_inc_finSub_omega1`: thinning a `Δ`-system of finite subsets of `ω₁` so non-root parts
  are strictly increasing (`∀ ξ₁ < ξ₂ ∈ S', ∀ a ∈ w_{ξ₁}, ∀ b ∈ w_{ξ₂} \ w*, a ∈ b`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Unbounded Subsets of `ω₁` and Countable Pigeonhole -/

/-- `S` is an unbounded subset of `κ`. -/
def IsUnbM (κ S : M) : Prop :=
  S ⊆ₘ κ ∧ ∀ γ : M, γ ∈ₘ κ → ∃ ξ : M, ξ ∈ₘ S ∧ γ ∈ₘ ξ

omit hM in
lemma isUnbM_self {κ : M} (hκ : IsLimitOrdM κ) : IsUnbM κ κ :=
  ⟨subM_refl κ, hκ.2.2⟩

private lemma cardM_sub_ord {α : M} (hα : IsOrdinalM α) : cardM α ⊆ₘ α := by
  have h1 := cardM_isCardinal α
  rcases ord_trichotomy h1.1 hα with hlt | heq | hgt
  · exact hα.1 _ hlt
  · rw [heq]; exact subM_refl α
  · exact (h1.2 α hgt (cardEqM_symm (cardM_cardEq α))).elim

private lemma cardM_sdiff_sing_of_succ {A x m : M}
    (hm : m ∈ₘ omegaM M) (hcard : cardM A = succOrdM m) (hx : x ∈ₘ A) :
    cardM (A \ₘ singM x) = m := by
  have hfinA : IsFiniteM A := isFiniteM_iff_cardM_mem_omegaM.mpr (hcard.symm ▸ mem_omegaM_succ hm)
  have hfin' : IsFiniteM (A \ₘ singM x) := isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) hfinA
  have hnot : ¬ (x ∈ₘ (A \ₘ singM x)) := fun h => (mem_sdiffM.mp h).2 (mem_singM.mpr rfl)
  obtain ⟨e, he⟩ := cardM_cardEq (A \ₘ singM x)
  have hc'ω : cardM (A \ₘ singM x) ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hfin'
  set c' := cardM (A \ₘ singM x)
  let e' := insertM (opairM c' x) e
  have he'_fn : IsFuncM e' (succOrdM c') A := by
    refine ⟨fun r hr => ?_, fun i hi => ?_⟩
    · rcases mem_insertM.mp hr with rfl | hre
      · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hx⟩
      · rcases mem_prodM.mp (he.1.1.1 r hre) with ⟨i, hi, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hi), (mem_sdiffM.mp hy).1⟩
    · rcases mem_succOrdM.mp hi with hic | hi'
      · rw [hic]
        refine ⟨x, hx, mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
        rcases mem_insertM.mp hy with h1 | h2
        · exact (opairM_inj h1).2
        · exact (mem_irreflM c' (opairM_mem_prodM.mp (he.1.1.1 _ h2)).1).elim
      · obtain ⟨y, hy, hiy, hu⟩ := he.1.1.2 i hi'
        refine ⟨y, (mem_sdiffM.mp hy).1, mem_insertM.mpr (Or.inr hiy), fun y' hy' => ?_⟩
        rcases mem_insertM.mp hy' with h1 | h2
        · exact (mem_irreflM c' ((opairM_inj h1).1 ▸ hi')).elim
        · exact hu y' h2
  have he'_c : (e' ⬝ₘ c') = x := appM_eq_of_mem he'_fn (mem_insertM.mpr (Or.inl rfl))
  have he'_lt : ∀ i : M, i ∈ₘ c' → (e' ⬝ₘ i) = (e ⬝ₘ i) := fun i hi =>
    appM_eq_of_mem he'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem he.1.1 hi)))
  have hbij : IsBijM e' (succOrdM c') A := by
    refine ⟨⟨he'_fn, fun i hi j hj heq => ?_⟩, fun y hy => ?_⟩
    · rcases mem_succOrdM.mp hi with hic | hi' <;> rcases mem_succOrdM.mp hj with hjc | hj'
      · exact hic.trans hjc.symm
      · rw [hic, he'_c, he'_lt j hj'] at heq
        have hm := appM_mem he.1.1 hj'; rw [← heq] at hm; exact (hnot hm).elim
      · rw [hjc, he'_lt i hi', he'_c] at heq
        have hm := appM_mem he.1.1 hi'; rw [heq] at hm; exact (hnot hm).elim
      · rw [he'_lt i hi', he'_lt j hj'] at heq; exact he.1.2 i hi' j hj' heq
    · by_cases hyx : y = x
      · exact ⟨c', mem_succOrdM.mpr (Or.inl rfl), he'_c.trans hyx.symm⟩
      · obtain ⟨i, hi, rfl⟩ := he.2 y (mem_sdiffM.mpr ⟨hy, fun h => hyx (mem_singM.mp h)⟩)
        exact ⟨i, mem_succOrdM.mpr (Or.inr hi), he'_lt i hi⟩
  have hceq : cardM A = succOrdM c' :=
    (cardM_eq_iff.mpr ⟨e', hbij⟩).symm.trans (cardM_eq_self (omegaM_mem_isCardinal (mem_omegaM_succ hc'ω)))
  rw [hcard] at hceq
  exact succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hc'ω) (isOrdinalM_mem omegaM_isOrdinal hm) hceq.symm

lemma isUnbM_cardEq_omega1 {S : M} (hS : IsUnbM (succCardM (omegaM M)) S) :
    CardEqM S (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_reg : IsRegularCardM ω₁ := succCardM_isRegular hω_inf
  have hle : CardLeM S ω₁ := cardLeM_of_subM hS.1
  have hsub : cardM S ⊆ₘ ω₁ := by
    have := cardM_le_iff.mpr hle
    rwa [cardM_eq_self hω₁_spec.1] at this
  rcases (ord_sub_iff (cardM_isCardinal S).1 hω₁_spec.1.1).mp hsub with hc_lt | hc_eq
  · exfalso
    obtain ⟨f, hf⟩ := cardM_cardEq S
    have hfn : IsFuncM f (cardM S) ω₁ :=
      ⟨fun r hr => by rcases mem_prodM.mp (hf.1.1.1 r hr) with ⟨a, ha, b, hb, rfl⟩; exact opairM_mem_prodM.mpr ⟨ha, hS.1 b hb⟩,
       fun a ha => by obtain ⟨b, hb, hab, hu⟩ := hf.1.1.2 a ha; exact ⟨b, hS.1 b hb, hab, hu⟩⟩
    obtain ⟨δ, hδ, hbd⟩ := hω₁_reg.2 (cardM S) f hc_lt hfn
    obtain ⟨ξ, hξS, hδξ⟩ := hS.2 δ hδ
    obtain ⟨i, hi, rfl⟩ := hf.2 ξ hξS
    exact mem_irreflM δ ((isOrdinalM_mem hω₁_spec.1.1 hδ).1 (f ⬝ₘ i) (hbd i hi) δ hδξ)
  · exact cardM_eq_iff.mp (hc_eq.trans (cardM_eq_self hω₁_spec.1).symm)

lemma cardEq_omega1_isUnb {S : M} (hsub : S ⊆ₘ succCardM (omegaM M))
    (heq : CardEqM S (succCardM (omegaM M))) :
    IsUnbM (succCardM (omegaM M)) S := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  refine ⟨hsub, fun γ hγ => ?_⟩
  by_contra h
  push Not at h
  have hS_sub : S ⊆ₘ succOrdM γ := fun ξ hξ => by
    rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 (hsub ξ hξ)) (isOrdinalM_mem hω₁_spec.1.1 hγ) with hlt | heq' | hgt
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq')
    · exact (h ξ hξ hgt).elim
  have hsucc_lt : succOrdM γ ∈ₘ ω₁ := succOrdM_mem_of_infCardinal ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩ hγ
  have hcard_le : cardM (succOrdM γ) ⊆ₘ succOrdM γ := cardM_sub_ord (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ))
  have hlt_ord : cardM (succOrdM γ) ∈ₘ ω₁ := by
    rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ))).mp hcard_le with hl | he
    · exact hω₁_spec.1.1.1 _ hsucc_lt _ hl
    · rw [he]; exact hsucc_lt
  have hle_ord : ω₁ ⊆ₘ cardM (succOrdM γ) := by
    have hle : CardLeM ω₁ (succOrdM γ) := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm heq)) (cardLeM_of_subM hS_sub)
    have h1 := cardM_le_iff.mpr hle
    rwa [cardM_eq_self hω₁_spec.1] at h1
  exact mem_irreflM _ (hle_ord _ hlt_ord)

/-- Countable pigeonhole on `ω₁`: any function `f : S → ω` on an unbounded `S ⊆ ω₁` is constant
on an unbounded subset of `S`. -/
lemma pigeonhole_omega1 {S f : M}
    (hS : IsUnbM (succCardM (omegaM M)) S) (hf : IsFuncM f S (omegaM M)) :
    ∃ n : M, n ∈ₘ omegaM M ∧
      IsUnbM (succCardM (omegaM M))
        (sepM S (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const n))) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_reg : IsRegularCardM ω₁ := succCardM_isRegular hω_inf
  by_contra h
  push Not at h
  -- For each `n ∈ ω`, pick `b(n) ∈ ω₁` bounding `{ξ ∈ S | f ⬝ₘ ξ = n}`!
  have hex_b : ∀ n : M, n ∈ₘ ω → ∃ γ : M, γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → (f ⬝ₘ ξ) = n → ¬ (γ ∈ₘ ξ) := fun n hn => by
    have hnot := h n hn
    dsimp only [IsUnbM] at hnot
    push Not at hnot
    obtain ⟨γ, hγ, hall⟩ := hnot (subM_trans (sepM_sub _) hS.1)
    exact ⟨γ, hγ, fun ξ hξS hfn => hall ξ ((mem_sepM _).mpr ⟨hξS, hfn⟩)⟩
  -- Pick `b : ω → ω₁` using `ord_least` (canonical least bound)!
  have hB_def : Def2 M (fun n γ => γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → (f ⬝ₘ ξ) = n → ¬ (γ ∈ₘ ξ)) := by
    have h3 : Definable M (fun xs : Fin 3 → M =>
        xs 2 ∈ₘ S → (f ⬝ₘ xs 2) = xs 0 → ¬ (xs 1 ∈ₘ xs 2)) :=
      ((Def1.mem_const S).reindex (fun _ : Fin 1 => 2)).imp
        ((defFn2_appM.fix_left f |>.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0)).imp
          (Definable.mem 1 2).not)
    exact (Def2.of_def1_right (Def1.mem_const ω₁)).and (Definable.all h3)
  let Bfn : M → M := fun n => open Classical in
    if hn : n ∈ₘ ω then Classical.choose (ord_least (Def1.of_def2_left n hB_def) (by
      obtain ⟨γ, hγ, hbd⟩ := hex_b n hn; exact ⟨γ, isOrdinalM_mem hω₁_spec.1.1 hγ, hγ, hbd⟩))
    else emptyM M
  have hBfn_spec : ∀ n : M, n ∈ₘ ω →
      Bfn n ∈ₘ ω₁ ∧ (∀ ξ : M, ξ ∈ₘ S → (f ⬝ₘ ξ) = n → ¬ (Bfn n ∈ₘ ξ)) ∧
      (∀ γ : M, γ ∈ₘ Bfn n → ¬ (γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → (f ⬝ₘ ξ) = n → ¬ (γ ∈ₘ ξ))) := fun n hn => by
    dsimp only [Bfn]; simp only [hn, ↓reduceDIte]
    have hch := Classical.choose_spec (ord_least (Def1.of_def2_left n hB_def) (by
      obtain ⟨γ, hγ, hbd⟩ := hex_b n hn; exact ⟨γ, isOrdinalM_mem hω₁_spec.1.1 hγ, hγ, hbd⟩))
    exact ⟨hch.2.1.1, hch.2.1.2, hch.2.2⟩
  have hBfn_def : DefFn1 M Bfn := by
    have hmin : Def2 M (fun n y => n ∈ₘ ω ∧ (y ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → (f ⬝ₘ ξ) = n → ¬ (y ∈ₘ ξ)) ∧
        ∀ γ : M, γ ∈ₘ y → ¬ (γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → (f ⬝ₘ ξ) = n → ¬ (γ ∈ₘ ξ))) :=
      (Def2.of_def1_left (Def1.mem_const ω)).and
        (hB_def.and (Definable.all ((Definable.mem 2 1).imp
          ((hB_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).not))))
    exact (hmin.or ((Def2.of_def1_left (Def1.mem_const ω).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun n y => by
      constructor
      · rintro (⟨hn, hy, hly⟩ | ⟨hn, rfl⟩)
        · have hs := hBfn_spec n hn
          rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 hs.1) (isOrdinalM_mem hω₁_spec.1.1 hy.1) with hlt | heq | hgt
          · exact (hly (Bfn n) hlt ⟨hs.1, hs.2.1⟩).elim
          · exact heq
          · exact (hs.2.2 y hgt hy).elim
        · dsimp only [Bfn]; simp [hn]
      · intro heq; rw [← heq]
        by_cases hn : n ∈ₘ ω
        · exact Or.inl ⟨hn, ⟨(hBfn_spec n hn).1, (hBfn_spec n hn).2.1⟩, (hBfn_spec n hn).2.2⟩
        · exact Or.inr ⟨hn, by dsimp only [Bfn]; simp [hn]⟩
  have hB_fn : IsFuncM (mkFuncM ω hBfn_def) ω ω₁ := isFuncM_mkFuncM hBfn_def fun n hn => (hBfn_spec n hn).1
  obtain ⟨δ, hδ, hδbd⟩ := hω₁_reg.2 ω (mkFuncM ω hBfn_def) hω₁_spec.2.2.1 hB_fn
  obtain ⟨ξ, hξS, hδξ⟩ := hS.2 δ hδ
  have hn : (f ⬝ₘ ξ) ∈ₘ ω := appM_mem hf hξS
  have hlt : Bfn (f ⬝ₘ ξ) ∈ₘ δ := by
    have := hδbd (f ⬝ₘ ξ) hn
    rwa [appM_mkFuncM hBfn_def (fun m hm => (hBfn_spec m hm).1) hn] at this
  exact (hBfn_spec (f ⬝ₘ ξ) hn).2.1 ξ hξS rfl
    ((isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS)).1 δ hδξ _ hlt)

/-- Countable pigeonhole into any set `X` with `CardLeM X ω`. -/
lemma pigeonhole_omega1_countable {S X f : M}
    (hS : IsUnbM (succCardM (omegaM M)) S) (hX : CardLeM X (omegaM M)) (hf : IsFuncM f S X) :
    ∃ x : M, x ∈ₘ X ∧
      IsUnbM (succCardM (omegaM M))
        (sepM S (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const x))) := by
  obtain ⟨e, he⟩ := hX
  obtain ⟨n, hn, hUnb⟩ := pigeonhole_omega1 hS (isFuncM_compM hf he.1)
  have h0ω₁ : emptyM M ∈ₘ succCardM (omegaM M) :=
    (succCardM_spec (omegaM_isCardinal (M := M))).1.1.1 (omegaM M)
      (succCardM_spec (omegaM_isCardinal (M := M))).2.2.1 _ (natToM_mem_omegaM 0)
  obtain ⟨ξ₀, hξ₀, _⟩ := hUnb.2 (emptyM M) h0ω₁
  rcases (mem_sepM _).mp hξ₀ with ⟨hξ₀S, heq₀⟩
  have hx₀ : (f ⬝ₘ ξ₀) ∈ₘ X := appM_mem hf hξ₀S
  refine ⟨f ⬝ₘ ξ₀, hx₀, subM_trans (sepM_sub _) hS.1, fun γ hγ => ?_⟩
  obtain ⟨ξ, hξ, hγξ⟩ := hUnb.2 γ hγ
  rcases (mem_sepM _).mp hξ with ⟨hξS, heq⟩
  rw [appM_compM hf he.1 hξS] at heq
  rw [appM_compM hf he.1 hξ₀S] at heq₀
  exact ⟨ξ, (mem_sepM _).mpr ⟨hξS, he.2 _ (appM_mem hf hξS) _ hx₀ (heq.trans heq₀.symm)⟩, hγξ⟩

/-! ### 2. Shanin's Finite `Δ`-System Lemma on `ω₁` -/

/-- Helper: given `S ⊆ ω₁` unbounded and `F : S → finSubM X` such that every `x ∈ X` lies in
`F ⬝ₘ ξ` for only boundedly many `ξ ∈ S`, there exists an unbounded `S' ⊆ S` on which the
sets `F ⬝ₘ ξ` are pairwise disjoint. -/
private lemma disjoint_of_bounded_hits {S X F : M}
    (hS : IsUnbM (succCardM (omegaM M)) S)
    (hF : IsFuncM F S (finSubM X))
    (hbd : ∀ x : M, x ∈ₘ X → ∃ γ : M, γ ∈ₘ succCardM (omegaM M) ∧
      ∀ ξ : M, ξ ∈ₘ S → x ∈ₘ (F ⬝ₘ ξ) → ¬ (γ ∈ₘ ξ)) :
    ∃ S' : M, IsUnbM (succCardM (omegaM M)) S' ∧ S' ⊆ₘ S ∧
      ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ S' → ξ₂ ∈ₘ S' → ξ₁ ≠ ξ₂ → ((F ⬝ₘ ξ₁) ∩ₘ (F ⬝ₘ ξ₂)) = emptyM M := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_reg : IsRegularCardM ω₁ := succCardM_isRegular hω_inf
  -- For any `x ∈ X`, define `hitBound x` = least `γ ∈ ω₁` such that `∀ ξ ∈ S, x ∈ F ⬝ₘ ξ → ¬ (γ ∈ ξ)`.
  have hB_def : Def2 M (fun x γ => γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → x ∈ₘ (F ⬝ₘ ξ) → ¬ (γ ∈ₘ ξ)) := by
    have h3 : Definable M (fun xs : Fin 3 → M =>
        xs 2 ∈ₘ S → xs 0 ∈ₘ (F ⬝ₘ xs 2) → ¬ (xs 1 ∈ₘ xs 2)) := by
      have hm : Definable M (fun xs : Fin 3 → M => xs 0 ∈ₘ (F ⬝ₘ xs 2)) := by
        have h4 : Definable M (fun ys : Fin 4 → M => (F ⬝ₘ ys 2) = ys 3 ∧ ys 0 ∈ₘ ys 3) :=
          ((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            (Definable.mem 0 3)
        exact (Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2⟩ => by have h1' : (F ⬝ₘ xs 2) = v := h1; rw [h1']; exact h2,
           fun h => ⟨F ⬝ₘ xs 2, rfl, h⟩⟩
      exact ((Def1.mem_const S).reindex (fun _ : Fin 1 => 2)).imp (hm.imp (Definable.mem 1 2).not)
    exact (Def2.of_def1_right (Def1.mem_const ω₁)).and (Definable.all h3)
  let hitBound : M → M := fun x => open Classical in
    if hx : x ∈ₘ X then Classical.choose (ord_least (Def1.of_def2_left x hB_def) (by
      obtain ⟨γ, hγ, hb⟩ := hbd x hx; exact ⟨γ, isOrdinalM_mem hω₁_spec.1.1 hγ, hγ, hb⟩))
    else emptyM M
  have hhb_spec : ∀ x : M, x ∈ₘ X →
      hitBound x ∈ₘ ω₁ ∧ (∀ ξ : M, ξ ∈ₘ S → x ∈ₘ (F ⬝ₘ ξ) → ¬ (hitBound x ∈ₘ ξ)) ∧
      (∀ γ : M, γ ∈ₘ hitBound x → ¬ (γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → x ∈ₘ (F ⬝ₘ ξ) → ¬ (γ ∈ₘ ξ))) := fun x hx => by
    dsimp only [hitBound]; simp only [hx, ↓reduceDIte]
    have hch := Classical.choose_spec (ord_least (Def1.of_def2_left x hB_def) (by
      obtain ⟨γ, hγ, hb⟩ := hbd x hx; exact ⟨γ, isOrdinalM_mem hω₁_spec.1.1 hγ, hγ, hb⟩))
    exact ⟨hch.2.1.1, hch.2.1.2, hch.2.2⟩
  have hhb_def : DefFn1 M hitBound := by
    have hmin : Def2 M (fun x y => x ∈ₘ X ∧ (y ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → x ∈ₘ (F ⬝ₘ ξ) → ¬ (y ∈ₘ ξ)) ∧
        ∀ γ : M, γ ∈ₘ y → ¬ (γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ S → x ∈ₘ (F ⬝ₘ ξ) → ¬ (γ ∈ₘ ξ))) :=
      (Def2.of_def1_left (Def1.mem_const X)).and
        (hB_def.and (Definable.all ((Definable.mem 2 1).imp
          ((hB_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).not))))
    exact (hmin.or ((Def2.of_def1_left (Def1.mem_const X).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun x y => by
      constructor
      · rintro (⟨hx, hy, hly⟩ | ⟨hx, rfl⟩)
        · have hs := hhb_spec x hx
          rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 hs.1) (isOrdinalM_mem hω₁_spec.1.1 hy.1) with hlt | heq | hgt
          · exact (hly (hitBound x) hlt ⟨hs.1, hs.2.1⟩).elim
          · exact heq
          · exact (hs.2.2 y hgt hy).elim
        · dsimp only [hitBound]; simp [hx]
      · intro heq; rw [← heq]
        by_cases hx : x ∈ₘ X
        · exact Or.inl ⟨hx, ⟨(hhb_spec x hx).1, (hhb_spec x hx).2.1⟩, (hhb_spec x hx).2.2⟩
        · exact Or.inr ⟨hx, by dsimp only [hitBound]; simp [hx]⟩
  -- For any `ξ ∈ S`, define `nextAbove ξ` = `sup {hitBound x | x ∈ F ⬝ₘ ξ} ∈ ω₁` (since `F ⬝ₘ ξ` is finite)!
  have hex_step : ∀ γ : M, γ ∈ₘ ω₁ → ∃ ξ : M, ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧
      ∀ η : M, η ∈ₘ S → η ∈ₘ γ → ((F ⬝ₘ η) ∩ₘ (F ⬝ₘ ξ)) = emptyM M := fun γ hγ => by
    -- `U := ⋃_{η ∈ S ∩ γ} F ⬝ₘ η` has cardinality `< ω₁` (countable union of finite sets)!
    let Sγ := S ∩ₘ γ
    have hSγ_le_ω : CardLeM Sγ ω := by
      have hcard_le : cardM Sγ ⊆ₘ cardM γ := cardM_le_iff.mpr (cardLeM_of_subM (fun z hz => (mem_interM.mp hz).2))
      have hcγ_lt : cardM γ ∈ₘ ω₁ := by
        have h1 : cardM γ ⊆ₘ γ := cardM_sub_ord (isOrdinalM_mem hω₁_spec.1.1 hγ)
        rcases (ord_sub_iff (cardM_isCardinal γ).1 (isOrdinalM_mem hω₁_spec.1.1 hγ)).mp h1 with hl | he
        · exact hω₁_spec.1.1.1 γ hγ _ hl
        · rw [he]; exact hγ
      have hcs_lt : cardM Sγ ∈ₘ ω₁ := by
        rcases (ord_sub_iff (cardM_isCardinal Sγ).1 (cardM_isCardinal γ).1).mp hcard_le with hl | he
        · exact hω₁_spec.1.1.1 _ hcγ_lt _ hl
        · exact he ▸ hcγ_lt
      have hcs_le : cardM Sγ ⊆ₘ ω := by
        rcases ord_trichotomy (cardM_isCardinal Sγ).1 omegaM_isOrdinal with hlt | heq | hgt
        · exact omegaM_isOrdinal.1 _ hlt
        · exact heq ▸ subM_refl ω
        · exact (mem_irreflM ω (hω₁_spec.2.2.2 (cardM Sγ) hcs_lt (cardM_isCardinal Sγ) ω hgt)).elim
      exact cardM_le_iff.mp (by rwa [cardM_eq_self hω_inf.1])
    -- `U := sUnionM (imageM Sγ (fun η => F ⬝ₘ η))` has `CardLeM U ω`!
    let U := sUnionM (imageM Sγ (DefFn2.fix_left defFn2_appM F))
    have hU_sub : U ⊆ₘ X := fun x hx => by
      rcases mem_sUnionM.mp hx with ⟨A, hA, hxA⟩
      rcases (mem_imageM _).mp hA with ⟨η, hη, rfl⟩
      exact (mem_finSubM.mp (appM_mem hF (mem_interM.mp hη).1)).1 x hxA
    have hU_le_ω : CardLeM U ω := by
      have himg_ran : ∀ η : M, η ∈ₘ Sγ → (F ⬝ₘ η) ∈ₘ imageM Sγ (DefFn2.fix_left defFn2_appM F) := fun η hη =>
        (mem_imageM _).mpr ⟨η, hη, rfl⟩
      have himg_le : CardLeM (imageM Sγ (DefFn2.fix_left defFn2_appM F)) ω :=
        cardLeM_trans (cardLeM_of_surj (isFuncM_mkFuncM (DefFn2.fix_left defFn2_appM F) himg_ran) fun A hA => by
          rcases (mem_imageM _).mp hA with ⟨η, hη, rfl⟩; exact ⟨η, hη, appM_mkFuncM (DefFn2.fix_left defFn2_appM F) himg_ran hη⟩) hSγ_le_ω
      exact cardLeM_sUnion hω_inf himg_le fun A hA => by
        rcases (mem_imageM _).mp hA with ⟨η, hη, rfl⟩
        have hfin := (mem_finSubM.mp (appM_mem hF (mem_interM.mp hη).1)).2
        exact cardM_le_iff.mp (by rw [cardM_eq_self hω_inf.1]; exact omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin))
    -- Bound `{hitBound x | x ∈ U}` below some `δ ∈ ω₁` using `hω₁_reg`!
    obtain ⟨g, hg_inj⟩ := hU_le_ω
    have hU_bd : ∃ δ : M, δ ∈ₘ ω₁ ∧ γ ⊆ₘ δ ∧ ∀ x : M, x ∈ₘ U → hitBound x ∈ₘ δ := by
      let Hfn : M → M := fun n => open Classical in
        if h : ∃ x : M, x ∈ₘ U ∧ (g ⬝ₘ x) = n then hitBound (Classical.choose h) else γ
      have hHfn_eq : ∀ x : M, x ∈ₘ U → Hfn (g ⬝ₘ x) = hitBound x := fun x hx => by
        have hex : ∃ y : M, y ∈ₘ U ∧ (g ⬝ₘ y) = (g ⬝ₘ x) := ⟨x, hx, rfl⟩
        dsimp only [Hfn]; simp only [hex, ↓reduceDIte]
        have hch := Classical.choose_spec hex
        rw [hg_inj.2 _ hch.1 x hx hch.2]
      have hHfn_def : DefFn1 M Hfn := by
        have hpos : Def2 M (fun n y => ∃ x : M, x ∈ₘ U ∧ (g ⬝ₘ x) = n ∧ hitBound x = y) := by
          have h3 : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ U ∧ (g ⬝ₘ xs 2) = xs 0 ∧ hitBound (xs 2) = xs 1) :=
            ((Def1.mem_const U).reindex (fun _ : Fin 1 => 2)).and
              (((DefFn2.fix_left defFn2_appM g).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0)).and
                (hhb_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1)))
          exact Definable.ex h3
        have hneg : Def2 M (fun n y => (¬ ∃ x : M, x ∈ₘ U ∧ (g ⬝ₘ x) = n) ∧ y = γ) :=
          (Def2.of_def1_left (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const U)).and
            (DefFn2.fix_left defFn2_appM g).swap)).not).and (Def2.of_def1_right (Def1.eq_const γ))
        exact (hpos.or hneg).iff_of_equiv fun n y => by
          constructor
          · rintro (⟨x, hxU, hgx, rfl⟩ | ⟨hno, rfl⟩)
            · rw [← hgx, hHfn_eq x hxU]
            · dsimp only [Hfn]; simp [hno]
          · intro heq; rw [← heq]
            by_cases hex : ∃ x : M, x ∈ₘ U ∧ (g ⬝ₘ x) = n
            · obtain ⟨x, hxU, hgx⟩ := hex
              exact Or.inl ⟨x, hxU, hgx, (hHfn_eq x hxU).symm.trans (by rw [hgx])⟩
            · exact Or.inr ⟨hex, by dsimp only [Hfn]; simp [hex]⟩
      have hH_ran : ∀ n : M, n ∈ₘ ω → Hfn n ∈ₘ ω₁ := fun n _ => by
        dsimp only [Hfn]; split_ifs with hex
        · exact (hhb_spec _ (hU_sub _ (Classical.choose_spec hex).1)).1
        · exact hγ
      obtain ⟨δ₀, hδ₀, hδ₀bd⟩ := hω₁_reg.2 ω (mkFuncM ω hHfn_def) hω₁_spec.2.2.1 (isFuncM_mkFuncM hHfn_def hH_ran)
      let δ := δ₀ ∪ₘ succOrdM γ
      have hδ_ω₁ : δ ∈ₘ ω₁ := by
        rcases ord_union_eq_max (isOrdinalM_mem hω₁_spec.1.1 hδ₀) (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ)) with h | h
        · show δ₀ ∪ₘ succOrdM γ ∈ₘ ω₁; rw [h]; exact hδ₀
        · show δ₀ ∪ₘ succOrdM γ ∈ₘ ω₁; rw [h]; exact succOrdM_mem_of_infCardinal hω₁_inf hγ
      refine ⟨δ, hδ_ω₁, fun z hz => mem_unionM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr hz))), fun x hx => ?_⟩
      have hgx_ω : (g ⬝ₘ x) ∈ₘ ω := appM_mem hg_inj.1 hx
      have h1 := hδ₀bd (g ⬝ₘ x) hgx_ω
      rw [appM_mkFuncM hHfn_def hH_ran hgx_ω, hHfn_eq x hx] at h1
      exact mem_unionM.mpr (Or.inl h1)
    obtain ⟨δ, hδ_ω₁, hγδ, hUδ⟩ := hU_bd
    obtain ⟨ξ, hξS, hδξ⟩ := hS.2 δ hδ_ω₁
    refine ⟨ξ, hξS, ?_, fun η hηS hηγ => extM fun x => ?_⟩
    · rcases (ord_sub_iff (isOrdinalM_mem hω₁_spec.1.1 hγ) (isOrdinalM_mem hω₁_spec.1.1 hδ_ω₁)).mp hγδ with hlt | heq
      · exact (isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS)).1 δ hδξ γ hlt
      · exact heq ▸ hδξ
    · rw [mem_interM]
      refine ⟨fun ⟨hxη, hxξ⟩ => ?_, fun h => (notMem_emptyM x h).elim⟩
      have hxU : x ∈ₘ U := mem_sUnionM.mpr ⟨F ⬝ₘ η, (mem_imageM _).mpr ⟨η, mem_interM.mpr ⟨hηS, hηγ⟩, rfl⟩, hxη⟩
      exact ((hhb_spec x (hU_sub x hxU)).2.1 ξ hξS hxξ
        ((isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS)).1 δ hδξ _ (hUδ x hxU))).elim
  -- Build a strictly increasing sequence `seq : ω₁ → S` by transfinite recursion using `ord_least`!
  have hStep_def : Def2 M (fun γ ξ => ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧
      ∀ η : M, η ∈ₘ S → η ∈ₘ γ → ((F ⬝ₘ η) ∩ₘ (F ⬝ₘ ξ)) = emptyM M) := by
    have hdisj_d : Definable M (fun xs : Fin 3 → M =>
        xs 2 ∈ₘ S → xs 2 ∈ₘ xs 0 → ((F ⬝ₘ xs 2) ∩ₘ (F ⬝ₘ xs 1)) = emptyM M) := by
      have heq : Definable M (fun xs : Fin 3 → M => ((F ⬝ₘ xs 2) ∩ₘ (F ⬝ₘ xs 1)) = emptyM M) := by
        have h6 : Definable M (fun ys : Fin 6 → M =>
            (F ⬝ₘ ys 2) = ys 3 ∧ (F ⬝ₘ ys 1) = ys 4 ∧ (ys 3 ∩ₘ ys 4) = ys 5 ∧ ys 5 = emptyM M) :=
          ((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            (((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
              ((defFn2_interM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)).and
                ((Def1.eq_const (emptyM M)).reindex (fun _ : Fin 1 => 5))))
        exact (Definable.ex (Definable.ex (Definable.ex h6))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
             have h1' : (F ⬝ₘ xs 2) = a := h1; have h2' : (F ⬝ₘ xs 1) = b := h2
             have h3' : (a ∩ₘ b) = c := h3; have h4' : c = emptyM M := h4
             rw [h1', h2', h3', h4'],
           fun h => ⟨F ⬝ₘ xs 2, F ⬝ₘ xs 1, emptyM M, rfl, rfl, h, rfl⟩⟩
      exact ((Def1.mem_const S).reindex (fun _ : Fin 1 => 2)).imp ((Definable.mem 2 0).imp heq)
    exact (Def2.of_def1_right (Def1.mem_const S)).and ((Definable.mem 0 1).and (Definable.all hdisj_d))
  let nextXi : M → M := fun γ => open Classical in
    if hγ : γ ∈ₘ ω₁ then Classical.choose (ord_least (Def1.of_def2_left γ hStep_def) (by
      obtain ⟨ξ, hξS, hγξ, hd⟩ := hex_step γ hγ
      exact ⟨ξ, isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS), hξS, hγξ, hd⟩))
    else emptyM M
  have hnext_spec : ∀ γ : M, γ ∈ₘ ω₁ →
      nextXi γ ∈ₘ S ∧ γ ∈ₘ nextXi γ ∧
      (∀ η : M, η ∈ₘ S → η ∈ₘ γ → ((F ⬝ₘ η) ∩ₘ (F ⬝ₘ nextXi γ)) = emptyM M) ∧
      (∀ ξ : M, ξ ∈ₘ nextXi γ → ¬ (ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧ ∀ η : M, η ∈ₘ S → η ∈ₘ γ → ((F ⬝ₘ η) ∩ₘ (F ⬝ₘ ξ)) = emptyM M)) := fun γ hγ => by
    dsimp only [nextXi]; simp only [hγ, ↓reduceDIte]
    have hch := Classical.choose_spec (ord_least (Def1.of_def2_left γ hStep_def) (by
      obtain ⟨ξ, hξS, hγξ, hd⟩ := hex_step γ hγ
      exact ⟨ξ, isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS), hξS, hγξ, hd⟩))
    exact ⟨hch.2.1.1, hch.2.1.2.1, hch.2.1.2.2, hch.2.2⟩
  have hnext_def : DefFn1 M nextXi := by
    have hmin : Def2 M (fun γ y => γ ∈ₘ ω₁ ∧
        (y ∈ₘ S ∧ γ ∈ₘ y ∧ ∀ η : M, η ∈ₘ S → η ∈ₘ γ → ((F ⬝ₘ η) ∩ₘ (F ⬝ₘ y)) = emptyM M) ∧
        ∀ ξ : M, ξ ∈ₘ y → ¬ (ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧ ∀ η : M, η ∈ₘ S → η ∈ₘ γ → ((F ⬝ₘ η) ∩ₘ (F ⬝ₘ ξ)) = emptyM M)) :=
      (Def2.of_def1_left (Def1.mem_const ω₁)).and
        (hStep_def.and (Definable.all ((Definable.mem 2 1).imp
          ((hStep_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).not))))
    exact (hmin.or ((Def2.of_def1_left (Def1.mem_const ω₁).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun γ y => by
      constructor
      · rintro (⟨hγ, hy, hly⟩ | ⟨hγ, rfl⟩)
        · have hs := hnext_spec γ hγ
          rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hs.1)) (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hy.1)) with hlt | heq | hgt
          · exact (hly (nextXi γ) hlt ⟨hs.1, hs.2.1, hs.2.2.1⟩).elim
          · exact heq
          · exact (hs.2.2.2 y hgt hy).elim
        · dsimp only [nextXi]; simp [hγ]
      · intro heq; rw [← heq]
        by_cases hγ : γ ∈ₘ ω₁
        · exact Or.inl ⟨hγ, ⟨(hnext_spec γ hγ).1, (hnext_spec γ hγ).2.1, (hnext_spec γ hγ).2.2.1⟩, (hnext_spec γ hγ).2.2.2⟩
        · exact Or.inr ⟨hγ, by dsimp only [nextXi]; simp [hγ]⟩
  -- Define `G : ω₁ → S` by transfinite recursion: `G(α) = nextXi (succOrdM (sUnionM (ranM (G ↾ α))))`!
  let stepRec : M → M := fun f => nextXi (succOrdM (sUnionM (ranM f)))
  have hstepRec_def : DefFn1 M stepRec :=
    DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_ranM defFn1_sUnionM) defFn1_succOrdM) hnext_def
  obtain ⟨G, hG_app⟩ := transfinite_rec hstepRec_def ω₁ hω₁_spec.1.1
  have hG_fn : IsFuncM G ω₁ (ranM G) := hG_app.2.1
  have hG_eq : ∀ α : M, α ∈ₘ ω₁ → (G ⬝ₘ α) = stepRec (restrictM G α) := hG_app.2.2
  have hG_props : ∀ α : M, α ∈ₘ ω₁ →
      (G ⬝ₘ α) ∈ₘ S ∧ α ⊆ₘ (G ⬝ₘ α) ∧
      (∀ β : M, β ∈ₘ α → (G ⬝ₘ β) ∈ₘ (G ⬝ₘ α) ∧ ((F ⬝ₘ (G ⬝ₘ β)) ∩ₘ (F ⬝ₘ (G ⬝ₘ α))) = emptyM M) := by
    have hQ : Def1 M (fun α => α ∈ₘ ω₁ →
        (G ⬝ₘ α) ∈ₘ S ∧ α ⊆ₘ (G ⬝ₘ α) ∧
        (∀ β : M, β ∈ₘ α → (G ⬝ₘ β) ∈ₘ (G ⬝ₘ α) ∧ ((F ⬝ₘ (G ⬝ₘ β)) ∩ₘ (F ⬝ₘ (G ⬝ₘ α))) = emptyM M)) := by
      have c1 : Def1 M (fun α => (G ⬝ₘ α) ∈ₘ S) := Def1.comp_fn (DefFn2.fix_left defFn2_appM G) (Def1.mem_const S)
      have c2 : Def1 M (fun α => α ⊆ₘ (G ⬝ₘ α)) := by
        have h2 : Definable M (fun xs : Fin 2 → M => (G ⬝ₘ xs 0) = xs 1 ∧ xs 0 ⊆ₘ xs 1) :=
          (DefFn2.fix_left defFn2_appM G).and def2_subM
        exact (Definable.ex h2).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2⟩ => by have h1' : (G ⬝ₘ xs 0) = v := h1; dsimp only; rw [h1']; exact h2,
           fun h => ⟨G ⬝ₘ xs 0, rfl, h⟩⟩
      have c3 : Def1 M (fun α => ∀ β : M, β ∈ₘ α → (G ⬝ₘ β) ∈ₘ (G ⬝ₘ α) ∧ ((F ⬝ₘ (G ⬝ₘ β)) ∩ₘ (F ⬝ₘ (G ⬝ₘ α))) = emptyM M) := by
        have h7 : Definable M (fun ys : Fin 7 → M =>
            (G ⬝ₘ ys 1) = ys 2 ∧ (G ⬝ₘ ys 0) = ys 3 ∧ (F ⬝ₘ ys 2) = ys 4 ∧ (F ⬝ₘ ys 3) = ys 5 ∧
            ys 2 ∈ₘ ys 3 ∧ (ys 4 ∩ₘ ys 5) = ys 6 ∧ ys 6 = emptyM M) :=
          ((DefFn2.fix_left defFn2_appM G).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
            (((DefFn2.fix_left defFn2_appM G).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
                (((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).and
                  ((Definable.mem 2 3).and
                    ((defFn2_interM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
                      ((Def1.eq_const (emptyM M)).reindex (fun _ : Fin 1 => 6)))))))
        have hex := (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7))))).iff_of_equiv
          (Q := fun xs : Fin 2 → M => (G ⬝ₘ xs 1) ∈ₘ (G ⬝ₘ xs 0) ∧ ((F ⬝ₘ (G ⬝ₘ xs 1)) ∩ₘ (F ⬝ₘ (G ⬝ₘ xs 0))) = emptyM M) fun xs =>
          ⟨fun ⟨g1, g0, f1, f0, c, h1, h2, h3, h4, h5, h6, h7⟩ => by
             have h1' : (G ⬝ₘ xs 1) = g1 := h1; have h2' : (G ⬝ₘ xs 0) = g0 := h2
             have h3' : (F ⬝ₘ g1) = f1 := h3; have h4' : (F ⬝ₘ g0) = f0 := h4
             have h6' : (f1 ∩ₘ f0) = c := h6; have h7' : c = emptyM M := h7
             rw [h1', h2', h3', h4', h6', h7']; exact ⟨h5, rfl⟩,
           fun ⟨h5, h6⟩ => ⟨G ⬝ₘ xs 1, G ⬝ₘ xs 0, F ⬝ₘ (G ⬝ₘ xs 1), F ⬝ₘ (G ⬝ₘ xs 0), emptyM M, rfl, rfl, rfl, rfl, h5, h6, rfl⟩⟩
        exact Definable.all ((Definable.mem 1 0).imp hex)
      exact (Def1.mem_const ω₁).imp (c1.and (c2.and c3))
    intro α hα
    refine ord_ind hQ (fun γ hγ ih hγω₁ => ?_) α (isOrdinalM_mem hω₁_spec.1.1 hα) hα
    have hrest_fn : IsFuncM (restrictM G γ) γ ω₁ := by
      have hr := isFuncM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁)
      refine ⟨fun r hr' => ?_, fun β hβ => ?_⟩
      · rcases mem_prodM.mp (hr.1 r hr') with ⟨β, hβ, y, _, rfl⟩
        have hyeq := (appM_eq_of_mem hr hr').symm.trans (appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβ)
        exact opairM_mem_prodM.mpr ⟨hβ, hyeq ▸ hS.1 _ (ih β hβ (hω₁_spec.1.1.1 γ hγω₁ β hβ)).1⟩
      · obtain ⟨y, _, hβy, hu⟩ := hr.2 β hβ
        have hyeq := (appM_eq_of_mem hr hβy).symm.trans (appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβ)
        exact ⟨y, hyeq ▸ hS.1 _ (ih β hβ (hω₁_spec.1.1.1 γ hγω₁ β hβ)).1, hβy, hu⟩
    obtain ⟨δ, hδ_ω₁, hδbd⟩ := hω₁_reg.2 γ (restrictM G γ) hγω₁ hrest_fn
    have hsup_le : sUnionM (ranM (restrictM G γ)) ⊆ₘ δ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨y, hy, hzy⟩
      rcases mem_ranM.mp hy with ⟨β, hβy⟩
      have hβγ := (opairM_mem_prodM.mp (hrest_fn.1 _ hβy)).1
      have hy_lt : y ∈ₘ δ := (appM_eq_of_mem hrest_fn hβy) ▸ hδbd β hβγ
      exact (isOrdinalM_mem hω₁_spec.1.1 hδ_ω₁).1 y hy_lt z hzy
    have hsup_ord : IsOrdinalM (sUnionM (ranM (restrictM G γ))) :=
      isOrdinalM_sUnion fun y hy => by
        rcases mem_ranM.mp hy with ⟨β, hβy⟩
        exact isOrdinalM_mem hω₁_spec.1.1 (opairM_mem_prodM.mp (hrest_fn.1 _ hβy)).2
    have hsup_lt : sUnionM (ranM (restrictM G γ)) ∈ₘ ω₁ := by
      rcases (ord_sub_iff hsup_ord (isOrdinalM_mem hω₁_spec.1.1 hδ_ω₁)).mp hsup_le with hlt | heq
      · exact hω₁_spec.1.1.1 δ hδ_ω₁ _ hlt
      · exact heq ▸ hδ_ω₁
    let b := succOrdM (sUnionM (ranM (restrictM G γ)))
    have hb_ω₁ : b ∈ₘ ω₁ := succOrdM_mem_of_infCardinal hω₁_inf hsup_lt
    have hGγ : (G ⬝ₘ γ) = nextXi b := hG_eq γ hγω₁
    have hns := hnext_spec b hb_ω₁
    rw [hGγ]
    refine ⟨hns.1, fun β hβγ => ?_, fun β hβγ => ?_⟩
    · have hih := ih β hβγ (hω₁_spec.1.1.1 γ hγω₁ β hβγ)
      have hGβ_in_ran : (G ⬝ₘ β) ∈ₘ ranM (restrictM G γ) := by
        rw [← appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβγ]
        exact mem_ranM.mpr ⟨β, opairM_appM_mem hrest_fn hβγ⟩
      have hGβ_le_b : (G ⬝ₘ β) ∈ₘ b := by
        have hsub : (G ⬝ₘ β) ⊆ₘ sUnionM (ranM (restrictM G γ)) := fun z hz => mem_sUnionM.mpr ⟨G ⬝ₘ β, hGβ_in_ran, hz⟩
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hih.1)) hsup_ord).mp hsub with hlt | heq
        · exact mem_succOrdM.mpr (Or.inr hlt)
        · exact mem_succOrdM.mpr (Or.inl heq)
      have hβ_lt_b : β ∈ₘ b := by
        rcases (ord_sub_iff (isOrdinalM_mem hγ hβγ) (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hih.1))).mp hih.2.1 with hlt | heq
        · exact (isOrdinalM_mem hω₁_spec.1.1 hb_ω₁).1 _ hGβ_le_b β hlt
        · exact heq ▸ hGβ_le_b
      exact (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hns.1)).1 b hns.2.1 β hβ_lt_b
    · have hih := ih β hβγ (hω₁_spec.1.1.1 γ hγω₁ β hβγ)
      have hGβ_in_ran : (G ⬝ₘ β) ∈ₘ ranM (restrictM G γ) := by
        rw [← appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβγ]
        exact mem_ranM.mpr ⟨β, opairM_appM_mem hrest_fn hβγ⟩
      have hGβ_lt_b : (G ⬝ₘ β) ∈ₘ b := by
        have hsub : (G ⬝ₘ β) ⊆ₘ sUnionM (ranM (restrictM G γ)) := fun z hz => mem_sUnionM.mpr ⟨G ⬝ₘ β, hGβ_in_ran, hz⟩
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hih.1)) hsup_ord).mp hsub with hlt | heq
        · exact mem_succOrdM.mpr (Or.inr hlt)
        · exact mem_succOrdM.mpr (Or.inl heq)
      exact ⟨(isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hns.1)).1 b hns.2.1 _ hGβ_lt_b,
        hns.2.2.1 (G ⬝ₘ β) hih.1 hGβ_lt_b⟩
  let S' := ranM G
  have hS'_sub : S' ⊆ₘ S := fun ξ hξ => by
    rcases mem_ranM.mp hξ with ⟨α, hαξ⟩
    have hα : α ∈ₘ ω₁ := (opairM_mem_prodM.mp (hG_fn.1 _ hαξ)).1
    exact (appM_eq_of_mem hG_fn hαξ) ▸ (hG_props α hα).1
  refine ⟨S', ⟨subM_trans hS'_sub hS.1, fun γ hγ => ?_⟩, hS'_sub, fun ξ₁ ξ₂ hξ₁ hξ₂ hne => ?_⟩
  · have hsγ : succOrdM γ ∈ₘ ω₁ := succOrdM_mem_of_infCardinal hω₁_inf hγ
    refine ⟨G ⬝ₘ succOrdM γ, mem_ranM.mpr ⟨succOrdM γ, opairM_appM_mem hG_fn hsγ⟩, ?_⟩
    exact (hG_props _ hsγ).2.1 γ (mem_succOrdM.mpr (Or.inl rfl))
  · rcases mem_ranM.mp hξ₁ with ⟨α₁, hα₁⟩
    rcases mem_ranM.mp hξ₂ with ⟨α₂, hα₂⟩
    have h1 := (opairM_mem_prodM.mp (hG_fn.1 _ hα₁)).1
    have h2 := (opairM_mem_prodM.mp (hG_fn.1 _ hα₂)).1
    rw [← appM_eq_of_mem hG_fn hα₁, ← appM_eq_of_mem hG_fn hα₂] at hne ⊢
    rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 h1) (isOrdinalM_mem hω₁_spec.1.1 h2) with hlt | heq | hgt
    · exact ((hG_props α₂ h2).2.2 α₁ hlt).2
    · exact (hne (by rw [heq])).elim
    · have hcomm : ((F ⬝ₘ (G ⬝ₘ α₁)) ∩ₘ (F ⬝ₘ (G ⬝ₘ α₂))) = ((F ⬝ₘ (G ⬝ₘ α₂)) ∩ₘ (F ⬝ₘ (G ⬝ₘ α₁))) :=
        extM fun z => by rw [mem_interM, mem_interM]; exact and_comm
      rw [hcomm]; exact ((hG_props α₁ h1).2.2 α₂ hgt).2

/-- **Shanin's Finite `Δ`-System Lemma on `ω₁`**: given any unbounded `S ⊆ ω₁` and
`F : S → finSubM X`, there exist an unbounded `S' ⊆ S` and a finite root `w* ∈ finSubM X` such
that `∀ ξ₁ ≠ ξ₂ ∈ S', (F ⬝ₘ ξ₁) ∩ (F ⬝ₘ ξ₂) = w*`. -/
theorem delta_system_fin_omega1 {S X F : M}
    (hS : IsUnbM (succCardM (omegaM M)) S) (hF : IsFuncM F S (finSubM X)) :
    ∃ S' wstar : M, IsUnbM (succCardM (omegaM M)) S' ∧ S' ⊆ₘ S ∧ wstar ∈ₘ finSubM X ∧
      ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ S' → ξ₂ ∈ₘ S' → ξ₁ ≠ ξ₂ → ((F ⬝ₘ ξ₁) ∩ₘ (F ⬝ₘ ξ₂)) = wstar := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  -- First fix a constant finite cardinality `n ∈ ω` via `pigeonhole_omega1`!
  have hcf_def : DefFn1 M (fun ξ => cardM (F ⬝ₘ ξ)) := DefFn1.comp (DefFn2.fix_left defFn2_appM F) defFn1_cardM
  have hcf_ran : ∀ ξ : M, ξ ∈ₘ S → cardM (F ⬝ₘ ξ) ∈ₘ ω := fun ξ hξ =>
    isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp (appM_mem hF hξ)).2
  obtain ⟨n, hnω, hSn_unb⟩ := pigeonhole_omega1 hS (isFuncM_mkFuncM hcf_def hcf_ran)
  set S₀ := sepM S (Def1.comp_fn (DefFn2.fix_left defFn2_appM (mkFuncM S hcf_def)) (Def1.eq_const n))
  have hS₀_sub : S₀ ⊆ₘ S := sepM_sub _
  have hS₀_card : ∀ ξ : M, ξ ∈ₘ S₀ → cardM (F ⬝ₘ ξ) = n := fun ξ hξ => by
    rcases (mem_sepM _).mp hξ with ⟨hξS, heq⟩
    rwa [appM_mkFuncM hcf_def hcf_ran hξS] at heq
  -- Now prove the `Δ`-system property by induction on `n ∈ ω`!
  have hQ : Def1 M (fun k => ∀ T G : M, IsUnbM ω₁ T → IsFuncM G T (finSubM X) →
      (∀ ξ : M, ξ ∈ₘ T → cardM (G ⬝ₘ ξ) = k) →
      ∃ T' w : M, IsUnbM ω₁ T' ∧ T' ⊆ₘ T ∧ w ∈ₘ finSubM X ∧
        ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ T' → ξ₂ ∈ₘ T' → ξ₁ ≠ ξ₂ → ((G ⬝ₘ ξ₁) ∩ₘ (G ⬝ₘ ξ₂)) = w) := by
    -- 0=k, 1=T, 2=G
    have hunb_d : Definable M (fun xs : Fin 3 → M => IsUnbM ω₁ (xs 1)) :=
      ((Def1.of_def2_right ω₁ def2_subM).reindex (fun _ : Fin 1 => 1)).and
        (Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 3)).imp
          (Definable.ex ((Definable.mem 4 1).and (Definable.mem 3 4)))))
    have hfn_d : Definable M (fun xs : Fin 3 → M => IsFuncM (xs 2) (xs 1) (finSubM X)) :=
      (Def2.of_def3_third (finSubM X) def3_isFuncM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1)
    have hcd_d : Definable M (fun xs : Fin 3 → M => ∀ ξ : M, ξ ∈ₘ xs 1 → cardM (xs 2 ⬝ₘ ξ) = xs 0) := by
      have h5 : Definable M (fun ys : Fin 5 → M => (ys 2 ⬝ₘ ys 3) = ys 4 ∧ cardM (ys 4) = ys 0) :=
        (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4)).and
          (defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 0))
      have hex := (Definable.ex h5).iff_of_equiv (Q := fun ys : Fin 4 → M => cardM (ys 2 ⬝ₘ ys 3) = ys 0) fun ys =>
        ⟨fun ⟨v, h1, h2⟩ => by have h1' : (ys 2 ⬝ₘ ys 3) = v := h1; rw [h1']; exact h2,
         fun h => ⟨ys 2 ⬝ₘ ys 3, rfl, h⟩⟩
      exact Definable.all ((Definable.mem 3 1).imp hex)
    have hconcl : Definable M (fun xs : Fin 3 → M =>
        ∃ T' w : M, IsUnbM ω₁ T' ∧ T' ⊆ₘ xs 1 ∧ w ∈ₘ finSubM X ∧
          ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ T' → ξ₂ ∈ₘ T' → ξ₁ ≠ ξ₂ → ((xs 2 ⬝ₘ ξ₁) ∩ₘ (xs 2 ⬝ₘ ξ₂)) = w) := by
      -- 0=k, 1=T, 2=G, 3=T', 4=w
      have hT'_unb : Definable M (fun ys : Fin 5 → M => IsUnbM ω₁ (ys 3)) :=
        ((Def1.of_def2_right ω₁ def2_subM).reindex (fun _ : Fin 1 => 3)).and
          (Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 5)).imp
            (Definable.ex ((Definable.mem 6 3).and (Definable.mem 5 6)))))
      have hinter_d : Definable M (fun ys : Fin 5 → M =>
          ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ ys 3 → ξ₂ ∈ₘ ys 3 → ξ₁ ≠ ξ₂ → ((ys 2 ⬝ₘ ξ₁) ∩ₘ (ys 2 ⬝ₘ ξ₂)) = ys 4) := by
        have h9 : Definable M (fun zs : Fin 9 → M =>
            (zs 2 ⬝ₘ zs 5) = zs 7 ∧ (zs 2 ⬝ₘ zs 6) = zs 8 ∧ (zs 7 ∩ₘ zs 8) = zs 4) :=
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7)).and
            ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 8)).and
              (defFn2_interM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 4)))
        have hex := (Definable.ex (Definable.ex h9)).iff_of_equiv
          (Q := fun zs : Fin 7 → M => ((zs 2 ⬝ₘ zs 5) ∩ₘ (zs 2 ⬝ₘ zs 6)) = zs 4) fun zs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : (zs 2 ⬝ₘ zs 5) = a := h1; have h2' : (zs 2 ⬝ₘ zs 6) = b := h2; rw [h1', h2']; exact h3,
           fun h => ⟨zs 2 ⬝ₘ zs 5, zs 2 ⬝ₘ zs 6, rfl, rfl, h⟩⟩
        exact Definable.all (Definable.all ((Definable.mem 5 3).imp ((Definable.mem 6 3).imp ((Definable.eq 5 6).not.imp hex))))
      exact Definable.ex (Definable.ex (hT'_unb.and
        ((def2_subM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1)).and
          (((Def1.mem_const (finSubM X)).reindex (fun _ : Fin 1 => 4)).and hinter_d))))
    exact Definable.all (Definable.all (hunb_d.imp (hfn_d.imp (hcd_d.imp hconcl))))
  obtain ⟨S', wstar, hS'_unb, hS'_sub₀, hw_fin, hds⟩ := omegaM_ind hQ
    (fun T G hT _ hcard => by
      refine ⟨T, emptyM M, hT, subM_refl T, mem_finSubM.mpr ⟨emptyM_sub X, isFiniteM_empty⟩, fun ξ₁ ξ₂ h1 _ _ => ?_⟩
      have h0 : (G ⬝ₘ ξ₁) = emptyM M := by
        obtain ⟨e, he⟩ := cardM_eq_iff.mp ((hcard ξ₁ h1).trans (cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 0))).symm)
        exact extM fun z => ⟨fun hz => (notMem_emptyM _ (appM_mem he.1.1 hz)).elim, fun hz => (notMem_emptyM z hz).elim⟩
      rw [h0]; exact extM fun z => by rw [mem_interM]; exact ⟨fun h => (notMem_emptyM z h.1).elim, fun h => (notMem_emptyM z h).elim⟩)
    (fun m hm ih T G hT hG hcard => by
      by_cases hhit : ∃ x : M, x ∈ₘ X ∧
          IsUnbM ω₁ (sepM T (Def1.comp_fn (DefFn2.fix_left defFn2_appM G) (Def1.of_def2_left x Def2.mem)))
      · obtain ⟨x, hxX, hTx_unb⟩ := hhit
        let Tx := sepM T (Def1.comp_fn (DefFn2.fix_left defFn2_appM G) (Def1.of_def2_left x Def2.mem))
        have hG'_def : DefFn1 M (fun ξ => (G ⬝ₘ ξ) \ₘ singM x) :=
          DefFn1.comp (DefFn2.fix_left defFn2_appM G) (DefFn2.fix_right defFn2_sdiffM (singM x))
        have hG'_ran : ∀ ξ : M, ξ ∈ₘ Tx → ((G ⬝ₘ ξ) \ₘ singM x) ∈ₘ finSubM X := fun ξ hξ => by
          have hξT := ((mem_sepM _).mp hξ).1
          have hGξ := mem_finSubM.mp (appM_mem hG hξT)
          exact mem_finSubM.mpr ⟨fun z hz => hGξ.1 z (mem_sdiffM.mp hz).1, isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) hGξ.2⟩
        let G' := mkFuncM Tx hG'_def
        have hG'_card : ∀ ξ : M, ξ ∈ₘ Tx → cardM (G' ⬝ₘ ξ) = m := fun ξ hξ => by
          rw [appM_mkFuncM hG'_def hG'_ran hξ]
          have hξT := ((mem_sepM _).mp hξ).1
          have hxG : x ∈ₘ (G ⬝ₘ ξ) := ((mem_sepM _).mp hξ).2
          exact cardM_sdiff_sing_of_succ hm (hcard ξ hξT) hxG
        obtain ⟨T', w', hT'_unb, hT'_sub, hw'_fin, hds'⟩ := ih Tx G' hTx_unb (isFuncM_mkFuncM hG'_def hG'_ran) hG'_card
        refine ⟨T', insertM x w', hT'_unb, subM_trans hT'_sub (sepM_sub _),
          mem_finSubM.mpr ⟨fun z hz => (mem_insertM.mp hz).elim (· ▸ hxX) ((mem_finSubM.mp hw'_fin).1 z),
            isFiniteM_insert (mem_finSubM.mp hw'_fin).2⟩, fun ξ₁ ξ₂ h1 h2 hne => extM fun z => ?_⟩
        rw [mem_interM, mem_insertM]
        have h1x : x ∈ₘ (G ⬝ₘ ξ₁) := ((mem_sepM _).mp (hT'_sub ξ₁ h1)).2
        have h2x : x ∈ₘ (G ⬝ₘ ξ₂) := ((mem_sepM _).mp (hT'_sub ξ₂ h2)).2
        have heq' := hds' ξ₁ ξ₂ h1 h2 hne
        rw [appM_mkFuncM hG'_def hG'_ran (hT'_sub ξ₁ h1), appM_mkFuncM hG'_def hG'_ran (hT'_sub ξ₂ h2)] at heq'
        by_cases hzx : z = x
        · simp [hzx, h1x, h2x]
        · constructor
          · rintro ⟨h1z, h2z⟩
            refine Or.inr ?_
            rw [← heq', mem_interM, mem_sdiffM, mem_sdiffM, mem_singM]
            exact ⟨⟨h1z, hzx⟩, ⟨h2z, hzx⟩⟩
          · rintro (h | hzw)
            · exact (hzx h).elim
            · rw [← heq', mem_interM, mem_sdiffM, mem_sdiffM] at hzw
              exact ⟨hzw.1.1, hzw.2.1⟩
      · push Not at hhit
        have hbd : ∀ x : M, x ∈ₘ X → ∃ γ : M, γ ∈ₘ ω₁ ∧ ∀ ξ : M, ξ ∈ₘ T → x ∈ₘ (G ⬝ₘ ξ) → ¬ (γ ∈ₘ ξ) := fun x hx => by
          have hno := hhit x hx
          dsimp only [IsUnbM] at hno
          push Not at hno
          obtain ⟨γ, hγ, hall⟩ := hno (subM_trans (sepM_sub _) hT.1)
          exact ⟨γ, hγ, fun ξ hξT hxG => hall ξ ((mem_sepM _).mpr ⟨hξT, hxG⟩)⟩
        obtain ⟨T', hT'_unb, hT'_sub, hdisj⟩ := disjoint_of_bounded_hits hT hG hbd
        exact ⟨T', emptyM M, hT'_unb, hT'_sub, mem_finSubM.mpr ⟨emptyM_sub X, isFiniteM_empty⟩, hdisj⟩)
    n hnω S₀ (restrictM F S₀) hSn_unb (isFuncM_restrict hF hS₀_sub)
    (fun ξ hξ => by rw [appM_restrict hF hS₀_sub hξ]; exact hS₀_card ξ hξ)
  refine ⟨S', wstar, hS'_unb, subM_trans hS'_sub₀ hS₀_sub, hw_fin, fun ξ₁ ξ₂ h1 h2 hne => ?_⟩
  have h := hds ξ₁ ξ₂ h1 h2 hne
  rwa [appM_restrict hF hS₀_sub (hS'_sub₀ ξ₁ h1), appM_restrict hF hS₀_sub (hS'_sub₀ ξ₂ h2)] at h

/-- Thin an unbounded `Δ`-system `F : S → finSubM ω₁` with root `w*` to an unbounded `S' ⊆ S`
such that for all `ξ₁ < ξ₂` in `S'`, every element of `F ⬝ₘ ξ₂ \ w*` is strictly above every
element of `F ⬝ₘ ξ₁` (and strictly above `ξ₁`!). -/
lemma thin_inc_finSub_omega1 {S F wstar : M}
    (hS : IsUnbM (succCardM (omegaM M)) S)
    (hF : IsFuncM F S (finSubM (succCardM (omegaM M))))
    (hds : ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ S → ξ₂ ∈ₘ S → ξ₁ ≠ ξ₂ → ((F ⬝ₘ ξ₁) ∩ₘ (F ⬝ₘ ξ₂)) = wstar) :
    ∃ S' : M, IsUnbM (succCardM (omegaM M)) S' ∧ S' ⊆ₘ S ∧
      ∀ ξ₁ ξ₂ : M, ξ₁ ∈ₘ S' → ξ₂ ∈ₘ S' → ξ₁ ∈ₘ ξ₂ →
        ∀ b : M, b ∈ₘ ((F ⬝ₘ ξ₂) \ₘ wstar) →
          ξ₁ ∈ₘ b ∧ ∀ a : M, a ∈ₘ (F ⬝ₘ ξ₁) → a ∈ₘ b := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_reg : IsRegularCardM ω₁ := succCardM_isRegular hω_inf
  -- For any `γ ∈ ω₁`, at most `|γ| < ω₁` many `ξ ∈ S` can have `(F ⬝ₘ ξ \ wstar) ∩ succOrdM γ ≠ ∅`,
  -- because the sets `F ⬝ₘ ξ \ wstar` are PAIRWISE DISJOINT!
  have hex_above : ∀ γ : M, γ ∈ₘ ω₁ → ∃ ξ : M, ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧
      ∀ b : M, b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) → γ ∈ₘ b := fun γ hγ => by
    have hP_def : Def2 M (fun ξ b => b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) ∧ b ∈ₘ succOrdM γ) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (F ⬝ₘ xs 0) = xs 2 ∧ (xs 2 \ₘ wstar) = xs 3 ∧ xs 1 ∈ₘ xs 3 ∧ xs 1 ∈ₘ succOrdM γ) :=
        ((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (((DefFn2.fix_right defFn2_sdiffM wstar).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            ((Definable.mem 1 3).and ((Def1.mem_const (succOrdM γ)).reindex (fun _ : Fin 1 => 1))))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨v, d, h1, h2, h3, h4⟩ => by
           have h1' : (F ⬝ₘ xs 0) = v := h1; have h2' : (v \ₘ wstar) = d := h2
           dsimp only; rw [h1', h2']; exact ⟨h3, h4⟩,
         fun ⟨h3, h4⟩ => ⟨F ⬝ₘ xs 0, (F ⬝ₘ xs 0) \ₘ wstar, rfl, rfl, h3, h4⟩⟩
    let Bad := sepM S (Def1.ex_of_def2 hP_def)
    -- Map each `ξ ∈ Bad` to the least `b ∈ (F ⬝ₘ ξ \ wstar) ∩ succOrdM γ`: this is INJECTIVE because `F ⬝ₘ ξ \ wstar` are disjoint!
    have hBad_card : CardLeM Bad (succOrdM γ) := by
      let pickB : M → M := fun ξ => open Classical in
        if hξ : ξ ∈ₘ Bad then Classical.choose (ord_least (Def1.of_def2_left ξ hP_def) (by
          obtain ⟨b, hb1, hb2⟩ := ((mem_sepM _).mp hξ).2
          exact ⟨b, isOrdinalM_mem (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ)) hb2, hb1, hb2⟩))
        else emptyM M
      have hpick_spec : ∀ ξ : M, ξ ∈ₘ Bad →
          pickB ξ ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) ∧ pickB ξ ∈ₘ succOrdM γ ∧
          ∀ b : M, b ∈ₘ pickB ξ → ¬ (b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) ∧ b ∈ₘ succOrdM γ) := fun ξ hξ => by
        dsimp only [pickB]; simp only [hξ, ↓reduceDIte]
        have hch := Classical.choose_spec (ord_least (Def1.of_def2_left ξ hP_def) (by
          obtain ⟨b, hb1, hb2⟩ := ((mem_sepM _).mp hξ).2
          exact ⟨b, isOrdinalM_mem (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ)) hb2, hb1, hb2⟩))
        exact ⟨hch.2.1.1, hch.2.1.2, hch.2.2⟩
      have hpick_def : DefFn1 M pickB := by
        have hmin : Def2 M (fun ξ y => ξ ∈ₘ Bad ∧ (y ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) ∧ y ∈ₘ succOrdM γ) ∧
            ∀ b : M, b ∈ₘ y → ¬ (b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) ∧ b ∈ₘ succOrdM γ)) :=
          (Def2.of_def1_left (Def1.mem_const Bad)).and
            (hP_def.and (Definable.all ((Definable.mem 2 1).imp
              ((hP_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).not))))
        exact (hmin.or ((Def2.of_def1_left (Def1.mem_const Bad).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun ξ y => by
          constructor
          · rintro (⟨hξ, hy, hly⟩ | ⟨hξ, rfl⟩)
            · have hs := hpick_spec ξ hξ
              rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ)) hs.2.1)
                (isOrdinalM_mem (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ)) hy.2) with hlt | heq | hgt
              · exact (hly (pickB ξ) hlt ⟨hs.1, hs.2.1⟩).elim
              · exact heq
              · exact (hs.2.2 y hgt hy).elim
            · dsimp only [pickB]; simp [hξ]
          · intro heq; rw [← heq]
            by_cases hξ : ξ ∈ₘ Bad
            · exact Or.inl ⟨hξ, ⟨(hpick_spec ξ hξ).1, (hpick_spec ξ hξ).2.1⟩, (hpick_spec ξ hξ).2.2⟩
            · exact Or.inr ⟨hξ, by dsimp only [pickB]; simp [hξ]⟩
      refine ⟨mkFuncM Bad hpick_def, isFuncM_mkFuncM hpick_def (fun ξ hξ => (hpick_spec ξ hξ).2.1), fun ξ₁ h1 ξ₂ h2 heq => ?_⟩
      rw [appM_mkFuncM hpick_def (fun ξ hξ => (hpick_spec ξ hξ).2.1) h1,
          appM_mkFuncM hpick_def (fun ξ hξ => (hpick_spec ξ hξ).2.1) h2] at heq
      by_contra hne
      have hb1 := (hpick_spec ξ₁ h1).1
      have hb2 := heq ▸ (hpick_spec ξ₂ h2).1
      have hin : pickB ξ₁ ∈ₘ ((F ⬝ₘ ξ₁) ∩ₘ (F ⬝ₘ ξ₂)) := mem_interM.mpr ⟨(mem_sdiffM.mp hb1).1, (mem_sdiffM.mp hb2).1⟩
      rw [hds ξ₁ ξ₂ ((mem_sepM _).mp h1).1 ((mem_sepM _).mp h2).1 hne] at hin
      exact (mem_sdiffM.mp hb1).2 hin
    -- Since `|Bad| ≤ succOrdM γ < ω₁`, `Bad` is bounded below some `δ ∈ ω₁`!
    have hBad_not_unb : ¬ IsUnbM ω₁ Bad := fun hu => by
      have hs_lt : succOrdM γ ∈ₘ ω₁ := succOrdM_mem_of_infCardinal hω₁_inf hγ
      have hcs_lt : cardM (succOrdM γ) ∈ₘ ω₁ := by
        have hle := cardM_sub_ord (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ))
        rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_succ (isOrdinalM_mem hω₁_spec.1.1 hγ))).mp hle with hl | he
        · exact hω₁_spec.1.1.1 _ hs_lt _ hl
        · rw [he]; exact hs_lt
      have hcb_le : cardM Bad ⊆ₘ cardM (succOrdM γ) := cardM_le_iff.mpr hBad_card
      have hcb_eq : cardM Bad = ω₁ := (cardM_eq_iff.mpr (isUnbM_cardEq_omega1 hu)).trans (cardM_eq_self hω₁_spec.1)
      rw [hcb_eq] at hcb_le
      exact mem_irreflM _ (hcb_le _ hcs_lt)
    dsimp only [IsUnbM] at hBad_not_unb
    push Not at hBad_not_unb
    obtain ⟨δ₀, hδ₀, hδ₀bd⟩ := hBad_not_unb (subM_trans (sepM_sub _) hS.1)
    let δ := δ₀ ∪ₘ γ
    have hδ_ω₁ : δ ∈ₘ ω₁ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_spec.1.1 hδ₀) (isOrdinalM_mem hω₁_spec.1.1 hγ) with h | h
      · show δ₀ ∪ₘ γ ∈ₘ ω₁; rw [h]; exact hδ₀
      · show δ₀ ∪ₘ γ ∈ₘ ω₁; rw [h]; exact hγ
    obtain ⟨ξ, hξS, hδξ⟩ := hS.2 δ hδ_ω₁
    have hδ₀ξ : δ₀ ∈ₘ ξ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_spec.1.1 hδ₀) (isOrdinalM_mem hω₁_spec.1.1 hγ) with h | h
      · exact h ▸ hδξ
      · have hsub : δ₀ ⊆ₘ γ := fun z hz => by have : z ∈ₘ δ := mem_unionM.mpr (Or.inl hz); show z ∈ₘ γ; rwa [← h]
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_spec.1.1 hδ₀) (isOrdinalM_mem hω₁_spec.1.1 hγ)).mp hsub with hl | he
        · exact (isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS)).1 γ (h ▸ hδξ) δ₀ hl
        · exact he.symm ▸ (h ▸ hδξ)
    have hγξ : γ ∈ₘ ξ := by
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_spec.1.1 hδ₀) (isOrdinalM_mem hω₁_spec.1.1 hγ) with h | h
      · have hsub : γ ⊆ₘ δ₀ := fun z hz => by have : z ∈ₘ δ := mem_unionM.mpr (Or.inr hz); show z ∈ₘ δ₀; rwa [← h]
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_spec.1.1 hγ) (isOrdinalM_mem hω₁_spec.1.1 hδ₀)).mp hsub with hl | he
        · exact (isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS)).1 δ₀ (h ▸ hδξ) γ hl
        · exact he.symm ▸ (h ▸ hδξ)
      · exact h ▸ hδξ
    have hnotBad : ¬ (ξ ∈ₘ Bad) := fun hB => hδ₀bd ξ hB hδ₀ξ
    refine ⟨ξ, hξS, hγξ, fun b hb => ?_⟩
    have hb_ω₁ : b ∈ₘ ω₁ := (mem_finSubM.mp (appM_mem hF hξS)).1 b (mem_sdiffM.mp hb).1
    rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 hγ) (isOrdinalM_mem hω₁_spec.1.1 hb_ω₁) with hlt | heq | hgt
    · exact hlt
    · exact (hnotBad ((mem_sepM _).mpr ⟨hξS, b, hb, heq ▸ mem_succOrdM.mpr (Or.inl rfl)⟩)).elim
    · exact (hnotBad ((mem_sepM _).mpr ⟨hξS, b, hb, mem_succOrdM.mpr (Or.inr hgt)⟩)).elim
  -- Now define `G : ω₁ → S` by transfinite recursion picking `next` above `sup {ξ ∪ F ⬝ₘ ξ | ξ ∈ ran(G ↾ α)}`!
  have hStep_def : Def2 M (fun γ ξ => ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧ ∀ b : M, b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) → γ ∈ₘ b) := by
    have hall : Def2 M (fun γ ξ => ∀ b : M, b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) → γ ∈ₘ b) := by
      have h5 : Definable M (fun ys : Fin 5 → M => (F ⬝ₘ ys 1) = ys 3 ∧ (ys 3 \ₘ wstar) = ys 4 ∧ ys 2 ∈ₘ ys 4) :=
        ((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
          (((DefFn2.fix_right defFn2_sdiffM wstar).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
            (Definable.mem 2 4))
      have hprem := (Definable.ex (Definable.ex h5)).iff_of_equiv (Q := fun ys : Fin 3 → M => ys 2 ∈ₘ ((F ⬝ₘ ys 1) \ₘ wstar)) fun ys =>
        ⟨fun ⟨v, d, h1, h2, h3⟩ => by have h1' : (F ⬝ₘ ys 1) = v := h1; have h2' : (v \ₘ wstar) = d := h2; rw [h1', h2']; exact h3,
         fun h => ⟨F ⬝ₘ ys 1, (F ⬝ₘ ys 1) \ₘ wstar, rfl, rfl, h⟩⟩
      exact Definable.all (hprem.imp (Definable.mem 0 2))
    exact (Def2.of_def1_right (Def1.mem_const S)).and ((Definable.mem 0 1).and hall)
  let nextXi : M → M := fun γ => open Classical in
    if hγ : γ ∈ₘ ω₁ then Classical.choose (ord_least (Def1.of_def2_left γ hStep_def) (by
      obtain ⟨ξ, hξS, hγξ, hb⟩ := hex_above γ hγ
      exact ⟨ξ, isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS), hξS, hγξ, hb⟩))
    else emptyM M
  have hnext_spec : ∀ γ : M, γ ∈ₘ ω₁ →
      nextXi γ ∈ₘ S ∧ γ ∈ₘ nextXi γ ∧ (∀ b : M, b ∈ₘ ((F ⬝ₘ nextXi γ) \ₘ wstar) → γ ∈ₘ b) ∧
      (∀ ξ : M, ξ ∈ₘ nextXi γ → ¬ (ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧ ∀ b : M, b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) → γ ∈ₘ b)) := fun γ hγ => by
    dsimp only [nextXi]; simp only [hγ, ↓reduceDIte]
    have hch := Classical.choose_spec (ord_least (Def1.of_def2_left γ hStep_def) (by
      obtain ⟨ξ, hξS, hγξ, hb⟩ := hex_above γ hγ
      exact ⟨ξ, isOrdinalM_mem hω₁_spec.1.1 (hS.1 ξ hξS), hξS, hγξ, hb⟩))
    exact ⟨hch.2.1.1, hch.2.1.2.1, hch.2.1.2.2, hch.2.2⟩
  have hnext_def : DefFn1 M nextXi := by
    have hmin : Def2 M (fun γ y => γ ∈ₘ ω₁ ∧
        (y ∈ₘ S ∧ γ ∈ₘ y ∧ ∀ b : M, b ∈ₘ ((F ⬝ₘ y) \ₘ wstar) → γ ∈ₘ b) ∧
        ∀ ξ : M, ξ ∈ₘ y → ¬ (ξ ∈ₘ S ∧ γ ∈ₘ ξ ∧ ∀ b : M, b ∈ₘ ((F ⬝ₘ ξ) \ₘ wstar) → γ ∈ₘ b)) :=
      (Def2.of_def1_left (Def1.mem_const ω₁)).and
        (hStep_def.and (Definable.all ((Definable.mem 2 1).imp
          ((hStep_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).not))))
    exact (hmin.or ((Def2.of_def1_left (Def1.mem_const ω₁).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun γ y => by
      constructor
      · rintro (⟨hγ, hy, hly⟩ | ⟨hγ, rfl⟩)
        · have hs := hnext_spec γ hγ
          rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hs.1)) (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hy.1)) with hlt | heq | hgt
          · exact (hly (nextXi γ) hlt ⟨hs.1, hs.2.1, hs.2.2.1⟩).elim
          · exact heq
          · exact (hs.2.2.2 y hgt hy).elim
        · dsimp only [nextXi]; simp [hγ]
      · intro heq; rw [← heq]
        by_cases hγ : γ ∈ₘ ω₁
        · exact Or.inl ⟨hγ, ⟨(hnext_spec γ hγ).1, (hnext_spec γ hγ).2.1, (hnext_spec γ hγ).2.2.1⟩, (hnext_spec γ hγ).2.2.2⟩
        · exact Or.inr ⟨hγ, by dsimp only [nextXi]; simp [hγ]⟩
  -- Define `supOf f := succOrdM (sUnionM (ranM f) ∪ₘ sUnionM (sUnionM (imageM (ranM f) (F ⬝ₘ ·))))`!
  let supOf : M → M := fun f =>
    succOrdM (sUnionM (ranM f) ∪ₘ sUnionM (sUnionM (imageM (ranM f) (DefFn2.fix_left defFn2_appM F))))
  have hsupOf_def : DefFn1 M supOf := by
    have himg : DefFn1 M (fun A => imageM A (DefFn2.fix_left defFn2_appM F)) := by
      have h3 : Def3 M (fun A y z => z ∈ₘ y ↔ ∃ ξ : M, ξ ∈ₘ A ∧ (F ⬝ₘ ξ) = z) := by
        have hr : Def3 M (fun A _ z => ∃ ξ : M, ξ ∈ₘ A ∧ (F ⬝ₘ ξ) = z) :=
          Definable.ex ((Definable.mem 3 0).and
            ((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))
        exact (Def3.of_def2_12 Def2.mem.swap).iff hr
      exact (Def2.all_of_def3 h3).iff_of_equiv fun A y =>
        ⟨fun h => extM fun z => (mem_imageM _).trans (h z).symm,
         fun h z => by rw [← h]; exact mem_imageM _⟩
    have hp1 : DefFn1 M (fun f => sUnionM (ranM f)) := DefFn1.comp defFn1_ranM defFn1_sUnionM
    have hp2 : DefFn1 M (fun f => sUnionM (sUnionM (imageM (ranM f) (DefFn2.fix_left defFn2_appM F)))) :=
      DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_ranM himg) defFn1_sUnionM) defFn1_sUnionM
    have hun : DefFn1 M (fun f => sUnionM (ranM f) ∪ₘ sUnionM (sUnionM (imageM (ranM f) (DefFn2.fix_left defFn2_appM F)))) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          sUnionM (ranM (xs 0)) = xs 2 ∧ sUnionM (sUnionM (imageM (ranM (xs 0)) (DefFn2.fix_left defFn2_appM F))) = xs 3 ∧
          (xs 2 ∪ₘ xs 3) = xs 1) :=
        (hp1.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          ((hp2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            (defFn2_unionM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : sUnionM (ranM (xs 0)) = a := h1; have h2' : sUnionM (sUnionM (imageM (ranM (xs 0)) (DefFn2.fix_left defFn2_appM F))) = b := h2; dsimp only; rw [h1', h2']; exact h3,
         fun h => ⟨_, _, rfl, rfl, h⟩⟩
    exact DefFn1.comp hun defFn1_succOrdM
  obtain ⟨G, hG_app⟩ := transfinite_rec (DefFn1.comp hsupOf_def hnext_def) ω₁ hω₁_spec.1.1
  have hG_fn : IsFuncM G ω₁ (ranM G) := hG_app.2.1
  have hG_eq : ∀ α : M, α ∈ₘ ω₁ → (G ⬝ₘ α) = nextXi (supOf (restrictM G α)) := hG_app.2.2
  have hG_props : ∀ α : M, α ∈ₘ ω₁ →
      (G ⬝ₘ α) ∈ₘ S ∧ α ⊆ₘ (G ⬝ₘ α) ∧
      (∀ β : M, β ∈ₘ α → (G ⬝ₘ β) ∈ₘ (G ⬝ₘ α) ∧
        ∀ b : M, b ∈ₘ ((F ⬝ₘ (G ⬝ₘ α)) \ₘ wstar) →
          (G ⬝ₘ β) ∈ₘ b ∧ ∀ a : M, a ∈ₘ (F ⬝ₘ (G ⬝ₘ β)) → a ∈ₘ b) := by
    have hQ : Def1 M (fun α => α ∈ₘ ω₁ →
        (G ⬝ₘ α) ∈ₘ S ∧ α ⊆ₘ (G ⬝ₘ α) ∧
        (∀ β : M, β ∈ₘ α → (G ⬝ₘ β) ∈ₘ (G ⬝ₘ α) ∧
          ∀ b : M, b ∈ₘ ((F ⬝ₘ (G ⬝ₘ α)) \ₘ wstar) →
            (G ⬝ₘ β) ∈ₘ b ∧ ∀ a : M, a ∈ₘ (F ⬝ₘ (G ⬝ₘ β)) → a ∈ₘ b)) := by
      have c1 : Def1 M (fun α => (G ⬝ₘ α) ∈ₘ S) := Def1.comp_fn (DefFn2.fix_left defFn2_appM G) (Def1.mem_const S)
      have c2 : Def1 M (fun α => α ⊆ₘ (G ⬝ₘ α)) := by
        have h2 : Definable M (fun xs : Fin 2 → M => (G ⬝ₘ xs 0) = xs 1 ∧ xs 0 ⊆ₘ xs 1) :=
          (DefFn2.fix_left defFn2_appM G).and def2_subM
        exact (Definable.ex h2).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2⟩ => by have h1' : (G ⬝ₘ xs 0) = v := h1; dsimp only; rw [h1']; exact h2,
           fun h => ⟨G ⬝ₘ xs 0, rfl, h⟩⟩
      have c3 : Def1 M (fun α => ∀ β : M, β ∈ₘ α → (G ⬝ₘ β) ∈ₘ (G ⬝ₘ α) ∧
          ∀ b : M, b ∈ₘ ((F ⬝ₘ (G ⬝ₘ α)) \ₘ wstar) →
            (G ⬝ₘ β) ∈ₘ b ∧ ∀ a : M, a ∈ₘ (F ⬝ₘ (G ⬝ₘ β)) → a ∈ₘ b) := by
        have h6 : Definable M (fun ys : Fin 6 → M =>
            -- 0=α, 1=β, 2=G⬝β, 3=G⬝α, 4=F⬝(G⬝β), 5=F⬝(G⬝α)
            (G ⬝ₘ ys 1) = ys 2 ∧ (G ⬝ₘ ys 0) = ys 3 ∧ (F ⬝ₘ ys 2) = ys 4 ∧ (F ⬝ₘ ys 3) = ys 5 ∧
            ys 2 ∈ₘ ys 3 ∧ ∀ b : M, b ∈ₘ (ys 5 \ₘ wstar) → ys 2 ∈ₘ b ∧ ∀ a : M, a ∈ₘ ys 4 → a ∈ₘ b) := by
          have hb : Definable M (fun ys : Fin 6 → M =>
              ∀ b : M, b ∈ₘ (ys 5 \ₘ wstar) → ys 2 ∈ₘ b ∧ ∀ a : M, a ∈ₘ ys 4 → a ∈ₘ b) := by
            have hprem : Definable M (fun zs : Fin 7 → M => zs 6 ∈ₘ (zs 5 \ₘ wstar)) := by
              have h8 : Definable M (fun ws : Fin 8 → M => (ws 5 \ₘ wstar) = ws 7 ∧ ws 6 ∈ₘ ws 7) :=
                ((DefFn2.fix_right defFn2_sdiffM wstar).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7)).and
                  (Definable.mem 6 7)
              exact (Definable.ex h8).iff_of_equiv fun zs =>
                ⟨fun ⟨d, h1, h2⟩ => by have h1' : (zs 5 \ₘ wstar) = d := h1; rw [h1']; exact h2,
                 fun h => ⟨zs 5 \ₘ wstar, rfl, h⟩⟩
            exact Definable.all (hprem.imp
              ((Definable.mem 2 6).and (Definable.all ((Definable.mem 7 4).imp (Definable.mem 7 6)))))
          exact ((DefFn2.fix_left defFn2_appM G).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
            (((DefFn2.fix_left defFn2_appM G).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
              (((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
                (((DefFn2.fix_left defFn2_appM F).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).and
                  ((Definable.mem 2 3).and hb))))
        have hex := (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv
          (Q := fun xs : Fin 2 → M => (G ⬝ₘ xs 1) ∈ₘ (G ⬝ₘ xs 0) ∧
            ∀ b : M, b ∈ₘ ((F ⬝ₘ (G ⬝ₘ xs 0)) \ₘ wstar) → (G ⬝ₘ xs 1) ∈ₘ b ∧ ∀ a : M, a ∈ₘ (F ⬝ₘ (G ⬝ₘ xs 1)) → a ∈ₘ b) fun xs =>
          ⟨fun ⟨g1, g0, f1, f0, h1, h2, h3, h4, h5, h6⟩ => by
             have h1' : (G ⬝ₘ xs 1) = g1 := h1; have h2' : (G ⬝ₘ xs 0) = g0 := h2
             have h3' : (F ⬝ₘ g1) = f1 := h3; have h4' : (F ⬝ₘ g0) = f0 := h4
             rw [h1', h2', h3', h4']; exact ⟨h5, h6⟩,
           fun ⟨h5, h6⟩ => ⟨G ⬝ₘ xs 1, G ⬝ₘ xs 0, F ⬝ₘ (G ⬝ₘ xs 1), F ⬝ₘ (G ⬝ₘ xs 0), rfl, rfl, rfl, rfl, h5, h6⟩⟩
        exact Definable.all ((Definable.mem 1 0).imp hex)
      exact (Def1.mem_const ω₁).imp (c1.and (c2.and c3))
    intro α hα
    refine ord_ind hQ (fun γ hγ ih hγω₁ => ?_) α (isOrdinalM_mem hω₁_spec.1.1 hα) hα
    -- Show `supOf (restrictM G γ) ∈ ω₁` because `γ < ω₁` and each `F ⬝ₘ (G ⬝ₘ β)` is finite in `ω₁`!
    have hrest_fn : IsFuncM (restrictM G γ) γ ω₁ := by
      have hr := isFuncM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁)
      refine ⟨fun r hr' => ?_, fun β hβ => ?_⟩
      · rcases mem_prodM.mp (hr.1 r hr') with ⟨β, hβ, y, _, rfl⟩
        have hyeq := (appM_eq_of_mem hr hr').symm.trans (appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβ)
        exact opairM_mem_prodM.mpr ⟨hβ, hyeq ▸ hS.1 _ (ih β hβ (hω₁_spec.1.1.1 γ hγω₁ β hβ)).1⟩
      · obtain ⟨y, _, hβy, hu⟩ := hr.2 β hβ
        have hyeq := (appM_eq_of_mem hr hβy).symm.trans (appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβ)
        exact ⟨y, hyeq ▸ hS.1 _ (ih β hβ (hω₁_spec.1.1.1 γ hγω₁ β hβ)).1, hβy, hu⟩
    have hbd_fn_def : DefFn1 M (fun β => (G ⬝ₘ β) ∪ₘ sUnionM (F ⬝ₘ (G ⬝ₘ β))) := by
      have h3 : Definable M (fun xs : Fin 3 → M =>
          (G ⬝ₘ xs 0) = xs 2 ∧ (xs 2 ∪ₘ sUnionM (F ⬝ₘ xs 2)) = xs 1) := by
        have h4 : Definable M (fun ys : Fin 4 → M =>
            (G ⬝ₘ ys 0) = ys 2 ∧ sUnionM (F ⬝ₘ ys 2) = ys 3 ∧ (ys 2 ∪ₘ ys 3) = ys 1) :=
          ((DefFn2.fix_left defFn2_appM G).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
            (((DefFn1.comp (DefFn2.fix_left defFn2_appM F) defFn1_sUnionM).reindex
                (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
              (defFn2_unionM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)))
        exact (Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨v, h1, h2, h3⟩ => by have h1' : (G ⬝ₘ xs 0) = xs 2 := h1; have h2' : sUnionM (F ⬝ₘ xs 2) = v := h2; exact ⟨h1', h2' ▸ h3⟩,
           fun ⟨h1, h3⟩ => ⟨sUnionM (F ⬝ₘ xs 2), h1, rfl, h3⟩⟩
      exact (Definable.ex h3).iff_of_equiv fun xs =>
        ⟨fun ⟨g, h1, h2⟩ => by have h1' : (G ⬝ₘ xs 0) = g := h1; dsimp only; rw [h1']; exact h2,
         fun h => ⟨G ⬝ₘ xs 0, rfl, h⟩⟩
    have hbd_ran : ∀ β : M, β ∈ₘ γ → ((G ⬝ₘ β) ∪ₘ sUnionM (F ⬝ₘ (G ⬝ₘ β))) ∈ₘ ω₁ := fun β hβ => by
      have hGβS := (ih β hβ (hω₁_spec.1.1.1 γ hγω₁ β hβ)).1
      have hFβ := mem_finSubM.mp (appM_mem hF hGβS)
      -- `F ⬝ₘ (G ⬝ₘ β)` is a finite subset of `ω₁`, so its `sUnionM` is an ordinal `< ω₁`!
      have hsu_ord : IsOrdinalM (sUnionM (F ⬝ₘ (G ⬝ₘ β))) := isOrdinalM_sUnion fun a ha => isOrdinalM_mem hω₁_spec.1.1 (hFβ.1 a ha)
      have hsu_lt : sUnionM (F ⬝ₘ (G ⬝ₘ β)) ∈ₘ ω₁ := by
        obtain ⟨e, he⟩ := cardM_cardEq (F ⬝ₘ (G ⬝ₘ β))
        have he_ω₁ : IsFuncM e (cardM (F ⬝ₘ (G ⬝ₘ β))) ω₁ :=
          ⟨fun r hr => by rcases mem_prodM.mp (he.1.1.1 r hr) with ⟨i, hi, a, ha, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hFβ.1 a ha⟩,
           fun i hi => by obtain ⟨a, ha, hia, hu⟩ := he.1.1.2 i hi; exact ⟨a, hFβ.1 a ha, hia, hu⟩⟩
        have hc_lt : cardM (F ⬝ₘ (G ⬝ₘ β)) ∈ₘ ω₁ := hω₁_inf.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp hFβ.2)
        obtain ⟨δ₁, hδ₁, hδ₁bd⟩ := hω₁_reg.2 _ e hc_lt he_ω₁
        have hsub : sUnionM (F ⬝ₘ (G ⬝ₘ β)) ⊆ₘ δ₁ := fun z hz => by
          rcases mem_sUnionM.mp hz with ⟨a, ha, hza⟩
          obtain ⟨i, hi, rfl⟩ := he.2 a ha
          exact (isOrdinalM_mem hω₁_spec.1.1 hδ₁).1 _ (hδ₁bd i hi) z hza
        rcases (ord_sub_iff hsu_ord (isOrdinalM_mem hω₁_spec.1.1 hδ₁)).mp hsub with hl | heq
        · exact hω₁_spec.1.1.1 δ₁ hδ₁ _ hl
        · exact heq ▸ hδ₁
      rcases ord_union_eq_max (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hGβS)) hsu_ord with h | h
      · rw [h]; exact hS.1 _ hGβS
      · rw [h]; exact hsu_lt
    obtain ⟨δ, hδ_ω₁, hδbd⟩ := hω₁_reg.2 γ (mkFuncM γ hbd_fn_def) hγω₁ (isFuncM_mkFuncM hbd_fn_def hbd_ran)
    let U := sUnionM (ranM (restrictM G γ)) ∪ₘ sUnionM (sUnionM (imageM (ranM (restrictM G γ)) (DefFn2.fix_left defFn2_appM F)))
    have hU_sub_δ : U ⊆ₘ δ := fun z hz => by
      rcases mem_unionM.mp hz with h1 | h2
      · rcases mem_sUnionM.mp h1 with ⟨y, hy, hzy⟩
        rcases mem_ranM.mp hy with ⟨β, hβy⟩
        have hβγ := (opairM_mem_prodM.mp (hrest_fn.1 _ hβy)).1
        have hy_eq : y = (G ⬝ₘ β) := (appM_eq_of_mem hrest_fn hβy).symm.trans (appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβγ)
        have hlt := hδbd β hβγ
        rw [appM_mkFuncM hbd_fn_def hbd_ran hβγ] at hlt
        exact (isOrdinalM_mem hω₁_spec.1.1 hδ_ω₁).1 _ hlt z (mem_unionM.mpr (Or.inl (hy_eq ▸ hzy)))
      · rcases mem_sUnionM.mp h2 with ⟨a, ha, hza⟩
        rcases mem_sUnionM.mp ha with ⟨A, hA, haA⟩
        rcases (mem_imageM _).mp hA with ⟨y, hy, rfl⟩
        rcases mem_ranM.mp hy with ⟨β, hβy⟩
        have hβγ := (opairM_mem_prodM.mp (hrest_fn.1 _ hβy)).1
        have hy_eq : y = (G ⬝ₘ β) := (appM_eq_of_mem hrest_fn hβy).symm.trans (appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβγ)
        have hlt := hδbd β hβγ
        rw [appM_mkFuncM hbd_fn_def hbd_ran hβγ] at hlt
        exact (isOrdinalM_mem hω₁_spec.1.1 hδ_ω₁).1 _ hlt z
          (mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨a, hy_eq ▸ haA, hza⟩)))
    have hU_ord : IsOrdinalM U := by
      have ho1 : IsOrdinalM (sUnionM (ranM (restrictM G γ))) := isOrdinalM_sUnion fun y hy => by
        rcases mem_ranM.mp hy with ⟨β, hβy⟩; exact isOrdinalM_mem hω₁_spec.1.1 (opairM_mem_prodM.mp (hrest_fn.1 _ hβy)).2
      have ho2 : IsOrdinalM (sUnionM (sUnionM (imageM (ranM (restrictM G γ)) (DefFn2.fix_left defFn2_appM F)))) :=
        isOrdinalM_sUnion fun a ha => by
          rcases mem_sUnionM.mp ha with ⟨A, hA, haA⟩
          rcases (mem_imageM _).mp hA with ⟨y, hy, rfl⟩
          rcases mem_ranM.mp hy with ⟨β, hβy⟩
          have hβγ := (opairM_mem_prodM.mp (hrest_fn.1 _ hβy)).1
          have hy_eq : y = (G ⬝ₘ β) := (appM_eq_of_mem hrest_fn hβy).symm.trans (appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβγ)
          exact isOrdinalM_mem hω₁_spec.1.1 ((mem_finSubM.mp (appM_mem hF (hy_eq ▸ (ih β hβγ (hω₁_spec.1.1.1 γ hγω₁ β hβγ)).1))).1 a haA)
      rcases ord_union_eq_max ho1 ho2 with h | h
      · show IsOrdinalM (_ ∪ₘ _); rw [h]; exact ho1
      · show IsOrdinalM (_ ∪ₘ _); rw [h]; exact ho2
    have hU_lt : U ∈ₘ ω₁ := by
      rcases (ord_sub_iff hU_ord (isOrdinalM_mem hω₁_spec.1.1 hδ_ω₁)).mp hU_sub_δ with hl | heq
      · exact hω₁_spec.1.1.1 δ hδ_ω₁ _ hl
      · exact heq ▸ hδ_ω₁
    have hb_ω₁ : supOf (restrictM G γ) ∈ₘ ω₁ := succOrdM_mem_of_infCardinal hω₁_inf hU_lt
    have hGγ : (G ⬝ₘ γ) = nextXi (supOf (restrictM G γ)) := hG_eq γ hγω₁
    have hns := hnext_spec _ hb_ω₁
    rw [hGγ]
    have hGβ_lt_b : ∀ β : M, β ∈ₘ γ → (G ⬝ₘ β) ∈ₘ supOf (restrictM G γ) := fun β hβγ => by
      have hih := ih β hβγ (hω₁_spec.1.1.1 γ hγω₁ β hβγ)
      have hGβ_in_ran : (G ⬝ₘ β) ∈ₘ ranM (restrictM G γ) := by
        rw [← appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβγ]
        exact mem_ranM.mpr ⟨β, opairM_appM_mem hrest_fn hβγ⟩
      have hsub : (G ⬝ₘ β) ⊆ₘ U := fun z hz => mem_unionM.mpr (Or.inl (mem_sUnionM.mpr ⟨G ⬝ₘ β, hGβ_in_ran, hz⟩))
      rcases (ord_sub_iff (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hih.1)) hU_ord).mp hsub with hl | heq
      · exact mem_succOrdM.mpr (Or.inr hl)
      · exact mem_succOrdM.mpr (Or.inl heq)
    refine ⟨hns.1, fun β hβγ => ?_, fun β hβγ => ?_⟩
    · have hih := ih β hβγ (hω₁_spec.1.1.1 γ hγω₁ β hβγ)
      have hβ_lt_b : β ∈ₘ supOf (restrictM G γ) := by
        rcases (ord_sub_iff (isOrdinalM_mem hγ hβγ) (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hih.1))).mp hih.2.1 with hl | heq
        · exact (isOrdinalM_mem hω₁_spec.1.1 hb_ω₁).1 _ (hGβ_lt_b β hβγ) β hl
        · exact heq ▸ hGβ_lt_b β hβγ
      exact (isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hns.1)).1 _ hns.2.1 β hβ_lt_b
    · refine ⟨(isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ hns.1)).1 _ hns.2.1 _ (hGβ_lt_b β hβγ), fun b hb => ?_⟩
      have hbb : supOf (restrictM G γ) ∈ₘ b := hns.2.2.1 b hb
      have hb_ord : IsOrdinalM b := isOrdinalM_mem hω₁_spec.1.1 ((mem_finSubM.mp (appM_mem hF hns.1)).1 b (mem_sdiffM.mp hb).1)
      refine ⟨hb_ord.1 _ hbb _ (hGβ_lt_b β hβγ), fun a ha => ?_⟩
      have hih := ih β hβγ (hω₁_spec.1.1.1 γ hγω₁ β hβγ)
      have hGβ_in_ran : (G ⬝ₘ β) ∈ₘ ranM (restrictM G γ) := by
        rw [← appM_restrict hG_fn (hω₁_spec.1.1.1 γ hγω₁) hβγ]
        exact mem_ranM.mpr ⟨β, opairM_appM_mem hrest_fn hβγ⟩
      have ha_sub_U : a ⊆ₘ U := fun z hz =>
        mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨a, mem_sUnionM.mpr ⟨F ⬝ₘ (G ⬝ₘ β), (mem_imageM _).mpr ⟨G ⬝ₘ β, hGβ_in_ran, rfl⟩, ha⟩, hz⟩))
      have ha_lt_b : a ∈ₘ supOf (restrictM G γ) := by
        rcases (ord_sub_iff (isOrdinalM_mem hω₁_spec.1.1 ((mem_finSubM.mp (appM_mem hF hih.1)).1 a ha)) hU_ord).mp ha_sub_U with hl | heq
        · exact mem_succOrdM.mpr (Or.inr hl)
        · exact mem_succOrdM.mpr (Or.inl heq)
      exact hb_ord.1 _ hbb a ha_lt_b
  let S' := ranM G
  have hS'_sub : S' ⊆ₘ S := fun ξ hξ => by
    rcases mem_ranM.mp hξ with ⟨α, hαξ⟩
    have hα : α ∈ₘ ω₁ := (opairM_mem_prodM.mp (hG_fn.1 _ hαξ)).1
    exact (appM_eq_of_mem hG_fn hαξ) ▸ (hG_props α hα).1
  refine ⟨S', ⟨subM_trans hS'_sub hS.1, fun γ hγ => ?_⟩, hS'_sub, fun ξ₁ ξ₂ hξ₁ hξ₂ h12 b hb => ?_⟩
  · have hsγ : succOrdM γ ∈ₘ ω₁ := succOrdM_mem_of_infCardinal hω₁_inf hγ
    exact ⟨G ⬝ₘ succOrdM γ, mem_ranM.mpr ⟨succOrdM γ, opairM_appM_mem hG_fn hsγ⟩, (hG_props _ hsγ).2.1 γ (mem_succOrdM.mpr (Or.inl rfl))⟩
  · rcases mem_ranM.mp hξ₁ with ⟨α₁, hα₁⟩
    rcases mem_ranM.mp hξ₂ with ⟨α₂, hα₂⟩
    have h1 := (opairM_mem_prodM.mp (hG_fn.1 _ hα₁)).1
    have h2 := (opairM_mem_prodM.mp (hG_fn.1 _ hα₂)).1
    rw [← appM_eq_of_mem hG_fn hα₁] at h12 ⊢
    rw [← appM_eq_of_mem hG_fn hα₂] at h12 hb
    rcases ord_trichotomy (isOrdinalM_mem hω₁_spec.1.1 h1) (isOrdinalM_mem hω₁_spec.1.1 h2) with hlt | heq | hgt
    · exact ((hG_props α₂ h2).2.2 α₁ hlt).2 b hb
    · exact (mem_irreflM _ (heq ▸ h12)).elim
    · exact (mem_irreflM _ ((isOrdinalM_mem hω₁_spec.1.1 (hS.1 _ (hG_props α₁ h1).1)).1 _ ((hG_props α₁ h1).2.2 α₂ hgt).1 _ h12)).elim

end Shelah88

end Erdos474
