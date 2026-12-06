/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Model.Bridge
public import Erdos474.Forcing.Cardinals

/-!
# Internalized Erdős Problem #474 (`E474M`) and CH Positive Direction

Translates `E474_sentence` into the internal set-theoretic predicates `E474M M` and `E474OnM κ`
for any model `M ⊨ ZFC`, proves `models_E474_iff : (M ⊨ E474_sentence) ↔ E474M M` and
`E474M_iff_E474OnM`, and formalizes Erdős (1954) / `[EHR65]` Theorem 17 inside any `M ⊨ ZFC + CH`:
`ch_implies_E474M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Model

open L_ZFC

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Internal Unordered Pairs `pairs2M`, Color Set `threeM`, and `E474M` -/

lemma def1_isPair2Of (X : M) :
    Def1 M (fun p => ∃ a : M, a ∈ₘ X ∧ ∃ b : M, b ∈ₘ X ∧ a ≠ b ∧ p = pairM a b) := by
  have hpeq : Def3 M (fun p a b => p = pairM a b) :=
    (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0)).iff_of_equiv
      fun xs => by simp [eq_comm]
  have h3 : Def3 M (fun p a b => b ∈ₘ X ∧ a ≠ b ∧ p = pairM a b) :=
    (Def3.of_def1_2 (Def1.mem_const X)).and
      ((Def3.of_def2_12 Def2.eq).not.and hpeq)
  have h2 : Def2 M (fun p a => a ∈ₘ X ∧ ∃ b : M, b ∈ₘ X ∧ a ≠ b ∧ p = pairM a b) :=
    (Def2.of_def1_right (Def1.mem_const X)).and (Def2.ex_of_def3 h3)
  exact Def1.ex_of_def2 h2

/-- The internal set `[X]² = { {a, b} : a, b ∈ X, a ≠ b }` of unordered pairs of distinct elements of `X`. -/
noncomputable def pairs2M (X : M) : M :=
  sepM (powersetM X) (def1_isPair2Of X)

lemma mem_pairs2M {X p : M} :
    p ∈ₘ pairs2M X ↔ ∃ a : M, a ∈ₘ X ∧ ∃ b : M, b ∈ₘ X ∧ a ≠ b ∧ p = pairM a b := by
  rw [pairs2M, mem_sepM (def1_isPair2Of X), mem_powersetM]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    refine ⟨fun z hz => ?_, a, ha, b, hb, hne, rfl⟩
    rcases mem_pairM.mp hz with rfl | rfl <;> assumption

/-- The internal von Neumann ordinal `3 = {0, 1, 2}`. -/
noncomputable def threeM (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  natToM M 3

lemma mem_threeM {z : M} :
    z ∈ₘ threeM M ↔ z = emptyM M ∨ z = natToM M 1 ∨ z = natToM M 2 := by
  simp only [threeM, natToM, mem_succOrdM]
  constructor
  · rintro (rfl | rfl | rfl | h)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact (notMem_emptyM z h).elim
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

lemma realize_isPowerF_iff {n : ℕ} (P X : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isPowerF P X).Realize v xs ↔ xs P = powersetM (xs X) := by
  simp only [realize_isPowerF]
  constructor
  · intro h; apply extM; intro z; rw [mem_powersetM]; exact h z
  · intro h z; rw [h, mem_powersetM]; rfl

lemma realize_isPairs2F_iff {n : ℕ} (U X : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isPairs2F U X).Realize v xs ↔ xs U = pairs2M (xs X) := by
  simp only [realize_isPairs2F]
  constructor
  · intro h
    apply extM; intro p
    rw [h p, mem_pairs2M]
    constructor
    · rintro ⟨a, ha, b, hb, hne, hp⟩
      exact ⟨a, ha, b, hb, hne, extM fun z => (hp z).trans mem_pairM.symm⟩
    · rintro ⟨a, ha, b, hb, hne, rfl⟩
      exact ⟨a, ha, b, hb, hne, fun z => mem_pairM⟩
  · intro h p
    rw [h, mem_pairs2M]
    constructor
    · rintro ⟨a, ha, b, hb, hne, rfl⟩
      exact ⟨a, ha, b, hb, hne, fun z => mem_pairM⟩
    · rintro ⟨a, ha, b, hb, hne, hp⟩
      exact ⟨a, ha, b, hb, hne, extM fun z => (hp z).trans mem_pairM.symm⟩

lemma realize_isThreeF_iff {n : ℕ} (T : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isThreeF T).Realize v xs ↔ xs T = threeM M := by
  simp only [realize_isThreeF]
  have h1mem : ∀ w : M, w ∈ₘ natToM M 1 ↔ w ∈ₘ emptyM M ∨ w = emptyM M := fun w => by
    change w ∈ₘ succOrdM (emptyM M) ↔ _; rw [mem_succOrdM, or_comm]
  have h2mem : ∀ w : M, w ∈ₘ natToM M 2 ↔ w ∈ₘ natToM M 1 ∨ w = natToM M 1 := fun w => by
    change w ∈ₘ succOrdM (natToM M 1) ↔ _; rw [mem_succOrdM, or_comm]
  constructor
  · rintro ⟨z₀, z₁, z₂, hz₀, hz₁, hz₂, hT⟩
    have h0 : z₀ = emptyM M := extM fun w => ⟨fun h => (hz₀ w h).elim, fun h => (notMem_emptyM w h).elim⟩
    subst h0
    have h1 : z₁ = natToM M 1 := extM fun w => (hz₁ w).trans (h1mem w).symm
    subst h1
    have h2 : z₂ = natToM M 2 := extM fun w => (hz₂ w).trans (h2mem w).symm
    subst h2
    apply extM; intro w
    rw [hT w, mem_threeM]; tauto
  · intro h
    rw [h]
    exact ⟨emptyM M, natToM M 1, natToM M 2, notMem_emptyM, h1mem, h2mem,
      fun w => by rw [mem_threeM]; tauto⟩

/-- `E474OnM X`: pairs of `X` can be `3`-colored so every uncountable subset of `X` realizes all `3` colors. -/
def E474OnM (X : M) : Prop :=
  ∃ c : M, IsFuncM c (pairs2M X) (threeM M) ∧
    ∀ A : M, A ⊆ₘ X → ¬ CardLeM A (omegaM M) →
      ∀ k : M, k ∈ₘ threeM M →
        ∃ x : M, x ∈ₘ A ∧ ∃ y : M, y ∈ₘ A ∧ x ≠ y ∧ (c ⬝ₘ pairM x y) = k

/-- Internalized statement of Erdős Problem #474 inside `M`. -/
def E474M (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : Prop :=
  ∀ X : M, CardEqM X (powersetM (omegaM M)) → E474OnM X

/-- Exact correspondence between first-order satisfaction of `E474_sentence` and `E474M M`. -/
theorem models_E474_iff : (M ⊨ E474_sentence) ↔ E474M M := by
  have hop : ∀ c p k : M, (∃ q, q ∈ₘ c ∧ ∃ s₁ s₂, (∀ z, z ∈ₘ s₁ ↔ z = p) ∧
      (∀ z, z ∈ₘ s₂ ↔ z = p ∨ z = k) ∧ (∀ z, z ∈ₘ q ↔ z = s₁ ∨ z = s₂)) ↔
      opairM p k ∈ₘ c := fun c p k => by
    constructor
    · rintro ⟨q, hq, s₁, s₂, h₁, h₂, h₃⟩
      have hs₁ : s₁ = singM p := extM fun z => (h₁ z).trans mem_singM.symm
      have hs₂ : s₂ = pairM p k := extM fun z => (h₂ z).trans mem_pairM.symm
      have hq' : q = opairM p k := extM fun z => by
        rw [h₃ z, hs₁, hs₂, opairM, mem_pairM]
      exact hq' ▸ hq
    · intro h
      exact ⟨opairM p k, h, singM p, pairM p k, fun _ => mem_singM,
        fun _ => mem_pairM, fun _ => mem_pairM⟩
  simp only [E474_sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_ballF, realize_bexF, realize_subF, realize_eqF,
    realize_pairF, realize_memOpairF, realize_isOmegaF_iff, realize_isPowerF_iff,
    realize_cardEqF_iff, realize_isPairs2F_iff, realize_isThreeF_iff, realize_isFuncF_iff,
    realize_cardLeF_iff, z0, z1, z2, z3, z4, z5, z6, Fin.snoc_last, Fin.snoc_castSucc, hop]
  constructor
  · intro h X hX
    obtain ⟨c, hc_fn, hc_hit⟩ := h (omegaM M) rfl (powersetM (omegaM M)) rfl X hX (pairs2M X) rfl (threeM M) rfl
    refine ⟨c, hc_fn, fun A hAX hAunc k hk => ?_⟩
    obtain ⟨x, hxA, y, hyA, hne, p, hp, hcp⟩ := hc_hit A ⟨hAX, hAunc⟩ k hk
    have hpeq : p = pairM x y := extM fun z => (hp z).trans mem_pairM.symm
    rw [hpeq] at hcp
    exact ⟨x, hxA, y, hyA, hne, appM_eq_of_mem hc_fn hcp⟩
  · rintro h ωZ rfl PZ rfl X hX UZ rfl TZ rfl
    obtain ⟨c, hc_fn, hc_hit⟩ := h X hX
    refine ⟨c, hc_fn, fun A ⟨hAX, hAunc⟩ k hk => ?_⟩
    obtain ⟨x, hxA, y, hyA, hne, hcol⟩ := hc_hit A hAX hAunc k hk
    have hpU : pairM x y ∈ₘ pairs2M X := mem_pairs2M.mpr ⟨x, hAX x hxA, y, hAX y hyA, hne, rfl⟩
    refine ⟨x, hxA, y, hyA, hne, pairM x y, fun _ => mem_pairM, ?_⟩
    rw [← hcol]
    exact opairM_appM_mem hc_fn hpU

/-- `E474OnM` is invariant under equinumerosity inside `M`. -/
lemma E474OnM_of_cardEq {X Y : M} (hXY : CardEqM X Y) : E474OnM X ↔ E474OnM Y := by
  suffices h : ∀ A B : M, CardEqM A B → E474OnM A → E474OnM B from
    ⟨h X Y hXY, h Y X (cardEqM_symm hXY)⟩
  intro X Y ⟨f, hf_bij⟩ ⟨c, hc_fn, hc_hit⟩
  set g := invFuncM f Y
  have hg_bij : IsBijM g Y X := isBijM_invFuncM hf_bij
  have himg_def : DefFn1 M (fun p => c ⬝ₘ funcImgM g p) :=
    DefFn1.comp (DefFn2.fix_left defFn2_funcImgM g) (DefFn2.fix_left defFn2_appM c)
  have himg_pair : ∀ a b : M, a ∈ₘ Y → b ∈ₘ Y → funcImgM g (pairM a b) = pairM (g ⬝ₘ a) (g ⬝ₘ b) := by
    intro a b ha hb
    apply extM; intro z
    rw [mem_funcImgM, mem_pairM]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases mem_pairM.mp hw with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨a, mem_pairM.mpr (Or.inl rfl), rfl⟩
      · exact ⟨b, mem_pairM.mpr (Or.inr rfl), rfl⟩
  let c' := mkFuncM (pairs2M Y) himg_def
  have hc'_fn : IsFuncM c' (pairs2M Y) (threeM M) := isFuncM_mkFuncM himg_def fun p hp => by
    rcases mem_pairs2M.mp hp with ⟨a, ha, b, hb, hne, rfl⟩
    rw [himg_pair a b ha hb]
    have hne' : (g ⬝ₘ a) ≠ (g ⬝ₘ b) := fun heq => hne (hg_bij.1.2 a ha b hb heq)
    exact appM_mem hc_fn (mem_pairs2M.mpr ⟨_, appM_mem hg_bij.1.1 ha, _, appM_mem hg_bij.1.1 hb, hne', rfl⟩)
  refine ⟨c', hc'_fn, fun A hAY hAunc k hk => ?_⟩
  let A' := funcImgM g A
  have hA'X : A' ⊆ₘ X := fun z hz => by
    rcases mem_funcImgM.mp hz with ⟨a, ha, rfl⟩
    exact appM_mem hg_bij.1.1 (hAY a ha)
  have hA'unc : ¬ CardLeM A' (omegaM M) := by
    intro hle
    have hAA' : CardLeM A A' := by
      let r := restrictM g A
      have hr_fn : IsFuncM r A A' := by
        refine ⟨fun p hp => ?_, fun a ha => ?_⟩
        · rcases mem_restrictM.mp hp with ⟨hpg, u, huA, v, rfl⟩
          have hv : v = (g ⬝ₘ u) := (appM_eq_of_mem hg_bij.1.1 hpg).symm
          exact opairM_mem_prodM.mpr ⟨huA, mem_funcImgM.mpr ⟨u, huA, hv.symm⟩⟩
        · refine ⟨g ⬝ₘ a, mem_funcImgM.mpr ⟨a, ha, rfl⟩,
            mem_restrictM.mpr ⟨opairM_appM_mem hg_bij.1.1 (hAY a ha), a, ha, g ⬝ₘ a, rfl⟩,
            fun y hy => (appM_eq_of_mem hg_bij.1.1 (mem_restrictM.mp hy).1).symm⟩
      refine ⟨r, hr_fn, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
      have h1 : (r ⬝ₘ a₁) = (g ⬝ₘ a₁) :=
        appM_eq_of_mem hr_fn (mem_restrictM.mpr ⟨opairM_appM_mem hg_bij.1.1 (hAY a₁ ha₁), a₁, ha₁, g ⬝ₘ a₁, rfl⟩)
      have h2 : (r ⬝ₘ a₂) = (g ⬝ₘ a₂) :=
        appM_eq_of_mem hr_fn (mem_restrictM.mpr ⟨opairM_appM_mem hg_bij.1.1 (hAY a₂ ha₂), a₂, ha₂, g ⬝ₘ a₂, rfl⟩)
      rw [h1, h2] at heq
      exact hg_bij.1.2 a₁ (hAY a₁ ha₁) a₂ (hAY a₂ ha₂) heq
    exact hAunc (cardLeM_trans hAA' hle)
  obtain ⟨x', hx', y', hy', hne', hcol⟩ := hc_hit A' hA'X hA'unc k hk
  rcases mem_funcImgM.mp hx' with ⟨x, hxA, rfl⟩
  rcases mem_funcImgM.mp hy' with ⟨y, hyA, rfl⟩
  have hne : x ≠ y := fun h => hne' (congrArg (fun z => g ⬝ₘ z) h)
  refine ⟨x, hxA, y, hyA, hne, ?_⟩
  have hpY : pairM x y ∈ₘ pairs2M Y := mem_pairs2M.mpr ⟨x, hAY x hxA, y, hAY y hyA, hne, rfl⟩
  rw [appM_mkFuncM himg_def (fun p hp => by
    rcases mem_pairs2M.mp hp with ⟨a, ha, b, hb, hnab, rfl⟩
    rw [himg_pair a b ha hb]
    exact appM_mem hc_fn (mem_pairs2M.mpr ⟨_, appM_mem hg_bij.1.1 ha, _, appM_mem hg_bij.1.1 hb,
      fun heq => hnab (hg_bij.1.2 a ha b hb heq), rfl⟩)) hpY]
  rw [himg_pair x y (hAY x hxA) (hAY y hyA)]
  exact hcol

/-- `E474M M` holds iff `E474OnM` holds on the continuum cardinal `|𝒫(ω)|`. -/
theorem E474M_iff_E474OnM : E474M M ↔ E474OnM (cardM (powersetM (omegaM M))) := by
  constructor
  · intro h
    exact h _ (cardM_cardEq _)
  · intro h X hX
    exact (E474OnM_of_cardEq (cardEqM_trans (cardM_cardEq _) (cardEqM_symm hX))).mp h

/-! ### 2. Definability Helper for `sepM` on a Parameterized Set -/

private lemma defFn1_sepM_param {B : M → M} (hB : DefFn1 M B)
    {R : M → M → Prop} (hR : Def2 M R) :
    DefFn1 M (fun x => sepM (B x) (Def1.of_def2_left x hR)) := by
  -- `y = sepM (B x) (R x) ↔ ∀ z, z ∈ₘ y ↔ z ∈ₘ B x ∧ R x z`!
  have h3 : Def3 M (fun x y z => z ∈ₘ y ↔ z ∈ₘ B x ∧ R x z) := by
    have hzy : Def3 M (fun _ y z => z ∈ₘ y) := Def3.of_def2_12 Def2.mem.swap
    have hzB : Def3 M (fun x _ z => z ∈ₘ B x) := by
      have hd2 : Def2 M (fun x z => z ∈ₘ B x) := by
        have h3' : Def3 M (fun x z b => B x = b ∧ z ∈ₘ b) :=
          (Def3.of_def2_02 hB).and (Def3.of_def2_12 Def2.mem)
        exact (Def2.ex_of_def3 h3').iff_of_equiv fun x z =>
          ⟨fun ⟨b, hb, hz⟩ => hb ▸ hz, fun hz => ⟨B x, rfl, hz⟩⟩
      exact Def3.of_def2_02 hd2
    have hxz : Def3 M (fun x _ z => R x z) := Def3.of_def2_02 hR
    exact hzy.iff (hzB.and hxz)
  exact (Def2.all_of_def3 h3).iff_of_equiv fun x y =>
    ⟨fun h => extM fun z => (mem_sepM (Def1.of_def2_left x hR)).trans (h z).symm,
     fun h z => by rw [← h, mem_sepM (Def1.of_def2_left x hR)]⟩

/-! ### 3. Internalized Erdős (1954) / `[EHR65]` Theorem 17 (`CH → E474M`) -/

/-- **Internalized Erdős (1954) / `[EHR65]` Theorem 17**: in any model `M ⊨ ZFC` satisfying CH
(`|𝒫(ω)| = ω₁`), `E474M M` holds (hence `M ⊨ E474_sentence`). -/
theorem ch_implies_E474M (hCH : CardEqM (powersetM (omegaM M)) (succCardM (omegaM M))) :
    E474M M := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl _⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_card : IsCardinalM ω₁ := hω₁_spec.1
  have hω₁_ord : IsOrdinalM ω₁ := hω₁_card.1
  have hω_lt_ω₁ : ω ∈ₘ ω₁ := hω₁_spec.2.2.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_card, hω₁_ord.1 ω hω_lt_ω₁⟩
  have hω₁_reg : Forcing.IsRegularCardM ω₁ := Forcing.succCardM_isRegular hω_inf
  -- Suffices to prove `E474OnM ω₁`!
  rw [E474M_iff_E474OnM]
  have hce : CardEqM (cardM (powersetM ω)) ω₁ := cardEqM_trans (cardM_cardEq _) hCH
  rw [E474OnM_of_cardEq hce]
  -- Helper: every `β ∈ₘ ω₁` satisfies `CardLeM β ω`.
  have hinit_cnt : ∀ β : M, β ∈ₘ ω₁ → CardLeM β ω := by
    intro β hβ
    have hβ_ord : IsOrdinalM β := isOrdinalM_mem hω₁_ord hβ
    have hcβ_lt : cardM β ∈ₘ ω₁ := by
      rcases ord_trichotomy (cardM_isCardinal β).1 hω₁_ord with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hle : ω₁ ⊆ₘ β := heq ▸ cardM_sub_ord hβ_ord
        exact mem_irreflM β (hle β hβ)
      · exfalso
        have hle : ω₁ ⊆ₘ β := fun z hz => cardM_sub_ord hβ_ord z ((cardM_isCardinal β).1.1 _ hgt z hz)
        exact mem_irreflM β (hle β hβ)
    have hcβ_le_ω : cardM β ⊆ₘ ω := hω₁_spec.2.2.2 (cardM β) hcβ_lt (cardM_isCardinal β)
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq β))) (cardLeM_of_subM hcβ_le_ω)
  -- Step 1: Under CH, `|funsM ω ω₁| ≤ ω₁` (via `ω₁ ≃ 𝒫(ω)` and `ω × ω ≃ ω`).
  obtain ⟨eCH, heCH_bij⟩ := cardEqM_symm hCH
  have hpow_prod : CardEqM (powersetM (prodM ω ω)) (powersetM ω) := by
    obtain ⟨ep, hep_bij⟩ := hessenberg_mul ω hω_inf
    have hmap_def : DefFn1 M (fun S => funcImgM ep S) := DefFn2.fix_left defFn2_funcImgM ep
    let Φ := mkFuncM (powersetM (prodM ω ω)) hmap_def
    have hΦ_range : ∀ S : M, S ∈ₘ powersetM (prodM ω ω) → funcImgM ep S ∈ₘ powersetM ω :=
      fun S hS => mem_powersetM.mpr fun z hz => by
        rcases mem_funcImgM.mp hz with ⟨p, hpS, rfl⟩
        exact appM_mem hep_bij.1.1 (mem_powersetM.mp hS p hpS)
    have hΦ_fn : IsFuncM Φ (powersetM (prodM ω ω)) (powersetM ω) :=
      isFuncM_mkFuncM hmap_def hΦ_range
    refine ⟨Φ, ⟨hΦ_fn, fun S₁ hS₁ S₂ hS₂ heq => ?_⟩, fun T hT => ?_⟩
    · rw [appM_mkFuncM hmap_def hΦ_range hS₁, appM_mkFuncM hmap_def hΦ_range hS₂] at heq
      apply extM; intro p
      constructor
      · intro hp1
        have hm : (ep ⬝ₘ p) ∈ₘ funcImgM ep S₂ := heq ▸ mem_funcImgM.mpr ⟨p, hp1, rfl⟩
        rcases mem_funcImgM.mp hm with ⟨q, hq2, hqp⟩
        have : q = p := hep_bij.1.2 q (mem_powersetM.mp hS₂ q hq2) p (mem_powersetM.mp hS₁ p hp1) hqp
        exact this ▸ hq2
      · intro hp2
        have hm : (ep ⬝ₘ p) ∈ₘ funcImgM ep S₁ := heq.symm ▸ mem_funcImgM.mpr ⟨p, hp2, rfl⟩
        rcases mem_funcImgM.mp hm with ⟨q, hq1, hqp⟩
        have : q = p := hep_bij.1.2 q (mem_powersetM.mp hS₁ q hq1) p (mem_powersetM.mp hS₂ p hp2) hqp
        exact this ▸ hq1
    · let S := funcImgM (invFuncM ep ω) T
      have hS_pow : S ∈ₘ powersetM (prodM ω ω) := mem_powersetM.mpr fun p hp => by
        rcases mem_funcImgM.mp hp with ⟨t, htT, rfl⟩
        exact appM_mem (isBijM_invFuncM hep_bij).1.1 (mem_powersetM.mp hT t htT)
      refine ⟨S, hS_pow, ?_⟩
      rw [appM_mkFuncM hmap_def hΦ_range hS_pow]
      apply extM; intro t
      constructor
      · intro ht
        rcases mem_funcImgM.mp ht with ⟨p, hpS, rfl⟩
        rcases mem_funcImgM.mp hpS with ⟨t', ht'T, rfl⟩
        rwa [appM_invFuncM_right hep_bij (mem_powersetM.mp hT t' ht'T)]
      · intro htT
        refine mem_funcImgM.mpr ⟨invFuncM ep ω ⬝ₘ t, mem_funcImgM.mpr ⟨t, htT, rfl⟩, ?_⟩
        exact appM_invFuncM_right hep_bij (mem_powersetM.mp hT t htT)
  have hfuns_le : CardLeM (funsM ω ω₁) ω₁ := by
    have hrel_def : Def2 M (fun f p => fstM p ∈ₘ ω ∧ sndM p ∈ₘ (eCH ⬝ₘ (f ⬝ₘ fstM p))) := by
      have h1 : Def2 M (fun _ p => fstM p ∈ₘ ω) :=
        Def2.of_def1_right (Def1.comp_fn defFn1_fstM (Def1.mem_const ω))
      have h2 : Def2 M (fun f p => sndM p ∈ₘ (eCH ⬝ₘ (f ⬝ₘ fstM p))) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            -- xs 0 = f, xs 1 = p, xs 2 = fstM p, xs 3 = f ⬝ₘ xs 2
            fstM (xs 1) = xs 2 ∧ (xs 0 ⬝ₘ xs 2) = xs 3 ∧ sndM (xs 1) ∈ₘ (eCH ⬝ₘ xs 3)) := by
          have ha : Definable M (fun xs : Fin 4 → M => fstM (xs 1) = xs 2) :=
            defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)
          have hb : Definable M (fun xs : Fin 4 → M => (xs 0 ⬝ₘ xs 2) = xs 3) :=
            defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)
          have hc : Definable M (fun xs : Fin 4 → M => sndM (xs 1) ∈ₘ (eCH ⬝ₘ xs 3)) := by
            have hd2 : Def2 M (fun p v => sndM p ∈ₘ (eCH ⬝ₘ v)) := by
              have hd3 : Def3 M (fun p v w => (eCH ⬝ₘ v) = w ∧ sndM p ∈ₘ w) := by
                have h3a : Def3 M (fun _ v w => (eCH ⬝ₘ v) = w) :=
                  Def3.of_def2_12 (DefFn2.fix_left defFn2_appM eCH)
                have h3b : Def3 M (fun p _ w => sndM p ∈ₘ w) := by
                  have hps : Def2 M (fun p w => sndM p ∈ₘ w) :=
                    (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv
                      fun p w => ⟨fun ⟨s, hs, hsw⟩ => hs ▸ hsw, fun h => ⟨sndM p, rfl, h⟩⟩
                  exact Def3.of_def2_02 hps
                exact h3a.and h3b
              exact (Def2.ex_of_def3 hd3).iff_of_equiv fun p v =>
                ⟨fun ⟨w, hw, h⟩ => hw ▸ h, fun h => ⟨eCH ⬝ₘ v, rfl, h⟩⟩
            exact hd2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)
          exact ha.and (hb.and hc)
        exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨a, b, ha, hb, hc⟩
            have ha' : fstM (xs 1) = a := by simpa [Fin.snoc] using ha
            have hb' : (xs 0 ⬝ₘ a) = b := by simpa [Fin.snoc] using hb
            have hc' : sndM (xs 1) ∈ₘ (eCH ⬝ₘ b) := by simpa [Fin.snoc] using hc
            rw [← hb', ← ha'] at hc'; exact hc'
          · intro h
            exact ⟨fstM (xs 1), xs 0 ⬝ₘ fstM (xs 1), by simp [Fin.snoc], by simp [Fin.snoc], by simpa [Fin.snoc] using h⟩
      exact h1.and h2
    have hconstP : DefFn1 M (fun _ : M => prodM ω ω) :=
      Def2.of_def1_right ((Def1.eq_const (prodM ω ω)).iff_of_equiv fun _ => eq_comm)
    have hG_def : DefFn1 M (fun f => sepM (prodM ω ω) (Def1.of_def2_left f hrel_def)) :=
      defFn1_sepM_param hconstP hrel_def
    let Ψ := mkFuncM (funsM ω ω₁) hG_def
    have hΨ_range : ∀ f : M, f ∈ₘ funsM ω ω₁ →
        sepM (prodM ω ω) (Def1.of_def2_left f hrel_def) ∈ₘ powersetM (prodM ω ω) :=
      fun f _ => mem_powersetM.mpr fun p hp => ((mem_sepM (Def1.of_def2_left f hrel_def)).mp hp).1
    have hΨ_fn : IsFuncM Ψ (funsM ω ω₁) (powersetM (prodM ω ω)) :=
      isFuncM_mkFuncM hG_def hΨ_range
    have hΨ_inj : IsInjM Ψ (funsM ω ω₁) (powersetM (prodM ω ω)) := by
      refine ⟨hΨ_fn, fun f₁ hf₁ f₂ hf₂ heq => ?_⟩
      rw [appM_mkFuncM hG_def hΨ_range hf₁, appM_mkFuncM hG_def hΨ_range hf₂] at heq
      have hf₁' : IsFuncM f₁ ω ω₁ := mem_funsM.mp hf₁
      have hf₂' : IsFuncM f₂ ω ω₁ := mem_funsM.mp hf₂
      apply func_extM hf₁' hf₂'
      intro n hn
      have hset : (eCH ⬝ₘ (f₁ ⬝ₘ n)) = (eCH ⬝ₘ (f₂ ⬝ₘ n)) := by
        apply extM; intro m
        constructor
        · intro hm
          have hmω : m ∈ₘ ω := mem_powersetM.mp (appM_mem heCH_bij.1.1 (appM_mem hf₁' hn)) m hm
          have hp1 : opairM n m ∈ₘ sepM (prodM ω ω) (Def1.of_def2_left f₁ hrel_def) :=
            (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hn, hmω⟩, by simp [fstM_opairM, sndM_opairM, hn, hm]⟩
          rw [heq, mem_sepM] at hp1
          simpa [fstM_opairM, sndM_opairM] using hp1.2.2
        · intro hm
          have hmω : m ∈ₘ ω := mem_powersetM.mp (appM_mem heCH_bij.1.1 (appM_mem hf₂' hn)) m hm
          have hp2 : opairM n m ∈ₘ sepM (prodM ω ω) (Def1.of_def2_left f₂ hrel_def) :=
            (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hn, hmω⟩, by simp [fstM_opairM, sndM_opairM, hn, hm]⟩
          rw [← heq, mem_sepM] at hp2
          simpa [fstM_opairM, sndM_opairM] using hp2.2.2
      exact heCH_bij.1.2 _ (appM_mem hf₁' hn) _ (appM_mem hf₂' hn) hset
    exact cardLeM_trans ⟨Ψ, hΨ_inj⟩ (cardLeM_of_cardEqM (cardEqM_trans hpow_prod hCH))
  -- Step 2: Enumerate `InfCnt := {S ⊆ ω₁ : CardEqM S ω}` via `enum : ω₁ → InfCnt`.
  have hInfCnt_def : Def1 M (fun S => CardEqM S ω) := Def1.of_def2_right ω def2_cardEqM
  let InfCnt := sepM (powersetM ω₁) hInfCnt_def
  have hmem_InfCnt : ∀ S : M, S ∈ₘ InfCnt ↔ S ⊆ₘ ω₁ ∧ CardEqM S ω := fun S => by
    rw [mem_sepM hInfCnt_def, mem_powersetM]
  have hω_in_InfCnt : ω ∈ₘ InfCnt := (hmem_InfCnt ω).mpr ⟨hω₁_ord.1 ω hω_lt_ω₁, cardEqM_refl ω⟩
  have hInfCnt_le : CardLeM InfCnt ω₁ := by
    have hran_sub : InfCnt ⊆ₘ imageM (funsM ω ω₁) defFn1_ranM := fun S hS => by
      rcases (hmem_InfCnt S).mp hS with ⟨hSsub, hSeq⟩
      obtain ⟨f, hf_bij⟩ := cardEqM_symm hSeq
      have hf_fn : IsFuncM f ω ω₁ :=
        ⟨fun p hp => by
          rcases mem_prodM.mp (hf_bij.1.1.1 p hp) with ⟨n, hn, x, hx, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hn, hSsub x hx⟩,
         fun n hn => by
          obtain ⟨x, hx, hnx, huniq⟩ := hf_bij.1.1.2 n hn
          exact ⟨x, hSsub x hx, hnx, huniq⟩⟩
      refine (mem_imageM defFn1_ranM).mpr ⟨f, mem_funsM.mpr hf_fn, ?_⟩
      apply extM; intro x
      rw [mem_ranM]
      constructor
      · rintro ⟨n, hnx⟩
        have hn : n ∈ₘ ω := (opairM_mem_prodM.mp (hf_bij.1.1.1 _ hnx)).1
        exact appM_eq_of_mem hf_bij.1.1 hnx ▸ appM_mem hf_bij.1.1 hn
      · intro hxS
        obtain ⟨n, hn, hfn⟩ := hf_bij.2 x hxS
        exact ⟨n, hfn ▸ opairM_appM_mem hf_bij.1.1 hn⟩
    have himg_le : CardLeM (imageM (funsM ω ω₁) defFn1_ranM) (funsM ω ω₁) := by
      let R := mkFuncM (funsM ω ω₁) defFn1_ranM
      have hR_fn : IsFuncM R (funsM ω ω₁) (imageM (funsM ω ω₁) defFn1_ranM) :=
        isFuncM_mkFuncM defFn1_ranM fun f hf => (mem_imageM defFn1_ranM).mpr ⟨f, hf, rfl⟩
      exact cardLeM_of_surj hR_fn fun S hS => by
        rcases (mem_imageM defFn1_ranM).mp hS with ⟨f, hf, rfl⟩
        exact ⟨f, hf, appM_mkFuncM defFn1_ranM (fun g hg => (mem_imageM defFn1_ranM).mpr ⟨g, hg, rfl⟩) hf⟩
    exact cardLeM_trans (cardLeM_of_subM hran_sub) (cardLeM_trans himg_le hfuns_le)
  -- Helper: given `f` injective from `A` to `B` and `a₀ ∈ₘ A`, construct surjection `s : B → A`.
  have hmk_surj : ∀ {A B f a₀ : M}, IsInjM f A B → a₀ ∈ₘ A →
      ∃ s : M, IsFuncM s B A ∧ ∀ a : M, a ∈ₘ A → ∃ b : M, b ∈ₘ B ∧ (s ⬝ₘ b) = a := by
    intro A B f a₀ hf ha₀
    have hrel : Def1 M (fun p =>
        opairM (sndM p) (fstM p) ∈ₘ f ∨ (¬ (fstM p ∈ₘ ranM f) ∧ sndM p = a₀)) := by
      have h1 : Def1 M (fun p => opairM (sndM p) (fstM p) ∈ₘ f) := by
        have h3 : Def3 M (fun p a b => sndM p = a ∧ fstM p = b ∧ opairM a b ∈ₘ f) := by
          have h3c : Def3 M (fun _ a b => opairM a b ∈ₘ f) := by
            have hd2 : Def2 M (fun a b => opairM a b ∈ₘ f) :=
              (Def2.ex_of_def3 (defFn2_opairM.and (Def3.of_def1_2 (Def1.mem_const f)))).iff_of_equiv
                fun a b => ⟨fun ⟨q, hq, hqf⟩ => hq ▸ hqf, fun h => ⟨opairM a b, rfl, h⟩⟩
            exact Def3.of_def2_12 hd2
          exact (Def3.of_def2_01 defFn1_sndM).and ((Def3.of_def2_02 defFn1_fstM).and h3c)
        exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun p =>
          ⟨fun ⟨a, b, ha, hb, hf'⟩ => ha ▸ hb ▸ hf', fun h => ⟨sndM p, fstM p, rfl, rfl, h⟩⟩
      have h2 : Def1 M (fun p => ¬ (fstM p ∈ₘ ranM f) ∧ sndM p = a₀) :=
        (Def1.comp_fn defFn1_fstM (Def1.mem_const (ranM f))).not.and
          (Def1.comp_fn defFn1_sndM (Def1.eq_const a₀))
      exact h1.or h2
    let s : M := sepM (prodM B A) hrel
    have hs_fn : IsFuncM s B A := by
      refine ⟨fun p hp => ((mem_sepM hrel).mp hp).1, fun b hb => ?_⟩
      by_cases hbr : b ∈ₘ ranM f
      · rcases mem_ranM.mp hbr with ⟨a, hab⟩
        have haA : a ∈ₘ A := (opairM_mem_prodM.mp (hf.1.1 _ hab)).1
        refine ⟨a, haA, (mem_sepM hrel).mpr ⟨opairM_mem_prodM.mpr ⟨hb, haA⟩,
            Or.inl (by simpa [fstM_opairM, sndM_opairM] using hab)⟩, fun a' ha' => ?_⟩
        rcases (mem_sepM hrel).mp ha' with ⟨hprod, hcase⟩
        have ha'A : a' ∈ₘ A := (opairM_mem_prodM.mp hprod).2
        rcases hcase with h1 | ⟨hnot, _⟩
        · simp only [fstM_opairM, sndM_opairM] at h1
          exact hf.2 a' ha'A a haA ((appM_eq_of_mem hf.1 h1).trans (appM_eq_of_mem hf.1 hab).symm)
        · simp only [fstM_opairM] at hnot; exact (hnot hbr).elim
      · refine ⟨a₀, ha₀, (mem_sepM hrel).mpr ⟨opairM_mem_prodM.mpr ⟨hb, ha₀⟩,
            Or.inr ⟨by simpa [fstM_opairM] using hbr, by simp [sndM_opairM]⟩⟩, fun a' ha' => ?_⟩
        rcases (mem_sepM hrel).mp ha' with ⟨_, hcase⟩
        rcases hcase with h1 | ⟨_, h2⟩
        · simp only [fstM_opairM, sndM_opairM] at h1
          exact (hbr (mem_ranM.mpr ⟨a', h1⟩)).elim
        · simpa [sndM_opairM] using h2
    exact ⟨s, hs_fn, fun a ha => ⟨f ⬝ₘ a, appM_mem hf.1 ha, appM_eq_of_mem hs_fn
      ((mem_sepM hrel).mpr ⟨opairM_mem_prodM.mpr ⟨appM_mem hf.1 ha, ha⟩,
        Or.inl (by simpa [fstM_opairM, sndM_opairM] using opairM_appM_mem hf.1 ha)⟩)⟩⟩
  obtain ⟨injIC, hinjIC⟩ := hInfCnt_le
  obtain ⟨enum, henum_fn, henum_surj⟩ := hmk_surj hinjIC hω_in_InfCnt
  -- Step 3: For each `β ∈ₘ ω₁`, there exists `col : β → threeM M` hitting every `(α < β, k)` with `enum α ⊆ β`.
  have hcol_at : ∀ β : M, β ∈ₘ ω₁ →
      ∃ col : M, col ∈ₘ funsM β (threeM M) ∧
        ∀ α : M, α ∈ₘ β → (enum ⬝ₘ α) ⊆ₘ β → ∀ k : M, k ∈ₘ threeM M →
          ∃ ξ : M, ξ ∈ₘ (enum ⬝ₘ α) ∧ ξ ∈ₘ β ∧ (col ⬝ₘ ξ) = k := by
    intro β hβ
    have hJ_def : Def1 M (fun p => (enum ⬝ₘ fstM p) ⊆ₘ β) :=
      Def1.comp_fn (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM enum))
        (Def1.of_def2_right β def2_subM)
    let J := sepM (prodM β (threeM M)) hJ_def
    have hmem_J : ∀ p : M, p ∈ₘ J ↔ p ∈ₘ prodM β (threeM M) ∧ (enum ⬝ₘ fstM p) ⊆ₘ β :=
      fun _ => mem_sepM hJ_def
    by_cases hJne : ∃ p₀ : M, p₀ ∈ₘ J
    · obtain ⟨p₀, hp₀⟩ := hJne
      have h3_le_ω : CardLeM (threeM M) ω :=
        cardLeM_of_subM (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 3))
      have hJ_le_ω : CardLeM J ω :=
        cardLeM_trans (cardLeM_of_subM fun p hp => ((hmem_J p).mp hp).1)
          (cardLeM_prod hω_inf (hinit_cnt β hβ) h3_le_ω)
      obtain ⟨injJ, hinjJ⟩ := hJ_le_ω
      obtain ⟨g, hg_fn, hg_surj⟩ := hmk_surj hinjJ hp₀
      -- Transfinite recursion on `ω` picking pairwise distinct `pick n ∈ enum (fstM (g n)) \ ranM (restrictM pick n)`!
      have hStepR : Def2 M (fun h ξ =>
          ξ ∈ₘ (enum ⬝ₘ fstM (g ⬝ₘ domM h)) ∧ ¬ (ξ ∈ₘ ranM h)) := by
        have hdom_enum : DefFn1 M (fun h => enum ⬝ₘ fstM (g ⬝ₘ domM h)) :=
          DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_domM (DefFn2.fix_left defFn2_appM g)) defFn1_fstM)
            (DefFn2.fix_left defFn2_appM enum)
        have h1 : Def2 M (fun h ξ => ξ ∈ₘ (enum ⬝ₘ fstM (g ⬝ₘ domM h))) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 hdom_enum).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
            fun h ξ => ⟨fun ⟨a, ha, hξ⟩ => by dsimp only at ha; rwa [ha], fun hξ => ⟨_, rfl, hξ⟩⟩
        have h2 : Def2 M (fun h ξ => ξ ∈ₘ ranM h) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_ranM).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
            fun h ξ => ⟨fun ⟨a, ha, hξ⟩ => ha ▸ hξ, fun hξ => ⟨_, rfl, hξ⟩⟩
        exact h1.and h2.not
      let stepG : M → M := ordMinM _ hStepR
      have hstepG_def : DefFn1 M stepG := defFn1_ordMinM hStepR
      obtain ⟨pick, hpick⟩ := transfinite_rec hstepG_def ω omegaM_isOrdinal
      have hpick_spec : ∀ n : M, n ∈ₘ ω →
          (pick ⬝ₘ n) ∈ₘ (enum ⬝ₘ fstM (g ⬝ₘ n)) ∧
          ∀ m : M, m ∈ₘ n → (pick ⬝ₘ m) ≠ (pick ⬝ₘ n) := by
        intro n hn
        have hgn_J : (g ⬝ₘ n) ∈ₘ J := appM_mem hg_fn hn
        rcases (hmem_J _).mp hgn_J with ⟨hgn_prod, _⟩
        have hα_β : fstM (g ⬝ₘ n) ∈ₘ β := by
          rcases mem_prodM.mp hgn_prod with ⟨a, ha, _, _, heq⟩
          rw [heq, fstM_opairM]; exact ha
        have hα_ω₁ : fstM (g ⬝ₘ n) ∈ₘ ω₁ := hω₁_ord.1 β hβ _ hα_β
        have hA_IC : (enum ⬝ₘ fstM (g ⬝ₘ n)) ∈ₘ InfCnt := appM_mem henum_fn hα_ω₁
        have hA_eq : CardEqM (enum ⬝ₘ fstM (g ⬝ₘ n)) ω := ((hmem_InfCnt _).mp hA_IC).2
        have hA_sub_ω₁ : (enum ⬝ₘ fstM (g ⬝ₘ n)) ⊆ₘ ω₁ := ((hmem_InfCnt _).mp hA_IC).1
        have hdom_r : domM (restrictM pick n) = n := by
          apply extM; intro m
          rw [mem_domM]
          constructor
          · rintro ⟨y, hy⟩
            rcases mem_restrictM.mp hy with ⟨_, u, hu, v, heq⟩
            exact (opairM_inj heq).1 ▸ hu
          · intro hmn
            have hmω : m ∈ₘ ω := omegaM_isOrdinal.1 n hn m hmn
            exact ⟨pick ⬝ₘ m, mem_restrictM.mpr ⟨opairM_appM_mem hpick.2.1 hmω, m, hmn, pick ⬝ₘ m, rfl⟩⟩
        have hex_fresh : ∃ ξ : M, IsOrdinalM ξ ∧
            ξ ∈ₘ (enum ⬝ₘ fstM (g ⬝ₘ domM (restrictM pick n))) ∧ ¬ (ξ ∈ₘ ranM (restrictM pick n)) := by
          rw [hdom_r]
          by_contra hnot
          have hsub_ran : (enum ⬝ₘ fstM (g ⬝ₘ n)) ⊆ₘ ranM (restrictM pick n) := by
            intro ξ hξ
            by_contra hnr
            exact hnot ⟨ξ, isOrdinalM_mem hω₁_ord (hA_sub_ω₁ ξ hξ), hξ, hnr⟩
          have hran_le_n : CardLeM (ranM (restrictM pick n)) n := by
            have hr_fn : IsFuncM (restrictM pick n) n (ranM (restrictM pick n)) := by
              refine ⟨fun p hp => ?_, fun m hm => ?_⟩
              · rcases mem_restrictM.mp hp with ⟨_, u, hu, v, rfl⟩
                exact opairM_mem_prodM.mpr ⟨hu, mem_ranM.mpr ⟨u, hp⟩⟩
              · have hmω : m ∈ₘ ω := omegaM_isOrdinal.1 n hn m hm
                refine ⟨pick ⬝ₘ m, mem_ranM.mpr ⟨m, mem_restrictM.mpr
                    ⟨opairM_appM_mem hpick.2.1 hmω, m, hm, pick ⬝ₘ m, rfl⟩⟩,
                  mem_restrictM.mpr ⟨opairM_appM_mem hpick.2.1 hmω, m, hm, pick ⬝ₘ m, rfl⟩,
                  fun y hy => (appM_eq_of_mem hpick.2.1 (mem_restrictM.mp hy).1).symm⟩
            exact cardLeM_of_surj hr_fn fun y hy => by
              rcases mem_ranM.mp hy with ⟨m, hm⟩
              rcases mem_restrictM.mp hm with ⟨_, u, hu, _, heq⟩
              have hmu : m = u := (opairM_inj heq).1
              exact ⟨m, hmu ▸ hu, appM_eq_of_mem hr_fn hm⟩
          have hω_le_n : CardLeM ω n :=
            cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hA_eq))
              (cardLeM_trans (cardLeM_of_subM hsub_ran) hran_le_n)
          exact not_cardLeM_of_ord_lt hω_inf.1 hn hω_le_n
        have hmin := ordMinM_spec hStepR hex_fresh
        have hpeq : (pick ⬝ₘ n) = stepG (restrictM pick n) := hpick.2.2 n hn
        rw [hpeq]
        refine ⟨by dsimp only [stepG]; have h1 := hmin.2.1.1; rwa [hdom_r] at h1, fun m hmn heq => ?_⟩
        have hmω : m ∈ₘ ω := omegaM_isOrdinal.1 n hn m hmn
        have hmem_r : (pick ⬝ₘ m) ∈ₘ ranM (restrictM pick n) :=
          mem_ranM.mpr ⟨m, mem_restrictM.mpr ⟨opairM_appM_mem hpick.2.1 hmω, m, hmn, pick ⬝ₘ m, rfl⟩⟩
        dsimp only [stepG] at heq
        exact hmin.2.1.2 (heq ▸ hmem_r)
      have hpick_inj : ∀ m n : M, m ∈ₘ ω → n ∈ₘ ω → (pick ⬝ₘ m) = (pick ⬝ₘ n) → m = n := by
        intro m n hm hn heq
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal hn) with hlt | rfl | hgt
        · exact ((hpick_spec n hn).2 m hlt heq).elim
        · rfl
        · exact ((hpick_spec m hm).2 n hgt heq.symm).elim
      -- Build `col : β → threeM M` setting `col (pick n) = sndM (g n)` and `0` elsewhere!
      have hcol_rel : Def1 M (fun q =>
          (∃ n : M, n ∈ₘ ω ∧ (pick ⬝ₘ n) = fstM q ∧ sndM (g ⬝ₘ n) = sndM q) ∨
          (¬ (fstM q ∈ₘ ranM pick) ∧ sndM q = emptyM M)) := by
        have h1 : Def1 M (fun q => ∃ n : M, n ∈ₘ ω ∧ (pick ⬝ₘ n) = fstM q ∧ sndM (g ⬝ₘ n) = sndM q) := by
          have hpn : Def2 M (fun q n => (pick ⬝ₘ n) = fstM q) :=
            (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and
              (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM pick)))).iff_of_equiv fun q n =>
              ⟨fun ⟨a, ha, hpn⟩ => ha ▸ hpn, fun h => ⟨fstM q, rfl, h⟩⟩
          have hgn : Def2 M (fun q n => sndM (g ⬝ₘ n) = sndM q) :=
            (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and
              (Def3.of_def2_12 (DefFn1.comp (DefFn2.fix_left defFn2_appM g) defFn1_sndM)))).iff_of_equiv fun q n =>
              ⟨fun ⟨a, ha, hgn⟩ => ha ▸ hgn, fun h => ⟨sndM q, rfl, h⟩⟩
          exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const ω)).and (hpn.and hgn))
        have h2 : Def1 M (fun q => ¬ (fstM q ∈ₘ ranM pick) ∧ sndM q = emptyM M) :=
          (Def1.comp_fn defFn1_fstM (Def1.mem_const (ranM pick))).not.and
            (Def1.comp_fn defFn1_sndM (Def1.eq_const (emptyM M)))
        exact h1.or h2
      let col : M := sepM (prodM β (threeM M)) hcol_rel
      have h0in3 : emptyM M ∈ₘ threeM M := mem_threeM.mpr (Or.inl rfl)
      have hcol_fn : IsFuncM col β (threeM M) := by
        refine ⟨fun q hq => ((mem_sepM hcol_rel).mp hq).1, fun ξ hξ => ?_⟩
        by_cases hξr : ξ ∈ₘ ranM pick
        · rcases mem_ranM.mp hξr with ⟨n, hnξ⟩
          have hnω : n ∈ₘ ω := (opairM_mem_prodM.mp (hpick.2.1.1 _ hnξ)).1
          have hpn : (pick ⬝ₘ n) = ξ := appM_eq_of_mem hpick.2.1 hnξ
          have hgn_prod := ((hmem_J _).mp (appM_mem hg_fn hnω)).1
          have hk3 : sndM (g ⬝ₘ n) ∈ₘ threeM M := by
            rcases mem_prodM.mp hgn_prod with ⟨_, _, k, hk, heq⟩
            rw [heq, sndM_opairM]; exact hk
          refine ⟨sndM (g ⬝ₘ n), hk3, (mem_sepM hcol_rel).mpr ⟨opairM_mem_prodM.mpr ⟨hξ, hk3⟩,
              Or.inl ⟨n, hnω, by simp [fstM_opairM, hpn], by simp [sndM_opairM]⟩⟩, fun y hy => ?_⟩
          rcases (mem_sepM hcol_rel).mp hy with ⟨_, hcase⟩
          rcases hcase with ⟨m, hmω, hpm, hgm⟩ | ⟨hnot, _⟩
          · simp only [fstM_opairM, sndM_opairM] at hpm hgm
            have hmn : m = n := hpick_inj m n hmω hnω (hpm.trans hpn.symm)
            rw [← hgm, hmn]
          · simp only [fstM_opairM] at hnot; exact (hnot hξr).elim
        · refine ⟨emptyM M, h0in3, (mem_sepM hcol_rel).mpr ⟨opairM_mem_prodM.mpr ⟨hξ, h0in3⟩,
              Or.inr ⟨by simpa [fstM_opairM] using hξr, by simp [sndM_opairM]⟩⟩, fun y hy => ?_⟩
          rcases (mem_sepM hcol_rel).mp hy with ⟨_, hcase⟩
          rcases hcase with ⟨m, hmω, hpm, _⟩ | ⟨_, hy0⟩
          · simp only [fstM_opairM] at hpm
            exact (hξr (mem_ranM.mpr ⟨m, hpm ▸ opairM_appM_mem hpick.2.1 hmω⟩)).elim
          · simpa [sndM_opairM] using hy0
      refine ⟨col, mem_funsM.mpr hcol_fn, fun α hα hsub k hk => ?_⟩
      have hpJ : opairM α k ∈ₘ J :=
        (hmem_J _).mpr ⟨opairM_mem_prodM.mpr ⟨hα, hk⟩, by simpa [fstM_opairM] using hsub⟩
      obtain ⟨n, hnω, hgn⟩ := hg_surj (opairM α k) hpJ
      have hξ_mem : (pick ⬝ₘ n) ∈ₘ (enum ⬝ₘ α) := by
        have h1 := (hpick_spec n hnω).1
        rwa [hgn, fstM_opairM] at h1
      have hξ_β : (pick ⬝ₘ n) ∈ₘ β := hsub _ hξ_mem
      refine ⟨pick ⬝ₘ n, hξ_mem, hξ_β, ?_⟩
      apply appM_eq_of_mem hcol_fn
      refine (mem_sepM hcol_rel).mpr ⟨opairM_mem_prodM.mpr ⟨hξ_β, hk⟩,
        Or.inl ⟨n, hnω, by simp [fstM_opairM], by simp [sndM_opairM, hgn]⟩⟩
    · have h0in3 : emptyM M ∈ₘ threeM M := mem_threeM.mpr (Or.inl rfl)
      have hconst0 : DefFn1 M (fun _ : M => emptyM M) :=
        Def2.of_def1_right ((Def1.eq_const (emptyM M)).iff_of_equiv fun _ => eq_comm)
      let col := mkFuncM β hconst0
      have hcol_fn : IsFuncM col β (threeM M) := isFuncM_mkFuncM hconst0 fun _ _ => h0in3
      refine ⟨col, mem_funsM.mpr hcol_fn, fun α hα hsub k hk => ?_⟩
      exact (hJne ⟨opairM α k, (hmem_J _).mpr ⟨opairM_mem_prodM.mpr ⟨hα, hk⟩, by simpa [fstM_opairM] using hsub⟩⟩).elim
  -- Step 4: Use Axiom of Choice to pick one `colβ` for each `β ∈ₘ ω₁`, and glue into `c : pairs2M ω₁ → threeM M`!
  have hgood_rel : Def2 M (fun β col =>
      col ∈ₘ funsM β (threeM M) ∧
      ∀ α : M, α ∈ₘ β → (enum ⬝ₘ α) ⊆ₘ β → ∀ k : M, k ∈ₘ threeM M →
        ∃ ξ : M, ξ ∈ₘ (enum ⬝ₘ α) ∧ ξ ∈ₘ β ∧ (col ⬝ₘ ξ) = k) := by
    have h1 : Def2 M (fun β col => col ∈ₘ funsM β (threeM M)) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_right defFn2_funsM (threeM M))).and
        (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun β col =>
        ⟨fun ⟨F, hF, hc⟩ => by dsimp only at hF; rwa [hF], fun hc => ⟨_, rfl, hc⟩⟩
    have hhit_d4 : Definable M (fun xs : Fin 4 → M =>
        xs 2 ∈ₘ xs 0 → (enum ⬝ₘ xs 2) ⊆ₘ xs 0 → xs 3 ∈ₘ threeM M →
        ∃ ξ : M, ξ ∈ₘ (enum ⬝ₘ xs 2) ∧ ξ ∈ₘ xs 0 ∧ (xs 1 ⬝ₘ ξ) = xs 3) := by
      have hbody : Definable M (fun ys : Fin 5 → M =>
          ys 4 ∈ₘ (enum ⬝ₘ ys 2) ∧ ys 4 ∈ₘ ys 0 ∧ (ys 1 ⬝ₘ ys 4) = ys 3) := by
        have ha : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ (enum ⬝ₘ ys 2)) := by
          have hd2 : Def2 M (fun a x => x ∈ₘ (enum ⬝ₘ a)) :=
            (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM enum)).and
              (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun a x =>
              ⟨fun ⟨e, he, hx⟩ => by dsimp only at he; rwa [he], fun hx => ⟨_, rfl, hx⟩⟩
          exact hd2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)
        have hb : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 0) := Definable.mem 4 0
        have hc : Definable M (fun ys : Fin 5 → M => (ys 1 ⬝ₘ ys 4) = ys 3) :=
          defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 3)
        exact ha.and (hb.and hc)
      have hp1 : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ xs 0) := Definable.mem 2 0
      have hp2 : Definable M (fun xs : Fin 4 → M => (enum ⬝ₘ xs 2) ⊆ₘ xs 0) := by
        have hd2 : Def2 M (fun a b => (enum ⬝ₘ a) ⊆ₘ b) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM enum)).and
            (Def3.of_def2_12 def2_subM.swap))).iff_of_equiv fun a b =>
            ⟨fun ⟨e, he, hs⟩ => by dsimp only at he; rwa [he], fun hs => ⟨_, rfl, hs⟩⟩
        exact hd2.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0)
      have hp3 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ threeM M) :=
        (Def1.mem_const (threeM M)).reindex (fun _ : Fin 1 => 3)
      exact hp1.imp (hp2.imp (hp3.imp (Definable.ex hbody)))
    have h2 : Def2 M (fun β col =>
        ∀ α : M, α ∈ₘ β → (enum ⬝ₘ α) ⊆ₘ β → ∀ k : M, k ∈ₘ threeM M →
          ∃ ξ : M, ξ ∈ₘ (enum ⬝ₘ α) ∧ ξ ∈ₘ β ∧ (col ⬝ₘ ξ) = k) := by
      have hall := Definable.all (Definable.all hhit_d4)
      exact hall.iff_of_equiv fun xs => by
        constructor
        · intro h α hα hsub k hk; exact h α k hα hsub hk
        · intro h α k hα hsub hk; exact h α hα hsub k hk
    exact h1.and h2
  have hB_def : DefFn1 M (fun β => sepM (funsM β (threeM M)) (Def1.of_def2_left β hgood_rel)) :=
    defFn1_sepM_param (DefFn2.fix_right defFn2_funsM (threeM M)) hgood_rel
  let Fam := imageM ω₁ hB_def
  have hFam_ne : ∀ B : M, B ∈ₘ Fam → ∃ col : M, col ∈ₘ B := by
    intro B hB
    rcases (mem_imageM hB_def).mp hB with ⟨β, hβ, rfl⟩
    obtain ⟨col, hcol1, hcol2⟩ := hcol_at β hβ
    exact ⟨col, (mem_sepM _).mpr ⟨hcol1, hcol1, hcol2⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
  let colAt : M → M := fun β => ch ⬝ₘ sepM (funsM β (threeM M)) (Def1.of_def2_left β hgood_rel)
  have hcolAt_def : DefFn1 M colAt := DefFn1.comp hB_def (DefFn2.fix_left defFn2_appM ch)
  have hcolAt_spec : ∀ β : M, β ∈ₘ ω₁ →
      IsFuncM (colAt β) β (threeM M) ∧
      ∀ α : M, α ∈ₘ β → (enum ⬝ₘ α) ⊆ₘ β → ∀ k : M, k ∈ₘ threeM M →
        ∃ ξ : M, ξ ∈ₘ (enum ⬝ₘ α) ∧ ξ ∈ₘ β ∧ (colAt β ⬝ₘ ξ) = k := by
    intro β hβ
    have hBm : sepM (funsM β (threeM M)) (Def1.of_def2_left β hgood_rel) ∈ₘ Fam :=
      (mem_imageM hB_def).mpr ⟨β, hβ, rfl⟩
    have hcm := (mem_sepM _).mp (hch_mem _ hBm)
    exact ⟨mem_funsM.mp hcm.1, hcm.2.2⟩
  -- Define `c : pairs2M ω₁ → threeM M` by `c({a, b}) = colAt b a` for `a ∈ₘ b`!
  have hc_rel : Def1 M (fun q =>
      ∃ a : M, a ∈ₘ ω₁ ∧ ∃ b : M, b ∈ₘ ω₁ ∧ a ∈ₘ b ∧ fstM q = pairM a b ∧ sndM q = (colAt b ⬝ₘ a)) := by
    have hfp : Def3 M (fun q a b => fstM q = pairM a b) := by
      have h4 : Definable M (fun xs : Fin 4 → M => fstM (xs 0) = xs 3 ∧ pairM (xs 1) (xs 2) = xs 3) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3))
      exact (Definable.ex h4).iff_of_equiv fun xs =>
        ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨pairM (xs 1) (xs 2), h, rfl⟩⟩
    have hsp : Def3 M (fun q a b => sndM q = (colAt b ⬝ₘ a)) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          sndM (xs 0) = xs 3 ∧ colAt (xs 2) = xs 4 ∧ (xs 4 ⬝ₘ xs 1) = xs 3) :=
        (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
          ((hcolAt_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
            (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)))
      exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
        ⟨fun ⟨v, w, h1, h2, h3⟩ => by
           have h1' : sndM (xs 0) = v := by simpa [Fin.snoc] using h1
           have h2' : colAt (xs 2) = w := h2
           have h3' : (w ⬝ₘ xs 1) = v := by simpa [Fin.snoc] using h3
           dsimp only; rw [h1', ← h3', ← h2'],
         fun h => ⟨colAt (xs 2) ⬝ₘ xs 1, colAt (xs 2),
           by dsimp only at h; simpa [Fin.snoc] using h,
           rfl, by simp [Fin.snoc]⟩⟩
    have hd3 : Def3 M (fun q a b => b ∈ₘ ω₁ ∧ a ∈ₘ b ∧ fstM q = pairM a b ∧ sndM q = (colAt b ⬝ₘ a)) :=
      (Def3.of_def1_2 (Def1.mem_const ω₁)).and
        ((Def3.of_def2_12 Def2.mem).and (hfp.and hsp))
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const ω₁)).and (Def2.ex_of_def3 hd3))
  let c : M := sepM (prodM (pairs2M ω₁) (threeM M)) hc_rel
  have hc_fn : IsFuncM c (pairs2M ω₁) (threeM M) := by
    refine ⟨fun q hq => ((mem_sepM hc_rel).mp hq).1, fun p hp => ?_⟩
    rcases mem_pairs2M.mp hp with ⟨a, ha, b, hb, hne, rfl⟩
    have hord_pair : ∃ x y : M, x ∈ₘ ω₁ ∧ y ∈ₘ ω₁ ∧ x ∈ₘ y ∧ pairM a b = pairM x y := by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ha) (isOrdinalM_mem hω₁_ord hb) with hlt | heq | hgt
      · exact ⟨a, b, ha, hb, hlt, rfl⟩
      · exact (hne heq).elim
      · exact ⟨b, a, hb, ha, hgt, extM fun z => by simp [mem_pairM, or_comm]⟩
    obtain ⟨x, y, hx, hy, hxy, hpeq⟩ := hord_pair
    have hk3 : (colAt y ⬝ₘ x) ∈ₘ threeM M := appM_mem (hcolAt_spec y hy).1 hxy
    refine ⟨colAt y ⬝ₘ x, hk3, (mem_sepM hc_rel).mpr ⟨opairM_mem_prodM.mpr ⟨hp, hk3⟩,
        x, hx, y, hy, hxy, by simp [fstM_opairM, hpeq], by simp [sndM_opairM]⟩, fun k' hk' => ?_⟩
    rcases (mem_sepM hc_rel).mp hk' with ⟨_, x', hx', y', hy', hx'y', hp', hk'eq⟩
    simp only [fstM_opairM, sndM_opairM] at hp' hk'eq
    have hpair_eq : pairM x y = pairM x' y' := hpeq.symm.trans hp'
    have hx_mem : x ∈ₘ pairM x' y' := hpair_eq ▸ mem_pairM.mpr (Or.inl rfl)
    have hy_mem : y ∈ₘ pairM x' y' := hpair_eq ▸ mem_pairM.mpr (Or.inr rfl)
    rcases mem_pairM.mp hx_mem with rfl | rfl
    · rcases mem_pairM.mp hy_mem with h | rfl
      · exact (mem_irreflM _ (h ▸ hxy)).elim
      · exact hk'eq
    · rcases mem_pairM.mp hy_mem with rfl | h
      · exact (mem_irreflM _ ((isOrdinalM_mem hω₁_ord hy').1 _ hx'y' _ hxy)).elim
      · exact (mem_irreflM _ (h ▸ hxy)).elim
  have hc_app : ∀ x y : M, x ∈ₘ ω₁ → y ∈ₘ ω₁ → x ∈ₘ y →
      (c ⬝ₘ pairM x y) = (colAt y ⬝ₘ x) := by
    intro x y hx hy hxy
    have hne : x ≠ y := fun h => mem_irreflM x (h ▸ hxy)
    have hp : pairM x y ∈ₘ pairs2M ω₁ := mem_pairs2M.mpr ⟨x, hx, y, hy, hne, rfl⟩
    have hk3 : (colAt y ⬝ₘ x) ∈ₘ threeM M := appM_mem (hcolAt_spec y hy).1 hxy
    exact appM_eq_of_mem hc_fn ((mem_sepM hc_rel).mpr ⟨opairM_mem_prodM.mpr ⟨hp, hk3⟩,
      x, hx, y, hy, hxy, by simp [fstM_opairM], by simp [sndM_opairM]⟩)
  -- Step 5: Verify every uncountable `A ⊆ₘ ω₁` realizes all `3` colors!
  refine ⟨c, hc_fn, fun A hAω₁ hAunc k hk => ?_⟩
  have hω_le_A : CardLeM ω A := by
    rcases ord_trichotomy (cardM_isCardinal ω).1 (cardM_isCardinal A).1 with hlt | heq | hgt
    · exact cardM_le_iff.mp ((cardM_isCardinal A).1.1 _ hlt)
    · exact cardM_le_iff.mp (heq ▸ subM_refl _)
    · exact (hAunc (cardM_le_iff.mp ((cardM_isCardinal ω).1.1 _ hgt))).elim
  obtain ⟨eB, heB_inj⟩ := hω_le_A
  let B := ranM eB
  have hB_sub_A : B ⊆ₘ A := fun z hz => by
    rcases mem_ranM.mp hz with ⟨n, hn⟩
    exact (opairM_mem_prodM.mp (heB_inj.1.1 _ hn)).2
  have hB_eq_ω : CardEqM B ω := by
    refine cardEqM_symm ⟨eB, ⟨⟨fun p hp => ?_, fun n hn => ?_⟩, heB_inj.2⟩, fun y hy => ?_⟩
    · rcases mem_prodM.mp (heB_inj.1.1 p hp) with ⟨n, hn, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hn, mem_ranM.mpr ⟨n, hp⟩⟩
    · obtain ⟨y, _, hny, huniq⟩ := heB_inj.1.2 n hn
      exact ⟨y, mem_ranM.mpr ⟨n, hny⟩, hny, huniq⟩
    · rcases mem_ranM.mp hy with ⟨n, hn⟩
      exact ⟨n, (opairM_mem_prodM.mp (heB_inj.1.1 _ hn)).1, appM_eq_of_mem heB_inj.1 hn⟩
  have hB_IC : B ∈ₘ InfCnt := (hmem_InfCnt B).mpr ⟨fun z hz => hAω₁ z (hB_sub_A z hz), hB_eq_ω⟩
  obtain ⟨α, hαω₁, hαeq⟩ := henum_surj B hB_IC
  have h0inω : emptyM M ∈ₘ ω := natToM_mem_omegaM 0
  have hω₁_lim : IsLimitOrdM ω₁ := by
    refine ⟨hω₁_ord, ⟨emptyM M, hω₁_ord.1 ω hω_lt_ω₁ _ h0inω⟩, fun δ hδ => ?_⟩
    refine ⟨succOrdM δ, ?_, mem_succOrdM.mpr (Or.inl rfl)⟩
    have hδ_ord : IsOrdinalM δ := isOrdinalM_mem hω₁_ord hδ
    rcases ord_trichotomy (isOrdinalM_succ hδ_ord) hω₁_ord with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hs_le : CardLeM (succOrdM δ) ω := by
        have h1 : CardLeM δ ω := hinit_cnt δ hδ
        have h2 : CardLeM (singM δ) ω := by
          let f := singM (opairM δ (emptyM M))
          have hf : IsFuncM f (singM δ) ω := ⟨fun p hp => by
              rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, h0inω⟩,
            fun x hx => ⟨emptyM M, h0inω, by rw [mem_singM.mp hx]; exact mem_singM.mpr rfl,
              fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
          exact ⟨f, hf, fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩
        have hsu : succOrdM δ = (δ ∪ₘ singM δ) := extM fun z => by
          rw [mem_succOrdM, mem_unionM, mem_singM, or_comm]
        rw [hsu]; exact cardLeM_union hω_inf h1 h2
      rw [heq] at hs_le
      exact not_cardLeM_of_ord_lt hω₁_card hω_lt_ω₁ hs_le
    · exfalso
      have hω₁_in_δ : ω₁ ∈ₘ δ ∨ ω₁ = δ := by
        rcases mem_succOrdM.mp hgt with rfl | h
        · exact Or.inr rfl
        · exact Or.inl h
      rcases hω₁_in_δ with h | h
      · exact mem_irreflM ω₁ (hω₁_ord.1 δ hδ _ h)
      · exact mem_irreflM δ (h ▸ hδ)
  have hsup_lt : sUnionM B ∈ₘ ω₁ := by
    have heB_ω₁ : IsFuncM eB ω ω₁ :=
      ⟨fun p hp => by
        rcases mem_prodM.mp (heB_inj.1.1 p hp) with ⟨n, hn, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hn, hAω₁ y hy⟩,
       fun n hn => by
        obtain ⟨y, hy, hny, huniq⟩ := heB_inj.1.2 n hn
        exact ⟨y, hAω₁ y hy, hny, huniq⟩⟩
    obtain ⟨δ, hδω₁, hB_lt_δ⟩ := hω₁_reg.2 ω eB hω_lt_ω₁ heB_ω₁
    have hsup_ord : IsOrdinalM (sUnionM B) :=
      isOrdinalM_sUnion fun b hb => isOrdinalM_mem hω₁_ord (hAω₁ b (hB_sub_A b hb))
    have hsup_sub_δ : sUnionM B ⊆ₘ δ := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨b, hb, hzb⟩
      rcases mem_ranM.mp hb with ⟨n, hnb⟩
      have hnω : n ∈ₘ ω := (opairM_mem_prodM.mp (heB_inj.1.1 _ hnb)).1
      have hbeq : (eB ⬝ₘ n) = b := appM_eq_of_mem heB_inj.1 hnb
      exact (isOrdinalM_mem hω₁_ord hδω₁).1 b (hbeq ▸ hB_lt_δ n hnω) z hzb
    rcases (ord_sub_iff hsup_ord (isOrdinalM_mem hω₁_ord hδω₁)).mp hsup_sub_δ with hlt | heq
    · exact hω₁_ord.1 δ hδω₁ _ hlt
    · exact heq ▸ hδω₁
  have hu_lt : (α ∪ₘ sUnionM B) ∈ₘ ω₁ := by
    rcases ord_union_eq_max (isOrdinalM_mem hω₁_ord hαω₁) (isOrdinalM_mem hω₁_ord hsup_lt) with h | h
    · rw [h]; exact hαω₁
    · rw [h]; exact hsup_lt
  have hsucc_lt : ∀ δ : M, δ ∈ₘ ω₁ → succOrdM δ ∈ₘ ω₁ := fun δ hδ => by
    rcases hω₁_lim.2.2 δ hδ with ⟨η, hηω₁, hδη⟩
    have hsu : succOrdM δ ⊆ₘ η := fun z hz => by
      rcases mem_succOrdM.mp hz with rfl | hzδ
      · exact hδη
      · exact (isOrdinalM_mem hω₁_ord hηω₁).1 δ hδη z hzδ
    rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hω₁_ord hδ)) (isOrdinalM_mem hω₁_ord hηω₁)).mp hsu with hlt | heq
    · exact hω₁_ord.1 η hηω₁ _ hlt
    · exact heq ▸ hηω₁
  set γ := succOrdM (α ∪ₘ sUnionM B)
  have hγ_lt : γ ∈ₘ ω₁ := hsucc_lt _ hu_lt
  have hex_β : ∃ β : M, β ∈ₘ A ∧ γ ∈ₘ β := by
    by_contra hnot
    have hA_sub_sγ : A ⊆ₘ succOrdM γ := fun a ha => by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_ord (hAω₁ a ha)) (isOrdinalM_mem hω₁_ord hγ_lt) with hlt | rfl | hgt
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl rfl)
      · exact (hnot ⟨a, ha, hgt⟩).elim
    exact hAunc (cardLeM_trans (cardLeM_of_subM hA_sub_sγ) (hinit_cnt _ (hsucc_lt γ hγ_lt)))
  obtain ⟨β, hβA, hγβ⟩ := hex_β
  have hβω₁ : β ∈ₘ ω₁ := hAω₁ β hβA
  have hβ_ord : IsOrdinalM β := isOrdinalM_mem hω₁_ord hβω₁
  have hu_lt_β : (α ∪ₘ sUnionM B) ∈ₘ β :=
    hβ_ord.1 γ hγβ _ (mem_succOrdM.mpr (Or.inl rfl))
  have hα_lt_β : α ∈ₘ β := by
    rcases ord_trichotomy (isOrdinalM_mem hω₁_ord hαω₁) (isOrdinalM_mem hω₁_ord hsup_lt) with hlt | heq | hgt
    · have : (α ∪ₘ sUnionM B) = sUnionM B := extM fun z => by
        rw [mem_unionM]; exact ⟨fun h => h.elim (fun ha => (isOrdinalM_mem hω₁_ord hsup_lt).1 α hlt z ha) id, Or.inr⟩
      rw [this] at hu_lt_β
      exact hβ_ord.1 _ hu_lt_β _ hlt
    · have : (α ∪ₘ sUnionM B) = α := extM fun z => by rw [mem_unionM, heq]; simp
      rwa [this] at hu_lt_β
    · have : (α ∪ₘ sUnionM B) = α := extM fun z => by
        rw [mem_unionM]; exact ⟨fun h => h.elim id (fun hb => (isOrdinalM_mem hω₁_ord hαω₁).1 _ hgt z hb), Or.inl⟩
      rwa [this] at hu_lt_β
  have hB_sub_β : (enum ⬝ₘ α) ⊆ₘ β := by
    rw [hαeq]
    intro b hb
    have hb_sub : b ⊆ₘ sUnionM B := fun z hz => mem_sUnionM.mpr ⟨b, hb, hz⟩
    have hsup_lt_β : sUnionM B ∈ₘ β := by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_ord hαω₁) (isOrdinalM_mem hω₁_ord hsup_lt) with hlt | heq | hgt
      · have : (α ∪ₘ sUnionM B) = sUnionM B := extM fun z => by
          rw [mem_unionM]; exact ⟨fun h => h.elim (fun ha => (isOrdinalM_mem hω₁_ord hsup_lt).1 α hlt z ha) id, Or.inr⟩
        rwa [this] at hu_lt_β
      · rwa [← heq]
      · have : (α ∪ₘ sUnionM B) = α := extM fun z => by
          rw [mem_unionM]; exact ⟨fun h => h.elim id (fun hb => (isOrdinalM_mem hω₁_ord hαω₁).1 _ hgt z hb), Or.inl⟩
        rw [this] at hu_lt_β
        exact hβ_ord.1 α hu_lt_β _ hgt
    rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord (hAω₁ b (hB_sub_A b hb))) (isOrdinalM_mem hω₁_ord hsup_lt)).mp hb_sub with hlt | heq
    · exact hβ_ord.1 _ hsup_lt_β _ hlt
    · exact heq ▸ hsup_lt_β
  obtain ⟨ξ, hξB, hξβ, hcol⟩ := (hcolAt_spec β hβω₁).2 α hα_lt_β hB_sub_β k hk
  rw [hαeq] at hξB
  have hξA : ξ ∈ₘ A := hB_sub_A ξ hξB
  have hξne : ξ ≠ β := fun h => mem_irreflM β (h ▸ hξβ)
  refine ⟨ξ, hξA, β, hβA, hξne, ?_⟩
  rw [hc_app ξ β (hAω₁ ξ hξA) hβω₁ hξβ]
  exact hcol

end Model

end Erdos474
