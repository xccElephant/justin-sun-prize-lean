/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Object-Level Combinatorics of Erdős Problem #474 (`JSP-000386`)

Defines the exact object-level statement `Erdos474Statement` ($2^{\aleph_0} \not\to [\aleph_1]^2_3$),
the general square-bracket partition relation `SquareBracket θ δ σ κ` ($\theta \to [\delta]^2_{\sigma, \kappa}$),
proves exact equivalences between unordered-pair (`Sym2 ℝ`), symmetric (`ℝ → ℝ → Fin 3`),
and cardinal formulations, and proves the classical positive direction under the Continuum Hypothesis
(Erdős 1954 / Erdős–Hajnal–Rado 1965 Theorem 17): `CH → Erdos474Statement`.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Classical

namespace Erdos474

universe u

/-! ### 1. Core Definitions -/

/-- Exact object-level statement of Erdős Problem #474 (`JSP-000386`):
pairs of real numbers can be `3`-colored so that every uncountable subset of `ℝ` realizes
all `3` colors (`2^{ℵ₀} ↛ [ℵ₁]²₃`). -/
def Erdos474Statement : Prop :=
  ∃ c : Sym2 ℝ → Fin 3, ∀ A : Set ℝ, ¬ A.Countable →
    ∀ k : Fin 3, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c s(x, y) = k

/-- General square-bracket partition relation `θ → [δ]²_{σ, κ}`:
for every carrier `α` of cardinality `θ`, color set `γ` of cardinality `σ`, and coloring
`c : Sym2 α → γ`, there exists a subset `A ⊆ α` of cardinality `δ` whose pair-colors
`{c s(x, y) | x ∈ A, y ∈ A, x ≠ y}` have cardinality at most `κ`. -/
def SquareBracket (θ δ σ κ : Cardinal.{u}) : Prop :=
  ∀ (α : Type u) (_ : #α = θ) (γ : Type u) (_ : #γ = σ) (c : Sym2 α → γ),
    ∃ A : Set α, #A = δ ∧
      #{k : γ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c s(x, y) = k} ≤ κ

/-- Existence of a measurable cardinal (an uncountable cardinal `κ` admitting a `κ`-complete
nonprincipal ultrafilter on `𝒫(κ)`). -/
def ExistsMeasurableCardinal : Prop :=
  ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧
    ∃ U : Set (Set κ.ord.ToType),
      (∅ ∉ U) ∧
      (Set.univ ∈ U) ∧
      (∀ A ∈ U, ∀ B, A ⊆ B → B ∈ U) ∧
      (∀ A, A ∈ U ∨ Aᶜ ∈ U) ∧
      (∀ a : κ.ord.ToType, ({a} : Set κ.ord.ToType) ∉ U) ∧
      (∀ S : Set (Set κ.ord.ToType), S ⊆ U → #S < κ → ⋂₀ S ∈ U)

/-! ### 2. Equivalent Formulations of `Erdos474Statement` -/

/-- Equivalence with symmetric binary functions `ℝ → ℝ → Fin 3`. -/
theorem erdos474_iff_symm_fn :
    Erdos474Statement ↔
      ∃ c : ℝ → ℝ → Fin 3, (∀ x y, c x y = c y x) ∧
        ∀ A : Set ℝ, ¬ A.Countable → ∀ k : Fin 3, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c x y = k := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun x y => c s(x, y), fun x y => by dsimp only; rw [Sym2.eq_swap], hc⟩
  · rintro ⟨c, hsym, hc⟩
    refine ⟨Sym2.lift ⟨c, hsym⟩, fun A hA k => ?_⟩
    simpa using hc A hA k

/-- Helper: a subset `S ⊆ Fin 3` has cardinality `≤ 2` iff it omits some `k : Fin 3`. -/
lemma card_sub_fin3_le_two_iff (S : Set (Fin 3)) :
    #S ≤ 2 ↔ ∃ k : Fin 3, k ∉ S := by
  constructor
  · intro hle
    by_contra hall
    push Not at hall
    have huniv : S = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_fintype, Fintype.card_fin] at hle
    norm_num at hle
  · rintro ⟨k, hk⟩
    have hsub : S ⊆ ({k}ᶜ : Set (Fin 3)) := fun x hx hxk => hk (hxk ▸ hx)
    calc #S ≤ #({k}ᶜ : Set (Fin 3)) := Cardinal.mk_le_mk_of_subset hsub
      _ = 2 := by
        rw [Cardinal.mk_fintype]
        have : Fintype.card ({k}ᶜ : Set (Fin 3)) = 2 := by
          rw [Fintype.card_of_subtype (Finset.univ.erase k) (by simp)]
          simp
        exact_mod_cast this

/-- Equivalence between `Erdos474Statement` and the cardinal negative square-bracket relation
`¬ SquareBracket (2 ^ ℵ₀) ℵ₁ 3 2` (i.e. `2^{ℵ₀} ↛ [ℵ₁]²₃`). -/
theorem erdos474_iff_not_squareBracket :
    Erdos474Statement ↔ ¬ SquareBracket.{0} (2 ^ ℵ₀) (aleph 1) 3 2 := by
  have hRcard : #(ℝ : Type 0) = 2 ^ ℵ₀ := Cardinal.mk_real
  have hFcard : #(Fin 3 : Type 0) = 3 := by simp
  constructor
  · rintro ⟨c, hc⟩ hSB
    obtain ⟨A, hAcard, hAcol⟩ := hSB ℝ hRcard (Fin 3) hFcard c
    have hAunc : ¬ A.Countable := by
      intro hcnt
      have hle : #A ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hcnt.to_subtype
      rw [hAcard] at hle
      have hlt : ℵ₀ < aleph 1 := by simp
      exact not_lt_of_ge hle hlt
    obtain ⟨k, hk⟩ := (card_sub_fin3_le_two_iff _).mp hAcol
    exact hk (hc A hAunc k)
  · intro hnotSB
    unfold SquareBracket at hnotSB
    push Not at hnotSB
    obtain ⟨α, hα, γ, hγ, c, hc⟩ := hnotSB
    obtain ⟨eα⟩ := Cardinal.eq.mp (hRcard.trans hα.symm)
    obtain ⟨eγ⟩ := Cardinal.eq.mp (hγ.trans hFcard.symm)
    refine ⟨fun u => eγ (c (Sym2.map eα u)), fun A hA k => ?_⟩
    have hA_gt : ℵ₀ < #A := by
      rw [← not_le]
      intro hle
      have hcnt : Countable A := Cardinal.mk_le_aleph0_iff.mp hle
      exact hA (Set.countable_coe_iff.mp hcnt)
    have hA_ge : aleph 1 ≤ #A := by
      rw [← Cardinal.aleph_zero] at hA_gt
      have : Order.succ (aleph (0 : Ordinal.{0})) ≤ #A := Order.succ_le_of_lt hA_gt
      simpa [Cardinal.succ_aleph] using this
    obtain ⟨B, hBA, hBcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hA_ge
    let B' : Set α := eα '' B
    have hB'card : #B' = aleph 1 := by
      rw [Cardinal.mk_image_eq eα.injective, hBcard]
    have hgt2 := hc B' hB'card
    let Sγ : Set γ := {m : γ | ∃ x ∈ B', ∃ y ∈ B', x ≠ y ∧ c s(x, y) = m}
    have hSγ_card : #(eγ '' Sγ) = #Sγ := Cardinal.mk_image_eq eγ.injective
    have hmem : eγ.symm k ∈ Sγ := by
      by_contra hnot
      have hnot' : k ∉ eγ '' Sγ := by
        rintro ⟨m, hm, rfl⟩
        exact hnot (by simpa using hm)
      have hle2 : #Sγ ≤ 2 := by
        rw [← hSγ_card]
        exact (card_sub_fin3_le_two_iff (eγ '' Sγ)).mpr ⟨k, hnot'⟩
      exact not_le_of_gt hgt2 hle2
    rcases hmem with ⟨x', ⟨x, hxB, rfl⟩, y', ⟨y, hyB, rfl⟩, hne, hcol⟩
    refine ⟨x, hBA hxB, y, hBA hyB, fun hxy => hne (congrArg eα hxy), ?_⟩
    change eγ (c s(eα x, eα y)) = k
    rw [hcol, eγ.apply_symm_apply]

/-! ### 3. Classical Positive Direction Under CH (Erdős 1954 / `[EHR65]` Theorem 17) -/

/-- Object-level Erdős (1954) / `[EHR65]` Theorem 17: under the Continuum Hypothesis
`2^{ℵ₀} = ℵ₁`, pairs of reals can be `3`-colored so that every uncountable set realizes
all `3` colors. -/
theorem ch_implies_erdos474 (hCH : (2 ^ ℵ₀ : Cardinal.{0}) = aleph 1) :
    Erdos474Statement := by
  let Ω := (aleph 1).ord.ToType
  have hΩcard : #Ω = aleph 1 := by
    simp [Ω, Cardinal.mk_toType]
  have hRcard : #(ℝ : Type 0) = #Ω := by
    have hR : #(ℝ : Type 0) = 2 ^ ℵ₀ := Cardinal.mk_real
    rw [hR, hCH, hΩcard]
  obtain ⟨eR⟩ := Cardinal.eq.mp hRcard
  -- Every initial segment `{ξ : Ω | ξ < β}` is countable!
  have hinit_cnt : ∀ β : Ω, ({ξ : Ω | ξ < β} : Set Ω).Countable := by
    intro β
    have hcard_lt : #({ξ : Ω | ξ < β} : Set Ω) < aleph 1 := by
      have hord : (Ordinal.ToType.toOrd β).1 < (aleph 1).ord := (Ordinal.ToType.toOrd β).2
      have hlt_card : (Ordinal.ToType.toOrd β).1.card < aleph 1 :=
        Cardinal.lt_ord.mp hord
      have hsub_le : #({ξ : Ω | ξ < β} : Set Ω) ≤ #((Ordinal.ToType.toOrd β).1.ToType) := by
        refine Cardinal.mk_le_of_injective
          (f := fun ⟨ξ, hξ⟩ =>
            Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd ξ).1,
              (Ordinal.ToType.mk.symm.lt_iff_lt).mpr hξ⟩) ?_
        intro ⟨ξ₁, h₁⟩ ⟨ξ₂, h₂⟩ heq
        have h1 : (Ordinal.ToType.toOrd ξ₁).1 = (Ordinal.ToType.toOrd ξ₂).1 := by
          have := congrArg (fun a => (Ordinal.ToType.toOrd a).1) heq
          simpa using this
        exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h1))
      exact lt_of_le_of_lt (by simpa [Cardinal.mk_toType] using hsub_le) hlt_card
    have hle : #({ξ : Ω | ξ < β} : Set Ω) ≤ ℵ₀ := by
      by_contra hnot
      rw [not_le] at hnot
      have : aleph 1 ≤ #({ξ : Ω | ξ < β} : Set Ω) := by
        rw [← Cardinal.aleph_zero] at hnot
        simpa [Cardinal.succ_aleph] using Order.succ_le_of_lt hnot
      exact not_lt_of_ge this hcard_lt
    exact Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hle)
  -- Enumerate all countably infinite subsets of `Ω` using `|Ω|^{ℵ₀} = ℵ₁^{ℵ₀} = 2^{ℵ₀} = ℵ₁`!
  let InfCnt := {S : Set Ω // S.Countable ∧ S.Infinite}
  have hInfCnt_le : #InfCnt ≤ aleph 1 := by
    let seqOf : InfCnt → (ℕ → Ω) := fun S n =>
      (Classical.choose ((Set.countable_iff_exists_surjective S.2.2.nonempty).mp S.2.1) n).1
    have h1 : #InfCnt ≤ #(ℕ → Ω) := by
      refine Cardinal.mk_le_of_injective (f := seqOf) ?_
      intro S₁ S₂ heq
      apply Subtype.ext
      ext x
      have h1s := Classical.choose_spec
        ((Set.countable_iff_exists_surjective S₁.2.2.nonempty).mp S₁.2.1)
      have h2s := Classical.choose_spec
        ((Set.countable_iff_exists_surjective S₂.2.2.nonempty).mp S₂.2.1)
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := h1s ⟨x, hx⟩
        have hval : seqOf S₁ n = seqOf S₂ n := congrFun heq n
        have hx1 : seqOf S₁ n = x := congrArg Subtype.val hn
        rw [← hx1, hval]
        exact (Classical.choose ((Set.countable_iff_exists_surjective S₂.2.2.nonempty).mp S₂.2.1) n).2
      · intro hx
        obtain ⟨n, hn⟩ := h2s ⟨x, hx⟩
        have hval : seqOf S₁ n = seqOf S₂ n := congrFun heq n
        have hx2 : seqOf S₂ n = x := congrArg Subtype.val hn
        rw [← hx2, ← hval]
        exact (Classical.choose ((Set.countable_iff_exists_surjective S₁.2.2.nonempty).mp S₁.2.1) n).2
    calc #InfCnt ≤ #(ℕ → Ω) := h1
      _ = #Ω ^ ℵ₀ := by simp
      _ = (2 ^ ℵ₀ : Cardinal.{0}) ^ ℵ₀ := by rw [hΩcard, hCH]
      _ = 2 ^ (ℵ₀ * ℵ₀) := by rw [← Cardinal.power_mul]
      _ = 2 ^ ℵ₀ := by rw [Cardinal.mul_eq_self le_rfl]
      _ = aleph 1 := hCH
  have hInfCnt_ne : Nonempty InfCnt := by
    have hΩ_inf : #ℕ ≤ #Ω := by
      rw [Cardinal.mk_nat, hΩcard]
      exact le_of_lt (by simp)
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hΩ_inf
    exact ⟨⟨Set.range f, Set.countable_range f, Set.infinite_range_of_injective f.injective⟩⟩
  have hsurj : ∃ enum : Ω → InfCnt, Function.Surjective enum := by
    have hle : #InfCnt ≤ #Ω := hΩcard ▸ hInfCnt_le
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
    exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  obtain ⟨enum, henum⟩ := hsurj
  -- For each `β : Ω`, build a coloring `cβ : Ω → Fin 3` hitting every `(α < β, k)` where `(enum α).1 ⊆ {ξ | ξ < β}`!
  have hcol_at : ∀ β : Ω, ∃ f : Ω → Fin 3,
      ∀ α : Ω, α < β → (enum α).1 ⊆ {ξ : Ω | ξ < β} →
        ∀ k : Fin 3, ∃ ξ ∈ (enum α).1, ξ < β ∧ f ξ = k := by
    intro β
    let J : Set (Ω × Fin 3) := {p | p.1 < β ∧ (enum p.1).1 ⊆ {ξ : Ω | ξ < β}}
    have hJ_cnt : J.Countable := by
      refine Set.Countable.mono (fun p hp => ?_) ((hinit_cnt β).prod (Set.to_countable Set.univ))
      exact ⟨hp.1, trivial⟩
    by_cases hJne : J.Nonempty
    · obtain ⟨g, hg⟩ := (Set.countable_iff_exists_surjective hJne).mp hJ_cnt
      -- Recursively pick pairwise distinct `ξ n ∈ (enum (g n).1.1).1`!
      let pick : (n : ℕ) → {x : Ω // x ∈ (enum (g n).1.1).1} :=
        WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
          let used : Set Ω := ⋃ (m : Fin n), {(ih m.1 m.2).1}
          have hfin : used.Finite := Set.finite_iUnion fun _ => Set.finite_singleton _
          have hne : ((enum (g n).1.1).1 \ used).Nonempty :=
            ((enum (g n).1.1).2.2.sdiff hfin).nonempty
          ⟨Classical.choose hne, (Classical.choose_spec hne).1⟩
      have hpick_ne : ∀ m n : ℕ, m < n → (pick m).1 ≠ (pick n).1 := by
        intro m n hmn heq
        have hfix : pick n =
            let used : Set Ω := ⋃ (k : Fin n), {(pick k.1).1}
            have hfin : used.Finite := Set.finite_iUnion fun _ => Set.finite_singleton _
            have hne : ((enum (g n).1.1).1 \ used).Nonempty :=
              ((enum (g n).1.1).2.2.sdiff hfin).nonempty
            ⟨Classical.choose hne, (Classical.choose_spec hne).1⟩ :=
          WellFounded.fix_eq Nat.lt_wfRel.wf _ n
        have hspec := Classical.choose_spec
          (((enum (g n).1.1).2.2.sdiff
            (Set.finite_iUnion fun (k : Fin n) => Set.finite_singleton (pick k.1).1)).nonempty)
        have hval : (pick n).1 = Classical.choose
            (((enum (g n).1.1).2.2.sdiff
              (Set.finite_iUnion fun (k : Fin n) => Set.finite_singleton (pick k.1).1)).nonempty) :=
          congrArg Subtype.val hfix
        rw [hval] at heq
        exact hspec.2 (Set.mem_iUnion.mpr ⟨⟨m, hmn⟩, heq.symm⟩)
      have hpick_inj : Function.Injective (fun n => (pick n).1) := by
        intro m n heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpick_ne m n hlt heq
        · exact hpick_ne n m hgt heq.symm
      refine ⟨fun x => if h : ∃ n : ℕ, (pick n).1 = x then (g (Classical.choose h)).1.2 else 0,
        fun α hα hsub k => ?_⟩
      obtain ⟨n, hn⟩ := hg ⟨(α, k), hα, hsub⟩
      have hgn1 : (g n).1.1 = α := congrArg (fun p : J => p.1.1) hn
      have hgn2 : (g n).1.2 = k := congrArg (fun p : J => p.1.2) hn
      have hmem_α : (pick n).1 ∈ (enum α).1 := by simpa [hgn1] using (pick n).2
      refine ⟨(pick n).1, hmem_α, hsub hmem_α, ?_⟩
      have hex : ∃ m : ℕ, (pick m).1 = (pick n).1 := ⟨n, rfl⟩
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hmeq : Classical.choose hex = n := hpick_inj (Classical.choose_spec hex)
      rw [hmeq, hgn2]
    · refine ⟨fun _ => 0, fun α hα hsub k => ?_⟩
      exact (hJne ⟨(α, k), hα, hsub⟩).elim
  choose cβ hcβ using hcol_at
  -- Define symmetric coloring on `ℝ` via `eR : ℝ ≃ Ω`!
  refine erdos474_iff_symm_fn.mpr ?_
  let colΩ : Ω → Ω → Fin 3 := fun x y =>
    if x < y then cβ y x else if y < x then cβ x y else 0
  have hcolΩ_sym : ∀ x y, colΩ x y = colΩ y x := by
    intro x y
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · simp [colΩ, hlt, not_lt_of_gt hlt]
    · simp [colΩ]
    · simp [colΩ, hgt, not_lt_of_gt hgt]
  refine ⟨fun x y => colΩ (eR x) (eR y), fun x y => hcolΩ_sym _ _, fun A hA k => ?_⟩
  let A' : Set Ω := eR '' A
  have hA'unc : ¬ A'.Countable := fun hcnt =>
    hA ((hcnt.preimage eR.injective).mono (by intro x hx; exact ⟨x, hx, rfl⟩))
  -- Pick a countably infinite subset `B ⊆ A'`!
  have hA'_inf : A'.Infinite := fun hfin => hA'unc hfin.countable
  obtain ⟨B, hBA', hBcnt, hBinf⟩ := hA'_inf.exists_subset_countable_infinite
  obtain ⟨α, hαeq⟩ := henum ⟨B, hBcnt, hBinf⟩
  -- Since `B` is countable, `{ξ : Ω | ξ ≤ α} ∪ ⋃ b ∈ B, {ξ : Ω | ξ ≤ b}` is countable!
  have hbd_cnt : ({ξ : Ω | ξ ≤ α} ∪ ⋃ b ∈ B, {ξ : Ω | ξ ≤ b}).Countable := by
    refine Set.Countable.union ?_ (hBcnt.biUnion fun b _ => ?_)
    · have : ({ξ : Ω | ξ ≤ α} : Set Ω) = {ξ : Ω | ξ < α} ∪ {α} := by
        ext ξ; simp [le_iff_lt_or_eq, or_comm]
      rw [this]; exact (hinit_cnt α).union (Set.countable_singleton α)
    · have : ({ξ : Ω | ξ ≤ b} : Set Ω) = {ξ : Ω | ξ < b} ∪ {b} := by
        ext ξ; simp [le_iff_lt_or_eq, or_comm]
      rw [this]; exact (hinit_cnt b).union (Set.countable_singleton b)
  have hex_β : ∃ β ∈ A', β ∉ ({ξ : Ω | ξ ≤ α} ∪ ⋃ b ∈ B, {ξ : Ω | ξ ≤ b}) := by
    by_contra hall
    push Not at hall
    exact hA'unc (hbd_cnt.mono hall)
  obtain ⟨β, hβA', hβnot⟩ := hex_β
  have hαβ : α < β := lt_of_not_ge fun hle => hβnot (Or.inl hle)
  have hBsub : (enum α).1 ⊆ {ξ : Ω | ξ < β} := by
    intro b hb
    rw [hαeq] at hb
    change b < β
    exact lt_of_not_ge fun hle => hβnot (Or.inr (Set.mem_biUnion hb hle))
  obtain ⟨ξ, hξB, hξβ, hcol⟩ := hcβ β α hαβ hBsub k
  rw [hαeq] at hξB
  rcases hBA' hξB with ⟨x, hxA, hxEq⟩
  rcases hβA' with ⟨y, hyA, hyEq⟩
  refine ⟨x, hxA, y, hyA, fun hxy => ne_of_lt hξβ (hxEq.symm.trans ((congrArg eR hxy).trans hyEq)), ?_⟩
  dsimp only
  rw [hxEq, hyEq]
  simp [colΩ, hξβ, hcol]

end Erdos474
