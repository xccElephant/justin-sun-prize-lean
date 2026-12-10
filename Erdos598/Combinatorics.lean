/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Object-Level Combinatorics of Erdős Problem #598

Defines the exact object-level statement `Erdos598Statement` matching
`FormalConjectures/ErdosProblems/598.lean`:

> Let $m$ be an infinite cardinal and $\kappa = (2^{\aleph_0})^+$. Can one color the
> countable subsets of $m$ using $\kappa$ colors so that every $X \subseteq m$ with
> $|X| = \kappa$ contains countable subsets of all $\kappa$ colors?

Also defines the countably-infinite-subset variant `Erdos598CountablyInfinite` and
proves their exact equivalence in ZFC (`erdos598_iff_countablyInfinite`), as well as the
exact equivalence with the negative square-bracket partition relation
`∀ θ ≥ ℵ₀, ¬ CountableSquareBracket θ κ κ` (`erdos598_iff_not_squareBracket`).
-/

@[expose] public section

open Cardinal Ordinal Set
open scoped Cardinal Classical

namespace Erdos598

universe u

/-! ### 1. Core Definitions -/

/-- The successor cardinal of the continuum, `κ = (2 ^ ℵ₀)⁺`. -/
noncomputable def kappa598 : Cardinal.{u} :=
  Order.succ (2 ^ ℵ₀)

/-- Exact object-level statement of Erdős Problem #598, matching
`FormalConjectures/ErdosProblems/598.lean` verbatim (universe-polymorphic in `u`):
for every infinite type `m`, there exists a coloring `c` of the countable subsets of `m`
with `κ = (2 ^ ℵ₀)⁺` colors such that every subset `X ⊆ m` of cardinality `κ` realizes
all `κ` colors on its countable subsets. -/
def Erdos598Statement : Prop :=
  ∀ (m : Type u) [Infinite m],
    ∃ c : { s : Set m // s.Countable } → (kappa598.{u}).out,
    ∀ X : Set m, #X = kappa598.{u} →
      c '' { s : { sub : Set m // sub.Countable } | s.1 ⊆ X } = Set.univ

/-- Countably-infinite-subset variant of Erdős Problem #598: colors only subsets
`s ⊆ m` that are both countable and infinite (`[m]^{ℵ₀}`). -/
def Erdos598CountablyInfinite : Prop :=
  ∀ (m : Type u) [Infinite m],
    ∃ c : { s : Set m // s.Countable ∧ s.Infinite } → (kappa598.{u}).out,
    ∀ X : Set m, #X = kappa598.{u} →
      c '' { s : { sub : Set m // sub.Countable ∧ sub.Infinite } | s.1 ⊆ X } = Set.univ

/-- Countable square-bracket partition relation `θ → [δ]^{≤ω}_σ`:
for every carrier `α` of cardinality `θ`, color set `γ` of cardinality `σ`, and coloring
`c : { s : Set α // s.Countable } → γ`, there exists a subset `X ⊆ α` of cardinality `δ`
whose countable subsets omit at least one color in `γ`. -/
def CountableSquareBracket (θ δ σ : Cardinal.{u}) : Prop :=
  ∀ (α : Type u) (_ : #α = θ) (γ : Type u) (_ : #γ = σ)
    (c : { s : Set α // s.Countable } → γ),
    ∃ X : Set α, #X = δ ∧
      c '' { s : { sub : Set α // sub.Countable } | s.1 ⊆ X } ≠ Set.univ

/-! ### 2. Basic Properties of `kappa598` -/

lemma aleph0_lt_kappa598 : (ℵ₀ : Cardinal.{u}) < kappa598.{u} := by
  unfold kappa598
  exact (Cardinal.cantor ℵ₀).trans (Order.lt_succ (2 ^ ℵ₀))

lemma aleph0_le_kappa598 : (ℵ₀ : Cardinal.{u}) ≤ kappa598.{u} :=
  aleph0_lt_kappa598.le

lemma nonempty_kappa598_out : Nonempty (kappa598.{u}).out :=
  Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_out]
    exact ne_of_gt (Cardinal.aleph0_pos.trans aleph0_lt_kappa598))

/-! ### 3. Equivalence with Countably Infinite Subsets (`[m]^{ℵ₀}`) -/

/-- Given a strict well-order `r` on `m`, the tail of a subset `s ⊆ m` is the set of elements
of `s` that have infinitely many `r`-predecessors in `s`. -/
private def tailOf {m : Type u} (r : m → m → Prop) (s : Set m) : Set m :=
  { x ∈ s | Set.Infinite { y ∈ s | r y x } }

private lemma tailOf_countable {m : Type u} {r : m → m → Prop} {s : Set m}
    (hs : s.Countable) : (tailOf r s).Countable :=
  hs.mono fun _ hx => hx.1

/-- Recursively pick the first `n` elements of an infinite subset `X` of a well-ordered type. -/
private noncomputable def omegaPrefixList {m : Type u} {r : m → m → Prop} (hwf : WellFounded r)
    (X : Set m) (hInf : ∀ F : Finset m, (X \ (F : Set m)).Nonempty) : ℕ → Finset m
  | 0 => ∅
  | n + 1 =>
      let prev := omegaPrefixList hwf X hInf n
      insert (hwf.min (X \ (prev : Set m)) (hInf prev)) prev

private noncomputable def omegaPrefixSeq {m : Type u} {r : m → m → Prop} (hwf : WellFounded r)
    (X : Set m) (hInf : ∀ F : Finset m, (X \ (F : Set m)).Nonempty) (n : ℕ) : m :=
  hwf.min (X \ (omegaPrefixList hwf X hInf n : Set m)) (hInf _)

private lemma mem_omegaPrefixList_iff {m : Type u} {r : m → m → Prop} (hwf : WellFounded r)
    (X : Set m) (hInf : ∀ F : Finset m, (X \ (F : Set m)).Nonempty) (n : ℕ) (x : m) :
    x ∈ omegaPrefixList hwf X hInf n ↔ ∃ i < n, omegaPrefixSeq hwf X hInf i = x := by
  induction n with
  | zero => simp [omegaPrefixList]
  | succ n ih =>
    simp only [omegaPrefixList, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inr ⟨i, hlt, rfl⟩
      · exact Or.inl rfl

/-- Inside any uncountable set `X` equipped with a strict well-order `r`, there exists a
countably infinite subset `a ⊆ X` such that `X \ a` still has the same cardinality as `X`,
every element of `a` has only finitely many `r`-predecessors in `a`, and every element of
`X \ a` strictly succeeds every element of `a` under `r`. -/
private lemma exists_omega_prefix {m : Type u} (r : m → m → Prop) [hwo : IsWellOrder m r]
    {X : Set m} (hX : ℵ₀ < #X) :
    ∃ a : Set m, a ⊆ X ∧ a.Countable ∧ a.Infinite ∧ #(X \ a : Set m) = #X ∧
      (∀ x ∈ a, Set.Finite { y ∈ a | r y x }) ∧
      (∀ x ∈ a, ∀ y ∈ X \ a, r x y) := by
  have hwf : WellFounded r := hwo.wf
  have hInf : ∀ F : Finset m, (X \ (F : Set m)).Nonempty := by
    intro F
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have hle : #X ≤ ℵ₀ :=
      (Cardinal.mk_le_mk_of_subset hne).trans (Cardinal.lt_aleph0_of_finite _).le
    exact not_lt_of_ge hle hX
  let seq : ℕ → m := omegaPrefixSeq hwf X hInf
  have hseq_mem : ∀ n, seq n ∈ X := fun n =>
    (hwf.min_mem (X \ (omegaPrefixList hwf X hInf n : Set m)) (hInf _)).1
  have hseq_not_mem_prev : ∀ n, seq n ∉ omegaPrefixList hwf X hInf n := fun n =>
    (hwf.min_mem (X \ (omegaPrefixList hwf X hInf n : Set m)) (hInf _)).2
  have hseq_not_prev : ∀ i j, i < j → seq j ≠ seq i := by
    intro i j hij heq
    exact hseq_not_mem_prev j ((mem_omegaPrefixList_iff hwf X hInf j (seq j)).mpr ⟨i, hij, heq.symm⟩)
  have hseq_not_lt : ∀ n y, y ∈ X → (∀ i < n, y ≠ seq i) → ¬ r y (seq n) := by
    intro n y hyX hne
    have hy_mem : y ∈ X \ (omegaPrefixList hwf X hInf n : Set m) := by
      refine ⟨hyX, fun h => ?_⟩
      rcases (mem_omegaPrefixList_iff hwf X hInf n y).mp h with ⟨i, hi, rfl⟩
      exact hne i hi rfl
    exact hwf.not_lt_min (X \ (omegaPrefixList hwf X hInf n : Set m)) hy_mem
  have hseq_lt_of_lt : ∀ i j, i < j → r (seq i) (seq j) := by
    intro i j hij
    have hnot : ¬ r (seq j) (seq i) := hseq_not_lt i (seq j) (hseq_mem j) fun k hki =>
      hseq_not_prev k j (hki.trans hij)
    rcases trichotomous (r := r) (seq i) (seq j) with hlt | heq | hgt
    · exact hlt
    · exact (hseq_not_prev i j hij heq.symm).elim
    · exact (hnot hgt).elim
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hseq_not_prev i j hlt hij.symm).elim
    · exact heq
    · exact (hseq_not_prev j i hgt hij).elim
  let a : Set m := Set.range seq
  have ha_sub : a ⊆ X := by rintro _ ⟨n, rfl⟩; exact hseq_mem n
  have ha_cnt : a.Countable := Set.countable_range seq
  have ha_inf : a.Infinite := Set.infinite_range_of_injective hseq_inj
  have ha_card : #a = ℵ₀ := by
    have e : ULift.{u} ℕ ≃ a :=
      Equiv.ofBijective (fun k => ⟨seq k.down, ⟨k.down, rfl⟩⟩)
        ⟨fun _ _ h => ULift.ext (hseq_inj (congrArg Subtype.val h)),
         fun ⟨_, n, hn⟩ => ⟨ULift.up n, Subtype.ext hn⟩⟩
    rw [← Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hdiff_card : #(X \ a : Set m) = #X := by
    have hsplit : #(X \ a : Set m) + #a = #X := by
      have hunion : (X \ a) ∪ a = X := Set.sdiff_union_of_subset ha_sub
      have hdisj : Disjoint (X \ a) a := Set.disjoint_sdiff_left
      rw [← Cardinal.mk_union_of_disjoint hdisj, hunion]
    have hdiff_gt : ℵ₀ < #(X \ a : Set m) := by
      by_contra hle
      push Not at hle
      have hsum : #(X \ a : Set m) + #a ≤ ℵ₀ := by
        rw [ha_card]; exact Cardinal.add_le_of_le le_rfl hle le_rfl
      rw [hsplit] at hsum
      exact not_lt_of_ge hsum hX
    have hle : #a ≤ #(X \ a : Set m) := by rw [ha_card]; exact hdiff_gt.le
    rw [← hsplit, Cardinal.add_eq_left hdiff_gt.le hle]
  have hfin_pred : ∀ x ∈ a, Set.Finite { y ∈ a | r y x } := by
    rintro _ ⟨n, rfl⟩
    have hsub : { y ∈ a | r y (seq n) } ⊆ (omegaPrefixList hwf X hInf n : Set m) := by
      rintro y ⟨⟨k, rfl⟩, hyx⟩
      rw [Finset.mem_coe, mem_omegaPrefixList_iff]
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · exact ⟨k, hlt, rfl⟩
      · exact (irrefl_of r (seq k) hyx).elim
      · exact (irrefl_of r (seq n) (trans_of r (hseq_lt_of_lt n k hgt) hyx)).elim
    exact (omegaPrefixList hwf X hInf n).finite_toSet.subset hsub
  have hlt_tail : ∀ x ∈ a, ∀ y ∈ X \ a, r x y := by
    rintro _ ⟨n, rfl⟩ y ⟨hyX, hya⟩
    have hne : ∀ i, y ≠ seq i := fun i heq => hya ⟨i, heq.symm⟩
    have hnot : ¬ r y (seq n) := hseq_not_lt n y hyX fun i _ => hne i
    rcases trichotomous (r := r) (seq n) y with hlt | heq | hgt
    · exact hlt
    · exact (hne n heq.symm).elim
    · exact (hnot hgt).elim
  exact ⟨a, ha_sub, ha_cnt, ha_inf, hdiff_card, hfin_pred, hlt_tail⟩

/-- Exact ZFC equivalence between `Erdos598Statement` (all countable subsets) and
`Erdos598CountablyInfinite` (countably infinite subsets). -/
theorem erdos598_iff_countablyInfinite :
    Erdos598Statement.{u} ↔ Erdos598CountablyInfinite.{u} := by
  constructor
  · intro h m hm
    obtain ⟨c, hc⟩ := h m
    let r : m → m → Prop := WellOrderingRel
    refine ⟨fun s => c ⟨tailOf r s.1, tailOf_countable s.2.1⟩, fun X hX => ?_⟩
    have hX_gt : ℵ₀ < #X := hX ▸ aleph0_lt_kappa598
    obtain ⟨a, ha_sub, ha_cnt, ha_inf, hdiff_card, hfin_pred, hlt_tail⟩ :=
      exists_omega_prefix r hX_gt
    have hX' : #(X \ a : Set m) = kappa598.{u} := hdiff_card.trans hX
    have hsurj := hc (X \ a) hX'
    apply Set.eq_univ_of_forall
    intro γ
    have hmem : γ ∈ c '' { s : { sub : Set m // sub.Countable } | s.1 ⊆ X \ a } := by
      rw [hsurj]; trivial
    rcases hmem with ⟨⟨b, hb_cnt⟩, hb_sub, rfl⟩
    let s : Set m := a ∪ b
    have hs_cnt : s.Countable := ha_cnt.union hb_cnt
    have hs_inf : s.Infinite := ha_inf.mono Set.subset_union_left
    have hs_sub : s ⊆ X := Set.union_subset ha_sub (hb_sub.trans Set.sdiff_subset)
    have htail : tailOf r s = b := by
      ext x
      simp only [tailOf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx_ab, hinf⟩
        rcases hx_ab with hxa | hxb
        · exfalso
          have hsub_pred : { y ∈ s | r y x } ⊆ { y ∈ a | r y x } := by
            rintro y ⟨hy_ab, hyx⟩
            rcases hy_ab with hya | hyb
            · exact ⟨hya, hyx⟩
            · exact (irrefl_of r x (trans_of r (hlt_tail x hxa y (hb_sub hyb)) hyx)).elim
          exact hinf ((hfin_pred x hxa).subset hsub_pred)
        · exact hxb
      · intro hxb
        refine ⟨Or.inr hxb, ha_inf.mono fun y hya => ⟨Or.inl hya, hlt_tail y hya x (hb_sub hxb)⟩⟩
    refine ⟨⟨s, hs_cnt, hs_inf⟩, hs_sub, ?_⟩
    dsimp only
    congr 1
    exact Subtype.ext htail
  · intro h m hm
    obtain ⟨c, hc⟩ := h m
    let c₀ : (kappa598.{u}).out := Classical.choice nonempty_kappa598_out
    let c' : { s : Set m // s.Countable } → (kappa598.{u}).out := fun s =>
      if hinf : s.1.Infinite then c ⟨s.1, s.2, hinf⟩ else c₀
    refine ⟨c', fun X hX => ?_⟩
    apply Set.eq_univ_of_forall
    intro γ
    have hmem : γ ∈ c '' { s : { sub : Set m // sub.Countable ∧ sub.Infinite } | s.1 ⊆ X } := by
      rw [hc X hX]; trivial
    rcases hmem with ⟨⟨s, hs_cnt, hs_inf⟩, hs_sub, rfl⟩
    refine ⟨⟨s, hs_cnt⟩, hs_sub, ?_⟩
    simp [c', hs_inf]

/-! ### 4. Equivalence with Cardinal Square-Bracket Partition Notation -/

/-- Exact equivalence between `Erdos598Statement` and the cardinal negative square-bracket
partition relation `∀ θ ≥ ℵ₀, θ ↛ [κ]^{≤ω}_κ` with `κ = (2 ^ ℵ₀)⁺`. -/
theorem erdos598_iff_not_squareBracket :
    Erdos598Statement.{u} ↔
      ∀ θ : Cardinal.{u}, ℵ₀ ≤ θ → ¬ CountableSquareBracket.{u} θ kappa598.{u} kappa598.{u} := by
  constructor
  · intro h θ hθ hSB
    have : Infinite θ.out := Cardinal.infinite_iff.mpr (by simpa using hθ)
    obtain ⟨c, hc⟩ := h θ.out
    obtain ⟨X, hX, hne⟩ := hSB θ.out (Cardinal.mk_out θ) (kappa598.{u}).out (Cardinal.mk_out _) c
    exact hne (hc X hX)
  · intro h m hm
    have hθ : ℵ₀ ≤ #m := Cardinal.infinite_iff.mp hm
    have hnotSB := h #m hθ
    unfold CountableSquareBracket at hnotSB
    push Not at hnotSB
    obtain ⟨α, hα, γ, hγ, c, hc⟩ := hnotSB
    obtain ⟨eα⟩ := Cardinal.eq.mp hα.symm
    obtain ⟨eγ⟩ := Cardinal.eq.mp (hγ.trans (Cardinal.mk_out kappa598.{u}).symm)
    let c' : { s : Set m // s.Countable } → (kappa598.{u}).out :=
      fun s => eγ (c ⟨eα '' s.1, s.2.image eα⟩)
    refine ⟨c', fun X hX => ?_⟩
    have hX' : #(eα '' X : Set α) = kappa598.{u} := by
      rw [Cardinal.mk_image_eq eα.injective]; exact hX
    have hsurj := hc (eα '' X) hX'
    apply Set.eq_univ_of_forall
    intro col
    have hmem : eγ.symm col ∈ c '' { s : { sub : Set α // sub.Countable } | s.1 ⊆ eα '' X } := by
      rw [hsurj]; trivial
    rcases hmem with ⟨⟨t, ht_cnt⟩, ht_sub, hct⟩
    let s : Set m := eα.symm '' t
    have hs_cnt : s.Countable := ht_cnt.image eα.symm
    have hs_sub : s ⊆ X := by
      rintro x ⟨y, hyt, rfl⟩
      rcases ht_sub hyt with ⟨z, hzX, hzy⟩
      simpa [← hzy] using hzX
    have himg : eα '' s = t := by
      ext y; simp [s]
    refine ⟨⟨s, hs_cnt⟩, hs_sub, ?_⟩
    dsimp only [c']
    have : (⟨eα '' s, hs_cnt.image eα⟩ : { s : Set α // s.Countable }) = ⟨t, ht_cnt⟩ :=
      Subtype.ext himg
    rw [this, hct, Equiv.apply_symm_apply]

end Erdos598
