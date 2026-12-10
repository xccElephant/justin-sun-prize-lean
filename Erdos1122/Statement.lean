/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.OrderClosed

/-!
# Problem Statement and Core Definitions for Erdős Problem #1122

Defines natural density (`Set.partialDensity`, `Set.HasDensity`) matching the
standard formulation of Erdős Problem #1122, together with the core arithmetic
and averaging definitions used across the proof.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Set

/-- Partial density of `S` relative to `A` below `b`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Natural density `α` of `S` relative to `A`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos1122

noncomputable section

/-- An arithmetic function `f : ℕ → ℝ` is additive if `f (a * b) = f a + f b`
for all coprime positive integers `a, b`. -/
def IsAdditive (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a + f b

/-- An arithmetic function `z : ℕ → ℝ` is strongly additive if `z n = ∑ p ∈ n.primeFactors, z p`
for every positive integer `n`. -/
def IsStronglyAdditive (z : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → z n = ∑ p ∈ n.primeFactors, z p

theorem IsAdditive.map_one {f : ℕ → ℝ} (hf : IsAdditive f) : f 1 = 0 := by
  have h := hf 1 1 Nat.one_pos Nat.one_pos (Nat.coprime_one_left 1)
  simp only [mul_one] at h
  linarith

theorem IsStronglyAdditive.isAdditive {z : ℕ → ℝ} (hz : IsStronglyAdditive z) :
    IsAdditive z := by
  intro a b ha hb hcop
  rw [hz (a * b) (Nat.mul_pos ha hb), hz a ha, hz b hb,
    Nat.primeFactors_mul ha.ne' hb.ne',
    Finset.sum_union hcop.disjoint_primeFactors]

/-- Number of descents `f (n + 1) < f n` in `1 ≤ n ≤ ⌊X⌋₊`. -/
def decreaseCount (f : ℕ → ℝ) (X : ℝ) : ℕ :=
  open scoped Classical in
  #{n ∈ Ioc 0 ⌊X⌋₊ | f (n + 1) < f n}

/-- Uniform mean over `1 ≤ n ≤ ⌊X⌋₊`, normalized by `X`. -/
def initialMean (g : ℕ → ℝ) (X : ℝ) : ℝ :=
  (∑ n ∈ Ioc 0 ⌊X⌋₊, g n) / X

/-- Prime-reciprocal mean `∑_{p ≤ X} z(p) / p`. -/
def primeCenter (z : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, z p / (p : ℝ)

/-- Prime-reciprocal `j`-th moment `∑_{p ≤ X} |z(p)|^j / p`. -/
def primeMoment (z : ℕ → ℝ) (X : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, |z p| ^ j / (p : ℝ)

/-- Backward short-interval average `(1 / H) ∑_{j=0}^{H-1} g (n - j)`. -/
def backwardWindowAverage (H : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range H, g (n - j)) / (H : ℝ)

/-- Truncated prime-reciprocal summability condition of Erdős (1946). -/
def TruncatedPrimeSummable (f : ℕ → ℝ) (c : ℝ) : Prop :=
  Summable (fun p : {p : ℕ // p.Prime} =>
    min ((f p.val - c * log p.val) ^ 2) 1 / (p.val : ℝ))

/-- Clipping function `ϕ_K(t) = max (-K) (min t K)`. -/
def clip (K t : ℝ) : ℝ :=
  max (-K) (min t K)

private lemma ncard_Iio_nat (N : ℕ) : (Set.Iio N).ncard = N := by
  have h : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
    ext k
    simp [Set.mem_Iio]
  rw [h, Set.ncard_coe_finset, Finset.card_range]

/-- Equivalence between `Set.HasDensity 0` for the descent set and
`decreaseCount f X / X → 0` as `X → ∞`. -/
theorem decreaseCount_tendsto_zero_of_hasDensity (f : ℕ → ℝ)
    (h : {n : ℕ | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0) :
    Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0) := by
  classical
  have hN : Tendsto (fun N : ℕ =>
      ((#{n ∈ Ioc 0 N | f (n + 1) < f n} : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h' := h.comp (tendsto_add_atTop_nat 1)
    refine h'.congr fun N => ?_
    simp only [Function.comp_apply, Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have hden : (Set.Iio (N + 1)).ncard = N + 1 := ncard_Iio_nat (N + 1)
    have hset : ({n : ℕ | 1 ≤ n ∧ f (n + 1) < f n} ∩ Set.Iio (N + 1)) =
        (((Ioc 0 N).filter (fun n => f (n + 1) < f n) : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, by omega⟩, h2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h3⟩, by omega⟩⟩
    rw [hden, hset, Set.ncard_coe_finset]
  have hN' : Tendsto (fun N : ℕ =>
      ((#{n ∈ Ioc 0 N | f (n + 1) < f n} : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hNpos
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      push_cast
      field_simp
    have hmul := hN.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hNpos
    have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hcomp : Tendsto (fun X : ℝ =>
      ((#{n ∈ Ioc 0 ⌊X⌋₊ | f (n + 1) < f n} : ℕ) : ℝ) / (⌊X⌋₊ : ℝ)) atTop (𝓝 0) :=
    hN'.comp tendsto_nat_floor_atTop
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    unfold decreaseCount
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hfl : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by
      exact_mod_cast (Nat.one_le_floor_iff X).2 hX
    unfold decreaseCount
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hfl (Nat.floor_le (by linarith))

/-- Equivalence in the reverse direction: `decreaseCount f X / X → 0` implies
`{n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0`. -/
theorem hasDensity_zero_of_decreaseCount_tendsto_zero (f : ℕ → ℝ)
    (h : Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0)) :
    {n : ℕ | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 := by
  classical
  have hnat : Tendsto (fun N : ℕ => (decreaseCount f (N : ℝ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    h.comp tendsto_natCast_atTop_atTop
  have hshift := hnat.comp (tendsto_sub_atTop_nat 1)
  have hmul : Tendsto (fun N : ℕ =>
      ((decreaseCount f ((N - 1 : ℕ) : ℝ) : ℝ) / ((N - 1 : ℕ) : ℝ)) *
        (((N - 1 : ℕ) : ℝ) / (N : ℝ))) atTop (𝓝 (0 * 1)) := by
    refine hshift.mul ?_
    have h1 : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hN, Nat.cast_one]
    field_simp
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hden : (Set.Iio N).ncard = N := ncard_Iio_nat N
  have hnum : ({n : ℕ | 1 ≤ n ∧ f (n + 1) < f n} ∩ Set.Iio N).ncard =
      decreaseCount f ((N - 1 : ℕ) : ℝ) := by
    unfold decreaseCount
    rw [Nat.floor_natCast]
    have hset : ({n : ℕ | 1 ≤ n ∧ f (n + 1) < f n} ∩ Set.Iio N) =
        (((Ioc 0 (N - 1)).filter (fun n => f (n + 1) < f n) : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, by omega⟩, h2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h3⟩, by omega⟩⟩
    rw [hset, Set.ncard_coe_finset]
  rw [hden, hnum]
  have hsubne : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N - 1 ≠ 0)
  field_simp

end

end Erdos1122
