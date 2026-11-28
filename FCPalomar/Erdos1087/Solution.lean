/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Chucheng Xiang.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FCPalomar.Erdos1087.Lower
public import FCPalomar.Erdos1087.Upper
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Tactic.FinCases

/-!
# Erdős–Purdy lower and upper bounds for Erdős Problem 1087

Combines `Erdos1087Proof.degQuadCount_lower_bound` and `Erdos1087Proof.degQuadCount_upper_bound`
with the isometric coordinate identification `ℝ² ≃ ℝ × ℝ` to prove both
`Erdos1087.erdos_1087.variants.lower` and `Erdos1087.erdos_1087.variants.upper`.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section MetricDefs

open scoped Finset

variable {X : Type*} [MetricSpace X]

/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/--
Given a finite set of points in a metric space, we define the number of distinct distances
between pairs of points.
-/
noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(distanceSet points)

end MetricDefs

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos1087

/-- A finite set of points has a repeated distance if two of its pairs of points are the same
distance apart, that is, if it determines fewer distinct distances than it has pairs. -/
def HasRepeatedDistance (S : Finset ℝ²) : Prop :=
  distinctDistances S < S.card.choose 2

open scoped Classical in
/-- The number of degenerate four-element subsets of `P`, that is, those in which two of the six
pairwise distances are equal. -/
noncomputable def degenerateCount (P : Finset ℝ²) : ℕ :=
  ((P.powersetCard 4).filter HasRepeatedDistance).card

/-- $f(n)$: the maximum, over all sets of $n$ points in the plane, of the number of degenerate
four-element subsets. The set of values is nonempty and bounded by $\binom{n}{4}$, so `sSup` is
a true maximum. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ degenerateCount P = m}

end Erdos1087

namespace Erdos1087Bridge

open Finset Erdos1087 Erdos1087Proof
open scoped EuclideanGeometry Classical

def euclid2EquivProd : ℝ² ≃ ℝ × ℝ where
  toFun x := (x.ofLp 0, x.ofLp 1)
  invFun p := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2)
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext <;> simp

lemma dist_eq_sqrt_distSq (x y : ℝ²) :
    dist x y = Real.sqrt (distSq1087 (euclid2EquivProd x) (euclid2EquivProd y)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Real.dist_eq, sq_abs, euclid2EquivProd, Equiv.coe_fn_mk, distSq1087]

lemma distinctDistances_eq (S : Finset ℝ²) :
    distinctDistances S =
      ((S.map euclid2EquivProd.toEmbedding).offDiag.image
        (fun pair ↦ distSq1087 pair.1 pair.2)).card := by
  let Q := S.map euclid2EquivProd.toEmbedding
  let Dsq := Q.offDiag.image (fun pair ↦ distSq1087 pair.1 pair.2)
  have himg : distanceSet S = Dsq.image Real.sqrt := by
    ext d
    simp only [distanceSet, Dsq, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Finset.mem_offDiag] at hxy
      refine ⟨distSq1087 (euclid2EquivProd x) (euclid2EquivProd y), ?_,
        (dist_eq_sqrt_distSq x y).symm⟩
      refine ⟨(euclid2EquivProd x, euclid2EquivProd y), ?_, rfl⟩
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_map_of_mem _ hxy.1, Finset.mem_map_of_mem _ hxy.2.1,
        fun h ↦ hxy.2.2 (euclid2EquivProd.injective h)⟩
    · rintro ⟨r, ⟨⟨px, py⟩, hp, rfl⟩, rfl⟩
      rw [Finset.mem_offDiag] at hp
      rcases Finset.mem_map.mp hp.1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hp.2.1 with ⟨y, hy, rfl⟩
      refine ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, fun h ↦ hp.2.2 ?_⟩,
        dist_eq_sqrt_distSq x y⟩
      exact congrArg euclid2EquivProd.toEmbedding h
  unfold distinctDistances
  rw [himg, card_image_of_injOn]
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_image] at hr₁ hr₂
  rcases hr₁ with ⟨⟨p₁, q₁⟩, _, rfl⟩
  rcases hr₂ with ⟨⟨p₂, q₂⟩, _, rfl⟩
  exact (Real.sqrt_inj (distSq1087_nonneg p₁ q₁) (distSq1087_nonneg p₂ q₂)).mp heq

lemma hasRepeatedDistance_iff (S : Finset ℝ²) :
    HasRepeatedDistance S ↔ hasRepeatedDistSq (S.map euclid2EquivProd.toEmbedding) := by
  unfold HasRepeatedDistance hasRepeatedDistSq
  rw [distinctDistances_eq, card_map]

lemma degenerateCount_eq_degQuadCount (P : Finset ℝ²) :
    degenerateCount P = degQuadCount (P.map euclid2EquivProd.toEmbedding) := by
  unfold degenerateCount degQuadCount
  rw [powersetCard_map]
  refine card_bij (fun S _ ↦ S.map euclid2EquivProd.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [mem_filter] at hS ⊢
    refine ⟨mem_map_of_mem _ hS.1, (hasRepeatedDistance_iff S).mp hS.2⟩
  · intro S₁ _ S₂ _ h
    exact map_injective euclid2EquivProd.toEmbedding h
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_map] at hT
    rcases hT with ⟨⟨S, hSpow, rfl⟩, hTrep⟩
    exact ⟨S, mem_filter.mpr ⟨hSpow, (hasRepeatedDistance_iff S).mpr hTrep⟩, rfl⟩

lemma degenerateCount_le_choose (P : Finset ℝ²) : degenerateCount P ≤ P.card.choose 4 := by
  unfold degenerateCount
  exact (card_filter_le _ _).trans (card_powersetCard 4 P).le

lemma bddAbove_f_set (n : ℕ) :
    BddAbove {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ degenerateCount P = m} := by
  refine ⟨n.choose 4, ?_⟩
  rintro m ⟨P, hP, rfl⟩
  exact hP ▸ degenerateCount_le_choose P

lemma f_le_upper (n : ℕ) : (f n : ℝ) ≤ (7 / 4 : ℝ) * (n : ℝ) ^ (7 / 2 : ℝ) := by
  let Sset := {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ degenerateCount P = m}
  by_cases hne : Sset.Nonempty
  · have hsup_le : f n ≤ Nat.floor ((7 / 4 : ℝ) * (n : ℝ) ^ (7 / 2 : ℝ)) := by
      unfold f
      refine csSup_le hne ?_
      rintro m ⟨P, hP, rfl⟩
      refine Nat.le_floor ?_
      rw [degenerateCount_eq_degQuadCount P, ← hP, ← card_map euclid2EquivProd.toEmbedding]
      exact degQuadCount_upper_bound (P.map euclid2EquivProd.toEmbedding)
    calc
      (f n : ℝ) ≤ (Nat.floor ((7 / 4 : ℝ) * (n : ℝ) ^ (7 / 2 : ℝ)) : ℝ) := by exact_mod_cast hsup_le
      _ ≤ (7 / 4 : ℝ) * (n : ℝ) ^ (7 / 2 : ℝ) := Nat.floor_le (by positivity)
  · have hemp : Sset = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hf0 : f n = 0 := by unfold f; change sSup Sset = 0; rw [hemp]; simp
    rw [hf0, Nat.cast_zero]
    positivity

lemma f_ge_lower {n : ℕ} (hn : 1024 ^ 2 ≤ n) :
    (n : ℝ) ^ 3 * Real.log n ≤ (12 * (2 : ℝ) ^ 45 * Real.log 4) * (f n : ℝ) := by
  obtain ⟨Q, hQcard, hQlb⟩ := degQuadCount_lower_bound hn
  let P : Finset ℝ² := Q.map euclid2EquivProd.symm.toEmbedding
  have hPcard : P.card = n := by rw [card_map, hQcard]
  have hQP : P.map euclid2EquivProd.toEmbedding = Q := by
    ext q
    simp [P]
  have hdeg : degenerateCount P = degQuadCount Q := by
    rw [degenerateCount_eq_degQuadCount P, hQP]
  have hle_f : degQuadCount Q ≤ f n := by
    rw [← hdeg]
    exact le_csSup (bddAbove_f_set n) ⟨P, hPcard, rfl⟩
  have hle_f_r : (degQuadCount Q : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hle_f
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact hQlb.trans (mul_le_mul_of_nonneg_left hle_f_r (by positivity))

end Erdos1087Bridge

namespace Erdos1087

theorem erdos_1087.variants.lower :
    (fun n : ℕ ↦ (n : ℝ) ^ 3 * Real.log n) =O[atTop] fun n : ℕ ↦ (f n : ℝ) := by
  refine IsBigO.of_bound (12 * (2 : ℝ) ^ 45 * Real.log 4) ?_
  rw [eventually_atTop]
  refine ⟨1024 ^ 2, fun n hn ↦ ?_⟩
  have hlb := Erdos1087Bridge.f_ge_lower hn
  have hnn1 : 0 ≤ (n : ℝ) ^ 3 * Real.log n :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg n)
  have hnn2 : 0 ≤ (f n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  exact hlb

theorem erdos_1087.variants.upper :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (7 / 2 : ℝ) := by
  refine IsBigO.of_bound (7 / 4 : ℝ) ?_
  rw [eventually_atTop]
  refine ⟨1, fun n _ ↦ ?_⟩
  have hub := Erdos1087Bridge.f_le_upper n
  have hnn1 : 0 ≤ (f n : ℝ) := Nat.cast_nonneg _
  have hnn2 : 0 ≤ (n : ℝ) ^ (7 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  exact hub

end Erdos1087
