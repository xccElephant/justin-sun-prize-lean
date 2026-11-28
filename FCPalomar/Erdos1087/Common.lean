/-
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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Shared planar squared-distance definitions for Erdős Problem 1087

Provides `distSq1087`, `sym2DistSq1087`, `hasRepeatedDistSq`, and `degQuadCount` on
`Finset (ℝ × ℝ)`, together with the pigeonhole equivalence to repeated unordered edges.
-/

@[expose] public section

namespace Erdos1087Proof

open Finset

def distSq1087 (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

lemma distSq1087_symm (p q : ℝ × ℝ) : distSq1087 p q = distSq1087 q p := by
  dsimp [distSq1087]; ring

lemma distSq1087_nonneg (p q : ℝ × ℝ) : 0 ≤ distSq1087 p q := by
  dsimp [distSq1087]; positivity

lemma distSq1087_eq_zero_iff {p q : ℝ × ℝ} : distSq1087 p q = 0 ↔ p = q := by
  constructor
  · intro h
    dsimp [distSq1087] at h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    ext
    · nlinarith
    · nlinarith
  · rintro rfl
    dsimp [distSq1087]; ring

def sym2DistSq1087 : Sym2 (ℝ × ℝ) → ℝ :=
  Sym2.lift ⟨distSq1087, distSq1087_symm⟩

@[simp]
lemma sym2DistSq1087_mk (p q : ℝ × ℝ) : sym2DistSq1087 s(p, q) = distSq1087 p q := rfl

open scoped Classical in
noncomputable def hasRepeatedDistSq (S : Finset (ℝ × ℝ)) : Prop :=
  (S.offDiag.image (fun pair ↦ distSq1087 pair.1 pair.2)).card < S.card.choose 2

open scoped Classical in
noncomputable def degQuadCount (P : Finset (ℝ × ℝ)) : ℕ :=
  ((P.powersetCard 4).filter hasRepeatedDistSq).card

lemma card_offDiagSym2_1087 {α : Type*} [DecidableEq α] (H : Finset α) :
    (H.sym2.filter (fun e ↦ ¬ e.IsDiag)).card = H.card.choose 2 := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : ((insert a s).sym2.filter (fun e ↦ ¬ e.IsDiag)) =
        (s.sym2.filter (fun e ↦ ¬ e.IsDiag)) ∪ s.image (fun x ↦ s(a, x)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_filter, mem_sym2_iff, Sym2.mem_iff, mem_insert, Sym2.mk_isDiag_iff,
          mem_union, mem_image, Sym2.eq_iff]
        constructor
        · rintro ⟨hmem, hne⟩
          have hx := hmem x (Or.inl rfl)
          have hy := hmem y (Or.inr rfl)
          rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
          · exact False.elim (hne rfl)
          · exact Or.inr ⟨y, hy', Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨x, hx', Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨fun z hz ↦ by rcases hz with rfl | rfl <;> assumption, hne⟩
        · rintro (⟨hs, hne⟩ | ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · exact ⟨fun w hw ↦ Or.inr (hs w hw), hne⟩
          · exact ⟨fun w hw ↦ by rcases hw with rfl | rfl; exact Or.inl rfl; exact Or.inr hz,
              fun h ↦ ha (h ▸ hz)⟩
          · exact ⟨fun w hw ↦ by rcases hw with rfl | rfl; exact Or.inr hz; exact Or.inl rfl,
              fun h ↦ ha (h.symm ▸ hz)⟩
    have hdisj : Disjoint (s.sym2.filter (fun e ↦ ¬ e.IsDiag)) (s.image (fun x ↦ s(a, x))) := by
      rw [disjoint_left]
      intro e he1 he2
      rw [mem_filter, mem_sym2_iff] at he1
      rw [mem_image] at he2
      rcases he2 with ⟨x, _, rfl⟩
      exact ha (he1.1 a (Sym2.mem_mk_left a x))
    have himg : (s.image (fun x ↦ s(a, x))).card = s.card := by
      refine card_image_of_injective s (fun x y hxy ↦ ?_)
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [hsplit, card_union_of_disjoint hdisj, ih, himg, card_insert_of_notMem ha,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

open scoped Classical in
lemma offDiag_image_distSq_eq (S : Finset (ℝ × ℝ)) :
    S.offDiag.image (fun pair ↦ distSq1087 pair.1 pair.2) =
      (S.sym2.filter (fun e ↦ ¬ e.IsDiag)).image sym2DistSq1087 := by
  ext r
  simp only [mem_image, mem_offDiag, mem_filter, mem_sym2_iff]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩
    refine ⟨s(p, q), ⟨?_, ?_⟩, rfl⟩
    · intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · simpa [Sym2.mk_isDiag_iff] using hpq
  · rintro ⟨e, ⟨heS, hdiag⟩, rfl⟩
    induction e using Sym2.ind with
    | _ p q =>
      refine ⟨(p, q), ⟨heS p (Sym2.mem_mk_left p q), heS q (Sym2.mem_mk_right p q), ?_⟩, rfl⟩
      simpa [Sym2.mk_isDiag_iff] using hdiag

open scoped Classical in
lemma exists_eq_sym2DistSq_of_hasRepeatedDistSq {S : Finset (ℝ × ℝ)}
    (h : hasRepeatedDistSq S) :
    ∃ e₁ ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag),
      ∃ e₂ ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag),
        e₁ ≠ e₂ ∧ sym2DistSq1087 e₁ = sym2DistSq1087 e₂ := by
  unfold hasRepeatedDistSq at h
  rw [offDiag_image_distSq_eq, ← card_offDiagSym2_1087 S] at h
  by_contra! hno
  have hinj : Set.InjOn sym2DistSq1087 ↑(S.sym2.filter (fun e ↦ ¬ e.IsDiag)) := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    exact hno e₁ he₁ e₂ he₂ hne heq
  rw [card_image_of_injOn hinj] at h
  exact Nat.lt_irrefl _ h

open scoped Classical in
lemma hasRepeatedDistSq_of_two_edges {S : Finset (ℝ × ℝ)}
    {e₁ e₂ : Sym2 (ℝ × ℝ)}
    (he₁ : e₁ ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag))
    (he₂ : e₂ ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag))
    (hne : e₁ ≠ e₂) (heq : sym2DistSq1087 e₁ = sym2DistSq1087 e₂) :
    hasRepeatedDistSq S := by
  unfold hasRepeatedDistSq
  rw [offDiag_image_distSq_eq, ← card_offDiagSym2_1087 S]
  let T := S.sym2.filter (fun e ↦ ¬ e.IsDiag)
  have hsub : T.image sym2DistSq1087 ⊆ (T.erase e₂).image sym2DistSq1087 := by
    intro r hr
    rw [mem_image] at hr ⊢
    rcases hr with ⟨e, heT, rfl⟩
    by_cases he : e = e₂
    · subst he
      exact ⟨e₁, mem_erase.mpr ⟨hne, he₁⟩, heq⟩
    · exact ⟨e, mem_erase.mpr ⟨he, heT⟩, rfl⟩
  calc
    (T.image sym2DistSq1087).card ≤ ((T.erase e₂).image sym2DistSq1087).card := card_le_card hsub
    _ ≤ (T.erase e₂).card := card_image_le
    _ < T.card := card_erase_lt_of_mem he₂

end Erdos1087Proof
