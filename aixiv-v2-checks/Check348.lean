import JspBounties.Erdos348

open scoped BigOperators

namespace Paper348

def CompleteAfter (a : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  ∀ᶠ x in Filter.atTop, ∃ B : Finset ℕ, Disjoint B s ∧ x = ∑ i ∈ B, a i

lemma agrees (a : ℕ → ℕ) (s : Finset ℕ) :
    CompleteAfter a s ↔ IsAddCompleteNatSeq' (Function.updateFinset a s 0) := by
  simp only [CompleteAfter, IsAddCompleteNatSeq',
    Erdos348.mem_subseqSums'_updateFinset_iff]

theorem paper_classification (m n : ℕ) (hmn : m < n) :
    (∃ a : ℕ → ℕ, Monotone a ∧
      (∀ s : Finset ℕ, s.card = m → CompleteAfter a s) ∧
      (∀ s : Finset ℕ, s.card = n → ¬ CompleteAfter a s)) ↔ m ≤ 1 := by
  simp only [agrees]
  have h := congrArg (fun S : Set (ℕ × ℕ) => (m, n) ∈ S) Erdos348.erdos_348
  simpa [Erdos348.erdos_348.answer, hmn, and_comm, and_left_comm, and_assoc] using h

#check paper_classification
#print axioms paper_classification
end Paper348
