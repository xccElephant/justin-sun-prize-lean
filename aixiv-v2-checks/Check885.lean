import JspBounties.Erdos885

namespace Paper885

theorem paper_two_numbers (k : ℕ) :
    ∃ (N M : ℕ) (D : Finset ℕ), 0 < N ∧ N < M ∧ D.card = k ∧
      ∀ d ∈ D, 0 < d ∧ d ∈ Erdos885.factorDifferenceSet N ∩
        Erdos885.factorDifferenceSet M :=
  Erdos885.TwoNumbers.literal_two_number_witnesses k

#check paper_two_numbers
#check Erdos885.TwoNumbers.literal_two_numbers
#print axioms paper_two_numbers
end Paper885
