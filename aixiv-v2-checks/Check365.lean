import JspBounties.Erdos365

namespace Paper365

theorem paper_infinite_pairs :
    {n : ℕ | 0 < n ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧
      ¬ IsSquare n ∧ ¬ IsSquare (n + 1)}.Infinite :=
  Erdos365.infinite_nonSquare_consecutive_powerful

theorem paper_golomb :
    Nat.Powerful 12167 ∧ Nat.Powerful 12168 ∧
      ¬ IsSquare (12167 : ℕ) ∧ ¬ IsSquare (12168 : ℕ) := Erdos365.golomb_pair

#check paper_infinite_pairs
#check Erdos365.walkerSeq_properties
#check Erdos365.golombWalkerSeq_properties
#print axioms paper_infinite_pairs
#print axioms paper_golomb
end Paper365
