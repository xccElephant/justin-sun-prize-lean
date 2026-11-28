import JspBounties.Erdos939

namespace Paper939

theorem paper_noncube_triples :
    {(a, b, c) : ℕ × ℕ × ℕ |
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      (∀ k : ℕ, a ≠ k ^ 3) ∧ (∀ k : ℕ, b ≠ k ^ 3) ∧ (∀ k : ℕ, c ≠ k ^ 3) ∧
      a + b = c}.Infinite := Erdos939.erdos_939.variants.triples_non_cube

#check paper_noncube_triples
#check Erdos939.erdos_939.variants.triples
#print axioms paper_noncube_triples
end Paper939
