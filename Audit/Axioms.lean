module

public import Solution.Erdos1085
public import Solution.Erdos891
public import Solution.Erdos831

/-!
# Axiom Verification Audit

Prints the exact axiom dependencies of all three proved theorems. Every theorem must depend
solely on subsets of `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Erdos1085.erdos_1085.variants.upper_d4_erdos
#print axioms Erdos891.erdos_891.variants.weisenberg
#print axioms Erdos831.erdos_831.variants.szekeres
