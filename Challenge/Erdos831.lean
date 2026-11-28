module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Erdős Problem 831 — Szekeres's Orthocenter Uniqueness Variant

This challenge module states the exact `erdos_831.variants.szekeres` theorem from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/831.lean`),
inlining `NonTrilinear`, `NoFourConcyclic`, `InGeneralPosition`, `IsRightAngled`, and
`circleRadii` directly on top of Mathlib.

*References:*
- [erdosproblems.com/831](https://www.erdosproblems.com/831)
- P. Erdős, *Some problems on elementary geometry*, Austral. Math. Soc. Gaz. (1975), 2–3.
-/

@[expose] public section

open EuclideanGeometry Real

namespace Erdos831

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A ternary relation `r` holds triplewise on `s` if `r x y z` holds for all pairwise distinct
`x, y, z ∈ s`. -/
def Triplewise (s : Set Plane) (r : Plane → Plane → Plane → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

/-- No three distinct points of `A` are collinear. -/
def NonTrilinear (A : Set Plane) : Prop :=
  Triplewise A (fun x y z ↦ ¬ Collinear ℝ ({x, y, z} : Set Plane))

/-- No four distinct points of `X` lie on a common circle. -/
def NoFourConcyclic (X : Set Plane) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬ Cospherical T

/-- Planar general position: no three collinear and no four concyclic. -/
def InGeneralPosition (X : Set Plane) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

/-- `a, b, c` form a right-angled triangle: one of the three unoriented angles equals `π / 2`. -/
def IsRightAngled (a b c : Plane) : Prop :=
  ∠ b a c = π / 2 ∨ ∠ a b c = π / 2 ∨ ∠ b c a = π / 2

/-- The set of radii of circles passing through at least three points of `P`. -/
def circleRadii (P : Set Plane) : Set ℝ :=
  (fun s : Sphere Plane ↦ s.radius) '' {s : Sphere Plane | 3 ≤ {p ∈ P | p ∈ s}.ncard}

/--
Szekeres's theorem (`erdos_831.variants.szekeres`): for any non-collinear, non-right-angled
triple `x₁, x₂, x₃` in `ℝ²`, there is a unique fourth point `x₄ ∉ {x₁, x₂, x₃}` such that
`{x₁, x₂, x₃, x₄}` is in general position and all four circumcircles determined by its triples
have the same radius (namely, `x₄` is the orthocenter of triangle `x₁x₂x₃`).
-/
theorem erdos_831.variants.szekeres (x₁ x₂ x₃ : Plane)
    (hcol : ¬ Collinear ℝ ({x₁, x₂, x₃} : Set Plane)) (hright : ¬ IsRightAngled x₁ x₂ x₃) :
    ∃! x₄ : Plane, x₄ ∉ ({x₁, x₂, x₃} : Set Plane) ∧
      InGeneralPosition ({x₁, x₂, x₃, x₄} : Set Plane) ∧
      (circleRadii ({x₁, x₂, x₃, x₄} : Set Plane)).ncard = 1 := by
  sorry

end Erdos831
