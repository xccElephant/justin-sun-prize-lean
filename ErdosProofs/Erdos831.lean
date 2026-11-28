module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Proof of Erdős Problem 831 (`variants.szekeres`)

We prove Szekeres's orthocenter uniqueness theorem for non-collinear, non-right-angled planar
triangles `{x₁, x₂, x₃} ⊂ ℝ²`.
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

private noncomputable def mkPlane (x y : ℝ) : Plane :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![x, y]

private lemma mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl

private lemma mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

private lemma plane_ext {a b : Plane} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma sq_add_sq_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hx : x ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)
  have hy : y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y)
  exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩

private lemma eq_of_sq_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have h1 : (x - y) * (x + y) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with hsub | hadd
  · linarith
  · linarith

private lemma plane_dist_sq (a b : Plane) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma plane_inner (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private def det2 (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma collinear_iff_det2_eq_zero (a b c : Plane) :
    Collinear ℝ ({a, b, c} : Set Plane) ↔ det2 a b c = 0 := by
  constructor
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h
    obtain ⟨p₀, v, hv⟩ := h
    obtain ⟨r₁, hr₁⟩ := hv a (by simp)
    obtain ⟨r₂, hr₂⟩ := hv b (by simp)
    obtain ⟨r₃, hr₃⟩ := hv c (by simp)
    have ha0 : a 0 = r₁ * v 0 + p₀ 0 := by rw [hr₁]; simp
    have ha1 : a 1 = r₁ * v 1 + p₀ 1 := by rw [hr₁]; simp
    have hb0 : b 0 = r₂ * v 0 + p₀ 0 := by rw [hr₂]; simp
    have hb1 : b 1 = r₂ * v 1 + p₀ 1 := by rw [hr₂]; simp
    have hc0 : c 0 = r₃ * v 0 + p₀ 0 := by rw [hr₃]; simp
    have hc1 : c 1 = r₃ * v 1 + p₀ 1 := by rw [hr₃]; simp
    unfold det2
    rw [ha0, ha1, hb0, hb1, hc0, hc1]
    ring
  · intro hdet
    by_cases hab : a = b
    · subst hab
      have hset : ({a, a, c} : Set Plane) = {a, c} := by ext x; simp
      rw [hset]
      exact collinear_pair ℝ a c
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hab
          exact plane_ext (by linarith) (by linarith)
        have hdet' : (b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0) := by
          unfold det2 at hdet; linarith
        rcases hne with hx | hy
        · refine ⟨(p 0 - a 0) / (b 0 - a 0), plane_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hx]
            ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hx]
            linarith
        · refine ⟨(p 1 - a 1) / (b 1 - a 1), plane_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hy]
            linarith
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hy]
            ring

private lemma ne_of_not_collinear {a b c : Plane} (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hdet : det2 a b c ≠ 0 := fun hd => h ((collinear_iff_det2_eq_zero a b c).mpr hd)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply hdet; unfold det2; ring
  · rintro rfl; apply hdet; unfold det2; ring
  · rintro rfl; apply hdet; unfold det2; ring

private lemma angle_eq_pi_div_two_of_inner_zero {a b c : Plane}
    (hinner : inner ℝ (b - a) (c - a) = 0) :
    ∠ b a c = π / 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle, hinner,
    zero_div, Real.arccos_zero]

private lemma circumcenter_algebra (u0 u1 v0 v1 : ℝ) (hD : u0 * v1 - u1 * v0 ≠ 0) :
    let D := u0 * v1 - u1 * v0
    let s2 := (u0 ^ 2 + u1 ^ 2) / 2
    let s3 := (v0 ^ 2 + v1 ^ 2) / 2
    let ox := (s2 * v1 - s3 * u1) / D
    let oy := (u0 * s3 - v0 * s2) / D
    (u0 - ox) ^ 2 + (u1 - oy) ^ 2 = ox ^ 2 + oy ^ 2 ∧
    (v0 - ox) ^ 2 + (v1 - oy) ^ 2 = ox ^ 2 + oy ^ 2 := by
  intro D s2 s3 ox oy
  have hox : D * ox = s2 * v1 - s3 * u1 := mul_div_cancel₀ _ hD
  have hoy : D * oy = u0 * s3 - v0 * s2 := mul_div_cancel₀ _ hD
  have hlin1 : u0 * ox + u1 * oy = s2 := by
    apply mul_left_cancel₀ hD
    calc D * (u0 * ox + u1 * oy) = u0 * (D * ox) + u1 * (D * oy) := by ring
      _ = u0 * (s2 * v1 - s3 * u1) + u1 * (u0 * s3 - v0 * s2) := by rw [hox, hoy]
      _ = D * s2 := by dsimp [D]; ring
  have hlin2 : v0 * ox + v1 * oy = s3 := by
    apply mul_left_cancel₀ hD
    calc D * (v0 * ox + v1 * oy) = v0 * (D * ox) + v1 * (D * oy) := by ring
      _ = v0 * (s2 * v1 - s3 * u1) + v1 * (u0 * s3 - v0 * s2) := by rw [hox, hoy]
      _ = D * s3 := by dsimp [D]; ring
  constructor <;> dsimp only [s2, s3] at hlin1 hlin2 <;> linarith

private lemma circumcircle_exists {a b c : Plane}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    ∃ O : Plane, ∃ R : ℝ, 0 < R ∧ dist a O = R ∧ dist b O = R ∧ dist c O = R := by
  have hdet : det2 a b c ≠ 0 := fun hd => hcol ((collinear_iff_det2_eq_zero a b c).mpr hd)
  have ⟨hab, _, _⟩ := ne_of_not_collinear hcol
  let u0 := b 0 - a 0
  let u1 := b 1 - a 1
  let v0 := c 0 - a 0
  let v1 := c 1 - a 1
  let D := u0 * v1 - u1 * v0
  let s2 := (u0 ^ 2 + u1 ^ 2) / 2
  let s3 := (v0 ^ 2 + v1 ^ 2) / 2
  let ox := (s2 * v1 - s3 * u1) / D
  let oy := (u0 * s3 - v0 * s2) / D
  let O := mkPlane (a 0 + ox) (a 1 + oy)
  have ⟨halg1, halg2⟩ := circumcenter_algebra u0 u1 v0 v1 hdet
  have hba_sq : dist b O ^ 2 = dist a O ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    change (b 0 - (a 0 + ox)) ^ 2 + (b 1 - (a 1 + oy)) ^ 2 =
      (a 0 - (a 0 + ox)) ^ 2 + (a 1 - (a 1 + oy)) ^ 2
    have h0 : b 0 - (a 0 + ox) = u0 - ox := by dsimp [u0]; ring
    have h1 : b 1 - (a 1 + oy) = u1 - oy := by dsimp [u1]; ring
    rw [h0, h1]
    linarith
  have hca_sq : dist c O ^ 2 = dist a O ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    change (c 0 - (a 0 + ox)) ^ 2 + (c 1 - (a 1 + oy)) ^ 2 =
      (a 0 - (a 0 + ox)) ^ 2 + (a 1 - (a 1 + oy)) ^ 2
    have h0 : c 0 - (a 0 + ox) = v0 - ox := by dsimp [v0]; ring
    have h1 : c 1 - (a 1 + oy) = v1 - oy := by dsimp [v1]; ring
    rw [h0, h1]
    linarith
  have hba : dist b O = dist a O := eq_of_sq_eq_of_nonneg dist_nonneg dist_nonneg hba_sq
  have hca : dist c O = dist a O := eq_of_sq_eq_of_nonneg dist_nonneg dist_nonneg hca_sq
  have hRpos : 0 < dist a O := by
    by_contra hle
    have h0 : dist a O = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    have haO : a = O := dist_eq_zero.mp h0
    have hbO : b = O := dist_eq_zero.mp (hba.trans h0)
    exact hab (haO.trans hbO.symm)
  exact ⟨O, dist a O, hRpos, rfl, hba, hca⟩

private lemma sphere_unique_of_noncollinear {a b c : Plane}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set Plane))
    {s₁ s₂ : Sphere Plane}
    (ha₁ : a ∈ s₁) (hb₁ : b ∈ s₁) (hc₁ : c ∈ s₁)
    (ha₂ : a ∈ s₂) (hb₂ : b ∈ s₂) (hc₂ : c ∈ s₂) :
    s₁ = s₂ := by
  have hdet : det2 a b c ≠ 0 := fun hd => hcol ((collinear_iff_det2_eq_zero a b c).mpr hd)
  rw [EuclideanGeometry.mem_sphere] at ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  have h1b : dist b s₁.center ^ 2 = dist a s₁.center ^ 2 := by rw [hb₁, ha₁]
  have h1c : dist c s₁.center ^ 2 = dist a s₁.center ^ 2 := by rw [hc₁, ha₁]
  have h2b : dist b s₂.center ^ 2 = dist a s₂.center ^ 2 := by rw [hb₂, ha₂]
  have h2c : dist c s₂.center ^ 2 = dist a s₂.center ^ 2 := by rw [hc₂, ha₂]
  rw [plane_dist_sq, plane_dist_sq] at h1b h1c h2b h2c
  set dx := s₁.center 0 - s₂.center 0
  set dy := s₁.center 1 - s₂.center 1
  have eq1 : (b 0 - a 0) * dx + (b 1 - a 1) * dy = 0 := by linarith
  have eq2 : (c 0 - a 0) * dx + (c 1 - a 1) * dy = 0 := by linarith
  have hdx : det2 a b c * dx = 0 := by
    unfold det2
    linear_combination (c 1 - a 1) * eq1 - (b 1 - a 1) * eq2
  have hdy : det2 a b c * dy = 0 := by
    unfold det2
    linear_combination -(c 0 - a 0) * eq1 + (b 0 - a 0) * eq2
  have hx0 : dx = 0 := (mul_eq_zero.mp hdx).resolve_left hdet
  have hy0 : dy = 0 := (mul_eq_zero.mp hdy).resolve_left hdet
  have hcenter : s₁.center = s₂.center := plane_ext (by linarith) (by linarith)
  have hrad : s₁.radius = s₂.radius := by rw [← ha₁, ← ha₂, hcenter]
  cases s₁; cases s₂
  simp only at hcenter hrad
  subst hcenter; subst hrad; rfl

private lemma orthocenter_norm_sq_identity {v₁ v₂ v₃ : Plane} {R : ℝ}
    (h1 : v₁ 0 ^ 2 + v₁ 1 ^ 2 = R ^ 2)
    (h2 : v₂ 0 ^ 2 + v₂ 1 ^ 2 = R ^ 2)
    (h3 : v₃ 0 ^ 2 + v₃ 1 ^ 2 = R ^ 2) :
    R ^ 2 * (((v₁ 0 + v₂ 0 + v₃ 0) ^ 2 + (v₁ 1 + v₂ 1 + v₃ 1) ^ 2) - R ^ 2) ^ 2 =
      ((v₁ 0 + v₂ 0) ^ 2 + (v₁ 1 + v₂ 1) ^ 2) *
      ((v₂ 0 + v₃ 0) ^ 2 + (v₂ 1 + v₃ 1) ^ 2) *
      ((v₃ 0 + v₁ 0) ^ 2 + (v₃ 1 + v₁ 1) ^ 2) := by
  let z₁ : ℂ := ⟨v₁ 0, v₁ 1⟩
  let z₂ : ℂ := ⟨v₂ 0, v₂ 1⟩
  let z₃ : ℂ := ⟨v₃ 0, v₃ 1⟩
  have hn1 : Complex.normSq z₁ = R ^ 2 := by
    simpa [z₁, Complex.normSq_apply, ← sq] using h1
  have hn2 : Complex.normSq z₂ = R ^ 2 := by
    simpa [z₂, Complex.normSq_apply, ← sq] using h2
  have hn3 : Complex.normSq z₃ = R ^ 2 := by
    simpa [z₃, Complex.normSq_apply, ← sq] using h3
  have hconj1 : z₁ * starRingEnd ℂ z₁ = ((R ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, hn1]
  have hconj2 : z₂ * starRingEnd ℂ z₂ = ((R ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, hn2]
  have hconj3 : z₃ * starRingEnd ℂ z₃ = ((R ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, hn3]
  have halg : z₁ * z₂ * z₃ * (((Complex.normSq (z₁ + z₂ + z₃) - R ^ 2 : ℝ) : ℂ)) =
      ((R ^ 2 : ℝ) : ℂ) * ((z₁ + z₂) * (z₂ + z₃) * (z₃ + z₁)) := by
    have hns : ((Complex.normSq (z₁ + z₂ + z₃) : ℝ) : ℂ) =
        (z₁ + z₂ + z₃) * (starRingEnd ℂ z₁ + starRingEnd ℂ z₂ + starRingEnd ℂ z₃) := by
      rw [← Complex.mul_conj]
      simp [map_add]
    rw [Complex.ofReal_sub, hns]
    linear_combination
      (z₁ + z₂ + z₃) * (z₂ * z₃ * hconj1 + z₁ * z₃ * hconj2 + z₁ * z₂ * hconj3)
  have hnorm := congrArg Complex.normSq halg
  simp only [map_mul, Complex.normSq_ofReal, hn1, hn2, hn3] at hnorm
  have hsum : Complex.normSq (z₁ + z₂ + z₃) =
      (v₁ 0 + v₂ 0 + v₃ 0) ^ 2 + (v₁ 1 + v₂ 1 + v₃ 1) ^ 2 := by
    simp [z₁, z₂, z₃, Complex.normSq_apply, ← sq]
  have h12 : Complex.normSq (z₁ + z₂) = (v₁ 0 + v₂ 0) ^ 2 + (v₁ 1 + v₂ 1) ^ 2 := by
    simp [z₁, z₂, Complex.normSq_apply, ← sq]
  have h23 : Complex.normSq (z₂ + z₃) = (v₂ 0 + v₃ 0) ^ 2 + (v₂ 1 + v₃ 1) ^ 2 := by
    simp [z₂, z₃, Complex.normSq_apply, ← sq]
  have h31 : Complex.normSq (z₃ + z₁) = (v₃ 0 + v₁ 0) ^ 2 + (v₃ 1 + v₁ 1) ^ 2 := by
    simp [z₃, z₁, Complex.normSq_apply, ← sq]
  rw [hsum, h12, h23, h31] at hnorm
  by_cases hR : R = 0
  · subst hR
    have h1' : v₁ 0 ^ 2 + v₁ 1 ^ 2 = 0 := by simpa using h1
    have h2' : v₂ 0 ^ 2 + v₂ 1 ^ 2 = 0 := by simpa using h2
    obtain ⟨hv10, hv11⟩ := sq_add_sq_eq_zero h1'
    obtain ⟨hv20, hv21⟩ := sq_add_sq_eq_zero h2'
    simp [hv10, hv11, hv20, hv21]
  · have hR4 : R ^ 4 ≠ 0 := pow_ne_zero 4 hR
    apply mul_left_cancel₀ hR4
    calc R ^ 4 * (R ^ 2 * ((v₁ 0 + v₂ 0 + v₃ 0) ^ 2 + (v₁ 1 + v₂ 1 + v₃ 1) ^ 2 - R ^ 2) ^ 2)
        = R ^ 2 * R ^ 2 * R ^ 2 *
            (((v₁ 0 + v₂ 0 + v₃ 0) ^ 2 + (v₁ 1 + v₂ 1 + v₃ 1) ^ 2 - R ^ 2) *
             ((v₁ 0 + v₂ 0 + v₃ 0) ^ 2 + (v₁ 1 + v₂ 1 + v₃ 1) ^ 2 - R ^ 2)) := by ring
      _ = R ^ 2 * R ^ 2 *
            (((v₁ 0 + v₂ 0) ^ 2 + (v₁ 1 + v₂ 1) ^ 2) *
             ((v₂ 0 + v₃ 0) ^ 2 + (v₂ 1 + v₃ 1) ^ 2) *
             ((v₃ 0 + v₁ 0) ^ 2 + (v₃ 1 + v₁ 1) ^ 2)) := hnorm
      _ = R ^ 4 * (((v₁ 0 + v₂ 0) ^ 2 + (v₁ 1 + v₂ 1) ^ 2) *
            ((v₂ 0 + v₃ 0) ^ 2 + (v₂ 1 + v₃ 1) ^ 2) *
            ((v₃ 0 + v₁ 0) ^ 2 + (v₃ 1 + v₁ 1) ^ 2)) := by ring

private lemma two_circles_same_radius_centers {a b O C : Plane} {R : ℝ}
    (hab : a ≠ b)
    (haO : dist a O = R) (hbO : dist b O = R)
    (haC : dist a C = R) (hbC : dist b C = R) :
    C = O ∨ C = a + b - O := by
  set u := a - O
  set v := b - O
  set w := C - O
  have hu : u 0 ^ 2 + u 1 ^ 2 = R ^ 2 := by
    have := plane_dist_sq a O; rw [haO] at this; simpa [u] using this.symm
  have hv : v 0 ^ 2 + v 1 ^ 2 = R ^ 2 := by
    have := plane_dist_sq b O; rw [hbO] at this; simpa [v] using this.symm
  have hwu : (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 = R ^ 2 := by
    have := plane_dist_sq a C; rw [haC] at this
    have h0 : a 0 - C 0 = u 0 - w 0 := by simp [u, w]
    have h1 : a 1 - C 1 = u 1 - w 1 := by simp [u, w]
    rw [h0, h1] at this; exact this.symm
  have hwv : (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 = R ^ 2 := by
    have := plane_dist_sq b C; rw [hbC] at this
    have h0 : b 0 - C 0 = v 0 - w 0 := by simp [v, w]
    have h1 : b 1 - C 1 = v 1 - w 1 := by simp [v, w]
    rw [h0, h1] at this; exact this.symm
  have h1 : w 0 ^ 2 + w 1 ^ 2 = 2 * (u 0 * w 0 + u 1 * w 1) := by linarith
  have h2 : w 0 ^ 2 + w 1 ^ 2 = 2 * (v 0 * w 0 + v 1 * w 1) := by linarith
  have horth : (v 0 - u 0) * w 0 + (v 1 - u 1) * w 1 = 0 := by linarith
  have horth_uv : (v 0 - u 0) * (u 0 + v 0) + (v 1 - u 1) * (u 1 + v 1) = 0 := by linarith
  have hduv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := by
    intro h0
    have ⟨h00, h11⟩ := sq_add_sq_eq_zero h0
    apply hab
    exact plane_ext (by simp [u, v] at h00; linarith) (by simp [u, v] at h11; linarith)
  have hdet_w : w 0 * (u 1 + v 1) - w 1 * (u 0 + v 0) = 0 := by
    have hmul : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) *
        (w 0 * (u 1 + v 1) - w 1 * (u 0 + v 0)) = 0 := by
      have eqA : (v 0 - u 0) * (w 0 * (u 1 + v 1) - w 1 * (u 0 + v 0)) = 0 := by
        linear_combination (u 1 + v 1) * horth - w 1 * horth_uv
      have eqB : (v 1 - u 1) * (w 0 * (u 1 + v 1) - w 1 * (u 0 + v 0)) = 0 := by
        linear_combination -(u 0 + v 0) * horth + w 0 * horth_uv
      linear_combination (v 0 - u 0) * eqA + (v 1 - u 1) * eqB
    exact (mul_eq_zero.mp hmul).resolve_left hduv
  have hquad : (w 0 ^ 2 + w 1 ^ 2) - (w 0 * (u 0 + v 0) + w 1 * (u 1 + v 1)) = 0 := by
    linarith
  have hprod : (w 0 ^ 2 + w 1 ^ 2) * ((w 0 - (u 0 + v 0)) ^ 2 + (w 1 - (u 1 + v 1)) ^ 2) = 0 := by
    have hid : (w 0 ^ 2 + w 1 ^ 2) * ((w 0 - (u 0 + v 0)) ^ 2 + (w 1 - (u 1 + v 1)) ^ 2) =
        ((w 0 ^ 2 + w 1 ^ 2) - (w 0 * (u 0 + v 0) + w 1 * (u 1 + v 1))) ^ 2 +
        (w 0 * (u 1 + v 1) - w 1 * (u 0 + v 0)) ^ 2 := by ring
    rw [hid, hquad, hdet_w]
    ring
  rcases mul_eq_zero.mp hprod with hwz | hweq
  · left
    have ⟨hw0, hw1⟩ := sq_add_sq_eq_zero hwz
    exact plane_ext (by simp [w] at hw0; linarith) (by simp [w] at hw1; linarith)
  · right
    have ⟨hw0, hw1⟩ := sq_add_sq_eq_zero hweq
    refine plane_ext ?_ ?_
    · simp only [w, u, v, PiLp.sub_apply, PiLp.add_apply] at hw0 ⊢; linarith
    · simp only [w, u, v, PiLp.sub_apply, PiLp.add_apply] at hw1 ⊢; linarith

private lemma ncard_four_of_distinct {a b c d : Plane}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    ({a, b, c, d} : Set Plane).ncard = 4 := by
  have h1 : ({d} : Set Plane).ncard = 1 := Set.ncard_singleton d
  have h2 : ({c, d} : Set Plane).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp [hdc.symm]) (Set.finite_singleton d), h1]
  have h3 : ({b, c, d} : Set Plane).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hbc, hdb.symm]) (by simp), h2]
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, hda.symm]) (by simp), h3]

private lemma ncard_three_of_distinct {a b c : Plane}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ({a, b, c} : Set Plane).ncard = 3 := by
  have h1 : ({c} : Set Plane).ncard = 1 := Set.ncard_singleton c
  have h2 : ({b, c} : Set Plane).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp [hbc]) (Set.finite_singleton c), h1]
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (by simp), h2]

private lemma subset_four_of_ncard_ge_three {a b c d : Plane} {S : Set Plane}
    (hS : S ⊆ ({a, b, c, d} : Set Plane)) (hcard : 3 ≤ S.ncard) :
    ({a, b, c} : Set Plane) ⊆ S ∨ ({a, b, d} : Set Plane) ⊆ S ∨
    ({a, c, d} : Set Plane) ⊆ S ∨ ({b, c, d} : Set Plane) ⊆ S := by
  by_contra h
  push Not at h
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
  · exact h.1 (by intro x hx; rcases hx with rfl | rfl | rfl <;> assumption)
  · exact h.1 (by intro x hx; rcases hx with rfl | rfl | rfl <;> assumption)
  · exact h.2.1 (by intro x hx; rcases hx with rfl | rfl | rfl <;> assumption)
  · have hsub : S ⊆ {a, b} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    have h2 : ({a, b} : Set Plane).ncard ≤ 2 := (Set.ncard_insert_le a {b}).trans (by simp)
    omega
  · exact h.2.2.1 (by intro x hx; rcases hx with rfl | rfl | rfl <;> assumption)
  · have hsub : S ⊆ {a, c} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    have h2 : ({a, c} : Set Plane).ncard ≤ 2 := (Set.ncard_insert_le a {c}).trans (by simp)
    omega
  · have hsub : S ⊆ {a, d} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    have h2 : ({a, d} : Set Plane).ncard ≤ 2 := (Set.ncard_insert_le a {d}).trans (by simp)
    omega
  · have hsub : S ⊆ {a} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    simp at hle; omega
  · exact h.2.2.2 (by intro x hx; rcases hx with rfl | rfl | rfl <;> assumption)
  · have hsub : S ⊆ {b, c} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    have h2 : ({b, c} : Set Plane).ncard ≤ 2 := (Set.ncard_insert_le b {c}).trans (by simp)
    omega
  · have hsub : S ⊆ {b, d} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    have h2 : ({b, d} : Set Plane).ncard ≤ 2 := (Set.ncard_insert_le b {d}).trans (by simp)
    omega
  · have hsub : S ⊆ {b} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    simp at hle; omega
  · have hsub : S ⊆ {c, d} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    have h2 : ({c, d} : Set Plane).ncard ≤ 2 := (Set.ncard_insert_le c {d}).trans (by simp)
    omega
  · have hsub : S ⊆ {c} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    simp at hle; omega
  · have hsub : S ⊆ {d} := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub (by simp)
    simp at hle; omega
  · have hsub : S ⊆ ∅ := by
      intro x hx; rcases hS hx with rfl | rfl | rfl | rfl <;> simp_all
    have hle := Set.ncard_le_ncard hsub Set.finite_empty
    simp at hle; omega

private lemma mem_circleRadii_of_three {P : Set Plane} {a b c : Plane} {s : Sphere Plane}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s)
    (hPfin : P.Finite) :
    s.radius ∈ circleRadii P := by
  refine ⟨s, ?_, rfl⟩
  change 3 ≤ {p ∈ P | p ∈ s}.ncard
  have hsub : ({a, b, c} : Set Plane) ⊆ {p ∈ P | p ∈ s} := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨haP, has⟩
    · exact ⟨hbP, hbs⟩
    · exact ⟨hcP, hcs⟩
  rw [← ncard_three_of_distinct hab hbc hac]
  exact Set.ncard_le_ncard hsub (hPfin.subset fun _ hx => hx.1)

private lemma not_collinear_orthocenter_side {a b c H : Plane}
    (hab : a ≠ b) (hHa : H ≠ a)
    (hperp : inner ℝ (H - a) (c - b) = 0)
    (hinner_b : inner ℝ (a - b) (c - b) ≠ 0) :
    ¬ Collinear ℝ ({a, b, H} : Set Plane) := by
  intro hc
  have hdet0 : det2 a b H = 0 := (collinear_iff_det2_eq_zero a b H).mp hc
  have hpar : ∃ t : ℝ, H - a = t • (b - a) := by
    have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra h; push Not at h; exact hab (plane_ext (by linarith) (by linarith))
    rcases hne with hx | hy
    · refine ⟨(H 0 - a 0) / (b 0 - a 0), plane_ext ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hx]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        unfold det2 at hdet0; field_simp [hx]; linarith
    · refine ⟨(H 1 - a 1) / (b 1 - a 1), plane_ext ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        unfold det2 at hdet0; field_simp [hy]; linarith
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hy]
  obtain ⟨t, ht⟩ := hpar
  have ht0 : t ≠ 0 := by
    rintro rfl; simp only [zero_smul] at ht; exact hHa (sub_eq_zero.mp ht)
  rw [ht, inner_smul_left] at hperp
  simp only [conj_trivial] at hperp
  have hin : inner ℝ (b - a) (c - b) = 0 := (mul_eq_zero.mp hperp).resolve_left ht0
  apply hinner_b
  have : a - b = -(b - a) := by abel
  rw [this, inner_neg_left, hin, neg_zero]

private lemma nonTrilinear_four {p₁ p₂ p₃ p₄ : Plane}
    (h123 : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set Plane))
    (h124 : ¬ Collinear ℝ ({p₁, p₂, p₄} : Set Plane))
    (h234 : ¬ Collinear ℝ ({p₂, p₃, p₄} : Set Plane))
    (h134 : ¬ Collinear ℝ ({p₁, p₃, p₄} : Set Plane)) :
    NonTrilinear ({p₁, p₂, p₃, p₄} : Set Plane) := by
  intro a ha b hb c hc hab hbc hac hcol
  have hsub : ({a, b, c} : Set Plane) ⊆ {p₁, p₂, p₃, p₄} := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : 3 ≤ ({a, b, c} : Set Plane).ncard := by
    rw [ncard_three_of_distinct hab hbc hac]
  rcases subset_four_of_ncard_ge_three hsub hcard with h | h | h | h
  · exact h123 (hcol.subset h)
  · exact h124 (hcol.subset h)
  · exact h134 (hcol.subset h)
  · exact h234 (hcol.subset h)

private lemma circleRadii_four_eq_singleton {p₁ p₂ p₃ p₄ O O₁₂ O₂₃ O₃₁ : Plane} {R : ℝ}
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃)
    (hcol123 : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set Plane))
    (hcol124 : ¬ Collinear ℝ ({p₁, p₂, p₄} : Set Plane))
    (hcol134 : ¬ Collinear ℝ ({p₁, p₃, p₄} : Set Plane))
    (hcol234 : ¬ Collinear ℝ ({p₂, p₃, p₄} : Set Plane))
    (hO1 : dist p₁ O = R) (hO2 : dist p₂ O = R) (hO3 : dist p₃ O = R)
    (h12_1 : dist p₁ O₁₂ = R) (h12_2 : dist p₂ O₁₂ = R) (h12_4 : dist p₄ O₁₂ = R)
    (h31_1 : dist p₁ O₃₁ = R) (h31_3 : dist p₃ O₃₁ = R) (h31_4 : dist p₄ O₃₁ = R)
    (h23_2 : dist p₂ O₂₃ = R) (h23_3 : dist p₃ O₂₃ = R) (h23_4 : dist p₄ O₂₃ = R) :
    circleRadii ({p₁, p₂, p₃, p₄} : Set Plane) = {R} := by
  ext r
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 3 ≤ {p ∈ ({p₁, p₂, p₃, p₄} : Set Plane) | p ∈ s}.ncard at hs
    rcases subset_four_of_ncard_ge_three (fun _ hx => hx.1) hs with h123 | h124 | h134 | h234
    · have heq := sphere_unique_of_noncollinear hcol123 (s₂ := ⟨O, R⟩)
        (h123 (by simp)).2 (h123 (by simp)).2 (h123 (by simp)).2
        (EuclideanGeometry.mem_sphere.mpr hO1) (EuclideanGeometry.mem_sphere.mpr hO2)
        (EuclideanGeometry.mem_sphere.mpr hO3)
      exact congrArg Sphere.radius heq
    · have heq := sphere_unique_of_noncollinear hcol124 (s₂ := ⟨O₁₂, R⟩)
        (h124 (by simp)).2 (h124 (by simp)).2 (h124 (by simp)).2
        (EuclideanGeometry.mem_sphere.mpr h12_1) (EuclideanGeometry.mem_sphere.mpr h12_2)
        (EuclideanGeometry.mem_sphere.mpr h12_4)
      exact congrArg Sphere.radius heq
    · have heq := sphere_unique_of_noncollinear hcol134 (s₂ := ⟨O₃₁, R⟩)
        (h134 (by simp)).2 (h134 (by simp)).2 (h134 (by simp)).2
        (EuclideanGeometry.mem_sphere.mpr h31_1) (EuclideanGeometry.mem_sphere.mpr h31_3)
        (EuclideanGeometry.mem_sphere.mpr h31_4)
      exact congrArg Sphere.radius heq
    · have heq := sphere_unique_of_noncollinear hcol234 (s₂ := ⟨O₂₃, R⟩)
        (h234 (by simp)).2 (h234 (by simp)).2 (h234 (by simp)).2
        (EuclideanGeometry.mem_sphere.mpr h23_2) (EuclideanGeometry.mem_sphere.mpr h23_3)
        (EuclideanGeometry.mem_sphere.mpr h23_4)
      exact congrArg Sphere.radius heq
  · rintro rfl
    exact mem_circleRadii_of_three (s := ⟨O, r⟩) h12 h23 h13
      (by simp) (by simp) (by simp)
      (EuclideanGeometry.mem_sphere.mpr hO1) (EuclideanGeometry.mem_sphere.mpr hO2)
      (EuclideanGeometry.mem_sphere.mpr hO3) (by simp)

/--
Szekeres's theorem (`erdos_831.variants.szekeres`): for any non-collinear, non-right-angled
triple `x₁, x₂, x₃` in `ℝ²`, there is a unique fourth point `x₄ ∉ {x₁, x₂, x₃}` such that
`{x₁, x₂, x₃, x₄}` is in general position and all four circumcircles determined by its triples
have the same radius.
-/
theorem erdos_831.variants.szekeres (x₁ x₂ x₃ : Plane)
    (hcol : ¬ Collinear ℝ ({x₁, x₂, x₃} : Set Plane)) (hright : ¬ IsRightAngled x₁ x₂ x₃) :
    ∃! x₄ : Plane, x₄ ∉ ({x₁, x₂, x₃} : Set Plane) ∧
      InGeneralPosition ({x₁, x₂, x₃, x₄} : Set Plane) ∧
      (circleRadii ({x₁, x₂, x₃, x₄} : Set Plane)).ncard = 1 := by
  obtain ⟨h12, h23, h13⟩ := ne_of_not_collinear hcol
  obtain ⟨O, R, _, hd1, hd2, hd3⟩ := circumcircle_exists hcol
  let v₁ := x₁ - O
  let v₂ := x₂ - O
  let v₃ := x₃ - O
  have hv1 : v₁ 0 ^ 2 + v₁ 1 ^ 2 = R ^ 2 := by
    have := plane_dist_sq x₁ O; rw [hd1] at this; simpa [v₁] using this.symm
  have hv2 : v₂ 0 ^ 2 + v₂ 1 ^ 2 = R ^ 2 := by
    have := plane_dist_sq x₂ O; rw [hd2] at this; simpa [v₂] using this.symm
  have hv3 : v₃ 0 ^ 2 + v₃ 1 ^ 2 = R ^ 2 := by
    have := plane_dist_sq x₃ O; rw [hd3] at this; simpa [v₃] using this.symm
  have hinner1 : inner ℝ (x₂ - x₁) (x₃ - x₁) ≠ 0 := fun h =>
    hright (Or.inl (angle_eq_pi_div_two_of_inner_zero h))
  have hinner2 : inner ℝ (x₁ - x₂) (x₃ - x₂) ≠ 0 := fun h =>
    hright (Or.inr (Or.inl (angle_eq_pi_div_two_of_inner_zero h)))
  have hinner3 : inner ℝ (x₂ - x₃) (x₁ - x₃) ≠ 0 := fun h =>
    hright (Or.inr (Or.inr (angle_eq_pi_div_two_of_inner_zero h)))
  have hsum12_ne : (v₁ 0 + v₂ 0) ^ 2 + (v₁ 1 + v₂ 1) ^ 2 ≠ 0 := by
    intro h0
    have ⟨s0, s1⟩ := sq_add_sq_eq_zero h0
    apply hinner3
    rw [plane_inner]
    have hx10 : x₁ 0 - x₃ 0 = v₁ 0 - v₃ 0 := by simp [v₁, v₃]
    have hx11 : x₁ 1 - x₃ 1 = v₁ 1 - v₃ 1 := by simp [v₁, v₃]
    have hx20 : x₂ 0 - x₃ 0 = v₂ 0 - v₃ 0 := by simp [v₂, v₃]
    have hx21 : x₂ 1 - x₃ 1 = v₂ 1 - v₃ 1 := by simp [v₂, v₃]
    simp only [PiLp.sub_apply]
    rw [hx10, hx11, hx20, hx21]
    have hv20 : v₂ 0 = -v₁ 0 := by linarith
    have hv21 : v₂ 1 = -v₁ 1 := by linarith
    rw [hv20, hv21]
    linarith
  have hsum23_ne : (v₂ 0 + v₃ 0) ^ 2 + (v₂ 1 + v₃ 1) ^ 2 ≠ 0 := by
    intro h0
    have ⟨s0, s1⟩ := sq_add_sq_eq_zero h0
    apply hinner1
    rw [plane_inner]
    have hx20 : x₂ 0 - x₁ 0 = v₂ 0 - v₁ 0 := by simp [v₂, v₁]
    have hx21 : x₂ 1 - x₁ 1 = v₂ 1 - v₁ 1 := by simp [v₂, v₁]
    have hx30 : x₃ 0 - x₁ 0 = v₃ 0 - v₁ 0 := by simp [v₃, v₁]
    have hx31 : x₃ 1 - x₁ 1 = v₃ 1 - v₁ 1 := by simp [v₃, v₁]
    simp only [PiLp.sub_apply]
    rw [hx20, hx21, hx30, hx31]
    have hv30 : v₃ 0 = -v₂ 0 := by linarith
    have hv31 : v₃ 1 = -v₂ 1 := by linarith
    rw [hv30, hv31]
    linarith
  have hsum31_ne : (v₃ 0 + v₁ 0) ^ 2 + (v₃ 1 + v₁ 1) ^ 2 ≠ 0 := by
    intro h0
    have ⟨s0, s1⟩ := sq_add_sq_eq_zero h0
    apply hinner2
    rw [plane_inner]
    have hx10 : x₁ 0 - x₂ 0 = v₁ 0 - v₂ 0 := by simp [v₁, v₂]
    have hx11 : x₁ 1 - x₂ 1 = v₁ 1 - v₂ 1 := by simp [v₁, v₂]
    have hx30 : x₃ 0 - x₂ 0 = v₃ 0 - v₂ 0 := by simp [v₃, v₂]
    have hx31 : x₃ 1 - x₂ 1 = v₃ 1 - v₂ 1 := by simp [v₃, v₂]
    simp only [PiLp.sub_apply]
    rw [hx10, hx11, hx30, hx31]
    have hv30 : v₃ 0 = -v₁ 0 := by linarith
    have hv31 : v₃ 1 = -v₁ 1 := by linarith
    rw [hv30, hv31]
    linarith
  let H : Plane := x₁ + x₂ + x₃ - (2 : ℝ) • O
  have hHO0 : H 0 - O 0 = v₁ 0 + v₂ 0 + v₃ 0 := by
    simp [H, v₁, v₂, v₃]; ring
  have hHO1 : H 1 - O 1 = v₁ 1 + v₂ 1 + v₃ 1 := by
    simp [H, v₁, v₂, v₃]; ring
  have hHO_ne_R : dist H O ≠ R := by
    intro heq
    have hsq : (v₁ 0 + v₂ 0 + v₃ 0) ^ 2 + (v₁ 1 + v₂ 1 + v₃ 1) ^ 2 = R ^ 2 := by
      have := plane_dist_sq H O
      rw [heq, hHO0, hHO1] at this
      exact this.symm
    have hid := orthocenter_norm_sq_identity hv1 hv2 hv3
    rw [hsq, sub_self] at hid
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hid
    exact mul_ne_zero (mul_ne_zero hsum12_ne hsum23_ne) hsum31_ne hid.symm
  have hH_not_mem : H ∉ ({x₁, x₂, x₃} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · rw [h] at hHO_ne_R; exact hHO_ne_R hd1
    · rw [h] at hHO_ne_R; exact hHO_ne_R hd2
    · rw [h] at hHO_ne_R; exact hHO_ne_R hd3
  have hH1 : H ≠ x₁ := fun h => hH_not_mem (by simp [h])
  have hH2 : H ≠ x₂ := fun h => hH_not_mem (by simp [h])
  have hH3 : H ≠ x₃ := fun h => hH_not_mem (by simp [h])
  let O₁₂ : Plane := x₁ + x₂ - O
  let O₂₃ : Plane := x₂ + x₃ - O
  let O₃₁ : Plane := x₃ + x₁ - O
  have hO12_x1 : dist x₁ O₁₂ = R := by
    rw [← hd2, dist_eq_norm, dist_eq_norm]
    have : x₁ - O₁₂ = -(x₂ - O) := by simp [O₁₂]; abel
    rw [this, norm_neg]
  have hO12_x2 : dist x₂ O₁₂ = R := by
    rw [← hd1, dist_eq_norm, dist_eq_norm]
    have : x₂ - O₁₂ = -(x₁ - O) := by simp [O₁₂]; abel
    rw [this, norm_neg]
  have hO12_H : dist H O₁₂ = R := by
    rw [← hd3, dist_eq_norm, dist_eq_norm]
    have : H - O₁₂ = x₃ - O := by simp [H, O₁₂, two_smul]; abel
    rw [this]
  have hO23_x2 : dist x₂ O₂₃ = R := by
    rw [← hd3, dist_eq_norm, dist_eq_norm]
    have : x₂ - O₂₃ = -(x₃ - O) := by simp [O₂₃]; abel
    rw [this, norm_neg]
  have hO23_x3 : dist x₃ O₂₃ = R := by
    rw [← hd2, dist_eq_norm, dist_eq_norm]
    have : x₃ - O₂₃ = -(x₂ - O) := by simp [O₂₃]; abel
    rw [this, norm_neg]
  have hO23_H : dist H O₂₃ = R := by
    rw [← hd1, dist_eq_norm, dist_eq_norm]
    have : H - O₂₃ = x₁ - O := by simp [H, O₂₃, two_smul]; abel
    rw [this]
  have hO31_x3 : dist x₃ O₃₁ = R := by
    rw [← hd1, dist_eq_norm, dist_eq_norm]
    have : x₃ - O₃₁ = -(x₁ - O) := by simp [O₃₁]; abel
    rw [this, norm_neg]
  have hO31_x1 : dist x₁ O₃₁ = R := by
    rw [← hd3, dist_eq_norm, dist_eq_norm]
    have : x₁ - O₃₁ = -(x₃ - O) := by simp [O₃₁]; abel
    rw [this, norm_neg]
  have hO31_H : dist H O₃₁ = R := by
    rw [← hd2, dist_eq_norm, dist_eq_norm]
    have : H - O₃₁ = x₂ - O := by simp [H, O₃₁, two_smul]; abel
    rw [this]
  have hperp1 : inner ℝ (H - x₁) (x₃ - x₂) = 0 := by
    rw [plane_inner]
    have h0 : H 0 - x₁ 0 = v₂ 0 + v₃ 0 := by simp [H, v₂, v₃, two_smul]; ring
    have h1 : H 1 - x₁ 1 = v₂ 1 + v₃ 1 := by simp [H, v₂, v₃, two_smul]; ring
    have g0 : x₃ 0 - x₂ 0 = v₃ 0 - v₂ 0 := by simp [v₃, v₂]
    have g1 : x₃ 1 - x₂ 1 = v₃ 1 - v₂ 1 := by simp [v₃, v₂]
    simp only [PiLp.sub_apply]; rw [h0, h1, g0, g1]; linarith
  have hperp2 : inner ℝ (H - x₂) (x₁ - x₃) = 0 := by
    rw [plane_inner]
    have h0 : H 0 - x₂ 0 = v₃ 0 + v₁ 0 := by simp [H, v₃, v₁, two_smul]; ring
    have h1 : H 1 - x₂ 1 = v₃ 1 + v₁ 1 := by simp [H, v₃, v₁, two_smul]; ring
    have g0 : x₁ 0 - x₃ 0 = v₁ 0 - v₃ 0 := by simp [v₁, v₃]
    have g1 : x₁ 1 - x₃ 1 = v₁ 1 - v₃ 1 := by simp [v₁, v₃]
    simp only [PiLp.sub_apply]; rw [h0, h1, g0, g1]; linarith
  have hperp3 : inner ℝ (H - x₃) (x₂ - x₁) = 0 := by
    rw [plane_inner]
    have h0 : H 0 - x₃ 0 = v₁ 0 + v₂ 0 := by simp [H, v₁, v₂, two_smul]; ring
    have h1 : H 1 - x₃ 1 = v₁ 1 + v₂ 1 := by simp [H, v₁, v₂, two_smul]; ring
    have g0 : x₂ 0 - x₁ 0 = v₂ 0 - v₁ 0 := by simp [v₂, v₁]
    have g1 : x₂ 1 - x₁ 1 = v₂ 1 - v₁ 1 := by simp [v₂, v₁]
    simp only [PiLp.sub_apply]; rw [h0, h1, g0, g1]; linarith
  have hcol_12H : ¬ Collinear ℝ ({x₁, x₂, H} : Set Plane) :=
    not_collinear_orthocenter_side h12 hH1 hperp1 hinner2
  have hcol_23H : ¬ Collinear ℝ ({x₂, x₃, H} : Set Plane) :=
    not_collinear_orthocenter_side h23 hH2 hperp2 hinner3
  have hcol_31H : ¬ Collinear ℝ ({x₃, x₁, H} : Set Plane) :=
    not_collinear_orthocenter_side h13.symm hH3 hperp3 (by rwa [real_inner_comm] at hinner1)
  have hcol_13H : ¬ Collinear ℝ ({x₁, x₃, H} : Set Plane) := by
    have hset : ({x₁, x₃, H} : Set Plane) = {x₃, x₁, H} := by ext p; simp; tauto
    rwa [hset]
  refine ⟨H, ⟨hH_not_mem, ⟨nonTrilinear_four hcol hcol_12H hcol_23H hcol_13H, ?_⟩, ?_⟩, ?_⟩
  · -- NoFourConcyclic {x₁, x₂, x₃, H}
    intro T hT hTcard hcs
    have h4 : ({x₁, x₂, x₃, H} : Set Plane).ncard = 4 :=
      ncard_four_of_distinct h12 h23 h13 hH1 hH2 hH3
    have hTeq : T = ({x₁, x₂, x₃, H} : Set Plane) :=
      Set.eq_of_subset_of_ncard_le hT (by omega) (by simp)
    subst hTeq
    rw [EuclideanGeometry.cospherical_iff_exists_sphere] at hcs
    obtain ⟨s, hs⟩ := hcs
    have hseq : s = ⟨O, R⟩ := sphere_unique_of_noncollinear hcol
      (hs (by simp)) (hs (by simp)) (hs (by simp))
      (EuclideanGeometry.mem_sphere.mpr hd1) (EuclideanGeometry.mem_sphere.mpr hd2)
      (EuclideanGeometry.mem_sphere.mpr hd3)
    have hHs : H ∈ s := hs (by simp)
    rw [hseq, EuclideanGeometry.mem_sphere] at hHs
    exact hHO_ne_R hHs
  · -- (circleRadii {x₁, x₂, x₃, H}).ncard = 1
    rw [circleRadii_four_eq_singleton h12 h23 h13 hcol hcol_12H hcol_13H hcol_23H
      hd1 hd2 hd3 hO12_x1 hO12_x2 hO12_H hO31_x1 hO31_x3 hO31_H hO23_x2 hO23_x3 hO23_H,
      Set.ncard_singleton]
  · -- Uniqueness: any valid y must equal H
    rintro y ⟨hy_not_mem, ⟨hy_nontri, hy_nofour⟩, hy_ncard⟩
    have hy1 : y ≠ x₁ := fun h => hy_not_mem (by simp [h])
    have hy2 : y ≠ x₂ := fun h => hy_not_mem (by simp [h])
    have hy3 : y ≠ x₃ := fun h => hy_not_mem (by simp [h])
    have hR_mem : R ∈ circleRadii ({x₁, x₂, x₃, y} : Set Plane) :=
      mem_circleRadii_of_three (s := ⟨O, R⟩) h12 h23 h13
        (by simp) (by simp) (by simp) hd1 hd2 hd3 (by simp)
    have h_eq_R : ∀ r ∈ circleRadii ({x₁, x₂, x₃, y} : Set Plane), r = R := by
      intro r hr
      by_contra hne
      have hsub : ({r, R} : Set ℝ) ⊆ circleRadii ({x₁, x₂, x₃, y} : Set Plane) := by
        intro t ht
        rcases ht with rfl | rfl <;> assumption
      have hfin : (circleRadii ({x₁, x₂, x₃, y} : Set Plane)).Finite :=
        Set.finite_of_ncard_ne_zero (by omega)
      have h2 : ({r, R} : Set ℝ).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne]) (Set.finite_singleton R),
          Set.ncard_singleton]
      have hle := Set.ncard_le_ncard hsub hfin
      omega
    have hyO_ne : dist y O ≠ R := by
      intro heq
      apply hy_nofour ({x₁, x₂, x₃, y} : Set Plane) subset_rfl
        (ncard_four_of_distinct h12 h23 h13 hy1 hy2 hy3)
      rw [EuclideanGeometry.cospherical_iff_exists_sphere]
      refine ⟨⟨O, R⟩, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with h | h | h | h
      · rw [h]; exact hd1
      · rw [h]; exact hd2
      · rw [h]; exact hd3
      · rw [h]; exact heq
    have h_triple_center : ∀ (a b : Plane), a ∈ ({x₁, x₂, x₃} : Set Plane) →
        b ∈ ({x₁, x₂, x₃} : Set Plane) → a ≠ b → dist a O = R → dist b O = R →
        dist y (a + b - O) = R := by
      intro a b ha hb hab haO hbO
      have hya : y ≠ a := fun h => hy_not_mem (h ▸ ha)
      have hyb : y ≠ b := fun h => hy_not_mem (h ▸ hb)
      have ha4 : a ∈ ({x₁, x₂, x₃, y} : Set Plane) := by
        rcases ha with rfl | rfl | rfl <;> simp
      have hb4 : b ∈ ({x₁, x₂, x₃, y} : Set Plane) := by
        rcases hb with rfl | rfl | rfl <;> simp
      have hnc : ¬ Collinear ℝ ({a, b, y} : Set Plane) :=
        hy_nontri ha4 hb4 (by simp) hab hyb.symm hya.symm
      obtain ⟨C, r, _, haC, hbC, hyC⟩ := circumcircle_exists hnc
      have hr_mem : r ∈ circleRadii ({x₁, x₂, x₃, y} : Set Plane) :=
        mem_circleRadii_of_three (s := ⟨C, r⟩) hab hyb.symm hya.symm
          ha4 hb4 (by simp)
          (EuclideanGeometry.mem_sphere.mpr haC) (EuclideanGeometry.mem_sphere.mpr hbC)
          (EuclideanGeometry.mem_sphere.mpr hyC) (by simp)
      have hrR : r = R := h_eq_R r hr_mem
      subst hrR
      rcases two_circles_same_radius_centers hab haO hbO haC hbC with rfl | rfl
      · exact absurd hyC hyO_ne
      · exact hyC
    have hy_O12 : dist y O₁₂ = R :=
      h_triple_center x₁ x₂ (by simp) (by simp) h12 hd1 hd2
    have hy_O23 : dist y O₂₃ = R :=
      h_triple_center x₂ x₃ (by simp) (by simp) h23 hd2 hd3
    have hy_O31 : dist y O₃₁ = R :=
      h_triple_center x₃ x₁ (by simp) (by simp) h13.symm hd3 hd1
    have hO_noncol : ¬ Collinear ℝ ({O₁₂, O₂₃, O₃₁} : Set Plane) := by
      rw [collinear_iff_det2_eq_zero]
      have hdet_eq : det2 O₁₂ O₂₃ O₃₁ = det2 x₁ x₂ x₃ := by
        unfold det2
        simp only [O₁₂, O₂₃, O₃₁, PiLp.sub_apply, PiLp.add_apply]
        ring
      rw [hdet_eq]
      exact fun hd => hcol ((collinear_iff_det2_eq_zero x₁ x₂ x₃).mpr hd)
    have hsym : ∀ p q : Plane, dist p q = R → dist q p = R := fun p q h => by rwa [dist_comm]
    have hseq : (⟨y, R⟩ : Sphere Plane) = ⟨H, R⟩ :=
      sphere_unique_of_noncollinear hO_noncol
        (hsym y O₁₂ hy_O12) (hsym y O₂₃ hy_O23) (hsym y O₃₁ hy_O31)
        (hsym H O₁₂ hO12_H) (hsym H O₂₃ hO23_H) (hsym H O₃₁ hO31_H)
    exact congrArg Sphere.center hseq

end Erdos831
