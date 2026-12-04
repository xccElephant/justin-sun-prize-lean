import Erdos439.Core
import Erdos439.FiniteFourier
import Erdos439.CircleAssembly

namespace Erdos439

open scoped BigOperators
open Finset

/-!
# Full Khalfalah–Szemerédi Theorem and Erdős #439 (`JSP-000358`)

This module proves:
1. `khalfalah_szemeredi_poly_pos`: For every non-constant integer polynomial `f ∈ ℤ[X]`
   with positive leading coefficient and an even value `2 ∣ f(z₀)`, every finite coloring
   `c : ℕ → Fin r` admits distinct positive integers `x, y, z > 0` with `c x = c y` and
   `(x : ℤ) + (y : ℤ) = f.eval (z : ℤ)`.
2. `khalfalah_szemeredi_poly`: The full integer-domain Khalfalah–Szemerédi (2006) theorem
   for every non-constant integer polynomial `f ∈ ℤ[X]` taking an even value (any sign of
   leading coefficient).
3. `erdos_439_pos`: Positive-integer perfect `k`-th power form for all `k ≥ 2`.
4. `erdos_439_squares`: The square specialization `k = 2`.
5. `erdos_439_int`: Integer-domain perfect `k`-th power form for all `k ≥ 2`.
-/

/-- Elementary pigeonhole proof of the degree-1 case (`f(X) = a X + b` with `a > 0` and
`2 ∣ f(z₀)`): the `r + 1` positive integers `x_i = (b₀ + a m₀) + 2 a i` (`0 ≤ i ≤ r`) satisfy
`x_i + x_j = f(z₀ + 2(m₀ + i + j))`. -/
theorem khalfalah_szemeredi_poly_deg_one_pos (f : Polynomial ℤ) (hdeg : f.natDegree = 1)
    (hlc : 0 < f.leadingCoeff) (heven : ∃ z₀ : ℤ, 2 ∣ f.eval z₀) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ c x = c y ∧
      (x : ℤ) + (y : ℤ) = f.eval (z : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 (c 0)
  obtain ⟨z₀, b₀, hb₀⟩ := heven
  set a : ℤ := f.leadingCoeff
  have ha_pos : 0 < a := hlc
  have hf_lin : ∀ t : ℤ, f.eval t = a * t + f.coeff 0 := by
    intro t
    rw [Polynomial.eval_eq_sum_range, hdeg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      mul_one, pow_one]
    have hcoeff1 : f.coeff 1 = a := by
      simp only [a, Polynomial.leadingCoeff, hdeg]
    rw [hcoeff1, add_comm]
  set M₀ : ℕ := Int.toNat (max 1 (max (1 - z₀) (1 - b₀)) + 1)
  have hM₀_ge : max 1 (max (1 - z₀) (1 - b₀)) + 1 ≤ (M₀ : ℤ) := Int.self_le_toNat _
  have hM₀_pos : 0 < (M₀ : ℤ) := by
    have : 1 ≤ max 1 (max (1 - z₀) (1 - b₀)) := le_max_left _ _
    omega
  have hz_M₀ : 0 < z₀ + 2 * (M₀ : ℤ) := by
    have h1 : 1 - z₀ ≤ max (1 - z₀) (1 - b₀) := le_max_left _ _
    have h2 : max (1 - z₀) (1 - b₀) ≤ max 1 (max (1 - z₀) (1 - b₀)) := le_max_right _ _
    omega
  have hb_M₀ : 0 < b₀ + a * (M₀ : ℤ) := by
    have h1 : 1 - b₀ ≤ max (1 - z₀) (1 - b₀) := le_max_right _ _
    have h2 : max (1 - z₀) (1 - b₀) ≤ max 1 (max (1 - z₀) (1 - b₀)) := le_max_right _ _
    nlinarith
  set base : ℕ := (b₀ + a * (M₀ : ℤ)).toNat
  have hbase_cast : (base : ℤ) = b₀ + a * (M₀ : ℤ) := Int.toNat_of_nonneg hb_M₀.le
  have hbase_pos : 0 < base := by omega
  set aNat : ℕ := a.toNat
  have haNat_cast : (aNat : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have haNat_pos : 0 < aNat := by omega
  let xSeq : Fin (r + 1) → ℕ := fun i => base + 2 * aNat * i.val
  have hnot_inj : ¬ Function.Injective (fun i : Fin (r + 1) => c (xSeq i)) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨i, j, hcol, hne⟩
  set zInt : ℤ := z₀ + 2 * ((M₀ : ℤ) + (i.val : ℤ) + (j.val : ℤ))
  have hzInt_pos : 0 < zInt := by omega
  set z : ℕ := zInt.toNat
  have hz_cast : (z : ℤ) = zInt := Int.toNat_of_nonneg hzInt_pos.le
  refine ⟨xSeq i, xSeq j, z, ?_, ?_, ?_, ?_, hcol, ?_⟩
  · simp only [xSeq]; omega
  · simp only [xSeq]; omega
  · omega
  · intro heq
    simp only [xSeq] at heq
    have h1 : 2 * aNat * i.val = 2 * aNat * j.val := by omega
    have h2 : i.val = j.val := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * aNat) h1
    exact hne (Fin.ext h2)
  · have hf0 : f.eval z₀ = a * z₀ + f.coeff 0 := hf_lin z₀
    rw [hf_lin (z : ℤ), hz_cast]
    simp only [xSeq, zInt]
    push_cast
    rw [hbase_cast, haNat_cast]
    linarith

/-- Positive-integer Khalfalah–Szemerédi theorem: for every non-constant `f ∈ ℤ[X]` with
`0 < f.leadingCoeff` and `2 ∣ f(z₀)` for some `z₀ ∈ ℤ`, every finite coloring `c : ℕ → Fin r`
contains distinct positive integers `x, y > 0` of the same color and `z > 0` with
`(x : ℤ) + (y : ℤ) = f.eval (z : ℤ)`. -/
theorem khalfalah_szemeredi_poly_pos (f : Polynomial ℤ) (hdeg : 1 ≤ f.natDegree)
    (hlc : 0 < f.leadingCoeff) (heven : ∃ z₀ : ℤ, 2 ∣ f.eval z₀) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ c x = c y ∧
      (x : ℤ) + (y : ℤ) = f.eval (z : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 (c 0)
  by_cases hdeg1 : f.natDegree = 1
  · exact khalfalah_szemeredi_poly_deg_one_pos f hdeg1 hlc heven r c
  · have hdeg2 : 2 ≤ f.natDegree := by omega
    obtain ⟨S⟩ := exists_positiveShift f hdeg2 hlc heven
    obtain ⟨w, N, hN2, hT6, hNlarge, hdecay⟩ := exists_fourier_decay_scale hdeg2 S hr
    set L := Nat.factorial w
    have hL : 1 ≤ L := Nat.factorial_pos w
    set P := S.toNormalizedPoly hdeg2 L hL
    set a₁ := S.a ⟨1, by omega⟩
    set scale := a₁ ^ 2 * L
    let c' : ℕ → Fin r := fun u => c (scale * u + S.b₁)
    obtain ⟨u, v, n, _hu, _hv, huv, hc', heq⟩ :=
      exists_monochromatic_of_fourier_decay P hr c' hN2 hT6 hNlarge hdecay
    have hlift := S.lift_solution hdeg2 L hL heq
    exact ⟨scale * u + S.b₁, scale * v + S.b₁, a₁ * L * n + S.z₁,
      hlift.1, hlift.2.1, hlift.2.2.1, hlift.2.2.2.1 huv, hc', hlift.2.2.2.2⟩

/-- Full integer-domain Khalfalah–Szemerédi (2006) polynomial theorem: for every non-constant
`f ∈ ℤ[X]` taking an even value at some integer, every finite coloring `c : ℤ → Fin r` contains
distinct integers `x ≠ y` of the same color and `z ∈ ℤ` with `x + y = f.eval z`. -/
theorem khalfalah_szemeredi_poly (f : Polynomial ℤ) (hf : 1 ≤ f.natDegree)
    (heven : ∃ z₀ : ℤ, 2 ∣ f.eval z₀) (r : ℕ) (c : ℤ → Fin r) :
    ∃ x y z : ℤ, x ≠ y ∧ c x = c y ∧ x + y = f.eval z := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf
    omega
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  rcases lt_or_gt_of_ne hlc_ne with hlc_neg | hlc_pos
  · -- Flip sign: g = -f has positive leading coefficient
    set g : Polynomial ℤ := -f
    have hg_deg : 1 ≤ g.natDegree := by simpa [g] using hf
    have hg_lc : 0 < g.leadingCoeff := by
      simp only [g, Polynomial.leadingCoeff_neg]
      omega
    have hg_even : ∃ z₀ : ℤ, 2 ∣ g.eval z₀ := by
      rcases heven with ⟨z₀, k, hk⟩
      exact ⟨z₀, -k, by simp only [g, Polynomial.eval_neg]; omega⟩
    let c' : ℕ → Fin r := fun n => c (-(n : ℤ))
    obtain ⟨x, y, z, _hx, _hy, _hz, hxy, hc', heq⟩ :=
      khalfalah_szemeredi_poly_pos g hg_deg hg_lc hg_even r c'
    refine ⟨-(x : ℤ), -(y : ℤ), (z : ℤ), ?_, hc', ?_⟩
    · intro h
      have : (x : ℤ) = (y : ℤ) := by omega
      exact hxy (by exact_mod_cast this)
    · simp only [g, Polynomial.eval_neg] at heq
      omega
  · -- Positive leading coefficient: restrict c to ℕ
    let c' : ℕ → Fin r := fun n => c (n : ℤ)
    obtain ⟨x, y, z, _hx, _hy, _hz, hxy, hc', heq⟩ :=
      khalfalah_szemeredi_poly_pos f hf hlc_pos heven r c'
    exact ⟨(x : ℤ), (y : ℤ), (z : ℤ), by exact_mod_cast hxy, hc', heq⟩

/-- Positive-integer perfect `k`-th power form (`JSP-000358` / Erdős #439): for every `k ≥ 2`
and every finite coloring `c : ℕ → Fin r`, there exist distinct positive integers `x, y > 0`
of the same color and `z : ℕ` with `x + y = z ^ k`. -/
theorem erdos_439_pos (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ k := by
  set f : Polynomial ℤ := Polynomial.X ^ k
  have hf_deg : 1 ≤ f.natDegree := by
    simp only [f, Polynomial.natDegree_X_pow]
    omega
  have hf_lc : 0 < f.leadingCoeff := by
    simp [f]
  have hf_even : ∃ z₀ : ℤ, 2 ∣ f.eval z₀ := ⟨0, by simp [f, zero_pow (by omega : k ≠ 0)]⟩
  obtain ⟨x, y, z, hx, hy, _hz, hxy, hc, heq⟩ :=
    khalfalah_szemeredi_poly_pos f hf_deg hf_lc hf_even r c
  refine ⟨x, y, z, hx, hy, hxy, hc, ?_⟩
  simp only [f, Polynomial.eval_pow, Polynomial.eval_X] at heq
  exact_mod_cast heq

/-- Square specialization (`k = 2`) of Erdős #439 (the original 1977 Erdős–Roth–Sárközy–Sós
question). -/
theorem erdos_439_squares (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ 2 :=
  erdos_439_pos 2 le_rfl r c

/-- Integer-domain perfect `k`-th power form of Erdős #439 (`ℤ → Fin r`). -/
theorem erdos_439_int (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (c : ℤ → Fin r) :
    ∃ x y z : ℤ, x ≠ y ∧ c x = c y ∧ x + y = z ^ k := by
  set f : Polynomial ℤ := Polynomial.X ^ k
  have hf_deg : 1 ≤ f.natDegree := by
    simp only [f, Polynomial.natDegree_X_pow]
    omega
  have hf_even : ∃ z₀ : ℤ, 2 ∣ f.eval z₀ := ⟨0, by simp [f, zero_pow (by omega : k ≠ 0)]⟩
  obtain ⟨x, y, z, hxy, hc, heq⟩ := khalfalah_szemeredi_poly f hf_deg hf_even r c
  refine ⟨x, y, z, hxy, hc, ?_⟩
  simpa [f] using heq

end Erdos439

namespace JSP000358

/-- Positive-integer perfect `k`-th power form (catalog wording). -/
theorem erdos_439_pos (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ k :=
  Erdos439.erdos_439_pos k hk r c

/-- Square specialization (`k = 2`). -/
theorem erdos_439_squares (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ 2 :=
  Erdos439.erdos_439_squares r c

/-- Integer-domain `k`-th power form. -/
theorem erdos_439_int (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (c : ℤ → Fin r) :
    ∃ x y z : ℤ, x ≠ y ∧ c x = c y ∧ x + y = z ^ k :=
  Erdos439.erdos_439_int k hk r c

/-- Full Khalfalah–Szemerédi (2006) general polynomial theorem. -/
theorem khalfalah_szemeredi_poly (f : Polynomial ℤ) (hf : 1 ≤ f.natDegree)
    (heven : ∃ z₀ : ℤ, 2 ∣ f.eval z₀) (r : ℕ) (c : ℤ → Fin r) :
    ∃ x y z : ℤ, x ≠ y ∧ c x = c y ∧ x + y = f.eval z :=
  Erdos439.khalfalah_szemeredi_poly f hf heven r c

/-- Positive-integer Khalfalah–Szemerédi (2006) general polynomial theorem. -/
theorem khalfalah_szemeredi_poly_pos (f : Polynomial ℤ) (hdeg : 1 ≤ f.natDegree)
    (hlc : 0 < f.leadingCoeff) (heven : ∃ z₀ : ℤ, 2 ∣ f.eval z₀) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ c x = c y ∧
      (x : ℤ) + (y : ℤ) = f.eval (z : ℤ) :=
  Erdos439.khalfalah_szemeredi_poly_pos f hdeg hlc heven r c

end JSP000358
