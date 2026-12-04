import Erdos439.Core
import Erdos439.FiniteDiff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq

namespace Erdos439

open scoped BigOperators
open Complex Finset

/-!
# Complete Rational Exponential Sums

This module bounds the complete rational exponential sum
`S(a, q) = ∑_{r=0}^{q-1} e(a * P(r) / q)` for normalized polynomials `P`:
1. Exact vanishing `S(a, q) = 0` whenever `q` has a prime divisor `p ∣ P.L`.
2. Cyclic `(d - 1)`-fold Weyl differencing over `{0, ..., q - 1}` when
   `gcd(a * d! * lc(P), q) = 1`.
3. Combined uniform decay bound `(|S(a, q)| / q)^(2^(d-1)) ≤ (d - 1) / w`
   for all `q ≥ 2` with `gcd(a, q) = 1`.
-/

/-- The complete rational exponential sum `∑_{r < q} e(a * P(r) / q)`. -/
noncomputable def completeSum (P : NormalizedPoly) (a : ℤ) (q : ℕ) : ℂ :=
  ∑ r ∈ Finset.range q, e ((a : ℝ) * (P.evalNat r : ℝ) / (q : ℝ))

/-- General cyclic exponential sum `∑_{r < q} e(a * φ(r) / q)` for `φ : ℤ → ℤ`. -/
noncomputable def cyclicSum (q : ℕ) (a : ℤ) (φ : ℤ → ℤ) : ℂ :=
  ∑ r ∈ Finset.range q, e ((a : ℝ) * (φ (r : ℤ) : ℝ) / (q : ℝ))

lemma completeSum_eq_cyclicSum (P : NormalizedPoly) (a : ℤ) (q : ℕ) :
    completeSum P a q = cyclicSum q a (fun x => P.toPoly.eval x) := by
  unfold completeSum cyclicSum
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [P.toPoly_eval_nat r]
  simp

/-- Helper: if `x ≡ y [ZMOD q]`, then `e (a * x / q) = e (a * y / q)`. -/
lemma e_div_eq_of_dvd_sub {q : ℕ} (hq : 0 < q) (a : ℤ) {x y : ℤ} (h : (q : ℤ) ∣ (x - y)) :
    e ((a : ℝ) * (x : ℝ) / (q : ℝ)) = e ((a : ℝ) * (y : ℝ) / (q : ℝ)) := by
  rcases h with ⟨k, hk⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hxy : (x : ℝ) = (y : ℝ) + (q : ℝ) * (k : ℝ) := by
    have : x = y + (q : ℤ) * k := by omega
    exact_mod_cast this
  rw [hxy]
  have harg : (a : ℝ) * ((y : ℝ) + (q : ℝ) * (k : ℝ)) / (q : ℝ) =
      (a : ℝ) * (y : ℝ) / (q : ℝ) + ((a * k : ℤ) : ℝ) := by
    push_cast
    field_simp [hqR]
  rw [harg, e_add_int]

/-- Exact vanishing of `completeSum P a q` when `q` has a prime divisor `p ∣ P.L`. -/
theorem completeSum_eq_zero_of_prime_dvd (P : NormalizedPoly) {a : ℤ} {q p : ℕ}
    (hq : 2 ≤ q) (hcop : a.natAbs.Coprime q) (hp : p.Prime) (hpq : p ∣ q) (hpL : p ∣ P.L) :
    completeSum P a q = 0 := by
  set m := q / p
  have hqm : q = p * m := (Nat.mul_div_cancel' hpq).symm
  have hq_pos : 0 < q := by omega
  have hp_pos : 0 < p := hp.pos
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq_pos hpq) hp_pos
  -- Reindex r ↦ (r + m) % q on Finset.range q
  have hshift : completeSum P a q = e ((a : ℝ) / (p : ℝ)) * completeSum P a q := by
    unfold completeSum
    rw [Finset.mul_sum]
    have hbij : ∑ r ∈ Finset.range q, e ((a : ℝ) * (P.evalNat r : ℝ) / (q : ℝ)) =
        ∑ r ∈ Finset.range q, e ((a : ℝ) * (P.evalNat ((r + m) % q) : ℝ) / (q : ℝ)) := by
      symm
      refine Finset.sum_bij (fun r _ => (r + m) % q) ?_ ?_ ?_ ?_
      · intro r _
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pos)
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_range] at hr₁ hr₂
        have hmod : r₁ + m ≡ r₂ + m [MOD q] := heq
        have hmod' : r₁ ≡ r₂ [MOD q] := Nat.ModEq.add_right_cancel' m hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod'
        exact hmod'
      · intro s hs
        rw [Finset.mem_range] at hs
        refine ⟨(s + q - m % q) % q, Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), ?_⟩
        have hmle : m % q ≤ q := le_of_lt (Nat.mod_lt m hq_pos)
        have h1 : (s + q - m % q) % q + m ≡ (s + q - m % q) + m % q [MOD q] :=
          Nat.ModEq.add (Nat.mod_modEq _ q) (Nat.mod_modEq m q).symm
        have h2 : (s + q - m % q) + m % q = s + q := by omega
        rw [h2] at h1
        have h3 : (s + q) % q = s := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        have h4 : ((s + q - m % q) % q + m) % q = s := by
          rw [Nat.ModEq] at h1
          rw [h1, h3]
        exact h4
      · intro r _
        rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmod1 : P.evalNat ((r + m) % q) ≡ P.evalNat (r + m) [MOD q] :=
      P.evalNat_modEq (Nat.mod_modEq (r + m) q)
    have hmod2 : P.evalNat (r + m) ≡ P.evalNat r + m [MOD q] :=
      P.evalNat_shift_mod hpL hqm r
    have hmod : P.evalNat ((r + m) % q) ≡ P.evalNat r + m [MOD q] := hmod1.trans hmod2
    have hdvd : (q : ℤ) ∣ ((P.evalNat ((r + m) % q) : ℤ) - ((P.evalNat r + m : ℕ) : ℤ)) := by
      have hz : ((P.evalNat ((r + m) % q) : ℤ)) ≡ ((P.evalNat r + m : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
        exact_mod_cast hmod
      exact Int.modEq_iff_dvd.mp hz.symm
    have heq := e_div_eq_of_dvd_sub hq_pos a hdvd
    push_cast at heq
    rw [heq]
    have harg : (a : ℝ) * ((P.evalNat r : ℝ) + (m : ℝ)) / (q : ℝ) =
        (a : ℝ) / (p : ℝ) + (a : ℝ) * (P.evalNat r : ℝ) / (q : ℝ) := by
      have hqR : (q : ℝ) = (p : ℝ) * (m : ℝ) := by exact_mod_cast hqm
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      rw [hqR]
      field_simp [hpR, hmR]
      ring
    rw [harg, e_add]
  have hne : e ((a : ℝ) / (p : ℝ)) ≠ 1 := by
    intro h1
    rw [e_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hak : (a : ℝ) = ((p : ℤ) * k : ℤ) := by
      have := (div_eq_iff hpR).mp hk
      push_cast
      linarith
    have hakZ : a = (p : ℤ) * k := by exact_mod_cast hak
    have hpdvd_a : p ∣ a.natAbs := by
      have : (p : ℤ) ∣ a := ⟨k, hakZ⟩
      exact Int.natCast_dvd.mp this
    have hcop_p : a.natAbs.Coprime p := hcop.coprime_dvd_right hpq
    have h1dvd : p ∣ 1 := by
      rw [← hcop_p.gcd_eq_one]
      exact Nat.dvd_gcd hpdvd_a dvd_rfl
    exact hp.not_dvd_one h1dvd
  have hmul0 : (e ((a : ℝ) / (p : ℝ)) - 1) * completeSum P a q = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

/-- Congruence-respecting predicate modulo `q`. -/
def RespectsMod (q : ℕ) (φ : ℤ → ℤ) : Prop :=
  ∀ x y : ℤ, (q : ℤ) ∣ (x - y) → (q : ℤ) ∣ (φ x - φ y)

lemma respectsMod_poly (q : ℕ) (P : Polynomial ℤ) : RespectsMod q (fun x => P.eval x) := by
  intro x y hxy
  exact dvd_trans hxy (Polynomial.sub_dvd_eval_sub x y P)

lemma respectsMod_fwdDiff {q : ℕ} {φ : ℤ → ℤ} (hφ : RespectsMod q φ) (h : ℤ) :
    RespectsMod q (fwdDiff h φ) := by
  intro x y hxy
  unfold fwdDiff
  have h1 : (q : ℤ) ∣ (φ (x + h) - φ (y + h)) := hφ (x + h) (y + h) (by simpa using hxy)
  have h2 : (q : ℤ) ∣ (φ x - φ y) := hφ x y hxy
  have heq : (φ (x + h) - φ x) - (φ (y + h) - φ y) =
      (φ (x + h) - φ (y + h)) - (φ x - φ y) := by ring
  rw [heq]
  exact dvd_sub h1 h2

lemma respectsMod_iterDiff {q k : ℕ} (h : Fin k → ℤ) {φ : ℤ → ℤ} (hφ : RespectsMod q φ) :
    RespectsMod q (iterDiff h φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    rw [iterDiff_succ]
    exact respectsMod_fwdDiff (ih (fun i => h i.succ)) (h 0)

/-- One-step cyclic Weyl squaring identity on `{0, ..., q - 1}`. -/
lemma cyclicSum_norm_sq {q : ℕ} (hq : 0 < q) (a : ℤ) {φ : ℤ → ℤ} (hφ : RespectsMod q φ) :
    ‖cyclicSum q a φ‖ ^ 2 ≤ ∑ h : Fin q, ‖cyclicSum q a (fwdDiff (h.val : ℤ) φ)‖ := by
  have hC : ((‖cyclicSum q a φ‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Finset.range q, cyclicSum q a (fwdDiff (h : ℤ) φ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold cyclicSum
    rw [map_sum, Finset.sum_mul]
    have h1 : ∑ r ∈ Finset.range q, e ((a : ℝ) * (φ r : ℝ) / (q : ℝ)) *
          ∑ s ∈ Finset.range q, starRingEnd ℂ (e ((a : ℝ) * (φ s : ℝ) / (q : ℝ))) =
        ∑ s ∈ Finset.range q, ∑ r ∈ Finset.range q,
          e ((a : ℝ) * ((φ r - φ s : ℤ) : ℝ) / (q : ℝ)) := by
      calc
        ∑ r ∈ Finset.range q, e ((a : ℝ) * (φ r : ℝ) / (q : ℝ)) *
            ∑ s ∈ Finset.range q, starRingEnd ℂ (e ((a : ℝ) * (φ s : ℝ) / (q : ℝ)))
            = ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
                e ((a : ℝ) * ((φ r - φ s : ℤ) : ℝ) / (q : ℝ)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [star_e, ← e_add]
              congr 1
              push_cast
              ring
        _ = ∑ s ∈ Finset.range q, ∑ r ∈ Finset.range q,
              e ((a : ℝ) * ((φ r - φ s : ℤ) : ℝ) / (q : ℝ)) := Finset.sum_comm
    rw [h1]
    have h2 : ∀ s ∈ Finset.range q,
        ∑ r ∈ Finset.range q, e ((a : ℝ) * ((φ r - φ s : ℤ) : ℝ) / (q : ℝ)) =
        ∑ h ∈ Finset.range q, e ((a : ℝ) * ((fwdDiff (h : ℤ) φ s : ℤ) : ℝ) / (q : ℝ)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      symm
      refine Finset.sum_bij (fun h _ => (s + h) % q) ?_ ?_ ?_ ?_
      · intro h _
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [Finset.mem_range] at hh₁ hh₂
        have hmod : s + h₁ ≡ s + h₂ [MOD q] := heq
        have hmod' : h₁ ≡ h₂ [MOD q] := Nat.ModEq.add_left_cancel' s hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hh₁, Nat.mod_eq_of_lt hh₂] at hmod'
        exact hmod'
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨(r + q - s) % q, Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
        have h1 : s + (r + q - s) % q ≡ s + (r + q - s) [MOD q] :=
          Nat.ModEq.add_left s (Nat.mod_modEq _ q)
        have h2 : s + (r + q - s) = r + q := by omega
        rw [h2] at h1
        have h3 : (r + q) % q = r := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        rw [Nat.ModEq] at h1
        rw [h1, h3]
      · intro h _
        unfold fwdDiff
        apply e_div_eq_of_dvd_sub hq a
        have hmod : (q : ℤ) ∣ (((s : ℤ) + (h : ℤ)) - (((s + h) % q : ℕ) : ℤ)) := by
          refine ⟨((s + h) / q : ℕ), ?_⟩
          have := Nat.div_add_mod (s + h) q
          omega
        have hφmod := hφ ((s : ℤ) + (h : ℤ)) (((s + h) % q : ℕ) : ℤ) hmod
        have heq : (φ ((s : ℤ) + (h : ℤ)) - φ (s : ℤ)) - (φ (((s + h) % q : ℕ) : ℤ) - φ (s : ℤ)) =
            φ ((s : ℤ) + (h : ℤ)) - φ (((s + h) % q : ℕ) : ℤ) := by ring
        rw [heq]
        exact hφmod
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  have hnorm : ‖cyclicSum q a φ‖ ^ 2 = ‖((‖cyclicSum q a φ‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm, hC]
  calc
    ‖∑ h ∈ Finset.range q, cyclicSum q a (fwdDiff (h : ℤ) φ)‖
        ≤ ∑ h ∈ Finset.range q, ‖cyclicSum q a (fwdDiff (h : ℤ) φ)‖ := norm_sum_le _ _
    _ = ∑ h : Fin q, ‖cyclicSum q a (fwdDiff (h.val : ℤ) φ)‖ :=
        (Fin.sum_univ_eq_sum_range (fun h => ‖cyclicSum q a (fwdDiff (h : ℤ) φ)‖) q).symm

private lemma two_pow_ge_add_one (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

/-- `k`-fold cyclic Weyl differencing inequality on `{0, ..., q - 1}`. -/
theorem cyclic_weyl_differencing {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∀ (k : ℕ) (φ : ℤ → ℤ), RespectsMod q φ →
      ‖cyclicSum q a φ‖ ^ (2 ^ k) ≤
        (q : ℝ) ^ (2 ^ k - k - 1) *
          ∑ h : Fin k → Fin q, ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) φ)‖
  | 0, φ, _ => by
    simp [iterDiff]
  | k + 1, φ, hφ => by
    have ih := cyclic_weyl_differencing hq a k φ hφ
    have hsq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    rw [← pow_mul, mul_pow, ← pow_mul] at hsq
    have hcs : (∑ h : Fin k → Fin q, ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) φ)‖) ^ 2 ≤
        ((Finset.univ : Finset (Fin k → Fin q)).card : ℝ) *
          ∑ h : Fin k → Fin q, ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) φ)‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : ((Finset.univ : Finset (Fin k → Fin q)).card : ℝ) = (q : ℝ) ^ k := by
      simp
    rw [hcard] at hcs
    have hstep : ∑ h : Fin k → Fin q, ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) φ)‖ ^ 2 ≤
        ∑ h : Fin k → Fin q, ∑ h₀ : Fin q,
          ‖cyclicSum q a (fwdDiff (h₀.val : ℤ) (iterDiff (fun i => ((h i).val : ℤ)) φ))‖ :=
      Finset.sum_le_sum fun h _ => cyclicSum_norm_sq hq a (respectsMod_iterDiff _ hφ)
    have hreindex :
        ∑ h : Fin k → Fin q, ∑ h₀ : Fin q,
          ‖cyclicSum q a (fwdDiff (h₀.val : ℤ) (iterDiff (fun i => ((h i).val : ℤ)) φ))‖ =
        ∑ h' : Fin (k + 1) → Fin q, ‖cyclicSum q a (iterDiff (fun i => ((h' i).val : ℤ)) φ)‖ := by
      rw [Finset.sum_comm]
      symm
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => Fin q).symm _ _ fun h' => ?_
      simp only [Fin.consEquiv_symm_apply, iterDiff_succ]
      rfl
    have hexp_ge := two_pow_ge_add_one k
    have hexp : (2 ^ k - k - 1) * 2 + k = 2 ^ (k + 1) - (k + 1) - 1 := by
      rw [pow_succ]
      omega
    have h2pow : 2 ^ k * 2 = 2 ^ (k + 1) := (pow_succ 2 k).symm
    rw [h2pow] at hsq
    calc
      ‖cyclicSum q a φ‖ ^ (2 ^ (k + 1))
          ≤ (q : ℝ) ^ ((2 ^ k - k - 1) * 2) *
              (∑ h : Fin k → Fin q, ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) φ)‖) ^ 2 :=
            hsq
      _ ≤ (q : ℝ) ^ ((2 ^ k - k - 1) * 2) *
            ((q : ℝ) ^ k *
              ∑ h : Fin k → Fin q, ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) φ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (pow_nonneg (Nat.cast_nonneg q) _)
      _ ≤ (q : ℝ) ^ ((2 ^ k - k - 1) * 2) *
            ((q : ℝ) ^ k *
              ∑ h' : Fin (k + 1) → Fin q,
                ‖cyclicSum q a (iterDiff (fun i => ((h' i).val : ℤ)) φ)‖) := by
            rw [← hreindex]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hstep (pow_nonneg (Nat.cast_nonneg q) _))
              (pow_nonneg (Nat.cast_nonneg q) _)
      _ = (q : ℝ) ^ (2 ^ (k + 1) - (k + 1) - 1) *
            ∑ h' : Fin (k + 1) → Fin q,
              ‖cyclicSum q a (iterDiff (fun i => ((h' i).val : ℤ)) φ)‖ := by
            rw [← mul_assoc, ← pow_add, hexp]

/-- Counting tuples in `(Fin q)^k` with at least one coordinate divisible by `p` (where `p ∣ q`). -/
lemma card_filter_exists_dvd_le {q p k : ℕ} (hpq : p ∣ q) (hp : 0 < p) (hk : 1 ≤ k) :
    (((Finset.univ : Finset (Fin k → Fin q)).filter
      (fun h => ∃ i : Fin k, p ∣ (h i).val)).card : ℝ) ≤
      (k : ℝ) * (q : ℝ) ^ k / (p : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · have hempty : IsEmpty (Fin k → Fin 0) :=
      ⟨fun h => Fin.elim0 (h ⟨0, by omega⟩)⟩
    simp
    positivity
  set m := q / p
  have hqm : q = p * m := (Nat.mul_div_cancel' hpq).symm
  have hsub : (Finset.univ : Finset (Fin k → Fin q)).filter
      (fun h => ∃ i : Fin k, p ∣ (h i).val) ⊆
      Finset.univ.biUnion (fun i : Fin k =>
        (Finset.univ : Finset (Fin k → Fin q)).filter (fun h => p ∣ (h i).val)) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hh ⊢
    exact hh
  have hcard_one : ∀ i : Fin k,
      ((Finset.univ : Finset (Fin k → Fin q)).filter (fun h => p ∣ (h i).val)).card =
        m * q ^ (k - 1) := by
    intro i
    -- Biject with {x : Fin q | p ∣ x.val} × (Fin (k - 1) → Fin q) via Fin.succAbove
    have heq_filter :
        ((Finset.univ : Finset (Fin k → Fin q)).filter (fun h => p ∣ (h i).val)).card =
        ((Finset.univ : Finset (Fin q)).filter (fun x => p ∣ x.val)).card *
          Fintype.card ({j : Fin k // j ≠ i} → Fin q) := by
      let S : Finset (Fin q) := Finset.univ.filter (fun x => p ∣ x.val)
      have hcard_prod : (S ×ˢ (Finset.univ : Finset ({j : Fin k // j ≠ i} → Fin q))).card =
          S.card * Fintype.card ({j : Fin k // j ≠ i} → Fin q) := by
        rw [Finset.card_product, Finset.card_univ]
      rw [← hcard_prod]
      refine Finset.card_bij
        (fun h _ => (h i, fun j : {j : Fin k // j ≠ i} => h j.val)) ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        simp [S, hh]
      · intro h₁ _ h₂ _ heq
        ext j
        by_cases hji : j = i
        · subst hji
          exact congrArg (fun z => (z.1).val) heq
        · have hfn := congrArg Prod.snd heq
          exact congrArg Fin.val (congrFun hfn ⟨j, hji⟩)
      · intro ⟨x, f⟩ hxf
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxf
        refine ⟨fun j => if hji : j = i then x else f ⟨j, hji⟩, ?_, ?_⟩
        · simp [hxf]
        · ext
          · simp
          · rename_i j
            simp [j.property]
    rw [heq_filter]
    have hS_card : ((Finset.univ : Finset (Fin q)).filter (fun x => p ∣ x.val)).card = m := by
      have hbij : ((Finset.univ : Finset (Fin q)).filter (fun x => p ∣ x.val)).card =
          (Finset.range m).card := by
        symm
        refine Finset.card_bij (fun t ht => ⟨p * t, by
          rw [Finset.mem_range] at ht
          rw [hqm]
          exact Nat.mul_lt_mul_of_pos_left ht hp⟩) ?_ ?_ ?_
        · intro t _
          simp
        · intro t₁ _ t₂ _ heq
          have : p * t₁ = p * t₂ := congrArg Fin.val heq
          exact Nat.eq_of_mul_eq_mul_left hp this
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨t, ht⟩
          refine ⟨t, Finset.mem_range.mpr ?_, ?_⟩
          · have hlt : p * t < p * m := by
              rw [← ht, ← hqm]
              exact x.isLt
            exact Nat.lt_of_mul_lt_mul_left hlt
          · exact Fin.ext ht.symm
      rw [hbij, Finset.card_range]
    have hsub_card : Fintype.card ({j : Fin k // j ≠ i} → Fin q) = q ^ (k - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hS_card, hsub_card]
  have hle_nat : ((Finset.univ : Finset (Fin k → Fin q)).filter
      (fun h => ∃ i : Fin k, p ∣ (h i).val)).card ≤ k * (m * q ^ (k - 1)) := by
    calc
      ((Finset.univ : Finset (Fin k → Fin q)).filter
          (fun h => ∃ i : Fin k, p ∣ (h i).val)).card
          ≤ (Finset.univ.biUnion (fun i : Fin k =>
              (Finset.univ : Finset (Fin k → Fin q)).filter (fun h => p ∣ (h i).val))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ i : Fin k, ((Finset.univ : Finset (Fin k → Fin q)).filter (fun h => p ∣ (h i).val)).card :=
            Finset.card_biUnion_le
      _ = ∑ _i : Fin k, (m * q ^ (k - 1)) := Finset.sum_congr rfl fun i _ => hcard_one i
      _ = k * (m * q ^ (k - 1)) := by simp
  have hleR : (((Finset.univ : Finset (Fin k → Fin q)).filter
      (fun h => ∃ i : Fin k, p ∣ (h i).val)).card : ℝ) ≤
      (k : ℝ) * ((m : ℝ) * (q : ℝ) ^ (k - 1)) := by
    exact_mod_cast hle_nat
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqmR : (q : ℝ) = (p : ℝ) * (m : ℝ) := by exact_mod_cast hqm
  have hpow : (q : ℝ) ^ k = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hrhs : (k : ℝ) * ((m : ℝ) * (q : ℝ) ^ (k - 1)) = (k : ℝ) * (q : ℝ) ^ k / (p : ℝ) := by
    rw [hpow, hqmR]
    field_simp [hp_posR.ne']
  linarith

/-- Cyclic Weyl bound when `gcd(a * d! * lc(P), q) = 1` and `p` is any prime dividing `q`. -/
theorem cyclic_weyl_bound (P : NormalizedPoly) {a : ℤ} {q p : ℕ}
    (hq : 2 ≤ q) (hcop_a : a.natAbs.Coprime q)
    (hcop_D : (Nat.factorial P.deg * P.leadCoeff).Coprime q)
    (hp : p.Prime) (hpq : p ∣ q) :
    (‖completeSum P a q‖ / (q : ℝ)) ^ (2 ^ (P.deg - 1)) ≤
      ((P.deg - 1 : ℕ) : ℝ) / (p : ℝ) := by
  have hq_pos : 0 < q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  set k := P.deg - 1
  have hk : 1 ≤ k := by have := P.hdeg; omega
  rw [completeSum_eq_cyclicSum]
  have hweyl := cyclic_weyl_differencing hq_pos a k (fun x => P.toPoly.eval x)
    (respectsMod_poly q P.toPoly)
  set D : ℕ := Nat.factorial P.deg * P.leadCoeff
  -- Evaluate each inner linear sum
  have hinner : ∀ h : Fin k → Fin q,
      ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) (fun x => P.toPoly.eval x))‖ ≤
        if ∃ i : Fin k, p ∣ (h i).val then (q : ℝ) else 0 := by
    intro h
    have hdeg_eq : P.toPoly.natDegree = P.deg := P.toPoly_natDegree
    have hlin : ∀ x : ℤ,
        iterDiff (fun i => ((h i).val : ℤ)) (fun n => P.toPoly.eval n) x =
          iterDiff (fun i => ((h i).val : ℤ)) (fun n => P.toPoly.eval n) 0 +
            ((D : ℤ) * ∏ i : Fin k, ((h i).val : ℤ)) * x := by
      intro x
      have h1 := iterDiff_poly_eq_linear P.toPoly (by have := P.hdeg; omega)
        (fun i : Fin (P.toPoly.natDegree - 1) => ((h ⟨i.val, by omega⟩).val : ℤ)) x
      -- Convert Fin (P.toPoly.natDegree - 1) to Fin k via hdeg_eq
      have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (g : Fin m₁ → ℤ) (y : ℤ),
          iterDiff g (fun n => P.toPoly.eval n) y =
            iterDiff (fun i : Fin m₂ => g ⟨i.val, hm ▸ i.isLt⟩) (fun n => P.toPoly.eval n) y := by
        intro m₁ m₂ hm g y
        subst hm
        rfl
      have hiter_eq : ∀ y : ℤ,
          iterDiff (fun i : Fin (P.toPoly.natDegree - 1) => ((h ⟨i.val, by omega⟩).val : ℤ))
            (fun n => P.toPoly.eval n) y =
          iterDiff (fun i : Fin k => ((h i).val : ℤ)) (fun n => P.toPoly.eval n) y := by
        intro y
        exact hcast (P.toPoly.natDegree - 1) k (by omega) _ y
      rw [hiter_eq x, hiter_eq 0] at h1
      rw [h1]
      congr 1
      have hprod_eq :
          ∏ i : Fin (P.toPoly.natDegree - 1), ((h ⟨i.val, by omega⟩).val : ℤ) =
          ∏ i : Fin k, ((h i).val : ℤ) := by
        refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j _
          exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hprod_eq, hdeg_eq, P.toPoly_leadingCoeff]
      simp only [D]
      push_cast
      ring
    set c₀ : ℤ := iterDiff (fun i => ((h i).val : ℤ)) (fun n => P.toPoly.eval n) 0
    set slope : ℤ := a * ((D : ℤ) * ∏ i : Fin k, ((h i).val : ℤ))
    have hsum_eq :
        cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) (fun x => P.toPoly.eval x)) =
        e ((a : ℝ) * (c₀ : ℝ) / (q : ℝ)) *
          ∑ r ∈ Finset.range q, e ((r : ℝ) * (slope : ℝ) / (q : ℝ)) := by
      unfold cyclicSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hlin (r : ℤ), ← e_add]
      congr 1
      simp only [slope]
      push_cast
      ring
    rw [hsum_eq, norm_mul, norm_e, one_mul]
    have horth : ∑ r ∈ Finset.range q, e ((r : ℝ) * (slope : ℝ) / (q : ℝ)) =
        if (q : ℤ) ∣ slope then (q : ℂ) else 0 := by
      -- Reuse geometric sum orthogonality directly
      have hqR : (q : ℝ) ≠ 0 := hq_posR.ne'
      by_cases hdvd : (q : ℤ) ∣ slope
      · rw [if_pos hdvd]
        rcases hdvd with ⟨t, ht⟩
        have h1 : ∑ r ∈ Finset.range q, e ((r : ℝ) * (slope : ℝ) / (q : ℝ)) =
            ∑ _r ∈ Finset.range q, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have harg : (r : ℝ) * (slope : ℝ) / (q : ℝ) = ((r * t : ℤ) : ℝ) := by
            rw [ht]
            push_cast
            field_simp [hqR]
          rw [harg, e_int]
        rw [h1]
        simp
      · rw [if_neg hdvd]
        have hmul : ∀ r ∈ Finset.range q,
            e ((r : ℝ) * (slope : ℝ) / (q : ℝ)) = e ((r : ℝ) * ((slope : ℝ) / (q : ℝ))) := by
          intro r _
          congr 1; ring
        rw [Finset.sum_congr rfl hmul]
        apply sum_e_range_eq_zero
        · have harg : (q : ℝ) * ((slope : ℝ) / (q : ℝ)) = (slope : ℝ) := mul_div_cancel₀ _ hqR
          rw [harg, e_int]
        · intro h1
          rw [e_eq_one_iff] at h1
          rcases h1 with ⟨t, ht⟩
          have hs : (slope : ℝ) = ((q : ℤ) * t : ℤ) := by
            have := (div_eq_iff hqR).mp ht
            push_cast; linarith
          exact hdvd ⟨t, by exact_mod_cast hs⟩
    rw [horth]
    by_cases hdvd : (q : ℤ) ∣ slope
    · rw [if_pos hdvd, Complex.norm_natCast]
      have hex : ∃ i : Fin k, p ∣ (h i).val := by
        have hpdvd_slope : (p : ℤ) ∣ slope := dvd_trans (Int.ofNat_dvd.mpr hpq) hdvd
        have hpdvd_nat : p ∣ slope.natAbs := Int.natCast_dvd.mp hpdvd_slope
        have hslope_abs : slope.natAbs = a.natAbs * (D * ∏ i : Fin k, (h i).val) := by
          simp only [slope, Int.natAbs_mul, Int.natAbs_natCast]
          congr 2
          have : (∏ i : Fin k, ((h i).val : ℤ)) = ((∏ i : Fin k, (h i).val : ℕ) : ℤ) := by
            push_cast; rfl
          rw [this, Int.natAbs_natCast]
        rw [hslope_abs] at hpdvd_nat
        have hcop_aD : (a.natAbs * D).Coprime p :=
          (hcop_a.mul_left hcop_D).coprime_dvd_right hpq
        have hpdvd_prod : p ∣ ∏ i : Fin k, (h i).val := by
          rw [← mul_assoc] at hpdvd_nat
          exact (hcop_aD.symm.dvd_of_dvd_mul_left hpdvd_nat)
        have hprime_dvd := (hp.prime.dvd_finsetProd_iff _).mp hpdvd_prod
        rcases hprime_dvd with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      rw [if_pos hex]
    · rw [if_neg hdvd, norm_zero]
      split_ifs <;> positivity
  have hsum_bound :
      ∑ h : Fin k → Fin q,
        ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) (fun x => P.toPoly.eval x))‖ ≤
      (q : ℝ) * ((k : ℝ) * (q : ℝ) ^ k / (p : ℝ)) := by
    calc
      ∑ h : Fin k → Fin q,
          ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) (fun x => P.toPoly.eval x))‖
          ≤ ∑ h : Fin k → Fin q, (if ∃ i : Fin k, p ∣ (h i).val then (q : ℝ) else 0) :=
            Finset.sum_le_sum fun h _ => hinner h
      _ = (((Finset.univ : Finset (Fin k → Fin q)).filter
            (fun h => ∃ i : Fin k, p ∣ (h i).val)).card : ℝ) * (q : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) * (q : ℝ) ^ k / (p : ℝ)) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right (card_filter_exists_dvd_le hpq hp.pos hk) hq_posR.le
      _ = (q : ℝ) * ((k : ℝ) * (q : ℝ) ^ k / (p : ℝ)) := by ring
  have hmain : ‖cyclicSum q a (fun x => P.toPoly.eval x)‖ ^ (2 ^ k) ≤
      (q : ℝ) ^ (2 ^ k) * ((k : ℝ) / (p : ℝ)) := by
    have hexp_ge := two_pow_ge_add_one k
    have hexp : (2 ^ k - k - 1) + 1 + k = 2 ^ k := by omega
    calc
      ‖cyclicSum q a (fun x => P.toPoly.eval x)‖ ^ (2 ^ k)
          ≤ (q : ℝ) ^ (2 ^ k - k - 1) *
              ∑ h : Fin k → Fin q,
                ‖cyclicSum q a (iterDiff (fun i => ((h i).val : ℤ)) (fun x => P.toPoly.eval x))‖ :=
            hweyl
      _ ≤ (q : ℝ) ^ (2 ^ k - k - 1) * ((q : ℝ) * ((k : ℝ) * (q : ℝ) ^ k / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_bound (pow_nonneg hq_posR.le _)
      _ = ((q : ℝ) ^ (2 ^ k - k - 1) * (q : ℝ) * (q : ℝ) ^ k) * ((k : ℝ) / (p : ℝ)) := by ring
      _ = (q : ℝ) ^ (2 ^ k) * ((k : ℝ) / (p : ℝ)) := by
            congr 1
            rw [← pow_succ, ← pow_add, hexp]
  rw [div_pow, div_le_iff₀ (pow_pos hq_posR _)]
  linarith

/-- Combined complete-sum decay for `P = S.toNormalizedPoly hdeg (w !) hL`:
once `w ≥ max d (max c_d a_1)`, for EVERY `q ≥ 2` and `a` coprime to `q`,
`(|S(a, q)| / q)^(2^(d-1)) ≤ (d - 1) / w`. -/
theorem completeSum_decay {f : Polynomial ℤ} (hdeg : 2 ≤ f.natDegree) (S : PositiveShift f)
    {w : ℕ} (hw_deg : f.natDegree ≤ w)
    (hw_top : S.a ⟨f.natDegree, Nat.lt_succ_self _⟩ ≤ w)
    (hw_one : S.a ⟨1, by omega⟩ ≤ w)
    {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : a.natAbs.Coprime q) :
    let P := S.toNormalizedPoly hdeg (Nat.factorial w) (Nat.factorial_pos w)
    (‖completeSum P a q‖ / (q : ℝ)) ^ (2 ^ (P.deg - 1)) ≤
      ((P.deg - 1 : ℕ) : ℝ) / (w : ℝ) := by
  intro P
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p ∣ q := Nat.minFac_dvd q
  by_cases hpw : p ≤ w
  · have hpL : p ∣ P.L := Nat.dvd_factorial hp.pos hpw
    have hzero : completeSum P a q = 0 :=
      completeSum_eq_zero_of_prime_dvd P hq hcop hp hpq hpL
    rw [hzero, norm_zero, zero_div, zero_pow (by positivity)]
    positivity
  · push Not at hpw
    have hcop_D : (Nat.factorial P.deg * P.leadCoeff).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set r := (Nat.factorial P.deg * P.leadCoeff).gcd q |>.minFac
      have hr : r.Prime := Nat.minFac_prime hne
      have hr_dvd_gcd : r ∣ (Nat.factorial P.deg * P.leadCoeff).gcd q := Nat.minFac_dvd _
      have hr_dvd_D : r ∣ Nat.factorial P.deg * P.leadCoeff :=
        dvd_trans hr_dvd_gcd (Nat.gcd_dvd_left _ _)
      have hr_dvd_q : r ∣ q := dvd_trans hr_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hr_ge_p : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hr_dvd_q
      have hr_gt_w : w < r := lt_of_lt_of_le hpw hr_ge_p
      have hlead := S.toNormalizedPoly_leadCoeff hdeg (Nat.factorial w) (Nat.factorial_pos w)
      have hr_le_w : r ≤ w := by
        rw [hlead] at hr_dvd_D
        rcases hr.dvd_mul.mp hr_dvd_D with h1 | h2
        · exact le_trans (hr.dvd_factorial.mp h1) hw_deg
        · rcases hr.dvd_mul.mp h2 with h21 | h22
          · rcases hr.dvd_mul.mp h21 with h211 | h212
            · exact le_trans (Nat.le_of_dvd (S.ha_pos ⟨f.natDegree, Nat.lt_succ_self _⟩ (by dsimp; omega)) h211) hw_top
            · exact le_trans (Nat.le_of_dvd (S.ha_pos _ le_rfl) (hr.dvd_of_dvd_pow h212)) hw_one
          · exact hr.dvd_factorial.mp (hr.dvd_of_dvd_pow h22)
      omega
    have hbound := cyclic_weyl_bound P hq hcop hcop_D hp hpq
    have hw_pos : (0 : ℝ) < (w : ℝ) := by
      have : 1 ≤ w := by omega
      exact_mod_cast this
    have hp_ge_w : (w : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpw.le
    exact hbound.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hw_pos hp_ge_w)

end Erdos439
