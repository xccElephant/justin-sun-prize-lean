module

public import Erdos1122.MRMeanValue

/-!
# Matomäki–Radziwiłł Medium-Frequency Assembly (`mr_medium_t_bound`)

Assembles the full Matomäki–Radziwiłł medium-frequency `L²` estimate on
`E₂ = [-T₁, T₁] \ [-T₀, T₀]` (`T₀ = Y ^ (δ / 16)`, `T₁ = Y / √H`) for
`D(t) = ∑_{n ∈ (Y/2, 4Y]} (∑_{p ∈ P_main, p ∣ n} z p) * n^{-1-it}`
using:
- `selberg_interval_sieve` (`Erdos1122.SelbergSieve`) for the complement `S^c`,
- `ramare_cofactor_decomp` & `prime_power_mvt_product` (`Erdos1122.MRMeanValue`) for `T_1, ..., T_J`,
- `prime_power_mvt_pure` & `pointwise_D_bound_van_der_corput` (`Erdos1122.MRMeanValue`) for `U`.
-/

@[expose] public section

namespace Erdos1122

open scoped BigOperators
open Finset Real MeasureTheory

noncomputable section

/-! ### Section 1: MR Parameter Sequence `(P_j, Q_j, H_j, α_j)` -/

/-- Matomäki–Radziwiłł logarithmic scale `log P_j = j^(4j) * (log H / 4)^(j - 1) * √(log H)`. -/
def mrLogP (H : ℕ) (j : ℕ) : ℝ :=
  ((j : ℝ) ^ (4 * j)) * ((log (H : ℝ) / 4) ^ (j - 1)) * (log (H : ℝ)) ^ ((1 : ℝ) / 2)

/-- Matomäki–Radziwiłł logarithmic scale `log Q_j = j^(4j + 2) * (log H / 4)^j`. -/
def mrLogQ (H : ℕ) (j : ℕ) : ℝ :=
  ((j : ℝ) ^ (4 * j + 2)) * ((log (H : ℝ) / 4) ^ j)

/-- Upper threshold `P_j = exp (mrLogP H j)`. -/
def mrP (H : ℕ) (j : ℕ) : ℝ := Real.exp (mrLogP H j)

/-- Upper threshold `Q_j = exp (mrLogQ H j)`. -/
def mrQ (H : ℕ) (j : ℕ) : ℝ := Real.exp (mrLogQ H j)

/-- Step resolution `H_j = j^2 * (⌈P_1^(α₀/4)⌉₊ + 4)`. -/
def mrHStep (α₀ : ℝ) (H : ℕ) (j : ℕ) : ℕ :=
  j ^ 2 * (⌈(mrP H 1) ^ (α₀ / 4)⌉₊ + 4)

/-- Increasing exponent `α_j = α₀ / 2 + (α₀ / 8) * ∑_{i=1}^j 1 / i^2`. -/
def mrAlpha (α₀ : ℝ) (j : ℕ) : ℝ :=
  α₀ / 2 + (α₀ / 8) * ∑ i ∈ Icc 1 j, (1 : ℝ) / (i : ℝ) ^ 2

/-- Elementary bound `log x ≤ x ^ (1/4) * 4` for `x ≥ 1`. -/
lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith
  have h1 : log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
  rw [Real.log_rpow hx_pos] at h1
  linarith

/-- Elementary bound `n! ≤ n ^ n` for all `n ≥ 1`. -/
lemma factorial_le_pow_self (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

/-- Key inequalities for the MR parameter sequence whenever `log H` is large enough in terms of `α₀`. -/
lemma mr_params_basic {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 100)
    {H : ℕ} (hlogH : ((10 ^ 4 / α₀ : ℝ) ^ (4 : ℕ)) ≤ log (H : ℝ)) :
    (∀ j : ℕ, 1 ≤ j →
      mrLogP H j / mrLogQ H j = (4 / (log (H : ℝ)) ^ ((1 : ℝ) / 2)) / (j : ℝ) ^ 2) ∧
    (∀ j : ℕ, 1 ≤ j → 4 ≤ mrLogP H j ∧ mrLogP H j < mrLogQ H j) ∧
    (∀ j : ℕ, 2 ≤ j → (j : ℝ) ^ 2 * mrLogP H 1 * mrLogQ H (j - 1) ≤ mrLogP H j) ∧
    (∀ j : ℕ, 2 ≤ j → log (mrLogQ H j) ≤ (α₀ / (64 * (j : ℝ) ^ 2)) * mrLogP H (j - 1)) ∧
    (∀ j : ℕ, 1 ≤ j → 5 * α₀ / 8 ≤ mrAlpha α₀ j ∧ mrAlpha α₀ j ≤ 3 * α₀ / 4) ∧
    (∀ j : ℕ, 2 ≤ j → mrAlpha α₀ j - mrAlpha α₀ (j - 1) = α₀ / (8 * (j : ℝ) ^ 2)) := by
  have h104_ge : (10 ^ 6 : ℝ) ≤ 10 ^ 4 / α₀ := by
    rw [le_div_iff₀ hα₀_pos]; nlinarith
  have hlogH_ge : (10 ^ 12 : ℝ) ≤ log (H : ℝ) := by
    have h1 : (10 ^ 6 : ℝ) ^ (4 : ℕ) ≤ (10 ^ 4 / α₀ : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) h104_ge 4
    have h2 : (10 ^ 12 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (4 : ℕ) := by norm_num
    linarith
  have hlogH_pos : 0 < log (H : ℝ) := by linarith
  have hq14_ge : 10 ^ 4 / α₀ ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hlogH (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have h4 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by norm_num
    rw [h4, Real.rpow_one] at h1; exact h1
  have hsqrt_eq : (log (H : ℝ)) ^ ((1 : ℝ) / 2) = (log (H : ℝ)) ^ ((1 : ℝ) / 4) * (log (H : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hlogH_pos]; norm_num
  have hsqrt_ge : 10 ^ 4 / α₀ ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h1 : (1 : ℝ) ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 4) := by linarith
    rw [hsqrt_eq]; nlinarith
  have hsqrt_ge1000 : (10000 : ℝ) ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by linarith
  have hlogP1 : mrLogP H 1 = (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
    dsimp [mrLogP]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Ratio `mrLogP H j / mrLogQ H j = (4 / √(log H)) / j^2`
    intro j hj
    dsimp [mrLogP, mrLogQ]
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    have hq0 : log (H : ℝ) / 4 ≠ 0 := by positivity
    have hpow_j : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by rw [pow_add]
    have hpow_q : (log (H : ℝ) / 4) ^ j = (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ) / 4) := by
      rw [← pow_succ, Nat.sub_add_cancel hj]
    have hsq : log (H : ℝ) = (log (H : ℝ)) ^ ((1 : ℝ) / 2) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hlogH_pos]; norm_num
    rw [hpow_j, hpow_q]
    have hne1 : (j : ℝ) ^ (4 * j) ≠ 0 := pow_ne_zero _ hj0
    have hne2 : (log (H : ℝ) / 4) ^ (j - 1) ≠ 0 := pow_ne_zero _ hq0
    have hne3 : (log (H : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlogH_pos _).ne'
    field_simp [hne1, hne2, hne3, hj0]
    nlinarith [hsq]
  · -- (2) `4 ≤ mrLogP H j < mrLogQ H j`
    intro j hj
    have h1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ (by exact_mod_cast hj)
    have h2 : (1 : ℝ) ≤ (log (H : ℝ) / 4) ^ (j - 1) := one_le_pow₀ (by linarith)
    have hlo : (10000 : ℝ) ≤ mrLogP H j := by
      dsimp [mrLogP]
      have h12 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) * (log (H : ℝ) / 4) ^ (j - 1) :=
        one_le_mul_of_one_le_of_one_le h1 h2
      calc (10000 : ℝ) ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2) := hsqrt_ge1000
        _ ≤ ((j : ℝ) ^ (4 * j) * (log (H : ℝ) / 4) ^ (j - 1)) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) :=
            le_mul_of_one_le_left (by positivity) h12
    have hlt : mrLogP H j < mrLogQ H j := by
      dsimp [mrLogP, mrLogQ]
      have hpow_j : (j : ℝ) ^ (4 * j) ≤ (j : ℝ) ^ (4 * j + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hj) (by omega)
      have hpow_q : (log (H : ℝ) / 4) ^ j = (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ) / 4) := by
        rw [← pow_succ, Nat.sub_add_cancel hj]
      have hlt_sq : (log (H : ℝ)) ^ ((1 : ℝ) / 2) < log (H : ℝ) / 4 := by
        have hsq : log (H : ℝ) = (log (H : ℝ)) ^ ((1 : ℝ) / 2) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hlogH_pos]; norm_num
        nlinarith
      rw [hpow_q, ← mul_assoc]
      have h1 : (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) <
          (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ) / 4) :=
        mul_lt_mul_of_pos_left hlt_sq (by positivity)
      calc (j : ℝ) ^ (4 * j) * (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2)
          = (j : ℝ) ^ (4 * j) * ((log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
        _ < (j : ℝ) ^ (4 * j) * ((log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ) / 4)) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ ≤ (j : ℝ) ^ (4 * j + 2) * ((log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hpow_j (by positivity)
        _ = (j : ℝ) ^ (4 * j + 2) * (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ) / 4) := by ring
    exact ⟨by linarith, hlt⟩
  · -- (3) `j^2 * mrLogP H 1 * mrLogQ H (j - 1) ≤ mrLogP H j` for `j ≥ 2`
    intro j hj
    rw [hlogP1]; dsimp [mrLogP, mrLogQ]
    have h1 : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    have hpow : (j : ℝ) ^ 2 * ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) ≤ (j : ℝ) ^ (4 * j) := by
      have hexp : 4 * (j - 1) + 2 + 2 = 4 * j := by omega
      calc (j : ℝ) ^ 2 * ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)
          ≤ (j : ℝ) ^ 2 * (j : ℝ) ^ (4 * (j - 1) + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _) (sq_nonneg _)
        _ = (j : ℝ) ^ (2 + (4 * (j - 1) + 2)) := (pow_add _ _ _).symm
        _ = (j : ℝ) ^ (4 * j) := by congr 1; omega
    have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2))
    linarith [show (j : ℝ) ^ 2 * (log (H : ℝ)) ^ ((1 : ℝ) / 2) *
        (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * (log (H : ℝ) / 4) ^ (j - 1)) =
        ((j : ℝ) ^ 2 * ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)) *
        ((log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2)) by ring,
      show (j : ℝ) ^ (4 * j) * (log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) =
        (j : ℝ) ^ (4 * j) * ((log (H : ℝ) / 4) ^ (j - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2)) by ring]
  · -- (4) `log (mrLogQ H j) ≤ (α₀ / (64 * j^2)) * mrLogP H (j - 1)` for `j ≥ 2`
    intro j hj
    dsimp [mrLogQ, mrLogP]
    have hj_pos : (0 : ℝ) < j := by positivity
    have hlog_eq : log (((j : ℝ) ^ (4 * j + 2)) * ((log (H : ℝ) / 4) ^ j)) =
        ((4 * j + 2 : ℕ) : ℝ) * log (j : ℝ) + (j : ℝ) * log (log (H : ℝ) / 4) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hlog_eq]
    have hlog_j : log (j : ℝ) ≤ (j : ℝ) := (Real.log_le_sub_one_of_pos hj_pos).trans (by linarith)
    have hlog_q : log (log (H : ℝ) / 4) ≤ 4 * (log (H : ℝ)) ^ ((1 : ℝ) / 4) := by
      calc log (log (H : ℝ) / 4) ≤ log (log (H : ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ ≤ 4 * (log (H : ℝ)) ^ ((1 : ℝ) / 4) := log_le_four_rpow_quarter (by linarith)
    have h6j2 : ((4 * j + 2 : ℕ) : ℝ) * log (j : ℝ) ≤ 6 * (j : ℝ) ^ 2 := by
      have h1 : ((4 * j + 2 : ℕ) : ℝ) ≤ 6 * (j : ℝ) := by push_cast; linarith [show (2 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
      calc ((4 * j + 2 : ℕ) : ℝ) * log (j : ℝ) ≤ (6 * (j : ℝ)) * (j : ℝ) :=
            mul_le_mul h1 hlog_j (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j))) (by positivity)
        _ = 6 * (j : ℝ) ^ 2 := by ring
    have hq_term : (j : ℝ) * log (log (H : ℝ) / 4) ≤ 4 * (j : ℝ) * (log (H : ℝ)) ^ ((1 : ℝ) / 4) := by
      have := mul_le_mul_of_nonneg_left hlog_q hj_pos.le; linarith
    -- Split `j = 2` vs `j ≥ 3`!
    rcases eq_or_lt_of_le hj with rfl | hj3
    · -- `j = 2`: LHS `≤ 24 + 8 * (log H)^(1/4)`, RHS `= (α₀ / 256) * √(log H)`!
      have h1 : (24 : ℝ) ≤ (α₀ / 512) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ α₀ / 512)
        have heq : (α₀ / 512) * (10 ^ 4 / α₀) = 10 ^ 4 / 512 := by field_simp [hα₀_pos.ne']
        -- Wait: `10^4 / 512 = 19.5 < 24`! Use `hsqrt_ge` squared: `(log H)^(1/2) = ((log H)^(1/4))^2 ≥ (10^4 / α₀) * 10^6`!
        have hsq_big : 10 ^ 10 / α₀ ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [hsqrt_eq]
          have := mul_le_mul hq14_ge (h104_ge.trans hq14_ge) (by positivity) (by positivity)
          linarith [show (10 ^ 4 / α₀) * (10 ^ 6 : ℝ) = 10 ^ 10 / α₀ by ring]
        have hmul2 := mul_le_mul_of_nonneg_left hsq_big (by positivity : 0 ≤ α₀ / 512)
        have heq2 : (α₀ / 512) * (10 ^ 10 / α₀) = 10 ^ 10 / 512 := by field_simp [hα₀_pos.ne']
        linarith
      have h2 : 8 * (log (H : ℝ)) ^ ((1 : ℝ) / 4) ≤ (α₀ / 512) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [hsqrt_eq]
        have hmul := mul_le_mul_of_nonneg_right hq14_ge (by positivity : 0 ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 4))
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ α₀ / 512)
        have heq : (α₀ / 512) * ((10 ^ 4 / α₀) * (log (H : ℝ)) ^ ((1 : ℝ) / 4)) =
            (10 ^ 4 / 512) * (log (H : ℝ)) ^ ((1 : ℝ) / 4) := by field_simp [hα₀_pos.ne']
        have hpos : 0 ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
        linarith
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_zero, mul_one] at h6j2 hq_term ⊢
      norm_num at h6j2 hq_term
      have hrhs_eq : α₀ / (64 * (2 : ℝ) ^ 2) * (((1 : ℕ) : ℝ) ^ 4 * (log (H : ℝ)) ^ ((1 : ℝ) / 2)) =
          (α₀ / 512) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) + (α₀ / 512) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
        push_cast; ring
      rw [hrhs_eq]; linarith
    · -- `j ≥ 3`: `(j - 1)^(4(j-1)) ≥ (j - 1)^8 ≥ j^4` and `(log H / 4)^(j - 2) ≥ log H / 4 ≥ (log H)^(1/2) * 1000`!
      have hjm1_ge2 : 2 ≤ j - 1 := by omega
      have hpow_j : (j : ℝ) ^ 4 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := by
        have h4 : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := by
          have hjR : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; nlinarith
        calc (j : ℝ) ^ 4 ≤ (((j - 1 : ℕ) : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ hj_pos.le h4 4
          _ = ((j - 1 : ℕ) : ℝ) ^ (8 : ℕ) := by rw [← pow_mul]
          _ ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ j - 1)) (by omega)
      have hq_pow : (log (H : ℝ) / 4) ≤ (log (H : ℝ) / 4) ^ (j - 1 - 1) := by
        calc (log (H : ℝ) / 4) = (log (H : ℝ) / 4) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (log (H : ℝ) / 4) ^ (j - 1 - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have hRHS_ge : (α₀ / 64) * (j : ℝ) ^ 2 * (log (H : ℝ) / 4) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) ≤
          (α₀ / (64 * (j : ℝ) ^ 2)) * (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) *
            (log (H : ℝ) / 4) ^ (j - 1 - 1) * (log (H : ℝ)) ^ ((1 : ℝ) / 2)) := by
        have h1 : (j : ℝ) ^ 4 * (log (H : ℝ) / 4) ≤
            ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * (log (H : ℝ) / 4) ^ (j - 1 - 1) :=
          mul_le_mul hpow_j hq_pow (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2))
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ α₀ / (64 * (j : ℝ) ^ 2))
        have heq : (α₀ / (64 * (j : ℝ) ^ 2)) * ((j : ℝ) ^ 4 * (log (H : ℝ) / 4) * (log (H : ℝ)) ^ ((1 : ℝ) / 2)) =
            (α₀ / 64) * (j : ℝ) ^ 2 * (log (H : ℝ) / 4) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
          field_simp [hj_pos.ne']
        linarith
      have h1_le : 6 * (j : ℝ) ^ 2 + 4 * (j : ℝ) * (log (H : ℝ)) ^ ((1 : ℝ) / 4) ≤
          (α₀ / 64) * (j : ℝ) ^ 2 * (log (H : ℝ) / 4) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
        have h_big : 10 ≤ (α₀ / 64) * (log (H : ℝ) / 4) := by
          have h1 : (10 ^ 4 / α₀) ≤ log (H : ℝ) / 4 := by
            have : (10 ^ 4 / α₀) ^ (2 : ℕ) ≤ log (H : ℝ) := by
              calc (10 ^ 4 / α₀) ^ (2 : ℕ) ≤ (10 ^ 4 / α₀) ^ (4 : ℕ) :=
                    pow_le_pow_right₀ (by linarith) (by norm_num)
                _ ≤ log (H : ℝ) := hlogH
            have h106 : (10 ^ 6 : ℝ) ≤ 10 ^ 4 / α₀ := h104_ge
            nlinarith
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α₀ / 64)
          have heq : (α₀ / 64) * (10 ^ 4 / α₀) = 10 ^ 4 / 64 := by field_simp [hα₀_pos.ne']
          linarith
        have h14_le12 : (log (H : ℝ)) ^ ((1 : ℝ) / 4) ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hj_le_j2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast (by omega : 1 ≤ j)]
        have h1_le12 : (1 : ℝ) ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by linarith
        have hLHS_le : 6 * (j : ℝ) ^ 2 + 4 * (j : ℝ) * (log (H : ℝ)) ^ ((1 : ℝ) / 4) ≤
            10 * (j : ℝ) ^ 2 * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
          have ha : 6 * (j : ℝ) ^ 2 ≤ 6 * (j : ℝ) ^ 2 * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by nlinarith
          have hb : 4 * (j : ℝ) * (log (H : ℝ)) ^ ((1 : ℝ) / 4) ≤ 4 * (j : ℝ) ^ 2 * (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
            have := mul_le_mul hj_le_j2 h14_le12 (by positivity) (by positivity)
            linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_right h_big (by positivity : 0 ≤ (j : ℝ) ^ 2 * (log (H : ℝ)) ^ ((1 : ℝ) / 2))
        linarith [show (α₀ / 64) * (log (H : ℝ) / 4) * ((j : ℝ) ^ 2 * (log (H : ℝ)) ^ ((1 : ℝ) / 2)) =
          (α₀ / 64) * (j : ℝ) ^ 2 * (log (H : ℝ) / 4) * (log (H : ℝ)) ^ ((1 : ℝ) / 2) by ring]
      linarith
  · -- (5) `5 α₀ / 8 ≤ mrAlpha α₀ j ≤ 3 α₀ / 4`
    intro j hj
    dsimp [mrAlpha]
    have h1 : (1 : ℝ) ≤ ∑ i ∈ Icc 1 j, (1 : ℝ) / (i : ℝ) ^ 2 := by
      have hmem : 1 ∈ Icc 1 j := mem_Icc.2 ⟨le_rfl, hj⟩
      have := Finset.single_le_sum (f := fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2) (fun _ _ => by positivity) hmem
      simpa using this
    have h2 : ∑ i ∈ Icc 1 j, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 := sum_inv_sq_Icc_le_two j
    exact ⟨by nlinarith only [hα₀_pos, h1], by nlinarith only [hα₀_pos, h2]⟩
  · -- (6) `mrAlpha α₀ j - mrAlpha α₀ (j - 1) = α₀ / (8 * j^2)` for `j ≥ 2`
    intro j hj
    dsimp [mrAlpha]
    have hsplit : Icc 1 j = insert j (Icc 1 (j - 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnot : j ∉ Icc 1 (j - 1) := by simp only [mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]; ring

/-! ### Section 2: Complement `S^c` Bound via `selberg_interval_sieve` + `dirichlet_mvt_continuous` -/

/-- **Complement `S^c` `L²`-Bound**:
Let `P_main = {p ≤ Y^(1-δ) prime | p > 4 √Y}`, and for `j ∈ Icc 1 J` let `2 ≤ P_j < Q_j` with
`Q_j ^ 300 ≤ 4 * Y ^ δ`. Let `S(k)` hold iff `k` has a prime factor in `(P_j, Q_j]` for EVERY
`j ∈ Icc 1 J`. Then for `T₁ ≤ Y` and `|z p| ≤ L`:
`∫ t in Icc (-T₁) T₁, ‖D_{S^c}(t)‖^2 ≤ 10^4 * (2 * exp 64 + 1) * L^2 * (log 2 + 2) * ∑_{j=1}^J (log P_j / log Q_j)`. -/
lemma mr_complement_S_bound
    {Y L T₁ δ : ℝ} (hY : max 10000 (Real.exp 64) ≤ Y) (hL : 0 ≤ L) (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ Y)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    {J : ℕ} (P Q : ℕ → ℝ)
    (hPQ : ∀ j ∈ Icc 1 J, 2 ≤ P j ∧ P j < Q j ∧ (Q j) ^ (300 : ℕ) ≤ 4 * Y ^ δ)
    {z : ℕ → ℝ} (hz : ∀ p : ℕ, p.Prime → |z p| ≤ L) :
    let P_main : Finset ℕ := (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p : ℕ => 4 * √Y < (p : ℝ))
    let primes_j : ℕ → Finset ℕ := fun j => (Nat.primesLE ⌊Q j⌋₊).filter (fun q : ℕ => P j < (q : ℝ))
    let S : ℕ → Prop := fun k => ∀ j ∈ Icc 1 J, ∃ q ∈ primes_j j, q ∣ k
    let c_Sc : ℕ → ℂ := fun n =>
      ∑ p ∈ P_main, if p ∣ n ∧ ¬ S (n / p) then (z p : ℂ) else 0
    let D_Sc : ℝ → ℂ := fun t =>
      ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊, c_Sc n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    ∫ t in Set.Icc (-T₁) T₁, ‖D_Sc t‖ ^ 2 ≤
      3200 * (2 * Real.exp 64 + 1) * (log 2 + 2) * L ^ 2 *
        ∑ j ∈ Icc 1 J, log (P j) / log (Q j) := by
  intro P_main primes_j S c_Sc D_Sc
  have hY10000 : (10000 : ℝ) ≤ Y := (le_max_left _ _).trans hY
  have hY_pos : 0 < Y := by linarith
  have hPm_prime : ∀ p ∈ P_main, p.Prime := fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  have hPm_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ) := fun p hp => (mem_filter.1 hp).2
  -- Rewrite `D_Sc t` as `∑ n ∈ Ioc 0 ⌊4 Y⌋₊, a n * n ^ (-i t)` and apply `dirichlet_mvt_continuous`!
  set N : ℕ := ⌊4 * Y⌋₊
  let a : ℕ → ℂ := fun n => if n ∈ Ioc ⌊Y / 2⌋₊ N then c_Sc n / (n : ℂ) else 0
  have hD_eq : ∀ t : ℝ, D_Sc t = ∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro t
    have hsub : Ioc ⌊Y / 2⌋₊ N ⊆ Ioc 0 N := fun n hn =>
      mem_Ioc.2 ⟨by have := (mem_Ioc.1 hn).1; omega, (mem_Ioc.1 hn).2⟩
    rw [← Finset.sum_subset hsub (fun n _ hn2 => by dsimp [a]; simp [hn2])]
    dsimp [D_Sc]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := by have := (mem_Ioc.1 hn).1; omega
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hsplit : ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (n : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_posR.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_posR.ne'),
        show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-(Complex.I * (t : ℂ))) by ring,
        mul_add, Complex.exp_add, ← Complex.ofReal_log hn_posR.le,
        show ((log (n : ℝ) : ℂ)) * (-(1 : ℂ)) = ((-log (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hn_posR]
      simp [div_eq_mul_inv, mul_comm]
    dsimp [a]; simp only [hn, ite_true]; rw [hsplit]; ring
  have hmvt := dirichlet_mvt_continuous a N hT₁_pos
  have hcongr : ∀ t : ℝ, ‖D_Sc t‖ ^ 2 = ‖∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 :=
    fun t => by rw [hD_eq t]
  simp_rw [hcongr]
  -- Bound `∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2` via `selberg_interval_sieve`!
  set Bad : Finset ℕ := (Ioc ⌊Y / 2⌋₊ N).filter (fun n => ∃ p ∈ P_main, p ∣ n ∧ ¬ S (n / p))
  have ha_zero : ∀ n ∈ Ioc 0 N, n ∉ Bad → a n = 0 := by
    intro n _ hn_not
    by_cases hn_in : n ∈ Ioc ⌊Y / 2⌋₊ N
    · have hnone : ∀ p ∈ P_main, ¬ (p ∣ n ∧ ¬ S (n / p)) := fun p hp h =>
        hn_not (mem_filter.2 ⟨hn_in, p, hp, h⟩)
      have hc0 : c_Sc n = 0 := Finset.sum_eq_zero fun p hp => by simp [hnone p hp]
      dsimp [a]; simp [hn_in, hc0]
    · dsimp [a]; simp [hn_in]
  have ha_bd : ∀ n ∈ Bad, ‖a n‖ ^ 2 ≤ 4 * L ^ 2 / Y ^ 2 := by
    intro n hn
    have hn_in := (mem_filter.1 hn).1
    have hn_gt : Y / 2 < (n : ℝ) := (Nat.floor_lt (by positivity)).1 (mem_Ioc.1 hn_in).1
    have hn_pos : 0 < n := by have := (mem_Ioc.1 hn_in).1; omega
    have hn_hi : (n : ℝ) ≤ 16 * Y :=
      ((by exact_mod_cast (mem_Ioc.1 hn_in).2 : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by positivity))).trans (by linarith)
    have hcard := card_large_prime_divisors_le_one (by linarith : 1 ≤ Y) hPm_prime hPm_lo hn_pos hn_hi
    have hc_le : ‖c_Sc n‖ ≤ L := by
      dsimp [c_Sc]; rw [← Finset.sum_filter]
      calc ‖∑ p ∈ P_main.filter (fun p => p ∣ n ∧ ¬ S (n / p)), (z p : ℂ)‖
          ≤ ∑ p ∈ P_main.filter (fun p => p ∣ n ∧ ¬ S (n / p)), ‖(z p : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ P_main.filter (fun p => p ∣ n ∧ ¬ S (n / p)), L := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hz p (hPm_prime p (mem_filter.1 hp).1)
        _ = ((P_main.filter (fun p => p ∣ n ∧ ¬ S (n / p))).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * L := mul_le_mul_of_nonneg_right (by
            have hsub : P_main.filter (fun p => p ∣ n ∧ ¬ S (n / p)) ⊆ P_main.filter (fun p => p ∣ n) :=
              fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2.1⟩
            exact_mod_cast (Finset.card_le_card hsub).trans hcard) hL
        _ = L := one_mul L
    have ha_norm : ‖a n‖ = ‖c_Sc n‖ / (n : ℝ) := by
      dsimp [a]; simp only [hn_in, ite_true, norm_div, Complex.norm_natCast]
    rw [ha_norm, div_pow]
    calc ‖c_Sc n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ L ^ 2 / (Y / 2) ^ 2 := div_le_div₀ (sq_nonneg _)
          (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) (by positivity) (pow_le_pow_left₀ (by positivity) hn_gt.le 2)
      _ = 4 * L ^ 2 / Y ^ 2 := by ring
  -- Count `#Bad` via union over `j ∈ Icc 1 J` and `p ∈ P_main`, applying `selberg_interval_sieve`!
  have hBad_card : (Bad.card : ℝ) ≤
      (2 * Real.exp 64 + 1) * (4 * Y) * (log 2 + 2) * ∑ j ∈ Icc 1 J, log (P j) / log (Q j) := by
    have hsub_biU : Bad ⊆ (Icc 1 J).biUnion (fun j => P_main.biUnion (fun p =>
        ((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).image (fun k => p * k))) := by
      intro n hn
      obtain ⟨hn_Ioc, p, hp, hpn, hnotS⟩ := mem_filter.1 hn
      dsimp [S] at hnotS; push Not at hnotS
      obtain ⟨j, hj, hnoq⟩ := hnotS
      refine Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ?_⟩⟩
      have hp_pos : 0 < p := (hPm_prime p hp).pos
      have hn_pos : 0 < n := by have := (mem_Ioc.1 hn_Ioc).1; omega
      have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp_pos
      have hnp_le : n / p ≤ ⌊4 * Y / (p : ℝ)⌋₊ := by
        refine (Nat.le_floor_iff (by positivity)).2 ?_
        have h1 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
        have h2 : (n : ℝ) ≤ 4 * Y :=
          (by exact_mod_cast (mem_Ioc.1 hn_Ioc).2 : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by positivity))
        exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
      exact ⟨n / p, mem_filter.2 ⟨mem_Ioc.2 ⟨hnp_pos, hnp_le⟩, hnoq⟩, Nat.mul_div_cancel' hpn⟩
    have hcard_le : Bad.card ≤ ∑ j ∈ Icc 1 J, ∑ p ∈ P_main,
        ((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).card := by
      calc Bad.card ≤ ((Icc 1 J).biUnion (fun j => P_main.biUnion (fun p =>
            ((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).image (fun k => p * k)))).card :=
            Finset.card_le_card hsub_biU
        _ ≤ ∑ j ∈ Icc 1 J, (P_main.biUnion (fun p =>
            ((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).image (fun k => p * k))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Icc 1 J, ∑ p ∈ P_main,
            (((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).image (fun k => p * k)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Icc 1 J, ∑ p ∈ P_main,
            ((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
    -- Apply `selberg_interval_sieve` to each `(j, p)`!
    have hsieve_jp : ∀ j ∈ Icc 1 J, ∀ p ∈ P_main,
        (((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).card : ℝ) ≤
        (2 * Real.exp 64 + 1) * (4 * Y / (p : ℝ)) * (log (P j) / log (Q j)) := by
      intro j hj p hp
      obtain ⟨hPj2, hPjQj, hQj300⟩ := hPQ j hj
      have hp_le : (p : ℝ) ≤ Y ^ (1 - δ) :=
        (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1 : (p : ℝ) ≤ (⌊Y ^ (1 - δ)⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have h4Yp : 4 * Y ^ δ ≤ 4 * Y / (p : ℝ) := by
        have hd := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * Y) (by exact_mod_cast (hPm_prime p hp).pos) hp_le
        have heq : 4 * Y / Y ^ (1 - δ) = 4 * Y ^ δ := by
          rw [mul_div_assoc]; congr 1; nth_rw 1 [← Real.rpow_one Y]; rw [← Real.rpow_sub hY_pos]; ring_nf
        rwa [heq] at hd
      have hsel := selberg_interval_sieve hPj2 hPjQj (hQj300.trans h4Yp)
      have hfilt_eq : (Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k) =
          (Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ (Nat.primesLE ⌊Q j⌋₊).filter (fun q : ℕ => P j < (q : ℝ)), ¬ q ∣ k) := rfl
      simpa [hfilt_eq] using hsel
    have hsum_inv_P : ∑ p ∈ P_main, (1 : ℝ) / (p : ℝ) ≤ log 2 + 2 := by
      have hsub : P_main ⊆ (Nat.primesLE ⌊Y⌋₊).filter (fun p : ℕ => √Y < (p : ℝ)) := by
        intro p hp
        have hp_mem := Nat.mem_primesLE.1 (mem_filter.1 hp).1
        refine mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hp_mem.1.trans (Nat.floor_mono ?_), hp_mem.2⟩,
          by linarith [hPm_lo p hp, Real.sqrt_nonneg Y]⟩
        calc Y ^ (1 - δ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = Y := Real.rpow_one Y
      have hsq_ge2 : (2 : ℝ) ≤ √Y := by rw [Real.le_sqrt (by norm_num) hY_pos.le]; linarith
      have hsq_le : √Y ≤ Y := by rw [Real.sqrt_le_left hY_pos.le]; nlinarith
      have hm := mertens_second_Ioc hsq_ge2 hsq_le
      have hlog_ratio : log (log Y / log (√Y)) = log 2 := by
        rw [Real.log_sqrt hY_pos.le]
        have hl : 0 < log Y := Real.log_pos (by linarith)
        rw [show log Y / (log Y / 2) = 2 by field_simp [hl.ne']]
      have herr_le : 32 / log (√Y) ≤ 2 := by
        have hlogY : (64 : ℝ) ≤ log Y := by
          have h1 : Real.exp 64 ≤ Y := (le_max_right _ _).trans hY
          have h2 := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at h2
        rw [Real.log_sqrt hY_pos.le, div_le_iff₀ (by positivity)]; linarith
      calc ∑ p ∈ P_main, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p : ℕ => √Y < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ log (log Y / log (√Y)) + 32 / log (√Y) := by linarith [(abs_le.1 hm).2]
        _ ≤ log 2 + 2 := by rw [hlog_ratio]; linarith
    have hcardR : (Bad.card : ℝ) ≤ ∑ j ∈ Icc 1 J, ∑ p ∈ P_main,
        (((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).card : ℝ) := by
      have : (Bad.card : ℝ) ≤ ((∑ j ∈ Icc 1 J, ∑ p ∈ P_main,
          ((Ioc 0 ⌊4 * Y / (p : ℝ)⌋₊).filter (fun k => ∀ q ∈ primes_j j, ¬ q ∣ k)).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      simpa [Nat.cast_sum] using this
    calc (Bad.card : ℝ)
        ≤ ∑ j ∈ Icc 1 J, ∑ p ∈ P_main, (2 * Real.exp 64 + 1) * (4 * Y / (p : ℝ)) * (log (P j) / log (Q j)) :=
          hcardR.trans (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => hsieve_jp j hj p hp)
      _ = (2 * Real.exp 64 + 1) * (4 * Y) * (∑ p ∈ P_main, (1 : ℝ) / (p : ℝ)) *
          ∑ j ∈ Icc 1 J, log (P j) / log (Q j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (2 * Real.exp 64 + 1) * (4 * Y) * (log 2 + 2) * ∑ j ∈ Icc 1 J, log (P j) / log (Q j) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_inv_P (by positivity)) ?_
          refine Finset.sum_nonneg fun j hj => div_nonneg ?_ ?_
          · exact Real.log_nonneg (by linarith [(hPQ j hj).1])
          · exact Real.log_nonneg (by linarith [(hPQ j hj).1, (hPQ j hj).2.1])
  have hBad_sub : Bad ⊆ Ioc 0 N := fun n hn =>
    mem_Ioc.2 ⟨by have := (mem_Ioc.1 (mem_filter.1 hn).1).1; omega, (mem_Ioc.1 (mem_filter.1 hn).1).2⟩
  have hsum_a : ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 ≤
      16 * (2 * Real.exp 64 + 1) * (log 2 + 2) * L ^ 2 / Y * ∑ j ∈ Icc 1 J, log (P j) / log (Q j) := by
    rw [← Finset.sum_subset hBad_sub (fun n hn1 hn2 => by rw [ha_zero n hn1 hn2]; simp)]
    calc ∑ n ∈ Bad, ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Bad, (4 * L ^ 2 / Y ^ 2) := Finset.sum_le_sum ha_bd
      _ = (Bad.card : ℝ) * (4 * L ^ 2 / Y ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * Real.exp 64 + 1) * (4 * Y) * (log 2 + 2) * ∑ j ∈ Icc 1 J, log (P j) / log (Q j)) * (4 * L ^ 2 / Y ^ 2) :=
          mul_le_mul_of_nonneg_right hBad_card (by positivity)
      _ = 16 * (2 * Real.exp 64 + 1) * (log 2 + 2) * L ^ 2 / Y * ∑ j ∈ Icc 1 J, log (P j) / log (Q j) := by
          field_simp [hY_pos.ne']; ring
  have hTN : 40 * (T₁ + (N : ℝ)) ≤ 200 * Y := by
    have hN4 : (N : ℝ) ≤ 4 * Y := Nat.floor_le (by positivity)
    linarith
  calc ∫ t in Set.Icc (-T₁) T₁, ‖∑ n ∈ Ioc 0 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2
      ≤ 40 * (T₁ + (N : ℝ)) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := hmvt
    _ ≤ (200 * Y) * (16 * (2 * Real.exp 64 + 1) * (log 2 + 2) * L ^ 2 / Y *
          ∑ j ∈ Icc 1 J, log (P j) / log (Q j)) :=
        mul_le_mul hTN hsum_a (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 3200 * (2 * Real.exp 64 + 1) * (log 2 + 2) * L ^ 2 *
          ∑ j ∈ Icc 1 J, log (P j) / log (Q j) := by field_simp [hY_pos.ne']; ring

/-! ### Section 3: Bounds on `T_1`, `T_j` (`2 ≤ j ≤ J`), and `U` -/

/-- Helper: `‖b_m m‖ ≤ L` for the Ramaré cofactor weight `b_m` whenever `m ≤ 16 Y`. -/
lemma mr_bm_norm_le {Y L : ℝ} (hY : 1 ≤ Y) (hL : 0 ≤ L)
    {P_main primes_PQ : Finset ℕ} (hPm_prime : ∀ p ∈ P_main, p.Prime)
    (hPm_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ))
    {z : ℕ → ℝ} (hz : ∀ p ∈ P_main, |z p| ≤ L)
    (S_other : ℕ → Prop) [DecidablePred S_other]
    {m : ℕ} (hm_pos : 0 < m) (hm_hi : (m : ℝ) ≤ 16 * Y) :
    ‖∑ p ∈ P_main, if p ∣ m ∧ S_other (m / p)
        then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (m / p))).card + 1 : ℕ) : ℂ)
        else 0‖ ≤ L := by
  have hcard := card_large_prime_divisors_le_one hY hPm_prime hPm_lo hm_pos hm_hi
  rw [← Finset.sum_filter]
  calc ‖∑ p ∈ P_main.filter (fun p => p ∣ m ∧ S_other (m / p)),
          (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (m / p))).card + 1 : ℕ) : ℂ)‖
      ≤ ∑ p ∈ P_main.filter (fun p => p ∣ m ∧ S_other (m / p)),
          ‖(z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (m / p))).card + 1 : ℕ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P_main.filter (fun p => p ∣ m ∧ S_other (m / p)), L := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
        have hden : (1 : ℝ) ≤ (((primes_PQ.filter (fun r => r ∣ (m / p))).card + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos _
        exact (div_le_self (abs_nonneg _) hden).trans (hz p (mem_filter.1 hp).1)
    _ = ((P_main.filter (fun p => p ∣ m ∧ S_other (m / p))).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * L := mul_le_mul_of_nonneg_right (by
        have hsub : P_main.filter (fun p => p ∣ m ∧ S_other (m / p)) ⊆ P_main.filter (fun p => p ∣ m) :=
          fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2.1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans hcard) hL
    _ = L := one_mul L

/-- Helper: continuity of the prime Dirichlet polynomial `Q_v(t) = ∑ q ∈ P_v, q^{-1-it}`. -/
lemma continuous_prime_dirichlet_poly (s : Finset ℕ) :
    Continuous (fun t : ℝ => ∑ q ∈ s, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have : (fun t : ℝ => ∑ q ∈ insert a s, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) =
        fun t : ℝ => ((a : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
          ∑ q ∈ s, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      ext t; exact Finset.sum_insert has
    rw [this]
    refine Continuous.add ?_ ih
    by_cases ha0 : a = 0
    · subst ha0; simp only [Nat.cast_zero]
      have h0 : (fun t : ℝ => ((0 : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) = fun _ => 0 := by
        ext t; refine Complex.zero_cpow ?_; intro h; have := congrArg Complex.re h; simp at this
      rw [h0]; exact continuous_const
    · have ha_pos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
      have hcpow : (fun t : ℝ => ((a : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) =
          fun t : ℝ => Complex.exp ((-(1 : ℂ) - Complex.I * (t : ℂ)) * ((log (a : ℝ) : ℝ) : ℂ)) := by
        ext t; rw [show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ha_pos.ne'),
          ← Complex.ofReal_log ha_pos.le, mul_comm]
      rw [hcpow]; fun_prop

/-- Helper: continuity of any finite Dirichlet polynomial `∑ m ∈ s, b m * m^{-1-it}`. -/
lemma continuous_weighted_dirichlet_poly (s : Finset ℕ) (b : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ m ∈ s, b m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have : (fun t : ℝ => ∑ m ∈ insert a s, b m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) =
        fun t : ℝ => b a * ((a : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
          ∑ m ∈ s, b m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      ext t; exact Finset.sum_insert has
    rw [this]
    refine Continuous.add (Continuous.mul continuous_const ?_) ih
    by_cases ha0 : a = 0
    · subst ha0; simp only [Nat.cast_zero]
      have h0 : (fun t : ℝ => ((0 : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) = fun _ => 0 := by
        ext t; refine Complex.zero_cpow ?_; intro h; have := congrArg Complex.re h; simp at this
      rw [h0]; exact continuous_const
    · have ha_pos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
      have hcpow : (fun t : ℝ => ((a : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) =
          fun t : ℝ => Complex.exp ((-(1 : ℂ) - Complex.I * (t : ℂ)) * ((log (a : ℝ) : ℝ) : ℂ)) := by
        ext t; rw [show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ha_pos.ne'),
          ← Complex.ofReal_log ha_pos.le, mul_comm]
      rw [hcpow]; fun_prop

/-- **Bound on `T_1`** (MR Section 8.1):
On any measurable `E₁ ⊆ [-T₁, T₁]` where `∀ v ∈ I_v 1, ‖Q_{1, v} t‖ ≤ exp(-α₁ * v / H₁)`,
assuming `T₁ ≤ Y / Q₁`, `Q₁ ≤ 2 √Y`, `H₁ ≤ Y`, `2 ≤ P₁ < Q₁`, `4 ≤ log P₁`:
`∫ t in E₁, ‖D_S t‖^2 ≤ 10^7 * L^2 * ((H₁ * log Q₁)^2 * P₁^(-2 α₁) + 1 / H₁ + 1 / P₁)`. -/
lemma mr_bound_T1
    {Y L T₁ P₁ Q₁ α₁ : ℝ} (hY : 64 ≤ Y) (hL : 0 ≤ L) (hT₁_pos : 0 < T₁)
    (hT₁_leQ : T₁ ≤ Y / Q₁) (hP1_ge2 : 2 ≤ P₁) (hP1_log : 4 ≤ log P₁) (hPQ : P₁ < Q₁) (hQ1_le : Q₁ ≤ 2 * √Y)
    (hα₁_pos : 0 < α₁) (hα₁_le : α₁ ≤ 1)
    {H₁ : ℕ} (hH₁ : 4 ≤ H₁) (hH₁Y : (H₁ : ℝ) ≤ Y)
    {P_main : Finset ℕ} (hPm_prime : ∀ p ∈ P_main, p.Prime)
    (hPm_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ))
    {z : ℕ → ℝ} (hz : ∀ p ∈ P_main, |z p| ≤ L)
    (S_other : ℕ → Prop) [DecidablePred S_other]
    (hS_inv : ∀ q ∈ (Nat.primesLE ⌊Q₁⌋₊).filter (fun q : ℕ => P₁ < (q : ℝ)),
      ∀ m : ℕ, S_other (q * m) ↔ S_other m)
    {E₁ : Set ℝ} (hE₁_meas : MeasurableSet E₁) (hE₁_sub : E₁ ⊆ Set.Icc (-T₁) T₁)
    (hsmall : ∀ t ∈ E₁, ∀ v ∈ Icc ⌊(H₁ : ℝ) * log P₁⌋₊ ⌊(H₁ : ℝ) * log Q₁⌋₊,
      ‖∑ q ∈ ((Nat.primesLE ⌊Q₁⌋₊).filter (fun q : ℕ => P₁ < (q : ℝ))).filter
          (fun q : ℕ => Real.exp ((v : ℝ) / (H₁ : ℝ)) < (q : ℝ) ∧
            (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H₁ : ℝ))),
        ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        Real.exp (-α₁ * ((v : ℝ) / (H₁ : ℝ)))) :
    let primes_1 : Finset ℕ := (Nat.primesLE ⌊Q₁⌋₊).filter (fun q : ℕ => P₁ < (q : ℝ))
    let S : ℕ → Prop := fun k => S_other k ∧ ∃ q ∈ primes_1, q ∣ k
    let c_S : ℕ → ℂ := fun n => ∑ p ∈ P_main, if p ∣ n ∧ S (n / p) then (z p : ℂ) else 0
    let D_S : ℝ → ℂ := fun t =>
      ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊, c_S n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    ∫ t in E₁, ‖D_S t‖ ^ 2 ≤
      10 ^ 7 * L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁) + 1 / (H₁ : ℝ) + 1 / P₁) := by
  intro primes_1 S c_S D_S
  have hP1_pos : 0 < P₁ := by linarith
  have hQ1_pos : 0 < Q₁ := by linarith
  have hlogQ1_pos : 0 < log Q₁ := lt_trans (by positivity : (0 : ℝ) < 4) (lt_of_le_of_lt hP1_log (Real.log_lt_log hP1_pos hPQ))
  have hH1_pos : (0 : ℝ) < H₁ := by exact_mod_cast (by omega : 0 < H₁)
  have hT1_leY : T₁ ≤ Y := hT₁_leQ.trans (div_le_self (by linarith) (by linarith))
  have hram := ramare_cofactor_decomp hY hL hT₁_pos hT1_leY hP1_ge2 hPQ hQ1_le hH₁ hH₁Y
    hPm_prime hPm_lo hz S_other hS_inv hE₁_meas hE₁_sub
  set I₁ : Finset ℕ := Icc ⌊(H₁ : ℝ) * log P₁⌋₊ ⌊(H₁ : ℝ) * log Q₁⌋₊
  let P_v : ℕ → Finset ℕ := fun v =>
    primes_1.filter (fun q => Real.exp ((v : ℝ) / (H₁ : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H₁ : ℝ)))
  let Q_v : ℕ → ℝ → ℂ := fun v t => ∑ q ∈ P_v v, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  let b_m : ℕ → ℂ := fun m =>
    ∑ p ∈ P_main, if p ∣ m ∧ S_other (m / p)
      then (z p : ℂ) / (((primes_1.filter (fun r => r ∣ (m / p))).card + 1 : ℕ) : ℂ)
      else 0
  let R_v : ℕ → ℝ → ℂ := fun v t =>
    ∑ m ∈ Ioc ⌊Y / (2 * Real.exp ((v : ℝ) / (H₁ : ℝ)))⌋₊ ⌊4 * Y / Real.exp ((v : ℝ) / (H₁ : ℝ))⌋₊,
      b_m m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  -- Bound each `∫ t in E₁, ‖Q_v v t * R_v v t‖ ^ 2` by `30000 * L ^ 2 * P₁ ^ (-2 * α₁)`!
  have hv_bd : ∀ v ∈ I₁, ∫ t in E₁, ‖Q_v v t * R_v v t‖ ^ 2 ≤ 30000 * L ^ 2 * P₁ ^ (-2 * α₁) := by
    intro v hv
    set ev : ℝ := Real.exp ((v : ℝ) / (H₁ : ℝ))
    have hev_pos : 0 < ev := Real.exp_pos _
    have hv_lo : log P₁ - 1 / (H₁ : ℝ) ≤ (v : ℝ) / (H₁ : ℝ) := by
      have h1 : (H₁ : ℝ) * log P₁ - 1 < (⌊(H₁ : ℝ) * log P₁⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((H₁ : ℝ) * log P₁)]
      have h2 : (⌊(H₁ : ℝ) * log P₁⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast (mem_Icc.1 hv).1
      rw [le_div_iff₀ hH1_pos]; linarith [show (log P₁ - 1 / (H₁ : ℝ)) * (H₁ : ℝ) = (H₁ : ℝ) * log P₁ - 1 by field_simp [hH1_pos.ne']]
    have hv_hi : (v : ℝ) / (H₁ : ℝ) ≤ log Q₁ := by
      have h1 : (v : ℝ) ≤ (⌊(H₁ : ℝ) * log Q₁⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.1 hv).2
      have h2 : (⌊(H₁ : ℝ) * log Q₁⌋₊ : ℝ) ≤ (H₁ : ℝ) * log Q₁ := Nat.floor_le (by positivity)
      rw [div_le_iff₀ hH1_pos]; linarith
    have hev_leQ : ev ≤ Q₁ := by
      dsimp [ev]; calc Real.exp ((v : ℝ) / (H₁ : ℝ)) ≤ Real.exp (log Q₁) := Real.exp_le_exp.2 hv_hi
        _ = Q₁ := Real.exp_log hQ1_pos
    have hexp_α : Real.exp (-2 * α₁ * ((v : ℝ) / (H₁ : ℝ))) ≤ 2 * P₁ ^ (-2 * α₁) := by
      have h1 : -2 * α₁ * ((v : ℝ) / (H₁ : ℝ)) ≤ -2 * α₁ * log P₁ + 1 / 2 := by
        have h14 : 1 / (H₁ : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hH₁)
        nlinarith
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        calc Real.exp (1 / 2 : ℝ) ≤ Real.exp (log 2) := Real.exp_le_exp.2 half_le_log_two
          _ = 2 := Real.exp_log (by norm_num)
      have h3 : Real.exp (-2 * α₁ * log P₁) = P₁ ^ (-2 * α₁) := by
        rw [Real.rpow_def_of_pos hP1_pos]; congr 1; ring
      calc Real.exp (-2 * α₁ * ((v : ℝ) / (H₁ : ℝ)))
          ≤ Real.exp (-2 * α₁ * log P₁ + 1 / 2) := Real.exp_le_exp.2 h1
        _ = Real.exp (-2 * α₁ * log P₁) * Real.exp (1 / 2) := Real.exp_add _ _
        _ ≤ P₁ ^ (-2 * α₁) * 2 := by rw [h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * P₁ ^ (-2 * α₁) := by ring
    -- Apply `dirichlet_mvt_continuous` to `R_v v` on `[-T₁, T₁]`!
    set M_lo : ℕ := ⌊Y / (2 * ev)⌋₊
    set M_hi : ℕ := ⌊4 * Y / ev⌋₊
    let aR : ℕ → ℂ := fun m => if m ∈ Ioc M_lo M_hi then b_m m / (m : ℂ) else 0
    have hRv_eq : ∀ t : ℝ, R_v v t = ∑ m ∈ Ioc 0 M_hi, aR m * ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
      intro t
      have hsub : Ioc M_lo M_hi ⊆ Ioc 0 M_hi := fun m hm =>
        mem_Ioc.2 ⟨by have := (mem_Ioc.1 hm).1; omega, (mem_Ioc.1 hm).2⟩
      rw [← Finset.sum_subset hsub (fun m _ hm2 => by dsimp [aR]; simp [hm2])]
      dsimp [R_v]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : 0 < m := by have := (mem_Ioc.1 hm).1; omega
      have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have hsplit : ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
          ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (m : ℂ) := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hm_posR.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hm_posR.ne'),
          show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-(Complex.I * (t : ℂ))) by ring,
          mul_add, Complex.exp_add, ← Complex.ofReal_log hm_posR.le,
          show ((log (m : ℝ) : ℂ)) * (-(1 : ℂ)) = ((-log (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hm_posR]
        simp [div_eq_mul_inv, mul_comm]
      dsimp [aR]; simp only [hm, ite_true]; rw [hsplit]; ring
    have hRv_cont : Continuous (fun t : ℝ => ‖R_v v t‖ ^ 2) :=
      (continuous_weighted_dirichlet_poly _ b_m).norm.pow 2
    have hRv_mvt : ∫ t in Set.Icc (-T₁) T₁, ‖R_v v t‖ ^ 2 ≤ 3200 * L ^ 2 := by
      have hcongr : ∀ t : ℝ, ‖R_v v t‖ ^ 2 = ‖∑ m ∈ Ioc 0 M_hi, aR m * ((m : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 :=
        fun t => by rw [hRv_eq t]
      simp_rw [hcongr]
      have hmvt := dirichlet_mvt_continuous aR M_hi hT₁_pos
      have hT1_le : T₁ ≤ Y / ev := hT₁_leQ.trans (div_le_div_of_nonneg_left (by linarith) hev_pos hev_leQ)
      have hMhi_le : (M_hi : ℝ) ≤ 4 * Y / ev := Nat.floor_le (by positivity)
      have hsum_aR : ∑ m ∈ Ioc 0 M_hi, ‖aR m‖ ^ 2 ≤ 16 * L ^ 2 / (Y / ev) := by
        have hsub : Ioc M_lo M_hi ⊆ Ioc 0 M_hi := fun m hm =>
          mem_Ioc.2 ⟨by have := (mem_Ioc.1 hm).1; omega, (mem_Ioc.1 hm).2⟩
        rw [← Finset.sum_subset hsub (fun m _ hm2 => by dsimp [aR]; simp [hm2])]
        calc ∑ m ∈ Ioc M_lo M_hi, ‖aR m‖ ^ 2
            ≤ ∑ _m ∈ Ioc M_lo M_hi, (L ^ 2 / (Y / (2 * ev)) ^ 2) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm_gt : Y / (2 * ev) < (m : ℝ) := (Nat.floor_lt (by positivity)).1 (mem_Ioc.1 hm).1
              have hm_pos : 0 < m := by have := (mem_Ioc.1 hm).1; omega
              have hm_hi : (m : ℝ) ≤ 16 * Y := by
                have h1 : (m : ℝ) ≤ 4 * Y / ev := (by exact_mod_cast (mem_Ioc.1 hm).2 : (m : ℝ) ≤ (M_hi : ℝ)).trans hMhi_le
                have hev1 : 1 ≤ ev := Real.one_le_exp (by positivity)
                exact h1.trans ((div_le_self (by positivity) hev1).trans (by linarith))
              have hbm := mr_bm_norm_le (primes_PQ := primes_1) (by linarith : 1 ≤ Y) hL hPm_prime hPm_lo hz S_other hm_pos hm_hi
              have ha_norm : ‖aR m‖ = ‖b_m m‖ / (m : ℝ) := by
                dsimp [aR]; simp only [hm, ite_true, norm_div, Complex.norm_natCast]
              rw [ha_norm, div_pow]
              exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hbm 2)
                (by positivity) (pow_le_pow_left₀ (by positivity) hm_gt.le 2)
          _ = ((M_hi - M_lo : ℕ) : ℝ) * (L ^ 2 / (Y / (2 * ev)) ^ 2) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          _ ≤ (4 * Y / ev) * (L ^ 2 / (Y / (2 * ev)) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact ((by exact_mod_cast Nat.sub_le M_hi M_lo : ((M_hi - M_lo : ℕ) : ℝ) ≤ (M_hi : ℝ)).trans hMhi_le)
          _ = 16 * L ^ 2 / (Y / ev) := by field_simp [hev_pos.ne', show Y ≠ 0 by linarith]; ring
      calc ∫ t in Set.Icc (-T₁) T₁, ‖∑ m ∈ Ioc 0 M_hi, aR m * ((m : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2
          ≤ 40 * (T₁ + (M_hi : ℝ)) * ∑ m ∈ Ioc 0 M_hi, ‖aR m‖ ^ 2 := hmvt
        _ ≤ (40 * (5 * Y / ev)) * (16 * L ^ 2 / (Y / ev)) := by
            have hTN : 40 * (T₁ + (M_hi : ℝ)) ≤ 40 * (5 * Y / ev) := by
              linarith [show Y / ev + 4 * Y / ev = 5 * Y / ev by ring]
            exact mul_le_mul hTN hsum_aR (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 3200 * L ^ 2 := by field_simp [hev_pos.ne', show Y ≠ 0 by linarith]; ring
    -- Combine pointwise `‖Q_v v t‖² ≤ exp(-2 α₁ v / H₁)` with `hRv_mvt`!
    have hQR_int : IntegrableOn (fun t => ‖Q_v v t * R_v v t‖ ^ 2) E₁ := by
      have hQ := continuous_prime_dirichlet_poly (P_v v)
      have heq : (fun t : ℝ => ‖Q_v v t * R_v v t‖ ^ 2) = fun t => ‖Q_v v t‖ ^ 2 * ‖R_v v t‖ ^ 2 := by
        ext t; rw [norm_mul, mul_pow]
      rw [heq]
      exact ((hQ.norm.pow 2).mul hRv_cont).continuousOn.integrableOn_Icc.mono_set hE₁_sub
    have hmono := setIntegral_mono_on hQR_int
      ((hRv_cont.continuousOn.integrableOn_Icc.mono_set hE₁_sub).const_mul (Real.exp (-2 * α₁ * ((v : ℝ) / (H₁ : ℝ)))))
      hE₁_meas (fun t ht => by
        rw [norm_mul, mul_pow]
        have hq := hsmall t ht v hv
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hq 2
        rw [← Real.exp_nat_mul] at hsq
        have hexp_eq : (2 : ℕ) * (-α₁ * ((v : ℝ) / (H₁ : ℝ))) = -2 * α₁ * ((v : ℝ) / (H₁ : ℝ)) := by push_cast; ring
        rw [hexp_eq] at hsq
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
    have hsub_int : ∫ t in E₁, ‖R_v v t‖ ^ 2 ≤ ∫ t in Set.Icc (-T₁) T₁, ‖R_v v t‖ ^ 2 :=
      setIntegral_mono_set hRv_cont.continuousOn.integrableOn_Icc
        (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hE₁_sub)
    calc ∫ t in E₁, ‖Q_v v t * R_v v t‖ ^ 2
        ≤ ∫ t in E₁, Real.exp (-2 * α₁ * ((v : ℝ) / (H₁ : ℝ))) * ‖R_v v t‖ ^ 2 := hmono
      _ = Real.exp (-2 * α₁ * ((v : ℝ) / (H₁ : ℝ))) * ∫ t in E₁, ‖R_v v t‖ ^ 2 := integral_const_mul _ _
      _ ≤ (2 * P₁ ^ (-2 * α₁)) * (3200 * L ^ 2) :=
          mul_le_mul hexp_α (hsub_int.trans hRv_mvt)
            (setIntegral_nonneg hE₁_meas fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ 30000 * L ^ 2 * P₁ ^ (-2 * α₁) := by
          have : 0 ≤ L ^ 2 * P₁ ^ (-2 * α₁) := by positivity
          linarith
  -- Sum over `v ∈ I₁` with `#I₁ ≤ 2 * H₁ * log Q₁`!
  have hcard_I1 : (I₁.card : ℝ) ≤ 2 * ((H₁ : ℝ) * log Q₁) := by
    dsimp [I₁]; rw [Nat.card_Icc]
    have h1 : (⌊(H₁ : ℝ) * log Q₁⌋₊ + 1 - ⌊(H₁ : ℝ) * log P₁⌋₊ : ℕ) ≤ ⌊(H₁ : ℝ) * log Q₁⌋₊ + 1 := Nat.sub_le _ _
    have h2 : (⌊(H₁ : ℝ) * log Q₁⌋₊ : ℝ) ≤ (H₁ : ℝ) * log Q₁ := Nat.floor_le (by positivity)
    have h3 : (1 : ℝ) ≤ (H₁ : ℝ) * log Q₁ := by
      have hH4 : (4 : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hH₁
      have hQ4 : (4 : ℝ) < log Q₁ := lt_of_le_of_lt hP1_log (Real.log_lt_log hP1_pos hPQ)
      nlinarith only [hH4, hQ4]
    have h4 : ((⌊(H₁ : ℝ) * log Q₁⌋₊ + 1 - ⌊(H₁ : ℝ) * log P₁⌋₊ : ℕ) : ℝ) ≤ (⌊(H₁ : ℝ) * log Q₁⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    linarith
  have hsum_v : ∑ v ∈ I₁, ∫ t in E₁, ‖Q_v v t * R_v v t‖ ^ 2 ≤
      (I₁.card : ℝ) * (30000 * L ^ 2 * P₁ ^ (-2 * α₁)) := by
    calc ∑ v ∈ I₁, ∫ t in E₁, ‖Q_v v t * R_v v t‖ ^ 2
        ≤ ∑ _v ∈ I₁, (30000 * L ^ 2 * P₁ ^ (-2 * α₁)) := Finset.sum_le_sum hv_bd
      _ = (I₁.card : ℝ) * (30000 * L ^ 2 * P₁ ^ (-2 * α₁)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmain_term : 2 * (I₁.card : ℝ) * (∑ v ∈ I₁, ∫ t in E₁, ‖Q_v v t * R_v v t‖ ^ 2) ≤
      240000 * L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁)) := by
    calc 2 * (I₁.card : ℝ) * (∑ v ∈ I₁, ∫ t in E₁, ‖Q_v v t * R_v v t‖ ^ 2)
        ≤ 2 * (I₁.card : ℝ) * ((I₁.card : ℝ) * (30000 * L ^ 2 * P₁ ^ (-2 * α₁))) :=
          mul_le_mul_of_nonneg_left hsum_v (by positivity)
      _ = 60000 * L ^ 2 * ((I₁.card : ℝ) ^ 2 * P₁ ^ (-2 * α₁)) := by ring
      _ ≤ 60000 * L ^ 2 * ((2 * ((H₁ : ℝ) * log Q₁)) ^ 2 * P₁ ^ (-2 * α₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_I1 2) (by positivity)) (by positivity)
      _ = 240000 * L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁)) := by ring
  have h1 : 240000 * L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁)) +
      10 ^ 6 * L ^ 2 * (1 / (H₁ : ℝ) + 1 / P₁) ≤
      10 ^ 7 * L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁) + 1 / (H₁ : ℝ) + 1 / P₁) := by
    have ha : 0 ≤ L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁)) := by positivity
    have hb : 0 ≤ L ^ 2 * (1 / (H₁ : ℝ) + 1 / P₁) := by positivity
    linarith [show 240000 * L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁)) =
      240000 * (L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁))) by ring,
      show 10 ^ 6 * L ^ 2 * (1 / (H₁ : ℝ) + 1 / P₁) = 10 ^ 6 * (L ^ 2 * (1 / (H₁ : ℝ) + 1 / P₁)) by ring,
      show 10 ^ 7 * L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁) + 1 / (H₁ : ℝ) + 1 / P₁) =
        10 ^ 7 * (L ^ 2 * (((H₁ : ℝ) * log Q₁) ^ 2 * P₁ ^ (-2 * α₁))) + 10 ^ 7 * (L ^ 2 * (1 / (H₁ : ℝ) + 1 / P₁)) by ring]
  exact hram.trans ((add_le_add hmain_term le_rfl).trans h1)

/-- Single `(v, r)` block estimate inside `mr_bound_Tj`. -/
private lemma mr_bound_Tj_vr
    {Y L T₁ P_prev Q_prev P_cur Q_cur α_prev α_cur : ℝ}
    (hY : 10000 ≤ Y) (hL : 0 ≤ L) (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ Y)
    (hPprev_ge2 : 2 ≤ P_prev) (hPprev_log : 4 ≤ log P_prev) (hPQ_prev : P_prev < Q_prev)
    (hPcur_ge2 : 2 ≤ P_cur) (hPcur_log : 4 ≤ log P_cur) (hPQ_cur : P_cur < Q_cur) (hQcur_le : Q_cur ≤ 2 * √Y)
    (hα_pos : 0 < α_prev) (hα_lt : α_prev < α_cur) (hα_le : α_cur ≤ 1)
    {H_prev H_cur : ℕ} (hHprev : 4 ≤ H_prev) (hHcur : 4 ≤ H_cur)
    (hnotfar : log (log Q_cur) ≤ ((α_cur - α_prev) / 8) * log P_prev)
    {P_main : Finset ℕ} (hPm_prime : ∀ p ∈ P_main, p.Prime)
    (hPm_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ))
    {z : ℕ → ℝ} (hz : ∀ p ∈ P_main, |z p| ≤ L)
    (S_other : ℕ → Prop) [DecidablePred S_other]
    {E_j : Set ℝ} (hEj_meas : MeasurableSet E_j) (hEj_sub : E_j ⊆ Set.Icc (-T₁) T₁)
    {v r : ℕ}
    (hv : v ∈ Icc ⌊(H_cur : ℝ) * log P_cur⌋₊ ⌊(H_cur : ℝ) * log Q_cur⌋₊)
    (hr : r ∈ Icc ⌊(H_prev : ℝ) * log P_prev⌋₊ ⌊(H_prev : ℝ) * log Q_prev⌋₊)
    (hsmall_v : ∀ t ∈ E_j,
      ‖∑ q ∈ ((Nat.primesLE ⌊Q_cur⌋₊).filter (fun q : ℕ => P_cur < (q : ℝ))).filter
          (fun q : ℕ => Real.exp ((v : ℝ) / (H_cur : ℝ)) < (q : ℝ) ∧
            (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_cur : ℝ))),
        ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        Real.exp (-α_cur * ((v : ℝ) / (H_cur : ℝ)))) :
    let primes_cur : Finset ℕ := (Nat.primesLE ⌊Q_cur⌋₊).filter (fun q : ℕ => P_cur < (q : ℝ))
    let primes_prev : Finset ℕ := (Nat.primesLE ⌊Q_prev⌋₊).filter (fun q : ℕ => P_prev < (q : ℝ))
    let P_cur_v : Finset ℕ := primes_cur.filter (fun q : ℕ => Real.exp ((v : ℝ) / (H_cur : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_cur : ℝ)))
    let P_prev_r : Finset ℕ := primes_prev.filter (fun q : ℕ => Real.exp ((r : ℝ) / (H_prev : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((r + 1 : ℕ) : ℝ) / (H_prev : ℝ)))
    let Q_cur_v : ℝ → ℂ := fun t => ∑ q ∈ P_cur_v, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    let Q_prev_r : ℝ → ℂ := fun t => ∑ q ∈ P_prev_r, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    let b_m : ℕ → ℂ := fun m =>
      ∑ p ∈ P_main, if p ∣ m ∧ S_other (m / p)
        then (z p : ℂ) / (((primes_cur.filter (fun q => q ∣ (m / p))).card + 1 : ℕ) : ℂ)
        else 0
    let R_cur_v : ℝ → ℂ := fun t =>
      ∑ m ∈ Ioc ⌊Y / (2 * Real.exp ((v : ℝ) / (H_cur : ℝ)))⌋₊ ⌊4 * Y / Real.exp ((v : ℝ) / (H_cur : ℝ))⌋₊,
        b_m m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    let E_r : Set ℝ := E_j ∩ {t : ℝ | Real.exp (-α_prev * ((r : ℝ) / (H_prev : ℝ))) < ‖Q_prev_r t‖}
    ∫ t in E_r, ‖Q_cur_v t * R_cur_v t‖ ^ 2 ≤
      10 ^ 12 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
        Real.exp (-(α_cur - α_prev) * ((v : ℝ) / (H_cur : ℝ)))) := by
  intro primes_cur primes_prev P_cur_v P_prev_r Q_cur_v Q_prev_r b_m R_cur_v E_r
  have hPprev_pos : 0 < P_prev := by linarith
  have hQprev_pos : 0 < Q_prev := by linarith
  have hPcur_pos : 0 < P_cur := by linarith
  have hQcur_pos : 0 < Q_cur := by linarith
  have hHprev_pos : (0 : ℝ) < H_prev := by exact_mod_cast (by omega : 0 < H_prev)
  have hHcur_pos : (0 : ℝ) < H_cur := by exact_mod_cast (by omega : 0 < H_cur)
  have hlogQprev_gt4 : 4 < log Q_prev := lt_of_le_of_lt hPprev_log (Real.log_lt_log hPprev_pos hPQ_prev)
  have hlogQcur_gt4 : 4 < log Q_cur := lt_of_le_of_lt hPcur_log (Real.log_lt_log hPcur_pos hPQ_cur)
  set u_v : ℝ := (v : ℝ) / (H_cur : ℝ)
  set u_r : ℝ := (r : ℝ) / (H_prev : ℝ)
  have huv_lo : log P_cur / 2 ≤ u_v := by
    have h1 : (H_cur : ℝ) * log P_cur - 1 < (⌊(H_cur : ℝ) * log P_cur⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((H_cur : ℝ) * log P_cur)]
    have h2 : (⌊(H_cur : ℝ) * log P_cur⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast (mem_Icc.1 hv).1
    have hH4 : (4 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast hHcur
    dsimp [u_v]; rw [le_div_iff₀ hHcur_pos]; nlinarith
  have huv_hi : u_v ≤ log Q_cur := by
    have h1 : (v : ℝ) ≤ (⌊(H_cur : ℝ) * log Q_cur⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.1 hv).2
    have h2 : (⌊(H_cur : ℝ) * log Q_cur⌋₊ : ℝ) ≤ (H_cur : ℝ) * log Q_cur := Nat.floor_le (by positivity)
    dsimp [u_v]; rw [div_le_iff₀ hHcur_pos]; linarith
  have hur_lo : log P_prev / 2 ≤ u_r := by
    have h1 : (H_prev : ℝ) * log P_prev - 1 < (⌊(H_prev : ℝ) * log P_prev⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((H_prev : ℝ) * log P_prev)]
    have h2 : (⌊(H_prev : ℝ) * log P_prev⌋₊ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_Icc.1 hr).1
    have hH4 : (4 : ℝ) ≤ (H_prev : ℝ) := by exact_mod_cast hHprev
    dsimp [u_r]; rw [le_div_iff₀ hHprev_pos]; nlinarith
  have hur_hi : u_r ≤ log Q_prev := by
    have h1 : (r : ℝ) ≤ (⌊(H_prev : ℝ) * log Q_prev⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.1 hr).2
    have h2 : (⌊(H_prev : ℝ) * log Q_prev⌋₊ : ℝ) ≤ (H_prev : ℝ) * log Q_prev := Nat.floor_le (by positivity)
    dsimp [u_r]; rw [div_le_iff₀ hHprev_pos]; linarith
  have huv_pos : 0 < u_v := by linarith
  have hur_pos : 0 < u_r := by linarith
  set ℓ : ℕ := ⌈u_v / u_r⌉₊
  have hℓ_ge : u_v ≤ (ℓ : ℝ) * u_r := by
    have := Nat.le_ceil (u_v / u_r); rwa [div_le_iff₀ hur_pos] at this
  have hℓ_le : (ℓ : ℝ) ≤ u_v / u_r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hℓ_le_logQ : (ℓ : ℝ) ≤ log Q_cur := by
    have h1 : u_v / u_r ≤ log Q_cur / 2 :=
      div_le_div₀ (by linarith) huv_hi (by norm_num) (by linarith)
    linarith
  set Y₁ : ℕ := ⌊Real.exp u_r⌋₊
  have hexp_ur_ge4 : (4 : ℝ) ≤ Real.exp u_r := by
    have h2 : log 4 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    calc (4 : ℝ) = Real.exp (log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp u_r := Real.exp_le_exp.2 (by linarith)
  have hY1_ge2 : 2 ≤ Y₁ := (Nat.le_floor_iff (by positivity)).2 (by norm_num; linarith)
  have hY1_ge_half : Real.exp u_r / 2 ≤ (Y₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u_r)]
  have hPprev_prime : ∀ q ∈ P_prev_r, q.Prime := fun q hq =>
    (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hq).1).1).2
  have hPprev_bds : ∀ q ∈ P_prev_r, Y₁ < q ∧ q ≤ 2 * Y₁ := by
    intro q hq
    have hq1 : Real.exp u_r < (q : ℝ) := (mem_filter.1 hq).2.1
    have hq2 : (q : ℝ) ≤ Real.exp (((r + 1 : ℕ) : ℝ) / (H_prev : ℝ)) := (mem_filter.1 hq).2.2
    have h1 : Y₁ < q := (Nat.floor_lt (by positivity)).2 hq1
    have heH_le : Real.exp (1 / (H_prev : ℝ)) ≤ 3 / 2 := by
      have h14 : 1 / (H_prev : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hHprev)
      have h := Real.exp_bound (x := 1 / (H_prev : ℝ)) (by rw [abs_of_pos (by positivity)]; linarith) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (H_prev : ℝ))] at h
      have habs := (abs_le.1 h).2
      have hpos1 : 0 ≤ 1 / (H_prev : ℝ) := by positivity
      have hsq : (1 / (H_prev : ℝ)) ^ 2 ≤ 1 / 16 := by nlinarith only [h14, hpos1]
      linarith only [habs, h14, hsq]
    have hq_le2 : (q : ℝ) ≤ 2 * (Y₁ : ℝ) := by
      have hexp_eq : Real.exp (((r + 1 : ℕ) : ℝ) / (H_prev : ℝ)) = Real.exp u_r * Real.exp (1 / (H_prev : ℝ)) := by
        dsimp [u_r]; rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
      have hfl : Real.exp u_r - 1 < (Y₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u_r)]
      rw [hexp_eq] at hq2
      have hmul : Real.exp u_r * Real.exp (1 / (H_prev : ℝ)) ≤ Real.exp u_r * (3 / 2) :=
        mul_le_mul_of_nonneg_left heH_le (Real.exp_pos _).le
      linarith
    exact ⟨h1, by exact_mod_cast hq_le2⟩
  set A : ℕ := ⌊Y / (2 * Real.exp u_v)⌋₊
  set B : ℕ := ⌊4 * Y / Real.exp u_v⌋₊
  have hev_leQ : Real.exp u_v ≤ Q_cur := by
    calc Real.exp u_v ≤ Real.exp (log Q_cur) := Real.exp_le_exp.2 huv_hi
      _ = Q_cur := Real.exp_log hQcur_pos
  have hY_div_ev : 25 ≤ Y / (2 * Real.exp u_v) := by
    have hsq : 100 ≤ √Y := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h1 : Y / (2 * (2 * √Y)) ≤ Y / (2 * Real.exp u_v) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have h2 : Y / (2 * (2 * √Y)) = √Y / 4 := by
      have hmul : Y = √Y * √Y := (Real.mul_self_sqrt (by linarith)).symm
      nth_rw 1 [hmul]; field_simp [(Real.sqrt_pos.2 (by linarith : 0 < Y)).ne']; ring
    linarith
  have hA1 : 1 ≤ A := (Nat.one_le_floor_iff _).2 (by linarith)
  have hA_ge : Y / (4 * Real.exp u_v) ≤ (A : ℝ) := by
    have h1 : Y / (2 * Real.exp u_v) - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Y / (2 * Real.exp u_v))]
    linarith [show Y / (2 * Real.exp u_v) = 2 * (Y / (4 * Real.exp u_v)) by ring]
  have hB16 : B ≤ 16 * A := by
    have hB_R : (B : ℝ) ≤ 4 * Y / Real.exp u_v := Nat.floor_le (by positivity)
    have : (B : ℝ) ≤ ((16 * A : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith [show 4 * Y / Real.exp u_v = 16 * (Y / (4 * Real.exp u_v)) by ring]
    exact_mod_cast this
  have hbm_bd : ∀ m ∈ Ioc A B, ‖b_m m‖ ≤ L := by
    intro m hm
    have hm_pos : 0 < m := by have := (mem_Ioc.1 hm).1; omega
    have hm_hi : (m : ℝ) ≤ 16 * Y := by
      have h1 : (m : ℝ) ≤ 4 * Y / Real.exp u_v :=
        (by exact_mod_cast (mem_Ioc.1 hm).2 : (m : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le (by positivity))
      have hev1 : 1 ≤ Real.exp u_v := Real.one_le_exp huv_pos.le
      exact h1.trans ((div_le_self (by positivity) hev1).trans (by linarith))
    exact mr_bm_norm_le (primes_PQ := primes_cur) (by linarith : 1 ≤ Y) hL hPm_prime hPm_lo hz S_other hm_pos hm_hi
  have hmvt := prime_power_mvt_product hY1_ge2 hPprev_prime hPprev_bds (ℓ := ℓ) hA1 hB16 hT₁_pos hbm_bd
  set Y_prod : ℝ := ((Y₁ : ℝ) ^ ℓ) * (A : ℝ)
  have hYprod_ge : Y / (4 * (2 : ℝ) ^ ℓ) ≤ Y_prod := by
    have hY1_pow : Real.exp ((ℓ : ℝ) * u_r) / (2 : ℝ) ^ ℓ ≤ (Y₁ : ℝ) ^ ℓ := by
      have h := pow_le_pow_left₀ (by positivity) hY1_ge_half ℓ
      rw [div_pow, ← Real.exp_nat_mul] at h; exact h
    have hmul := mul_le_mul hY1_pow hA_ge (by positivity) (by positivity)
    have heq : (Real.exp ((ℓ : ℝ) * u_r) / (2 : ℝ) ^ ℓ) * (Y / (4 * Real.exp u_v)) =
        (Real.exp ((ℓ : ℝ) * u_r) / Real.exp u_v) * (Y / (4 * (2 : ℝ) ^ ℓ)) := by ring
    have hratio : 1 ≤ Real.exp ((ℓ : ℝ) * u_r) / Real.exp u_v :=
      (one_le_div (Real.exp_pos _)).2 (Real.exp_le_exp.2 hℓ_ge)
    rw [heq] at hmul
    exact (le_mul_of_one_le_left (by positivity) hratio).trans hmul
  have hT_N_ratio : (T₁ + (((2 * Y₁) ^ ℓ * B : ℕ) : ℝ)) / Y_prod ≤ 20 * (2 : ℝ) ^ ℓ := by
    have hYprod_pos : 0 < Y_prod := by dsimp [Y_prod]; positivity
    rw [div_le_iff₀ hYprod_pos]
    have hT1_part : T₁ ≤ 4 * (2 : ℝ) ^ ℓ * Y_prod := by
      have h := mul_le_mul_of_nonneg_left hYprod_ge (by positivity : 0 ≤ 4 * (2 : ℝ) ^ ℓ)
      rw [mul_div_cancel₀ _ (by positivity)] at h; linarith
    have hN_part : (((2 * Y₁) ^ ℓ * B : ℕ) : ℝ) ≤ 16 * (2 : ℝ) ^ ℓ * Y_prod := by
      have hB_R : (B : ℝ) ≤ 16 * (A : ℝ) := by exact_mod_cast hB16
      push_cast; rw [mul_pow]; dsimp [Y_prod]
      have := mul_le_mul_of_nonneg_left hB_R (by positivity : 0 ≤ (2 : ℝ) ^ ℓ * (Y₁ : ℝ) ^ ℓ)
      linarith
    linarith
  have hmvt_clean : ∫ t in Set.Icc (-T₁) T₁, ‖Q_prev_r t ^ ℓ * R_cur_v t‖ ^ 2 ≤
      10 ^ 10 * L ^ 2 * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) := by
    dsimp only at hmvt
    have hrew : 40 * (T₁ + (((2 * Y₁) ^ ℓ * B : ℕ) : ℝ)) *
          (16 * (64 : ℝ) ^ 3 * L ^ 2 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 / (((Y₁ : ℝ) ^ ℓ) * (A : ℝ))) =
        (40 * 16 * (64 : ℝ) ^ 3) * L ^ 2 *
          (((T₁ + (((2 * Y₁) ^ ℓ * B : ℕ) : ℝ)) / Y_prod) * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) := by
      dsimp [Y_prod]; ring
    rw [hrew] at hmvt
    have h1 := hmvt.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT_N_ratio (sq_nonneg _)) (by positivity))
    have hconst : (40 * 16 * (64 : ℝ) ^ 3) * 20 ≤ 10 ^ 10 := by norm_num
    have h2 : 0 ≤ L ^ 2 * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) := by positivity
    have h1' : ∫ t in Set.Icc (-T₁) T₁, ‖Q_prev_r t ^ ℓ * R_cur_v t‖ ^ 2 ≤
        ((40 * 16 * (64 : ℝ) ^ 3) * 20) * (L ^ 2 * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2)) :=
      h1.trans_eq (by ring)
    exact (h1'.trans (mul_le_mul_of_nonneg_right hconst h2)).trans_eq (by ring)
  have hfac_exp : (2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 ≤
      Real.exp ((α_cur - α_prev) * u_v) * (log Q_cur) ^ 3 := by
    have hfac : ((Nat.factorial ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast factorial_le_pow_self ℓ
    have hlog_fac : (2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 ≤ Real.exp (3 * (ℓ : ℝ) * log (log Q_cur)) := by
      have h2_le : (2 : ℝ) ≤ Real.exp (log (log Q_cur)) := by
        rw [Real.exp_log (by linarith only [hlogQcur_gt4])]; linarith only [hlogQcur_gt4]
      have hℓ_le' : (ℓ : ℝ) ≤ Real.exp (log (log Q_cur)) := by
        rw [Real.exp_log (by linarith only [hlogQcur_gt4])]; exact hℓ_le_logQ
      have h2pow : (2 : ℝ) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * log (log Q_cur)) := by
        have := pow_le_pow_left₀ (by norm_num) h2_le ℓ
        rwa [← Real.exp_nat_mul] at this
      have hfpow : ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * (ℓ : ℝ) * log (log Q_cur)) := by
        have h1 : ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 ≤ ((ℓ : ℝ) ^ ℓ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 2
        have h3 : ((ℓ : ℝ) ^ ℓ) ^ 2 ≤ ((Real.exp (log (log Q_cur))) ^ ℓ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le' ℓ) 2
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at h3
        have hexp : (2 : ℕ) * ((ℓ : ℕ) * log (log Q_cur)) = 2 * (ℓ : ℝ) * log (log Q_cur) := by push_cast; ring
        rw [hexp] at h3; exact h1.trans h3
      calc (2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2
          ≤ Real.exp ((ℓ : ℝ) * log (log Q_cur)) * Real.exp (2 * (ℓ : ℝ) * log (log Q_cur)) :=
            mul_le_mul h2pow hfpow (sq_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (3 * (ℓ : ℝ) * log (log Q_cur)) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_le : 3 * (ℓ : ℝ) * log (log Q_cur) ≤ (α_cur - α_prev) * u_v + 3 * log (log Q_cur) := by
      have h1 : (ℓ : ℝ) ≤ 2 * u_v / log P_prev + 1 := by
        have := div_le_div_of_nonneg_left huv_pos.le (by linarith only [hPprev_log] : 0 < log P_prev / 2) hur_lo
        linarith only [hℓ_le, this, show u_v / (log P_prev / 2) = 2 * u_v / log P_prev by ring]
      have hll_nn : 0 ≤ log (log Q_cur) := Real.log_nonneg (by linarith only [hlogQcur_gt4])
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)) hll_nn
      have h3 : 3 * (2 * u_v / log P_prev) * log (log Q_cur) ≤ (α_cur - α_prev) * u_v := by
        have hm := mul_le_mul_of_nonneg_left hnotfar (by positivity : 0 ≤ 6 * u_v / log P_prev)
        have heq : (6 * u_v / log P_prev) * (((α_cur - α_prev) / 8) * log P_prev) =
            (3 / 4) * ((α_cur - α_prev) * u_v) := by field_simp [show log P_prev ≠ 0 by linarith only [hPprev_log]]; ring
        have hpos : 0 ≤ (α_cur - α_prev) * u_v := mul_nonneg (by linarith only [hα_lt]) huv_pos.le
        have hlhs : 3 * (2 * u_v / log P_prev) * log (log Q_cur) = (6 * u_v / log P_prev) * log (log Q_cur) := by ring
        linarith only [hm, heq, hpos, hlhs]
      have hadd : 3 * (2 * u_v / log P_prev + 1) * log (log Q_cur) =
          3 * (2 * u_v / log P_prev) * log (log Q_cur) + 3 * log (log Q_cur) := by ring
      linarith only [h2, h3, hadd]
    calc (2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2
        ≤ Real.exp (3 * (ℓ : ℝ) * log (log Q_cur)) := hlog_fac
      _ ≤ Real.exp ((α_cur - α_prev) * u_v + 3 * log (log Q_cur)) := Real.exp_le_exp.2 hexp_le
      _ = Real.exp ((α_cur - α_prev) * u_v) * Real.exp (3 * log (log Q_cur)) := Real.exp_add _ _
      _ = Real.exp ((α_cur - α_prev) * u_v) * (log Q_cur) ^ 3 := by
          congr 1; rw [show (3 : ℝ) * log (log Q_cur) = ((3 : ℕ) : ℝ) * log (log Q_cur) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith only [hlogQcur_gt4])]
  have hEr_meas : MeasurableSet E_r := by
    have hc := (continuous_prime_dirichlet_poly P_prev_r).norm
    exact hEj_meas.inter (measurableSet_lt measurable_const hc.measurable)
  have hEr_sub : E_r ⊆ Set.Icc (-T₁) T₁ := Set.inter_subset_left.trans hEj_sub
  have hQprev_cont : Continuous Q_prev_r := continuous_prime_dirichlet_poly P_prev_r
  have hQcur_cont : Continuous Q_cur_v := continuous_prime_dirichlet_poly P_cur_v
  have hRcur_cont : Continuous R_cur_v := continuous_weighted_dirichlet_poly _ b_m
  have hQR_int : IntegrableOn (fun t => ‖Q_cur_v t * R_cur_v t‖ ^ 2) E_r :=
    ((hQcur_cont.mul hRcur_cont).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hEr_sub
  have hQRℓ_cont : Continuous (fun t => ‖Q_prev_r t ^ ℓ * R_cur_v t‖ ^ 2) :=
    (((hQprev_cont.pow ℓ).mul hRcur_cont).norm.pow 2)
  have hpt_Er : ∀ t ∈ E_r, ‖Q_cur_v t * R_cur_v t‖ ^ 2 ≤
      Real.exp (2 * (ℓ : ℝ) * α_prev * u_r - 2 * α_cur * u_v) * ‖Q_prev_r t ^ ℓ * R_cur_v t‖ ^ 2 := by
    intro t ht
    have hq_sm : ‖Q_cur_v t‖ ≤ Real.exp (-α_cur * u_v) := hsmall_v t ht.1
    have hq_lg : Real.exp (-α_prev * u_r) < ‖Q_prev_r t‖ := ht.2
    have h1_le : 1 ≤ Real.exp (2 * (ℓ : ℝ) * α_prev * u_r) * ‖Q_prev_r t‖ ^ (2 * ℓ) := by
      have hpos : Real.exp (-(α_prev * u_r)) ≤ ‖Q_prev_r t‖ := by
        rw [show -(α_prev * u_r) = -α_prev * u_r by ring]; exact hq_lg.le
      have hmul : 1 ≤ Real.exp (α_prev * u_r) * ‖Q_prev_r t‖ := by
        have h := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (α_prev * u_r)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      have hpow := pow_le_pow_left₀ zero_le_one hmul (2 * ℓ)
      rw [one_pow, mul_pow, ← Real.exp_nat_mul] at hpow
      have heq : ((2 * ℓ : ℕ) : ℝ) * (α_prev * u_r) = 2 * (ℓ : ℝ) * α_prev * u_r := by push_cast; ring
      rwa [heq] at hpow
    have hsq_sm : ‖Q_cur_v t‖ ^ 2 ≤ Real.exp (-2 * α_cur * u_v) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hq_sm 2
      rw [← Real.exp_nat_mul] at h
      have heq : (2 : ℕ) * (-α_cur * u_v) = -2 * α_cur * u_v := by push_cast; ring
      rwa [heq] at h
    rw [norm_mul, mul_pow, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm ℓ 2]
    calc ‖Q_cur_v t‖ ^ 2 * ‖R_cur_v t‖ ^ 2
        ≤ Real.exp (-2 * α_cur * u_v) * (1 * ‖R_cur_v t‖ ^ 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hsq_sm (sq_nonneg _)
      _ ≤ Real.exp (-2 * α_cur * u_v) * ((Real.exp (2 * (ℓ : ℝ) * α_prev * u_r) * ‖Q_prev_r t‖ ^ (2 * ℓ)) * ‖R_cur_v t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)) (Real.exp_pos _).le
      _ = Real.exp (2 * (ℓ : ℝ) * α_prev * u_r - 2 * α_cur * u_v) * (‖Q_prev_r t‖ ^ (2 * ℓ) * ‖R_cur_v t‖ ^ 2) := by
          have hexp_add : Real.exp (-2 * α_cur * u_v) * Real.exp (2 * (ℓ : ℝ) * α_prev * u_r) =
              Real.exp (2 * (ℓ : ℝ) * α_prev * u_r - 2 * α_cur * u_v) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-2 * α_cur * u_v) * (Real.exp (2 * (ℓ : ℝ) * α_prev * u_r) * ‖Q_prev_r t‖ ^ (2 * ℓ) * ‖R_cur_v t‖ ^ 2)
              = (Real.exp (-2 * α_cur * u_v) * Real.exp (2 * (ℓ : ℝ) * α_prev * u_r)) * (‖Q_prev_r t‖ ^ (2 * ℓ) * ‖R_cur_v t‖ ^ 2) := by ring
            _ = _ := by rw [hexp_add]
  have hexp_diff : Real.exp (2 * (ℓ : ℝ) * α_prev * u_r - 2 * α_cur * u_v) ≤
      Real.exp (2 * log Q_prev) * Real.exp (-2 * (α_cur - α_prev) * u_v) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ℓ : ℝ) * u_r ≤ u_v + u_r := by
      have := mul_le_mul_of_nonneg_right hℓ_le hur_pos.le
      rw [add_mul, div_mul_cancel₀ _ hur_pos.ne', one_mul] at this; exact this
    have h2 : 2 * α_prev * ((ℓ : ℝ) * u_r) ≤ 2 * α_prev * (u_v + u_r) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * α_prev * u_r ≤ 2 * log Q_prev := by nlinarith only [hα_pos, hα_lt, hα_le, hur_pos, hur_hi]
    linarith only [h2, h3]
  have hint_mono := setIntegral_mono_on hQR_int
    ((hQRℓ_cont.continuousOn.integrableOn_Icc.mono_set hEr_sub).const_mul _) hEr_meas hpt_Er
  have hsub_int : ∫ t in E_r, ‖Q_prev_r t ^ ℓ * R_cur_v t‖ ^ 2 ≤
      ∫ t in Set.Icc (-T₁) T₁, ‖Q_prev_r t ^ ℓ * R_cur_v t‖ ^ 2 :=
    setIntegral_mono_set hQRℓ_cont.continuousOn.integrableOn_Icc
      (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hEr_sub)
  calc ∫ t in E_r, ‖Q_cur_v t * R_cur_v t‖ ^ 2
      ≤ Real.exp (2 * (ℓ : ℝ) * α_prev * u_r - 2 * α_cur * u_v) *
          ∫ t in E_r, ‖Q_prev_r t ^ ℓ * R_cur_v t‖ ^ 2 := by
        rw [← integral_const_mul]; exact hint_mono
    _ ≤ (Real.exp (2 * log Q_prev) * Real.exp (-2 * (α_cur - α_prev) * u_v)) *
          (10 ^ 10 * L ^ 2 * (Real.exp ((α_cur - α_prev) * u_v) * (log Q_cur) ^ 3)) :=
        mul_le_mul hexp_diff ((hsub_int.trans hmvt_clean).trans (mul_le_mul_of_nonneg_left hfac_exp (by positivity)))
          (setIntegral_nonneg hEr_meas fun _ _ => sq_nonneg _) (by positivity)
    _ = 10 ^ 10 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
          Real.exp (-(α_cur - α_prev) * u_v)) := by
        have hexp_mul : Real.exp (-2 * (α_cur - α_prev) * u_v) * Real.exp ((α_cur - α_prev) * u_v) =
            Real.exp (-(α_cur - α_prev) * u_v) := by rw [← Real.exp_add]; congr 1; ring
        calc (Real.exp (2 * log Q_prev) * Real.exp (-2 * (α_cur - α_prev) * u_v)) *
              (10 ^ 10 * L ^ 2 * (Real.exp ((α_cur - α_prev) * u_v) * (log Q_cur) ^ 3))
            = 10 ^ 10 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
                (Real.exp (-2 * (α_cur - α_prev) * u_v) * Real.exp ((α_cur - α_prev) * u_v))) := by ring
          _ = _ := by rw [hexp_mul]
    _ ≤ 10 ^ 12 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
          Real.exp (-(α_cur - α_prev) * u_v)) := by
        have hnn : 0 ≤ L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) * Real.exp (-(α_cur - α_prev) * u_v)) := by
          positivity
        have hc : (10 ^ 10 : ℝ) ≤ 10 ^ 12 := by norm_num
        have hstep := mul_le_mul_of_nonneg_right hc hnn
        calc 10 ^ 10 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) * Real.exp (-(α_cur - α_prev) * u_v))
            = (10 ^ 10 : ℝ) * (L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) * Real.exp (-(α_cur - α_prev) * u_v))) := by ring
          _ ≤ (10 ^ 12 : ℝ) * (L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) * Real.exp (-(α_cur - α_prev) * u_v))) := hstep
          _ = 10 ^ 12 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) * Real.exp (-(α_cur - α_prev) * u_v)) := by ring

/-- **Bound on `T_j` (`2 ≤ j ≤ J`)** (MR Section 8.2):
Combines `ramare_cofactor_decomp` with `prime_power_mvt_product` on the previous interval `(P_prev, Q_prev]`. -/
lemma mr_bound_Tj
    {Y L T₁ P_prev Q_prev P_cur Q_cur α_prev α_cur : ℝ}
    (hY : 10000 ≤ Y) (hL : 0 ≤ L) (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ Y)
    (hPprev_ge2 : 2 ≤ P_prev) (hPprev_log : 4 ≤ log P_prev) (hPQ_prev : P_prev < Q_prev)
    (hQprev_Pcur : Q_prev < P_cur) (hPcur_log : 4 ≤ log P_cur) (hPQ_cur : P_cur < Q_cur)
    (hQcur_le : Q_cur ≤ 2 * √Y)
    (hα_pos : 0 < α_prev) (hα_lt : α_prev < α_cur) (hα_le : α_cur ≤ 1)
    {H_prev H_cur : ℕ} (hHprev : 4 ≤ H_prev) (hHcur : 4 ≤ H_cur) (hHcurY : (H_cur : ℝ) ≤ Y)
    (hnotfar : log (log Q_cur) ≤ ((α_cur - α_prev) / 8) * log P_prev)
    (hgap : 100 * log Q_prev + 4 * log (H_cur : ℝ) + 4 * log (H_prev : ℝ) ≤
      ((α_cur - α_prev) / 4) * log P_cur)
    {P_main : Finset ℕ} (hPm_prime : ∀ p ∈ P_main, p.Prime)
    (hPm_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ))
    {z : ℕ → ℝ} (hz : ∀ p ∈ P_main, |z p| ≤ L)
    (S_other : ℕ → Prop) [DecidablePred S_other]
    (hS_inv : ∀ q ∈ (Nat.primesLE ⌊Q_cur⌋₊).filter (fun q : ℕ => P_cur < (q : ℝ)),
      ∀ m : ℕ, S_other (q * m) ↔ S_other m)
    {E_j : Set ℝ} (hEj_meas : MeasurableSet E_j) (hEj_sub : E_j ⊆ Set.Icc (-T₁) T₁)
    (hsmall : ∀ t ∈ E_j, ∀ v ∈ Icc ⌊(H_cur : ℝ) * log P_cur⌋₊ ⌊(H_cur : ℝ) * log Q_cur⌋₊,
      ‖∑ q ∈ ((Nat.primesLE ⌊Q_cur⌋₊).filter (fun q : ℕ => P_cur < (q : ℝ))).filter
          (fun q : ℕ => Real.exp ((v : ℝ) / (H_cur : ℝ)) < (q : ℝ) ∧
            (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_cur : ℝ))),
        ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        Real.exp (-α_cur * ((v : ℝ) / (H_cur : ℝ))))
    (hlarge : ∀ t ∈ E_j, ∃ r ∈ Icc ⌊(H_prev : ℝ) * log P_prev⌋₊ ⌊(H_prev : ℝ) * log Q_prev⌋₊,
      Real.exp (-α_prev * ((r : ℝ) / (H_prev : ℝ))) <
      ‖∑ q ∈ ((Nat.primesLE ⌊Q_prev⌋₊).filter (fun q : ℕ => P_prev < (q : ℝ))).filter
          (fun q : ℕ => Real.exp ((r : ℝ) / (H_prev : ℝ)) < (q : ℝ) ∧
            (q : ℝ) ≤ Real.exp (((r + 1 : ℕ) : ℝ) / (H_prev : ℝ))),
        ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖) :
    let primes_cur : Finset ℕ := (Nat.primesLE ⌊Q_cur⌋₊).filter (fun q : ℕ => P_cur < (q : ℝ))
    let S : ℕ → Prop := fun k => S_other k ∧ ∃ q ∈ primes_cur, q ∣ k
    let c_S : ℕ → ℂ := fun n => ∑ p ∈ P_main, if p ∣ n ∧ S (n / p) then (z p : ℂ) else 0
    let D_S : ℝ → ℂ := fun t =>
      ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊, c_S n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    ∫ t in E_j, ‖D_S t‖ ^ 2 ≤
      10 ^ 14 * L ^ 2 * (1 / Q_prev ^ 2 + 1 / (H_cur : ℝ) + 1 / P_cur) := by
  intro primes_cur S c_S D_S
  have hPprev_pos : 0 < P_prev := by linarith
  have hQprev_pos : 0 < Q_prev := by linarith
  have hPcur_ge2 : 2 ≤ P_cur := by linarith
  have hPcur_pos : 0 < P_cur := by linarith
  have hQcur_pos : 0 < Q_cur := by linarith
  have hHprev_pos : (0 : ℝ) < H_prev := by exact_mod_cast (by omega : 0 < H_prev)
  have hHcur_pos : (0 : ℝ) < H_cur := by exact_mod_cast (by omega : 0 < H_cur)
  have hlogQprev_gt4 : 4 < log Q_prev := lt_of_le_of_lt hPprev_log (Real.log_lt_log hPprev_pos hPQ_prev)
  have hlogQcur_gt4 : 4 < log Q_cur := lt_of_le_of_lt hPcur_log (Real.log_lt_log hPcur_pos hPQ_cur)
  have hram := ramare_cofactor_decomp (by linarith : 64 ≤ Y) hL hT₁_pos hT₁_le hPcur_ge2 hPQ_cur hQcur_le
    hHcur hHcurY hPm_prime hPm_lo hz S_other hS_inv hEj_meas hEj_sub
  set I_cur : Finset ℕ := Icc ⌊(H_cur : ℝ) * log P_cur⌋₊ ⌊(H_cur : ℝ) * log Q_cur⌋₊
  set I_prev : Finset ℕ := Icc ⌊(H_prev : ℝ) * log P_prev⌋₊ ⌊(H_prev : ℝ) * log Q_prev⌋₊
  set primes_prev : Finset ℕ := (Nat.primesLE ⌊Q_prev⌋₊).filter (fun q : ℕ => P_prev < (q : ℝ))
  let P_cur_v : ℕ → Finset ℕ := fun v =>
    primes_cur.filter (fun q : ℕ => Real.exp ((v : ℝ) / (H_cur : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_cur : ℝ)))
  let P_prev_r : ℕ → Finset ℕ := fun r =>
    primes_prev.filter (fun q : ℕ => Real.exp ((r : ℝ) / (H_prev : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((r + 1 : ℕ) : ℝ) / (H_prev : ℝ)))
  let Q_cur_v : ℕ → ℝ → ℂ := fun v t => ∑ q ∈ P_cur_v v, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  let Q_prev_r : ℕ → ℝ → ℂ := fun r t => ∑ q ∈ P_prev_r r, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  let b_m : ℕ → ℂ := fun m =>
    ∑ p ∈ P_main, if p ∣ m ∧ S_other (m / p)
      then (z p : ℂ) / (((primes_cur.filter (fun r => r ∣ (m / p))).card + 1 : ℕ) : ℂ)
      else 0
  let R_cur_v : ℕ → ℝ → ℂ := fun v t =>
    ∑ m ∈ Ioc ⌊Y / (2 * Real.exp ((v : ℝ) / (H_cur : ℝ)))⌋₊ ⌊4 * Y / Real.exp ((v : ℝ) / (H_cur : ℝ))⌋₊,
      b_m m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  have hvr_bd : ∀ v ∈ I_cur, ∀ r ∈ I_prev,
      let E_r : Set ℝ := E_j ∩ {t : ℝ | Real.exp (-α_prev * ((r : ℝ) / (H_prev : ℝ))) < ‖Q_prev_r r t‖}
      ∫ t in E_r, ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 ≤
        10 ^ 12 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
          Real.exp (-(α_cur - α_prev) * ((v : ℝ) / (H_cur : ℝ)))) := fun v hv r hr =>
    mr_bound_Tj_vr hY hL hT₁_pos hT₁_le hPprev_ge2 hPprev_log hPQ_prev hPcur_ge2 hPcur_log hPQ_cur hQcur_le
      hα_pos hα_lt hα_le hHprev hHcur hnotfar hPm_prime hPm_lo hz S_other hEj_meas hEj_sub hv hr
      (fun t ht => hsmall t ht v hv)
  -- Sum over `r ∈ I_prev` (covering `E_j` by `hlarge`) and `v ∈ I_cur`, using `hgap`!
  have hv_total : ∀ v ∈ I_cur,
      ∫ t in E_j, ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 ≤
        (I_prev.card : ℝ) * (10 ^ 12 * L ^ 2 *
          ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
            Real.exp (-((α_cur - α_prev) / 2) * log P_cur))) := by
    intro v hv
    have hcov : E_j ⊆ ⋃ r ∈ I_prev, (E_j ∩ {t : ℝ | Real.exp (-α_prev * ((r : ℝ) / (H_prev : ℝ))) < ‖Q_prev_r r t‖}) := by
      intro t ht
      obtain ⟨r, hr, hlt⟩ := hlarge t ht
      exact Set.mem_iUnion₂.2 ⟨r, hr, ht, hlt⟩
    have hQR_cont : Continuous (fun t => ‖Q_cur_v v t * R_cur_v v t‖ ^ 2) :=
      ((continuous_prime_dirichlet_poly (P_cur_v v)).mul (continuous_weighted_dirichlet_poly _ b_m)).norm.pow 2
    have hint_union : ∀ (s : Finset ℕ) (f : ℕ → Set ℝ),
        (∀ r ∈ s, MeasurableSet (f r)) →
        (∀ r ∈ s, f r ⊆ Set.Icc (-T₁) T₁) →
        ∫ t in (⋃ r ∈ s, f r), ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 ≤
        ∑ r ∈ s, ∫ t in f r, ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 := by
      intro s f hf_meas hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have hbiU : (⋃ r ∈ insert a s, f r) = f a ∪ ⋃ r ∈ s, f r := by
          ext t; simp only [Set.mem_iUnion, mem_insert, Set.mem_union, exists_prop]
          constructor
          · rintro ⟨r, rfl | hr, ht⟩
            · exact Or.inl ht
            · exact Or.inr ⟨r, hr, ht⟩
          · rintro (ht | ⟨r, hr, ht⟩)
            · exact ⟨a, Or.inl rfl, ht⟩
            · exact ⟨r, Or.inr hr, ht⟩
        rw [hbiU, Finset.sum_insert has]
        have hfa_meas : MeasurableSet (f a) := hf_meas a (mem_insert_self a s)
        have hfs_meas : MeasurableSet (⋃ r ∈ s, f r) :=
          MeasurableSet.biUnion s.countable_toSet fun r hr => hf_meas r (mem_insert_of_mem hr)
        have hfa_int : IntegrableOn (fun t => ‖Q_cur_v v t * R_cur_v v t‖ ^ 2) (f a) :=
          hQR_cont.continuousOn.integrableOn_Icc.mono_set (hf a (mem_insert_self a s))
        have hfs_sub : (⋃ r ∈ s, f r) ⊆ Set.Icc (-T₁) T₁ := Set.iUnion₂_subset fun r hr => hf r (mem_insert_of_mem hr)
        have hfs_int : IntegrableOn (fun t => ‖Q_cur_v v t * R_cur_v v t‖ ^ 2) (⋃ r ∈ s, f r) :=
          hQR_cont.continuousOn.integrableOn_Icc.mono_set hfs_sub
        have hunion_split : f a ∪ (⋃ r ∈ s, f r) = f a ∪ ((⋃ r ∈ s, f r) \ f a) := by
          ext t; simp only [Set.mem_union, Set.mem_sdiff]; tauto
        have hdiff_int : IntegrableOn (fun t => ‖Q_cur_v v t * R_cur_v v t‖ ^ 2) ((⋃ r ∈ s, f r) \ f a) :=
          hfs_int.mono_set Set.sdiff_subset
        have hdiff_le : ∫ t in ((⋃ r ∈ s, f r) \ f a), ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 ≤
            ∫ t in (⋃ r ∈ s, f r), ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 :=
          setIntegral_mono_set hfs_int (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall Set.sdiff_subset)
        rw [hunion_split, setIntegral_union disjoint_sdiff_self_right (hfs_meas.diff hfa_meas) hfa_int hdiff_int]
        exact add_le_add le_rfl (hdiff_le.trans (ih (fun r hr => hf_meas r (mem_insert_of_mem hr))
          (fun r hr => hf r (mem_insert_of_mem hr))))
    have hstep1 : ∫ t in E_j, ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 ≤
        ∑ r ∈ I_prev, ∫ t in (E_j ∩ {t : ℝ | Real.exp (-α_prev * ((r : ℝ) / (H_prev : ℝ))) < ‖Q_prev_r r t‖}),
          ‖Q_cur_v v t * R_cur_v v t‖ ^ 2 := by
      have hU_sub : (⋃ r ∈ I_prev, (E_j ∩ {t : ℝ | Real.exp (-α_prev * ((r : ℝ) / (H_prev : ℝ))) < ‖Q_prev_r r t‖})) ⊆
          Set.Icc (-T₁) T₁ := Set.iUnion₂_subset fun _ _ => Set.inter_subset_left.trans hEj_sub
      exact (setIntegral_mono_set (hQR_cont.continuousOn.integrableOn_Icc.mono_set hU_sub)
        (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hcov)).trans
        (hint_union I_prev _
          (fun r _ => hEj_meas.inter (measurableSet_lt measurable_const (continuous_prime_dirichlet_poly (P_prev_r r)).norm.measurable))
          (fun _ _ => Set.inter_subset_left.trans hEj_sub))
    have huv_lo : log P_cur / 2 ≤ (v : ℝ) / (H_cur : ℝ) := by
      have h1 : (H_cur : ℝ) * log P_cur - 1 < (⌊(H_cur : ℝ) * log P_cur⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((H_cur : ℝ) * log P_cur)]
      have h2 : (⌊(H_cur : ℝ) * log P_cur⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast (mem_Icc.1 hv).1
      have hH4 : (4 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast hHcur
      rw [le_div_iff₀ hHcur_pos]; nlinarith
    have hexp_mono : Real.exp (-(α_cur - α_prev) * ((v : ℝ) / (H_cur : ℝ))) ≤
        Real.exp (-((α_cur - α_prev) / 2) * log P_cur) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc ∫ t in E_j, ‖Q_cur_v v t * R_cur_v v t‖ ^ 2
        ≤ ∑ r ∈ I_prev, (10 ^ 12 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
            Real.exp (-(α_cur - α_prev) * ((v : ℝ) / (H_cur : ℝ))))) :=
          hstep1.trans (Finset.sum_le_sum fun r hr => hvr_bd v hv r hr)
      _ ≤ ∑ _r ∈ I_prev, (10 ^ 12 * L ^ 2 * ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
            Real.exp (-((α_cur - α_prev) / 2) * log P_cur))) :=
          Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_mono (by positivity)) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound `#I_cur ≤ 2 H_cur log Q_cur`, `#I_prev ≤ 2 H_prev log Q_prev`, and use `hgap` to crush everything into `1 / Q_prev^2`!
  have hcard_Icur : (I_cur.card : ℝ) ≤ 2 * ((H_cur : ℝ) * log Q_cur) := by
    dsimp [I_cur]; rw [Nat.card_Icc]
    have h1 : (⌊(H_cur : ℝ) * log Q_cur⌋₊ + 1 - ⌊(H_cur : ℝ) * log P_cur⌋₊ : ℕ) ≤ ⌊(H_cur : ℝ) * log Q_cur⌋₊ + 1 := Nat.sub_le _ _
    have h2 : (⌊(H_cur : ℝ) * log Q_cur⌋₊ : ℝ) ≤ (H_cur : ℝ) * log Q_cur := Nat.floor_le (by positivity)
    have hH4 : (4 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast hHcur
    have h4 : ((⌊(H_cur : ℝ) * log Q_cur⌋₊ + 1 - ⌊(H_cur : ℝ) * log P_cur⌋₊ : ℕ) : ℝ) ≤ (⌊(H_cur : ℝ) * log Q_cur⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    nlinarith only [h2, h4, hH4, hlogQcur_gt4]
  have hcard_Iprev : (I_prev.card : ℝ) ≤ 2 * ((H_prev : ℝ) * log Q_prev) := by
    dsimp [I_prev]; rw [Nat.card_Icc]
    have h1 : (⌊(H_prev : ℝ) * log Q_prev⌋₊ + 1 - ⌊(H_prev : ℝ) * log P_prev⌋₊ : ℕ) ≤ ⌊(H_prev : ℝ) * log Q_prev⌋₊ + 1 := Nat.sub_le _ _
    have h2 : (⌊(H_prev : ℝ) * log Q_prev⌋₊ : ℝ) ≤ (H_prev : ℝ) * log Q_prev := Nat.floor_le (by positivity)
    have hH4 : (4 : ℝ) ≤ (H_prev : ℝ) := by exact_mod_cast hHprev
    have h4 : ((⌊(H_prev : ℝ) * log Q_prev⌋₊ + 1 - ⌊(H_prev : ℝ) * log P_prev⌋₊ : ℕ) : ℝ) ≤ (⌊(H_prev : ℝ) * log Q_prev⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    nlinarith only [h2, h4, hH4, hlogQprev_gt4]
  have hcrush : (I_cur.card : ℝ) ^ 2 * (I_prev.card : ℝ) * (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
      Real.exp (-((α_cur - α_prev) / 2) * log P_cur) ≤ 8 / Q_prev ^ 2 := by
    have hlogQcur_le : log Q_cur ≤ Q_prev := by
      have h1 : log (log Q_cur) ≤ log Q_prev := by
        have hα1 : (α_cur - α_prev) / 8 ≤ 1 := by linarith
        calc log (log Q_cur) ≤ ((α_cur - α_prev) / 8) * log P_prev := hnotfar
          _ ≤ 1 * log P_prev := mul_le_mul_of_nonneg_right hα1 (by linarith)
          _ = log P_prev := one_mul _
          _ ≤ log Q_prev := (Real.log_lt_log hPprev_pos hPQ_prev).le
      calc log Q_cur = Real.exp (log (log Q_cur)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (log Q_prev) := Real.exp_le_exp.2 h1
        _ = Q_prev := Real.exp_log hQprev_pos
    have hlogQprev_le : log Q_prev ≤ Q_prev := (Real.log_le_sub_one_of_pos hQprev_pos).trans (by linarith)
    have hpre : (I_cur.card : ℝ) ^ 2 * (I_prev.card : ℝ) * (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) ≤
        8 * Real.exp (2 * log (H_cur : ℝ) + log (H_prev : ℝ) + 8 * log Q_prev) := by
      have h1 : (I_cur.card : ℝ) ^ 2 * (I_prev.card : ℝ) * (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) ≤
          (2 * ((H_cur : ℝ) * log Q_cur)) ^ 2 * (2 * ((H_prev : ℝ) * log Q_prev)) *
            (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_Icur 2)
          hcard_Iprev (Nat.cast_nonneg _) (by positivity)) (by positivity)
      have h2 : (2 * ((H_cur : ℝ) * log Q_cur)) ^ 2 * (2 * ((H_prev : ℝ) * log Q_prev)) *
            (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) =
          8 * ((H_cur : ℝ) ^ 2 * (H_prev : ℝ) * (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 5 * log Q_prev)) := by ring
      have h3 : Real.exp (2 * log Q_prev) * (log Q_cur) ^ 5 * log Q_prev ≤ Q_prev ^ 8 := by
        have heq : Real.exp (2 * log Q_prev) = Q_prev ^ 2 := by
          rw [show (2 : ℝ) * log Q_prev = ((2 : ℕ) : ℝ) * log Q_prev by norm_num, Real.exp_nat_mul, Real.exp_log hQprev_pos]
        rw [heq]
        calc Q_prev ^ 2 * (log Q_cur) ^ 5 * log Q_prev
            ≤ Q_prev ^ 2 * Q_prev ^ 5 * Q_prev :=
              mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogQcur_le 5) (sq_nonneg _))
                hlogQprev_le (by linarith) (by positivity)
          _ = Q_prev ^ 8 := by ring
      have hexp_eq : (H_cur : ℝ) ^ 2 * (H_prev : ℝ) * Q_prev ^ 8 =
          Real.exp (2 * log (H_cur : ℝ) + log (H_prev : ℝ) + 8 * log Q_prev) := by
        rw [Real.exp_add, Real.exp_add,
          show (2 : ℝ) * log (H_cur : ℝ) = ((2 : ℕ) : ℝ) * log (H_cur : ℝ) by norm_num,
          show (8 : ℝ) * log Q_prev = ((8 : ℕ) : ℝ) * log Q_prev by norm_num,
          Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log hHcur_pos, Real.exp_log hHprev_pos, Real.exp_log hQprev_pos]
      rw [h2] at h1
      exact h1.trans (by rw [← hexp_eq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by norm_num))
    have hlogHcur_nn : 0 ≤ log (H_cur : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H_cur))
    have hlogHprev_nn : 0 ≤ log (H_prev : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H_prev))
    have hexp_neg : 2 * log (H_cur : ℝ) + log (H_prev : ℝ) + 8 * log Q_prev - ((α_cur - α_prev) / 2) * log P_cur ≤
        -(2 * log Q_prev) := by
      linarith [hgap, hlogHcur_nn, hlogHprev_nn, hlogQprev_gt4]
    calc (I_cur.card : ℝ) ^ 2 * (I_prev.card : ℝ) * (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
            Real.exp (-((α_cur - α_prev) / 2) * log P_cur)
        ≤ 8 * Real.exp (2 * log (H_cur : ℝ) + log (H_prev : ℝ) + 8 * log Q_prev) *
            Real.exp (-((α_cur - α_prev) / 2) * log P_cur) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = 8 * Real.exp (2 * log (H_cur : ℝ) + log (H_prev : ℝ) + 8 * log Q_prev - ((α_cur - α_prev) / 2) * log P_cur) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 8 * Real.exp (-(2 * log Q_prev)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_neg) (by norm_num)
      _ = 8 / Q_prev ^ 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv,
            show (2 : ℝ) * log Q_prev = ((2 : ℕ) : ℝ) * log Q_prev by norm_num,
            Real.exp_nat_mul, Real.exp_log hQprev_pos]
  have hmain : 2 * (I_cur.card : ℝ) * (∑ v ∈ I_cur, ∫ t in E_j, ‖Q_cur_v v t * R_cur_v v t‖ ^ 2) ≤
      16 * 10 ^ 12 * L ^ 2 / Q_prev ^ 2 := by
    calc 2 * (I_cur.card : ℝ) * (∑ v ∈ I_cur, ∫ t in E_j, ‖Q_cur_v v t * R_cur_v v t‖ ^ 2)
        ≤ 2 * (I_cur.card : ℝ) * ∑ _v ∈ I_cur,
            ((I_prev.card : ℝ) * (10 ^ 12 * L ^ 2 *
              ((Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
                Real.exp (-((α_cur - α_prev) / 2) * log P_cur)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_total) (by positivity)
      _ = 2 * 10 ^ 12 * L ^ 2 * ((I_cur.card : ℝ) ^ 2 * (I_prev.card : ℝ) *
            (Real.exp (2 * log Q_prev) * (log Q_cur) ^ 3) *
              Real.exp (-((α_cur - α_prev) / 2) * log P_cur)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * 10 ^ 12 * L ^ 2 * (8 / Q_prev ^ 2) := mul_le_mul_of_nonneg_left hcrush (by positivity)
      _ = 16 * 10 ^ 12 * L ^ 2 / Q_prev ^ 2 := by ring
  have hcomb : 16 * 10 ^ 12 * L ^ 2 / Q_prev ^ 2 + 10 ^ 6 * L ^ 2 * (1 / (H_cur : ℝ) + 1 / P_cur) ≤
      10 ^ 14 * L ^ 2 * (1 / Q_prev ^ 2 + 1 / (H_cur : ℝ) + 1 / P_cur) := by
    have ha : 0 ≤ L ^ 2 * (1 / Q_prev ^ 2) := by positivity
    have hb : 0 ≤ L ^ 2 * (1 / (H_cur : ℝ) + 1 / P_cur) := by positivity
    linarith [show 16 * 10 ^ 12 * L ^ 2 / Q_prev ^ 2 = 16 * 10 ^ 12 * (L ^ 2 * (1 / Q_prev ^ 2)) by ring,
      show 10 ^ 6 * L ^ 2 * (1 / (H_cur : ℝ) + 1 / P_cur) = 10 ^ 6 * (L ^ 2 * (1 / (H_cur : ℝ) + 1 / P_cur)) by ring,
      show 10 ^ 14 * L ^ 2 * (1 / Q_prev ^ 2 + 1 / (H_cur : ℝ) + 1 / P_cur) =
        10 ^ 14 * (L ^ 2 * (1 / Q_prev ^ 2)) + 10 ^ 14 * (L ^ 2 * (1 / (H_cur : ℝ) + 1 / P_cur)) by ring]
  exact hram.trans ((add_le_add hmain le_rfl).trans hcomb)

/-- **Measure Bound on `U`** (MR Section 8.3 simplified via `prime_power_mvt_pure`):
If `U ⊆ [-T₁, T₁]` is measurable and for every `t ∈ U` there exists `v ∈ I_J` with
`‖Q_{J, v} t‖ > exp(-α_J * v / H_J)`, then `(volume U).toReal ≤ Y ^ (3 * α₀)`. -/
lemma mr_measure_U_bound
    {Y T₁ P_J Q_J α₀ α_J : ℝ}
    (hY : 10000 ≤ Y) (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ Y)
    (hPJ_ge2 : 2 ≤ P_J) (hPJ_log : 4 ≤ log P_J) (hPQ_J : P_J < Q_J)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 100) (hαJ_pos : 0 < α_J) (hαJ_le : α_J ≤ 3 * α₀ / 4)
    {H_J : ℕ} (hHJ : 4 ≤ H_J)
    (hPJ_big : (32 / α₀) * log (log Y) ≤ log P_J)
    (hQJ_small : log Q_J ≤ (α₀ / 16) * log Y)
    (hHJ_small : (H_J : ℝ) * log Q_J ≤ Y ^ (α₀ / 4))
    (hY_big : Real.exp (128 / α₀) ≤ Y)
    {U : Set ℝ} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc (-T₁) T₁)
    (hlarge : ∀ t ∈ U, ∃ v ∈ Icc ⌊(H_J : ℝ) * log P_J⌋₊ ⌊(H_J : ℝ) * log Q_J⌋₊,
      Real.exp (-α_J * ((v : ℝ) / (H_J : ℝ))) <
      ‖∑ q ∈ ((Nat.primesLE ⌊Q_J⌋₊).filter (fun q : ℕ => P_J < (q : ℝ))).filter
          (fun q : ℕ => Real.exp ((v : ℝ) / (H_J : ℝ)) < (q : ℝ) ∧
            (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_J : ℝ))),
        ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖) :
    (volume U).toReal ≤ Y ^ (3 * α₀) := by
  have hY_pos : 0 < Y := by linarith
  have hPJ_pos : 0 < P_J := by linarith
  have hQJ_pos : 0 < Q_J := by linarith
  have hHJ_pos : (0 : ℝ) < H_J := by exact_mod_cast (by omega : 0 < H_J)
  have hlogY_ge : 128 / α₀ ≤ log Y := by
    have := Real.log_le_log (Real.exp_pos _) hY_big; rwa [Real.log_exp] at this
  have hlogY_gt4 : 4 < log Y := by
    have : (128 : ℝ) ≤ 128 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
    linarith
  have hlogQJ_gt4 : 4 < log Q_J := lt_of_le_of_lt hPJ_log (Real.log_lt_log hPJ_pos hPQ_J)
  set I_J : Finset ℕ := Icc ⌊(H_J : ℝ) * log P_J⌋₊ ⌊(H_J : ℝ) * log Q_J⌋₊
  set primes_J : Finset ℕ := (Nat.primesLE ⌊Q_J⌋₊).filter (fun q : ℕ => P_J < (q : ℝ))
  let P_v : ℕ → Finset ℕ := fun v =>
    primes_J.filter (fun q : ℕ => Real.exp ((v : ℝ) / (H_J : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_J : ℝ)))
  let Q_v : ℕ → ℝ → ℂ := fun v t => ∑ q ∈ P_v v, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  let U_v : ℕ → Set ℝ := fun v => U ∩ {t : ℝ | Real.exp (-α_J * ((v : ℝ) / (H_J : ℝ))) < ‖Q_v v t‖}
  -- Bound `(volume (U_v v)).toReal ≤ 10^10 * Y ^ (2 * α₀)` for each `v ∈ I_J`!
  have hv_meas : ∀ v ∈ I_J, (volume (U_v v)).toReal ≤ 10 ^ 10 * Y ^ (2 * α₀) := by
    intro v hv
    set u_v : ℝ := (v : ℝ) / (H_J : ℝ)
    have huv_lo : log P_J / 2 ≤ u_v := by
      have h1 : (H_J : ℝ) * log P_J - 1 < (⌊(H_J : ℝ) * log P_J⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((H_J : ℝ) * log P_J)]
      have h2 : (⌊(H_J : ℝ) * log P_J⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast (mem_Icc.1 hv).1
      have hH4 : (4 : ℝ) ≤ (H_J : ℝ) := by exact_mod_cast hHJ
      dsimp [u_v]; rw [le_div_iff₀ hHJ_pos]; nlinarith
    have huv_hi : u_v ≤ log Q_J := by
      have h1 : (v : ℝ) ≤ (⌊(H_J : ℝ) * log Q_J⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.1 hv).2
      have h2 : (⌊(H_J : ℝ) * log Q_J⌋₊ : ℝ) ≤ (H_J : ℝ) * log Q_J := Nat.floor_le (by positivity)
      dsimp [u_v]; rw [div_le_iff₀ hHJ_pos]; linarith
    have huv_pos : 0 < u_v := by linarith
    set ℓ : ℕ := ⌈log Y / u_v⌉₊
    have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.2 (div_pos (by linarith) huv_pos)
    have hℓ_ge : log Y ≤ (ℓ : ℝ) * u_v := by
      have := Nat.le_ceil (log Y / u_v); rwa [div_le_iff₀ huv_pos] at this
    have hℓ_le : (ℓ : ℝ) ≤ log Y / u_v + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hℓ_le_logY : (ℓ : ℝ) ≤ log Y := by
      have h1 : log Y / u_v ≤ log Y / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      linarith
    set Y₁ : ℕ := ⌊Real.exp u_v⌋₊
    have hexp_uv_ge4 : (4 : ℝ) ≤ Real.exp u_v := by
      have h2 : log 4 ≤ 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
      calc (4 : ℝ) = Real.exp (log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp u_v := Real.exp_le_exp.2 (by linarith)
    have hY1_ge2 : 2 ≤ Y₁ := (Nat.le_floor_iff (by positivity)).2 (by norm_num; linarith)
    have hY1_ge_half : Real.exp u_v / 2 ≤ (Y₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u_v)]
    have hPv_prime : ∀ q ∈ P_v v, q.Prime := fun q hq =>
      (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hq).1).1).2
    have hPv_bds : ∀ q ∈ P_v v, Y₁ < q ∧ q ≤ 2 * Y₁ := by
      intro q hq
      have hq1 : Real.exp u_v < (q : ℝ) := (mem_filter.1 hq).2.1
      have hq2 : (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_J : ℝ)) := (mem_filter.1 hq).2.2
      have h1 : Y₁ < q := (Nat.floor_lt (by positivity)).2 hq1
      have heH_le : Real.exp (1 / (H_J : ℝ)) ≤ 3 / 2 := by
        have h14 : 1 / (H_J : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hHJ)
        have h := Real.exp_bound (x := 1 / (H_J : ℝ)) (by rw [abs_of_pos (by positivity)]; linarith) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (H_J : ℝ))] at h
        have habs := (abs_le.1 h).2
        have hpos1 : 0 ≤ 1 / (H_J : ℝ) := by positivity
        have hsq : (1 / (H_J : ℝ)) ^ 2 ≤ 1 / 16 := by nlinarith only [h14, hpos1]
        linarith only [habs, h14, hsq]
      have hq_le2 : (q : ℝ) ≤ 2 * (Y₁ : ℝ) := by
        have hexp_eq : Real.exp (((v + 1 : ℕ) : ℝ) / (H_J : ℝ)) = Real.exp u_v * Real.exp (1 / (H_J : ℝ)) := by
          dsimp [u_v]; rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
        have hfl : Real.exp u_v - 1 < (Y₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u_v)]
        rw [hexp_eq] at hq2
        have hmul : Real.exp u_v * Real.exp (1 / (H_J : ℝ)) ≤ Real.exp u_v * (3 / 2) :=
          mul_le_mul_of_nonneg_left heH_le (Real.exp_pos _).le
        linarith
      exact ⟨h1, by exact_mod_cast hq_le2⟩
    -- Apply `prime_power_mvt_pure`!
    have hmvt := prime_power_mvt_pure hY1_ge2 hPv_prime hPv_bds (ℓ := ℓ) hT₁_pos
    have hY1_pow : Y / (2 : ℝ) ^ ℓ ≤ (Y₁ : ℝ) ^ ℓ := by
      have h1 : Real.exp ((ℓ : ℝ) * u_v) / (2 : ℝ) ^ ℓ ≤ (Y₁ : ℝ) ^ ℓ := by
        have h := pow_le_pow_left₀ (by positivity) hY1_ge_half ℓ
        rw [div_pow, ← Real.exp_nat_mul] at h; exact h
      have h2 : Y ≤ Real.exp ((ℓ : ℝ) * u_v) := by
        calc Y = Real.exp (log Y) := (Real.exp_log hY_pos).symm
          _ ≤ Real.exp ((ℓ : ℝ) * u_v) := Real.exp_le_exp.2 hℓ_ge
      exact (div_le_div_of_nonneg_right h2 (by positivity)).trans h1
    have hratio : (T₁ + 2 * ((2 * Y₁ : ℕ) : ℝ) ^ ℓ) / (Y₁ : ℝ) ^ ℓ ≤ 3 * (2 : ℝ) ^ ℓ := by
      rw [div_le_iff₀ (by positivity)]
      have hT : T₁ ≤ (2 : ℝ) ^ ℓ * (Y₁ : ℝ) ^ ℓ := by
        have h := mul_le_mul_of_nonneg_left hY1_pow (by positivity : 0 ≤ (2 : ℝ) ^ ℓ)
        rw [mul_div_cancel₀ _ (by positivity)] at h; linarith
      have h2Y : 2 * ((2 * Y₁ : ℕ) : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ ℓ * (Y₁ : ℝ) ^ ℓ := by
        push_cast; rw [mul_pow]; ring
      linarith
    have hmvt_clean : ∫ t in Set.Icc (-T₁) T₁, ‖Q_v v t ^ ℓ‖ ^ 2 ≤
        10 ^ 10 * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) := by
      dsimp only at hmvt
      have hrew : 40 * (T₁ + 2 * ((2 * Y₁ : ℕ) : ℝ) ^ ℓ) *
            (64 * (64 : ℝ) ^ 3 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 / (Y₁ : ℝ) ^ ℓ) =
          (40 * 64 * (64 : ℝ) ^ 3) * (((T₁ + 2 * ((2 * Y₁ : ℕ) : ℝ) ^ ℓ) / (Y₁ : ℝ) ^ ℓ) *
            ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) := by ring
      rw [hrew] at hmvt
      have h1 := hmvt.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)) (by positivity))
      have hconst : (40 * 64 * (64 : ℝ) ^ 3) * 3 ≤ 10 ^ 10 := by norm_num
      have h2 : 0 ≤ (2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 := by positivity
      have h1' : ∫ t in Set.Icc (-T₁) T₁, ‖Q_v v t ^ ℓ‖ ^ 2 ≤
          ((40 * 64 * (64 : ℝ) ^ 3) * 3) * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) :=
        h1.trans_eq (by ring)
      exact h1'.trans (mul_le_mul_of_nonneg_right hconst h2)
    -- Combine `exp(2 ℓ α_J u_v) * (2^ℓ * (ℓ!)^2) ≤ Y ^ (2 * α₀)`!
    have hexp_all : Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) ≤
        Y ^ (2 * α₀) := by
      have hfac : ((Nat.factorial ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast factorial_le_pow_self ℓ
      have hlog_fac : (2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 ≤ Real.exp (3 * (ℓ : ℝ) * log (log Y)) := by
        have h2_le : (2 : ℝ) ≤ Real.exp (log (log Y)) := by rw [Real.exp_log (by linarith)]; linarith
        have hℓ_le' : (ℓ : ℝ) ≤ Real.exp (log (log Y)) := by rw [Real.exp_log (by linarith)]; exact hℓ_le_logY
        have h2pow : (2 : ℝ) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * log (log Y)) := by
          have := pow_le_pow_left₀ (by norm_num) h2_le ℓ; rwa [← Real.exp_nat_mul] at this
        have hfpow : ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * (ℓ : ℝ) * log (log Y)) := by
          have h1 : ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 ≤ ((ℓ : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 2
          have h2 : ((ℓ : ℝ) ^ ℓ) ^ 2 ≤ ((Real.exp (log (log Y))) ^ ℓ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le' ℓ) 2
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at h2
          have hexp : (2 : ℕ) * ((ℓ : ℕ) * log (log Y)) = 2 * (ℓ : ℝ) * log (log Y) := by push_cast; ring
          rw [hexp] at h2; exact h1.trans h2
        calc (2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2
            ≤ Real.exp ((ℓ : ℝ) * log (log Y)) * Real.exp (2 * (ℓ : ℝ) * log (log Y)) :=
              mul_le_mul h2pow hfpow (sq_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (3 * (ℓ : ℝ) * log (log Y)) := by rw [← Real.exp_add]; congr 1; ring
      have h3ℓ : 3 * (ℓ : ℝ) * log (log Y) ≤ (α₀ / 4) * log Y := by
        have h1 : (ℓ : ℝ) ≤ 2 * log Y / log P_J + 1 := by
          have := div_le_div_of_nonneg_left (by linarith : 0 ≤ log Y) (by linarith : 0 < log P_J / 2) huv_lo
          linarith [show log Y / (log P_J / 2) = 2 * log Y / log P_J by ring]
        have hll_pos : 0 < log (log Y) := Real.log_pos (by linarith)
        have h2 : 3 * (2 * log Y / log P_J) * log (log Y) ≤ (3 * α₀ / 16) * log Y := by
          have hinv : log (log Y) / log P_J ≤ α₀ / 32 := by
            rw [div_le_iff₀ (by linarith : 0 < log P_J)]
            have hm := mul_le_mul_of_nonneg_left hPJ_big (by positivity : 0 ≤ α₀ / 32)
            have heq : (α₀ / 32) * ((32 / α₀) * log (log Y)) = log (log Y) := by field_simp [hα₀_pos.ne']
            linarith
          have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 6 * log Y)
          linarith [show 3 * (2 * log Y / log P_J) * log (log Y) = (6 * log Y) * (log (log Y) / log P_J) by ring,
            show (6 * log Y) * (α₀ / 32) = (3 * α₀ / 16) * log Y by ring]
        have h3 : 3 * log (log Y) ≤ (α₀ / 16) * log Y := by
          have ha : log (log Y) ≤ (α₀ / 32) * log P_J := by
            have hm := mul_le_mul_of_nonneg_left hPJ_big (by positivity : 0 ≤ α₀ / 32)
            have heq : (α₀ / 32) * ((32 / α₀) * log (log Y)) = log (log Y) := by field_simp [hα₀_pos.ne']
            linarith only [hm, heq]
          have hb : log P_J ≤ (α₀ / 16) * log Y :=
            (Real.log_lt_log hPJ_pos hPQ_J).le.trans hQJ_small
          have hc : (α₀ / 32) * log P_J ≤ (α₀ / 32) * ((α₀ / 16) * log Y) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          have hd : 3 * ((α₀ / 32) * ((α₀ / 16) * log Y)) ≤ (α₀ / 16) * log Y := by
            have hpos : 0 ≤ (α₀ / 16) * log Y := by positivity
            nlinarith only [hα₀_le, hα₀_pos, hpos]
          linarith only [ha, hc, hd]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)) hll_pos.le
        have hadd : 3 * (2 * log Y / log P_J + 1) * log (log Y) =
            3 * (2 * log Y / log P_J) * log (log Y) + 3 * log (log Y) := by ring
        linarith only [hm, h2, h3, hadd]
      have h2ℓα : 2 * (ℓ : ℝ) * α_J * u_v ≤ (7 * α₀ / 4) * log Y := by
        have h1 : (ℓ : ℝ) * u_v ≤ log Y + u_v := by
          have := mul_le_mul_of_nonneg_right hℓ_le huv_pos.le
          rw [add_mul, div_mul_cancel₀ _ huv_pos.ne', one_mul] at this; exact this
        have h2 : 2 * α_J * ((ℓ : ℝ) * u_v) ≤ (3 * α₀ / 2) * (log Y + log Q_J) :=
          mul_le_mul (by linarith only [hαJ_le]) (by linarith only [h1, huv_hi]) (by positivity) (by positivity)
        have h3 : (3 * α₀ / 2) * log Q_J ≤ (α₀ / 4) * log Y := by
          have hm := mul_le_mul_of_nonneg_left hQJ_small (by positivity : 0 ≤ 3 * α₀ / 2)
          have hpos : 0 ≤ α₀ * log Y := by positivity
          have hstep : (3 * α₀ / 2) * ((α₀ / 16) * log Y) ≤ (α₀ / 4) * log Y := by
            nlinarith only [hα₀_le, hα₀_pos, hpos]
          linarith only [hm, hstep]
        have heq1 : 2 * (ℓ : ℝ) * α_J * u_v = 2 * α_J * ((ℓ : ℝ) * u_v) := by ring
        have heq2 : (3 * α₀ / 2) * (log Y + log Q_J) = (3 * α₀ / 2) * log Y + (3 * α₀ / 2) * log Q_J := by ring
        linarith only [h2, h3, heq1, heq2]
      calc Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2)
          ≤ Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * Real.exp (3 * (ℓ : ℝ) * log (log Y)) :=
            mul_le_mul_of_nonneg_left hlog_fac (Real.exp_pos _).le
        _ = Real.exp (2 * (ℓ : ℝ) * α_J * u_v + 3 * (ℓ : ℝ) * log (log Y)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (2 * α₀ * log Y) := Real.exp_le_exp.2 (by linarith)
        _ = Y ^ (2 * α₀) := by rw [Real.rpow_def_of_pos hY_pos]; congr 1; ring
    -- Integrate `1 ≤ exp(2 ℓ α_J u_v) * ‖Q_v v t ^ ℓ‖ ^ 2` over `U_v v ⊆ [-T₁, T₁]`!
    have hUv_meas : MeasurableSet (U_v v) :=
      hU_meas.inter (measurableSet_lt measurable_const (continuous_prime_dirichlet_poly (P_v v)).norm.measurable)
    have hUv_sub : U_v v ⊆ Set.Icc (-T₁) T₁ := Set.inter_subset_left.trans hU_sub
    have hQℓ_cont : Continuous (fun t => ‖Q_v v t ^ ℓ‖ ^ 2) :=
      ((continuous_prime_dirichlet_poly (P_v v)).pow ℓ).norm.pow 2
    have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (U_v v) :=
      continuousOn_const.integrableOn_Icc.mono_set hUv_sub
    have hvol_eq : (volume (U_v v)).toReal = ∫ _t in U_v v, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
    have hpt_1 : ∀ t ∈ U_v v, (1 : ℝ) ≤ Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * ‖Q_v v t ^ ℓ‖ ^ 2 := by
      intro t ht
      have hpos : Real.exp (-(α_J * u_v)) ≤ ‖Q_v v t‖ := by
        have hlt : Real.exp (-α_J * u_v) < ‖Q_v v t‖ := ht.2
        have : -α_J * u_v = -(α_J * u_v) := by ring
        rw [this] at hlt; exact hlt.le
      have hmul : 1 ≤ Real.exp (α_J * u_v) * ‖Q_v v t‖ := by
        have h := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (α_J * u_v)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      have hpow := pow_le_pow_left₀ zero_le_one hmul (2 * ℓ)
      rw [one_pow, mul_pow, ← Real.exp_nat_mul] at hpow
      have heq1 : ((2 * ℓ : ℕ) : ℝ) * (α_J * u_v) = 2 * (ℓ : ℝ) * α_J * u_v := by push_cast; ring
      have heq2 : ‖Q_v v t‖ ^ (2 * ℓ) = ‖Q_v v t ^ ℓ‖ ^ 2 := by rw [norm_pow, ← pow_mul, mul_comm]
      rwa [heq1, heq2] at hpow
    have hsub_int : ∫ t in U_v v, ‖Q_v v t ^ ℓ‖ ^ 2 ≤ ∫ t in Set.Icc (-T₁) T₁, ‖Q_v v t ^ ℓ‖ ^ 2 :=
      setIntegral_mono_set hQℓ_cont.continuousOn.integrableOn_Icc
        (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hUv_sub)
    calc (volume (U_v v)).toReal = ∫ _t in U_v v, (1 : ℝ) := hvol_eq
      _ ≤ ∫ t in U_v v, Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * ‖Q_v v t ^ ℓ‖ ^ 2 :=
          setIntegral_mono_on h1_int ((hQℓ_cont.continuousOn.integrableOn_Icc.mono_set hUv_sub).const_mul _)
            hUv_meas hpt_1
      _ = Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * ∫ t in U_v v, ‖Q_v v t ^ ℓ‖ ^ 2 := integral_const_mul _ _
      _ ≤ Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * (10 ^ 10 * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsub_int.trans hmvt_clean) (Real.exp_pos _).le
      _ = 10 ^ 10 * (Real.exp (2 * (ℓ : ℝ) * α_J * u_v) * ((2 : ℝ) ^ ℓ * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2)) := by ring
      _ ≤ 10 ^ 10 * Y ^ (2 * α₀) := mul_le_mul_of_nonneg_left hexp_all (by positivity)
  -- Union bound over `v ∈ I_J`: `(volume U).toReal ≤ #I_J * 10^10 * Y^(2 α₀) ≤ Y^(3 α₀)`!
  have hcov : U ⊆ ⋃ v ∈ I_J, U_v v := fun t ht => by
    obtain ⟨v, hv, hlt⟩ := hlarge t ht
    exact Set.mem_iUnion₂.2 ⟨v, hv, ht, hlt⟩
  have hU_fin : volume U ≤ ∑ v ∈ I_J, volume (U_v v) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le I_J U_v)
  have hUv_ne_top : ∀ v ∈ I_J, volume (U_v v) ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (Set.inter_subset_left.trans hU_sub))
  have hvol_le : (volume U).toReal ≤ ∑ v ∈ I_J, (volume (U_v v)).toReal := by
    have hsum_ne : (∑ v ∈ I_J, volume (U_v v)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun v hv => hUv_ne_top v hv
    calc (volume U).toReal ≤ (∑ v ∈ I_J, volume (U_v v)).toReal := ENNReal.toReal_mono hsum_ne hU_fin
      _ = ∑ v ∈ I_J, (volume (U_v v)).toReal := ENNReal.toReal_sum hUv_ne_top
  have hcard_IJ : (I_J.card : ℝ) ≤ 2 * ((H_J : ℝ) * log Q_J) := by
    dsimp [I_J]; rw [Nat.card_Icc]
    have h1 : (⌊(H_J : ℝ) * log Q_J⌋₊ + 1 - ⌊(H_J : ℝ) * log P_J⌋₊ : ℕ) ≤ ⌊(H_J : ℝ) * log Q_J⌋₊ + 1 := Nat.sub_le _ _
    have h2 : (⌊(H_J : ℝ) * log Q_J⌋₊ : ℝ) ≤ (H_J : ℝ) * log Q_J := Nat.floor_le (by positivity)
    have hH4 : (4 : ℝ) ≤ (H_J : ℝ) := by exact_mod_cast hHJ
    have h4 : ((⌊(H_J : ℝ) * log Q_J⌋₊ + 1 - ⌊(H_J : ℝ) * log P_J⌋₊ : ℕ) : ℝ) ≤ (⌊(H_J : ℝ) * log Q_J⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    nlinarith only [h2, h4, hH4, hlogQJ_gt4]
  have hconst_le : 2 * (10 ^ 10 : ℝ) ≤ Y ^ (α₀ / 4) := by
    have h1 : Real.exp 32 ≤ Y ^ (α₀ / 4) := by
      rw [Real.rpow_def_of_pos hY_pos]
      refine Real.exp_le_exp.2 ?_
      have hm := mul_le_mul_of_nonneg_right hlogY_ge (by positivity : 0 ≤ α₀ / 4)
      have heq : (128 / α₀) * (α₀ / 4) = 32 := by field_simp [hα₀_pos.ne']; ring
      linarith
    have h2 : (2 * 10 ^ 10 : ℝ) ≤ Real.exp 32 := by
      have he52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one] at this
        norm_num at this; linarith
      have hpow := pow_le_pow_left₀ (by norm_num) he52 32
      rw [← Real.exp_nat_mul, mul_one] at hpow
      have hnum : (2 * 10 ^ 10 : ℝ) ≤ (5 / 2 : ℝ) ^ (32 : ℕ) := by norm_num
      linarith
    exact h2.trans h1
  calc (volume U).toReal
      ≤ ∑ v ∈ I_J, (volume (U_v v)).toReal := hvol_le
    _ ≤ ∑ _v ∈ I_J, (10 ^ 10 * Y ^ (2 * α₀)) := Finset.sum_le_sum hv_meas
    _ = (I_J.card : ℝ) * (10 ^ 10 * Y ^ (2 * α₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Y ^ (α₀ / 4)) * (10 ^ 10 * Y ^ (2 * α₀)) :=
        mul_le_mul_of_nonneg_right (hcard_IJ.trans (mul_le_mul_of_nonneg_left hHJ_small (by norm_num))) (by positivity)
    _ = (2 * 10 ^ 10) * Y ^ (α₀ / 4) * Y ^ (2 * α₀) := by ring
    _ ≤ Y ^ (α₀ / 4) * Y ^ (α₀ / 4) * Y ^ (2 * α₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le (by positivity)) (by positivity)
    _ = Y ^ (5 * α₀ / 2) := by rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
    _ ≤ Y ^ (3 * α₀) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-! ### Section 4: Main Theorem (`mr_medium_t_bound`) -/

/-- Helper: elementary bound `u ^ 4 ≤ 24 * exp u` for `u ≥ 0`. -/
private lemma pow_four_le_24_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 4 ≤ 24 * Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 5
  have h4 : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ ∑ i ∈ range 5, u ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => u ^ i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) (mem_range.2 (by omega))
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h4
  linarith

/-- Helper: integral over a finite disjoint union of measurable subsets. -/
private lemma setIntegral_biUnion_pairwiseDisjoint_mr {g : ℝ → ℝ} {T : ℝ}
    (hg_cont : Continuous g) (s : Finset ℕ) (f : ℕ → Set ℝ)
    (hf_meas : ∀ j ∈ s, MeasurableSet (f j))
    (hf_sub : ∀ j ∈ s, f j ⊆ Set.Icc (-T) T)
    (hf_disj : (s : Set ℕ).PairwiseDisjoint f) :
    ∫ t in (⋃ j ∈ s, f j), g t = ∑ j ∈ s, ∫ t in f j, g t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hbiU : (⋃ j ∈ insert a s, f j) = f a ∪ ⋃ j ∈ s, f j := by
      ext t; simp only [Set.mem_iUnion, mem_insert, Set.mem_union, exists_prop]
      exact ⟨fun ⟨j, hj, ht⟩ => hj.elim (fun h => Or.inl (h ▸ ht)) (fun h => Or.inr ⟨j, h, ht⟩),
        fun h => h.elim (fun ht => ⟨a, Or.inl rfl, ht⟩) (fun ⟨j, hj, ht⟩ => ⟨j, Or.inr hj, ht⟩)⟩
    have hdisj : Disjoint (f a) (⋃ j ∈ s, f j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hf_disj (Finset.mem_coe.2 (mem_insert_self a s)) (Finset.mem_coe.2 (mem_insert_of_mem hj))
        (fun h => has (h ▸ hj))
    have hs_meas : MeasurableSet (⋃ j ∈ s, f j) :=
      MeasurableSet.biUnion s.countable_toSet fun j hj => hf_meas j (mem_insert_of_mem hj)
    have hfa_int : IntegrableOn g (f a) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set (hf_sub a (mem_insert_self a s))
    have hfs_int : IntegrableOn g (⋃ j ∈ s, f j) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set (Set.iUnion₂_subset fun j hj => hf_sub j (mem_insert_of_mem hj))
    rw [hbiU, setIntegral_union hdisj hs_meas hfa_int hfs_int, Finset.sum_insert has,
      ih (fun j hj => hf_meas j (mem_insert_of_mem hj))
        (fun j hj => hf_sub j (mem_insert_of_mem hj))
        (hf_disj.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))]

/-- Helper: if `(16 / α₀ * (H₁ + 1)) ^ 4 ≤ log Y` and `64 ≤ log Y`, then `(H₁ + 1) * (log Y)^2 ≤ Y^(α₀ / 4)`. -/
private lemma mr_H1_logY_sq_le {α₀ Y : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 100)
    (hY : 10000 ≤ Y) (hlogY_64 : 64 ≤ log Y) {H₁ : ℕ}
    (hK2 : ((16 / α₀ * ((H₁ : ℝ) + 1)) ^ (4 : ℕ)) ≤ log Y) :
    ((H₁ : ℝ) + 1) * (log Y) ^ (2 : ℕ) ≤ Y ^ (α₀ / 4) := by
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < log Y := by linarith
  have hH1_pos : (0 : ℝ) < (H₁ : ℝ) + 1 := by positivity
  have h14 : (16 / α₀) * ((H₁ : ℝ) + 1) ≤ (log Y) ^ ((1 : ℝ) / 4) := by
    have h := Real.rpow_le_rpow (by positivity) hK2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have h41 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by norm_num
    rw [h41, Real.rpow_one] at h; exact h
  have hlog_lhs : log (((H₁ : ℝ) + 1) * (log Y) ^ (2 : ℕ)) ≤ (α₀ / 4) * log Y := by
    rw [Real.log_mul hH1_pos.ne' (by positivity), Real.log_pow]
    have h1 : log ((H₁ : ℝ) + 1) ≤ ((H₁ : ℝ) + 1) := (Real.log_le_sub_one_of_pos hH1_pos).trans (by linarith)
    have h2 : log (log Y) ≤ 4 * (log Y) ^ ((1 : ℝ) / 4) := log_le_four_rpow_quarter (by linarith)
    have h3 : ((H₁ : ℝ) + 1) ≤ (α₀ / 16) * (log Y) ^ ((1 : ℝ) / 4) := by
      have hm := mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ α₀ / 16)
      have heq : (α₀ / 16) * ((16 / α₀) * ((H₁ : ℝ) + 1)) = (H₁ : ℝ) + 1 := by field_simp [hα₀_pos.ne']
      linarith
    have h14_le_logY : (log Y) ^ ((1 : ℝ) / 4) ≤ (α₀ / 64) * log Y := by
      have h16 : 16 / α₀ ≤ (log Y) ^ ((1 : ℝ) / 4) :=
        (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) H₁] : (1 : ℝ) ≤ (H₁ : ℝ) + 1)).trans h14
      have h34 : 64 / α₀ ≤ (log Y) ^ ((3 : ℝ) / 4) := by
        have hcube := pow_le_pow_left₀ (by positivity) h16 3
        rw [← Real.rpow_natCast ((log Y) ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hlogY_pos.le] at hcube
        have hnum : (64 / α₀ : ℝ) ≤ (16 / α₀) ^ (3 : ℕ) := by
          have h16_ge : (1600 : ℝ) ≤ 16 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
          have h16_eq : (64 / α₀ : ℝ) = 4 * (16 / α₀) := by ring
          rw [h16_eq, pow_three]
          nlinarith only [h16_ge]
        have h34eq : ((1 : ℝ) / 4) * ((3 : ℕ) : ℝ) = 3 / 4 := by norm_num
        rw [h34eq] at hcube; exact hnum.trans hcube
      have hprod : log Y = (log Y) ^ ((1 : ℝ) / 4) * (log Y) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hlogY_pos]; norm_num
      have hm := mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ (α₀ / 64) * (log Y) ^ ((1 : ℝ) / 4))
      have heq : (α₀ / 64) * (log Y) ^ ((1 : ℝ) / 4) * (64 / α₀) = (log Y) ^ ((1 : ℝ) / 4) := by field_simp [hα₀_pos.ne']
      rw [heq] at hm
      calc (log Y) ^ ((1 : ℝ) / 4) ≤ (α₀ / 64) * (log Y) ^ ((1 : ℝ) / 4) * (log Y) ^ ((3 : ℝ) / 4) := hm
        _ = (α₀ / 64) * ((log Y) ^ ((1 : ℝ) / 4) * (log Y) ^ ((3 : ℝ) / 4)) := by ring
        _ = (α₀ / 64) * log Y := by rw [← hprod]
    have hα16 : (α₀ / 16) * (log Y) ^ ((1 : ℝ) / 4) ≤ (α₀ / 16) * log Y :=
      mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h14_le_logY, hα16]
  calc ((H₁ : ℝ) + 1) * (log Y) ^ (2 : ℕ)
      = Real.exp (log (((H₁ : ℝ) + 1) * (log Y) ^ (2 : ℕ))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp ((α₀ / 4) * log Y) := Real.exp_le_exp.2 hlog_lhs
    _ = Y ^ (α₀ / 4) := by rw [Real.rpow_def_of_pos hY_pos]; congr 1; ring

/-- Helper: gap bound `100 log Q_{j-1} + 4 log H_j + 4 log H_{j-1} ≤ ((α_j - α_{j-1}) / 4) log P_j` for `j ≥ 2`. -/
private lemma mr_gap_j_bound {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 100)
    {H : ℕ} (hlogH_basic : ((10 ^ 4 / α₀ : ℝ) ^ (4 : ℕ)) ≤ log (H : ℝ))
    {j : ℕ} (hj2 : 2 ≤ j) :
    100 * log (mrQ H (j - 1)) + 4 * log (mrHStep α₀ H j : ℝ) + 4 * log (mrHStep α₀ H (j - 1) : ℝ) ≤
      ((mrAlpha α₀ j - mrAlpha α₀ (j - 1)) / 4) * log (mrP H j) := by
  obtain ⟨_, hP_bds, hP_gap, _, _, hα_diff⟩ := mr_params_basic hα₀_pos hα₀_le hlogH_basic
  have hjm1 : 1 ≤ j - 1 := by omega
  have hlogH_pos : 0 < log (H : ℝ) := lt_of_lt_of_le (by positivity) hlogH_basic
  dsimp [mrQ, mrP]; rw [Real.log_exp, Real.log_exp, hα_diff j hj2]
  have h1 := hP_gap j hj2
  have hP1_big : 10 ^ 4 / α₀ ≤ mrLogP H 1 := by
    dsimp [mrLogP]; simp
    have h104 : (10 ^ 4 / α₀ : ℝ) ^ (2 : ℕ) ≤ log (H : ℝ) := by
      have h16 : (1 : ℝ) ≤ 10 ^ 4 / α₀ := by rw [one_le_div hα₀_pos]; linarith
      calc (10 ^ 4 / α₀ : ℝ) ^ (2 : ℕ) ≤ (10 ^ 4 / α₀ : ℝ) ^ (4 : ℕ) := pow_le_pow_right₀ h16 (by norm_num)
        _ ≤ log (H : ℝ) := hlogH_basic
    have h := Real.rpow_le_rpow (by positivity) h104 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have h21 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [h21, Real.rpow_one, one_div] at h; exact h
  have hRHS_ge : 300 * mrLogQ H (j - 1) ≤ (α₀ / (8 * (j : ℝ) ^ 2) / 4) * mrLogP H j := by
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α₀ / (8 * (j : ℝ) ^ 2) / 4)
    have heq : (α₀ / (8 * (j : ℝ) ^ 2) / 4) * ((j : ℝ) ^ 2 * mrLogP H 1 * mrLogQ H (j - 1)) =
        (α₀ / 32) * mrLogP H 1 * mrLogQ H (j - 1) := by field_simp [show (j : ℝ) ≠ 0 by positivity]; ring
    have hm2 := mul_le_mul_of_nonneg_left hP1_big (by positivity : 0 ≤ α₀ / 32)
    have heq2 : (α₀ / 32) * (10 ^ 4 / α₀) = 10 ^ 4 / 32 := by field_simp [hα₀_pos.ne']
    have hQ_nn : 0 ≤ mrLogQ H (j - 1) := by linarith [(hP_bds (j - 1) hjm1).1, (hP_bds (j - 1) hjm1).2]
    have hm3 := mul_le_mul_of_nonneg_right (by linarith only [hm2, heq2] : (300 : ℝ) ≤ (α₀ / 32) * mrLogP H 1) hQ_nn
    linarith only [hm1, heq, hm3]
  have hlogH_le : ∀ k : ℕ, 1 ≤ k → k ≤ j → log (mrHStep α₀ H k : ℝ) ≤ 2 * mrLogQ H (j - 1) := by
    intro k hk hkj
    have hH1_le6 : (mrHStep α₀ H 1 : ℝ) ≤ 6 * (mrP H 1) ^ (α₀ / 4) := by
      have h1 : (1 : ℝ) ≤ (mrP H 1) ^ (α₀ / 4) := Real.one_le_rpow
        (by dsimp [mrP]; linarith [Real.add_one_le_exp (mrLogP H 1), (hP_bds 1 le_rfl).1]) (by positivity)
      have h2 : (⌈(mrP H 1) ^ (α₀ / 4)⌉₊ : ℝ) < (mrP H 1) ^ (α₀ / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp [mrHStep]; push_cast; linarith
    have hHk_le : (mrHStep α₀ H k : ℝ) ≤ (j : ℝ) ^ 2 * (6 * (mrP H 1) ^ (α₀ / 4)) := by
      have hEq : (mrHStep α₀ H k : ℝ) = (k : ℝ) ^ 2 * (mrHStep α₀ H 1 : ℝ) := by dsimp [mrHStep]; push_cast; ring
      rw [hEq]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hkj) 2) hH1_le6 (Nat.cast_nonneg _) (by positivity)
    have hlog_bd : log (mrHStep α₀ H k : ℝ) ≤ 2 * log (j : ℝ) + log 6 + (α₀ / 4) * mrLogP H 1 := by
      have hHk_pos : (0 : ℝ) < (mrHStep α₀ H k : ℝ) := by
        dsimp [mrHStep]; exact_mod_cast Nat.mul_pos (pow_pos (by omega : 0 < k) 2) (by omega)
      calc log (mrHStep α₀ H k : ℝ) ≤ log ((j : ℝ) ^ 2 * (6 * (mrP H 1) ^ (α₀ / 4))) :=
            Real.log_le_log hHk_pos hHk_le
        _ = 2 * log (j : ℝ) + log 6 + (α₀ / 4) * mrLogP H 1 := by
            rw [Real.log_mul (by positivity) (by dsimp [mrP]; positivity), Real.log_pow,
              Real.log_mul (by norm_num) (by dsimp [mrP]; positivity),
              Real.log_rpow (by dsimp [mrP]; positivity)]
            dsimp [mrP]; rw [Real.log_exp]; ring
    have hj_leQ : 2 * log (j : ℝ) + log 6 ≤ mrLogQ H (j - 1) := by
      have hj_le : log (j : ℝ) ≤ (j : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h6_le : log 6 ≤ 6 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hQ_ge : 2 * (j : ℝ) + 6 ≤ mrLogQ H (j - 1) := by
        dsimp [mrLogQ]
        have hq_ge : (1000 : ℝ) ≤ log (H : ℝ) / 4 := by
          have h104 : (10 ^ 4 : ℝ) ≤ 10 ^ 4 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
          have h4 : (10 ^ 4 : ℝ) ^ (4 : ℕ) ≤ log (H : ℝ) := (pow_le_pow_left₀ (by positivity) h104 4).trans hlogH_basic
          norm_num at h4; linarith
        have hjm1_ge : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hjm1
        have hpow1 : ((j - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) := by
          calc ((j - 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) := pow_le_pow_right₀ hjm1_ge (by omega)
        have hpow2 : (1000 : ℝ) ≤ (log (H : ℝ) / 4) ^ (j - 1) := by
          calc (1000 : ℝ) ≤ log (H : ℝ) / 4 := hq_ge
            _ = (log (H : ℝ) / 4) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (log (H : ℝ) / 4) ^ (j - 1) := pow_le_pow_right₀ (by linarith) hjm1
        have hmul := mul_le_mul hpow1 hpow2 (by norm_num) (by positivity)
        have hsub_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        linarith only [hmul, hsub_cast, hj2R]
      linarith only [hj_le, h6_le, hQ_ge]
    have hP1_leQ : (α₀ / 4) * mrLogP H 1 ≤ mrLogQ H (j - 1) := by
      have h1 : mrLogP H 1 ≤ mrLogQ H (j - 1) := by
        have hmono : mrLogQ H 1 ≤ mrLogQ H (j - 1) := by
          dsimp [mrLogQ]; simp
          have hq1 : (1 : ℝ) ≤ log (H : ℝ) / 4 := by
            have h104 : (10 ^ 4 : ℝ) ≤ 10 ^ 4 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
            have h4 : (10 ^ 4 : ℝ) ^ (4 : ℕ) ≤ log (H : ℝ) := (pow_le_pow_left₀ (by positivity) h104 4).trans hlogH_basic
            norm_num at h4; linarith
          have hpow1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) := one_le_pow₀ (by exact_mod_cast hjm1)
          have hpow2 : log (H : ℝ) / 4 ≤ (log (H : ℝ) / 4) ^ (j - 1) := by
            calc log (H : ℝ) / 4 = (log (H : ℝ) / 4) ^ (1 : ℕ) := (pow_one _).symm
              _ ≤ (log (H : ℝ) / 4) ^ (j - 1) := pow_le_pow_right₀ hq1 hjm1
          exact hpow2.trans (le_mul_of_one_le_left (by positivity) hpow1)
        exact (hP_bds 1 le_rfl).2.le.trans hmono
      have hQ_nn : 0 ≤ mrLogQ H (j - 1) := by linarith [(hP_bds (j - 1) hjm1).1, (hP_bds (j - 1) hjm1).2]
      nlinarith only [h1, hQ_nn, hα₀_pos, hα₀_le]
    linarith only [hlog_bd, hj_leQ, hP1_leQ]
  have hQ_nn : 0 ≤ mrLogQ H (j - 1) := by linarith only [(hP_bds (j - 1) hjm1).1, (hP_bds (j - 1) hjm1).2]
  linarith only [hRHS_ge, hQ_nn, hlogH_le j (by omega) le_rfl, hlogH_le (j - 1) hjm1 (Nat.sub_le j 1)]

/-- Helper: per-term tail bound `1 / Q_{j-1}^2 + 1 / H_j + 1 / P_j ≤ (3 / j^2) * (1 / B_exp)` for `j ≥ 2`. -/
private lemma mr_term_sum_j {α₀ B_exp : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 100)
    (hB_pos : 0 < B_exp) {H : ℕ} (hlogH_basic : ((10 ^ 4 / α₀ : ℝ) ^ (4 : ℕ)) ≤ log (H : ℝ))
    (hP1_pow_ge : B_exp ≤ (mrP H 1) ^ (α₀ / 4)) {j : ℕ} (hj2 : 2 ≤ j) :
    1 / (mrQ H (j - 1)) ^ 2 + 1 / (mrHStep α₀ H j : ℝ) + 1 / mrP H j ≤
      (3 / (j : ℝ) ^ 2) * (1 / B_exp) := by
  obtain ⟨_, hP_bds, hP_gap, _, _, _⟩ := mr_params_basic hα₀_pos hα₀_le hlogH_basic
  have hjm1 : 1 ≤ j - 1 := by omega
  have h1 : 1 / (mrHStep α₀ H j : ℝ) ≤ (1 / (j : ℝ) ^ 2) * (1 / B_exp) := by
    have hEq : (mrHStep α₀ H j : ℝ) = (j : ℝ) ^ 2 * (mrHStep α₀ H 1 : ℝ) := by dsimp [mrHStep]; push_cast; ring
    have hH1_ge : (mrP H 1) ^ (α₀ / 4) ≤ (mrHStep α₀ H 1 : ℝ) := by
      dsimp [mrHStep]; push_cast; linarith [Nat.le_ceil ((mrP H 1) ^ (α₀ / 4))]
    have hH1_pos : (0 : ℝ) < (mrHStep α₀ H 1 : ℝ) := by
      dsimp [mrHStep]; exact_mod_cast Nat.mul_pos (pow_pos (by omega : 0 < 1) 2) (by omega)
    rw [hEq, one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (hP1_pow_ge.trans hH1_ge) (sq_nonneg _)
  have hQ_ge : (j : ℝ) ^ 2 * (mrP H 1) ^ (α₀ / 4) ≤ (mrQ H (j - 1)) ^ 2 := by
    have hlog_j : 2 * log (j : ℝ) + (α₀ / 4) * mrLogP H 1 ≤ 2 * mrLogQ H (j - 1) := by
      have hj_le : log (j : ℝ) ≤ (j : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hq_ge : (1000 : ℝ) ≤ log (H : ℝ) / 4 := by
        have h104 : (10 ^ 4 : ℝ) ≤ 10 ^ 4 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
        have h4 : (10 ^ 4 : ℝ) ^ (4 : ℕ) ≤ log (H : ℝ) := (pow_le_pow_left₀ (by positivity) h104 4).trans hlogH_basic
        norm_num at h4; linarith
      have hQ_ge1 : (2 * (j : ℝ)) ≤ mrLogQ H (j - 1) := by
        dsimp [mrLogQ]
        have hp1 : ((j - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) := by
          calc ((j - 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) := pow_le_pow_right₀ (by exact_mod_cast hjm1) (by omega)
        have hp2 : (1000 : ℝ) ≤ (log (H : ℝ) / 4) ^ (j - 1) := by
          calc (1000 : ℝ) ≤ log (H : ℝ) / 4 := hq_ge
            _ = (log (H : ℝ) / 4) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (log (H : ℝ) / 4) ^ (j - 1) := pow_le_pow_right₀ (by linarith) hjm1
        have hm := mul_le_mul hp1 hp2 (by norm_num) (by positivity)
        have hsub_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        linarith only [hm, hsub_cast, hj2R]
      have hP1_leQ : mrLogP H 1 ≤ mrLogQ H (j - 1) := by
        have hmono : mrLogQ H 1 ≤ mrLogQ H (j - 1) := by
          dsimp [mrLogQ]; simp
          exact (show log (H : ℝ) / 4 ≤ (log (H : ℝ) / 4) ^ (j - 1) by
            calc log (H : ℝ) / 4 = (log (H : ℝ) / 4) ^ (1 : ℕ) := (pow_one _).symm
              _ ≤ (log (H : ℝ) / 4) ^ (j - 1) := pow_le_pow_right₀ (by linarith) hjm1).trans
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hjm1)))
        exact (hP_bds 1 le_rfl).2.le.trans hmono
      have hP1_nn : 0 ≤ mrLogP H 1 := by linarith [(hP_bds 1 le_rfl).1]
      nlinarith only [hj_le, hQ_ge1, hP1_leQ, hP1_nn, hα₀_pos, hα₀_le]
    calc (j : ℝ) ^ 2 * (mrP H 1) ^ (α₀ / 4)
        = Real.exp (2 * log (j : ℝ) + (α₀ / 4) * mrLogP H 1) := by
          dsimp [mrP]; rw [Real.exp_add, show (2 : ℝ) * log (j : ℝ) = ((2 : ℕ) : ℝ) * log (j : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by positivity), ← Real.exp_mul, mul_comm (mrLogP H 1)]
      _ ≤ Real.exp (2 * mrLogQ H (j - 1)) := Real.exp_le_exp.2 hlog_j
      _ = (mrQ H (j - 1)) ^ 2 := by
          dsimp [mrQ]; rw [show (2 : ℝ) * mrLogQ H (j - 1) = ((2 : ℕ) : ℝ) * mrLogQ H (j - 1) by norm_num, Real.exp_nat_mul]
  have h2 : 1 / (mrQ H (j - 1)) ^ 2 ≤ (1 / (j : ℝ) ^ 2) * (1 / B_exp) := by
    rw [one_div_mul_one_div, one_div_le_one_div (by dsimp [mrQ]; positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hP1_pow_ge (sq_nonneg _)).trans hQ_ge
  have h3 : 1 / mrP H j ≤ (1 / (j : ℝ) ^ 2) * (1 / B_exp) := by
    have hP_ge_Q2 : (mrQ H (j - 1)) ^ 2 ≤ mrP H j := by
      dsimp [mrQ, mrP]; rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 := hP_gap j hj2
      have hP1_4 : 4 ≤ mrLogP H 1 := (hP_bds 1 le_rfl).1
      have hQ_pos : 0 < mrLogQ H (j - 1) := by linarith [(hP_bds (j - 1) hjm1).1, (hP_bds (j - 1) hjm1).2]
      have hj2_ge : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j))
      calc ((2 : ℕ) : ℝ) * mrLogQ H (j - 1)
          ≤ (1 * 4) * mrLogQ H (j - 1) := by push_cast; linarith only [hQ_pos]
        _ ≤ ((j : ℝ) ^ 2 * mrLogP H 1) * mrLogQ H (j - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hj2_ge hP1_4 (by norm_num) (by positivity)) hQ_pos.le
        _ ≤ mrLogP H j := h1
    exact (one_div_le_one_div_of_le (by dsimp [mrQ]; positivity) hP_ge_Q2).trans h2
  linarith only [h1, h2, h3, show (3 / (j : ℝ) ^ 2) * (1 / B_exp) = 3 * ((1 / (j : ℝ) ^ 2) * (1 / B_exp)) by ring]

/-- Helper: algebraic bound for the `T₁` error term in `mr_medium_t_bound`. -/
private lemma mr_T1_error_le {α₀ L ε B_exp : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 100)
    (hL : 0 < L) (hε : 0 < ε) (hB_ge : 10 ^ 20 * L ^ 2 / (α₀ ^ 4 * ε) ≤ B_exp)
    {H : ℕ} (hlogH_basic : ((10 ^ 4 / α₀ : ℝ) ^ (4 : ℕ)) ≤ log (H : ℝ))
    (hP1_pow_ge : B_exp ≤ (mrP H 1) ^ (α₀ / 4)) :
    10 ^ 7 * L ^ 2 * (((mrHStep α₀ H 1 : ℝ) * log (mrQ H 1)) ^ 2 * (mrP H 1) ^ (-2 * mrAlpha α₀ 1) +
      1 / (mrHStep α₀ H 1 : ℝ) + 1 / mrP H 1) ≤ ε / 16 := by
  obtain ⟨_, hP_bds, _, _, hα_bds, _⟩ := mr_params_basic hα₀_pos hα₀_le hlogH_basic
  have hlogH_pos : 0 < log (H : ℝ) := lt_of_lt_of_le (by positivity) hlogH_basic
  have hB_pos : 0 < B_exp := lt_of_lt_of_le (by positivity) hB_ge
  have hP1_ge2 : 2 ≤ mrP H 1 := by dsimp [mrP]; linarith [Real.add_one_le_exp (mrLogP H 1), (hP_bds 1 le_rfl).1]
  have hP1_pos : 0 < mrP H 1 := by linarith
  have hα1 := hα_bds 1 le_rfl
  have hB_inv : 1 / (mrP H 1) ^ (α₀ / 4) ≤ 1 / B_exp := one_div_le_one_div_of_le hB_pos hP1_pow_ge
  have hterm_H1 : 1 / (mrHStep α₀ H 1 : ℝ) ≤ 1 / B_exp := by
    have h1 : (mrP H 1) ^ (α₀ / 4) ≤ (mrHStep α₀ H 1 : ℝ) := by
      dsimp [mrHStep]; push_cast; linarith [Nat.le_ceil ((mrP H 1) ^ (α₀ / 4))]
    exact (one_div_le_one_div_of_le (by positivity) h1).trans hB_inv
  have hterm_P1 : 1 / mrP H 1 ≤ 1 / B_exp := by
    have h1 : (mrP H 1) ^ (α₀ / 4) ≤ mrP H 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one _)
    exact (one_div_le_one_div_of_le (by positivity) h1).trans hB_inv
  have hterm_main : ((mrHStep α₀ H 1 : ℝ) * log (mrQ H 1)) ^ 2 * (mrP H 1) ^ (-2 * mrAlpha α₀ 1) ≤
      10 ^ 8 / α₀ ^ 4 * (1 / B_exp) := by
    have hH1_le6 : (mrHStep α₀ H 1 : ℝ) ≤ 6 * (mrP H 1) ^ (α₀ / 4) := by
      have h1 : (1 : ℝ) ≤ (mrP H 1) ^ (α₀ / 4) := Real.one_le_rpow (by linarith) (by positivity)
      have h2 : (⌈(mrP H 1) ^ (α₀ / 4)⌉₊ : ℝ) < (mrP H 1) ^ (α₀ / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp [mrHStep]; push_cast; linarith
    have hlogQ1_sq : (log (mrQ H 1)) ^ 2 ≤ (mrLogP H 1) ^ 4 := by
      have h1 : log (mrQ H 1) = (mrLogP H 1) ^ 2 / 4 := by
        dsimp [mrQ, mrLogQ, mrLogP]; rw [Real.log_exp]; simp
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogH_pos.le]; norm_num
      rw [h1, div_pow]
      have : 0 ≤ (mrLogP H 1) ^ 4 := by positivity
      linarith [show ((mrLogP H 1) ^ 2) ^ 2 = (mrLogP H 1) ^ 4 by ring]
    have hlogP1_pow4 : (mrLogP H 1) ^ 4 ≤ 24 * (16 / α₀) ^ 4 * (mrP H 1) ^ (α₀ / 16) := by
      have h := pow_four_le_24_exp (u := (α₀ / 16) * mrLogP H 1) (by dsimp [mrLogP]; positivity)
      rw [mul_pow] at h
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (16 / α₀) ^ 4)
      have hlhs : (16 / α₀) ^ 4 * ((α₀ / 16) ^ 4 * (mrLogP H 1) ^ 4) = (mrLogP H 1) ^ 4 := by
        field_simp [hα₀_pos.ne']
      have hrhs : Real.exp ((α₀ / 16) * mrLogP H 1) = (mrP H 1) ^ (α₀ / 16) := by
        dsimp [mrP]; rw [← Real.exp_mul]; congr 1; ring
      rw [hlhs, hrhs] at hmul; linarith
    have hpow_combine : (mrP H 1) ^ (α₀ / 2) * (mrP H 1) ^ (α₀ / 16) * (mrP H 1) ^ (-2 * mrAlpha α₀ 1) ≤
        (mrP H 1) ^ (-(α₀ / 4)) := by
      rw [← Real.rpow_add hP1_pos, ← Real.rpow_add hP1_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hα1.1])
    have hH1_sq : (mrHStep α₀ H 1 : ℝ) ^ 2 ≤ 36 * (mrP H 1) ^ (α₀ / 2) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hH1_le6 2
      rw [mul_pow, ← Real.rpow_natCast ((mrP H 1) ^ (α₀ / 4)) 2, ← Real.rpow_mul hP1_pos.le] at h
      have heq : (α₀ / 4) * ((2 : ℕ) : ℝ) = α₀ / 2 := by norm_num; ring
      rw [heq] at h; linarith
    calc ((mrHStep α₀ H 1 : ℝ) * log (mrQ H 1)) ^ 2 * (mrP H 1) ^ (-2 * mrAlpha α₀ 1)
        = (mrHStep α₀ H 1 : ℝ) ^ 2 * (log (mrQ H 1)) ^ 2 * (mrP H 1) ^ (-2 * mrAlpha α₀ 1) := by ring
      _ ≤ (36 * (mrP H 1) ^ (α₀ / 2)) * (24 * (16 / α₀) ^ 4 * (mrP H 1) ^ (α₀ / 16)) *
            (mrP H 1) ^ (-2 * mrAlpha α₀ 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hH1_sq (hlogQ1_sq.trans hlogP1_pow4) (sq_nonneg _) (by positivity))
            (by positivity)
      _ = (36 * 24 * 16 ^ 4 / α₀ ^ 4) * ((mrP H 1) ^ (α₀ / 2) * (mrP H 1) ^ (α₀ / 16) * (mrP H 1) ^ (-2 * mrAlpha α₀ 1)) := by ring
      _ ≤ (10 ^ 8 / α₀ ^ 4) * (mrP H 1) ^ (-(α₀ / 4)) := by
          have hconst : (36 * 24 * 16 ^ 4 : ℝ) ≤ 10 ^ 8 := by norm_num
          exact mul_le_mul (div_le_div_of_nonneg_right hconst (by positivity)) hpow_combine (by positivity) (by positivity)
      _ ≤ 10 ^ 8 / α₀ ^ 4 * (1 / B_exp) := by
          rw [Real.rpow_neg hP1_pos.le, ← one_div]
          exact mul_le_mul_of_nonneg_left hB_inv (by positivity)
  have hsum_terms : ((mrHStep α₀ H 1 : ℝ) * log (mrQ H 1)) ^ 2 * (mrP H 1) ^ (-2 * mrAlpha α₀ 1) +
      1 / (mrHStep α₀ H 1 : ℝ) + 1 / mrP H 1 ≤ (2 * 10 ^ 8 / α₀ ^ 4) * (1 / B_exp) := by
    have h1 : (2 : ℝ) ≤ 10 ^ 8 / α₀ ^ 4 := by
      rw [le_div_iff₀ (by positivity)]; have : α₀ ^ 4 ≤ 1 := pow_le_one₀ hα₀_pos.le (by linarith); linarith
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / B_exp)
    linarith only [hm, hterm_main, hterm_H1, hterm_P1,
      show (2 * 10 ^ 8 / α₀ ^ 4) * (1 / B_exp) = (10 ^ 8 / α₀ ^ 4) * (1 / B_exp) + (10 ^ 8 / α₀ ^ 4) * (1 / B_exp) by ring]
  have hinvB : 1 / B_exp ≤ (α₀ ^ 4 * ε) / (10 ^ 20 * L ^ 2) := by
    rw [one_div_le hB_pos (by positivity), one_div_div]; exact hB_ge
  have hm := mul_le_mul_of_nonneg_left hinvB (by positivity : 0 ≤ 10 ^ 7 * L ^ 2 * (2 * 10 ^ 8 / α₀ ^ 4))
  have heq : 10 ^ 7 * L ^ 2 * (2 * 10 ^ 8 / α₀ ^ 4) * (α₀ ^ 4 * ε / (10 ^ 20 * L ^ 2)) = (2 / 10 ^ 5) * ε := by
    field_simp [hα₀_pos.ne', hL.ne']
  have hfin : 10 ^ 7 * L ^ 2 * ((2 * 10 ^ 8 / α₀ ^ 4) * (1 / B_exp)) ≤ ε / 16 := by
    linarith only [hm, heq, hε, show 10 ^ 7 * L ^ 2 * ((2 * 10 ^ 8 / α₀ ^ 4) * (1 / B_exp)) =
      10 ^ 7 * L ^ 2 * (2 * 10 ^ 8 / α₀ ^ 4) * (1 / B_exp) by ring]
  exact (mul_le_mul_of_nonneg_left hsum_terms (by positivity)).trans hfin

set_option maxHeartbeats 600000 in
/-- **Unconditional Matomäki–Radziwiłł Medium-Frequency `L²` Bound**:
For all `L > 0`, `δ ∈ (0, 1/16]`, and `ε > 0`, there exist `H₀ ≥ 16` and, for every `H ≥ H₀`,
`Y₀ ≥ max 10000 (16 * H)` such that for all `Y ≥ Y₀` and all `z : ℕ → ℝ` with `|z p| ≤ L`
for all primes `p`, setting `P_main = {p ≤ Y^(1-δ) prime | p > 4 √Y}`, `T₀ = Y ^ (δ / 16)`,
`T₁ = Y / √H`, and `D(t) = ∑_{n ∈ (Y/2, 4Y]} (∑_{p ∈ P_main, p ∣ n} z p) n^{-1-it}`,
we have `∫ t in Icc (-T₁) T₁ \ Icc (-T₀) T₀, ‖D t‖ ^ 2 ≤ ε`. -/
theorem mr_medium_t_bound {L δ ε : ℝ} (hL : 0 < L) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 16) (hε : 0 < ε) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      ∃ Y₀ : ℝ, max 10000 (16 * (H : ℝ)) ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
        ∀ z : ℕ → ℝ, (∀ p : ℕ, p.Prime → |z p| ≤ L) →
          let P_main : Finset ℕ := (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p : ℕ => 4 * √Y < (p : ℝ))
          let D : ℝ → ℂ := fun t =>
            ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊,
              (∑ p ∈ P_main, if p ∣ n then (z p : ℂ) else 0) *
                ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
          let T₀ : ℝ := Y ^ (δ / 16)
          let T₁ : ℝ := Y / √(H : ℝ)
          ∫ t in (Set.Icc (-T₁) T₁) \ (Set.Icc (-T₀) T₀), ‖D t‖ ^ 2 ≤ ε := by
  -- Step 1: Extract pointwise van der Corput parameters `(δ_v, C_v, Y_vdc)` and choose `α₀`!
  obtain ⟨δ_v, hδv_pos, C_v, hCv_pos, Y_vdc, hYvdc64, hvdc_D⟩ :=
    pointwise_D_bound_van_der_corput hδ_pos (by linarith)
  set α₀ : ℝ := min (1 / 100) (δ_v / 4)
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (by positivity)
  have hα₀_le100 : α₀ ≤ 1 / 100 := min_le_left _ _
  have hα₀_leδv : 4 * α₀ ≤ δ_v := by linarith [min_le_right (1 / 100 : ℝ) (δ_v / 4)]
  -- Step 2: Choose `H₀` large enough so all `H`-dependent error terms (`S^c`, `T_1`, `∑_{j ≥ 2} T_j`) sum to `< ε / 2`!
  set C_sel : ℝ := 3200 * (2 * Real.exp 64 + 1) * (log 2 + 2)
  set K_H1 : ℝ := max ((10 ^ 4 / α₀) ^ (4 : ℕ)) ((512 * C_sel * L ^ 2 / ε) ^ (2 : ℕ))
  set B_exp : ℝ := 10 ^ 20 * (L ^ 2 + 1) / (α₀ ^ 4 * ε) + 2
  set K_H2 : ℝ := ((4 / α₀) * log B_exp) ^ (2 : ℕ)
  set K_H : ℝ := max K_H1 K_H2
  set H₀ : ℕ := max 16 (⌈Real.exp K_H⌉₊ + 1)
  refine ⟨H₀, le_max_left _ _, ?_⟩
  intro H hH
  have hH16 : 16 ≤ H := (le_max_left _ _).trans hH
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hlogH_ge_KH : K_H ≤ log (H : ℝ) := by
    have h1 : Real.exp K_H ≤ (H : ℝ) := by
      have h2 : ⌈Real.exp K_H⌉₊ ≤ H := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogH_basic : ((10 ^ 4 / α₀ : ℝ) ^ (4 : ℕ)) ≤ log (H : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hlogH_ge_KH
  obtain ⟨hP_ratio, hP_bds, hP_gap, hP_notfar, hα_bds, hα_diff⟩ :=
    mr_params_basic hα₀_pos hα₀_le100 hlogH_basic
  have hlogH_pos : 0 < log (H : ℝ) := lt_of_lt_of_le (by positivity) hlogH_basic
  have hsqrtH_ge : 512 * C_sel * L ^ 2 / ε ≤ (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h1 : (512 * C_sel * L ^ 2 / ε) ^ (2 : ℕ) ≤ log (H : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hlogH_ge_KH
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have h21 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [h21, Real.rpow_one] at h2; exact h2
  have hP1_pow_ge : B_exp ≤ (mrP H 1) ^ (α₀ / 4) := by
    have h1 : K_H2 ≤ log (H : ℝ) := (le_max_right _ _).trans hlogH_ge_KH
    have hB_ge2 : (2 : ℝ) ≤ B_exp := by dsimp [B_exp]; linarith [show (0 : ℝ) ≤ 10 ^ 20 * (L ^ 2 + 1) / (α₀ ^ 4 * ε) by positivity]
    have hlogB_pos : 0 < log B_exp := Real.log_pos (by linarith)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp [K_H2] at h2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have h21 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [h21, Real.rpow_one] at h2
    have hlogP1 : mrLogP H 1 = (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by dsimp [mrLogP]; simp
    have h3 : log B_exp ≤ (α₀ / 4) * mrLogP H 1 := by
      rw [hlogP1]
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ α₀ / 4)
      have heq : (α₀ / 4) * ((4 / α₀) * log B_exp) = log B_exp := by field_simp [hα₀_pos.ne']
      linarith
    dsimp [mrP]; rw [← Real.exp_mul]
    calc B_exp = Real.exp (log B_exp) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (mrLogP H 1 * (α₀ / 4)) := Real.exp_le_exp.2 (by linarith)
  -- Step 3: Choose `Y₀(H)` large enough!
  set c_small : ℝ := min (δ / 400) (α₀ / 16)
  have hc_pos : 0 < c_small := lt_min (by positivity) (by positivity)
  set H₁ : ℕ := mrHStep α₀ H 1
  set K_Y1 : ℝ := max (max (mrLogQ H 1 ^ (2 : ℕ)) (1 / c_small ^ 2)) (128 / α₀)
  set K_Y2 : ℝ := max 64 ((16 / α₀ * ((H₁ : ℝ) + 1)) ^ (4 : ℕ))
  set Y_tail : ℝ := (32 * C_v ^ 2 * L ^ 2 / ε + 2) ^ (1 / δ_v)
  set Y₀ : ℝ := max (max 10000 (16 * (H : ℝ))) (max (max Y_vdc Y_tail) (Real.exp (max K_Y1 K_Y2)))
  refine ⟨Y₀, le_max_left _ _, ?_⟩
  intro Y hY z hz P_main D T₀ T₁
  have hY10000 : (10000 : ℝ) ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hY16H : 16 * (H : ℝ) ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hY_vdc : Y_vdc ≤ Y := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hY
  have hY_tail : Y_tail ≤ Y := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hY
  have hY_exp : Real.exp (max K_Y1 K_Y2) ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  have hY_pos : 0 < Y := by linarith
  have hlogY_ge : max K_Y1 K_Y2 ≤ log Y := by
    have := Real.log_le_log (Real.exp_pos _) hY_exp; rwa [Real.log_exp] at this
  have hlogY_64 : (64 : ℝ) ≤ log Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogY_ge
  have hlogY_pos : 0 < log Y := by linarith
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; positivity
  have hT₁_leY : T₁ ≤ Y := by
    dsimp [T₁]
    have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hsq1 : (1 : ℝ) ≤ √(H : ℝ) := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith
    exact div_le_self hY_pos.le hsq1
  -- Step 4: Pick maximal `J ≥ 1` with `mrLogQ H J ≤ √(log Y)`!
  have hex_k : ∃ k : ℕ, 1 ≤ k ∧ (log Y) ^ ((1 : ℝ) / 2) < mrLogQ H k := by
    set k := ⌈(log Y) ^ ((1 : ℝ) / 2)⌉₊ + 1
    refine ⟨k, by omega, ?_⟩
    have h1 : (log Y) ^ ((1 : ℝ) / 2) < (k : ℝ) := by
      dsimp [k]; push_cast; linarith [Nat.le_ceil ((log Y) ^ ((1 : ℝ) / 2))]
    have h2 : (k : ℝ) ≤ mrLogQ H k := by
      dsimp [mrLogQ]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hpow1 : (k : ℝ) ≤ (k : ℝ) ^ (4 * k + 2) := by
        calc (k : ℝ) = (k : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (k : ℝ) ^ (4 * k + 2) := pow_le_pow_right₀ hk1 (by omega)
      have hq1 : (1 : ℝ) ≤ (log (H : ℝ) / 4) ^ k := one_le_pow₀ (by
        have h104 : (10 ^ 4 : ℝ) ≤ 10 ^ 4 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
        have h4 : (10 ^ 4 : ℝ) ^ (4 : ℕ) ≤ log (H : ℝ) := (pow_le_pow_left₀ (by positivity) h104 4).trans hlogH_basic
        norm_num at h4; linarith)
      exact hpow1.trans (le_mul_of_one_le_right (by positivity) hq1)
    linarith
  let k_first := Nat.find hex_k
  have hk_first_spec : 1 ≤ k_first ∧ (log Y) ^ ((1 : ℝ) / 2) < mrLogQ H k_first := Nat.find_spec hex_k
  have hQ1_le_sqrtY : mrLogQ H 1 ≤ (log Y) ^ ((1 : ℝ) / 2) := by
    have h1 : mrLogQ H 1 ^ (2 : ℕ) ≤ log Y :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hlogY_ge
    have hQ1_nn : 0 ≤ mrLogQ H 1 := by dsimp [mrLogQ]; positivity
    have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ1_nn] at h2
    have h21 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [h21, Real.rpow_one] at h2; exact h2
  have hk_first_ge2 : 2 ≤ k_first := by
    by_contra hlt; push Not at hlt
    have hk1 : k_first = 1 := by omega
    linarith [hk1 ▸ hk_first_spec.2, hQ1_le_sqrtY]
  set J : ℕ := k_first - 1
  have hJ1 : 1 ≤ J := by omega
  have hQJ_le_sqrt : mrLogQ H J ≤ (log Y) ^ ((1 : ℝ) / 2) := by
    have hmin := Nat.find_min hex_k (show J < k_first by omega)
    push Not at hmin; exact hmin hJ1
  have hQJp1_gt_sqrt : (log Y) ^ ((1 : ℝ) / 2) < mrLogQ H (J + 1) := by
    rw [show J + 1 = k_first by omega]; exact hk_first_spec.2
  have hsqrtY_le_c : (log Y) ^ ((1 : ℝ) / 2) ≤ c_small * log Y := by
    have h1 : 1 / c_small ^ 2 ≤ log Y :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hlogY_ge
    have h2 : 1 / c_small ≤ (log Y) ^ ((1 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show 1 / c_small ^ 2 = (1 / c_small) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      have h21 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h21, Real.rpow_one] at h; exact h
    have hsq : log Y = (log Y) ^ ((1 : ℝ) / 2) * (log Y) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hlogY_pos]; norm_num
    have hc1 : 1 ≤ c_small * (log Y) ^ ((1 : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_left h2 hc_pos.le
      rwa [mul_one_div_cancel hc_pos.ne'] at hm
    calc (log Y) ^ ((1 : ℝ) / 2)
        ≤ (c_small * (log Y) ^ ((1 : ℝ) / 2)) * (log Y) ^ ((1 : ℝ) / 2) :=
          le_mul_of_one_le_left (by positivity) hc1
      _ = c_small * ((log Y) ^ ((1 : ℝ) / 2) * (log Y) ^ ((1 : ℝ) / 2)) := by ring
      _ = c_small * log Y := by rw [← hsq]
  -- Key consequences for `j ∈ Icc 1 J`:
  have hQJ_le_all : ∀ j ∈ Icc 1 J, mrLogQ H j ≤ (log Y) ^ ((1 : ℝ) / 2) := by
    intro j hj
    have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → mrLogQ H a ≤ mrLogQ H b := by
      intro a b ha hab
      dsimp [mrLogQ]
      have hq1 : 1 ≤ log (H : ℝ) / 4 := by
        have h104 : (10 ^ 4 : ℝ) ≤ 10 ^ 4 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
        have h4 : (10 ^ 4 : ℝ) ^ (4 : ℕ) ≤ log (H : ℝ) := (pow_le_pow_left₀ (by positivity) h104 4).trans hlogH_basic
        norm_num at h4; linarith
      exact mul_le_mul
        ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast hab) _).trans
          (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)))
        (pow_le_pow_right₀ hq1 hab) (by positivity) (by positivity)
    exact (hmono j J (mem_Icc.1 hj).1 (mem_Icc.1 hj).2).trans hQJ_le_sqrt
  have hJ_le_sqrtY : (J : ℝ) ≤ (log Y) ^ ((1 : ℝ) / 2) := by
    have h1 : (J : ℝ) ≤ mrLogQ H J := by
      dsimp [mrLogQ]
      have hJ1R : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      have hp : (J : ℝ) ≤ (J : ℝ) ^ (4 * J + 2) := by
        calc (J : ℝ) = (J : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (J : ℝ) ^ (4 * J + 2) := pow_le_pow_right₀ hJ1R (by omega)
      have hq1 : 1 ≤ (log (H : ℝ) / 4) ^ J := one_le_pow₀ (by
        have h104 : (10 ^ 4 : ℝ) ≤ 10 ^ 4 / α₀ := by rw [le_div_iff₀ hα₀_pos]; nlinarith
        have h4 : (10 ^ 4 : ℝ) ^ (4 : ℕ) ≤ log (H : ℝ) := (pow_le_pow_left₀ (by positivity) h104 4).trans hlogH_basic
        norm_num at h4; linarith)
      exact hp.trans (le_mul_of_one_le_right (by positivity) hq1)
    exact h1.trans hQJ_le_sqrt
  have hQj_le_2sqrtY : ∀ j ∈ Icc 1 J, mrQ H j ≤ 2 * √Y := by
    intro j hj
    have h1 : mrLogQ H j ≤ (1 / 2 : ℝ) * log Y :=
      (hQJ_le_all j hj).trans (hsqrtY_le_c.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (by linarith)) hlogY_pos.le))
    dsimp [mrQ]
    calc Real.exp (mrLogQ H j) ≤ Real.exp ((1 / 2 : ℝ) * log Y) := Real.exp_le_exp.2 h1
      _ = √Y := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hY_pos]; congr 1; ring
      _ ≤ 2 * √Y := by linarith [Real.sqrt_nonneg Y]
  have hH1_logY2_le : ((H₁ : ℝ) + 1) * (log Y) ^ (2 : ℕ) ≤ Y ^ (α₀ / 4) :=
    mr_H1_logY_sq_le hα₀_pos hα₀_le100 hY10000 hlogY_64 (((le_max_right _ _).trans (le_max_right _ _)).trans hlogY_ge)
  have hHj_le_Y : ∀ j ∈ Icc 1 J, (mrHStep α₀ H j : ℝ) ≤ Y := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (log Y) ^ ((1 : ℝ) / 2) :=
      (by exact_mod_cast (mem_Icc.1 hj).2 : (j : ℝ) ≤ (J : ℝ)).trans hJ_le_sqrtY
    have hHj_eq : (mrHStep α₀ H j : ℝ) = (j : ℝ) ^ 2 * (H₁ : ℝ) := by
      dsimp [mrHStep, H₁]; push_cast; ring
    have hj2_le : (j : ℝ) ^ 2 ≤ log Y := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2
      rwa [← Real.rpow_natCast ((log Y) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hlogY_pos.le,
        show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
    calc (mrHStep α₀ H j : ℝ) = (H₁ : ℝ) * (j : ℝ) ^ 2 := by rw [hHj_eq, mul_comm]
      _ ≤ ((H₁ : ℝ) + 1) * (log Y) ^ (2 : ℕ) :=
          mul_le_mul (by linarith) (hj2_le.trans (by nlinarith only [hlogY_64])) (sq_nonneg _) (by positivity)
      _ ≤ Y ^ (α₀ / 4) := hH1_logY2_le
      _ ≤ Y := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one Y)
  -- Step 5: Define `primes_j`, `S`, `D_S`, `D_Sc`, and partition `E₂` into `T_1, ..., T_J, U`!
  let primes_j : ℕ → Finset ℕ := fun j => (Nat.primesLE ⌊mrQ H j⌋₊).filter (fun q : ℕ => mrP H j < (q : ℝ))
  let S : ℕ → Prop := fun k => ∀ j ∈ Icc 1 J, ∃ q ∈ primes_j j, q ∣ k
  let S_except : ℕ → ℕ → Prop := fun j k => ∀ i ∈ (Icc 1 J).erase j, ∃ q ∈ primes_j i, q ∣ k
  let c_S : ℕ → ℂ := fun n => ∑ p ∈ P_main, if p ∣ n ∧ S (n / p) then (z p : ℂ) else 0
  let c_Sc : ℕ → ℂ := fun n => ∑ p ∈ P_main, if p ∣ n ∧ ¬ S (n / p) then (z p : ℂ) else 0
  let D_S : ℝ → ℂ := fun t => ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊, c_S n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  let D_Sc : ℝ → ℂ := fun t => ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊, c_Sc n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  have hD_split : ∀ t : ℝ, D t = D_S t + D_Sc t := by
    intro t; dsimp [D, D_S, D_Sc, c_S, c_Sc]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← add_mul, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ => by by_cases h1 : p ∣ n <;> by_cases h2 : S (n / p) <;> simp [h1, h2]
  -- Pairwise disjointness of `primes_j i` and `primes_j j` (`i ≠ j`) implies `S_except j (q * m) ↔ S_except j m`!
  have hS_inv : ∀ j ∈ Icc 1 J, ∀ q ∈ primes_j j, ∀ m : ℕ, S_except j (q * m) ↔ S_except j m := by
    intro j hj q hq m
    have hq_prime : q.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2
    have hq_gt : mrP H j < (q : ℝ) := (mem_filter.1 hq).2
    have hq_le : (q : ℝ) ≤ mrQ H j :=
      (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hq).1).1 : (q : ℝ) ≤ (⌊mrQ H j⌋₊ : ℝ)).trans
        (Nat.floor_le (by dsimp [mrQ]; positivity))
    have hdisj_primes : ∀ i ∈ (Icc 1 J).erase j, ∀ r ∈ primes_j i, r ≠ q := by
      intro i hi r hr hrq
      subst hrq
      have hij : i ≠ j := (Finset.mem_erase.1 hi).1
      have hi1 : 1 ≤ i := (mem_Icc.1 (Finset.mem_erase.1 hi).2).1
      have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
      have hr_gt : mrP H i < (r : ℝ) := (mem_filter.1 hr).2
      have hr_le : (r : ℝ) ≤ mrQ H i :=
        (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hr).1).1 : (r : ℝ) ≤ (⌊mrQ H i⌋₊ : ℝ)).trans
          (Nat.floor_le (by dsimp [mrQ]; positivity))
      -- Strictly increasing intervals: `a < b ⇒ mrQ H a < mrP H b`!
      have hsep : ∀ a b : ℕ, 1 ≤ a → a < b → mrQ H a < mrP H b := by
        intro a b ha hab
        have hstep : ∀ k : ℕ, 1 ≤ k → mrLogQ H k < mrLogP H (k + 1) := by
          intro k hk
          have h1 := hP_gap (k + 1) (by omega)
          rw [Nat.add_sub_cancel] at h1
          have hP1_4 : 4 ≤ mrLogP H 1 := (hP_bds 1 le_rfl).1
          have hQk_pos : 0 < mrLogQ H k := by linarith only [(hP_bds k hk).1, (hP_bds k hk).2]
          have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)
          calc mrLogQ H k < (1 * 4) * mrLogQ H k := by linarith only [hQk_pos]
            _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * mrLogP H 1) * mrLogQ H k :=
                mul_le_mul_of_nonneg_right (mul_le_mul hk1_ge hP1_4 (by norm_num) (by positivity)) hQk_pos.le
            _ ≤ mrLogP H (k + 1) := h1
        have hlt_log : mrLogQ H a < mrLogP H b := by
          induction b, hab using Nat.le_induction with
          | base => exact hstep a ha
          | succ m hm ih =>
            have h1 : mrLogP H m < mrLogQ H m := (hP_bds m (by omega)).2
            exact ih.trans (h1.trans (hstep m (by omega)))
        exact Real.exp_lt_exp.2 hlt_log
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hsep i j hi1 hlt]
      · linarith [hsep j i hj1 hgt]
    constructor
    · intro h i hi
      obtain ⟨r, hr, hrdvd⟩ := h i hi
      have hr_prime : r.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hr).1).2
      have hcop : r.Coprime q := (Nat.coprime_primes hr_prime hq_prime).2 (hdisj_primes i hi r hr)
      exact ⟨r, hr, hcop.dvd_of_dvd_mul_left hrdvd⟩
    · intro h i hi
      obtain ⟨r, hr, hrdvd⟩ := h i hi
      exact ⟨r, hr, dvd_mul_of_dvd_right hrdvd q⟩
  -- Equivalence `S k ↔ S_except j k ∧ ∃ q ∈ primes_j j, q ∣ k`!
  have hS_iff : ∀ j ∈ Icc 1 J, ∀ k : ℕ, S k ↔ (S_except j k ∧ ∃ q ∈ primes_j j, q ∣ k) := by
    intro j hj k; dsimp [S, S_except]
    constructor
    · intro h; exact ⟨fun i hi => h i (Finset.mem_erase.1 hi).2, h j hj⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hij : i = j
      · exact hij ▸ h2
      · exact h1 i (Finset.mem_erase.2 ⟨hij, hi⟩)
  -- Partition `E₂ = Icc (-T₁) T₁ \ Icc (-T₀) T₀` into `T_set j` (`j ∈ Icc 1 J`) and `U_set`!
  set E₂ : Set ℝ := (Set.Icc (-T₁) T₁) \ (Set.Icc (-T₀) T₀)
  have hE₂_meas : MeasurableSet E₂ := measurableSet_Icc.diff measurableSet_Icc
  have hE₂_sub : E₂ ⊆ Set.Icc (-T₁) T₁ := Set.sdiff_subset
  let I_v : ℕ → Finset ℕ := fun j => Icc ⌊(mrHStep α₀ H j : ℝ) * mrLogP H j⌋₊ ⌊(mrHStep α₀ H j : ℝ) * mrLogQ H j⌋₊
  let Q_jv : ℕ → ℕ → ℝ → ℂ := fun j v t =>
    ∑ q ∈ (primes_j j).filter (fun q : ℕ =>
      Real.exp ((v : ℝ) / (mrHStep α₀ H j : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (mrHStep α₀ H j : ℝ))),
      ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  let A_set : ℕ → Set ℝ := fun j =>
    E₂ ∩ ⋂ v ∈ I_v j, {t : ℝ | ‖Q_jv j v t‖ ≤ Real.exp (-mrAlpha α₀ j * ((v : ℝ) / (mrHStep α₀ H j : ℝ)))}
  have hA_meas : ∀ j : ℕ, MeasurableSet (A_set j) := fun j =>
    hE₂_meas.inter (MeasurableSet.biInter (I_v j).countable_toSet fun v _ =>
      measurableSet_le (continuous_prime_dirichlet_poly _).norm.measurable measurable_const)
  let T_set : ℕ → Set ℝ := fun j => A_set j \ (⋃ i ∈ Ico 1 j, A_set i)
  let U_set : Set ℝ := E₂ \ (⋃ j ∈ Icc 1 J, A_set j)
  have hT_meas : ∀ j : ℕ, MeasurableSet (T_set j) := fun j =>
    (hA_meas j).diff (MeasurableSet.biUnion (Ico 1 j).countable_toSet fun i _ => hA_meas i)
  have hU_meas : MeasurableSet U_set :=
    hE₂_meas.diff (MeasurableSet.biUnion (Icc 1 J).countable_toSet fun j _ => hA_meas j)
  have hT_sub : ∀ j : ℕ, T_set j ⊆ Set.Icc (-T₁) T₁ := fun j =>
    Set.sdiff_subset.trans (Set.inter_subset_left.trans hE₂_sub)
  have hU_sub : U_set ⊆ Set.Icc (-T₁) T₁ := Set.sdiff_subset.trans hE₂_sub
  have hT_disj : ((Icc 1 J : Finset ℕ) : Set ℕ).PairwiseDisjoint T_set := by
    intro i hi j hj hij
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro t hti htj
    have hi1 : 1 ≤ i := (mem_Icc.1 (Finset.mem_coe.1 hi)).1
    have hj1 : 1 ≤ j := (mem_Icc.1 (Finset.mem_coe.1 hj)).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact htj.2 (Set.mem_iUnion₂.2 ⟨i, mem_Ico.2 ⟨hi1, hlt⟩, hti.1⟩)
    · exact hti.2 (Set.mem_iUnion₂.2 ⟨j, mem_Ico.2 ⟨hj1, hgt⟩, htj.1⟩)
  have hE2_part : E₂ = (⋃ j ∈ Icc 1 J, T_set j) ∪ U_set := by
    ext t; constructor
    · intro ht
      by_cases hex : ∃ j ∈ Icc 1 J, t ∈ A_set j
      · classical
        let j₀ := Nat.find hex
        have hj0 := Nat.find_spec hex
        refine Or.inl (Set.mem_iUnion₂.2 ⟨j₀, hj0.1, hj0.2, ?_⟩)
        intro hprev; obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.1 hprev
        exact Nat.find_min hex (mem_Ico.1 hi).2 ⟨mem_Icc.2 ⟨(mem_Ico.1 hi).1, (mem_Ico.1 hi).2.le.trans (mem_Icc.1 hj0.1).2⟩, hti⟩
      · exact Or.inr ⟨ht, fun h => by obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.1 h; exact hex ⟨j, hj, htj⟩⟩
    · rintro (hT | hU)
      · obtain ⟨j, _, htj⟩ := Set.mem_iUnion₂.1 hT; exact htj.1.1
      · exact hU.1
  have hdisj_TU : Disjoint (⋃ j ∈ Icc 1 J, T_set j) U_set := by
    rw [Set.disjoint_left]; intro t hT hU
    obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.1 hT
    exact hU.2 (Set.mem_iUnion₂.2 ⟨j, hj, htj.1⟩)
  -- Step 6: Bound `∫_{[-T₁, T₁]} ‖D_Sc t‖² ≤ ε / 32` via `mr_complement_S_bound`!
  have hSc_bd : ∫ t in Set.Icc (-T₁) T₁, ‖D_Sc t‖ ^ 2 ≤ ε / 32 := by
    have hY_sel : max 10000 (Real.exp 64) ≤ Y := max_le hY10000 (by
      calc Real.exp 64 ≤ Real.exp (log Y) := Real.exp_le_exp.2 hlogY_64
        _ = Y := Real.exp_log hY_pos)
    have hPQ_sel : ∀ j ∈ Icc 1 J, 2 ≤ mrP H j ∧ mrP H j < mrQ H j ∧ (mrQ H j) ^ (300 : ℕ) ≤ 4 * Y ^ δ := by
      intro j hj
      have hj1 := (mem_Icc.1 hj).1
      have hP2 : 2 ≤ mrP H j := by
        dsimp [mrP]; linarith [Real.add_one_le_exp (mrLogP H j), (hP_bds j hj1).1]
      have hPQ : mrP H j < mrQ H j := Real.exp_lt_exp.2 (hP_bds j hj1).2
      have hQ300 : (mrQ H j) ^ (300 : ℕ) ≤ 4 * Y ^ δ := by
        dsimp [mrQ]; rw [← Real.exp_nat_mul]
        have h1 : ((300 : ℕ) : ℝ) * mrLogQ H j ≤ δ * log Y := by
          have hle := (hQJ_le_all j hj).trans hsqrtY_le_c
          have hc : c_small ≤ δ / 400 := min_le_left _ _
          have hm := mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right hc hlogY_pos.le)) (by norm_num : (0 : ℝ) ≤ 300)
          have hpos : 0 ≤ δ * log Y := by positivity
          push_cast; linarith
        calc Real.exp (((300 : ℕ) : ℝ) * mrLogQ H j) ≤ Real.exp (δ * log Y) := Real.exp_le_exp.2 h1
          _ = Y ^ δ := by rw [Real.rpow_def_of_pos hY_pos]; congr 1; ring
          _ ≤ 4 * Y ^ δ := by linarith [Real.rpow_pos_of_pos hY_pos δ]
      exact ⟨hP2, hPQ, hQ300⟩
    have hsel := mr_complement_S_bound hY_sel hL.le hT₁_pos hT₁_leY hδ_pos (by linarith) (mrP H) (mrQ H) hPQ_sel hz
    have hsum_ratio : ∑ j ∈ Icc 1 J, log (mrP H j) / log (mrQ H j) ≤ 8 / (log (H : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hterm : ∀ j ∈ Icc 1 J, log (mrP H j) / log (mrQ H j) =
          (4 / (log (H : ℝ)) ^ ((1 : ℝ) / 2)) * ((1 : ℝ) / (j : ℝ) ^ 2) := fun j hj => by
        dsimp [mrP, mrQ]; rw [Real.log_exp, Real.log_exp, hP_ratio j (mem_Icc.1 hj).1]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h2 := sum_inv_sq_Icc_le_two J
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 / (log (H : ℝ)) ^ ((1 : ℝ) / 2))
      linarith [show (4 / (log (H : ℝ)) ^ ((1 : ℝ) / 2)) * 2 = 8 / (log (H : ℝ)) ^ ((1 : ℝ) / 2) by ring]
    have hfinal : C_sel * L ^ 2 * (8 / (log (H : ℝ)) ^ ((1 : ℝ) / 2)) ≤ ε / 32 := by
      have hinv : 1 / (log (H : ℝ)) ^ ((1 : ℝ) / 2) ≤ ε / (512 * C_sel * L ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hsqrtH_ge hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
      have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 8 * C_sel * L ^ 2)
      have heq1 : (8 * C_sel * L ^ 2) * (1 / (log (H : ℝ)) ^ ((1 : ℝ) / 2)) = C_sel * L ^ 2 * (8 / (log (H : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
      have heq2 : (8 * C_sel * L ^ 2) * (ε / (512 * C_sel * L ^ 2)) = ε / 64 := by
        have hCs : C_sel ≠ 0 := by dsimp [C_sel]; positivity
        field_simp [hCs, hL.ne']; ring
      linarith
    exact (hsel.trans (mul_le_mul_of_nonneg_left hsum_ratio (by positivity))).trans hfinal
  -- Step 7: Bound `∫_{T_set 1} ‖D_S t‖² ≤ ε / 16` via `mr_bound_T1`!
  have hT1_bd : ∫ t in T_set 1, ‖D_S t‖ ^ 2 ≤ ε / 16 := by
    have hT1_leQ1 : T₁ ≤ Y / mrQ H 1 := by
      have hQ1_eq : mrQ H 1 = (H : ℝ) ^ ((1 : ℝ) / 4) := by
        dsimp [mrQ, mrLogQ]; rw [Real.rpow_def_of_pos hH_pos]; simp [div_eq_mul_inv]
      dsimp [T₁]; rw [hQ1_eq]
      refine div_le_div_of_nonneg_left hY_pos.le (by positivity) ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
    have hP1_log : 4 ≤ log (mrP H 1) := by dsimp [mrP]; rw [Real.log_exp]; exact (hP_bds 1 le_rfl).1
    have hP1_ge2 : 2 ≤ mrP H 1 := by dsimp [mrP]; linarith [Real.add_one_le_exp (mrLogP H 1), (hP_bds 1 le_rfl).1]
    have hPQ1 : mrP H 1 < mrQ H 1 := Real.exp_lt_exp.2 (hP_bds 1 le_rfl).2
    have hH1_ge4 : 4 ≤ mrHStep α₀ H 1 := by dsimp [mrHStep]; omega
    have hα1 := hα_bds 1 le_rfl
    have hsmall1 : ∀ t ∈ T_set 1, ∀ v ∈ Icc ⌊(mrHStep α₀ H 1 : ℝ) * log (mrP H 1)⌋₊ ⌊(mrHStep α₀ H 1 : ℝ) * log (mrQ H 1)⌋₊,
        ‖Q_jv 1 v t‖ ≤ Real.exp (-mrAlpha α₀ 1 * ((v : ℝ) / (mrHStep α₀ H 1 : ℝ))) := by
      intro t ht v hv
      have hv' : v ∈ I_v 1 := by simpa [I_v, mrP, mrQ, Real.log_exp] using hv
      exact Set.mem_iInter₂.1 ht.1.2 v hv'
    have hb1 := mr_bound_T1 (P_main := P_main) (by linarith : 64 ≤ Y) hL.le hT₁_pos hT1_leQ1 hP1_ge2 hP1_log hPQ1
      (hQj_le_2sqrtY 1 (mem_Icc.2 ⟨le_rfl, hJ1⟩)) (by linarith) (by linarith) hH1_ge4
      (hHj_le_Y 1 (mem_Icc.2 ⟨le_rfl, hJ1⟩))
      (fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2) (fun p hp => (mem_filter.1 hp).2)
      (fun p hp => hz p (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2) (S_except 1)
      (hS_inv 1 (mem_Icc.2 ⟨le_rfl, hJ1⟩)) (hT_meas 1) (hT_sub 1) hsmall1
    have hDS_eq : D_S = fun t : ℝ => ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊,
        (∑ p ∈ P_main, if p ∣ n ∧ (S_except 1 (n / p) ∧ ∃ q ∈ primes_j 1, q ∣ (n / p)) then (z p : ℂ) else 0) *
        ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      ext t; dsimp [D_S, c_S]; refine Finset.sum_congr rfl fun n _ => ?_
      congr 1; refine Finset.sum_congr rfl fun p _ => by simp [hS_iff 1 (mem_Icc.2 ⟨le_rfl, hJ1⟩)]
    rw [hDS_eq]
    have hB_ge : 10 ^ 20 * L ^ 2 / (α₀ ^ 4 * ε) ≤ B_exp := by
      dsimp [B_exp]
      have : 10 ^ 20 * L ^ 2 / (α₀ ^ 4 * ε) ≤ 10 ^ 20 * (L ^ 2 + 1) / (α₀ ^ 4 * ε) :=
        div_le_div_of_nonneg_right (by nlinarith only [hL]) (by positivity)
      linarith only [this]
    exact hb1.trans (mr_T1_error_le hα₀_pos hα₀_le100 hL hε hB_ge hlogH_basic hP1_pow_ge)
  -- Step 8: Bound `∑ j ∈ Icc 2 J, ∫_{T_set j} ‖D_S t‖² ≤ ε / 16` via `mr_bound_Tj`!
  have hTj_sum_bd : ∑ j ∈ Icc 2 J, ∫ t in T_set j, ‖D_S t‖ ^ 2 ≤ ε / 16 := by
    have hTj_each : ∀ j ∈ Icc 2 J,
        ∫ t in T_set j, ‖D_S t‖ ^ 2 ≤
          10 ^ 14 * L ^ 2 * (1 / (mrQ H (j - 1)) ^ 2 + 1 / (mrHStep α₀ H j : ℝ) + 1 / mrP H j) := by
      intro j hj
      have hj2 : 2 ≤ j := (mem_Icc.1 hj).1
      have hjJ : j ≤ J := (mem_Icc.1 hj).2
      have hjm1 : 1 ≤ j - 1 := by omega
      have hPprev_ge2 : 2 ≤ mrP H (j - 1) := by dsimp [mrP]; linarith [Real.add_one_le_exp (mrLogP H (j - 1)), (hP_bds (j - 1) hjm1).1]
      have hPprev_log : 4 ≤ log (mrP H (j - 1)) := by dsimp [mrP]; rw [Real.log_exp]; exact (hP_bds (j - 1) hjm1).1
      have hPQ_prev : mrP H (j - 1) < mrQ H (j - 1) := Real.exp_lt_exp.2 (hP_bds (j - 1) hjm1).2
      have hQprev_Pcur : mrQ H (j - 1) < mrP H j := by
        have h1 := hP_gap j hj2
        have hP1_4 : 4 ≤ mrLogP H 1 := (hP_bds 1 le_rfl).1
        have hQk_pos : 0 < mrLogQ H (j - 1) := by linarith only [(hP_bds (j - 1) hjm1).1, (hP_bds (j - 1) hjm1).2]
        have hj2_ge : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j))
        refine Real.exp_lt_exp.2 ?_
        calc mrLogQ H (j - 1) < (1 * 4) * mrLogQ H (j - 1) := by linarith only [hQk_pos]
          _ ≤ ((j : ℝ) ^ 2 * mrLogP H 1) * mrLogQ H (j - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hj2_ge hP1_4 (by norm_num) (by positivity)) hQk_pos.le
          _ ≤ mrLogP H j := h1
      have hPcur_log : 4 ≤ log (mrP H j) := by dsimp [mrP]; rw [Real.log_exp]; exact (hP_bds j (by omega)).1
      have hPQ_cur : mrP H j < mrQ H j := Real.exp_lt_exp.2 (hP_bds j (by omega)).2
      have hα_prev := hα_bds (j - 1) hjm1
      have hα_cur := hα_bds j (by omega)
      have hα_d := hα_diff j hj2
      have hnotfar_j : log (log (mrQ H j)) ≤ ((mrAlpha α₀ j - mrAlpha α₀ (j - 1)) / 8) * log (mrP H (j - 1)) := by
        dsimp [mrQ, mrP]; rw [Real.log_exp, Real.log_exp, hα_d]
        have heq : α₀ / (8 * (j : ℝ) ^ 2) / 8 = α₀ / (64 * (j : ℝ) ^ 2) := by ring
        rw [heq]; exact hP_notfar j hj2
      have hgap_j := mr_gap_j_bound hα₀_pos hα₀_le100 hlogH_basic hj2
      have hsmall_j : ∀ t ∈ T_set j, ∀ v ∈ Icc ⌊(mrHStep α₀ H j : ℝ) * log (mrP H j)⌋₊ ⌊(mrHStep α₀ H j : ℝ) * log (mrQ H j)⌋₊,
          ‖Q_jv j v t‖ ≤ Real.exp (-mrAlpha α₀ j * ((v : ℝ) / (mrHStep α₀ H j : ℝ))) := by
        intro t ht v hv
        have hv' : v ∈ I_v j := by simpa [I_v, mrP, mrQ, Real.log_exp] using hv
        exact Set.mem_iInter₂.1 ht.1.2 v hv'
      have hlarge_j : ∀ t ∈ T_set j, ∃ r ∈ Icc ⌊(mrHStep α₀ H (j - 1) : ℝ) * log (mrP H (j - 1))⌋₊ ⌊(mrHStep α₀ H (j - 1) : ℝ) * log (mrQ H (j - 1))⌋₊,
          Real.exp (-mrAlpha α₀ (j - 1) * ((r : ℝ) / (mrHStep α₀ H (j - 1) : ℝ))) < ‖Q_jv (j - 1) r t‖ := by
        intro t ht
        have hnotA : t ∉ A_set (j - 1) := fun h =>
          ht.2 (Set.mem_iUnion₂.2 ⟨j - 1, mem_Ico.2 ⟨hjm1, by omega⟩, h⟩)
        have htE2 : t ∈ E₂ := ht.1.1
        have hnotI : ¬ ∀ r ∈ I_v (j - 1), ‖Q_jv (j - 1) r t‖ ≤
            Real.exp (-mrAlpha α₀ (j - 1) * ((r : ℝ) / (mrHStep α₀ H (j - 1) : ℝ))) := fun hall =>
          hnotA ⟨htE2, Set.mem_iInter₂.2 hall⟩
        push Not at hnotI
        obtain ⟨r, hr, hlt⟩ := hnotI
        exact ⟨r, by simpa [I_v, mrP, mrQ, Real.log_exp] using hr, hlt⟩
      have hDS_eq : D_S = fun t : ℝ => ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊,
          (∑ p ∈ P_main, if p ∣ n ∧ (S_except j (n / p) ∧ ∃ q ∈ primes_j j, q ∣ (n / p)) then (z p : ℂ) else 0) *
          ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
        ext t; dsimp [D_S, c_S]; refine Finset.sum_congr rfl fun n _ => ?_
        congr 1; refine Finset.sum_congr rfl fun p _ => by simp [hS_iff j (mem_Icc.2 ⟨by omega, hjJ⟩)]
      rw [hDS_eq]
      exact mr_bound_Tj (P_main := P_main) hY10000 hL.le hT₁_pos hT₁_leY hPprev_ge2 hPprev_log hPQ_prev hQprev_Pcur hPcur_log hPQ_cur
        (hQj_le_2sqrtY j (mem_Icc.2 ⟨by omega, hjJ⟩)) (by linarith) (by linarith [show (0 : ℝ) < α₀ / (8 * (j : ℝ) ^ 2) by positivity])
        (by linarith) (by dsimp [mrHStep]; nlinarith [hjm1]) (by dsimp [mrHStep]; nlinarith [hj2])
        (hHj_le_Y j (mem_Icc.2 ⟨by omega, hjJ⟩)) hnotfar_j hgap_j
        (fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2) (fun p hp => (mem_filter.1 hp).2)
        (fun p hp => hz p (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2) (S_except j)
        (hS_inv j (mem_Icc.2 ⟨by omega, hjJ⟩)) (hT_meas j) (hT_sub j) hsmall_j hlarge_j
    have hterm_sum : ∀ j ∈ Icc 2 J,
        1 / (mrQ H (j - 1)) ^ 2 + 1 / (mrHStep α₀ H j : ℝ) + 1 / mrP H j ≤
          (3 / (j : ℝ) ^ 2) * (1 / B_exp) := fun j hj =>
      mr_term_sum_j hα₀_pos hα₀_le100 (by dsimp [B_exp]; positivity) hlogH_basic hP1_pow_ge (mem_Icc.1 hj).1
    have hsum_Icc2 : ∑ j ∈ Icc 2 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => mem_Icc.2 ⟨by have := (mem_Icc.1 hj).1; omega, (mem_Icc.1 hj).2⟩)
        (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le_two J)
    calc ∑ j ∈ Icc 2 J, ∫ t in T_set j, ‖D_S t‖ ^ 2
        ≤ ∑ j ∈ Icc 2 J, (10 ^ 14 * L ^ 2 * ((3 / (j : ℝ) ^ 2) * (1 / B_exp))) :=
          Finset.sum_le_sum fun j hj => (hTj_each j hj).trans (mul_le_mul_of_nonneg_left (hterm_sum j hj) (by positivity))
      _ = (3 * 10 ^ 14 * L ^ 2 * (1 / B_exp)) * ∑ j ∈ Icc 2 J, (1 : ℝ) / (j : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (3 * 10 ^ 14 * L ^ 2 * (1 / B_exp)) * 2 := mul_le_mul_of_nonneg_left hsum_Icc2 (by positivity)
      _ ≤ ε / 16 := by
          have hB_ge : 10 ^ 20 * L ^ 2 / ε ≤ B_exp := by
            dsimp [B_exp]
            have hα1 : α₀ ^ 4 ≤ 1 := pow_le_one₀ hα₀_pos.le (by linarith only [hα₀_le100])
            have h1 : 10 ^ 20 * L ^ 2 / ε ≤ 10 ^ 20 * (L ^ 2 + 1) / (α₀ ^ 4 * ε) :=
              div_le_div₀ (by positivity) (by nlinarith only [hL]) (by positivity) (by nlinarith only [hα1, hε])
            linarith only [h1]
          have hinvB : 1 / B_exp ≤ ε / (10 ^ 20 * L ^ 2) := by
            rw [one_div_le (by dsimp [B_exp]; positivity) (by positivity), one_div_div]; exact hB_ge
          have hm := mul_le_mul_of_nonneg_left hinvB (by positivity : 0 ≤ 6 * 10 ^ 14 * L ^ 2)
          have heq : 6 * 10 ^ 14 * L ^ 2 * (ε / (10 ^ 20 * L ^ 2)) = (6 / 10 ^ 6) * ε := by
            field_simp [hL.ne']
          have hlhs : (3 * 10 ^ 14 * L ^ 2 * (1 / B_exp)) * 2 = 6 * 10 ^ 14 * L ^ 2 * (1 / B_exp) := by ring
          linarith only [hm, heq, hlhs, hε]
  -- Step 9: Bound `∫_{U_set} ‖D t‖² ≤ ε / 16` via `mr_measure_U_bound` + `pointwise_D_bound_van_der_corput`!
  have hU_bd : ∫ t in U_set, ‖D t‖ ^ 2 ≤ ε / 16 := by
    have hPJ_ge2 : 2 ≤ mrP H J := by dsimp [mrP]; linarith [Real.add_one_le_exp (mrLogP H J), (hP_bds J hJ1).1]
    have hPJ_log : 4 ≤ log (mrP H J) := by dsimp [mrP]; rw [Real.log_exp]; exact (hP_bds J hJ1).1
    have hPQ_J : mrP H J < mrQ H J := Real.exp_lt_exp.2 (hP_bds J hJ1).2
    have hPJ_big : (32 / α₀) * log (log Y) ≤ log (mrP H J) := by
      dsimp [mrP]; rw [Real.log_exp]
      have h1 := hP_notfar (J + 1) (by omega)
      rw [Nat.add_sub_cancel] at h1
      have h2 : (1 / 2 : ℝ) * log (log Y) < log (mrLogQ H (J + 1)) := by
        have h := Real.log_lt_log (by positivity) hQJp1_gt_sqrt
        rwa [Real.log_rpow hlogY_pos] at h
      have hJ1_sq : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos J)
      have h3 : α₀ / (64 * ((J + 1 : ℕ) : ℝ) ^ 2) ≤ α₀ / 64 :=
        div_le_div_of_nonneg_left hα₀_pos.le (by norm_num) (by linarith only [hJ1_sq])
      have h4 : (1 / 2 : ℝ) * log (log Y) ≤ (α₀ / 64) * mrLogP H J := by
        have hP_nn : 0 ≤ mrLogP H J := by linarith [(hP_bds J hJ1).1]
        exact h2.le.trans (h1.trans (mul_le_mul_of_nonneg_right h3 hP_nn))
      have hm := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 64 / α₀)
      have hl : (64 / α₀) * ((1 / 2 : ℝ) * log (log Y)) = (32 / α₀) * log (log Y) := by ring
      have hr : (64 / α₀) * ((α₀ / 64) * mrLogP H J) = mrLogP H J := by field_simp [hα₀_pos.ne']
      linarith
    have hQJ_small : log (mrQ H J) ≤ (α₀ / 16) * log Y := by
      dsimp [mrQ]; rw [Real.log_exp]
      exact hQJ_le_sqrt.trans (hsqrtY_le_c.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlogY_pos.le))
    have hHJ_small : (mrHStep α₀ H J : ℝ) * log (mrQ H J) ≤ Y ^ (α₀ / 4) := by
      dsimp [mrQ]; rw [Real.log_exp]
      have hHJ_eq : (mrHStep α₀ H J : ℝ) = (J : ℝ) ^ 2 * (H₁ : ℝ) := by dsimp [mrHStep, H₁]; push_cast; ring
      have hJ2_le : (J : ℝ) ^ 2 ≤ log Y := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ_le_sqrtY 2
        rwa [← Real.rpow_natCast ((log Y) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hlogY_pos.le,
          show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have hsqrt_le : (log Y) ^ ((1 : ℝ) / 2) ≤ log Y :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
      calc (mrHStep α₀ H J : ℝ) * mrLogQ H J
          = (H₁ : ℝ) * ((J : ℝ) ^ 2 * mrLogQ H J) := by rw [hHJ_eq]; ring
        _ ≤ ((H₁ : ℝ) + 1) * (log Y * log Y) :=
            mul_le_mul (by linarith) (mul_le_mul hJ2_le (hQJ_le_sqrt.trans hsqrt_le) (by linarith [(hP_bds J hJ1).1, (hP_bds J hJ1).2]) hlogY_pos.le)
              (mul_nonneg (sq_nonneg _) (by linarith [(hP_bds J hJ1).1, (hP_bds J hJ1).2])) (by positivity)
        _ = ((H₁ : ℝ) + 1) * (log Y) ^ (2 : ℕ) := by ring
        _ ≤ Y ^ (α₀ / 4) := hH1_logY2_le
    have hY_bigU : Real.exp (128 / α₀) ≤ Y := by
      have h1 : 128 / α₀ ≤ log Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hlogY_ge
      calc Real.exp (128 / α₀) ≤ Real.exp (log Y) := Real.exp_le_exp.2 h1
        _ = Y := Real.exp_log hY_pos
    have hlarge_U : ∀ t ∈ U_set, ∃ v ∈ Icc ⌊(mrHStep α₀ H J : ℝ) * log (mrP H J)⌋₊ ⌊(mrHStep α₀ H J : ℝ) * log (mrQ H J)⌋₊,
        Real.exp (-mrAlpha α₀ J * ((v : ℝ) / (mrHStep α₀ H J : ℝ))) < ‖Q_jv J v t‖ := by
      intro t ht
      have hnotA : t ∉ A_set J := fun h => ht.2 (Set.mem_iUnion₂.2 ⟨J, mem_Icc.2 ⟨hJ1, le_rfl⟩, h⟩)
      have hnotI : ¬ ∀ v ∈ I_v J, ‖Q_jv J v t‖ ≤ Real.exp (-mrAlpha α₀ J * ((v : ℝ) / (mrHStep α₀ H J : ℝ))) :=
        fun hall => hnotA ⟨ht.1, Set.mem_iInter₂.2 hall⟩
      push Not at hnotI
      obtain ⟨v, hv, hlt⟩ := hnotI
      exact ⟨v, by simpa [I_v, mrP, mrQ, Real.log_exp] using hv, hlt⟩
    have hvolU := mr_measure_U_bound hY10000 hT₁_pos hT₁_leY hPJ_ge2 hPJ_log hPQ_J hα₀_pos hα₀_le100
      (by linarith [(hα_bds J hJ1).1]) (hα_bds J hJ1).2 (by dsimp [mrHStep]; nlinarith [hJ1])
      hPJ_big hQJ_small hHJ_small hY_bigU hU_meas hU_sub hlarge_U
    -- Pointwise bound on `‖D t‖ ^ 2` for `t ∈ U_set ⊆ E₂` via `hvdc_D`!
    have hD_pt : ∀ t ∈ U_set, ‖D t‖ ^ 2 ≤ (C_v * L * Y ^ (-δ_v)) ^ 2 := by
      intro t ht
      have htE2 : t ∈ E₂ := ht.1
      have ht_hi : |t| ≤ Y := (abs_le.2 htE2.1).trans hT₁_leY
      have ht_lo : T₀ ≤ |t| := by
        by_contra hlt; push Not at hlt
        exact htE2.2 (abs_le.1 hlt.le)
      exact pow_le_pow_left₀ (norm_nonneg _) (hvdc_D Y hY_vdc hL.le z hz t ht_lo ht_hi) 2
    have hD_cont : Continuous (fun t => ‖D t‖ ^ 2) := (continuous_weighted_dirichlet_poly _ _).norm.pow 2
    have hD_intU : IntegrableOn (fun t => ‖D t‖ ^ 2) U_set :=
      hD_cont.continuousOn.integrableOn_Icc.mono_set hU_sub
    have hc_intU : IntegrableOn (fun _ : ℝ => (C_v * L * Y ^ (-δ_v)) ^ 2) U_set :=
      continuousOn_const.integrableOn_Icc.mono_set hU_sub
    have hmono := setIntegral_mono_on hD_intU hc_intU hU_meas hD_pt
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hY_pow : Y ^ (3 * α₀) * (Y ^ (-δ_v)) ^ 2 ≤ Y ^ (-δ_v) := by
      rw [← Real.rpow_natCast (Y ^ (-δ_v)) 2, ← Real.rpow_mul hY_pos.le, ← Real.rpow_add hY_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have hY_tail_bd : C_v ^ 2 * L ^ 2 * Y ^ (-δ_v) ≤ ε / 16 := by
      have h1 : 32 * C_v ^ 2 * L ^ 2 / ε ≤ Y ^ δ_v := by
        have h := Real.rpow_le_rpow (by positivity) hY_tail hδv_pos.le
        dsimp [Y_tail] at h
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδv_pos.ne', Real.rpow_one] at h
        linarith
      rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hY_pos δ_v)]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 16)
      have heq : (ε / 16) * (32 * C_v ^ 2 * L ^ 2 / ε) = 2 * C_v ^ 2 * L ^ 2 := by field_simp [hε.ne']; ring
      linarith [show (0 : ℝ) ≤ C_v ^ 2 * L ^ 2 by positivity]
    calc ∫ t in U_set, ‖D t‖ ^ 2
        ≤ (volume U_set).toReal * (C_v * L * Y ^ (-δ_v)) ^ 2 := hmono
      _ ≤ Y ^ (3 * α₀) * (C_v * L * Y ^ (-δ_v)) ^ 2 := mul_le_mul_of_nonneg_right hvolU (sq_nonneg _)
      _ = C_v ^ 2 * L ^ 2 * (Y ^ (3 * α₀) * (Y ^ (-δ_v)) ^ 2) := by ring
      _ ≤ C_v ^ 2 * L ^ 2 * Y ^ (-δ_v) := mul_le_mul_of_nonneg_left hY_pow (by positivity)
      _ ≤ ε / 16 := hY_tail_bd
  -- Step 10: Assemble `E₂ = (⋃ j ∈ Icc 1 J, T_set j) ∪ U_set` and `‖D t‖² ≤ 2 ‖D_S t‖² + 2 ‖D_Sc t‖²` on `⋃ T_set`!
  have hD_cont : Continuous (fun t => ‖D t‖ ^ 2) := (continuous_weighted_dirichlet_poly _ _).norm.pow 2
  have hDS_cont : Continuous (fun t => ‖D_S t‖ ^ 2) := (continuous_weighted_dirichlet_poly _ _).norm.pow 2
  have hDSc_cont : Continuous (fun t => ‖D_Sc t‖ ^ 2) := (continuous_weighted_dirichlet_poly _ _).norm.pow 2
  set T_all : Set ℝ := ⋃ j ∈ Icc 1 J, T_set j
  have hTall_meas : MeasurableSet T_all :=
    MeasurableSet.biUnion (Icc 1 J).countable_toSet fun j _ => hT_meas j
  have hTall_sub : T_all ⊆ Set.Icc (-T₁) T₁ := Set.iUnion₂_subset fun j _ => hT_sub j
  have hSplit_int : ∫ t in E₂, ‖D t‖ ^ 2 = (∫ t in T_all, ‖D t‖ ^ 2) + (∫ t in U_set, ‖D t‖ ^ 2) := by
    rw [hE2_part, setIntegral_union hdisj_TU hU_meas
      (hD_cont.continuousOn.integrableOn_Icc.mono_set hTall_sub)
      (hD_cont.continuousOn.integrableOn_Icc.mono_set hU_sub)]
  have hTall_bound : ∫ t in T_all, ‖D t‖ ^ 2 ≤
      2 * (∑ j ∈ Icc 1 J, ∫ t in T_set j, ‖D_S t‖ ^ 2) + 2 * (∫ t in Set.Icc (-T₁) T₁, ‖D_Sc t‖ ^ 2) := by
    have hpt2 : ∀ t : ℝ, ‖D t‖ ^ 2 ≤ 2 * ‖D_S t‖ ^ 2 + 2 * ‖D_Sc t‖ ^ 2 := fun t => by
      rw [hD_split t]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (D_S t) (D_Sc t)) 2
      nlinarith [sq_nonneg (‖D_S t‖ - ‖D_Sc t‖)]
    have h1 : ∫ t in T_all, ‖D t‖ ^ 2 ≤ 2 * (∫ t in T_all, ‖D_S t‖ ^ 2) + 2 * (∫ t in T_all, ‖D_Sc t‖ ^ 2) := by
      have hD_i : IntegrableOn (fun t => ‖D t‖ ^ 2) T_all :=
        hD_cont.continuousOn.integrableOn_Icc.mono_set hTall_sub
      have hDS_i : IntegrableOn (fun t => ‖D_S t‖ ^ 2) T_all :=
        hDS_cont.continuousOn.integrableOn_Icc.mono_set hTall_sub
      have hDSc_i : IntegrableOn (fun t => ‖D_Sc t‖ ^ 2) T_all :=
        hDSc_cont.continuousOn.integrableOn_Icc.mono_set hTall_sub
      have hsum_i : IntegrableOn (fun t => 2 * ‖D_S t‖ ^ 2 + 2 * ‖D_Sc t‖ ^ 2) T_all :=
        (hDS_i.const_mul 2).add (hDSc_i.const_mul 2)
      have hm := setIntegral_mono_on hD_i hsum_i hTall_meas fun t _ => hpt2 t
      have heq_int : ∫ t in T_all, (2 * ‖D_S t‖ ^ 2 + 2 * ‖D_Sc t‖ ^ 2) =
          2 * (∫ t in T_all, ‖D_S t‖ ^ 2) + 2 * (∫ t in T_all, ‖D_Sc t‖ ^ 2) := by
        rw [integral_add (hDS_i.const_mul 2) (hDSc_i.const_mul 2), integral_const_mul, integral_const_mul]
      exact hm.trans_eq heq_int
    have h2 : ∫ t in T_all, ‖D_S t‖ ^ 2 = ∑ j ∈ Icc 1 J, ∫ t in T_set j, ‖D_S t‖ ^ 2 :=
      setIntegral_biUnion_pairwiseDisjoint_mr hDS_cont (Icc 1 J) T_set (fun j _ => hT_meas j)
        (fun j _ => hT_sub j) hT_disj
    have h3 : ∫ t in T_all, ‖D_Sc t‖ ^ 2 ≤ ∫ t in Set.Icc (-T₁) T₁, ‖D_Sc t‖ ^ 2 :=
      setIntegral_mono_set hDSc_cont.continuousOn.integrableOn_Icc
        (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hTall_sub)
    rw [h2] at h1; linarith
  have hDS_sum_split : ∑ j ∈ Icc 1 J, ∫ t in T_set j, ‖D_S t‖ ^ 2 =
      (∫ t in T_set 1, ‖D_S t‖ ^ 2) + ∑ j ∈ Icc 2 J, ∫ t in T_set j, ‖D_S t‖ ^ 2 := by
    have hEq : Icc 1 J = insert 1 (Icc 2 J) := by ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hEq, Finset.sum_insert (by simp only [mem_Icc]; omega)]
  linarith [hSplit_int, hTall_bound, hDS_sum_split, hT1_bd, hTj_sum_bd, hSc_bd, hU_bd]

end

end Erdos1122
