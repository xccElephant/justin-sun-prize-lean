module

public import Erdos1122.Statement
public import Erdos1122.Primes
public import Erdos1122.Moments
public import Erdos1122.DirichletMVT
public import Erdos1122.MRAssembly

/-!
# Unconditional Short-Interval Variance for Bounded Strongly Additive Functions (Lemma 2.1)

We prove `lemma_2_1_short_interval_variance`: for all `L > 0`, `V > 0`, `ε > 0`, there exists
`H₀ ≥ 10` such that for every `H ≥ H₀` there exists `X₀ ≥ 4 H` such that for all `X ≥ X₀` and
every strongly additive function `z : ℕ → ℝ` with `|z p| ≤ L` on primes and `primeMoment z X 2 ≤ V`,
`(1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H z n - primeCenter z X) ^ 2 ≤ ε`.

## Architecture
1. `P_small` (`p ≤ √H`): pointwise `O(L / √H)` by floor counting.
2. `P_med` (`√H < p ≤ √Y / 10`): elementary CRT + "at most 1 prime `p > √H` divides `|j₁ - j₂| < H`".
3. `P_edge` (`√Y / 10 < p ≤ 4 √Y` or `Y^(1-δ) < p ≤ 2 Y`): Turán–Kubilius + Mertens' second theorem.
4. `P_main` (`4 √Y < p ≤ Y^(1-δ)`): `(1 + ρ)`-slice comparison to `short_interval_parseval_bound`
   and `mr_medium_t_bound`.
5. Dyadic assembly covering `(η X, X]` + `[H, η X]` tail via `fourth_moment_stronglyAdditive`.
-/

@[expose] public section

namespace Erdos1122

open scoped BigOperators
open Finset Real MeasureTheory

noncomputable section

/-! ### Section 1: Residue-Class Counting & `P_small` Bound -/

/-- Helper: for `j ≤ n` and `0 < d`, `d ∣ (n - j) ↔ n % d = j % d`. -/
private lemma dvd_sub_iff_mod_eq {n j d : ℕ} (hjn : j ≤ n) (hd : 0 < d) :
    d ∣ (n - j) ↔ n % d = j % d := by
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h0
    have hsub : n = j + (n - j) := (Nat.add_sub_of_le hjn).symm
    rw [hsub, Nat.add_mod, h0, add_zero, Nat.mod_mod]
  · intro heq
    have hsub : n = j + (n - j) := (Nat.add_sub_of_le hjn).symm
    have hmod : (j % d + (n - j) % d) % d = j % d := by rw [← Nat.add_mod, ← hsub, heq]
    have hlt1 := Nat.mod_lt j hd
    have hlt2 := Nat.mod_lt (n - j) hd
    by_cases hsum : j % d + (n - j) % d < d
    · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
    · have hsub2 : j % d + (n - j) % d - d < d := by omega
      have hm2 : (j % d + (n - j) % d) % d = j % d + (n - j) % d - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub2]
      rw [hm2] at hmod; omega

/-- Exact count of integers in `Ioc A B` congruent to `r` mod `d` differs from `(B - A) / d` by at most `1`. -/
lemma card_modEq_Ioc_sub_le {A B d r : ℕ} (hAB : A ≤ B) (hd : 1 ≤ d) :
    |(((Ioc A B).filter (fun n => n % d = r % d)).card : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : 0 < d := hd
  have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd
  set r₀ := r % d
  have hr0_lt : r₀ < d := Nat.mod_lt r hd_pos
  have hdiv_succ : ∀ a : ℕ, (a + 1) / d = a / d + if a % d = d - 1 then 1 else 0 := fun a => by
    rw [Nat.add_div hd_pos]
    rcases eq_or_lt_of_le hd with rfl | hgt
    · simp [Nat.mod_one]
    · rw [Nat.div_eq_of_lt hgt, Nat.mod_eq_of_lt hgt, add_zero]
      have hlt := Nat.mod_lt a hd_pos
      split_ifs <;> omega
  have hrange_cnt : ∀ M : ℕ, ((range M).filter (fun n => n % d = r₀)).card = (M + (d - 1 - r₀)) / d := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add]
      exact (Nat.div_eq_of_lt (by omega)).symm
    | succ M ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hmod : M % d = r₀
      · simp only [hmod, ite_true, Finset.card_insert_of_notMem (by simp : M ∉ (range M).filter _), ih]
        have hdiv_mod : (M + (d - 1 - r₀)) % d = d - 1 := by
          have h1 := Nat.div_add_mod M d
          have h2 : M + (d - 1 - r₀) = d * (M / d) + (d - 1) := by omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hsucc : M + 1 + (d - 1 - r₀) = (M + (d - 1 - r₀)) + 1 := by omega
        simp only [hsucc, hdiv_succ, hdiv_mod, ite_true]
      · simp only [hmod, ite_false, ih]
        have hmod_ne : (M + (d - 1 - r₀)) % d ≠ d - 1 := by
          intro heq; apply hmod
          have h1 := Nat.div_add_mod M d
          have h3 : (M % d + (d - 1 - r₀)) % d = d - 1 := by
            have : M + (d - 1 - r₀) = d * (M / d) + (M % d + (d - 1 - r₀)) := by omega
            rwa [this, Nat.mul_add_mod] at heq
          have hlt := Nat.mod_lt M hd_pos
          by_cases hsum : M % d + (d - 1 - r₀) < d
          · rw [Nat.mod_eq_of_lt hsum] at h3; omega
          · have hsub : M % d + (d - 1 - r₀) - d < d := by omega
            have hmod2 : (M % d + (d - 1 - r₀)) % d = M % d + (d - 1 - r₀) - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
            rw [hmod2] at h3; omega
        have hsucc : M + 1 + (d - 1 - r₀) = (M + (d - 1 - r₀)) + 1 := by omega
        rw [hsucc, hdiv_succ, ite_eq_right (fun h => (hmod_ne h).elim), add_zero]
  have hIoc_eq : ((Ioc A B).filter (fun n => n % d = r₀)).card =
      ((range (B + 1)).filter (fun n => n % d = r₀)).card -
      ((range (A + 1)).filter (fun n => n % d = r₀)).card := by
    have hsplit : (range (B + 1)).filter (fun n => n % d = r₀) =
        (range (A + 1)).filter (fun n => n % d = r₀) ∪ (Ioc A B).filter (fun n => n % d = r₀) := by
      ext n; simp only [mem_filter, mem_range, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint ((range (A + 1)).filter (fun n => n % d = r₀)) ((Ioc A B).filter (fun n => n % d = r₀)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      rw [mem_filter, mem_range] at h1; rw [mem_filter, mem_Ioc] at h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [hIoc_eq, hrange_cnt (B + 1), hrange_cnt (A + 1)]
  have hle : (A + 1 + (d - 1 - r₀)) / d ≤ (B + 1 + (d - 1 - r₀)) / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have hB1 : ((B + 1 + (d - 1 - r₀) : ℕ) : ℝ) / (d : ℝ) - 1 < (((B + 1 + (d - 1 - r₀)) / d : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add hd_pos (a := B + 1 + (d - 1 - r₀))
    have hR : ((B + 1 + (d - 1 - r₀) : ℕ) : ℝ) < (((B + 1 + (d - 1 - r₀)) / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast this
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_posR]; linarith
  have hB2 : (((B + 1 + (d - 1 - r₀)) / d : ℕ) : ℝ) ≤ ((B + 1 + (d - 1 - r₀) : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hA1 : ((A + 1 + (d - 1 - r₀) : ℕ) : ℝ) / (d : ℝ) - 1 < (((A + 1 + (d - 1 - r₀)) / d : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add hd_pos (a := A + 1 + (d - 1 - r₀))
    have hR : ((A + 1 + (d - 1 - r₀) : ℕ) : ℝ) < (((A + 1 + (d - 1 - r₀)) / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast this
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_posR]; linarith
  have hA2 : (((A + 1 + (d - 1 - r₀)) / d : ℕ) : ℝ) ≤ ((A + 1 + (d - 1 - r₀) : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hdiff_eq : ((B + 1 + (d - 1 - r₀) : ℕ) : ℝ) / (d : ℝ) - ((A + 1 + (d - 1 - r₀) : ℕ) : ℝ) / (d : ℝ) =
      ((B - A : ℕ) : ℝ) / (d : ℝ) := by
    rw [← sub_div, Nat.cast_sub hAB, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]; ring
  rw [abs_le]; constructor <;> linarith

/-- Specialization to divisibility `d ∣ n` on `Ioc A B`. -/
lemma card_dvd_Ioc_sub_le {A B d : ℕ} (hAB : A ≤ B) (hd : 1 ≤ d) :
    |(((Ioc A B).filter (fun n => d ∣ n)).card : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
  have heq : (Ioc A B).filter (fun n => d ∣ n) = (Ioc A B).filter (fun n => n % d = 0 % d) :=
    Finset.filter_congr fun n _ => by simp [Nat.dvd_iff_mod_eq_zero]
  rw [heq]; exact card_modEq_Ioc_sub_le hAB hd

/-- **`P_small` Pointwise Bound**:
For any `P_small ⊆ {p | p ≤ √H}` of primes, `|z p| ≤ L`, `H ≥ 1`, and `n ≥ H`,
`|backwardWindowAverage H z_small n - ∑_{p ∈ P_small} z p / p| ≤ L / √H`. -/
lemma short_interval_P_small {H : ℕ} (hH : 1 ≤ H) {L : ℝ} (hL : 0 ≤ L)
    {P_small : Finset ℕ} (hPs_prime : ∀ p ∈ P_small, p.Prime)
    (hPs_le : ∀ p ∈ P_small, (p : ℝ) ≤ √(H : ℝ))
    {z : ℕ → ℝ} (hz : ∀ p ∈ P_small, |z p| ≤ L)
    {n : ℕ} (hn : H ≤ n) :
    let z_s : ℕ → ℝ := fun m => ∑ p ∈ P_small, if p ∣ m then z p else 0
    |backwardWindowAverage H z_s n - ∑ p ∈ P_small, z p / (p : ℝ)| ≤ L / √(H : ℝ) := by
  intro z_s
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  -- Rewrite `backwardWindowAverage H z_s n = (1 / H) * ∑ p ∈ P_small, z p * #{m ∈ Ioc (n - H) n | p ∣ m}`!
  have hwin : backwardWindowAverage H z_s n =
      ∑ p ∈ P_small, z p * ((((Ioc (n - H) n).filter (fun m => p ∣ m)).card : ℝ) / (H : ℝ)) := by
    dsimp [backwardWindowAverage, z_s]
    have hbij : ∑ j ∈ range H, (∑ p ∈ P_small, if p ∣ (n - j) then z p else 0) =
        ∑ m ∈ Ioc (n - H) n, (∑ p ∈ P_small, if p ∣ m then z p else 0) := by
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [mem_Ioc]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
      · intro m hm; rw [mem_Ioc] at hm; exact ⟨n - m, mem_range.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hwin, ← Finset.sum_sub_distrib]
  have hcard_Ps : (P_small.card : ℝ) ≤ √(H : ℝ) := by
    have hsub : P_small ⊆ Ioc 0 ⌊√(H : ℝ)⌋₊ := fun p hp =>
      mem_Ioc.2 ⟨(hPs_prime p hp).pos, (Nat.le_floor_iff (Real.sqrt_nonneg _)).2 (hPs_le p hp)⟩
    calc (P_small.card : ℝ) ≤ ((Ioc 0 ⌊√(H : ℝ)⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊√(H : ℝ)⌋₊ : ℝ) := by rw [Nat.card_Ioc, Nat.sub_zero]
      _ ≤ √(H : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  calc |∑ p ∈ P_small, (z p * ((((Ioc (n - H) n).filter (fun m => p ∣ m)).card : ℝ) / (H : ℝ)) - z p / (p : ℝ))|
      ≤ ∑ p ∈ P_small, |z p * ((((Ioc (n - H) n).filter (fun m => p ∣ m)).card : ℝ) / (H : ℝ)) - z p / (p : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P_small, (L / (H : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : 1 ≤ p := (hPs_prime p hp).one_le
        have hcnt := card_dvd_Ioc_sub_le (A := n - H) (B := n) (d := p) (Nat.sub_le n H) hp_pos
        rw [Nat.sub_sub_self hn] at hcnt
        have hrew : z p * ((((Ioc (n - H) n).filter (fun m => p ∣ m)).card : ℝ) / (H : ℝ)) - z p / (p : ℝ) =
            z p * (((((Ioc (n - H) n).filter (fun m => p ∣ m)).card : ℝ) - (H : ℝ) / (p : ℝ)) / (H : ℝ)) := by
          field_simp [hH_pos.ne', show (p : ℝ) ≠ 0 by exact_mod_cast (hPs_prime p hp).ne_zero]
        rw [hrew, abs_mul, abs_div, abs_of_pos hH_pos]
        have h1 : |(((Ioc (n - H) n).filter (fun m => p ∣ m)).card : ℝ) - (H : ℝ) / (p : ℝ)| / (H : ℝ) ≤ 1 / (H : ℝ) :=
          div_le_div_of_nonneg_right hcnt hH_pos.le
        calc |z p| * (|(((Ioc (n - H) n).filter (fun m => p ∣ m)).card : ℝ) - (H : ℝ) / (p : ℝ)| / (H : ℝ))
            ≤ L * (1 / (H : ℝ)) := mul_le_mul (hz p hp) h1 (by positivity) hL
          _ = L / (H : ℝ) := by ring
    _ = (P_small.card : ℝ) * (L / (H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ √(H : ℝ) * (L / (H : ℝ)) := mul_le_mul_of_nonneg_right hcard_Ps (by positivity)
    _ = L / √(H : ℝ) := by
        have hsq : (H : ℝ) = √(H : ℝ) * √(H : ℝ) := (Real.mul_self_sqrt hH_pos.le).symm
        nth_rw 2 [hsq]; field_simp [(Real.sqrt_pos.2 hH_pos).ne']

/-! ### Section 2: Elementary CRT `P_med` Bound -/

/-- For two distinct primes `p, q` and shifts `j₁, j₂`, `#{n ∈ Ioc A B | p ∣ (n - j₁) ∧ q ∣ (n - j₂)}`
equals `(B - A) / (p * q)` up to error `≤ 1` (assuming `max j₁ j₂ ≤ A`). -/
lemma card_two_primes_shift_Ioc {A B p q j₁ j₂ : ℕ} (hAB : A ≤ B) (hj₁ : j₁ ≤ A) (hj₂ : j₂ ≤ A)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    |(((Ioc A B).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂))).card : ℝ) -
      ((B - A : ℕ) : ℝ) / ((p * q : ℕ) : ℝ)| ≤ 1 := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  -- Use `Nat.chineseRemainder hcop j₁ j₂` to get `r` with `r ≡ j₁ [MOD p]` and `r ≡ j₂ [MOD q]`!
  let crt := Nat.chineseRemainder hcop j₁ j₂
  set r : ℕ := crt.val
  have hr1 : r ≡ j₁ [MOD p] := crt.property.1
  have hr2 : r ≡ j₂ [MOD q] := crt.property.2
  have hfilt_eq : (Ioc A B).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂)) =
      (Ioc A B).filter (fun n => n % (p * q) = r % (p * q)) := by
    ext n; simp only [mem_filter, mem_Ioc]
    refine and_congr_right fun hn => ?_
    rw [dvd_sub_iff_mod_eq (by omega) hp.pos, dvd_sub_iff_mod_eq (by omega) hq.pos]
    change (n ≡ j₁ [MOD p] ∧ n ≡ j₂ [MOD q]) ↔ n ≡ r [MOD p * q]
    have hcrt_iff : n ≡ r [MOD p * q] ↔ (n ≡ r [MOD p] ∧ n ≡ r [MOD q]) := by
      constructor
      · intro h; exact ⟨h.of_mul_right q, h.of_mul_left p⟩
      · rintro ⟨h1, h2⟩
        rcases le_total n r with hnr | hrn
        · have hd1 : p ∣ r - n := (dvd_sub_iff_mod_eq hnr hp.pos).2 h1.symm
          have hd2 : q ∣ r - n := (dvd_sub_iff_mod_eq hnr hq.pos).2 h2.symm
          exact ((dvd_sub_iff_mod_eq hnr (Nat.mul_pos hp.pos hq.pos)).1 (hcop.mul_dvd_of_dvd_of_dvd hd1 hd2)).symm
        · have hd1 : p ∣ n - r := (dvd_sub_iff_mod_eq hrn hp.pos).2 h1
          have hd2 : q ∣ n - r := (dvd_sub_iff_mod_eq hrn hq.pos).2 h2
          exact (dvd_sub_iff_mod_eq hrn (Nat.mul_pos hp.pos hq.pos)).1 (hcop.mul_dvd_of_dvd_of_dvd hd1 hd2)
    rw [hcrt_iff]
    exact ⟨fun ⟨hp1, hq2⟩ => ⟨hp1.trans hr1.symm, hq2.trans hr2.symm⟩,
      fun ⟨hp1, hq2⟩ => ⟨hp1.trans hr1, hq2.trans hr2⟩⟩
  rw [hfilt_eq]
  exact card_modEq_Ioc_sub_le hAB (Nat.mul_pos hp.pos hq.pos)

/-- Single-prime shifted divisibility count on `Ioc A B`. -/
lemma card_one_prime_shift_Ioc {A B p j : ℕ} (hAB : A ≤ B) (hj : j ≤ A) (hp : p.Prime) :
    |(((Ioc A B).filter (fun n => p ∣ (n - j))).card : ℝ) - ((B - A : ℕ) : ℝ) / (p : ℝ)| ≤ 1 := by
  have heq : (Ioc A B).filter (fun n => p ∣ (n - j)) = (Ioc A B).filter (fun n => n % p = j % p) := by
    ext n; simp only [mem_filter, mem_Ioc]
    exact and_congr_right fun hn => dvd_sub_iff_mod_eq (by omega) hp.pos
  rw [heq]; exact card_modEq_Ioc_sub_le hAB hp.one_le

set_option maxHeartbeats 300000 in
/-- **`P_med` Elementary CRT `L²` Bound**:
For `P_med = {p ≤ √Y / 10 prime | √H < p}`, `Y ≥ max 40000 (4 H)`, `|z p| ≤ L`,
`∑_{p ∈ P_med} z(p)^2 / p ≤ V`,
`(1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 Y⌋₊, (backwardWindowAverage H z_med n - μ_med)^2 ≤
  (V + 4 * L^2) / H + 6 * L^2 / √H + 400 * L^2 / (log (√Y / 10))^2`. -/
lemma short_interval_P_med {H : ℕ} (hH : 4 ≤ H) {Y L V : ℝ}
    (hY : max 40000 (4 * (H : ℝ)) ≤ Y) (hL : 0 ≤ L) (_hV : 0 ≤ V)
    {z : ℕ → ℝ} (hz : ∀ p : ℕ, p.Prime → |z p| ≤ L)
    (hV_bd : ∑ p ∈ (Nat.primesLE ⌊√Y / 10⌋₊).filter (fun p : ℕ => √(H : ℝ) < (p : ℝ)), z p ^ 2 / (p : ℝ) ≤ V) :
    let P_med : Finset ℕ := (Nat.primesLE ⌊√Y / 10⌋₊).filter (fun p : ℕ => √(H : ℝ) < (p : ℝ))
    let z_m : ℕ → ℝ := fun n => ∑ p ∈ P_med, if p ∣ n then z p else 0
    let μ_m : ℝ := ∑ p ∈ P_med, z p / (p : ℝ)
    (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_m n - μ_m) ^ 2 ≤
      (V + 4 * L ^ 2) / (H : ℝ) + 6 * L ^ 2 / √(H : ℝ) + 400 * L ^ 2 / (log (√Y / 10)) ^ 2 := by
  intro P_med z_m μ_m
  have hY40000 : (40000 : ℝ) ≤ Y := (le_max_left _ _).trans hY
  have hY4H : 4 * (H : ℝ) ≤ Y := (le_max_right _ _).trans hY
  have hY_pos : 0 < Y := by linarith
  have hH4R : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < H := by linarith
  have hsqY_ge : (20 : ℝ) ≤ √Y / 10 := by
    have h200 : (200 : ℝ) ≤ √Y := by rw [Real.le_sqrt (by norm_num) hY_pos.le]; linarith
    linarith
  have hfl_le : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
  have hH_le_flY : H ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY_pos.le).2 (by linarith)
  have hcard_Ioc : |((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) - Y| ≤ 1 := by
    rw [Nat.cast_sub hfl_le, abs_le]
    have h1 := Nat.floor_le hY_pos.le
    have h2 := Nat.lt_floor_add_one Y
    have h3 := Nat.floor_le (by linarith : 0 ≤ 2 * Y)
    have h4 := Nat.lt_floor_add_one (2 * Y)
    constructor <;> linarith
  have hcard_le2Y : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := by linarith [(abs_le.1 hcard_Ioc).2]
  -- Expand `(1/Y) ∑ n, (A_H(z_m; n) - μ_m)^2 = (1/H^2) ∑ j₁ < H, ∑ j₂ < H, (1/Y) ∑ n, (z_m(n-j₁) - μ_m)(z_m(n-j₂) - μ_m)`!
  have hexpand : (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_m n - μ_m) ^ 2 =
      (1 / (H : ℝ) ^ 2) * ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
        ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m)) := by
    have hterm : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (backwardWindowAverage H z_m n - μ_m) ^ 2 =
        (1 / (H : ℝ) ^ 2) * ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m) := by
      intro n _
      have h1 : backwardWindowAverage H z_m n - μ_m = (∑ j ∈ range H, (z_m (n - j) - μ_m)) / (H : ℝ) := by
        dsimp [backwardWindowAverage]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hH_pos.ne']
      rw [h1, div_pow, sq, Finset.sum_mul_sum]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show (1 / Y) * ((1 / (H : ℝ) ^ 2) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
        (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m)) =
      (1 / (H : ℝ) ^ 2) * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
        (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m)) by ring]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  -- Bound the correlation `C(j₁, j₂) := (1 / Y) ∑ n, (z_m (n - j₁) - μ_m) (z_m (n - j₂) - μ_m)` for every `j₁, j₂ < H`!
  have hcorr_bd : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H,
      (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m) ≤
      (if j₁ = j₂ then V + 4 * L ^ 2 else 6 * L ^ 2 / √(H : ℝ)) +
        400 * L ^ 2 / (log (√Y / 10)) ^ 2 := by
    intro j₁ hj₁ j₂ hj₂
    have hj1_le : j₁ ≤ ⌊Y⌋₊ := by have := mem_range.1 hj₁; omega
    have hj2_le : j₂ ≤ ⌊Y⌋₊ := by have := mem_range.1 hj₂; omega
    -- Expand `(z_m(n-j₁) - μ_m)(z_m(n-j₂) - μ_m) = ∑ p ∈ P_med, ∑ q ∈ P_med, z p * z q * (1_{p|n-j₁} - 1/p)(1_{q|n-j₂} - 1/q)`!
    have hcorr_eq : (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m) =
        ∑ p ∈ P_med, ∑ q ∈ P_med, z p * z q *
          ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂))).card : ℝ) / Y -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (q : ℝ)) -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => q ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
           ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (q : ℝ))) := by
      have hpt : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m) =
          ∑ p ∈ P_med, ∑ q ∈ P_med, z p * z q *
            ((if p ∣ (n - j₁) ∧ q ∣ (n - j₂) then (1 : ℝ) else 0) -
             (if p ∣ (n - j₁) then 1 / (q : ℝ) else 0) -
             (if q ∣ (n - j₂) then 1 / (p : ℝ) else 0) + 1 / ((p : ℝ) * (q : ℝ))) := by
        intro n _
        have h1 : z_m (n - j₁) - μ_m = ∑ p ∈ P_med, z p * ((if p ∣ (n - j₁) then (1 : ℝ) else 0) - 1 / (p : ℝ)) := by
          dsimp [z_m, μ_m]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
        have h2 : z_m (n - j₂) - μ_m = ∑ q ∈ P_med, z q * ((if q ∣ (n - j₂) then (1 : ℝ) else 0) - 1 / (q : ℝ)) := by
          dsimp [z_m, μ_m]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
        rw [h1, h2, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          by_cases hp : p ∣ (n - j₁) <;> by_cases hq : q ∣ (n - j₂) <;> simp [hp, hq] <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / Y), mul_assoc]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
        Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      ring
    rw [hcorr_eq]
    -- Split into off-diagonal `p ≠ q` and diagonal `p = q`!
    have hsplit_pq : ∀ p ∈ P_med,
        (∑ q ∈ P_med, z p * z q *
          ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂))).card : ℝ) / Y -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (q : ℝ)) -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => q ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
           ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (q : ℝ)))) =
        (z p ^ 2 *
          ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (p : ℝ)) -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
           ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ)))) +
        ∑ q ∈ P_med.erase p, z p * z q *
          ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂))).card : ℝ) / Y -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (q : ℝ)) -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => q ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
           ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (q : ℝ))) := fun p hp => by
      rw [← Finset.add_sum_erase _ _ hp, sq]
    rw [Finset.sum_congr rfl hsplit_pq, Finset.sum_add_distrib]
    -- Bound off-diagonal `p ≠ q` via CRT (`card_two_primes_shift_Ioc`) + Chebyshev (`pi_le_six_mul_div_log`)!
    have hoff_bd : ∑ p ∈ P_med, ∑ q ∈ P_med.erase p, z p * z q *
          ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂))).card : ℝ) / Y -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (q : ℝ)) -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => q ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
           ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (q : ℝ))) ≤
        400 * L ^ 2 / (log (√Y / 10)) ^ 2 := by
      have hterm : ∀ p ∈ P_med, ∀ q ∈ P_med.erase p,
          z p * z q *
            ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂))).card : ℝ) / Y -
             (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (q : ℝ)) -
             (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => q ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
             ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (q : ℝ))) ≤ 3 * L ^ 2 / Y := by
        intro p hp q hq
        have hqp_ne : q ≠ p := (Finset.mem_erase.1 hq).1
        have hq_mem : q ∈ P_med := (Finset.mem_erase.1 hq).2
        have hp_prime : p.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
        have hq_prime : q.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hq_mem).1).2
        have h1 := card_two_primes_shift_Ioc hfl_le hj1_le hj2_le hp_prime hq_prime hqp_ne.symm
        have h2 := card_one_prime_shift_Ioc hfl_le hj1_le hp_prime
        have h3 := card_one_prime_shift_Ioc hfl_le hj2_le hq_prime
        set Llen : ℝ := ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ)
        set c12 : ℝ := (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ q ∣ (n - j₂))).card : ℝ)
        set c1 : ℝ := (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ)
        set c2 : ℝ := (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => q ∣ (n - j₂))).card : ℝ)
        have hrew : c12 / Y - c1 / (Y * (q : ℝ)) - c2 / (Y * (p : ℝ)) + Llen / (Y * (p : ℝ) * (q : ℝ)) =
            (c12 - Llen / ((p * q : ℕ) : ℝ)) / Y -
            (c1 - Llen / (p : ℝ)) / (Y * (q : ℝ)) -
            (c2 - Llen / (q : ℝ)) / (Y * (p : ℝ)) := by
          rw [Nat.cast_mul]; field_simp [hY_pos.ne', show (p : ℝ) ≠ 0 by exact_mod_cast hp_prime.ne_zero,
            show (q : ℝ) ≠ 0 by exact_mod_cast hq_prime.ne_zero]; ring
        have habs_br : |c12 / Y - c1 / (Y * (q : ℝ)) - c2 / (Y * (p : ℝ)) + Llen / (Y * (p : ℝ) * (q : ℝ))| ≤ 3 / Y := by
          rw [hrew]
          have ha : |(c12 - Llen / ((p * q : ℕ) : ℝ)) / Y| ≤ 1 / Y := by
            rw [abs_div, abs_of_pos hY_pos]; exact div_le_div_of_nonneg_right h1 hY_pos.le
          have hb : |(c1 - Llen / (p : ℝ)) / (Y * (q : ℝ))| ≤ 1 / Y := by
            rw [abs_div, abs_of_pos (mul_pos hY_pos (by exact_mod_cast hq_prime.pos))]
            exact (div_le_div_of_nonneg_right h2 (by positivity)).trans
              (one_div_le_one_div_of_le hY_pos (le_mul_of_one_le_right hY_pos.le (by exact_mod_cast hq_prime.one_le)))
          have hc : |(c2 - Llen / (q : ℝ)) / (Y * (p : ℝ))| ≤ 1 / Y := by
            rw [abs_div, abs_of_pos (mul_pos hY_pos (by exact_mod_cast hp_prime.pos))]
            exact (div_le_div_of_nonneg_right h3 (by positivity)).trans
              (one_div_le_one_div_of_le hY_pos (le_mul_of_one_le_right hY_pos.le (by exact_mod_cast hp_prime.one_le)))
          have htri : |(c12 - Llen / ((p * q : ℕ) : ℝ)) / Y -
              (c1 - Llen / (p : ℝ)) / (Y * (q : ℝ)) -
              (c2 - Llen / (q : ℝ)) / (Y * (p : ℝ))| ≤
              |(c12 - Llen / ((p * q : ℕ) : ℝ)) / Y| +
              |(c1 - Llen / (p : ℝ)) / (Y * (q : ℝ))| +
              |(c2 - Llen / (q : ℝ)) / (Y * (p : ℝ))| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          linarith only [htri, ha, hb, hc, show 1 / Y + 1 / Y + 1 / Y = 3 / Y by ring]
        calc z p * z q * (c12 / Y - c1 / (Y * (q : ℝ)) - c2 / (Y * (p : ℝ)) + Llen / (Y * (p : ℝ) * (q : ℝ)))
            ≤ |z p * z q * (c12 / Y - c1 / (Y * (q : ℝ)) - c2 / (Y * (p : ℝ)) + Llen / (Y * (p : ℝ) * (q : ℝ)))| := le_abs_self _
          _ = |z p| * |z q| * |c12 / Y - c1 / (Y * (q : ℝ)) - c2 / (Y * (p : ℝ)) + Llen / (Y * (p : ℝ) * (q : ℝ))| := by
              rw [abs_mul, abs_mul]
          _ ≤ (L * L) * (3 / Y) :=
              mul_le_mul (mul_le_mul (hz p hp_prime) (hz q hq_prime) (abs_nonneg _) hL) habs_br (abs_nonneg _) (by positivity)
          _ = 3 * L ^ 2 / Y := by ring
      have hcard_Pmed : (P_med.card : ℝ) ≤ 6 * (√Y / 10) / log (√Y / 10) := by
        have hsub : P_med ⊆ Nat.primesLE ⌊√Y / 10⌋₊ := Finset.filter_subset _ _
        have hpi_eq : (Nat.primesLE ⌊√Y / 10⌋₊).card = Nat.primeCounting ⌊√Y / 10⌋₊ := by
          rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
          apply congr_arg Finset.card; ext p
          simp only [Nat.mem_primesLE, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]
        have hc : (P_med.card : ℝ) ≤ (Nat.primeCounting ⌊√Y / 10⌋₊ : ℝ) := by
          rw [← hpi_eq]; exact_mod_cast Finset.card_le_card hsub
        exact hc.trans (pi_le_six_mul_div_log (x := √Y / 10) (by linarith))
      calc ∑ p ∈ P_med, ∑ q ∈ P_med.erase p, z p * z q * _
          ≤ ∑ _p ∈ P_med, ∑ _q ∈ P_med.erase _p, (3 * L ^ 2 / Y) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
        _ ≤ ∑ _p ∈ P_med, ((P_med.card : ℝ) * (3 * L ^ 2 / Y)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (by positivity)
        _ = (P_med.card : ℝ) ^ 2 * (3 * L ^ 2 / Y) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (6 * (√Y / 10) / log (√Y / 10)) ^ 2 * (3 * L ^ 2 / Y) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_Pmed 2) (by positivity)
        _ = (108 / 100) * L ^ 2 / (log (√Y / 10)) ^ 2 := by
            rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hY_pos.le]
            field_simp [hY_pos.ne', (Real.log_pos (by linarith : 1 < √Y / 10)).ne']; ring
        _ ≤ 400 * L ^ 2 / (log (√Y / 10)) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            nlinarith [sq_nonneg L]
    -- Bound diagonal `p = q`: drop the negative middle terms (`≤ 0`) and bound the positive terms!
    have hdiag_bd : ∑ p ∈ P_med, z p ^ 2 *
          ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (p : ℝ)) -
           (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
           ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ))) ≤
        if j₁ = j₂ then V + 4 * L ^ 2 else 6 * L ^ 2 / √(H : ℝ) := by
      -- First bound the `1 / p^2` tail: `∑_{p ∈ P_med} z(p)^2 * (Llen / (Y * p^2)) ≤ 4 * L^2 / √H`!
      have hsq_tail : ∑ p ∈ P_med, z p ^ 2 * (((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ))) ≤
          4 * L ^ 2 / √(H : ℝ) := by
        have hPsub : P_med ⊆ Ioc ⌊√(H : ℝ)⌋₊ ⌊√Y / 10⌋₊ := fun p hp =>
          mem_Ioc.2 ⟨(Nat.floor_lt (Real.sqrt_nonneg _)).2 (mem_filter.1 hp).2,
            (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1⟩
        have hfl_ge1 : 1 ≤ ⌊√(H : ℝ)⌋₊ := (Nat.one_le_floor_iff _).2 (by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith)
        have hfl_half : √(H : ℝ) / 2 ≤ (⌊√(H : ℝ)⌋₊ : ℝ) := by
          have h2 : (2 : ℝ) ≤ √(H : ℝ) := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith
          linarith [Nat.lt_floor_add_one (√(H : ℝ))]
        calc ∑ p ∈ P_med, z p ^ 2 * (((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ)))
            ≤ ∑ p ∈ P_med, (2 * L ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_prime : p.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
              have hz2 : z p ^ 2 ≤ L ^ 2 := by
                have := pow_le_pow_left₀ (abs_nonneg _) (hz p hp_prime) 2; rwa [sq_abs] at this
              have hlen : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ)) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
                rw [show (Y * (p : ℝ) * (p : ℝ)) = Y * (p : ℝ) ^ 2 by ring, ← div_div]
                have h1 : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / Y ≤ 2 := (div_le_iff₀ hY_pos).2 hcard_le2Y
                have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg (p : ℝ))
                linarith [show 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) by ring]
              calc z p ^ 2 * (((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ)))
                  ≤ L ^ 2 * (2 * (1 / (p : ℝ) ^ 2)) := mul_le_mul hz2 hlen (by positivity) (sq_nonneg L)
                _ = (2 * L ^ 2) * (1 / (p : ℝ) ^ 2) := by ring
          _ = (2 * L ^ 2) * ∑ p ∈ P_med, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * L ^ 2) * ∑ p ∈ Ioc ⌊√(H : ℝ)⌋₊ ⌊√Y / 10⌋₊, (1 : ℝ) / (p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)) (by positivity)
          _ ≤ (2 * L ^ 2) * (1 / (⌊√(H : ℝ)⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hfl_ge1) (by positivity)
          _ ≤ (2 * L ^ 2) * (2 / √(H : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hH_pos)]; linarith
          _ = 4 * L ^ 2 / √(H : ℝ) := by ring
      have hdrop_neg : ∑ p ∈ P_med, z p ^ 2 *
            ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y -
             (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (p : ℝ)) -
             (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) +
             ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ))) ≤
          (∑ p ∈ P_med, z p ^ 2 * ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y)) +
          (∑ p ∈ P_med, z p ^ 2 * (((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (Y * (p : ℝ) * (p : ℝ)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 : 0 ≤ (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / (Y * (p : ℝ)) :=
          div_nonneg (Nat.cast_nonneg _) (mul_nonneg hY_pos.le (Nat.cast_nonneg _))
        have h2 : 0 ≤ (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₂))).card : ℝ) / (Y * (p : ℝ)) :=
          div_nonneg (Nat.cast_nonneg _) (mul_nonneg hY_pos.le (Nat.cast_nonneg _))
        have hz2 : 0 ≤ z p ^ 2 := sq_nonneg (z p)
        nlinarith only [hz2, h1, h2]
      refine hdrop_neg.trans ?_
      by_cases hj12 : j₁ = j₂
      · subst hj12; simp only [ite_true, and_self]
        have hfirst : ∑ p ∈ P_med, z p ^ 2 * ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / Y) ≤
            V + 2 * L ^ 2 := by
          have hterm : ∀ p ∈ P_med, z p ^ 2 * ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / Y) ≤
              z p ^ 2 / (p : ℝ) + 2 * L ^ 2 / Y := by
            intro p hp
            have hp_prime : p.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
            have hz2 : z p ^ 2 ≤ L ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (hz p hp_prime) 2; rwa [sq_abs] at this
            have hcnt := (abs_le.1 (card_one_prime_shift_Ioc hfl_le hj1_le hp_prime)).2
            have hdiv : (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / Y ≤ 1 / (p : ℝ) + 2 / Y := by
              have hL1 : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ Y + 1 := by linarith [(abs_le.1 hcard_Ioc).2]
              have h1 : (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) ≤ (Y + 1) / (p : ℝ) + 1 :=
                (by linarith : _ ≤ ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (p : ℝ) + 1).trans
                  (add_le_add (div_le_div_of_nonneg_right hL1 (Nat.cast_nonneg p)) le_rfl)
              have h2 : (Y + 1) / (p : ℝ) + 1 ≤ Y / (p : ℝ) + 2 := by
                have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hp_prime.pos)).2 (by exact_mod_cast hp_prime.one_le)
                linarith [show (Y + 1) / (p : ℝ) = Y / (p : ℝ) + 1 / (p : ℝ) by ring]
              have h3 := div_le_div_of_nonneg_right (h1.trans h2) hY_pos.le
              have heq : (Y / (p : ℝ) + 2) / Y = 1 / (p : ℝ) + 2 / Y := by field_simp [hY_pos.ne']
              linarith
            calc z p ^ 2 * ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / Y)
                ≤ z p ^ 2 * (1 / (p : ℝ) + 2 / Y) := mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
              _ = z p ^ 2 / (p : ℝ) + z p ^ 2 * (2 / Y) := by ring
              _ ≤ z p ^ 2 / (p : ℝ) + L ^ 2 * (2 / Y) := add_le_add le_rfl (mul_le_mul_of_nonneg_right hz2 (by positivity))
              _ = z p ^ 2 / (p : ℝ) + 2 * L ^ 2 / Y := by ring
          have hcard_Pmed : (P_med.card : ℝ) ≤ Y := by
            have hsub : P_med ⊆ Ioc 0 ⌊√Y / 10⌋₊ := fun p hp =>
              mem_Ioc.2 ⟨(Nat.mem_primesLE.1 (mem_filter.1 hp).1).2.pos, (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1⟩
            calc (P_med.card : ℝ) ≤ (⌊√Y / 10⌋₊ : ℝ) := by
                  have := Finset.card_le_card hsub; rw [Nat.card_Ioc, Nat.sub_zero] at this; exact_mod_cast this
              _ ≤ √Y / 10 := Nat.floor_le (by positivity)
              _ ≤ Y := by nlinarith [Real.sq_sqrt hY_pos.le, Real.sqrt_nonneg Y]
          calc ∑ p ∈ P_med, z p ^ 2 * ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) / Y)
              ≤ ∑ p ∈ P_med, (z p ^ 2 / (p : ℝ) + 2 * L ^ 2 / Y) := Finset.sum_le_sum hterm
            _ = (∑ p ∈ P_med, z p ^ 2 / (p : ℝ)) + (P_med.card : ℝ) * (2 * L ^ 2 / Y) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            _ ≤ V + Y * (2 * L ^ 2 / Y) := add_le_add hV_bd (mul_le_mul_of_nonneg_right hcard_Pmed (by positivity))
            _ = V + 2 * L ^ 2 := by field_simp [hY_pos.ne']
        have h4sq : 4 * L ^ 2 / √(H : ℝ) ≤ 2 * L ^ 2 := by
          have h2 : (2 : ℝ) ≤ √(H : ℝ) := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith
          rw [div_le_iff₀ (Real.sqrt_pos.2 hH_pos)]; nlinarith [sq_nonneg L]
        linarith [hfirst, hsq_tail, h4sq]
      · simp only [hj12, ite_false]
        -- `j₁ ≠ j₂`: let `h = max j₁ j₂ - min j₁ j₂ ∈ [1, H - 1]`. At most ONE `p ∈ P_med` divides `h`!
        set h : ℕ := max j₁ j₂ - min j₁ j₂
        have hh_pos : 0 < h := by dsimp [h]; omega
        have hh_ltH : h < H := by
          have h1 := mem_range.1 hj₁; have h2 := mem_range.1 hj₂; dsimp [h]; omega
        have hdvd_h : ∀ p ∈ P_med, ∀ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, p ∣ (n - j₁) ∧ p ∣ (n - j₂) → p ∣ h := by
          intro p _ n hn ⟨h1, h2⟩
          have hn_ge : ⌊Y⌋₊ < n := (mem_Ioc.1 hn).1
          rcases lt_or_gt_of_ne hj12 with hlt | hgt
          · have heq : h = (n - j₁) - (n - j₂) := by dsimp [h]; rw [max_eq_right hlt.le, min_eq_left hlt.le]; omega
            rw [heq]; exact Nat.dvd_sub h1 h2
          · have heq : h = (n - j₂) - (n - j₁) := by dsimp [h]; rw [max_eq_left hgt.le, min_eq_right hgt.le]; omega
            rw [heq]; exact Nat.dvd_sub h2 h1
        have hcard_h : (P_med.filter (fun p => p ∣ h)).card ≤ 1 := by
          refine Finset.card_le_one.2 fun p hp q hq => ?_
          by_contra hne
          have hp_mem := (mem_filter.1 hp).1; have hq_mem := (mem_filter.1 hq).1
          have hp_prime := (Nat.mem_primesLE.1 (mem_filter.1 hp_mem).1).2
          have hq_prime := (Nat.mem_primesLE.1 (mem_filter.1 hq_mem).1).2
          have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).2 hne
          have hdvd : p * q ∣ h := hcop.mul_dvd_of_dvd_of_dvd (mem_filter.1 hp).2 (mem_filter.1 hq).2
          have hle : ((p * q : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd hh_pos hdvd
          have hmul : (H : ℝ) < (p : ℝ) * (q : ℝ) := by
            have hsq : √(H : ℝ) * √(H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
            rw [← hsq]; exact mul_lt_mul'' (mem_filter.1 hp_mem).2 (mem_filter.1 hq_mem).2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hhR : (h : ℝ) < (H : ℝ) := by exact_mod_cast hh_ltH
          rw [Nat.cast_mul] at hle; linarith
        have hfirst : ∑ p ∈ P_med, z p ^ 2 *
              ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y) ≤
            2 * L ^ 2 / √(H : ℝ) := by
          have hzero : ∀ p ∈ P_med, p ∉ P_med.filter (fun p => p ∣ h) →
              z p ^ 2 * ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y) = 0 := by
            intro p hp hnot
            have hnot_dvd : ¬ p ∣ h := fun hd => hnot (mem_filter.2 ⟨hp, hd⟩)
            have hemp : (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂)) = ∅ := by
              ext n; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hn h1 h2; exact hnot_dvd (hdvd_h p hp n hn ⟨h1, h2⟩)
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
          rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
          calc ∑ p ∈ P_med.filter (fun p => p ∣ h), z p ^ 2 *
                ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y)
              ≤ ∑ _p ∈ P_med.filter (fun p => p ∣ h), (2 * L ^ 2 / √(H : ℝ)) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hp_mem := (mem_filter.1 hp).1
                have hp_prime := (Nat.mem_primesLE.1 (mem_filter.1 hp_mem).1).2
                have hz2 : z p ^ 2 ≤ L ^ 2 := by
                  have := pow_le_pow_left₀ (abs_nonneg _) (hz p hp_prime) 2; rwa [sq_abs] at this
                have hsub : (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂)) ⊆
                    (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁)) :=
                  fun n hn => mem_filter.2 ⟨(mem_filter.1 hn).1, (mem_filter.1 hn).2.1⟩
                have hcnt := (abs_le.1 (card_one_prime_shift_Ioc hfl_le hj1_le hp_prime)).2
                have hdiv : (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y ≤
                    2 / √(H : ℝ) := by
                  have h1 : (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) ≤
                      (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card hsub
                  have hL1 : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ Y + 1 := by linarith [(abs_le.1 hcard_Ioc).2]
                  have h2 : (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁))).card : ℝ) ≤ Y / (p : ℝ) + 2 := by
                    have ha : (Y + 1) / (p : ℝ) + 1 ≤ Y / (p : ℝ) + 2 := by
                      have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hp_prime.pos)).2 (by exact_mod_cast hp_prime.one_le)
                      linarith [show (Y + 1) / (p : ℝ) = Y / (p : ℝ) + 1 / (p : ℝ) by ring]
                    have hb : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) / (p : ℝ) + 1 ≤ (Y + 1) / (p : ℝ) + 1 :=
                      add_le_add (div_le_div_of_nonneg_right hL1 (Nat.cast_nonneg p)) le_rfl
                    linarith
                  have h3 := div_le_div_of_nonneg_right (h1.trans h2) hY_pos.le
                  have heq : (Y / (p : ℝ) + 2) / Y = 1 / (p : ℝ) + 2 / Y := by field_simp [hY_pos.ne']
                  have hp_gt : √(H : ℝ) < (p : ℝ) := (mem_filter.1 hp_mem).2
                  have h4 : 1 / (p : ℝ) ≤ 1 / √(H : ℝ) := one_div_le_one_div_of_le (Real.sqrt_pos.2 hH_pos) hp_gt.le
                  have h5 : 2 / Y ≤ 1 / √(H : ℝ) := by
                    rw [div_le_div_iff₀ hY_pos (Real.sqrt_pos.2 hH_pos)]
                    have hsqH : √(H : ℝ) ≤ (H : ℝ) := by
                      rw [Real.sqrt_le_left hH_pos.le]; nlinarith
                    linarith
                  linarith only [h3, heq, h4, h5, show 1 / √(H : ℝ) + 1 / √(H : ℝ) = 2 / √(H : ℝ) by ring]
                calc z p ^ 2 * ((((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => p ∣ (n - j₁) ∧ p ∣ (n - j₂))).card : ℝ) / Y)
                    ≤ L ^ 2 * (2 / √(H : ℝ)) := mul_le_mul hz2 hdiv (by positivity) (sq_nonneg L)
                  _ = 2 * L ^ 2 / √(H : ℝ) := by ring
            _ = ((P_med.filter (fun p => p ∣ h)).card : ℝ) * (2 * L ^ 2 / √(H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * (2 * L ^ 2 / √(H : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_h) (by positivity)
            _ = 2 * L ^ 2 / √(H : ℝ) := one_mul _
        linarith only [hfirst, hsq_tail, show 2 * L ^ 2 / √(H : ℝ) + 4 * L ^ 2 / √(H : ℝ) = 6 * L ^ 2 / √(H : ℝ) by ring]
    exact add_le_add hdiag_bd hoff_bd
  -- Sum `hcorr_bd` over `(j₁, j₂) ∈ range H × range H`!
  rw [hexpand]
  calc (1 / (H : ℝ) ^ 2) * ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
        ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_m (n - j₁) - μ_m) * (z_m (n - j₂) - μ_m))
      ≤ (1 / (H : ℝ) ^ 2) * ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ((if j₁ = j₂ then V + 4 * L ^ 2 else 6 * L ^ 2 / √(H : ℝ)) +
            400 * L ^ 2 / (log (√Y / 10)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hcorr_bd j₁ hj₁ j₂ hj₂)
          (by positivity)
    _ ≤ (V + 4 * L ^ 2) / (H : ℝ) + 6 * L ^ 2 / √(H : ℝ) + 400 * L ^ 2 / (log (√Y / 10)) ^ 2 := by
        have hinner : ∀ j₁ ∈ range H,
            (∑ j₂ ∈ range H, ((if j₁ = j₂ then V + 4 * L ^ 2 else 6 * L ^ 2 / √(H : ℝ)) +
              400 * L ^ 2 / (log (√Y / 10)) ^ 2)) ≤
            (V + 4 * L ^ 2) + (H : ℝ) * (6 * L ^ 2 / √(H : ℝ)) + (H : ℝ) * (400 * L ^ 2 / (log (√Y / 10)) ^ 2) := by
          intro j₁ hj₁
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.add_sum_erase _ _ hj₁]
          simp only [ite_true]
          have herase : ∑ j₂ ∈ (range H).erase j₁, (if j₁ = j₂ then V + 4 * L ^ 2 else 6 * L ^ 2 / √(H : ℝ)) ≤
              (H : ℝ) * (6 * L ^ 2 / √(H : ℝ)) := by
            have hrew : ∀ j₂ ∈ (range H).erase j₁,
                (if j₁ = j₂ then V + 4 * L ^ 2 else 6 * L ^ 2 / √(H : ℝ)) = 6 * L ^ 2 / √(H : ℝ) := fun j₂ hj₂ =>
              ite_eq_right fun heq => ((Finset.mem_erase.1 hj₂).1 heq.symm).elim
            rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by
              have : ((range H).erase j₁).card ≤ H := Finset.card_erase_le.trans (by simp)
              exact_mod_cast this) (by positivity)
          linarith
        have hsum := (Finset.sum_le_sum hinner).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (H : ℝ) ^ 2)
        have heq : (1 / (H : ℝ) ^ 2) * ((H : ℝ) * ((V + 4 * L ^ 2) + (H : ℝ) * (6 * L ^ 2 / √(H : ℝ)) +
            (H : ℝ) * (400 * L ^ 2 / (log (√Y / 10)) ^ 2))) =
            (V + 4 * L ^ 2) / (H : ℝ) + 6 * L ^ 2 / √(H : ℝ) + 400 * L ^ 2 / (log (√Y / 10)) ^ 2 := by
          field_simp [hH_pos.ne']
        linarith

/-! ### Section 3: Turán–Kubilius `P_edge` Bound -/

/-- **`P_edge` Bound via `turan_kubilius_stronglyAdditive` + `mertens_second_Ioc`**:
For `P_edge = {p ≤ 2 Y prime | (√Y / 10 < p ≤ 4 √Y) ∨ (Y^(1-δ) < p ≤ 2 Y)}`,
`(1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 Y⌋₊, (backwardWindowAverage H z_edge n - μ_edge)^2 ≤
  4 * C_TK * L^2 * (log 40 + log (2 / (1 - δ)) ...)` — specifically `O(L^2 * (δ + 1 / log Y))`! -/
lemma short_interval_P_edge {H : ℕ} (hH : 1 ≤ H) {Y L δ : ℝ}
    (hY : max 10000 (4 * (H : ℝ)) ≤ Y) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (z : ℕ → ℝ) (hz : ∀ p : ℕ, p.Prime → |z p| ≤ L) :
    let P_edge : Finset ℕ := (Nat.primesLE ⌊2 * Y⌋₊).filter
      (fun p : ℕ => (√Y / 10 < (p : ℝ) ∧ (p : ℝ) ≤ 4 * √Y) ∨ Y ^ (1 - δ) < (p : ℝ))
    let z_e : ℕ → ℝ := fun n => ∑ p ∈ P_edge, if p ∣ n then z p else 0
    let μ_e : ℝ := ∑ p ∈ P_edge, z p / (p : ℝ)
    (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_e n - μ_e) ^ 2 ≤
      64000 * L ^ 2 * (δ + 1 / log (√Y / 10)) := by
  intro P_edge z_e μ_e
  have hY10000 : (10000 : ℝ) ≤ Y := (le_max_left _ _).trans hY
  have hY4H : 4 * (H : ℝ) ≤ Y := (le_max_right _ _).trans hY
  have hY_pos : 0 < Y := by linarith
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  -- Step 1: Cauchy–Schwarz on `backwardWindowAverage H` gives
  -- `(1/Y) ∑_{n ∈ Ioc ⌊Y⌋₊ ⌊2Y⌋₊} (A_H(z_e; n) - μ_e)^2 ≤ (1/Y) ∑_{m ∈ Ioc 0 ⌊2Y⌋₊} (z_e m - μ_e)^2`!
  have hcs_avg : (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_e n - μ_e) ^ 2 ≤
      (1 / Y) * ∑ m ∈ Ioc 0 ⌊2 * Y⌋₊, (z_e m - μ_e) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (backwardWindowAverage H z_e n - μ_e) ^ 2 ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, (z_e (n - j) - μ_e) ^ 2 := by
      intro n _
      have h1 : backwardWindowAverage H z_e n - μ_e = (∑ j ∈ range H, (z_e (n - j) - μ_e)) / (H : ℝ) := by
        dsimp [backwardWindowAverage]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hH_pos.ne']
      rw [h1, div_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1 : ℝ)) (fun j => z_e (n - j) - μ_e)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
      have hdiv := div_le_div_of_nonneg_right hcs (sq_nonneg (H : ℝ))
      have heq : (H : ℝ) * (∑ j ∈ range H, (z_e (n - j) - μ_e) ^ 2) / (H : ℝ) ^ 2 =
          (1 / (H : ℝ)) * ∑ j ∈ range H, (z_e (n - j) - μ_e) ^ 2 := by field_simp [hH_pos.ne']
      linarith
    have hswap : ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ((1 / (H : ℝ)) * ∑ j ∈ range H, (z_e (n - j) - μ_e) ^ 2) =
        (1 / (H : ℝ)) * ∑ j ∈ range H, ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_e (n - j) - μ_e) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hshift_j : ∀ j ∈ range H,
        ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_e (n - j) - μ_e) ^ 2 ≤ ∑ m ∈ Ioc 0 ⌊2 * Y⌋₊, (z_e m - μ_e) ^ 2 := by
      intro j hj
      have hj_lt : j < H := mem_range.1 hj
      have hH_le : H ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY_pos.le).2 (by linarith)
      have hbij : ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_e (n - j) - μ_e) ^ 2 =
          ∑ m ∈ Ioc (⌊Y⌋₊ - j) (⌊2 * Y⌋₊ - j), (z_e m - μ_e) ^ 2 := by
        refine Finset.sum_bij (fun n _ => n - j) ?_ ?_ ?_ ?_
        · intro n hn; rw [mem_Ioc] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ heq; rw [mem_Ioc] at hn₁ hn₂; omega
        · intro m hm; rw [mem_Ioc] at hm; exact ⟨m + j, mem_Ioc.2 (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => sq_nonneg _)
      rw [mem_Ioc] at hm ⊢; omega
    calc ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_e n - μ_e) ^ 2
        ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (z_e (n - j) - μ_e) ^ 2 :=
          (Finset.sum_le_sum hpt).trans_eq hswap
      _ ≤ (1 / (H : ℝ)) * ∑ _j ∈ range H, ∑ m ∈ Ioc 0 ⌊2 * Y⌋₊, (z_e m - μ_e) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift_j) (by positivity)
      _ = ∑ m ∈ Ioc 0 ⌊2 * Y⌋₊, (z_e m - μ_e) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hH_pos.ne', one_mul]
  -- Step 2: Apply `turan_kubilius_stronglyAdditive` to the strongly additive function `z_e` at `2 * Y`!
  have hze_prime_val : ∀ p : ℕ, p.Prime → z_e p = if p ∈ P_edge then z p else 0 := by
    intro p hp_prime
    dsimp [z_e]
    by_cases hpE : p ∈ P_edge
    · simp only [hpE, ite_true]; rw [← Finset.sum_filter]
      have hfilt : P_edge.filter (fun q => q ∣ p) = {p} := by
        ext q; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hqE, hqp⟩ => (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesLE.1 (mem_filter.1 hqE).1).2 hp_prime).1 hqp,
          fun h => h.symm ▸ ⟨hpE, dvd_refl p⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · simp only [hpE, ite_false]
      refine Finset.sum_eq_zero fun q hq => ite_eq_right fun hqp => ?_
      have hq_prime := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2
      exact hpE ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 hqp ▸ hq)
  have hze_sa : IsStronglyAdditive z_e := by
    intro n hn
    have hrew_pf : ∀ p ∈ n.primeFactors, z_e p = if p ∈ P_edge then z p else 0 := fun p hp =>
      hze_prime_val p (Nat.prime_of_mem_primeFactors hp)
    rw [Finset.sum_congr rfl hrew_pf, ← Finset.sum_filter]
    dsimp [z_e]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨hpE, hpn⟩ => ⟨⟨(Nat.mem_primesLE.1 (mem_filter.1 hpE).1).2, hpn, hn.ne'⟩, hpE⟩,
      fun ⟨⟨_, hpn, _⟩, hpE⟩ => ⟨hpE, hpn⟩⟩
  have hze_pc : primeCenter z_e (2 * Y) = μ_e := by
    dsimp [primeCenter, μ_e]
    have hval : ∀ p ∈ Nat.primesLE ⌊2 * Y⌋₊, z_e p / (p : ℝ) = if p ∈ P_edge then z p / (p : ℝ) else 0 := fun p hp => by
      rw [hze_prime_val p (Nat.mem_primesLE.1 hp).2]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hval, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [mem_filter, and_iff_right_iff_imp]; intro hpE; exact (mem_filter.1 hpE).1
  have hze_pm2 : primeMoment z_e (2 * Y) 2 = ∑ p ∈ P_edge, |z p| ^ 2 / (p : ℝ) := by
    dsimp [primeMoment]
    have hval : ∀ p ∈ Nat.primesLE ⌊2 * Y⌋₊, |z_e p| ^ 2 / (p : ℝ) = if p ∈ P_edge then |z p| ^ 2 / (p : ℝ) else 0 := fun p hp => by
      rw [hze_prime_val p (Nat.mem_primesLE.1 hp).2]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hval, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [mem_filter, and_iff_right_iff_imp]; intro hpE; exact (mem_filter.1 hpE).1
  have htk_bd := turan_kubilius_stronglyAdditive z_e hze_sa (by linarith : 2 ≤ 2 * Y)
  dsimp [initialMean] at htk_bd
  rw [hze_pc, hze_pm2] at htk_bd
  -- Step 3: Bound `∑ p ∈ P_edge, 1 / p ≤ 100 * (δ + 1 / log (√Y / 10))` via `mertens_second_Ioc`!
  have hsum_inv_edge : ∑ p ∈ P_edge, (1 : ℝ) / (p : ℝ) ≤ 100 * (δ + 1 / log (√Y / 10)) := by
    set S1 : Finset ℕ := (Nat.primesLE ⌊4 * √Y⌋₊).filter (fun p : ℕ => √Y / 10 < (p : ℝ))
    set S2 : Finset ℕ := (Nat.primesLE ⌊2 * Y⌋₊).filter (fun p : ℕ => Y ^ (1 - δ) < (p : ℝ))
    have hsub : P_edge ⊆ S1 ∪ S2 := fun p hp => by
      have hp_mem := (mem_filter.1 hp).1
      rcases (mem_filter.1 hp).2 with ⟨h1, h2⟩ | h3
      · exact mem_union_left _ (mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.le_floor_iff (by positivity)).2 h2, (Nat.mem_primesLE.1 hp_mem).2⟩, h1⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hp_mem, h3⟩)
    have h10 : (10 : ℝ) ≤ √Y / 10 := by
      have h100 : (100 : ℝ) ≤ √Y := by rw [Real.le_sqrt (by norm_num) hY_pos.le]; linarith
      linarith
    have hlog10_pos : 0 < log (√Y / 10) := Real.log_pos (by linarith)
    have hm1 := (abs_le.1 (mertens_second_Ioc (a := √Y / 10) (b := 4 * √Y) (by linarith) (by linarith [Real.sqrt_nonneg Y]))).2
    have hlog1 : log (log (4 * √Y) / log (√Y / 10)) ≤ 10 / log (√Y / 10) := by
      have h40 : 4 * √Y = 40 * (√Y / 10) := by ring
      have hlog40 : log 40 ≤ 10 := by
        calc log 40 ≤ log (Real.exp 10) := Real.log_le_log (by norm_num) (by
              have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have hp := pow_le_pow_left₀ (by norm_num) he2 10
              rw [← Real.exp_nat_mul, mul_one] at hp; norm_num at hp; linarith)
          _ = 10 := Real.log_exp 10
      rw [h40, Real.log_mul (by norm_num) (by linarith), add_div, div_self hlog10_pos.ne']
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
        have : log 40 / log (√Y / 10) ≤ 10 / log (√Y / 10) := div_le_div_of_nonneg_right hlog40 hlog10_pos.le
        linarith)
    have hS1_bd : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ 42 / log (√Y / 10) := by
      linarith only [hm1, hlog1, show 32 / log (√Y / 10) + 10 / log (√Y / 10) = 42 / log (√Y / 10) by ring]
    have hY1δ_ge : √Y / 10 ≤ Y ^ (1 - δ) := by
      have h1 : √Y ≤ Y ^ (1 - δ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith [Real.sqrt_nonneg Y]
    have hY1δ_le : Y ^ (1 - δ) ≤ 2 * Y := by
      calc Y ^ (1 - δ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Y := Real.rpow_one Y
        _ ≤ 2 * Y := by linarith
    have hm2 := (abs_le.1 (mertens_second_Ioc (a := Y ^ (1 - δ)) (b := 2 * Y) (by linarith) hY1δ_le)).2
    have hlog2 : log (log (2 * Y) / log (Y ^ (1 - δ))) ≤ 2 * δ + 2 / log (√Y / 10) := by
      have hlogY_pos : 0 < log Y := Real.log_pos (by linarith)
      have h1δ_pos : 0 < 1 - δ := by linarith
      have hlog_eq : log (Y ^ (1 - δ)) = (1 - δ) * log Y := Real.log_rpow hY_pos (1 - δ)
      rw [Real.log_mul (by norm_num) hY_pos.ne', hlog_eq]
      have hdiv_le : (log 2 + log Y) / ((1 - δ) * log Y) ≤ 1 + 2 * δ + 2 / log (√Y / 10) := by
        have h1 : log 2 / ((1 - δ) * log Y) ≤ 2 / log (√Y / 10) := by
          have hl2 : log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have hden : log (√Y / 10) ≤ 2 * ((1 - δ) * log Y) := by
            have : log (√Y / 10) ≤ log Y := Real.log_le_log (by linarith) (by nlinarith [Real.sq_sqrt hY_pos.le, Real.sqrt_nonneg Y])
            nlinarith
          rw [div_le_div_iff₀ (mul_pos h1δ_pos hlogY_pos) hlog10_pos]
          nlinarith
        have h2 : log Y / ((1 - δ) * log Y) ≤ 1 + 2 * δ := by
          rw [mul_comm (1 - δ) (log Y), div_mul_eq_div_div, div_self hlogY_pos.ne', div_le_iff₀ h1δ_pos]
          nlinarith
        linarith [show (log 2 + log Y) / ((1 - δ) * log Y) = log 2 / ((1 - δ) * log Y) + log Y / ((1 - δ) * log Y) by ring]
      have hnum_pos : 0 < log 2 + log Y := add_pos (Real.log_pos (by norm_num)) hlogY_pos
      exact (Real.log_le_sub_one_of_pos (div_pos hnum_pos (mul_pos h1δ_pos hlogY_pos))).trans (by linarith)
    have h32_le : 32 / log (Y ^ (1 - δ)) ≤ 32 / log (√Y / 10) :=
      div_le_div_of_nonneg_left (by norm_num) hlog10_pos (Real.log_le_log (by linarith) hY1δ_ge)
    have hS2_bd : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤ 2 * δ + 34 / log (√Y / 10) := by
      linarith only [hm2, hlog2, h32_le, show 32 / log (√Y / 10) + 2 / log (√Y / 10) = 34 / log (√Y / 10) by ring]
    have hunion_le : ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) ≤ (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) := by
      have h := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      have hinter : 0 ≤ ∑ p ∈ S1 ∩ S2, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    calc ∑ p ∈ P_edge, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ S2, (1 : ℝ) / (p : ℝ)) := hunion_le
      _ ≤ 42 / log (√Y / 10) + (2 * δ + 34 / log (√Y / 10)) := add_le_add hS1_bd hS2_bd
      _ ≤ 100 * (δ + 1 / log (√Y / 10)) := by
          have : 0 ≤ 1 / log (√Y / 10) := div_nonneg zero_le_one hlog10_pos.le
          linarith [show 42 / log (√Y / 10) = 42 * (1 / log (√Y / 10)) by ring,
            show 34 / log (√Y / 10) = 34 * (1 / log (√Y / 10)) by ring]
  have hpm_le : ∑ p ∈ P_edge, |z p| ^ 2 / (p : ℝ) ≤ L ^ 2 * (100 * (δ + 1 / log (√Y / 10))) := by
    calc ∑ p ∈ P_edge, |z p| ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ P_edge, L ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hz p hp_prime) 2) (Nat.cast_nonneg p)
      _ = L ^ 2 * ∑ p ∈ P_edge, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ L ^ 2 * (100 * (δ + 1 / log (√Y / 10))) := mul_le_mul_of_nonneg_left hsum_inv_edge (sq_nonneg L)
  calc (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_e n - μ_e) ^ 2
      ≤ (1 / Y) * ∑ m ∈ Ioc 0 ⌊2 * Y⌋₊, (z_e m - μ_e) ^ 2 := hcs_avg
    _ = 2 * ((∑ m ∈ Ioc 0 ⌊2 * Y⌋₊, (z_e m - μ_e) ^ 2) / (2 * Y)) := by ring
    _ ≤ 2 * (320 * ∑ p ∈ P_edge, |z p| ^ 2 / (p : ℝ)) := mul_le_mul_of_nonneg_left htk_bd (by norm_num)
    _ ≤ 2 * (320 * (L ^ 2 * (100 * (δ + 1 / log (√Y / 10))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpm_le (by norm_num)) (by norm_num)
    _ = 64000 * L ^ 2 * (δ + 1 / log (√Y / 10)) := by ring

/-! ### Section 4: `P_main` Bound via `short_interval_parseval_bound` + `mr_medium_t_bound` -/

/-- Integrability of `‖f θ₁ v - f θ₂ v‖ ^ 2` for the Parseval short-interval window `f`. -/
private lemma integrable_parseval_diff_sq (c : ℕ → ℂ) (N : ℕ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    let f_win : ℝ → ℝ → ℂ := fun θ v =>
      (1 / ((θ : ℂ) * ((Real.exp v : ℝ) : ℂ))) *
        ∑ m ∈ (Ioc 0 N).filter (fun m : ℕ => Real.exp v < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (v + θ)), c m
    Integrable (fun v : ℝ => ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2) := by
  intro f_win
  have hsum_m : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℂ),
      (∀ m ∈ s, AEStronglyMeasurable (g m) volume) → AEStronglyMeasurable (fun v => ∑ m ∈ s, g m v) volume := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using aestronglyMeasurable_const
    | @insert a s has ih =>
      have : (fun v => ∑ m ∈ insert a s, g m v) = fun v => g a v + ∑ m ∈ s, g m v := by ext v; exact Finset.sum_insert has
      rw [this]; exact (hg a (mem_insert_self a s)).add (ih fun m hm => hg m (mem_insert_of_mem hm))
  have hf_rew : ∀ θ : ℝ, 0 < θ → ∀ v : ℝ, f_win θ v = ∑ m ∈ Ioc 0 N,
      Set.indicator (Set.Ico (log (m : ℝ) - θ) (log (m : ℝ)))
        (fun u : ℝ => (c m / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v := by
    intro θ hθ v; dsimp [f_win]; rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.1 hm).1
    have hiff : v ∈ Set.Ico (log (m : ℝ) - θ) (log (m : ℝ)) ↔
        Real.exp v < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (v + θ) := by
      simp only [Set.mem_Ico, ← Real.lt_log_iff_exp_lt hm_pos, ← Real.log_le_iff_le_exp hm_pos]
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hv : v ∈ Set.Ico (log (m : ℝ) - θ) (log (m : ℝ))
    · have h1 := hiff.1 hv
      rw [Set.indicator_of_mem hv]; simp only [h1.1, h1.2, and_self, ↓reduceIte, Real.exp_neg]
      push_cast; ring
    · have h0 : ¬(Real.exp v < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (v + θ)) := fun h => hv (hiff.2 h)
      rw [Set.indicator_of_notMem hv]; simp only [h0, ↓reduceIte]
  have hf_meas : ∀ θ : ℝ, 0 < θ → AEStronglyMeasurable (f_win θ) volume := fun θ hθ => by
    have : f_win θ = fun v => ∑ m ∈ Ioc 0 N,
        Set.indicator (Set.Ico (log (m : ℝ) - θ) (log (m : ℝ)))
          (fun u : ℝ => (c m / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v := funext (hf_rew θ hθ)
    rw [this]
    exact hsum_m _ _ fun m _ =>
      ((by fun_prop : Continuous fun u : ℝ => (c m / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)).aestronglyMeasurable).indicator measurableSet_Ico
  have hf_int : ∀ θ : ℝ, 0 < θ → Integrable (fun v : ℝ => ‖f_win θ v‖ ^ 2) := by
    intro θ hθ
    have hsupp : ∀ v : ℝ, v ∉ Set.Icc (-θ) (log ((N + 1 : ℕ) : ℝ)) → ‖f_win θ v‖ ^ 2 = 0 := by
      intro v hv; rw [hf_rew θ hθ v]
      have h0 : ∀ m ∈ Ioc 0 N, Set.indicator (Set.Ico (log (m : ℝ) - θ) (log (m : ℝ)))
          (fun u : ℝ => (c m / (θ : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ)) v = 0 := by
        intro m hm; refine Set.indicator_of_notMem (fun hmI => hv ⟨?_, ?_⟩) _
        · have : 0 ≤ log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Ioc.1 hm).1)
          linarith [hmI.1]
        · have hmN : (m : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := (mem_Ioc.1 hm).2; omega : m ≤ N + 1)
          have : log (m : ℝ) ≤ log ((N + 1 : ℕ) : ℝ) := Real.log_le_log (by exact_mod_cast (mem_Ioc.1 hm).1) hmN
          linarith [hmI.2]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, norm_zero, zero_pow (by norm_num)]
    set M : ℝ := (∑ m ∈ Ioc 0 N, ‖c m‖ / θ * Real.exp (θ - log (m : ℝ))) ^ 2
    have hM : ∀ v : ℝ, ‖f_win θ v‖ ^ 2 ≤ M := fun v => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hf_rew θ hθ v]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      by_cases hv : v ∈ Set.Ico (log (m : ℝ) - θ) (log (m : ℝ))
      · rw [Set.indicator_of_mem hv, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hθ.le, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hv.1])) (by positivity)
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    have hdom : Integrable (Set.indicator (Set.Icc (-θ) (log ((N + 1 : ℕ) : ℝ))) (fun _ : ℝ => M)) :=
      (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    refine Integrable.mono' hdom ((hf_meas θ hθ).norm.pow 2) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hv : v ∈ Set.Icc (-θ) (log ((N + 1 : ℕ) : ℝ))
    · rw [Set.indicator_of_mem hv]; exact hM v
    · rw [Set.indicator_of_notMem hv, hsupp v hv]
  refine Integrable.mono' (((hf_int θ₁ hθ₁).const_mul 2).add ((hf_int θ₂ hθ₂).const_mul 2))
    (((hf_meas θ₁ hθ₁).sub (hf_meas θ₂ hθ₂)).norm.pow 2) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f_win θ₁ v) (f_win θ₂ v)) 2
  nlinarith [sq_nonneg (‖f_win θ₁ v‖ - ‖f_win θ₂ v‖)]

set_option maxHeartbeats 400000 in
/-- Pointwise comparison between the backward short-interval average of `z_main` and the
multiplicative Parseval window `f θ₁ v` on a `(1 + ρ)`-slice `Y' ∈ [Y, 2 Y]`. -/
private lemma main_slice_window_compare {H : ℕ} (hH : 16 ≤ H)
    {Y Y' ρ L δ : ℝ} (hY : 10000 ≤ Y) (hY'_lo : Y ≤ Y') (_hY'_hi : Y' ≤ 2 * Y)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 16) (hHYρ : 16 * (H : ℝ) / ρ ≤ Y)
    (hL : 0 < L) (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 16)
    {z : ℕ → ℝ} (hz : ∀ p : ℕ, p.Prime → |z p| ≤ L)
    {n : ℕ} (hn_lo : Y' < (n : ℝ)) (hn_hi : (n : ℝ) ≤ Y' + ρ * Y) (hn_le2Y : (n : ℝ) ≤ 2 * Y)
    {v : ℝ} (hv_lo : log ((n - H : ℕ) : ℝ) ≤ v) (hv_hi : v < log ((n - H + 1 : ℕ) : ℝ)) :
    let P_main : Finset ℕ := (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p : ℕ => 4 * √Y < (p : ℝ))
    let z_main : ℕ → ℝ := fun m => ∑ p ∈ P_main, if p ∣ m then z p else 0
    let N : ℕ := ⌊4 * Y⌋₊
    let c : ℕ → ℂ := fun m => if m ∈ Ioc ⌊Y / 2⌋₊ N then (z_main m : ℂ) else 0
    let θ₁ : ℝ := (H : ℝ) / Y'
    let f₁ : ℝ → ℂ := fun u =>
      (1 / ((θ₁ : ℂ) * ((Real.exp u : ℝ) : ℂ))) *
        ∑ m ∈ (Ioc 0 N).filter (fun m : ℕ => Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (u + θ₁)), c m
    ‖((backwardWindowAverage H z_main n : ℝ) : ℂ) - f₁ v‖ ≤ 24 * ρ * L + 28 * L / (H : ℝ) := by
  intro P_main z_main N c θ₁ f₁
  have hY_pos : 0 < Y := by linarith
  have hY'_pos : 0 < Y' := by linarith
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₁_le_ρ16 : θ₁ ≤ ρ / 16 := by
    dsimp [θ₁]; rw [div_le_iff₀ hY'_pos]
    have h1 : 16 * (H : ℝ) ≤ Y * ρ := (div_le_iff₀ hρ_pos).1 hHYρ
    nlinarith
  have hθ₁_le_quarter : θ₁ ≤ 1 / 4 := by linarith
  have hH_le_Y4 : (H : ℝ) ≤ Y / 4 := by
    have h1 : 16 * (H : ℝ) ≤ Y * ρ := (div_le_iff₀ hρ_pos).1 hHYρ
    nlinarith
  have hn_ge_H : H ≤ n := by
    have : (H : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hnH_pos : (0 : ℝ) < ((n - H : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn_ge_H]; linarith
  have hPm_prime : ∀ p ∈ P_main, p.Prime := fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  have hPm_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ) := fun p hp => (mem_filter.1 hp).2
  have hz_main_le : ∀ m ∈ Ioc ⌊Y / 2⌋₊ N, |z_main m| ≤ L := by
    intro m hm
    have hm_pos : 0 < m := by have := (mem_Ioc.1 hm).1; omega
    have hm_hi : (m : ℝ) ≤ 16 * Y :=
      ((by exact_mod_cast (mem_Ioc.1 hm).2 : (m : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by positivity))).trans (by linarith)
    have hcard := card_large_prime_divisors_le_one (by linarith : 1 ≤ Y) hPm_prime hPm_lo hm_pos hm_hi
    dsimp [z_main]; rw [← Finset.sum_filter]
    calc |∑ p ∈ P_main.filter (fun p => p ∣ m), z p|
        ≤ ∑ p ∈ P_main.filter (fun p => p ∣ m), |z p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_main.filter (fun p => p ∣ m), L := Finset.sum_le_sum fun p hp => hz p (hPm_prime p (mem_filter.1 hp).1)
      _ = ((P_main.filter (fun p => p ∣ m)).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL.le
      _ = L := one_mul L
  -- Bounds on `x := exp v ∈ [n - H, n - H + 1)` and `x * exp θ₁`!
  set x : ℝ := Real.exp v
  have hx_lo : ((n - H : ℕ) : ℝ) ≤ x := by
    dsimp [x]; calc ((n - H : ℕ) : ℝ) = Real.exp (log ((n - H : ℕ) : ℝ)) := (Real.exp_log hnH_pos).symm
      _ ≤ Real.exp v := Real.exp_le_exp.2 hv_lo
  have hx_hi : x < ((n - H + 1 : ℕ) : ℝ) := by
    dsimp [x]; calc Real.exp v < Real.exp (log ((n - H + 1 : ℕ) : ℝ)) := Real.exp_lt_exp.2 hv_hi
      _ = ((n - H + 1 : ℕ) : ℝ) := Real.exp_log (by positivity)
  have hx_pos : 0 < x := Real.exp_pos v
  have hx_ge_Y2 : Y / 2 + 1 ≤ x := by rw [Nat.cast_sub hn_ge_H] at hx_lo; linarith
  have hx_le_3Y : x ≤ 3 * Y := by rw [Nat.cast_add, Nat.cast_sub hn_ge_H, Nat.cast_one] at hx_hi; linarith
  have hexp_θ₁_lo : 1 + θ₁ ≤ Real.exp θ₁ := by linarith [Real.add_one_le_exp θ₁]
  have hexp_θ₁_hi : Real.exp θ₁ ≤ 1 + θ₁ + θ₁ ^ 2 := by
    have h := Real.exp_bound (x := θ₁) (by rw [abs_of_pos hθ₁_pos]; linarith) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      abs_of_pos hθ₁_pos] at h
    have habs := (abs_le.1 h).2
    nlinarith [sq_nonneg θ₁]
  have hθx_diff : |θ₁ * x - (H : ℝ)| ≤ 3 * ρ * (H : ℝ) + 1 := by
    have h1 : x - Y' ≤ 2 * ρ * Y + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hn_ge_H, Nat.cast_one] at hx_hi; linarith
    have h2 : Y' - x ≤ (H : ℝ) := by rw [Nat.cast_sub hn_ge_H] at hx_lo; linarith
    have heq : θ₁ * x - (H : ℝ) = ((H : ℝ) / Y') * (x - Y') := by dsimp [θ₁]; field_simp [hY'_pos.ne']
    rw [heq, abs_mul, abs_of_pos (div_pos hH_pos hY'_pos)]
    have h3 : |x - Y'| ≤ 2 * ρ * Y + (H : ℝ) + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : ((H : ℝ) / Y') * (2 * ρ * Y + (H : ℝ) + 1) ≤ 3 * ρ * (H : ℝ) + 1 := by
      have ha : ((H : ℝ) / Y') * (2 * ρ * Y) ≤ 2 * ρ * (H : ℝ) := by
        have : Y / Y' ≤ 1 := (div_le_one hY'_pos).2 hY'_lo
        have hm := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * ρ * (H : ℝ))
        linarith [show ((H : ℝ) / Y') * (2 * ρ * Y) = 2 * ρ * (H : ℝ) * (Y / Y') by ring]
      have hb : ((H : ℝ) / Y') * (H : ℝ) ≤ ρ * (H : ℝ) := by
        have : (H : ℝ) / Y' ≤ ρ := by linarith [hθ₁_le_ρ16]
        have hm := mul_le_mul_of_nonneg_right this hH_pos.le; linarith
      have hc : ((H : ℝ) / Y') * 1 ≤ 1 := by rw [mul_one, div_le_one hY'_pos]; linarith
      linarith [show ((H : ℝ) / Y') * (2 * ρ * Y + (H : ℝ) + 1) =
        ((H : ℝ) / Y') * (2 * ρ * Y) + ((H : ℝ) / Y') * (H : ℝ) + ((H : ℝ) / Y') * 1 by ring]
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
  have hθx_ge_halfH : (H : ℝ) / 2 ≤ θ₁ * x := by
    have h1 := (abs_le.1 hθx_diff).1
    have hH16 : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith
  have hθx_le_2H : θ₁ * x ≤ 2 * (H : ℝ) := by
    have h1 := (abs_le.1 hθx_diff).2
    have hH16 : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith
  -- Right endpoint `x * exp θ₁` vs `n`: `|x * exp θ₁ - n| ≤ 4 * ρ * H + 3`!
  have hright_diff : |Real.exp (v + θ₁) - (n : ℝ)| ≤ 4 * ρ * (H : ℝ) + 3 := by
    rw [Real.exp_add]; change |x * Real.exp θ₁ - (n : ℝ)| ≤ _
    have hθ2x : θ₁ ^ 2 * x ≤ ρ * (H : ℝ) := by
      have : θ₁ ^ 2 * x = θ₁ * (θ₁ * x) := by ring
      rw [this]; nlinarith [hθ₁_le_ρ16, hθx_le_2H]
    have hx_sub : |x - ((n : ℝ) - (H : ℝ))| ≤ 1 := by
      rw [Nat.cast_sub hn_ge_H] at hx_lo
      rw [Nat.cast_add, Nat.cast_sub hn_ge_H, Nat.cast_one] at hx_hi
      rw [abs_le]; constructor <;> linarith
    have hlo : - (4 * ρ * (H : ℝ) + 3) ≤ x * Real.exp θ₁ - (n : ℝ) := by
      have h1 : x * (1 + θ₁) ≤ x * Real.exp θ₁ := mul_le_mul_of_nonneg_left hexp_θ₁_lo hx_pos.le
      have hρH : 0 ≤ ρ * (H : ℝ) := mul_nonneg hρ_pos.le hH_pos.le
      linarith only [h1, hρH, (abs_le.1 hθx_diff).1, (abs_le.1 hx_sub).1]
    have hhi : x * Real.exp θ₁ - (n : ℝ) ≤ 4 * ρ * (H : ℝ) + 3 := by
      have h1 : x * Real.exp θ₁ ≤ x * (1 + θ₁ + θ₁ ^ 2) := mul_le_mul_of_nonneg_left hexp_θ₁_hi hx_pos.le
      linarith only [h1, (abs_le.1 hθx_diff).2, (abs_le.1 hx_sub).2, hθ2x]
    exact abs_le.2 ⟨hlo, hhi⟩
  set S_win : Finset ℕ := Ioc (n - H) n
  set S_f : Finset ℕ := (Ioc 0 N).filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (v + θ₁))
  have hS_win_sub : S_win ⊆ Ioc ⌊Y / 2⌋₊ N := fun m hm => by
    rw [mem_Ioc] at hm ⊢
    refine ⟨(Nat.floor_lt (by positivity)).2 ?_, (Nat.le_floor_iff (by positivity)).2 ?_⟩
    · have : ((n - H : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      rw [Nat.cast_sub hn_ge_H] at this; linarith
    · exact (by exact_mod_cast hm.2 : (m : ℝ) ≤ (n : ℝ)).trans (by linarith)
  have hS_f_sub : S_f ⊆ Ioc ⌊Y / 2⌋₊ N := fun m hm => by
    have h1 := mem_Ioc.1 (mem_filter.1 hm).1
    have h2 := (mem_filter.1 hm).2
    exact mem_Ioc.2 ⟨(Nat.floor_lt (by positivity)).2 (by linarith), h1.2⟩
  set D_rad : ℕ := ⌈4 * ρ * (H : ℝ) + 3⌉₊
  have hsym_card : ((S_win \ S_f).card + (S_f \ S_win).card : ℝ) ≤ 8 * ρ * (H : ℝ) + 12 := by
    have hsub1 : S_win \ S_f ⊆ insert (n - H + 1) (Icc (n - D_rad) n) := by
      intro m hm
      have hmw := mem_Ioc.1 (Finset.mem_sdiff.1 hm).1
      have hnotf := (Finset.mem_sdiff.1 hm).2
      by_cases hm1 : m = n - H + 1
      · exact hm1 ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_Icc.2 ⟨?_, hmw.2⟩)
        have hxm : x < (m : ℝ) := by
          have : ((n - H + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n - H + 1 ≤ m)
          linarith
        have hm_gtR : Real.exp (v + θ₁) < (m : ℝ) := by
          by_contra hle; push Not at hle
          have hmN : m ∈ Ioc 0 N := mem_Ioc.2 ⟨by omega, (hS_win_sub (Finset.mem_sdiff.1 hm).1 |> mem_Ioc.1).2⟩
          exact hnotf (mem_filter.2 ⟨hmN, hxm, hle⟩)
        have hdiff : (n : ℝ) - (m : ℝ) ≤ (D_rad : ℝ) := by
          have h1 := (abs_le.1 hright_diff).1
          have h2 : 4 * ρ * (H : ℝ) + 3 ≤ (D_rad : ℝ) := Nat.le_ceil _
          linarith
        have hnat : n - m ≤ D_rad := by
          have : ((n - m : ℕ) : ℝ) ≤ (D_rad : ℝ) := by rw [Nat.cast_sub hmw.2]; exact hdiff
          exact_mod_cast this
        omega
    have hsub2 : S_f \ S_win ⊆ Ioc n (n + D_rad) := by
      intro m hm
      have hmf := mem_filter.1 (Finset.mem_sdiff.1 hm).1
      have hnotw := (Finset.mem_sdiff.1 hm).2
      have hm_gt : n - H < m := by
        have : ((n - H : ℕ) : ℝ) < (m : ℝ) := lt_of_le_of_lt hx_lo hmf.2.1
        exact_mod_cast this
      have hm_gtn : n < m := by
        by_contra hle; push Not at hle; exact hnotw (mem_Ioc.2 ⟨hm_gt, hle⟩)
      have hdiff : (m : ℝ) - (n : ℝ) ≤ (D_rad : ℝ) := by
        have h1 := (abs_le.1 hright_diff).2
        have h2 : 4 * ρ * (H : ℝ) + 3 ≤ (D_rad : ℝ) := Nat.le_ceil _
        linarith [hmf.2.2]
      have hnat : m - n ≤ D_rad := by
        have : ((m - n : ℕ) : ℝ) ≤ (D_rad : ℝ) := by rw [Nat.cast_sub hm_gtn.le]; exact hdiff
        exact_mod_cast this
      exact mem_Ioc.2 ⟨hm_gtn, by omega⟩
    have hc1 : (S_win \ S_f).card ≤ D_rad + 2 := by
      calc (S_win \ S_f).card ≤ (insert (n - H + 1) (Icc (n - D_rad) n)).card := Finset.card_le_card hsub1
        _ ≤ (Icc (n - D_rad) n).card + 1 := Finset.card_insert_le _ _
        _ ≤ D_rad + 2 := by rw [Nat.card_Icc]; omega
    have hc2 : (S_f \ S_win).card ≤ D_rad := by
      calc (S_f \ S_win).card ≤ (Ioc n (n + D_rad)).card := Finset.card_le_card hsub2
        _ = D_rad := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
    have hDrad_le : (D_rad : ℝ) < 4 * ρ * (H : ℝ) + 4 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * ρ * (H : ℝ) + 3); linarith
    have hc1R : ((S_win \ S_f).card : ℝ) ≤ (D_rad : ℝ) + 2 := by exact_mod_cast hc1
    have hc2R : ((S_f \ S_win).card : ℝ) ≤ (D_rad : ℝ) := by exact_mod_cast hc2
    linarith
  -- Rewrite both `backwardWindowAverage H z_main n` and `f₁ v` in terms of `∑ m ∈ S_win, z_main m` and `∑ m ∈ S_f, z_main m`!
  have hwin_eq : backwardWindowAverage H z_main n = (1 / (H : ℝ)) * ∑ m ∈ S_win, z_main m := by
    dsimp [backwardWindowAverage, S_win]; rw [one_div_mul_eq_div]
    congr 1
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Ioc]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
    · intro m hm; rw [mem_Ioc] at hm; exact ⟨n - m, mem_range.2 (by omega), by omega⟩
    · intro _ _; rfl
  have hf1_eq : f₁ v = (((1 / (θ₁ * x) * ∑ m ∈ S_f, z_main m : ℝ) : ℂ)) := by
    dsimp [f₁, S_f, x]
    have hsum_c : ∑ m ∈ S_f, c m = ((∑ m ∈ S_f, z_main m : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun m hm => by dsimp [c]; simp [hS_f_sub hm]
    rw [hsum_c]; push_cast; ring
  rw [hwin_eq, hf1_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- Bound `|(1/H) ∑_{S_win} z_main - (1/(θ₁ x)) ∑_{S_f} z_main|`!
  set SW := ∑ m ∈ S_win, z_main m
  set SF := ∑ m ∈ S_f, z_main m
  have hSW_le : |SW| ≤ (H : ℝ) * L := by
    calc |SW| ≤ ∑ m ∈ S_win, |z_main m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ S_win, L := Finset.sum_le_sum fun m hm => hz_main_le m (hS_win_sub hm)
      _ = (H : ℝ) * L := by rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_sub_self hn_ge_H, nsmul_eq_mul]
  have hdiff_S : |SW - SF| ≤ (8 * ρ * (H : ℝ) + 12) * L := by
    have hd1 : Disjoint (S_win ∩ S_f) (S_win \ S_f) :=
      Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    have hd2 : Disjoint (S_f ∩ S_win) (S_f \ S_win) :=
      Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    have hu1 : S_win ∩ S_f ∪ S_win \ S_f = S_win := by
      ext m; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hu2 : S_f ∩ S_win ∪ S_f \ S_win = S_f := by
      ext m; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hsplit_W : SW = (∑ m ∈ S_win ∩ S_f, z_main m) + ∑ m ∈ S_win \ S_f, z_main m := by
      dsimp [SW]; rw [← Finset.sum_union hd1, hu1]
    have hsplit_F : SF = (∑ m ∈ S_win ∩ S_f, z_main m) + ∑ m ∈ S_f \ S_win, z_main m := by
      dsimp [SF]; rw [Finset.inter_comm, ← Finset.sum_union hd2, hu2]
    rw [hsplit_W, hsplit_F, show (∑ m ∈ S_win ∩ S_f, z_main m) + (∑ m ∈ S_win \ S_f, z_main m) -
      ((∑ m ∈ S_win ∩ S_f, z_main m) + ∑ m ∈ S_f \ S_win, z_main m) =
      (∑ m ∈ S_win \ S_f, z_main m) - ∑ m ∈ S_f \ S_win, z_main m by ring]
    have h1 : |∑ m ∈ S_win \ S_f, z_main m| ≤ ((S_win \ S_f).card : ℝ) * L :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm => hz_main_le m (hS_win_sub (Finset.mem_sdiff.1 hm).1)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    have h2 : |∑ m ∈ S_f \ S_win, z_main m| ≤ ((S_f \ S_win).card : ℝ) * L :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm => hz_main_le m (hS_f_sub (Finset.mem_sdiff.1 hm).1)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    calc |(∑ m ∈ S_win \ S_f, z_main m) - ∑ m ∈ S_f \ S_win, z_main m|
        ≤ |∑ m ∈ S_win \ S_f, z_main m| + |∑ m ∈ S_f \ S_win, z_main m| := abs_sub _ _
      _ ≤ ((S_win \ S_f).card : ℝ) * L + ((S_f \ S_win).card : ℝ) * L := add_le_add h1 h2
      _ = ((S_win \ S_f).card + (S_f \ S_win).card : ℝ) * L := by ring
      _ ≤ (8 * ρ * (H : ℝ) + 12) * L := mul_le_mul_of_nonneg_right hsym_card hL.le
  have hrew : (1 / (H : ℝ)) * SW - (1 / (θ₁ * x)) * SF =
      (1 / (H : ℝ) - 1 / (θ₁ * x)) * SW + (1 / (θ₁ * x)) * (SW - SF) := by ring
  rw [hrew]
  have h1 : |(1 / (H : ℝ) - 1 / (θ₁ * x)) * SW| ≤ (6 * ρ + 2 / (H : ℝ)) * L := by
    rw [abs_mul]
    have hcoeff : |1 / (H : ℝ) - 1 / (θ₁ * x)| ≤ (6 * ρ + 2 / (H : ℝ)) / (H : ℝ) := by
      have hsub_eq : 1 / (H : ℝ) - 1 / (θ₁ * x) = (θ₁ * x - (H : ℝ)) / ((H : ℝ) * (θ₁ * x)) := by
        field_simp [hH_pos.ne', (mul_pos hθ₁_pos hx_pos).ne']
      rw [hsub_eq, abs_div, abs_of_pos (mul_pos hH_pos (mul_pos hθ₁_pos hx_pos))]
      calc |θ₁ * x - (H : ℝ)| / ((H : ℝ) * (θ₁ * x))
          ≤ (3 * ρ * (H : ℝ) + 1) / ((H : ℝ) * ((H : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hθx_diff (by positivity) (mul_le_mul_of_nonneg_left hθx_ge_halfH hH_pos.le)
        _ = (6 * ρ + 2 / (H : ℝ)) / (H : ℝ) := by field_simp [hH_pos.ne']; ring
    calc |1 / (H : ℝ) - 1 / (θ₁ * x)| * |SW|
        ≤ ((6 * ρ + 2 / (H : ℝ)) / (H : ℝ)) * ((H : ℝ) * L) := mul_le_mul hcoeff hSW_le (abs_nonneg _) (by positivity)
      _ = (6 * ρ + 2 / (H : ℝ)) * L := by field_simp [hH_pos.ne']
  have h2 : |(1 / (θ₁ * x)) * (SW - SF)| ≤ (16 * ρ + 24 / (H : ℝ)) * L := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (θ₁ * x))]
    have hinv : 1 / (θ₁ * x) ≤ 2 / (H : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hθ₁_pos hx_pos) hH_pos]; linarith
    calc (1 / (θ₁ * x)) * |SW - SF|
        ≤ (2 / (H : ℝ)) * ((8 * ρ * (H : ℝ) + 12) * L) := mul_le_mul hinv hdiff_S (abs_nonneg _) (by positivity)
      _ = (16 * ρ + 24 / (H : ℝ)) * L := by field_simp [hH_pos.ne']; ring
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hpos1 : 0 ≤ ρ * L := by positivity
  have hpos2 : 0 ≤ L / (H : ℝ) := by positivity
  linarith [htri, show (6 * ρ + 2 / (H : ℝ)) * L + (16 * ρ + 24 / (H : ℝ)) * L =
    22 * (ρ * L) + 26 * (L / (H : ℝ)) by ring,
    show 24 * ρ * L + 28 * L / (H : ℝ) = 24 * (ρ * L) + 28 * (L / (H : ℝ)) by ring]

/-- Pointwise comparison between the long-scale Parseval window `f₂ v` (`θ₂ = Y ^ (-δ / 8)`)
and `μ_main = ∑ p ∈ P_main, z p / p` on `v ∈ [log(Y/2 + 1), log(2 Y + 1)]`. -/
private lemma main_long_scale_compare {Y L δ : ℝ}
    (hY : max 10000 (Real.exp 64) ≤ Y) (hL : 0 < L) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (hθ₂_le : Y ^ (-δ / 8) ≤ 1 / 4)
    {z : ℕ → ℝ} (hz : ∀ p : ℕ, p.Prime → |z p| ≤ L)
    {v : ℝ} (hv_lo : log (Y / 2 + 1) ≤ v) (hv_hi : v ≤ log (2 * Y + 1)) :
    let P_main : Finset ℕ := (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p : ℕ => 4 * √Y < (p : ℝ))
    let z_main : ℕ → ℝ := fun m => ∑ p ∈ P_main, if p ∣ m then z p else 0
    let μ_main : ℝ := ∑ p ∈ P_main, z p / (p : ℝ)
    let N : ℕ := ⌊4 * Y⌋₊
    let c : ℕ → ℂ := fun m => if m ∈ Ioc ⌊Y / 2⌋₊ N then (z_main m : ℂ) else 0
    let θ₂ : ℝ := Y ^ (-δ / 8)
    let f₂ : ℝ → ℂ := fun u =>
      (1 / ((θ₂ : ℂ) * ((Real.exp u : ℝ) : ℂ))) *
        ∑ m ∈ (Ioc 0 N).filter (fun m : ℕ => Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (u + θ₂)), c m
    ‖f₂ v - (μ_main : ℂ)‖ ≤ 20 * L * Y ^ (-δ / 8) := by
  intro P_main z_main μ_main N c θ₂ f₂
  have hY10000 : (10000 : ℝ) ≤ Y := (le_max_left _ _).trans hY
  have hY_pos : 0 < Y := by linarith
  have hθ₂_pos : 0 < θ₂ := by dsimp [θ₂]; positivity
  set x : ℝ := Real.exp v
  have hx_pos : 0 < x := Real.exp_pos v
  have hx_lo : Y / 2 + 1 ≤ x := by
    dsimp [x]; calc Y / 2 + 1 = Real.exp (log (Y / 2 + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp v := Real.exp_le_exp.2 hv_lo
  have hx_hi : x ≤ 2 * Y + 1 := by
    dsimp [x]; calc Real.exp v ≤ Real.exp (log (2 * Y + 1)) := Real.exp_le_exp.2 hv_hi
      _ = 2 * Y + 1 := Real.exp_log (by linarith)
  have hexp_θ₂_hi : Real.exp θ₂ ≤ 1 + θ₂ + θ₂ ^ 2 := by
    have h := Real.exp_bound (x := θ₂) (by rw [abs_of_pos hθ₂_pos]; linarith) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      abs_of_pos hθ₂_pos] at h
    nlinarith [(abs_le.1 h).2, sq_nonneg θ₂]
  have hexp_θ₂_lo : 1 + θ₂ ≤ Real.exp θ₂ := by linarith [Real.add_one_le_exp θ₂]
  have hR_le_4Y : Real.exp (v + θ₂) ≤ 4 * Y := by
    rw [Real.exp_add]; change x * Real.exp θ₂ ≤ 4 * Y
    have h1 : Real.exp θ₂ ≤ 3 / 2 := by nlinarith [hexp_θ₂_hi, hθ₂_le]
    nlinarith [mul_le_mul_of_nonneg_left h1 hx_pos.le]
  set A : ℕ := ⌊x⌋₊
  set B : ℕ := ⌊Real.exp (v + θ₂)⌋₊
  have hAB : A ≤ B := Nat.floor_mono (by rw [Real.exp_add]; exact le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hθ₂_pos.le))
  have hS_eq : (Ioc 0 N).filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (v + θ₂)) = Ioc A B := by
    ext m; simp only [mem_filter, mem_Ioc, A, B, Nat.floor_lt hx_pos.le, Nat.le_floor_iff (Real.exp_pos _).le]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, (Nat.le_floor_iff (by positivity)).2 (h2.trans hR_le_4Y)⟩, h1, h2⟩
      have : (0 : ℝ) < (m : ℝ) := lt_trans hx_pos h1
      exact_mod_cast this
  have hIoc_sub : Ioc A B ⊆ Ioc ⌊Y / 2⌋₊ N := fun m hm => by
    rw [mem_Ioc] at hm ⊢
    refine ⟨(Nat.floor_lt (by positivity)).2 ?_, (Nat.le_floor_iff (by positivity)).2 ?_⟩
    · have : x < (m : ℝ) := (Nat.floor_lt hx_pos.le).1 hm.1; linarith
    · exact ((by exact_mod_cast hm.2 : (m : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le (Real.exp_pos _).le)).trans hR_le_4Y
  -- Swap `∑ m ∈ Ioc A B` and `∑ p ∈ P_main`!
  have hf2_eq : f₂ v = (((∑ p ∈ P_main, z p * ((((Ioc A B).filter (fun m => p ∣ m)).card : ℝ) / (θ₂ * x)) : ℝ) : ℂ)) := by
    dsimp [f₂]; rw [hS_eq]
    have hsum_c : ∑ m ∈ Ioc A B, c m = ((∑ m ∈ Ioc A B, z_main m : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun m hm => by dsimp [c]; simp [hIoc_sub hm]
    rw [hsum_c]
    have hswap : (1 / (θ₂ * x)) * ∑ m ∈ Ioc A B, z_main m =
        ∑ p ∈ P_main, z p * ((((Ioc A B).filter (fun m => p ∣ m)).card : ℝ) / (θ₂ * x)) := by
      dsimp [z_main]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [← hswap]; dsimp [x]; push_cast; ring
  rw [hf2_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  dsimp [μ_main]; rw [← Finset.sum_sub_distrib]
  -- Bound `|(B - A) / (θ₂ x) - 1| ≤ θ₂ + 2 / (θ₂ x)`!
  have hBA_diff : |((B - A : ℕ) : ℝ) - θ₂ * x| ≤ θ₂ ^ 2 * x + 2 := by
    rw [Nat.cast_sub hAB, abs_le]
    have hA1 := Nat.floor_le hx_pos.le
    have hA2 := Nat.lt_floor_add_one x
    have hB1 : (B : ℝ) ≤ x * Real.exp θ₂ := by
      dsimp [B, x]; rw [← Real.exp_add]; exact Nat.floor_le (Real.exp_pos (v + θ₂)).le
    have hB2 : x * Real.exp θ₂ < (B : ℝ) + 1 := by
      dsimp [B, x]; rw [← Real.exp_add]; exact Nat.lt_floor_add_one (Real.exp (v + θ₂))
    have hlo : x + θ₂ * x ≤ x * Real.exp θ₂ := by nlinarith [mul_le_mul_of_nonneg_left hexp_θ₂_lo hx_pos.le]
    have hhi : x * Real.exp θ₂ ≤ x + θ₂ * x + θ₂ ^ 2 * x := by nlinarith [mul_le_mul_of_nonneg_left hexp_θ₂_hi hx_pos.le]
    constructor <;> linarith only [hA1, hA2, hB1, hB2, hlo, hhi]
  -- Bound `∑ p ∈ P_main, 1 / p ≤ log 2 + 2 ≤ 3` via `mertens_second_Ioc`!
  have hsum_inv_P : ∑ p ∈ P_main, (1 : ℝ) / (p : ℝ) ≤ 3 := by
    have hsub : P_main ⊆ (Nat.primesLE ⌊Y⌋₊).filter (fun p : ℕ => √Y < (p : ℝ)) := fun p hp => by
      have hp_mem := Nat.mem_primesLE.1 (mem_filter.1 hp).1
      refine mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hp_mem.1.trans (Nat.floor_mono ?_), hp_mem.2⟩,
        by linarith [(mem_filter.1 hp).2, Real.sqrt_nonneg Y]⟩
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one Y)
    have hsq_ge2 : (2 : ℝ) ≤ √Y := by rw [Real.le_sqrt (by norm_num) hY_pos.le]; linarith
    have hsq_le : √Y ≤ Y := by rw [Real.sqrt_le_left hY_pos.le]; nlinarith
    have hm := (abs_le.1 (mertens_second_Ioc hsq_ge2 hsq_le)).2
    have hlog_ratio : log (log Y / log (√Y)) = log 2 := by
      rw [Real.log_sqrt hY_pos.le]; have hl : 0 < log Y := Real.log_pos (by linarith)
      rw [show log Y / (log Y / 2) = 2 by field_simp [hl.ne']]
    have herr_le : 32 / log (√Y) ≤ 2 := by
      have hlogY : (64 : ℝ) ≤ log Y := by
        have h1 := Real.log_le_log (Real.exp_pos 64) ((le_max_right _ _).trans hY)
        rwa [Real.log_exp] at h1
      rw [Real.log_sqrt hY_pos.le, div_le_iff₀ (by positivity)]; linarith
    have hl2 : log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    calc ∑ p ∈ P_main, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p : ℕ => √Y < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ log (log Y / log (√Y)) + 32 / log (√Y) := by linarith
      _ ≤ 3 := by rw [hlog_ratio]; linarith
  have hcard_P : (P_main.card : ℝ) ≤ Y ^ (1 - δ) := by
    have hsub : P_main ⊆ Ioc 0 ⌊Y ^ (1 - δ)⌋₊ := fun p hp =>
      mem_Ioc.2 ⟨(Nat.mem_primesLE.1 (mem_filter.1 hp).1).2.pos, (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1⟩
    calc (P_main.card : ℝ) ≤ (⌊Y ^ (1 - δ)⌋₊ : ℝ) := by
          have := Finset.card_le_card hsub; rw [Nat.card_Ioc, Nat.sub_zero] at this; exact_mod_cast this
      _ ≤ Y ^ (1 - δ) := Nat.floor_le (by positivity)
  have hterm : ∀ p ∈ P_main,
      |z p * ((((Ioc A B).filter (fun m => p ∣ m)).card : ℝ) / (θ₂ * x)) - z p / (p : ℝ)| ≤
      L * (θ₂ / (p : ℝ) + 3 / (θ₂ * x)) := by
    intro p hp
    have hp_prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    have hcnt := card_dvd_Ioc_sub_le hAB hp_prime.one_le
    set cnt : ℝ := (((Ioc A B).filter (fun m => p ∣ m)).card : ℝ)
    have hrew : z p * (cnt / (θ₂ * x)) - z p / (p : ℝ) =
        z p * ((cnt - ((B - A : ℕ) : ℝ) / (p : ℝ)) / (θ₂ * x) +
               (((B - A : ℕ) : ℝ) - θ₂ * x) / (θ₂ * x * (p : ℝ))) := by
      field_simp [hθ₂_pos.ne', hx_pos.ne', hp_pos.ne']; ring
    rw [hrew, abs_mul]
    have h1 : |(cnt - ((B - A : ℕ) : ℝ) / (p : ℝ)) / (θ₂ * x)| ≤ 1 / (θ₂ * x) := by
      rw [abs_div, abs_of_pos (mul_pos hθ₂_pos hx_pos)]
      exact div_le_div_of_nonneg_right hcnt (mul_pos hθ₂_pos hx_pos).le
    have h2 : |(((B - A : ℕ) : ℝ) - θ₂ * x) / (θ₂ * x * (p : ℝ))| ≤ θ₂ / (p : ℝ) + 2 / (θ₂ * x) := by
      rw [abs_div, abs_of_pos (mul_pos (mul_pos hθ₂_pos hx_pos) hp_pos)]
      calc |((B - A : ℕ) : ℝ) - θ₂ * x| / (θ₂ * x * (p : ℝ))
          ≤ (θ₂ ^ 2 * x + 2) / (θ₂ * x * (p : ℝ)) := div_le_div_of_nonneg_right hBA_diff (by positivity)
        _ = θ₂ / (p : ℝ) + 2 / (θ₂ * x * (p : ℝ)) := by field_simp [hθ₂_pos.ne', hx_pos.ne', hp_pos.ne']
        _ ≤ θ₂ / (p : ℝ) + 2 / (θ₂ * x) := by
            refine add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (mul_pos hθ₂_pos hx_pos) ?_)
            exact le_mul_of_one_le_right (mul_pos hθ₂_pos hx_pos).le (by exact_mod_cast hp_prime.one_le)
    have hbr : |(cnt - ((B - A : ℕ) : ℝ) / (p : ℝ)) / (θ₂ * x) +
        (((B - A : ℕ) : ℝ) - θ₂ * x) / (θ₂ * x * (p : ℝ))| ≤ θ₂ / (p : ℝ) + 3 / (θ₂ * x) := by
      linarith [(abs_add_le _ _).trans (add_le_add h1 h2), show 1 / (θ₂ * x) + 2 / (θ₂ * x) = 3 / (θ₂ * x) by ring]
    exact mul_le_mul (hz p hp_prime) hbr (abs_nonneg _) hL.le
  have hP_div : Y ^ (1 - δ) * (3 / (θ₂ * x)) ≤ 6 * θ₂ := by
    have hx_ge : Y / 2 ≤ x := by linarith
    have h1 : 3 / (θ₂ * x) ≤ 6 / (θ₂ * Y) := by
      rw [div_le_div_iff₀ (mul_pos hθ₂_pos hx_pos) (mul_pos hθ₂_pos hY_pos)]
      nlinarith [hθ₂_pos]
    have h2 : Y ^ (1 - δ) * (6 / (θ₂ * Y)) = 6 * Y ^ (-7 * δ / 8) := by
      dsimp [θ₂]
      rw [show Y ^ (1 - δ) * (6 / (Y ^ (-δ / 8) * Y)) = 6 * (Y ^ (1 - δ) / (Y ^ (-δ / 8) * Y ^ (1 : ℝ))) by
        rw [Real.rpow_one]; ring]
      congr 1; rw [← Real.rpow_add hY_pos, ← Real.rpow_sub hY_pos]; congr 1; ring
    have h3 : Y ^ (-7 * δ / 8) ≤ θ₂ := by
      dsimp [θ₂]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc Y ^ (1 - δ) * (3 / (θ₂ * x))
        ≤ Y ^ (1 - δ) * (6 / (θ₂ * Y)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 6 * Y ^ (-7 * δ / 8) := h2
      _ ≤ 6 * θ₂ := mul_le_mul_of_nonneg_left h3 (by norm_num)
  calc |∑ p ∈ P_main, (z p * ((((Ioc A B).filter (fun m => p ∣ m)).card : ℝ) / (θ₂ * x)) - z p / (p : ℝ))|
      ≤ ∑ p ∈ P_main, |z p * ((((Ioc A B).filter (fun m => p ∣ m)).card : ℝ) / (θ₂ * x)) - z p / (p : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P_main, (L * (θ₂ / (p : ℝ) + 3 / (θ₂ * x))) := Finset.sum_le_sum hterm
    _ = L * θ₂ * (∑ p ∈ P_main, (1 : ℝ) / (p : ℝ)) + L * ((P_main.card : ℝ) * (3 / (θ₂ * x))) := by
        have hrew : ∀ p ∈ P_main, L * (θ₂ / (p : ℝ) + 3 / (θ₂ * x)) = L * θ₂ * ((1 : ℝ) / (p : ℝ)) + L * (3 / (θ₂ * x)) :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ L * θ₂ * 3 + L * (Y ^ (1 - δ) * (3 / (θ₂ * x))) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_inv_P (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_P (by positivity)) hL.le)
    _ ≤ L * θ₂ * 3 + L * (6 * θ₂) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hP_div hL.le)
    _ ≤ 20 * L * Y ^ (-δ / 8) := by dsimp [θ₂]; nlinarith [mul_pos hL hθ₂_pos]

set_option maxHeartbeats 2400000 in
/-- **`P_main` Short-Interval `L²` Bound**:
Combines `main_slice_window_compare`, `main_long_scale_compare`, `short_interval_parseval_bound`,
`dirichlet_mvt_continuous`, and `mr_medium_t_bound`! -/
theorem short_interval_P_main {L δ ε : ℝ} (hL : 0 < L) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 16) (hε : 0 < ε) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      ∃ Y₀ : ℝ, max 10000 (16 * (H : ℝ)) ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
        ∀ z : ℕ → ℝ, (∀ p : ℕ, p.Prime → |z p| ≤ L) →
          let P_main : Finset ℕ := (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p : ℕ => 4 * √Y < (p : ℝ))
          let z_main : ℕ → ℝ := fun n => ∑ p ∈ P_main, if p ∣ n then z p else 0
          let μ_main : ℝ := ∑ p ∈ P_main, z p / (p : ℝ)
          (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_main n - μ_main) ^ 2 ≤ ε := by
  -- Step 1: Choose `ρ(L, ε)` and `K = ⌈1 / ρ⌉₊`!
  set ρ : ℝ := min (1 / 16) (√(ε / (10 ^ 6 * L ^ 2)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hρ_le16 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρ_sq : 10 ^ 6 * ρ ^ 2 * L ^ 2 ≤ ε := by
    have h1 : ρ ≤ √(ε / (10 ^ 6 * L ^ 2)) := min_le_right _ _
    have h2 := pow_le_pow_left₀ hρ_pos.le h1 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at h2
    linarith
  set K : ℕ := ⌈1 / ρ⌉₊
  have hK1 : 1 ≤ K := Nat.ceil_pos.2 (by positivity)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  -- Step 2: Obtain `(H₀_mr, Y₀_mr)` from `mr_medium_t_bound` with `ε_mr = ε / (1000 * K)`!
  obtain ⟨H₀_mr, hH₀mr16, hMR⟩ := mr_medium_t_bound hL hδ_pos hδ_le (show 0 < ε / (1000 * (K : ℝ)) by positivity)
  set H₀ : ℕ := max H₀_mr (max 100 (max (⌈10 ^ 9 * (K : ℝ) * L ^ 2 / ε⌉₊ + 1) (⌈10 ^ 6 * L ^ 2 / ε⌉₊ + 1)))
  refine ⟨H₀, hH₀mr16.trans (le_max_left _ _), ?_⟩
  intro H hH
  have hH_mr : H₀_mr ≤ H := (le_max_left _ _).trans hH
  have hH100 : 100 ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hH_tail : 10 ^ 9 * (K : ℝ) * L ^ 2 / ε ≤ (H : ℝ) := by
    have h1 : ⌈10 ^ 9 * (K : ℝ) * L ^ 2 / ε⌉₊ ≤ H := by
      have := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hH; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hH_win : 10 ^ 6 * L ^ 2 / ε ≤ (H : ℝ) := by
    have h1 : ⌈10 ^ 6 * L ^ 2 / ε⌉₊ ≤ H := by
      have := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hH; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨Y₀_mr, hY₀mr_ge, hMR_Y⟩ := hMR H hH_mr
  set Y_θ : ℝ := max ((4 : ℝ) ^ (8 / δ)) ((H : ℝ) ^ (2 : ℕ))
  set Y_sm : ℝ := (10 ^ 10 * (K : ℝ) * L ^ 2 / ε + 2) ^ (8 / δ)
  set Y₀ : ℝ := max (max Y₀_mr (max 10000 (Real.exp 64))) (max (16 * (H : ℝ) / ρ) (max Y_θ Y_sm))
  refine ⟨Y₀, ?_, ?_⟩
  · exact max_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      ((le_max_right _ _).trans (hY₀mr_ge.trans ((le_max_left _ _).trans (le_max_left _ _))))
  intro Y hY z hz P_main z_main μ_main
  have hY_mr : Y₀_mr ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hY10000 : (10000 : ℝ) ≤ Y := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hY
  have hY_exp64 : Real.exp 64 ≤ Y := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hY
  have hHYρ : 16 * (H : ℝ) / ρ ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY_θ : Y_θ ≤ Y := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY
  have hY_sm : Y_sm ≤ Y := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY
  have hY_pos : 0 < Y := by linarith
  -- Setup `c`, `N`, `θ₂`, `T₀`, `T₁`, `D`!
  set N : ℕ := ⌊4 * Y⌋₊
  let c : ℕ → ℂ := fun m => if m ∈ Ioc ⌊Y / 2⌋₊ N then (z_main m : ℂ) else 0
  set θ₂ : ℝ := Y ^ (-δ / 8)
  set T₀ : ℝ := Y ^ (δ / 16)
  set T₁ : ℝ := Y / √(H : ℝ)
  have hθ₂_pos : 0 < θ₂ := by dsimp [θ₂]; positivity
  have hθ₂_le4 : θ₂ ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ^ (8 / δ) ≤ Y := (le_max_left _ _).trans hY_θ
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ δ / 8)
    rw [← Real.rpow_mul (by norm_num), show (8 / δ) * (δ / 8) = 1 by field_simp [hδ_pos.ne'], Real.rpow_one] at h2
    dsimp [θ₂]; rw [show -δ / 8 = -(δ / 8) by ring, Real.rpow_neg hY_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hθ₂_small : θ₂ ≤ ε / (10 ^ 10 * (K : ℝ) * L ^ 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hY_sm (by positivity : 0 ≤ δ / 8)
    dsimp [Y_sm] at h1
    rw [← Real.rpow_mul (by positivity), show (8 / δ) * (δ / 8) = 1 by field_simp [hδ_pos.ne'], Real.rpow_one] at h1
    dsimp [θ₂]; rw [show -δ / 8 = -(δ / 8) by ring, Real.rpow_neg hY_pos.le, ← one_div,
      one_div_le (by positivity) (by positivity), one_div_div]; linarith
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; positivity
  have hT₀_le_T₁ : T₀ ≤ T₁ := by
    have hH2 : (H : ℝ) ^ (2 : ℕ) ≤ Y := (le_max_right _ _).trans hY_θ
    have hsqH : √(H : ℝ) ≤ Y ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hH2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le] at h1
      rw [Real.sqrt_eq_rpow]
      have : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2 := by norm_num
      rwa [this] at h1
    dsimp [T₀, T₁]; rw [le_div_iff₀ (Real.sqrt_pos.2 hH_pos)]
    calc Y ^ (δ / 16) * √(H : ℝ) ≤ Y ^ (δ / 16) * Y ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hsqH (by positivity)
      _ = Y ^ (δ / 16 + 1 / 4) := (Real.rpow_add hY_pos _ _).symm
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = Y := Real.rpow_one Y
  -- Pointwise bound `|z_main m| ≤ L` for `m ∈ Ioc ⌊Y / 2⌋₊ N` and `∑ n ∈ Ioc 0 N, ‖c n‖^2 / n^2 ≤ 16 L^2 / Y`!
  have hz_main_le : ∀ m ∈ Ioc ⌊Y / 2⌋₊ N, |z_main m| ≤ L := by
    intro m hm
    have hm_pos : 0 < m := by have := (mem_Ioc.1 hm).1; omega
    have hm_hi : (m : ℝ) ≤ 16 * Y :=
      ((by exact_mod_cast (mem_Ioc.1 hm).2 : (m : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by positivity))).trans (by linarith)
    have hcard := card_large_prime_divisors_le_one (P_main := P_main) (by linarith : 1 ≤ Y)
      (fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2) (fun p hp => (mem_filter.1 hp).2) hm_pos hm_hi
    dsimp [z_main]; rw [← Finset.sum_filter]
    calc |∑ p ∈ P_main.filter (fun p => p ∣ m), z p|
        ≤ ∑ p ∈ P_main.filter (fun p => p ∣ m), |z p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_main.filter (fun p => p ∣ m), L :=
          Finset.sum_le_sum fun p hp => hz p (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hp).1).1).2
      _ = ((P_main.filter (fun p => p ∣ m)).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL.le
      _ = L := one_mul L
  have hsum_c_sq : ∑ m ∈ Ioc 0 N, ‖c m‖ ^ 2 / (m : ℝ) ^ 2 ≤ 16 * L ^ 2 / Y := by
    have hsub : Ioc ⌊Y / 2⌋₊ N ⊆ Ioc 0 N := fun m hm => mem_Ioc.2 ⟨by have := (mem_Ioc.1 hm).1; omega, (mem_Ioc.1 hm).2⟩
    rw [← Finset.sum_subset hsub (fun m _ hm2 => by dsimp [c]; simp [hm2])]
    calc ∑ m ∈ Ioc ⌊Y / 2⌋₊ N, ‖c m‖ ^ 2 / (m : ℝ) ^ 2
        ≤ ∑ _m ∈ Ioc ⌊Y / 2⌋₊ N, (L ^ 2 / (Y / 2) ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_gt : Y / 2 < (m : ℝ) := (Nat.floor_lt (by positivity)).1 (mem_Ioc.1 hm).1
          have hcm : ‖c m‖ ≤ L := by
            dsimp [c]; simp only [hm, ite_true, Complex.norm_real, Real.norm_eq_abs]; exact hz_main_le m hm
          exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hcm 2)
            (by positivity) (pow_le_pow_left₀ (by positivity) hm_gt.le 2)
      _ = ((N - ⌊Y / 2⌋₊ : ℕ) : ℝ) * (L ^ 2 / (Y / 2) ^ 2) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (4 * Y) * (L ^ 2 / (Y / 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact ((by exact_mod_cast Nat.sub_le N ⌊Y / 2⌋₊ : ((N - ⌊Y / 2⌋₊ : ℕ) : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by positivity)))
      _ = 16 * L ^ 2 / Y := by field_simp [hY_pos.ne']; ring
  -- Bound the small-`t` integral `∫_{-T₀}^{T₀} ‖D_c t‖² ≤ 3200 L²` and medium-`t` integral `∫_{E₂} ‖D_c t‖² ≤ ε / (1000 K)`!
  let D_c : ℝ → ℂ := fun t => ∑ m ∈ Ioc 0 N, c m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  have hDc_eq_D : ∀ t : ℝ, D_c t = ∑ m ∈ Ioc ⌊Y / 2⌋₊ N, (z_main m : ℂ) * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
    intro t
    have hsub : Ioc ⌊Y / 2⌋₊ N ⊆ Ioc 0 N := fun m hm => mem_Ioc.2 ⟨by have := (mem_Ioc.1 hm).1; omega, (mem_Ioc.1 hm).2⟩
    dsimp [D_c]; rw [← Finset.sum_subset hsub (fun m _ hm2 => by dsimp [c]; simp [hm2])]
    refine Finset.sum_congr rfl fun m hm => by dsimp [c]; simp [hm]
  have hsmall_t_int : ∫ t in Set.Icc (-T₀) T₀, ‖D_c t‖ ^ 2 ≤ 3200 * L ^ 2 := by
    let a : ℕ → ℂ := fun m => if m = 0 then 0 else c m / (m : ℂ)
    have hDc_eq_a : ∀ t : ℝ, D_c t = ∑ m ∈ Ioc 0 N, a m * ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
      intro t; dsimp [D_c]; refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : 0 < m := (mem_Ioc.1 hm).1
      have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have hsplit : ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) = ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (m : ℂ) := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hm_posR.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hm_posR.ne'),
          show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-(Complex.I * (t : ℂ))) by ring,
          mul_add, Complex.exp_add, ← Complex.ofReal_log hm_posR.le,
          show ((log (m : ℝ) : ℂ)) * (-(1 : ℂ)) = ((-log (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hm_posR]
        simp [div_eq_mul_inv, mul_comm]
      dsimp [a]; simp only [hm_pos.ne', ite_false]; rw [hsplit]; ring
    have ha_sq : ∑ m ∈ Ioc 0 N, ‖a m‖ ^ 2 = ∑ m ∈ Ioc 0 N, ‖c m‖ ^ 2 / (m : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun m hm => by
        dsimp [a]; simp only [(mem_Ioc.1 hm).1.ne', ite_false, norm_div, Complex.norm_natCast, div_pow]
    simp_rw [hDc_eq_a]
    have hmvt := dirichlet_mvt_continuous a N hT₀_pos
    rw [ha_sq] at hmvt
    have hT0_leY : T₀ ≤ Y := by
      dsimp [T₀]; exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one Y)
    have hN_le : (N : ℝ) ≤ 4 * Y := Nat.floor_le (by positivity)
    calc ∫ t in Set.Icc (-T₀) T₀, ‖∑ m ∈ Ioc 0 N, a m * ((m : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2
        ≤ 40 * (T₀ + (N : ℝ)) * ∑ m ∈ Ioc 0 N, ‖c m‖ ^ 2 / (m : ℝ) ^ 2 := hmvt
      _ ≤ (40 * (5 * Y)) * (16 * L ^ 2 / Y) :=
          mul_le_mul (by linarith) hsum_c_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 3200 * L ^ 2 := by field_simp [hY_pos.ne']; ring
  have hmed_t_int : ∫ t in (Set.Icc (-T₁) T₁) \ (Set.Icc (-T₀) T₀), ‖D_c t‖ ^ 2 ≤ ε / (1000 * (K : ℝ)) := by
    have hmr := hMR_Y Y hY_mr z hz
    have hcongr : ∀ t : ℝ, ‖D_c t‖ ^ 2 =
        ‖∑ m ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊, (∑ p ∈ P_main, if p ∣ m then (z p : ℂ) else 0) *
          ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ^ 2 := fun t => by
      rw [hDc_eq_D t]; congr 2; refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; dsimp [z_main]; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    simp_rw [hcongr]; exact hmr
  -- Step 3: For each slice `k ∈ range K`, bound `∑ n ∈ S_k, (A_H(z_main; n) - μ_main)^2`!
  let S_slice : ℕ → Finset ℕ := fun k =>
    (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => Y + (k : ℝ) * ρ * Y < (n : ℝ) ∧ (n : ℝ) ≤ Y + ((k + 1 : ℕ) : ℝ) * ρ * Y)
  have hslice_bd : ∀ k ∈ range K,
      (1 / Y) * ∑ n ∈ S_slice k, (backwardWindowAverage H z_main n - μ_main) ^ 2 ≤
        ε / (4 * (K : ℝ)) + ((S_slice k).card : ℝ) / Y * (18 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) := by
    intro k hk
    have hk_lt : k < K := mem_range.1 hk
    set Y' : ℝ := Y + (k : ℝ) * ρ * Y
    have hY'_lo : Y ≤ Y' := by dsimp [Y']; linarith [show 0 ≤ (k : ℝ) * ρ * Y by positivity]
    have hY'_hi : Y' ≤ 2 * Y := by
      have hk1 : (k : ℝ) ≤ 1 / ρ := by
        have h1 : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk_lt
        have h2 : (K : ℝ) < 1 / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hk1 hρ_pos.le
      rw [one_div_mul_cancel hρ_pos.ne'] at hmul
      dsimp [Y']; nlinarith
    set θ₁ : ℝ := (H : ℝ) / Y'
    have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; positivity
    have hθ₁_le_θ₂ : θ₁ ≤ θ₂ := by
      have hH2 : (H : ℝ) ^ (2 : ℕ) ≤ Y := (le_max_right _ _).trans hY_θ
      have hH_le_sqY : (H : ℝ) ≤ Y ^ ((1 : ℝ) / 2) := by
        have h1 := Real.rpow_le_rpow (by positivity) hH2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le] at h1
        have : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
        rwa [this, Real.rpow_one] at h1
      dsimp [θ₁, θ₂]
      calc (H : ℝ) / Y' ≤ (H : ℝ) / Y := div_le_div_of_nonneg_left hH_pos.le hY_pos hY'_lo
        _ ≤ Y ^ ((1 : ℝ) / 2) / Y := div_le_div_of_nonneg_right hH_le_sqY hY_pos.le
        _ = Y ^ (-(1 : ℝ) / 2) := by nth_rw 2 [← Real.rpow_one Y]; rw [← Real.rpow_sub hY_pos]; norm_num
        _ ≤ Y ^ (-δ / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    -- Apply `short_interval_parseval_bound` to `(c, N, θ₁, θ₂, T₀, T₁)`!
    have hparseval := short_interval_parseval_bound c N hθ₁_pos hθ₁_le_θ₂ hθ₂_le4 hT₀_pos hT₀_le_T₁
    let f_win : ℝ → ℝ → ℂ := fun θ v =>
      (1 / ((θ : ℂ) * ((Real.exp v : ℝ) : ℂ))) *
        ∑ m ∈ (Ioc 0 N).filter (fun m : ℕ => Real.exp v < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp (v + θ)), c m
    have hparseval_bd : ∫ v : ℝ, ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 ≤ ε / (100 * (K : ℝ)) := by
      have hb1 : 20 * θ₂ ^ 2 * (1 + T₀) ^ 2 * (∫ t in Set.Icc (-T₀) T₀, ‖D_c t‖ ^ 2) ≤ ε / (1000 * (K : ℝ)) := by
        have h1T₀ : (1 + T₀) ^ 2 ≤ 4 * T₀ ^ 2 := by
          have hT01 : 1 ≤ T₀ := Real.one_le_rpow (by linarith) (by positivity)
          nlinarith
        have hθT : θ₂ ^ 2 * T₀ ^ 2 = θ₂ := by
          dsimp [θ₂, T₀]; rw [← Real.rpow_natCast (Y ^ (-δ / 8)) 2, ← Real.rpow_natCast (Y ^ (δ / 16)) 2,
            ← Real.rpow_mul hY_pos.le, ← Real.rpow_mul hY_pos.le, ← Real.rpow_add hY_pos]
          congr 1; push_cast; ring
        have hpre : 20 * θ₂ ^ 2 * (1 + T₀) ^ 2 ≤ 80 * θ₂ := by
          have := mul_le_mul_of_nonneg_left h1T₀ (by positivity : 0 ≤ 20 * θ₂ ^ 2)
          linarith [show 20 * θ₂ ^ 2 * (4 * T₀ ^ 2) = 80 * (θ₂ ^ 2 * T₀ ^ 2) by ring, hθT]
        calc 20 * θ₂ ^ 2 * (1 + T₀) ^ 2 * (∫ t in Set.Icc (-T₀) T₀, ‖D_c t‖ ^ 2)
            ≤ (80 * θ₂) * (3200 * L ^ 2) :=
              mul_le_mul hpre hsmall_t_int (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) (by positivity)
          _ = 256000 * L ^ 2 * θ₂ := by ring
          _ ≤ 256000 * L ^ 2 * (ε / (10 ^ 10 * (K : ℝ) * L ^ 2)) := mul_le_mul_of_nonneg_left hθ₂_small (by positivity)
          _ = (256000 / 10 ^ 10) * (ε / (K : ℝ)) := by field_simp [hL.ne', hK_pos.ne']
          _ ≤ ε / (1000 * (K : ℝ)) := by
              have hpos : 0 ≤ ε / (K : ℝ) := by positivity
              linarith only [hpos, show ε / (1000 * (K : ℝ)) = (1 / 1000) * (ε / (K : ℝ)) by ring]
      have hb2 : 4 * (∫ t in (Set.Icc (-T₁) T₁) \ (Set.Icc (-T₀) T₀), ‖D_c t‖ ^ 2) ≤ 4 * (ε / (1000 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left hmed_t_int (by norm_num)
      have hb3 : 4000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ m ∈ Ioc 0 N, ‖c m‖ ^ 2 / (m : ℝ) ^ 2 ≤
          ε / (500 * (K : ℝ)) := by
        have hθ1_ge : (H : ℝ) / (2 * Y) ≤ θ₁ := div_le_div_of_nonneg_left hH_pos.le (by positivity) hY'_hi
        have hN_div : 1 + (N : ℝ) / T₁ ≤ 5 * √(H : ℝ) := by
          have hN4 : (N : ℝ) ≤ 4 * Y := Nat.floor_le (by positivity)
          have h1 : (N : ℝ) / T₁ ≤ 4 * √(H : ℝ) := by
            dsimp [T₁]; rw [div_div_eq_mul_div, div_le_iff₀ hY_pos]
            nlinarith [Real.sqrt_nonneg (H : ℝ)]
          have hsq1 : (1 : ℝ) ≤ √(H : ℝ) := by
            rw [Real.le_sqrt (by norm_num) hH_pos.le]; exact_mod_cast (by omega : 1 ≤ H)
          linarith
        have hden_ge : ((H : ℝ) / (2 * Y)) ^ 2 * (Y / √(H : ℝ)) ≤ θ₁ ^ 2 * T₁ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hθ1_ge 2) hT₁_pos.le
        have hfac : 4000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) ≤ 80000 * Y / (H : ℝ) := by
          have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4000) (by positivity) hden_ge
          have h2 := mul_le_mul h1 hN_div (by positivity) (by positivity)
          have heq : 4000 / (((H : ℝ) / (2 * Y)) ^ 2 * (Y / √(H : ℝ))) * (5 * √(H : ℝ)) = 80000 * Y / (H : ℝ) := by
            have hsqH : √(H : ℝ) * √(H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
            field_simp [hH_pos.ne', hY_pos.ne', (Real.sqrt_pos.2 hH_pos).ne']
            nlinarith [hsqH]
          linarith
        have hH_inv : 1 / (H : ℝ) ≤ ε / (10 ^ 9 * (K : ℝ) * L ^ 2) := by
          rw [one_div_le hH_pos (by positivity), one_div_div]; exact hH_tail
        calc 4000 / (θ₁ ^ 2 * T₁) * (1 + (N : ℝ) / T₁) * ∑ m ∈ Ioc 0 N, ‖c m‖ ^ 2 / (m : ℝ) ^ 2
            ≤ (80000 * Y / (H : ℝ)) * (16 * L ^ 2 / Y) :=
              mul_le_mul hfac hsum_c_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 1280000 * L ^ 2 * (1 / (H : ℝ)) := by field_simp [hY_pos.ne', hH_pos.ne']; ring
          _ ≤ 1280000 * L ^ 2 * (ε / (10 ^ 9 * (K : ℝ) * L ^ 2)) := mul_le_mul_of_nonneg_left hH_inv (by positivity)
          _ = (1280000 / 10 ^ 9) * (ε / (K : ℝ)) := by field_simp [hL.ne', hK_pos.ne']
          _ ≤ ε / (500 * (K : ℝ)) := by
              have hpos : 0 ≤ ε / (K : ℝ) := by positivity
              linarith only [hpos, show ε / (500 * (K : ℝ)) = (1 / 500) * (ε / (K : ℝ)) by ring]
      -- Combine `hb1, hb2, hb3` via `hparseval`!
      have hDc_parseval : ∀ t : ℝ, (∑ n ∈ Ioc 0 N, c n / (n : ℂ) ^ (1 + Complex.I * (t : ℂ))) = D_c t := by
        intro t; refine Finset.sum_congr rfl fun n _ => ?_
        rw [div_eq_mul_inv, ← Complex.cpow_neg, show -(1 + Complex.I * (t : ℂ)) = -(1 : ℂ) - Complex.I * (t : ℂ) by ring]
      have hfw_eq : ∀ θ v : ℝ,
          ((1 / θ * Real.exp (-v) : ℝ) : ℂ) *
            (∑ n ∈ Ioc 0 N, if Real.exp v < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (v + θ) then c n else 0) =
          f_win θ v := fun θ v => by
        dsimp [f_win]; rw [← Finset.sum_filter, Real.exp_neg]; push_cast; ring
      simp_rw [hDc_parseval, hfw_eq] at hparseval
      have hcomb : ε / (1000 * (K : ℝ)) + 4 * (ε / (1000 * (K : ℝ))) + ε / (500 * (K : ℝ)) ≤ ε / (100 * (K : ℝ)) := by
        have hpos : 0 ≤ ε / (K : ℝ) := by positivity
        linarith only [hpos, show ε / (1000 * (K : ℝ)) = (1 / 1000) * (ε / (K : ℝ)) by ring,
          show ε / (500 * (K : ℝ)) = (1 / 500) * (ε / (K : ℝ)) by ring,
          show ε / (100 * (K : ℝ)) = (1 / 100) * (ε / (K : ℝ)) by ring]
      exact hparseval.trans ((add_le_add (add_le_add hb1 hb2) hb3).trans hcomb)
    -- Integrate over the pairwise disjoint intervals `I_n := Set.Ico (log (n - H)) (log (n - H + 1))` for `n ∈ S_slice k`!
    let I_n : ℕ → Set ℝ := fun n => Set.Ico (log ((n - H : ℕ) : ℝ)) (log ((n - H + 1 : ℕ) : ℝ))
    have hn_ge_H : ∀ n ∈ S_slice k, H ≤ n := fun n hn => by
      have h1 : Y < (n : ℝ) := (Nat.floor_lt hY_pos.le).1 (mem_Ioc.1 (mem_filter.1 hn).1).1
      have h2 : (H : ℝ) ≤ Y := by
        have : 16 * (H : ℝ) ≤ Y * ρ := (div_le_iff₀ hρ_pos).1 hHYρ
        nlinarith only [this, hY_pos, hρ_le16, hH_pos]
      exact_mod_cast (by linarith only [h1, h2] : (H : ℝ) ≤ (n : ℝ))
    have hIn_vol : ∀ n ∈ S_slice k, 1 / (3 * Y) ≤ (volume (I_n n)).toReal := by
      intro n hn
      have hnH := hn_ge_H n hn
      have hn_le2Y : (n : ℝ) ≤ 2 * Y :=
        (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hn).1).2 : (n : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hnH_pos : (0 : ℝ) < ((n - H : ℕ) : ℝ) := by
        have h1 : Y < (n : ℝ) := (Nat.floor_lt hY_pos.le).1 (mem_Ioc.1 (mem_filter.1 hn).1).1
        have h2 : (H : ℝ) ≤ Y / 4 := by have := (div_le_iff₀ hρ_pos).1 hHYρ; nlinarith
        rw [Nat.cast_sub hnH]; linarith
      have hle : log ((n - H : ℕ) : ℝ) ≤ log ((n - H + 1 : ℕ) : ℝ) :=
        Real.log_le_log hnH_pos (by exact_mod_cast Nat.le_succ _)
      dsimp [I_n]; rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]
      have hlog_lb : 1 / ((n - H + 1 : ℕ) : ℝ) ≤ log ((n - H + 1 : ℕ) : ℝ) - log ((n - H : ℕ) : ℝ) := by
        rw [← Real.log_div (by positivity) hnH_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (x := ((n - H + 1 : ℕ) : ℝ) / ((n - H : ℕ) : ℝ)) (by positivity)
        rw [inv_div] at h1
        have heq : 1 - ((n - H : ℕ) : ℝ) / ((n - H + 1 : ℕ) : ℝ) = 1 / ((n - H + 1 : ℕ) : ℝ) := by
          have hne : ((n - H + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hne, one_mul, Nat.cast_add, Nat.cast_one, add_comm]
        linarith
      have hden_le : ((n - H + 1 : ℕ) : ℝ) ≤ 3 * Y := by
        rw [Nat.cast_add, Nat.cast_sub hnH, Nat.cast_one]; linarith
      exact (one_div_le_one_div_of_le (by positivity) hden_le).trans hlog_lb
    have hIn_disj : ((S_slice k : Finset ℕ) : Set ℕ).PairwiseDisjoint I_n := by
      intro n₁ hn₁ n₂ hn₂ hne
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro v hv1 hv2
      have h1 := hn_ge_H n₁ (Finset.mem_coe.1 hn₁)
      have h2 := hn_ge_H n₂ (Finset.mem_coe.1 hn₂)
      have hpos1 : (0 : ℝ) < ((n₁ - H : ℕ) : ℝ) := by
        have := (Nat.floor_lt hY_pos.le).1 (mem_Ioc.1 (mem_filter.1 (Finset.mem_coe.1 hn₁)).1).1
        have : (H : ℝ) ≤ Y / 4 := by have := (div_le_iff₀ hρ_pos).1 hHYρ; nlinarith
        rw [Nat.cast_sub h1]; linarith
      have hpos2 : (0 : ℝ) < ((n₂ - H : ℕ) : ℝ) := by
        have := (Nat.floor_lt hY_pos.le).1 (mem_Ioc.1 (mem_filter.1 (Finset.mem_coe.1 hn₂)).1).1
        have : (H : ℝ) ≤ Y / 4 := by have := (div_le_iff₀ hρ_pos).1 hHYρ; nlinarith
        rw [Nat.cast_sub h2]; linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : log ((n₁ - H + 1 : ℕ) : ℝ) ≤ log ((n₂ - H : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n₁ - H + 1 ≤ n₂ - H))
        linarith [hv1.2, hv2.1, hstep]
      · have hstep : log ((n₂ - H + 1 : ℕ) : ℝ) ≤ log ((n₁ - H : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n₂ - H + 1 ≤ n₁ - H))
        linarith [hv2.2, hv1.1, hstep]
    have hf_sq_int : Integrable (fun v : ℝ => ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2) :=
      integrable_parseval_diff_sq c N hθ₁_pos hθ₂_pos
    -- For each `n ∈ S_slice k`, integrate the pointwise 3-term triangle inequality over `I_n n`!
    have hper_n : ∀ n ∈ S_slice k,
        (1 / (3 * Y)) * (backwardWindowAverage H z_main n - μ_main) ^ 2 ≤
        3 * (∫ v in I_n n, ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2) +
        (volume (I_n n)).toReal * (3 * (20 * L * θ₂) ^ 2) +
        (volume (I_n n)).toReal * (3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) := by
      intro n hn
      have hnH := hn_ge_H n hn
      have hn_le2Y : (n : ℝ) ≤ 2 * Y :=
        (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hn).1).2 : (n : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hpt_v : ∀ v ∈ I_n n,
          (backwardWindowAverage H z_main n - μ_main) ^ 2 ≤
          3 * ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 + 3 * (20 * L * θ₂) ^ 2 + 3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2 := by
        intro v hv
        have hn_lo' : Y' < (n : ℝ) := (mem_filter.1 hn).2.1
        have hn_hi' : (n : ℝ) ≤ Y' + ρ * Y := by
          have := (mem_filter.1 hn).2.2
          dsimp [Y']; push_cast at this; linarith
        have hw1 := main_slice_window_compare (by omega : 16 ≤ H) hY10000 hY'_lo hY'_hi hρ_pos hρ_le16 hHYρ
          hL hδ_pos hδ_le hz hn_lo' hn_hi' hn_le2Y hv.1 hv.2
        have hv_lo' : log (Y / 2 + 1) ≤ v := by
          have h1 : Y / 2 + 1 ≤ ((n - H : ℕ) : ℝ) := by
            have hgt : Y < (n : ℝ) := (Nat.floor_lt hY_pos.le).1 (mem_Ioc.1 (mem_filter.1 hn).1).1
            have hH4 : (H : ℝ) ≤ Y / 4 := by have := (div_le_iff₀ hρ_pos).1 hHYρ; nlinarith
            rw [Nat.cast_sub hnH]; linarith
          exact (Real.log_le_log (by linarith) h1).trans hv.1
        have hv_hi' : v ≤ log (2 * Y + 1) := by
          have h1 : ((n - H + 1 : ℕ) : ℝ) ≤ 2 * Y + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hnH, Nat.cast_one]; linarith
          exact hv.2.le.trans (Real.log_le_log (by positivity) h1)
        have hw2 := main_long_scale_compare (max_le hY10000 hY_exp64) hL hδ_pos hδ_le hθ₂_le4 hz hv_lo' hv_hi'
        have htri : |backwardWindowAverage H z_main n - μ_main| ≤
            ‖f_win θ₁ v - f_win θ₂ v‖ + (20 * L * θ₂) + (24 * ρ * L + 28 * L / (H : ℝ)) := by
          have hnorm : |backwardWindowAverage H z_main n - μ_main| =
              ‖((backwardWindowAverage H z_main n : ℝ) : ℂ) - (μ_main : ℂ)‖ := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm, show ((backwardWindowAverage H z_main n : ℝ) : ℂ) - (μ_main : ℂ) =
            (((backwardWindowAverage H z_main n : ℝ) : ℂ) - f_win θ₁ v) + (f_win θ₁ v - f_win θ₂ v) + (f_win θ₂ v - (μ_main : ℂ)) by ring]
          have h1 := (norm_add_le
            ((((backwardWindowAverage H z_main n : ℝ) : ℂ) - f_win θ₁ v) + (f_win θ₁ v - f_win θ₂ v))
            (f_win θ₂ v - (μ_main : ℂ))).trans (add_le_add (norm_add_le _ _) le_rfl)
          linarith only [h1, hw1, hw2]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
        rw [sq_abs] at hsq
        set a := ‖f_win θ₁ v - f_win θ₂ v‖
        set b := 20 * L * θ₂
        set d := 24 * ρ * L + 28 * L / (H : ℝ)
        have h3 : (a + b + d) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * d ^ 2 := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - d), sq_nonneg (d - a)]
        exact hsq.trans h3
      have hIn_fin : volume (I_n n) < ⊤ := by dsimp [I_n]; rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      have hc1 : IntegrableOn (fun _ : ℝ => (backwardWindowAverage H z_main n - μ_main) ^ 2) (I_n n) :=
        integrableOn_const hIn_fin.ne
      have hc2 : IntegrableOn (fun _ : ℝ => 3 * (20 * L * θ₂) ^ 2 + 3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) (I_n n) :=
        integrableOn_const hIn_fin.ne
      have hint3 : IntegrableOn (fun v : ℝ => 3 * ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2) (I_n n) :=
        hf_sq_int.integrableOn.const_mul 3
      have hm := setIntegral_mono_on hc1 (hint3.add hc2) measurableSet_Ico fun v hv => by
        dsimp only [Pi.add_apply]; linarith only [hpt_v v hv]
      have hadd_eq : ∫ v in I_n n, (3 * ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 +
          (3 * (20 * L * θ₂) ^ 2 + 3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2)) =
          3 * (∫ v in I_n n, ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2) +
          (volume (I_n n)).toReal * (3 * (20 * L * θ₂) ^ 2 + 3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) := by
        rw [integral_add hint3 hc2, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hm
      rw [Pi.add_def] at hm
      rw [hadd_eq] at hm
      have hvol := hIn_vol n hn
      calc (1 / (3 * Y)) * (backwardWindowAverage H z_main n - μ_main) ^ 2
          ≤ (volume (I_n n)).toReal * (backwardWindowAverage H z_main n - μ_main) ^ 2 :=
            mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
        _ ≤ _ := by linarith only [hm]
    -- Sum `hper_n` over `n ∈ S_slice k`, using disjointness of `I_n n`!
    have hsum_int : ∑ n ∈ S_slice k, ∫ v in I_n n, ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 ≤
        ∫ v : ℝ, ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 := by
      have hdisj_sum : ∀ (s : Finset ℕ), s ⊆ S_slice k →
          ∑ n ∈ s, ∫ v in I_n n, ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 =
          ∫ v in (⋃ n ∈ s, I_n n), ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          have hbiU : (⋃ n ∈ insert a s, I_n n) = I_n a ∪ ⋃ n ∈ s, I_n n := by
            ext v; simp only [Set.mem_iUnion, mem_insert, Set.mem_union, exists_prop]
            exact ⟨fun ⟨n, hn, hv⟩ => hn.elim (fun h => Or.inl (h ▸ hv)) (fun h => Or.inr ⟨n, h, hv⟩),
              fun h => h.elim (fun hv => ⟨a, Or.inl rfl, hv⟩) (fun ⟨n, hn, hv⟩ => ⟨n, Or.inr hn, hv⟩)⟩
          have hdisj : Disjoint (I_n a) (⋃ n ∈ s, I_n n) := by
            rw [Set.disjoint_iUnion₂_right]
            intro n hn
            exact hIn_disj (Finset.mem_coe.2 (hs (mem_insert_self a s)))
              (Finset.mem_coe.2 (hs (mem_insert_of_mem hn))) (fun h => has (h ▸ hn))
          have hs_meas : MeasurableSet (⋃ n ∈ s, I_n n) :=
            MeasurableSet.biUnion s.countable_toSet fun _ _ => measurableSet_Ico
          rw [hbiU, setIntegral_union hdisj hs_meas hf_sq_int.integrableOn hf_sq_int.integrableOn,
            Finset.sum_insert has, ih (fun n hn => hs (mem_insert_of_mem hn))]
      rw [hdisj_sum (S_slice k) (Finset.Subset.refl _)]
      exact setIntegral_le_integral hf_sq_int (ae_of_all _ fun _ => sq_nonneg _)
    have hvol_le : ∀ n ∈ S_slice k, (volume (I_n n)).toReal ≤ 2 / Y := by
      intro n hn
      have hnH := hn_ge_H n hn
      have hnH_ge : Y / 2 ≤ ((n - H : ℕ) : ℝ) := by
        have h1 : Y < (n : ℝ) := (Nat.floor_lt hY_pos.le).1 (mem_Ioc.1 (mem_filter.1 hn).1).1
        have h2 : (H : ℝ) ≤ Y / 4 := by
          have := (div_le_iff₀ hρ_pos).1 hHYρ
          nlinarith only [this, hY_pos, hρ_le16, hH_pos]
        rw [Nat.cast_sub hnH]; linarith only [h1, h2]
      have hle : log ((n - H : ℕ) : ℝ) ≤ log ((n - H + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith only [hnH_ge, hY_pos]) (by exact_mod_cast Nat.le_succ _)
      dsimp [I_n]; rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 hle),
        ← Real.log_div (by positivity) (by linarith only [hnH_ge, hY_pos])]
      have hpos_div : (0 : ℝ) < ((n - H + 1 : ℕ) : ℝ) / ((n - H : ℕ) : ℝ) :=
        div_pos (by positivity) (by linarith only [hnH_ge, hY_pos])
      have h1 := Real.log_le_sub_one_of_pos hpos_div
      have heq : ((n - H + 1 : ℕ) : ℝ) / ((n - H : ℕ) : ℝ) - 1 = 1 / ((n - H : ℕ) : ℝ) := by
        have hne : ((n - H : ℕ) : ℝ) ≠ 0 := by linarith only [hnH_ge, hY_pos]
        rw [Nat.cast_add, Nat.cast_one, add_div, div_self hne]; ring
      have h2 : 1 / ((n - H : ℕ) : ℝ) ≤ 2 / Y := by
        rw [div_le_div_iff₀ (by linarith only [hnH_ge, hY_pos]) hY_pos]; linarith only [hnH_ge]
      linarith only [h1, heq, h2]
    have hvol_sum : ∑ n ∈ S_slice k, (volume (I_n n)).toReal ≤ 4 := by
      have hcard_le : ((S_slice k).card : ℝ) ≤ 2 * Y := by
        have hsub : S_slice k ⊆ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := Finset.filter_subset _ _
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Ioc] at hc
        have h1 : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := by
          rw [Nat.cast_sub (Nat.floor_mono (by linarith))]; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Y), Nat.lt_floor_add_one Y]
        exact (by exact_mod_cast hc : ((S_slice k).card : ℝ) ≤ ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ)).trans h1
      calc ∑ n ∈ S_slice k, (volume (I_n n)).toReal
          ≤ ∑ _n ∈ S_slice k, (2 / Y) := Finset.sum_le_sum hvol_le
        _ = ((S_slice k).card : ℝ) * (2 / Y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Y) * (2 / Y) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 4 := by field_simp [hY_pos.ne']; ring
    have hsum_per := Finset.sum_le_sum hper_n
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_per
    have hmul3 := mul_le_mul_of_nonneg_left hsum_per (by norm_num : (0 : ℝ) ≤ 3)
    have hlhs3 : 3 * ((1 / (3 * Y)) * ∑ n ∈ S_slice k, (backwardWindowAverage H z_main n - μ_main) ^ 2) =
        (1 / Y) * ∑ n ∈ S_slice k, (backwardWindowAverage H z_main n - μ_main) ^ 2 := by ring
    have hvol_3rd : ∑ n ∈ S_slice k, (volume (I_n n)).toReal ≤ ((S_slice k).card : ℝ) * (2 / Y) :=
      (Finset.sum_le_sum hvol_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have ht1 : 9 * ∑ n ∈ S_slice k, ∫ v in I_n n, ‖f_win θ₁ v - f_win θ₂ v‖ ^ 2 ≤ 9 * (ε / (100 * (K : ℝ))) :=
      mul_le_mul_of_nonneg_left (hsum_int.trans hparseval_bd) (by norm_num)
    have ht2 : 3 * (∑ n ∈ S_slice k, (volume (I_n n)).toReal) * (3 * (20 * L * θ₂) ^ 2) ≤ ε / (10 * (K : ℝ)) := by
      have hθ2_sq : θ₂ ^ 2 ≤ θ₂ := by
        have hle1 : θ₂ ≤ 1 := by linarith only [hθ₂_le4]
        nlinarith only [hθ₂_pos, hle1]
      calc 3 * (∑ n ∈ S_slice k, (volume (I_n n)).toReal) * (3 * (20 * L * θ₂) ^ 2)
          ≤ 3 * 4 * (3 * (20 * L * θ₂) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_sum (by norm_num)) (by positivity)
        _ = 14400 * L ^ 2 * θ₂ ^ 2 := by ring
        _ ≤ 14400 * L ^ 2 * θ₂ := mul_le_mul_of_nonneg_left hθ2_sq (by positivity)
        _ ≤ 14400 * L ^ 2 * (ε / (10 ^ 10 * (K : ℝ) * L ^ 2)) := mul_le_mul_of_nonneg_left hθ₂_small (by positivity)
        _ = (14400 / 10 ^ 10) * (ε / (K : ℝ)) := by field_simp [hL.ne', hK_pos.ne']
        _ ≤ ε / (10 * (K : ℝ)) := by
            have hpos : 0 ≤ ε / (K : ℝ) := by positivity
            linarith only [hpos, show ε / (10 * (K : ℝ)) = (1 / 10) * (ε / (K : ℝ)) by ring]
    have ht3 : 3 * (∑ n ∈ S_slice k, (volume (I_n n)).toReal) * (3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) ≤
        ((S_slice k).card : ℝ) / Y * (18 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_3rd (by norm_num : (0 : ℝ) ≤ 3))
        (by positivity : 0 ≤ 3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2)
      linarith only [hm, show 3 * (((S_slice k).card : ℝ) * (2 / Y)) * (3 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) =
        ((S_slice k).card : ℝ) / Y * (18 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) by ring]
    have hcomb12 : 9 * (ε / (100 * (K : ℝ))) + ε / (10 * (K : ℝ)) ≤ ε / (4 * (K : ℝ)) := by
      have hpos : 0 ≤ ε / (K : ℝ) := by positivity
      linarith only [hpos, show 9 * (ε / (100 * (K : ℝ))) = (9 / 100) * (ε / (K : ℝ)) by ring,
        show ε / (10 * (K : ℝ)) = (1 / 10) * (ε / (K : ℝ)) by ring,
        show ε / (4 * (K : ℝ)) = (1 / 4) * (ε / (K : ℝ)) by ring]
    rw [hlhs3] at hmul3
    linarith only [hmul3, ht1, ht2, ht3, hcomb12]
  -- Step 4: Partition `Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ = biUnion_{k ∈ range K} S_slice k` (pairwise disjoint) and sum `hslice_bd`!
  have hS_disj : ((range K : Finset ℕ) : Set ℕ).PairwiseDisjoint S_slice := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n hn1 hn2
    have h1 := (mem_filter.1 hn1).2
    have h2 := (mem_filter.1 hn2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have hm := mul_le_mul_of_nonneg_right hk (mul_nonneg hρ_pos.le hY_pos.le)
      linarith only [hm, h1.2, h2.1, show ((k₁ + 1 : ℕ) : ℝ) * ρ * Y = ((k₁ + 1 : ℕ) : ℝ) * (ρ * Y) by ring,
        show (k₂ : ℝ) * ρ * Y = (k₂ : ℝ) * (ρ * Y) by ring]
    · have hk : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have hm := mul_le_mul_of_nonneg_right hk (mul_nonneg hρ_pos.le hY_pos.le)
      linarith only [hm, h2.2, h1.1, show ((k₂ + 1 : ℕ) : ℝ) * ρ * Y = ((k₂ + 1 : ℕ) : ℝ) * (ρ * Y) by ring,
        show (k₁ : ℝ) * ρ * Y = (k₁ : ℝ) * (ρ * Y) by ring]
  have hS_cover : Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ = (range K).biUnion S_slice := by
    ext n; simp only [Finset.mem_biUnion, mem_range, S_slice, mem_filter]
    constructor
    · intro hn
      have hn_gt : Y < (n : ℝ) := (Nat.floor_lt hY_pos.le).1 (mem_Ioc.1 hn).1
      have hn_le : (n : ℝ) ≤ 2 * Y := (by exact_mod_cast (mem_Ioc.1 hn).2 : (n : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      set k : ℕ := ⌈((n : ℝ) - Y) / (ρ * Y)⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈((n : ℝ) - Y) / (ρ * Y)⌉₊ := Nat.ceil_pos.2 (div_pos (by linarith only [hn_gt]) (by positivity))
      have hk_lt : k < K := by
        have h1 : ((n : ℝ) - Y) / (ρ * Y) ≤ 1 / ρ := by
          rw [div_le_div_iff₀ (by positivity) hρ_pos]; nlinarith only [hn_le, hρ_pos]
        have h2 : ⌈((n : ℝ) - Y) / (ρ * Y)⌉₊ ≤ K := Nat.ceil_mono h1
        dsimp [k]; omega
      have hk_lo : Y + (k : ℝ) * ρ * Y < (n : ℝ) := by
        have h1 : ((k : ℝ)) < ((n : ℝ) - Y) / (ρ * Y) := by
          dsimp [k]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
          linarith only [Nat.ceil_lt_add_one (div_nonneg (by linarith only [hn_gt]) (by positivity) : 0 ≤ ((n : ℝ) - Y) / (ρ * Y))]
        rw [lt_div_iff₀ (by positivity)] at h1; linarith only [h1, show (k : ℝ) * (ρ * Y) = (k : ℝ) * ρ * Y by ring]
      have hk_hi : (n : ℝ) ≤ Y + ((k + 1 : ℕ) : ℝ) * ρ * Y := by
        have h1 : ((n : ℝ) - Y) / (ρ * Y) ≤ ((k + 1 : ℕ) : ℝ) := by
          dsimp [k]; rw [Nat.sub_add_cancel hceil_pos]; exact Nat.le_ceil _
        rw [div_le_iff₀ (by positivity)] at h1; linarith only [h1, show ((k + 1 : ℕ) : ℝ) * (ρ * Y) = ((k + 1 : ℕ) : ℝ) * ρ * Y by ring]
      exact ⟨k, hk_lt, hn, hk_lo, hk_hi⟩
    · rintro ⟨_, _, hn, _, _⟩; exact hn
  have hcard_sum : ∑ k ∈ range K, ((S_slice k).card : ℝ) ≤ 2 * Y := by
    have h1 : (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card = ∑ k ∈ range K, (S_slice k).card := by
      rw [hS_cover, Finset.card_biUnion hS_disj]
    have h2 : ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith only [hY_pos]))]
      linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Y), Nat.lt_floor_add_one Y]
    have h3 : (∑ k ∈ range K, ((S_slice k).card : ℝ)) = ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) := by
      rw [h1, Nat.cast_sum]
    linarith only [h2, h3]
  have hwin_err : 2 * (18 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) ≤ ε / 2 := by
    have hsq2 : (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2 ≤ 2 * (24 * ρ * L) ^ 2 + 2 * (28 * L / (H : ℝ)) ^ 2 := by
      nlinarith only [sq_nonneg (24 * ρ * L - 28 * L / (H : ℝ))]
    have h1 : 72 * (24 * ρ * L) ^ 2 ≤ ε / 4 := by
      have heq : 72 * (24 * ρ * L) ^ 2 = 41472 * (ρ ^ 2 * L ^ 2) := by ring
      have hpos : 0 ≤ ρ ^ 2 * L ^ 2 := by positivity
      linarith only [heq, hpos, hρ_sq, show 10 ^ 6 * ρ ^ 2 * L ^ 2 = 10 ^ 6 * (ρ ^ 2 * L ^ 2) by ring]
    have h2 : 72 * (28 * L / (H : ℝ)) ^ 2 ≤ ε / 4 := by
      have hH_inv : 1 / (H : ℝ) ≤ ε / (10 ^ 6 * L ^ 2) := by
        rw [one_div_le hH_pos (by positivity), one_div_div]; exact hH_win
      have hH_sq : (1 / (H : ℝ)) ^ 2 ≤ 1 / (H : ℝ) := by
        have hle1 : 1 / (H : ℝ) ≤ 1 := (div_le_one hH_pos).2 (by exact_mod_cast (by omega : 1 ≤ H))
        nlinarith only [hle1, show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity]
      calc 72 * (28 * L / (H : ℝ)) ^ 2
          = 56448 * L ^ 2 * (1 / (H : ℝ)) ^ 2 := by ring
        _ ≤ 56448 * L ^ 2 * (1 / (H : ℝ)) := mul_le_mul_of_nonneg_left hH_sq (by positivity)
        _ ≤ 56448 * L ^ 2 * (ε / (10 ^ 6 * L ^ 2)) := mul_le_mul_of_nonneg_left hH_inv (by positivity)
        _ = (56448 / 10 ^ 6) * ε := by field_simp [hL.ne']
        _ ≤ ε / 4 := by linarith
    linarith [hsq2, h1, h2]
  rw [hS_cover, Finset.sum_biUnion hS_disj, Finset.mul_sum]
  calc ∑ k ∈ range K, (1 / Y) * ∑ n ∈ S_slice k, (backwardWindowAverage H z_main n - μ_main) ^ 2
      ≤ ∑ k ∈ range K, (ε / (4 * (K : ℝ)) + ((S_slice k).card : ℝ) / Y * (18 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hslice_bd
    _ = (K : ℝ) * (ε / (4 * (K : ℝ))) +
        ((∑ k ∈ range K, ((S_slice k).card : ℝ)) / Y) * (18 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_div]
    _ ≤ ε / 4 + 2 * (18 * (24 * ρ * L + 28 * L / (H : ℝ)) ^ 2) := by
        have hK_cancel : (K : ℝ) * (ε / (4 * (K : ℝ))) = ε / 4 := by field_simp [hK_pos.ne']
        have hdiv2 : (∑ k ∈ range K, ((S_slice k).card : ℝ)) / Y ≤ 2 := (div_le_iff₀ hY_pos).2 hcard_sum
        rw [hK_cancel]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv2 (by positivity))
    _ ≤ ε := by linarith only [hwin_err, hε]

/-!
## Section 5: Dyadic Assembly and Lemma 2.1 (`lemma_2_1_short_interval_variance`)
-/

set_option maxHeartbeats 600000 in
/-- **Dyadic Short-Interval `L²` Bound for Strongly Additive Functions**:
Combining `short_interval_P_small`, `short_interval_P_med`, `short_interval_P_edge`, and
`short_interval_P_main` via a 4-way partition of `Nat.primesLE ⌊2 * Y⌋₊`. -/
lemma short_interval_dyadic
    {L V ε : ℝ} (hL : 0 < L) (hV : 0 ≤ V) (hε : 0 < ε) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      ∃ Y₀ : ℝ, max 40000 (100 * (H : ℝ)) ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
        ∀ z : ℕ → ℝ, IsStronglyAdditive z →
          (∀ p : ℕ, p.Prime → |z p| ≤ L) →
          primeMoment z (2 * Y) 2 ≤ V →
          (1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
            (backwardWindowAverage H z n - primeCenter z (2 * Y)) ^ 2 ≤ ε := by
  -- Choose `δ` small enough that `4 * (64000 * L^2 * δ) ≤ ε / 8`!
  let δ : ℝ := min (1 / 16) (ε / (10 ^ 7 * L ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_eps : 4 * (64000 * L ^ 2 * δ) ≤ ε / 8 := by
    have hle : δ ≤ ε / (10 ^ 7 * L ^ 2) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * (64000 * L ^ 2))
    have heq : 4 * (64000 * L ^ 2) * (ε / (10 ^ 7 * L ^ 2)) = (256000 / 10 ^ 7) * ε := by
      field_simp [hL.ne']; ring
    linarith only [hmul, heq, hε]
  obtain ⟨H₁, hH₁_ge, hmain⟩ := short_interval_P_main hL hδ_pos hδ_le (show 0 < ε / 16 by positivity)
  -- Pick `H₀ ≥ max H₁ ...` so `P_small` and `P_med` terms are each `≤ ε / 16`!
  let H₀ : ℕ := max (max H₁ 16)
    (max (⌈128 * (V + 6 * L ^ 2) / ε⌉₊ + 1) (⌈(1000 * L ^ 2 / ε) ^ 2⌉₊ + 1))
  refine ⟨H₀, le_trans (le_max_right _ _) (le_max_left _ _), fun H hH => ?_⟩
  have hH_H1 : H₁ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH16 : 16 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  obtain ⟨Y₁, hY₁_ge, hmain_Y⟩ := hmain H hH_H1
  -- Pick `Y₀` large enough that `log (√Y / 10)` suppresses both `P_med` and `P_edge` log errors!
  let B_log : ℝ := max 10 (10 ^ 7 * L ^ 2 / ε)
  let Y₀ : ℝ := max (max Y₁ (max 40000 (100 * (H : ℝ)))) ((10 * Real.exp B_log) ^ 2)
  refine ⟨Y₀, le_trans (le_max_right _ _) (le_max_left _ _), fun Y hY z hz_sa hz_bd hV_bd => ?_⟩
  have hY_Y1 : Y₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hY40000 : (40000 : ℝ) ≤ Y := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hY
  have hY100H : 100 * (H : ℝ) ≤ Y := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hY
  have hY_exp : (10 * Real.exp B_log) ^ 2 ≤ Y := le_trans (le_max_right _ _) hY
  have hY_pos : 0 < Y := by linarith only [hY40000]
  have hB_log_ge : B_log ≤ log (√Y / 10) := by
    have h1 : 10 * Real.exp B_log ≤ √Y := by
      rw [Real.le_sqrt (by positivity) hY_pos.le]; exact hY_exp
    have h2 : Real.exp B_log ≤ √Y / 10 := by linarith only [h1]
    rw [Real.le_log_iff_exp_le (by linarith only [h2, Real.exp_pos B_log])]; exact h2
  have hlog_pos : 0 < log (√Y / 10) := by
    have : (10 : ℝ) ≤ B_log := le_max_left _ _
    linarith only [this, hB_log_ge]
  -- Define the 4-way partition of `Nat.primesLE ⌊2 * Y⌋₊`!
  let P_all := Nat.primesLE ⌊2 * Y⌋₊
  let P_small := Nat.primesLE ⌊√(H : ℝ)⌋₊
  let P_med := (Nat.primesLE ⌊√Y / 10⌋₊).filter (fun p : ℕ => √(H : ℝ) < (p : ℝ))
  let P_edge := P_all.filter (fun p : ℕ => (√Y / 10 < (p : ℝ) ∧ (p : ℝ) ≤ 4 * √Y) ∨ Y ^ (1 - δ) < (p : ℝ))
  let P_main := (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p : ℕ => 4 * √Y < (p : ℝ))
  -- Ordering of the cutpoints: `√H ≤ √Y / 10 < 4 * √Y < Y ^ (1 - δ) ≤ 2 * Y`!
  have hcut1 : √(H : ℝ) ≤ √Y / 10 := by
    have h1 : √(100 * (H : ℝ)) ≤ √Y := Real.sqrt_le_sqrt hY100H
    have h2 : √(100 * (H : ℝ)) = 10 * √(H : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show √(100 : ℝ) = 10 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith only [h1, h2]
  have hcut2 : √Y / 10 < 4 * √Y := by have : 0 < √Y := Real.sqrt_pos.2 hY_pos; linarith only [this]
  have hcut3 : 4 * √Y ≤ Y ^ (1 - δ) := by
    have h4 : (4 : ℝ) ≤ Y ^ ((7 : ℝ) / 16) := by
      have hpow : (4 : ℝ) ^ (16 : ℕ) ≤ Y ^ (7 : ℕ) := by
        have hY7 : (40000 : ℝ) ^ (7 : ℕ) ≤ Y ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) hY40000 7
        have hnum : (4 : ℝ) ^ (16 : ℕ) ≤ (40000 : ℝ) ^ (7 : ℕ) := by norm_num
        exact hnum.trans hY7
      have hrp : ((4 : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) ≤ (Y ^ (7 : ℕ)) ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
      rw [← Real.rpow_natCast (4 : ℝ) 16, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast Y 7, ← Real.rpow_mul hY_pos.le] at hrp
      norm_num at hrp; exact hrp
    have hsq : √Y = Y ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow Y
    have h15 : Y ^ ((15 : ℝ) / 16) ≤ Y ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hY40000]) (by linarith only [hδ_le])
    calc 4 * √Y ≤ Y ^ ((7 : ℝ) / 16) * Y ^ ((1 : ℝ) / 2) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Y ^ ((15 : ℝ) / 16) := by rw [← Real.rpow_add hY_pos]; norm_num
      _ ≤ Y ^ (1 - δ) := h15
  have hcut4 : Y ^ (1 - δ) ≤ 2 * Y := by
    have h1 : Y ^ (1 - δ) ≤ Y ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hY40000]) (by linarith only [hδ_pos])
    rw [Real.rpow_one] at h1; linarith only [h1, hY_pos]
  -- Pairwise disjointness and exact union `P_all = ((P_small ∪ P_med) ∪ P_edge) ∪ P_main`!
  have hd_sm : Disjoint P_small P_med := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hp1 : (p : ℝ) ≤ √(H : ℝ) := (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 (Nat.mem_primesLE.1 h1).1
    have hp2 : √(H : ℝ) < (p : ℝ) := (mem_filter.1 h2).2
    linarith only [hp1, hp2]
  have hd_sme : Disjoint (P_small ∪ P_med) P_edge := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hle : (p : ℝ) ≤ √Y / 10 := by
      rcases mem_union.1 h1 with hs | hm
      · exact ((Nat.le_floor_iff (Real.sqrt_nonneg _)).1 (Nat.mem_primesLE.1 hs).1).trans hcut1
      · exact (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 (mem_filter.1 hm).1).1
    rcases (mem_filter.1 h2).2 with ⟨hgt, _⟩ | hgt
    · linarith only [hle, hgt]
    · linarith only [hle, hgt, hcut2, hcut3]
  have hd_smen : Disjoint ((P_small ∪ P_med) ∪ P_edge) P_main := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hm1 : 4 * √Y < (p : ℝ) := (mem_filter.1 h2).2
    have hm2 : (p : ℝ) ≤ Y ^ (1 - δ) := (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 (mem_filter.1 h2).1).1
    rcases mem_union.1 h1 with hsm | he
    · have hle : (p : ℝ) ≤ √Y / 10 := by
        rcases mem_union.1 hsm with hs | hm
        · exact ((Nat.le_floor_iff (Real.sqrt_nonneg _)).1 (Nat.mem_primesLE.1 hs).1).trans hcut1
        · exact (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 (mem_filter.1 hm).1).1
      linarith only [hle, hm1, hcut2]
    · rcases (mem_filter.1 he).2 with ⟨_, hle⟩ | hgt
      · linarith only [hle, hm1]
      · linarith only [hgt, hm2]
  have hP_union : P_all = ((P_small ∪ P_med) ∪ P_edge) ∪ P_main := by
    ext p
    simp only [P_all, P_small, P_med, P_edge, P_main, mem_union, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp_le, hp_pr⟩
      have hp2Y : (p : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by positivity)).1 hp_le
      by_cases h1 : (p : ℝ) ≤ √(H : ℝ)
      · exact Or.inl (Or.inl (Or.inl ⟨(Nat.le_floor_iff (Real.sqrt_nonneg _)).2 h1, hp_pr⟩))
      · push Not at h1
        by_cases h2 : (p : ℝ) ≤ √Y / 10
        · exact Or.inl (Or.inl (Or.inr ⟨⟨(Nat.le_floor_iff (by positivity)).2 h2, hp_pr⟩, h1⟩))
        · push Not at h2
          by_cases h3 : (p : ℝ) ≤ 4 * √Y
          · exact Or.inl (Or.inr ⟨⟨hp_le, hp_pr⟩, Or.inl ⟨h2, h3⟩⟩)
          · push Not at h3
            by_cases h4 : (p : ℝ) ≤ Y ^ (1 - δ)
            · exact Or.inr ⟨⟨(Nat.le_floor_iff (by positivity)).2 h4, hp_pr⟩, h3⟩
            · push Not at h4
              exact Or.inl (Or.inr ⟨⟨hp_le, hp_pr⟩, Or.inr h4⟩)
    · rintro (((⟨h1, hp⟩ | ⟨⟨h1, hp⟩, _⟩) | ⟨⟨h1, hp⟩, _⟩) | ⟨⟨h1, hp⟩, _⟩)
      · exact ⟨(Nat.le_floor_iff (by positivity)).2
          (((Nat.le_floor_iff (Real.sqrt_nonneg _)).1 h1).trans (hcut1.trans (hcut2.le.trans (hcut3.trans hcut4)))), hp⟩
      · exact ⟨(Nat.le_floor_iff (by positivity)).2
          (((Nat.le_floor_iff (by positivity)).1 h1).trans (hcut2.le.trans (hcut3.trans hcut4))), hp⟩
      · exact ⟨h1, hp⟩
      · exact ⟨(Nat.le_floor_iff (by positivity)).2 (((Nat.le_floor_iff (by positivity)).1 h1).trans hcut4), hp⟩
  -- Define the 4 additive components `z_s, z_m, z_e, z_main` and means `μ_s, μ_m, μ_e, μ_main`!
  let z_s : ℕ → ℝ := fun m => ∑ p ∈ P_small, if p ∣ m then z p else 0
  let z_m : ℕ → ℝ := fun m => ∑ p ∈ P_med, if p ∣ m then z p else 0
  let z_e : ℕ → ℝ := fun m => ∑ p ∈ P_edge, if p ∣ m then z p else 0
  let z_main : ℕ → ℝ := fun m => ∑ p ∈ P_main, if p ∣ m then z p else 0
  let μ_s : ℝ := ∑ p ∈ P_small, z p / (p : ℝ)
  let μ_m : ℝ := ∑ p ∈ P_med, z p / (p : ℝ)
  let μ_e : ℝ := ∑ p ∈ P_edge, z p / (p : ℝ)
  let μ_main : ℝ := ∑ p ∈ P_main, z p / (p : ℝ)
  have hμ_sum : primeCenter z (2 * Y) = μ_s + μ_m + μ_e + μ_main := by
    dsimp [primeCenter, μ_s, μ_m, μ_e, μ_main]
    rw [show Nat.primesLE ⌊2 * Y⌋₊ = ((P_small ∪ P_med) ∪ P_edge) ∪ P_main from hP_union,
      Finset.sum_union hd_smen, Finset.sum_union hd_sme, Finset.sum_union hd_sm]
  have hz_split : ∀ m : ℕ, 0 < m → m ≤ ⌊2 * Y⌋₊ → z m = z_s m + z_m m + z_e m + z_main m := by
    intro m hm_pos hm_le
    rw [hz_sa m hm_pos]
    have hsub : m.primeFactors ⊆ P_all := fun p hp => by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      exact Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd hm_pos hp_dvd).trans hm_le, hp_pr⟩
    have heq : ∑ p ∈ m.primeFactors, z p = ∑ p ∈ P_all, if p ∣ m then z p else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [mem_filter, Nat.mem_primeFactors, P_all, Nat.mem_primesLE]
      exact ⟨fun ⟨hp, hd, _⟩ => ⟨⟨(Nat.le_of_dvd hm_pos hd).trans hm_le, hp⟩, hd⟩,
        fun ⟨⟨_, hp⟩, hd⟩ => ⟨hp, hd, hm_pos.ne'⟩⟩
    rw [heq, hP_union, Finset.sum_union hd_smen, Finset.sum_union hd_sme, Finset.sum_union hd_sm]
  -- Pointwise 4-term Cauchy–Schwarz on `n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊`:
  have hpt_split : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      (backwardWindowAverage H z n - primeCenter z (2 * Y)) ^ 2 ≤
      4 * (backwardWindowAverage H z_s n - μ_s) ^ 2 +
      4 * (backwardWindowAverage H z_m n - μ_m) ^ 2 +
      4 * (backwardWindowAverage H z_e n - μ_e) ^ 2 +
      4 * (backwardWindowAverage H z_main n - μ_main) ^ 2 := by
    intro n hn
    have havg_eq : backwardWindowAverage H z n =
        backwardWindowAverage H z_s n + backwardWindowAverage H z_m n +
        backwardWindowAverage H z_e n + backwardWindowAverage H z_main n := by
      dsimp [backwardWindowAverage]
      rw [← add_div, ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < H := mem_range.1 hj
      have hn_gt : ⌊Y⌋₊ < n := (mem_Ioc.1 hn).1
      have hn_le : n ≤ ⌊2 * Y⌋₊ := (mem_Ioc.1 hn).2
      have hH_le_flY : H ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY_pos.le).2 (by linarith only [hY100H])
      exact hz_split (n - j) (by omega) (by omega)
    rw [havg_eq, hμ_sum]
    set a := backwardWindowAverage H z_s n - μ_s
    set b := backwardWindowAverage H z_m n - μ_m
    set c := backwardWindowAverage H z_e n - μ_e
    set d := backwardWindowAverage H z_main n - μ_main
    have heq : (backwardWindowAverage H z_s n + backwardWindowAverage H z_m n +
        backwardWindowAverage H z_e n + backwardWindowAverage H z_main n -
        (μ_s + μ_m + μ_e + μ_main)) = a + b + c + d := by ring
    rw [heq]
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  -- Bound each of the 4 terms by `ε / 4`!
  -- Term 1: `P_small`
  have hB1 : 4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_s n - μ_s) ^ 2) ≤ ε / 4 := by
    have hpt1 : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_s n - μ_s) ^ 2 ≤ L ^ 2 / (H : ℝ) := by
      intro n hn
      have hn_ge_H : H ≤ n := by
        have h1 : ⌊Y⌋₊ < n := (mem_Ioc.1 hn).1
        have h2 : H ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY_pos.le).2 (by linarith only [hY100H])
        omega
      have habs := short_interval_P_small (by omega : 1 ≤ H) hL.le
        (fun p hp => (Nat.mem_primesLE.1 hp).2)
        (fun p hp => (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 (Nat.mem_primesLE.1 hp).1)
        (fun p hp => hz_bd p (Nat.mem_primesLE.1 hp).2) hn_ge_H
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hH_pos.le] at hsq
    have hcard_le : ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith only [hY_pos]))]
      linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Y), Nat.lt_floor_add_one Y]
    have hH_big : 128 * (V + 6 * L ^ 2) / ε ≤ (H : ℝ) := by
      have h1 : ⌈128 * (V + 6 * L ^ 2) / ε⌉₊ + 1 ≤ H :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
      have h2 : 128 * (V + 6 * L ^ 2) / ε ≤ (⌈128 * (V + 6 * L ^ 2) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈128 * (V + 6 * L ^ 2) / ε⌉₊ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : ⌈128 * (V + 6 * L ^ 2) / ε⌉₊ ≤ H)
      linarith only [h2, h3]
    calc 4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_s n - μ_s) ^ 2)
        ≤ 4 * ((1 / Y) * ∑ _n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (L ^ 2 / (H : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt1) (by positivity)) (by norm_num)
      _ = 4 * (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) / Y) * (L ^ 2 / (H : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * 2 * (L ^ 2 / (H : ℝ)) := by
          have hdiv2 : ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) / Y ≤ 2 := (div_le_iff₀ hY_pos).2 hcard_le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv2 (by norm_num)) (by positivity)
      _ = 8 * L ^ 2 / (H : ℝ) := by ring
      _ ≤ ε / 4 := by
          rw [div_le_iff₀ hH_pos]
          have h1 : 128 * (V + 6 * L ^ 2) ≤ (H : ℝ) * ε := (div_le_iff₀ hε).1 hH_big
          nlinarith only [h1, hV, sq_nonneg L]
  -- Term 2: `P_med`
  have hB2 : 4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_m n - μ_m) ^ 2) ≤ ε / 4 := by
    have hV_med : ∑ p ∈ P_med, z p ^ 2 / (p : ℝ) ≤ V := by
      have hsub : P_med ⊆ P_all := fun p hp => by
        rw [hP_union]; exact mem_union_left _ (mem_union_left _ (mem_union_right _ hp))
      have heq : ∑ p ∈ P_med, z p ^ 2 / (p : ℝ) = ∑ p ∈ P_med, |z p| ^ 2 / (p : ℝ) :=
        Finset.sum_congr rfl fun p _ => by rw [sq_abs]
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hV_bd
    have hmed := short_interval_P_med (by omega : 4 ≤ H)
      (max_le hY40000 (by linarith only [hY100H, hH_pos])) hL.le hV hz_bd hV_med
    have hH_big1 : 128 * (V + 6 * L ^ 2) / ε ≤ (H : ℝ) := by
      have h1 : ⌈128 * (V + 6 * L ^ 2) / ε⌉₊ + 1 ≤ H :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
      have h2 : 128 * (V + 6 * L ^ 2) / ε ≤ (⌈128 * (V + 6 * L ^ 2) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈128 * (V + 6 * L ^ 2) / ε⌉₊ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : ⌈128 * (V + 6 * L ^ 2) / ε⌉₊ ≤ H)
      linarith only [h2, h3]
    have hH_big2 : 1000 * L ^ 2 / ε ≤ √(H : ℝ) := by
      have h1 : ⌈(1000 * L ^ 2 / ε) ^ 2⌉₊ + 1 ≤ H :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
      have h2 : (1000 * L ^ 2 / ε) ^ 2 ≤ (⌈(1000 * L ^ 2 / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(1000 * L ^ 2 / ε) ^ 2⌉₊ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : ⌈(1000 * L ^ 2 / ε) ^ 2⌉₊ ≤ H)
      rw [Real.le_sqrt (by positivity) hH_pos.le]; linarith only [h2, h3]
    have ht1 : 4 * ((V + 4 * L ^ 2) / (H : ℝ)) ≤ ε / 12 := by
      rw [mul_div_assoc', div_le_iff₀ hH_pos]
      have h1 : 128 * (V + 6 * L ^ 2) ≤ (H : ℝ) * ε := (div_le_iff₀ hε).1 hH_big1
      nlinarith only [h1, hV, sq_nonneg L]
    have ht2 : 4 * (6 * L ^ 2 / √(H : ℝ)) ≤ ε / 12 := by
      have hsqH_pos : 0 < √(H : ℝ) := Real.sqrt_pos.2 hH_pos
      rw [mul_div_assoc', div_le_iff₀ hsqH_pos]
      have h1 : 1000 * L ^ 2 ≤ √(H : ℝ) * ε := (div_le_iff₀ hε).1 hH_big2
      nlinarith only [h1, sq_nonneg L]
    have ht3 : 4 * (400 * L ^ 2 / (log (√Y / 10)) ^ 2) ≤ ε / 12 := by
      have hlog_ge1 : 1 ≤ log (√Y / 10) := by
        have : (10 : ℝ) ≤ B_log := le_max_left _ _
        linarith only [this, hB_log_ge]
      have hlog_ge_B : 10 ^ 7 * L ^ 2 / ε ≤ log (√Y / 10) := (le_max_right _ _).trans hB_log_ge
      have hlog_sq_ge : log (√Y / 10) ≤ (log (√Y / 10)) ^ 2 := by nlinarith only [hlog_ge1]
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hlog_pos)]
      have h1 : 10 ^ 7 * L ^ 2 ≤ log (√Y / 10) * ε := (div_le_iff₀ hε).1 hlog_ge_B
      nlinarith only [h1, hlog_sq_ge, hε, sq_nonneg L]
    have hmul4 := mul_le_mul_of_nonneg_left hmed (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [hmul4, ht1, ht2, ht3]
  -- Term 3: `P_edge`
  have hB3 : 4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_e n - μ_e) ^ 2) ≤ ε / 4 := by
    have hedge := short_interval_P_edge (by omega : 1 ≤ H)
      (max_le (by linarith only [hY40000]) (by linarith only [hY100H, hH_pos])) hδ_pos hδ_le z hz_bd
    have hlog_err : 4 * (64000 * L ^ 2 * (1 / log (√Y / 10))) ≤ ε / 8 := by
      have hlog_ge_B : 10 ^ 7 * L ^ 2 / ε ≤ log (√Y / 10) := (le_max_right _ _).trans hB_log_ge
      have h1 : 10 ^ 7 * L ^ 2 ≤ log (√Y / 10) * ε := (div_le_iff₀ hε).1 hlog_ge_B
      have h2 : 4 * (64000 * L ^ 2 * (1 / log (√Y / 10))) = 256000 * L ^ 2 / log (√Y / 10) := by ring
      rw [h2, div_le_iff₀ hlog_pos]
      nlinarith only [h1, sq_nonneg L]
    have hmul4 := mul_le_mul_of_nonneg_left hedge (by norm_num : (0 : ℝ) ≤ 4)
    have hdist : 4 * (64000 * L ^ 2 * (δ + 1 / log (√Y / 10))) =
        4 * (64000 * L ^ 2 * δ) + 4 * (64000 * L ^ 2 * (1 / log (√Y / 10))) := by ring
    linarith only [hmul4, hdist, hδ_eps, hlog_err]
  -- Term 4: `P_main`
  have hB4 : 4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_main n - μ_main) ^ 2) ≤ ε / 4 := by
    have hmn := hmain_Y Y hY_Y1 z hz_bd
    linarith only [hmn]
  -- Combine all 4 terms!
  have hsum_le := Finset.sum_le_sum hpt_split
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hmulY := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / Y)
  have hdistY : (1 / Y) *
      (4 * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_s n - μ_s) ^ 2 +
       4 * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_m n - μ_m) ^ 2 +
       4 * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_e n - μ_e) ^ 2 +
       4 * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_main n - μ_main) ^ 2) =
      4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_s n - μ_s) ^ 2) +
      4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_m n - μ_m) ^ 2) +
      4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_e n - μ_e) ^ 2) +
      4 * ((1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (backwardWindowAverage H z_main n - μ_main) ^ 2) := by ring
  linarith only [hmulY, hdistY, hB1, hB2, hB3, hB4]

set_option maxHeartbeats 600000 in
/-- **Lemma 2.1 (Short-Interval `L²` Concentration for Strongly Additive Functions)**:
For fixed `L > 0`, `V ≥ 0`, and `ε > 0`, there exists `H₀ ≥ 16` such that for every `H ≥ H₀`
there exists `X₀ ≥ H` such that for every `X ≥ X₀` and every strongly additive function `z`
with `|z p| ≤ L` for all primes `p` and `∑_{p ≤ X} z(p)^2 / p ≤ V`,
`(1 / X) * ∑_{H ≤ n ≤ X} (backwardWindowAverage H z n - primeCenter z X)^2 ≤ ε`. -/
theorem lemma_2_1_short_interval_variance
    {L V ε : ℝ} (hL : 0 < L) (hV : 0 ≤ V) (hε : 0 < ε) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      ∃ X₀ : ℝ, (H : ℝ) ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
        ∀ z : ℕ → ℝ, IsStronglyAdditive z →
          (∀ p : ℕ, p.Prime → |z p| ≤ L) →
          primeMoment z X 2 ≤ V →
          (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H z n - primeCenter z X) ^ 2 ≤ ε := by
  -- Step 1: Choose `M : ℕ` so that `1000 * √(V^2 + L^2 * V) / √(2^M) ≤ ε / 4`!
  let M : ℕ := ⌈(4000 * (V + L * √V + 1) / ε) ^ 2⌉₊ + 1
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have h2M_big : (4000 * (V + L * √V + 1) / ε) ^ 2 ≤ (2 : ℝ) ^ M := by
    have h1 : (4000 * (V + L * √V + 1) / ε) ^ 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    exact h1.trans h2
  -- Step 2: Obtain `H₀` and `Y₀` from `short_interval_dyadic` with target `ε / 8`!
  obtain ⟨H₀, hH₀_ge, hdyad⟩ := short_interval_dyadic hL hV (show 0 < ε / 8 by positivity)
  refine ⟨H₀, hH₀_ge, fun H hH => ?_⟩
  have hH16 : 16 ≤ H := hH₀_ge.trans hH
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  obtain ⟨Y₀, hY₀_ge, hdyad_Y⟩ := hdyad H hH
  -- Step 3: Choose `X₀` so `X / 2^M ≥ Y₀`, `log (X / 2^M)` dominates `M * log 2` and `32 / log`!
  let B_mert : ℝ := max (2 * (M : ℝ) * log 2 + 1) (64 * L * (2 * (M : ℝ) * log 2 + 32) / √(ε / 8) + 2)
  let X₀ : ℝ := max ((2 : ℝ) ^ M * Y₀) ((2 : ℝ) ^ M * Real.exp B_mert)
  have hY₀_ge_H : (H : ℝ) ≤ Y₀ := by
    have : 100 * (H : ℝ) ≤ Y₀ := (le_max_right _ _).trans hY₀_ge
    linarith only [this, hH_pos]
  have hX₀_ge_H : (H : ℝ) ≤ X₀ := by
    have h2M1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have h1 : Y₀ ≤ (2 : ℝ) ^ M * Y₀ := le_mul_of_one_le_left (by linarith only [hY₀_ge_H, hH_pos]) h2M1
    exact hY₀_ge_H.trans (h1.trans (le_max_left _ _))
  refine ⟨X₀, hX₀_ge_H, fun X hX z hz_sa hz_bd hV_bd => ?_⟩
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hX_Y0 : Y₀ ≤ X / (2 : ℝ) ^ M := by
    rw [le_div_iff₀ h2M_pos]
    have := (le_max_left _ _).trans hX
    linarith only [this, show Y₀ * (2 : ℝ) ^ M = (2 : ℝ) ^ M * Y₀ by ring]
  have hX_exp : Real.exp B_mert ≤ X / (2 : ℝ) ^ M := by
    rw [le_div_iff₀ h2M_pos]
    have := (le_max_right _ _).trans hX
    linarith only [this, show Real.exp B_mert * (2 : ℝ) ^ M = (2 : ℝ) ^ M * Real.exp B_mert by ring]
  have hX_div2M_ge40000 : (40000 : ℝ) ≤ X / (2 : ℝ) ^ M := ((le_max_left _ _).trans hY₀_ge).trans hX_Y0
  have hX_div2M_geH : (H : ℝ) ≤ X / (2 : ℝ) ^ M := hY₀_ge_H.trans hX_Y0
  have hX_ge2 : (2 : ℝ) ≤ X := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    nlinarith only [hX_div2M_ge40000, h1, h2M_pos, div_mul_cancel₀ X h2M_pos.ne']
  have hX_pos : 0 < X := by linarith only [hX_ge2]
  have hfl_cut_le : ⌊X / (2 : ℝ) ^ M⌋₊ ≤ ⌊X⌋₊ :=
    Nat.floor_mono (div_le_self hX_pos.le (one_le_pow₀ (by norm_num)))
  have hH_le_flcut : H ≤ ⌊X / (2 : ℝ) ^ M⌋₊ := (Nat.le_floor_iff (by positivity)).2 hX_div2M_geH
  -- Split `Icc H ⌊X⌋₊ = Icc H ⌊X / 2^M⌋₊ ∪ Ioc ⌊X / 2^M⌋₊ ⌊X⌋₊`!
  have hsplit_dom : Icc H ⌊X⌋₊ = Icc H ⌊X / (2 : ℝ) ^ M⌋₊ ∪ Ioc ⌊X / (2 : ℝ) ^ M⌋₊ ⌊X⌋₊ := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj_dom : Disjoint (Icc H ⌊X / (2 : ℝ) ^ M⌋₊) (Ioc ⌊X / (2 : ℝ) ^ M⌋₊ ⌊X⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
  -- Part A: Bound the small tail `Icc H ⌊X / 2^M⌋₊` via Cauchy–Schwarz + `fourth_moment_stronglyAdditive`!
  have htail_bd : (1 / X) * ∑ n ∈ Icc H ⌊X / (2 : ℝ) ^ M⌋₊,
      (backwardWindowAverage H z n - primeCenter z X) ^ 2 ≤ ε / 4 := by
    set B : ℕ := ⌊X / (2 : ℝ) ^ M⌋₊
    set μX : ℝ := primeCenter z X
    -- First bound `∑_{n ∈ Icc H B} (A_H z n - μX)^2 ≤ ∑_{m ∈ Ioc 0 B} (z m - μX)^2`!
    have hcs_avg : ∑ n ∈ Icc H B, (backwardWindowAverage H z n - μX) ^ 2 ≤
        ∑ m ∈ Ioc 0 B, (z m - μX) ^ 2 := by
      have hpt : ∀ n ∈ Icc H B,
          (backwardWindowAverage H z n - μX) ^ 2 ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, (z (n - j) - μX) ^ 2 := by
        intro n _
        have h1 : backwardWindowAverage H z n - μX = (∑ j ∈ range H, (z (n - j) - μX)) / (H : ℝ) := by
          dsimp [backwardWindowAverage]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hH_pos.ne']
        rw [h1, div_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1 : ℝ)) (fun j => z (n - j) - μX)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
        have hdiv := div_le_div_of_nonneg_right hcs (sq_nonneg (H : ℝ))
        have heq : (H : ℝ) * (∑ j ∈ range H, (z (n - j) - μX) ^ 2) / (H : ℝ) ^ 2 =
            (1 / (H : ℝ)) * ∑ j ∈ range H, (z (n - j) - μX) ^ 2 := by field_simp [hH_pos.ne']
        linarith only [hdiv, heq]
      have hshift_j : ∀ j ∈ range H,
          ∑ n ∈ Icc H B, (z (n - j) - μX) ^ 2 ≤ ∑ m ∈ Ioc 0 B, (z m - μX) ^ 2 := by
        intro j hj
        have hj_lt : j < H := mem_range.1 hj
        have hbij : ∑ n ∈ Icc H B, (z (n - j) - μX) ^ 2 =
            ∑ m ∈ Icc (H - j) (B - j), (z m - μX) ^ 2 := by
          refine Finset.sum_bij (fun n _ => n - j) ?_ ?_ ?_ ?_
          · intro n hn; rw [mem_Icc] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq; rw [mem_Icc] at hn₁ hn₂; omega
          · intro m hm; rw [mem_Icc] at hm; exact ⟨m + j, mem_Icc.2 (by omega), by omega⟩
          · intro _ _; rfl
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by rw [mem_Icc] at hm; rw [mem_Ioc]; omega)
          (fun _ _ _ => sq_nonneg _)
      calc ∑ n ∈ Icc H B, (backwardWindowAverage H z n - μX) ^ 2
          ≤ ∑ n ∈ Icc H B, ((1 / (H : ℝ)) * ∑ j ∈ range H, (z (n - j) - μX) ^ 2) := Finset.sum_le_sum hpt
        _ = (1 / (H : ℝ)) * ∑ j ∈ range H, ∑ n ∈ Icc H B, (z (n - j) - μX) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (1 / (H : ℝ)) * ∑ _j ∈ range H, ∑ m ∈ Ioc 0 B, (z m - μX) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift_j) (by positivity)
        _ = ∑ m ∈ Ioc 0 B, (z m - μX) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hH_pos.ne', one_mul]
    -- Second, apply Cauchy–Schwarz on `Ioc 0 B` + `fourth_moment_stronglyAdditive`!
    have hcs_B : (∑ m ∈ Ioc 0 B, (z m - μX) ^ 2) ^ 2 ≤
        (B : ℝ) * ∑ m ∈ Ioc 0 ⌊X⌋₊, (z m - μX) ^ 4 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ioc 0 B) (fun _ => (1 : ℝ)) (fun m => (z m - μX) ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] at hcs
      have h4_eq : ∑ m ∈ Ioc 0 B, ((z m - μX) ^ 2) ^ 2 = ∑ m ∈ Ioc 0 B, (z m - μX) ^ 4 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h4_eq] at hcs
      have hsub : Ioc 0 B ⊆ Ioc 0 ⌊X⌋₊ := fun m hm => by rw [mem_Ioc] at hm ⊢; omega
      have hmono : ∑ m ∈ Ioc 0 B, (z m - μX) ^ 4 ≤ ∑ m ∈ Ioc 0 ⌊X⌋₊, (z m - μX) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      exact hcs.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg B))
    have h4th : ∑ m ∈ Ioc 0 ⌊X⌋₊, (z m - μX) ^ 4 ≤ 1000000 * X * (V ^ 2 + L ^ 2 * V) := by
      have hfm := fourth_moment_stronglyAdditive z hz_sa hX_ge2
      dsimp [initialMean] at hfm
      have hmul := (div_le_iff₀ hX_pos).1 hfm
      have hpm4 : primeMoment z X 4 ≤ L ^ 2 * V := by
        have h1 : primeMoment z X 4 ≤ L ^ 2 * primeMoment z X 2 := by
          dsimp [primeMoment]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Nat.mem_primesLE.1 hp).2
          have hzp := hz_bd p hp_pr
          have hpow : |z p| ^ 4 ≤ L ^ 2 * |z p| ^ 2 := by
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hzp 2
            nlinarith only [hsq, sq_nonneg (|z p|), show |z p| ^ 4 = |z p| ^ 2 * |z p| ^ 2 by ring]
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg p)
        exact h1.trans (mul_le_mul_of_nonneg_left hV_bd (sq_nonneg L))
      have hpm2_sq : (primeMoment z X 2) ^ 2 ≤ V ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hV_bd 2
      have hcomb : (primeMoment z X 2) ^ 2 + primeMoment z X 4 ≤ V ^ 2 + L ^ 2 * V :=
        add_le_add hpm2_sq hpm4
      have hX1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 1000000)) hX_pos.le
      linarith only [hmul, hX1]
    have hB_le : (B : ℝ) ≤ X / (2 : ℝ) ^ M := Nat.floor_le (by positivity)
    have hV_sq : V ^ 2 + L ^ 2 * V ≤ (V + L * √V + 1) ^ 2 := by
      have h1 : (L * √V) ^ 2 = L ^ 2 * V := by rw [mul_pow, Real.sq_sqrt hV]
      nlinarith only [h1, hV, hL, Real.sqrt_nonneg V]
    have hsq_bd : ((1 / X) * ∑ n ∈ Icc H B, (backwardWindowAverage H z n - μX) ^ 2) ^ 2 ≤ (ε / 4) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ n ∈ Icc H B, (backwardWindowAverage H z n - μX) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_avg := pow_le_pow_left₀ hsum_nn hcs_avg 2
      calc ((1 / X) * ∑ n ∈ Icc H B, (backwardWindowAverage H z n - μX) ^ 2) ^ 2
          = (1 / X ^ 2) * (∑ n ∈ Icc H B, (backwardWindowAverage H z n - μX) ^ 2) ^ 2 := by ring
        _ ≤ (1 / X ^ 2) * ((B : ℝ) * ∑ m ∈ Ioc 0 ⌊X⌋₊, (z m - μX) ^ 4) :=
            mul_le_mul_of_nonneg_left (hsq_avg.trans hcs_B) (by positivity)
        _ ≤ (1 / X ^ 2) * ((X / (2 : ℝ) ^ M) * (1000000 * X * (V ^ 2 + L ^ 2 * V))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hB_le h4th (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
        _ = 1000000 * (V ^ 2 + L ^ 2 * V) / (2 : ℝ) ^ M := by field_simp [hX_pos.ne', h2M_pos.ne']
        _ ≤ 1000000 * (V + L * √V + 1) ^ 2 / (2 : ℝ) ^ M :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_sq (by norm_num)) h2M_pos.le
        _ ≤ (ε / 4) ^ 2 := by
            rw [div_le_iff₀ h2M_pos]
            have h1 := mul_le_mul_of_nonneg_left h2M_big (by positivity : 0 ≤ (ε / 4) ^ 2)
            have heq : (ε / 4) ^ 2 * (4000 * (V + L * √V + 1) / ε) ^ 2 = 1000000 * (V + L * √V + 1) ^ 2 := by
              field_simp [hε.ne']; ring
            linarith only [h1, heq]
    have hnn : 0 ≤ (1 / X) * ∑ n ∈ Icc H B, (backwardWindowAverage H z n - μX) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith only [hsq_bd, hnn, hε]
  -- Part B: Cover `Ioc ⌊X / 2^M⌋₊ ⌊X⌋₊` by `M` pairwise disjoint dyadic blocks `B_k = Ioc ⌊X / 2^(k+1)⌋₊ ⌊X / 2^k⌋₊`!
  let B_blk : ℕ → Finset ℕ := fun k => Ioc ⌊X / (2 : ℝ) ^ (k + 1)⌋₊ ⌊X / (2 : ℝ) ^ k⌋₊
  have hB_disj : ((range M : Finset ℕ) : Set ℕ).PairwiseDisjoint B_blk := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun, B_blk]; rw [Finset.disjoint_left]; intro n h1 h2
    rw [mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) (by omega)
      have hfl : ⌊X / (2 : ℝ) ^ k₂⌋₊ ≤ ⌊X / (2 : ℝ) ^ (k₁ + 1)⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left hX_pos.le (by positivity) hpow)
      omega
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) (by omega)
      have hfl : ⌊X / (2 : ℝ) ^ k₁⌋₊ ≤ ⌊X / (2 : ℝ) ^ (k₂ + 1)⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left hX_pos.le (by positivity) hpow)
      omega
  have hB_cover : Ioc ⌊X / (2 : ℝ) ^ M⌋₊ ⌊X⌋₊ = (range M).biUnion B_blk := by
    have hind : ∀ m : ℕ, Ioc ⌊X / (2 : ℝ) ^ m⌋₊ ⌊X⌋₊ = (range m).biUnion B_blk := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
        ext n; simp only [B_blk, mem_union, mem_Ioc]
        have hfl_m : ⌊X / (2 : ℝ) ^ (m + 1)⌋₊ ≤ ⌊X / (2 : ℝ) ^ m⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_left hX_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)))
        have hfl_X : ⌊X / (2 : ℝ) ^ m⌋₊ ≤ ⌊X⌋₊ :=
          Nat.floor_mono (div_le_self hX_pos.le (one_le_pow₀ (by norm_num)))
        omega
    exact hind M
  -- Bound each dyadic block `k ∈ range M`!
  have hblk_bd : ∀ k ∈ range M,
      (1 / X) * ∑ n ∈ B_blk k, (backwardWindowAverage H z n - primeCenter z X) ^ 2 ≤
      (1 / (2 : ℝ) ^ (k + 1)) * (ε / 4) + ((B_blk k).card : ℝ) / X * (ε / 4) := by
    intro k hk
    have hk_lt : k < M := mem_range.1 hk
    let Y_k : ℝ := X / (2 : ℝ) ^ (k + 1)
    have h2Y_k : 2 * Y_k = X / (2 : ℝ) ^ k := by
      dsimp [Y_k]; rw [pow_succ]; field_simp
    have hYk_ge_Y0 : Y₀ ≤ Y_k := by
      dsimp [Y_k]
      exact hX_Y0.trans (div_le_div_of_nonneg_left hX_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega : k + 1 ≤ M)))
    have hYk_pos : 0 < Y_k := by
      have : (40000 : ℝ) ≤ Y_k := ((le_max_left _ _).trans hY₀_ge).trans hYk_ge_Y0
      linarith only [this]
    have hV_k : primeMoment z (2 * Y_k) 2 ≤ V := by
      have hsub : Nat.primesLE ⌊2 * Y_k⌋₊ ⊆ Nat.primesLE ⌊X⌋₊ := fun p hp => by
        rw [Nat.mem_primesLE] at hp ⊢
        have hle : ⌊2 * Y_k⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by rw [h2Y_k]; exact div_le_self hX_pos.le (one_le_pow₀ (by norm_num)))
        exact ⟨hp.1.trans hle, hp.2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hV_bd
    have hdy_k := hdyad_Y Y_k hYk_ge_Y0 z hz_sa hz_bd hV_k
    have hB_eq : B_blk k = Ioc ⌊Y_k⌋₊ ⌊2 * Y_k⌋₊ := by dsimp [B_blk]; rw [h2Y_k]
    -- Bound the mean shift `|primeCenter z (2 * Y_k) - primeCenter z X| ≤ √(ε / 8)` via `mertens_second_Ioc`!
    have hmean_shift : (primeCenter z (2 * Y_k) - primeCenter z X) ^ 2 ≤ ε / 8 := by
      have h2Yk_ge2 : (2 : ℝ) ≤ 2 * Y_k := by
        have : (40000 : ℝ) ≤ Y_k := ((le_max_left _ _).trans hY₀_ge).trans hYk_ge_Y0
        linarith only [this]
      have h2Yk_leX : 2 * Y_k ≤ X := by rw [h2Y_k]; exact div_le_self hX_pos.le (one_le_pow₀ (by norm_num))
      have hsub : Nat.primesLE ⌊2 * Y_k⌋₊ ⊆ Nat.primesLE ⌊X⌋₊ := fun p hp => by
        rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono h2Yk_leX), hp.2⟩
      have hdiff_eq : primeCenter z X - primeCenter z (2 * Y_k) =
          ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => 2 * Y_k < (p : ℝ)), z p / (p : ℝ) := by
        dsimp [primeCenter]
        rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [mem_sdiff, mem_filter, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨h1, hp⟩, hnot⟩
          refine ⟨⟨h1, hp⟩, ?_⟩
          by_contra hle; push Not at hle
          exact hnot ⟨(Nat.le_floor_iff (by positivity)).2 hle, hp⟩
        · rintro ⟨⟨h1, hp⟩, hgt⟩
          refine ⟨⟨h1, hp⟩, fun ⟨hle, _⟩ => ?_⟩
          have := (Nat.le_floor_iff (by positivity)).1 hle
          linarith only [this, hgt]
      have habs_diff : |primeCenter z (2 * Y_k) - primeCenter z X| ≤
          L * ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => 2 * Y_k < (p : ℝ)), (1 : ℝ) / p := by
        rw [abs_sub_comm, hdiff_eq, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hp_pr := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
        rw [abs_div, abs_of_pos (by exact_mod_cast hp_pr.pos : (0 : ℝ) < p), mul_one_div]
        exact div_le_div_of_nonneg_right (hz_bd p hp_pr) (Nat.cast_nonneg p)
      have hmert := mertens_second_Ioc h2Yk_ge2 h2Yk_leX
      have hlog_a : B_mert ≤ log (2 * Y_k) := by
        have h1 : Real.exp B_mert ≤ 2 * Y_k := by
          rw [h2Y_k]
          exact hX_exp.trans (div_le_div_of_nonneg_left hX_pos.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ M)))
        rw [Real.le_log_iff_exp_le (by linarith only [h2Yk_ge2])]; exact h1
      have hlog_a_pos : 0 < log (2 * Y_k) := by
        have : (2 : ℝ) ≤ B_mert := (by positivity : (0 : ℝ) ≤ 64 * L * (2 * (M : ℝ) * log 2 + 32) / √(ε / 8)) |> fun h =>
          (by linarith only [h] : (2 : ℝ) ≤ 64 * L * (2 * (M : ℝ) * log 2 + 32) / √(ε / 8) + 2).trans (le_max_right _ _)
        linarith only [this, hlog_a]
      have hlog_ratio : log (log X / log (2 * Y_k)) ≤ (M : ℝ) * log 2 / log (2 * Y_k) := by
        have hlogX : log X = log (2 * Y_k) + (k : ℝ) * log 2 := by
          rw [h2Y_k, Real.log_div hX_pos.ne' (by positivity), Real.log_pow]; ring
        have h1 := Real.log_le_sub_one_of_pos (x := log X / log (2 * Y_k)) (div_pos (Real.log_pos (by linarith only [hX_ge2])) hlog_a_pos)
        have h2 : log X / log (2 * Y_k) - 1 = (k : ℝ) * log 2 / log (2 * Y_k) := by
          rw [hlogX, add_div, div_self hlog_a_pos.ne']; ring
        have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_lt.le
        have h3 : (k : ℝ) * log 2 / log (2 * Y_k) ≤ (M : ℝ) * log 2 / log (2 * Y_k) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkM (Real.log_pos (by norm_num)).le) hlog_a_pos.le
        linarith only [h1, h2, h3]
      have hsum_p_le : ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => 2 * Y_k < (p : ℝ)), (1 : ℝ) / p ≤
          ((M : ℝ) * log 2 + 32) / log (2 * Y_k) := by
        have h1 := (abs_le.1 hmert).2
        rw [add_div]; linarith only [h1, hlog_ratio]
      have habs_le : |primeCenter z (2 * Y_k) - primeCenter z X| ≤ √(ε / 8) := by
        have hB2 : 64 * L * (2 * (M : ℝ) * log 2 + 32) / √(ε / 8) ≤ log (2 * Y_k) := by
          have := le_max_right (2 * (M : ℝ) * log 2 + 1) (64 * L * (2 * (M : ℝ) * log 2 + 32) / √(ε / 8) + 2)
          linarith only [this, hlog_a]
        have hsq8_pos : 0 < √(ε / 8) := Real.sqrt_pos.2 (by positivity)
        have h1 : 64 * L * (2 * (M : ℝ) * log 2 + 32) ≤ log (2 * Y_k) * √(ε / 8) := (div_le_iff₀ hsq8_pos).1 hB2
        calc |primeCenter z (2 * Y_k) - primeCenter z X|
            ≤ L * (((M : ℝ) * log 2 + 32) / log (2 * Y_k)) := habs_diff.trans (mul_le_mul_of_nonneg_left hsum_p_le hL.le)
          _ = L * ((M : ℝ) * log 2 + 32) / log (2 * Y_k) := by ring
          _ ≤ √(ε / 8) := by
              rw [div_le_iff₀ hlog_a_pos]
              have hM_nn : 0 ≤ (M : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg M) (Real.log_pos (by norm_num)).le
              nlinarith only [h1, hL, hM_nn]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    -- Combine `hdy_k` and `hmean_shift` on `B_blk k`!
    have hpt_k : ∀ n ∈ B_blk k,
        (backwardWindowAverage H z n - primeCenter z X) ^ 2 ≤
        2 * (backwardWindowAverage H z n - primeCenter z (2 * Y_k)) ^ 2 + 2 * (ε / 8) := by
      intro n _
      set a := backwardWindowAverage H z n - primeCenter z (2 * Y_k)
      set b := primeCenter z (2 * Y_k) - primeCenter z X
      have heq : backwardWindowAverage H z n - primeCenter z X = a + b := by ring
      rw [heq]; nlinarith only [sq_nonneg (a - b), hmean_shift]
    have hsum_k := Finset.sum_le_sum hpt_k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_k
    have hmulX := mul_le_mul_of_nonneg_left hsum_k (by positivity : (0 : ℝ) ≤ 1 / X)
    have hYk_X : 1 / X = (1 / (2 : ℝ) ^ (k + 1)) * (1 / Y_k) := by
      dsimp [Y_k]; field_simp [hX_pos.ne']
    have ht1 : (1 / X) * (2 * ∑ n ∈ B_blk k, (backwardWindowAverage H z n - primeCenter z (2 * Y_k)) ^ 2) ≤
        (1 / (2 : ℝ) ^ (k + 1)) * (ε / 4) := by
      rw [hB_eq, hYk_X]
      have heq : (1 / (2 : ℝ) ^ (k + 1)) * (1 / Y_k) *
          (2 * ∑ n ∈ Ioc ⌊Y_k⌋₊ ⌊2 * Y_k⌋₊, (backwardWindowAverage H z n - primeCenter z (2 * Y_k)) ^ 2) =
          (1 / (2 : ℝ) ^ (k + 1)) * (2 * ((1 / Y_k) *
            ∑ n ∈ Ioc ⌊Y_k⌋₊ ⌊2 * Y_k⌋₊, (backwardWindowAverage H z n - primeCenter z (2 * Y_k)) ^ 2)) := by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hdy_k]
    have ht2 : (1 / X) * (((B_blk k).card : ℝ) * (2 * (ε / 8))) = ((B_blk k).card : ℝ) / X * (ε / 4) := by ring
    linarith only [hmulX, ht1, ht2,
      show (1 / X) * (2 * ∑ n ∈ B_blk k, (backwardWindowAverage H z n - primeCenter z (2 * Y_k)) ^ 2 +
        ((B_blk k).card : ℝ) * (2 * (ε / 8))) =
        (1 / X) * (2 * ∑ n ∈ B_blk k, (backwardWindowAverage H z n - primeCenter z (2 * Y_k)) ^ 2) +
        (1 / X) * (((B_blk k).card : ℝ) * (2 * (ε / 8))) by ring]
  -- Sum `hblk_bd` over `k ∈ range M`!
  have hgeom : ∑ k ∈ range M, (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 := by
    have h1 : ∀ m : ℕ, ∑ k ∈ range m, (1 : ℝ) / (2 : ℝ) ^ (k + 1) = 1 - 1 / (2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos]; ring
    rw [h1 M]
    have hnn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ M := by positivity
    linarith only [hnn]
  have hcard_blocks : ∑ k ∈ range M, ((B_blk k).card : ℝ) ≤ X := by
    have h1 : (Ioc ⌊X / (2 : ℝ) ^ M⌋₊ ⌊X⌋₊).card = ∑ k ∈ range M, (B_blk k).card := by
      rw [hB_cover, Finset.card_biUnion hB_disj]
    have h2 : ((Ioc ⌊X / (2 : ℝ) ^ M⌋₊ ⌊X⌋₊).card : ℝ) ≤ X := by
      rw [Nat.card_Ioc]
      have hle : ⌊X⌋₊ - ⌊X / (2 : ℝ) ^ M⌋₊ ≤ ⌊X⌋₊ := Nat.sub_le _ _
      exact (by exact_mod_cast hle : ((⌊X⌋₊ - ⌊X / (2 : ℝ) ^ M⌋₊ : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX_pos.le)
    rw [← Nat.cast_sum, ← h1]; exact h2
  have hblocks_bd : (1 / X) * ∑ n ∈ Ioc ⌊X / (2 : ℝ) ^ M⌋₊ ⌊X⌋₊,
      (backwardWindowAverage H z n - primeCenter z X) ^ 2 ≤ ε / 2 := by
    rw [hB_cover, Finset.sum_biUnion hB_disj, Finset.mul_sum]
    calc ∑ k ∈ range M, (1 / X) * ∑ n ∈ B_blk k, (backwardWindowAverage H z n - primeCenter z X) ^ 2
        ≤ ∑ k ∈ range M, ((1 / (2 : ℝ) ^ (k + 1)) * (ε / 4) + ((B_blk k).card : ℝ) / X * (ε / 4)) :=
          Finset.sum_le_sum hblk_bd
      _ = (∑ k ∈ range M, (1 : ℝ) / (2 : ℝ) ^ (k + 1)) * (ε / 4) +
          ((∑ k ∈ range M, ((B_blk k).card : ℝ)) / X) * (ε / 4) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_div]
      _ ≤ 1 * (ε / 4) + 1 * (ε / 4) := by
          have hdiv1 : (∑ k ∈ range M, ((B_blk k).card : ℝ)) / X ≤ 1 := (div_le_one hX_pos).2 hcard_blocks
          exact add_le_add (mul_le_mul_of_nonneg_right hgeom (by positivity))
            (mul_le_mul_of_nonneg_right hdiv1 (by positivity))
      _ = ε / 2 := by ring
  -- Combine Part A (`≤ ε / 4`) and Part B (`≤ ε / 2`)!
  rw [hsplit_dom, Finset.sum_union hdisj_dom, mul_add]
  linarith only [htail_bd, hblocks_bd, hε]

end

end Erdos1122
