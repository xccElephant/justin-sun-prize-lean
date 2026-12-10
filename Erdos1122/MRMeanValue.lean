module

public import Erdos1122.Primes
public import Erdos1122.SelbergSieve
public import Erdos1122.DirichletMVT
public import Erdos1122.VanDerCorput

/-!
# Matomäki–Radziwiłł Medium-Frequency `L²` Mean-Value Bound

We prove an unconditional medium-frequency `L²` bound for the prime-supported Dirichlet polynomial
`D(t) = ∑_{p ∈ P_main, k ≥ 1, Y/2 < p k ≤ 4 Y} z(p) / (p k)^{1 + i t}` on
`E₂ = [-T₁, T₁] \ [-T₀, T₀]`, where `T₀ = Y^(δ/16)` and `T₁ = Y / H^(1/2)`.

## Architecture
1. **Elementary Prime-Power Product MVT** (`prime_power_mvt_product`, `prime_power_mvt_pure`):
   avoids Shiu's theorem completely by factoring `a = g u, b = g v` via `gcd`/`lcm` and bounding
   `∑_{d} 1/d ≤ ∏_{p ∈ P} (1 - 1/p)⁻¹ ≤ 64`.
2. **Ramaré Cofactor Decomposition** (`ramare_cofactor_decomp`):
   decomposes `D_S(t)` using prime factors `q ∈ [P_j, Q_j]` of the cofactor `k ∈ S`, separating
   `Q_{v, H_j}(1 + it) * R_{v, H_j}(1 + it)` from the boundary strip `O(L² / H_j)` and squareful
   error `O(L² / P_j)`.
3. **Pointwise van der Corput Bound on `D(t)`** (`pointwise_D_bound_van_der_corput`):
   applies `van_der_corput_zeta_sum_Ioc` directly to the inner cofactor sum `∑_{Y/(2p) < k ≤ 4Y/p} k^{-1-it}`.
4. **Main Theorem** (`mr_medium_t_bound`):
   assembles `E₁`, `E₂, ..., E_J`, `S^c` (via `selberg_interval_sieve`), and `U` (via `μ(U) ≤ Y^(3 α₀)`
   from `prime_power_mvt_pure` combined with `pointwise_D_bound_van_der_corput`).
-/

@[expose] public section

namespace Erdos1122

open scoped BigOperators
open Finset Real MeasureTheory

noncomputable section

/-! ### Section 1: Elementary Helpers (Telescoping, Euler Product, Prime-Power MVT) -/

/-- Elementary bound `∑ j ∈ Icc 1 J, (1 / (j : ℝ) ^ 2) ≤ 2`. -/
lemma sum_inv_sq_Icc_le_two (J : ℕ) :
    ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  induction J with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      -- Prove the stronger bound `≤ 2 - 1 / (J : ℝ)` by induction on `J ≥ 1`!
      suffices h : ∀ N : ℕ, 1 ≤ N → ∑ j ∈ Icc 1 N, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) by
        have := h (m + 2) (by omega)
        have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        linarith [show (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) by positivity]
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k hk ihk =>
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
          Finset.sum_insert (by simp only [mem_Icc]; omega)]
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [div_sub_div _ _ hk_pos.ne' hk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        linarith

/-- Elementary bound `∑_{n ∈ Ioc A (2 * A)} (1 / (n : ℝ)) ≤ 1` whenever `1 ≤ A`. -/
lemma sum_inv_Ioc_dyadic_le_one {A : ℕ} (hA : 1 ≤ A) :
    ∑ n ∈ Ioc A (2 * A), (1 : ℝ) / (n : ℝ) ≤ 1 := by
  have hA_pos : (0 : ℝ) < A := by exact_mod_cast hA
  calc ∑ n ∈ Ioc A (2 * A), (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ Ioc A (2 * A), (1 : ℝ) / (A : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hgt : A < n := (mem_Ioc.1 hn).1
        exact one_div_le_one_div_of_le hA_pos (by exact_mod_cast hgt.le)
    _ = ((2 * A - A : ℕ) : ℝ) / (A : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one_div]
    _ = (A : ℝ) / (A : ℝ) := by rw [show 2 * A - A = A by omega]
    _ = 1 := div_self hA_pos.ne'

/-- Number of ordered `ℓ`-tuples from a finite set `P` of primes with product `a` is at most `ℓ!`. -/
lemma card_prime_tuples_prod_le_factorial (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ (ℓ : ℕ) (a : ℕ),
      ((Fintype.piFinset (fun _ : Fin ℓ => P)).filter (fun t => ∏ i : Fin ℓ, t i = a)).card ≤
      Nat.factorial ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro a
    calc ((Fintype.piFinset (fun _ : Fin 0 => P)).filter (fun t => ∏ i : Fin 0, t i = a)).card
        ≤ (Fintype.piFinset (fun _ : Fin 0 => P)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = Nat.factorial 0 := rfl
  | succ ℓ ih =>
    intro a
    by_cases hne : ((Fintype.piFinset (fun _ : Fin (ℓ + 1) => P)).filter
        (fun t => ∏ i : Fin (ℓ + 1), t i = a)).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht₀_mem := (mem_filter.1 ht₀).1
      have ht₀_prod : ∏ i : Fin (ℓ + 1), t₀ i = a := (mem_filter.1 ht₀).2
      -- Any `t` in the fiber has `t 0 ∣ a = ∏ i, t₀ i`, and since `t 0` is prime, `t 0 = t₀ j` for some `j : Fin (ℓ + 1)`!
      set F := (Fintype.piFinset (fun _ : Fin (ℓ + 1) => P)).filter (fun t => ∏ i : Fin (ℓ + 1), t i = a)
      have hsub : F ⊆ (Finset.univ : Finset (Fin (ℓ + 1))).biUnion
          (fun j => F.filter (fun t => t 0 = t₀ j)) := by
        intro t ht
        rw [Finset.mem_biUnion]
        have ht_mem := (mem_filter.1 ht).1
        have ht_prod : ∏ i : Fin (ℓ + 1), t i = a := (mem_filter.1 ht).2
        have hp0 : (t 0).Prime := hP (t 0) (Fintype.mem_piFinset.1 ht_mem 0)
        have hdvd : t 0 ∣ ∏ i : Fin (ℓ + 1), t₀ i := by
          rw [ht₀_prod, ← ht_prod]
          exact Finset.dvd_prod_of_mem t (Finset.mem_univ 0)
        have hprime_prod : ∀ s : Finset (Fin (ℓ + 1)), t 0 ∣ ∏ i ∈ s, t₀ i → ∃ j ∈ s, t 0 ∣ t₀ j := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro h; exact (hp0.not_dvd_one h).elim
          | @insert k s hks ihs =>
            intro h
            rw [Finset.prod_insert hks] at h
            rcases hp0.dvd_mul.1 h with hk | hs
            · exact ⟨k, mem_insert_self k s, hk⟩
            · obtain ⟨j, hj, hjd⟩ := ihs hs
              exact ⟨j, mem_insert_of_mem hj, hjd⟩
        obtain ⟨j, _, hj⟩ := hprime_prod Finset.univ hdvd
        have hpj : (t₀ j).Prime := hP (t₀ j) (Fintype.mem_piFinset.1 ht₀_mem j)
        have heq : t 0 = t₀ j := (Nat.prime_dvd_prime_iff_eq hp0 hpj).1 hj
        exact ⟨j, Finset.mem_univ j, mem_filter.2 ⟨ht, heq⟩⟩
      have hfiber_j : ∀ j : Fin (ℓ + 1), (F.filter (fun t => t 0 = t₀ j)).card ≤ Nat.factorial ℓ := by
        intro j
        set q := t₀ j
        have hq_pos : 0 < q := (hP q (Fintype.mem_piFinset.1 ht₀_mem j)).pos
        let G := (Fintype.piFinset (fun _ : Fin ℓ => P)).filter (fun s => ∏ i : Fin ℓ, s i = a / q)
        have hmap : ∀ t ∈ F.filter (fun t => t 0 = q), (fun i : Fin ℓ => t i.succ) ∈ G := by
          intro t ht
          have htF := (mem_filter.1 ht).1
          have ht0 : t 0 = q := (mem_filter.1 ht).2
          have htP := (mem_filter.1 htF).1
          have htprod : ∏ i : Fin (ℓ + 1), t i = a := (mem_filter.1 htF).2
          rw [Fin.prod_univ_succ, ht0] at htprod
          refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 htP i.succ, ?_⟩
          rw [← htprod, Nat.mul_div_cancel_left _ hq_pos]
        have hinj : Set.InjOn (fun t : Fin (ℓ + 1) → ℕ => fun i : Fin ℓ => t i.succ)
            (F.filter (fun t => t 0 = q) : Set (Fin (ℓ + 1) → ℕ)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          funext i
          refine Fin.cases ?_ ?_ i
          · rw [(mem_filter.1 ht₁).2, (mem_filter.1 ht₂).2]
          · intro k; exact congrFun heq k
        exact (Finset.card_le_card_of_injOn _ hmap hinj).trans (ih (a / q))
      calc F.card ≤ ((Finset.univ : Finset (Fin (ℓ + 1))).biUnion
            (fun j => F.filter (fun t => t 0 = t₀ j))).card := Finset.card_le_card hsub
        _ ≤ ∑ j : Fin (ℓ + 1), (F.filter (fun t => t 0 = t₀ j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin (ℓ + 1), Nat.factorial ℓ := Finset.sum_le_sum fun j _ => hfiber_j j
        _ = (ℓ + 1) * Nat.factorial ℓ := by simp
        _ = Nat.factorial (ℓ + 1) := (Nat.factorial_succ ℓ).symm
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

/-- Elementary bound on the reciprocal sum over all `P`-smooth numbers dividing `∏_{p ∈ P} p ^ M`:
`∑ d ∈ smoothSet P M, (1 / d : ℝ) ≤ Real.exp (2 * ∑ p ∈ P, 1 / p)`. -/
lemma sum_inv_smooth_le_exp (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) :
    let D := (∏ p ∈ P, p ^ M).divisors
    ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ≤ Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
  intro D
  have hprod_eq : ∑ d ∈ D, (1 : ℝ) / (d : ℝ) =
      ∏ p ∈ P, ∑ k ∈ range (M + 1), (1 : ℝ) / ((p : ℝ) ^ k) := by
    induction P using Finset.induction_on with
    | empty => simp [D]
    | @insert p s hps ih =>
      have hp : p.Prime := hP p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ M) (∏ q ∈ s, q ^ M) := by
        refine Nat.Coprime.pow_left M (Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right M ?_)
        exact (Nat.coprime_primes hp (hs q hq)).2 (fun h => hps (h ▸ hq))
      have hD_eq : (∏ q ∈ insert p s, q ^ M).divisors =
          (p ^ M).divisors.biUnion (fun a => (∏ q ∈ s, q ^ M).divisors.image (fun b => a * b)) := by
        rw [Finset.prod_insert hps]
        ext n; simp only [Nat.mem_divisors, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hdvd, hne⟩
          have h1 : p ^ M ≠ 0 := pow_ne_zero M hp.ne_zero
          have h2 : ∏ q ∈ s, q ^ M ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero M (hs q hq).ne_zero
          have hgc : Nat.gcd n (p ^ M) ∣ p ^ M := Nat.gcd_dvd_right _ _
          have hdiv_n : n = Nat.gcd n (p ^ M) * (n / Nat.gcd n (p ^ M)) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
          have hcop2 : Nat.Coprime (n / Nat.gcd n (p ^ M)) (p ^ M / Nat.gcd n (p ^ M)) :=
            Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero h1))
          have hdvd2 : n / Nat.gcd n (p ^ M) ∣ ∏ q ∈ s, q ^ M := by
            have hmul_dvd : Nat.gcd n (p ^ M) * (n / Nat.gcd n (p ^ M)) ∣
                Nat.gcd n (p ^ M) * ((p ^ M / Nat.gcd n (p ^ M)) * ∏ q ∈ s, q ^ M) := by
              rw [← mul_assoc, Nat.mul_div_cancel' hgc, ← hdiv_n]; exact hdvd
            have hcancel := (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero h1)).ne').1 hmul_dvd
            exact hcop2.dvd_of_dvd_mul_left hcancel
          exact ⟨Nat.gcd n (p ^ M), ⟨hgc, h1⟩, n / Nat.gcd n (p ^ M), ⟨hdvd2, h2⟩, hdiv_n.symm⟩
        · rintro ⟨a, ⟨ha, ha0⟩, b, ⟨hb, hb0⟩, rfl⟩
          exact ⟨mul_dvd_mul ha hb, mul_ne_zero ha0 hb0⟩
      -- Product of divisor sums via multiplicativity of `(1 / ·)` and coprimality!
      have hdisj : ((p ^ M).divisors : Set ℕ).PairwiseDisjoint
          (fun a => (∏ q ∈ s, q ^ M).divisors.image (fun b => a * b)) := by
        intro a₁ ha₁ a₂ ha₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro n hn₁ hn₂
        obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 hn₁
        obtain ⟨b₂, hb₂, heq⟩ := mem_image.1 hn₂
        have ha1_d := (Nat.mem_divisors.1 (Finset.mem_coe.1 ha₁)).1
        have ha2_d := (Nat.mem_divisors.1 (Finset.mem_coe.1 ha₂)).1
        have hb1_d := (Nat.mem_divisors.1 hb₁).1
        have hb2_d := (Nat.mem_divisors.1 hb₂).1
        have hcop_a1_b2 : Nat.Coprime a₁ b₂ := hcop.coprime_dvd_left ha1_d |>.coprime_dvd_right hb2_d
        have hcop_a2_b1 : Nat.Coprime a₂ b₁ := hcop.coprime_dvd_left ha2_d |>.coprime_dvd_right hb1_d
        have h12 : a₁ ∣ a₂ := hcop_a1_b2.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁)
        have h21 : a₂ ∣ a₁ := hcop_a2_b1.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂)
        exact hne (Nat.dvd_antisymm h12 h21)
      have hsum_bi : ∑ d ∈ (∏ q ∈ insert p s, q ^ M).divisors, (1 : ℝ) / (d : ℝ) =
          (∑ a ∈ (p ^ M).divisors, (1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ (∏ q ∈ s, q ^ M).divisors, (1 : ℝ) / (b : ℝ)) := by
        rw [hD_eq, Finset.sum_biUnion hdisj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
        rw [Finset.sum_image (fun b₁ _ b₂ _ h => mul_left_cancel₀ ha0 h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; push_cast; ring
      have hdiv_p : ∑ a ∈ (p ^ M).divisors, (1 : ℝ) / (a : ℝ) =
          ∑ k ∈ range (M + 1), (1 : ℝ) / ((p : ℝ) ^ k) := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ => ?_; simp
      dsimp [D] at ih ⊢
      rw [hsum_bi, hdiv_p, ih hs, Finset.prod_insert hps]
  rw [hprod_eq, Finset.mul_sum, Real.exp_sum]
  have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      exact mul_le_mul (hfg p (mem_insert_self p s))
        (ih (fun q hq => hf q (mem_insert_of_mem hq)) (fun q hq => hfg q (mem_insert_of_mem hq)))
        (Finset.prod_nonneg fun q hq => hf q (mem_insert_of_mem hq))
        (le_trans (hf p (mem_insert_self p s)) (hfg p (mem_insert_self p s)))
  refine hprod_mono P _ _ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
  have hgeom : ∑ k ∈ range (M + 1), (1 : ℝ) / ((p : ℝ) ^ k) ≤ 1 + 2 / (p : ℝ) := by
    have hrew : ∀ k ∈ range (M + 1), (1 : ℝ) / ((p : ℝ) ^ k) = ((p : ℝ)⁻¹) ^ k := fun k _ => by
      rw [one_div, inv_pow]
    rw [Finset.sum_congr rfl hrew, geom_sum_eq (by rw [ne_eq, inv_eq_one]; linarith)]
    have h1 : 1 - ((p : ℝ)⁻¹) ^ (M + 1) ≤ 1 := by linarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ p)) (M + 1)]
    have h2 : 0 < 1 - (p : ℝ)⁻¹ := by
      have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have h3 : (((p : ℝ)⁻¹) ^ (M + 1) - 1) / ((p : ℝ)⁻¹ - 1) = (1 - ((p : ℝ)⁻¹) ^ (M + 1)) / (1 - (p : ℝ)⁻¹) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h3]
    calc (1 - ((p : ℝ)⁻¹) ^ (M + 1)) / (1 - (p : ℝ)⁻¹)
        ≤ 1 / (1 - (p : ℝ)⁻¹) := div_le_div_of_nonneg_right h1 h2.le
      _ = 1 + 1 / ((p : ℝ) - 1) := by field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
      _ ≤ 1 + 2 / (p : ℝ) := by
          have : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          linarith
  exact hgeom.trans (by linarith [Real.add_one_le_exp (2 * ((1 : ℝ) / (p : ℝ))),
    show 2 * ((1 : ℝ) / (p : ℝ)) = 2 / (p : ℝ) by ring])

/-- Elementary sum bound for `∑_{A < v k ≤ B} 1 / k ≤ B / A` when `1 ≤ A ≤ B` and `1 ≤ v`. -/
lemma sum_inv_mult_Ioc_le {A B v : ℕ} (hA : 1 ≤ A) (hv : 1 ≤ v) :
    ∑ k ∈ (Ioc 0 B).filter (fun k => A < v * k ∧ v * k ≤ B), (1 : ℝ) / (k : ℝ) ≤
      (B : ℝ) / (A : ℝ) := by
  have hA_pos : (0 : ℝ) < A := by exact_mod_cast hA
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv
  set S := (Ioc 0 B).filter (fun k => A < v * k ∧ v * k ≤ B)
  by_cases hvB : B < v
  · have hemp : S = ∅ := by
      ext k; simp only [S, mem_filter, mem_Ioc, Finset.notMem_empty, iff_false, not_and]
      intro hk _ hle
      have : v ≤ v * k := Nat.le_mul_of_pos_right v hk.1
      omega
    rw [hemp, Finset.sum_empty]; positivity
  push Not at hvB
  by_cases hvA : v ≤ A
  · -- Every `k ∈ S` satisfies `k > A / v ≥ 1`, and `#S ≤ B / v`!
    have hcard : (S.card : ℝ) ≤ (B : ℝ) / (v : ℝ) := by
      have hsub : S ⊆ Ioc 0 (B / v) := fun k hk => by
        have hk0 := (mem_Ioc.1 (mem_filter.1 hk).1).1
        have hkv := (mem_filter.1 hk).2.2
        exact mem_Ioc.2 ⟨hk0, (Nat.le_div_iff_mul_le hv).2 (by rw [mul_comm]; exact hkv)⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ioc, Nat.sub_zero] at hc
      have hdiv : ((B / v : ℕ) : ℝ) ≤ (B : ℝ) / (v : ℝ) := Nat.cast_div_le
      exact (by exact_mod_cast hc : (S.card : ℝ) ≤ ((B / v : ℕ) : ℝ)).trans hdiv
    calc ∑ k ∈ S, (1 : ℝ) / (k : ℝ)
        ≤ ∑ _k ∈ S, (v : ℝ) / (A : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hk).1).1
          have hlt : (A : ℝ) < (v : ℝ) * (k : ℝ) := by exact_mod_cast (mem_filter.1 hk).2.1
          rw [div_le_div_iff₀ hk0 hA_pos]; linarith
      _ = (S.card : ℝ) * ((v : ℝ) / (A : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B : ℝ) / (v : ℝ)) * ((v : ℝ) / (A : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (B : ℝ) / (A : ℝ) := by field_simp [hv_pos.ne']
  · -- `A < v ≤ B`: every `k ∈ S` has `1 / k ≤ 1` and `#S ≤ B / v ≤ B / A`!
    push Not at hvA
    have hcard : (S.card : ℝ) ≤ (B : ℝ) / (A : ℝ) := by
      have hsub : S ⊆ Ioc 0 (B / v) := fun k hk => by
        have hk0 := (mem_Ioc.1 (mem_filter.1 hk).1).1
        have hkv := (mem_filter.1 hk).2.2
        exact mem_Ioc.2 ⟨hk0, (Nat.le_div_iff_mul_le hv).2 (by rw [mul_comm]; exact hkv)⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ioc, Nat.sub_zero] at hc
      have hdiv : ((B / v : ℕ) : ℝ) ≤ (B : ℝ) / (v : ℝ) := Nat.cast_div_le
      have hmon : (B : ℝ) / (v : ℝ) ≤ (B : ℝ) / (A : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg B) hA_pos (by exact_mod_cast hvA.le)
      exact ((by exact_mod_cast hc : (S.card : ℝ) ≤ ((B / v : ℕ) : ℝ)).trans hdiv).trans hmon
    calc ∑ k ∈ S, (1 : ℝ) / (k : ℝ)
        ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum fun k hk => by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Ioc.1 (mem_filter.1 hk).1).1
          exact (div_le_one (by linarith)).2 hk1
      _ = (S.card : ℝ) := by simp
      _ ≤ (B : ℝ) / (A : ℝ) := hcard

/-- **Elementary Prime-Power Product Mean-Value Theorem** (replaces MR's Shiu-based Lemma 4):
Let `P` be a finite set of primes in `(Y₁, 2 * Y₁]` (`Y₁ ≥ 2`), `ℓ ≥ 1`, `A < B` with
`1 ≤ A`, `B ≤ 16 * A`, `|b m| ≤ L` for `m ∈ Ioc A B`, and `Y := Y₁ ^ ℓ * A`.
Then for `Q(t) = ∑_{p ∈ P} p^{-1 - i t}` and `R(t) = ∑_{m ∈ Ioc A B} b(m) m^{-1 - i t}`,
`∫ t in Icc (-T) T, ‖Q t ^ ℓ * R t‖ ^ 2 ≤ 10^9 * L ^ 2 * (T / Y + 2 ^ ℓ * (B / A)) * (ℓ!) ^ 2`.
(More concretely, with `N_max = (2 * Y₁) ^ ℓ * B`, we get `40 * (T + N_max) * (16 * 64^3 * L^2 * (ℓ!)^2 / Y)`!) -/
theorem prime_power_mvt_product {Y₁ : ℕ} (hY₁ : 2 ≤ Y₁) {P : Finset ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_bounds : ∀ p ∈ P, Y₁ < p ∧ p ≤ 2 * Y₁)
    {ℓ A B : ℕ} (hA : 1 ≤ A) (hB16 : B ≤ 16 * A)
    {b : ℕ → ℂ} {L T : ℝ} (hT : 0 < T)
    (hb : ∀ m ∈ Ioc A B, ‖b m‖ ≤ L) :
    let Q : ℝ → ℂ := fun t => ∑ p ∈ P, ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    let R : ℝ → ℂ := fun t => ∑ m ∈ Ioc A B, b m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    let Y : ℝ := ((Y₁ : ℝ) ^ ℓ) * (A : ℝ)
    let N_max : ℕ := (2 * Y₁) ^ ℓ * B
    ∫ t in Set.Icc (-T) T, ‖Q t ^ ℓ * R t‖ ^ 2 ≤
      40 * (T + (N_max : ℝ)) * (16 * (64 : ℝ) ^ 3 * L ^ 2 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 / Y) := by
  intro Q R Y N_max
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  -- Step 1: Write `Q t ^ ℓ * R t = ∑ n ∈ Ioc 0 N_max, a n * n ^ (-i t)` with
  -- `a n := (1 / n) * ∑_{t ∈ P^ℓ, m ∈ Ioc A B, (∏ t) * m = n} b m`!
  let Tup := Fintype.piFinset (fun _ : Fin ℓ => P)
  let c : ℕ → ℂ := fun n =>
    ∑ x ∈ (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n), b x.2
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else c n / (n : ℂ)
  have hprod_le : ∀ x ∈ Tup ×ˢ Ioc A B, 1 ≤ (∏ i : Fin ℓ, x.1 i) * x.2 ∧
      (∏ i : Fin ℓ, x.1 i) * x.2 ≤ N_max := by
    intro x hx
    have hx1 := Fintype.mem_piFinset.1 (mem_product.1 hx).1
    have hx2 := mem_Ioc.1 (mem_product.1 hx).2
    have hlo : 1 ≤ ∏ i : Fin ℓ, x.1 i := Finset.one_le_prod fun i _ => (hP_prime _ (hx1 i)).one_le
    have hhi : ∏ i : Fin ℓ, x.1 i ≤ (2 * Y₁) ^ ℓ := by
      calc ∏ i : Fin ℓ, x.1 i ≤ ∏ _i : Fin ℓ, (2 * Y₁) :=
            Finset.prod_le_prod fun i _ => (hP_bounds _ (hx1 i)).2
        _ = (2 * Y₁) ^ ℓ := by simp
    exact ⟨Nat.mul_pos hlo (by omega), Nat.mul_le_mul hhi hx2.2⟩
  have hprod_geY : ∀ x ∈ Tup ×ˢ Ioc A B, Y ≤ (((∏ i : Fin ℓ, x.1 i) * x.2 : ℕ) : ℝ) := by
    intro x hx
    have hx1 := Fintype.mem_piFinset.1 (mem_product.1 hx).1
    have hx2 := mem_Ioc.1 (mem_product.1 hx).2
    have hlo : Y₁ ^ ℓ ≤ ∏ i : Fin ℓ, x.1 i := by
      calc Y₁ ^ ℓ = ∏ _i : Fin ℓ, Y₁ := by simp
        _ ≤ ∏ i : Fin ℓ, x.1 i := Finset.prod_le_prod fun i _ => (hP_bounds _ (hx1 i)).1.le
    have hm : Y₁ ^ ℓ * A ≤ (∏ i : Fin ℓ, x.1 i) * x.2 := Nat.mul_le_mul hlo hx2.1.le
    dsimp [Y]; exact_mod_cast hm
  have hQR_eq : ∀ t : ℝ, Q t ^ ℓ * R t = ∑ n ∈ Ioc 0 N_max, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro t
    have hQpow : Q t ^ ℓ = ∑ u ∈ Tup, ((∏ i : Fin ℓ, u i : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
      dsimp [Q, Tup]
      have hpow_prod : (∑ p ∈ P, ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) ^ ℓ =
          ∏ _i : Fin ℓ, ∑ p ∈ P, ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by simp
      rw [hpow_prod, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huP := Fintype.mem_piFinset.1 hu
      -- `∏ i, (u i)^s = (∏ i, u i)^s` since each `u i > 0`!
      have hcpow_prod : ∀ (s : Finset (Fin ℓ)),
          ∏ i ∈ s, ((u i : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
          ((∏ i ∈ s, u i : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
          rw [Finset.prod_insert his, Finset.prod_insert his, ih, Nat.cast_mul]
          have hi_pos : (0 : ℝ) < u i := by exact_mod_cast (hP_prime _ (huP i)).pos
          have hs_pos : (0 : ℝ) < (∏ j ∈ s, u j : ℕ) := by
            exact_mod_cast Finset.prod_pos fun j _ => (hP_prime _ (huP j)).pos
          rw [show (u i : ℂ) = ((u i : ℝ) : ℂ) by norm_cast,
            show ((∏ j ∈ s, u j : ℕ) : ℂ) = (((∏ j ∈ s, u j : ℕ) : ℝ) : ℂ) by norm_cast,
            Complex.mul_cpow_ofReal_nonneg hi_pos.le hs_pos.le]
      exact hcpow_prod Finset.univ
    rw [hQpow]; dsimp [R]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ x ∈ Tup ×ˢ Ioc A B, (∏ i : Fin ℓ, x.1 i) * x.2 ∈ Ioc 0 N_max := fun x hx =>
      mem_Ioc.2 ⟨(hprod_le x hx).1, (hprod_le x hx).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := (mem_Ioc.1 hn).1
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hsplit_pow : ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (n : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_posR.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_posR.ne'),
        show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-(Complex.I * (t : ℂ))) by ring,
        mul_add, Complex.exp_add, ← Complex.ofReal_log hn_posR.le,
        show ((log (n : ℝ) : ℂ)) * (-(1 : ℂ)) = ((-log (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hn_posR]
      simp [div_eq_mul_inv, mul_comm]
    dsimp [a, c]
    rw [ite_eq_right (fun h => (hn_pos.ne' h).elim), div_mul_eq_mul_div, mul_div_assoc, ← hsplit_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_mem := (mem_filter.1 hx).1
    have hx_eq : (∏ i : Fin ℓ, x.1 i) * x.2 = n := (mem_filter.1 hx).2
    have h1_pos : (0 : ℝ) < (∏ i : Fin ℓ, x.1 i : ℕ) := by
      exact_mod_cast Finset.prod_pos fun i _ => (hP_prime _ (Fintype.mem_piFinset.1 (mem_product.1 hx_mem).1 i)).pos
    have h2_pos : (0 : ℝ) < x.2 := by exact_mod_cast (by have := (mem_Ioc.1 (mem_product.1 hx_mem).2).1; omega : 0 < x.2)
    rw [← hx_eq, Nat.cast_mul,
      show ((∏ i : Fin ℓ, x.1 i : ℕ) : ℂ) = (((∏ i : Fin ℓ, x.1 i : ℕ) : ℝ) : ℂ) by norm_cast,
      show (x.2 : ℂ) = ((x.2 : ℝ) : ℂ) by norm_cast,
      Complex.mul_cpow_ofReal_nonneg h1_pos.le h2_pos.le]
    ring
  -- Step 2: Apply `dirichlet_mvt_continuous` to `a`!
  have hmvt := dirichlet_mvt_continuous a N_max hT
  have hQR_int : ∫ t in Set.Icc (-T) T, ‖Q t ^ ℓ * R t‖ ^ 2 ≤
      40 * (T + (N_max : ℝ)) * ∑ n ∈ Ioc 0 N_max, ‖a n‖ ^ 2 := by
    have hcongr : ∀ t : ℝ, ‖Q t ^ ℓ * R t‖ ^ 2 =
        ‖∑ n ∈ Ioc 0 N_max, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 := fun t => by rw [hQR_eq t]
    simp_rw [hcongr]; exact hmvt
  -- Step 3: Bound `∑ n ∈ Ioc 0 N_max, ‖a n‖ ^ 2 ≤ 16 * 64^3 * L^2 * (ℓ!)^2 / Y`!
  refine hQR_int.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- For each `n ∈ Ioc 0 N_max`, `‖a n‖ ^ 2 ≤ (L ^ 2 / (Y * n)) * (#{(u, m) | (∏ u) * m = n}) ^ 2`!
  let cnt : ℕ → ℕ := fun n => ((Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n)).card
  have ha_sq : ∀ n ∈ Ioc 0 N_max, ‖a n‖ ^ 2 ≤ (L ^ 2 / Y) * ((cnt n : ℝ) ^ 2 / (n : ℝ)) := by
    intro n hn
    have hn_pos : 0 < n := (mem_Ioc.1 hn).1
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    by_cases hcnt0 : cnt n = 0
    · have hemp : (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n) = ∅ :=
        Finset.card_eq_zero.1 hcnt0
      have ha0 : a n = 0 := by dsimp [a, c]; rw [ite_eq_right (fun h => (hn_pos.ne' h).elim), hemp, Finset.sum_empty, zero_div]
      rw [ha0, norm_zero, sq, mul_zero]; positivity
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hcnt0)
      have hn_geY : Y ≤ (n : ℝ) := by
        rw [← (mem_filter.1 hx₀).2]; exact hprod_geY x₀ (mem_filter.1 hx₀).1
      have hc_le : ‖c n‖ ≤ L * (cnt n : ℝ) := by
        dsimp [c, cnt]
        calc ‖∑ x ∈ (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n), b x.2‖
            ≤ ∑ x ∈ (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n), ‖b x.2‖ := norm_sum_le _ _
          _ ≤ ∑ _x ∈ (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n), L :=
              Finset.sum_le_sum fun x hx => hb x.2 (mem_product.1 (mem_filter.1 hx).1).2
          _ = L * ((Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n)).card := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have ha_norm : ‖a n‖ = ‖c n‖ / (n : ℝ) := by
        dsimp [a]; rw [ite_eq_right (fun h => (hn_pos.ne' h).elim), norm_div, Complex.norm_natCast]
      rw [ha_norm, div_pow]
      have hsq1 : ‖c n‖ ^ 2 ≤ (L * (cnt n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc_le 2
      have hY_n : Y * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc ‖c n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ (L * (cnt n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq1 (sq_nonneg _)
        _ ≤ (L * (cnt n : ℝ)) ^ 2 / (Y * (n : ℝ)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hY_pos hn_posR) hY_n
        _ = (L ^ 2 / Y) * ((cnt n : ℝ) ^ 2 / (n : ℝ)) := by ring
  -- Now bound `∑ n ∈ Ioc 0 N_max, (cnt n : ℝ) ^ 2 / n ≤ 16 * 64^3 * (ℓ!)^2`!
  set D_sm : Finset ℕ := (∏ p ∈ P, p ^ ℓ).divisors
  have hprod_in_D : ∀ u ∈ Tup, (∏ i : Fin ℓ, u i) ∈ D_sm := by
    intro u hu
    have huP := Fintype.mem_piFinset.1 hu
    refine Nat.mem_divisors.2 ⟨?_, Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero ℓ (hP_prime p hp).ne_zero⟩
    -- Prove by induction on `k` that for any `s : Finset (Fin ℓ)`, `∏ i ∈ s, u i ∣ ∏ p ∈ P, p ^ s.card`!
    have hdiv_s : ∀ s : Finset (Fin ℓ), (∏ i ∈ s, u i) ∣ ∏ p ∈ P, p ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih =>
        rw [Finset.prod_insert his, Finset.card_insert_of_notMem his]
        have hstep : ∏ p ∈ P, p ^ (s.card + 1) = (∏ p ∈ P, p) * ∏ p ∈ P, p ^ s.card := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ => by rw [pow_succ']
        rw [hstep]
        exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun p => p) (huP i)) ih
    simpa using hdiv_s Finset.univ
  -- Expand `∑_n cnt(n)^2 / n` over pairs `((u₁, m₁), (u₂, m₂))` with `(∏ u₁) * m₁ = (∏ u₂) * m₂`!
  have hsum_cnt : ∑ n ∈ Ioc 0 N_max, ((cnt n : ℝ) ^ 2 / (n : ℝ)) ≤
      16 * (64 : ℝ) ^ 3 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 := by
    -- Rewrite `(cnt n)^2 / n = ∑_{(x, y) ∈ F_n × F_n} 1 / n` and collapse fiberwise!
    have hexpand : ∑ n ∈ Ioc 0 N_max, ((cnt n : ℝ) ^ 2 / (n : ℝ)) =
        ∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm,
          (((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₁)).card : ℝ) *
           ((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₂)).card : ℝ)) *
          ∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B, if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0 := by
      have hlhs : ∑ n ∈ Ioc 0 N_max, ((cnt n : ℝ) ^ 2 / (n : ℝ)) =
          ∑ x ∈ Tup ×ˢ Ioc A B, ∑ y ∈ Tup ×ˢ Ioc A B,
            if (∏ i : Fin ℓ, x.1 i) * x.2 = (∏ i : Fin ℓ, y.1 i) * y.2
            then (1 : ℝ) / (((∏ i : Fin ℓ, x.1 i) * x.2 : ℕ) : ℝ) else 0 := by
        have h1 : ∀ n ∈ Ioc 0 N_max, ((cnt n : ℝ) ^ 2 / (n : ℝ)) =
            ∑ x ∈ (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n),
              ∑ y ∈ (Tup ×ˢ Ioc A B).filter (fun y => (∏ i : Fin ℓ, y.1 i) * y.2 = n),
                (1 : ℝ) / (n : ℝ) := fun n _ => by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          dsimp [cnt]; ring
        rw [Finset.sum_congr rfl h1]
        have h2 : ∀ n ∈ Ioc 0 N_max,
            (∑ x ∈ (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n),
              ∑ y ∈ (Tup ×ˢ Ioc A B).filter (fun y => (∏ i : Fin ℓ, y.1 i) * y.2 = n), (1 : ℝ) / (n : ℝ)) =
            ∑ x ∈ (Tup ×ˢ Ioc A B).filter (fun x => (∏ i : Fin ℓ, x.1 i) * x.2 = n),
              ∑ y ∈ Tup ×ˢ Ioc A B,
                if (∏ i : Fin ℓ, x.1 i) * x.2 = (∏ i : Fin ℓ, y.1 i) * y.2
                then (1 : ℝ) / (((∏ i : Fin ℓ, x.1 i) * x.2 : ℕ) : ℝ) else 0 := by
          intro n _
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxn : (∏ i : Fin ℓ, x.1 i) * x.2 = n := (mem_filter.1 hx).2
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun y _ => by rw [hxn])
          ext y; simp only [mem_filter, hxn]; constructor <;> rintro ⟨hy, heq⟩ <;> exact ⟨hy, heq.symm⟩
        rw [Finset.sum_congr rfl h2]
        exact Finset.sum_fiberwise_of_maps_to (fun x hx => mem_Ioc.2 ⟨(hprod_le x hx).1, (hprod_le x hx).2⟩) _
      rw [hlhs, Finset.sum_product]
      have hinner_prod : ∀ u₁ ∈ Tup, ∀ m₁ ∈ Ioc A B,
          (∑ y ∈ Tup ×ˢ Ioc A B,
            if (∏ i : Fin ℓ, u₁ i) * m₁ = (∏ i : Fin ℓ, y.1 i) * y.2
            then (1 : ℝ) / (((∏ i : Fin ℓ, u₁ i) * m₁ : ℕ) : ℝ) else 0) =
          ∑ u₂ ∈ Tup, ∑ m₂ ∈ Ioc A B,
            if (∏ i : Fin ℓ, u₁ i) * m₁ = (∏ i : Fin ℓ, u₂ i) * m₂
            then (1 : ℝ) / (((∏ i : Fin ℓ, u₁ i) * m₁ : ℕ) : ℝ) else 0 := fun _ _ _ _ => Finset.sum_product _ _ _
      have hrew1 : (∑ x ∈ Tup, ∑ m₁ ∈ Ioc A B, ∑ y ∈ Tup ×ˢ Ioc A B,
            if (∏ i : Fin ℓ, x i) * m₁ = (∏ i : Fin ℓ, y.1 i) * y.2
            then (1 : ℝ) / (((∏ i : Fin ℓ, x i) * m₁ : ℕ) : ℝ) else 0) =
          ∑ u₁ ∈ Tup, ∑ u₂ ∈ Tup, ∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B,
            if (∏ i : Fin ℓ, u₁ i) * m₁ = (∏ i : Fin ℓ, u₂ i) * m₂
            then (1 : ℝ) / (((∏ i : Fin ℓ, u₁ i) * m₁ : ℕ) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
        rw [Finset.sum_congr rfl fun m₁ hm₁ => hinner_prod u₁ hu₁ m₁ hm₁, Finset.sum_comm]
      rw [hrew1]
      -- Collapse `u₁` fiberwise over `a₁ ∈ D_sm` and `u₂` fiberwise over `a₂ ∈ D_sm`!
      rw [← Finset.sum_fiberwise_of_maps_to hprod_in_D]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      have hcol1 : ∀ u₁ ∈ Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₁),
          (∑ u₂ ∈ Tup, ∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B,
            if (∏ i : Fin ℓ, u₁ i) * m₁ = (∏ i : Fin ℓ, u₂ i) * m₂
            then (1 : ℝ) / (((∏ i : Fin ℓ, u₁ i) * m₁ : ℕ) : ℝ) else 0) =
          ∑ a₂ ∈ D_sm, ((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₂)).card : ℝ) *
            ∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B, if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0 := by
        intro u₁ hu₁
        have hu1eq : ∏ i : Fin ℓ, u₁ i = a₁ := (mem_filter.1 hu₁).2
        simp_rw [hu1eq]
        rw [← Finset.sum_fiberwise_of_maps_to hprod_in_D]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        have hc2 : ∀ u₂ ∈ Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₂),
            (∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B,
              if a₁ * m₁ = (∏ i : Fin ℓ, u₂ i) * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0) =
            ∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B,
              if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0 := fun u₂ hu₂ => by
          simp_rw [(mem_filter.1 hu₂).2]
        rw [Finset.sum_congr rfl hc2, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hcol1, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => by ring
    rw [hexpand]
    -- For each `(a₁, a₂) ∈ D_sm × D_sm`:
    -- 1. `#(filter a₁) * #(filter a₂) ≤ (ℓ!)²` by `card_prime_tuples_prod_le_factorial`!
    -- 2. `∑_{m₁, m₂ ∈ Ioc A B, a₁ m₁ = a₂ m₂} 1 / (a₁ m₁) ≤ 16 / lcm(a₁, a₂)`!
    have hinner_lcm : ∀ a₁ ∈ D_sm, ∀ a₂ ∈ D_sm,
        (∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B, if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0) ≤
        16 / ((Nat.lcm a₁ a₂ : ℕ) : ℝ) := by
      intro a₁ ha₁ a₂ ha₂
      have ha1_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
      have ha2_pos : 0 < a₂ := Nat.pos_of_mem_divisors ha₂
      set g := Nat.gcd a₁ a₂
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₂ ha1_pos
      set u := a₁ / g
      set v := a₂ / g
      have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd ha1_pos (Nat.gcd_dvd_left a₁ a₂)) hg_pos
      have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd ha2_pos (Nat.gcd_dvd_right a₁ a₂)) hg_pos
      have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
      have ha1_eq : a₁ = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂)).symm
      have ha2_eq : a₂ = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ a₂)).symm
      have hlcm_eq : Nat.lcm a₁ a₂ = a₁ * v := by
        have h1 := Nat.gcd_mul_lcm a₁ a₂
        have h2 : g * Nat.lcm a₁ a₂ = g * (a₁ * v) := by
          calc g * Nat.lcm a₁ a₂ = a₁ * a₂ := h1
            _ = a₁ * (g * v) := by rw [← ha2_eq]
            _ = g * (a₁ * v) := by ring
        exact mul_left_cancel₀ hg_pos.ne' h2
      -- For fixed `m₁ ∈ Ioc A B`, at most ONE `m₂ ∈ Ioc A B` satisfies `a₁ * m₁ = a₂ * m₂` (and ONLY when `v ∣ m₁`)!
      have hm1_term : ∀ m₁ ∈ Ioc A B,
          (∑ m₂ ∈ Ioc A B, if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0) ≤
          if v ∣ m₁ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0 := by
        intro m₁ _
        by_cases hvm : v ∣ m₁
        · simp only [hvm, ite_true]
          have hle1 : ((Ioc A B).filter (fun m₂ => a₁ * m₁ = a₂ * m₂)).card ≤ 1 := by
            refine Finset.card_le_one.2 fun x hx y hy => ?_
            have h1 := (mem_filter.1 hx).2
            have h2 := (mem_filter.1 hy).2
            exact mul_left_cancel₀ ha2_pos.ne' (h1.symm.trans h2)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hle1)
        · simp only [hvm, ite_false]
          have hzero : ∀ m₂ ∈ Ioc A B, (if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0) = 0 := by
            intro m₂ _
            refine ite_eq_right fun heq => (hvm ?_).elim
            have h1 : g * (u * m₁) = g * (v * m₂) := by
              calc g * (u * m₁) = (g * u) * m₁ := by ring
                _ = a₁ * m₁ := by rw [← ha1_eq]
                _ = a₂ * m₂ := heq
                _ = (g * v) * m₂ := by rw [ha2_eq]
                _ = g * (v * m₂) := by ring
            have h2 : u * m₁ = v * m₂ := mul_left_cancel₀ hg_pos.ne' h1
            exact hcop_uv.symm.dvd_of_dvd_mul_left ⟨m₂, h2⟩
          rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      -- Sum over `m₁ ∈ Ioc A B` with `v ∣ m₁`, substituting `m₁ = v * k`!
      have hsub_k : ∑ m₁ ∈ (Ioc A B).filter (fun m₁ => v ∣ m₁), (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) =
          (1 / ((Nat.lcm a₁ a₂ : ℕ) : ℝ)) *
          ∑ k ∈ (Ioc 0 B).filter (fun k => A < v * k ∧ v * k ≤ B), (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m₁ _ => m₁ / v) ?_ ?_ ?_ ?_
        · intro m₁ hm₁
          have hIoc := mem_Ioc.1 (mem_filter.1 hm₁).1
          have hdvd := (mem_filter.1 hm₁).2
          have hmul : v * (m₁ / v) = m₁ := Nat.mul_div_cancel' hdvd
          have hk0 : 0 < m₁ / v := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hv_pos
          have hkB : m₁ / v ≤ B := (Nat.div_le_self m₁ v).trans hIoc.2
          exact mem_filter.2 ⟨mem_Ioc.2 ⟨hk0, hkB⟩, by rw [hmul]; exact hIoc.1, by rw [hmul]; exact hIoc.2⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := Nat.mul_div_cancel' (mem_filter.1 hm₁).2
          have h2 := Nat.mul_div_cancel' (mem_filter.1 hm₂).2
          rw [← h1, ← h2, heq]
        · intro k hk
          have hkf := (mem_filter.1 hk).2
          exact ⟨v * k, mem_filter.2 ⟨mem_Ioc.2 hkf, dvd_mul_right v k⟩, Nat.mul_div_cancel_left k hv_pos⟩
        · intro m₁ hm₁
          have hmul : v * (m₁ / v) = m₁ := Nat.mul_div_cancel' (mem_filter.1 hm₁).2
          have hprod_eq : a₁ * m₁ = Nat.lcm a₁ a₂ * (m₁ / v) := by
            rw [hlcm_eq, mul_assoc, hmul]
          rw [hprod_eq]; push_cast; ring
      calc (∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B, if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0)
          ≤ ∑ m₁ ∈ Ioc A B, (if v ∣ m₁ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0) := Finset.sum_le_sum hm1_term
        _ = ∑ m₁ ∈ (Ioc A B).filter (fun m₁ => v ∣ m₁), (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) := (Finset.sum_filter _ _).symm
        _ = (1 / ((Nat.lcm a₁ a₂ : ℕ) : ℝ)) *
            ∑ k ∈ (Ioc 0 B).filter (fun k => A < v * k ∧ v * k ≤ B), (1 : ℝ) / (k : ℝ) := hsub_k
        _ ≤ (1 / ((Nat.lcm a₁ a₂ : ℕ) : ℝ)) * ((B : ℝ) / (A : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_mult_Ioc_le hA hv_pos) (by positivity)
        _ ≤ (1 / ((Nat.lcm a₁ a₂ : ℕ) : ℝ)) * 16 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by exact_mod_cast hA : (0 : ℝ) < A)]
            exact_mod_cast hB16
        _ = 16 / ((Nat.lcm a₁ a₂ : ℕ) : ℝ) := by ring
    -- Bound `∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm, 1 / lcm(a₁, a₂) ≤ (∑ d ∈ D_sm, 1 / d) ^ 3 ≤ 64 ^ 3`!
    have hlcm_sum : ∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm, (1 : ℝ) / ((Nat.lcm a₁ a₂ : ℕ) : ℝ) ≤ (64 : ℝ) ^ 3 := by
      have htrip : ∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm, (1 : ℝ) / ((Nat.lcm a₁ a₂ : ℕ) : ℝ) ≤
          (∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ)) ^ 3 := by
        let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2), p.2 / Nat.gcd p.1 p.2)
        have hmaps : ∀ p ∈ D_sm ×ˢ D_sm, φ p ∈ (D_sm ×ˢ D_sm) ×ˢ D_sm := by
          intro p hp
          have hp1 := Nat.mem_divisors.1 (mem_product.1 hp).1
          have hp2 := Nat.mem_divisors.1 (mem_product.1 hp).2
          have hg : Nat.gcd p.1 p.2 ∈ D_sm := Nat.mem_divisors.2 ⟨(Nat.gcd_dvd_left p.1 p.2).trans hp1.1, hp1.2⟩
          have hu : p.1 / Nat.gcd p.1 p.2 ∈ D_sm := Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p.1 p.2)).trans hp1.1, hp1.2⟩
          have hv : p.2 / Nat.gcd p.1 p.2 ∈ D_sm := Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (Nat.gcd_dvd_right p.1 p.2)).trans hp2.1, hp2.2⟩
          exact mem_product.2 ⟨mem_product.2 ⟨hg, hu⟩, hv⟩
        have hinj : Set.InjOn φ ((D_sm ×ˢ D_sm : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ _ p₂ _ heq
          have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg (fun z => z.1.1) heq
          have hu : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 := congrArg (fun z => z.1.2) heq
          have hv : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 := congrArg (fun z => z.2) heq
          ext
          · calc p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
                  (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
              _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := by rw [hu, hg]
              _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
          · calc p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
                  (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
              _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := by rw [hv, hg]
              _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        have hval : ∀ p ∈ D_sm ×ˢ D_sm,
            (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) =
            ((1 : ℝ) / ((φ p).1.1 : ℝ) * ((1 : ℝ) / ((φ p).1.2 : ℝ))) * ((1 : ℝ) / ((φ p).2 : ℝ)) := by
          intro p hp
          have hp1_pos : 0 < p.1 := Nat.pos_of_mem_divisors (mem_product.1 hp).1
          have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp1_pos
          have hlcm : Nat.lcm p.1 p.2 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) := by
            have h1 := Nat.gcd_mul_lcm p.1 p.2
            have h2 : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 =
                Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by
              rw [h1]
              have ha := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
              have hb := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
              calc p.1 * p.2 = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) * (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [ha, hb]
                _ = Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by ring
            exact mul_left_cancel₀ hg_pos.ne' h2
          dsimp [φ]; rw [hlcm]; push_cast; ring
        have hcube : (∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ)) ^ 3 =
            ∑ y ∈ (D_sm ×ˢ D_sm) ×ˢ D_sm, ((1 : ℝ) / (y.1.1 : ℝ) * ((1 : ℝ) / (y.1.2 : ℝ))) * ((1 : ℝ) / (y.2 : ℝ)) := by
          have hsq : (∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ)) * (∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ)) =
              ∑ x ∈ D_sm ×ˢ D_sm, (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ)) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
          calc (∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ)) ^ 3
              = ((∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ)) * (∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ))) * (∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ)) := by ring
            _ = (∑ x ∈ D_sm ×ˢ D_sm, (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ))) * (∑ c ∈ D_sm, (1 : ℝ) / (c : ℝ)) := by rw [hsq]
            _ = ∑ y ∈ (D_sm ×ˢ D_sm) ×ˢ D_sm, ((1 : ℝ) / (y.1.1 : ℝ) * ((1 : ℝ) / (y.1.2 : ℝ))) * ((1 : ℝ) / (y.2 : ℝ)) := by
                rw [Finset.sum_mul_sum, ← Finset.sum_product']
        rw [hcube]
        calc ∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm, (1 : ℝ) / ((Nat.lcm a₁ a₂ : ℕ) : ℝ)
            = ∑ p ∈ D_sm ×ˢ D_sm, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) := (Finset.sum_product' _ _ _).symm
          _ = ∑ p ∈ D_sm ×ˢ D_sm, ((1 : ℝ) / ((φ p).1.1 : ℝ) * ((1 : ℝ) / ((φ p).1.2 : ℝ))) * ((1 : ℝ) / ((φ p).2 : ℝ)) :=
              Finset.sum_congr rfl hval
          _ = ∑ y ∈ (D_sm ×ˢ D_sm).image φ, ((1 : ℝ) / (y.1.1 : ℝ) * ((1 : ℝ) / (y.1.2 : ℝ))) * ((1 : ℝ) / (y.2 : ℝ)) :=
              (Finset.sum_image (f := fun y : (ℕ × ℕ) × ℕ => ((1 : ℝ) / (y.1.1 : ℝ) * ((1 : ℝ) / (y.1.2 : ℝ))) * ((1 : ℝ) / (y.2 : ℝ)))
                (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ ∑ y ∈ (D_sm ×ˢ D_sm) ×ˢ D_sm, ((1 : ℝ) / (y.1.1 : ℝ) * ((1 : ℝ) / (y.1.2 : ℝ))) * ((1 : ℝ) / (y.2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps) (fun _ _ _ => by positivity)
      have hD_le64 : ∑ d ∈ D_sm, (1 : ℝ) / (d : ℝ) ≤ 64 := by
        have h1 := sum_inv_smooth_le_exp P hP_prime ℓ
        have hP_sub : P ⊆ Ioc Y₁ (2 * Y₁) := fun p hp => mem_Ioc.2 (hP_bounds p hp)
        have hsumP : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)).trans
            (sum_inv_Ioc_dyadic_le_one (by omega))
        have hexp2 : Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ Real.exp 2 :=
          Real.exp_le_exp.2 (by linarith)
        have he2_le : Real.exp 2 ≤ 64 := by
          have h2 : (2 : ℝ) ≤ log 16 := by
            have h := half_le_log_two
            rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
          calc Real.exp 2 ≤ Real.exp (log 16) := Real.exp_le_exp.2 h2
            _ = 16 := Real.exp_log (by norm_num)
            _ ≤ 64 := by norm_num
        exact h1.trans (hexp2.trans he2_le)
      exact htrip.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hD_le64 3)
    calc ∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm,
          (((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₁)).card : ℝ) *
           ((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₂)).card : ℝ)) *
          (∑ m₁ ∈ Ioc A B, ∑ m₂ ∈ Ioc A B, if a₁ * m₁ = a₂ * m₂ then (1 : ℝ) / ((a₁ * m₁ : ℕ) : ℝ) else 0)
        ≤ ∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm,
          (((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) * (16 / ((Nat.lcm a₁ a₂ : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun a₁ ha₁ => Finset.sum_le_sum fun a₂ ha₂ => ?_
          have hc1 : ((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₁)).card : ℝ) ≤ (Nat.factorial ℓ : ℝ) := by
            exact_mod_cast card_prime_tuples_prod_le_factorial P hP_prime ℓ a₁
          have hc2 : ((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₂)).card : ℝ) ≤ (Nat.factorial ℓ : ℝ) := by
            exact_mod_cast card_prime_tuples_prod_le_factorial P hP_prime ℓ a₂
          have hcmul : (((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₁)).card : ℝ) *
              ((Tup.filter (fun u => ∏ i : Fin ℓ, u i = a₂)).card : ℝ)) ≤ ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact mul_le_mul hcmul (hinner_lcm a₁ ha₁ a₂ ha₂)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
      _ = 16 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 * ∑ a₁ ∈ D_sm, ∑ a₂ ∈ D_sm, (1 : ℝ) / ((Nat.lcm a₁ a₂ : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by ring
      _ ≤ 16 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 * (64 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hlcm_sum (by positivity)
      _ = 16 * (64 : ℝ) ^ 3 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 := by ring
  calc ∑ n ∈ Ioc 0 N_max, ‖a n‖ ^ 2
      ≤ ∑ n ∈ Ioc 0 N_max, (L ^ 2 / Y) * ((cnt n : ℝ) ^ 2 / (n : ℝ)) := Finset.sum_le_sum ha_sq
    _ = (L ^ 2 / Y) * ∑ n ∈ Ioc 0 N_max, ((cnt n : ℝ) ^ 2 / (n : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (L ^ 2 / Y) * (16 * (64 : ℝ) ^ 3 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_cnt (by positivity)
    _ = 16 * (64 : ℝ) ^ 3 * L ^ 2 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 / Y := by ring

/-- Pure prime-power MVT (special case `R(t) = 2^{-it}` of `prime_power_mvt_product`, used to bound `μ(U)`):
if `P ⊆ (Y₁, 2 * Y₁]` are primes (`Y₁ ≥ 2`), `ℓ ≥ 1`, and `Q(t) = ∑_{p ∈ P} p^{-1 - i t}`, then
`∫ t in Icc (-T) T, ‖Q t ^ ℓ‖ ^ 2 ≤ 40 * (T + 2 * (2 * Y₁) ^ ℓ) * (64 * 64^3 * (ℓ!)^2 / Y₁ ^ ℓ)`. -/
theorem prime_power_mvt_pure {Y₁ : ℕ} (hY₁ : 2 ≤ Y₁) {P : Finset ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_bounds : ∀ p ∈ P, Y₁ < p ∧ p ≤ 2 * Y₁)
    {ℓ : ℕ} {T : ℝ} (hT : 0 < T) :
    let Q : ℝ → ℂ := fun t => ∑ p ∈ P, ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    ∫ t in Set.Icc (-T) T, ‖Q t ^ ℓ‖ ^ 2 ≤
      40 * (T + 2 * ((2 * Y₁ : ℕ) : ℝ) ^ ℓ) *
        (64 * (64 : ℝ) ^ 3 * ((Nat.factorial ℓ : ℕ) : ℝ) ^ 2 / ((Y₁ : ℝ) ^ ℓ)) := by
  intro Q
  have h := prime_power_mvt_product hY₁ hP_prime hP_bounds (ℓ := ℓ) (A := 1) (B := 2) le_rfl (by omega)
    (b := fun _ => (2 : ℂ)) (L := 2) (T := T) hT (fun m _ => by simp)
  have hR_norm : ∀ t : ℝ, ‖(∑ m ∈ Ioc (1 : ℕ) 2, (2 : ℂ) * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))))‖ = 1 := by
    intro t
    have hIoc : Ioc (1 : ℕ) 2 = {2} := by ext m; simp only [mem_Ioc, mem_singleton]; omega
    rw [hIoc, Finset.sum_singleton, norm_mul, Complex.norm_ofNat,
      show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-(1 : ℂ) - Complex.I * (t : ℂ)).re = -1 := by simp
    rw [hre, Real.rpow_neg_one]; norm_num
  have hcongr : ∀ t : ℝ, ‖Q t ^ ℓ‖ ^ 2 =
      ‖Q t ^ ℓ * (∑ m ∈ Ioc (1 : ℕ) 2, (2 : ℂ) * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))))‖ ^ 2 := fun t => by
    rw [norm_mul, hR_norm t, mul_one]
  simp_rw [hcongr]
  refine h.trans_eq ?_
  push_cast; ring

/-! ### Section 2: Ramaré Cofactor Decomposition (`ramare_cofactor_decomp`) -/

/-- At most one prime `p > 4 √Y` can divide an integer `n ≤ 16 Y`. -/
lemma card_large_prime_divisors_le_one {Y : ℝ} (hY : 1 ≤ Y) {P_main : Finset ℕ}
    (hP_prime : ∀ p ∈ P_main, p.Prime)
    (hP_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ))
    {n : ℕ} (hn_pos : 0 < n) (hn_hi : (n : ℝ) ≤ 16 * Y) :
    (P_main.filter (fun p => p ∣ n)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun p hp q hq => ?_
  by_contra hne
  have hp_mem := (mem_filter.1 hp).1
  have hq_mem := (mem_filter.1 hq).1
  have hcop : p.Coprime q := (Nat.coprime_primes (hP_prime p hp_mem) (hP_prime q hq_mem)).2 hne
  have hdvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd (mem_filter.1 hp).2 (mem_filter.1 hq).2
  have hle : ((p * q : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn_pos hdvd
  have hp4 : 4 * √Y < (p : ℝ) := hP_lo p hp_mem
  have hq4 : 4 * √Y < (q : ℝ) := hP_lo q hq_mem
  have hmul : 16 * Y < (p : ℝ) * (q : ℝ) := by
    have hsq : (4 * √Y) * (4 * √Y) = 16 * Y := by
      rw [show (4 * √Y) * (4 * √Y) = 16 * (√Y ^ 2) by ring, Real.sq_sqrt (by linarith)]
    rw [← hsq]
    exact mul_lt_mul'' hp4 hq4 (by positivity) (by positivity)
  rw [Nat.cast_mul] at hle
  linarith

/-- Elementary tail bound `∑_{q ∈ Ioc P N} 1 / q^2 ≤ 1 / P` for `1 ≤ P`. -/
lemma sum_inv_sq_Ioc_le {P N : ℕ} (hP : 1 ≤ P) :
    ∑ q ∈ Ioc P N, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  by_cases hPN : N ≤ P
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hPN
  have htele : ∀ M : ℕ, P ≤ M → ∑ q ∈ Ioc P M, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) =
      1 / (P : ℝ) - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Ioc P (m + 1) = insert (m + 1) (Ioc P m) by ext x; simp only [mem_Ioc, mem_insert]; omega,
        Finset.sum_insert (by simp only [mem_Ioc]; omega), ih, Nat.add_sub_cancel]; ring
  calc ∑ q ∈ Ioc P N, (1 : ℝ) / (q : ℝ) ^ 2
      ≤ ∑ q ∈ Ioc P N, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq_gt : P < q := (mem_Ioc.1 hq).1
        have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        rw [div_sub_div _ _ hq1_pos.ne' hq_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]; nlinarith
    _ = 1 / (P : ℝ) - 1 / (N : ℝ) := htele N hPN.le
    _ ≤ 1 / (P : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma continuous_sum_finset_mr {α : Type*} [DecidableEq α] {G : Type*} [NormedAddCommGroup G]
    (s : Finset α) (f : α → ℝ → G) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert has
    rw [this]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma integrableOn_sum_finset_mr {E : Set ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) E) : IntegrableOn (fun t => ∑ i ∈ s, f i t) E := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert has
    rw [this]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma setIntegral_sum_finset_mr {E : Set ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) E) :
    ∫ t in E, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in E, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert has
    rw [this, integral_add (hf a (mem_insert_self a s))
      (integrableOn_sum_finset_mr s f fun i hi => hf i (mem_insert_of_mem hi)),
      ih (fun i hi => hf i (mem_insert_of_mem hi)), Finset.sum_insert has]

private lemma continuous_dirichlet_poly_mr (s : Finset ℕ) (g : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ n ∈ s, g n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) := by
  refine continuous_sum_finset_mr s (fun n t => g n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) fun n _ => ?_
  refine Continuous.mul continuous_const ?_
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.cast_zero]
    have h0 : (fun t : ℝ => ((0 : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) = fun _ => 0 := by
      ext t; refine Complex.zero_cpow ?_
      intro h; have := congrArg Complex.re h; simp at this
    rw [h0]; exact continuous_const
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hcpow : (fun t : ℝ => ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) =
        fun t : ℝ => Complex.exp ((-(1 : ℂ) - Complex.I * (t : ℂ)) * ((log (n : ℝ) : ℝ) : ℂ)) := by
      ext t; rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, mul_comm]
    rw [hcpow]; fun_prop

/-- **Ramaré Cofactor Decomposition on any measurable subset `E ⊆ [-T, T]`**:
Decomposes `D_S(t) = ∑_{n ∈ (Y/2, 4Y]} c_S(n) n^{-1-it}` (where `c_S(n)` sums `z(p)` over `p ∈ P_main`
with `p ∣ n`, `S_other (n / p)`, and `∃ q ∈ primes_PQ, q ∣ (n / p)`) into
`∑_{v ∈ I_v} Q_v(t) * R_v(t)` plus boundary and squareful errors bounded in `L²([-T, T])` by
`10^6 * L² * (1 / H_step + 1 / P)`. -/
theorem ramare_cofactor_decomp
    {Y L T P Q : ℝ} (hY : 64 ≤ Y) (hL : 0 ≤ L) (hT_pos : 0 < T) (hT_le : T ≤ Y)
    (hP2 : 2 ≤ P) (hPQ : P < Q) (hQ_le : Q ≤ 2 * √Y)
    {H_step : ℕ} (hH : 4 ≤ H_step) (hHY : (H_step : ℝ) ≤ Y)
    {P_main : Finset ℕ} (hPm_prime : ∀ p ∈ P_main, p.Prime)
    (hPm_lo : ∀ p ∈ P_main, 4 * √Y < (p : ℝ))
    {z : ℕ → ℝ} (hz : ∀ p ∈ P_main, |z p| ≤ L)
    (S_other : ℕ → Prop) [DecidablePred S_other]
    (hS_inv : ∀ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ => P < (q : ℝ)),
      ∀ m : ℕ, S_other (q * m) ↔ S_other m)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc (-T) T) :
    let primes_PQ : Finset ℕ := (Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ => P < (q : ℝ))
    let S : ℕ → Prop := fun k => S_other k ∧ ∃ q ∈ primes_PQ, q ∣ k
    let c_S : ℕ → ℂ := fun n =>
      ∑ p ∈ P_main, if p ∣ n ∧ S (n / p) then (z p : ℂ) else 0
    let D_S : ℝ → ℂ := fun t =>
      ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊, c_S n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    let I_v : Finset ℕ := Icc ⌊(H_step : ℝ) * log P⌋₊ ⌊(H_step : ℝ) * log Q⌋₊
    let P_v : ℕ → Finset ℕ := fun v =>
      primes_PQ.filter (fun q => Real.exp ((v : ℝ) / (H_step : ℝ)) < (q : ℝ) ∧
        (q : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / (H_step : ℝ)))
    let Q_v : ℕ → ℝ → ℂ := fun v t =>
      ∑ q ∈ P_v v, ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    let b_m : ℕ → ℂ := fun m =>
      ∑ p ∈ P_main, if p ∣ m ∧ S_other (m / p)
        then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (m / p))).card + 1 : ℕ) : ℂ)
        else 0
    let R_v : ℕ → ℝ → ℂ := fun v t =>
      ∑ m ∈ Ioc ⌊Y / (2 * Real.exp ((v : ℝ) / (H_step : ℝ)))⌋₊ ⌊4 * Y / Real.exp ((v : ℝ) / (H_step : ℝ))⌋₊,
        b_m m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    ∫ t in E, ‖D_S t‖ ^ 2 ≤
      2 * (I_v.card : ℝ) * (∑ v ∈ I_v, ∫ t in E, ‖Q_v v t * R_v v t‖ ^ 2) +
      10 ^ 6 * L ^ 2 * (1 / (H_step : ℝ) + 1 / P) := by
  intro primes_PQ S c_S D_S I_v P_v Q_v b_m R_v
  have hH_pos : (0 : ℝ) < H_step := by exact_mod_cast (by omega : 0 < H_step)
  have hP_pos : 0 < P := by linarith
  have hQ_pos : 0 < Q := by linarith
  -- Step 1: Write `∑ v ∈ I_v, Q_v v t * R_v v t` as a single Dirichlet polynomial `∑ n ∈ Ioc 0 N_max, c_QR n * n^{-1-it}`
  -- where `N_max := ⌊16 * Y⌋₊` (since `e^{1/H} ≤ e^{1/4} ≤ 2`, `q * m ≤ 4 Y * e^{1/H} ≤ 8 Y ≤ 16 Y`)!
  have heH_le2 : Real.exp (1 / (H_step : ℝ)) ≤ 2 := by
    have h14 : 1 / (H_step : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hH)
    have hlog2 : (1 : ℝ) / 4 ≤ log 2 := by linarith [half_le_log_two]
    calc Real.exp (1 / (H_step : ℝ)) ≤ Real.exp (log 2) := Real.exp_le_exp.2 (h14.trans hlog2)
      _ = 2 := Real.exp_log (by norm_num)
  have heH_sub : Real.exp (1 / (H_step : ℝ)) - 1 ≤ 2 / (H_step : ℝ) := by
    have h14 : 1 / (H_step : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hH)
    have h := Real.exp_bound (x := 1 / (H_step : ℝ)) (by rw [abs_of_pos (by positivity)]; linarith) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (H_step : ℝ))] at h
    have habs := (abs_le.1 h).2
    have hsq : (1 / (H_step : ℝ)) ^ 2 ≤ 1 / (H_step : ℝ) := by
      have h1 : (1 / (H_step : ℝ)) ≤ 1 := by linarith
      nlinarith [show (0 : ℝ) ≤ 1 / (H_step : ℝ) by positivity]
    have hcoeff : (1 / (H_step : ℝ)) ^ 2 * ((2 + 1 : ℝ) / (2 * 2)) ≤ 1 / (H_step : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ 1 / (H_step : ℝ) by positivity]
    have h2eq : 2 / (H_step : ℝ) = 1 / (H_step : ℝ) + 1 / (H_step : ℝ) := by ring
    linarith
  set N_max : ℕ := ⌊4 * Y * Real.exp (1 / (H_step : ℝ))⌋₊
  have hNmax_le8Y : (N_max : ℝ) ≤ 8 * Y :=
    (Nat.floor_le (by positivity)).trans (by linarith [mul_le_mul_of_nonneg_left heH_le2 (by positivity : 0 ≤ 4 * Y)])
  have hNmax_le16Y : (N_max : ℝ) ≤ 16 * Y := by linarith
  -- Disjointness & cover of `primes_PQ` by `P_v v` (`v ∈ I_v`)!
  have hPv_cover : ∀ q ∈ primes_PQ, ∃! v ∈ I_v, q ∈ P_v v := by
    intro q hq
    have hq_gtP : P < (q : ℝ) := (mem_filter.1 hq).2
    have hq_leQ : (q : ℝ) ≤ Q := by
      have h1 : q ≤ ⌊Q⌋₊ := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).1
      exact (by exact_mod_cast h1 : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans (Nat.floor_le hQ_pos.le)
    -- Let `v := ⌈H_step * log q⌉₊ - 1` (unique integer with `v < H_step * log q ≤ v + 1`)!
    have hlog_gt : (H_step : ℝ) * log P < (H_step : ℝ) * log (q : ℝ) :=
      mul_lt_mul_of_pos_left (Real.log_lt_log hP_pos hq_gtP) hH_pos
    have hlog_le : (H_step : ℝ) * log (q : ℝ) ≤ (H_step : ℝ) * log Q :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hq_leQ) hH_pos.le
    have hlogP_pos : 0 < (H_step : ℝ) * log P :=
      mul_pos hH_pos (Real.log_pos (by linarith))
    set v : ℕ := ⌈(H_step : ℝ) * log (q : ℝ)⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈(H_step : ℝ) * log (q : ℝ)⌉₊ := by
      have : 0 < (H_step : ℝ) * log (q : ℝ) := lt_trans hlogP_pos hlog_gt
      exact Nat.ceil_pos.2 this
    have hv_lt : (v : ℝ) < (H_step : ℝ) * log (q : ℝ) := by
      dsimp [v]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have h := Nat.ceil_lt_add_one (lt_trans hlogP_pos hlog_gt).le
      linarith
    have hv_ge : (H_step : ℝ) * log (q : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by
      dsimp [v]; rw [Nat.sub_add_cancel hceil_pos]; exact Nat.le_ceil _
    have hv_in : v ∈ I_v := by
      refine mem_Icc.2 ⟨?_, ?_⟩
      · have h1 : (⌊(H_step : ℝ) * log P⌋₊ : ℝ) ≤ (H_step : ℝ) * log P := Nat.floor_le hlogP_pos.le
        have h2 : (⌊(H_step : ℝ) * log P⌋₊ : ℝ) < ((v + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hlog_gt hv_ge)
        have h3 : ⌊(H_step : ℝ) * log P⌋₊ < v + 1 := by exact_mod_cast h2
        omega
      · exact (Nat.le_floor_iff (mul_nonneg hH_pos.le (Real.log_nonneg (by linarith)))).2 (hv_lt.le.trans hlog_le)
    have hq_in : q ∈ P_v v := by
      refine mem_filter.2 ⟨hq, ?_, ?_⟩
      · rw [← Real.lt_log_iff_exp_lt (by linarith), div_lt_iff₀ hH_pos]; linarith
      · rw [← Real.log_le_iff_le_exp (by linarith), le_div_iff₀ hH_pos]; linarith
    refine ⟨v, ⟨hv_in, hq_in⟩, ?_⟩
    intro v' ⟨_, hq'⟩
    have h1 := (mem_filter.1 hq').2.1
    have h2 := (mem_filter.1 hq').2.2
    rw [← Real.lt_log_iff_exp_lt (by linarith), div_lt_iff₀ hH_pos] at h1
    rw [← Real.log_le_iff_le_exp (by linarith), le_div_iff₀ hH_pos] at h2
    have hlt1 : (v' : ℝ) < ((v + 1 : ℕ) : ℝ) := by linarith
    have hlt2 : (v : ℝ) < ((v' + 1 : ℕ) : ℝ) := by linarith
    have hnat1 : v' < v + 1 := by exact_mod_cast hlt1
    have hnat2 : v < v' + 1 := by exact_mod_cast hlt2
    omega
  -- Define `M_lo v`, `M_hi v`, and the combined coefficient `c_QR n` of `∑ v ∈ I_v, Q_v v t * R_v v t`!
  let M_lo : ℕ → ℕ := fun v => ⌊Y / (2 * Real.exp ((v : ℝ) / (H_step : ℝ)))⌋₊
  let M_hi : ℕ → ℕ := fun v => ⌊4 * Y / Real.exp ((v : ℝ) / (H_step : ℝ))⌋₊
  let c_QR : ℕ → ℂ := fun n =>
    ∑ v ∈ I_v, ∑ q ∈ P_v v, if q ∣ n ∧ n / q ∈ Ioc (M_lo v) (M_hi v) then b_m (n / q) else 0
  have hQR_support : ∀ v ∈ I_v, ∀ q ∈ P_v v, ∀ m ∈ Ioc (M_lo v) (M_hi v),
      ⌊Y / 2⌋₊ < q * m ∧ q * m ≤ N_max := by
    intro v _ q hq m hm
    have hq1 := (mem_filter.1 hq).2.1
    have hq2 := (mem_filter.1 hq).2.2
    have hm1 : Y / (2 * Real.exp ((v : ℝ) / (H_step : ℝ))) < (m : ℝ) := (Nat.floor_lt (by positivity)).1 (mem_Ioc.1 hm).1
    have hm2 : (m : ℝ) ≤ 4 * Y / Real.exp ((v : ℝ) / (H_step : ℝ)) :=
      (by exact_mod_cast (mem_Ioc.1 hm).2 : (m : ℝ) ≤ (M_hi v : ℝ)).trans (Nat.floor_le (by positivity))
    constructor
    · refine (Nat.floor_lt (by positivity)).2 ?_
      rw [Nat.cast_mul]
      have hprod : Y / 2 < (q : ℝ) * (m : ℝ) := by
        have h := mul_lt_mul'' hq1 hm1 (Real.exp_pos _).le (by positivity)
        have heq : Real.exp ((v : ℝ) / (H_step : ℝ)) * (Y / (2 * Real.exp ((v : ℝ) / (H_step : ℝ)))) = Y / 2 := by
          field_simp [(Real.exp_pos _).ne']
        rwa [heq] at h
      exact hprod
    · refine (Nat.le_floor_iff (by positivity)).2 ?_
      rw [Nat.cast_mul]
      have hprod : (q : ℝ) * (m : ℝ) ≤ 4 * Y * Real.exp (1 / (H_step : ℝ)) := by
        have h := mul_le_mul hq2 hm2 (Nat.cast_nonneg m) (Real.exp_pos _).le
        have heq : Real.exp (((v + 1 : ℕ) : ℝ) / (H_step : ℝ)) * (4 * Y / Real.exp ((v : ℝ) / (H_step : ℝ))) =
            4 * Y * Real.exp (1 / (H_step : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
          field_simp [(Real.exp_pos _).ne']
        rwa [heq] at h
      exact hprod
  have hQR_eq : ∀ t : ℝ, ∑ v ∈ I_v, Q_v v t * R_v v t =
      ∑ n ∈ Ioc ⌊Y / 2⌋₊ N_max, c_QR n * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
    intro t
    have hterm : ∀ v ∈ I_v, Q_v v t * R_v v t =
        ∑ n ∈ Ioc ⌊Y / 2⌋₊ N_max,
          (∑ q ∈ P_v v, if q ∣ n ∧ n / q ∈ Ioc (M_lo v) (M_hi v) then b_m (n / q) else 0) *
          ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      intro v hv
      dsimp [Q_v, R_v]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hmaps : ∀ x ∈ P_v v ×ˢ Ioc (M_lo v) (M_hi v), x.1 * x.2 ∈ Ioc ⌊Y / 2⌋₊ N_max := fun x hx =>
        mem_Ioc.2 (hQR_support v hv x.1 (mem_product.1 hx).1 x.2 (mem_product.1 hx).2)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_mul]
      have hite_push : (∑ q ∈ P_v v, (if q ∣ n ∧ n / q ∈ Ioc (M_lo v) (M_hi v) then b_m (n / q) else 0) *
            ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) =
          ∑ q ∈ P_v v, if q ∣ n ∧ n / q ∈ Ioc (M_lo v) (M_hi v)
            then b_m (n / q) * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) else 0 :=
        Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [hite_push, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        have hxP := (mem_product.1 (mem_filter.1 hx).1).1
        have hxM := (mem_product.1 (mem_filter.1 hx).1).2
        have hxeq : x.1 * x.2 = n := (mem_filter.1 hx).2
        have hq_pos : 0 < x.1 := (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hxP).1).1).2.pos
        refine mem_filter.2 ⟨hxP, ⟨x.2, hxeq.symm⟩, ?_⟩
        rwa [← hxeq, Nat.mul_div_cancel_left _ hq_pos]
      · intro x hx y hy heq
        have hq_pos : 0 < x.1 := (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 (mem_product.1 (mem_filter.1 hx).1).1).1).1).2.pos
        have h1 : x.1 * x.2 = n := (mem_filter.1 hx).2
        have h2 : y.1 * y.2 = n := (mem_filter.1 hy).2
        ext
        · exact heq
        · rw [heq] at h1; exact mul_left_cancel₀ (heq ▸ hq_pos.ne') (h1.trans h2.symm)
      · intro q hq
        have hqP := (mem_filter.1 hq).1
        have hdvd := (mem_filter.1 hq).2.1
        have hm := (mem_filter.1 hq).2.2
        exact ⟨(q, n / q), mem_filter.2 ⟨mem_product.2 ⟨hqP, hm⟩, Nat.mul_div_cancel' hdvd⟩, rfl⟩
      · intro x hx
        have hxP := (mem_product.1 (mem_filter.1 hx).1).1
        have hxeq : x.1 * x.2 = n := (mem_filter.1 hx).2
        have hq_pos : 0 < x.1 := (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hxP).1).1).2.pos
        have hm_pos : 0 < x.2 := by
          have := (mem_Ioc.1 hn).1; by_contra h0; push Not at h0
          have : x.2 = 0 := by omega
          rw [this, mul_zero] at hxeq; omega
        have hdiv : n / x.1 = x.2 := by rw [← hxeq, Nat.mul_div_cancel_left _ hq_pos]
        rw [hdiv, ← hxeq, Nat.cast_mul,
          show (x.1 : ℂ) = ((x.1 : ℝ) : ℂ) by norm_cast,
          show (x.2 : ℂ) = ((x.2 : ℝ) : ℂ) by norm_cast,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => by dsimp [c_QR]; rw [Finset.sum_mul]
  -- Step 2: Uniform pointwise bound `‖c_S n‖ ≤ L` and `‖c_QR n‖ ≤ L` for every `n ∈ Ioc ⌊Y / 2⌋₊ N_max`,
  -- AND exact agreement `c_S n = c_QR n` whenever `n ∈ Ioc ⌊(Y / 2) * e^{1/H}⌋₊ ⌊4 * Y⌋₊` and `∀ q ∈ primes_PQ, ¬ q^2 ∣ n`!
  have hcS_le : ∀ n ∈ Ioc ⌊Y / 2⌋₊ N_max, ‖c_S n‖ ≤ L := by
    intro n hn
    have hn_pos : 0 < n := by have := (mem_Ioc.1 hn).1; omega
    have hn_hi : (n : ℝ) ≤ 16 * Y :=
      (by exact_mod_cast (mem_Ioc.1 hn).2 : (n : ℝ) ≤ (N_max : ℝ)).trans hNmax_le16Y
    have hcard := card_large_prime_divisors_le_one (by linarith : 1 ≤ Y) hPm_prime hPm_lo hn_pos hn_hi
    dsimp [c_S]
    rw [← Finset.sum_filter]
    calc ‖∑ p ∈ P_main.filter (fun p => p ∣ n ∧ S (n / p)), (z p : ℂ)‖
        ≤ ∑ p ∈ P_main.filter (fun p => p ∣ n ∧ S (n / p)), ‖(z p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_main.filter (fun p => p ∣ n ∧ S (n / p)), L := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hz p (mem_filter.1 hp).1
      _ = ((P_main.filter (fun p => p ∣ n ∧ S (n / p))).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right (by
          have hsub : P_main.filter (fun p => p ∣ n ∧ S (n / p)) ⊆ P_main.filter (fun p => p ∣ n) :=
            fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans hcard) hL
      _ = L := one_mul L
  -- For any `n ∈ Ioc ⌊Y / 2⌋₊ N_max` and `q ∈ primes_PQ` with `q ∣ n`, `q < p` for every `p ∈ P_main`,
  -- so `p ∣ (n / q) ↔ p ∣ n` and `(n / q) / p = (n / p) / q`!
  have hqp_lt : ∀ q ∈ primes_PQ, ∀ p ∈ P_main, q < p := by
    intro q hq p hp
    have hq_le : (q : ℝ) ≤ 2 * √Y :=
      ((by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hq).1).1 : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans
        (Nat.floor_le hQ_pos.le)).trans hQ_le
    have hp_gt : 4 * √Y < (p : ℝ) := hPm_lo p hp
    have hlt : (q : ℝ) < (p : ℝ) := by linarith [Real.sqrt_nonneg Y]
    exact_mod_cast hlt
  have hbm_le : ∀ n ∈ Ioc ⌊Y / 2⌋₊ N_max, ∀ q ∈ primes_PQ, q ∣ n →
      ‖b_m (n / q)‖ ≤ L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ) := by
    intro n hn q hq hqn
    have hn_pos : 0 < n := by have := (mem_Ioc.1 hn).1; omega
    have hq_pos : 0 < q := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2.pos
    have hnq_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hqn) hq_pos
    have hnq_hi : ((n / q : ℕ) : ℝ) ≤ 16 * Y :=
      (by exact_mod_cast Nat.div_le_self n q : ((n / q : ℕ) : ℝ) ≤ (n : ℝ)).trans
        ((by exact_mod_cast (mem_Ioc.1 hn).2 : (n : ℝ) ≤ (N_max : ℝ)).trans hNmax_le16Y)
    have hcard_p := card_large_prime_divisors_le_one (by linarith : 1 ≤ Y) hPm_prime hPm_lo hnq_pos hnq_hi
    -- Show `#(primes_PQ | r ∣ n) ≤ #(primes_PQ | r ∣ (n / q) / p) + 1` for every `p ∈ P_main`!
    have homega_le : ∀ p ∈ P_main, p ∣ (n / q) →
        (primes_PQ.filter (fun r => r ∣ n)).card ≤
        (primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 := by
      intro p hp hpnq
      have hsub : primes_PQ.filter (fun r => r ∣ n) ⊆
          insert q (primes_PQ.filter (fun r => r ∣ (n / q) / p)) := by
        intro r hr
        have hr_mem := (mem_filter.1 hr).1
        have hr_dvd := (mem_filter.1 hr).2
        by_cases hrq : r = q
        · subst hrq; exact mem_insert_self r _
        · refine mem_insert_of_mem (mem_filter.2 ⟨hr_mem, ?_⟩)
          have hr_prime := (Nat.mem_primesLE.1 (mem_filter.1 hr_mem).1).2
          have hq_prime := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2
          have hp_prime := hPm_prime p hp
          have hcop_rq : r.Coprime q := (Nat.coprime_primes hr_prime hq_prime).2 hrq
          have hcop_rp : r.Coprime p := (Nat.coprime_primes hr_prime hp_prime).2 (ne_of_lt (hqp_lt r hr_mem p hp))
          have hdvd_nq : r ∣ n / q := by
            have hmul : r ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
            exact hcop_rq.dvd_of_dvd_mul_left hmul
          have hmul2 : r ∣ p * ((n / q) / p) := by rwa [Nat.mul_div_cancel' hpnq]
          exact hcop_rp.dvd_of_dvd_mul_left hmul2
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hω_pos : (0 : ℝ) < ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨q, mem_filter.2 ⟨hq, hqn⟩⟩
    dsimp [b_m]
    rw [← Finset.sum_filter]
    calc ‖∑ p ∈ P_main.filter (fun p => p ∣ (n / q) ∧ S_other ((n / q) / p)),
            (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)‖
        ≤ ∑ p ∈ P_main.filter (fun p => p ∣ (n / q) ∧ S_other ((n / q) / p)),
            ‖(z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_main.filter (fun p => p ∣ (n / q) ∧ S_other ((n / q) / p)),
            (L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_mem := (mem_filter.1 hp).1
          have hpnq := (mem_filter.1 hp).2.1
          rw [norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
          exact div_le_div₀ hL (hz p hp_mem) hω_pos (by exact_mod_cast homega_le p hp_mem hpnq)
      _ = ((P_main.filter (fun p => p ∣ (n / q) ∧ S_other ((n / q) / p))).card : ℝ) *
            (L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : P_main.filter (fun p => p ∣ (n / q) ∧ S_other ((n / q) / p)) ⊆
              P_main.filter (fun p => p ∣ (n / q)) :=
            fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans hcard_p
      _ = L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ) := one_mul _
  -- Collapse `c_QR n` from `∑ v ∈ I_v, ∑ q ∈ P_v v` to `∑ q ∈ primes_PQ` (using `hPv_cover`!)
  have hcQR_le : ∀ n ∈ Ioc ⌊Y / 2⌋₊ N_max, ‖c_QR n‖ ≤ L := by
    intro n hn
    have hdisj_v : (I_v : Set ℕ).PairwiseDisjoint P_v := by
      intro v₁ hv₁ v₂ hv₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      have huniq := (hPv_cover q (mem_filter.1 hq1).1).choose_spec.2
      have h1 := huniq v₁ ⟨Finset.mem_coe.1 hv₁, hq1⟩
      have h2 := huniq v₂ ⟨Finset.mem_coe.1 hv₂, hq2⟩
      exact hne (h1.trans h2.symm)
    have hbiU_eq : I_v.biUnion P_v = primes_PQ := by
      ext q; simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨_, _, hq⟩; exact (mem_filter.1 hq).1
      · intro hq; obtain ⟨v, ⟨hv, hqv⟩, _⟩ := hPv_cover q hq; exact ⟨v, hv, hqv⟩
    calc ‖c_QR n‖
        ≤ ∑ v ∈ I_v, ∑ q ∈ P_v v,
            ‖if q ∣ n ∧ n / q ∈ Ioc (M_lo v) (M_hi v) then b_m (n / q) else 0‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ v ∈ I_v, ∑ q ∈ P_v v,
            if q ∣ n then L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ) else 0 := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun q hq => ?_
          by_cases h1 : q ∣ n
          · by_cases h2 : n / q ∈ Ioc (M_lo v) (M_hi v)
            · simp only [h1, h2, and_self, ite_true]; exact hbm_le n hn q (mem_filter.1 hq).1 h1
            · simp only [h1, h2, and_false, ite_false, ite_true, norm_zero]; positivity
          · simp only [h1, false_and, ite_false, norm_zero, le_rfl]
      _ = ∑ q ∈ primes_PQ, if q ∣ n then L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ) else 0 := by
          rw [← hbiU_eq, Finset.sum_biUnion hdisj_v]
      _ = ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ) *
            (L / ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ L := by
          by_cases h0 : (primes_PQ.filter (fun r => r ∣ n)).card = 0
          · simp [h0, hL]
          · have hpos : (0 : ℝ) < ((primes_PQ.filter (fun r => r ∣ n)).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
            rw [mul_div_cancel₀ _ hpos.ne']
  -- Exact equality `c_S n = c_QR n` in the interior squarefree region!
  have hc_agree : ∀ n ∈ Ioc ⌊(Y / 2) * Real.exp (1 / (H_step : ℝ))⌋₊ ⌊4 * Y⌋₊,
      (∀ q ∈ primes_PQ, ¬ q ^ 2 ∣ n) → c_S n = c_QR n := by
    intro n hn hsqf
    have hn_gt : (Y / 2) * Real.exp (1 / (H_step : ℝ)) < (n : ℝ) :=
      (Nat.floor_lt (by positivity)).1 (mem_Ioc.1 hn).1
    have hn_le : (n : ℝ) ≤ 4 * Y :=
      (by exact_mod_cast (mem_Ioc.1 hn).2 : (n : ℝ) ≤ (⌊4 * Y⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hdisj_v : (I_v : Set ℕ).PairwiseDisjoint P_v := by
      intro v₁ hv₁ v₂ hv₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      have huniq := (hPv_cover q (mem_filter.1 hq1).1).choose_spec.2
      exact hne ((huniq v₁ ⟨Finset.mem_coe.1 hv₁, hq1⟩).trans (huniq v₂ ⟨Finset.mem_coe.1 hv₂, hq2⟩).symm)
    have hbiU_eq : I_v.biUnion P_v = primes_PQ := by
      ext q; simp only [Finset.mem_biUnion]
      exact ⟨fun ⟨_, _, hq⟩ => (mem_filter.1 hq).1, fun hq => by obtain ⟨v, ⟨hv, hqv⟩, _⟩ := hPv_cover q hq; exact ⟨v, hv, hqv⟩⟩
    -- For every `v ∈ I_v` and `q ∈ P_v v` dividing `n`, `n / q ∈ Ioc (M_lo v) (M_hi v)` automatically!
    have hmem_Ioc_nq : ∀ v ∈ I_v, ∀ q ∈ P_v v, q ∣ n → n / q ∈ Ioc (M_lo v) (M_hi v) := by
      intro v _ q hq hqn
      have hq_pos : 0 < q := (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hq).1).1).2.pos
      have hq1 := (mem_filter.1 hq).2.1
      have hq2 := (mem_filter.1 hq).2.2
      have hnq_eq : ((n / q : ℕ) : ℝ) = (n : ℝ) / (q : ℝ) := Nat.cast_div hqn (by positivity)
      refine mem_Ioc.2 ⟨(Nat.floor_lt (by positivity)).2 ?_, (Nat.le_floor_iff (by positivity)).2 ?_⟩
      · rw [hnq_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < q)]
        have h1 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ Y / (2 * Real.exp ((v : ℝ) / (H_step : ℝ))))
        have heq : Y / (2 * Real.exp ((v : ℝ) / (H_step : ℝ))) * Real.exp (((v + 1 : ℕ) : ℝ) / (H_step : ℝ)) =
            (Y / 2) * Real.exp (1 / (H_step : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
          field_simp [(Real.exp_pos _).ne']
        linarith
      · rw [hnq_eq, div_le_iff₀ (by positivity : (0 : ℝ) < q)]
        have h1 := mul_le_mul_of_nonneg_left hq1.le (by positivity : 0 ≤ 4 * Y / Real.exp ((v : ℝ) / (H_step : ℝ)))
        have heq : 4 * Y / Real.exp ((v : ℝ) / (H_step : ℝ)) * Real.exp ((v : ℝ) / (H_step : ℝ)) = 4 * Y := by
          field_simp [(Real.exp_pos _).ne']
        linarith
    have hcQR_rew : c_QR n = ∑ q ∈ primes_PQ, if q ∣ n then b_m (n / q) else 0 := by
      dsimp [c_QR]
      have h1 : ∀ v ∈ I_v, (∑ q ∈ P_v v, if q ∣ n ∧ n / q ∈ Ioc (M_lo v) (M_hi v) then b_m (n / q) else 0) =
          ∑ q ∈ P_v v, if q ∣ n then b_m (n / q) else 0 := fun v hv =>
        Finset.sum_congr rfl fun q hq => by
          by_cases hqn : q ∣ n
          · simp only [hqn, hmem_Ioc_nq v hv q hq hqn, and_self, ite_true]
          · simp only [hqn, false_and, ite_false]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion hdisj_v, hbiU_eq]
    rw [hcQR_rew]
    -- Swap `∑ q ∈ primes_PQ` and `∑ p ∈ P_main`!
    have hswap : (∑ q ∈ primes_PQ, if q ∣ n then b_m (n / q) else 0) =
        ∑ p ∈ P_main, ∑ q ∈ primes_PQ,
          if q ∣ n ∧ p ∣ (n / q) ∧ S_other ((n / q) / p)
          then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)
          else 0 := by
      have h1 : ∀ q ∈ primes_PQ, (if q ∣ n then b_m (n / q) else 0) =
          ∑ p ∈ P_main, if q ∣ n ∧ p ∣ (n / q) ∧ S_other ((n / q) / p)
            then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)
            else 0 := fun q _ => by
        by_cases hqn : q ∣ n
        · simp only [hqn, true_and, ite_true, b_m]
        · simp only [hqn, false_and, ite_false, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hswap]; dsimp [c_S]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hpn : p ∣ n
    · have hp_prime := hPm_prime p hp
      have hinner_eq : ∀ q ∈ primes_PQ,
          (if q ∣ n ∧ p ∣ (n / q) ∧ S_other ((n / q) / p)
            then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)
            else 0) =
          if q ∣ (n / p) ∧ S_other (n / p)
          then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / p))).card : ℕ) : ℂ)
          else 0 := by
        intro q hq
        have hq_prime := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2
        have hcop_qp : q.Coprime p := (Nat.coprime_primes hq_prime hp_prime).2 (ne_of_lt (hqp_lt q hq p hp))
        have hiff1 : (q ∣ n ∧ p ∣ (n / q)) ↔ q ∣ (n / p) := by
          constructor
          · rintro ⟨hqn, hpnq⟩
            have hmul : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
            exact hcop_qp.dvd_of_dvd_mul_left hmul
          · intro hqnp
            have hqn : q ∣ n := hqnp.trans (Nat.div_dvd_of_dvd hpn)
            have hmul : p ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
            exact ⟨hqn, hcop_qp.symm.dvd_of_dvd_mul_left hmul⟩
        by_cases hqnp : q ∣ (n / p)
        · have hqp_both := hiff1.2 hqnp
          have hdiv_comm : (n / q) / p = (n / p) / q := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
          have hS_iff : S_other ((n / q) / p) ↔ S_other (n / p) := by
            rw [hdiv_comm, ← hS_inv q hq ((n / p) / q), Nat.mul_div_cancel' hqnp]
          have hq_not_dvd : ¬ q ∣ (n / p) / q := by
            intro hqq
            have hq2_np : q ^ 2 ∣ n / p := by
              rw [sq, ← Nat.mul_div_cancel' hqnp]
              exact mul_dvd_mul_left q hqq
            exact hsqf q hq (hq2_np.trans (Nat.div_dvd_of_dvd hpn))
          have hfilter_eq : primes_PQ.filter (fun r => r ∣ (n / p)) =
              insert q (primes_PQ.filter (fun r => r ∣ (n / q) / p)) := by
            rw [hdiv_comm]; ext r; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨hr, hr_dvd⟩
              by_cases hrq : r = q
              · exact Or.inl hrq
              · refine Or.inr ⟨hr, ?_⟩
                have hr_prime := (Nat.mem_primesLE.1 (mem_filter.1 hr).1).2
                have hcop_rq : r.Coprime q := (Nat.coprime_primes hr_prime hq_prime).2 hrq
                have hmul : r ∣ q * ((n / p) / q) := by rwa [Nat.mul_div_cancel' hqnp]
                exact hcop_rq.dvd_of_dvd_mul_left hmul
            · rintro (rfl | ⟨hr, hr_dvd⟩)
              · exact ⟨hq, hqnp⟩
              · exact ⟨hr, hr_dvd.trans (Nat.div_dvd_of_dvd hqnp)⟩
          have hq_not_mem : q ∉ primes_PQ.filter (fun r => r ∣ (n / q) / p) := by
            rw [hdiv_comm, mem_filter]; exact fun h => hq_not_dvd h.2
          have hcard_eq : (primes_PQ.filter (fun r => r ∣ (n / p))).card =
              (primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 := by
            rw [hfilter_eq, Finset.card_insert_of_notMem hq_not_mem]
          simp only [hqp_both.1, hqp_both.2, hqnp, true_and, hS_iff, hcard_eq]
        · have hnot : ¬ (q ∣ n ∧ p ∣ (n / q)) := fun h => hqnp (hiff1.1 h)
          have hlhs0 : ¬ (q ∣ n ∧ p ∣ (n / q) ∧ S_other ((n / q) / p)) := fun ⟨h1, h2, _⟩ => hnot ⟨h1, h2⟩
          simp only [hlhs0, hqnp, false_and, ite_false]
      have hsum_eq : (∑ q ∈ primes_PQ,
            if q ∣ n ∧ p ∣ (n / q) ∧ S_other ((n / q) / p)
            then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)
            else 0) =
          ∑ q ∈ primes_PQ,
            if q ∣ (n / p) ∧ S_other (n / p)
            then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / p))).card : ℕ) : ℂ)
            else 0 := Finset.sum_congr rfl hinner_eq
      rw [hsum_eq]
      by_cases hSnp : S (n / p)
      · have hSo : S_other (n / p) := hSnp.1
        obtain ⟨q₀, hq₀, hq₀_dvd⟩ := hSnp.2
        have hcard_pos : 0 < (primes_PQ.filter (fun r => r ∣ (n / p))).card :=
          Finset.card_pos.2 ⟨q₀, mem_filter.2 ⟨hq₀, hq₀_dvd⟩⟩
        have hcard_ne : (((primes_PQ.filter (fun r => r ∣ (n / p))).card : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast hcard_pos.ne'
        simp only [hpn, hSnp, hSo, and_true, ite_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]
      · simp only [hpn, hSnp, and_false, ite_false]
        by_cases hSo : S_other (n / p)
        · have hnone : ∀ q ∈ primes_PQ, ¬ q ∣ (n / p) := fun q hq hdvd => hSnp ⟨hSo, q, hq, hdvd⟩
          symm; refine Finset.sum_eq_zero fun q hq => by simp [hnone q hq]
        · symm; refine Finset.sum_eq_zero fun q _ => by simp [hSo]
    · have hzero : ∀ q ∈ primes_PQ,
          (if q ∣ n ∧ p ∣ (n / q) ∧ S_other ((n / q) / p)
            then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)
            else 0) = 0 := fun q _ => by
        refine ite_eq_right fun ⟨hqn, hpnq, _⟩ => (hpn (hpnq.trans (Nat.div_dvd_of_dvd hqn))).elim
      have hsum0 : (∑ q ∈ primes_PQ,
          if q ∣ n ∧ p ∣ (n / q) ∧ S_other ((n / q) / p)
          then (z p : ℂ) / (((primes_PQ.filter (fun r => r ∣ (n / q) / p)).card + 1 : ℕ) : ℂ)
          else 0) = 0 := Finset.sum_eq_zero hzero
      rw [hsum0]
      simp only [hpn, false_and, ite_false]
  -- Step 3: Bound `∫ t in E, ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 ≤ 5 * 10^5 * L^2 * (1/H + 1/P)`
  -- via `dirichlet_mvt_continuous`!
  let err_c : ℕ → ℂ := fun n =>
    if n ∈ Ioc ⌊Y / 2⌋₊ N_max then
      (if n ≤ ⌊4 * Y⌋₊ then c_S n else 0) - c_QR n
    else 0
  let err_a : ℕ → ℂ := fun n => if n = 0 then 0 else err_c n / (n : ℂ)
  have hdiff_eq : ∀ t : ℝ, D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t =
      ∑ n ∈ Ioc 0 N_max, err_a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro t
    have hsub4 : Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊ ⊆ Ioc ⌊Y / 2⌋₊ N_max := fun n hn =>
      mem_Ioc.2 ⟨(mem_Ioc.1 hn).1, (mem_Ioc.1 hn).2.trans (Nat.floor_mono (by
        have h1 : (1 : ℝ) ≤ Real.exp (1 / (H_step : ℝ)) := Real.one_le_exp (by positivity)
        nlinarith))⟩
    have hDS_ext : D_S t = ∑ n ∈ Ioc ⌊Y / 2⌋₊ N_max,
        (if n ≤ ⌊4 * Y⌋₊ then c_S n else 0) * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      dsimp [D_S]
      rw [← Finset.sum_subset hsub4 (fun n hn1 hn2 => by
        have hnot : ¬ n ≤ ⌊4 * Y⌋₊ := fun hle => hn2 (mem_Ioc.2 ⟨(mem_Ioc.1 hn1).1, hle⟩)
        simp [hnot])]
      refine Finset.sum_congr rfl fun n hn => by simp [(mem_Ioc.1 hn).2]
    rw [hDS_ext, hQR_eq t, ← Finset.sum_sub_distrib]
    have hsub0 : Ioc ⌊Y / 2⌋₊ N_max ⊆ Ioc 0 N_max := fun n hn =>
      mem_Ioc.2 ⟨by have := (mem_Ioc.1 hn).1; omega, (mem_Ioc.1 hn).2⟩
    rw [← Finset.sum_subset hsub0 (fun n _ hn2 => by dsimp [err_a, err_c]; simp [hn2])]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := by have := (mem_Ioc.1 hn).1; omega
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hsplit_pow : ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (n : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_posR.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_posR.ne'),
        show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-(Complex.I * (t : ℂ))) by ring,
        mul_add, Complex.exp_add, ← Complex.ofReal_log hn_posR.le,
        show ((log (n : ℝ) : ℂ)) * (-(1 : ℂ)) = ((-log (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hn_posR]
      simp [div_eq_mul_inv, mul_comm]
    dsimp [err_a, err_c]
    simp only [hn_pos.ne', hn, ite_false, ite_true]
    rw [← sub_mul, hsplit_pow]; ring
  -- Bound `∑ n ∈ Ioc 0 N_max, ‖err_a n‖ ^ 2` by counting bad `n` (boundary strips + `q^2 ∣ n`)!
  set B_left : Finset ℕ := Ioc ⌊Y / 2⌋₊ ⌊(Y / 2) * Real.exp (1 / (H_step : ℝ))⌋₊
  set B_right : Finset ℕ := Ioc ⌊4 * Y⌋₊ N_max
  set B_sq : Finset ℕ := (Ioc ⌊Y / 2⌋₊ N_max).filter (fun n => ∃ q ∈ primes_PQ, q ^ 2 ∣ n)
  set B_all : Finset ℕ := B_left ∪ (B_right ∪ B_sq)
  have herr_zero : ∀ n ∈ Ioc 0 N_max, n ∉ B_all → err_a n = 0 := by
    intro n hn hn_not
    by_cases hn_in : n ∈ Ioc ⌊Y / 2⌋₊ N_max
    · have hnot_L : n ∉ B_left := fun h => hn_not (mem_union_left _ h)
      have hnot_R : n ∉ B_right := fun h => hn_not (mem_union_right _ (mem_union_left _ h))
      have hnot_sq : n ∉ B_sq := fun h => hn_not (mem_union_right _ (mem_union_right _ h))
      have hn_gtL : ⌊(Y / 2) * Real.exp (1 / (H_step : ℝ))⌋₊ < n := by
        by_contra hle; push Not at hle
        exact hnot_L (mem_Ioc.2 ⟨(mem_Ioc.1 hn_in).1, hle⟩)
      have hn_le4 : n ≤ ⌊4 * Y⌋₊ := by
        by_contra hgt; push Not at hgt
        exact hnot_R (mem_Ioc.2 ⟨hgt, (mem_Ioc.1 hn_in).2⟩)
      have hsqf : ∀ q ∈ primes_PQ, ¬ q ^ 2 ∣ n := fun q hq hdvd =>
        hnot_sq (mem_filter.2 ⟨hn_in, q, hq, hdvd⟩)
      have hag := hc_agree n (mem_Ioc.2 ⟨hn_gtL, hn_le4⟩) hsqf
      dsimp [err_a, err_c]
      simp only [hn_in, hn_le4, ite_true, hag, sub_self, zero_div, ite_self]
    · dsimp [err_a, err_c]; simp [hn_in]
  have herr_norm : ∀ n ∈ B_all, ‖err_a n‖ ^ 2 ≤ 16 * L ^ 2 / Y ^ 2 := by
    intro n hn
    have hn_in : n ∈ Ioc ⌊Y / 2⌋₊ N_max := by
      rcases mem_union.1 hn with hL | hRS
      · refine mem_Ioc.2 ⟨(mem_Ioc.1 hL).1, (mem_Ioc.1 hL).2.trans (Nat.floor_mono ?_)⟩
        have : 0 < Real.exp (1 / (H_step : ℝ)) := Real.exp_pos _
        nlinarith
      · rcases mem_union.1 hRS with hR | hS
        · exact mem_Ioc.2 ⟨(Nat.floor_mono (by linarith : Y / 2 ≤ 4 * Y)).trans_lt (mem_Ioc.1 hR).1, (mem_Ioc.1 hR).2⟩
        · exact (mem_filter.1 hS).1
    have hn_gtY2 : Y / 2 < (n : ℝ) := (Nat.floor_lt (by positivity)).1 (mem_Ioc.1 hn_in).1
    have hn_pos : 0 < n := by have := (mem_Ioc.1 hn_in).1; omega
    have herr_c_le : ‖err_c n‖ ≤ 2 * L := by
      dsimp [err_c]
      simp only [hn_in, ite_true]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖if n ≤ ⌊4 * Y⌋₊ then c_S n else 0‖ ≤ L := by
        split_ifs
        · exact hcS_le n hn_in
        · rw [norm_zero]; exact hL
      linarith [hcQR_le n hn_in]
    have ha_eq : ‖err_a n‖ = ‖err_c n‖ / (n : ℝ) := by
      dsimp [err_a]; rw [ite_eq_right (fun h => (hn_pos.ne' h).elim), norm_div, Complex.norm_natCast]
    rw [ha_eq, div_pow]
    have hnum : ‖err_c n‖ ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) herr_c_le 2
    have hden : (Y / 2) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn_gtY2.le 2
    calc ‖err_c n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ (2 * L) ^ 2 / (Y / 2) ^ 2 := div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
      _ = 16 * L ^ 2 / Y ^ 2 := by ring
  -- Cardinality bounds for `B_left`, `B_right`, `B_sq`!
  have hcard_L : (B_left.card : ℝ) ≤ 2 * Y / (H_step : ℝ) + 1 := by
    rw [Nat.card_Ioc]
    have h1 : (⌊(Y / 2) * Real.exp (1 / (H_step : ℝ))⌋₊ : ℝ) ≤ (Y / 2) * Real.exp (1 / (H_step : ℝ)) :=
      Nat.floor_le (by positivity)
    have h2 : Y / 2 - 1 < (⌊Y / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Y / 2)]
    have hle : ⌊Y / 2⌋₊ ≤ ⌊(Y / 2) * Real.exp (1 / (H_step : ℝ))⌋₊ :=
      Nat.floor_mono (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
    rw [Nat.cast_sub hle]
    have h3 : (Y / 2) * Real.exp (1 / (H_step : ℝ)) - Y / 2 ≤ Y / (H_step : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left heH_sub (by positivity : 0 ≤ Y / 2)
      linarith [show (Y / 2) * (Real.exp (1 / (H_step : ℝ)) - 1) = (Y / 2) * Real.exp (1 / (H_step : ℝ)) - Y / 2 by ring,
        show (Y / 2) * (2 / (H_step : ℝ)) = Y / (H_step : ℝ) by ring]
    have h4 : Y / (H_step : ℝ) ≤ 2 * Y / (H_step : ℝ) := by
      have : 0 ≤ Y / (H_step : ℝ) := by positivity
      linarith [show 2 * Y / (H_step : ℝ) = 2 * (Y / (H_step : ℝ)) by ring]
    linarith
  have hcard_R : (B_right.card : ℝ) ≤ 9 * Y / (H_step : ℝ) + 1 := by
    rw [Nat.card_Ioc]
    have h1 : (N_max : ℝ) ≤ 4 * Y * Real.exp (1 / (H_step : ℝ)) := Nat.floor_le (by positivity)
    have h2 : 4 * Y - 1 < (⌊4 * Y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (4 * Y)]
    have hle : ⌊4 * Y⌋₊ ≤ N_max :=
      Nat.floor_mono (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
    rw [Nat.cast_sub hle]
    have h3 : 4 * Y * Real.exp (1 / (H_step : ℝ)) - 4 * Y ≤ 8 * Y / (H_step : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left heH_sub (by positivity : 0 ≤ 4 * Y)
      linarith [show 4 * Y * (Real.exp (1 / (H_step : ℝ)) - 1) = 4 * Y * Real.exp (1 / (H_step : ℝ)) - 4 * Y by ring,
        show 4 * Y * (2 / (H_step : ℝ)) = 8 * Y / (H_step : ℝ) by ring]
    have h4 : 8 * Y / (H_step : ℝ) ≤ 9 * Y / (H_step : ℝ) := by
      have : 0 ≤ Y / (H_step : ℝ) := by positivity
      linarith [show 8 * Y / (H_step : ℝ) = 8 * (Y / (H_step : ℝ)) by ring,
        show 9 * Y / (H_step : ℝ) = 9 * (Y / (H_step : ℝ)) by ring]
    linarith
  have hcard_sq : (B_sq.card : ℝ) ≤ 16 * Y / P := by
    have hsub : B_sq ⊆ primes_PQ.biUnion (fun q => (Ioc 0 N_max).filter (fun n => q ^ 2 ∣ n)) := by
      intro n hn
      obtain ⟨hn_Ioc, q, hq, hdvd⟩ := mem_filter.1 hn
      refine Finset.mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_Ioc.2 ⟨by have := (mem_Ioc.1 hn_Ioc).1; omega, (mem_Ioc.1 hn_Ioc).2⟩, hdvd⟩⟩
    have hsum_q : ((B_sq.card : ℕ) : ℝ) ≤ ∑ q ∈ primes_PQ, (8 * Y) / ((q : ℝ) ^ 2) := by
      have h1 : B_sq.card ≤ ∑ q ∈ primes_PQ, ((Ioc 0 N_max).filter (fun n => q ^ 2 ∣ n)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h1R : (B_sq.card : ℝ) ≤ ((∑ q ∈ primes_PQ, ((Ioc 0 N_max).filter (fun n => q ^ 2 ∣ n)).card : ℕ) : ℝ) := by
        exact_mod_cast h1
      refine h1R.trans ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_pos : 0 < q := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2.pos
      have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
      have hmult : ((Ioc 0 N_max).filter (fun n => q ^ 2 ∣ n)).card ≤ N_max / q ^ 2 := by
        have hmaps : ∀ n ∈ (Ioc 0 N_max).filter (fun n => q ^ 2 ∣ n), n / q ^ 2 ∈ Ioc 0 (N_max / q ^ 2) := by
          intro n hn
          have hI := mem_Ioc.1 (mem_filter.1 hn).1
          have hd := (mem_filter.1 hn).2
          exact mem_Ioc.2 ⟨Nat.div_pos (Nat.le_of_dvd hI.1 hd) hq2_pos, Nat.div_le_div_right hI.2⟩
        have hinj : Set.InjOn (fun n => n / q ^ 2) (((Ioc 0 N_max).filter (fun n => q ^ 2 ∣ n) : Finset ℕ) : Set ℕ) := by
          intro n₁ hn₁ n₂ hn₂ heq
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (mem_filter.1 (Finset.mem_coe.1 hn₁)).2,
            ← Nat.mul_div_cancel' (mem_filter.1 (Finset.mem_coe.1 hn₂)).2, heq]
        exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by rw [Nat.card_Ioc, Nat.sub_zero])
      have hdiv_le : ((N_max / q ^ 2 : ℕ) : ℝ) ≤ (N_max : ℝ) / ((q : ℝ) ^ 2) := by
        have := Nat.cast_div_le (m := N_max) (n := q ^ 2) (α := ℝ); simpa using this
      exact ((by exact_mod_cast hmult : _ ≤ ((N_max / q ^ 2 : ℕ) : ℝ)).trans hdiv_le).trans
        (div_le_div_of_nonneg_right hNmax_le8Y (sq_nonneg _))
    have hPsub : primes_PQ ⊆ Ioc ⌊P⌋₊ ⌊Q⌋₊ := fun q hq => by
      refine mem_Ioc.2 ⟨?_, (Nat.mem_primesLE.1 (mem_filter.1 hq).1).1⟩
      exact (Nat.floor_lt hP_pos.le).2 (mem_filter.1 hq).2
    have hPfl : 1 ≤ ⌊P⌋₊ := (Nat.one_le_floor_iff P).2 (by linarith)
    have hPfl_ge : P / 2 ≤ (⌊P⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one P]
    calc (B_sq.card : ℝ) ≤ ∑ q ∈ primes_PQ, (8 * Y) / ((q : ℝ) ^ 2) := hsum_q
      _ = 8 * Y * ∑ q ∈ primes_PQ, (1 : ℝ) / (q : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 8 * Y * ∑ q ∈ Ioc ⌊P⌋₊ ⌊Q⌋₊, (1 : ℝ) / (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ 8 * Y * (1 / (⌊P⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hPfl) (by positivity)
      _ ≤ 8 * Y * (2 / P) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hP_pos]; linarith
      _ = 16 * Y / P := by ring
  have hBall_sub : B_all ⊆ Ioc 0 N_max := by
    intro n hn
    have hn_in : n ∈ Ioc ⌊Y / 2⌋₊ N_max := by
      rcases mem_union.1 hn with hL | hRS
      · exact mem_Ioc.2 ⟨(mem_Ioc.1 hL).1, (mem_Ioc.1 hL).2.trans (Nat.floor_mono (by
          have := Real.exp_pos (1 / (H_step : ℝ)); nlinarith))⟩
      · rcases mem_union.1 hRS with hR | hS
        · exact mem_Ioc.2 ⟨(Nat.floor_mono (by linarith : Y / 2 ≤ 4 * Y)).trans_lt (mem_Ioc.1 hR).1, (mem_Ioc.1 hR).2⟩
        · exact (mem_filter.1 hS).1
    exact mem_Ioc.2 ⟨by have := (mem_Ioc.1 hn_in).1; omega, (mem_Ioc.1 hn_in).2⟩
  have herr_l2 : ∑ n ∈ Ioc 0 N_max, ‖err_a n‖ ^ 2 ≤
      (16 * L ^ 2 / Y ^ 2) * (13 * Y / (H_step : ℝ) + 16 * Y / P) := by
    rw [← Finset.sum_subset hBall_sub (fun n hn1 hn2 => by rw [herr_zero n hn1 hn2]; simp)]
    have hcard_all : (B_all.card : ℝ) ≤ 13 * Y / (H_step : ℝ) + 16 * Y / P := by
      have hc1 : B_all.card ≤ B_left.card + (B_right.card + B_sq.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      have hcR : (B_all.card : ℝ) ≤ (B_left.card : ℝ) + (B_right.card : ℝ) + (B_sq.card : ℝ) := by
        have : ((B_all.card : ℕ) : ℝ) ≤ ((B_left.card + (B_right.card + B_sq.card) : ℕ) : ℝ) := by exact_mod_cast hc1
        push_cast at this; linarith
      have h2le : (2 : ℝ) ≤ 2 * Y / (H_step : ℝ) := by
        rw [le_div_iff₀ hH_pos]; linarith
      have h13 : 2 * Y / (H_step : ℝ) + 9 * Y / (H_step : ℝ) + 2 * Y / (H_step : ℝ) = 13 * Y / (H_step : ℝ) := by ring
      linarith [hcard_L, hcard_R, hcard_sq]
    calc ∑ n ∈ B_all, ‖err_a n‖ ^ 2
        ≤ ∑ _n ∈ B_all, (16 * L ^ 2 / Y ^ 2) := Finset.sum_le_sum herr_norm
      _ = (B_all.card : ℝ) * (16 * L ^ 2 / Y ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (13 * Y / (H_step : ℝ) + 16 * Y / P) * (16 * L ^ 2 / Y ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_all (by positivity)
      _ = (16 * L ^ 2 / Y ^ 2) * (13 * Y / (H_step : ℝ) + 16 * Y / P) := by ring
  -- Apply `dirichlet_mvt_continuous` to `err_a` on `[-T, T]`, and combine with Cauchy–Schwarz on `∑ v ∈ I_v`!
  have herr_int : ∫ t in E, ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 ≤
      5 * 10 ^ 5 * L ^ 2 * (1 / (H_step : ℝ) + 1 / P) := by
    have hcont_err : Continuous (fun t : ℝ => ‖∑ n ∈ Ioc 0 N_max, err_a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2) := by
      have hc : Continuous (fun t : ℝ => ∑ n ∈ Ioc 0 N_max, err_a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))) := by
        refine continuous_sum_finset_mr (Ioc 0 N_max) (fun n t => err_a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))) fun n hn => ?_
        refine Continuous.mul continuous_const ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
        have hcpow : (fun t : ℝ => ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))) =
            fun t : ℝ => Complex.exp (-(Complex.I * (t : ℂ)) * ((log (n : ℝ) : ℝ) : ℂ)) := by
          ext t; rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
            ← Complex.ofReal_log hn_pos.le, mul_comm]
        rw [hcpow]; fun_prop
      exact hc.norm.pow 2
    have hsub_int : ∫ t in E, ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 ≤
        ∫ t in Set.Icc (-T) T, ‖∑ n ∈ Ioc 0 N_max, err_a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 := by
      simp_rw [hdiff_eq]
      exact setIntegral_mono_set hcont_err.continuousOn.integrableOn_Icc
        (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hE_sub)
    have hmvt := dirichlet_mvt_continuous err_a N_max hT_pos
    calc ∫ t in E, ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2
        ≤ 40 * (T + (N_max : ℝ)) * ∑ n ∈ Ioc 0 N_max, ‖err_a n‖ ^ 2 := hsub_int.trans hmvt
      _ ≤ 40 * (9 * Y) * ((16 * L ^ 2 / Y ^ 2) * (13 * Y / (H_step : ℝ) + 16 * Y / P)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) herr_l2
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 5760 * L ^ 2 * (13 / (H_step : ℝ) + 16 / P) := by field_simp [show Y ≠ 0 by linarith]; ring
      _ ≤ 5 * 10 ^ 5 * L ^ 2 * (1 / (H_step : ℝ) + 1 / P) := by
          have h1 : 13 / (H_step : ℝ) + 16 / P ≤ 16 * (1 / (H_step : ℝ) + 1 / P) := by
            have : 0 ≤ 1 / (H_step : ℝ) := by positivity
            linarith [show 13 / (H_step : ℝ) = 13 * (1 / (H_step : ℝ)) by ring,
              show 16 / P = 16 * (1 / P) by ring]
          have h2 : 5760 * L ^ 2 * (13 / (H_step : ℝ) + 16 / P) ≤ 5760 * L ^ 2 * (16 * (1 / (H_step : ℝ) + 1 / P)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : 5760 * L ^ 2 * (16 * (1 / (H_step : ℝ) + 1 / P)) ≤ 5 * 10 ^ 5 * L ^ 2 * (1 / (H_step : ℝ) + 1 / P) := by
            have : (0 : ℝ) ≤ L ^ 2 * (1 / (H_step : ℝ) + 1 / P) := by positivity
            linarith
          exact h2.trans h3
  have hD_cont : Continuous D_S := continuous_dirichlet_poly_mr _ _
  have hQR_cont : ∀ v : ℕ, Continuous (fun t => Q_v v t * R_v v t) := fun v => by
    have hQ : Continuous (Q_v v) := by
      have : Q_v v = fun t : ℝ => ∑ q ∈ P_v v, (1 : ℂ) * ((q : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
        ext t; dsimp [Q_v]; simp
      rw [this]; exact continuous_dirichlet_poly_mr _ _
    exact hQ.mul (continuous_dirichlet_poly_mr _ _)
  have hD_int : IntegrableOn (fun t => ‖D_S t‖ ^ 2) E :=
    (hD_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE_sub
  have hQR_int : ∀ v ∈ I_v, IntegrableOn (fun t => ‖Q_v v t * R_v v t‖ ^ 2) E := fun v _ =>
    ((hQR_cont v).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE_sub
  have herr_intOn : IntegrableOn (fun t => ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2) E := by
    have hc : Continuous (fun t : ℝ => ∑ v ∈ I_v, Q_v v t * R_v v t) :=
      continuous_sum_finset_mr I_v (fun v t => Q_v v t * R_v v t) fun v _ => hQR_cont v
    exact ((hD_cont.sub hc).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE_sub
  have hpt : ∀ t : ℝ, ‖D_S t‖ ^ 2 ≤
      2 * (I_v.card : ℝ) * (∑ v ∈ I_v, ‖Q_v v t * R_v v t‖ ^ 2) +
      2 * ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 := by
    intro t
    have htri : ‖D_S t‖ ≤ ‖∑ v ∈ I_v, Q_v v t * R_v v t‖ + ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ := by
      have := norm_add_le (∑ v ∈ I_v, Q_v v t * R_v v t) (D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t)
      simpa using this
    have hsq2 : ‖D_S t‖ ^ 2 ≤
        2 * ‖∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 + 2 * ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖∑ v ∈ I_v, Q_v v t * R_v v t‖ + ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖) ^ 2 ≤
          2 * ‖∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 + 2 * ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖∑ v ∈ I_v, Q_v v t * R_v v t‖ - ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖)]
      exact h1.trans h2
    have hcs : ‖∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 ≤
        (I_v.card : ℝ) * ∑ v ∈ I_v, ‖Q_v v t * R_v v t‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq I_v (fun _ => (1 : ℝ)) (fun v => ‖Q_v v t * R_v v t‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have h2 : ‖∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 ≤ (∑ v ∈ I_v, ‖Q_v v t * R_v v t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      exact h2.trans h1
    have h2cs := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_assoc] at h2cs
    exact hsq2.trans (add_le_add h2cs le_rfl)
  have hrhs_int : IntegrableOn (fun t =>
      2 * (I_v.card : ℝ) * (∑ v ∈ I_v, ‖Q_v v t * R_v v t‖ ^ 2) +
      2 * ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2) E := by
    refine Integrable.add ?_ (herr_intOn.const_mul 2)
    have hsum_int : IntegrableOn (fun t => ∑ v ∈ I_v, ‖Q_v v t * R_v v t‖ ^ 2) E :=
      integrableOn_sum_finset_mr I_v _ fun v hv => hQR_int v hv
    exact hsum_int.const_mul _
  calc ∫ t in E, ‖D_S t‖ ^ 2
      ≤ ∫ t in E, (2 * (I_v.card : ℝ) * (∑ v ∈ I_v, ‖Q_v v t * R_v v t‖ ^ 2) +
          2 * ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2) :=
        setIntegral_mono_on hD_int hrhs_int hE_meas fun t _ => hpt t
    _ = 2 * (I_v.card : ℝ) * (∑ v ∈ I_v, ∫ t in E, ‖Q_v v t * R_v v t‖ ^ 2) +
        2 * ∫ t in E, ‖D_S t - ∑ v ∈ I_v, Q_v v t * R_v v t‖ ^ 2 := by
        rw [integral_add
          ((integrableOn_sum_finset_mr I_v _ fun v hv => hQR_int v hv).const_mul _)
          (herr_intOn.const_mul 2),
          integral_const_mul, integral_const_mul,
          setIntegral_sum_finset_mr I_v _ fun v hv => hQR_int v hv]
    _ ≤ 2 * (I_v.card : ℝ) * (∑ v ∈ I_v, ∫ t in E, ‖Q_v v t * R_v v t‖ ^ 2) +
        10 ^ 6 * L ^ 2 * (1 / (H_step : ℝ) + 1 / P) :=
        add_le_add le_rfl (by linarith only [herr_int])

/-! ### Section 3: Pointwise van der Corput Bound on `D(t)` -/

/-- **Pointwise van der Corput Bound on `D(t)`**:
for every `δ ∈ (0, 1/8]`, there exist `δ_v > 0` and `C_v > 0` such that for all sufficiently large
`Y ≥ Y₀(δ)`, every `L ≥ 0`, every `z` with `|z p| ≤ L`, and every `t : ℝ` with
`Y ^ (δ / 16) ≤ |t| ≤ Y`,
`‖∑ n ∈ Ioc ⌊Y/2⌋₊ ⌊4 * Y⌋₊, (∑ p ∈ P_main, if p ∣ n then z p else 0) * n^{-1-it}‖ ≤ C_v * L * Y ^ (-δ_v)`
where `P_main = (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p => 4 * √Y < (p : ℝ))`. -/
theorem pointwise_D_bound_van_der_corput {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) :
    ∃ δ_v : ℝ, 0 < δ_v ∧ ∃ C_v : ℝ, 0 < C_v ∧ ∃ Y₀ : ℝ, 64 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ {L : ℝ}, 0 ≤ L → ∀ z : ℕ → ℝ, (∀ p : ℕ, p.Prime → |z p| ≤ L) →
      ∀ t : ℝ, Y ^ (δ / 16) ≤ |t| → |t| ≤ Y →
        let P_main : Finset ℕ := (Nat.primesLE ⌊Y ^ (1 - δ)⌋₊).filter (fun p => 4 * √Y < (p : ℝ))
        let D : ℝ → ℂ := fun t =>
          ∑ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊,
            (∑ p ∈ P_main, if p ∣ n then (z p : ℂ) else 0) *
              ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
        ‖D t‖ ≤ C_v * L * Y ^ (-δ_v) := by
  set k : ℕ := ⌈32 / δ⌉₊ + 2
  have hk2 : 2 ≤ k := by omega
  obtain ⟨δ_c, hδc_pos, C_c, hCc_pos, hvdc⟩ := van_der_corput_zeta_sum_Ioc k hk2
  set δ_v : ℝ := δ * δ_c / 2
  have hδv_pos : 0 < δ_v := by positivity
  -- Threshold `Y₀` large enough that `Y^δ ≥ 100`, `4 * Y^(δ/2) ≤ Y^δ`, `((1/4) Y^δ)^k ≥ Y`, and `mertens_second_Ioc` bound ≤ 10!
  set Y₀ : ℝ := max 10000 (max ((100 : ℝ) ^ (2 / δ)) (Real.exp 64))
  set C_v : ℝ := 200 * C_c * (log 2 + 2) * (4 : ℝ) ^ δ_c
  refine ⟨δ_v, hδv_pos, C_v, by positivity, Y₀, (by norm_num : (64 : ℝ) ≤ 10000).trans (le_max_left _ _), ?_⟩
  intro Y hY L hL z hz t ht_lo ht_hi P_main D
  have hY10000 : (10000 : ℝ) ≤ Y := (le_max_left _ _).trans hY
  have hY_pos : 0 < Y := by linarith
  have hYδ_ge100 : 100 ≤ Y ^ (δ / 2) := by
    have h1 : (100 : ℝ) ^ (2 / δ) ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ δ / 2)
    rw [← Real.rpow_mul (by norm_num), show (2 / δ) * (δ / 2) = 1 by field_simp [hδ_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hYδ_ge : 100 ≤ Y ^ δ :=
    hYδ_ge100.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  -- Step 1: Swap `∑ n ∈ Ioc ⌊Y/2⌋₊ ⌊4 Y⌋₊` and `∑ p ∈ P_main`!
  have hD_swap : D t = ∑ p ∈ P_main,
      ((z p : ℂ) * ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) *
      (∑ m ∈ Ioc (⌊Y / 2⌋₊ / p) (⌊4 * Y⌋₊ / p), ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) := by
    dsimp [D]
    have h1 : ∀ n ∈ Ioc ⌊Y / 2⌋₊ ⌊4 * Y⌋₊,
        (∑ p ∈ P_main, if p ∣ n then (z p : ℂ) else 0) * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        ∑ p ∈ P_main, if p ∣ n then (z p : ℂ) * ((n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) else 0 := by
      intro n _; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
    have hp_pos : 0 < p := hp_prime.pos
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
    · intro n hn
      have hI := mem_Ioc.1 (mem_filter.1 hn).1
      have hd := (mem_filter.1 hn).2
      refine mem_Ioc.2 ⟨?_, Nat.div_le_div_right hI.2⟩
      by_contra hle; push Not at hle
      have hmul : n ≤ ⌊Y / 2⌋₊ := by
        calc n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
          _ ≤ p * (⌊Y / 2⌋₊ / p) := Nat.mul_le_mul_left p hle
          _ ≤ ⌊Y / 2⌋₊ := Nat.mul_div_le ⌊Y / 2⌋₊ p
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [← Nat.mul_div_cancel' (mem_filter.1 hn₁).2, ← Nat.mul_div_cancel' (mem_filter.1 hn₂).2, heq]
    · intro m hm
      have hI := mem_Ioc.1 hm
      have hgt : ⌊Y / 2⌋₊ < p * m := by
        have h1 : ⌊Y / 2⌋₊ / p + 1 ≤ m := hI.1
        have h2 : ⌊Y / 2⌋₊ < p * (⌊Y / 2⌋₊ / p + 1) := by
          have := Nat.div_add_mod ⌊Y / 2⌋₊ p
          have := Nat.mod_lt ⌊Y / 2⌋₊ hp_pos
          rw [mul_add, mul_one]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left p h1)
      have hle : p * m ≤ ⌊4 * Y⌋₊ :=
        (Nat.mul_le_mul_left p hI.2).trans (Nat.mul_div_le ⌊4 * Y⌋₊ p)
      exact ⟨p * m, mem_filter.2 ⟨mem_Ioc.2 ⟨hgt, hle⟩, dvd_mul_right p m⟩, Nat.mul_div_cancel_left m hp_pos⟩
    · intro n hn
      have hI := mem_Ioc.1 (mem_filter.1 hn).1
      have hd := (mem_filter.1 hn).2
      have hm_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp_pos
      have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
      nth_rw 1 [hmul]
      rw [Nat.cast_mul,
        show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
        show ((n / p : ℕ) : ℂ) = (((n / p : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
      ring
  -- Step 2: For each `p ∈ P_main`, split `Ioc K_lo K_hi` into ≤ 4 partial dyadic blocks and apply `van_der_corput_zeta_sum_Ioc`!
  have hinner_bd : ∀ p ∈ P_main,
      ‖∑ m ∈ Ioc (⌊Y / 2⌋₊ / p) (⌊4 * Y⌋₊ / p), ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
      16 * C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
    have hp_pos : 0 < p := hp_prime.pos
    have hp_gt : 4 * √Y < (p : ℝ) := (mem_filter.1 hp).2
    have hp_le : (p : ℝ) ≤ Y ^ (1 - δ) :=
      (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1 : (p : ℝ) ≤ (⌊Y ^ (1 - δ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    set K := ⌊Y / 2⌋₊ / p
    set M := ⌊4 * Y⌋₊ / p
    have hK_ge : Y ^ δ / 4 ≤ (K : ℝ) := by
      have h1 : Y / (2 * (p : ℝ)) - 2 ≤ (K : ℝ) := by
        have hfl1 : Y / 2 - 1 < (⌊Y / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Y / 2)]
        have hdiv : ((⌊Y / 2⌋₊ : ℝ) / (p : ℝ)) - 1 < (K : ℝ) := by
          have := Nat.lt_div_mul_add hp_pos (a := ⌊Y / 2⌋₊)
          have hR : (⌊Y / 2⌋₊ : ℝ) < (K : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast this
          rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : (0 : ℝ) < p)]; linarith
        have h2 : Y / (2 * (p : ℝ)) - 1 / (p : ℝ) < (⌊Y / 2⌋₊ : ℝ) / (p : ℝ) := by
          rw [show Y / (2 * (p : ℝ)) - 1 / (p : ℝ) = (Y / 2 - 1) / (p : ℝ) by ring]
          exact div_lt_div_of_pos_right hfl1 (by positivity)
        have hp1 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hp_prime.one_le)
        linarith
      have hYp : Y ^ δ / 2 ≤ Y / (2 * (p : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_left hY_pos.le (by positivity : 0 < 2 * (p : ℝ))
          (mul_le_mul_of_nonneg_left hp_le (by norm_num : (0 : ℝ) ≤ 2))
        have heq : Y / (2 * Y ^ (1 - δ)) = Y ^ δ / 2 := by
          rw [show Y / (2 * Y ^ (1 - δ)) = (Y / Y ^ (1 - δ)) / 2 by ring]
          congr 1; nth_rw 1 [← Real.rpow_one Y]; rw [← Real.rpow_sub hY_pos]; ring_nf
        rwa [heq] at hdiv
      linarith
    have hK_ge2 : 2 ≤ K := by
      have : (2 : ℝ) ≤ (K : ℝ) := by linarith
      exact_mod_cast this
    have hM_le : M ≤ 16 * K := by
      have hM_R : (M : ℝ) ≤ 4 * Y / (p : ℝ) :=
        (Nat.cast_div_le (α := ℝ)).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
      have hK_R : Y / (4 * (p : ℝ)) ≤ (K : ℝ) := by
        have hfl1 : Y / 2 - 1 < (⌊Y / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Y / 2)]
        have hdiv : ((⌊Y / 2⌋₊ : ℝ) / (p : ℝ)) - 1 < (K : ℝ) := by
          have := Nat.lt_div_mul_add hp_pos (a := ⌊Y / 2⌋₊)
          have hR : (⌊Y / 2⌋₊ : ℝ) < (K : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast this
          rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : (0 : ℝ) < p)]; linarith
        have h2 : Y / (2 * (p : ℝ)) - 1 / (p : ℝ) < (⌊Y / 2⌋₊ : ℝ) / (p : ℝ) := by
          rw [show Y / (2 * (p : ℝ)) - 1 / (p : ℝ) = (Y / 2 - 1) / (p : ℝ) by ring]
          exact div_lt_div_of_pos_right hfl1 (by positivity)
        have hp1 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hp_prime.one_le)
        have hY4 : 2 ≤ Y / (4 * (p : ℝ)) := by
          have h1 : Y ^ δ / 4 ≤ Y / (4 * (p : ℝ)) := by
            have hd := div_le_div_of_nonneg_left hY_pos.le (by positivity : 0 < 4 * (p : ℝ))
              (mul_le_mul_of_nonneg_left hp_le (by norm_num : (0 : ℝ) ≤ 4))
            have heq : Y / (4 * Y ^ (1 - δ)) = Y ^ δ / 4 := by
              rw [show Y / (4 * Y ^ (1 - δ)) = (Y / Y ^ (1 - δ)) / 4 by ring]
              congr 1; nth_rw 1 [← Real.rpow_one Y]; rw [← Real.rpow_sub hY_pos]; ring_nf
            rwa [heq] at hd
          linarith
        linarith [show Y / (2 * (p : ℝ)) = 2 * (Y / (4 * (p : ℝ))) by ring]
      have : (M : ℝ) ≤ ((16 * K : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith [show 4 * Y / (p : ℝ) = 16 * (Y / (4 * (p : ℝ))) by ring]
      exact_mod_cast this
    have hK_le : (K : ℝ) ≤ √Y / 8 := by
      have h1 : (K : ℝ) ≤ (Y / 2) / (p : ℝ) :=
        (Nat.cast_div_le (α := ℝ)).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
      have h2 : (Y / 2) / (p : ℝ) ≤ (Y / 2) / (4 * √Y) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hp_gt.le
      have h3 : (Y / 2) / (4 * √Y) = √Y / 8 := by
        have hsq : Y = √Y * √Y := (Real.mul_self_sqrt hY_pos.le).symm
        nth_rw 1 [hsq]; field_simp [(Real.sqrt_pos.2 hY_pos).ne']; ring
      linarith
    -- Check `N ^ (1 / k) ≤ |t| ≤ N ^ k` for EVERY `N ∈ {K, 2K, 4K, 8K}`!
    have hvdc_block : ∀ (N K' : ℕ), K ≤ N → N ≤ 8 * K → N ≤ K' → K' ≤ 2 * N →
        ‖∑ m ∈ Ioc N K', ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v) := by
      intro N K' hKN hN8 hNK' hK'2
      have hN_ge : Y ^ δ / 4 ≤ (N : ℝ) := hK_ge.trans (by exact_mod_cast hKN)
      have hN_le : (N : ℝ) ≤ √Y := by
        have h1 : (N : ℝ) ≤ 8 * (K : ℝ) := by exact_mod_cast hN8
        linarith
      have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
      have hlo_t : (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ |t| := by
        have hk_ge : 32 / δ ≤ (k : ℝ) := by
          have : (32 / δ : ℝ) ≤ (⌈32 / δ⌉₊ : ℝ) := Nat.le_ceil _
          dsimp [k]; push_cast; linarith
        have hk_mul : 32 ≤ (k : ℝ) * δ := by
          rw [div_le_iff₀ hδ_pos] at hk_ge; linarith
        have hexp : (1 : ℝ) / (k : ℝ) ≤ δ / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc (N : ℝ) ^ ((1 : ℝ) / (k : ℝ))
            ≤ (√Y) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_le_rpow hN_pos.le hN_le (by positivity)
          _ = Y ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le]; congr 1; ring
          _ ≤ Y ^ (δ / 16) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
              have : (1 : ℝ) / (2 * (k : ℝ)) = ((1 : ℝ) / (k : ℝ)) / 2 := by ring
              linarith)
          _ ≤ |t| := ht_lo
      have hhi_t : |t| ≤ (N : ℝ) ^ (k : ℝ) := by
        have hN_half : Y ^ (δ / 2) ≤ (N : ℝ) := by
          have h4 : (4 : ℝ) ≤ Y ^ (δ / 2) := by linarith
          have hmul : 4 * Y ^ (δ / 2) ≤ Y ^ (δ / 2) * Y ^ (δ / 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
          rw [← Real.rpow_add hY_pos, show δ / 2 + δ / 2 = δ by ring] at hmul
          linarith
        have hk_ge : 2 / δ ≤ (k : ℝ) := by
          have : (32 / δ : ℝ) ≤ (⌈32 / δ⌉₊ : ℝ) := Nat.le_ceil _
          dsimp [k]; push_cast; linarith [show 2 / δ ≤ 32 / δ by exact div_le_div_of_nonneg_right (by norm_num) hδ_pos.le]
        calc |t| ≤ Y := ht_hi
          _ = (Y ^ (δ / 2)) ^ (2 / δ) := by
              rw [← Real.rpow_mul hY_pos.le, show (δ / 2) * (2 / δ) = 1 by field_simp [hδ_pos.ne'], Real.rpow_one]
          _ ≤ (Y ^ (δ / 2)) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk_ge
          _ ≤ (N : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) hN_half (by positivity)
      have hb := hvdc N K' (by omega) hNK' hK'2 t hlo_t hhi_t
      have hpow : (N : ℝ) ^ (-δ_c) ≤ (4 : ℝ) ^ δ_c * Y ^ (-δ_v) := by
        have h1 : (N : ℝ) ^ (-δ_c) ≤ (Y ^ δ / 4) ^ (-δ_c) := by
          rw [Real.rpow_neg hN_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hN_ge hδc_pos.le)
        have h2 : (Y ^ δ / 4) ^ (-δ_c) = (4 : ℝ) ^ δ_c * Y ^ (-(δ * δ_c)) := by
          rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num), inv_div,
            div_eq_mul_inv, ← Real.rpow_mul hY_pos.le, ← Real.rpow_neg hY_pos.le]
        have h3 : Y ^ (-(δ * δ_c)) ≤ Y ^ (-δ_v) := by
          have hpos : 0 < δ * δ_c := mul_pos hδ_pos hδc_pos
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [δ_v]; linarith)
        calc (N : ℝ) ^ (-δ_c) ≤ (4 : ℝ) ^ δ_c * Y ^ (-(δ * δ_c)) := h2 ▸ h1
          _ ≤ (4 : ℝ) ^ δ_c * Y ^ (-δ_v) := mul_le_mul_of_nonneg_left h3 (by positivity)
      exact hb.trans (by
        have := mul_le_mul_of_nonneg_left hpow hCc_pos.le
        linarith [show C_c * ((4 : ℝ) ^ δ_c * Y ^ (-δ_v)) = C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v) by ring])
    -- Split `Ioc K M` into 4 disjoint blocks: `Ioc K (min M (2K))`, `Ioc (2K) (min M (4K))`, `Ioc (4K) (min M (8K))`, `Ioc (8K) M`!
    have hsplit4 : ∀ (g : ℕ → ℂ),
        ∑ m ∈ Ioc K M, g m =
        (∑ m ∈ Ioc K (min M (2 * K)), g m) +
        (∑ m ∈ Ioc (2 * K) (min M (4 * K)), g m) +
        (∑ m ∈ Ioc (4 * K) (min M (8 * K)), g m) +
        (∑ m ∈ Ioc (8 * K) M, g m) := by
      intro g
      have hcut : ∀ a b c : ℕ, a ≤ b → ∑ m ∈ Ioc a c, g m = (∑ m ∈ Ioc a (min c b), g m) + ∑ m ∈ Ioc b c, g m := by
        intro a b c hab
        by_cases hcb : c ≤ b
        · have he : Ioc b c = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [min_eq_left hcb, he, Finset.sum_empty, add_zero]
        · push Not at hcb
          rw [min_eq_right hcb.le]
          have hu : Ioc a c = Ioc a b ∪ Ioc b c := by ext x; simp only [mem_Ioc, mem_union]; omega
          have hd : Disjoint (Ioc a b) (Ioc b c) := by rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_Ioc] at h1 h2; omega
          rw [hu, Finset.sum_union hd]
      rw [hcut K (2 * K) M (by omega), hcut (2 * K) (4 * K) M (by omega), hcut (4 * K) (8 * K) M (by omega)]
      ring
    rw [hsplit4]
    have hblock : ∀ a b : ℕ, K ≤ a → a ≤ 8 * K → b ≤ 2 * a →
        ‖∑ m ∈ Ioc a b, ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤ C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v) := by
      intro a b hKa ha8 hb2
      by_cases hab : b < a
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
      · push Not at hab; exact hvdc_block a b hKa ha8 hab hb2
    have b1 := hblock K (min M (2 * K)) le_rfl (by omega) (min_le_right _ _)
    have b2 := hblock (2 * K) (min M (4 * K)) (by omega) (by omega) ((min_le_right _ _).trans (by omega))
    have b3 := hblock (4 * K) (min M (8 * K)) (by omega) (by omega) ((min_le_right _ _).trans (by omega))
    have b4 := hblock (8 * K) M (by omega) le_rfl (by omega)
    set s1 := ∑ m ∈ Ioc K (min M (2 * K)), ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    set s2 := ∑ m ∈ Ioc (2 * K) (min M (4 * K)), ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    set s3 := ∑ m ∈ Ioc (4 * K) (min M (8 * K)), ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    set s4 := ∑ m ∈ Ioc (8 * K) M, ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    have htri : ‖s1 + s2 + s3 + s4‖ ≤ ‖s1‖ + ‖s2‖ + ‖s3‖ + ‖s4‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith [htri, b1, b2, b3, b4, show (0 : ℝ) ≤ C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v) by positivity]
  -- Step 3: Sum over `p ∈ P_main` using `mertens_second_Ioc` (`∑_{p ∈ P_main} 1/p ≤ log 2 + 2`)!
  have hsum_inv_P : ∑ p ∈ P_main, (1 : ℝ) / (p : ℝ) ≤ log 2 + 2 := by
    have hsub : P_main ⊆ (Nat.primesLE ⌊Y⌋₊).filter (fun p => √Y < (p : ℝ)) := by
      intro p hp
      have hp_mem := Nat.mem_primesLE.1 (mem_filter.1 hp).1
      have hp_gt := (mem_filter.1 hp).2
      refine mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hp_mem.1.trans (Nat.floor_mono ?_), hp_mem.2⟩, by linarith [Real.sqrt_nonneg Y]⟩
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
        have h1 : Real.exp 64 ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      rw [Real.log_sqrt hY_pos.le, div_le_iff₀ (by positivity)]
      linarith
    calc ∑ p ∈ P_main, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p : ℕ => √Y < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ log (log Y / log (√Y)) + 32 / log (√Y) := by linarith [(abs_le.1 hm).2]
      _ ≤ log 2 + 2 := by rw [hlog_ratio]; linarith
  rw [hD_swap]
  calc ‖∑ p ∈ P_main, ((z p : ℂ) * ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) *
          (∑ m ∈ Ioc (⌊Y / 2⌋₊ / p) (⌊4 * Y⌋₊ / p), ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))))‖
      ≤ ∑ p ∈ P_main, ‖((z p : ℂ) * ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))) *
          (∑ m ∈ Ioc (⌊Y / 2⌋₊ / p) (⌊4 * Y⌋₊ / p), ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ P_main, (L * ((1 : ℝ) / (p : ℝ))) * (16 * C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prime : p.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        have hre : (-(1 : ℂ) - Complex.I * (t : ℂ)).re = -1 := by simp
        rw [hre, Real.rpow_neg_one, ← one_div]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hz p hp_prime) (by positivity))
          (hinner_bd p hp) (norm_nonneg _) (by positivity)
    _ = (L * (16 * C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v))) * ∑ p ∈ P_main, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (L * (16 * C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v))) * (log 2 + 2) :=
        mul_le_mul_of_nonneg_left hsum_inv_P (by positivity)
    _ ≤ C_v * L * Y ^ (-δ_v) := by
        dsimp [C_v]
        have hnn : 0 ≤ L * C_c * (4 : ℝ) ^ δ_c * (log 2 + 2) * Y ^ (-δ_v) := by positivity
        linarith [show (L * (16 * C_c * (4 : ℝ) ^ δ_c * Y ^ (-δ_v))) * (log 2 + 2) =
          16 * (L * C_c * (4 : ℝ) ^ δ_c * (log 2 + 2) * Y ^ (-δ_v)) by ring,
          show 200 * C_c * (log 2 + 2) * (4 : ℝ) ^ δ_c * L * Y ^ (-δ_v) =
          200 * (L * C_c * (4 : ℝ) ^ δ_c * (log 2 + 2) * Y ^ (-δ_v)) by ring]

end

end Erdos1122

