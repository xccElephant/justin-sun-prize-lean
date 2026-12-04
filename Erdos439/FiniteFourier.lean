import Erdos439.Core

namespace Erdos439

open scoped BigOperators
open Complex Finset

/-!
# Finite Fourier Coloring Reduction

This module proves that small nonzero Fourier coefficients of the gap-weighted
measure on `{P(n) : 0 ≤ n < N}` force monochromatic distinct solutions
`u + v = P(n)` in any finite coloring of `ℕ`.
-/

/-- The `ξ`-th Fourier coefficient of the gap-weighted probability measure on
`{P(n) : 0 ≤ n < N}` modulo `T = P(N)`. -/
noncomputable def muHat (P : NormalizedPoly) (N : ℕ) (ξ : ℕ) : ℂ :=
  ((P.evalNat N : ℂ)⁻¹) *
    ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e ((ξ : ℝ) * (P.evalNat n : ℝ) / (P.evalNat N : ℝ))

lemma muHat_zero (P : NormalizedPoly) (N : ℕ) (hN : 1 ≤ N) :
    muHat P N 0 = 1 := by
  unfold muHat
  have hT_pos : 0 < P.evalNat N := lt_of_le_of_lt (Nat.zero_le _) (P.evalNat_strictMono hN)
  have hT_ne : (P.evalNat N : ℂ) ≠ 0 := by exact_mod_cast hT_pos.ne'
  have hsum : ∑ n ∈ Finset.range N, (P.gap n : ℂ) * e ((0 : ℕ) * (P.evalNat n : ℝ) / (P.evalNat N : ℝ)) =
      (P.evalNat N : ℂ) := by
    simp only [Nat.cast_zero, zero_mul, zero_div, e_zero, mul_one]
    exact_mod_cast P.sum_gap_range N
  rw [hsum, inv_mul_cancel₀ hT_ne]

/-- Discrete orthogonality of additive characters on `{0, ..., T - 1}`. -/
lemma sum_e_div_eq (T : ℕ) (hT : 0 < T) (k : ℤ) :
    ∑ ξ ∈ Finset.range T, e ((ξ : ℝ) * (k : ℝ) / (T : ℝ)) =
      if (T : ℤ) ∣ k then (T : ℂ) else 0 := by
  have hT_real : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  by_cases hdvd : (T : ℤ) ∣ k
  · rw [if_pos hdvd]
    rcases hdvd with ⟨m, rfl⟩
    have h1 : ∑ ξ ∈ Finset.range T, e ((ξ : ℝ) * (((T : ℤ) * m : ℤ) : ℝ) / (T : ℝ)) =
        ∑ _ξ ∈ Finset.range T, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have harg : (ξ : ℝ) * (((T : ℤ) * m : ℤ) : ℝ) / (T : ℝ) = ((ξ * m : ℤ) : ℝ) := by
        push_cast
        field_simp [hT_real]
      rw [harg, e_int]
    rw [h1]
    simp
  · rw [if_neg hdvd]
    have hmul : ∀ ξ ∈ Finset.range T,
        e ((ξ : ℝ) * (k : ℝ) / (T : ℝ)) = e ((ξ : ℝ) * ((k : ℝ) / (T : ℝ))) := by
      intro ξ _
      congr 1
      ring
    rw [Finset.sum_congr rfl hmul]
    apply sum_e_range_eq_zero
    · have harg : (T : ℝ) * ((k : ℝ) / (T : ℝ)) = (k : ℝ) := mul_div_cancel₀ _ hT_real
      rw [harg, e_int]
    · intro h1
      rw [e_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hkm : (k : ℝ) = ((T : ℤ) * m : ℤ) := by
        have := (div_eq_iff hT_real).mp hm
        push_cast
        linarith
      have hkm_int : k = (T : ℤ) * m := by exact_mod_cast hkm
      exact hdvd ⟨m, hkm_int⟩

/-- Parseval identity for indicator functions of subsets `A ⊆ {0, ..., T - 1}`. -/
lemma parseval_indicator (T : ℕ) (hT : 0 < T) (A : Finset ℕ) (hA : ∀ u ∈ A, u < T) :
    ∑ ξ ∈ Finset.range T, ‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ ^ 2 =
      (T : ℝ) * (A.card : ℝ) := by
  have hnorm_sq : ∀ ξ : ℕ,
      (‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ ^ 2 : ℂ) =
        ∑ u ∈ A, ∑ v ∈ A, e ((ξ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (T : ℝ)) := by
    intro ξ
    rw [← Complex.mul_conj', map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_e, neg_neg, ← e_add]
    congr 1
    push_cast
    ring
  have hcomplex :
      ((∑ ξ ∈ Finset.range T, ‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
        ((T : ℝ) * (A.card : ℝ) : ℂ) := by
    push_cast
    calc
      ∑ ξ ∈ Finset.range T, (‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ : ℂ) ^ 2
          = ∑ ξ ∈ Finset.range T,
              ∑ u ∈ A, ∑ v ∈ A, e ((ξ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (T : ℝ)) :=
            Finset.sum_congr rfl fun ξ _ => hnorm_sq ξ
      _ = ∑ u ∈ A, ∑ ξ ∈ Finset.range T,
              ∑ v ∈ A, e ((ξ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (T : ℝ)) :=
            Finset.sum_comm
      _ = ∑ u ∈ A, ∑ v ∈ A,
              ∑ ξ ∈ Finset.range T, e ((ξ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (T : ℝ)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u ∈ A, ∑ v ∈ A, if (T : ℤ) ∣ ((v : ℤ) - (u : ℤ)) then (T : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => sum_e_div_eq T hT ((v : ℤ) - (u : ℤ))
      _ = ∑ u ∈ A, (T : ℂ) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.sum_eq_single u]
            · simp
            · intro v hv hvu
              have huT := hA u hu
              have hvT := hA v hv
              rw [if_neg]
              intro hdvd
              rcases hdvd with ⟨m, hm⟩
              have hm0 : m = 0 := by nlinarith
              have : (v : ℤ) = (u : ℤ) := by nlinarith
              exact hvu (by exact_mod_cast this)
            · intro h; exact absurd hu h
      _ = (T : ℂ) * (A.card : ℂ) := by simp [mul_comm]
  exact_mod_cast hcomplex

/-- Pigeonhole principle on a finite set: some color class has cardinality at least `|S| / r`. -/
lemma exists_large_color_class {r : ℕ} (hr : 0 < r) (c : ℕ → Fin r) (S : Finset ℕ) :
    ∃ k : Fin r, S.card ≤ r * (S.filter (fun x => c x = k)).card := by
  by_contra h
  push Not at h
  have hsum : ∑ k : Fin r, r * (S.filter (fun x => c x = k)).card < ∑ _k : Fin r, S.card := by
    refine Finset.sum_lt_sum_of_nonempty ?_ (fun k _ => h k)
    exact ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [← Finset.mul_sum] at hsum
  have hpart : ∑ k : Fin r, (S.filter (fun x => c x = k)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨c x, hx, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  rw [hpart] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact lt_irrefl _ hsum

private lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ x ∈ s, f x) : ∃ x ∈ s, 0 < f x := by
  by_contra hall
  push Not at hall
  linarith [Finset.sum_nonpos hall]

/-- Main finite-Fourier coloring reduction: if all nonzero Fourier coefficients `muHat P N ξ`
are bounded by `1 / (6 * r)` for a sufficiently large `N`, then every `r`-coloring of `ℕ`
contains distinct positive integers `u ≠ v` of the same color with `u + v = P(n)`. -/
theorem exists_monochromatic_of_fourier_decay (P : NormalizedPoly) {r : ℕ} (hr : 1 ≤ r)
    (c : ℕ → Fin r) {N : ℕ} (hN : 2 ≤ N)
    (hT6 : 6 ≤ P.evalNat N)
    (hN_large : 6 * r * P.deg < N)
    (hdecay : ∀ ξ : ℕ, 1 ≤ ξ → ξ < P.evalNat N → ‖muHat P N ξ‖ ≤ 1 / (6 * (r : ℝ))) :
    ∃ u v n : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧ c u = c v ∧ u + v = P.evalNat n := by
  set T := P.evalNat N
  have hT_pos : 0 < T := by omega
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hT_ne_C : (T : ℂ) ≠ 0 := by exact_mod_cast hT_pos.ne'
  set H := (T - 1) / 2
  set I : Finset ℕ := Finset.Icc 1 H
  have hI_card : I.card = H := by
    simp [I, Nat.card_Icc]
  obtain ⟨col, hcol⟩ := exists_large_color_class (by omega : 0 < r) c I
  set A : Finset ℕ := I.filter (fun x => c x = col)
  have hA_sub : ∀ u ∈ A, 1 ≤ u ∧ u ≤ H := by
    intro u hu
    simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at hu
    exact hu.1
  have hA_lt_T : ∀ u ∈ A, u < T := by
    intro u hu
    have := (hA_sub u hu).2
    omega
  have hH_ge : T ≤ 3 * H := by omega
  have hA_card_lower : (T : ℝ) / (3 * (r : ℝ)) ≤ (A.card : ℝ) := by
    have h1 : T ≤ 3 * (r * A.card) := by
      have h2 : H ≤ r * A.card := by simpa [hI_card] using hcol
      omega
    have h1R : (T : ℝ) ≤ 3 * (r : ℝ) * (A.card : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using h1 : T ≤ 3 * r * A.card)
    have hr_pos : (0 : ℝ) < 3 * (r : ℝ) := by positivity
    exact (div_le_iff₀ hr_pos).mpr (by linarith)
  have hA_card_pos : (0 : ℝ) < (A.card : ℝ) := by
    have hr_pos : (0 : ℝ) < 3 * (r : ℝ) := by positivity
    exact lt_of_lt_of_le (div_pos hT_real_pos hr_pos) hA_card_lower
  -- Define the total weighted representation count W in ℝ
  set W : ℝ :=
    ∑ u ∈ A, ∑ v ∈ A, ∑ n ∈ Finset.range N,
      if u + v = P.evalNat n then (P.gap n : ℝ) / (T : ℝ) else 0
  -- Express (W : ℂ) via discrete Fourier inversion
  have hW_fourier :
      (W : ℂ) = ((T : ℂ)⁻¹) * ∑ ξ ∈ Finset.range T,
        muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2 := by
    have hstep1 : (W : ℂ) =
        ∑ u ∈ A, ∑ v ∈ A, ∑ n ∈ Finset.range N,
          ((P.gap n : ℂ) / (T : ℂ)) *
            ((T : ℂ)⁻¹ * ∑ ξ ∈ Finset.range T,
              e ((ξ : ℝ) * (((P.evalNat n : ℤ) - (u : ℤ) - (v : ℤ) : ℤ) : ℝ) / (T : ℝ))) := by
      simp only [W, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u hu =>
        Finset.sum_congr rfl fun v hv =>
          Finset.sum_congr rfl fun n hn => ?_
      rw [sum_e_div_eq T hT_pos ((P.evalNat n : ℤ) - (u : ℤ) - (v : ℤ))]
      have huH := hA_sub u hu
      have hvH := hA_sub v hv
      have hnT : P.evalNat n < T := P.evalNat_strictMono (Finset.mem_range.mp hn)
      have huv_lt : u + v < T := by omega
      have hdvd_iff : (T : ℤ) ∣ ((P.evalNat n : ℤ) - (u : ℤ) - (v : ℤ)) ↔ u + v = P.evalNat n := by
        constructor
        · rintro ⟨m, hm⟩
          have hm0 : m = 0 := by nlinarith
          have heqZ : (u : ℤ) + (v : ℤ) = (P.evalNat n : ℤ) := by nlinarith
          exact_mod_cast heqZ
        · intro heq
          refine ⟨0, ?_⟩
          omega
      by_cases heq : u + v = P.evalNat n
      · rw [if_pos heq, if_pos (hdvd_iff.mpr heq), inv_mul_cancel₀ hT_ne_C, mul_one]
        push_cast
        rfl
      · rw [if_neg heq, if_neg (mt hdvd_iff.mp heq)]
        simp
    rw [hstep1]
    -- Expand and interchange summation order
    have hfactor : ∀ u v n,
        ((P.gap n : ℂ) / (T : ℂ)) *
          ((T : ℂ)⁻¹ * ∑ ξ ∈ Finset.range T,
            e ((ξ : ℝ) * (((P.evalNat n : ℤ) - (u : ℤ) - (v : ℤ) : ℤ) : ℝ) / (T : ℝ))) =
        ∑ ξ ∈ Finset.range T,
          ((T : ℂ)⁻¹ * ((T : ℂ)⁻¹ * ((P.gap n : ℂ) *
            e ((ξ : ℝ) * (P.evalNat n : ℝ) / (T : ℝ))))) *
          (e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ))) * e (-((ξ : ℝ) * (v : ℝ) / (T : ℝ)))) := by
      intro u v n
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have he_split :
          e ((ξ : ℝ) * (((P.evalNat n : ℤ) - (u : ℤ) - (v : ℤ) : ℤ) : ℝ) / (T : ℝ)) =
            e ((ξ : ℝ) * (P.evalNat n : ℝ) / (T : ℝ)) *
              (e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ))) * e (-((ξ : ℝ) * (v : ℝ) / (T : ℝ)))) := by
        rw [← e_add, ← e_add]
        congr 1
        push_cast
        ring
      rw [he_split, div_eq_mul_inv]
      ring
    simp_rw [hfactor]
    -- Pull the ξ-sum to the outside
    have hswap1 : ∀ u v,
        ∑ n ∈ Finset.range N, ∑ ξ ∈ Finset.range T,
          ((T : ℂ)⁻¹ * ((T : ℂ)⁻¹ * ((P.gap n : ℂ) *
            e ((ξ : ℝ) * (P.evalNat n : ℝ) / (T : ℝ))))) *
          (e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ))) * e (-((ξ : ℝ) * (v : ℝ) / (T : ℝ)))) =
        ∑ ξ ∈ Finset.range T,
          ((T : ℂ)⁻¹ * muHat P N ξ) *
          (e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ))) * e (-((ξ : ℝ) * (v : ℝ) / (T : ℝ)))) := by
      intro u v
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    simp_rw [hswap1]
    have hswap2 : ∀ u : ℕ,
        ∑ v ∈ A, ∑ ξ ∈ Finset.range T,
          ((T : ℂ)⁻¹ * muHat P N ξ) *
          (e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ))) * e (-((ξ : ℝ) * (v : ℝ) / (T : ℝ)))) =
        ∑ ξ ∈ Finset.range T,
          (((T : ℂ)⁻¹ * muHat P N ξ) * e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) *
          (∑ v ∈ A, e (-((ξ : ℝ) * (v : ℝ) / (T : ℝ)))) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    refine (Finset.sum_congr rfl fun u _ => hswap2 u).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
    ring
  -- Separate ξ = 0 from 1 ≤ ξ < T to get the lower bound on W
  have hW_lower : (A.card : ℝ) ^ 2 / (T : ℝ) - (1 / (6 * (r : ℝ))) * (A.card : ℝ) ≤ W := by
    have hsplit : ∑ ξ ∈ Finset.range T,
        muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2 =
        (A.card : ℂ) ^ 2 +
        ∑ ξ ∈ (Finset.range T).erase 0,
          muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hT_pos)]
      congr 1
      rw [muHat_zero P N (by omega), one_mul]
      have h0 : ∑ u ∈ A, e (-(((0 : ℕ) : ℝ) * (u : ℝ) / (T : ℝ))) = (A.card : ℂ) := by
        have h1 : ∀ u ∈ A, e (-(((0 : ℕ) : ℝ) * (u : ℝ) / (T : ℝ))) = (1 : ℂ) := by
          intro u _
          have : -(((0 : ℕ) : ℝ) * (u : ℝ) / (T : ℝ)) = 0 := by simp
          rw [this, e_zero]
        rw [Finset.sum_congr rfl h1]
        simp
      rw [h0]
    have hdiff_eq : (W : ℂ) - ((A.card : ℂ) ^ 2 / (T : ℂ)) =
        ((T : ℂ)⁻¹) * ∑ ξ ∈ (Finset.range T).erase 0,
          muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2 := by
      rw [hW_fourier, hsplit, mul_add, div_eq_inv_mul]
      ring
    have hdiff_norm : ‖(W : ℂ) - ((A.card : ℂ) ^ 2 / (T : ℂ))‖ ≤
        (1 / (6 * (r : ℝ))) * (A.card : ℝ) := by
      rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_bound :
          ‖∑ ξ ∈ (Finset.range T).erase 0,
              muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2‖ ≤
            (1 / (6 * (r : ℝ))) * ((T : ℝ) * (A.card : ℝ)) := by
        calc
          ‖∑ ξ ∈ (Finset.range T).erase 0,
              muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2‖
              ≤ ∑ ξ ∈ (Finset.range T).erase 0,
                  ‖muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2‖ :=
                norm_sum_le _ _
          _ = ∑ ξ ∈ (Finset.range T).erase 0,
                ‖muHat P N ξ‖ * ‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ ^ 2 := by
                refine Finset.sum_congr rfl fun ξ _ => ?_
                rw [norm_mul, norm_pow]
          _ ≤ ∑ ξ ∈ (Finset.range T).erase 0,
                (1 / (6 * (r : ℝ))) * ‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ ^ 2 := by
                refine Finset.sum_le_sum fun ξ hξ => ?_
                rw [Finset.mem_erase, Finset.mem_range] at hξ
                have hξ1 : 1 ≤ ξ := by omega
                exact mul_le_mul_of_nonneg_right (hdecay ξ hξ1 hξ.2) (sq_nonneg _)
          _ ≤ ∑ ξ ∈ Finset.range T,
                (1 / (6 * (r : ℝ))) * ‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ ^ 2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _) ?_
                intro ξ _ _
                positivity
          _ = (1 / (6 * (r : ℝ))) *
                ∑ ξ ∈ Finset.range T, ‖∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ = (1 / (6 * (r : ℝ))) * ((T : ℝ) * (A.card : ℝ)) := by
                rw [parseval_indicator T hT_pos A hA_lt_T]
      calc
        (T : ℝ)⁻¹ * ‖∑ ξ ∈ (Finset.range T).erase 0,
            muHat P N ξ * (∑ u ∈ A, e (-((ξ : ℝ) * (u : ℝ) / (T : ℝ)))) ^ 2‖
            ≤ (T : ℝ)⁻¹ * ((1 / (6 * (r : ℝ))) * ((T : ℝ) * (A.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hT_real_pos.le)
        _ = (1 / (6 * (r : ℝ))) * (A.card : ℝ) := by
              field_simp [hT_real_pos.ne']
    have hreal_abs : |W - (A.card : ℝ) ^ 2 / (T : ℝ)| ≤ (1 / (6 * (r : ℝ))) * (A.card : ℝ) := by
      have heq : (W : ℂ) - ((A.card : ℂ) ^ 2 / (T : ℂ)) =
          ((W - (A.card : ℝ) ^ 2 / (T : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at hdiff_norm
      exact hdiff_norm
    linarith [(abs_le.mp hreal_abs).1]
  -- Bound the diagonal contribution u = v
  set W_diag : ℝ :=
    ∑ u ∈ A, ∑ n ∈ Finset.range N,
      if u + u = P.evalNat n then (P.gap n : ℝ) / (T : ℝ) else 0
  have hW_diag_le : W_diag ≤ (A.card : ℝ) * ((P.deg : ℝ) / (N : ℝ)) := by
    have hgap_bound : ∀ n ∈ Finset.range N, (P.gap n : ℝ) / (T : ℝ) ≤ (P.deg : ℝ) / (N : ℝ) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have h1 : P.gap n ≤ P.gap (N - 1) := P.gap_mono (by omega)
      have h2 : N * P.gap (N - 1) ≤ P.deg * T := P.mul_gap_pred_le_deg_mul_evalNat N (by omega)
      have h3 : N * P.gap n ≤ P.deg * T := le_trans (Nat.mul_le_mul_left N h1) h2
      have h3R : (N : ℝ) * (P.gap n : ℝ) ≤ (P.deg : ℝ) * (T : ℝ) := by exact_mod_cast h3
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [div_le_div_iff₀ hT_real_pos hN_pos]
      linarith
    calc
      W_diag ≤ ∑ _u ∈ A, ((P.deg : ℝ) / (N : ℝ)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hex : ∃ n ∈ Finset.range N, u + u = P.evalNat n
        · rcases hex with ⟨n₀, hn₀, heq₀⟩
          rw [Finset.sum_eq_single n₀]
          · rw [if_pos heq₀]
            exact hgap_bound n₀ hn₀
          · intro n _ hne
            rw [if_neg]
            intro heq
            exact hne (P.evalNat_strictMono.injective (heq.symm.trans heq₀))
          · intro h; exact absurd hn₀ h
        · push Not at hex
          have hzero : ∑ n ∈ Finset.range N,
              (if u + u = P.evalNat n then (P.gap n : ℝ) / (T : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun n hn => if_neg (hex n hn)
          rw [hzero]
          positivity
      _ = (A.card : ℝ) * ((P.deg : ℝ) / (N : ℝ)) := by simp
  -- Compare W and W_diag to obtain strict inequality W_diag < W
  have hW_gt_diag : W_diag < W := by
    have hdeg_lt : (P.deg : ℝ) / (N : ℝ) < 1 / (6 * (r : ℝ)) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hr6_pos : (0 : ℝ) < 6 * (r : ℝ) := by positivity
      rw [div_lt_div_iff₀ hN_pos hr6_pos]
      have hcast : (6 * r * P.deg : ℝ) < (N : ℝ) := by exact_mod_cast hN_large
      linarith
    have hA_div_T : 1 / (3 * (r : ℝ)) ≤ (A.card : ℝ) / (T : ℝ) := by
      have hr3_pos : (0 : ℝ) < 3 * (r : ℝ) := by positivity
      rw [div_le_div_iff₀ hr3_pos hT_real_pos]
      have h1 := (div_le_iff₀ hr3_pos).mp hA_card_lower
      linarith
    have hmargin : (A.card : ℝ) * ((P.deg : ℝ) / (N : ℝ)) <
        (A.card : ℝ) ^ 2 / (T : ℝ) - (1 / (6 * (r : ℝ))) * (A.card : ℝ) := by
      have h1 : (P.deg : ℝ) / (N : ℝ) < (A.card : ℝ) / (T : ℝ) - 1 / (6 * (r : ℝ)) := by
        have hhalf : 1 / (3 * (r : ℝ)) - 1 / (6 * (r : ℝ)) = 1 / (6 * (r : ℝ)) := by
          have hr_ne : (r : ℝ) ≠ 0 := by positivity
          field_simp [hr_ne]
          ring
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 hA_card_pos
      have h3 : (A.card : ℝ) * ((A.card : ℝ) / (T : ℝ) - 1 / (6 * (r : ℝ))) =
          (A.card : ℝ) ^ 2 / (T : ℝ) - (1 / (6 * (r : ℝ))) * (A.card : ℝ) := by ring
      linarith
    linarith
  -- Extract an off-diagonal pair u ≠ v in A with u + v = P.evalNat n
  have hW_split : W = W_diag +
      ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ n ∈ Finset.range N,
        if u + v = P.evalNat n then (P.gap n : ℝ) / (T : ℝ) else 0 := by
    simp only [W, W_diag]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    exact (Finset.add_sum_erase A
      (fun v => ∑ n ∈ Finset.range N, if u + v = P.evalNat n then (P.gap n : ℝ) / (T : ℝ) else 0)
      hu).symm
  have hoff_pos : 0 < ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ n ∈ Finset.range N,
      if u + v = P.evalNat n then (P.gap n : ℝ) / (T : ℝ) else 0 := by linarith
  obtain ⟨u, hu, hu_pos⟩ := exists_pos_of_sum_pos hoff_pos
  obtain ⟨v, hv, hv_pos⟩ := exists_pos_of_sum_pos hu_pos
  obtain ⟨n, hn, hn_pos⟩ := exists_pos_of_sum_pos hv_pos
  rw [Finset.mem_erase] at hv
  have heq : u + v = P.evalNat n := by
    by_contra hne
    rw [if_neg hne] at hn_pos
    exact lt_irrefl 0 hn_pos
  have hu_col : c u = col := (Finset.mem_filter.mp hu).2
  have hv_col : c v = col := (Finset.mem_filter.mp hv.2).2
  exact ⟨u, v, n, by have := (hA_sub u hu).1; omega, by have := (hA_sub v hv.2).1; omega,
    hv.1.symm, hu_col.trans hv_col.symm, heq⟩

end Erdos439
