/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Statement
public import Erdos1122.Primes
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Normalization Lemma (Lemma 4.1)

For an additive function `f` that is not finitely distributed (`¬ ∃ c, TruncatedPrimeSummable f c`)
and a fixed parameter `M > 0`, constructs scale and drift parameters `s_X → ∞` and `c_X → 0`
minimizing the truncated prime-reciprocal energy
`W_X(s) = min_{c ∈ ℝ} {c^2 + ∑_{p ≤ X} min((f p / s - c log p)^2, 1) / p} = M`,
and establishes the first-order optimality identity and non-degeneracy `|u_p| ≠ 1`.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Erdos1122

noncomputable section

/-- Truncated prime-reciprocal objective `G_{X, s}(c)`. -/
def normObjective (f : ℕ → ℝ) (X s c : ℝ) : ℝ :=
  c ^ 2 + ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((f p / s - c * log (p : ℝ)) ^ 2) 1 / (p : ℝ)

/-- Minimum value `W_X(s) = inf_{c ∈ ℝ} G_{X, s}(c)`. -/
def normMin (f : ℕ → ℝ) (X s : ℝ) : ℝ :=
  sInf (Set.range (normObjective f X s))

private lemma normObjective_nonneg (f : ℕ → ℝ) (X s c : ℝ) : 0 ≤ normObjective f X s c := by
  dsimp [normObjective]
  refine add_nonneg (sq_nonneg c) (Finset.sum_nonneg fun p _ => div_nonneg ?_ (Nat.cast_nonneg p))
  exact le_min (sq_nonneg _) zero_le_one

private lemma normObjective_bddBelow (f : ℕ → ℝ) (X s : ℝ) :
    BddBelow (Set.range (normObjective f X s)) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact normObjective_nonneg f X s c⟩

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hg a (mem_insert_self a s)).add (ih fun i hi => hg i (mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι α : Type*} [DecidableEq ι] {l : Filter α} (s : Finset ι)
    (g : ι → α → ℝ) (L : ι → ℝ) (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, g i x) l (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hg a (mem_insert_self a s)).add (ih fun i hi => hg i (mem_insert_of_mem hi))

private lemma normObjective_continuous (f : ℕ → ℝ) (X s : ℝ) :
    Continuous (normObjective f X s) := by
  unfold normObjective
  refine (continuous_pow 2).add (continuous_sum_finset _ _ fun p _ => ?_)
  refine (Continuous.min ?_ continuous_const).div_const _
  exact ((continuous_const.sub (continuous_id.mul continuous_const)).pow 2)

private lemma normObjective_le_bound_zero (f : ℕ → ℝ) (X s : ℝ) :
    normObjective f X s 0 ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ) := by
  dsimp [normObjective]; rw [zero_pow (by norm_num), zero_add]
  exact Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg p)

/-- The minimum of `normObjective f X s` is attained at some `c` with `c^2 ≤ ∑_{p ≤ X} 1 / p`. -/
lemma normObjective_exists_min (f : ℕ → ℝ) (X s : ℝ) :
    ∃ c : ℝ, c ^ 2 ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ) ∧
      normObjective f X s c = normMin f X s ∧
      ∀ c' : ℝ, normObjective f X s c ≤ normObjective f X s c' := by
  let B : ℝ := ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  let R : ℝ := √B
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg B
  have hK : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨c, hc_mem, hc_min⟩ := hK.exists_isMinOn hne (normObjective_continuous f X s).continuousOn
  have hglobal : ∀ c' : ℝ, normObjective f X s c ≤ normObjective f X s c' := by
    intro c'
    by_cases hmem : c' ∈ Set.Icc (-R) R
    · exact hc_min hmem
    · have h0 : normObjective f X s c ≤ normObjective f X s 0 := hc_min ⟨by linarith, by linarith⟩
      have h0B : normObjective f X s 0 ≤ B := normObjective_le_bound_zero f X s
      have hc'R : R < |c'| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hc'B : B ≤ c' ^ 2 := by
        have h1 := pow_le_pow_left₀ hR_nn hc'R.le 2
        rwa [Real.sq_sqrt hB_nn, sq_abs] at h1
      have hc'obj : c' ^ 2 ≤ normObjective f X s c' := by
        dsimp [normObjective]
        have hsum : 0 ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, min ((f p / s - c' * log (p : ℝ)) ^ 2) 1 / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)
        linarith
      linarith
  have hc_sq : c ^ 2 ≤ B := by
    have h1 : |c| ≤ R := abs_le.2 hc_mem
    have h2 := pow_le_pow_left₀ (abs_nonneg c) h1 2
    rwa [sq_abs, Real.sq_sqrt hB_nn] at h2
  have hinf : normObjective f X s c = normMin f X s := by
    dsimp [normMin]
    refine le_antisymm ?_ (csInf_le (normObjective_bddBelow f X s) ⟨c, rfl⟩)
    exact le_csInf ⟨_, ⟨c, rfl⟩⟩ (by rintro _ ⟨c', rfl⟩; exact hglobal c')
  exact ⟨c, hc_sq, hinf, hglobal⟩

lemma normMin_le (f : ℕ → ℝ) (X s c : ℝ) : normMin f X s ≤ normObjective f X s c :=
  csInf_le (normObjective_bddBelow f X s) ⟨c, rfl⟩

lemma normMin_nonneg (f : ℕ → ℝ) (X s : ℝ) : 0 ≤ normMin f X s := by
  obtain ⟨c, _, heq, _⟩ := normObjective_exists_min f X s
  rw [← heq]; exact normObjective_nonneg f X s c

/-- `W_X(s)` is antitone in `s > 0`. -/
lemma normMin_antitoneOn (f : ℕ → ℝ) (X : ℝ) : AntitoneOn (normMin f X) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hs₁_pos : 0 < s₁ := hs₁
  have hs₂_pos : 0 < s₂ := hs₂
  obtain ⟨c₁, _, hmin₁, _⟩ := normObjective_exists_min f X s₁
  rw [← hmin₁]
  let c₂ : ℝ := (s₁ / s₂) * c₁
  refine (normMin_le f X s₂ c₂).trans ?_
  dsimp [normObjective, c₂]
  have hratio : s₁ / s₂ ≤ 1 := (div_le_one hs₂_pos).2 hle
  have hratio_nn : 0 ≤ s₁ / s₂ := by positivity
  have hc_le : ((s₁ / s₂) * c₁) ^ 2 ≤ c₁ ^ 2 := by
    rw [mul_pow]
    have hsq : (s₁ / s₂) ^ 2 ≤ 1 := by nlinarith only [hratio, hratio_nn]
    nlinarith only [hsq, sq_nonneg c₁]
  refine add_le_add hc_le (Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p))
  have heq : f p / s₂ - s₁ / s₂ * c₁ * log (p : ℝ) = (s₁ / s₂) * (f p / s₁ - c₁ * log (p : ℝ)) := by
    field_simp [hs₁_pos.ne', hs₂_pos.ne']
  rw [heq, mul_pow]
  have hsq : (s₁ / s₂) ^ 2 ≤ 1 := by nlinarith only [hratio, hratio_nn]
  have h1 : (s₁ / s₂) ^ 2 * (f p / s₁ - c₁ * log (p : ℝ)) ^ 2 ≤ (f p / s₁ - c₁ * log (p : ℝ)) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hsq
  exact min_le_min_right 1 h1

/-- `W_X(s)` is monotone in `X`. -/
lemma normMin_mono_X (f : ℕ → ℝ) (s : ℝ) {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) :
    normMin f X₁ s ≤ normMin f X₂ s := by
  obtain ⟨c₂, _, hmin₂, _⟩ := normObjective_exists_min f X₂ s
  rw [← hmin₂]
  refine (normMin_le f X₁ s c₂).trans ?_
  dsimp [normObjective]
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
    div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _))
  intro p hp
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans (Nat.floor_mono hX), hp.2⟩

/-- `W_X(s)` is continuous on `(0, ∞)`. -/
lemma normMin_continuousOn (f : ℕ → ℝ) (X : ℝ) : ContinuousOn (normMin f X) (Set.Ioi 0) := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀ := hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let P := Nat.primesLE ⌊X⌋₊
  let B : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  let R : ℝ := √B
  -- Bound `|G_{X, s}(c) - G_{X, s₀}(c)| ≤ M_lip * |s - s₀|` for `s > s₀ / 2` and `|c| ≤ R`!
  let M_lip : ℝ := ∑ p ∈ P, (|f p| * (3 * |f p| / s₀ + 2 * R * |log (p : ℝ)|)) / (s₀ ^ 2 / 2 * (p : ℝ)) + 1
  have hM_pos : 0 < M_lip := by
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun p _ => div_nonneg ?_ ?_) zero_lt_one
    · exact mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by positivity))
    · positivity
  refine ⟨min (s₀ / 2) (ε / (2 * M_lip)), lt_min (by positivity) (by positivity), fun s _ hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hs_lo : s₀ / 2 < s := by
    have h1 : |s - s₀| < s₀ / 2 := hdist.trans_le (min_le_left _ _)
    linarith [(abs_lt.1 h1).1]
  have hs_pos : 0 < s := by linarith
  have hpoint : ∀ c : ℝ, |c| ≤ R → |normObjective f X s c - normObjective f X s₀ c| ≤ M_lip * |s - s₀| := by
    intro c hc
    dsimp [normObjective]
    rw [show c ^ 2 + (∑ p ∈ P, min ((f p / s - c * log (p : ℝ)) ^ 2) 1 / (p : ℝ)) -
      (c ^ 2 + ∑ p ∈ P, min ((f p / s₀ - c * log (p : ℝ)) ^ 2) 1 / (p : ℝ)) =
      ∑ p ∈ P, (min ((f p / s - c * log (p : ℝ)) ^ 2) 1 - min ((f p / s₀ - c * log (p : ℝ)) ^ 2) 1) / (p : ℝ) by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p ∈ P,
        |(min ((f p / s - c * log (p : ℝ)) ^ 2) 1 - min ((f p / s₀ - c * log (p : ℝ)) ^ 2) 1) / (p : ℝ)| ≤
        ((|f p| * (3 * |f p| / s₀ + 2 * R * |log (p : ℝ)|)) / (s₀ ^ 2 / 2 * (p : ℝ))) * |s - s₀| := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos
      rw [abs_div, abs_of_pos hp_pos]
      have hmin_lip : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b => by
        rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
        · simp only [min_eq_left ha, min_eq_left hb, le_refl]
        · simp only [min_eq_left ha, min_eq_right hb]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · simp only [min_eq_right ha, min_eq_left hb]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · simp only [min_eq_right ha, min_eq_right hb, sub_self, abs_zero, abs_nonneg]
      have hsq_diff : |(f p / s - c * log (p : ℝ)) ^ 2 - (f p / s₀ - c * log (p : ℝ)) ^ 2| =
          |f p / s - f p / s₀| * |(f p / s - c * log (p : ℝ)) + (f p / s₀ - c * log (p : ℝ))| := by
        rw [← abs_mul]; congr 1; ring
      have h1 : |f p / s - f p / s₀| ≤ |f p| * |s - s₀| / (s₀ ^ 2 / 2) := by
        have heq : f p / s - f p / s₀ = f p * (s₀ - s) / (s * s₀) := by field_simp [hs_pos.ne', hs₀_pos.ne']
        rw [heq, abs_div, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hs_pos hs₀_pos)]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hs_lo, hs₀_pos])
      have h2 : |(f p / s - c * log (p : ℝ)) + (f p / s₀ - c * log (p : ℝ))| ≤
          3 * |f p| / s₀ + 2 * R * |log (p : ℝ)| := by
        have htri := (abs_add_le (f p / s - c * log (p : ℝ)) (f p / s₀ - c * log (p : ℝ))).trans
          (add_le_add (abs_sub (f p / s) (c * log (p : ℝ))) (abs_sub (f p / s₀) (c * log (p : ℝ))))
        have hfs : |f p / s| ≤ 2 * |f p| / s₀ := by
          rw [abs_div, abs_of_pos hs_pos, div_le_div_iff₀ hs_pos hs₀_pos]
          nlinarith only [hs_lo, abs_nonneg (f p)]
        have hfs0 : |f p / s₀| = |f p| / s₀ := by rw [abs_div, abs_of_pos hs₀_pos]
        have hcl : |c * log (p : ℝ)| ≤ R * |log (p : ℝ)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        linarith [show 2 * |f p| / s₀ + |f p| / s₀ = 3 * |f p| / s₀ by ring]
      calc |min ((f p / s - c * log (p : ℝ)) ^ 2) 1 - min ((f p / s₀ - c * log (p : ℝ)) ^ 2) 1| / (p : ℝ)
          ≤ |(f p / s - c * log (p : ℝ)) ^ 2 - (f p / s₀ - c * log (p : ℝ)) ^ 2| / (p : ℝ) :=
            div_le_div_of_nonneg_right (hmin_lip _ _) hp_pos.le
        _ = (|f p / s - f p / s₀| * |(f p / s - c * log (p : ℝ)) + (f p / s₀ - c * log (p : ℝ))|) / (p : ℝ) := by
            rw [hsq_diff]
        _ ≤ ((|f p| * |s - s₀| / (s₀ ^ 2 / 2)) * (3 * |f p| / s₀ + 2 * R * |log (p : ℝ)|)) / (p : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) hp_pos.le
        _ = ((|f p| * (3 * |f p| / s₀ + 2 * R * |log (p : ℝ)|)) / (s₀ ^ 2 / 2 * (p : ℝ))) * |s - s₀| := by ring
    calc ∑ p ∈ P, |(min ((f p / s - c * log (p : ℝ)) ^ 2) 1 - min ((f p / s₀ - c * log (p : ℝ)) ^ 2) 1) / (p : ℝ)|
        ≤ ∑ p ∈ P, ((|f p| * (3 * |f p| / s₀ + 2 * R * |log (p : ℝ)|)) / (s₀ ^ 2 / 2 * (p : ℝ))) * |s - s₀| :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ P, (|f p| * (3 * |f p| / s₀ + 2 * R * |log (p : ℝ)|)) / (s₀ ^ 2 / 2 * (p : ℝ))) * |s - s₀| := by
          rw [← Finset.sum_mul]
      _ ≤ M_lip * |s - s₀| := mul_le_mul_of_nonneg_right (by dsimp [M_lip]; linarith) (abs_nonneg _)
  obtain ⟨c_s, hcs_sq, hcs_eq, _⟩ := normObjective_exists_min f X s
  obtain ⟨c_0, hc0_sq, hc0_eq, _⟩ := normObjective_exists_min f X s₀
  have hcs_abs : |c_s| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq
  have hc0_abs : |c_0| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hc0_sq
  have h1 : normMin f X s - normMin f X s₀ ≤ M_lip * |s - s₀| := by
    have hle := normMin_le f X s c_0
    rw [← hc0_eq]
    have hp := (abs_le.1 (hpoint c_0 hc0_abs)).2
    linarith
  have h2 : normMin f X s₀ - normMin f X s ≤ M_lip * |s - s₀| := by
    have hle := normMin_le f X s₀ c_s
    rw [← hcs_eq]
    have hp := (abs_le.1 (hpoint c_s hcs_abs)).1
    linarith
  have hlt : M_lip * |s - s₀| < ε := by
    have hdist2 : |s - s₀| < ε / (2 * M_lip) := hdist.trans_le (min_le_right _ _)
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * M_lip)).1 hdist2
    nlinarith only [h1, hε]
  exact (abs_le.2 ⟨by linarith, by linarith⟩).trans_lt hlt

/-- For fixed `X`, `W_X(s) → 0` as `s → ∞`. -/
lemma normMin_tendsto_zero (f : ℕ → ℝ) (X : ℝ) :
    Tendsto (normMin f X) atTop (𝓝 0) := by
  have hbound : ∀ s : ℝ, 0 < s → normMin f X s ≤ (∑ p ∈ Nat.primesLE ⌊X⌋₊, (f p) ^ 2 / (p : ℝ)) / s ^ 2 := by
    intro s _
    refine (normMin_le f X s 0).trans ?_
    dsimp [normObjective]; rw [zero_pow (by norm_num), zero_add, Finset.sum_div]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [zero_mul, sub_zero]
    calc min ((f p / s) ^ 2) 1 / (p : ℝ)
        ≤ (f p / s) ^ 2 / (p : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg p)
      _ = (f p) ^ 2 / (p : ℝ) / s ^ 2 := by rw [div_pow]; ring
  let A : ℝ := ∑ p ∈ Nat.primesLE ⌊X⌋₊, (f p) ^ 2 / (p : ℝ)
  have hlim : Tendsto (fun s : ℝ => A / s ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0) : Tendsto (fun s : ℝ => s ^ 2) atTop atTop)
  refine squeeze_zero' (Eventually.of_forall fun s => normMin_nonneg f X s) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact hbound s hs

/-- If `f` is not finitely distributed, then `W_X(s) → ∞` as `X → ∞` for every fixed `s > 0`. -/
lemma normMin_tendsto_atTop_X {f : ℕ → ℝ} (hnot : ¬ ∃ c : ℝ, TruncatedPrimeSummable f c)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun X : ℝ => normMin f X s) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro W
  by_contra h
  push Not at h
  have hbdd : ∀ X : ℝ, normMin f X s ≤ W := fun X => by
    obtain ⟨Y, hXY, hYW⟩ := h X
    exact (normMin_mono_X f s hXY).trans hYW.le
  have hW_nn : 0 ≤ W := (normMin_nonneg f 2 s).trans (hbdd 2)
  -- For each `N : ℕ`, pick a minimizer `c_N ∈ [-√W, √W]` of `normObjective f N s`.
  have hpick : ∀ N : ℕ, ∃ c : ℝ, c ∈ Set.Icc (-√W) (√W) ∧ normObjective f (N : ℝ) s c ≤ W := by
    intro N
    obtain ⟨c, _, heq, _⟩ := normObjective_exists_min f (N : ℝ) s
    have hleW : normObjective f (N : ℝ) s c ≤ W := heq.le.trans (hbdd N)
    have hc_sq : c ^ 2 ≤ W := by
      have hsum : 0 ≤ ∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊, min ((f p / s - c * log (p : ℝ)) ^ 2) 1 / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)
      dsimp [normObjective] at hleW; linarith
    have hc_abs : |c| ≤ √W := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hc_sq
    exact ⟨c, abs_le.1 hc_abs, hleW⟩
  choose c_seq hc_mem hc_bd using hpick
  obtain ⟨c₀, _, φ, hφ_mono, hc_lim⟩ := isCompact_Icc.tendsto_subseq hc_mem
  -- For every finite set `S` of primes, pass to the limit `k → ∞` along `φ k`!
  have hfin_bd : ∀ S : Finset {p : ℕ // p.Prime},
      ∑ p ∈ S, min ((f p.val / s - c₀ * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ) ≤ W := by
    intro S
    let M_S : ℕ := S.sup (fun p => p.val)
    have hcont : Continuous (fun c : ℝ => ∑ p ∈ S, min ((f p.val / s - c * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ)) :=
      continuous_sum_finset S _ fun p _ =>
        (Continuous.min ((continuous_const.sub (continuous_id.mul continuous_const)).pow 2) continuous_const).div_const _
    have htend := (hcont.tendsto c₀).comp hc_lim
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop M_S] with k hk
    have hM_le : M_S ≤ φ k := hk.trans (hφ_mono.id_le k)
    have hsub : S.image Subtype.val ⊆ Nat.primesLE ⌊(φ k : ℝ)⌋₊ := by
      intro p hp
      obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.1 hp
      rw [Nat.mem_primesLE, Nat.floor_natCast]
      exact ⟨(Finset.le_sup (f := fun r : {p : ℕ // p.Prime} => r.val) hqS).trans hM_le, q.property⟩
    have hsum_img : ∑ p ∈ S, min ((f p.val / s - c_seq (φ k) * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ) =
        ∑ p ∈ S.image Subtype.val, min ((f p / s - c_seq (φ k) * log (p : ℝ)) ^ 2) 1 / (p : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    dsimp only [Function.comp_apply]
    rw [hsum_img]
    have h1 : ∑ p ∈ S.image Subtype.val, min ((f p / s - c_seq (φ k) * log (p : ℝ)) ^ 2) 1 / (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE ⌊(φ k : ℝ)⌋₊, min ((f p / s - c_seq (φ k) * log (p : ℝ)) ^ 2) 1 / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)
    have h2 := hc_bd (φ k)
    dsimp [normObjective] at h2
    linarith [sq_nonneg (c_seq (φ k))]
  -- Rescale `min (t^2) 1 ≤ max (s^2) 1 * min ((t / s)^2) 1` to get `TruncatedPrimeSummable f (s * c₀)`!
  apply hnot
  refine ⟨s * c₀, summable_of_sum_le (fun p => div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _))
    (c := max (s ^ 2) 1 * W) fun S => ?_⟩
  have hpt : ∀ p ∈ S, min ((f p.val - (s * c₀) * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ) ≤
      max (s ^ 2) 1 * (min ((f p.val / s - c₀ * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ)) := by
    intro p _
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p.val)
    have hscale : (f p.val - (s * c₀) * log (p.val : ℝ)) ^ 2 = s ^ 2 * (f p.val / s - c₀ * log (p.val : ℝ)) ^ 2 := by
      field_simp [hs.ne']
    rw [hscale]
    rcases le_total ((f p.val / s - c₀ * log (p.val : ℝ)) ^ 2) 1 with hle | hge
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · rw [min_eq_right hge, mul_one]
      exact (min_le_right _ _).trans (le_max_right _ _)
  calc ∑ p ∈ S, min ((f p.val - (s * c₀) * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ)
      ≤ ∑ p ∈ S, max (s ^ 2) 1 * (min ((f p.val / s - c₀ * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = max (s ^ 2) 1 * ∑ p ∈ S, min ((f p.val / s - c₀ * log (p.val : ℝ)) ^ 2) 1 / (p.val : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ max (s ^ 2) 1 * W := mul_le_mul_of_nonneg_left (hfin_bd S) (le_trans zero_le_one (le_max_right _ _))

/-- First-order optimality condition and non-degeneracy `|u_p| ≠ 1` at any minimizer `c`
of `normObjective f X s`. -/
lemma normObjective_first_order {f : ℕ → ℝ} {X s c : ℝ}
    (hmin : ∀ c' : ℝ, normObjective f X s c ≤ normObjective f X s c') :
    let u : ℕ → ℝ := fun p => f p / s - c * log (p : ℝ)
    (∀ p ∈ Nat.primesLE ⌊X⌋₊, |u p| ≠ 1) ∧
    ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p => |u p| < 1), u p * log (p : ℝ) / (p : ℝ) = c := by
  intro u
  let P := Nat.primesLE ⌊X⌋₊
  -- For any `J ⊆ P`, define the smooth quadratic upper envelope `Q_J(t)`.
  let Q : Finset ℕ → ℝ → ℝ := fun J t =>
    t ^ 2 + (∑ p ∈ J, (f p / s - t * log (p : ℝ)) ^ 2 / (p : ℝ)) +
      ∑ p ∈ P \ J, (1 : ℝ) / (p : ℝ)
  have hQ_ge : ∀ J : Finset ℕ, J ⊆ P → ∀ t : ℝ, normObjective f X s t ≤ Q J t := by
    intro J hJ t
    dsimp [normObjective, Q]
    rw [← Finset.sum_sdiff hJ]
    have h1 : ∑ p ∈ J, min ((f p / s - t * log (p : ℝ)) ^ 2) 1 / (p : ℝ) ≤
        ∑ p ∈ J, (f p / s - t * log (p : ℝ)) ^ 2 / (p : ℝ) :=
      Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg p)
    have h2 : ∑ p ∈ P \ J, min ((f p / s - t * log (p : ℝ)) ^ 2) 1 / (p : ℝ) ≤
        ∑ p ∈ P \ J, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg p)
    linarith
  have hQ_deriv : ∀ J : Finset ℕ,
      HasDerivAt (Q J) (2 * c - 2 * ∑ p ∈ J, u p * log (p : ℝ) / (p : ℝ)) c := by
    intro J
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * c) c := by
      simpa using hasDerivAt_pow 2 c
    have h2 : HasDerivAt (fun t : ℝ => ∑ p ∈ J, (f p / s - t * log (p : ℝ)) ^ 2 / (p : ℝ))
        (∑ p ∈ J, -(2 * u p * log (p : ℝ) / (p : ℝ))) c := by
      refine HasDerivAt.fun_sum fun p _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => f p / s - t * log (p : ℝ)) (-log (p : ℝ)) c := by
        simpa using ((hasDerivAt_id c).mul_const (log (p : ℝ))).const_sub (f p / s)
      have hsq := (hlin.pow 2).div_const (p : ℝ)
      convert hsq using 1
      dsimp [u]; ring
    have h3 : HasDerivAt (fun _ : ℝ => ∑ p ∈ P \ J, (1 : ℝ) / (p : ℝ)) 0 c := hasDerivAt_const c _
    convert (h1.add h2).add h3 using 1
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    have : ∑ p ∈ J, 2 * (u p * log (p : ℝ) / (p : ℝ)) = ∑ p ∈ J, 2 * u p * log (p : ℝ) / (p : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  have hQ_zero : ∀ J : Finset ℕ, J ⊆ P → Q J c = normObjective f X s c →
      ∑ p ∈ J, u p * log (p : ℝ) / (p : ℝ) = c := by
    intro J hJ hQeq
    have hloc : IsLocalMin (Q J) c := Filter.Eventually.of_forall fun t => by
      rw [hQeq]; exact (hmin t).trans (hQ_ge J hJ t)
    have hdz := hloc.hasDerivAt_eq_zero (hQ_deriv J)
    linarith
  let J₀ : Finset ℕ := P.filter (fun p => |u p| < 1)
  have hJ0_sub : J₀ ⊆ P := Finset.filter_subset _ _
  have hQ_J0 : Q J₀ c = normObjective f X s c := by
    dsimp [Q, normObjective]
    rw [← Finset.sum_sdiff hJ0_sub]
    have h1 : ∑ p ∈ J₀, (u p) ^ 2 / (p : ℝ) = ∑ p ∈ J₀, min ((u p) ^ 2) 1 / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hlt : |u p| < 1 := (mem_filter.1 hp).2
      have hsq : (u p) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2; rwa [sq_abs, one_pow] at this
      rw [min_eq_left hsq]
    have h2 : ∑ p ∈ P \ J₀, (1 : ℝ) / (p : ℝ) = ∑ p ∈ P \ J₀, min ((u p) ^ 2) 1 / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hge : 1 ≤ |u p| := by
        have := (mem_sdiff.1 hp).2
        simp only [J₀, mem_filter, (mem_sdiff.1 hp).1, true_and, not_lt] at this; exact this
      have hsq : 1 ≤ (u p) ^ 2 := by
        have := pow_le_pow_left₀ zero_le_one hge 2; rwa [sq_abs, one_pow] at this
      rw [min_eq_right hsq]
    dsimp [u] at h1 h2; linarith
  have hsum_J0 : ∑ p ∈ J₀, u p * log (p : ℝ) / (p : ℝ) = c := hQ_zero J₀ hJ0_sub hQ_J0
  refine ⟨fun q hq habs => ?_, hsum_J0⟩
  have hq_notJ0 : q ∉ J₀ := by simp [J₀, habs]
  let J₁ : Finset ℕ := insert q J₀
  have hJ1_sub : J₁ ⊆ P := Finset.insert_subset hq hJ0_sub
  have hQ_J1 : Q J₁ c = normObjective f X s c := by
    rw [← hQ_J0]
    dsimp [Q]
    have hsq1 : (f q / s - c * log (q : ℝ)) ^ 2 = 1 := by
      have : |u q| ^ 2 = 1 ^ 2 := by rw [habs]
      rwa [sq_abs, one_pow] at this
    have hq_sdiff : q ∈ P \ J₀ := mem_sdiff.2 ⟨hq, hq_notJ0⟩
    have hsdiff_eq : P \ J₁ = (P \ J₀).erase q := by
      ext p; simp only [J₁, Finset.mem_sdiff, mem_insert, mem_erase]; tauto
    rw [Finset.sum_insert hq_notJ0, hsdiff_eq, hsq1,
      ← Finset.add_sum_erase (P \ J₀) (fun p => (1 : ℝ) / (p : ℝ)) hq_sdiff]
    ring
  have hsum_J1 : ∑ p ∈ J₁, u p * log (p : ℝ) / (p : ℝ) = c := hQ_zero J₁ hJ1_sub hQ_J1
  rw [Finset.sum_insert hq_notJ0, hsum_J0] at hsum_J1
  have huq_ne : u q ≠ 0 := fun h => by rw [h, abs_zero] at habs; norm_num at habs
  have hq_pr := (Nat.mem_primesLE.1 hq).2
  have hlog_pos : 0 < log (q : ℝ) := Real.log_pos (by exact_mod_cast hq_pr.one_lt)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pr.pos
  have hterm_ne : u q * log (q : ℝ) / (q : ℝ) ≠ 0 := div_ne_zero (mul_ne_zero huq_ne hlog_pos.ne') hq_pos.ne'
  exact hterm_ne (by linarith)

/-- **Lemma 4.1 (Normalization)**:
If `f` is not finitely distributed (`¬ ∃ c, TruncatedPrimeSummable f c`) and `M > 0`,
then for all sufficiently large `X` there exist `s X > 0` and `c X ∈ ℝ` attaining the minimum
`W_X(s X) = M`, with `s X → ∞`, `c X → 0`, `|u_p| ≠ 1`, and `∑_{|u_p| < 1} u_p log p / p = c X`. -/
theorem lemma_4_1_normalization {f : ℕ → ℝ} (hnot : ¬ ∃ c : ℝ, TruncatedPrimeSummable f c)
    {M : ℝ} (hM : 0 < M) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∃ s c : ℝ → ℝ,
      (∀ X : ℝ, X₀ ≤ X →
        0 < s X ∧
        normObjective f X (s X) (c X) = M ∧
        (∀ c' : ℝ, M ≤ normObjective f X (s X) c')) ∧
      Tendsto s atTop atTop ∧
      Tendsto c atTop (𝓝 0) ∧
      (∀ X : ℝ, X₀ ≤ X → ∀ p ∈ Nat.primesLE ⌊X⌋₊, |f p / s X - c X * log (p : ℝ)| ≠ 1) ∧
      (∀ X : ℝ, X₀ ≤ X →
        ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p => |f p / s X - c X * log (p : ℝ)| < 1),
          (f p / s X - c X * log (p : ℝ)) * log (p : ℝ) / (p : ℝ) = c X) := by
  -- Step 1: Pick `X₀ ≥ 2` such that `normMin f X 1 > M` for all `X ≥ X₀`.
  obtain ⟨X₁, hX₁⟩ := (tendsto_atTop_atTop.1 (normMin_tendsto_atTop_X hnot zero_lt_one)) (M + 1)
  let X₀ : ℝ := max 2 X₁
  have hX₀_ge2 : 2 ≤ X₀ := le_max_left _ _
  have hW1_gt : ∀ X : ℝ, X₀ ≤ X → M < normMin f X 1 := fun X hX => by
    have := hX₁ X ((le_max_right _ _).trans hX); linarith
  -- Step 2: For each `X ≥ X₀`, solve `normMin f X s = M` by IVT on `[1, s₂]`!
  have hex_sc : ∀ X : ℝ, ∃ sc : ℝ × ℝ,
      X₀ ≤ X → 0 < sc.1 ∧ normObjective f X sc.1 sc.2 = M ∧ ∀ c' : ℝ, M ≤ normObjective f X sc.1 c' := by
    intro X
    by_cases hX : X₀ ≤ X
    · have hgt : M < normMin f X 1 := hW1_gt X hX
      obtain ⟨s₂, hs₂_ge, hs₂_lt⟩ : ∃ s₂ : ℝ, 1 ≤ s₂ ∧ normMin f X s₂ < M := by
        have hev := (normMin_tendsto_zero f X).eventually (gt_mem_nhds hM)
        rw [Filter.eventually_atTop] at hev
        obtain ⟨S, hS⟩ := hev
        exact ⟨max 1 S, le_max_left _ _, hS _ (le_max_right _ _)⟩
      have hcont : ContinuousOn (normMin f X) (Set.Icc 1 s₂) :=
        (normMin_continuousOn f X).mono (fun t ht => lt_of_lt_of_le zero_lt_one ht.1)
      have hmem : M ∈ Set.Icc (normMin f X s₂) (normMin f X 1) := ⟨hs₂_lt.le, hgt.le⟩
      obtain ⟨sX, hsX_mem, hsX_eq⟩ := intermediate_value_Icc' hs₂_ge hcont hmem
      obtain ⟨cX, _, hcX_min, hcX_le⟩ := normObjective_exists_min f X sX
      refine ⟨(sX, cX), fun _ => ⟨lt_of_lt_of_le zero_lt_one hsX_mem.1, hcX_min.trans hsX_eq, fun c' => ?_⟩⟩
      rw [← hsX_eq, ← hcX_min]; exact hcX_le c'
    · exact ⟨(1, 0), fun h => (hX h).elim⟩
  choose sc hsc using hex_sc
  let s : ℝ → ℝ := fun X => (sc X).1
  let c : ℝ → ℝ := fun X => (sc X).2
  have hs_props : ∀ X : ℝ, X₀ ≤ X →
      0 < s X ∧ normObjective f X (s X) (c X) = M ∧ (∀ c' : ℝ, M ≤ normObjective f X (s X) c') :=
    fun X hX => hsc X hX
  -- Step 3: Prove `s X → ∞` using monotonicity of `W_X` in `s` and `W_X(s₀) → ∞`!
  have hs_tendsto : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let s₀ : ℝ := max 1 B
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨X_B, hX_B⟩ := (tendsto_atTop_atTop.1 (normMin_tendsto_atTop_X hnot hs₀_pos)) (M + 1)
    refine ⟨max X₀ X_B, fun X hX => ?_⟩
    have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX
    have hXB : X_B ≤ X := (le_max_right _ _).trans hX
    have ⟨hsX_pos, hobj, hmin⟩ := hs_props X hX0
    have hW_sX : normMin f X (s X) = M := by
      refine le_antisymm (hobj ▸ normMin_le f X (s X) (c X)) ?_
      exact le_csInf ⟨_, ⟨c X, rfl⟩⟩ (by rintro _ ⟨c', rfl⟩; exact hmin c')
    have hW_s0 : M + 1 ≤ normMin f X s₀ := hX_B X hXB
    have hs_ge : s₀ ≤ s X := by
      by_contra hlt; push Not at hlt
      have hanti := normMin_antitoneOn f X hsX_pos hs₀_pos hlt.le
      linarith
    exact (le_max_right 1 B).trans hs_ge
  -- Step 4: Prove `c X → 0` by contradiction via compactness + divergence of `∑_p 1 / p`!
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot_lim
    push Not at hnot_lim
    -- Extract a sequence `X_k ≥ max X₀ k` with `|c (X_k)| ≥ ε`!
    have hex_seq : ∀ k : ℕ, ∃ X : ℝ, max X₀ (k : ℝ) ≤ X ∧ ε ≤ |c X| := fun k => by
      obtain ⟨X, hX, hdist⟩ := hnot_lim (max X₀ (k : ℝ))
      rw [Real.dist_eq, sub_zero] at hdist
      exact ⟨X, hX, hdist⟩
    choose X_seq hX_seq_ge hX_seq_eps using hex_seq
    have hX_seq_atTop : Tendsto X_seq atTop atTop :=
      tendsto_atTop_mono (fun k => (le_max_right X₀ (k : ℝ)).trans (hX_seq_ge k)) tendsto_natCast_atTop_atTop
    have hc_seq_mem : ∀ k : ℕ, c (X_seq k) ∈ Set.Icc (-√M) (√M) := fun k => by
      have ⟨_, hobj, _⟩ := hs_props (X_seq k) ((le_max_left _ _).trans (hX_seq_ge k))
      have hc_sq : (c (X_seq k)) ^ 2 ≤ M := by
        dsimp [normObjective] at hobj
        have hsum : 0 ≤ ∑ p ∈ Nat.primesLE ⌊X_seq k⌋₊,
            min ((f p / s (X_seq k) - c (X_seq k) * log (p : ℝ)) ^ 2) 1 / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)
        linarith
      have hc_abs : |c (X_seq k)| ≤ √M := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hc_sq
      exact abs_le.1 hc_abs
    obtain ⟨c₀, _, φ, hφ_mono, hc₀_lim⟩ := isCompact_Icc.tendsto_subseq hc_seq_mem
    have hc₀_ne : ε ≤ |c₀| :=
      ge_of_tendsto (continuous_abs.continuousAt.tendsto.comp hc₀_lim)
        (Eventually.of_forall fun k => hX_seq_eps (φ k))
    have hc₀_pos : 0 < |c₀| := lt_of_lt_of_le hε hc₀_ne
    -- Since `s (X_seq (φ k)) → ∞` and `c (X_seq (φ k)) → c₀`, for any finite set `S` of primes:
    -- `∑ p ∈ S, min ((c₀ * log p)^2) 1 / p ≤ M`!
    have hs_sub : Tendsto (fun k => s (X_seq (φ k))) atTop atTop :=
      hs_tendsto.comp (hX_seq_atTop.comp hφ_mono.tendsto_atTop)
    have hX_sub : Tendsto (fun k => X_seq (φ k)) atTop atTop :=
      hX_seq_atTop.comp hφ_mono.tendsto_atTop
    have hprime_sum_le : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∑ p ∈ S, min ((c₀ * log (p : ℝ)) ^ 2) 1 / (p : ℝ) ≤ M := by
      intro S hS_pr
      have hlim_S : Tendsto (fun k => ∑ p ∈ S,
          min ((f p / s (X_seq (φ k)) - c (X_seq (φ k)) * log (p : ℝ)) ^ 2) 1 / (p : ℝ))
          atTop (𝓝 (∑ p ∈ S, min ((c₀ * log (p : ℝ)) ^ 2) 1 / (p : ℝ))) := by
        refine tendsto_sum_finset S _ _ fun p _ => ?_
        have hfp : Tendsto (fun k => f p / s (X_seq (φ k))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hs_sub
        have hsub_t : Tendsto (fun k => f p / s (X_seq (φ k)) - c (X_seq (φ k)) * log (p : ℝ))
            atTop (𝓝 (0 - c₀ * log (p : ℝ))) := hfp.sub (hc₀_lim.mul_const _)
        have hsq_t : Tendsto (fun k => (f p / s (X_seq (φ k)) - c (X_seq (φ k)) * log (p : ℝ)) ^ 2)
            atTop (𝓝 ((c₀ * log (p : ℝ)) ^ 2)) := by
          convert hsub_t.pow 2 using 2; ring
        exact (hsq_t.min tendsto_const_nhds).div_const _
      refine le_of_tendsto hlim_S ?_
      let M_S : ℕ := S.sup id
      filter_upwards [hX_sub.eventually (eventually_ge_atTop (M_S : ℝ))] with k hk
      have hsub : S ⊆ Nat.primesLE ⌊X_seq (φ k)⌋₊ := fun p hp => by
        rw [Nat.mem_primesLE]
        have hX_nn : 0 ≤ X_seq (φ k) := le_trans (by linarith) ((le_max_left _ _).trans (hX_seq_ge (φ k)))
        refine ⟨(Nat.le_floor_iff hX_nn).2 ?_, hS_pr p hp⟩
        exact (by exact_mod_cast (Finset.le_sup (f := id) hp) : (p : ℝ) ≤ (M_S : ℝ)).trans hk
      have ⟨_, hobj, _⟩ := hs_props (X_seq (φ k)) ((le_max_left _ _).trans (hX_seq_ge (φ k)))
      dsimp [normObjective] at hobj
      have h1 : ∑ p ∈ S, min ((f p / s (X_seq (φ k)) - c (X_seq (φ k)) * log (p : ℝ)) ^ 2) 1 / (p : ℝ) ≤
          ∑ p ∈ Nat.primesLE ⌊X_seq (φ k)⌋₊,
            min ((f p / s (X_seq (φ k)) - c (X_seq (φ k)) * log (p : ℝ)) ^ 2) 1 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)
      linarith [sq_nonneg (c (X_seq (φ k)))]
    -- Contradict `hprime_sum_le` using `mertens_second_Ioc` on `(a, b]` with `a = max 2 (exp (1 / |c₀|))`!
    let a : ℝ := max 2 (Real.exp (1 / |c₀|))
    have ha2 : 2 ≤ a := le_max_left _ _
    have ha_pos : 0 < a := by linarith
    have hloga_pos : 0 < log a := Real.log_pos (by linarith)
    let b : ℝ := Real.exp (log a * Real.exp (M + 32 / log a + 1))
    have hab : a ≤ b := by
      have h1 : 1 ≤ Real.exp (M + 32 / log a + 1) := Real.one_le_exp (by positivity)
      have h2 : log a ≤ log a * Real.exp (M + 32 / log a + 1) := le_mul_of_one_le_right hloga_pos.le h1
      calc a = Real.exp (log a) := (Real.exp_log ha_pos).symm
        _ ≤ b := Real.exp_le_exp.2 h2
    let S_ab : Finset ℕ := (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ))
    have hSab_le : ∑ p ∈ S_ab, (1 : ℝ) / (p : ℝ) ≤ M := by
      have heq : ∑ p ∈ S_ab, (1 : ℝ) / (p : ℝ) = ∑ p ∈ S_ab, min ((c₀ * log (p : ℝ)) ^ 2) 1 / (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpa : a < (p : ℝ) := (mem_filter.1 hp).2
        have hpe : Real.exp (1 / |c₀|) < (p : ℝ) := (le_max_right _ _).trans_lt hpa
        have hlogp : 1 / |c₀| ≤ log (p : ℝ) := by
          rw [Real.le_log_iff_exp_le (by linarith)]; exact hpe.le
        have hcl : 1 ≤ |c₀| * log (p : ℝ) := by
          have := (div_le_iff₀ hc₀_pos).1 hlogp; linarith
        have hsq : 1 ≤ (c₀ * log (p : ℝ)) ^ 2 := by
          have h1 := pow_le_pow_left₀ zero_le_one hcl 2
          rw [one_pow, mul_pow, sq_abs] at h1
          rwa [mul_pow]
        rw [min_eq_right hsq]
      rw [heq]
      exact hprime_sum_le S_ab fun p hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
    have hmert := mertens_second_Ioc ha2 hab
    have hlogb : log b = log a * Real.exp (M + 32 / log a + 1) := Real.log_exp _
    have hlog_ratio : log (log b / log a) = M + 32 / log a + 1 := by
      rw [hlogb, mul_div_cancel_left₀ _ hloga_pos.ne', Real.log_exp]
    have hlb := (abs_le.1 hmert).1
    rw [hlog_ratio] at hlb
    linarith
  -- Step 5: First-order optimality & non-degeneracy from `normObjective_first_order`!
  refine ⟨X₀, hX₀_ge2, s, c, hs_props, hs_tendsto, hc_tendsto, ?_, ?_⟩
  · intro X hX
    have ⟨_, hobj, hmin⟩ := hs_props X hX
    exact (normObjective_first_order (fun c' => hobj.le.trans (hmin c'))).1
  · intro X hX
    have ⟨_, hobj, hmin⟩ := hs_props X hX
    exact (normObjective_first_order (fun c' => hobj.le.trans (hmin c'))).2

end

end Erdos1122

