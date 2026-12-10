/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos1122.Statement
public import Erdos1122.Moments
public import Erdos1122.Hildebrand
public import Erdos1122.ShortIntervals
public import Erdos1122.Normalization
public import Erdos1122.Truncation

/-!
# Proof of Erdős Problem #1122

Combines the normalization (Lemma 4.1), truncation comparison (Lemma 5.1),
Ruzsa variance lower bound (Lemma 5.2), Matomäki–Radziwiłł short-interval
variance concentration (Lemma 2.1), and the Erdős–Hildebrand rigidity theorem
(Layer 2) to prove Erdős Problem #1122 unconditionally.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Erdos1122

noncomputable section

/-- Total variation bound for `g_X = truncG f K X s c` on `1 ≤ n < N`. -/
private lemma variation_truncG_le {f : ℕ → ℝ} {K X s c : ℝ}
    (hK : 0 < K) (hs : 0 < s) (hX : 2 ≤ X) :
    let g := truncG f K X s c
    ∑ n ∈ Ioc 0 (⌊X⌋₊ - 1), |g (n + 1) - g n| ≤
      2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c| * log X := by
  classical
  intro g
  set N : ℕ := ⌊X⌋₊
  have hN2 : 2 ≤ N := (Nat.le_floor_iff (by linarith)).2 hX
  have hX_pos : 0 < X := by linarith
  -- Pointwise identity `|g(n+1) - g(n)| = (g(n+1) - g(n)) + 2 * max (g(n) - g(n+1)) 0`!
  have hpt_id : ∀ n : ℕ, |g (n + 1) - g n| = (g (n + 1) - g n) + 2 * max (g n - g (n + 1)) 0 := fun n => by
    rcases le_total (g n) (g (n + 1)) with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.2 hle), max_eq_right (sub_nonpos.2 hle)]; ring
    · rw [abs_of_nonpos (sub_nonpos.2 hge), max_eq_left (sub_nonneg.2 hge)]; ring
  -- Telescoping sum `∑_{n = 1}^{N - 1} (g (n + 1) - g n) = g N - g 1 ≤ 2 K`!
  have htele : ∑ n ∈ Ioc 0 (N - 1), (g (n + 1) - g n) = g N - g 1 := by
    have hind : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Ioc 0 (m - 1), (g (n + 1) - g n) = g m - g 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIoc : Ioc 0 m = insert m (Ioc 0 (m - 1)) := by
          ext k; simp only [mem_Ioc, mem_insert]; omega
        have hnot : m ∉ Ioc 0 (m - 1) := by simp only [mem_Ioc]; omega
        rw [Nat.add_sub_cancel, hIoc, Finset.sum_insert hnot, ih]; ring
    exact hind N (by omega)
  have htele_le : g N - g 1 ≤ 2 * K := by
    have h1 := abs_clip_le hK.le (f N / s - c * log (N : ℝ) - smallShift f X s c)
    have h2 := abs_clip_le hK.le (f 1 / s - c * log (1 : ℝ) - smallShift f X s c)
    dsimp [g, truncG]
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
  -- Pointwise bound on `max (g n - g (n + 1)) 0`:
  have hpos_part : ∀ n ∈ Ioc 0 (N - 1),
      max (g n - g (n + 1)) 0 ≤
      (if f (n + 1) < f n then 2 * K else 0) + |c| * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) := by
    intro n hn
    have hn_pos : 0 < n := (mem_Ioc.1 hn).1
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hlog_nn : 0 ≤ log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) :=
      sub_nonneg.2 (Real.log_le_log hn_posR (by exact_mod_cast Nat.le_succ n))
    by_cases hdec : f (n + 1) < f n
    · simp only [hdec, ↓reduceIte]
      have h1 := abs_clip_le hK.le (f n / s - c * log (n : ℝ) - smallShift f X s c)
      have h2 := abs_clip_le hK.le (f (n + 1) / s - c * log ((n + 1 : ℕ) : ℝ) - smallShift f X s c)
      have hdiff : g n - g (n + 1) ≤ 2 * K := by
        dsimp [g, truncG]; linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
      have hcl_nn : 0 ≤ |c| * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) := mul_nonneg (abs_nonneg c) hlog_nn
      exact max_le (by linarith) (by linarith)
    · simp only [hdec, ↓reduceIte, zero_add]
      push Not at hdec
      set x := f n / s - c * log (n : ℝ) - smallShift f X s c
      set y := f (n + 1) / s - c * log ((n + 1 : ℕ) : ℝ) - smallShift f X s c
      have hxy : x - y ≤ |c| * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) := by
        have hfn : f n / s ≤ f (n + 1) / s := div_le_div_of_nonneg_right hdec hs.le
        have heq : x - y = (f n / s - f (n + 1) / s) + c * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) := by ring
        have hc_le : c * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) ≤ |c| * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hlog_nn
        linarith
      have hclip_le : clip K x - clip K y ≤ max (x - y) 0 := by
        rcases le_total x y with hle | hge
        · exact (sub_nonpos.2 (clip_mono hle)).trans (le_max_right _ _)
        · have hlip := abs_clip_sub_clip_le K x y
          rw [abs_of_nonneg (sub_nonneg.2 hge)] at hlip
          exact ((le_abs_self _).trans hlip).trans (le_max_left _ _)
      have hcl_nn : 0 ≤ |c| * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) := mul_nonneg (abs_nonneg c) hlog_nn
      exact max_le (hclip_le.trans (max_le hxy hcl_nn)) hcl_nn
  -- Sum the two pieces on `Ioc 0 (N - 1)`!
  have hdec_sum : ∑ n ∈ Ioc 0 (N - 1), (if f (n + 1) < f n then 2 * K else 0) ≤
      2 * K * (decreaseCount f X : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp [decreaseCount]
    have hsub : (Ioc 0 (N - 1)).filter (fun n => f (n + 1) < f n) ⊆
        (Ioc 0 N).filter (fun n => f (n + 1) < f n) := fun n hn => by
      simp only [mem_filter, mem_Ioc] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.sub_le N 1)⟩, hn.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hlog_sum : ∑ n ∈ Ioc 0 (N - 1), (|c| * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ))) ≤ |c| * log X := by
    rw [← Finset.mul_sum]
    have htele_log : ∑ n ∈ Ioc 0 (N - 1), (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) = log (N : ℝ) - log 1 := by
      have hind : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Ioc 0 (m - 1), (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) = log (m : ℝ) - log 1 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIoc : Ioc 0 m = insert m (Ioc 0 (m - 1)) := by
            ext k; simp only [mem_Ioc, mem_insert]; omega
          have hnot : m ∉ Ioc 0 (m - 1) := by simp only [mem_Ioc]; omega
          rw [Nat.add_sub_cancel, hIoc, Finset.sum_insert hnot, ih]; ring
      exact hind N (by omega)
    rw [htele_log, Real.log_one, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (Nat.floor_le hX_pos.le)
  have htot := Finset.sum_le_sum hpos_part
  rw [Finset.sum_add_distrib] at htot
  calc ∑ n ∈ Ioc 0 (N - 1), |g (n + 1) - g n|
      = ∑ n ∈ Ioc 0 (N - 1), ((g (n + 1) - g n) + 2 * max (g n - g (n + 1)) 0) :=
        Finset.sum_congr rfl fun n _ => hpt_id n
    _ = (g N - g 1) + 2 * ∑ n ∈ Ioc 0 (N - 1), max (g n - g (n + 1)) 0 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele]
    _ ≤ 2 * K + 2 * (2 * K * (decreaseCount f X : ℝ) + |c| * log X) := by linarith
    _ = 2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c| * log X := by ring

/-- `L²` short-interval smoothness bound from total variation:
`∑_{H ≤ n ≤ ⌊X⌋₊} (g n - A_H g n)^2 ≤ 2 * K * H * ∑_{1 ≤ m < ⌊X⌋₊} |g (m + 1) - g m|`. -/
private lemma short_avg_diff_sq_le_variation {g : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hg_bd : ∀ n : ℕ, |g n| ≤ K) {H N : ℕ} (hH : 1 ≤ H) (hHN : H ≤ N) :
    ∑ n ∈ Icc H N, (g n - backwardWindowAverage H g n) ^ 2 ≤
      2 * K * (H : ℝ) * ∑ m ∈ Ioc 0 (N - 1), |g (m + 1) - g m| := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  -- For each `n ∈ Icc H N`, `|g n - A_H g n| ≤ 2 K` and `|g n - A_H g n| ≤ ∑_{m ∈ Icc (n - H + 1) (n - 1)} |g (m + 1) - g m|`!
  have hpt : ∀ n ∈ Icc H N,
      (g n - backwardWindowAverage H g n) ^ 2 ≤
      2 * K * ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m| := by
    intro n hn
    have hn_ge : H ≤ n := (mem_Icc.1 hn).1
    have hdiff_eq : g n - backwardWindowAverage H g n = (∑ j ∈ range H, (g n - g (n - j))) / (H : ℝ) := by
      dsimp [backwardWindowAverage]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hH_pos.ne']
    have hbd_2K : |g n - backwardWindowAverage H g n| ≤ 2 * K := by
      rw [hdiff_eq, abs_div, abs_of_pos hH_pos, div_le_iff₀ hH_pos]
      calc |∑ j ∈ range H, (g n - g (n - j))|
          ≤ ∑ j ∈ range H, |g n - g (n - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range H, (2 * K) := Finset.sum_le_sum fun j _ => (abs_sub _ _).trans (by linarith [hg_bd n, hg_bd (n - j)])
        _ = 2 * K * (H : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hbd_var : |g n - backwardWindowAverage H g n| ≤ ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m| := by
      rw [hdiff_eq, abs_div, abs_of_pos hH_pos, div_le_iff₀ hH_pos]
      have hterm_j : ∀ j ∈ range H, |g n - g (n - j)| ≤ ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m| := by
        intro j hj
        have hj_lt : j < H := mem_range.1 hj
        have htele_j : g n - g (n - j) = ∑ m ∈ Ico (n - j) n, (g (m + 1) - g m) := by
          have hind : ∀ k : ℕ, k ≤ n → g n - g (n - k) = ∑ m ∈ Ico (n - k) n, (g (m + 1) - g m) := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              have hIco : Ico (n - (k + 1)) n = insert (n - (k + 1)) (Ico (n - k) n) := by
                ext m; simp only [mem_Ico, mem_insert]; omega
              have hnot : n - (k + 1) ∉ Ico (n - k) n := by simp only [mem_Ico]; omega
              have hsucc : n - (k + 1) + 1 = n - k := by omega
              rw [hIco, Finset.sum_insert hnot, hsucc, ← ih (by omega)]; ring
          exact hind j (by omega)
        rw [htele_j]
        have hsub : Ico (n - j) n ⊆ Ioc (n - H) (n - 1) := fun m hm => by
          rw [mem_Ico] at hm; rw [mem_Ioc]; omega
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
      calc |∑ j ∈ range H, (g n - g (n - j))|
          ≤ ∑ j ∈ range H, |g n - g (n - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range H, ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m| := Finset.sum_le_sum hterm_j
        _ = (∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m|) * (H : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    rw [← sq_abs, sq]
    exact mul_le_mul hbd_2K hbd_var (abs_nonneg _) (by positivity)
  -- Swap sums over `n ∈ Icc H N` and `m ∈ Ioc 0 (N - 1)`: each `m` appears for at most `H` values of `n`!
  have hswap : ∑ n ∈ Icc H N, ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m| ≤
      (H : ℝ) * ∑ m ∈ Ioc 0 (N - 1), |g (m + 1) - g m| := by
    have hrew : ∀ n ∈ Icc H N, ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m| =
        ∑ m ∈ Ioc 0 (N - 1), if m ∈ Ioc (n - H) (n - 1) then |g (m + 1) - g m| else 0 := by
      intro n hn
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [mem_filter, mem_Ioc]
      have := mem_Icc.1 hn; omega
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsub : (Icc H N).filter (fun n => m ∈ Ioc (n - H) (n - 1)) ⊆ Ioc m (m + H) := by
      intro n hn
      have ⟨hn1, hn2⟩ := mem_filter.1 hn
      rw [mem_Icc] at hn1; rw [mem_Ioc] at hn2 ⊢; omega
    have hcard : ((Icc H N).filter (fun n => m ∈ Ioc (n - H) (n - 1))).card ≤ H :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc, Nat.add_sub_cancel_left])
    exact_mod_cast hcard
  calc ∑ n ∈ Icc H N, (g n - backwardWindowAverage H g n) ^ 2
      ≤ ∑ n ∈ Icc H N, (2 * K * ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m|) := Finset.sum_le_sum hpt
    _ = 2 * K * ∑ n ∈ Icc H N, ∑ m ∈ Ioc (n - H) (n - 1), |g (m + 1) - g m| := by rw [← Finset.mul_sum]
    _ ≤ 2 * K * ((H : ℝ) * ∑ m ∈ Ioc 0 (N - 1), |g (m + 1) - g m|) := mul_le_mul_of_nonneg_left hswap (by positivity)
    _ = 2 * K * (H : ℝ) * ∑ m ∈ Ioc 0 (N - 1), |g (m + 1) - g m| := by ring

/-- Jensen's inequality for the backward window average:
`∑_{H ≤ n ≤ ⌊X⌋₊} (A_H h n)^2 ≤ ∑_{1 ≤ m ≤ ⌊X⌋₊} (h m)^2`. -/
private lemma sum_backwardWindowAverage_sq_le (h : ℕ → ℝ) {H N : ℕ} (hH : 1 ≤ H) :
    ∑ n ∈ Icc H N, (backwardWindowAverage H h n) ^ 2 ≤ ∑ m ∈ Ioc 0 N, (h m) ^ 2 := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hpt : ∀ n ∈ Icc H N, (backwardWindowAverage H h n) ^ 2 ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, (h (n - j)) ^ 2 := by
    intro n _
    dsimp [backwardWindowAverage]
    rw [div_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1 : ℝ)) (fun j => h (n - j))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hdiv := div_le_div_of_nonneg_right hcs (sq_nonneg (H : ℝ))
    have heq : (H : ℝ) * (∑ j ∈ range H, (h (n - j)) ^ 2) / (H : ℝ) ^ 2 =
        (1 / (H : ℝ)) * ∑ j ∈ range H, (h (n - j)) ^ 2 := by field_simp [hH_pos.ne']
    linarith
  have hshift_j : ∀ j ∈ range H, ∑ n ∈ Icc H N, (h (n - j)) ^ 2 ≤ ∑ m ∈ Ioc 0 N, (h m) ^ 2 := by
    intro j hj
    have hj_lt : j < H := mem_range.1 hj
    have hbij : ∑ n ∈ Icc H N, (h (n - j)) ^ 2 = ∑ m ∈ Icc (H - j) (N - j), (h m) ^ 2 := by
      refine Finset.sum_bij (fun n _ => n - j) ?_ ?_ ?_ ?_
      · intro n hn; rw [mem_Icc] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; rw [mem_Icc] at hn₁ hn₂; omega
      · intro m hm; rw [mem_Icc] at hm; exact ⟨m + j, mem_Icc.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by rw [mem_Icc] at hm; rw [mem_Ioc]; omega)
      (fun _ _ _ => sq_nonneg _)
  calc ∑ n ∈ Icc H N, (backwardWindowAverage H h n) ^ 2
      ≤ ∑ n ∈ Icc H N, ((1 / (H : ℝ)) * ∑ j ∈ range H, (h (n - j)) ^ 2) := Finset.sum_le_sum hpt
    _ = (1 / (H : ℝ)) * ∑ j ∈ range H, ∑ n ∈ Icc H N, (h (n - j)) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / (H : ℝ)) * ∑ _j ∈ range H, ∑ m ∈ Ioc 0 N, (h m) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift_j) (by positivity)
    _ = ∑ m ∈ Ioc 0 N, (h m) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hH_pos.ne', one_mul]

set_option maxHeartbeats 600000 in
/-- **Proposition (Finitely Distributed / Truncated Prime Summability)**:
If `f` is additive and `decreaseCount f X / X → 0`, then there exists `c : ℝ` such that
`TruncatedPrimeSummable f c`. -/
theorem proposition_finitely_distributed {f : ℕ → ℝ} (hf : IsAdditive f)
    (hdec : Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0)) :
    ∃ c : ℝ, TruncatedPrimeSummable f c := by
  by_contra hnot
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, hVar⟩ := lemma_5_2_variance_lower
  let C_tr : ℝ := 5000000
  have hCtr_pos : 0 < C_tr := by norm_num
  -- Choose `K > 1` so large that `8 * C_tr / K^2 ≤ c₀ / 16`!
  let K : ℝ := max 2 (√(160 * C_tr / c₀) + 1)
  have hK_gt1 : 1 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hK_pos : 0 < K := by linarith
  have hK_term : 8 * C_tr / K ^ 2 ≤ c₀ / 16 := by
    have h1 : √(160 * C_tr / c₀) ≤ K :=
      (by linarith : √(160 * C_tr / c₀) ≤ √(160 * C_tr / c₀) + 1).trans (le_max_right 2 _)
    have hsq : 160 * C_tr / c₀ ≤ K ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
    have h2 : 160 * C_tr ≤ K ^ 2 * c₀ := (div_le_iff₀ hc₀_pos).1 hsq
    nlinarith only [h2, hc₀_pos, hCtr_pos]
  -- Choose `0 < M < 1/4` so small that:
  -- (a) `8 * C_tr * M * log (2 / M) ≤ c₀ / 32`, and
  -- (b) `(8 * C_tr + C₀) * K^2 * M ≤ c₀ / 32`!
  let M : ℝ := min (1 / 8) (min (c₀ / (32 * (8 * C_tr + C₀) * K ^ 2)) ((c₀ / (512 * C_tr)) ^ 2 / 2))
  have hM0 : 0 < M := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hM1 : M < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hM_log_term : 8 * C_tr * (M ^ 2 * log (2 / M)) ≤ (c₀ / 32) * M := by
    -- Elementary bound `log x ≤ 2 * √x` for `x > 0`!
    have hlog_sq : log (2 / M) ≤ 2 * √(2 / M) := by
      have h1 : log (√(2 / M)) ≤ √(2 / M) - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity))
      have h2 : log (2 / M) = 2 * log (√(2 / M)) := by
        nth_rw 1 [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / M)]
        rw [Real.log_pow]; norm_num
      linarith
    have hM_small : √(2 * M) ≤ c₀ / (512 * C_tr) := by
      have h1 : M ≤ (c₀ / (512 * C_tr)) ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [Real.sqrt_le_left (by positivity)]; linarith
    have hmul_sq : M * √(2 / M) = √(2 * M) := by
      nth_rw 1 [← Real.sqrt_sq hM0.le]
      rw [← Real.sqrt_mul (sq_nonneg M)]
      congr 1; field_simp [hM0.ne']
    calc 8 * C_tr * (M ^ 2 * log (2 / M))
        ≤ 8 * C_tr * (M ^ 2 * (2 * √(2 / M))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg M)) (by positivity)
      _ = 16 * C_tr * M * (M * √(2 / M)) := by ring
      _ = 16 * C_tr * M * √(2 * M) := by rw [hmul_sq]
      _ ≤ 16 * C_tr * M * (c₀ / (512 * C_tr)) := mul_le_mul_of_nonneg_left hM_small (by positivity)
      _ = (c₀ / 32) * M := by field_simp [hCtr_pos.ne']; ring
  have hM_quad_term : (8 * C_tr + C₀) * K ^ 2 * M ^ 2 ≤ (c₀ / 32) * M := by
    have h1 : M ≤ c₀ / (32 * (8 * C_tr + C₀) * K ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 32 * (8 * C_tr + C₀) * K ^ 2 * M ≤ c₀ := by
      have := (le_div_iff₀ (by positivity : 0 < 32 * (8 * C_tr + C₀) * K ^ 2)).1 h1
      linarith
    nlinarith only [h2, hM0]
  -- Obtain normalization `(s, c)` from Lemma 4.1!
  obtain ⟨X₀, hX₀_ge2, s, c, hs_props, hs_lim, hc_lim, hne1, hmin_cond⟩ := lemma_4_1_normalization hnot hM0
  -- Choose `ε := c₀ * M / 16` and apply Lemma 2.1 (`lemma_2_1_short_interval_variance`) with `L = K`, `V = K^2 * M`!
  let ε : ℝ := c₀ * M / 16
  have hε_pos : 0 < ε := by positivity
  obtain ⟨H, hH16, hShort_H⟩ := lemma_2_1_short_interval_variance hK_pos (by positivity : 0 ≤ K ^ 2 * M) hε_pos
  obtain ⟨X_short, hX_short_ge, hShort⟩ := hShort_H H le_rfl
  -- Obtain eventual bounds from Lemma 5.1 and Lemma 5.2!
  have hTrunc_ev := lemma_5_1_truncation hf hK_gt1 hM0 hM1 hX₀_ge2 hs_props hs_lim hc_lim hne1
  have hVar_ev := hVar f hK_gt1 hM0 hM1 hX₀_ge2 hs_props hc_lim hne1 hmin_cond
  -- Show the variation error `(2 K H / X) * (2 K + 4 K * decreaseCount f X + 2 |c X| * log X) → 0`!
  have hvar_lim : Tendsto (fun X : ℝ =>
      (2 * K * (H : ℝ) / X) * (2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c X| * log X)) atTop (𝓝 0) := by
    have hrew : ∀ᶠ X : ℝ in atTop,
        (2 * K * (H : ℝ) / X) * (2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c X| * log X) =
        4 * K ^ 2 * (H : ℝ) / X + 8 * K ^ 2 * (H : ℝ) * ((decreaseCount f X : ℝ) / X) +
        4 * K * (H : ℝ) * |c X| * (log X / X) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      field_simp [hX.ne']; ring
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have h1 : Tendsto (fun X : ℝ => 4 * K ^ 2 * (H : ℝ) / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun X : ℝ => 8 * K ^ 2 * (H : ℝ) * ((decreaseCount f X : ℝ) / X)) atTop (𝓝 0) := by
      simpa using hdec.const_mul (8 * K ^ 2 * (H : ℝ))
    have hlog_div : Tendsto (fun X : ℝ => log X / X) atTop (𝓝 0) := by
      have hsq : ∀ᶠ X : ℝ in atTop, 0 ≤ log X / X ∧ log X / X ≤ 2 / √X := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX1
        have hXpos : 0 < X := by linarith
        refine ⟨div_nonneg (Real.log_nonneg hX1) hXpos.le, ?_⟩
        have h1 : log (√X) ≤ √X - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hXpos)
        have h2 : log X = 2 * log (√X) := by
          nth_rw 1 [← Real.sq_sqrt hXpos.le]; rw [Real.log_pow]; norm_num
        have h3 : log X ≤ 2 * √X := by linarith
        have hsqX : √X * √X = X := Real.mul_self_sqrt hXpos.le
        rw [div_le_div_iff₀ hXpos (Real.sqrt_pos.2 hXpos)]; nlinarith [h3, hsqX, Real.sqrt_nonneg X]
      refine squeeze_zero' (hsq.mono fun _ h => h.1) (hsq.mono fun _ h => h.2) ?_
      exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
    have h3 : Tendsto (fun X : ℝ => 4 * K * (H : ℝ) * |c X| * (log X / X)) atTop (𝓝 0) := by
      have hc0 : Tendsto (fun X : ℝ => 4 * K * (H : ℝ) * |c X|) atTop (𝓝 0) := by
        simpa using (continuous_abs.continuousAt.tendsto.comp hc_lim).const_mul (4 * K * (H : ℝ))
      simpa using hc0.mul hlog_div
    simpa using (h1.add h2).add h3
  have hvar_ev : ∀ᶠ X : ℝ in atTop,
      (2 * K * (H : ℝ) / X) * (2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c X| * log X) < ε :=
    hvar_lim.eventually (Iio_mem_nhds hε_pos)
  -- Pick a single large `X` where ALL eventual conditions hold simultaneously!
  let V : ℝ := K ^ 2 * M
  let X_head : ℝ := (1000 * √(H : ℝ) * √(V ^ 2 + K ^ 2 * V) / ε) ^ 2 + 1
  have hev_all : ∀ᶠ X : ℝ in atTop,
      X₀ ≤ X ∧ X_short ≤ X ∧ X_head ≤ X ∧
      (2 * K * (H : ℝ) / X) * (2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c X| * log X) < ε ∧
      initialMean (fun n => (truncG f K X (s X) (c X) n - truncZCentered f K X (s X) (c X) n) ^ 2) X ≤
        C_tr * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2) ∧
      (primeMoment (truncZ f K X (s X) (c X)) X 2 ≤ V ∧
        c₀ * M - C₀ * K ^ 2 * M ^ 2 ≤
          initialMean (fun n => (truncZ f K X (s X) (c X) n - primeCenter (truncZ f K X (s X) (c X)) X) ^ 2) X) := by
    filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop X_short, eventually_ge_atTop X_head,
      hvar_ev, hTrunc_ev, hVar_ev] with X h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨X, hX_X0, hX_short, hX_head, hX_var, hX_trunc, hX_pm2, hX_var_lo⟩ := hev_all.exists
  have hX_ge2 : 2 ≤ X := hX₀_ge2.trans hX_X0
  have hX_pos : 0 < X := by linarith
  have hsX_pos : 0 < s X := (hs_props X hX_X0).1
  have hH_le_flX : H ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX_pos.le).2 (hX_short_ge.trans hX_short)
  let z := truncZ f K X (s X) (c X)
  let Z := truncZCentered f K X (s X) (c X)
  let g := truncG f K X (s X) (c X)
  let μ := primeCenter z X
  let aX := smallShift f X (s X) (c X)
  let mX := μ - aX
  have hz_sa : IsStronglyAdditive z := truncZ_isStronglyAdditive f K X (s X) (c X)
  have hz_bd : ∀ p : ℕ, p.Prime → |z p| ≤ K := fun p hp => by
    dsimp [z]; rw [truncZ_prime f K X (s X) (c X) hp]; exact abs_clip_le hK_pos.le _
  -- (A) Short-interval concentration for `z` from Lemma 2.1:
  have hA_short : (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H z n - μ) ^ 2 ≤ ε :=
    hShort X hX_short z hz_sa hz_bd hX_pm2
  -- (B) Short-interval smoothness for `g` from total variation:
  have hB_smooth : (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (g n - backwardWindowAverage H g n) ^ 2 ≤ ε := by
    have h1 := short_avg_diff_sq_le_variation (g := g) hK_pos
      (fun n => abs_clip_le hK_pos.le _) (by omega : 1 ≤ H) hH_le_flX
    have h2 := variation_truncG_le (f := f) (X := X) (s := s X) (c := c X) hK_pos hsX_pos hX_ge2
    have h3 : (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (g n - backwardWindowAverage H g n) ^ 2 ≤
        (2 * K * (H : ℝ) / X) * (2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c X| * log X) := by
      calc (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (g n - backwardWindowAverage H g n) ^ 2
          ≤ (1 / X) * (2 * K * (H : ℝ) * ∑ m ∈ Ioc 0 (⌊X⌋₊ - 1), |g (m + 1) - g m|) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K * (H : ℝ) / X) * ∑ m ∈ Ioc 0 (⌊X⌋₊ - 1), |g (m + 1) - g m| := by ring
        _ ≤ (2 * K * (H : ℝ) / X) * (2 * K + 4 * K * (decreaseCount f X : ℝ) + 2 * |c X| * log X) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    exact h3.trans hX_var.le
  -- (C) Head `Ioc 0 (H - 1)` contribution via Cauchy–Schwarz + `fourth_moment_stronglyAdditive`:
  have hC_head : (1 / X) * ∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 2 ≤ ε := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ioc 0 (H - 1)) (fun _ => (1 : ℝ)) (fun n => (z n - μ) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] at hcs
    have h4_eq : ∑ n ∈ Ioc 0 (H - 1), ((z n - μ) ^ 2) ^ 2 = ∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h4_eq] at hcs
    have hsub : Ioc 0 (H - 1) ⊆ Ioc 0 ⌊X⌋₊ := fun n hn => by rw [mem_Ioc] at hn ⊢; omega
    have hmono : ∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 4 ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - μ) ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h4th : ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - μ) ^ 4 ≤ 1000000 * X * (V ^ 2 + K ^ 2 * V) := by
      have hfm := fourth_moment_stronglyAdditive z hz_sa hX_ge2
      dsimp [initialMean] at hfm
      have hmul := (div_le_iff₀ hX_pos).1 hfm
      have hpm4 : primeMoment z X 4 ≤ K ^ 2 * V := by
        have h1 : primeMoment z X 4 ≤ K ^ 2 * primeMoment z X 2 := by
          dsimp [primeMoment]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hzp := hz_bd p (Nat.mem_primesLE.1 hp).2
          have hpow : |z p| ^ 4 ≤ K ^ 2 * |z p| ^ 2 := by
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hzp 2
            nlinarith only [hsq, sq_nonneg |z p|, show |z p| ^ 4 = |z p| ^ 2 * |z p| ^ 2 by ring]
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg p)
        exact h1.trans (mul_le_mul_of_nonneg_left hX_pm2 (sq_nonneg K))
      have hpm2_sq : (primeMoment z X 2) ^ 2 ≤ V ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hX_pm2 2
      have hcomb := add_le_add hpm2_sq hpm4
      have hmulX := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 1000000)) hX_pos.le
      linarith only [hmul, hmulX]
    have hH1_le : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
    have hsq_bd : ((1 / X) * ∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 2) ^ 2 ≤ ε ^ 2 := by
      calc ((1 / X) * ∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 2) ^ 2
          = (1 / X ^ 2) * (∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 2) ^ 2 := by ring
        _ ≤ (1 / X ^ 2) * (((H - 1 : ℕ) : ℝ) * ∑ n ∈ Ioc 0 ⌊X⌋₊, (z n - μ) ^ 4) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _))) (by positivity)
        _ ≤ (1 / X ^ 2) * ((H : ℝ) * (1000000 * X * (V ^ 2 + K ^ 2 * V))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hH1_le h4th (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
        _ = 1000000 * (H : ℝ) * (V ^ 2 + K ^ 2 * V) / X := by field_simp [hX_pos.ne']
        _ ≤ ε ^ 2 := by
            rw [div_le_iff₀ hX_pos]
            have hX1 : (1000 * √(H : ℝ) * √(V ^ 2 + K ^ 2 * V) / ε) ^ 2 ≤ X := by dsimp [X_head] at hX_head; linarith
            have heq : ε ^ 2 * (1000 * √(H : ℝ) * √(V ^ 2 + K ^ 2 * V) / ε) ^ 2 =
                1000000 * (H : ℝ) * (V ^ 2 + K ^ 2 * V) := by
              rw [← mul_pow, mul_div_cancel₀ _ hε_pos.ne', mul_pow, mul_pow,
                Real.sq_sqrt (Nat.cast_nonneg H), Real.sq_sqrt (by positivity)]; ring
            have hmul := mul_le_mul_of_nonneg_left hX1 (sq_nonneg ε)
            linarith only [hmul, heq]
    have hnn : 0 ≤ (1 / X) * ∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith only [hsq_bd, hnn, hε_pos]
  -- (D) 4-term decomposition on `Icc H ⌊X⌋₊`!
  have hD_bulk : (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (z n - μ) ^ 2 ≤
      8 * initialMean (fun n => (g n - Z n) ^ 2) X + 8 * ε := by
    have hpt4 : ∀ n ∈ Icc H ⌊X⌋₊,
        (z n - μ) ^ 2 ≤
        4 * (g n - Z n) ^ 2 +
        4 * (g n - backwardWindowAverage H g n) ^ 2 +
        4 * (backwardWindowAverage H (fun m => g m - Z m) n) ^ 2 +
        4 * (backwardWindowAverage H z n - μ) ^ 2 := by
      intro n _
      have havg_Z : backwardWindowAverage H Z n - mX = backwardWindowAverage H z n - μ := by
        dsimp [backwardWindowAverage, Z, truncZCentered, mX]
        have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hH_pos.ne']
        ring
      have havg_sub : backwardWindowAverage H (fun m => g m - Z m) n =
          backwardWindowAverage H g n - backwardWindowAverage H Z n := by
        dsimp [backwardWindowAverage]; rw [Finset.sum_sub_distrib, sub_div]
      have hdecomp : z n - μ =
          (Z n - g n) + (g n - backwardWindowAverage H g n) +
          backwardWindowAverage H (fun m => g m - Z m) n + (backwardWindowAverage H z n - μ) := by
        rw [havg_sub, ← havg_Z]; dsimp [Z, truncZCentered, mX]; ring
      set a := Z n - g n
      set b := g n - backwardWindowAverage H g n
      set d := backwardWindowAverage H (fun m => g m - Z m) n
      set e := backwardWindowAverage H z n - μ
      rw [hdecomp]
      have ha_sq : a ^ 2 = (g n - Z n) ^ 2 := by dsimp [a]; ring
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (a - e),
        sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (d - e), ha_sq]
    have hsum4 := Finset.sum_le_sum hpt4
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum4
    have h1 : (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (g n - Z n) ^ 2 ≤ initialMean (fun n => (g n - Z n) ^ 2) X := by
      dsimp [initialMean]; rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hX_pos.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by rw [mem_Icc] at hn; rw [mem_Ioc]; omega)
        (fun _ _ _ => sq_nonneg _)
    have h3 : (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H (fun m => g m - Z m) n) ^ 2 ≤
        initialMean (fun n => (g n - Z n) ^ 2) X := by
      dsimp [initialMean]; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (sum_backwardWindowAverage_sq_le (fun m => g m - Z m) (by omega : 1 ≤ H)) hX_pos.le
    have hmulX := mul_le_mul_of_nonneg_left hsum4 (by positivity : (0 : ℝ) ≤ 1 / X)
    linarith only [hmulX, h1, hB_smooth, h3, hA_short,
      show (1 / X) *
        (4 * ∑ n ∈ Icc H ⌊X⌋₊, (g n - Z n) ^ 2 +
         4 * ∑ n ∈ Icc H ⌊X⌋₊, (g n - backwardWindowAverage H g n) ^ 2 +
         4 * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H (fun m => g m - Z m) n) ^ 2 +
         4 * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H z n - μ) ^ 2) =
        4 * ((1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (g n - Z n) ^ 2) +
        4 * ((1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (g n - backwardWindowAverage H g n) ^ 2) +
        4 * ((1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H (fun m => g m - Z m) n) ^ 2) +
        4 * ((1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (backwardWindowAverage H z n - μ) ^ 2) by ring]
  -- (E) Combine head + bulk to get upper bound strictly smaller than `hX_var_lo`!
  have hsplit_X : Ioc 0 ⌊X⌋₊ = Ioc 0 (H - 1) ∪ Icc H ⌊X⌋₊ := by
    ext n; simp only [mem_union, mem_Ioc, mem_Icc]; omega
  have hdisj_X : Disjoint (Ioc 0 (H - 1)) (Icc H ⌊X⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; rw [mem_Ioc] at h1; rw [mem_Icc] at h2; omega
  have hupper : initialMean (fun n => (z n - μ) ^ 2) X ≤
      8 * C_tr * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2) + 9 * ε := by
    have heq : initialMean (fun n => (z n - μ) ^ 2) X =
        (1 / X) * ∑ n ∈ Ioc 0 (H - 1), (z n - μ) ^ 2 + (1 / X) * ∑ n ∈ Icc H ⌊X⌋₊, (z n - μ) ^ 2 := by
      dsimp [initialMean]; rw [hsplit_X, Finset.sum_union hdisj_X, ← mul_add, one_div_mul_eq_div]
    rw [heq]
    linarith only [hC_head, hD_bulk, hX_trunc]
  -- Final arithmetic contradiction!
  have hK_mul_M : 8 * C_tr * (M / K ^ 2) ≤ (c₀ / 16) * M := by
    have := mul_le_mul_of_nonneg_right hK_term hM0.le
    linarith only [this, show 8 * C_tr / K ^ 2 * M = 8 * C_tr * (M / K ^ 2) by ring]
  have hcontra : 8 * C_tr * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2) + 9 * ε <
      c₀ * M - C₀ * K ^ 2 * M ^ 2 := by
    dsimp [ε]
    have hcm : 0 < c₀ * M := mul_pos hc₀_pos hM0
    linarith only [hK_mul_M, hM_log_term, hM_quad_term, hcm,
      show 8 * C_tr * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2) + C₀ * K ^ 2 * M ^ 2 =
        8 * C_tr * (M / K ^ 2) + 8 * C_tr * (M ^ 2 * log (2 / M)) + (8 * C_tr + C₀) * K ^ 2 * M ^ 2 by ring]
  linarith only [hX_var_lo, hupper, hcontra]

/-- Strengthened Erdős Problem #1122 (certifying `0 ≤ c`). -/
theorem erdos_1122_nonneg (f : ℕ → ℝ) (hf : IsAdditive f)
    (hdens : {n : ℕ | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n := by
  have hdec := decreaseCount_tendsto_zero_of_hasDensity f hdens
  obtain ⟨c, hc⟩ := proposition_finitely_distributed hf hdec
  exact ⟨c, logarithmic_of_truncatedPrimeSummable hf hc hdec⟩

/-- **Erdős Problem #1122**:
If an additive arithmetic function `f : ℕ → ℝ` satisfies `f (n + 1) < f n` only on a set of
natural density zero, then `f n = c * Real.log n` for some constant `c : ℝ` and all `n > 0`. -/
theorem erdos_1122 : ∀ f : ℕ → ℝ,
    (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n := by
  intro f hf hdens
  have hf_add : IsAdditive f := fun a b ha hb hcop => hf a ha b hb hcop
  obtain ⟨c, _, hc⟩ := erdos_1122_nonneg f hf_add hdens
  exact ⟨c, fun n hn => hc n hn⟩

end

end Erdos1122
