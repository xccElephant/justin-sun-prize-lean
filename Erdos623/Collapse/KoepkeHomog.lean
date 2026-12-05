/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.LevyProduct

/-!
# Koepke §4 Homogeneity Engine: Shifted `(*)`, No-Tail Reduction, and Ground Recursion

This module provides the three core ingredients for Koepke's Theorem 4.3:

1. **`ShiftedStarPropertyM` & `shiftedStarPropertyM_implies_E623M`**: the shifted version of
   Koepke's partition property `(*)` on `(ℵ_{2(d+i)+2})_{i ∈ₘ ωₘ}` implies `E623M`.
2. **`levyProd_no_tail_lemma`** (inside `M₁ ⊨ ZFC`): for any `levyProdPoset hκ`-name `fdot`
   for a `2`-coloring of `finSubM (sUnionM (ranM κ_seq))` forced by `p₀`, every `p ≤ p₀`
   extends to a "no-tail" condition `q0 ≤ p` whose bounded decision relations `Dec(m)` on
   `finSubM (κ_seq ⬝ₘ m) ×ₘ (levyHeadPoset hκ m).P ×ₘ 2` are dense, downward-closed, and
   consistent.
3. **`koepke_ground_recursion`** (inside `M ⊨ ZFC` with normal ultrafilter `U` on `κ`):
   given ground-model `q_M` and `Dec_M` on `B_base ∈ₘ U`, produces `A_∞ ⊆ₘ B_base` (`A_∞ ∈ₘ U`),
   `u_star ∈ ℙ_{<d}`, and coordinate conditions `r_star`, `b_star` deciding all subsets of
   tuples from `A_∞` uniformly to a constant truth-table `c_star`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Downward Finite Induction on `ωₘ` -/

/-- Downward finite induction on `ωₘ`: if `P (succOrdM m)` holds and `P (succOrdM k) → P k`
for all `k ∈ₘ succOrdM m`, then `P (emptyM M)` holds. -/
lemma omegaM_down_ind {P : M → Prop} (hP : Def1 M P) {m : M} (hm : m ∈ₘ omegaM M)
    (hbase : P (succOrdM m)) (hstep : ∀ k : M, k ∈ₘ succOrdM m → P (succOrdM k) → P k) :
    P (emptyM M) := by
  have hm1_ord : IsOrdinalM (succOrdM m) := isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hm)
  obtain ⟨k₀, hk₀_ord, hk₀_P, hk₀_min⟩ := ord_least hP ⟨succOrdM m, hm1_ord, hbase⟩
  have hk₀_le : k₀ ⊆ₘ succOrdM m := by
    rcases ord_trichotomy hk₀_ord hm1_ord with h | h | h
    · exact hm1_ord.1 _ h
    · rw [h]; exact subM_refl _
    · exact (hk₀_min (succOrdM m) h hbase).elim
  have hk₀_om : k₀ ∈ₘ omegaM M := by
    rcases (ord_sub_iff hk₀_ord hm1_ord).mp hk₀_le with h | h
    · exact omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) _ h
    · rw [h]; exact mem_omegaM_succ hm
  rcases omegaM_eq_zero_or_succ hk₀_om with rfl | ⟨k', _, rfl⟩
  · exact hk₀_P
  · have hk'_lt_m1 : k' ∈ₘ succOrdM m := hk₀_le k' (mem_succOrdM.mpr (Or.inl rfl))
    exact (hk₀_min k' (mem_succOrdM.mpr (Or.inl rfl)) (hstep k' hk'_lt_m1 hk₀_P)).elim

/-! ### 1. Shifted Star Property `ShiftedStarPropertyM` and Implication to `E623M` -/

/-- Shifted Koepke partition property `(*)` on `(ℵ_{2(d+i)+2})_{i ∈ₘ ωₘ}` inside `M`. -/
def ShiftedStarPropertyM (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : Prop :=
  ∀ f : M, IsFuncM f (finSubM (alephOmegaM M)) (natToM M 2) →
    ∃ d C : M, d ∈ₘ omegaM M ∧ IsFuncM C (omegaM M) (powersetM (alephOmegaM M)) ∧
      (∀ i : M, i ∈ₘ omegaM M →
        (C ⬝ₘ i) ⊆ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (addM d i)))) ∧
        ∀ α : M, α ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (addM d i)))) →
          ∃ x : M, x ∈ₘ (C ⬝ₘ i) ∧ α ⊆ₘ x) ∧
      (∀ n idx a b : M, n ∈ₘ omegaM M →
        IsFuncM idx n (omegaM M) →
        (∀ j k : M, j ∈ₘ n → k ∈ₘ n → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) →
        IsFuncM a n (alephOmegaM M) → IsFuncM b n (alephOmegaM M) →
        (∀ k : M, k ∈ₘ n → (a ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k))) →
        (∀ k : M, k ∈ₘ n → (b ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k))) →
        (f ⬝ₘ ranM a) = (f ⬝ₘ ranM b))

lemma addM_strict_mono_right {d i j : M} (_hd : d ∈ₘ omegaM M) (_hi : i ∈ₘ omegaM M)
    (hj : j ∈ₘ omegaM M) (hij : i ∈ₘ j) : addM d i ∈ₘ addM d j := by
  have hP : Def1 M (fun k => i ∈ₘ k → addM d i ∈ₘ addM d k) :=
    (Def1.const_mem i).imp (Def1.comp_fn (DefFn2.fix_left defFn2_addM d) (Def1.const_mem (addM d i)))
  refine omegaM_ind hP (fun h => (notMem_emptyM _ h).elim) (fun k hk ih hlt => ?_) j hj hij
  rw [addM_succ d hk]
  rcases mem_succOrdM.mp hlt with rfl | hik
  · exact mem_succOrdM.mpr (Or.inl rfl)
  · exact mem_succOrdM.mpr (Or.inr (ih hik))

/-- **Shifted Koepke Lemma 4.2**: `ShiftedStarPropertyM M → E623M M`. -/
theorem shiftedStarPropertyM_implies_E623M (hStar : ShiftedStarPropertyM M) : E623M M := by
  classical
  rw [E623M_iff_E623OnM]
  intro g hg hg_anti
  set κ := alephOmegaM M
  have hκ_inf : IsInfCardinalM κ := alephOmegaM_isInfCardinal
  have hBad_def : Def1 M (fun S => ∃ B : M, B ∈ₘ finSubM κ ∧ B ⊆ₘ S ∧ (g ⬝ₘ B) ∈ₘ S) := by
    have hgS : Def2 M (fun S B => (g ⬝ₘ B) ∈ₘ S) :=
      (Def2.ex_of_def3 ((Def3.of_def2_12 (DefFn2.fix_left defFn2_appM g)).and
        (Def3.of_def2_02 Def2.mem.swap))).iff_of_equiv fun S B =>
        ⟨fun ⟨v, hv, hm⟩ => by dsimp only at hv; rwa [hv], fun h => ⟨g ⬝ₘ B, rfl, h⟩⟩
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (finSubM κ))).and (def2_subM.swap.and hgS))
  let fFn : M → M := fun S =>
    if ∃ B : M, B ∈ₘ finSubM κ ∧ B ⊆ₘ S ∧ (g ⬝ₘ B) ∈ₘ S then natToM M 1 else emptyM M
  have hf_def : DefFn1 M fFn := by
    refine (((Def2.of_def1_left hBad_def).and (Def2.of_def1_right (Def1.eq_const (natToM M 1)))).or
      ((Def2.of_def1_left hBad_def.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun S v => ?_
    dsimp only [fFn]; split_ifs with h
    · exact ⟨fun h' => h'.elim (fun ⟨_, e⟩ => e.symm) (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e.symm⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) (fun ⟨_, e⟩ => e.symm), fun e => Or.inr ⟨h, e.symm⟩⟩
  have h02 : emptyM M ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
  have h12 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
  have hf_val : ∀ S : M, S ∈ₘ finSubM κ → fFn S ∈ₘ natToM M 2 := fun S _ => by
    dsimp only [fFn]; split_ifs; exact h12; exact h02
  let f := mkFuncM (finSubM κ) hf_def
  have hf_fn : IsFuncM f (finSubM κ) (natToM M 2) := isFuncM_mkFuncM hf_def hf_val
  have hf_eq_zero : ∀ S : M, S ∈ₘ finSubM κ →
      ((f ⬝ₘ S) = emptyM M ↔ ∀ B : M, B ∈ₘ finSubM κ → B ⊆ₘ S → ¬ ((g ⬝ₘ B) ∈ₘ S)) := fun S hS => by
    rw [appM_mkFuncM hf_def hf_val hS]; dsimp only [fFn]; split_ifs with h
    · refine ⟨fun h10 => ?_, fun hall => ?_⟩
      · exact (notMem_emptyM (emptyM M) (h10 ▸ (mem_succOrdM.mpr (Or.inl rfl) : emptyM M ∈ₘ natToM M 1))).elim
      · rcases h with ⟨B, hB, hBS, hgS⟩; exact (hall B hB hBS hgS).elim
    · refine ⟨fun _ B hB hBS hgS => h ⟨B, hB, hBS, hgS⟩, fun _ => rfl⟩
  obtain ⟨d, C, hd, hC_fn, hC_cof, hC_hom⟩ := hStar f hf_fn
  -- Shifted levels: `C' i := {x ∈ₘ C ⬝ₘ i | ℵ_{2(d+i)+1} ⊆ₘ x}`!
  let sh : M → M := fun i => addM d i
  have hsh_om : ∀ i : M, i ∈ₘ omegaM M → sh i ∈ₘ omegaM M := fun i hi => addM_mem_omegaM hd hi
  let C' : M → M := fun i =>
    sepM (C ⬝ₘ i) (Def1.of_def2_left (alephSeqM M ⬝ₘ succOrdM (doubleM (sh i))) def2_subM)
  have hC'_sub_C : ∀ i : M, C' i ⊆ₘ (C ⬝ₘ i) := fun _ _ hx => ((mem_sepM _).mp hx).1
  have hC'_mem : ∀ i x : M, x ∈ₘ C' i ↔ x ∈ₘ (C ⬝ₘ i) ∧ (alephSeqM M ⬝ₘ succOrdM (doubleM (sh i))) ⊆ₘ x :=
    fun _ _ => mem_sepM _
  have hC'_sub_top : ∀ i : M, i ∈ₘ omegaM M →
      C' i ⊆ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh i)))) := fun i hi =>
    subM_trans (hC'_sub_C i) (hC_cof i hi).1
  have hC'_sub_κ : ∀ i : M, i ∈ₘ omegaM M → C' i ⊆ₘ κ := fun i hi =>
    subM_trans (hC'_sub_top i hi)
      (hκ_inf.1.1.1 _ (alephSeqM_mem_alephOmegaM (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om i hi))))))
  have hC'_cof : ∀ i : M, i ∈ₘ omegaM M →
      ∀ α : M, α ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh i)))) →
        ∃ x : M, x ∈ₘ C' i ∧ α ⊆ₘ x := by
    intro i hi α hα
    set m1 := succOrdM (doubleM (sh i))
    have hm1 : m1 ∈ₘ omegaM M := mem_omegaM_succ (doubleM_mem_omegaM (hsh_om i hi))
    have hμ1_lt : (alephSeqM M ⬝ₘ m1) ∈ₘ (alephSeqM M ⬝ₘ succOrdM m1) := by
      rw [alephSeqM_succ hm1]; exact (succCardM_spec (alephSeqM_isCardinal hm1)).2.2.1
    have hα_ord : IsOrdinalM α := isOrdinalM_mem (alephSeqM_isCardinal (mem_omegaM_succ hm1)).1 hα
    have hμ1_ord : IsOrdinalM (alephSeqM M ⬝ₘ m1) := (alephSeqM_isCardinal hm1).1
    set β := α ∪ₘ (alephSeqM M ⬝ₘ m1)
    have hβ_lt : β ∈ₘ (alephSeqM M ⬝ₘ succOrdM m1) := by
      dsimp only [β]
      rcases ord_union_eq_max hα_ord hμ1_ord with heq | heq
      · rw [heq]; exact hα
      · rw [heq]; exact hμ1_lt
    obtain ⟨x, hxC, hβx⟩ := (hC_cof i hi).2 β hβ_lt
    refine ⟨x, (hC'_mem i x).mpr ⟨hxC, fun z hz => hβx z (mem_unionM.mpr (Or.inr hz))⟩,
      fun z hz => hβx z (mem_unionM.mpr (Or.inl hz))⟩
  have hC'_card : ∀ i : M, i ∈ₘ omegaM M →
      CardEqM (C' i) (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh i)))) := by
    intro i hi
    set m1 := succOrdM (doubleM (sh i))
    have hm1 : m1 ∈ₘ omegaM M := mem_omegaM_succ (doubleM_mem_omegaM (hsh_om i hi))
    rw [alephSeqM_succ hm1]
    exact cofinal_succCardM_cardEq (alephSeqM_isInfCardinal hm1)
      (alephSeqM_succ hm1 ▸ hC'_sub_top i hi)
      (fun α hα => hC'_cof i hi α (alephSeqM_succ hm1 ▸ hα))
  have hC'_def : DefFn1 M C' := by
    have h2 : Def2 M (fun i x => x ∈ₘ (C ⬝ₘ i) ∧ (alephSeqM M ⬝ₘ succOrdM (doubleM (sh i))) ⊆ₘ x) := by
      have h1 : Def2 M (fun i x => x ∈ₘ (C ⬝ₘ i)) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM C)).and
          (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun i x =>
          ⟨fun ⟨S, hS, hxS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨C ⬝ₘ i, rfl, h⟩⟩
      have h2' : Def2 M (fun i x => (alephSeqM M ⬝ₘ succOrdM (doubleM (sh i))) ⊆ₘ x) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02
            (DefFn1.comp (DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_addM d) defFn1_doubleM) defFn1_succOrdM)
              (DefFn2.fix_left defFn2_appM (alephSeqM M)))).and
          (Def3.of_def2_12 def2_subM.swap))).iff_of_equiv fun i x =>
          ⟨fun ⟨μ, hμ, hsub⟩ => by dsimp only at hμ; rwa [hμ], fun h => ⟨alephSeqM M ⬝ₘ succOrdM (doubleM (sh i)), rfl, h⟩⟩
      exact h1.and h2'
    have h3 : Def3 M (fun i W x => x ∈ₘ W ↔ x ∈ₘ (C ⬝ₘ i) ∧ (alephSeqM M ⬝ₘ succOrdM (doubleM (sh i))) ⊆ₘ x) :=
      (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 h2)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun i W =>
      ⟨fun h => extM fun x => (hC'_mem i x).trans (h x).symm,
       fun h x => by rw [← h]; exact hC'_mem i x⟩
  have hR_y : Def2 M (fun i x => x ∈ₘ C' i) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 hC'_def).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun i x =>
      ⟨fun ⟨S, hS, hxS⟩ => hS ▸ hxS, fun h => ⟨C' i, rfl, h⟩⟩
  let yFn : M → M := ordMinM (fun i x => x ∈ₘ C' i) hR_y
  have hy_def : DefFn1 M yFn := defFn1_ordMinM hR_y
  have hy_in_C' : ∀ i : M, i ∈ₘ omegaM M → yFn i ∈ₘ C' i := fun i hi => by
    have h0_lt : emptyM M ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh i)))) :=
      (alephSeqM_isInfCardinal (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om i hi))))).2 _ mem_omegaM_zero
    obtain ⟨x, hxC', _⟩ := hC'_cof i hi (emptyM M) h0_lt
    exact (ordMinM_spec hR_y ⟨x, isOrdinalM_mem hκ_inf.1.1 (hC'_sub_κ i hi x hxC'), hxC'⟩).2.1
  set y := mkFuncM (omegaM M) hy_def
  have hy_fn : IsFuncM y (omegaM M) κ := isFuncM_mkFuncM hy_def fun i hi => hC'_sub_κ i hi _ (hy_in_C' i hi)
  have hy_app : ∀ i : M, i ∈ₘ omegaM M → (y ⬝ₘ i) ∈ₘ C' i := fun i hi => by
    rw [appM_mkFuncM hy_def (fun i' hi' => hC'_sub_κ i' hi' _ (hy_in_C' i' hi')) hi]
    exact hy_in_C' i hi
  have hy_mono : ∀ i j : M, i ∈ₘ omegaM M → j ∈ₘ omegaM M → i ∈ₘ j → (y ⬝ₘ i) ∈ₘ (y ⬝ₘ j) := fun i j hi hj hij => by
    have h1 : (y ⬝ₘ i) ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh i)))) := hC'_sub_top i hi _ (hy_app i hi)
    have hsh_lt : sh i ∈ₘ sh j := addM_strict_mono_right hd hi hj hij
    have h2 : (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh i)))) ⊆ₘ (alephSeqM M ⬝ₘ succOrdM (doubleM (sh j))) :=
      alephSeqM_mono (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om i hi))))
        (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om j hj)))
        (two_succ_le_next (hsh_om i hi) (hsh_om j hj) hsh_lt)
    exact ((hC'_mem j _).mp (hy_app j hj)).2 _ (h2 _ h1)
  have hy_inj : IsInjM y (omegaM M) κ := ⟨hy_fn, fun i hi j hj heq => by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hi) (isOrdinalM_mem omegaM_isOrdinal hj) with hlt | heq' | hgt
    · exact (mem_irreflM _ (heq ▸ hy_mono i j hi hj hlt)).elim
    · exact heq'
    · exact (mem_irreflM _ (heq.symm ▸ hy_mono j i hj hi hgt)).elim⟩
  set Y := ranM y
  have hYκ : Y ⊆ₘ κ := fun w hw => by
    rcases mem_ranM.mp hw with ⟨i, hi⟩; exact (opairM_mem_prodM.mp (hy_fn.1 _ hi)).2
  have hYinf : IsInfiniteM Y := isInfiniteM_iff_omegaM_le.mpr
    (cardLeM_of_cardEqM ⟨y, ⟨⟨isFuncM_to_ranM hy_fn, hy_inj.2⟩, fun w hw => by
      rcases mem_ranM.mp hw with ⟨i, hi⟩
      exact ⟨i, (opairM_mem_prodM.mp (hy_fn.1 _ hi)).1, appM_eq_of_mem (isFuncM_to_ranM hy_fn) hi⟩⟩⟩)
  -- Downward-avoiding induction on `m ∈ₘ ωₘ`:
  let AvoidProp : M → Prop := fun m =>
    ∀ idx T : M, IsFuncM idx m (omegaM M) →
      (∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) →
      T ∈ₘ finSubM κ →
      ∃ b : M, IsFuncM b m κ ∧
        (∀ k : M, k ∈ₘ m → (b ⬝ₘ k) ∈ₘ C' (idx ⬝ₘ k)) ∧
        (∀ k D : M, k ∈ₘ m → D ∈ₘ finSubM κ →
          (∀ d' : M, d' ∈ₘ D →
            (∃ j : M, j ∈ₘ k ∧ d' ∈ₘ C' (idx ⬝ₘ j)) ∨
            (∃ j : M, j ∈ₘ m ∧ k ∈ₘ j ∧ d' = (b ⬝ₘ j)) ∨
            d' ∈ₘ T) →
          (g ⬝ₘ D) ≠ (b ⬝ₘ k))
  have hAvoid_def : Def1 M AvoidProp := by
    have hmono_idx : Def2 M (fun m idx => ∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) := by
      have h4_lt : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 2) ∈ₘ (xs 1 ⬝ₘ xs 3)) := by
        have h6 : Definable M (fun zs : Fin 6 → M =>
            (zs 1 ⬝ₘ zs 2) = zs 4 ∧ (zs 1 ⬝ₘ zs 3) = zs 5 ∧ zs 4 ∈ₘ zs 5) :=
          (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![1, 2, 4]) defFn2_appM)).and
          ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![1, 3, 5]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![4, 5]) Def2.mem)))
        have h5 := (Definable.ex h6).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 2 ∈ₘ xs 0 ∧ xs 3 ∈ₘ xs 0 ∧ xs 2 ∈ₘ xs 3) → (xs 1 ⬝ₘ xs 2) ∈ₘ (xs 1 ⬝ₘ xs 3)) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0]) Def2.mem)).and
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem)))).imp h4_lt
      have h3 : Def3 M (fun m idx j => ∀ k, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) :=
        (Definable.all h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h k h1 h2 h3 => h k ⟨h1, h2, h3⟩, fun h k ⟨h1, h2, h3⟩ => h k h1 h2 h3⟩
      exact Def2.all_of_def3 h3
    have hmemC' : Def3 M (fun idx j d' => d' ∈ₘ C' (idx ⬝ₘ j)) := by
      have h4 : Definable M (fun xs : Fin 4 → M => C' (xs 0 ⬝ₘ xs 1) = xs 3 ∧ xs 2 ∈ₘ xs 3) := by
        have hfn : DefFn2 M (fun idx j => C' (idx ⬝ₘ j)) := by
          have h4' : Definable M (fun as : Fin 4 → M => (as 0 ⬝ₘ as 1) = as 3 ∧ C' (as 3) = as 2) :=
            (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 1, 3]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![3, 2]) hC'_def))
          exact (Definable.ex h4').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
        exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 3]) hfn)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem))
      exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have hb_inC' : Definable M (fun xs : Fin 4 → M => ∀ k : M, k ∈ₘ xs 0 → (xs 3 ⬝ₘ k) ∈ₘ C' (xs 1 ⬝ₘ k)) := by
      have h5_concl : Definable M (fun ys : Fin 5 → M => (ys 3 ⬝ₘ ys 4) ∈ₘ C' (ys 1 ⬝ₘ ys 4)) := by
        have h6 : Definable M (fun zs : Fin 6 → M => (zs 3 ⬝ₘ zs 4) = zs 5 ∧ zs 5 ∈ₘ C' (zs 1 ⬝ₘ zs 4)) :=
          (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![3, 4, 5]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![1, 4, 5]) hmemC'))
        exact (Definable.ex h6).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
      have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 0 → (ys 3 ⬝ₘ ys 4) ∈ₘ C' (ys 1 ⬝ₘ ys 4)) :=
        (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem)).imp h5_concl
      exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hb_avoid : Definable M (fun xs : Fin 4 → M =>
        ∀ k D : M, k ∈ₘ xs 0 → D ∈ₘ finSubM κ →
          (∀ d' : M, d' ∈ₘ D →
            (∃ j : M, j ∈ₘ k ∧ d' ∈ₘ C' (xs 1 ⬝ₘ j)) ∨
            (∃ j : M, j ∈ₘ xs 0 ∧ k ∈ₘ j ∧ d' = (xs 3 ⬝ₘ j)) ∨
            d' ∈ₘ xs 2) →
          (g ⬝ₘ D) ≠ (xs 3 ⬝ₘ k)) := by
      have h7_left : Definable M (fun ws : Fin 7 → M => ∃ j : M, j ∈ₘ ws 4 ∧ ws 6 ∈ₘ C' (ws 1 ⬝ₘ j)) := by
        have h8 : Definable M (fun vs : Fin 8 → M => vs 7 ∈ₘ vs 4 ∧ vs 6 ∈ₘ C' (vs 1 ⬝ₘ vs 7)) :=
          (Definable.iff_of_equiv (fun vs => by simp) (Definable.reindex (g := ![7, 4]) Def2.mem)).and
          (Definable.iff_of_equiv (fun vs => by simp) (Definable.reindex (g := ![1, 7, 6]) hmemC'))
        exact (Definable.ex h8).iff_of_equiv fun ws => by simp only [Fin.snoc]; rfl
      have h7_mid : Definable M (fun ws : Fin 7 → M => ∃ j : M, j ∈ₘ ws 0 ∧ ws 4 ∈ₘ j ∧ ws 6 = (ws 3 ⬝ₘ j)) := by
        have h8 : Definable M (fun vs : Fin 8 → M => vs 7 ∈ₘ vs 0 ∧ vs 4 ∈ₘ vs 7 ∧ (vs 3 ⬝ₘ vs 7) = vs 6) :=
          (Definable.iff_of_equiv (fun vs => by simp) (Definable.reindex (g := ![7, 0]) Def2.mem)).and
          ((Definable.iff_of_equiv (fun vs => by simp) (Definable.reindex (g := ![4, 7]) Def2.mem)).and
          (Definable.iff_of_equiv (fun vs => by simp) (Definable.reindex (g := ![3, 7, 6]) defFn2_appM)))
        exact (Definable.ex h8).iff_of_equiv fun ws => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, h3.symm⟩, fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, h3.symm⟩⟩
      have h7_memD : Definable M (fun ws : Fin 7 → M => ws 6 ∈ₘ ws 5 →
          (∃ j : M, j ∈ₘ ws 4 ∧ ws 6 ∈ₘ C' (ws 1 ⬝ₘ j)) ∨
          (∃ j : M, j ∈ₘ ws 0 ∧ ws 4 ∈ₘ j ∧ ws 6 = (ws 3 ⬝ₘ j)) ∨ ws 6 ∈ₘ ws 2) :=
        (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![6, 5]) Def2.mem)).imp
          (h7_left.or (h7_mid.or (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![6, 2]) Def2.mem))))
      have h6_ne : Definable M (fun us : Fin 6 → M => (g ⬝ₘ us 5) ≠ (us 3 ⬝ₘ us 4)) := by
        have h7 : Definable M (fun ws : Fin 7 → M => (g ⬝ₘ ws 5) = ws 6 ∧ (ws 3 ⬝ₘ ws 4) = ws 6) :=
          (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![5, 6]) (DefFn2.fix_left defFn2_appM g))).and
          (Definable.iff_of_equiv (fun ws => by simp) (Definable.reindex (g := ![3, 4, 6]) defFn2_appM))
        exact ((Definable.ex h7).iff_of_equiv fun us => by simp [Fin.snoc]; exact eq_comm).not
      have h6 : Definable M (fun us : Fin 6 → M =>
          (us 4 ∈ₘ us 0 ∧ us 5 ∈ₘ finSubM κ ∧
            ∀ d' : M, d' ∈ₘ us 5 → (∃ j : M, j ∈ₘ us 4 ∧ d' ∈ₘ C' (us 1 ⬝ₘ j)) ∨
              (∃ j : M, j ∈ₘ us 0 ∧ us 4 ∈ₘ j ∧ d' = (us 3 ⬝ₘ j)) ∨ d' ∈ₘ us 2) → (g ⬝ₘ us 5) ≠ (us 3 ⬝ₘ us 4)) :=
        ((Definable.iff_of_equiv (fun us => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem)).and
          ((Definable.iff_of_equiv (fun us => by simp) (Definable.reindex (g := ![5]) (Def1.mem_const (finSubM κ)))).and
          ((Definable.all h7_memD).iff_of_equiv fun us => by simp only [Fin.snoc]; rfl))).imp h6_ne
      exact (Definable.all (Definable.all h6)).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h k D h1 h2 h3 => h k D ⟨h1, h2, h3⟩, fun h k D ⟨h1, h2, h3⟩ => h k D h1 h2 h3⟩
    have h4_ex : Definable M (fun xs : Fin 4 → M =>
        IsFuncM (xs 3) (xs 0) κ ∧ (∀ k : M, k ∈ₘ xs 0 → (xs 3 ⬝ₘ k) ∈ₘ C' (xs 1 ⬝ₘ k)) ∧
          ∀ k D : M, k ∈ₘ xs 0 → D ∈ₘ finSubM κ →
            (∀ d' : M, d' ∈ₘ D → (∃ j : M, j ∈ₘ k ∧ d' ∈ₘ C' (xs 1 ⬝ₘ j)) ∨
              (∃ j : M, j ∈ₘ xs 0 ∧ k ∈ₘ j ∧ d' = (xs 3 ⬝ₘ j)) ∨ d' ∈ₘ xs 2) →
            (g ⬝ₘ D) ≠ (xs 3 ⬝ₘ k)) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) (def2_of_def3_2 κ def3_isFuncM))).and
        (hb_inC'.and hb_avoid)
    have h3 : Def3 M (fun m idx T =>
        (IsFuncM idx m (omegaM M) ∧ (∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) ∧ T ∈ₘ finSubM κ) →
        ∃ b : M, IsFuncM b m κ ∧ (∀ k : M, k ∈ₘ m → (b ⬝ₘ k) ∈ₘ C' (idx ⬝ₘ k)) ∧
          ∀ k D : M, k ∈ₘ m → D ∈ₘ finSubM κ →
            (∀ d' : M, d' ∈ₘ D → (∃ j : M, j ∈ₘ k ∧ d' ∈ₘ C' (idx ⬝ₘ j)) ∨
              (∃ j : M, j ∈ₘ m ∧ k ∈ₘ j ∧ d' = (b ⬝ₘ j)) ∨ d' ∈ₘ T) →
            (g ⬝ₘ D) ≠ (b ⬝ₘ k)) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 0]) (def2_of_def3_2 (omegaM M) def3_isFuncM))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1]) hmono_idx)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const (finSubM κ)))))).imp
      ((Definable.ex h4_ex).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Definable.all (Definable.all h3)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h idx T h1 h2 h3 => h idx T ⟨h1, h2, h3⟩, fun h idx T ⟨h1, h2, h3⟩ => h idx T h1 h2 h3⟩
  have hAvoid_all : ∀ m : M, m ∈ₘ omegaM M → AvoidProp m := by
    refine omegaM_ind hAvoid_def ?_ ?_
    · intro idx T _ _ _
      exact ⟨emptyM M, ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩,
        fun _ h => (notMem_emptyM _ h).elim, fun _ _ h => (notMem_emptyM _ h).elim⟩
    · intro m hm ih idx T hidx hidx_mono hT
      have hm_in_sm : m ∈ₘ succOrdM m := mem_succOrdM.mpr (Or.inl rfl)
      set im := idx ⬝ₘ m
      have him_om : im ∈ₘ omegaM M := appM_mem hidx hm_in_sm
      set μ := alephSeqM M ⬝ₘ succOrdM (doubleM (sh im))
      have hμ_inf : IsInfCardinalM μ := alephSeqM_isInfCardinal (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om im him_om)))
      set Uset := μ ∪ₘ T
      have hT_sub_κ : T ⊆ₘ κ := (mem_finSubM.mp hT).1
      have hT_le_μ : CardLeM T μ := by
        have hTfin : IsFiniteM T := (mem_finSubM.mp hT).2
        have hcard_lt : cardM T ∈ₘ μ := hμ_inf.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp hTfin)
        exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq T))) (cardLeM_of_subM (hμ_inf.1.1.1 _ hcard_lt))
      have hU_le_μ : CardLeM Uset μ := cardLeM_union hμ_inf (cardLeM_refl μ) hT_le_μ
      have hfinU_le_μ : CardLeM (finSubM Uset) μ := cardLeM_finSubM hμ_inf hU_le_μ
      obtain ⟨Img, hImg_mem⟩ := image_exists (DefFn2.fix_left defFn2_appM g) (finSubM Uset)
      have hImg_le_μ : CardLeM Img μ := cardLeM_trans (cardLeM_imageM (DefFn2.fix_left defFn2_appM g) hImg_mem) hfinU_le_μ
      have hμ_lt_top : μ ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh im)))) := by
        rw [alephSeqM_succ (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om im him_om)))]
        exact (succCardM_spec hμ_inf.1).2.2.1
      have hex_xm : ∃ xm : M, xm ∈ₘ C' im ∧ ¬ (xm ∈ₘ Img) := by
        by_contra hno; push Not at hno
        have htop_le_μ : CardLeM (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh im)))) μ :=
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (hC'_card im him_om)))
            (cardLeM_trans (cardLeM_of_subM hno) hImg_le_μ)
        exact not_cardLeM_of_ord_lt (alephSeqM_isCardinal (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om im him_om)))))
          hμ_lt_top htop_le_μ
      obtain ⟨xm, hxm_C', hxm_not_Img⟩ := hex_xm
      have hxm_κ : xm ∈ₘ κ := hC'_sub_κ im him_om xm hxm_C'
      set T' := insertM xm T
      have hT'_fin : T' ∈ₘ finSubM κ := mem_finSubM.mpr
        ⟨fun z hz => (mem_insertM.mp hz).elim (· ▸ hxm_κ) (hT_sub_κ z), isFiniteM_insert (mem_finSubM.mp hT).2⟩
      have hm_sub_sm : m ⊆ₘ succOrdM m := fun z hz => mem_succOrdM.mpr (Or.inr hz)
      have hidx_res := isFuncM_restrict hidx hm_sub_sm
      have hidx_res_mono : ∀ j k : M, j ∈ₘ m → k ∈ₘ m → j ∈ₘ k →
          (restrictM idx m ⬝ₘ j) ∈ₘ (restrictM idx m ⬝ₘ k) := fun j k hj hk hjk => by
        rw [appM_restrict hidx hm_sub_sm hj, appM_restrict hidx hm_sub_sm hk]
        exact hidx_mono j k (hm_sub_sm j hj) (hm_sub_sm k hk) hjk
      obtain ⟨b₀, hb₀_fn, hb₀_C', hb₀_av⟩ := ih (restrictM idx m) T' hidx_res hidx_res_mono hT'_fin
      set b := insertM (opairM m xm) b₀
      have hb_fn : IsFuncM b (succOrdM m) κ := by
        have hm_not_m : ¬ (m ∈ₘ m) := mem_irreflM m
        refine ⟨fun p hp => ?_, fun k hk => ?_⟩
        · rcases mem_insertM.mp hp with rfl | hpb₀
          · exact opairM_mem_prodM.mpr ⟨hm_in_sm, hxm_κ⟩
          · rcases mem_prodM.mp (hb₀_fn.1 p hpb₀) with ⟨k, hk, w, hw, rfl⟩
            exact opairM_mem_prodM.mpr ⟨hm_sub_sm k hk, hw⟩
        · rcases mem_succOrdM.mp hk with rfl | hkm
          · refine ⟨xm, hxm_κ, mem_insertM.mpr (Or.inl rfl), fun w hw => ?_⟩
            rcases mem_insertM.mp hw with heq | hwb₀
            · exact (opairM_inj heq).2
            · exact (hm_not_m (opairM_mem_prodM.mp (hb₀_fn.1 _ hwb₀)).1).elim
          · obtain ⟨w, hwκ, hkw, huniq⟩ := hb₀_fn.2 k hkm
            refine ⟨w, hwκ, mem_insertM.mpr (Or.inr hkw), fun w' hw' => ?_⟩
            rcases mem_insertM.mp hw' with heq | hw'b₀
            · exact (hm_not_m ((opairM_inj heq).1 ▸ hkm)).elim
            · exact huniq w' hw'b₀
      have hb_app_m : (b ⬝ₘ m) = xm := appM_eq_of_mem hb_fn (mem_insertM.mpr (Or.inl rfl))
      have hb_app_lt : ∀ k : M, k ∈ₘ m → (b ⬝ₘ k) = (b₀ ⬝ₘ k) := fun k hk =>
        appM_eq_of_mem hb_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hb₀_fn hk)))
      refine ⟨b, hb_fn, fun k hk => ?_, fun k D hk hD hD_mem => ?_⟩
      · rcases mem_succOrdM.mp hk with rfl | hkm
        · rw [hb_app_m]; exact hxm_C'
        · rw [hb_app_lt k hkm]
          have h := hb₀_C' k hkm
          rwa [appM_restrict hidx hm_sub_sm hkm] at h
      · rcases mem_succOrdM.mp hk with hkm | hkm
        · rw [hkm, hb_app_m]
          intro hgeq
          have hD_sub_U : D ⊆ₘ Uset := fun d' hd' => by
            rcases hD_mem d' hd' with ⟨j, hjm, hd'C'⟩ | ⟨j, hjsm, hmj, _⟩ | hd'T
            · rw [hkm] at hjm
              have hij_lt : (idx ⬝ₘ j) ∈ₘ im := hidx_mono j m (hm_sub_sm j hjm) hm_in_sm hjm
              have hj_om : (idx ⬝ₘ j) ∈ₘ omegaM M := appM_mem hidx (hm_sub_sm j hjm)
              have hd'_top : d' ∈ₘ (alephSeqM M ⬝ₘ succOrdM (succOrdM (doubleM (sh (idx ⬝ₘ j))))) :=
                hC'_sub_top (idx ⬝ₘ j) hj_om d' hd'C'
              have hsh_lt : sh (idx ⬝ₘ j) ∈ₘ sh im := addM_strict_mono_right hd hj_om him_om hij_lt
              exact mem_unionM.mpr (Or.inl (alephSeqM_mono
                (mem_omegaM_succ (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om _ hj_om))))
                (mem_omegaM_succ (doubleM_mem_omegaM (hsh_om im him_om)))
                (two_succ_le_next (hsh_om _ hj_om) (hsh_om im him_om) hsh_lt) d' hd'_top))
            · rw [hkm] at hmj
              rcases mem_succOrdM.mp hjsm with hjm | hjm
              · exact (mem_irreflM m (hjm ▸ hmj)).elim
              · exact (mem_asymmM hmj hjm).elim
            · exact mem_unionM.mpr (Or.inr hd'T)
          exact hxm_not_Img ((hImg_mem xm).mpr ⟨D, mem_finSubM.mpr ⟨hD_sub_U, (mem_finSubM.mp hD).2⟩, hgeq⟩)
        · rw [hb_app_lt k hkm]
          refine hb₀_av k D hkm hD fun d' hd' => ?_
          rcases hD_mem d' hd' with ⟨j, hjk, hd'C'⟩ | ⟨j, hjsm, hkj, rfl⟩ | hd'T
          · have hjm : j ∈ₘ m := (isOrdinalM_mem omegaM_isOrdinal hm).1 k hkm j hjk
            exact Or.inl ⟨j, hjk, by rw [appM_restrict hidx hm_sub_sm hjm]; exact hd'C'⟩
          · rcases mem_succOrdM.mp hjsm with hjm | hjm
            · rw [hjm, hb_app_m]; exact Or.inr (Or.inr (mem_insertM.mpr (Or.inl rfl)))
            · rw [hb_app_lt j hjm]; exact Or.inr (Or.inl ⟨j, hjm, hkj, rfl⟩)
          · exact Or.inr (Or.inr (mem_insertM.mpr (Or.inr hd'T)))
  -- Show `Y` is free for `g`!
  refine ⟨Y, hYκ, hYinf, fun B hB hBY hgY => ?_⟩
  rcases mem_ranM.mp hgY with ⟨i₀, hi₀_mem⟩
  have hi₀_om : i₀ ∈ₘ omegaM M := (opairM_mem_prodM.mp (hy_fn.1 _ hi₀_mem)).1
  have hgB_eq : (g ⬝ₘ B) = (y ⬝ₘ i₀) := (appM_eq_of_mem hy_fn hi₀_mem).symm
  set S := insertM (y ⬝ₘ i₀) B
  have hS_fin : S ∈ₘ finSubM κ := mem_finSubM.mpr
    ⟨fun z hz => (mem_insertM.mp hz).elim (· ▸ appM_mem hy_fn hi₀_om) (fun h => hYκ z (hBY z h)),
     isFiniteM_insert (mem_finSubM.mp hB).2⟩
  have hS_sub_Y : S ⊆ₘ Y := fun z hz => (mem_insertM.mp hz).elim (· ▸ mem_ranM.mpr ⟨i₀, opairM_appM_mem hy_fn hi₀_om⟩) (hBY z)
  -- Preimage `J := {i ∈ₘ ωₘ | y ⬝ₘ i ∈ₘ S}` is finite, so `ordCollapseM J : n → J` gives `idx`!
  let J := sepM (omegaM M) (Def1.comp_fn (DefFn2.fix_left defFn2_appM y) (Def1.mem_const S))
  have hJ_sub_om : J ⊆ₘ omegaM M := sepM_sub _
  have hJ_fin : IsFiniteM J := by
    have hle : CardLeM J S := by
      refine ⟨restrictM y J, ⟨fun p hp => ?_, fun i hi => ?_⟩, fun i₁ hi₁ i₂ hi₂ heq => ?_⟩
      · rcases mem_restrictM.mp hp with ⟨hpy, i, hiJ, w, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hiJ, (appM_eq_of_mem hy_fn hpy) ▸ ((mem_sepM _).mp hiJ).2⟩
      · obtain ⟨w, _, hiw, huniq⟩ := hy_fn.2 i (hJ_sub_om i hi)
        exact ⟨w, (appM_eq_of_mem hy_fn hiw) ▸ ((mem_sepM _).mp hi).2,
          mem_restrictM.mpr ⟨hiw, i, hi, w, rfl⟩, fun w' hw' => huniq w' (mem_restrictM.mp hw').1⟩
      · rw [appM_restrict hy_fn hJ_sub_om hi₁, appM_restrict hy_fn hJ_sub_om hi₂] at heq
        exact hy_inj.2 i₁ (hJ_sub_om i₁ hi₁) i₂ (hJ_sub_om i₂ hi₂) heq
    have hc_le : cardM J ⊆ₘ cardM S := cardM_le_iff.mpr hle
    have hcS_om : cardM S ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hS_fin).2
    exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
      rcases (ord_sub_iff (cardM_isCardinal J).1 (cardM_isCardinal S).1).mp hc_le with h | h
      · exact omegaM_isOrdinal.1 _ hcS_om _ h
      · exact h ▸ hcS_om)
  set n := cardM J
  have hn_om : n ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hJ_fin
  have hiso : IsOrdIsoM (ordCollapseM J) n J := ordCollapseM_fin_dom omegaM_isOrdinal hJ_sub_om hJ_fin
  set idx := ordCollapseM J
  have hidx_fn : IsFuncM idx n (omegaM M) := isFuncM_cod_mono hiso.2.1.1.1 hJ_sub_om
  have hidx_mono : ∀ j k : M, j ∈ₘ n → k ∈ₘ n → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k) := fun j k hj hk hjk =>
    (hiso.2.2 j k hj hk).mp hjk
  set a := compM y idx n
  have ha_fn : IsFuncM a n κ := isFuncM_compM hidx_fn hy_fn
  have ha_C : ∀ k : M, k ∈ₘ n → (a ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k)) := fun k hk => by
    rw [appM_compM hidx_fn hy_fn hk]
    exact hC'_sub_C _ _ (hy_app (idx ⬝ₘ k) (appM_mem hidx_fn hk))
  have hran_a : ranM a = S := by
    apply extM; intro w
    rw [mem_ranM]
    constructor
    · rintro ⟨k, hk⟩
      have hkn : k ∈ₘ n := (opairM_mem_prodM.mp (ha_fn.1 _ hk)).1
      have hweq : (a ⬝ₘ k) = w := appM_eq_of_mem ha_fn hk
      rw [← hweq, appM_compM hidx_fn hy_fn hkn]
      exact ((mem_sepM _).mp (appM_mem hiso.2.1.1.1 hkn)).2
    · intro hwS
      rcases mem_ranM.mp (hS_sub_Y w hwS) with ⟨i, hi_mem⟩
      have hi_om : i ∈ₘ omegaM M := (opairM_mem_prodM.mp (hy_fn.1 _ hi_mem)).1
      have hwi : (y ⬝ₘ i) = w := appM_eq_of_mem hy_fn hi_mem
      have hiJ : i ∈ₘ J := (mem_sepM _).mpr ⟨hi_om, hwi.symm ▸ hwS⟩
      obtain ⟨k, hkn, hidx_k⟩ := hiso.2.1.2 i hiJ
      refine ⟨k, ?_⟩
      have : (a ⬝ₘ k) = w := by rw [appM_compM hidx_fn hy_fn hkn, hidx_k, hwi]
      exact this ▸ opairM_appM_mem ha_fn hkn
  -- Obtain avoiding `b` for `idx` with `T = ∅ₘ`!
  obtain ⟨b, hb_fn, hb_C', hb_av⟩ := hAvoid_all n hn_om idx (emptyM M) hidx_fn hidx_mono
    (mem_finSubM.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty⟩)
  have hb_C : ∀ k : M, k ∈ₘ n → (b ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k)) := fun k hk => hC'_sub_C _ _ (hb_C' k hk)
  have hran_b_fin : ranM b ∈ₘ finSubM κ := mem_finSubM.mpr
    ⟨fun w hw => by rcases mem_ranM.mp hw with ⟨k, hk⟩; exact (opairM_mem_prodM.mp (hb_fn.1 _ hk)).2,
     by
       have hle : CardLeM (ranM b) n := cardLeM_of_surj (isFuncM_to_ranM hb_fn) fun w hw => by
         rcases mem_ranM.mp hw with ⟨k, hk⟩
         exact ⟨k, (opairM_mem_prodM.mp (hb_fn.1 _ hk)).1, appM_eq_of_mem (isFuncM_to_ranM hb_fn) hk⟩
       have hc_le : cardM (ranM b) ⊆ₘ n := subM_trans (cardM_le_iff.mpr hle) (cardM_sub_ord (isOrdinalM_mem omegaM_isOrdinal hn_om))
       exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
         rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn_om)).mp hc_le with h | h
         · exact omegaM_isOrdinal.1 _ hn_om _ h
         · exact h ▸ hn_om)⟩
  have hfb_zero : (f ⬝ₘ ranM b) = emptyM M := by
    rw [hf_eq_zero (ranM b) hran_b_fin]
    intro D hD hD_sub hgb
    rcases mem_ranM.mp hgb with ⟨k, hk⟩
    have hkn : k ∈ₘ n := (opairM_mem_prodM.mp (hb_fn.1 _ hk)).1
    have hgb_eq : (g ⬝ₘ D) = (b ⬝ₘ k) := (appM_eq_of_mem hb_fn hk).symm
    refine hb_av k D hkn hD (fun d' hd' => ?_) hgb_eq
    rcases mem_ranM.mp (hD_sub d' hd') with ⟨j, hj⟩
    have hjn : j ∈ₘ n := (opairM_mem_prodM.mp (hb_fn.1 _ hj)).1
    have hd'_eq : d' = (b ⬝ₘ j) := (appM_eq_of_mem hb_fn hj).symm
    rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn_om) hjn)
        (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn_om) hkn) with hjk | rfl | hkj
    · exact Or.inl ⟨j, hjk, hd'_eq.symm ▸ hb_C' j hjn⟩
    · exact (hg_anti D hD (by rw [hgb_eq, ← hd'_eq]; exact hd')).elim
    · exact Or.inr (Or.inl ⟨j, hjn, hkj, hd'_eq⟩)
  have hfa_zero : (f ⬝ₘ S) = emptyM M := by
    rw [← hran_a, hC_hom n idx a b hn_om hidx_fn hidx_mono ha_fn hb_fn ha_C hb_C, hfb_zero]
  exact ((hf_eq_zero S hS_fin).mp hfa_zero) B hB (fun z hz => mem_insertM.mpr (Or.inr hz))
    (hgB_eq ▸ mem_insertM.mpr (Or.inl rfl))

/-! ### 2. Cardinality Bound on `levyHeadPoset` & The No-Tail Lemma (`levyProd_no_tail_lemma`) -/

/-- Cardinality of a single Levy collapse `Col(lam, <μ)` is `≤ μ` whenever `lam < μ` and
`μ` is strongly inaccessible. -/
lemma levyCol_cardLe_self {lam μ : M} (hlam : IsInfCardinalM lam)
    (hμ : IsStronglyInaccessibleM μ) (hlam_lt : lam ∈ₘ μ) :
    CardLeM (levyColPoset (μ := μ) hlam).P μ := by
  -- Every `c ∈ Col(lam, <μ)` has `|domM c| < lam < μ`, so by regularity of `μ`,
  -- `domM c ⊆ₘ α ×ₘ lam` for some `α ∈ₘ μ`, hence `c ∈ powersetM ((α ×ₘ lam) ×ₘ α)` (size `< μ`)!
  let Box : M → M := fun α => powersetM ((α ×ₘ lam) ×ₘ α)
  have hBox_def : DefFn1 M Box :=
    DefFn1.comp (defFn1_comp_pair (DefFn2.fix_right defFn2_prodM lam) Def2.eq defFn2_prodM) defFn1_powersetM
  obtain ⟨Ufam, hUfam_mem⟩ := image_exists hBox_def μ
  have hP_sub : (levyColPoset (μ := μ) hlam).P ⊆ₘ sUnionM Ufam := fun c hc => by
    have hcc := (mem_levyColPoset_iff hlam).mp hc
    obtain ⟨e, he⟩ := cardM_cardEq (domM c)
    have hcd_lt : cardM (domM c) ∈ₘ μ := by
      have h1 : cardM (domM c) ∈ₘ lam := by rw [← cardM_eq_self hlam.1]; exact cardM_lt_iff.mpr hcc.2.2.1
      exact hμ.1.1.1.1.1 lam hlam_lt _ h1
    let fstFn : M → M := fun i => succOrdM (fstM (e ⬝ₘ i))
    have hfst_def : DefFn1 M fstFn := DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM e) defFn1_fstM) defFn1_succOrdM
    have hfst_lt : ∀ i : M, i ∈ₘ cardM (domM c) → fstFn i ∈ₘ μ := fun i hi => by
      rcases mem_prodM.mp (hcc.2.1 _ (appM_mem he.1.1 hi)) with ⟨α, hαμ, _, _, heq⟩
      dsimp only [fstFn]; rw [heq, fstM_opairM]
      exact succOrdM_mem_of_infCardinal hμ.1.1 hαμ
    obtain ⟨δ, hδμ, hδbd⟩ := hμ.1.2 (cardM (domM c)) (mkFuncM (cardM (domM c)) hfst_def) hcd_lt (isFuncM_mkFuncM hfst_def hfst_lt)
    refine mem_sUnionM.mpr ⟨Box δ, (hUfam_mem _).mpr ⟨δ, hδμ, rfl⟩, mem_powersetM.mpr fun z hz => ?_⟩
    rcases mem_prodM.mp (hcc.1.1 z hz) with ⟨a, ha, b, _, rfl⟩
    rcases mem_prodM.mp (hcc.2.1 a ha) with ⟨α, _, ξ, hξ, rfl⟩
    obtain ⟨i, hi, heqi⟩ := he.2 (opairM α ξ) ha
    have hsα_lt_δ : succOrdM α ∈ₘ δ := by
      have h := hδbd i hi; rw [appM_mkFuncM hfst_def hfst_lt hi] at h
      dsimp only [fstFn] at h; rwa [heqi, fstM_opairM] at h
    have hα_lt_δ : α ∈ₘ δ := (isOrdinalM_mem hμ.1.1.1.1 hδμ).1 _ hsα_lt_δ α (mem_succOrdM.mpr (Or.inl rfl))
    have hb_eq : (c ⬝ₘ opairM α ξ) = b := appM_eq_of_mem hcc.1 hz
    have hb_lt_δ : b ∈ₘ δ := by
      rcases hcc.2.2.2 α ξ ha with ⟨rfl, hb0⟩ | ⟨_, hlt⟩
      · rw [← hb_eq, hb0]; exact hα_lt_δ
      · exact (isOrdinalM_mem hμ.1.1.1.1 hδμ).1 α hα_lt_δ b (hb_eq ▸ hlt)
    exact mem_prodM.mpr ⟨opairM α ξ, mem_prodM.mpr ⟨α, hα_lt_δ, ξ, hξ, rfl⟩, b, hb_lt_δ, rfl⟩
  have hUfam_le : CardLeM Ufam μ := cardLeM_imageM hBox_def hUfam_mem
  have hmem_le : ∀ X : M, X ∈ₘ Ufam → CardLeM X μ := fun X hX => by
    rcases (hUfam_mem X).mp hX with ⟨α, hαμ, rfl⟩
    exact (cardLtM_powerset_inacc hμ
      (cardLtM_prod hμ.1.1 hμ.2.1
        (cardLtM_prod hμ.1.1 hμ.2.1 (cardLtM_of_mem_cardinal hμ.1.1 hαμ) (cardLtM_of_mem_cardinal hμ.1.1 hlam_lt))
        (cardLtM_of_mem_cardinal hμ.1.1 hαμ))).1
  exact cardLeM_trans (cardLeM_of_subM hP_sub) (cardLeM_sUnion hμ.1.1 hUfam_le hmem_le)

/-- Cardinality of `levyHeadPoset hκ hi` is `≤ κ_seq ⬝ₘ i`! -/
lemma levyHead_cardLe_kappa_i {κ_seq i : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M) :
    CardLeM (levyHeadPoset hκ hi).P (κ_seq ⬝ₘ i) := by
  have hκi := (hκ.2 i hi).1
  have hi_sub : i ⊆ₘ omegaM M := omegaM_isOrdinal.1 i hi
  have hsing_sub : singM i ⊆ₘ omegaM M := fun j hj => (mem_singM.mp hj) ▸ hi
  have hdisj : ∀ j : M, j ∈ₘ i → ¬ (j ∈ₘ singM i) := fun j hj hs => mem_irreflM i ((mem_singM.mp hs) ▸ hj)
  have hunion : (i ∪ₘ singM i) = succOrdM i := extM fun j => by rw [mem_unionM, mem_singM, mem_succOrdM]; tauto
  have hiso_raw := levySlice_split_iso hκ hi_sub hsing_sub hdisj
  have hpos_eq : levySlicePoset hκ (show (i ∪ₘ singM i) ⊆ₘ omegaM M from
      fun j hj => (mem_unionM.mp hj).elim (hi_sub j) (hsing_sub j)) = levyHeadPoset hκ hi := by
    dsimp only [levyHeadPoset]; congr 1
  let iso_split : ForcingPosetIso (levyHeadPoset hκ hi)
      (prodPoset (levySlicePoset hκ hi_sub) (levySlicePoset hκ hsing_sub)) := hpos_eq ▸ hiso_raw
  -- Factor 1 has size `< κ_i` (hence `≤ κ_i`):
  have h1_le : CardLeM (levySlicePoset hκ hi_sub).P (κ_seq ⬝ₘ i) := by
    have hex_bound : ∃ μ : M, μ ∈ₘ (κ_seq ⬝ₘ i) ∧ ∀ j : M, j ∈ₘ i → (κ_seq ⬝ₘ j) ⊆ₘ μ := by
      rcases omegaM_eq_zero_or_succ hi with rfl | ⟨i', hi', rfl⟩
      · exact ⟨emptyM M, hκi.1.1.2 _ mem_omegaM_zero, fun _ h => (notMem_emptyM _ h).elim⟩
      · refine ⟨κ_seq ⬝ₘ i', hκ.1.2 i' (succOrdM i') hi' (mem_omegaM_succ hi') (mem_succOrdM.mpr (Or.inl rfl)), fun j hj => ?_⟩
        rcases mem_succOrdM.mp hj with rfl | hji'
        · exact subM_refl _
        · exact (hκ.2 i' hi').1.1.1.1.1.1 _ (hκ.1.2 j i' (omegaM_isOrdinal.1 _ hi' j hji') hi' hji')
    obtain ⟨μ, hμ_lt, hμ_bd⟩ := hex_bound
    let Box := powersetM ((μ ×ₘ μ) ×ₘ μ)
    have hp_sub : (levySlicePoset hκ hi_sub).P ⊆ₘ powersetM (i ×ₘ Box) := fun p hp => by
      have hpc := (mem_levySlicePoset_iff hκ hi_sub).mp hp
      rw [mem_powersetM]; intro z hz
      rcases mem_prodM.mp (hpc.1.1 z hz) with ⟨j, hj, c, _, rfl⟩
      have hcj := (appM_eq_of_mem hpc.1 hz) ▸ hpc.2 j hj
      refine mem_prodM.mpr ⟨j, hj, c, mem_powersetM.mpr fun w hw => ?_, rfl⟩
      rcases mem_prodM.mp (hcj.1.1 w hw) with ⟨a, ha, b, hb, rfl⟩
      rcases mem_prodM.mp (hcj.2.1 a ha) with ⟨α, hα, ξ, hξ, rfl⟩
      have hξκ : ξ ∈ₘ (κ_seq ⬝ₘ j) := (hκ.2 j (hi_sub j hj)).1.1.1.1.1.1 _ (levyLam_lt_kappa hκ (hi_sub j hj)) _ hξ
      exact mem_prodM.mpr ⟨opairM α ξ, mem_prodM.mpr ⟨α, hμ_bd j hj α hα, ξ, hμ_bd j hj ξ hξκ, rfl⟩, b, hμ_bd j hj b hb, rfl⟩
    have hBox_lt : CardLtM Box (κ_seq ⬝ₘ i) :=
      cardLtM_powerset_inacc hκi
        (cardLtM_prod hκi.1.1 hκi.2.1
          (cardLtM_prod hκi.1.1 hκi.2.1 (cardLtM_of_mem_cardinal hκi.1.1 hμ_lt) (cardLtM_of_mem_cardinal hκi.1.1 hμ_lt))
          (cardLtM_of_mem_cardinal hκi.1.1 hμ_lt))
    exact (cardLtM_of_le_cardLtM hκi.1.1 (cardLeM_of_subM hp_sub)
      (cardLtM_powerset_inacc hκi (cardLtM_prod hκi.1.1 hκi.2.1 (cardLtM_of_mem_cardinal hκi.1.1 (hκi.1.1.2 i hi)) hBox_lt))).1
  -- Factor 2 injects into `Col(λ_i, <κ_i)` via `p ↦ p ⬝ₘ i`, which has size `≤ κ_i`!
  have h2_le : CardLeM (levySlicePoset hκ hsing_sub).P (κ_seq ⬝ₘ i) := by
    have hlam := levyLam_isRegular hκ hi
    have hinj : CardLeM (levySlicePoset hκ hsing_sub).P (levyColPoset (μ := κ_seq ⬝ₘ i) hlam.1).P := by
      refine ⟨mkFuncM _ (DefFn2.fix_right defFn2_appM i),
        isFuncM_mkFuncM _ fun p hp => (mem_levyColPoset_iff hlam.1).mpr (((mem_levySlicePoset_iff hκ hsing_sub).mp hp).2 i (mem_singM.mpr rfl)),
        fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
      rw [appM_mkFuncM _ (fun p hp => (mem_levyColPoset_iff hlam.1).mpr (((mem_levySlicePoset_iff hκ hsing_sub).mp hp).2 i (mem_singM.mpr rfl))) hp₁,
          appM_mkFuncM _ (fun p hp => (mem_levyColPoset_iff hlam.1).mpr (((mem_levySlicePoset_iff hκ hsing_sub).mp hp).2 i (mem_singM.mpr rfl))) hp₂] at heq
      exact func_extM ((mem_levySlicePoset_iff hκ hsing_sub).mp hp₁).1 ((mem_levySlicePoset_iff hκ hsing_sub).mp hp₂).1
        fun j hj => (mem_singM.mp hj).symm ▸ heq
    exact cardLeM_trans hinj (levyCol_cardLe_self hlam.1 hκi (levyLam_lt_kappa hκ hi))
  -- Product of two `≤ κ_i` sets has size `≤ κ_i × κ_i ≃ κ_i`!
  have hprod_le : CardLeM ((levySlicePoset hκ hi_sub).P ×ₘ (levySlicePoset hκ hsing_sub).P) (κ_seq ⬝ₘ i) := by
    obtain ⟨f₁, hf₁⟩ := h1_le
    obtain ⟨f₂, hf₂⟩ := h2_le
    let Φ : M → M := fun z => opairM (f₁ ⬝ₘ fstM z) (f₂ ⬝ₘ sndM z)
    have hΦ_def : DefFn1 M Φ :=
      defFn1_comp_pair (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM f₁))
        (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM f₂)) defFn2_opairM
    have hΦ_val : ∀ z : M, z ∈ₘ ((levySlicePoset hκ hi_sub).P ×ₘ (levySlicePoset hκ hsing_sub).P) →
        Φ z ∈ₘ ((κ_seq ⬝ₘ i) ×ₘ (κ_seq ⬝ₘ i)) := fun z hz => by
      rcases mem_prodM.mp hz with ⟨a, ha, b, hb, rfl⟩
      dsimp only [Φ]; rw [fstM_opairM, sndM_opairM]
      exact mem_prodM.mpr ⟨f₁ ⬝ₘ a, appM_mem hf₁.1 ha, f₂ ⬝ₘ b, appM_mem hf₂.1 hb, rfl⟩
    refine cardLeM_trans ⟨mkFuncM _ hΦ_def, isFuncM_mkFuncM hΦ_def hΦ_val, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩
      (cardLeM_of_cardEqM (hessenberg_mul (κ_seq ⬝ₘ i) hκi.1.1))
    rw [appM_mkFuncM hΦ_def hΦ_val hz₁, appM_mkFuncM hΦ_def hΦ_val hz₂] at heq
    rcases mem_prodM.mp hz₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_prodM.mp hz₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    dsimp only [Φ] at heq; rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at heq
    obtain ⟨h1, h2⟩ := opairM_inj heq
    rw [hf₁.2 a₁ ha₁ a₂ ha₂ h1, hf₂.2 b₁ hb₁ b₂ hb₂ h2]
  exact cardLeM_trans (cardLeM_of_cardEqM ⟨iso_split.e, iso_split.isBij⟩) hprod_le

/-- Gluing a head condition `u ∈ levyHeadPoset hκ hi` and a tail condition `w ∈ levyTailPoset hκ hi`
gives a valid condition `u ∪ₘ w ∈ levyProdPoset hκ`. -/
lemma levyHead_union_tail_mem {κ_seq i u w : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M)
    (hu : u ∈ₘ (levyHeadPoset hκ hi).P) (hw : w ∈ₘ (levyTailPoset hκ hi).P) :
    (u ∪ₘ w) ∈ₘ (levyProdPoset hκ).P ∧
      restrictM (u ∪ₘ w) (succOrdM i) = u ∧
      restrictM (u ∪ₘ w) (omegaM M \ₘ succOrdM i) = w := by
  have huc := (mem_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi))).mp hu
  have hwc := (mem_levySlicePoset_iff hκ (fun _ hj => (mem_sdiffM.mp hj).1)).mp hw
  have hfn : IsFuncM (u ∪ₘ w) (omegaM M) (levyAmbientM κ_seq) := by
    refine ⟨fun z hz => (mem_unionM.mp hz).elim
      (fun h => by rcases mem_prodM.mp (huc.1.1 z h) with ⟨j, hj, c, hc, rfl⟩; exact mem_prodM.mpr ⟨j, omegaM_isOrdinal.1 _ (mem_omegaM_succ hi) j hj, c, hc, rfl⟩)
      (fun h => by rcases mem_prodM.mp (hwc.1.1 z h) with ⟨j, hj, c, hc, rfl⟩; exact mem_prodM.mpr ⟨j, (mem_sdiffM.mp hj).1, c, hc, rfl⟩),
      fun j hj => ?_⟩
    by_cases hjs : j ∈ₘ succOrdM i
    · obtain ⟨c, hc, hmem, huniq⟩ := huc.1.2 j hjs
      refine ⟨c, hc, mem_unionM.mpr (Or.inl hmem), fun c' hc' => (mem_unionM.mp hc').elim (huniq c') fun h => ?_⟩
      rcases mem_prodM.mp (hwc.1.1 _ h) with ⟨j', hj', _, _, heq⟩
      exact ((mem_sdiffM.mp ((opairM_inj heq).1 ▸ hj')).2 hjs).elim
    · have hjtail : j ∈ₘ (omegaM M \ₘ succOrdM i) := mem_sdiffM.mpr ⟨hj, hjs⟩
      obtain ⟨c, hc, hmem, huniq⟩ := hwc.1.2 j hjtail
      refine ⟨c, hc, mem_unionM.mpr (Or.inr hmem), fun c' hc' => (mem_unionM.mp hc').elim (fun h => ?_) (huniq c')⟩
      rcases mem_prodM.mp (huc.1.1 _ h) with ⟨j', hj', _, _, heq⟩
      exact (hjs ((opairM_inj heq).1 ▸ hj')).elim
  have hmem : (u ∪ₘ w) ∈ₘ (levyProdPoset hκ).P := by
    change (u ∪ₘ w) ∈ₘ (levySlicePoset hκ (subM_refl (omegaM M))).P
    rw [mem_levySlicePoset_iff hκ (subM_refl _)]
    refine ⟨hfn, fun j hj => ?_⟩
    by_cases hjs : j ∈ₘ succOrdM i
    · have heq : ((u ∪ₘ w) ⬝ₘ j) = (u ⬝ₘ j) := appM_eq_of_mem hfn (mem_unionM.mpr (Or.inl (opairM_appM_mem huc.1 hjs)))
      rw [heq]; exact huc.2 j hjs
    · have hjtail : j ∈ₘ (omegaM M \ₘ succOrdM i) := mem_sdiffM.mpr ⟨hj, hjs⟩
      have heq : ((u ∪ₘ w) ⬝ₘ j) = (w ⬝ₘ j) := appM_eq_of_mem hfn (mem_unionM.mpr (Or.inr (opairM_appM_mem hwc.1 hjtail)))
      rw [heq]; exact hwc.2 j hjtail
  refine ⟨hmem,
    func_extM (isFuncM_restrict hfn (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi))) huc.1 fun j hj => by
      rw [appM_restrict hfn (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi)) hj]
      exact appM_eq_of_mem hfn (mem_unionM.mpr (Or.inl (opairM_appM_mem huc.1 hj))),
    func_extM (isFuncM_restrict hfn (fun _ hj => (mem_sdiffM.mp hj).1)) hwc.1 fun j hj => by
      rw [appM_restrict hfn (fun _ hj => (mem_sdiffM.mp hj).1) hj]
      exact appM_eq_of_mem hfn (mem_unionM.mpr (Or.inr (opairM_appM_mem hwc.1 hj)))⟩

lemma levyProd_eq_head_union_tail {κ_seq i p : M} (hκ : IsInaccSeqM κ_seq) (hi : i ∈ₘ omegaM M)
    (hp : p ∈ₘ (levyProdPoset hκ).P) :
    restrictM p (succOrdM i) ∈ₘ (levyHeadPoset hκ hi).P ∧
    restrictM p (omegaM M \ₘ succOrdM i) ∈ₘ (levyTailPoset hκ hi).P ∧
    (restrictM p (succOrdM i) ∪ₘ restrictM p (omegaM M \ₘ succOrdM i)) = p := by
  have hpc := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hp
  have hu : restrictM p (succOrdM i) ∈ₘ (levyHeadPoset hκ hi).P := by
    dsimp only [levyHeadPoset]; rw [mem_levySlicePoset_iff hκ]
    refine ⟨isFuncM_restrict hpc.1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi)), fun j hj => ?_⟩
    rw [appM_restrict hpc.1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi)) hj]
    exact hpc.2 j (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi) j hj)
  have hw : restrictM p (omegaM M \ₘ succOrdM i) ∈ₘ (levyTailPoset hκ hi).P := by
    refine (mem_levySlicePoset_iff hκ (fun _ hj => (mem_sdiffM.mp hj).1)).mpr ?_
    refine ⟨isFuncM_restrict hpc.1 (fun _ hj => (mem_sdiffM.mp hj).1), fun j hj => ?_⟩
    rw [appM_restrict hpc.1 (fun _ hj => (mem_sdiffM.mp hj).1) hj]
    exact hpc.2 j (mem_sdiffM.mp hj).1
  refine ⟨hu, hw, func_extM ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (levyHead_union_tail_mem hκ hi hu hw).1).1 hpc.1 fun j hj => ?_⟩
  have hmem := levyHead_union_tail_mem hκ hi hu hw
  by_cases hjs : j ∈ₘ succOrdM i
  · have h1 := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hmem.1).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi)) hjs
    rw [hmem.2.1] at h1
    rw [← h1, appM_restrict hpc.1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hi)) hjs]
  · have hjt : j ∈ₘ (omegaM M \ₘ succOrdM i) := mem_sdiffM.mpr ⟨hj, hjs⟩
    have h1 := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hmem.1).1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
    rw [hmem.2.2] at h1
    rw [← h1, appM_restrict hpc.1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt]

/-- **One-Stage Tail Absorption**: for a fixed `m ∈ₘ ωₘ` and `q ∈ levyProdPoset hκ` (`q ≤ p₀`),
we can strengthen ONLY the tail `q ↾ (ωₘ \ₘ succOrdM m)` to `w0` so that `q' := (q ↾ succOrdM m) ∪ₘ w0`
satisfies: for EVERY `t ∈ₘ finSubM (κ_seq ⬝ₘ m)`, EVERY `u ≤ q ↾ succOrdM m` in `levyHeadPoset hκ m`,
if SOME tail `w' ≤ w0` and `c ∈ₘ natToM M 2` force `fdot(checkM t) = checkM c` with `u`, then
`u ∪ₘ w0` ALREADY forces `fdot(checkM t) = checkM c`! -/
lemma levyProd_absorb_tail_stage [Countable M] {κ_seq : M} (hκ : IsInaccSeqM κ_seq)
    {p₀ q fdot : M} (hfdot : IsPName (levyProdPoset hκ) fdot)
    (hp₀ : Forces (levyProdPoset hκ) p₀ funcFormula
      ![fdot, checkM (levyProdPoset hκ) (finSubM (sUnionM (ranM κ_seq))),
              checkM (levyProdPoset hκ) (natToM M 2)])
    (hqp₀ : ple (levyProdPoset hκ) q p₀) {m : M} (hm : m ∈ₘ omegaM M) :
    ∃ w0 : M, w0 ∈ₘ (levyTailPoset hκ hm).P ∧
      ple (levyTailPoset hκ hm) w0 (restrictM q (omegaM M \ₘ succOrdM m)) ∧
      ∀ t u c w' : M, t ∈ₘ finSubM (κ_seq ⬝ₘ m) → u ∈ₘ (levyHeadPoset hκ hm).P →
        ple (levyHeadPoset hκ hm) u (restrictM q (succOrdM m)) →
        c ∈ₘ natToM M 2 → w' ∈ₘ (levyTailPoset hκ hm).P →
        ple (levyTailPoset hκ hm) w' w0 →
        Forces (levyProdPoset hκ) (u ∪ₘ w') appCheckFormula
          ![fdot, checkM (levyProdPoset hκ) t, checkM (levyProdPoset hκ) c] →
        Forces (levyProdPoset hκ) (u ∪ₘ w0) appCheckFormula
          ![fdot, checkM (levyProdPoset hκ) t, checkM (levyProdPoset hκ) c] := by
  let ℙ := levyProdPoset hκ
  let ℙH := levyHeadPoset hκ hm
  let ℙT := levyTailPoset hκ hm
  have hκm := (hκ.2 m hm).1
  have hq : q ∈ₘ ℙ.P := ple_mem_left ℙ hqp₀
  obtain ⟨hqH, hqT, hq_eq⟩ := levyProd_eq_head_union_tail hκ hm hq
  -- Enumerate `Pairs := finSubM (κ_seq ⬝ₘ m) ×ₘ ℙH.P` by `θ := cardM Pairs ∈ₘ succCardM (κ_seq ⬝ₘ m)`!
  let Pairs := finSubM (κ_seq ⬝ₘ m) ×ₘ ℙH.P
  have hPairs_le : CardLeM Pairs (κ_seq ⬝ₘ m) := by
    have h1 : CardLeM (finSubM (κ_seq ⬝ₘ m)) (κ_seq ⬝ₘ m) := cardLeM_finSubM hκm.1.1 (cardLeM_refl _)
    have h2 : CardLeM ℙH.P (κ_seq ⬝ₘ m) := levyHead_cardLe_kappa_i hκ hm
    obtain ⟨f₁, hf₁⟩ := h1
    obtain ⟨f₂, hf₂⟩ := h2
    let Φ : M → M := fun z => opairM (f₁ ⬝ₘ fstM z) (f₂ ⬝ₘ sndM z)
    have hΦ_def : DefFn1 M Φ :=
      defFn1_comp_pair (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM f₁))
        (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM f₂)) defFn2_opairM
    have hΦ_val : ∀ z : M, z ∈ₘ Pairs → Φ z ∈ₘ ((κ_seq ⬝ₘ m) ×ₘ (κ_seq ⬝ₘ m)) := fun z hz => by
      rcases mem_prodM.mp hz with ⟨a, ha, b, hb, rfl⟩
      dsimp only [Φ]; rw [fstM_opairM, sndM_opairM]
      exact mem_prodM.mpr ⟨f₁ ⬝ₘ a, appM_mem hf₁.1 ha, f₂ ⬝ₘ b, appM_mem hf₂.1 hb, rfl⟩
    refine cardLeM_trans ⟨mkFuncM Pairs hΦ_def, isFuncM_mkFuncM hΦ_def hΦ_val, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩
      (cardLeM_of_cardEqM (hessenberg_mul (κ_seq ⬝ₘ m) hκm.1.1))
    rw [appM_mkFuncM hΦ_def hΦ_val hz₁, appM_mkFuncM hΦ_def hΦ_val hz₂] at heq
    rcases mem_prodM.mp hz₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_prodM.mp hz₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    dsimp only [Φ] at heq; rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at heq
    obtain ⟨h1', h2'⟩ := opairM_inj heq
    rw [hf₁.2 a₁ ha₁ a₂ ha₂ h1', hf₂.2 b₁ hb₁ b₂ hb₂ h2']
  let θ := cardM Pairs
  have hθ_lt : θ ∈ₘ succCardM (κ_seq ⬝ₘ m) := by
    have hsc := succCardM_spec hκm.1.1.1
    have hle : θ ⊆ₘ (κ_seq ⬝ₘ m) := by rw [← cardM_eq_self hκm.1.1.1]; exact cardM_le_iff.mpr hPairs_le
    rcases (ord_sub_iff (cardM_isCardinal Pairs).1 hκm.1.1.1.1).mp hle with hlt | heq
    · exact hsc.1.1.1 _ hsc.2.2.1 _ hlt
    · dsimp only [θ]; rw [heq]; exact hsc.2.2.1
  obtain ⟨enum, henum⟩ := cardM_cardEq Pairs
  -- Choice function `ch` on nonempty subsets of `ℙT.P`:
  let fam := powersetM ℙT.P \ₘ singM (emptyM M)
  have hfam_ne : ∀ B : M, B ∈ₘ fam → ∃ w : M, w ∈ₘ B := fun B hB => by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hB).2 (mem_singM.mpr (eq_emptyM_iff.mpr hno))
  obtain ⟨ch, _, hch_mem⟩ := choiceM hfam_ne
  -- Transfinite recursion on `succOrdM θ` building a decreasing chain `seq` in `ℙT` starting at `q_T`:
  -- Wait: for `prev` = `restrictM seq β` (`β ∈ₘ succOrdM θ`):
  -- 1. First take a lower bound `w_cur` of `ranM prev` below `q_T` (if `prev = ∅ₘ`, `w_cur = q_T`; else `ch ⬝ₘ {w ∈ ℙT.P | w ≤ q_T ∧ ∀ α ∈ domM prev, w ≤ prev ⬝ₘ α}`).
  -- 2. If `domM prev = β ∈ₘ θ`: let `(t, u) := enum ⬝ₘ β`; look at `DecW(β, w_cur) := {w' ∈ ℙT.P | w' ≤ w_cur ∧ ∃ c ∈ 2, (u ∪ₘ w') ⊩ fdot(t) = c}`.
  --    If `DecW` is nonempty, return `ch ⬝ₘ DecW`, else return `w_cur`!
  -- 3. If `domM prev = θ`: return `w_cur`!
  have hfor_app : Def3 M (fun r t c => Forces ℙ r appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c]) :=
    def3_forces_appCheck ℙ fdot
  have hdecPred_def : Def3 M (fun β w w' =>
      ple ℙT w' w ∧ ∃ c : M, c ∈ₘ natToM M 2 ∧
        Forces ℙ (sndM (enum ⬝ₘ β) ∪ₘ w') appCheckFormula ![fdot, checkM ℙ (fstM (enum ⬝ₘ β)), checkM ℙ c]) := by
    have h5 : Definable M (fun xs : Fin 5 → M =>
        ((fstM (enum ⬝ₘ xs 0) = xs 3 ∧ (sndM (enum ⬝ₘ xs 0) ∪ₘ xs 2) = xs 4) ∧
          ∃ c : M, c ∈ₘ natToM M 2 ∧ Forces ℙ (xs 4) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ c])) := by
      have h6 : Definable M (fun xs : Fin 6 → M =>
          xs 5 ∈ₘ natToM M 2 ∧ Forces ℙ (xs 4) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)]) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5]) (Def1.mem_const (natToM M 2)))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 3, 5]) hfor_app))
      have hu : Definable M (fun xs : Fin 5 → M => (sndM (enum ⬝ₘ xs 0) ∪ₘ xs 2) = xs 4) := by
        have h6' : Definable M (fun xs : Fin 6 → M => sndM (enum ⬝ₘ xs 0) = xs 5 ∧ (xs 5 ∪ₘ xs 2) = xs 4) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := ![0, 5]) (DefFn1.comp (DefFn2.fix_left defFn2_appM enum) defFn1_sndM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 2, 4]) defFn2_unionM))
        exact (Definable.ex h6').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![0, 3]) (DefFn1.comp (DefFn2.fix_left defFn2_appM enum) defFn1_fstM))).and hu).and
        ((Definable.ex h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h3 : Def3 M (fun β _ w' => ∃ c : M, c ∈ₘ natToM M 2 ∧
        Forces ℙ (sndM (enum ⬝ₘ β) ∪ₘ w') appCheckFormula ![fdot, checkM ℙ (fstM (enum ⬝ₘ β)), checkM ℙ c]) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1]) (def2_ple ℙT))).and h3
  let lbSet : M → M := fun prev =>
    sepM ℙT.P ((Def1.of_def2_right (restrictM q (omegaM M \ₘ succOrdM m)) (def2_ple ℙT)).and
      (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const (ranM prev))).imp (def2_ple ℙT))))
  have hlbSet_def : DefFn1 M lbSet := by
    have h3 : Def3 M (fun prev S w => w ∈ₘ S ↔ w ∈ₘ ℙT.P ∧
        ple ℙT w (restrictM q (omegaM M \ₘ succOrdM m)) ∧ ∀ v : M, v ∈ₘ ranM prev → ple ℙT w v) := by
      have hall : Def3 M (fun prev _ w => ∀ v : M, v ∈ₘ ranM prev → ple ℙT w v) := by
        have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ ranM (xs 0) → ple ℙT (xs 2) (xs 3)) := by
          have h5 : Definable M (fun xs : Fin 5 → M => ranM (xs 0) = xs 4 ∧ xs 3 ∈ₘ xs 4) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) defFn1_ranM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
          exact ((Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl).imp
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) (def2_ple ℙT)))
        exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Def3.of_def2_12 Def2.mem.swap).iff
        ((Def3.of_def1_2 (Def1.mem_const ℙT.P)).and
          ((Def3.of_def1_2 (Def1.of_def2_right (restrictM q (omegaM M \ₘ succOrdM m)) (def2_ple ℙT))).and hall))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun prev S =>
      ⟨fun h => extM fun w => (mem_sepM _).trans (h w).symm, fun h w => by rw [← h]; exact mem_sepM _⟩
  let wCur : M → M := fun prev => ch ⬝ₘ lbSet prev
  have hwCur_def : DefFn1 M wCur := DefFn1.comp hlbSet_def (DefFn2.fix_left defFn2_appM ch)
  let decSet : M → M := fun prev =>
    sepM ℙT.P (def1_of_def3_01 (domM prev) (wCur prev) hdecPred_def)
  have hdecSet_def : DefFn1 M decSet := by
    have h3 : Def3 M (fun prev S w' => w' ∈ₘ S ↔ w' ∈ₘ ℙT.P ∧
        ple ℙT w' (wCur prev) ∧ ∃ c : M, c ∈ₘ natToM M 2 ∧
          Forces ℙ (sndM (enum ⬝ₘ domM prev) ∪ₘ w') appCheckFormula ![fdot, checkM ℙ (fstM (enum ⬝ₘ domM prev)), checkM ℙ c]) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          (domM (xs 0) = xs 3 ∧ wCur (xs 0) = xs 4) ∧
            (ple ℙT (xs 2) (xs 4) ∧ ∃ c : M, c ∈ₘ natToM M 2 ∧
              Forces ℙ (sndM (enum ⬝ₘ xs 3) ∪ₘ xs 2) appCheckFormula ![fdot, checkM ℙ (fstM (enum ⬝ₘ xs 3)), checkM ℙ c])) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) defFn1_domM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) hwCur_def))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 2]) hdecPred_def))
      have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hr := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const ℙT.P)).and hr)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun prev S =>
      ⟨fun h => extM fun w' => (mem_sepM _).trans (h w').symm, fun h w' => by rw [← h]; exact mem_sepM _⟩
  let Gstep : M → M := fun prev =>
    open Classical in
    if domM prev ∈ₘ θ ∧ decSet prev ≠ emptyM M then ch ⬝ₘ decSet prev else wCur prev
  have hG_def : DefFn1 M Gstep := by
    have hcond : Def1 M (fun prev => domM prev ∈ₘ θ ∧ decSet prev ≠ emptyM M) :=
      (Def1.comp_fn defFn1_domM (Def1.mem_const θ)).and (Def1.comp_fn hdecSet_def (Def1.eq_const (emptyM M))).not
    have hbr : DefFn1 M (fun prev => ch ⬝ₘ decSet prev) := DefFn1.comp hdecSet_def (DefFn2.fix_left defFn2_appM ch)
    refine (((Def2.of_def1_left hcond).and hbr).or ((Def2.of_def1_left hcond.not).and hwCur_def)).iff_of_equiv fun prev v => ?_
    dsimp only [Gstep]; split_ifs with h
    · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) And.right, fun e => Or.inr ⟨h, e⟩⟩
  have hθ_ord : IsOrdinalM θ := (cardM_isCardinal Pairs).1
  obtain ⟨seq, _, hseq_fn, hseq_rec⟩ := transfinite_rec hG_def (succOrdM θ) (isOrdinalM_succ hθ_ord)
  -- Verify `seq` is a decreasing chain in `ℙT` below `q_T`!
  have hseq_chain : ∀ β : M, β ∈ₘ succOrdM θ →
      (seq ⬝ₘ β) ∈ₘ ℙT.P ∧ ple ℙT (seq ⬝ₘ β) (restrictM q (omegaM M \ₘ succOrdM m)) ∧
      ∀ α : M, α ∈ₘ β → ple ℙT (seq ⬝ₘ β) (seq ⬝ₘ α) := by
    have hP : Def1 M (fun β => β ∈ₘ succOrdM θ →
        (seq ⬝ₘ β) ∈ₘ ℙT.P ∧ ple ℙT (seq ⬝ₘ β) (restrictM q (omegaM M \ₘ succOrdM m)) ∧
        ∀ α : M, α ∈ₘ β → ple ℙT (seq ⬝ₘ β) (seq ⬝ₘ α)) := by
      have h1 : Def1 M (fun β => (seq ⬝ₘ β) ∈ₘ ℙT.P) := Def1.comp_fn (DefFn2.fix_left defFn2_appM seq) (Def1.mem_const ℙT.P)
      have h2 : Def1 M (fun β => ple ℙT (seq ⬝ₘ β) (restrictM q (omegaM M \ₘ succOrdM m))) :=
        Def1.comp_fn (DefFn2.fix_left defFn2_appM seq) (Def1.of_def2_right (restrictM q (omegaM M \ₘ succOrdM m)) (def2_ple ℙT))
      have h3 : Def1 M (fun β => ∀ α : M, α ∈ₘ β → ple ℙT (seq ⬝ₘ β) (seq ⬝ₘ α)) := by
        have h4 : Definable M (fun xs : Fin 4 → M => ((seq ⬝ₘ xs 0) = xs 2 ∧ (seq ⬝ₘ xs 1) = xs 3) ∧ ple ℙT (xs 2) (xs 3)) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) (DefFn2.fix_left defFn2_appM seq))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) (DefFn2.fix_left defFn2_appM seq)))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) (def2_ple ℙT)))
        have h3' := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact Def1.all_of_def2 (Def2.mem.swap.imp ((Definable.ex h3').iff_of_equiv fun xs => by simp [Fin.snoc]))
      exact (Def1.mem_const (succOrdM θ)).imp (h1.and (h2.and h3))
    intro β hβ
    refine ord_ind hP (fun γ hγ ih hγsθ => ?_) β (isOrdinalM_mem (isOrdinalM_succ hθ_ord) hβ) hβ
    have hγ_sub : γ ⊆ₘ succOrdM θ := (isOrdinalM_succ hθ_ord).1 γ hγsθ
    have hγ_lt_sc : γ ∈ₘ succCardM (κ_seq ⬝ₘ m) := by
      rcases mem_succOrdM.mp hγsθ with rfl | hγθ
      · exact hθ_lt
      · exact (succCardM_spec hκm.1.1.1).1.1.1 θ hθ_lt γ hγθ
    -- First show `lbSet (restrictM seq γ)` is nonempty using `levyTail_isKappaISuccClosed`!
    have hlb_mem_fam : lbSet (restrictM seq γ) ∈ₘ fam := by
      rw [mem_sdiffM, mem_powersetM, mem_singM]
      refine ⟨sepM_sub _, fun hemp => ?_⟩
      -- If `γ = ∅ₘ`, `q_T ∈ lbSet`; else `levyTail_isKappaISuccClosed` gives a lower bound of `restrictM seq γ`!
      by_cases hγ0 : γ = emptyM M
      · have hq_in : restrictM q (omegaM M \ₘ succOrdM m) ∈ₘ lbSet (restrictM seq γ) := by
          rw [mem_sepM]; refine ⟨hqT, ple_refl ℙT hqT, fun v hv => ?_⟩
          rcases mem_ranM.mp hv with ⟨a, ha⟩
          rcases mem_restrictM.mp ha with ⟨_, a', ha', _, _⟩
          rw [hγ0] at ha'; exact (notMem_emptyM _ ha').elim
        rw [hemp] at hq_in; exact notMem_emptyM _ hq_in
      · have h0γ : emptyM M ∈ₘ γ := by
          rcases ord_trichotomy isOrdinalM_empty hγ with h | h | h
          · exact h
          · exact (hγ0 h.symm).elim
          · exact (notMem_emptyM _ h).elim
        have hres_fn : IsFuncM (restrictM seq γ) γ ℙT.P := by
          have h0 := isFuncM_restrict hseq_fn hγ_sub
          refine ⟨fun z hz => ?_, fun α hα => ?_⟩
          · rcases mem_restrictM.mp hz with ⟨hzs, α, hαγ, v, rfl⟩
            have hv := appM_eq_of_mem hseq_fn hzs
            exact mem_prodM.mpr ⟨α, hαγ, v, hv ▸ (ih α hαγ (hγ_sub α hαγ)).1, rfl⟩
          · obtain ⟨v, _, hmem, huniq⟩ := h0.2 α hα
            have hv := (appM_restrict hseq_fn hγ_sub hα).symm.trans (appM_eq_of_mem h0 hmem)
            exact ⟨v, hv ▸ (ih α hα (hγ_sub α hα)).1, hmem, huniq⟩
        have hres_dec : ∀ α₁ α₂ : M, α₁ ∈ₘ γ → α₂ ∈ₘ γ → α₁ ∈ₘ α₂ →
            ple ℙT (restrictM seq γ ⬝ₘ α₂) (restrictM seq γ ⬝ₘ α₁) := fun α₁ α₂ h1 h2 h12 => by
          rw [appM_restrict hseq_fn hγ_sub h1, appM_restrict hseq_fn hγ_sub h2]
          exact (ih α₂ h2 (hγ_sub α₂ h2)).2.2 α₁ h12
        obtain ⟨w, hw_mem, hw_bd⟩ := (levyTail_isKappaISuccClosed hκ hm).2 γ (restrictM seq γ) hγ hγ_lt_sc hres_fn hres_dec
        have hw_le_qT : ple ℙT w (restrictM q (omegaM M \ₘ succOrdM m)) := by
          have h1 := hw_bd (emptyM M) h0γ
          rw [appM_restrict hseq_fn hγ_sub h0γ] at h1
          exact ple_trans ℙT h1 (ih (emptyM M) h0γ (hγ_sub _ h0γ)).2.1
        have hw_in : w ∈ₘ lbSet (restrictM seq γ) := by
          rw [mem_sepM]; refine ⟨hw_mem, hw_le_qT, fun v hv => ?_⟩
          rcases mem_ranM.mp hv with ⟨α, hα⟩
          rcases mem_restrictM.mp hα with ⟨hαs, α', hα'γ, v', heq⟩
          obtain ⟨rfl, rfl⟩ := opairM_inj heq
          have hv_eq : (restrictM seq γ ⬝ₘ α) = v := appM_eq_of_mem hres_fn hα
          exact hv_eq ▸ hw_bd α hα'γ
        rw [hemp] at hw_in; exact notMem_emptyM _ hw_in
    have hwCur_spec := (mem_sepM _).mp (hch_mem _ hlb_mem_fam)
    have hwCur_all : ∀ α : M, α ∈ₘ γ → ple ℙT (wCur (restrictM seq γ)) (seq ⬝ₘ α) := fun α hα =>
      hwCur_spec.2.2 (seq ⬝ₘ α) (mem_ranM.mpr ⟨α, mem_restrictM.mpr ⟨opairM_appM_mem hseq_fn (hγ_sub α hα), α, hα, seq ⬝ₘ α, rfl⟩⟩)
    rw [hseq_rec γ hγsθ]; dsimp only [Gstep]
    split_ifs with hcond
    · have hdec_fam : decSet (restrictM seq γ) ∈ₘ fam :=
        mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => hcond.2 (mem_singM.mp h)⟩
      have hds := (mem_sepM _).mp (hch_mem _ hdec_fam)
      exact ⟨hds.1, ple_trans ℙT hds.2.1 hwCur_spec.2.1, fun α hα => ple_trans ℙT hds.2.1 (hwCur_all α hα)⟩
    · exact ⟨hwCur_spec.1, hwCur_spec.2.1, hwCur_all⟩
  -- Take `w0 := seq ⬝ₘ θ`!
  have hθ_in : θ ∈ₘ succOrdM θ := mem_succOrdM.mpr (Or.inl rfl)
  obtain ⟨hw0_mem, hw0_le_qT, hw0_le_all⟩ := hseq_chain θ hθ_in
  refine ⟨seq ⬝ₘ θ, hw0_mem, hw0_le_qT, fun t u c w' ht hu hu_le hc hw' hw'_le hfor => ?_⟩
  obtain ⟨β, hβθ, hβeq⟩ := henum.2 (opairM t u) (mem_prodM.mpr ⟨t, ht, u, hu, rfl⟩)
  have hβsθ : β ∈ₘ succOrdM θ := mem_succOrdM.mpr (Or.inr hβθ)
  have hdom_prev : domM (restrictM seq β) = β := extM fun α => by
    rw [mem_domM]; constructor
    · rintro ⟨v, hv⟩; rcases mem_restrictM.mp hv with ⟨_, α', hα', _, heq⟩; exact (opairM_inj heq).1 ▸ hα'
    · intro hαβ
      exact ⟨seq ⬝ₘ α, mem_restrictM.mpr ⟨opairM_appM_mem hseq_fn (mem_succOrdM.mpr (Or.inr (hθ_ord.1 β hβθ α hαβ))), α, hαβ, seq ⬝ₘ α, rfl⟩⟩
  -- Show `decSet (restrictM seq β)` is nonempty (witnessed by `w'`, since `w' ≤ seq ⬝ₘ θ ≤ wCur (restrictM seq β)`!)
  have hw0_le_wCur : ple ℙT (seq ⬝ₘ θ) (seq ⬝ₘ β) := hw0_le_all β hβθ
  -- Wait: `w' ≤ seq ⬝ₘ θ`, and `wCur (restrictM seq β)` is ≥ `seq ⬝ₘ β`! Actually we need `w' ≤ wCur (restrictM seq β)`!
  -- Check: `seq ⬝ₘ β` is EITHER `ch ⬝ₘ decSet` (≤ `wCur`) OR `wCur`, so `seq ⬝ₘ β ≤ wCur (restrictM seq β)` ALWAYS!
  have hseqβ_le_wCur : ple ℙT (seq ⬝ₘ β) (wCur (restrictM seq β)) := by
    rw [hseq_rec β hβsθ]; dsimp only [Gstep]; split_ifs with hcond
    · have hdec_fam : decSet (restrictM seq β) ∈ₘ fam :=
        mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => hcond.2 (mem_singM.mp h)⟩
      exact ((mem_sepM _).mp (hch_mem _ hdec_fam)).2.1
    · exact ple_refl ℙT (by
        have h := (hseq_chain β hβsθ).1
        rw [hseq_rec β hβsθ] at h; dsimp only [Gstep] at h; simp only [hcond, ↓reduceIte] at h; exact h)
  have hw'_le_wCur : ple ℙT w' (wCur (restrictM seq β)) :=
    ple_trans ℙT hw'_le (ple_trans ℙT hw0_le_wCur hseqβ_le_wCur)
  have hdec_ne : decSet (restrictM seq β) ≠ emptyM M := fun hemp => by
    have hw'_in : w' ∈ₘ decSet (restrictM seq β) := by
      rw [mem_sepM, hdom_prev, hβeq, fstM_opairM, sndM_opairM]
      exact ⟨hw', hw'_le_wCur, c, hc, hfor⟩
    rw [hemp] at hw'_in; exact notMem_emptyM _ hw'_in
  -- Therefore `seq ⬝ₘ β = ch ⬝ₘ decSet (restrictM seq β)`, so `∃ c' ∈ 2, (u ∪ₘ seq ⬝ₘ β) ⊩ fdot(t) = c'`!
  have hseqβ_dec : ∃ c' : M, c' ∈ₘ natToM M 2 ∧
      Forces ℙ (u ∪ₘ (seq ⬝ₘ β)) appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c'] := by
    have hcond : domM (restrictM seq β) ∈ₘ θ ∧ decSet (restrictM seq β) ≠ emptyM M := ⟨by rw [hdom_prev]; exact hβθ, hdec_ne⟩
    have hdec_fam : decSet (restrictM seq β) ∈ₘ fam :=
      mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => hdec_ne (mem_singM.mp h)⟩
    have hds := (mem_sepM _).mp (hch_mem _ hdec_fam)
    have hseqβ_eq : (seq ⬝ₘ β) = (ch ⬝ₘ decSet (restrictM seq β)) := by
      rw [hseq_rec β hβsθ]; dsimp only [Gstep]; split_ifs
      rfl
    obtain ⟨c', hc', hfor'⟩ := hds.2.2
    change Forces ℙ (sndM (enum ⬝ₘ domM (restrictM seq β)) ∪ₘ ch ⬝ₘ decSet (restrictM seq β))
      appCheckFormula ![fdot, checkM ℙ (fstM (enum ⬝ₘ domM (restrictM seq β))), checkM ℙ c'] at hfor'
    rw [← hseqβ_eq, hdom_prev, hβeq, fstM_opairM, sndM_opairM] at hfor'
    exact ⟨c', hc', hfor'⟩
  obtain ⟨c', _, hfor_c'⟩ := hseqβ_dec
  -- Since `u ∪ₘ w' ≤ u ∪ₘ seq ⬝ₘ θ ≤ u ∪ₘ seq ⬝ₘ β` AND `u ∪ₘ w' ≤ q ≤ p₀`, `c' = c` by `forces_appCheck_incompat`!
  have hple_glue : ∀ w₁ w₂ : M, w₁ ∈ₘ ℙT.P → w₂ ∈ₘ ℙT.P → ple ℙT w₁ w₂ → ple ℙ (u ∪ₘ w₁) (u ∪ₘ w₂) := by
    intro w₁ w₂ hw₁ hw₂ hle
    have h1 := levyHead_union_tail_mem hκ hm hu hw₁
    have h2 := levyHead_union_tail_mem hκ hm hu hw₂
    refine (ple_levySlicePoset_iff hκ (subM_refl _) h1.1 h2.1).mpr fun j hj => ?_
    have hfn1 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp h1.1).1
    have hfn2 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp h2.1).1
    by_cases hjs : j ∈ₘ succOrdM m
    · have ha1 := appM_restrict hfn1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      have ha2 := appM_restrict hfn2 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      rw [h1.2.1] at ha1; rw [h2.2.1] at ha2; rw [← ha1, ← ha2]; exact subM_refl _
    · have hjt : j ∈ₘ (omegaM M \ₘ succOrdM m) := mem_sdiffM.mpr ⟨hj, hjs⟩
      have ha1 := appM_restrict hfn1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      have ha2 := appM_restrict hfn2 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      rw [h1.2.2] at ha1; rw [h2.2.2] at ha2; rw [← ha1, ← ha2]
      exact (ple_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1) hw₁ hw₂).mp hle j hjt
  have hple_uw0_uβ : ple ℙ (u ∪ₘ (seq ⬝ₘ θ)) (u ∪ₘ (seq ⬝ₘ β)) :=
    hple_glue (seq ⬝ₘ θ) (seq ⬝ₘ β) hw0_mem (hseq_chain β hβsθ).1 hw0_le_wCur
  have hple_uw'_uw0 : ple ℙ (u ∪ₘ w') (u ∪ₘ (seq ⬝ₘ θ)) :=
    hple_glue w' (seq ⬝ₘ θ) hw' hw0_mem hw'_le
  have hple_uw'_q : ple ℙ (u ∪ₘ w') q := by
    have h1 := levyHead_union_tail_mem hκ hm hu hw'
    refine (ple_levySlicePoset_iff hκ (subM_refl _) h1.1 hq).mpr fun j hj => ?_
    have hfn1 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp h1.1).1
    have hfnq := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq).1
    by_cases hjs : j ∈ₘ succOrdM m
    · have ha1 := appM_restrict hfn1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      have haq := appM_restrict hfnq (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      rw [h1.2.1] at ha1; rw [← ha1, ← haq]
      exact (ple_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hu hqH).mp hu_le j hjs
    · have hjt : j ∈ₘ (omegaM M \ₘ succOrdM m) := mem_sdiffM.mpr ⟨hj, hjs⟩
      have ha1 := appM_restrict hfn1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      have haq := appM_restrict hfnq (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      rw [h1.2.2] at ha1; rw [← ha1, ← haq]
      exact (ple_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1) hw' hqT).mp (ple_trans ℙT hw'_le hw0_le_qT) j hjt
  have hfor_w0_c' : Forces ℙ (u ∪ₘ (seq ⬝ₘ θ)) appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c'] :=
    forces_le ℙ hple_uw0_uβ hfor_c'
  have hc_eq : c' = c := by
    by_contra hne
    have hin := forces_appCheck_incompat ℙ hfdot hp₀
      (ple_trans ℙ hple_uw'_q hqp₀) (ple_trans ℙ hple_uw'_q hqp₀)
      (forces_le ℙ hple_uw'_uw0 hfor_w0_c') hfor hne
    exact hin ⟨u ∪ₘ w', (levyHead_union_tail_mem hκ hm hu hw').1, ple_refl ℙ (levyHead_union_tail_mem hκ hm hu hw').1,
      ple_refl ℙ (levyHead_union_tail_mem hκ hm hu hw').1⟩
  rwa [← hc_eq]

/-- **The No-Tail Lemma (Koepke §4)**: inside countable `M ⊨ ZFC` with `hκ : IsInaccSeqM κ_seq`,
every `p ≤ p₀` (where `p₀ ⊩ fdot : finSubM (⋃ ranM κ_seq) → 2`) extends to a condition `q0 ≤ p`
whose bounded head-only decision relations `Dec(m)` at every level `m ∈ₘ ωₘ` are dense,
downward-closed, consistent, and sound! -/
theorem levyProd_no_tail_lemma [Countable M] {κ_seq : M} (hκ : IsInaccSeqM κ_seq)
    {p₀ p fdot : M} (hfdot : IsPName (levyProdPoset hκ) fdot)
    (hp₀ : Forces (levyProdPoset hκ) p₀ funcFormula
      ![fdot, checkM (levyProdPoset hκ) (finSubM (sUnionM (ranM κ_seq))),
              checkM (levyProdPoset hκ) (natToM M 2)])
    (hpp₀ : ple (levyProdPoset hκ) p p₀) :
    ∃ q0 : M, q0 ∈ₘ (levyProdPoset hκ).P ∧ ple (levyProdPoset hκ) q0 p ∧
      (∀ (m : M) (hm : m ∈ₘ omegaM M),
        ∀ t u : M, t ∈ₘ finSubM (κ_seq ⬝ₘ m) → u ∈ₘ (levyHeadPoset hκ hm).P →
          ple (levyHeadPoset hκ hm) u (restrictM q0 (succOrdM m)) →
          ∃ u' c : M, u' ∈ₘ (levyHeadPoset hκ hm).P ∧
            ple (levyHeadPoset hκ hm) u' u ∧ c ∈ₘ natToM M 2 ∧
            Forces (levyProdPoset hκ) (u' ∪ₘ restrictM q0 (omegaM M \ₘ succOrdM m)) appCheckFormula
              ![fdot, checkM (levyProdPoset hκ) t, checkM (levyProdPoset hκ) c]) := by
  let ℙ := levyProdPoset hκ
  -- Build by `omega_rec` a sequence `step : ωₘ → ℙ.P × ωₘ` (just `seq : ωₘ → ℙ.P` with index tracked via pair!)
  -- where `seq ⬝ₘ 0 = p`, and `seq ⬝ₘ (m + 1)` agrees with `seq ⬝ₘ m` on `succOrdM m` and satisfies `levyProd_absorb_tail_stage` at `m`!
  let fam := powersetM ℙ.P \ₘ singM (emptyM M)
  have hfam_ne : ∀ B : M, B ∈ₘ fam → ∃ q : M, q ∈ₘ B := fun B hB => by
    by_contra hno; push Not at hno
    exact (mem_sdiffM.mp hB).2 (mem_singM.mpr (eq_emptyM_iff.mpr hno))
  obtain ⟨ch, _, hch_mem⟩ := choiceM hfam_ne
  have hfor_app : Def3 M (fun r t c => Forces ℙ r appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c]) :=
    def3_forces_appCheck ℙ fdot
  -- Good-extension predicate `GoodNext m q q'` (saying `q' ≤ q`, `q' ↾ succOrdM m = q ↾ succOrdM m`, and `q'` absorbs tail at `m`):
  let GoodNext : M → M → M → Prop := fun m q q' =>
    ple ℙ q' q ∧ restrictM q' (succOrdM m) = restrictM q (succOrdM m) ∧
      ∀ t u c w' : M, t ∈ₘ finSubM (κ_seq ⬝ₘ m) →
        IsLevySliceCond κ_seq (succOrdM m) u →
        (∀ j : M, j ∈ₘ succOrdM m → (q ⬝ₘ j) ⊆ₘ (u ⬝ₘ j)) →
        c ∈ₘ natToM M 2 →
        IsLevySliceCond κ_seq (omegaM M \ₘ succOrdM m) w' →
        (∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM m) → (q' ⬝ₘ j) ⊆ₘ (w' ⬝ₘ j)) →
        Forces ℙ (u ∪ₘ w') appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c] →
        Forces ℙ (u ∪ₘ restrictM q' (omegaM M \ₘ succOrdM m)) appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c]
  have hGoodNext_def : Def3 M GoodNext := by
    -- Helper: `Def2 M (fun I p => IsLevySliceCond κ_seq I p)`
    have hslice2 : Def2 M (fun I p => IsLevySliceCond κ_seq I p) := by
      have h1 : Def2 M (fun I p => IsFuncM p I (levyAmbientM κ_seq)) :=
        (def2_of_def3_2 (levyAmbientM κ_seq) def3_isFuncM).swap
      have h2 : Def2 M (fun I p => ∀ j : M, j ∈ₘ I → IsLevyCond (levyLam κ_seq j) (κ_seq ⬝ₘ j) (p ⬝ₘ j)) := by
        have h4 : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 2) = xs 3 ∧ IsLevyCond (levyLam κ_seq (xs 2)) (κ_seq ⬝ₘ xs 2) (xs 3)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) (def2_isLevyCond_param κ_seq)))
        exact Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp ((Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl))
      exact h1.and h2
    have hple_q : Def3 M (fun _ q q' => ple ℙ q' q) :=
      Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1]) (def2_ple ℙ))
    have hres_eq : Def3 M (fun m q q' => restrictM q' (succOrdM m) = restrictM q (succOrdM m)) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          (succOrdM (xs 0) = xs 3 ∧ restrictM (xs 2) (xs 3) = xs 4) ∧ restrictM (xs 1) (xs 3) = xs 4) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) defFn1_succOrdM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 4]) defFn2_restrictM))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3, 4]) defFn2_restrictM))
      have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have habs : Def3 M (fun m q q' =>
        ∀ t u c w' : M, t ∈ₘ finSubM (κ_seq ⬝ₘ m) →
          IsLevySliceCond κ_seq (succOrdM m) u →
          (∀ j : M, j ∈ₘ succOrdM m → (q ⬝ₘ j) ⊆ₘ (u ⬝ₘ j)) →
          c ∈ₘ natToM M 2 →
          IsLevySliceCond κ_seq (omegaM M \ₘ succOrdM m) w' →
          (∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM m) → (q' ⬝ₘ j) ⊆ₘ (w' ⬝ₘ j)) →
          Forces ℙ (u ∪ₘ w') appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c] →
          Forces ℙ (u ∪ₘ restrictM q' (omegaM M \ₘ succOrdM m)) appCheckFormula ![fdot, checkM ℙ t, checkM ℙ c]) := by
      -- Vars `0=m, 1=q, 2=q', 3=t, 4=u, 5=c, 6=w'`:
      have ht_fin : Definable M (fun xs : Fin 7 → M => xs 3 ∈ₘ finSubM (κ_seq ⬝ₘ xs 0)) := by
        have h8 : Definable M (fun xs : Fin 8 → M => (κ_seq ⬝ₘ xs 0) = xs 7 ∧ xs 3 ⊆ₘ xs 7 ∧ IsFiniteM (xs 3)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 7]) (DefFn2.fix_left defFn2_appM κ_seq))).and
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 7]) def2_subM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) def1_isFiniteM)))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc, mem_finSubM]; rfl
      have hu_sl : Definable M (fun xs : Fin 7 → M => IsLevySliceCond κ_seq (succOrdM (xs 0)) (xs 4)) := by
        have h8 : Definable M (fun xs : Fin 8 → M => succOrdM (xs 0) = xs 7 ∧ IsLevySliceCond κ_seq (xs 7) (xs 4)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 7]) defFn1_succOrdM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 4]) hslice2))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hcoord_le : Def3 M (fun I a b => ∀ j : M, j ∈ₘ I → (a ⬝ₘ j) ⊆ₘ (b ⬝ₘ j)) := by
        have h6 : Definable M (fun xs : Fin 6 → M => ((xs 1 ⬝ₘ xs 3) = xs 4 ∧ (xs 2 ⬝ₘ xs 3) = xs 5) ∧ xs 4 ⊆ₘ xs 5) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3, 4]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 5]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) def2_subM))
        have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 → (xs 1 ⬝ₘ xs 3) ⊆ₘ (xs 2 ⬝ₘ xs 3)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
            ((Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
        exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have hqu : Definable M (fun xs : Fin 7 → M => ∀ j : M, j ∈ₘ succOrdM (xs 0) → (xs 1 ⬝ₘ j) ⊆ₘ (xs 4 ⬝ₘ j)) := by
        have h8 : Definable M (fun xs : Fin 8 → M => succOrdM (xs 0) = xs 7 ∧ ∀ j : M, j ∈ₘ xs 7 → (xs 1 ⬝ₘ j) ⊆ₘ (xs 4 ⬝ₘ j)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 7]) defFn1_succOrdM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 1, 4]) hcoord_le))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have htail_def : DefFn1 M (fun m => omegaM M \ₘ succOrdM m) :=
        DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_sdiffM (omegaM M))
      have hw'_sl : Definable M (fun xs : Fin 7 → M => IsLevySliceCond κ_seq (omegaM M \ₘ succOrdM (xs 0)) (xs 6)) := by
        have h8 : Definable M (fun xs : Fin 8 → M => (omegaM M \ₘ succOrdM (xs 0)) = xs 7 ∧ IsLevySliceCond κ_seq (xs 7) (xs 6)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 7]) htail_def)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 6]) hslice2))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hq'w' : Definable M (fun xs : Fin 7 → M => ∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM (xs 0)) → (xs 2 ⬝ₘ j) ⊆ₘ (xs 6 ⬝ₘ j)) := by
        have h8 : Definable M (fun xs : Fin 8 → M => (omegaM M \ₘ succOrdM (xs 0)) = xs 7 ∧ ∀ j : M, j ∈ₘ xs 7 → (xs 2 ⬝ₘ j) ⊆ₘ (xs 6 ⬝ₘ j)) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 7]) htail_def)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 2, 6]) hcoord_le))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hfor1 : Definable M (fun xs : Fin 7 → M => Forces ℙ (xs 4 ∪ₘ xs 6) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)]) := by
        have h8 : Definable M (fun xs : Fin 8 → M => (xs 4 ∪ₘ xs 6) = xs 7 ∧ Forces ℙ (xs 7) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)]) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 6, 7]) defFn2_unionM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 3, 5]) hfor_app))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hfor2 : Definable M (fun xs : Fin 7 → M => Forces ℙ (xs 4 ∪ₘ restrictM (xs 2) (omegaM M \ₘ succOrdM (xs 0))) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)]) := by
        have hresTail : DefFn2 M (fun m q' => restrictM q' (omegaM M \ₘ succOrdM m)) := by
          have h4 : Definable M (fun ys : Fin 4 → M => (omegaM M \ₘ succOrdM (ys 0)) = ys 3 ∧ restrictM (ys 1) (ys 3) = ys 2) :=
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 3]) htail_def)).and
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![1, 3, 2]) defFn2_restrictM))
          exact (Definable.ex h4).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
        have h8 : Definable M (fun xs : Fin 8 → M =>
            restrictM (xs 2) (omegaM M \ₘ succOrdM (xs 0)) = xs 7 ∧
            Forces ℙ (xs 4 ∪ₘ xs 7) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)]) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 7]) hresTail)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 2, 3, 4, 5, 7]) hfor1))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hc2 : Definable M (fun xs : Fin 7 → M => xs 5 ∈ₘ natToM M 2) :=
        Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5]) (Def1.mem_const (natToM M 2)))
      have h7 : Definable M (fun xs : Fin 7 → M =>
          (((xs 3 ∈ₘ finSubM (κ_seq ⬝ₘ xs 0) ∧ IsLevySliceCond κ_seq (succOrdM (xs 0)) (xs 4)) ∧
            ((∀ j : M, j ∈ₘ succOrdM (xs 0) → (xs 1 ⬝ₘ j) ⊆ₘ (xs 4 ⬝ₘ j)) ∧ xs 5 ∈ₘ natToM M 2)) ∧
           ((IsLevySliceCond κ_seq (omegaM M \ₘ succOrdM (xs 0)) (xs 6) ∧
             (∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM (xs 0)) → (xs 2 ⬝ₘ j) ⊆ₘ (xs 6 ⬝ₘ j))) ∧
            Forces ℙ (xs 4 ∪ₘ xs 6) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)])) →
          Forces ℙ (xs 4 ∪ₘ restrictM (xs 2) (omegaM M \ₘ succOrdM (xs 0))) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)]) :=
        (((ht_fin.and hu_sl).and (hqu.and hc2)).and ((hw'_sl.and hq'w').and hfor1)).imp hfor2
      have h6 : Definable M (fun xs : Fin 6 → M =>
          ∀ w' : M, (((xs 3 ∈ₘ finSubM (κ_seq ⬝ₘ xs 0) ∧ IsLevySliceCond κ_seq (succOrdM (xs 0)) (xs 4)) ∧
            ((∀ j : M, j ∈ₘ succOrdM (xs 0) → (xs 1 ⬝ₘ j) ⊆ₘ (xs 4 ⬝ₘ j)) ∧ xs 5 ∈ₘ natToM M 2)) ∧
           ((IsLevySliceCond κ_seq (omegaM M \ₘ succOrdM (xs 0)) w' ∧
             (∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM (xs 0)) → (xs 2 ⬝ₘ j) ⊆ₘ (w' ⬝ₘ j))) ∧
            Forces ℙ (xs 4 ∪ₘ w') appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)])) →
          Forces ℙ (xs 4 ∪ₘ restrictM (xs 2) (omegaM M \ₘ succOrdM (xs 0))) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ (xs 5)]) :=
        (Definable.all h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h5 : Definable M (fun xs : Fin 5 → M =>
          ∀ c w' : M, (((xs 3 ∈ₘ finSubM (κ_seq ⬝ₘ xs 0) ∧ IsLevySliceCond κ_seq (succOrdM (xs 0)) (xs 4)) ∧
            ((∀ j : M, j ∈ₘ succOrdM (xs 0) → (xs 1 ⬝ₘ j) ⊆ₘ (xs 4 ⬝ₘ j)) ∧ c ∈ₘ natToM M 2)) ∧
           ((IsLevySliceCond κ_seq (omegaM M \ₘ succOrdM (xs 0)) w' ∧
             (∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM (xs 0)) → (xs 2 ⬝ₘ j) ⊆ₘ (w' ⬝ₘ j))) ∧
            Forces ℙ (xs 4 ∪ₘ w') appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ c])) →
          Forces ℙ (xs 4 ∪ₘ restrictM (xs 2) (omegaM M \ₘ succOrdM (xs 0))) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ c]) :=
        (Definable.all h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∀ u c w' : M, (((xs 3 ∈ₘ finSubM (κ_seq ⬝ₘ xs 0) ∧ IsLevySliceCond κ_seq (succOrdM (xs 0)) u) ∧
            ((∀ j : M, j ∈ₘ succOrdM (xs 0) → (xs 1 ⬝ₘ j) ⊆ₘ (u ⬝ₘ j)) ∧ c ∈ₘ natToM M 2)) ∧
           ((IsLevySliceCond κ_seq (omegaM M \ₘ succOrdM (xs 0)) w' ∧
             (∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM (xs 0)) → (xs 2 ⬝ₘ j) ⊆ₘ (w' ⬝ₘ j))) ∧
            Forces ℙ (u ∪ₘ w') appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ c])) →
          Forces ℙ (u ∪ₘ restrictM (xs 2) (omegaM M \ₘ succOrdM (xs 0))) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ c]) :=
        (Definable.all h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.all h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact hple_q.and (hres_eq.and habs)
  -- State is `opairM m q` (`m ∈ₘ ωₘ`, `q ∈ₘ ℙ.P`); `omega_rec` steps `(m, q) ↦ (succOrdM m, ch ⬝ₘ {q' ∈ ℙ.P | GoodNext m q q'})`!
  let nextSet : M → M := fun st => sepM ℙ.P (def1_of_def3_01 (fstM st) (sndM st) hGoodNext_def)
  have hnextSet_def : DefFn1 M nextSet := by
    have h3 : Def3 M (fun st S q' => q' ∈ₘ S ↔ q' ∈ₘ ℙ.P ∧ GoodNext (fstM st) (sndM st) q') := by
      have h5 : Definable M (fun xs : Fin 5 → M => (fstM (xs 0) = xs 3 ∧ sndM (xs 0) = xs 4) ∧ GoodNext (xs 3) (xs 4) (xs 2)) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) defFn1_fstM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) defFn1_sndM))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 2]) hGoodNext_def))
      have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const ℙ.P)).and
        ((Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun st S =>
      ⟨fun h => extM fun q' => (mem_sepM _).trans (h q').symm, fun h q' => by rw [← h]; exact mem_sepM _⟩
  let stepSt : M → M := fun st => opairM (succOrdM (fstM st)) (ch ⬝ₘ nextSet st)
  have hstepSt_def : DefFn1 M stepSt :=
    defFn1_comp_pair (DefFn1.comp defFn1_fstM defFn1_succOrdM)
      (DefFn1.comp hnextSet_def (DefFn2.fix_left defFn2_appM ch)) defFn2_opairM
  obtain ⟨stSeq, _, hst0, hst_succ⟩ := omega_rec (opairM (emptyM M) p) hstepSt_def
  -- Prove invariant: `fstM (stSeq ⬝ₘ m) = m`, `sndM (stSeq ⬝ₘ m) ∈ ℙ.P`, `ple ℙ (sndM (stSeq ⬝ₘ m)) p`,
  -- and for `m ∈ ωₘ`, `GoodNext m (sndM (stSeq ⬝ₘ m)) (sndM (stSeq ⬝ₘ succOrdM m))`!
  have hst_inv : ∀ m : M, m ∈ₘ omegaM M →
      fstM (stSeq ⬝ₘ m) = m ∧ sndM (stSeq ⬝ₘ m) ∈ₘ ℙ.P ∧ ple ℙ (sndM (stSeq ⬝ₘ m)) p := by
    have hP : Def1 M (fun m => fstM (stSeq ⬝ₘ m) = m ∧ sndM (stSeq ⬝ₘ m) ∈ₘ ℙ.P ∧ ple ℙ (sndM (stSeq ⬝ₘ m)) p) := by
      have h1 : Def1 M (fun m => fstM (stSeq ⬝ₘ m) = m) := by
        have h2 : Def2 M (fun m v => fstM (stSeq ⬝ₘ m) = v ∧ v = m) :=
          (DefFn1.comp (DefFn2.fix_left defFn2_appM stSeq) defFn1_fstM).and Def2.eq.swap
        exact (Def1.ex_of_def2 h2).iff_of_equiv fun m => ⟨fun ⟨v, h1, h2⟩ => h1.trans h2, fun h => ⟨m, h, rfl⟩⟩
      exact h1.and
        ((Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_appM stSeq) defFn1_sndM) (Def1.mem_const ℙ.P)).and
          (Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_appM stSeq) defFn1_sndM) (Def1.of_def2_right p (def2_ple ℙ))))
    refine omegaM_ind hP ?_ ?_
    · rw [hst0, fstM_opairM, sndM_opairM]; exact ⟨rfl, ple_mem_left ℙ hpp₀, ple_refl ℙ (ple_mem_left ℙ hpp₀)⟩
    · intro m hm ⟨hfst, hmem, hle⟩
      rw [hst_succ m hm]; dsimp only [stepSt]; rw [fstM_opairM, sndM_opairM, hfst]
      have hne_fam : nextSet (stSeq ⬝ₘ m) ∈ₘ fam := by
        rw [mem_sdiffM, mem_powersetM, mem_singM]
        refine ⟨sepM_sub _, fun hemp => ?_⟩
        obtain ⟨w0, hw0_mem, hw0_le, hw0_abs⟩ :=
          levyProd_absorb_tail_stage hκ hfdot hp₀ (ple_trans ℙ hle hpp₀) hm
        obtain ⟨hqH, hqT, _⟩ := levyProd_eq_head_union_tail hκ hm hmem
        obtain ⟨hq'_mem, hq'_resH, hq'_resT⟩ := levyHead_union_tail_mem hκ hm hqH hw0_mem
        have hq'_le : ple ℙ (restrictM (sndM (stSeq ⬝ₘ m)) (succOrdM m) ∪ₘ w0) (sndM (stSeq ⬝ₘ m)) := by
          refine (ple_levySlicePoset_iff hκ (subM_refl _) hq'_mem hmem).mpr fun j hj => ?_
          have hfn1 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq'_mem).1
          have hfnq := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hmem).1
          by_cases hjs : j ∈ₘ succOrdM m
          · have ha1 := appM_restrict hfn1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
            have haq := appM_restrict hfnq (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
            rw [hq'_resH] at ha1; rw [← ha1, ← haq]; exact subM_refl _
          · have hjt : j ∈ₘ (omegaM M \ₘ succOrdM m) := mem_sdiffM.mpr ⟨hj, hjs⟩
            have ha1 := appM_restrict hfn1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
            have haq := appM_restrict hfnq (fun _ hx => (mem_sdiffM.mp hx).1) hjt
            rw [hq'_resT] at ha1; rw [← ha1, ← haq]
            exact (ple_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1) hw0_mem hqT).mp hw0_le j hjt
        have hq'_in : (restrictM (sndM (stSeq ⬝ₘ m)) (succOrdM m) ∪ₘ w0) ∈ₘ nextSet (stSeq ⬝ₘ m) := by
          rw [mem_sepM, hfst]
          refine ⟨hq'_mem, hq'_le, hq'_resH, fun t u c w' ht hu hqu hc hw' hq'w' hfor => ?_⟩
          have hu_mem : u ∈ₘ (levyHeadPoset hκ hm).P := (mem_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm))).mpr hu
          have hw'_mem : w' ∈ₘ (levyTailPoset hκ hm).P := (mem_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1)).mpr hw'
          have hu_le : ple (levyHeadPoset hκ hm) u (restrictM (sndM (stSeq ⬝ₘ m)) (succOrdM m)) :=
            (ple_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hu_mem hqH).mpr fun j hj => by
              rw [appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hmem).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hj]
              exact hqu j hj
          have hw'_le : ple (levyTailPoset hκ hm) w' w0 :=
            (ple_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1) hw'_mem hw0_mem).mpr fun j hj => by
              have ha := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq'_mem).1 (fun _ hx => (mem_sdiffM.mp hx).1) hj
              rw [hq'_resT] at ha; rw [ha]; exact hq'w' j hj
          rw [hq'_resT]
          exact hw0_abs t u c w' ht hu_mem hu_le hc hw'_mem hw'_le hfor
        rw [hemp] at hq'_in; exact notMem_emptyM _ hq'_in
      have hspec := (mem_sepM _).mp (hch_mem _ hne_fam)
      exact ⟨rfl, hspec.1, ple_trans ℙ hspec.2.1 hle⟩
  have hst_good : ∀ m : M, m ∈ₘ omegaM M → GoodNext m (sndM (stSeq ⬝ₘ m)) (sndM (stSeq ⬝ₘ succOrdM m)) := fun m hm => by
    obtain ⟨hfst, hmem, hle⟩ := hst_inv m hm
    have hne_fam : nextSet (stSeq ⬝ₘ m) ∈ₘ fam := by
      rw [mem_sdiffM, mem_powersetM, mem_singM]
      refine ⟨sepM_sub _, fun hemp => ?_⟩
      obtain ⟨w0, hw0_mem, hw0_le, hw0_abs⟩ :=
        levyProd_absorb_tail_stage hκ hfdot hp₀ (ple_trans ℙ hle hpp₀) hm
      obtain ⟨hqH, hqT, _⟩ := levyProd_eq_head_union_tail hκ hm hmem
      obtain ⟨hq'_mem, hq'_resH, hq'_resT⟩ := levyHead_union_tail_mem hκ hm hqH hw0_mem
      have hq'_le : ple ℙ (restrictM (sndM (stSeq ⬝ₘ m)) (succOrdM m) ∪ₘ w0) (sndM (stSeq ⬝ₘ m)) := by
        refine (ple_levySlicePoset_iff hκ (subM_refl _) hq'_mem hmem).mpr fun j hj => ?_
        have hfn1 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq'_mem).1
        have hfnq := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hmem).1
        by_cases hjs : j ∈ₘ succOrdM m
        · have ha1 := appM_restrict hfn1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
          have haq := appM_restrict hfnq (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
          rw [hq'_resH] at ha1; rw [← ha1, ← haq]; exact subM_refl _
        · have hjt : j ∈ₘ (omegaM M \ₘ succOrdM m) := mem_sdiffM.mpr ⟨hj, hjs⟩
          have ha1 := appM_restrict hfn1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
          have haq := appM_restrict hfnq (fun _ hx => (mem_sdiffM.mp hx).1) hjt
          rw [hq'_resT] at ha1; rw [← ha1, ← haq]
          exact (ple_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1) hw0_mem hqT).mp hw0_le j hjt
      have hq'_in : (restrictM (sndM (stSeq ⬝ₘ m)) (succOrdM m) ∪ₘ w0) ∈ₘ nextSet (stSeq ⬝ₘ m) := by
        rw [mem_sepM, hfst]
        refine ⟨hq'_mem, hq'_le, hq'_resH, fun t u c w' ht hu hqu hc hw' hq'w' hfor => ?_⟩
        have hu_mem : u ∈ₘ (levyHeadPoset hκ hm).P := (mem_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm))).mpr hu
        have hw'_mem : w' ∈ₘ (levyTailPoset hκ hm).P := (mem_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1)).mpr hw'
        have hu_le : ple (levyHeadPoset hκ hm) u (restrictM (sndM (stSeq ⬝ₘ m)) (succOrdM m)) :=
          (ple_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hu_mem hqH).mpr fun j hj => by
            rw [appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hmem).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hj]
            exact hqu j hj
        have hw'_le : ple (levyTailPoset hκ hm) w' w0 :=
          (ple_levySlicePoset_iff hκ (fun _ hx => (mem_sdiffM.mp hx).1) hw'_mem hw0_mem).mpr fun j hj => by
            have ha := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq'_mem).1 (fun _ hx => (mem_sdiffM.mp hx).1) hj
            rw [hq'_resT] at ha; rw [ha]; exact hq'w' j hj
        rw [hq'_resT]
        exact hw0_abs t u c w' ht hu_mem hu_le hc hw'_mem hw'_le hfor
      rw [hemp] at hq'_in; exact notMem_emptyM _ hq'_in
    have hspec := (mem_sepM _).mp (hch_mem _ hne_fam)
    change ch ⬝ₘ nextSet (stSeq ⬝ₘ m) ∈ₘ ℙ.P ∧ GoodNext (fstM (stSeq ⬝ₘ m)) (sndM (stSeq ⬝ₘ m)) (ch ⬝ₘ nextSet (stSeq ⬝ₘ m)) at hspec
    rw [hst_succ m hm]; dsimp only [stepSt]; rw [sndM_opairM]
    rw [hfst] at hspec; exact hspec.2
  -- Define `q0` on `ωₘ` by `q0 ⬝ₘ j := (sndM (stSeq ⬝ₘ j)) ⬝ₘ j` (since coordinates `≤ m` stabilize at stage `m`!)
  let qSeq : M → M := fun m => sndM (stSeq ⬝ₘ m)
  have hqSeq_def : DefFn1 M qSeq := DefFn1.comp (DefFn2.fix_left defFn2_appM stSeq) defFn1_sndM
  -- Monotonicity of `qSeq`: for `m ≤ n` in `ωₘ`, `ple ℙ (qSeq n) (qSeq m)` and `restrictM (qSeq n) (succOrdM m) = restrictM (qSeq m) (succOrdM m)`!
  have hqSeq_mono : ∀ m n : M, m ∈ₘ omegaM M → n ∈ₘ omegaM M → m ⊆ₘ n →
      ple ℙ (qSeq n) (qSeq m) ∧ ∀ j : M, j ∈ₘ succOrdM m → (qSeq n ⬝ₘ j) = (qSeq m ⬝ₘ j) := by
    intro m n hm hn hmn
    have hP : Def1 M (fun k => m ⊆ₘ k → ple ℙ (qSeq k) (qSeq m) ∧ ∀ j : M, j ∈ₘ succOrdM m → (qSeq k ⬝ₘ j) = (qSeq m ⬝ₘ j)) := by
      have h2 : Def2 M (fun k j => (qSeq k ⬝ₘ j) = (qSeq m ⬝ₘ j)) := by
        have h3 : Definable M (fun xs : Fin 3 → M => qSeq (xs 0) = xs 2 ∧ (xs 2 ⬝ₘ xs 1) = (qSeq m ⬝ₘ xs 1)) := by
          have h4 : Definable M (fun xs : Fin 4 → M => (xs 2 ⬝ₘ xs 1) = xs 3 ∧ (qSeq m ⬝ₘ xs 1) = xs 3) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1, 3]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) (DefFn2.fix_left defFn2_appM (qSeq m))))
          exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) hqSeq_def)).and
            ((Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; exact eq_comm)
        exact (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]
      exact (Def1.of_def2_left m def2_subM).imp
        ((Def1.comp_fn hqSeq_def (Def1.of_def2_right (qSeq m) (def2_ple ℙ))).and
          (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const (succOrdM m))).imp h2)))
    refine omegaM_ind hP (fun h0 => by
      have hm0 : m = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM _ (h0 z hz)
      rw [hm0]; exact ⟨ple_refl ℙ (hst_inv _ mem_omegaM_zero).2.1, fun _ _ => rfl⟩)
      (fun k hk ih hsub => ?_) n hn hmn
    rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hsub with hlt | heq
    · have hmk : m ⊆ₘ k := by
        rcases mem_succOrdM.mp hlt with rfl | h'
        · exact subM_refl _
        · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 _ h'
      obtain ⟨hple_k, hagr_k⟩ := ih hmk
      have hgk := hst_good k hk
      refine ⟨ple_trans ℙ hgk.1 hple_k, fun j hj => ?_⟩
      have hjk : j ∈ₘ succOrdM k := by
        rcases mem_succOrdM.mp hj with rfl | hjm
        · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal hk)).mp hmk with h | h
          · exact mem_succOrdM.mpr (Or.inr h)
          · exact mem_succOrdM.mpr (Or.inl h)
        · exact mem_succOrdM.mpr (Or.inr (hmk j hjm))
      have hres_eq := hgk.2.1
      have ha1 := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv _ (mem_omegaM_succ hk)).2.1).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hk)) hjk
      have ha2 := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv _ hk).2.1).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hk)) hjk
      have heq_j : (qSeq (succOrdM k) ⬝ₘ j) = (qSeq k ⬝ₘ j) := by dsimp only [qSeq]; rw [← ha1, hres_eq, ha2]
      exact heq_j.trans (hagr_k j hj)
    · rw [heq]; exact ⟨ple_refl ℙ (hst_inv _ (mem_omegaM_succ hk)).2.1, fun _ _ => rfl⟩
  let q0Fn : M → M := fun j => (qSeq j) ⬝ₘ j
  have hq0Fn_def : DefFn1 M q0Fn := defFn1_comp_pair hqSeq_def Def2.eq defFn2_appM
  have hq0Fn_val : ∀ j : M, j ∈ₘ omegaM M → q0Fn j ∈ₘ levyAmbientM κ_seq := fun j hj =>
    appM_mem ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv j hj).2.1).1 hj
  let q0 := mkFuncM (omegaM M) hq0Fn_def
  have hq0_mem : q0 ∈ₘ ℙ.P := by
    change q0 ∈ₘ (levySlicePoset hκ (subM_refl (omegaM M))).P
    rw [mem_levySlicePoset_iff hκ (subM_refl _)]
    refine ⟨isFuncM_mkFuncM hq0Fn_def hq0Fn_val, fun j hj => ?_⟩
    rw [appM_mkFuncM hq0Fn_def hq0Fn_val hj]
    exact ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv j hj).2.1).2 j hj
  have hq0_le_stage : ∀ m : M, m ∈ₘ omegaM M → ple ℙ q0 (qSeq m) := fun m hm => by
    refine (ple_levySlicePoset_iff hκ (subM_refl _) hq0_mem (hst_inv m hm).2.1).mpr fun j hj => ?_
    rw [appM_mkFuncM hq0Fn_def hq0Fn_val hj]
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj) (isOrdinalM_mem omegaM_isOrdinal hm) with hjm | rfl | hmj
    · have hagr := (hqSeq_mono j m hj hm ((isOrdinalM_mem omegaM_isOrdinal hm).1 j hjm)).2 j (mem_succOrdM.mpr (Or.inl rfl))
      dsimp only [q0Fn]; rw [hagr]; exact subM_refl _
    · exact subM_refl _
    · exact (ple_levySlicePoset_iff hκ (subM_refl _) (hst_inv j hj).2.1 (hst_inv m hm).2.1).mp
        (hqSeq_mono m j hm hj ((isOrdinalM_mem omegaM_isOrdinal hj).1 m hmj)).1 j hj
  have hq0_agr_head : ∀ m : M, m ∈ₘ omegaM M → restrictM q0 (succOrdM m) = restrictM (qSeq m) (succOrdM m) := fun m hm =>
    func_extM (isFuncM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq0_mem).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)))
      (isFuncM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv m hm).2.1).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm))) fun j hj => by
      rw [appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq0_mem).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hj,
          appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv m hm).2.1).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hj,
          appM_mkFuncM hq0Fn_def hq0Fn_val (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj)]
      have hjm : j ⊆ₘ m := by
        rcases mem_succOrdM.mp hj with rfl | hlt
        · exact subM_refl _
        · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt
      exact ((hqSeq_mono j m (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj) hm hjm).2 j (mem_succOrdM.mpr (Or.inl rfl))).symm
  have hq0_le_p : ple ℙ q0 p := by
    have h0 := hq0_le_stage (emptyM M) mem_omegaM_zero
    have heq0 : qSeq (emptyM M) = p := by dsimp only [qSeq]; rw [hst0, sndM_opairM]
    rwa [heq0] at h0
  refine ⟨q0, hq0_mem, hq0_le_p, fun m hm t u ht hu hu_le => ?_⟩
  obtain ⟨hq0H, hq0T, _⟩ := levyProd_eq_head_union_tail hκ hm hq0_mem
  obtain ⟨huw_mem, huw_resH, huw_resT⟩ := levyHead_union_tail_mem hκ hm hu hq0T
  have huw_le_q0 : ple ℙ (u ∪ₘ restrictM q0 (omegaM M \ₘ succOrdM m)) q0 := by
    refine (ple_levySlicePoset_iff hκ (subM_refl _) huw_mem hq0_mem).mpr fun j hj => ?_
    have hfn1 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp huw_mem).1
    have hfnq := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq0_mem).1
    by_cases hjs : j ∈ₘ succOrdM m
    · have ha1 := appM_restrict hfn1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      have haq := appM_restrict hfnq (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      rw [huw_resH] at ha1; rw [← ha1, ← haq]
      exact (ple_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hu hq0H).mp hu_le j hjs
    · have hjt : j ∈ₘ (omegaM M \ₘ succOrdM m) := mem_sdiffM.mpr ⟨hj, hjs⟩
      have ha1 := appM_restrict hfn1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      have haq := appM_restrict hfnq (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      rw [huw_resT] at ha1; rw [← ha1, ← haq]; exact subM_refl _
  have ht_in_big : t ∈ₘ finSubM (sUnionM (ranM κ_seq)) := mem_finSubM.mpr
    ⟨fun x hx => mem_sUnionM.mpr ⟨κ_seq ⬝ₘ m, mem_ranM.mpr ⟨m, opairM_appM_mem hκ.1.1 hm⟩, (mem_finSubM.mp ht).1 x hx⟩,
     (mem_finSubM.mp ht).2⟩
  -- Extend `u ∪ₘ (q0 ↾ >m)` to some `v = u' ∪ₘ w'` deciding `fdot(checkM t) = checkM c`!
  obtain ⟨v, c, hv_le, hc2, hv_for⟩ := decide_appCheck_exists ℙ hfdot hp₀
    (ple_trans ℙ (ple_trans ℙ huw_le_q0 hq0_le_p) hpp₀) ht_in_big
  have hv_mem : v ∈ₘ ℙ.P := ple_mem_left ℙ hv_le
  obtain ⟨hu', hw', hv_eq⟩ := levyProd_eq_head_union_tail hκ hm hv_mem
  have hu'_le_u : ple (levyHeadPoset hκ hm) (restrictM v (succOrdM m)) u := by
    refine (ple_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hu' hu).mpr fun j hj => ?_
    have ha1 := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hv_mem).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hj
    have ha2 := appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp huw_mem).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hj
    rw [huw_resH] at ha2; rw [ha1, ha2]
    exact (ple_levySlicePoset_iff hκ (subM_refl _) hv_mem huw_mem).mp hv_le j (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj)
  -- Apply `GoodNext m (qSeq m) (qSeq (succOrdM m))` to `(t, u', c, w')`!
  have hgm := hst_good m hm
  have hu'_le_qm : ∀ j : M, j ∈ₘ succOrdM m → (qSeq m ⬝ₘ j) ⊆ₘ (restrictM v (succOrdM m) ⬝ₘ j) := fun j hj => by
    have h1 := (ple_levySlicePoset_iff hκ (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hu' hq0H).mp (ple_trans _ hu'_le_u hu_le) j hj
    rw [hq0_agr_head m hm, appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv m hm).2.1).1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hj] at h1
    exact h1
  have hw'_le_qm1 : ∀ j : M, j ∈ₘ (omegaM M \ₘ succOrdM m) → (qSeq (succOrdM m) ⬝ₘ j) ⊆ₘ (restrictM v (omegaM M \ₘ succOrdM m) ⬝ₘ j) := fun j hj => by
    have hq0_le_m1 := (ple_levySlicePoset_iff hκ (subM_refl _) hq0_mem (hst_inv _ (mem_omegaM_succ hm)).2.1).mp (hq0_le_stage (succOrdM m) (mem_omegaM_succ hm)) j (mem_sdiffM.mp hj).1
    have hv_le_q0 := (ple_levySlicePoset_iff hκ (subM_refl _) hv_mem hq0_mem).mp (ple_trans ℙ hv_le huw_le_q0) j (mem_sdiffM.mp hj).1
    rw [appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hv_mem).1 (fun _ hx => (mem_sdiffM.mp hx).1) hj]
    exact subM_trans hq0_le_m1 hv_le_q0
  have hfor_m1 := hgm.2.2 t (restrictM v (succOrdM m)) c (restrictM v (omegaM M \ₘ succOrdM m)) ht
    ((mem_levySlicePoset_iff hκ _).mp hu') hu'_le_qm hc2 ((mem_levySlicePoset_iff hκ _).mp hw') hw'_le_qm1 (hv_eq.symm ▸ hv_for)
  -- Finally, `u' ∪ₘ (q0 ↾ >m) ≤ u' ∪ₘ (qSeq (succOrdM m) ↾ >m)`!
  obtain ⟨_, hqm1T, _⟩ := levyProd_eq_head_union_tail hκ hm (hst_inv _ (mem_omegaM_succ hm)).2.1
  have h1 := levyHead_union_tail_mem hκ hm hu' hq0T
  have h2 := levyHead_union_tail_mem hκ hm hu' hqm1T
  have hple_final : ple ℙ (restrictM v (succOrdM m) ∪ₘ restrictM q0 (omegaM M \ₘ succOrdM m))
      (restrictM v (succOrdM m) ∪ₘ restrictM (qSeq (succOrdM m)) (omegaM M \ₘ succOrdM m)) := by
    refine (ple_levySlicePoset_iff hκ (subM_refl _) h1.1 h2.1).mpr fun j hj => ?_
    have hfn1 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp h1.1).1
    have hfn2 := ((mem_levySlicePoset_iff hκ (subM_refl _)).mp h2.1).1
    by_cases hjs : j ∈ₘ succOrdM m
    · have ha1 := appM_restrict hfn1 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      have ha2 := appM_restrict hfn2 (omegaM_isOrdinal.1 _ (mem_omegaM_succ hm)) hjs
      rw [h1.2.1] at ha1; rw [h2.2.1] at ha2; rw [← ha1, ← ha2]; exact subM_refl _
    · have hjt : j ∈ₘ (omegaM M \ₘ succOrdM m) := mem_sdiffM.mpr ⟨hj, hjs⟩
      have ha1 := appM_restrict hfn1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      have ha2 := appM_restrict hfn2 (fun _ hx => (mem_sdiffM.mp hx).1) hjt
      rw [h1.2.2] at ha1; rw [h2.2.2] at ha2; rw [← ha1, ← ha2]
      rw [appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp hq0_mem).1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt,
          appM_restrict ((mem_levySlicePoset_iff hκ (subM_refl _)).mp (hst_inv _ (mem_omegaM_succ hm)).2.1).1 (fun _ hx => (mem_sdiffM.mp hx).1) hjt]
      exact (ple_levySlicePoset_iff hκ (subM_refl _) hq0_mem (hst_inv _ (mem_omegaM_succ hm)).2.1).mp
        (hq0_le_stage (succOrdM m) (mem_omegaM_succ hm)) j hj
  exact ⟨restrictM v (succOrdM m), c, hu', hu'_le_u, hc2, forces_le ℙ hple_final hfor_m1⟩

end Collapse
end Erdos623
