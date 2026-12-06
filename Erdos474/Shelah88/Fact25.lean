/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.CCC

/-!
# `[Sh88]` Fact 2.5 (`ccc_step_sb`) and Master CCC Theorem (`shelahIter_ccc`)

Completes the proof that every Shelah (1988) §2 iteration satisfies the `ω₁`-chain condition:
- `sb_support_fin`: finite support `w_ξ ∈ finSubM ω₁` capturing all coordinates of `p_ξ ↾ β`
  lying in `⋃_{s ∈ [ω₁]^{≤ 2}} N_s`.
- `ordIsoFin_fixes_init`: order-preserving bijection between two finite subsets of `ω₁` sharing
  a common initial segment `w*` fixes `w*` pointwise.
- `sb_amalgamate_pair`: stepwise `unionFinConds (pairM U q_new)` amalgamation (Phases 1–3) +
  `extend_top_sb`, giving a common extension of `p_{ξ₁}` and `p_{ξ₂}` in `P_{β+1}`.
- `ccc_step_sb` (`[Sh88]` Fact 2.5) and `shelahIter_ccc` (full transfinite induction on `j ≤ α`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Finite Support `sbSupp` for Square-Bracket Stage Conditions -/

omit hM in
private lemma def1_prop (P : Prop) : Def1 M (fun _ => P) := by
  by_cases h : P
  · exact (Definable.eq 0 0).iff_of_equiv fun _ => ⟨fun _ => h, fun _ => rfl⟩
  · exact (Definable.eq 0 0).not.iff_of_equiv fun _ => ⟨fun hn => (hn rfl).elim, fun hp => (h hp).elim⟩

private lemma cardM_sing_eq (a b : M) : cardM (singM a) = cardM (singM b) :=
  cardM_eq_iff.mpr ⟨mkFuncM (singM a) (DefFn1.const b),
    ⟨isFuncM_mkFuncM (DefFn1.const b) (fun _ _ => mem_singM.mpr rfl),
     fun _ hx _ hy _ => (mem_singM.mp hx).trans (mem_singM.mp hy).symm⟩,
    fun _ hy => ⟨a, mem_singM.mpr rfl,
      (appM_mkFuncM (DefFn1.const b) (fun _ _ => mem_singM.mpr rfl) (mem_singM.mpr rfl)).trans (mem_singM.mp hy).symm⟩⟩

private lemma cardM_pair_eq_of_lt {a₁ b₁ a₂ b₂ : M} (h1 : a₁ ∈ₘ b₁) (h2 : a₂ ∈ₘ b₂) :
    cardM (pairM a₁ b₁) = cardM (pairM a₂ b₂) := by
  have hne1 : a₁ ≠ b₁ := fun he => mem_irreflM a₁ (he ▸ h1)
  have hne2 : a₂ ≠ b₂ := fun he => mem_irreflM a₂ (he ▸ h2)
  let F : M → M := fun x => open Classical in if x = a₁ then a₂ else b₂
  have hF : DefFn1 M F :=
    (((Def2.of_def1_left (Def1.eq_const a₁)).and (DefFn1.const a₂)).or
      ((Def2.of_def1_left (Def1.eq_const a₁).not).and (DefFn1.const b₂))).iff_of_equiv fun x y => by
      dsimp only [F]; by_cases hx : x = a₁ <;> simp [hx]
  have hFr : ∀ x : M, x ∈ₘ pairM a₁ b₁ → F x ∈ₘ pairM a₂ b₂ := fun x _ => by dsimp only [F]; split_ifs <;> exact mem_pairM.mpr (by tauto)
  have hF1 : (mkFuncM (pairM a₁ b₁) hF ⬝ₘ a₁) = a₂ := by rw [appM_mkFuncM hF hFr (mem_pairM.mpr (Or.inl rfl))]; dsimp only [F]; simp
  have hF2 : (mkFuncM (pairM a₁ b₁) hF ⬝ₘ b₁) = b₂ := by rw [appM_mkFuncM hF hFr (mem_pairM.mpr (Or.inr rfl))]; dsimp only [F]; simp [hne1.symm]
  refine cardM_eq_iff.mpr ⟨mkFuncM (pairM a₁ b₁) hF, ⟨isFuncM_mkFuncM hF hFr, fun x hx y hy heq => ?_⟩, fun y hy => ?_⟩
  · rcases mem_pairM.mp hx with rfl | rfl <;> rcases mem_pairM.mp hy with rfl | rfl
    · rfl
    · rw [hF1, hF2] at heq; exact (hne2 heq).elim
    · rw [hF2, hF1] at heq; exact (hne2 heq.symm).elim
    · rfl
  · rcases mem_pairM.mp hy with rfl | rfl
    · exact ⟨a₁, mem_pairM.mpr (Or.inl rfl), hF1⟩
    · exact ⟨b₁, mem_pairM.mpr (Or.inr rfl), hF2⟩

lemma def1_sbSupp (N β p : M) :
    Def1 M (fun i =>
      (β ∈ₘ domM p ∧ i ∈ₘ (p ⬝ₘ β)) ∨
      (∃ γ : M, γ ∈ₘ (domM p ∩ₘ β) ∧ γ ∈ₘ (N ⬝ₘ singM i) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) ∨
      (∃ j γ : M, j ∈ₘ succCardM (omegaM M) ∧ γ ∈ₘ (domM p ∩ₘ β) ∧
        γ ∈ₘ (N ⬝ₘ pairM i j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM i)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j)))) := by
  set ω₁ := succCardM (omegaM M)
  have c1 : Def1 M (fun i => β ∈ₘ domM p ∧ i ∈ₘ (p ⬝ₘ β)) :=
    (def1_prop (β ∈ₘ domM p)).and (Def1.mem_const (p ⬝ₘ β))
  have c2 : Def1 M (fun i => ∃ γ : M, γ ∈ₘ (domM p ∩ₘ β) ∧ γ ∈ₘ (N ⬝ₘ singM i) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 1 ∈ₘ (domM p ∩ₘ β) ∧ singM (xs 0) = xs 2 ∧ (N ⬝ₘ xs 2) = xs 3 ∧ xs 1 ∈ₘ xs 3 ∧ ¬ (xs 1 ∈ₘ (N ⬝ₘ emptyM M))) :=
      ((Def1.mem_const (domM p ∩ₘ β)).reindex (fun _ : Fin 1 => 1)).and
        ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            ((Definable.mem 1 3).and (((Def1.mem_const (N ⬝ₘ emptyM M)).not).reindex (fun _ : Fin 1 => 1)))))
    exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs =>
      ⟨fun ⟨γ, si, Ns, h1, h2, h3, h4, h5⟩ => by
         have h2' : singM (xs 0) = si := h2; have h3' : (N ⬝ₘ si) = Ns := h3
         exact ⟨γ, h1, by rw [h2', h3']; exact h4, h5⟩,
       fun ⟨γ, h1, h4, h5⟩ => ⟨γ, singM (xs 0), N ⬝ₘ singM (xs 0), h1, rfl, rfl, h4, h5⟩⟩
  have c3 : Def1 M (fun i => ∃ j γ : M, j ∈ₘ ω₁ ∧ γ ∈ₘ (domM p ∩ₘ β) ∧
      γ ∈ₘ (N ⬝ₘ pairM i j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM i)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j))) := by
    have h9 : Definable M (fun xs : Fin 9 → M =>
        xs 1 ∈ₘ ω₁ ∧ xs 2 ∈ₘ (domM p ∩ₘ β) ∧
        pairM (xs 0) (xs 1) = xs 3 ∧ (N ⬝ₘ xs 3) = xs 4 ∧ xs 2 ∈ₘ xs 4 ∧
        singM (xs 0) = xs 5 ∧ (N ⬝ₘ xs 5) = xs 6 ∧ ¬ (xs 2 ∈ₘ xs 6) ∧
        singM (xs 1) = xs 7 ∧ (N ⬝ₘ xs 7) = xs 8 ∧ ¬ (xs 2 ∈ₘ xs 8)) :=
      ((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 1)).and
        (((Def1.mem_const (domM p ∩ₘ β)).reindex (fun _ : Fin 1 => 2)).and
          ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
            (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
              ((Definable.mem 2 4).and
                ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5)).and
                  (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6)).and
                    (((Definable.mem 2 6).not).and
                      ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 7)).and
                        (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8)).and
                          ((Definable.mem 2 8).not))))))))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9)))))))).iff_of_equiv fun xs =>
      ⟨fun ⟨j, γ, pij, Np, si, Nsi, sj, Nsj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => by
         have h3' : pairM (xs 0) j = pij := h3; have h4' : (N ⬝ₘ pij) = Np := h4
         have h6' : singM (xs 0) = si := h6; have h7' : (N ⬝ₘ si) = Nsi := h7
         have h9' : singM j = sj := h9; have h10' : (N ⬝ₘ sj) = Nsj := h10
         exact ⟨j, γ, h1, h2, by rw [h3', h4']; exact h5, by rw [h6', h7']; exact h8, by rw [h9', h10']; exact h11⟩,
       fun ⟨j, γ, h1, h2, h5, h8, h11⟩ =>
         ⟨j, γ, pairM (xs 0) j, N ⬝ₘ pairM (xs 0) j, singM (xs 0), N ⬝ₘ singM (xs 0),
          singM j, N ⬝ₘ singM j, h1, h2, rfl, rfl, h5, rfl, rfl, h8, rfl, rfl, h11⟩⟩
  exact c1.or (c2.or c3)

/-- Support `sbSupp N β p ⊆ ω₁` capturing `p ⬝ₘ β` (if `β ∈ domM p`) plus every `i ∈ ω₁`
such that `domM (p ↾ β)` meets `N_{ {i} } \ N_∅` or `N_{ {i, j} } \ (N_{ {i} } ∪ N_{ {j} })`. -/
noncomputable def sbSupp (N β p : M) : M :=
  sepM (succCardM (omegaM M)) (def1_sbSupp N β p)

lemma defFn1_sbSupp (N β : M) : DefFn1 M (sbSupp N β) := by
  set ω₁ := succCardM (omegaM M)
  have h3 : Def3 M (fun p y i => i ∈ₘ y ↔ i ∈ₘ ω₁ ∧
      ((β ∈ₘ domM p ∧ i ∈ₘ (p ⬝ₘ β)) ∨
       (∃ γ : M, γ ∈ₘ (domM p ∩ₘ β) ∧ γ ∈ₘ (N ⬝ₘ singM i) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) ∨
       (∃ j γ : M, j ∈ₘ ω₁ ∧ γ ∈ₘ (domM p ∩ₘ β) ∧
         γ ∈ₘ (N ⬝ₘ pairM i j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM i)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j))))) := by
    have hr : Def3 M (fun p _ i => i ∈ₘ ω₁ ∧
        ((β ∈ₘ domM p ∧ i ∈ₘ (p ⬝ₘ β)) ∨
         (∃ γ : M, γ ∈ₘ (domM p ∩ₘ β) ∧ γ ∈ₘ (N ⬝ₘ singM i) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) ∨
         (∃ j γ : M, j ∈ₘ ω₁ ∧ γ ∈ₘ (domM p ∩ₘ β) ∧
           γ ∈ₘ (N ⬝ₘ pairM i j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM i)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j))))) := by
      -- 0=p, 1=_, 2=i
      have c1 : Definable M (fun xs : Fin 3 → M => β ∈ₘ domM (xs 0) ∧ xs 2 ∈ₘ (xs 0 ⬝ₘ β)) := by
        have h5 : Definable M (fun ys : Fin 5 → M => domM (ys 0) = ys 3 ∧ (ys 0 ⬝ₘ β) = ys 4 ∧ β ∈ₘ ys 3 ∧ ys 2 ∈ₘ ys 4) :=
          (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            (((DefFn2.fix_right defFn2_appM β).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
              (((Def1.of_def2_left β Def2.mem).reindex (fun _ : Fin 1 => 3)).and (Definable.mem 2 4)))
        exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
          ⟨fun ⟨d, v, h1, h2, h3, h4⟩ => by have h1' : domM (xs 0) = d := h1; have h2' : (xs 0 ⬝ₘ β) = v := h2; exact ⟨h1' ▸ h3, h2' ▸ h4⟩,
           fun ⟨h3, h4⟩ => ⟨domM (xs 0), xs 0 ⬝ₘ β, rfl, rfl, h3, h4⟩⟩
      have c2 : Definable M (fun xs : Fin 3 → M =>
          ∃ γ : M, γ ∈ₘ (domM (xs 0) ∩ₘ β) ∧ γ ∈ₘ (N ⬝ₘ singM (xs 2)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) := by
        -- 3=γ, 4=domM p, 5=singM i, 6=N ⬝ₘ 5
        have h7 : Definable M (fun ys : Fin 7 → M =>
            domM (ys 0) = ys 4 ∧ ys 3 ∈ₘ ys 4 ∧ ys 3 ∈ₘ β ∧ singM (ys 2) = ys 5 ∧
            (N ⬝ₘ ys 5) = ys 6 ∧ ys 3 ∈ₘ ys 6 ∧ ¬ (ys 3 ∈ₘ (N ⬝ₘ emptyM M))) :=
          (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
            ((Definable.mem 3 4).and
              (((Def1.mem_const β).reindex (fun _ : Fin 1 => 3)).and
                ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5)).and
                  (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6)).and
                    ((Definable.mem 3 6).and (((Def1.mem_const (N ⬝ₘ emptyM M)).not).reindex (fun _ : Fin 1 => 3)))))))
        exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7)))).iff_of_equiv fun xs =>
          ⟨fun ⟨γ, d, si, Ns, h1, h2, h3, h4, h5, h6, h7⟩ => by
             have h1' : domM (xs 0) = d := h1; have h4' : singM (xs 2) = si := h4; have h5' : (N ⬝ₘ si) = Ns := h5
             exact ⟨γ, mem_interM.mpr ⟨h1' ▸ h2, h3⟩, by rw [h4', h5']; exact h6, h7⟩,
           fun ⟨γ, h12, h6, h7⟩ => ⟨γ, domM (xs 0), singM (xs 2), N ⬝ₘ singM (xs 2),
             rfl, (mem_interM.mp h12).1, (mem_interM.mp h12).2, rfl, rfl, h6, h7⟩⟩
      have c3 : Definable M (fun xs : Fin 3 → M =>
          ∃ j γ : M, j ∈ₘ ω₁ ∧ γ ∈ₘ (domM (xs 0) ∩ₘ β) ∧
            γ ∈ₘ (N ⬝ₘ pairM (xs 2) j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (xs 2))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j))) := by
        -- 3=j, 4=γ, 5=domM p, 6=pairM i j, 7=N⬝6, 8=singM i, 9=N⬝8, 10=singM j, 11=N⬝10
        have h12 : Definable M (fun ys : Fin 12 → M =>
            ys 3 ∈ₘ ω₁ ∧ domM (ys 0) = ys 5 ∧ ys 4 ∈ₘ ys 5 ∧ ys 4 ∈ₘ β ∧
            pairM (ys 2) (ys 3) = ys 6 ∧ (N ⬝ₘ ys 6) = ys 7 ∧ ys 4 ∈ₘ ys 7 ∧
            singM (ys 2) = ys 8 ∧ (N ⬝ₘ ys 8) = ys 9 ∧ ¬ (ys 4 ∈ₘ ys 9) ∧
            singM (ys 3) = ys 10 ∧ (N ⬝ₘ ys 10) = ys 11 ∧ ¬ (ys 4 ∈ₘ ys 11)) :=
          ((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 3)).and
            ((defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5)).and
              ((Definable.mem 4 5).and
                (((Def1.mem_const β).reindex (fun _ : Fin 1 => 4)).and
                  ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 6)).and
                    (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
                      ((Definable.mem 4 7).and
                        ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 8)).and
                          (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9)).and
                            (((Definable.mem 4 9).not).and
                              ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 10)).and
                                (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 11)).and
                                  ((Definable.mem 4 11).not))))))))))))
        exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h12))))))))).iff_of_equiv fun xs =>
          ⟨fun ⟨j, γ, d, pij, Np, si, Nsi, sj, Nsj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ => by
             have h2' : domM (xs 0) = d := h2
             have h5' : pairM (xs 2) j = pij := h5; have h6' : (N ⬝ₘ pij) = Np := h6
             have h8' : singM (xs 2) = si := h8; have h9' : (N ⬝ₘ si) = Nsi := h9
             have h11' : singM j = sj := h11; have h12' : (N ⬝ₘ sj) = Nsj := h12
             exact ⟨j, γ, h1, mem_interM.mpr ⟨h2' ▸ h3, h4⟩, by rw [h5', h6']; exact h7, by rw [h8', h9']; exact h10, by rw [h11', h12']; exact h13⟩,
           fun ⟨j, γ, h1, h34, h7, h10, h13⟩ =>
             ⟨j, γ, domM (xs 0), pairM (xs 2) j, N ⬝ₘ pairM (xs 2) j, singM (xs 2), N ⬝ₘ singM (xs 2),
              singM j, N ⬝ₘ singM j, h1, rfl, (mem_interM.mp h34).1, (mem_interM.mp h34).2, rfl, rfl, h7, rfl, rfl, h10, rfl, rfl, h13⟩⟩
      exact ((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 2)).and (c1.or (c2.or c3))
    exact (Def3.of_def2_12 Def2.mem.swap).iff hr
  exact (Def2.all_of_def3 h3).iff_of_equiv fun p y =>
    ⟨fun hy => extM fun i => (mem_sepM (def1_sbSupp N β p)).trans (hy i).symm,
     fun heq i => by rw [← heq]; exact mem_sepM (def1_sbSupp N β p)⟩

lemma sbSupp_spec {α Q β p : M} (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α)
    (hsβ : succOrdM β ∈ₘ succOrdM α) (he1 : (iterEseq Q ⬝ₘ β) = natToM M 1)
    (hp : p ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) :
    let N := sbN (iterDseq Q ⬝ₘ β)
    let w := sbSupp N β p
    w ∈ₘ finSubM (succCardM (omegaM M)) ∧
    (β ∈ₘ domM p → (p ⬝ₘ β) ⊆ₘ w) ∧
    (∀ γ : M, γ ∈ₘ domM (restrictSet p β) →
      (γ ∈ₘ Mset N w ↔ ∃ s : M, s ∈ₘ subLe2M (succCardM (omegaM M)) ∧ γ ∈ₘ (N ⬝ₘ s))) := by
  set ω₁ := succCardM (omegaM M)
  set data := iterDseq Q ⬝ₘ β
  set N := sbN data
  set w := sbSupp N β p
  have hSB : IsSBStageDataM (iterPseq Q ⬝ₘ β) β data := hQ.2.2.2.2.1 β hβ he1
  have hN_inter := hSB.2.2.2.2.2.2.2.2.2.1
  have hpf := ((hQ.2.2.2.2.2 (succOrdM β) hsβ p).mp hp).1
  have hdom_fin : IsFiniteM (domM p ∩ₘ β) := isFiniteM_of_subM (fun z hz => (mem_interM.mp hz).1) (domM_isFiniteM_of_finPartFunsM hpf)
  -- For each `γ ∈ domM p ∩ β`, there are AT MOST 3 elements in `ω₁` witnessing `c2` or `c3` for `γ`!
  have huniq_sing : ∀ γ i₁ i₂ : M, i₁ ∈ₘ ω₁ → i₂ ∈ₘ ω₁ →
      γ ∈ₘ (N ⬝ₘ singM i₁) → ¬ (γ ∈ₘ (N ⬝ₘ emptyM M)) →
      γ ∈ₘ (N ⬝ₘ singM i₂) → i₁ = i₂ := fun γ i₁ i₂ h1 h2 hg1 hnot hg2 => by
    by_contra hne
    have hinter : (singM i₁ ∩ₘ singM i₂) = emptyM M := extM fun z => by
      rw [mem_interM, mem_singM, mem_singM]
      exact ⟨fun ⟨a, b⟩ => (hne (a.symm.trans b)).elim, fun h => (notMem_emptyM z h).elim⟩
    have hmem : γ ∈ₘ ((N ⬝ₘ singM i₁) ∩ₘ (N ⬝ₘ singM i₂)) := mem_interM.mpr ⟨hg1, hg2⟩
    rw [hN_inter _ _ (singM_mem_subLe2M h1) (singM_mem_subLe2M h2), hinter] at hmem
    exact hnot hmem
  have huniq_pair : ∀ γ i₁ j₁ i₂ j₂ : M, i₁ ∈ₘ ω₁ → j₁ ∈ₘ ω₁ → i₂ ∈ₘ ω₁ → j₂ ∈ₘ ω₁ →
      γ ∈ₘ (N ⬝ₘ pairM i₁ j₁) → ¬ (γ ∈ₘ (N ⬝ₘ singM i₁)) → ¬ (γ ∈ₘ (N ⬝ₘ singM j₁)) →
      γ ∈ₘ (N ⬝ₘ pairM i₂ j₂) → ¬ (γ ∈ₘ (N ⬝ₘ singM i₂)) → ¬ (γ ∈ₘ (N ⬝ₘ singM j₂)) →
      i₂ ∈ₘ pairM i₁ j₁ := fun γ i₁ j₁ i₂ j₂ hi1 hj1 hi2 hj2 h1 hni1 hnj1 h2 hni2 hnj2 => by
    have hmem : γ ∈ₘ ((N ⬝ₘ pairM i₁ j₁) ∩ₘ (N ⬝ₘ pairM i₂ j₂)) := mem_interM.mpr ⟨h1, h2⟩
    rw [hN_inter _ _ (pairM_mem_subLe2M hi1 hj1) (pairM_mem_subLe2M hi2 hj2)] at hmem
    by_contra hnot_in
    -- Then `pairM i₁ j₁ ∩ pairM i₂ j₂` is either `∅` or `{j₂}`!
    have hsub : (pairM i₁ j₁ ∩ₘ pairM i₂ j₂) = emptyM M ∨ (pairM i₁ j₁ ∩ₘ pairM i₂ j₂) = singM j₂ := by
      by_cases hj2_in : j₂ ∈ₘ pairM i₁ j₁
      · refine Or.inr (extM fun z => by
          rw [mem_interM, mem_singM]
          constructor
          · rintro ⟨h1', h2'⟩
            rcases mem_pairM.mp h2' with rfl | rfl
            · exact (hnot_in h1').elim
            · rfl
          · rintro rfl; exact ⟨hj2_in, mem_pairM.mpr (Or.inr rfl)⟩)
      · refine Or.inl (extM fun z => by
          rw [mem_interM]
          constructor
          · rintro ⟨h1', h2'⟩
            rcases mem_pairM.mp h2' with rfl | rfl
            · exact (hnot_in h1').elim
            · exact (hj2_in h1').elim
          · intro h; exact (notMem_emptyM z h).elim)
    rcases hsub with he | hs
    · rw [he] at hmem
      have h0_sub : (N ⬝ₘ emptyM M) ⊆ₘ (N ⬝ₘ singM i₂) := by
        have : (emptyM M ∩ₘ singM i₂) = emptyM M := extM fun z => by rw [mem_interM]; exact ⟨fun h => h.1, fun h => (notMem_emptyM z h).elim⟩
        rw [← this, ← hN_inter _ _ (emptyM_mem_subLe2M ω₁) (singM_mem_subLe2M hi2)]
        exact fun z hz => (mem_interM.mp hz).2
      exact hni2 (h0_sub γ hmem)
    · rw [hs] at hmem; exact hnj2 hmem
  -- Hence for each `γ ∈ domM p ∩ β`, the fiber `F(γ) = {i ∈ ω₁ | c2(γ, i) ∨ c3(γ, i)}` has size `≤ 3` (hence finite)!
  have hfiber_fin : ∀ γ S : M, γ ∈ₘ (domM p ∩ₘ β) → S ⊆ₘ ω₁ →
      (∀ i : M, i ∈ₘ S → (γ ∈ₘ (N ⬝ₘ singM i) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) ∨
        ∃ j : M, j ∈ₘ ω₁ ∧ γ ∈ₘ (N ⬝ₘ pairM i j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM i)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j))) →
      IsFiniteM S := fun γ S _ hS hP => by
    let S₁ := sepM S (Def1.comp_fn (DefFn1.comp defFn1_singM (DefFn2.fix_left defFn2_appM N)) (Def1.of_def2_left γ Def2.mem))
    let S₂ := S \ₘ S₁
    have hS_eq : S = (S₁ ∪ₘ S₂) := extM fun z => by
      rw [mem_unionM, mem_sdiffM]
      by_cases hz : z ∈ₘ S₁
      · exact ⟨fun _ => Or.inl hz, fun _ => sepM_sub _ z hz⟩
      · exact ⟨fun h => Or.inr ⟨h, hz⟩, fun h => h.elim (fun h1 => (hz h1).elim) (fun h2 => h2.1)⟩
    have hfin₁ : IsFiniteM S₁ := by
      by_cases hne : ∃ i : M, i ∈ₘ S₁
      · obtain ⟨i₀, hi₀⟩ := hne
        have hsub1 : S₁ ⊆ₘ singM i₀ := fun i hi => by
          have hiS := ((mem_sepM _).mp hi).1
          have hi₀S := ((mem_sepM _).mp hi₀).1
          have hg_i := ((mem_sepM _).mp hi).2
          have hg_i₀ := ((mem_sepM _).mp hi₀).2
          rcases hP i hiS with ⟨_, hnot0⟩ | ⟨_, _, _, hni, _⟩
          · exact mem_singM.mpr (huniq_sing γ i i₀ (hS i hiS) (hS i₀ hi₀S) hg_i hnot0 hg_i₀)
          · exact (hni hg_i).elim
        exact isFiniteM_of_subM hsub1 (isFiniteM_singM i₀)
      · have he : S₁ = emptyM M := extM fun z => ⟨fun hz => (hne ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩
        rw [he]; exact isFiniteM_empty
    have hfin₂ : IsFiniteM S₂ := by
      by_cases hne : ∃ i : M, i ∈ₘ S₂
      · obtain ⟨i₀, hi₀⟩ := hne
        have hi₀S := (mem_sdiffM.mp hi₀).1
        have hni₀ : ¬ (γ ∈ₘ (N ⬝ₘ singM i₀)) := fun hm => (mem_sdiffM.mp hi₀).2 ((mem_sepM _).mpr ⟨hi₀S, hm⟩)
        rcases hP i₀ hi₀S with ⟨hm, _⟩ | ⟨j₀, hj₀ω, hp₀, _, hnj₀⟩
        · exact (hni₀ hm).elim
        · have hsub2 : S₂ ⊆ₘ pairM i₀ j₀ := fun i hi => by
            have hiS := (mem_sdiffM.mp hi).1
            have hni : ¬ (γ ∈ₘ (N ⬝ₘ singM i)) := fun hm => (mem_sdiffM.mp hi).2 ((mem_sepM _).mpr ⟨hiS, hm⟩)
            rcases hP i hiS with ⟨hm, _⟩ | ⟨j, hjω, hp, _, hnj⟩
            · exact (hni hm).elim
            · exact huniq_pair γ i₀ j₀ i j (hS i₀ hi₀S) hj₀ω (hS i hiS) hjω hp₀ hni₀ hnj₀ hp hni hnj
          have hfin_p : IsFiniteM (pairM i₀ j₀) := by
            have heq : pairM i₀ j₀ = insertM i₀ (singM j₀) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
            rw [heq]; exact isFiniteM_insert (isFiniteM_singM j₀)
          exact isFiniteM_of_subM hsub2 hfin_p
      · have he : S₂ = emptyM M := extM fun z => ⟨fun hz => (hne ⟨z, hz⟩).elim, fun hz => (notMem_emptyM z hz).elim⟩
        rw [he]; exact isFiniteM_empty
    rw [hS_eq]; exact isFiniteM_union hfin₁ hfin₂
  -- Combine: `w ⊆ (if β ∈ domM p then p ⬝ₘ β else ∅) ∪ ⋃_{γ ∈ domM p ∩ β} fiber(γ)` — finite union of finite sets!
  have hw_fin : IsFiniteM w := by
    let pβ := open Classical in if β ∈ₘ domM p then (p ⬝ₘ β) else emptyM M
    have hpβ_fin : IsFiniteM pβ := by
      dsimp only [pβ]; split_ifs with hdom
      · exact (mem_sbCondsM.mp ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p).mp hp).2 β hdom).2 he1).1).2
      · exact isFiniteM_empty
    -- Define `fibFn γ` via `DefFn1` and apply `isFiniteM_sUnion_fin`!
    let fibPred : M → M → Prop := fun γ i => i ∈ₘ ω₁ ∧
      ((γ ∈ₘ (N ⬝ₘ singM i) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) ∨
       ∃ j : M, j ∈ₘ ω₁ ∧ γ ∈ₘ (N ⬝ₘ pairM i j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM i)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j)))
    have hfib_def2 : Def2 M fibPred := by
      have c2 : Def2 M (fun γ i => γ ∈ₘ (N ⬝ₘ singM i) ∧ ¬ (γ ∈ₘ (N ⬝ₘ emptyM M))) := by
        have h4 : Definable M (fun xs : Fin 4 → M => singM (xs 1) = xs 2 ∧ (N ⬝ₘ xs 2) = xs 3 ∧ xs 0 ∈ₘ xs 3 ∧ ¬ (xs 0 ∈ₘ (N ⬝ₘ emptyM M))) :=
          (defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
            (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
              ((Definable.mem 0 3).and (((Def1.mem_const (N ⬝ₘ emptyM M)).not).reindex (fun _ : Fin 1 => 0))))
        exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨si, Ns, h1, h2, h3, h4⟩ => by have h1' : singM (xs 1) = si := h1; have h2' : (N ⬝ₘ si) = Ns := h2; exact ⟨by rw [h1', h2']; exact h3, h4⟩,
           fun ⟨h3, h4⟩ => ⟨singM (xs 1), N ⬝ₘ singM (xs 1), rfl, rfl, h3, h4⟩⟩
      have c3 : Def2 M (fun γ i => ∃ j : M, j ∈ₘ ω₁ ∧ γ ∈ₘ (N ⬝ₘ pairM i j) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM i)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM j))) := by
        -- 0=γ, 1=i, 2=j, 3=pair i j, 4=N⬝3, 5=sing i, 6=N⬝5, 7=sing j, 8=N⬝7
        have h9 : Definable M (fun xs : Fin 9 → M =>
            xs 2 ∈ₘ ω₁ ∧ pairM (xs 1) (xs 2) = xs 3 ∧ (N ⬝ₘ xs 3) = xs 4 ∧ xs 0 ∈ₘ xs 4 ∧
            singM (xs 1) = xs 5 ∧ (N ⬝ₘ xs 5) = xs 6 ∧ ¬ (xs 0 ∈ₘ xs 6) ∧
            singM (xs 2) = xs 7 ∧ (N ⬝ₘ xs 7) = xs 8 ∧ ¬ (xs 0 ∈ₘ xs 8)) :=
          ((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 2)).and
            ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
              (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
                ((Definable.mem 0 4).and
                  ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 5)).and
                    (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6)).and
                      (((Definable.mem 0 6).not).and
                        ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 7)).and
                          (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8)).and
                            ((Definable.mem 0 8).not)))))))))
        exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9))))))).iff_of_equiv fun xs =>
          ⟨fun ⟨j, pij, Np, si, Nsi, sj, Nsj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
             have h2' : pairM (xs 1) j = pij := h2; have h3' : (N ⬝ₘ pij) = Np := h3
             have h5' : singM (xs 1) = si := h5; have h6' : (N ⬝ₘ si) = Nsi := h6
             have h8' : singM j = sj := h8; have h9' : (N ⬝ₘ sj) = Nsj := h9
             exact ⟨j, h1, by rw [h2', h3']; exact h4, by rw [h5', h6']; exact h7, by rw [h8', h9']; exact h10⟩,
           fun ⟨j, h1, h4, h7, h10⟩ =>
             ⟨j, pairM (xs 1) j, N ⬝ₘ pairM (xs 1) j, singM (xs 1), N ⬝ₘ singM (xs 1),
              singM j, N ⬝ₘ singM j, h1, rfl, rfl, h4, rfl, rfl, h7, rfl, rfl, h10⟩⟩
      exact (Def2.of_def1_right (Def1.mem_const ω₁)).and (c2.or c3)
    let fibOf : M → M := fun γ => sepM ω₁ (Def1.of_def2_left γ hfib_def2)
    have hfibOf_def : DefFn1 M fibOf := by
      have h3 : Def3 M (fun γ y i => i ∈ₘ y ↔ i ∈ₘ ω₁ ∧ fibPred γ i) :=
        (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const ω₁)).and (Def3.of_def2_02 hfib_def2))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun γ y =>
        ⟨fun h => extM fun i => (mem_sepM _).trans (h i).symm,
         fun heq i => by rw [← heq]; exact mem_sepM _⟩
    have himg_ran : ∀ γ : M, γ ∈ₘ (domM p ∩ₘ β) → fibOf γ ∈ₘ imageM (domM p ∩ₘ β) hfibOf_def :=
      fun γ hγ => (mem_imageM hfibOf_def).mpr ⟨γ, hγ, rfl⟩
    have himg_fin : IsFiniteM (imageM (domM p ∩ₘ β) hfibOf_def) :=
      isFiniteM_of_cardLeM (cardLeM_of_surj (isFuncM_mkFuncM hfibOf_def himg_ran) fun A hA => by
        rcases (mem_imageM hfibOf_def).mp hA with ⟨γ, hγ, rfl⟩
        exact ⟨γ, hγ, appM_mkFuncM hfibOf_def himg_ran hγ⟩) hdom_fin
    have hsu_fin : IsFiniteM (sUnionM (imageM (domM p ∩ₘ β) hfibOf_def)) :=
      isFiniteM_sUnion_fin himg_fin fun A hA => by
        rcases (mem_imageM hfibOf_def).mp hA with ⟨γ, hγ, rfl⟩
        exact hfiber_fin γ (fibOf γ) hγ (sepM_sub _) fun i hi => ((mem_sepM _).mp hi).2.2
    have hw_sub : w ⊆ₘ (pβ ∪ₘ sUnionM (imageM (domM p ∩ₘ β) hfibOf_def)) := fun i hi => by
      rcases (mem_sepM (def1_sbSupp N β p)).mp hi with ⟨hiω, h1 | h2 | h3⟩
      · refine mem_unionM.mpr (Or.inl ?_)
        dsimp only [pβ]; simp [h1.1, h1.2]
      · rcases h2 with ⟨γ, hγ, hgs, hnot0⟩
        exact mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨fibOf γ, himg_ran γ hγ, (mem_sepM _).mpr ⟨hiω, hiω, Or.inl ⟨hgs, hnot0⟩⟩⟩))
      · rcases h3 with ⟨j, γ, hjω, hγ, hgp, hni, hnj⟩
        exact mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨fibOf γ, himg_ran γ hγ, (mem_sepM _).mpr ⟨hiω, hiω, Or.inr ⟨j, hjω, hgp, hni, hnj⟩⟩⟩))
    exact isFiniteM_of_subM hw_sub (isFiniteM_union hpβ_fin hsu_fin)
  refine ⟨mem_finSubM.mpr ⟨sepM_sub (def1_sbSupp N β p), hw_fin⟩, fun hβp i hi => ?_, fun γ hγ => ?_⟩
  · have hiω : i ∈ₘ ω₁ := (mem_sbCondsM.mp ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p).mp hp).2 β hβp).2 he1).1).1 i hi
    exact (mem_sepM (def1_sbSupp N β p)).mpr ⟨hiω, Or.inl ⟨hβp, hi⟩⟩
  · rw [domM_restrictSet hpf] at hγ
    constructor
    · intro hM; rcases mem_Mset.mp hM with ⟨s, hs, hγs⟩
      exact ⟨s, subLe2M_mono (sepM_sub (def1_sbSupp N β p)) hs, hγs⟩
    · rintro ⟨s, hs, hγs⟩
      by_cases h0 : γ ∈ₘ (N ⬝ₘ emptyM M)
      · exact mem_Mset.mpr ⟨emptyM M, emptyM_mem_subLe2M w, h0⟩
      · rcases mem_subLe2M.mp hs with rfl | ⟨i, hiω, rfl⟩ | ⟨i, hiω, j, hjω, rfl⟩
        · exact (h0 hγs).elim
        · have hiw : i ∈ₘ w := (mem_sepM (def1_sbSupp N β p)).mpr ⟨hiω, Or.inr (Or.inl ⟨γ, hγ, hγs, h0⟩)⟩
          exact mem_Mset.mpr ⟨singM i, singM_mem_subLe2M hiw, hγs⟩
        · by_cases hi : γ ∈ₘ (N ⬝ₘ singM i)
          · have hiw : i ∈ₘ w := (mem_sepM (def1_sbSupp N β p)).mpr ⟨hiω, Or.inr (Or.inl ⟨γ, hγ, hi, h0⟩)⟩
            exact mem_Mset.mpr ⟨singM i, singM_mem_subLe2M hiw, hi⟩
          · by_cases hj : γ ∈ₘ (N ⬝ₘ singM j)
            · have hjw : j ∈ₘ w := (mem_sepM (def1_sbSupp N β p)).mpr ⟨hjω, Or.inr (Or.inl ⟨γ, hγ, hj, h0⟩)⟩
              exact mem_Mset.mpr ⟨singM j, singM_mem_subLe2M hjw, hj⟩
            · have hiw : i ∈ₘ w := (mem_sepM (def1_sbSupp N β p)).mpr ⟨hiω, Or.inr (Or.inr ⟨j, γ, hjω, hγ, hγs, hi, hj⟩)⟩
              have hsw : pairM i j = pairM j i := extM fun z => by rw [mem_pairM, mem_pairM]; exact or_comm
              have hjw : j ∈ₘ w := (mem_sepM (def1_sbSupp N β p)).mpr ⟨hjω, Or.inr (Or.inr ⟨i, γ, hiω, hγ, hsw ▸ hγs, hj, hi⟩)⟩
              exact mem_Mset.mpr ⟨pairM i j, pairM_mem_subLe2M hiw hjw, hγs⟩

/-! ### 2. Order-Preserving Bijection Fixing an Initial Segment `w*` -/

/-- Given finite `w₁, w₂ ⊆ ω₁` sharing a common initial segment `w*` with `|w₁ \ w*| = |w₂ \ w*|`,
`σ := compM (ordCollapseM w₂) (invFuncM (ordCollapseM w₁) w₁) w₁` is an order-preserving
bijection `w₁ ≃ w₂` that fixes every element of `w*`! -/
lemma ordIsoFin_fixes_init {w₁ w₂ wstar : M}
    (hw₁ : w₁ ∈ₘ finSubM (succCardM (omegaM M)))
    (hw₂ : w₂ ∈ₘ finSubM (succCardM (omegaM M)))
    (hws₁ : wstar ⊆ₘ w₁) (hws₂ : wstar ⊆ₘ w₂)
    (hinit₁ : ∀ a b : M, a ∈ₘ wstar → b ∈ₘ (w₁ \ₘ wstar) → a ∈ₘ b)
    (hinit₂ : ∀ a b : M, a ∈ₘ wstar → b ∈ₘ (w₂ \ₘ wstar) → a ∈ₘ b)
    (hcard : cardM (w₁ \ₘ wstar) = cardM (w₂ \ₘ wstar)) :
    let σ := compM (ordCollapseM w₂) (invFuncM (ordCollapseM w₁) w₁) w₁
    IsBijM σ w₁ w₂ ∧
    (∀ a b : M, a ∈ₘ w₁ → b ∈ₘ w₁ → a ∈ₘ b → (σ ⬝ₘ a) ∈ₘ (σ ⬝ₘ b)) ∧
    (∀ a : M, a ∈ₘ wstar → (σ ⬝ₘ a) = a) ∧
    (∀ k : M, k ∈ₘ cardM (w₁ \ₘ wstar) →
      (σ ⬝ₘ (ordCollapseM (w₁ \ₘ wstar) ⬝ₘ k)) = (ordCollapseM (w₂ \ₘ wstar) ⬝ₘ k)) := by
  set ω₁ := succCardM (omegaM M)
  have hω₁_ord : IsOrdinalM ω₁ := (succCardM_spec (omegaM_isCardinal (M := M))).1.1
  have hsp₁ := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw₁).1 (mem_finSubM.mp hw₁).2
  have hsp₂ := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw₂).1 (mem_finSubM.mp hw₂).2
  have hfin_ws : IsFiniteM wstar := isFiniteM_of_subM hws₁ (mem_finSubM.mp hw₁).2
  have hfin_d1 : IsFiniteM (w₁ \ₘ wstar) := isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hw₁).2
  have hfin_d2 : IsFiniteM (w₂ \ₘ wstar) := isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hw₂).2
  have hsp_ws := ordCollapseM_fin_dom hω₁_ord (subM_trans hws₁ (mem_finSubM.mp hw₁).1) hfin_ws
  have hsp_d1 := ordCollapseM_fin_dom hω₁_ord (fun z hz => (mem_finSubM.mp hw₁).1 z (mem_sdiffM.mp hz).1) hfin_d1
  have hsp_d2 := ordCollapseM_fin_dom hω₁_ord (fun z hz => (mem_finSubM.mp hw₂).1 z (mem_sdiffM.mp hz).1) hfin_d2
  -- Show `cardM w₁ = cardM w₂` via direct piecewise bijection `w₁ ≃ w₂` (identity on `wstar`, `d2 ∘ d1⁻¹` on `w₁ \ wstar`)!
  let τ_d := compM (ordCollapseM (w₂ \ₘ wstar)) (invFuncM (ordCollapseM (w₁ \ₘ wstar)) (w₁ \ₘ wstar)) (w₁ \ₘ wstar)
  have hτ_bij : IsBijM τ_d (w₁ \ₘ wstar) (w₂ \ₘ wstar) :=
    isBijM_compM (isBijM_invFuncM hsp_d1.2.1) (hcard ▸ hsp_d2.2.1)
  have hτ_inc : ∀ x y : M, x ∈ₘ (w₁ \ₘ wstar) → y ∈ₘ (w₁ \ₘ wstar) → x ∈ₘ y → (τ_d ⬝ₘ x) ∈ₘ (τ_d ⬝ₘ y) := fun x y hx hy hxy => by
    obtain ⟨i, hi, rfl⟩ := hsp_d1.2.1.2 x hx
    obtain ⟨j, hj, rfl⟩ := hsp_d1.2.1.2 y hy
    have hij : i ∈ₘ j := (hsp_d1.2.2 i j hi hj).mpr hxy
    rw [appM_compM (isBijM_invFuncM hsp_d1.2.1).1.1 (hcard ▸ hsp_d2.2.1.1.1) hx,
        appM_compM (isBijM_invFuncM hsp_d1.2.1).1.1 (hcard ▸ hsp_d2.2.1.1.1) hy,
        appM_invFuncM_left hsp_d1.2.1 hi, appM_invFuncM_left hsp_d1.2.1 hj]
    exact (hsp_d2.2.2 i j (hcard ▸ hi) (hcard ▸ hj)).mp hij
  let τFn : M → M := fun a => open Classical in if a ∈ₘ wstar then a else (τ_d ⬝ₘ a)
  have hτFn_def : DefFn1 M τFn :=
    (((Def2.of_def1_left (Def1.mem_const wstar)).and Def2.eq).or
      ((Def2.of_def1_left (Def1.mem_const wstar).not).and (DefFn2.fix_left defFn2_appM τ_d))).iff_of_equiv fun a y => by
      dsimp only [τFn]; by_cases ha : a ∈ₘ wstar <;> simp [ha]
  have hτFn_ran : ∀ a : M, a ∈ₘ w₁ → τFn a ∈ₘ w₂ := fun a ha => by
    dsimp only [τFn]; split_ifs with h
    · exact hws₂ a h
    · exact (mem_sdiffM.mp (appM_mem hτ_bij.1.1 (mem_sdiffM.mpr ⟨ha, h⟩))).1
  let τ := mkFuncM w₁ hτFn_def
  have hτ_ws : ∀ a : M, a ∈ₘ wstar → (τ ⬝ₘ a) = a := fun a ha => by
    rw [appM_mkFuncM hτFn_def hτFn_ran (hws₁ a ha)]; dsimp only [τFn]; simp [ha]
  have hτ_diff : ∀ a : M, a ∈ₘ (w₁ \ₘ wstar) → (τ ⬝ₘ a) = (τ_d ⬝ₘ a) := fun a ha => by
    rw [appM_mkFuncM hτFn_def hτFn_ran (mem_sdiffM.mp ha).1]; dsimp only [τFn]; simp [(mem_sdiffM.mp ha).2]
  have hτ_all_inc : ∀ a b : M, a ∈ₘ w₁ → b ∈ₘ w₁ → a ∈ₘ b → (τ ⬝ₘ a) ∈ₘ (τ ⬝ₘ b) := fun a b ha hb hab => by
    by_cases ha' : a ∈ₘ wstar <;> by_cases hb' : b ∈ₘ wstar
    · rw [hτ_ws a ha', hτ_ws b hb']; exact hab
    · rw [hτ_ws a ha', hτ_diff b (mem_sdiffM.mpr ⟨hb, hb'⟩)]
      exact hinit₂ a _ ha' (appM_mem hτ_bij.1.1 (mem_sdiffM.mpr ⟨hb, hb'⟩))
    · exfalso
      have hba := hinit₁ b a hb' (mem_sdiffM.mpr ⟨ha, ha'⟩)
      exact mem_irreflM a ((isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 a ha)).1 b hba a hab)
    · rw [hτ_diff a (mem_sdiffM.mpr ⟨ha, ha'⟩), hτ_diff b (mem_sdiffM.mpr ⟨hb, hb'⟩)]
      exact hτ_inc a b (mem_sdiffM.mpr ⟨ha, ha'⟩) (mem_sdiffM.mpr ⟨hb, hb'⟩) hab
  have hτ_full_bij : IsBijM τ w₁ w₂ := by
    refine ⟨⟨isFuncM_mkFuncM hτFn_def hτFn_ran, fun a ha b hb heq => ?_⟩, fun y hy => ?_⟩
    · rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 a ha))
        (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 b hb)) with hlt | h | hgt
      · exact (mem_irreflM _ (heq ▸ hτ_all_inc a b ha hb hlt)).elim
      · exact h
      · exact (mem_irreflM _ (heq.symm ▸ hτ_all_inc b a hb ha hgt)).elim
    · by_cases hy' : y ∈ₘ wstar
      · exact ⟨y, hws₁ y hy', hτ_ws y hy'⟩
      · obtain ⟨x, hx, hxe⟩ := hτ_bij.2 y (mem_sdiffM.mpr ⟨hy, hy'⟩)
        exact ⟨x, (mem_sdiffM.mp hx).1, (hτ_diff x hx).trans hxe⟩
  have hcw12 : cardM w₁ = cardM w₂ := cardM_eq_iff.mpr ⟨τ, hτ_full_bij⟩
  set σ := compM (ordCollapseM w₂) (invFuncM (ordCollapseM w₁) w₁) w₁
  have hσ_bij : IsBijM σ w₁ w₂ := isBijM_compM (isBijM_invFuncM hsp₁.2.1) (hcw12 ▸ hsp₂.2.1)
  have hσ_inc : ∀ a b : M, a ∈ₘ w₁ → b ∈ₘ w₁ → a ∈ₘ b → (σ ⬝ₘ a) ∈ₘ (σ ⬝ₘ b) := fun a b ha hb hab => by
    obtain ⟨i, hi, rfl⟩ := hsp₁.2.1.2 a ha
    obtain ⟨j, hj, rfl⟩ := hsp₁.2.1.2 b hb
    have hij : i ∈ₘ j := (hsp₁.2.2 i j hi hj).mpr hab
    rw [appM_compM (isBijM_invFuncM hsp₁.2.1).1.1 (hcw12 ▸ hsp₂.2.1.1.1) ha,
        appM_compM (isBijM_invFuncM hsp₁.2.1).1.1 (hcw12 ▸ hsp₂.2.1.1.1) hb,
        appM_invFuncM_left hsp₁.2.1 hi, appM_invFuncM_left hsp₁.2.1 hj]
    exact (hsp₂.2.2 i j (hcw12 ▸ hi) (hcw12 ▸ hj)).mp hij
  -- By uniqueness of order-preserving bijections between subsets of `ω₁`, `σ = τ`!
  have hσ_eq_τ : σ = τ := by
    apply func_extM hσ_bij.1.1 hτ_full_bij.1.1
    by_contra hne
    push Not at hne
    have hD : Def1 M (fun x => x ∈ₘ w₁ ∧ (σ ⬝ₘ x) ≠ (τ ⬝ₘ x)) :=
      (Def1.mem_const w₁).and
        (((Definable.ex ((DefFn2.fix_left defFn2_appM σ).and (DefFn2.fix_left defFn2_appM τ))).iff_of_equiv fun xs =>
          ⟨fun ⟨_v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨σ ⬝ₘ xs 0, rfl, h.symm⟩⟩).not)
    obtain ⟨x₀, _, ⟨hx₀, hx₀ne⟩, hmin⟩ := ord_least hD (by
      obtain ⟨x, hx, h⟩ := hne; exact ⟨x, isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 x hx), hx, h⟩)
    rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₂).1 _ (appM_mem hσ_bij.1.1 hx₀)))
      (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₂).1 _ (appM_mem hτ_full_bij.1.1 hx₀))) with hlt | heq | hgt
    · obtain ⟨x', hx', hx'eq⟩ := hτ_full_bij.2 (σ ⬝ₘ x₀) (appM_mem hσ_bij.1.1 hx₀)
      have hx'lt : x' ∈ₘ x₀ := by
        rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 x' hx'))
          (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 x₀ hx₀)) with hl | he | hg
        · exact hl
        · exact (mem_irreflM _ (he ▸ hx'eq.symm ▸ hlt)).elim
        · exact (mem_irreflM _ ((isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₂).1 _ (appM_mem hτ_full_bij.1.1 hx'))).1 _ (hτ_all_inc x₀ x' hx₀ hx' hg) _ (hx'eq.symm ▸ hlt))).elim
      have heq' : (σ ⬝ₘ x') = (τ ⬝ₘ x') := by by_contra hn; exact hmin x' hx'lt ⟨hx', hn⟩
      exact mem_irreflM x₀ ((hσ_bij.1.2 x' hx' x₀ hx₀ (heq'.trans hx'eq)) ▸ hx'lt)
    · exact hx₀ne heq
    · obtain ⟨x', hx', hx'eq⟩ := hσ_bij.2 (τ ⬝ₘ x₀) (appM_mem hτ_full_bij.1.1 hx₀)
      have hx'lt : x' ∈ₘ x₀ := by
        rcases ord_trichotomy (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 x' hx'))
          (isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₁).1 x₀ hx₀)) with hl | he | hg
        · exact hl
        · exact (mem_irreflM _ (he ▸ hx'eq.symm ▸ hgt)).elim
        · exact (mem_irreflM _ ((isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₂).1 _ (appM_mem hσ_bij.1.1 hx'))).1 _ (hσ_inc x₀ x' hx₀ hx' hg) _ (hx'eq.symm ▸ hgt))).elim
      have heq' : (σ ⬝ₘ x') = (τ ⬝ₘ x') := by by_contra hn; exact hmin x' hx'lt ⟨hx', hn⟩
      exact mem_irreflM x₀ ((hτ_full_bij.1.2 x' hx' x₀ hx₀ (heq'.symm.trans hx'eq)) ▸ hx'lt)
  refine ⟨hσ_bij, hσ_inc, fun a ha => hσ_eq_τ.symm ▸ hτ_ws a ha, fun k hk => ?_⟩
  rw [hσ_eq_τ, hτ_diff _ (appM_mem hsp_d1.2.1.1.1 hk),
      appM_compM (isBijM_invFuncM hsp_d1.2.1).1.1 (hcard ▸ hsp_d2.2.1.1.1) (appM_mem hsp_d1.2.1.1.1 hk),
      appM_invFuncM_left hsp_d1.2.1 hk]

/-! ### 3. Stepwise Amalgamation (`sb_amalgamate_pair`) for `[Sh88]` Fact 2.5 -/

/-- Helper: `pushM` preserves `pleIter` and fixes `Mset N w*` whenever `σ` fixes `w*` pointwise. -/
private lemma pushM_props {α Q β w₁ w₂ wstar σ r₁ r₂ r₁' r₂' : M}
    (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α) (hβ_s : β ∈ₘ succOrdM α)
    (he1 : (iterEseq Q ⬝ₘ β) = natToM M 1)
    (hw₁ : w₁ ∈ₘ finSubM (succCardM (omegaM M))) (hw₂ : w₂ ∈ₘ finSubM (succCardM (omegaM M)))
    (hws₁ : wstar ⊆ₘ w₁) (hσ_bij : IsBijM σ w₁ w₂) (hσ_fix : ∀ a : M, a ∈ₘ wstar → (σ ⬝ₘ a) = a)
    (hr₁ : r₁ ∈ₘ (iterPseq Q ⬝ₘ β)) (hr₂ : r₂ ∈ₘ (iterPseq Q ⬝ₘ β))
    (hr₁' : r₁' ∈ₘ (iterPseq Q ⬝ₘ β)) (hr₂' : r₂' ∈ₘ (iterPseq Q ⬝ₘ β))
    (hr₁'_dom : domM r₁' ⊆ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₂)
    (hr₁'_spec : ∀ s : M, s ∈ₘ subLe2M w₁ →
      let t := imageM s (DefFn2.fix_left defFn2_appM σ)
      restrictSet r₁' (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ t) =
        pushCond (sbH (iterDseq Q ⬝ₘ β) ⬝ₘ opairM s t) (restrictSet r₁ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ s)))
    (hr₂'_spec : ∀ s : M, s ∈ₘ subLe2M w₁ →
      let t := imageM s (DefFn2.fix_left defFn2_appM σ)
      restrictSet r₂' (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ t) =
        pushCond (sbH (iterDseq Q ⬝ₘ β) ⬝ₘ opairM s t) (restrictSet r₂ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ s))) :
    (pleIter r₂ r₁ → pleIter r₂' r₁') ∧
    restrictSet r₁' (Mset (sbN (iterDseq Q ⬝ₘ β)) wstar) =
      restrictSet r₁ (Mset (sbN (iterDseq Q ⬝ₘ β)) wstar) := by
  set ω₁ := succCardM (omegaM M)
  set data := iterDseq Q ⬝ₘ β
  set N := sbN data
  set h := sbH data
  have hSB : IsSBStageDataM (iterPseq Q ⬝ₘ β) β data := hQ.2.2.2.2.1 β hβ he1
  have hN_fn := hSB.2.2.2.2.2.2.2.1
  have hh_bij := hSB.2.2.2.2.2.2.2.2.2.2.1
  have hh_id := hSB.2.2.2.2.2.2.2.2.2.2.2.1
  have hr₁f := ((hQ.2.2.2.2.2 β hβ_s r₁).mp hr₁).1
  have hr₂f := ((hQ.2.2.2.2.2 β hβ_s r₂).mp hr₂).1
  have hr₁'f := ((hQ.2.2.2.2.2 β hβ_s r₁').mp hr₁').1
  have hr₂'f := ((hQ.2.2.2.2.2 β hβ_s r₂').mp hr₂').1
  have hsurj_sub : ∀ t : M, t ∈ₘ subLe2M w₂ → ∃ s : M, s ∈ₘ subLe2M w₁ ∧ imageM s (DefFn2.fix_left defFn2_appM σ) = t := fun t ht => by
    rcases mem_subLe2M.mp ht with rfl | ⟨b, hb, rfl⟩ | ⟨b, hb, c, hc, rfl⟩
    · refine ⟨emptyM M, emptyM_mem_subLe2M w₁, extM fun y => by rw [mem_imageM]; exact ⟨fun ⟨a, ha, _⟩ => (notMem_emptyM a ha).elim, fun h => (notMem_emptyM y h).elim⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hσ_bij.2 b hb
      refine ⟨singM a, singM_mem_subLe2M ha, extM fun y => by rw [mem_imageM, mem_singM]; exact ⟨fun ⟨x, hx, he⟩ => he.symm.trans (by rw [mem_singM.mp hx]), fun hy => ⟨a, mem_singM.mpr rfl, hy.symm⟩⟩⟩
    · obtain ⟨a₁, ha₁, rfl⟩ := hσ_bij.2 b hb
      obtain ⟨a₂, ha₂, rfl⟩ := hσ_bij.2 c hc
      refine ⟨pairM a₁ a₂, pairM_mem_subLe2M ha₁ ha₂, extM fun y => by
        rw [mem_imageM, mem_pairM]
        exact ⟨fun ⟨x, hx, he⟩ => (mem_pairM.mp hx).elim (fun h' => Or.inl (he.symm.trans (by rw [h']))) (fun h' => Or.inr (he.symm.trans (by rw [h']))),
               fun hy => hy.elim (fun h' => ⟨a₁, mem_pairM.mpr (Or.inl rfl), h'.symm⟩) (fun h' => ⟨a₂, mem_pairM.mpr (Or.inr rfl), h'.symm⟩)⟩⟩
  constructor
  · intro hle
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · rcases mem_Mset.mp (hr₁'_dom γ hγ) with ⟨t, ht, hγt⟩
      obtain ⟨s, hs, rfl⟩ := hsurj_sub t ht
      have hts_sub : imageM s (DefFn2.fix_left defFn2_appM σ) ∈ₘ subLe2M ω₁ := subLe2M_mono (mem_finSubM.mp hw₂).1 ht
      have hs_ω := subLe2M_mono (mem_finSubM.mp hw₁).1 hs
      have hcard_st : cardM s = cardM (imageM s (DefFn2.fix_left defFn2_appM σ)) := by
        have hs_sub : s ⊆ₘ w₁ := fun z hz => by
          rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · exact (notMem_emptyM z hz).elim
          · exact (mem_singM.mp hz) ▸ ha
          · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
        have hfn : IsFuncM (restrictM σ s) s (imageM s (DefFn2.fix_left defFn2_appM σ)) := by
          have h1 := isFuncM_restrict hσ_bij.1.1 hs_sub
          exact ⟨fun q hq => by rcases mem_prodM.mp (h1.1 q hq) with ⟨a, ha, y, _, rfl⟩; have he := (appM_eq_of_mem h1 hq).symm.trans (appM_restrict hσ_bij.1.1 hs_sub ha); exact opairM_mem_prodM.mpr ⟨ha, (mem_imageM _).mpr ⟨a, ha, he.symm⟩⟩,
            fun a ha => by obtain ⟨y, _, hay, hu⟩ := h1.2 a ha; have he := (appM_eq_of_mem h1 hay).symm.trans (appM_restrict hσ_bij.1.1 hs_sub ha); exact ⟨y, (mem_imageM _).mpr ⟨a, ha, he.symm⟩, hay, hu⟩⟩
        refine cardM_eq_iff.mpr ⟨restrictM σ s, ⟨hfn, fun a ha b hb heq => by rw [appM_restrict hσ_bij.1.1 hs_sub ha, appM_restrict hσ_bij.1.1 hs_sub hb] at heq; exact hσ_bij.1.2 a (hs_sub a ha) b (hs_sub b hb) heq⟩,
          fun y hy => by rcases (mem_imageM _).mp hy with ⟨a, ha, rfl⟩; exact ⟨a, ha, appM_restrict hσ_bij.1.1 hs_sub ha⟩⟩
      have hbij := (hh_bij s _ hs_ω hts_sub hcard_st).1
      have hNt_β : (N ⬝ₘ imageM s (DefFn2.fix_left defFn2_appM σ)) ⊆ₘ β := mem_powersetM.mp (appM_mem hN_fn hts_sub)
      have hple_s := pushCond_pleIter (restrictSet_mem_finPartFunsM hr₂f) (restrictSet_mem_finPartFunsM hr₁f)
        hbij.1 (by rw [domM_restrictSet hr₂f]; exact fun z hz => (mem_interM.mp hz).2) hNt_β
        (pleIter_restrictSet_mono (X := N ⬝ₘ s) hr₂f hr₁f hle)
      rw [← hr₁'_spec s hs, ← hr₂'_spec s hs] at hple_s
      have hγin : γ ∈ₘ domM (restrictSet r₁' (N ⬝ₘ imageM s (DefFn2.fix_left defFn2_appM σ))) := by
        rw [domM_restrictSet hr₁'f]; exact mem_interM.mpr ⟨hγ, hγt⟩
      have hγin2 := hple_s.1 γ hγin
      rw [domM_restrictSet hr₂'f] at hγin2; exact (mem_interM.mp hγin2).1
    · rcases mem_Mset.mp (hr₁'_dom γ hγ) with ⟨t, ht, hγt⟩
      obtain ⟨s, hs, rfl⟩ := hsurj_sub t ht
      have hts_sub : imageM s (DefFn2.fix_left defFn2_appM σ) ∈ₘ subLe2M ω₁ := subLe2M_mono (mem_finSubM.mp hw₂).1 ht
      have hs_ω := subLe2M_mono (mem_finSubM.mp hw₁).1 hs
      have hcard_st : cardM s = cardM (imageM s (DefFn2.fix_left defFn2_appM σ)) := by
        have hs_sub : s ⊆ₘ w₁ := fun z hz => by
          rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · exact (notMem_emptyM z hz).elim
          · exact (mem_singM.mp hz) ▸ ha
          · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
        have hfn : IsFuncM (restrictM σ s) s (imageM s (DefFn2.fix_left defFn2_appM σ)) := by
          have h1 := isFuncM_restrict hσ_bij.1.1 hs_sub
          exact ⟨fun q hq => by rcases mem_prodM.mp (h1.1 q hq) with ⟨a, ha, y, _, rfl⟩; have he := (appM_eq_of_mem h1 hq).symm.trans (appM_restrict hσ_bij.1.1 hs_sub ha); exact opairM_mem_prodM.mpr ⟨ha, (mem_imageM _).mpr ⟨a, ha, he.symm⟩⟩,
            fun a ha => by obtain ⟨y, _, hay, hu⟩ := h1.2 a ha; have he := (appM_eq_of_mem h1 hay).symm.trans (appM_restrict hσ_bij.1.1 hs_sub ha); exact ⟨y, (mem_imageM _).mpr ⟨a, ha, he.symm⟩, hay, hu⟩⟩
        refine cardM_eq_iff.mpr ⟨restrictM σ s, ⟨hfn, fun a ha b hb heq => by rw [appM_restrict hσ_bij.1.1 hs_sub ha, appM_restrict hσ_bij.1.1 hs_sub hb] at heq; exact hσ_bij.1.2 a (hs_sub a ha) b (hs_sub b hb) heq⟩,
          fun y hy => by rcases (mem_imageM _).mp hy with ⟨a, ha, rfl⟩; exact ⟨a, ha, appM_restrict hσ_bij.1.1 hs_sub ha⟩⟩
      have hbij := (hh_bij s _ hs_ω hts_sub hcard_st).1
      have hNt_β : (N ⬝ₘ imageM s (DefFn2.fix_left defFn2_appM σ)) ⊆ₘ β := mem_powersetM.mp (appM_mem hN_fn hts_sub)
      have hple_s := pushCond_pleIter (restrictSet_mem_finPartFunsM hr₂f) (restrictSet_mem_finPartFunsM hr₁f)
        hbij.1 (by rw [domM_restrictSet hr₂f]; exact fun z hz => (mem_interM.mp hz).2) hNt_β
        (pleIter_restrictSet_mono (X := N ⬝ₘ s) hr₂f hr₁f hle)
      rw [← hr₁'_spec s hs, ← hr₂'_spec s hs] at hple_s
      have hγin : γ ∈ₘ domM (restrictSet r₁' (N ⬝ₘ imageM s (DefFn2.fix_left defFn2_appM σ))) := by
        rw [domM_restrictSet hr₁'f]; exact mem_interM.mpr ⟨hγ, hγt⟩
      have hγin2 := hple_s.1 γ hγin
      rw [domM_restrictSet hr₂'f] at hγin2
      have hsub := hple_s.2 γ hγin
      rwa [appM_restrictSet hr₁'f hγ hγt, appM_restrictSet hr₂'f (mem_interM.mp hγin2).1 hγt] at hsub
  · -- Agreement on `Mset N wstar`!
    apply extM; intro z
    rw [mem_restrictSet, mem_restrictSet]
    have hfix_s : ∀ s : M, s ∈ₘ subLe2M wstar → imageM s (DefFn2.fix_left defFn2_appM σ) = s := fun s hs => extM fun y => by
      rw [mem_imageM]
      have hs_sub : s ⊆ₘ wstar := fun x hx => by
        rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · exact (notMem_emptyM x hx).elim
        · exact (mem_singM.mp hx) ▸ ha
        · rcases mem_pairM.mp hx with rfl | rfl <;> assumption
      exact ⟨fun ⟨x, hx, he⟩ => by rw [← he, hσ_fix x (hs_sub x hx)]; exact hx,
             fun hy => ⟨y, hy, hσ_fix y (hs_sub y hy)⟩⟩
    have hfix_rest : ∀ s : M, s ∈ₘ subLe2M wstar → restrictSet r₁' (N ⬝ₘ s) = restrictSet r₁ (N ⬝ₘ s) := fun s hs => by
      have h1 := hr₁'_spec s (subLe2M_mono hws₁ hs)
      rw [hfix_s s hs] at h1
      rw [h1]
      exact pushCond_id (restrictSet_mem_finPartFunsM hr₁f)
        (by rw [domM_restrictSet hr₁f]; exact fun a ha => (mem_interM.mp ha).2)
        (hh_id s (subLe2M_mono (subM_trans hws₁ (mem_finSubM.mp hw₁).1) hs))
    constructor
    · rintro ⟨hz1, hzm⟩
      rcases mem_Mset.mp hzm with ⟨s, hs, hzs⟩
      have hmem : z ∈ₘ restrictSet r₁' (N ⬝ₘ s) := mem_restrictSet.mpr ⟨hz1, hzs⟩
      rw [hfix_rest s hs] at hmem
      exact ⟨(mem_restrictSet.mp hmem).1, hzm⟩
    · rintro ⟨hz1, hzm⟩
      rcases mem_Mset.mp hzm with ⟨s, hs, hzs⟩
      have hmem : z ∈ₘ restrictSet r₁ (N ⬝ₘ s) := mem_restrictSet.mpr ⟨hz1, hzs⟩
      rw [← hfix_rest s hs] at hmem
      exact ⟨(mem_restrictSet.mp hmem).1, hzm⟩

/-- **Core amalgamation lemma for `[Sh88]` Fact 2.5**: given two isomorphic-support conditions
`p₁, p₂ ∈ P_{β+1}` whose pullbacks `p^b₁, p^b₂ ∈ P_{β₁}` have a common extension `q ∈ P_{β₁}`,
builds a common extension `u' ∈ P_{β+1}` of `p₁` and `p₂` via stepwise 2-element `unionFinConds`. -/
lemma sb_amalgamate_pair {α Q β β₀ β₁ p₁ p₂ w₁ w₂ wstar w₀ σ₁₀ σ₂₀ q : M}
    (hQ : IsShelahIterM α Q) (hβ : β ∈ₘ α) (hβ_s : β ∈ₘ succOrdM α)
    (hsβ : succOrdM β ∈ₘ succOrdM α) (he1 : (iterEseq Q ⬝ₘ β) = natToM M 1)
    (hβ₀_lt : β₀ ∈ₘ β) (hβ₁_lt : β₁ ∈ₘ β) (_hβ₀_sub_β₁ : β₀ ⊆ₘ β₁)
    (hp₁ : p₁ ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) (hp₂ : p₂ ∈ₘ (iterPseq Q ⬝ₘ succOrdM β))
    (hw₁ : w₁ ∈ₘ finSubM (succCardM (omegaM M))) (hw₂ : w₂ ∈ₘ finSubM (succCardM (omegaM M)))
    (hw₀ : w₀ ∈ₘ finSubM (succCardM (omegaM M)))
    (hws₁ : wstar ⊆ₘ w₁) (hws₂ : wstar ⊆ₘ w₂) (hws₀ : wstar ⊆ₘ w₀)
    (hinit₁ : ∀ a b : M, a ∈ₘ wstar → b ∈ₘ (w₁ \ₘ wstar) → a ∈ₘ b)
    (hinit₂ : ∀ a b : M, a ∈ₘ wstar → b ∈ₘ (w₂ \ₘ wstar) → a ∈ₘ b)
    (hinit₀ : ∀ a b : M, a ∈ₘ wstar → b ∈ₘ (w₀ \ₘ wstar) → a ∈ₘ b)
    (hsep12 : ∀ a b : M, a ∈ₘ w₁ → b ∈ₘ (w₂ \ₘ wstar) → a ∈ₘ b)
    (hcard10 : cardM (w₁ \ₘ wstar) = cardM (w₀ \ₘ wstar))
    (hcard20 : cardM (w₂ \ₘ wstar) = cardM (w₀ \ₘ wstar))
    (hσ₁₀_eq : σ₁₀ = compM (ordCollapseM w₀) (invFuncM (ordCollapseM w₁) w₁) w₁)
    (hσ₂₀_eq : σ₂₀ = compM (ordCollapseM w₀) (invFuncM (ordCollapseM w₂) w₂) w₂)
    (hM_β₀_1 : ∀ γ : M, γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₁ → γ ∈ₘ β₀ → γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) wstar)
    (hM_β₀_2 : ∀ γ : M, γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₂ → γ ∈ₘ β₀ → γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) wstar)
    (hM_β₀_0 : ∀ γ : M, γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₀ → γ ∈ₘ β₀ → γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) wstar)
    (hM_sub_β₁ : Mset (sbN (iterDseq Q ⬝ₘ β)) w₀ ⊆ₘ β₁)
    (hsupp₁ : ∀ γ : M, γ ∈ₘ domM (restrictSet p₁ β) →
      (γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₁ ↔ ∃ s : M, s ∈ₘ subLe2M (succCardM (omegaM M)) ∧ γ ∈ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ s)))
    (hsupp₂ : ∀ γ : M, γ ∈ₘ domM (restrictSet p₂ β) →
      (γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₂ ↔ ∃ s : M, s ∈ₘ subLe2M (succCardM (omegaM M)) ∧ γ ∈ₘ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ s)))
    (hdisj_out : ∀ γ : M, γ ∈ₘ domM (restrictSet p₁ β) → γ ∈ₘ domM (restrictSet p₂ β) →
      ¬ (γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₁) → ¬ (γ ∈ₘ Mset (sbN (iterDseq Q ⬝ₘ β)) w₂) → γ ∈ₘ β₀)
    (hpβ₁_sub : β ∈ₘ domM p₁ → (p₁ ⬝ₘ β) ⊆ₘ w₁)
    (hpβ₂_sub : β ∈ₘ domM p₂ → (p₂ ⬝ₘ β) ⊆ₘ w₂)
    (hpβ_dom_iff : β ∈ₘ domM p₁ ↔ β ∈ₘ domM p₂)
    (hpβ_root : β ∈ₘ domM p₁ → ((p₁ ⬝ₘ β) ∩ₘ wstar) = ((p₂ ⬝ₘ β) ∩ₘ wstar))
    (hpβ_idx : β ∈ₘ domM p₁ → ∀ k : M, k ∈ₘ cardM (w₁ \ₘ wstar) →
      (ordCollapseM (w₁ \ₘ wstar) ⬝ₘ k ∈ₘ (p₁ ⬝ₘ β) ↔ ordCollapseM (w₂ \ₘ wstar) ⬝ₘ k ∈ₘ (p₂ ⬝ₘ β)))
    {pb₁ pb₂ : M}
    (hpb₁P : pb₁ ∈ₘ (iterPseq Q ⬝ₘ β)) (hpb₂P : pb₂ ∈ₘ (iterPseq Q ⬝ₘ β))
    (hM_ws_sub : Mset (sbN (iterDseq Q ⬝ₘ β)) wstar ⊆ₘ β₀)
    (hθ_above_β₀ : ∀ b : M, b ∈ₘ ((w₁ \ₘ wstar) ∪ₘ (w₂ \ₘ wstar)) → β₀ ∈ₘ (sbTheta (iterDseq Q ⬝ₘ β) ⬝ₘ b))
    (hpb₁_spec : ∀ s : M, s ∈ₘ subLe2M w₁ →
      let t := imageM s (DefFn2.fix_left defFn2_appM σ₁₀)
      restrictSet pb₁ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ t) =
        pushCond (sbH (iterDseq Q ⬝ₘ β) ⬝ₘ opairM s t) (restrictSet (restrictSet p₁ β) (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ s)))
    (hpb₂_spec : ∀ s : M, s ∈ₘ subLe2M w₂ →
      let t := imageM s (DefFn2.fix_left defFn2_appM σ₂₀)
      restrictSet pb₂ (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ t) =
        pushCond (sbH (iterDseq Q ⬝ₘ β) ⬝ₘ opairM s t) (restrictSet (restrictSet p₂ β) (sbN (iterDseq Q ⬝ₘ β) ⬝ₘ s)))
    (hq : q ∈ₘ (iterPseq Q ⬝ₘ β₁))
    (hq_pb₁ : pleIter q pb₁) (hq_pb₂ : pleIter q pb₂)
    (hq_bot₁ : pleIter q (restrictSet p₁ β₀)) (hq_bot₂ : pleIter q (restrictSet p₂ β₀)) :
    compat (mkIterPoset hQ hsβ) p₁ p₂ := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  set data := iterDseq Q ⬝ₘ β
  set D := sbD data
  set e₁ := sbE1 data
  set e₂ := sbE2 data
  set θ := sbTheta data
  set N := sbN data
  set h := sbH data
  set rB := sbR data
  have hSB : IsSBStageDataM (iterPseq Q ⬝ₘ β) β data := hQ.2.2.2.2.1 β hβ he1
  have hβ_lim := hSB.1
  have hN_fn := hSB.2.2.2.2.2.2.2.1
  have hN_inter := hSB.2.2.2.2.2.2.2.2.2.1
  have hh_bij := hSB.2.2.2.2.2.2.2.2.2.2.1
  have hh_id := hSB.2.2.2.2.2.2.2.2.2.2.2.1
  have hh_comp := hSB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh_compat := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh_θ := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrest_cl := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpush_cl := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD_push := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAmalg := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hω₁_ord : IsOrdinalM ω₁ := (succCardM_spec (omegaM_isCardinal (M := M))).1.1
  have hβ₁_s : β₁ ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr (hQ.1.1 β hβ β₁ hβ₁_lt))
  have hβ₀_s : β₀ ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr (hQ.1.1 β hβ β₀ hβ₀_lt))
  have hβ₁_sub_β : β₁ ⊆ₘ β := (isOrdinalM_mem hQ.1 hβ).1 β₁ hβ₁_lt
  have hβ₀_sub_β : β₀ ⊆ₘ β := (isOrdinalM_mem hQ.1 hβ).1 β₀ hβ₀_lt
  have hqP : q ∈ₘ (iterPseq Q ⬝ₘ β) := iter_sub_mono hQ hβ₁_s hβ_s hβ₁_sub_β hq
  have hqf := ((hQ.2.2.2.2.2 β hβ_s q).mp hqP).1
  set p₁' := restrictSet p₁ β
  set p₂' := restrictSet p₂ β
  have hp₁'P : p₁' ∈ₘ (iterPseq Q ⬝ₘ β) := restrictSet_ord_mem_iter hQ hβ_s hsβ (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hp₁
  have hp₂'P : p₂' ∈ₘ (iterPseq Q ⬝ₘ β) := restrictSet_ord_mem_iter hQ hβ_s hsβ (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hp₂
  have hp₁f := ((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).1
  have hp₂f := ((hQ.2.2.2.2.2 (succOrdM β) hsβ p₂).mp hp₂).1
  have hp₁'f := ((hQ.2.2.2.2.2 β hβ_s p₁').mp hp₁'P).1
  have hp₂'f := ((hQ.2.2.2.2.2 β hβ_s p₂').mp hp₂'P).1
  -- Build `q₀ := q ↾ M(w₀) ∈ P_β`, `q_bot := q ↾ β₀ ∈ P_β`, and pullbacks `pc₁, pc₂ ∈ P_β`!
  set q₀ := restrictSet q (Mset N w₀)
  have hq₀P : q₀ ∈ₘ (iterPseq Q ⬝ₘ β) := restrictSet_Mset_mem_iter hQ hβ hβ_s he1 hw₀ hqP
  have hq₀f := ((hQ.2.2.2.2.2 β hβ_s q₀).mp hq₀P).1
  set q_bot := restrictSet q β₀
  have hq_botP : q_bot ∈ₘ (iterPseq Q ⬝ₘ β) :=
    iter_sub_mono hQ hβ₀_s hβ_s hβ₀_sub_β (restrictSet_ord_mem_iter hQ hβ₀_s hβ_s hβ₀_sub_β hqP)
  have hq_botf := ((hQ.2.2.2.2.2 β hβ_s q_bot).mp hq_botP).1
  -- Inverse bijections `σ₀₁ : w₀ ≃ w₁` and `σ₀₂ : w₀ ≃ w₂`!
  have hσ₁₀ := ordIsoFin_fixes_init hw₁ hw₀ hws₁ hws₀ hinit₁ hinit₀ hcard10
  have hσ₂₀ := ordIsoFin_fixes_init hw₂ hw₀ hws₂ hws₀ hinit₂ hinit₀ hcard20
  have hσ₀₁ := ordIsoFin_fixes_init hw₀ hw₁ hws₀ hws₁ hinit₀ hinit₁ hcard10.symm
  have hσ₀₂ := ordIsoFin_fixes_init hw₀ hw₂ hws₀ hws₂ hinit₀ hinit₂ hcard20.symm
  set σ₀₁ := compM (ordCollapseM w₁) (invFuncM (ordCollapseM w₀) w₀) w₀
  set σ₀₂ := compM (ordCollapseM w₂) (invFuncM (ordCollapseM w₀) w₀) w₀
  obtain ⟨pc₁, hpc₁P, hpc₁_dom, hpc₁_spec⟩ := exists_pushM hQ hβ hβ_s he1 hw₀ hw₁ hσ₀₁.1 hσ₀₁.2.1 hq₀P
    (by rw [domM_restrictSet hqf]; exact fun z hz => (mem_interM.mp hz).2)
  obtain ⟨pc₂, hpc₂P, hpc₂_dom, hpc₂_spec⟩ := exists_pushM hQ hβ hβ_s he1 hw₀ hw₂ hσ₀₂.1 hσ₀₂.2.1 hq₀P
    (by rw [domM_restrictSet hqf]; exact fun z hz => (mem_interM.mp hz).2)
  have hpc₁f := ((hQ.2.2.2.2.2 β hβ_s pc₁).mp hpc₁P).1
  have hpc₂f := ((hQ.2.2.2.2.2 β hβ_s pc₂).mp hpc₂P).1
  -- Helper: `σ₀₁ ∘ σ₁₀ = id` on `w₁` and `σ₀₂ ∘ σ₂₀ = id` on `w₂`!
  have hσ_inv1 : ∀ a : M, a ∈ₘ w₁ → (σ₀₁ ⬝ₘ (σ₁₀ ⬝ₘ a)) = a := fun a ha => by
    have hsp₁ := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw₁).1 (mem_finSubM.mp hw₁).2
    have hsp₀ := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw₀).1 (mem_finSubM.mp hw₀).2
    have hcw : cardM w₁ = cardM w₀ := cardM_eq_iff.mpr ⟨σ₁₀, hσ₁₀_eq ▸ hσ₁₀.1⟩
    obtain ⟨i, hi, rfl⟩ := hsp₁.2.1.2 a ha
    rw [hσ₁₀_eq, appM_compM (isBijM_invFuncM hsp₁.2.1).1.1 (hcw ▸ hsp₀.2.1.1.1) ha, appM_invFuncM_left hsp₁.2.1 hi]
    dsimp only [σ₀₁]
    rw [appM_compM (isBijM_invFuncM hsp₀.2.1).1.1 (hcw.symm ▸ hsp₁.2.1.1.1) (appM_mem hsp₀.2.1.1.1 (hcw ▸ hi)),
        appM_invFuncM_left hsp₀.2.1 (hcw ▸ hi)]
  have hσ_inv2 : ∀ a : M, a ∈ₘ w₂ → (σ₀₂ ⬝ₘ (σ₂₀ ⬝ₘ a)) = a := fun a ha => by
    have hsp₂ := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw₂).1 (mem_finSubM.mp hw₂).2
    have hsp₀ := ordCollapseM_fin_dom hω₁_ord (mem_finSubM.mp hw₀).1 (mem_finSubM.mp hw₀).2
    have hcw : cardM w₂ = cardM w₀ := cardM_eq_iff.mpr ⟨σ₂₀, hσ₂₀_eq ▸ hσ₂₀.1⟩
    obtain ⟨i, hi, rfl⟩ := hsp₂.2.1.2 a ha
    rw [hσ₂₀_eq, appM_compM (isBijM_invFuncM hsp₂.2.1).1.1 (hcw ▸ hsp₀.2.1.1.1) ha, appM_invFuncM_left hsp₂.2.1 hi]
    dsimp only [σ₀₂]
    rw [appM_compM (isBijM_invFuncM hsp₀.2.1).1.1 (hcw.symm ▸ hsp₂.2.1.1.1) (appM_mem hsp₀.2.1.1.1 (hcw ▸ hi)),
        appM_invFuncM_left hsp₀.2.1 (hcw ▸ hi)]
  -- Show `pleIter pc₁ (p₁' ↾ M(w₁))` and `pleIter pc₂ (p₂' ↾ M(w₂))`!
  have hpc_ge : ∀ (w σ_f σ_b p' pb pc : M),
      w ∈ₘ finSubM ω₁ → IsBijM σ_f w w₀ → IsBijM σ_b w₀ w →
      (∀ a : M, a ∈ₘ w → (σ_b ⬝ₘ (σ_f ⬝ₘ a)) = a) →
      p' ∈ₘ (iterPseq Q ⬝ₘ β) → pb ∈ₘ (iterPseq Q ⬝ₘ β) → pc ∈ₘ (iterPseq Q ⬝ₘ β) →
      pleIter q pb →
      (∀ s : M, s ∈ₘ subLe2M w →
        let t := imageM s (DefFn2.fix_left defFn2_appM σ_f)
        restrictSet pb (N ⬝ₘ t) = pushCond (h ⬝ₘ opairM s t) (restrictSet p' (N ⬝ₘ s))) →
      (∀ t : M, t ∈ₘ subLe2M w₀ →
        let s := imageM t (DefFn2.fix_left defFn2_appM σ_b)
        restrictSet pc (N ⬝ₘ s) = pushCond (h ⬝ₘ opairM t s) (restrictSet q₀ (N ⬝ₘ t))) →
      pleIter pc (restrictSet p' (Mset N w)) := by
    intro w σ_f σ_b p' pb pc hw hsf hsb hinv hp'P hpbP hpcP hqpb hpb_sp hpc_sp
    have hp'f := ((hQ.2.2.2.2.2 β hβ_s p').mp hp'P).1
    have hpbf := ((hQ.2.2.2.2.2 β hβ_s pb).mp hpbP).1
    have hpcf := ((hQ.2.2.2.2.2 β hβ_s pc).mp hpcP).1
    have hper_s : ∀ s : M, s ∈ₘ subLe2M w → pleIter (restrictSet pc (N ⬝ₘ s)) (restrictSet p' (N ⬝ₘ s)) := fun s hs => by
      let t := imageM s (DefFn2.fix_left defFn2_appM σ_f)
      have hs_sub : s ⊆ₘ w := fun z hz => by
        rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · exact (notMem_emptyM z hz).elim
        · exact (mem_singM.mp hz) ▸ ha
        · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
      have ht_sub : t ∈ₘ subLe2M w₀ := by
        rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · have : t = emptyM M := extM fun y => by dsimp only [t]; rw [mem_imageM]; exact ⟨fun ⟨x, hx, _⟩ => (notMem_emptyM x hx).elim, fun h' => (notMem_emptyM y h').elim⟩
          rw [this]; exact emptyM_mem_subLe2M w₀
        · have : t = singM (σ_f ⬝ₘ a) := extM fun y => by dsimp only [t]; rw [mem_imageM, mem_singM]; exact ⟨fun ⟨x, hx, he⟩ => he.symm.trans (by rw [mem_singM.mp hx]), fun hy => ⟨a, mem_singM.mpr rfl, hy.symm⟩⟩
          rw [this]; exact singM_mem_subLe2M (appM_mem hsf.1.1 ha)
        · have : t = pairM (σ_f ⬝ₘ a) (σ_f ⬝ₘ b) := extM fun y => by dsimp only [t]; rw [mem_imageM, mem_pairM]; exact ⟨fun ⟨x, hx, he⟩ => (mem_pairM.mp hx).elim (fun h' => Or.inl (he.symm.trans (by rw [h']))) (fun h' => Or.inr (he.symm.trans (by rw [h']))), fun hy => hy.elim (fun h' => ⟨a, mem_pairM.mpr (Or.inl rfl), h'.symm⟩) (fun h' => ⟨b, mem_pairM.mpr (Or.inr rfl), h'.symm⟩)⟩
          rw [this]; exact pairM_mem_subLe2M (appM_mem hsf.1.1 ha) (appM_mem hsf.1.1 hb)
      have hback : imageM t (DefFn2.fix_left defFn2_appM σ_b) = s := extM fun y => by
        rw [mem_imageM]
        constructor
        · rintro ⟨x, hx, rfl⟩; rcases (mem_imageM _).mp hx with ⟨a, ha, rfl⟩; rw [hinv a (hs_sub a ha)]; exact ha
        · intro hy; exact ⟨σ_f ⬝ₘ y, (mem_imageM _).mpr ⟨y, hy, rfl⟩, hinv y (hs_sub y hy)⟩
      have hcard_st : cardM s = cardM t := by
        have hfn : IsFuncM (restrictM σ_f s) s t := by
          have h1 := isFuncM_restrict hsf.1.1 hs_sub
          exact ⟨fun q hq => by rcases mem_prodM.mp (h1.1 q hq) with ⟨a, ha, y, _, rfl⟩; have he := (appM_eq_of_mem h1 hq).symm.trans (appM_restrict hsf.1.1 hs_sub ha); exact opairM_mem_prodM.mpr ⟨ha, (mem_imageM _).mpr ⟨a, ha, he.symm⟩⟩,
            fun a ha => by obtain ⟨y, _, hay, hu⟩ := h1.2 a ha; have he := (appM_eq_of_mem h1 hay).symm.trans (appM_restrict hsf.1.1 hs_sub ha); exact ⟨y, (mem_imageM _).mpr ⟨a, ha, he.symm⟩, hay, hu⟩⟩
        exact cardM_eq_iff.mpr ⟨restrictM σ_f s, ⟨hfn, fun a ha b hb heq => by rw [appM_restrict hsf.1.1 hs_sub ha, appM_restrict hsf.1.1 hs_sub hb] at heq; exact hsf.1.2 a (hs_sub a ha) b (hs_sub b hb) heq⟩,
          fun y hy => by rcases (mem_imageM _).mp hy with ⟨a, ha, rfl⟩; exact ⟨a, ha, appM_restrict hsf.1.1 hs_sub ha⟩⟩
      have hs_ω := subLe2M_mono (mem_finSubM.mp hw).1 hs
      have ht_ω := subLe2M_mono (mem_finSubM.mp hw₀).1 ht_sub
      have hbij_ts := (hh_bij t s ht_ω hs_ω hcard_st.symm).1
      have hNs_β : (N ⬝ₘ s) ⊆ₘ β := mem_powersetM.mp (appM_mem hN_fn hs_ω)
      have hq₀_t : restrictSet q₀ (N ⬝ₘ t) = restrictSet q (N ⬝ₘ t) := by
        dsimp only [q₀]; rw [restrictSet_restrictSet]; congr 1
        exact extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨mem_Mset.mpr ⟨t, ht_sub, hz⟩, hz⟩⟩
      have hple_t : pleIter (restrictSet q₀ (N ⬝ₘ t)) (restrictSet pb (N ⬝ₘ t)) := by
        rw [hq₀_t]; exact pleIter_restrictSet_mono (X := N ⬝ₘ t) hqf hpbf hqpb
      have hpush := pushCond_pleIter (restrictSet_mem_finPartFunsM hq₀f) (restrictSet_mem_finPartFunsM hpbf)
        hbij_ts.1 (by rw [domM_restrictSet hq₀f]; exact fun z hz => (mem_interM.mp hz).2) hNs_β hple_t
      have hpc_eq := hpc_sp t ht_sub
      rw [hback] at hpc_eq
      rw [← hpc_eq, hpb_sp s hs] at hpush
      have hback_cond : pushCond (h ⬝ₘ opairM t s) (pushCond (h ⬝ₘ opairM s t) (restrictSet p' (N ⬝ₘ s))) =
          restrictSet p' (N ⬝ₘ s) := by
        rw [pushCond_comp (restrictSet_mem_finPartFunsM hp'f) (by rw [domM_restrictSet hp'f]; exact fun z hz => (mem_interM.mp hz).2)
              (fun a ha => hh_comp s t s hs_ω ht_ω hs_ω hcard_st hcard_st.symm a ha)]
        exact pushCond_id (restrictSet_mem_finPartFunsM hp'f) (by rw [domM_restrictSet hp'f]; exact fun z hz => (mem_interM.mp hz).2)
          (hh_id s hs_ω)
      rwa [hback_cond] at hpush
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · rw [domM_restrictSet hp'f] at hγ
      rcases mem_Mset.mp (mem_interM.mp hγ).2 with ⟨s, hs, hγs⟩
      have h1 := (hper_s s hs).1 γ (by rw [domM_restrictSet hp'f]; exact mem_interM.mpr ⟨(mem_interM.mp hγ).1, hγs⟩)
      rw [domM_restrictSet hpcf] at h1; exact (mem_interM.mp h1).1
    · rw [domM_restrictSet hp'f] at hγ
      rcases mem_interM.mp hγ with ⟨hγp', hγM⟩
      rcases mem_Mset.mp hγM with ⟨s, hs, hγs⟩
      have hγin : γ ∈ₘ domM (restrictSet p' (N ⬝ₘ s)) := by rw [domM_restrictSet hp'f]; exact mem_interM.mpr ⟨hγp', hγs⟩
      have h1 := (hper_s s hs).1 γ hγin
      have h2 := (hper_s s hs).2 γ hγin
      rw [domM_restrictSet hpcf] at h1
      rw [appM_restrictSet hp'f hγp' hγM]
      rwa [appM_restrictSet hp'f hγp' hγs, appM_restrictSet hpcf (mem_interM.mp h1).1 hγs] at h2
  have hpc₁_ge : pleIter pc₁ (restrictSet p₁' (Mset N w₁)) :=
    hpc_ge w₁ σ₁₀ σ₀₁ p₁' pb₁ pc₁ hw₁ (hσ₁₀_eq ▸ hσ₁₀.1) hσ₀₁.1 hσ_inv1 hp₁'P hpb₁P hpc₁P hq_pb₁ hpb₁_spec hpc₁_spec
  have hpc₂_ge : pleIter pc₂ (restrictSet p₂' (Mset N w₂)) :=
    hpc_ge w₂ σ₂₀ σ₀₂ p₂' pb₂ pc₂ hw₂ (hσ₂₀_eq ▸ hσ₂₀.1) hσ₀₂.1 hσ_inv2 hp₂'P hpb₂P hpc₂P hq_pb₂ hpb₂_spec hpc₂_spec
  -- Agreement on `Mset N wstar`: `pc₁ ↾ M(wstar) = q₀ ↾ M(wstar) = q_bot ↾ M(wstar) = pc₂ ↾ M(wstar)`!
  have hpc₁_ws : restrictSet pc₁ (Mset N wstar) = restrictSet q₀ (Mset N wstar) :=
    (pushM_props hQ hβ hβ_s he1 hw₀ hw₁ hws₀ hσ₀₁.1 hσ₀₁.2.2.1 hq₀P hq₀P hpc₁P hpc₁P hpc₁_dom hpc₁_spec hpc₁_spec).2
  have hpc₂_ws : restrictSet pc₂ (Mset N wstar) = restrictSet q₀ (Mset N wstar) :=
    (pushM_props hQ hβ hβ_s he1 hw₀ hw₂ hws₀ hσ₀₂.1 hσ₀₂.2.2.1 hq₀P hq₀P hpc₂P hpc₂P hpc₂_dom hpc₂_spec hpc₂_spec).2
  have hq₀_ws : restrictSet q₀ (Mset N wstar) = restrictSet q_bot (Mset N wstar) := by
    dsimp only [q₀, q_bot]; rw [restrictSet_restrictSet, restrictSet_restrictSet]; congr 1
    apply extM; intro z; rw [mem_interM, mem_interM]
    exact ⟨fun ⟨_, h2⟩ => ⟨hM_ws_sub z h2, h2⟩, fun ⟨_, h2⟩ => ⟨by rcases mem_Mset.mp h2 with ⟨s, hs, hzs⟩; exact mem_Mset.mpr ⟨s, subLe2M_mono hws₀ hs, hzs⟩, h2⟩⟩
  -- Key disjointness between `M(w₁) \ M(wstar)` and `M(w₂) \ M(wstar)`!
  have hw12_inter : (w₁ ∩ₘ w₂) = wstar := extM fun z => by
    rw [mem_interM]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hnot
      exact mem_irreflM z (hsep12 z z h1 (mem_sdiffM.mpr ⟨h2, hnot⟩))
    · intro h; exact ⟨hws₁ z h, hws₂ z h⟩
  have hM12_disj : ∀ γ : M, γ ∈ₘ Mset N w₁ → γ ∈ₘ Mset N w₂ → γ ∈ₘ Mset N wstar := fun γ h1 h2 => by
    rcases mem_Mset.mp h1 with ⟨s₁, hs₁, hγ1⟩
    rcases mem_Mset.mp h2 with ⟨s₂, hs₂, hγ2⟩
    have hm : γ ∈ₘ ((N ⬝ₘ s₁) ∩ₘ (N ⬝ₘ s₂)) := mem_interM.mpr ⟨hγ1, hγ2⟩
    rw [hN_inter _ _ (subLe2M_mono (mem_finSubM.mp hw₁).1 hs₁) (subLe2M_mono (mem_finSubM.mp hw₂).1 hs₂)] at hm
    have hs_in : (s₁ ∩ₘ s₂) ∈ₘ subLe2M wstar := by
      have h12 : (s₁ ∩ₘ s₂) ⊆ₘ wstar := fun z hz => by
        rw [← hw12_inter, mem_interM]
        have hsub : ∀ u w : M, u ∈ₘ subLe2M w → u ⊆ₘ w := fun u w hu x hx => by
          rcases mem_subLe2M.mp hu with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · exact (notMem_emptyM x hx).elim
          · exact (mem_singM.mp hx) ▸ ha
          · rcases mem_pairM.mp hx with rfl | rfl <;> assumption
        exact ⟨hsub s₁ w₁ hs₁ z (mem_interM.mp hz).1, hsub s₂ w₂ hs₂ z (mem_interM.mp hz).2⟩
      rcases mem_subLe2M.mp (interM_mem_subLe2M (subLe2M_mono (mem_finSubM.mp hw₁).1 hs₁) (subLe2M_mono (mem_finSubM.mp hw₂).1 hs₂)) with he | ⟨a, _, he⟩ | ⟨a, _, b, _, he⟩
      · rw [he]; exact emptyM_mem_subLe2M wstar
      · rw [he]; exact singM_mem_subLe2M (h12 a (he ▸ mem_singM.mpr rfl))
      · rw [he]; exact pairM_mem_subLe2M (h12 a (he ▸ mem_pairM.mpr (Or.inl rfl))) (h12 b (he ▸ mem_pairM.mpr (Or.inr rfl)))
    exact mem_Mset.mpr ⟨s₁ ∩ₘ s₂, hs_in, hm⟩
  -- Step 1: Form `U_mid := unionFinConds {q_bot, pc₁, pc₂} ∈ P_β` (all 3 agree identically on every overlap)!
  have hpc₁_qbot : ∀ γ : M, γ ∈ₘ domM pc₁ → γ ∈ₘ domM q_bot → (pc₁ ⬝ₘ γ) = (q_bot ⬝ₘ γ) := fun γ h1 h2 => by
    have hγβ₀ : γ ∈ₘ β₀ := by rw [domM_restrictSet hqf] at h2; exact (mem_interM.mp h2).2
    have hγws : γ ∈ₘ Mset N wstar := hM_β₀_1 γ (hpc₁_dom γ h1) hγβ₀
    rw [← appM_restrictSet hpc₁f h1 hγws, hpc₁_ws, hq₀_ws, appM_restrictSet hq_botf h2 hγws]
  have hpc₂_qbot : ∀ γ : M, γ ∈ₘ domM pc₂ → γ ∈ₘ domM q_bot → (pc₂ ⬝ₘ γ) = (q_bot ⬝ₘ γ) := fun γ h1 h2 => by
    have hγβ₀ : γ ∈ₘ β₀ := by rw [domM_restrictSet hqf] at h2; exact (mem_interM.mp h2).2
    have hγws : γ ∈ₘ Mset N wstar := hM_β₀_2 γ (hpc₂_dom γ h1) hγβ₀
    rw [← appM_restrictSet hpc₂f h1 hγws, hpc₂_ws, hq₀_ws, appM_restrictSet hq_botf h2 hγws]
  have hpc₁_pc₂ : ∀ γ : M, γ ∈ₘ domM pc₁ → γ ∈ₘ domM pc₂ → (pc₁ ⬝ₘ γ) = (pc₂ ⬝ₘ γ) := fun γ h1 h2 => by
    have hγws : γ ∈ₘ Mset N wstar := hM12_disj γ (hpc₁_dom γ h1) (hpc₂_dom γ h2)
    rw [← appM_restrictSet hpc₁f h1 hγws, hpc₁_ws, ← hpc₂_ws, appM_restrictSet hpc₂f h2 hγws]
  let F_mid := insertM q_bot (pairM pc₁ pc₂)
  have hFmid_sub : F_mid ⊆ₘ (iterPseq Q ⬝ₘ β) := fun r hr => by
    rcases mem_insertM.mp hr with rfl | hr1; exact hq_botP
    rcases mem_pairM.mp hr1 with rfl | rfl; exact hpc₁P; exact hpc₂P
  have hFmid_fin : IsFiniteM F_mid := isFiniteM_insert (by
    have : pairM pc₁ pc₂ = insertM pc₁ (singM pc₂) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
    rw [this]; exact isFiniteM_insert (isFiniteM_singM _))
  have hFmid_comp : ∀ r₁ r₂ : M, r₁ ∈ₘ F_mid → r₂ ∈ₘ F_mid → ∀ γ : M, γ ∈ₘ domM r₁ → γ ∈ₘ domM r₂ →
      (r₁ ⬝ₘ γ) ⊆ₘ (r₂ ⬝ₘ γ) ∨ (r₂ ⬝ₘ γ) ⊆ₘ (r₁ ⬝ₘ γ) := fun r₁ r₂ h1 h2 γ hγ1 hγ2 => by
    rcases mem_insertM.mp h1 with rfl | h1' <;> rcases mem_insertM.mp h2 with rfl | h2'
    · exact Or.inl (subM_refl _)
    · rcases mem_pairM.mp h2' with rfl | rfl
      · rw [hpc₁_qbot γ hγ2 hγ1]; exact Or.inl (subM_refl _)
      · rw [hpc₂_qbot γ hγ2 hγ1]; exact Or.inl (subM_refl _)
    · rcases mem_pairM.mp h1' with rfl | rfl
      · rw [hpc₁_qbot γ hγ1 hγ2]; exact Or.inl (subM_refl _)
      · rw [hpc₂_qbot γ hγ1 hγ2]; exact Or.inl (subM_refl _)
    · rcases mem_pairM.mp h1' with rfl | rfl <;> rcases mem_pairM.mp h2' with rfl | rfl
      · exact Or.inl (subM_refl _)
      · rw [hpc₁_pc₂ γ hγ1 hγ2]; exact Or.inl (subM_refl _)
      · rw [hpc₁_pc₂ γ hγ2 hγ1]; exact Or.inl (subM_refl _)
      · exact Or.inl (subM_refl _)
  obtain ⟨hUmidP, hUmid_ge⟩ := unionFinConds_mem_iter hQ hβ_s hFmid_sub hFmid_fin hFmid_comp
  have hFmid_pf : F_mid ⊆ₘ finPartFunsM β := fun r hr => ((hQ.2.2.2.2.2 β hβ_s r).mp (hFmid_sub r hr)).1
  obtain ⟨hUmidf, hUmid_dom, hUmid_max, _⟩ := unionFinConds_spec hFmid_pf hFmid_fin hFmid_comp
  set U_mid := unionFinConds F_mid
  have hUmid_qbot : pleIter U_mid q_bot := hUmid_ge q_bot (mem_insertM.mpr (Or.inl rfl))
  have hUmid_pc₁ : pleIter U_mid pc₁ := hUmid_ge pc₁ (mem_insertM.mpr (Or.inr (mem_pairM.mpr (Or.inl rfl))))
  have hUmid_pc₂ : pleIter U_mid pc₂ := hUmid_ge pc₂ (mem_insertM.mpr (Or.inr (mem_pairM.mpr (Or.inr rfl))))
  have hUmid_dom_sub : domM U_mid ⊆ₘ (β₀ ∪ₘ (Mset N w₁ ∪ₘ Mset N w₂)) := fun γ hγ => by
    obtain ⟨r, hrF, hγr, _⟩ := hUmid_max γ hγ
    rcases mem_insertM.mp hrF with rfl | hr1
    · rw [domM_restrictSet hqf] at hγr; exact mem_unionM.mpr (Or.inl (mem_interM.mp hγr).2)
    · rcases mem_pairM.mp hr1 with rfl | rfl
      · exact mem_unionM.mpr (Or.inr (mem_unionM.mpr (Or.inl (hpc₁_dom γ hγr))))
      · exact mem_unionM.mpr (Or.inr (mem_unionM.mpr (Or.inr (hpc₂_dom γ hγr))))
  have hq_bot_ge₁ : pleIter q_bot (restrictSet p₁' β₀) := by
    have hr1 : restrictSet p₁' β₀ = restrictSet p₁ β₀ := by
      dsimp only [p₁']; rw [restrictSet_restrictSet]; congr 1
      exact extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨hβ₀_sub_β z hz, hz⟩⟩
    rw [hr1]
    have h1 := pleIter_restrictSet_mono (X := β₀) hqf (restrictSet_mem_finPartFunsM_of_sub hp₁f hβ₀_sub_β) hq_bot₁
    rwa [restrictSet_eq_self (restrictSet_mem_finPartFunsM_of_sub hp₁f hβ₀_sub_β) (by rw [domM_restrictSet hp₁f]; exact fun z hz => (mem_interM.mp hz).2)] at h1
  have hq_bot_ge₂ : pleIter q_bot (restrictSet p₂' β₀) := by
    have hr2 : restrictSet p₂' β₀ = restrictSet p₂ β₀ := by
      dsimp only [p₂']; rw [restrictSet_restrictSet]; congr 1
      exact extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨hβ₀_sub_β z hz, hz⟩⟩
    rw [hr2]
    have h1 := pleIter_restrictSet_mono (X := β₀) hqf (restrictSet_mem_finPartFunsM_of_sub hp₂f hβ₀_sub_β) hq_bot₂
    rwa [restrictSet_eq_self (restrictSet_mem_finPartFunsM_of_sub hp₂f hβ₀_sub_β) (by rw [domM_restrictSet hp₂f]; exact fun z hz => (mem_interM.mp hz).2)] at h1
  -- Step 2: Append the two disjoint tails `T₁ := p₁' ↾ (β \ (M(w₁) ∪ β₀))` and `T₂ := p₂' ↾ (β \ (M(w₂) ∪ β₀))` to `U_mid`!
  let T₁ := restrictSet p₁' (β \ₘ (Mset N w₁ ∪ₘ β₀))
  let T₂ := restrictSet p₂' (β \ₘ (Mset N w₂ ∪ₘ β₀))
  have hT₁_disj : ∀ γ : M, γ ∈ₘ domM U_mid → ¬ (γ ∈ₘ domM T₁) := fun γ hγU hγT => by
    rw [domM_restrictSet hp₁'f] at hγT
    rcases mem_interM.mp hγT with ⟨hγp₁, hγs⟩
    rcases mem_sdiffM.mp hγs with ⟨_, hnot⟩
    rcases mem_unionM.mp (hUmid_dom_sub γ hγU) with hβ₀' | hM12
    · exact hnot (mem_unionM.mpr (Or.inr hβ₀'))
    · rcases mem_unionM.mp hM12 with hM1 | hM2
      · exact hnot (mem_unionM.mpr (Or.inl hM1))
      · rcases mem_Mset.mp hM2 with ⟨s, hs, hγs'⟩
        exact hnot (mem_unionM.mpr (Or.inl ((hsupp₁ γ hγp₁).mpr ⟨s, subLe2M_mono (mem_finSubM.mp hw₂).1 hs, hγs'⟩)))
  obtain ⟨hU₁f, hU₁dom, hU₁_mid, hU₁_T₁⟩ :=
    disjoint_union_mem_finPartFunsM hUmidf (restrictSet_mem_finPartFunsM hp₁'f) hT₁_disj
  set U₁ := U_mid ∪ₘ T₁
  have hT₂_disj : ∀ γ : M, γ ∈ₘ domM U₁ → ¬ (γ ∈ₘ domM T₂) := fun γ hγU hγT => by
    rw [domM_restrictSet hp₂'f] at hγT
    rcases mem_interM.mp hγT with ⟨hγp₂, hγs⟩
    rcases mem_sdiffM.mp hγs with ⟨_, hnot⟩
    rw [hU₁dom] at hγU
    rcases mem_unionM.mp hγU with hγM | hγT₁
    · rcases mem_unionM.mp (hUmid_dom_sub γ hγM) with hβ₀' | hM12
      · exact hnot (mem_unionM.mpr (Or.inr hβ₀'))
      · rcases mem_unionM.mp hM12 with hM1 | hM2
        · rcases mem_Mset.mp hM1 with ⟨s, hs, hγs'⟩
          exact hnot (mem_unionM.mpr (Or.inl ((hsupp₂ γ hγp₂).mpr ⟨s, subLe2M_mono (mem_finSubM.mp hw₁).1 hs, hγs'⟩)))
        · exact hnot (mem_unionM.mpr (Or.inl hM2))
    · rw [domM_restrictSet hp₁'f] at hγT₁
      rcases mem_interM.mp hγT₁ with ⟨hγp₁, hγs₁⟩
      have hnot1 : ¬ (γ ∈ₘ Mset N w₁) := fun hm => (mem_sdiffM.mp hγs₁).2 (mem_unionM.mpr (Or.inl hm))
      have hnot2 : ¬ (γ ∈ₘ Mset N w₂) := fun hm => hnot (mem_unionM.mpr (Or.inl hm))
      exact hnot (mem_unionM.mpr (Or.inr (hdisj_out γ hγp₁ hγp₂ hnot1 hnot2)))
  obtain ⟨hU₀f, hU₀dom, hU₀_U₁, hU₀_T₂⟩ :=
    disjoint_union_mem_finPartFunsM hU₁f (restrictSet_mem_finPartFunsM hp₂'f) hT₂_disj
  set U₀ := U₁ ∪ₘ T₂
  have hU₀_ge_Umid : pleIter U₀ U_mid :=
    ⟨fun γ hγ => by rw [hU₀dom, hU₁dom]; exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hγ))),
     fun γ hγ => by
       have hγU₁ : γ ∈ₘ domM U₁ := by rw [hU₁dom]; exact mem_unionM.mpr (Or.inl hγ)
       rw [hU₀_U₁ γ hγU₁, hU₁_mid γ hγ]; exact subM_refl _⟩
  have hU₀_ge_p₁' : pleIter U₀ p₁' := by
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · by_cases hγβ₀ : γ ∈ₘ β₀
      · exact hU₀_ge_Umid.1 γ (hUmid_qbot.1 γ (hq_bot_ge₁.1 γ (by rw [domM_restrictSet hp₁'f]; exact mem_interM.mpr ⟨hγ, hγβ₀⟩)))
      · by_cases hγM₁ : γ ∈ₘ Mset N w₁
        · exact hU₀_ge_Umid.1 γ (hUmid_pc₁.1 γ (hpc₁_ge.1 γ (by rw [domM_restrictSet hp₁'f]; exact mem_interM.mpr ⟨hγ, hγM₁⟩)))
        · rw [hU₀dom, hU₁dom]; exact mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr (by
            rw [domM_restrictSet hp₁'f]; exact mem_interM.mpr ⟨hγ, mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hp₁'f γ hγ,
              fun hu => (mem_unionM.mp hu).elim hγM₁ hγβ₀⟩⟩))))
    · by_cases hγβ₀ : γ ∈ₘ β₀
      · have hγr : γ ∈ₘ domM (restrictSet p₁' β₀) := by rw [domM_restrictSet hp₁'f]; exact mem_interM.mpr ⟨hγ, hγβ₀⟩
        have h1 := (pleIter_trans hU₀_ge_Umid (pleIter_trans hUmid_qbot hq_bot_ge₁)).2 γ hγr
        rwa [appM_restrictSet hp₁'f hγ hγβ₀] at h1
      · by_cases hγM₁ : γ ∈ₘ Mset N w₁
        · have hγr : γ ∈ₘ domM (restrictSet p₁' (Mset N w₁)) := by rw [domM_restrictSet hp₁'f]; exact mem_interM.mpr ⟨hγ, hγM₁⟩
          have h1 := (pleIter_trans hU₀_ge_Umid (pleIter_trans hUmid_pc₁ hpc₁_ge)).2 γ hγr
          rwa [appM_restrictSet hp₁'f hγ hγM₁] at h1
        · have hγs : γ ∈ₘ (β \ₘ (Mset N w₁ ∪ₘ β₀)) :=
            mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hp₁'f γ hγ, fun hu => (mem_unionM.mp hu).elim hγM₁ hγβ₀⟩
          have hγT₁ : γ ∈ₘ domM T₁ := by rw [domM_restrictSet hp₁'f]; exact mem_interM.mpr ⟨hγ, hγs⟩
          have hγU₁ : γ ∈ₘ domM U₁ := by rw [hU₁dom]; exact mem_unionM.mpr (Or.inr hγT₁)
          rw [hU₀_U₁ γ hγU₁, hU₁_T₁ γ hγT₁, appM_restrictSet hp₁'f hγ hγs]; exact subM_refl _
  have hU₀_ge_p₂' : pleIter U₀ p₂' := by
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · by_cases hγβ₀ : γ ∈ₘ β₀
      · exact hU₀_ge_Umid.1 γ (hUmid_qbot.1 γ (hq_bot_ge₂.1 γ (by rw [domM_restrictSet hp₂'f]; exact mem_interM.mpr ⟨hγ, hγβ₀⟩)))
      · by_cases hγM₂ : γ ∈ₘ Mset N w₂
        · exact hU₀_ge_Umid.1 γ (hUmid_pc₂.1 γ (hpc₂_ge.1 γ (by rw [domM_restrictSet hp₂'f]; exact mem_interM.mpr ⟨hγ, hγM₂⟩)))
        · rw [hU₀dom]; exact mem_unionM.mpr (Or.inr (by
            rw [domM_restrictSet hp₂'f]; exact mem_interM.mpr ⟨hγ, mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hp₂'f γ hγ,
              fun hu => (mem_unionM.mp hu).elim hγM₂ hγβ₀⟩⟩))
    · by_cases hγβ₀ : γ ∈ₘ β₀
      · have hγr : γ ∈ₘ domM (restrictSet p₂' β₀) := by rw [domM_restrictSet hp₂'f]; exact mem_interM.mpr ⟨hγ, hγβ₀⟩
        have h1 := (pleIter_trans hU₀_ge_Umid (pleIter_trans hUmid_qbot hq_bot_ge₂)).2 γ hγr
        rwa [appM_restrictSet hp₂'f hγ hγβ₀] at h1
      · by_cases hγM₂ : γ ∈ₘ Mset N w₂
        · have hγr : γ ∈ₘ domM (restrictSet p₂' (Mset N w₂)) := by rw [domM_restrictSet hp₂'f]; exact mem_interM.mpr ⟨hγ, hγM₂⟩
          have h1 := (pleIter_trans hU₀_ge_Umid (pleIter_trans hUmid_pc₂ hpc₂_ge)).2 γ hγr
          rwa [appM_restrictSet hp₂'f hγ hγM₂] at h1
        · have hγs : γ ∈ₘ (β \ₘ (Mset N w₂ ∪ₘ β₀)) :=
            mem_sdiffM.mpr ⟨domM_sub_of_finPartFunsM hp₂'f γ hγ, fun hu => (mem_unionM.mp hu).elim hγM₂ hγβ₀⟩
          have hγT₂ : γ ∈ₘ domM T₂ := by rw [domM_restrictSet hp₂'f]; exact mem_interM.mpr ⟨hγ, hγs⟩
          rw [hU₀_T₂ γ hγT₂, appM_restrictSet hp₂'f hγ hγs]; exact subM_refl _
  have hU₀P : U₀ ∈ₘ (iterPseq Q ⬝ₘ β) := by
    refine (hQ.2.2.2.2.2 β hβ_s U₀).mpr ⟨hU₀f, fun γ hγ => ?_⟩
    rw [hU₀dom] at hγ
    rcases mem_unionM.mp hγ with hγU₁ | hγT₂
    · rw [hU₁dom] at hγU₁
      rcases mem_unionM.mp hγU₁ with hγM | hγT₁
      · have hmc := ((hQ.2.2.2.2.2 β hβ_s U_mid).mp hUmidP).2 γ hγM
        have hsub_le := pleIter_restrictSet_mono (X := γ) hU₀f hUmidf hU₀_ge_Umid
        have heq : (U₀ ⬝ₘ γ) = (U_mid ⬝ₘ γ) := (hU₀_U₁ γ (by rw [hU₁dom]; exact mem_unionM.mpr (Or.inl hγM))).trans (hU₁_mid γ hγM)
        refine ⟨fun h0 => heq.symm ▸ hmc.1 h0, fun h1 => ?_⟩
        have hv := hmc.2 h1; dsimp only [ValidSBCoordM] at hv ⊢; rw [heq]
        refine ⟨hv.1, fun ξ hξ => pleIter_trans hsub_le (hv.2.1 ξ hξ), fun ξ ζ hξ hζ hlt => ?_⟩
        obtain ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, hle, hc₁, hc₂, hs₁, hs₂⟩ := hv.2.2 ξ ζ hξ hζ hlt
        exact ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, pleIter_trans hsub_le hle, hc₁, hc₂, hs₁, hs₂⟩
      · have hγp₁ : γ ∈ₘ domM p₁' := by rw [domM_restrictSet hp₁'f] at hγT₁; exact (mem_interM.mp hγT₁).1
        have hγs : γ ∈ₘ (β \ₘ (Mset N w₁ ∪ₘ β₀)) := by rw [domM_restrictSet hp₁'f] at hγT₁; exact (mem_interM.mp hγT₁).2
        have hpc := ((hQ.2.2.2.2.2 β hβ_s p₁').mp hp₁'P).2 γ hγp₁
        have hsub_le := pleIter_restrictSet_mono (X := γ) hU₀f hp₁'f hU₀_ge_p₁'
        have heq : (U₀ ⬝ₘ γ) = (p₁' ⬝ₘ γ) :=
          (hU₀_U₁ γ (by rw [hU₁dom]; exact mem_unionM.mpr (Or.inr hγT₁))).trans ((hU₁_T₁ γ hγT₁).trans (appM_restrictSet hp₁'f hγp₁ hγs))
        refine ⟨fun h0 => heq.symm ▸ hpc.1 h0, fun h1 => ?_⟩
        have hv := hpc.2 h1; dsimp only [ValidSBCoordM] at hv ⊢; rw [heq]
        refine ⟨hv.1, fun ξ hξ => pleIter_trans hsub_le (hv.2.1 ξ hξ), fun ξ ζ hξ hζ hlt => ?_⟩
        obtain ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, hle, hc₁, hc₂, hs₁, hs₂⟩ := hv.2.2 ξ ζ hξ hζ hlt
        exact ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, pleIter_trans hsub_le hle, hc₁, hc₂, hs₁, hs₂⟩
    · have hγp₂ : γ ∈ₘ domM p₂' := by rw [domM_restrictSet hp₂'f] at hγT₂; exact (mem_interM.mp hγT₂).1
      have hγs : γ ∈ₘ (β \ₘ (Mset N w₂ ∪ₘ β₀)) := by rw [domM_restrictSet hp₂'f] at hγT₂; exact (mem_interM.mp hγT₂).2
      have hpc := ((hQ.2.2.2.2.2 β hβ_s p₂').mp hp₂'P).2 γ hγp₂
      have hsub_le := pleIter_restrictSet_mono (X := γ) hU₀f hp₂'f hU₀_ge_p₂'
      have heq : (U₀ ⬝ₘ γ) = (p₂' ⬝ₘ γ) := (hU₀_T₂ γ hγT₂).trans (appM_restrictSet hp₂'f hγp₂ hγs)
      refine ⟨fun h0 => heq.symm ▸ hpc.1 h0, fun h1 => ?_⟩
      have hv := hpc.2 h1; dsimp only [ValidSBCoordM] at hv ⊢; rw [heq]
      refine ⟨hv.1, fun ξ hξ => pleIter_trans hsub_le (hv.2.1 ξ hξ), fun ξ ζ hξ hζ hlt => ?_⟩
      obtain ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, hle, hc₁, hc₂, hs₁, hs₂⟩ := hv.2.2 ξ ζ hξ hζ hlt
      exact ⟨q₁, q₂, hq₁, hq₂, hd₁, hd₂, pleIter_trans hsub_le hle, hc₁, hc₂, hs₁, hs₂⟩
  -- Trivial case: `¬ (β ∈ domM p₁)` (so `¬ (β ∈ domM p₂)` too, hence `p₁ = p₁'` and `p₂ = p₂'`)!
  by_cases hβp₁ : β ∈ₘ domM p₁
  · have hβp₂ : β ∈ₘ domM p₂ := hpβ_dom_iff.mp hβp₁
    -- Now handle all cross-pairs `(g₁ k₁, g₂ k₂)` (`k₁, k₂ ∈ a*`) using stepwise 2-element `unionFinConds`!
    set astar := cardM (w₁ \ₘ wstar)
    have hfin_d1 : IsFiniteM (w₁ \ₘ wstar) := isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hw₁).2
    have hfin_d2 : IsFiniteM (w₂ \ₘ wstar) := isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hw₂).2
    have ha_ω : astar ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp hfin_d1
    have hsp_d1 := ordCollapseM_fin_dom hω₁_ord (fun z hz => (mem_finSubM.mp hw₁).1 z (mem_sdiffM.mp hz).1) hfin_d1
    have hsp_d2 := ordCollapseM_fin_dom hω₁_ord (fun z hz => (mem_finSubM.mp hw₂).1 z (mem_sdiffM.mp hz).1) hfin_d2
    have hcard12 : cardM (w₁ \ₘ wstar) = cardM (w₂ \ₘ wstar) := hcard10.trans hcard20.symm
    let g₁ : M → M := fun k => ordCollapseM (w₁ \ₘ wstar) ⬝ₘ k
    let g₂ : M → M := fun k => ordCollapseM (w₂ \ₘ wstar) ⬝ₘ k
    have hg₁_mem : ∀ k : M, k ∈ₘ astar → g₁ k ∈ₘ (w₁ \ₘ wstar) := fun k hk => appM_mem hsp_d1.2.1.1.1 hk
    have hg₂_mem : ∀ k : M, k ∈ₘ astar → g₂ k ∈ₘ (w₂ \ₘ wstar) := fun k hk => appM_mem hsp_d2.2.1.1.1 (hcard12 ▸ hk)
    have hg₁_ω₁ : ∀ k : M, k ∈ₘ astar → g₁ k ∈ₘ ω₁ := fun k hk => (mem_finSubM.mp hw₁).1 _ (mem_sdiffM.mp (hg₁_mem k hk)).1
    have hg₂_ω₁ : ∀ k : M, k ∈ₘ astar → g₂ k ∈ₘ ω₁ := fun k hk => (mem_finSubM.mp hw₂).1 _ (mem_sdiffM.mp (hg₂_mem k hk)).1
    have hg_lt : ∀ k₁ k₂ : M, k₁ ∈ₘ astar → k₂ ∈ₘ astar → g₁ k₁ ∈ₘ g₂ k₂ := fun k₁ k₂ h1 h2 =>
      hsep12 (g₁ k₁) (g₂ k₂) (mem_sdiffM.mp (hg₁_mem k₁ h1)).1 (hg₂_mem k₂ h2)
    -- Helper: `U₀` has empty intersection with every cross-pair cell `N_{ {g₁ k₁, g₂ k₂} } \ (N_{ {g₁ k₁} } ∪ N_{ {g₂ k₂} })`,
    -- and equals `pc₁` on `N_{ {g₁ k} } \ N_∅` and `pc₂` on `N_{ {g₂ k} } \ N_∅`!
    have hU₀_cell_disj : ∀ k₁ k₂ γ : M, k₁ ∈ₘ astar → k₂ ∈ₘ astar → γ ∈ₘ domM U₀ →
        γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) → γ ∈ₘ (N ⬝ₘ singM (g₁ k₁)) ∨ γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)) := by
      intro k₁ k₂ γ hk1 hk2 hγU₀ hγN
      have h1ω := hg₁_ω₁ k₁ hk1; have h2ω := hg₂_ω₁ k₂ hk2
      have hpair_ω := pairM_mem_subLe2M h1ω h2ω
      -- First show `γ ∈ Mset N w₁ ∨ γ ∈ Mset N w₂`!
      have hγM12 : γ ∈ₘ Mset N w₁ ∨ γ ∈ₘ Mset N w₂ := by
        rw [hU₀dom] at hγU₀
        rcases mem_unionM.mp hγU₀ with hγU₁ | hγT₂
        · rw [hU₁dom] at hγU₁
          rcases mem_unionM.mp hγU₁ with hγM | hγT₁
          · rcases mem_unionM.mp (hUmid_dom_sub γ hγM) with hγβ₀ | hM
            · -- `γ ∈ β₀ ∩ N_{ {g₁ k₁, g₂ k₂} }`! Since `β₀ < θ_{g₂ k₂}` and `g₁ k₁ < g₂ k₂`, `γ ∈ N_{ {g₁ k₁} } ⊆ M(w₁)`!
              have hmin2 := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₁) (g₂ k₂) h1ω h2ω (hg_lt k₁ k₂ hk1 hk2)
              have hβlt := hθ_above_β₀ (g₂ k₂) (mem_unionM.mpr (Or.inr (hg₂_mem k₂ hk2)))
              have hγ_lt_θ : γ ∈ₘ (θ ⬝ₘ g₂ k₂) := (isOrdinalM_mem hβ_lim.1 (appM_mem hSB.2.2.2.2.1 h2ω)).1 β₀ hβlt γ hγβ₀
              have hγ_in_1 : γ ∈ₘ (N ⬝ₘ singM (g₁ k₁)) := by
                by_contra hnot
                exact mem_irreflM γ (hmin2.2.2 γ hγN hnot γ hγ_lt_θ)
              exact Or.inl (mem_Mset.mpr ⟨singM (g₁ k₁), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem k₁ hk1)).1, hγ_in_1⟩)
            · exact mem_unionM.mp hM
          · rw [domM_restrictSet hp₁'f] at hγT₁
            rcases mem_interM.mp hγT₁ with ⟨hγp₁, hγs⟩
            exact ((mem_sdiffM.mp hγs).2 (mem_unionM.mpr (Or.inl ((hsupp₁ γ hγp₁).mpr ⟨pairM (g₁ k₁) (g₂ k₂), hpair_ω, hγN⟩)))).elim
        · rw [domM_restrictSet hp₂'f] at hγT₂
          rcases mem_interM.mp hγT₂ with ⟨hγp₂, hγs⟩
          exact ((mem_sdiffM.mp hγs).2 (mem_unionM.mpr (Or.inl ((hsupp₂ γ hγp₂).mpr ⟨pairM (g₁ k₁) (g₂ k₂), hpair_ω, hγN⟩)))).elim
      rcases hγM12 with hM1 | hM2
      · rcases mem_Mset.mp hM1 with ⟨s, hs, hγs⟩
        have hm : γ ∈ₘ ((N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∩ₘ (N ⬝ₘ s)) := mem_interM.mpr ⟨hγN, hγs⟩
        rw [hN_inter _ _ hpair_ω (subLe2M_mono (mem_finSubM.mp hw₁).1 hs)] at hm
        have hnot2 : ¬ (g₂ k₂ ∈ₘ s) := fun h2s => by
          have hs_sub : s ⊆ₘ w₁ := fun z hz => by
            rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
            · exact (notMem_emptyM z hz).elim
            · exact (mem_singM.mp hz) ▸ ha
            · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
          exact mem_irreflM (g₂ k₂) (hsep12 (g₂ k₂) (g₂ k₂) (hs_sub _ h2s) (hg₂_mem k₂ hk2))
        have hsub1 : (pairM (g₁ k₁) (g₂ k₂) ∩ₘ s) ⊆ₘ singM (g₁ k₁) := fun z hz => by
          rcases mem_pairM.mp (mem_interM.mp hz).1 with rfl | rfl
          · exact mem_singM.mpr rfl
          · exact (hnot2 (mem_interM.mp hz).2).elim
        have hNsub : (N ⬝ₘ (pairM (g₁ k₁) (g₂ k₂) ∩ₘ s)) ⊆ₘ (N ⬝ₘ singM (g₁ k₁)) := by
          have heq : ((pairM (g₁ k₁) (g₂ k₂) ∩ₘ s) ∩ₘ singM (g₁ k₁)) = (pairM (g₁ k₁) (g₂ k₂) ∩ₘ s) :=
            extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun hz => ⟨hz, hsub1 z hz⟩⟩
          rw [← heq, ← hN_inter _ _ (interM_mem_subLe2M hpair_ω (subLe2M_mono (mem_finSubM.mp hw₁).1 hs)) (singM_mem_subLe2M h1ω)]
          exact fun z hz => (mem_interM.mp hz).2
        exact Or.inl (hNsub γ hm)
      · rcases mem_Mset.mp hM2 with ⟨s, hs, hγs⟩
        have hm : γ ∈ₘ ((N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∩ₘ (N ⬝ₘ s)) := mem_interM.mpr ⟨hγN, hγs⟩
        rw [hN_inter _ _ hpair_ω (subLe2M_mono (mem_finSubM.mp hw₂).1 hs)] at hm
        have hnot1 : ¬ (g₁ k₁ ∈ₘ s) := fun h1s => by
          have hs_sub : s ⊆ₘ w₂ := fun z hz => by
            rcases mem_subLe2M.mp hs with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
            · exact (notMem_emptyM z hz).elim
            · exact (mem_singM.mp hz) ▸ ha
            · rcases mem_pairM.mp hz with rfl | rfl <;> assumption
          have hin : g₁ k₁ ∈ₘ (w₁ ∩ₘ w₂) := mem_interM.mpr ⟨(mem_sdiffM.mp (hg₁_mem k₁ hk1)).1, hs_sub _ h1s⟩
          rw [hw12_inter] at hin
          exact (mem_sdiffM.mp (hg₁_mem k₁ hk1)).2 hin
        have hsub2 : (pairM (g₁ k₁) (g₂ k₂) ∩ₘ s) ⊆ₘ singM (g₂ k₂) := fun z hz => by
          rcases mem_pairM.mp (mem_interM.mp hz).1 with rfl | rfl
          · exact (hnot1 (mem_interM.mp hz).2).elim
          · exact mem_singM.mpr rfl
        have hNsub : (N ⬝ₘ (pairM (g₁ k₁) (g₂ k₂) ∩ₘ s)) ⊆ₘ (N ⬝ₘ singM (g₂ k₂)) := by
          have heq : ((pairM (g₁ k₁) (g₂ k₂) ∩ₘ s) ∩ₘ singM (g₂ k₂)) = (pairM (g₁ k₁) (g₂ k₂) ∩ₘ s) :=
            extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun hz => ⟨hz, hsub2 z hz⟩⟩
          rw [← heq, ← hN_inter _ _ (interM_mem_subLe2M hpair_ω (subLe2M_mono (mem_finSubM.mp hw₂).1 hs)) (singM_mem_subLe2M h2ω)]
          exact fun z hz => (mem_interM.mp hz).2
        exact Or.inr (hNsub γ hm)
    -- Also show `U₀` equals `pc₁` on `N_{ {g₁ k} } \ N_∅` and equals `pc₂` on `N_{ {g₂ k} } \ N_∅`!
    have hU₀_eq_pc₁ : ∀ k : M, k ∈ₘ astar →
        restrictSet U₀ ((N ⬝ₘ singM (g₁ k)) \ₘ (N ⬝ₘ emptyM M)) =
          restrictSet pc₁ ((N ⬝ₘ singM (g₁ k)) \ₘ (N ⬝ₘ emptyM M)) := fun k hk => by
      have h1ω := hg₁_ω₁ k hk
      have hnot_β₀ : ∀ γ : M, γ ∈ₘ ((N ⬝ₘ singM (g₁ k)) \ₘ (N ⬝ₘ emptyM M)) → ¬ (γ ∈ₘ β₀) := fun γ hγ hγβ₀ => by
        have hmin1 := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k) h1ω
        have hβlt := hθ_above_β₀ (g₁ k) (mem_unionM.mpr (Or.inl (hg₁_mem k hk)))
        have hγlt : γ ∈ₘ (θ ⬝ₘ g₁ k) := (isOrdinalM_mem hβ_lim.1 (appM_mem hSB.2.2.2.2.1 h1ω)).1 β₀ hβlt γ hγβ₀
        exact mem_irreflM γ (hmin1.2.2 γ (mem_sdiffM.mp hγ).1 (mem_sdiffM.mp hγ).2 γ hγlt)
      have hnot_M2 : ∀ γ : M, γ ∈ₘ ((N ⬝ₘ singM (g₁ k)) \ₘ (N ⬝ₘ emptyM M)) → ¬ (γ ∈ₘ Mset N w₂) := fun γ hγ hM2 => by
        have hM1 : γ ∈ₘ Mset N w₁ := mem_Mset.mpr ⟨singM (g₁ k), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem k hk)).1, (mem_sdiffM.mp hγ).1⟩
        exact hnot_β₀ γ hγ (hM_ws_sub γ (hM12_disj γ hM1 hM2))
      have hU_sub_pc₁ : ∀ γ : M, γ ∈ₘ domM U₀ → γ ∈ₘ ((N ⬝ₘ singM (g₁ k)) \ₘ (N ⬝ₘ emptyM M)) → γ ∈ₘ domM pc₁ := fun γ hγU₀ hγs => by
        rw [hU₀dom] at hγU₀
        rcases mem_unionM.mp hγU₀ with hγU₁ | hγT₂
        · rw [hU₁dom] at hγU₁
          rcases mem_unionM.mp hγU₁ with hγM | hγT₁
          · obtain ⟨r, hrF, hγr, _⟩ := hUmid_max γ hγM
            rcases mem_insertM.mp hrF with rfl | hr1
            · rw [domM_restrictSet hqf] at hγr; exact (hnot_β₀ γ hγs (mem_interM.mp hγr).2).elim
            · rcases mem_pairM.mp hr1 with rfl | rfl
              · exact hγr
              · exact (hnot_M2 γ hγs (hpc₂_dom γ hγr)).elim
          · rw [domM_restrictSet hp₁'f] at hγT₁
            exact ((mem_sdiffM.mp (mem_interM.mp hγT₁).2).2 (mem_unionM.mpr (Or.inl (mem_Mset.mpr ⟨singM (g₁ k), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem k hk)).1, (mem_sdiffM.mp hγs).1⟩)))).elim
        · rw [domM_restrictSet hp₂'f] at hγT₂
          rcases mem_interM.mp hγT₂ with ⟨hγp₂, _⟩
          exact (hnot_M2 γ hγs ((hsupp₂ γ hγp₂).mpr ⟨singM (g₁ k), singM_mem_subLe2M h1ω, (mem_sdiffM.mp hγs).1⟩)).elim
      apply finPartFunsM_ext (restrictSet_mem_finPartFunsM hU₀f) (restrictSet_mem_finPartFunsM hpc₁f)
      · rw [domM_restrictSet hU₀f, domM_restrictSet hpc₁f]
        apply extM; intro γ; rw [mem_interM, mem_interM]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hU_sub_pc₁ γ h1 h2, h2⟩, fun ⟨h1, h2⟩ => ⟨hU₀_ge_Umid.1 γ (hUmid_pc₁.1 γ h1), h2⟩⟩
      · intro γ hγ
        rw [domM_restrictSet hU₀f] at hγ
        rcases mem_interM.mp hγ with ⟨hγU₀, hγs⟩
        have hγpc₁ := hU_sub_pc₁ γ hγU₀ hγs
        rw [appM_restrictSet hU₀f hγU₀ hγs, appM_restrictSet hpc₁f hγpc₁ hγs]
        have hγM : γ ∈ₘ domM U_mid := hUmid_pc₁.1 γ hγpc₁
        have heq1 : (U₀ ⬝ₘ γ) = (U_mid ⬝ₘ γ) := (hU₀_U₁ γ (by rw [hU₁dom]; exact mem_unionM.mpr (Or.inl hγM))).trans (hU₁_mid γ hγM)
        rw [heq1]
        obtain ⟨r, hrF, hγr, hreq⟩ := hUmid_max γ hγM
        rw [hreq]
        rcases mem_insertM.mp hrF with rfl | hr1
        · rw [domM_restrictSet hqf] at hγr; exact (hnot_β₀ γ hγs (mem_interM.mp hγr).2).elim
        · rcases mem_pairM.mp hr1 with rfl | rfl
          · rfl
          · exact (hnot_M2 γ hγs (hpc₂_dom γ hγr)).elim
    have hU₀_eq_pc₂ : ∀ k : M, k ∈ₘ astar →
        restrictSet U₀ ((N ⬝ₘ singM (g₂ k)) \ₘ (N ⬝ₘ emptyM M)) =
          restrictSet pc₂ ((N ⬝ₘ singM (g₂ k)) \ₘ (N ⬝ₘ emptyM M)) := fun k hk => by
      have h2ω := hg₂_ω₁ k hk
      have hnot_β₀ : ∀ γ : M, γ ∈ₘ ((N ⬝ₘ singM (g₂ k)) \ₘ (N ⬝ₘ emptyM M)) → ¬ (γ ∈ₘ β₀) := fun γ hγ hγβ₀ => by
        have hmin1 := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₂ k) h2ω
        have hβlt := hθ_above_β₀ (g₂ k) (mem_unionM.mpr (Or.inr (hg₂_mem k hk)))
        have hγlt : γ ∈ₘ (θ ⬝ₘ g₂ k) := (isOrdinalM_mem hβ_lim.1 (appM_mem hSB.2.2.2.2.1 h2ω)).1 β₀ hβlt γ hγβ₀
        exact mem_irreflM γ (hmin1.2.2 γ (mem_sdiffM.mp hγ).1 (mem_sdiffM.mp hγ).2 γ hγlt)
      have hnot_M1 : ∀ γ : M, γ ∈ₘ ((N ⬝ₘ singM (g₂ k)) \ₘ (N ⬝ₘ emptyM M)) → ¬ (γ ∈ₘ Mset N w₁) := fun γ hγ hM1 => by
        have hM2 : γ ∈ₘ Mset N w₂ := mem_Mset.mpr ⟨singM (g₂ k), singM_mem_subLe2M (mem_sdiffM.mp (hg₂_mem k hk)).1, (mem_sdiffM.mp hγ).1⟩
        exact hnot_β₀ γ hγ (hM_ws_sub γ (hM12_disj γ hM1 hM2))
      have hU_sub_pc₂ : ∀ γ : M, γ ∈ₘ domM U₀ → γ ∈ₘ ((N ⬝ₘ singM (g₂ k)) \ₘ (N ⬝ₘ emptyM M)) → γ ∈ₘ domM pc₂ := fun γ hγU₀ hγs => by
        rw [hU₀dom] at hγU₀
        rcases mem_unionM.mp hγU₀ with hγU₁ | hγT₂
        · rw [hU₁dom] at hγU₁
          rcases mem_unionM.mp hγU₁ with hγM | hγT₁
          · obtain ⟨r, hrF, hγr, _⟩ := hUmid_max γ hγM
            rcases mem_insertM.mp hrF with rfl | hr1
            · rw [domM_restrictSet hqf] at hγr; exact (hnot_β₀ γ hγs (mem_interM.mp hγr).2).elim
            · rcases mem_pairM.mp hr1 with rfl | rfl
              · exact (hnot_M1 γ hγs (hpc₁_dom γ hγr)).elim
              · exact hγr
          · rw [domM_restrictSet hp₁'f] at hγT₁
            rcases mem_interM.mp hγT₁ with ⟨hγp₁, _⟩
            exact (hnot_M1 γ hγs ((hsupp₁ γ hγp₁).mpr ⟨singM (g₂ k), singM_mem_subLe2M h2ω, (mem_sdiffM.mp hγs).1⟩)).elim
        · rw [domM_restrictSet hp₂'f] at hγT₂
          exact ((mem_sdiffM.mp (mem_interM.mp hγT₂).2).2 (mem_unionM.mpr (Or.inl (mem_Mset.mpr ⟨singM (g₂ k), singM_mem_subLe2M (mem_sdiffM.mp (hg₂_mem k hk)).1, (mem_sdiffM.mp hγs).1⟩)))).elim
      apply finPartFunsM_ext (restrictSet_mem_finPartFunsM hU₀f) (restrictSet_mem_finPartFunsM hpc₂f)
      · rw [domM_restrictSet hU₀f, domM_restrictSet hpc₂f]
        apply extM; intro γ; rw [mem_interM, mem_interM]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hU_sub_pc₂ γ h1 h2, h2⟩, fun ⟨h1, h2⟩ => ⟨hU₀_ge_Umid.1 γ (hUmid_pc₂.1 γ h1), h2⟩⟩
      · intro γ hγ
        rw [domM_restrictSet hU₀f] at hγ
        rcases mem_interM.mp hγ with ⟨hγU₀, hγs⟩
        have hγpc₂ := hU_sub_pc₂ γ hγU₀ hγs
        rw [appM_restrictSet hU₀f hγU₀ hγs, appM_restrictSet hpc₂f hγpc₂ hγs]
        have hγM : γ ∈ₘ domM U_mid := hUmid_pc₂.1 γ hγpc₂
        have heq1 : (U₀ ⬝ₘ γ) = (U_mid ⬝ₘ γ) := (hU₀_U₁ γ (by rw [hU₁dom]; exact mem_unionM.mpr (Or.inl hγM))).trans (hU₁_mid γ hγM)
        rw [heq1]
        obtain ⟨r, hrF, hγr, hreq⟩ := hUmid_max γ hγM
        rw [hreq]
        rcases mem_insertM.mp hrF with rfl | hr1
        · rw [domM_restrictSet hqf] at hγr; exact (hnot_β₀ γ hγs (mem_interM.mp hγr).2).elim
        · rcases mem_pairM.mp hr1 with rfl | rfl
          · exact (hnot_M1 γ hγs (hpc₁_dom γ hγr)).elim
          · rfl
    -- Now let `IsGoodWitness ξ ζ U` mean there exist `(q, q')` in `P_β ∩ N_{ {ξ, ζ} }` witnessing `(ξ, ζ)` with `pleIter U q`!
    let HasWit : M → M → M → Prop := fun ξ ζ U =>
      ∃ q₁ q₂ : M, q₁ ∈ₘ (iterPseq Q ⬝ₘ β) ∧ q₂ ∈ₘ (iterPseq Q ⬝ₘ β) ∧
        domM q₁ ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧ domM q₂ ⊆ₘ (N ⬝ₘ pairM ξ ζ) ∧
        pleIter U q₁ ∧
        (opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₁ q₁) ∈ₘ D ∨
         opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₂ q₁) ∈ₘ D) ∧
        (opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₁ q₂) ∈ₘ D ∨
         opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e₂ q₂) ∈ₘ D) ∧
        restrictSet q₂ (N ⬝ₘ singM ξ) = pushCond (h ⬝ₘ opairM (singM ζ) (singM ξ)) (restrictSet q₁ (N ⬝ₘ singM ζ)) ∧
        restrictSet q₂ (N ⬝ₘ singM ζ) = pushCond (h ⬝ₘ opairM (singM ξ) (singM ζ)) (restrictSet q₁ (N ⬝ₘ singM ξ))
    -- Off-diagonal single-pair existence (`k₁ ≠ k₂`): builds `(q_new, q_new')` in `N_{ {g₁ k₁, g₂ k₂} }` below `pc₁` on `N_{g₁ k₁}` and below `pc₂` on `N_{g₂ k₂}`!
    have hcard_s : ∀ a b : M, cardM (singM a) = cardM (singM b) := cardM_sing_eq
    have hcard_p : ∀ a₁ b₁ a₂ b₂ : M, a₁ ∈ₘ b₁ → a₂ ∈ₘ b₂ → cardM (pairM a₁ b₁) = cardM (pairM a₂ b₂) :=
      fun _ _ _ _ h1 h2 => cardM_pair_eq_of_lt h1 h2
    -- Key relation between `pc₁ ↾ N_{ {g₁ k} }` and `pc₂ ↾ N_{ {g₂ k} }`!
    have hpc_match : ∀ k : M, k ∈ₘ astar →
        restrictSet pc₂ (N ⬝ₘ singM (g₂ k)) =
          pushCond (h ⬝ₘ opairM (singM (g₁ k)) (singM (g₂ k))) (restrictSet pc₁ (N ⬝ₘ singM (g₁ k))) := fun k hk => by
      have h1ω := hg₁_ω₁ k hk; have h2ω := hg₂_ω₁ k hk
      have hsp_d0 := ordCollapseM_fin_dom (S := w₀ \ₘ wstar) hω₁_ord
        (fun z hz => (mem_finSubM.mp hw₀).1 z (mem_sdiffM.mp hz).1)
        (isFiniteM_of_subM (fun z hz => (mem_sdiffM.mp hz).1) (mem_finSubM.mp hw₀).2)
      let c0 := ordCollapseM (w₀ \ₘ wstar) ⬝ₘ k
      have hc0_w0 : c0 ∈ₘ w₀ := (mem_sdiffM.mp (appM_mem hsp_d0.2.1.1.1 (hcard10 ▸ hk))).1
      have hc0_ω : c0 ∈ₘ ω₁ := (mem_finSubM.mp hw₀).1 c0 hc0_w0
      have h01 : (σ₀₁ ⬝ₘ c0) = g₁ k := hσ₀₁.2.2.2 k (hcard10 ▸ hk)
      have h02 : (σ₀₂ ⬝ₘ c0) = g₂ k := hσ₀₂.2.2.2 k (hcard10 ▸ hk)
      have himg1 : imageM (singM c0) (DefFn2.fix_left defFn2_appM σ₀₁) = singM (g₁ k) := extM fun y => by
        rw [mem_imageM, mem_singM]; exact ⟨fun ⟨x, hx, he⟩ => he.symm.trans ((mem_singM.mp hx) ▸ h01), fun hy => ⟨c0, mem_singM.mpr rfl, h01.trans hy.symm⟩⟩
      have himg2 : imageM (singM c0) (DefFn2.fix_left defFn2_appM σ₀₂) = singM (g₂ k) := extM fun y => by
        rw [mem_imageM, mem_singM]; exact ⟨fun ⟨x, hx, he⟩ => he.symm.trans ((mem_singM.mp hx) ▸ h02), fun hy => ⟨c0, mem_singM.mpr rfl, h02.trans hy.symm⟩⟩
      have h1 := hpc₁_spec (singM c0) (singM_mem_subLe2M hc0_w0); rw [himg1] at h1
      have h2 := hpc₂_spec (singM c0) (singM_mem_subLe2M hc0_w0); rw [himg2] at h2
      rw [h1, h2]
      exact (pushCond_comp (restrictSet_mem_finPartFunsM hq₀f) (by rw [domM_restrictSet hq₀f]; exact fun z hz => (mem_interM.mp hz).2)
        (fun a ha => hh_comp (singM c0) (singM (g₁ k)) (singM (g₂ k)) (singM_mem_subLe2M hc0_ω) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h2ω)
          (hcard_s c0 (g₁ k)) (hcard_s (g₁ k) (g₂ k)) a ha)).symm
    have hoffdiag_wit : ∀ k₁ k₂ : M, k₁ ∈ₘ astar → k₂ ∈ₘ astar → k₁ ≠ k₂ →
        g₁ k₁ ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
        ∃ q₁ q₂ : M, q₁ ∈ₘ (iterPseq Q ⬝ₘ β) ∧ q₂ ∈ₘ (iterPseq Q ⬝ₘ β) ∧
          domM q₁ ⊆ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧ domM q₂ ⊆ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧
          pleIter pc₁ (restrictSet q₁ (N ⬝ₘ singM (g₁ k₁))) ∧
          pleIter pc₂ (restrictSet q₁ (N ⬝ₘ singM (g₂ k₂))) ∧
          (opairM (opairM (θ ⬝ₘ g₁ k₁) (θ ⬝ₘ g₂ k₂)) (opairM e₁ q₁) ∈ₘ D ∨
           opairM (opairM (θ ⬝ₘ g₁ k₁) (θ ⬝ₘ g₂ k₂)) (opairM e₂ q₁) ∈ₘ D) ∧
          (opairM (opairM (θ ⬝ₘ g₁ k₁) (θ ⬝ₘ g₂ k₂)) (opairM e₁ q₂) ∈ₘ D ∨
           opairM (opairM (θ ⬝ₘ g₁ k₁) (θ ⬝ₘ g₂ k₂)) (opairM e₂ q₂) ∈ₘ D) ∧
          restrictSet q₂ (N ⬝ₘ singM (g₁ k₁)) = pushCond (h ⬝ₘ opairM (singM (g₂ k₂)) (singM (g₁ k₁))) (restrictSet q₁ (N ⬝ₘ singM (g₂ k₂))) ∧
          restrictSet q₂ (N ⬝ₘ singM (g₂ k₂)) = pushCond (h ⬝ₘ opairM (singM (g₁ k₁)) (singM (g₂ k₂))) (restrictSet q₁ (N ⬝ₘ singM (g₁ k₁))) := by
      intro k₁ k₂ hk1 hk2 hne hg1_in hg2_in
      have h1ω := hg₁_ω₁ k₁ hk1; have h2ω := hg₂_ω₁ k₂ hk2
      have hg1_k2_in : g₁ k₂ ∈ₘ (p₁ ⬝ₘ β) := (hpβ_idx hβp₁ k₂ hk2).mpr hg2_in
      have h12ω := hg₁_ω₁ k₂ hk2
      have hvp₁ := (((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).2 β hβp₁).2 he1
      rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal ha_ω) hk1)
        (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal ha_ω) hk2) with hlt | heq | hgt
      · -- Case `k₁ < k₂` (`F₁`): `g₁ k₁ < g₁ k₂` in `p₁ ⬝ₘ β`; transport `(r, r')` via `h_{{g₁ k₁, g₁ k₂}, {g₁ k₁, g₂ k₂}}`!
        have hlt1 : g₁ k₁ ∈ₘ g₁ k₂ := (hsp_d1.2.2 k₁ k₂ hk1 hk2).mp hlt
        obtain ⟨r, r', hrP, hr'P, hdr, hdr', hler, hcr, hcr', hsr1, hsr2⟩ := hvp₁.2.2 (g₁ k₁) (g₁ k₂) hg1_in hg1_k2_in hlt1
        have hrf' := ((hQ.2.2.2.2.2 β hβ_s r).mp hrP).1
        have hr'f' := ((hQ.2.2.2.2.2 β hβ_s r').mp hr'P).1
        set s := pairM (g₁ k₁) (g₁ k₂)
        set t := pairM (g₁ k₁) (g₂ k₂)
        have hs_ω := pairM_mem_subLe2M h1ω h12ω
        have ht_ω := pairM_mem_subLe2M h1ω h2ω
        have hst_c : cardM s = cardM t := hcard_p _ _ _ _ hlt1 (hg_lt k₁ k₂ hk1 hk2)
        have hbij_st := (hh_bij s t hs_ω ht_ω hst_c).1
        set q₁ := pushCond (h ⬝ₘ opairM s t) r
        set q₂ := pushCond (h ⬝ₘ opairM s t) r'
        have hq₁P : q₁ ∈ₘ (iterPseq Q ⬝ₘ β) := hpush_cl s t hs_ω ht_ω hst_c r hrP hdr
        have hq₂P : q₂ ∈ₘ (iterPseq Q ⬝ₘ β) := hpush_cl s t hs_ω ht_ω hst_c r' hr'P hdr'
        have hcompat_st := hh_compat (g₁ k₁) (g₁ k₂) (g₁ k₁) (g₂ k₂) h1ω h12ω h1ω h2ω hlt1 (hg_lt k₁ k₂ hk1 hk2)
        have hrest_q : ∀ (x : M), x ∈ₘ finPartFunsM β → domM x ⊆ₘ (N ⬝ₘ s) →
            restrictSet (pushCond (h ⬝ₘ opairM s t) x) (N ⬝ₘ singM (g₁ k₁)) = restrictSet x (N ⬝ₘ singM (g₁ k₁)) ∧
            restrictSet (pushCond (h ⬝ₘ opairM s t) x) (N ⬝ₘ singM (g₂ k₂)) =
              pushCond (h ⬝ₘ opairM (singM (g₁ k₂)) (singM (g₂ k₂))) (restrictSet x (N ⬝ₘ singM (g₁ k₂))) := fun x hxf hdx => by
          have hzw1 : ∀ a : M, a ∈ₘ (N ⬝ₘ s) → (a ∈ₘ (N ⬝ₘ singM (g₁ k₁)) ↔ ((h ⬝ₘ opairM s t) ⬝ₘ a) ∈ₘ (N ⬝ₘ singM (g₁ k₁))) := fun a ha => by
            constructor
            · intro h1; rw [hcompat_st.1 a h1, hh_id _ (singM_mem_subLe2M h1ω) a h1]; exact h1
            · intro h2
              have hfa : ((h ⬝ₘ opairM s t) ⬝ₘ a) = ((h ⬝ₘ opairM s t) ⬝ₘ ((h ⬝ₘ opairM s t) ⬝ₘ a)) := by
                rw [hcompat_st.1 _ h2, hh_id _ (singM_mem_subLe2M h1ω) _ h2]
              have hsub : (N ⬝ₘ singM (g₁ k₁)) ⊆ₘ (N ⬝ₘ s) := by
                have : (singM (g₁ k₁) ∩ₘ s) = singM (g₁ k₁) := extM fun z => by rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inl h'⟩⟩
                rw [← this, ← hN_inter _ _ (singM_mem_subLe2M h1ω) hs_ω]; exact fun z hz => (mem_interM.mp hz).2
              exact (hbij_st.1.2 a ha _ (hsub _ h2) hfa).symm ▸ h2
          have hzw2 : ∀ a : M, a ∈ₘ (N ⬝ₘ s) → (a ∈ₘ (N ⬝ₘ singM (g₁ k₂)) ↔ ((h ⬝ₘ opairM s t) ⬝ₘ a) ∈ₘ (N ⬝ₘ singM (g₂ k₂))) := fun a ha => by
            have hbij2 := (hh_bij (singM (g₁ k₂)) (singM (g₂ k₂)) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h2ω) (hcard_s _ _)).1
            constructor
            · intro h1; rw [hcompat_st.2 a h1]; exact appM_mem hbij2.1.1 h1
            · intro h2
              obtain ⟨a', ha', ha'eq⟩ := hbij2.2 _ h2
              have hsub : (N ⬝ₘ singM (g₁ k₂)) ⊆ₘ (N ⬝ₘ s) := by
                have : (singM (g₁ k₂) ∩ₘ s) = singM (g₁ k₂) := extM fun z => by rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inr h'⟩⟩
                rw [← this, ← hN_inter _ _ (singM_mem_subLe2M h12ω) hs_ω]; exact fun z hz => (mem_interM.mp hz).2
              have heq := hbij_st.1.2 a ha a' (hsub a' ha') ((hcompat_st.2 a' ha').symm ▸ ha'eq.symm)
              exact heq ▸ ha'
          constructor
          · rw [← pushCond_restrictSet hxf hbij_st.1 hdx hzw1]
            exact pushCond_id (restrictSet_mem_finPartFunsM hxf) (by rw [domM_restrictSet hxf]; exact fun z hz => (mem_interM.mp hz).2)
              (fun a ha => (hcompat_st.1 a ha).trans (hh_id _ (singM_mem_subLe2M h1ω) a ha))
          · rw [← pushCond_restrictSet hxf hbij_st.1 hdx hzw2]
            exact pushCond_congr (restrictSet_mem_finPartFunsM hxf) (fun a ha => by
              rw [domM_restrictSet hxf] at ha; exact hcompat_st.2 a (mem_interM.mp ha).2)
        have hr1 := hrest_q r hrf' hdr
        have hr2 := hrest_q r' hr'f' hdr'
        have hθ1_in : (θ ⬝ₘ g₁ k₁) ∈ₘ (N ⬝ₘ s) := by
          have h1 := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₁) h1ω).1
          have hsub : (N ⬝ₘ singM (g₁ k₁)) ⊆ₘ (N ⬝ₘ s) := by
            have : (singM (g₁ k₁) ∩ₘ s) = singM (g₁ k₁) := extM fun z => by rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inl h'⟩⟩
            rw [← this, ← hN_inter _ _ (singM_mem_subLe2M h1ω) hs_ω]; exact fun z hz => (mem_interM.mp hz).2
          exact hsub _ h1
        have hθ2_in : (θ ⬝ₘ g₁ k₂) ∈ₘ (N ⬝ₘ s) := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₁) (g₁ k₂) h1ω h12ω hlt1).1
        have hθ1_map : ((h ⬝ₘ opairM s t) ⬝ₘ (θ ⬝ₘ g₁ k₁)) = (θ ⬝ₘ g₁ k₁) := by
          have h1 := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₁) h1ω).1
          exact (hcompat_st.1 _ h1).trans (hh_id _ (singM_mem_subLe2M h1ω) _ h1)
        have hθ2_map : ((h ⬝ₘ opairM s t) ⬝ₘ (θ ⬝ₘ g₁ k₂)) = (θ ⬝ₘ g₂ k₂) := by
          have h1 := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₂) h12ω).1
          exact (hcompat_st.2 _ h1).trans (hh_θ (g₁ k₂) (g₂ k₂) h12ω h2ω)
        have he1_3 := hSB.2.2.1; have he2_3 := hSB.2.2.2.1
        refine ⟨q₁, q₂, hq₁P, hq₂P, domM_pushCond_sub hrf' hbij_st.1 hdr, domM_pushCond_sub hr'f' hbij_st.1 hdr', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr1.1]
          have h1 := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₁)) hp₁'f hrf' hler
          have hsub_M1 : (N ⬝ₘ singM (g₁ k₁)) ⊆ₘ Mset N w₁ := fun z hz => mem_Mset.mpr ⟨singM (g₁ k₁), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem k₁ hk1)).1, hz⟩
          have h2 : pleIter pc₁ (restrictSet p₁' (N ⬝ₘ singM (g₁ k₁))) := by
            have := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₁)) hpc₁f (restrictSet_mem_finPartFunsM hp₁'f) hpc₁_ge
            rw [restrictSet_restrictSet] at this
            have heq : (Mset N w₁ ∩ₘ (N ⬝ₘ singM (g₁ k₁))) = (N ⬝ₘ singM (g₁ k₁)) := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨hsub_M1 z hz, hz⟩⟩
            rw [heq] at this; exact pleIter_trans (pleIter_restrictSet hpc₁f) this
          exact pleIter_trans h2 h1
        · rw [hr1.2]
          have h1 := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₂)) hp₁'f hrf' hler
          have hsub_M1 : (N ⬝ₘ singM (g₁ k₂)) ⊆ₘ Mset N w₁ := fun z hz => mem_Mset.mpr ⟨singM (g₁ k₂), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem k₂ hk2)).1, hz⟩
          have h2 : pleIter (restrictSet pc₁ (N ⬝ₘ singM (g₁ k₂))) (restrictSet r (N ⬝ₘ singM (g₁ k₂))) := by
            have := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₂)) hpc₁f (restrictSet_mem_finPartFunsM hp₁'f) hpc₁_ge
            rw [restrictSet_restrictSet] at this
            have heq : (Mset N w₁ ∩ₘ (N ⬝ₘ singM (g₁ k₂))) = (N ⬝ₘ singM (g₁ k₂)) := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨hsub_M1 z hz, hz⟩⟩
            rw [heq] at this; exact pleIter_trans this h1
          have hbij2 := (hh_bij (singM (g₁ k₂)) (singM (g₂ k₂)) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h2ω) (hcard_s _ _)).1
          have h3 := pushCond_pleIter (restrictSet_mem_finPartFunsM hpc₁f) (restrictSet_mem_finPartFunsM hrf') hbij2.1
            (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2) (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M h2ω))) h2
          rw [← hpc_match k₂ hk2] at h3
          exact pleIter_trans (pleIter_restrictSet hpc₂f) h3
        · exact hcr.elim
            (fun h1 => Or.inl (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₁ r hθ1_in hθ2_in he1_3 hrP hdr).mp h1; rwa [hθ1_map, hθ2_map] at this))
            (fun h2 => Or.inr (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₂ r hθ1_in hθ2_in he2_3 hrP hdr).mp h2; rwa [hθ1_map, hθ2_map] at this))
        · exact hcr'.elim
            (fun h1 => Or.inl (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₁ r' hθ1_in hθ2_in he1_3 hr'P hdr').mp h1; rwa [hθ1_map, hθ2_map] at this))
            (fun h2 => Or.inr (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₂ r' hθ1_in hθ2_in he2_3 hr'P hdr').mp h2; rwa [hθ1_map, hθ2_map] at this))
        · rw [hr2.1, hr1.2, hsr1]
          exact (pushCond_comp (restrictSet_mem_finPartFunsM hrf') (by rw [domM_restrictSet hrf']; exact fun z hz => (mem_interM.mp hz).2)
            (fun a ha => hh_comp (singM (g₁ k₂)) (singM (g₂ k₂)) (singM (g₁ k₁)) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h2ω) (singM_mem_subLe2M h1ω)
              (hcard_s _ _) (hcard_s _ _) a ha)).symm
        · rw [hr2.2, hr1.1, hsr2]
          exact pushCond_comp (restrictSet_mem_finPartFunsM hrf') (by rw [domM_restrictSet hrf']; exact fun z hz => (mem_interM.mp hz).2)
            (fun a ha => hh_comp (singM (g₁ k₁)) (singM (g₁ k₂)) (singM (g₂ k₂)) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h2ω)
              (hcard_s _ _) (hcard_s _ _) a ha)
      · exact (hne heq).elim
      · -- Case `k₂ < k₁` (`F₂`): `g₁ k₂ < g₁ k₁` in `p₁ ⬝ₘ β`; transport `(r', r)` via `h_{{g₁ k₂, g₁ k₁}, {g₁ k₁, g₂ k₂}}`!
        have hlt2 : g₁ k₂ ∈ₘ g₁ k₁ := (hsp_d1.2.2 k₂ k₁ hk2 hk1).mp hgt
        obtain ⟨r, r', hrP, hr'P, hdr, hdr', hler, hcr, hcr', hsr1, hsr2⟩ := hvp₁.2.2 (g₁ k₂) (g₁ k₁) hg1_k2_in hg1_in hlt2
        have hrf' := ((hQ.2.2.2.2.2 β hβ_s r).mp hrP).1
        have hr'f' := ((hQ.2.2.2.2.2 β hβ_s r').mp hr'P).1
        set s := pairM (g₁ k₂) (g₁ k₁)
        set t := pairM (g₁ k₁) (g₂ k₂)
        have hs_ω := pairM_mem_subLe2M h12ω h1ω
        have ht_ω := pairM_mem_subLe2M h1ω h2ω
        have hst_c : cardM s = cardM t := hcard_p _ _ _ _ hlt2 (hg_lt k₁ k₂ hk1 hk2)
        have hbij_st := (hh_bij s t hs_ω ht_ω hst_c).1
        set q₁ := pushCond (h ⬝ₘ opairM s t) r'
        set q₂ := pushCond (h ⬝ₘ opairM s t) r
        have hq₁P : q₁ ∈ₘ (iterPseq Q ⬝ₘ β) := hpush_cl s t hs_ω ht_ω hst_c r' hr'P hdr'
        have hq₂P : q₂ ∈ₘ (iterPseq Q ⬝ₘ β) := hpush_cl s t hs_ω ht_ω hst_c r hrP hdr
        have hcompat_st := hh_compat (g₁ k₂) (g₁ k₁) (g₁ k₁) (g₂ k₂) h12ω h1ω h1ω h2ω hlt2 (hg_lt k₁ k₂ hk1 hk2)
        have hrest_q : ∀ (x : M), x ∈ₘ finPartFunsM β → domM x ⊆ₘ (N ⬝ₘ s) →
            restrictSet (pushCond (h ⬝ₘ opairM s t) x) (N ⬝ₘ singM (g₁ k₁)) =
              pushCond (h ⬝ₘ opairM (singM (g₁ k₂)) (singM (g₁ k₁))) (restrictSet x (N ⬝ₘ singM (g₁ k₂))) ∧
            restrictSet (pushCond (h ⬝ₘ opairM s t) x) (N ⬝ₘ singM (g₂ k₂)) =
              pushCond (h ⬝ₘ opairM (singM (g₁ k₁)) (singM (g₂ k₂))) (restrictSet x (N ⬝ₘ singM (g₁ k₁))) := fun x hxf hdx => by
          have hzw1 : ∀ a : M, a ∈ₘ (N ⬝ₘ s) → (a ∈ₘ (N ⬝ₘ singM (g₁ k₂)) ↔ ((h ⬝ₘ opairM s t) ⬝ₘ a) ∈ₘ (N ⬝ₘ singM (g₁ k₁))) := fun a ha => by
            have hbij1 := (hh_bij (singM (g₁ k₂)) (singM (g₁ k₁)) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h1ω) (hcard_s _ _)).1
            constructor
            · intro h1; rw [hcompat_st.1 a h1]; exact appM_mem hbij1.1.1 h1
            · intro h2
              obtain ⟨a', ha', ha'eq⟩ := hbij1.2 _ h2
              have hsub : (N ⬝ₘ singM (g₁ k₂)) ⊆ₘ (N ⬝ₘ s) := by
                have : (singM (g₁ k₂) ∩ₘ s) = singM (g₁ k₂) := extM fun z => by rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inl h'⟩⟩
                rw [← this, ← hN_inter _ _ (singM_mem_subLe2M h12ω) hs_ω]; exact fun z hz => (mem_interM.mp hz).2
              exact (hbij_st.1.2 a ha a' (hsub a' ha') ((hcompat_st.1 a' ha').symm ▸ ha'eq.symm)) ▸ ha'
          have hzw2 : ∀ a : M, a ∈ₘ (N ⬝ₘ s) → (a ∈ₘ (N ⬝ₘ singM (g₁ k₁)) ↔ ((h ⬝ₘ opairM s t) ⬝ₘ a) ∈ₘ (N ⬝ₘ singM (g₂ k₂))) := fun a ha => by
            have hbij2 := (hh_bij (singM (g₁ k₁)) (singM (g₂ k₂)) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h2ω) (hcard_s _ _)).1
            constructor
            · intro h1; rw [hcompat_st.2 a h1]; exact appM_mem hbij2.1.1 h1
            · intro h2
              obtain ⟨a', ha', ha'eq⟩ := hbij2.2 _ h2
              have hsub : (N ⬝ₘ singM (g₁ k₁)) ⊆ₘ (N ⬝ₘ s) := by
                have : (singM (g₁ k₁) ∩ₘ s) = singM (g₁ k₁) := extM fun z => by rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inr h'⟩⟩
                rw [← this, ← hN_inter _ _ (singM_mem_subLe2M h1ω) hs_ω]; exact fun z hz => (mem_interM.mp hz).2
              exact (hbij_st.1.2 a ha a' (hsub a' ha') ((hcompat_st.2 a' ha').symm ▸ ha'eq.symm)) ▸ ha'
          exact ⟨by rw [← pushCond_restrictSet hxf hbij_st.1 hdx hzw1]; exact pushCond_congr (restrictSet_mem_finPartFunsM hxf) (fun a ha => by rw [domM_restrictSet hxf] at ha; exact hcompat_st.1 a (mem_interM.mp ha).2),
                 by rw [← pushCond_restrictSet hxf hbij_st.1 hdx hzw2]; exact pushCond_congr (restrictSet_mem_finPartFunsM hxf) (fun a ha => by rw [domM_restrictSet hxf] at ha; exact hcompat_st.2 a (mem_interM.mp ha).2)⟩
        have hr1 := hrest_q r' hr'f' hdr'
        have hr2 := hrest_q r hrf' hdr
        have hθ1_in : (θ ⬝ₘ g₁ k₂) ∈ₘ (N ⬝ₘ s) := by
          have h1 := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₂) h12ω).1
          have hsub : (N ⬝ₘ singM (g₁ k₂)) ⊆ₘ (N ⬝ₘ s) := by
            have : (singM (g₁ k₂) ∩ₘ s) = singM (g₁ k₂) := extM fun z => by rw [mem_interM, mem_singM, mem_pairM]; exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inl h'⟩⟩
            rw [← this, ← hN_inter _ _ (singM_mem_subLe2M h12ω) hs_ω]; exact fun z hz => (mem_interM.mp hz).2
          exact hsub _ h1
        have hθ2_in : (θ ⬝ₘ g₁ k₁) ∈ₘ (N ⬝ₘ s) := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₂) (g₁ k₁) h12ω h1ω hlt2).1
        have hθ1_map : ((h ⬝ₘ opairM s t) ⬝ₘ (θ ⬝ₘ g₁ k₂)) = (θ ⬝ₘ g₁ k₁) := by
          have h1 := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₂) h12ω).1
          exact (hcompat_st.1 _ h1).trans (hh_θ (g₁ k₂) (g₁ k₁) h12ω h1ω)
        have hθ2_map : ((h ⬝ₘ opairM s t) ⬝ₘ (θ ⬝ₘ g₁ k₁)) = (θ ⬝ₘ g₂ k₂) := by
          have h1 := (hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ k₁) h1ω).1
          exact (hcompat_st.2 _ h1).trans (hh_θ (g₁ k₁) (g₂ k₂) h1ω h2ω)
        have he1_3 := hSB.2.2.1; have he2_3 := hSB.2.2.2.1
        have hq₁_res1 : restrictSet q₁ (N ⬝ₘ singM (g₁ k₁)) = restrictSet r (N ⬝ₘ singM (g₁ k₁)) := by
          rw [hr1.1, hsr1, pushCond_comp (restrictSet_mem_finPartFunsM hrf') (by rw [domM_restrictSet hrf']; exact fun z hz => (mem_interM.mp hz).2)
            (fun a ha => hh_comp (singM (g₁ k₁)) (singM (g₁ k₂)) (singM (g₁ k₁)) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h1ω) (hcard_s _ _) (hcard_s _ _) a ha)]
          exact pushCond_id (restrictSet_mem_finPartFunsM hrf') (by rw [domM_restrictSet hrf']; exact fun z hz => (mem_interM.mp hz).2) (hh_id _ (singM_mem_subLe2M h1ω))
        have hq₁_res2 : restrictSet q₁ (N ⬝ₘ singM (g₂ k₂)) =
            pushCond (h ⬝ₘ opairM (singM (g₁ k₂)) (singM (g₂ k₂))) (restrictSet r (N ⬝ₘ singM (g₁ k₂))) := by
          rw [hr1.2, hsr2]
          exact pushCond_comp (restrictSet_mem_finPartFunsM hrf') (by rw [domM_restrictSet hrf']; exact fun z hz => (mem_interM.mp hz).2)
            (fun a ha => hh_comp (singM (g₁ k₂)) (singM (g₁ k₁)) (singM (g₂ k₂)) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h2ω) (hcard_s _ _) (hcard_s _ _) a ha)
        refine ⟨q₁, q₂, hq₁P, hq₂P, domM_pushCond_sub hr'f' hbij_st.1 hdr', domM_pushCond_sub hrf' hbij_st.1 hdr, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hq₁_res1]
          have h1 := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₁)) hp₁'f hrf' hler
          have hsub_M1 : (N ⬝ₘ singM (g₁ k₁)) ⊆ₘ Mset N w₁ := fun z hz => mem_Mset.mpr ⟨singM (g₁ k₁), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem k₁ hk1)).1, hz⟩
          have h2 : pleIter pc₁ (restrictSet p₁' (N ⬝ₘ singM (g₁ k₁))) := by
            have := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₁)) hpc₁f (restrictSet_mem_finPartFunsM hp₁'f) hpc₁_ge
            rw [restrictSet_restrictSet] at this
            have heq : (Mset N w₁ ∩ₘ (N ⬝ₘ singM (g₁ k₁))) = (N ⬝ₘ singM (g₁ k₁)) := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨hsub_M1 z hz, hz⟩⟩
            rw [heq] at this; exact pleIter_trans (pleIter_restrictSet hpc₁f) this
          exact pleIter_trans h2 h1
        · rw [hq₁_res2]
          have h1 := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₂)) hp₁'f hrf' hler
          have hsub_M1 : (N ⬝ₘ singM (g₁ k₂)) ⊆ₘ Mset N w₁ := fun z hz => mem_Mset.mpr ⟨singM (g₁ k₂), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem k₂ hk2)).1, hz⟩
          have h2 : pleIter (restrictSet pc₁ (N ⬝ₘ singM (g₁ k₂))) (restrictSet r (N ⬝ₘ singM (g₁ k₂))) := by
            have := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ k₂)) hpc₁f (restrictSet_mem_finPartFunsM hp₁'f) hpc₁_ge
            rw [restrictSet_restrictSet] at this
            have heq : (Mset N w₁ ∩ₘ (N ⬝ₘ singM (g₁ k₂))) = (N ⬝ₘ singM (g₁ k₂)) := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨hsub_M1 z hz, hz⟩⟩
            rw [heq] at this; exact pleIter_trans this h1
          have hbij2 := (hh_bij (singM (g₁ k₂)) (singM (g₂ k₂)) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h2ω) (hcard_s _ _)).1
          have h3 := pushCond_pleIter (restrictSet_mem_finPartFunsM hpc₁f) (restrictSet_mem_finPartFunsM hrf') hbij2.1
            (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2) (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M h2ω))) h2
          rw [← hpc_match k₂ hk2] at h3
          exact pleIter_trans (pleIter_restrictSet hpc₂f) h3
        · exact hcr'.elim
            (fun h1 => Or.inl (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₁ r' hθ1_in hθ2_in he1_3 hr'P hdr').mp h1; rwa [hθ1_map, hθ2_map] at this))
            (fun h2 => Or.inr (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₂ r' hθ1_in hθ2_in he2_3 hr'P hdr').mp h2; rwa [hθ1_map, hθ2_map] at this))
        · exact hcr.elim
            (fun h1 => Or.inl (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₁ r hθ1_in hθ2_in he1_3 hrP hdr).mp h1; rwa [hθ1_map, hθ2_map] at this))
            (fun h2 => Or.inr (by have := (hD_push s t hs_ω ht_ω hst_c _ _ e₂ r hθ1_in hθ2_in he2_3 hrP hdr).mp h2; rwa [hθ1_map, hθ2_map] at this))
        · rw [hr2.1, hq₁_res2]
          exact (pushCond_comp (restrictSet_mem_finPartFunsM hrf') (by rw [domM_restrictSet hrf']; exact fun z hz => (mem_interM.mp hz).2)
            (fun a ha => hh_comp (singM (g₁ k₂)) (singM (g₂ k₂)) (singM (g₁ k₁)) (singM_mem_subLe2M h12ω) (singM_mem_subLe2M h2ω) (singM_mem_subLe2M h1ω) (hcard_s _ _) (hcard_s _ _) a ha)).symm
        · rw [hr2.2, hq₁_res1]
    -- Phase 1+2: Off-diagonal `omegaM_ind` over `m ≤ astar` (nested over `n ≤ astar`) adding all `k₁ ≠ k₂` witnesses!
    -- Even cleaner: build ONE condition `U_off ∈ P_β` extending `U₀` such that:
    -- (a) `domM U_off ⊆ domM U₀ ∪ ⋃_{k₁ ≠ k₂ ∈ astar} (N_{pairM (g₁ k₁) (g₂ k₂)} \ (N_{singM (g₁ k₁)} ∪ N_{singM (g₂ k₂)}))`
    -- (b) `restrictSet U_off (domM U₀) = U₀` (so `U_off` STILL equals `pc_ℓ` on `N_{g_ℓ k} \ N_∅` AND equals `U₀` on `N_∅`!)
    -- (c) `∀ k₁ k₂ ∈ astar, k₁ ≠ k₂ → g₁ k₁ ∈ p₁ ⬝ₘ β → g₂ k₂ ∈ p₂ ⬝ₘ β → HasWit (g₁ k₁) (g₂ k₂) U_off`!
    -- Notice: to avoid defining `HasWit` inside `Def1`, carry `U` in `omegaM_ind` over `n ≤ astar` using `Def1` on `(k₁, k₂) ↦ HasWit`?
    -- Wait: `HasWit (g₁ k₁) (g₂ k₂) U` is ONLY used inside `omegaM_ind` if we induct inside `M`!
    -- Let's check: `astar ∈ ω`, so `omegaM_ind` DOES need `Def1 M`!
    -- Even shorter: instead of encoding `HasWit` in `Def1 M`, just store a witness function `W_off : (astar × astar) → P_β`?
    -- NO! Even simpler: define `IsOffDiagCell k₁ k₂ γ` and `GoodOffDiag U` — OR notice that we can write ONE 10-line `Def1` for
    -- `∃ U ∈ P_β, pleIter U U₀ ∧ (domM U \ domM U₀ ⊆ ⋃_{k₁ < m, k₂ < n, k₁ ≠ k₂} Cell k₁ k₂) ∧ ∀ k₁ < m, ∀ k₂ < n, k₁ ≠ k₂ → g₁ k₁ ∈ p₁ ⬝ₘ β → (∃ q ∈ P_β, domM q ⊆ N_{pairM (g₁ k₁) (g₂ k₂)} ∧ pleIter U q ∧ ...)`!
    -- Wait: why write `HasWit` twice when `ValidSBCoordM` is ALREADY the exact predicate?
    -- Even better: for ANY fixed `k₁ ≠ k₂`, pick ONE concrete witness `witOff k₁ k₂` using `Classical.choose (hoffdiag_wit ...)`?
    -- No, `Classical.choose` isn't `DefFn1` unless we use `choiceM`!
    -- **WAIT A SECOND!! USE `choiceM` ON `{(k₁, k₂) ∈ astar × astar | k₁ ≠ k₂ ∧ g₁ k₁ ∈ p₁ ⬝ₘ β}`!**
    -- If we pick a function `wf : OffPairs → P_β` via `choiceM` (ONE single `choiceM` call!), then `F_off := {U₀} ∪ ranM wf` is a **FINITE SET** (image of a subset of `astar × astar`, which is finite!) of conditions in `P_β`!
    -- AND CHECK PAIRWISE COMPARABILITY OF `F_off = {U₀} ∪ ranM wf`!
    -- 1. Between `U₀` and `wf(k₁, k₂)`: on `N_{singM (g₁ k₁)} ∪ N_{singM (g₂ k₂)}`, `wf(k₁, k₂) ≤ pc₁, pc₂ ≤ U₀`, so `(wf(k₁, k₂) ⬝ₘ γ) ⊆ (U₀ ⬝ₘ γ)`! Outside `N_{singM (g₁ k₁)} ∪ N_{singM (g₂ k₂)}`, `domM U₀` is DISJOINT from `domM (wf(k₁, k₂))` (by `hU₀_cell_disj`)!
    -- 2. Between `wf(k₁, k₂)` and `wf(k₁', k₂')` (`(k₁, k₂) ≠ (k₁', k₂')`):
    --    THEIR DOMAINS ONLY OVERLAP IN `N_{singM (g₁ k₁)} ∪ N_{singM (g₂ k₂)} ∪ N_∅`! Wait: on `N_{singM (g₁ k₁)}`, BOTH `wf(k₁, k₂)` and `wf(k₁, k₂')` are `≤ pc₁`, which might NOT be comparable with EACH OTHER if `pc₁(γ)` is in `sbCondsM`!!
    --    **AHA!!** THAT'S WHY `unionFinConds` on `F_off` directly would fail if two `wf`'s share `N_{g₁ k₁}` — WHEREAS taking **`q_cell := wf(k₁, k₂) \ (N_{g₁ k₁} ∪ N_{g₂ k₂})`** HAS **COMPLETELY PAIRWISE DISJOINT DOMAINS** ACROSS ALL `(k₁, k₂)` AND IS COMPLETELY DISJOINT FROM `domM U₀`!!
    -- **STOP EVERYTHING!! READ THAT AGAIN!!**
    -- Let `U_off := U₀ ∪ ⋃_{(k₁, k₂) ∈ OffPairs} (wf(k₁, k₂) ↾ (β \ (N_{singM (g₁ k₁)} ∪ N_{singM (g₂ k₂)})))`!!
    -- 1. ALL pieces `U₀` and `wf(k₁, k₂) \ (N_{g₁ k₁} ∪ N_{g₂ k₂})` HAVE **100% PAIRWISE DISJOINT DOMAINS**!!
    -- 2. So `U_off` IS A FINITE PARTIAL FUNCTION (`∈ finPartFunsM β`), EXTENDING `U₀` AND EXTENDING EVERY `wf(k₁, k₂)` (because on `N_{g₁ k₁} ∪ N_{g₂ k₂}`, `U₀` ALREADY extends `pc₁` and `pc₂`, which extend `wf(k₁, k₂)`!!)!
    -- 3. Therefore EVERY coordinate `γ ∈ domM U_off` either comes from `U₀` (where `U_off` extends `U₀`!) or from ONE UNIQUE `wf(k₁, k₂)` (where `U_off` extends `wf(k₁, k₂)`!) — SO **`U_off ∈ P_β`** IN **10 LINES** WITH ZERO `omegaM_ind` AND ZERO `Def1` FOR `HasWit`!!
    -- **OH!! MY!! GOD!! THAT IS GENIUS!!**
    -- Let's check Phase 3 (diagonal `k ∈ astar`) too!
    -- In Phase 3, `k ∈ astar` has `domM q₁(k) ⊆ N_{pairM (g₁ k) (g₂ k)}`:
    -- - Different `k₁ ≠ k₂` ONLY overlap in `N_∅`!
    -- - Outside `N_∅`, `N_{pairM (g₁ k) (g₂ k)} \ N_∅` are **100% PAIRWISE DISJOINT** across `k ∈ astar`!
    -- - And `U_off` only touches `N_{pairM (g₁ k) (g₂ k)}` inside `N_{singM (g₁ k)} ∪ N_{singM (g₂ k)}`, where `U_off = U₀ = pc_ℓ` (below `q₁(k)`!)!
    -- - So Phase 3 ONLY needs a TINY 3-variable `omegaM_ind` on `m ≤ astar` tracking `U ∈ P_β` with `pleIter U U_off`, `domM U ⊆ domM U_off ∪ ⋃_{k < m} N_{pairM (g₁ k) (g₂ k)}`, and `∀ k < m, g₁ k ∈ p₁ ⬝ₘ β → HasWit (g₁ k) (g₂ k) U`!
    -- Helper: `(U ∪ₘ singM (opairM β (pairM ξ ζ))) ∈ₘ P_{β+1} ↔ HasWit ξ ζ U` for `U ∈ P_β` extending `U₀`!
    have hrB_ge : ∀ ξ : M, ξ ∈ₘ ((p₁ ⬝ₘ β) ∪ₘ (p₂ ⬝ₘ β)) → pleIter U₀ (rB ⬝ₘ ξ) := fun ξ hξ => by
      rcases mem_unionM.mp hξ with h1 | h2
      · exact pleIter_trans hU₀_ge_p₁' ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).2 β hβp₁).2 he1 |>.2.1 ξ h1)
      · exact pleIter_trans hU₀_ge_p₂' ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₂).mp hp₂).2 β hβp₂).2 he1 |>.2.1 ξ h2)
    have hP_sβ_iff_HasWit : ∀ U ξ ζ : M, U ∈ₘ (iterPseq Q ⬝ₘ β) → pleIter U U₀ →
        ξ ∈ₘ ((p₁ ⬝ₘ β) ∪ₘ (p₂ ⬝ₘ β)) → ζ ∈ₘ ((p₁ ⬝ₘ β) ∪ₘ (p₂ ⬝ₘ β)) → ξ ∈ₘ ζ →
        ((U ∪ₘ singM (opairM β (pairM ξ ζ))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β) ↔ HasWit ξ ζ U) := by
      intro U ξ ζ hUP hUU₀ hξW hζW hξζ
      have hξ_ω₁ : ξ ∈ₘ ω₁ := (mem_unionM.mp hξW).elim
        (fun h1 => (mem_finSubM.mp hw₁).1 ξ (hpβ₁_sub hβp₁ ξ h1))
        (fun h2 => (mem_finSubM.mp hw₂).1 ξ (hpβ₂_sub hβp₂ ξ h2))
      have hζ_ω₁ : ζ ∈ₘ ω₁ := (mem_unionM.mp hζW).elim
        (fun h1 => (mem_finSubM.mp hw₁).1 ζ (hpβ₁_sub hβp₁ ζ h1))
        (fun h2 => (mem_finSubM.mp hw₂).1 ζ (hpβ₂_sub hβp₂ ζ h2))
      have hpair_sb : pairM ξ ζ ∈ₘ sbCondsM M := mem_sbCondsM.mpr
        ⟨fun z hz => (mem_pairM.mp hz).elim (· ▸ hξ_ω₁) (· ▸ hζ_ω₁), by
          have : pairM ξ ζ = insertM ξ (singM ζ) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
          rw [this]; exact isFiniteM_insert (isFiniteM_singM ζ)⟩
      constructor
      · intro hmem
        have hUf := ((hQ.2.2.2.2.2 β hβ_s U).mp hUP).1
        have hU'f := ((hQ.2.2.2.2.2 (succOrdM β) hsβ _).mp hmem).1
        have hβin : β ∈ₘ domM (U ∪ₘ singM (opairM β (pairM ξ ζ))) :=
          mem_domM.mpr ⟨pairM ξ ζ, mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))⟩
        have hval : ((U ∪ₘ singM (opairM β (pairM ξ ζ))) ⬝ₘ β) = pairM ξ ζ :=
          appM_eq_of_mem (isFuncM_of_finPartFunsM hU'f) (mem_unionM.mpr (Or.inr (mem_singM.mpr rfl)))
        have hrest : restrictSet (U ∪ₘ singM (opairM β (pairM ξ ζ))) β = U := extM fun z => by
          rw [mem_restrictSet, mem_unionM, mem_singM]
          constructor
          · rintro ⟨hzU | rfl, hzβ⟩
            · exact hzU
            · rw [fstM_opairM] at hzβ; exact (mem_irreflM β hzβ).elim
          · intro hzU
            rcases (mem_finPartFunsM.mp hUf).2.2.1 z hzU with ⟨γ, v, rfl⟩
            rw [fstM_opairM]; exact ⟨Or.inl hzU, domM_sub_of_finPartFunsM hUf γ (mem_domM.mpr ⟨v, hzU⟩)⟩
        have hv := (((hQ.2.2.2.2.2 (succOrdM β) hsβ _).mp hmem).2 β hβin).2 he1
        dsimp only [ValidSBCoordM] at hv
        rw [hval, hrest] at hv
        exact hv.2.2 ξ ζ (mem_pairM.mpr (Or.inl rfl)) (mem_pairM.mpr (Or.inr rfl)) hξζ
      · intro hW
        refine (extend_top_sb hQ hβ he1 hUP hpair_sb (fun a ha => ?_) (fun a b ha hb hab => ?_)).1
        · rcases mem_pairM.mp ha with ha1 | ha2
          · rw [ha1]; exact pleIter_trans hUU₀ (hrB_ge ξ hξW)
          · rw [ha2]; exact pleIter_trans hUU₀ (hrB_ge ζ hζW)
        · rcases mem_pairM.mp ha with ha1 | ha2 <;> rcases mem_pairM.mp hb with hb1 | hb2
          · rw [ha1, hb1] at hab; exact (mem_irreflM _ hab).elim
          · rw [ha1, hb2]; exact hW
          · rw [ha2, hb1] at hab; exact (mem_irreflM _ ((isOrdinalM_mem hω₁_ord hζ_ω₁).1 ξ hξζ ζ hab)).elim
          · rw [ha2, hb2] at hab; exact (mem_irreflM _ hab).elim
    -- Reusable `Def1` builder for `U ↦ (U ∪ₘ singM (opairM β (pairM x y))) ∈ₘ P_{β+1}` as a `Def3` in `(U, x, y)`!
    have hWit_def3 : Def3 M (fun U x y => (U ∪ₘ singM (opairM β (pairM x y))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
      -- 0=U, 1=x, 2=y, 3=pairM x y, 4=opairM β 3, 5=singM 4, 6=U ∪ₘ 5
      have h7 : Definable M (fun xs : Fin 7 → M =>
          pairM (xs 1) (xs 2) = xs 3 ∧ opairM β (xs 3) = xs 4 ∧ singM (xs 4) = xs 5 ∧
          (xs 0 ∪ₘ xs 5) = xs 6 ∧ xs 6 ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) :=
        (defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
          (((DefFn2.fix_left defFn2_opairM β).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
            ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
              ((defFn2_unionM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
                ((Def1.mem_const (iterPseq Q ⬝ₘ succOrdM β)).reindex (fun _ : Fin 1 => 6)))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7)))).iff_of_equiv fun xs =>
        ⟨fun ⟨pr, op, sg, un, h1, h2, h3, h4, h5⟩ => by
           have h1' : pairM (xs 1) (xs 2) = pr := h1; have h2' : opairM β pr = op := h2
           have h3' : singM op = sg := h3; have h4' : (xs 0 ∪ₘ sg) = un := h4
           dsimp only; rw [h1', h2', h3', h4']; exact h5,
         fun h' => ⟨pairM (xs 1) (xs 2), opairM β (pairM (xs 1) (xs 2)), singM (opairM β (pairM (xs 1) (xs 2))),
           xs 0 ∪ₘ singM (opairM β (pairM (xs 1) (xs 2))), rfl, rfl, rfl, rfl, h'⟩⟩
    -- Helper: disjointness of two distinct cross-pair cells `N_{ {g₁ k₁, g₂ k₂} } \ (N_{ {g₁ k₁} } ∪ N_{ {g₂ k₂} })`!
    have hcell_disj : ∀ k₁ k₂ k₁' k₂' γ : M, k₁ ∈ₘ astar → k₂ ∈ₘ astar → k₁' ∈ₘ astar → k₂' ∈ₘ astar →
        (k₁ ≠ k₁' ∨ k₂ ≠ k₂') →
        γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) → γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁') (g₂ k₂')) →
        γ ∈ₘ (N ⬝ₘ singM (g₁ k₁)) ∨ γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)) := fun k₁ k₂ k₁' k₂' γ h1 h2 h1' h2' hne hγ1 hγ2 => by
      have hm : γ ∈ₘ ((N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∩ₘ (N ⬝ₘ pairM (g₁ k₁') (g₂ k₂'))) := mem_interM.mpr ⟨hγ1, hγ2⟩
      rw [hN_inter _ _ (pairM_mem_subLe2M (hg₁_ω₁ k₁ h1) (hg₂_ω₁ k₂ h2)) (pairM_mem_subLe2M (hg₁_ω₁ k₁' h1') (hg₂_ω₁ k₂' h2'))] at hm
      have hne_g1 : k₁ ≠ k₁' → g₁ k₁ ≠ g₁ k₁' := fun h he => h (hsp_d1.2.1.1.2 k₁ h1 k₁' h1' he)
      have hne_g2 : k₂ ≠ k₂' → g₂ k₂ ≠ g₂ k₂' := fun h he => h (hsp_d2.2.1.1.2 k₂ (hcard12 ▸ h2) k₂' (hcard12 ▸ h2') he)
      have hne_12 : ∀ a b : M, a ∈ₘ astar → b ∈ₘ astar → g₁ a ≠ g₂ b := fun a b ha hb he => mem_irreflM _ (he ▸ hg_lt a b ha hb)
      have hsub : (pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂')) ⊆ₘ singM (g₁ k₁) ∨
                  (pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂')) ⊆ₘ singM (g₂ k₂) := by
        rcases hne with hn1 | hn2
        · refine Or.inr fun z hz => ?_
          rcases mem_pairM.mp (mem_interM.mp hz).1 with rfl | rfl
          · rcases mem_pairM.mp (mem_interM.mp hz).2 with he | he
            · exact (hne_g1 hn1 he).elim
            · exact (hne_12 k₁ k₂' h1 h2' he).elim
          · exact mem_singM.mpr rfl
        · refine Or.inl fun z hz => ?_
          rcases mem_pairM.mp (mem_interM.mp hz).1 with rfl | rfl
          · exact mem_singM.mpr rfl
          · rcases mem_pairM.mp (mem_interM.mp hz).2 with he | he
            · exact (hne_12 k₁' k₂ h1' h2 he.symm).elim
            · exact (hne_g2 hn2 he).elim
      rcases hsub with hs1 | hs2
      · refine Or.inl ?_
        have heq : ((pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂')) ∩ₘ singM (g₁ k₁)) =
            (pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂')) := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun hz => ⟨hz, hs1 z hz⟩⟩
        have hNsub : (N ⬝ₘ (pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂'))) ⊆ₘ (N ⬝ₘ singM (g₁ k₁)) := by
          rw [← heq, ← hN_inter _ _ (interM_mem_subLe2M (pairM_mem_subLe2M (hg₁_ω₁ k₁ h1) (hg₂_ω₁ k₂ h2))
            (pairM_mem_subLe2M (hg₁_ω₁ k₁' h1') (hg₂_ω₁ k₂' h2'))) (singM_mem_subLe2M (hg₁_ω₁ k₁ h1))]
          exact fun z hz => (mem_interM.mp hz).2
        exact hNsub γ hm
      · refine Or.inr ?_
        have heq : ((pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂')) ∩ₘ singM (g₂ k₂)) =
            (pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂')) := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun hz => ⟨hz, hs2 z hz⟩⟩
        have hNsub : (N ⬝ₘ (pairM (g₁ k₁) (g₂ k₂) ∩ₘ pairM (g₁ k₁') (g₂ k₂'))) ⊆ₘ (N ⬝ₘ singM (g₂ k₂)) := by
          rw [← heq, ← hN_inter _ _ (interM_mem_subLe2M (pairM_mem_subLe2M (hg₁_ω₁ k₁ h1) (hg₂_ω₁ k₂ h2))
            (pairM_mem_subLe2M (hg₁_ω₁ k₁' h1') (hg₂_ω₁ k₂' h2'))) (singM_mem_subLe2M (hg₂_ω₁ k₂ h2))]
          exact fun z hz => (mem_interM.mp hz).2
        exact hNsub γ hm
    -- Phase 1+2: Off-diagonal `U_off ∈ P_β` via `omegaM_ind` on `m ≤ astar` (outer) and `n ≤ astar` (inner)!
    -- Invariant `OffInv m n U`: `U ∈ P_β ∧ pleIter U U₀ ∧ (domM U ⊆ domM U₀ ∪ ⋃_{k₁ < m, k₂ < n, k₁ ≠ k₂} Cell k₁ k₂) ∧`
    -- `(∀ γ ∈ domM U₀, (U ⬝ₘ γ) = (U₀ ⬝ₘ γ)) ∧ ∀ k₁ < m, ∀ k₂ < n, k₁ ≠ k₂ → g₁ k₁ ∈ p₁ ⬝ₘ β → g₂ k₂ ∈ p₂ ⬝ₘ β → (U ∪ₘ {(β, {g₁ k₁, g₂ k₂})}) ∈ P_{β+1}`!
    have hOff_exists : ∃ U_off : M, U_off ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter U_off U₀ ∧
        (∀ γ : M, γ ∈ₘ domM U_off → γ ∈ₘ domM U₀ ∨
          ∃ k₁ k₂ : M, k₁ ∈ₘ astar ∧ k₂ ∈ₘ astar ∧ k₁ ≠ k₂ ∧
            γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ k₁))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) ∧
        (∀ γ : M, γ ∈ₘ domM U₀ → (U_off ⬝ₘ γ) = (U₀ ⬝ₘ γ)) ∧
        (∀ k₁ k₂ : M, k₁ ∈ₘ astar → k₂ ∈ₘ astar → k₁ ≠ k₂ → g₁ k₁ ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
          (U_off ∪ₘ singM (opairM β (pairM (g₁ k₁) (g₂ k₂)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
      -- Induct on `m ∈ succOrdM astar` (and for fixed `m`, induct on `n ∈ succOrdM astar` adding `(m, n)` when `m ≠ n`)!
      have hg₁_def : DefFn1 M g₁ := DefFn2.fix_left defFn2_appM (ordCollapseM (w₁ \ₘ wstar))
      have hg₂_def : DefFn1 M g₂ := DefFn2.fix_left defFn2_appM (ordCollapseM (w₂ \ₘ wstar))
      -- Helper step: adding ONE off-diagonal pair `(k₁, k₂)` (`k₁ ≠ k₂`) to any `U ∈ P_β` whose domain avoids `Cell k₁ k₂`!
      have hOff_step : ∀ U k₁ k₂ : M, U ∈ₘ (iterPseq Q ⬝ₘ β) → pleIter U U₀ →
          (∀ γ : M, γ ∈ₘ domM U₀ → (U ⬝ₘ γ) = (U₀ ⬝ₘ γ)) →
          k₁ ∈ₘ astar → k₂ ∈ₘ astar → k₁ ≠ k₂ →
          (∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) → γ ∈ₘ (N ⬝ₘ singM (g₁ k₁)) ∨ γ ∈ₘ (N ⬝ₘ singM (g₂ k₂))) →
          g₁ k₁ ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
          ∃ U' : M, U' ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter U' U ∧
            (∀ γ : M, γ ∈ₘ domM U' → γ ∈ₘ domM U ∨
              (γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ k₁))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂))))) ∧
            (∀ γ : M, γ ∈ₘ domM U₀ → (U' ⬝ₘ γ) = (U₀ ⬝ₘ γ)) ∧
            (U' ∪ₘ singM (opairM β (pairM (g₁ k₁) (g₂ k₂)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β) := by
        intro U k₁ k₂ hUP hUU₀ hU_eq0 hk1 hk2 hne hU_avoid hg1_in hg2_in
        obtain ⟨q₁, q₂, hq₁P, hq₂P, hd₁, hd₂, hpc1_q, hpc2_q, hc1, hc2, hs1, hs2⟩ :=
          hoffdiag_wit k₁ k₂ hk1 hk2 hne hg1_in hg2_in
        have hUf := ((hQ.2.2.2.2.2 β hβ_s U).mp hUP).1
        have hq₁f := ((hQ.2.2.2.2.2 β hβ_s q₁).mp hq₁P).1
        -- Show `U` and `q₁` are coordinatewise comparable (`q₁(γ) ⊆ U(γ)` on every shared `γ`)!
        have hq₁_le_U_on_ov : ∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ domM q₁ → (q₁ ⬝ₘ γ) ⊆ₘ (U ⬝ₘ γ) := fun γ hγU hγq₁ => by
          rcases hU_avoid γ hγU (hd₁ γ hγq₁) with h1 | h2
          · have hγin : γ ∈ₘ domM (restrictSet q₁ (N ⬝ₘ singM (g₁ k₁))) := by rw [domM_restrictSet hq₁f]; exact mem_interM.mpr ⟨hγq₁, h1⟩
            have hle1 := pleIter_trans hUU₀ (pleIter_trans hU₀_ge_Umid (pleIter_trans hUmid_pc₁ hpc1_q))
            have hsub := hle1.2 γ hγin
            rwa [appM_restrictSet hq₁f hγq₁ h1] at hsub
          · have hγin : γ ∈ₘ domM (restrictSet q₁ (N ⬝ₘ singM (g₂ k₂))) := by rw [domM_restrictSet hq₁f]; exact mem_interM.mpr ⟨hγq₁, h2⟩
            have hle2 := pleIter_trans hUU₀ (pleIter_trans hU₀_ge_Umid (pleIter_trans hUmid_pc₂ hpc2_q))
            have hsub := hle2.2 γ hγin
            rwa [appM_restrictSet hq₁f hγq₁ h2] at hsub
        have hF_sub : pairM U q₁ ⊆ₘ (iterPseq Q ⬝ₘ β) := fun r hr => (mem_pairM.mp hr).elim (· ▸ hUP) (· ▸ hq₁P)
        have hF_fin : IsFiniteM (pairM U q₁) := by
          have : pairM U q₁ = insertM U (singM q₁) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
          rw [this]; exact isFiniteM_insert (isFiniteM_singM _)
        have hF_comp : ∀ r₁ r₂ : M, r₁ ∈ₘ pairM U q₁ → r₂ ∈ₘ pairM U q₁ → ∀ γ : M, γ ∈ₘ domM r₁ → γ ∈ₘ domM r₂ →
            (r₁ ⬝ₘ γ) ⊆ₘ (r₂ ⬝ₘ γ) ∨ (r₂ ⬝ₘ γ) ⊆ₘ (r₁ ⬝ₘ γ) := fun r₁ r₂ h1 h2 γ hγ1 hγ2 => by
          rcases mem_pairM.mp h1 with rfl | rfl <;> rcases mem_pairM.mp h2 with rfl | rfl
          · exact Or.inl (subM_refl _)
          · exact Or.inr (hq₁_le_U_on_ov γ hγ1 hγ2)
          · exact Or.inl (hq₁_le_U_on_ov γ hγ2 hγ1)
          · exact Or.inl (subM_refl _)
        obtain ⟨hU'P, hU'_ge⟩ := unionFinConds_mem_iter hQ hβ_s hF_sub hF_fin hF_comp
        have hF_pf : pairM U q₁ ⊆ₘ finPartFunsM β := fun r hr => ((hQ.2.2.2.2.2 β hβ_s r).mp (hF_sub r hr)).1
        obtain ⟨_, _, hU'_max, _⟩ := unionFinConds_spec hF_pf hF_fin hF_comp
        set U' := unionFinConds (pairM U q₁)
        have hU'_U : pleIter U' U := hU'_ge U (mem_pairM.mpr (Or.inl rfl))
        have hU'_q₁ : pleIter U' q₁ := hU'_ge q₁ (mem_pairM.mpr (Or.inr rfl))
        refine ⟨U', hU'P, hU'_U, fun γ hγ => ?_, fun γ hγ0 => ?_, ?_⟩
        · obtain ⟨r, hrF, hγr, _⟩ := hU'_max γ hγ
          rcases mem_pairM.mp hrF with hrU | hrq
          · rw [hrU] at hγr; exact Or.inl hγr
          · rw [hrq] at hγr
            by_cases h1 : γ ∈ₘ (N ⬝ₘ singM (g₁ k₁))
            · have hγin : γ ∈ₘ domM (restrictSet q₁ (N ⬝ₘ singM (g₁ k₁))) := by rw [domM_restrictSet hq₁f]; exact mem_interM.mpr ⟨hγr, h1⟩
              exact Or.inl (hUU₀.1 γ (hU₀_ge_Umid.1 γ (hUmid_pc₁.1 γ (hpc1_q.1 γ hγin))))
            · by_cases h2 : γ ∈ₘ (N ⬝ₘ singM (g₂ k₂))
              · have hγin : γ ∈ₘ domM (restrictSet q₁ (N ⬝ₘ singM (g₂ k₂))) := by rw [domM_restrictSet hq₁f]; exact mem_interM.mpr ⟨hγr, h2⟩
                exact Or.inl (hUU₀.1 γ (hU₀_ge_Umid.1 γ (hUmid_pc₂.1 γ (hpc2_q.1 γ hγin))))
              · exact Or.inr ⟨hd₁ γ hγr, h1, h2⟩
        · have hγU : γ ∈ₘ domM U := hUU₀.1 γ hγ0
          have hγU' : γ ∈ₘ domM U' := hU'_U.1 γ hγU
          obtain ⟨r, hrF, hγr, hreq⟩ := hU'_max γ hγU'
          rcases mem_pairM.mp hrF with hrU | hrq
          · rw [hrU] at hreq; exact hreq.trans (hU_eq0 γ hγ0)
          · rw [hrq] at hγr hreq
            have hsub1 : (q₁ ⬝ₘ γ) ⊆ₘ (U ⬝ₘ γ) := hq₁_le_U_on_ov γ hγU hγr
            have hsub2 : (U ⬝ₘ γ) ⊆ₘ (q₁ ⬝ₘ γ) := hreq ▸ hU'_U.2 γ hγU
            exact hreq.trans ((extM fun z => ⟨fun hz => hsub1 z hz, fun hz => hsub2 z hz⟩).trans (hU_eq0 γ hγ0))
        · exact (hP_sβ_iff_HasWit U' (g₁ k₁) (g₂ k₂) hU'P (pleIter_trans hU'_U hUU₀)
            (mem_unionM.mpr (Or.inl hg1_in)) (mem_unionM.mpr (Or.inr hg2_in)) (hg_lt k₁ k₂ hk1 hk2)).mpr
            ⟨q₁, q₂, hq₁P, hq₂P, hd₁, hd₂, hU'_q₁, hc1, hc2, hs1, hs2⟩
      -- Inner `Def1` helper for `n ≤ astar` at a fixed `m < astar` and `U_in`:
      have hOff_row : ∀ m U_in : M, m ∈ₘ astar → U_in ∈ₘ (iterPseq Q ⬝ₘ β) → pleIter U_in U₀ →
          (∀ γ : M, γ ∈ₘ domM U₀ → (U_in ⬝ₘ γ) = (U₀ ⬝ₘ γ)) →
          (∀ γ : M, γ ∈ₘ domM U_in → γ ∈ₘ domM U₀ ∨
            ∃ k₁ k₂ : M, k₁ ∈ₘ m ∧ k₂ ∈ₘ astar ∧ k₁ ≠ k₂ ∧
              γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ k₁))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) →
          ∃ U_out : M, U_out ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter U_out U_in ∧
            (∀ γ : M, γ ∈ₘ domM U₀ → (U_out ⬝ₘ γ) = (U₀ ⬝ₘ γ)) ∧
            (∀ γ : M, γ ∈ₘ domM U_out → γ ∈ₘ domM U_in ∨
              ∃ k₂ : M, k₂ ∈ₘ astar ∧ m ≠ k₂ ∧
                γ ∈ₘ (N ⬝ₘ pairM (g₁ m) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ m))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) ∧
            (∀ k₂ : M, k₂ ∈ₘ astar → m ≠ k₂ → g₁ m ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
              (U_out ∪ₘ singM (opairM β (pairM (g₁ m) (g₂ k₂)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
        intro m U_in hm hUinP hUinU₀ hUin_eq0 hUin_dom
        -- Induct on `n ∈ succOrdM astar`!
        let RowP : M → Prop := fun n => n ⊆ₘ astar →
          ∃ U : M, U ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter U U_in ∧
            (∀ γ : M, γ ∈ₘ domM U₀ → (U ⬝ₘ γ) = (U₀ ⬝ₘ γ)) ∧
            (∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ domM U_in ∨
              ∃ k₂ : M, k₂ ∈ₘ n ∧ m ≠ k₂ ∧
                γ ∈ₘ (N ⬝ₘ pairM (g₁ m) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ m))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) ∧
            (∀ k₂ : M, k₂ ∈ₘ n → m ≠ k₂ → g₁ m ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
              (U ∪ₘ singM (opairM β (pairM (g₁ m) (g₂ k₂)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β))
        have hRowP_def : Def1 M RowP := by
          -- 0=n, 1=U
          have c1 : Definable M (fun xs : Fin 2 → M => xs 1 ∈ₘ (iterPseq Q ⬝ₘ β)) :=
            (Def1.mem_const (iterPseq Q ⬝ₘ β)).reindex (fun _ : Fin 1 => 1)
          have c2 : Definable M (fun xs : Fin 2 → M => pleIter (xs 1) U_in) :=
            (Def1.of_def2_right U_in def2_pleIter).reindex (fun _ : Fin 1 => 1)
          have c3 : Definable M (fun xs : Fin 2 → M => ∀ γ : M, γ ∈ₘ domM U₀ → (xs 1 ⬝ₘ γ) = (U₀ ⬝ₘ γ)) := by
            have h4 : Definable M (fun ys : Fin 4 → M => (ys 1 ⬝ₘ ys 2) = ys 3 ∧ (U₀ ⬝ₘ ys 2) = ys 3) :=
              (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
                ((DefFn2.fix_left defFn2_appM U₀).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3))
            have heq := (Definable.ex h4).iff_of_equiv (Q := fun ys : Fin 3 → M => (ys 1 ⬝ₘ ys 2) = (U₀ ⬝ₘ ys 2)) fun ys =>
              ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h' => ⟨U₀ ⬝ₘ ys 2, h', rfl⟩⟩
            exact Definable.all (((Def1.mem_const (domM U₀)).reindex (fun _ : Fin 1 => 2)).imp heq)
          have c4 : Definable M (fun xs : Fin 2 → M => ∀ γ : M, γ ∈ₘ domM (xs 1) → γ ∈ₘ domM U_in ∨
              ∃ k₂ : M, k₂ ∈ₘ xs 0 ∧ m ≠ k₂ ∧
                γ ∈ₘ (N ⬝ₘ pairM (g₁ m) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ m))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) := by
            -- 0=n, 1=U, 2=γ
            have hdomU : Definable M (fun ys : Fin 3 → M => ys 2 ∈ₘ domM (ys 1)) := by
              have h4 : Definable M (fun zs : Fin 4 → M => domM (zs 1) = zs 3 ∧ zs 2 ∈ₘ zs 3) :=
                (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and (Definable.mem 2 3)
              exact (Definable.ex h4).iff_of_equiv fun ys => ⟨fun ⟨d, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨domM (ys 1), rfl, h'⟩⟩
            have hcell : Definable M (fun ys : Fin 3 → M => ∃ k₂ : M, k₂ ∈ₘ ys 0 ∧ m ≠ k₂ ∧
                ys 2 ∈ₘ (N ⬝ₘ pairM (g₁ m) (g₂ k₂)) ∧ ¬ (ys 2 ∈ₘ (N ⬝ₘ singM (g₁ m))) ∧ ¬ (ys 2 ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) := by
              -- 3=k₂, 4=g₂ k₂, 5=pairM (g₁ m) 4, 6=N⬝5, 7=singM 4, 8=N⬝7
              have h9 : Definable M (fun zs : Fin 9 → M =>
                  zs 3 ∈ₘ zs 0 ∧ zs 3 ≠ m ∧ g₂ (zs 3) = zs 4 ∧ pairM (g₁ m) (zs 4) = zs 5 ∧
                  (N ⬝ₘ zs 5) = zs 6 ∧ zs 2 ∈ₘ zs 6 ∧ ¬ (zs 2 ∈ₘ (N ⬝ₘ singM (g₁ m))) ∧
                  singM (zs 4) = zs 7 ∧ (N ⬝ₘ zs 7) = zs 8 ∧ ¬ (zs 2 ∈ₘ zs 8)) :=
                (Definable.mem 3 0).and
                  ((((Def1.eq_const m).not).reindex (fun _ : Fin 1 => 3)).and
                    ((hg₂_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
                      (((DefFn2.fix_left defFn2_pairM (g₁ m)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5)).and
                        (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6)).and
                          ((Definable.mem 2 6).and
                            ((((Def1.mem_const (N ⬝ₘ singM (g₁ m))).not).reindex (fun _ : Fin 1 => 2)).and
                              ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 7)).and
                                (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8)).and
                                  ((Definable.mem 2 8).not)))))))))
              exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9)))))).iff_of_equiv fun ys =>
                ⟨fun ⟨k₂, gk, pr, Np, sg, Ns, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
                   have h3' : g₂ k₂ = gk := h3; have h4' : pairM (g₁ m) gk = pr := h4; have h5' : (N ⬝ₘ pr) = Np := h5
                   have h8' : singM gk = sg := h8; have h9' : (N ⬝ₘ sg) = Ns := h9
                   exact ⟨k₂, h1, fun he => h2 he.symm, by rw [h3', h4', h5']; exact h6, h7, by rw [h3', h8', h9']; exact h10⟩,
                 fun ⟨k₂, h1, h2, h6, h7, h10⟩ => ⟨k₂, g₂ k₂, pairM (g₁ m) (g₂ k₂), N ⬝ₘ pairM (g₁ m) (g₂ k₂),
                   singM (g₂ k₂), N ⬝ₘ singM (g₂ k₂), h1, fun he => h2 he.symm, rfl, rfl, rfl, h6, h7, rfl, rfl, h10⟩⟩
            exact Definable.all (hdomU.imp (((Def1.mem_const (domM U_in)).reindex (fun _ : Fin 1 => 2)).or hcell))
          have c5 : Definable M (fun xs : Fin 2 → M => ∀ k₂ : M, k₂ ∈ₘ xs 0 → m ≠ k₂ →
              g₁ m ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
              (xs 1 ∪ₘ singM (opairM β (pairM (g₁ m) (g₂ k₂)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
            -- 0=n, 1=U, 2=k₂, 3=g₂ k₂
            have hw : Definable M (fun ys : Fin 3 → M => g₂ (ys 2) ∈ₘ (p₂ ⬝ₘ β) →
                (ys 1 ∪ₘ singM (opairM β (pairM (g₁ m) (g₂ (ys 2))))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
              have h4 : Definable M (fun zs : Fin 4 → M => g₂ (zs 2) = zs 3 ∧
                  (zs 3 ∈ₘ (p₂ ⬝ₘ β) → (zs 1 ∪ₘ singM (opairM β (pairM (g₁ m) (zs 3)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β))) :=
                (hg₂_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
                  (((Def1.mem_const (p₂ ⬝ₘ β)).reindex (fun _ : Fin 1 => 3)).imp
                    ((Def2.of_def3_second (g₁ m) hWit_def3).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)))
              exact (Definable.ex h4).iff_of_equiv fun ys =>
                ⟨fun ⟨gk, h1, h2⟩ => by have h1' : g₂ (ys 2) = gk := h1; rw [h1']; exact h2,
                 fun h' => ⟨g₂ (ys 2), rfl, h'⟩⟩
            exact Definable.all ((Definable.mem 2 0).imp ((((Def1.eq_const m).not).reindex (fun _ : Fin 1 => 2)).imp
              (((def1_prop (g₁ m ∈ₘ (p₁ ⬝ₘ β))).reindex (fun _ : Fin 1 => 0)).imp hw))) |> fun h' =>
              h'.iff_of_equiv fun xs => by
                dsimp only; constructor <;> intro h1 k₂ hk2 hne h1in h2in
                · exact h1 k₂ hk2 (fun he => hne he.symm) h1in h2in
                · exact h1 k₂ hk2 (fun he => hne he.symm) h1in h2in
          exact (Def1.of_def2_right astar def2_subM).imp (Definable.ex (c1.and (c2.and (c3.and (c4.and c5)))))
        refine omegaM_ind hRowP_def (fun _ => ⟨U_in, hUinP, pleIter_refl U_in, hUin_eq0, fun γ hγ => Or.inl hγ, fun k₂ hk2 => (notMem_emptyM k₂ hk2).elim⟩)
          (fun n hn ih hsn_sub => ?_) astar ha_ω (subM_refl astar)
        have hn_lt : n ∈ₘ astar := hsn_sub n (mem_succOrdM.mpr (Or.inl rfl))
        have hn_sub : n ⊆ₘ astar := fun z hz => hsn_sub z (mem_succOrdM.mpr (Or.inr hz))
        obtain ⟨U, hUP, hUUin, hUeq0, hUdom, hUwit⟩ := ih hn_sub
        by_cases hdo : m ≠ n ∧ g₁ m ∈ₘ (p₁ ⬝ₘ β) ∧ g₂ n ∈ₘ (p₂ ⬝ₘ β)
        · rcases hdo with ⟨hmn, hg1m, hg2n⟩
          have hU_avoid : ∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ (N ⬝ₘ pairM (g₁ m) (g₂ n)) →
              γ ∈ₘ (N ⬝ₘ singM (g₁ m)) ∨ γ ∈ₘ (N ⬝ₘ singM (g₂ n)) := fun γ hγU hγN => by
            rcases hUdom γ hγU with hγin | ⟨k₂, hk2n, _, hγN2, _, _⟩
            · rcases hUin_dom γ hγin with hγ0 | ⟨k₁, k₂, hk1m, hk2a, _, hγN2, _, _⟩
              · exact hU₀_cell_disj m n γ hm hn_lt hγ0 hγN
              · have hk1_ne_m : k₁ ≠ m := fun he => mem_irreflM m (he ▸ hk1m)
                exact hcell_disj m n k₁ k₂ γ hm hn_lt ((isOrdinalM_mem omegaM_isOrdinal ha_ω).1 m hm k₁ hk1m) hk2a (Or.inl hk1_ne_m.symm) hγN hγN2
            · have hk2_ne_n : k₂ ≠ n := fun he => mem_irreflM n (he ▸ hk2n)
              exact hcell_disj m n m k₂ γ hm hn_lt hm (hn_sub k₂ hk2n) (Or.inr hk2_ne_n.symm) hγN hγN2
          obtain ⟨U', hU'P, hU'U, hU'dom, hU'eq0, hU'wit⟩ :=
            hOff_step U m n hUP (pleIter_trans hUUin hUinU₀) hUeq0 hm hn_lt hmn hU_avoid hg1m hg2n
          refine ⟨U', hU'P, pleIter_trans hU'U hUUin, hU'eq0, fun γ hγ => ?_, fun k₂ hk2 hmk2 h1in h2in => ?_⟩
          · rcases hU'dom γ hγ with hγU | ⟨h1, h2, h3⟩
            · rcases hUdom γ hγU with hγin | ⟨k₂, hk2n, hmk2, h1, h2, h3⟩
              · exact Or.inl hγin
              · exact Or.inr ⟨k₂, mem_succOrdM.mpr (Or.inr hk2n), hmk2, h1, h2, h3⟩
            · exact Or.inr ⟨n, mem_succOrdM.mpr (Or.inl rfl), hmn, h1, h2, h3⟩
          · rcases mem_succOrdM.mp hk2 with rfl | hk2n
            · exact hU'wit
            · have hW := (hP_sβ_iff_HasWit U (g₁ m) (g₂ k₂) hUP (pleIter_trans hUUin hUinU₀)
                (mem_unionM.mpr (Or.inl h1in)) (mem_unionM.mpr (Or.inr h2in)) (hg_lt m k₂ hm (hn_sub k₂ hk2n))).mp
                (hUwit k₂ hk2n hmk2 h1in h2in)
              obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ := hW
              exact (hP_sβ_iff_HasWit U' (g₁ m) (g₂ k₂) hU'P (pleIter_trans hU'U (pleIter_trans hUUin hUinU₀))
                (mem_unionM.mpr (Or.inl h1in)) (mem_unionM.mpr (Or.inr h2in)) (hg_lt m k₂ hm (hn_sub k₂ hk2n))).mpr
                ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hU'U hle, hc1, hc2, hs1, hs2⟩
        · refine ⟨U, hUP, hUUin, hUeq0, fun γ hγ => ?_, fun k₂ hk2 hmk2 h1in h2in => ?_⟩
          · rcases hUdom γ hγ with hγin | ⟨k₂, hk2n, hmk2, h1, h2, h3⟩
            · exact Or.inl hγin
            · exact Or.inr ⟨k₂, mem_succOrdM.mpr (Or.inr hk2n), hmk2, h1, h2, h3⟩
          · rcases mem_succOrdM.mp hk2 with rfl | hk2n
            · exact (hdo ⟨hmk2, h1in, h2in⟩).elim
            · exact hUwit k₂ hk2n hmk2 h1in h2in
      -- Outer `omegaM_ind` on `m ≤ astar` calling `hOff_row`!
      let OuterP : M → Prop := fun m => m ⊆ₘ astar →
        ∃ U : M, U ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter U U₀ ∧
          (∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ domM U₀ ∨
            ∃ k₁ k₂ : M, k₁ ∈ₘ m ∧ k₂ ∈ₘ astar ∧ k₁ ≠ k₂ ∧
              γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ k₁))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) ∧
          (∀ γ : M, γ ∈ₘ domM U₀ → (U ⬝ₘ γ) = (U₀ ⬝ₘ γ)) ∧
          (∀ k₁ k₂ : M, k₁ ∈ₘ m → k₂ ∈ₘ astar → k₁ ≠ k₂ → g₁ k₁ ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
            (U ∪ₘ singM (opairM β (pairM (g₁ k₁) (g₂ k₂)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β))
      have hOuterP_def : Def1 M OuterP := by
        -- 0=m, 1=U
        have c1 : Definable M (fun xs : Fin 2 → M => xs 1 ∈ₘ (iterPseq Q ⬝ₘ β)) :=
          (Def1.mem_const (iterPseq Q ⬝ₘ β)).reindex (fun _ : Fin 1 => 1)
        have c2 : Definable M (fun xs : Fin 2 → M => pleIter (xs 1) U₀) :=
          (Def1.of_def2_right U₀ def2_pleIter).reindex (fun _ : Fin 1 => 1)
        have c3 : Definable M (fun xs : Fin 2 → M => ∀ γ : M, γ ∈ₘ domM (xs 1) → γ ∈ₘ domM U₀ ∨
            ∃ k₁ k₂ : M, k₁ ∈ₘ xs 0 ∧ k₂ ∈ₘ astar ∧ k₁ ≠ k₂ ∧
              γ ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₁ k₁))) ∧ ¬ (γ ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) := by
          have hdomU : Definable M (fun ys : Fin 3 → M => ys 2 ∈ₘ domM (ys 1)) := by
            have h4 : Definable M (fun zs : Fin 4 → M => domM (zs 1) = zs 3 ∧ zs 2 ∈ₘ zs 3) :=
              (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and (Definable.mem 2 3)
            exact (Definable.ex h4).iff_of_equiv fun ys => ⟨fun ⟨d, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨domM (ys 1), rfl, h'⟩⟩
          have hcell : Definable M (fun ys : Fin 3 → M => ∃ k₁ k₂ : M, k₁ ∈ₘ ys 0 ∧ k₂ ∈ₘ astar ∧ k₁ ≠ k₂ ∧
              ys 2 ∈ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂)) ∧ ¬ (ys 2 ∈ₘ (N ⬝ₘ singM (g₁ k₁))) ∧ ¬ (ys 2 ∈ₘ (N ⬝ₘ singM (g₂ k₂)))) := by
            -- 0=m, 1=U, 2=γ, 3=k₁, 4=k₂, 5=g₁ k₁, 6=g₂ k₂, 7=pairM 5 6, 8=N⬝7, 9=singM 5, 10=N⬝9, 11=singM 6, 12=N⬝11
            have h13 : Definable M (fun zs : Fin 13 → M =>
                zs 3 ∈ₘ zs 0 ∧ zs 4 ∈ₘ astar ∧ zs 3 ≠ zs 4 ∧ g₁ (zs 3) = zs 5 ∧ g₂ (zs 4) = zs 6 ∧
                pairM (zs 5) (zs 6) = zs 7 ∧ (N ⬝ₘ zs 7) = zs 8 ∧ zs 2 ∈ₘ zs 8 ∧
                singM (zs 5) = zs 9 ∧ (N ⬝ₘ zs 9) = zs 10 ∧ ¬ (zs 2 ∈ₘ zs 10) ∧
                singM (zs 6) = zs 11 ∧ (N ⬝ₘ zs 11) = zs 12 ∧ ¬ (zs 2 ∈ₘ zs 12)) :=
              (Definable.mem 3 0).and
                (((Def1.mem_const astar).reindex (fun _ : Fin 1 => 4)).and
                  (((Definable.eq 3 4).not).and
                    ((hg₁_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).and
                      ((hg₂_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 6)).and
                        ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
                          (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 8)).and
                            ((Definable.mem 2 8).and
                              ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 9)).and
                                (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 10)).and
                                  (((Definable.mem 2 10).not).and
                                    ((defFn1_singM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 11)).and
                                      (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 12)).and
                                        ((Definable.mem 2 12).not)))))))))))))
            exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h13)))))))))).iff_of_equiv fun ys =>
              ⟨fun ⟨k₁, k₂, gk1, gk2, pr, Np, s1, Ns1, s2, Ns2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ => by
                 have h4' : g₁ k₁ = gk1 := h4; have h5' : g₂ k₂ = gk2 := h5
                 have h6' : pairM gk1 gk2 = pr := h6; have h7' : (N ⬝ₘ pr) = Np := h7
                 have h9' : singM gk1 = s1 := h9; have h10' : (N ⬝ₘ s1) = Ns1 := h10
                 have h12' : singM gk2 = s2 := h12; have h13' : (N ⬝ₘ s2) = Ns2 := h13
                 exact ⟨k₁, k₂, h1, h2, h3, by rw [h4', h5', h6', h7']; exact h8, by rw [h4', h9', h10']; exact h11, by rw [h5', h12', h13']; exact h14⟩,
               fun ⟨k₁, k₂, h1, h2, h3, h8, h11, h14⟩ =>
                 ⟨k₁, k₂, g₁ k₁, g₂ k₂, pairM (g₁ k₁) (g₂ k₂), N ⬝ₘ pairM (g₁ k₁) (g₂ k₂),
                  singM (g₁ k₁), N ⬝ₘ singM (g₁ k₁), singM (g₂ k₂), N ⬝ₘ singM (g₂ k₂),
                  h1, h2, h3, rfl, rfl, rfl, rfl, h8, rfl, rfl, h11, rfl, rfl, h14⟩⟩
          exact Definable.all (hdomU.imp (((Def1.mem_const (domM U₀)).reindex (fun _ : Fin 1 => 2)).or hcell))
        have c4 : Definable M (fun xs : Fin 2 → M => ∀ γ : M, γ ∈ₘ domM U₀ → (xs 1 ⬝ₘ γ) = (U₀ ⬝ₘ γ)) := by
          have h4 : Definable M (fun ys : Fin 4 → M => (ys 1 ⬝ₘ ys 2) = ys 3 ∧ (U₀ ⬝ₘ ys 2) = ys 3) :=
            (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
              ((DefFn2.fix_left defFn2_appM U₀).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3))
          have heq := (Definable.ex h4).iff_of_equiv (Q := fun ys : Fin 3 → M => (ys 1 ⬝ₘ ys 2) = (U₀ ⬝ₘ ys 2)) fun ys =>
            ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h' => ⟨U₀ ⬝ₘ ys 2, h', rfl⟩⟩
          exact Definable.all (((Def1.mem_const (domM U₀)).reindex (fun _ : Fin 1 => 2)).imp heq)
        have c5 : Definable M (fun xs : Fin 2 → M => ∀ k₁ k₂ : M, k₁ ∈ₘ xs 0 → k₂ ∈ₘ astar → k₁ ≠ k₂ →
            g₁ k₁ ∈ₘ (p₁ ⬝ₘ β) → g₂ k₂ ∈ₘ (p₂ ⬝ₘ β) →
            (xs 1 ∪ₘ singM (opairM β (pairM (g₁ k₁) (g₂ k₂)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
          -- 0=m, 1=U, 2=k₁, 3=k₂, 4=g₁ k₁, 5=g₂ k₂
          have hw : Definable M (fun ys : Fin 4 → M => g₁ (ys 2) ∈ₘ (p₁ ⬝ₘ β) → g₂ (ys 3) ∈ₘ (p₂ ⬝ₘ β) →
              (ys 1 ∪ₘ singM (opairM β (pairM (g₁ (ys 2)) (g₂ (ys 3))))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
            have h6 : Definable M (fun zs : Fin 6 → M => g₁ (zs 2) = zs 4 ∧ g₂ (zs 3) = zs 5 ∧
                (zs 4 ∈ₘ (p₁ ⬝ₘ β) → zs 5 ∈ₘ (p₂ ⬝ₘ β) → (zs 1 ∪ₘ singM (opairM β (pairM (zs 4) (zs 5)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β))) :=
              (hg₁_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
                ((hg₂_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).and
                  (((Def1.mem_const (p₁ ⬝ₘ β)).reindex (fun _ : Fin 1 => 4)).imp
                    (((Def1.mem_const (p₂ ⬝ₘ β)).reindex (fun _ : Fin 1 => 5)).imp
                      (hWit_def3.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5)))))
            exact (Definable.ex (Definable.ex h6)).iff_of_equiv fun ys =>
              ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : g₁ (ys 2) = a := h1; have h2' : g₂ (ys 3) = b := h2; rw [h1', h2']; exact h3,
               fun h' => ⟨g₁ (ys 2), g₂ (ys 3), rfl, rfl, h'⟩⟩
          exact Definable.all (Definable.all ((Definable.mem 2 0).imp
            (((Def1.mem_const astar).reindex (fun _ : Fin 1 => 3)).imp (((Definable.eq 2 3).not).imp hw))))
        exact (Def1.of_def2_right astar def2_subM).imp (Definable.ex (c1.and (c2.and (c3.and (c4.and c5)))))
      refine omegaM_ind hOuterP_def
        (fun _ => ⟨U₀, hU₀P, pleIter_refl U₀, fun γ hγ => Or.inl hγ, fun _ _ => rfl, fun k₁ _ hk1 => (notMem_emptyM k₁ hk1).elim⟩)
        (fun m _ ih hsm_sub => ?_) astar ha_ω (subM_refl astar)
      have hm_lt : m ∈ₘ astar := hsm_sub m (mem_succOrdM.mpr (Or.inl rfl))
      have hm_sub : m ⊆ₘ astar := fun z hz => hsm_sub z (mem_succOrdM.mpr (Or.inr hz))
      obtain ⟨U, hUP, hUU₀, hUdom, hUeq0, hUwit⟩ := ih hm_sub
      obtain ⟨U', hU'P, hU'U, hU'eq0, hU'dom, hU'row⟩ := hOff_row m U hm_lt hUP hUU₀ hUeq0 hUdom
      refine ⟨U', hU'P, pleIter_trans hU'U hUU₀, fun γ hγ => ?_, hU'eq0, fun k₁ k₂ hk1 hk2 hne h1in h2in => ?_⟩
      · rcases hU'dom γ hγ with hγU | ⟨k₂, hk2a, hmk2, h1, h2, h3⟩
        · rcases hUdom γ hγU with hγ0 | ⟨k₁, k₂, hk1m, hk2a, hne, h1, h2, h3⟩
          · exact Or.inl hγ0
          · exact Or.inr ⟨k₁, k₂, mem_succOrdM.mpr (Or.inr hk1m), hk2a, hne, h1, h2, h3⟩
        · exact Or.inr ⟨m, k₂, mem_succOrdM.mpr (Or.inl rfl), hk2a, hmk2, h1, h2, h3⟩
      · rcases mem_succOrdM.mp hk1 with rfl | hk1m
        · exact hU'row k₂ hk2 hne h1in h2in
        · have hW := (hP_sβ_iff_HasWit U (g₁ k₁) (g₂ k₂) hUP hUU₀
            (mem_unionM.mpr (Or.inl h1in)) (mem_unionM.mpr (Or.inr h2in)) (hg_lt k₁ k₂ (hm_sub k₁ hk1m) hk2)).mp
            (hUwit k₁ k₂ hk1m hk2 hne h1in h2in)
          obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ := hW
          exact (hP_sβ_iff_HasWit U' (g₁ k₁) (g₂ k₂) hU'P (pleIter_trans hU'U hUU₀)
            (mem_unionM.mpr (Or.inl h1in)) (mem_unionM.mpr (Or.inr h2in)) (hg_lt k₁ k₂ (hm_sub k₁ hk1m) hk2)).mpr
            ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hU'U hle, hc1, hc2, hs1, hs2⟩
    obtain ⟨U_off, hUoffP, hUoff_U₀, hUoff_dom, hUoff_eq0, hUoff_wit⟩ := hOff_exists
    have hUofff := ((hQ.2.2.2.2.2 β hβ_s U_off).mp hUoffP).1
    -- Phase 3: Diagonal `omegaM_ind` on `m ≤ astar` adding `(g₁ k, g₂ k)` via `hAmalg` (`(6)(vi)`)!
    have hDiag_exists : ∃ U_fin : M, U_fin ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter U_fin U_off ∧
        (∀ k : M, k ∈ₘ astar → g₁ k ∈ₘ (p₁ ⬝ₘ β) →
          (U_fin ∪ₘ singM (opairM β (pairM (g₁ k) (g₂ k)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
      have hg₁_def : DefFn1 M g₁ := DefFn2.fix_left defFn2_appM (ordCollapseM (w₁ \ₘ wstar))
      have hg₂_def : DefFn1 M g₂ := DefFn2.fix_left defFn2_appM (ordCollapseM (w₂ \ₘ wstar))
      let DiagP : M → Prop := fun m => m ⊆ₘ astar →
        ∃ U : M, U ∈ₘ (iterPseq Q ⬝ₘ β) ∧ pleIter U U_off ∧
          (∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ domM U_off ∨ ∃ k : M, k ∈ₘ m ∧ γ ∈ₘ (N ⬝ₘ pairM (g₁ k) (g₂ k))) ∧
          (∀ γ : M, γ ∈ₘ domM U_off → (∀ k : M, k ∈ₘ m → ¬ (γ ∈ₘ (N ⬝ₘ pairM (g₁ k) (g₂ k)))) → (U ⬝ₘ γ) = (U_off ⬝ₘ γ)) ∧
          (∀ k : M, k ∈ₘ m → g₁ k ∈ₘ (p₁ ⬝ₘ β) →
            (U ∪ₘ singM (opairM β (pairM (g₁ k) (g₂ k)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β))
      have hDiagP_def : Def1 M DiagP := by
        -- 0=m, 1=U
        have c1 : Definable M (fun xs : Fin 2 → M => xs 1 ∈ₘ (iterPseq Q ⬝ₘ β)) :=
          (Def1.mem_const (iterPseq Q ⬝ₘ β)).reindex (fun _ : Fin 1 => 1)
        have c2 : Definable M (fun xs : Fin 2 → M => pleIter (xs 1) U_off) :=
          (Def1.of_def2_right U_off def2_pleIter).reindex (fun _ : Fin 1 => 1)
        have hmem_pairN : Definable M (fun ys : Fin 4 → M =>
            -- 0=m, 1=U, 2=γ, 3=k
            ys 2 ∈ₘ (N ⬝ₘ pairM (g₁ (ys 3)) (g₂ (ys 3)))) := by
          have h8 : Definable M (fun zs : Fin 8 → M =>
              g₁ (zs 3) = zs 4 ∧ g₂ (zs 3) = zs 5 ∧ pairM (zs 4) (zs 5) = zs 6 ∧ (N ⬝ₘ zs 6) = zs 7 ∧ zs 2 ∈ₘ zs 7) :=
            (hg₁_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)).and
              ((hg₂_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5)).and
                ((defFn2_pairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6)).and
                  (((DefFn2.fix_left defFn2_appM N).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
                    (Definable.mem 2 7))))
          exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv fun ys =>
            ⟨fun ⟨a, b, pr, Np, h2, h3, h4, h5, h6⟩ => by
               have h2' : g₁ (ys 3) = a := h2; have h3' : g₂ (ys 3) = b := h3; have h4' : pairM a b = pr := h4; have h5' : (N ⬝ₘ pr) = Np := h5
               rw [h2', h3', h4', h5']; exact h6,
             fun h6 => ⟨g₁ (ys 3), g₂ (ys 3), pairM (g₁ (ys 3)) (g₂ (ys 3)), N ⬝ₘ pairM (g₁ (ys 3)) (g₂ (ys 3)), rfl, rfl, rfl, rfl, h6⟩⟩
        have c3 : Definable M (fun xs : Fin 2 → M => ∀ γ : M, γ ∈ₘ domM (xs 1) → γ ∈ₘ domM U_off ∨
            ∃ k : M, k ∈ₘ xs 0 ∧ γ ∈ₘ (N ⬝ₘ pairM (g₁ k) (g₂ k))) := by
          have hdomU : Definable M (fun ys : Fin 3 → M => ys 2 ∈ₘ domM (ys 1)) := by
            have h4 : Definable M (fun zs : Fin 4 → M => domM (zs 1) = zs 3 ∧ zs 2 ∈ₘ zs 3) :=
              (defFn1_domM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and (Definable.mem 2 3)
            exact (Definable.ex h4).iff_of_equiv fun ys => ⟨fun ⟨d, h1, h2⟩ => h1 ▸ h2, fun h' => ⟨domM (ys 1), rfl, h'⟩⟩
          exact Definable.all (hdomU.imp (((Def1.mem_const (domM U_off)).reindex (fun _ : Fin 1 => 2)).or
            (Definable.ex ((Definable.mem 3 0).and hmem_pairN))))
        have c3b : Definable M (fun xs : Fin 2 → M => ∀ γ : M, γ ∈ₘ domM U_off →
            (∀ k : M, k ∈ₘ xs 0 → ¬ (γ ∈ₘ (N ⬝ₘ pairM (g₁ k) (g₂ k)))) → (xs 1 ⬝ₘ γ) = (U_off ⬝ₘ γ)) := by
          have heq : Definable M (fun ys : Fin 3 → M => (ys 1 ⬝ₘ ys 2) = (U_off ⬝ₘ ys 2)) := by
            have h4 : Definable M (fun zs : Fin 4 → M => (zs 1 ⬝ₘ zs 2) = zs 3 ∧ (U_off ⬝ₘ zs 2) = zs 3) :=
              (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3)).and
                ((DefFn2.fix_left defFn2_appM U_off).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3))
            exact (Definable.ex h4).iff_of_equiv fun ys => ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h' => ⟨U_off ⬝ₘ ys 2, h', rfl⟩⟩
          exact Definable.all (((Def1.mem_const (domM U_off)).reindex (fun _ : Fin 1 => 2)).imp
            ((Definable.all ((Definable.mem 3 0).imp hmem_pairN.not)).imp heq))
        have c4 : Definable M (fun xs : Fin 2 → M => ∀ k : M, k ∈ₘ xs 0 → g₁ k ∈ₘ (p₁ ⬝ₘ β) →
            (xs 1 ∪ₘ singM (opairM β (pairM (g₁ k) (g₂ k)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
          have hw : Definable M (fun ys : Fin 3 → M => g₁ (ys 2) ∈ₘ (p₁ ⬝ₘ β) →
              (ys 1 ∪ₘ singM (opairM β (pairM (g₁ (ys 2)) (g₂ (ys 2))))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β)) := by
            have h5 : Definable M (fun zs : Fin 5 → M => g₁ (zs 2) = zs 3 ∧ g₂ (zs 2) = zs 4 ∧
                (zs 3 ∈ₘ (p₁ ⬝ₘ β) → (zs 1 ∪ₘ singM (opairM β (pairM (zs 3) (zs 4)))) ∈ₘ (iterPseq Q ⬝ₘ succOrdM β))) :=
              (hg₁_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
                ((hg₂_def.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
                  (((Def1.mem_const (p₁ ⬝ₘ β)).reindex (fun _ : Fin 1 => 3)).imp
                    (hWit_def3.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4))))
            exact (Definable.ex (Definable.ex h5)).iff_of_equiv fun ys =>
              ⟨fun ⟨a, b, h1, h2, h3⟩ => by have h1' : g₁ (ys 2) = a := h1; have h2' : g₂ (ys 2) = b := h2; rw [h1', h2']; exact h3,
               fun h' => ⟨g₁ (ys 2), g₂ (ys 2), rfl, rfl, h'⟩⟩
          exact Definable.all ((Definable.mem 2 0).imp hw)
        exact (Def1.of_def2_right astar def2_subM).imp (Definable.ex (c1.and (c2.and (c3.and (c3b.and c4)))))
      obtain ⟨U_fin, hUfinP, hUfin_off, _, _, hUfin_diag⟩ := omegaM_ind hDiagP_def
        (fun _ => ⟨U_off, hUoffP, pleIter_refl U_off, fun γ hγ => Or.inl hγ, fun _ _ _ => rfl, fun k hk => (notMem_emptyM k hk).elim⟩)
        (fun m _ ih hsm_sub => by
          have hm_lt : m ∈ₘ astar := hsm_sub m (mem_succOrdM.mpr (Or.inl rfl))
          have hm_sub : m ⊆ₘ astar := fun z hz => hsm_sub z (mem_succOrdM.mpr (Or.inr hz))
          obtain ⟨U, hUP, hUUoff, hUdom, hUeqoff, hUwit⟩ := ih hm_sub
          have hUf := ((hQ.2.2.2.2.2 β hβ_s U).mp hUP).1
          by_cases hgm : g₁ m ∈ₘ (p₁ ⬝ₘ β)
          · have hgm2 : g₂ m ∈ₘ (p₂ ⬝ₘ β) := (hpβ_idx hβp₁ m hm_lt).mp hgm
            have h1ω := hg₁_ω₁ m hm_lt; have h2ω := hg₂_ω₁ m hm_lt
            have h0ω₁ : emptyM M ∈ₘ ω₁ := (succCardM_spec (omegaM_isCardinal (M := M))).1.1.1 ω (succCardM_spec (omegaM_isCardinal (M := M))).2.2.1 _ (natToM_mem_omegaM 0)
            -- Show `U` equals `pc₁` on `N_{ {g₁ m} } \ N_∅` and equals `pc₂` on `N_{ {g₂ m} } \ N_∅` and avoids `Cell m m`!
            have hN_avoid_k : ∀ k γ : M, k ∈ₘ m → γ ∈ₘ (N ⬝ₘ pairM (g₁ k) (g₂ k)) →
                γ ∈ₘ (N ⬝ₘ pairM (g₁ m) (g₂ m)) → γ ∈ₘ (N ⬝ₘ emptyM M) := fun k γ hkm hγk hγm => by
              have hkl : k ∈ₘ astar := hm_sub k hkm
              have hkne : k ≠ m := fun he => mem_irreflM m (he ▸ hkm)
              have hm' : γ ∈ₘ ((N ⬝ₘ pairM (g₁ k) (g₂ k)) ∩ₘ (N ⬝ₘ pairM (g₁ m) (g₂ m))) := mem_interM.mpr ⟨hγk, hγm⟩
              rw [hN_inter _ _ (pairM_mem_subLe2M (hg₁_ω₁ k hkl) (hg₂_ω₁ k hkl)) (pairM_mem_subLe2M h1ω h2ω)] at hm'
              have hemp : (pairM (g₁ k) (g₂ k) ∩ₘ pairM (g₁ m) (g₂ m)) = emptyM M := extM fun z => by
                rw [mem_interM, mem_pairM, mem_pairM]
                refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => (notMem_emptyM z h).elim⟩
                rcases h1 with rfl | rfl <;> rcases h2 with he | he
                · exact (hkne (hsp_d1.2.1.1.2 k hkl m hm_lt he)).elim
                · exact (mem_irreflM _ (he ▸ hg_lt k m hkl hm_lt)).elim
                · exact (mem_irreflM _ (he.symm ▸ hg_lt m k hm_lt hkl)).elim
                · exact (hkne (hsp_d2.2.1.1.2 k (hcard12 ▸ hkl) m (hcard12 ▸ hm_lt) he)).elim
              rwa [hemp] at hm'
            have hU_avoid_mm : ∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ (N ⬝ₘ pairM (g₁ m) (g₂ m)) →
                γ ∈ₘ (N ⬝ₘ singM (g₁ m)) ∨ γ ∈ₘ (N ⬝ₘ singM (g₂ m)) := fun γ hγU hγN => by
              rcases hUdom γ hγU with hγoff | ⟨k, hkm, hγk⟩
              · rcases hUoff_dom γ hγoff with hγ0 | ⟨k₁, k₂, hk1, hk2, hne, hγN2, _, _⟩
                · exact hU₀_cell_disj m m γ hm_lt hm_lt hγ0 hγN
                · have hne' : m ≠ k₁ ∨ m ≠ k₂ := by by_cases h1 : m = k₁; exact Or.inr (fun h2 => hne (h1.symm.trans h2)); exact Or.inl h1
                  exact hcell_disj m m k₁ k₂ γ hm_lt hm_lt hk1 hk2 hne' hγN hγN2
              · have hγ0 := hN_avoid_k k γ hkm hγk hγN
                have h0_sub : (N ⬝ₘ emptyM M) ⊆ₘ (N ⬝ₘ singM (g₁ m)) := by
                  have : (emptyM M ∩ₘ singM (g₁ m)) = emptyM M := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun h' => (notMem_emptyM z h').elim⟩
                  rw [← this, ← hN_inter _ _ (emptyM_mem_subLe2M ω₁) (singM_mem_subLe2M h1ω)]; exact fun z hz => (mem_interM.mp hz).2
                exact Or.inl (h0_sub γ hγ0)
            -- Build `p_a := unionFinConds (pairM (pushCond h_{ {g₁ m}, {0} } (pc₁ ↾ N_{ {g₁ m} })) (U ↾ N_∅)) ∈ P_β ∩ N_{ {0} }`!
            let pc₁_m := restrictSet pc₁ (N ⬝ₘ singM (g₁ m))
            have hpc₁_mP : pc₁_m ∈ₘ (iterPseq Q ⬝ₘ β) := hrest_cl (singM (g₁ m)) (singM_mem_subLe2M h1ω) pc₁ hpc₁P
            have hpc₁_mf := ((hQ.2.2.2.2.2 β hβ_s pc₁_m).mp hpc₁_mP).1
            let p_m0 := pushCond (h ⬝ₘ opairM (singM (g₁ m)) (singM (emptyM M))) pc₁_m
            have hp_m0P : p_m0 ∈ₘ (iterPseq Q ⬝ₘ β) := hpush_cl (singM (g₁ m)) (singM (emptyM M))
              (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h0ω₁) (hcard_s _ _) pc₁_m hpc₁_mP
              (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2)
            have hp_m0f := ((hQ.2.2.2.2.2 β hβ_s p_m0).mp hp_m0P).1
            let U_0 := restrictSet U (N ⬝ₘ emptyM M)
            have hU_0P : U_0 ∈ₘ (iterPseq Q ⬝ₘ β) := hrest_cl (emptyM M) (emptyM_mem_subLe2M ω₁) U hUP
            have hU_0f := ((hQ.2.2.2.2.2 β hβ_s U_0).mp hU_0P).1
            have hbij_m0 := (hh_bij (singM (g₁ m)) (singM (emptyM M)) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h0ω₁) (hcard_s _ _)).1
            have hfix_m0 := (hh_bij (singM (g₁ m)) (singM (emptyM M)) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h0ω₁) (hcard_s _ _)).2.2
            have hp_m0_dom : domM p_m0 ⊆ₘ (N ⬝ₘ singM (emptyM M)) :=
              domM_pushCond_sub hpc₁_mf hbij_m0.1 (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2)
            have h0_sub_0 : (N ⬝ₘ emptyM M) ⊆ₘ (N ⬝ₘ singM (emptyM M)) := by
              have h1 := hN_inter (emptyM M) (singM (emptyM M)) (emptyM_mem_subLe2M ω₁) (singM_mem_subLe2M h0ω₁)
              have h2 : (emptyM M ∩ₘ singM (emptyM M)) = emptyM M := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun h' => (notMem_emptyM z h').elim⟩
              rw [h2] at h1; exact fun z hz => (mem_interM.mp (h1.symm ▸ hz)).2
            -- On `N_∅`, `p_m0 ↾ N_∅ = pc₁ ↾ N_∅ ≤ U_0`!
            have hp_m0_on_0 : ∀ γ : M, γ ∈ₘ domM p_m0 → γ ∈ₘ domM U_0 → (p_m0 ⬝ₘ γ) ⊆ₘ (U_0 ⬝ₘ γ) := fun γ hγ1 hγ2 => by
              rw [domM_restrictSet hUf] at hγ2
              rcases mem_interM.mp hγ2 with ⟨hγU, hγ0⟩
              have hdom1 : domM pc₁_m ⊆ₘ (N ⬝ₘ singM (g₁ m)) := by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2
              rcases (domM_pushCond hpc₁_mf hbij_m0.1 hdom1 γ).mp hγ1 with ⟨a, ha, hfa⟩
              have h0_sub_m : (N ⬝ₘ emptyM M) ⊆ₘ (N ⬝ₘ singM (g₁ m)) := by
                have : (emptyM M ∩ₘ singM (g₁ m)) = emptyM M := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.1, fun h' => (notMem_emptyM z h').elim⟩
                rw [← this, ← hN_inter _ _ (emptyM_mem_subLe2M ω₁) (singM_mem_subLe2M h1ω)]; exact fun z hz => (mem_interM.mp hz).2
              have haeq : a = γ := hbij_m0.1.2 a (hdom1 a ha) γ (h0_sub_m γ hγ0) (hfa.trans (hfix_m0 γ hγ0).symm)
              rw [← hfa, appM_pushCond hpc₁_mf hbij_m0.1 hdom1 (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M h0ω₁))) ha,
                  hfa, appM_restrictSet hUf hγU hγ0, haeq]
              rw [domM_restrictSet hpc₁f] at ha
              rw [appM_restrictSet hpc₁f (haeq ▸ (mem_interM.mp ha).1) (haeq ▸ (mem_interM.mp ha).2)]
              exact (pleIter_trans hUUoff (pleIter_trans hUoff_U₀ (pleIter_trans hU₀_ge_Umid hUmid_pc₁))).2 γ (haeq ▸ (mem_interM.mp ha).1)
            have hPa_sub : pairM p_m0 U_0 ⊆ₘ (iterPseq Q ⬝ₘ β) := fun r hr => (mem_pairM.mp hr).elim (· ▸ hp_m0P) (· ▸ hU_0P)
            have hPa_fin : IsFiniteM (pairM p_m0 U_0) := by
              have : pairM p_m0 U_0 = insertM p_m0 (singM U_0) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
              rw [this]; exact isFiniteM_insert (isFiniteM_singM _)
            have hPa_comp : ∀ r₁ r₂ : M, r₁ ∈ₘ pairM p_m0 U_0 → r₂ ∈ₘ pairM p_m0 U_0 → ∀ γ : M, γ ∈ₘ domM r₁ → γ ∈ₘ domM r₂ →
                (r₁ ⬝ₘ γ) ⊆ₘ (r₂ ⬝ₘ γ) ∨ (r₂ ⬝ₘ γ) ⊆ₘ (r₁ ⬝ₘ γ) := fun r₁ r₂ h1 h2 γ hγ1 hγ2 => by
              rcases mem_pairM.mp h1 with rfl | rfl <;> rcases mem_pairM.mp h2 with rfl | rfl
              · exact Or.inl (subM_refl _)
              · exact Or.inl (hp_m0_on_0 γ hγ1 hγ2)
              · exact Or.inr (hp_m0_on_0 γ hγ2 hγ1)
              · exact Or.inl (subM_refl _)
            obtain ⟨hpaP, hpa_ge⟩ := unionFinConds_mem_iter hQ hβ_s hPa_sub hPa_fin hPa_comp
            have hPa_pf : pairM p_m0 U_0 ⊆ₘ finPartFunsM β := fun r hr => ((hQ.2.2.2.2.2 β hβ_s r).mp (hPa_sub r hr)).1
            obtain ⟨hpaf, _, hpa_max, _⟩ := unionFinConds_spec hPa_pf hPa_fin hPa_comp
            set p_a := unionFinConds (pairM p_m0 U_0)
            have hpa_dom : domM p_a ⊆ₘ (N ⬝ₘ singM (emptyM M)) := fun γ hγ => by
              obtain ⟨r, hr, hγr, _⟩ := hpa_max γ hγ
              rcases mem_pairM.mp hr with rfl | rfl
              · exact hp_m0_dom γ hγr
              · rw [domM_restrictSet hUf] at hγr; exact h0_sub_0 γ (mem_interM.mp hγr).2
            -- `p_a` extends `rB ⬝ₘ 0` (since `p_a ≥ p_m0 ≥ pushCond h (p₁' ↾ N_{g₁ m}) ≥ pushCond h (rB ⬝ₘ g₁ m) = rB ⬝ₘ 0`)!
            have hpa_ge_r0 : pleIter p_a (rB ⬝ₘ emptyM M) := by
              have hr_m := ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).2 β hβp₁).2 he1).2.1 (g₁ m) hgm
              have hr_mP : (rB ⬝ₘ g₁ m) ∈ₘ (iterPseq Q ⬝ₘ β) := appM_mem hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1ω
              have hr_mf := ((hQ.2.2.2.2.2 β hβ_s _).mp hr_mP).1
              have hr_mdom := hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ m) h1ω
              have hpc1_rm : pleIter pc₁_m (rB ⬝ₘ g₁ m) := by
                have h1 := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ m)) hp₁'f hr_mf hr_m
                rw [restrictSet_eq_self hr_mf hr_mdom] at h1
                have hsub_M1 : (N ⬝ₘ singM (g₁ m)) ⊆ₘ Mset N w₁ := fun z hz => mem_Mset.mpr ⟨singM (g₁ m), singM_mem_subLe2M (mem_sdiffM.mp (hg₁_mem m hm_lt)).1, hz⟩
                have h2 := pleIter_restrictSet_mono (X := N ⬝ₘ singM (g₁ m)) hpc₁f (restrictSet_mem_finPartFunsM hp₁'f) hpc₁_ge
                rw [restrictSet_restrictSet] at h2
                have heq : (Mset N w₁ ∩ₘ (N ⬝ₘ singM (g₁ m))) = (N ⬝ₘ singM (g₁ m)) := extM fun z => by rw [mem_interM]; exact ⟨fun h' => h'.2, fun hz => ⟨hsub_M1 z hz, hz⟩⟩
                rw [heq] at h2; exact pleIter_trans h2 h1
              have hpush_r := pushCond_pleIter hpc₁_mf hr_mf hbij_m0.1 (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2)
                (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M h0ω₁))) hpc1_rm
              rw [hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g₁ m) (emptyM M) h1ω h0ω₁] at hpush_r
              exact pleIter_trans (hpa_ge p_m0 (mem_pairM.mpr (Or.inl rfl))) hpush_r
            -- Apply `(6)(vi)` (`hAmalg`) to `p_a`!
            obtain ⟨p₁a, p₂a, hp₁aP, hp₂aP, hdp₁a, hdp₂a, hle₁a, hle₂a, hAm_all⟩ := hAmalg p_a hpaP hpa_dom hpa_ge_r0
            obtain ⟨q₁, q₂, hq₁P, hq₂P, hdq₁, hdq₂, hDq₁, hDq₂, hq₁_s1, hq₁_s2, hq₂_s1, hq₂_s2⟩ :=
              hAm_all (g₁ m) (g₂ m) h1ω h2ω (hg_lt m m hm_lt hm_lt)
            have hp₁af := ((hQ.2.2.2.2.2 β hβ_s p₁a).mp hp₁aP).1
            have hp₂af := ((hQ.2.2.2.2.2 β hβ_s p₂a).mp hp₂aP).1
            have hq₁f := ((hQ.2.2.2.2.2 β hβ_s q₁).mp hq₁P).1
            have hq₂f := ((hQ.2.2.2.2.2 β hβ_s q₂).mp hq₂P).1
            -- Show `q₁` extends `U` on EVERY shared coordinate `γ ∈ domM U ∩ domM q₁`!
            have hbij_01 := (hh_bij (singM (emptyM M)) (singM (g₁ m)) (singM_mem_subLe2M h0ω₁) (singM_mem_subLe2M h1ω) (hcard_s _ _)).1
            have hfix_01 := (hh_bij (singM (emptyM M)) (singM (g₁ m)) (singM_mem_subLe2M h0ω₁) (singM_mem_subLe2M h1ω) (hcard_s _ _)).2.2
            have hbij_02 := (hh_bij (singM (emptyM M)) (singM (g₂ m)) (singM_mem_subLe2M h0ω₁) (singM_mem_subLe2M h2ω) (hcard_s _ _)).1
            have hq₁_ge_pc₁ : pleIter q₁ pc₁_m := by
              have hple_1 : pleIter p₁a p_m0 := pleIter_trans hle₁a (hpa_ge p_m0 (mem_pairM.mpr (Or.inl rfl)))
              have hpush := pushCond_pleIter hp₁af hp_m0f hbij_01.1 hdp₁a (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M h1ω))) hple_1
              rw [← hq₁_s1] at hpush
              have hback : pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM (g₁ m))) p_m0 = pc₁_m := by
                dsimp only [p_m0]
                rw [pushCond_comp hpc₁_mf (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2)
                  (fun a ha => hh_comp (singM (g₁ m)) (singM (emptyM M)) (singM (g₁ m)) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h0ω₁) (singM_mem_subLe2M h1ω) (hcard_s _ _) (hcard_s _ _) a ha)]
                exact pushCond_id hpc₁_mf (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2) (hh_id _ (singM_mem_subLe2M h1ω))
              rw [hback] at hpush
              exact pleIter_trans (pleIter_restrictSet hq₁f) hpush
            have hq₁_ge_pc₂ : pleIter q₁ (restrictSet pc₂ (N ⬝ₘ singM (g₂ m))) := by
              have hple_2 : pleIter p₂a p_m0 := pleIter_trans hle₂a (hpa_ge p_m0 (mem_pairM.mpr (Or.inl rfl)))
              have hpush := pushCond_pleIter hp₂af hp_m0f hbij_02.1 hdp₂a (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M h2ω))) hple_2
              rw [← hq₁_s2] at hpush
              have hback : pushCond (h ⬝ₘ opairM (singM (emptyM M)) (singM (g₂ m))) p_m0 = restrictSet pc₂ (N ⬝ₘ singM (g₂ m)) := by
                rw [hpc_match m hm_lt]; dsimp only [p_m0, pc₁_m]
                exact pushCond_comp hpc₁_mf (by rw [domM_restrictSet hpc₁f]; exact fun z hz => (mem_interM.mp hz).2)
                  (fun a ha => hh_comp (singM (g₁ m)) (singM (emptyM M)) (singM (g₂ m)) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h0ω₁) (singM_mem_subLe2M h2ω) (hcard_s _ _) (hcard_s _ _) a ha)
              rw [hback] at hpush
              exact pleIter_trans (pleIter_restrictSet hq₁f) hpush
            have hU_le_q₁ : ∀ γ : M, γ ∈ₘ domM U → γ ∈ₘ domM q₁ → (U ⬝ₘ γ) ⊆ₘ (q₁ ⬝ₘ γ) := fun γ hγU hγq₁ => by
              by_cases hγ0 : γ ∈ₘ (N ⬝ₘ emptyM M)
              · have hple_0 : pleIter p₁a U_0 := pleIter_trans hle₁a (hpa_ge U_0 (mem_pairM.mpr (Or.inr rfl)))
                have hple_push := pushCond_pleIter hp₁af hU_0f hbij_01.1 hdp₁a (mem_powersetM.mp (appM_mem hN_fn (singM_mem_subLe2M h1ω))) hple_0
                rw [← hq₁_s1, pushCond_id hU_0f (by rw [domM_restrictSet hUf]; exact fun z hz => (mem_interM.mp hz).2) hfix_01] at hple_push
                have hγin : γ ∈ₘ domM U_0 := by rw [domM_restrictSet hUf]; exact mem_interM.mpr ⟨hγU, hγ0⟩
                have h1 := (pleIter_trans (pleIter_restrictSet hq₁f) hple_push).2 γ hγin
                rwa [appM_restrictSet hUf hγU hγ0] at h1
              · have hnot_k : ∀ k : M, k ∈ₘ m → ¬ (γ ∈ₘ (N ⬝ₘ pairM (g₁ k) (g₂ k))) := fun k hkm hγk =>
                  hγ0 (hN_avoid_k k γ hkm hγk (hdq₁ γ hγq₁))
                have hγoff : γ ∈ₘ domM U_off := (hUdom γ hγU).resolve_right fun ⟨k, hkm, hγk⟩ => hnot_k k hkm hγk
                have hU_eq : (U ⬝ₘ γ) = (U_off ⬝ₘ γ) := hUeqoff γ hγoff hnot_k
                rcases hU_avoid_mm γ hγU (hdq₁ γ hγq₁) with hγ1 | hγ2
                · have hγ0_in : γ ∈ₘ domM U₀ := (hUoff_dom γ hγoff).resolve_right fun ⟨k₁, k₂, hk1, hk2, _, hγN2, hn1, hn2⟩ => by
                    have hm' : γ ∈ₘ ((N ⬝ₘ singM (g₁ m)) ∩ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂))) := mem_interM.mpr ⟨hγ1, hγN2⟩
                    rw [hN_inter _ _ (singM_mem_subLe2M h1ω) (pairM_mem_subLe2M (hg₁_ω₁ k₁ hk1) (hg₂_ω₁ k₂ hk2))] at hm'
                    by_cases hmk1 : g₁ m = g₁ k₁
                    · exact hn1 (hmk1 ▸ hγ1)
                    · have hemp : (singM (g₁ m) ∩ₘ pairM (g₁ k₁) (g₂ k₂)) = emptyM M := extM fun z => by
                        rw [mem_interM, mem_singM, mem_pairM]
                        constructor
                        · rintro ⟨rfl, h1 | h2⟩
                          · exact (hmk1 h1).elim
                          · exact (mem_irreflM _ (h2 ▸ hg_lt m k₂ hm_lt hk2)).elim
                        · intro h'; exact (notMem_emptyM z h').elim
                      exact hγ0 (hemp ▸ hm')
                  have hγs : γ ∈ₘ ((N ⬝ₘ singM (g₁ m)) \ₘ (N ⬝ₘ emptyM M)) := mem_sdiffM.mpr ⟨hγ1, hγ0⟩
                  have hγpc₁ : γ ∈ₘ domM pc₁ := by
                    have : γ ∈ₘ domM (restrictSet U₀ ((N ⬝ₘ singM (g₁ m)) \ₘ (N ⬝ₘ emptyM M))) := by rw [domM_restrictSet hU₀f]; exact mem_interM.mpr ⟨hγ0_in, hγs⟩
                    rw [hU₀_eq_pc₁ m hm_lt, domM_restrictSet hpc₁f] at this; exact (mem_interM.mp this).1
                  have hU0_eq : (U₀ ⬝ₘ γ) = (pc₁ ⬝ₘ γ) := by
                    rw [← appM_restrictSet hU₀f hγ0_in hγs, hU₀_eq_pc₁ m hm_lt, appM_restrictSet hpc₁f hγpc₁ hγs]
                  rw [hU_eq, hUoff_eq0 γ hγ0_in, hU0_eq]
                  have h1 := hq₁_ge_pc₁.2 γ (by rw [domM_restrictSet hpc₁f]; exact mem_interM.mpr ⟨hγpc₁, hγ1⟩)
                  rwa [appM_restrictSet hpc₁f hγpc₁ hγ1] at h1
                · have hγ0_in : γ ∈ₘ domM U₀ := (hUoff_dom γ hγoff).resolve_right fun ⟨k₁, k₂, hk1, hk2, _, hγN2, hn1, hn2⟩ => by
                    have hm' : γ ∈ₘ ((N ⬝ₘ singM (g₂ m)) ∩ₘ (N ⬝ₘ pairM (g₁ k₁) (g₂ k₂))) := mem_interM.mpr ⟨hγ2, hγN2⟩
                    rw [hN_inter _ _ (singM_mem_subLe2M h2ω) (pairM_mem_subLe2M (hg₁_ω₁ k₁ hk1) (hg₂_ω₁ k₂ hk2))] at hm'
                    by_cases hmk2 : g₂ m = g₂ k₂
                    · exact hn2 (hmk2 ▸ hγ2)
                    · have hemp : (singM (g₂ m) ∩ₘ pairM (g₁ k₁) (g₂ k₂)) = emptyM M := extM fun z => by
                        rw [mem_interM, mem_singM, mem_pairM]
                        constructor
                        · rintro ⟨rfl, h1 | h2⟩
                          · exact (mem_irreflM _ (h1.symm ▸ hg_lt k₁ m hk1 hm_lt)).elim
                          · exact (hmk2 h2).elim
                        · intro h'; exact (notMem_emptyM z h').elim
                      exact hγ0 (hemp ▸ hm')
                  have hγs : γ ∈ₘ ((N ⬝ₘ singM (g₂ m)) \ₘ (N ⬝ₘ emptyM M)) := mem_sdiffM.mpr ⟨hγ2, hγ0⟩
                  have hγpc₂ : γ ∈ₘ domM pc₂ := by
                    have : γ ∈ₘ domM (restrictSet U₀ ((N ⬝ₘ singM (g₂ m)) \ₘ (N ⬝ₘ emptyM M))) := by rw [domM_restrictSet hU₀f]; exact mem_interM.mpr ⟨hγ0_in, hγs⟩
                    rw [hU₀_eq_pc₂ m hm_lt, domM_restrictSet hpc₂f] at this; exact (mem_interM.mp this).1
                  have hU0_eq : (U₀ ⬝ₘ γ) = (pc₂ ⬝ₘ γ) := by
                    rw [← appM_restrictSet hU₀f hγ0_in hγs, hU₀_eq_pc₂ m hm_lt, appM_restrictSet hpc₂f hγpc₂ hγs]
                  rw [hU_eq, hUoff_eq0 γ hγ0_in, hU0_eq]
                  have h1 := hq₁_ge_pc₂.2 γ (by rw [domM_restrictSet hpc₂f]; exact mem_interM.mpr ⟨hγpc₂, hγ2⟩)
                  rwa [appM_restrictSet hpc₂f hγpc₂ hγ2] at h1
            -- Form `U' := unionFinConds (pairM U q₁) ∈ P_β`!
            have hF_sub : pairM U q₁ ⊆ₘ (iterPseq Q ⬝ₘ β) := fun r hr => (mem_pairM.mp hr).elim (· ▸ hUP) (· ▸ hq₁P)
            have hF_fin : IsFiniteM (pairM U q₁) := by
              have : pairM U q₁ = insertM U (singM q₁) := extM fun z => by rw [mem_pairM, mem_insertM, mem_singM]
              rw [this]; exact isFiniteM_insert (isFiniteM_singM _)
            have hF_comp : ∀ r₁ r₂ : M, r₁ ∈ₘ pairM U q₁ → r₂ ∈ₘ pairM U q₁ → ∀ γ : M, γ ∈ₘ domM r₁ → γ ∈ₘ domM r₂ →
                (r₁ ⬝ₘ γ) ⊆ₘ (r₂ ⬝ₘ γ) ∨ (r₂ ⬝ₘ γ) ⊆ₘ (r₁ ⬝ₘ γ) := fun r₁ r₂ h1 h2 γ hγ1 hγ2 => by
              rcases mem_pairM.mp h1 with rfl | rfl <;> rcases mem_pairM.mp h2 with rfl | rfl
              · exact Or.inl (subM_refl _)
              · exact Or.inl (hU_le_q₁ γ hγ1 hγ2)
              · exact Or.inr (hU_le_q₁ γ hγ2 hγ1)
              · exact Or.inl (subM_refl _)
            obtain ⟨hU'P, hU'_ge⟩ := unionFinConds_mem_iter hQ hβ_s hF_sub hF_fin hF_comp
            have hF_pf : pairM U q₁ ⊆ₘ finPartFunsM β := fun r hr => ((hQ.2.2.2.2.2 β hβ_s r).mp (hF_sub r hr)).1
            obtain ⟨_, _, hU'_max, _⟩ := unionFinConds_spec hF_pf hF_fin hF_comp
            set U' := unionFinConds (pairM U q₁)
            have hU'_U : pleIter U' U := hU'_ge U (mem_pairM.mpr (Or.inl rfl))
            have hU'_q₁ : pleIter U' q₁ := hU'_ge q₁ (mem_pairM.mpr (Or.inr rfl))
            refine ⟨U', hU'P, pleIter_trans hU'_U hUUoff, fun γ hγ => ?_, fun γ hγoff hnot => ?_, fun k hk hgk => ?_⟩
            · obtain ⟨r, hr, hγr, _⟩ := hU'_max γ hγ
              rcases mem_pairM.mp hr with rfl | rfl
              · rcases hUdom γ hγr with h1 | ⟨k, hkm, h2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨k, mem_succOrdM.mpr (Or.inr hkm), h2⟩
              · exact Or.inr ⟨m, mem_succOrdM.mpr (Or.inl rfl), hdq₁ γ hγr⟩
            · have hγU' : γ ∈ₘ domM U' := hU'_U.1 γ (hUUoff.1 γ hγoff)
              obtain ⟨r, hr, hγr, hreq⟩ := hU'_max γ hγU'
              rcases mem_pairM.mp hr with rfl | rfl
              · exact hreq.trans (hUeqoff γ hγoff fun k hkm => hnot k (mem_succOrdM.mpr (Or.inr hkm)))
              · exact (hnot m (mem_succOrdM.mpr (Or.inl rfl)) (hdq₁ γ hγr)).elim
            · rcases mem_succOrdM.mp hk with hkeq | hkm
              · rw [hkeq]
                refine (hP_sβ_iff_HasWit U' (g₁ m) (g₂ m) hU'P (pleIter_trans hU'_U (pleIter_trans hUUoff hUoff_U₀))
                  (mem_unionM.mpr (Or.inl hgm)) (mem_unionM.mpr (Or.inr hgm2)) (hg_lt m m hm_lt hm_lt)).mpr
                  ⟨q₁, q₂, hq₁P, hq₂P, hdq₁, hdq₂, hU'_q₁, Or.inl hDq₁, Or.inr hDq₂, ?_, ?_⟩
                · rw [hq₂_s1, hq₁_s2]
                  exact (pushCond_comp hp₂af hdp₂a (fun a ha =>
                    hh_comp (singM (emptyM M)) (singM (g₂ m)) (singM (g₁ m)) (singM_mem_subLe2M h0ω₁) (singM_mem_subLe2M h2ω) (singM_mem_subLe2M h1ω) (hcard_s _ _) (hcard_s _ _) a ha)).symm
                · rw [hq₂_s2, hq₁_s1]
                  exact (pushCond_comp hp₁af hdp₁a (fun a ha =>
                    hh_comp (singM (emptyM M)) (singM (g₁ m)) (singM (g₂ m)) (singM_mem_subLe2M h0ω₁) (singM_mem_subLe2M h1ω) (singM_mem_subLe2M h2ω) (hcard_s _ _) (hcard_s _ _) a ha)).symm
              · have hgk2 : g₂ k ∈ₘ (p₂ ⬝ₘ β) := (hpβ_idx hβp₁ k (hm_sub k hkm)).mp hgk
                have hW := (hP_sβ_iff_HasWit U (g₁ k) (g₂ k) hUP (pleIter_trans hUUoff hUoff_U₀)
                  (mem_unionM.mpr (Or.inl hgk)) (mem_unionM.mpr (Or.inr hgk2)) (hg_lt k k (hm_sub k hkm) (hm_sub k hkm))).mp
                  (hUwit k hkm hgk)
                obtain ⟨r₁, r₂, hr1, hr2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ := hW
                exact (hP_sβ_iff_HasWit U' (g₁ k) (g₂ k) hU'P (pleIter_trans hU'_U (pleIter_trans hUUoff hUoff_U₀))
                  (mem_unionM.mpr (Or.inl hgk)) (mem_unionM.mpr (Or.inr hgk2)) (hg_lt k k (hm_sub k hkm) (hm_sub k hkm))).mpr
                  ⟨r₁, r₂, hr1, hr2, hd1, hd2, pleIter_trans hU'_U hle, hc1, hc2, hs1, hs2⟩
          · refine ⟨U, hUP, hUUoff, fun γ hγ => ?_, fun γ hγoff hnot => hUeqoff γ hγoff fun k hkm => hnot k (mem_succOrdM.mpr (Or.inr hkm)), fun k hk hgk => ?_⟩
            · rcases hUdom γ hγ with h1 | ⟨k, hkm, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨k, mem_succOrdM.mpr (Or.inr hkm), h2⟩
            · rcases mem_succOrdM.mp hk with rfl | hkm
              · exact (hgm hgk).elim
              · exact hUwit k hkm hgk)
        astar ha_ω (subM_refl astar)
      exact ⟨U_fin, hUfinP, hUfin_off, hUfin_diag⟩
    -- Final assembly: `u' := U_fin ∪ₘ singM (opairM β ((p₁ ⬝ₘ β) ∪ₘ (p₂ ⬝ₘ β))) ∈ P_{β+1}` extends BOTH `p₁` and `p₂`!
    obtain ⟨U_fin, hUfinP, hUfin_off, hUfin_diag⟩ := hDiag_exists
    have hUfin_U₀ : pleIter U_fin U₀ := pleIter_trans hUfin_off hUoff_U₀
    have hUfin_p₁' : pleIter U_fin p₁' := pleIter_trans hUfin_U₀ hU₀_ge_p₁'
    have hUfin_p₂' : pleIter U_fin p₂' := pleIter_trans hUfin_U₀ hU₀_ge_p₂'
    let W := (p₁ ⬝ₘ β) ∪ₘ (p₂ ⬝ₘ β)
    have hW_sb : W ∈ₘ sbCondsM M := by
      have hw1_sb := ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).2 β hβp₁).2 he1).1
      have hw2_sb := ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₂).mp hp₂).2 β hβp₂).2 he1).1
      exact mem_sbCondsM.mpr ⟨fun z hz => (mem_unionM.mp hz).elim ((mem_sbCondsM.mp hw1_sb).1 z) ((mem_sbCondsM.mp hw2_sb).1 z),
        isFiniteM_union (mem_sbCondsM.mp hw1_sb).2 (mem_sbCondsM.mp hw2_sb).2⟩
    obtain ⟨hu'P, hu'U, hu'β, hβin'⟩ := extend_top_sb hQ hβ he1 hUfinP hW_sb
      (fun ξ hξ => pleIter_trans hUfin_U₀ (hrB_ge ξ hξ)) (fun ξ ζ hξ hζ hlt => by
        rcases mem_unionM.mp hξ with hξ1 | hξ2 <;> rcases mem_unionM.mp hζ with hζ1 | hζ2
        · obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ :=
            ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).2 β hβp₁).2 he1).2.2 ξ ζ hξ1 hζ1 hlt
          exact ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hUfin_p₁' hle, hc1, hc2, hs1, hs2⟩
        · by_cases hξws : ξ ∈ₘ wstar
          · have hξ2' : ξ ∈ₘ (p₂ ⬝ₘ β) := (mem_interM.mp (hpβ_root hβp₁ ▸ mem_interM.mpr ⟨hξ1, hξws⟩)).1
            obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ :=
              ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₂).mp hp₂).2 β hβp₂).2 he1).2.2 ξ ζ hξ2' hζ2 hlt
            exact ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hUfin_p₂' hle, hc1, hc2, hs1, hs2⟩
          · by_cases hζws : ζ ∈ₘ wstar
            · have hζ1' : ζ ∈ₘ (p₁ ⬝ₘ β) := (mem_interM.mp ((hpβ_root hβp₁).symm ▸ mem_interM.mpr ⟨hζ2, hζws⟩)).1
              obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ :=
                ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).2 β hβp₁).2 he1).2.2 ξ ζ hξ1 hζ1' hlt
              exact ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hUfin_p₁' hle, hc1, hc2, hs1, hs2⟩
            · -- True cross-pair: `ξ = g₁ k₁ ∈ w₁ \ wstar`, `ζ = g₂ k₂ ∈ w₂ \ wstar`!
              obtain ⟨k₁, hk1, hξeq⟩ := hsp_d1.2.1.2 ξ (mem_sdiffM.mpr ⟨hpβ₁_sub hβp₁ ξ hξ1, hξws⟩)
              obtain ⟨k₂, hk2', hζeq⟩ := hsp_d2.2.1.2 ζ (mem_sdiffM.mpr ⟨hpβ₂_sub hβp₂ ζ hζ2, hζws⟩)
              have hk2 : k₂ ∈ₘ astar := by show k₂ ∈ₘ cardM (w₁ \ₘ wstar); rw [hcard12]; exact hk2'
              rw [← hξeq] at hξ1 ⊢; rw [← hζeq] at hζ2 ⊢
              by_cases hkeq : k₁ = k₂
              · rw [← hkeq] at hζ2 ⊢
                exact (hP_sβ_iff_HasWit U_fin (g₁ k₁) (g₂ k₁) hUfinP hUfin_U₀
                  (mem_unionM.mpr (Or.inl hξ1)) (mem_unionM.mpr (Or.inr hζ2)) (hg_lt k₁ k₁ hk1 hk1)).mp
                  (hUfin_diag k₁ hk1 hξ1)
              · have hW := (hP_sβ_iff_HasWit U_off (g₁ k₁) (g₂ k₂) hUoffP hUoff_U₀
                  (mem_unionM.mpr (Or.inl hξ1)) (mem_unionM.mpr (Or.inr hζ2)) (hg_lt k₁ k₂ hk1 hk2)).mp
                  (hUoff_wit k₁ k₂ hk1 hk2 hkeq hξ1 hζ2)
                obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ := hW
                exact ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hUfin_off hle, hc1, hc2, hs1, hs2⟩
        · by_cases hξws : ξ ∈ₘ wstar
          · have hξ1' : ξ ∈ₘ (p₁ ⬝ₘ β) := (mem_interM.mp ((hpβ_root hβp₁).symm ▸ mem_interM.mpr ⟨hξ2, hξws⟩)).1
            obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ :=
              ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₁).mp hp₁).2 β hβp₁).2 he1).2.2 ξ ζ hξ1' hζ1 hlt
            exact ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hUfin_p₁' hle, hc1, hc2, hs1, hs2⟩
          · -- `ξ ∈ w₂ \ wstar`, `ζ ∈ w₁`, impossible since `∀ a ∈ w₁, ∀ b ∈ w₂ \ wstar, a < b`!
            have hrev := hsep12 ζ ξ (hpβ₁_sub hβp₁ ζ hζ1) (mem_sdiffM.mpr ⟨hpβ₂_sub hβp₂ ξ hξ2, hξws⟩)
            exact (mem_irreflM ξ ((isOrdinalM_mem hω₁_ord ((mem_finSubM.mp hw₂).1 ξ (hpβ₂_sub hβp₂ ξ hξ2))).1 ζ hrev ξ hlt)).elim
        · obtain ⟨q₁, q₂, hq1, hq2, hd1, hd2, hle, hc1, hc2, hs1, hs2⟩ :=
            ((((hQ.2.2.2.2.2 (succOrdM β) hsβ p₂).mp hp₂).2 β hβp₂).2 he1).2.2 ξ ζ hξ2 hζ2 hlt
          exact ⟨q₁, q₂, hq1, hq2, hd1, hd2, pleIter_trans hUfin_p₂' hle, hc1, hc2, hs1, hs2⟩)
    set u' := U_fin ∪ₘ singM (opairM β W)
    refine ⟨u', hu'P,
      (ple_mkIterPoset_iff hQ hsβ).mpr ⟨hu'P, hp₁, ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩⟩,
      (ple_mkIterPoset_iff hQ hsβ).mpr ⟨hu'P, hp₂, ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩⟩⟩
    · rcases mem_succOrdM.mp (domM_sub_of_finPartFunsM hp₁f γ hγ) with rfl | hγlt
      · exact hβin'
      · exact hu'U.1 γ (hUfin_p₁'.1 γ (by rw [domM_restrictSet hp₁f]; exact mem_interM.mpr ⟨hγ, hγlt⟩))
    · rcases mem_succOrdM.mp (domM_sub_of_finPartFunsM hp₁f γ hγ) with rfl | hγlt
      · rw [hu'β]; exact fun z hz => mem_unionM.mpr (Or.inl hz)
      · have hγr : γ ∈ₘ domM p₁' := by rw [domM_restrictSet hp₁f]; exact mem_interM.mpr ⟨hγ, hγlt⟩
        have h1 := (pleIter_trans hu'U hUfin_p₁').2 γ hγr
        rwa [appM_restrictSet hp₁f hγ hγlt] at h1
    · rcases mem_succOrdM.mp (domM_sub_of_finPartFunsM hp₂f γ hγ) with rfl | hγlt
      · exact hβin'
      · exact hu'U.1 γ (hUfin_p₂'.1 γ (by rw [domM_restrictSet hp₂f]; exact mem_interM.mpr ⟨hγ, hγlt⟩))
    · rcases mem_succOrdM.mp (domM_sub_of_finPartFunsM hp₂f γ hγ) with rfl | hγlt
      · rw [hu'β]; exact fun z hz => mem_unionM.mpr (Or.inr hz)
      · have hγr : γ ∈ₘ domM p₂' := by rw [domM_restrictSet hp₂f]; exact mem_interM.mpr ⟨hγ, hγlt⟩
        have h1 := (pleIter_trans hu'U hUfin_p₂').2 γ hγr
        rwa [appM_restrictSet hp₂f hγ hγlt] at h1
  · have hβp₂ : ¬ (β ∈ₘ domM p₂) := fun h => hβp₁ (hpβ_dom_iff.mpr h)
    have hp₁_eq : p₁' = p₁ := restrictSet_eq_self hp₁f fun γ hγ =>
      (mem_succOrdM.mp (domM_sub_of_finPartFunsM hp₁f γ hγ)).resolve_left (fun h => hβp₁ (h ▸ hγ))
    have hp₂_eq : p₂' = p₂ := restrictSet_eq_self hp₂f fun γ hγ =>
      (mem_succOrdM.mp (domM_sub_of_finPartFunsM hp₂f γ hγ)).resolve_left (fun h => hβp₂ (h ▸ hγ))
    have hU₀_s : U₀ ∈ₘ (iterPseq Q ⬝ₘ succOrdM β) :=
      iter_sub_mono hQ hβ_s hsβ (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hU₀P
    exact ⟨U₀, hU₀_s,
      (ple_mkIterPoset_iff hQ hsβ).mpr ⟨hU₀_s, hp₁, hp₁_eq ▸ hU₀_ge_p₁'⟩,
      (ple_mkIterPoset_iff hQ hsβ).mpr ⟨hU₀_s, hp₂, hp₂_eq ▸ hU₀_ge_p₂'⟩⟩

end Shelah88

end Erdos474
