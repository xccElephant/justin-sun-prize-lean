/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.GroundRecursionMain

/-!
# Generic Homogeneity in the Levy Collapse Extension (`HomogModel`)

Inside a countable model `M₁ ⊨ ZFC` equipped with an inaccessible sequence `hκ : IsInaccSeqM κ_seq`
and `ℙ := levyProdPoset hκ`, this module proves:

1. `homogForSeqFormula : L_ZFC.BoundedFormula Empty 3`: a compact first-order formula expressing
   shifted Koepke homogeneity for a 2-coloring `f` along `(κ_seq ⬝ₘ (d + i))_{i ∈ₘ ωₘ}`.
2. `pStar_forces_homogForSeq`: given the ground-recursion witness `(d, A_inf₀, q0, u_star, r_star,
   b_star, tt_seq)` in `M₁`, constructs `p_star ≤ q0` in `ℙ.P` and proves via `forces_iff_forall_generic`,
   `levyCond_exists_box`, and `levyCol_union_compat` that `p_star` forces `homogForSeqFormula` for `fdot`.
3. `homogForSeqM_implies_shiftedStar`: translates `HomogForSeqM` in `M₂ := ForcingExt ℙ hG₂` directly
   into the conclusion of `ShiftedStarPropertyM M₂` via `levyProd_aleph_values`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. First-Order Formula `homogForSeqFormula` -/

/-- Semantic predicate `HomogForSeqM f κ_seq ω`: there exist a shift function `sh : ω → ω`
satisfying `sh(i+1) = sh(i)+1` and a sequence `C : ω → 𝒫(⋃ ran κ_seq)` such that each
`C(i)` is a cofinal subset of `κ_seq(sh(i))` and `f(ran a) = f(ran b)` for any two tuples
`a, b` of length `n ∈ ω` sampled from `(C(idx(k)))_{k < n}` along a strictly increasing `idx`. -/
def HomogForSeqM (f κ_seq ω : M) : Prop :=
  ∃ sh C : M,
    IsFuncM sh ω ω ∧
    (∀ i si : M, i ∈ₘ ω → opairM i si ∈ₘ sh →
      ∀ i' si' : M, (∀ z : M, z ∈ₘ i' ↔ z ∈ₘ i ∨ z = i) →
        opairM i' si' ∈ₘ sh → (∀ z : M, z ∈ₘ si' ↔ z ∈ₘ si ∨ z = si)) ∧
    (∀ p : M, p ∈ₘ C → ∃ i Ci : M, i ∈ₘ ω ∧ p = opairM i Ci) ∧
    (∀ i : M, i ∈ₘ ω → ∃ Ci : M, opairM i Ci ∈ₘ C ∧
      ∀ Ci' : M, opairM i Ci' ∈ₘ C → Ci' = Ci) ∧
    (∀ i si Ci : M, i ∈ₘ ω → opairM i si ∈ₘ sh → opairM i Ci ∈ₘ C →
      ∀ ki : M, opairM si ki ∈ₘ κ_seq →
        Ci ⊆ₘ ki ∧ ∀ α : M, α ∈ₘ ki → ∃ x : M, x ∈ₘ Ci ∧ α ⊆ₘ x) ∧
    (∀ n idx a b : M, n ∈ₘ ω →
      IsFuncM idx n ω →
      (∀ j k ij ik : M, j ∈ₘ n → k ∈ₘ n → j ∈ₘ k → opairM j ij ∈ₘ idx → opairM k ik ∈ₘ idx → ij ∈ₘ ik) →
      (∀ p : M, p ∈ₘ a → ∃ k x : M, k ∈ₘ n ∧ p = opairM k x) →
      (∀ k : M, k ∈ₘ n → ∃ x : M, opairM k x ∈ₘ a ∧ ∀ x' : M, opairM k x' ∈ₘ a → x' = x) →
      (∀ p : M, p ∈ₘ b → ∃ k x : M, k ∈ₘ n ∧ p = opairM k x) →
      (∀ k : M, k ∈ₘ n → ∃ x : M, opairM k x ∈ₘ b ∧ ∀ x' : M, opairM k x' ∈ₘ b → x' = x) →
      (∀ k ik Ck : M, k ∈ₘ n → opairM k ik ∈ₘ idx → opairM ik Ck ∈ₘ C →
        (∀ x : M, opairM k x ∈ₘ a → x ∈ₘ Ck) ∧ (∀ x : M, opairM k x ∈ₘ b → x ∈ₘ Ck)) →
      ∀ ra rb ca cb : M,
        (∀ x : M, x ∈ₘ ra ↔ ∃ k : M, k ∈ₘ n ∧ opairM k x ∈ₘ a) →
        (∀ x : M, x ∈ₘ rb ↔ ∃ k : M, k ∈ₘ n ∧ opairM k x ∈ₘ b) →
        opairM ra ca ∈ₘ f → opairM rb cb ∈ₘ f → ca = cb)

/-- Subformula for clauses (1)–(4) of `HomogForSeqM` on `![f, κ_seq, ω, sh, C]`. -/
def homogClauses14F : L_ZFC.BoundedFormula Empty 5 :=
  -- (1) sh : ω → ω
  isFuncF 3 2 2 ⊓
  -- (2) sh(i+1) = sh(i)+1
  ballF 2 (∀' (memOpairF 3 5 6 ⟹
    ∀' (∀' ((isSuccOrdF 7 5 ⊓ memOpairF 3 7 8) ⟹ isSuccOrdF 8 6)))) ⊓
  -- (3) C is a function with domain ω
  ballF 4 (bexF 2 (∃' (opairF 5 6 7))) ⊓
  ballF 2 (∃' (memOpairF 4 5 6 ⊓ ∀' (memOpairF 4 5 7 ⟹ eqF 7 6))) ⊓
  -- (4) C(i) is cofinal in κ_seq(sh(i))
  ballF 2 (∀' (∀' ((memOpairF 3 5 6 ⊓ memOpairF 4 5 7) ⟹
    ∀' (memOpairF 1 6 8 ⟹ (subF 7 8 ⊓ ballF 8 (bexF 7 (subF 9 10)))))))

/-- Subformula for clause (5) (homogeneity) of `HomogForSeqM` on `![f, κ_seq, ω, sh, C]`. -/
def homogClause5F : L_ZFC.BoundedFormula Empty 5 :=
  ballF 2 (∀' (∀' (∀' (
    -- 5=n, 6=idx, 7=a, 8=b
    ((isFuncF 6 5 2 ⊓
     -- idx strictly increasing on n
     ballF 5 (ballF 5 (∀' (∀' ((memF 9 10 ⊓ memOpairF 6 9 11 ⊓ memOpairF 6 10 12) ⟹ memF 11 12)))) ⊓
     -- a is a function with domain n
     ballF 7 (bexF 5 (∃' (opairF 9 10 11))) ⊓
     ballF 5 (∃' (memOpairF 7 9 10 ⊓ ∀' (memOpairF 7 9 11 ⟹ eqF 11 10))) ⊓
     -- b is a function with domain n
     ballF 8 (bexF 5 (∃' (opairF 9 10 11))) ⊓
     ballF 5 (∃' (memOpairF 8 9 10 ⊓ ∀' (memOpairF 8 9 11 ⟹ eqF 11 10))) ⊓
     -- a(k), b(k) ∈ C(idx(k))
     ballF 5 (∀' (∀' ((memOpairF 6 9 10 ⊓ memOpairF 4 10 11) ⟹
       ((∀' (memOpairF 7 9 12 ⟹ memF 12 11)) ⊓ (∀' (memOpairF 8 9 12 ⟹ memF 12 11))))))) ⟹
    -- ∀ ra rb ca cb, ra = ran a → rb = ran b → ⟨ra, ca⟩ ∈ f → ⟨rb, cb⟩ ∈ f → ca = cb
    ∀' (∀' (∀' (∀' (
      -- 9=ra, 10=rb, 11=ca, 12=cb
      ((∀' ((memF 13 9) ⇔ bexF 5 (memOpairF 7 14 13))) ⊓
       (∀' ((memF 13 10) ⇔ bexF 5 (memOpairF 8 14 13))) ⊓
       memOpairF 0 9 11 ⊓ memOpairF 0 10 12) ⟹ eqF 11 12)))))))))

/-- First-order bounded formula in `L_ZFC` with 3 free variables `(f, κ_seq, ω)` realizing `HomogForSeqM`. -/
def homogForSeqFormula : L_ZFC.BoundedFormula Empty 3 :=
  ∃' (∃' (homogClauses14F ⊓ homogClause5F))

private lemma realize_homogClauses14F (f κ_seq ω sh C : M) :
    homogClauses14F.Realize Empty.elim ![f, κ_seq, ω, sh, C] ↔
      IsFuncM sh ω ω ∧
      (∀ i si : M, i ∈ₘ ω → opairM i si ∈ₘ sh →
        ∀ i' si' : M, (∀ z : M, z ∈ₘ i' ↔ z ∈ₘ i ∨ z = i) → opairM i' si' ∈ₘ sh →
          ∀ z : M, z ∈ₘ si' ↔ z ∈ₘ si ∨ z = si) ∧
      (∀ p : M, p ∈ₘ C → ∃ i Ci : M, i ∈ₘ ω ∧ p = opairM i Ci) ∧
      (∀ i : M, i ∈ₘ ω → ∃ Ci : M, opairM i Ci ∈ₘ C ∧ ∀ Ci' : M, opairM i Ci' ∈ₘ C → Ci' = Ci) ∧
      (∀ i si Ci : M, i ∈ₘ ω → opairM i si ∈ₘ sh → opairM i Ci ∈ₘ C →
        ∀ ki : M, opairM si ki ∈ₘ κ_seq → Ci ⊆ₘ ki ∧ ∀ α : M, α ∈ₘ ki → ∃ x : M, x ∈ₘ Ci ∧ α ⊆ₘ x) := by
  dsimp only [homogClauses14F]
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf]
  have h1 : (isFuncF (n := 5) 3 2 2).Realize Empty.elim ![f, κ_seq, ω, sh, C] ↔ IsFuncM sh ω ω := by
    rw [realize_isFuncF_iff]; rfl
  have h2 : (ballF (n := 5) 2 (∀' (memOpairF 3 5 6 ⟹
      ∀' (∀' ((isSuccOrdF 7 5 ⊓ memOpairF 3 7 8) ⟹ isSuccOrdF 8 6))))).Realize Empty.elim ![f, κ_seq, ω, sh, C] ↔
      (∀ i si : M, i ∈ₘ ω → opairM i si ∈ₘ sh →
        ∀ i' si' : M, (∀ z : M, z ∈ₘ i' ↔ z ∈ₘ i ∨ z = i) → opairM i' si' ∈ₘ sh →
          ∀ z : M, z ∈ₘ si' ↔ z ∈ₘ si ∨ z = si) := by
    simp only [realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_memOpairF_iff, realize_isSuccOrdF]
    exact ⟨fun h i si hi hsi i' si' hs hsi' => h i hi si hsi i' si' ⟨hs, hsi'⟩,
           fun h i hi si hsi i' si' ⟨hs, hsi'⟩ => h i si hi hsi i' si' hs hsi'⟩
  have h3 : (ballF (n := 5) 4 (bexF 2 (∃' (opairF 5 6 7)))).Realize Empty.elim ![f, κ_seq, ω, sh, C] ↔
      (∀ p : M, p ∈ₘ C → ∃ i Ci : M, i ∈ₘ ω ∧ p = opairM i Ci) := by
    simp only [realize_ballF, realize_bexF, BoundedFormula.realize_ex, realize_opairF_iff]
    exact forall_congr' fun p => imp_congr_right fun _ => exists_congr fun i =>
      ⟨fun ⟨hi, Ci, hp⟩ => ⟨Ci, hi, hp⟩, fun ⟨Ci, hi, hp⟩ => ⟨hi, Ci, hp⟩⟩
  have h4 : (ballF (n := 5) 2 (∃' (memOpairF 4 5 6 ⊓ ∀' (memOpairF 4 5 7 ⟹ eqF 7 6)))).Realize Empty.elim ![f, κ_seq, ω, sh, C] ↔
      (∀ i : M, i ∈ₘ ω → ∃ Ci : M, opairM i Ci ∈ₘ C ∧ ∀ Ci' : M, opairM i Ci' ∈ₘ C → Ci' = Ci) := by
    simp only [realize_ballF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, realize_memOpairF_iff, realize_eqF]; rfl
  have h5 : (ballF (n := 5) 2 (∀' (∀' ((memOpairF 3 5 6 ⊓ memOpairF 4 5 7) ⟹
      ∀' (memOpairF 1 6 8 ⟹ (subF 7 8 ⊓ ballF 8 (bexF 7 (subF 9 10)))))))).Realize Empty.elim ![f, κ_seq, ω, sh, C] ↔
      (∀ i si Ci : M, i ∈ₘ ω → opairM i si ∈ₘ sh → opairM i Ci ∈ₘ C →
        ∀ ki : M, opairM si ki ∈ₘ κ_seq → Ci ⊆ₘ ki ∧ ∀ α : M, α ∈ₘ ki → ∃ x : M, x ∈ₘ Ci ∧ α ⊆ₘ x) := by
    simp only [realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_memOpairF_iff, realize_subF, realize_bexF]
    exact ⟨fun h i si Ci hi hsi hCi ki hki => h i hi si Ci ⟨hsi, hCi⟩ ki hki,
           fun h i hi si Ci ⟨hsi, hCi⟩ ki hki => h i si Ci hi hsi hCi ki hki⟩
  rw [h1, h2, h3, h4, h5]; tauto

private lemma realize_homogClause5F (f κ_seq ω sh C : M) :
    homogClause5F.Realize Empty.elim ![f, κ_seq, ω, sh, C] ↔
      ∀ n idx a b : M, n ∈ₘ ω →
        IsFuncM idx n ω →
        (∀ j k ij ik : M, j ∈ₘ n → k ∈ₘ n → j ∈ₘ k → opairM j ij ∈ₘ idx → opairM k ik ∈ₘ idx → ij ∈ₘ ik) →
        (∀ p : M, p ∈ₘ a → ∃ k x : M, k ∈ₘ n ∧ p = opairM k x) →
        (∀ k : M, k ∈ₘ n → ∃ x : M, opairM k x ∈ₘ a ∧ ∀ x' : M, opairM k x' ∈ₘ a → x' = x) →
        (∀ p : M, p ∈ₘ b → ∃ k x : M, k ∈ₘ n ∧ p = opairM k x) →
        (∀ k : M, k ∈ₘ n → ∃ x : M, opairM k x ∈ₘ b ∧ ∀ x' : M, opairM k x' ∈ₘ b → x' = x) →
        (∀ k ik Ck : M, k ∈ₘ n → opairM k ik ∈ₘ idx → opairM ik Ck ∈ₘ C →
          (∀ x : M, opairM k x ∈ₘ a → x ∈ₘ Ck) ∧ (∀ x : M, opairM k x ∈ₘ b → x ∈ₘ Ck)) →
        ∀ ra rb ca cb : M,
          (∀ x : M, x ∈ₘ ra ↔ ∃ k : M, k ∈ₘ n ∧ opairM k x ∈ₘ a) →
          (∀ x : M, x ∈ₘ rb ↔ ∃ k : M, k ∈ₘ n ∧ opairM k x ∈ₘ b) →
          opairM ra ca ∈ₘ f → opairM rb cb ∈ₘ f → ca = cb := by
  dsimp only [homogClause5F]
  rw [realize_ballF]
  refine forall_congr' fun n => ?_
  have hsn : ∀ idx a b : M,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![f, κ_seq, ω, sh, C] n) idx) a) b =
        ![f, κ_seq, ω, sh, C, n, idx, a, b] := fun idx a b => by
    funext i
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))))) i
  constructor
  · intro h idx a b hn hidx hinc ha1 ha2 hb1 hb2 hab ra rb ca cb hra hrb hca hcb
    have h' := h hn idx a b
    rw [BoundedFormula.realize_imp, hsn] at h'
    have hpre : ((isFuncF (n := 9) 6 5 2 ⊓
       ballF 5 (ballF 5 (∀' (∀' ((memF 9 10 ⊓ memOpairF 6 9 11 ⊓ memOpairF 6 10 12) ⟹ memF 11 12)))) ⊓
       ballF 7 (bexF 5 (∃' (opairF 9 10 11))) ⊓
       ballF 5 (∃' (memOpairF 7 9 10 ⊓ ∀' (memOpairF 7 9 11 ⟹ eqF 11 10))) ⊓
       ballF 8 (bexF 5 (∃' (opairF 9 10 11))) ⊓
       ballF 5 (∃' (memOpairF 8 9 10 ⊓ ∀' (memOpairF 8 9 11 ⟹ eqF 11 10))) ⊓
       ballF 5 (∀' (∀' ((memOpairF 6 9 10 ⊓ memOpairF 4 10 11) ⟹
         ((∀' (memOpairF 7 9 12 ⟹ memF 12 11)) ⊓ (∀' (memOpairF 8 9 12 ⟹ memF 12 11)))))))).Realize
         Empty.elim ![f, κ_seq, ω, sh, C, n, idx, a, b] := by
      simp only [BoundedFormula.realize_inf, realize_isFuncF_iff, realize_ballF, realize_bexF,
        BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
        realize_memF, realize_eqF, realize_opairF_iff, realize_memOpairF_iff]
      refine ⟨⟨⟨⟨⟨⟨hidx, fun j hj k hk ij ik ⟨⟨hjk, hij⟩, hik⟩ => hinc j k ij ik hj hk hjk hij hik⟩,
        fun p hp => let ⟨k, x, hk, hp'⟩ := ha1 p hp; ⟨k, hk, x, hp'⟩⟩, ha2⟩,
        fun p hp => let ⟨k, x, hk, hp'⟩ := hb1 p hp; ⟨k, hk, x, hp'⟩⟩, hb2⟩,
        fun k hk ik Ck ⟨hik, hCk⟩ => hab k ik Ck hk hik hCk⟩
    have hpost := h' hpre ra rb ca cb
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, realize_memF, realize_bexF, realize_memOpairF_iff, realize_eqF] at hpost
    exact hpost ⟨⟨⟨hra, hrb⟩, hca⟩, hcb⟩
  · intro h hn idx a b
    rw [BoundedFormula.realize_imp, hsn]
    intro hpre ra rb ca cb
    simp only [BoundedFormula.realize_inf, realize_isFuncF_iff, realize_ballF, realize_bexF,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
      realize_memF, realize_eqF, realize_opairF_iff, realize_memOpairF_iff] at hpre
    rcases hpre with ⟨⟨⟨⟨⟨⟨hidx, hinc⟩, ha1⟩, ha2⟩, hb1⟩, hb2⟩, hab⟩
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, realize_memF, realize_bexF, realize_memOpairF_iff, realize_eqF]
    rintro ⟨⟨⟨hra, hrb⟩, hca⟩, hcb⟩
    exact h idx a b hn hidx (fun j k ij ik hj hk hjk hij hik => hinc j hj k hk ij ik ⟨⟨hjk, hij⟩, hik⟩)
      (fun p hp => let ⟨k, hk, x, hp'⟩ := ha1 p hp; ⟨k, x, hk, hp'⟩) ha2
      (fun p hp => let ⟨k, hk, x, hp'⟩ := hb1 p hp; ⟨k, x, hk, hp'⟩) hb2
      (fun k ik Ck hk hik hCk => hab k hk ik Ck ⟨hik, hCk⟩) ra rb ca cb hra hrb hca hcb

lemma realize_homogForSeqFormula (f κ_seq ω : M) :
    homogForSeqFormula.Realize Empty.elim ![f, κ_seq, ω] ↔ HomogForSeqM f κ_seq ω := by
  dsimp only [homogForSeqFormula, HomogForSeqM]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf]
  refine exists_congr fun sh => exists_congr fun C => ?_
  have hvec : Fin.snoc (Fin.snoc ![f, κ_seq, ω] sh) C = ![f, κ_seq, ω, sh, C] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))) i
  rw [hvec, realize_homogClauses14F, realize_homogClause5F]; tauto

/-! ### 2. `HomogForSeqM` in `M₂` Implies `ShiftedStarPropertyM` Conclusion -/

lemma homogForSeqM_implies_shiftedStarFor [Countable M] {κ_seq : M} (hκ : IsInaccSeqM κ_seq)
    {G : Set M} (hG : IsGenericFilter (levyProdPoset hκ) G)
    {f : ForcingExt (levyProdPoset hκ) hG}
    (hf : IsFuncM f (finSubM (alephOmegaM (ForcingExt (levyProdPoset hκ) hG)))
      (natToM (ForcingExt (levyProdPoset hκ) hG) 2))
    (hHom : HomogForSeqM f (embedG (levyProdPoset hκ) hG κ_seq)
      (omegaM (ForcingExt (levyProdPoset hκ) hG))) :
    let M₂ := ForcingExt (levyProdPoset hκ) hG
    ∃ d C : M₂, d ∈ₘ omegaM M₂ ∧ IsFuncM C (omegaM M₂) (powersetM (alephOmegaM M₂)) ∧
      (∀ i : M₂, i ∈ₘ omegaM M₂ →
        (C ⬝ₘ i) ⊆ₘ (alephSeqM M₂ ⬝ₘ succOrdM (succOrdM (doubleM (addM d i)))) ∧
        ∀ α : M₂, α ∈ₘ (alephSeqM M₂ ⬝ₘ succOrdM (succOrdM (doubleM (addM d i)))) →
          ∃ x : M₂, x ∈ₘ (C ⬝ₘ i) ∧ α ⊆ₘ x) ∧
      (∀ n idx a b : M₂, n ∈ₘ omegaM M₂ →
        IsFuncM idx n (omegaM M₂) →
        (∀ j k : M₂, j ∈ₘ n → k ∈ₘ n → j ∈ₘ k → (idx ⬝ₘ j) ∈ₘ (idx ⬝ₘ k)) →
        IsFuncM a n (alephOmegaM M₂) → IsFuncM b n (alephOmegaM M₂) →
        (∀ k : M₂, k ∈ₘ n → (a ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k))) →
        (∀ k : M₂, k ∈ₘ n → (b ⬝ₘ k) ∈ₘ (C ⬝ₘ (idx ⬝ₘ k))) →
        (f ⬝ₘ ranM a) = (f ⬝ₘ ranM b)) := by
  let ℙ := levyProdPoset hκ
  let M₂ := ForcingExt ℙ hG
  obtain ⟨sh, C, hsh_f, hsh_succ, hC1, hC2, hC_cof, hC_hom⟩ := hHom
  have hω_eq : omegaM M₂ = embedG ℙ hG (omegaM M) := (embedG_omegaM ℙ hG).symm
  have haleph := levyProd_aleph_values hκ hG
  let d : M₂ := sh ⬝ₘ emptyM M₂
  have hd : d ∈ₘ omegaM M₂ := appM_mem hsh_f mem_omegaM_zero
  -- Prove `sh ⬝ₘ i = addM d i` for all `i ∈ₘ omegaM M₂` by `omegaM_ind`!
  have hsh_add_def : Def1 M₂ (fun i => (sh ⬝ₘ i) = addM d i) :=
    (Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM sh).and (DefFn2.fix_left defFn2_addM d))).iff_of_equiv fun i =>
      ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨sh ⬝ₘ i, rfl, h.symm⟩⟩
  have hsh_add : ∀ i : M₂, i ∈ₘ omegaM M₂ → (sh ⬝ₘ i) = addM d i :=
    omegaM_ind hsh_add_def (by dsimp only [d]; rw [addM_zero]) fun i hi ih => by
      rw [addM_succ d hi, ← ih]
      apply extM; intro z
      exact (hsh_succ i (sh ⬝ₘ i) hi (opairM_appM_mem hsh_f hi) (succOrdM i) (sh ⬝ₘ succOrdM i)
        (fun w => mem_succOrdM.trans or_comm) (opairM_appM_mem hsh_f (mem_omegaM_succ hi)) z).trans
        (or_comm.trans mem_succOrdM.symm)
  -- Helper: `(embedG κ_seq) ⬝ₘ j = alephSeqM M₂ ⬝ₘ (2j + 2)` for every `j ∈ₘ omegaM M₂`!
  have hκseq_aleph : ∀ j : M₂, j ∈ₘ omegaM M₂ →
      opairM j (alephSeqM M₂ ⬝ₘ succOrdM (succOrdM (doubleM j))) ∈ₘ embedG ℙ hG κ_seq := fun j hj => by
    rw [hω_eq] at hj
    rcases (mem_embedG_iff ℙ hG j (omegaM M)).mp hj with ⟨j₀, hj₀, rfl⟩
    have h1 := (haleph.1 j₀ hj₀).1
    rw [h1, ← embedG_opairM ℙ hG]
    exact (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hκ.1.1 hj₀)
  -- Helper: `alephSeqM M₂ ⬝ₘ succOrdM (succOrdM (doubleM j)) ⊆ₘ alephOmegaM M₂` for `j ∈ₘ omegaM M₂`!
  have haleph_sub_aw : ∀ j : M₂, j ∈ₘ omegaM M₂ →
      (alephSeqM M₂ ⬝ₘ succOrdM (succOrdM (doubleM j))) ⊆ₘ alephOmegaM M₂ := fun j hj => by
    rw [hω_eq] at hj
    rcases (mem_embedG_iff ℙ hG j (omegaM M)).mp hj with ⟨j₀, hj₀, rfl⟩
    rw [(haleph.1 j₀ hj₀).1, haleph.2]
    exact (embedG_subM ℙ hG).mpr fun x hx =>
      mem_sUnionM.mpr ⟨κ_seq ⬝ₘ j₀, mem_ranM.mpr ⟨j₀, opairM_appM_mem hκ.1.1 hj₀⟩, hx⟩
  -- Check `IsFuncM C (omegaM M₂) (powersetM (alephOmegaM M₂))`!
  have hC_fn : IsFuncM C (omegaM M₂) (powersetM (alephOmegaM M₂)) := by
    refine ⟨fun p hp => ?_, fun i hi => ?_⟩
    · obtain ⟨i, Ci, hi, rfl⟩ := hC1 p hp
      have hsi : (sh ⬝ₘ i) = addM d i := hsh_add i hi
      have hki := hκseq_aleph (addM d i) (addM_mem_omegaM hd hi)
      have hsub := (hC_cof i (addM d i) Ci hi (hsi ▸ opairM_appM_mem hsh_f hi) hp _ hki).1
      exact opairM_mem_prodM.mpr ⟨hi, mem_powersetM.mpr (subM_trans hsub (haleph_sub_aw _ (addM_mem_omegaM hd hi)))⟩
    · obtain ⟨Ci, hCi, huniq⟩ := hC2 i hi
      have hsi : (sh ⬝ₘ i) = addM d i := hsh_add i hi
      have hki := hκseq_aleph (addM d i) (addM_mem_omegaM hd hi)
      have hsub := (hC_cof i (addM d i) Ci hi (hsi ▸ opairM_appM_mem hsh_f hi) hCi _ hki).1
      exact ⟨Ci, mem_powersetM.mpr (subM_trans hsub (haleph_sub_aw _ (addM_mem_omegaM hd hi))), hCi, huniq⟩
  refine ⟨d, C, hd, hC_fn, fun i hi => ?_, fun n idx a b hn hidx hinc ha hb haC hbC => ?_⟩
  · have hsi : (sh ⬝ₘ i) = addM d i := hsh_add i hi
    have hki := hκseq_aleph (addM d i) (addM_mem_omegaM hd hi)
    exact hC_cof i (addM d i) (C ⬝ₘ i) hi (hsi ▸ opairM_appM_mem hsh_f hi) (opairM_appM_mem hC_fn hi) _ hki
  · have hran_sub_fin : ∀ g : M₂, IsFuncM g n (alephOmegaM M₂) → ranM g ∈ₘ finSubM (alephOmegaM M₂) := fun g hg => by
      refine mem_finSubM.mpr ⟨fun x hx => ?_, ?_⟩
      · rcases mem_ranM.mp hx with ⟨k, hk⟩
        exact (opairM_mem_prodM.mp (hg.1 _ hk)).2
      · have hle : CardLeM (ranM g) n :=
          cardLeM_imageM (DefFn2.fix_left defFn2_appM g) fun x => by
            rw [mem_ranM]
            exact ⟨fun ⟨k, hk⟩ => ⟨k, (opairM_mem_prodM.mp (hg.1 _ hk)).1, appM_eq_of_mem hg hk⟩,
                   fun ⟨k, hk, hkx⟩ => ⟨k, hkx ▸ opairM_appM_mem hg hk⟩⟩
        have hc_le : cardM (ranM g) ⊆ₘ n := by
          have := cardM_le_iff.mpr hle
          rwa [cardM_eq_self (omegaM_mem_isCardinal hn)] at this
        exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
          rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp hc_le with h | h
          · exact omegaM_isOrdinal.1 n hn _ h
          · exact h ▸ hn)
    have hran_char : ∀ g : M₂, IsFuncM g n (alephOmegaM M₂) → ∀ x : M₂, x ∈ₘ ranM g ↔ ∃ k : M₂, k ∈ₘ n ∧ opairM k x ∈ₘ g := fun g hg x => by
      rw [mem_ranM]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, (opairM_mem_prodM.mp (hg.1 _ hk)).1, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
    exact hC_hom n idx a b hn hidx
      (fun j k ij ik hj hk hjk hij hik => by
        rw [← appM_eq_of_mem hidx hij, ← appM_eq_of_mem hidx hik]; exact hinc j k hj hk hjk)
      (fun p hp => by rcases mem_prodM.mp (ha.1 p hp) with ⟨k, hk, x, _, rfl⟩; exact ⟨k, x, hk, rfl⟩)
      (fun k hk => let ⟨x, _, hx, hu⟩ := ha.2 k hk; ⟨x, hx, hu⟩)
      (fun p hp => by rcases mem_prodM.mp (hb.1 p hp) with ⟨k, hk, x, _, rfl⟩; exact ⟨k, x, hk, rfl⟩)
      (fun k hk => let ⟨x, _, hx, hu⟩ := hb.2 k hk; ⟨x, hx, hu⟩)
      (fun k ik Ck hk hik hCk => by
        have hik_eq : ik = (idx ⬝ₘ k) := (appM_eq_of_mem hidx hik).symm
        have hCk_eq : Ck = (C ⬝ₘ (idx ⬝ₘ k)) := by rw [← hik_eq]; exact (appM_eq_of_mem hC_fn hCk).symm
        rw [hCk_eq]
        exact ⟨fun x hx => by rw [← appM_eq_of_mem ha hx]; exact haC k hk,
               fun x hx => by rw [← appM_eq_of_mem hb hx]; exact hbC k hk⟩)
      (ranM a) (ranM b) (f ⬝ₘ ranM a) (f ⬝ₘ ranM b) (hran_char a ha) (hran_char b hb)
      (opairM_appM_mem hf (hran_sub_fin a ha)) (opairM_appM_mem hf (hran_sub_fin b hb))

/-! ### 3. `pStar_forces_homogForSeq` inside `M₁` -/

/-- Helper: given `q ∈ₘ (levyProdPoset hκ).P`, `i ∈ₘ ωₘ`, and `c ∈ₘ Col(levyLam κ_seq i, <κ_seq ⬝ₘ i)`
extending `q ⬝ₘ i`, updating coordinate `i` of `q` to `c` produces an extension `q' ≤ q` in `(levyProdPoset hκ).P`. -/
private lemma levyProd_update_coord {κ_seq q i c : M} (hκ : IsInaccSeqM κ_seq)
    (hq : q ∈ₘ (levyProdPoset hκ).P) (hi : i ∈ₘ omegaM M)
    (hc : IsLevyCond (levyLam κ_seq i) (κ_seq ⬝ₘ i) c) (hext : (q ⬝ₘ i) ⊆ₘ c) :
    updateFnM i c q ∈ₘ (levyProdPoset hκ).P ∧
      ple (levyProdPoset hκ) (updateFnM i c q) q ∧
      (updateFnM i c q ⬝ₘ i) = c := by
  have hq_sl := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hq
  have hc_amb : c ∈ₘ levyAmbientM κ_seq := levyCond_mem_ambient hκ hi hc
  have hq'_fn : IsFuncM (updateFnM i c q) (omegaM M) (levyAmbientM κ_seq) :=
    updateFnM_isFuncM hq_sl.1 hi hc_amb
  have hq'_sl : IsLevySliceCond κ_seq (omegaM M) (updateFnM i c q) := by
    refine ⟨hq'_fn, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; rw [appM_updateFnM_eq]; exact hc
    · rw [appM_updateFnM_ne hji]; exact hq_sl.2 j hj
  have hq'_P : updateFnM i c q ∈ₘ (levyProdPoset hκ).P := (mem_levySlicePoset_iff hκ (subM_refl _)).mpr hq'_sl
  have hq'_le : ple (levyProdPoset hκ) (updateFnM i c q) q := by
    dsimp only [levyProdPoset]
    rw [ple_levySlicePoset_iff hκ (subM_refl _) hq'_P hq]
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [appM_updateFnM_eq]; exact hext
    · rw [appM_updateFnM_ne hji]; exact subM_refl _
  exact ⟨hq'_P, hq'_le, appM_updateFnM_eq i c q⟩

lemma embedG_addM (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    embedG ℙ hG (addM a b) = addM (embedG ℙ hG a) (embedG ℙ hG b) := by
  let M₂ := ForcingExt ℙ hG
  let f : M := mkFuncM (omegaM M) (DefFn2.fix_left defFn2_addM a)
  have hf_fn : IsFuncM f (omegaM M) (omegaM M) :=
    isFuncM_mkFuncM (DefFn2.fix_left defFn2_addM a) (fun n hn => addM_mem_omegaM ha hn)
  have hf_app : ∀ n : M, n ∈ₘ omegaM M → (f ⬝ₘ n) = addM a n := fun n hn =>
    appM_mkFuncM (DefFn2.fix_left defFn2_addM a) (fun k hk => addM_mem_omegaM ha hk) hn
  have hP : Def1 M₂ (fun n => (embedG ℙ hG f ⬝ₘ n) = addM (embedG ℙ hG a) n) :=
    (def_let1 (DefFn2.fix_left defFn2_appM (embedG ℙ hG f)) 0
      (def_let1 (DefFn2.fix_left defFn2_addM (embedG ℙ hG a)) 0
        (Definable.reindex (g := ![1, 2]) Def2.eq))).iff_of_equiv fun xs => by simp [Fin.snoc]
  have hind : ∀ n : M₂, n ∈ₘ omegaM M₂ → (embedG ℙ hG f ⬝ₘ n) = addM (embedG ℙ hG a) n :=
    omegaM_ind hP
      (by
        rw [← embedG_emptyM ℙ hG, embedG_appM ℙ hG hf_fn mem_omegaM_zero, hf_app _ mem_omegaM_zero,
            addM_zero, embedG_emptyM ℙ hG, addM_zero])
      (fun n hn ih => by
        rw [← embedG_omegaM ℙ hG] at hn
        rcases (mem_embedG_iff ℙ hG n (omegaM M)).mp hn with ⟨n₀, hn₀, rfl⟩
        rw [← embedG_succOrdM ℙ hG, embedG_appM ℙ hG hf_fn (mem_omegaM_succ hn₀),
            hf_app _ (mem_omegaM_succ hn₀), addM_succ a hn₀, embedG_succOrdM ℙ hG,
            ← hf_app n₀ hn₀, ← embedG_appM ℙ hG hf_fn hn₀, ih, embedG_succOrdM ℙ hG,
            addM_succ (embedG ℙ hG a) (embedG_omegaM ℙ hG ▸ (embedG_mem_iff ℙ hG).mpr hn₀)])
  have hb₂ : embedG ℙ hG b ∈ₘ omegaM M₂ := embedG_omegaM ℙ hG ▸ (embedG_mem_iff ℙ hG).mpr hb
  have hres := hind (embedG ℙ hG b) hb₂
  rw [embedG_appM ℙ hG hf_fn hb, hf_app b hb] at hres
  exact hres

lemma forces_of_forall_generic [Countable M] (ℙ : ForcingPoset M) {n : ℕ}
    {p : M} (hp : p ∈ₘ ℙ.P) (φ : L_ZFC.BoundedFormula Empty n) (τs : Fin n → PName ℙ)
    (h : ∀ G : Set M, ∀ hG : IsGenericFilter ℙ G, p ∈ G →
      φ.Realize Empty.elim (fun i => mkExt ℙ hG (τs i))) :
    Forces ℙ p φ (fun i => (τs i).1) := by
  apply forces_dense ℙ hp (fun i => (τs i).2)
  intro q hqp
  obtain ⟨G, hqG, hG⟩ := exists_generic_filter ℙ (ple_mem_left ℙ hqp)
  have hpG : p ∈ G := hG.upward hqG hp hqp
  obtain ⟨r, hrG, hrφ⟩ := (truth_lemma ℙ hG φ τs).mp (h G hG hpG)
  obtain ⟨s, hsG, hsq, hsr⟩ := hG.compat hqG hrG
  exact ⟨s, hsq, forces_le ℙ hsr hrφ⟩

theorem pStar_forces_homogForSeq [Countable M] {κ_seq : M} (hκ : IsInaccSeqM κ_seq)
    {fdot q0 d A₀ u_star r_star b_star tt_seq : M}
    (hfdot : IsPName (levyProdPoset hκ) fdot)
    (hq0 : q0 ∈ₘ (levyProdPoset hκ).P)
    (hq0_func : Forces (levyProdPoset hκ) q0 funcFormula
      ![fdot, checkM (levyProdPoset hκ) (finSubM (sUnionM (ranM κ_seq))),
              checkM (levyProdPoset hκ) (natToM M 2)])
    (hd : d ∈ₘ omegaM M)
    (hA₀_cof : ∀ i α : M, i ∈ₘ omegaM M → α ∈ₘ (κ_seq ⬝ₘ addM d i) →
      ∃ x : M, x ∈ₘ A₀ ∧ α ⊆ₘ x ∧ x ∈ₘ (κ_seq ⬝ₘ addM d i))
    -- `u_star` extends `q0` on `d`:
    (hu_cond : ∀ i : M, i ∈ₘ d →
      IsLevyCond (levyLam κ_seq i) (κ_seq ⬝ₘ i) (u_star ⬝ₘ i) ∧ (q0 ⬝ₘ i) ⊆ₘ (u_star ⬝ₘ i))
    -- `r_star` extends `q0` on `d + j` along the actual tail sequence `γTail j := (κ_seq ⬝ₘ d, …, κ_seq ⬝ₘ (d + j - 1))`:
    (hr_cond : ∀ j : M, j ∈ₘ omegaM M →
      let γp := mkFuncM j (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM κ_seq))
      IsLevyCond (levyLam κ_seq (addM d j)) (κ_seq ⬝ₘ addM d j) ((r_star ⬝ₘ j) ⬝ₘ γp) ∧
      (q0 ⬝ₘ addM d j) ⊆ₘ ((r_star ⬝ₘ j) ⬝ₘ γp))
    -- `b_star` extends `r_star` and restricts below `x` to `r_star`:
    (hb_cond : ∀ j x : M, j ∈ₘ omegaM M → x ∈ₘ A₀ → x ∈ₘ (κ_seq ⬝ₘ addM d j) →
      (∀ j' : M, j' ∈ₘ j → (κ_seq ⬝ₘ addM d j') ∈ₘ x) →
      let γp := mkFuncM j (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM κ_seq))
      IsLevyCond (levyLam κ_seq (addM d j)) (κ_seq ⬝ₘ addM d j) ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j γp x) ∧
      restrictM ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j γp x) (x ×ₘ levyLam κ_seq (addM d j)) = ((r_star ⬝ₘ j) ⬝ₘ γp))
    -- For every `m ∈ₘ ωₘ`, every `x_seq : succOrdM m → A₀` strictly interleaved with `κ_seq ⬝ₘ (d + j)`,
    -- and every `I ⊆ₘ succOrdM m`, the combined condition forces `fdot(x_seq '' I) = (tt_seq ⬝ₘ m) ⬝ₘ I`!
    (hdec_forces : ∀ m x_seq I : M, m ∈ₘ omegaM M →
      IsFuncM x_seq (succOrdM m) A₀ →
      (∀ j : M, j ∈ₘ succOrdM m → (x_seq ⬝ₘ j) ∈ₘ (κ_seq ⬝ₘ addM d j) ∧
        ∀ j' : M, j' ∈ₘ j → (κ_seq ⬝ₘ addM d j') ∈ₘ (x_seq ⬝ₘ j)) →
      I ∈ₘ powersetM (succOrdM m) →
      ∀ r : M, r ∈ₘ (levyProdPoset hκ).P →
        (∀ i : M, i ∈ₘ d → (u_star ⬝ₘ i) ⊆ₘ (r ⬝ₘ i)) →
        (∀ j : M, j ∈ₘ succOrdM m →
          let γp := mkFuncM j (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM κ_seq))
          ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j γp (x_seq ⬝ₘ j)) ⊆ₘ (r ⬝ₘ addM d j)) →
        (∀ i : M, i ∈ₘ omegaM M → ¬ (i ∈ₘ addM d (succOrdM m)) → (q0 ⬝ₘ i) ⊆ₘ (r ⬝ₘ i)) →
        Forces (levyProdPoset hκ) r appCheckFormula
          ![fdot, checkM (levyProdPoset hκ) (imageM I (DefFn2.fix_left defFn2_appM x_seq)),
                  checkM (levyProdPoset hκ) ((tt_seq ⬝ₘ m) ⬝ₘ I)]) :
    ∃ p_star : M, p_star ∈ₘ (levyProdPoset hκ).P ∧ ple (levyProdPoset hκ) p_star q0 ∧
      Forces (levyProdPoset hκ) p_star homogForSeqFormula
        ![fdot, checkM (levyProdPoset hκ) κ_seq, checkM (levyProdPoset hκ) (omegaM M)] := by
  classical
  let ℙ := levyProdPoset hκ
  -- Helper: `γTail j := mkFuncM j (fun i => κ_seq ⬝ₘ addM d i)`.
  let γTail : M → M := fun j =>
    mkFuncM j (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM κ_seq))
  have hγTail_def : DefFn1 M γTail := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 0 ∧ opairM (xs 3) (κ_seq ⬝ₘ addM d (xs 3)) = xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).and
        ((def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM κ_seq)) 3
          (def_let2 defFn2_opairM 3 4 (Definable.reindex (g := ![5, 2]) Def2.eq))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl)
    have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ i : M, i ∈ₘ j ∧ opairM i (κ_seq ⬝ₘ addM d i) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [γTail]; rw [mem_mkFuncM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [γTail]; exact mem_mkFuncM _
  -- Build `p_star : ωₘ → levyAmbientM κ_seq` by combining `u_star` on `d` and `r_star` on `d + j`!
  let pVal : M → M := fun i =>
    if i ∈ₘ d then u_star ⬝ₘ i
    else if h : ∃ j : M, j ∈ₘ omegaM M ∧ addM d j = i then
      (r_star ⬝ₘ Classical.choose h) ⬝ₘ γTail (Classical.choose h)
    else emptyM M
  have hpVal_def : DefFn1 M pVal := by
    have hadd_ex : Def2 M (fun i j => j ∈ₘ omegaM M ∧ addM d j = i) :=
      (Def2.of_def1_right (Def1.mem_const (omegaM M))).and (DefFn2.fix_left defFn2_addM d).swap
    have hc1 : Def1 M (fun i => i ∈ₘ d) := Def1.mem_const d
    have hc2 : Def1 M (fun i => ∃ j : M, j ∈ₘ omegaM M ∧ addM d j = i) := Def1.ex_of_def2 hadd_ex
    have hb1 : Def2 M (fun i y => i ∈ₘ d ∧ (u_star ⬝ₘ i) = y) :=
      (Def2.of_def1_left hc1).and (DefFn2.fix_left defFn2_appM u_star)
    have hb2 : Def2 M (fun i y => (¬ i ∈ₘ d) ∧ ∃ j : M, (j ∈ₘ omegaM M ∧ addM d j = i) ∧ ((r_star ⬝ₘ j) ⬝ₘ γTail j) = y) := by
      have h3 : Def3 M (fun i y j => (j ∈ₘ omegaM M ∧ addM d j = i) ∧ ((r_star ⬝ₘ j) ⬝ₘ γTail j) = y) :=
        (Def3.of_def2_02 hadd_ex).and
          ((def_let1 (DefFn2.fix_left defFn2_appM r_star) 2
            (def_let1 hγTail_def 2
              (def_let2 defFn2_appM 3 4 (Definable.reindex (g := ![5, 1]) Def2.eq)))).iff_of_equiv fun xs => by
            simp [Fin.snoc]; rfl)
      exact (Def2.of_def1_left hc1.not).and (Def2.ex_of_def3 h3)
    have hb3 : Def2 M (fun i y => (¬ i ∈ₘ d) ∧ (¬ ∃ j : M, j ∈ₘ omegaM M ∧ addM d j = i) ∧ y = emptyM M) :=
      (Def2.of_def1_left hc1.not).and ((Def2.of_def1_left hc2.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))
    exact (hb1.or (hb2.or hb3)).iff_of_equiv fun i y => by
      dsimp only [pVal]
      by_cases h1 : i ∈ₘ d
      · simp [h1]
      · by_cases h2 : ∃ j : M, j ∈ₘ omegaM M ∧ addM d j = i
        · simp only [h1, h2, not_false_eq_true, not_true_eq_false, ↓reduceDIte, false_and, true_and, false_or, or_false]
          constructor
          · rintro ⟨j, ⟨hj_om, hj_eq⟩, hy⟩
            have huniq : j = Classical.choose h2 :=
              addM_cancel_left hd hj_om (Classical.choose_spec h2).1 (hj_eq.trans (Classical.choose_spec h2).2.symm)
            exact huniq ▸ hy
          · intro hy; exact ⟨Classical.choose h2, Classical.choose_spec h2, hy⟩
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          constructor
          · rintro (⟨h1', _⟩ | ⟨_, j, hj, _⟩ | ⟨_, _, rfl⟩)
            · exact h1'.elim
            · exact (h2 ⟨j, hj⟩).elim
            · rfl
          · rintro rfl; exact Or.inr (Or.inr ⟨not_false, not_false, rfl⟩)
  have hpVal_eq_lt : ∀ i : M, i ∈ₘ d → pVal i = (u_star ⬝ₘ i) := fun i hi => by dsimp only [pVal]; simp [hi]
  have hpVal_eq_ge : ∀ j : M, j ∈ₘ omegaM M → pVal (addM d j) = ((r_star ⬝ₘ j) ⬝ₘ γTail j) := fun j hj => by
    dsimp only [pVal]
    have hnot : ¬ (addM d j ∈ₘ d) := fun h =>
      mem_irreflM _ (addM_le_right hd hj _ h)
    have hex : ∃ j' : M, j' ∈ₘ omegaM M ∧ addM d j' = addM d j := ⟨j, hj, rfl⟩
    simp only [hnot, hex, ↓reduceIte, ↓reduceDIte]
    have huniq : Classical.choose hex = j :=
      addM_cancel_left hd (Classical.choose_spec hex).1 hj (Classical.choose_spec hex).2
    rw [huniq]
  have hpVal_cond : ∀ i : M, i ∈ₘ omegaM M →
      IsLevyCond (levyLam κ_seq i) (κ_seq ⬝ₘ i) (pVal i) ∧ (q0 ⬝ₘ i) ⊆ₘ pVal i := fun i hi => by
    by_cases hid : i ∈ₘ d
    · rw [hpVal_eq_lt i hid]; exact hu_cond i hid
    · have hd_le : d ⊆ₘ i := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hd) (isOrdinalM_mem omegaM_isOrdinal hi) with h | h | h
        · exact (isOrdinalM_mem omegaM_isOrdinal hi).1 _ h
        · rw [h]; exact subM_refl _
        · exact (hid h).elim
      obtain ⟨j, hj, rfl⟩ := exists_addM_eq hd hi hd_le
      rw [hpVal_eq_ge j hj]; exact hr_cond j hj
  have hpVal_amb : ∀ i : M, i ∈ₘ omegaM M → pVal i ∈ₘ levyAmbientM κ_seq := fun i hi =>
    levyCond_mem_ambient hκ hi (hpVal_cond i hi).1
  let p_star := mkFuncM (omegaM M) hpVal_def
  have hp_star_P : p_star ∈ₘ ℙ.P :=
    (mem_levySlicePoset_iff hκ (subM_refl _)).mpr
      ⟨isFuncM_mkFuncM hpVal_def hpVal_amb, fun i hi => by
        rw [appM_mkFuncM hpVal_def hpVal_amb hi]; exact (hpVal_cond i hi).1⟩
  have hp_star_le : ple ℙ p_star q0 := by
    dsimp only [ℙ, levyProdPoset]
    rw [ple_levySlicePoset_iff hκ (subM_refl _) hp_star_P hq0]
    intro i hi; rw [appM_mkFuncM hpVal_def hpVal_amb hi]; exact (hpVal_cond i hi).2
  have hp_star_lt : ∀ i : M, i ∈ₘ d → (p_star ⬝ₘ i) = (u_star ⬝ₘ i) := fun i hi => by
    rw [appM_mkFuncM hpVal_def hpVal_amb (omegaM_isOrdinal.1 d hd i hi), hpVal_eq_lt i hi]
  have hp_star_ge : ∀ j : M, j ∈ₘ omegaM M → (p_star ⬝ₘ addM d j) = ((r_star ⬝ₘ j) ⬝ₘ γTail j) := fun j hj => by
    rw [appM_mkFuncM hpVal_def hpVal_amb (addM_mem_omegaM hd hj), hpVal_eq_ge j hj]
  -- Now prove `Forces ℙ p_star homogForSeqFormula ![fdot, checkM ℙ κ_seq, checkM ℙ (omegaM M)]` via `forces_iff_forall_generic`!
  refine ⟨p_star, hp_star_P, hp_star_le, ?_⟩
  have hvec_n : (fun i : Fin 3 =>
      (![⟨fdot, hfdot⟩, ⟨checkM ℙ κ_seq, isPName_checkM ℙ κ_seq⟩,
         ⟨checkM ℙ (omegaM M), isPName_checkM ℙ (omegaM M)⟩] i : PName ℙ).1) =
      ![fdot, checkM ℙ κ_seq, checkM ℙ (omegaM M)] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [← hvec_n]
  apply forces_of_forall_generic ℙ hp_star_P homogForSeqFormula
  intro G hG hp_star_G
  let M₂ := ForcingExt ℙ hG
  have hreal_vec : (fun i : Fin 3 => mkExt ℙ hG
      (![⟨fdot, hfdot⟩, ⟨checkM ℙ κ_seq, isPName_checkM ℙ κ_seq⟩, ⟨checkM ℙ (omegaM M), isPName_checkM ℙ (omegaM M)⟩] i)) =
      ![mkExt ℙ hG ⟨fdot, hfdot⟩, embedG ℙ hG κ_seq, embedG ℙ hG (omegaM M)] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [hreal_vec, realize_homogForSeqFormula]
  -- Define `sh : embedG ωₘ → embedG ωₘ` (`i ↦ d + i`) and `C(i)` in `M₂` using the generic filter `genName ℙ`!
  have hω_eq : embedG ℙ hG (omegaM M) = omegaM M₂ := embedG_omegaM ℙ hG
  let sh₀ := mkFuncM (omegaM M) (DefFn2.fix_left defFn2_addM d)
  have hsh₀_fn : IsFuncM sh₀ (omegaM M) (omegaM M) :=
    isFuncM_mkFuncM (DefFn2.fix_left defFn2_addM d) fun i hi => addM_mem_omegaM hd hi
  let sh : M₂ := embedG ℙ hG sh₀
  have hsh_fn : IsFuncM sh (embedG ℙ hG (omegaM M)) (embedG ℙ hG (omegaM M)) :=
    (embedG_isFuncM ℙ hG).mpr hsh₀_fn
  -- Build `G₂_set := mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩` inside `M₂` (so `a ∈ₘ G₂_set ↔ ∃ q ∈ G, a = embedG q`)!
  let G₂_set : M₂ := mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩
  have hmem_G₂ : ∀ q : M, embedG ℙ hG q ∈ₘ G₂_set ↔ q ∈ G := fun q => by
    rw [mem_Gdot_iff ℙ hG]
    exact ⟨fun ⟨r, hrG, heq⟩ => ((embedG_inj ℙ hG).mp heq).symm ▸ hrG, fun hqG => ⟨q, hqG, rfl⟩⟩
  -- Define `C : ωₘ^{M₂} → M₂` in `M₂` via `mkFuncM`:
  -- `C ⬝ₘ i := { x ∈ₘ embedG A₀ | x ∈ₘ (embedG κ_seq) ⬝ₘ (d + i) ∧ (∀ j' ∈ₘ i, (embedG κ_seq) ⬝ₘ (d + j') ∈ₘ x) ∧
  --              ∃ q ∈ₘ G₂_set, ((embedG b_star ⬝ₘ i) ⬝ₘ snocSeqM i (embedG (γTail i)) x) ⊆ₘ (q ⬝ₘ (d + i)) }`!
  -- Build clean `bMap : ωₘ → (A₀ → ran)` in `M` so `embedG_appM` applies cleanly in `M₂`!
  let bMapJ : M → M := fun j =>
    mkFuncM A₀ (DefFn1.comp (DefFn2.fix_left (defFn3_snocSeqM j) (γTail j)) (DefFn2.fix_left defFn2_appM (b_star ⬝ₘ j)))
  have hbMapJ_def : DefFn1 M bMapJ := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ A₀ ∧ opairM (xs 3) ((b_star ⬝ₘ xs 0) ⬝ₘ snocSeqM (xs 0) (γTail (xs 0)) (xs 3)) = xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const A₀))).and
        ((def_let1 hγTail_def 0
          (def_let2 defFn2_opairM 0 3
            (def_let2 defFn2_insertM 5 4
              (def_let1 (DefFn2.fix_left defFn2_appM b_star) 0
                (def_let2 defFn2_appM 7 6
                  (def_let2 defFn2_opairM 3 8 (Definable.reindex (g := ![9, 2]) Def2.eq))))))).iff_of_equiv fun xs => by
          simp [Fin.snoc, snocSeqM]; rfl)
    have h3 : Def3 M (fun j S p => p ∈ₘ S ↔ ∃ x : M, x ∈ₘ A₀ ∧ opairM x ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (γTail j) x) = p) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
      constructor
      · intro h; apply extM; intro p; dsimp only [bMapJ]; rw [mem_mkFuncM]; exact (h p).symm
      · intro heq p; rw [← heq]; dsimp only [bMapJ]; exact mem_mkFuncM _
  let bMap := mkFuncM (omegaM M) hbMapJ_def
  have hbMap_fn : IsFuncM bMap (omegaM M) (ranM bMap) :=
    isFuncM_mkFuncM hbMapJ_def fun j hj => mem_ranM.mpr ⟨j, (mem_mkFuncM hbMapJ_def).mpr ⟨j, hj, rfl⟩⟩
  have hbMap_app : ∀ j x : M, j ∈ₘ omegaM M → x ∈ₘ A₀ →
      ((bMap ⬝ₘ j) ⬝ₘ x) = ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (γTail j) x) := fun j x hj hx => by
    have h1 : (bMap ⬝ₘ j) = bMapJ j :=
      appM_mkFuncM (Y := ranM bMap) hbMapJ_def (fun i hi => mem_ranM.mpr ⟨i, (mem_mkFuncM hbMapJ_def).mpr ⟨i, hi, rfl⟩⟩) hj
    rw [h1]
    exact appM_mkFuncM (Y := ranM (bMapJ j)) _ (fun a ha => mem_ranM.mpr ⟨a, (mem_mkFuncM _).mpr ⟨a, ha, rfl⟩⟩) hx
  have hbMapJ_fn : ∀ j : M, j ∈ₘ omegaM M → IsFuncM (bMap ⬝ₘ j) A₀ (ranM (bMap ⬝ₘ j)) := fun j hj => by
    have h1 : (bMap ⬝ₘ j) = bMapJ j :=
      appM_mkFuncM (Y := ranM bMap) hbMapJ_def (fun i hi => mem_ranM.mpr ⟨i, (mem_mkFuncM hbMapJ_def).mpr ⟨i, hi, rfl⟩⟩) hj
    rw [h1]; exact isFuncM_mkFuncM _ fun a ha => mem_ranM.mpr ⟨a, (mem_mkFuncM _).mpr ⟨a, ha, rfl⟩⟩
  let eA₀ : M₂ := embedG ℙ hG A₀
  let eκ : M₂ := embedG ℙ hG κ_seq
  let eb : M₂ := embedG ℙ hG bMap
  let ed : M₂ := embedG ℙ hG d
  have heb_app : ∀ j x : M, j ∈ₘ omegaM M → x ∈ₘ A₀ →
      ((eb ⬝ₘ embedG ℙ hG j) ⬝ₘ embedG ℙ hG x) = embedG ℙ hG ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (γTail j) x) := fun j x hj hx => by
    rw [embedG_appM ℙ hG hbMap_fn hj, embedG_appM ℙ hG (hbMapJ_fn j hj) hx, hbMap_app j x hj hx]
  let Cin : M₂ → M₂ → Prop := fun i x =>
    x ∈ₘ (eκ ⬝ₘ addM ed i) ∧
    (∀ j' : M₂, j' ∈ₘ i → (eκ ⬝ₘ addM ed j') ∈ₘ x) ∧
    ∃ q : M₂, q ∈ₘ G₂_set ∧ ((eb ⬝ₘ i) ⬝ₘ x) ⊆ₘ (q ⬝ₘ addM ed i)
  have hCin_def : Def2 M₂ Cin := by
    have hc1 : Def2 M₂ (fun i x => x ∈ₘ (eκ ⬝ₘ addM ed i)) :=
      (def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_addM ed) (DefFn2.fix_left defFn2_appM eκ)) 0
        (Definable.reindex (g := ![1, 2]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]
    have hc2 : Def2 M₂ (fun i x => ∀ j' : M₂, j' ∈ₘ i → (eκ ⬝ₘ addM ed j') ∈ₘ x) := by
      have h3 : Definable M₂ (fun xs : Fin 3 → M₂ => xs 2 ∈ₘ xs 0 → (eκ ⬝ₘ addM ed (xs 2)) ∈ₘ xs 1) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0]) Def2.mem)).imp
          ((def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_addM ed) (DefFn2.fix_left defFn2_appM eκ)) 2
            (Definable.reindex (g := ![3, 1]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc])
      exact (Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hc3 : Def2 M₂ (fun i x => ∃ q : M₂, q ∈ₘ G₂_set ∧ ((eb ⬝ₘ i) ⬝ₘ x) ⊆ₘ (q ⬝ₘ addM ed i)) := by
      have h3 : Definable M₂ (fun xs : Fin 3 → M₂ =>
          xs 2 ∈ₘ G₂_set ∧ ((eb ⬝ₘ xs 0) ⬝ₘ xs 1) ⊆ₘ (xs 2 ⬝ₘ addM ed (xs 0))) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const G₂_set))).and
          ((def_let1 (DefFn2.fix_left defFn2_appM eb) 0
            (def_let2 defFn2_appM 3 1
              (def_let1 (DefFn2.fix_left defFn2_addM ed) 0
                (def_let2 defFn2_appM 2 5
                  (Definable.reindex (g := ![4, 6]) def2_subM))))).iff_of_equiv fun xs => by
            simp [Fin.snoc]; rfl)
      exact (Definable.ex h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact hc1.and (hc2.and hc3)
  let CiFn : M₂ → M₂ := fun i => sepM eA₀ (Def1.of_def2_left i hCin_def)
  have hCiFn_def : DefFn1 M₂ CiFn := by
    have h3 : Def3 M₂ (fun i S x => x ∈ₘ S ↔ x ∈ₘ eA₀ ∧ Cin i x) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const eA₀)).and (Def3.of_def2_02 hCin_def))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun i S => by
      constructor
      · intro h; apply extM; intro x; dsimp only [CiFn]; rw [mem_sepM]; exact (h x).symm
      · intro heq x; rw [← heq]; dsimp only [CiFn]; exact mem_sepM _
  let C : M₂ := mkFuncM (embedG ℙ hG (omegaM M)) hCiFn_def
  have hC_mem_ran : ∀ i : M₂, i ∈ₘ embedG ℙ hG (omegaM M) → CiFn i ∈ₘ ranM C := fun i hi =>
    mem_ranM.mpr ⟨i, (mem_mkFuncM hCiFn_def).mpr ⟨i, hi, rfl⟩⟩
  have hC_fn : IsFuncM C (embedG ℙ hG (omegaM M)) (ranM C) := isFuncM_mkFuncM hCiFn_def hC_mem_ran
  have hC_app : ∀ i : M₂, i ∈ₘ embedG ℙ hG (omegaM M) → (C ⬝ₘ i) = CiFn i := fun i hi =>
    appM_mkFuncM hCiFn_def hC_mem_ran hi
  -- Cofinality of `CiFn (embedG i₀)` in `embedG (κ_seq ⬝ₘ addM d i₀)` via density below `p_star`!
  have hCi_cof : ∀ i₀ α₀ : M, i₀ ∈ₘ omegaM M → α₀ ∈ₘ (κ_seq ⬝ₘ addM d i₀) →
      ∃ x : M₂, x ∈ₘ CiFn (embedG ℙ hG i₀) ∧ embedG ℙ hG α₀ ⊆ₘ x := fun i₀ α₀ hi₀ hα₀ => by
    have hdi_om : addM d i₀ ∈ₘ omegaM M := addM_mem_omegaM hd hi₀
    have hadd_eq : addM ed (embedG ℙ hG i₀) = embedG ℙ hG (addM d i₀) := (embedG_addM ℙ hG hd hi₀).symm
    have heκ_eq : (eκ ⬝ₘ addM ed (embedG ℙ hG i₀)) = embedG ℙ hG (κ_seq ⬝ₘ addM d i₀) := by
      rw [hadd_eq]; exact embedG_appM ℙ hG hκ.1.1 hdi_om
    have hD_def : Def1 M (fun q => ∃ x : M, x ∈ₘ A₀ ∧ α₀ ⊆ₘ x ∧ x ∈ₘ (κ_seq ⬝ₘ addM d i₀) ∧
        (∀ j' : M, j' ∈ₘ i₀ → (κ_seq ⬝ₘ addM d j') ∈ₘ x) ∧
        ((b_star ⬝ₘ i₀) ⬝ₘ snocSeqM i₀ (γTail i₀) x) ⊆ₘ (q ⬝ₘ addM d i₀)) := by
      have h2_all : Def2 M (fun _ x => ∀ j' : M, j' ∈ₘ i₀ → (κ_seq ⬝ₘ addM d j') ∈ₘ x) := by
        have h3 : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ i₀ → (κ_seq ⬝ₘ addM d (xs 2)) ∈ₘ xs 1) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const i₀))).imp
            ((def_let1 (DefFn1.comp (DefFn2.fix_left defFn2_addM d) (DefFn2.fix_left defFn2_appM κ_seq)) 2
              (Definable.reindex (g := ![3, 1]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc])
        exact (Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have h2_sub : Def2 M (fun q x => ((b_star ⬝ₘ i₀) ⬝ₘ snocSeqM i₀ (γTail i₀) x) ⊆ₘ (q ⬝ₘ addM d i₀)) :=
        (def_let1 (DefFn1.comp (DefFn2.fix_left (defFn3_snocSeqM i₀) (γTail i₀)) (DefFn2.fix_left defFn2_appM (b_star ⬝ₘ i₀))) 1
          (def_let1 (DefFn2.fix_right defFn2_appM (addM d i₀)) 0
            (Definable.reindex (g := ![2, 3]) def2_subM))).iff_of_equiv fun xs => by simp [Fin.snoc]
      have h2 : Def2 M (fun q x => x ∈ₘ A₀ ∧ α₀ ⊆ₘ x ∧ x ∈ₘ (κ_seq ⬝ₘ addM d i₀) ∧
          (∀ j' : M, j' ∈ₘ i₀ → (κ_seq ⬝ₘ addM d j') ∈ₘ x) ∧
          ((b_star ⬝ₘ i₀) ⬝ₘ snocSeqM i₀ (γTail i₀) x) ⊆ₘ (q ⬝ₘ addM d i₀)) :=
        (Def2.of_def1_right (Def1.mem_const A₀)).and
          ((Def2.of_def1_right (Def1.of_def2_left α₀ def2_subM)).and
            ((Def2.of_def1_right (Def1.mem_const (κ_seq ⬝ₘ addM d i₀))).and (h2_all.and h2_sub)))
      exact Def1.ex_of_def2 h2
    have hDfull_def : Def1 M (fun q =>
        (∃ x : M, x ∈ₘ A₀ ∧ α₀ ⊆ₘ x ∧ x ∈ₘ (κ_seq ⬝ₘ addM d i₀) ∧
          (∀ j' : M, j' ∈ₘ i₀ → (κ_seq ⬝ₘ addM d j') ∈ₘ x) ∧
          ((b_star ⬝ₘ i₀) ⬝ₘ snocSeqM i₀ (γTail i₀) x) ⊆ₘ (q ⬝ₘ addM d i₀)) ∨
        ∀ r : M, r ∈ₘ ℙ.P → ple ℙ r q → ¬ ple ℙ r p_star) := by
      have hinc : Def1 M (fun q => ∀ r : M, r ∈ₘ ℙ.P → ple ℙ r q → ¬ ple ℙ r p_star) := by
        have h2 : Def2 M (fun q r => (r ∈ₘ ℙ.P ∧ ple ℙ r q) → ¬ ple ℙ r p_star) :=
          ((Def2.of_def1_right (Def1.mem_const ℙ.P)).and
            ((def_let2 defFn2_opairM 1 0 (Definable.reindex (g := ![2]) (Def1.mem_const ℙ.le))).iff_of_equiv fun xs => by simp [Fin.snoc, ple])).imp
            ((def_letC p_star (def_let2 defFn2_opairM 1 2 (Definable.reindex (g := ![3]) (Def1.mem_const ℙ.le)))).iff_of_equiv fun xs => by simp [Fin.snoc, ple]).not
        exact (Def1.all_of_def2 h2).iff_of_equiv fun q =>
          ⟨fun h r hr hle => h r ⟨hr, hle⟩, fun h r ⟨hr, hle⟩ => h r hr hle⟩
      exact hD_def.or hinc
    obtain ⟨D, hD_mem⟩ := sep_exists hDfull_def ℙ.P
    have hD_dense : IsDenseM ℙ D := by
      refine ⟨fun q hq => ((hD_mem q).mp hq).1, fun q hq => ?_⟩
      by_cases hcompat : ∃ r : M, r ∈ₘ ℙ.P ∧ ple ℙ r q ∧ ple ℙ r p_star
      · obtain ⟨r, hr_P, hr_q, hr_pstar⟩ := hcompat
        have hr_sl := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hr_P
        have hri_cond : IsLevyCond (levyLam κ_seq (addM d i₀)) (κ_seq ⬝ₘ addM d i₀) (r ⬝ₘ addM d i₀) := hr_sl.2 _ hdi_om
        have hlam_reg := levyLam_isRegular hκ hdi_om
        have hlam_lt := levyLam_lt_kappa hκ hdi_om
        have hκi_inacc := (hκ.2 (addM d i₀) hdi_om).1
        obtain ⟨β, hβ_lt, hri_box⟩ := levyCond_exists_box hlam_reg.1 hκi_inacc hlam_lt hri_cond
        have hκi_ord : IsOrdinalM (κ_seq ⬝ₘ addM d i₀) := hκi_inacc.1.1.1.1
        have hδ_ex : ∃ δ : M, δ ∈ₘ (κ_seq ⬝ₘ addM d i₀) ∧ ∀ j' : M, j' ∈ₘ i₀ → (κ_seq ⬝ₘ addM d j') ∈ₘ δ := by
          rcases omegaM_eq_zero_or_succ hi₀ with rfl | ⟨i', hi', rfl⟩
          · exact ⟨emptyM M, hκi_ord.1 _ hκi_inacc.2.1 _ mem_omegaM_zero,
              fun j' hj' => (notMem_emptyM j' hj').elim⟩
          · have hdi'_lt : addM d i' ∈ₘ addM d (succOrdM i') := by rw [addM_succ d hi']; exact mem_succOrdM.mpr (Or.inl rfl)
            have hlt' : (κ_seq ⬝ₘ addM d i') ∈ₘ (κ_seq ⬝ₘ addM d (succOrdM i')) :=
              hκ.1.2 (addM d i') (addM d (succOrdM i')) (addM_mem_omegaM hd hi') hdi_om hdi'_lt
            refine ⟨succOrdM (κ_seq ⬝ₘ addM d i'), succOrdM_mem_of_infCardinal hκi_inacc.1.1 hlt', fun j' hj' => ?_⟩
            rcases mem_succOrdM.mp hj' with rfl | hlt''
            · exact mem_succOrdM.mpr (Or.inl rfl)
            · exact mem_succOrdM.mpr (Or.inr (hκ.1.2 _ _ (addM_mem_omegaM hd (omegaM_isOrdinal.1 _ hi' j' hlt''))
                (addM_mem_omegaM hd hi') (addM_strict_mono_right hd (omegaM_isOrdinal.1 _ hi' j' hlt'') hi' hlt'')))
        obtain ⟨δ, hδ_lt, hδ_gt⟩ := hδ_ex
        let bound := (α₀ ∪ₘ β) ∪ₘ δ
        have hbound_lt : bound ∈ₘ (κ_seq ⬝ₘ addM d i₀) := by
          have h1 : α₀ ∪ₘ β ∈ₘ (κ_seq ⬝ₘ addM d i₀) := by
            rcases ord_union_eq_max (isOrdinalM_mem hκi_ord hα₀) (isOrdinalM_mem hκi_ord hβ_lt) with h | h
            · rwa [h]
            · rwa [h]
          rcases ord_union_eq_max (isOrdinalM_mem hκi_ord h1) (isOrdinalM_mem hκi_ord hδ_lt) with h | h
          · dsimp only [bound]; rwa [h]
          · dsimp only [bound]; rwa [h]
        obtain ⟨x, hxA₀, hbound_x, hx_lt⟩ := hA₀_cof i₀ bound hi₀ hbound_lt
        have hα_x : α₀ ⊆ₘ x := fun z hz => hbound_x z (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl hz))))
        have hβ_x : β ⊆ₘ x := fun z hz => hbound_x z (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hz))))
        have hδ_x : ∀ j' : M, j' ∈ₘ i₀ → (κ_seq ⬝ₘ addM d j') ∈ₘ x := fun j' hj' =>
          hbound_x _ (mem_unionM.mpr (Or.inr (hδ_gt j' hj')))
        have hb_sp := hb_cond i₀ x hi₀ hxA₀ hx_lt hδ_x
        let b := (b_star ⬝ₘ i₀) ⬝ₘ snocSeqM i₀ (γTail i₀) x
        have hri_ext_pstar : ((r_star ⬝ₘ i₀) ⬝ₘ γTail i₀) ⊆ₘ (r ⬝ₘ addM d i₀) := by
          rw [← hp_star_ge i₀ hi₀]
          exact ((ple_levySlicePoset_iff hκ (subM_refl _) hr_P hp_star_P).mp hr_pstar) _ hdi_om
        have hagr : ∀ a : M, a ∈ₘ domM (r ⬝ₘ addM d i₀) → a ∈ₘ domM b → ((r ⬝ₘ addM d i₀) ⬝ₘ a) = (b ⬝ₘ a) := fun a ha1 ha2 => by
          rcases mem_domM.mp ha1 with ⟨v₁, hv₁⟩
          rcases mem_prodM.mp (mem_powersetM.mp hri_box _ hv₁) with ⟨a', ha'β, _, _, heqa⟩
          have ha_eq : a = a' := (opairM_inj heqa).1
          rcases mem_prodM.mp (ha_eq ▸ ha'β) with ⟨ξ, hξβ, η, _, rfl⟩
          rcases mem_prodM.mp (hb_sp.1.2.1 _ ha2) with ⟨ξ', _, η', hη', heq2⟩
          obtain ⟨hξ_eq, hη_eq⟩ := opairM_inj heq2
          subst hξ_eq; subst hη_eq
          have ha_in_xlam : opairM ξ η ∈ₘ (x ×ₘ levyLam κ_seq (addM d i₀)) :=
            opairM_mem_prodM.mpr ⟨hβ_x ξ hξβ, hη'⟩
          rcases mem_domM.mp ha2 with ⟨v₂, hv₂⟩
          have hv₂_res : opairM (opairM ξ η) v₂ ∈ₘ restrictM b (x ×ₘ levyLam κ_seq (addM d i₀)) :=
            mem_restrictM.mpr ⟨hv₂, opairM ξ η, ha_in_xlam, v₂, rfl⟩
          rw [hb_sp.2] at hv₂_res
          have hv₂_r : opairM (opairM ξ η) v₂ ∈ₘ (r ⬝ₘ addM d i₀) := hri_ext_pstar _ hv₂_res
          exact (appM_eq_of_mem hri_cond.1 hv₂_r).trans (appM_eq_of_mem hb_sp.1.1 hv₂).symm
        have hcompat_u := levyCol_union_compat hlam_reg.1
          ((mem_levyColPoset_iff hlam_reg.1).mpr hri_cond) ((mem_levyColPoset_iff hlam_reg.1).mpr hb_sp.1) hagr
        have hupd := levyProd_update_coord hκ hr_P hdi_om ((mem_levyColPoset_iff hlam_reg.1).mp hcompat_u.1)
          (fun z hz => mem_unionM.mpr (Or.inl hz))
        refine ⟨updateFnM (addM d i₀) ((r ⬝ₘ addM d i₀) ∪ₘ b) r, (hD_mem _).mpr ⟨hupd.1, Or.inl ⟨x, hxA₀, hα_x, hx_lt, hδ_x, ?_⟩⟩,
          ℙ.trans _ r q hupd.2.1 hr_q⟩
        rw [hupd.2.2]; exact fun z hz => mem_unionM.mpr (Or.inr hz)
      · push Not at hcompat
        exact ⟨q, (hD_mem q).mpr ⟨hq, Or.inr hcompat⟩, ℙ.refl q hq⟩
    obtain ⟨q, hqG, hqD⟩ := hG.generic D hD_dense
    rcases ((hD_mem q).mp hqD).2 with ⟨x₀, hx₀A, hα₀x, hx₀_lt, hδ₀, hb_sub_q⟩ | hno
    · refine ⟨embedG ℙ hG x₀, ?_, (embedG_subM ℙ hG).mpr hα₀x⟩
      refine (mem_sepM _).mpr ⟨(embedG_mem_iff ℙ hG).mpr hx₀A, ?_, ?_, ?_⟩
      · rw [heκ_eq]; exact (embedG_mem_iff ℙ hG).mpr hx₀_lt
      · intro j' hj'
        rcases (mem_embedG_iff ℙ hG j' i₀).mp hj' with ⟨j₀, hj₀, rfl⟩
        rw [← embedG_addM ℙ hG hd (omegaM_isOrdinal.1 i₀ hi₀ j₀ hj₀),
            embedG_appM ℙ hG hκ.1.1 (addM_mem_omegaM hd (omegaM_isOrdinal.1 i₀ hi₀ j₀ hj₀))]
        exact (embedG_mem_iff ℙ hG).mpr (hδ₀ j₀ hj₀)
      · refine ⟨embedG ℙ hG q, (hmem_G₂ q).mpr hqG, ?_⟩
        have hq_sl := (mem_levySlicePoset_iff hκ (subM_refl _)).mp (hG.sub_P q hqG)
        have hq_app : (embedG ℙ hG q ⬝ₘ addM ed (embedG ℙ hG i₀)) = embedG ℙ hG (q ⬝ₘ addM d i₀) := by
          rw [hadd_eq]; exact embedG_appM ℙ hG hq_sl.1 hdi_om
        rw [hq_app, heb_app i₀ x₀ hi₀ hx₀A]
        exact (embedG_subM ℙ hG).mpr hb_sub_q
    · obtain ⟨r, hrG, hr_q, hr_p⟩ := hG.compat hqG hp_star_G
      exact (hno r (hG.sub_P r hrG) hr_q hr_p).elim
  refine ⟨sh, C, hsh_fn, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) `sh(i+1) = sh(i)+1`
    intro i si hi hsi i' si' hi' hsi'
    rcases (mem_embedG_iff ℙ hG i (omegaM M)).mp hi with ⟨i₀, hi₀, rfl⟩
    have hsi_eq : si = embedG ℙ hG (addM d i₀) := by
      have h1 := appM_eq_of_mem hsh_fn hsi
      have h2 := embedG_appM ℙ hG hsh₀_fn hi₀
      rw [appM_mkFuncM (DefFn2.fix_left defFn2_addM d) (fun a ha => addM_mem_omegaM hd ha) hi₀] at h2
      exact h1.symm.trans h2
    have hi'_eq : i' = embedG ℙ hG (succOrdM i₀) := extM fun z => by
      rw [hi', embedG_succOrdM, mem_succOrdM, or_comm]
    have hsi'_eq : si' = embedG ℙ hG (succOrdM (addM d i₀)) := by
      rw [hi'_eq] at hsi'
      have h1 := appM_eq_of_mem hsh_fn hsi'
      have h2 := embedG_appM ℙ hG hsh₀_fn (mem_omegaM_succ hi₀)
      rw [appM_mkFuncM (DefFn2.fix_left defFn2_addM d) (fun a ha => addM_mem_omegaM hd ha) (mem_omegaM_succ hi₀),
          addM_succ d hi₀] at h2
      exact h1.symm.trans h2
    rw [hsi_eq, hsi'_eq, embedG_succOrdM]
    intro z; exact mem_succOrdM.trans or_comm
  · -- (3) C domain check 1
    intro p hp; rcases mem_prodM.mp (hC_fn.1 p hp) with ⟨i, hi, Ci, _, rfl⟩; exact ⟨i, Ci, hi, rfl⟩
  · -- (3) C domain check 2
    intro i hi; obtain ⟨Ci, _, hCi, hu⟩ := hC_fn.2 i hi; exact ⟨Ci, hCi, hu⟩
  · -- (4) Cofinality of `C(i)` in `κ_seq(d + i)`!
    intro i si Ci hi hsi hCi ki hki
    rcases (mem_embedG_iff ℙ hG i (omegaM M)).mp hi with ⟨i₀, hi₀, rfl⟩
    have hsi_eq : si = embedG ℙ hG (addM d i₀) := by
      have h1 := appM_eq_of_mem hsh_fn hsi
      have h2 := embedG_appM ℙ hG hsh₀_fn hi₀
      rw [appM_mkFuncM (DefFn2.fix_left defFn2_addM d) (fun a ha => addM_mem_omegaM hd ha) hi₀] at h2
      exact h1.symm.trans h2
    have hki_eq : ki = embedG ℙ hG (κ_seq ⬝ₘ addM d i₀) := by
      rw [hsi_eq] at hki
      have hfn := (embedG_isFuncM ℙ hG).mpr hκ.1.1
      exact (appM_eq_of_mem hfn hki).symm.trans (embedG_appM ℙ hG hκ.1.1 (addM_mem_omegaM hd hi₀))
    have hCi_eq : Ci = CiFn (embedG ℙ hG i₀) := by
      rw [← hC_app _ hi]; exact (appM_eq_of_mem hC_fn hCi).symm
    have hadd_eq : addM ed (embedG ℙ hG i₀) = embedG ℙ hG (addM d i₀) := (embedG_addM ℙ hG hd hi₀).symm
    have heκ_eq : (eκ ⬝ₘ addM ed (embedG ℙ hG i₀)) = embedG ℙ hG (κ_seq ⬝ₘ addM d i₀) := by
      rw [hadd_eq]; exact embedG_appM ℙ hG hκ.1.1 (addM_mem_omegaM hd hi₀)
    rw [hCi_eq, hki_eq]
    refine ⟨fun x hx => ?_, fun α hα => ?_⟩
    · have h1 := ((mem_sepM _).mp hx).2.1
      rwa [heκ_eq] at h1
    · rcases (mem_embedG_iff ℙ hG α _).mp hα with ⟨α₀, hα₀, rfl⟩
      exact hCi_cof i₀ α₀ hi₀ hα₀
  · -- (5) Homogeneity of `C`!
    intro n idx a b hn hidx hinc ha1 ha2 hb1 hb2 hab ra rb ca cb hra hrb hca hcb
    -- First extract `IsFuncM (mkExt fdot) ...` from `hq0_func` + `p_star ≤ q0` + `p_star ∈ G`!
    have hq0G : q0 ∈ G := hG.upward hp_star_G hq0 hp_star_le
    have hf_fn : IsFuncM (mkExt ℙ hG ⟨fdot, hfdot⟩)
        (embedG ℙ hG (finSubM (sUnionM (ranM κ_seq)))) (embedG ℙ hG (natToM M 2)) := by
      have hreal := (truth_lemma ℙ hG funcFormula
        ![⟨fdot, hfdot⟩, ⟨checkM ℙ (finSubM (sUnionM (ranM κ_seq))), isPName_checkM ℙ _⟩,
          ⟨checkM ℙ (natToM M 2), isPName_checkM ℙ _⟩]).mpr ⟨q0, hq0G, by
            convert hq0_func using 1
            funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i⟩
      have hvec : (fun i : Fin 3 => mkExt ℙ hG
          (![⟨fdot, hfdot⟩, ⟨checkM ℙ (finSubM (sUnionM (ranM κ_seq))), isPName_checkM ℙ _⟩,
            ⟨checkM ℙ (natToM M 2), isPName_checkM ℙ _⟩] i)) =
          ![mkExt ℙ hG ⟨fdot, hfdot⟩, embedG ℙ hG (finSubM (sUnionM (ranM κ_seq))), embedG ℙ hG (natToM M 2)] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
      rw [hvec, realize_funcFormula] at hreal
      exact hreal
    rcases (mem_embedG_iff ℙ hG n (omegaM M)).mp hn with ⟨n₀, hn₀, rfl⟩
    -- Notice `a, b` are functions from `embedG n₀` into `eA₀`!
    have hfun_A₀ : ∀ g : M₂, (∀ p : M₂, p ∈ₘ g → ∃ k x : M₂, k ∈ₘ embedG ℙ hG n₀ ∧ p = opairM k x) →
        (∀ k : M₂, k ∈ₘ embedG ℙ hG n₀ → ∃ x : M₂, opairM k x ∈ₘ g ∧ ∀ x' : M₂, opairM k x' ∈ₘ g → x' = x) →
        (∀ k ik Ck : M₂, k ∈ₘ embedG ℙ hG n₀ → opairM k ik ∈ₘ idx → opairM ik Ck ∈ₘ C → ∀ x : M₂, opairM k x ∈ₘ g → x ∈ₘ Ck) →
        IsFuncM g (embedG ℙ hG n₀) eA₀ := fun g hg1 hg2 hgC => by
      refine ⟨fun p hp => ?_, fun k hk => ?_⟩
      · obtain ⟨k, x, hk, rfl⟩ := hg1 p hp
        have hik : (idx ⬝ₘ k) ∈ₘ embedG ℙ hG (omegaM M) := appM_mem hidx hk
        have hxC := hgC k (idx ⬝ₘ k) (C ⬝ₘ (idx ⬝ₘ k)) hk (opairM_appM_mem hidx hk) (opairM_appM_mem hC_fn hik) x hp
        rw [hC_app _ hik] at hxC
        exact opairM_mem_prodM.mpr ⟨hk, ((mem_sepM _).mp hxC).1⟩
      · obtain ⟨x, hkx, hu⟩ := hg2 k hk
        have hik : (idx ⬝ₘ k) ∈ₘ embedG ℙ hG (omegaM M) := appM_mem hidx hk
        have hxC := hgC k (idx ⬝ₘ k) (C ⬝ₘ (idx ⬝ₘ k)) hk (opairM_appM_mem hidx hk) (opairM_appM_mem hC_fn hik) x hkx
        rw [hC_app _ hik] at hxC
        exact ⟨x, ((mem_sepM _).mp hxC).1, hkx, hu⟩
    have ha_fn : IsFuncM a (embedG ℙ hG n₀) eA₀ :=
      hfun_A₀ a ha1 ha2 (fun k ik Ck hk hik hCk => (hab k ik Ck hk hik hCk).1)
    have hb_fn : IsFuncM b (embedG ℙ hG n₀) eA₀ :=
      hfun_A₀ b hb1 hb2 (fun k ik Ck hk hik hCk => (hab k ik Ck hk hik hCk).2)
    -- By `ω₁`-closure of `ℙ`, `idx`, `a`, `b` all live in `M`!
    have hcl := levyProd_isOmega1Closed hκ
    have hω_inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
    have hn₀_lt_ω₁ : n₀ ∈ₘ succCardM (omegaM M) :=
      (succCardM_isRegular hω_inf).1.1.1.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 n₀ hn₀
    obtain ⟨idx₀, hidx₀_f, hidx_eq⟩ := kappaClosed_no_new_seq ℙ hG hcl (isOrdinalM_mem omegaM_isOrdinal hn₀) hn₀_lt_ω₁ hidx
    obtain ⟨a₀, ha₀_f, ha_eq⟩ := kappaClosed_no_new_seq ℙ hG hcl (isOrdinalM_mem omegaM_isOrdinal hn₀) hn₀_lt_ω₁ ha_fn
    obtain ⟨b₀, hb₀_f, hb_eq⟩ := kappaClosed_no_new_seq ℙ hG hcl (isOrdinalM_mem omegaM_isOrdinal hn₀) hn₀_lt_ω₁ hb_fn
    -- Pick `m₀ ∈ₘ omegaM M` bounding `ranM idx₀` (`m₀ = 0` if `n₀ = 0`, else `idx₀ ⬝ₘ predOrdM n₀`)!
    have hm₀_ex : ∃ m₀ : M, m₀ ∈ₘ omegaM M ∧ ∀ k : M, k ∈ₘ n₀ → (idx₀ ⬝ₘ k) ∈ₘ succOrdM m₀ := by
      rcases omegaM_eq_zero_or_succ hn₀ with rfl | ⟨n', hn', rfl⟩
      · exact ⟨emptyM M, mem_omegaM_zero, fun k hk => (notMem_emptyM k hk).elim⟩
      · refine ⟨idx₀ ⬝ₘ n', appM_mem hidx₀_f (mem_succOrdM.mpr (Or.inl rfl)), fun k hk => ?_⟩
        rcases mem_succOrdM.mp hk with rfl | hkn'
        · exact mem_succOrdM.mpr (Or.inl rfl)
        · have hlt := hinc (embedG ℙ hG k) (embedG ℙ hG n')
            (embedG ℙ hG (idx₀ ⬝ₘ k)) (embedG ℙ hG (idx₀ ⬝ₘ n'))
            ((embedG_mem_iff ℙ hG).mpr hk) ((embedG_mem_iff ℙ hG).mpr (mem_succOrdM.mpr (Or.inl rfl)))
            ((embedG_mem_iff ℙ hG).mpr hkn')
            (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk)))
            (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f (mem_succOrdM.mpr (Or.inl rfl)))))
          exact mem_succOrdM.mpr (Or.inr ((embedG_mem_iff ℙ hG).mp hlt))
    obtain ⟨m₀, hm₀, hidx_lt_sm₀⟩ := hm₀_ex
    let I₀ : M := ranM idx₀
    have hI₀_ps : I₀ ∈ₘ powersetM (succOrdM m₀) := mem_powersetM.mpr fun j hj => by
      rcases mem_ranM.mp hj with ⟨k, hk⟩
      have hk_n := (opairM_mem_prodM.mp (hidx₀_f.1 _ hk)).1
      rw [← appM_eq_of_mem hidx₀_f hk]; exact hidx_lt_sm₀ k hk_n
    -- Helper: for ANY `g₀ : n₀ → A₀` with `∀ k ∈ₘ n₀, embedG (g₀ ⬝ₘ k) ∈ₘ C (embedG (idx₀ ⬝ₘ k))`,
    -- `opairM (embedG (ranM g₀)) (embedG ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀)) ∈ₘ f`!
    have hval_eq : ∀ g₀ : M, IsFuncM g₀ n₀ A₀ →
        (∀ k : M, k ∈ₘ n₀ → embedG ℙ hG (g₀ ⬝ₘ k) ∈ₘ CiFn (embedG ℙ hG (idx₀ ⬝ₘ k))) →
        opairM (embedG ℙ hG (ranM g₀)) (embedG ℙ hG ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀)) ∈ₘ mkExt ℙ hG ⟨fdot, hfdot⟩ := by
      intro g₀ hg₀_f hg₀_C
      -- Build in `M₂` the nonempty family `j ↦ {x ∈ₘ eA₀ | x ∈ₘ CiFn j ∧ ∀ k ∈ₘ embedG n₀, ⟨k, j⟩ ∈ₘ idx → ⟨k, x⟩ ∈ₘ embedG g₀}`!
      let eg₀ : M₂ := embedG ℙ hG g₀
      let en₀ : M₂ := embedG ℙ hG n₀
      let esm₀ : M₂ := embedG ℙ hG (succOrdM m₀)
      have hRx_def : Def2 M₂ (fun j x => x ∈ₘ CiFn j ∧
          ∀ k : M₂, k ∈ₘ en₀ → opairM k j ∈ₘ idx → opairM k x ∈ₘ eg₀) := by
        have h1 : Def2 M₂ (fun j x => x ∈ₘ CiFn j) :=
          (def_let1 hCiFn_def 0 (Definable.reindex (g := ![1, 2]) Def2.mem)).iff_of_equiv fun xs => by simp [Fin.snoc]
        have h3 : Definable M₂ (fun xs : Fin 3 → M₂ =>
            (xs 2 ∈ₘ en₀ ∧ opairM (xs 2) (xs 0) ∈ₘ idx) → opairM (xs 2) (xs 1) ∈ₘ eg₀) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.mem_const en₀))).and
            ((def_let2 defFn2_opairM 2 0 (Definable.reindex (g := ![3]) (Def1.mem_const idx))).iff_of_equiv fun xs => by simp [Fin.snoc])).imp
            ((def_let2 defFn2_opairM 2 1 (Definable.reindex (g := ![3]) (Def1.mem_const eg₀))).iff_of_equiv fun xs => by simp [Fin.snoc])
        exact h1.and ((Definable.all h3).iff_of_equiv fun xs => by
          simp only [Fin.snoc]; exact ⟨fun h k hk1 hk2 => h k ⟨hk1, hk2⟩, fun h k ⟨hk1, hk2⟩ => h k hk1 hk2⟩)
      let BjFn : M₂ → M₂ := fun j => sepM eA₀ (Def1.of_def2_left j hRx_def)
      have hBj_def : DefFn1 M₂ BjFn := by
        have h3 : Def3 M₂ (fun j S x => x ∈ₘ S ↔ x ∈ₘ eA₀ ∧ (x ∈ₘ CiFn j ∧ ∀ k : M₂, k ∈ₘ en₀ → opairM k j ∈ₘ idx → opairM k x ∈ₘ eg₀)) :=
          (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const eA₀)).and (Def3.of_def2_02 hRx_def))
        exact (Def2.all_of_def3 h3).iff_of_equiv fun j S => by
          constructor
          · intro h; apply extM; intro x; dsimp only [BjFn]; rw [mem_sepM]; exact (h x).symm
          · intro heq x; rw [← heq]; dsimp only [BjFn]; exact mem_sepM _
      let Fam : M₂ := imageM esm₀ hBj_def
      have hFam_ne : ∀ B : M₂, B ∈ₘ Fam → ∃ x : M₂, x ∈ₘ B := fun B hB => by
        rcases (mem_imageM hBj_def).mp hB with ⟨j, hj, rfl⟩
        rcases (mem_embedG_iff ℙ hG j (succOrdM m₀)).mp hj with ⟨j₀, hj₀, rfl⟩
        have hj₀_om : j₀ ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm₀) j₀ hj₀
        by_cases hjI : ∃ k₀ : M, k₀ ∈ₘ n₀ ∧ (idx₀ ⬝ₘ k₀) = j₀
        · obtain ⟨k₀, hk₀, rfl⟩ := hjI
          refine ⟨embedG ℙ hG (g₀ ⬝ₘ k₀), (mem_sepM _).mpr ⟨(embedG_mem_iff ℙ hG).mpr (appM_mem hg₀_f hk₀), hg₀_C k₀ hk₀, fun k hk hkj => ?_⟩⟩
          rcases (mem_embedG_iff ℙ hG k n₀).mp hk with ⟨k', hk', rfl⟩
          have heq : (idx₀ ⬝ₘ k') = (idx₀ ⬝ₘ k₀) := by
            rw [hidx_eq] at hkj
            exact (embedG_inj ℙ hG).mp ((embedG_appM ℙ hG hidx₀_f hk').symm.trans (appM_eq_of_mem ((embedG_isFuncM ℙ hG).mpr hidx₀_f) hkj))
          have hk_eq : k' = k₀ := by
            rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn₀) hk')
                (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hn₀) hk₀) with hlt | rfl | hgt
            · exfalso
              have h := hinc (embedG ℙ hG k') (embedG ℙ hG k₀)
                (embedG ℙ hG (idx₀ ⬝ₘ k')) (embedG ℙ hG (idx₀ ⬝ₘ k₀))
                ((embedG_mem_iff ℙ hG).mpr hk') ((embedG_mem_iff ℙ hG).mpr hk₀) ((embedG_mem_iff ℙ hG).mpr hlt)
                (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk')))
                (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk₀)))
              exact mem_irreflM _ (heq ▸ (embedG_mem_iff ℙ hG).mp h)
            · rfl
            · exfalso
              have h := hinc (embedG ℙ hG k₀) (embedG ℙ hG k')
                (embedG ℙ hG (idx₀ ⬝ₘ k₀)) (embedG ℙ hG (idx₀ ⬝ₘ k'))
                ((embedG_mem_iff ℙ hG).mpr hk₀) ((embedG_mem_iff ℙ hG).mpr hk') ((embedG_mem_iff ℙ hG).mpr hgt)
                (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk₀)))
                (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk')))
              exact mem_irreflM _ (heq ▸ (embedG_mem_iff ℙ hG).mp h)
          rw [hk_eq]
          exact embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hg₀_f hk₀)
        · have h0_lt : emptyM M ∈ₘ (κ_seq ⬝ₘ addM d j₀) := by
            have hκj := (hκ.2 _ (addM_mem_omegaM hd hj₀_om)).1
            exact hκj.1.1.1.1.1 _ hκj.2.1 _ mem_omegaM_zero
          obtain ⟨x, hxC, _⟩ := hCi_cof j₀ (emptyM M) hj₀_om h0_lt
          refine ⟨x, (mem_sepM _).mpr ⟨((mem_sepM _).mp hxC).1, hxC, fun k hk hkj => ?_⟩⟩
          rcases (mem_embedG_iff ℙ hG k n₀).mp hk with ⟨k', hk', rfl⟩
          rw [hidx_eq] at hkj
          have heq : (idx₀ ⬝ₘ k') = j₀ := (embedG_inj ℙ hG).mp
            ((embedG_appM ℙ hG hidx₀_f hk').symm.trans (appM_eq_of_mem ((embedG_isFuncM ℙ hG).mpr hidx₀_f) hkj))
          exact (hjI ⟨k', hk', heq⟩).elim
      obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
      let xExt : M₂ := mkFuncM esm₀ (DefFn1.comp hBj_def (DefFn2.fix_left defFn2_appM ch))
      have hxExt_fn : IsFuncM xExt esm₀ eA₀ :=
        isFuncM_mkFuncM _ fun j hj => ((mem_sepM _).mp (hch_mem (BjFn j) ((mem_imageM hBj_def).mpr ⟨j, hj, rfl⟩))).1
      have hxExt_spec : ∀ j : M₂, j ∈ₘ esm₀ → (xExt ⬝ₘ j) ∈ₘ CiFn j ∧
          ∀ k : M₂, k ∈ₘ en₀ → opairM k j ∈ₘ idx → opairM k (xExt ⬝ₘ j) ∈ₘ eg₀ := fun j hj => by
        have h1 : (xExt ⬝ₘ j) = (ch ⬝ₘ BjFn j) :=
          appM_mkFuncM (Y := eA₀) _ (fun a ha => ((mem_sepM _).mp (hch_mem (BjFn a) ((mem_imageM hBj_def).mpr ⟨a, ha, rfl⟩))).1) hj
        rw [h1]
        exact ((mem_sepM _).mp (hch_mem (BjFn j) ((mem_imageM hBj_def).mpr ⟨j, hj, rfl⟩))).2
      have hsm₀_lt_ω₁ : succOrdM m₀ ∈ₘ succCardM (omegaM M) :=
        (succCardM_isRegular hω_inf).1.1.1.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 _ (mem_omegaM_succ hm₀)
      obtain ⟨x_seq, hx_seq_f, hxExt_eq⟩ :=
        kappaClosed_no_new_seq ℙ hG hcl (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm₀)) hsm₀_lt_ω₁ hxExt_fn
      -- Verify `x_seq` properties and get a single `r ∈ G` below `p_star` and all `b_star` witnesses on `succOrdM m₀`!
      have hx_seq_C : ∀ j : M, j ∈ₘ succOrdM m₀ → embedG ℙ hG (x_seq ⬝ₘ j) ∈ₘ CiFn (embedG ℙ hG j) := fun j hj => by
        have h := (hxExt_spec (embedG ℙ hG j) ((embedG_mem_iff ℙ hG).mpr hj)).1
        rwa [hxExt_eq, embedG_appM ℙ hG hx_seq_f hj] at h
      have hx_seq_agree : ∀ k : M, k ∈ₘ n₀ → (x_seq ⬝ₘ (idx₀ ⬝ₘ k)) = (g₀ ⬝ₘ k) := fun k hk => by
        have h := (hxExt_spec (embedG ℙ hG (idx₀ ⬝ₘ k)) ((embedG_mem_iff ℙ hG).mpr (hidx_lt_sm₀ k hk))).2
          (embedG ℙ hG k) ((embedG_mem_iff ℙ hG).mpr hk)
          (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk)))
        rw [hxExt_eq, embedG_appM ℙ hG hx_seq_f (hidx_lt_sm₀ k hk)] at h
        exact (embedG_inj ℙ hG).mp
          ((appM_eq_of_mem ((embedG_isFuncM ℙ hG).mpr hg₀_f) h).symm.trans (embedG_appM ℙ hG hg₀_f hk))
      have hx_seq_ord : ∀ j : M, j ∈ₘ succOrdM m₀ →
          (x_seq ⬝ₘ j) ∈ₘ (κ_seq ⬝ₘ addM d j) ∧ ∀ j' : M, j' ∈ₘ j → (κ_seq ⬝ₘ addM d j') ∈ₘ (x_seq ⬝ₘ j) := fun j hj => by
        have hj_om : j ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm₀) j hj
        obtain ⟨_, h1, h2, _⟩ := (mem_sepM _).mp (hx_seq_C j hj)
        refine ⟨?_, fun j' hj' => ?_⟩
        · rw [← embedG_addM ℙ hG hd hj_om, embedG_appM ℙ hG hκ.1.1 (addM_mem_omegaM hd hj_om)] at h1
          exact (embedG_mem_iff ℙ hG).mp h1
        · have hj'_om := omegaM_isOrdinal.1 j hj_om j' hj'
          have h := h2 (embedG ℙ hG j') ((embedG_mem_iff ℙ hG).mpr hj')
          rw [← embedG_addM ℙ hG hd hj'_om, embedG_appM ℙ hG hκ.1.1 (addM_mem_omegaM hd hj'_om)] at h
          exact (embedG_mem_iff ℙ hG).mp h
      -- Now use `omegaM_ind` in `M₂` to get ONE `r ∈ G` below `p_star` covering all `j ∈ₘ succOrdM m₀`!
      let eLe : M₂ := embedG ℙ hG ℙ.le
      let epStar : M₂ := embedG ℙ hG p_star
      let exSeq : M₂ := embedG ℙ hG x_seq
      have hPind_def : Def1 M₂ (fun k => k ⊆ₘ esm₀ → ∃ r : M₂, r ∈ₘ G₂_set ∧ opairM r epStar ∈ₘ eLe ∧
          ∀ j : M₂, j ∈ₘ k → ((eb ⬝ₘ j) ⬝ₘ (exSeq ⬝ₘ j)) ⊆ₘ (r ⬝ₘ addM ed j)) := by
        have h3 : Definable M₂ (fun xs : Fin 3 → M₂ =>
            xs 2 ∈ₘ xs 0 → ((eb ⬝ₘ xs 2) ⬝ₘ (exSeq ⬝ₘ xs 2)) ⊆ₘ (xs 1 ⬝ₘ addM ed (xs 2))) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 0]) Def2.mem)).imp
            ((def_let1 (DefFn2.fix_left defFn2_appM eb) 2
              (def_let1 (DefFn2.fix_left defFn2_appM exSeq) 2
                (def_let2 defFn2_appM 3 4
                  (def_let1 (DefFn2.fix_left defFn2_addM ed) 2
                    (def_let2 defFn2_appM 1 6
                      (Definable.reindex (g := ![5, 7]) def2_subM)))))).iff_of_equiv fun xs => by
              simp [Fin.snoc]; rfl)
        have h2_all : Def2 M₂ (fun k r => ∀ j : M₂, j ∈ₘ k → ((eb ⬝ₘ j) ⬝ₘ (exSeq ⬝ₘ j)) ⊆ₘ (r ⬝ₘ addM ed j)) :=
          (Definable.all h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        have h2_le : Def2 M₂ (fun _ r => opairM r epStar ∈ₘ eLe) :=
          (def_letC epStar (def_let2 defFn2_opairM 1 2 (Definable.reindex (g := ![3]) (Def1.mem_const eLe)))).iff_of_equiv fun xs => by
            simp [Fin.snoc]
        have h2 : Def2 M₂ (fun k r => r ∈ₘ G₂_set ∧ opairM r epStar ∈ₘ eLe ∧
            ∀ j : M₂, j ∈ₘ k → ((eb ⬝ₘ j) ⬝ₘ (exSeq ⬝ₘ j)) ⊆ₘ (r ⬝ₘ addM ed j)) :=
          (Def2.of_def1_right (Def1.mem_const G₂_set)).and (h2_le.and h2_all)
        exact (Def1.of_def2_right esm₀ def2_subM).imp (Def1.ex_of_def2 h2)
      have hInd : ∀ k : M₂, k ∈ₘ omegaM M₂ → k ⊆ₘ esm₀ →
          ∃ r : M₂, r ∈ₘ G₂_set ∧ opairM r epStar ∈ₘ eLe ∧
            ∀ j : M₂, j ∈ₘ k → ((eb ⬝ₘ j) ⬝ₘ (exSeq ⬝ₘ j)) ⊆ₘ (r ⬝ₘ addM ed j) :=
        omegaM_ind hPind_def
          (fun _ => ⟨epStar, (hmem_G₂ p_star).mpr hp_star_G,
            embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (ℙ.refl p_star hp_star_P),
            fun j hj => (notMem_emptyM j hj).elim⟩)
          (fun k hk ih hsk_sub => by
            have hk_sub : k ⊆ₘ esm₀ := fun z hz => hsk_sub z (mem_succOrdM.mpr (Or.inr hz))
            obtain ⟨r₁, hr₁G₂, hr₁_le, hr₁_all⟩ := ih hk_sub
            have hk_in : k ∈ₘ esm₀ := hsk_sub k (mem_succOrdM.mpr (Or.inl rfl))
            rcases (mem_embedG_iff ℙ hG k (succOrdM m₀)).mp hk_in with ⟨k₀, hk₀, rfl⟩
            obtain ⟨_, _, _, q_ext, hqG₂, hq_sub⟩ := (mem_sepM _).mp (hx_seq_C k₀ hk₀)
            rcases (mem_Gdot_iff ℙ hG r₁).mp hr₁G₂ with ⟨r₁₀, hr₁₀G, rfl⟩
            rcases (mem_Gdot_iff ℙ hG q_ext).mp hqG₂ with ⟨q₀, hq₀G, rfl⟩
            have hr₁₀P : r₁₀ ∈ₘ ℙ.P := hG.sub_P r₁₀ hr₁₀G
            have hq₀P : q₀ ∈ₘ ℙ.P := hG.sub_P q₀ hq₀G
            obtain ⟨r₂₀, hr₂₀G, hr₂_r₁, hr₂_q⟩ := hG.compat hr₁₀G hq₀G
            have hr₂₀P : r₂₀ ∈ₘ ℙ.P := hG.sub_P r₂₀ hr₂₀G
            have hr₁_p : ple ℙ r₁₀ p_star := (embedG_mem_iff ℙ hG).mp (embedG_opairM ℙ hG _ _ ▸ hr₁_le)
            have hr₂_p : ple ℙ r₂₀ p_star := ℙ.trans r₂₀ r₁₀ p_star hr₂_r₁ hr₁_p
            refine ⟨embedG ℙ hG r₂₀, (hmem_G₂ r₂₀).mpr hr₂₀G,
              embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr hr₂_p, fun j hj => ?_⟩
            have hj_in : j ∈ₘ esm₀ := hsk_sub j hj
            rcases (mem_embedG_iff ℙ hG j (succOrdM m₀)).mp hj_in with ⟨j₀, hj₀, rfl⟩
            have hj₀_om : j₀ ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm₀) j₀ hj₀
            have hdj₀_om : addM d j₀ ∈ₘ omegaM M := addM_mem_omegaM hd hj₀_om
            have hadd_j : addM ed (embedG ℙ hG j₀) = embedG ℙ hG (addM d j₀) := (embedG_addM ℙ hG hd hj₀_om).symm
            have hr₂_sl := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hr₂₀P
            have hr₁_sl := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hr₁₀P
            have hq_sl := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hq₀P
            rcases mem_succOrdM.mp hj with hjeq | hjlt
            · have hj₀_eq : j₀ = k₀ := (embedG_inj ℙ hG).mp hjeq
              subst hj₀_eq
              have hsub_q : (q₀ ⬝ₘ addM d j₀) ⊆ₘ (r₂₀ ⬝ₘ addM d j₀) :=
                ((ple_levySlicePoset_iff hκ (subM_refl _) hr₂₀P hq₀P).mp hr₂_q) _ hdj₀_om
              have hq_sub' : ((eb ⬝ₘ embedG ℙ hG j₀) ⬝ₘ (exSeq ⬝ₘ embedG ℙ hG j₀)) ⊆ₘ (embedG ℙ hG q₀ ⬝ₘ addM ed (embedG ℙ hG j₀)) := by
                rwa [embedG_appM ℙ hG hx_seq_f hj₀]
              refine subM_trans hq_sub' ?_
              rw [hadd_j, embedG_appM ℙ hG hq_sl.1 hdj₀_om, embedG_appM ℙ hG hr₂_sl.1 hdj₀_om]
              exact (embedG_subM ℙ hG).mpr hsub_q
            · have hsub_r₁ : (r₁₀ ⬝ₘ addM d j₀) ⊆ₘ (r₂₀ ⬝ₘ addM d j₀) :=
                ((ple_levySlicePoset_iff hκ (subM_refl _) hr₂₀P hr₁₀P).mp hr₂_r₁) _ hdj₀_om
              refine subM_trans (hr₁_all (embedG ℙ hG j₀) hjlt) ?_
              rw [hadd_j, embedG_appM ℙ hG hr₁_sl.1 hdj₀_om, embedG_appM ℙ hG hr₂_sl.1 hdj₀_om]
              exact (embedG_subM ℙ hG).mpr hsub_r₁)
      obtain ⟨r_ext, hr_G₂, hr_le_ext, hr_all⟩ :=
        hInd esm₀ (embedG_omegaM ℙ hG ▸ (embedG_mem_iff ℙ hG).mpr (mem_omegaM_succ hm₀)) (subM_refl esm₀)
      rcases (mem_Gdot_iff ℙ hG r_ext).mp hr_G₂ with ⟨r, hr_G, rfl⟩
      have hr_P : r ∈ₘ ℙ.P := hG.sub_P r hr_G
      have hr_pstar : ple ℙ r p_star := (embedG_mem_iff ℙ hG).mp (embedG_opairM ℙ hG _ _ ▸ hr_le_ext)
      have hr_sl := (mem_levySlicePoset_iff hκ (subM_refl _)).mp hr_P
      have hforces := hdec_forces m₀ x_seq I₀ hm₀ hx_seq_f hx_seq_ord hI₀_ps r hr_P
        (fun i hi => by
          rw [← hp_star_lt i hi]
          exact ((ple_levySlicePoset_iff hκ (subM_refl _) hr_P hp_star_P).mp hr_pstar) i (omegaM_isOrdinal.1 d hd i hi))
        (fun j hj => by
          have hj_om : j ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm₀) j hj
          have h := hr_all (embedG ℙ hG j) ((embedG_mem_iff ℙ hG).mpr hj)
          rw [embedG_appM ℙ hG hx_seq_f hj, heb_app j (x_seq ⬝ₘ j) hj_om (appM_mem hx_seq_f hj),
              ← embedG_addM ℙ hG hd hj_om, embedG_appM ℙ hG hr_sl.1 (addM_mem_omegaM hd hj_om)] at h
          exact (embedG_subM ℙ hG).mp h)
        (fun i hi _ =>
          ((ple_levySlicePoset_iff hκ (subM_refl _) hr_P hq0).mp (ℙ.trans r p_star q0 hr_pstar hp_star_le)) i hi)
      -- Apply Truth Lemma at `r ∈ G` and rewrite `imageM I₀ (x_seq ⬝ₘ ·) = ranM g₀`!
      have himg_eq : imageM I₀ (DefFn2.fix_left defFn2_appM x_seq) = ranM g₀ := extM fun a => by
        rw [mem_imageM, mem_ranM]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases mem_ranM.mp hj with ⟨k, hk⟩
          have hk_n : k ∈ₘ n₀ := (opairM_mem_prodM.mp (hidx₀_f.1 _ hk)).1
          have hj_eq : j = (idx₀ ⬝ₘ k) := (appM_eq_of_mem hidx₀_f hk).symm
          rw [hj_eq, hx_seq_agree k hk_n]
          exact ⟨k, opairM_appM_mem hg₀_f hk_n⟩
        · rintro ⟨k, hk⟩
          have hk_n : k ∈ₘ n₀ := (opairM_mem_prodM.mp (hg₀_f.1 _ hk)).1
          refine ⟨idx₀ ⬝ₘ k, mem_ranM.mpr ⟨k, opairM_appM_mem hidx₀_f hk_n⟩, ?_⟩
          rw [hx_seq_agree k hk_n]; exact appM_eq_of_mem hg₀_f hk
      rw [himg_eq] at hforces
      have hreal := (truth_lemma ℙ hG appCheckFormula
        ![⟨fdot, hfdot⟩, ⟨checkM ℙ (ranM g₀), isPName_checkM ℙ _⟩,
          ⟨checkM ℙ ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀), isPName_checkM ℙ _⟩]).mpr ⟨r, hr_G, by
            convert hforces using 1
            funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i⟩
      have hvec : (fun i : Fin 3 => mkExt ℙ hG
          (![⟨fdot, hfdot⟩, ⟨checkM ℙ (ranM g₀), isPName_checkM ℙ _⟩,
            ⟨checkM ℙ ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀), isPName_checkM ℙ _⟩] i)) =
          ![mkExt ℙ hG ⟨fdot, hfdot⟩, embedG ℙ hG (ranM g₀), embedG ℙ hG ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀)] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
      rw [hvec, realize_appCheckFormula] at hreal
      exact hreal
    have hra_eq : ra = embedG ℙ hG (ranM a₀) := extM fun x => by
      rw [hra]
      constructor
      · rintro ⟨k, hk, hkx⟩
        rcases (mem_embedG_iff ℙ hG k n₀).mp hk with ⟨k₀, hk₀, rfl⟩
        rw [ha_eq] at hkx
        have hx_eq : x = embedG ℙ hG (a₀ ⬝ₘ k₀) := by
          have h1 := appM_eq_of_mem ((embedG_isFuncM ℙ hG).mpr ha₀_f) hkx
          exact h1.symm.trans (embedG_appM ℙ hG ha₀_f hk₀)
        rw [hx_eq]; exact (embedG_mem_iff ℙ hG).mpr (mem_ranM.mpr ⟨k₀, opairM_appM_mem ha₀_f hk₀⟩)
      · intro hx
        rcases (mem_embedG_iff ℙ hG x (ranM a₀)).mp hx with ⟨x₀, hx₀, rfl⟩
        rcases mem_ranM.mp hx₀ with ⟨k₀, hk₀⟩
        have hk₀_n : k₀ ∈ₘ n₀ := (opairM_mem_prodM.mp (ha₀_f.1 _ hk₀)).1
        exact ⟨embedG ℙ hG k₀, (embedG_mem_iff ℙ hG).mpr hk₀_n,
               ha_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr hk₀)⟩
    have hrb_eq : rb = embedG ℙ hG (ranM b₀) := extM fun x => by
      rw [hrb]
      constructor
      · rintro ⟨k, hk, hkx⟩
        rcases (mem_embedG_iff ℙ hG k n₀).mp hk with ⟨k₀, hk₀, rfl⟩
        rw [hb_eq] at hkx
        have hx_eq : x = embedG ℙ hG (b₀ ⬝ₘ k₀) := by
          have h1 := appM_eq_of_mem ((embedG_isFuncM ℙ hG).mpr hb₀_f) hkx
          exact h1.symm.trans (embedG_appM ℙ hG hb₀_f hk₀)
        rw [hx_eq]; exact (embedG_mem_iff ℙ hG).mpr (mem_ranM.mpr ⟨k₀, opairM_appM_mem hb₀_f hk₀⟩)
      · intro hx
        rcases (mem_embedG_iff ℙ hG x (ranM b₀)).mp hx with ⟨x₀, hx₀, rfl⟩
        rcases mem_ranM.mp hx₀ with ⟨k₀, hk₀⟩
        have hk₀_n : k₀ ∈ₘ n₀ := (opairM_mem_prodM.mp (hb₀_f.1 _ hk₀)).1
        exact ⟨embedG ℙ hG k₀, (embedG_mem_iff ℙ hG).mpr hk₀_n,
               hb_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr hk₀)⟩
    have hca_eq : ca = embedG ℙ hG ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀) := by
      have h1 := hval_eq a₀ ha₀_f fun k hk => by
        have hC := (hab (embedG ℙ hG k) (embedG ℙ hG (idx₀ ⬝ₘ k)) (CiFn (embedG ℙ hG (idx₀ ⬝ₘ k)))
          ((embedG_mem_iff ℙ hG).mpr hk)
          (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk)))
          (hC_app _ ((embedG_mem_iff ℙ hG).mpr (appM_mem hidx₀_f hk)) ▸
            opairM_appM_mem hC_fn ((embedG_mem_iff ℙ hG).mpr (appM_mem hidx₀_f hk)))).1
        exact hC (embedG ℙ hG (a₀ ⬝ₘ k))
          (ha_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem ha₀_f hk)))
      rw [← hra_eq] at h1
      exact (appM_eq_of_mem hf_fn hca).symm.trans (appM_eq_of_mem hf_fn h1)
    have hcb_eq : cb = embedG ℙ hG ((tt_seq ⬝ₘ m₀) ⬝ₘ I₀) := by
      have h1 := hval_eq b₀ hb₀_f fun k hk => by
        have hC := (hab (embedG ℙ hG k) (embedG ℙ hG (idx₀ ⬝ₘ k)) (CiFn (embedG ℙ hG (idx₀ ⬝ₘ k)))
          ((embedG_mem_iff ℙ hG).mpr hk)
          (hidx_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hidx₀_f hk)))
          (hC_app _ ((embedG_mem_iff ℙ hG).mpr (appM_mem hidx₀_f hk)) ▸
            opairM_appM_mem hC_fn ((embedG_mem_iff ℙ hG).mpr (appM_mem hidx₀_f hk)))).2
        exact hC (embedG ℙ hG (b₀ ⬝ₘ k))
          (hb_eq ▸ (embedG_opairM ℙ hG _ _ ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hb₀_f hk)))
      rw [← hrb_eq] at h1
      exact (appM_eq_of_mem hf_fn hcb).symm.trans (appM_eq_of_mem hf_fn h1)
    exact hca_eq.trans hcb_eq.symm

end Collapse
end Erdos623
