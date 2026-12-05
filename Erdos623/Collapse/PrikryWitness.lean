/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.LevyBase

/-!
# Dense Ground-Model Koepke Witness Construction (`PrikryWitness`)

Given a countable model `M ⊨ ZFC` with measurable cardinal `κ`, normal ultrafilter `U`,
Prikry forcing `ℙ₁ := prikryPoset hκ hωκ hU`, and a condition `p₁ ∈ₘ ℙ₁.P` forcing
`koepkeGoodF φ_dec` on names `(Gdot ℙ₁, τ_κ, τ_q0, τ_P₂_P, check ωₘ, check ω₁, check (succCardFnM κ), check 2, τ_ps)`,
this module constructs the ground-model predicate `GoodReadyM` and proves:

1. `def1_goodReadyM`: `GoodReadyM` is `Def1 M` (first-order definable in `M`).
2. `prikry_denseBelow_goodReady`: for every `q ∈ₘ ℙ₁.P` with `ple ℙ₁ q p₁`, there exists
   a pure extension `q' ≤ q` satisfying `GoodReadyM q'`.

The proof runs `prikry_pure_ext_decide_all_stems` once on the combined name `(q0_head, Dec_raw)`,
verifies `IsTailCond`, `hDecM_dense`, and `hDecM_down` via `exists_generic_filter`, stabilizes
the tail via `koepke_qTail_stabilize`, executes `koepke_ground_recursion`, and restricts to
`A_inf ∩ₘ lim(A_inf)` via `lim_mem_normal`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Finite Maximum Helper for Subsets of `inaccGtM κ` -/

/-- For any finite subset `S ⊆ₘ inaccGtM κ`, every `α ∈ₘ S` is a limit ordinal, so `sUnionM S ∈ₘ κ`
and `α ⊆ₘ sUnionM S` for all `α ∈ₘ S` (in fact `sUnionM S = max S` when `S ≠ ∅ₘ`). -/
lemma sUnionM_finSub_inacc {κ S : M} (hκ : IsInfCardinalM κ) (hS : S ∈ₘ finSubM (inaccGtM κ)) :
    sUnionM S ∈ₘ κ ∧ (∀ α : M, α ∈ₘ S → α ⊆ₘ sUnionM S) ∧
      (∀ α : M, α ∈ₘ S → (∀ β : M, β ∈ₘ S → β ⊆ₘ α) → sUnionM S = α) := by
  have hS_sub : S ⊆ₘ κ := subM_trans (mem_finSubM.mp hS).1 (sepM_sub _)
  have hfin := (mem_finSubM.mp hS).2
  have hiso := ordCollapseM_fin_dom hκ.1.1 hS_sub hfin
  have hn_om : cardM S ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hfin
  have hsub_su : ∀ α : M, α ∈ₘ S → α ⊆ₘ sUnionM S := fun α hα x hx => mem_sUnionM.mpr ⟨α, hα, hx⟩
  have hmax_eq : ∀ α : M, α ∈ₘ S → (∀ β : M, β ∈ₘ S → β ⊆ₘ α) → sUnionM S = α := fun α hα hmax =>
    extM fun x => by
      rw [mem_sUnionM]
      exact ⟨fun ⟨β, hβ, hxβ⟩ => hmax β hβ x hxβ, fun hxα => ⟨α, hα, hxα⟩⟩
  refine ⟨?_, hsub_su, hmax_eq⟩
  rcases omegaM_eq_zero_or_succ hn_om with h0 | ⟨n', hn', hns⟩
  · have hS0 : S = emptyM M := eq_emptyM_iff.mpr fun x hx => by
      obtain ⟨i, hi, _⟩ := hiso.2.1.2 x hx; exact notMem_emptyM i (h0 ▸ hi)
    have hsu0 : sUnionM S = emptyM M := eq_emptyM_iff.mpr fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨w, hw, _⟩; exact notMem_emptyM w (hS0 ▸ hw)
    rw [hsu0]; exact hκ.2 _ mem_omegaM_zero
  · have hn'_lt : n' ∈ₘ cardM S := hns ▸ mem_succOrdM.mpr (Or.inl rfl)
    have htop_S : (ordCollapseM S ⬝ₘ n') ∈ₘ S := appM_mem hiso.2.1.1.1 hn'_lt
    have hmax : ∀ β : M, β ∈ₘ S → β ⊆ₘ (ordCollapseM S ⬝ₘ n') := fun β hβ => by
      obtain ⟨i, hi, rfl⟩ := hiso.2.1.2 β hβ
      rcases mem_succOrdM.mp (hns ▸ hi) with rfl | hlt
      · exact subM_refl _
      · have hord := isOrdinalM_mem hκ.1.1 (hS_sub _ htop_S)
        exact hord.1 _ ((hiso.2.2 i n' hi hn'_lt).mp hlt)
    rw [hmax_eq _ htop_S hmax]
    exact hS_sub _ htop_S

/-! ### 2. `GoodReadyM`: Ground-Model Koepke Witness Predicate -/

/-- The limit-point set `limSetM κ A := { γ ∈ₘ κ | ∀ α ∈ₘ γ, ∃ x ∈ₘ A, α ∈ₘ x ∧ x ∈ₘ γ }`. -/
noncomputable def limSetM (κ A : M) : M :=
  sepM κ (Def1.all_of_def2 (Def2.mem.swap.imp
    (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const A)).and
      ((Def3.of_def2_12 Def2.mem).and (Def3.of_def2_02 Def2.mem.swap))))))

lemma mem_limSetM {κ A γ : M} :
    γ ∈ₘ limSetM κ A ↔ γ ∈ₘ κ ∧ ∀ α : M, α ∈ₘ γ → ∃ x : M, x ∈ₘ A ∧ α ∈ₘ x ∧ x ∈ₘ γ := by
  dsimp only [limSetM]
  rw [mem_sepM]

lemma limSetM_mem_U {κ U A : M} (hκ : IsInfCardinalM κ) (hU : IsNormalUltrafilterM κ U) (hA : A ∈ₘ U) :
    limSetM κ A ∈ₘ U :=
  lim_mem_normal hκ hU hA

/-- `GoodReadyM`: a condition `q = opairM s A ∈ₘ ℙ₁.P` carries ground-model witnesses
`(A_inf, u_star, r_star, b_star, tt_seq)` such that:
1. `A ⊆ₘ A_inf ∩ₘ limSetM κ A_inf` and `A_inf ⊆ₘ inaccGtM κ` and `∀ x ∈ₘ s, ∀ α ∈ₘ A_inf, x ∈ₘ α`,
2. `u_star` is a base Levy condition on `d := cardM s` and `q ⊩ ∀ i ∈ d, q0(i) ⊆ u_star(i)`,
3. for every `j ∈ₘ ωₘ`, `γx ∈ₘ incTuplesM (succOrdM j) A_inf`, `γj ∈ₘ A_inf` with `γx(j) ∈ γj`:
   `b_star` is a Levy condition restricting to `r_star` below `γx(j)`, and
4. for every `m ∈ₘ ωₘ`, `γ ∈ₘ incTuplesM (succOrdM m) A`, letting `q_γ := opairM (s ∪ₘ ranM γ) (A \ₘ strictBoundM (ranM γ))`:
   - for all `j ∈ₘ succOrdM m`, `q_γ ⊩ (r_star(j)(γ ↾ j))` extends `q0(d + j)` (via ground-model `q_γ ⊩ ⟨d + j, c⟩ ∈ τ_q0 → c ⊆ r_star(j)(γ ↾ j)` — even simpler: `q_γ ⊩ memFormula ![checkM ⟨d + j, r_init(j)(γ ↾ j)⟩, τ_q0]`? Better: `q0(d + j) = r_init(j)(γ ↾ j)` is forced as `Forces ℙ₁ q_γ eqFormula`? Wait: we only need `Forces ℙ₁ q_γ` that `opairM (addM d j) c ∈ₘ τ_q0` for some `c ⊆ₘ (r_star ⬝ₘ j) ⬝ₘ restrictM γ j`, which is a simple 1-line `BoundedFormula`!),
   - for all `z ∈ₘ incTuplesM (doubleM (succOrdM m)) A_inf` with `gProj m z = γ` and all `I ∈ₘ powersetM (succOrdM m)`:
     `Forces ℙ₁ q_γ (decMemF φ_dec) (Fin.append ![checkM (subImgM z I), checkM (concatHeadTail d (succOrdM m) u_star (glueTail 0 m 0 b_star z)), checkM ((tt_seq ⬝ₘ m) ⬝ₘ I), τ_q0, τ_P₂_P, checkM ωₘ, checkM (addM d (succOrdM m))] τ_ps)`! -/
def extCoordSubF : L_ZFC.BoundedFormula Empty 3 :=
  -- `0=q0, 1=i, 2=c_target`: `∃ c, ⟨i, c⟩ ∈ q0 ∧ c ⊆ c_target`
  ∃' (memOpairF 0 1 3 ⊓ subF 3 2)

lemma realize_extCoordSubF (q0 i c_target : M) :
    extCoordSubF.Realize Empty.elim ![q0, i, c_target] ↔
      ∃ c : M, opairM i c ∈ₘ q0 ∧ c ⊆ₘ c_target := by
  simp only [extCoordSubF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_memOpairF_iff, realize_subF]; rfl

/-- Ground-model witness predicate `GoodReadyM` for Prikry condition `q ∈ₘ ℙ₁.P`. -/
def GoodReadyM {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
    {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    (τ_q0 τ_P₂_P : M) (τ_ps : Fin k → M) (q : M) : Prop :=
  let ℙ₁ := prikryPoset hκ hωκ hU
  let s := fstM q
  let A := sndM q
  let d := cardM s
  let d_lam := baseLam s
  q ∈ₘ ℙ₁.P ∧
  ∃ A_inf u_star r_star b_star tt_seq : M,
    A_inf ⊆ₘ inaccGtM κ ∧
    A ⊆ₘ A_inf ∧ A ⊆ₘ limSetM κ A_inf ∧
    (∀ x α : M, x ∈ₘ s → α ∈ₘ A_inf → x ∈ₘ α) ∧
    -- Base coordinates `i ∈ₘ d`:
    IsFuncM u_star d (ranM u_star) ∧
    (∀ i : M, i ∈ₘ d →
      IsLevyCond (baseCoordLam s i) (ordCollapseM s ⬝ₘ i) (u_star ⬝ₘ i) ∧
      Forces ℙ₁ q extCoordSubF ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (u_star ⬝ₘ i)]) ∧
    -- Tail coordinates `j ∈ₘ ωₘ`:
    (∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A_inf →
      restrictM ((b_star ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_star ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
      ∀ γj : M, γj ∈ₘ A_inf → (γx ⬝ₘ j) ∈ₘ γj →
        IsLevyCond (lamTail d_lam γx j) γj ((b_star ⬝ₘ j) ⬝ₘ γx)) ∧
    -- Every finite initial segment `γ ∈ₘ incTuplesM (succOrdM m) A` forces `r_star` extends `q0` AND `decMemF`!
    (∀ m γ : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) A →
      let q_γ := opairM (s ∪ₘ ranM γ) (A \ₘ strictBoundM (ranM γ))
      (∀ j : M, j ∈ₘ succOrdM m →
        IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j) ∧
        Forces ℙ₁ q_γ extCoordSubF ![τ_q0, checkM ℙ₁ (addM d j), checkM ℙ₁ ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j)]) ∧
      (∀ x_seq I : M, IsFuncM x_seq (succOrdM m) A_inf →
        (∀ j : M, j ∈ₘ succOrdM m → (x_seq ⬝ₘ j) ∈ₘ (γ ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (γ ⬝ₘ j') ∈ₘ (x_seq ⬝ₘ j)) →
        I ∈ₘ powersetM (succOrdM m) →
        ∃ u_head x_img : M,
          (∀ p : M, p ∈ₘ u_head ↔ (p ∈ₘ u_star ∧ fstM p ∈ₘ d) ∨
            ∃ j : M, j ∈ₘ succOrdM m ∧ p = opairM (addM d j) ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j))) ∧
          (∀ a : M, a ∈ₘ x_img ↔ ∃ j : M, j ∈ₘ I ∧ (x_seq ⬝ₘ j) = a) ∧
          Forces ℙ₁ q_γ (decMemF φ_dec)
            (Fin.append ![checkM ℙ₁ x_img, checkM ℙ₁ u_head, checkM ℙ₁ ((tt_seq ⬝ₘ m) ⬝ₘ I),
                          τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM d (succOrdM m))] τ_ps)))

/-- Definability of `limSetM κ`: `A ↦ limSetM κ A` is `DefFn1 M`. -/
lemma defFn1_limSetM (κ : M) : DefFn1 M (limSetM κ) := by
  have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ xs 0 ∧ xs 3 ∈ₘ xs 4 ∧ xs 4 ∈ₘ xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem)).and
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 2]) Def2.mem)))
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 → ∃ x : M, x ∈ₘ xs 0 ∧ xs 3 ∈ₘ x ∧ x ∈ₘ xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).imp
      ((Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  have h3 : Def3 M (fun A S γ => γ ∈ₘ S ↔ γ ∈ₘ κ ∧ ∀ α : M, α ∈ₘ γ → ∃ x : M, x ∈ₘ A ∧ α ∈ₘ x ∧ x ∈ₘ γ) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def1_2 (Def1.mem_const κ)).and ((Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl))
  exact (Def2.all_of_def3 h3).iff_of_equiv fun A S => by
    constructor
    · intro h; apply extM; intro γ; rw [mem_limSetM]; exact (h γ).symm
    · intro heq γ; rw [← heq]; exact mem_limSetM

/-- Definability of `ordCollapseM` on `finSubM (inaccGtM κ)` (and `baseLam`, `baseCoordLam`, `lamTail`). -/
lemma defFn1_ordCollapseM_kappa {κ : M} (hκ : IsInfCardinalM κ) :
    DefFn1 M (fun s => open Classical in if s ⊆ₘ κ then ordCollapseM s else emptyM M) :=
  defFn1_ordCollapseM_on κ hκ.1.1

lemma defFn1_baseLam {κ : M} (hκ : IsInfCardinalM κ) :
    DefFn1 M (fun s => open Classical in if s ⊆ₘ κ then baseLam s else emptyM M) := by
  let oc := fun s : M => open Classical in if s ⊆ₘ κ then ordCollapseM s else emptyM M
  have hoc : DefFn1 M oc := defFn1_ordCollapseM_kappa hκ
  have h0 : Def2 M (fun s y => s ⊆ₘ κ ∧ cardM s = emptyM M ∧ y = succCardM (omegaM M)) :=
    (Def2.of_def1_left (Def1.of_def2_right κ def2_subM)).and
      ((Def2.of_def1_left (Def1.comp_fn defFn1_cardM (Def1.eq_const (emptyM M)))).and
        (Def2.of_def1_right (Def1.eq_const (succCardM (omegaM M)))))
  have hpos : Def2 M (fun s y => s ⊆ₘ κ ∧ cardM s ≠ emptyM M ∧ succCardM (oc s ⬝ₘ predOrdM (cardM s)) = y) :=
    (Def2.of_def1_left (Def1.of_def2_right κ def2_subM)).and
      ((Def2.of_def1_left (Def1.comp_fn defFn1_cardM (Def1.eq_const (emptyM M))).not).and
        ((def_let1 hoc 0
          (def_let1 (DefFn1.comp defFn1_cardM defFn1_predOrdM) 0
            (def_let2 defFn2_appM 2 3
              (def_let1 defFn1_succCardM 4 (Definable.reindex (g := ![5, 1]) Def2.eq))))).iff_of_equiv fun xs => by
          simp [Fin.snoc]))
  have hout : Def2 M (fun s y => ¬ s ⊆ₘ κ ∧ y = emptyM M) :=
    (Def2.of_def1_left (Def1.of_def2_right κ def2_subM).not).and (Def2.of_def1_right (Def1.eq_const (emptyM M)))
  exact (h0.or (hpos.or hout)).iff_of_equiv fun s y => by
    by_cases hsk : s ⊆ₘ κ
    · dsimp only [baseLam, oc]; simp only [hsk, ↓reduceIte]
      by_cases hc : cardM s = emptyM M <;> simp [hc, eq_comm]
    · simp [hsk, eq_comm]

lemma defFn2_baseCoordLam {κ : M} (hκ : IsInfCardinalM κ) :
    DefFn2 M (fun s i => open Classical in if s ⊆ₘ κ then baseCoordLam s i else emptyM M) := by
  let oc := fun s : M => open Classical in if s ⊆ₘ κ then ordCollapseM s else emptyM M
  have hoc : DefFn1 M oc := defFn1_ordCollapseM_kappa hκ
  have h0 : Def3 M (fun s i y => s ⊆ₘ κ ∧ i = emptyM M ∧ y = succCardM (omegaM M)) :=
    (Def3.of_def1_0 (Def1.of_def2_right κ def2_subM)).and
      ((Def3.of_def1_1 (Def1.eq_const (emptyM M))).and (Def3.of_def1_2 (Def1.eq_const (succCardM (omegaM M)))))
  have hpos : Def3 M (fun s i y => s ⊆ₘ κ ∧ i ≠ emptyM M ∧ succCardM (oc s ⬝ₘ predOrdM i) = y) :=
    (Def3.of_def1_0 (Def1.of_def2_right κ def2_subM)).and
      ((Def3.of_def1_1 (Def1.eq_const (emptyM M)).not).and
        ((def_let1 hoc 0
          (def_let1 defFn1_predOrdM 1
            (def_let2 defFn2_appM 3 4
              (def_let1 defFn1_succCardM 5 (Definable.reindex (g := ![6, 2]) Def2.eq))))).iff_of_equiv fun xs => by
          simp [Fin.snoc]; rfl))
  have hout : Def3 M (fun s _ y => ¬ s ⊆ₘ κ ∧ y = emptyM M) :=
    (Def3.of_def1_0 (Def1.of_def2_right κ def2_subM).not).and (Def3.of_def1_2 (Def1.eq_const (emptyM M)))
  exact (h0.or (hpos.or hout)).iff_of_equiv fun s i y => by
    by_cases hsk : s ⊆ₘ κ
    · dsimp only [baseCoordLam, oc]; simp only [hsk, ↓reduceIte]
      by_cases hi : i = emptyM M <;> simp [hi, eq_comm]
    · simp [hsk, eq_comm]

lemma defFn3_lamTail : Definable M (fun xs : Fin 4 → M => lamTail (xs 0) (xs 1) (xs 2) = xs 3) := by
  have h0 : Definable M (fun xs : Fin 4 → M => xs 2 = emptyM M ∧ xs 0 = xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const (emptyM M)))).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) Def2.eq))
  have hpos : Definable M (fun xs : Fin 4 → M => xs 2 ≠ emptyM M ∧ succCardM (xs 1 ⬝ₘ predOrdM (xs 2)) = xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const (emptyM M)).not)).and
      ((def_let1 defFn1_predOrdM 2
        (def_let2 defFn2_appM 1 4
          (def_let1 defFn1_succCardM 5 (Definable.reindex (g := ![6, 3]) Def2.eq)))).iff_of_equiv fun xs => by
        simp [Fin.snoc]; rfl)
  exact (h0.or hpos).iff_of_equiv fun xs => by
    dsimp only [lamTail]
    by_cases h : xs 2 = emptyM M
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, false_and, true_and, false_or]

omit hM in
private lemma def_fix_tail {n : ℕ} : ∀ (m : ℕ) (P : (Fin (n + m) → M) → Prop), Definable M P →
    ∀ (cs : Fin m → M), Definable M (fun ys : Fin n → M => P (Fin.append ys cs))
  | 0, P, hP, cs =>
    hP.iff_of_equiv fun ys => by
      have heq : Fin.append ys cs = ys := by funext i; exact Fin.append_left ys cs i
      rw [heq]
  | m + 1, P, hP, cs => by
    let P' : (Fin (n + m) → M) → Prop := fun ws => P (Fin.snoc ws (cs (Fin.last m)))
    have hP' : Definable M P' := Definable.fix_last (cs (Fin.last m)) hP
    have hres := def_fix_tail m P' hP' (fun i : Fin m => cs i.castSucc)
    refine hres.iff_of_equiv fun ys => ?_
    have heq : Fin.snoc (Fin.append ys (fun i : Fin m => cs i.castSucc)) (cs (Fin.last m)) = Fin.append ys cs := by
      funext i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        have h1 : (Fin.last (n + m) : Fin (n + (m + 1))) = Fin.natAdd n (Fin.last m) := Fin.ext rfl
        change cs (Fin.last m) = Fin.append ys cs (Fin.last (n + m))
        rw [h1, Fin.append_right]
      | cast j =>
        rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · have h1 : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
          rw [h1, Fin.append_left, Fin.append_left]
        · have h1 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := Fin.ext rfl
          rw [h1, Fin.append_right, Fin.append_right]
    dsimp only [P']; rw [heq]

private lemma def_forces_extCoordSub (ℙ₁ : ForcingPoset M) (τ_q0 : M) :
    Def3 M (fun q i c => Forces ℙ₁ q extCoordSubF ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ c]) := by
  have h0 := definable_forces ℙ₁ extCoordSubF
  have h4 : Definable M (fun ys : Fin 6 → M =>
      Forces ℙ₁ (ys 0) extCoordSubF ![ys 3, ys 4, ys 5]) :=
    Definable.iff_of_equiv (fun ys => by
      have hvec : (fun i : Fin 3 => ys ((![0, 3, 4, 5] : Fin 4 → Fin 6) i.succ)) = ![ys 3, ys 4, ys 5] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
      simp only [Function.comp_apply, Matrix.cons_val_zero, hvec])
      (Definable.reindex (g := (![0, 3, 4, 5] : Fin 4 → Fin 6)) h0)
  exact (def_letC τ_q0 (def_let1 (defFn1_checkM ℙ₁) 1 (def_let1 (defFn1_checkM ℙ₁) 2 h4))).iff_of_equiv fun xs => by
    simp [Fin.snoc]; rfl

lemma def_forces_decMem (ℙ₁ : ForcingPoset M) {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    (τ_q0 τ_P₂_P : M) (τ_ps : Fin k → M) :
    Definable M (fun xs : Fin 5 → M =>
      Forces ℙ₁ (xs 0) (decMemF φ_dec)
        (Fin.append ![checkM ℙ₁ (xs 1), checkM ℙ₁ (xs 2), checkM ℙ₁ (xs 3),
                      τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (xs 4)] τ_ps)) := by
  have h0 := definable_forces ℙ₁ (decMemF φ_dec)
  have h0' : Definable M (fun zs : Fin (8 + k) → M =>
      Forces ℙ₁ (zs 0) (decMemF φ_dec) (fun i : Fin (7 + k) => zs (Fin.cast (by omega) i.succ))) := by
    let e : Fin ((7 + k) + 1) → Fin (8 + k) := Fin.cast (by omega)
    have hre := Definable.reindex (g := e) h0
    exact hre.iff_of_equiv fun zs => by
      have he0 : e 0 = 0 := Fin.ext rfl
      simp only [Function.comp_apply, he0]; rfl
  have h8 : Definable M (fun ys : Fin 8 → M =>
      Forces ℙ₁ (ys 0) (decMemF φ_dec)
        (Fin.append ![ys 1, ys 2, ys 3, ys 4, ys 5, ys 6, ys 7] τ_ps)) := by
    refine (def_fix_tail k _ h0' τ_ps).iff_of_equiv fun ys => ?_
    have hvec : (fun i : Fin (7 + k) => Fin.append ys τ_ps (Fin.cast (by omega) i.succ)) =
        Fin.append ![ys 1, ys 2, ys 3, ys 4, ys 5, ys 6, ys 7] τ_ps := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · have h1 : Fin.cast (by omega) (Fin.castAdd k a).succ = Fin.castAdd k a.succ := Fin.ext rfl
        rw [h1, Fin.append_left, Fin.append_left]
        refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))) a
      · have h1 : Fin.cast (by omega) (Fin.natAdd 7 b).succ = Fin.natAdd 8 b := Fin.ext (by dsimp; omega)
        rw [h1, Fin.append_right, Fin.append_right]
    have hz0 : Fin.append ys τ_ps (0 : Fin (8 + k)) = ys 0 := Fin.append_left ys τ_ps (0 : Fin 8)
    rw [hz0, hvec]
  exact (def_let1 (defFn1_checkM ℙ₁) 1
    (def_let1 (defFn1_checkM ℙ₁) 2
      (def_let1 (defFn1_checkM ℙ₁) 3
        (def_letC τ_q0
          (def_letC τ_P₂_P
            (def_letC (checkM ℙ₁ (omegaM M))
              (def_let1 (defFn1_checkM ℙ₁) 4
                (Definable.reindex (g := (![0, 5, 6, 7, 8, 9, 10, 11] : Fin 8 → Fin 12)) h8)))))))).iff_of_equiv fun xs => by
    simp [Fin.snoc]; rfl

/-- `GoodReadyM` is first-order definable (`Def1 M`) inside `M`! -/
theorem def1_goodReadyM {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) {k : ℕ} (φ_dec : L_ZFC.Formula (Fin (k + 3)))
    (τ_q0 τ_P₂_P : M) (τ_ps : Fin k → M) :
    Def1 M (GoodReadyM hκ hωκ hU φ_dec τ_q0 τ_P₂_P τ_ps) := by
  let ℙ₁ := prikryPoset hκ hωκ hU
  let oc := fun s : M => open Classical in if s ⊆ₘ κ then ordCollapseM s else emptyM M
  let blam := fun s : M => open Classical in if s ⊆ₘ κ then baseLam s else emptyM M
  let bclam := fun s i : M => open Classical in if s ⊆ₘ κ then baseCoordLam s i else emptyM M
  have hoc : DefFn1 M oc := defFn1_ordCollapseM_kappa hκ
  have hblam : DefFn1 M blam := defFn1_baseLam hκ
  have hbclam : DefFn2 M bclam := defFn2_baseCoordLam hκ
  have hfor_ext := def_forces_extCoordSub ℙ₁ τ_q0
  have hfor_dec := def_forces_decMem ℙ₁ φ_dec τ_q0 τ_P₂_P τ_ps
  -- Introduce `s, A, d, d_lam` once into a 10-variable predicate `P10(q, A_inf, u_star, r_star, b_star, tt_seq, s, A, d, d_lam)`!
  -- `0=q, 1=A_inf, 2=u_star, 3=r_star, 4=b_star, 5=tt_seq, 6=s, 7=A, 8=d, 9=d_lam`
  have hp1 : Definable M (fun xs : Fin 10 → M =>
      xs 1 ⊆ₘ inaccGtM κ ∧ xs 7 ⊆ₘ xs 1 ∧ xs 7 ⊆ₘ limSetM κ (xs 1) ∧
      ∀ x α : M, x ∈ₘ xs 6 → α ∈ₘ xs 1 → x ∈ₘ α) := by
    have h1 : Definable M (fun xs : Fin 10 → M => xs 1 ⊆ₘ inaccGtM κ) :=
      Definable.iff_of_equiv (fun xs : Fin 10 → M => by simp)
        (Definable.reindex (g := ![1]) (Def1.of_def2_right (inaccGtM κ) def2_subM))
    have h2 : Definable M (fun xs : Fin 10 → M => xs 7 ⊆ₘ xs 1) :=
      Definable.iff_of_equiv (fun xs : Fin 10 → M => by simp)
        (Definable.reindex (g := ![7, 1]) def2_subM)
    have h3 := (def_let1 (defFn1_limSetM κ) 1
      (Definable.reindex (g := ![7, 10]) def2_subM)).iff_of_equiv fun xs : Fin 10 → M => by
        simp [Fin.snoc]; rfl
    have h4 : Definable M (fun xs : Fin 10 → M => ∀ x α : M, x ∈ₘ xs 6 → α ∈ₘ xs 1 → x ∈ₘ α) := by
      have h12 : Definable M (fun ys : Fin 12 → M => (ys 10 ∈ₘ ys 6 ∧ ys 11 ∈ₘ ys 1) → ys 10 ∈ₘ ys 11) :=
        ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![10, 6]) Def2.mem)).and
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![11, 1]) Def2.mem))).imp
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![10, 11]) Def2.mem))
      exact (Definable.all (Definable.all h12)).iff_of_equiv fun xs => by
        simp only [Fin.snoc]; exact ⟨fun h x α h1 h2 => h x α ⟨h1, h2⟩, fun h x α ⟨h1, h2⟩ => h x α h1 h2⟩
    exact h1.and (h2.and (h3.and h4))
  have hp2 : Definable M (fun xs : Fin 10 → M =>
      IsFuncM (xs 2) (xs 8) (ranM (xs 2)) ∧
      ∀ i : M, i ∈ₘ xs 8 →
        IsLevyCond (bclam (xs 6) i) (oc (xs 6) ⬝ₘ i) (xs 2 ⬝ₘ i) ∧
        Forces ℙ₁ (xs 0) extCoordSubF ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (xs 2 ⬝ₘ i)]) := by
    have hfn_u : Definable M (fun xs : Fin 10 → M => IsFuncM (xs 2) (xs 8) (ranM (xs 2))) :=
      (def_let1 defFn1_ranM 2 (Definable.reindex (g := ![2, 8, 10]) def3_isFuncM)).iff_of_equiv fun xs => by
        simp [Fin.snoc]; rfl
    have h11 : Definable M (fun ys : Fin 11 → M =>
        ys 10 ∈ₘ ys 8 →
        IsLevyCond (bclam (ys 6) (ys 10)) (oc (ys 6) ⬝ₘ ys 10) (ys 2 ⬝ₘ ys 10) ∧
        Forces ℙ₁ (ys 0) extCoordSubF ![τ_q0, checkM ℙ₁ (ys 10), checkM ℙ₁ (ys 2 ⬝ₘ ys 10)]) :=
      (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![10, 8]) Def2.mem)).imp
        ((def_let2 hbclam 6 10
          (def_let1 hoc 6
            (def_let2 defFn2_appM 12 10
              (def_let2 defFn2_appM 2 10
                ((Definable.reindex (g := ![11, 13, 14]) def3_isLevyCond).and
                  (Definable.reindex (g := ![0, 10, 14]) hfor_ext)))))).iff_of_equiv fun ys => by
          simp [Fin.snoc]; rfl)
    exact hfn_u.and ((Definable.all h11).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  have hp3 : Definable M (fun xs : Fin 10 → M =>
      ∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) (xs 1) →
        restrictM ((xs 4 ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail (xs 9) γx j) = ((xs 3 ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ∀ γj : M, γj ∈ₘ xs 1 → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail (xs 9) γx j) γj ((xs 4 ⬝ₘ j) ⬝ₘ γx)) := by
    -- `10=j, 11=γx`
    have h12_1 : Definable M (fun ys : Fin 12 → M =>
        restrictM ((ys 4 ⬝ₘ ys 10) ⬝ₘ ys 11) ((ys 11 ⬝ₘ ys 10) ×ₘ lamTail (ys 9) (ys 11) (ys 10)) =
        ((ys 3 ⬝ₘ ys 10) ⬝ₘ restrictM (ys 11) (ys 10))) :=
      (def_let2 defFn2_appM 4 10
        (def_let2 defFn2_appM 12 11
          (def_let2 defFn2_appM 11 10
            (Definable.ex ((Definable.reindex (g := ![9, 11, 10, 15]) defFn3_lamTail).and
              (def_let2 defFn2_prodM 14 15
                (def_let2 defFn2_restrictM 13 16
                  (def_let2 defFn2_appM 3 10
                    (def_let2 defFn2_restrictM 11 10
                      (def_let2 defFn2_appM 18 19
                        (Definable.reindex (g := ![17, 20]) Def2.eq))))))))))).iff_of_equiv fun ys => by
        simp [Fin.snoc]; rfl
    have h12_2 : Definable M (fun ys : Fin 12 → M =>
        ∀ γj : M, γj ∈ₘ ys 1 → (ys 11 ⬝ₘ ys 10) ∈ₘ γj →
          IsLevyCond (lamTail (ys 9) (ys 11) (ys 10)) γj ((ys 4 ⬝ₘ ys 10) ⬝ₘ ys 11)) := by
      have h13 : Definable M (fun zs : Fin 13 → M =>
          (zs 12 ∈ₘ zs 1 ∧ (zs 11 ⬝ₘ zs 10) ∈ₘ zs 12) →
          IsLevyCond (lamTail (zs 9) (zs 11) (zs 10)) (zs 12) ((zs 4 ⬝ₘ zs 10) ⬝ₘ zs 11)) :=
        ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![12, 1]) Def2.mem)).and
          ((def_let2 defFn2_appM 11 10 (Definable.reindex (g := ![13, 12]) Def2.mem)).iff_of_equiv fun zs => by simp [Fin.snoc]; rfl)).imp
          ((def_let2 defFn2_appM 4 10
            (def_let2 defFn2_appM 13 11
              (Definable.ex ((Definable.reindex (g := ![9, 11, 10, 15]) defFn3_lamTail).and
                (Definable.reindex (g := ![15, 12, 14]) def3_isLevyCond))))).iff_of_equiv fun zs => by
            simp [Fin.snoc]; rfl)
      exact (Definable.all h13).iff_of_equiv fun ys => by
        simp only [Fin.snoc]; exact ⟨fun h γj h1 h2 => h γj ⟨h1, h2⟩, fun h γj ⟨h1, h2⟩ => h γj h1 h2⟩
    have h12 : Definable M (fun ys : Fin 12 → M =>
        (ys 10 ∈ₘ omegaM M ∧ ys 11 ∈ₘ incTuplesM (succOrdM (ys 10)) (ys 1)) →
        (restrictM ((ys 4 ⬝ₘ ys 10) ⬝ₘ ys 11) ((ys 11 ⬝ₘ ys 10) ×ₘ lamTail (ys 9) (ys 11) (ys 10)) =
          ((ys 3 ⬝ₘ ys 10) ⬝ₘ restrictM (ys 11) (ys 10)) ∧
         ∀ γj : M, γj ∈ₘ ys 1 → (ys 11 ⬝ₘ ys 10) ∈ₘ γj →
          IsLevyCond (lamTail (ys 9) (ys 11) (ys 10)) γj ((ys 4 ⬝ₘ ys 10) ⬝ₘ ys 11))) :=
      ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![10]) (Def1.mem_const (omegaM M)))).and
        ((def_let1 defFn1_succOrdM 10
          (def_let2 defFn2_incTuplesM 12 1 (Definable.reindex (g := ![11, 13]) Def2.mem))).iff_of_equiv fun ys => by
          simp [Fin.snoc]; rfl)).imp (h12_1.and h12_2)
    exact (Definable.all (Definable.all h12)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]; exact ⟨fun h j γx h1 h2 => h j γx ⟨h1, h2⟩, fun h j γx ⟨h1, h2⟩ => h j γx h1 h2⟩
  -- For clause 4, separate the inner `(m, γ, sm, q_γ)` predicate (`ws : Fin 14 → M`, where `10=m, 11=γ, 12=sm, 13=q_γ`)!
  have hp4_a : Definable M (fun ws : Fin 14 → M =>
      ∀ j : M, j ∈ₘ ws 12 →
        IsLevyCond (lamTail (ws 9) (ws 11) j) (ws 11 ⬝ₘ j) ((ws 3 ⬝ₘ j) ⬝ₘ restrictM (ws 11) j) ∧
        Forces ℙ₁ (ws 13) extCoordSubF ![τ_q0, checkM ℙ₁ (addM (ws 8) j), checkM ℙ₁ ((ws 3 ⬝ₘ j) ⬝ₘ restrictM (ws 11) j)]) := by
    have h15 : Definable M (fun zs : Fin 15 → M =>
        zs 14 ∈ₘ zs 12 →
        IsLevyCond (lamTail (zs 9) (zs 11) (zs 14)) (zs 11 ⬝ₘ zs 14) ((zs 3 ⬝ₘ zs 14) ⬝ₘ restrictM (zs 11) (zs 14)) ∧
        Forces ℙ₁ (zs 13) extCoordSubF ![τ_q0, checkM ℙ₁ (addM (zs 8) (zs 14)), checkM ℙ₁ ((zs 3 ⬝ₘ zs 14) ⬝ₘ restrictM (zs 11) (zs 14))]) :=
      (Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![14, 12]) Def2.mem)).imp
        ((def_let2 defFn2_appM 11 14
          (def_let2 defFn2_appM 3 14
            (def_let2 defFn2_restrictM 11 14
              (def_let2 defFn2_appM 16 17
                (def_let2 defFn2_addM 8 14
                  ((Definable.ex ((Definable.reindex (g := ![9, 11, 14, 20]) defFn3_lamTail).and
                    (Definable.reindex (g := ![20, 15, 18]) def3_isLevyCond))).and
                    (Definable.reindex (g := ![13, 19, 18]) hfor_ext))))))).iff_of_equiv fun zs => by
          simp [Fin.snoc]; rfl)
    exact (Definable.all h15).iff_of_equiv fun ws => by simp only [Fin.snoc]; rfl
  have hp4_b : Definable M (fun ws : Fin 14 → M =>
      ∀ x_seq I : M, IsFuncM x_seq (ws 12) (ws 1) →
        (∀ j : M, j ∈ₘ ws 12 → (x_seq ⬝ₘ j) ∈ₘ (ws 11 ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (ws 11 ⬝ₘ j') ∈ₘ (x_seq ⬝ₘ j)) →
        I ∈ₘ powersetM (ws 12) →
        ∃ u_head x_img : M,
          (∀ p : M, p ∈ₘ u_head ↔ (p ∈ₘ ws 2 ∧ fstM p ∈ₘ ws 8) ∨
            ∃ j : M, j ∈ₘ ws 12 ∧ p = opairM (addM (ws 8) j)
              ((ws 4 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (ws 11) j) (x_seq ⬝ₘ j))) ∧
          (∀ a : M, a ∈ₘ x_img ↔ ∃ j : M, j ∈ₘ I ∧ (x_seq ⬝ₘ j) = a) ∧
          Forces ℙ₁ (ws 13) (decMemF φ_dec)
            (Fin.append ![checkM ℙ₁ x_img, checkM ℙ₁ u_head, checkM ℙ₁ ((ws 5 ⬝ₘ ws 10) ⬝ₘ I),
                          τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM (ws 8) (ws 12))] τ_ps)) := by
    -- `14=x_seq, 15=I, 16=u_head, 17=x_img`
    have h18_uh : Definable M (fun us : Fin 18 → M =>
        ∀ p : M, p ∈ₘ us 16 ↔ (p ∈ₘ us 2 ∧ fstM p ∈ₘ us 8) ∨
          ∃ j : M, j ∈ₘ us 12 ∧ p = opairM (addM (us 8) j)
            ((us 4 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (us 11) j) (us 14 ⬝ₘ j))) := by
      -- Build `ts : Fin 19 → M` (`18=p`) via `Def2` on `(u_star, d, sm, b_star, γ, x_seq, p, j)` (only 8 vars — super fast!)
      have h8_j : Definable M (fun as : Fin 8 → M =>
          -- `0=d, 1=sm, 2=b_star, 3=γ, 4=x_seq, 5=p, 6=j, 7=unused?` Actually `Fin 7 → M`: `0=d,1=sm,2=b_star,3=γ,4=x_seq,5=p,6=j`!
          as 6 ∈ₘ as 1 ∧ as 5 = opairM (addM (as 0) (as 6))
            ((as 2 ⬝ₘ as 6) ⬝ₘ snocSeqM (as 6) (restrictM (as 3) (as 6)) (as 4 ⬝ₘ as 6))) :=
        (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![6, 1]) Def2.mem)).and
          ((def_let2 defFn2_addM 0 6
            (def_let2 defFn2_appM 2 6
              (def_let2 defFn2_restrictM 3 6
                (def_let2 defFn2_appM 4 6
                  (def_let2 defFn2_opairM 6 11
                    (def_let2 defFn2_insertM 12 10
                      (def_let2 defFn2_appM 9 13
                        (def_let2 defFn2_opairM 8 14
                          (Definable.reindex (g := ![5, 15]) Def2.eq))))))))).iff_of_equiv fun as => by
            simp [Fin.snoc, snocSeqM]; rfl)
      have h7_ex : Definable M (fun as : Fin 7 → M =>
          ∃ j : M, j ∈ₘ as 1 ∧ as 5 = opairM (addM (as 0) j)
            ((as 2 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (as 3) j) (as 4 ⬝ₘ j))) := by
        have h7' := Definable.ex (Definable.reindex (g := (![0, 1, 2, 3, 4, 5, 7, 6] : Fin 8 → Fin 8)) h8_j)
        exact h7'.iff_of_equiv fun as => by simp [Fin.snoc]; rfl
      have h19 : Definable M (fun ts : Fin 19 → M =>
          ts 18 ∈ₘ ts 16 ↔ (ts 18 ∈ₘ ts 2 ∧ fstM (ts 18) ∈ₘ ts 8) ∨
            ∃ j : M, j ∈ₘ ts 12 ∧ ts 18 = opairM (addM (ts 8) j)
              ((ts 4 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (ts 11) j) (ts 14 ⬝ₘ j))) :=
        (Definable.iff_of_equiv (fun ts => by simp) (Definable.reindex (g := ![18, 16]) Def2.mem)).iff
          (((Definable.iff_of_equiv (fun ts => by simp) (Definable.reindex (g := ![18, 2]) Def2.mem)).and
            ((def_let1 defFn1_fstM 18 (Definable.reindex (g := ![19, 8]) Def2.mem)).iff_of_equiv fun ts => by simp [Fin.snoc]; rfl)).or
            (Definable.iff_of_equiv (fun ts => by simp) (Definable.reindex (g := ![8, 12, 4, 11, 14, 18, 0]) h7_ex)))
      exact (Definable.all h19).iff_of_equiv fun us => by simp only [Fin.snoc]; rfl
    have h18_xi : Definable M (fun us : Fin 18 → M =>
        ∀ a : M, a ∈ₘ us 17 ↔ ∃ j : M, j ∈ₘ us 15 ∧ (us 14 ⬝ₘ j) = a) := by
      -- Only 3 variables `(x_seq, I, x_img)`!
      have h3 : Definable M (fun as : Fin 3 → M =>
          ∀ a : M, a ∈ₘ as 2 ↔ ∃ j : M, j ∈ₘ as 1 ∧ (as 0 ⬝ₘ j) = a) := by
        have h5 : Definable M (fun bs : Fin 5 → M => bs 4 ∈ₘ bs 1 ∧ (bs 0 ⬝ₘ bs 4) = bs 3) :=
          (Definable.iff_of_equiv (fun bs => by simp) (Definable.reindex (g := ![4, 1]) Def2.mem)).and
            (Definable.iff_of_equiv (fun bs => by simp) (Definable.reindex (g := ![0, 4, 3]) defFn2_appM))
        have h4 : Definable M (fun bs : Fin 4 → M => bs 3 ∈ₘ bs 2 ↔ ∃ j : M, j ∈ₘ bs 1 ∧ (bs 0 ⬝ₘ j) = bs 3) :=
          (Definable.iff_of_equiv (fun bs => by simp) (Definable.reindex (g := ![3, 2]) Def2.mem)).iff
            ((Definable.ex h5).iff_of_equiv fun bs => by simp only [Fin.snoc]; rfl)
        exact (Definable.all h4).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
      exact Definable.iff_of_equiv (fun us => by simp) (Definable.reindex (g := ![14, 15, 17]) h3)
    have h18_for : Definable M (fun us : Fin 18 → M =>
        Forces ℙ₁ (us 13) (decMemF φ_dec)
          (Fin.append ![checkM ℙ₁ (us 17), checkM ℙ₁ (us 16), checkM ℙ₁ ((us 5 ⬝ₘ us 10) ⬝ₘ us 15),
                        τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM (us 8) (us 12))] τ_ps)) := by
      -- Only 8 variables `(q_γ, x_img, u_head, tt_seq, m, I, d, sm)`!
      have h8 : Definable M (fun as : Fin 8 → M =>
          Forces ℙ₁ (as 0) (decMemF φ_dec)
            (Fin.append ![checkM ℙ₁ (as 1), checkM ℙ₁ (as 2), checkM ℙ₁ ((as 3 ⬝ₘ as 4) ⬝ₘ as 5),
                          τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM (as 6) (as 7))] τ_ps)) :=
        (def_let2 defFn2_appM 3 4
          (def_let2 defFn2_appM 8 5
            (def_let2 defFn2_addM 6 7
              (Definable.reindex (g := ![0, 1, 2, 9, 10]) hfor_dec)))).iff_of_equiv fun as => by
          simp [Fin.snoc]; rfl
      exact Definable.iff_of_equiv (fun us => by simp) (Definable.reindex (g := ![13, 17, 16, 5, 10, 15, 8, 12]) h8)
    have h16_ord : Definable M (fun zs : Fin 16 → M =>
        ∀ j : M, j ∈ₘ zs 12 → (zs 14 ⬝ₘ j) ∈ₘ (zs 11 ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (zs 11 ⬝ₘ j') ∈ₘ (zs 14 ⬝ₘ j)) := by
      -- Only 3 variables `(sm, γ, x_seq)`!
      have h3 : Definable M (fun as : Fin 3 → M =>
          ∀ j : M, j ∈ₘ as 0 → (as 2 ⬝ₘ j) ∈ₘ (as 1 ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (as 1 ⬝ₘ j') ∈ₘ (as 2 ⬝ₘ j)) := by
        have h5 : Definable M (fun bs : Fin 5 → M => bs 4 ∈ₘ bs 3 → (bs 1 ⬝ₘ bs 4) ∈ₘ (bs 2 ⬝ₘ bs 3)) :=
          (Definable.iff_of_equiv (fun bs => by simp) (Definable.reindex (g := ![4, 3]) Def2.mem)).imp
            ((def_let2 defFn2_appM 1 4 (def_let2 defFn2_appM 2 3
              (Definable.reindex (g := ![5, 6]) Def2.mem))).iff_of_equiv fun bs => by simp [Fin.snoc]; rfl)
        have h4 : Definable M (fun bs : Fin 4 → M =>
            bs 3 ∈ₘ bs 0 → (bs 2 ⬝ₘ bs 3) ∈ₘ (bs 1 ⬝ₘ bs 3) ∧ ∀ j' : M, j' ∈ₘ bs 3 → (bs 1 ⬝ₘ j') ∈ₘ (bs 2 ⬝ₘ bs 3)) :=
          (Definable.iff_of_equiv (fun bs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
            (((def_let2 defFn2_appM 2 3 (def_let2 defFn2_appM 1 3
              (Definable.reindex (g := ![4, 5]) Def2.mem))).iff_of_equiv fun bs => by simp [Fin.snoc]; rfl).and
              ((Definable.all h5).iff_of_equiv fun bs => by simp only [Fin.snoc]; rfl))
        exact (Definable.all h4).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
      exact Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![12, 11, 14]) h3)
    have h16 : Definable M (fun zs : Fin 16 → M =>
        (IsFuncM (zs 14) (zs 12) (zs 1) ∧
          (∀ j : M, j ∈ₘ zs 12 → (zs 14 ⬝ₘ j) ∈ₘ (zs 11 ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (zs 11 ⬝ₘ j') ∈ₘ (zs 14 ⬝ₘ j)) ∧
          zs 15 ∈ₘ powersetM (zs 12)) →
        ∃ u_head x_img : M,
          (∀ p : M, p ∈ₘ u_head ↔ (p ∈ₘ zs 2 ∧ fstM p ∈ₘ zs 8) ∨
            ∃ j : M, j ∈ₘ zs 12 ∧ p = opairM (addM (zs 8) j)
              ((zs 4 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (zs 11) j) (zs 14 ⬝ₘ j))) ∧
          (∀ a : M, a ∈ₘ x_img ↔ ∃ j : M, j ∈ₘ zs 15 ∧ (zs 14 ⬝ₘ j) = a) ∧
          Forces ℙ₁ (zs 13) (decMemF φ_dec)
            (Fin.append ![checkM ℙ₁ x_img, checkM ℙ₁ u_head, checkM ℙ₁ ((zs 5 ⬝ₘ zs 10) ⬝ₘ zs 15),
                          τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM (zs 8) (zs 12))] τ_ps)) :=
      ((Definable.iff_of_equiv (fun zs => by simp) (Definable.reindex (g := ![14, 12, 1]) def3_isFuncM)).and
        (h16_ord.and ((def_let1 defFn1_powersetM 12 (Definable.reindex (g := ![15, 16]) Def2.mem)).iff_of_equiv fun zs => by
          simp [Fin.snoc]; rfl))).imp
        ((Definable.ex (Definable.ex (h18_uh.and (h18_xi.and h18_for)))).iff_of_equiv fun zs => by
          simp only [Fin.snoc]; rfl)
    exact (Definable.all (Definable.all h16)).iff_of_equiv fun ws => by
      simp only [Fin.snoc]
      exact ⟨fun h x I h1 h2 h3 => h x I ⟨h1, h2, h3⟩, fun h x I ⟨h1, h2, h3⟩ => h x I h1 h2 h3⟩
  -- Assemble `hp4` on `xs : Fin 10 → M` by quantifying `10=m, 11=γ` and binding `12=succOrdM m, 13=q_γ`!
  have hqγ_def : Definable M (fun as : Fin 4 → M =>
      opairM (as 0 ∪ₘ ranM (as 2)) (as 1 \ₘ strictBoundM (ranM (as 2))) = as 3) :=
    (def_let1 defFn1_ranM 2
      (def_let2 defFn2_unionM 0 4
        (def_let1 defFn1_strictBoundM 4
          (def_let2 defFn2_sdiffM 1 6
            (def_let2 defFn2_opairM 5 7 (Definable.reindex (g := ![8, 3]) Def2.eq)))))).iff_of_equiv fun as => by
      simp [Fin.snoc]; rfl
  have hp4 : Definable M (fun xs : Fin 10 → M =>
      ∀ m γ : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) (xs 7) →
        let q_γ := opairM (xs 6 ∪ₘ ranM γ) (xs 7 \ₘ strictBoundM (ranM γ))
        (∀ j : M, j ∈ₘ succOrdM m →
          IsLevyCond (lamTail (xs 9) γ j) (γ ⬝ₘ j) ((xs 3 ⬝ₘ j) ⬝ₘ restrictM γ j) ∧
          Forces ℙ₁ q_γ extCoordSubF ![τ_q0, checkM ℙ₁ (addM (xs 8) j), checkM ℙ₁ ((xs 3 ⬝ₘ j) ⬝ₘ restrictM γ j)]) ∧
        (∀ x_seq I : M, IsFuncM x_seq (succOrdM m) (xs 1) →
          (∀ j : M, j ∈ₘ succOrdM m → (x_seq ⬝ₘ j) ∈ₘ (γ ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (γ ⬝ₘ j') ∈ₘ (x_seq ⬝ₘ j)) →
          I ∈ₘ powersetM (succOrdM m) →
          ∃ u_head x_img : M,
            (∀ p : M, p ∈ₘ u_head ↔ (p ∈ₘ xs 2 ∧ fstM p ∈ₘ xs 8) ∨
              ∃ j : M, j ∈ₘ succOrdM m ∧ p = opairM (addM (xs 8) j)
                ((xs 4 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j))) ∧
            (∀ a : M, a ∈ₘ x_img ↔ ∃ j : M, j ∈ₘ I ∧ (x_seq ⬝ₘ j) = a) ∧
            Forces ℙ₁ q_γ (decMemF φ_dec)
              (Fin.append ![checkM ℙ₁ x_img, checkM ℙ₁ u_head, checkM ℙ₁ ((xs 5 ⬝ₘ m) ⬝ₘ I),
                            τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM (xs 8) (succOrdM m))] τ_ps))) := by
    have h12 : Definable M (fun ys : Fin 12 → M =>
        (ys 10 ∈ₘ omegaM M ∧ ys 11 ∈ₘ incTuplesM (succOrdM (ys 10)) (ys 7)) →
        ∃ q_γ : M, opairM (ys 6 ∪ₘ ranM (ys 11)) (ys 7 \ₘ strictBoundM (ranM (ys 11))) = q_γ ∧
          ((∀ j : M, j ∈ₘ succOrdM (ys 10) →
            IsLevyCond (lamTail (ys 9) (ys 11) j) (ys 11 ⬝ₘ j) ((ys 3 ⬝ₘ j) ⬝ₘ restrictM (ys 11) j) ∧
            Forces ℙ₁ q_γ extCoordSubF ![τ_q0, checkM ℙ₁ (addM (ys 8) j), checkM ℙ₁ ((ys 3 ⬝ₘ j) ⬝ₘ restrictM (ys 11) j)]) ∧
          (∀ x_seq I : M, IsFuncM x_seq (succOrdM (ys 10)) (ys 1) →
            (∀ j : M, j ∈ₘ succOrdM (ys 10) → (x_seq ⬝ₘ j) ∈ₘ (ys 11 ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (ys 11 ⬝ₘ j') ∈ₘ (x_seq ⬝ₘ j)) →
            I ∈ₘ powersetM (succOrdM (ys 10)) →
            ∃ u_head x_img : M,
              (∀ p : M, p ∈ₘ u_head ↔ (p ∈ₘ ys 2 ∧ fstM p ∈ₘ ys 8) ∨
                ∃ j : M, j ∈ₘ succOrdM (ys 10) ∧ p = opairM (addM (ys 8) j)
                  ((ys 4 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (ys 11) j) (x_seq ⬝ₘ j))) ∧
              (∀ a : M, a ∈ₘ x_img ↔ ∃ j : M, j ∈ₘ I ∧ (x_seq ⬝ₘ j) = a) ∧
              Forces ℙ₁ q_γ (decMemF φ_dec)
                (Fin.append ![checkM ℙ₁ x_img, checkM ℙ₁ u_head, checkM ℙ₁ ((ys 5 ⬝ₘ ys 10) ⬝ₘ I),
                              τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM (ys 8) (succOrdM (ys 10)))] τ_ps)))) :=
      ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![10]) (Def1.mem_const (omegaM M)))).and
        ((def_let1 defFn1_succOrdM 10
          (def_let2 defFn2_incTuplesM 12 7 (Definable.reindex (g := ![11, 13]) Def2.mem))).iff_of_equiv fun ys => by
          simp [Fin.snoc]; rfl)).imp
        ((def_let1 defFn1_succOrdM 10
          (Definable.ex ((Definable.reindex (g := ![6, 7, 11, 13]) hqγ_def).and (hp4_a.and hp4_b)))).iff_of_equiv fun ys => by
          simp [Fin.snoc]; rfl)
    exact (Definable.all (Definable.all h12)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      constructor
      · intro h m γ h1 h2; obtain ⟨qγ, rfl, hrest⟩ := h m γ ⟨h1, h2⟩; exact hrest
      · intro h m γ ⟨h1, h2⟩; exact ⟨_, rfl, h m γ h1 h2⟩
  -- Bind `6=fstM q, 7=sndM q, 8=cardM s, 9=blam s` onto `Fin 6 → M` and existentially quantify `1..5`!
  have hbody6 : Definable M (fun xs : Fin 6 → M =>
      let s := fstM (xs 0); let A := sndM (xs 0); let d := cardM s; let d_lam := blam s
      (xs 1 ⊆ₘ inaccGtM κ ∧ A ⊆ₘ xs 1 ∧ A ⊆ₘ limSetM κ (xs 1) ∧ ∀ x α : M, x ∈ₘ s → α ∈ₘ xs 1 → x ∈ₘ α) ∧
      (IsFuncM (xs 2) d (ranM (xs 2)) ∧
        ∀ i : M, i ∈ₘ d → IsLevyCond (bclam s i) (oc s ⬝ₘ i) (xs 2 ⬝ₘ i) ∧
          Forces ℙ₁ (xs 0) extCoordSubF ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (xs 2 ⬝ₘ i)]) ∧
      (∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) (xs 1) →
        restrictM ((xs 4 ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((xs 3 ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ∀ γj : M, γj ∈ₘ xs 1 → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((xs 4 ⬝ₘ j) ⬝ₘ γx)) ∧
      (∀ m γ : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) A →
        let q_γ := opairM (s ∪ₘ ranM γ) (A \ₘ strictBoundM (ranM γ))
        (∀ j : M, j ∈ₘ succOrdM m →
          IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) ((xs 3 ⬝ₘ j) ⬝ₘ restrictM γ j) ∧
          Forces ℙ₁ q_γ extCoordSubF ![τ_q0, checkM ℙ₁ (addM d j), checkM ℙ₁ ((xs 3 ⬝ₘ j) ⬝ₘ restrictM γ j)]) ∧
        (∀ x_seq I : M, IsFuncM x_seq (succOrdM m) (xs 1) →
          (∀ j : M, j ∈ₘ succOrdM m → (x_seq ⬝ₘ j) ∈ₘ (γ ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (γ ⬝ₘ j') ∈ₘ (x_seq ⬝ₘ j)) →
          I ∈ₘ powersetM (succOrdM m) →
          ∃ u_head x_img : M,
            (∀ p : M, p ∈ₘ u_head ↔ (p ∈ₘ xs 2 ∧ fstM p ∈ₘ d) ∨
              ∃ j : M, j ∈ₘ succOrdM m ∧ p = opairM (addM d j)
                ((xs 4 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j))) ∧
            (∀ a : M, a ∈ₘ x_img ↔ ∃ j : M, j ∈ₘ I ∧ (x_seq ⬝ₘ j) = a) ∧
            Forces ℙ₁ q_γ (decMemF φ_dec)
              (Fin.append ![checkM ℙ₁ x_img, checkM ℙ₁ u_head, checkM ℙ₁ ((xs 5 ⬝ₘ m) ⬝ₘ I),
                            τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM d (succOrdM m))] τ_ps)))) :=
    (def_let1 defFn1_fstM 0
      (def_let1 defFn1_sndM 0
        (def_let1 defFn1_cardM 6
          (def_let1 hblam 6 (hp1.and (hp2.and (hp3.and hp4))))))).iff_of_equiv fun xs => by
      exact Iff.rfl
  have hex5 : Def1 M (fun q => ∃ A_inf u_star r_star b_star tt_seq : M,
      let s := fstM q; let A := sndM q; let d := cardM s; let d_lam := blam s
      (A_inf ⊆ₘ inaccGtM κ ∧ A ⊆ₘ A_inf ∧ A ⊆ₘ limSetM κ A_inf ∧ ∀ x α : M, x ∈ₘ s → α ∈ₘ A_inf → x ∈ₘ α) ∧
      (IsFuncM u_star d (ranM u_star) ∧
        ∀ i : M, i ∈ₘ d → IsLevyCond (bclam s i) (oc s ⬝ₘ i) (u_star ⬝ₘ i) ∧
          Forces ℙ₁ q extCoordSubF ![τ_q0, checkM ℙ₁ i, checkM ℙ₁ (u_star ⬝ₘ i)]) ∧
      (∀ j γx : M, j ∈ₘ omegaM M → γx ∈ₘ incTuplesM (succOrdM j) A_inf →
        restrictM ((b_star ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_star ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
        ∀ γj : M, γj ∈ₘ A_inf → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((b_star ⬝ₘ j) ⬝ₘ γx)) ∧
      (∀ m γ : M, m ∈ₘ omegaM M → γ ∈ₘ incTuplesM (succOrdM m) A →
        let q_γ := opairM (s ∪ₘ ranM γ) (A \ₘ strictBoundM (ranM γ))
        (∀ j : M, j ∈ₘ succOrdM m →
          IsLevyCond (lamTail d_lam γ j) (γ ⬝ₘ j) ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j) ∧
          Forces ℙ₁ q_γ extCoordSubF ![τ_q0, checkM ℙ₁ (addM d j), checkM ℙ₁ ((r_star ⬝ₘ j) ⬝ₘ restrictM γ j)]) ∧
        (∀ x_seq I : M, IsFuncM x_seq (succOrdM m) A_inf →
          (∀ j : M, j ∈ₘ succOrdM m → (x_seq ⬝ₘ j) ∈ₘ (γ ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (γ ⬝ₘ j') ∈ₘ (x_seq ⬝ₘ j)) →
          I ∈ₘ powersetM (succOrdM m) →
          ∃ u_head x_img : M,
            (∀ p : M, p ∈ₘ u_head ↔ (p ∈ₘ u_star ∧ fstM p ∈ₘ d) ∨
              ∃ j : M, j ∈ₘ succOrdM m ∧ p = opairM (addM d j)
                ((b_star ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM γ j) (x_seq ⬝ₘ j))) ∧
            (∀ a : M, a ∈ₘ x_img ↔ ∃ j : M, j ∈ₘ I ∧ (x_seq ⬝ₘ j) = a) ∧
            Forces ℙ₁ q_γ (decMemF φ_dec)
              (Fin.append ![checkM ℙ₁ x_img, checkM ℙ₁ u_head, checkM ℙ₁ ((tt_seq ⬝ₘ m) ⬝ₘ I),
                            τ_q0, τ_P₂_P, checkM ℙ₁ (omegaM M), checkM ℙ₁ (addM d (succOrdM m))] τ_ps)))) :=
    (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex hbody6))))).iff_of_equiv fun xs => by
      simp only [Fin.snoc]; rfl
  refine ((Def1.mem_const ℙ₁.P).and hex5).iff_of_equiv fun q => ?_
  dsimp only [GoodReadyM]
  refine and_congr_right fun hq => ?_
  obtain ⟨s, A, rfl, hs, _⟩ := (mem_prikryPoset_iff hκ hωκ hU).mp hq
  have hs_sub : fstM (opairM s A) ⊆ₘ κ := by
    rw [fstM_opairM]; exact subM_trans (mem_finSubM.mp hs).1 (sepM_sub _)
  have hoc_eq : oc (fstM (opairM s A)) = ordCollapseM (fstM (opairM s A)) := by dsimp only [oc]; simp only [hs_sub, ↓reduceIte]
  have hblam_eq : blam (fstM (opairM s A)) = baseLam (fstM (opairM s A)) := by dsimp only [blam]; simp only [hs_sub, ↓reduceIte]
  have hbclam_eq : ∀ i, bclam (fstM (opairM s A)) i = baseCoordLam (fstM (opairM s A)) i := fun i => by
    dsimp only [bclam]; simp only [hs_sub, ↓reduceIte]
  simp only [hoc_eq, hblam_eq, hbclam_eq]
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => ?_
  tauto

end Collapse
end Erdos623
