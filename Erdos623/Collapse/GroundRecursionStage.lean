/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos623.Collapse.GroundRecursion

/-!
# Koepke §4 Stage Step and Ground-Model `ω`-Recursion

Completes the purely ground-model homogeneity recursion of Koepke (1984) Theorem 4.3 inside
`M ⊨ ZFC` with normal ultrafilter `U` on measurable `κ`:

1. Finite arithmetic helpers (`exists_addM_eq`, `cardLeM_funsM_fin`, `cardLeM_tailCond_le`)
   and tuple reassembly (`reassembleZ`, `glueTail`).
2. **`koepke_stage_step`**: backward finite induction (`omegaM_down_ind`) using `λ_{d+k}`-closure
   (`levyCol_isClosed`), `rowbottom_levyCond_regressive` at `γ_k` and `x_k`, and `rowbottom_fin_hom`
   at `k = 0`.
3. **`koepke_ground_recursion`**: `omega_rec` over `m ∈ₘ ωₘ`, `κ`-complete intersection
   `A_inf ∈ₘ U`, and `ω₁`-closed coordinatewise unions `u_star`, `r_star`, `b_star`, `c_star`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos623
namespace Collapse

open L_ZFC Model Forcing Prikry

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Finite Arithmetic, Cardinality, and Tuple Reassembly Helpers -/

lemma exists_addM_eq {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) (hle : a ⊆ₘ b) :
    ∃ r : M, r ∈ₘ omegaM M ∧ addM a r = b := by
  have hP : Def1 M (fun k => a ⊆ₘ k → ∃ r : M, r ∈ₘ omegaM M ∧ addM a r = k) :=
    (Def1.of_def2_left a def2_subM).imp
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and (DefFn2.fix_left defFn2_addM a).swap))
  refine omegaM_ind hP (fun h0 => ?_) (fun k hk ih hsub => ?_) b hb hle
  · have ha0 : a = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM _ (h0 z hz)
    exact ⟨emptyM M, mem_omegaM_zero, by rw [ha0, addM_zero]⟩
  · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal ha) (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hsub with hlt | heq
    · have hak : a ⊆ₘ k := by
        rcases mem_succOrdM.mp hlt with rfl | h'
        · exact subM_refl _
        · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 _ h'
      obtain ⟨r, hr, hreq⟩ := ih hak
      exact ⟨succOrdM r, mem_omegaM_succ hr, by rw [addM_succ a hr, hreq]⟩
    · exact ⟨emptyM M, mem_omegaM_zero, by rw [addM_zero, heq]⟩

lemma addM_doubleM_add {a b : M} (_ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    doubleM (addM a b) = addM (doubleM a) (doubleM b) := by
  have hP : Def1 M (fun k => doubleM (addM a k) = addM (doubleM a) (doubleM k)) := by
    have h2 : Def2 M (fun k v => doubleM (addM a k) = v ∧ addM (doubleM a) (doubleM k) = v) :=
      (DefFn1.comp (DefFn2.fix_left defFn2_addM a) defFn1_doubleM).and
        (DefFn1.comp defFn1_doubleM (DefFn2.fix_left defFn2_addM (doubleM a)))
    exact (Def1.ex_of_def2 h2).iff_of_equiv fun k =>
      ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨addM (doubleM a) (doubleM k), h, rfl⟩⟩
  refine omegaM_ind hP (by rw [addM_zero, doubleM_zero, addM_zero]) (fun k hk ih => ?_) b hb
  rw [addM_succ a hk, doubleM_succ (addM_mem_omegaM _ha hk), doubleM_succ hk,
      addM_succ (doubleM a) (mem_omegaM_succ (doubleM_mem_omegaM hk)),
      addM_succ (doubleM a) (doubleM_mem_omegaM hk), ih]

lemma addM_lt_addM_right {a b c : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) (hc : c ∈ₘ omegaM M)
    (hbc : b ∈ₘ c) : addM a b ∈ₘ addM a c :=
  addM_strict_mono_right ha hb hc hbc

lemma cardLeM_prod_self {μ X Y : M} (hμ : IsInfCardinalM μ) (hX : CardLeM X μ) (hY : CardLeM Y μ) :
    CardLeM (X ×ₘ Y) μ := by
  obtain ⟨fx, hfx⟩ := hX
  obtain ⟨fy, hfy⟩ := hY
  let Φ : M → M := fun p => opairM (fx ⬝ₘ fstM p) (fy ⬝ₘ sndM p)
  have hΦ_def : DefFn1 M Φ :=
    defFn1_comp_pair (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM fx))
      (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM fy)) defFn2_opairM
  have hΦ_val : ∀ p : M, p ∈ₘ (X ×ₘ Y) → Φ p ∈ₘ (μ ×ₘ μ) := fun p hp => by
    rcases mem_prodM.mp hp with ⟨a, ha, b, hb, rfl⟩
    dsimp only [Φ]; rw [fstM_opairM, sndM_opairM]
    exact mem_prodM.mpr ⟨fx ⬝ₘ a, appM_mem hfx.1 ha, fy ⬝ₘ b, appM_mem hfy.1 hb, rfl⟩
  refine cardLeM_trans ⟨mkFuncM (X ×ₘ Y) hΦ_def, isFuncM_mkFuncM hΦ_def hΦ_val, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
    (cardLeM_of_cardEqM (hessenberg_mul μ hμ))
  rw [appM_mkFuncM hΦ_def hΦ_val hp₁, appM_mkFuncM hΦ_def hΦ_val hp₂] at heq
  rcases mem_prodM.mp hp₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_prodM.mp hp₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  dsimp only [Φ] at heq; rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at heq
  obtain ⟨h1, h2⟩ := opairM_inj heq
  rw [hfx.2 a₁ ha₁ a₂ ha₂ h1, hfy.2 b₁ hb₁ b₂ hb₂ h2]

lemma cardLeM_funsM_fin {μ n : M} (hμ : IsInfCardinalM μ) (hn : n ∈ₘ omegaM M) :
    CardLeM (funsM n μ) μ := by
  have hP : Def1 M (fun k => CardLeM (funsM k μ) μ) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_funsM μ) (Def1.of_def2_right μ def2_cardLeM)
  refine omegaM_ind hP ?_ ?_ n hn
  · refine ⟨mkFuncM (funsM (emptyM M) μ) (DefFn1.const (emptyM M)),
      isFuncM_mkFuncM _ fun _ _ => hμ.2 _ mem_omegaM_zero, fun f₁ hf₁ f₂ hf₂ _ => ?_⟩
    exact func_extM (mem_funsM.mp hf₁) (mem_funsM.mp hf₂) fun _ h => (notMem_emptyM _ h).elim
  · intro k hk ih
    let Φ : M → M := fun f => opairM (restrictM f k) (f ⬝ₘ k)
    have hΦ_def : DefFn1 M Φ :=
      defFn1_comp_pair (DefFn2.fix_right defFn2_restrictM k) (DefFn2.fix_right defFn2_appM k) defFn2_opairM
    have hΦ_val : ∀ f : M, f ∈ₘ funsM (succOrdM k) μ → Φ f ∈ₘ (funsM k μ ×ₘ μ) := fun f hf => by
      have hfn := mem_funsM.mp hf
      exact mem_prodM.mpr ⟨restrictM f k, mem_funsM.mpr (isFuncM_restrict hfn (fun _ h => mem_succOrdM.mpr (Or.inr h))),
        f ⬝ₘ k, appM_mem hfn (mem_succOrdM.mpr (Or.inl rfl)), rfl⟩
    refine cardLeM_trans ⟨mkFuncM _ hΦ_def, isFuncM_mkFuncM hΦ_def hΦ_val, fun f₁ hf₁ f₂ hf₂ heq => ?_⟩
      (cardLeM_prod_self hμ ih (cardLeM_refl μ))
    rw [appM_mkFuncM hΦ_def hΦ_val hf₁, appM_mkFuncM hΦ_def hΦ_val hf₂] at heq
    obtain ⟨hres, hlast⟩ := opairM_inj heq
    refine func_extM (mem_funsM.mp hf₁) (mem_funsM.mp hf₂) fun j hj => ?_
    rcases mem_succOrdM.mp hj with rfl | hjk
    · exact hlast
    · rw [← appM_restrict (mem_funsM.mp hf₁) (fun _ h => mem_succOrdM.mpr (Or.inr h)) hjk,
          ← appM_restrict (mem_funsM.mp hf₂) (fun _ h => mem_succOrdM.mpr (Or.inr h)) hjk, hres]

/-- The set of all valid tail conditions `v` of length `succOrdM k'` for `γ ∈ incTuplesM (succOrdM k') (inaccGtM κ)`
has cardinality `≤ γ ⬝ₘ k'`! -/
lemma cardLeM_tailCond_le {κ d_lam k' γ : M} (hd_reg : IsRegularCardM d_lam)
    (hk' : k' ∈ₘ omegaM M) (hγ : γ ∈ₘ incTuplesM (succOrdM k') (inaccGtM κ))
    (hd_lt : ∀ α : M, α ∈ₘ ranM γ → d_lam ∈ₘ α) :
    CardLeM (sepM (funsM (succOrdM k') (colAllM κ)) (def1_of_def3_01 (succOrdM k') γ (def3_isTailCond κ d_lam)))
      (γ ⬝ₘ k') := by
  have hγk'_inacc := (mem_inaccGtM.mp (appM_mem (mem_incTuplesM.mp hγ).1 (mem_succOrdM.mpr (Or.inl rfl)))).2.1
  -- Split `v ↦ (restrictM v k', v ⬝ₘ k')`:
  -- `restrictM v k'` lives in `funsM k' Box_lt` (`|Box_lt| < γ ⬝ₘ k'`), and `v ⬝ₘ k'` lives in `Col(λ_{k'}, <γ_{k'})` (`≤ γ ⬝ₘ k'`)!
  have hcol_le : CardLeM (levyColPoset (μ := γ ⬝ₘ k')
      (lamTail_isRegular hd_reg (mem_omegaM_succ hk') hγ (mem_succOrdM.mpr (Or.inl rfl))).1).P (γ ⬝ₘ k') :=
    levyCol_cardLe_self _ hγk'_inacc (lamTail_lt_entry hd_lt (mem_omegaM_succ hk') hγ (mem_succOrdM.mpr (Or.inl rfl)))
  have hhex : ∃ μ : M, μ ∈ₘ (γ ⬝ₘ k') ∧ ∀ j : M, j ∈ₘ k' → (γ ⬝ₘ j) ⊆ₘ μ := by
    rcases omegaM_eq_zero_or_succ hk' with rfl | ⟨k'', hk'', rfl⟩
    · exact ⟨emptyM M, hγk'_inacc.1.1.2 _ mem_omegaM_zero, fun _ h => (notMem_emptyM _ h).elim⟩
    · refine ⟨γ ⬝ₘ k'', (mem_incTuplesM.mp hγ).2 k'' (succOrdM k'') (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))
        (mem_succOrdM.mpr (Or.inl rfl)) (mem_succOrdM.mpr (Or.inl rfl)), fun j hj => ?_⟩
      rcases mem_succOrdM.mp hj with rfl | hjk''
      · exact subM_refl _
      · have hj_in : j ∈ₘ succOrdM (succOrdM k'') := mem_succOrdM.mpr (Or.inr hj)
        have hk''_in : k'' ∈ₘ succOrdM (succOrdM k'') := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
        exact (mem_inaccGtM.mp (appM_mem (mem_incTuplesM.mp hγ).1 hk''_in)).2.1.1.1.1.1.1 _
          ((mem_incTuplesM.mp hγ).2 j k'' hj_in hk''_in hjk'')
  obtain ⟨μ, hμ_lt, hμ_bd⟩ := hhex
  let Box := powersetM ((μ ×ₘ μ) ×ₘ μ)
  have hBox_lt : CardLtM Box (γ ⬝ₘ k') :=
    cardLtM_powerset_inacc hγk'_inacc
      (cardLtM_prod hγk'_inacc.1.1 hγk'_inacc.2.1
        (cardLtM_prod hγk'_inacc.1.1 hγk'_inacc.2.1 (cardLtM_of_mem_cardinal hγk'_inacc.1.1 hμ_lt) (cardLtM_of_mem_cardinal hγk'_inacc.1.1 hμ_lt))
        (cardLtM_of_mem_cardinal hγk'_inacc.1.1 hμ_lt))
  have hpre_le : CardLeM (funsM k' Box) (γ ⬝ₘ k') :=
    (cardLtM_of_le_cardLtM hγk'_inacc.1.1
      (cardLeM_of_subM fun f hf => mem_powersetM.mpr (mem_funsM.mp hf).1)
      (cardLtM_powerset_inacc hγk'_inacc
        (cardLtM_prod hγk'_inacc.1.1 hγk'_inacc.2.1 (cardLtM_of_mem_cardinal hγk'_inacc.1.1 (hγk'_inacc.1.1.2 k' hk')) hBox_lt))).1
  let S := sepM (funsM (succOrdM k') (colAllM κ)) (def1_of_def3_01 (succOrdM k') γ (def3_isTailCond κ d_lam))
  let Φ : M → M := fun v => opairM (restrictM v k') (v ⬝ₘ k')
  have hΦ_def : DefFn1 M Φ :=
    defFn1_comp_pair (DefFn2.fix_right defFn2_restrictM k') (DefFn2.fix_right defFn2_appM k') defFn2_opairM
  have hΦ_val : ∀ v : M, v ∈ₘ S → Φ v ∈ₘ (funsM k' Box ×ₘ
      (levyColPoset (μ := γ ⬝ₘ k') (lamTail_isRegular hd_reg (mem_omegaM_succ hk') hγ (mem_succOrdM.mpr (Or.inl rfl))).1).P) := by
    intro v hv
    have hvc := ((mem_sepM _).mp hv).2
    refine mem_prodM.mpr ⟨restrictM v k', mem_funsM.mpr ?_, v ⬝ₘ k',
      (mem_levyColPoset_iff _).mpr (hvc.2 k' (mem_succOrdM.mpr (Or.inl rfl))), rfl⟩
    have hres0 := isFuncM_restrict hvc.1 (fun _ h => mem_succOrdM.mpr (Or.inr h))
    have hval_box : ∀ j : M, j ∈ₘ k' → (v ⬝ₘ j) ∈ₘ Box := fun j hj => by
      have hj_in := mem_succOrdM.mpr (Or.inr hj)
      have hcj := hvc.2 j hj_in
      have hγj_inacc := (mem_inaccGtM.mp (appM_mem (mem_incTuplesM.mp hγ).1 hj_in)).2.1
      rw [mem_powersetM]; intro z hz
      rcases mem_prodM.mp (hcj.1.1 z hz) with ⟨a, ha, b, hb, rfl⟩
      rcases mem_prodM.mp (hcj.2.1 a ha) with ⟨α, hα, ξ, hξ, rfl⟩
      have hξγ : ξ ∈ₘ (γ ⬝ₘ j) := hγj_inacc.1.1.1.1.1 _ (lamTail_lt_entry hd_lt (mem_omegaM_succ hk') hγ hj_in) _ hξ
      exact mem_prodM.mpr ⟨opairM α ξ, mem_prodM.mpr ⟨α, hμ_bd j hj α hα, ξ, hμ_bd j hj ξ hξγ, rfl⟩, b, hμ_bd j hj b hb, rfl⟩
    refine ⟨fun z hz => ?_, fun j hj => ?_⟩
    · rcases mem_restrictM.mp hz with ⟨hzv, j, hj, c, rfl⟩
      exact mem_prodM.mpr ⟨j, hj, c, (appM_eq_of_mem hvc.1 hzv) ▸ hval_box j hj, rfl⟩
    · obtain ⟨c, _, hmem, huniq⟩ := hres0.2 j hj
      have hceq : (v ⬝ₘ j) = c := (appM_restrict hvc.1 (fun _ h => mem_succOrdM.mpr (Or.inr h)) hj).symm.trans (appM_eq_of_mem hres0 hmem)
      exact ⟨c, hceq ▸ hval_box j hj, hmem, huniq⟩
  refine cardLeM_trans ⟨mkFuncM S hΦ_def, isFuncM_mkFuncM hΦ_def hΦ_val, fun v₁ hv₁ v₂ hv₂ heq => ?_⟩
    (cardLeM_prod_self hγk'_inacc.1.1 hpre_le hcol_le)
  rw [appM_mkFuncM hΦ_def hΦ_val hv₁, appM_mkFuncM hΦ_def hΦ_val hv₂] at heq
  obtain ⟨hres, hlast⟩ := opairM_inj heq
  refine func_extM ((mem_sepM _).mp hv₁).2.1 ((mem_sepM _).mp hv₂).2.1 fun j hj => ?_
  rcases mem_succOrdM.mp hj with rfl | hjk'
  · exact hlast
  · rw [← appM_restrict ((mem_sepM _).mp hv₁).2.1 (fun _ h => mem_succOrdM.mpr (Or.inr h)) hjk',
        ← appM_restrict ((mem_sepM _).mp hv₂).2.1 (fun _ h => mem_succOrdM.mpr (Or.inr h)) hjk', hres]

/-- Glue lower tail condition `v_low` (on `k`) and upper `b_tail` (on `k ≤ j ≤ m`) into a full
tail condition on `succOrdM m` for interleaved tuple `z`. -/
noncomputable def glueTail (k m v_low b_tail z : M) : M :=
  mkFuncM (succOrdM m) (g := fun j =>
    open Classical in
    if j ∈ₘ k then v_low ⬝ₘ j
    else (b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) (by
    have hbr : DefFn1 M (fun j => (b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) := by
      have h6 : Definable M (fun xs : Fin 6 → M =>
          (((b_tail ⬝ₘ xs 0) = xs 2 ∧ restrictM (gProj m z) (xs 0) = xs 3) ∧
            ((xProj m z ⬝ₘ xs 0) = xs 4 ∧ insertM (opairM (xs 0) (xs 4)) (xs 3) = xs 5)) ∧
          (xs 2 ⬝ₘ xs 5) = xs 1) := by
        have hins : Definable M (fun xs : Fin 6 → M => insertM (opairM (xs 0) (xs 4)) (xs 3) = xs 5) := by
          have h7 : Definable M (fun xs : Fin 7 → M => opairM (xs 0) (xs 4) = xs 6 ∧ insertM (xs 6) (xs 3) = xs 5) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4, 6]) defFn2_opairM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 3, 5]) defFn2_insertM))
          exact (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) (DefFn2.fix_left defFn2_appM b_tail))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3]) (DefFn2.fix_left defFn2_restrictM (gProj m z))))).and
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) (DefFn2.fix_left defFn2_appM (xProj m z)))).and hins)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 5, 1]) defFn2_appM))
      have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h3 := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    refine (((Def2.of_def1_left (Def1.mem_const k)).and (DefFn2.fix_left defFn2_appM v_low)).or
      ((Def2.of_def1_left (Def1.mem_const k).not).and hbr)).iff_of_equiv fun j v => ?_
    dsimp only; split_ifs with h
    · exact ⟨fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn h).elim), fun e => Or.inl ⟨h, e⟩⟩
    · exact ⟨fun h' => h'.elim (fun ⟨hp, _⟩ => (h hp).elim) And.right, fun e => Or.inr ⟨h, e⟩⟩)

lemma glueTail_isFuncM {κ k m v_low b_tail z : M}
    (h1 : ∀ j : M, j ∈ₘ succOrdM m → j ∈ₘ k → (v_low ⬝ₘ j) ∈ₘ colAllM κ)
    (h2 : ∀ j : M, j ∈ₘ succOrdM m → ¬ (j ∈ₘ k) →
      ((b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) ∈ₘ colAllM κ) :
    IsFuncM (glueTail k m v_low b_tail z) (succOrdM m) (colAllM κ) :=
  isFuncM_mkFuncM _ fun j hj => by split_ifs with h; exact h1 j hj h; exact h2 j hj h

lemma appM_glueTail_lt {κ k m v_low b_tail z j : M}
    (h1 : ∀ j' : M, j' ∈ₘ succOrdM m → j' ∈ₘ k → (v_low ⬝ₘ j') ∈ₘ colAllM κ)
    (h2 : ∀ j' : M, j' ∈ₘ succOrdM m → ¬ (j' ∈ₘ k) →
      ((b_tail ⬝ₘ j') ⬝ₘ snocSeqM j' (restrictM (gProj m z) j') (xProj m z ⬝ₘ j')) ∈ₘ colAllM κ)
    (hj : j ∈ₘ succOrdM m) (hjk : j ∈ₘ k) :
    (glueTail k m v_low b_tail z ⬝ₘ j) = (v_low ⬝ₘ j) := by
  dsimp only [glueTail]
  rw [appM_mkFuncM _ (fun j' hj' => by split_ifs with h; exact h1 j' hj' h; exact h2 j' hj' h) hj]
  simp only [hjk, ↓reduceIte]

lemma appM_glueTail_ge {κ k m v_low b_tail z j : M}
    (h1 : ∀ j' : M, j' ∈ₘ succOrdM m → j' ∈ₘ k → (v_low ⬝ₘ j') ∈ₘ colAllM κ)
    (h2 : ∀ j' : M, j' ∈ₘ succOrdM m → ¬ (j' ∈ₘ k) →
      ((b_tail ⬝ₘ j') ⬝ₘ snocSeqM j' (restrictM (gProj m z) j') (xProj m z ⬝ₘ j')) ∈ₘ colAllM κ)
    (hj : j ∈ₘ succOrdM m) (hjk : ¬ (j ∈ₘ k)) :
    (glueTail k m v_low b_tail z ⬝ₘ j) =
      ((b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) := by
  dsimp only [glueTail]
  rw [appM_mkFuncM _ (fun j' hj' => by split_ifs with h; exact h1 j' hj' h; exact h2 j' hj' h) hj]
  simp only [hjk, ↓reduceIte]

lemma doubleM_inj {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M)
    (heq : doubleM a = doubleM b) : a = b := by
  rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal ha) (isOrdinalM_mem omegaM_isOrdinal hb) with h | h | h
  · exact (mem_irreflM _ (heq ▸ doubleM_lt_doubleM_of_lt ha hb h)).elim
  · exact h
  · exact (mem_irreflM _ (heq.symm ▸ doubleM_lt_doubleM_of_lt hb ha h)).elim

lemma doubleM_ne_succ_doubleM {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    doubleM a ≠ succOrdM (doubleM b) := by
  intro heq
  rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal ha) (isOrdinalM_mem omegaM_isOrdinal hb) with h | rfl | h
  · have hlt := doubleM_lt_doubleM_of_lt ha hb h
    have hlt2 : doubleM a ∈ₘ succOrdM (doubleM b) := mem_succOrdM.mpr (Or.inr hlt)
    exact mem_irreflM _ (heq ▸ hlt2)
  · exact mem_irreflM _ (heq.symm ▸ (mem_succOrdM.mpr (Or.inl rfl) : doubleM a ∈ₘ succOrdM (doubleM a)))
  · have hlt := succ_doubleM_lt_doubleM_of_lt hb ha h
    exact mem_irreflM _ (heq ▸ hlt)

/-- Every ordinal `i ∈ₘ doubleM n` (`n ∈ₘ ωₘ`) is either `doubleM j` or `succOrdM (doubleM j)`
for some `j ∈ₘ n`. -/
lemma mem_doubleM_cases {n i : M} (hn : n ∈ₘ omegaM M) (hi : i ∈ₘ doubleM n) :
    ∃ j : M, j ∈ₘ n ∧ (i = doubleM j ∨ i = succOrdM (doubleM j)) := by
  have hP : Def1 M (fun k => ∀ x : M, x ∈ₘ doubleM k → ∃ j : M, j ∈ₘ k ∧ (x = doubleM j ∨ x = succOrdM (doubleM j))) := by
    have h3 : Def3 M (fun k x j => j ∈ₘ k ∧ (x = doubleM j ∨ x = succOrdM (doubleM j))) :=
      (Def3.of_def2_02 Def2.mem.swap).and
        (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1]) defFn1_doubleM)).iff_of_equiv (fun _ => eq_comm)).or
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 1]) (DefFn1.comp defFn1_doubleM defFn1_succOrdM))).iff_of_equiv (fun _ => eq_comm)))
    have h2 : Def2 M (fun k x => x ∈ₘ doubleM k → ∃ j : M, j ∈ₘ k ∧ (x = doubleM j ∨ x = succOrdM (doubleM j))) := by
      have hdm : Def2 M (fun k x => x ∈ₘ doubleM k) := by
        have h3' : Definable M (fun xs : Fin 3 → M => doubleM (xs 0) = xs 2 ∧ xs 1 ∈ₘ xs 2) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) defFn1_doubleM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) Def2.mem))
        exact (Definable.ex h3').iff_of_equiv fun xs => by simp [Fin.snoc]
      exact hdm.imp (Def2.ex_of_def3 h3)
    exact Def1.all_of_def2 h2
  refine omegaM_ind hP (fun x hx => (notMem_emptyM x (doubleM_zero (M := M) ▸ hx)).elim) (fun k hk ih x hx => ?_) n hn i hi
  rw [doubleM_succ hk] at hx
  rcases mem_succOrdM.mp hx with rfl | hx1
  · exact ⟨k, mem_succOrdM.mpr (Or.inl rfl), Or.inr rfl⟩
  · rcases mem_succOrdM.mp hx1 with rfl | hx2
    · exact ⟨k, mem_succOrdM.mpr (Or.inl rfl), Or.inl rfl⟩
    · obtain ⟨j, hjk, hj⟩ := ih x hx2
      exact ⟨j, mem_succOrdM.mpr (Or.inr hjk), hj⟩

/-- Reassemble a full `2(m+1)`-tuple `z` from `x_pre` (on `k`) and `w_up` (on `addM k (doubleM rem)`),
as the union of three disjoint images! -/
noncomputable def reassembleZ (k rem x_pre w_up : M) : M :=
  imageM k (defFn1_comp_pair defFn1_doubleM (DefFn2.fix_left defFn2_appM x_pre) defFn2_opairM) ∪ₘ
  (imageM k (defFn1_comp_pair (DefFn1.comp defFn1_doubleM defFn1_succOrdM) (DefFn2.fix_left defFn2_appM w_up) defFn2_opairM) ∪ₘ
   imageM (doubleM rem) (defFn1_comp_pair (DefFn2.fix_left defFn2_addM (doubleM k))
     (DefFn1.comp (DefFn2.fix_left defFn2_addM k) (DefFn2.fix_left defFn2_appM w_up)) defFn2_opairM))

lemma reassembleZ_spec {k rem m A x_pre w_up : M}
    (hk : k ∈ₘ omegaM M) (hrem : rem ∈ₘ omegaM M) (hsum : addM k rem = succOrdM m)
    (hA_ord : ∀ α : M, α ∈ₘ A → IsOrdinalM α)
    (hx_fn : IsFuncM x_pre k A) (hw_inc : w_up ∈ₘ incTuplesM (addM k (doubleM rem)) A)
    (hinter : ∀ j : M, j ∈ₘ k →
      (x_pre ⬝ₘ j) ∈ₘ (w_up ⬝ₘ j) ∧ ∀ j' : M, j' ∈ₘ j → (w_up ⬝ₘ j') ∈ₘ (x_pre ⬝ₘ j)) :
    reassembleZ k rem x_pre w_up ∈ₘ incTuplesM (doubleM (succOrdM m)) A ∧
    (∀ j : M, j ∈ₘ k → (reassembleZ k rem x_pre w_up ⬝ₘ doubleM j) = (x_pre ⬝ₘ j)) ∧
    (∀ j : M, j ∈ₘ k → (reassembleZ k rem x_pre w_up ⬝ₘ succOrdM (doubleM j)) = (w_up ⬝ₘ j)) ∧
    (∀ r : M, r ∈ₘ doubleM rem → (reassembleZ k rem x_pre w_up ⬝ₘ addM (doubleM k) r) = (w_up ⬝ₘ addM k r)) := by
  have h2m : doubleM (succOrdM m) = addM (doubleM k) (doubleM rem) := by
    rw [← hsum, addM_doubleM_add hk hrem]
  have hw_fn := (mem_incTuplesM.mp hw_inc).1
  have h2k_om := doubleM_mem_omegaM hk
  have h2rem_om := doubleM_mem_omegaM hrem
  have h2k_le_add : ∀ r : M, r ∈ₘ doubleM rem → doubleM k ⊆ₘ addM (doubleM k) r := fun r hr =>
    addM_le_right h2k_om (omegaM_isOrdinal.1 _ h2rem_om r hr)
  have hfn : IsFuncM (reassembleZ k rem x_pre w_up) (doubleM (succOrdM m)) A := by
    refine ⟨fun z hz => ?_, fun i hi => ?_⟩
    · dsimp only [reassembleZ] at hz
      rcases mem_unionM.mp hz with h1 | h23
      · rcases (mem_imageM _).mp h1 with ⟨j, hjk, rfl⟩
        have hjo := omegaM_isOrdinal.1 k hk j hjk
        have hj_lt : doubleM j ∈ₘ doubleM (succOrdM m) := by
          rw [h2m]
          have h1' : doubleM j ∈ₘ doubleM k := doubleM_lt_doubleM_of_lt hjo hk hjk
          exact (addM_le_right h2k_om h2rem_om) _ h1'
        exact mem_prodM.mpr ⟨doubleM j, hj_lt, x_pre ⬝ₘ j, appM_mem hx_fn hjk, rfl⟩
      · rcases mem_unionM.mp h23 with h2 | h3
        · rcases (mem_imageM _).mp h2 with ⟨j, hjk, rfl⟩
          have hjo := omegaM_isOrdinal.1 k hk j hjk
          have hj_lt : succOrdM (doubleM j) ∈ₘ doubleM (succOrdM m) := by
            rw [h2m]
            exact (addM_le_right h2k_om h2rem_om) _ (succ_doubleM_lt_doubleM_of_lt hjo hk hjk)
          exact mem_prodM.mpr ⟨succOrdM (doubleM j), hj_lt, w_up ⬝ₘ j,
            appM_mem hw_fn ((addM_le_right hk h2rem_om) j hjk), rfl⟩
        · rcases (mem_imageM _).mp h3 with ⟨r, hr, rfl⟩
          have hro := omegaM_isOrdinal.1 _ h2rem_om r hr
          exact mem_prodM.mpr ⟨addM (doubleM k) r, h2m.symm ▸ addM_lt_addM_left h2k_om hro h2rem_om hr,
            w_up ⬝ₘ addM k r, appM_mem hw_fn (addM_lt_addM_left hk hro h2rem_om hr), rfl⟩
    · have hi_om : i ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (doubleM_mem_omegaM (hsum ▸ addM_mem_omegaM hk hrem)) i hi
      by_cases hilt : i ∈ₘ doubleM k
      · rcases mem_doubleM_cases hk hilt with ⟨j, hjk, rfl | rfl⟩
        · refine ⟨x_pre ⬝ₘ j, appM_mem hx_fn hjk,
            mem_unionM.mpr (Or.inl ((mem_imageM _).mpr ⟨j, hjk, rfl⟩)), fun y' hy' => ?_⟩
          rcases mem_unionM.mp hy' with h1 | h23
          · rcases (mem_imageM _).mp h1 with ⟨j', hj'k, heq⟩
            obtain ⟨hd, hv⟩ := opairM_inj heq
            have hjj' : j' = j := doubleM_inj (omegaM_isOrdinal.1 k hk j' hj'k) (omegaM_isOrdinal.1 k hk j hjk) hd
            exact hv ▸ hjj' ▸ rfl
          · rcases mem_unionM.mp h23 with h2 | h3
            · rcases (mem_imageM _).mp h2 with ⟨j', hj'k, heq⟩
              exact (doubleM_ne_succ_doubleM (omegaM_isOrdinal.1 k hk j hjk) (omegaM_isOrdinal.1 k hk j' hj'k) (opairM_inj heq).1.symm).elim
            · rcases (mem_imageM _).mp h3 with ⟨r, hr, heq⟩
              have hge := h2k_le_add r hr (doubleM j) hilt
              exact (mem_irreflM _ ((opairM_inj heq).1.symm ▸ hge)).elim
        · refine ⟨w_up ⬝ₘ j, appM_mem hw_fn ((addM_le_right hk h2rem_om) j hjk),
            mem_unionM.mpr (Or.inr (mem_unionM.mpr (Or.inl ((mem_imageM _).mpr ⟨j, hjk, rfl⟩)))), fun y' hy' => ?_⟩
          rcases mem_unionM.mp hy' with h1 | h23
          · rcases (mem_imageM _).mp h1 with ⟨j', hj'k, heq⟩
            exact (doubleM_ne_succ_doubleM (omegaM_isOrdinal.1 k hk j' hj'k) (omegaM_isOrdinal.1 k hk j hjk) (opairM_inj heq).1).elim
          · rcases mem_unionM.mp h23 with h2 | h3
            · rcases (mem_imageM _).mp h2 with ⟨j', hj'k, heq⟩
              obtain ⟨hd, hv⟩ := opairM_inj heq
              have hjj' : j' = j := doubleM_inj (omegaM_isOrdinal.1 k hk j' hj'k) (omegaM_isOrdinal.1 k hk j hjk)
                (succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM (omegaM_isOrdinal.1 k hk j' hj'k)))
                  (isOrdinalM_mem omegaM_isOrdinal (doubleM_mem_omegaM (omegaM_isOrdinal.1 k hk j hjk))) hd)
              exact hv ▸ hjj' ▸ rfl
            · rcases (mem_imageM _).mp h3 with ⟨r, hr, heq⟩
              have hge := h2k_le_add r hr _ hilt
              exact (mem_irreflM _ ((opairM_inj heq).1.symm ▸ hge)).elim
      · have h2k_le_i : doubleM k ⊆ₘ i := by
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h2k_om) (isOrdinalM_mem omegaM_isOrdinal hi_om) with h | h | h
          · exact (isOrdinalM_mem omegaM_isOrdinal hi_om).1 _ h
          · rw [h]; exact subM_refl _
          · exact (hilt h).elim
        obtain ⟨r, hro, rfl⟩ := exists_addM_eq h2k_om hi_om h2k_le_i
        have hr_lt : r ∈ₘ doubleM rem := by
          rw [h2m] at hi
          rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hro) (isOrdinalM_mem omegaM_isOrdinal h2rem_om) with h | h | h
          · exact h
          · exact (mem_irreflM _ (h ▸ hi)).elim
          · exact (mem_asymmM hi (addM_lt_addM_left h2k_om h2rem_om hro h)).elim
        refine ⟨w_up ⬝ₘ addM k r, appM_mem hw_fn (addM_lt_addM_left hk hro h2rem_om hr_lt),
          mem_unionM.mpr (Or.inr (mem_unionM.mpr (Or.inr ((mem_imageM _).mpr ⟨r, hr_lt, rfl⟩)))), fun y' hy' => ?_⟩
        rcases mem_unionM.mp hy' with h1 | h23
        · rcases (mem_imageM _).mp h1 with ⟨j', hj'k, heq⟩
          exact (hilt ((opairM_inj heq).1 ▸ doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j' hj'k) hk hj'k)).elim
        · rcases mem_unionM.mp h23 with h2 | h3
          · rcases (mem_imageM _).mp h2 with ⟨j', hj'k, heq⟩
            exact (hilt ((opairM_inj heq).1 ▸ succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j' hj'k) hk hj'k)).elim
          · rcases (mem_imageM _).mp h3 with ⟨r', hr', heq⟩
            obtain ⟨ha, hv⟩ := opairM_inj heq
            have hrr' : r' = r := addM_cancel_left h2k_om (omegaM_isOrdinal.1 _ h2rem_om r' hr') hro ha
            exact hv ▸ hrr' ▸ rfl
  have happ1 : ∀ j : M, j ∈ₘ k → (reassembleZ k rem x_pre w_up ⬝ₘ doubleM j) = (x_pre ⬝ₘ j) := fun j hj =>
    appM_eq_of_mem hfn (mem_unionM.mpr (Or.inl ((mem_imageM _).mpr ⟨j, hj, rfl⟩)))
  have happ2 : ∀ j : M, j ∈ₘ k → (reassembleZ k rem x_pre w_up ⬝ₘ succOrdM (doubleM j)) = (w_up ⬝ₘ j) := fun j hj =>
    appM_eq_of_mem hfn (mem_unionM.mpr (Or.inr (mem_unionM.mpr (Or.inl ((mem_imageM _).mpr ⟨j, hj, rfl⟩)))))
  have happ3 : ∀ r : M, r ∈ₘ doubleM rem → (reassembleZ k rem x_pre w_up ⬝ₘ addM (doubleM k) r) = (w_up ⬝ₘ addM k r) := fun r hr =>
    appM_eq_of_mem hfn (mem_unionM.mpr (Or.inr (mem_unionM.mpr (Or.inr ((mem_imageM _).mpr ⟨r, hr, rfl⟩)))))
  refine ⟨mem_incTuplesM.mpr ⟨hfn, fun i₁ i₂ hi₁ hi₂ hlt => ?_⟩, happ1, happ2, happ3⟩
  have h2m_om := doubleM_mem_omegaM (hsum ▸ addM_mem_omegaM hk hrem)
  have hi₁_om := omegaM_isOrdinal.1 _ h2m_om i₁ hi₁
  have hi₂_om := omegaM_isOrdinal.1 _ h2m_om i₂ hi₂
  have hord_trans : ∀ a b c : M, c ∈ₘ A → a ∈ₘ b → b ∈ₘ c → a ∈ₘ c := fun a b c hc hab hbc =>
    (hA_ord c hc).1 b hbc a hab
  by_cases h2lt : i₂ ∈ₘ doubleM k
  · have h1lt : i₁ ∈ₘ doubleM k := (isOrdinalM_mem omegaM_isOrdinal h2k_om).1 i₂ h2lt i₁ hlt
    rcases mem_doubleM_cases hk h1lt with ⟨j₁, hj₁k, rfl | rfl⟩ <;>
    rcases mem_doubleM_cases hk h2lt with ⟨j₂, hj₂k, rfl | rfl⟩
    · rw [happ1 j₁ hj₁k, happ1 j₂ hj₂k]
      have hj₁₂ : j₁ ∈ₘ j₂ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₁ hj₁k))
            (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₂ hj₂k)) with h | rfl | h
        · exact h
        · exact (mem_irreflM _ hlt).elim
        · exact (mem_asymmM hlt (doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j₂ hj₂k) (omegaM_isOrdinal.1 k hk j₁ hj₁k) h)).elim
      exact hord_trans _ _ _ (appM_mem hx_fn hj₂k) (hinter j₁ hj₁k).1 ((hinter j₂ hj₂k).2 j₁ hj₁₂)
    · rw [happ1 j₁ hj₁k, happ2 j₂ hj₂k]
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₁ hj₁k))
          (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₂ hj₂k)) with h | rfl | h
      · exact hord_trans _ _ _ (appM_mem hw_fn ((addM_le_right hk h2rem_om) j₂ hj₂k)) (hinter j₁ hj₁k).1
          ((mem_incTuplesM.mp hw_inc).2 j₁ j₂ ((addM_le_right hk h2rem_om) j₁ hj₁k) ((addM_le_right hk h2rem_om) j₂ hj₂k) h)
      · exact (hinter j₁ hj₁k).1
      · have hbad := succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j₂ hj₂k) (omegaM_isOrdinal.1 k hk j₁ hj₁k) h
        exact (mem_asymmM hlt hbad).elim
    · rw [happ2 j₁ hj₁k, happ1 j₂ hj₂k]
      have hj₁₂ : j₁ ∈ₘ j₂ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₁ hj₁k))
            (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₂ hj₂k)) with h | rfl | h
        · exact h
        · exact (mem_asymmM hlt (mem_succOrdM.mpr (Or.inl rfl))).elim
        · exact (mem_asymmM hlt (mem_succOrdM.mpr (Or.inr (doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j₂ hj₂k) (omegaM_isOrdinal.1 k hk j₁ hj₁k) h)))).elim
      exact (hinter j₂ hj₂k).2 j₁ hj₁₂
    · rw [happ2 j₁ hj₁k, happ2 j₂ hj₂k]
      have hj₁₂ : j₁ ∈ₘ j₂ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₁ hj₁k))
            (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk j₂ hj₂k)) with h | rfl | h
        · exact h
        · exact (mem_irreflM _ hlt).elim
        · exact (mem_asymmM hlt (mem_succOrdM.mpr (Or.inr (succ_doubleM_lt_doubleM_of_lt (omegaM_isOrdinal.1 k hk j₂ hj₂k) (omegaM_isOrdinal.1 k hk j₁ hj₁k) h)))).elim
      exact (mem_incTuplesM.mp hw_inc).2 j₁ j₂ ((addM_le_right hk h2rem_om) j₁ hj₁k) ((addM_le_right hk h2rem_om) j₂ hj₂k) hj₁₂
  · have h2k_le_2 : doubleM k ⊆ₘ i₂ := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h2k_om) (isOrdinalM_mem omegaM_isOrdinal hi₂_om) with h | h | h
      · exact (isOrdinalM_mem omegaM_isOrdinal hi₂_om).1 _ h
      · rw [h]; exact subM_refl _
      · exact (h2lt h).elim
    obtain ⟨r₂, hr₂o, rfl⟩ := exists_addM_eq h2k_om hi₂_om h2k_le_2
    have hr₂_lt : r₂ ∈ₘ doubleM rem := by
      rw [h2m] at hi₂
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hr₂o) (isOrdinalM_mem omegaM_isOrdinal h2rem_om) with h | h | h
      · exact h
      · exact (mem_irreflM _ (h ▸ hi₂)).elim
      · exact (mem_asymmM hi₂ (addM_lt_addM_left h2k_om h2rem_om hr₂o h)).elim
    rw [happ3 r₂ hr₂_lt]
    by_cases h1lt : i₁ ∈ₘ doubleM k
    · rcases mem_doubleM_cases hk h1lt with ⟨j₁, hj₁k, rfl | rfl⟩
      · rw [happ1 j₁ hj₁k]
        have hj₁_lt : j₁ ∈ₘ addM k r₂ := (addM_le_right hk hr₂o) j₁ hj₁k
        exact hord_trans _ _ _ (appM_mem hw_fn (addM_lt_addM_left hk hr₂o h2rem_om hr₂_lt)) (hinter j₁ hj₁k).1
          ((mem_incTuplesM.mp hw_inc).2 j₁ (addM k r₂) ((addM_le_right hk h2rem_om) j₁ hj₁k) (addM_lt_addM_left hk hr₂o h2rem_om hr₂_lt) hj₁_lt)
      · rw [happ2 j₁ hj₁k]
        have hj₁_lt : j₁ ∈ₘ addM k r₂ := (addM_le_right hk hr₂o) j₁ hj₁k
        exact (mem_incTuplesM.mp hw_inc).2 j₁ (addM k r₂) ((addM_le_right hk h2rem_om) j₁ hj₁k) (addM_lt_addM_left hk hr₂o h2rem_om hr₂_lt) hj₁_lt
    · have h2k_le_1 : doubleM k ⊆ₘ i₁ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal h2k_om) (isOrdinalM_mem omegaM_isOrdinal hi₁_om) with h | h | h
        · exact (isOrdinalM_mem omegaM_isOrdinal hi₁_om).1 _ h
        · rw [h]; exact subM_refl _
        · exact (h1lt h).elim
      obtain ⟨r₁, hr₁o, rfl⟩ := exists_addM_eq h2k_om hi₁_om h2k_le_1
      have hr₁₂ : r₁ ∈ₘ r₂ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hr₁o) (isOrdinalM_mem omegaM_isOrdinal hr₂o) with h | rfl | h
        · exact h
        · exact (mem_irreflM _ hlt).elim
        · exact (mem_asymmM hlt (addM_lt_addM_left h2k_om hr₂o hr₁o h)).elim
      have hr₁_lt : r₁ ∈ₘ doubleM rem := (isOrdinalM_mem omegaM_isOrdinal h2rem_om).1 r₂ hr₂_lt r₁ hr₁₂
      rw [happ3 r₁ hr₁_lt]
      exact (mem_incTuplesM.mp hw_inc).2 (addM k r₁) (addM k r₂)
        (addM_lt_addM_left hk hr₁o h2rem_om hr₁_lt) (addM_lt_addM_left hk hr₂o h2rem_om hr₂_lt)
        (addM_lt_addM_left hk hr₁o hr₂o hr₁₂)

/-- Restricting a Levy condition `c ∈ Col(lam, <γ)` to `x ×ₘ lam` (for `lam ∈ₘ x ∈ₘ γ` with
`x` strongly inaccessible) yields a Levy condition in `Col(lam, <x)`. -/
lemma levyCond_restrict_below {lam x γ c : M} (hlam : IsInfCardinalM lam)
    (hx : IsStronglyInaccessibleM x) (_hγ : IsOrdinalM γ) (_hxγ : x ∈ₘ γ)
    (hc : IsLevyCond lam γ c) :
    IsLevyCond lam x (restrictM c (x ×ₘ lam)) := by
  let c' := restrictM c (x ×ₘ lam)
  have hdom_sub : domM c' ⊆ₘ domM c := fun a ha => by
    rcases mem_domM.mp ha with ⟨b, hb⟩; exact mem_domM.mpr ⟨b, (mem_restrictM.mp hb).1⟩
  have hdom_x : domM c' ⊆ₘ (x ×ₘ lam) := fun a ha => by
    rcases mem_domM.mp ha with ⟨b, hb⟩
    rcases mem_restrictM.mp hb with ⟨_, a', ha', _, heq⟩
    exact (opairM_inj heq).1 ▸ ha'
  have hfn : IsFuncM c' (domM c') x := by
    refine ⟨fun z hz => ?_, fun a ha => ?_⟩
    · rcases mem_restrictM.mp hz with ⟨hzc, a, ha, b, rfl⟩
      rcases mem_prodM.mp ha with ⟨α, hαx, ξ, hξ, rfl⟩
      have hb_eq : (c ⬝ₘ opairM α ξ) = b := appM_eq_of_mem hc.1 hzc
      have hb_x : b ∈ₘ x := by
        rcases hc.2.2.2 α ξ (mem_domM.mpr ⟨b, hzc⟩) with ⟨rfl, hb0⟩ | ⟨_, hlt⟩
        · rw [← hb_eq, hb0]; exact hαx
        · exact hx.1.1.1.1.1 α hαx b (hb_eq ▸ hlt)
      exact mem_prodM.mpr ⟨opairM α ξ, mem_domM.mpr ⟨b, hz⟩, b, hb_x, rfl⟩
    · rcases mem_domM.mp ha with ⟨b, hb⟩
      have hbc : opairM a b ∈ₘ c := (mem_restrictM.mp hb).1
      rcases mem_prodM.mp (hdom_x a ha) with ⟨α, hαx, ξ, _, rfl⟩
      have hb_eq : (c ⬝ₘ opairM α ξ) = b := appM_eq_of_mem hc.1 hbc
      have hb_x : b ∈ₘ x := by
        rcases hc.2.2.2 α ξ (mem_domM.mpr ⟨b, hbc⟩) with ⟨rfl, hb0⟩ | ⟨_, hlt⟩
        · rw [← hb_eq, hb0]; exact hαx
        · exact hx.1.1.1.1.1 α hαx b (hb_eq ▸ hlt)
      obtain ⟨b0, _, hmem0, huniq⟩ := hc.1.2 (opairM α ξ) (hdom_sub _ ha)
      have hbeq : b = b0 := huniq b hbc
      exact ⟨b, hb_x, hb, fun b' hb' => (huniq b' (mem_restrictM.mp hb').1).trans hbeq.symm⟩
  refine ⟨hfn, hdom_x, cardLtM_of_le_cardLtM hlam (cardLeM_of_subM hdom_sub) hc.2.2.1, fun α ξ ha => ?_⟩
  have hval : (c' ⬝ₘ opairM α ξ) = (c ⬝ₘ opairM α ξ) :=
    (appM_eq_of_mem hc.1 (mem_restrictM.mp (opairM_appM_mem hfn ha)).1).symm
  rw [hval]; exact hc.2.2.2 α ξ (hdom_sub _ ha)

/-- Any Levy condition `c ∈ Col(lam, <x)` is automatically in `Col(lam, <γ)` for `x ∈ₘ γ`! -/
lemma levyCond_lift_above {lam x γ c : M} (hγ : IsOrdinalM γ) (hxγ : x ∈ₘ γ)
    (hc : IsLevyCond lam x c) : IsLevyCond lam γ c := by
  have hx_sub_γ : x ⊆ₘ γ := hγ.1 x hxγ
  exact ⟨isFuncM_cod_mono hc.1 hx_sub_γ, fun a ha => by
    rcases mem_prodM.mp (hc.2.1 a ha) with ⟨α, hαx, ξ, hξ, rfl⟩
    exact mem_prodM.mpr ⟨α, hx_sub_γ α hαx, ξ, hξ, rfl⟩, hc.2.2.1, hc.2.2.2⟩

/-- Every tuple `γx ∈ incTuplesM (succOrdM k) E` (`E ∈ₘ U`) has an extension
`w_up ∈ incTuplesM n E` for any `n ∈ₘ ωₘ` with `succOrdM k ⊆ₘ n`. -/
lemma exists_incTuple_ext {κ U E : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ)
    (hU : IsNormalUltrafilterM κ U) (hEU : E ∈ₘ U) :
    ∀ n : M, n ∈ₘ omegaM M → ∀ k γ : M, k ∈ₘ omegaM M → k ⊆ₘ n → γ ∈ₘ incTuplesM k E →
      ∃ w : M, w ∈ₘ incTuplesM n E ∧ restrictM w k = γ := by
  have hκ_inacc := measurable_isStronglyInaccessible ⟨hκ, hωκ, U, hU.1⟩
  have hP : Def1 M (fun n => ∀ k γ : M, k ∈ₘ omegaM M → k ⊆ₘ n → γ ∈ₘ incTuplesM k E →
      ∃ w : M, w ∈ₘ incTuplesM n E ∧ restrictM w k = γ) := by
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ incTuplesM (xs 0) E ∧ restrictM (xs 3) (xs 1) = xs 2) := by
      have hm : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ incTuplesM (xs 0) E) := by
        have h5 : Definable M (fun xs : Fin 5 → M => incTuplesM (xs 0) E = xs 4 ∧ xs 3 ∈ₘ xs 4) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4]) (DefFn2.fix_right defFn2_incTuplesM E))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) Def2.mem))
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact hm.and (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 1, 2]) defFn2_restrictM))
    have h3 : Def3 M (fun n k γ => (k ∈ₘ omegaM M ∧ k ⊆ₘ n ∧ γ ∈ₘ incTuplesM k E) →
        ∃ w : M, w ∈ₘ incTuplesM n E ∧ restrictM w k = γ) := by
      have hmγ : Def3 M (fun _ k γ => γ ∈ₘ incTuplesM k E) := by
        have h4' : Definable M (fun xs : Fin 4 → M => incTuplesM (xs 1) E = xs 3 ∧ xs 2 ∈ₘ xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) (DefFn2.fix_right defFn2_incTuplesM E))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3]) Def2.mem))
        exact (Definable.ex h4').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact ((Def3.of_def1_1 (Def1.mem_const (omegaM M))).and ((Def3.of_def2_01 def2_subM.swap).and hmγ)).imp
        ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Definable.all (Definable.all h3)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h k γ h1 h2 h3 => h k γ ⟨h1, h2, h3⟩, fun h k γ ⟨h1, h2, h3⟩ => h k γ h1 h2 h3⟩
  refine omegaM_ind hP ?_ ?_
  · intro k γ _ hk0 hγ
    have hk_eq : k = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM _ (hk0 z hz)
    rw [hk_eq] at hγ ⊢
    refine ⟨γ, hγ, func_extM (isFuncM_restrict (mem_incTuplesM.mp hγ).1 (subM_refl _)) (mem_incTuplesM.mp hγ).1
      fun _ h => (notMem_emptyM _ h).elim⟩
  · intro n hn ih k γ hk hksn hγ
    rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hk) (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hn))).mp hksn with hlt | heq
    · have hkn : k ⊆ₘ n := by
        rcases mem_succOrdM.mp hlt with rfl | h'
        · exact subM_refl _
        · exact (isOrdinalM_mem omegaM_isOrdinal hn).1 _ h'
      obtain ⟨w₀, hw₀, hres₀⟩ := ih k γ hk hkn hγ
      have hran_fin : ranM w₀ ∈ₘ finSubM κ := mem_finSubM.mpr
        ⟨fun y hy => by rcases mem_ranM.mp hy with ⟨j, hj⟩; exact hU.1.1 E hEU y (opairM_mem_prodM.mp ((mem_incTuplesM.mp hw₀).1.1 _ hj)).2,
         by
           have hle : CardLeM (ranM w₀) n := cardLeM_of_surj (isFuncM_to_ranM (mem_incTuplesM.mp hw₀).1) fun y hy => by
             rcases mem_ranM.mp hy with ⟨j, hj⟩
             exact ⟨j, (opairM_mem_prodM.mp ((mem_incTuplesM.mp hw₀).1.1 _ hj)).1, appM_eq_of_mem (isFuncM_to_ranM (mem_incTuplesM.mp hw₀).1) hj⟩
           have hc_le : cardM (ranM w₀) ⊆ₘ n := subM_trans (cardM_le_iff.mpr hle) (cardM_sub_ord (isOrdinalM_mem omegaM_isOrdinal hn))
           exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
             rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp hc_le with h | h
             · exact omegaM_isOrdinal.1 _ hn _ h
             · exact h ▸ hn)⟩
      have hsb_lt : strictBoundM (ranM w₀) ∈ₘ κ := strictBoundM_mem_regular hκ_inacc.1 hran_fin
      obtain ⟨α, hα⟩ := nonempty_of_mem_U hU.1 (inter_mem_U hκ hU.1 hEU (tail_mem_U hκ hU.1 hsb_lt))
      obtain ⟨hαE, hαt⟩ := mem_interM.mp hα
      have hgt : ∀ j : M, j ∈ₘ n → (w₀ ⬝ₘ j) ∈ₘ α := fun j hj =>
        lt_of_mem_sdiff_strictBoundM hκ.1.1 (mem_finSubM.mp hran_fin).1 (mem_ranM.mpr ⟨j, opairM_appM_mem (mem_incTuplesM.mp hw₀).1 hj⟩) hαt
      refine ⟨snocSeqM n w₀ α, mem_incTuplesM.mpr (snocSeqM_strictInc hn (mem_incTuplesM.mp hw₀) hαE hgt), ?_⟩
      have hsn_fn := snocSeqM_isFuncM hn (mem_incTuplesM.mp hw₀).1 hαE
      refine func_extM (isFuncM_restrict hsn_fn (fun z hz => mem_succOrdM.mpr (Or.inr (hkn z hz)))) (mem_incTuplesM.mp hγ).1 fun j hj => ?_
      rw [appM_restrict hsn_fn (fun z hz => mem_succOrdM.mpr (Or.inr (hkn z hz))) hj,
          appM_snocSeqM_lt hn (mem_incTuplesM.mp hw₀).1 hαE (hkn j hj),
          ← appM_restrict (mem_incTuplesM.mp hw₀).1 hkn hj, hres₀]
    · rw [heq] at hγ ⊢
      exact ⟨γ, hγ, func_extM (isFuncM_restrict (mem_incTuplesM.mp hγ).1 (subM_refl _)) (mem_incTuplesM.mp hγ).1 fun j hj =>
        appM_restrict (mem_incTuplesM.mp hγ).1 (subM_refl _) hj⟩

/-! ### 2. Backward-Induction Invariant `BackInv` and `koepke_stage_step` -/

/-- Backward-induction invariant at stage `m` and level `k ∈ₘ succOrdM (succOrdM m)`:
the upper coordinates `j` (`k ⊆ₘ j ∈ₘ succOrdM m`) have stabilized `r_tail ⬝ₘ j` and `b_tail ⬝ₘ j`
on `E ∈ₘ U` (`E ⊆ₘ A_prev`), and every lower `(u, v_low)` extends to decide all `2^{m+1}` subsets. -/
def BackInv (κ U d_lam m A_prev u_prev r_prev b_prev : M) (ℙ_base : ForcingPoset M)
    (DecM : M → M) (k E r_tail b_tail : M) : Prop :=
  E ∈ₘ U ∧ E ⊆ₘ A_prev ∧
  (∀ j : M, j ∈ₘ succOrdM m → ¬ (j ∈ₘ k) →
    (∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) E →
      ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((r_tail ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
      ((b_prev ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((b_tail ⬝ₘ j) ⬝ₘ γx) ∧
      restrictM ((b_tail ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((r_tail ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
      ∀ γj : M, γj ∈ₘ E → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((b_tail ⬝ₘ j) ⬝ₘ γx))) ∧
  (∀ z u v_low : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) E →
    u ∈ₘ ℙ_base.P → ple ℙ_base u u_prev →
    IsTailCond κ d_lam k (gProj m z) v_low →
    (∀ j : M, j ∈ₘ k → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) ⊆ₘ (v_low ⬝ₘ j)) →
    ∃ u' v_low' tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
      IsTailCond κ d_lam k (gProj m z) v_low' ∧
      (∀ j : M, j ∈ₘ k → (v_low ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
      IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
      ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
        opairM (opairM (subImgM z I) (opairM u' (glueTail k m v_low' b_tail z))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m z))

/-- Definability of `fun k => ∃ E r_tail b_tail, BackInv ... k E r_tail b_tail`. -/
lemma def1_exists_backInv (κ U d_lam m A_prev u_prev r_prev b_prev : M) (ℙ_base : ForcingPoset M)
    {DecM : M → M} (hDecM_def : DefFn1 M DecM) :
    Def1 M (fun k => ∃ E r_tail b_tail : M, BackInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base DecM k E r_tail b_tail) := by
  -- Build each conjunct on `(k, E, r_tail, b_tail)` (`Fin 4 → M`)!
  have h1 : Definable M (fun xs : Fin 4 → M => xs 1 ∈ₘ U ∧ xs 1 ⊆ₘ A_prev) :=
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.mem_const U))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.of_def2_right A_prev def2_subM)))
  -- Conjunct 2 (`GoodRB`) on `Fin 4`: `0=k, 1=E, 2=r_tail, 3=b_tail`, inner `4=j, 5=γx`:
  have h2 : Definable M (fun xs : Fin 4 → M =>
      ∀ j : M, j ∈ₘ succOrdM m → ¬ (j ∈ₘ xs 0) →
        ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM j) (xs 1) →
          ((r_prev ⬝ₘ j) ⬝ₘ restrictM γx j) ⊆ₘ ((xs 2 ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ((b_prev ⬝ₘ j) ⬝ₘ γx) ⊆ₘ ((xs 3 ⬝ₘ j) ⬝ₘ γx) ∧
          restrictM ((xs 3 ⬝ₘ j) ⬝ₘ γx) ((γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) = ((xs 2 ⬝ₘ j) ⬝ₘ restrictM γx j) ∧
          ∀ γj : M, γj ∈ₘ xs 1 → (γx ⬝ₘ j) ∈ₘ γj → IsLevyCond (lamTail d_lam γx j) γj ((xs 3 ⬝ₘ j) ⬝ₘ γx)) := by
    have h6_mem : Definable M (fun xs : Fin 6 → M => xs 5 ∈ₘ incTuplesM (succOrdM (xs 4)) (xs 1)) := by
      have h8 : Definable M (fun xs : Fin 8 → M => (succOrdM (xs 4) = xs 6 ∧ incTuplesM (xs 6) (xs 1) = xs 7) ∧ xs 5 ∈ₘ xs 7) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 6]) defFn1_succOrdM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 1, 7]) defFn2_incTuplesM))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 7]) Def2.mem))
      have h7 : Definable M (fun xs : Fin 7 → M => succOrdM (xs 4) = xs 6 ∧ xs 5 ∈ₘ incTuplesM (xs 6) (xs 1)) :=
        (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    -- Helper: `(f ⬝ₘ j) ⬝ₘ x = v` is `Def3 M` (actually `Def4` on `(f, j, x, v)`)!
    have happ2 : Definable M (fun xs : Fin 4 → M => ((xs 0 ⬝ₘ xs 1) ⬝ₘ xs 2) = xs 3) := by
      have h5 : Definable M (fun xs : Fin 5 → M => (xs 0 ⬝ₘ xs 1) = xs 4 ∧ (xs 4 ⬝ₘ xs 2) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1, 4]) defFn2_appM)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 2, 3]) defFn2_appM))
      exact (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h6_rsub : Definable M (fun xs : Fin 6 → M => ((r_prev ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4)) ⊆ₘ ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4))) := by
      have h9 : Definable M (fun xs : Fin 9 → M =>
          ((restrictM (xs 5) (xs 4) = xs 6 ∧ ((r_prev ⬝ₘ xs 4) ⬝ₘ xs 6) = xs 7) ∧ ((xs 2 ⬝ₘ xs 4) ⬝ₘ xs 6) = xs 8) ∧ xs 7 ⊆ₘ xs 8) := by
        have hrp : Definable M (fun xs : Fin 9 → M => ((r_prev ⬝ₘ xs 4) ⬝ₘ xs 6) = xs 7) := by
          have h10 : Definable M (fun xs : Fin 10 → M => xs 9 = r_prev ∧ ((xs 9 ⬝ₘ xs 4) ⬝ₘ xs 6) = xs 7) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![9]) (Def1.eq_const r_prev))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![9, 4, 6, 7]) happ2))
          exact (Definable.ex h10).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 4, 6]) defFn2_restrictM)).and hrp).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 6, 8]) happ2))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 8]) def2_subM))
      have h8 : Definable M (fun xs : Fin 8 → M =>
          (restrictM (xs 5) (xs 4) = xs 6 ∧ ((r_prev ⬝ₘ xs 4) ⬝ₘ xs 6) = xs 7) ∧ xs 7 ⊆ₘ ((xs 2 ⬝ₘ xs 4) ⬝ₘ xs 6)) :=
        (Definable.ex h9).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h7 : Definable M (fun xs : Fin 7 → M =>
          restrictM (xs 5) (xs 4) = xs 6 ∧ ((r_prev ⬝ₘ xs 4) ⬝ₘ xs 6) ⊆ₘ ((xs 2 ⬝ₘ xs 4) ⬝ₘ xs 6)) :=
        (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h6_bsub : Definable M (fun xs : Fin 6 → M => ((b_prev ⬝ₘ xs 4) ⬝ₘ xs 5) ⊆ₘ ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5)) := by
      have h8 : Definable M (fun xs : Fin 8 → M =>
          (((b_prev ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6 ∧ ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 7) ∧ xs 6 ⊆ₘ xs 7) := by
        have hbp : Definable M (fun xs : Fin 8 → M => ((b_prev ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6) := by
          have h9 : Definable M (fun xs : Fin 9 → M => xs 8 = b_prev ∧ ((xs 8 ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![8]) (Def1.eq_const b_prev))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![8, 4, 5, 6]) happ2))
          exact (Definable.ex h9).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (hbp.and (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 5, 7]) happ2))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 7]) def2_subM))
      have h7 : Definable M (fun xs : Fin 7 → M => ((b_prev ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6 ∧ xs 6 ⊆ₘ ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5)) :=
        (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h6_req : Definable M (fun xs : Fin 6 → M =>
        restrictM ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) ((xs 5 ⬝ₘ xs 4) ×ₘ lamTail d_lam (xs 5) (xs 4)) = ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4))) := by
      -- Factor via `DefFn2` `boxOf γx j := (γx ⬝ₘ j) ×ₘ lamTail d_lam γx j`!
      have hbox : DefFn2 M (fun γx j => (γx ⬝ₘ j) ×ₘ lamTail d_lam γx j) := by
        have h5 : Definable M (fun ys : Fin 5 → M => ((ys 0 ⬝ₘ ys 1) = ys 3 ∧ lamTail d_lam (ys 0) (ys 1) = ys 4) ∧ (ys 3 ×ₘ ys 4) = ys 2) :=
          ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 1, 3]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 1, 4]) (defFn2_lamTail d_lam)))).and
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![3, 4, 2]) defFn2_prodM))
        have h4 : Definable M (fun ys : Fin 4 → M => (ys 0 ⬝ₘ ys 1) = ys 3 ∧ (ys 3 ×ₘ lamTail d_lam (ys 0) (ys 1)) = ys 2) :=
          (Definable.ex h5).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
        exact (Definable.ex h4).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
      have h10 : Definable M (fun xs : Fin 10 → M =>
          ((((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6 ∧ ((xs 5 ⬝ₘ xs 4) ×ₘ lamTail d_lam (xs 5) (xs 4)) = xs 7) ∧
           (restrictM (xs 5) (xs 4) = xs 8 ∧ ((xs 2 ⬝ₘ xs 4) ⬝ₘ xs 8) = xs 9)) ∧ restrictM (xs 6) (xs 7) = xs 9) :=
        ((((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 5, 6]) happ2)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 4, 7]) hbox))).and
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 4, 8]) defFn2_restrictM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 4, 8, 9]) happ2)))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 7, 9]) defFn2_restrictM)))
      have h9 : Definable M (fun xs : Fin 9 → M =>
          (((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6 ∧ ((xs 5 ⬝ₘ xs 4) ×ₘ lamTail d_lam (xs 5) (xs 4)) = xs 7) ∧
          (restrictM (xs 5) (xs 4) = xs 8 ∧ restrictM (xs 6) (xs 7) = ((xs 2 ⬝ₘ xs 4) ⬝ₘ xs 8))) :=
        (Definable.ex h10).iff_of_equiv fun xs => by
          simp [Fin.snoc]
          exact and_congr_right fun _ => and_congr_right fun _ => eq_comm
      have h8 : Definable M (fun xs : Fin 8 → M =>
          (((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6 ∧ ((xs 5 ⬝ₘ xs 4) ×ₘ lamTail d_lam (xs 5) (xs 4)) = xs 7) ∧
          restrictM (xs 6) (xs 7) = ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4))) :=
        (Definable.ex h9).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h7 : Definable M (fun xs : Fin 7 → M =>
          ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 6 ∧
          restrictM (xs 6) ((xs 5 ⬝ₘ xs 4) ×ₘ lamTail d_lam (xs 5) (xs 4)) = ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4))) :=
        (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      exact (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have h6_levy : Definable M (fun xs : Fin 6 → M =>
        ∀ γj : M, γj ∈ₘ xs 1 → (xs 5 ⬝ₘ xs 4) ∈ₘ γj → IsLevyCond (lamTail d_lam (xs 5) (xs 4)) γj ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5)) := by
      have h7_lt : Definable M (fun xs : Fin 7 → M => (xs 5 ⬝ₘ xs 4) ∈ₘ xs 6) := by
        have h8 : Definable M (fun xs : Fin 8 → M => (xs 5 ⬝ₘ xs 4) = xs 7 ∧ xs 7 ∈ₘ xs 6) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 4, 7]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 6]) Def2.mem))
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h7_lc : Definable M (fun xs : Fin 7 → M => IsLevyCond (lamTail d_lam (xs 5) (xs 4)) (xs 6) ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5)) := by
        have h9 : Definable M (fun xs : Fin 9 → M =>
            (lamTail d_lam (xs 5) (xs 4) = xs 7 ∧ ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) = xs 8) ∧ IsLevyCond (xs 7) (xs 6) (xs 8)) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 4, 7]) (defFn2_lamTail d_lam))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 5, 8]) happ2))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 6, 8]) def3_isLevyCond))
        have h8 : Definable M (fun xs : Fin 8 → M => lamTail d_lam (xs 5) (xs 4) = xs 7 ∧ IsLevyCond (xs 7) (xs 6) ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5)) :=
          (Definable.ex h9).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h7 : Definable M (fun xs : Fin 7 → M => (xs 6 ∈ₘ xs 1 ∧ (xs 5 ⬝ₘ xs 4) ∈ₘ xs 6) →
          IsLevyCond (lamTail d_lam (xs 5) (xs 4)) (xs 6) ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5)) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 1]) Def2.mem)).and h7_lt).imp h7_lc
      exact (Definable.all h7).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h γj h1 h2 => h γj ⟨h1, h2⟩, fun h γj ⟨h1, h2⟩ => h γj h1 h2⟩
    have h6 : Definable M (fun xs : Fin 6 → M =>
        xs 5 ∈ₘ incTuplesM (succOrdM (xs 4)) (xs 1) →
          ((r_prev ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4)) ⊆ₘ ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4)) ∧
          ((b_prev ⬝ₘ xs 4) ⬝ₘ xs 5) ⊆ₘ ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) ∧
          restrictM ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5) ((xs 5 ⬝ₘ xs 4) ×ₘ lamTail d_lam (xs 5) (xs 4)) = ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM (xs 5) (xs 4)) ∧
          ∀ γj : M, γj ∈ₘ xs 1 → (xs 5 ⬝ₘ xs 4) ∈ₘ γj → IsLevyCond (lamTail d_lam (xs 5) (xs 4)) γj ((xs 3 ⬝ₘ xs 4) ⬝ₘ xs 5)) :=
      h6_mem.imp (h6_rsub.and (h6_bsub.and (h6_req.and h6_levy)))
    have h5 : Definable M (fun xs : Fin 5 → M =>
        (xs 4 ∈ₘ succOrdM m ∧ ¬ (xs 4 ∈ₘ xs 0)) →
          ∀ γx : M, γx ∈ₘ incTuplesM (succOrdM (xs 4)) (xs 1) →
            ((r_prev ⬝ₘ xs 4) ⬝ₘ restrictM γx (xs 4)) ⊆ₘ ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM γx (xs 4)) ∧
            ((b_prev ⬝ₘ xs 4) ⬝ₘ γx) ⊆ₘ ((xs 3 ⬝ₘ xs 4) ⬝ₘ γx) ∧
            restrictM ((xs 3 ⬝ₘ xs 4) ⬝ₘ γx) ((γx ⬝ₘ xs 4) ×ₘ lamTail d_lam γx (xs 4)) = ((xs 2 ⬝ₘ xs 4) ⬝ₘ restrictM γx (xs 4)) ∧
            ∀ γj : M, γj ∈ₘ xs 1 → (γx ⬝ₘ xs 4) ∈ₘ γj → IsLevyCond (lamTail d_lam γx (xs 4)) γj ((xs 3 ⬝ₘ xs 4) ⬝ₘ γx)) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const (succOrdM m)))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0]) Def2.mem)).not).imp
        ((Definable.all h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
    exact (Definable.all h5).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h j h1 h2 => h j ⟨h1, h2⟩, fun h j ⟨h1, h2⟩ => h j h1 h2⟩
  -- Conjunct 3 (`GoodDec`) on `Fin 4`: `0=k, 1=E, 2=r_tail, 3=b_tail`, inner `4=z, 5=u, 6=v_low`!
  have h3 : Definable M (fun xs : Fin 4 → M =>
      ∀ z u v_low : M, z ∈ₘ incTuplesM (doubleM (succOrdM m)) (xs 1) →
        u ∈ₘ ℙ_base.P → ple ℙ_base u u_prev →
        IsTailCond κ d_lam (xs 0) (gProj m z) v_low →
        (∀ j : M, j ∈ₘ xs 0 → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)) ⊆ₘ (v_low ⬝ₘ j)) →
        ∃ u' v_low' tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
          IsTailCond κ d_lam (xs 0) (gProj m z) v_low' ∧
          (∀ j : M, j ∈ₘ xs 0 → (v_low ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM z I) (opairM u' (glueTail (xs 0) m v_low' (xs 3) z))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m z)) := by
    -- Helper 3a: `DefFn` for `glueTail k m v_low b_tail z` as `Definable` on `Fin 5 → M` (`0=k, 1=v_low, 2=b_tail, 3=z, 4=res`)!
    have hglue_def : Definable M (fun xs : Fin 5 → M => glueTail (xs 0) m (xs 1) (xs 2) (xs 3) = xs 4) := by
      -- `p ∈ₘ xs 4 ↔ ∃ j ∈ₘ succOrdM m, (j ∈ₘ k ∧ p = opairM j (v_low ⬝ₘ j)) ∨ (¬ j ∈ₘ k ∧ p = opairM j ((b_tail ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)))`!
      have hbr_eq : Definable M (fun ys : Fin 4 → M =>
          ((ys 0 ⬝ₘ ys 2) ⬝ₘ snocSeqM (ys 2) (restrictM (gProj m (ys 1)) (ys 2)) (xProj m (ys 1) ⬝ₘ ys 2)) = ys 3) := by
        -- `0=b_tail, 1=z, 2=j, 3=val`:
        have hsnoc_g : Definable M (fun as : Fin 3 → M => snocSeqM (as 1) (restrictM (gProj m (as 0)) (as 1)) (xProj m (as 0) ⬝ₘ as 1) = as 2) := by
          have h7 : Definable M (fun as : Fin 7 → M =>
              ((gProj m (as 0) = as 3 ∧ xProj m (as 0) = as 4) ∧
               (restrictM (as 3) (as 1) = as 5 ∧ (as 4 ⬝ₘ as 1) = as 6)) ∧
              insertM (opairM (as 1) (as 6)) (as 5) = as 2) := by
            have hins : Definable M (fun as : Fin 7 → M => insertM (opairM (as 1) (as 6)) (as 5) = as 2) := by
              have h8 : Definable M (fun as : Fin 8 → M => opairM (as 1) (as 6) = as 7 ∧ insertM (as 7) (as 5) = as 2) :=
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![1, 6, 7]) defFn2_opairM)).and
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![7, 5, 2]) defFn2_insertM))
              exact (Definable.ex h8).iff_of_equiv fun as => by simp [Fin.snoc]; rfl
            exact (((Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 3]) (defFn1_gProj m))).and
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 4]) (defFn1_xProj m)))).and
              ((Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![3, 1, 5]) defFn2_restrictM)).and
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![4, 1, 6]) defFn2_appM)))).and hins
          have h6 : Definable M (fun as : Fin 6 → M =>
              ((gProj m (as 0) = as 3 ∧ xProj m (as 0) = as 4) ∧ restrictM (as 3) (as 1) = as 5) ∧
              insertM (opairM (as 1) (as 4 ⬝ₘ as 1)) (as 5) = as 2) := (Definable.ex h7).iff_of_equiv fun as => by simp [Fin.snoc]; rfl
          have h5 : Definable M (fun as : Fin 5 → M =>
              (gProj m (as 0) = as 3 ∧ xProj m (as 0) = as 4) ∧
              insertM (opairM (as 1) (as 4 ⬝ₘ as 1)) (restrictM (as 3) (as 1)) = as 2) := (Definable.ex h6).iff_of_equiv fun as => by simp [Fin.snoc]; rfl
          have h4 : Definable M (fun as : Fin 4 → M =>
              gProj m (as 0) = as 3 ∧ insertM (opairM (as 1) (xProj m (as 0) ⬝ₘ as 1)) (restrictM (as 3) (as 1)) = as 2) :=
            (Definable.ex h5).iff_of_equiv fun as => by simp [Fin.snoc]; rfl
          exact (Definable.ex h4).iff_of_equiv fun as => by simp [Fin.snoc]; rfl
        have h6 : Definable M (fun ys : Fin 6 → M =>
            ((ys 0 ⬝ₘ ys 2) = ys 4 ∧ snocSeqM (ys 2) (restrictM (gProj m (ys 1)) (ys 2)) (xProj m (ys 1) ⬝ₘ ys 2) = ys 5) ∧
            (ys 4 ⬝ₘ ys 5) = ys 3) :=
          ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 2, 4]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![1, 2, 5]) hsnoc_g))).and
          (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![4, 5, 3]) defFn2_appM))
        have h5 : Definable M (fun ys : Fin 5 → M =>
            (ys 0 ⬝ₘ ys 2) = ys 4 ∧ (ys 4 ⬝ₘ snocSeqM (ys 2) (restrictM (gProj m (ys 1)) (ys 2)) (xProj m (ys 1) ⬝ₘ ys 2)) = ys 3) :=
          (Definable.ex h6).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
      -- Now characterize `p ∈ₘ xs 4` (`Fin 6`: `0=k, 1=v_low, 2=b_tail, 3=z, 4=res, 5=p`):
      have h7 : Definable M (fun xs : Fin 7 → M =>
          xs 6 ∈ₘ succOrdM m ∧
          ((xs 6 ∈ₘ xs 0 ∧ opairM (xs 6) (xs 1 ⬝ₘ xs 6) = xs 5) ∨
           (¬ (xs 6 ∈ₘ xs 0) ∧ opairM (xs 6) ((xs 2 ⬝ₘ xs 6) ⬝ₘ snocSeqM (xs 6) (restrictM (gProj m (xs 3)) (xs 6)) (xProj m (xs 3) ⬝ₘ xs 6)) = xs 5))) := by
        have hleft : Definable M (fun xs : Fin 7 → M => opairM (xs 6) (xs 1 ⬝ₘ xs 6) = xs 5) := by
          have h8 : Definable M (fun xs : Fin 8 → M => (xs 1 ⬝ₘ xs 6) = xs 7 ∧ opairM (xs 6) (xs 7) = xs 5) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 6, 7]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 7, 5]) defFn2_opairM))
          exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have hright : Definable M (fun xs : Fin 7 → M => opairM (xs 6) ((xs 2 ⬝ₘ xs 6) ⬝ₘ snocSeqM (xs 6) (restrictM (gProj m (xs 3)) (xs 6)) (xProj m (xs 3) ⬝ₘ xs 6)) = xs 5) := by
          have h8 : Definable M (fun xs : Fin 8 → M =>
              ((xs 2 ⬝ₘ xs 6) ⬝ₘ snocSeqM (xs 6) (restrictM (gProj m (xs 3)) (xs 6)) (xProj m (xs 3) ⬝ₘ xs 6)) = xs 7 ∧
              opairM (xs 6) (xs 7) = xs 5) :=
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 6, 7]) hbr_eq)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 7, 5]) defFn2_opairM))
          exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6]) (Def1.mem_const (succOrdM m)))).and
          (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 0]) Def2.mem)).and hleft).or
            (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 0]) Def2.mem)).not).and hright))
      have h6 : Definable M (fun xs : Fin 6 → M =>
          xs 5 ∈ₘ xs 4 ↔ ∃ j : M, j ∈ₘ succOrdM m ∧
            ((j ∈ₘ xs 0 ∧ opairM j (xs 1 ⬝ₘ j) = xs 5) ∨
             (¬ (j ∈ₘ xs 0) ∧ opairM j ((xs 2 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m (xs 3)) j) (xProj m (xs 3) ⬝ₘ j)) = xs 5))) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 4]) Def2.mem)).iff
          ((Definable.ex h7).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      have h5_all : Definable M (fun xs : Fin 5 → M =>
          ∀ p : M, p ∈ₘ xs 4 ↔ ∃ j : M, j ∈ₘ succOrdM m ∧
            ((j ∈ₘ xs 0 ∧ opairM j (xs 1 ⬝ₘ j) = p) ∨
             (¬ (j ∈ₘ xs 0) ∧ opairM j ((xs 2 ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m (xs 3)) j) (xProj m (xs 3) ⬝ₘ j)) = p))) :=
        (Definable.all h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact h5_all.iff_of_equiv fun xs => by
        constructor
        · intro h; apply extM; intro p; rw [glueTail, mem_mkFuncM]
          refine Iff.trans ?_ (h p).symm
          refine exists_congr fun j => and_congr_right fun _ => ?_
          split_ifs with hjk
          · exact ⟨fun e => Or.inl ⟨hjk, e⟩, fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn hjk).elim)⟩
          · exact ⟨fun e => Or.inr ⟨hjk, e⟩, fun h' => h'.elim (fun ⟨hp, _⟩ => (hjk hp).elim) And.right⟩
        · intro heq p; rw [← heq, glueTail, mem_mkFuncM]
          refine exists_congr fun j => and_congr_right fun _ => ?_
          split_ifs with hjk
          · exact ⟨fun e => Or.inl ⟨hjk, e⟩, fun h' => h'.elim And.right (fun ⟨hn, _⟩ => (hn hjk).elim)⟩
          · exact ⟨fun e => Or.inr ⟨hjk, e⟩, fun h' => h'.elim (fun ⟨hp, _⟩ => (hjk hp).elim) And.right⟩
    -- Helper 3b: `IsTailCond κ d_lam k (gProj m z) v` on `Fin 3` (`0=k, 1=z, 2=v`)!
    have htail_g : Definable M (fun xs : Fin 3 → M => IsTailCond κ d_lam (xs 0) (gProj m (xs 1)) (xs 2)) := by
      have h4 : Definable M (fun xs : Fin 4 → M => gProj m (xs 1) = xs 3 ∧ IsTailCond κ d_lam (xs 0) (xs 3) (xs 2)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3]) (defFn1_gProj m))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 3, 2]) (def3_isTailCond κ d_lam)))
      exact (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    -- Helper 3c: `∀ j ∈ₘ k, (v₁ ⬝ₘ j) ⊆ₘ (v₂ ⬝ₘ j)` on `Fin 3` (`0=k, 1=v₁, 2=v₂`)!
    have hvle : Definable M (fun xs : Fin 3 → M => ∀ j : M, j ∈ₘ xs 0 → (xs 1 ⬝ₘ j) ⊆ₘ (xs 2 ⬝ₘ j)) := by
      have h6 : Definable M (fun xs : Fin 6 → M => ((xs 1 ⬝ₘ xs 3) = xs 4 ∧ (xs 2 ⬝ₘ xs 3) = xs 5) ∧ xs 4 ⊆ₘ xs 5) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 3, 4]) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 3, 5]) defFn2_appM))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 5]) def2_subM))
      have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 → (xs 1 ⬝ₘ xs 3) ⊆ₘ (xs 2 ⬝ₘ xs 3)) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 0]) Def2.mem)).imp
          ((Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
      exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    -- Helper 3d: `∀ I ∈ₘ PS, opairM (opairM (subImgM z I) (opairM u' g)) (tt ⬝ₘ I) ∈ₘ DecM (gProj m z)` on `Fin 4` (`0=z, 1=u', 2=g, 3=tt`)!
    have hdec_core : Definable M (fun xs : Fin 4 → M =>
        ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
          opairM (opairM (subImgM (xs 0) I) (opairM (xs 1) (xs 2))) (xs 3 ⬝ₘ I) ∈ₘ DecM (gProj m (xs 0))) := by
      have hdec_z : DefFn1 M (fun z => DecM (gProj m z)) := DefFn1.comp (defFn1_gProj m) hDecM_def
      have h5 : Definable M (fun xs : Fin 5 → M =>
          xs 4 ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 0) (xs 4)) (opairM (xs 1) (xs 2))) (xs 3 ⬝ₘ xs 4) ∈ₘ DecM (gProj m (xs 0))) := by
        have hpairD : Definable M (fun ys : Fin 4 → M => opairM (opairM (ys 0) (ys 1)) (ys 2) ∈ₘ ys 3) := by
          have h6 : Definable M (fun ys : Fin 6 → M => (opairM (ys 0) (ys 1) = ys 4 ∧ opairM (ys 4) (ys 2) = ys 5) ∧ ys 5 ∈ₘ ys 3) :=
            ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![0, 1, 4]) defFn2_opairM)).and
              (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![4, 2, 5]) defFn2_opairM))).and
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![5, 3]) Def2.mem))
          have h5' := (Definable.ex h6).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
          exact (Definable.ex h5').iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
        have h9 : Definable M (fun xs : Fin 9 → M =>
            ((subImgM (xs 0) (xs 4) = xs 5 ∧ opairM (xs 1) (xs 2) = xs 6) ∧
             ((xs 3 ⬝ₘ xs 4) = xs 7 ∧ DecM (gProj m (xs 0)) = xs 8)) ∧
            opairM (opairM (xs 5) (xs 6)) (xs 7) ∈ₘ xs 8) :=
          (((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4, 5]) defFn2_subImgM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 6]) defFn2_opairM))).and
           ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4, 7]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 8]) hdec_z)))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5, 6, 7, 8]) hpairD))
        have h8 : Definable M (fun xs : Fin 8 → M =>
            ((subImgM (xs 0) (xs 4) = xs 5 ∧ opairM (xs 1) (xs 2) = xs 6) ∧ (xs 3 ⬝ₘ xs 4) = xs 7) ∧
            opairM (opairM (xs 5) (xs 6)) (xs 7) ∈ₘ DecM (gProj m (xs 0))) := (Definable.ex h9).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have h7 : Definable M (fun xs : Fin 7 → M =>
            (subImgM (xs 0) (xs 4) = xs 5 ∧ opairM (xs 1) (xs 2) = xs 6) ∧
            opairM (opairM (xs 5) (xs 6)) (xs 3 ⬝ₘ xs 4) ∈ₘ DecM (gProj m (xs 0))) := (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have h6 : Definable M (fun xs : Fin 6 → M =>
            subImgM (xs 0) (xs 4) = xs 5 ∧
            opairM (opairM (xs 5) (opairM (xs 1) (xs 2))) (xs 3 ⬝ₘ xs 4) ∈ₘ DecM (gProj m (xs 0))) := (Definable.ex h7).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4]) (Def1.mem_const (powersetM (succOrdM m))))).imp
          ((Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
      exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    -- Helper 3e: `∃ u' v_low' tt, ...` on `Fin 7` (`0=k, 1=E, 2=r_tail, 3=b_tail, 4=z, 5=u, 6=v_low`)!
    have hex_rhs : Definable M (fun xs : Fin 7 → M =>
        ∃ u' v_low' tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' (xs 5) ∧
          IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) v_low' ∧
          (∀ j : M, j ∈ₘ xs 0 → (xs 6 ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM u' (glueTail (xs 0) m v_low' (xs 3) (xs 4)))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) := by
      -- Vars `7=u', 8=v_low', 9=tt`:
      have h10_dec : Definable M (fun xs : Fin 10 → M =>
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM (xs 7) (glueTail (xs 0) m (xs 8) (xs 3) (xs 4)))) (xs 9 ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) := by
        have h11 : Definable M (fun xs : Fin 11 → M =>
            glueTail (xs 0) m (xs 8) (xs 3) (xs 4) = xs 10 ∧
            ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
              opairM (opairM (subImgM (xs 4) I) (opairM (xs 7) (xs 10))) (xs 9 ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) :=
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 8, 3, 4, 10]) hglue_def)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 7, 10, 9]) hdec_core))
        exact (Definable.ex h11).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
      have hfunc_tt : Def1 M (fun tt => IsFuncM tt (powersetM (succOrdM m)) (natToM M 2)) := by
        have h3' : Definable M (fun ys : Fin 3 → M => (ys 1 = powersetM (succOrdM m) ∧ ys 2 = natToM M 2) ∧ IsFuncM (ys 0) (ys 1) (ys 2)) :=
          ((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const (powersetM (succOrdM m))))).and
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const (natToM M 2))))).and def3_isFuncM
        have h2' := (Definable.ex h3').iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
        exact (Definable.ex h2').iff_of_equiv fun ys => by simp [Fin.snoc]
      have h10 : Definable M (fun xs : Fin 10 → M =>
          xs 7 ∈ₘ ℙ_base.P ∧ ple ℙ_base (xs 7) (xs 5) ∧
          IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) (xs 8) ∧
          (∀ j : M, j ∈ₘ xs 0 → (xs 6 ⬝ₘ j) ⊆ₘ (xs 8 ⬝ₘ j)) ∧
          IsFuncM (xs 9) (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM (xs 7) (glueTail (xs 0) m (xs 8) (xs 3) (xs 4)))) (xs 9 ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7]) (Def1.mem_const ℙ_base.P))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 5]) (def2_ple ℙ_base))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4, 8]) htail_g)).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 6, 8]) hvle)).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![9]) hfunc_tt)).and h10_dec))))
      have h9 : Definable M (fun xs : Fin 9 → M =>
          ∃ tt : M, xs 7 ∈ₘ ℙ_base.P ∧ ple ℙ_base (xs 7) (xs 5) ∧
          IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) (xs 8) ∧
          (∀ j : M, j ∈ₘ xs 0 → (xs 6 ⬝ₘ j) ⊆ₘ (xs 8 ⬝ₘ j)) ∧
          IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM (xs 7) (glueTail (xs 0) m (xs 8) (xs 3) (xs 4)))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) :=
        (Definable.ex h10).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have h8 : Definable M (fun xs : Fin 8 → M =>
          ∃ v_low' tt : M, xs 7 ∈ₘ ℙ_base.P ∧ ple ℙ_base (xs 7) (xs 5) ∧
          IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) v_low' ∧
          (∀ j : M, j ∈ₘ xs 0 → (xs 6 ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM (xs 7) (glueTail (xs 0) m v_low' (xs 3) (xs 4)))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) :=
        (Definable.ex h9).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h8).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    -- Helper 3f: LHS hypotheses on `Fin 7` (`0=k, 1=E, 2=r_tail, 3=b_tail, 4=z, 5=u, 6=v_low`)!
    have hlhs_z : Definable M (fun xs : Fin 7 → M => xs 4 ∈ₘ incTuplesM (doubleM (succOrdM m)) (xs 1)) := by
      have h8 : Definable M (fun xs : Fin 8 → M => incTuplesM (doubleM (succOrdM m)) (xs 1) = xs 7 ∧ xs 4 ∈ₘ xs 7) :=
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 7]) (DefFn2.fix_left defFn2_incTuplesM (doubleM (succOrdM m))))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 7]) Def2.mem))
      exact (Definable.ex h8).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    have hlhs_bp : Definable M (fun xs : Fin 7 → M =>
        ∀ j : M, j ∈ₘ xs 0 → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m (xs 4)) j) (xProj m (xs 4) ⬝ₘ j)) ⊆ₘ (xs 6 ⬝ₘ j)) := by
      -- Express via `glueTail (emptyM M) m (emptyM M) b_prev (xs 4)`!
      have h8 : Definable M (fun xs : Fin 8 → M =>
          glueTail (emptyM M) m (emptyM M) b_prev (xs 4) = xs 7 ∧
          ∀ j : M, j ∈ₘ xs 0 → (xs 7 ⬝ₘ j) ⊆ₘ (xs 6 ⬝ₘ j)) := by
        have hgf : DefFn1 M (fun z => glueTail (emptyM M) m (emptyM M) b_prev z) := by
          have h5 : Definable M (fun ys : Fin 5 → M =>
              ((ys 2 = emptyM M ∧ ys 3 = emptyM M) ∧ ys 4 = b_prev) ∧ glueTail (ys 2) m (ys 3) (ys 4) (ys 0) = ys 1) :=
            (((Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const (emptyM M)))).and
              (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![3]) (Def1.eq_const (emptyM M))))).and
              (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![4]) (Def1.eq_const b_prev)))).and
            (Definable.iff_of_equiv (fun ys => by simp) (Definable.reindex (g := ![2, 3, 4, 0, 1]) hglue_def))
          have h4 := (Definable.ex h5).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
          have h3' := (Definable.ex h4).iff_of_equiv fun ys => by simp [Fin.snoc]; rfl
          exact (Definable.ex h3').iff_of_equiv fun ys => by simp [Fin.snoc]
        exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 7]) hgf)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 7, 6]) hvle))
      -- Wait: `glueTail ∅ₘ m ∅ₘ b_prev z ⬝ₘ j` only equals `(b_prev ⬝ₘ j) ⬝ₘ ...` for `j ∈ₘ succOrdM m`!
      -- Easier: write `snocSeqM j (restrictM (gProj m z) j) (xProj m z ⬝ₘ j)` directly on `Fin 3` (`0=z, 1=j, 2=out`)!
      have hsnoc3 : Definable M (fun as : Fin 3 → M =>
          ((b_prev ⬝ₘ as 1) ⬝ₘ snocSeqM (as 1) (restrictM (gProj m (as 0)) (as 1)) (xProj m (as 0) ⬝ₘ as 1)) = as 2) := by
        have hsnoc_only : Definable M (fun as : Fin 3 → M =>
            snocSeqM (as 1) (restrictM (gProj m (as 0)) (as 1)) (xProj m (as 0) ⬝ₘ as 1) = as 2) := by
          have h7' : Definable M (fun as : Fin 7 → M =>
              ((gProj m (as 0) = as 3 ∧ xProj m (as 0) = as 4) ∧
               (restrictM (as 3) (as 1) = as 5 ∧ (as 4 ⬝ₘ as 1) = as 6)) ∧
              insertM (opairM (as 1) (as 6)) (as 5) = as 2) := by
            have hins : Definable M (fun as : Fin 7 → M => insertM (opairM (as 1) (as 6)) (as 5) = as 2) := by
              have h8' : Definable M (fun as : Fin 8 → M => opairM (as 1) (as 6) = as 7 ∧ insertM (as 7) (as 5) = as 2) :=
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![1, 6, 7]) defFn2_opairM)).and
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![7, 5, 2]) defFn2_insertM))
              exact (Definable.ex h8').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
            exact (((Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 3]) (defFn1_gProj m))).and
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 4]) (defFn1_xProj m)))).and
              ((Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![3, 1, 5]) defFn2_restrictM)).and
                (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![4, 1, 6]) defFn2_appM)))).and hins
          have h6' : Definable M (fun as : Fin 6 → M => ((gProj m (as 0) = as 3 ∧ xProj m (as 0) = as 4) ∧ restrictM (as 3) (as 1) = as 5) ∧ insertM (opairM (as 1) (as 4 ⬝ₘ as 1)) (as 5) = as 2) := (Definable.ex h7').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
          have h5' : Definable M (fun as : Fin 5 → M => (gProj m (as 0) = as 3 ∧ xProj m (as 0) = as 4) ∧ insertM (opairM (as 1) (as 4 ⬝ₘ as 1)) (restrictM (as 3) (as 1)) = as 2) := (Definable.ex h6').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
          have h4' : Definable M (fun as : Fin 4 → M => gProj m (as 0) = as 3 ∧ insertM (opairM (as 1) (xProj m (as 0) ⬝ₘ as 1)) (restrictM (as 3) (as 1)) = as 2) := (Definable.ex h5').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
          exact (Definable.ex h4').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
        have h5' : Definable M (fun as : Fin 5 → M =>
            ((b_prev ⬝ₘ as 1) = as 3 ∧ snocSeqM (as 1) (restrictM (gProj m (as 0)) (as 1)) (xProj m (as 0) ⬝ₘ as 1) = as 4) ∧
            (as 3 ⬝ₘ as 4) = as 2) :=
          ((Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![1, 3]) (DefFn2.fix_left defFn2_appM b_prev))).and
            (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![0, 1, 4]) hsnoc_only))).and
          (Definable.iff_of_equiv (fun as => by simp) (Definable.reindex (g := ![3, 4, 2]) defFn2_appM))
        have h4' : Definable M (fun as : Fin 4 → M => (b_prev ⬝ₘ as 1) = as 3 ∧ (as 3 ⬝ₘ snocSeqM (as 1) (restrictM (gProj m (as 0)) (as 1)) (xProj m (as 0) ⬝ₘ as 1)) = as 2) :=
          (Definable.ex h5').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
        exact (Definable.ex h4').iff_of_equiv fun as => by simp [Fin.snoc]; rfl
      have h8' : Definable M (fun xs : Fin 8 → M =>
          xs 7 ∈ₘ xs 0 → ((b_prev ⬝ₘ xs 7) ⬝ₘ snocSeqM (xs 7) (restrictM (gProj m (xs 4)) (xs 7)) (xProj m (xs 4) ⬝ₘ xs 7)) ⊆ₘ (xs 6 ⬝ₘ xs 7)) := by
        have h10' : Definable M (fun xs : Fin 10 → M =>
            (((b_prev ⬝ₘ xs 7) ⬝ₘ snocSeqM (xs 7) (restrictM (gProj m (xs 4)) (xs 7)) (xProj m (xs 4) ⬝ₘ xs 7)) = xs 8 ∧
             (xs 6 ⬝ₘ xs 7) = xs 9) ∧ xs 8 ⊆ₘ xs 9) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 7, 8]) hsnoc3)).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![6, 7, 9]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![8, 9]) def2_subM))
        have h9' : Definable M (fun xs : Fin 9 → M =>
            ((b_prev ⬝ₘ xs 7) ⬝ₘ snocSeqM (xs 7) (restrictM (gProj m (xs 4)) (xs 7)) (xProj m (xs 4) ⬝ₘ xs 7)) = xs 8 ∧ xs 8 ⊆ₘ (xs 6 ⬝ₘ xs 7)) :=
          (Definable.ex h10').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![7, 0]) Def2.mem)).imp
          ((Definable.ex h9').iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
      exact (Definable.all h8').iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h7 : Definable M (fun xs : Fin 7 → M =>
        ((xs 4 ∈ₘ incTuplesM (doubleM (succOrdM m)) (xs 1) ∧ xs 5 ∈ₘ ℙ_base.P) ∧
         (ple ℙ_base (xs 5) u_prev ∧ (IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) (xs 6) ∧
           ∀ j : M, j ∈ₘ xs 0 → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m (xs 4)) j) (xProj m (xs 4) ⬝ₘ j)) ⊆ₘ (xs 6 ⬝ₘ j)))) →
        ∃ u' v_low' tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' (xs 5) ∧
          IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) v_low' ∧
          (∀ j : M, j ∈ₘ xs 0 → (xs 6 ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM u' (glueTail (xs 0) m v_low' (xs 3) (xs 4)))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) :=
      ((hlhs_z.and (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5]) (Def1.mem_const ℙ_base.P)))).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![5]) (Def1.of_def2_right u_prev (def2_ple ℙ_base)))).and
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 4, 6]) htail_g)).and hlhs_bp))).imp hex_rhs
    have h6 : Definable M (fun xs : Fin 6 → M =>
        ∀ v_low : M, ((xs 4 ∈ₘ incTuplesM (doubleM (succOrdM m)) (xs 1) ∧ xs 5 ∈ₘ ℙ_base.P) ∧
         (ple ℙ_base (xs 5) u_prev ∧ (IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) v_low ∧
           ∀ j : M, j ∈ₘ xs 0 → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m (xs 4)) j) (xProj m (xs 4) ⬝ₘ j)) ⊆ₘ (v_low ⬝ₘ j)))) →
        ∃ u' v_low' tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' (xs 5) ∧
          IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) v_low' ∧
          (∀ j : M, j ∈ₘ xs 0 → (v_low ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM u' (glueTail (xs 0) m v_low' (xs 3) (xs 4)))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) :=
      (Definable.all h7).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h5 : Definable M (fun xs : Fin 5 → M =>
        ∀ u v_low : M, ((xs 4 ∈ₘ incTuplesM (doubleM (succOrdM m)) (xs 1) ∧ u ∈ₘ ℙ_base.P) ∧
         (ple ℙ_base u u_prev ∧ (IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) v_low ∧
           ∀ j : M, j ∈ₘ xs 0 → ((b_prev ⬝ₘ j) ⬝ₘ snocSeqM j (restrictM (gProj m (xs 4)) j) (xProj m (xs 4) ⬝ₘ j)) ⊆ₘ (v_low ⬝ₘ j)))) →
        ∃ u' v_low' tt : M, u' ∈ₘ ℙ_base.P ∧ ple ℙ_base u' u ∧
          IsTailCond κ d_lam (xs 0) (gProj m (xs 4)) v_low' ∧
          (∀ j : M, j ∈ₘ xs 0 → (v_low ⬝ₘ j) ⊆ₘ (v_low' ⬝ₘ j)) ∧
          IsFuncM tt (powersetM (succOrdM m)) (natToM M 2) ∧
          ∀ I : M, I ∈ₘ powersetM (succOrdM m) →
            opairM (opairM (subImgM (xs 4) I) (opairM u' (glueTail (xs 0) m v_low' (xs 3) (xs 4)))) (tt ⬝ₘ I) ∈ₘ DecM (gProj m (xs 4))) :=
      (Definable.all h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Definable.all h5).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h z u v h1 h2 h3 h4 h5 => h z u v ⟨⟨h1, h2⟩, ⟨h3, ⟨h4, h5⟩⟩⟩,
             fun h z u v ⟨⟨h1, h2⟩, ⟨h3, ⟨h4, h5⟩⟩⟩ => h z u v h1 h2 h3 h4 h5⟩
  have h4_all : Definable M (fun xs : Fin 4 → M => BackInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base DecM (xs 0) (xs 1) (xs 2) (xs 3)) :=
    (h1.and (h2.and h3)).iff_of_equiv fun xs => by
      dsimp only [BackInv]
      exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  have h3_ex : Definable M (fun xs : Fin 3 → M => ∃ b_tail : M, BackInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base DecM (xs 0) (xs 1) (xs 2) b_tail) :=
    (Definable.ex h4_all).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h2_ex : Definable M (fun xs : Fin 2 → M => ∃ r_tail b_tail : M, BackInv κ U d_lam m A_prev u_prev r_prev b_prev ℙ_base DecM (xs 0) (xs 1) r_tail b_tail) :=
    (Definable.ex h3_ex).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact (Definable.ex h2_ex).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl

end Collapse
end Erdos623
