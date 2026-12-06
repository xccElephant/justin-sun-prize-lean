/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.IndiscerniblesMain

/-!
# Assembly of `[Sh88]` Claim 2.7 (`measurable_indiscernible_system`)

Assembles the full indiscernible system `(δ, θ, N, h)` from `exists_tagged_closure`,
`exists_hom_regressive_set`, and `exists_omega_blocks`, proving every clause of
`IsIndiscSystemM κ S δ θ N h` (`[Sh88]` Claim 2.7, p. 368).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474

namespace Shelah88

open L_ZFC Model Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Evaluation Sets `evalTM` and Order-Preserving Tuple Embedding -/

lemma def1_evalTM (T A : M) :
    Def1 M (fun x => ∃ p : M, p ∈ₘ T ∧ ∃ t : M, t ∈ₘ incTuplesM (fstM p) A ∧ (sndM p ⬝ₘ t) = x) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 1 ∈ₘ T ∧ incTuplesM (fstM (xs 1)) A = xs 3 ∧ xs 2 ∈ₘ xs 3 ∧ (sndM (xs 1) ⬝ₘ xs 2) = xs 0) := by
    have c1 : Definable M (fun xs : Fin 4 → M => xs 1 ∈ₘ T) :=
      (Def1.mem_const T).reindex (fun _ : Fin 1 => 1)
    have c2 : Definable M (fun xs : Fin 4 → M => incTuplesM (fstM (xs 1)) A = xs 3) := by
      have h5 : Definable M (fun ys : Fin 5 → M => fstM (ys 1) = ys 4 ∧ incTuplesM (ys 4) A = ys 3) :=
        (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
          ((DefFn2.fix_right defFn2_incTuplesM A).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3))
      exact (Definable.ex h5).iff_of_equiv fun xs =>
        ⟨fun ⟨k, h1, h2⟩ => by
           have h1' : fstM (xs 1) = k := h1; have h2' : incTuplesM k A = xs 3 := h2
           rw [h1', h2'],
         fun h => ⟨fstM (xs 1), rfl, h⟩⟩
    have c3 : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ xs 3) := Definable.mem 2 3
    have c4 : Definable M (fun xs : Fin 4 → M => (sndM (xs 1) ⬝ₘ xs 2) = xs 0) := by
      have h5 : Definable M (fun ys : Fin 5 → M => sndM (ys 1) = ys 4 ∧ (ys 4 ⬝ₘ ys 2) = ys 0) :=
        (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
          (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0))
      exact (Definable.ex h5).iff_of_equiv fun xs =>
        ⟨fun ⟨f, h1, h2⟩ => by
           have h1' : sndM (xs 1) = f := h1; have h2' : (f ⬝ₘ xs 2) = xs 0 := h2
           rw [h1', h2'],
         fun h => ⟨sndM (xs 1), rfl, h⟩⟩
    exact c1.and (c2.and (c3.and c4))
  exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs =>
    ⟨fun ⟨p, t, I, h1, h2, h3, h4⟩ => by
       have h1' : p ∈ₘ T := h1; have h2' : incTuplesM (fstM p) A = I := h2
       have h3' : t ∈ₘ I := h3; have h4' : (sndM p ⬝ₘ t) = xs 0 := h4
       exact ⟨p, h1', t, h2' ▸ h3', h4'⟩,
     fun ⟨p, hp, t, ht, heq⟩ => ⟨p, t, incTuplesM (fstM p) A, hp, rfl, ht, heq⟩⟩

/-- `evalTM κ T A` is the set `{ sndM p ⬝ₘ t : p ∈ T, t ∈ incTuplesM (fstM p) A }`. -/
noncomputable def evalTM (κ T A : M) : M :=
  sepM κ (def1_evalTM T A)

lemma mem_evalTM {κ T A x : M} (hT_ops : IsTaggedOpsM κ T) (hA : A ⊆ₘ κ) :
    x ∈ₘ evalTM κ T A ↔ ∃ p : M, p ∈ₘ T ∧ ∃ t : M, t ∈ₘ incTuplesM (fstM p) A ∧ (sndM p ⬝ₘ t) = x := by
  rw [evalTM, mem_sepM]
  constructor
  · exact fun h => h.2
  · rintro ⟨p, hp, t, ht, rfl⟩
    refine ⟨?_, p, hp, t, ht, rfl⟩
    have ht_κ : t ∈ₘ funsM (fstM p) κ := mem_funsM.mpr
      ⟨fun q hq => by
        rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 q hq) with ⟨i, hi, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hi, hA y hy⟩,
       fun i hi => by
        obtain ⟨y, hy, hiy, huniq⟩ := (mem_incTuplesM.mp ht).1.2 i hi
        exact ⟨y, hA y hy, hiy, huniq⟩⟩
    exact appM_mem (hT_ops p hp).2 ht_κ

/-- Embedding a strictly increasing tuple `t : k → κ` into a larger strictly increasing tuple
`w : K → κ` with `ranM t ⊆ ranM w`: rewrites `sndM p ⬝ₘ t` as `sndM p' ⬝ₘ w` for a `p' ∈ T`
of arity `K` (built by composing `p` with projections in `T`). -/
lemma lift_tuple_op {κ T p k K t w : M}
    (_hκ : IsOrdinalM κ) (hT_ops : IsTaggedOpsM κ T)
    (hProj : ∀ m i : M, m ∈ₘ omegaM M → i ∈ₘ m →
      ∃ f : M, opairM m f ∈ₘ T ∧ ∀ u : M, u ∈ₘ funsM m κ → (f ⬝ₘ u) = (u ⬝ₘ i))
    (hComp : ∀ q m fs : M, q ∈ₘ T → m ∈ₘ omegaM M → fs ∈ₘ funsM (fstM q) T →
      (∀ i : M, i ∈ₘ fstM q → fstM (fs ⬝ₘ i) = m) →
      opairM m (tagCompFn κ (fstM q) (sndM q) m fs) ∈ₘ T)
    (hp : p ∈ₘ T) (hk : fstM p = k) (hKω : K ∈ₘ omegaM M)
    (ht : t ∈ₘ incTuplesM k κ) (hw : w ∈ₘ incTuplesM K κ)
    (hsub : ranM t ⊆ₘ ranM w) :
    ∃ p' : M, p' ∈ₘ T ∧ fstM p' = K ∧
      ∀ g : M, IsFuncM g (ranM w) κ →
        (sndM p' ⬝ₘ compM g w K) = (sndM p ⬝ₘ compM g t k) := by
  have hkω : k ∈ₘ omegaM M := hk ▸ (hT_ops p hp).1
  obtain ⟨ht_fn, _⟩ := mem_incTuplesM.mp ht
  obtain ⟨hw_fn, hw_inc⟩ := mem_incTuplesM.mp hw
  -- For each `i ∈ₘ k`, there is a unique `j ∈ₘ K` with `w ⬝ₘ j = t ⬝ₘ i`!
  have hidx_uniq : ∀ i : M, i ∈ₘ k → ∃! j : M, j ∈ₘ K ∧ (w ⬝ₘ j) = (t ⬝ₘ i) := by
    intro i hi
    have hti_ran : (t ⬝ₘ i) ∈ₘ ranM w := hsub _ (mem_ranM.mpr ⟨i, opairM_appM_mem ht_fn hi⟩)
    rcases mem_ranM.mp hti_ran with ⟨j, hjt⟩
    have hjK : j ∈ₘ K := (opairM_mem_prodM.mp (hw_fn.1 _ hjt)).1
    have hwj : (w ⬝ₘ j) = (t ⬝ₘ i) := appM_eq_of_mem hw_fn hjt
    refine ⟨j, ⟨hjK, hwj⟩, fun j' ⟨hj'K, hwj'⟩ => ?_⟩
    rcases ord_trichotomy (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hKω) hj'K)
        (isOrdinalM_mem (isOrdinalM_mem omegaM_isOrdinal hKω) hjK) with hlt | rfl | hgt
    · exact (mem_irreflM _ ((hwj'.trans hwj.symm) ▸ hw_inc j' j hj'K hjK hlt)).elim
    · rfl
    · exact (mem_irreflM _ ((hwj.trans hwj'.symm) ▸ hw_inc j j' hjK hj'K hgt)).elim
  -- For each `i ∈ₘ k`, pick a projection `f ∈ T` of arity `K` at that unique `j`!
  have hproj_rel : Def2 M (fun i q =>
      q ∈ₘ T ∧ fstM q = K ∧ ∃ j : M, j ∈ₘ K ∧ (w ⬝ₘ j) = (t ⬝ₘ i) ∧
        ∀ u : M, u ∈ₘ funsM K κ → (sndM q ⬝ₘ u) = (u ⬝ₘ j)) := by
    have c1 : Def2 M (fun _ q => q ∈ₘ T ∧ fstM q = K) :=
      Def2.of_def1_right ((Def1.mem_const T).and (Def1.comp_fn defFn1_fstM (Def1.eq_const K)))
    have hbody : Definable M (fun xs : Fin 3 → M =>
        -- 0=i, 1=q, 2=j
        xs 2 ∈ₘ K ∧ (w ⬝ₘ xs 2) = (t ⬝ₘ xs 0) ∧
        ∀ u : M, u ∈ₘ funsM K κ → (sndM (xs 1) ⬝ₘ u) = (u ⬝ₘ xs 2)) := by
      have ha : Definable M (fun xs : Fin 3 → M => xs 2 ∈ₘ K) :=
        (Def1.mem_const K).reindex (fun _ : Fin 1 => 2)
      have hb : Definable M (fun xs : Fin 3 → M => (w ⬝ₘ xs 2) = (t ⬝ₘ xs 0)) := by
        have h4 : Definable M (fun ys : Fin 4 → M => (w ⬝ₘ ys 2) = ys 3 ∧ (t ⬝ₘ ys 0) = ys 3) :=
          ((DefFn2.fix_left defFn2_appM w).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
            ((DefFn2.fix_left defFn2_appM t).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3))
        exact (Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨_v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨w ⬝ₘ xs 2, rfl, h.symm⟩⟩
      have hc : Definable M (fun xs : Fin 3 → M => ∀ u : M, u ∈ₘ funsM K κ → (sndM (xs 1) ⬝ₘ u) = (u ⬝ₘ xs 2)) := by
        have h4 : Definable M (fun ys : Fin 4 → M => ys 3 ∈ₘ funsM K κ → (sndM (ys 1) ⬝ₘ ys 3) = (ys 3 ⬝ₘ ys 2)) := by
          have hu : Definable M (fun ys : Fin 4 → M => ys 3 ∈ₘ funsM K κ) :=
            (Def1.mem_const (funsM K κ)).reindex (fun _ : Fin 1 => 3)
          have heq : Definable M (fun ys : Fin 4 → M => (sndM (ys 1) ⬝ₘ ys 3) = (ys 3 ⬝ₘ ys 2)) := by
            have h6 : Definable M (fun zs : Fin 6 → M =>
                sndM (zs 1) = zs 4 ∧ (zs 4 ⬝ₘ zs 3) = zs 5 ∧ (zs 3 ⬝ₘ zs 2) = zs 5) :=
              (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4)).and
                ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5)).and
                  (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5)))
            exact (Definable.ex (Definable.ex h6)).iff_of_equiv fun ys =>
              ⟨fun ⟨f, v, h1, h2, h3⟩ => by
                 have h1' : sndM (ys 1) = f := h1; have h2' : (f ⬝ₘ ys 3) = v := h2; have h3' : (ys 3 ⬝ₘ ys 2) = v := h3
                 rw [h1', h2', h3'],
               fun h => ⟨sndM (ys 1), sndM (ys 1) ⬝ₘ ys 3, rfl, rfl, h.symm⟩⟩
          exact hu.imp heq
        exact Definable.all h4
      exact ha.and (hb.and hc)
    have hex_body : Def2 M (fun i q => ∃ j : M, j ∈ₘ K ∧ (w ⬝ₘ j) = (t ⬝ₘ i) ∧
        ∀ u : M, u ∈ₘ funsM K κ → (sndM q ⬝ₘ u) = (u ⬝ₘ j)) :=
      Definable.ex hbody
    exact (c1.and hex_body).iff_of_equiv fun _ _ => and_assoc
  -- Pick `fs : k → T` via Choice!
  let Wfn : M → M := fun i => sepM T (Def1.of_def2_left i hproj_rel)
  have hWfn_def : DefFn1 M Wfn := by
    have h3 : Def3 M (fun i y q => q ∈ₘ y ↔ q ∈ₘ T ∧
        q ∈ₘ T ∧ fstM q = K ∧ ∃ j : M, j ∈ₘ K ∧ (w ⬝ₘ j) = (t ⬝ₘ i) ∧
          ∀ u : M, u ∈ₘ funsM K κ → (sndM q ⬝ₘ u) = (u ⬝ₘ j)) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const T)).and (Def3.of_def2_02 hproj_rel))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun i y =>
      ⟨fun h => extM fun q => (mem_sepM (Def1.of_def2_left i hproj_rel)).trans (h q).symm,
       fun h q => by rw [← h]; exact mem_sepM (Def1.of_def2_left i hproj_rel)⟩
  let Fam := imageM k hWfn_def
  have hFam_ne : ∀ W : M, W ∈ₘ Fam → ∃ q : M, q ∈ₘ W := fun W hW => by
    rcases (mem_imageM hWfn_def).mp hW with ⟨i, hi, rfl⟩
    obtain ⟨j, ⟨hjK, hwj⟩, _⟩ := hidx_uniq i hi
    obtain ⟨f, hfT, hfapp⟩ := hProj K j hKω hjK
    exact ⟨opairM K f, (mem_sepM _).mpr ⟨hfT, hfT, fstM_opairM K f, j, hjK, hwj, fun u hu => by
      rw [sndM_opairM]; exact hfapp u hu⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
  let fsFn : M → M := fun i => ch ⬝ₘ Wfn i
  have hfsFn_def : DefFn1 M fsFn := DefFn1.comp hWfn_def (DefFn2.fix_left defFn2_appM ch)
  have hfs_range : ∀ i : M, i ∈ₘ k → fsFn i ∈ₘ T := fun i hi =>
    ((mem_sepM _).mp (hch_mem _ ((mem_imageM hWfn_def).mpr ⟨i, hi, rfl⟩))).1
  let fs := mkFuncM k hfsFn_def
  have hfs_funs : fs ∈ₘ funsM (fstM p) T := by rw [hk]; exact mem_funsM.mpr (isFuncM_mkFuncM hfsFn_def hfs_range)
  have hfs_ar : ∀ i : M, i ∈ₘ fstM p → fstM (fs ⬝ₘ i) = K := fun i hi => by
    rw [hk] at hi
    rw [appM_mkFuncM hfsFn_def hfs_range hi]
    exact ((mem_sepM _).mp (hch_mem _ ((mem_imageM hWfn_def).mpr ⟨i, hi, rfl⟩))).2.2.1
  let p' := opairM K (tagCompFn κ (fstM p) (sndM p) K fs)
  have hp'T : p' ∈ₘ T := hComp p K fs hp hKω hfs_funs hfs_ar
  refine ⟨p', hp'T, fstM_opairM _ _, fun g hg => ?_⟩
  rw [sndM_opairM]
  have hw_ran_fn : IsFuncM w K (ranM w) :=
    ⟨fun r hr => by
      rcases mem_prodM.mp (hw_fn.1 r hr) with ⟨j, hj, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hj, mem_ranM.mpr ⟨j, hr⟩⟩,
     fun j hj => by
      obtain ⟨y, _, hjy, huniq⟩ := hw_fn.2 j hj
      exact ⟨y, mem_ranM.mpr ⟨j, hjy⟩, hjy, huniq⟩⟩
  have ht_ran_fn : IsFuncM t k (ranM w) :=
    ⟨fun r hr => by
      rcases mem_prodM.mp (ht_fn.1 r hr) with ⟨i, hi, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, hsub y (mem_ranM.mpr ⟨i, hr⟩)⟩,
     fun i hi => by
      obtain ⟨y, _, hiy, huniq⟩ := ht_fn.2 i hi
      exact ⟨y, hsub y (mem_ranM.mpr ⟨i, hiy⟩), hiy, huniq⟩⟩
  have hgw_fn : IsFuncM (compM g w K) K κ := isFuncM_compM hw_ran_fn hg
  have hgt_fn : IsFuncM (compM g t k) k κ := isFuncM_compM ht_ran_fn hg
  have hspec := tagCompFn_spec (hT_ops p hp).2 fun i hi => by
    have h1 := (hT_ops _ (appM_mem (mem_funsM.mp hfs_funs) hi)).2
    rwa [hfs_ar i hi] at h1
  obtain ⟨u, hu, hu_app, htc_eq⟩ := hspec.2 (compM g w K) (mem_funsM.mpr hgw_fn)
  rw [htc_eq]
  have hu_eq : u = compM g t k := by
    apply func_extM (hk ▸ mem_funsM.mp hu) hgt_fn
    intro i hi
    rw [hu_app i (hk.symm ▸ hi), appM_compM ht_ran_fn hg hi, appM_mkFuncM hfsFn_def hfs_range hi]
    obtain ⟨j, hjK, hwj, hproj_app⟩ := ((mem_sepM _).mp (hch_mem _ ((mem_imageM hWfn_def).mpr ⟨i, hi, rfl⟩))).2.2.2
    rw [hproj_app (compM g w K) (mem_funsM.mpr hgw_fn), appM_compM hw_ran_fn hg hjK, hwj]
  rw [hu_eq]

/-- `evalTM κ T A` is closed under every operation in `T`, contains `ω₁` and `A`, and has cardinality `≤ ω₁`
when `|T| ≤ ω₁` and `|A| ≤ ω₁`. -/
lemma evalTM_props {κ T A : M}
    (hκ : IsInfCardinalM κ) (_hω₁κ : succCardM (omegaM M) ⊆ₘ κ)
    (hT_ops : IsTaggedOpsM κ T) (hT_card : CardLeM T (succCardM (omegaM M)))
    (hProj : ∀ m i : M, m ∈ₘ omegaM M → i ∈ₘ m →
      ∃ f : M, opairM m f ∈ₘ T ∧ ∀ u : M, u ∈ₘ funsM m κ → (f ⬝ₘ u) = (u ⬝ₘ i))
    (hConst : ∀ m γ : M, m ∈ₘ omegaM M → γ ∈ₘ succCardM (omegaM M) →
      ∃ f : M, opairM m f ∈ₘ T ∧ ∀ u : M, u ∈ₘ funsM m κ → (f ⬝ₘ u) = γ)
    (hComp : ∀ q m fs : M, q ∈ₘ T → m ∈ₘ omegaM M → fs ∈ₘ funsM (fstM q) T →
      (∀ i : M, i ∈ₘ fstM q → fstM (fs ⬝ₘ i) = m) →
      opairM m (tagCompFn κ (fstM q) (sndM q) m fs) ∈ₘ T)
    (hA_sub : A ⊆ₘ κ) (hA_card : CardLeM A (succCardM (omegaM M))) :
    succCardM (omegaM M) ⊆ₘ evalTM κ T A ∧
    A ⊆ₘ evalTM κ T A ∧
    CardEqM (evalTM κ T A) (succCardM (omegaM M)) ∧
    (∀ p : M, p ∈ₘ T → ∀ u : M, u ∈ₘ funsM (fstM p) (evalTM κ T A) → (sndM p ⬝ₘ u) ∈ₘ evalTM κ T A) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_inf.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  have hω₁_sub : ω₁ ⊆ₘ evalTM κ T A := fun γ hγ => by
    obtain ⟨f, hfT, hfapp⟩ := hConst (emptyM M) γ (natToM_mem_omegaM 0) hγ
    refine (mem_evalTM hT_ops hA_sub).mpr ⟨opairM (emptyM M) f, hfT, emptyM M, ?_, ?_⟩
    · rw [fstM_opairM]
      exact mem_incTuplesM.mpr ⟨⟨fun q hq => (notMem_emptyM q hq).elim, fun i hi => (notMem_emptyM i hi).elim⟩,
        fun i _ hi => (notMem_emptyM i hi).elim⟩
    · rw [sndM_opairM]
      exact hfapp (emptyM M) (mem_funsM.mpr ⟨fun q hq => (notMem_emptyM q hq).elim, fun i hi => (notMem_emptyM i hi).elim⟩)
  have hA_sub_ev : A ⊆ₘ evalTM κ T A := fun a ha => by
    obtain ⟨f, hfT, hfapp⟩ := hProj (natToM M 1) (emptyM M) (natToM_mem_omegaM 1) (mem_succOrdM.mpr (Or.inl rfl))
    let t := singM (opairM (emptyM M) a)
    have ht_fn : IsFuncM t (natToM M 1) A :=
      ⟨fun q hq => by rw [mem_singM.mp hq]; exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), ha⟩,
       fun i hi => ⟨a, ha, by
         have hi0 : i = emptyM M := (mem_succOrdM.mp hi).elim id fun h => (notMem_emptyM i h).elim
         rw [hi0]; exact mem_singM.mpr rfl,
         fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
    have ht_inc : t ∈ₘ incTuplesM (natToM M 1) A := mem_incTuplesM.mpr ⟨ht_fn, fun i j hi hj hij => by
      have hi0 : i = emptyM M := (mem_succOrdM.mp hi).elim id fun h => (notMem_emptyM i h).elim
      have hj0 : j = emptyM M := (mem_succOrdM.mp hj).elim id fun h => (notMem_emptyM j h).elim
      exact (notMem_emptyM i (hj0 ▸ hij)).elim⟩
    have ht_κ : t ∈ₘ funsM (natToM M 1) κ := mem_funsM.mpr
      ⟨fun q hq => by rw [mem_singM.mp hq]; exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hA_sub a ha⟩,
       fun i hi => ⟨a, hA_sub a ha, by
         have hi0 : i = emptyM M := (mem_succOrdM.mp hi).elim id fun h => (notMem_emptyM i h).elim
         rw [hi0]; exact mem_singM.mpr rfl,
         fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩
    refine (mem_evalTM hT_ops hA_sub).mpr ⟨opairM (natToM M 1) f, hfT, t, by rw [fstM_opairM]; exact ht_inc, ?_⟩
    rw [sndM_opairM, hfapp t ht_κ]
    exact appM_eq_of_mem ht_fn (mem_singM.mpr rfl)
  have hev_card : CardEqM (evalTM κ T A) ω₁ := by
    refine cardLeM_antisymm ?_ (cardLeM_of_subM hω₁_sub)
    -- Every `x ∈ evalTM κ T A` is `sndM p ⬝ₘ t` for `(p, t) ∈ T × finSub_tuples(A)` (which has card `≤ ω₁`)!
    -- Map `(p, s) ∈ T × finSubM A` to `if cardM s = fstM p then sndM p ⬝ₘ ordCollapseM s else emptyM M`!
    have hfin_le : CardLeM (finSubM A) ω₁ := cardLeM_finSubM hω₁_inf hA_card
    -- Map `p ∈ T` and `t ∈ incTuplesM (fstM p) A` via `sUnionM` over `p ∈ T`!
    have hImg_le : ∀ p : M, p ∈ₘ T →
        CardLeM (imageM (incTuplesM (fstM p) A) (DefFn2.fix_left defFn2_appM (sndM p))) ω₁ := fun p hp => by
      have hinc_le : CardLeM (incTuplesM (fstM p) A) (finSubM A) := by
        let R := mkFuncM (incTuplesM (fstM p) A) defFn1_ranM
        have hR_range : ∀ t : M, t ∈ₘ incTuplesM (fstM p) A → ranM t ∈ₘ finSubM A := fun t ht => by
          obtain ⟨ht_fn, _⟩ := mem_incTuplesM.mp ht
          have hsub : ranM t ⊆ₘ A := fun y hy => by
            rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact (opairM_mem_prodM.mp (ht_fn.1 _ hiy)).2
          have hcard := (ordCollapseM_ranM_incTuplesM hκ.1.1 hA_sub (hT_ops p hp).1 ht).2
          exact mem_finSubM.mpr ⟨hsub, isFiniteM_iff_cardM_mem_omegaM.mpr (hcard.symm ▸ (hT_ops p hp).1)⟩
        refine ⟨R, isFuncM_mkFuncM defFn1_ranM hR_range, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
        rw [appM_mkFuncM defFn1_ranM hR_range ht₁, appM_mkFuncM defFn1_ranM hR_range ht₂] at heq
        have h1 := (ordCollapseM_ranM_incTuplesM hκ.1.1 hA_sub (hT_ops p hp).1 ht₁).1
        have h2 := (ordCollapseM_ranM_incTuplesM hκ.1.1 hA_sub (hT_ops p hp).1 ht₂).1
        rw [← h1, heq, h2]
      exact cardLeM_trans (cardLeM_imageM (DefFn2.fix_left defFn2_appM (sndM p)) (fun _ => mem_imageM _))
        (cardLeM_trans hinc_le hfin_le)
    let pieceFn : M → M := fun p => imageM (incTuplesM (fstM p) A) (DefFn2.fix_left defFn2_appM (sndM p))
    have hpiece_def : DefFn1 M pieceFn := by
      have h3 : Def3 M (fun p y x => x ∈ₘ y ↔ ∃ t : M, t ∈ₘ incTuplesM (fstM p) A ∧ (sndM p ⬝ₘ t) = x) := by
        have hr : Def3 M (fun p _ x => ∃ t : M, t ∈ₘ incTuplesM (fstM p) A ∧ (sndM p ⬝ₘ t) = x) := by
          have h6 : Definable M (fun xs : Fin 6 → M =>
              -- 0=p, 1=_, 2=x, 3=t, 4=incTuplesM (fstM p) A, 5=sndM p
              fstM (xs 0) = fstM (xs 0) ∧ incTuplesM (fstM (xs 0)) A = xs 4 ∧
              xs 3 ∈ₘ xs 4 ∧ sndM (xs 0) = xs 5 ∧ (xs 5 ⬝ₘ xs 3) = xs 2) := by
            have c1 : Definable M (fun xs : Fin 6 → M => incTuplesM (fstM (xs 0)) A = xs 4) := by
              have h7 : Definable M (fun ys : Fin 7 → M => fstM (ys 0) = ys 6 ∧ incTuplesM (ys 6) A = ys 4) :=
                (defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6)).and
                  ((DefFn2.fix_right defFn2_incTuplesM A).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 4))
              exact (Definable.ex h7).iff_of_equiv fun xs =>
                ⟨fun ⟨k, h1, h2⟩ => by
                   have h1' : fstM (xs 0) = k := h1; have h2' : incTuplesM k A = xs 4 := h2
                   rw [h1', h2'],
                 fun h => ⟨fstM (xs 0), rfl, h⟩⟩
            exact (Definable.true.iff_of_equiv fun _ => ⟨fun _ => rfl, fun _ => trivial⟩).and
              (c1.and ((Definable.mem 3 4).and
                ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5)).and
                  (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2)))))
          exact (Definable.ex (Definable.ex (Definable.ex h6))).iff_of_equiv fun xs =>
            ⟨fun ⟨t, I, f, _, h1, h2, h3, h4⟩ => by
               have h1' : incTuplesM (fstM (xs 0)) A = I := h1; have h2' : t ∈ₘ I := h2
               have h3' : sndM (xs 0) = f := h3; have h4' : (f ⬝ₘ t) = xs 2 := h4
               exact ⟨t, h1' ▸ h2', h3' ▸ h4'⟩,
             fun ⟨t, ht, hx⟩ => ⟨t, incTuplesM (fstM (xs 0)) A, sndM (xs 0), rfl, rfl, ht, rfl, hx⟩⟩
        exact (Def3.of_def2_12 Def2.mem.swap).iff hr
      exact (Def2.all_of_def3 h3).iff_of_equiv fun p y =>
        ⟨fun h => extM fun x => (mem_imageM (DefFn2.fix_left defFn2_appM (sndM p))).trans (h x).symm,
         fun h x => by rw [← h]; exact mem_imageM (DefFn2.fix_left defFn2_appM (sndM p))⟩
    have hsub_u : evalTM κ T A ⊆ₘ sUnionM (imageM T hpiece_def) := fun x hx => by
      rcases (mem_evalTM hT_ops hA_sub).mp hx with ⟨p, hp, t, ht, rfl⟩
      exact mem_sUnionM.mpr ⟨pieceFn p, (mem_imageM hpiece_def).mpr ⟨p, hp, rfl⟩,
        (mem_imageM (DefFn2.fix_left defFn2_appM (sndM p))).mpr ⟨t, ht, rfl⟩⟩
    exact cardLeM_trans (cardLeM_of_subM hsub_u)
      (cardLeM_sUnion hω₁_inf (cardLeM_trans (cardLeM_imageM hpiece_def (fun _ => mem_imageM _)) hT_card)
        fun X hX => by rcases (mem_imageM hpiece_def).mp hX with ⟨p, hp, rfl⟩; exact hImg_le p hp)
  -- Closure of `evalTM κ T A` under every `p ∈ T`!
  refine ⟨hω₁_sub, hA_sub_ev, hev_card, fun p hp u hu => ?_⟩
  have hmω : fstM p ∈ₘ ω := (hT_ops p hp).1
  have hu_fn : IsFuncM u (fstM p) (evalTM κ T A) := mem_funsM.mp hu
  -- By finite induction on `m := fstM p`, pick a single finite set `W ∈ finSubM A` and `fs : m → T`
  -- of arity `K = cardM W` such that `(sndM (fs ⬝ₘ i)) ⬝ₘ (ordCollapseM W) = u ⬝ₘ i` for all `i ∈ m`!
  have hrep : ∃ W : M, W ∈ₘ finSubM A ∧ ∃ fs : M, fs ∈ₘ funsM (fstM p) T ∧
      (∀ i : M, i ∈ₘ fstM p → fstM (fs ⬝ₘ i) = cardM W ∧
        (sndM (fs ⬝ₘ i) ⬝ₘ ordCollapseM W) = (u ⬝ₘ i)) := by
    -- Pick a witness `(q_i, t_i)` for each `i ∈ fstM p` via finite induction on `m ∈ ω`!
    have hQ : Def1 M (fun m => ∀ v : M, IsFuncM v m (evalTM κ T A) →
        ∃ W : M, W ∈ₘ finSubM A ∧ ∀ i : M, i ∈ₘ m →
          ∃ q : M, q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (v ⬝ₘ i)) := by
      -- Avoid `ordCollapseM` in `Def1` by writing `∃ t, t ∈ incTuplesM (cardM W) A ∧ ranM t = W ∧ ...`!
      have hbody : Definable M (fun xs : Fin 4 → M =>
          -- 0=m, 1=v, 2=W, 3=i
          xs 3 ∈ₘ xs 0 → ∃ t q : M, t ∈ₘ incTuplesM (cardM (xs 2)) A ∧ ranM t = xs 2 ∧
            q ∈ₘ T ∧ fstM q = cardM (xs 2) ∧ (sndM q ⬝ₘ t) = (xs 1 ⬝ₘ xs 3)) := by
        have h8 : Definable M (fun ys : Fin 8 → M =>
            -- 4=t, 5=q, 6=cardM W, 7=incTuplesM 6 A
            cardM (ys 2) = ys 6 ∧ incTuplesM (ys 6) A = ys 7 ∧ ys 4 ∈ₘ ys 7 ∧ ranM (ys 4) = ys 2 ∧
            ys 5 ∈ₘ T ∧ fstM (ys 5) = ys 6 ∧ (sndM (ys 5) ⬝ₘ ys 4) = (ys 1 ⬝ₘ ys 3)) := by
          have c7 : Definable M (fun ys : Fin 8 → M => (sndM (ys 5) ⬝ₘ ys 4) = (ys 1 ⬝ₘ ys 3)) := by
            have h10 : Definable M (fun zs : Fin 10 → M =>
                sndM (zs 5) = zs 8 ∧ (zs 8 ⬝ₘ zs 4) = zs 9 ∧ (zs 1 ⬝ₘ zs 3) = zs 9) :=
              (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 8)).and
                ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 9)).and
                  (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 9)))
            exact (Definable.ex (Definable.ex h10)).iff_of_equiv fun ys =>
              ⟨fun ⟨f, val, h1, h2, h3⟩ => by
                 have h1' : sndM (ys 5) = f := h1; have h2' : (f ⬝ₘ ys 4) = val := h2; have h3' : (ys 1 ⬝ₘ ys 3) = val := h3
                 rw [h1', h2', h3'],
               fun h => ⟨sndM (ys 5), sndM (ys 5) ⬝ₘ ys 4, rfl, rfl, h.symm⟩⟩
          exact (defFn1_cardM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6)).and
            (((DefFn2.fix_right defFn2_incTuplesM A).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 7)).and
              ((Definable.mem 4 7).and
                ((defFn1_ranM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 2)).and
                  (((Def1.mem_const T).reindex (fun _ : Fin 1 => 5)).and
                    ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6)).and c7)))))
        have hex := (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv
          (Q := fun xs => ∃ t q : M, t ∈ₘ incTuplesM (cardM (xs 2)) A ∧ ranM t = xs 2 ∧
            q ∈ₘ T ∧ fstM q = cardM (xs 2) ∧ (sndM q ⬝ₘ t) = (xs 1 ⬝ₘ xs 3)) fun xs =>
          ⟨fun ⟨t, q, c, I, h1, h2, h3, h4, h5, h6, h7⟩ => by
             have h1' : cardM (xs 2) = c := h1; have h2' : incTuplesM c A = I := h2
             have h3' : t ∈ₘ I := h3; have h4' : ranM t = xs 2 := h4
             have h5' : q ∈ₘ T := h5; have h6' : fstM q = c := h6; have h7' : (sndM q ⬝ₘ t) = (xs 1 ⬝ₘ xs 3) := h7
             exact ⟨t, q, by rw [h1', h2']; exact h3', h4', h5', by rw [h6', h1'], h7'⟩,
           fun ⟨t, q, h3, h4, h5, h6, h7⟩ =>
             ⟨t, q, cardM (xs 2), incTuplesM (cardM (xs 2)) A, rfl, rfl, h3, h4, h5, h6, h7⟩⟩
        exact (Definable.mem 3 0).imp hex
      have h3 : Def3 M (fun m v W => W ∈ₘ finSubM A ∧ ∀ i : M, i ∈ₘ m →
          ∃ q : M, q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (v ⬝ₘ i)) :=
        (((Def1.mem_const (finSubM A)).reindex (fun _ : Fin 1 => 2)).and (Definable.all hbody)).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨hW, hall⟩
            refine ⟨hW, fun i hi => ?_⟩
            obtain ⟨t, q, ht, hran, hq, hfq, hval⟩ := hall i hi
            have hcW_ω : cardM (xs 2) ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hW).2
            have ht_eq : t = ordCollapseM (xs 2) := by
              have hran' : ranM t = xs 2 := hran
              rw [← hran']; exact (ordCollapseM_ranM_incTuplesM hκ.1.1 hA_sub hcW_ω ht).1.symm
            exact ⟨q, hq, hfq, ht_eq ▸ hval⟩
          · rintro ⟨hW, hall⟩
            refine ⟨hW, fun i hi => ?_⟩
            obtain ⟨q, hq, hfq, hval⟩ := hall i hi
            have hWκ : xs 2 ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hA_sub z ((mem_finSubM.mp hW).1 z hz), (mem_finSubM.mp hW).2⟩
            obtain ⟨hcol_inc, hcol_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hWκ
            have hcol_A : ordCollapseM (xs 2) ∈ₘ incTuplesM (cardM (xs 2)) A := by
              obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hcol_inc
              refine mem_incTuplesM.mpr ⟨⟨fun r hr => ?_, fun j hj => ?_⟩, hinc⟩
              · rcases mem_prodM.mp (hf.1 r hr) with ⟨j, hj, y, _, rfl⟩
                have hyW : y ∈ₘ xs 2 := hcol_ran ▸ mem_ranM.mpr ⟨j, hr⟩
                exact opairM_mem_prodM.mpr ⟨hj, (mem_finSubM.mp hW).1 y hyW⟩
              · obtain ⟨y, _, hjy, huniq⟩ := hf.2 j hj
                have hyW : y ∈ₘ xs 2 := hcol_ran ▸ mem_ranM.mpr ⟨j, hjy⟩
                exact ⟨y, (mem_finSubM.mp hW).1 y hyW, hjy, huniq⟩
            exact ⟨ordCollapseM (xs 2), q, hcol_A, hcol_ran, hq, hfq, hval⟩
      exact Def1.all_of_def2 (((Def2.of_def3_third (evalTM κ T A) def3_isFuncM).swap).imp (Def2.ex_of_def3 h3))
    have id_fn : ∀ W : M, W ⊆ₘ κ → IsFuncM (mkFuncM W Def2.eq) W κ := fun W hW =>
      isFuncM_mkFuncM Def2.eq fun z hz => hW z hz
    have hid_app : ∀ W a : M, W ⊆ₘ κ → a ∈ₘ W → (mkFuncM W Def2.eq ⬝ₘ a) = a := fun W a hW ha =>
      appM_mkFuncM Def2.eq (fun z hz => hW z hz) ha
    have hid_comp : ∀ (W k t : M), W ⊆ₘ κ → t ∈ₘ incTuplesM k κ → ranM t ⊆ₘ W →
        compM (mkFuncM W Def2.eq) t k = t := fun W k t hW ht hsub => by
      obtain ⟨ht_fn, _⟩ := mem_incTuplesM.mp ht
      have ht_W : IsFuncM t k W :=
        ⟨fun r hr => by
          rcases mem_prodM.mp (ht_fn.1 r hr) with ⟨i, hi, y, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, hsub y (mem_ranM.mpr ⟨i, hr⟩)⟩,
         fun i hi => by
          obtain ⟨y, _, hiy, huniq⟩ := ht_fn.2 i hi
          exact ⟨y, hsub y (mem_ranM.mpr ⟨i, hiy⟩), hiy, huniq⟩⟩
      apply func_extM (isFuncM_compM ht_W (id_fn W hW)) ht_fn
      intro i hi; rw [appM_compM ht_W (id_fn W hW) hi, hid_app W _ hW (appM_mem ht_W hi)]
    obtain ⟨W, hW, hW_all⟩ := omegaM_ind hQ
      (fun _ _ => ⟨emptyM M, mem_finSubM.mpr ⟨emptyM_sub A, isFiniteM_empty⟩, fun i hi => (notMem_emptyM i hi).elim⟩)
      (fun m hm ih v hv => by
        obtain ⟨W₁, hW₁, hW₁_all⟩ := ih (restrictM v m) (isFuncM_restrict hv fun z hz => mem_succOrdM.mpr (Or.inr hz))
        have hvm : (v ⬝ₘ m) ∈ₘ evalTM κ T A := appM_mem hv (mem_succOrdM.mpr (Or.inl rfl))
        rcases (mem_evalTM hT_ops hA_sub).mp hvm with ⟨qm, hqmT, tm, htm_inc, htm_eq⟩
        have hW₂_fin : ranM tm ∈ₘ finSubM A := by
          obtain ⟨hfn, _⟩ := mem_incTuplesM.mp htm_inc
          have hsub : ranM tm ⊆ₘ A := fun y hy => by
            rcases mem_ranM.mp hy with ⟨j, hjy⟩; exact (opairM_mem_prodM.mp (hfn.1 _ hjy)).2
          have hc := (ordCollapseM_ranM_incTuplesM hκ.1.1 hA_sub (hT_ops qm hqmT).1 htm_inc).2
          exact mem_finSubM.mpr ⟨hsub, isFiniteM_iff_cardM_mem_omegaM.mpr (hc.symm ▸ (hT_ops qm hqmT).1)⟩
        let W := W₁ ∪ₘ ranM tm
        have hW_fin : W ∈ₘ finSubM A := mem_finSubM.mpr
          ⟨fun z hz => (mem_unionM.mp hz).elim ((mem_finSubM.mp hW₁).1 z) ((mem_finSubM.mp hW₂_fin).1 z),
           isFiniteM_union (mem_finSubM.mp hW₁).2 (mem_finSubM.mp hW₂_fin).2⟩
        have hWκ : W ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hA_sub z ((mem_finSubM.mp hW_fin).1 z hz), (mem_finSubM.mp hW_fin).2⟩
        have hW₁κ : W₁ ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hA_sub z ((mem_finSubM.mp hW₁).1 z hz), (mem_finSubM.mp hW₁).2⟩
        obtain ⟨hw_inc, hw_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hWκ
        obtain ⟨hw₁_inc, hw₁_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hW₁κ
        have hKω : cardM W ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hW_fin).2
        have hWsubκ : ranM (ordCollapseM W) ⊆ₘ κ := hw_ran.symm ▸ (mem_finSubM.mp hWκ).1
        refine ⟨W, hW_fin, fun i hi => ?_⟩
        rcases mem_succOrdM.mp hi with rfl | him
        · have htm_κ : tm ∈ₘ incTuplesM (fstM qm) κ := by
            obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp htm_inc
            exact mem_incTuplesM.mpr ⟨⟨fun r hr => by
                rcases mem_prodM.mp (hf.1 r hr) with ⟨a, ha, b, hb, rfl⟩
                exact opairM_mem_prodM.mpr ⟨ha, hA_sub b hb⟩,
              fun a ha => by
                obtain ⟨b, hb, hab, hu⟩ := hf.2 a ha; exact ⟨b, hA_sub b hb, hab, hu⟩⟩, hinc⟩
          have htm_sub : ranM tm ⊆ₘ ranM (ordCollapseM W) := by
            rw [hw_ran]; exact fun z hz => mem_unionM.mpr (Or.inr hz)
          obtain ⟨q', hq'T, hfq', hq'eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hqmT rfl hKω htm_κ hw_inc htm_sub
          have h1 := hq'eq (mkFuncM (ranM (ordCollapseM W)) Def2.eq) (id_fn _ hWsubκ)
          rw [hid_comp _ _ _ hWsubκ hw_inc (subM_refl _), hid_comp _ _ _ hWsubκ htm_κ htm_sub] at h1
          exact ⟨q', hq'T, hfq', h1.trans htm_eq⟩
        · obtain ⟨qi, hqiT, hfqi, hqieq⟩ := hW₁_all i him
          have hw₁_sub : ranM (ordCollapseM W₁) ⊆ₘ ranM (ordCollapseM W) := by
            rw [hw₁_ran, hw_ran]; exact fun z hz => mem_unionM.mpr (Or.inl hz)
          obtain ⟨q', hq'T, hfq', hq'eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hqiT hfqi hKω hw₁_inc hw_inc hw₁_sub
          have h1 := hq'eq (mkFuncM (ranM (ordCollapseM W)) Def2.eq) (id_fn _ hWsubκ)
          rw [hid_comp _ _ _ hWsubκ hw_inc (subM_refl _), hid_comp _ _ _ hWsubκ hw₁_inc hw₁_sub] at h1
          rw [appM_restrict hv (fun z hz => mem_succOrdM.mpr (Or.inr hz)) him] at hqieq
          exact ⟨q', hq'T, hfq', h1.trans hqieq⟩)
      (fstM p) hmω u hu_fn
    -- Now pick `fs : fstM p → T` via Choice from `hW_all`!
    have hsel_def : Def2 M (fun i q => q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (u ⬝ₘ i)) := by
      have c1 : Def2 M (fun _ q => q ∈ₘ T ∧ fstM q = cardM W) :=
        Def2.of_def1_right ((Def1.mem_const T).and (Def1.comp_fn defFn1_fstM (Def1.eq_const (cardM W))))
      have c2 : Def2 M (fun i q => (sndM q ⬝ₘ ordCollapseM W) = (u ⬝ₘ i)) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            sndM (xs 1) = xs 2 ∧ (xs 2 ⬝ₘ ordCollapseM W) = xs 3 ∧ (u ⬝ₘ xs 0) = xs 3) :=
          (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
            (((DefFn2.fix_right defFn2_appM (ordCollapseM W)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)).and
              ((DefFn2.fix_left defFn2_appM u).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)))
        exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨f, val, h1, h2, h3⟩ => by
             have h1' : sndM (xs 1) = f := h1; have h2' : (f ⬝ₘ ordCollapseM W) = val := h2; have h3' : (u ⬝ₘ xs 0) = val := h3
             dsimp only; rw [h1', h2', h3'],
           fun h => ⟨sndM (xs 1), sndM (xs 1) ⬝ₘ ordCollapseM W, rfl, rfl, h.symm⟩⟩
      exact (c1.and c2).iff_of_equiv fun _ _ => and_assoc
    let Sfn : M → M := fun i => sepM T (Def1.of_def2_left i hsel_def)
    have hSfn_def : DefFn1 M Sfn := by
      have h3 : Def3 M (fun i y q => q ∈ₘ y ↔ q ∈ₘ T ∧
          q ∈ₘ T ∧ fstM q = cardM W ∧ (sndM q ⬝ₘ ordCollapseM W) = (u ⬝ₘ i)) :=
        (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const T)).and (Def3.of_def2_02 hsel_def))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun i y =>
        ⟨fun h => extM fun q => (mem_sepM (Def1.of_def2_left i hsel_def)).trans (h q).symm,
         fun h q => by rw [← h]; exact mem_sepM (Def1.of_def2_left i hsel_def)⟩
    have hFam_ne : ∀ S : M, S ∈ₘ imageM (fstM p) hSfn_def → ∃ q : M, q ∈ₘ S := fun S hS => by
      rcases (mem_imageM hSfn_def).mp hS with ⟨i, hi, rfl⟩
      obtain ⟨q, hqT, hfq, hqeq⟩ := hW_all i hi
      exact ⟨q, (mem_sepM _).mpr ⟨hqT, hqT, hfq, hqeq⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
    let fFn : M → M := fun i => ch ⬝ₘ Sfn i
    have hfFn_def : DefFn1 M fFn := DefFn1.comp hSfn_def (DefFn2.fix_left defFn2_appM ch)
    have hf_range : ∀ i : M, i ∈ₘ fstM p → fFn i ∈ₘ T := fun i hi =>
      ((mem_sepM _).mp (hch_mem _ ((mem_imageM hSfn_def).mpr ⟨i, hi, rfl⟩))).1
    refine ⟨W, hW, mkFuncM (fstM p) hfFn_def, mem_funsM.mpr (isFuncM_mkFuncM hfFn_def hf_range), fun i hi => ?_⟩
    rw [appM_mkFuncM hfFn_def hf_range hi]
    exact ((mem_sepM _).mp (hch_mem _ ((mem_imageM hSfn_def).mpr ⟨i, hi, rfl⟩))).2.2
  obtain ⟨W, hW, fs, hfs, hfs_spec⟩ := hrep
  have hKω : cardM W ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hW).2
  have hComp_T := hComp p (cardM W) fs hp hKω hfs (fun i hi => (hfs_spec i hi).1)
  have hWκ : W ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hA_sub z ((mem_finSubM.mp hW).1 z hz), (mem_finSubM.mp hW).2⟩
  obtain ⟨hw_inc, hw_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hWκ
  have hw_A : ordCollapseM W ∈ₘ incTuplesM (cardM W) A := by
    obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hw_inc
    refine mem_incTuplesM.mpr ⟨⟨fun r hr => ?_, fun j hj => ?_⟩, hinc⟩
    · rcases mem_prodM.mp (hf.1 r hr) with ⟨j, hj, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hj, (mem_finSubM.mp hW).1 y (hw_ran ▸ mem_ranM.mpr ⟨j, hr⟩)⟩
    · obtain ⟨y, _, hjy, huniq⟩ := hf.2 j hj
      exact ⟨y, (mem_finSubM.mp hW).1 y (hw_ran ▸ mem_ranM.mpr ⟨j, hjy⟩), hjy, huniq⟩
  refine (mem_evalTM hT_ops hA_sub).mpr ⟨opairM (cardM W) (tagCompFn κ (fstM p) (sndM p) (cardM W) fs),
    hComp_T, ordCollapseM W, by rw [fstM_opairM]; exact hw_A, ?_⟩
  rw [sndM_opairM]
  have hspec := tagCompFn_spec (hT_ops p hp).2 fun i hi => by
    have h1 := (hT_ops _ (appM_mem (mem_funsM.mp hfs) hi)).2
    rwa [(hfs_spec i hi).1] at h1
  obtain ⟨u', hu', hu'_app, htc_eq⟩ := hspec.2 (ordCollapseM W) (mem_funsM.mpr (mem_incTuplesM.mp hw_inc).1)
  rw [htc_eq]
  have hu_κ : IsFuncM u (fstM p) κ :=
    ⟨fun r hr => by
      rcases mem_prodM.mp (hu_fn.1 r hr) with ⟨i, hi, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, ((mem_sepM _).mp hy).1⟩,
     fun i hi => by
      obtain ⟨y, hy, hiy, huniq⟩ := hu_fn.2 i hi
      exact ⟨y, ((mem_sepM _).mp hy).1, hiy, huniq⟩⟩
  have hu'_eq : u' = u := func_extM (mem_funsM.mp hu') hu_κ fun i hi => by
    rw [hu'_app i hi, (hfs_spec i hi).2]
  rw [hu'_eq]

/-! ### 2. Induced Isomorphisms `evalIsoM`, Block Elimination, and Regressive Truncation -/

lemma def1_evalIsoM (T A g : M) :
    Def1 M (fun q => ∃ p t : M, p ∈ₘ T ∧ t ∈ₘ incTuplesM (fstM p) A ∧
      (sndM p ⬝ₘ t) = fstM q ∧ (sndM p ⬝ₘ compM g t (fstM p)) = sndM q) := by
  have h6 : Definable M (fun xs : Fin 6 → M =>
      xs 1 ∈ₘ T ∧ fstM (xs 1) = xs 3 ∧ incTuplesM (xs 3) A = xs 4 ∧ xs 2 ∈ₘ xs 4 ∧
      (sndM (xs 1) ⬝ₘ xs 2) = fstM (xs 0) ∧
      (∀ r : M, r ∈ₘ xs 5 ↔ ∃ i : M, i ∈ₘ xs 3 ∧ r = opairM i (g ⬝ₘ (xs 2 ⬝ₘ i))) ∧
      (sndM (xs 1) ⬝ₘ xs 5) = sndM (xs 0)) := by
    have c1 : Definable M (fun xs : Fin 6 → M => xs 1 ∈ₘ T) := (Def1.mem_const T).reindex (fun _ : Fin 1 => 1)
    have c2 : Definable M (fun xs : Fin 6 → M => fstM (xs 1) = xs 3) :=
      defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)
    have c3 : Definable M (fun xs : Fin 6 → M => incTuplesM (xs 3) A = xs 4) :=
      (DefFn2.fix_right defFn2_incTuplesM A).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)
    have c4 : Definable M (fun xs : Fin 6 → M => xs 2 ∈ₘ xs 4) := Definable.mem 2 4
    have c5 : Definable M (fun xs : Fin 6 → M => (sndM (xs 1) ⬝ₘ xs 2) = fstM (xs 0)) := by
      have h8 : Definable M (fun ys : Fin 8 → M =>
          sndM (ys 1) = ys 6 ∧ fstM (ys 0) = ys 7 ∧ (ys 6 ⬝ₘ ys 2) = ys 7) :=
        (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 6)).and
          ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 7)).and
            (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 7)))
      exact (Definable.ex (Definable.ex h8)).iff_of_equiv fun xs =>
        ⟨fun ⟨f, x, h1, h2, h3⟩ => by
           have h1' : sndM (xs 1) = f := h1; have h2' : fstM (xs 0) = x := h2; have h3' : (f ⬝ₘ xs 2) = x := h3
           rw [h1', h2', h3'],
         fun h => ⟨sndM (xs 1), fstM (xs 0), rfl, rfl, h⟩⟩
    have c6 : Definable M (fun xs : Fin 6 → M =>
        ∀ r : M, r ∈ₘ xs 5 ↔ ∃ i : M, i ∈ₘ xs 3 ∧ r = opairM i (g ⬝ₘ (xs 2 ⬝ₘ i))) := by
      have h10 : Definable M (fun ys : Fin 10 → M =>
          ys 7 ∈ₘ ys 3 ∧ (ys 2 ⬝ₘ ys 7) = ys 8 ∧ (g ⬝ₘ ys 8) = ys 9 ∧ opairM (ys 7) (ys 9) = ys 6) :=
        (Definable.mem 7 3).and
          ((defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8)).and
            (((DefFn2.fix_left defFn2_appM g).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9)).and
              (defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 6))))
      have hr : Definable M (fun ys : Fin 7 → M => ∃ i : M, i ∈ₘ ys 3 ∧ ys 6 = opairM i (g ⬝ₘ (ys 2 ⬝ₘ i))) :=
        (Definable.ex (Definable.ex (Definable.ex h10))).iff_of_equiv fun ys =>
          ⟨fun ⟨i, a, b, h1, h2, h3, h4⟩ => by
             have h1' : i ∈ₘ ys 3 := h1; have h2' : (ys 2 ⬝ₘ i) = a := h2
             have h3' : (g ⬝ₘ a) = b := h3; have h4' : opairM i b = ys 6 := h4
             exact ⟨i, h1', by rw [← h4', ← h3', ← h2']⟩,
           fun ⟨i, hi, heq⟩ => ⟨i, ys 2 ⬝ₘ i, g ⬝ₘ (ys 2 ⬝ₘ i), hi, rfl, rfl, heq.symm⟩⟩
      exact Definable.all ((Definable.mem 6 5).iff hr)
    have c7 : Definable M (fun xs : Fin 6 → M => (sndM (xs 1) ⬝ₘ xs 5) = sndM (xs 0)) := by
      have h8 : Definable M (fun ys : Fin 8 → M =>
          sndM (ys 1) = ys 6 ∧ sndM (ys 0) = ys 7 ∧ (ys 6 ⬝ₘ ys 5) = ys 7) :=
        (defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 6)).and
          ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 7)).and
            (defFn2_appM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7)))
      exact (Definable.ex (Definable.ex h8)).iff_of_equiv fun xs =>
        ⟨fun ⟨f, y, h1, h2, h3⟩ => by
           have h1' : sndM (xs 1) = f := h1; have h2' : sndM (xs 0) = y := h2; have h3' : (f ⬝ₘ xs 5) = y := h3
           rw [h1', h2', h3'],
         fun h => ⟨sndM (xs 1), sndM (xs 0), rfl, rfl, h⟩⟩
    exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7)))))
  have hmem_comp : ∀ (t k r : M), r ∈ₘ compM g t k ↔ ∃ i : M, i ∈ₘ k ∧ r = opairM i (g ⬝ₘ (t ⬝ₘ i)) := fun t k r => by
    rw [compM, mkFuncM, mem_imageM]
    exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, hi, heq.symm⟩, fun ⟨i, hi, heq⟩ => ⟨i, hi, heq.symm⟩⟩
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6))))).iff_of_equiv fun xs =>
    ⟨fun ⟨p, t, k, I, gt, h1, h2, h3, h4, h5, h6, h7⟩ => by
       have h1' : p ∈ₘ T := h1; have h2' : fstM p = k := h2
       have h3' : incTuplesM k A = I := h3; have h4' : t ∈ₘ I := h4
       have h5' : (sndM p ⬝ₘ t) = fstM (xs 0) := h5
       have h6' : ∀ r : M, r ∈ₘ gt ↔ ∃ i : M, i ∈ₘ k ∧ r = opairM i (g ⬝ₘ (t ⬝ₘ i)) := h6
       have h7' : (sndM p ⬝ₘ gt) = sndM (xs 0) := h7
       have hgt_eq : gt = compM g t (fstM p) := extM fun r => by
         rw [h6' r, hmem_comp t (fstM p) r, h2']
       exact ⟨p, t, h1', by rw [h2', h3']; exact h4', h5', hgt_eq ▸ h7'⟩,
     fun ⟨p, t, hp, ht, hx, hy⟩ =>
       ⟨p, t, fstM p, incTuplesM (fstM p) A, compM g t (fstM p),
        hp, rfl, rfl, ht, hx, fun r => hmem_comp t (fstM p) r, hy⟩⟩

/-- `evalIsoM κ T A B g` is the induced order-preserving `T`-isomorphism from `evalTM κ T A`
to `evalTM κ T B` determined by an order-preserving bijection `g : A ≃ B` (`A, B ⊆ H₁`). -/
noncomputable def evalIsoM (κ T A B g : M) : M :=
  sepM (prodM (evalTM κ T A) (evalTM κ T B)) (def1_evalIsoM T A g)

/-- Helper: composition of a strictly increasing `k`-tuple `t : k → A` with a strictly increasing
map `g : A → B` is a strictly increasing `k`-tuple `compM g t k ∈ incTuplesM k B`. -/
lemma compM_mem_incTuplesM {A B g k t : M}
    (hg_fn : IsFuncM g A B)
    (hg_inc : ∀ a₁ a₂ : M, a₁ ∈ₘ A → a₂ ∈ₘ A → a₁ ∈ₘ a₂ → (g ⬝ₘ a₁) ∈ₘ (g ⬝ₘ a₂))
    (ht : t ∈ₘ incTuplesM k A) :
    compM g t k ∈ₘ incTuplesM k B := by
  obtain ⟨ht_fn, ht_inc⟩ := mem_incTuplesM.mp ht
  refine mem_incTuplesM.mpr ⟨isFuncM_compM ht_fn hg_fn, fun i j hi hj hij => ?_⟩
  rw [appM_compM ht_fn hg_fn hi, appM_compM ht_fn hg_fn hj]
  exact hg_inc _ _ (appM_mem ht_fn hi) (appM_mem ht_fn hj) (ht_inc i j hi hj hij)

/-- Full specification of `evalIsoM κ T A B g`: order-preserving `T`-isomorphism from `evalTM κ T A`
onto `evalTM κ T B` fixing every element of `evalTM κ T C` whenever `g ↾ C = id`. -/
lemma evalIsoM_spec {κ H₁ T A B g : M}
    (hκ : IsInfCardinalM κ) (hH₁_sub : H₁ ⊆ₘ κ)
    (hT_ops : IsTaggedOpsM κ T)
    (hProj : ∀ m i : M, m ∈ₘ omegaM M → i ∈ₘ m →
      ∃ f : M, opairM m f ∈ₘ T ∧ ∀ u : M, u ∈ₘ funsM m κ → (f ⬝ₘ u) = (u ⬝ₘ i))
    (hComp : ∀ q m fs : M, q ∈ₘ T → m ∈ₘ omegaM M → fs ∈ₘ funsM (fstM q) T →
      (∀ i : M, i ∈ₘ fstM q → fstM (fs ⬝ₘ i) = m) →
      opairM m (tagCompFn κ (fstM q) (sndM q) m fs) ∈ₘ T)
    (hHom : ∀ p₁ p₂ n t₁ t₂ : M, p₁ ∈ₘ T → p₂ ∈ₘ T → n ∈ₘ omegaM M →
      fstM p₁ = n → fstM p₂ = n →
      t₁ ∈ₘ incTuplesM n H₁ → t₂ ∈ₘ incTuplesM n H₁ →
      ((sndM p₁ ⬝ₘ t₁) = (sndM p₂ ⬝ₘ t₁) ↔ (sndM p₁ ⬝ₘ t₂) = (sndM p₂ ⬝ₘ t₂)) ∧
      ((sndM p₁ ⬝ₘ t₁) ∈ₘ (sndM p₂ ⬝ₘ t₁) ↔ (sndM p₁ ⬝ₘ t₂) ∈ₘ (sndM p₂ ⬝ₘ t₂)))
    (hA : A ⊆ₘ H₁) (hB : B ⊆ₘ H₁)
    (hg_bij : IsBijM g A B)
    (hg_inc : ∀ a₁ a₂ : M, a₁ ∈ₘ A → a₂ ∈ₘ A → a₁ ∈ₘ a₂ → (g ⬝ₘ a₁) ∈ₘ (g ⬝ₘ a₂)) :
    let Φ := evalIsoM κ T A B g
    IsBijM Φ (evalTM κ T A) (evalTM κ T B) ∧
    (∀ p t : M, p ∈ₘ T → t ∈ₘ incTuplesM (fstM p) A →
      (Φ ⬝ₘ (sndM p ⬝ₘ t)) = (sndM p ⬝ₘ compM g t (fstM p))) ∧
    (∀ x y : M, x ∈ₘ evalTM κ T A → y ∈ₘ evalTM κ T A → (x ∈ₘ y ↔ (Φ ⬝ₘ x) ∈ₘ (Φ ⬝ₘ y))) := by
  have hAκ : A ⊆ₘ κ := subM_trans hA hH₁_sub
  have hBκ : B ⊆ₘ κ := subM_trans hB hH₁_sub
  have hsub_inc : ∀ {n X Y t : M}, X ⊆ₘ Y → t ∈ₘ incTuplesM n X → t ∈ₘ incTuplesM n Y :=
    fun hXY ht => mem_incTuplesM.mpr
      ⟨⟨fun r hr => by
          rcases mem_prodM.mp ((mem_incTuplesM.mp ht).1.1 r hr) with ⟨i, hi, y, hy, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, hXY y hy⟩,
        fun i hi => by
          obtain ⟨y, hy, hiy, huniq⟩ := (mem_incTuplesM.mp ht).1.2 i hi
          exact ⟨y, hXY y hy, hiy, huniq⟩⟩, (mem_incTuplesM.mp ht).2⟩
  -- Key pairwise preservation lemma: for any `(p₁, t₁)` and `(p₂, t₂)` in `A`:
  -- `sndM p₁ ⬝ₘ t₁ = sndM p₂ ⬝ₘ t₂ ↔ sndM p₁ ⬝ₘ compM g t₁ _ = sndM p₂ ⬝ₘ compM g t₂ _`,
  -- and similarly for `∈ₘ`!
  have hpair_pres : ∀ p₁ t₁ p₂ t₂ : M, p₁ ∈ₘ T → p₂ ∈ₘ T →
      t₁ ∈ₘ incTuplesM (fstM p₁) A → t₂ ∈ₘ incTuplesM (fstM p₂) A →
      ((sndM p₁ ⬝ₘ t₁) = (sndM p₂ ⬝ₘ t₂) ↔
        (sndM p₁ ⬝ₘ compM g t₁ (fstM p₁)) = (sndM p₂ ⬝ₘ compM g t₂ (fstM p₂))) ∧
      ((sndM p₁ ⬝ₘ t₁) ∈ₘ (sndM p₂ ⬝ₘ t₂) ↔
        (sndM p₁ ⬝ₘ compM g t₁ (fstM p₁)) ∈ₘ (sndM p₂ ⬝ₘ compM g t₂ (fstM p₂))) := by
    intro p₁ t₁ p₂ t₂ hp₁ hp₂ ht₁ ht₂
    have hk₁ : fstM p₁ ∈ₘ omegaM M := (hT_ops p₁ hp₁).1
    have hk₂ : fstM p₂ ∈ₘ omegaM M := (hT_ops p₂ hp₂).1
    have hW₁_fin : ranM t₁ ∈ₘ finSubM A := mem_finSubM.mpr
      ⟨fun y hy => by rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact (opairM_mem_prodM.mp ((mem_incTuplesM.mp ht₁).1.1 _ hiy)).2,
       isFiniteM_iff_cardM_mem_omegaM.mpr ((ordCollapseM_ranM_incTuplesM hκ.1.1 hAκ hk₁ ht₁).2.symm ▸ hk₁)⟩
    have hW₂_fin : ranM t₂ ∈ₘ finSubM A := mem_finSubM.mpr
      ⟨fun y hy => by rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact (opairM_mem_prodM.mp ((mem_incTuplesM.mp ht₂).1.1 _ hiy)).2,
       isFiniteM_iff_cardM_mem_omegaM.mpr ((ordCollapseM_ranM_incTuplesM hκ.1.1 hAκ hk₂ ht₂).2.symm ▸ hk₂)⟩
    let W := ranM t₁ ∪ₘ ranM t₂
    have hW_fin : W ∈ₘ finSubM A := mem_finSubM.mpr
      ⟨fun z hz => (mem_unionM.mp hz).elim ((mem_finSubM.mp hW₁_fin).1 z) ((mem_finSubM.mp hW₂_fin).1 z),
       isFiniteM_union (mem_finSubM.mp hW₁_fin).2 (mem_finSubM.mp hW₂_fin).2⟩
    have hWκ : W ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => hAκ z ((mem_finSubM.mp hW_fin).1 z hz), (mem_finSubM.mp hW_fin).2⟩
    obtain ⟨hw_κ, hw_ran⟩ := ordCollapseM_mem_incTuplesM hκ.1.1 hWκ
    have hKω : cardM W ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hW_fin).2
    have hw_A : ordCollapseM W ∈ₘ incTuplesM (cardM W) A := by
      obtain ⟨hf, hinc⟩ := mem_incTuplesM.mp hw_κ
      refine mem_incTuplesM.mpr ⟨⟨fun r hr => ?_, fun j hj => ?_⟩, hinc⟩
      · rcases mem_prodM.mp (hf.1 r hr) with ⟨j, hj, y, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hj, (mem_finSubM.mp hW_fin).1 y (hw_ran ▸ mem_ranM.mpr ⟨j, hr⟩)⟩
      · obtain ⟨y, _, hjy, huniq⟩ := hf.2 j hj
        exact ⟨y, (mem_finSubM.mp hW_fin).1 y (hw_ran ▸ mem_ranM.mpr ⟨j, hjy⟩), hjy, huniq⟩
    have hsub₁ : ranM t₁ ⊆ₘ ranM (ordCollapseM W) := by rw [hw_ran]; exact fun z hz => mem_unionM.mpr (Or.inl hz)
    have hsub₂ : ranM t₂ ⊆ₘ ranM (ordCollapseM W) := by rw [hw_ran]; exact fun z hz => mem_unionM.mpr (Or.inr hz)
    obtain ⟨q₁, hq₁T, hfq₁, hq₁eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hp₁ rfl hKω (hsub_inc hAκ ht₁) hw_κ hsub₁
    obtain ⟨q₂, hq₂T, hfq₂, hq₂eq⟩ := lift_tuple_op hκ.1.1 hT_ops hProj hComp hp₂ rfl hKω (hsub_inc hAκ ht₂) hw_κ hsub₂
    -- Apply `hq₁eq, hq₂eq` both to `id_W` and to `g ↾ W`!
    have hWsubA : ranM (ordCollapseM W) ⊆ₘ A := hw_ran.symm ▸ (mem_finSubM.mp hW_fin).1
    have hWsubκ : ranM (ordCollapseM W) ⊆ₘ κ := subM_trans hWsubA hAκ
    let idW := mkFuncM (ranM (ordCollapseM W)) Def2.eq
    have hidW_fn : IsFuncM idW (ranM (ordCollapseM W)) κ := isFuncM_mkFuncM Def2.eq fun z hz => hWsubκ z hz
    have hidW_comp : ∀ {n t : M}, t ∈ₘ incTuplesM n κ → ranM t ⊆ₘ ranM (ordCollapseM W) → compM idW t n = t :=
      fun {n t} ht hsub => by
        obtain ⟨hf, _⟩ := mem_incTuplesM.mp ht
        have hfW : IsFuncM t n (ranM (ordCollapseM W)) :=
          ⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y (mem_ranM.mpr ⟨i, hr⟩)⟩,
           fun i hi => by obtain ⟨y, _, hiy, huniq⟩ := hf.2 i hi; exact ⟨y, hsub y (mem_ranM.mpr ⟨i, hiy⟩), hiy, huniq⟩⟩
        apply func_extM (isFuncM_compM hfW hidW_fn) hf
        intro i hi; rw [appM_compM hfW hidW_fn hi, appM_mkFuncM Def2.eq (fun z hz => hWsubκ z hz) (appM_mem hfW hi)]
    let gW := restrictM g (ranM (ordCollapseM W))
    have hgW_fn : IsFuncM gW (ranM (ordCollapseM W)) κ :=
      ⟨fun r hr => by
        rcases mem_restrictM.mp hr with ⟨hrg, a, ha, b, rfl⟩
        exact opairM_mem_prodM.mpr ⟨ha, hBκ b (opairM_mem_prodM.mp (hg_bij.1.1.1 _ hrg)).2⟩,
       fun a ha => by
        obtain ⟨b, hb, hab, huniq⟩ := hg_bij.1.1.2 a (hWsubA a ha)
        exact ⟨b, hBκ b hb, mem_restrictM.mpr ⟨hab, a, ha, b, rfl⟩, fun y hy => huniq y (mem_restrictM.mp hy).1⟩⟩
    have hgW_comp : ∀ {n t : M}, t ∈ₘ incTuplesM n A → ranM t ⊆ₘ ranM (ordCollapseM W) →
        compM gW t n = compM g t n := fun {n t} ht hsub => by
      obtain ⟨hf, _⟩ := mem_incTuplesM.mp ht
      have hfW : IsFuncM t n (ranM (ordCollapseM W)) :=
        ⟨fun r hr => by rcases mem_prodM.mp (hf.1 r hr) with ⟨i, hi, y, _, rfl⟩; exact opairM_mem_prodM.mpr ⟨hi, hsub y (mem_ranM.mpr ⟨i, hr⟩)⟩,
         fun i hi => by obtain ⟨y, _, hiy, huniq⟩ := hf.2 i hi; exact ⟨y, hsub y (mem_ranM.mpr ⟨i, hiy⟩), hiy, huniq⟩⟩
      have hg_κ : IsFuncM g A κ :=
        ⟨fun r hr => by rcases mem_prodM.mp (hg_bij.1.1.1 r hr) with ⟨a, ha, b, hb, rfl⟩; exact opairM_mem_prodM.mpr ⟨ha, hBκ b hb⟩,
         fun a ha => by obtain ⟨b, hb, hab, huniq⟩ := hg_bij.1.1.2 a ha; exact ⟨b, hBκ b hb, hab, huniq⟩⟩
      apply func_extM (isFuncM_compM hfW hgW_fn) (isFuncM_compM hf hg_κ)
      intro i hi
      rw [appM_compM hfW hgW_fn hi, appM_compM hf hg_κ hi]
      exact appM_restrict hg_bij.1.1 hWsubA (appM_mem hfW hi)
    have hq₁_id : (sndM q₁ ⬝ₘ ordCollapseM W) = (sndM p₁ ⬝ₘ t₁) := by
      have h := hq₁eq idW hidW_fn
      rwa [hidW_comp hw_κ (subM_refl _), hidW_comp (hsub_inc hAκ ht₁) hsub₁] at h
    have hq₂_id : (sndM q₂ ⬝ₘ ordCollapseM W) = (sndM p₂ ⬝ₘ t₂) := by
      have h := hq₂eq idW hidW_fn
      rwa [hidW_comp hw_κ (subM_refl _), hidW_comp (hsub_inc hAκ ht₂) hsub₂] at h
    have hq₁_g : (sndM q₁ ⬝ₘ compM g (ordCollapseM W) (cardM W)) = (sndM p₁ ⬝ₘ compM g t₁ (fstM p₁)) := by
      have h := hq₁eq gW hgW_fn
      rwa [hgW_comp hw_A (subM_refl _), hgW_comp ht₁ hsub₁] at h
    have hq₂_g : (sndM q₂ ⬝ₘ compM g (ordCollapseM W) (cardM W)) = (sndM p₂ ⬝ₘ compM g t₂ (fstM p₂)) := by
      have h := hq₂eq gW hgW_fn
      rwa [hgW_comp hw_A (subM_refl _), hgW_comp ht₂ hsub₂] at h
    have hw_H₁ : ordCollapseM W ∈ₘ incTuplesM (cardM W) H₁ := hsub_inc hA hw_A
    have hgw_H₁ : compM g (ordCollapseM W) (cardM W) ∈ₘ incTuplesM (cardM W) H₁ :=
      hsub_inc hB (compM_mem_incTuplesM hg_bij.1.1 hg_inc hw_A)
    have hh := hHom q₁ q₂ (cardM W) (ordCollapseM W) (compM g (ordCollapseM W) (cardM W))
      hq₁T hq₂T hKω hfq₁ hfq₂ hw_H₁ hgw_H₁
    rw [← hq₁_id, ← hq₂_id, ← hq₁_g, ← hq₂_g]
    exact hh
  -- Now verify `evalIsoM κ T A B g` is a bijection preserving `∈ₘ`!
  set Φ := evalIsoM κ T A B g
  have hmem_Φ : ∀ x y : M, opairM x y ∈ₘ Φ ↔
      x ∈ₘ evalTM κ T A ∧ y ∈ₘ evalTM κ T B ∧
      ∃ p t : M, p ∈ₘ T ∧ t ∈ₘ incTuplesM (fstM p) A ∧
        (sndM p ⬝ₘ t) = x ∧ (sndM p ⬝ₘ compM g t (fstM p)) = y := fun x y => by
    dsimp only [Φ, evalIsoM]
    rw [mem_sepM (def1_evalIsoM T A g), opairM_mem_prodM, fstM_opairM, sndM_opairM]
    tauto
  have hΦ_fn : IsFuncM Φ (evalTM κ T A) (evalTM κ T B) := by
    refine ⟨fun q hq => ((mem_sepM (def1_evalIsoM T A g)).mp hq).1, fun x hx => ?_⟩
    rcases (mem_evalTM hT_ops hAκ).mp hx with ⟨p, hp, t, ht, rfl⟩
    have hy : (sndM p ⬝ₘ compM g t (fstM p)) ∈ₘ evalTM κ T B :=
      (mem_evalTM hT_ops hBκ).mpr ⟨p, hp, compM g t (fstM p), compM_mem_incTuplesM hg_bij.1.1 hg_inc ht, rfl⟩
    refine ⟨sndM p ⬝ₘ compM g t (fstM p), hy, (hmem_Φ _ _).mpr ⟨hx, hy, p, t, hp, ht, rfl, rfl⟩, fun y' hy' => ?_⟩
    rcases (hmem_Φ _ _).mp hy' with ⟨_, _, p', t', hp', ht', hxe, hye⟩
    exact hye.symm.trans (((hpair_pres p' t' p t hp' hp ht' ht).1.mp hxe))
  have hΦ_app : ∀ p t : M, p ∈ₘ T → t ∈ₘ incTuplesM (fstM p) A →
      (Φ ⬝ₘ (sndM p ⬝ₘ t)) = (sndM p ⬝ₘ compM g t (fstM p)) := fun p t hp ht => by
    have hx : (sndM p ⬝ₘ t) ∈ₘ evalTM κ T A := (mem_evalTM hT_ops hAκ).mpr ⟨p, hp, t, ht, rfl⟩
    have hy : (sndM p ⬝ₘ compM g t (fstM p)) ∈ₘ evalTM κ T B :=
      (mem_evalTM hT_ops hBκ).mpr ⟨p, hp, compM g t (fstM p), compM_mem_incTuplesM hg_bij.1.1 hg_inc ht, rfl⟩
    exact appM_eq_of_mem hΦ_fn ((hmem_Φ _ _).mpr ⟨hx, hy, p, t, hp, ht, rfl, rfl⟩)
  have hΦ_inj : IsInjM Φ (evalTM κ T A) (evalTM κ T B) := ⟨hΦ_fn, fun x₁ hx₁ x₂ hx₂ heq => by
    rcases (mem_evalTM hT_ops hAκ).mp hx₁ with ⟨p₁, hp₁, t₁, ht₁, rfl⟩
    rcases (mem_evalTM hT_ops hAκ).mp hx₂ with ⟨p₂, hp₂, t₂, ht₂, rfl⟩
    rw [hΦ_app p₁ t₁ hp₁ ht₁, hΦ_app p₂ t₂ hp₂ ht₂] at heq
    exact (hpair_pres p₁ t₁ p₂ t₂ hp₁ hp₂ ht₁ ht₂).1.mpr heq⟩
  have hΦ_surj : ∀ y : M, y ∈ₘ evalTM κ T B → ∃ x : M, x ∈ₘ evalTM κ T A ∧ (Φ ⬝ₘ x) = y := fun y hy => by
    rcases (mem_evalTM hT_ops hBκ).mp hy with ⟨p, hp, s, hs, rfl⟩
    have hginv_bij := isBijM_invFuncM hg_bij
    have hginv_inc : ∀ b₁ b₂ : M, b₁ ∈ₘ B → b₂ ∈ₘ B → b₁ ∈ₘ b₂ →
        (invFuncM g B ⬝ₘ b₁) ∈ₘ (invFuncM g B ⬝ₘ b₂) := fun b₁ b₂ hb₁ hb₂ h12 => by
      have ha₁ := appM_mem hginv_bij.1.1 hb₁
      have ha₂ := appM_mem hginv_bij.1.1 hb₂
      rcases ord_trichotomy (isOrdinalM_mem hκ.1.1 (hAκ _ ha₁)) (isOrdinalM_mem hκ.1.1 (hAκ _ ha₂)) with hlt | heq | hgt
      · exact hlt
      · exfalso
        have : b₁ = b₂ := by
          rw [← appM_invFuncM_right hg_bij hb₁, ← appM_invFuncM_right hg_bij hb₂, heq]
        exact mem_irreflM b₁ (this ▸ h12)
      · exfalso
        have hrev := hg_inc _ _ ha₂ ha₁ hgt
        rw [appM_invFuncM_right hg_bij hb₁, appM_invFuncM_right hg_bij hb₂] at hrev
        exact mem_irreflM b₁ ((isOrdinalM_mem hκ.1.1 (hBκ b₁ hb₁)).1 b₂ hrev b₁ h12)
    let t := compM (invFuncM g B) s (fstM p)
    have ht_A : t ∈ₘ incTuplesM (fstM p) A := compM_mem_incTuplesM hginv_bij.1.1 hginv_inc hs
    have hgt_eq : compM g t (fstM p) = s := by
      obtain ⟨hs_fn, _⟩ := mem_incTuplesM.mp hs
      obtain ⟨ht_fn, _⟩ := mem_incTuplesM.mp ht_A
      apply func_extM (isFuncM_compM ht_fn hg_bij.1.1) hs_fn
      intro i hi
      rw [appM_compM ht_fn hg_bij.1.1 hi, appM_compM hs_fn hginv_bij.1.1 hi,
          appM_invFuncM_right hg_bij (appM_mem hs_fn hi)]
    exact ⟨sndM p ⬝ₘ t, (mem_evalTM hT_ops hAκ).mpr ⟨p, hp, t, ht_A, rfl⟩,
      (hΦ_app p t hp ht_A).trans (by rw [hgt_eq])⟩
  refine ⟨⟨hΦ_inj, hΦ_surj⟩, hΦ_app, fun x₁ x₂ hx₁ hx₂ => ?_⟩
  rcases (mem_evalTM hT_ops hAκ).mp hx₁ with ⟨p₁, hp₁, t₁, ht₁, rfl⟩
  rcases (mem_evalTM hT_ops hAκ).mp hx₂ with ⟨p₂, hp₂, t₂, ht₂, rfl⟩
  rw [hΦ_app p₁ t₁ hp₁ ht₁, hΦ_app p₂ t₂ hp₂ ht₂]
  exact (hpair_pres p₁ t₁ p₂ t₂ hp₁ hp₂ ht₁ ht₂).2

/-- Helper: given any `ω`-block `E ⊆ H₁` (`IsFuncM e ω E` strictly increasing) and any finite
subset `F ⊆ E` and `m ∈ ω`, there exists a finite subset `M' ∈ finSubM E` of cardinality `m`
strictly above all elements of `F`. -/
lemma exists_fin_above_in_block {κ e m F : M}
    (hκ : IsOrdinalM κ) (he : e ∈ₘ incTuplesM (omegaM M) κ)
    (hm : m ∈ₘ omegaM M) (hF_fin : F ∈ₘ finSubM (ranM e)) :
    ∃ M' : M, M' ∈ₘ finSubM (ranM e) ∧ cardM M' = m ∧
      ∀ a b : M, a ∈ₘ F → b ∈ₘ M' → a ∈ₘ b := by
  obtain ⟨he_fn, he_inc⟩ := mem_incTuplesM.mp he
  -- Every finite subset `F ⊆ ranM e` has a strict upper bound `e ⬝ₘ N` for some `N ∈ ω`!
  have hex_N : ∃ N : M, N ∈ₘ omegaM M ∧ ∀ a : M, a ∈ₘ F → a ∈ₘ (e ⬝ₘ N) := by
    have hFκ : F ∈ₘ finSubM κ := mem_finSubM.mpr ⟨fun z hz => by
      rcases mem_ranM.mp ((mem_finSubM.mp hF_fin).1 z hz) with ⟨n, hn⟩
      exact (opairM_mem_prodM.mp (he_fn.1 _ hn)).2, (mem_finSubM.mp hF_fin).2⟩
    obtain ⟨hf_inc, hf_ran⟩ := ordCollapseM_mem_incTuplesM hκ hFκ
    have hcF : cardM F ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hF_fin).2
    by_cases h0 : cardM F = emptyM M
    · refine ⟨emptyM M, natToM_mem_omegaM 0, fun a ha => ?_⟩
      obtain ⟨i, hi, _⟩ := (ordCollapseM_fin_dom hκ (mem_finSubM.mp hFκ).1 (mem_finSubM.mp hFκ).2).2.1.2 a ha
      exact (notMem_emptyM i (h0 ▸ hi)).elim
    · -- `cardM F` is a nonzero natural number `succOrdM r`, so its max element is `ordCollapseM F ⬝ₘ r = e ⬝ₘ n₀`, take `N = succOrdM n₀`!
      have hpred : ∃ r : M, r ∈ₘ omegaM M ∧ cardM F = succOrdM r := by
        have hQ : Def1 M (fun k => k ≠ emptyM M → ∃ r : M, r ∈ₘ omegaM M ∧ k = succOrdM r) :=
          (Def1.eq_const (emptyM M)).not.imp (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
            (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
        exact omegaM_ind hQ (fun h => (h rfl).elim) (fun r hr _ _ => ⟨r, hr, rfl⟩) (cardM F) hcF h0
      obtain ⟨r, hrω, hceq⟩ := hpred
      have hrmax : r ∈ₘ cardM F := hceq.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
      have hmax_F : (ordCollapseM F ⬝ₘ r) ∈ₘ F :=
        appM_mem (ordCollapseM_fin_dom hκ (mem_finSubM.mp hFκ).1 (mem_finSubM.mp hFκ).2).2.1.1.1 hrmax
      rcases mem_ranM.mp ((mem_finSubM.mp hF_fin).1 _ hmax_F) with ⟨n₀, hn₀⟩
      have hn₀ω : n₀ ∈ₘ omegaM M := (opairM_mem_prodM.mp (he_fn.1 _ hn₀)).1
      have heq0 : (e ⬝ₘ n₀) = (ordCollapseM F ⬝ₘ r) := appM_eq_of_mem he_fn hn₀
      refine ⟨succOrdM n₀, mem_omegaM_succ hn₀ω, fun a ha => ?_⟩
      have hspec := ordCollapseM_fin_dom hκ (mem_finSubM.mp hFκ).1 (mem_finSubM.mp hFκ).2
      obtain ⟨i, hi, haeq⟩ := hspec.2.1.2 a ha
      have hstep : (e ⬝ₘ n₀) ∈ₘ (e ⬝ₘ succOrdM n₀) :=
        he_inc n₀ (succOrdM n₀) hn₀ω (mem_omegaM_succ hn₀ω) (mem_succOrdM.mpr (Or.inl rfl))
      rw [hceq] at hi
      rcases mem_succOrdM.mp hi with rfl | hir
      · rw [← haeq, ← heq0]; exact hstep
      · have hilt : a ∈ₘ (ordCollapseM F ⬝ₘ r) := by
          rw [← haeq]; exact (hspec.2.2 i r (hceq.symm ▸ mem_succOrdM.mpr (Or.inr hir)) hrmax).mp hir
        rw [← heq0] at hilt
        exact (isOrdinalM_mem hκ (appM_mem he_fn (mem_omegaM_succ hn₀ω))).1 _ hstep a hilt
  obtain ⟨N, hNω, hNbd⟩ := hex_N
  -- Now by induction on `m ∈ ω`, build `M' ∈ finSubM (ranM e)` of cardinality `m` with `∀ b ∈ M', e ⬝ₘ N ⊆ₘ b` (hence `a ∈ b` for `a ∈ F`)!
  have hQ : Def1 M (fun k => ∃ M' : M, M' ∈ₘ finSubM (ranM e) ∧ cardM M' = k ∧
      ∀ b : M, b ∈ₘ M' → (e ⬝ₘ N) ⊆ₘ b) := by
    have h2 : Def2 M (fun k M' => M' ∈ₘ finSubM (ranM e) ∧ cardM M' = k ∧ ∀ b : M, b ∈ₘ M' → (e ⬝ₘ N) ⊆ₘ b) := by
      have c1 : Def2 M (fun _ M' => M' ∈ₘ finSubM (ranM e)) := Def2.of_def1_right (Def1.mem_const (finSubM (ranM e)))
      have c2 : Def2 M (fun k M' => cardM M' = k) := defFn1_cardM.swap
      have c3 : Def2 M (fun _ M' => ∀ b : M, b ∈ₘ M' → (e ⬝ₘ N) ⊆ₘ b) :=
        Def2.of_def1_right (Def1.all_of_def2 (Def2.mem.swap.imp (Def2.of_def1_right (Def1.of_def2_left (e ⬝ₘ N) def2_subM))))
      exact c1.and (c2.and c3)
    exact Def1.ex_of_def2 h2
  obtain ⟨M', hM'fin, hM'card, hM'ge⟩ := omegaM_ind hQ
    ⟨emptyM M, mem_finSubM.mpr ⟨emptyM_sub _, isFiniteM_empty⟩,
      cardM_eq_self (omegaM_mem_isCardinal (natToM_mem_omegaM 0)), fun _ h => (notMem_emptyM _ h).elim⟩
    (fun k hk ⟨M₁, hM₁fin, hM₁card, hM₁ge⟩ => by
      -- Pick `n_new` above all indices of `M₁` and `N`: by repeating the exact same max trick on `M₁ ∪ {e ⬝ₘ N}`!
      have hU_fin : (insertM (e ⬝ₘ N) M₁) ∈ₘ finSubM (ranM e) := mem_finSubM.mpr
        ⟨fun z hz => (mem_insertM.mp hz).elim (fun h => h ▸ mem_ranM.mpr ⟨N, opairM_appM_mem he_fn hNω⟩)
           ((mem_finSubM.mp hM₁fin).1 z),
         isFiniteM_insert (mem_finSubM.mp hM₁fin).2⟩
      have hU_κ : (insertM (e ⬝ₘ N) M₁) ∈ₘ finSubM κ := mem_finSubM.mpr
        ⟨fun z hz => by rcases mem_ranM.mp ((mem_finSubM.mp hU_fin).1 z hz) with ⟨n, hn⟩; exact (opairM_mem_prodM.mp (he_fn.1 _ hn)).2,
         (mem_finSubM.mp hU_fin).2⟩
      have hcU_ne : cardM (insertM (e ⬝ₘ N) M₁) ≠ emptyM M := fun h0 => by
        have h1 := (ordCollapseM_fin_dom hκ (mem_finSubM.mp hU_κ).1 (mem_finSubM.mp hU_κ).2).2.1.2 (e ⬝ₘ N) (mem_insertM.mpr (Or.inl rfl))
        obtain ⟨i, hi, _⟩ := h1; exact notMem_emptyM i (h0 ▸ hi)
      have hcU_ω : cardM (insertM (e ⬝ₘ N) M₁) ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp (mem_finSubM.mp hU_fin).2
      have hpred : ∃ r : M, r ∈ₘ omegaM M ∧ cardM (insertM (e ⬝ₘ N) M₁) = succOrdM r := by
        have hQ' : Def1 M (fun k => k ≠ emptyM M → ∃ r : M, r ∈ₘ omegaM M ∧ k = succOrdM r) :=
          (Def1.eq_const (emptyM M)).not.imp (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
            (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
        exact omegaM_ind hQ' (fun h => (h rfl).elim) (fun r hr _ _ => ⟨r, hr, rfl⟩) _ hcU_ω hcU_ne
      obtain ⟨r, _, hceq⟩ := hpred
      obtain ⟨hfU, hfU_ran⟩ := ordCollapseM_mem_incTuplesM hκ hU_κ
      have hmax_U : (ordCollapseM (insertM (e ⬝ₘ N) M₁) ⬝ₘ r) ∈ₘ insertM (e ⬝ₘ N) M₁ :=
        appM_mem (ordCollapseM_fin_dom hκ (mem_finSubM.mp hU_κ).1 (mem_finSubM.mp hU_κ).2).2.1.1.1
          (hceq.symm ▸ mem_succOrdM.mpr (Or.inl rfl))
      rcases mem_ranM.mp ((mem_finSubM.mp hU_fin).1 _ hmax_U) with ⟨n₁, hn₁⟩
      have hn₁ω : n₁ ∈ₘ omegaM M := (opairM_mem_prodM.mp (he_fn.1 _ hn₁)).1
      have heq1 : (e ⬝ₘ n₁) = (ordCollapseM (insertM (e ⬝ₘ N) M₁) ⬝ₘ r) := appM_eq_of_mem he_fn hn₁
      let bnew := e ⬝ₘ succOrdM n₁
      have hbnew_ran : bnew ∈ₘ ranM e := mem_ranM.mpr ⟨succOrdM n₁, opairM_appM_mem he_fn (mem_omegaM_succ hn₁ω)⟩
      have hall_lt : ∀ z : M, z ∈ₘ insertM (e ⬝ₘ N) M₁ → z ∈ₘ bnew := fun z hz => by
        have hspec := ordCollapseM_fin_dom hκ (mem_finSubM.mp hU_κ).1 (mem_finSubM.mp hU_κ).2
        obtain ⟨i, hi, hzeq⟩ := hspec.2.1.2 z hz
        have hstep : (e ⬝ₘ n₁) ∈ₘ bnew := he_inc n₁ (succOrdM n₁) hn₁ω (mem_omegaM_succ hn₁ω) (mem_succOrdM.mpr (Or.inl rfl))
        rw [hceq] at hi
        rcases mem_succOrdM.mp hi with rfl | hir
        · rw [← hzeq, ← heq1]; exact hstep
        · have hilt : z ∈ₘ (e ⬝ₘ n₁) := by
            rw [heq1, ← hzeq]; exact (hspec.2.2 i r (hceq.symm ▸ mem_succOrdM.mpr (Or.inr hir)) (hceq.symm ▸ mem_succOrdM.mpr (Or.inl rfl))).mp hir
          exact (isOrdinalM_mem hκ (appM_mem he_fn (mem_omegaM_succ hn₁ω))).1 _ hstep z hilt
      have hnot_in : ¬ (bnew ∈ₘ M₁) := fun hm => mem_irreflM bnew (hall_lt bnew (mem_insertM.mpr (Or.inr hm)))
      -- `cardM (insertM bnew M₁) = succOrdM (cardM M₁) = succOrdM k`!
      have hcard_ins : cardM (insertM bnew M₁) = succOrdM k := by
        have hM₁eq : CardEqM k M₁ := hM₁card ▸ cardM_cardEq M₁
        obtain ⟨f, hf_bij⟩ := hM₁eq
        let f' := insertM (opairM k bnew) f
        have hf'_bij : IsBijM f' (succOrdM k) (insertM bnew M₁) := by
          have hf'_fn : IsFuncM f' (succOrdM k) (insertM bnew M₁) :=
            ⟨fun q hq => by
              rcases mem_insertM.mp hq with rfl | hqf
              · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), mem_insertM.mpr (Or.inl rfl)⟩
              · rcases mem_prodM.mp (hf_bij.1.1.1 q hqf) with ⟨a, ha, b, hb, rfl⟩
                exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr ha), mem_insertM.mpr (Or.inr hb)⟩,
             fun i hi => by
              rcases mem_succOrdM.mp hi with heq | hik
              · rw [heq]
                refine ⟨bnew, mem_insertM.mpr (Or.inl rfl), mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
                rcases mem_insertM.mp hy with h | h
                · exact (opairM_inj h).2
                · exact (mem_irreflM k (opairM_mem_prodM.mp (hf_bij.1.1.1 _ h)).1).elim
              · obtain ⟨b, hb, hib, huniq⟩ := hf_bij.1.1.2 i hik
                refine ⟨b, mem_insertM.mpr (Or.inr hb), mem_insertM.mpr (Or.inr hib), fun y hy => ?_⟩
                rcases mem_insertM.mp hy with h | h
                · exact (mem_irreflM k ((opairM_inj h).1 ▸ hik)).elim
                · exact huniq y h⟩
          refine ⟨⟨hf'_fn, fun i₁ hi₁ i₂ hi₂ heq => ?_⟩, fun y hy => ?_⟩
          · have happ_k : (f' ⬝ₘ k) = bnew := appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inl rfl))
            have happ_lt : ∀ i : M, i ∈ₘ k → (f' ⬝ₘ i) = (f ⬝ₘ i) := fun i hi =>
              appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hf_bij.1.1 hi)))
            rcases mem_succOrdM.mp hi₁ with rfl | h1 <;> rcases mem_succOrdM.mp hi₂ with rfl | h2
            · rfl
            · rw [happ_k, happ_lt i₂ h2] at heq; exact (hnot_in (heq ▸ appM_mem hf_bij.1.1 h2)).elim
            · rw [happ_k, happ_lt i₁ h1] at heq; exact (hnot_in (heq.symm ▸ appM_mem hf_bij.1.1 h1)).elim
            · rw [happ_lt i₁ h1, happ_lt i₂ h2] at heq; exact hf_bij.1.2 i₁ h1 i₂ h2 heq
          · rcases mem_insertM.mp hy with rfl | hyM₁
            · exact ⟨k, mem_succOrdM.mpr (Or.inl rfl), appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inl rfl))⟩
            · obtain ⟨i, hi, hfi⟩ := hf_bij.2 y hyM₁
              exact ⟨i, mem_succOrdM.mpr (Or.inr hi), (appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hf_bij.1.1 hi)))).trans hfi⟩
        exact (cardEqM_iff_eq (cardM_isCardinal _) (omegaM_mem_isCardinal (mem_omegaM_succ hk))).mp
          (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨f', hf'_bij⟩))
      refine ⟨insertM bnew M₁, mem_finSubM.mpr ⟨fun z hz => (mem_insertM.mp hz).elim (fun h => h ▸ hbnew_ran) ((mem_finSubM.mp hM₁fin).1 z),
          isFiniteM_insert (mem_finSubM.mp hM₁fin).2⟩, hcard_ins, fun b hb => ?_⟩
      rcases mem_insertM.mp hb with rfl | hbM₁
      · exact (isOrdinalM_mem hκ (appM_mem he_fn (mem_omegaM_succ hn₁ω))).1 _ (hall_lt (e ⬝ₘ N) (mem_insertM.mpr (Or.inl rfl)))
      · exact hM₁ge b hbM₁)
    m hm
  exact ⟨M', hM'fin, hM'card, fun a b ha hb => hM'ge b hb a (hNbd a ha)⟩

end Shelah88

end Erdos474
