/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos598.Constructible.Delta0
public import Erdos598.Constructible.Realize
public import Erdos598.Forcing.Cardinals
public import Erdos598.Model.Erdos598M

/-!
# Internal Rank-into-Rank Embedding (`I1`) Analysis

Inside any model `M ⊨ ZFC` satisfying `M ⊨ I1_sentence`:
1. Unpacks `I1_sentence` into a limit ordinal `lam`, `W = vonNeumannM (succOrdM lam)`,
   and a nontrivial function `j : W → W` that is elementary for every standard first-order
   formula `φ : L_ZFC.BoundedFormula Empty n` (`extract_I1EmbeddingM`).
2. Extracts the critical point `κ₀ = crit(j) < lam` with `ω < κ₀` and proves `κ₀` is
   strongly inaccessible (`crit_isRegularCard`, `crit_strongLimit`).
3. Proves the **Bounded-Range Partition Theorem** (`bounded_range_partition`):
   for every `g : bdCountSubM lam → κ₀`, there exist `γ_bd < lam`, `X ⊆ γ_bd` with `|X| = κ₀`,
   and `η < κ₀` such that `g(s) < η` for all `s ∈ countSubM X`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos598
namespace I1

open L_ZFC Model Constructible Forcing

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Unpacking `M ⊨ I1_sentence` into Standard-Formula Elementarity -/

/-- An unpacked internal `I1` embedding inside `M ⊨ ZFC`: a limit ordinal `lam`,
`W = V_{lam+1}`, and a nontrivial `j : W → W` elementary for all standard `L_ZFC`-formulas. -/
structure I1EmbeddingM (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] where
  lam : M
  W : M
  j : M
  hlam_lim : IsLimitOrdM lam
  hW_eq : W = vonNeumannM (succOrdM lam)
  hj_fn : IsFuncM j W W
  hj_nontriv : ∃ x : M, x ∈ₘ W ∧ (j ⬝ₘ x) ≠ x
  hj_elem : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → M),
    (∀ i, xs i ∈ₘ W) → (realizeInM W φ xs ↔ realizeInM W φ (fun i => j ⬝ₘ xs i))

/-- Internal encoding of `L_ZFC.BoundedFormula Empty n` matching `I1_sentence`. -/
private noncomputable def encodeM : ∀ {n : ℕ}, L_ZFC.BoundedFormula Empty n → M
  | n, .falsum => opairM (natToM M 0) (opairM (natToM M n) (natToM M 0))
  | n, .equal t₁ t₂ =>
      opairM (natToM M 1) (opairM (natToM M n)
        (opairM (natToM M (termVarIdx t₁).1) (natToM M (termVarIdx t₂).1)))
  | n, .rel (l := 2) _ ts =>
      opairM (natToM M 2) (opairM (natToM M n)
        (opairM (natToM M (termVarIdx (ts 0)).1) (natToM M (termVarIdx (ts 1)).1)))
  | _, .rel (l := 0) r _ => PEmpty.elim r
  | _, .rel (l := 1) r _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | n, .imp φ ψ => opairM (natToM M 3) (opairM (natToM M n) (opairM (encodeM φ) (encodeM ψ)))
  | n, .all φ => opairM (natToM M 4) (opairM (natToM M n) (encodeM φ))

private lemma encodeM_arity : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n),
    ∃ t p : M, encodeM (M := M) φ = opairM t (opairM (natToM M n) p)
  | _, .falsum => ⟨natToM M 0, natToM M 0, rfl⟩
  | _, .equal _ _ => ⟨natToM M 1, _, rfl⟩
  | _, .rel (l := 0) r _ => PEmpty.elim r
  | _, .rel (l := 1) r _ => PEmpty.elim r
  | _, .rel (l := 2) _ _ => ⟨natToM M 2, _, rfl⟩
  | _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | _, .imp _ _ => ⟨natToM M 3, _, rfl⟩
  | _, .all _ => ⟨natToM M 4, _, rfl⟩

private lemma realize_opair3F_iff {k : ℕ} (p a b c : Fin k) (xs : Fin k → M) :
    (opair3F p a b c).Realize Empty.elim xs ↔ xs p = opairM (xs a) (opairM (xs b) (xs c)) := by
  simp only [opair3F, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_opairF_iff, z0, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨q, hq, hp⟩ => hq ▸ hp, fun hp => ⟨opairM (xs b) (xs c), rfl, hp⟩⟩

private lemma realize_opair4F_iff {k : ℕ} (p a b c d : Fin k) (xs : Fin k → M) :
    (opair4F p a b c d).Realize Empty.elim xs ↔
      xs p = opairM (xs a) (opairM (xs b) (opairM (xs c) (xs d))) := by
  simp only [opair4F, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_opairF_iff, realize_opair3F_iff, z0, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨q, hq, hp⟩ => hq ▸ hp, fun hp => ⟨opairM (xs c) (xs d), rfl, hp⟩⟩

private lemma realize_hasArityF_iff {k : ℕ} (φ m : Fin k) (xs : Fin k → M) :
    (hasArityF φ m).Realize Empty.elim xs ↔ ∃ t p : M, xs φ = opairM t (opairM (xs m) p) := by
  simp only [hasArityF, BoundedFormula.realize_ex, realize_opair3F_iff,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc]

private lemma realize_isSnocF_iff {k : ℕ} (s' s m a : Fin k) (xs : Fin k → M) :
    (isSnocF s' s m a).Realize Empty.elim xs ↔
      ∀ z : M, z ∈ₘ xs s' ↔ z ∈ₘ xs s ∨ z = opairM (xs m) (xs a) := by
  simp only [isSnocF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_memF, realize_opairF_iff, z0, Fin.snoc_last, Fin.snoc_castSucc]

private lemma realize_isSuccOrdF_iff {k : ℕ} (s a : Fin k) (xs : Fin k → M) :
    (isSuccOrdF s a).Realize Empty.elim xs ↔ xs s = succOrdM (xs a) := by
  simp only [realize_isSuccOrdF]
  exact ⟨fun h => extM fun z => (h z).trans (by rw [mem_succOrdM, or_comm]),
    fun h z => by rw [h, mem_succOrdM, or_comm]⟩

private lemma realize_isPowerF_iff {k : ℕ} (P X : Fin k) (xs : Fin k → M) :
    (isPowerF P X).Realize Empty.elim xs ↔ xs P = powersetM (xs X) := by
  simp only [realize_isPowerF]
  exact ⟨fun h => extM fun z => (h z).trans mem_powersetM.symm,
    fun h z => by rw [h]; exact mem_powersetM⟩

private lemma realize_isUnionImgF_iff {k : ℕ} (y V μ : Fin k) (xs : Fin k → M) :
    (isUnionImgF y V μ).Realize Empty.elim xs ↔
      ∀ z : M, z ∈ₘ xs y ↔ ∃ α : M, α ∈ₘ xs μ ∧ ∃ w : M, opairM α w ∈ₘ xs V ∧ z ∈ₘ w := by
  simp only [isUnionImgF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_bexF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_memOpairF_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]

private lemma vonNeumannM_zero : vonNeumannM (emptyM M) = emptyM M :=
  eq_emptyM_iff.mpr fun x hx => by
    rcases (mem_vonNeumannM isOrdinalM_empty).mp hx with ⟨β, hβ, _⟩
    exact notMem_emptyM β hβ

private lemma vonNeumannM_succ {α : M} (hα : IsOrdinalM α) :
    vonNeumannM (succOrdM α) = powersetM (vonNeumannM α) :=
  extM fun _ => (mem_vonNeumannM_succ hα).trans mem_powersetM.symm

private lemma succOrdM_mem_limit {μ α : M} (hμ : IsLimitOrdM μ) (hα : α ∈ₘ μ) :
    succOrdM α ∈ₘ μ := by
  rcases hμ.2.2 α hα with ⟨γ, hγμ, hαγ⟩
  have hαs_ord := isOrdinalM_succ (isOrdinalM_mem hμ.1 hα)
  rcases ord_trichotomy hαs_ord (isOrdinalM_mem hμ.1 hγμ) with hlt | heq | hgt
  · exact hμ.1.1 γ hγμ _ hlt
  · exact heq ▸ hγμ
  · rcases mem_succOrdM.mp hgt with h | h
    · exact (mem_irreflM α (h ▸ hαγ)).elim
    · exact (mem_irreflM γ ((isOrdinalM_mem hμ.1 hγμ).1 α hαγ γ h)).elim

omit hM in
private lemma def1_comp_self {f : M → M} (hf : DefFn1 M f) {R : M → M → Prop} (hR : Def2 M R) :
    Def1 M (fun x => R x (f x)) :=
  (Def1.ex_of_def2 (hf.and hR)).iff_of_equiv fun x =>
    ⟨fun ⟨_, hy, hxy⟩ => hy ▸ hxy, fun h => ⟨f x, rfl, h⟩⟩

private lemma exists_surj_of_cardLeM {A B : M} (hne : ∃ a : M, a ∈ₘ A) (hle : CardLeM A B) :
    ∃ f : M, IsFuncM f B A ∧ ranM f = A := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨e, he_inj⟩ := hle
  let fFn : M → M := fun b =>
    open Classical in
    if h : ∃ a : M, a ∈ₘ A ∧ (e ⬝ₘ a) = b then Classical.choose h else a₀
  have hfFn_def : DefFn1 M fFn := by
    have hex_def : Def1 M (fun b => ∃ a : M, a ∈ₘ A ∧ (e ⬝ₘ a) = b) :=
      Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and
        (Def2.swap (DefFn2.fix_left defFn2_appM e)))
    have hrel : Def2 M (fun b y =>
        (y ∈ₘ A ∧ (e ⬝ₘ y) = b) ∨ (¬ (∃ a : M, a ∈ₘ A ∧ (e ⬝ₘ a) = b) ∧ y = a₀)) :=
      ((Def2.of_def1_right (Def1.mem_const A)).and
        (Def2.swap (DefFn2.fix_left defFn2_appM e))).or
        ((Def2.of_def1_left hex_def.not).and (Def2.of_def1_right (Def1.eq_const a₀)))
    refine hrel.iff_of_equiv fun b y => ?_
    constructor
    · rintro (⟨hy, hey⟩ | ⟨hno, rfl⟩)
      · dsimp only [fFn]; rw [dite_eq_left_of_eq_true (eq_true ⟨y, hy, hey⟩)]
        have hc := Classical.choose_spec (show ∃ a : M, a ∈ₘ A ∧ (e ⬝ₘ a) = b from ⟨y, hy, hey⟩)
        exact he_inj.2 _ hc.1 _ hy (hc.2.trans hey.symm)
      · dsimp only [fFn]; rw [dite_eq_right_of_eq_false (eq_false hno)]
    · intro h
      by_cases hex : ∃ a : M, a ∈ₘ A ∧ (e ⬝ₘ a) = b
      · left; rw [← h]; dsimp only [fFn]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact Classical.choose_spec hex
      · right; exact ⟨hex, by rw [← h]; dsimp only [fFn]; rw [dite_eq_right_of_eq_false (eq_false hex)]⟩
  have hfFn_mem : ∀ b : M, b ∈ₘ B → fFn b ∈ₘ A := fun b _ => by
    dsimp only [fFn]; split_ifs with h; exact (Classical.choose_spec h).1; exact ha₀
  let f : M := mkFuncM B hfFn_def
  have hf_fn : IsFuncM f B A := isFuncM_mkFuncM hfFn_def hfFn_mem
  refine ⟨f, hf_fn, extM fun a => ?_⟩
  rw [mem_ranM]
  constructor
  · rintro ⟨b, hb⟩; exact (opairM_mem_prodM.mp (hf_fn.1 _ hb)).2
  · intro haA
    have hb : (e ⬝ₘ a) ∈ₘ B := appM_mem he_inj.1 haA
    have hval : (f ⬝ₘ (e ⬝ₘ a)) = a := by
      rw [appM_mkFuncM hfFn_def hfFn_mem hb]
      dsimp only [fFn]; rw [dite_eq_left_of_eq_true (eq_true ⟨a, haA, rfl⟩)]
      have hc := Classical.choose_spec (show ∃ x : M, x ∈ₘ A ∧ (e ⬝ₘ x) = (e ⬝ₘ a) from ⟨a, haA, rfl⟩)
      exact he_inj.2 _ hc.1 _ haA hc.2
    have hpair := opairM_appM_mem hf_fn hb
    rw [hval] at hpair
    exact ⟨e ⬝ₘ a, hpair⟩

omit hM in
private lemma realizeInP_mem {P : M → Prop} {k : ℕ} (i j : Fin k) (xs : Fin k → M) :
    realizeInP P (memF i j) xs ↔ xs i ∈ₘ xs j := by
  simp only [memF, Relations.boundedFormula₂, Relations.boundedFormula, realizeInP, termVarIdx]
  rfl

omit hM in
private lemma realizeInP_inf {P : M → Prop} {k : ℕ}
    (φ ψ : L_ZFC.BoundedFormula Empty k) (xs : Fin k → M) :
    realizeInP P (φ ⊓ ψ) xs ↔ realizeInP P φ xs ∧ realizeInP P ψ xs := by
  change ((realizeInP P φ xs → (realizeInP P ψ xs → False)) → False) ↔ _
  tauto

omit hM in
private lemma realizeInP_iff {P : M → Prop} {k : ℕ}
    (φ ψ : L_ZFC.BoundedFormula Empty k) (xs : Fin k → M) :
    realizeInP P (φ ⇔ ψ) xs ↔ (realizeInP P φ xs ↔ realizeInP P ψ xs) := by
  rw [BoundedFormula.iff, realizeInP_inf]
  change ((realizeInP P φ xs → realizeInP P ψ xs) ∧ (realizeInP P ψ xs → realizeInP P φ xs)) ↔ _
  tauto

omit hM in
private lemma realizeInP_all {P : M → Prop} {k : ℕ}
    (ψ : L_ZFC.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    realizeInP P (∀' ψ) xs ↔ ∀ a : M, P a → realizeInP P ψ (Fin.snoc xs a) :=
  Iff.rfl

omit hM in
private lemma realizeInP_imp {P : M → Prop} {k : ℕ}
    (φ ψ : L_ZFC.BoundedFormula Empty k) (xs : Fin k → M) :
    realizeInP P (φ ⟹ ψ) xs ↔ (realizeInP P φ xs → realizeInP P ψ xs) :=
  Iff.rfl

omit hM in
private lemma realizeInP_ex {P : M → Prop} {k : ℕ}
    (ψ : L_ZFC.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    realizeInP P (∃' ψ) xs ↔ ∃ a : M, P a ∧ realizeInP P ψ (Fin.snoc xs a) := by
  change ((∀ a : M, P a → (realizeInP P ψ (Fin.snoc xs a) → False)) → False) ↔ _
  constructor
  · intro h; by_contra hno; push Not at hno; exact h fun a ha hψ => hno a ha hψ
  · rintro ⟨a, ha, hψ⟩ hall; exact hall a ha hψ

omit hM in
private lemma realizeInP_ball {P : M → Prop} {k : ℕ} (i : Fin k)
    (ψ : L_ZFC.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    realizeInP P (ballF i ψ) xs ↔
      ∀ a : M, P a → a ∈ₘ xs i → realizeInP P ψ (Fin.snoc xs a) := by
  simp only [ballF, realizeInP_all, realizeInP_imp, realizeInP_mem, Fin.snoc_last, Fin.snoc_castSucc]

omit hM in
private lemma realizeInP_bex {P : M → Prop} {k : ℕ} (i : Fin k)
    (ψ : L_ZFC.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    realizeInP P (bexF i ψ) xs ↔
      ∃ a : M, P a ∧ a ∈ₘ xs i ∧ realizeInP P ψ (Fin.snoc xs a) := by
  simp only [bexF, realizeInP_ex, realizeInP_inf, realizeInP_mem, Fin.snoc_last, Fin.snoc_castSucc]

omit hM in
private lemma realizeInP_relabelVars {P : M → Prop} {m k : ℕ}
    (g : Fin m → Fin k) (φ : L_ZFC.BoundedFormula Empty m)
    (xs : Fin k → M) (hxs : ∀ i, P (xs i)) :
    realizeInP P (relabelVars g φ) xs ↔ realizeInP P φ (xs ∘ g) := by
  let _ : L_ZFC.Structure {x : M // P x} := subStructure P
  let ys : Fin k → {x : M // P x} := fun i => ⟨xs i, hxs i⟩
  have h1 := realize_subStructure P (relabelVars g φ) ys
  have h2 := realize_subStructure P φ (ys ∘ g)
  have h3 := realize_relabelVars (M := {x : M // P x}) g φ ys
  exact h1.symm.trans (h3.trans h2)

private lemma vonNeumannM_limit {μ : M} (hμ : IsLimitOrdM μ) :
    ∀ z : M, z ∈ₘ vonNeumannM μ ↔ ∃ α : M, α ∈ₘ μ ∧ z ∈ₘ vonNeumannM α := fun z => by
  rw [mem_vonNeumannM hμ.1]
  constructor
  · rintro ⟨β, hβμ, hzβ⟩
    exact ⟨succOrdM β, succOrdM_mem_limit hμ hβμ,
      (mem_vonNeumannM_succ (isOrdinalM_mem hμ.1 hβμ)).mpr hzβ⟩
  · rintro ⟨α, hαμ, hzα⟩
    rcases (mem_vonNeumannM (isOrdinalM_mem hμ.1 hαμ)).mp hzα with ⟨β, hβα, hzβ⟩
    exact ⟨β, hμ.1.1 α hαμ β hβα, hzβ⟩

private lemma vonNeumannM_isTransitive {α : M} (hα : IsOrdinalM α) :
    IsTransitiveM (vonNeumannM α) := by
  have hP : Def1 M (fun β => IsTransitiveM (vonNeumannM β)) := by
    have htr0 : Def1 M (fun X => ∀ a b : M, a ∈ₘ X → b ∈ₘ a → b ∈ₘ X) :=
      Def1.all_of_def2 (Def2.all_of_def3
        ((Def3.of_def2_01 (Def2.swap Def2.mem)).imp
          ((Def3.of_def2_12 (Def2.swap Def2.mem)).imp (Def3.of_def2_02 (Def2.swap Def2.mem)))))
    have htr : Def1 M (IsTransitiveM (M := M)) :=
      Def1.iff_of_equiv (fun _ => ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩) htr0
    exact Def1.comp_fn defFn1_vonNeumannM htr
  refine ord_ind hP (fun β hβ ih => ?_) α hα
  intro x hx y hyx
  rcases (mem_vonNeumannM hβ).mp hx with ⟨γ, hγβ, hxγ⟩
  have hy_in_Vγ : y ∈ₘ vonNeumannM γ := hxγ y hyx
  rcases (mem_vonNeumannM (isOrdinalM_mem hβ hγβ)).mp hy_in_Vγ with ⟨δ, hδγ, hyδ⟩
  exact (mem_vonNeumannM hβ).mpr ⟨δ, hβ.1 γ hγβ δ hδγ, hyδ⟩

private lemma realize_isVNSeqF_unpack {k : ℕ} {V_i lam_i W_i : Fin k}
    {v : Empty → M} {xs : Fin k → M}
    (h : (isVNSeqF V_i lam_i W_i).Realize v xs) :
    IsLimitOrdM (xs lam_i) ∧ xs W_i = vonNeumannM (succOrdM (xs lam_i)) := by
  have hv : v = Empty.elim := funext fun e => e.elim
  subst hv
  simp only [isVNSeqF, BoundedFormula.realize_inf, realize_isLimitOrdF_iff,
    BoundedFormula.realize_ex, realize_isSuccOrdF_iff, realize_isFuncF_iff,
    realize_emptyF, realize_memOpairF_iff, realize_ballF, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_isPowerF_iff, realize_isUnionImgF_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at h
  rcases h with ⟨hlam_lim, lam1, hlam1_def, lam2,
    ⟨⟨⟨⟨⟨hlam2_def, ⟨R, hV_fn⟩⟩, ⟨e, he, hV0⟩⟩, hV_succ⟩, hV_lim⟩, hVW⟩⟩
  have he0 : e = emptyM M := eq_emptyM_iff.mpr he
  subst he0; subst hlam1_def; subst hlam2_def
  set V := xs V_i
  set lam := xs lam_i
  set W := xs W_i
  have hlam1_ord : IsOrdinalM (succOrdM lam) := isOrdinalM_succ hlam_lim.1
  have hlam2_ord : IsOrdinalM (succOrdM (succOrdM lam)) := isOrdinalM_succ hlam1_ord
  have hVN : ∀ α : M, IsOrdinalM α → α ∈ₘ succOrdM (succOrdM lam) →
      (V ⬝ₘ α) = vonNeumannM α := by
    have hP : Def1 M (fun α => α ∈ₘ succOrdM (succOrdM lam) → (V ⬝ₘ α) = vonNeumannM α) :=
      (Def1.mem_const (succOrdM (succOrdM lam))).imp
        (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM V) defFn1_vonNeumannM)
    apply ord_ind hP
    intro α hα ih hα_mem
    rcases ord_cases hα with rfl | ⟨β, hβ, rfl⟩ | hα_lim
    · rw [vonNeumannM_zero]; exact appM_eq_of_mem hV_fn hV0
    · have hβ_lt1 : β ∈ₘ succOrdM lam := by
        rcases mem_succOrdM.mp hα_mem with heq | hlt
        · have h1 := hlam1_ord.1 _ (heq ▸ mem_succOrdM.mpr (Or.inl rfl))
          exact (heq ▸ mem_succOrdM.mpr (Or.inl rfl) : β ∈ₘ succOrdM lam)
        · exact hlam1_ord.1 _ hlt _ (mem_succOrdM.mpr (Or.inl rfl))
      have hβ_lt2 : β ∈ₘ succOrdM (succOrdM lam) := mem_succOrdM.mpr (Or.inr hβ_lt1)
      have hVβ : (V ⬝ₘ β) = vonNeumannM β := ih β (mem_succOrdM.mpr (Or.inl rfl)) hβ_lt2
      have hpow := hV_succ β hβ_lt1 (succOrdM β) rfl (V ⬝ₘ β) (opairM_appM_mem hV_fn hβ_lt2)
        (V ⬝ₘ succOrdM β) (opairM_appM_mem hV_fn hα_mem)
      rw [hpow, hVβ, vonNeumannM_succ hβ]
    · have hu := hV_lim α hα_mem hα_lim (V ⬝ₘ α) (opairM_appM_mem hV_fn hα_mem)
      refine extM fun z => (hu z).trans (by
        rw [vonNeumannM_limit hα_lim z]
        constructor
        · rintro ⟨β, hβα, w, hw, hzw⟩
          have hβ2 : β ∈ₘ succOrdM (succOrdM lam) := hlam2_ord.1 α hα_mem β hβα
          have hweq : w = vonNeumannM β := (appM_eq_of_mem hV_fn hw).symm.trans (ih β hβα hβ2)
          exact ⟨β, hβα, hweq ▸ hzw⟩
        · rintro ⟨β, hβα, hzw⟩
          have hβ2 : β ∈ₘ succOrdM (succOrdM lam) := hlam2_ord.1 α hα_mem β hβα
          exact ⟨β, hβα, vonNeumannM β, ih β hβα hβ2 ▸ opairM_appM_mem hV_fn hβ2, hzw⟩)
  have htop := hVN (succOrdM lam) hlam1_ord (mem_succOrdM.mpr (Or.inl rfl))
  exact ⟨hlam_lim, (appM_eq_of_mem hV_fn hVW).symm.trans htop⟩

private lemma finToTuple_snoc {W : M} {n : ℕ} {xs : Fin n → M} {a : M}
    (hxs : ∀ i, xs i ∈ₘ W) (ha : a ∈ₘ W) :
    ∀ z : M, z ∈ₘ finToTuple (Fin.snoc xs a) ↔
      z ∈ₘ finToTuple xs ∨ z = opairM (natToM M n) a := by
  have h1 := isFuncM_finToTuple hxs
  have h2 := isFuncM_finToTuple (snoc_mem hxs ha)
  intro z
  constructor
  · intro hz
    rcases mem_prodM.mp (h2.1 z hz) with ⟨i, hi, y, _, rfl⟩
    have hy : y = (finToTuple (Fin.snoc xs a) ⬝ₘ i) := (appM_eq_of_mem h2 hz).symm
    rcases mem_succOrdM.mp hi with rfl | hin
    · right
      have hlast : (finToTuple (Fin.snoc xs a) ⬝ₘ natToM M n) = a := by
        simpa [tupleToFin, Fin.snoc_last] using
          congrFun (tupleToFin_finToTuple (snoc_mem hxs ha)) (Fin.last n)
      rw [hy, hlast]
    · left
      rcases mem_natToM_iff_exists.mp hin with ⟨k, rfl⟩
      have hcast : (finToTuple (Fin.snoc xs a) ⬝ₘ natToM M k.1) = xs k := by
        simpa [tupleToFin, Fin.snoc_castSucc] using
          congrFun (tupleToFin_finToTuple (snoc_mem hxs ha)) k.castSucc
      have horig : (finToTuple xs ⬝ₘ natToM M k.1) = xs k :=
        congrFun (tupleToFin_finToTuple hxs) k
      rw [hy, hcast, ← horig]
      exact opairM_appM_mem h1 (natToM_lt_of_lt k.2)
  · rintro (hz | rfl)
    · rcases mem_prodM.mp (h1.1 z hz) with ⟨i, hi, y, _, rfl⟩
      rcases mem_natToM_iff_exists.mp hi with ⟨k, rfl⟩
      have hy : y = xs k :=
        (appM_eq_of_mem h1 hz).symm.trans (congrFun (tupleToFin_finToTuple hxs) k)
      have hcast : (finToTuple (Fin.snoc xs a) ⬝ₘ natToM M k.1) = xs k := by
        simpa [tupleToFin, Fin.snoc_castSucc] using
          congrFun (tupleToFin_finToTuple (snoc_mem hxs ha)) k.castSucc
      rw [hy, ← hcast]
      exact opairM_appM_mem h2 (natToM_lt_of_lt (Nat.lt_succ_of_lt k.2))
    · have hlast : (finToTuple (Fin.snoc xs a) ⬝ₘ natToM M n) = a := by
        simpa [tupleToFin, Fin.snoc_last] using
          congrFun (tupleToFin_finToTuple (snoc_mem hxs ha)) (Fin.last n)
      have hp := opairM_appM_mem h2 (natToM_lt_of_lt (Nat.lt_succ_self n))
      rwa [hlast] at hp

private lemma encM_mem_of_isFormClosedF {k : ℕ} {w_i n0_i n1_i n2_i n3_i n4_i Form_i : Fin k}
    {v : Empty → M} {xs : Fin k → M}
    (hw : xs w_i = omegaM M) (h0 : xs n0_i = natToM M 0) (h1 : xs n1_i = natToM M 1)
    (h2 : xs n2_i = natToM M 2) (h3 : xs n3_i = natToM M 3) (h4 : xs n4_i = natToM M 4)
    (hForm : (isFormClosedF w_i n0_i n1_i n2_i n3_i n4_i Form_i).Realize v xs) :
    ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n), encodeM (M := M) φ ∈ₘ xs Form_i := by
  have hv : v = Empty.elim := funext fun e => e.elim
  subst hv
  simp only [isFormClosedF, BoundedFormula.realize_inf, realize_ballF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_opair3F_iff, realize_opair4F_iff, realize_hasArityF_iff,
    realize_isSuccOrdF_iff, realize_memF,
    z0, z1, z2, z3, Fin.snoc_last, Fin.snoc_castSucc, hw, h0, h1, h2, h3, h4] at hForm
  rcases hForm with ⟨⟨⟨hF_falsum, hF_atom⟩, hF_imp⟩, hF_all⟩
  intro n φ
  induction φ with
  | @falsum m => exact hF_falsum (natToM M m) (Model.natToM_mem_omegaM m) (encodeM .falsum) rfl
  | @equal m t₁ t₂ =>
    exact (hF_atom (natToM M m) (Model.natToM_mem_omegaM m)
      (natToM M (termVarIdx t₁).1) (natToM_lt_of_lt (termVarIdx t₁).2)
      (natToM M (termVarIdx t₂).1) (natToM_lt_of_lt (termVarIdx t₂).2)).1
      (encodeM (.equal t₁ t₂)) rfl
  | @rel m l r ts =>
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | _ + 3, r => exact PEmpty.elim r
    | 2, PUnit.unit =>
      exact (hF_atom (natToM M m) (Model.natToM_mem_omegaM m)
        (natToM M (termVarIdx (ts 0)).1) (natToM_lt_of_lt (termVarIdx (ts 0)).2)
        (natToM M (termVarIdx (ts 1)).1) (natToM_lt_of_lt (termVarIdx (ts 1)).2)).2
        (encodeM (.rel (l := 2) PUnit.unit ts)) rfl
  | @imp m φ ψ ih₁ ih₂ =>
    exact hF_imp (natToM M m) (Model.natToM_mem_omegaM m) (encodeM φ) ih₁ (encodeM ψ) ih₂
      ⟨encodeM_arity φ, encodeM_arity ψ⟩ (encodeM (φ.imp ψ)) rfl
  | @all m φ ih =>
    exact hF_all (natToM M m) (Model.natToM_mem_omegaM m) (natToM M (m + 1)) rfl (encodeM φ) ih
      (encodeM_arity φ) (encodeM φ.all) rfl

private lemma satM_iff_of_isSatRelF {k : ℕ}
    {w_i n0_i n1_i n2_i n3_i n4_i W_i Form_i S_i : Fin k}
    {v : Empty → M} {xs : Fin k → M}
    (hw : xs w_i = omegaM M) (h0 : xs n0_i = natToM M 0) (h1 : xs n1_i = natToM M 1)
    (h2 : xs n2_i = natToM M 2) (h3 : xs n3_i = natToM M 3) (h4 : xs n4_i = natToM M 4)
    (hEnc : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n), encodeM (M := M) φ ∈ₘ xs Form_i)
    (hSat : (isSatRelF w_i n0_i n1_i n2_i n3_i n4_i W_i Form_i S_i).Realize v xs) :
    ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (as : Fin n → M),
      (∀ i, as i ∈ₘ xs W_i) →
      (opairM (encodeM φ) (finToTuple as) ∈ₘ xs S_i ↔ realizeInM (xs W_i) φ as) := by
  have hv : v = Empty.elim := funext fun e => e.elim
  subst hv
  simp only [isSatRelF, BoundedFormula.realize_inf, realize_ballF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_iff, BoundedFormula.realize_ex,
    realize_isFuncF_iff, realize_opair3F_iff, realize_opair4F_iff,
    realize_hasArityF_iff, realize_isSuccOrdF_iff, realize_isSnocF_iff,
    realize_memOpairF_iff, realize_memF,
    z0, z1, z2, z3, z4, z5, z6, Fin.snoc_last, Fin.snoc_castSucc, hw, h0, h1, h2, h3, h4] at hSat
  rcases hSat with ⟨⟨⟨⟨hS_falsum, hS_eq⟩, hS_mem⟩, hS_imp⟩, hS_all⟩
  intro n φ
  induction φ with
  | @falsum m =>
    intro as has
    simp only [realizeInM, realizeInP, iff_false]
    exact hS_falsum (natToM M m) (Model.natToM_mem_omegaM m) (finToTuple as) (isFuncM_finToTuple has)
      (encodeM (.falsum (n := m))) rfl
  | @equal m t₁ t₂ =>
    intro as has
    have hfn := isFuncM_finToTuple has
    have h := hS_eq (natToM M m) (Model.natToM_mem_omegaM m) (finToTuple as) hfn
      (natToM M (termVarIdx t₁).1) (natToM_lt_of_lt (termVarIdx t₁).2)
      (natToM M (termVarIdx t₂).1) (natToM_lt_of_lt (termVarIdx t₂).2)
      (encodeM (.equal t₁ t₂)) rfl
    rw [h]; simp only [realizeInM, realizeInP]
    have ht1 : (finToTuple as ⬝ₘ natToM M (termVarIdx t₁).1) = as (termVarIdx t₁) :=
      congrFun (tupleToFin_finToTuple has) (termVarIdx t₁)
    have ht2 : (finToTuple as ⬝ₘ natToM M (termVarIdx t₂).1) = as (termVarIdx t₂) :=
      congrFun (tupleToFin_finToTuple has) (termVarIdx t₂)
    constructor
    · rintro ⟨y, hy1, hy2⟩
      have e1 : as (termVarIdx t₁) = y := ht1.symm.trans (appM_eq_of_mem hfn hy1)
      have e2 : as (termVarIdx t₂) = y := ht2.symm.trans (appM_eq_of_mem hfn hy2)
      exact e1.trans e2.symm
    · intro heq
      refine ⟨as (termVarIdx t₁), ?_, ?_⟩
      · have hp := opairM_appM_mem hfn (natToM_lt_of_lt (termVarIdx t₁).2)
        rwa [ht1] at hp
      · have hp := opairM_appM_mem hfn (natToM_lt_of_lt (termVarIdx t₂).2)
        rw [ht2, ← heq] at hp; exact hp
  | @rel m l r ts =>
    intro as has
    match l, r with
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | _ + 3, r => exact PEmpty.elim r
    | 2, PUnit.unit =>
      have hfn := isFuncM_finToTuple has
      have h := hS_mem (natToM M m) (Model.natToM_mem_omegaM m) (finToTuple as) hfn
        (natToM M (termVarIdx (ts 0)).1) (natToM_lt_of_lt (termVarIdx (ts 0)).2)
        (natToM M (termVarIdx (ts 1)).1) (natToM_lt_of_lt (termVarIdx (ts 1)).2)
        (encodeM (.rel (l := 2) PUnit.unit ts)) rfl
      rw [h]; simp only [realizeInM, realizeInP]
      have ht0 : (finToTuple as ⬝ₘ natToM M (termVarIdx (ts 0)).1) = as (termVarIdx (ts 0)) :=
        congrFun (tupleToFin_finToTuple has) (termVarIdx (ts 0))
      have ht1 : (finToTuple as ⬝ₘ natToM M (termVarIdx (ts 1)).1) = as (termVarIdx (ts 1)) :=
        congrFun (tupleToFin_finToTuple has) (termVarIdx (ts 1))
      constructor
      · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
        have e0 : as (termVarIdx (ts 0)) = x := ht0.symm.trans (appM_eq_of_mem hfn hx)
        have e1 : as (termVarIdx (ts 1)) = y := ht1.symm.trans (appM_eq_of_mem hfn hy)
        rwa [e0, e1]
      · intro hmem
        refine ⟨as (termVarIdx (ts 0)), as (termVarIdx (ts 1)), ⟨?_, ?_⟩, hmem⟩
        · have hp := opairM_appM_mem hfn (natToM_lt_of_lt (termVarIdx (ts 0)).2)
          rwa [ht0] at hp
        · have hp := opairM_appM_mem hfn (natToM_lt_of_lt (termVarIdx (ts 1)).2)
          rwa [ht1] at hp
  | @imp m φ ψ ih₁ ih₂ =>
    intro as has
    have h := hS_imp (natToM M m) (Model.natToM_mem_omegaM m) (finToTuple as) (isFuncM_finToTuple has)
      (encodeM φ) (hEnc φ) (encodeM ψ) (hEnc ψ) ⟨encodeM_arity φ, encodeM_arity ψ⟩
      (encodeM (φ.imp ψ)) rfl
    rw [h]; simp only [realizeInM, realizeInP]
    exact imp_congr (ih₁ as has) (ih₂ as has)
  | @all m φ ih =>
    intro as has
    have h := hS_all (natToM M m) (Model.natToM_mem_omegaM m) (natToM M (m + 1)) rfl
      (finToTuple as) (isFuncM_finToTuple has) (encodeM φ) (hEnc φ) (encodeM_arity φ)
      (encodeM φ.all) rfl
    rw [h]; simp only [realizeInM, realizeInP]
    constructor
    · intro hall a ha
      exact (ih (Fin.snoc as a) (snoc_mem has ha)).mp
        (hall a ha (finToTuple (Fin.snoc as a)) (finToTuple_snoc has ha))
    · intro hall a ha s' hs'
      have hs'_eq : s' = finToTuple (Fin.snoc as a) :=
        extM fun z => (hs' z).trans (finToTuple_snoc has ha z).symm
      rw [hs'_eq]
      exact (ih (Fin.snoc as a) (snoc_mem has ha)).mpr (hall a ha)

/-- Extract an `I1EmbeddingM M` from any model `M ⊨ ZFC` satisfying `M ⊨ I1_sentence`. -/
theorem extract_I1EmbeddingM (hI1 : M ⊨ I1_sentence) : Nonempty (I1EmbeddingM M) := by
  have hv : (default : Empty → M) = Empty.elim := funext fun e => e.elim
  rw [Sentence.Realize, Formula.Realize, hv] at hI1
  simp only [I1_sentence, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isOmegaF_iff, realize_emptyF, realize_isSuccOrdF_iff,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc] at hI1
  rcases hI1 with ⟨w, hw, n0, hn0, n1, hn1, n2, hn2, n3, hn3, n4, hn4,
    lam, V, W, hVN_real, Form, S, ⟨hForm_real, hSat_real⟩, j, hEmb_real⟩
  have hn0' : n0 = natToM M 0 := eq_emptyM_iff.mpr hn0
  have hn1' : n1 = natToM M 1 := by rw [hn1, hn0']; rfl
  have hn2' : n2 = natToM M 2 := by rw [hn2, hn1']; rfl
  have hn3' : n3 = natToM M 3 := by rw [hn3, hn2']; rfl
  have hn4' : n4 = natToM M 4 := by rw [hn4, hn3']; rfl
  obtain ⟨hlam_lim, hW_eq⟩ := realize_isVNSeqF_unpack hVN_real
  have hEnc : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n), encodeM (M := M) φ ∈ₘ Form := fun φ =>
    encM_mem_of_isFormClosedF hw hn0' hn1' hn2' hn3' hn4' hForm_real φ
  have hSat : ∀ {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (as : Fin n → M),
      (∀ i, as i ∈ₘ W) → (opairM (encodeM φ) (finToTuple as) ∈ₘ S ↔ realizeInM W φ as) :=
    fun φ as has => satM_iff_of_isSatRelF hw hn0' hn1' hn2' hn3' hn4' hEnc hSat_real φ as has
  -- Unpack `isI1EmbF`
  simp only [isI1EmbF, BoundedFormula.realize_inf, realize_isFuncF_iff,
    realize_bexF, BoundedFormula.realize_not, realize_memOpairF_iff,
    realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, z0, z1, z2, z3, z4, z11,
    Fin.snoc_last, Fin.snoc_castSucc, hw] at hEmb_real
  rcases hEmb_real with ⟨⟨hj_fn, ⟨x0, hx0W, hx0ne⟩⟩, hj_elem⟩
  refine ⟨⟨lam, W, j, hlam_lim, hW_eq, hj_fn, ⟨x0, hx0W, fun heq => by
      have hp := opairM_appM_mem hj_fn hx0W
      rw [heq] at hp
      exact hx0ne hp⟩, ?_⟩⟩
  intro n φ as has
  have hjas : ∀ i, (j ⬝ₘ as i) ∈ₘ W := fun i => appM_mem hj_fn (has i)
  rw [← hSat φ as has, ← hSat φ (fun i => j ⬝ₘ as i) hjas]
  refine hj_elem (natToM M n) (Model.natToM_mem_omegaM n) (encodeM φ) (hEnc φ)
    (finToTuple as) (isFuncM_finToTuple has)
    (finToTuple (fun i => j ⬝ₘ as i)) (isFuncM_finToTuple hjas) ?_
  intro i hi x y ⟨hix, hxy⟩
  rcases mem_natToM_iff_exists.mp hi with ⟨m, rfl⟩
  have hx_eq : x = as m :=
    (appM_eq_of_mem (isFuncM_finToTuple has) hix).symm.trans (congrFun (tupleToFin_finToTuple has) m)
  have hy_eq : y = (j ⬝ₘ as m) := (appM_eq_of_mem hj_fn (hx_eq ▸ hxy)).symm
  have hjas_m : (finToTuple (fun i => j ⬝ₘ as i) ⬝ₘ natToM M m.1) = (j ⬝ₘ as m) :=
    congrFun (tupleToFin_finToTuple hjas) m
  have hp := opairM_appM_mem (isFuncM_finToTuple hjas) (natToM_lt_of_lt m.2)
  rw [hjas_m, ← hy_eq] at hp
  exact hp

/-! ### 2. Basic Properties of `j : V_{λ+1} → V_{λ+1}` and Its Critical Point `κ₀` -/

namespace I1EmbeddingM

variable (E : I1EmbeddingM M)

lemma hW_tr : IsTransitiveM E.W :=
  E.hW_eq ▸ vonNeumannM_isTransitive (isOrdinalM_succ E.hlam_lim.1)

lemma mem_W_iff {x : M} : x ∈ₘ E.W ↔ x ⊆ₘ vonNeumannM E.lam := by
  rw [E.hW_eq, mem_vonNeumannM_succ E.hlam_lim.1]

lemma Vlam_mem_W : vonNeumannM E.lam ∈ₘ E.W :=
  E.mem_W_iff.mpr (subM_refl _)

lemma ord_mem_Vlam {α : M} (hα : α ∈ₘ E.lam) : α ∈ₘ vonNeumannM E.lam := by
  have hord_in_V : ∀ β : M, IsOrdinalM β → β ⊆ₘ vonNeumannM β := by
    have hP : Def1 M (fun β => β ⊆ₘ vonNeumannM β) :=
      def1_comp_self defFn1_vonNeumannM def2_subM
    apply ord_ind hP
    intro β hβ ih γ hγβ
    exact (mem_vonNeumannM hβ).mpr ⟨γ, hγβ, ih γ hγβ⟩
  exact (mem_vonNeumannM E.hlam_lim.1).mpr ⟨α, hα, hord_in_V α (isOrdinalM_mem E.hlam_lim.1 hα)⟩

lemma lam_mem_W : E.lam ∈ₘ E.W :=
  E.mem_W_iff.mpr fun _ hα => E.ord_mem_Vlam hα

lemma mem_Vlam_of_sub_ord {α x : M} (hα : α ∈ₘ E.lam) (hx : x ⊆ₘ α) : x ∈ₘ vonNeumannM E.lam := by
  have hα_in : α ⊆ₘ vonNeumannM α := by
    have hP : Def1 M (fun β => β ⊆ₘ vonNeumannM β) :=
      def1_comp_self defFn1_vonNeumannM def2_subM
    exact ord_ind hP (fun β hβ ih γ hγβ => (mem_vonNeumannM hβ).mpr ⟨γ, hγβ, ih γ hγβ⟩)
      α (isOrdinalM_mem E.hlam_lim.1 hα)
  exact (mem_vonNeumannM E.hlam_lim.1).mpr ⟨α, hα, subM_trans hx hα_in⟩

lemma Vlam_closed_pair {a b : M} (ha : a ∈ₘ vonNeumannM E.lam) (hb : b ∈ₘ vonNeumannM E.lam) :
    pairM a b ∈ₘ vonNeumannM E.lam := by
  rcases (mem_vonNeumannM E.hlam_lim.1).mp ha with ⟨α, hα, haα⟩
  rcases (mem_vonNeumannM E.hlam_lim.1).mp hb with ⟨β, hβ, hbβ⟩
  have hmax : ∃ γ : M, γ ∈ₘ E.lam ∧ a ∈ₘ vonNeumannM γ ∧ b ∈ₘ vonNeumannM γ := by
    have hαs : succOrdM α ∈ₘ E.lam := succOrdM_mem_limit E.hlam_lim hα
    have hβs : succOrdM β ∈ₘ E.lam := succOrdM_mem_limit E.hlam_lim hβ
    rcases ord_trichotomy (isOrdinalM_mem E.hlam_lim.1 hαs) (isOrdinalM_mem E.hlam_lim.1 hβs) with h | h | h
    · exact ⟨succOrdM β, hβs,
        vonNeumannM_mono (isOrdinalM_mem E.hlam_lim.1 hαs) (isOrdinalM_mem E.hlam_lim.1 hβs)
          ((isOrdinalM_mem E.hlam_lim.1 hβs).1 _ h) a ((mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hα)).mpr haα),
        (mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hβ)).mpr hbβ⟩
    · exact ⟨succOrdM α, hαs, (mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hα)).mpr haα,
        h ▸ (mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hβ)).mpr hbβ⟩
    · exact ⟨succOrdM α, hαs, (mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hα)).mpr haα,
        vonNeumannM_mono (isOrdinalM_mem E.hlam_lim.1 hβs) (isOrdinalM_mem E.hlam_lim.1 hαs)
          ((isOrdinalM_mem E.hlam_lim.1 hαs).1 _ h) b ((mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hβ)).mpr hbβ)⟩
  rcases hmax with ⟨γ, hγ, haγ, hbγ⟩
  exact (mem_vonNeumannM E.hlam_lim.1).mpr ⟨γ, hγ, fun z hz => (mem_pairM.mp hz).elim (· ▸ haγ) (· ▸ hbγ)⟩

lemma Vlam_closed_opair {a b : M} (ha : a ∈ₘ vonNeumannM E.lam) (hb : b ∈ₘ vonNeumannM E.lam) :
    opairM a b ∈ₘ vonNeumannM E.lam :=
  E.Vlam_closed_pair (E.Vlam_closed_pair ha ha) (E.Vlam_closed_pair ha hb)

lemma j_mem_iff {a b : M} (ha : a ∈ₘ E.W) (hb : b ∈ₘ E.W) :
    a ∈ₘ b ↔ (E.j ⬝ₘ a) ∈ₘ (E.j ⬝ₘ b) := by
  have h := E.hj_elem (memF (n := 2) 0 1) ![a, b] (fun k => by match k with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb)
  simpa [realizeInM, realizeInP, memF, Relations.boundedFormula₂, Relations.boundedFormula, termVarIdx] using h

lemma j_inj {a b : M} (ha : a ∈ₘ E.W) (hb : b ∈ₘ E.W) (heq : (E.j ⬝ₘ a) = (E.j ⬝ₘ b)) : a = b := by
  have h := E.hj_elem (eqF (n := 2) 0 1) ![a, b] (fun k => by match k with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb)
  have h' : a = b ↔ (E.j ⬝ₘ a) = (E.j ⬝ₘ b) := by
    simpa [realizeInM, realizeInP, eqF, Term.bdEqual, termVarIdx] using h
  exact h'.mpr heq

lemma j_sub_iff {a b : M} (ha : a ∈ₘ E.W) (hb : b ∈ₘ E.W) :
    a ⊆ₘ b ↔ (E.j ⬝ₘ a) ⊆ₘ (E.j ⬝ₘ b) := by
  have h := E.hj_elem (subF (n := 2) 0 1) ![a, b] (fun k => by match k with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb)
  have hvec : (fun i : Fin 2 => E.j ⬝ₘ ![a, b] i) = ![E.j ⬝ₘ a, E.j ⬝ₘ b] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hvec] at h
  have htrans : ∀ u v : M, u ∈ₘ E.W → v ∈ₘ E.W →
      (realizeInM E.W (subF (n := 2) 0 1) ![u, v] ↔ u ⊆ₘ v) := fun u v hu _ => by
    simp only [realizeInM, subF, realizeInP_ball, realizeInP_mem, z0, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun hsub z hzu => hsub z (E.hW_tr u hu z hzu) hzu, fun hsub z _ hzu => hsub z hzu⟩
  rw [htrans a b ha hb, htrans _ _ (appM_mem E.hj_fn ha) (appM_mem E.hj_fn hb)] at h
  exact h

lemma j_empty : (E.j ⬝ₘ emptyM M) = emptyM M := by
  have h0W : emptyM M ∈ₘ E.W := E.mem_W_iff.mpr fun _ h => (notMem_emptyM _ h).elim
  have h := E.hj_elem (emptyF (n := 1) 0) ![emptyM M] (fun k => by match k with | ⟨0, _⟩ => exact h0W)
  have h1 : realizeInM E.W (emptyF (n := 1) 0) ![emptyM M] := by
    simp only [realizeInM, emptyF, realizeInP, memF, Relations.boundedFormula₂, Relations.boundedFormula,
      termVarIdx]
    intro z _ hz; exact notMem_emptyM z hz
  have h2 := h.mp h1
  simp only [realizeInM, emptyF, realizeInP, memF, Relations.boundedFormula₂, Relations.boundedFormula,
    termVarIdx] at h2
  exact eq_emptyM_iff.mpr fun z hz => h2 z (E.hW_tr _ (appM_mem E.hj_fn h0W) z hz) hz

lemma j_isOrdinal {α : M} (hαW : α ∈ₘ E.W) (hα : IsOrdinalM α) : IsOrdinalM (E.j ⬝ₘ α) := by
  have hT : realizeInM E.W isOrdinalD ![α] := by
    rw [realizeInM, isDelta0_isOrdinalD.abs (fun z => z ∈ₘ E.W) (fun a b ha hb => E.hW_tr a ha b hb)
      ![α] (fun k => by match k with | ⟨0, _⟩ => exact hαW)]
    exact (realize_isOrdinalD α).mpr hα
  have hJ := (E.hj_elem isOrdinalD ![α] (fun k => by match k with | ⟨0, _⟩ => exact hαW)).mp hT
  have hvec : (fun i : Fin 1 => E.j ⬝ₘ ![α] i) = ![E.j ⬝ₘ α] := by funext i; match i with | ⟨0, _⟩ => rfl
  rw [hvec, realizeInM, isDelta0_isOrdinalD.abs (fun z => z ∈ₘ E.W) (fun a b ha hb => E.hW_tr a ha b hb)
    ![E.j ⬝ₘ α] (fun k => by match k with | ⟨0, _⟩ => exact appM_mem E.hj_fn hαW)] at hJ
  exact (realize_isOrdinalD (E.j ⬝ₘ α)).mp hJ

lemma j_Vlam : (E.j ⬝ₘ vonNeumannM E.lam) = vonNeumannM E.lam := by
  -- `V_λ` is the unique `⊆`-maximum element of `W = V_{λ+1}`.
  let maxSubF : L_ZFC.BoundedFormula Empty 1 := ∀' (subF z0 0)
  have hmax : ∀ u : M, u ∈ₘ E.W → (realizeInM E.W maxSubF ![u] ↔ u = vonNeumannM E.lam) := fun u hu => by
    simp only [maxSubF, realizeInM, realizeInP_all, subF, realizeInP_ball, realizeInP_mem, z0,
      Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro h
      refine extM fun z => ⟨fun hz => E.mem_W_iff.mp hu z hz,
        fun hz => h (vonNeumannM E.lam) E.Vlam_mem_W z (E.hW_tr _ E.Vlam_mem_W z hz) hz⟩
    · rintro rfl y hy z _ hzy; exact E.mem_W_iff.mp hy z hzy
  have h1 := (E.hj_elem maxSubF ![vonNeumannM E.lam] (fun k => by match k with | ⟨0, _⟩ => exact E.Vlam_mem_W)).mp
    ((hmax _ E.Vlam_mem_W).mpr rfl)
  have hvec : (fun i : Fin 1 => E.j ⬝ₘ ![vonNeumannM E.lam] i) = ![E.j ⬝ₘ vonNeumannM E.lam] := by
    funext i; match i with | ⟨0, _⟩ => rfl
  rw [hvec] at h1
  exact (hmax _ (appM_mem E.hj_fn E.Vlam_mem_W)).mp h1

lemma j_lam : (E.j ⬝ₘ E.lam) = E.lam := by
  -- `λ` is the unique maximum ordinal in `W = V_{λ+1}`.
  have hord_lt_or_eq : ∀ β : M, β ∈ₘ E.W → IsOrdinalM β → β ⊆ₘ E.lam := by
    intro β hβW hβ
    rcases ord_trichotomy hβ E.hlam_lim.1 with hlt | heq | hgt
    · exact E.hlam_lim.1.1 β hlt
    · rw [heq]; exact subM_refl _
    · exfalso
      have hlam_in_Vlam : E.lam ∈ₘ vonNeumannM E.lam := (E.mem_W_iff.mp hβW) E.lam hgt
      rcases (mem_vonNeumannM E.hlam_lim.1).mp hlam_in_Vlam with ⟨γ, hγlam, hlam_sub⟩
      have hγ_in_Vγ : γ ∈ₘ vonNeumannM γ := hlam_sub γ hγlam
      have hnot_self : ∀ α : M, IsOrdinalM α → ¬ (α ∈ₘ vonNeumannM α) := by
        have hP : Def1 M (fun α => ¬ (α ∈ₘ vonNeumannM α)) :=
          (def1_comp_self defFn1_vonNeumannM Def2.mem).not
        apply ord_ind hP
        intro α hα ih hself
        rcases (mem_vonNeumannM hα).mp hself with ⟨δ, hδα, hαδ⟩
        exact ih δ hδα (hαδ δ hδα)
      exact hnot_self γ (isOrdinalM_mem E.hlam_lim.1 hγlam) hγ_in_Vγ
  have h1 : (E.j ⬝ₘ E.lam) ⊆ₘ E.lam := hord_lt_or_eq _ (appM_mem E.hj_fn E.lam_mem_W)
    (E.j_isOrdinal E.lam_mem_W E.hlam_lim.1)
  let maxOrdF : L_ZFC.BoundedFormula Empty 1 :=
    ∀' (relabelVars ![1] isOrdinalD ⟹ subF 1 0)
  have hmax : realizeInM E.W maxOrdF ![E.lam] := by
    simp only [maxOrdF, realizeInM, realizeInP_all, realizeInP_imp, subF, realizeInP_ball,
      realizeInP_mem, z0, Fin.snoc_last, Fin.snoc_castSucc]
    intro β hβW hβord z _ hzβ
    have hβ_ord : IsOrdinalM β := by
      have hxs : ∀ i : Fin 2, Fin.snoc (α := fun _ => M) ![E.lam] β i ∈ₘ E.W := fun i => by
        match i with | ⟨0, _⟩ => exact E.lam_mem_W | ⟨1, _⟩ => exact hβW
      have h2 := (realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![1] : Fin 1 → Fin 2) isOrdinalD _ hxs).mp hβord
      have hvec : (Fin.snoc (α := fun _ => M) ![E.lam] β ∘ (![1] : Fin 1 → Fin 2)) = ![β] := by
        funext i; match i with | ⟨0, _⟩ => rfl
      rw [hvec, isDelta0_isOrdinalD.abs (fun z => z ∈ₘ E.W) (fun a b ha hb => E.hW_tr a ha b hb)
        ![β] (fun k => by match k with | ⟨0, _⟩ => exact hβW)] at h2
      exact (realize_isOrdinalD β).mp h2
    exact hord_lt_or_eq β hβW hβ_ord z hzβ
  have hJ := (E.hj_elem maxOrdF ![E.lam] (fun k => by match k with | ⟨0, _⟩ => exact E.lam_mem_W)).mp hmax
  simp only [maxOrdF, realizeInM, realizeInP_all, realizeInP_imp, subF, realizeInP_ball,
    realizeInP_mem, z0, Fin.snoc_last, Fin.snoc_castSucc] at hJ
  have h2 : E.lam ⊆ₘ (E.j ⬝ₘ E.lam) := fun z hz => by
    have hxs : ∀ i : Fin 2, Fin.snoc (α := fun _ => M) (fun i : Fin 1 => E.j ⬝ₘ ![E.lam] i) E.lam i ∈ₘ E.W := fun i => by
      match i with | ⟨0, _⟩ => exact appM_mem E.hj_fn E.lam_mem_W | ⟨1, _⟩ => exact E.lam_mem_W
    have hlam_ordW : realizeInP (fun z => z ∈ₘ E.W) (relabelVars (![1] : Fin 1 → Fin 2) isOrdinalD)
        (Fin.snoc (α := fun _ => M) (fun i : Fin 1 => E.j ⬝ₘ ![E.lam] i) E.lam) := by
      rw [realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![1] : Fin 1 → Fin 2) isOrdinalD _ hxs]
      have hvec : (Fin.snoc (α := fun _ => M) (fun i : Fin 1 => E.j ⬝ₘ ![E.lam] i) E.lam ∘ (![1] : Fin 1 → Fin 2)) = ![E.lam] := by
        funext i; match i with | ⟨0, _⟩ => rfl
      rw [hvec, isDelta0_isOrdinalD.abs (fun z => z ∈ₘ E.W) (fun a b ha hb => E.hW_tr a ha b hb)
        ![E.lam] (fun k => by match k with | ⟨0, _⟩ => exact E.lam_mem_W)]
      exact (realize_isOrdinalD E.lam).mpr E.hlam_lim.1
    exact hJ E.lam E.lam_mem_W hlam_ordW z (E.hW_tr E.lam E.lam_mem_W z hz) hz
  exact extM fun z => ⟨fun hz => h1 z hz, fun hz => h2 z hz⟩

lemma j_mem_lam {α : M} (hα : α ∈ₘ E.lam) : (E.j ⬝ₘ α) ∈ₘ E.lam := by
  have hαW : α ∈ₘ E.W := E.hW_tr E.lam E.lam_mem_W α hα
  have h := (E.j_mem_iff hαW E.lam_mem_W).mp hα
  rwa [E.j_lam] at h

lemma j_powerset {a : M} (ha : a ∈ₘ vonNeumannM E.lam) :
    (E.j ⬝ₘ powersetM a) = powersetM (E.j ⬝ₘ a) := by
  have haW : a ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W a ha
  have hPa_Vlam : powersetM a ∈ₘ vonNeumannM E.lam := by
    rcases (mem_vonNeumannM E.hlam_lim.1).mp ha with ⟨α, hα, haα⟩
    have hαs : succOrdM α ∈ₘ E.lam := succOrdM_mem_limit E.hlam_lim hα
    refine (mem_vonNeumannM E.hlam_lim.1).mpr ⟨succOrdM α, hαs, fun b hb => ?_⟩
    exact (mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hα)).mpr (subM_trans (mem_powersetM.mp hb) haα)
  have hPaW : powersetM a ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W _ hPa_Vlam
  have hja_Vlam : (E.j ⬝ₘ a) ∈ₘ vonNeumannM E.lam := by
    have h := (E.j_mem_iff haW E.Vlam_mem_W).mp ha
    rwa [E.j_Vlam] at h
  have h1 : realizeInM E.W (isPowerF (n := 2) 0 1) ![powersetM a, a] := by
    simp only [realizeInM, isPowerF, realizeInP_all, realizeInP_iff, subF, realizeInP_ball,
      realizeInP_mem, z0, Fin.snoc_last, Fin.snoc_castSucc]
    intro z hzW
    constructor
    · intro hzp w _ hwz; exact mem_powersetM.mp hzp w hwz
    · intro hsub; exact mem_powersetM.mpr fun w hwz => hsub w (E.hW_tr z hzW w hwz) hwz
  have h2 := (E.hj_elem (isPowerF (n := 2) 0 1) ![powersetM a, a]
    (fun k => by match k with | ⟨0, _⟩ => exact hPaW | ⟨1, _⟩ => exact haW)).mp h1
  simp only [realizeInM, isPowerF, realizeInP_all, realizeInP_iff, subF, realizeInP_ball,
    realizeInP_mem, z0, Fin.snoc_last, Fin.snoc_castSucc] at h2
  refine extM fun z => ?_
  rw [mem_powersetM]
  constructor
  · intro hz
    have hzW : z ∈ₘ E.W := E.hW_tr _ (appM_mem E.hj_fn hPaW) z hz
    exact fun w hwz => (h2 z hzW).mp hz w (E.hW_tr z hzW w hwz) hwz
  · intro hsub
    have hzW : z ∈ₘ E.W := E.mem_W_iff.mpr (subM_trans hsub (vonNeumannM_isTransitive E.hlam_lim.1 _ hja_Vlam))
    exact (h2 z hzW).mpr fun w _ hwz => hsub w hwz

lemma j_opair {a b : M} (ha : a ∈ₘ vonNeumannM E.lam) (hb : b ∈ₘ vonNeumannM E.lam) :
    (E.j ⬝ₘ opairM a b) = opairM (E.j ⬝ₘ a) (E.j ⬝ₘ b) := by
  have haW : a ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W a ha
  have hbW : b ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W b hb
  have hpW : opairM a b ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W _ (E.Vlam_closed_opair ha hb)
  have h1 : realizeInM E.W opairD ![opairM a b, a, b] := by
    rw [realizeInM, isDelta0_opairD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
      ![opairM a b, a, b] (fun k => by match k with | ⟨0, _⟩ => exact hpW | ⟨1, _⟩ => exact haW | ⟨2, _⟩ => exact hbW)]
    exact (realize_opairD (opairM a b) a b).mpr rfl
  have h2 := (E.hj_elem opairD ![opairM a b, a, b]
    (fun k => by match k with | ⟨0, _⟩ => exact hpW | ⟨1, _⟩ => exact haW | ⟨2, _⟩ => exact hbW)).mp h1
  have hvec : (fun i : Fin 3 => E.j ⬝ₘ ![opairM a b, a, b] i) = ![E.j ⬝ₘ opairM a b, E.j ⬝ₘ a, E.j ⬝ₘ b] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hvec, realizeInM, isDelta0_opairD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
    ![E.j ⬝ₘ opairM a b, E.j ⬝ₘ a, E.j ⬝ₘ b] (fun k => by match k with
      | ⟨0, _⟩ => exact appM_mem E.hj_fn hpW
      | ⟨1, _⟩ => exact appM_mem E.hj_fn haW
      | ⟨2, _⟩ => exact appM_mem E.hj_fn hbW)] at h2
  exact (realize_opairD _ _ _).mp h2

lemma j_mem_Vlam {a : M} (ha : a ∈ₘ vonNeumannM E.lam) : (E.j ⬝ₘ a) ∈ₘ vonNeumannM E.lam := by
  have haW : a ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W a ha
  have h := (E.j_mem_iff haW E.Vlam_mem_W).mp ha
  rwa [E.j_Vlam] at h

lemma j_isFunc {f A B : M} (hfW : f ∈ₘ E.W) (hAW : A ∈ₘ E.W) (hBW : B ∈ₘ E.W)
    (hf : IsFuncM f A B) : IsFuncM (E.j ⬝ₘ f) (E.j ⬝ₘ A) (E.j ⬝ₘ B) := by
  have h1 : realizeInM E.W isFuncD ![f, A, B] := by
    rw [realizeInM, isDelta0_isFuncD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
      ![f, A, B] (fun k => by match k with | ⟨0, _⟩ => exact hfW | ⟨1, _⟩ => exact hAW | ⟨2, _⟩ => exact hBW)]
    exact (realize_isFuncD f A B).mpr hf
  have h2 := (E.hj_elem isFuncD ![f, A, B]
    (fun k => by match k with | ⟨0, _⟩ => exact hfW | ⟨1, _⟩ => exact hAW | ⟨2, _⟩ => exact hBW)).mp h1
  have hvec : (fun i : Fin 3 => E.j ⬝ₘ ![f, A, B] i) = ![E.j ⬝ₘ f, E.j ⬝ₘ A, E.j ⬝ₘ B] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hvec, realizeInM, isDelta0_isFuncD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
    ![E.j ⬝ₘ f, E.j ⬝ₘ A, E.j ⬝ₘ B] (fun k => by match k with
      | ⟨0, _⟩ => exact appM_mem E.hj_fn hfW
      | ⟨1, _⟩ => exact appM_mem E.hj_fn hAW
      | ⟨2, _⟩ => exact appM_mem E.hj_fn hBW)] at h2
  exact (realize_isFuncD _ _ _).mp h2

lemma j_app {f A B a : M} (hfW : f ∈ₘ E.W) (hAW : A ∈ₘ E.W) (hBW : B ∈ₘ E.W)
    (hf : IsFuncM f A B) (ha : a ∈ₘ A) :
    ((E.j ⬝ₘ f) ⬝ₘ (E.j ⬝ₘ a)) = (E.j ⬝ₘ (f ⬝ₘ a)) := by
  have haV : a ∈ₘ vonNeumannM E.lam := E.mem_W_iff.mp hAW a ha
  have hfaV : (f ⬝ₘ a) ∈ₘ vonNeumannM E.lam := E.mem_W_iff.mp hBW _ (appM_mem hf ha)
  have hp_mem : opairM a (f ⬝ₘ a) ∈ₘ f := opairM_appM_mem hf ha
  have hpW : opairM a (f ⬝ₘ a) ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W _ (E.Vlam_closed_opair haV hfaV)
  have hjp : opairM (E.j ⬝ₘ a) (E.j ⬝ₘ (f ⬝ₘ a)) ∈ₘ (E.j ⬝ₘ f) := by
    rw [← E.j_opair haV hfaV]; exact (E.j_mem_iff hpW hfW).mp hp_mem
  exact appM_eq_of_mem (E.j_isFunc hfW hAW hBW hf) hjp

lemma j_sUnion {S : M} (hSW : S ∈ₘ E.W) : (E.j ⬝ₘ sUnionM S) = sUnionM (E.j ⬝ₘ S) := by
  have hUS_W : sUnionM S ∈ₘ E.W := E.mem_W_iff.mpr fun z hz => by
    rcases mem_sUnionM.mp hz with ⟨B, hBS, hzB⟩
    exact vonNeumannM_isTransitive E.hlam_lim.1 B (E.mem_W_iff.mp hSW B hBS) z hzB
  let sUnionF : L_ZFC.BoundedFormula Empty 2 :=
    ∀' ((memF z0 0) ⇔ bexF 1 (memF z1 z0))
  have hsU : ∀ u S' : M, u ∈ₘ E.W → S' ∈ₘ E.W →
      (realizeInM E.W sUnionF ![u, S'] ↔ u = sUnionM S') := fun u S' hu hS' => by
    simp only [sUnionF, realizeInM, realizeInP_all, realizeInP_iff, realizeInP_mem,
      realizeInP_bex, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro h
      refine extM fun z => ?_
      rw [mem_sUnionM]
      constructor
      · intro hzu
        rcases (h z (E.hW_tr u hu z hzu)).mp hzu with ⟨B, _, hBS, hzB⟩
        exact ⟨B, hBS, hzB⟩
      · rintro ⟨B, hBS, hzB⟩
        have hBW := E.hW_tr S' hS' B hBS
        exact (h z (E.hW_tr B hBW z hzB)).mpr ⟨B, hBW, hBS, hzB⟩
    · rintro rfl z _
      change z ∈ₘ sUnionM S' ↔ ∃ B, B ∈ₘ E.W ∧ B ∈ₘ S' ∧ z ∈ₘ B
      rw [mem_sUnionM]
      exact ⟨fun ⟨B, hBS, hzB⟩ => ⟨B, E.hW_tr S' hS' B hBS, hBS, hzB⟩,
             fun ⟨B, _, hBS, hzB⟩ => ⟨B, hBS, hzB⟩⟩
  have h1 := (E.hj_elem sUnionF ![sUnionM S, S]
    (fun k => by match k with | ⟨0, _⟩ => exact hUS_W | ⟨1, _⟩ => exact hSW)).mp
    ((hsU (sUnionM S) S hUS_W hSW).mpr rfl)
  have hvec : (fun i : Fin 2 => E.j ⬝ₘ ![sUnionM S, S] i) = ![E.j ⬝ₘ sUnionM S, E.j ⬝ₘ S] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hvec] at h1
  exact (hsU _ _ (appM_mem E.hj_fn hUS_W) (appM_mem E.hj_fn hSW)).mp h1

lemma j_ran {f A B : M} (hfW : f ∈ₘ E.W) (hAW : A ∈ₘ E.W) (hBW : B ∈ₘ E.W)
    (hf : IsFuncM f A B) : (E.j ⬝ₘ ranM f) = ranM (E.j ⬝ₘ f) := by
  have hranW : ranM f ∈ₘ E.W := E.mem_W_iff.mpr fun y hy => by
    rcases mem_ranM.mp hy with ⟨x, hxy⟩
    exact E.mem_W_iff.mp hBW y (opairM_mem_prodM.mp (hf.1 _ hxy)).2
  let ranF : L_ZFC.BoundedFormula Empty 3 :=
    ∀' ((memF z0 0) ⇔ bexF 2 (relabelVars ![1, 4, 3] memOpairD))
  have hran_spec : ∀ r f' A' B' : M, r ∈ₘ E.W → f' ∈ₘ E.W → A' ∈ₘ E.W → B' ∈ₘ E.W →
      IsFuncM f' A' B' → (realizeInM E.W ranF ![r, f', A'] ↔ r = ranM f') := fun r f' A' B' hr hf' hA' hB' hfn => by
    have hsnoc5 : ∀ y x : M,
        Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ![r, f', A'] y) x = ![r, f', A', y, x] := fun y x => by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    have hmem_op : ∀ y x : M, y ∈ₘ E.W → x ∈ₘ E.W →
        (realizeInP (fun z => z ∈ₘ E.W) (relabelVars (![1, 4, 3] : Fin 3 → Fin 5) memOpairD) ![r, f', A', y, x] ↔
          opairM x y ∈ₘ f') := fun y x hy hx => by
      have hxs : ∀ i : Fin 5, (![r, f', A', y, x] i) ∈ₘ E.W := fun i => by
        match i with | ⟨0, _⟩ => exact hr | ⟨1, _⟩ => exact hf' | ⟨2, _⟩ => exact hA' | ⟨3, _⟩ => exact hy | ⟨4, _⟩ => exact hx
      rw [realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![1, 4, 3] : Fin 3 → Fin 5) memOpairD _ hxs]
      have hvec : (![r, f', A', y, x] ∘ (![1, 4, 3] : Fin 3 → Fin 5)) = ![f', x, y] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hvec, isDelta0_memOpairD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
        ![f', x, y] (fun k => by match k with | ⟨0, _⟩ => exact hf' | ⟨1, _⟩ => exact hx | ⟨2, _⟩ => exact hy)]
      exact realize_memOpairD f' x y
    simp only [ranF, realizeInM, realizeInP_all, realizeInP_iff, realizeInP_mem,
      realizeInP_bex, z0, Fin.snoc_last]
    constructor
    · intro h
      refine extM fun y => ?_
      rw [mem_ranM]
      constructor
      · intro hyr
        have hyW := E.hW_tr r hr y hyr
        rcases (h y hyW).mp hyr with ⟨x, hxW, _, hxy⟩
        rw [hsnoc5] at hxy
        exact ⟨x, (hmem_op y x hyW hxW).mp hxy⟩
      · rintro ⟨x, hxy⟩
        have hxA := (opairM_mem_prodM.mp (hfn.1 _ hxy)).1
        have hyB := (opairM_mem_prodM.mp (hfn.1 _ hxy)).2
        have hxW := E.hW_tr A' hA' x hxA
        have hyW := E.hW_tr B' hB' y hyB
        exact (h y hyW).mpr ⟨x, hxW, hxA, by rw [hsnoc5]; exact (hmem_op y x hyW hxW).mpr hxy⟩
    · rintro rfl y hyW
      change y ∈ₘ ranM f' ↔ ∃ x, x ∈ₘ E.W ∧ x ∈ₘ A' ∧
        realizeInP (fun z => z ∈ₘ E.W) (relabelVars ![1, 4, 3] memOpairD)
          (Fin.snoc (Fin.snoc ![ranM f', f', A'] y) x)
      rw [mem_ranM]
      constructor
      · rintro ⟨x, hxy⟩
        have hxA := (opairM_mem_prodM.mp (hfn.1 _ hxy)).1
        have hxW := E.hW_tr A' hA' x hxA
        exact ⟨x, hxW, hxA, by rw [hsnoc5]; exact (hmem_op y x hyW hxW).mpr hxy⟩
      · rintro ⟨x, hxW, _, hxy⟩
        rw [hsnoc5] at hxy
        exact ⟨x, (hmem_op y x hyW hxW).mp hxy⟩
  have h1 := (E.hj_elem ranF ![ranM f, f, A]
    (fun k => by match k with | ⟨0, _⟩ => exact hranW | ⟨1, _⟩ => exact hfW | ⟨2, _⟩ => exact hAW)).mp
    ((hran_spec (ranM f) f A B hranW hfW hAW hBW hf).mpr rfl)
  have hvec : (fun i : Fin 3 => E.j ⬝ₘ ![ranM f, f, A] i) = ![E.j ⬝ₘ ranM f, E.j ⬝ₘ f, E.j ⬝ₘ A] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hvec] at h1
  exact (hran_spec _ _ _ _ (appM_mem E.hj_fn hranW) (appM_mem E.hj_fn hfW)
    (appM_mem E.hj_fn hAW) (appM_mem E.hj_fn hBW) (E.j_isFunc hfW hAW hBW hf)).mp h1

/-- `j` must move some ordinal `< lam` (otherwise rank induction proves `j = id` on `W`). -/
lemma exists_moved_ord : ∃ α : M, α ∈ₘ E.lam ∧ (E.j ⬝ₘ α) ≠ α := by
  by_contra hfix
  push Not at hfix
  have hfix_V : ∀ α : M, IsOrdinalM α → α ∈ₘ E.lam →
      (E.j ⬝ₘ vonNeumannM α) = vonNeumannM α ∧ ∀ x : M, x ∈ₘ vonNeumannM α → (E.j ⬝ₘ x) = x := by
    have hP : Def1 M (fun α => α ∈ₘ E.lam →
        (E.j ⬝ₘ vonNeumannM α) = vonNeumannM α ∧ ∀ x : M, x ∈ₘ vonNeumannM α → (E.j ⬝ₘ x) = x) := by
      have h1 : Def1 M (fun α => (E.j ⬝ₘ vonNeumannM α) = vonNeumannM α) :=
        DefFn1.eq_fn (DefFn1.comp defFn1_vonNeumannM (DefFn2.fix_left defFn2_appM E.j)) defFn1_vonNeumannM
      have h2 : Def1 M (fun α => ∀ x : M, x ∈ₘ vonNeumannM α → (E.j ⬝ₘ x) = x) :=
        Def1.all_of_def2 (((Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_vonNeumannM).and
          (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun α _ =>
            ⟨fun ⟨_, hV, hxV⟩ => hV ▸ hxV, fun h => ⟨vonNeumannM α, rfl, h⟩⟩).imp
          (Def2.of_def1_right (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM E.j) Def2.eq)))
      exact (Def1.mem_const E.lam).imp (h1.and h2)
    apply ord_ind hP
    intro α hα ih hαlam
    have hVα_Vlam : vonNeumannM α ∈ₘ vonNeumannM E.lam :=
      (mem_vonNeumannM E.hlam_lim.1).mpr ⟨α, hαlam, subM_refl _⟩
    have hVαW : vonNeumannM α ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W _ hVα_Vlam
    rcases ord_cases hα with rfl | ⟨β, hβ, rfl⟩ | hα_lim
    · rw [vonNeumannM_zero]; exact ⟨E.j_empty, fun x hx => (notMem_emptyM x hx).elim⟩
    · have hβlam : β ∈ₘ E.lam := E.hlam_lim.1.1 _ hαlam β (mem_succOrdM.mpr (Or.inl rfl))
      have hih := ih β (mem_succOrdM.mpr (Or.inl rfl)) hβlam
      have hVβ_Vlam : vonNeumannM β ∈ₘ vonNeumannM E.lam :=
        (mem_vonNeumannM E.hlam_lim.1).mpr ⟨β, hβlam, subM_refl _⟩
      have hVβW : vonNeumannM β ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W _ hVβ_Vlam
      have hjVα : (E.j ⬝ₘ vonNeumannM (succOrdM β)) = vonNeumannM (succOrdM β) := by
        rw [vonNeumannM_succ hβ, E.j_powerset hVβ_Vlam, hih.1]
      refine ⟨hjVα, fun x hx => ?_⟩
      have hxW : x ∈ₘ E.W := E.hW_tr _ hVαW x hx
      have hx_sub : x ⊆ₘ vonNeumannM β := (mem_vonNeumannM_succ hβ).mp hx
      have hjx_sub : (E.j ⬝ₘ x) ⊆ₘ vonNeumannM β := by
        rw [← hih.1]; exact (E.j_sub_iff hxW hVβW).mp hx_sub
      refine extM fun y => ⟨fun hy => ?_, fun hy => ?_⟩
      · have hyVβ := hjx_sub y hy
        rw [← hih.2 y hyVβ] at hy
        exact (E.j_mem_iff (E.hW_tr _ hVβW y hyVβ) hxW).mpr hy
      · have hyVβ := hx_sub y hy
        rw [← hih.2 y hyVβ]
        exact (E.j_mem_iff (E.hW_tr _ hVβW y hyVβ) hxW).mp hy
    · have hfix_elem : ∀ x : M, x ∈ₘ vonNeumannM α → (E.j ⬝ₘ x) = x := fun x hx => by
        rcases (vonNeumannM_limit hα_lim x).mp hx with ⟨β, hβα, hxβ⟩
        exact (ih β hβα (E.hlam_lim.1.1 α hαlam β hβα)).2 x hxβ
      let F : M := mkFuncM α defFn1_vonNeumannM
      have hF_isFn : IsFuncM F α (vonNeumannM α) :=
        isFuncM_mkFuncM defFn1_vonNeumannM fun β hβα => (mem_vonNeumannM hα).mpr ⟨β, hβα, subM_refl _⟩
      have hF_W : F ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
        rcases (mem_mkFuncM defFn1_vonNeumannM).mp hp with ⟨β, hβα, rfl⟩
        exact E.Vlam_closed_opair (E.ord_mem_Vlam (E.hlam_lim.1.1 α hαlam β hβα))
          ((mem_vonNeumannM E.hlam_lim.1).mpr ⟨β, E.hlam_lim.1.1 α hαlam β hβα, subM_refl _⟩)
      have hαW : α ∈ₘ E.W := E.hW_tr E.lam E.lam_mem_W α hαlam
      have hjF_fn : IsFuncM (E.j ⬝ₘ F) α (E.j ⬝ₘ vonNeumannM α) := by
        have h := E.j_isFunc hF_W hαW hVαW hF_isFn
        rwa [hfix α hαlam] at h
      have hjF_eq : (E.j ⬝ₘ F) = F := by
        refine extM fun p => ⟨fun hp => ?_, fun hp => ?_⟩
        · rcases mem_prodM.mp (hjF_fn.1 p hp) with ⟨β, hβα, w, _, rfl⟩
          have hβlam := E.hlam_lim.1.1 α hαlam β hβα
          have h1 := E.j_app hF_W hαW hVαW hF_isFn hβα
          rw [hfix β hβlam, appM_mkFuncM defFn1_vonNeumannM
            (fun γ hγα => (mem_vonNeumannM hα).mpr ⟨γ, hγα, subM_refl _⟩) hβα,
            (ih β hβα hβlam).1] at h1
          have hweq : w = vonNeumannM β := (appM_eq_of_mem hjF_fn hp).symm.trans h1
          rw [hweq]; exact (mem_mkFuncM defFn1_vonNeumannM).mpr ⟨β, hβα, rfl⟩
        · rcases (mem_mkFuncM defFn1_vonNeumannM).mp hp with ⟨β, hβα, rfl⟩
          have hβlam := E.hlam_lim.1.1 α hαlam β hβα
          have h1 := E.j_app hF_W hαW hVαW hF_isFn hβα
          rw [hfix β hβlam, appM_mkFuncM defFn1_vonNeumannM
            (fun γ hγα => (mem_vonNeumannM hα).mpr ⟨γ, hγα, subM_refl _⟩) hβα,
            (ih β hβα hβlam).1] at h1
          rw [← h1]; exact opairM_appM_mem hjF_fn hβα
      have hVα_eq : vonNeumannM α = sUnionM (ranM F) := extM fun z => by
        rw [vonNeumannM_limit hα_lim z, mem_sUnionM]
        constructor
        · rintro ⟨β, hβα, hzβ⟩
          exact ⟨vonNeumannM β, mem_ranM.mpr ⟨β, (mem_mkFuncM defFn1_vonNeumannM).mpr ⟨β, hβα, rfl⟩⟩, hzβ⟩
        · rintro ⟨B, hB, hzB⟩
          rcases mem_ranM.mp hB with ⟨β, hβB⟩
          rcases (mem_mkFuncM defFn1_vonNeumannM).mp hβB with ⟨β', hβ'α, heq⟩
          obtain ⟨rfl, rfl⟩ := opairM_inj heq
          exact ⟨β', hβ'α, hzB⟩
      have hranF_W : ranM F ∈ₘ E.W := E.mem_W_iff.mpr fun B hB => by
        rcases mem_ranM.mp hB with ⟨_, hβB⟩
        exact vonNeumannM_isTransitive E.hlam_lim.1 _ hVα_Vlam _ (opairM_mem_prodM.mp (hF_isFn.1 _ hβB)).2
      have hjVα : (E.j ⬝ₘ vonNeumannM α) = vonNeumannM α := by
        conv_lhs => rw [hVα_eq]
        rw [E.j_sUnion hranF_W, E.j_ran hF_W hαW hVαW hF_isFn, hjF_eq, ← hVα_eq]
      exact ⟨hjVα, hfix_elem⟩
  have hfix_Vlam : ∀ y : M, y ∈ₘ vonNeumannM E.lam → (E.j ⬝ₘ y) = y := fun y hy => by
    rcases (vonNeumannM_limit E.hlam_lim y).mp hy with ⟨α, hαlam, hyα⟩
    exact (hfix_V α (isOrdinalM_mem E.hlam_lim.1 hαlam) hαlam).2 y hyα
  obtain ⟨x, hxW, hxne⟩ := E.hj_nontriv
  apply hxne
  have hx_sub : x ⊆ₘ vonNeumannM E.lam := E.mem_W_iff.mp hxW
  have hjx_sub : (E.j ⬝ₘ x) ⊆ₘ vonNeumannM E.lam := E.mem_W_iff.mp (appM_mem E.hj_fn hxW)
  refine extM fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · have hyV := hjx_sub y hy
    rw [← hfix_Vlam y hyV] at hy
    exact (E.j_mem_iff (E.hW_tr _ E.Vlam_mem_W y hyV) hxW).mpr hy
  · have hyV := hx_sub y hy
    rw [← hfix_Vlam y hyV]
    exact (E.j_mem_iff (E.hW_tr _ E.Vlam_mem_W y hyV) hxW).mp hy

/-- The critical point `κ₀ = crit(j)` of `E : I1EmbeddingM M`. -/
noncomputable def crit : M :=
  Classical.choose (ord_least (P := fun α => α ∈ₘ E.lam ∧ (E.j ⬝ₘ α) ≠ α)
    ((Def1.mem_const E.lam).and (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM E.j) Def2.eq).not)
    (by obtain ⟨α, hα, hne⟩ := E.exists_moved_ord; exact ⟨α, isOrdinalM_mem E.hlam_lim.1 hα, hα, hne⟩))

lemma crit_spec :
    IsOrdinalM E.crit ∧ E.crit ∈ₘ E.lam ∧ (E.j ⬝ₘ E.crit) ≠ E.crit ∧
      ∀ α : M, α ∈ₘ E.crit → (E.j ⬝ₘ α) = α := by
  have hs := Classical.choose_spec (ord_least (P := fun α => α ∈ₘ E.lam ∧ (E.j ⬝ₘ α) ≠ α)
    ((Def1.mem_const E.lam).and (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM E.j) Def2.eq).not)
    (by obtain ⟨α, hα, hne⟩ := E.exists_moved_ord; exact ⟨α, isOrdinalM_mem E.hlam_lim.1 hα, hα, hne⟩))
  refine ⟨hs.1, hs.2.1.1, hs.2.1.2, fun α hα => ?_⟩
  by_contra hne
  exact hs.2.2 α hα ⟨E.hlam_lim.1.1 _ hs.2.1.1 α hα, hne⟩

lemma crit_mem_W : E.crit ∈ₘ E.W := E.hW_tr E.lam E.lam_mem_W E.crit E.crit_spec.2.1

lemma crit_lt_j_crit : E.crit ∈ₘ (E.j ⬝ₘ E.crit) := by
  have h1 := E.crit_spec
  have hj_ord : IsOrdinalM (E.j ⬝ₘ E.crit) := E.j_isOrdinal E.crit_mem_W h1.1
  rcases ord_trichotomy h1.1 hj_ord with hlt | heq | hgt
  · exact hlt
  · exact (h1.2.2.1 heq.symm).elim
  · exfalso
    have hjW : (E.j ⬝ₘ E.crit) ∈ₘ E.W := appM_mem E.hj_fn E.crit_mem_W
    have hfix := h1.2.2.2 (E.j ⬝ₘ E.crit) hgt
    exact h1.2.2.1 (E.j_inj hjW E.crit_mem_W hfix)

lemma j_succOrd {α : M} (hα : α ∈ₘ E.lam) : (E.j ⬝ₘ succOrdM α) = succOrdM (E.j ⬝ₘ α) := by
  have hαs : succOrdM α ∈ₘ E.lam := succOrdM_mem_limit E.hlam_lim hα
  have hαW := E.hW_tr E.lam E.lam_mem_W α hα
  have hαsW := E.hW_tr E.lam E.lam_mem_W _ hαs
  have h1 : realizeInM E.W succOrdD ![succOrdM α, α] := by
    rw [realizeInM, isDelta0_succOrdD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
      ![succOrdM α, α] (fun k => by match k with | ⟨0, _⟩ => exact hαsW | ⟨1, _⟩ => exact hαW)]
    exact (realize_succOrdD (succOrdM α) α).mpr rfl
  have h2 := (E.hj_elem succOrdD ![succOrdM α, α]
    (fun k => by match k with | ⟨0, _⟩ => exact hαsW | ⟨1, _⟩ => exact hαW)).mp h1
  have hvec : (fun i : Fin 2 => E.j ⬝ₘ ![succOrdM α, α] i) = ![E.j ⬝ₘ succOrdM α, E.j ⬝ₘ α] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hvec, realizeInM, isDelta0_succOrdD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
    ![E.j ⬝ₘ succOrdM α, E.j ⬝ₘ α] (fun k => by match k with
      | ⟨0, _⟩ => exact appM_mem E.hj_fn hαsW | ⟨1, _⟩ => exact appM_mem E.hj_fn hαW)] at h2
  exact (realize_succOrdD _ _).mp h2

lemma omega_lt_crit : omegaM M ∈ₘ E.crit := by
  have hω_le_lam : omegaM M ⊆ₘ E.lam := by
    rcases ord_trichotomy omegaM_isOrdinal E.hlam_lim.1 with hlt | heq | hgt
    · exact E.hlam_lim.1.1 _ hlt
    · rw [heq]; exact subM_refl _
    · exact (omegaM_minimal hgt E.hlam_lim).elim
  have hfix_nat : ∀ n : M, n ∈ₘ omegaM M → (E.j ⬝ₘ n) = n := by
    have hP : Def1 M (fun n => (E.j ⬝ₘ n) = n) :=
      DefFn1.eq_fn (DefFn2.fix_left defFn2_appM E.j) Def2.eq
    apply omegaM_ind hP
    · exact E.j_empty
    · intro n hn ih; rw [E.j_succOrd (hω_le_lam n hn), ih]
  have hω_mem_W : omegaM M ∈ₘ E.W := E.mem_W_iff.mpr fun _ hn => E.ord_mem_Vlam (hω_le_lam _ hn)
  have hjω : (E.j ⬝ₘ omegaM M) = omegaM M := by
    have h1 : realizeInM E.W isOmegaD ![omegaM M] := by
      rw [realizeInM, isDelta0_isOmegaD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
        ![omegaM M] (fun k => by match k with | ⟨0, _⟩ => exact hω_mem_W)]
      exact (realize_isOmegaD (omegaM M)).mpr rfl
    have h2 := (E.hj_elem isOmegaD ![omegaM M] (fun k => by match k with | ⟨0, _⟩ => exact hω_mem_W)).mp h1
    have hvec : (fun i : Fin 1 => E.j ⬝ₘ ![omegaM M] i) = ![E.j ⬝ₘ omegaM M] := by
      funext i; match i with | ⟨0, _⟩ => rfl
    rw [hvec, realizeInM, isDelta0_isOmegaD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv)
      ![E.j ⬝ₘ omegaM M] (fun k => by match k with | ⟨0, _⟩ => exact appM_mem E.hj_fn hω_mem_W)] at h2
    exact (realize_isOmegaD (E.j ⬝ₘ omegaM M)).mp h2
  rcases ord_trichotomy omegaM_isOrdinal E.crit_spec.1 with hlt | heq | hgt
  · exact hlt
  · exact (E.crit_spec.2.2.1 (heq ▸ hjω)).elim
  · exact (E.crit_spec.2.2.1 (hfix_nat E.crit hgt)).elim

/-! ### 3. Strong Inaccessibility of `crit(j)` -/

/-- For every subset `A ⊆ δ` with `δ ∈ crit(j)`, `j(A) = A`! -/
lemma j_fix_sub_lt_crit {δ A : M} (hδ : δ ∈ₘ E.crit) (hA : A ⊆ₘ δ) : (E.j ⬝ₘ A) = A := by
  have hδlam := E.hlam_lim.1.1 _ E.crit_spec.2.1 δ hδ
  have hδW := E.hW_tr E.lam E.lam_mem_W δ hδlam
  have hAW : A ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W A (E.mem_Vlam_of_sub_ord hδlam hA)
  have hjA_sub : (E.j ⬝ₘ A) ⊆ₘ δ := by
    rw [← E.crit_spec.2.2.2 δ hδ]; exact (E.j_sub_iff hAW hδW).mp hA
  refine extM fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have hxδ := hjA_sub x hx
    have hx_crit := E.crit_spec.1.1 δ hδ x hxδ
    rw [← E.crit_spec.2.2.2 x hx_crit] at hx
    exact (E.j_mem_iff (E.hW_tr δ hδW x hxδ) hAW).mpr hx
  · have hxδ := hA x hx
    have hx_crit := E.crit_spec.1.1 δ hδ x hxδ
    rw [← E.crit_spec.2.2.2 x hx_crit]
    exact (E.j_mem_iff (E.hW_tr δ hδW x hxδ) hAW).mp hx

/-- Strong limit property of `crit(j)`: `∀ δ ∈ crit(j), |𝒫(δ)| < crit(j)`. -/
theorem crit_strongLimit {δ : M} (hδ : δ ∈ₘ E.crit) : CardLtM (powersetM δ) E.crit := by
  have hδlam := E.hlam_lim.1.1 _ E.crit_spec.2.1 δ hδ
  have hδV := E.ord_mem_Vlam hδlam
  have hPδ_V : powersetM δ ∈ₘ vonNeumannM E.lam := by
    have hδs : succOrdM δ ∈ₘ E.lam := succOrdM_mem_limit E.hlam_lim hδlam
    exact (mem_vonNeumannM E.hlam_lim.1).mpr ⟨succOrdM δ, hδs, fun A hA =>
      (mem_vonNeumannM_succ (isOrdinalM_mem E.hlam_lim.1 hδlam)).mpr
        (subM_trans (mem_powersetM.mp hA) (by
          have hP' : Def1 M (fun β => β ⊆ₘ vonNeumannM β) := def1_comp_self defFn1_vonNeumannM def2_subM
          exact ord_ind hP' (fun β hβ ih γ hγβ => (mem_vonNeumannM hβ).mpr ⟨γ, hγβ, ih γ hγβ⟩)
            δ (isOrdinalM_mem E.hlam_lim.1 hδlam)))⟩
  have hPδW : powersetM δ ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W _ hPδ_V
  have hjPδ : (E.j ⬝ₘ powersetM δ) = powersetM δ := by
    rw [E.j_powerset hδV, E.crit_spec.2.2.2 δ hδ]
  by_contra hnot
  have hle : CardLeM E.crit (powersetM δ) := by
    rcases ord_trichotomy (cardM_isCardinal (powersetM δ)).1 (cardM_isCardinal E.crit).1 with hlt | heq | hgt
    · exact (hnot (cardM_lt_iff.mp hlt)).elim
    · exact cardLeM_of_cardEqM (cardEqM_symm (cardM_eq_iff.mp heq))
    · exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq E.crit)))
        (cardLeM_trans (cardLeM_of_subM ((cardM_isCardinal (powersetM δ)).1.1 _ hgt))
          (cardLeM_of_cardEqM (cardM_cardEq (powersetM δ))))
  have h0κ : emptyM M ∈ₘ E.crit := E.crit_spec.1.1 _ E.omega_lt_crit _ mem_omegaM_zero
  obtain ⟨h, hh_fn, hh_ran⟩ := exists_surj_of_cardLeM ⟨emptyM M, h0κ⟩ hle
  have hh_W : h ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
    rcases mem_prodM.mp (hh_fn.1 p hp) with ⟨A, hA, α, hα, rfl⟩
    exact E.Vlam_closed_opair (vonNeumannM_isTransitive E.hlam_lim.1 _ hPδ_V A hA)
      (E.ord_mem_Vlam (E.hlam_lim.1.1 _ E.crit_spec.2.1 α hα))
  have hjh_ran : ranM (E.j ⬝ₘ h) = (E.j ⬝ₘ E.crit) := by
    rw [← E.j_ran hh_W hPδW E.crit_mem_W hh_fn, hh_ran]
  have hjh_fn : IsFuncM (E.j ⬝ₘ h) (powersetM δ) (E.j ⬝ₘ E.crit) := by
    have h1 := E.j_isFunc hh_W hPδW E.crit_mem_W hh_fn
    rwa [hjPδ] at h1
  rcases mem_ranM.mp (hjh_ran.symm ▸ E.crit_lt_j_crit) with ⟨A, hA_pair⟩
  have hA_mem : A ∈ₘ powersetM δ := (opairM_mem_prodM.mp (hjh_fn.1 _ hA_pair)).1
  have h1 : ((E.j ⬝ₘ h) ⬝ₘ A) = E.crit := appM_eq_of_mem hjh_fn hA_pair
  have h2 : ((E.j ⬝ₘ h) ⬝ₘ A) = (h ⬝ₘ A) := by
    have hfixA := E.j_fix_sub_lt_crit hδ (mem_powersetM.mp hA_mem)
    have hja := E.j_app hh_W hPδW E.crit_mem_W hh_fn hA_mem
    rw [hfixA, E.crit_spec.2.2.2 (h ⬝ₘ A) (appM_mem hh_fn hA_mem)] at hja
    exact hja
  have hmem := appM_mem hh_fn hA_mem
  rw [h2.symm.trans h1] at hmem
  exact mem_irreflM E.crit hmem

/-- Regularity of `crit(j)`: `crit(j)` is a regular uncountable cardinal. -/
theorem crit_isRegularCard : IsRegularCardM E.crit := by
  have hκ_card : IsCardinalM E.crit := by
    refine ⟨E.crit_spec.1, fun δ hδ hbij => ?_⟩
    have hlt := E.crit_strongLimit hδ
    have hδ_le_P : CardLeM δ (powersetM δ) := by
      let s := mkFuncM δ defFn1_singM
      have hs : IsFuncM s δ (powersetM δ) :=
        isFuncM_mkFuncM defFn1_singM fun x hx => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hx
      exact ⟨s, hs, fun x hx y hy heq => by
        rw [appM_mkFuncM defFn1_singM (fun a ha => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ ha) hx,
            appM_mkFuncM defFn1_singM (fun a ha => mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ ha) hy] at heq
        exact mem_singM.mp (heq ▸ mem_singM.mpr rfl)⟩
    have hle : CardLeM E.crit (powersetM δ) :=
      cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hbij)) hδ_le_P
    have h1 := cardM_lt_iff.mpr hlt
    have h2 := cardM_le_iff.mpr hle
    exact mem_irreflM _ (h2 _ h1)
  refine ⟨⟨hκ_card, E.crit_spec.1.1 _ E.omega_lt_crit⟩, fun δ f hδ hf => ?_⟩
  have hδlam := E.hlam_lim.1.1 _ E.crit_spec.2.1 δ hδ
  have hδW := E.hW_tr E.lam E.lam_mem_W δ hδlam
  have hfW : f ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
    rcases mem_prodM.mp (hf.1 p hp) with ⟨α, hα, β, hβ, rfl⟩
    exact E.Vlam_closed_opair (E.ord_mem_Vlam (E.hlam_lim.1.1 δ hδlam α hα))
      (E.ord_mem_Vlam (E.hlam_lim.1.1 _ E.crit_spec.2.1 β hβ))
  have hranW : ranM f ∈ₘ E.W := E.mem_W_iff.mpr fun y hy => by
    rcases mem_ranM.mp hy with ⟨_, hαy⟩
    exact E.ord_mem_Vlam (E.hlam_lim.1.1 _ E.crit_spec.2.1 y (opairM_mem_prodM.mp (hf.1 _ hαy)).2)
  let bdF : L_ZFC.BoundedFormula Empty 2 := bexF 1 (subF 0 z0)
  have hbd_iff : ∀ R κ' : M, R ∈ₘ E.W → κ' ∈ₘ E.W →
      (realizeInM E.W bdF ![R, κ'] ↔ ∃ γ : M, γ ∈ₘ κ' ∧ R ⊆ₘ γ) := fun R κ' hR hκ' => by
    simp only [bdF, realizeInM, realizeInP_bex, subF, realizeInP_ball, realizeInP_mem, z0,
      Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨γ, _, hγκ', hsub⟩; exact ⟨γ, hγκ', fun y hyR => hsub y (E.hW_tr R hR y hyR) hyR⟩
    · rintro ⟨γ, hγκ', hsub⟩; exact ⟨γ, E.hW_tr κ' hκ' γ hγκ', hγκ', fun y _ hyR => hsub y hyR⟩
  have hjran_sub : (E.j ⬝ₘ ranM f) ⊆ₘ E.crit := by
    rw [E.j_ran hfW hδW E.crit_mem_W hf]
    have hjf_fn : IsFuncM (E.j ⬝ₘ f) δ (E.j ⬝ₘ E.crit) := by
      have h := E.j_isFunc hfW hδW E.crit_mem_W hf
      rwa [E.crit_spec.2.2.2 δ hδ] at h
    intro y hy
    rcases mem_ranM.mp hy with ⟨α, hαy⟩
    have hαδ := (opairM_mem_prodM.mp (hjf_fn.1 _ hαy)).1
    have hακ := E.crit_spec.1.1 δ hδ α hαδ
    have hy_eq : y = ((E.j ⬝ₘ f) ⬝ₘ α) := (appM_eq_of_mem hjf_fn hαy).symm
    have hja := E.j_app hfW hδW E.crit_mem_W hf hαδ
    rw [E.crit_spec.2.2.2 α hακ, E.crit_spec.2.2.2 (f ⬝ₘ α) (appM_mem hf hαδ)] at hja
    rw [hy_eq, hja]
    exact appM_mem hf hαδ
  have hJ : realizeInM E.W bdF ![E.j ⬝ₘ ranM f, E.j ⬝ₘ E.crit] :=
    (hbd_iff _ _ (appM_mem E.hj_fn hranW) (appM_mem E.hj_fn E.crit_mem_W)).mpr ⟨E.crit, E.crit_lt_j_crit, hjran_sub⟩
  have hvec : (fun i : Fin 2 => E.j ⬝ₘ ![ranM f, E.crit] i) = ![E.j ⬝ₘ ranM f, E.j ⬝ₘ E.crit] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have h0 := (E.hj_elem bdF ![ranM f, E.crit]
    (fun k => by match k with | ⟨0, _⟩ => exact hranW | ⟨1, _⟩ => exact E.crit_mem_W)).mpr (hvec ▸ hJ)
  obtain ⟨γ, hγκ, hsub⟩ := (hbd_iff _ _ hranW E.crit_mem_W).mp h0
  exact ⟨γ, hγκ, fun α hα => hsub (f ⬝ₘ α) (mem_ranM.mpr ⟨α, opairM_appM_mem hf hα⟩)⟩

/-! ### 4. Bounded-Range Partition Theorem from `I1` -/

/-- Countable sets fixed elementwise by `j` map via `j(t) = funcImgM j t`. -/
lemma j_countable_eq_img {t γ : M} (hγ : γ ∈ₘ E.lam) (htγ : t ⊆ₘ γ)
    (ht_cnt : CardLeM t (omegaM M)) :
    (E.j ⬝ₘ t) = funcImgM E.j t := by
  have htW : t ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W t (E.mem_Vlam_of_sub_ord hγ htγ)
  by_cases hte : t = emptyM M
  · subst hte
    rw [E.j_empty]
    exact ((eq_emptyM_iff (M := M)).mpr fun y hy => by
      rcases mem_funcImgM.mp hy with ⟨x, hx, _⟩; exact notMem_emptyM x hx).symm
  · have hne : ∃ a : M, a ∈ₘ t := by
      by_contra hnone; push Not at hnone; exact hte (eq_emptyM_iff.mpr hnone)
    obtain ⟨f, hf_fn, hf_ran⟩ := exists_surj_of_cardLeM hne ht_cnt
    have hω_lam : omegaM M ∈ₘ E.lam := E.hlam_lim.1.1 _ E.crit_spec.2.1 _ E.omega_lt_crit
    have hωW : omegaM M ∈ₘ E.W := E.hW_tr E.lam E.lam_mem_W _ hω_lam
    have hfW : f ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
      rcases mem_prodM.mp (hf_fn.1 p hp) with ⟨n, hn, x, hxt, rfl⟩
      exact E.Vlam_closed_opair (E.ord_mem_Vlam (E.hlam_lim.1.1 _ hω_lam n hn))
        (E.ord_mem_Vlam (E.hlam_lim.1.1 γ hγ x (htγ x hxt)))
    have hjf_fn : IsFuncM (E.j ⬝ₘ f) (omegaM M) (E.j ⬝ₘ t) := by
      have h := E.j_isFunc hfW hωW htW hf_fn
      rwa [E.crit_spec.2.2.2 _ E.omega_lt_crit] at h
    have hjf_ran : ranM (E.j ⬝ₘ f) = (E.j ⬝ₘ t) := by
      rw [← E.j_ran hfW hωW htW hf_fn, hf_ran]
    rw [← hjf_ran]
    refine extM fun y => ?_
    rw [mem_ranM, mem_funcImgM]
    constructor
    · rintro ⟨n, hny⟩
      have hnω := (opairM_mem_prodM.mp (hjf_fn.1 _ hny)).1
      have h1 := E.j_app hfW hωW htW hf_fn hnω
      rw [E.crit_spec.2.2.2 n (E.crit_spec.1.1 _ E.omega_lt_crit n hnω)] at h1
      exact ⟨f ⬝ₘ n, appM_mem hf_fn hnω, h1.symm.trans (appM_eq_of_mem hjf_fn hny)⟩
    · rintro ⟨x, hxt, rfl⟩
      rcases mem_ranM.mp (hf_ran.symm ▸ hxt) with ⟨n, hnx⟩
      have hnω := (opairM_mem_prodM.mp (hf_fn.1 _ hnx)).1
      have hfx : (f ⬝ₘ n) = x := appM_eq_of_mem hf_fn hnx
      have h1 := E.j_app hfW hωW htW hf_fn hnω
      rw [E.crit_spec.2.2.2 n (E.crit_spec.1.1 _ E.omega_lt_crit n hnω), hfx] at h1
      have hp := opairM_appM_mem hjf_fn hnω
      rw [h1] at hp
      exact ⟨n, hp⟩

/-- **Bounded-Range Partition Theorem from `I1`**:
For every coloring `g : bdCountSubM lam → κ₀` inside `M`, there exist a bound `γ_bd < lam`,
a subset `X ⊆ γ_bd` of cardinality `κ₀`, and an ordinal `η < κ₀` such that `g(s) < η`
for every countable subset `s ⊆ X`. -/
theorem bounded_range_partition {g : M} (hg : IsFuncM g (bdCountSubM E.lam) E.crit) :
    ∃ X γ_bd η : M, γ_bd ∈ₘ E.lam ∧ X ⊆ₘ γ_bd ∧ CardEqM X E.crit ∧ η ∈ₘ E.crit ∧
      ∀ s : M, s ∈ₘ countSubM X → (g ⬝ₘ s) ∈ₘ η := by
  let κ₀ := E.crit
  let κ₁ := E.j ⬝ₘ κ₀
  let κ₂ := E.j ⬝ₘ κ₁
  have hκ₀_lam : κ₀ ∈ₘ E.lam := E.crit_spec.2.1
  have hκ₁_lam : κ₁ ∈ₘ E.lam := E.j_mem_lam hκ₀_lam
  have hκ₂_lam : κ₂ ∈ₘ E.lam := E.j_mem_lam hκ₁_lam
  have hκ₀W : κ₀ ∈ₘ E.W := E.crit_mem_W
  have hκ₁W : κ₁ ∈ₘ E.W := E.hW_tr E.lam E.lam_mem_W κ₁ hκ₁_lam
  have hκ₂W : κ₂ ∈ₘ E.W := E.hW_tr E.lam E.lam_mem_W κ₂ hκ₂_lam
  have hω_lam : omegaM M ∈ₘ E.lam := E.hlam_lim.1.1 _ hκ₀_lam _ E.omega_lt_crit
  have hωW : omegaM M ∈ₘ E.W := E.hW_tr E.lam E.lam_mem_W _ hω_lam
  -- Show `g ∈ W = V_{λ+1}`!
  have hgW : g ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
    rcases mem_prodM.mp (hg.1 p hp) with ⟨s, hs, c, hc, rfl⟩
    rcases mem_bdCountSubM.mp hs with ⟨_, γ, hγ, hsγ⟩
    exact E.Vlam_closed_opair (E.mem_Vlam_of_sub_ord hγ hsγ)
      (E.ord_mem_Vlam (E.hlam_lim.1.1 _ hκ₀_lam c hc))
  -- Build the witness `X₁ = funcImgM j κ₁ ⊆ κ₂ < lam` in `W` for `j(g)` with bound `η₁ = κ₀ < κ₁`!
  let X₁ : M := funcImgM E.j κ₁
  have hX₁_sub : X₁ ⊆ₘ κ₂ := fun y hy => by
    rcases mem_funcImgM.mp hy with ⟨α, hα, rfl⟩
    exact (E.j_mem_iff (E.hW_tr κ₁ hκ₁W α hα) hκ₁W).mp hα
  have hX₁W : X₁ ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W X₁ (E.mem_Vlam_of_sub_ord hκ₂_lam hX₁_sub)
  let b₁ : M := mkFuncM κ₁ (DefFn2.fix_left defFn2_appM E.j)
  have hb₁_fn : IsFuncM b₁ κ₁ X₁ := isFuncM_mkFuncM _ fun α hα => mem_funcImgM.mpr ⟨α, hα, rfl⟩
  have hb₁_bij : IsBijM b₁ κ₁ X₁ :=
    ⟨⟨hb₁_fn, fun α₁ hα₁ α₂ hα₂ heq => by
        rw [appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hα₁,
            appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hα₂] at heq
        exact E.j_inj (E.hW_tr κ₁ hκ₁W α₁ hα₁) (E.hW_tr κ₁ hκ₁W α₂ hα₂) heq⟩,
     fun y hy => by
        rcases mem_funcImgM.mp hy with ⟨α, hα, rfl⟩
        exact ⟨α, hα, appM_mkFuncM _ (fun a ha => mem_funcImgM.mpr ⟨a, ha, rfl⟩) hα⟩⟩
  have hb₁W : b₁ ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
    rcases mem_prodM.mp (hb₁_fn.1 p hp) with ⟨α, hα, y, hy, rfl⟩
    exact E.Vlam_closed_opair (E.ord_mem_Vlam (E.hlam_lim.1.1 κ₁ hκ₁_lam α hα))
      (E.ord_mem_Vlam (E.hlam_lim.1.1 κ₂ hκ₂_lam y (hX₁_sub y hy)))
  -- For every countable `s ⊆ X₁`, `s = j(t)` for a countable `t ⊆ κ₁`, hence `opairM s (g ⬝ₘ t) ∈ j(g)` with `g ⬝ₘ t ∈ κ₀`!
  have hjg_bd : ∀ s : M, s ⊆ₘ X₁ → CardLeM s (omegaM M) →
      ∃ c : M, c ∈ₘ κ₀ ∧ opairM s c ∈ₘ (E.j ⬝ₘ g) := by
    intro s hsX₁ hscnt
    let t : M := sepM κ₁ (Def1.comp_fn (DefFn2.fix_left defFn2_appM E.j) (Def1.mem_const s))
    have ht_sub_κ₁ : t ⊆ₘ κ₁ := fun α hα => ((mem_sepM _).mp hα).1
    have ht_img : funcImgM E.j t = s := extM fun y => by
      rw [mem_funcImgM]
      constructor
      · rintro ⟨α, hαt, rfl⟩; exact ((mem_sepM _).mp hαt).2
      · intro hys
        rcases mem_funcImgM.mp (hsX₁ y hys) with ⟨α, hακ₁, rfl⟩
        exact ⟨α, (mem_sepM _).mpr ⟨hακ₁, hys⟩, rfl⟩
    have ht_cnt : CardLeM t (omegaM M) := by
      let r := mkFuncM t (DefFn2.fix_left defFn2_appM E.j)
      have hr_fn : IsFuncM r t s := isFuncM_mkFuncM _ fun α hα => ((mem_sepM _).mp hα).2
      have hr_inj : IsInjM r t s :=
        ⟨hr_fn, fun α₁ hα₁ α₂ hα₂ heq => by
          rw [appM_mkFuncM _ (fun a ha => ((mem_sepM _).mp ha).2) hα₁,
              appM_mkFuncM _ (fun a ha => ((mem_sepM _).mp ha).2) hα₂] at heq
          exact E.j_inj (E.hW_tr κ₁ hκ₁W α₁ (ht_sub_κ₁ α₁ hα₁))
            (E.hW_tr κ₁ hκ₁W α₂ (ht_sub_κ₁ α₂ hα₂)) heq⟩
      exact cardLeM_trans ⟨r, hr_inj⟩ hscnt
    have hjt : (E.j ⬝ₘ t) = s := (E.j_countable_eq_img hκ₁_lam ht_sub_κ₁ ht_cnt).trans ht_img
    have ht_bd : t ∈ₘ bdCountSubM E.lam :=
      mem_bdCountSubM.mpr ⟨mem_countSubM.mpr ⟨subM_trans ht_sub_κ₁ (E.hlam_lim.1.1 κ₁ hκ₁_lam), ht_cnt⟩,
        κ₁, hκ₁_lam, ht_sub_κ₁⟩
    have hc : (g ⬝ₘ t) ∈ₘ κ₀ := appM_mem hg ht_bd
    have hpair : opairM t (g ⬝ₘ t) ∈ₘ g := opairM_appM_mem hg ht_bd
    have htV := E.mem_Vlam_of_sub_ord hκ₁_lam ht_sub_κ₁
    have hcV := E.ord_mem_Vlam (E.hlam_lim.1.1 _ hκ₀_lam _ hc)
    have hjp : opairM (E.j ⬝ₘ t) (E.j ⬝ₘ (g ⬝ₘ t)) ∈ₘ (E.j ⬝ₘ g) := by
      rw [← E.j_opair htV hcV]
      exact (E.j_mem_iff (E.hW_tr _ E.Vlam_mem_W _ (E.Vlam_closed_opair htV hcV)) hgW).mp hpair
    rw [hjt, E.crit_spec.2.2.2 _ hc] at hjp
    exact ⟨g ⬝ₘ t, hc, hjp⟩
  -- Express the bounded-range witness as a single first-order formula `Φ(lam, κ, g, ω)` over `W`.
  let isInjB : L_ZFC.BoundedFormula Empty 3 :=
    isFuncD ⊓ ballF 1 (ballF 1 (ballF 2 ((relabelVars ![0, 3, 5] memOpairD ⊓ relabelVars ![0, 4, 5] memOpairD) ⟹ eqF 3 4)))
  let isBijB : L_ZFC.BoundedFormula Empty 3 :=
    isInjB ⊓ ballF 2 (bexF 1 (relabelVars ![0, 4, 3] memOpairD))
  let Φ : L_ZFC.BoundedFormula Empty 4 :=
    bexF 0 (∃' (subF 5 4 ⊓
      (∃' (relabelVars ![6, 1, 5] isBijB)) ⊓
      bexF 1 (∀' ((subF 7 5 ⊓ ∃' (relabelVars ![8, 7, 3] isInjB)) ⟹
        bexF 6 (relabelVars ![2, 7, 8] memOpairD)))))
  have hInjB_iff : ∀ f A B : M, f ∈ₘ E.W → A ∈ₘ E.W → B ∈ₘ E.W →
      (realizeInP (fun z => z ∈ₘ E.W) isInjB ![f, A, B] ↔ IsInjM f A B) := fun f A B hf hA hB => by
    have hD0_inj : IsDelta0 isInjB :=
      IsDelta0.and isDelta0_isFuncD (IsDelta0.ball _ (IsDelta0.ball _ (IsDelta0.ball _
        (IsDelta0.imp (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
          (IsDelta0.relabel _ isDelta0_memOpairD)) (IsDelta0.eqF _ _)))))
    rw [hD0_inj.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv) ![f, A, B]
      (fun k => by match k with | ⟨0, _⟩ => exact hf | ⟨1, _⟩ => exact hA | ⟨2, _⟩ => exact hB)]
    simp only [isInjB, BoundedFormula.realize_inf, realize_isFuncD, realize_ballF,
      BoundedFormula.realize_imp, realize_relabelVars, realize_eqF]
    constructor
    · rintro ⟨hfn, hinj⟩
      refine ⟨hfn, fun x hx y hy heq => ?_⟩
      have h1 : opairM x (f ⬝ₘ x) ∈ₘ f := opairM_appM_mem hfn hx
      have h2 : opairM y (f ⬝ₘ x) ∈ₘ f := heq ▸ opairM_appM_mem hfn hy
      have hvec1 : (Fin.snoc (Fin.snoc (Fin.snoc ![f, A, B] x) y) (f ⬝ₘ x) ∘ (![0, 3, 5] : Fin 3 → Fin 6)) = ![f, x, f ⬝ₘ x] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      have hvec2 : (Fin.snoc (Fin.snoc (Fin.snoc ![f, A, B] x) y) (f ⬝ₘ x) ∘ (![0, 4, 5] : Fin 3 → Fin 6)) = ![f, y, f ⬝ₘ x] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      exact hinj x hx y hy (f ⬝ₘ x) (appM_mem hfn hx)
        ⟨by rw [hvec1]; exact (realize_memOpairD _ _ _).mpr h1,
         by rw [hvec2]; exact (realize_memOpairD _ _ _).mpr h2⟩
    · rintro ⟨hfn, hinj⟩
      refine ⟨hfn, fun x hx y hy z _ ⟨h1, h2⟩ => ?_⟩
      have hvec1 : (Fin.snoc (Fin.snoc (Fin.snoc ![f, A, B] x) y) z ∘ (![0, 3, 5] : Fin 3 → Fin 6)) = ![f, x, z] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      have hvec2 : (Fin.snoc (Fin.snoc (Fin.snoc ![f, A, B] x) y) z ∘ (![0, 4, 5] : Fin 3 → Fin 6)) = ![f, y, z] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hvec1] at h1; rw [hvec2] at h2
      have hx_z := appM_eq_of_mem hfn ((realize_memOpairD _ _ _).mp h1)
      have hy_z := appM_eq_of_mem hfn ((realize_memOpairD _ _ _).mp h2)
      exact hinj x hx y hy (hx_z.trans hy_z.symm)
  have hBijB_iff : ∀ f A B : M, f ∈ₘ E.W → A ∈ₘ E.W → B ∈ₘ E.W →
      (realizeInP (fun z => z ∈ₘ E.W) isBijB ![f, A, B] ↔ IsBijM f A B) := fun f A B hf hA hB => by
    rw [realizeInP_inf, hInjB_iff f A B hf hA hB]
    have hsurj : realizeInP (fun z => z ∈ₘ E.W) (ballF 2 (bexF 1 (relabelVars ![0, 4, 3] memOpairD))) ![f, A, B] ↔
        ∀ y : M, y ∈ₘ B → ∃ x : M, x ∈ₘ A ∧ opairM x y ∈ₘ f := by
      have hD0_s : IsDelta0 (ballF (n := 3) 2 (bexF 1 (relabelVars ![0, 4, 3] memOpairD))) :=
        IsDelta0.ball _ (IsDelta0.bex _ (IsDelta0.relabel _ isDelta0_memOpairD))
      rw [hD0_s.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv) ![f, A, B]
        (fun k => by match k with | ⟨0, _⟩ => exact hf | ⟨1, _⟩ => exact hA | ⟨2, _⟩ => exact hB)]
      simp only [realize_ballF, realize_bexF, realize_relabelVars]
      constructor
      · intro h y hy
        obtain ⟨x, hx, hxy⟩ := h y hy
        have hvec : (Fin.snoc (Fin.snoc ![f, A, B] y) x ∘ (![0, 4, 3] : Fin 3 → Fin 5)) = ![f, x, y] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hvec] at hxy
        exact ⟨x, hx, (realize_memOpairD _ _ _).mp hxy⟩
      · intro h y hy
        obtain ⟨x, hx, hxy⟩ := h y hy
        have hvec : (Fin.snoc (Fin.snoc ![f, A, B] y) x ∘ (![0, 4, 3] : Fin 3 → Fin 5)) = ![f, x, y] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        exact ⟨x, hx, by rw [hvec]; exact (realize_memOpairD _ _ _).mpr hxy⟩
    rw [hsurj]
    exact ⟨fun ⟨hinj, hs⟩ => ⟨hinj, fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hs y hy; exact ⟨x, hx, appM_eq_of_mem hinj.1 hxy⟩⟩,
      fun ⟨hinj, hs⟩ => ⟨hinj, fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hs y hy; exact ⟨x, hx, hxy ▸ opairM_appM_mem hinj.1 hx⟩⟩⟩
  have hΦ_iff : ∀ κ' g' : M, κ' ∈ₘ E.lam → g' ∈ₘ E.W →
      (realizeInM E.W Φ ![E.lam, κ', g', omegaM M] ↔
        ∃ γ_bd X η : M, γ_bd ∈ₘ E.lam ∧ X ⊆ₘ γ_bd ∧ CardEqM X κ' ∧ η ∈ₘ κ' ∧
          ∀ s : M, s ⊆ₘ X → CardLeM s (omegaM M) → ∃ c : M, c ∈ₘ η ∧ opairM s c ∈ₘ g') := by
    intro κ' g' hκ'_lam hg'W
    have hκ'W := E.hW_tr E.lam E.lam_mem_W κ' hκ'_lam
    have hbase : ∀ i : Fin 4, (![E.lam, κ', g', omegaM M] i) ∈ₘ E.W := fun i => by
      match i with
      | ⟨0, _⟩ => exact E.lam_mem_W
      | ⟨1, _⟩ => exact hκ'W
      | ⟨2, _⟩ => exact hg'W
      | ⟨3, _⟩ => exact hωW
    simp only [Φ, realizeInM, realizeInP_bex, realizeInP_ex, realizeInP_inf, realizeInP_all,
      realizeInP_imp, subF, realizeInP_ball, realizeInP_mem, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨γ_bd, hγW, hγ_lam, X, hXW, ⟨⟨hXγ, ⟨b, hbW, hbij⟩⟩, ⟨η, hηW, hηκ', hhit⟩⟩⟩
      have hX_sub : X ⊆ₘ γ_bd := fun x hx => hXγ x (E.hW_tr X hXW x hx) hx
      have hbij_eq : IsBijM b κ' X := by
        have hxs := snoc_mem (snoc_mem (snoc_mem hbase hγW) hXW) hbW
        have h1 := (realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![6, 1, 5] : Fin 3 → Fin 7) isBijB _ hxs).mp hbij
        have hvec : (Fin.snoc (Fin.snoc (Fin.snoc ![E.lam, κ', g', omegaM M] γ_bd) X) b ∘ (![6, 1, 5] : Fin 3 → Fin 7)) = ![b, κ', X] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hvec] at h1
        exact (hBijB_iff b κ' X hbW hκ'W hXW).mp h1
      refine ⟨γ_bd, X, η, hγ_lam, hX_sub, cardEqM_symm ⟨b, hbij_eq⟩, hηκ', fun s hsX hscnt => ?_⟩
      have hsW : s ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W s (E.mem_Vlam_of_sub_ord hγ_lam (subM_trans hsX hX_sub))
      obtain ⟨e, he_inj⟩ := hscnt
      have heW : e ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
        rcases mem_prodM.mp (he_inj.1.1 p hp) with ⟨x, hxs, n, hn, rfl⟩
        exact E.Vlam_closed_opair (E.ord_mem_Vlam (E.hlam_lim.1.1 γ_bd hγ_lam x (hX_sub x (hsX x hxs))))
          (E.ord_mem_Vlam (E.hlam_lim.1.1 _ hω_lam n hn))
      have he_real : realizeInP (fun z => z ∈ₘ E.W) (relabelVars (![8, 7, 3] : Fin 3 → Fin 9) isInjB)
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![E.lam, κ', g', omegaM M] γ_bd) X) η) s) e) := by
        have hxs := snoc_mem (snoc_mem (snoc_mem (snoc_mem (snoc_mem hbase hγW) hXW) hηW) hsW) heW
        rw [realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![8, 7, 3] : Fin 3 → Fin 9) isInjB _ hxs]
        have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![E.lam, κ', g', omegaM M] γ_bd) X) η) s) e ∘ (![8, 7, 3] : Fin 3 → Fin 9)) = ![e, s, omegaM M] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hvec]; exact (hInjB_iff e s (omegaM M) heW hsW hωW).mpr he_inj
      obtain ⟨c, hcW, hcη, hsc⟩ := hhit s hsW ⟨fun x _ hxs => hsX x hxs, ⟨e, heW, he_real⟩⟩
      have hxs := snoc_mem (snoc_mem (snoc_mem (snoc_mem (snoc_mem hbase hγW) hXW) hηW) hsW) hcW
      have h1 := (realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![2, 7, 8] : Fin 3 → Fin 9) memOpairD _ hxs).mp hsc
      have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![E.lam, κ', g', omegaM M] γ_bd) X) η) s) c ∘ (![2, 7, 8] : Fin 3 → Fin 9)) = ![g', s, c] := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hvec, isDelta0_memOpairD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv) ![g', s, c]
        (fun k => by match k with | ⟨0, _⟩ => exact hg'W | ⟨1, _⟩ => exact hsW | ⟨2, _⟩ => exact hcW)] at h1
      exact ⟨c, hcη, (realize_memOpairD g' s c).mp h1⟩
    · rintro ⟨γ_bd, X, η, hγ_lam, hX_sub, hXκ', hηκ', hhit⟩
      have hγW := E.hW_tr E.lam E.lam_mem_W γ_bd hγ_lam
      have hXW : X ∈ₘ E.W := E.hW_tr _ E.Vlam_mem_W X (E.mem_Vlam_of_sub_ord hγ_lam hX_sub)
      have hηW := E.hW_tr κ' hκ'W η hηκ'
      obtain ⟨b, hb_bij⟩ := cardEqM_symm hXκ'
      have hbW : b ∈ₘ E.W := E.mem_W_iff.mpr fun p hp => by
        rcases mem_prodM.mp (hb_bij.1.1.1 p hp) with ⟨α, hα, y, hy, rfl⟩
        exact E.Vlam_closed_opair (E.ord_mem_Vlam (E.hlam_lim.1.1 κ' hκ'_lam α hα))
          (E.ord_mem_Vlam (E.hlam_lim.1.1 γ_bd hγ_lam y (hX_sub y hy)))
      refine ⟨γ_bd, hγW, hγ_lam, X, hXW, ⟨⟨fun x _ hx => hX_sub x hx, ⟨b, hbW, ?_⟩⟩, ⟨η, hηW, hηκ', fun s hsW ⟨hsX, ⟨e, heW, he_real⟩⟩ => ?_⟩⟩⟩
      · have hxs := snoc_mem (snoc_mem (snoc_mem hbase hγW) hXW) hbW
        rw [realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![6, 1, 5] : Fin 3 → Fin 7) isBijB _ hxs]
        have hvec : (Fin.snoc (Fin.snoc (Fin.snoc ![E.lam, κ', g', omegaM M] γ_bd) X) b ∘ (![6, 1, 5] : Fin 3 → Fin 7)) = ![b, κ', X] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hvec]; exact (hBijB_iff b κ' X hbW hκ'W hXW).mpr hb_bij
      · have hsX' : s ⊆ₘ X := fun x hx => hsX x (E.hW_tr s hsW x hx) hx
        have hscnt : CardLeM s (omegaM M) := by
          have hxs := snoc_mem (snoc_mem (snoc_mem (snoc_mem (snoc_mem hbase hγW) hXW) hηW) hsW) heW
          have h1 := (realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![8, 7, 3] : Fin 3 → Fin 9) isInjB _ hxs).mp he_real
          have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![E.lam, κ', g', omegaM M] γ_bd) X) η) s) e ∘ (![8, 7, 3] : Fin 3 → Fin 9)) = ![e, s, omegaM M] := by
            funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
          rw [hvec] at h1
          exact ⟨e, (hInjB_iff e s (omegaM M) heW hsW hωW).mp h1⟩
        obtain ⟨c, hcη, hsc⟩ := hhit s hsX' hscnt
        have hcW := E.hW_tr η hηW c hcη
        refine ⟨c, hcW, hcη, ?_⟩
        have hxs := snoc_mem (snoc_mem (snoc_mem (snoc_mem (snoc_mem hbase hγW) hXW) hηW) hsW) hcW
        rw [realizeInP_relabelVars (P := fun z => z ∈ₘ E.W) (![2, 7, 8] : Fin 3 → Fin 9) memOpairD _ hxs]
        have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![E.lam, κ', g', omegaM M] γ_bd) X) η) s) c ∘ (![2, 7, 8] : Fin 3 → Fin 9)) = ![g', s, c] := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hvec, isDelta0_memOpairD.abs (fun z => z ∈ₘ E.W) (fun u v hu hv => E.hW_tr u hu v hv) ![g', s, c]
          (fun k => by match k with | ⟨0, _⟩ => exact hg'W | ⟨1, _⟩ => exact hsW | ⟨2, _⟩ => exact hcW)]
        exact (realize_memOpairD g' s c).mpr hsc
  -- Witness `Φ(lam, κ₁, j(g), ω)` using `(κ₂, X₁, κ₀)`!
  have hΦ_J : realizeInM E.W Φ ![E.lam, κ₁, E.j ⬝ₘ g, omegaM M] :=
    (hΦ_iff κ₁ (E.j ⬝ₘ g) hκ₁_lam (appM_mem E.hj_fn hgW)).mpr
      ⟨κ₂, X₁, κ₀, hκ₂_lam, hX₁_sub, cardEqM_symm ⟨b₁, hb₁_bij⟩, E.crit_lt_j_crit, hjg_bd⟩
  -- Pull back by elementarity of `j`!
  have hvec : (fun i : Fin 4 => E.j ⬝ₘ ![E.lam, κ₀, g, omegaM M] i) = ![E.lam, κ₁, E.j ⬝ₘ g, omegaM M] := by
    funext i; match i with
      | ⟨0, _⟩ => exact E.j_lam
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => exact E.crit_spec.2.2.2 _ E.omega_lt_crit
  have hΦ_0 : realizeInM E.W Φ ![E.lam, κ₀, g, omegaM M] :=
    (E.hj_elem Φ ![E.lam, κ₀, g, omegaM M]
      (fun k => by match k with | ⟨0, _⟩ => exact E.lam_mem_W | ⟨1, _⟩ => exact hκ₀W | ⟨2, _⟩ => exact hgW | ⟨3, _⟩ => exact hωW)).mpr
      (hvec ▸ hΦ_J)
  obtain ⟨γ_bd, X, η, hγ_lam, hXγ, hXκ₀, hηκ₀, hhit⟩ := (hΦ_iff κ₀ g hκ₀_lam hgW).mp hΦ_0
  refine ⟨X, γ_bd, η, hγ_lam, hXγ, hXκ₀, hηκ₀, fun s hsX => ?_⟩
  rcases mem_countSubM.mp hsX with ⟨hs_sub, hs_cnt⟩
  obtain ⟨c, hcη, hpair⟩ := hhit s hs_sub hs_cnt
  have hval : (g ⬝ₘ s) = c := appM_eq_of_mem hg hpair
  exact hval ▸ hcη

end I1EmbeddingM

end I1
end Erdos598
