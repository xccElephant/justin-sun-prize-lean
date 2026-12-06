/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Erdos474.Shelah88.CatchColor
public import Erdos474.Model.Erdos474M

/-!
# Direction 2: Negative Relative Consistency via Shelah's Measurable-Cardinal Forcing (`[Sh88]`)

Assembles the two-step forcing extension `M → M₁ = M[H] → M₂ = M₁[G]` starting from a countable
model `M ⊨ ZFC + MC`:
1. `M₁ = ForcingExt (prelimPoset hκ_inacc) hH` adds the length-`j κ` clean Shelah iteration `Qκ`
   whose top poset `ℙκ = mkIterPoset hQκ.1 ...` has the `ω₁`-cc (`shelahIter_ccc`) and `j κ`-many
   Cohen coordinates (`prelimExt_generic_iter`), and catches every coloring specification on `ℙκ`
   at a square-bracket stage `δ < j κ` (`prelimExt_catches_colorSpec`).
2. `M₂ = ForcingExt ℙκ hG` satisfies `ZFC`, `CardLeM κ₂ (powersetM (omegaM M₂))` (from the
   `j κ` Cohen reals), and `¬ E474OnM κ₂` (via `prelimExt_catches_colorSpec` + CCC unboundedness
   `ccc_exists_unb_stage`), hence `M₂ ⊨ ∼ E474_sentence`.
3. Concludes:
   - `erdos474_consistent_neg : Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC)`
   - `erdos474_not_provable : Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence)`
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos474
namespace Shelah88

open L_ZFC Model Forcing

/-! ### 1. First-Order Formulas `is3ColorF` and `colorValF`, and `E474OnM` Pullback -/

section Helpers

variable {N : Type*} [L_ZFC.Structure N] [hN : N ⊨ ZFC]

/-- `is3ColorF` (2 free vars: `0=X, 1=c`): `c` is a function `pairs2M X → threeM`. -/
def is3ColorF : L_ZFC.BoundedFormula Empty 2 :=
  BoundedFormula.ex (BoundedFormula.ex
    ((isPairs2F (Fin.last 2).castSucc (0 : Fin 4) ⊓
      isThreeF (Fin.last 3)) ⊓
      isFuncF (1 : Fin 4) (Fin.last 2).castSucc (Fin.last 3)))

lemma realize_is3ColorF (X c : N) :
    is3ColorF.Realize Empty.elim ![X, c] ↔ IsFuncM c (pairs2M X) (threeM N) := by
  simp only [is3ColorF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairs2F_iff, realize_isThreeF_iff, realize_isFuncF_iff]
  constructor
  · rintro ⟨U, T, ⟨hU, hT⟩, hfn⟩
    have h0 : Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) ![X, c] U) T (0 : Fin 4) = X := rfl
    have h1 : Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) ![X, c] U) T (1 : Fin 4) = c := rfl
    have h2 : Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) ![X, c] U) T (Fin.last 2).castSucc = U := rfl
    have h3 : Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) ![X, c] U) T (Fin.last 3) = T := rfl
    rw [h0, h2] at hU; rw [h3] at hT; rw [h1, h2, h3, hU, hT] at hfn
    exact hfn
  · intro hfn
    exact ⟨pairs2M X, threeM N, ⟨rfl, rfl⟩, hfn⟩

/-- `colorValF` (4 free vars: `0=c, 1=γ₁, 2=γ₂, 3=k`):
`(γ₁ = γ₂ ∧ k = 0) ∨ (γ₁ ≠ γ₂ ∧ ∃ p, p = {γ₁, γ₂} ∧ opairM p k ∈ c)`. -/
def colorValF : L_ZFC.BoundedFormula Empty 4 :=
  (eqF (1 : Fin 4) (2 : Fin 4) ⊓ emptyF (3 : Fin 4)) ⊔
  ((BoundedFormula.not (eqF (1 : Fin 4) (2 : Fin 4))) ⊓
    BoundedFormula.ex
      (pairF (Fin.last 4) (1 : Fin 5) (2 : Fin 5) ⊓
        memOpairF (0 : Fin 5) (Fin.last 4) (3 : Fin 5)))

lemma realize_colorValF (c γ₁ γ₂ k : N) :
    colorValF.Realize Empty.elim ![c, γ₁, γ₂, k] ↔
      (γ₁ = γ₂ ∧ k = emptyM N) ∨ (γ₁ ≠ γ₂ ∧ opairM (pairM γ₁ γ₂) k ∈ₘ c) := by
  simp only [colorValF, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex,
    realize_eqF, realize_emptyF, realize_pairF, realize_memOpairF_iff]
  have hem : (∀ z : N, ¬ z ∈ₘ k) ↔ k = emptyM N :=
    ⟨fun h => extM fun z => ⟨fun hz => (h z hz).elim, fun hz => (notMem_emptyM z hz).elim⟩,
     fun h z hz => notMem_emptyM z (h ▸ hz)⟩
  constructor
  · rintro (⟨h1, h2⟩ | ⟨hne, p, hp, hmem⟩)
    · exact Or.inl ⟨h1, hem.mp h2⟩
    · refine Or.inr ⟨hne, ?_⟩
      have h0 : Fin.snoc (α := fun _ => N) ![c, γ₁, γ₂, k] p (0 : Fin 5) = c := rfl
      have h1 : Fin.snoc (α := fun _ => N) ![c, γ₁, γ₂, k] p (1 : Fin 5) = γ₁ := rfl
      have h2 : Fin.snoc (α := fun _ => N) ![c, γ₁, γ₂, k] p (2 : Fin 5) = γ₂ := rfl
      have h3 : Fin.snoc (α := fun _ => N) ![c, γ₁, γ₂, k] p (3 : Fin 5) = k := rfl
      have h4 : Fin.snoc (α := fun _ => N) ![c, γ₁, γ₂, k] p (Fin.last 4) = p := rfl
      rw [h1, h2, h4] at hp; rw [h0, h3, h4] at hmem
      have hpeq : p = pairM γ₁ γ₂ := extM fun z => (hp z).trans mem_pairM.symm
      rwa [← hpeq]
  · rintro (⟨h1, h2⟩ | ⟨hne, hmem⟩)
    · exact Or.inl ⟨h1, hem.mpr h2⟩
    · exact Or.inr ⟨hne, pairM γ₁ γ₂, fun _ => mem_pairM, hmem⟩

/-- `E474OnM` pulls back along any injection `X ↪ Y` (`CardLeM X Y`). -/
lemma E474OnM_of_cardLe {X Y : N} (hXY : CardLeM X Y) (hY : E474OnM Y) : E474OnM X := by
  obtain ⟨f, hf_fn, hf_inj⟩ := hXY
  obtain ⟨c, hc_fn, hc_hit⟩ := hY
  have himg_def : DefFn1 N (fun p => c ⬝ₘ funcImgM f p) :=
    DefFn1.comp (DefFn2.fix_left defFn2_funcImgM f) (DefFn2.fix_left defFn2_appM c)
  have himg_pair : ∀ a b : N, a ∈ₘ X → b ∈ₘ X → funcImgM f (pairM a b) = pairM (f ⬝ₘ a) (f ⬝ₘ b) :=
    fun a b _ _ => extM fun z => by
      rw [mem_funcImgM, mem_pairM]; constructor
      · rintro ⟨w, hw, rfl⟩; rcases mem_pairM.mp hw with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨a, mem_pairM.mpr (Or.inl rfl), rfl⟩
        · exact ⟨b, mem_pairM.mpr (Or.inr rfl), rfl⟩
  have hran : ∀ p : N, p ∈ₘ pairs2M X → (c ⬝ₘ funcImgM f p) ∈ₘ threeM N := fun p hp => by
    rcases mem_pairs2M.mp hp with ⟨a, ha, b, hb, hne, rfl⟩
    rw [himg_pair a b ha hb]
    have hne' : (f ⬝ₘ a) ≠ (f ⬝ₘ b) := fun h => hne (hf_inj a ha b hb h)
    exact appM_mem hc_fn (mem_pairs2M.mpr ⟨_, appM_mem hf_fn ha, _, appM_mem hf_fn hb, hne', rfl⟩)
  let c' := mkFuncM (pairs2M X) himg_def
  refine ⟨c', isFuncM_mkFuncM himg_def hran, fun A hAX hAunc k hk => ?_⟩
  let A' := funcImgM f A
  have hA'Y : A' ⊆ₘ Y := fun z hz => by
    rcases mem_funcImgM.mp hz with ⟨a, ha, rfl⟩; exact appM_mem hf_fn (hAX a ha)
  have hA'unc : ¬ CardLeM A' (omegaM N) := fun hle => by
    have hAA' : CardLeM A A' := by
      let r := restrictM f A
      have hr_fn : IsFuncM r A A' :=
        ⟨fun p hp => by
           rcases mem_restrictM.mp hp with ⟨hpf, u, huA, v, rfl⟩
           have hv : v = (f ⬝ₘ u) := (appM_eq_of_mem hf_fn hpf).symm
           exact opairM_mem_prodM.mpr ⟨huA, mem_funcImgM.mpr ⟨u, huA, hv.symm⟩⟩,
         fun a ha => ⟨f ⬝ₘ a, mem_funcImgM.mpr ⟨a, ha, rfl⟩,
           mem_restrictM.mpr ⟨opairM_appM_mem hf_fn (hAX a ha), a, ha, f ⬝ₘ a, rfl⟩,
           fun y hy => (appM_eq_of_mem hf_fn (mem_restrictM.mp hy).1).symm⟩⟩
      refine ⟨r, hr_fn, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
      have h1 : (r ⬝ₘ a₁) = (f ⬝ₘ a₁) :=
        appM_eq_of_mem hr_fn (mem_restrictM.mpr ⟨opairM_appM_mem hf_fn (hAX a₁ ha₁), a₁, ha₁, f ⬝ₘ a₁, rfl⟩)
      have h2 : (r ⬝ₘ a₂) = (f ⬝ₘ a₂) :=
        appM_eq_of_mem hr_fn (mem_restrictM.mpr ⟨opairM_appM_mem hf_fn (hAX a₂ ha₂), a₂, ha₂, f ⬝ₘ a₂, rfl⟩)
      rw [h1, h2] at heq; exact hf_inj a₁ (hAX a₁ ha₁) a₂ (hAX a₂ ha₂) heq
    exact hAunc (cardLeM_trans hAA' hle)
  obtain ⟨x', hx', y', hy', hne', hcol⟩ := hc_hit A' hA'Y hA'unc k hk
  rcases mem_funcImgM.mp hx' with ⟨x, hxA, rfl⟩
  rcases mem_funcImgM.mp hy' with ⟨y, hyA, rfl⟩
  have hne : x ≠ y := fun h => hne' (congrArg (fun z => f ⬝ₘ z) h)
  have hpX : pairM x y ∈ₘ pairs2M X := mem_pairs2M.mpr ⟨x, hAX x hxA, y, hAX y hyA, hne, rfl⟩
  refine ⟨x, hxA, y, hyA, hne, ?_⟩
  rw [appM_mkFuncM himg_def hran hpX, himg_pair x y (hAX x hxA) (hAX y hyA)]
  exact hcol

/-- Extending a condition `u ∈ P_κ` at any Cohen coordinate `β ∈ κ` (`iterEseq Q ⬝ₘ β = 0`)
to have value `s' ∈ cohenCondsM` extending `u(β)` (whenever `β ∈ domM u`). -/
lemma iter_extend_cohen_coord {κ Q β u s' : N}
    (hQ : IsShelahIterM κ Q) (hβ : β ∈ₘ κ)
    (he0 : (iterEseq Q ⬝ₘ β) = emptyM N)
    (hu : u ∈ₘ (iterPseq Q ⬝ₘ κ)) (hs' : s' ∈ₘ cohenCondsM N)
    (hext : β ∈ₘ domM u → (u ⬝ₘ β) ⊆ₘ s') :
    ∃ w : N, w ∈ₘ (iterPseq Q ⬝ₘ κ) ∧ pleIter w u ∧ β ∈ₘ domM w ∧ (w ⬝ₘ β) = s' ∧
      ∀ γ : N, γ ∈ₘ domM w → γ ≠ β → γ ∈ₘ domM u ∧ (w ⬝ₘ γ) = (u ⬝ₘ γ) := by
  have hsβ_le : succOrdM β ⊆ₘ κ := ord_succ_le_of_lt (isOrdinalM_mem hQ.1 hβ) hQ.1 hβ
  have hsβ : succOrdM β ∈ₘ succOrdM κ := by
    rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hQ.1 hβ)) hQ.1).mp hsβ_le with hl | he
    · exact mem_succOrdM.mpr (Or.inr hl)
    · exact mem_succOrdM.mpr (Or.inl he)
  have hκ_s : κ ∈ₘ succOrdM κ := mem_succOrdM.mpr (Or.inl rfl)
  have hβ_s : β ∈ₘ succOrdM κ := mem_succOrdM.mpr (Or.inr hβ)
  have hu_β : restrictSet u β ∈ₘ (iterPseq Q ⬝ₘ β) :=
    restrictSet_ord_mem_iter hQ hβ_s hκ_s (hQ.1.1 β hβ) hu
  obtain ⟨hq_mem, hq_ple, hq_β, hq_dom⟩ := extend_top_cohen hQ hβ he0 hu_β hs'
  set q := restrictSet u β ∪ₘ singM (opairM β s')
  have hupf := ((hQ.2.2.2.2.2 κ hκ_s u).mp hu).1
  have hqpf := ((hQ.2.2.2.2.2 (succOrdM β) hsβ q).mp hq_mem).1
  have hq_ge_res : pleIter q (restrictSet u (succOrdM β)) := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [domM_restrictSet hupf] at ha
      rcases mem_succOrdM.mp (mem_interM.mp ha).2 with rfl | halt
      · exact hq_dom
      · exact hq_ple.1 a (by rw [domM_restrictSet hupf]; exact mem_interM.mpr ⟨(mem_interM.mp ha).1, halt⟩)
    · rw [domM_restrictSet hupf] at ha
      rw [appM_restrictSet hupf (mem_interM.mp ha).1 (mem_interM.mp ha).2]
      rcases mem_succOrdM.mp (mem_interM.mp ha).2 with rfl | halt
      · rw [hq_β]; exact hext (mem_interM.mp ha).1
      · have h1 := hq_ple.2 a (by rw [domM_restrictSet hupf]; exact mem_interM.mpr ⟨(mem_interM.mp ha).1, halt⟩)
        rwa [appM_restrictSet hupf (mem_interM.mp ha).1 halt] at h1
  obtain ⟨hw_mem, hw_q, hw_u⟩ := amalgamate_tail_mem_iter hQ hsβ hκ_s hsβ_le hu hq_mem hq_ge_res
  set w := q ∪ₘ restrictSet u (κ \ₘ succOrdM β)
  have hwpf := ((hQ.2.2.2.2.2 κ hκ_s w).mp hw_mem).1
  have hwβ_eq : (w ⬝ₘ β) = s' := by
    have hmem_w : opairM β s' ∈ₘ w :=
      mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))))
    exact appM_eq_of_mem (isFuncM_of_finPartFunsM hwpf) hmem_w
  refine ⟨w, hw_mem, hw_u, hw_q.1 β hq_dom, hwβ_eq, fun γ hγw hγne => ?_⟩
  rcases mem_domM.mp hγw with ⟨v, hγv⟩
  have hγu : opairM γ v ∈ₘ u := by
    rcases mem_unionM.mp hγv with h1 | h2
    · rcases mem_unionM.mp h1 with h1a | h1b
      · exact (mem_restrictSet.mp h1a).1
      · exact (hγne (opairM_inj (mem_singM.mp h1b)).1).elim
    · exact (mem_restrictSet.mp h2).1
  exact ⟨mem_domM.mpr ⟨v, hγu⟩,
    (appM_eq_of_mem (isFuncM_of_finPartFunsM hwpf) hγv).trans
      (appM_eq_of_mem (isFuncM_of_finPartFunsM hupf) hγu).symm⟩

/-- Helper: `x ↦ sepM B (R x)` is definable for fixed `B` and `R : Def2`. -/
private lemma defFn1_sepM_const (B : N) {R : N → N → Prop} (hR : Def2 N R) :
    DefFn1 N (fun x => sepM B (Def1.of_def2_left x hR)) := by
  have h3 : Def3 N (fun x y z => z ∈ₘ y ↔ z ∈ₘ B ∧ R x z) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def1_2 (Def1.mem_const B)).and (Def3.of_def2_02 hR))
  exact (Def2.all_of_def3 h3).iff_of_equiv fun x y => by
    constructor
    · intro h; exact extM fun z => by rw [mem_sepM]; exact (h z).symm
    · rintro rfl z; rw [mem_sepM]

/-- Helper: `A ↦ imageM A hf` is definable for `hf : DefFn1`. -/
private lemma defFn1_imageM_of {f : N → N} (hf : DefFn1 N f) :
    DefFn1 N (fun A => imageM A hf) := by
  have h3 : Def3 N (fun A y z => z ∈ₘ y ↔ ∃ a : N, a ∈ₘ A ∧ f a = z) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Definable.ex ((Definable.mem 3 0).and (hf.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2)))).iff_of_equiv fun xs => Iff.rfl)
  exact (Def2.all_of_def3 h3).iff_of_equiv fun A y => by
    constructor
    · intro h; exact extM fun z => by rw [mem_imageM hf]; exact (h z).symm
    · rintro rfl z; rw [mem_imageM hf]

/-- **CCC Unboundedness Lemma** inside any `N ⊨ ZFC`: for an `ω₁`-cc poset `ℙ` and any sequence
`q : ω₁ → ℙ.P`, there exists `ξ_* ∈ ω₁` such that for every `α ∈ ω₁` and every `u ≤ q(ξ_*)`,
there exists `ξ ∈ ω₁` with `α ∈ ξ` and `compat ℙ u (q(ξ))`! -/
lemma ccc_exists_unb_stage (ℙ : ForcingPoset N)
    (hcc : IsKappaCCM ℙ (succCardM (omegaM N)))
    {q : N} (_hq_fn : IsFuncM q (succCardM (omegaM N)) ℙ.P) :
    ∃ ξs : N, ξs ∈ₘ succCardM (omegaM N) ∧
      ∀ α u : N, α ∈ₘ succCardM (omegaM N) → ple ℙ u (q ⬝ₘ ξs) →
        ∃ ξ : N, ξ ∈ₘ succCardM (omegaM N) ∧ α ∈ₘ ξ ∧ compat ℙ u (q ⬝ₘ ξ) := by
  let ω₁ := succCardM (omegaM N)
  have hω_inf : IsInfCardinalM (omegaM N) := ⟨omegaM_isCardinal, subM_refl _⟩
  have hω₁_reg : IsRegularCardM ω₁ := succCardM_isRegular hω_inf
  have hω₁_ord : IsOrdinalM ω₁ := hω₁_reg.1.1.1
  by_contra hnone
  push Not at hnone
  -- Every `ξ ∈ ω₁` admits `(u, α) ∈ ℙ.P × ω₁` with `ple ℙ u (q ⬝ₘ ξ)` and `∀ ζ ∈ ω₁, α ∈ ζ → ¬ compat ℙ u (q ⬝ₘ ζ)`!
  -- Build a choice function on `powersetM (ℙ.P × ω₁) \ {∅}` and run `transfinite_rec` of length `ω₁`!
  let Space := prodM ℙ.P ω₁
  obtain ⟨ch, _, hch_mem⟩ := choiceM (F := powersetM Space \ₘ singM (emptyM N)) fun A hA => by
    by_contra hnoneA; push Not at hnoneA
    exact (mem_sdiffM.mp hA).2 (mem_singM.mpr (extM fun x => ⟨fun hx => (hnoneA x hx).elim, fun hx => (notMem_emptyM x hx).elim⟩))
  let Good : N → N → Prop := fun ξ p =>
    ple ℙ (fstM p) (q ⬝ₘ ξ) ∧ sndM p ∈ₘ ω₁ ∧
      ∀ ζ : N, ζ ∈ₘ ω₁ → sndM p ∈ₘ ζ → ¬ compat ℙ (fstM p) (q ⬝ₘ ζ)
  have hGood_def : Def2 N Good := by
    have hple : Def2 N (fun ξ p => ple ℙ (fstM p) (q ⬝ₘ ξ)) :=
      (Definable.ex (Definable.ex
        ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
          (((DefFn2.fix_left defFn2_appM q).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            (def2_ple ℙ |>.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3)))))).iff_of_equiv fun xs =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by
           have h1' : fstM (xs 1) = a := h1; have h2' : (q ⬝ₘ xs 0) = b := h2
           dsimp only; rw [h1', h2']; exact h3,
         fun h => ⟨_, _, rfl, rfl, h⟩⟩
    have hsnd : Def2 N (fun _ p => sndM p ∈ₘ ω₁) :=
      Def2.of_def1_right (Def1.comp_fn defFn1_sndM (Def1.mem_const ω₁))
    have hcomp3 : Definable N (fun zs : Fin 3 → N => compat ℙ (fstM (zs 1)) (q ⬝ₘ zs 2)) :=
      (Definable.ex (Definable.ex
        ((defFn1_fstM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
          (((DefFn2.fix_left defFn2_appM q).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4)).and
            ((def2_compat ℙ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4)))))).iff_of_equiv fun zs =>
        ⟨fun ⟨a, b, h1, h2, h3⟩ => by
           have h1' : fstM (zs 1) = a := h1; have h2' : (q ⬝ₘ zs 2) = b := h2
           rw [h1', h2']; exact h3,
         fun h => ⟨_, _, rfl, rfl, h⟩⟩
    have hsnd_mem : Definable N (fun zs : Fin 3 → N => sndM (zs 1) ∈ₘ zs 2) :=
      (Definable.ex ((defFn1_sndM.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)).and
        (Definable.mem 3 2))).iff_of_equiv fun zs =>
        ⟨fun ⟨a, h1, h2⟩ => by have h1' : sndM (zs 1) = a := h1; rw [h1']; exact h2,
         fun h => ⟨_, rfl, h⟩⟩
    have hfor : Def2 N (fun _ p => ∀ ζ : N, ζ ∈ₘ ω₁ → sndM p ∈ₘ ζ → ¬ compat ℙ (fstM p) (q ⬝ₘ ζ)) :=
      Definable.all (((Def1.mem_const ω₁).reindex (fun _ : Fin 1 => 2)).imp
        (hsnd_mem.imp hcomp3.not))
    exact hple.and (hsnd.and hfor)
  let cand : N → N := fun ξ => sepM Space (Def1.of_def2_left ξ hGood_def)
  have hcand_def : DefFn1 N cand := defFn1_sepM_const Space hGood_def
  let pick : N → N := fun ξ => ch ⬝ₘ cand ξ
  have hpick_def : DefFn1 N pick := DefFn1.comp hcand_def (DefFn2.fix_left defFn2_appM ch)
  have hpick_good : ∀ ξ : N, ξ ∈ₘ ω₁ → Good ξ (pick ξ) := fun ξ hξ => by
    obtain ⟨α, u, hα, huq, hnc⟩ := hnone ξ hξ
    have hp_in : opairM u α ∈ₘ cand ξ := (mem_sepM _).mpr
      ⟨opairM_mem_prodM.mpr ⟨ple_mem_left ℙ huq, hα⟩, by
        dsimp only [Good]; rw [fstM_opairM, sndM_opairM]
        exact ⟨huq, hα, hnc⟩⟩
    have hne : cand ξ ≠ emptyM N := fun h0 => notMem_emptyM _ (h0 ▸ hp_in)
    have hcin : cand ξ ∈ₘ (powersetM Space \ₘ singM (emptyM N)) :=
      mem_sdiffM.mpr ⟨mem_powersetM.mpr (sepM_sub _), fun h => hne (mem_singM.mp h)⟩
    exact ((mem_sepM _).mp (hch_mem _ hcin)).2
  -- Recursion step on partial sequence `f` of length `i < ω₁` producing `opairM ξ_i (pick ξ_i)`:
  -- `ξ_i := succOrdM (sUnionM (imageM (ranM f) (fun x => sndM (sndM x))))`!
  have hsnd2_def : DefFn1 N (fun x => sndM (sndM x)) := DefFn1.comp defFn1_sndM defFn1_sndM
  let stepFn : N → N := fun f =>
    let ξ := succOrdM (sUnionM (imageM (ranM f) hsnd2_def))
    opairM ξ (pick ξ)
  have hstep_def : DefFn1 N stepFn := by
    have hξ : DefFn1 N (fun f => succOrdM (sUnionM (imageM (ranM f) hsnd2_def))) :=
      DefFn1.comp (DefFn1.comp (DefFn1.comp defFn1_ranM (defFn1_imageM_of hsnd2_def)) defFn1_sUnionM) defFn1_succOrdM
    exact defFn1_comp_pair hξ (DefFn1.comp hξ hpick_def) defFn2_opairM
  obtain ⟨seq, _, hseq_fn, hseq_rec⟩ := transfinite_rec hstep_def ω₁ hω₁_ord
  have hres_ran : ∀ i : N, i ∈ₘ ω₁ → ∀ y : N, y ∈ₘ ranM (restrictM seq i) ↔ ∃ j : N, j ∈ₘ i ∧ y = (seq ⬝ₘ j) :=
    fun i hi y => by
      have hrf := isFuncM_restrict hseq_fn (hω₁_ord.1 i hi)
      rw [mem_ranM]; constructor
      · rintro ⟨j, hjy⟩
        have hji : j ∈ₘ i := (opairM_mem_prodM.mp (hrf.1 _ hjy)).1
        exact ⟨j, hji, (appM_eq_of_mem hrf hjy).symm.trans (appM_restrict hseq_fn (hω₁_ord.1 i hi) hji)⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨j, by rw [← appM_restrict hseq_fn (hω₁_ord.1 i hi) hji]; exact opairM_appM_mem hrf hji⟩
  have hInv : ∀ i : N, IsOrdinalM i → i ∈ₘ ω₁ →
      fstM (seq ⬝ₘ i) ∈ₘ ω₁ ∧ Good (fstM (seq ⬝ₘ i)) (sndM (seq ⬝ₘ i)) ∧
      ∀ j : N, j ∈ₘ i → sndM (sndM (seq ⬝ₘ j)) ∈ₘ fstM (seq ⬝ₘ i) := by
    have hP : Def1 N (fun i => i ∈ₘ ω₁ →
        fstM (seq ⬝ₘ i) ∈ₘ ω₁ ∧ Good (fstM (seq ⬝ₘ i)) (sndM (seq ⬝ₘ i)) ∧
        ∀ j : N, j ∈ₘ i → sndM (sndM (seq ⬝ₘ j)) ∈ₘ fstM (seq ⬝ₘ i)) := by
      have h1 : Def1 N (fun i => fstM (seq ⬝ₘ i) ∈ₘ ω₁) :=
        Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM) (Def1.mem_const ω₁)
      have h2 : Def1 N (fun i => Good (fstM (seq ⬝ₘ i)) (sndM (seq ⬝ₘ i))) :=
        (Definable.ex (Definable.ex
          (((DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM).reindex (fun k : Fin 2 => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
            (((DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_sndM).reindex (fun k : Fin 2 => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
              (hGood_def.reindex (fun k : Fin 2 => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)))))).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, ha, hb, hg⟩ => by
             have ha' : fstM (seq ⬝ₘ xs 0) = a := ha; have hb' : sndM (seq ⬝ₘ xs 0) = b := hb
             dsimp only; rw [ha', hb']; exact hg,
           fun hg => ⟨_, _, rfl, rfl, hg⟩⟩
      have h3_inner : Def2 N (fun i j => j ∈ₘ i → sndM (sndM (seq ⬝ₘ j)) ∈ₘ fstM (seq ⬝ₘ i)) :=
        (Def2.mem.swap).imp
          ((Definable.ex (Definable.ex
            (((DefFn1.comp (DefFn2.fix_left defFn2_appM seq) hsnd2_def).reindex
                (fun k : Fin 2 => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
              (((DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_fstM).reindex
                  (fun k : Fin 2 => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
                (Definable.mem 2 3))))).iff_of_equiv fun xs =>
            ⟨fun ⟨a, b, ha, hb, hm⟩ => by
               have ha' : sndM (sndM (seq ⬝ₘ xs 1)) = a := ha; have hb' : fstM (seq ⬝ₘ xs 0) = b := hb
               dsimp only; rw [ha', hb']; exact hm,
             fun hm => ⟨_, _, rfl, rfl, hm⟩⟩)
      have h3 : Def1 N (fun i => ∀ j : N, j ∈ₘ i → sndM (sndM (seq ⬝ₘ j)) ∈ₘ fstM (seq ⬝ₘ i)) :=
        Def1.all_of_def2 h3_inner
      exact (Def1.mem_const ω₁).imp (h1.and (h2.and h3))
    refine ord_ind hP fun i hi_ord ih hi => ?_
    set U := sUnionM (imageM (ranM (restrictM seq i)) hsnd2_def)
    have hseq_i : (seq ⬝ₘ i) = opairM (succOrdM U) (pick (succOrdM U)) := hseq_rec i hi
    have hf_def : DefFn1 N (fun j => sndM (sndM (seq ⬝ₘ j))) :=
      DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_sndM) defFn1_sndM
    have hf_ran : ∀ j : N, j ∈ₘ i → sndM (sndM (seq ⬝ₘ j)) ∈ₘ ω₁ := fun j hj =>
      (ih j hj (hω₁_ord.1 i hi j hj)).2.1.2.1
    obtain ⟨δ, hδω₁, hδbd⟩ := hω₁_reg.2 i (mkFuncM i hf_def) hi (isFuncM_mkFuncM hf_def hf_ran)
    have hU_sub : U ⊆ₘ δ := fun x hx => by
      rcases mem_sUnionM.mp hx with ⟨a, ha, hxa⟩
      rcases (mem_imageM hsnd2_def).mp ha with ⟨y, hy, rfl⟩
      rcases (hres_ran i hi y).mp hy with ⟨j, hji, rfl⟩
      have hlt := hδbd j hji; rw [appM_mkFuncM hf_def hf_ran hji] at hlt
      exact (isOrdinalM_mem hω₁_ord hδω₁).1 _ hlt x hxa
    have hU_ord : IsOrdinalM U := by
      have hδo := isOrdinalM_mem hω₁_ord hδω₁
      exact ⟨fun x hx y hy => by
          rcases mem_sUnionM.mp hx with ⟨a, ha, hxa⟩
          rcases (mem_imageM hsnd2_def).mp ha with ⟨z, hz, rfl⟩
          rcases (hres_ran i hi z).mp hz with ⟨j, hji, rfl⟩
          exact mem_sUnionM.mpr ⟨_, ha, (isOrdinalM_mem hω₁_ord (hf_ran j hji)).1 x hxa y hy⟩,
        fun x hx => hδo.2.1 x (hU_sub x hx),
        fun x hx y hy z hz => hδo.2.2.1 x (hU_sub x hx) y (hU_sub y hy) z (hU_sub z hz),
        fun x hx y hy => hδo.2.2.2 x (hU_sub x hx) y (hU_sub y hy)⟩
    have hU_lt : U ∈ₘ ω₁ := by
      rcases (ord_sub_iff hU_ord (isOrdinalM_mem hω₁_ord hδω₁)).mp hU_sub with hl | he
      · exact hω₁_ord.1 δ hδω₁ _ hl
      · exact he ▸ hδω₁
    have hsU_lt : succOrdM U ∈ₘ ω₁ := succOrdM_mem_of_infCardinal hω₁_reg.1 hU_lt
    rw [hseq_i, fstM_opairM, sndM_opairM]
    refine ⟨hsU_lt, hpick_good _ hsU_lt, fun j hji => ?_⟩
    have hj_sub : sndM (sndM (seq ⬝ₘ j)) ⊆ₘ U := fun x hx =>
      mem_sUnionM.mpr ⟨sndM (sndM (seq ⬝ₘ j)),
        (mem_imageM hsnd2_def).mpr ⟨seq ⬝ₘ j, (hres_ran i hi _).mpr ⟨j, hji, rfl⟩, rfl⟩, hx⟩
    rcases (ord_sub_iff (isOrdinalM_mem hω₁_ord (hf_ran j hji)) hU_ord).mp hj_sub with hl | he
    · exact mem_succOrdM.mpr (Or.inr hl)
    · exact mem_succOrdM.mpr (Or.inl he)
  -- Define `u : ω₁ → ℙ.P` by `u(i) := fstM (sndM (seq ⬝ₘ i))`: an antichain of size `ω₁`!
  have hu_def : DefFn1 N (fun i => fstM (sndM (seq ⬝ₘ i))) :=
    DefFn1.comp (DefFn1.comp (DefFn2.fix_left defFn2_appM seq) defFn1_sndM) defFn1_fstM
  have hu_ran : ∀ i : N, i ∈ₘ ω₁ → fstM (sndM (seq ⬝ₘ i)) ∈ₘ ℙ.P := fun i hi =>
    ple_mem_left ℙ (hInv i (isOrdinalM_mem hω₁_ord hi) hi).2.1.1
  let f := mkFuncM ω₁ hu_def
  have hf_fn : IsFuncM f ω₁ ℙ.P := isFuncM_mkFuncM hu_def hu_ran
  have hf_ac : ∀ i j : N, i ∈ₘ ω₁ → j ∈ₘ ω₁ → i ≠ j → ¬ compat ℙ (f ⬝ₘ i) (f ⬝ₘ j) := fun i j hi hj hne => by
    rw [appM_mkFuncM hu_def hu_ran hi, appM_mkFuncM hu_def hu_ran hj]
    rcases ord_trichotomy (isOrdinalM_mem hω₁_ord hi) (isOrdinalM_mem hω₁_ord hj) with hlt | heq | hgt
    · intro hc
      have hIi := hInv i (isOrdinalM_mem hω₁_ord hi) hi
      have hIj := hInv j (isOrdinalM_mem hω₁_ord hj) hj
      have hnc := hIi.2.1.2.2 (fstM (seq ⬝ₘ j)) hIj.1 (hIj.2.2 i hlt)
      obtain ⟨w, hwP, hwi, hwj⟩ := hc
      exact hnc ⟨w, hwP, hwi, ℙ.trans _ _ _ hwj hIj.2.1.1⟩
    · exact (hne heq).elim
    · intro hc
      have hIi := hInv i (isOrdinalM_mem hω₁_ord hi) hi
      have hIj := hInv j (isOrdinalM_mem hω₁_ord hj) hj
      have hnc := hIj.2.1.2.2 (fstM (seq ⬝ₘ i)) hIi.1 (hIi.2.2 j hgt)
      obtain ⟨w, hwP, hwi, hwj⟩ := hc
      exact hnc ⟨w, hwP, hwj, ℙ.trans _ _ _ hwi hIi.2.1.1⟩
  have hf_inj : IsInjM f ω₁ ℙ.P := ⟨hf_fn, fun i hi j hj heq => by
    by_contra hne
    exact hf_ac i j hi hj hne ⟨f ⬝ₘ i, appM_mem hf_fn hi, ℙ.refl _ (appM_mem hf_fn hi), heq ▸ ℙ.refl _ (appM_mem hf_fn hi)⟩⟩
  let A := funcImgM f ω₁
  have hA_ac : IsAntichainM ℙ A := ⟨fun p hp => by
      rcases mem_funcImgM.mp hp with ⟨i, hi, rfl⟩; exact appM_mem hf_fn hi,
    fun p q hp hq hne => by
      rcases mem_funcImgM.mp hp with ⟨i, hi, rfl⟩
      rcases mem_funcImgM.mp hq with ⟨j, hj, rfl⟩
      exact hf_ac i j hi hj fun h => hne (congrArg (fun x => f ⬝ₘ x) h)⟩
  have hA_ge : CardLeM ω₁ A :=
    ⟨f, ⟨fun r hr => by
          rcases mem_prodM.mp (hf_fn.1 r hr) with ⟨i, hi, y, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, mem_funcImgM.mpr ⟨i, hi, appM_eq_of_mem hf_fn hr⟩⟩,
        fun i hi => by
          obtain ⟨y, _, hiy, huniq⟩ := hf_fn.2 i hi
          exact ⟨y, mem_funcImgM.mpr ⟨i, hi, appM_eq_of_mem hf_fn hiy⟩, hiy, huniq⟩⟩,
     hf_inj.2⟩
  have hA_lt : CardLtM A ω₁ := hcc.2 A hA_ac
  exact hA_lt.2 (cardLeM_antisymm hA_lt.1 hA_ge)

end Helpers

/-! ### 2. Two-Step Forcing Extension `M → M₁ → M₂` -/

section TwoStepModel

variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC] [Countable M]
  {κ U : M} (hκ : IsInfCardinalM κ) (hωκ : omegaM M ∈ₘ κ) (hU : IsNormalUltrafilterM κ U)
  (hκ_inacc : IsStronglyInaccessibleM κ)
  {H : Set M} (hH : IsGenericFilter (prelimPoset hκ_inacc) H)

local instance : ForcingExt (prelimPoset hκ_inacc) hH ⊨ ZFC :=
  forcingExt_models_ZFC (prelimPoset hκ_inacc) hH

/-- Auxiliary: `embedG` commutes with `natToM` for any forcing poset. -/
private lemma embedG_natToM_gen {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] [Countable N]
    (ℙ : ForcingPoset N) {G : Set N} (hG : IsGenericFilter ℙ G) :
    ∀ n : ℕ, embedG ℙ hG (natToM N n) = natToM (ForcingExt ℙ hG) n
  | 0 => embedG_emptyM ℙ hG
  | n + 1 => by
      change embedG ℙ hG (succOrdM (natToM N n)) = succOrdM (natToM (ForcingExt ℙ hG) n)
      rw [embedG_succOrdM ℙ hG, embedG_natToM_gen ℙ hG n]

/-- **Step 2A (Continuum Size)**: the `j κ`-many Cohen coordinates of `Qκ` produce `κ₂`-many
distinct reals in `M₂ = ForcingExt ℙκ hG`, hence `CardLeM (j₂ (j κ)) (powersetM (omegaM M₂))`. -/
lemma cohen_reals_cardLe
    {Qκ : ForcingExt (prelimPoset hκ_inacc) hH}
    (hQκ : IsCleanShelahIterM (embedG (prelimPoset hκ_inacc) hH κ) Qκ)
    (hC_eq : CardEqM (sepM (embedG (prelimPoset hκ_inacc) hH κ)
        (Def1.comp_fn (DefFn2.fix_left defFn2_appM (iterEseq Qκ))
          (Def1.eq_const (emptyM (ForcingExt (prelimPoset hκ_inacc) hH)))))
        (embedG (prelimPoset hκ_inacc) hH κ))
    {G : Set (ForcingExt (prelimPoset hκ_inacc) hH)}
    (hG : IsGenericFilter (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) G) :
    let : ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG ⊨ ZFC := forcingExt_models_ZFC _ hG
    CardLeM (embedG (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG (embedG (prelimPoset hκ_inacc) hH κ))
      (powersetM (omegaM (ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG))) := by
  let : ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG ⊨ ZFC := forcingExt_models_ZFC _ hG
  let M₁ := ForcingExt (prelimPoset hκ_inacc) hH
  let κ₁ : M₁ := embedG (prelimPoset hκ_inacc) hH κ
  let ℙκ : ForcingPoset M₁ := mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))
  let M₂ := ForcingExt ℙκ hG
  let j₂ : M₁ → M₂ := embedG ℙκ hG
  let G_M₂ : M₂ := mkExt ℙκ hG ⟨Gdot ℙκ, isPName_Gdot ℙκ⟩
  let C₁ : M₁ := sepM κ₁ (Def1.comp_fn (DefFn2.fix_left defFn2_appM (iterEseq Qκ)) (Def1.eq_const (emptyM M₁)))
  -- Lift `CardEqM C₁ κ₁` to `CardEqM (j₂ C₁) (j₂ κ₁)` in `M₂`!
  have hC₂_eq : CardEqM (j₂ κ₁) (j₂ C₁) := by
    obtain ⟨f, hf⟩ := cardEqM_symm hC_eq
    exact ⟨j₂ f, (embedG_isBijM ℙκ hG).mpr hf⟩
  -- Define `Φ(β') := { n ∈ ω_{M₂} : ∃ p ∈ G_M₂, ∃ s, opairM β' s ∈ p ∧ opairM n 1 ∈ s }` for `β' ∈ j₂ C₁`!
  have hReal_def : Def2 M₂ (fun β' n =>
      ∃ p : M₂, p ∈ₘ G_M₂ ∧ ∃ s : M₂, opairM β' s ∈ₘ p ∧ opairM n (natToM M₂ 1) ∈ₘ s) := by
    have hmop : Definable M₂ (fun zs : Fin 3 → M₂ => opairM (zs 0) (zs 1) ∈ₘ zs 2) :=
      (Definable.ex ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
        (Definable.mem 3 2))).iff_of_equiv fun zs =>
        ⟨fun ⟨a, ha, hm⟩ => by have ha' : opairM (zs 0) (zs 1) = a := ha; rw [ha']; exact hm,
         fun hm => ⟨_, rfl, hm⟩⟩
    have hmop1 : Definable M₂ (fun zs : Fin 2 → M₂ => opairM (zs 0) (natToM M₂ 1) ∈ₘ zs 1) :=
      (Definable.ex (((DefFn2.fix_right defFn2_opairM (natToM M₂ 1)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (Definable.mem 2 1))).iff_of_equiv fun zs =>
        ⟨fun ⟨a, ha, hm⟩ => by have ha' : opairM (zs 0) (natToM M₂ 1) = a := ha; rw [ha']; exact hm,
         fun hm => ⟨_, rfl, hm⟩⟩
    exact Definable.ex (((Def1.mem_const G_M₂).reindex (fun _ : Fin 1 => 2)).and
      (Definable.ex ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2)).and
        (hmop1.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3)))))
  let realOf : M₂ → M₂ := fun β' => sepM (omegaM M₂) (Def1.of_def2_left β' hReal_def)
  have hrealOf_def : DefFn1 M₂ realOf := defFn1_sepM_const (omegaM M₂) hReal_def
  have hrealOf_ran : ∀ β' : M₂, β' ∈ₘ j₂ C₁ → realOf β' ∈ₘ powersetM (omegaM M₂) :=
    fun _ _ => mem_powersetM.mpr (sepM_sub _)
  let Φ := mkFuncM (j₂ C₁) hrealOf_def
  have hΦ_fn : IsFuncM Φ (j₂ C₁) (powersetM (omegaM M₂)) := isFuncM_mkFuncM hrealOf_def hrealOf_ran
  have hΦ_inj : IsInjM Φ (j₂ C₁) (powersetM (omegaM M₂)) := by
    refine ⟨hΦ_fn, fun β₁' h1 β₂' h2 heq => ?_⟩
    by_contra hne'
    rw [appM_mkFuncM hrealOf_def hrealOf_ran h1, appM_mkFuncM hrealOf_def hrealOf_ran h2] at heq
    rcases (mem_embedG_iff ℙκ hG β₁' C₁).mp h1 with ⟨β₁, hβ₁C, rfl⟩
    rcases (mem_embedG_iff ℙκ hG β₂' C₁).mp h2 with ⟨β₂, hβ₂C, rfl⟩
    have hne : β₁ ≠ β₂ := fun h => hne' (congrArg j₂ h)
    have hβ₁κ : β₁ ∈ₘ κ₁ := ((mem_sepM _).mp hβ₁C).1
    have hβ₂κ : β₂ ∈ₘ κ₁ := ((mem_sepM _).mp hβ₂C).1
    have he0₁ : (iterEseq Qκ ⬝ₘ β₁) = emptyM M₁ := ((mem_sepM _).mp hβ₁C).2
    have he0₂ : (iterEseq Qκ ⬝ₘ β₂) = emptyM M₁ := ((mem_sepM _).mp hβ₂C).2
    -- Show `D := { w ∈ ℙκ.P : ∃ n ∈ ω, ∃ s₁ s₂, opairM β₁ s₁ ∈ w ∧ opairM β₂ s₂ ∈ w ∧ opairM n 1 ∈ s₁ ∧ opairM n 0 ∈ s₂ }` is dense!
    have hD_def : Def1 M₁ (fun w => ∃ n : M₁, n ∈ₘ omegaM M₁ ∧
        ∃ s₁ s₂ : M₁, opairM β₁ s₁ ∈ₘ w ∧ opairM β₂ s₂ ∈ₘ w ∧
          opairM n (natToM M₁ 1) ∈ₘ s₁ ∧ opairM n (emptyM M₁) ∈ₘ s₂) := by
      have hmopL : ∀ c : M₁, Definable M₁ (fun zs : Fin 2 → M₁ => opairM c (zs 0) ∈ₘ zs 1) := fun c =>
        (Definable.ex (((DefFn2.fix_left defFn2_opairM c).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (Definable.mem 2 1))).iff_of_equiv fun zs =>
          ⟨fun ⟨a, ha, hm⟩ => by have ha' : opairM c (zs 0) = a := ha; rw [ha']; exact hm,
           fun hm => ⟨_, rfl, hm⟩⟩
      have hmopR : ∀ c : M₁, Definable M₁ (fun zs : Fin 2 → M₁ => opairM (zs 0) c ∈ₘ zs 1) := fun c =>
        (Definable.ex (((DefFn2.fix_right defFn2_opairM c).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (Definable.mem 2 1))).iff_of_equiv fun zs =>
          ⟨fun ⟨a, ha, hm⟩ => by have ha' : opairM (zs 0) c = a := ha; rw [ha']; exact hm,
           fun hm => ⟨_, rfl, hm⟩⟩
      exact Definable.ex (((Def1.mem_const (omegaM M₁)).reindex (fun _ : Fin 1 => 1)).and
        (Definable.ex (Definable.ex
          (((hmopL β₁).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0)).and
            (((hmopL β₂).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0)).and
              (((hmopR (natToM M₁ 1)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
                ((hmopR (emptyM M₁)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3))))))))
    let D := sepM ℙκ.P hD_def
    have hD_dense : IsDenseM ℙκ D := ⟨sepM_sub hD_def, fun u hu => by
      classical
      have hupf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) u).mp hu).1
      have hucoords := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) u).mp hu).2
      let s₁ : M₁ := if β₁ ∈ₘ domM u then (u ⬝ₘ β₁) else emptyM M₁
      let s₂ : M₁ := if β₂ ∈ₘ domM u then (u ⬝ₘ β₂) else emptyM M₁
      have hs₁_c : s₁ ∈ₘ cohenCondsM M₁ := by
        dsimp only [s₁]; split_ifs with h
        · exact (hucoords β₁ h).1 he0₁
        · exact emptyM_mem_cohenCondsM
      have hs₂_c : s₂ ∈ₘ cohenCondsM M₁ := by
        dsimp only [s₂]; split_ifs with h
        · exact (hucoords β₂ h).1 he0₂
        · exact emptyM_mem_cohenCondsM
      obtain ⟨n₁, hn₁ω, hs₁_fn⟩ := mem_cohenCondsM.mp hs₁_c
      obtain ⟨n₂, hn₂ω, hs₂_fn⟩ := mem_cohenCondsM.mp hs₂_c
      -- Let `n := n₁ ∪ₘ n₂ = max(n₁, n₂) ∈ ω`: extend `s₁` to `succOrdM n` with `1` at `n`, and `s₂` with `0` at `n`!
      set n := n₁ ∪ₘ n₂
      have hnω : n ∈ₘ omegaM M₁ := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hn₁ω) (isOrdinalM_mem omegaM_isOrdinal hn₂ω) with h | h | h
        · have he : n = n₂ := extM fun z => by rw [mem_unionM]; exact ⟨fun hor => hor.elim (fun hz => (isOrdinalM_mem omegaM_isOrdinal hn₂ω).1 _ h _ hz) id, Or.inr⟩
          rwa [he]
        · have he : n = n₂ := extM fun z => by rw [mem_unionM, h]; exact ⟨fun hor => hor.elim id id, Or.inl⟩
          rwa [he]
        · have he : n = n₁ := extM fun z => by rw [mem_unionM]; exact ⟨fun hor => hor.elim id (fun hz => (isOrdinalM_mem omegaM_isOrdinal hn₁ω).1 _ h _ hz), Or.inl⟩
          rwa [he]
      have hsnω : succOrdM n ∈ₘ omegaM M₁ := mem_omegaM_succ hnω
      have h1_in_2 : natToM M₁ 1 ∈ₘ natToM M₁ 2 := mem_succOrdM.mpr (Or.inl rfl)
      have h0_in_2 : emptyM M₁ ∈ₘ natToM M₁ 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
      have hn_not_n1 : ¬ (n ∈ₘ n₁) := fun h => mem_irreflM n (mem_unionM.mpr (Or.inl h))
      let f₁ : M₁ → M₁ := fun i => if i ∈ₘ n₁ then (s₁ ⬝ₘ i) else if i = n then natToM M₁ 1 else emptyM M₁
      have hf₁_def : DefFn1 M₁ f₁ :=
        (((Def2.of_def1_left (Def1.mem_const n₁)).and (DefFn2.fix_left defFn2_appM s₁)).or
          ((((Def2.of_def1_left ((Def1.mem_const n₁).not.and (Def1.eq_const n))).and (DefFn1.const (natToM M₁ 1))).or
            ((Def2.of_def1_left ((Def1.mem_const n₁).not.and (Def1.eq_const n).not)).and (DefFn1.const (emptyM M₁)))))).iff_of_equiv fun i y => by
          dsimp only [f₁]
          by_cases h1 : i ∈ₘ n₁
          · rw [ite_eq_left_iff.mpr fun h => (h h1).elim]
            exact ⟨fun hor => hor.elim (fun a => a.2) (fun b => b.elim (fun c => (c.1.1 h1).elim) (fun c => (c.1.1 h1).elim)),
                   fun hy => Or.inl ⟨h1, hy⟩⟩
          · rw [ite_eq_right_iff.mpr fun h => (h1 h).elim]
            by_cases h2 : i = n
            · rw [ite_eq_left_iff.mpr fun h => (h h2).elim]
              exact ⟨fun hor => hor.elim (fun a => (h1 a.1).elim) (fun b => b.elim (fun c => c.2) (fun c => (c.1.2 h2).elim)),
                     fun hy => Or.inr (Or.inl ⟨⟨h1, h2⟩, hy⟩)⟩
            · rw [ite_eq_right_iff.mpr fun h => (h2 h).elim]
              exact ⟨fun hor => hor.elim (fun a => (h1 a.1).elim) (fun b => b.elim (fun c => (h2 c.1.2).elim) (fun c => c.2)),
                     fun hy => Or.inr (Or.inr ⟨⟨h1, h2⟩, hy⟩)⟩
      have hf₁_ran : ∀ i : M₁, i ∈ₘ succOrdM n → f₁ i ∈ₘ natToM M₁ 2 := fun i _ => by
        dsimp only [f₁]; split_ifs with h1 _
        · exact appM_mem hs₁_fn h1
        · exact h1_in_2
        · exact h0_in_2
      let s₁' := mkFuncM (succOrdM n) hf₁_def
      have hs₁'_fn : IsFuncM s₁' (succOrdM n) (natToM M₁ 2) := isFuncM_mkFuncM hf₁_def hf₁_ran
      have hs₁'_c : s₁' ∈ₘ cohenCondsM M₁ := mem_cohenCondsM.mpr ⟨succOrdM n, hsnω, hs₁'_fn⟩
      have hs₁_sub : s₁ ⊆ₘ s₁' := fun r hr => by
        rcases mem_prodM.mp (hs₁_fn.1 r hr) with ⟨i, hi, v, _, rfl⟩
        have hveq : v = (s₁ ⬝ₘ i) := (appM_eq_of_mem hs₁_fn hr).symm
        have hisn : i ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inl hi)))
        have h1 : (s₁' ⬝ₘ i) = (s₁ ⬝ₘ i) := by
          rw [appM_mkFuncM hf₁_def hf₁_ran hisn]; dsimp only [f₁]; exact ite_eq_left_iff.mpr fun h => (h hi).elim
        rw [hveq, ← h1]; exact opairM_appM_mem hs₁'_fn hisn
      have hn1_in : opairM n (natToM M₁ 1) ∈ₘ s₁' := by
        have hnsn : n ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inl rfl)
        have h1 : (s₁' ⬝ₘ n) = natToM M₁ 1 := by
          rw [appM_mkFuncM hf₁_def hf₁_ran hnsn]; dsimp only [f₁]
          rw [ite_eq_right_iff.mpr fun h => (hn_not_n1 h).elim, ite_eq_left_iff.mpr fun h => (h rfl).elim]
        rw [← h1]; exact opairM_appM_mem hs₁'_fn hnsn
      have hn_not_n2 : ¬ (n ∈ₘ n₂) := fun h => mem_irreflM n (mem_unionM.mpr (Or.inr h))
      let f₂ : M₁ → M₁ := fun i => if i ∈ₘ n₂ then (s₂ ⬝ₘ i) else emptyM M₁
      have hf₂_def : DefFn1 M₁ f₂ :=
        (((Def2.of_def1_left (Def1.mem_const n₂)).and (DefFn2.fix_left defFn2_appM s₂)).or
          ((Def2.of_def1_left (Def1.mem_const n₂).not).and (DefFn1.const (emptyM M₁)))).iff_of_equiv fun i y => by
          dsimp only [f₂]
          by_cases h1 : i ∈ₘ n₂
          · rw [ite_eq_left_iff.mpr fun h => (h h1).elim]
            exact ⟨fun hor => hor.elim (fun a => a.2) (fun b => (b.1 h1).elim), fun hy => Or.inl ⟨h1, hy⟩⟩
          · rw [ite_eq_right_iff.mpr fun h => (h1 h).elim]
            exact ⟨fun hor => hor.elim (fun a => (h1 a.1).elim) (fun b => b.2), fun hy => Or.inr ⟨h1, hy⟩⟩
      have hf₂_ran : ∀ i : M₁, i ∈ₘ succOrdM n → f₂ i ∈ₘ natToM M₁ 2 := fun i _ => by
        dsimp only [f₂]; split_ifs with h1
        · exact appM_mem hs₂_fn h1
        · exact h0_in_2
      let s₂' := mkFuncM (succOrdM n) hf₂_def
      have hs₂'_fn : IsFuncM s₂' (succOrdM n) (natToM M₁ 2) := isFuncM_mkFuncM hf₂_def hf₂_ran
      have hs₂'_c : s₂' ∈ₘ cohenCondsM M₁ := mem_cohenCondsM.mpr ⟨succOrdM n, hsnω, hs₂'_fn⟩
      have hs₂_sub : s₂ ⊆ₘ s₂' := fun r hr => by
        rcases mem_prodM.mp (hs₂_fn.1 r hr) with ⟨i, hi, v, _, rfl⟩
        have hveq : v = (s₂ ⬝ₘ i) := (appM_eq_of_mem hs₂_fn hr).symm
        have hisn : i ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inr hi)))
        have h1 : (s₂' ⬝ₘ i) = (s₂ ⬝ₘ i) := by
          rw [appM_mkFuncM hf₂_def hf₂_ran hisn]; dsimp only [f₂]; exact ite_eq_left_iff.mpr fun h => (h hi).elim
        rw [hveq, ← h1]; exact opairM_appM_mem hs₂'_fn hisn
      have hn0_in : opairM n (emptyM M₁) ∈ₘ s₂' := by
        have hnsn : n ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inl rfl)
        have h1 : (s₂' ⬝ₘ n) = emptyM M₁ := by
          rw [appM_mkFuncM hf₂_def hf₂_ran hnsn]; dsimp only [f₂]
          exact ite_eq_right_iff.mpr fun h => (hn_not_n2 h).elim
        rw [← h1]; exact opairM_appM_mem hs₂'_fn hnsn
      -- Extend `u` first at `β₁` to `s₁'`, then at `β₂` to `s₂'`!
      obtain ⟨w₁, hw₁P, hw₁u, hβ₁_w₁, hw₁_β₁, hw₁_other⟩ :=
        iter_extend_cohen_coord hQκ.1 hβ₁κ he0₁ hu hs₁'_c fun h => by
          have he : s₁ = (u ⬝ₘ β₁) := ite_eq_left_iff.mpr fun hc => (hc h).elim
          rwa [← he]
      obtain ⟨w₂, hw₂P, hw₂w₁, hβ₂_w₂, hw₂_β₂, hw₂_other⟩ :=
        iter_extend_cohen_coord hQκ.1 hβ₂κ he0₂ hw₁P hs₂'_c fun h => by
          have ⟨hβ₂u, hveq⟩ := hw₁_other β₂ h hne.symm
          have he : s₂ = (u ⬝ₘ β₂) := ite_eq_left_iff.mpr fun hc => (hc hβ₂u).elim
          rw [hveq, ← he]; exact hs₂_sub
      have hw₂pf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) w₂).mp hw₂P).1
      have hβ₁_w₂ : β₁ ∈ₘ domM w₂ := hw₂w₁.1 β₁ hβ₁_w₁
      have hw₂_β₁ : (w₂ ⬝ₘ β₁) = s₁' := (hw₂_other β₁ hβ₁_w₂ hne).2.trans hw₁_β₁
      refine ⟨w₂, (mem_sepM hD_def).mpr ⟨hw₂P, n, hnω, s₁', s₂', ?_, ?_, hn1_in, hn0_in⟩,
        (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hw₂P, hu, pleIter_trans hw₂w₁ hw₁u⟩⟩
      · rw [← hw₂_β₁]; exact opairM_appM_mem (isFuncM_of_finPartFunsM hw₂pf) hβ₁_w₂
      · rw [← hw₂_β₂]; exact opairM_appM_mem (isFuncM_of_finPartFunsM hw₂pf) hβ₂_w₂⟩
    -- Meet `D` with `G`: obtain `w ∈ G ∩ D`, hence `j₂ n ∈ realOf (j₂ β₁)` yet `j₂ n ∉ realOf (j₂ β₂)`!
    obtain ⟨w, hwG, hwD⟩ := hG.generic D hD_dense
    obtain ⟨n, hnω, s₁, s₂, hβ₁w, hβ₂w, hn1, hn0⟩ := ((mem_sepM hD_def).mp hwD).2
    have hn_in_1 : j₂ n ∈ₘ realOf (j₂ β₁) := by
      refine (mem_sepM _).mpr ⟨by rw [← embedG_omegaM ℙκ hG]; exact (embedG_mem_iff ℙκ hG).mpr hnω,
        j₂ w, (mem_Gdot_iff ℙκ hG _).mpr ⟨w, hwG, rfl⟩, j₂ s₁, ?_, ?_⟩
      · rw [← embedG_opairM ℙκ hG]; exact (embedG_mem_iff ℙκ hG).mpr hβ₁w
      · rw [← embedG_natToM_gen ℙκ hG 1, ← embedG_opairM ℙκ hG]; exact (embedG_mem_iff ℙκ hG).mpr hn1
    have hn_in_2 : j₂ n ∈ₘ realOf (j₂ β₂) := heq ▸ hn_in_1
    obtain ⟨p', hp'G, s', hβ₂p', hn1'⟩ := ((mem_sepM _).mp hn_in_2).2
    rcases (mem_Gdot_iff ℙκ hG p').mp hp'G with ⟨p, hpG, rfl⟩
    have hppf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) p).mp (hG.sub_P p hpG)).1
    rcases (mem_embedG_iff ℙκ hG _ _).mp hβ₂p' with ⟨r, hrp, hreq⟩
    rcases (mem_finPartFunsM.mp hppf).2.2.1 r hrp with ⟨a, s, rfl⟩
    rw [embedG_opairM ℙκ hG] at hreq
    rcases opairM_inj hreq with ⟨ha, hs'⟩
    have haβ₂ : a = β₂ := ((embedG_inj ℙκ hG).mp ha).symm
    rw [haβ₂] at hrp
    have hn1_s : opairM n (natToM M₁ 1) ∈ₘ s := by
      dsimp only [j₂] at hs' hn1'
      rw [hs', ← embedG_natToM_gen ℙκ hG 1, ← embedG_opairM ℙκ hG] at hn1'
      exact (embedG_mem_iff ℙκ hG).mp hn1'
    -- Take `u ∈ G` extending both `w` and `p`! Then `u(β₂) ∈ cohenCondsM M₁` contains both `(n, 0)` and `(n, 1)`!
    obtain ⟨u, huG, huw, hup⟩ := hG.compat hwG hpG
    have huP : u ∈ₘ (iterPseq Qκ ⬝ₘ κ₁) := hG.sub_P u huG
    have hwpf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) w).mp (hG.sub_P w hwG)).1
    have hple_uw := ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp huw).2.2
    have hple_up := ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hup).2.2
    have hβ₂_w : β₂ ∈ₘ domM w := mem_domM.mpr ⟨s₂, hβ₂w⟩
    have hβ₂_p : β₂ ∈ₘ domM p := mem_domM.mpr ⟨s, hrp⟩
    have hβ₂_u : β₂ ∈ₘ domM u := hple_uw.1 β₂ hβ₂_w
    have huβ₂_c : (u ⬝ₘ β₂) ∈ₘ cohenCondsM M₁ :=
      (((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) u).mp huP).2 β₂ hβ₂_u).1 he0₂
    obtain ⟨nu, _, huβ₂_fn⟩ := mem_cohenCondsM.mp huβ₂_c
    have h0_in : opairM n (emptyM M₁) ∈ₘ (u ⬝ₘ β₂) :=
      hple_uw.2 β₂ hβ₂_w _ (by rwa [appM_eq_of_mem (isFuncM_of_finPartFunsM hwpf) hβ₂w])
    have h1_in : opairM n (natToM M₁ 1) ∈ₘ (u ⬝ₘ β₂) :=
      hple_up.2 β₂ hβ₂_p _ (by rwa [appM_eq_of_mem (isFuncM_of_finPartFunsM hppf) hrp])
    have h01 : emptyM M₁ = natToM M₁ 1 :=
      (appM_eq_of_mem huβ₂_fn h0_in).symm.trans (appM_eq_of_mem huβ₂_fn h1_in)
    exact notMem_emptyM (emptyM M₁) (by have h : emptyM M₁ ∈ₘ natToM M₁ 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [← h01] at h)
  exact cardLeM_trans (cardLeM_of_cardEqM hC₂_eq) ⟨Φ, hΦ_inj⟩

include hκ hωκ hU in
/-- **Step 2B (Refutation of `E474OnM κ₂`)**: every 3-coloring `c : [κ₂]² → 3` in
`M₂ = ForcingExt ℙκ hG` admits an uncountable `A ⊆ κ₂` realizing at most 2 colors! -/
theorem forcingExt_not_E474OnM
    {Qκ : ForcingExt (prelimPoset hκ_inacc) hH}
    (hQκ : IsCleanShelahIterM (embedG (prelimPoset hκ_inacc) hH κ) Qκ)
    (hQκ_ge : ∀ r : M, r ∈ H → plePrelim (opairM (embedG (prelimPoset hκ_inacc) hH κ) Qκ) (embedG (prelimPoset hκ_inacc) hH r))
    (hcc : IsKappaCCM (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) (succCardM (omegaM (ForcingExt (prelimPoset hκ_inacc) hH))))
    (hPtop_iff : ∀ u : ForcingExt (prelimPoset hκ_inacc) hH,
      u ∈ₘ (iterPseq Qκ ⬝ₘ embedG (prelimPoset hκ_inacc) hH κ) ↔
        ∃ r : M, r ∈ H ∧ u ∈ₘ embedG (prelimPoset hκ_inacc) hH (iterPseq (sndM r) ⬝ₘ fstM r))
    {G : Set (ForcingExt (prelimPoset hκ_inacc) hH)}
    (hG : IsGenericFilter (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) G) :
    let : ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG ⊨ ZFC := forcingExt_models_ZFC _ hG
    ¬ E474OnM (embedG (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG (embedG (prelimPoset hκ_inacc) hH κ)) := by
  let : ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG ⊨ ZFC := forcingExt_models_ZFC _ hG
  let M₁ := ForcingExt (prelimPoset hκ_inacc) hH
  let κ₁ : M₁ := embedG (prelimPoset hκ_inacc) hH κ
  let Pκ : M₁ := iterPseq Qκ ⬝ₘ κ₁
  let ℙκ : ForcingPoset M₁ := mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))
  let M₂ := ForcingExt ℙκ hG
  let j₂ : M₁ → M₂ := embedG ℙκ hG
  let κ₂ : M₂ := j₂ κ₁
  let ω₁_M₁ : M₁ := succCardM (omegaM M₁)
  let G_M₂ : M₂ := mkExt ℙκ hG ⟨Gdot ℙκ, isPName_Gdot ℙκ⟩
  dsimp only
  rintro ⟨c, hc_fn, hc_hit⟩
  -- 1. Pick a `ℙκ`-name `τc` for `c` and `p₀ ∈ G` forcing `is3ColorF ![checkM ℙκ κ₁, τc]`!
  obtain ⟨τc, hτc_eq⟩ := Quotient.exists_rep c
  let tupC : Fin 2 → PName ℙκ := ![⟨checkM ℙκ κ₁, isPName_checkM ℙκ κ₁⟩, τc]
  have hvecC : (fun i : Fin 2 => mkExt ℙκ hG (tupC i)) = ![κ₂, c] := by
    funext i; refine Fin.cases rfl (Fin.cases hτc_eq (fun k => k.elim0)) i
  have hrealC : is3ColorF.Realize Empty.elim ![κ₂, c] := (realize_is3ColorF κ₂ c).mpr hc_fn
  obtain ⟨p₀, hp₀G, hp₀F⟩ := (truth_lemma ℙκ hG is3ColorF tupC).mp (hvecC.symm ▸ hrealC)
  have hp₀P : p₀ ∈ₘ Pκ := hG.sub_P p₀ hp₀G
  -- 2. Define the coloring specification `E_M₁` on `(Pκ, κ₁)` in `M₁`:
  -- `((γ₁, γ₂), (k, q)) ∈ E_M₁` iff `(ple ℙκ q p₀ ∧ Forces ℙκ q colorValF ![τc, checkM γ₁, checkM γ₂, checkM k]) ∨ (¬ compat ℙκ q p₀ ∧ k = 0)`!
  have hF_cval : Definable M₁ (fun xs : Fin 4 → M₁ =>
      Forces ℙκ (xs 0) colorValF ![τc.1, checkM ℙκ (xs 1), checkM ℙκ (xs 2), checkM ℙκ (xs 3)]) := by
    let F : (Fin 5 → M₁) → Prop := fun zs => Forces ℙκ (zs 0) colorValF (fun i : Fin 4 => zs i.succ)
    have hF_def : Definable M₁ F := definable_forces ℙκ colorValF
    let idx : Fin 5 → Fin 8 := ![0, 4, 5, 6, 7]
    have h8 : Definable M₁ (fun ys : Fin 8 → M₁ =>
        ys 4 = τc.1 ∧ checkM ℙκ (ys 1) = ys 5 ∧ checkM ℙκ (ys 2) = ys 6 ∧ checkM ℙκ (ys 3) = ys 7 ∧
        F (fun i : Fin 5 => ys (idx i))) :=
      ((Def1.eq_const τc.1).reindex (fun _ : Fin 1 => 4)).and
        (((defFn1_checkM ℙκ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 5)).and
          (((defFn1_checkM ℙκ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6)).and
            (((defFn1_checkM ℙκ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7)).and
              (hF_def.reindex idx))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv fun xs =>
      ⟨fun ⟨e, c1, c2, c3, h1, h2, h3, h4, h5⟩ => by
         have h1' : e = τc.1 := h1; have h2' : checkM ℙκ (xs 1) = c1 := h2
         have h3' : checkM ℙκ (xs 2) = c2 := h3; have h4' : checkM ℙκ (xs 3) = c3 := h4
         have hvec : (fun i : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs e) c1) c2) c3 : Fin 8 → M₁) (idx i.succ)) =
             ![τc.1, checkM ℙκ (xs 1), checkM ℙκ (xs 2), checkM ℙκ (xs 3)] := by
           funext i; refine Fin.cases h1' (Fin.cases h2'.symm (Fin.cases h3'.symm (Fin.cases h4'.symm (fun k => k.elim0)))) i
         have h5' : Forces ℙκ (xs 0) colorValF (fun i : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs e) c1) c2) c3 : Fin 8 → M₁) (idx i.succ)) := h5
         rwa [hvec] at h5',
       fun hF => ⟨τc.1, checkM ℙκ (xs 1), checkM ℙκ (xs 2), checkM ℙκ (xs 3), rfl, rfl, rfl, rfl, by
         have hvec : (fun i : Fin 4 => (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs τc.1) (checkM ℙκ (xs 1))) (checkM ℙκ (xs 2))) (checkM ℙκ (xs 3)) : Fin 8 → M₁) (idx i.succ)) =
             ![τc.1, checkM ℙκ (xs 1), checkM ℙκ (xs 2), checkM ℙκ (xs 3)] := by
           funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
         change Forces ℙκ (xs 0) colorValF _; rwa [hvec]⟩⟩
  have hE_pred : Def1 M₁ (fun z =>
      let γ₁ := fstM (fstM z); let γ₂ := sndM (fstM z); let k := fstM (sndM z); let q := sndM (sndM z)
      (ple ℙκ q p₀ ∧ Forces ℙκ q colorValF ![τc.1, checkM ℙκ γ₁, checkM ℙκ γ₂, checkM ℙκ k]) ∨
      (¬ compat ℙκ q p₀ ∧ k = emptyM M₁)) := by
    have h5 : Definable M₁ (fun ys : Fin 5 → M₁ =>
        fstM (fstM (ys 0)) = ys 1 ∧ sndM (fstM (ys 0)) = ys 2 ∧ fstM (sndM (ys 0)) = ys 3 ∧ sndM (sndM (ys 0)) = ys 4 ∧
        ((ple ℙκ (ys 4) p₀ ∧ Forces ℙκ (ys 4) colorValF ![τc.1, checkM ℙκ (ys 1), checkM ℙκ (ys 2), checkM ℙκ (ys 3)]) ∨
         (¬ compat ℙκ (ys 4) p₀ ∧ ys 3 = emptyM M₁))) :=
      ((DefFn1.comp defFn1_fstM defFn1_fstM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1)).and
        (((DefFn1.comp defFn1_fstM defFn1_sndM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (((DefFn1.comp defFn1_sndM defFn1_fstM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3)).and
            (((DefFn1.comp defFn1_sndM defFn1_sndM).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4)).and
              ((((Def1.of_def2_right p₀ (def2_ple ℙκ)).reindex (fun _ : Fin 1 => 4)).and
                (hF_cval.reindex (fun i : Fin 4 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3))).or
               (((Def1.of_def2_right p₀ (def2_compat ℙκ)).not.reindex (fun _ : Fin 1 => 4)).and
                ((Def1.eq_const (emptyM M₁)).reindex (fun _ : Fin 1 => 3)))))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h5)))).iff_of_equiv fun xs =>
      ⟨fun ⟨γ₁, γ₂, k, q, h1, h2, h3, h4, hbody⟩ => by
         have h1' : fstM (fstM (xs 0)) = γ₁ := h1; have h2' : sndM (fstM (xs 0)) = γ₂ := h2
         have h3' : fstM (sndM (xs 0)) = k := h3; have h4' : sndM (sndM (xs 0)) = q := h4
         dsimp only; rw [h1', h2', h3', h4']; exact hbody,
       fun h => ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩⟩
  let E_M₁ : M₁ := sepM (prodM (prodM κ₁ κ₁) (prodM (natToM M₁ 3) Pκ)) hE_pred
  have hmem_E : ∀ γ₁ γ₂ k q : M₁, opairM (opairM γ₁ γ₂) (opairM k q) ∈ₘ E_M₁ ↔
      γ₁ ∈ₘ κ₁ ∧ γ₂ ∈ₘ κ₁ ∧ k ∈ₘ natToM M₁ 3 ∧ q ∈ₘ Pκ ∧
      ((ple ℙκ q p₀ ∧ Forces ℙκ q colorValF ![τc.1, checkM ℙκ γ₁, checkM ℙκ γ₂, checkM ℙκ k]) ∨
       (¬ compat ℙκ q p₀ ∧ k = emptyM M₁)) := fun γ₁ γ₂ k q => by
    dsimp only [E_M₁]; rw [mem_sepM hE_pred, opairM_mem_prodM, opairM_mem_prodM, opairM_mem_prodM]
    simp only [fstM_opairM, sndM_opairM, and_assoc]
  have hE_spec : IsColorSpecM Pκ κ₁ E_M₁ := by
    refine ⟨sepM_sub hE_pred, fun γ₁ γ₂ k p q hm hq hple => ?_, fun γ₁ γ₂ k₁ k₂ p h1 h2 => ?_, fun γ₁ γ₂ p h1 h2 hp => ?_⟩
    · rcases (hmem_E γ₁ γ₂ k p).mp hm with ⟨h1, h2, hk, hpP, hcase⟩
      have hqp : ple ℙκ q p := (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hq, hpP, hple⟩
      refine (hmem_E γ₁ γ₂ k q).mpr ⟨h1, h2, hk, hq, ?_⟩
      rcases hcase with ⟨hpp₀, hF⟩ | ⟨hnc, hk0⟩
      · exact Or.inl ⟨ℙκ.trans _ _ _ hqp hpp₀, forces_le ℙκ hqp hF⟩
      · exact Or.inr ⟨fun ⟨w, hwP, hwq, hwp₀⟩ => hnc ⟨w, hwP, ℙκ.trans _ _ _ hwq hqp, hwp₀⟩, hk0⟩
    · rcases (hmem_E γ₁ γ₂ k₁ p).mp h1 with ⟨_, _, _, hpP, hc1⟩
      rcases (hmem_E γ₁ γ₂ k₂ p).mp h2 with ⟨_, _, _, _, hc2⟩
      rcases hc1 with ⟨hpp₀, hF1⟩ | ⟨hnc, hk1⟩ <;> rcases hc2 with ⟨hpp₀', hF2⟩ | ⟨hnc', hk2⟩
      · obtain ⟨G', hpG', hG'⟩ := exists_generic_filter ℙκ hpP
        let : ForcingExt ℙκ hG' ⊨ ZFC := forcingExt_models_ZFC ℙκ hG'
        have hp₀G' : p₀ ∈ G' := hG'.upward hpG' hp₀P hpp₀
        have hc'_fn : IsFuncM (mkExt ℙκ hG' τc) (pairs2M (embedG ℙκ hG' κ₁)) (threeM (ForcingExt ℙκ hG')) := by
          have hr := (truth_lemma ℙκ hG' is3ColorF tupC).mpr ⟨p₀, hp₀G', hp₀F⟩
          have hv : (fun i : Fin 2 => mkExt ℙκ hG' (tupC i)) = ![embedG ℙκ hG' κ₁, mkExt ℙκ hG' τc] := by
            funext i; refine Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)) i
          rw [hv, realize_is3ColorF] at hr; exact hr
        have hrel : ∀ k : M₁, Forces ℙκ p colorValF ![τc.1, checkM ℙκ γ₁, checkM ℙκ γ₂, checkM ℙκ k] →
            (embedG ℙκ hG' γ₁ = embedG ℙκ hG' γ₂ ∧ embedG ℙκ hG' k = emptyM (ForcingExt ℙκ hG')) ∨
            (embedG ℙκ hG' γ₁ ≠ embedG ℙκ hG' γ₂ ∧ opairM (pairM (embedG ℙκ hG' γ₁) (embedG ℙκ hG' γ₂)) (embedG ℙκ hG' k) ∈ₘ mkExt ℙκ hG' τc) :=
          fun k hFk => by
            let t : Fin 4 → PName ℙκ := ![τc, ⟨checkM ℙκ γ₁, isPName_checkM ℙκ γ₁⟩, ⟨checkM ℙκ γ₂, isPName_checkM ℙκ γ₂⟩, ⟨checkM ℙκ k, isPName_checkM ℙκ k⟩]
            have hval : (fun i : Fin 4 => (t i).1) = ![τc.1, checkM ℙκ γ₁, checkM ℙκ γ₂, checkM ℙκ k] := by
              funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
            have hvec : (fun i : Fin 4 => mkExt ℙκ hG' (t i)) = ![mkExt ℙκ hG' τc, embedG ℙκ hG' γ₁, embedG ℙκ hG' γ₂, embedG ℙκ hG' k] := by
              funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
            have hr := (truth_lemma ℙκ hG' colorValF t).mpr ⟨p, hpG', hval.symm ▸ hFk⟩
            rw [hvec, realize_colorValF] at hr; exact hr
        rcases hrel k₁ hF1 with ⟨heq1, hk1'⟩ | ⟨hne, hm1⟩ <;> rcases hrel k₂ hF2 with ⟨heq2, hk2'⟩ | ⟨hne', hm2⟩
        · exact (embedG_inj ℙκ hG').mp (hk1'.trans hk2'.symm)
        · exact (hne' heq1).elim
        · exact (hne heq2).elim
        · have heqk : embedG ℙκ hG' k₁ = embedG ℙκ hG' k₂ :=
            (appM_eq_of_mem hc'_fn hm1).symm.trans (appM_eq_of_mem hc'_fn hm2)
          exact (embedG_inj ℙκ hG').mp heqk
      · exact (hnc' ⟨p, hpP, ℙκ.refl p hpP, hpp₀⟩).elim
      · exact (hnc ⟨p, hpP, ℙκ.refl p hpP, hpp₀'⟩).elim
      · exact hk1.trans hk2.symm
    · by_cases hcomp : compat ℙκ p p₀
      · obtain ⟨v, hvP, hvp, hvp₀⟩ := hcomp
        obtain ⟨G', hvG', hG'⟩ := exists_generic_filter ℙκ hvP
        let : ForcingExt ℙκ hG' ⊨ ZFC := forcingExt_models_ZFC ℙκ hG'
        have hp₀G' : p₀ ∈ G' := hG'.upward hvG' hp₀P hvp₀
        have hc'_fn : IsFuncM (mkExt ℙκ hG' τc) (pairs2M (embedG ℙκ hG' κ₁)) (threeM (ForcingExt ℙκ hG')) := by
          have hr := (truth_lemma ℙκ hG' is3ColorF tupC).mpr ⟨p₀, hp₀G', hp₀F⟩
          have hv : (fun i : Fin 2 => mkExt ℙκ hG' (tupC i)) = ![embedG ℙκ hG' κ₁, mkExt ℙκ hG' τc] := by
            funext i; refine Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)) i
          rw [hv, realize_is3ColorF] at hr; exact hr
        have hex_k : ∃ k : M₁, k ∈ₘ natToM M₁ 3 ∧
            colorValF.Realize Empty.elim ![mkExt ℙκ hG' τc, embedG ℙκ hG' γ₁, embedG ℙκ hG' γ₂, embedG ℙκ hG' k] := by
          by_cases hγeq : γ₁ = γ₂
          · refine ⟨emptyM M₁, mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))), ?_⟩
            rw [realize_colorValF]; exact Or.inl ⟨congrArg (embedG ℙκ hG') hγeq, embedG_emptyM ℙκ hG'⟩
          · have hpair : pairM (embedG ℙκ hG' γ₁) (embedG ℙκ hG' γ₂) ∈ₘ pairs2M (embedG ℙκ hG' κ₁) :=
              mem_pairs2M.mpr ⟨_, (embedG_mem_iff ℙκ hG').mpr h1, _, (embedG_mem_iff ℙκ hG').mpr h2,
                fun h => hγeq ((embedG_inj ℙκ hG').mp h), rfl⟩
            have hval3 : (mkExt ℙκ hG' τc ⬝ₘ pairM (embedG ℙκ hG' γ₁) (embedG ℙκ hG' γ₂)) ∈ₘ threeM (ForcingExt ℙκ hG') :=
              appM_mem hc'_fn hpair
            have h3eq : threeM (ForcingExt ℙκ hG') = embedG ℙκ hG' (natToM M₁ 3) := (embedG_natToM_gen ℙκ hG' 3).symm
            rw [h3eq] at hval3
            rcases (mem_embedG_iff ℙκ hG' _ _).mp hval3 with ⟨k, hk3, hkeq⟩
            refine ⟨k, hk3, ?_⟩
            rw [realize_colorValF]
            refine Or.inr ⟨fun h => hγeq ((embedG_inj ℙκ hG').mp h), ?_⟩
            rw [← hkeq]; exact opairM_appM_mem hc'_fn hpair
        obtain ⟨k, hk3, hkreal⟩ := hex_k
        let t : Fin 4 → PName ℙκ := ![τc, ⟨checkM ℙκ γ₁, isPName_checkM ℙκ γ₁⟩, ⟨checkM ℙκ γ₂, isPName_checkM ℙκ γ₂⟩, ⟨checkM ℙκ k, isPName_checkM ℙκ k⟩]
        have hval : (fun i : Fin 4 => (t i).1) = ![τc.1, checkM ℙκ γ₁, checkM ℙκ γ₂, checkM ℙκ k] := by
          funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
        have hvec : (fun i : Fin 4 => mkExt ℙκ hG' (t i)) = ![mkExt ℙκ hG' τc, embedG ℙκ hG' γ₁, embedG ℙκ hG' γ₂, embedG ℙκ hG' k] := by
          funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
        obtain ⟨r, hrG', hrF⟩ := (truth_lemma ℙκ hG' colorValF t).mp (hvec.symm ▸ hkreal)
        rw [hval] at hrF
        obtain ⟨q, hqG', hqv, hqr⟩ := hG'.compat hvG' hrG'
        have hqP : q ∈ₘ Pκ := hG'.sub_P q hqG'
        have hqp : ple ℙκ q p := ℙκ.trans _ _ _ hqv hvp
        have hqp₀ : ple ℙκ q p₀ := ℙκ.trans _ _ _ hqv hvp₀
        exact ⟨q, k, hqP, ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hqp).2.2, hk3,
          (hmem_E γ₁ γ₂ k q).mpr ⟨h1, h2, hk3, hqP, Or.inl ⟨hqp₀, forces_le ℙκ hqr hrF⟩⟩⟩
      · have h0_3 : emptyM M₁ ∈ₘ natToM M₁ 3 :=
          mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))))
        exact ⟨p, emptyM M₁, hp, pleIter_refl p, h0_3,
          (hmem_E γ₁ γ₂ (emptyM M₁) p).mpr ⟨h1, h2, h0_3, hp, Or.inr ⟨hcomp, rfl⟩⟩⟩
  -- 3. Define `DenseKill ⊆ Pκ` in `M₁` and prove it is dense below `p₀` using `prelimExt_catches_colorSpec` + `ccc_exists_unb_stage`!
  let KillPred : M₁ → Prop := fun q =>
    ∃ δ : M₁, δ ∈ₘ κ₁ ∧ (iterEseq Qκ ⬝ₘ δ) = natToM M₁ 1 ∧
      (∀ α u : M₁, α ∈ₘ ω₁_M₁ → u ∈ₘ Pκ → pleIter u q →
        ∃ ξ : M₁, ξ ∈ₘ ω₁_M₁ ∧ α ∈ₘ ξ ∧
          ∃ w : M₁, w ∈ₘ Pκ ∧ pleIter w u ∧ ∃ s : M₁, opairM δ s ∈ₘ w ∧ ξ ∈ₘ s) ∧
      (∀ γ₁ γ₂ k r : M₁, opairM (opairM γ₁ γ₂) (opairM k r) ∈ₘ sbD (iterDseq Qκ ⬝ₘ δ) →
        ∀ u : M₁, u ∈ₘ Pκ → pleIter u r →
          ∃ w : M₁, w ∈ₘ Pκ ∧ pleIter w u ∧ opairM (opairM γ₁ γ₂) (opairM k w) ∈ₘ E_M₁)
  have hKill_def : Def1 M₁ KillPred := by
    -- 0=q, 1=δ, 2=data (where data = iterDseq Qκ ⬝ₘ δ)
    have hmop : Definable M₁ (fun zs : Fin 3 → M₁ => opairM (zs 0) (zs 1) ∈ₘ zs 2) :=
      (Definable.ex ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3)).and
        (Definable.mem 3 2))).iff_of_equiv fun zs =>
        ⟨fun ⟨a, ha, hm⟩ => by have ha' : opairM (zs 0) (zs 1) = a := ha; rw [ha']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
    have hmop2 : Definable M₁ (fun zs : Fin 5 → M₁ => opairM (opairM (zs 0) (zs 1)) (opairM (zs 2) (zs 3)) ∈ₘ zs 4) :=
      (Definable.ex (Definable.ex (Definable.ex
        ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 5)).and
          ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 6)).and
            ((defFn2_opairM.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 7)).and
              (Definable.mem 7 4))))))).iff_of_equiv fun zs =>
        ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => by
           have h1' : opairM (zs 0) (zs 1) = a := h1; have h2' : opairM (zs 2) (zs 3) = b := h2
           have h3' : opairM a b = c := h3; rw [h1', h2', h3']; exact h4,
         fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩
    -- Unboundedness part on (0=q, 1=δ, 2=D): 3=α, 4=u, 5=ξ, 6=w, 7=s
    have hUnb : Definable M₁ (fun ys : Fin 3 → M₁ =>
        ∀ α u : M₁, α ∈ₘ ω₁_M₁ → u ∈ₘ Pκ → pleIter u (ys 0) →
          ∃ ξ : M₁, ξ ∈ₘ ω₁_M₁ ∧ α ∈ₘ ξ ∧
            ∃ w : M₁, w ∈ₘ Pκ ∧ pleIter w u ∧ ∃ s : M₁, opairM (ys 1) s ∈ₘ w ∧ ξ ∈ₘ s) :=
      Definable.all (Definable.all
        (((Def1.mem_const ω₁_M₁).reindex (fun _ : Fin 1 => 3)).imp
          (((Def1.mem_const Pκ).reindex (fun _ : Fin 1 => 4)).imp
            ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 0)).imp
              (Definable.ex (((Def1.mem_const ω₁_M₁).reindex (fun _ : Fin 1 => 5)).and
                ((Definable.mem 3 5).and
                  (Definable.ex (((Def1.mem_const Pκ).reindex (fun _ : Fin 1 => 6)).and
                    ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 4)).and
                      (Definable.ex ((hmop.reindex (fun i : Fin 3 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 6)).and
                        (Definable.mem 5 7)))))))))))))
    -- Dense agreement part on (0=q, 1=δ, 2=D): 3=γ₁, 4=γ₂, 5=k, 6=r, 7=u, 8=w
    have hAgr : Definable M₁ (fun ys : Fin 3 → M₁ =>
        ∀ γ₁ γ₂ k r : M₁, opairM (opairM γ₁ γ₂) (opairM k r) ∈ₘ ys 2 →
          ∀ u : M₁, u ∈ₘ Pκ → pleIter u r →
            ∃ w : M₁, w ∈ₘ Pκ ∧ pleIter w u ∧ opairM (opairM γ₁ γ₂) (opairM k w) ∈ₘ E_M₁) :=
      Definable.all (Definable.all (Definable.all (Definable.all
        ((hmop2.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 2)).imp
          (Definable.all (((Def1.mem_const Pκ).reindex (fun _ : Fin 1 => 7)).imp
            ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 6)).imp
              (Definable.ex (((Def1.mem_const Pκ).reindex (fun _ : Fin 1 => 8)).and
                ((def2_pleIter.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 7)).and
                  ((Definable.ex ((Def1.eq_const E_M₁).reindex (fun _ : Fin 1 => 9) |>.and
                    (hmop2.reindex (fun i : Fin 5 => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 8 | ⟨4, _⟩ => 9)))).iff_of_equiv
                    fun zs => ⟨fun ⟨e, he, hm⟩ => by have he' : e = E_M₁ := he; rwa [he'] at hm, fun hm => ⟨E_M₁, rfl, hm⟩⟩)))))))))))
    have h3 : Definable M₁ (fun ys : Fin 3 → M₁ =>
        ys 1 ∈ₘ κ₁ ∧ (iterEseq Qκ ⬝ₘ ys 1) = natToM M₁ 1 ∧ sbD (iterDseq Qκ ⬝ₘ ys 1) = ys 2 ∧
        (∀ α u : M₁, α ∈ₘ ω₁_M₁ → u ∈ₘ Pκ → pleIter u (ys 0) →
          ∃ ξ : M₁, ξ ∈ₘ ω₁_M₁ ∧ α ∈ₘ ξ ∧
            ∃ w : M₁, w ∈ₘ Pκ ∧ pleIter w u ∧ ∃ s : M₁, opairM (ys 1) s ∈ₘ w ∧ ξ ∈ₘ s) ∧
        (∀ γ₁ γ₂ k r : M₁, opairM (opairM γ₁ γ₂) (opairM k r) ∈ₘ ys 2 →
          ∀ u : M₁, u ∈ₘ Pκ → pleIter u r →
            ∃ w : M₁, w ∈ₘ Pκ ∧ pleIter w u ∧ opairM (opairM γ₁ γ₂) (opairM k w) ∈ₘ E_M₁)) :=
      ((Def1.mem_const κ₁).reindex (fun _ : Fin 1 => 1)).and
        (((Def1.comp_fn (DefFn2.fix_left defFn2_appM (iterEseq Qκ)) (Def1.eq_const (natToM M₁ 1))).reindex (fun _ : Fin 1 => 1)).and
          (((DefFn1.comp (DefFn2.fix_left defFn2_appM (iterDseq Qκ)) defFn1_sbD).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2)).and
            (hUnb.and hAgr)))
    exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
      ⟨fun ⟨δ, D, h1, h2, hD, hu, ha⟩ => ⟨δ, h1, h2, hu, by have hD' : sbD (iterDseq Qκ ⬝ₘ δ) = D := hD; rwa [hD']⟩,
       fun ⟨δ, h1, h2, hu, ha⟩ => ⟨δ, sbD (iterDseq Qκ ⬝ₘ δ), h1, h2, rfl, hu, ha⟩⟩
  let DenseKill := sepM Pκ hKill_def
  have hDenseKill_below : IsDenseBelowM ℙκ DenseKill p₀ := by
    refine ⟨sepM_sub hKill_def, fun p₀' hp₀'P hp₀'_le => ?_⟩
    -- Catch `(E_M₁, p₀')` at a square-bracket stage `δ < κ₁`!
    obtain ⟨δ, data, hδκ, he1, hdata_eq, hr_ge, hD_agree⟩ :=
      prelimExt_catches_colorSpec hκ hωκ hU hH hQκ hQκ_ge hPtop_iff hE_spec hp₀'P
    have hSB := hQκ.1.2.2.2.2.1 δ hδκ he1
    rw [hdata_eq] at hSB
    -- Build `qSeq : ω₁_M₁ → Pκ` by `qSeq(ξ) := (sbR data ⬝ₘ ξ) ∪ₘ singM (opairM δ (singM ξ))`!
    let qFn : M₁ → M₁ := fun ξ => (sbR data ⬝ₘ ξ) ∪ₘ singM (opairM δ (singM ξ))
    have hqFn_def : DefFn1 M₁ qFn :=
      defFn1_comp_pair (DefFn2.fix_left defFn2_appM (sbR data))
        (DefFn1.comp (DefFn1.comp defFn1_singM (DefFn2.fix_left defFn2_opairM δ)) defFn1_singM)
        defFn2_unionM
    have hqFn_spec : ∀ ξ : M₁, ξ ∈ₘ ω₁_M₁ →
        qFn ξ ∈ₘ Pκ ∧ pleIter (qFn ξ) p₀' ∧ opairM δ (singM ξ) ∈ₘ qFn ξ := fun ξ hξ => by
      have hrξ_mem : (sbR data ⬝ₘ ξ) ∈ₘ (iterPseq Qκ ⬝ₘ δ) :=
        appM_mem hSB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hξ
      have hsing_sb : singM ξ ∈ₘ sbCondsM M₁ := mem_sbCondsM.mpr
        ⟨fun z hz => (mem_singM.mp hz) ▸ hξ, isFiniteM_singM ξ⟩
      obtain ⟨hu'_mem, hu'_ple, _, _⟩ := extend_top_sb hQκ.1 hδκ he1 hrξ_mem hsing_sb
        (fun ζ hζ => by rw [hdata_eq, mem_singM.mp hζ]; exact pleIter_refl _)
        (fun ζ₁ ζ₂ h1 h2 hlt => by rw [mem_singM.mp h1, mem_singM.mp h2] at hlt; exact (mem_irreflM ξ hlt).elim)
      have hsδ_le : succOrdM δ ⊆ₘ κ₁ := ord_succ_le_of_lt (isOrdinalM_mem hQκ.1.1 hδκ) hQκ.1.1 hδκ
      have hsδ : succOrdM δ ∈ₘ succOrdM κ₁ := by
        rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hQκ.1.1 hδκ)) hQκ.1.1).mp hsδ_le with hl | he
        · exact mem_succOrdM.mpr (Or.inr hl)
        · exact mem_succOrdM.mpr (Or.inl he)
      have hmem_Pκ : qFn ξ ∈ₘ Pκ :=
        iter_sub_mono hQκ.1 hsδ (mem_succOrdM.mpr (Or.inl rfl)) hsδ_le hu'_mem
      exact ⟨hmem_Pκ, pleIter_trans hu'_ple (hr_ge ξ hξ), mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))⟩
    let qSeq := mkFuncM ω₁_M₁ hqFn_def
    have hqSeq_fn : IsFuncM qSeq ω₁_M₁ ℙκ.P := isFuncM_mkFuncM hqFn_def fun ξ hξ => (hqFn_spec ξ hξ).1
    obtain ⟨ξs, hξs, hunb⟩ := ccc_exists_unb_stage ℙκ hcc hqSeq_fn
    have hqs_eq : (qSeq ⬝ₘ ξs) = qFn ξs := appM_mkFuncM hqFn_def (fun ξ hξ => (hqFn_spec ξ hξ).1) hξs
    refine ⟨qFn ξs, (mem_sepM hKill_def).mpr ⟨(hqFn_spec ξs hξs).1, δ, hδκ, he1, fun α u hα hu huq => ?_, by rw [hdata_eq]; exact hD_agree⟩,
      (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨(hqFn_spec ξs hξs).1, hp₀'P, (hqFn_spec ξs hξs).2.1⟩⟩
    have huq_ple : ple ℙκ u (qSeq ⬝ₘ ξs) := by
      rw [hqs_eq]; exact (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hu, (hqFn_spec ξs hξs).1, huq⟩
    obtain ⟨ξ, hξ, hαξ, w, hwP, hwu, hwq⟩ := hunb α u hα huq_ple
    rw [appM_mkFuncM hqFn_def (fun ξ hξ => (hqFn_spec ξ hξ).1) hξ] at hwq
    have hple_wu := ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hwu).2.2
    have hple_wq := ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hwq).2.2
    have hwpf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) w).mp hwP).1
    have hqpf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) (qFn ξ)).mp (hqFn_spec ξ hξ).1).1
    have hδ_in_q : δ ∈ₘ domM (qFn ξ) := mem_domM.mpr ⟨singM ξ, (hqFn_spec ξ hξ).2.2⟩
    have hδ_in_w : δ ∈ₘ domM w := hple_wq.1 δ hδ_in_q
    have hξ_in_wδ : ξ ∈ₘ (w ⬝ₘ δ) :=
      hple_wq.2 δ hδ_in_q ξ (by rw [appM_eq_of_mem (isFuncM_of_finPartFunsM hqpf) (hqFn_spec ξ hξ).2.2]; exact mem_singM.mpr rfl)
    exact ⟨ξ, hξ, hαξ, w, hwP, hple_wu, w ⬝ₘ δ, opairM_appM_mem (isFuncM_of_finPartFunsM hwpf) hδ_in_w, hξ_in_wδ⟩
  -- 4. Meet `DenseKill` with `G`: get `q_* ∈ G ∩ DenseKill` and unpack `δ`!
  obtain ⟨qs, hqsG, hqsK, _⟩ := hG.meets_denseBelow ℙκ hp₀G hDenseKill_below
  obtain ⟨δ, hδκ, he1, hUnb_qs, hAgr_δ⟩ := ((mem_sepM hKill_def).mp hqsK).2
  set data := iterDseq Qκ ⬝ₘ δ
  have hSB := hQκ.1.2.2.2.2.1 δ hδκ he1
  -- 5. In `M₂`, define `I := { ξ' ∈ j₂ ω₁_M₁ : ∃ p' ∈ G_M₂, ∃ s', opairM (j₂ δ) s' ∈ p' ∧ ξ' ∈ s' }`!
  have hI_def : Def1 M₂ (fun ξ' => ∃ p' : M₂, p' ∈ₘ G_M₂ ∧ ∃ s' : M₂, opairM (j₂ δ) s' ∈ₘ p' ∧ ξ' ∈ₘ s') := by
    have hmop : Definable M₂ (fun zs : Fin 2 → M₂ => opairM (j₂ δ) (zs 0) ∈ₘ zs 1) :=
      (Definable.ex (((DefFn2.fix_left defFn2_opairM (j₂ δ)).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
        (Definable.mem 2 1))).iff_of_equiv fun zs =>
        ⟨fun ⟨a, ha, hm⟩ => by have ha' : opairM (j₂ δ) (zs 0) = a := ha; rw [ha']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
    exact Definable.ex (((Def1.mem_const G_M₂).reindex (fun _ : Fin 1 => 1)).and
      (Definable.ex ((hmop.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1)).and
        (Definable.mem 0 2))))
  let I : M₂ := sepM (j₂ ω₁_M₁) hI_def
  -- Show `I` is unbounded in `j₂ ω₁_M₁`, hence uncountable in `M₂` (since `j₂ ω₁_M₁` is regular uncountable)!
  have hI_unb : ∀ α' : M₂, α' ∈ₘ j₂ ω₁_M₁ → ∃ ξ' : M₂, ξ' ∈ₘ I ∧ α' ∈ₘ ξ' := fun α' hα' => by
    rcases (mem_embedG_iff ℙκ hG α' ω₁_M₁).mp hα' with ⟨α, hα, rfl⟩
    have hDα_def : Def1 M₁ (fun w => ∃ ξ : M₁, ξ ∈ₘ ω₁_M₁ ∧ α ∈ₘ ξ ∧ ∃ s : M₁, opairM δ s ∈ₘ w ∧ ξ ∈ₘ s) := by
      have hmop : Definable M₁ (fun zs : Fin 2 → M₁ => opairM δ (zs 0) ∈ₘ zs 1) :=
        (Definable.ex (((DefFn2.fix_left defFn2_opairM δ).reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2)).and
          (Definable.mem 2 1))).iff_of_equiv fun zs =>
          ⟨fun ⟨a, ha, hm⟩ => by have ha' : opairM δ (zs 0) = a := ha; rw [ha']; exact hm, fun hm => ⟨_, rfl, hm⟩⟩
      exact Definable.ex (((Def1.mem_const ω₁_M₁).reindex (fun _ : Fin 1 => 1)).and
        (((Def1.const_mem α).reindex (fun _ : Fin 1 => 1)).and
          (Definable.ex ((hmop.reindex (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0)).and
            (Definable.mem 1 2)))))
    have hDα_below : IsDenseBelowM ℙκ (sepM Pκ hDα_def) qs :=
      ⟨sepM_sub hDα_def, fun u hu huq => by
        obtain ⟨ξ, hξ, hαξ, w, hwP, hwu, s, hδsw, hξs⟩ :=
          hUnb_qs α u hα hu ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp huq).2.2
        exact ⟨w, (mem_sepM hDα_def).mpr ⟨hwP, ξ, hξ, hαξ, s, hδsw, hξs⟩,
          (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hwP, hu, hwu⟩⟩⟩
    obtain ⟨w, hwG, hwD, _⟩ := hG.meets_denseBelow ℙκ hqsG hDα_below
    obtain ⟨ξ, hξ, hαξ, s, hδsw, hξs⟩ := ((mem_sepM hDα_def).mp hwD).2
    refine ⟨j₂ ξ, (mem_sepM hI_def).mpr ⟨(embedG_mem_iff ℙκ hG).mpr hξ,
      j₂ w, (mem_Gdot_iff ℙκ hG _).mpr ⟨w, hwG, rfl⟩, j₂ s, ?_, (embedG_mem_iff ℙκ hG).mpr hξs⟩,
      (embedG_mem_iff ℙκ hG).mpr hαξ⟩
    rw [← embedG_opairM ℙκ hG]; exact (embedG_mem_iff ℙκ hG).mpr hδsw
  have hω₁_M₂_reg : IsRegularCardM (j₂ ω₁_M₁) :=
    kappaCC_preserves_regular ℙκ hG hcc (succCardM_isRegular ⟨omegaM_isCardinal, subM_refl _⟩) (subM_refl _)
  have hI_unc : ¬ CardLeM I (omegaM M₂) := fun ⟨f, hf_fn, hf_inj⟩ => by
    classical
    -- Build a function `g : ω_{M₂} → j₂ ω₁_M₁` covering `I`, contradicting regularity of `j₂ ω₁_M₁`!
    let gFn : M₂ → M₂ := fun n => if h : ∃ x : M₂, x ∈ₘ I ∧ (f ⬝ₘ x) = n then Classical.choose h else emptyM M₂
    have hg_def : DefFn1 M₂ gFn := by
      have hc : Def1 M₂ (fun n => ∃ x : M₂, x ∈ₘ I ∧ (f ⬝ₘ x) = n) :=
        Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const I)).and (DefFn2.fix_left defFn2_appM f).swap)
      have hpos : Def2 M₂ (fun n y => y ∈ₘ I ∧ (f ⬝ₘ y) = n) :=
        (Def2.of_def1_right (Def1.mem_const I)).and (DefFn2.fix_left defFn2_appM f).swap
      exact (hpos.or ((Def2.of_def1_left hc.not).and (DefFn1.const (emptyM M₂)))).iff_of_equiv fun n y => by
        classical
        dsimp only [gFn]
        by_cases h : ∃ x : M₂, x ∈ₘ I ∧ (f ⬝ₘ x) = n
        · rw [dite_eq_left_of_eq_true (eq_true h)]
          constructor
          · rintro (⟨hyI, hfy⟩ | ⟨hn, _⟩)
            · exact hf_inj _ (Classical.choose_spec h).1 _ hyI ((Classical.choose_spec h).2.trans hfy.symm)
            · exact (hn h).elim
          · rintro rfl; exact Or.inl (Classical.choose_spec h)
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          exact ⟨fun hor => hor.elim (fun hxy => (h ⟨y, hxy⟩).elim) (fun hc' => hc'.2), fun he => Or.inr ⟨h, he⟩⟩
    have hω_lt_ω₁ : omegaM M₂ ∈ₘ j₂ ω₁_M₁ := by
      rw [← embedG_omegaM ℙκ hG]
      exact (embedG_mem_iff ℙκ hG).mpr (succCardM_spec omegaM_isCardinal).2.2.1
    have hg_ran : ∀ n : M₂, n ∈ₘ omegaM M₂ → gFn n ∈ₘ j₂ ω₁_M₁ := fun n _ => by
      classical
      dsimp only [gFn]; split_ifs with h
      · exact ((mem_sepM hI_def).mp (Classical.choose_spec h).1).1
      · exact hω₁_M₂_reg.1.1.1.1 _ hω_lt_ω₁ _ (natToM_mem_omegaM 0)
    obtain ⟨β, hβ, hβbd⟩ := hω₁_M₂_reg.2 (omegaM M₂) (mkFuncM (omegaM M₂) hg_def) hω_lt_ω₁ (isFuncM_mkFuncM hg_def hg_ran)
    obtain ⟨ξ', hξ'I, hβξ'⟩ := hI_unb β hβ
    have hn : (f ⬝ₘ ξ') ∈ₘ omegaM M₂ := appM_mem hf_fn hξ'I
    have hlt := hβbd (f ⬝ₘ ξ') hn
    rw [appM_mkFuncM hg_def hg_ran hn] at hlt
    have hg_eq : gFn (f ⬝ₘ ξ') = ξ' := by
      classical
      dsimp only [gFn]
      have hex : ∃ x : M₂, x ∈ₘ I ∧ (f ⬝ₘ x) = (f ⬝ₘ ξ') := ⟨ξ', hξ'I, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hf_inj _ (Classical.choose_spec hex).1 _ hξ'I (Classical.choose_spec hex).2
    rw [hg_eq] at hlt
    exact mem_asymmM hβξ' hlt
  -- 6. Let `θ := sbTheta data` (strictly increasing `ω₁_M₁ → δ ⊆ κ₁`) and `A := funcImgM (j₂ θ) I ⊆ κ₂`!
  set θ := sbTheta data
  have hθ_fn : IsFuncM θ ω₁_M₁ δ := hSB.2.2.2.2.1
  have hθ_fn_M₂ : IsFuncM (j₂ θ) (j₂ ω₁_M₁) (j₂ δ) := (embedG_isFuncM ℙκ hG).mpr hθ_fn
  have hθ_inc : ∀ ξ ζ : M₁, ξ ∈ₘ ω₁_M₁ → ζ ∈ₘ ω₁_M₁ → ξ ∈ₘ ζ → (θ ⬝ₘ ξ) ∈ₘ (θ ⬝ₘ ζ) := hSB.2.2.2.2.2.1
  have hθ_inj_M₂ : IsInjM (j₂ θ) (j₂ ω₁_M₁) (j₂ δ) := ⟨hθ_fn_M₂, fun x' hx' y' hy' heq => by
    rcases (mem_embedG_iff ℙκ hG x' ω₁_M₁).mp hx' with ⟨x, hx, rfl⟩
    rcases (mem_embedG_iff ℙκ hG y' ω₁_M₁).mp hy' with ⟨y, hy, rfl⟩
    dsimp only [j₂] at heq
    rw [embedG_appM ℙκ hG hθ_fn hx, embedG_appM ℙκ hG hθ_fn hy] at heq
    have hxy := (embedG_inj ℙκ hG).mp heq
    rcases ord_trichotomy (isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1 hx)
        (isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1 hy) with hl | he | hg
    · exact (mem_irreflM _ (hxy ▸ hθ_inc x y hx hy hl)).elim
    · exact congrArg j₂ he
    · exact (mem_irreflM _ (hxy.symm ▸ hθ_inc y x hy hx hg)).elim⟩
  let A : M₂ := funcImgM (j₂ θ) I
  have hA_sub : A ⊆ₘ κ₂ := fun z hz => by
    rcases mem_funcImgM.mp hz with ⟨ξ', hξ'I, rfl⟩
    have hξ' : ξ' ∈ₘ j₂ ω₁_M₁ := ((mem_sepM hI_def).mp hξ'I).1
    exact ((embedG_subM ℙκ hG).mpr (hQκ.1.1.1 δ hδκ)) _ (appM_mem hθ_fn_M₂ hξ')
  have hA_unc : ¬ CardLeM A (omegaM M₂) := fun hle => by
    have hIA : CardLeM I A := by
      let r := restrictM (j₂ θ) I
      have hr_fn : IsFuncM r I A :=
        ⟨fun p hp => by
           rcases mem_restrictM.mp hp with ⟨hpθ, u, huI, v, rfl⟩
           have hv : v = (j₂ θ ⬝ₘ u) := (appM_eq_of_mem hθ_fn_M₂ hpθ).symm
           exact opairM_mem_prodM.mpr ⟨huI, mem_funcImgM.mpr ⟨u, huI, hv.symm⟩⟩,
         fun u huI => ⟨j₂ θ ⬝ₘ u, mem_funcImgM.mpr ⟨u, huI, rfl⟩,
           mem_restrictM.mpr ⟨opairM_appM_mem hθ_fn_M₂ ((mem_sepM hI_def).mp huI).1, u, huI, j₂ θ ⬝ₘ u, rfl⟩,
           fun y hy => (appM_eq_of_mem hθ_fn_M₂ (mem_restrictM.mp hy).1).symm⟩⟩
      refine ⟨r, hr_fn, fun u₁ hu₁ u₂ hu₂ heq => ?_⟩
      have h1 : (r ⬝ₘ u₁) = (j₂ θ ⬝ₘ u₁) :=
        appM_eq_of_mem hr_fn (mem_restrictM.mpr ⟨opairM_appM_mem hθ_fn_M₂ ((mem_sepM hI_def).mp hu₁).1, u₁, hu₁, j₂ θ ⬝ₘ u₁, rfl⟩)
      have h2 : (r ⬝ₘ u₂) = (j₂ θ ⬝ₘ u₂) :=
        appM_eq_of_mem hr_fn (mem_restrictM.mpr ⟨opairM_appM_mem hθ_fn_M₂ ((mem_sepM hI_def).mp hu₂).1, u₂, hu₂, j₂ θ ⬝ₘ u₂, rfl⟩)
      rw [h1, h2] at heq
      exact hθ_inj_M₂.2 u₁ ((mem_sepM hI_def).mp hu₁).1 u₂ ((mem_sepM hI_def).mp hu₂).1 heq
    exact hI_unc (cardLeM_trans hIA hle)
  -- 7. Pick a 3rd color `k₀ ∈ threeM M₂` distinct from `j₂ (sbE1 data)` and `j₂ (sbE2 data)`!
  set e₁ := sbE1 data
  set e₂ := sbE2 data
  have he₁3 : j₂ e₁ ∈ₘ threeM M₂ := by
    rw [threeM, ← embedG_natToM_gen ℙκ hG 3]; exact (embedG_mem_iff ℙκ hG).mpr hSB.2.2.1
  have he₂3 : j₂ e₂ ∈ₘ threeM M₂ := by
    rw [threeM, ← embedG_natToM_gen ℙκ hG 3]; exact (embedG_mem_iff ℙκ hG).mpr hSB.2.2.2.1
  have h01_M₂ : emptyM M₂ ≠ natToM M₂ 1 := fun h =>
    notMem_emptyM (emptyM M₂) (by have hm : emptyM M₂ ∈ₘ natToM M₂ 1 := mem_succOrdM.mpr (Or.inl rfl); rwa [← h] at hm)
  have h02_M₂ : emptyM M₂ ≠ natToM M₂ 2 := fun h =>
    notMem_emptyM (emptyM M₂) (by have hm : emptyM M₂ ∈ₘ natToM M₂ 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))); rwa [← h] at hm)
  have h12_M₂ : natToM M₂ 1 ≠ natToM M₂ 2 := fun h =>
    mem_irreflM (natToM M₂ 1) (by have hm : natToM M₂ 1 ∈ₘ natToM M₂ 2 := mem_succOrdM.mpr (Or.inl rfl); rwa [← h] at hm)
  have hex_k₀ : ∃ k₀ : M₂, k₀ ∈ₘ threeM M₂ ∧ k₀ ≠ j₂ e₁ ∧ k₀ ≠ j₂ e₂ := by
    rcases mem_threeM.mp he₁3 with h1 | h1 | h1 <;> rcases mem_threeM.mp he₂3 with h2 | h2 | h2
    · exact ⟨natToM M₂ 1, mem_threeM.mpr (Or.inr (Or.inl rfl)), h1 ▸ h01_M₂.symm, h2 ▸ h01_M₂.symm⟩
    · exact ⟨natToM M₂ 2, mem_threeM.mpr (Or.inr (Or.inr rfl)), h1 ▸ h02_M₂.symm, h2 ▸ h12_M₂.symm⟩
    · exact ⟨natToM M₂ 1, mem_threeM.mpr (Or.inr (Or.inl rfl)), h1 ▸ h01_M₂.symm, h2 ▸ h12_M₂⟩
    · exact ⟨natToM M₂ 2, mem_threeM.mpr (Or.inr (Or.inr rfl)), h1 ▸ h12_M₂.symm, h2 ▸ h02_M₂.symm⟩
    · exact ⟨emptyM M₂, mem_threeM.mpr (Or.inl rfl), h1 ▸ h01_M₂, h2 ▸ h01_M₂⟩
    · exact ⟨emptyM M₂, mem_threeM.mpr (Or.inl rfl), h1 ▸ h01_M₂, h2 ▸ h02_M₂⟩
    · exact ⟨natToM M₂ 1, mem_threeM.mpr (Or.inr (Or.inl rfl)), h1 ▸ h12_M₂, h2 ▸ h01_M₂.symm⟩
    · exact ⟨emptyM M₂, mem_threeM.mpr (Or.inl rfl), h1 ▸ h02_M₂, h2 ▸ h01_M₂⟩
    · exact ⟨emptyM M₂, mem_threeM.mpr (Or.inl rfl), h1 ▸ h02_M₂, h2 ▸ h02_M₂⟩
  obtain ⟨k₀, hk₀3, hk₀e₁, hk₀e₂⟩ := hex_k₀
  -- 8. By `hc_hit A hA_sub hA_unc k₀ hk₀3`, obtain distinct `x, y ∈ A` with `c({x, y}) = k₀`!
  obtain ⟨x, hxA, y, hyA, hxy_ne, hcxy⟩ := hc_hit A hA_sub hA_unc k₀ hk₀3
  rcases mem_funcImgM.mp hxA with ⟨ξ₁', hξ₁'I, rfl⟩
  rcases mem_funcImgM.mp hyA with ⟨ξ₂', hξ₂'I, rfl⟩
  rcases (mem_embedG_iff ℙκ hG ξ₁' ω₁_M₁).mp ((mem_sepM hI_def).mp hξ₁'I).1 with ⟨ξ₁, hξ₁, rfl⟩
  rcases (mem_embedG_iff ℙκ hG ξ₂' ω₁_M₁).mp ((mem_sepM hI_def).mp hξ₂'I).1 with ⟨ξ₂, hξ₂, rfl⟩
  have hξ_ne : ξ₁ ≠ ξ₂ := fun h => hxy_ne (by rw [h])
  -- Helper: given `ξ < ζ` both in `I`, prove `(c ⬝ₘ pairM (j₂ θ ⬝ₘ j₂ ξ) (j₂ θ ⬝ₘ j₂ ζ)) = j₂ e₁ ∨ = j₂ e₂`!
  have hpair_color : ∀ ξ ζ : M₁, ξ ∈ₘ ω₁_M₁ → ζ ∈ₘ ω₁_M₁ → ξ ∈ₘ ζ →
      j₂ ξ ∈ₘ I → j₂ ζ ∈ₘ I →
      (c ⬝ₘ pairM (j₂ θ ⬝ₘ j₂ ξ) (j₂ θ ⬝ₘ j₂ ζ)) = j₂ e₁ ∨
      (c ⬝ₘ pairM (j₂ θ ⬝ₘ j₂ ξ) (j₂ θ ⬝ₘ j₂ ζ)) = j₂ e₂ := fun ξ ζ hξ hζ hξζ hξI hζI => by
    -- Extract `p₁, p₂ ∈ G` with `ξ ∈ p₁(δ)` and `ζ ∈ p₂(δ)`, then amalgamate to `p ∈ G`!
    have hex_p : ∀ a : M₁, j₂ a ∈ₘ I → ∃ p : M₁, p ∈ G ∧ δ ∈ₘ domM p ∧ a ∈ₘ (p ⬝ₘ δ) := fun a haI => by
      obtain ⟨p', hp'G, s', hδsp', has'⟩ := ((mem_sepM hI_def).mp haI).2
      rcases (mem_Gdot_iff ℙκ hG p').mp hp'G with ⟨p, hpG, rfl⟩
      have hppf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) p).mp (hG.sub_P p hpG)).1
      rcases (mem_embedG_iff ℙκ hG _ _).mp hδsp' with ⟨r, hrp, hreq⟩
      rcases (mem_finPartFunsM.mp hppf).2.2.1 r hrp with ⟨d, s, rfl⟩
      rw [embedG_opairM ℙκ hG] at hreq
      rcases opairM_inj hreq with ⟨hd, hs⟩
      have hdδ : d = δ := ((embedG_inj ℙκ hG).mp hd).symm
      subst hdδ
      have has : a ∈ₘ s := (embedG_mem_iff ℙκ hG).mp (hs.symm ▸ has')
      exact ⟨p, hpG, mem_domM.mpr ⟨s, hrp⟩, by rwa [appM_eq_of_mem (isFuncM_of_finPartFunsM hppf) hrp]⟩
    obtain ⟨p₁, hp₁G, hδ1, hξ1⟩ := hex_p ξ hξI
    obtain ⟨p₂, hp₂G, hδ2, hζ2⟩ := hex_p ζ hζI
    obtain ⟨p, hpG, hpp₁, hpp₂⟩ := hG.compat hp₁G hp₂G
    have hpP : p ∈ₘ Pκ := hG.sub_P p hpG
    have hple1 := ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hpp₁).2.2
    have hple2 := ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hpp₂).2.2
    have hδp : δ ∈ₘ domM p := hple1.1 δ hδ1
    have hξp : ξ ∈ₘ (p ⬝ₘ δ) := hple1.2 δ hδ1 ξ hξ1
    have hζp : ζ ∈ₘ (p ⬝ₘ δ) := hple2.2 δ hδ2 ζ hζ2
    -- Apply `ValidSBCoordM` of `p` at coordinate `δ` to `(ξ, ζ)`!
    have hvalid := (((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) p).mp hpP).2 δ hδp).2 he1
    obtain ⟨r, _, hrδ, _, _, _, hp_r, hD_or, _, _, _⟩ := hvalid.2.2 ξ ζ hξp hζp hξζ
    have hppf := ((hQκ.1.2.2.2.2.2 κ₁ (mem_succOrdM.mpr (Or.inl rfl)) p).mp hpP).1
    have hp_ge_r : pleIter p r := by
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have h1 := hp_r.1 a ha; rw [domM_restrictSet hppf] at h1; exact (mem_interM.mp h1).1
      · have h1 := hp_r.1 a ha; rw [domM_restrictSet hppf] at h1
        have h2 := hp_r.2 a ha; rwa [appM_restrictSet hppf (mem_interM.mp h1).1 (mem_interM.mp h1).2] at h2
    -- By `hAgr_δ`, `{ w ∈ Pκ : ((θ(ξ), θ(ζ)), (e_i, w)) ∈ E_M₁ }` is dense below `p`!
    have hstep : ∀ e : M₁, opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e r) ∈ₘ sbD data →
        (c ⬝ₘ pairM (j₂ θ ⬝ₘ j₂ ξ) (j₂ θ ⬝ₘ j₂ ζ)) = j₂ e := fun e hmemD => by
      have hDe_def : Def1 M₁ (fun w => opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ)) (opairM e w) ∈ₘ E_M₁) :=
        Def1.comp_fn (DefFn1.comp (DefFn2.fix_left defFn2_opairM e) (DefFn2.fix_left defFn2_opairM (opairM (θ ⬝ₘ ξ) (θ ⬝ₘ ζ))))
          (Def1.mem_const E_M₁)
      have hDe_below : IsDenseBelowM ℙκ (sepM Pκ hDe_def) p :=
        ⟨sepM_sub hDe_def, fun u hu hup => by
          have hple_ur : pleIter u r :=
            pleIter_trans ((ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mp hup).2.2 hp_ge_r
          obtain ⟨w, hwP, hwu, hwE⟩ := hAgr_δ (θ ⬝ₘ ξ) (θ ⬝ₘ ζ) e r hmemD u hu hple_ur
          exact ⟨w, (mem_sepM hDe_def).mpr ⟨hwP, hwE⟩,
            (ple_mkIterPoset_iff hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).mpr ⟨hwP, hu, hwu⟩⟩⟩
      obtain ⟨w, hwG, hwDe, _⟩ := hG.meets_denseBelow ℙκ hpG hDe_below
      have hwE := ((mem_sepM hDe_def).mp hwDe).2
      rcases ((hmem_E (θ ⬝ₘ ξ) (θ ⬝ₘ ζ) e w).mp hwE).2.2.2.2 with ⟨_, hwF⟩ | ⟨hnc, _⟩
      · let t : Fin 4 → PName ℙκ := ![τc, ⟨checkM ℙκ (θ ⬝ₘ ξ), isPName_checkM ℙκ _⟩, ⟨checkM ℙκ (θ ⬝ₘ ζ), isPName_checkM ℙκ _⟩, ⟨checkM ℙκ e, isPName_checkM ℙκ e⟩]
        have hval : (fun i : Fin 4 => (t i).1) = ![τc.1, checkM ℙκ (θ ⬝ₘ ξ), checkM ℙκ (θ ⬝ₘ ζ), checkM ℙκ e] := by
          funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
        have hvec : (fun i : Fin 4 => mkExt ℙκ hG (t i)) = ![c, j₂ (θ ⬝ₘ ξ), j₂ (θ ⬝ₘ ζ), j₂ e] := by
          funext i; refine Fin.cases hτc_eq (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))) i
        have hr := (truth_lemma ℙκ hG colorValF t).mpr ⟨w, hwG, hval.symm ▸ hwF⟩
        rw [hvec, realize_colorValF] at hr
        have hθne : j₂ (θ ⬝ₘ ξ) ≠ j₂ (θ ⬝ₘ ζ) := fun h =>
          mem_irreflM _ (((embedG_inj ℙκ hG).mp h) ▸ hθ_inc ξ ζ hξ hζ hξζ)
        rcases hr with ⟨heq, _⟩ | ⟨_, hmem_c⟩
        · exact (hθne heq).elim
        · dsimp only [j₂] at hmem_c ⊢
          rw [embedG_appM ℙκ hG hθ_fn hξ, embedG_appM ℙκ hG hθ_fn hζ]
          exact appM_eq_of_mem hc_fn hmem_c
      · obtain ⟨u, huG, huw, hup₀⟩ := hG.compat hwG hp₀G
        exact (hnc ⟨u, hG.sub_P u huG, huw, hup₀⟩).elim
    exact hD_or.elim (fun h1 => Or.inl (hstep e₁ h1)) (fun h2 => Or.inr (hstep e₂ h2))
  -- Split on `ξ₁ < ξ₂` vs `ξ₂ < ξ₁`: in either case `k₀ ∈ {j₂ e₁, j₂ e₂}`, contradiction!
  rcases ord_trichotomy (isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1 hξ₁)
      (isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1 hξ₂) with hl | he | hg
  · rcases hpair_color ξ₁ ξ₂ hξ₁ hξ₂ hl hξ₁'I hξ₂'I with h1 | h2
    · exact hk₀e₁ (hcxy.symm.trans h1)
    · exact hk₀e₂ (hcxy.symm.trans h2)
  · exact (hξ_ne he).elim
  · have hpair_symm : pairM (j₂ θ ⬝ₘ j₂ ξ₁) (j₂ θ ⬝ₘ j₂ ξ₂) = pairM (j₂ θ ⬝ₘ j₂ ξ₂) (j₂ θ ⬝ₘ j₂ ξ₁) :=
      extM fun z => by rw [mem_pairM, mem_pairM, or_comm]
    rw [hpair_symm] at hcxy
    rcases hpair_color ξ₂ ξ₁ hξ₂ hξ₁ hg hξ₂'I hξ₁'I with h1 | h2
    · exact hk₀e₁ (hcxy.symm.trans h1)
    · exact hk₀e₂ (hcxy.symm.trans h2)

end TwoStepModel

/-! ### 3. Main Theorems: Negative Relative Consistency & Unprovability -/

/-- **Direction 2 (Negative Relative Consistency — Shelah 1988 `[Sh88]`)**:
`Con(ZFC + MC) → Con(ZFC + ¬ E474_sentence)`. -/
theorem erdos474_consistent_neg :
    Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC) := by
  intro hCon
  obtain ⟨M, _, _, _, hMod⟩ :=
    exists_countable_model_of_consistent (Set.subset_insert MC_sentence ZFC) hCon
  let : M ⊨ ZFC := Theory.Model.mono hMod (Set.subset_insert _ _)
  have hMC : M ⊨ MC_sentence := Theory.realize_sentence_of_mem (insert MC_sentence ZFC) (Set.mem_insert _ _)
  obtain ⟨κ, hmeas⟩ := (models_MC_iff (M := M)).mp hMC
  have hκ_inacc : IsStronglyInaccessibleM κ := measurable_isStronglyInaccessible hmeas
  have hκ : IsInfCardinalM κ := hκ_inacc.1.1
  have hωκ : omegaM M ∈ₘ κ := hκ_inacc.2.1
  obtain ⟨U, hU⟩ := exists_normal_ultrafilter hmeas
  -- Step 1: Generic extension `M₁ = ForcingExt (prelimPoset hκ_inacc) hH`!
  obtain ⟨H, _, hH⟩ := exists_generic_filter (prelimPoset hκ_inacc) (prelimPoset hκ_inacc).one_mem
  let : ForcingExt (prelimPoset hκ_inacc) hH ⊨ ZFC := forcingExt_models_ZFC (prelimPoset hκ_inacc) hH
  obtain ⟨Qκ, hQκ, hQκ_ge, hcc, _, _, hC_eq, hPtop_iff⟩ := prelimExt_generic_iter hκ_inacc hH
  -- Step 2: Generic extension `M₂ = ForcingExt ℙκ hG`!
  obtain ⟨G, _, hG⟩ := exists_generic_filter (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))).one_mem
  let : ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG ⊨ ZFC := forcingExt_models_ZFC _ hG
  have hCardLe := cohen_reals_cardLe hκ_inacc hH hQκ hC_eq hG
  have hNotOn := forcingExt_not_E474OnM hκ hωκ hU hκ_inacc hH hQκ hQκ_ge hcc hPtop_iff hG
  have hNotE474M : ¬ E474M (ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG) := fun hE =>
    hNotOn (E474OnM_of_cardLe hCardLe (hE _ (cardEqM_refl _)))
  have hNotSent : ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG ⊨ ∼ E474_sentence := fun h =>
    hNotE474M ((models_E474_iff (M := ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG)).mp h)
  have hNonempty : Nonempty (ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG) := ⟨emptyM _⟩
  have hMod₂ : ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG ⊨ insert (∼ E474_sentence) ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact hNotSent
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert (∼ E474_sentence) ZFC) (ForcingExt (mkIterPoset hQκ.1 (mem_succOrdM.mpr (Or.inl rfl))) hG)

/-- **Direction 2 (Unprovability of Erdős #474 from ZFC, assuming `Con(ZFC + MC)`)**:
`Con(ZFC + MC) → ¬ (ZFC ⊨ᵇ E474_sentence)`. -/
theorem erdos474_not_provable :
    Consistent (insert MC_sentence ZFC) → ¬ (ZFC ⊨ᵇ E474_sentence) := by
  intro hCon
  rw [models_iff_not_consistent]
  intro hnot
  exact hnot (erdos474_consistent_neg hCon)

end Shelah88
end Erdos474

