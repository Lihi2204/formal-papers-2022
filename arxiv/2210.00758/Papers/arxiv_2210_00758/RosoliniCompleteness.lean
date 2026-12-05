module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sterling, "Reflections on
   existential types", arXiv:2210.00758, https://arxiv.org/abs/2210.00758. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00758.RosoliniLifting
import Mathlib.Computability.PartrecCode

/-!
# Completeness of the Rosolini Dominance `Σ` (Section 4.2)

This module defines Longley's completeness and well-completeness notions (`main.tex:1598-1604`)
and proves completeness of the Rosolini dominance `rosoliniSigma` (`Σ`) in `Assembly kleeneOne`:

- `CompleteData`, `IsComplete`, `isComplete_iff_isIso`, `CompleteData.ext_unique`, and
  `IsWellComplete` (`main.tex:1598-1604`).
- `no_complement_tracker`: undecidability of non-halting via `PCA.exists_diag_fixed_point`.
- `rosoliniSigma_monotone` and `rosoliniSigma_monotone_le`: monotonicity of maps `I ⟶ Σ`.
- `rosoliniSigma_continuous_of_finite` and `rosoliniSigma_continuous_to_finite`: continuity
  `g none ↔ ∃ n, g (some n)` for all `g : F ⟶ Σ` (via `PCA.fixVal` and `Nat.Partrec.Code.evaln`).
- `rosoliniSigma_completeData` and `rosoliniSigma_isComplete`: explicit tracked inverse
  `ext_Σ : (I → Σ) ⟶ (F → Σ)` built from computable truncation (`Nat.Partrec.Code.prec`) and
  `Nat.rfindOpt` dovetailing.
-/

public section

namespace Papers.arxiv_2210_00758

open Cslib Cslib.PartialCombinatoryAlgebra CategoryTheory Encodable Denumerable

/-! ## Helper for 3-Argument PCA Abstractions -/

/-- Applying a 3-argument PCA abstraction `PCA.lam₃ kleeneOne t` to its first argument always
converges. -/
public theorem dom_lam₃₁ (t : Term ℕ 3) (a : ℕ) :
    (kleeneOne.app (PCA.lam₃ kleeneOne t) a).Dom := by
  have h2 := PCA.dom_app_lam₃₂ kleeneOne t a 0
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h2
  rw [PCA.mem_ap_iff] at hv
  rcases hv with ⟨f, _, hf, _, _⟩
  exact Part.dom_iff_mem.mpr ⟨f, hf⟩

/-! ## Longley's Definition of Completeness and Well-Completeness (`main.tex:1598-1604`) -/

/-- Explicit inverse witness for completeness of an assembly `A` over `kleeneOne`
(`main.tex:1598-1602`): an assembly morphism `ext : (I → A) ⟶ (F → A)` two-sided inverse to
precomposition `A^ι = asmPrecomp iota : (F → A) ⟶ (I → A)`. -/
public structure CompleteData (A : Assembly.{0, 0} kleeneOne) : Type 1 where
  /-- Extension operator `(I → A) ⟶ (F → A)` inverse to `asmPrecomp iota`. -/
  ext : AsmHom (asmArrow initAlg A) (asmArrow finalCoalg A)
  /-- Right inverse law (`A^ι ∘ ext = id`). -/
  precomp_ext : ∀ f : AsmHom initAlg A, asmPrecomp iota (ext f) = f
  /-- Left inverse law (`ext ∘ A^ι = id`). -/
  ext_precomp : ∀ g : AsmHom finalCoalg A, ext (asmPrecomp iota g) = g

/-- Pointwise computation law for `CompleteData.ext` on finite elements `some n`. -/
public theorem CompleteData.ext_some {A : Assembly.{0, 0} kleeneOne}
    (c : CompleteData A) (f : AsmHom initAlg A) (n : ℕ) :
    c.ext f (some n) = f n := by
  have h := congrArg (fun (h : AsmHom initAlg A) ↦ h n) (c.precomp_ext f)
  rw [asmPrecomp_apply, AsmHom.comp_apply, iota_apply] at h
  exact h

/-- Uniqueness of the extension morphism `CompleteData.ext`: any two completeness witnesses for `A`
have the exact same extension morphism. -/
public theorem CompleteData.ext_unique {A : Assembly.{0, 0} kleeneOne}
    (c₁ c₂ : CompleteData A) : c₁.ext = c₂.ext := by
  apply AsmHom.ext
  funext f
  rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, ← c₁.ext_precomp (c₂.ext f), c₂.precomp_ext f]

/-- **Definition (`main.tex:1598-1602`, Longley 1995)**: an assembly `A` is *complete* when the
precomposition map `A^ι : A^F ⟶ A^I` is an equivalence (isomorphism in `Assembly kleeneOne`). -/
public abbrev IsComplete (A : Assembly.{0, 0} kleeneOne) : Prop :=
  Nonempty (CompleteData A)

/-- `IsComplete A` holds iff `asmPrecomp (B := A) iota` is a categorical isomorphism in
`Assembly kleeneOne`. -/
public theorem isComplete_iff_isIso (A : Assembly.{0, 0} kleeneOne) :
    IsComplete A ↔
      IsIso (C := Assembly.{0, 0} kleeneOne) (X := asmArrow finalCoalg A)
        (Y := asmArrow initAlg A) (asmPrecomp (B := A) iota) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨⟨c.ext, ?_, ?_⟩⟩
    · apply AsmHom.ext
      funext g
      change AsmHom.comp c.ext (asmPrecomp iota) g = AsmHom.id _ g
      rw [AsmHom.comp_apply, AsmHom.id_apply]
      exact c.ext_precomp g
    · apply AsmHom.ext
      funext f
      change AsmHom.comp (asmPrecomp iota) c.ext f = AsmHom.id _ f
      rw [AsmHom.comp_apply, AsmHom.id_apply]
      exact c.precomp_ext f
  · rintro ⟨⟨inv, hleft, hright⟩⟩
    let invHom : AsmHom (asmArrow initAlg A) (asmArrow finalCoalg A) := inv
    refine ⟨⟨invHom, fun f ↦ ?_, fun g ↦ ?_⟩⟩
    · have h := congrArg (fun (m : AsmHom (asmArrow initAlg A) (asmArrow initAlg A)) ↦ m f) hright
      change AsmHom.comp (asmPrecomp iota) invHom f = AsmHom.id _ f at h
      rwa [AsmHom.comp_apply, AsmHom.id_apply] at h
    · have h := congrArg
        (fun (m : AsmHom (asmArrow finalCoalg A) (asmArrow finalCoalg A)) ↦ m g) hleft
      change AsmHom.comp invHom (asmPrecomp iota) g = AsmHom.id _ g at h
      rwa [AsmHom.comp_apply, AsmHom.id_apply] at h

/-- **Definition (`main.tex:1602-1603`, Longley 1995)**: an assembly `A` is *well-complete* when
its lifted assembly `L A` is complete. -/
public abbrev IsWellComplete (A : Assembly.{0, 0} kleeneOne) : Prop :=
  IsComplete (liftAsm A)

/-! ## Completeness of the Rosolini Dominance `Σ` -/

/-- No code `d : ℕ` in `kleeneOne` decides non-halting on `0`: there is no `d` with
`(d ⬝ c).Dom ↔ ¬(c ⬝ 0).Dom` for all `c`. -/
public theorem no_complement_tracker :
    ¬∃ d : ℕ, ∀ c : ℕ, (kleeneOne.app d c).Dom ↔ ¬(kleeneOne.app c 0).Dom := by
  rintro ⟨d, hd⟩
  let e := PCA.lam₂ kleeneOne (.app (.const d) (.var 0))
  obtain ⟨c, hc⟩ := PCA.exists_diag_fixed_point kleeneOne e
  have h0 : kleeneOne.app c 0 = kleeneOne.app d c := by
    rw [hc 0]
    dsimp only [e]
    rw [PCA.app_lam₂_eq_some, ap_some_some, PCA.app_lam₂App]
    simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
  have hiff := hd c
  rw [← h0] at hiff
  exact iff_not_self hiff

/-- Code builder `zComb n` sending `c` to a realizer of `n` (if `¬(c ⬝ 0).Dom`) or `n + 1`
(if `(c ⬝ 0).Dom`) in `initAlg`. -/
private noncomputable def zComb : ℕ → ℕ
  | 0 => PCA.lam₁ kleeneOne
      (.app (.app (.const (PCA.pairComb kleeneOne)) (.var 0))
        (.const (PCA.const kleeneOne initZeroRealizer)))
  | n + 1 => PCA.lam₁ kleeneOne
      (.app (.app (.const (PCA.pairComb kleeneOne)) (.const kleeneOne.i))
        (.app (.const (PCA.lam₂ kleeneOne (.var 0))) (.app (.const (zComb n)) (.var 0))))

private theorem zComb_spec : ∀ (n c : ℕ),
    ∃ r ∈ kleeneOne.app (zComb n) c,
      (¬(kleeneOne.app c 0).Dom → InitRealizes n r) ∧
      ((kleeneOne.app c 0).Dom → InitRealizes (n + 1) r)
  | 0, c => by
      refine ⟨PCA.pair kleeneOne c (PCA.const kleeneOne initZeroRealizer), ?_, ?_, ?_⟩
      · rw [zComb, PCA.app_lam₁]
        simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
        exact mem_kleeneOne_pairComb_left c (PCA.const kleeneOne initZeroRealizer) (Part.mem_some _)
      · intro hdiv
        exact ⟨⟨c, mem_kleeneOne_fst_pair _ _, hdiv⟩,
          ⟨PCA.const kleeneOne initZeroRealizer, mem_kleeneOne_snd_pair _ _⟩⟩
      · intro hdom
        exact ⟨⟨c, mem_kleeneOne_fst_pair _ _, hdom⟩,
          ⟨PCA.const kleeneOne initZeroRealizer, mem_kleeneOne_snd_pair _ _,
            fun u ↦ ⟨initZeroRealizer, by rw [PCA.app_const]; exact Part.mem_some _,
              initRealizes_zero_realizer⟩⟩⟩
  | n + 1, c => by
      obtain ⟨r, hr, hdiv, hdom⟩ := zComb_spec n c
      let tConst : Term ℕ 2 := .var 0
      let cr := PCA.lam₂App kleeneOne tConst r
      refine ⟨PCA.pair kleeneOne kleeneOne.i cr, ?_, ?_, ?_⟩
      · rw [zComb, PCA.app_lam₁]
        simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
        exact mem_kleeneOne_pairComb_left kleeneOne.i cr
          (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hr
            (by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _))
      · intro hc
        refine ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
          ⟨cr, mem_kleeneOne_snd_pair _ _, fun u ↦ ⟨r, ?_, hdiv hc⟩⟩⟩
        dsimp only [cr]
        rw [PCA.app_lam₂App]
        simp only [tConst, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero]
        exact Part.mem_some r
      · intro hc
        refine ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
          ⟨cr, mem_kleeneOne_snd_pair _ _, fun u ↦ ⟨r, ?_, hdom hc⟩⟩⟩
        dsimp only [cr]
        rw [PCA.app_lam₂App]
        simp only [tConst, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero]
        exact Part.mem_some r

/-- Every tracked map `f : I ⟶ Σ` is monotone (`f n → f (n + 1)`). -/
public theorem rosoliniSigma_monotone (f : AsmHom initAlg rosoliniSigma) (n : ℕ) :
    f n → f (n + 1) := by
  intro hfn
  by_contra hfn1
  obtain ⟨ef, hef⟩ := f.tracked
  let d := PCA.lam₁ kleeneOne
    (.app (.app (.const ef) (.app (.const (zComb n)) (.var 0))) (.const 0))
  apply no_complement_tracker
  refine ⟨d, fun c ↦ ?_⟩
  obtain ⟨r, hr, hdiv, hdom⟩ := zComb_spec n c
  have hdEval : kleeneOne.app d c =
      ap kleeneOne.app (kleeneOne.app ef r) (Part.some 0) := by
    dsimp only [d]
    rw [PCA.app_lam₁]
    simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
    rw [PCA.ap_eq_of_mem kleeneOne (Part.mem_some ef) hr]
  rw [hdEval]
  by_cases hc : (kleeneOne.app c 0).Dom
  · obtain ⟨efr, hefr, hreal⟩ := hef (x := n + 1) (hdom hc)
    rw [Part.eq_some_iff.mpr hefr, ap_some_some]
    exact iff_of_false (fun h ↦ hfn1 (hreal.mpr h)) (not_not.mpr hc)
  · obtain ⟨efr, hefr, hreal⟩ := hef (x := n) (hdiv hc)
    rw [Part.eq_some_iff.mpr hefr, ap_some_some]
    exact iff_of_true (hreal.mp hfn) hc

/-- Iterated monotonicity for `f : I ⟶ Σ`. -/
public theorem rosoliniSigma_monotone_le (f : AsmHom initAlg rosoliniSigma)
    {m n : ℕ} (hmn : m ≤ n) : f m → f n := by
  induction hmn with
  | refl => exact id
  | step _ ih => exact fun hm ↦ rosoliniSigma_monotone f _ (ih hm)

/-- Loop combinator realizing `some 0` if `¬(c ⬝ 0).Dom` and `none` if `(c ⬝ 0).Dom`. -/
private noncomputable def yLoopComb : ℕ :=
  let tDelay : Term ℕ 3 := .app (.var 0) (.var 1)
  let tBody : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne)) (.var 1))
      (.app (.app (.const (PCA.lam₃ kleeneOne tDelay)) (.var 0)) (.var 1))
  PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tBody)

private theorem yLoopComb_spec (c : ℕ) :
    ∃ r ∈ kleeneOne.app yLoopComb c,
      (¬(kleeneOne.app c 0).Dom → FinalRealizes (some 0) r) ∧
      ((kleeneOne.app c 0).Dom → FinalRealizes none r) := by
  let tDelay : Term ℕ 3 := .app (.var 0) (.var 1)
  let tBody : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne)) (.var 1))
      (.app (.app (.const (PCA.lam₃ kleeneOne tDelay)) (.var 0)) (.var 1))
  have hdelDom : (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tDelay) yLoopComb)
      (Part.some c)).Dom :=
    PCA.dom_app_lam₃₂ kleeneOne tDelay yLoopComb c
  let del := (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tDelay) yLoopComb)
      (Part.some c)).get hdelDom
  let r := PCA.pair kleeneOne c del
  have hrMem : r ∈ kleeneOne.app yLoopComb c := by
    change r ∈ kleeneOne.app (PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tBody)) c
    rw [app_fixVal_lam₂]
    simp only [tBody, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      ap_some_some]
    exact mem_kleeneOne_pairComb_left c del (Part.get_mem hdelDom)
  have hdelApp : ∀ u : ℕ, kleeneOne.app del u = kleeneOne.app yLoopComb c := by
    intro u
    dsimp only [del]
    rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
    simp only [tDelay, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      ap_some_some]
  refine ⟨r, hrMem, ?_, ?_⟩
  · intro hdiv
    rw [finalRealizes_some_iff]
    exact ⟨⟨c, mem_kleeneOne_fst_pair _ _, hdiv⟩, ⟨del, mem_kleeneOne_snd_pair _ _⟩⟩
  · intro hdom m
    induction m with
    | zero => trivial
    | succ m ih =>
      exact ⟨⟨c, mem_kleeneOne_fst_pair _ _, hdom⟩,
        ⟨del, mem_kleeneOne_snd_pair _ _, fun u ↦ ⟨r, by rw [hdelApp u]; exact hrMem, ih⟩⟩⟩

private noncomputable def yComb : ℕ → ℕ
  | 0 => yLoopComb
  | n + 1 => PCA.lam₁ kleeneOne
      (.app (.app (.const (PCA.pairComb kleeneOne)) (.const kleeneOne.i))
        (.app (.const (PCA.lam₂ kleeneOne (.var 0))) (.app (.const (yComb n)) (.var 0))))

private theorem yComb_spec : ∀ (n c : ℕ),
    ∃ r ∈ kleeneOne.app (yComb n) c,
      (¬(kleeneOne.app c 0).Dom → FinalRealizes (some n) r) ∧
      ((kleeneOne.app c 0).Dom → FinalRealizes none r)
  | 0, c => yLoopComb_spec c
  | n + 1, c => by
      obtain ⟨r, hr, hdiv, hdom⟩ := yComb_spec n c
      let tConst : Term ℕ 2 := .var 0
      let cr := PCA.lam₂App kleeneOne tConst r
      refine ⟨PCA.pair kleeneOne kleeneOne.i cr, ?_, ?_, ?_⟩
      · rw [yComb, PCA.app_lam₁]
        simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
        exact mem_kleeneOne_pairComb_left kleeneOne.i cr
          (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hr
            (by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _))
      · intro hc
        rw [finalRealizes_some_iff]
        refine ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
          ⟨cr, mem_kleeneOne_snd_pair _ _,
            fun u ↦ ⟨r, ?_, (finalRealizes_some_iff n r).mp (hdiv hc)⟩⟩⟩
        dsimp only [cr]
        rw [PCA.app_lam₂App]
        simp only [tConst, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero]
        exact Part.mem_some r
      · intro hc
        rw [finalRealizes_none_iff]
        refine ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
          ⟨cr, mem_kleeneOne_snd_pair _ _, fun u ↦ ⟨r, ?_, hdom hc⟩⟩⟩
        dsimp only [cr]
        rw [PCA.app_lam₂App]
        simp only [tConst, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero]
        exact Part.mem_some r

/-- Continuity (upward direction): for every `g : F ⟶ Σ` and `n : ℕ`, `g (some n) → g none`. -/
public theorem rosoliniSigma_continuous_of_finite (g : AsmHom finalCoalg rosoliniSigma) (n : ℕ) :
    g (some n) → g none := by
  intro hgn
  by_contra hginf
  obtain ⟨eg, heg⟩ := g.tracked
  let d := PCA.lam₁ kleeneOne
    (.app (.app (.const eg) (.app (.const (yComb n)) (.var 0))) (.const 0))
  apply no_complement_tracker
  refine ⟨d, fun c ↦ ?_⟩
  obtain ⟨r, hr, hdiv, hdom⟩ := yComb_spec n c
  have hdEval : kleeneOne.app d c =
      ap kleeneOne.app (kleeneOne.app eg r) (Part.some 0) := by
    dsimp only [d]
    rw [PCA.app_lam₁]
    simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
    rw [PCA.ap_eq_of_mem kleeneOne (Part.mem_some eg) hr]
  rw [hdEval]
  by_cases hc : (kleeneOne.app c 0).Dom
  · obtain ⟨egr, hegr, hreal⟩ := heg (x := none) (hdom hc)
    rw [Part.eq_some_iff.mpr hegr, ap_some_some]
    exact iff_of_false (fun h ↦ hginf (hreal.mpr h)) (not_not.mpr hc)
  · obtain ⟨egr, hegr, hreal⟩ := heg (x := some n) (hdiv hc)
    rw [Part.eq_some_iff.mpr hegr, ap_some_some]
    exact iff_of_true (hreal.mp hgn) hc

/-- Primitive recursive helper `checkEvalnFn p` returning `omega` if `evaln j c 0` halts and
`kleeneOne.i` otherwise, where `(c, j) = p.unpair`. -/
private noncomputable def checkEvalnFn (p : ℕ) : ℕ :=
  cond (Nat.Partrec.Code.evaln p.unpair.2 (ofNat Nat.Partrec.Code p.unpair.1) 0).isSome
    omega kleeneOne.i

private theorem primrec_checkEvalnFn : Primrec checkEvalnFn := by
  have hEval : Primrec (fun p : ℕ ↦
      Nat.Partrec.Code.evaln p.unpair.2 (ofNat Nat.Partrec.Code p.unpair.1) 0) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.unpair).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair))).pair
        (Primrec.const 0))
  exact (Primrec.option_isSome.comp hEval).cond (Primrec.const omega) (Primrec.const kleeneOne.i)

private noncomputable def checkEvalnCode : ℕ :=
  encode (Classical.choose (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp primrec_checkEvalnFn.to_comp.partrec)))

private theorem app_checkEvalnCode (c j : ℕ) :
    kleeneOne.app checkEvalnCode (Nat.pair c j) =
      Part.some (cond (Nat.Partrec.Code.evaln j (ofNat Nat.Partrec.Code c) 0).isSome
        omega kleeneOne.i) := by
  rw [kleeneOne_app, checkEvalnCode, ofNat_encode]
  rw [Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp primrec_checkEvalnFn.to_comp.partrec))]
  change Part.some (checkEvalnFn (Nat.pair c j)) = _
  simp only [checkEvalnFn, Nat.unpair_pair]

/-- Primitive recursive helper sending `Nat.pair c j` to `Nat.pair c (j + 1)`. -/
private def stepPairFn (p : ℕ) : ℕ :=
  Nat.pair p.unpair.1 (p.unpair.2 + 1)

private theorem primrec_stepPairFn : Primrec stepPairFn :=
  Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair))

private noncomputable def stepPairCode : ℕ :=
  encode (Classical.choose (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp primrec_stepPairFn.to_comp.partrec)))

private theorem app_stepPairCode (c j : ℕ) :
    kleeneOne.app stepPairCode (Nat.pair c j) = Part.some (Nat.pair c (j + 1)) := by
  rw [kleeneOne_app, stepPairCode, ofNat_encode]
  rw [Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp primrec_stepPairFn.to_comp.partrec))]
  change Part.some (stepPairFn (Nat.pair c j)) = _
  simp only [stepPairFn, Nat.unpair_pair]

/-- Primitive recursive helper sending `c` to `Nat.pair c 0`. -/
private noncomputable def pairZeroCode : ℕ :=
  encode (Nat.Partrec.Code.pair Nat.Partrec.Code.id Nat.Partrec.Code.zero)

private theorem app_pairZeroCode (c : ℕ) :
    kleeneOne.app pairZeroCode c = Part.some (Nat.pair c 0) := by
  rw [kleeneOne_app, pairZeroCode, ofNat_encode]
  simp [Nat.Partrec.Code.eval, Seq.seq, pure, PFun.pure]

/-- Step-indexed stream combinator `stepStreamComb`. -/
private noncomputable def stepStreamComb : ℕ :=
  let tDelay : Term ℕ 3 :=
    .app (.var 0) (.app (.const stepPairCode) (.var 1))
  let tBody : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.const checkEvalnCode) (.var 1)))
      (.app (.app (.const (PCA.lam₃ kleeneOne tDelay)) (.var 0)) (.var 1))
  PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tBody)

private theorem stepStreamComb_unfold (c j : ℕ) :
    ∃ del : ℕ,
      PCA.pair kleeneOne
        (cond (Nat.Partrec.Code.evaln j (ofNat Nat.Partrec.Code c) 0).isSome
          omega kleeneOne.i) del ∈ kleeneOne.app stepStreamComb (Nat.pair c j) ∧
      ∀ u : ℕ, kleeneOne.app del u = kleeneOne.app stepStreamComb (Nat.pair c (j + 1)) := by
  let tDelay : Term ℕ 3 := .app (.var 0) (.app (.const stepPairCode) (.var 1))
  let tBody : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.const checkEvalnCode) (.var 1)))
      (.app (.app (.const (PCA.lam₃ kleeneOne tDelay)) (.var 0)) (.var 1))
  have hdelDom : (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tDelay) stepStreamComb)
      (Part.some (Nat.pair c j))).Dom :=
    PCA.dom_app_lam₃₂ kleeneOne tDelay stepStreamComb (Nat.pair c j)
  let del := (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tDelay) stepStreamComb)
      (Part.some (Nat.pair c j))).get hdelDom
  refine ⟨del, ?_, fun u ↦ ?_⟩
  · change _ ∈ kleeneOne.app (PCA.fixVal kleeneOne (PCA.lam₂ kleeneOne tBody)) (Nat.pair c j)
    rw [app_fixVal_lam₂]
    simp only [tBody, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      ap_some_some]
    exact PCA.mem_ap_pairComb kleeneOne _ del
      (by rw [app_checkEvalnCode]; exact Part.mem_some _) (Part.get_mem hdelDom)
  · dsimp only [del]
    rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
    simp only [tDelay, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      ap_some_some, app_stepPairCode]

/-- Continuity (downward direction / Rice–Shapiro): for every `g : F ⟶ Σ`,
`g none → ∃ n : ℕ, g (some n)`. -/
public theorem rosoliniSigma_continuous_to_finite (g : AsmHom finalCoalg rosoliniSigma) :
    g none → ∃ n : ℕ, g (some n) := by
  intro hginf
  by_contra hno
  push Not at hno
  obtain ⟨eg, heg⟩ := g.tracked
  let d := PCA.lam₁ kleeneOne
    (.app (.app (.const eg)
      (.app (.const stepStreamComb) (.app (.const pairZeroCode) (.var 0)))) (.const 0))
  apply no_complement_tracker
  refine ⟨d, fun c ↦ ?_⟩
  obtain ⟨del0, hr0, _⟩ := stepStreamComb_unfold c 0
  let r0 := PCA.pair kleeneOne
    (cond (Nat.Partrec.Code.evaln 0 (ofNat Nat.Partrec.Code c) 0).isSome
      omega kleeneOne.i) del0
  have hdEval : kleeneOne.app d c =
      ap kleeneOne.app (kleeneOne.app eg r0) (Part.some 0) := by
    dsimp only [d]
    rw [PCA.app_lam₁]
    simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some, app_pairZeroCode]
    rw [PCA.ap_eq_of_mem kleeneOne (Part.mem_some eg) hr0]
  rw [hdEval]
  by_cases hc : (kleeneOne.app c 0).Dom
  · obtain ⟨val, hval⟩ := Part.dom_iff_mem.mp hc
    rw [kleeneOne_app, Nat.Partrec.Code.evaln_complete] at hval
    have hex : ∃ K : ℕ, (Nat.Partrec.Code.evaln K (ofNat Nat.Partrec.Code c) 0).isSome := by
      obtain ⟨K, hK⟩ := hval
      exact ⟨K, Option.isSome_iff_exists.mpr ⟨val, hK⟩⟩
    classical
    let K₀ := Nat.find hex
    have hK₀ : (Nat.Partrec.Code.evaln K₀ (ofNat Nat.Partrec.Code c) 0).isSome = true :=
      Nat.find_spec hex
    have hStepFin : ∀ (diff j : ℕ), j + diff = K₀ →
        ∃ r ∈ kleeneOne.app stepStreamComb (Nat.pair c j), InitRealizes diff r := by
      intro diff
      induction diff with
      | zero =>
        intro j hj
        have hjeq : j = K₀ := by omega
        subst hjeq
        obtain ⟨del, hmem, _⟩ := stepStreamComb_unfold c K₀
        refine ⟨_, hmem, ?_⟩
        rw [hK₀]
        exact ⟨⟨omega, mem_kleeneOne_fst_pair _ _, not_dom_app_omega 0⟩,
          ⟨del, mem_kleeneOne_snd_pair _ _⟩⟩
      | succ diff ih =>
        intro j hj
        have hjlt : j < K₀ := by omega
        have hjFalse : (Nat.Partrec.Code.evaln j (ofNat Nat.Partrec.Code c) 0).isSome = false :=
          Bool.eq_false_iff.mpr (Nat.find_min hex hjlt)
        obtain ⟨del, hmem, hdel⟩ := stepStreamComb_unfold c j
        obtain ⟨r', hr', hdiff⟩ := ih (j + 1) (by omega)
        refine ⟨_, hmem, ?_⟩
        rw [hjFalse]
        exact ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
          ⟨del, mem_kleeneOne_snd_pair _ _, fun u ↦ ⟨r', by rw [hdel u]; exact hr', hdiff⟩⟩⟩
    obtain ⟨rFin, hrFin, hInit⟩ := hStepFin K₀ 0 (Nat.zero_add K₀)
    have hEqR : r0 = rFin := Part.mem_unique hr0 hrFin
    rw [hEqR]
    obtain ⟨egr, hegr, hreal⟩ := heg (x := some K₀) ((finalRealizes_some_iff K₀ rFin).mpr hInit)
    rw [Part.eq_some_iff.mpr hegr, ap_some_some]
    exact iff_of_false (fun h ↦ hno K₀ (hreal.mpr h)) (not_not.mpr hc)
  · have hAllFalse : ∀ j : ℕ,
        (Nat.Partrec.Code.evaln j (ofNat Nat.Partrec.Code c) 0).isSome = false := by
      intro j
      apply Bool.eq_false_iff.mpr
      intro hsome
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      exact hc (Part.dom_iff_mem.mpr ⟨v, by
        rw [kleeneOne_app]
        exact Nat.Partrec.Code.evaln_sound hv⟩)
    have hStepInf : ∀ (m j : ℕ),
        ∃ r ∈ kleeneOne.app stepStreamComb (Nat.pair c j), FinalStep m none r := by
      intro m
      induction m with
      | zero =>
        intro j
        obtain ⟨del, hmem, _⟩ := stepStreamComb_unfold c j
        exact ⟨_, hmem, trivial⟩
      | succ m ih =>
        intro j
        obtain ⟨del, hmem, hdel⟩ := stepStreamComb_unfold c j
        obtain ⟨r', hr', hm'⟩ := ih (j + 1)
        refine ⟨_, hmem, ?_⟩
        rw [hAllFalse j]
        exact ⟨⟨kleeneOne.i, mem_kleeneOne_fst_pair _ _, dom_kleeneOne_i 0⟩,
          ⟨del, mem_kleeneOne_snd_pair _ _, fun u ↦ ⟨r', by rw [hdel u]; exact hr', hm'⟩⟩⟩
    have hRealInf : FinalRealizes none r0 := by
      intro m
      obtain ⟨r', hr', hm'⟩ := hStepInf m 0
      have heq : r0 = r' := Part.mem_unique hr0 hr'
      rwa [heq]
    obtain ⟨egr, hegr, hreal⟩ := heg (x := none) hRealInf
    rw [Part.eq_some_iff.mpr hegr, ap_some_some]
    exact iff_of_true (hreal.mp hginf) hc

/-- One-step truncation combinator `truncStepComb`. -/
private noncomputable def truncStepComb : ℕ :=
  PCA.lam₂ kleeneOne
    (.app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.const (PCA.fst kleeneOne)) (.var 1)))
      (.app (.app (.const (PCA.compComb kleeneOne)) (.var 0))
        (.app (.const (PCA.snd kleeneOne)) (.var 1))))

/-- Code computing `j ↦ t(j)` where `t(0) = const initZeroRealizer` and
`t(j + 1) = truncStepComb ⬝ t(j)`, implemented via `Nat.Partrec.Code.prec`. -/
private noncomputable def truncSeqCode : Nat.Partrec.Code :=
  .comp
    (.prec (.const (PCA.const kleeneOne initZeroRealizer))
      (.comp (ofNat Nat.Partrec.Code truncStepComb) (.comp .right .right)))
    (.pair .zero .id)

private noncomputable def truncSeqIdx : ℕ :=
  encode truncSeqCode

private theorem truncSeq_spec : ∀ (j : ℕ), ∃ tj ∈ kleeneOne.app truncSeqIdx j,
    (∀ (n r : ℕ), FinalRealizes (some n) r →
      ∃ rj ∈ kleeneOne.app tj r, InitRealizes (min n j) rj) ∧
    (∀ (r : ℕ), FinalRealizes none r →
      ∃ rj ∈ kleeneOne.app tj r, InitRealizes j rj) := by
  let cf := Nat.Partrec.Code.const (PCA.const kleeneOne initZeroRealizer)
  let cg := Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code truncStepComb) (.comp .right .right)
  have hApp : ∀ j : ℕ, kleeneOne.app truncSeqIdx j =
      (Nat.Partrec.Code.prec cf cg).eval (Nat.pair 0 j) := by
    intro j
    rw [kleeneOne_app, truncSeqIdx, ofNat_encode]
    simp [truncSeqCode, cf, cg, Nat.Partrec.Code.eval, Seq.seq, pure, PFun.pure]
  intro j
  induction j with
  | zero =>
    refine ⟨PCA.const kleeneOne initZeroRealizer, ?_, ?_, ?_⟩
    · rw [hApp 0, Nat.Partrec.Code.eval_prec_zero]
      simp [cf]
    · intro n r _
      exact ⟨initZeroRealizer, by rw [PCA.app_const]; exact Part.mem_some _,
        by simp [initRealizes_zero_realizer]⟩
    · intro r _
      exact ⟨initZeroRealizer, by rw [PCA.app_const]; exact Part.mem_some _,
        initRealizes_zero_realizer⟩
  | succ j ih =>
    obtain ⟨tj, htj, ihFin, ihInf⟩ := ih
    let tStep : Term ℕ 2 :=
      .app (.app (.const (PCA.pairComb kleeneOne))
        (.app (.const (PCA.fst kleeneOne)) (.var 1)))
        (.app (.app (.const (PCA.compComb kleeneOne)) (.var 0))
          (.app (.const (PCA.snd kleeneOne)) (.var 1)))
    let tj1 := PCA.lam₂App kleeneOne tStep tj
    have htj1Mem : tj1 ∈ kleeneOne.app truncSeqIdx (j + 1) := by
      rw [hApp (j + 1), Nat.Partrec.Code.eval_prec_succ]
      rw [hApp j] at htj
      simp only [Part.bind_eq_bind, Part.mem_bind_iff]
      refine ⟨tj, htj, ?_⟩
      have hcg : cg.eval (Nat.pair 0 (Nat.pair j tj)) = kleeneOne.app truncStepComb tj := by
        rw [kleeneOne_app]
        have hstep : (Nat.Partrec.Code.right.comp Nat.Partrec.Code.right).eval
            (Nat.pair 0 (Nat.pair j tj)) = Part.some tj := by
          apply Part.ext
          intro y
          change y ∈ Part.bind (Part.some (Nat.pair 0 (Nat.pair j tj)).unpair.2)
            (fun n ↦ Part.some n.unpair.2) ↔ _
          simp
        change Part.bind ((Nat.Partrec.Code.right.comp Nat.Partrec.Code.right).eval
          (Nat.pair 0 (Nat.pair j tj))) (fun k ↦ (ofNat Nat.Partrec.Code truncStepComb).eval k) = _
        rw [hstep]
        apply Part.ext
        intro y
        rw [Part.mem_bind_iff]
        simp
      rw [hcg, truncStepComb, PCA.app_lam₂_eq_some]
      exact Part.mem_some _
    refine ⟨tj1, htj1Mem, ?_, ?_⟩
    · intro n r hr
      rw [finalRealizes_some_iff] at hr
      cases n with
      | zero =>
        obtain ⟨⟨e₁, he₁, hdiv⟩, ⟨e₂, he₂⟩⟩ := hr
        refine ⟨PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne tj e₂), ?_, ?_⟩
        · dsimp only [tj1]
          rw [PCA.app_lam₂App]
          simp only [tStep, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
            Matrix.cons_val_one, ap_some_some]
          exact PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne tj e₂) he₁
            (mem_kleeneOne_compComb_left tj e₂ he₂)
        · simp only [Nat.zero_min]
          exact ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, hdiv⟩,
            ⟨PCA.compVal kleeneOne tj e₂, mem_kleeneOne_snd_pair _ _⟩⟩
      | succ n =>
        obtain ⟨⟨e₁, he₁, hdom⟩, ⟨e₂, he₂, hpred⟩⟩ := hr
        refine ⟨PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne tj e₂), ?_, ?_⟩
        · dsimp only [tj1]
          rw [PCA.app_lam₂App]
          simp only [tStep, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
            Matrix.cons_val_one, ap_some_some]
          exact PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne tj e₂) he₁
            (mem_kleeneOne_compComb_left tj e₂ he₂)
        · simp only [Nat.succ_min_succ]
          refine ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, hdom⟩,
            ⟨PCA.compVal kleeneOne tj e₂, mem_kleeneOne_snd_pair _ _, fun u ↦ ?_⟩⟩
          obtain ⟨b, hb, hbn⟩ := hpred u
          obtain ⟨rj, hrj, hmin⟩ := ihFin n b ((finalRealizes_some_iff n b).mpr hbn)
          refine ⟨rj, ?_, hmin⟩
          rw [PCA.app_compVal]
          exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some tj) hb hrj
    · intro r hr
      rw [finalRealizes_none_iff] at hr
      obtain ⟨⟨e₁, he₁, hdom⟩, ⟨e₂, he₂, hpred⟩⟩ := hr
      refine ⟨PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne tj e₂), ?_, ?_⟩
      · dsimp only [tj1]
        rw [PCA.app_lam₂App]
        simp only [tStep, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero,
          Matrix.cons_val_one, ap_some_some]
        exact PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne tj e₂) he₁
          (mem_kleeneOne_compComb_left tj e₂ he₂)
      · refine ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, hdom⟩,
          ⟨PCA.compVal kleeneOne tj e₂, mem_kleeneOne_snd_pair _ _, fun u ↦ ?_⟩⟩
        obtain ⟨b, hb, hbn⟩ := hpred u
        obtain ⟨rj, hrj, hj⟩ := ihInf b hbn
        refine ⟨rj, ?_, hj⟩
        rw [PCA.app_compVal]
        exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some tj) hb hrj

/-- Step-bounded dovetailing probe for `ext_Σ`. -/
private noncomputable def dovetailProbe (p m : ℕ) : Option ℕ :=
  let ef := p.unpair.1
  let r := p.unpair.2
  let s := m.unpair.1
  let j := m.unpair.2
  (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code truncSeqIdx) j).bind fun tj ↦
  (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code tj) r).bind fun rj ↦
  (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code ef) rj).bind fun efrj ↦
  Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code efrj) 0

private theorem primrec₂_dovetailProbe : Primrec₂ dovetailProbe := by
  have h1 : Primrec (fun q : ℕ × ℕ ↦
      Nat.Partrec.Code.evaln q.2.unpair.1 (ofNat Nat.Partrec.Code truncSeqIdx) q.2.unpair.2) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
        (Primrec.const (ofNat Nat.Partrec.Code truncSeqIdx))).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have h2 : Primrec₂ (fun (q : ℕ × ℕ) (tj : ℕ) ↦
      Nat.Partrec.Code.evaln q.2.unpair.1 (ofNat Nat.Partrec.Code tj) q.1.unpair.2) :=
    Primrec₂.mk <| Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)).pair
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))
  have h3 : Primrec₂ (fun (q : (ℕ × ℕ) × ℕ) (rj : ℕ) ↦
      Nat.Partrec.Code.evaln q.1.2.unpair.1 (ofNat Nat.Partrec.Code q.1.1.unpair.1) rj) :=
    Primrec₂.mk <| Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp
          (Primrec.fst.comp (Primrec.unpair.comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))).pair
        Primrec.snd)
  have h4 : Primrec₂ (fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (efrj : ℕ) ↦
      Nat.Partrec.Code.evaln q.1.1.2.unpair.1 (ofNat Nat.Partrec.Code efrj) 0) :=
    Primrec₂.mk <| Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)).pair
        (Primrec.const 0))
  refine Primrec₂.mk ?_
  have hBind3 : Primrec (fun a : ((ℕ × ℕ) × ℕ) × ℕ ↦
      (Nat.Partrec.Code.evaln a.1.1.2.unpair.1 (ofNat Nat.Partrec.Code a.1.1.1.unpair.1) a.2).bind
        fun efrj ↦ Nat.Partrec.Code.evaln a.1.1.2.unpair.1 (ofNat Nat.Partrec.Code efrj) 0) :=
    Primrec.option_bind h3 h4
  have hBind2 : Primrec (fun a : (ℕ × ℕ) × ℕ ↦
      (Nat.Partrec.Code.evaln a.1.2.unpair.1 (ofNat Nat.Partrec.Code a.2) a.1.1.unpair.2).bind
        fun rj ↦
        (Nat.Partrec.Code.evaln a.1.2.unpair.1 (ofNat Nat.Partrec.Code a.1.1.unpair.1) rj).bind
          fun efrj ↦ Nat.Partrec.Code.evaln a.1.2.unpair.1 (ofNat Nat.Partrec.Code efrj) 0) :=
    Primrec.option_bind h2 (Primrec₂.mk hBind3)
  exact Primrec.option_bind h1 (Primrec₂.mk hBind2)

private noncomputable def dovetailSearchCode : ℕ :=
  encode (Classical.choose (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.rfindOpt primrec₂_dovetailProbe.to_comp))))

private theorem dom_app_dovetailSearchCode (ef r : ℕ) :
    (kleeneOne.app dovetailSearchCode (Nat.pair ef r)).Dom ↔
      ∃ j tj rj efrj w : ℕ,
        tj ∈ kleeneOne.app truncSeqIdx j ∧
        rj ∈ kleeneOne.app tj r ∧
        efrj ∈ kleeneOne.app ef rj ∧
        w ∈ kleeneOne.app efrj 0 := by
  rw [kleeneOne_app, dovetailSearchCode, ofNat_encode]
  rw [Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.rfindOpt primrec₂_dovetailProbe.to_comp)))]
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨m, w, hw⟩
    simp only [dovetailProbe, Nat.unpair_pair, Option.mem_def, Option.bind_eq_some_iff] at hw
    rcases hw with ⟨tj, htj, rj, hrj, efrj, hefrj, hw0⟩
    exact ⟨m.unpair.2, tj, rj, efrj, w,
      by rw [kleeneOne_app]; exact Nat.Partrec.Code.evaln_sound htj,
      by rw [kleeneOne_app]; exact Nat.Partrec.Code.evaln_sound hrj,
      by rw [kleeneOne_app]; exact Nat.Partrec.Code.evaln_sound hefrj,
      by rw [kleeneOne_app]; exact Nat.Partrec.Code.evaln_sound hw0⟩
  · rintro ⟨j, tj, rj, efrj, w, htj, hrj, hefrj, hw0⟩
    rw [kleeneOne_app, Nat.Partrec.Code.evaln_complete] at htj hrj hefrj hw0
    obtain ⟨s₁, hs₁⟩ := htj
    obtain ⟨s₂, hs₂⟩ := hrj
    obtain ⟨s₃, hs₃⟩ := hefrj
    obtain ⟨s₄, hs₄⟩ := hw0
    let s := max (max s₁ s₂) (max s₃ s₄)
    refine ⟨Nat.pair s j, w, ?_⟩
    simp only [dovetailProbe, Nat.unpair_pair, Option.mem_def, Option.bind_eq_some_iff]
    refine ⟨tj, Nat.Partrec.Code.evaln_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hs₁,
      rj, Nat.Partrec.Code.evaln_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hs₂,
      efrj, Nat.Partrec.Code.evaln_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hs₃,
      Nat.Partrec.Code.evaln_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hs₄⟩

/-- Primitive recursive code for `a ↦ (b ↦ Nat.pair a b)` via currying `Code.id`. -/
private noncomputable def natPairCode : ℕ :=
  encode (Classical.choose (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp
      ((Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp
        (Primrec.const Nat.Partrec.Code.id) Primrec.id)).to_comp.partrec))))

private theorem app_natPairCode (a b : ℕ) :
    ∃ p ∈ kleeneOne.app natPairCode a, kleeneOne.app p b = Part.some (Nat.pair a b) := by
  refine ⟨encode (Nat.Partrec.Code.curry Nat.Partrec.Code.id a), ?_, ?_⟩
  · rw [kleeneOne_app, natPairCode, ofNat_encode]
    rw [Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
      (Partrec.nat_iff.mp
        ((Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp
          (Primrec.const Nat.Partrec.Code.id) Primrec.id)).to_comp.partrec)))]
    exact Part.mem_some _
  · rw [kleeneOne_app, ofNat_encode, Nat.Partrec.Code.eval_curry, Nat.Partrec.Code.eval_id]

/-- **Completeness of the Rosolini dominance `Σ`** (`rosoliniSigma_completeData`):
explicit tracked inverse `ext_Σ : (I → Σ) ⟶ (F → Σ)` to `asmPrecomp iota`. -/
public noncomputable def rosoliniSigma_completeData : CompleteData rosoliniSigma := by
  let tExt : Term ℕ 3 :=
    .app (.const dovetailSearchCode)
      (.app (.app (.const natPairCode) (.var 0)) (.var 1))
  let extCode := PCA.lam₃ kleeneOne tExt
  let extFn (f : AsmHom initAlg rosoliniSigma) : Option ℕ → Prop
    | some n => f n
    | none => ∃ n : ℕ, f n
  have hextSpec : ∀ (f : AsmHom initAlg rosoliniSigma) (ef : ℕ), Tracks ef f.toFun →
      ∀ (x : Option ℕ) (r : ℕ), FinalRealizes x r →
        let outCode := (ap kleeneOne.app (kleeneOne.app extCode ef) (Part.some r)).get
          (PCA.dom_app_lam₃₂ kleeneOne tExt ef r)
        extFn f x ↔ (kleeneOne.app outCode 0).Dom := by
    intro f ef hef x r hr outCode
    have hout : kleeneOne.app outCode 0 = kleeneOne.app dovetailSearchCode (Nat.pair ef r) := by
      dsimp only [outCode, extCode]
      rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
      simp only [tExt, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        ap_some_some]
      obtain ⟨p, hp, hpb⟩ := app_natPairCode ef r
      rw [PCA.ap_eq_of_mem kleeneOne (Part.mem_some _) (by
        rw [Part.eq_some_iff.mpr hp, ap_some_some, hpb]
        exact Part.mem_some _)]
    rw [hout, dom_app_dovetailSearchCode]
    cases x with
    | some n =>
      constructor
      · intro hfn
        obtain ⟨tj, htj, hFin, _⟩ := truncSeq_spec n
        obtain ⟨rj, hrj, hInit⟩ := hFin n r hr
        rw [min_self] at hInit
        obtain ⟨efrj, hefrj, hReal⟩ := hef hInit
        obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp (hReal.mp hfn)
        exact ⟨n, tj, rj, efrj, w, htj, hrj, hefrj, hw⟩
      · rintro ⟨j, tj, rj, efrj, w, htj, hrj, hefrj, hw⟩
        obtain ⟨tj', htj', hFin, _⟩ := truncSeq_spec j
        rw [Part.mem_unique htj htj'] at hrj
        obtain ⟨rj', hrj', hInit⟩ := hFin n r hr
        rw [Part.mem_unique hrj hrj'] at hefrj
        obtain ⟨efrj', hefrj', hReal⟩ := hef hInit
        rw [Part.mem_unique hefrj hefrj'] at hw
        have hfMin : f (min n j) := hReal.mpr (Part.dom_iff_mem.mpr ⟨w, hw⟩)
        exact rosoliniSigma_monotone_le f (Nat.min_le_left n j) hfMin
    | none =>
      constructor
      · rintro ⟨j, hfj⟩
        obtain ⟨tj, htj, _, hInf⟩ := truncSeq_spec j
        obtain ⟨rj, hrj, hInit⟩ := hInf r hr
        obtain ⟨efrj, hefrj, hReal⟩ := hef hInit
        obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp (hReal.mp hfj)
        exact ⟨j, tj, rj, efrj, w, htj, hrj, hefrj, hw⟩
      · rintro ⟨j, tj, rj, efrj, w, htj, hrj, hefrj, hw⟩
        obtain ⟨tj', htj', _, hInf⟩ := truncSeq_spec j
        rw [Part.mem_unique htj htj'] at hrj
        obtain ⟨rj', hrj', hInit⟩ := hInf r hr
        rw [Part.mem_unique hrj hrj'] at hefrj
        obtain ⟨efrj', hefrj', hReal⟩ := hef hInit
        rw [Part.mem_unique hefrj hefrj'] at hw
        exact ⟨j, hReal.mpr (Part.dom_iff_mem.mpr ⟨w, hw⟩)⟩
  let extHom : AsmHom (asmArrow initAlg rosoliniSigma) (asmArrow finalCoalg rosoliniSigma) :=
    { toFun := fun f ↦
        { toFun := extFn f
          tracked := by
            obtain ⟨ef, hef⟩ := f.tracked
            have hdom : (kleeneOne.app extCode ef).Dom := dom_lam₃₁ tExt ef
            refine ⟨(kleeneOne.app extCode ef).get hdom, fun x r hr ↦ ?_⟩
            let outCode := (ap kleeneOne.app (kleeneOne.app extCode ef) (Part.some r)).get
              (PCA.dom_app_lam₃₂ kleeneOne tExt ef r)
            refine ⟨outCode, ?_, hextSpec f ef hef x r hr⟩
            rw [app_get_eq_ap kleeneOne.app]
            exact Part.get_mem (PCA.dom_app_lam₃₂ kleeneOne tExt ef r) }
      tracked := by
        refine ⟨extCode, fun f ef hef ↦ ?_⟩
        have hdom : (kleeneOne.app extCode ef).Dom := dom_lam₃₁ tExt ef
        refine ⟨(kleeneOne.app extCode ef).get hdom, Part.get_mem hdom, fun x r hr ↦ ?_⟩
        let outCode := (ap kleeneOne.app (kleeneOne.app extCode ef) (Part.some r)).get
          (PCA.dom_app_lam₃₂ kleeneOne tExt ef r)
        refine ⟨outCode, ?_, hextSpec f ef hef x r hr⟩
        rw [app_get_eq_ap kleeneOne.app]
        exact Part.get_mem (PCA.dom_app_lam₃₂ kleeneOne tExt ef r) }
  refine ⟨extHom, ?_, ?_⟩
  · intro f
    apply AsmHom.ext
    funext n
    rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply, iota_apply]
    rfl
  · intro g
    apply AsmHom.ext
    funext x
    cases x with
    | some n =>
      change (asmPrecomp iota g) n = g (some n)
      rw [asmPrecomp_apply, AsmHom.comp_apply, iota_apply]
    | none =>
      change (∃ n : ℕ, (asmPrecomp iota g) n) = g none
      apply propext
      constructor
      · rintro ⟨n, hn⟩
        rw [asmPrecomp_apply, AsmHom.comp_apply, iota_apply] at hn
        exact rosoliniSigma_continuous_of_finite g n hn
      · intro hinf
        obtain ⟨n, hn⟩ := rosoliniSigma_continuous_to_finite g hinf
        exact ⟨n, by rw [asmPrecomp_apply, AsmHom.comp_apply, iota_apply]; exact hn⟩

/-- The Rosolini dominance `rosoliniSigma` (`Σ`) is complete. -/
public theorem rosoliniSigma_isComplete : IsComplete rosoliniSigma :=
  ⟨rosoliniSigma_completeData⟩

end Papers.arxiv_2210_00758
