module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, Kumar Sankar Ray, Prakash
   Chandra Mali, "Coalgebraic Fuzzy geometric logic", arXiv:2205.13387,
   https://arxiv.org/abs/2205.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13387.CoalgebraicLogic
public import Mathlib.Logic.Small.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Small.Basic
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Final Models, Disproof of Unqualified Existence, and Modal–Behavioural Equivalence

This module formalizes Section 4 (Final model) of Litan Kumar Das, Kumar Sankar Ray, and
Prakash Chandra Mali, *Coalgebraic Fuzzy geometric logic* (`arXiv:2205.13387`, `main.tex`
lines 477–617).

## Main definitions

* `RelFormulaEquiv`, `RelFormulaFrame`, `relSpace`: formula equivalence and the Lindenbaum–Tarski
  frame `E` relative to any set-indexed family of sober models (`main.tex` Definition `\label{p11}`
  and Proposition `\label{p13}`).
* `relEvalMap`, `relXiHom`, `relPhi`, `relCanonicalModel`: the canonical continuous map `f̃`,
  the `G`-algebra morphism `ξ : G(E) → E`, the coalgebra map `φ = η_{TF}⁻¹ ∘ PT(ξ)`, and the
  canonical sober model `(F, φ, V_F)` (`main.tex` Definitions `\label{p14}`).
* `GlobalFormulaEquiv`, `GlobalFormulaQuotient`, `finalModel`: global formula equivalence across
  all models in `FMOD(T)` and the final model under the necessary and sufficient smallness
  condition `Small.{u} (GlobalFormulaQuotient T sig Φ)`.

## Main results

* `RelFormulaFrame.instFrame`: **Proposition 3** (`main.tex` Proposition `\label{p13}`), the
  quotient of formulas forms a frame.
* `relXi_well_defined`: **Lemma 1** (`main.tex` Lemma `\label{wf}`), well-definedness of `ξ`.
* `relEvalMapHom`: **Proposition 4** (`main.tex` Proposition `\label{19}`), `f̃` is a morphism in
  `FMOD(T)`.
* `finalModel_isTerminal` & `hasFinalModel_iff_small`: sharp repair of **Theorem 2**:
  `FMOD(T)` has a final model if and only if `Small.{u} (GlobalFormulaQuotient T sig Φ)`, in which
  case `finalModel` is terminal (see `FreeFrameCounterexample.lean` for the disproof of the
  unqualified statement).
* `modalEquiv_implies_behavEquiv` & `modalEquiv_iff_behavEquiv`: **Theorem 3** (`main.tex`
  Theorem `\label{MB}` and following Remark), proved unconditionally for every endofunctor `T`
  on **SFuzzy-Top** with a characteristic signature, without any smallness hypothesis.
-/

public section

namespace Papers.arxiv_2205_13387

open CategoryTheory unitInterval

universe u

/-! ### Relative Lindenbaum–Tarski frame (`main.tex` Def `\label{p11}`, Prop `\label{p13}`) -/

section RelativeCanonical

variable {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}

/-- Formula equivalence relative to a set-indexed family `fam : ι → SoberModel T Φ`
(`main.tex` Definition `\label{p11}` specialized to a single model when `ι = PUnit`). -/
@[expose]
public def RelFormulaEquiv {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (α β : Formula Φ sig.Op sig.arity) : Prop :=
  ∀ i : ι, (fam i).eval sig α = (fam i).eval sig β

/-- A sober model `B` is covered by `fam` if formulas equivalent on `fam` have identical
semantics on `B`. -/
@[expose]
public def IsCoveredBy {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (B : SoberModel T Φ) : Prop :=
  ∀ α β : Formula Φ sig.Op sig.arity,
    RelFormulaEquiv fam sig α β → B.eval sig α = B.eval sig β

theorem isCoveredBy_of_mem {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (i : ι) : IsCoveredBy fam sig (fam i) :=
  fun _ _ h ↦ h i

/-- The Lindenbaum–Tarski quotient `E` of **FGML(Σ)** relative to `fam`, represented faithfully
in `Type u` as the image of `eval` inside `∀ i, FuzzyOpens (fam i).carrier.obj`. -/
@[ext]
public structure RelFormulaFrame {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) : Type u where
  /-- Tuple of fuzzy open interpretations `(⟦α⟧_{fam i})_{i ∈ ι}`. -/
  evalTuple : ∀ i : ι, FuzzyOpens (fam i).carrier.obj
  /-- Witness that `evalTuple` is realized by some formula `α ∈ FGML(Σ)`. -/
  exists_formula : ∃ α : Formula Φ sig.Op sig.arity, ∀ i, (fam i).eval sig α = evalTuple i

namespace RelFormulaFrame

/-- Equivalence class `[α]` of a formula `α` in `RelFormulaFrame fam sig`. -/
@[expose]
public noncomputable def mkClass {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (α : Formula Φ sig.Op sig.arity) :
    RelFormulaFrame fam sig :=
  ⟨fun i ↦ (fam i).eval sig α, ⟨α, fun _ ↦ rfl⟩⟩

theorem mkClass_eq_iff {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (α β : Formula Φ sig.Op sig.arity) :
    mkClass fam sig α = mkClass fam sig β ↔ RelFormulaEquiv fam sig α β := by
  constructor
  · intro h i
    exact congrFun (congrArg RelFormulaFrame.evalTuple h) i
  · intro h
    exact RelFormulaFrame.ext (funext h)

/-- Choose a representative formula for an element of `RelFormulaFrame fam sig`. -/
public noncomputable def rep {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (x : RelFormulaFrame fam sig) :
    Formula Φ sig.Op sig.arity :=
  x.exists_formula.choose

theorem eval_rep {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (x : RelFormulaFrame fam sig) (i : ι) :
    (fam i).eval sig x.rep = x.evalTuple i :=
  x.exists_formula.choose_spec i

@[simp]
theorem mkClass_rep {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (x : RelFormulaFrame fam sig) :
    mkClass fam sig x.rep = x :=
  RelFormulaFrame.ext (funext x.eval_rep)

/-- Complete lattice structure on `RelFormulaFrame fam sig`. -/
public noncomputable instance instCompleteLattice {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) : CompleteLattice (RelFormulaFrame fam sig) where
  le x y := ∀ i, x.evalTuple i ≤ y.evalTuple i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i := le_trans (h₁ i) (h₂ i)
  le_antisymm _ _ h₁ h₂ := RelFormulaFrame.ext (funext fun i ↦ le_antisymm (h₁ i) (h₂ i))
  sup x y :=
    { evalTuple := fun i ↦ x.evalTuple i ⊔ y.evalTuple i
      exists_formula := by
        refine ⟨.iSup (fun b : ULift.{u} Bool ↦ if b.down then x.rep else y.rep), fun i ↦ ?_⟩
        rw [SoberModel.eval_iSup]
        apply le_antisymm
        · refine iSup_le fun b ↦ ?_
          cases b with
          | up b =>
            cases b
            · simp [eval_rep]
            · simp [eval_rep]
        · refine sup_le ?_ ?_
          · exact le_trans (le_of_eq (eval_rep x i).symm)
              (le_iSup (fun b : ULift.{u} Bool ↦ (fam i).eval sig (if b.down then x.rep else y.rep))
                ⟨true⟩)
          · exact le_trans (le_of_eq (eval_rep y i).symm)
              (le_iSup (fun b : ULift.{u} Bool ↦ (fam i).eval sig (if b.down then x.rep else y.rep))
                ⟨false⟩) }
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ i := sup_le (h₁ i) (h₂ i)
  inf x y :=
    { evalTuple := fun i ↦ x.evalTuple i ⊓ y.evalTuple i
      exists_formula := ⟨.inf x.rep y.rep, fun i ↦ by simp [eval_rep]⟩ }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ i := le_inf (h₁ i) (h₂ i)
  top :=
    { evalTuple := fun _ ↦ ⊤
      exists_formula := ⟨.top, fun _ ↦ rfl⟩ }
  le_top _ _ := le_top
  bot :=
    { evalTuple := fun _ ↦ ⊥
      exists_formula := ⟨Formula.bot, fun i ↦ SoberModel.eval_bot sig (fam i)⟩ }
  bot_le _ _ := bot_le
  sSup S :=
    { evalTuple := fun i ↦ ⨆ x : S, x.1.evalTuple i
      exists_formula := ⟨.iSup (fun x : S ↦ x.1.rep), fun i ↦ by
        simp only [SoberModel.eval_iSup, eval_rep]⟩ }
  isLUB_sSup S := by
    constructor
    · intro x hx i
      exact le_iSup (fun y : S ↦ y.1.evalTuple i) ⟨x, hx⟩
    · intro y hy i
      exact iSup_le fun x ↦ hy x.2 i
  sInf S :=
    { evalTuple := fun i ↦ ⨆ x : { u : RelFormulaFrame fam sig | ∀ v ∈ S, ∀ j,
        u.evalTuple j ≤ v.evalTuple j }, x.1.evalTuple i
      exists_formula := ⟨.iSup (fun x : { u : RelFormulaFrame fam sig | ∀ v ∈ S, ∀ j,
        u.evalTuple j ≤ v.evalTuple j } ↦ x.1.rep), fun i ↦ by
        simp only [SoberModel.eval_iSup, eval_rep]⟩ }
  isGLB_sInf S := by
    constructor
    · intro v hv i
      exact iSup_le fun x ↦ x.2 v hv i
    · intro w hw i
      exact le_iSup (fun x : { u : RelFormulaFrame fam sig | ∀ v ∈ S, ∀ j,
        u.evalTuple j ≤ v.evalTuple j } ↦ x.1.evalTuple i) ⟨w, hw⟩

theorem le_def {ι : Type u} {fam : ι → SoberModel T Φ} {sig : SoberModalSignature T}
    {x y : RelFormulaFrame fam sig} : x ≤ y ↔ ∀ i, x.evalTuple i ≤ y.evalTuple i := Iff.rfl

@[simp]
theorem evalTuple_top {ι : Type u} {fam : ι → SoberModel T Φ} {sig : SoberModalSignature T}
    (i : ι) : (⊤ : RelFormulaFrame fam sig).evalTuple i = ⊤ := rfl

@[simp]
theorem evalTuple_bot {ι : Type u} {fam : ι → SoberModel T Φ} {sig : SoberModalSignature T}
    (i : ι) : (⊥ : RelFormulaFrame fam sig).evalTuple i = ⊥ := rfl

@[simp]
theorem evalTuple_inf {ι : Type u} {fam : ι → SoberModel T Φ} {sig : SoberModalSignature T}
    (x y : RelFormulaFrame fam sig) (i : ι) :
    (x ⊓ y).evalTuple i = x.evalTuple i ⊓ y.evalTuple i := rfl

@[simp]
theorem evalTuple_sSup {ι : Type u} {fam : ι → SoberModel T Φ} {sig : SoberModalSignature T}
    (S : Set (RelFormulaFrame fam sig)) (i : ι) :
    (sSup S).evalTuple i = ⨆ x : S, x.1.evalTuple i := rfl

theorem evalTuple_iSup {ι : Type u} {fam : ι → SoberModel T Φ} {sig : SoberModalSignature T}
    {κ : Sort*} (f : κ → RelFormulaFrame fam sig) (i : ι) :
    (⨆ k, f k).evalTuple i = ⨆ k, (f k).evalTuple i := by
  change (⨆ x : Set.range f, x.1.evalTuple i) = ⨆ k, (f k).evalTuple i
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    rcases x.2 with ⟨k, hk⟩
    rw [← hk]
    exact le_iSup (fun k ↦ (f k).evalTuple i) k
  · refine iSup_le fun k ↦ ?_
    exact le_iSup (fun x : Set.range f ↦ x.1.evalTuple i) ⟨f k, ⟨k, rfl⟩⟩

theorem evalTuple_finset_inf {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} {α : Type*} (F : Finset α)
    (f : α → RelFormulaFrame fam sig) (i : ι) :
    (F.inf f).evalTuple i = F.inf (fun a ↦ (f a).evalTuple i) := by
  classical
  refine Finset.induction_on F (by simp) (fun a s _ ih ↦ ?_)
  simp [Finset.inf_insert, ih]

@[simp]
theorem mkClass_top {ι : Type u} (fam : ι → SoberModel T Φ) (sig : SoberModalSignature T) :
    mkClass fam sig .top = ⊤ :=
  RelFormulaFrame.ext rfl

@[simp]
theorem mkClass_inf {ι : Type u} (fam : ι → SoberModel T Φ) (sig : SoberModalSignature T)
    (α β : Formula Φ sig.Op sig.arity) :
    mkClass fam sig (.inf α β) = mkClass fam sig α ⊓ mkClass fam sig β :=
  RelFormulaFrame.ext rfl

@[simp]
theorem mkClass_iSup {ι : Type u} (fam : ι → SoberModel T Φ) (sig : SoberModalSignature T)
    {J : Type u} (f : J → Formula Φ sig.Op sig.arity) :
    mkClass fam sig (.iSup f) = ⨆ j, mkClass fam sig (f j) := by
  apply RelFormulaFrame.ext
  funext i
  rw [evalTuple_iSup]
  rfl

/-- **Proposition 3** (`main.tex` Proposition `\label{p13}`, lines 494–500): the equivalence-class
poset `E` of formulas is a frame. -/
public noncomputable instance instFrame {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) : Order.Frame (RelFormulaFrame fam sig) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun x S i ↦ by
        rw [evalTuple_inf, evalTuple_sSup, inf_iSup_eq]
        refine iSup_le fun y ↦ ?_
        have hle : x ⊓ y.1 ≤ ⨆ z ∈ S, x ⊓ z := le_iSup₂_of_le y.1 y.2 le_rfl
        exact hle i }

end RelFormulaFrame

/-- The frame `E` as an object of `Frm.{u}`. -/
public noncomputable abbrev relFrm {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) : Frm.{u} :=
  Frm.of (RelFormulaFrame fam sig)

/-- The sober fuzzy topological space `F = PT(E)` (`main.tex` Definition `\label{p14}`). -/
public noncomputable abbrev relSpace {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) : SFuzzyTop.{u} :=
  ⟨ptsFuzzyTop (relFrm fam sig), ptsFuzzyTop_isSober (relFrm fam sig)⟩

/-! ### Evaluation map `f̃ : B → PT(E)` (`main.tex` Def `\label{p14}`, Note `\label{nt-1}`) -/

/-- Evaluation of an equivalence class `x ∈ E` in any model `B` covered by `fam`. -/
public noncomputable def evalClass {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (B : SoberModel T Φ)
    (x : RelFormulaFrame fam sig) : FuzzyOpens B.carrier.obj :=
  B.eval sig x.rep

theorem evalClass_mkClass {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} {B : SoberModel T Φ}
    (hCov : IsCoveredBy fam sig B) (α : Formula Φ sig.Op sig.arity) :
    evalClass B (RelFormulaFrame.mkClass fam sig α) = B.eval sig α := by
  apply hCov
  intro i
  exact (RelFormulaFrame.mkClass fam sig α).eval_rep i

/-- Frame homomorphism `h_b : E → [0, 1]` given by `h_b([α]) = gr(b ⊨ α)`
(`main.tex` Definition `\label{p14}`). -/
@[expose]
public noncomputable def relEvalPoint {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (B : SoberModel T Φ) (hCov : IsCoveredBy fam sig B)
    (b : B.carrier.obj) : FrameHom (relFrm fam sig) I where
  toFun x := (evalClass B x).val b
  map_inf' x y := by
    have hxy : x ⊓ y = RelFormulaFrame.mkClass fam sig (.inf x.rep y.rep) := by
      rw [RelFormulaFrame.mkClass_inf, RelFormulaFrame.mkClass_rep, RelFormulaFrame.mkClass_rep]
    rw [hxy, evalClass_mkClass hCov, SoberModel.eval_inf]
    rfl
  map_top' := by
    rw [← RelFormulaFrame.mkClass_top fam sig, evalClass_mkClass hCov]
    rfl
  map_sSup' S := by
    have hS : sSup S = RelFormulaFrame.mkClass fam sig (.iSup fun x : S ↦ x.1.rep) := by
      rw [RelFormulaFrame.mkClass_iSup]
      apply RelFormulaFrame.ext
      funext i
      rw [RelFormulaFrame.evalTuple_sSup, RelFormulaFrame.evalTuple_iSup]
      refine iSup_congr fun x ↦ (x.1.eval_rep i).symm
    rw [hS, evalClass_mkClass hCov, SoberModel.eval_iSup]
    change (⨆ x : S, B.eval sig x.1.rep).val b = sSup ((fun x ↦ (evalClass B x).val b) '' S)
    rw [FuzzyOpens.val_iSup, iSup_apply]
    apply le_antisymm
    · refine iSup_le fun x ↦ le_sSup ⟨x.1, x.2, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_iSup (fun y : S ↦ (B.eval sig y.1.rep).val b) ⟨x, hx⟩

/-- The fuzzy continuous mapping `f̃ : B ⟶ PT(E)` (`main.tex` Definition `\label{p14}` and
Note `\label{nt-1}` / `\label{pp14}`, lines 502–513). -/
@[expose]
public noncomputable def relEvalMap {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (B : SoberModel T Φ) (hCov : IsCoveredBy fam sig B) :
    B.carrier ⟶ relSpace fam sig :=
  ObjectProperty.homMk
    { toFun := relEvalPoint B hCov
      continuous := by
        rintro _ ⟨x, rfl⟩
        exact (evalClass B x).isOpen }

/-- Note `\label{nt-1}` (`main.tex` lines 506–513): `f̃⁻¹(Ψ([α])) = ⟦α⟧_B`. -/
theorem relEvalMap_preimage_psi {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (B : SoberModel T Φ) (hCov : IsCoveredBy fam sig B)
    (α : Formula Φ sig.Op sig.arity) :
    (relEvalMap B hCov).hom.frameHom (psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig α))
      = B.eval sig α := by
  apply FuzzyOpens.ext
  funext b
  exact congrArg (fun u : FuzzyOpens B.carrier.obj ↦ u.val b) (evalClass_mkClass hCov α)

theorem relEvalMap_preimage_psi_class {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (B : SoberModel T Φ) (hCov : IsCoveredBy fam sig B)
    (x : RelFormulaFrame fam sig) :
    (relEvalMap B hCov).hom.frameHom (psiOpen (relFrm fam sig) x) = evalClass B x :=
  FuzzyOpens.ext rfl

/-! ### Lemma 1 and `G`-algebra morphism `ξ : G(E) → E` (`main.tex` lines 515–538) -/

/-- **Lemma 1** (`main.tex` Lemma `\label{wf}`, lines 521–537): if two arbitrary joins of finite
meets of modal generators are equal in `G(E) = P(T(PT(E)))`, then the corresponding modal
formulas have identical semantics in every model `B` covered by `fam` (and in particular are
equivalent relative to `fam`). -/
theorem relXi_well_defined {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T}
    {Λ₁ Λ₂ : Type u} {m₁ : Λ₁ → ℕ} {m₂ : Λ₂ → ℕ}
    (op₁ : ∀ i : Λ₁, Fin (m₁ i) → sig.Op)
    (α₁ : ∀ (i : Λ₁) (j : Fin (m₁ i)), Fin (sig.arity (op₁ i j)) → Formula Φ sig.Op sig.arity)
    (op₂ : ∀ r : Λ₂, Fin (m₂ r) → sig.Op)
    (α₂ : ∀ (r : Λ₂) (s : Fin (m₂ r)), Fin (sig.arity (op₂ r s)) → Formula Φ sig.Op sig.arity)
    (heq :
      (⨆ i : Λ₁, ⨅ j : Fin (m₁ i),
          (sig.lifting (op₁ i j)).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig (α₁ i j k)))) =
      (⨆ r : Λ₂, ⨅ s : Fin (m₂ r),
          (sig.lifting (op₂ r s)).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig (α₂ r s k)))))
    (B : SoberModel T Φ) (hCov : IsCoveredBy fam sig B) :
    B.eval sig (.iSup fun i : Λ₁ ↦ Formula.finInf fun j : Fin (m₁ i) ↦
        .modal (op₁ i j) (α₁ i j)) =
    B.eval sig (.iSup fun r : Λ₂ ↦ Formula.finInf fun s : Fin (m₂ r) ↦
        .modal (op₂ r s) (α₂ r s)) := by
  have hpre := congrArg (T.map (relEvalMap B hCov)).hom.frameHom heq
  have map_fin_iInf : ∀ {X Y : FuzzyTop.{u}} (f : X ⟶ Y) {m : ℕ} (u : Fin m → FuzzyOpens Y),
      f.frameHom (⨅ j : Fin m, u j) = ⨅ j : Fin m, f.frameHom (u j) := by
    intro X Y f m
    induction m with
    | zero =>
        intro u
        have h₁ : (⨅ j : Fin 0, u j) = ⊤ := iInf_of_empty _
        have h₂ : (⨅ j : Fin 0, f.frameHom (u j)) = ⊤ := iInf_of_empty _
        rw [h₁, h₂, map_top]
    | succ n ih =>
        intro u
        have hL : (⨅ j : Fin (n + 1), u j) = u 0 ⊓ ⨅ j : Fin n, u j.succ :=
          le_antisymm
            (le_inf (iInf_le _ 0) (le_iInf fun j ↦ iInf_le _ j.succ))
            (le_iInf fun j ↦ Fin.cases inf_le_left (fun k ↦ inf_le_right.trans (iInf_le _ k)) j)
        have hR : (⨅ j : Fin (n + 1), f.frameHom (u j)) =
            f.frameHom (u 0) ⊓ ⨅ j : Fin n, f.frameHom (u j.succ) :=
          le_antisymm
            (le_inf (iInf_le _ 0) (le_iInf fun j ↦ iInf_le _ j.succ))
            (le_iInf fun j ↦ Fin.cases inf_le_left (fun k ↦ inf_le_right.trans (iInf_le _ k)) j)
        rw [hL, map_inf, ih (fun j ↦ u j.succ), hR]
  have hstep :
      (⨆ i : Λ₁, ⨅ j : Fin (m₁ i),
          (sig.lifting (op₁ i j)).app B.carrier (fun k ↦ B.eval sig (α₁ i j k))) =
      (⨆ r : Λ₂, ⨅ s : Fin (m₂ r),
          (sig.lifting (op₂ r s)).app B.carrier (fun k ↦ B.eval sig (α₂ r s k))) := by
    rw [map_iSup, map_iSup] at hpre
    have hL : (⨆ i : Λ₁, (T.map (relEvalMap B hCov)).hom.frameHom
          (⨅ j : Fin (m₁ i), (sig.lifting (op₁ i j)).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig (α₁ i j k))))) =
        ⨆ i : Λ₁, ⨅ j : Fin (m₁ i),
          (sig.lifting (op₁ i j)).app B.carrier (fun k ↦ B.eval sig (α₁ i j k)) := by
      refine iSup_congr fun i ↦ ?_
      rw [map_fin_iInf]
      refine iInf_congr fun j ↦ ?_
      rw [(sig.lifting (op₁ i j)).naturality]
      congr 1
      funext k
      exact relEvalMap_preimage_psi B hCov (α₁ i j k)
    have hR : (⨆ r : Λ₂, (T.map (relEvalMap B hCov)).hom.frameHom
          (⨅ s : Fin (m₂ r), (sig.lifting (op₂ r s)).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig (α₂ r s k))))) =
        ⨆ r : Λ₂, ⨅ s : Fin (m₂ r),
          (sig.lifting (op₂ r s)).app B.carrier (fun k ↦ B.eval sig (α₂ r s k)) := by
      refine iSup_congr fun r ↦ ?_
      rw [map_fin_iInf]
      refine iInf_congr fun s ↦ ?_
      rw [(sig.lifting (op₂ r s)).naturality]
      congr 1
      funext k
      exact relEvalMap_preimage_psi B hCov (α₂ r s k)
    rw [← hL, ← hR]
    exact hpre
  have hγ := congrArg B.str.hom.frameHom hstep
  rw [map_iSup, map_iSup] at hγ
  simp only [SoberModel.eval_iSup, SoberModel.eval_finInf, SoberModel.eval_modal]
  refine Eq.trans ?_ (Eq.trans hγ ?_)
  · refine iSup_congr fun i ↦ ?_
    rw [map_fin_iInf]
  · refine iSup_congr fun r ↦ ?_
    rw [map_fin_iInf]

/-- Generators of the frame `G(E) = P(T(PT(E)))`: pairs `(op, a)` with `op ∈ Σ` and
`a : Fin (arity op) → E`. -/
public abbrev ModalGen {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) : Type u :=
  (op : sig.Op) × (Fin (sig.arity op) → RelFormulaFrame fam sig)

/-- The fuzzy open set `λ_F(Ψ(a₁), …, Ψ(aₙ))` associated to a generator `g`. -/
public noncomputable def genOpen {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (g : ModalGen fam sig) :
    FuzzyOpens (T.obj (relSpace fam sig)).obj :=
  (sig.lifting g.1).app (relSpace fam sig) (fun k ↦ psiOpen (relFrm fam sig) (g.2 k))

/-- The formula class `[♡^λ(rep a₁, …, rep aₙ)]` in `E` associated to a generator `g`. -/
public noncomputable def genClass {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (g : ModalGen fam sig) :
    RelFormulaFrame fam sig :=
  RelFormulaFrame.mkClass fam sig (.modal g.1 fun k ↦ (g.2 k).rep)

/-- Helper expressing any finite-meet-of-generators join equivalence via `relXi_well_defined`. -/
private theorem genClass_join_eq_of_genOpen_join_eq {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T}
    {C₁ C₂ : Set (Finset (ModalGen fam sig))}
    (heq : (⨆ F : C₁, F.1.inf (genOpen fam sig)) = ⨆ F : C₂, F.1.inf (genOpen fam sig)) :
    (⨆ F : C₁, F.1.inf (genClass fam sig)) = ⨆ F : C₂, F.1.inf (genClass fam sig) := by
  classical
  have finset_inf_eq_fin : ∀ {α : Type u} [CompleteLattice α]
      (F : Finset (ModalGen fam sig)) (f : ModalGen fam sig → α),
      F.inf f = ⨅ j : Fin F.card, f ((F.equivFin.symm j).1) := by
    intro α _ F f
    apply le_antisymm
    · refine le_iInf fun j ↦ Finset.inf_le (F.equivFin.symm j).2
    · refine Finset.le_inf fun g hg ↦ ?_
      have h : (F.equivFin.symm (F.equivFin ⟨g, hg⟩)).1 = g := by simp
      simpa [h] using iInf_le (fun j : Fin F.card ↦ f (F.equivFin.symm j).1) (F.equivFin ⟨g, hg⟩)
  let m₁ : C₁ → ℕ := fun F ↦ F.1.card
  let m₂ : C₂ → ℕ := fun F ↦ F.1.card
  let g₁ : ∀ F : C₁, Fin (m₁ F) → ModalGen fam sig := fun F j ↦ (F.1.equivFin.symm j).1
  let g₂ : ∀ F : C₂, Fin (m₂ F) → ModalGen fam sig := fun F j ↦ (F.1.equivFin.symm j).1
  have heq' :
      (⨆ F : C₁, ⨅ j : Fin (m₁ F),
          (sig.lifting (g₁ F j).1).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig)
              (RelFormulaFrame.mkClass fam sig ((g₁ F j).2 k).rep))) =
      (⨆ F : C₂, ⨅ j : Fin (m₂ F),
          (sig.lifting (g₂ F j).1).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig)
              (RelFormulaFrame.mkClass fam sig ((g₂ F j).2 k).rep))) := by
    have hL : (⨆ F : C₁, F.1.inf (genOpen fam sig)) =
        ⨆ F : C₁, ⨅ j : Fin (m₁ F),
          (sig.lifting (g₁ F j).1).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig)
              (RelFormulaFrame.mkClass fam sig ((g₁ F j).2 k).rep)) := by
      refine iSup_congr fun F ↦ ?_
      rw [finset_inf_eq_fin]
      refine iInf_congr fun j ↦ ?_
      simp [genOpen, g₁, RelFormulaFrame.mkClass_rep]
    have hR : (⨆ F : C₂, F.1.inf (genOpen fam sig)) =
        ⨆ F : C₂, ⨅ j : Fin (m₂ F),
          (sig.lifting (g₂ F j).1).app (relSpace fam sig)
            (fun k ↦ psiOpen (relFrm fam sig)
              (RelFormulaFrame.mkClass fam sig ((g₂ F j).2 k).rep)) := by
      refine iSup_congr fun F ↦ ?_
      rw [finset_inf_eq_fin]
      refine iInf_congr fun j ↦ ?_
      simp [genOpen, g₂, RelFormulaFrame.mkClass_rep]
    rw [← hL, ← hR]
    exact heq
  apply RelFormulaFrame.ext
  funext i
  have hwf := relXi_well_defined (fam := fam) (sig := sig)
    (fun F j ↦ (g₁ F j).1) (fun F j k ↦ ((g₁ F j).2 k).rep)
    (fun F j ↦ (g₂ F j).1) (fun F j k ↦ ((g₂ F j).2 k).rep)
    heq' (fam i) (isCoveredBy_of_mem fam sig i)
  rw [RelFormulaFrame.evalTuple_iSup, RelFormulaFrame.evalTuple_iSup]
  simp only [SoberModel.eval_iSup, SoberModel.eval_finInf] at hwf
  refine Eq.trans ?_ (Eq.trans hwf ?_)
  · refine iSup_congr fun F ↦ ?_
    rw [RelFormulaFrame.evalTuple_finset_inf, finset_inf_eq_fin]
    rfl
  · refine iSup_congr fun F ↦ ?_
    rw [RelFormulaFrame.evalTuple_finset_inf, finset_inf_eq_fin]
    rfl

private theorem open_eq_iSup_genOpen {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (hChar : sig.IsCharacteristic)
    (u : FuzzyOpens (T.obj (relSpace fam sig)).obj) :
    u = ⨆ F : { F : Finset (ModalGen fam sig) | F.inf (genOpen fam sig) ≤ u },
      F.1.inf (genOpen fam sig) := by
  classical
  apply le_antisymm
  · obtain ⟨C, hC, hu⟩ := (hChar (relSpace fam sig)).2.2.2 u.val u.isOpen
    rw [FuzzyOpens.le_def, hu]
    refine sSup_le fun b hb ↦ ?_
    obtain ⟨Fset, hFset, rfl⟩ := hC hb
    have hlift : ∀ g : Fset, ∃ m : ModalGen fam sig, (genOpen fam sig m).val = g.1 := by
      intro g
      obtain ⟨op, μ, hμ⟩ := hFset g.2
      have hrep : ∀ k, ∃ a : RelFormulaFrame fam sig, psiOpen (relFrm fam sig) a = μ k := by
        intro k
        obtain ⟨a, ha⟩ := (μ k).isOpen
        exact ⟨a, FuzzyOpens.ext ha⟩
      refine ⟨⟨op, fun k ↦ (hrep k).choose⟩, ?_⟩
      rw [hμ]
      congr 1
      apply congrArg ((sig.lifting op).app (relSpace fam sig))
      funext k
      exact (hrep k).choose_spec
    let Fgen : Finset (ModalGen fam sig) := Fset.attach.image fun g ↦ (hlift g).choose
    have hFgen_val : (Fgen.inf (genOpen fam sig)).val = Fset.inf id := by
      rw [FuzzyOpens.val_finset_inf, Finset.inf_image]
      apply le_antisymm
      · refine Finset.le_inf fun g hg ↦ ?_
        have hle := Finset.inf_le (f := (fun a ↦ (genOpen fam sig a).val) ∘
          fun x : { x // x ∈ Fset } ↦ (hlift x).choose) (Finset.mem_attach Fset ⟨g, hg⟩)
        dsimp only [Function.comp_apply] at hle
        rwa [(hlift ⟨g, hg⟩).choose_spec] at hle
      · refine Finset.le_inf fun x _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [(hlift x).choose_spec]
        exact Finset.inf_le x.2
    have hFgen_le : Fgen.inf (genOpen fam sig) ≤ u := by
      rw [FuzzyOpens.le_def, hFgen_val, hu]
      exact le_sSup hb
    rw [← hFgen_val]
    have hle := le_iSup
      (fun F : { F : Finset (ModalGen fam sig) | F.inf (genOpen fam sig) ≤ u } ↦
        F.1.inf (genOpen fam sig)) ⟨Fgen, hFgen_le⟩
    exact hle
  · exact iSup_le fun F ↦ F.2

/-- Underlying map of `ξ : G(E) → E` (`main.tex` Definition `\label{p15}`, lines 516–519). -/
public noncomputable def relXiFun {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (u : FuzzyOpens (T.obj (relSpace fam sig)).obj) :
    RelFormulaFrame fam sig :=
  ⨆ F : { F : Finset (ModalGen fam sig) | F.inf (genOpen fam sig) ≤ u },
    F.1.inf (genClass fam sig)

private theorem relXiFun_eq_of_cover {ι : Type u} {fam : ι → SoberModel T Φ}
    {sig : SoberModalSignature T} (hChar : sig.IsCharacteristic)
    {u : FuzzyOpens (T.obj (relSpace fam sig)).obj}
    {C : Set (Finset (ModalGen fam sig))}
    (hu : u = ⨆ F : C, F.1.inf (genOpen fam sig)) :
    relXiFun fam sig u = ⨆ F : C, F.1.inf (genClass fam sig) := by
  apply genClass_join_eq_of_genOpen_join_eq
  rw [← open_eq_iSup_genOpen hChar u, hu]

/-- **Definition `p15`** (`main.tex` lines 516–519): the frame homomorphism
`ξ : G(E) ⟶ E` sending each generator `λ_F(Ψ(a₁), …, Ψ(aₙ))` to `[♡^λ(a₁, …, aₙ)]`. -/
public noncomputable def relXiHom {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic) :
    Frm.of (FuzzyOpens (T.obj (relSpace fam sig)).obj) ⟶ relFrm fam sig :=
  Frm.ofHom
    { toFun := relXiFun fam sig
      map_top' := by
        have htop : (⊤ : FuzzyOpens (T.obj (relSpace fam sig)).obj) =
            ⨆ F : ({∅} : Set (Finset (ModalGen fam sig))), F.1.inf (genOpen fam sig) := by
          apply le_antisymm
          · exact le_iSup (fun F : ({∅} : Set (Finset (ModalGen fam sig))) ↦
              F.1.inf (genOpen fam sig)) ⟨∅, rfl⟩
          · exact le_top
        rw [relXiFun_eq_of_cover hChar htop]
        apply le_antisymm le_top
        exact le_iSup (fun F : ({∅} : Set (Finset (ModalGen fam sig))) ↦
          F.1.inf (genClass fam sig)) ⟨∅, rfl⟩
      map_inf' := fun u v ↦ by
        classical
        let Cu : Set (Finset (ModalGen fam sig)) := { F | F.inf (genOpen fam sig) ≤ u }
        let Cv : Set (Finset (ModalGen fam sig)) := { F | F.inf (genOpen fam sig) ≤ v }
        let Cuv : Set (Finset (ModalGen fam sig)) := { F | ∃ F₁ ∈ Cu, ∃ F₂ ∈ Cv, F = F₁ ∪ F₂ }
        have huv : u ⊓ v = ⨆ F : Cuv, F.1.inf (genOpen fam sig) := by
          conv_lhs => rw [open_eq_iSup_genOpen hChar u, open_eq_iSup_genOpen hChar v]
          rw [inf_iSup_eq]
          apply le_antisymm
          · refine iSup_le fun F₂ ↦ ?_
            rw [iSup_inf_eq]
            refine iSup_le fun F₁ ↦ ?_
            have hmem : F₁.1 ∪ F₂.1 ∈ Cuv := ⟨F₁.1, F₁.2, F₂.1, F₂.2, rfl⟩
            have hle := le_iSup (fun F : Cuv ↦ F.1.inf (genOpen fam sig)) ⟨F₁.1 ∪ F₂.1, hmem⟩
            simpa [Finset.inf_union] using hle
          · refine iSup_le fun F ↦ ?_
            rcases F.2 with ⟨F₁, hF₁, F₂, hF₂, hF⟩
            have hle : F.1.inf (genOpen fam sig) =
                F₁.inf (genOpen fam sig) ⊓ F₂.inf (genOpen fam sig) := by
              rw [hF, Finset.inf_union]
            rw [hle]
            exact le_iSup_of_le ⟨F₂, hF₂⟩
              (inf_le_inf_right _ (le_iSup (fun G : Cu ↦ G.1.inf (genOpen fam sig)) ⟨F₁, hF₁⟩))
        rw [relXiFun_eq_of_cover hChar huv]
        change (⨆ F : Cuv, F.1.inf (genClass fam sig)) =
          (⨆ F₁ : Cu, F₁.1.inf (genClass fam sig)) ⊓ (⨆ F₂ : Cv, F₂.1.inf (genClass fam sig))
        rw [inf_iSup_eq]
        apply le_antisymm
        · refine iSup_le fun F ↦ ?_
          rcases F.2 with ⟨F₁, hF₁, F₂, hF₂, hF⟩
          have hle : F.1.inf (genClass fam sig) =
              F₁.inf (genClass fam sig) ⊓ F₂.inf (genClass fam sig) := by
            rw [hF, Finset.inf_union]
          rw [hle]
          exact le_iSup_of_le ⟨F₂, hF₂⟩
            (inf_le_inf_right _ (le_iSup (fun G : Cu ↦ G.1.inf (genClass fam sig)) ⟨F₁, hF₁⟩))
        · refine iSup_le fun F₂ ↦ ?_
          rw [iSup_inf_eq]
          refine iSup_le fun F₁ ↦ ?_
          have hmem : F₁.1 ∪ F₂.1 ∈ Cuv := ⟨F₁.1, F₁.2, F₂.1, F₂.2, rfl⟩
          have hle := le_iSup (fun F : Cuv ↦ F.1.inf (genClass fam sig)) ⟨F₁.1 ∪ F₂.1, hmem⟩
          simpa [Finset.inf_union] using hle
      map_sSup' := fun S ↦ by
        let CS : Set (Finset (ModalGen fam sig)) :=
          { F | ∃ u ∈ S, F.inf (genOpen fam sig) ≤ u }
        have hS : sSup S = ⨆ F : CS, F.1.inf (genOpen fam sig) := by
          apply le_antisymm
          · refine sSup_le fun u hu ↦ ?_
            rw [open_eq_iSup_genOpen hChar u]
            refine iSup_le fun F ↦ ?_
            exact le_iSup (fun G : CS ↦ G.1.inf (genOpen fam sig)) ⟨F.1, ⟨u, hu, F.2⟩⟩
          · refine iSup_le fun F ↦ ?_
            rcases F.2 with ⟨u, hu, hFu⟩
            exact le_trans hFu (le_sSup hu)
        rw [relXiFun_eq_of_cover hChar hS]
        apply le_antisymm
        · refine iSup_le fun F ↦ ?_
          rcases F.2 with ⟨u, hu, hFu⟩
          exact le_trans
            (le_iSup (fun G : { G : Finset (ModalGen fam sig) | G.inf (genOpen fam sig) ≤ u } ↦
              G.1.inf (genClass fam sig)) ⟨F.1, hFu⟩)
            (le_sSup ⟨u, hu, rfl⟩)
        · refine sSup_le ?_
          rintro _ ⟨u, hu, rfl⟩
          refine iSup_le fun F ↦ ?_
          exact le_iSup (fun G : CS ↦ G.1.inf (genClass fam sig)) ⟨F.1, ⟨u, hu, F.2⟩⟩ }

/-- `ξ` acts on generators as stated in Definition `\label{p15}`. -/
theorem relXiHom_gen {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic)
    (g : ModalGen fam sig) :
    relXiHom fam sig hChar (genOpen fam sig g) = genClass fam sig g := by
  have hcover : genOpen fam sig g =
      ⨆ F : ({{g}} : Set (Finset (ModalGen fam sig))), F.1.inf (genOpen fam sig) := by
    apply le_antisymm
    · have hle := le_iSup
        (fun F : ({{g}} : Set (Finset (ModalGen fam sig))) ↦ F.1.inf (genOpen fam sig)) ⟨{g}, rfl⟩
      exact le_trans (by simp) hle
    · refine iSup_le fun F ↦ ?_
      have hF : F.1 = {g} := Set.mem_singleton_iff.mp F.2
      simp [hF]
  change relXiFun fam sig (genOpen fam sig g) = genClass fam sig g
  rw [relXiFun_eq_of_cover hChar hcover]
  apply le_antisymm
  · refine iSup_le fun F ↦ ?_
    have hF : F.1 = {g} := Set.mem_singleton_iff.mp F.2
    simp [hF]
  · have hle := le_iSup
      (fun F : ({{g}} : Set (Finset (ModalGen fam sig))) ↦ F.1.inf (genClass fam sig)) ⟨{g}, rfl⟩
    exact le_trans (by simp) hle

/-! ### Canonical coalgebra, model, Proposition 4, and Truth Lemma -/

/-- **Definition `16`** and **Note `17`** (`main.tex` lines 539–548): the coalgebra structure
morphism `φ = η_{TF}⁻¹ ∘ PT(ξ) : F ⟶ T(F)` in **SFuzzy-Top**. -/
@[expose]
public noncomputable def relPhi {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic) :
    relSpace fam sig ⟶ T.obj (relSpace fam sig) :=
  ObjectProperty.homMk
    (PTFunctor.map (relXiHom fam sig hChar).op ≫
      (etaIso (T.obj (relSpace fam sig)).obj (T.obj (relSpace fam sig)).property).inv)

theorem relPhi_eval_open {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic)
    (h : FrameHom (relFrm fam sig) I) (u : FuzzyOpens (T.obj (relSpace fam sig)).obj) :
    u.val ((relPhi fam sig hChar).hom.toFun h) = h (relXiHom fam sig hChar u) := by
  let TF := (T.obj (relSpace fam sig)).obj
  let hS := (T.obj (relSpace fam sig)).property
  let k : FrameHom (Frm.of (FuzzyOpens TF)) I :=
    (PTFunctor.map (relXiHom fam sig hChar).op).toFun h
  have hη : (etaMap TF).toFun ((etaIso TF hS).inv.toFun k) = k :=
    congrArg (fun m : ptsFuzzyTop (Frm.of (FuzzyOpens TF)) ⟶
        ptsFuzzyTop (Frm.of (FuzzyOpens TF)) ↦ m.toFun k) (etaIso TF hS).inv_hom_id
  calc
    u.val ((relPhi fam sig hChar).hom.toFun h)
        = ptsApply ((etaMap TF).toFun ((etaIso TF hS).inv.toFun k)) u := rfl
    _ = ptsApply k u := by rw [hη]
    _ = h (relXiHom fam sig hChar u) := rfl

/-- **Definition `18`** (`main.tex` lines 549–552): the canonical fuzzy geometric model
`(F, φ, V_F)` in `FMOD(T)` built from `E = RelFormulaFrame fam sig`. -/
@[expose]
public noncomputable def relCanonicalModel {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic) :
    SoberModel T Φ where
  carrier := relSpace fam sig
  str := relPhi fam sig hChar
  val p := psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig (.var p))

/-- **Proposition 4** (`main.tex` Proposition `\label{19}`, lines 556–598): for any model `B`
covered by `fam`, `f̃ : B ⟶ (F, φ, V_F)` is a morphism in `FMOD(T)`. -/
public noncomputable def relEvalMapHom {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic)
    (B : SoberModel T Φ) (hCov : IsCoveredBy fam sig B) :
    B ⟶ relCanonicalModel fam sig hChar where
  toHom := relEvalMap B hCov
  val_eq p := relEvalMap_preimage_psi B hCov (.var p)
  comm := by
    apply ObjectProperty.hom_ext IsSober
    apply FuzzyTop.hom_ext
    intro b
    apply FuzzyTopologicalSpace.eq_of_agree_on_subbasis
      (T.obj (relSpace fam sig)).property.isKolmogorov (hChar (relSpace fam sig))
    rintro _ ⟨op, μ, rfl⟩
    have hrep : ∀ k, ∃ a : RelFormulaFrame fam sig, psiOpen (relFrm fam sig) a = μ k := by
      intro k
      obtain ⟨a, ha⟩ := (μ k).isOpen
      exact ⟨a, FuzzyOpens.ext ha⟩
    let a : Fin (sig.arity op) → RelFormulaFrame fam sig := fun k ↦ (hrep k).choose
    have hμ : μ = fun k ↦ psiOpen (relFrm fam sig) (a k) :=
      funext fun k ↦ (hrep k).choose_spec.symm
    rw [hμ]
    let g : ModalGen fam sig := ⟨op, a⟩
    have hnat := (sig.lifting op).naturality (relEvalMap B hCov)
      (fun k ↦ psiOpen (relFrm fam sig) (a k))
    have hpre : (fun k ↦ (relEvalMap B hCov).hom.frameHom (psiOpen (relFrm fam sig) (a k))) =
        fun k ↦ B.eval sig (a k).rep :=
      funext fun k ↦ relEvalMap_preimage_psi_class B hCov (a k)
    calc
      ((sig.lifting op).app (relSpace fam sig) (fun k ↦ psiOpen (relFrm fam sig) (a k))).val
          ((T.map (relEvalMap B hCov)).hom.toFun (B.str.hom.toFun b))
          = ((T.map (relEvalMap B hCov)).hom.frameHom
              ((sig.lifting op).app (relSpace fam sig)
                (fun k ↦ psiOpen (relFrm fam sig) (a k)))).val (B.str.hom.toFun b) := rfl
      _ = ((sig.lifting op).app B.carrier
            (fun k ↦ (relEvalMap B hCov).hom.frameHom
              (psiOpen (relFrm fam sig) (a k)))).val (B.str.hom.toFun b) := by rw [hnat]
      _ = ((sig.lifting op).app B.carrier (fun k ↦ B.eval sig (a k).rep)).val
            (B.str.hom.toFun b) := by rw [hpre]
      _ = (B.eval sig (.modal op fun k ↦ (a k).rep)).val b := rfl
      _ = (evalClass B (genClass fam sig g)).val b := by
          rw [genClass, evalClass_mkClass hCov]
      _ = relEvalPoint B hCov b (relXiHom fam sig hChar (genOpen fam sig g)) := by
          rw [relXiHom_gen fam sig hChar g]; rfl
      _ = (genOpen fam sig g).val ((relPhi fam sig hChar).hom.toFun (relEvalPoint B hCov b)) :=
          (relPhi_eval_open fam sig hChar (relEvalPoint B hCov b) (genOpen fam sig g)).symm

/-- Truth lemma on the canonical model: `⟦α⟧_F = Ψ([α])` for every formula `α ∈ FGML(Σ)`. -/
theorem relCanonicalModel_eval {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic) :
    ∀ α : Formula Φ sig.Op sig.arity,
      (relCanonicalModel fam sig hChar).eval sig α =
        psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig α)
  | .top => FuzzyOpens.ext (by
      rw [SoberModel.eval_top, FuzzyOpens.val_top, RelFormulaFrame.mkClass_top]
      exact (Psi_top (relFrm fam sig)).symm)
  | .var _ => rfl
  | .inf α β => by
      rw [SoberModel.eval_inf, relCanonicalModel_eval fam sig hChar α,
        relCanonicalModel_eval fam sig hChar β, RelFormulaFrame.mkClass_inf]
      exact FuzzyOpens.ext (Psi_inf (relFrm fam sig) _ _).symm
  | .iSup f => by
      rw [SoberModel.eval_iSup, RelFormulaFrame.mkClass_iSup]
      apply FuzzyOpens.ext
      funext h
      rw [FuzzyOpens.val_iSup, iSup_apply]
      let h' : FrameHom (relFrm fam sig) I := h
      change (⨆ j, ((relCanonicalModel fam sig hChar).eval sig (f j)).val h) =
        h' (⨆ j, RelFormulaFrame.mkClass fam sig (f j))
      rw [map_iSup]
      refine iSup_congr fun j ↦ ?_
      rw [relCanonicalModel_eval fam sig hChar (f j)]
      rfl
  | .modal op args => by
      apply FuzzyOpens.ext
      funext (h : FrameHom (relFrm fam sig) I)
      have ih : (fun k ↦ (relCanonicalModel fam sig hChar).eval sig (args k)) =
          fun k ↦ psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig (args k)) :=
        funext fun k ↦ relCanonicalModel_eval fam sig hChar (args k)
      let g : ModalGen fam sig := ⟨op, fun k ↦ RelFormulaFrame.mkClass fam sig (args k)⟩
      have hrep : genClass fam sig g = RelFormulaFrame.mkClass fam sig (.modal op args) := by
        apply RelFormulaFrame.ext
        funext i
        change (fam i).eval sig (.modal op fun k ↦ (RelFormulaFrame.mkClass fam sig (args k)).rep)
          = (fam i).eval sig (.modal op args)
        simp only [SoberModel.eval_modal]
        congr 2
        funext k
        exact (RelFormulaFrame.mkClass fam sig (args k)).eval_rep i
      change ((sig.lifting op).app (relSpace fam sig)
            (fun k ↦ (relCanonicalModel fam sig hChar).eval sig (args k))).val
          ((relPhi fam sig hChar).hom.toFun h) =
        h (RelFormulaFrame.mkClass fam sig (.modal op args))
      rw [ih]
      calc
        (genOpen fam sig g).val ((relPhi fam sig hChar).hom.toFun h)
            = h (relXiHom fam sig hChar (genOpen fam sig g)) :=
              relPhi_eval_open fam sig hChar h (genOpen fam sig g)
        _ = h (genClass fam sig g) := by rw [relXiHom_gen]
        _ = h (RelFormulaFrame.mkClass fam sig (.modal op args)) := by rw [hrep]

/-- Uniqueness of morphisms into `relCanonicalModel` from any covered model `B`. -/
theorem relCanonicalModel_hom_unique {ι : Type u} (fam : ι → SoberModel T Φ)
    (sig : SoberModalSignature T) (hChar : sig.IsCharacteristic)
    (B : SoberModel T Φ) (hCov : IsCoveredBy fam sig B)
    (f : B ⟶ relCanonicalModel fam sig hChar) :
    f = relEvalMapHom fam sig hChar B hCov := by
  apply SoberModel.Hom.ext
  apply ObjectProperty.hom_ext IsSober
  apply FuzzyTop.hom_ext
  intro b
  apply FrameHom.ext
  intro x
  have hpres := SoberModel.hom_preserves_grade sig f b x.rep
  have htruth := congrArg (fun u : FuzzyOpens (relSpace fam sig).obj ↦
      u.val (f.toHom.hom.toFun b)) (relCanonicalModel_eval fam sig hChar x.rep)
  have hmk : RelFormulaFrame.mkClass fam sig x.rep = x := RelFormulaFrame.mkClass_rep x
  calc
    ptsApply (f.toHom.hom.toFun b) x
        = (psiOpen (relFrm fam sig) (RelFormulaFrame.mkClass fam sig x.rep)).val
            (f.toHom.hom.toFun b) := by rw [hmk]; rfl
    _ = ((relCanonicalModel fam sig hChar).eval sig x.rep).val (f.toHom.hom.toFun b) := htruth.symm
    _ = (B.eval sig x.rep).val b := hpres.symm
    _ = ptsApply ((relEvalMapHom fam sig hChar B hCov).toHom.hom.toFun b) x := rfl

/-! ### Theorem 3: Unconditional modal–behavioural equivalence -/

/-- **Theorem 3** (`main.tex` Theorem `\label{MB}`, lines 607–613): for every endofunctor
`T : SFuzzyTop ⥤ SFuzzyTop` with a characteristic fuzzy geometric modal signature `sig`, modal
equivalence implies behavioural equivalence (proved unconditionally via the two-model relative
canonical model, requiring no smallness hypothesis on `T`). -/
theorem modalEquiv_implies_behavEquiv (sig : SoberModalSignature T)
    (hChar : sig.IsCharacteristic) {M₁ M₂ : SoberModel T Φ}
    {b₁ : M₁.carrier.obj} {b₂ : M₂.carrier.obj}
    (hMod : SoberModel.ModalEquiv sig b₁ b₂) :
    SoberModel.BehavEquiv b₁ b₂ := by
  let fam : ULift.{u} Bool → SoberModel T Φ := fun b ↦ if b.down then M₂ else M₁
  have hCov₁ : IsCoveredBy fam sig M₁ := isCoveredBy_of_mem fam sig ⟨false⟩
  have hCov₂ : IsCoveredBy fam sig M₂ := isCoveredBy_of_mem fam sig ⟨true⟩
  refine ⟨relCanonicalModel fam sig hChar,
    relEvalMapHom fam sig hChar M₁ hCov₁,
    relEvalMapHom fam sig hChar M₂ hCov₂, ?_⟩
  exact FrameHom.ext fun x ↦ hMod x.rep

/-- Remark following Theorem `\label{MB}` (`main.tex` lines 614–616): modal equivalence and
behavioural equivalence coincide on `FMOD(T)`. -/
theorem modalEquiv_iff_behavEquiv (sig : SoberModalSignature T)
    (hChar : sig.IsCharacteristic) {M₁ M₂ : SoberModel T Φ}
    (b₁ : M₁.carrier.obj) (b₂ : M₂.carrier.obj) :
    SoberModel.ModalEquiv sig b₁ b₂ ↔ SoberModel.BehavEquiv b₁ b₂ :=
  ⟨modalEquiv_implies_behavEquiv sig hChar, SoberModel.behavEquiv_implies_modalEquiv sig⟩

end RelativeCanonical

/-! ### Global equivalence and sharp repair of Theorem 2 -/

section GlobalFinalModel

variable (T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}) (sig : SoberModalSignature T) (Φ : Type u)

/-- Global semantic equivalence in `FMOD(T)`: two formulas are equivalent iff they have the same
truth degrees in every sober fuzzy geometric model for `T` (`main.tex` Definition `\label{p11}`). -/
@[expose]
public def GlobalFormulaEquiv (α β : Formula Φ sig.Op sig.arity) : Prop :=
  ∀ M : SoberModel T Φ, M.eval sig α = M.eval sig β

/-- Setoid of global semantic equivalence on `Formula Φ sig.Op sig.arity`. -/
@[expose]
public def globalFormulaSetoid : Setoid (Formula Φ sig.Op sig.arity) where
  r := GlobalFormulaEquiv T sig Φ
  iseqv := ⟨fun _ _ ↦ rfl, fun h M ↦ (h M).symm, fun h₁ h₂ M ↦ (h₁ M).trans (h₂ M)⟩

/-- The global Lindenbaum–Tarski quotient of **FGML(Σ)** modulo `GlobalFormulaEquiv`. -/
public abbrev GlobalFormulaQuotient : Type (u + 1) :=
  Quotient (globalFormulaSetoid T sig Φ)

private theorem exists_witnessModel {α β : Formula Φ sig.Op sig.arity}
    (hne : ¬ GlobalFormulaEquiv T sig Φ α β) :
    ∃ M : SoberModel T Φ, M.eval sig α ≠ M.eval sig β := by
  by_contra h
  push Not at h
  exact hne h

private noncomputable def witnessModel {α β : Formula Φ sig.Op sig.arity}
    (hne : ¬ GlobalFormulaEquiv T sig Φ α β) : SoberModel T Φ :=
  (exists_witnessModel T sig Φ hne).choose

private theorem witnessModel_spec {α β : Formula Φ sig.Op sig.arity}
    (hne : ¬ GlobalFormulaEquiv T sig Φ α β) :
    (witnessModel T sig Φ hne).eval sig α ≠ (witnessModel T sig Φ hne).eval sig β :=
  (exists_witnessModel T sig Φ hne).choose_spec

private theorem witnessPair_ne (hSmall : Small.{u} (GlobalFormulaQuotient T sig Φ))
    (p : { p : Shrink.{u} (GlobalFormulaQuotient T sig Φ) ×
               Shrink.{u} (GlobalFormulaQuotient T sig Φ) // p.1 ≠ p.2 }) :
    let e := equivShrink (GlobalFormulaQuotient T sig Φ)
    ¬ GlobalFormulaEquiv T sig Φ (e.symm p.1.1).out (e.symm p.1.2).out := by
  intro e h
  apply p.2
  apply e.symm.injective
  have h₁ : Quotient.mk (globalFormulaSetoid T sig Φ) (e.symm p.1.1).out = e.symm p.1.1 :=
    Quotient.out_eq (e.symm p.1.1)
  have h₂ : Quotient.mk (globalFormulaSetoid T sig Φ) (e.symm p.1.2).out = e.symm p.1.2 :=
    Quotient.out_eq (e.symm p.1.2)
  rw [← h₁, ← h₂]
  exact Quotient.sound h

private noncomputable def witnessFamily
    (hSmall : Small.{u} (GlobalFormulaQuotient T sig Φ)) :
    { p : Shrink.{u} (GlobalFormulaQuotient T sig Φ) ×
          Shrink.{u} (GlobalFormulaQuotient T sig Φ) // p.1 ≠ p.2 } →
      SoberModel T Φ := fun p ↦
  witnessModel T sig Φ (witnessPair_ne T sig Φ hSmall p)

private theorem globalEquiv_equiv_relWitness
    (hSmall : Small.{u} (GlobalFormulaQuotient T sig Φ))
    (α β : Formula Φ sig.Op sig.arity) :
    GlobalFormulaEquiv T sig Φ α β ↔
      RelFormulaEquiv (witnessFamily T sig Φ hSmall) sig α β := by
  constructor
  · intro h i
    exact h (witnessFamily T sig Φ hSmall i)
  · intro hrel
    by_contra hneq
    let e := equivShrink (GlobalFormulaQuotient T sig Φ)
    let qα : GlobalFormulaQuotient T sig Φ := Quotient.mk (globalFormulaSetoid T sig Φ) α
    let qβ : GlobalFormulaQuotient T sig Φ := Quotient.mk (globalFormulaSetoid T sig Φ) β
    have hqne : qα ≠ qβ := fun hq ↦ hneq (Quotient.exact hq)
    let p : { p : Shrink.{u} (GlobalFormulaQuotient T sig Φ) ×
                  Shrink.{u} (GlobalFormulaQuotient T sig Φ) // p.1 ≠ p.2 } :=
      ⟨(e qα, e qβ), fun h ↦ hqne (e.injective h)⟩
    have hα_rep : GlobalFormulaEquiv T sig Φ (e.symm p.1.1).out α := by
      apply Quotient.exact (s := globalFormulaSetoid T sig Φ)
      rw [Quotient.out_eq]
      exact e.symm_apply_apply qα
    have hβ_rep : GlobalFormulaEquiv T sig Φ (e.symm p.1.2).out β := by
      apply Quotient.exact (s := globalFormulaSetoid T sig Φ)
      rw [Quotient.out_eq]
      exact e.symm_apply_apply qβ
    have hspec :
        (witnessFamily T sig Φ hSmall p).eval sig (e.symm p.1.1).out ≠
        (witnessFamily T sig Φ hSmall p).eval sig (e.symm p.1.2).out :=
      witnessModel_spec T sig Φ (witnessPair_ne T sig Φ hSmall p)
    apply hspec
    rw [hα_rep (witnessFamily T sig Φ hSmall p), hβ_rep (witnessFamily T sig Φ hSmall p)]
    exact hrel p

private theorem all_models_covered_by_witnessFamily
    (hSmall : Small.{u} (GlobalFormulaQuotient T sig Φ)) (B : SoberModel T Φ) :
    IsCoveredBy (witnessFamily T sig Φ hSmall) sig B :=
  fun α β hrel ↦ ((globalEquiv_equiv_relWitness T sig Φ hSmall α β).mpr hrel) B

/-- The final fuzzy geometric model `𝔉 = (F, φ, V_F)` in `FMOD(T)` constructed under the smallness
hypothesis `Small.{u} (GlobalFormulaQuotient T sig Φ)` (`main.tex` Theorem `\label{20}`). -/
public noncomputable def finalModel (hChar : sig.IsCharacteristic)
    (hSmall : Small.{u} (GlobalFormulaQuotient T sig Φ)) : SoberModel T Φ :=
  relCanonicalModel (witnessFamily T sig Φ hSmall) sig hChar

/-- **Theorem 2 (sharp repair)** (`main.tex` Theorem `\label{20}`, lines 599–605): when the
global formula quotient `E` is small (`Small.{u}`), `finalModel` is a final (terminal) object
in `FMOD(T)`. -/
public noncomputable def finalModel_isTerminal (hChar : sig.IsCharacteristic)
    (hSmall : Small.{u} (GlobalFormulaQuotient T sig Φ)) :
    Limits.IsTerminal (finalModel T sig Φ hChar hSmall) :=
  Limits.IsTerminal.ofUniqueHom
    (fun B ↦ relEvalMapHom (witnessFamily T sig Φ hSmall) sig hChar B
      (all_models_covered_by_witnessFamily T sig Φ hSmall B))
    (fun B f ↦ relCanonicalModel_hom_unique (witnessFamily T sig Φ hSmall) sig hChar B
      (all_models_covered_by_witnessFamily T sig Φ hSmall B) f)

/-- Sharpness / necessity of the smallness hypothesis: if `FMOD(T)` admits any final (terminal)
model at all, then `GlobalFormulaQuotient T sig Φ` must be `Small.{u}`. -/
theorem small_globalFormulaQuotient_of_hasTerminal
    {M : SoberModel T Φ} (hTerm : Limits.IsTerminal M) :
    Small.{u} (GlobalFormulaQuotient T sig Φ) := by
  let evalQ : GlobalFormulaQuotient T sig Φ → FuzzyOpens M.carrier.obj :=
    Quotient.lift (fun α ↦ M.eval sig α) (fun _ _ h ↦ h M)
  have hinj : Function.Injective evalQ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun α β heq ↦ ?_) hq
    apply Quotient.sound
    intro B
    let f : B ⟶ M := hTerm.from B
    rw [← SoberModel.hom_preserves_eval sig f α, ← SoberModel.hom_preserves_eval sig f β]
    exact congrArg f.toHom.hom.frameHom heq
  exact small_of_injective hinj

/-- Exact characterization of the existence of a final model in `FMOD(T)` for a characteristic
signature: a final model exists if and only if the global Lindenbaum–Tarski quotient is
`Small.{u}`. -/
theorem hasFinalModel_iff_small (hChar : sig.IsCharacteristic) :
    (∃ M : SoberModel T Φ, Nonempty (Limits.IsTerminal M)) ↔
      Small.{u} (GlobalFormulaQuotient T sig Φ) :=
  ⟨fun ⟨_, ⟨hTerm⟩⟩ ↦ small_globalFormulaQuotient_of_hasTerminal T sig Φ hTerm,
   fun hSmall ↦ ⟨finalModel T sig Φ hChar hSmall, ⟨finalModel_isTerminal T sig Φ hChar hSmall⟩⟩⟩

end GlobalFinalModel

end Papers.arxiv_2205_13387
