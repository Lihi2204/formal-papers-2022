module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, Yang Song, Satoshi Tojo, "On
   Three-Valued Modal Logics: from a Four-Valued Perspective", arXiv:2209.13079 (v1),
   https://arxiv.org/abs/2209.13079v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.WeakKleene.Defs

import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Three-Valued Modal Weak Kleene Syntax, Deontic and Epistemic Kripke Semantics, and Compression

Modal syntax ($\mathsf{3VML}$), three-valued Kripke valuation semantics, semantic consequence
relations, four-valued Boolean-product interpretations, and paracompleteness of the deontic
(Case I) and epistemic (Case II) three-valued modal Weak Kleene logics over `P : Type u`:
- Modal Weak Kleene formulas (`ModalWeakKleeneFormula`), countability (`instCountable`), renaming
  (`map`, `mapEquiv`), variable sets (`varSet`), and propositional embedding (`ofPropositional`).
- Case I deontic-temporal Kripke semantics (`evalI`, `SatisfiesI`, `EntailsI`, `EntailsIS4`) and
  four-valued evaluations (`evalClassicalI`, `evalInfectiousI`,
  `ofBoolPair_evalClassicalI_evalInfectiousI`).
- Case II epistemic-temporal persistent Kripke models (`IsModelII`, `evalII`, `SatisfiesII`,
  `EntailsII`, `EntailsIIS4`) and four-valued persistence (`IsPersistentFour`, `evalClassicalII`,
  `evalInfectiousII`, `IsPersistentFour.ofBoolPair_evalClassicalII_evalInfectiousII`).
- Absence of modal tautologies (`not_entailsI_empty`, `not_entailsIS4_empty`,
  `not_entailsII_empty`, `not_entailsIIS4_empty`).

## Main declarations

- `ModalWeakKleeneFormula`, `ModalWeakKleeneFormula.map`, `ModalWeakKleeneFormula.mapEquiv`,
  `ModalWeakKleeneFormula.varSet`, `ModalWeakKleeneFormula.ofPropositional`.
- `ModalWeakKleeneFormula.evalI`, `ModalWeakKleeneFormula.SatisfiesI`,
  `ModalWeakKleeneFormula.EntailsI`, `ModalWeakKleeneFormula.EntailsIS4`,
  `ModalWeakKleeneFormula.evalClassicalI`, `ModalWeakKleeneFormula.evalInfectiousI`,
  `ModalWeakKleeneFormula.ofBoolPair_evalClassicalI_evalInfectiousI`.
- `ModalWeakKleeneFormula.IsModelII`, `ModalWeakKleeneFormula.evalII`,
  `ModalWeakKleeneFormula.SatisfiesII`, `ModalWeakKleeneFormula.EntailsII`,
  `ModalWeakKleeneFormula.EntailsIIS4`, `ModalWeakKleeneFormula.IsPersistentFour`,
  `ModalWeakKleeneFormula.evalClassicalII`, `ModalWeakKleeneFormula.evalInfectiousII`,
  `ModalWeakKleeneFormula.IsPersistentFour.ofBoolPair_evalClassicalII_evalInfectiousII`.
- `ModalWeakKleeneFormula.not_entailsI_empty`, `ModalWeakKleeneFormula.not_entailsIS4_empty`,
  `ModalWeakKleeneFormula.not_entailsII_empty`, `ModalWeakKleeneFormula.not_entailsIIS4_empty`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{sec.pre}`,
  `\label{for.end}`: `ModalWeakKleeneFormula.ofPropositional`,
  `ModalWeakKleeneFormula.evalI_ofPropositional`, `ModalWeakKleeneFormula.evalII_ofPropositional`.
- `\label{sec.caseI}`, `\label{def.semI}`: `ModalWeakKleeneFormula`, `instInhabited`,
  `instCountable`, `varSet`, `evalI`, `SatisfiesI`, `satisfiesI_box_or_neg_box_iff`, `EntailsI`,
  `EntailsIS4`, `evalClassicalI`, `evalInfectiousI`, `ofBoolPair_evalClassicalI_evalInfectiousI`,
  `evalI_const_undef_of_refl`, `not_entailsI_empty`, `not_entailsIS4_empty`.
- `\label{sec.caseII}`, `\label{def.semII}`: `IsModelII`, `isModelII_iff_ne_undef_of_rel`, `evalII`,
  `evalII_eq_undef_iff`, `IsModelII.evalII_ne_undef_of_rel`, `SatisfiesII`,
  `satisfiesII_box_or_neg_box_iff`, `IsModelII.satisfiesII_box_or_neg_self_of_or_neg_self`,
  `EntailsII`, `EntailsIIS4`, `IsPersistentFour`, `isModelII_ofBoolPair_iff_isPersistentFour`,
  `evalClassicalII`, `evalInfectiousII`,
  `IsPersistentFour.ofBoolPair_evalClassicalII_evalInfectiousII`, `isModelII_const_undef`,
  `evalII_const_undef`, `not_entailsII_empty`, `not_entailsIIS4_empty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_13079

section ModalWeakKleene
universe u v w

/-! ### Modal Weak Kleene Syntax ($\mathsf{3VML}$) and Propositional Embedding -/

/-- Formulas of three-valued modal Weak Kleene logic ($\mathsf{3VML}$) over `P : Type u`, generated
from `var` by primitive Weak Kleene `neg`, `and`, `or`, and modal necessity `box`. -/
inductive ModalWeakKleeneFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : ModalWeakKleeneFormula P
  /-- Primitive Weak Kleene negation `¬ A`. -/
  | neg (A : ModalWeakKleeneFormula P) : ModalWeakKleeneFormula P
  /-- Primitive Weak Kleene conjunction `A ∧ B`. -/
  | and (A B : ModalWeakKleeneFormula P) : ModalWeakKleeneFormula P
  /-- Primitive Weak Kleene disjunction `A ∨ B`. -/
  | or (A B : ModalWeakKleeneFormula P) : ModalWeakKleeneFormula P
  /-- Primitive modal necessity `□ A`. -/
  | box (A : ModalWeakKleeneFormula P) : ModalWeakKleeneFormula P
  deriving DecidableEq

namespace ModalWeakKleeneFormula
variable {P : Type u} {Q : Type v} {T : Type w}
/-- When `P` is inhabited, `ModalWeakKleeneFormula P` is inhabited by `var default`. -/
instance instInhabited [Inhabited P] : Inhabited (ModalWeakKleeneFormula P) := ⟨var default⟩
private def toPolish : ModalWeakKleeneFormula P → List (P ⊕ Fin 4)
  | var p => [.inl p] | neg A => .inr 0 :: A.toPolish | box A => .inr 3 :: A.toPolish
  | and A B => .inr 1 :: (A.toPolish ++ B.toPolish) | or A B => .inr 2 :: (A.toPolish ++ B.toPolish)
private lemma toPolish_append_inj {A : ModalWeakKleeneFormula P} :
    ∀ {B : ModalWeakKleeneFormula P} {l₁ l₂ : List (P ⊕ Fin 4)},
      A.toPolish ++ l₁ = B.toPolish ++ l₂ → A = B ∧ l₁ = l₂ := by
  induction A with
  | var p =>
    intro B l₁ l₂ h; cases B with
    | var q =>
      simp only [toPolish, List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at h
      exact ⟨congrArg var h.1, h.2⟩
    | _ => simp [toPolish] at h
  | neg A ih =>
    intro B l₁ l₂ h; cases B with
    | neg _ => simp only [toPolish, List.cons_append, List.cons.injEq, true_and] at h
               obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | _ => simp [toPolish] at h
  | and A₁ A₂ ih₁ ih₂ =>
    intro B l₁ l₂ h; cases B with
    | and _ _ =>
      simp only [toPolish, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₂⟩ := ih₁ h; obtain ⟨rfl, rfl⟩ := ih₂ h₂; exact ⟨rfl, rfl⟩
    | _ => simp [toPolish] at h
  | or A₁ A₂ ih₁ ih₂ =>
    intro B l₁ l₂ h; cases B with
    | or _ _ =>
      simp only [toPolish, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₂⟩ := ih₁ h; obtain ⟨rfl, rfl⟩ := ih₂ h₂; exact ⟨rfl, rfl⟩
    | _ => simp [toPolish] at h
  | box A ih =>
    intro B l₁ l₂ h; cases B with
    | box _ => simp only [toPolish, List.cons_append, List.cons.injEq, true_and] at h
               obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | _ => simp [toPolish] at h

/-- When `P` is countable, `ModalWeakKleeneFormula P` is countable. -/
instance instCountable [Countable P] : Countable (ModalWeakKleeneFormula P) :=
  Function.Injective.countable fun A B h ↦
    (toPolish_append_inj (l₁ := []) (l₂ := []) (by simpa using h)).1

/-- Functorial renaming of propositional variables along `f : P → Q`. -/
def map (f : P → Q) : ModalWeakKleeneFormula P → ModalWeakKleeneFormula Q
  | var p => var (f p) | neg A => (A.map f).neg | box A => (A.map f).box
  | and A B => (A.map f).and (B.map f) | or A B => (A.map f).or (B.map f)

lemma map_def (f : P → Q) (A : ModalWeakKleeneFormula P) :
    A.map f = match A with
      | var p => var (f p) | neg B => (B.map f).neg | box B => (B.map f).box
      | and B C => (B.map f).and (C.map f) | or B C => (B.map f).or (C.map f) := by cases A <;> rfl
@[simp, grind =] theorem map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl
@[simp, grind =] theorem map_neg (f : P → Q) (A : ModalWeakKleeneFormula P) :
    A.neg.map f = (A.map f).neg := rfl
@[simp, grind =] theorem map_and (f : P → Q) (A B : ModalWeakKleeneFormula P) :
    (A.and B).map f = (A.map f).and (B.map f) := rfl
@[simp, grind =] theorem map_or (f : P → Q) (A B : ModalWeakKleeneFormula P) :
    (A.or B).map f = (A.map f).or (B.map f) := rfl
@[simp, grind =] theorem map_box (f : P → Q) (A : ModalWeakKleeneFormula P) :
    A.box.map f = (A.map f).box := rfl
@[simp, grind =] theorem map_id (A : ModalWeakKleeneFormula P) : A.map id = A := by
  induction A <;> simp [*]
/-- `map` is functorial under function composition. -/
theorem map_comp (g : Q → T) (f : P → Q) (A : ModalWeakKleeneFormula P) :
    (A.map f).map g = A.map (g ∘ f) := by induction A <;> simp [*]

/-- Equivalence of modal Weak Kleene formula types induced by `P ≃ Q`. -/
def mapEquiv (e : P ≃ Q) : ModalWeakKleeneFormula P ≃ ModalWeakKleeneFormula Q where
  toFun := map e
  invFun := map e.symm
  left_inv A := by rw [map_comp, e.symm_comp_self, map_id]
  right_inv B := by rw [map_comp, e.self_comp_symm, map_id]
lemma mapEquiv_def (e : P ≃ Q) :
    mapEquiv e = ⟨map e, map e.symm, fun A ↦ by rw [map_comp, e.symm_comp_self, map_id],
      fun B ↦ by rw [map_comp, e.self_comp_symm, map_id]⟩ := rfl
@[simp, grind =] theorem mapEquiv_apply (e : P ≃ Q) (A : ModalWeakKleeneFormula P) :
    mapEquiv e A = A.map e := rfl
@[simp, grind =] theorem mapEquiv_symm_apply (e : P ≃ Q) (B : ModalWeakKleeneFormula Q) :
    (mapEquiv e).symm B = B.map e.symm := rfl

/-- Set of propositional variables occurring in `A : ModalWeakKleeneFormula P`. -/
def varSet : ModalWeakKleeneFormula P → Set P
  | var p => {p} | neg A | box A => A.varSet | and A B | or A B => A.varSet ∪ B.varSet
lemma varSet_def (A : ModalWeakKleeneFormula P) :
    A.varSet = match A with
      | var p => {p} | neg B | box B => B.varSet | and B C | or B C => B.varSet ∪ C.varSet := by
  cases A <;> rfl
@[simp, grind =] theorem varSet_var (p : P) : (var p).varSet = {p} := rfl
@[simp, grind =] theorem varSet_neg (A : ModalWeakKleeneFormula P) : A.neg.varSet = A.varSet := rfl
@[simp, grind =] theorem varSet_and (A B : ModalWeakKleeneFormula P) :
    (A.and B).varSet = A.varSet ∪ B.varSet := rfl
@[simp, grind =] theorem varSet_or (A B : ModalWeakKleeneFormula P) :
    (A.or B).varSet = A.varSet ∪ B.varSet := rfl
@[simp, grind =] theorem varSet_box (A : ModalWeakKleeneFormula P) : A.box.varSet = A.varSet := rfl
@[simp, grind =] theorem varSet_map (f : P → Q) (A : ModalWeakKleeneFormula P) :
    (A.map f).varSet = f '' A.varSet := by induction A <;> simp [Set.image_union, *]

/-- Every modal Weak Kleene formula contains at least one propositional variable. -/
theorem varSet_nonempty (A : ModalWeakKleeneFormula P) : A.varSet.Nonempty := by
  induction A with
  | var p => exact ⟨p, rfl⟩
  | neg _ ih | box _ ih => exact ih
  | and _ _ ih _ | or _ _ ih _ => exact ih.mono Set.subset_union_left

/-- Any formula `A : ModalWeakKleeneFormula P` witnesses `Nonempty P`. -/
theorem nonempty_of_formula : ModalWeakKleeneFormula P → Nonempty P
  | var p => ⟨p⟩ | neg A | and A _ | or A _ | box A => nonempty_of_formula A

/-- Canonical syntactic embedding of propositional Weak Kleene formulas into modal formulas. -/
def ofPropositional : WeakKleeneFormula P → ModalWeakKleeneFormula P
  | .var p => var p | .neg A => (ofPropositional A).neg
  | .and A B => (ofPropositional A).and (ofPropositional B)
  | .or A B => (ofPropositional A).or (ofPropositional B)
lemma ofPropositional_def (A : WeakKleeneFormula P) :
    ofPropositional A = match A with
      | .var p => var p | .neg B => (ofPropositional B).neg
      | .and B C => (ofPropositional B).and (ofPropositional C)
      | .or B C => (ofPropositional B).or (ofPropositional C) := by cases A <;> rfl
@[simp, grind =] theorem ofPropositional_var (p : P) :
    ofPropositional (.var p : WeakKleeneFormula P) = var p := rfl
@[simp, grind =] theorem ofPropositional_neg (A : WeakKleeneFormula P) :
    ofPropositional A.neg = (ofPropositional A).neg := rfl
@[simp, grind =] theorem ofPropositional_and (A B : WeakKleeneFormula P) :
    ofPropositional (A.and B) = (ofPropositional A).and (ofPropositional B) := rfl
@[simp, grind =] theorem ofPropositional_or (A B : WeakKleeneFormula P) :
    ofPropositional (A.or B) = (ofPropositional A).or (ofPropositional B) := rfl
@[simp, grind =] theorem map_ofPropositional (f : P → Q) (B : WeakKleeneFormula P) :
    (ofPropositional B).map f = ofPropositional (B.map f) := by induction B <;> simp [*]

private def toProp? : ModalWeakKleeneFormula P → Option (WeakKleeneFormula P)
  | var p => some (.var p) | neg A => (toProp? A).map .neg | box _ => none
  | and A B => Option.map₂ .and (toProp? A) (toProp? B)
  | or A B => Option.map₂ .or (toProp? A) (toProp? B)
private lemma toProp?_ofPropositional (A : WeakKleeneFormula P) :
    toProp? (ofPropositional A) = some A := by induction A <;> simp [toProp?, *]

/-- The propositional embedding `ofPropositional` is injective. -/
theorem ofPropositional_injective : Function.Injective (ofPropositional (P := P)) := fun A B h ↦
  Option.some.inj (by rw [← toProp?_ofPropositional A, ← toProp?_ofPropositional B, h])
@[simp, grind =] theorem ofPropositional_inj {A B : WeakKleeneFormula P} :
    ofPropositional A = ofPropositional B ↔ A = B := ofPropositional_injective.eq_iff
@[simp, grind =] theorem varSet_ofPropositional (B : WeakKleeneFormula P) :
    (ofPropositional B).varSet = B.varSet := by induction B <;> simp [*]

/-! ### Three-Valued Kripke Semantics I (Deontic) and Four-Valued Case I Lift -/

section SemanticsI
variable {S : Type w}

/-- Case I three-valued Kripke valuation $\mathrm{Val}^{\mathfrak{M}}_{\mathtt{I}}(s, A)$:
`box A` evaluates at `s` to `.trueVal` if `A` is `.trueVal` at all `R`-successors, `.undef` if `A`
is `.undef` at some `R`-successor, and `.falseVal` otherwise. -/
noncomputable def evalI (R : S → S → Prop) (V : S → P → Kleene3) :
    ModalWeakKleeneFormula P → S → Kleene3
  | var p, s => V s p | neg A, s => Kleene3.wkNeg (A.evalI R V s)
  | and A B, s => Kleene3.wkAnd (A.evalI R V s) (B.evalI R V s)
  | or A B, s => Kleene3.wkOr (A.evalI R V s) (B.evalI R V s)
  | box A, s =>
    @ite _ (∀ t : S, R s t → A.evalI R V t = .trueVal) (Classical.propDecidable _) .trueVal
      (@ite _ (∃ t : S, R s t ∧ A.evalI R V t = .undef) (Classical.propDecidable _) .undef
        .falseVal)

section EvalISimp
variable (R : S → S → Prop) (V : S → P → Kleene3) (A B : ModalWeakKleeneFormula P) (s : S)
lemma evalI_def : A.evalI R V s = match A with
    | var p => V s p | neg C => Kleene3.wkNeg (C.evalI R V s)
    | and C D => Kleene3.wkAnd (C.evalI R V s) (D.evalI R V s)
    | or C D => Kleene3.wkOr (C.evalI R V s) (D.evalI R V s)
    | box C =>
      @ite _ (∀ t : S, R s t → C.evalI R V t = .trueVal) (Classical.propDecidable _) .trueVal
        (@ite _ (∃ t : S, R s t ∧ C.evalI R V t = .undef) (Classical.propDecidable _) .undef
          .falseVal) := by cases A <;> rfl
@[simp, grind =] theorem evalI_var (p : P) : (var p).evalI R V s = V s p := rfl
@[simp, grind =] theorem evalI_neg : A.neg.evalI R V s = Kleene3.wkNeg (A.evalI R V s) := rfl
@[simp, grind =] theorem evalI_and :
    (A.and B).evalI R V s = Kleene3.wkAnd (A.evalI R V s) (B.evalI R V s) := rfl
@[simp, grind =] theorem evalI_or :
    (A.or B).evalI R V s = Kleene3.wkOr (A.evalI R V s) (B.evalI R V s) := rfl
lemma evalI_box : A.box.evalI R V s =
    @ite _ (∀ t : S, R s t → A.evalI R V t = .trueVal) (Classical.propDecidable _) .trueVal
      (@ite _ (∃ t : S, R s t ∧ A.evalI R V t = .undef) (Classical.propDecidable _) .undef
        .falseVal) := rfl
end EvalISimp

section EvalILemmas
variable {R : S → S → Prop} {V : S → P → Kleene3} {s : S} {A B : ModalWeakKleeneFormula P}
@[simp, grind =] theorem evalI_box_eq_trueVal_iff :
    A.box.evalI R V s = .trueVal ↔ ∀ t : S, R s t → A.evalI R V t = .trueVal := by
  classical rw [evalI_box]; split_ifs <;> simp_all
@[simp, grind =] theorem evalI_box_eq_undef_iff :
    A.box.evalI R V s = .undef ↔ ∃ t : S, R s t ∧ A.evalI R V t = .undef := by
  classical rw [evalI_box]; split_ifs with h₁ h₂
  · exact ⟨by simp, fun ⟨t, hR, hu⟩ ↦ absurd (h₁ t hR) (by rw [hu]; decide)⟩
  · simp [h₂]
  · simp [h₂]
@[grind =] theorem evalI_box_ne_undef_iff :
    A.box.evalI R V s ≠ .undef ↔ ∀ t : S, R s t → A.evalI R V t ≠ .undef := by
  rw [Ne, evalI_box_eq_undef_iff]; push Not; rfl
@[simp, grind =] theorem evalI_box_eq_falseVal_iff : A.box.evalI R V s = .falseVal ↔
    (∀ t : S, R s t → A.evalI R V t ≠ .undef) ∧ ∃ t : S, R s t ∧ A.evalI R V t = .falseVal := by
  classical rw [evalI_box]; split_ifs with h₁ h₂
  · exact ⟨by simp, fun ⟨_, t, hR, hf⟩ ↦ absurd (h₁ t hR) (by rw [hf]; decide)⟩
  · exact ⟨by simp, fun ⟨hu, _⟩ ↦ let ⟨t, hR, hut⟩ := h₂; hu t hR hut⟩
  · simp only [true_iff]; push Not at h₁ h₂; obtain ⟨t, hR, hnt⟩ := h₁; have hnu := h₂ t hR
    refine ⟨h₂, t, hR, ?_⟩; cases hval : A.evalI R V t <;> simp_all
end EvalILemmas

@[simp, grind =] theorem evalI_map (f : P → Q) (R : S → S → Prop) (V : S → Q → Kleene3)
    (A : ModalWeakKleeneFormula P) (s : S) :
    (A.map f).evalI R V s = A.evalI R (fun w p ↦ V w (f p)) s := by
  induction A generalizing s with
  | box _ ih => rw [map_box, evalI_box, evalI_box, funext ih]
  | _ => simp [*]

/-- Coincidence lemma for `evalI`: `A.evalI R V s` depends only on `V` restricted to `A.varSet`. -/
theorem evalI_congr {R : S → S → Prop} {V₁ V₂ : S → P → Kleene3} {A : ModalWeakKleeneFormula P}
    (h : ∀ (w : S), ∀ p ∈ A.varSet, V₁ w p = V₂ w p) (s : S) :
    A.evalI R V₁ s = A.evalI R V₂ s := by
  induction A generalizing s with
  | var p => exact h s p rfl
  | neg _ ih => simp [ih h s]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [ih₁ (fun w p hp ↦ h w p (Set.mem_union_left _ hp)) s,
      ih₂ (fun w p hp ↦ h w p (Set.mem_union_right _ hp)) s]
  | box _ ih => rw [evalI_box, evalI_box, funext (ih h)]

/-- `evalI` on an embedded propositional formula coincides with propositional `eval` at `s`. -/
@[simp, grind =] theorem evalI_ofPropositional (R : S → S → Prop) (V : S → P → Kleene3)
    (B : WeakKleeneFormula P) (s : S) :
    (ofPropositional B).evalI R V s = B.eval (V s) := by induction B <;> simp [*]

/-- Pointed satisfaction $\mathfrak{M}, s \vDash_{\mathtt{I}} A$ (`A.evalI R V s = .trueVal`). -/
def SatisfiesI (R : S → S → Prop) (V : S → P → Kleene3) (s : S)
    (A : ModalWeakKleeneFormula P) : Prop := A.evalI R V s = .trueVal
lemma satisfiesI_def (R : S → S → Prop) (V : S → P → Kleene3) (s : S)
    (A : ModalWeakKleeneFormula P) : A.SatisfiesI R V s = (A.evalI R V s = .trueVal) := rfl

section SatisfiesILemmas
variable {R : S → S → Prop} {V : S → P → Kleene3} {s : S} {A B : ModalWeakKleeneFormula P}
@[simp, grind =] theorem satisfiesI_iff : A.SatisfiesI R V s ↔ A.evalI R V s = .trueVal := Iff.rfl
theorem satisfiesI_var {p : P} : (var p).SatisfiesI R V s ↔ V s p = .trueVal := Iff.rfl
theorem satisfiesI_neg_iff : A.neg.SatisfiesI R V s ↔ A.evalI R V s = .falseVal := by simp
theorem satisfiesI_and :
    (A.and B).SatisfiesI R V s ↔ A.SatisfiesI R V s ∧ B.SatisfiesI R V s := by simp
theorem satisfiesI_or : (A.or B).SatisfiesI R V s ↔
    A.evalI R V s ≠ .undef ∧ B.evalI R V s ≠ .undef ∧ (A.SatisfiesI R V s ∨ B.SatisfiesI R V s) :=
  by simp
/-- Three-branch satisfaction decomposition for `A.or B` under Semantics I. -/
theorem satisfiesI_or_iff_cases : (A.or B).SatisfiesI R V s ↔
    (A.SatisfiesI R V s ∧ B.SatisfiesI R V s) ∨ (A.SatisfiesI R V s ∧ B.neg.SatisfiesI R V s) ∨
      (A.neg.SatisfiesI R V s ∧ B.SatisfiesI R V s) := by
  simp only [satisfiesI_iff, evalI_or, evalI_neg, Kleene3.wkNeg_eq_trueVal_iff,
    Kleene3.wkOr_eq_trueVal_iff_disj]
theorem satisfiesI_neg_neg : A.neg.neg.SatisfiesI R V s ↔ A.SatisfiesI R V s := by simp
theorem satisfiesI_neg_or :
    (A.or B).neg.SatisfiesI R V s ↔ A.neg.SatisfiesI R V s ∧ B.neg.SatisfiesI R V s := by simp
theorem satisfiesI_neg_and :
    (A.and B).neg.SatisfiesI R V s ↔ (A.neg.or B.neg).SatisfiesI R V s := by
  simp [Kleene3.wkNeg_wkAnd]
theorem satisfiesI_or_neg_self_iff : (A.or A.neg).SatisfiesI R V s ↔ A.evalI R V s ≠ .undef := by
  simp only [satisfiesI_iff, evalI_or, evalI_neg, Kleene3.wkOr_wkNeg_self_eq_trueVal_iff]
theorem satisfiesI_or_satisfiesI_neg_iff :
    A.SatisfiesI R V s ∨ A.neg.SatisfiesI R V s ↔ A.evalI R V s ≠ .undef := by
  simp only [satisfiesI_iff, evalI_neg, Kleene3.wkNeg_eq_trueVal_iff]
  cases A.evalI R V s <;> simp
theorem satisfiesI_box : A.box.SatisfiesI R V s ↔ ∀ t : S, R s t → A.SatisfiesI R V t := by simp
theorem satisfiesI_neg_box : A.box.neg.SatisfiesI R V s ↔
    (∀ t : S, R s t → A.evalI R V t ≠ .undef) ∧ ∃ t : S, R s t ∧ A.neg.SatisfiesI R V t := by simp
theorem satisfiesI_neg_box_iff_or : A.box.neg.SatisfiesI R V s ↔
    (∀ t : S, R s t → A.SatisfiesI R V t ∨ A.neg.SatisfiesI R V t) ∧
      ∃ t : S, R s t ∧ A.neg.SatisfiesI R V t := by
  simp only [satisfiesI_neg_box, satisfiesI_or_satisfiesI_neg_iff]
/-- Semantic equivalence of `□A ∨ ¬□A` and `□(A ∨ ¬A)` under Semantics I. -/
theorem satisfiesI_box_or_neg_box_iff :
    (A.box.or A.box.neg).SatisfiesI R V s ↔ ((A.or A.neg).box).SatisfiesI R V s := by
  simp only [satisfiesI_or_neg_self_iff, evalI_box_ne_undef_iff, satisfiesI_box]
/-- Reflexivity of `R` validates modal elimination `□A → A` under Semantics I. -/
theorem satisfiesI_of_box_of_refl (hr : Std.Refl R) (h : A.box.SatisfiesI R V s) :
    A.SatisfiesI R V s := satisfiesI_box.mp h s (hr.refl s)
/-- Transitivity of `R` propagates `A.box.SatisfiesI R V` along `R`-transitions. -/
theorem satisfiesI_box_of_trans (htr : IsTrans S R) {t : S} (hst : R s t)
    (h : A.box.SatisfiesI R V s) : A.box.SatisfiesI R V t :=
  satisfiesI_box.mpr fun u htu ↦ satisfiesI_box.mp h u (htr.trans s t u hst htu)
/-- No pointed Kripke model simultaneously satisfies `A` and `A.neg` under Semantics I. -/
theorem not_satisfiesI_and_satisfiesI_neg : ¬ (A.SatisfiesI R V s ∧ A.neg.SatisfiesI R V s) := by
  simp only [satisfiesI_iff, evalI_neg, Kleene3.wkNeg_eq_trueVal_iff]
  rintro ⟨h₁, h₂⟩; exact absurd (h₁.symm.trans h₂) nofun
/-- Propositional formulas satisfy `SatisfiesI` at `s` iff satisfied by `V s` in Weak Kleene. -/
@[grind =] theorem satisfiesI_ofPropositional {C : WeakKleeneFormula P} :
    (ofPropositional C).SatisfiesI R V s ↔ C.Satisfies (V s) := by simp
end SatisfiesILemmas
end SemanticsI

/-- Semantic entailment $\Gamma \vDash_{\mathtt{I}} A$ over all three-valued Kripke models. -/
def EntailsI (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) : Prop :=
  ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3) (s : S),
    (∀ B ∈ Γ, B.SatisfiesI R V s) → A.SatisfiesI R V s
lemma entailsI_def (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) :
    EntailsI Γ A = ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3) (s : S),
      (∀ B ∈ Γ, B.SatisfiesI R V s) → A.SatisfiesI R V s := rfl

/-- Semantic entailment over reflexive and transitive ($\mathsf{S4}$) Kripke frames (Case I). -/
def EntailsIS4 (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) : Prop :=
  ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
    Std.Refl R → IsTrans S R → ∀ s : S, (∀ B ∈ Γ, B.SatisfiesI R V s) → A.SatisfiesI R V s
lemma entailsIS4_def (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) :
    EntailsIS4 Γ A = ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      Std.Refl R → IsTrans S R → ∀ s : S, (∀ B ∈ Γ, B.SatisfiesI R V s) → A.SatisfiesI R V s := rfl

section EntailsILemmas
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
@[simp, grind =] theorem entailsI_iff :
    EntailsI Γ A ↔ ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3) (s : S),
      (∀ B ∈ Γ, B.SatisfiesI R V s) → A.SatisfiesI R V s := Iff.rfl
theorem EntailsI.satisfiesI (h : EntailsI Γ A) {S : Type u} {R : S → S → Prop}
    {V : S → P → Kleene3} {s : S} (hΓ : ∀ B ∈ Γ, B.SatisfiesI R V s) : A.SatisfiesI R V s :=
  @h S ⟨s⟩ R V s hΓ
theorem EntailsI.of_mem (h : A ∈ Γ) : EntailsI Γ A := fun _ _ _ _ _ hΓ ↦ hΓ A h
theorem EntailsI.mono (hsub : Γ ⊆ Δ) (h : EntailsI Γ A) : EntailsI Δ A :=
  fun S _ R V s hΔ ↦ h S R V s fun B hB ↦ hΔ B (hsub hB)
theorem EntailsI.cut (hΓ : ∀ B ∈ Δ, EntailsI Γ B) (hΔ : EntailsI Δ A) : EntailsI Γ A :=
  fun S _ R V s hs ↦ hΔ S R V s fun B hB ↦ hΓ B hB S R V s hs
@[simp, grind =] theorem entailsIS4_iff :
    EntailsIS4 Γ A ↔ ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      Std.Refl R → IsTrans S R → ∀ s : S,
        (∀ B ∈ Γ, B.SatisfiesI R V s) → A.SatisfiesI R V s := Iff.rfl
theorem entailsIS4_iff_forall :
    EntailsIS4 Γ A ↔ ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      (∀ s : S, R s s) → (∀ s t w : S, R s t → R t w → R s w) →
        ∀ s : S, (∀ B ∈ Γ, B.SatisfiesI R V s) → A.SatisfiesI R V s :=
  ⟨fun h S _ R V hr htr s hΓ ↦ h S R V ⟨hr⟩ ⟨htr⟩ s hΓ,
    fun h S _ R V hr htr s hΓ ↦ h S R V hr.refl htr.trans s hΓ⟩
theorem EntailsIS4.satisfiesI (h : EntailsIS4 Γ A) {S : Type u} {R : S → S → Prop}
    {V : S → P → Kleene3} (hr : ∀ w : S, R w w)
    (htr : ∀ w₁ w₂ w₃ : S, R w₁ w₂ → R w₂ w₃ → R w₁ w₃) {s : S}
    (hΓ : ∀ B ∈ Γ, B.SatisfiesI R V s) : A.SatisfiesI R V s := @h S ⟨s⟩ R V ⟨hr⟩ ⟨htr⟩ s hΓ
theorem EntailsI.entailsIS4 (h : EntailsI Γ A) : EntailsIS4 Γ A :=
  fun S _ R V _ _ s hΓ ↦ h S R V s hΓ
theorem EntailsIS4.of_mem (h : A ∈ Γ) : EntailsIS4 Γ A := (EntailsI.of_mem h).entailsIS4
theorem EntailsIS4.mono (hsub : Γ ⊆ Δ) (h : EntailsIS4 Γ A) : EntailsIS4 Δ A :=
  fun S _ R V hr htr s hΔ ↦ h S R V hr htr s fun B hB ↦ hΔ B (hsub hB)
theorem EntailsIS4.cut (hΓ : ∀ B ∈ Δ, EntailsIS4 Γ B) (hΔ : EntailsIS4 Δ A) : EntailsIS4 Γ A :=
  fun S _ R V hr htr s hs ↦ hΔ S R V hr htr s fun B hB ↦ hΓ B hB S R V hr htr s hs
end EntailsILemmas

theorem entailsI_pair_contradiction (A B : ModalWeakKleeneFormula P) : EntailsI {A, A.neg} B :=
  fun _ _ _ _ _ h ↦ False.elim <| not_satisfiesI_and_satisfiesI_neg
    ⟨h A (Set.mem_insert _ _), h A.neg (Set.mem_insert_of_mem _ rfl)⟩

section FourValuedI
variable {S : Type w}

/-- Case I classical first-coordinate Boolean valuation $\mathrm{Val}_1^{V_4}(A)$ across `(S, R)`,
evaluating `box A` universally over all `R`-successors. -/
noncomputable def evalClassicalI (R : S → S → Prop) (V₄ : S → P → Bool × Bool) :
    ModalWeakKleeneFormula P → S → Bool
  | var p, s => (V₄ s p).1 | neg A, s => !(A.evalClassicalI R V₄ s)
  | and A B, s => A.evalClassicalI R V₄ s && B.evalClassicalI R V₄ s
  | or A B, s => A.evalClassicalI R V₄ s || B.evalClassicalI R V₄ s
  | box A, s =>
    @ite _ (∀ t : S, R s t → A.evalClassicalI R V₄ t = true) (Classical.propDecidable _)
      true false

/-- Case I false-infectious second-coordinate Boolean valuation $\mathrm{Val}_2^{V_4}(A)$ across
`(S, R)`, evaluating `box A` universally over all `R`-successors. -/
noncomputable def evalInfectiousI (R : S → S → Prop) (V₄ : S → P → Bool × Bool) :
    ModalWeakKleeneFormula P → S → Bool
  | var p, s => (V₄ s p).2 | neg A, s => A.evalInfectiousI R V₄ s
  | and A B, s | or A B, s => A.evalInfectiousI R V₄ s && B.evalInfectiousI R V₄ s
  | box A, s =>
    @ite _ (∀ t : S, R s t → A.evalInfectiousI R V₄ t = true) (Classical.propDecidable _)
      true false

section FourISimp
variable (R : S → S → Prop) (V₄ : S → P → Bool × Bool) (A B : ModalWeakKleeneFormula P) (s : S)
lemma evalClassicalI_def : A.evalClassicalI R V₄ s = match A with
    | var p => (V₄ s p).1 | neg C => !(C.evalClassicalI R V₄ s)
    | and C D => C.evalClassicalI R V₄ s && D.evalClassicalI R V₄ s
    | or C D => C.evalClassicalI R V₄ s || D.evalClassicalI R V₄ s
    | box C =>
      @ite _ (∀ t : S, R s t → C.evalClassicalI R V₄ t = true) (Classical.propDecidable _)
        true false := by cases A <;> rfl
@[simp, grind =] theorem evalClassicalI_var (p : P) : (var p).evalClassicalI R V₄ s = (V₄ s p).1 :=
  rfl
@[simp, grind =] theorem evalClassicalI_neg :
    A.neg.evalClassicalI R V₄ s = !(A.evalClassicalI R V₄ s) := rfl
@[simp, grind =] theorem evalClassicalI_and :
    (A.and B).evalClassicalI R V₄ s = (A.evalClassicalI R V₄ s && B.evalClassicalI R V₄ s) := rfl
@[simp, grind =] theorem evalClassicalI_or :
    (A.or B).evalClassicalI R V₄ s = (A.evalClassicalI R V₄ s || B.evalClassicalI R V₄ s) := rfl
lemma evalClassicalI_box : A.box.evalClassicalI R V₄ s =
    @ite _ (∀ t : S, R s t → A.evalClassicalI R V₄ t = true) (Classical.propDecidable _)
      true false := rfl
lemma evalInfectiousI_def : A.evalInfectiousI R V₄ s = match A with
    | var p => (V₄ s p).2 | neg C => C.evalInfectiousI R V₄ s
    | and C D | or C D => C.evalInfectiousI R V₄ s && D.evalInfectiousI R V₄ s
    | box C =>
      @ite _ (∀ t : S, R s t → C.evalInfectiousI R V₄ t = true) (Classical.propDecidable _)
        true false := by cases A <;> rfl
@[simp, grind =] theorem evalInfectiousI_var (p : P) :
    (var p).evalInfectiousI R V₄ s = (V₄ s p).2 := rfl
@[simp, grind =] theorem evalInfectiousI_neg :
    A.neg.evalInfectiousI R V₄ s = A.evalInfectiousI R V₄ s := rfl
@[simp, grind =] theorem evalInfectiousI_and :
    (A.and B).evalInfectiousI R V₄ s = (A.evalInfectiousI R V₄ s && B.evalInfectiousI R V₄ s) := rfl
@[simp, grind =] theorem evalInfectiousI_or :
    (A.or B).evalInfectiousI R V₄ s = (A.evalInfectiousI R V₄ s && B.evalInfectiousI R V₄ s) := rfl
lemma evalInfectiousI_box : A.box.evalInfectiousI R V₄ s =
    @ite _ (∀ t : S, R s t → A.evalInfectiousI R V₄ t = true) (Classical.propDecidable _)
      true false := rfl
end FourISimp

section FourIBox
variable {R : S → S → Prop} {V₄ : S → P → Bool × Bool} {A : ModalWeakKleeneFormula P} {s : S}
@[simp, grind =] theorem evalClassicalI_box_eq_true_iff :
    A.box.evalClassicalI R V₄ s = true ↔ ∀ t : S, R s t → A.evalClassicalI R V₄ t = true := by
  classical rw [evalClassicalI_box]; split_ifs <;> simp_all
@[simp, grind =] theorem evalClassicalI_box_eq_false_iff :
    A.box.evalClassicalI R V₄ s = false ↔ ∃ t : S, R s t ∧ A.evalClassicalI R V₄ t = false := by
  rw [← Bool.not_eq_true, evalClassicalI_box_eq_true_iff]; push Not; simp
@[simp, grind =] theorem evalInfectiousI_box_eq_true_iff :
    A.box.evalInfectiousI R V₄ s = true ↔ ∀ t : S, R s t → A.evalInfectiousI R V₄ t = true := by
  classical rw [evalInfectiousI_box]; split_ifs <;> simp_all
@[simp, grind =] theorem evalInfectiousI_box_eq_false_iff :
    A.box.evalInfectiousI R V₄ s = false ↔ ∃ t : S, R s t ∧ A.evalInfectiousI R V₄ t = false := by
  rw [← Bool.not_eq_true, evalInfectiousI_box_eq_true_iff]; push Not; simp
end FourIBox

/-- Case I four-valued modal compression theorem: compressing
`(A.evalClassicalI R V₄ s, A.evalInfectiousI R V₄ s)` coincides with `evalI` under
`fun w p ↦ Kleene3.ofBoolPair (V₄ w p)`. -/
theorem ofBoolPair_evalClassicalI_evalInfectiousI (R : S → S → Prop)
    (V₄ : S → P → Bool × Bool) (A : ModalWeakKleeneFormula P) (s : S) :
    Kleene3.ofBoolPair (A.evalClassicalI R V₄ s, A.evalInfectiousI R V₄ s) =
      A.evalI R (fun w p ↦ Kleene3.ofBoolPair (V₄ w p)) s := by
  induction A generalizing s with
  | var _ => rfl
  | neg B ih =>
    rw [evalClassicalI_neg, evalInfectiousI_neg, evalI_neg, ← ih, ← Kleene3.ofBoolPair_fourNeg]; rfl
  | and B C ihB ihC =>
    rw [evalClassicalI_and, evalInfectiousI_and, evalI_and, ← ihB, ← ihC,
      ← Kleene3.ofBoolPair_fourAnd]; rfl
  | or B C ihB ihC =>
    rw [evalClassicalI_or, evalInfectiousI_or, evalI_or, ← ihB, ← ihC,
      ← Kleene3.ofBoolPair_fourOr]; rfl
  | box B ih =>
    cases h₂ : B.box.evalInfectiousI R V₄ s
    · rw [Kleene3.ofBoolPair_eq_undef_iff.mpr rfl, eq_comm, evalI_box_eq_undef_iff]
      obtain ⟨t, hR, ht⟩ := evalInfectiousI_box_eq_false_iff.mp h₂
      exact ⟨t, hR, by rw [← ih t]; exact Kleene3.ofBoolPair_eq_undef_iff.mpr ht⟩
    · have h₂all := evalInfectiousI_box_eq_true_iff.mp h₂
      cases h₁ : B.box.evalClassicalI R V₄ s
      · rw [Kleene3.ofBoolPair_false_true, eq_comm, evalI_box_eq_falseVal_iff]
        obtain ⟨t, hR, ht⟩ := evalClassicalI_box_eq_false_iff.mp h₁
        refine ⟨fun u hu ↦ ?_, t, hR, ?_⟩
        · rw [← ih u, Ne, Kleene3.ofBoolPair_eq_undef_iff, h₂all u hu]; simp
        · rw [← ih t, ht, h₂all t hR, Kleene3.ofBoolPair_false_true]
      · rw [Kleene3.ofBoolPair_true_true, eq_comm, evalI_box_eq_trueVal_iff]
        have h₁all := evalClassicalI_box_eq_true_iff.mp h₁
        intro t hR; rw [← ih t, h₁all t hR, h₂all t hR, Kleene3.ofBoolPair_true_true]

theorem satisfiesI_ofBoolPair_iff {R : S → S → Prop} {V₄ : S → P → Bool × Bool} {s : S}
    {A : ModalWeakKleeneFormula P} :
    A.SatisfiesI R (fun w p ↦ Kleene3.ofBoolPair (V₄ w p)) s ↔
      A.evalClassicalI R V₄ s = true ∧ A.evalInfectiousI R V₄ s = true := by
  rw [satisfiesI_iff, ← ofBoolPair_evalClassicalI_evalInfectiousI,
    Kleene3.ofBoolPair_eq_trueVal_iff, Prod.mk.injEq]
end FourValuedI

/-! ### Three-Valued Kripke Model--II, Semantics II (Epistemic), and Four-Valued Case II Lift -/

section SemanticsII
variable {S : Type w}

/-- Three-valued Kripke Model--II condition: atomic undefinedness reflects backward along `R`
(equivalently, atomic definedness persists forward along `R`). -/
def IsModelII (R : S → S → Prop) (V : S → P → Kleene3) : Prop :=
  ∀ (s : S) (p : P), V s p = .undef → ∀ t : S, R t s → V t p = .undef
lemma isModelII_def (R : S → S → Prop) (V : S → P → Kleene3) :
    IsModelII R V = (∀ (s : S) (p : P), V s p = .undef → ∀ t : S, R t s → V t p = .undef) := rfl
@[simp, grind =] theorem isModelII_iff {R : S → S → Prop} {V : S → P → Kleene3} :
    IsModelII R V ↔ ∀ (s : S) (p : P), V s p = .undef → ∀ t : S, R t s → V t p = .undef := Iff.rfl

/-- Contrapositive forward-persistence characterization of `IsModelII`. -/
theorem isModelII_iff_ne_undef_of_rel {R : S → S → Prop} {V : S → P → Kleene3} :
    IsModelII R V ↔ ∀ (t s : S) (p : P), R t s → V t p ≠ .undef → V s p ≠ .undef := by
  rw [isModelII_iff]
  exact ⟨fun h t s p hR hne hs ↦ hne (h s p hs t hR),
    fun h s p hs t hR ↦ Classical.byContradiction fun hne ↦ h t s p hR hne hs⟩

/-- Case II three-valued Kripke valuation $\mathrm{Val}^{\mathfrak{M}_{\mathtt{II}}}_{\mathtt{II}}
(s, A)$: `box A` evaluates at `s` to `.trueVal` if `A` is defined at `s` and `.trueVal` at all
`R`-successors, `.undef` if `A` is `.undef` at `s`, and `.falseVal` otherwise. -/
noncomputable def evalII (R : S → S → Prop) (V : S → P → Kleene3) :
    ModalWeakKleeneFormula P → S → Kleene3
  | var p, s => V s p | neg A, s => Kleene3.wkNeg (A.evalII R V s)
  | and A B, s => Kleene3.wkAnd (A.evalII R V s) (B.evalII R V s)
  | or A B, s => Kleene3.wkOr (A.evalII R V s) (B.evalII R V s)
  | box A, s =>
    @ite _ (A.evalII R V s ≠ .undef ∧ ∀ t : S, R s t → A.evalII R V t = .trueVal)
      (Classical.propDecidable _) .trueVal
      (@ite _ (A.evalII R V s = .undef) (Classical.propDecidable _) .undef .falseVal)

section EvalIISimp
variable (R : S → S → Prop) (V : S → P → Kleene3) (A B : ModalWeakKleeneFormula P) (s : S)
lemma evalII_def : A.evalII R V s = match A with
    | var p => V s p | neg C => Kleene3.wkNeg (C.evalII R V s)
    | and C D => Kleene3.wkAnd (C.evalII R V s) (D.evalII R V s)
    | or C D => Kleene3.wkOr (C.evalII R V s) (D.evalII R V s)
    | box C =>
      @ite _ (C.evalII R V s ≠ .undef ∧ ∀ t : S, R s t → C.evalII R V t = .trueVal)
        (Classical.propDecidable _) .trueVal
        (@ite _ (C.evalII R V s = .undef) (Classical.propDecidable _) .undef .falseVal) := by
  cases A <;> rfl
@[simp, grind =] theorem evalII_var (p : P) : (var p).evalII R V s = V s p := rfl
@[simp, grind =] theorem evalII_neg : A.neg.evalII R V s = Kleene3.wkNeg (A.evalII R V s) := rfl
@[simp, grind =] theorem evalII_and :
    (A.and B).evalII R V s = Kleene3.wkAnd (A.evalII R V s) (B.evalII R V s) := rfl
@[simp, grind =] theorem evalII_or :
    (A.or B).evalII R V s = Kleene3.wkOr (A.evalII R V s) (B.evalII R V s) := rfl
lemma evalII_box : A.box.evalII R V s =
    @ite _ (A.evalII R V s ≠ .undef ∧ ∀ t : S, R s t → A.evalII R V t = .trueVal)
      (Classical.propDecidable _) .trueVal
      (@ite _ (A.evalII R V s = .undef) (Classical.propDecidable _) .undef .falseVal) := rfl
end EvalIISimp

section EvalIILemmas
variable {R : S → S → Prop} {V : S → P → Kleene3} {s : S} {A : ModalWeakKleeneFormula P}
@[simp, grind =] theorem evalII_box_eq_trueVal_iff : A.box.evalII R V s = .trueVal ↔
    A.evalII R V s ≠ .undef ∧ ∀ t : S, R s t → A.evalII R V t = .trueVal := by
  classical rw [evalII_box]; split_ifs <;> simp_all
@[simp, grind =] theorem evalII_box_eq_undef_iff :
    A.box.evalII R V s = .undef ↔ A.evalII R V s = .undef := by
  classical rw [evalII_box]; split_ifs with h₁ h₂
  · exact ⟨by simp, fun hu ↦ absurd hu h₁.1⟩
  · simp [h₂]
  · simp [h₂]
@[grind =] theorem evalII_box_ne_undef_iff :
    A.box.evalII R V s ≠ .undef ↔ A.evalII R V s ≠ .undef := not_congr evalII_box_eq_undef_iff
@[simp, grind =] theorem evalII_box_eq_falseVal_iff : A.box.evalII R V s = .falseVal ↔
    A.evalII R V s ≠ .undef ∧ ∃ t : S, R s t ∧ A.evalII R V t ≠ .trueVal := by
  classical rw [evalII_box]; split_ifs with h₁ h₂
  · exact ⟨by simp, fun ⟨_, t, hR, hnt⟩ ↦ hnt (h₁.2 t hR)⟩
  · simp [h₂]
  · simp only [true_iff]
    have hnot : ¬ ∀ t : S, R s t → A.evalII R V t = .trueVal := fun hall ↦ h₁ ⟨h₂, hall⟩
    push Not at hnot; exact ⟨h₂, hnot⟩
/-- Local infectiousness of `undef` under Semantics II: `A.evalII R V s = .undef` iff some atom in
`A.varSet` is `.undef` at world `s`. -/
theorem evalII_eq_undef_iff : A.evalII R V s = .undef ↔ ∃ p ∈ A.varSet, V s p = .undef := by
  induction A with
  | var _ => simp
  | neg _ ih | box _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, or_and_right, exists_or]
theorem evalII_ne_undef_iff : A.evalII R V s ≠ .undef ↔ ∀ p ∈ A.varSet, V s p ≠ .undef := by
  rw [Ne, evalII_eq_undef_iff]; push Not; rfl
/-- Formula-level definedness persistence in a Kripke Model--II. -/
theorem IsModelII.evalII_ne_undef_of_rel (hM : IsModelII R V) {t : S} (hR : R t s)
    (hu : A.evalII R V t ≠ .undef) : A.evalII R V s ≠ .undef := by
  rw [evalII_ne_undef_iff] at hu ⊢
  exact fun p hp ↦ isModelII_iff_ne_undef_of_rel.mp hM t s p hR (hu p hp)
theorem IsModelII.evalII_box_eq_falseVal_iff (hM : IsModelII R V) :
    A.box.evalII R V s = .falseVal ↔
      A.evalII R V s ≠ .undef ∧ ∃ t : S, R s t ∧ A.evalII R V t = .falseVal := by
  rw [ModalWeakKleeneFormula.evalII_box_eq_falseVal_iff]
  refine ⟨fun ⟨hu, t, hR, hnt⟩ ↦ ?_, fun ⟨hu, t, hR, hf⟩ ↦ ⟨hu, t, hR, by rw [hf]; decide⟩⟩
  have hut : A.evalII R V t ≠ .undef := hM.evalII_ne_undef_of_rel hR hu
  refine ⟨hu, t, hR, ?_⟩; cases hval : A.evalII R V t <;> simp_all
end EvalIILemmas

@[simp, grind =] theorem evalII_map (f : P → Q) (R : S → S → Prop) (V : S → Q → Kleene3)
    (A : ModalWeakKleeneFormula P) (s : S) :
    (A.map f).evalII R V s = A.evalII R (fun w p ↦ V w (f p)) s := by
  induction A generalizing s with
  | box _ ih => rw [map_box, evalII_box, evalII_box, ih s, funext ih]
  | _ => simp [*]

/-- Coincidence lemma for `evalII`: `A.evalII R V s` depends only on `V` on `A.varSet`. -/
theorem evalII_congr {R : S → S → Prop} {V₁ V₂ : S → P → Kleene3} {A : ModalWeakKleeneFormula P}
    (h : ∀ (w : S), ∀ p ∈ A.varSet, V₁ w p = V₂ w p) (s : S) :
    A.evalII R V₁ s = A.evalII R V₂ s := by
  induction A generalizing s with
  | var p => exact h s p rfl
  | neg _ ih => simp [ih h s]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [ih₁ (fun w p hp ↦ h w p (Set.mem_union_left _ hp)) s,
      ih₂ (fun w p hp ↦ h w p (Set.mem_union_right _ hp)) s]
  | box _ ih => rw [evalII_box, evalII_box, funext (ih h)]

/-- `evalII` on an embedded propositional formula coincides with propositional `eval` at `s`. -/
@[simp, grind =] theorem evalII_ofPropositional (R : S → S → Prop) (V : S → P → Kleene3)
    (B : WeakKleeneFormula P) (s : S) :
    (ofPropositional B).evalII R V s = B.eval (V s) := by induction B <;> simp [*]

/-- Pointed satisfaction $\mathfrak{M}_{\mathtt{II}}, s \vDash_{\mathtt{II}} A$ under Semantics II
(`A.evalII R V s = .trueVal`). -/
def SatisfiesII (R : S → S → Prop) (V : S → P → Kleene3) (s : S)
    (A : ModalWeakKleeneFormula P) : Prop := A.evalII R V s = .trueVal
lemma satisfiesII_def (R : S → S → Prop) (V : S → P → Kleene3) (s : S)
    (A : ModalWeakKleeneFormula P) : A.SatisfiesII R V s = (A.evalII R V s = .trueVal) := rfl

section SatisfiesIILemmas
variable {R : S → S → Prop} {V : S → P → Kleene3} {s : S} {A B : ModalWeakKleeneFormula P}
@[simp, grind =] theorem satisfiesII_iff :
    A.SatisfiesII R V s ↔ A.evalII R V s = .trueVal := Iff.rfl
theorem satisfiesII_var {p : P} : (var p).SatisfiesII R V s ↔ V s p = .trueVal := Iff.rfl
theorem satisfiesII_neg_iff : A.neg.SatisfiesII R V s ↔ A.evalII R V s = .falseVal := by simp
theorem satisfiesII_and :
    (A.and B).SatisfiesII R V s ↔ A.SatisfiesII R V s ∧ B.SatisfiesII R V s := by simp
theorem satisfiesII_or : (A.or B).SatisfiesII R V s ↔
    A.evalII R V s ≠ .undef ∧ B.evalII R V s ≠ .undef ∧
      (A.SatisfiesII R V s ∨ B.SatisfiesII R V s) := by simp
/-- Three-branch satisfaction decomposition for `A.or B` under Semantics II. -/
theorem satisfiesII_or_iff_cases : (A.or B).SatisfiesII R V s ↔
    (A.SatisfiesII R V s ∧ B.SatisfiesII R V s) ∨
      (A.SatisfiesII R V s ∧ B.neg.SatisfiesII R V s) ∨
      (A.neg.SatisfiesII R V s ∧ B.SatisfiesII R V s) := by
  simp only [satisfiesII_iff, evalII_or, evalII_neg, Kleene3.wkNeg_eq_trueVal_iff,
    Kleene3.wkOr_eq_trueVal_iff_disj]
theorem satisfiesII_neg_neg : A.neg.neg.SatisfiesII R V s ↔ A.SatisfiesII R V s := by simp
theorem satisfiesII_neg_or :
    (A.or B).neg.SatisfiesII R V s ↔ A.neg.SatisfiesII R V s ∧ B.neg.SatisfiesII R V s := by simp
theorem satisfiesII_neg_and :
    (A.and B).neg.SatisfiesII R V s ↔ (A.neg.or B.neg).SatisfiesII R V s := by
  simp [Kleene3.wkNeg_wkAnd]
theorem satisfiesII_or_neg_self_iff : (A.or A.neg).SatisfiesII R V s ↔ A.evalII R V s ≠ .undef := by
  simp only [satisfiesII_iff, evalII_or, evalII_neg, Kleene3.wkOr_wkNeg_self_eq_trueVal_iff]
theorem satisfiesII_or_satisfiesII_neg_iff :
    A.SatisfiesII R V s ∨ A.neg.SatisfiesII R V s ↔ A.evalII R V s ≠ .undef := by
  simp only [satisfiesII_iff, evalII_neg, Kleene3.wkNeg_eq_trueVal_iff]
  cases A.evalII R V s <;> simp
theorem satisfiesII_box : A.box.SatisfiesII R V s ↔
    A.evalII R V s ≠ .undef ∧ ∀ t : S, R s t → A.SatisfiesII R V t := by simp
theorem satisfiesII_box_iff_or_neg_self : A.box.SatisfiesII R V s ↔
    (A.or A.neg).SatisfiesII R V s ∧ ∀ t : S, R s t → A.SatisfiesII R V t := by
  rw [satisfiesII_box, satisfiesII_or_neg_self_iff]
theorem satisfiesII_neg_box : A.box.neg.SatisfiesII R V s ↔
    A.evalII R V s ≠ .undef ∧ ∃ t : S, R s t ∧ ¬ A.SatisfiesII R V t := by simp
theorem satisfiesII_neg_box_iff_or : A.box.neg.SatisfiesII R V s ↔
    (A.SatisfiesII R V s ∨ A.neg.SatisfiesII R V s) ∧ ∃ t : S, R s t ∧ ¬ A.SatisfiesII R V t := by
  rw [satisfiesII_neg_box, satisfiesII_or_satisfiesII_neg_iff]
theorem IsModelII.satisfiesII_neg_box_iff (hM : IsModelII R V) : A.box.neg.SatisfiesII R V s ↔
    A.evalII R V s ≠ .undef ∧ ∃ t : S, R s t ∧ A.neg.SatisfiesII R V t := by
  simp only [satisfiesII_neg_iff, hM.evalII_box_eq_falseVal_iff]
/-- Semantic equivalence of `□A ∨ ¬□A` and `A ∨ ¬A` under Semantics II. -/
theorem satisfiesII_box_or_neg_box_iff :
    (A.box.or A.box.neg).SatisfiesII R V s ↔ (A.or A.neg).SatisfiesII R V s := by
  simp only [satisfiesII_or_neg_self_iff, evalII_box_ne_undef_iff]
/-- In any Kripke Model--II, `A ∨ ¬A` at world `s` implies `□(A ∨ ¬A)` at `s`. -/
theorem IsModelII.satisfiesII_box_or_neg_self_of_or_neg_self (hM : IsModelII R V)
    (h : (A.or A.neg).SatisfiesII R V s) : ((A.or A.neg).box).SatisfiesII R V s := by
  have hu : A.evalII R V s ≠ .undef := satisfiesII_or_neg_self_iff.mp h
  rw [satisfiesII_box]
  refine ⟨?_, fun t hR ↦ satisfiesII_or_neg_self_iff.mpr (hM.evalII_ne_undef_of_rel hR hu)⟩
  rw [satisfiesII_iff] at h; rw [h]; decide
/-- Reflexivity of `R` validates modal elimination `□A → A` under Semantics II. -/
theorem satisfiesII_of_box_of_refl (hr : Std.Refl R) (h : A.box.SatisfiesII R V s) :
    A.SatisfiesII R V s := (satisfiesII_box.mp h).2 s (hr.refl s)
/-- Transitivity of `R` propagates `A.box.SatisfiesII R V` along `R`-transitions. -/
theorem satisfiesII_box_of_trans (htr : IsTrans S R) {t : S} (hst : R s t)
    (h : A.box.SatisfiesII R V s) : A.box.SatisfiesII R V t := by
  obtain ⟨_, hall⟩ := satisfiesII_box.mp h
  have ht : A.evalII R V t = .trueVal := hall t hst
  exact satisfiesII_box.mpr ⟨by rw [ht]; decide, fun u htu ↦ hall u (htr.trans s t u hst htu)⟩
/-- No pointed Kripke model simultaneously satisfies `A` and `A.neg` under Semantics II. -/
theorem not_satisfiesII_and_satisfiesII_neg :
    ¬ (A.SatisfiesII R V s ∧ A.neg.SatisfiesII R V s) := by
  simp only [satisfiesII_iff, evalII_neg, Kleene3.wkNeg_eq_trueVal_iff]
  rintro ⟨h₁, h₂⟩; exact absurd (h₁.symm.trans h₂) nofun
/-- Propositional formulas satisfy `SatisfiesII` at `s` iff satisfied by `V s` in Weak Kleene. -/
@[grind =] theorem satisfiesII_ofPropositional {C : WeakKleeneFormula P} :
    (ofPropositional C).SatisfiesII R V s ↔ C.Satisfies (V s) := by simp
end SatisfiesIILemmas
end SemanticsII

/-- Semantic entailment $\Gamma \vDash_{\mathtt{II}} A$ over all three-valued Kripke models--II. -/
def EntailsII (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) : Prop :=
  ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
    IsModelII R V → ∀ s : S, (∀ B ∈ Γ, B.SatisfiesII R V s) → A.SatisfiesII R V s
lemma entailsII_def (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) :
    EntailsII Γ A = ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      IsModelII R V → ∀ s : S, (∀ B ∈ Γ, B.SatisfiesII R V s) → A.SatisfiesII R V s := rfl

/-- Semantic entailment over reflexive and transitive ($\mathsf{S4}$) Kripke models--II. -/
def EntailsIIS4 (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) : Prop :=
  ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
    IsModelII R V → Std.Refl R → IsTrans S R →
      ∀ s : S, (∀ B ∈ Γ, B.SatisfiesII R V s) → A.SatisfiesII R V s
lemma entailsIIS4_def (Γ : Set (ModalWeakKleeneFormula P)) (A : ModalWeakKleeneFormula P) :
    EntailsIIS4 Γ A = ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      IsModelII R V → Std.Refl R → IsTrans S R →
        ∀ s : S, (∀ B ∈ Γ, B.SatisfiesII R V s) → A.SatisfiesII R V s := rfl

section EntailsIILemmas
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
@[simp, grind =] theorem entailsII_iff :
    EntailsII Γ A ↔ ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      IsModelII R V → ∀ s : S, (∀ B ∈ Γ, B.SatisfiesII R V s) → A.SatisfiesII R V s := Iff.rfl
theorem EntailsII.satisfiesII (h : EntailsII Γ A) {S : Type u} {R : S → S → Prop}
    {V : S → P → Kleene3} (hM : IsModelII R V) {s : S} (hΓ : ∀ B ∈ Γ, B.SatisfiesII R V s) :
    A.SatisfiesII R V s := @h S ⟨s⟩ R V hM s hΓ
theorem EntailsII.of_mem (h : A ∈ Γ) : EntailsII Γ A := fun _ _ _ _ _ _ hΓ ↦ hΓ A h
theorem EntailsII.mono (hsub : Γ ⊆ Δ) (h : EntailsII Γ A) : EntailsII Δ A :=
  fun S _ R V hM s hΔ ↦ h S R V hM s fun B hB ↦ hΔ B (hsub hB)
theorem EntailsII.cut (hΓ : ∀ B ∈ Δ, EntailsII Γ B) (hΔ : EntailsII Δ A) : EntailsII Γ A :=
  fun S _ R V hM s hs ↦ hΔ S R V hM s fun B hB ↦ hΓ B hB S R V hM s hs
@[simp, grind =] theorem entailsIIS4_iff :
    EntailsIIS4 Γ A ↔ ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      IsModelII R V → Std.Refl R → IsTrans S R →
        ∀ s : S, (∀ B ∈ Γ, B.SatisfiesII R V s) → A.SatisfiesII R V s := Iff.rfl
theorem entailsIIS4_iff_forall :
    EntailsIIS4 Γ A ↔ ∀ (S : Type u) [Nonempty S] (R : S → S → Prop) (V : S → P → Kleene3),
      IsModelII R V → (∀ s : S, R s s) → (∀ s t w : S, R s t → R t w → R s w) →
        ∀ s : S, (∀ B ∈ Γ, B.SatisfiesII R V s) → A.SatisfiesII R V s :=
  ⟨fun h S _ R V hM hr htr s hΓ ↦ h S R V hM ⟨hr⟩ ⟨htr⟩ s hΓ,
    fun h S _ R V hM hr htr s hΓ ↦ h S R V hM hr.refl htr.trans s hΓ⟩
theorem EntailsIIS4.satisfiesII (h : EntailsIIS4 Γ A) {S : Type u} {R : S → S → Prop}
    {V : S → P → Kleene3} (hM : IsModelII R V) (hr : ∀ w : S, R w w)
    (htr : ∀ w₁ w₂ w₃ : S, R w₁ w₂ → R w₂ w₃ → R w₁ w₃) {s : S}
    (hΓ : ∀ B ∈ Γ, B.SatisfiesII R V s) : A.SatisfiesII R V s := @h S ⟨s⟩ R V hM ⟨hr⟩ ⟨htr⟩ s hΓ
theorem EntailsII.entailsIIS4 (h : EntailsII Γ A) : EntailsIIS4 Γ A :=
  fun S _ R V hM _ _ s hΓ ↦ h S R V hM s hΓ
theorem EntailsIIS4.of_mem (h : A ∈ Γ) : EntailsIIS4 Γ A := (EntailsII.of_mem h).entailsIIS4
theorem EntailsIIS4.mono (hsub : Γ ⊆ Δ) (h : EntailsIIS4 Γ A) : EntailsIIS4 Δ A :=
  fun S _ R V hM hr htr s hΔ ↦ h S R V hM hr htr s fun B hB ↦ hΔ B (hsub hB)
theorem EntailsIIS4.cut (hΓ : ∀ B ∈ Δ, EntailsIIS4 Γ B) (hΔ : EntailsIIS4 Δ A) : EntailsIIS4 Γ A :=
  fun S _ R V hM hr htr s hs ↦ hΔ S R V hM hr htr s fun B hB ↦ hΓ B hB S R V hM hr htr s hs
end EntailsIILemmas

theorem entailsII_pair_contradiction (A B : ModalWeakKleeneFormula P) : EntailsII {A, A.neg} B :=
  fun _ _ _ _ _ _ h ↦ False.elim <| not_satisfiesII_and_satisfiesII_neg
    ⟨h A (Set.mem_insert _ _), h A.neg (Set.mem_insert_of_mem _ rfl)⟩

section FourValuedII
variable {S : Type w}

/-- Four-valued epistemic persistence condition: atomic definedness `(V₄ s p).2 = true` persists
along `R`-transitions. -/
def IsPersistentFour (R : S → S → Prop) (V₄ : S → P → Bool × Bool) : Prop :=
  ∀ (s t : S) (p : P), R s t → (V₄ s p).2 = true → (V₄ t p).2 = true
lemma isPersistentFour_def (R : S → S → Prop) (V₄ : S → P → Bool × Bool) :
    IsPersistentFour R V₄ =
      (∀ (s t : S) (p : P), R s t → (V₄ s p).2 = true → (V₄ t p).2 = true) := rfl
@[simp, grind =] theorem isPersistentFour_iff {R : S → S → Prop} {V₄ : S → P → Bool × Bool} :
    IsPersistentFour R V₄ ↔
      ∀ (s t : S) (p : P), R s t → (V₄ s p).2 = true → (V₄ t p).2 = true := Iff.rfl

/-- Exact correspondence between `IsModelII` on a compressed valuation and `IsPersistentFour`. -/
theorem isModelII_ofBoolPair_iff_isPersistentFour {R : S → S → Prop} {V₄ : S → P → Bool × Bool} :
    IsModelII R (fun w p ↦ Kleene3.ofBoolPair (V₄ w p)) ↔ IsPersistentFour R V₄ := by
  simp only [isModelII_iff_ne_undef_of_rel, isPersistentFour_iff, Ne,
    Kleene3.ofBoolPair_eq_undef_iff, Bool.not_eq_false]

/-- Case II classical first-coordinate Boolean valuation $\mathrm{Val}_1^{V_4}(A)$ on `(S, R)`. -/
noncomputable def evalClassicalII (R : S → S → Prop) (V₄ : S → P → Bool × Bool) :
    ModalWeakKleeneFormula P → S → Bool := evalClassicalI R V₄

/-- Case II false-infectious second-coordinate Boolean valuation $\mathrm{Val}_2^{V_4}(A)$, where
`box A` at `s` depends solely on `A` at the very same world `s`. -/
def evalInfectiousII (V₄ : S → P → Bool × Bool) : ModalWeakKleeneFormula P → S → Bool
  | var p, s => (V₄ s p).2 | neg A, s | box A, s => A.evalInfectiousII V₄ s
  | and A B, s | or A B, s => A.evalInfectiousII V₄ s && B.evalInfectiousII V₄ s

section FourIISimp
variable (R : S → S → Prop) (V₄ : S → P → Bool × Bool) (A B : ModalWeakKleeneFormula P) (s : S)
lemma evalClassicalII_def : evalClassicalII (P := P) R V₄ = evalClassicalI R V₄ := rfl
theorem evalClassicalII_eq_evalClassicalI : A.evalClassicalII R V₄ s = A.evalClassicalI R V₄ s :=
  rfl
@[simp, grind =] theorem evalClassicalII_var (p : P) :
    (var p).evalClassicalII R V₄ s = (V₄ s p).1 := rfl
@[simp, grind =] theorem evalClassicalII_neg :
    A.neg.evalClassicalII R V₄ s = !(A.evalClassicalII R V₄ s) := rfl
@[simp, grind =] theorem evalClassicalII_and :
    (A.and B).evalClassicalII R V₄ s = (A.evalClassicalII R V₄ s && B.evalClassicalII R V₄ s) := rfl
@[simp, grind =] theorem evalClassicalII_or :
    (A.or B).evalClassicalII R V₄ s = (A.evalClassicalII R V₄ s || B.evalClassicalII R V₄ s) := rfl
lemma evalInfectiousII_def : A.evalInfectiousII V₄ s = match A with
    | var p => (V₄ s p).2 | neg C | box C => C.evalInfectiousII V₄ s
    | and C D | or C D => C.evalInfectiousII V₄ s && D.evalInfectiousII V₄ s := by cases A <;> rfl
@[simp, grind =] theorem evalInfectiousII_var (p : P) :
    (var p).evalInfectiousII V₄ s = (V₄ s p).2 := rfl
@[simp, grind =] theorem evalInfectiousII_neg :
    A.neg.evalInfectiousII V₄ s = A.evalInfectiousII V₄ s := rfl
@[simp, grind =] theorem evalInfectiousII_and :
    (A.and B).evalInfectiousII V₄ s = (A.evalInfectiousII V₄ s && B.evalInfectiousII V₄ s) := rfl
@[simp, grind =] theorem evalInfectiousII_or :
    (A.or B).evalInfectiousII V₄ s = (A.evalInfectiousII V₄ s && B.evalInfectiousII V₄ s) := rfl
@[simp, grind =] theorem evalInfectiousII_box :
    A.box.evalInfectiousII V₄ s = A.evalInfectiousII V₄ s := rfl
end FourIISimp

section FourIIBox
variable {R : S → S → Prop} {V₄ : S → P → Bool × Bool} {A : ModalWeakKleeneFormula P} {s : S}
@[simp, grind =] theorem evalClassicalII_box_eq_true_iff :
    A.box.evalClassicalII R V₄ s = true ↔ ∀ t : S, R s t → A.evalClassicalII R V₄ t = true :=
  evalClassicalI_box_eq_true_iff
@[simp, grind =] theorem evalClassicalII_box_eq_false_iff :
    A.box.evalClassicalII R V₄ s = false ↔ ∃ t : S, R s t ∧ A.evalClassicalII R V₄ t = false :=
  evalClassicalI_box_eq_false_iff
theorem evalInfectiousII_box_eq_true_iff :
    A.box.evalInfectiousII V₄ s = true ↔ A.evalInfectiousII V₄ s = true := Iff.rfl
theorem evalInfectiousII_box_eq_false_iff :
    A.box.evalInfectiousII V₄ s = false ↔ A.evalInfectiousII V₄ s = false := Iff.rfl
end FourIIBox

/-- Formula-level epistemic persistence of `evalInfectiousII` along `R`. -/
theorem IsPersistentFour.evalInfectiousII_eq_true_of_rel {R : S → S → Prop}
    {V₄ : S → P → Bool × Bool} (hP : IsPersistentFour R V₄) {s t : S} (hR : R s t)
    {A : ModalWeakKleeneFormula P} (hu : A.evalInfectiousII V₄ s = true) :
    A.evalInfectiousII V₄ t = true := by
  induction A with
  | var p => exact hP s t p hR hu
  | neg _ ih | box _ ih => exact ih hu
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [evalInfectiousII_and, evalInfectiousII_or, Bool.and_eq_true] at hu ⊢
    exact ⟨ih₁ hu.1, ih₂ hu.2⟩

/-- Case II four-valued modal compression theorem: under `IsPersistentFour R V₄`, compressing
`(A.evalClassicalII R V₄ s, A.evalInfectiousII V₄ s)` coincides with `evalII` under
`fun w p ↦ Kleene3.ofBoolPair (V₄ w p)`. -/
theorem IsPersistentFour.ofBoolPair_evalClassicalII_evalInfectiousII {R : S → S → Prop}
    {V₄ : S → P → Bool × Bool} (hP : IsPersistentFour R V₄) (A : ModalWeakKleeneFormula P) (s : S) :
    Kleene3.ofBoolPair (A.evalClassicalII R V₄ s, A.evalInfectiousII V₄ s) =
      A.evalII R (fun w p ↦ Kleene3.ofBoolPair (V₄ w p)) s := by
  induction A generalizing s with
  | var _ => rfl
  | neg B ih =>
    rw [evalClassicalII_neg, evalInfectiousII_neg, evalII_neg, ← ih, ← Kleene3.ofBoolPair_fourNeg]
    rfl
  | and B C ihB ihC =>
    rw [evalClassicalII_and, evalInfectiousII_and, evalII_and, ← ihB, ← ihC,
      ← Kleene3.ofBoolPair_fourAnd]; rfl
  | or B C ihB ihC =>
    rw [evalClassicalII_or, evalInfectiousII_or, evalII_or, ← ihB, ← ihC,
      ← Kleene3.ofBoolPair_fourOr]; rfl
  | box B ih =>
    rw [evalInfectiousII_box]; cases h₂ : B.evalInfectiousII V₄ s
    · rw [Kleene3.ofBoolPair_eq_undef_iff.mpr rfl, eq_comm, evalII_box_eq_undef_iff, ← ih s,
        Kleene3.ofBoolPair_eq_undef_iff]; exact h₂
    · have hs_def : B.evalII R (fun w p ↦ Kleene3.ofBoolPair (V₄ w p)) s ≠ .undef := by
        rw [← ih s, Ne, Kleene3.ofBoolPair_eq_undef_iff, h₂]; simp
      cases h₁ : B.box.evalClassicalII R V₄ s
      · rw [Kleene3.ofBoolPair_false_true, eq_comm, evalII_box_eq_falseVal_iff]
        obtain ⟨t, hR, ht⟩ := evalClassicalII_box_eq_false_iff.mp h₁
        refine ⟨hs_def, t, hR, ?_⟩
        rw [← ih t, Ne, Kleene3.ofBoolPair_eq_trueVal_iff, Prod.mk.injEq, ht]; simp
      · rw [Kleene3.ofBoolPair_true_true, eq_comm, evalII_box_eq_trueVal_iff]
        have h₁all := evalClassicalII_box_eq_true_iff.mp h₁
        refine ⟨hs_def, fun t hR ↦ ?_⟩
        rw [← ih t, h₁all t hR, hP.evalInfectiousII_eq_true_of_rel hR h₂,
          Kleene3.ofBoolPair_true_true]

theorem IsPersistentFour.satisfiesII_ofBoolPair_iff {R : S → S → Prop} {V₄ : S → P → Bool × Bool}
    (hP : IsPersistentFour R V₄) {s : S} {A : ModalWeakKleeneFormula P} :
    A.SatisfiesII R (fun w p ↦ Kleene3.ofBoolPair (V₄ w p)) s ↔
      A.evalClassicalII R V₄ s = true ∧ A.evalInfectiousII V₄ s = true := by
  rw [satisfiesII_iff, ← hP.ofBoolPair_evalClassicalII_evalInfectiousII,
    Kleene3.ofBoolPair_eq_trueVal_iff, Prod.mk.injEq]
end FourValuedII

/-! ### Paracompleteness and Absence of Modal Tautologies -/

/-- On any reflexive frame `(S, R)`, every modal formula evaluates to `.undef` under `evalI` for
the constant `.undef` valuation. -/
theorem evalI_const_undef_of_refl {S : Type w} {R : S → S → Prop} (hr : Std.Refl R)
    (A : ModalWeakKleeneFormula P) (s : S) : A.evalI R (fun _ _ ↦ .undef) s = .undef := by
  induction A generalizing s with
  | box B ih => exact evalI_box_eq_undef_iff.mpr ⟨s, hr.refl s, ih s⟩
  | _ => simp [*]
/-- Absence of $\mathsf{S4}$ tautologies under Semantics I. -/
theorem not_entailsIS4_empty (A : ModalWeakKleeneFormula P) : ¬ EntailsIS4 ∅ A := fun h ↦ by
  have hs := h PUnit.{u + 1} (fun _ _ ↦ True) (fun _ _ ↦ .undef) ⟨fun _ ↦ trivial⟩
    ⟨fun _ _ _ _ _ ↦ trivial⟩ PUnit.unit (by simp)
  rw [satisfiesI_iff, evalI_const_undef_of_refl ⟨fun _ ↦ trivial⟩] at hs; exact absurd hs nofun
/-- Absence of modal tautologies under Semantics I. -/
theorem not_entailsI_empty (A : ModalWeakKleeneFormula P) : ¬ EntailsI ∅ A :=
  fun h ↦ not_entailsIS4_empty A h.entailsIS4
/-- The constant `.undef` valuation satisfies `IsModelII` over every Kripke frame `(S, R)`. -/
theorem isModelII_const_undef {S : Type w} (R : S → S → Prop) :
    IsModelII R (fun (_ : S) (_ : P) ↦ .undef) := fun _ _ _ _ _ ↦ rfl
/-- Over every frame `(S, R)`, every modal formula evaluates to `.undef` under `evalII` for the
constant `.undef` valuation. -/
@[simp, grind =] theorem evalII_const_undef {S : Type w} (R : S → S → Prop)
    (A : ModalWeakKleeneFormula P) (s : S) : A.evalII R (fun _ _ ↦ .undef) s = .undef := by
  induction A generalizing s <;> simp [*]
/-- Absence of $\mathsf{S4}$ tautologies under Semantics II. -/
theorem not_entailsIIS4_empty (A : ModalWeakKleeneFormula P) : ¬ EntailsIIS4 ∅ A := fun h ↦ by
  have hs := h PUnit.{u + 1} (fun _ _ ↦ True) (fun _ _ ↦ .undef) (isModelII_const_undef _)
    ⟨fun _ ↦ trivial⟩ ⟨fun _ _ _ _ _ ↦ trivial⟩ PUnit.unit (by simp)
  simp at hs
/-- Absence of modal tautologies under Semantics II. -/
theorem not_entailsII_empty (A : ModalWeakKleeneFormula P) : ¬ EntailsII ∅ A :=
  fun h ↦ not_entailsIIS4_empty A h.entailsIIS4

end ModalWeakKleeneFormula
end ModalWeakKleene

end Papers.arxiv_2209_13079
