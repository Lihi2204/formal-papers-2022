module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Knight, Pavel Naumov, Qi Shi,
   Vigasan Suntharraj, "Truth Set Algebra: A New Way to Prove Undefinability", arXiv:2208.04422
   (v1), https://arxiv.org/abs/2208.04422. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Propositional.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Classical Propositional Logic and Implication-Disjunction Undefinability

This module formalizes Section 2 of Sophia Knight, Pavel Naumov, Qi Shi, and Vigasan Suntharraj,
*"Truth Set Algebra: A New Way to Prove Undefinability"* (`arXiv:2208.04422v1`), proving via
truth-set algebra that conjunction `p ∧ q` is not definable in classical propositional logic
from disjunction `∨` and material implication `→` alone.

## Main declarations

- `Papers.arxiv_2208_04422.TwoVar`, `Papers.arxiv_2208_04422.twoVal`: the two-variable
  alphabet `{p, q}` (`Fintype TwoVar`, `twoVar_p_ne_q`) and its four Boolean valuations
  corresponding to the cells of a `2 × 2` truth-set diagram.
- `Papers.arxiv_2208_04422.PropFormula₁`, `Papers.arxiv_2208_04422.PropFormula₁.bind`,
  `Papers.arxiv_2208_04422.topOf`, `Papers.arxiv_2208_04422.botOf`,
  `Papers.arxiv_2208_04422.toPropFormula`: inductive syntax of the propositional language `Φ₁`
  with primitive `¬, ∧, ∨, →`, simultaneous substitution, derived constants `⊤` and `⊥`, and
  translation into `PropositionalLogic.PropFormula`.
- `Papers.arxiv_2208_04422.eval₁`, `Papers.arxiv_2208_04422.Satisfies₁`,
  `Papers.arxiv_2208_04422.truthSet₁`, `Papers.arxiv_2208_04422.SemEquiv₁`: Boolean valuation
  semantics, satisfaction, truth sets, semantic equivalence, bridge theorems to
  `PropositionalLogic`, and substitution invariance (`SemEquiv₁.bind`).
- `Papers.arxiv_2208_04422.semEquiv₁_and_neg_or`,
  `Papers.arxiv_2208_04422.semEquiv₁_and_neg_imp`,
  `Papers.arxiv_2208_04422.semEquiv₁_or_neg_and`,
  `Papers.arxiv_2208_04422.semEquiv₁_or_neg_imp`,
  `Papers.arxiv_2208_04422.semEquiv₁_imp_neg_or`,
  `Papers.arxiv_2208_04422.semEquiv₁_imp_neg_and`,
  `Papers.arxiv_2208_04422.semEquiv₁_or_imp_imp`: classical interdefinability equivalences,
  including `φ ∨ ψ ≡ (φ → ψ) → ψ`.
- `Papers.arxiv_2208_04422.PropFormula₁.UsesOnlyImp`,
  `Papers.arxiv_2208_04422.PropFormula₁.UsesOnlyOrImp`,
  `Papers.arxiv_2208_04422.classicalFamilyX`: syntactic fragments `{→}` and `{∨, →}`, and the
  six-element truth-set family `X = {⟦p⟧, ⟦q⟧, ⟦p ∨ q⟧, ⟦p → q⟧, ⟦q → p⟧, ⟦⊤⟧}` over `TwoVar`.
- `Papers.arxiv_2208_04422.mem_classicalFamilyX_imp`,
  `Papers.arxiv_2208_04422.mem_classicalFamilyX_or`,
  `Papers.arxiv_2208_04422.mem_classicalFamilyX_of_usesOnlyImp`,
  `Papers.arxiv_2208_04422.mem_classicalFamilyX_of_usesOnlyOrImp`,
  `Papers.arxiv_2208_04422.and_not_mem_classicalFamilyX`,
  `Papers.arxiv_2208_04422.not_semEquiv₁_and_of_usesOnlyOrImp_twoVar`,
  `Papers.arxiv_2208_04422.not_semEquiv₁_and_of_usesOnlyOrImp`: closure of `classicalFamilyX`
  under `→` and `∨`, exclusion of `⟦p ∧ q⟧`, and undefinability of `p ∧ q` in the `{∨, →}`
  fragment over any alphabet with two distinct variables.

## Source correspondence

- `main.tex` (,
  lines 83–115): `PropFormula₁`, `topOf`, `botOf`, `eval₁`, `Satisfies₁`, `truthSet₁`,
  `toPropFormula`, `eval_toPropFormula`, `truthSet₁_eq_truthSet_toPropFormula`,
  `semEquiv₁_iff_semEquiv_toPropFormula`, and definability equivalences `semEquiv₁_and_neg_or`
  through `semEquiv₁_or_imp_imp`.
- `main.tex` (Definition 1, ,
  lines 113–115): `SemEquiv₁`, `semEquiv₁_iff_eval₁`, `SemEquiv₁.bind`.
- `main.tex` (Theorem 1, , lines 117–119, 180):
  `PropFormula₁.UsesOnlyOrImp`, `not_semEquiv₁_and_of_usesOnlyOrImp_twoVar`,
  `not_semEquiv₁_and_of_usesOnlyOrImp`.
- `main.tex` (Figures 1–2, ,
  , lines 120–149; `Images/conjunction.pdf`,
  `Images/implication-table.pdf`): `TwoVar`, `twoVal`, `classicalFamilyX`.
- `main.tex` (Lemma 1, , lines 162–166):
  `mem_classicalFamilyX_imp`, `mem_classicalFamilyX_or`.
- `main.tex` (Lemma 2, , lines 167–172):
  `PropFormula₁.UsesOnlyImp`, `mem_classicalFamilyX_of_usesOnlyImp`,
  `mem_classicalFamilyX_of_usesOnlyOrImp`.
- `main.tex` (Lemma 3, , lines 174–179):
  `and_not_mem_classicalFamilyX`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04422

section TwoVariableAlphabet

/-- Two-element propositional variable alphabet `{p, q}`. -/
inductive TwoVar : Type where
  /-- Propositional variable `p`. -/
  | p : TwoVar
  /-- Propositional variable `q`. -/
  | q : TwoVar
  deriving DecidableEq, Repr

/-- Default variable `TwoVar.p`. -/
instance : Inhabited TwoVar := ⟨.p⟩

/-- Finite enumeration of `TwoVar`. -/
instance : Fintype TwoVar where
  elems := {.p, .q}
  complete x := by cases x <;> simp

/-- The two propositional variables `TwoVar.p` and `TwoVar.q` are distinct. -/
theorem twoVar_p_ne_q : TwoVar.p ≠ TwoVar.q := nofun

/-- The two-variable alphabet `TwoVar` has cardinality `2`. -/
theorem fintype_card_twoVar : Fintype.card TwoVar = 2 := rfl

/-- Boolean valuation on `TwoVar` assigning `bp` to `TwoVar.p` and `bq` to `TwoVar.q`,
corresponding to cell `(bp, bq)` in a `2 × 2` truth-set diagram. -/
def twoVal (bp bq : Bool) : TwoVar → Bool
  | .p => bp
  | .q => bq

lemma twoVal_def (bp bq : Bool) (x : TwoVar) :
    twoVal bp bq x = match x with | .p => bp | .q => bq := rfl

@[simp, grind =] lemma twoVal_p (bp bq : Bool) : twoVal bp bq .p = bp := rfl
@[simp, grind =] lemma twoVal_q (bp bq : Bool) : twoVal bp bq .q = bq := rfl

lemma twoVal_eq_self (v : TwoVar → Bool) : twoVal (v .p) (v .q) = v := by
  funext x
  cases x <;> rfl

end TwoVariableAlphabet

section Syntax

/-- Formulas of the classical propositional language `Φ₁` over a variable type `V`, with
primitive negation, conjunction, disjunction, and material implication. -/
inductive PropFormula₁ (V : Type*) : Type _ where
  /-- Propositional variable `p : V`. -/
  | var : V → PropFormula₁ V
  /-- Classical negation `¬ φ`. -/
  | neg : PropFormula₁ V → PropFormula₁ V
  /-- Conjunction `φ ∧ ψ`. -/
  | and : PropFormula₁ V → PropFormula₁ V → PropFormula₁ V
  /-- Disjunction `φ ∨ ψ`. -/
  | or : PropFormula₁ V → PropFormula₁ V → PropFormula₁ V
  /-- Material implication `φ → ψ`. -/
  | imp : PropFormula₁ V → PropFormula₁ V → PropFormula₁ V
  deriving DecidableEq, Repr

/-- Default formula `var default` when `V` is inhabited. -/
instance {V : Type*} [Inhabited V] : Inhabited (PropFormula₁ V) := ⟨.var default⟩

/-- Simultaneous variable substitution `φ.bind σ` replacing each variable `p` in `φ` by
`σ p`. -/
def PropFormula₁.bind {V W : Type*} : PropFormula₁ V → (V → PropFormula₁ W) → PropFormula₁ W
  | .var p, σ => σ p
  | .neg φ, σ => .neg (φ.bind σ)
  | .and φ ψ, σ => .and (φ.bind σ) (ψ.bind σ)
  | .or φ ψ, σ => .or (φ.bind σ) (ψ.bind σ)
  | .imp φ ψ, σ => .imp (φ.bind σ) (ψ.bind σ)

lemma PropFormula₁.bind_def {V W : Type*} (φ : PropFormula₁ V) (σ : V → PropFormula₁ W) :
    φ.bind σ = match φ with
      | .var p => σ p
      | .neg ψ => .neg (ψ.bind σ)
      | .and ψ χ => .and (ψ.bind σ) (χ.bind σ)
      | .or ψ χ => .or (ψ.bind σ) (χ.bind σ)
      | .imp ψ χ => .imp (ψ.bind σ) (χ.bind σ) := by
  cases φ <;> rfl

@[simp, grind =] lemma PropFormula₁.bind_var {V W : Type*} (p : V) (σ : V → PropFormula₁ W) :
    (PropFormula₁.var p).bind σ = σ p := rfl
@[simp, grind =] lemma PropFormula₁.bind_neg {V W : Type*} (φ : PropFormula₁ V)
    (σ : V → PropFormula₁ W) : (PropFormula₁.neg φ).bind σ = .neg (φ.bind σ) := rfl
@[simp, grind =] lemma PropFormula₁.bind_and {V W : Type*} (φ ψ : PropFormula₁ V)
    (σ : V → PropFormula₁ W) : (PropFormula₁.and φ ψ).bind σ = .and (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] lemma PropFormula₁.bind_or {V W : Type*} (φ ψ : PropFormula₁ V)
    (σ : V → PropFormula₁ W) : (PropFormula₁.or φ ψ).bind σ = .or (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] lemma PropFormula₁.bind_imp {V W : Type*} (φ ψ : PropFormula₁ V)
    (σ : V → PropFormula₁ W) : (PropFormula₁.imp φ ψ).bind σ = .imp (φ.bind σ) (ψ.bind σ) := rfl

/-- Derived verum constant `⊤` defined as `p → p` for a propositional variable `p`. -/
def topOf {V : Type*} (p : V) : PropFormula₁ V := .imp (.var p) (.var p)

lemma topOf_def {V : Type*} (p : V) : topOf p = .imp (.var p) (.var p) := rfl

/-- Derived falsum constant `⊥` defined as `¬ (p → p)`. -/
def botOf {V : Type*} (p : V) : PropFormula₁ V := .neg (topOf p)

lemma botOf_def {V : Type*} (p : V) : botOf p = .neg (topOf p) := rfl

/-- Translation from `PropFormula₁ V` into `PropositionalLogic.PropFormula V`. -/
def toPropFormula {V : Type*} : PropFormula₁ V → PropositionalLogic.PropFormula V
  | .var p => .var p
  | .neg φ => .neg (toPropFormula φ)
  | .and φ ψ => .and (toPropFormula φ) (toPropFormula ψ)
  | .or φ ψ => .or (toPropFormula φ) (toPropFormula ψ)
  | .imp φ ψ => PropositionalLogic.imp (toPropFormula φ) (toPropFormula ψ)

lemma toPropFormula_def {V : Type*} (φ : PropFormula₁ V) :
    toPropFormula φ = match φ with
      | .var p => .var p
      | .neg ψ => .neg (toPropFormula ψ)
      | .and ψ χ => .and (toPropFormula ψ) (toPropFormula χ)
      | .or ψ χ => .or (toPropFormula ψ) (toPropFormula χ)
      | .imp ψ χ => PropositionalLogic.imp (toPropFormula ψ) (toPropFormula χ) := by
  cases φ <;> rfl

@[simp, grind =] lemma toPropFormula_var {V : Type*} (p : V) :
    toPropFormula (PropFormula₁.var p) = .var p := rfl
@[simp, grind =] lemma toPropFormula_neg {V : Type*} (φ : PropFormula₁ V) :
    toPropFormula (PropFormula₁.neg φ) = .neg (toPropFormula φ) := rfl
@[simp, grind =] lemma toPropFormula_and {V : Type*} (φ ψ : PropFormula₁ V) :
    toPropFormula (PropFormula₁.and φ ψ) = .and (toPropFormula φ) (toPropFormula ψ) := rfl
@[simp, grind =] lemma toPropFormula_or {V : Type*} (φ ψ : PropFormula₁ V) :
    toPropFormula (PropFormula₁.or φ ψ) = .or (toPropFormula φ) (toPropFormula ψ) := rfl
@[simp, grind =] lemma toPropFormula_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    toPropFormula (PropFormula₁.imp φ ψ) =
      PropositionalLogic.imp (toPropFormula φ) (toPropFormula ψ) := rfl

end Syntax

section Semantics

/-- Boolean truth-assignment evaluation `eval₁ v φ : Bool` of `φ : PropFormula₁ V` under
`v : V → Bool`. -/
def eval₁ {V : Type*} (v : V → Bool) : PropFormula₁ V → Bool
  | .var p => v p
  | .neg φ => !(eval₁ v φ)
  | .and φ ψ => eval₁ v φ && eval₁ v ψ
  | .or φ ψ => eval₁ v φ || eval₁ v ψ
  | .imp φ ψ => !(eval₁ v φ) || eval₁ v ψ

lemma eval₁_def {V : Type*} (v : V → Bool) (φ : PropFormula₁ V) :
    eval₁ v φ = match φ with
      | .var p => v p
      | .neg ψ => !(eval₁ v ψ)
      | .and ψ χ => eval₁ v ψ && eval₁ v χ
      | .or ψ χ => eval₁ v ψ || eval₁ v χ
      | .imp ψ χ => !(eval₁ v ψ) || eval₁ v χ := by
  cases φ <;> rfl

@[simp, grind =] lemma eval₁_var {V : Type*} (v : V → Bool) (p : V) :
    eval₁ v (.var p) = v p := rfl
@[simp, grind =] lemma eval₁_neg {V : Type*} (v : V → Bool) (φ : PropFormula₁ V) :
    eval₁ v (.neg φ) = !(eval₁ v φ) := rfl
@[simp, grind =] lemma eval₁_and {V : Type*} (v : V → Bool) (φ ψ : PropFormula₁ V) :
    eval₁ v (.and φ ψ) = (eval₁ v φ && eval₁ v ψ) := rfl
@[simp, grind =] lemma eval₁_or {V : Type*} (v : V → Bool) (φ ψ : PropFormula₁ V) :
    eval₁ v (.or φ ψ) = (eval₁ v φ || eval₁ v ψ) := rfl
@[simp, grind =] lemma eval₁_imp {V : Type*} (v : V → Bool) (φ ψ : PropFormula₁ V) :
    eval₁ v (.imp φ ψ) = (!(eval₁ v φ) || eval₁ v ψ) := rfl

@[simp, grind =] lemma eval₁_topOf {V : Type*} (v : V → Bool) (p : V) :
    eval₁ v (topOf p) = true := by
  simp only [topOf_def, eval₁_imp, eval₁_var]
  cases v p <;> rfl

@[simp, grind =] lemma eval₁_botOf {V : Type*} (v : V → Bool) (p : V) :
    eval₁ v (botOf p) = false := by
  simp [botOf_def]

/-- Evaluation of a substituted formula `φ.bind σ` equals evaluation of `φ` under the
induced valuation `fun p ↦ eval₁ v (σ p)`. -/
@[simp, grind =]
theorem eval₁_bind {V W : Type*} (v : W → Bool) (φ : PropFormula₁ V) (σ : V → PropFormula₁ W) :
    eval₁ v (φ.bind σ) = eval₁ (fun p ↦ eval₁ v (σ p)) φ := by
  induction φ with
  | var p => rfl
  | neg φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-- Satisfaction relation `v ⊨ φ` for `φ : PropFormula₁ V` under valuation `v : V → Bool`. -/
def Satisfies₁ {V : Type*} (v : V → Bool) (φ : PropFormula₁ V) : Prop := eval₁ v φ = true

lemma satisfies₁_def {V : Type*} (v : V → Bool) (φ : PropFormula₁ V) :
    Satisfies₁ v φ = (eval₁ v φ = true) := rfl

@[simp, grind =] lemma satisfies₁_iff {V : Type*} {v : V → Bool} {φ : PropFormula₁ V} :
    Satisfies₁ v φ ↔ eval₁ v φ = true := Iff.rfl

/-- Truth set `⟦φ⟧` of `φ : PropFormula₁ V`, defined as the set of valuations `v : V → Bool`
satisfying `φ`. -/
def truthSet₁ {V : Type*} (φ : PropFormula₁ V) : Set (V → Bool) := {v | Satisfies₁ v φ}

lemma truthSet₁_def {V : Type*} (φ : PropFormula₁ V) :
    truthSet₁ φ = {v | Satisfies₁ v φ} := rfl

@[simp, grind =] lemma mem_truthSet₁_iff {V : Type*} {v : V → Bool} {φ : PropFormula₁ V} :
    v ∈ truthSet₁ φ ↔ eval₁ v φ = true := Iff.rfl

@[simp, grind =] theorem truthSet₁_neg {V : Type*} (φ : PropFormula₁ V) :
    truthSet₁ (.neg φ) = (truthSet₁ φ)ᶜ := by
  ext v
  simp

@[simp, grind =] theorem truthSet₁_and {V : Type*} (φ ψ : PropFormula₁ V) :
    truthSet₁ (.and φ ψ) = truthSet₁ φ ∩ truthSet₁ ψ := by
  ext v
  simp

@[simp, grind =] theorem truthSet₁_or {V : Type*} (φ ψ : PropFormula₁ V) :
    truthSet₁ (.or φ ψ) = truthSet₁ φ ∪ truthSet₁ ψ := by
  ext v
  simp

@[simp, grind =] theorem truthSet₁_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    truthSet₁ (.imp φ ψ) = (truthSet₁ φ)ᶜ ∪ truthSet₁ ψ := by
  ext v
  simp only [mem_truthSet₁_iff, eval₁_imp, Set.mem_union, Set.mem_compl_iff]
  cases eval₁ v φ <;> cases eval₁ v ψ <;> simp

@[simp, grind =] theorem truthSet₁_topOf {V : Type*} (p : V) :
    truthSet₁ (topOf p) = Set.univ := by
  ext v
  simp

@[simp, grind =] theorem truthSet₁_botOf {V : Type*} (p : V) :
    truthSet₁ (botOf p) = ∅ := by
  ext v
  simp

/-- Semantic equivalence `φ ≡ ψ` of formulas in `PropFormula₁ V`, defined as equality of their
truth sets `truthSet₁ φ = truthSet₁ ψ`. -/
def SemEquiv₁ {V : Type*} (φ ψ : PropFormula₁ V) : Prop := truthSet₁ φ = truthSet₁ ψ

lemma semEquiv₁_def {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ φ ψ = (truthSet₁ φ = truthSet₁ ψ) := rfl

@[simp, grind =] lemma semEquiv₁_iff {V : Type*} {φ ψ : PropFormula₁ V} :
    SemEquiv₁ φ ψ ↔ truthSet₁ φ = truthSet₁ ψ := Iff.rfl

/-- Semantic equivalence implies equality of truth sets. -/
theorem SemEquiv₁.truthSet₁_eq {V : Type*} {φ ψ : PropFormula₁ V} (h : SemEquiv₁ φ ψ) :
    truthSet₁ φ = truthSet₁ ψ := h

/-- Reflexivity of `SemEquiv₁`. -/
theorem SemEquiv₁.refl {V : Type*} (φ : PropFormula₁ V) : SemEquiv₁ φ φ := rfl

/-- Symmetry of `SemEquiv₁`. -/
theorem SemEquiv₁.symm {V : Type*} {φ ψ : PropFormula₁ V} (h : SemEquiv₁ φ ψ) :
    SemEquiv₁ ψ φ := Eq.symm h

/-- Transitivity of `SemEquiv₁`. -/
theorem SemEquiv₁.trans {V : Type*} {φ ψ χ : PropFormula₁ V}
    (h₁ : SemEquiv₁ φ ψ) (h₂ : SemEquiv₁ ψ χ) : SemEquiv₁ φ χ := Eq.trans h₁ h₂

/-- Boolean evaluation of `toPropFormula φ` in `PropositionalLogic` agrees with `eval₁ v φ`. -/
@[simp, grind =]
theorem eval_toPropFormula {V : Type*} (v : V → Bool) (φ : PropFormula₁ V) :
    PropositionalLogic.eval v (toPropFormula φ) = eval₁ v φ := by
  induction φ with
  | var p => rfl
  | neg φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-- The truth set `truthSet₁ φ` equals the `PropositionalLogic.truthSet` of `toPropFormula φ`
over the canonical valuation space `V → Bool`. -/
theorem truthSet₁_eq_truthSet_toPropFormula {V : Type*} (φ : PropFormula₁ V) :
    truthSet₁ φ =
      PropositionalLogic.truthSet (fun p : V ↦ {v : V → Bool | v p = true})
        (toPropFormula φ) := by
  ext v
  rw [mem_truthSet₁_iff, ← eval_toPropFormula, PropositionalLogic.mem_truthSet_iff_eval]
  have hval : PropositionalLogic.valAt (fun p : V ↦ {w : V → Bool | w p = true}) v = v := by
    funext p
    cases hp : v p with
    | false =>
      cases h : PropositionalLogic.valAt (fun p : V ↦ {w : V → Bool | w p = true}) v p with
      | false => rfl
      | true =>
        have hmem := (PropositionalLogic.valAt_eq_true_iff _ _ _).mp h
        change v p = true at hmem
        exact absurd (hp.symm.trans hmem) Bool.false_ne_true
    | true =>
      exact (PropositionalLogic.valAt_eq_true_iff _ _ _).mpr hp
  rw [hval]

/-- Two formulas in `PropFormula₁ V` are semantically equivalent iff they have the same Boolean
truth value under every valuation `v : V → Bool`. -/
theorem semEquiv₁_iff_eval₁ {V : Type*} {φ ψ : PropFormula₁ V} :
    SemEquiv₁ φ ψ ↔ ∀ v : V → Bool, eval₁ v φ = eval₁ v ψ := by
  rw [semEquiv₁_def, Set.ext_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ by simp [h v]⟩
  have hv := h v
  simp only [mem_truthSet₁_iff] at hv
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ
  · rfl
  · exact False.elim (Bool.false_ne_true (hφ.symm.trans (hv.mpr hψ)))
  · exact False.elim (Bool.false_ne_true (hψ.symm.trans (hv.mp hφ)))
  · rfl

/-- Semantic equivalence in `PropFormula₁ V` agrees with `PropositionalLogic.SemEquiv` after
translating via `toPropFormula`. -/
theorem semEquiv₁_iff_semEquiv_toPropFormula {V : Type*} {φ ψ : PropFormula₁ V} :
    SemEquiv₁ φ ψ ↔ PropositionalLogic.SemEquiv (toPropFormula φ) (toPropFormula ψ) := by
  rw [semEquiv₁_iff_eval₁, PropositionalLogic.semEquiv_iff_eval]
  simp only [eval_toPropFormula]

/-- Semantic equivalence in `PropFormula₁ V` is preserved under simultaneous variable
substitution. -/
theorem SemEquiv₁.bind {V W : Type*} {φ ψ : PropFormula₁ V} (h : SemEquiv₁ φ ψ)
    (σ : V → PropFormula₁ W) : SemEquiv₁ (φ.bind σ) (ψ.bind σ) := by
  rw [semEquiv₁_iff_eval₁] at h ⊢
  intro v
  simp only [eval₁_bind, h]

end Semantics

section DefinabilityEquivalences

/-- Classical definability of conjunction from negation and disjunction:
`φ ∧ ψ ≡ ¬ (¬ φ ∨ ¬ ψ)`. -/
theorem semEquiv₁_and_neg_or {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ (.and φ ψ) (.neg (.or (.neg φ) (.neg ψ))) := by
  rw [semEquiv₁_iff_eval₁]
  intro v
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ <;> simp [hφ, hψ]

/-- Classical definability of conjunction from negation and implication:
`φ ∧ ψ ≡ ¬ (φ → ¬ ψ)`. -/
theorem semEquiv₁_and_neg_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ (.and φ ψ) (.neg (.imp φ (.neg ψ))) := by
  rw [semEquiv₁_iff_eval₁]
  intro v
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ <;> simp [hφ, hψ]

/-- Classical definability of disjunction from negation and conjunction:
`φ ∨ ψ ≡ ¬ (¬ φ ∧ ¬ ψ)`. -/
theorem semEquiv₁_or_neg_and {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ (.or φ ψ) (.neg (.and (.neg φ) (.neg ψ))) := by
  rw [semEquiv₁_iff_eval₁]
  intro v
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ <;> simp [hφ, hψ]

/-- Classical definability of disjunction from negation and implication:
`φ ∨ ψ ≡ ¬ φ → ψ`. -/
theorem semEquiv₁_or_neg_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ (.or φ ψ) (.imp (.neg φ) ψ) := by
  rw [semEquiv₁_iff_eval₁]
  intro v
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ <;> simp [hφ, hψ]

/-- Classical definability of implication from negation and disjunction:
`φ → ψ ≡ ¬ φ ∨ ψ`. -/
theorem semEquiv₁_imp_neg_or {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ (.imp φ ψ) (.or (.neg φ) ψ) := by
  rw [semEquiv₁_iff_eval₁]
  intro v
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ <;> simp [hφ, hψ]

/-- Classical definability of implication from negation and conjunction:
`φ → ψ ≡ ¬ (φ ∧ ¬ ψ)`. -/
theorem semEquiv₁_imp_neg_and {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ (.imp φ ψ) (.neg (.and φ (.neg ψ))) := by
  rw [semEquiv₁_iff_eval₁]
  intro v
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ <;> simp [hφ, hψ]

/-- Positive definability of disjunction from implication alone:
`φ ∨ ψ ≡ (φ → ψ) → ψ`. -/
theorem semEquiv₁_or_imp_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    SemEquiv₁ (.or φ ψ) (.imp (.imp φ ψ) ψ) := by
  rw [semEquiv₁_iff_eval₁]
  intro v
  cases hφ : eval₁ v φ <;> cases hψ : eval₁ v ψ <;> simp [hφ, hψ]

end DefinabilityEquivalences

section SyntacticFragments

/-- Predicate holding when `φ : PropFormula₁ V` is built solely from propositional variables
and the implication connective `→`. -/
def PropFormula₁.UsesOnlyImp {V : Type*} : PropFormula₁ V → Prop
  | .var _ => True
  | .neg _ => False
  | .and _ _ => False
  | .or _ _ => False
  | .imp φ ψ => φ.UsesOnlyImp ∧ ψ.UsesOnlyImp

lemma PropFormula₁.usesOnlyImp_def {V : Type*} (φ : PropFormula₁ V) :
    φ.UsesOnlyImp = match φ with
      | .var _ => True
      | .neg _ => False
      | .and _ _ => False
      | .or _ _ => False
      | .imp ψ χ => ψ.UsesOnlyImp ∧ χ.UsesOnlyImp := by
  cases φ <;> rfl

@[simp] lemma PropFormula₁.usesOnlyImp_var {V : Type*} (p : V) :
    (PropFormula₁.var p).UsesOnlyImp := trivial
@[simp] lemma PropFormula₁.usesOnlyImp_neg {V : Type*} (φ : PropFormula₁ V) :
    ¬ (PropFormula₁.neg φ).UsesOnlyImp := id
@[simp] lemma PropFormula₁.usesOnlyImp_and {V : Type*} (φ ψ : PropFormula₁ V) :
    ¬ (PropFormula₁.and φ ψ).UsesOnlyImp := id
@[simp] lemma PropFormula₁.usesOnlyImp_or {V : Type*} (φ ψ : PropFormula₁ V) :
    ¬ (PropFormula₁.or φ ψ).UsesOnlyImp := id
@[simp, grind =] lemma PropFormula₁.usesOnlyImp_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    (PropFormula₁.imp φ ψ).UsesOnlyImp ↔ φ.UsesOnlyImp ∧ ψ.UsesOnlyImp := Iff.rfl

/-- Substitution preserves `UsesOnlyImp` when every substituted formula uses only `→`. -/
theorem PropFormula₁.UsesOnlyImp.bind {V W : Type*} {φ : PropFormula₁ V}
    (hφ : φ.UsesOnlyImp) {σ : V → PropFormula₁ W} (hσ : ∀ x, (σ x).UsesOnlyImp) :
    (φ.bind σ).UsesOnlyImp := by
  induction φ with
  | var x => exact hσ x
  | neg _ => simp at hφ
  | and _ _ => simp at hφ
  | or _ _ => simp at hφ
  | imp ψ χ ihψ ihχ =>
    rw [PropFormula₁.usesOnlyImp_imp] at hφ
    exact ⟨ihψ hφ.1, ihχ hφ.2⟩

/-- Predicate holding when `φ : PropFormula₁ V` is built solely from propositional variables
and the connectives `∨` and `→`. -/
def PropFormula₁.UsesOnlyOrImp {V : Type*} : PropFormula₁ V → Prop
  | .var _ => True
  | .neg _ => False
  | .and _ _ => False
  | .or φ ψ => φ.UsesOnlyOrImp ∧ ψ.UsesOnlyOrImp
  | .imp φ ψ => φ.UsesOnlyOrImp ∧ ψ.UsesOnlyOrImp

lemma PropFormula₁.usesOnlyOrImp_def {V : Type*} (φ : PropFormula₁ V) :
    φ.UsesOnlyOrImp = match φ with
      | .var _ => True
      | .neg _ => False
      | .and _ _ => False
      | .or ψ χ => ψ.UsesOnlyOrImp ∧ χ.UsesOnlyOrImp
      | .imp ψ χ => ψ.UsesOnlyOrImp ∧ χ.UsesOnlyOrImp := by
  cases φ <;> rfl

@[simp] lemma PropFormula₁.usesOnlyOrImp_var {V : Type*} (p : V) :
    (PropFormula₁.var p).UsesOnlyOrImp := trivial
@[simp] lemma PropFormula₁.usesOnlyOrImp_neg {V : Type*} (φ : PropFormula₁ V) :
    ¬ (PropFormula₁.neg φ).UsesOnlyOrImp := id
@[simp] lemma PropFormula₁.usesOnlyOrImp_and {V : Type*} (φ ψ : PropFormula₁ V) :
    ¬ (PropFormula₁.and φ ψ).UsesOnlyOrImp := id
@[simp, grind =] lemma PropFormula₁.usesOnlyOrImp_or {V : Type*} (φ ψ : PropFormula₁ V) :
    (PropFormula₁.or φ ψ).UsesOnlyOrImp ↔ φ.UsesOnlyOrImp ∧ ψ.UsesOnlyOrImp := Iff.rfl
@[simp, grind =] lemma PropFormula₁.usesOnlyOrImp_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    (PropFormula₁.imp φ ψ).UsesOnlyOrImp ↔ φ.UsesOnlyOrImp ∧ ψ.UsesOnlyOrImp := Iff.rfl

/-- Every formula using only `→` also belongs to the `{∨, →}`-fragment. -/
theorem PropFormula₁.UsesOnlyImp.usesOnlyOrImp {V : Type*} {φ : PropFormula₁ V}
    (hφ : φ.UsesOnlyImp) : φ.UsesOnlyOrImp := by
  induction φ with
  | var _ => trivial
  | neg _ => simp at hφ
  | and _ _ => simp at hφ
  | or _ _ => simp at hφ
  | imp ψ χ ihψ ihχ =>
    rw [PropFormula₁.usesOnlyImp_imp] at hφ
    exact ⟨ihψ hφ.1, ihχ hφ.2⟩

/-- Substitution preserves `UsesOnlyOrImp` when every substituted formula uses only `∨` and `→`. -/
theorem PropFormula₁.UsesOnlyOrImp.bind {V W : Type*} {φ : PropFormula₁ V}
    (hφ : φ.UsesOnlyOrImp) {σ : V → PropFormula₁ W} (hσ : ∀ x, (σ x).UsesOnlyOrImp) :
    (φ.bind σ).UsesOnlyOrImp := by
  induction φ with
  | var x => exact hσ x
  | neg _ => simp at hφ
  | and _ _ => simp at hφ
  | or ψ χ ihψ ihχ =>
    rw [PropFormula₁.usesOnlyOrImp_or] at hφ
    exact ⟨ihψ hφ.1, ihχ hφ.2⟩
  | imp ψ χ ihψ ihχ =>
    rw [PropFormula₁.usesOnlyOrImp_imp] at hφ
    exact ⟨ihψ hφ.1, ihχ hφ.2⟩

end SyntacticFragments

section TruthSetAlgebra

/-- Six-element truth-set family `X = {⟦p⟧, ⟦q⟧, ⟦p ∨ q⟧, ⟦p → q⟧, ⟦q → p⟧, ⟦⊤⟧}` over the
two-variable alphabet `TwoVar`. -/
def classicalFamilyX : Set (Set (TwoVar → Bool)) :=
  { truthSet₁ (.var .p),
    truthSet₁ (.var .q),
    truthSet₁ (.or (.var .p) (.var .q)),
    truthSet₁ (.imp (.var .p) (.var .q)),
    truthSet₁ (.imp (.var .q) (.var .p)),
    truthSet₁ (topOf .p) }

lemma classicalFamilyX_def :
    classicalFamilyX =
      { truthSet₁ (.var .p),
        truthSet₁ (.var .q),
        truthSet₁ (.or (.var .p) (.var .q)),
        truthSet₁ (.imp (.var .p) (.var .q)),
        truthSet₁ (.imp (.var .q) (.var .p)),
        truthSet₁ (topOf .p) } := rfl

@[simp, grind =]
lemma mem_classicalFamilyX_iff {S : Set (TwoVar → Bool)} :
    S ∈ classicalFamilyX ↔
      S = truthSet₁ (.var .p) ∨
      S = truthSet₁ (.var .q) ∨
      S = truthSet₁ (.or (.var .p) (.var .q)) ∨
      S = truthSet₁ (.imp (.var .p) (.var .q)) ∨
      S = truthSet₁ (.imp (.var .q) (.var .p)) ∨
      S = truthSet₁ (topOf .p) := by
  simp [classicalFamilyX]

private lemma twoVar_set_eq {S T : Set (TwoVar → Bool)}
    (h : ∀ bp bq : Bool, (twoVal bp bq ∈ S) ↔ (twoVal bp bq ∈ T)) : S = T := by
  ext v
  rw [← twoVal_eq_self v]
  exact h (v .p) (v .q)

private lemma eq_p_mem_X {S : Set (TwoVar → Bool)} (h : S = truthSet₁ (.var .p)) :
    S ∈ classicalFamilyX := by
  simp [h]

private lemma eq_q_mem_X {S : Set (TwoVar → Bool)} (h : S = truthSet₁ (.var .q)) :
    S ∈ classicalFamilyX := by
  simp [h]

private lemma eq_or_mem_X {S : Set (TwoVar → Bool)}
    (h : S = truthSet₁ (.or (.var .p) (.var .q))) : S ∈ classicalFamilyX := by
  simp [h]

private lemma eq_imp_pq_mem_X {S : Set (TwoVar → Bool)}
    (h : S = truthSet₁ (.imp (.var .p) (.var .q))) : S ∈ classicalFamilyX := by
  simp [h]

private lemma eq_imp_qp_mem_X {S : Set (TwoVar → Bool)}
    (h : S = truthSet₁ (.imp (.var .q) (.var .p))) : S ∈ classicalFamilyX := by
  simp [h]

private lemma eq_top_mem_X {S : Set (TwoVar → Bool)} (h : S = truthSet₁ (topOf .p)) :
    S ∈ classicalFamilyX := by
  simp [h]

private lemma imp_row_p {T : Set (TwoVar → Bool)} (hT : T ∈ classicalFamilyX) :
    (truthSet₁ (.var .p))ᶜ ∪ T ∈ classicalFamilyX := by
  rw [mem_classicalFamilyX_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_pq_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_pq_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)

private lemma imp_row_q {T : Set (TwoVar → Bool)} (hT : T ∈ classicalFamilyX) :
    (truthSet₁ (.var .q))ᶜ ∪ T ∈ classicalFamilyX := by
  rw [mem_classicalFamilyX_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq_imp_qp_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_qp_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)

private lemma imp_row_or {T : Set (TwoVar → Bool)} (hT : T ∈ classicalFamilyX) :
    (truthSet₁ (.or (.var .p) (.var .q)))ᶜ ∪ T ∈ classicalFamilyX := by
  rw [mem_classicalFamilyX_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq_imp_qp_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_pq_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_pq_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_qp_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)

private lemma imp_row_imp_pq {T : Set (TwoVar → Bool)} (hT : T ∈ classicalFamilyX) :
    (truthSet₁ (.imp (.var .p) (.var .q)))ᶜ ∪ T ∈ classicalFamilyX := by
  rw [mem_classicalFamilyX_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq_p_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_or_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_or_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_qp_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)

private lemma imp_row_imp_qp {T : Set (TwoVar → Bool)} (hT : T ∈ classicalFamilyX) :
    (truthSet₁ (.imp (.var .q) (.var .p)))ᶜ ∪ T ∈ classicalFamilyX := by
  rw [mem_classicalFamilyX_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq_or_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_q_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_or_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_imp_pq_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)
  · exact eq_top_mem_X (twoVar_set_eq fun bp bq ↦ by cases bp <;> cases bq <;> simp)

private lemma imp_row_top {T : Set (TwoVar → Bool)} (hT : T ∈ classicalFamilyX) :
    (truthSet₁ (topOf .p))ᶜ ∪ T ∈ classicalFamilyX := by
  simpa using hT

/-- Closure of `classicalFamilyX` under material implication `→`: if `⟦φ⟧ ∈ X` and `⟦ψ⟧ ∈ X`,
then `⟦φ → ψ⟧ ∈ X`. -/
theorem mem_classicalFamilyX_imp {φ ψ : PropFormula₁ TwoVar}
    (hφ : truthSet₁ φ ∈ classicalFamilyX) (hψ : truthSet₁ ψ ∈ classicalFamilyX) :
    truthSet₁ (.imp φ ψ) ∈ classicalFamilyX := by
  rw [truthSet₁_imp]
  rw [mem_classicalFamilyX_iff] at hφ
  rcases hφ with hφ | hφ | hφ | hφ | hφ | hφ <;> rw [hφ]
  · exact imp_row_p hψ
  · exact imp_row_q hψ
  · exact imp_row_or hψ
  · exact imp_row_imp_pq hψ
  · exact imp_row_imp_qp hψ
  · exact imp_row_top hψ

/-- Closure of `classicalFamilyX` under disjunction `∨`, via `φ ∨ ψ ≡ (φ → ψ) → ψ`. -/
theorem mem_classicalFamilyX_or {φ ψ : PropFormula₁ TwoVar}
    (hφ : truthSet₁ φ ∈ classicalFamilyX) (hψ : truthSet₁ ψ ∈ classicalFamilyX) :
    truthSet₁ (.or φ ψ) ∈ classicalFamilyX := by
  rw [(semEquiv₁_or_imp_imp φ ψ).truthSet₁_eq]
  exact mem_classicalFamilyX_imp (mem_classicalFamilyX_imp hφ hψ) hψ

/-- Every formula in `PropFormula₁ TwoVar` using only `→` has its truth set in
`classicalFamilyX`. -/
theorem mem_classicalFamilyX_of_usesOnlyImp {φ : PropFormula₁ TwoVar}
    (hφ : φ.UsesOnlyImp) : truthSet₁ φ ∈ classicalFamilyX := by
  induction φ with
  | var x =>
    cases x
    · exact eq_p_mem_X rfl
    · exact eq_q_mem_X rfl
  | neg _ => simp at hφ
  | and _ _ => simp at hφ
  | or _ _ => simp at hφ
  | imp ψ χ ihψ ihχ =>
    rw [PropFormula₁.usesOnlyImp_imp] at hφ
    exact mem_classicalFamilyX_imp (ihψ hφ.1) (ihχ hφ.2)

/-- Every formula in `PropFormula₁ TwoVar` using only `∨` and `→` has its truth set in
`classicalFamilyX`. -/
theorem mem_classicalFamilyX_of_usesOnlyOrImp {φ : PropFormula₁ TwoVar}
    (hφ : φ.UsesOnlyOrImp) : truthSet₁ φ ∈ classicalFamilyX := by
  induction φ with
  | var x =>
    cases x
    · exact eq_p_mem_X rfl
    · exact eq_q_mem_X rfl
  | neg _ => simp at hφ
  | and _ _ => simp at hφ
  | or ψ χ ihψ ihχ =>
    rw [PropFormula₁.usesOnlyOrImp_or] at hφ
    exact mem_classicalFamilyX_or (ihψ hφ.1) (ihχ hφ.2)
  | imp ψ χ ihψ ihχ =>
    rw [PropFormula₁.usesOnlyOrImp_imp] at hφ
    exact mem_classicalFamilyX_imp (ihψ hφ.1) (ihχ hφ.2)

/-- The truth set `⟦p ∧ q⟧` of conjunction does not belong to `classicalFamilyX`. -/
theorem and_not_mem_classicalFamilyX :
    truthSet₁ (.and (.var .p) (.var .q)) ∉ classicalFamilyX := by
  intro h
  rw [mem_classicalFamilyX_iff] at h
  rcases h with h | h | h | h | h | h
  · have hv := Set.ext_iff.mp h (twoVal true false); simp at hv
  · have hv := Set.ext_iff.mp h (twoVal false true); simp at hv
  · have hv := Set.ext_iff.mp h (twoVal true false); simp at hv
  · have hv := Set.ext_iff.mp h (twoVal false false); simp at hv
  · have hv := Set.ext_iff.mp h (twoVal false false); simp at hv
  · have hv := Set.ext_iff.mp h (twoVal false false); simp at hv

/-- Over `TwoVar`, no formula built solely from `∨` and `→` is semantically equivalent to
`p ∧ q`. -/
theorem not_semEquiv₁_and_of_usesOnlyOrImp_twoVar (φ : PropFormula₁ TwoVar)
    (hφ : φ.UsesOnlyOrImp) : ¬ SemEquiv₁ φ (.and (.var .p) (.var .q)) := by
  intro heq
  apply and_not_mem_classicalFamilyX
  rw [← heq.truthSet₁_eq]
  exact mem_classicalFamilyX_of_usesOnlyOrImp hφ

/-- Over any variable alphabet `V` containing two distinct variables `p ≠ q`, no formula in
`PropFormula₁ V` built solely from `∨` and `→` is semantically equivalent to `p ∧ q`. -/
theorem not_semEquiv₁_and_of_usesOnlyOrImp {V : Type*} (p q : V) (hpq : p ≠ q)
    (φ : PropFormula₁ V) (hφ : φ.UsesOnlyOrImp) :
    ¬ SemEquiv₁ φ (.and (.var p) (.var q)) := by
  classical
  intro heq
  let σ : V → PropFormula₁ TwoVar := fun x ↦
    if x = p then .var .p else if x = q then .var .q else .var .p
  have hφσ : (φ.bind σ).UsesOnlyOrImp :=
    hφ.bind fun x ↦ by dsimp only [σ]; split_ifs <;> simp
  have hbind : SemEquiv₁ (φ.bind σ) (.and (.var .p) (.var .q)) := by
    have h1 := heq.bind σ
    simpa [σ, hpq.symm] using h1
  exact not_semEquiv₁_and_of_usesOnlyOrImp_twoVar (φ.bind σ) hφσ hbind

/-- Over any variable alphabet `V` containing two distinct variables `p ≠ q`, no formula in
`PropFormula₁ V` built solely from `→` is semantically equivalent to `p ∧ q`. -/
theorem not_semEquiv₁_and_of_usesOnlyImp {V : Type*} (p q : V) (hpq : p ≠ q)
    (φ : PropFormula₁ V) (hφ : φ.UsesOnlyImp) :
    ¬ SemEquiv₁ φ (.and (.var p) (.var q)) :=
  not_semEquiv₁_and_of_usesOnlyOrImp p q hpq φ hφ.usesOnlyOrImp

end TruthSetAlgebra

end Papers.arxiv_2208_04422
