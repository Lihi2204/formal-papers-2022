module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, S. Hitarth, "Window Expressions
   for Stream Data Processing", arXiv:2209.04244v1, https://arxiv.org/abs/2209.04244v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Alphabet Theories, Boolean Extensions, and the Completion Property

This module formalizes Definition 1 (alphabet theories), Definition 5 (boolean-variable
extensions of alphabet theories), relational quantifier-free alphabet theories, and the
completion property from Section 2 and Section 6 of arXiv:2209.04244v1 (*Window Expressions for
Stream Data Processing* by M. Praveen and S. Hitarth).

## Main definitions

* `Papers.arxiv_2209_04244.AlphabetTheory`: An alphabet theory `(α, V, Ψ)` equipped with
  Boolean connectives `bot`, `top`, `and`, `or`, `not` and a decidable satisfaction evaluator
  `eval : (V → α) → Ψ → Bool` (exposing `models : (V → α) → Ψ → Prop`).
* `Papers.arxiv_2209_04244.AlphabetTheory.extendBool` and
  `Papers.arxiv_2209_04244.AlphabetTheory.extendVars`: Boolean-variable extensions
  `𝒜_x` and `𝒜_(x₁,...,x_m,X₁,...,X_n)` preserving closure under Boolean connectives.
* `Papers.arxiv_2209_04244.RelSig`, `Papers.arxiv_2209_04244.AtomicFormula`,
  `Papers.arxiv_2209_04244.QFFormula`, `Papers.arxiv_2209_04244.RelAlphabetTheory`:
  Relational signatures and quantifier-free Boolean combinations of atomic relational formulas
  used in Section 6.
* `Papers.arxiv_2209_04244.RelAlphabetTheory.HasCompletionProperty`: Complete quantifier-free
  type completion property (Demri–D'Souza), together with proofs that `(ℚ, <)` satisfies it
  and `(ℤ, <)` does not.
-/

public section

namespace Papers.arxiv_2209_04244

/-- An alphabet theory `𝒜 = (α, V, Ψ)` with carrier `α`, variable index type `V`,
formula type `Ψ` closed under Boolean connectives `{⊥, ⊤, ∧, ∨, ¬}`, and a decidable satisfaction
evaluator `eval` (Definition 1, `main.tex:286-294`). -/
structure AlphabetTheory (α : Type*) (V : Type*) (Ψ : Type*) where
  /-- Boolean satisfaction evaluator `ν ⊨_𝒜 φ` for a valuation `ν : V → α` and formula
  `φ : Ψ`. -/
  eval : (V → α) → Ψ → Bool
  /-- Falsum formula `⊥ ∈ Ψ`. -/
  bot : Ψ
  /-- Verum formula `⊤ ∈ Ψ`. -/
  top : Ψ
  /-- Conjunction `φ ∧ ψ ∈ Ψ`. -/
  and : Ψ → Ψ → Ψ
  /-- Disjunction `φ ∨ ψ ∈ Ψ`. -/
  or : Ψ → Ψ → Ψ
  /-- Negation `¬φ ∈ Ψ`. -/
  not : Ψ → Ψ
  /-- Semantics of `⊥`. -/
  models_bot' : ∀ ν, eval ν bot ≠ true
  /-- Semantics of `⊤`. -/
  models_top' : ∀ ν, eval ν top = true
  /-- Semantics of `∧`. -/
  models_and' : ∀ ν φ ψ, eval ν (and φ ψ) = true ↔ eval ν φ = true ∧ eval ν ψ = true
  /-- Semantics of `∨`. -/
  models_or' : ∀ ν φ ψ, eval ν (or φ ψ) = true ↔ eval ν φ = true ∨ eval ν ψ = true
  /-- Semantics of `¬`. -/
  models_not' : ∀ ν φ, eval ν (not φ) = true ↔ eval ν φ ≠ true

namespace AlphabetTheory

variable {α V Ψ : Type*}

/-- Satisfaction relation `ν ⊨_𝒜 φ` for a valuation `ν : V → α` and formula `φ : Ψ`. -/
@[expose] def models (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) (φ : Ψ) : Prop :=
  𝒜.eval ν φ = true

/-- Decidability of checking `ν ⊨_𝒜 φ`. -/
instance decModels (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) (φ : Ψ) :
    Decidable (𝒜.models ν φ) :=
  inferInstanceAs (Decidable (𝒜.eval ν φ = true))

/-- Semantics of `⊥`. -/
theorem models_bot (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) : ¬ 𝒜.models ν 𝒜.bot :=
  𝒜.models_bot' ν

/-- Semantics of `⊤`. -/
theorem models_top (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) : 𝒜.models ν 𝒜.top :=
  𝒜.models_top' ν

/-- Semantics of `∧`. -/
theorem models_and (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) (φ ψ : Ψ) :
    𝒜.models ν (𝒜.and φ ψ) ↔ 𝒜.models ν φ ∧ 𝒜.models ν ψ :=
  𝒜.models_and' ν φ ψ

/-- Semantics of `∨`. -/
theorem models_or (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) (φ ψ : Ψ) :
    𝒜.models ν (𝒜.or φ ψ) ↔ 𝒜.models ν φ ∨ 𝒜.models ν ψ :=
  𝒜.models_or' ν φ ψ

/-- Semantics of `¬`. -/
theorem models_not (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) (φ : Ψ) :
    𝒜.models ν (𝒜.not φ) ↔ ¬ 𝒜.models ν φ :=
  𝒜.models_not' ν φ

/-- A formula `φ` in an alphabet theory `𝒜` is satisfiable if some valuation satisfies it. -/
@[expose] def Satisfiable (𝒜 : AlphabetTheory α V Ψ) (φ : Ψ) : Prop :=
  ∃ ν : V → α, 𝒜.models ν φ

/-- Finite conjunction over a list of formulas in an alphabet theory. -/
def bigAnd (𝒜 : AlphabetTheory α V Ψ) : List Ψ → Ψ
  | [] => 𝒜.top
  | φ :: l => 𝒜.and φ (𝒜.bigAnd l)

/-- Finite disjunction over a list of formulas in an alphabet theory. -/
def bigOr (𝒜 : AlphabetTheory α V Ψ) : List Ψ → Ψ
  | [] => 𝒜.bot
  | φ :: l => 𝒜.or φ (𝒜.bigOr l)

/-- Semantics of `bigAnd` on a list of formulas. -/
theorem models_bigAnd (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) (l : List Ψ) :
    𝒜.models ν (𝒜.bigAnd l) ↔ ∀ φ ∈ l, 𝒜.models ν φ := by
  induction l with
  | nil => simp [bigAnd, 𝒜.models_top]
  | cons φ l ih => simp [bigAnd, 𝒜.models_and, ih]

/-- Semantics of `bigOr` on a list of formulas. -/
theorem models_bigOr (𝒜 : AlphabetTheory α V Ψ) (ν : V → α) (l : List Ψ) :
    𝒜.models ν (𝒜.bigOr l) ↔ ∃ φ ∈ l, 𝒜.models ν φ := by
  induction l with
  | nil => simp [bigOr, 𝒜.models_bot]
  | cons φ l ih => simp [bigOr, 𝒜.models_or, ih]

/-- Finite conjunction over a `Finset`, via `Finset.toList` (semantically order-independent). -/
noncomputable def finsetAnd {ι : Type*} (𝒜 : AlphabetTheory α V Ψ) (s : Finset ι)
    (f : ι → Ψ) : Ψ :=
  𝒜.bigAnd (s.toList.map f)

/-- Finite disjunction over a `Finset`, via `Finset.toList`. -/
noncomputable def finsetOr {ι : Type*} (𝒜 : AlphabetTheory α V Ψ) (s : Finset ι)
    (f : ι → Ψ) : Ψ :=
  𝒜.bigOr (s.toList.map f)

/-- Semantics of `finsetAnd`. -/
theorem models_finsetAnd {ι : Type*} (𝒜 : AlphabetTheory α V Ψ) (ν : V → α)
    (s : Finset ι) (f : ι → Ψ) :
    𝒜.models ν (𝒜.finsetAnd s f) ↔ ∀ i ∈ s, 𝒜.models ν (f i) := by
  rw [finsetAnd, models_bigAnd]
  simp

/-- Semantics of `finsetOr`. -/
theorem models_finsetOr {ι : Type*} (𝒜 : AlphabetTheory α V Ψ) (ν : V → α)
    (s : Finset ι) (f : ι → Ψ) :
    𝒜.models ν (𝒜.finsetOr s f) ↔ ∃ i ∈ s, 𝒜.models ν (f i) := by
  rw [finsetOr, models_bigOr]
  simp

/-- Boolean-variable extension `𝒜_x` of an alphabet theory over `k + 1` lookback variables
`Fin (k + 1)` (Definition 5, `main.tex:475-484`). Formulas are represented as functions
`Bool → Ψ` (so Boolean closure holds automatically), with the bit tested at the current
position `Fin.last k` (corresponding to lookback variable `x_0`). -/
def extendBool {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) :
    AlphabetTheory (α × Bool) (Fin (k + 1)) (Bool → Ψ) where
  eval ν f := 𝒜.eval (fun i ↦ (ν i).1) (f (ν (Fin.last k)).2)
  bot _ := 𝒜.bot
  top _ := 𝒜.top
  and f g b := 𝒜.and (f b) (g b)
  or f g b := 𝒜.or (f b) (g b)
  not f b := 𝒜.not (f b)
  models_bot' _ := 𝒜.models_bot' _
  models_top' _ := 𝒜.models_top' _
  models_and' _ _ _ := 𝒜.models_and' _ _ _
  models_or' _ _ _ := 𝒜.models_or' _ _ _
  models_not' _ _ := 𝒜.models_not' _ _

/-- Embedding of an elementary pair `(φ, x = b')` into `𝒜.extendBool` (Definition 5). -/
def extendBoolGuard {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : Ψ) (b' : Bool) :
    Bool → Ψ :=
  fun b ↦ if b = b' then φ else 𝒜.bot

/-- Semantics of an elementary extended guard `(φ, x = b')`: matches Definition 5
`(a, b) ⊨ (φ, x = b') ↔ a ⊨ φ ∧ b = b'`. -/
theorem models_extendBoolGuard {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (ν : Fin (k + 1) → α × Bool) (φ : Ψ) (b' : Bool) :
    𝒜.extendBool.models ν (𝒜.extendBoolGuard φ b') ↔
      𝒜.models (fun i ↦ (ν i).1) φ ∧ (ν (Fin.last k)).2 = b' := by
  change 𝒜.models (fun i ↦ (ν i).1) (if (ν (Fin.last k)).2 = b' then φ else 𝒜.bot) ↔ _
  by_cases h : (ν (Fin.last k)).2 = b'
  · simp [h]
  · simp [h, 𝒜.models_bot]

/-- Multi-tag extension `𝒜_β` of an alphabet theory over `Fin (k + 1)` by a tag type `β`
(instantiated with `(Fin m → Bool) × (Fin n → Bool)` for `𝒜_(x₁,...,x_m,X₁,...,X_n)` in
Definition 5 and Section 2/3). -/
def extendTag {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (β : Type*) :
    AlphabetTheory (α × β) (Fin (k + 1)) (β → Ψ) where
  eval ν f := 𝒜.eval (fun i ↦ (ν i).1) (f (ν (Fin.last k)).2)
  bot _ := 𝒜.bot
  top _ := 𝒜.top
  and f g b := 𝒜.and (f b) (g b)
  or f g b := 𝒜.or (f b) (g b)
  not f b := 𝒜.not (f b)
  models_bot' _ := 𝒜.models_bot' _
  models_top' _ := 𝒜.models_top' _
  models_and' _ _ _ := 𝒜.models_and' _ _ _
  models_or' _ _ _ := 𝒜.models_or' _ _ _
  models_not' _ _ := 𝒜.models_not' _ _

/-- Semantics of `extendTag` on a formula `f : β → Ψ`. -/
theorem models_extendTag {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {β : Type*}
    (ν : Fin (k + 1) → α × β) (f : β → Ψ) :
    (𝒜.extendTag β).models ν f ↔ 𝒜.models (fun i ↦ (ν i).1) (f (ν (Fin.last k)).2) :=
  Iff.rfl

/-- Elementary guard in `extendTag` requiring both `φ` on the base lookback block and a
predicate `p` on the current tag. -/
def extendTagGuard {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {β : Type*}
    (φ : Ψ) (p : β → Bool) : β → Ψ :=
  fun b ↦ if p b then φ else 𝒜.bot

/-- Semantics of `extendTagGuard`. -/
theorem models_extendTagGuard {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {β : Type*}
    (ν : Fin (k + 1) → α × β) (φ : Ψ) (p : β → Bool) :
    (𝒜.extendTag β).models ν (𝒜.extendTagGuard φ p) ↔
      𝒜.models (fun i ↦ (ν i).1) φ ∧ p (ν (Fin.last k)).2 = true := by
  change 𝒜.models (fun i ↦ (ν i).1) (if p (ν (Fin.last k)).2 then φ else 𝒜.bot) ↔ _
  cases h : p (ν (Fin.last k)).2
  · simp [𝒜.models_bot]
  · simp

/-- Variable-list extension `𝒜_(x₁,...,x_m,X₁,...,X_n)` for S-MSO formulas with `m` first-order
and `n` second-order free variables (Definition 5, `main.tex:482-484`). -/
abbrev extendVars {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (m n : ℕ) :
    AlphabetTheory (α × (Fin m → Bool) × (Fin n → Bool)) (Fin (k + 1))
      ((Fin m → Bool) × (Fin n → Bool) → Ψ) :=
  𝒜.extendTag ((Fin m → Bool) × (Fin n → Bool))

end AlphabetTheory

/-! ### Relational Alphabet Theories and the Completion Property (Section 6) -/

/-- A relational signature consisting of relation symbols and their finite arities
(`main.tex:1119-1123`). -/
structure RelSig where
  /-- Type of relation symbols. -/
  Rel : Type*
  /-- Arity of each relation symbol. -/
  arity : Rel → ℕ

/-- An atomic relational formula `R(v₁, ..., v_l)` over a signature `sig` and variable set `V`. -/
@[ext]
structure AtomicFormula (sig : RelSig) (V : Type*) where
  /-- Relation symbol `R`. -/
  rel : sig.Rel
  /-- Argument tuple of variables `(v₁, ..., v_l)`. -/
  args : Fin (sig.arity rel) → V

/-- Equivalence between `AtomicFormula sig V` and a sigma type, used for `Fintype` instances. -/
def AtomicFormula.equivSigma (sig : RelSig) (V : Type*) :
    AtomicFormula sig V ≃ (r : sig.Rel) × (Fin (sig.arity r) → V) where
  toFun a := ⟨a.rel, a.args⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance AtomicFormula.instFintype (sig : RelSig) (V : Type*) [Fintype sig.Rel] [Fintype V] :
    Fintype (AtomicFormula sig V) :=
  Fintype.ofEquiv _ (AtomicFormula.equivSigma sig V).symm

/-- Quantifier-free Boolean combinations of atomic relational formulas (`main.tex:1120-1122`). -/
inductive QFFormula (sig : RelSig) (V : Type*) where
  /-- Falsum `⊥`. -/
  | bot : QFFormula sig V
  /-- Verum `⊤`. -/
  | top : QFFormula sig V
  /-- Atomic relational formula `R(v₁, ..., v_l)`. -/
  | atom : AtomicFormula sig V → QFFormula sig V
  /-- Negation `¬φ`. -/
  | not : QFFormula sig V → QFFormula sig V
  /-- Conjunction `φ ∧ ψ`. -/
  | and : QFFormula sig V → QFFormula sig V → QFFormula sig V
  /-- Disjunction `φ ∨ ψ`. -/
  | or : QFFormula sig V → QFFormula sig V → QFFormula sig V

/-- A relational alphabet theory interpreting a relational signature `sig` on a carrier `α`
with decidable atomic relations. -/
structure RelAlphabetTheory (sig : RelSig) (α : Type*) where
  /-- Boolean interpretation of each relation symbol on `α`. -/
  interpBool : ∀ r : sig.Rel, (Fin (sig.arity r) → α) → Bool

namespace RelAlphabetTheory

variable {sig : RelSig} {α V : Type*}

/-- Interpretation of each relation symbol on `α`. -/
@[expose] def interp (𝒯 : RelAlphabetTheory sig α) (r : sig.Rel)
    (xs : Fin (sig.arity r) → α) : Prop :=
  𝒯.interpBool r xs = true

/-- Decidability of atomic relation evaluation. -/
instance decInterp (𝒯 : RelAlphabetTheory sig α) (r : sig.Rel)
    (xs : Fin (sig.arity r) → α) : Decidable (𝒯.interp r xs) :=
  inferInstanceAs (Decidable (𝒯.interpBool r xs = true))

/-- Satisfaction of an atomic relational formula `R(v₁, ..., v_l)` under valuation `ν`. -/
@[expose] def modelsAtom (𝒯 : RelAlphabetTheory sig α) (ν : V → α)
    (a : AtomicFormula sig V) : Prop :=
  𝒯.interp a.rel (fun i ↦ ν (a.args i))

instance (𝒯 : RelAlphabetTheory sig α) (ν : V → α) (a : AtomicFormula sig V) :
    Decidable (𝒯.modelsAtom ν a) :=
  𝒯.decInterp a.rel (fun i ↦ ν (a.args i))

/-- Satisfaction of a quantifier-free relational formula under valuation `ν`. -/
@[expose] def modelsQF (𝒯 : RelAlphabetTheory sig α) (ν : V → α) : QFFormula sig V → Prop
  | .bot => False
  | .top => True
  | .atom a => 𝒯.modelsAtom ν a
  | .not φ => ¬ 𝒯.modelsQF ν φ
  | .and φ ψ => 𝒯.modelsQF ν φ ∧ 𝒯.modelsQF ν ψ
  | .or φ ψ => 𝒯.modelsQF ν φ ∨ 𝒯.modelsQF ν ψ

instance decModelsQF (𝒯 : RelAlphabetTheory sig α) (ν : V → α) :
    ∀ φ : QFFormula sig V, Decidable (𝒯.modelsQF ν φ)
  | .bot => instDecidableFalse
  | .top => instDecidableTrue
  | .atom a => 𝒯.decInterp a.rel (fun i ↦ ν (a.args i))
  | .not φ => @instDecidableNot _ (𝒯.decModelsQF ν φ)
  | .and φ ψ => @instDecidableAnd _ _ (𝒯.decModelsQF ν φ) (𝒯.decModelsQF ν ψ)
  | .or φ ψ => @instDecidableOr _ _ (𝒯.decModelsQF ν φ) (𝒯.decModelsQF ν ψ)

/-- The `AlphabetTheory` induced by a relational alphabet theory `𝒯` over variables `V`. -/
def toAlphabetTheory (𝒯 : RelAlphabetTheory sig α) (V : Type*) :
    AlphabetTheory α V (QFFormula sig V) where
  eval ν φ := decide (𝒯.modelsQF ν φ)
  bot := .bot
  top := .top
  and := .and
  or := .or
  not := .not
  models_bot' _ := by simp [modelsQF]
  models_top' _ := by simp [modelsQF]
  models_and' _ _ _ := by simp [modelsQF]
  models_or' _ _ _ := by simp [modelsQF]
  models_not' _ _ := by simp [modelsQF]

/-- Satisfaction in `𝒯.toAlphabetTheory V` coincides with `𝒯.modelsQF`. -/
theorem models_toAlphabetTheory (𝒯 : RelAlphabetTheory sig α) (V : Type*)
    (ν : V → α) (φ : QFFormula sig V) :
    (𝒯.toAlphabetTheory V).models ν φ ↔ 𝒯.modelsQF ν φ := by
  simp only [AlphabetTheory.models, toAlphabetTheory, decide_eq_true_eq]

/-- `modelsQF` on `.bot` is `False`. -/
theorem modelsQF_bot (𝒯 : RelAlphabetTheory sig α) (ν : V → α) :
    𝒯.modelsQF ν .bot ↔ False :=
  Iff.rfl

/-- `modelsQF` on `.top` is `True`. -/
theorem modelsQF_top (𝒯 : RelAlphabetTheory sig α) (ν : V → α) :
    𝒯.modelsQF ν .top ↔ True :=
  Iff.rfl

/-- `modelsQF` on `.atom a` is `modelsAtom`. -/
theorem modelsQF_atom (𝒯 : RelAlphabetTheory sig α) (ν : V → α) (a : AtomicFormula sig V) :
    𝒯.modelsQF ν (.atom a) ↔ 𝒯.modelsAtom ν a :=
  show 𝒯.modelsQF ν (.atom a) ↔ 𝒯.modelsAtom ν a from Iff.rfl

/-- `modelsQF` commutes with `.not`. -/
theorem modelsQF_not (𝒯 : RelAlphabetTheory sig α) (ν : V → α) (φ : QFFormula sig V) :
    𝒯.modelsQF ν (.not φ) ↔ ¬ 𝒯.modelsQF ν φ :=
  Iff.rfl

/-- `modelsQF` commutes with `.and`. -/
theorem modelsQF_and (𝒯 : RelAlphabetTheory sig α) (ν : V → α) (φ ψ : QFFormula sig V) :
    𝒯.modelsQF ν (.and φ ψ) ↔ 𝒯.modelsQF ν φ ∧ 𝒯.modelsQF ν ψ :=
  Iff.rfl

/-- `modelsQF` commutes with `.or`. -/
theorem modelsQF_or (𝒯 : RelAlphabetTheory sig α) (ν : V → α) (φ ψ : QFFormula sig V) :
    𝒯.modelsQF ν (.or φ ψ) ↔ 𝒯.modelsQF ν φ ∨ 𝒯.modelsQF ν ψ :=
  Iff.rfl

/-- Two valuations that agree on all atomic formulas agree on all quantifier-free formulas. -/
theorem modelsQF_iff_of_atom_equiv (𝒯 : RelAlphabetTheory sig α) {ν₁ ν₂ : V → α}
    (h : ∀ a : AtomicFormula sig V, 𝒯.modelsAtom ν₁ a ↔ 𝒯.modelsAtom ν₂ a) :
    ∀ φ : QFFormula sig V, 𝒯.modelsQF ν₁ φ ↔ 𝒯.modelsQF ν₂ φ
  | .bot => Iff.rfl
  | .top => Iff.rfl
  | .atom a => h a
  | .not φ => not_congr (𝒯.modelsQF_iff_of_atom_equiv h φ)
  | .and φ ψ =>
      and_congr (𝒯.modelsQF_iff_of_atom_equiv h φ) (𝒯.modelsQF_iff_of_atom_equiv h ψ)
  | .or φ ψ =>
      or_congr (𝒯.modelsQF_iff_of_atom_equiv h φ) (𝒯.modelsQF_iff_of_atom_equiv h ψ)

/-- Complete quantifier-free atomic type of a valuation `ν : V → α`. -/
def atomicType (𝒯 : RelAlphabetTheory sig α) (ν : V → α) : AtomicFormula sig V → Bool :=
  fun a ↦ decide (𝒯.modelsAtom ν a)

/-- Equality of `atomicType` is equivalent to agreement on all atomic formulas. -/
theorem atomicType_eq_iff (𝒯 : RelAlphabetTheory sig α) (ν₁ ν₂ : V → α) :
    𝒯.atomicType ν₁ = 𝒯.atomicType ν₂ ↔
      ∀ a : AtomicFormula sig V, 𝒯.modelsAtom ν₁ a ↔ 𝒯.modelsAtom ν₂ a := by
  constructor
  · intro h a
    have ha := congr_fun h a
    simpa [atomicType] using ha
  · intro h
    funext a
    simp [atomicType, h a]

/-- The Demri–D'Souza completion property on `V` (Section 6, `main.tex:1127-1146`):
for every realizable complete atomic type (witnessed by `u : V → α`), every subset `V' ⊆ V`,
and every partial valuation `v' : V' → α` agreeing with `u` on all atomic formulas using only
variables in `V'`, there exists an extension `v : V → α` of `v'` having the same complete
atomic type as `u`. -/
def HasCompletionProperty (𝒯 : RelAlphabetTheory sig α) (V : Type*) : Prop :=
  ∀ (u : V → α) (V' : Set V) (v' : V' → α),
    (∀ (a : AtomicFormula sig V) (ha : ∀ i, a.args i ∈ V'),
      𝒯.interp a.rel (fun i ↦ v' ⟨a.args i, ha i⟩) ↔ 𝒯.modelsAtom u a) →
    ∃ v : V → α, (∀ x : V', v x.1 = v' x) ∧
      ∀ a : AtomicFormula sig V, 𝒯.modelsAtom v a ↔ 𝒯.modelsAtom u a

/-- Unfolding characterization of `HasCompletionProperty`. -/
theorem hasCompletionProperty_iff (𝒯 : RelAlphabetTheory sig α) (V : Type*) :
    𝒯.HasCompletionProperty V ↔
      ∀ (u : V → α) (V' : Set V) (v' : V' → α),
        (∀ (a : AtomicFormula sig V) (ha : ∀ i, a.args i ∈ V'),
          𝒯.interp a.rel (fun i ↦ v' ⟨a.args i, ha i⟩) ↔ 𝒯.modelsAtom u a) →
        ∃ v : V → α, (∀ x : V', v x.1 = v' x) ∧
          ∀ a : AtomicFormula sig V, 𝒯.modelsAtom v a ↔ 𝒯.modelsAtom u a := by
  constructor <;> exact fun h u V' v' ha ↦ h u V' v' fun a hfa ↦ ha a hfa

/-- Literal (un-completed) version of the completion property as stated in `main.tex:1129-1137`,
quantifying over arbitrary satisfiable sets of atomic formulas `Φ` rather than complete types. -/
def HasLiteralCompletionProperty (𝒯 : RelAlphabetTheory sig α) (V : Type*) : Prop :=
  ∀ (Φ : Set (AtomicFormula sig V)) (_hSat : ∃ u : V → α, ∀ a ∈ Φ, 𝒯.modelsAtom u a)
    (V' : Set V) (v' : V' → α),
    (∀ (a : AtomicFormula sig V), a ∈ Φ → ∀ (ha : ∀ i, a.args i ∈ V'),
      𝒯.interp a.rel (fun i ↦ v' ⟨a.args i, ha i⟩)) →
    ∃ v : V → α, (∀ x : V', v x.1 = v' x) ∧ ∀ a ∈ Φ, 𝒯.modelsAtom v a

end RelAlphabetTheory

/-! ### Canonical Order Theories: `(ℚ, <)` and `(ℤ, <)` -/

/-- Relational signature with a single binary relation symbol `<`. -/
abbrev ltRelSig : RelSig :=
  ⟨Unit, fun _ ↦ 2⟩

instance : Fintype ltRelSig.Rel :=
  inferInstanceAs (Fintype Unit)

/-- The relational alphabet theory `(ℚ, <)` (`main.tex:1143-1144`). -/
@[expose] def ratLtTheory : RelAlphabetTheory ltRelSig ℚ where
  interpBool _ xs := decide (xs 0 < xs 1)

/-- Atomic satisfaction in `(ℚ, <)` compares the two argument values by `<`. -/
theorem ratLtTheory_modelsAtom_iff {V : Type*} (ν : V → ℚ) (a : AtomicFormula ltRelSig V) :
    ratLtTheory.modelsAtom ν a ↔ ν (a.args 0) < ν (a.args 1) := by
  rcases a with ⟨_, args⟩
  simp [RelAlphabetTheory.modelsAtom, RelAlphabetTheory.interp, ratLtTheory]

/-- The relational alphabet theory `(ℤ, <)` (`main.tex:1137-1143`). -/
@[expose] def intLtTheory : RelAlphabetTheory ltRelSig ℤ where
  interpBool _ xs := decide (xs 0 < xs 1)

private lemma exists_rat_between_order {β : Type*} (s : Finset β) (u : β → ℚ) (v : β → ℚ)
    (hord : ∀ x ∈ s, ∀ y ∈ s, v x < v y ↔ u x < u y) (q : ℚ) :
    ∃ r : ℚ, ∀ x ∈ s, (v x < r ↔ u x < q) ∧ (r < v x ↔ q < u x) := by
  by_cases heq : ∃ x ∈ s, u x = q
  · rcases heq with ⟨x₀, hx₀, hux₀⟩
    refine ⟨v x₀, fun x hx ↦ ?_⟩
    rw [← hux₀]
    exact ⟨hord x hx x₀ hx₀, hord x₀ hx₀ x hx⟩
  · push Not at heq
    let L := (s.filter (fun x ↦ u x < q)).image v
    let U := (s.filter (fun x ↦ q < u x)).image v
    have hLU : ∀ a ∈ L, ∀ b ∈ U, a < b := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hx hy
      exact (hord x hx.1 y hy.1).mpr (lt_trans hx.2 hy.2)
    have hspec : ∃ r : ℚ, (∀ a ∈ L, a < r) ∧ (∀ b ∈ U, r < b) := by
      by_cases hL : L.Nonempty
      · by_cases hU : U.Nonempty
        · refine ⟨(L.max' hL + U.min' hU) / 2, ?_, ?_⟩
          · intro a ha
            have h1 : a ≤ L.max' hL := Finset.le_max' L a ha
            have h2 : L.max' hL < U.min' hU :=
              hLU _ (Finset.max'_mem L hL) _ (Finset.min'_mem U hU)
            linarith
          · intro b hb
            have h1 : U.min' hU ≤ b := Finset.min'_le U b hb
            have h2 : L.max' hL < U.min' hU :=
              hLU _ (Finset.max'_mem L hL) _ (Finset.min'_mem U hU)
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hU
          refine ⟨L.max' hL + 1, ?_, by simp [hU]⟩
          intro a ha
          have h1 : a ≤ L.max' hL := Finset.le_max' L a ha
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        by_cases hU : U.Nonempty
        · refine ⟨U.min' hU - 1, by simp [hL], ?_⟩
          intro b hb
          have h1 : U.min' hU ≤ b := Finset.min'_le U b hb
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hU
          exact ⟨0, by simp [hL], by simp [hU]⟩
    rcases hspec with ⟨r, hrL, hrU⟩
    refine ⟨r, fun x hx ↦ ?_⟩
    have hne : u x ≠ q := heq x hx
    constructor
    · constructor
      · intro hv
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · have : v x ∈ U := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hgt⟩, rfl⟩
          linarith [hrU (v x) this]
      · intro hlt
        exact hrL (v x) (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, rfl⟩)
    · constructor
      · intro hv
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : v x ∈ L := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, rfl⟩
          linarith [hrL (v x) this]
        · exact hgt
      · intro hgt
        exact hrU (v x) (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hgt⟩, rfl⟩)

private lemma extend_rat_order {V : Type*} [DecidableEq V] (u : V → ℚ) :
    ∀ (s t : Finset V) (v₀ : V → ℚ),
      (∀ x ∈ s, ∀ y ∈ s, v₀ x < v₀ y ↔ u x < u y) →
      ∃ v : V → ℚ, (∀ x ∈ s, v x = v₀ x) ∧
        ∀ x ∈ s ∪ t, ∀ y ∈ s ∪ t, v x < v y ↔ u x < u y := by
  intro s t
  induction t using Finset.induction_on generalizing s with
  | empty =>
    intro v₀ hord
    exact ⟨v₀, fun _ _ ↦ rfl, by simpa using hord⟩
  | @insert z t hz ih =>
    intro v₀ hord
    by_cases hzs : z ∈ s
    · have hst : s ∪ insert z t = s ∪ t := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hzs
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [hst]
      exact ih s v₀ hord
    · obtain ⟨r, hr⟩ := exists_rat_between_order s u v₀ hord (u z)
      let v₁ : V → ℚ := fun x ↦ if x = z then r else v₀ x
      have hv₁_ord : ∀ x ∈ insert z s, ∀ y ∈ insert z s, v₁ x < v₁ y ↔ u x < u y := by
        intro x hx y hy
        rw [Finset.mem_insert] at hx hy
        rcases hx with hxz_eq | hx
        · subst hxz_eq
          rcases hy with hyz_eq | hy
          · subst hyz_eq
            simp [v₁]
          · have hyz : y ≠ x := fun h ↦ hzs (h ▸ hy)
            simp only [v₁, ↓reduceIte, hyz]
            exact (hr y hy).2
        · rcases hy with hyz_eq | hy
          · subst hyz_eq
            have hxz : x ≠ y := fun h ↦ hzs (h ▸ hx)
            simp only [v₁, ↓reduceIte, hxz]
            exact (hr x hx).1
          · have hxz : x ≠ z := fun h ↦ hzs (h ▸ hx)
            have hyz : y ≠ z := fun h ↦ hzs (h ▸ hy)
            simp only [v₁, hxz, hyz, ↓reduceIte]
            exact hord x hx y hy
      obtain ⟨v, hvs, hvord⟩ := ih (insert z s) v₁ hv₁_ord
      have hst : s ∪ insert z t = insert z s ∪ t := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      refine ⟨v, ?_, by rw [hst]; exact hvord⟩
      intro x hx
      have hxz : x ≠ z := fun h ↦ hzs (h ▸ hx)
      rw [hvs x (Finset.mem_insert_of_mem hx)]
      simp [v₁, hxz]

/-- `(ℚ, <)` satisfies the Demri–D'Souza completion property on every finite variable set
(`main.tex:1143-1144`). -/
theorem ratLtTheory_hasCompletionProperty {V : Type*} [Finite V] :
    ratLtTheory.HasCompletionProperty V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro u V' v' hv'
  let s : Finset V := Finset.univ.filter (fun x ↦ x ∈ V')
  let v₀ : V → ℚ := fun x ↦ if hx : x ∈ V' then v' ⟨x, hx⟩ else 0
  have hord : ∀ x ∈ s, ∀ y ∈ s, v₀ x < v₀ y ↔ u x < u y := by
    intro x hx y hy
    have hx' : x ∈ V' := (Finset.mem_filter.mp hx).2
    have hy' : y ∈ V' := (Finset.mem_filter.mp hy).2
    let a : AtomicFormula ltRelSig V := ⟨(), ![x, y]⟩
    have ha : ∀ i : Fin 2, a.args i ∈ V' := by
      intro i
      fin_cases i
      · exact hx'
      · exact hy'
    have h := hv' a ha
    simpa [a, v₀, hx', hy', ratLtTheory, RelAlphabetTheory.modelsAtom,
      RelAlphabetTheory.interp] using h
  obtain ⟨v, hvs, hvord⟩ := extend_rat_order u s Finset.univ v₀ hord
  refine ⟨v, ?_, ?_⟩
  · intro x
    have hx : x.1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    rw [hvs x.1 hx]
    simp [v₀, x.2]
  · intro a
    have h0 : a.args 0 ∈ s ∪ Finset.univ := Finset.mem_union_right _ (Finset.mem_univ _)
    have h1 : a.args 1 ∈ s ∪ Finset.univ := Finset.mem_union_right _ (Finset.mem_univ _)
    simpa [ratLtTheory_modelsAtom_iff] using hvord (a.args 0) h0 (a.args 1) h1

/-- `(ℤ, <)` does NOT satisfy the completion property on 3 variables (`main.tex:1137-1143`). -/
theorem intLtTheory_not_hasCompletionProperty :
    ¬ intLtTheory.HasCompletionProperty (Fin 3) := by
  intro hcomp
  let u : Fin 3 → ℤ := ![1, 3, 2]
  let V' : Set (Fin 3) := {0, 1}
  let v' : V' → ℤ := fun x ↦ if x.1 = 0 then 1 else 2
  have hv' : ∀ (a : AtomicFormula ltRelSig (Fin 3)) (ha : ∀ i, a.args i ∈ V'),
      intLtTheory.interp a.rel (fun i ↦ v' ⟨a.args i, ha i⟩) ↔
        intLtTheory.modelsAtom u a := by
    rintro ⟨⟨⟩, args⟩ ha
    have h0 : args 0 ∈ V' := ha 0
    have h1 : args 1 ∈ V' := ha 1
    simp only [V', Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      simp [intLtTheory, RelAlphabetTheory.modelsAtom, RelAlphabetTheory.interp, v', u, h0, h1]
  obtain ⟨v, hv_ext, hv_all⟩ := hcomp u V' v' hv'
  have hv0 : v 0 = 1 := by
    have := hv_ext ⟨0, Or.inl rfl⟩
    simpa [v'] using this
  have hv1 : v 1 = 2 := by
    have := hv_ext ⟨1, Or.inr rfl⟩
    simpa [v'] using this
  have hlt1 : v 0 < v 2 := by
    have h := (hv_all ⟨(), ![0, 2]⟩).mpr (by decide)
    simpa [intLtTheory, RelAlphabetTheory.modelsAtom, RelAlphabetTheory.interp] using h
  have hlt2 : v 2 < v 1 := by
    have h := (hv_all ⟨(), ![2, 1]⟩).mpr (by decide)
    simpa [intLtTheory, RelAlphabetTheory.modelsAtom, RelAlphabetTheory.interp] using h
  omega

/-- Even `(ℚ, <)` fails the literal (un-completed) completion property of `main.tex:1129-1137`:
for `Φ = {x < z, z < y}` and `V' = {x, y}`, `Φ ↾ V' = ∅`, so `v'(x) = 2, v'(y) = 1` vacuously
satisfies `Φ ↾ V'` yet admits no extension satisfying `Φ`. -/
theorem ratLtTheory_not_hasLiteralCompletionProperty :
    ¬ ratLtTheory.HasLiteralCompletionProperty (Fin 3) := by
  intro hcomp
  let a₁ : AtomicFormula ltRelSig (Fin 3) := ⟨(), ![0, 2]⟩
  let a₂ : AtomicFormula ltRelSig (Fin 3) := ⟨(), ![2, 1]⟩
  let Φ : Set (AtomicFormula ltRelSig (Fin 3)) := {a₁, a₂}
  have hSat : ∃ u : Fin 3 → ℚ, ∀ a ∈ Φ, ratLtTheory.modelsAtom u a := by
    refine ⟨![0, 2, 1], ?_⟩
    intro a ha
    rcases ha with rfl | rfl <;>
      simp [a₁, a₂, ratLtTheory, RelAlphabetTheory.modelsAtom, RelAlphabetTheory.interp]
  let V' : Set (Fin 3) := {0, 1}
  let v' : V' → ℚ := fun x ↦ if x.1 = 0 then 2 else 1
  have hv' : ∀ a ∈ Φ, ∀ ha : ∀ i, a.args i ∈ V',
      ratLtTheory.interp a.rel (fun i ↦ v' ⟨a.args i, ha i⟩) := by
    intro a ha haV
    rcases ha with rfl | rfl
    · have h1 : a₁.args (1 : Fin 2) ∈ V' := haV (1 : Fin 2)
      simp [a₁, V'] at h1
    · have h0 : a₂.args (0 : Fin 2) ∈ V' := haV (0 : Fin 2)
      simp [a₂, V'] at h0
  obtain ⟨v, hv_ext, hv_all⟩ := hcomp Φ hSat V' v' hv'
  have hv0 : v 0 = 2 := by
    have := hv_ext ⟨0, Or.inl rfl⟩
    simpa [v'] using this
  have hv1 : v 1 = 1 := by
    have := hv_ext ⟨1, Or.inr rfl⟩
    simpa [v'] using this
  have h1 : v 0 < v 2 := by
    simpa [a₁, ratLtTheory_modelsAtom_iff] using hv_all a₁ (Or.inl rfl)
  have h2 : v 2 < v 1 := by
    simpa [a₂, ratLtTheory_modelsAtom_iff] using hv_all a₂ (Or.inr rfl)
  linarith

end Papers.arxiv_2209_04244
