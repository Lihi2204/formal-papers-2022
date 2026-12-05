module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schöpp, Chuangjie Xu, "Inferring
   Region Types via an Abstract Notion of Environment Transformation", arXiv:2209.02147,
   https://arxiv.org/abs/2209.02147. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

/-!
# Featherweight Java Syntax, Class Typing, and Operational Semantics

This module formalizes Section 2.1 (`sec:FJ`, `main.tex:298-335`) of Ulrich Schöpp and
Chuangjie Xu, *Inferring Region Types via an Abstract Notion of Environment Transformation*
(`arXiv:2209.02147`), including Featherweight Java syntax, program structure, standard FJ class
typing, big-step mutable-heap operational semantics, and standard FJ class type soundness.

## Main definitions

- `Papers.arxiv_2209_02147.Expr`: Featherweight Java expressions (`main.tex:316-320`).
- `Papers.arxiv_2209_02147.FJProgram`, `Papers.arxiv_2209_02147.FJProgram.WellFormed`:
  FJ programs `(≺, fields, methods, mtable)` (`main.tex:325-335`).
- `Papers.arxiv_2209_02147.FJClassTypes`, `Papers.arxiv_2209_02147.FJExprHasType`,
  `Papers.arxiv_2209_02147.FJProgram.ClassWellTyped`: standard FJ class typing (`main.tex:334`).
- `Papers.arxiv_2209_02147.Eval`: big-step operational semantics of FJ with mutable heap.

## Main results

- `Papers.arxiv_2209_02147.Eval.heapExtends`: heap monotonicity under evaluation.
- `Papers.arxiv_2209_02147.fj_class_soundness`: standard FJ class type preservation.
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Helper Environment Binding Operations -/

/-- Update a variable environment at a single variable `x`. -/
def updateVar {Var α : Type*} [DecidableEq Var] (f : Var → α) (x : Var) (a : α) : Var → α :=
  fun y ↦ if y = x then a else f y

@[simp]
lemma updateVar_self {Var α : Type*} [DecidableEq Var] (f : Var → α) (x : Var) (a : α) :
    updateVar f x a x = a := by
  simp [updateVar]

@[simp]
lemma updateVar_ne {Var α : Type*} [DecidableEq Var] (f : Var → α) {x y : Var}
    (h : y ≠ x) (a : α) :
    updateVar f x a y = f y := by
  simp [updateVar, h]

/-- Bind a list of distinct variables `xs` to corresponding values `as` on top of `f`. -/
def bindVars {Var α : Type*} [DecidableEq Var] (f : Var → α) :
    List Var → List α → Var → α
  | [], _, y => f y
  | _, [], y => f y
  | x :: xs, a :: as, y => bindVars (updateVar f x a) xs as y

lemma bindVars_not_mem {Var α : Type*} [DecidableEq Var] :
    ∀ (f : Var → α) (xs : List Var) (as : List α) {y : Var},
      y ∉ xs → bindVars f xs as y = f y
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | f, x :: xs, a :: as, y, hnot => by
    have hne : y ≠ x := fun h ↦ hnot (by simp [h])
    have hnot' : y ∉ xs := fun h ↦ hnot (by simp [h])
    simp only [bindVars]
    rw [bindVars_not_mem (updateVar f x a) xs as hnot', updateVar_ne f hne]

lemma bindVars_getElem {Var α : Type*} [DecidableEq Var] :
    ∀ (f : Var → α) (xs : List Var) (as : List α)
      (_hnodup : xs.Nodup) (_hlen : as.length = xs.length) (i : ℕ) (hi : i < xs.length),
      bindVars f xs as xs[i] = as[i]'(by omega)
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _ :: _, [], _, hlen, _, _ => absurd hlen (by simp)
  | f, x :: xs, a :: as, hnodup, hlen, 0, _ => by
    rw [List.nodup_cons] at hnodup
    simp only [bindVars, List.getElem_cons_zero]
    rw [bindVars_not_mem (updateVar f x a) xs as hnodup.1, updateVar_self]
  | f, x :: xs, a :: as, hnodup, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnodup
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [bindVars, List.getElem_cons_succ]
    exact bindVars_getElem (updateVar f x a) xs as hnodup.2 hlen i (Nat.lt_of_succ_lt_succ hi)

lemma bindVars_mem_iff {Var α : Type*} [DecidableEq Var] {f : Var → α} {xs : List Var}
    {as : List α} (hnodup : xs.Nodup) (hlen : as.length = xs.length) {y : Var} :
    (y ∈ xs → ∃ (i : ℕ) (hi : i < xs.length), xs[i] = y ∧ bindVars f xs as y = as[i]'(by omega)) ∧
    (y ∉ xs → bindVars f xs as y = f y) := by
  refine ⟨fun hmem ↦ ?_, bindVars_not_mem f xs as⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  exact ⟨i, hi, rfl, bindVars_getElem f xs as hnodup hlen i hi⟩

/-! ### Section 2.1: Featherweight Java Syntax and Programs (`main.tex:298-335`) -/

/-- Featherweight Java expressions (`main.tex:316-320`). -/
inductive Expr (Var Cls Fld Mtd Pos : Type*)
  /-- Local variable `x`. -/
  | var (x : Var) : Expr Var Cls Fld Mtd Pos
  /-- Let-binding `let x = e₁ in e₂`. -/
  | letIn (x : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) : Expr Var Cls Fld Mtd Pos
  /-- Conditional equality test `if x = y then e₁ else e₂`. -/
  | ifEq (x y : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) : Expr Var Cls Fld Mtd Pos
  /-- Null literal `null`. -/
  | null : Expr Var Cls Fld Mtd Pos
  /-- Object allocation `new^ℓ C` with label `ℓ ∈ Pos`. -/
  | new (ℓ : Pos) (C : Cls) : Expr Var Cls Fld Mtd Pos
  /-- Type cast `(C) e`. -/
  | cast (C : Cls) (e : Expr Var Cls Fld Mtd Pos) : Expr Var Cls Fld Mtd Pos
  /-- Method invocation `x^C.m(ȳ)`. -/
  | call (x : Var) (C : Cls) (m : Mtd) (ys : List Var) : Expr Var Cls Fld Mtd Pos
  /-- Field read `x^C.f`. -/
  | getField (x : Var) (C : Cls) (f : Fld) : Expr Var Cls Fld Mtd Pos
  /-- Field update `x^C.f := y`. -/
  | setField (x : Var) (C : Cls) (f : Fld) (y : Var) : Expr Var Cls Fld Mtd Pos
  deriving DecidableEq

namespace Expr

variable {Var Cls Fld Mtd Pos : Type*}

/-- Free variables of an FJ expression. -/
def freeVars : Expr Var Cls Fld Mtd Pos → Set Var
  | .var x => {x}
  | .letIn x e₁ e₂ => e₁.freeVars ∪ (e₂.freeVars \ {x})
  | .ifEq x y e₁ e₂ => {x, y} ∪ e₁.freeVars ∪ e₂.freeVars
  | .null => ∅
  | .new _ _ => ∅
  | .cast _ e => e.freeVars
  | .call x _ _ ys => insert x { y | y ∈ ys }
  | .getField x _ _ => {x}
  | .setField x _ _ y => {x, y}

/-- Side condition that `NullType` does not occur in `new` or `cast` expressions
(`main.tex:323`). -/
def NoNullType (nullType : Cls) : Expr Var Cls Fld Mtd Pos → Prop
  | .var _ => True
  | .letIn _ e₁ e₂ => e₁.NoNullType nullType ∧ e₂.NoNullType nullType
  | .ifEq _ _ e₁ e₂ => e₁.NoNullType nullType ∧ e₂.NoNullType nullType
  | .null => True
  | .new _ C => C ≠ nullType
  | .cast C e => C ≠ nullType ∧ e.NoNullType nullType
  | .call _ _ _ _ => True
  | .getField _ _ _ => True
  | .setField _ _ _ _ => True

@[simp] lemma freeVars_var (x : Var) :
    (Expr.var x : Expr Var Cls Fld Mtd Pos).freeVars = {x} := by rfl
@[simp] lemma freeVars_letIn (x : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    (Expr.letIn x e₁ e₂).freeVars = e₁.freeVars ∪ (e₂.freeVars \ {x}) := by rfl
@[simp] lemma freeVars_ifEq (x y : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    (Expr.ifEq x y e₁ e₂).freeVars = {x, y} ∪ e₁.freeVars ∪ e₂.freeVars := by rfl
@[simp] lemma freeVars_null : (Expr.null : Expr Var Cls Fld Mtd Pos).freeVars = ∅ := by rfl
@[simp] lemma freeVars_new (ℓ : Pos) (C : Cls) :
    (Expr.new ℓ C : Expr Var Cls Fld Mtd Pos).freeVars = ∅ := by rfl
@[simp] lemma freeVars_cast (C : Cls) (e : Expr Var Cls Fld Mtd Pos) :
    (Expr.cast C e).freeVars = e.freeVars := by rfl
@[simp] lemma freeVars_call (x : Var) (C : Cls) (m : Mtd) (ys : List Var) :
    (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).freeVars = insert x { y | y ∈ ys } := by rfl
@[simp] lemma freeVars_getField (x : Var) (C : Cls) (f : Fld) :
    (Expr.getField x C f : Expr Var Cls Fld Mtd Pos).freeVars = {x} := by rfl
@[simp] lemma freeVars_setField (x : Var) (C : Cls) (f : Fld) (y : Var) :
    (Expr.setField x C f y : Expr Var Cls Fld Mtd Pos).freeVars = {x, y} := by rfl

@[simp] lemma noNullType_var (n : Cls) (x : Var) :
    (Expr.var x : Expr Var Cls Fld Mtd Pos).NoNullType n ↔ True := by rfl
lemma noNullType_letIn (n : Cls) (x : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    (Expr.letIn x e₁ e₂).NoNullType n ↔ e₁.NoNullType n ∧ e₂.NoNullType n := by rfl
lemma noNullType_ifEq (n : Cls) (x y : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    (Expr.ifEq x y e₁ e₂).NoNullType n ↔ e₁.NoNullType n ∧ e₂.NoNullType n := by rfl
@[simp] lemma noNullType_null (n : Cls) :
    (Expr.null : Expr Var Cls Fld Mtd Pos).NoNullType n ↔ True := by rfl
@[simp] lemma noNullType_new (n : Cls) (ℓ : Pos) (C : Cls) :
    (Expr.new ℓ C : Expr Var Cls Fld Mtd Pos).NoNullType n ↔ C ≠ n := by rfl
lemma noNullType_cast (n : Cls) (C : Cls) (e : Expr Var Cls Fld Mtd Pos) :
    (Expr.cast C e).NoNullType n ↔ C ≠ n ∧ e.NoNullType n := by rfl
@[simp] lemma noNullType_call (n : Cls) (x : Var) (C : Cls) (m : Mtd) (ys : List Var) :
    (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).NoNullType n ↔ True := by rfl
@[simp] lemma noNullType_getField (n : Cls) (x : Var) (C : Cls) (f : Fld) :
    (Expr.getField x C f : Expr Var Cls Fld Mtd Pos).NoNullType n ↔ True := by rfl
@[simp] lemma noNullType_setField (n : Cls) (x : Var) (C : Cls) (f : Fld) (y : Var) :
    (Expr.setField x C f y : Expr Var Cls Fld Mtd Pos).NoNullType n ↔ True := by rfl

end Expr

/-- A Featherweight Java program `(≺, fields, methods, mtable)` (`main.tex:323-335`) with
distinguished elements `Object`, `NullType`, and `this`. -/
structure FJProgram (Var Cls Fld Mtd Pos : Type*) where
  /-- Distinguished root class `Object`. -/
  object : Cls
  /-- Distinguished null class `NullType`. -/
  nullType : Cls
  /-- Distinguished receiver variable `this`. -/
  thisVar : Var
  /-- Immediate subclass relation `≺`. -/
  immSub : Cls → Cls → Prop
  /-- Fields of each class `fields(C)`. -/
  fields : Cls → Finset Fld
  /-- Methods of each class `methods(C)`. -/
  methods : Cls → Finset Mtd
  /-- Method table mapping `(C, m)` to formal parameters and body. -/
  mtable : Cls → Mtd → Option (List Var × Expr Var Cls Fld Mtd Pos)

namespace FJProgram

variable {Var Cls Fld Mtd Pos : Type*}

/-- Subtyping relation `⪯` defined as the reflexive-transitive closure of `≺`
(`main.tex:332`). -/
def Sub (P : FJProgram Var Cls Fld Mtd Pos) (C D : Cls) : Prop :=
  Relation.ReflTransGen P.immSub C D

lemma sub_iff (P : FJProgram Var Cls Fld Mtd Pos) {C D : Cls} :
    P.Sub C D ↔ Relation.ReflTransGen P.immSub C D := by rfl

lemma sub_of_immSub (P : FJProgram Var Cls Fld Mtd Pos) {C D : Cls} (h : P.immSub C D) :
    P.Sub C D :=
  Relation.ReflTransGen.single h

lemma sub_refl (P : FJProgram Var Cls Fld Mtd Pos) (C : Cls) : P.Sub C C :=
  Relation.ReflTransGen.refl

lemma sub_trans (P : FJProgram Var Cls Fld Mtd Pos) {C D E : Cls}
    (h1 : P.Sub C D) (h2 : P.Sub D E) : P.Sub C E :=
  Relation.ReflTransGen.trans h1 h2

/-- Formal parameter list `args(C, m)` (`main.tex:798`). -/
def args (P : FJProgram Var Cls Fld Mtd Pos) (C : Cls) (m : Mtd) : List Var :=
  ((P.mtable C m).map Prod.fst).getD []

/-- Every method call in `e` targets a declared method with matching argument arity. -/
def CallArityValid (P : FJProgram Var Cls Fld Mtd Pos) :
    Expr Var Cls Fld Mtd Pos → Prop
  | .var _ => True
  | .letIn _ e₁ e₂ => P.CallArityValid e₁ ∧ P.CallArityValid e₂
  | .ifEq _ _ e₁ e₂ => P.CallArityValid e₁ ∧ P.CallArityValid e₂
  | .null => True
  | .new _ _ => True
  | .cast _ e => P.CallArityValid e
  | .call _ C m ys => m ∈ P.methods C ∧ ys.length = (P.args C m).length
  | .getField _ _ _ => True
  | .setField _ _ _ _ => True

lemma callArityValid_var (P : FJProgram Var Cls Fld Mtd Pos) (x : Var) :
    P.CallArityValid (.var x) := trivial

lemma callArityValid_null (P : FJProgram Var Cls Fld Mtd Pos) :
    P.CallArityValid .null := trivial

lemma callArityValid_new (P : FJProgram Var Cls Fld Mtd Pos) (ℓ : Pos) (C : Cls) :
    P.CallArityValid (.new ℓ C) := trivial

lemma callArityValid_getField (P : FJProgram Var Cls Fld Mtd Pos) (x : Var) (C : Cls) (f : Fld) :
    P.CallArityValid (.getField x C f) := trivial

lemma callArityValid_setField (P : FJProgram Var Cls Fld Mtd Pos)
    (x : Var) (C : Cls) (f : Fld) (y : Var) :
    P.CallArityValid (.setField x C f y) := trivial

lemma callArityValid_letIn_iff {P : FJProgram Var Cls Fld Mtd Pos} {x : Var}
    {e₁ e₂ : Expr Var Cls Fld Mtd Pos} :
    P.CallArityValid (.letIn x e₁ e₂) ↔ P.CallArityValid e₁ ∧ P.CallArityValid e₂ := by rfl

lemma callArityValid_ifEq_iff {P : FJProgram Var Cls Fld Mtd Pos} {x y : Var}
    {e₁ e₂ : Expr Var Cls Fld Mtd Pos} :
    P.CallArityValid (.ifEq x y e₁ e₂) ↔ P.CallArityValid e₁ ∧ P.CallArityValid e₂ := by rfl

lemma callArityValid_cast_iff {P : FJProgram Var Cls Fld Mtd Pos} {C : Cls}
    {e : Expr Var Cls Fld Mtd Pos} :
    P.CallArityValid (.cast C e) ↔ P.CallArityValid e := by rfl

lemma callArityValid_call_iff {P : FJProgram Var Cls Fld Mtd Pos} {x : Var} {C : Cls} {m : Mtd}
    {ys : List Var} :
    P.CallArityValid (.call x C m ys) ↔ m ∈ P.methods C ∧ ys.length = (P.args C m).length := by rfl

lemma callArityValid_letIn {P : FJProgram Var Cls Fld Mtd Pos} {x : Var}
    {e₁ e₂ : Expr Var Cls Fld Mtd Pos} (h : P.CallArityValid (.letIn x e₁ e₂)) :
    P.CallArityValid e₁ ∧ P.CallArityValid e₂ := h

lemma callArityValid_ifEq {P : FJProgram Var Cls Fld Mtd Pos} {x y : Var}
    {e₁ e₂ : Expr Var Cls Fld Mtd Pos} (h : P.CallArityValid (.ifEq x y e₁ e₂)) :
    P.CallArityValid e₁ ∧ P.CallArityValid e₂ := h

lemma callArityValid_cast {P : FJProgram Var Cls Fld Mtd Pos} {C : Cls}
    {e : Expr Var Cls Fld Mtd Pos} (h : P.CallArityValid (.cast C e)) :
    P.CallArityValid e := h

lemma callArityValid_call {P : FJProgram Var Cls Fld Mtd Pos} {x : Var} {C : Cls} {m : Mtd}
    {ys : List Var} (h : P.CallArityValid (.call x C m ys)) :
    m ∈ P.methods C ∧ ys.length = (P.args C m).length := h

/-- Structural well-formedness of an FJ program (`main.tex:323-334`). -/
structure WellFormed (P : FJProgram Var Cls Fld Mtd Pos) : Prop where
  /-- Every class is a subclass of `Object` (`C ⪯ Object`). -/
  sub_object : ∀ C, P.Sub C P.object
  /-- `NullType` is a subclass of every class (`NullType ⪯ C`). -/
  nullType_sub : ∀ C, P.Sub P.nullType C
  /-- Subclasses inherit all superclass fields. -/
  fields_mono : ∀ {C D}, P.Sub D C → P.fields C ⊆ P.fields D
  /-- Subclasses inherit all superclass methods. -/
  methods_mono : ∀ {C D}, P.Sub D C → P.methods C ⊆ P.methods D
  /-- `mtable(C, m)` is defined iff `m ∈ methods(C)`. -/
  mtable_isSome_iff : ∀ C m, (P.mtable C m).isSome ↔ m ∈ P.methods C
  /-- Overriding methods share the same formal parameter list (up to alpha-renaming). -/
  args_override : ∀ {C D m}, P.Sub D C → m ∈ P.methods C → P.args D m = P.args C m
  /-- Formal parameters of every method are distinct and exclude `this`. -/
  args_nodup : ∀ C m xs e, P.mtable C m = some (xs, e) → xs.Nodup ∧ P.thisVar ∉ xs
  /-- Every method body is closed under `{this} ∪ args(C, m)`. -/
  body_closed : ∀ C m xs e, P.mtable C m = some (xs, e) →
    e.freeVars ⊆ insert P.thisVar { x | x ∈ xs }
  /-- No method body mentions `NullType` in `new` or `cast`. -/
  body_noNullType : ∀ C m xs e, P.mtable C m = some (xs, e) → e.NoNullType P.nullType
  /-- Every call site in a method body matches the callee's method arity. -/
  body_call_arity : ∀ C m xs e, P.mtable C m = some (xs, e) → P.CallArityValid e

lemma args_eq_of_mtable {P : FJProgram Var Cls Fld Mtd Pos} {C : Cls} {m : Mtd}
    {xs : List Var} {e : Expr Var Cls Fld Mtd Pos} (h : P.mtable C m = some (xs, e)) :
    P.args C m = xs := by
  simp [args, h]

lemma args_eq_nil_of_none {P : FJProgram Var Cls Fld Mtd Pos} {C : Cls} {m : Mtd}
    (h : P.mtable C m = none) :
    P.args C m = [] := by
  simp [args, h]

end FJProgram

/-! ### Standard FJ Class Typing (`main.tex:334`) -/

/-- Standard Featherweight Java field and method class signatures (`main.tex:334`). -/
structure FJClassTypes (Cls Fld Mtd : Type*) where
  /-- Declared class type of field `f` in class `C`. -/
  fieldType : Cls → Fld → Cls
  /-- Declared parameter classes of method `m` in class `C`. -/
  paramTypes : Cls → Mtd → List Cls
  /-- Declared return class of method `m` in class `C`. -/
  retType : Cls → Mtd → Cls

/-- Standard FJ expression class typing judgment `Δ ⊢_FJ e : C` (`main.tex:334`). -/
inductive FJExprHasType {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var]
    (P : FJProgram Var Cls Fld Mtd Pos) (ft : FJClassTypes Cls Fld Mtd) :
    (Var → Cls) → Expr Var Cls Fld Mtd Pos → Cls → Prop
  /-- Variable lookup. -/
  | var {Δ x} : FJExprHasType P ft Δ (.var x) (Δ x)
  /-- Let-binding. -/
  | letIn {Δ x e₁ e₂ C₁ C₂} :
      FJExprHasType P ft Δ e₁ C₁ →
      FJExprHasType P ft (updateVar Δ x C₁) e₂ C₂ →
      FJExprHasType P ft Δ (.letIn x e₁ e₂) C₂
  /-- Conditional with common supertype `C`. -/
  | ifEq {Δ x y e₁ e₂ C₁ C₂ C} :
      FJExprHasType P ft Δ e₁ C₁ →
      FJExprHasType P ft Δ e₂ C₂ →
      P.Sub C₁ C → P.Sub C₂ C →
      FJExprHasType P ft Δ (.ifEq x y e₁ e₂) C
  /-- Null literal has class `NullType`. -/
  | null {Δ} : FJExprHasType P ft Δ .null P.nullType
  /-- Allocation `new^ℓ C` (`C ≠ NullType`). -/
  | new {Δ ℓ C} : C ≠ P.nullType → FJExprHasType P ft Δ (.new ℓ C) C
  /-- Cast `(D) e` (`D ≠ NullType`). -/
  | cast {Δ D e C} : D ≠ P.nullType → FJExprHasType P ft Δ e C →
      FJExprHasType P ft Δ (.cast D e) D
  /-- Method invocation `x^C.m(ȳ)`. -/
  | call {Δ x C m ys} :
      P.Sub (Δ x) C →
      m ∈ P.methods C →
      List.Forall₂ (fun y D ↦ P.Sub (Δ y) D) ys (ft.paramTypes C m) →
      FJExprHasType P ft Δ (.call x C m ys) (ft.retType C m)
  /-- Field read `x^C.f`. -/
  | getField {Δ x C f} :
      P.Sub (Δ x) C →
      f ∈ P.fields C →
      FJExprHasType P ft Δ (.getField x C f) (ft.fieldType C f)
  /-- Field write `x^C.f := y`. -/
  | setField {Δ x C f y} :
      P.Sub (Δ x) C →
      f ∈ P.fields C →
      P.Sub (Δ y) (ft.fieldType C f) →
      FJExprHasType P ft Δ (.setField x C f y) (ft.fieldType C f)

/-- Standard FJ class well-typedness of a program `P` with respect to signatures `ft`
(`main.tex:334`). -/
structure FJProgram.ClassWellTyped {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var]
    (P : FJProgram Var Cls Fld Mtd Pos) (ft : FJClassTypes Cls Fld Mtd) : Prop where
  /-- Inherited fields preserve their declared class type. -/
  fieldType_sub : ∀ {C D f}, P.Sub D C → f ∈ P.fields C → ft.fieldType D f = ft.fieldType C f
  /-- Overriding methods preserve parameter types. -/
  paramTypes_sub : ∀ {C D m}, P.Sub D C → m ∈ P.methods C → ft.paramTypes D m = ft.paramTypes C m
  /-- Overriding methods have covariant return types. -/
  retType_sub : ∀ {C D m}, P.Sub D C → m ∈ P.methods C → P.Sub (ft.retType D m) (ft.retType C m)
  /-- Parameter type list length matches formal parameter count. -/
  paramTypes_length : ∀ C m xs e, P.mtable C m = some (xs, e) →
    (ft.paramTypes C m).length = xs.length
  /-- Every method body is well-typed with a subtype of its declared return type. -/
  method_body_typed : ∀ C m xs e, P.mtable C m = some (xs, e) →
    ∃ C', FJExprHasType P ft
      (updateVar (bindVars (fun _ ↦ P.object) xs (ft.paramTypes C m)) P.thisVar C) e C' ∧
      P.Sub C' (ft.retType C m)

/-! ### Big-Step Operational Semantics of FJ (`main.tex:321, 769, 823`) -/

/-- Runtime values: either `null` or a heap location `loc l`. -/
inductive Val
  /-- The null reference `null`. -/
  | null : Val
  /-- A heap reference at location `l`. -/
  | loc (l : ℕ) : Val
  deriving DecidableEq

/-- A heap-allocated object recording its runtime class, allocation position `ℓ`, and field map. -/
structure Obj (Cls Fld Pos : Type*) where
  /-- Runtime class of the object. -/
  cls : Cls
  /-- Allocation label `ℓ` from `new^ℓ C`. -/
  allocPos : Pos
  /-- Current values stored in the object's fields. -/
  fieldVal : Fld → Val

/-- A heap maps locations to allocated objects. -/
abbrev Heap (Cls Fld Pos : Type*) := ℕ → Option (Obj Cls Fld Pos)

/-- A variable stack maps local variables to runtime values. -/
abbrev Stack (Var : Type*) := Var → Val

/-- Update a heap at location `l`. -/
def updateHeap {Cls Fld Pos : Type*} (H : Heap Cls Fld Pos) (l : ℕ)
    (o : Obj Cls Fld Pos) : Heap Cls Fld Pos :=
  fun l' ↦ if l' = l then some o else H l'

@[simp]
lemma updateHeap_self {Cls Fld Pos : Type*} (H : Heap Cls Fld Pos) (l : ℕ)
    (o : Obj Cls Fld Pos) :
    updateHeap H l o l = some o := by
  simp [updateHeap]

@[simp]
lemma updateHeap_ne {Cls Fld Pos : Type*} (H : Heap Cls Fld Pos) {l l' : ℕ}
    (h : l' ≠ l) (o : Obj Cls Fld Pos) :
    updateHeap H l o l' = H l' := by
  simp [updateHeap, h]

/-- Heap monotonicity: every previously allocated object stays allocated with the same runtime
class and allocation position. -/
def HeapExtends {Cls Fld Pos : Type*} (H₁ H₂ : Heap Cls Fld Pos) : Prop :=
  ∀ l o₁, H₁ l = some o₁ → ∃ o₂, H₂ l = some o₂ ∧ o₂.cls = o₁.cls ∧ o₂.allocPos = o₁.allocPos

lemma heapExtends_iff {Cls Fld Pos : Type*} {H₁ H₂ : Heap Cls Fld Pos} :
    HeapExtends H₁ H₂ ↔
      ∀ l o₁, H₁ l = some o₁ → ∃ o₂, H₂ l = some o₂ ∧ o₂.cls = o₁.cls ∧ o₂.allocPos = o₁.allocPos :=
  by rfl

lemma heapExtends_refl {Cls Fld Pos : Type*} (H : Heap Cls Fld Pos) : HeapExtends H H :=
  fun _ o h ↦ ⟨o, h, rfl, rfl⟩

lemma heapExtends_trans {Cls Fld Pos : Type*} {H₁ H₂ H₃ : Heap Cls Fld Pos}
    (h12 : HeapExtends H₁ H₂) (h23 : HeapExtends H₂ H₃) : HeapExtends H₁ H₃ := by
  intro l o₁ h₁
  obtain ⟨o₂, h₂, hc2, hp2⟩ := h12 l o₁ h₁
  obtain ⟨o₃, h₃, hc3, hp3⟩ := h23 l o₂ h₂
  exact ⟨o₃, h₃, hc3.trans hc2, hp3.trans hp2⟩

/-- Big-step operational semantics `⟨H, ρ, e⟩ ⇓ ⟨H', v⟩` for Featherweight Java with field updates
(`main.tex:321, 769, 823`). -/
inductive Eval {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var] [DecidableEq Fld]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    Heap Cls Fld Pos → Stack Var → Expr Var Cls Fld Mtd Pos →
    Heap Cls Fld Pos → Val → Prop
  /-- Variable evaluation. -/
  | var {H ρ x} : Eval P H ρ (.var x) H (ρ x)
  /-- Let-binding evaluation. -/
  | letIn {H H₁ H₂ ρ x e₁ e₂ v₁ v₂} :
      Eval P H ρ e₁ H₁ v₁ →
      Eval P H₁ (updateVar ρ x v₁) e₂ H₂ v₂ →
      Eval P H ρ (.letIn x e₁ e₂) H₂ v₂
  /-- True branch of `if x = y`. -/
  | ifEqTrue {H H' ρ x y e₁ e₂ v} :
      ρ x = ρ y →
      Eval P H ρ e₁ H' v →
      Eval P H ρ (.ifEq x y e₁ e₂) H' v
  /-- False branch of `if x = y`. -/
  | ifEqFalse {H H' ρ x y e₁ e₂ v} :
      ρ x ≠ ρ y →
      Eval P H ρ e₂ H' v →
      Eval P H ρ (.ifEq x y e₁ e₂) H' v
  /-- Null literal evaluation. -/
  | null {H ρ} : Eval P H ρ .null H .null
  /-- Fresh object allocation `new^ℓ C` initializing all fields to `null` (`main.tex:321`). -/
  | new {H ρ ℓ C l} :
      H l = none →
      Eval P H ρ (.new ℓ C) (updateHeap H l ⟨C, ℓ, fun _ ↦ .null⟩) (.loc l)
  /-- Cast of `null` succeeds. -/
  | castNull {H H' ρ D e} :
      Eval P H ρ e H' .null →
      Eval P H ρ (.cast D e) H' .null
  /-- Cast of an object reference succeeds when its runtime class is a subtype of `D`. -/
  | castLoc {H H' ρ D e l o} :
      Eval P H ρ e H' (.loc l) →
      H' l = some o →
      P.Sub o.cls D →
      Eval P H ρ (.cast D e) H' (.loc l)
  /-- Dynamic-dispatch method call `x^C.m(ȳ)`. -/
  | call {H H' ρ x C m ys l o xs body v} :
      ρ x = .loc l →
      H l = some o →
      P.mtable o.cls m = some (xs, body) →
      ys.length = xs.length →
      Eval P H (updateVar (bindVars (fun _ ↦ .null) xs (ys.map ρ)) P.thisVar (.loc l))
        body H' v →
      Eval P H ρ (.call x C m ys) H' v
  /-- Field read `x^C.f`. -/
  | getField {H ρ x C f l o} :
      ρ x = .loc l →
      H l = some o →
      Eval P H ρ (.getField x C f) H (o.fieldVal f)
  /-- Field update `x^C.f := y`. -/
  | setField {H ρ x C f y l o} :
      ρ x = .loc l →
      H l = some o →
      Eval P H ρ (.setField x C f y)
        (updateHeap H l ⟨o.cls, o.allocPos, updateVar o.fieldVal f (ρ y)⟩) (ρ y)

/-- Evaluation monotonically extends the heap while preserving classes and allocation labels. -/
theorem Eval.heapExtends {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var] [DecidableEq Fld]
    {P : FJProgram Var Cls Fld Mtd Pos} {H H' : Heap Cls Fld Pos} {ρ : Stack Var}
    {e : Expr Var Cls Fld Mtd Pos} {v : Val} (heval : Eval P H ρ e H' v) :
    HeapExtends H H' := by
  induction heval with
  | var | null | getField => exact heapExtends_refl _
  | letIn _ _ ih1 ih2 => exact heapExtends_trans ih1 ih2
  | ifEqTrue _ _ ih | ifEqFalse _ _ ih | castNull _ ih | castLoc _ _ _ ih | call _ _ _ _ _ ih =>
    exact ih
  | @new H ρ ℓ C l hnone =>
    intro l' o' h'
    have hne : l' ≠ l := by
      intro hEq
      subst hEq
      rw [hnone] at h'
      cases h'
    exact ⟨o', by simp [hne, h'], rfl, rfl⟩
  | @setField H ρ x C f y l o _ hl =>
    intro l' o' h'
    by_cases hEq : l' = l
    · subst hEq
      rw [hl] at h'
      cases h'
      exact ⟨⟨o.cls, o.allocPos, updateVar o.fieldVal f (ρ y)⟩, by simp, rfl, rfl⟩
    · exact ⟨o', by simp [hEq, h'], rfl, rfl⟩

/-! ### Standard FJ Class Soundness -/

/-- A runtime value `v` conforms to class `C` in heap `H`. -/
def ValHasClass {Var Cls Fld Mtd Pos : Type*} (P : FJProgram Var Cls Fld Mtd Pos)
    (H : Heap Cls Fld Pos) (v : Val) (C : Cls) : Prop :=
  match v with
  | .null => P.Sub P.nullType C
  | .loc l => ∃ o, H l = some o ∧ P.Sub o.cls C

lemma valHasClass_null {Var Cls Fld Mtd Pos : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {H : Heap Cls Fld Pos} {C : Cls} :
    ValHasClass P H .null C ↔ P.Sub P.nullType C := by rfl

lemma valHasClass_loc {Var Cls Fld Mtd Pos : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {H : Heap Cls Fld Pos} {l : ℕ} {C : Cls} :
    ValHasClass P H (.loc l) C ↔ ∃ o, H l = some o ∧ P.Sub o.cls C := by rfl

lemma valHasClass_mono {Var Cls Fld Mtd Pos : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {H : Heap Cls Fld Pos} {v : Val} {C D : Cls}
    (hv : ValHasClass P H v C) (hsub : P.Sub C D) : ValHasClass P H v D := by
  cases v with
  | null => exact P.sub_trans hv hsub
  | loc l =>
    rcases hv with ⟨o, hl, ho⟩
    exact ⟨o, hl, P.sub_trans ho hsub⟩

lemma valHasClass_heapExtends {Var Cls Fld Mtd Pos : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {H₁ H₂ : Heap Cls Fld Pos} {v : Val} {C : Cls}
    (hext : HeapExtends H₁ H₂) (hv : ValHasClass P H₁ v C) : ValHasClass P H₂ v C := by
  cases v with
  | null => exact hv
  | loc l =>
    rcases hv with ⟨o₁, h₁, ho₁⟩
    obtain ⟨o₂, h₂, hc2, _⟩ := hext l o₁ h₁
    exact ⟨o₂, h₂, hc2.symm ▸ ho₁⟩

/-- Heap class well-typedness: every allocated object's fields hold values of their declared
class types. -/
def HeapClassWellTyped {Var Cls Fld Mtd Pos : Type*} (P : FJProgram Var Cls Fld Mtd Pos)
    (ft : FJClassTypes Cls Fld Mtd) (H : Heap Cls Fld Pos) : Prop :=
  ∀ l o, H l = some o → ∀ f ∈ P.fields o.cls, ValHasClass P H (o.fieldVal f) (ft.fieldType o.cls f)

lemma heapClassWellTyped_iff {Var Cls Fld Mtd Pos : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {ft : FJClassTypes Cls Fld Mtd} {H : Heap Cls Fld Pos} :
    HeapClassWellTyped P ft H ↔
      ∀ l o, H l = some o → ∀ f ∈ P.fields o.cls,
        ValHasClass P H (o.fieldVal f) (ft.fieldType o.cls f) := by rfl

/-- Stack class well-typedness on a set of variables `S`. -/
def StackClassWellTyped {Var Cls Fld Mtd Pos : Type*} (P : FJProgram Var Cls Fld Mtd Pos)
    (H : Heap Cls Fld Pos) (Δ : Var → Cls) (ρ : Stack Var) (S : Set Var) : Prop :=
  ∀ x ∈ S, ValHasClass P H (ρ x) (Δ x)

lemma stackClassWellTyped_iff {Var Cls Fld Mtd Pos : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {H : Heap Cls Fld Pos} {Δ : Var → Cls} {ρ : Stack Var} {S : Set Var} :
    StackClassWellTyped P H Δ ρ S ↔ ∀ x ∈ S, ValHasClass P H (ρ x) (Δ x) := by rfl

/-- Standard FJ class type soundness (`main.tex:334`): evaluating a class-well-typed expression
preserves heap class well-typedness and produces a value conforming to its static class type. -/
theorem fj_class_soundness {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var] [DecidableEq Fld]
    {P : FJProgram Var Cls Fld Mtd Pos} {ft : FJClassTypes Cls Fld Mtd}
    (hP : P.WellFormed) (hCT : P.ClassWellTyped ft)
    {H H' : Heap Cls Fld Pos} {ρ : Stack Var} {e : Expr Var Cls Fld Mtd Pos} {v : Val}
    (heval : Eval P H ρ e H' v) :
    ∀ {Δ : Var → Cls} {C : Cls},
      FJExprHasType P ft Δ e C →
      HeapClassWellTyped P ft H →
      StackClassWellTyped P H Δ ρ e.freeVars →
      HeapClassWellTyped P ft H' ∧ ValHasClass P H' v C := by
  induction heval with
  | @var H ρ x =>
    intro Δ C hty hH hρ
    cases hty
    exact ⟨hH, hρ x rfl⟩
  | @letIn H H₁ H₂ ρ x e₁ e₂ v₁ v₂ he1 he2 ih1 ih2 =>
    intro Δ C hty hH hρ
    cases hty with
    | @letIn _ _ _ _ C₁ _ hty1 hty2 =>
      have hρ1 : StackClassWellTyped P H Δ ρ e₁.freeVars :=
        fun z hz ↦ hρ z (Or.inl hz)
      obtain ⟨hH1, hv1⟩ := ih1 hty1 hH hρ1
      have hρ2 : StackClassWellTyped P H₁ (updateVar Δ x C₁) (updateVar ρ x v₁) e₂.freeVars := by
        intro z hz
        by_cases hzx : z = x
        · subst hzx
          simpa using hv1
        · simp only [updateVar_ne _ hzx]
          exact valHasClass_heapExtends he1.heapExtends (hρ z (Or.inr ⟨hz, hzx⟩))
      exact ih2 hty2 hH1 hρ2
  | @ifEqTrue H H' ρ x y e₁ e₂ v _ he1 ih =>
    intro Δ C hty hH hρ
    cases hty with
    | ifEq hty1 _ hsub1 _ =>
      have hρ1 : StackClassWellTyped P H Δ ρ e₁.freeVars :=
        fun z hz ↦ hρ z (Or.inl (Or.inr hz))
      obtain ⟨hH', hv⟩ := ih hty1 hH hρ1
      exact ⟨hH', valHasClass_mono hv hsub1⟩
  | @ifEqFalse H H' ρ x y e₁ e₂ v _ he2 ih =>
    intro Δ C hty hH hρ
    cases hty with
    | ifEq _ hty2 _ hsub2 =>
      have hρ2 : StackClassWellTyped P H Δ ρ e₂.freeVars :=
        fun z hz ↦ hρ z (Or.inr hz)
      obtain ⟨hH', hv⟩ := ih hty2 hH hρ2
      exact ⟨hH', valHasClass_mono hv hsub2⟩
  | null =>
    intro Δ C hty hH _
    cases hty
    exact ⟨hH, P.sub_refl _⟩
  | @new H ρ ℓ C l hnone =>
    intro Δ C' hty hH _
    cases hty
    have hext : HeapExtends H (updateHeap H l ⟨C, ℓ, fun _ ↦ .null⟩) :=
      (Eval.new hnone (P := P) (ρ := ρ) (ℓ := ℓ) (C := C)).heapExtends
    refine ⟨?_, ⟨⟨C, ℓ, fun _ ↦ .null⟩, by simp, P.sub_refl _⟩⟩
    intro l' o' h' f hf
    by_cases hEq : l' = l
    · subst hEq
      simp only [updateHeap_self, Option.some.injEq] at h'
      subst h'
      exact hP.nullType_sub _
    · simp only [updateHeap_ne _ hEq] at h'
      exact valHasClass_heapExtends hext (hH l' o' h' f hf)
  | @castNull H H' ρ D e he ih =>
    intro Δ C hty hH hρ
    cases hty with
    | cast _ htye =>
      obtain ⟨hH', _⟩ := ih htye hH hρ
      exact ⟨hH', hP.nullType_sub D⟩
  | @castLoc H H' ρ D e l o he hl hsub ih =>
    intro Δ C hty hH hρ
    cases hty with
    | cast _ htye =>
      obtain ⟨hH', _⟩ := ih htye hH hρ
      exact ⟨hH', ⟨o, hl, hsub⟩⟩
  | @call H H' ρ x C m ys l o xs body v hρx hl hmt hlen hbody ih =>
    intro Δ C' hty hH hρ
    cases hty with
    | call hxsub hm hys =>
      have hox : ValHasClass P H (.loc l) (Δ x) := hρx ▸ hρ x (Or.inl rfl)
      rcases hox with ⟨o', hl', ho'sub⟩
      rw [hl] at hl'
      cases hl'
      have hocls : P.Sub o.cls C := P.sub_trans ho'sub hxsub
      obtain ⟨Cbody, htyBody, hretSub⟩ := hCT.method_body_typed o.cls m xs body hmt
      have hnodup := hP.args_nodup o.cls m xs body hmt
      have hptlen := hCT.paramTypes_length o.cls m xs body hmt
      have hptEq : ft.paramTypes o.cls m = ft.paramTypes C m := hCT.paramTypes_sub hocls hm
      have hρbody : StackClassWellTyped P H
          (updateVar (bindVars (fun _ ↦ P.object) xs (ft.paramTypes o.cls m)) P.thisVar o.cls)
          (updateVar (bindVars (fun _ ↦ .null) xs (ys.map ρ)) P.thisVar (.loc l))
          body.freeVars := by
        intro z hz
        have hzmem := hP.body_closed o.cls m xs body hmt hz
        rcases hzmem with rfl | hzx
        · simp only [updateVar_self]
          exact ⟨o, hl, P.sub_refl _⟩
        · have hne : z ≠ P.thisVar := fun hEq ↦ hnodup.2 (hEq ▸ hzx)
          simp only [updateVar_ne _ hne]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzx
          rw [bindVars_getElem _ xs (ys.map ρ) hnodup.1 (by simp [hlen]) i hi,
            bindVars_getElem _ xs (ft.paramTypes o.cls m) hnodup.1 hptlen i hi,
            List.getElem_map]
          have hysi : P.Sub (Δ ys[i]) ((ft.paramTypes C m)[i]'(by rw [← hptEq]; omega)) := by
            have := List.forall₂_iff_get.mp hys
            exact this.2 i (by omega) (by rw [← hptEq]; omega)
          have hysmem : ys[i] ∈ (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).freeVars :=
            Or.inr (List.getElem_mem _)
          have hval := hρ ys[i] hysmem
          have hsub' : P.Sub (Δ ys[i]) ((ft.paramTypes o.cls m)[i]'(by omega)) := by
            simpa [hptEq] using hysi
          exact valHasClass_mono hval hsub'
      obtain ⟨hH', hvbody⟩ := ih htyBody hH hρbody
      exact ⟨hH', valHasClass_mono hvbody (P.sub_trans hretSub (hCT.retType_sub hocls hm))⟩
  | @getField H ρ x C f l o hρx hl =>
    intro Δ C' hty hH hρ
    cases hty with
    | getField hxsub hf =>
      have hox : ValHasClass P H (.loc l) (Δ x) := hρx ▸ hρ x rfl
      rcases hox with ⟨o', hl', ho'sub⟩
      rw [hl] at hl'
      cases hl'
      have hocls : P.Sub o.cls C := P.sub_trans ho'sub hxsub
      have hfo : f ∈ P.fields o.cls := hP.fields_mono hocls hf
      have hval := hH l o hl f hfo
      rw [hCT.fieldType_sub hocls hf] at hval
      exact ⟨hH, hval⟩
  | @setField H ρ x C f y l o hρx hl =>
    intro Δ C' hty hH hρ
    cases hty with
    | setField hxsub hf hysub =>
      have hox : ValHasClass P H (.loc l) (Δ x) := hρx ▸ hρ x (Or.inl rfl)
      rcases hox with ⟨o', hl', ho'sub⟩
      rw [hl] at hl'
      cases hl'
      have hocls : P.Sub o.cls C := P.sub_trans ho'sub hxsub
      have hyval : ValHasClass P H (ρ y) (ft.fieldType C f) :=
        valHasClass_mono (hρ y (Or.inr rfl)) hysub
      have hext : HeapExtends H
          (updateHeap H l ⟨o.cls, o.allocPos, updateVar o.fieldVal f (ρ y)⟩) :=
        (Eval.setField hρx hl (P := P) (C := C) (f := f) (y := y)).heapExtends
      refine ⟨?_, valHasClass_heapExtends hext hyval⟩
      intro l' o' h' f' hf'
      by_cases hEq : l' = l
      · subst hEq
        simp only [updateHeap_self, Option.some.injEq] at h'
        subst h'
        by_cases hff : f' = f
        · subst hff
          simp only [updateVar_self]
          rw [hCT.fieldType_sub hocls hf]
          exact valHasClass_heapExtends hext hyval
        · simp only [updateVar_ne _ hff]
          exact valHasClass_heapExtends hext (hH l' o hl f' hf')
      · simp only [updateHeap_ne _ hEq] at h'
        exact valHasClass_heapExtends hext (hH l' o' h' f' hf')

end Papers.arxiv_2209_02147

end
