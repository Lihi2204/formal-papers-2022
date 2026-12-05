module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keehang Kwon, Daeseong Kang, "Removing
   Qualified Names in Modular Languages", arXiv:2210.03413, https://arxiv.org/abs/2210.03413.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.Context
public import Cslib.Foundations.Syntax.HasSubstitution

/-!
# Syntax of the Modular Functional Language (DI / MI / MQ)

This module formalizes the abstract syntax, one-hole declaration contexts, substitution,
and parameter matching for the modular functional language introduced in Section 4 of
Kwon and Kang, *"Removing Qualified Names in Modular Languages"* (`arXiv:2210.03413`,
`main.tex`, Section `s:logic`, lines 486–498).

## Main definitions

- `Term`: terms `t ::= c | x` appearing in function heads and module queries.
- `Val`: evaluation values `K ::= c | ⊤` produced by the operational semantics.
- `Expr` and `Decl`: mutually inductive expressions
  `E ::= c | x | h(E₁,…,Eₙ) | D → E | ⊤` and declarations
  `D ::= /m | f(t₁,…,tₙ) = E | (f(t₁,…,tₙ) = v)^{/m} | D ∧ D`.
- `DeclCtx`: one-hole declaration contexts `D₁ ∧ [·] ∧ D₂` equipped with `Cslib.HasContext`.
- `ModEnv`: module environments mapping module names `/m` to their declarations.
- `substExprMap`, `substDeclMap`, `substExprVal`: shadowing-respecting substitution,
  with `Cslib.HasSubstitution` instances for single-variable constant substitution.
- `MatchesParams`: matching function-definition parameter lists `t₁,…,tₙ` against constant
  arguments `c₁,…,cₙ`.
-/

public section

namespace Papers.arxiv_2210_03413

universe u v w z

/-- Terms `t ::= c | x` occurring as arguments in function definitions and module queries
(`main.tex`, Section 4, line 496). -/
inductive Term (C : Type u) (V : Type v) where
  /-- A constant `c`. -/
  | const (c : C)
  /-- A variable `x`. -/
  | var (x : V)
  deriving DecidableEq, Repr

/-- Evaluation values `K ::= c | ⊤` produced by the semantics of Definition 1
(`main.tex`, Section 4, Rules (5)–(6), lines 567–570). -/
inductive Val (C : Type u) where
  /-- A constant value `c`. -/
  | const (c : C)
  /-- The trivial success value `⊤`. -/
  | top
  deriving DecidableEq, Repr

mutual
  /-- Expressions `E ::= c | x | h(E₁,…,Eₙ) | D → E | ⊤` (`main.tex`, Section 4, line 488). -/
  inductive Expr (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) where
    /-- A constant `c`. -/
    | const (c : C)
    /-- A variable `x`. -/
    | var (x : V)
    /-- A function application `h(E₁,…,Eₙ)`. -/
    | app (h : F) (args : List (Expr C V F Mod))
    /-- A declaration-implication (DI) expression `D → E`. -/
    | imp (d : Decl C V F Mod) (body : Expr C V F Mod)
    /-- The trivial success expression `⊤`. -/
    | top

  /-- Declarations `D ::= /m | f(t₁,…,tₙ) = E | (f(t₁,…,tₙ) = v)^{/m} | D ∧ D`
  (`main.tex`, Section 4, lines 490–492). -/
  inductive Decl (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) where
    /-- A module-import (MI) declaration `/m`. -/
    | modImport (m : Mod)
    /-- A function definition `f(t₁,…,tₙ) = E`. -/
    | funcDef (f : F) (params : List (Term C V)) (body : Expr C V F Mod)
    /-- A module-query (MQ) declaration `(f(t₁,…,tₙ) = v)^{/m}`. -/
    | modQuery (f : F) (args : List (Term C V)) (resVar : V) (m : Mod)
    /-- A conjunction `D₁ ∧ D₂` of declarations. -/
    | conj (left right : Decl C V F Mod)
end

/-- One-hole declaration context representing `D₁ ∧ [·] ∧ D₂` (including empty `D₁` or `D₂`)
used in Rules (10)–(11) of Definition 1 (`main.tex`, lines 587–595). -/
inductive DeclCtx (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) where
  /-- The empty context `[·]`. -/
  | hole
  /-- A hole inside the left conjunct `C[·] ∧ D₂`. -/
  | conjLeft (ctx : DeclCtx C V F Mod) (right : Decl C V F Mod)
  /-- A hole inside the right conjunct `D₁ ∧ C[·]`. -/
  | conjRight (left : Decl C V F Mod) (ctx : DeclCtx C V F Mod)

/-- A module environment mapping each module name `/m` to its declarations `D₃` when defined. -/
abbrev ModEnv (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) :=
  Mod → Option (Decl C V F Mod)

/-- A partial substitution mapping variables to constants. -/
abbrev SubstMap (C : Type u) (V : Type v) := V → Option C

namespace SubstMap

variable {C : Type u} {V : Type v}

/-- Empty substitution mapping every variable to `none`. -/
def empty : SubstMap C V := fun _ ↦ none

/-- Singleton substitution `[c / x]`. -/
def single [DecidableEq V] (x : V) (c : C) : SubstMap C V :=
  fun y ↦ if y = x then some c else none

/-- Build a partial substitution from parallel lists of variables and constants. -/
def ofLists [DecidableEq V] : List V → List C → SubstMap C V
  | [], _ => empty
  | _, [] => empty
  | x :: xs, c :: cs => fun y ↦ if y = x then some c else ofLists xs cs y

/-- Remove a list of shadowed variables from a substitution map. -/
def removeVars [DecidableEq V] (xs : List V) (σ : SubstMap C V) : SubstMap C V :=
  fun y ↦ if y ∈ xs then none else σ y

@[simp]
theorem empty_apply (x : V) : (SubstMap.empty : SubstMap C V) x = none := by
  rfl

@[simp]
theorem single_self [DecidableEq V] (x : V) (c : C) :
    SubstMap.single x c x = some c := by
  simp [single]

@[simp]
theorem single_ne [DecidableEq V] {x y : V} (h : y ≠ x) (c : C) :
    SubstMap.single x c y = none := by
  simp [single, h]

@[simp]
theorem ofLists_nil_left [DecidableEq V] (cs : List C) :
    SubstMap.ofLists ([] : List V) cs = SubstMap.empty := by
  rfl

@[simp]
theorem ofLists_nil_right [DecidableEq V] (xs : List V) :
    SubstMap.ofLists xs ([] : List C) = SubstMap.empty := by
  cases xs <;> rfl

@[simp]
theorem ofLists_cons [DecidableEq V] (x : V) (xs : List V) (c : C) (cs : List C) (y : V) :
    SubstMap.ofLists (x :: xs) (c :: cs) y =
      if y = x then some c else SubstMap.ofLists xs cs y := by
  rfl

@[simp]
theorem removeVars_nil [DecidableEq V] (σ : SubstMap C V) :
    SubstMap.removeVars [] σ = σ := by
  funext y
  simp [removeVars]

@[simp]
theorem removeVars_empty [DecidableEq V] (xs : List V) :
    SubstMap.removeVars xs (SubstMap.empty : SubstMap C V) = SubstMap.empty := by
  funext y
  simp [removeVars, empty]

theorem removeVars_apply [DecidableEq V] (xs : List V) (σ : SubstMap C V) (y : V) :
    SubstMap.removeVars xs σ y = if y ∈ xs then none else σ y := by
  rfl

end SubstMap

namespace Term

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Embed a term `t` as an expression. -/
def toExpr : Term C V → Expr C V F Mod
  | .const c => .const c
  | .var x => .var x

@[simp]
theorem toExpr_const (c : C) :
    (Term.const c : Term C V).toExpr (F := F) (Mod := Mod) = .const c := by
  rfl

@[simp]
theorem toExpr_var (x : V) :
    (Term.var x : Term C V).toExpr (F := F) (Mod := Mod) = .var x := by
  rfl

/-- Convert a list of constants to constant terms. -/
def ofConsts (cs : List C) : List (Term C V) :=
  cs.map Term.const

@[simp]
theorem ofConsts_nil : (Term.ofConsts ([] : List C) : List (Term C V)) = [] := by
  rfl

@[simp]
theorem ofConsts_cons (c : C) (cs : List C) :
    (Term.ofConsts (c :: cs) : List (Term C V)) = .const c :: Term.ofConsts cs := by
  rfl

@[simp]
theorem length_ofConsts (cs : List C) : (Term.ofConsts (V := V) cs).length = cs.length := by
  simp [ofConsts]

@[simp]
theorem map_toExpr_ofConsts (cs : List C) :
    (Term.ofConsts (V := V) cs).map (Term.toExpr (F := F) (Mod := Mod)) = cs.map Expr.const := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [ofConsts_cons, List.map_cons, toExpr_const, ih]

theorem ofConsts_injective : Function.Injective (Term.ofConsts (C := C) (V := V)) := by
  intro cs₁ cs₂ h
  induction cs₁ generalizing cs₂ with
  | nil =>
    cases cs₂ with
    | nil => rfl
    | cons _ _ => simp [ofConsts] at h
  | cons c₁ cs₁ ih =>
    cases cs₂ with
    | nil => simp [ofConsts] at h
    | cons c₂ cs₂ =>
      simp only [ofConsts_cons, List.cons.injEq, Term.const.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

/-- List of variable names occurring in a list of terms. -/
def vars : List (Term C V) → List V
  | [] => []
  | .const _ :: ts => vars ts
  | .var x :: ts => x :: vars ts

@[simp]
theorem vars_nil : Term.vars ([] : List (Term C V)) = [] := by
  rfl

@[simp]
theorem vars_cons_const (c : C) (ts : List (Term C V)) :
    Term.vars (.const c :: ts) = Term.vars ts := by
  rfl

@[simp]
theorem vars_cons_var (x : V) (ts : List (Term C V)) :
    Term.vars (.var x :: ts) = x :: Term.vars ts := by
  rfl

@[simp]
theorem vars_ofConsts (cs : List C) : Term.vars (Term.ofConsts (V := V) cs) = [] := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp only [ofConsts_cons, vars_cons_const, ih]

@[simp]
theorem vars_map_var (xs : List V) : Term.vars (xs.map (Term.var (C := C))) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem mem_vars_iff {x : V} {ts : List (Term C V)} :
    x ∈ Term.vars ts ↔ Term.var x ∈ ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | const c => simp [ih]
    | var y => simp [ih]

/-- Apply a partial constant substitution `σ` to a term. -/
def substMap (σ : SubstMap C V) : Term C V → Term C V
  | .const c => .const c
  | .var x => match σ x with
    | some c => .const c
    | none => .var x

@[simp]
theorem substMap_const (σ : SubstMap C V) (c : C) :
    Term.substMap σ (.const c) = .const c := by
  rfl

@[simp]
theorem substMap_var (σ : SubstMap C V) (x : V) :
    Term.substMap σ (.var x) = match σ x with | some c => .const c | none => .var x := by
  rfl

@[simp]
theorem substMap_empty (t : Term C V) :
    Term.substMap SubstMap.empty t = t := by
  cases t <;> rfl

/-- Single-variable constant substitution on a term. -/
def substConst [DecidableEq V] (t : Term C V) (x : V) (c : C) : Term C V :=
  Term.substMap (SubstMap.single x c) t

instance [DecidableEq V] : Cslib.HasSubstitution (Term C V) V C where
  subst := Term.substConst

@[simp]
theorem subst_const [DecidableEq V] (c c' : C) (x : V) :
    (Term.const c : Term C V)[x := c'] = .const c := by
  rfl

@[simp]
theorem subst_var_self [DecidableEq V] (x : V) (c : C) :
    (Term.var x : Term C V)[x := c] = .const c := by
  change Term.substConst (.var x) x c = .const c
  simp [Term.substConst]

@[simp]
theorem subst_var_ne [DecidableEq V] {x y : V} (h : y ≠ x) (c : C) :
    (Term.var y : Term C V)[x := c] = .var y := by
  change Term.substConst (.var y) x c = .var y
  simp [Term.substConst, h]

end Term

namespace Val

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Embed an evaluation value `K` as an expression. -/
def toExpr : Val C → Expr C V F Mod
  | .const c => .const c
  | .top => .top

@[simp]
theorem toExpr_const (c : C) :
    (Val.const c).toExpr (V := V) (F := F) (Mod := Mod) = .const c := by
  rfl

@[simp]
theorem toExpr_top :
    (Val.top : Val C).toExpr (V := V) (F := F) (Mod := Mod) = .top := by
  rfl

theorem toExpr_injective :
    Function.Injective (Val.toExpr (C := C) (V := V) (F := F) (Mod := Mod)) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂ <;> cases h <;> rfl

end Val

namespace Decl

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Extract the list of function definitions `(f, params, body)` appearing as leaves of `D`.
Unexpanded MI and MQ declarations contribute no definitions until expanded by Rules (10)–(11). -/
def defs : Decl C V F Mod → List (F × List (Term C V) × Expr C V F Mod)
  | .modImport _ => []
  | .funcDef f params body => [(f, params, body)]
  | .modQuery _ _ _ _ => []
  | .conj d₁ d₂ => d₁.defs ++ d₂.defs

@[simp]
theorem defs_modImport (m : Mod) :
    (Decl.modImport (C := C) (V := V) (F := F) m).defs = [] := by
  rfl

@[simp]
theorem defs_funcDef (f : F) (params : List (Term C V)) (body : Expr C V F Mod) :
    (Decl.funcDef f params body).defs = [(f, params, body)] := by
  rfl

@[simp]
theorem defs_modQuery (f : F) (args : List (Term C V)) (v : V) (m : Mod) :
    (Decl.modQuery f args v m).defs = [] := by
  rfl

@[simp]
theorem defs_conj (d₁ d₂ : Decl C V F Mod) :
    (Decl.conj d₁ d₂).defs = d₁.defs ++ d₂.defs := by
  rfl

/-- Number of function definitions contained in a declaration (local program footprint). -/
def defCount (d : Decl C V F Mod) : ℕ :=
  d.defs.length

@[simp]
theorem defCount_modImport (m : Mod) :
    (Decl.modImport (C := C) (V := V) (F := F) m).defCount = 0 := by
  rfl

@[simp]
theorem defCount_funcDef (f : F) (params : List (Term C V)) (body : Expr C V F Mod) :
    (Decl.funcDef f params body).defCount = 1 := by
  rfl

@[simp]
theorem defCount_modQuery (f : F) (args : List (Term C V)) (v : V) (m : Mod) :
    (Decl.modQuery f args v m).defCount = 0 := by
  rfl

@[simp]
theorem defCount_conj (d₁ d₂ : Decl C V F Mod) :
    (Decl.conj d₁ d₂).defCount = d₁.defCount + d₂.defCount := by
  simp [defCount]

/-- Variables bound by module-query declarations `(f(t₁,…,tₙ) = v)^{/m}` inside `D`. -/
def queryBinders : Decl C V F Mod → List V
  | .modImport _ => []
  | .funcDef _ _ _ => []
  | .modQuery _ _ v _ => [v]
  | .conj d₁ d₂ => d₁.queryBinders ++ d₂.queryBinders

@[simp]
theorem queryBinders_modImport (m : Mod) :
    (Decl.modImport (C := C) (V := V) (F := F) m).queryBinders = [] := by
  rfl

@[simp]
theorem queryBinders_funcDef (f : F) (params : List (Term C V)) (body : Expr C V F Mod) :
    (Decl.funcDef f params body).queryBinders = [] := by
  rfl

@[simp]
theorem queryBinders_modQuery (f : F) (args : List (Term C V)) (v : V) (m : Mod) :
    (Decl.modQuery f args v m).queryBinders = [v] := by
  rfl

@[simp]
theorem queryBinders_conj (d₁ d₂ : Decl C V F Mod) :
    (Decl.conj d₁ d₂).queryBinders = d₁.queryBinders ++ d₂.queryBinders := by
  rfl

/-- A declaration is pure when it contains only function definitions and conjunctions
(no unexpanded MI `/m` or MQ `(f(t₁,…,tₙ) = v)^{/m}` declarations). -/
inductive IsPure : Decl C V F Mod → Prop where
  | funcDef (f : F) (params : List (Term C V)) (body : Expr C V F Mod) :
      IsPure (.funcDef f params body)
  | conj {d₁ d₂ : Decl C V F Mod} : IsPure d₁ → IsPure d₂ → IsPure (.conj d₁ d₂)

theorem isPure_queryBinders_eq_nil {d : Decl C V F Mod} (h : d.IsPure) :
    d.queryBinders = [] := by
  induction h with
  | funcDef _ _ _ => rfl
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Function names defined by a declaration. -/
def definedFuns (d : Decl C V F Mod) : List F :=
  d.defs.map Prod.fst

@[simp]
theorem definedFuns_conj (d₁ d₂ : Decl C V F Mod) :
    (Decl.conj d₁ d₂).definedFuns = d₁.definedFuns ++ d₂.definedFuns := by
  simp [definedFuns]

theorem mem_definedFuns_iff {d : Decl C V F Mod} {f : F} :
    f ∈ d.definedFuns ↔ ∃ ts body, (f, ts, body) ∈ d.defs := by
  simp [definedFuns]

end Decl

namespace DeclCtx

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Plug a declaration `d` into the hole of a declaration context `ctx`. -/
def fill : DeclCtx C V F Mod → Decl C V F Mod → Decl C V F Mod
  | .hole, d => d
  | .conjLeft ctx right, d => .conj (ctx.fill d) right
  | .conjRight left ctx, d => .conj left (ctx.fill d)

instance : Cslib.HasContext (Decl C V F Mod) where
  Context := DeclCtx C V F Mod
  fill := DeclCtx.fill

@[simp]
theorem fill_hole (d : Decl C V F Mod) :
    (DeclCtx.hole : DeclCtx C V F Mod).fill d = d := by
  rfl

@[simp]
theorem fill_conjLeft (ctx : DeclCtx C V F Mod) (right d : Decl C V F Mod) :
    (DeclCtx.conjLeft ctx right).fill d = .conj (ctx.fill d) right := by
  rfl

@[simp]
theorem fill_conjRight (left : Decl C V F Mod) (ctx : DeclCtx C V F Mod) (d : Decl C V F Mod) :
    (DeclCtx.conjRight left ctx).fill d = .conj left (ctx.fill d) := by
  rfl

/-- The canonical middle context `(D₁ ∧ [·]) ∧ D₂` matching `D₁ ∧ · ∧ D₂` in Rules (10)–(11). -/
def mid (d₁ d₂ : Decl C V F Mod) : DeclCtx C V F Mod :=
  .conjLeft (.conjRight d₁ .hole) d₂

@[simp]
theorem fill_mid (d₁ d₂ d : Decl C V F Mod) :
    (DeclCtx.mid d₁ d₂).fill d = .conj (.conj d₁ d) d₂ := by
  rfl

/-- Compose two declaration contexts: `(ctx₁.comp ctx₂).fill d = ctx₁.fill (ctx₂.fill d)`. -/
def comp : DeclCtx C V F Mod → DeclCtx C V F Mod → DeclCtx C V F Mod
  | .hole, ctx₂ => ctx₂
  | .conjLeft ctx₁ right, ctx₂ => .conjLeft (ctx₁.comp ctx₂) right
  | .conjRight left ctx₁, ctx₂ => .conjRight left (ctx₁.comp ctx₂)

@[simp]
theorem fill_comp (ctx₁ ctx₂ : DeclCtx C V F Mod) (d : Decl C V F Mod) :
    (ctx₁.comp ctx₂).fill d = ctx₁.fill (ctx₂.fill d) := by
  induction ctx₁ with
  | hole => rfl
  | conjLeft ctx₁ right ih => simp [comp, ih]
  | conjRight left ctx₁ ih => simp [comp, ih]

/-- Number of function definitions outside the hole of a declaration context. -/
def ambientDefCount : DeclCtx C V F Mod → ℕ
  | .hole => 0
  | .conjLeft ctx right => ctx.ambientDefCount + right.defCount
  | .conjRight left ctx => left.defCount + ctx.ambientDefCount

@[simp]
theorem ambientDefCount_hole :
    (DeclCtx.hole : DeclCtx C V F Mod).ambientDefCount = 0 := by
  rfl

theorem defCount_fill (ctx : DeclCtx C V F Mod) (d : Decl C V F Mod) :
    (ctx.fill d).defCount = ctx.ambientDefCount + d.defCount := by
  induction ctx with
  | hole => simp
  | conjLeft ctx right ih =>
    simp only [fill_conjLeft, Decl.defCount_conj, ambientDefCount, ih]
    omega
  | conjRight left ctx ih =>
    simp only [fill_conjRight, Decl.defCount_conj, ambientDefCount, ih]
    omega

end DeclCtx

section Substitution

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

mutual
  /-- Apply a partial constant substitution `σ` to an expression, respecting variable shadowing
  by function-definition parameters and module-query result binders. -/
  def substExprMap (σ : SubstMap C V) : Expr C V F Mod → Expr C V F Mod
    | .const c => .const c
    | .var x => match σ x with
      | some c => .const c
      | none => .var x
    | .app h args => .app h (substExprListMap σ args)
    | .imp d body =>
      .imp (substDeclMap σ d) (substExprMap (SubstMap.removeVars d.queryBinders σ) body)
    | .top => .top

  /-- Apply a partial constant substitution `σ` to a list of expressions. -/
  def substExprListMap (σ : SubstMap C V) : List (Expr C V F Mod) → List (Expr C V F Mod)
    | [] => []
    | e :: es => substExprMap σ e :: substExprListMap σ es

  /-- Apply a partial constant substitution `σ` to a declaration, respecting variable shadowing
  by formal parameters `params` in `funcDef`. -/
  def substDeclMap (σ : SubstMap C V) : Decl C V F Mod → Decl C V F Mod
    | .modImport m => .modImport m
    | .funcDef f params body =>
      .funcDef f params (substExprMap (SubstMap.removeVars (Term.vars params) σ) body)
    | .modQuery f args v m => .modQuery f (args.map (Term.substMap σ)) v m
    | .conj d₁ d₂ => .conj (substDeclMap σ d₁) (substDeclMap σ d₂)
end

@[simp]
theorem substExprMap_const (σ : SubstMap C V) (c : C) :
    substExprMap (F := F) (Mod := Mod) σ (.const c) = .const c := by
  rfl

@[simp]
theorem substExprMap_var (σ : SubstMap C V) (x : V) :
    substExprMap (F := F) (Mod := Mod) σ (.var x) =
      match σ x with | some c => .const c | none => .var x := by
  rfl

@[simp]
theorem substExprMap_top (σ : SubstMap C V) :
    substExprMap (F := F) (Mod := Mod) σ .top = .top := by
  rfl

theorem substExprListMap_eq_map (σ : SubstMap C V) (es : List (Expr C V F Mod)) :
    substExprListMap σ es = es.map (substExprMap σ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [substExprListMap, ih]

@[simp]
theorem substExprMap_app (σ : SubstMap C V) (h : F) (args : List (Expr C V F Mod)) :
    substExprMap σ (.app h args) = .app h (args.map (substExprMap σ)) := by
  simp [substExprMap, substExprListMap_eq_map]

@[simp]
theorem substExprMap_imp (σ : SubstMap C V) (d : Decl C V F Mod) (body : Expr C V F Mod) :
    substExprMap σ (.imp d body) =
      .imp (substDeclMap σ d) (substExprMap (SubstMap.removeVars d.queryBinders σ) body) := by
  rfl

@[simp]
theorem substDeclMap_modImport (σ : SubstMap C V) (m : Mod) :
    substDeclMap (F := F) σ (.modImport m) = .modImport m := by
  rfl

@[simp]
theorem substDeclMap_funcDef (σ : SubstMap C V) (f : F) (params : List (Term C V))
    (body : Expr C V F Mod) :
    substDeclMap σ (.funcDef f params body) =
      .funcDef f params (substExprMap (SubstMap.removeVars (Term.vars params) σ) body) := by
  rfl

@[simp]
theorem substDeclMap_modQuery (σ : SubstMap C V) (f : F) (args : List (Term C V))
    (v : V) (m : Mod) :
    substDeclMap σ (.modQuery f args v m) =
      .modQuery f (args.map (Term.substMap σ)) v m := by
  rfl

@[simp]
theorem substDeclMap_conj (σ : SubstMap C V) (d₁ d₂ : Decl C V F Mod) :
    substDeclMap σ (.conj d₁ d₂) = .conj (substDeclMap σ d₁) (substDeclMap σ d₂) := by
  rfl

@[simp]
theorem substExprMap_valToExpr (σ : SubstMap C V) (w : Val C) :
    substExprMap (F := F) (Mod := Mod) σ w.toExpr = w.toExpr := by
  cases w <;> rfl

mutual
  private theorem substExprMap_empty_aux :
      ∀ e : Expr C V F Mod, substExprMap SubstMap.empty e = e
    | .const _ => rfl
    | .var _ => rfl
    | .app h args => congrArg (Expr.app h) (substExprListMap_empty_aux args)
    | .imp d body => by
      simp only [substExprMap_imp, SubstMap.removeVars_empty,
        substDeclMap_empty_aux d, substExprMap_empty_aux body]
    | .top => rfl

  private theorem substExprListMap_empty_aux :
      ∀ es : List (Expr C V F Mod), substExprListMap SubstMap.empty es = es
    | [] => rfl
    | e :: es => congrArg₂ List.cons (substExprMap_empty_aux e) (substExprListMap_empty_aux es)

  private theorem substDeclMap_empty_aux :
      ∀ d : Decl C V F Mod, substDeclMap SubstMap.empty d = d
    | .modImport _ => rfl
    | .funcDef f params body => by
      simp only [substDeclMap_funcDef, SubstMap.removeVars_empty, substExprMap_empty_aux body]
    | .modQuery f args v m => by
      have hmap : args.map (Term.substMap SubstMap.empty) = args := by
        induction args with
        | nil => rfl
        | cons t ts ih => simp only [List.map_cons, Term.substMap_empty, ih]
      simp only [substDeclMap_modQuery, hmap]
    | .conj d₁ d₂ => congrArg₂ Decl.conj (substDeclMap_empty_aux d₁) (substDeclMap_empty_aux d₂)
end

@[simp]
theorem substExprMap_empty (e : Expr C V F Mod) :
    substExprMap SubstMap.empty e = e :=
  substExprMap_empty_aux e

@[simp]
theorem substDeclMap_empty (d : Decl C V F Mod) :
    substDeclMap SubstMap.empty d = d :=
  substDeclMap_empty_aux d

/-- Single-variable constant substitution on expressions `E[v := c]`. -/
def substExpr (e : Expr C V F Mod) (v : V) (c : C) : Expr C V F Mod :=
  substExprMap (SubstMap.single v c) e

/-- Single-variable constant substitution on declarations `D[v := c]`. -/
def substDecl (d : Decl C V F Mod) (v : V) (c : C) : Decl C V F Mod :=
  substDeclMap (SubstMap.single v c) d

instance : Cslib.HasSubstitution (Expr C V F Mod) V C where
  subst := substExpr

instance : Cslib.HasSubstitution (Decl C V F Mod) V C where
  subst := substDecl

theorem substExpr_eq_substExprMap (e : Expr C V F Mod) (v : V) (c : C) :
    e[v := c] = substExprMap (SubstMap.single v c) e := by
  rfl

theorem substDecl_eq_substDeclMap (d : Decl C V F Mod) (v : V) (c : C) :
    d[v := c] = substDeclMap (SubstMap.single v c) d := by
  rfl

@[simp]
theorem subst_expr_const (c c' : C) (v : V) :
    (Expr.const c : Expr C V F Mod)[v := c'] = .const c := by
  rfl

@[simp]
theorem subst_expr_top (c : C) (v : V) :
    (Expr.top : Expr C V F Mod)[v := c] = .top := by
  rfl

@[simp]
theorem subst_expr_var_self (v : V) (c : C) :
    (Expr.var v : Expr C V F Mod)[v := c] = .const c := by
  change substExpr (.var v) v c = .const c
  simp [substExpr]

@[simp]
theorem subst_expr_var_ne {x v : V} (h : x ≠ v) (c : C) :
    (Expr.var x : Expr C V F Mod)[v := c] = .var x := by
  change substExpr (.var x) v c = .var x
  simp [substExpr, h]

mutual
  /-- Substitute `⊤` for free occurrences of `v` in an expression; returns `none` if `v` occurs
  free inside a `Term` argument of a nested module query (where `⊤` is not a `Term`). -/
  def substExprTop (v : V) : Expr C V F Mod → Option (Expr C V F Mod)
    | .const c => some (.const c)
    | .var x => some (if x = v then .top else .var x)
    | .app h args => (substExprListTop v args).map (.app h)
    | .imp d body =>
      match substDeclTop v d with
      | none => none
      | some d' =>
        if v ∈ d.queryBinders then some (.imp d' body)
        else (substExprTop v body).map (.imp d')
    | .top => some .top

  /-- Substitute `⊤` for free occurrences of `v` in a list of expressions. -/
  def substExprListTop (v : V) : List (Expr C V F Mod) → Option (List (Expr C V F Mod))
    | [] => some []
    | e :: es =>
      match substExprTop v e, substExprListTop v es with
      | some e', some es' => some (e' :: es')
      | _, _ => none

  /-- Substitute `⊤` for free occurrences of `v` in a declaration; returns `none` if `v` occurs
  in `args` of a module query. -/
  def substDeclTop (v : V) : Decl C V F Mod → Option (Decl C V F Mod)
    | .modImport m => some (.modImport m)
    | .funcDef f params body =>
      if v ∈ Term.vars params then some (.funcDef f params body)
      else (substExprTop v body).map (.funcDef f params)
    | .modQuery f args resVar m =>
      if v ∈ Term.vars args then none else some (.modQuery f args resVar m)
    | .conj d₁ d₂ =>
      match substDeclTop v d₁, substDeclTop v d₂ with
      | some d₁', some d₂' => some (.conj d₁' d₂')
      | _, _ => none
end

/-- Substitute an evaluation value `w : Val C` for variable `v` in `e` (used in Rule (11)
of Definition 1). For constant values `Val.const c`, this always succeeds with `some e[v := c]`;
for `Val.top`, it succeeds iff `v` has no free occurrence in a `Term` position of `e`. -/
def substExprVal (v : V) (w : Val C) (e : Expr C V F Mod) : Option (Expr C V F Mod) :=
  match w with
  | .const c => some e[v := c]
  | .top => substExprTop v e

@[simp]
theorem substExprVal_const (v : V) (c : C) (e : Expr C V F Mod) :
    substExprVal v (.const c) e = some e[v := c] := by
  rfl

@[simp]
theorem substExprVal_top (v : V) (e : Expr C V F Mod) :
    substExprVal v .top e = substExprTop v e := by
  rfl

@[simp]
theorem substExprTop_const (v : V) (c : C) :
    substExprTop (F := F) (Mod := Mod) v (.const c) = some (.const c) := by
  rfl

@[simp]
theorem substExprTop_var (v x : V) :
    substExprTop (C := C) (F := F) (Mod := Mod) v (.var x) =
      some (if x = v then .top else .var x) := by
  rfl

@[simp]
theorem substExprTop_top (v : V) :
    substExprTop (C := C) (F := F) (Mod := Mod) v .top = some .top := by
  rfl

@[simp]
theorem substExprTop_app (v : V) (h : F) (args : List (Expr C V F Mod)) :
    substExprTop v (.app h args) = (substExprListTop v args).map (.app h) := by
  rfl

@[simp]
theorem substExprTop_imp (v : V) (d : Decl C V F Mod) (body : Expr C V F Mod) :
    substExprTop v (.imp d body) =
      match substDeclTop v d with
      | none => none
      | some d' =>
        if v ∈ d.queryBinders then some (.imp d' body)
        else (substExprTop v body).map (.imp d') := by
  rfl

@[simp]
theorem substExprListTop_nil (v : V) :
    substExprListTop (C := C) (F := F) (Mod := Mod) v [] = some [] := by
  rfl

@[simp]
theorem substExprListTop_cons (v : V) (e : Expr C V F Mod) (es : List (Expr C V F Mod)) :
    substExprListTop v (e :: es) =
      match substExprTop v e, substExprListTop v es with
      | some e', some es' => some (e' :: es')
      | _, _ => none := by
  rfl

@[simp]
theorem substDeclTop_modImport (v : V) (m : Mod) :
    substDeclTop (C := C) (F := F) v (.modImport m) = some (.modImport m) := by
  rfl

@[simp]
theorem substDeclTop_funcDef (v : V) (f : F) (params : List (Term C V))
    (body : Expr C V F Mod) :
    substDeclTop v (.funcDef f params body) =
      if v ∈ Term.vars params then some (.funcDef f params body)
      else (substExprTop v body).map (.funcDef f params) := by
  rfl

@[simp]
theorem substDeclTop_modQuery (v : V) (f : F) (args : List (Term C V)) (resVar : V) (m : Mod) :
    substDeclTop v (.modQuery f args resVar m) =
      if v ∈ Term.vars args then none else some (.modQuery f args resVar m) := by
  rfl

@[simp]
theorem substDeclTop_conj (v : V) (d₁ d₂ : Decl C V F Mod) :
    substDeclTop v (.conj d₁ d₂) =
      match substDeclTop v d₁, substDeclTop v d₂ with
      | some d₁', some d₂' => some (.conj d₁' d₂')
      | _, _ => none := by
  rfl

@[simp]
theorem substExprVal_var_self (v : V) (w : Val C) :
    substExprVal (F := F) (Mod := Mod) v w (.var v) = some w.toExpr := by
  cases w <;> simp

@[simp]
theorem substExprVal_valToExpr (v : V) (w u : Val C) :
    substExprVal (F := F) (Mod := Mod) v w u.toExpr = some u.toExpr := by
  cases w <;> cases u <;> simp

end Substitution

section ParameterMatching

variable {C : Type u} {V : Type v}

/-- `MatchesParams ts cs σ` holds when substitution `σ` matches the formal parameter list `ts`
of a function definition `h(t₁,…,tₙ) = E` against constant arguments `cs = [c₁,…,cₙ]` and has
support contained in the variables of `ts`. -/
def MatchesParams (ts : List (Term C V)) (cs : List C) (σ : SubstMap C V) : Prop :=
  List.Forall₂ (fun t c ↦ Term.substMap σ t = .const c) ts cs ∧
  ∀ x, (σ x).isSome → Term.var x ∈ ts

theorem MatchesParams.of_forall₂ {ts : List (Term C V)} {cs : List C} {σ : SubstMap C V}
    (hmatch : List.Forall₂ (fun t c ↦ Term.substMap σ t = .const c) ts cs)
    (hsupp : ∀ x, (σ x).isSome → Term.var x ∈ ts) :
    MatchesParams ts cs σ :=
  ⟨hmatch, hsupp⟩

theorem MatchesParams.forall₂ {ts : List (Term C V)} {cs : List C} {σ : SubstMap C V}
    (h : MatchesParams ts cs σ) :
    List.Forall₂ (fun t c ↦ Term.substMap σ t = .const c) ts cs :=
  h.1

theorem MatchesParams.support {ts : List (Term C V)} {cs : List C} {σ : SubstMap C V}
    (h : MatchesParams ts cs σ) :
    ∀ x, (σ x).isSome → Term.var x ∈ ts :=
  h.2

theorem MatchesParams.length_eq {ts : List (Term C V)} {cs : List C} {σ : SubstMap C V}
    (h : MatchesParams ts cs σ) : ts.length = cs.length :=
  h.1.length_eq

theorem matchesParams_ofConsts_self (cs : List C) :
    MatchesParams (Term.ofConsts (V := V) cs) cs SubstMap.empty := by
  refine ⟨?_, ?_⟩
  · induction cs with
    | nil => exact List.Forall₂.nil
    | cons c cs ih => exact List.Forall₂.cons rfl ih
  · intro x hx
    simp at hx

theorem matchesParams_ofConsts_iff {cs₁ cs₂ : List C} {σ : SubstMap C V} :
    MatchesParams (Term.ofConsts cs₁) cs₂ σ ↔ cs₁ = cs₂ ∧ σ = SubstMap.empty := by
  constructor
  · rintro ⟨hmatch, hsupp⟩
    have hσ : σ = SubstMap.empty := by
      funext x
      cases hval : σ x with
      | none => rfl
      | some c =>
        have hmem : Term.var x ∈ Term.ofConsts cs₁ := hsupp x (by simp [hval])
        simp [Term.ofConsts] at hmem
    subst hσ
    refine ⟨?_, rfl⟩
    clear hsupp
    induction cs₁ generalizing cs₂ with
    | nil =>
      cases hmatch
      rfl
    | cons c₁ cs₁ ih =>
      cases cs₂ with
      | nil => cases hmatch
      | cons c₂ cs₂ =>
        cases hmatch with
        | cons hhd htl =>
          simp only [Term.substMap_const, Term.const.injEq] at hhd
          exact congrArg₂ List.cons hhd (ih htl)
  · rintro ⟨rfl, rfl⟩
    exact matchesParams_ofConsts_self cs₁

theorem MatchesParams.unique {ts : List (Term C V)} {cs : List C} {σ₁ σ₂ : SubstMap C V}
    (h₁ : MatchesParams ts cs σ₁) (h₂ : MatchesParams ts cs σ₂) : σ₁ = σ₂ := by
  funext x
  have hmem_eq : ∀ {ts' : List (Term C V)} {cs' : List C},
      List.Forall₂ (fun t c ↦ Term.substMap σ₁ t = .const c) ts' cs' →
      List.Forall₂ (fun t c ↦ Term.substMap σ₂ t = .const c) ts' cs' →
      Term.var x ∈ ts' → σ₁ x = σ₂ x := by
    intro ts' cs' hm₁ hm₂ hx
    induction hm₁ with
    | nil => cases hx
    | cons hhd₁ htl₁ ih =>
      cases hm₂ with
      | cons hhd₂ htl₂ =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | htail
        · simp only [Term.substMap_var] at hhd₁ hhd₂
          cases h1 : σ₁ x with
          | none => simp [h1] at hhd₁
          | some c₁ =>
            cases h2 : σ₂ x with
            | none => simp [h2] at hhd₂
            | some c₂ =>
              simp only [h1, Term.const.injEq] at hhd₁
              simp only [h2, Term.const.injEq] at hhd₂
              rw [hhd₁, hhd₂]
        · exact ih htl₂ htail
  cases h1 : σ₁ x with
  | some c₁ =>
    have hx : Term.var x ∈ ts := h₁.2 x (by simp [h1])
    rw [← h1]
    exact hmem_eq h₁.1 h₂.1 hx
  | none =>
    cases h2 : σ₂ x with
    | none => rfl
    | some c₂ =>
      have hx : Term.var x ∈ ts := h₂.2 x (by simp [h2])
      have heq := hmem_eq h₁.1 h₂.1 hx
      rw [h1, h2] at heq
      cases heq

theorem matchesParams_single_var [DecidableEq V] (x : V) (c : C) :
    MatchesParams [.var x] [c] (SubstMap.single x c) := by
  refine ⟨List.Forall₂.cons (by simp) List.Forall₂.nil, ?_⟩
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx] at hy

theorem matchesParams_ofLists_nodup [DecidableEq V] {xs : List V} {cs : List C}
    (hnodup : xs.Nodup) (hlen : xs.length = cs.length) :
    MatchesParams (xs.map Term.var) cs (SubstMap.ofLists xs cs) := by
  induction xs generalizing cs with
  | nil =>
    cases cs with
    | nil =>
      refine ⟨List.Forall₂.nil, ?_⟩
      intro y hy
      simp at hy
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hrest_match, hrest_supp⟩ := ih hnodup.2 hlen
      refine ⟨List.Forall₂.cons (by simp) ?_, ?_⟩
      · refine List.Forall₂.imp ?_ hrest_match
        intro t c' ht
        cases t with
        | const c₀ => simpa using ht
        | var y =>
          by_cases hyx : y = x
          · subst hyx
            simp only [Term.substMap_var] at ht
            cases hval : SubstMap.ofLists xs cs y with
            | none => simp [hval] at ht
            | some c₁ =>
              have hmem := hrest_supp y (by simp [hval])
              simp only [List.mem_map, Term.var.injEq, exists_eq_right] at hmem
              exact False.elim (hnodup.1 hmem)
          · simpa [hyx] using ht
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [SubstMap.ofLists_cons, hyx, ↓reduceIte] at hy
          exact List.mem_cons_of_mem _ (hrest_supp y hy)

end ParameterMatching

end Papers.arxiv_2210_03413
