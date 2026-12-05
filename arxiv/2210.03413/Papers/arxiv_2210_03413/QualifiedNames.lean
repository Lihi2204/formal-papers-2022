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

public import Papers.arxiv_2210_03413.ModuleWeakening

/-!
# Removing Qualified Names via Module Queries and Module Imports

This module formalizes the central thesis of Kwon and Kang, *"Removing Qualified Names in
Modular Languages"* (`arXiv:2210.03413`, Abstract lines 322–330 & Section 1 lines 345–399):
qualified function calls `m.f(E₁,…,Eₙ)` can be faithfully eliminated in favor of the
unqualified DI / MI / MQ modular language of Definition 1.

## Main definitions

- `QExpr`, `QDecl`, `QDeclCtx`, `QModEnv`: the source modular functional language extending
  `Expr` with explicit qualified calls `QExpr.qapp m f args` (`m.f(E₁,…,Eₙ)`).
- `QBc`, `QEval`, `QEvalArgs`: big-step operational semantics for the qualified-name language.
- `compileExpr`, `compileDecl`, `compileModEnv`: the qualified-name elimination compiler
  translating every qualified call `m.f(E₁,…,Eₙ)` into a local DI + MQ expression using
  canonical stub declarations `stubDecl m f n` over `V ⊕ ℕ` and `F ⊕ (Mod × F × ℕ)`.

## Main results

- `removeQualified_complete`: every derivation in `QEval` translates to a valid derivation in
  unqualified `Eval`.
- `removeQualified_sound`: every derivation of a compiled expression in unqualified `Eval`
  reflects a valid derivation in `QEval`.
- `removeQualified_iff`: exact semantic equivalence
  `QEval M D qe K ↔ Eval (compileModEnv M) (compileDecl D) (compileExpr qe) K`.
- `mi_eliminates_qualified_call`: MI-based elimination of a single qualified call when the
  imported module's definitions are compatible with the local program.
-/

public section

namespace Papers.arxiv_2210_03413

universe u v w z

section QualifiedSyntax

mutual
  /-- Source expressions extending `Expr` with qualified function calls `m.f(E₁,…,Eₙ)`
  (`main.tex`, Section 1, lines 346–355). -/
  inductive QExpr (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) where
    | const (c : C)
    | var (x : V)
    | app (h : F) (args : List (QExpr C V F Mod))
    /-- Qualified call `m.f(E₁,…,Eₙ)` invoking function `f` inside module `m`. -/
    | qapp (m : Mod) (f : F) (args : List (QExpr C V F Mod))
    | imp (d : QDecl C V F Mod) (body : QExpr C V F Mod)
    | top

  /-- Source declarations with `QExpr` bodies. -/
  inductive QDecl (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) where
    | modImport (m : Mod)
    | funcDef (f : F) (params : List (Term C V)) (body : QExpr C V F Mod)
    | modQuery (f : F) (args : List (Term C V)) (resVar : V) (m : Mod)
    | conj (left right : QDecl C V F Mod)
end

/-- One-hole declaration context for `QDecl`. -/
inductive QDeclCtx (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) where
  | hole
  | conjLeft (ctx : QDeclCtx C V F Mod) (right : QDecl C V F Mod)
  | conjRight (left : QDecl C V F Mod) (ctx : QDeclCtx C V F Mod)

/-- Module environment for the qualified-name source language. -/
abbrev QModEnv (C : Type u) (V : Type v) (F : Type w) (Mod : Type z) :=
  Mod → Option (QDecl C V F Mod)

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Embed a term as a `QExpr`. -/
def Term.toQExpr : Term C V → QExpr C V F Mod
  | .const c => .const c
  | .var x => .var x

/-- Embed an evaluation value as a `QExpr`. -/
def Val.toQExpr : Val C → QExpr C V F Mod
  | .const c => .const c
  | .top => .top

/-- Plug a declaration into a `QDeclCtx`. -/
def QDeclCtx.fill : QDeclCtx C V F Mod → QDecl C V F Mod → QDecl C V F Mod
  | .hole, d => d
  | .conjLeft ctx right, d => .conj (ctx.fill d) right
  | .conjRight left ctx, d => .conj left (ctx.fill d)

/-- Function definitions occurring as leaves in a `QDecl`. -/
def QDecl.defs : QDecl C V F Mod → List (F × List (Term C V) × QExpr C V F Mod)
  | .modImport _ => []
  | .funcDef f params body => [(f, params, body)]
  | .modQuery _ _ _ _ => []
  | .conj d₁ d₂ => d₁.defs ++ d₂.defs

/-- Query binders occurring in a `QDecl`. -/
def QDecl.queryBinders : QDecl C V F Mod → List V
  | .modImport _ => []
  | .funcDef _ _ _ => []
  | .modQuery _ _ v _ => [v]
  | .conj d₁ d₂ => d₁.queryBinders ++ d₂.queryBinders

section QSubstitution

variable [DecidableEq V]

mutual
  /-- Shadowing-respecting constant substitution on `QExpr`. -/
  def substQExprMap (σ : SubstMap C V) : QExpr C V F Mod → QExpr C V F Mod
    | .const c => .const c
    | .var x => match σ x with
      | some c => .const c
      | none => .var x
    | .app h args => .app h (substQExprListMap σ args)
    | .qapp m f args => .qapp m f (substQExprListMap σ args)
    | .imp d body =>
      .imp (substQDeclMap σ d) (substQExprMap (SubstMap.removeVars d.queryBinders σ) body)
    | .top => .top

  /-- Shadowing-respecting constant substitution on lists of `QExpr`. -/
  def substQExprListMap (σ : SubstMap C V) : List (QExpr C V F Mod) → List (QExpr C V F Mod)
    | [] => []
    | e :: es => substQExprMap σ e :: substQExprListMap σ es

  /-- Shadowing-respecting constant substitution on `QDecl`. -/
  def substQDeclMap (σ : SubstMap C V) : QDecl C V F Mod → QDecl C V F Mod
    | .modImport m => .modImport m
    | .funcDef f params body =>
      .funcDef f params (substQExprMap (SubstMap.removeVars (Term.vars params) σ) body)
    | .modQuery f args v m => .modQuery f (args.map (Term.substMap σ)) v m
    | .conj d₁ d₂ => .conj (substQDeclMap σ d₁) (substQDeclMap σ d₂)
end

@[simp]
theorem substQExprMap_const (σ : SubstMap C V) (c : C) :
    substQExprMap (F := F) (Mod := Mod) σ (.const c) = .const c := by
  rfl

@[simp]
theorem substQExprMap_var (σ : SubstMap C V) (x : V) :
    substQExprMap (F := F) (Mod := Mod) σ (.var x) =
      match σ x with | some c => .const c | none => .var x := by
  rfl

@[simp]
theorem substQExprMap_app (σ : SubstMap C V) (h : F) (args : List (QExpr C V F Mod)) :
    substQExprMap σ (.app h args) = .app h (substQExprListMap σ args) := by
  rfl

@[simp]
theorem substQExprListMap_nil (σ : SubstMap C V) :
    substQExprListMap (F := F) (Mod := Mod) σ [] = [] := by
  rfl

@[simp]
theorem substQExprListMap_cons (σ : SubstMap C V) (e : QExpr C V F Mod)
    (es : List (QExpr C V F Mod)) :
    substQExprListMap σ (e :: es) = substQExprMap σ e :: substQExprListMap σ es := by
  rfl

mutual
  /-- Substitute `⊤` for free occurrences of `v` in a `QExpr`. -/
  def substQExprTop (v : V) : QExpr C V F Mod → Option (QExpr C V F Mod)
    | .const c => some (.const c)
    | .var x => some (if x = v then .top else .var x)
    | .app h args => (substQExprListTop v args).map (.app h)
    | .qapp m f args => (substQExprListTop v args).map (.qapp m f)
    | .imp d body =>
      match substQDeclTop v d with
      | none => none
      | some d' =>
        if v ∈ d.queryBinders then some (.imp d' body)
        else (substQExprTop v body).map (.imp d')
    | .top => some .top

  /-- Substitute `⊤` for free occurrences of `v` in a list of `QExpr`. -/
  def substQExprListTop (v : V) : List (QExpr C V F Mod) → Option (List (QExpr C V F Mod))
    | [] => some []
    | e :: es =>
      match substQExprTop v e, substQExprListTop v es with
      | some e', some es' => some (e' :: es')
      | _, _ => none

  /-- Substitute `⊤` for free occurrences of `v` in a `QDecl`. -/
  def substQDeclTop (v : V) : QDecl C V F Mod → Option (QDecl C V F Mod)
    | .modImport m => some (.modImport m)
    | .funcDef f params body =>
      if v ∈ Term.vars params then some (.funcDef f params body)
      else (substQExprTop v body).map (.funcDef f params)
    | .modQuery f args resVar m =>
      if v ∈ Term.vars args then none else some (.modQuery f args resVar m)
    | .conj d₁ d₂ =>
      match substQDeclTop v d₁, substQDeclTop v d₂ with
      | some d₁', some d₂' => some (.conj d₁' d₂')
      | _, _ => none
end

/-- Value substitution on `QExpr` (parallel to `substExprVal`). -/
def substQExprVal (v : V) (w : Val C) (e : QExpr C V F Mod) : Option (QExpr C V F Mod) :=
  match w with
  | .const c => some (substQExprMap (SubstMap.single v c) e)
  | .top => substQExprTop v e

mutual
  /-- Backchaining semantics for the qualified-name source language. -/
  inductive QBc (M : QModEnv C V F Mod) :
      QDecl C V F Mod → QDecl C V F Mod → F → List C → Val C → Prop where
    | groundDef {D : QDecl C V F Mod} {h : F} {cs : List C} {E : QExpr C V F Mod} {K : Val C} :
        QEval M D E K →
        QBc M (.funcDef h (Term.ofConsts cs) E) D h cs K
    | conjLeft {D₁ D₂ D : QDecl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        QBc M D₁ D h cs K →
        QBc M (.conj D₁ D₂) D h cs K
    | conjRight {D₁ D₂ D : QDecl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        QBc M D₂ D h cs K →
        QBc M (.conj D₁ D₂) D h cs K
    | argPass {D : QDecl C V F Mod} {h : F} {ts : List (Term C V)} {cs : List C}
        {σ : SubstMap C V} {E : QExpr C V F Mod} {K : Val C} :
        MatchesParams ts cs σ →
        QBc M (.funcDef h (Term.ofConsts cs) (substQExprMap σ E)) D h cs K →
        QBc M (.funcDef h ts E) D h cs K

  /-- Big-step evaluation semantics for the qualified-name source language. -/
  inductive QEval (M : QModEnv C V F Mod) :
      QDecl C V F Mod → QExpr C V F Mod → Val C → Prop where
    | top {D : QDecl C V F Mod} : QEval M D .top .top
    | const {D : QDecl C V F Mod} {c : C} : QEval M D (.const c) (.const c)
    | appConst {D : QDecl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        QBc M D D h cs K →
        QEval M D (.app h (cs.map .const)) K
    | appEval {D : QDecl C V F Mod} {h : F} {es : List (QExpr C V F Mod)}
        {cs : List C} {K : Val C} :
        QEvalArgs M D es cs →
        QEval M D (.app h (cs.map .const)) K →
        QEval M D (.app h es) K
    /-- Evaluating a qualified call `m.f(E₁,…,Eₙ)` evaluates `E₁,…,Eₙ` to `c₁,…,cₙ` in `D`,
    then evaluates `f(c₁,…,cₙ)` inside module `m`. -/
    | qapp {D D_m : QDecl C V F Mod} {m : Mod} {f : F}
        {es : List (QExpr C V F Mod)} {cs : List C} {K : Val C} :
        QEvalArgs M D es cs →
        M m = some D_m →
        QEval M D_m (.app f (cs.map .const)) K →
        QEval M D (.qapp m f es) K
    | imp {D D₁ : QDecl C V F Mod} {E : QExpr C V F Mod} {K : Val C} :
        QEval M (.conj D D₁) E K →
        QEval M D (.imp D₁ E) K
    | modImport {D D₃ : QDecl C V F Mod} {ctx : QDeclCtx C V F Mod} {m : Mod}
        {E : QExpr C V F Mod} {K : Val C} :
        M m = some D₃ →
        QEval M D (.imp (ctx.fill D₃) E) K →
        QEval M D (.imp (ctx.fill (.modImport m)) E) K
    | modQuery {D D_m : QDecl C V F Mod} {ctx : QDeclCtx C V F Mod}
        {f : F} {ts : List (Term C V)} {v : V} {m : Mod} {w : Val C}
        {E E' : QExpr C V F Mod} {K : Val C} :
        M m = some D_m →
        QEval M D_m (.app f (ts.map Term.toQExpr)) w →
        substQExprVal v w E = some E' →
        QEval M D (.imp (ctx.fill (.funcDef f ts w.toQExpr)) E') K →
        QEval M D (.imp (ctx.fill (.modQuery f ts v m)) E) K

  /-- Argument-list evaluation for the qualified-name source language. -/
  inductive QEvalArgs (M : QModEnv C V F Mod) :
      QDecl C V F Mod → List (QExpr C V F Mod) → List C → Prop where
    | nil {D : QDecl C V F Mod} : QEvalArgs M D [] []
    | cons {D : QDecl C V F Mod} {e : QExpr C V F Mod} {c : C}
        {es : List (QExpr C V F Mod)} {cs : List C} :
        QEval M D e (.const c) →
        QEvalArgs M D es cs →
        QEvalArgs M D (e :: es) (c :: cs)
end

private theorem qbc_of_mem_defs {M : QModEnv C V F Mod} {D : QDecl C V F Mod}
    {h : F} {ts : List (Term C V)} {E : QExpr C V F Mod} {cs : List C}
    {σ : SubstMap C V} {K : Val C} :
    ∀ {D₁ : QDecl C V F Mod},
      (h, ts, E) ∈ D₁.defs → MatchesParams ts cs σ → QEval M D (substQExprMap σ E) K →
      QBc M D₁ D h cs K
  | .modImport _, hmem, _, _ => by cases hmem
  | .modQuery _ _ _ _, hmem, _, _ => by cases hmem
  | .funcDef f params body, hmem, hmatch, heval => by
    simp only [QDecl.defs, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl, rfl⟩ := hmem
    exact QBc.argPass hmatch (QBc.groundDef heval)
  | .conj d₁ d₂, hmem, hmatch, heval => by
    simp only [QDecl.defs, List.mem_append] at hmem
    rcases hmem with hmem₁ | hmem₂
    · exact QBc.conjLeft (qbc_of_mem_defs hmem₁ hmatch heval)
    · exact QBc.conjRight (qbc_of_mem_defs hmem₂ hmatch heval)

mutual
  private theorem substQExprMap_empty :
      ∀ q : QExpr C V F Mod, substQExprMap SubstMap.empty q = q
    | .const _ => rfl
    | .var x => by simp [substQExprMap]
    | .app h args => congrArg (QExpr.app h) (substQExprListMap_empty args)
    | .qapp m f args => congrArg (QExpr.qapp m f) (substQExprListMap_empty args)
    | .imp d b => by
      simp only [substQExprMap, SubstMap.removeVars_empty,
        substQDeclMap_empty d, substQExprMap_empty b]
    | .top => rfl

  private theorem substQExprListMap_empty :
      ∀ es : List (QExpr C V F Mod), substQExprListMap SubstMap.empty es = es
    | [] => rfl
    | e :: es => congrArg₂ List.cons (substQExprMap_empty e) (substQExprListMap_empty es)

  private theorem substQDeclMap_empty :
      ∀ d : QDecl C V F Mod, substQDeclMap SubstMap.empty d = d
    | .modImport _ => rfl
    | .funcDef f p b => by
      simp only [substQDeclMap, SubstMap.removeVars_empty, substQExprMap_empty b]
    | .modQuery f a v m => by
      have hm : a.map (Term.substMap SubstMap.empty) = a := by
        induction a with
        | nil => rfl
        | cons t ts iht => simp only [List.map_cons, Term.substMap_empty, iht]
      simp only [substQDeclMap, hm]
    | .conj d₁ d₂ => congrArg₂ QDecl.conj (substQDeclMap_empty d₁) (substQDeclMap_empty d₂)
end

end QSubstitution

end QualifiedSyntax

section QualifiedEliminationCompiler

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Lift a source term into the compiler target variable type `V ⊕ ℕ`. -/
def liftTerm : Term C V → Term C (V ⊕ ℕ)
  | .const c => .const c
  | .var x => .var (.inl x)

/-- Lift a source substitution map `V → Option C` to `V ⊕ ℕ → Option C` (leaving fresh stub
variables `.inr i` unbound). -/
def liftSubstMap (σ : SubstMap C V) : SubstMap C (V ⊕ ℕ)
  | .inl x => σ x
  | .inr _ => none

/-- Fresh parameter list `[.var (.inr 0), …, .var (.inr (n - 1))]` for an arity-`n` MQ stub. -/
def stubParams (n : ℕ) : List (Term C (V ⊕ ℕ)) :=
  (List.range n).map (fun i ↦ .var (.inr i))

/-- Body `(f(x₀,…,x_{n-1}) = v_n)^{/m} → v_n` of the canonical MQ stub for `m.f` of arity `n`. -/
def stubBody (m : Mod) (f : F) (n : ℕ) : Expr C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod :=
  .imp (.modQuery (.inl f) (stubParams n) (.inr n) m) (.var (.inr n))

/-- Canonical local helper declaration eliminating qualified call `m.f` of arity `n` via MQ. -/
def stubDecl (m : Mod) (f : F) (n : ℕ) : Decl C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod :=
  .funcDef (.inr (m, f, n)) (stubParams n) (stubBody m f n)

mutual
  /-- Compile a qualified-name expression into Kwon–Kang's unqualified DI/MQ language by
  replacing every qualified call `m.f(E₁,…,Eₙ)` with a local stub definition using MQ. -/
  def compileExpr : QExpr C V F Mod → Expr C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod
    | .const c => .const c
    | .var x => .var (.inl x)
    | .app h args => .app (.inl h) (compileExprList args)
    | .qapp m f args =>
      .imp (stubDecl m f args.length) (.app (.inr (m, f, args.length)) (compileExprList args))
    | .imp d body => .imp (compileDecl d) (compileExpr body)
    | .top => .top

  /-- Compile a list of qualified-name expressions. -/
  def compileExprList : List (QExpr C V F Mod) → List (Expr C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod)
    | [] => []
    | e :: es => compileExpr e :: compileExprList es

  /-- Compile a qualified-name declaration into the unqualified language. -/
  def compileDecl : QDecl C V F Mod → Decl C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod
    | .modImport m => .modImport m
    | .funcDef f params body => .funcDef (.inl f) (params.map liftTerm) (compileExpr body)
    | .modQuery f args v m => .modQuery (.inl f) (args.map liftTerm) (.inl v) m
    | .conj d₁ d₂ => .conj (compileDecl d₁) (compileDecl d₂)
end

/-- Compile a one-hole declaration context. -/
def compileDeclCtx : QDeclCtx C V F Mod → DeclCtx C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod
  | .hole => .hole
  | .conjLeft ctx right => .conjLeft (compileDeclCtx ctx) (compileDecl right)
  | .conjRight left ctx => .conjRight (compileDecl left) (compileDeclCtx ctx)

/-- Compile a qualified-name module environment pointwise. -/
def compileModEnv (M : QModEnv C V F Mod) : ModEnv C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod :=
  fun m ↦ (M m).map compileDecl

private theorem compileExprList_eq_map (es : List (QExpr C V F Mod)) :
    compileExprList es = es.map compileExpr := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [compileExprList, ih]

private theorem compileExpr_valToQExpr (w : Val C) :
    compileExpr (w.toQExpr (V := V) (F := F) (Mod := Mod)) = w.toExpr := by
  cases w <;> simp [Val.toQExpr, compileExpr]

private theorem map_liftTerm_ofConsts (cs : List C) :
    (Term.ofConsts (V := V) cs).map liftTerm = Term.ofConsts cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [Term.ofConsts_cons, liftTerm, ih]

private theorem map_compileExpr_const (cs : List C) :
    (cs.map (QExpr.const (V := V) (F := F) (Mod := Mod))).map compileExpr = cs.map Expr.const := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [compileExpr, ih]

private theorem map_compileExpr_toQExpr (ts : List (Term C V)) :
    (ts.map (Term.toQExpr (F := F) (Mod := Mod))).map compileExpr =
      (ts.map liftTerm).map Term.toExpr := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [Term.toQExpr, liftTerm, compileExpr, ih]

private theorem compileDecl_fill (ctx : QDeclCtx C V F Mod) (d : QDecl C V F Mod) :
    compileDecl (ctx.fill d) = (compileDeclCtx ctx).fill (compileDecl d) := by
  induction ctx with
  | hole => simp [QDeclCtx.fill, compileDeclCtx]
  | conjLeft ctx right ih => simp [QDeclCtx.fill, compileDecl, compileDeclCtx, ih]
  | conjRight left ctx ih => simp [QDeclCtx.fill, compileDecl, compileDeclCtx, ih]

private theorem compileDecl_queryBinders :
    ∀ d : QDecl C V F Mod, (compileDecl d).queryBinders = d.queryBinders.map Sum.inl
  | .modImport _ => by simp [compileDecl, QDecl.queryBinders]
  | .funcDef _ _ _ => by simp [compileDecl, QDecl.queryBinders]
  | .modQuery _ _ _ _ => by simp [compileDecl, QDecl.queryBinders]
  | .conj d₁ d₂ => by
    simp [compileDecl, QDecl.queryBinders, compileDecl_queryBinders d₁, compileDecl_queryBinders d₂]

private theorem vars_map_liftTerm (ts : List (Term C V)) :
    Term.vars (ts.map liftTerm) = (Term.vars ts).map Sum.inl := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases t <;> simp [liftTerm, ih]

private theorem liftTerm_injective : Function.Injective (liftTerm (C := C) (V := V)) := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> cases h <;> rfl

private theorem liftTerm_substMap (σ : SubstMap C V) (t : Term C V) :
    liftTerm (Term.substMap σ t) = Term.substMap (liftSubstMap σ) (liftTerm t) := by
  cases t with
  | const c => simp [liftTerm]
  | var x =>
    simp only [Term.substMap_var, liftTerm, liftSubstMap]
    cases σ x <;> rfl

private theorem matchesParams_lift {ts : List (Term C V)} {cs : List C} {σ : SubstMap C V}
    (h : MatchesParams ts cs σ) :
    MatchesParams (ts.map liftTerm) cs (liftSubstMap σ) := by
  refine MatchesParams.of_forall₂ ?_ ?_
  · have hfa := h.forall₂
    clear h
    induction hfa with
    | nil => exact List.Forall₂.nil
    | cons hhd _ ih =>
      refine List.Forall₂.cons ?_ ih
      rw [← liftTerm_substMap, hhd]
      rfl
  · intro y hy
    cases y with
    | inl x =>
      have hx : Term.var x ∈ ts := h.support x hy
      exact List.mem_map.mpr ⟨.var x, hx, rfl⟩
    | inr n => simp [liftSubstMap] at hy

private theorem matchesParams_unlift {ts : List (Term C V)} {cs : List C}
    {σ : SubstMap C (V ⊕ ℕ)} (h : MatchesParams (ts.map liftTerm) cs σ) :
    ∃ σ_src : SubstMap C V, MatchesParams ts cs σ_src ∧ σ = liftSubstMap σ_src := by
  let σ_src : SubstMap C V := fun x ↦ σ (.inl x)
  have hσ : σ = liftSubstMap σ_src := by
    funext y
    cases y with
    | inl x => rfl
    | inr n =>
      cases hval : σ (.inr n) with
      | none => rfl
      | some c =>
        have hmem := h.support (.inr n) (by simp [hval])
        simp only [List.mem_map] at hmem
        obtain ⟨t, _, ht⟩ := hmem
        cases t <;> cases ht
  refine ⟨σ_src, MatchesParams.of_forall₂ ?_ ?_, hσ⟩
  · have hfa := h.forall₂
    rw [hσ] at hfa
    clear hσ h
    induction ts generalizing cs with
    | nil =>
      cases hfa
      exact List.Forall₂.nil
    | cons t ts ih =>
      cases cs with
      | nil => cases hfa
      | cons c cs =>
        cases hfa with
        | cons hhd htl =>
          refine List.Forall₂.cons ?_ (ih htl)
          rw [← liftTerm_substMap] at hhd
          exact liftTerm_injective hhd
  · intro x hx
    have hmem := h.support (.inl x) hx
    simp only [List.mem_map] at hmem
    obtain ⟨t, ht_mem, ht⟩ := hmem
    cases t with
    | const _ => cases ht
    | var y =>
      cases ht
      exact ht_mem

private theorem compileDecl_defs_mem :
    ∀ {D : QDecl C V F Mod}
      {g : F ⊕ (Mod × F × ℕ)} {ts : List (Term C (V ⊕ ℕ))}
      {body : Expr C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod},
      (g, ts, body) ∈ (compileDecl D).defs ↔
        ∃ f qts qbody, g = .inl f ∧ (f, qts, qbody) ∈ D.defs ∧
          ts = qts.map liftTerm ∧ body = compileExpr qbody
  | .modImport _, _, _, _ => by simp [compileDecl, QDecl.defs]
  | .modQuery _ _ _ _, _, _, _ => by simp [compileDecl, QDecl.defs]
  | .funcDef f params b, _, _, _ => by
    simp only [compileDecl, QDecl.defs, Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨f, params, b, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨f', qts, qbody, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  | .conj d₁ d₂, _, _, _ => by
    simp only [compileDecl, QDecl.defs, Decl.defs_conj, List.mem_append,
      compileDecl_defs_mem (D := d₁), compileDecl_defs_mem (D := d₂)]
    constructor
    · rintro (⟨f, qts, qbody, rfl, hm, rfl, rfl⟩ | ⟨f, qts, qbody, rfl, hm, rfl, rfl⟩)
      · exact ⟨f, qts, qbody, rfl, Or.inl hm, rfl, rfl⟩
      · exact ⟨f, qts, qbody, rfl, Or.inr hm, rfl, rfl⟩
    · rintro ⟨f, qts, qbody, rfl, hm | hm, rfl, rfl⟩
      · exact Or.inl ⟨f, qts, qbody, rfl, hm, rfl, rfl⟩
      · exact Or.inr ⟨f, qts, qbody, rfl, hm, rfl, rfl⟩

/-- Program relation: `D_tgt` contains the exact compiled definitions of `D_src` on user names
`.inl f`, plus only canonical MQ stubs `stubDecl m f n` on `.inr (m, f, n)`. -/
private def StubExt (D_src : QDecl C V F Mod)
    (D_tgt : Decl C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod) : Prop :=
  (∀ f ts body, (.inl f, ts, body) ∈ D_tgt.defs →
    ∃ qts qbody, (f, qts, qbody) ∈ D_src.defs ∧ ts = qts.map liftTerm ∧ body = compileExpr qbody) ∧
  (∀ m f n ts body, (.inr (m, f, n), ts, body) ∈ D_tgt.defs →
    ts = stubParams n ∧ body = stubBody m f n)

private theorem stubExt_compile (D : QDecl C V F Mod) : StubExt D (compileDecl D) := by
  refine ⟨?_, ?_⟩
  · intro f ts body hmem
    obtain ⟨f', qts, qbody, hf, hm, hts, hb⟩ := compileDecl_defs_mem.mp hmem
    cases hf
    exact ⟨qts, qbody, hm, hts, hb⟩
  · intro m f n ts body hmem
    obtain ⟨_, _, _, hf, _, _, _⟩ := compileDecl_defs_mem.mp hmem
    cases hf

private theorem stubExt_conj_compile {D_src D₁ : QDecl C V F Mod}
    {D_tgt : Decl C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod}
    (h : StubExt D_src D_tgt) :
    StubExt (.conj D_src D₁) (.conj D_tgt (compileDecl D₁)) := by
  refine ⟨?_, ?_⟩
  · intro f ts body hmem
    simp only [Decl.defs_conj, List.mem_append] at hmem
    rcases hmem with hL | hR
    · obtain ⟨qts, qbody, hm, rfl, rfl⟩ := h.1 f ts body hL
      exact ⟨qts, qbody, by simp [QDecl.defs, hm], rfl, rfl⟩
    · obtain ⟨f', qts, qbody, hf, hm, rfl, rfl⟩ := compileDecl_defs_mem.mp hR
      cases hf
      exact ⟨qts, qbody, by simp [QDecl.defs, hm], rfl, rfl⟩
  · intro m f n ts body hmem
    simp only [Decl.defs_conj, List.mem_append] at hmem
    rcases hmem with hL | hR
    · exact h.2 m f n ts body hL
    · obtain ⟨_, _, _, hf, _, _, _⟩ := compileDecl_defs_mem.mp hR
      cases hf

private theorem stubExt_conj_stub {D_src : QDecl C V F Mod}
    {D_tgt : Decl C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod}
    (h : StubExt D_src D_tgt) (m : Mod) (f : F) (n : ℕ) :
    StubExt D_src (.conj D_tgt (stubDecl m f n)) := by
  refine ⟨?_, ?_⟩
  · intro f' ts body hmem
    simp only [Decl.defs_conj, stubDecl, Decl.defs_funcDef, List.mem_append,
      List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hL | ⟨hf, _, _⟩
    · exact h.1 f' ts body hL
    · cases hf
  · intro m' f' n' ts body hmem
    simp only [Decl.defs_conj, stubDecl, Decl.defs_funcDef, List.mem_append,
      List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hL | ⟨hf, rfl, rfl⟩
    · exact h.2 m' f' n' ts body hL
    · cases hf
      exact ⟨rfl, rfl⟩

private theorem compileDecl_fill_modImport_inv {qd : QDecl C V F Mod}
    {ctx : DeclCtx C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod} {m : Mod}
    (h : compileDecl qd = ctx.fill (.modImport m)) :
    ∃ qctx : QDeclCtx C V F Mod, qd = qctx.fill (.modImport m) ∧ ctx = compileDeclCtx qctx := by
  induction ctx generalizing qd with
  | hole =>
    rw [DeclCtx.fill_hole] at h
    cases qd with
    | modImport m' =>
      cases h
      exact ⟨.hole, rfl, rfl⟩
    | funcDef _ _ _ => cases h
    | modQuery _ _ _ _ => cases h
    | conj _ _ => cases h
  | conjLeft ctx right ih =>
    rw [DeclCtx.fill_conjLeft] at h
    cases qd with
    | modImport _ => cases h
    | funcDef _ _ _ => cases h
    | modQuery _ _ _ _ => cases h
    | conj d₁ d₂ =>
      simp only [compileDecl, Decl.conj.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨qctx, rfl, rfl⟩ := ih h₁
      subst h₂
      exact ⟨.conjLeft qctx d₂, rfl, rfl⟩
  | conjRight left ctx ih =>
    rw [DeclCtx.fill_conjRight] at h
    cases qd with
    | modImport _ => cases h
    | funcDef _ _ _ => cases h
    | modQuery _ _ _ _ => cases h
    | conj d₁ d₂ =>
      simp only [compileDecl, Decl.conj.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨qctx, rfl, rfl⟩ := ih h₂
      subst h₁
      exact ⟨.conjRight d₁ qctx, rfl, rfl⟩

private theorem compileDecl_fill_modQuery_inv {qd : QDecl C V F Mod}
    {ctx : DeclCtx C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod}
    {g : F ⊕ (Mod × F × ℕ)} {ts : List (Term C (V ⊕ ℕ))} {v : V ⊕ ℕ} {m : Mod}
    (h : compileDecl qd = ctx.fill (.modQuery g ts v m)) :
    ∃ (qctx : QDeclCtx C V F Mod) (f : F) (qts : List (Term C V)) (qv : V),
      g = .inl f ∧ ts = qts.map liftTerm ∧ v = .inl qv ∧
      qd = qctx.fill (.modQuery f qts qv m) ∧ ctx = compileDeclCtx qctx := by
  induction ctx generalizing qd with
  | hole =>
    rw [DeclCtx.fill_hole] at h
    cases qd with
    | modImport _ => cases h
    | funcDef _ _ _ => cases h
    | modQuery f qts qv m' =>
      simp only [compileDecl, Decl.modQuery.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.hole, f, qts, qv, rfl, rfl, rfl, rfl, rfl⟩
    | conj _ _ => cases h
  | conjLeft ctx right ih =>
    rw [DeclCtx.fill_conjLeft] at h
    cases qd with
    | modImport _ => cases h
    | funcDef _ _ _ => cases h
    | modQuery _ _ _ _ => cases h
    | conj d₁ d₂ =>
      simp only [compileDecl, Decl.conj.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨qctx, f, qts, qv, rfl, rfl, rfl, rfl, rfl⟩ := ih h₁
      subst h₂
      exact ⟨.conjLeft qctx d₂, f, qts, qv, rfl, rfl, rfl, rfl, rfl⟩
  | conjRight left ctx ih =>
    rw [DeclCtx.fill_conjRight] at h
    cases qd with
    | modImport _ => cases h
    | funcDef _ _ _ => cases h
    | modQuery _ _ _ _ => cases h
    | conj d₁ d₂ =>
      simp only [compileDecl, Decl.conj.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨qctx, f, qts, qv, rfl, rfl, rfl, rfl, rfl⟩ := ih h₂
      subst h₁
      exact ⟨.conjRight d₁ qctx, f, qts, qv, rfl, rfl, rfl, rfl, rfl⟩

private theorem map_liftTerm_eq_ofConsts {qts : List (Term C V)} {cs : List C}
    (h : Term.ofConsts (V := V ⊕ ℕ) cs = qts.map liftTerm) :
    qts = Term.ofConsts cs := by
  induction qts generalizing cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => simp [Term.ofConsts_cons] at h
  | cons t qts ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [Term.ofConsts_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      cases t with
      | const c' =>
        simp only [liftTerm, Term.const.injEq] at h₁
        subst h₁
        rw [Term.ofConsts_cons, ih h₂]
      | var _ => simp [liftTerm] at h₁

private theorem compileExpr_injective_consts {es : List (QExpr C V F Mod)} {cs : List C}
    (h : es.map compileExpr = cs.map Expr.const) :
    es = cs.map QExpr.const := by
  induction es generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons _ _ => cases h
  | cons e es ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases e with
      | const c' =>
        simp only [compileExpr, Expr.const.injEq] at h
        exact congrArg₂ List.cons (congrArg QExpr.const h.1) (ih h.2)
      | var _ => cases h.1
      | app _ _ => cases h.1
      | qapp _ _ _ => cases h.1
      | imp _ _ => cases h.1
      | top => cases h.1

section CompilerCommutation

variable [DecidableEq V]

private theorem liftSubstMap_removeVars (xs : List V) (σ : SubstMap C V) :
    SubstMap.removeVars (xs.map Sum.inl) (liftSubstMap σ) =
      liftSubstMap (SubstMap.removeVars xs σ) := by
  funext y
  cases y with
  | inl x =>
    simp [SubstMap.removeVars_apply, liftSubstMap]
  | inr n =>
    simp [SubstMap.removeVars_apply, liftSubstMap]

private theorem stubDecl_substMap_lift (σ : SubstMap C V) (m : Mod) (f : F) (n : ℕ) :
    substDeclMap (liftSubstMap σ) (stubDecl m f n) = stubDecl m f n := by
  simp only [stubDecl, stubBody, stubParams, substDeclMap_funcDef, substExprMap_imp,
    substDeclMap_modQuery, Decl.queryBinders_modQuery]
  have hargs :
      List.map (Term.substMap (SubstMap.removeVars
        (Term.vars (List.map (fun i ↦ (Term.var (Sum.inr i) : Term C (V ⊕ ℕ))) (List.range n)))
        (liftSubstMap σ)))
        (List.map (fun i ↦ (Term.var (Sum.inr i) : Term C (V ⊕ ℕ))) (List.range n)) =
      List.map (fun i ↦ (Term.var (Sum.inr i) : Term C (V ⊕ ℕ))) (List.range n) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro i _
    simp [SubstMap.removeVars_apply, liftSubstMap]
  have hvar :
      substExprMap (F := F ⊕ (Mod × F × ℕ)) (Mod := Mod) (SubstMap.removeVars [Sum.inr n]
        (SubstMap.removeVars
          (Term.vars (List.map (fun i ↦ (Term.var (Sum.inr i) : Term C (V ⊕ ℕ))) (List.range n)))
          (liftSubstMap σ)))
        (Expr.var (Sum.inr n)) = Expr.var (Sum.inr n) := by
    simp [SubstMap.removeVars_apply]
  rw [hargs, hvar]

mutual
  private theorem compileExpr_substMap (σ : SubstMap C V) :
      ∀ qe : QExpr C V F Mod,
        compileExpr (substQExprMap σ qe) = substExprMap (liftSubstMap σ) (compileExpr qe)
    | .const _ => by simp [substQExprMap, compileExpr]
    | .var x => by
      simp only [substQExprMap, compileExpr, substExprMap_var, liftSubstMap]
      cases σ x <;> rfl
    | .app h args => by
      simp only [substQExprMap, compileExpr, substExprMap_app]
      rw [compileExprList_substMap σ args, compileExprList_eq_map]
    | .qapp m f args => by
      have hlen : (substQExprListMap σ args).length = args.length := by
        clear * -
        induction args with
        | nil => rfl
        | cons _ _ ih => simp [substQExprListMap, ih]
      simp only [substQExprMap, compileExpr, substExprMap_imp, stubDecl_substMap_lift,
        substExprMap_app, hlen]
      have hqb : (stubDecl (C := C) (V := V) m f args.length).queryBinders = [] := by
        simp [stubDecl]
      rw [hqb, SubstMap.removeVars_nil, compileExprList_substMap σ args, compileExprList_eq_map]
    | .imp d body => by
      simp only [substQExprMap, compileExpr, substExprMap_imp, compileDecl_queryBinders,
        liftSubstMap_removeVars, compileDecl_substMap σ d,
        compileExpr_substMap (SubstMap.removeVars d.queryBinders σ) body]
    | .top => by simp [substQExprMap, compileExpr]

  private theorem compileExprList_substMap (σ : SubstMap C V) :
      ∀ es : List (QExpr C V F Mod),
        compileExprList (substQExprListMap σ es) =
          (compileExprList es).map (substExprMap (liftSubstMap σ))
    | [] => rfl
    | e :: es => by
      simp only [substQExprListMap, compileExprList, List.map_cons,
        compileExpr_substMap σ e, compileExprList_substMap σ es]

  private theorem compileDecl_substMap (σ : SubstMap C V) :
      ∀ d : QDecl C V F Mod,
        compileDecl (substQDeclMap σ d) = substDeclMap (liftSubstMap σ) (compileDecl d)
    | .modImport _ => by simp [substQDeclMap, compileDecl]
    | .funcDef f params body => by
      simp only [substQDeclMap, compileDecl, substDeclMap_funcDef, vars_map_liftTerm,
        liftSubstMap_removeVars,
        compileExpr_substMap (SubstMap.removeVars (Term.vars params) σ) body]
    | .modQuery f args v m => by
      simp only [substQDeclMap, compileDecl, substDeclMap_modQuery, List.map_map]
      congr 1
      refine List.map_congr_left ?_
      intro t _
      exact liftTerm_substMap σ t
    | .conj d₁ d₂ => by
      simp only [substQDeclMap, compileDecl, substDeclMap_conj,
        compileDecl_substMap σ d₁, compileDecl_substMap σ d₂]
end

private theorem stubDecl_substTop_inl (v : V) (m : Mod) (f : F) (n : ℕ) :
    substDeclTop (Sum.inl v) (stubDecl (C := C) m f n) = some (stubDecl m f n) := by
  have hnotmem : Sum.inl v ∉ Term.vars (stubParams (C := C) (V := V) n) := by
    intro hmem
    rw [Term.mem_vars_iff] at hmem
    simp [stubParams] at hmem
  simp [stubDecl, stubBody, hnotmem]

mutual
  private theorem compileExpr_substTop (v : V) :
      ∀ qe : QExpr C V F Mod,
        (substQExprTop v qe).map compileExpr = substExprTop (.inl v) (compileExpr qe)
    | .const _ => by simp [substQExprTop, compileExpr]
    | .var x => by
      by_cases h : x = v <;> simp [substQExprTop, compileExpr, h]
    | .app h args => by
      simp only [substQExprTop, compileExpr, substExprTop_app]
      have hlist := compileExprList_substTop v args
      cases hq : substQExprListTop v args with
      | none =>
        rw [hq] at hlist
        simp [← hlist]
      | some args' =>
        rw [hq] at hlist
        simp [← hlist, compileExpr]
    | .qapp m f args => by
      have hqb : (stubDecl (C := C) (V := V) m f args.length).queryBinders = [] := by
        simp [stubDecl]
      simp only [substQExprTop, compileExpr, substExprTop_imp, stubDecl_substTop_inl,
        hqb, List.not_mem_nil, ↓reduceIte, substExprTop_app]
      have hlist := compileExprList_substTop v args
      cases hq : substQExprListTop v args with
      | none =>
        rw [hq] at hlist
        simp [← hlist]
      | some args' =>
        have hlen : args'.length = args.length := by
          clear * - hq
          induction args generalizing args' with
          | nil =>
            simp only [substQExprListTop, Option.some.injEq] at hq
            subst hq; rfl
          | cons e es ih =>
            simp only [substQExprListTop] at hq
            cases he : substQExprTop v e <;> cases hes : substQExprListTop v es <;>
              simp only [he, hes, Option.some.injEq, reduceCtorEq] at hq
            subst hq
            simp [ih _ hes]
        rw [hq] at hlist
        simp [← hlist, compileExpr, hlen]
    | .imp d body => by
      simp only [substQExprTop, compileExpr, substExprTop_imp]
      have hd := compileDecl_substTop v d
      cases hqd : substQDeclTop v d with
      | none =>
        rw [hqd] at hd
        simp [← hd]
      | some d' =>
        rw [hqd] at hd
        simp only [Option.map_some] at hd
        rw [← hd, compileDecl_queryBinders]
        have hmem : Sum.inl v ∈ d.queryBinders.map (Sum.inl (β := ℕ)) ↔ v ∈ d.queryBinders :=
          by simp
        by_cases hv : v ∈ d.queryBinders
        · have hv' : Sum.inl v ∈ d.queryBinders.map (Sum.inl (β := ℕ)) := hmem.mpr hv
          simp [hv, hv', compileExpr]
        · have hv' : Sum.inl v ∉ d.queryBinders.map (Sum.inl (β := ℕ)) := by
            simpa [hmem] using hv
          simp only [hv, ↓reduceIte, hv']
          have hb := compileExpr_substTop v body
          cases hqb : substQExprTop v body with
          | none => rw [hqb] at hb; simp [← hb]
          | some b' => rw [hqb] at hb; simp [← hb, compileExpr]
    | .top => by simp [substQExprTop, compileExpr]

  private theorem compileExprList_substTop (v : V) :
      ∀ es : List (QExpr C V F Mod),
        (substQExprListTop v es).map compileExprList =
          substExprListTop (.inl v) (compileExprList es)
    | [] => by simp [substQExprListTop, compileExprList]
    | e :: es => by
      simp only [substQExprListTop, compileExprList, substExprListTop_cons]
      have he := compileExpr_substTop v e
      have hes := compileExprList_substTop v es
      cases hqe : substQExprTop v e with
      | none => rw [hqe] at he; simp [← he]
      | some e' =>
        rw [hqe] at he
        cases hqes : substQExprListTop v es with
        | none => rw [hqes] at hes; simp [← he, ← hes]
        | some es' => rw [hqes] at hes; simp [← he, ← hes, compileExprList]

  private theorem compileDecl_substTop (v : V) :
      ∀ d : QDecl C V F Mod,
        (substQDeclTop v d).map compileDecl = substDeclTop (.inl v) (compileDecl d)
    | .modImport _ => by simp [substQDeclTop, compileDecl]
    | .funcDef f params body => by
      simp only [substQDeclTop, compileDecl, substDeclTop_funcDef, vars_map_liftTerm]
      have hmem : Sum.inl v ∈ (Term.vars params).map (Sum.inl (β := ℕ)) ↔ v ∈ Term.vars params :=
        by simp
      by_cases hv : v ∈ Term.vars params
      · have hv' : Sum.inl v ∈ (Term.vars params).map (Sum.inl (β := ℕ)) := hmem.mpr hv
        simp [hv, hv', compileDecl]
      · have hv' : Sum.inl v ∉ (Term.vars params).map (Sum.inl (β := ℕ)) := by
          simpa [hmem] using hv
        simp only [hv, ↓reduceIte, hv']
        have hb := compileExpr_substTop v body
        cases hqb : substQExprTop v body with
        | none => rw [hqb] at hb; simp [← hb]
        | some b' => rw [hqb] at hb; simp [← hb, compileDecl]
    | .modQuery f args resVar m => by
      simp only [substQDeclTop, compileDecl, substDeclTop_modQuery, vars_map_liftTerm]
      have hmem : Sum.inl v ∈ (Term.vars args).map (Sum.inl (β := ℕ)) ↔ v ∈ Term.vars args :=
        by simp
      by_cases hv : v ∈ Term.vars args
      · have hv' : Sum.inl v ∈ (Term.vars args).map (Sum.inl (β := ℕ)) := hmem.mpr hv
        simp [hv, hv']
      · have hv' : Sum.inl v ∉ (Term.vars args).map (Sum.inl (β := ℕ)) := by
          simpa [hmem] using hv
        simp [hv, hv', compileDecl]
    | .conj d₁ d₂ => by
      simp only [substQDeclTop, compileDecl, substDeclTop_conj]
      have h₁ := compileDecl_substTop v d₁
      have h₂ := compileDecl_substTop v d₂
      cases hq₁ : substQDeclTop v d₁ with
      | none => rw [hq₁] at h₁; simp [← h₁]
      | some d₁' =>
        rw [hq₁] at h₁
        cases hq₂ : substQDeclTop v d₂ with
        | none => rw [hq₂] at h₂; simp [← h₁, ← h₂]
        | some d₂' => rw [hq₂] at h₂; simp [← h₁, ← h₂, compileDecl]
end

private theorem compileExpr_substVal_eq (v : V) (w : Val C) (qe : QExpr C V F Mod) :
    (substQExprVal v w qe).map compileExpr = substExprVal (.inl v) w (compileExpr qe) := by
  cases w with
  | const c =>
    simp only [substQExprVal, substExprVal_const, Option.map_some, substExpr_eq_substExprMap]
    have hsingle : liftSubstMap (SubstMap.single v c) = SubstMap.single (Sum.inl v) c := by
      funext y
      cases y with
      | inl x =>
        by_cases h : x = v <;> simp [liftSubstMap, h]
      | inr n => simp [liftSubstMap]
    rw [← hsingle]
    exact congrArg some (compileExpr_substMap (SubstMap.single v c) qe)
  | top =>
    simp only [substQExprVal, substExprVal_top]
    exact compileExpr_substTop v qe

private theorem stub_matches_and_subst {m : Mod} {f : F} {cs : List C} :
    let σ := SubstMap.ofLists ((List.range cs.length).map (Sum.inr (α := V))) cs
    MatchesParams (stubParams (C := C) (V := V) cs.length) cs σ ∧
    substExprMap σ (stubBody m f cs.length) =
      .imp (.modQuery (.inl f) (Term.ofConsts cs) (.inr cs.length) m) (.var (.inr cs.length)) := by
  intro σ
  have hnodup : ((List.range cs.length).map (Sum.inr (α := V))).Nodup :=
    List.Nodup.map (fun _ _ h ↦ Sum.inr.inj h) List.nodup_range
  have hlen : ((List.range cs.length).map (Sum.inr (α := V))).length = cs.length := by simp
  have hmatch : MatchesParams (stubParams (C := C) (V := V) cs.length) cs σ := by
    have hm := matchesParams_ofLists_nodup (C := C) hnodup hlen
    have hpar : stubParams (C := C) (V := V) cs.length =
        ((List.range cs.length).map (Sum.inr (α := V))).map Term.var := by
      simp [stubParams, List.map_map]
    rw [hpar]
    exact hm
  refine ⟨hmatch, ?_⟩
  simp only [stubBody, substExprMap_imp, substDeclMap_modQuery, Decl.queryBinders_modQuery,
    substExprMap_var, SubstMap.removeVars_apply, List.mem_singleton, ↓reduceIte]
  congr 1
  congr 1
  have hfa := hmatch.forall₂
  have hmap_eq : ∀ {ts : List (Term C (V ⊕ ℕ))} {ds : List C},
      List.Forall₂ (fun t c ↦ Term.substMap σ t = .const c) ts ds →
      ts.map (Term.substMap σ) = Term.ofConsts ds := by
    intro ts ds h
    induction h with
    | nil => simp
    | cons hhd _ ih => simp [Term.ofConsts_cons, hhd, ih]
  exact hmap_eq hfa

/-- **Completeness of Qualified-Name Elimination**: every evaluation derivable in the
qualified-name language `QEval` is derivable after compiling away all qualified names via
`compileExpr` / `compileDecl` / `compileModEnv`. -/
theorem removeQualified_complete {M : QModEnv C V F Mod} {D : QDecl C V F Mod}
    {qe : QExpr C V F Mod} {K : Val C} (hq : QEval M D qe K) :
    Eval (compileModEnv M) (compileDecl D) (compileExpr qe) K := by
  exact @QEval.rec _ _ _ _ _ M
    (fun D₁ D h cs K _ ↦ Bc (compileModEnv M) (compileDecl D₁) (compileDecl D) (.inl h) cs K)
    (fun D qe K _ ↦ Eval (compileModEnv M) (compileDecl D) (compileExpr qe) K)
    (fun D es cs _ ↦ EvalArgs (compileModEnv M) (compileDecl D) (compileExprList es) cs)
    (by
      intro D h cs E K _ ih
      simpa only [compileDecl, map_liftTerm_ofConsts] using Bc.groundDef ih)
    (by intro _ _ _ _ _ _ _ ih; exact Bc.conjLeft ih)
    (by intro _ _ _ _ _ _ _ ih; exact Bc.conjRight ih)
    (by
      intro D h ts cs σ E K hmatch _ ih
      refine Bc.argPass (matchesParams_lift hmatch) ?_
      simpa only [compileDecl, map_liftTerm_ofConsts, compileExpr_substMap] using ih)
    (by intro _; exact Eval.top)
    (by intro _ _; exact Eval.const)
    (by
      intro D h cs K _ ih
      simpa only [compileExpr, compileExprList_eq_map, map_compileExpr_const] using
        Eval.appConst ih)
    (by
      intro D h es cs K _ _ iha ihc
      refine Eval.appEval iha ?_
      simpa only [compileExpr, compileExprList_eq_map, map_compileExpr_const] using ihc)
    (by
      intro D D_m m f es cs K hargs hm _ iha ihq
      have hlen : es.length = cs.length := by
        clear * - iha
        induction es generalizing cs with
        | nil => cases iha; rfl
        | cons e es ih =>
          cases iha with
          | cons _ htl => simp [ih htl]
      refine Eval.imp (Eval.appEval (evalArgs_mono iha (SubDefs.conj_left _ _)) ?_)
      refine Eval.appConst (Bc.conjRight ?_)
      have ⟨hsmatch, hssubst⟩ :=
        stub_matches_and_subst (C := C) (V := V) (m := m) (f := f) (cs := cs)
      rw [← hlen] at hsmatch hssubst
      refine Bc.argPass hsmatch (Bc.groundDef ?_)
      rw [hssubst]
      refine eval_modQuery_var_iff.mpr ⟨compileDecl D_m, ?_, ?_⟩
      · simp [compileModEnv, hm]
      · simpa only [compileExpr, compileExprList_eq_map, map_compileExpr_const] using ihq)
    (by intro _ _ _ _ _ ih; exact Eval.imp ih)
    (by
      intro D D₃ ctx m E K hm _ ih
      simpa only [compileExpr, compileDecl_fill, compileDecl] using
        Eval.modImport (D₃ := compileDecl D₃) (ctx := compileDeclCtx ctx)
          (by simp [compileModEnv, hm])
          (by simpa only [compileExpr, compileDecl_fill] using ih))
    (by
      intro D D_m ctx f ts v m w E E' K hm _ hsubst _ ihq ihc
      have hsubst' : substExprVal (.inl v) w (compileExpr E) = some (compileExpr E') := by
        rw [← compileExpr_substVal_eq, hsubst]; rfl
      have hq' : Eval (compileModEnv M) (compileDecl D_m)
          (.app (.inl f) ((ts.map liftTerm).map Term.toExpr)) w := by
        simpa only [compileExpr, compileExprList_eq_map, map_compileExpr_toQExpr] using ihq
      simpa only [compileExpr, compileDecl_fill, compileDecl, compileExpr_valToQExpr] using
        Eval.modQuery (ctx := compileDeclCtx ctx) (by simp [compileModEnv, hm]) hq' hsubst'
          (by simpa only [compileExpr, compileDecl_fill, compileDecl, compileExpr_valToQExpr]
            using ihc))
    (by intro _; exact EvalArgs.nil)
    (by intro _ _ _ _ _ _ _ ihe iha; exact EvalArgs.cons ihe iha)
    D qe K hq

/-- Four-shape target invariant for proving soundness of `compileExpr` by direct structural
induction on `Eval` / `Bc` / `EvalArgs`. -/
private def SoundEvalTarget (M : QModEnv C V F Mod)
    (D_tgt : Decl C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod)
    (E_tgt : Expr C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod) (K : Val C) : Prop :=
  (∀ D_src, StubExt D_src D_tgt →
    (∀ qe, E_tgt = compileExpr qe → QEval M D_src qe K) ∧
    (∀ m f es, E_tgt = .app (.inr (m, f, es.length)) (compileExprList es) →
      ∃ cs D_m, QEvalArgs M D_src es cs ∧ M m = some D_m ∧
        QEval M D_m (.app f (cs.map .const)) K)) ∧
  (∀ m f cs n,
    E_tgt = .imp (.modQuery (.inl f) (Term.ofConsts cs) (.inr n) m) (.var (.inr n)) →
    ∃ D_m, M m = some D_m ∧ QEval M D_m (.app f (cs.map .const)) K) ∧
  (∀ f ts w, E_tgt = .imp (.funcDef (.inl f) ts w.toExpr) w.toExpr → K = w)

private def SoundBcTarget (M : QModEnv C V F Mod)
    (D₁_tgt D_tgt : Decl C (V ⊕ ℕ) (F ⊕ (Mod × F × ℕ)) Mod)
    (h : F ⊕ (Mod × F × ℕ)) (cs : List C) (K : Val C) : Prop :=
  match h with
  | .inl f =>
    ∀ D_src, StubExt D_src D_tgt →
      (∀ ts E', (.inl f, ts, E') ∈ D₁_tgt.defs →
        (∃ qts qbody, (f, qts, qbody) ∈ D_src.defs ∧
          ts = qts.map liftTerm ∧ E' = compileExpr qbody) ∨
        (ts = Term.ofConsts cs ∧ ∃ qbody, E' = compileExpr qbody ∧
          (QEval M D_src qbody K → QBc M D_src D_src f cs K))) →
      QBc M D_src D_src f cs K
  | .inr (m, f, n) =>
    (∀ ts E', (.inr (m, f, n), ts, E') ∈ D₁_tgt.defs →
      (ts = stubParams n ∧ E' = stubBody m f n) ∨
      (ts = Term.ofConsts cs ∧
        E' = .imp (.modQuery (.inl f) (Term.ofConsts cs) (.inr n) m) (.var (.inr n)))) →
    ∃ D_m, M m = some D_m ∧ QEval M D_m (.app f (cs.map .const)) K

/-- **Soundness of Qualified-Name Elimination**: any evaluation of a compiled expression
`compileExpr qe` in the unqualified DI/MQ semantics reflects a valid derivation of `qe` in
the qualified-name semantics `QEval`. -/
theorem removeQualified_sound {M : QModEnv C V F Mod} {D : QDecl C V F Mod}
    {qe : QExpr C V F Mod} {K : Val C}
    (heval : Eval (compileModEnv M) (compileDecl D) (compileExpr qe) K) :
    QEval M D qe K := by
  have hmut := eval_mutual_ind (M := compileModEnv M)
    (SoundBcTarget M)
    (SoundEvalTarget M)
    (fun D_tgt es_tgt cs ↦ ∀ D_src, StubExt D_src D_tgt →
      ∀ es, es_tgt = compileExprList es → QEvalArgs M D_src es cs)
    (by
      -- Bc.groundDef
      intro D_tgt h cs E_tgt K _ ih
      cases h with
      | inl f =>
        intro D_src hExt hD₁
        rcases hD₁ (Term.ofConsts cs) E_tgt (by simp) with
          ⟨qts, qbody, hmem, hts, rfl⟩ | ⟨_, qbody, rfl, htoBc⟩
        · have hqts := map_liftTerm_eq_ofConsts hts
          subst hqts
          have hqe := (ih.1 D_src hExt).1 qbody rfl
          exact qbc_of_mem_defs hmem (matchesParams_ofConsts_self cs)
            (by rwa [substQExprMap_empty])
        · exact htoBc ((ih.1 D_src hExt).1 qbody rfl)
      | inr key =>
        rcases key with ⟨m, f, n⟩
        intro hD₁
        rcases hD₁ (Term.ofConsts cs) E_tgt (by simp) with ⟨hts, rfl⟩ | ⟨_, rfl⟩
        · cases n with
          | zero =>
            cases cs with
            | nil =>
              exact ih.2.1 m f [] 0 (by simp [stubBody, stubParams])
            | cons _ _ => simp [stubParams, Term.ofConsts_cons] at hts
          | succ n' =>
            cases cs with
            | nil => simp [stubParams] at hts
            | cons _ _ =>
              simp [stubParams, Term.ofConsts_cons, List.range_succ_eq_map] at hts
        · exact ih.2.1 m f cs n rfl)
    (by
      -- Bc.conjLeft
      intro Da Db D_tgt h cs K _ ih
      cases h with
      | inl f =>
        intro D_src hExt hD₁
        exact ih D_src hExt
          (fun ts E' hm ↦ hD₁ ts E' (by rw [Decl.defs_conj]; exact List.mem_append_left _ hm))
      | inr key =>
        rcases key with ⟨m, f, n⟩
        intro hD₁
        exact ih
          (fun ts E' hm ↦ hD₁ ts E' (by rw [Decl.defs_conj]; exact List.mem_append_left _ hm)))
    (by
      -- Bc.conjRight
      intro Da Db D_tgt h cs K _ ih
      cases h with
      | inl f =>
        intro D_src hExt hD₁
        exact ih D_src hExt
          (fun ts E' hm ↦ hD₁ ts E' (by rw [Decl.defs_conj]; exact List.mem_append_right _ hm))
      | inr key =>
        rcases key with ⟨m, f, n⟩
        intro hD₁
        exact ih
          (fun ts E' hm ↦ hD₁ ts E' (by rw [Decl.defs_conj]; exact List.mem_append_right _ hm)))
    (by
      -- Bc.argPass
      intro D_tgt h ts cs σ E_tgt K hmatch _ ih
      cases h with
      | inl f =>
        intro D_src hExt hD₁
        refine ih D_src hExt ?_
        intro ts' E'' hm
        simp only [Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨_, rfl, rfl⟩ := hm
        rcases hD₁ ts E_tgt (by simp) with
          ⟨qts, qbody, hmem, rfl, rfl⟩ | ⟨rfl, qbody, rfl, htoBc⟩
        · obtain ⟨σ_src, hmatch_src, rfl⟩ := matchesParams_unlift hmatch
          refine Or.inr ⟨rfl, substQExprMap σ_src qbody,
            (compileExpr_substMap σ_src qbody).symm, ?_⟩
          exact fun hqe ↦ qbc_of_mem_defs hmem hmatch_src hqe
        · obtain ⟨_, rfl⟩ := matchesParams_ofConsts_iff.mp hmatch
          exact Or.inr ⟨rfl, qbody, by simp, htoBc⟩
      | inr key =>
        rcases key with ⟨m, f, n⟩
        intro hD₁
        refine ih ?_
        intro ts' E'' hm
        simp only [Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨_, rfl, rfl⟩ := hm
        rcases hD₁ ts E_tgt (by simp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hlen : n = cs.length := by
            have := hmatch.length_eq
            simpa [stubParams] using this
          subst hlen
          have ⟨hsmatch, hssubst⟩ :=
            stub_matches_and_subst (C := C) (V := V) (m := m) (f := f) (cs := cs)
          have hσ := hmatch.unique hsmatch
          subst hσ
          exact Or.inr ⟨rfl, hssubst⟩
        · obtain ⟨_, rfl⟩ := matchesParams_ofConsts_iff.mp hmatch
          exact Or.inr ⟨rfl, substExprMap_empty _⟩)
    (by
      -- Eval.top
      intro D_tgt
      refine ⟨fun D_src _ ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro qe hqe
        cases qe <;> cases hqe
        exact QEval.top
      · intro _ _ _ h; cases h
      · intro _ _ _ _ h; cases h
      · intro _ _ _ h; cases h)
    (by
      -- Eval.const
      intro D_tgt c
      refine ⟨fun D_src _ ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro qe hqe
        cases qe with
        | const c' => cases hqe; exact QEval.const
        | var _ => cases hqe
        | app _ _ => cases hqe
        | qapp _ _ _ => cases hqe
        | imp _ _ => cases hqe
        | top => cases hqe
      · intro _ _ _ h; cases h
      · intro _ _ _ _ h; cases h
      · intro _ _ _ h; cases h)
    (by
      -- Eval.appConst
      intro D_tgt h cs K _ ih
      refine ⟨fun D_src hExt ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro qe hqe
        cases qe with
        | app f es =>
          simp only [compileExpr, compileExprList_eq_map, Expr.app.injEq] at hqe
          obtain ⟨rfl, hes⟩ := hqe
          have hes_const := compileExpr_injective_consts hes.symm
          subst hes_const
          exact QEval.appConst (ih D_src hExt (fun ts E' hm ↦ Or.inl (hExt.1 f ts E' hm)))
        | const _ => cases hqe
        | var _ => cases hqe
        | qapp _ _ _ => cases hqe
        | imp _ _ => cases hqe
        | top => cases hqe
      · intro m f es hes
        simp only [compileExprList_eq_map, Expr.app.injEq] at hes
        obtain ⟨rfl, hes'⟩ := hes
        have hes_const := compileExpr_injective_consts hes'.symm
        subst hes_const
        obtain ⟨D_m, hm, hqm⟩ := ih (fun ts E' hmem ↦ Or.inl (hExt.2 m f _ ts E' hmem))
        refine ⟨cs, D_m, ?_, hm, hqm⟩
        clear * -
        induction cs with
        | nil => exact QEvalArgs.nil
        | cons c cs ihc => exact QEvalArgs.cons QEval.const ihc
      · intro _ _ _ _ h; cases h
      · intro _ _ _ h; cases h)
    (by
      -- Eval.appEval
      intro D_tgt h es_tgt cs K _ iha _ ihc
      refine ⟨fun D_src hExt ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro qe hqe
        cases qe with
        | app f es =>
          simp only [compileExpr, Expr.app.injEq] at hqe
          obtain ⟨rfl, rfl⟩ := hqe
          have hargs := iha D_src hExt es rfl
          have hcall := (ihc.1 D_src hExt).1 (.app f (cs.map .const))
            (by rw [compileExpr, compileExprList_eq_map, map_compileExpr_const])
          exact QEval.appEval hargs hcall
        | const _ => cases hqe
        | var _ => cases hqe
        | qapp _ _ _ => cases hqe
        | imp _ _ => cases hqe
        | top => cases hqe
      · intro m f es hes
        simp only [Expr.app.injEq] at hes
        obtain ⟨rfl, rfl⟩ := hes
        have hargs := iha D_src hExt es rfl
        have hlen : es.length = cs.length := by
          clear * - hargs
          induction es generalizing cs with
          | nil => cases hargs; rfl
          | cons e es ih =>
            cases cs with
            | nil => cases hargs
            | cons c cs =>
              cases hargs with
              | cons _ htl => simp [ih htl]
        have hcall := (ihc.1 D_src hExt).2 m f (cs.map .const)
          (by rw [List.length_map, ← hlen, compileExprList_eq_map, map_compileExpr_const])
        obtain ⟨cs', D_m, hargs', hm, hqm⟩ := hcall
        have hcs_eq : cs = cs' := by
          clear * - hargs'
          induction cs generalizing cs' with
          | nil => cases hargs'; rfl
          | cons c cs ih =>
            cases cs' with
            | nil => cases hargs'
            | cons c' cs' =>
              cases hargs' with
              | cons hhd htl =>
                cases hhd
                exact congrArg₂ List.cons rfl (ih cs' htl)
        subst hcs_eq
        exact ⟨cs, D_m, hargs, hm, hqm⟩
      · intro _ _ _ _ h; cases h
      · intro _ _ _ h; cases h)
    (by
      -- Eval.imp
      intro D_tgt D₁ E_tgt K he ih
      refine ⟨fun D_src hExt ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro qe hqe
        cases qe with
        | imp qd qbody =>
          simp only [compileExpr, Expr.imp.injEq] at hqe
          obtain ⟨rfl, rfl⟩ := hqe
          exact QEval.imp ((ih.1 (.conj D_src qd) (stubExt_conj_compile hExt)).1 qbody rfl)
        | qapp m f es =>
          simp only [compileExpr, Expr.imp.injEq] at hqe
          obtain ⟨rfl, rfl⟩ := hqe
          obtain ⟨cs, D_m, hargs, hm, hqm⟩ :=
            (ih.1 D_src (stubExt_conj_stub hExt m f es.length)).2 m f es rfl
          exact QEval.qapp hargs hm hqm
        | const _ => cases hqe
        | var _ => cases hqe
        | app _ _ => cases hqe
        | top => cases hqe
      · intro _ _ _ h; cases h
      · intro m f cs n hmq
        cases hmq
        exact False.elim (not_eval_var he)
      · intro f ts w hval
        cases hval
        exact eval_val_iff.mp he)
    (by
      -- Eval.modImport
      intro D_tgt D₃ ctx m E_tgt K hm _ ih
      simp only [compileModEnv, Option.map_eq_some_iff] at hm
      obtain ⟨D_m, hm_src, rfl⟩ := hm
      refine ⟨fun D_src hExt ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro qe hqe
        cases qe with
        | imp qd qbody =>
          simp only [compileExpr, Expr.imp.injEq] at hqe
          obtain ⟨hdecl, rfl⟩ := hqe
          obtain ⟨qctx, rfl, rfl⟩ := compileDecl_fill_modImport_inv hdecl.symm
          have hrec := (ih.1 D_src hExt).1 (.imp (qctx.fill D_m) qbody)
            (by simp [compileExpr, compileDecl_fill])
          exact QEval.modImport hm_src hrec
        | qapp m' f es =>
          simp only [compileExpr, Expr.imp.injEq] at hqe
          have hnot := hqe.1
          cases ctx with
          | hole => rw [DeclCtx.fill_hole] at hnot; cases hnot
          | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hnot; cases hnot
          | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hnot; cases hnot
        | const _ => cases hqe
        | var _ => cases hqe
        | app _ _ => cases hqe
        | top => cases hqe
      · intro _ _ _ h; cases h
      · intro _ _ _ _ hmq
        injection hmq with hdecl _
        cases ctx with
        | hole => rw [DeclCtx.fill_hole] at hdecl; cases hdecl
        | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hdecl; cases hdecl
        | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hdecl; cases hdecl
      · intro _ _ _ hval
        injection hval with hdecl _
        cases ctx with
        | hole => rw [DeclCtx.fill_hole] at hdecl; cases hdecl
        | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hdecl; cases hdecl
        | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hdecl; cases hdecl)
    (by
      -- Eval.modQuery
      intro D_tgt D_m_tgt ctx g ts v m w E_tgt E' K hm _ ihq hsubst _ ihe
      simp only [compileModEnv, Option.map_eq_some_iff] at hm
      obtain ⟨D_m, hm_src, rfl⟩ := hm
      refine ⟨fun D_src hExt ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro qe hqe
        cases qe with
        | imp qd qbody =>
          simp only [compileExpr, Expr.imp.injEq] at hqe
          obtain ⟨hdecl, rfl⟩ := hqe
          obtain ⟨qctx, f, qts, qv, rfl, rfl, rfl, rfl, rfl⟩ :=
            compileDecl_fill_modQuery_inv hdecl.symm
          have hq_src := (ihq.1 D_m (stubExt_compile D_m)).1 (.app f (qts.map Term.toQExpr))
            (by rw [compileExpr, compileExprList_eq_map, map_compileExpr_toQExpr])
          rw [← compileExpr_substVal_eq] at hsubst
          simp only [Option.map_eq_some_iff] at hsubst
          obtain ⟨qbody', hqsubst, rfl⟩ := hsubst
          have hcont_src := (ihe.1 D_src hExt).1
            (.imp (qctx.fill (.funcDef f qts w.toQExpr)) qbody')
            (by simp [compileExpr, compileDecl_fill, compileDecl, compileExpr_valToQExpr])
          exact QEval.modQuery hm_src hq_src hqsubst hcont_src
        | qapp m' f es =>
          simp only [compileExpr, Expr.imp.injEq] at hqe
          have hnot := hqe.1
          cases ctx with
          | hole => rw [DeclCtx.fill_hole] at hnot; cases hnot
          | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hnot; cases hnot
          | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hnot; cases hnot
        | const _ => cases hqe
        | var _ => cases hqe
        | app _ _ => cases hqe
        | top => cases hqe
      · intro _ _ _ h; cases h
      · intro m' f cs n hmq
        injection hmq with hdecl hbody
        cases ctx with
        | hole =>
          rw [DeclCtx.fill_hole] at hdecl
          injection hdecl with hg hts hv hm_eq
          subst hg; subst hts; subst hv; subst hm_eq; subst hbody
          rw [substExprVal_var_self] at hsubst
          injection hsubst with hE'
          subst hE'
          rw [DeclCtx.fill_hole] at ihe
          have hKw : K = w := ihe.2.2 f (Term.ofConsts cs) w rfl
          subst hKw
          have hqm := (ihq.1 D_m (stubExt_compile D_m)).1 (.app f (cs.map .const))
            (by rw [compileExpr, compileExprList_eq_map, map_compileExpr_const,
              Term.map_toExpr_ofConsts])
          exact ⟨D_m, hm_src, hqm⟩
        | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hdecl; cases hdecl
        | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hdecl; cases hdecl
      · intro _ _ _ hval
        injection hval with hdecl _
        cases ctx with
        | hole => rw [DeclCtx.fill_hole] at hdecl; cases hdecl
        | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hdecl; cases hdecl
        | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hdecl; cases hdecl)
    (by
      -- EvalArgs.nil
      intro D_tgt D_src _ es hes
      cases es with
      | nil => exact QEvalArgs.nil
      | cons _ _ => cases hes)
    (by
      -- EvalArgs.cons
      intro D_tgt e c es_tgt cs _ ihe _ iha D_src hExt es hes
      cases es with
      | nil => cases hes
      | cons qe qes =>
        simp only [compileExprList, List.cons.injEq] at hes
        exact QEvalArgs.cons ((ihe.1 D_src hExt).1 qe hes.1) (iha D_src hExt qes hes.2))
  exact ((hmut.2.1 heval).1 D (stubExt_compile D)).1 qe rfl

/-- **Exact Semantic Equivalence of Qualified-Name Removal** (`main.tex`, Title & Section 1):
every qualified-name program `qe` evaluates to `K` in `(M, D)` if and only if its unqualified
compilation `compileExpr qe` (using DI and MQ declarations) evaluates to `K` in
`(compileModEnv M, compileDecl D)`. -/
theorem removeQualified_iff {M : QModEnv C V F Mod} {D : QDecl C V F Mod}
    {qe : QExpr C V F Mod} {K : Val C} :
    QEval M D qe K ↔ Eval (compileModEnv M) (compileDecl D) (compileExpr qe) K :=
  ⟨removeQualified_complete, removeQualified_sound⟩

/-- **MI-Based Elimination of a Single Qualified Call** (`main.tex`, Section 1 lines 369–386):
importing `/m` makes `f(c₁,…,cₙ)` locally derivable without qualified names whenever `f(c₁,…,cₙ)`
evaluates in module `m`. -/
theorem mi_eliminates_qualified_call {M : ModEnv C V F Mod} {D D_m : Decl C V F Mod}
    {m : Mod} {f : F} {cs : List C} {K : Val C}
    (hm : M m = some D_m) (hq : Eval M D_m (.app f (cs.map .const)) K) :
    Eval M D (.imp (.modImport m) (.app f (cs.map .const))) K :=
  Eval.modImport_single hm (Eval.imp (eval_mono hq (SubDefs.conj_right D D_m)))

end CompilerCommutation

end QualifiedEliminationCompiler

end Papers.arxiv_2210_03413
