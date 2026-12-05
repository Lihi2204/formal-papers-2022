module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Runge, Tabea Bordis, Alex Potanin,
   Thomas Thüm, Ina Schaefer, "Flexible Correct-by-Construction Programming", arXiv:2211.15261,
   https://arxiv.org/abs/2211.15261v2, DOI: https://doi.org/10.46298/lmcs-19(2:16)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Forall2
public import Mathlib.Logic.Relation

/-!
# TraitCbC Core Calculus: Syntax, Well-Formedness, Typing, and Reduction Semantics

Formalizes Sections 4.2.1--4.2.3 (`f:syntax`, `f:typing`, `f:reduction`) of Runge, Bordis,
Potanin, Thüm, and Schaefer (*Flexible Correct-by-Construction Programming*, `arXiv:2211.15261`,
LMCS 19(2:16), 2023).

## Main declarations

- `Papers.arxiv_2211_15261.TraitName`, `Papers.arxiv_2211_15261.ClassName`,
  `Papers.arxiv_2211_15261.DeclName`, `Papers.arxiv_2211_15261.MethodSpecPair`,
  `Papers.arxiv_2211_15261.MethodHeader`, `Papers.arxiv_2211_15261.TraitExprSyntax`,
  `Papers.arxiv_2211_15261.MethodDecl`, `Papers.arxiv_2211_15261.TraitBody`,
  `Papers.arxiv_2211_15261.TraitExpr`, `Papers.arxiv_2211_15261.Program`: abstract syntax of
  the `TraitCbC` core calculus (`f:syntax`).
- `Papers.arxiv_2211_15261.WellFormedHeader`, `Papers.arxiv_2211_15261.WellFormedBody`,
  `Papers.arxiv_2211_15261.WellFormedDecls`, `Papers.arxiv_2211_15261.WellFormedProgram`:
  well-formedness conditions prohibiting duplicate declarations, circular trait definitions,
  duplicate interface/method names, and reserved parameter names (`Section 4.2.1`).
- `Papers.arxiv_2211_15261.AssertionSyntax`, `Papers.arxiv_2211_15261.AssertionEntails`,
  `Papers.arxiv_2211_15261.AssertionLogic`: algebraic interface for the parametric specification
  and verification logic (`Section 4.2.2`).
- `Papers.arxiv_2211_15261.RefinesSpec`, `Papers.arxiv_2211_15261.RefinesMethod`,
  `Papers.arxiv_2211_15261.RefinesBody`, `Papers.arxiv_2211_15261.InstanceOf`: behavioral
  contract refinement and nominal/structural subtyping (`instanceof`).
- `Papers.arxiv_2211_15261.ExprHasTypeWith`, `Papers.arxiv_2211_15261.ExprHasTypeListWith`,
  `Papers.arxiv_2211_15261.ExprHasType`, `Papers.arxiv_2211_15261.ExprHasTypeList`,
  `Papers.arxiv_2211_15261.MethodOK`, `Papers.arxiv_2211_15261.BodyOK`,
  `Papers.arxiv_2211_15261.ProgramOK`: combined expression typing and modular verification rules
  (`f:typing`: `x`, `Method`, `New`, `Sub`, `MOK`, `AbsMOK`, `BodyTyped`).
- `Papers.arxiv_2211_15261.IsValue`, `Papers.arxiv_2211_15261.EvalCtx`,
  `Papers.arxiv_2211_15261.ReduceStep`, `Papers.arxiv_2211_15261.ReduceSteps`: small-step
  operational semantics (`f:reduction`: `Ctx`, `Mcall`, `Getter`).
-/

@[expose] public section

namespace Papers.arxiv_2211_15261

universe u

section SyntaxAndWellFormedness

/-- Identifier for a trait declaration `t`. -/
@[ext]
structure TraitName where
  /-- Underlying string name of the trait. -/
  val : String
  deriving DecidableEq, Repr

/-- Identifier for a class or interface declaration `C`. -/
@[ext]
structure ClassName where
  /-- Underlying string name of the class or interface. -/
  val : String
  deriving DecidableEq, Repr

/-- Declaration name `Name ::= t | C` in a `TraitCbC` program (`f:syntax`). -/
abbrev DeclName : Type := TraitName ⊕ ClassName

/-- Constructs a trait declaration name from a string. -/
def DeclName.trait (s : String) : DeclName := Sum.inl ⟨s⟩

/-- Constructs a class or interface declaration name from a string. -/
def DeclName.cls (s : String) : DeclName := Sum.inr ⟨s⟩

/-- Method identifier `m`. -/
abbrev MethodName : Type := String

/-- Variable identifier `x`. -/
abbrev VarName : Type := String

/-- Reserved receiver identifier `this`. -/
def thisVar : VarName := "this"

@[simp, grind =]
theorem thisVar_eq : thisVar = "this" :=
  rfl

/-- Reserved return-value identifier `result`. -/
def resultVar : VarName := "result"

@[simp, grind =]
theorem resultVar_eq : resultVar = "result" :=
  rfl

/-- Precondition--postcondition specification `S ::= Pre: P  Post: P` (`f:syntax`). -/
@[ext]
structure MethodSpecPair (Formula : Type u) where
  /-- Precondition assertion `Pre(S)`. -/
  pre : Formula
  /-- Postcondition assertion `Post(S)`. -/
  post : Formula
  deriving DecidableEq, Repr

/-- Typed formal method parameter `C x`. -/
@[ext]
structure ParamDecl where
  /-- Declared class/interface type `C` of the parameter. -/
  paramType : ClassName
  /-- Parameter variable name `x`. -/
  paramName : VarName
  deriving DecidableEq, Repr

/-- Method header `MH ::= S method C m(C₁ x₁ ... Cₙ xₙ)` (`f:syntax`). -/
@[ext]
structure MethodHeader (Formula : Type u) where
  /-- Contract specification `(Pre, Post)` of the method. -/
  spec : MethodSpecPair Formula
  /-- Return class/interface type `C`. -/
  retType : ClassName
  /-- Method name `m`. -/
  name : MethodName
  /-- Formal parameter declarations `C₁ x₁ ... Cₙ xₙ`. -/
  params : List ParamDecl
  deriving DecidableEq, Repr

/-- Parameter variable names of a method header. -/
def MethodHeader.paramNames {Formula : Type u} (mh : MethodHeader Formula) : List VarName :=
  mh.params.map ParamDecl.paramName

/-- Parameter types of a method header. -/
def MethodHeader.paramTypes {Formula : Type u} (mh : MethodHeader Formula) : List ClassName :=
  mh.params.map ParamDecl.paramType

/-- Whether a method header takes zero parameters (representing an abstract getter, Section 4.2.3).
-/
def MethodHeader.isGetter {Formula : Type u} (mh : MethodHeader Formula) : Bool :=
  mh.params.isEmpty

/-- Expressions `e ::= x | e.m(es) | new C(es)` of the `TraitCbC` core language (`f:syntax`). -/
inductive TraitExprSyntax : Type where
  /-- Variable reference `x` (including `this`). -/
  | var : VarName → TraitExprSyntax
  /-- Method invocation `e₀.m(e₁ ... eₙ)`. -/
  | methodCall : TraitExprSyntax → MethodName → List TraitExprSyntax → TraitExprSyntax
  /-- Object instantiation `new C(e₁ ... eₙ)`. -/
  | newObj : ClassName → List TraitExprSyntax → TraitExprSyntax

/-- Custom structural induction principle for `TraitExprSyntax` handling nested argument lists. -/
theorem TraitExprSyntax.recOn' (motive : TraitExprSyntax → Prop)
    (var : ∀ x, motive (.var x))
    (methodCall : ∀ recv m args, motive recv → (∀ a ∈ args, motive a) →
      motive (.methodCall recv m args))
    (newObj : ∀ cls args, (∀ a ∈ args, motive a) → motive (.newObj cls args)) :
    ∀ e : TraitExprSyntax, motive e :=
  @TraitExprSyntax.rec motive (fun es ↦ ∀ e ∈ es, motive e)
    var methodCall newObj
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun _ _ ihe ihes _ h ↦ by
      rcases List.mem_cons.1 h with rfl | hmem
      · exact ihe
      · exact ihes _ hmem)

mutual
  /-- Simultaneous variable substitution `e[xᵢ := sᵢ]` on `TraitExprSyntax`. -/
  def TraitExprSyntax.subst (σ : VarName → TraitExprSyntax) : TraitExprSyntax → TraitExprSyntax
    | .var x => σ x
    | .methodCall recv m args =>
        TraitExprSyntax.methodCall (recv.subst σ) m (TraitExprSyntax.listSubst σ args)
    | .newObj cls args => TraitExprSyntax.newObj cls (TraitExprSyntax.listSubst σ args)

  /-- Auxiliary simultaneous substitution on expression lists. -/
  def TraitExprSyntax.listSubst (σ : VarName → TraitExprSyntax) :
      List TraitExprSyntax → List TraitExprSyntax
    | [] => []
    | e :: es => e.subst σ :: TraitExprSyntax.listSubst σ es
end

private theorem TraitExprSyntax.listSubst_eq (σ : VarName → TraitExprSyntax)
    (es : List TraitExprSyntax) :
    TraitExprSyntax.listSubst σ es = es.map (TraitExprSyntax.subst σ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [TraitExprSyntax.listSubst, ih]

@[simp, grind =]
theorem TraitExprSyntax.subst_var (σ : VarName → TraitExprSyntax) (x : VarName) :
    (TraitExprSyntax.var x).subst σ = σ x :=
  rfl

@[simp, grind =]
theorem TraitExprSyntax.subst_methodCall (σ : VarName → TraitExprSyntax)
    (recv : TraitExprSyntax) (m : MethodName) (args : List TraitExprSyntax) :
    (TraitExprSyntax.methodCall recv m args).subst σ =
      .methodCall (recv.subst σ) m (args.map (TraitExprSyntax.subst σ)) :=
  congrArg (fun args' ↦ TraitExprSyntax.methodCall (recv.subst σ) m args')
    (TraitExprSyntax.listSubst_eq σ args)

@[simp, grind =]
theorem TraitExprSyntax.subst_newObj (σ : VarName → TraitExprSyntax)
    (cls : ClassName) (args : List TraitExprSyntax) :
    (TraitExprSyntax.newObj cls args).subst σ =
      .newObj cls (args.map (TraitExprSyntax.subst σ)) :=
  congrArg (fun args' ↦ TraitExprSyntax.newObj cls args')
    (TraitExprSyntax.listSubst_eq σ args)

/-- Builds a finite variable-substitution environment mapping `[(x₁, e₁), ..., (xₙ, eₙ)]`. -/
def substEnvOfPairs (pairs : List (VarName × TraitExprSyntax)) (x : VarName) : TraitExprSyntax :=
  match pairs.find? (fun p ↦ p.1 == x) with
  | some p => p.2
  | none => .var x

@[simp, grind =]
theorem substEnvOfPairs_nil (x : VarName) :
    substEnvOfPairs [] x = .var x :=
  rfl

@[simp, grind =]
theorem substEnvOfPairs_cons (p : VarName × TraitExprSyntax)
    (ps : List (VarName × TraitExprSyntax)) (x : VarName) :
    substEnvOfPairs (p :: ps) x =
      if p.1 == x then p.2 else substEnvOfPairs ps x := by
  simp only [substEnvOfPairs, List.find?]
  cases p.1 == x <;> rfl

/-- Method declaration `M ::= MH e?;` (`f:syntax`), either concrete (`some e`) or abstract
(`none`). -/
@[ext]
structure MethodDecl (Formula : Type u) where
  /-- Method header (specification, return type, name, parameters). -/
  header : MethodHeader Formula
  /-- Optional method body (`none` for abstract methods, `some e` for concrete methods). -/
  body : Option TraitExprSyntax

/-- Returns `true` when `m` is an abstract method declaration (`MH;`). -/
def MethodDecl.isAbstract {Formula : Type u} (m : MethodDecl Formula) : Bool :=
  m.body.isNone

/-- Returns `true` when `m` is a concrete method declaration (`MH e;`). -/
def MethodDecl.isConcrete {Formula : Type u} (m : MethodDecl Formula) : Bool :=
  m.body.isSome

/-- Strips the body from a method declaration (`def:bodyabs`). -/
def MethodDecl.toAbstract {Formula : Type u} (m : MethodDecl Formula) : MethodDecl Formula :=
  { header := m.header, body := none }

@[simp, grind =]
theorem MethodDecl.toAbstract_header {Formula : Type u} (m : MethodDecl Formula) :
    m.toAbstract.header = m.header :=
  rfl

@[simp, grind =]
theorem MethodDecl.toAbstract_body {Formula : Type u} (m : MethodDecl Formula) :
    m.toAbstract.body = none :=
  rfl

/-- Trait or class body `Body ::= {interface? [Cs] Ms}` (`f:syntax`). -/
@[ext]
structure TraitBody (Formula : Type u) where
  /-- Whether this body declares an interface (`interface`). -/
  isInterface : Bool
  /-- Implemented interface names `[Cs]`. -/
  interfaces : List ClassName
  /-- Declared methods `Ms`. -/
  methods : List (MethodDecl Formula)

/-- Domain `dom(Body)` of method names declared in `b`. -/
def TraitBody.dom {Formula : Type u} (b : TraitBody Formula) : List MethodName :=
  b.methods.map (fun m ↦ m.header.name)

@[simp, grind =]
theorem TraitBody.dom_def {Formula : Type u} (b : TraitBody Formula) :
    b.dom = b.methods.map (fun m ↦ m.header.name) :=
  rfl

/-- Looks up a method declaration by name `m` in `b`. -/
def TraitBody.lookupMethod? {Formula : Type u} (b : TraitBody Formula) (m : MethodName) :
    Option (MethodDecl Formula) :=
  b.methods.find? (fun d ↦ d.header.name == m)

/-- List `abs(Body)` of headers of all abstract methods in `b` (`Section 4.2.3`). -/
def TraitBody.absMethods {Formula : Type u} (b : TraitBody Formula) :
    List (MethodHeader Formula) :=
  b.methods.filterMap (fun d ↦ if d.body.isNone then some d.header else none)

/-- List `getters(Body)` of all abstract zero-argument getter headers in `b` (`f:typing`). -/
def TraitBody.getters {Formula : Type u} (b : TraitBody Formula) :
    List (MethodHeader Formula) :=
  b.absMethods.filter MethodHeader.isGetter

/-- Condition that every abstract method of `b` is a valid zero-argument getter (`DFlat`). -/
def TraitBody.allAbsAreGetters {Formula : Type u} (b : TraitBody Formula) : Prop :=
  ∀ mh ∈ b.absMethods, mh.isGetter = true

/-- Trait expression `E ::= Body | t | E + E | E[makeAbstract m]` (`f:syntax`). -/
inductive TraitExpr (Formula : Type u) : Type u where
  /-- Direct body definition `{interface? [Cs] Ms}`. -/
  | body : TraitBody Formula → TraitExpr Formula
  /-- Reference to a named trait `t`. -/
  | traitRef : TraitName → TraitExpr Formula
  /-- Symmetric composition `E₁ + E₂`. -/
  | comp : TraitExpr Formula → TraitExpr Formula → TraitExpr Formula
  /-- Method abstraction `E[makeAbstract m]`. -/
  | makeAbstract : TraitExpr Formula → MethodName → TraitExpr Formula

/-- Trait names directly referenced by a `TraitExpr`. -/
def TraitExpr.referencedTraits {Formula : Type u} : TraitExpr Formula → List TraitName
  | .body _ => []
  | .traitRef t => [t]
  | .comp e₁ e₂ => e₁.referencedTraits ++ e₂.referencedTraits
  | .makeAbstract e _ => e.referencedTraits

@[simp, grind =]
theorem TraitExpr.referencedTraits_body {Formula : Type u} (b : TraitBody Formula) :
    (TraitExpr.body b).referencedTraits = [] :=
  rfl

@[simp, grind =]
theorem TraitExpr.referencedTraits_traitRef {Formula : Type u} (t : TraitName) :
    (TraitExpr.traitRef t : TraitExpr Formula).referencedTraits = [t] :=
  rfl

@[simp, grind =]
theorem TraitExpr.referencedTraits_comp {Formula : Type u} (e₁ e₂ : TraitExpr Formula) :
    (TraitExpr.comp e₁ e₂).referencedTraits = e₁.referencedTraits ++ e₂.referencedTraits :=
  rfl

@[simp, grind =]
theorem TraitExpr.referencedTraits_makeAbstract {Formula : Type u}
    (e : TraitExpr Formula) (m : MethodName) :
    (TraitExpr.makeAbstract e m).referencedTraits = e.referencedTraits :=
  rfl

/-- Top-level declaration `D ::= Name = E` (`f:syntax`). -/
@[ext]
structure DeclItem (Formula : Type u) where
  /-- Declared trait or class name `Name`. -/
  name : DeclName
  /-- Defining trait expression `E`. -/
  expr : TraitExpr Formula

/-- Flattened declaration `D' ::= Name = Body` (`f:flattening`). -/
@[ext]
structure FlatDeclItem (Formula : Type u) where
  /-- Declared trait or class name `Name`. -/
  name : DeclName
  /-- Flattened body `Body`. -/
  body : TraitBody Formula

/-- Declaration table `Ds` mapping declaration names `Name` to flattened bodies `Body`. -/
abbrev DeclTable (Formula : Type u) : Type u := List (FlatDeclItem Formula)

/-- Looks up `Ds(Name)` in a flattened declaration table `Ds`. -/
def DeclTable.lookupBody? {Formula : Type u} (Ds : DeclTable Formula) (name : DeclName) :
    Option (TraitBody Formula) :=
  (Ds.find? (fun d ↦ d.name == name)).map FlatDeclItem.body

theorem DeclTable.lookupBody?_def {Formula : Type u} (Ds : DeclTable Formula) (name : DeclName) :
    Ds.lookupBody? name = (Ds.find? (fun d ↦ d.name == name)).map FlatDeclItem.body :=
  rfl

/-- Looks up method `m` in `Ds(C₀)` (`methods(C₀)` in `f:typing` and `f:reduction`). -/
def DeclTable.lookupMethod? {Formula : Type u} (Ds : DeclTable Formula) (C₀ : DeclName)
    (m : MethodName) : Option (MethodDecl Formula) :=
  (Ds.lookupBody? C₀).bind (fun b ↦ b.lookupMethod? m)

/-- Complete `TraitCbC` program `Prog ::= Ds e` (`f:syntax`). -/
@[ext]
structure Program (Formula : Type u) where
  /-- Sequence of trait and class declarations `Ds`. -/
  decls : List (DeclItem Formula)
  /-- Main entry expression `e`. -/
  main : TraitExprSyntax

/-- Well-formedness of a method header (`Section 4.2.1`, lines 859--860): parameter names are
pairwise distinct and neither `this` nor `result` appears as an explicit parameter. -/
def WellFormedHeader {Formula : Type u} (mh : MethodHeader Formula) : Prop :=
  mh.paramNames.Nodup ∧ thisVar ∉ mh.paramNames ∧ resultVar ∉ mh.paramNames

/-- Well-formedness of a `TraitBody` (`Section 4.2.1`, lines 857--858): implemented interfaces and
declared method names are unique, and every method header is well-formed. -/
def WellFormedBody {Formula : Type u} (b : TraitBody Formula) : Prop :=
  b.interfaces.Nodup ∧ b.dom.Nodup ∧ ∀ m ∈ b.methods, WellFormedHeader m.header

/-- All literal bodies occurring inside a `TraitExpr` are well-formed. -/
def TraitExpr.WellFormedBodies {Formula : Type u} : TraitExpr Formula → Prop
  | .body b => WellFormedBody b
  | .traitRef _ => True
  | .comp e₁ e₂ => e₁.WellFormedBodies ∧ e₂.WellFormedBodies
  | .makeAbstract e _ => e.WellFormedBodies

/-- Direct trait dependency relation `TraitDep decls t₂ t₁`: trait `t₁` references `t₂` in its
defining expression. -/
def TraitDep {Formula : Type u} (decls : List (DeclItem Formula)) (t₂ t₁ : TraitName) : Prop :=
  ∃ E, DeclItem.mk (Sum.inl t₁) E ∈ decls ∧ t₂ ∈ E.referencedTraits

/-- Well-formedness of declaration list `Ds` (`Section 4.2.1`, lines 852--856): unique
declaration names, acyclic trait definitions, and well-formed literal bodies. -/
def WellFormedDecls {Formula : Type u} (decls : List (DeclItem Formula)) : Prop :=
  (decls.map DeclItem.name).Nodup ∧
  WellFounded (TraitDep decls) ∧
  ∀ d ∈ decls, d.expr.WellFormedBodies

/-- Well-formedness of a complete `Program` (`Section 4.2.1`). -/
def WellFormedProgram {Formula : Type u} (P : Program Formula) : Prop :=
  WellFormedDecls P.decls

end SyntaxAndWellFormedness

section ParametricSpecificationLogic

/-- Syntactic operations of the parametric assertion language (`f:syntax`, `f:typing`): truth,
conjunction `&`, implication `==>`, dynamic type predicates `x : T`, variable equality `x = y`,
getter equality `x.f() = y`, and variable renaming `P[x := y]`. -/
class AssertionSyntax (Formula : Type u) where
  /-- Logical truth `true`. -/
  top : Formula
  /-- Conjunction `P & Q`. -/
  and : Formula → Formula → Formula
  /-- Implication `P ==> Q`. -/
  imp : Formula → Formula → Formula
  /-- Type predicate `v : T`. -/
  hasType : VarName → DeclName → Formula
  /-- Variable equality `v₁ = v₂`. -/
  varEq : VarName → VarName → Formula
  /-- Getter equality `v.m() = y`. -/
  getterEq : VarName → MethodName → VarName → Formula
  /-- Simultaneous variable renaming `P[ρ]`. -/
  rename : (VarName → VarName) → Formula → Formula
  /-- Program variables occurring in a formula. -/
  vars : Formula → List VarName

/-- Verification entailment judgment `verify Ds ⊢ P ⊨ Q` (`f:typing`) relative to a declaration
table `Ds`. -/
class AssertionEntails (Formula : Type u) where
  /-- Entailment `Ds ⊢ P ⊨ Q`. -/
  entails : DeclTable Formula → Formula → Formula → Prop

/-- Applies a finite list of variable renamings `[(x₁, y₁), ...]` to a variable name. -/
def applyRenamePairs (pairs : List (VarName × VarName)) (v : VarName) : VarName :=
  match pairs.find? (fun p ↦ p.1 == v) with
  | some p => p.2
  | none => v

/-- Single-variable substitution map `x ↦ y`. -/
def substOneVar (x y : VarName) (v : VarName) : VarName :=
  if v = x then y else v

/-- Renames both pre- and postconditions of a `MethodSpecPair` using `ρ`. -/
def renameSpec {Formula : Type u} [AssertionSyntax Formula] (ρ : VarName → VarName)
    (S : MethodSpecPair Formula) : MethodSpecPair Formula :=
  { pre := AssertionSyntax.rename ρ S.pre, post := AssertionSyntax.rename ρ S.post }

/-- Folds a list of formulas with conjunction `AssertionSyntax.and` and unit `top`. -/
def foldAnd {Formula : Type u} [AssertionSyntax Formula] : List Formula → Formula
  | [] => AssertionSyntax.top
  | f :: fs => AssertionSyntax.and f (foldAnd fs)

@[simp, grind =]
theorem foldAnd_nil {Formula : Type u} [AssertionSyntax Formula] :
    (foldAnd [] : Formula) = AssertionSyntax.top :=
  rfl

@[simp, grind =]
theorem foldAnd_cons {Formula : Type u} [AssertionSyntax Formula]
    (f : Formula) (fs : List Formula) :
    foldAnd (f :: fs) = AssertionSyntax.and f (foldAnd fs) :=
  rfl

/-- Behavioral contract refinement `S₁ ⊑ S₂` in `Ds`: `S₂` has a weaker precondition
(`Ds ⊢ S₁.pre ⊨ S₂.pre`) and a stronger postcondition (`Ds ⊢ S₂.post ⊨ S₁.post`)
(`def:mplus`). -/
def RefinesSpec {Formula : Type u} [AssertionEntails Formula] (Ds : DeclTable Formula)
    (S₁ S₂ : MethodSpecPair Formula) : Prop :=
  AssertionEntails.entails Ds S₁.pre S₂.pre ∧
  AssertionEntails.entails Ds S₂.post S₁.post

/-- Method-level refinement `m₁ ⊑ m₂` in `Ds`: identical method name, return type, and aligned
formal parameter list (`m₁.header.params = m₂.header.params`, matching the uniform parameter naming
assumed in `def:mplus`'s unrenamed `Pre(S') ⊨ Pre(S)` and `Post(S) ⊨ Post(S')` checks) together
with `RefinesSpec Ds m₁.header.spec m₂.header.spec`. -/
def RefinesMethod {Formula : Type u} [AssertionEntails Formula] (Ds : DeclTable Formula)
    (m₁ m₂ : MethodDecl Formula) : Prop :=
  m₁.header.name = m₂.header.name ∧
  m₁.header.retType = m₂.header.retType ∧
  m₁.header.params = m₂.header.params ∧
  RefinesSpec Ds m₁.header.spec m₂.header.spec

/-- Body-level refinement `b₂ ⊑ b₁` (`b₂` refines `b₁`) in `Ds`: `b₂` implements every interface
of `b₁` and every method of `b₁` appears in `b₂` with a refining contract. -/
def RefinesBody {Formula : Type u} [AssertionEntails Formula] (Ds : DeclTable Formula)
    (b₂ b₁ : TraitBody Formula) : Prop :=
  (∀ c ∈ b₁.interfaces, c ∈ b₂.interfaces) ∧
  ∀ m₁ ∈ b₁.methods, ∃ m₂ ∈ b₂.methods, RefinesMethod Ds m₁ m₂

/-- Subtyping relation `T₁ instanceof T₂` (`Sub` in `f:typing`), generated by reflexivity,
transitivity, implemented interfaces `C ∈ Ds(T).interfaces`, and behavioral body refinement
`RefinesBody Ds Ds(T₁) Ds(T₂)`. -/
inductive InstanceOf {Formula : Type u} [AssertionEntails Formula] (Ds : DeclTable Formula) :
    DeclName → DeclName → Prop where
  /-- Reflexivity `T instanceof T`. -/
  | refl (T : DeclName) : InstanceOf Ds T T
  /-- Transitivity of `instanceof`. -/
  | trans {T₁ T₂ T₃ : DeclName} :
      InstanceOf Ds T₁ T₂ → InstanceOf Ds T₂ T₃ → InstanceOf Ds T₁ T₃
  /-- Interface implementation `T instanceof C` when `C ∈ Ds(T).interfaces`. -/
  | iface {T : DeclName} {b : TraitBody Formula} {C : ClassName} :
      Ds.lookupBody? T = some b → C ∈ b.interfaces → InstanceOf Ds T (Sum.inr C)
  /-- Behavioral refinement `T₁ instanceof T₂` when `Ds(T₁)` refines `Ds(T₂)`. -/
  | refine {T₁ T₂ : DeclName} {b₁ b₂ : TraitBody Formula} :
      Ds.lookupBody? T₁ = some b₁ → Ds.lookupBody? T₂ = some b₂ →
      RefinesBody Ds b₁ b₂ → InstanceOf Ds T₁ T₂

/-- Complete axioms of the parametric specification and verification logic (`Section 4.2.2` and
`Section 4.2.5`): intuitionistic/sequent conjunction and implication, variable-renaming
homomorphism, free-variable occurrence laws, and subtyping monotonicity for `hasType`. -/
class AssertionLogic (Formula : Type u) extends
    AssertionSyntax Formula, AssertionEntails Formula where
  /-- Reflexivity of entailment `Ds ⊢ P ⊨ P`. -/
  entails_refl (Ds : DeclTable Formula) (P : Formula) : entails Ds P P
  /-- Transitivity (cut) of entailment. -/
  entails_trans {Ds : DeclTable Formula} {P Q R : Formula} :
    entails Ds P Q → entails Ds Q R → entails Ds P R
  /-- Top introduction `Ds ⊢ P ⊨ top`. -/
  entails_top (Ds : DeclTable Formula) (P : Formula) : entails Ds P top
  /-- Conjunction introduction. -/
  entails_and_intro {Ds : DeclTable Formula} {P Q R : Formula} :
    entails Ds P Q → entails Ds P R → entails Ds P (and Q R)
  /-- Left conjunction projection. -/
  entails_and_left (Ds : DeclTable Formula) (P Q : Formula) : entails Ds (and P Q) P
  /-- Right conjunction projection. -/
  entails_and_right (Ds : DeclTable Formula) (P Q : Formula) : entails Ds (and P Q) Q
  /-- Deduction/residuation adjunction for implication. -/
  entails_imp_iff (Ds : DeclTable Formula) (P Q R : Formula) :
    entails Ds (and P Q) R ↔ entails Ds P (imp Q R)
  /-- Renaming preserves `top`. -/
  rename_top (ρ : VarName → VarName) : rename ρ top = top
  /-- Renaming distributes over `and`. -/
  rename_and (ρ : VarName → VarName) (P Q : Formula) :
    rename ρ (and P Q) = and (rename ρ P) (rename ρ Q)
  /-- Renaming distributes over `imp`. -/
  rename_imp (ρ : VarName → VarName) (P Q : Formula) :
    rename ρ (imp P Q) = imp (rename ρ P) (rename ρ Q)
  /-- Renaming distributes over `hasType`. -/
  rename_hasType (ρ : VarName → VarName) (v : VarName) (T : DeclName) :
    rename ρ (hasType v T) = hasType (ρ v) T
  /-- Renaming distributes over `varEq`. -/
  rename_varEq (ρ : VarName → VarName) (v₁ v₂ : VarName) :
    rename ρ (varEq v₁ v₂) = varEq (ρ v₁) (ρ v₂)
  /-- Renaming distributes over `getterEq`. -/
  rename_getterEq (ρ : VarName → VarName) (v : VarName) (m : MethodName) (y : VarName) :
    rename ρ (getterEq v m y) = getterEq (ρ v) m (ρ y)
  /-- Entailment is closed under variable renaming. -/
  entails_rename {Ds : DeclTable Formula} (ρ : VarName → VarName) {P Q : Formula} :
    entails Ds P Q → entails Ds (rename ρ P) (rename ρ Q)
  /-- Subtyping `InstanceOf Ds T₁ T₂` implies type-predicate entailment `v : T₁ ⊨ v : T₂`. -/
  entails_hasType_of_instanceOf {Ds : DeclTable Formula} {T₁ T₂ : DeclName} {v : VarName} :
    InstanceOf Ds T₁ T₂ → entails Ds (hasType v T₁) (hasType v T₂)
  /-- No program variable occurs in `top`. -/
  vars_top (w : VarName) : w ∉ vars top
  /-- Program variables of `and P Q` are those of `P` or `Q`. -/
  vars_and (P Q : Formula) (w : VarName) : w ∈ vars (and P Q) ↔ w ∈ vars P ∨ w ∈ vars Q
  /-- Program variables of `imp P Q` are those of `P` or `Q`. -/
  vars_imp (P Q : Formula) (w : VarName) : w ∈ vars (imp P Q) ↔ w ∈ vars P ∨ w ∈ vars Q
  /-- Program variables of `hasType v T` consist solely of `v`. -/
  vars_hasType (v : VarName) (T : DeclName) (w : VarName) : w ∈ vars (hasType v T) ↔ w = v
  /-- Program variables of `varEq v₁ v₂` consist of `v₁` and `v₂`. -/
  vars_varEq (v₁ v₂ : VarName) (w : VarName) : w ∈ vars (varEq v₁ v₂) ↔ w = v₁ ∨ w = v₂
  /-- Program variables of `getterEq v m y` consist of `v` and `y`. -/
  vars_getterEq (v : VarName) (m : MethodName) (y : VarName) (w : VarName) :
    w ∈ vars (getterEq v m y) ↔ w = v ∨ w = y
  /-- Variable occurrences in `rename ρ P` are the image of `vars P` under `ρ`. -/
  vars_rename (ρ : VarName → VarName) (P : Formula) (w : VarName) :
    w ∈ vars (rename ρ P) ↔ ∃ u ∈ vars P, ρ u = w

section LogicDerivedLemmas

variable {Formula : Type u} [AssertionLogic Formula]

/-- Monotonicity of `AssertionSyntax.and` in both arguments. -/
theorem entails_and_mono {Ds : DeclTable Formula} {P₁ P₂ Q₁ Q₂ : Formula}
    (hp : AssertionEntails.entails Ds P₁ P₂) (hq : AssertionEntails.entails Ds Q₁ Q₂) :
    AssertionEntails.entails Ds (AssertionSyntax.and P₁ Q₁) (AssertionSyntax.and P₂ Q₂) :=
  AssertionLogic.entails_and_intro
    (AssertionLogic.entails_trans (AssertionLogic.entails_and_left Ds P₁ Q₁) hp)
    (AssertionLogic.entails_trans (AssertionLogic.entails_and_right Ds P₁ Q₁) hq)

/-- Contravariant-covariant monotonicity of `AssertionSyntax.imp`: if `A₁ ⊨ A₂` and `B₂ ⊨ B₁`,
then `(A₂ ==> B₂) ⊨ (A₁ ==> B₁)`. -/
theorem entails_imp_mono {Ds : DeclTable Formula} {A₁ A₂ B₁ B₂ : Formula}
    (ha : AssertionEntails.entails Ds A₁ A₂) (hb : AssertionEntails.entails Ds B₂ B₁) :
    AssertionEntails.entails Ds (AssertionSyntax.imp A₂ B₂) (AssertionSyntax.imp A₁ B₁) := by
  rw [← AssertionLogic.entails_imp_iff]
  have hmp : AssertionEntails.entails Ds
      (AssertionSyntax.and (AssertionSyntax.imp A₂ B₂) A₂) B₂ :=
    (AssertionLogic.entails_imp_iff Ds (AssertionSyntax.imp A₂ B₂) A₂ B₂).2
      (AssertionLogic.entails_refl Ds _)
  exact AssertionLogic.entails_trans
    (entails_and_mono (AssertionLogic.entails_refl Ds _) ha)
    (AssertionLogic.entails_trans hmp hb)

/-- Pointwise verification entailment `Ds ⊢ Pᵢ ⊨ Qᵢ` across two lists of assertions. -/
inductive PointwiseEntails {Formula : Type u} [AssertionEntails Formula]
    (Ds : DeclTable Formula) : List Formula → List Formula → Prop where
  /-- Empty assertion lists entail each other. -/
  | nil : PointwiseEntails Ds [] []
  /-- Cons preserves pointwise entailment. -/
  | cons {P Q : Formula} {Ps Qs : List Formula} :
      AssertionEntails.entails Ds P Q →
      PointwiseEntails Ds Ps Qs →
      PointwiseEntails Ds (P :: Ps) (Q :: Qs)

/-- Pointwise entailment over lists is preserved by `foldAnd`. -/
theorem entails_foldAnd_of_pointwise {Ds : DeclTable Formula} {Ps Qs : List Formula}
    (h : PointwiseEntails Ds Ps Qs) :
    AssertionEntails.entails Ds (foldAnd Ps) (foldAnd Qs) := by
  induction h with
  | nil => exact AssertionLogic.entails_refl Ds _
  | cons hhead _ ih => exact entails_and_mono hhead ih

/-- Preserves `w ∉ AssertionSyntax.vars Q` across pointwise variable-set equivalence `Forall₂`. -/
theorem not_mem_vars_forall_of_forall₂ {Ps Qs : List Formula}
    (hvars : List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
      Qs Ps)
    {v : VarName} (h : ∀ P ∈ Ps, v ∉ AssertionSyntax.vars P) :
    ∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q := by
  induction hvars with
  | nil => intro _ hm; cases hm
  | cons hhead _ ih =>
      intro Q hQ
      rcases List.mem_cons.1 hQ with rfl | htail
      · intro hv
        exact h _ List.mem_cons_self ((hhead v).1 hv)
      · exact ih (fun P hP ↦ h P (List.mem_cons_of_mem _ hP)) Q htail

/-- Variable occurrence congruence for `foldAnd` under pointwise variable-set equivalence. -/
theorem vars_foldAnd_congr :
    ∀ {Qs Ps : List Formula},
      List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
        Qs Ps →
      ∀ w, w ∈ AssertionSyntax.vars (foldAnd Qs) ↔ w ∈ AssertionSyntax.vars (foldAnd Ps)
  | [], [], .nil, _ => Iff.rfl
  | _ :: _, _ :: _, .cons hhead hrest, w => by
      simp only [foldAnd_cons, AssertionLogic.vars_and]
      exact or_congr (hhead w) (vars_foldAnd_congr hrest w)

end LogicDerivedLemmas

end ParametricSpecificationLogic

section TypingAndVerificationRules

/-- Typing context `Γ ::= x₁ : C₁ ... xₙ : Cₙ` (`f:syntax`, `f:typing`). -/
abbrev TypeEnv : Type := List (VarName × DeclName)

/-- Looks up variable `x` in typing context `Γ`. -/
def TypeEnv.lookup? (Γ : TypeEnv) (x : VarName) : Option DeclName :=
  (Γ.find? (fun p ↦ p.1 == x)).map Prod.snd

theorem TypeEnv.lookup?_def (Γ : TypeEnv) (x : VarName) :
    Γ.lookup? x = (Γ.find? (fun p ↦ p.1 == x)).map Prod.snd :=
  rfl

/-- List of variable names bound in `Γ`. -/
def TypeEnv.vars (Γ : TypeEnv) : List VarName :=
  Γ.map Prod.fst

/-- Encodes typing context `Γ` as a conjunction of `v : T` assertions (`MOK`, line 990). -/
def TypeEnv.toFormula {Formula : Type u} [AssertionSyntax Formula] (Γ : TypeEnv) : Formula :=
  foldAnd (Γ.map (fun p ↦ AssertionSyntax.hasType p.1 p.2))

theorem TypeEnv.toFormula_def {Formula : Type u} [AssertionSyntax Formula] (Γ : TypeEnv) :
    (Γ.toFormula : Formula) = foldAnd (Γ.map (fun p ↦ AssertionSyntax.hasType p.1 p.2)) :=
  rfl

/-- Constructs method verification typing context `Γ = this : Name, x₁ : C₁, ..., xₙ : Cₙ`
(`MOK`, line 988). -/
def methodTypeEnv {Formula : Type u} (name : DeclName) (mh : MethodHeader Formula) : TypeEnv :=
  (thisVar, name) :: mh.params.map (fun p ↦ (p.paramName, Sum.inr p.paramType))

theorem methodTypeEnv_def {Formula : Type u} (name : DeclName) (mh : MethodHeader Formula) :
    methodTypeEnv name mh =
      (thisVar, name) :: mh.params.map (fun p ↦ (p.paramName, Sum.inr p.paramType)) :=
  rfl

/-- Variable renaming `S[this := x'₀, x₁ := x'₁, ..., xₙ := x'ₙ]` for rule `Method` (line 958).
-/
def callRenameMap (x₀ : VarName) (params : List ParamDecl) (xs : List VarName) (v : VarName) :
    VarName :=
  if v = thisVar then x₀
  else applyRenamePairs (List.zip (params.map ParamDecl.paramName) xs) v

/-- Helper pairing each accumulated argument knowledge formula `Pᵢ` with its fresh variable `x'ᵢ`
(`Pᵢ[result := x'ᵢ]`, line 959). -/
def renameArgKnowledge {Formula : Type u} [AssertionSyntax Formula]
    (Ps : List Formula) (xs : List VarName) : List Formula :=
  List.zipWith (fun P x' ↦ AssertionSyntax.rename (substOneVar resultVar x') P) Ps xs

/-- Knowledge formula `P` produced by typing rule `Method` (`f:typing`, line 959). -/
def methodCallKnowledge {Formula : Type u} [AssertionSyntax Formula]
    (decl : MethodDecl Formula) (P₀ : Formula) (Ps : List Formula)
    (x'₀ : VarName) (xs' : List VarName) : Formula :=
  let S' := renameSpec (callRenameMap x'₀ decl.header.params xs') decl.header.spec
  AssertionSyntax.and
    (AssertionSyntax.hasType resultVar (Sum.inr decl.header.retType))
    (AssertionSyntax.and
      (AssertionSyntax.rename (substOneVar resultVar x'₀) P₀)
      (AssertionSyntax.and
        (foldAnd (renameArgKnowledge Ps xs'))
        (AssertionSyntax.imp S'.pre S'.post)))

/-- Verification obligation `P'` produced by typing rule `Method` (`f:typing`, line 961). -/
def methodCallObligation {Formula : Type u} [AssertionSyntax Formula]
    (decl : MethodDecl Formula) (P'₀ : Formula) (P's : List Formula)
    (x'₀ : VarName) (xs' : List VarName) : Formula :=
  let S' := renameSpec (callRenameMap x'₀ decl.header.params xs') decl.header.spec
  AssertionSyntax.and P'₀ (AssertionSyntax.and (foldAnd P's) S'.pre)

/-- Helper constructing the constructor knowledge conjuncts
`P''ᵢ = (Pᵢ[result := x'ᵢ] & (Pre(S'ᵢ) ==> result.xᵢ() = x'ᵢ))` for rule `New` (line 972). -/
def newConstructorKnowledge {Formula : Type u} [AssertionSyntax Formula]
    (getters : List (MethodHeader Formula)) (Ps : List Formula) (xs : List VarName) :
    List Formula :=
  match getters, Ps, xs with
  | g :: gs, P :: ps, x' :: xs' =>
      let S' := renameSpec (substOneVar thisVar resultVar) g.spec
      let item := AssertionSyntax.and
        (AssertionSyntax.rename (substOneVar resultVar x') P)
        (AssertionSyntax.imp S'.pre (AssertionSyntax.getterEq resultVar g.name x'))
      item :: newConstructorKnowledge gs ps xs'
  | _, _, _ => []

/-- Helper constructing the constructor obligation conjuncts `Pre(S'ᵢ)` for rule `New`
(line 975). -/
def newConstructorObligations {Formula : Type u} [AssertionSyntax Formula]
    (getters : List (MethodHeader Formula)) : List Formula :=
  getters.map (fun g ↦ AssertionSyntax.rename (substOneVar thisVar resultVar) g.spec.pre)

/-- Knowledge formula `P` produced by typing rule `New` (`f:typing`, line 973). -/
def newObjKnowledge {Formula : Type u} [AssertionSyntax Formula]
    (C : ClassName) (getters : List (MethodHeader Formula))
    (Ps : List Formula) (xs' : List VarName) : Formula :=
  AssertionSyntax.and
    (AssertionSyntax.hasType resultVar (Sum.inr C))
    (foldAnd (newConstructorKnowledge getters Ps xs'))

/-- Verification obligation `P'` produced by typing rule `New` (`f:typing`, line 975). -/
def newObjObligation {Formula : Type u} [AssertionSyntax Formula]
    (getters : List (MethodHeader Formula)) (P's : List Formula) : Formula :=
  AssertionSyntax.and (foldAnd P's) (foldAnd (newConstructorObligations getters))

section FreshnessCongruence

variable {Formula : Type u} [AssertionLogic Formula]

private theorem vars_rename_congr (ρ : VarName → VarName) {Q P : Formula}
    (h : ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P) (w : VarName) :
    w ∈ AssertionSyntax.vars (AssertionSyntax.rename ρ Q) ↔
      w ∈ AssertionSyntax.vars (AssertionSyntax.rename ρ P) := by
  simp only [AssertionLogic.vars_rename]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (h u).1 hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (h u).2 hu, rfl⟩

private theorem vars_foldAnd_renameArgKnowledge_congr :
    ∀ {Qs Ps : List Formula} (xs : List VarName),
      List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
        Qs Ps →
      ∀ w, w ∈ AssertionSyntax.vars (foldAnd (renameArgKnowledge Qs xs)) ↔
        w ∈ AssertionSyntax.vars (foldAnd (renameArgKnowledge Ps xs))
  | [], [], _, .nil, _ => Iff.rfl
  | _ :: _, _ :: _, [], .cons _ _, _ => Iff.rfl
  | _ :: _, _ :: _, x' :: xs, .cons hhead hrest, w => by
      simp only [renameArgKnowledge, List.zipWith_cons_cons, foldAnd_cons,
        AssertionLogic.vars_and]
      exact or_congr (vars_rename_congr (substOneVar resultVar x') hhead w)
        (vars_foldAnd_renameArgKnowledge_congr xs hrest w)

/-- Variable occurrence congruence for `methodCallKnowledge`. -/
theorem vars_methodCallKnowledge_congr (decl : MethodDecl Formula)
    {Q₀ P₀ : Formula} {Qs Ps : List Formula} (x'₀ : VarName) (xs' : List VarName)
    (h₀ : ∀ w, w ∈ AssertionSyntax.vars Q₀ ↔ w ∈ AssertionSyntax.vars P₀)
    (hs : List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
      Qs Ps)
    (w : VarName) :
    w ∈ AssertionSyntax.vars (methodCallKnowledge decl Q₀ Qs x'₀ xs') ↔
      w ∈ AssertionSyntax.vars (methodCallKnowledge decl P₀ Ps x'₀ xs') := by
  simp only [methodCallKnowledge, AssertionLogic.vars_and]
  exact or_congr Iff.rfl (or_congr (vars_rename_congr (substOneVar resultVar x'₀) h₀ w)
    (or_congr (vars_foldAnd_renameArgKnowledge_congr xs' hs w) Iff.rfl))

/-- Variable occurrence congruence for `methodCallObligation`. -/
theorem vars_methodCallObligation_congr (decl : MethodDecl Formula)
    {Q'₀ P'₀ : Formula} {Q's P's : List Formula} (x'₀ : VarName) (xs' : List VarName)
    (h₀ : ∀ w, w ∈ AssertionSyntax.vars Q'₀ ↔ w ∈ AssertionSyntax.vars P'₀)
    (hs : List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
      Q's P's)
    (w : VarName) :
    w ∈ AssertionSyntax.vars (methodCallObligation decl Q'₀ Q's x'₀ xs') ↔
      w ∈ AssertionSyntax.vars (methodCallObligation decl P'₀ P's x'₀ xs') := by
  simp only [methodCallObligation, AssertionLogic.vars_and]
  exact or_congr (h₀ w) (or_congr (vars_foldAnd_congr hs w) Iff.rfl)

private theorem vars_foldAnd_newConstructorKnowledge_congr :
    ∀ (getters : List (MethodHeader Formula)) {Qs Ps : List Formula} (xs : List VarName),
      List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
        Qs Ps →
      ∀ w, w ∈ AssertionSyntax.vars (foldAnd (newConstructorKnowledge getters Qs xs)) ↔
        w ∈ AssertionSyntax.vars (foldAnd (newConstructorKnowledge getters Ps xs))
  | [], _, _, _, _, _ => Iff.rfl
  | _ :: _, [], [], _, .nil, _ => Iff.rfl
  | _ :: _, _ :: _, _ :: _, [], .cons _ _, _ => Iff.rfl
  | g :: gs, _ :: _, _ :: _, x' :: xs, .cons hhead hrest, w => by
      simp only [newConstructorKnowledge, foldAnd_cons, AssertionLogic.vars_and]
      exact or_congr (or_congr (vars_rename_congr (substOneVar resultVar x') hhead w) Iff.rfl)
        (vars_foldAnd_newConstructorKnowledge_congr gs xs hrest w)

/-- Variable occurrence congruence for `newObjKnowledge`. -/
theorem vars_newObjKnowledge_congr (C : ClassName) (getters : List (MethodHeader Formula))
    {Qs Ps : List Formula} (xs' : List VarName)
    (hs : List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
      Qs Ps)
    (w : VarName) :
    w ∈ AssertionSyntax.vars (newObjKnowledge C getters Qs xs') ↔
      w ∈ AssertionSyntax.vars (newObjKnowledge C getters Ps xs') := by
  simp only [newObjKnowledge, AssertionLogic.vars_and]
  exact or_congr Iff.rfl (vars_foldAnd_newConstructorKnowledge_congr getters xs' hs w)

/-- Variable occurrence congruence for `newObjObligation`. -/
theorem vars_newObjObligation_congr (getters : List (MethodHeader Formula))
    {Q's P's : List Formula}
    (hs : List.Forall₂ (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
      Q's P's)
    (w : VarName) :
    w ∈ AssertionSyntax.vars (newObjObligation getters Q's) ↔
      w ∈ AssertionSyntax.vars (newObjObligation getters P's) := by
  simp only [newObjObligation, AssertionLogic.vars_and]
  exact or_congr (vars_foldAnd_congr hs w) Iff.rfl

end FreshnessCongruence

mutual
  /-- Combined expression typing and proof-obligation generation judgment
  `Γ ⊢ e : C ⊣ P ⊨ P'` (`f:typing`: rules `x`, `Method`, `New`, `Sub`) tracking the list
  `fresh` of all fresh variables allocated within sub-derivations and enforcing mutual disjointness
  against sibling formulas, previously allocated variables, and method/getter specifications. -/
  inductive ExprHasTypeWith {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
      (Ds : DeclTable Formula) :
      TypeEnv → TraitExprSyntax → DeclName → Formula → Formula → List VarName → Prop where
    /-- Rule `x` (line 948):
    `Γ ⊢ x : Γ(x) ⊣ (result : Γ(x) & result = x) ⊨ true`. -/
    | var (Γ : TypeEnv) (x : VarName) (T : DeclName) :
        Γ.lookup? x = some T →
        ExprHasTypeWith Ds Γ (.var x) T
          (AssertionSyntax.and
            (AssertionSyntax.hasType resultVar T)
            (AssertionSyntax.varEq resultVar x))
          AssertionSyntax.top []
    /-- Rule `Method` (lines 951--962):
    `Γ ⊢ e₀.m(e₁ ... eₙ) : C ⊣ P ⊨ P'₀ & ... & P'ₙ & Pre(S')`. -/
    | method (Γ : TypeEnv) (e₀ : TraitExprSyntax) (C₀ : DeclName) (m : MethodName)
        (args : List TraitExprSyntax) (decl : MethodDecl Formula)
        (P₀ P'₀ : Formula) (Ps P's : List Formula)
        (x'₀ : VarName) (xs' : List VarName) (f₀ fargs : List VarName) :
        Ds.lookupMethod? C₀ m = some decl →
        ExprHasTypeWith Ds Γ e₀ C₀ P₀ P'₀ f₀ →
        ExprHasTypeListWith Ds Γ args (decl.header.paramTypes.map Sum.inr) Ps P's fargs →
        xs'.length = args.length →
        (x'₀ :: xs').Nodup →
        (∀ v ∈ x'₀ :: xs',
          v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ.vars ∧
          v ∉ f₀ ∧ v ∉ fargs ∧
          v ∉ AssertionSyntax.vars P₀ ∧ v ∉ AssertionSyntax.vars P'₀ ∧
          (∀ Q ∈ Ps, v ∉ AssertionSyntax.vars Q) ∧
          (∀ Q' ∈ P's, v ∉ AssertionSyntax.vars Q') ∧
          v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
          v ∉ AssertionSyntax.vars decl.header.spec.post) →
        (∀ v ∈ f₀, v ∉ fargs ∧
          (∀ Q ∈ Ps, v ∉ AssertionSyntax.vars Q) ∧
          (∀ Q' ∈ P's, v ∉ AssertionSyntax.vars Q')) →
        (∀ v ∈ fargs,
          v ∉ AssertionSyntax.vars P₀ ∧ v ∉ AssertionSyntax.vars P'₀) →
        ExprHasTypeWith Ds Γ (.methodCall e₀ m args) (Sum.inr decl.header.retType)
          (methodCallKnowledge decl P₀ Ps x'₀ xs')
          (methodCallObligation decl P'₀ P's x'₀ xs')
          ((x'₀ :: xs') ++ f₀ ++ fargs)
    /-- Rule `New` (lines 964--976):
    `Γ ⊢ new C(e₁ ... eₙ) : C ⊣ P ⊨ P'₁ & ... & P'ₙ & Pre(S'₁) & ... & Pre(S'ₙ)`. -/
    | new (Γ : TypeEnv) (C : ClassName) (body : TraitBody Formula)
        (args : List TraitExprSyntax) (Ps P's : List Formula) (xs' : List VarName)
        (fargs : List VarName) :
        Ds.lookupBody? (Sum.inr C) = some body →
        ExprHasTypeListWith Ds Γ args (body.getters.map (fun g ↦ Sum.inr g.retType))
          Ps P's fargs →
        xs'.length = args.length →
        xs'.Nodup →
        (∀ v ∈ xs',
          v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ.vars ∧
          v ∉ fargs ∧
          (∀ Q ∈ Ps, v ∉ AssertionSyntax.vars Q) ∧
          (∀ Q' ∈ P's, v ∉ AssertionSyntax.vars Q') ∧
          (∀ g ∈ body.getters,
            v ∉ AssertionSyntax.vars g.spec.pre ∧
            v ∉ AssertionSyntax.vars g.spec.post)) →
        ExprHasTypeWith Ds Γ (.newObj C args) (Sum.inr C)
          (newObjKnowledge C body.getters Ps xs')
          (newObjObligation body.getters P's)
          (xs' ++ fargs)
    /-- Rule `Sub` (lines 978--984):
    `Γ ⊢ e : C' ⊣ P ⊨ P'` and `C' instanceof C` implies `Γ ⊢ e : C ⊣ P ⊨ P'`. -/
    | sub (Γ : TypeEnv) (e : TraitExprSyntax) (C' C : DeclName) (P P' : Formula)
        (fresh : List VarName) :
        ExprHasTypeWith Ds Γ e C' P P' fresh →
        InstanceOf Ds C' C →
        ExprHasTypeWith Ds Γ e C P P' fresh

  /-- Pointwise typing judgment over argument expression lists `e₁ ... eₙ` tracking and enforcing
  disjoint fresh variables across sibling sub-expressions. -/
  inductive ExprHasTypeListWith {Formula : Type u} [AssertionEntails Formula]
      [AssertionSyntax Formula] (Ds : DeclTable Formula) :
      TypeEnv → List TraitExprSyntax → List DeclName → List Formula → List Formula →
      List VarName → Prop where
    | nil (Γ : TypeEnv) : ExprHasTypeListWith Ds Γ [] [] [] [] []
    | cons {Γ : TypeEnv} {e : TraitExprSyntax} {es : List TraitExprSyntax}
        {T : DeclName} {Ts : List DeclName}
        {P P' : Formula} {Ps P's : List Formula}
        {f₀ frest : List VarName} :
        ExprHasTypeWith Ds Γ e T P P' f₀ →
        ExprHasTypeListWith Ds Γ es Ts Ps P's frest →
        (∀ v ∈ f₀, v ∉ frest ∧
          (∀ Q ∈ Ps, v ∉ AssertionSyntax.vars Q) ∧
          (∀ Q' ∈ P's, v ∉ AssertionSyntax.vars Q')) →
        (∀ v ∈ frest,
          v ∉ AssertionSyntax.vars P ∧ v ∉ AssertionSyntax.vars P') →
        ExprHasTypeListWith Ds Γ (e :: es) (T :: Ts) (P :: Ps) (P' :: P's) (f₀ ++ frest)
end

/-- Combined expression typing and proof-obligation generation judgment
`Γ ⊢ e : C ⊣ P ⊨ P'` (`f:typing`: rules `x`, `Method`, `New`, `Sub`), witnessed by a hygienic
derivation `ExprHasTypeWith`. -/
def ExprHasType {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (Γ : TypeEnv) (e : TraitExprSyntax) (C : DeclName)
    (P P' : Formula) : Prop :=
  ∃ fresh, ExprHasTypeWith Ds Γ e C P P' fresh

/-- Pointwise typing judgment over argument expression lists `e₁ ... eₙ`, witnessed by
`ExprHasTypeListWith`. -/
def ExprHasTypeList {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (Γ : TypeEnv) (es : List TraitExprSyntax)
    (Ts : List DeclName) (Ps P's : List Formula) : Prop :=
  ∃ fresh, ExprHasTypeListWith Ds Γ es Ts Ps P's fresh

/-- Variable typing rule `x` for `ExprHasType`. -/
theorem ExprHasType.var {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (Γ : TypeEnv) (x : VarName) (T : DeclName)
    (hlook : Γ.lookup? x = some T) :
    ExprHasType Ds Γ (.var x) T
      (AssertionSyntax.and (AssertionSyntax.hasType resultVar T)
        (AssertionSyntax.varEq resultVar x))
      AssertionSyntax.top :=
  ⟨[], ExprHasTypeWith.var Γ x T hlook⟩

/-- Subsumption rule `Sub` for `ExprHasType`. -/
theorem ExprHasType.sub {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (Γ : TypeEnv) (e : TraitExprSyntax) (C' C : DeclName)
    (P P' : Formula) (he : ExprHasType Ds Γ e C' P P') (hsub : InstanceOf Ds C' C) :
    ExprHasType Ds Γ e C P P' :=
  let ⟨f, hf⟩ := he
  ⟨f, ExprHasTypeWith.sub Γ e C' C P P' f hf hsub⟩

/-- Method well-typedness and contract verification `Ds; Name ⊢ M : OK` (`f:typing`: rules
`MOK` and `AbsMOK`, lines 986--999). -/
inductive MethodOK {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (name : DeclName) : MethodDecl Formula → Prop where
  /-- Rule `MOK` (lines 986--993): a concrete method `MH e;` is `OK` when `Γ ⊢ e : C ⊣ P ⊨ P'`
  and `verify Ds ⊢ (Γ & Pre(S) & P) ⊨ (P' & Post(S))`. -/
  | concrete (mh : MethodHeader Formula) (e : TraitExprSyntax) (P P' : Formula) :
      ExprHasType Ds (methodTypeEnv name mh) e (Sum.inr mh.retType) P P' →
      AssertionEntails.entails Ds
        (AssertionSyntax.and (methodTypeEnv name mh).toFormula
          (AssertionSyntax.and mh.spec.pre P))
        (AssertionSyntax.and P' mh.spec.post) →
      MethodOK Ds name { header := mh, body := some e }
  /-- Rule `AbsMOK` (lines 995--999): every abstract method `MH;` is `OK`. -/
  | abstract (mh : MethodHeader Formula) :
      MethodOK Ds name { header := mh, body := none }

/-- Body well-typedness `Ds; Name ⊢ Body : OK` (`BodyTyped`, lines 1001--1007). -/
def BodyOK {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (name : DeclName) (b : TraitBody Formula) : Prop :=
  ∀ m ∈ b.methods, MethodOK Ds name m

/-- Program well-typedness (`theorem:soundness`, lines 1406--1408): every declaration
`Name = Body ∈ Ds'` satisfies `Ds'; Name ⊢ Body : OK`. -/
def ProgramOK {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) : Prop :=
  ∀ d ∈ Ds, BodyOK Ds d.name d.body

end TypingAndVerificationRules

section OperationalReduction

/-- Runtime values `v ::= new C(vs)` (`f:syntax`, line 913). -/
inductive IsValue : TraitExprSyntax → Prop where
  /-- An object instantiation `new C(v₁ ... vₙ)` whose arguments are all values is a value. -/
  | newObj (C : ClassName) (vs : List TraitExprSyntax) :
      (∀ v ∈ vs, IsValue v) → IsValue (.newObj C vs)

/-- Single-hole call-by-value evaluation contexts
`E_v ::= [].m(es) | v.m(vs [] es) | new C(vs [] es)` (`f:syntax`, line 912). -/
inductive EvalCtx : Type where
  /-- Receiver evaluation context `[].m(es)`. -/
  | recv : MethodName → List TraitExprSyntax → EvalCtx
  /-- Method-call argument evaluation context `v.m(vs [] es)` with receiver value `v` and
  leading argument values `vs`. -/
  | callArg (v : TraitExprSyntax) (hv : IsValue v) (m : MethodName)
      (vs : List TraitExprSyntax) (hvs : ∀ u ∈ vs, IsValue u)
      (es : List TraitExprSyntax) : EvalCtx
  /-- Constructor argument evaluation context `new C(vs [] es)` with prefix argument values `vs`.
  -/
  | newArg (C : ClassName) (vs : List TraitExprSyntax) (hvs : ∀ u ∈ vs, IsValue u)
      (es : List TraitExprSyntax) : EvalCtx

/-- Plugs an expression `e` into the hole of evaluation context `E_v`. -/
def EvalCtx.plug (E : EvalCtx) (e : TraitExprSyntax) : TraitExprSyntax :=
  match E with
  | .recv m es => .methodCall e m es
  | .callArg v _ m vs _ es => .methodCall v m (vs ++ e :: es)
  | .newArg C vs _ es => .newObj C (vs ++ e :: es)

/-- Substitution map `this := new C(vs), x₁ := v₁, ..., xₙ := vₙ` for rule `Mcall`. -/
def methodCallSubst {Formula : Type u} (C : ClassName) (vs : List TraitExprSyntax)
    (mh : MethodHeader Formula) (vargs : List TraitExprSyntax) : VarName → TraitExprSyntax :=
  substEnvOfPairs ((thisVar, .newObj C vs) :: List.zip (mh.params.map ParamDecl.paramName) vargs)

@[simp, grind =]
theorem methodCallSubst_apply {Formula : Type u} (C : ClassName)
    (vs : List TraitExprSyntax) (mh : MethodHeader Formula)
    (vargs : List TraitExprSyntax) (x : VarName) :
    methodCallSubst C vs mh vargs x =
      substEnvOfPairs
        ((thisVar, .newObj C vs) :: List.zip (mh.params.map ParamDecl.paramName) vargs) x :=
  rfl

/-- Small-step operational reduction `Ds ⊢ e → e'` (`f:reduction`, rules `Ctx`, `Mcall`,
`Getter`, lines 1124--1146). -/
inductive ReduceStep {Formula : Type u} (Ds : DeclTable Formula) :
    TraitExprSyntax → TraitExprSyntax → Prop where
  /-- Rule `Ctx` (lines 1125--1130): contextual congruence `E_v[e] → E_v[e']`. -/
  | ctx (E : EvalCtx) {e e' : TraitExprSyntax} :
      ReduceStep Ds e e' → ReduceStep Ds (E.plug e) (E.plug e')
  /-- Rule `Mcall` (lines 1132--1138): concrete method invocation
  `new C(vs).m(v₁ ... vₙ) → e[this = new C(vs), x₁ = v₁, ..., xₙ = vₙ]`. -/
  | mcall (C : ClassName) (vs : List TraitExprSyntax) (m : MethodName)
      (vargs : List TraitExprSyntax) (mh : MethodHeader Formula) (bodyExpr : TraitExprSyntax) :
      (∀ v ∈ vs, IsValue v) →
      (∀ v ∈ vargs, IsValue v) →
      Ds.lookupMethod? (Sum.inr C) m = some { header := mh, body := some bodyExpr } →
      vargs.length = mh.params.length →
      ReduceStep Ds (.methodCall (.newObj C vs) m vargs)
        (bodyExpr.subst (methodCallSubst C vs mh vargs))
  /-- Rule `Getter` (lines 1140--1145): field getter access
  `new C(v₁ ... vₙ).xᵢ() → vᵢ` when `abs(Ds(C))` has getters `x₁(), ..., xₙ()`. -/
  | getter (C : ClassName) (body : TraitBody Formula) (vs : List TraitExprSyntax)
      (i : Nat) (hi : i < vs.length) (g : MethodHeader Formula) :
      (∀ v ∈ vs, IsValue v) →
      Ds.lookupBody? (Sum.inr C) = some body →
      body.absMethods = body.getters →
      vs.length = body.getters.length →
      body.getters[i]? = some g →
      ReduceStep Ds (.methodCall (.newObj C vs) g.name []) vs[i]

/-- Multi-step operational reduction `Ds ⊢ e →* e'`. -/
abbrev ReduceSteps {Formula : Type u} (Ds : DeclTable Formula) :
    TraitExprSyntax → TraitExprSyntax → Prop :=
  Relation.ReflTransGen (ReduceStep Ds)

/-- Values are irreducible under `ReduceStep`. -/
theorem not_reduceStep_of_isValue {Formula : Type u} (Ds : DeclTable Formula)
    {v e' : TraitExprSyntax} (hv : IsValue v) (hstep : ReduceStep Ds v e') : False := by
  induction hstep with
  | ctx E hsub ih =>
      cases E with
      | recv => cases hv
      | callArg => cases hv
      | newArg C vs hvs es =>
          cases hv with
          | newObj _ _ hvs' =>
              exact ih (hvs' _ (by simp))
  | mcall => cases hv
  | getter => cases hv

end OperationalReduction

end Papers.arxiv_2211_15261
