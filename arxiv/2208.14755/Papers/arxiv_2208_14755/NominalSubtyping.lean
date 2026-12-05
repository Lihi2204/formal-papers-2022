module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ori Roth, "Python Type Hints are Turing
   Complete", arXiv:2208.14755, https://arxiv.org/abs/2208.14755. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Nodup

/-!
# Nominal Subtyping with Variance

This module defines the nominal subtyping calculus with declaration-site variance,
expansively recursive inheritance, and optional wildcard (`Any`) type used in
Ori Roth, *Python Type Hints are Turing Complete* (`arXiv:2208.14755`, Sections 1–3;
cf. Kennedy–Pierce 2007, Grigore 2017, PEP 484).

## Main definitions

* `Variance`, `TypeExpr`, `Ty`, `ClassDecl`, `ClassTable`, `SubtypingProgram`:
  syntax of unary nominal generic classes, variance annotations, inheritance rules, and
  subtyping queries `lhs <: rhs`.
* `ClassTable.IsPythonValid`: Python PEP 484 well-formedness (unique class names,
  class-headed inheritance, no multiple instantiation inheritance, and variance validity).
* `ClassTable.IsExpansive`: expansively recursive inheritance (unbounded closure under
  inheritance and type decomposition, Section 1.1).
* `AlgSubAnySteps` / `AlgSubAny`: syntax-directed gradual algorithmic subtyping with
  wildcard `Any` (`?`), counting `Super` and `Var` deduction steps.
* `AlgSubBotSteps` / `AlgSubBot` and `AlgSubPureSteps` / `AlgSubPure`: sound algorithmic
  subtyping treating `?` as bottom (`⊥`) and pure wildcard-free nominal subtyping.
* `DeclSub` and `DeclSubPure`: declarative nominal subtyping with explicit transitivity.
* `Primcodable` instances for `Variance`, `TypeExpr`, `Ty`, `ClassDecl`, `ClassTable`,
  and `SubtypingProgram`.

## Main results

* `declSub_iff_algSubBot` and `declSubPure_iff_algSubPure`: cut elimination (admissibility
  of transitivity) for all Python-valid covariant/contravariant class tables, showing
  declarative and algorithmic nominal subtyping coincide.
* `algSubAny_iff_algSubBot_of_noRightAny`: conditions under which gradual `Any` subtyping
  coincides with sound bottom-type subtyping.
-/

public section

namespace Papers.arxiv_2208_14755

universe u v

/-! ## Syntax of Types, Variance, and Class Tables -/

/-- Declaration-site variance of a unary generic class parameter (Python PEP 484 `TypeVar`). -/
inductive Variance : Type
  /-- Covariant type parameter (`covariant=True`). -/
  | covariant
  /-- Contravariant type parameter (`contravariant=True`). -/
  | contravariant
  /-- Invariant type parameter (Python default). -/
  | invariant
  deriving DecidableEq, Repr

/-- Polarity of a type-variable position during variance checking. -/
inductive Polar : Type
  /-- Positive (covariant) position. -/
  | pos
  /-- Negative (contravariant) position. -/
  | neg
  deriving DecidableEq, Repr

/-- Flip polarity across a contravariant constructor. -/
@[expose] def Polar.flip : Polar → Polar
  | .pos => .neg
  | .neg => .pos

@[simp]
theorem Polar.flip_pos : Polar.pos.flip = .neg := rfl

@[simp]
theorem Polar.flip_neg : Polar.neg.flip = .pos := rfl

@[simp]
theorem Polar.flip_flip (p : Polar) : p.flip.flip = p := by
  cases p <;> rfl

/-- Type expression parameterized by a single type variable `var`, appearing on the
right-hand side of a nominal inheritance rule `C[x] : P[x]`. -/
inductive TypeExpr (C : Type u) : Type u
  /-- The class's type parameter `x`. -/
  | var
  /-- A 0-ary nominal class type `c` (such as `Z`, `object`, `str`). -/
  | base (c : C)
  /-- The wildcard / `Any` type (`?`). -/
  | any
  /-- Application of a unary generic class `c` to argument expression `arg`. -/
  | app (c : C) (arg : TypeExpr C)
  deriving DecidableEq, Repr

/-- Ground type in unary nominal subtyping with wildcard `any` (`?` / Python `Any`). -/
inductive Ty (C : Type u) : Type u
  /-- A 0-ary nominal class type `c`. -/
  | base (c : C)
  /-- The wildcard / `Any` type (`?`). -/
  | any
  /-- Application of a unary generic class `c` to argument type `arg`. -/
  | app (c : C) (arg : Ty C)
  deriving DecidableEq, Repr

/-- Substitute a ground type `t` for the type variable `var` in a `TypeExpr`. -/
@[expose] def TypeExpr.subst {C : Type u} : TypeExpr C → Ty C → Ty C
  | .var, t => t
  | .base c, _ => .base c
  | .any, _ => .any
  | .app c e, t => .app c (e.subst t)

@[simp]
theorem TypeExpr.subst_var {C : Type u} (t : Ty C) : (TypeExpr.var : TypeExpr C).subst t = t :=
  rfl

@[simp]
theorem TypeExpr.subst_base {C : Type u} (c : C) (t : Ty C) :
    (TypeExpr.base c).subst t = .base c := rfl

@[simp]
theorem TypeExpr.subst_any {C : Type u} (t : Ty C) :
    (TypeExpr.any : TypeExpr C).subst t = .any := rfl

@[simp]
theorem TypeExpr.subst_app {C : Type u} (c : C) (e : TypeExpr C) (t : Ty C) :
    (TypeExpr.app c e).subst t = .app c (e.subst t) := rfl

/-- Embed a ground type as a variable-free `TypeExpr`. -/
@[expose] def Ty.toExpr {C : Type u} : Ty C → TypeExpr C
  | .base c => .base c
  | .any => .any
  | .app c t => .app c t.toExpr

@[simp]
theorem Ty.toExpr_subst {C : Type u} (s t : Ty C) : s.toExpr.subst t = s := by
  induction s with
  | base c => rfl
  | any => rfl
  | app c s ih => simp [Ty.toExpr, ih]

/-- Map class names across a `TypeExpr`. -/
@[expose] def TypeExpr.map {C : Type u} {D : Type v} (f : C → D) : TypeExpr C → TypeExpr D
  | .var => .var
  | .base c => .base (f c)
  | .any => .any
  | .app c e => .app (f c) (e.map f)

/-- Map class names across a ground `Ty`. -/
@[expose] def Ty.map {C : Type u} {D : Type v} (f : C → D) : Ty C → Ty D
  | .base c => .base (f c)
  | .any => .any
  | .app c t => .app (f c) (t.map f)

@[simp]
theorem Ty.map_base {C : Type u} {D : Type v} (f : C → D) (c : C) :
    (Ty.base c).map f = .base (f c) := rfl

@[simp]
theorem Ty.map_any {C : Type u} {D : Type v} (f : C → D) :
    (Ty.any : Ty C).map f = .any := rfl

@[simp]
theorem Ty.map_app {C : Type u} {D : Type v} (f : C → D) (c : C) (t : Ty C) :
    (Ty.app c t).map f = .app (f c) (t.map f) := rfl

@[simp]
theorem TypeExpr.subst_map {C : Type u} {D : Type v} (f : C → D) (e : TypeExpr C) (t : Ty C) :
    (e.map f).subst (t.map f) = (e.subst t).map f := by
  induction e with
  | var => rfl
  | base c => rfl
  | any => rfl
  | app c e ih => simp [TypeExpr.map, ih]

theorem Ty.map_injective {C : Type u} {D : Type v} {f : C → D} (hf : Function.Injective f) :
    Function.Injective (Ty.map f) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | base c₁ =>
    cases t₂ with
    | base c₂ => exact congrArg Ty.base (hf (Ty.base.inj h))
    | any => cases h
    | app _ _ => cases h
  | any =>
    cases t₂ with
    | base _ => cases h
    | any => rfl
    | app _ _ => cases h
  | app c₁ s₁ ih =>
    cases t₂ with
    | base _ => cases h
    | any => cases h
    | app c₂ s₂ =>
      simp only [Ty.map, Ty.app.injEq] at h
      exact congrArg₂ Ty.app (hf h.1) (ih h.2)

/-- Outermost class name of a `TypeExpr`, if it is a nominal class (`base` or `app`). -/
@[expose] def TypeExpr.headClass? {C : Type u} : TypeExpr C → Option C
  | .var => none
  | .any => none
  | .base c => some c
  | .app c _ => some c

@[simp]
theorem TypeExpr.headClass?_var {C : Type u} :
    (TypeExpr.var : TypeExpr C).headClass? = none := rfl

@[simp]
theorem TypeExpr.headClass?_any {C : Type u} :
    (TypeExpr.any : TypeExpr C).headClass? = none := rfl

@[simp]
theorem TypeExpr.headClass?_base {C : Type u} (c : C) :
    (TypeExpr.base c).headClass? = some c := rfl

@[simp]
theorem TypeExpr.headClass?_app {C : Type u} (c : C) (e : TypeExpr C) :
    (TypeExpr.app c e).headClass? = some c := rfl

/-- Whether a `TypeExpr` is headed by a nominal class constructor (`base` or `app`). -/
def TypeExpr.IsClassHead {C : Type u} (e : TypeExpr C) : Prop :=
  e.headClass?.isSome = true

theorem TypeExpr.isClassHead_iff {C : Type u} (e : TypeExpr C) :
    e.IsClassHead ↔ e.headClass?.isSome = true := Iff.rfl

/-- Whether a `TypeExpr` contains the type variable `var`. -/
@[expose] def TypeExpr.hasVar {C : Type u} : TypeExpr C → Bool
  | .var => true
  | .base _ => false
  | .any => false
  | .app _ e => e.hasVar

@[simp]
theorem TypeExpr.hasVar_map {C : Type u} {D : Type v} (f : C → D) (e : TypeExpr C) :
    (e.map f).hasVar = e.hasVar := by
  induction e with
  | var => rfl
  | base _ => rfl
  | any => rfl
  | app _ e ih => exact ih

/-- Whether a `TypeExpr` contains no wildcard `any`. -/
@[expose] def TypeExpr.IsWildcardFree {C : Type u} : TypeExpr C → Prop
  | .var => True
  | .base _ => True
  | .any => False
  | .app _ e => e.IsWildcardFree

theorem TypeExpr.isWildcardFree_map {C : Type u} {D : Type v} (f : C → D) {e : TypeExpr C}
    (h : e.IsWildcardFree) : (e.map f).IsWildcardFree := by
  induction e with
  | var => trivial
  | base _ => trivial
  | any => exact False.elim h
  | app _ e ih => exact ih h

/-- Whether a ground `Ty` contains no wildcard `any`. -/
@[expose] def Ty.IsWildcardFree {C : Type u} : Ty C → Prop
  | .base _ => True
  | .any => False
  | .app _ t => t.IsWildcardFree

theorem TypeExpr.isWildcardFree_subst {C : Type u} {e : TypeExpr C} {t : Ty C}
    (he : e.IsWildcardFree) (ht : t.IsWildcardFree) : (e.subst t).IsWildcardFree := by
  induction e with
  | var => exact ht
  | base _ => trivial
  | any => exact False.elim he
  | app _ e ih => exact ih he

/-- Structural size (number of constructors) of a ground type. -/
@[expose] def Ty.size {C : Type u} : Ty C → ℕ
  | .base _ => 1
  | .any => 1
  | .app _ t => t.size + 1

@[simp]
theorem Ty.size_base {C : Type u} (c : C) : (Ty.base c).size = 1 := rfl

@[simp]
theorem Ty.size_any {C : Type u} : (Ty.any : Ty C).size = 1 := rfl

@[simp]
theorem Ty.size_app {C : Type u} (c : C) (t : Ty C) : (Ty.app c t).size = t.size + 1 := rfl

theorem Ty.size_pos {C : Type u} (t : Ty C) : 0 < t.size := by
  cases t <;> simp

/-- Apply a list of unary class constructors outermost-first to a tail type. -/
@[expose] def Ty.applyChain {C : Type u} : List C → Ty C → Ty C
  | [], t => t
  | c :: cs, t => .app c (Ty.applyChain cs t)

@[simp]
theorem Ty.applyChain_nil {C : Type u} (t : Ty C) : Ty.applyChain [] t = t := rfl

@[simp]
theorem Ty.applyChain_cons {C : Type u} (c : C) (cs : List C) (t : Ty C) :
    Ty.applyChain (c :: cs) t = .app c (Ty.applyChain cs t) := rfl

/-- Apply a list of unary class constructors outermost-first to a tail `TypeExpr`. -/
@[expose] def TypeExpr.applyChain {C : Type u} : List C → TypeExpr C → TypeExpr C
  | [], e => e
  | c :: cs, e => .app c (TypeExpr.applyChain cs e)

@[simp]
theorem TypeExpr.subst_applyChain {C : Type u} (cs : List C) (e : TypeExpr C) (t : Ty C) :
    (TypeExpr.applyChain cs e).subst t = Ty.applyChain cs (e.subst t) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [TypeExpr.applyChain, Ty.applyChain, ih]

/-- Declaration of a single nominal class `name` with parameter variance and parent list. -/
@[ext]
structure ClassDecl (C : Type u) : Type u where
  /-- Class identifier. -/
  name : C
  /-- Variance of the class's type parameter. -/
  variance : Variance
  /-- Direct supertype expressions declared by this class. -/
  parents : List (TypeExpr C)
  deriving DecidableEq, Repr

/-- Map class identifiers across a `ClassDecl`. -/
@[expose] def ClassDecl.map {C : Type u} {D : Type v} (f : C → D) (d : ClassDecl C) :
    ClassDecl D where
  name := f d.name
  variance := d.variance
  parents := d.parents.map (TypeExpr.map f)

/-- A finite class table `Δ` listing nominal class declarations. -/
@[ext]
structure ClassTable (C : Type u) : Type u where
  /-- Declared classes in the table. -/
  decls : List (ClassDecl C)
  deriving DecidableEq, Repr

/-- Map class identifiers across a `ClassTable`. -/
@[expose] def ClassTable.map {C : Type u} {D : Type v} (f : C → D) (Δ : ClassTable C) :
    ClassTable D where
  decls := Δ.decls.map (ClassDecl.map f)

/-- A subtyping problem `(Δ, lhs, rhs)` asking whether `lhs <: rhs` under class table `Δ`. -/
@[ext]
structure SubtypingProgram (C : Type u) : Type u where
  /-- The class table `Δ`. -/
  table : ClassTable C
  /-- Candidate subtype (left-hand side of `<:`). -/
  lhs : Ty C
  /-- Candidate supertype (right-hand side of `<:`). -/
  rhs : Ty C
  deriving DecidableEq, Repr

/-! ## Class Table Predicates & Python PEP 484 Well-Formedness -/

namespace ClassTable

variable {C : Type u}

/-- Class `c` is declared with variance `v` in `Δ`. -/
def HasVariance (Δ : ClassTable C) (c : C) (v : Variance) : Prop :=
  ∃ d ∈ Δ.decls, d.name = c ∧ d.variance = v

theorem hasVariance_iff (Δ : ClassTable C) (c : C) (v : Variance) :
    Δ.HasVariance c v ↔ ∃ d ∈ Δ.decls, d.name = c ∧ d.variance = v := Iff.rfl

/-- Class `c` directly inherits from parent expression `P` in `Δ`. -/
def HasParent (Δ : ClassTable C) (c : C) (P : TypeExpr C) : Prop :=
  ∃ d ∈ Δ.decls, d.name = c ∧ P ∈ d.parents

theorem hasParent_iff (Δ : ClassTable C) (c : C) (P : TypeExpr C) :
    Δ.HasParent c P ↔ ∃ d ∈ Δ.decls, d.name = c ∧ P ∈ d.parents := Iff.rfl

/-- No class identifier is declared twice in `Δ`. -/
def NoDupNames (Δ : ClassTable C) : Prop :=
  (Δ.decls.map ClassDecl.name).Nodup

theorem noDupNames_iff (Δ : ClassTable C) :
    Δ.NoDupNames ↔ (Δ.decls.map ClassDecl.name).Nodup := Iff.rfl

private theorem eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact False.elim (hnd.1 ⟨y, hy', hxy.symm⟩)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact False.elim (hnd.1 ⟨x, hx', hxy⟩)
      · exact ih hnd.2 hx' hy'

theorem hasVariance_unique {Δ : ClassTable C} (hnd : Δ.NoDupNames) {c : C} {v₁ v₂ : Variance}
    (h₁ : Δ.HasVariance c v₁) (h₂ : Δ.HasVariance c v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨d₁, hd₁, rfl, rfl⟩
  rcases h₂ with ⟨d₂, hd₂, hname, rfl⟩
  have heq : d₁ = d₂ := eq_of_nodup_map hnd hd₁ hd₂ hname.symm
  subst heq
  rfl

/-- Every parent expression in `Δ` is headed by a nominal class constructor (never bare `var`
or bare `any`). -/
def AllClassHeaded (Δ : ClassTable C) : Prop :=
  ∀ d ∈ Δ.decls, ∀ P ∈ d.parents, P.IsClassHead

theorem allClassHeaded_iff (Δ : ClassTable C) :
    Δ.AllClassHeaded ↔ ∀ d ∈ Δ.decls, ∀ P ∈ d.parents, P.IsClassHead := Iff.rfl

/-- No class inherits from two distinct parent expressions sharing the same head class
constructor (no multiple instantiation inheritance; Python PEP 484 & Java JLS §8.1.5). -/
def NoMultipleInstantiation (Δ : ClassTable C) : Prop :=
  ∀ d ∈ Δ.decls, (d.parents.filterMap TypeExpr.headClass?).Nodup

theorem noMultipleInstantiation_iff (Δ : ClassTable C) :
    Δ.NoMultipleInstantiation ↔
      ∀ d ∈ Δ.decls, (d.parents.filterMap TypeExpr.headClass?).Nodup := Iff.rfl

/-- Type expression `e` respects polarity `p` with respect to the class variances in `Δ`:
every occurrence of `var` lies at positive polarity `p = .pos` without crossing invariant
constructors. -/
def RespectsPolar (Δ : ClassTable C) : Polar → TypeExpr C → Prop
  | p, .var => p = .pos
  | _, .base _ => True
  | _, .any => True
  | p, .app c e =>
      (Δ.HasVariance c .covariant ∧ Δ.RespectsPolar p e) ∨
      (Δ.HasVariance c .contravariant ∧ Δ.RespectsPolar p.flip e) ∨
      (Δ.HasVariance c .invariant ∧ e.hasVar = false)

theorem respectsPolar_var (Δ : ClassTable C) (p : Polar) :
    Δ.RespectsPolar p .var ↔ p = .pos := Iff.rfl

theorem respectsPolar_base (Δ : ClassTable C) (p : Polar) (c : C) :
    Δ.RespectsPolar p (.base c) := trivial

theorem respectsPolar_any (Δ : ClassTable C) (p : Polar) :
    Δ.RespectsPolar p .any := trivial

theorem respectsPolar_app_iff (Δ : ClassTable C) (p : Polar) (c : C) (e : TypeExpr C) :
    Δ.RespectsPolar p (.app c e) ↔
      (Δ.HasVariance c .covariant ∧ Δ.RespectsPolar p e) ∨
      (Δ.HasVariance c .contravariant ∧ Δ.RespectsPolar p.flip e) ∨
      (Δ.HasVariance c .invariant ∧ e.hasVar = false) := Iff.rfl

/-- Parent expression `P` is valid for a class whose type parameter has variance `v`. -/
def RespectsVariance (Δ : ClassTable C) (v : Variance) (P : TypeExpr C) : Prop :=
  match v with
  | .covariant => Δ.RespectsPolar .pos P
  | .contravariant => Δ.RespectsPolar .neg P
  | .invariant => True

theorem respectsVariance_covariant (Δ : ClassTable C) (P : TypeExpr C) :
    Δ.RespectsVariance .covariant P ↔ Δ.RespectsPolar .pos P := Iff.rfl

theorem respectsVariance_contravariant (Δ : ClassTable C) (P : TypeExpr C) :
    Δ.RespectsVariance .contravariant P ↔ Δ.RespectsPolar .neg P := Iff.rfl

theorem respectsVariance_invariant (Δ : ClassTable C) (P : TypeExpr C) :
    Δ.RespectsVariance .invariant P := trivial

/-- Every inheritance clause in `Δ` respects declaration-site variance. -/
def VarianceValid (Δ : ClassTable C) : Prop :=
  ∀ d ∈ Δ.decls, ∀ P ∈ d.parents, Δ.RespectsVariance d.variance P

theorem varianceValid_iff (Δ : ClassTable C) :
    Δ.VarianceValid ↔ ∀ d ∈ Δ.decls, ∀ P ∈ d.parents, Δ.RespectsVariance d.variance P := Iff.rfl

/-- Python PEP 484 validity of a nominal class table: unique class declarations, nominal
class-headed inheritance, no multiple instantiation inheritance, and variance soundness. -/
structure IsPythonValid (Δ : ClassTable C) : Prop where
  /-- No duplicate class declarations. -/
  noDupNames : Δ.NoDupNames
  /-- Every parent clause is headed by a nominal class. -/
  allClassHeaded : Δ.AllClassHeaded
  /-- No class inherits twice from the same head class with different arguments. -/
  noMultipleInstantiation : Δ.NoMultipleInstantiation
  /-- Every parent expression respects the class parameter's variance. -/
  varianceValid : Δ.VarianceValid

/-- Every class in `Δ` is either covariant or contravariant (no invariant classes). -/
def NoInvariant (Δ : ClassTable C) : Prop :=
  ∀ d ∈ Δ.decls, d.variance ≠ .invariant

theorem noInvariant_iff (Δ : ClassTable C) :
    Δ.NoInvariant ↔ ∀ d ∈ Δ.decls, d.variance ≠ .invariant := Iff.rfl

/-- Every parent expression in `Δ` is wildcard-free (contains no `any`). -/
def IsWildcardFree (Δ : ClassTable C) : Prop :=
  ∀ d ∈ Δ.decls, ∀ P ∈ d.parents, P.IsWildcardFree

theorem isWildcardFree_iff (Δ : ClassTable C) :
    Δ.IsWildcardFree ↔ ∀ d ∈ Δ.decls, ∀ P ∈ d.parents, P.IsWildcardFree := Iff.rfl

theorem map_hasVariance_iff {D : Type v} {f : C → D} (hf : Function.Injective f)
    (Δ : ClassTable C) (c : C) (v : Variance) :
    (Δ.map f).HasVariance (f c) v ↔ Δ.HasVariance c v := by
  constructor
  · rintro ⟨d, hd, hname, hv⟩
    rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    exact ⟨d₀, hd₀, hf hname, hv⟩
  · rintro ⟨d₀, hd₀, rfl, rfl⟩
    exact ⟨d₀.map f, List.mem_map_of_mem hd₀, rfl, rfl⟩

theorem map_hasParent_iff {D : Type v} {f : C → D} (hf : Function.Injective f)
    (Δ : ClassTable C) (c : C) (P : TypeExpr C) :
    (Δ.map f).HasParent (f c) (P.map f) ↔ Δ.HasParent c P := by
  have hmapInj : Function.Injective (TypeExpr.map f) := by
    intro e₁ e₂ h
    induction e₁ generalizing e₂ with
    | var => cases e₂ <;> simp only [TypeExpr.map, reduceCtorEq] at h ⊢
    | base c₁ =>
      cases e₂ <;> simp only [TypeExpr.map, reduceCtorEq, TypeExpr.base.injEq] at h ⊢
      exact hf h
    | any => cases e₂ <;> simp only [TypeExpr.map, reduceCtorEq] at h ⊢
    | app c₁ e₁ ih =>
      cases e₂ <;> simp only [TypeExpr.map, reduceCtorEq, TypeExpr.app.injEq] at h ⊢
      exact ⟨hf h.1, ih h.2⟩
  constructor
  · rintro ⟨d, hd, hname, hp⟩
    rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    rcases List.mem_map.mp hp with ⟨P₀, hP₀, hPeq⟩
    exact ⟨d₀, hd₀, hf hname, hmapInj hPeq ▸ hP₀⟩
  · rintro ⟨d₀, hd₀, rfl, hP₀⟩
    exact ⟨d₀.map f, List.mem_map_of_mem hd₀, rfl, List.mem_map_of_mem hP₀⟩

theorem map_respectsPolar {D : Type v} {f : C → D} (hf : Function.Injective f)
    {Δ : ClassTable C} {p : Polar} {e : TypeExpr C}
    (h : Δ.RespectsPolar p e) : (Δ.map f).RespectsPolar p (e.map f) := by
  induction e generalizing p with
  | var => exact h
  | base _ => trivial
  | any => trivial
  | app c e ih =>
    rcases h with ⟨hv, he⟩ | ⟨hv, he⟩ | ⟨hv, he⟩
    · left
      exact ⟨(map_hasVariance_iff hf Δ c .covariant).mpr hv, ih he⟩
    · right; left
      exact ⟨(map_hasVariance_iff hf Δ c .contravariant).mpr hv, ih he⟩
    · right; right
      exact ⟨(map_hasVariance_iff hf Δ c .invariant).mpr hv, by simpa using he⟩

theorem map_isPythonValid {D : Type v} {f : C → D} (hf : Function.Injective f)
    {Δ : ClassTable C} (h : Δ.IsPythonValid) : (Δ.map f).IsPythonValid where
  noDupNames := by
    have heq : (Δ.map f).decls.map ClassDecl.name = (Δ.decls.map ClassDecl.name).map f := by
      simp [ClassTable.map, ClassDecl.map, List.map_map, Function.comp_def]
    rw [NoDupNames, heq]
    exact h.noDupNames.map hf
  allClassHeaded := by
    intro d hd P hP
    rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
    have h0 := h.allClassHeaded d₀ hd₀ P₀ hP₀
    cases P₀ <;> simp [TypeExpr.IsClassHead, TypeExpr.headClass?, TypeExpr.map] at h0 ⊢
  noMultipleInstantiation := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    have heq : (d₀.parents.map (TypeExpr.map f)).filterMap TypeExpr.headClass? =
        (d₀.parents.filterMap TypeExpr.headClass?).map f := by
      induction d₀.parents with
      | nil => rfl
      | cons P Ps ih =>
        cases P <;> simp [TypeExpr.map, TypeExpr.headClass?, List.filterMap_cons, ih]
    simpa [ClassDecl.map, heq] using (h.noMultipleInstantiation d₀ hd₀).map hf
  varianceValid := by
    intro d hd P hP
    rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
    have hv := h.varianceValid d₀ hd₀ P₀ hP₀
    cases hvar : d₀.variance with
    | covariant =>
      simp only [ClassDecl.map, ClassTable.RespectsVariance, hvar] at hv ⊢
      exact map_respectsPolar hf hv
    | contravariant =>
      simp only [ClassDecl.map, ClassTable.RespectsVariance, hvar] at hv ⊢
      exact map_respectsPolar hf hv
    | invariant =>
      simp only [ClassDecl.map, ClassTable.RespectsVariance, hvar]

theorem map_isWildcardFree {D : Type v} {f : C → D} {Δ : ClassTable C}
    (h : Δ.IsWildcardFree) : (Δ.map f).IsWildcardFree := by
  intro d hd P hP
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
  exact TypeExpr.isWildcardFree_map f (h d₀ hd₀ P₀ hP₀)

/-! ## Expansively Recursive Inheritance (Section 1.1) -/

/-- One step of inheritance or type decomposition (`t[v] → v`), as in Section 1.1 (line 189). -/
inductive ExpStep (Δ : ClassTable C) : Ty C → Ty C → Prop
  /-- Inheritance step `C[X] → P[X]` for a declared parent `C[x] : P[x]`. -/
  | inherit {c : C} {P : TypeExpr C} {X : Ty C} (h : Δ.HasParent c P) :
      ExpStep Δ (.app c X) (P.subst X)
  /-- Zero-ary inheritance step `C → P` for a declared parent `C : P`. -/
  | inheritBase {c : C} {P : TypeExpr C} (h : Δ.HasParent c P) (hnv : P.hasVar = false) :
      ExpStep Δ (.base c) (P.subst .any)
  /-- Type decomposition step `C[X] → X`. -/
  | decomp {c : C} {X : Ty C} : ExpStep Δ (.app c X) X

/-- A class table `Δ` has *expansively recursive inheritance* if there exists a type whose
closure under inheritance and type decomposition is infinite (Section 1.1, line 189). -/
def IsExpansive (Δ : ClassTable C) : Prop :=
  ∃ t : Ty C, { u : Ty C | Relation.ReflTransGen (ExpStep Δ) t u }.Infinite

theorem isExpansive_iff (Δ : ClassTable C) :
    Δ.IsExpansive ↔ ∃ t : Ty C, { u : Ty C | Relation.ReflTransGen (ExpStep Δ) t u }.Infinite :=
  Iff.rfl

end ClassTable

/-- A subtyping program is wildcard-free if both its class table and query contain no `any`. -/
def SubtypingProgram.IsWildcardFree {C : Type u} (P : SubtypingProgram C) : Prop :=
  P.table.IsWildcardFree ∧ P.lhs.IsWildcardFree ∧ P.rhs.IsWildcardFree

theorem SubtypingProgram.isWildcardFree_iff {C : Type u} (P : SubtypingProgram C) :
    P.IsWildcardFree ↔ P.table.IsWildcardFree ∧ P.lhs.IsWildcardFree ∧ P.rhs.IsWildcardFree :=
  Iff.rfl

/-! ## Subtyping Relations (Algorithmic Gradual, Algorithmic Bottom, Pure, and Declarative) -/

/-- Step-counted syntax-directed **gradual** algorithmic subtyping (`Any` consistent on both
sides, PEP 484 / Section 3). Counts `Super` and `Var` deduction steps (`refl`/`any` cost 0). -/
inductive AlgSubAnySteps {C : Type u} (Δ : ClassTable C) : ℕ → Ty C → Ty C → Prop
  /-- Wildcard / `Any` on the left (`? <: T`). -/
  | anyL (T : Ty C) : AlgSubAnySteps Δ 0 .any T
  /-- Wildcard / `Any` on the right (`S <: ?`). -/
  | anyR (S : Ty C) : AlgSubAnySteps Δ 0 S .any
  /-- Reflexivity (`T <: T`). -/
  | refl (T : Ty C) : AlgSubAnySteps Δ 0 T T
  /-- Covariant `Var` rule: `C[S] <: C[T]` from `S <: T`. -/
  | varCov {c : C} {n : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .covariant) (h : AlgSubAnySteps Δ n S T) :
      AlgSubAnySteps Δ (n + 1) (.app c S) (.app c T)
  /-- Contravariant `Var` rule: `C[S] <: C[T]` from `T <: S`. -/
  | varContra {c : C} {n : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .contravariant) (h : AlgSubAnySteps Δ n T S) :
      AlgSubAnySteps Δ (n + 1) (.app c S) (.app c T)
  /-- Invariant `Var` rule: `C[S] <: C[T]` from `S <: T` and `T <: S`. -/
  | varInv {c : C} {n₁ n₂ : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .invariant)
      (h₁ : AlgSubAnySteps Δ n₁ S T) (h₂ : AlgSubAnySteps Δ n₂ T S) :
      AlgSubAnySteps Δ (n₁ + n₂ + 1) (.app c S) (.app c T)
  /-- `Super` rule for generic class application: `C[X] <: T` from `P[X] <: T`. -/
  | super {c : C} {P : TypeExpr C} {n : ℕ} {X T : Ty C}
      (hp : Δ.HasParent c P) (h : AlgSubAnySteps Δ n (P.subst X) T) :
      AlgSubAnySteps Δ (n + 1) (.app c X) T
  /-- `Super` rule for 0-ary class: `C <: T` from `P <: T` when `P` has no type variable. -/
  | superBase {c : C} {P : TypeExpr C} {n : ℕ} {T : Ty C}
      (hp : Δ.HasParent c P) (hnv : P.hasVar = false)
      (h : AlgSubAnySteps Δ n (P.subst .any) T) :
      AlgSubAnySteps Δ (n + 1) (.base c) T

/-- Gradual algorithmic subtyping `S <: T` under class table `Δ` (exists finite derivation). -/
def AlgSubAny {C : Type u} (Δ : ClassTable C) (S T : Ty C) : Prop :=
  ∃ n, AlgSubAnySteps Δ n S T

theorem algSubAny_iff {C : Type u} (Δ : ClassTable C) (S T : Ty C) :
    AlgSubAny Δ S T ↔ ∃ n, AlgSubAnySteps Δ n S T := Iff.rfl

/-- Step-counted **bottom-type** algorithmic subtyping (`?` only as bottom `⊥ <: T`, no `anyR`),
counting `Super` steps separately from total steps (`n` = `Super` count) for cut elimination. -/
inductive AlgSubBotN {C : Type u} (Δ : ClassTable C) : ℕ → Ty C → Ty C → Prop
  /-- Bottom rule (`⊥ <: T`). -/
  | bot (T : Ty C) : AlgSubBotN Δ 0 .any T
  /-- Reflexivity (`T <: T`). -/
  | refl (T : Ty C) : AlgSubBotN Δ 0 T T
  /-- Covariant `Var` (0 extra `Super` steps). -/
  | varCov {c : C} {n : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .covariant) (h : AlgSubBotN Δ n S T) :
      AlgSubBotN Δ n (.app c S) (.app c T)
  /-- Contravariant `Var` (0 extra `Super` steps). -/
  | varContra {c : C} {n : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .contravariant) (h : AlgSubBotN Δ n T S) :
      AlgSubBotN Δ n (.app c S) (.app c T)
  /-- Invariant `Var` (sum of `Super` steps). -/
  | varInv {c : C} {n₁ n₂ : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .invariant)
      (h₁ : AlgSubBotN Δ n₁ S T) (h₂ : AlgSubBotN Δ n₂ T S) :
      AlgSubBotN Δ (n₁ + n₂) (.app c S) (.app c T)
  /-- Generic `Super` (+1 `Super` step). -/
  | super {c : C} {P : TypeExpr C} {n : ℕ} {X T : Ty C}
      (hp : Δ.HasParent c P) (h : AlgSubBotN Δ n (P.subst X) T) :
      AlgSubBotN Δ (n + 1) (.app c X) T
  /-- 0-ary `Super` (+1 `Super` step). -/
  | superBase {c : C} {P : TypeExpr C} {n : ℕ} {T : Ty C}
      (hp : Δ.HasParent c P) (hnv : P.hasVar = false)
      (h : AlgSubBotN Δ n (P.subst .any) T) :
      AlgSubBotN Δ (n + 1) (.base c) T

/-- Sound algorithmic subtyping with bottom type (`⊥ <: T`, no `anyR`). -/
def AlgSubBot {C : Type u} (Δ : ClassTable C) (S T : Ty C) : Prop :=
  ∃ n, AlgSubBotN Δ n S T

theorem algSubBot_iff {C : Type u} (Δ : ClassTable C) (S T : Ty C) :
    AlgSubBot Δ S T ↔ ∃ n, AlgSubBotN Δ n S T := Iff.rfl

/-- Step-counted **pure wildcard-free** algorithmic nominal subtyping (Kennedy–Pierce 2007
without `Any` or bottom type), counting `Super` and `Var` deduction steps. -/
inductive AlgSubPureSteps {C : Type u} (Δ : ClassTable C) : ℕ → Ty C → Ty C → Prop
  /-- Reflexivity (`T <: T`). -/
  | refl (T : Ty C) : AlgSubPureSteps Δ 0 T T
  /-- Covariant `Var`. -/
  | varCov {c : C} {n : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .covariant) (h : AlgSubPureSteps Δ n S T) :
      AlgSubPureSteps Δ (n + 1) (.app c S) (.app c T)
  /-- Contravariant `Var`. -/
  | varContra {c : C} {n : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .contravariant) (h : AlgSubPureSteps Δ n T S) :
      AlgSubPureSteps Δ (n + 1) (.app c S) (.app c T)
  /-- Invariant `Var`. -/
  | varInv {c : C} {n₁ n₂ : ℕ} {S T : Ty C}
      (hv : Δ.HasVariance c .invariant)
      (h₁ : AlgSubPureSteps Δ n₁ S T) (h₂ : AlgSubPureSteps Δ n₂ T S) :
      AlgSubPureSteps Δ (n₁ + n₂ + 1) (.app c S) (.app c T)
  /-- Generic `Super`. -/
  | super {c : C} {P : TypeExpr C} {n : ℕ} {X T : Ty C}
      (hp : Δ.HasParent c P) (h : AlgSubPureSteps Δ n (P.subst X) T) :
      AlgSubPureSteps Δ (n + 1) (.app c X) T
  /-- 0-ary `Super`. -/
  | superBase {c : C} {P : TypeExpr C} {n : ℕ} {T : Ty C}
      (hp : Δ.HasParent c P) (hnv : P.hasVar = false)
      (h : AlgSubPureSteps Δ n (P.subst .any) T) :
      AlgSubPureSteps Δ (n + 1) (.base c) T

/-- Pure wildcard-free algorithmic nominal subtyping. -/
def AlgSubPure {C : Type u} (Δ : ClassTable C) (S T : Ty C) : Prop :=
  ∃ n, AlgSubPureSteps Δ n S T

theorem algSubPure_iff {C : Type u} (Δ : ClassTable C) (S T : Ty C) :
    AlgSubPure Δ S T ↔ ∃ n, AlgSubPureSteps Δ n S T := Iff.rfl

/-- Full **declarative** nominal subtyping with explicit transitivity and bottom `any`. -/
inductive DeclSub {C : Type u} (Δ : ClassTable C) : Ty C → Ty C → Prop
  /-- Bottom rule (`⊥ <: T`). -/
  | bot (T : Ty C) : DeclSub Δ .any T
  /-- Reflexivity (`T <: T`). -/
  | refl (T : Ty C) : DeclSub Δ T T
  /-- Explicit transitivity (`A <: B` and `B <: C` implies `A <: C`). -/
  | trans {A B D : Ty C} (h₁ : DeclSub Δ A B) (h₂ : DeclSub Δ B D) : DeclSub Δ A D
  /-- Covariant `Var`. -/
  | varCov {c : C} {S T : Ty C}
      (hv : Δ.HasVariance c .covariant) (h : DeclSub Δ S T) :
      DeclSub Δ (.app c S) (.app c T)
  /-- Contravariant `Var`. -/
  | varContra {c : C} {S T : Ty C}
      (hv : Δ.HasVariance c .contravariant) (h : DeclSub Δ T S) :
      DeclSub Δ (.app c S) (.app c T)
  /-- Invariant `Var`. -/
  | varInv {c : C} {S T : Ty C}
      (hv : Δ.HasVariance c .invariant) (h₁ : DeclSub Δ S T) (h₂ : DeclSub Δ T S) :
      DeclSub Δ (.app c S) (.app c T)
  /-- Generic inheritance axiom `C[X] <: P[X]`. -/
  | super {c : C} {P : TypeExpr C} (X : Ty C) (hp : Δ.HasParent c P) :
      DeclSub Δ (.app c X) (P.subst X)
  /-- Zero-ary inheritance axiom `C <: P`. -/
  | superBase {c : C} {P : TypeExpr C} (hp : Δ.HasParent c P) (hnv : P.hasVar = false) :
      DeclSub Δ (.base c) (P.subst .any)

/-- Full **declarative** pure wildcard-free nominal subtyping (with explicit transitivity,
without bottom/`Any`). -/
inductive DeclSubPure {C : Type u} (Δ : ClassTable C) : Ty C → Ty C → Prop
  /-- Reflexivity (`T <: T`). -/
  | refl (T : Ty C) : DeclSubPure Δ T T
  /-- Explicit transitivity. -/
  | trans {A B D : Ty C} (h₁ : DeclSubPure Δ A B) (h₂ : DeclSubPure Δ B D) : DeclSubPure Δ A D
  /-- Covariant `Var`. -/
  | varCov {c : C} {S T : Ty C}
      (hv : Δ.HasVariance c .covariant) (h : DeclSubPure Δ S T) :
      DeclSubPure Δ (.app c S) (.app c T)
  /-- Contravariant `Var`. -/
  | varContra {c : C} {S T : Ty C}
      (hv : Δ.HasVariance c .contravariant) (h : DeclSubPure Δ T S) :
      DeclSubPure Δ (.app c S) (.app c T)
  /-- Invariant `Var`. -/
  | varInv {c : C} {S T : Ty C}
      (hv : Δ.HasVariance c .invariant) (h₁ : DeclSubPure Δ S T) (h₂ : DeclSubPure Δ T S) :
      DeclSubPure Δ (.app c S) (.app c T)
  /-- Generic inheritance axiom `C[X] <: P[X]`. -/
  | super {c : C} {P : TypeExpr C} (X : Ty C) (hp : Δ.HasParent c P) :
      DeclSubPure Δ (.app c X) (P.subst X)
  /-- Zero-ary inheritance axiom `C <: P`. -/
  | superBase {c : C} {P : TypeExpr C} (hp : Δ.HasParent c P) (hnv : P.hasVar = false) :
      DeclSubPure Δ (.base c) (P.subst .any)

/-! ## Inclusion Lemmas Between Subtyping Relations -/

theorem algSubPureSteps_to_algSubAnySteps {C : Type u} {Δ : ClassTable C} {n : ℕ} {S T : Ty C}
    (h : AlgSubPureSteps Δ n S T) : AlgSubAnySteps Δ n S T := by
  induction h with
  | refl T => exact .refl T
  | varCov hv _ ih => exact .varCov hv ih
  | varContra hv _ ih => exact .varContra hv ih
  | varInv hv _ _ ih₁ ih₂ => exact .varInv hv ih₁ ih₂
  | super hp _ ih => exact .super hp ih
  | superBase hp hnv _ ih => exact .superBase hp hnv ih

theorem algSubPureSteps_to_algSubBot {C : Type u} {Δ : ClassTable C} {n : ℕ} {S T : Ty C}
    (h : AlgSubPureSteps Δ n S T) : AlgSubBot Δ S T := by
  induction h with
  | refl T => exact ⟨0, .refl T⟩
  | varCov hv _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m, .varCov hv hm⟩
  | varContra hv _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m, .varContra hv hm⟩
  | varInv hv _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, hm₁⟩; rcases ih₂ with ⟨m₂, hm₂⟩
    exact ⟨m₁ + m₂, .varInv hv hm₁ hm₂⟩
  | super hp _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m + 1, .super hp hm⟩
  | superBase hp hnv _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m + 1, .superBase hp hnv hm⟩

theorem algSubPureSteps_to_declSubPure {C : Type u} {Δ : ClassTable C} {n : ℕ} {S T : Ty C}
    (h : AlgSubPureSteps Δ n S T) : DeclSubPure Δ S T := by
  induction h with
  | refl T => exact .refl T
  | varCov hv _ ih => exact .varCov hv ih
  | varContra hv _ ih => exact .varContra hv ih
  | varInv hv _ _ ih₁ ih₂ => exact .varInv hv ih₁ ih₂
  | super hp _ ih => exact .trans (.super _ hp) ih
  | superBase hp hnv _ ih => exact .trans (.superBase hp hnv) ih

theorem algSubBotN_to_algSubAny {C : Type u} {Δ : ClassTable C} {n : ℕ} {S T : Ty C}
    (h : AlgSubBotN Δ n S T) : AlgSubAny Δ S T := by
  induction h with
  | bot T => exact ⟨0, .anyL T⟩
  | refl T => exact ⟨0, .refl T⟩
  | varCov hv _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m + 1, .varCov hv hm⟩
  | varContra hv _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m + 1, .varContra hv hm⟩
  | varInv hv _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, hm₁⟩; rcases ih₂ with ⟨m₂, hm₂⟩
    exact ⟨m₁ + m₂ + 1, .varInv hv hm₁ hm₂⟩
  | super hp _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m + 1, .super hp hm⟩
  | superBase hp hnv _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m + 1, .superBase hp hnv hm⟩

theorem algSubBot_to_algSubAny {C : Type u} {Δ : ClassTable C} {S T : Ty C}
    (h : AlgSubBot Δ S T) : AlgSubAny Δ S T :=
  let ⟨_, hn⟩ := h
  algSubBotN_to_algSubAny hn

theorem algSubBotN_to_declSub {C : Type u} {Δ : ClassTable C} {n : ℕ} {S T : Ty C}
    (h : AlgSubBotN Δ n S T) : DeclSub Δ S T := by
  induction h with
  | bot T => exact .bot T
  | refl T => exact .refl T
  | varCov hv _ ih => exact .varCov hv ih
  | varContra hv _ ih => exact .varContra hv ih
  | varInv hv _ _ ih₁ ih₂ => exact .varInv hv ih₁ ih₂
  | super hp _ ih => exact .trans (.super _ hp) ih
  | superBase hp hnv _ ih => exact .trans (.superBase hp hnv) ih

theorem algSubBot_to_declSub {C : Type u} {Δ : ClassTable C} {S T : Ty C}
    (h : AlgSubBot Δ S T) : DeclSub Δ S T :=
  let ⟨_, hn⟩ := h
  algSubBotN_to_declSub hn

theorem declSubPure_to_declSub {C : Type u} {Δ : ClassTable C} {S T : Ty C}
    (h : DeclSubPure Δ S T) : DeclSub Δ S T := by
  induction h with
  | refl T => exact .refl T
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | varCov hv _ ih => exact .varCov hv ih
  | varContra hv _ ih => exact .varContra hv ih
  | varInv hv _ _ ih₁ ih₂ => exact .varInv hv ih₁ ih₂
  | super X hp => exact .super X hp
  | superBase hp hnv => exact .superBase hp hnv

/-! ## Cut Elimination (Admissibility of Transitivity) -/

private theorem subst_eq_of_hasVar_false {C : Type u} {e : TypeExpr C} (he : e.hasVar = false)
    (X Y : Ty C) : e.subst X = e.subst Y := by
  induction e with
  | var => cases he
  | base _ => rfl
  | any => rfl
  | app c e ih => simp [TypeExpr.subst, ih he]

private theorem algSubBotN_mono {C : Type u} {Δ : ClassTable C} {n m : ℕ} {S T : Ty C}
    (h : AlgSubBotN Δ n S T) : ∃ k ≤ n + m, AlgSubBotN Δ k S T :=
  ⟨n, Nat.le_add_right n m, h⟩

private theorem algSubBotN_lift_polar {C : Type u} {Δ : ClassTable C} {n : ℕ}
    (e : TypeExpr C) :
    (∀ {X Y : Ty C}, Δ.RespectsPolar .pos e → AlgSubBotN Δ n X Y →
      ∃ k ≤ n, AlgSubBotN Δ k (e.subst X) (e.subst Y)) ∧
    (∀ {X Y : Ty C}, Δ.RespectsPolar .neg e → AlgSubBotN Δ n Y X →
      ∃ k ≤ n, AlgSubBotN Δ k (e.subst X) (e.subst Y)) := by
  induction e with
  | var =>
    refine ⟨fun _ h => ⟨n, le_rfl, h⟩, fun he _ => False.elim (by cases he)⟩
  | base c =>
    exact ⟨fun _ _ => ⟨0, Nat.zero_le _, .refl (.base c)⟩,
           fun _ _ => ⟨0, Nat.zero_le _, .refl (.base c)⟩⟩
  | any =>
    exact ⟨fun _ _ => ⟨0, Nat.zero_le _, .refl .any⟩,
           fun _ _ => ⟨0, Nat.zero_le _, .refl .any⟩⟩
  | app c e ih =>
    constructor
    · intro X Y he h
      rcases he with ⟨hv, he'⟩ | ⟨hv, he'⟩ | ⟨_, hnv⟩
      · obtain ⟨k, hk, hsub⟩ := ih.1 he' h
        exact ⟨k, hk, .varCov hv hsub⟩
      · obtain ⟨k, hk, hsub⟩ := ih.2 he' h
        exact ⟨k, hk, .varContra hv hsub⟩
      · simp only [TypeExpr.subst, subst_eq_of_hasVar_false hnv X Y]
        exact ⟨0, Nat.zero_le _, .refl _⟩
    · intro X Y he h
      rcases he with ⟨hv, he'⟩ | ⟨hv, he'⟩ | ⟨_, hnv⟩
      · obtain ⟨k, hk, hsub⟩ := ih.2 he' h
        exact ⟨k, hk, .varCov hv hsub⟩
      · obtain ⟨k, hk, hsub⟩ := ih.1 he' h
        exact ⟨k, hk, .varContra hv hsub⟩
      · simp only [TypeExpr.subst, subst_eq_of_hasVar_false hnv X Y]
        exact ⟨0, Nat.zero_le _, .refl _⟩

/-- Admissibility of transitivity in `AlgSubBotN` for any Python-valid class table without
invariant classes: proved by lexicographic strong induction on `(n₁ + n₂, size B)`. -/
private theorem algSubBotN_trans_aux {C : Type u} {Δ : ClassTable C}
    (hvalid : Δ.IsPythonValid) (hnoinv : Δ.NoInvariant) :
    ∀ s k : ℕ, ∀ {n₁ n₂ : ℕ} {A B D : Ty C},
      n₁ + n₂ ≤ s → B.size ≤ k →
      AlgSubBotN Δ n₁ A B → AlgSubBotN Δ n₂ B D →
      ∃ n ≤ n₁ + n₂, AlgSubBotN Δ n A D := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihs =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro n₁ n₂ A B D hs hk h₁ h₂
      cases h₁ with
      | bot _ => exact ⟨0, Nat.zero_le _, .bot D⟩
      | refl _ => exact ⟨n₂, Nat.le_add_left _ _, h₂⟩
      | super hp h₁' =>
        rename_i c P n₁' X
        have hs' : n₁' + n₂ < s := by omega
        obtain ⟨m, hm, hsub⟩ := ihs (n₁' + n₂) hs' B.size le_rfl le_rfl h₁' h₂
        exact ⟨m + 1, by omega, .super hp hsub⟩
      | superBase hp hnv h₁' =>
        rename_i c P n₁'
        have hs' : n₁' + n₂ < s := by omega
        obtain ⟨m, hm, hsub⟩ := ihs (n₁' + n₂) hs' B.size le_rfl le_rfl h₁' h₂
        exact ⟨m + 1, by omega, .superBase hp hnv hsub⟩
      | varInv hv _ _ =>
        rcases hv with ⟨d, hd, _, hvar⟩
        exact False.elim (hnoinv d hd hvar)
      | varCov hv₁ h₁' =>
        rename_i c X Y
        cases h₂ with
        | refl _ => exact ⟨n₁, Nat.le_add_right _ _, .varCov hv₁ h₁'⟩
        | varCov hv₂ h₂' =>
          rename_i Z
          have hk' : Y.size < k := by simp only [Ty.size] at hk; omega
          obtain ⟨m, hm, hsub⟩ := ihk Y.size hk' hs le_rfl h₁' h₂'
          exact ⟨m, hm, .varCov hv₁ hsub⟩
        | varContra hv₂ _ =>
          have := ClassTable.hasVariance_unique hvalid.noDupNames hv₁ hv₂
          cases this
        | varInv hv₂ _ _ =>
          have := ClassTable.hasVariance_unique hvalid.noDupNames hv₁ hv₂
          cases this
        | super hp₂ h₂' =>
          rename_i P n₂'
          have hPvalid : Δ.RespectsPolar .pos P := by
            rcases hp₂ with ⟨d, hd, rfl, hP⟩
            rcases hv₁ with ⟨d', hd', hname, hvar⟩
            have hdEq : d = d' := ClassTable.eq_of_nodup_map hvalid.noDupNames hd hd' hname.symm
            subst hdEq
            have := hvalid.varianceValid d hd P hP
            simpa [ClassTable.RespectsVariance, hvar] using this
          obtain ⟨m₁, hm₁, hlift⟩ := (algSubBotN_lift_polar P).1 hPvalid h₁'
          have hs' : m₁ + n₂' < s := by omega
          obtain ⟨m, hm, hsub⟩ := ihs (m₁ + n₂') hs' (P.subst Y).size le_rfl le_rfl hlift h₂'
          exact ⟨m + 1, by omega, .super hp₂ hsub⟩
      | varContra hv₁ h₁' =>
        rename_i c X Y
        cases h₂ with
        | refl _ => exact ⟨n₁, Nat.le_add_right _ _, .varContra hv₁ h₁'⟩
        | varContra hv₂ h₂' =>
          rename_i Z
          have hk' : Y.size < k := by simp only [Ty.size] at hk; omega
          obtain ⟨m, hm, hsub⟩ := ihk Y.size hk' (by omega) le_rfl h₂' h₁'
          exact ⟨m, by omega, .varContra hv₁ hsub⟩
        | varCov hv₂ _ =>
          have := ClassTable.hasVariance_unique hvalid.noDupNames hv₁ hv₂
          cases this
        | varInv hv₂ _ _ =>
          have := ClassTable.hasVariance_unique hvalid.noDupNames hv₁ hv₂
          cases this
        | super hp₂ h₂' =>
          rename_i P n₂'
          have hPvalid : Δ.RespectsPolar .neg P := by
            rcases hp₂ with ⟨d, hd, rfl, hP⟩
            rcases hv₁ with ⟨d', hd', hname, hvar⟩
            have hdEq : d = d' := ClassTable.eq_of_nodup_map hvalid.noDupNames hd hd' hname.symm
            subst hdEq
            have := hvalid.varianceValid d hd P hP
            simpa [ClassTable.RespectsVariance, hvar] using this
          obtain ⟨m₁, hm₁, hlift⟩ := (algSubBotN_lift_polar P).2 hPvalid h₁'
          have hs' : m₁ + n₂' < s := by omega
          obtain ⟨m, hm, hsub⟩ := ihs (m₁ + n₂') hs' (P.subst Y).size le_rfl le_rfl hlift h₂'
          exact ⟨m + 1, by omega, .super hp₂ hsub⟩

/-- **Cut elimination for nominal subtyping with bottom type**: for every Python-valid class
table with no invariant classes, declarative nominal subtyping (with explicit transitivity)
coincides with syntax-directed algorithmic subtyping. -/
theorem declSub_iff_algSubBot {C : Type u} {Δ : ClassTable C}
    (hvalid : Δ.IsPythonValid) (hnoinv : Δ.NoInvariant) (S T : Ty C) :
    DeclSub Δ S T ↔ AlgSubBot Δ S T := by
  constructor
  · intro h
    induction h with
    | bot T => exact ⟨0, .bot T⟩
    | refl T => exact ⟨0, .refl T⟩
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, h₁⟩
      rcases ih₂ with ⟨n₂, h₂⟩
      obtain ⟨n, _, hn⟩ := algSubBotN_trans_aux hvalid hnoinv (n₁ + n₂) _ le_rfl le_rfl h₁ h₂
      exact ⟨n, hn⟩
    | varCov hv _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n, .varCov hv hn⟩
    | varContra hv _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n, .varContra hv hn⟩
    | varInv hv _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, h₁⟩; rcases ih₂ with ⟨n₂, h₂⟩
      exact ⟨n₁ + n₂, .varInv hv h₁ h₂⟩
    | super X hp => exact ⟨1, .super hp (.refl _)⟩
    | superBase hp hnv => exact ⟨1, .superBase hp hnv (.refl _)⟩
  · exact algSubBot_to_declSub

private theorem isWildcardFree_subst_of_hasVar_false {C : Type u} {e : TypeExpr C}
    (hnv : e.hasVar = false) (he : e.IsWildcardFree) (t : Ty C) :
    (e.subst t).IsWildcardFree := by
  induction e with
  | var => cases hnv
  | base _ => trivial
  | any => exact False.elim he
  | app _ e ih => exact ih hnv he

/-- On wildcard-free queries and wildcard-free class tables, `AlgSubBotN` never invokes `bot`,
hence translates back into pure wildcard-free `AlgSubPure`. -/
theorem algSubBotN_to_algSubPure {C : Type u} {Δ : ClassTable C} (hwfΔ : Δ.IsWildcardFree)
    {n : ℕ} {S T : Ty C} (hS : S.IsWildcardFree) (hT : T.IsWildcardFree)
    (h : AlgSubBotN Δ n S T) : AlgSubPure Δ S T := by
  induction h with
  | bot _ => exact False.elim hS
  | refl T => exact ⟨0, .refl T⟩
  | varCov hv _ ih =>
    rcases ih hS hT with ⟨m, hm⟩
    exact ⟨m + 1, .varCov hv hm⟩
  | varContra hv _ ih =>
    rcases ih hT hS with ⟨m, hm⟩
    exact ⟨m + 1, .varContra hv hm⟩
  | varInv hv _ _ ih₁ ih₂ =>
    rcases ih₁ hS hT with ⟨m₁, hm₁⟩
    rcases ih₂ hT hS with ⟨m₂, hm₂⟩
    exact ⟨m₁ + m₂ + 1, .varInv hv hm₁ hm₂⟩
  | @super _ P _ X _ hp _ ih =>
    rcases hp with ⟨d, hd, hname, hP⟩
    have hPwf := hwfΔ d hd P hP
    have hXwf : X.IsWildcardFree := hS
    have hsubWf := TypeExpr.isWildcardFree_subst hPwf hXwf
    rcases ih hsubWf hT with ⟨k, hk⟩
    exact ⟨k + 1, .super ⟨d, hd, hname, hP⟩ hk⟩
  | superBase hp hnv _ ih =>
    rcases hp with ⟨d, hd, hname, hP⟩
    have hPwf := hwfΔ d hd _ hP
    rcases ih (isWildcardFree_subst_of_hasVar_false hnv hPwf .any) hT with ⟨m, hm⟩
    exact ⟨m + 1, .superBase ⟨d, hd, hname, hP⟩ hnv hm⟩

/-- **Cut elimination for pure wildcard-free nominal subtyping**: on a Python-valid,
wildcard-free class table without invariant classes and wildcard-free query `S <: T`,
declarative pure subtyping coincides with algorithmic pure subtyping. -/
theorem declSubPure_iff_algSubPure {C : Type u} {Δ : ClassTable C}
    (hvalid : Δ.IsPythonValid) (hnoinv : Δ.NoInvariant) (hwfΔ : Δ.IsWildcardFree)
    {S T : Ty C} (hS : S.IsWildcardFree) (hT : T.IsWildcardFree) :
    DeclSubPure Δ S T ↔ AlgSubPure Δ S T := by
  constructor
  · intro h
    have hBot : AlgSubBot Δ S T :=
      (declSub_iff_algSubBot hvalid hnoinv S T).mp (declSubPure_to_declSub h)
    rcases hBot with ⟨n, hn⟩
    exact algSubBotN_to_algSubPure hwfΔ hS hT hn
  · rintro ⟨n, hn⟩
    exact algSubPureSteps_to_declSubPure hn

/-! ## Transport Along Injective Class-Name Encodings -/

theorem algSubAnySteps_map_iff {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) (Δ : ClassTable C) (n : ℕ) (S T : Ty C) :
    AlgSubAnySteps (Δ.map f) n (S.map f) (T.map f) ↔ AlgSubAnySteps Δ n S T := by
  constructor
  · intro h
    generalize hS : S.map f = S' at h
    generalize hT : T.map f = T' at h
    induction h generalizing S T with
    | anyL _ =>
      cases S with
      | any => exact .anyL T
      | base _ => cases hS
      | app _ _ => cases hS
    | anyR _ =>
      cases T with
      | any => exact .anyR S
      | base _ => cases hT
      | app _ _ => cases hT
    | refl _ =>
      have hEq := Ty.map_injective hf (hS.trans hT.symm)
      subst hEq
      exact .refl S
    | varCov hv _ ih =>
      cases S <;> cases T <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS hT
      rcases hS with ⟨rfl, rfl⟩
      rcases hT with ⟨hc, rfl⟩
      have hc' := hf hc.symm
      subst hc'
      exact .varCov ((ClassTable.map_hasVariance_iff hf Δ _ _).mp hv) (ih _ _ rfl rfl)
    | varContra hv _ ih =>
      cases S <;> cases T <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS hT
      rcases hS with ⟨rfl, rfl⟩
      rcases hT with ⟨hc, rfl⟩
      have hc' := hf hc.symm
      subst hc'
      exact .varContra ((ClassTable.map_hasVariance_iff hf Δ _ _).mp hv) (ih _ _ rfl rfl)
    | varInv hv _ _ ih₁ ih₂ =>
      cases S <;> cases T <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS hT
      rcases hS with ⟨rfl, rfl⟩
      rcases hT with ⟨hc, rfl⟩
      have hc' := hf hc.symm
      subst hc'
      exact .varInv ((ClassTable.map_hasVariance_iff hf Δ _ _).mp hv)
        (ih₁ _ _ rfl rfl) (ih₂ _ _ rfl rfl)
    | super hp _ ih =>
      cases S <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS
      rcases hS with ⟨rfl, rfl⟩
      rcases hp with ⟨d, hd, hname, hP⟩
      rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
      rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
      have hc := hf hname
      exact .super ⟨d₀, hd₀, hc, hP₀⟩ (ih _ _ (TypeExpr.subst_map f P₀ _).symm hT)
    | superBase hp hnv _ ih =>
      cases S <;> simp only [Ty.map, reduceCtorEq, Ty.base.injEq] at hS
      subst hS
      rcases hp with ⟨d, hd, hname, hP⟩
      rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
      rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
      have hc := hf hname
      have hnv₀ : P₀.hasVar = false := by simpa [TypeExpr.hasVar_map] using hnv
      exact .superBase ⟨d₀, hd₀, hc, hP₀⟩ hnv₀ (ih _ _ (TypeExpr.subst_map f P₀ .any).symm hT)
  · intro h
    induction h with
    | anyL T => exact .anyL (T.map f)
    | anyR S => exact .anyR (S.map f)
    | refl T => exact .refl (T.map f)
    | varCov hv _ ih => exact .varCov ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih
    | varContra hv _ ih => exact .varContra ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih
    | varInv hv _ _ ih₁ ih₂ =>
      exact .varInv ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih₁ ih₂
    | super hp _ ih =>
      rw [← TypeExpr.subst_map] at ih
      exact .super ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp) ih
    | superBase hp hnv _ ih =>
      rw [← TypeExpr.subst_map] at ih
      exact .superBase ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp)
        (by simpa [TypeExpr.hasVar_map] using hnv) ih

theorem algSubAny_map_iff {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) (Δ : ClassTable C) (S T : Ty C) :
    AlgSubAny (Δ.map f) (S.map f) (T.map f) ↔ AlgSubAny Δ S T :=
  ⟨fun ⟨n, hn⟩ => ⟨n, (algSubAnySteps_map_iff hf Δ n S T).mp hn⟩,
   fun ⟨n, hn⟩ => ⟨n, (algSubAnySteps_map_iff hf Δ n S T).mpr hn⟩⟩

theorem algSubPureSteps_map_iff {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) (Δ : ClassTable C) (n : ℕ) (S T : Ty C) :
    AlgSubPureSteps (Δ.map f) n (S.map f) (T.map f) ↔ AlgSubPureSteps Δ n S T := by
  constructor
  · intro h
    generalize hS : S.map f = S' at h
    generalize hT : T.map f = T' at h
    induction h generalizing S T with
    | refl _ =>
      have hEq := Ty.map_injective hf (hS.trans hT.symm)
      subst hEq
      exact .refl S
    | varCov hv _ ih =>
      cases S <;> cases T <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS hT
      rcases hS with ⟨rfl, rfl⟩
      rcases hT with ⟨hc, rfl⟩
      have hc' := hf hc.symm
      subst hc'
      exact .varCov ((ClassTable.map_hasVariance_iff hf Δ _ _).mp hv) (ih _ _ rfl rfl)
    | varContra hv _ ih =>
      cases S <;> cases T <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS hT
      rcases hS with ⟨rfl, rfl⟩
      rcases hT with ⟨hc, rfl⟩
      have hc' := hf hc.symm
      subst hc'
      exact .varContra ((ClassTable.map_hasVariance_iff hf Δ _ _).mp hv) (ih _ _ rfl rfl)
    | varInv hv _ _ ih₁ ih₂ =>
      cases S <;> cases T <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS hT
      rcases hS with ⟨rfl, rfl⟩
      rcases hT with ⟨hc, rfl⟩
      have hc' := hf hc.symm
      subst hc'
      exact .varInv ((ClassTable.map_hasVariance_iff hf Δ _ _).mp hv)
        (ih₁ _ _ rfl rfl) (ih₂ _ _ rfl rfl)
    | super hp _ ih =>
      cases S <;> simp only [Ty.map, reduceCtorEq, Ty.app.injEq] at hS
      rcases hS with ⟨rfl, rfl⟩
      rcases hp with ⟨d, hd, hname, hP⟩
      rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
      rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
      have hc := hf hname
      exact .super ⟨d₀, hd₀, hc, hP₀⟩ (ih _ _ (TypeExpr.subst_map f P₀ _).symm hT)
    | superBase hp hnv _ ih =>
      cases S <;> simp only [Ty.map, reduceCtorEq, Ty.base.injEq] at hS
      subst hS
      rcases hp with ⟨d, hd, hname, hP⟩
      rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
      rcases List.mem_map.mp hP with ⟨P₀, hP₀, rfl⟩
      have hc := hf hname
      have hnv₀ : P₀.hasVar = false := by simpa [TypeExpr.hasVar_map] using hnv
      exact .superBase ⟨d₀, hd₀, hc, hP₀⟩ hnv₀ (ih _ _ (TypeExpr.subst_map f P₀ .any).symm hT)
  · intro h
    induction h with
    | refl T => exact .refl (T.map f)
    | varCov hv _ ih => exact .varCov ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih
    | varContra hv _ ih => exact .varContra ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih
    | varInv hv _ _ ih₁ ih₂ =>
      exact .varInv ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih₁ ih₂
    | super hp _ ih =>
      rw [← TypeExpr.subst_map] at ih
      exact .super ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp) ih
    | superBase hp hnv _ ih =>
      rw [← TypeExpr.subst_map] at ih
      exact .superBase ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp)
        (by simpa [TypeExpr.hasVar_map] using hnv) ih

theorem algSubPure_map_iff {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) (Δ : ClassTable C) (S T : Ty C) :
    AlgSubPure (Δ.map f) (S.map f) (T.map f) ↔ AlgSubPure Δ S T :=
  ⟨fun ⟨n, hn⟩ => ⟨n, (algSubPureSteps_map_iff hf Δ n S T).mp hn⟩,
   fun ⟨n, hn⟩ => ⟨n, (algSubPureSteps_map_iff hf Δ n S T).mpr hn⟩⟩

/-! ## `Primcodable` Instances for Computability & Undecidability -/

/-- Equivalence between `Variance` and `Option Bool`. -/
def Variance.equivOptionBool : Variance ≃ Option Bool where
  toFun
    | .covariant => some true
    | .contravariant => some false
    | .invariant => none
  invFun
    | some true => .covariant
    | some false => .contravariant
    | none => .invariant
  left_inv v := by cases v <;> rfl
  right_inv b := by rcases b with _ | _ | _ <;> rfl

instance instPrimcodableVariance : Primcodable Variance :=
  Primcodable.ofEquiv _ Variance.equivOptionBool

/-- Decompose a `TypeExpr C` into its prefix list of unary constructors and terminal atom. -/
def TypeExpr.toChain {C : Type u} : TypeExpr C → List C × Option (Option C)
  | .var => ([], none)
  | .any => ([], some none)
  | .base c => ([], some (some c))
  | .app c e => let p := e.toChain; (c :: p.1, p.2)

/-- Reconstruct a `TypeExpr C` from a prefix list of constructors and terminal atom. -/
def TypeExpr.ofChain {C : Type u} : List C × Option (Option C) → TypeExpr C
  | (cs, none) => TypeExpr.applyChain cs .var
  | (cs, some none) => TypeExpr.applyChain cs .any
  | (cs, some (some c)) => TypeExpr.applyChain cs (.base c)

/-- Equivalence between `TypeExpr C` and `List C × Option (Option C)`. -/
def TypeExpr.equivChain {C : Type u} : TypeExpr C ≃ List C × Option (Option C) where
  toFun := TypeExpr.toChain
  invFun := TypeExpr.ofChain
  left_inv e := by
    induction e with
    | var => rfl
    | any => rfl
    | base c => rfl
    | app c e ih =>
      simp only [TypeExpr.toChain, TypeExpr.ofChain] at ih ⊢
      cases h : e.toChain with
      | mk cs tail =>
        rw [h] at ih
        cases tail with
        | none => simpa [TypeExpr.applyChain] using congrArg (TypeExpr.app c) ih
        | some o =>
          cases o with
          | none => simpa [TypeExpr.applyChain] using congrArg (TypeExpr.app c) ih
          | some c' => simpa [TypeExpr.applyChain] using congrArg (TypeExpr.app c) ih
  right_inv p := by
    rcases p with ⟨cs, tail⟩
    induction cs with
    | nil =>
      rcases tail with _ | _ | _ <;> rfl
    | cons c cs ih =>
      rcases tail with _ | _ | _ <;>
        (simp only [TypeExpr.ofChain, TypeExpr.applyChain, TypeExpr.toChain] at ih ⊢; rw [ih])

instance instPrimcodableTypeExpr {C : Type*} [Primcodable C] : Primcodable (TypeExpr C) :=
  Primcodable.ofEquiv _ TypeExpr.equivChain

/-- Decompose a ground `Ty C` into its prefix list of unary constructors and terminal atom. -/
def Ty.toChain {C : Type u} : Ty C → List C × Option C
  | .any => ([], none)
  | .base c => ([], some c)
  | .app c t => let p := t.toChain; (c :: p.1, p.2)

/-- Reconstruct a ground `Ty C` from a prefix list of constructors and terminal atom. -/
def Ty.ofChain {C : Type u} : List C × Option C → Ty C
  | (cs, none) => Ty.applyChain cs .any
  | (cs, some c) => Ty.applyChain cs (.base c)

/-- Equivalence between `Ty C` and `List C × Option C`. -/
def Ty.equivChain {C : Type u} : Ty C ≃ List C × Option C where
  toFun := Ty.toChain
  invFun := Ty.ofChain
  left_inv t := by
    induction t with
    | any => rfl
    | base c => rfl
    | app c t ih =>
      simp only [Ty.toChain, Ty.ofChain] at ih ⊢
      cases h : t.toChain with
      | mk cs tail =>
        rw [h] at ih
        cases tail with
        | none => simpa [Ty.applyChain] using congrArg (Ty.app c) ih
        | some c' => simpa [Ty.applyChain] using congrArg (Ty.app c) ih
  right_inv p := by
    rcases p with ⟨cs, tail⟩
    induction cs with
    | nil =>
      cases tail <;> rfl
    | cons c cs ih =>
      cases tail <;>
        (simp only [Ty.ofChain, Ty.applyChain, Ty.toChain] at ih ⊢; rw [ih])

instance instPrimcodableTy {C : Type*} [Primcodable C] : Primcodable (Ty C) :=
  Primcodable.ofEquiv _ Ty.equivChain

theorem primrec_ty_applyChain_base {C : Type*} [Primcodable C] (c₀ : C) :
    Primrec (fun cs : List C => Ty.applyChain cs (.base c₀)) := by
  have h : (fun cs : List C => Ty.applyChain cs (.base c₀)) =
      fun cs => Ty.equivChain.symm (cs, some c₀) := funext fun _ => rfl
  rw [h]
  exact (Primrec.of_equiv_symm_iff Ty.equivChain).mpr
    (Primrec.pair Primrec.id (Primrec.const (some c₀)))

/-- Equivalence between `ClassDecl C` and `C × Variance × List (TypeExpr C)`. -/
def ClassDecl.equivProd {C : Type u} : ClassDecl C ≃ C × Variance × List (TypeExpr C) where
  toFun d := (d.name, d.variance, d.parents)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv d := by cases d; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instPrimcodableClassDecl {C : Type*} [Primcodable C] : Primcodable (ClassDecl C) :=
  Primcodable.ofEquiv _ ClassDecl.equivProd

/-- Equivalence between `ClassTable C` and `List (ClassDecl C)`. -/
def ClassTable.equivList {C : Type u} : ClassTable C ≃ List (ClassDecl C) where
  toFun := ClassTable.decls
  invFun := ClassTable.mk
  left_inv Δ := by cases Δ; rfl
  right_inv _ := rfl

instance instPrimcodableClassTable {C : Type*} [Primcodable C] : Primcodable (ClassTable C) :=
  Primcodable.ofEquiv _ ClassTable.equivList

/-- Equivalence between `SubtypingProgram C` and `ClassTable C × Ty C × Ty C`. -/
def SubtypingProgram.equivProd {C : Type u} :
    SubtypingProgram C ≃ ClassTable C × Ty C × Ty C where
  toFun P := (P.table, P.lhs, P.rhs)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv P := by cases P; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instPrimcodableSubtypingProgram {C : Type*} [Primcodable C] :
    Primcodable (SubtypingProgram C) :=
  Primcodable.ofEquiv _ SubtypingProgram.equivProd

theorem primrec_subtypingProgram_mk {α C : Type*} [Primcodable α] [Primcodable C]
    {fΔ : α → ClassTable C} {flhs frhs : α → Ty C}
    (hfΔ : Primrec fΔ) (hflhs : Primrec flhs) (hfrhs : Primrec frhs) :
    Primrec (fun a => SubtypingProgram.mk (fΔ a) (flhs a) (frhs a)) := by
  have h : (fun a => SubtypingProgram.mk (fΔ a) (flhs a) (frhs a)) =
      fun a => SubtypingProgram.equivProd.symm (fΔ a, flhs a, frhs a) := rfl
  rw [h]
  exact (Primrec.of_equiv_symm_iff SubtypingProgram.equivProd).mpr
    (Primrec.pair hfΔ (Primrec.pair hflhs hfrhs))

end Papers.arxiv_2208_14755
