module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Defs

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Multiset.MapFold

/-!
# Syntax, Formula Weights, Substitutions, and Sequents for Expressive Description Logics

Syntax of roles, role composition chains, expressive description logic concepts, descriptive
definition schemata for role relational axioms (RRAs), external formulae (EFs), internal formulae
(IFs), multiset and list-backed sequents, knowledge bases (TBoxes and ABoxes), inductive formula
weights, individual substitutions, and calculus extension profiles.

## Main declarations

- `Role`, `RoleExpr`, `Concept`: DL role names (atomic, inverse, universal), role composition
  chains, and expressive DL complex concepts.
- `DDAtom`, `DDRSchema`, `ExtFormula`, `IntFormula`, `Sequent`, `ListSequent`: descriptive
  definitions for RRAs, external and internal formulae, and sequents.
- `TBox`, `ABox`, `KnowledgeBase`: terminological, assertional, and combined DL knowledge bases.
- `weightRoleExpr`, `weightConcept`, `weightEF`, `weightIF`: inductive formula weight function.
- `substInd`, `substConcept`, `substEF`, `substIF`, `substSequent`, `ReplaceEF`: total individual
  substitution `[b/a]` and coordinatewise equality replacement.
- `CalcSpec`, `CalcSpec.IsWellFormed`, `Concept.AllowedIn`, `ExtFormula.AllowedIn`,
  `IntFormula.AllowedIn`, `Sequent.AllowedIn`: calculus profile and language restriction.

## Source correspondence

- `body-1.tex`: DL vocabulary, complex concepts, TBox, ABox, KB,
  and extensions (`S`, `H`, `SR`, `O`, `I`, `F`, `N`, `Q`, equalities, negated roles, universal
  role, `Self`).
- `body-2.tex`: EF/IF BNF grammars, sequents, descriptive
  definitions, and calculus extension sets (`G3ALC`, `G3ALC^star`, `G3ALC^*`).
- `appendix.tex`: formula weight.

## Formalization Notes

None in this module; see `Papers/arxiv_2206_09020/README.md#formalization-notes` for calculus
rule discrepancies.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-- Role expressions over atomic role names `RName`: atomic roles, inverses (`r⁻`), and the
universal role (`U`). -/
inductive Role (RName : Type u₂) : Type u₂
  /-- An atomic role name `r ∈ R`. -/
  | atom (r : RName) : Role RName
  /-- The inverse `r⁻` of a role `r`. -/
  | inv (r : Role RName) : Role RName
  /-- The universal role `U`. -/
  | univ : Role RName
  deriving DecidableEq

/-- Nonempty chains of role compositions `r₁ ∘ ⋯ ∘ rₙ`. -/
inductive RoleExpr (RName : Type u₂) : Type u₂
  /-- A single role `r`. -/
  | ofRole (r : Role RName) : RoleExpr RName
  /-- Binary role composition `r ∘ s`. -/
  | comp (r s : RoleExpr RName) : RoleExpr RName
  deriving DecidableEq

/-- Complex DL concepts built over atomic concept names `CName`, role names `RName`, and
individual names `Ind`. -/
inductive Concept (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) :
    Type (max u₁ u₂ u₃)
  /-- Atomic concept `C ∈ C`. -/
  | atom (C : CName) : Concept CName RName Ind
  /-- Bottom concept `⊥`. -/
  | bot : Concept CName RName Ind
  /-- Top concept `⊤`. -/
  | top : Concept CName RName Ind
  /-- Concept complement `¬ P`. -/
  | neg (P : Concept CName RName Ind) : Concept CName RName Ind
  /-- Concept union `P ⊔ Q`. -/
  | dis (P Q : Concept CName RName Ind) : Concept CName RName Ind
  /-- Concept intersection `P ⊓ Q`. -/
  | con (P Q : Concept CName RName Ind) : Concept CName RName Ind
  /-- Existential restriction `∃ r. P`. -/
  | ex (r : Role RName) (P : Concept CName RName Ind) : Concept CName RName Ind
  /-- Value restriction `∀ r. P`. -/
  | all (r : Role RName) (P : Concept CName RName Ind) : Concept CName RName Ind
  /-- Nominal `{a}`. -/
  | nominal (a : Ind) : Concept CName RName Ind
  /-- At-most qualified number restriction `(≤ n r. P)`. -/
  | atMost (n : ℕ) (r : Role RName) (P : Concept CName RName Ind) : Concept CName RName Ind
  /-- At-least qualified number restriction `(≥ n r. P)`. -/
  | atLeast (n : ℕ) (r : Role RName) (P : Concept CName RName Ind) : Concept CName RName Ind
  /-- Local reflexivity concept `∃ r. Self`. -/
  | self (r : Role RName) : Concept CName RName Ind
  deriving DecidableEq

/-- Atomic external-formula patterns appearing in the definiens of a descriptive definition with
`l` role parameters and `m` universally quantified individual variables. -/
inductive DDAtom (l m : ℕ) : Type
  /-- Role atom `r_idx(a_i, a_j)`. -/
  | role (idx : Fin l) (a b : Fin m) : DDAtom l m
  /-- Equality atom `a_i ≈ a_j`. -/
  | eq (a b : Fin m) : DDAtom l m
  deriving DecidableEq

/-- Descriptive definition schema for an `l`-ary role relational axiom (RRA)
`Rel(r₁, …, r_l) ↔ ∀ a₁ … a_m (F₁ ∧ ⋯ ∧ Fₙ → G₁ ∨ ⋯ ∨ G_k)`. -/
@[ext]
structure DDRSchema where
  /-- Number of role arguments `l`. -/
  roleArity : ℕ
  /-- Number of quantified individual variables `m`. -/
  varCount : ℕ
  /-- Antecedent conjuncts `F₁, …, Fₙ`. -/
  ant : List (DDAtom roleArity varCount)
  /-- Consequent disjuncts `G₁, …, G_k`. -/
  con : List (DDAtom roleArity varCount)
  deriving DecidableEq

/-- External formulae (EFs) governing DL sequent reasoning. -/
inductive ExtFormula (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄) :
    Type (max u₁ u₂ u₃ u₄)
  /-- General concept inclusion `P ⊑ Q`. -/
  | gci (P Q : Concept CName RName Ind) : ExtFormula CName RName Ind RelSym
  /-- Positive role assertion `r(a, b)`. -/
  | role (r : Role RName) (a b : Ind) : ExtFormula CName RName Ind RelSym
  /-- Negated role assertion `¬ r(a, b)`. -/
  | negRole (r : Role RName) (a b : Ind) : ExtFormula CName RName Ind RelSym
  /-- Composed role assertion `(r₁ ∘ r₂)(a, b)`. -/
  | comp (r s : RoleExpr RName) (a b : Ind) : ExtFormula CName RName Ind RelSym
  /-- Role relational axiom `Rel(r₁, …, r_l)`. -/
  | rra (rel : RelSym) (roles : List (Role RName)) : ExtFormula CName RName Ind RelSym
  /-- Complex role inclusion axiom `r₁ ∘ ⋯ ∘ rₙ ⊑ r`. -/
  | cria (lhs : RoleExpr RName) (rhs : Role RName) : ExtFormula CName RName Ind RelSym
  /-- Individual equality `a ≈ b`. -/
  | eq (a b : Ind) : ExtFormula CName RName Ind RelSym
  /-- Individual inequality `a ≉ b`. -/
  | ineq (a b : Ind) : ExtFormula CName RName Ind RelSym
  deriving DecidableEq

/-- Internal formulae (IFs) `a : P` asserting membership of an individual in a complex concept. -/
@[ext]
structure IntFormula (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) :
    Type (max u₁ u₂ u₃) where
  /-- Individual `a`. -/
  ind : Ind
  /-- Complex concept `P`. -/
  concept : Concept CName RName Ind
  deriving DecidableEq

/-- A labelled DL sequent `R, Σ ⊢ Π, Q` consisting of multiset contexts of EFs (`antEF`, `conEF`)
and IFs (`antIF`, `conIF`). -/
@[ext]
structure Sequent (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄) :
    Type (max u₁ u₂ u₃ u₄) where
  /-- Antecedent multiset of external formulae `R`. -/
  antEF : Multiset (ExtFormula CName RName Ind RelSym)
  /-- Antecedent multiset of internal formulae `Σ`. -/
  antIF : Multiset (IntFormula CName RName Ind)
  /-- Consequent multiset of internal formulae `Π`. -/
  conIF : Multiset (IntFormula CName RName Ind)
  /-- Consequent multiset of external formulae `Q`. -/
  conEF : Multiset (ExtFormula CName RName Ind RelSym)

/-- A concrete list-backed sequent used for deterministic fair proof search. -/
@[ext]
structure ListSequent (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄) :
    Type (max u₁ u₂ u₃ u₄) where
  /-- Ordered antecedent EFs. -/
  antEF : List (ExtFormula CName RName Ind RelSym)
  /-- Ordered antecedent IFs. -/
  antIF : List (IntFormula CName RName Ind)
  /-- Ordered consequent IFs. -/
  conIF : List (IntFormula CName RName Ind)
  /-- Ordered consequent EFs. -/
  conEF : List (ExtFormula CName RName Ind RelSym)
  deriving DecidableEq

/-- Projection from a list-backed sequent to a multiset `Sequent`. -/
def ListSequent.toSequent {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    (ls : ListSequent CName RName Ind RelSym) : Sequent CName RName Ind RelSym where
  antEF := ↑ls.antEF
  antIF := ↑ls.antIF
  conIF := ↑ls.conIF
  conEF := ↑ls.conEF

@[simp]
lemma ListSequent.toSequent_antEF {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (ls : ListSequent CName RName Ind RelSym) :
    ls.toSequent.antEF = ↑ls.antEF := by
  unfold ListSequent.toSequent; rfl

@[simp]
lemma ListSequent.toSequent_antIF {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (ls : ListSequent CName RName Ind RelSym) :
    ls.toSequent.antIF = ↑ls.antIF := by
  unfold ListSequent.toSequent; rfl

@[simp]
lemma ListSequent.toSequent_conIF {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (ls : ListSequent CName RName Ind RelSym) :
    ls.toSequent.conIF = ↑ls.conIF := by
  unfold ListSequent.toSequent; rfl

@[simp]
lemma ListSequent.toSequent_conEF {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (ls : ListSequent CName RName Ind RelSym) :
    ls.toSequent.conEF = ↑ls.conEF := by
  unfold ListSequent.toSequent; rfl

/-- A DL TBox is a finite list (set) of external terminological axioms. -/
abbrev TBox (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄) :=
  List (ExtFormula CName RName Ind RelSym)

/-- A DL ABox consisting of concept assertions `a : P` and role/negated-role assertions. -/
@[ext]
structure ABox (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄) :
    Type (max u₁ u₂ u₃ u₄) where
  /-- Concept assertions `a : P`. -/
  concepts : List (IntFormula CName RName Ind)
  /-- Role and negated-role assertions. -/
  roles : List (ExtFormula CName RName Ind RelSym)

/-- A DL knowledge base `K = (T, A)`. -/
@[ext]
structure KnowledgeBase (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄) :
    Type (max u₁ u₂ u₃ u₄) where
  /-- Terminological box `T`. -/
  tbox : TBox CName RName Ind RelSym
  /-- Assertional box `A`. -/
  abox : ABox CName RName Ind RelSym

/-! ### Constructors and Formula Weights -/

section Helpers

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Convert a `RoleExpr` into the corresponding `ExtFormula` role or composition assertion. -/
def mkRoleAtom : RoleExpr RName → Ind → Ind → ExtFormula CName RName Ind RelSym
  | .ofRole r, a, b => .role r a b
  | .comp r s, a, b => .comp r s a b

@[simp]
lemma mkRoleAtom_ofRole (r : Role RName) (a b : Ind) :
    (mkRoleAtom (.ofRole r) a b : ExtFormula CName RName Ind RelSym) = .role r a b := by
  unfold mkRoleAtom; rfl

@[simp]
lemma mkRoleAtom_comp (r s : RoleExpr RName) (a b : Ind) :
    (mkRoleAtom (.comp r s) a b : ExtFormula CName RName Ind RelSym) = .comp r s a b := by
  unfold mkRoleAtom; rfl

/-- Instantiate a `DDAtom` with a list of role names and an individual-variable assignment. -/
def DDAtom.evalSyntax {l m : ℕ} (roles : List (Role RName)) (f : Fin m → Ind) :
    DDAtom l m → ExtFormula CName RName Ind RelSym
  | .role idx a b => .role (roles.getD idx.1 .univ) (f a) (f b)
  | .eq a b => .eq (f a) (f b)

@[simp]
lemma DDAtom.evalSyntax_role {l m : ℕ} (roles : List (Role RName)) (f : Fin m → Ind)
    (idx : Fin l) (a b : Fin m) :
    (DDAtom.role idx a b).evalSyntax (CName := CName) (RelSym := RelSym) roles f =
      .role (roles.getD idx.1 .univ) (f a) (f b) := by
  unfold DDAtom.evalSyntax; rfl

@[simp]
lemma DDAtom.evalSyntax_eq {l m : ℕ} (roles : List (Role RName)) (f : Fin m → Ind)
    (a b : Fin m) :
    (DDAtom.eq (l := l) a b).evalSyntax (CName := CName) (RName := RName) (RelSym := RelSym)
        roles f =
      .eq (f a) (f b) := by
  unfold DDAtom.evalSyntax; rfl

/-- Number of atomic roles in a `RoleExpr`. -/
def weightRoleExpr : RoleExpr RName → ℕ
  | .ofRole _ => 1
  | .comp r s => weightRoleExpr r + weightRoleExpr s

@[simp] lemma weightRoleExpr_ofRole (r : Role RName) : weightRoleExpr (.ofRole r) = 1 := by
  conv_lhs => unfold weightRoleExpr; rfl

@[simp] lemma weightRoleExpr_comp (r s : RoleExpr RName) :
    weightRoleExpr (.comp r s) = weightRoleExpr r + weightRoleExpr s := by
  conv_lhs => unfold weightRoleExpr; rfl

lemma weightRoleExpr_pos (r : RoleExpr RName) : 0 < weightRoleExpr r := by
  induction r with
  | ofRole _ => simp
  | comp _ _ ih₁ ih₂ => simp; omega

/-- Inductive weight of a complex concept (`def:formula-weight`, applied to any individual). -/
def weightConcept : Concept CName RName Ind → ℕ
  | .atom _ | .bot | .top => 1
  | .nominal _ | .self _ => 2
  | .neg P | .ex _ P | .all _ P | .atMost _ _ P | .atLeast _ _ P => weightConcept P + 1
  | .dis P Q | .con P Q => max (weightConcept P) (weightConcept Q) + 1

@[simp] lemma weightConcept_atom (C : CName) :
    weightConcept (.atom C : Concept CName RName Ind) = 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_bot :
    weightConcept (.bot : Concept CName RName Ind) = 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_top :
    weightConcept (.top : Concept CName RName Ind) = 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_nominal (a : Ind) :
    weightConcept (.nominal a : Concept CName RName Ind) = 2 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_self (r : Role RName) :
    weightConcept (.self r : Concept CName RName Ind) = 2 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_neg (P : Concept CName RName Ind) :
    weightConcept (.neg P) = weightConcept P + 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_ex (r : Role RName) (P : Concept CName RName Ind) :
    weightConcept (.ex r P) = weightConcept P + 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_all (r : Role RName) (P : Concept CName RName Ind) :
    weightConcept (.all r P) = weightConcept P + 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_atMost (n : ℕ) (r : Role RName) (P : Concept CName RName Ind) :
    weightConcept (.atMost n r P) = weightConcept P + 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_atLeast (n : ℕ) (r : Role RName) (P : Concept CName RName Ind) :
    weightConcept (.atLeast n r P) = weightConcept P + 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_dis (P Q : Concept CName RName Ind) :
    weightConcept (.dis P Q) = max (weightConcept P) (weightConcept Q) + 1 := by
  conv_lhs => unfold weightConcept; rfl
@[simp] lemma weightConcept_con (P Q : Concept CName RName Ind) :
    weightConcept (.con P Q) = max (weightConcept P) (weightConcept Q) + 1 := by
  conv_lhs => unfold weightConcept; rfl

lemma weightConcept_pos (P : Concept CName RName Ind) : 0 < weightConcept P := by
  cases P <;> simp

/-- Inductive weight of an internal formula `a : P` (`def:formula-weight`). -/
def weightIF (x : IntFormula CName RName Ind) : ℕ :=
  weightConcept x.concept

@[simp]
lemma weightIF_def (x : IntFormula CName RName Ind) :
    weightIF x = weightConcept x.concept := by
  unfold weightIF; rfl

/-- Inductive weight of an external formula given the descriptive-definition lookup `schemas`. -/
def weightEF (schemas : RelSym → Option DDRSchema) :
    ExtFormula CName RName Ind RelSym → ℕ
  | .gci P Q => max (weightConcept P) (weightConcept Q) + 1
  | .role _ _ _ | .eq _ _ => 1
  | .negRole _ _ _ | .ineq _ _ => 2
  | .comp r s _ _ => weightRoleExpr r + weightRoleExpr s
  | .rra rel _ =>
    match schemas rel with
    | some sch => 1 + sch.ant.length + sch.con.length
    | none => 1
  | .cria lhs _ => weightRoleExpr lhs + 2

@[simp] lemma weightEF_gci (schemas : RelSym → Option DDRSchema)
    (P Q : Concept CName RName Ind) :
    weightEF schemas (.gci P Q : ExtFormula CName RName Ind RelSym) =
      max (weightConcept P) (weightConcept Q) + 1 := by
  unfold weightEF; rfl

@[simp] lemma weightEF_role (schemas : RelSym → Option DDRSchema) (r : Role RName) (a b : Ind) :
    weightEF schemas (.role r a b : ExtFormula CName RName Ind RelSym) = 1 := by
  unfold weightEF; rfl

@[simp] lemma weightEF_eq (schemas : RelSym → Option DDRSchema) (a b : Ind) :
    weightEF schemas (.eq a b : ExtFormula CName RName Ind RelSym) = 1 := by
  unfold weightEF; rfl

@[simp] lemma weightEF_negRole (schemas : RelSym → Option DDRSchema) (r : Role RName) (a b : Ind) :
    weightEF schemas (.negRole r a b : ExtFormula CName RName Ind RelSym) = 2 := by
  unfold weightEF; rfl

@[simp] lemma weightEF_ineq (schemas : RelSym → Option DDRSchema) (a b : Ind) :
    weightEF schemas (.ineq a b : ExtFormula CName RName Ind RelSym) = 2 := by
  unfold weightEF; rfl

@[simp] lemma weightEF_comp (schemas : RelSym → Option DDRSchema) (r s : RoleExpr RName)
    (a b : Ind) :
    weightEF schemas (.comp r s a b : ExtFormula CName RName Ind RelSym) =
      weightRoleExpr r + weightRoleExpr s := by
  unfold weightEF; rfl

@[simp] lemma weightEF_rra (schemas : RelSym → Option DDRSchema) (rel : RelSym)
    (roles : List (Role RName)) :
    weightEF schemas (.rra rel roles : ExtFormula CName RName Ind RelSym) =
      match schemas rel with
      | some sch => 1 + sch.ant.length + sch.con.length
      | none => 1 := by
  unfold weightEF; rfl

@[simp] lemma weightEF_cria (schemas : RelSym → Option DDRSchema) (lhs : RoleExpr RName)
    (rhs : Role RName) :
    weightEF schemas (.cria lhs rhs : ExtFormula CName RName Ind RelSym) =
      weightRoleExpr lhs + 2 := by
  unfold weightEF; rfl

lemma weightEF_mkRoleAtom (schemas : RelSym → Option DDRSchema) (r : RoleExpr RName) (a b : Ind) :
    weightEF schemas (mkRoleAtom r a b : ExtFormula CName RName Ind RelSym) =
      weightRoleExpr r := by
  cases r <;> simp

lemma weightEF_pos (schemas : RelSym → Option DDRSchema)
    (F : ExtFormula CName RName Ind RelSym) : 0 < weightEF schemas F := by
  cases F with
  | gci _ _ => simp
  | role _ _ _ => simp
  | negRole _ _ _ => simp
  | comp r s _ _ =>
    simp only [weightEF_comp]
    have h₁ := weightRoleExpr_pos r
    omega
  | rra rel _ =>
    simp only [weightEF_rra]
    cases schemas rel with
    | none => simp
    | some _ => simp; omega
  | cria _ _ => simp
  | eq _ _ => simp
  | ineq _ _ => simp

end Helpers

/-! ### Substitutions, Equality Replacement, and Occurring Individuals -/

section Substitutions

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind]

/-- Pointwise substitution `[b / a]` replacing individual `a` by `b`. -/
def substInd (b a x : Ind) : Ind := if x = a then b else x

lemma substInd_def (b a x : Ind) : substInd b a x = if x = a then b else x := by
  unfold substInd; rfl

@[simp] lemma substInd_self (b a : Ind) : substInd b a a = b := by
  rw [substInd_def]; exact ite_eq_left_iff.mpr fun h => (h rfl).elim

@[simp] lemma substInd_of_ne {b a x : Ind} (h : x ≠ a) : substInd b a x = x := by
  rw [substInd_def]; exact ite_eq_right_iff.mpr fun h' => (h h').elim

@[simp] lemma substInd_same (a x : Ind) : substInd a a x = x := by
  rw [substInd_def]
  split_ifs with h <;> simp [h]

lemma substInd_subst_of_ne {b a' a x : Ind} (hx : x ≠ a') :
    substInd b a' (substInd a' a x) = substInd b a x := by
  rw [substInd_def, substInd_def, substInd_def]
  split_ifs with h₁ h₂ <;> simp_all

/-- Apply individual substitution `[b / a]` throughout a complex concept. -/
def substConcept (b a : Ind) : Concept CName RName Ind → Concept CName RName Ind
  | .atom C => .atom C
  | .bot => .bot
  | .top => .top
  | .neg P => .neg (substConcept b a P)
  | .dis P Q => .dis (substConcept b a P) (substConcept b a Q)
  | .con P Q => .con (substConcept b a P) (substConcept b a Q)
  | .ex r P => .ex r (substConcept b a P)
  | .all r P => .all r (substConcept b a P)
  | .nominal c => .nominal (substInd b a c)
  | .atMost n r P => .atMost n r (substConcept b a P)
  | .atLeast n r P => .atLeast n r (substConcept b a P)
  | .self r => .self r

@[simp] lemma substConcept_atom (b a : Ind) (C : CName) :
    substConcept b a (.atom C : Concept CName RName Ind) = .atom C := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_bot (b a : Ind) :
    substConcept b a (.bot : Concept CName RName Ind) = .bot := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_top (b a : Ind) :
    substConcept b a (.top : Concept CName RName Ind) = .top := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_neg (b a : Ind) (P : Concept CName RName Ind) :
    substConcept b a (.neg P) = .neg (substConcept b a P) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_dis (b a : Ind) (P Q : Concept CName RName Ind) :
    substConcept b a (.dis P Q) = .dis (substConcept b a P) (substConcept b a Q) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_con (b a : Ind) (P Q : Concept CName RName Ind) :
    substConcept b a (.con P Q) = .con (substConcept b a P) (substConcept b a Q) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_ex (b a : Ind) (r : Role RName) (P : Concept CName RName Ind) :
    substConcept b a (.ex r P) = .ex r (substConcept b a P) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_all (b a : Ind) (r : Role RName) (P : Concept CName RName Ind) :
    substConcept b a (.all r P) = .all r (substConcept b a P) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_nominal (b a c : Ind) :
    substConcept b a (.nominal c : Concept CName RName Ind) = .nominal (substInd b a c) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_atMost (b a : Ind) (n : ℕ) (r : Role RName)
    (P : Concept CName RName Ind) :
    substConcept b a (.atMost n r P) = .atMost n r (substConcept b a P) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_atLeast (b a : Ind) (n : ℕ) (r : Role RName)
    (P : Concept CName RName Ind) :
    substConcept b a (.atLeast n r P) = .atLeast n r (substConcept b a P) := by
  conv_lhs => unfold substConcept; rfl
@[simp] lemma substConcept_self (b a : Ind) (r : Role RName) :
    substConcept b a (.self r : Concept CName RName Ind) = .self r := by
  conv_lhs => unfold substConcept; rfl

@[simp] lemma substConcept_same (a : Ind) (P : Concept CName RName Ind) :
    substConcept a a P = P := by
  induction P with
  | atom _ | bot | top | self _ => simp
  | neg _ ih | ex _ _ ih | all _ _ ih | atMost _ _ _ ih | atLeast _ _ _ ih => simp [ih]
  | dis _ _ ih₁ ih₂ | con _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | nominal c => simp

@[simp] lemma weightConcept_subst (b a : Ind) (P : Concept CName RName Ind) :
    weightConcept (substConcept b a P) = weightConcept P := by
  induction P with
  | atom _ | bot | top | nominal _ | self _ => simp
  | neg _ ih | ex _ _ ih | all _ _ ih | atMost _ _ _ ih | atLeast _ _ _ ih => simp [ih]
  | dis _ _ ih₁ ih₂ | con _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Apply individual substitution `[b / a]` to an internal formula. -/
def substIF (b a : Ind) (x : IntFormula CName RName Ind) : IntFormula CName RName Ind :=
  ⟨substInd b a x.ind, substConcept b a x.concept⟩

@[simp]
lemma substIF_mk (b a c : Ind) (P : Concept CName RName Ind) :
    substIF b a (⟨c, P⟩ : IntFormula CName RName Ind) =
      ⟨substInd b a c, substConcept b a P⟩ := by
  unfold substIF; rfl

lemma substIF_def (b a : Ind) (x : IntFormula CName RName Ind) :
    substIF b a x = ⟨substInd b a x.ind, substConcept b a x.concept⟩ := by
  unfold substIF; rfl

@[simp]
lemma substIF_ind (b a : Ind) (x : IntFormula CName RName Ind) :
    (substIF b a x).ind = substInd b a x.ind := by
  unfold substIF; rfl

@[simp]
lemma substIF_concept (b a : Ind) (x : IntFormula CName RName Ind) :
    (substIF b a x).concept = substConcept b a x.concept := by
  unfold substIF; rfl

@[simp] lemma substIF_same (a : Ind) (x : IntFormula CName RName Ind) :
    substIF a a x = x := by
  rcases x with ⟨c, P⟩; simp

lemma weightIF_subst (b a : Ind) (x : IntFormula CName RName Ind) :
    weightIF (substIF b a x) = weightIF x := by
  rcases x with ⟨c, P⟩; simp

/-- Apply individual substitution `[b / a]` to an external formula. -/
def substEF (b a : Ind) :
    ExtFormula CName RName Ind RelSym → ExtFormula CName RName Ind RelSym
  | .gci P Q => .gci (substConcept b a P) (substConcept b a Q)
  | .role r x y => .role r (substInd b a x) (substInd b a y)
  | .negRole r x y => .negRole r (substInd b a x) (substInd b a y)
  | .comp r s x y => .comp r s (substInd b a x) (substInd b a y)
  | .rra rel roles => .rra rel roles
  | .cria lhs rhs => .cria lhs rhs
  | .eq x y => .eq (substInd b a x) (substInd b a y)
  | .ineq x y => .ineq (substInd b a x) (substInd b a y)

@[simp] lemma substEF_gci (b a : Ind) (P Q : Concept CName RName Ind) :
    substEF (RelSym := RelSym) b a (.gci P Q) =
      .gci (substConcept b a P) (substConcept b a Q) := by
  unfold substEF; rfl
@[simp] lemma substEF_role (b a : Ind) (r : Role RName) (x y : Ind) :
    substEF (CName := CName) (RelSym := RelSym) b a (.role r x y) =
      .role r (substInd b a x) (substInd b a y) := by
  unfold substEF; rfl
@[simp] lemma substEF_negRole (b a : Ind) (r : Role RName) (x y : Ind) :
    substEF (CName := CName) (RelSym := RelSym) b a (.negRole r x y) =
      .negRole r (substInd b a x) (substInd b a y) := by
  unfold substEF; rfl
@[simp] lemma substEF_comp (b a : Ind) (r s : RoleExpr RName) (x y : Ind) :
    substEF (CName := CName) (RelSym := RelSym) b a (.comp r s x y) =
      .comp r s (substInd b a x) (substInd b a y) := by
  unfold substEF; rfl
@[simp] lemma substEF_rra (b a : Ind) (rel : RelSym) (roles : List (Role RName)) :
    substEF (CName := CName) (Ind := Ind) b a (.rra rel roles) = .rra rel roles := by
  unfold substEF; rfl
@[simp] lemma substEF_cria (b a : Ind) (lhs : RoleExpr RName) (rhs : Role RName) :
    substEF (CName := CName) (Ind := Ind) (RelSym := RelSym) b a (.cria lhs rhs) =
      .cria lhs rhs := by
  unfold substEF; rfl
@[simp] lemma substEF_eq (b a x y : Ind) :
    substEF (CName := CName) (RName := RName) (RelSym := RelSym) b a (.eq x y) =
      .eq (substInd b a x) (substInd b a y) := by
  unfold substEF; rfl
@[simp] lemma substEF_ineq (b a x y : Ind) :
    substEF (CName := CName) (RName := RName) (RelSym := RelSym) b a (.ineq x y) =
      .ineq (substInd b a x) (substInd b a y) := by
  unfold substEF; rfl

lemma substEF_mkRoleAtom (b a : Ind) (r : RoleExpr RName) (x y : Ind) :
    substEF (CName := CName) (RelSym := RelSym) b a (mkRoleAtom r x y) =
      mkRoleAtom r (substInd b a x) (substInd b a y) := by
  cases r <;> simp

@[simp] lemma substEF_same (a : Ind) (F : ExtFormula CName RName Ind RelSym) :
    substEF a a F = F := by
  cases F <;> simp

@[simp] lemma weightEF_subst (schemas : RelSym → Option DDRSchema) (b a : Ind)
    (F : ExtFormula CName RName Ind RelSym) :
    weightEF schemas (substEF b a F) = weightEF schemas F := by
  cases F <;> simp

/-- Apply individual substitution `[b / a]` across all four contexts of a sequent. -/
def substSequent (b a : Ind) (s : Sequent CName RName Ind RelSym) :
    Sequent CName RName Ind RelSym where
  antEF := s.antEF.map (substEF b a)
  antIF := s.antIF.map (substIF b a)
  conIF := s.conIF.map (substIF b a)
  conEF := s.conEF.map (substEF b a)

@[simp] lemma substSequent_antEF (b a : Ind) (s : Sequent CName RName Ind RelSym) :
    (substSequent b a s).antEF = s.antEF.map (substEF b a) := by
  unfold substSequent; rfl
@[simp] lemma substSequent_antIF (b a : Ind) (s : Sequent CName RName Ind RelSym) :
    (substSequent b a s).antIF = s.antIF.map (substIF b a) := by
  unfold substSequent; rfl
@[simp] lemma substSequent_conIF (b a : Ind) (s : Sequent CName RName Ind RelSym) :
    (substSequent b a s).conIF = s.conIF.map (substIF b a) := by
  unfold substSequent; rfl
@[simp] lemma substSequent_conEF (b a : Ind) (s : Sequent CName RName Ind RelSym) :
    (substSequent b a s).conEF = s.conEF.map (substEF b a) := by
  unfold substSequent; rfl

@[simp] lemma substSequent_same (a : Ind) (s : Sequent CName RName Ind RelSym) :
    substSequent a a s = s := by
  ext <;> simp

/-- Finite set of individuals occurring in a complex concept. -/
def indsConcept : Concept CName RName Ind → Finset Ind
  | .atom _ | .bot | .top | .self _ => ∅
  | .neg P | .ex _ P | .all _ P | .atMost _ _ P | .atLeast _ _ P => indsConcept P
  | .dis P Q | .con P Q => indsConcept P ∪ indsConcept Q
  | .nominal a => {a}

@[simp] lemma indsConcept_atom (C : CName) :
    indsConcept (.atom C : Concept CName RName Ind) = ∅ := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_bot :
    indsConcept (.bot : Concept CName RName Ind) = ∅ := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_top :
    indsConcept (.top : Concept CName RName Ind) = ∅ := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_self (r : Role RName) :
    indsConcept (.self r : Concept CName RName Ind) = ∅ := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_neg (P : Concept CName RName Ind) :
    indsConcept (.neg P) = indsConcept P := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_ex (r : Role RName) (P : Concept CName RName Ind) :
    indsConcept (.ex r P) = indsConcept P := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_all (r : Role RName) (P : Concept CName RName Ind) :
    indsConcept (.all r P) = indsConcept P := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_atMost (n : ℕ) (r : Role RName) (P : Concept CName RName Ind) :
    indsConcept (.atMost n r P) = indsConcept P := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_atLeast (n : ℕ) (r : Role RName) (P : Concept CName RName Ind) :
    indsConcept (.atLeast n r P) = indsConcept P := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_dis (P Q : Concept CName RName Ind) :
    indsConcept (.dis P Q) = indsConcept P ∪ indsConcept Q := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_con (P Q : Concept CName RName Ind) :
    indsConcept (.con P Q) = indsConcept P ∪ indsConcept Q := by
  conv_lhs => unfold indsConcept; rfl
@[simp] lemma indsConcept_nominal (a : Ind) :
    indsConcept (.nominal a : Concept CName RName Ind) = {a} := by
  conv_lhs => unfold indsConcept; rfl

/-- Finite set of individuals occurring in an internal formula. -/
def indsIF (x : IntFormula CName RName Ind) : Finset Ind :=
  insert x.ind (indsConcept x.concept)

@[simp] lemma indsIF_def (x : IntFormula CName RName Ind) :
    indsIF x = insert x.ind (indsConcept x.concept) := by
  unfold indsIF; rfl

/-- Finite set of individuals occurring in an external formula. -/
def indsEF : ExtFormula CName RName Ind RelSym → Finset Ind
  | .gci P Q => indsConcept P ∪ indsConcept Q
  | .role _ a b | .negRole _ a b | .comp _ _ a b | .eq a b | .ineq a b => {a, b}
  | .rra _ _ | .cria _ _ => ∅

@[simp] lemma indsEF_gci (P Q : Concept CName RName Ind) :
    indsEF (RelSym := RelSym) (.gci P Q) = indsConcept P ∪ indsConcept Q := by
  unfold indsEF; rfl
@[simp] lemma indsEF_role (r : Role RName) (a b : Ind) :
    indsEF (CName := CName) (RelSym := RelSym) (.role r a b) = {a, b} := by
  unfold indsEF; rfl
@[simp] lemma indsEF_negRole (r : Role RName) (a b : Ind) :
    indsEF (CName := CName) (RelSym := RelSym) (.negRole r a b) = {a, b} := by
  unfold indsEF; rfl
@[simp] lemma indsEF_comp (r s : RoleExpr RName) (a b : Ind) :
    indsEF (CName := CName) (RelSym := RelSym) (.comp r s a b) = {a, b} := by
  unfold indsEF; rfl
@[simp] lemma indsEF_eq (a b : Ind) :
    indsEF (CName := CName) (RName := RName) (RelSym := RelSym) (.eq a b) = {a, b} := by
  unfold indsEF; rfl
@[simp] lemma indsEF_ineq (a b : Ind) :
    indsEF (CName := CName) (RName := RName) (RelSym := RelSym) (.ineq a b) = {a, b} := by
  unfold indsEF; rfl
@[simp] lemma indsEF_rra (rel : RelSym) (roles : List (Role RName)) :
    indsEF (CName := CName) (Ind := Ind) (.rra rel roles) = ∅ := by
  unfold indsEF; rfl
@[simp] lemma indsEF_cria (lhs : RoleExpr RName) (rhs : Role RName) :
    indsEF (CName := CName) (Ind := Ind) (RelSym := RelSym) (.cria lhs rhs) = ∅ := by
  unfold indsEF; rfl

lemma indsEF_mkRoleAtom (r : RoleExpr RName) (a b : Ind) :
    indsEF (CName := CName) (RelSym := RelSym) (mkRoleAtom r a b) = {a, b} := by
  cases r <;> simp

/-- Finite set of all individuals occurring in a multiset sequent. -/
def indsSequent (s : Sequent CName RName Ind RelSym) : Finset Ind :=
  (Multiset.bind s.antEF (fun F => (indsEF F).val)).toFinset ∪
    (Multiset.bind s.antIF (fun X => (indsIF X).val)).toFinset ∪
    (Multiset.bind s.conIF (fun X => (indsIF X).val)).toFinset ∪
    (Multiset.bind s.conEF (fun F => (indsEF F).val)).toFinset

lemma mem_indsSequent_iff {s : Sequent CName RName Ind RelSym} {a : Ind} :
    a ∈ indsSequent s ↔
      (∃ F ∈ s.antEF, a ∈ indsEF F) ∨ (∃ X ∈ s.antIF, a ∈ indsIF X) ∨
      (∃ X ∈ s.conIF, a ∈ indsIF X) ∨ (∃ F ∈ s.conEF, a ∈ indsEF F) := by
  simp [indsSequent, Multiset.mem_bind]

lemma substConcept_of_notMem {b a : Ind} {P : Concept CName RName Ind}
    (h : a ∉ indsConcept P) : substConcept b a P = P := by
  induction P with
  | atom _ | bot | top | self _ => simp
  | neg P ih | ex _ P ih | all _ P ih | atMost _ _ P ih | atLeast _ _ P ih =>
    simp only [indsConcept_neg, indsConcept_ex, indsConcept_all,
      indsConcept_atMost, indsConcept_atLeast] at h
    simp [ih h]
  | dis P Q ihP ihQ | con P Q ihP ihQ =>
    simp only [indsConcept_dis, indsConcept_con, Finset.mem_union, not_or] at h
    simp [ihP h.1, ihQ h.2]
  | nominal c =>
    simp only [indsConcept_nominal, Finset.mem_singleton] at h
    simp [Ne.symm h]

lemma substIF_of_notMem {b a : Ind} {X : IntFormula CName RName Ind}
    (h : a ∉ indsIF X) : substIF b a X = X := by
  rcases X with ⟨c, P⟩
  simp only [indsIF_def, Finset.mem_insert, not_or] at h
  simp [Ne.symm h.1, substConcept_of_notMem h.2]

lemma substEF_of_notMem {b a : Ind} {F : ExtFormula CName RName Ind RelSym}
    (h : a ∉ indsEF F) : substEF b a F = F := by
  cases F with
  | gci P Q =>
    simp only [indsEF_gci, Finset.mem_union, not_or] at h
    simp [substConcept_of_notMem h.1, substConcept_of_notMem h.2]
  | role r x y | negRole r x y | comp r _ x y | eq x y | ineq x y =>
    simp only [indsEF_role, indsEF_negRole, indsEF_comp, indsEF_eq, indsEF_ineq,
      Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [Ne.symm h.1, Ne.symm h.2]
  | rra _ _ | cria _ _ => simp

lemma substSequent_of_notMem {b a : Ind} {s : Sequent CName RName Ind RelSym}
    (h : a ∉ indsSequent s) : substSequent b a s = s := by
  rw [mem_indsSequent_iff] at h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases s with ⟨R, S, P, Q⟩
  ext1 <;> simp only [substSequent_antEF, substSequent_antIF, substSequent_conIF,
    substSequent_conEF]
  · exact (Multiset.map_congr rfl fun F hF => substEF_of_notMem (h1 F hF)).trans
      (Multiset.map_id' R)
  · exact (Multiset.map_congr rfl fun X hX => substIF_of_notMem (h2 X hX)).trans
      (Multiset.map_id' S)
  · exact (Multiset.map_congr rfl fun X hX => substIF_of_notMem (h3 X hX)).trans
      (Multiset.map_id' P)
  · exact (Multiset.map_congr rfl fun F hF => substEF_of_notMem (h4 F hF)).trans
      (Multiset.map_id' Q)

lemma substConcept_subst_of_notMem {b a' a : Ind} {P : Concept CName RName Ind}
    (h : a' ∉ indsConcept P) :
    substConcept b a' (substConcept a' a P) = substConcept b a P := by
  induction P with
  | atom _ | bot | top | self _ => simp
  | neg P ih | ex _ P ih | all _ P ih | atMost _ _ P ih | atLeast _ _ P ih =>
    simp only [indsConcept_neg, indsConcept_ex, indsConcept_all,
      indsConcept_atMost, indsConcept_atLeast] at h
    simp [ih h]
  | dis P Q ihP ihQ | con P Q ihP ihQ =>
    simp only [indsConcept_dis, indsConcept_con, Finset.mem_union, not_or] at h
    simp [ihP h.1, ihQ h.2]
  | nominal c =>
    simp only [indsConcept_nominal, Finset.mem_singleton] at h
    simp [substInd_subst_of_ne (Ne.symm h)]

lemma substIF_subst_of_notMem {b a' a : Ind} {X : IntFormula CName RName Ind}
    (h : a' ∉ indsIF X) :
    substIF b a' (substIF a' a X) = substIF b a X := by
  rcases X with ⟨c, P⟩
  simp only [indsIF_def, Finset.mem_insert, not_or] at h
  simp [substInd_subst_of_ne (Ne.symm h.1), substConcept_subst_of_notMem h.2]

lemma substEF_subst_of_notMem {b a' a : Ind} {F : ExtFormula CName RName Ind RelSym}
    (h : a' ∉ indsEF F) :
    substEF b a' (substEF a' a F) = substEF b a F := by
  cases F with
  | gci P Q =>
    simp only [indsEF_gci, Finset.mem_union, not_or] at h
    simp [substConcept_subst_of_notMem h.1, substConcept_subst_of_notMem h.2]
  | role r x y | negRole r x y | comp r _ x y | eq x y | ineq x y =>
    simp only [indsEF_role, indsEF_negRole, indsEF_comp, indsEF_eq, indsEF_ineq,
      Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [substInd_subst_of_ne (Ne.symm h.1), substInd_subst_of_ne (Ne.symm h.2)]
  | rra _ _ | cria _ _ => simp

lemma substSequent_subst_of_notMem {b a' a : Ind} {s : Sequent CName RName Ind RelSym}
    (h : a' ∉ indsSequent s) :
    substSequent b a' (substSequent a' a s) = substSequent b a s := by
  rw [mem_indsSequent_iff] at h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases s with ⟨R, S, P, Q⟩
  ext1 <;> simp only [substSequent_antEF, substSequent_antIF, substSequent_conIF,
    substSequent_conEF, Multiset.map_map, Function.comp_def]
  · exact Multiset.map_congr rfl fun F hF => substEF_subst_of_notMem (h1 F hF)
  · exact Multiset.map_congr rfl fun X hX => substIF_subst_of_notMem (h2 X hX)
  · exact Multiset.map_congr rfl fun X hX => substIF_subst_of_notMem (h3 X hX)
  · exact Multiset.map_congr rfl fun F hF => substEF_subst_of_notMem (h4 F hF)

lemma indsConcept_subst {b a : Ind} (P : Concept CName RName Ind) :
    indsConcept (substConcept b a P) ⊆ insert b ((indsConcept P).erase a) := by
  induction P with
  | atom _ | bot | top | self _ => simp
  | neg P ih | ex _ P ih | all _ P ih | atMost _ _ P ih | atLeast _ _ P ih => exact ih
  | dis P Q ihP ihQ | con P Q ihP ihQ =>
    intro x hx
    simp only [substConcept_dis, substConcept_con, indsConcept_dis, indsConcept_con,
      Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hmem := ihP hx
      simp only [Finset.mem_insert, Finset.mem_erase, indsConcept_dis, indsConcept_con,
        Finset.mem_union] at hmem ⊢
      rcases hmem with rfl | ⟨hne, hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inl hmem⟩
    · have hmem := ihQ hx
      simp only [Finset.mem_insert, Finset.mem_erase, indsConcept_dis, indsConcept_con,
        Finset.mem_union] at hmem ⊢
      rcases hmem with rfl | ⟨hne, hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hmem⟩
  | nominal c =>
    intro x hx
    simp only [substConcept_nominal, indsConcept_nominal, Finset.mem_singleton] at hx
    by_cases hca : c = a
    · subst hca; simp [hx]
    · simp only [substInd_of_ne hca] at hx
      subst hx; simp [hca]

lemma mem_indsConcept_subst {b a x : Ind} {P : Concept CName RName Ind}
    (hx : x ∈ indsConcept (substConcept b a P)) : x = b ∨ (x ≠ a ∧ x ∈ indsConcept P) := by
  have h := indsConcept_subst P hx
  simpa [Finset.mem_insert, Finset.mem_erase] using h

lemma mem_indsIF_subst {b a x : Ind} {X : IntFormula CName RName Ind}
    (hx : x ∈ indsIF (substIF b a X)) : x = b ∨ (x ≠ a ∧ x ∈ indsIF X) := by
  rcases X with ⟨c, P⟩
  simp only [substIF_mk, indsIF_def, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | hx
  · by_cases hca : c = a
    · subst hca; simp
    · simp [hca]
  · rcases mem_indsConcept_subst hx with rfl | ⟨hne, hmem⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, Or.inr hmem⟩

lemma mem_indsEF_subst {b a x : Ind} {F : ExtFormula CName RName Ind RelSym}
    (hx : x ∈ indsEF (substEF b a F)) : x = b ∨ (x ≠ a ∧ x ∈ indsEF F) := by
  cases F with
  | gci P Q =>
    simp only [substEF_gci, indsEF_gci, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rcases mem_indsConcept_subst hx with rfl | ⟨hne, hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inl hmem⟩
    · rcases mem_indsConcept_subst hx with rfl | ⟨hne, hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hmem⟩
  | role r u v | negRole r u v | comp r _ u v | eq u v | ineq u v =>
    simp only [substEF_role, substEF_negRole, substEF_comp, substEF_eq, substEF_ineq,
      indsEF_role, indsEF_negRole, indsEF_comp, indsEF_eq, indsEF_ineq,
      Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · by_cases hua : u = a
      · subst hua; simp
      · simp [hua]
    · by_cases hva : v = a
      · subst hva; simp
      · simp [hva]
  | rra _ _ | cria _ _ => simp at hx

lemma mem_indsSequent_subst {b a x : Ind} {s : Sequent CName RName Ind RelSym}
    (hx : x ∈ indsSequent (substSequent b a s)) :
    x = b ∨ (x ≠ a ∧ x ∈ indsSequent s) := by
  rw [mem_indsSequent_iff] at hx
  rcases hx with ⟨F, hF, hxF⟩ | ⟨X, hX, hxX⟩ | ⟨X, hX, hxX⟩ | ⟨F, hF, hxF⟩
  · simp only [substSequent_antEF, Multiset.mem_map] at hF
    rcases hF with ⟨F₀, hF₀, rfl⟩
    rcases mem_indsEF_subst hxF with rfl | ⟨hne, hmem⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, mem_indsSequent_iff.mpr (.inl ⟨F₀, hF₀, hmem⟩)⟩
  · simp only [substSequent_antIF, Multiset.mem_map] at hX
    rcases hX with ⟨X₀, hX₀, rfl⟩
    rcases mem_indsIF_subst hxX with rfl | ⟨hne, hmem⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, mem_indsSequent_iff.mpr (.inr (.inl ⟨X₀, hX₀, hmem⟩))⟩
  · simp only [substSequent_conIF, Multiset.mem_map] at hX
    rcases hX with ⟨X₀, hX₀, rfl⟩
    rcases mem_indsIF_subst hxX with rfl | ⟨hne, hmem⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, mem_indsSequent_iff.mpr (.inr (.inr (.inl ⟨X₀, hX₀, hmem⟩)))⟩
  · simp only [substSequent_conEF, Multiset.mem_map] at hF
    rcases hF with ⟨F₀, hF₀, rfl⟩
    rcases mem_indsEF_subst hxF with rfl | ⟨hne, hmem⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, mem_indsSequent_iff.mpr (.inr (.inr (.inr ⟨F₀, hF₀, hmem⟩)))⟩

end Substitutions

section Replacements

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Optional single-coordinate equality replacement `x ↦ x'` where `x' = x` or
`(x = a ∧ x' = b)`. -/
def OptRepl (a b x x' : Ind) : Prop := x' = x ∨ (x = a ∧ x' = b)

lemma optRepl_def (a b x x' : Ind) : OptRepl a b x x' = (x' = x ∨ (x = a ∧ x' = b)) := by
  unfold OptRepl; rfl

lemma OptRepl.refl (a b x : Ind) : OptRepl a b x x := by
  rw [optRepl_def]; exact Or.inl rfl

lemma OptRepl.subst [DecidableEq Ind] {a b x x' : Ind} (c d : Ind) (h : OptRepl a b x x') :
    OptRepl (substInd c d a) (substInd c d b) (substInd c d x) (substInd c d x') := by
  rw [optRepl_def] at h ⊢
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

/-- Coordinatewise replacement of `a` by `b` in an external formula for `(Rep_2(≈))`. -/
inductive ReplaceEF (a b : Ind) :
    ExtFormula CName RName Ind RelSym → ExtFormula CName RName Ind RelSym → Prop
  /-- Replacement in `r(x, y)`. -/
  | role (r : Role RName) {x x' y y' : Ind}
      (hx : OptRepl a b x x') (hy : OptRepl a b y y') :
      ReplaceEF a b (.role r x y) (.role r x' y')
  /-- Replacement in `¬ r(x, y)`. -/
  | negRole (r : Role RName) {x x' y y' : Ind}
      (hx : OptRepl a b x x') (hy : OptRepl a b y y') :
      ReplaceEF a b (.negRole r x y) (.negRole r x' y')
  /-- Replacement in `(r ∘ s)(x, y)`. -/
  | comp (r s : RoleExpr RName) {x x' y y' : Ind}
      (hx : OptRepl a b x x') (hy : OptRepl a b y y') :
      ReplaceEF a b (.comp r s x y) (.comp r s x' y')
  /-- Replacement in `x ≈ y`. -/
  | eq {x x' y y' : Ind}
      (hx : OptRepl a b x x') (hy : OptRepl a b y y') :
      ReplaceEF a b (.eq x y) (.eq x' y')
  /-- Replacement in `x ≉ y`. -/
  | ineq {x x' y y' : Ind}
      (hx : OptRepl a b x x') (hy : OptRepl a b y y') :
      ReplaceEF a b (.ineq x y) (.ineq x' y')
  /-- Identity on non-individual external formulae (`gci`, `rra`, `cria`). -/
  | refl (F : ExtFormula CName RName Ind RelSym) : ReplaceEF a b F F

/-- Coordinatewise replacement restricted to role assertions `r(x, y)` and equalities `x ≈ y`,
preserving height-preserving invertibility of all rules in `G3ALC*`. -/
inductive ReplaceAtomicEF (a b : Ind) :
    ExtFormula CName RName Ind RelSym → ExtFormula CName RName Ind RelSym → Prop
  /-- Replacement in `r(x, y)`. -/
  | role (r : Role RName) {x x' y y' : Ind}
      (hx : OptRepl a b x x') (hy : OptRepl a b y y') :
      ReplaceAtomicEF a b (.role r x y) (.role r x' y')
  /-- Replacement in `x ≈ y`. -/
  | eq {x x' y y' : Ind}
      (hx : OptRepl a b x x') (hy : OptRepl a b y y') :
      ReplaceAtomicEF a b (.eq x y) (.eq x' y')

lemma ReplaceEF.subst [DecidableEq Ind] {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} (h : ReplaceEF a b F F') (c d : Ind) :
    ReplaceEF (substInd c d a) (substInd c d b) (substEF c d F) (substEF c d F') := by
  cases h with
  | role r hx hy => exact .role r (hx.subst c d) (hy.subst c d)
  | negRole r hx hy => exact .negRole r (hx.subst c d) (hy.subst c d)
  | comp r s hx hy => exact .comp r s (hx.subst c d) (hy.subst c d)
  | eq hx hy => exact .eq (hx.subst c d) (hy.subst c d)
  | ineq hx hy => exact .ineq (hx.subst c d) (hy.subst c d)
  | refl F => exact .refl _

lemma ReplaceAtomicEF.subst [DecidableEq Ind] {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} (h : ReplaceAtomicEF a b F F') (c d : Ind) :
    ReplaceAtomicEF (substInd c d a) (substInd c d b) (substEF c d F) (substEF c d F') := by
  cases h with
  | role r hx hy => exact .role r (hx.subst c d) (hy.subst c d)
  | eq hx hy => exact .eq (hx.subst c d) (hy.subst c d)

lemma ReplaceAtomicEF.toReplaceEF {a b : Ind} {F F' : ExtFormula CName RName Ind RelSym}
    (h : ReplaceAtomicEF a b F F') : ReplaceEF a b F F' := by
  cases h with
  | role r hx hy => exact .role r hx hy
  | eq hx hy => exact .eq hx hy

end Replacements

/-! ### Calculus Profiles (`CalcSpec`) and Language Restrictions -/

section CalcSpec

/-- Feature configuration and descriptive-definition table specifying an extension `G3ALC*`. -/
@[ext]
structure CalcSpec (RelSym : Type u₄) : Type u₄ where
  /-- Inclusion of role compositions `(∘_l, ∘_r)`. -/
  hasComp : Bool := false
  /-- Inclusion of simple/complex role inclusions `(cria_l, cria_r)`. -/
  hasCRIA : Bool := false
  /-- Inclusion of nominals `({b}_l^1, {b}_l^2, {b}_r^1, {b}_r^2)`. -/
  hasNom : Bool := false
  /-- Inclusion of inverse roles `(inv(r)_l, …)`. -/
  hasInv : Bool := false
  /-- Inclusion of unqualified number restrictions `(≤ n r_l, …)`. -/
  hasUnqualNum : Bool := false
  /-- Inclusion of qualified number restrictions `(≤ n r. P_l, …)`. -/
  hasQualNum : Bool := false
  /-- Inclusion of equality rules `(≈_l, ≈_r, Euc(≈), Rep_1(≈), Rep_2(≈))`. -/
  hasEq : Bool := false
  /-- Inclusion of inequality rules `(≉_l, ≉_r)`. -/
  hasIneq : Bool := false
  /-- Inclusion of negated role assertions `(¬ R_l, ¬ R_r)`. -/
  hasNegRole : Bool := false
  /-- Inclusion of the universal role `(U_l, U_r)`. -/
  hasUniv : Bool := false
  /-- Inclusion of local reflexivity concepts `(Self_l, Self_r)`. -/
  hasSelf : Bool := false
  /-- Active RRA relation names mapped to their descriptive definition schemata. -/
  ddrSchema : RelSym → Option DDRSchema := fun _ => none

/-- Check whether a descriptive definition schema mentions equality. -/
def DDRSchema.usesEq (sch : DDRSchema) : Bool :=
  sch.ant.any (fun a => match a with | .eq _ _ => true | .role _ _ _ => false) ||
  sch.con.any (fun a => match a with | .eq _ _ => true | .role _ _ _ => false)

lemma DDRSchema.usesEq_def (sch : DDRSchema) :
    sch.usesEq =
      (sch.ant.any (fun a => match a with | .eq _ _ => true | .role _ _ _ => false) ||
       sch.con.any (fun a => match a with | .eq _ _ => true | .role _ _ _ => false)) := by
  unfold DDRSchema.usesEq; rfl

/-- Well-formedness of a calculus profile: rule sets requiring equality or composition include
those supporting rule sets (`body-2.tex` Section 3.2). -/
structure CalcSpec.IsWellFormed {RelSym : Type u₄} (cfg : CalcSpec RelSym) : Prop where
  /-- Nominals require equality rules. -/
  nom_eq : cfg.hasNom = true → cfg.hasEq = true
  /-- Inequalities require equality rules. -/
  ineq_eq : cfg.hasIneq = true → cfg.hasEq = true
  /-- Unqualified number restrictions require equality rules. -/
  unqualNum_eq : cfg.hasUnqualNum = true → cfg.hasEq = true
  /-- Qualified number restrictions require equality rules. -/
  qualNum_eq : cfg.hasQualNum = true → cfg.hasEq = true
  /-- DDRs containing equality atoms require equality rules. -/
  ddr_eq : ∀ rel sch, cfg.ddrSchema rel = some sch → sch.usesEq = true → cfg.hasEq = true

/-- Roles permitted in the DL language specified by `cfg`. -/
def Role.AllowedIn {RName : Type u₂} {RelSym : Type u₄} (cfg : CalcSpec RelSym) :
    Role RName → Prop
  | .atom _ => True
  | .inv r => cfg.hasInv = true ∧ r.AllowedIn cfg
  | .univ => cfg.hasUniv = true

@[simp] lemma Role.allowedIn_atom {RName : Type u₂} {RelSym : Type u₄} (cfg : CalcSpec RelSym)
    (r : RName) : Role.AllowedIn cfg (.atom r) ↔ True := by
  conv_lhs => unfold Role.AllowedIn; rfl

@[simp] lemma Role.allowedIn_inv {RName : Type u₂} {RelSym : Type u₄} (cfg : CalcSpec RelSym)
    (r : Role RName) : Role.AllowedIn cfg (.inv r) ↔ cfg.hasInv = true ∧ r.AllowedIn cfg := by
  conv_lhs => unfold Role.AllowedIn; rfl

@[simp] lemma Role.allowedIn_univ {RName : Type u₂} {RelSym : Type u₄} (cfg : CalcSpec RelSym) :
    Role.AllowedIn cfg (.univ : Role RName) ↔ cfg.hasUniv = true := by
  conv_lhs => unfold Role.AllowedIn; rfl

/-- Role composition chains permitted in `cfg`. -/
def RoleExpr.AllowedIn {RName : Type u₂} {RelSym : Type u₄} (cfg : CalcSpec RelSym) :
    RoleExpr RName → Prop
  | .ofRole r => r.AllowedIn cfg
  | .comp r s => cfg.hasComp = true ∧ r.AllowedIn cfg ∧ s.AllowedIn cfg

@[simp] lemma RoleExpr.allowedIn_ofRole {RName : Type u₂} {RelSym : Type u₄}
    (cfg : CalcSpec RelSym) (r : Role RName) :
    RoleExpr.AllowedIn cfg (.ofRole r) ↔ r.AllowedIn cfg := by
  conv_lhs => unfold RoleExpr.AllowedIn; rfl

@[simp] lemma RoleExpr.allowedIn_comp {RName : Type u₂} {RelSym : Type u₄}
    (cfg : CalcSpec RelSym) (r s : RoleExpr RName) :
    RoleExpr.AllowedIn cfg (.comp r s) ↔
      cfg.hasComp = true ∧ r.AllowedIn cfg ∧ s.AllowedIn cfg := by
  conv_lhs => unfold RoleExpr.AllowedIn; rfl

/-- Complex concepts permitted in the DL language specified by `cfg`. -/
def Concept.AllowedIn {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    (cfg : CalcSpec RelSym) : Concept CName RName Ind → Prop
  | .atom _ | .bot | .top => True
  | .neg P => P.AllowedIn cfg
  | .dis P Q | .con P Q => P.AllowedIn cfg ∧ Q.AllowedIn cfg
  | .ex r P | .all r P => r.AllowedIn cfg ∧ P.AllowedIn cfg
  | .nominal _ => cfg.hasNom = true
  | .atMost _ r P | .atLeast _ r P =>
    r.AllowedIn cfg ∧
      ((cfg.hasQualNum = true ∧ P.AllowedIn cfg) ∨ (cfg.hasUnqualNum = true ∧ P = .top))
  | .self r => cfg.hasSelf = true ∧ r.AllowedIn cfg

@[simp] lemma Concept.allowedIn_atom {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (C : CName) :
    Concept.AllowedIn cfg (.atom C : Concept CName RName Ind) ↔ True := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_bot {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) :
    Concept.AllowedIn cfg (.bot : Concept CName RName Ind) ↔ True := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_top {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) :
    Concept.AllowedIn cfg (.top : Concept CName RName Ind) ↔ True := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_neg {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (P : Concept CName RName Ind) :
    Concept.AllowedIn cfg (.neg P) ↔ P.AllowedIn cfg := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_dis {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (P Q : Concept CName RName Ind) :
    Concept.AllowedIn cfg (.dis P Q) ↔ P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_con {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (P Q : Concept CName RName Ind) :
    Concept.AllowedIn cfg (.con P Q) ↔ P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_ex {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (r : Role RName) (P : Concept CName RName Ind) :
    Concept.AllowedIn cfg (.ex r P) ↔ r.AllowedIn cfg ∧ P.AllowedIn cfg := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_all {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (r : Role RName) (P : Concept CName RName Ind) :
    Concept.AllowedIn cfg (.all r P) ↔ r.AllowedIn cfg ∧ P.AllowedIn cfg := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_nominal {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (a : Ind) :
    Concept.AllowedIn cfg (.nominal a : Concept CName RName Ind) ↔ cfg.hasNom = true := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_atMost {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (n : ℕ) (r : Role RName)
    (P : Concept CName RName Ind) :
    Concept.AllowedIn cfg (.atMost n r P) ↔
      r.AllowedIn cfg ∧
        ((cfg.hasQualNum = true ∧ P.AllowedIn cfg) ∨ (cfg.hasUnqualNum = true ∧ P = .top)) := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_atLeast {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (n : ℕ) (r : Role RName)
    (P : Concept CName RName Ind) :
    Concept.AllowedIn cfg (.atLeast n r P) ↔
      r.AllowedIn cfg ∧
        ((cfg.hasQualNum = true ∧ P.AllowedIn cfg) ∨ (cfg.hasUnqualNum = true ∧ P = .top)) := by
  conv_lhs => unfold Concept.AllowedIn; rfl

@[simp] lemma Concept.allowedIn_self {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (r : Role RName) :
    Concept.AllowedIn cfg (.self r : Concept CName RName Ind) ↔
      cfg.hasSelf = true ∧ r.AllowedIn cfg := by
  conv_lhs => unfold Concept.AllowedIn; rfl

/-- External formulae permitted in the DL language specified by `cfg`. -/
def ExtFormula.AllowedIn {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    (cfg : CalcSpec RelSym) : ExtFormula CName RName Ind RelSym → Prop
  | .gci P Q => P.AllowedIn cfg ∧ Q.AllowedIn cfg
  | .role r _ _ => r.AllowedIn cfg
  | .negRole r _ _ => cfg.hasNegRole = true ∧ r.AllowedIn cfg
  | .comp r s _ _ => cfg.hasComp = true ∧ r.AllowedIn cfg ∧ s.AllowedIn cfg
  | .rra rel roles =>
    ∃ sch, cfg.ddrSchema rel = some sch ∧ roles.length = sch.roleArity ∧
      ∀ r ∈ roles, r.AllowedIn cfg
  | .cria lhs rhs => cfg.hasCRIA = true ∧ lhs.AllowedIn cfg ∧ rhs.AllowedIn cfg
  | .eq _ _ => cfg.hasEq = true
  | .ineq _ _ => cfg.hasIneq = true

@[simp] lemma ExtFormula.allowedIn_gci {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (P Q : Concept CName RName Ind) :
    ExtFormula.AllowedIn cfg (.gci P Q : ExtFormula CName RName Ind RelSym) ↔
      P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
  unfold ExtFormula.AllowedIn; rfl

@[simp] lemma ExtFormula.allowedIn_role {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (r : Role RName) (a b : Ind) :
    ExtFormula.AllowedIn cfg (.role r a b : ExtFormula CName RName Ind RelSym) ↔
      r.AllowedIn cfg := by
  unfold ExtFormula.AllowedIn; rfl

@[simp] lemma ExtFormula.allowedIn_negRole {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (r : Role RName) (a b : Ind) :
    ExtFormula.AllowedIn cfg (.negRole r a b : ExtFormula CName RName Ind RelSym) ↔
      cfg.hasNegRole = true ∧ r.AllowedIn cfg := by
  unfold ExtFormula.AllowedIn; rfl

@[simp] lemma ExtFormula.allowedIn_comp {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (r s : RoleExpr RName) (a b : Ind) :
    ExtFormula.AllowedIn cfg (.comp r s a b : ExtFormula CName RName Ind RelSym) ↔
      cfg.hasComp = true ∧ r.AllowedIn cfg ∧ s.AllowedIn cfg := by
  unfold ExtFormula.AllowedIn; rfl

@[simp] lemma ExtFormula.allowedIn_rra {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (rel : RelSym) (roles : List (Role RName)) :
    ExtFormula.AllowedIn cfg (.rra rel roles : ExtFormula CName RName Ind RelSym) ↔
      ∃ sch, cfg.ddrSchema rel = some sch ∧ roles.length = sch.roleArity ∧
        ∀ r ∈ roles, r.AllowedIn cfg := by
  unfold ExtFormula.AllowedIn; rfl

@[simp] lemma ExtFormula.allowedIn_cria {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (lhs : RoleExpr RName) (rhs : Role RName) :
    ExtFormula.AllowedIn cfg (.cria lhs rhs : ExtFormula CName RName Ind RelSym) ↔
      cfg.hasCRIA = true ∧ lhs.AllowedIn cfg ∧ rhs.AllowedIn cfg := by
  unfold ExtFormula.AllowedIn; rfl

@[simp] lemma ExtFormula.allowedIn_eq {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (a b : Ind) :
    ExtFormula.AllowedIn cfg (.eq a b : ExtFormula CName RName Ind RelSym) ↔
      cfg.hasEq = true := by
  unfold ExtFormula.AllowedIn; rfl

@[simp] lemma ExtFormula.allowedIn_ineq {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (a b : Ind) :
    ExtFormula.AllowedIn cfg (.ineq a b : ExtFormula CName RName Ind RelSym) ↔
      cfg.hasIneq = true := by
  unfold ExtFormula.AllowedIn; rfl

lemma ExtFormula.allowedIn_mkRoleAtom {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (r : RoleExpr RName) (a b : Ind) :
    ExtFormula.AllowedIn cfg (mkRoleAtom r a b : ExtFormula CName RName Ind RelSym) ↔
      r.AllowedIn cfg := by
  cases r <;> simp

/-- Internal formulae permitted in `cfg`. -/
def IntFormula.AllowedIn {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) : Prop :=
  X.concept.AllowedIn cfg

@[simp] lemma IntFormula.allowedIn_def {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    IntFormula.AllowedIn cfg X ↔ X.concept.AllowedIn cfg := by
  unfold IntFormula.AllowedIn; rfl

/-- Sequents whose antecedent and consequent contain only formulae permitted in `cfg`. -/
structure Sequent.AllowedIn {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    (cfg : CalcSpec RelSym) (s : Sequent CName RName Ind RelSym) : Prop where
  antEF_ok : ∀ F ∈ s.antEF, F.AllowedIn cfg
  antIF_ok : ∀ X ∈ s.antIF, X.AllowedIn cfg
  conIF_ok : ∀ X ∈ s.conIF, X.AllowedIn cfg
  conEF_ok : ∀ F ∈ s.conEF, F.AllowedIn cfg

lemma Concept.AllowedIn.subst {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] {cfg : CalcSpec RelSym} {b a : Ind}
    {P : Concept CName RName Ind} (h : P.AllowedIn cfg) : (substConcept b a P).AllowedIn cfg := by
  induction P with
  | atom _ | bot | top => simp
  | neg P ih => simpa using ih h
  | dis P Q ihP ihQ | con P Q ihP ihQ =>
    simp only [Concept.allowedIn_dis, Concept.allowedIn_con] at h ⊢
    exact ⟨ihP h.1, ihQ h.2⟩
  | ex r P ih | all r P ih =>
    simp only [Concept.allowedIn_ex, Concept.allowedIn_all] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | nominal _ => simpa using h
  | atMost n r P ih | atLeast n r P ih =>
    simp only [Concept.allowedIn_atMost, Concept.allowedIn_atLeast] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨hq, hP⟩ | ⟨hu, rfl⟩
    · exact Or.inl ⟨hq, ih hP⟩
    · exact Or.inr ⟨hu, by simp⟩
  | self _ => simpa using h

lemma IntFormula.AllowedIn.subst {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] {cfg : CalcSpec RelSym} {b a : Ind}
    {X : IntFormula CName RName Ind} (h : X.AllowedIn cfg) : (substIF b a X).AllowedIn cfg := by
  simp only [IntFormula.allowedIn_def, substIF_def] at h ⊢
  exact h.subst

lemma ExtFormula.AllowedIn.subst {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] {cfg : CalcSpec RelSym} {b a : Ind}
    {F : ExtFormula CName RName Ind RelSym} (h : F.AllowedIn cfg) :
    (substEF b a F).AllowedIn cfg := by
  cases F with
  | gci P Q =>
    simp only [ExtFormula.allowedIn_gci] at h
    simpa using ⟨h.1.subst, h.2.subst⟩
  | role _ _ _ | negRole _ _ _ | comp _ _ _ _ | rra _ _ | cria _ _ | eq _ _ | ineq _ _ =>
    simpa using h

lemma Sequent.AllowedIn.subst {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] {cfg : CalcSpec RelSym} {b a : Ind}
    {s : Sequent CName RName Ind RelSym} (h : s.AllowedIn cfg) :
    (substSequent b a s).AllowedIn cfg where
  antEF_ok F hF := by
    simp only [substSequent_antEF, Multiset.mem_map] at hF
    rcases hF with ⟨F₀, hF₀, rfl⟩
    exact (h.antEF_ok F₀ hF₀).subst
  antIF_ok X hX := by
    simp only [substSequent_antIF, Multiset.mem_map] at hX
    rcases hX with ⟨X₀, hX₀, rfl⟩
    exact (h.antIF_ok X₀ hX₀).subst
  conIF_ok X hX := by
    simp only [substSequent_conIF, Multiset.mem_map] at hX
    rcases hX with ⟨X₀, hX₀, rfl⟩
    exact (h.conIF_ok X₀ hX₀).subst
  conEF_ok F hF := by
    simp only [substSequent_conEF, Multiset.mem_map] at hF
    rcases hF with ⟨F₀, hF₀, rfl⟩
    exact (h.conEF_ok F₀ hF₀).subst

end CalcSpec

end

end Papers.arxiv_2206_09020
