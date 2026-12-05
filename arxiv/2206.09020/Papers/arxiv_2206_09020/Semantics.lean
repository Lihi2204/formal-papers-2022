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

public import Papers.arxiv_2206_09020.Syntax
public import Mathlib.Data.Set.Card

import Mathlib.Logic.Function.Basic

/-!
# Semantics for Expressive Description Logics, RRAs, and Labelled Sequents

Model-theoretic interpretations for expressive description logics extending `ALC`, semantics of
roles, role composition chains, complex concepts (including nominals, qualified number restrictions
via `Set.encard`, inverse roles, the universal role, and local reflexivity), descriptive definition
schemata for role relational axioms (RRAs), external and internal formulae, sequent satisfaction
and validity, knowledge bases, canonical RRA schemata, individual rebinding, and coordinatewise
equality replacement.

## Main declarations

- `Interpretation`: DL interpretation `(Δ^I, (·)^I)` with a nonempty domain `dom : Type u₅`.
- `Role.interp`, `RoleExpr.interp`, `Concept.interp`: denotational semantics of roles, role
  compositions, and complex concepts, with `mem_atMost_iff_not_injective` and
  `mem_atLeast_iff_exists_injective`.
- `DDAtom.evalSem`, `DDRSchema.Satisfies`: first-order semantics of descriptive definitions.
- `SatisfiesIF`, `SatisfiesEF`, `SatisfiesSequent`, `ValidSequent`: formula and sequent semantics.
- `ModelsTBox`, `ModelsABox`, `ModelsKB`: models of terminological, assertional, and combined
  knowledge bases.
- `transSchema`, `reflSchema`, `irrSchema`, `asySchema`, `disjSchema`, `functSchema`: canonical
  RRA schemata with exact characterization lemmas.
- `Interpretation.rebind`, `Interpretation.rebindFun`, `SatisfiesEF_replaceEF`: individual
  rebinding and coordinatewise equality replacement preservation lemmas.

## Source correspondence

- `body-1.tex`: DL interpretations, models of TBoxes, ABoxes, and
  KBs, and semantic clauses for extensions of `ALC`.
- `body-2.tex`: Descriptive definitions for RRAs and sequent
  satisfaction/validity.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2206_09020

public section

section InterpretationDef

universe u₁ u₂ u₃ u₅

/-- A description logic interpretation `I = (Δ^I, (·)^I)` over concept names `CName`, role
names `RName`, and individual names `Ind`, with nonempty domain `dom : Type u₅`. -/
structure Interpretation (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) :
    Type (max u₁ u₂ u₃ (u₅ + 1)) where
  /-- Nonempty domain of individuals `Δ^I`. -/
  dom : Type u₅
  /-- Nonemptiness witness for `Δ^I`. -/
  nonempty : Nonempty dom
  /-- Interpretation of atomic concept names. -/
  interpC : CName → Set dom
  /-- Interpretation of atomic role names. -/
  interpR : RName → Set (dom × dom)
  /-- Interpretation of individual names. -/
  interpInd : Ind → dom

/-- Canonical `Nonempty` instance on the domain of an `Interpretation`. -/
scoped instance instNonemptyInterpretationDom {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    (I : Interpretation CName RName Ind) : Nonempty I.dom :=
  I.nonempty

end InterpretationDef

universe u₁ u₂ u₃ u₄ u₅

section Denotations

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Interpretation `r^I ⊆ Δ^I × Δ^I` of a DL role. -/
def Role.interp (I : Interpretation CName RName Ind) : Role RName → Set (I.dom × I.dom)
  | .atom r => I.interpR r
  | .inv r => {p | (p.2, p.1) ∈ Role.interp I r}
  | .univ => Set.univ

@[simp]
lemma Role.interp_atom (I : Interpretation CName RName Ind) (r : RName) :
    Role.interp I (.atom r) = I.interpR r := by
  conv_lhs => unfold Role.interp; rfl

@[simp]
lemma Role.interp_inv (I : Interpretation CName RName Ind) (r : Role RName) :
    Role.interp I (.inv r) = {p | (p.2, p.1) ∈ Role.interp I r} := by
  conv_lhs => unfold Role.interp; rfl

@[simp]
lemma Role.interp_univ (I : Interpretation CName RName Ind) :
    Role.interp I (.univ : Role RName) = Set.univ := by
  conv_lhs => unfold Role.interp; rfl

/-- Interpretation of a nonempty chain of role compositions `r₁ ∘ ⋯ ∘ rₙ`. -/
def RoleExpr.interp (I : Interpretation CName RName Ind) : RoleExpr RName → Set (I.dom × I.dom)
  | .ofRole r => Role.interp I r
  | .comp r s => {p | ∃ c, (p.1, c) ∈ RoleExpr.interp I r ∧ (c, p.2) ∈ RoleExpr.interp I s}

@[simp]
lemma RoleExpr.interp_ofRole (I : Interpretation CName RName Ind) (r : Role RName) :
    RoleExpr.interp I (.ofRole r) = Role.interp I r := by
  conv_lhs => unfold RoleExpr.interp; rfl

@[simp]
lemma RoleExpr.interp_comp (I : Interpretation CName RName Ind) (r s : RoleExpr RName) :
    RoleExpr.interp I (.comp r s) =
      {p | ∃ c, (p.1, c) ∈ RoleExpr.interp I r ∧ (c, p.2) ∈ RoleExpr.interp I s} := by
  conv_lhs => unfold RoleExpr.interp; rfl

/-- Interpretation `P^I ⊆ Δ^I` of a complex DL concept, using `Set.encard` for number
restrictions so infinite successor sets never take finite junk values. -/
def Concept.interp (I : Interpretation CName RName Ind) :
    Concept CName RName Ind → Set I.dom
  | .atom C => I.interpC C
  | .bot => ∅
  | .top => Set.univ
  | .neg P => (Concept.interp I P)ᶜ
  | .dis P Q => Concept.interp I P ∪ Concept.interp I Q
  | .con P Q => Concept.interp I P ∩ Concept.interp I Q
  | .ex r P => {a | ∃ b, (a, b) ∈ Role.interp I r ∧ b ∈ Concept.interp I P}
  | .all r P => {a | ∀ b, (a, b) ∈ Role.interp I r → b ∈ Concept.interp I P}
  | .nominal a => {I.interpInd a}
  | .atMost n r P =>
    {a | {b | (a, b) ∈ Role.interp I r ∧ b ∈ Concept.interp I P}.encard ≤ (n : ℕ∞)}
  | .atLeast n r P =>
    {a | (n : ℕ∞) ≤ {b | (a, b) ∈ Role.interp I r ∧ b ∈ Concept.interp I P}.encard}
  | .self r => {a | (a, a) ∈ Role.interp I r}

@[simp]
lemma Concept.interp_atom (I : Interpretation CName RName Ind) (C : CName) :
    Concept.interp I (.atom C) = I.interpC C := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_bot (I : Interpretation CName RName Ind) :
    Concept.interp I .bot = ∅ := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_top (I : Interpretation CName RName Ind) :
    Concept.interp I .top = Set.univ := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_neg (I : Interpretation CName RName Ind) (P : Concept CName RName Ind) :
    Concept.interp I (.neg P) = (Concept.interp I P)ᶜ := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_dis (I : Interpretation CName RName Ind) (P Q : Concept CName RName Ind) :
    Concept.interp I (.dis P Q) = Concept.interp I P ∪ Concept.interp I Q := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_con (I : Interpretation CName RName Ind) (P Q : Concept CName RName Ind) :
    Concept.interp I (.con P Q) = Concept.interp I P ∩ Concept.interp I Q := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_ex (I : Interpretation CName RName Ind) (r : Role RName)
    (P : Concept CName RName Ind) :
    Concept.interp I (.ex r P) = {a | ∃ b, (a, b) ∈ Role.interp I r ∧ b ∈ Concept.interp I P} := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_all (I : Interpretation CName RName Ind) (r : Role RName)
    (P : Concept CName RName Ind) :
    Concept.interp I (.all r P) =
      {a | ∀ b, (a, b) ∈ Role.interp I r → b ∈ Concept.interp I P} := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_nominal (I : Interpretation CName RName Ind) (a : Ind) :
    Concept.interp I (.nominal a) = {I.interpInd a} := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_atMost (I : Interpretation CName RName Ind) (n : ℕ) (r : Role RName)
    (P : Concept CName RName Ind) :
    Concept.interp I (.atMost n r P) =
      {a | {b | (a, b) ∈ Role.interp I r ∧ b ∈ Concept.interp I P}.encard ≤ (n : ℕ∞)} := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_atLeast (I : Interpretation CName RName Ind) (n : ℕ) (r : Role RName)
    (P : Concept CName RName Ind) :
    Concept.interp I (.atLeast n r P) =
      {a | (n : ℕ∞) ≤ {b | (a, b) ∈ Role.interp I r ∧ b ∈ Concept.interp I P}.encard} := by
  conv_lhs => unfold Concept.interp; rfl

@[simp]
lemma Concept.interp_self (I : Interpretation CName RName Ind) (r : Role RName) :
    Concept.interp I (.self r) = {a | (a, a) ∈ Role.interp I r} := by
  conv_lhs => unfold Concept.interp; rfl

/-- Semantic characterization of `(≤ n r. P)` via non-existence of `n + 1` distinct
`r`-successors in `P`. -/
lemma mem_atMost_iff_not_injective {I : Interpretation CName RName Ind} {a : I.dom}
    {n : ℕ} {r : Role RName} {P : Concept CName RName Ind} :
    a ∈ Concept.interp I (.atMost n r P) ↔
      ∀ f : Fin (n + 1) → I.dom,
        (∀ i, (a, f i) ∈ Role.interp I r ∧ f i ∈ Concept.interp I P) → ¬ Function.Injective f := by
  let S : Set I.dom := {b | (a, b) ∈ Role.interp I r ∧ b ∈ Concept.interp I P}
  have hle : S.encard ≤ (n : ℕ∞) ↔ ¬ ((n + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    cases hcard : S.encard with
    | top => simp
    | coe k =>
      norm_cast
      omega
  simp only [Concept.interp_atMost, Set.mem_ofPred_eq]
  rw [hle, Set.le_encard_iff_exists_fin_injective]
  push Not
  rfl

/-- Semantic characterization of `(≥ n r. P)` via existence of `n` distinct `r`-successors
in `P`. -/
lemma mem_atLeast_iff_exists_injective {I : Interpretation CName RName Ind} {a : I.dom}
    {n : ℕ} {r : Role RName} {P : Concept CName RName Ind} :
    a ∈ Concept.interp I (.atLeast n r P) ↔
      ∃ f : Fin n → I.dom,
        Function.Injective f ∧ ∀ i, (a, f i) ∈ Role.interp I r ∧ f i ∈ Concept.interp I P := by
  simp only [Concept.interp_atLeast, Set.mem_ofPred_eq, Set.le_encard_iff_exists_fin_injective]
  exact ⟨fun ⟨f, hf, hinj⟩ => ⟨f, hinj, hf⟩, fun ⟨f, hinj, hf⟩ => ⟨f, hf, hinj⟩⟩

end Denotations

section FormulaSemantics

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Semantic evaluation of a `DDAtom` against a role list and domain assignment. -/
def DDAtom.evalSem (I : Interpretation CName RName Ind) (roles : List (Role RName))
    {l m : ℕ} (g : Fin m → I.dom) : DDAtom l m → Prop
  | .role idx a b => (g a, g b) ∈ Role.interp I (roles.getD idx.1 .univ)
  | .eq a b => g a = g b

@[simp]
lemma DDAtom.evalSem_role (I : Interpretation CName RName Ind) (roles : List (Role RName))
    {l m : ℕ} (g : Fin m → I.dom) (idx : Fin l) (a b : Fin m) :
    (DDAtom.role idx a b).evalSem I roles g ↔
      (g a, g b) ∈ Role.interp I (roles.getD idx.1 .univ) := by
  conv_lhs => unfold DDAtom.evalSem; rfl

@[simp]
lemma DDAtom.evalSem_eq (I : Interpretation CName RName Ind) (roles : List (Role RName))
    {l m : ℕ} (g : Fin m → I.dom) (a b : Fin m) :
    (DDAtom.eq (l := l) a b).evalSem I roles g ↔ g a = g b := by
  conv_lhs => unfold DDAtom.evalSem; rfl

/-- Universal first-order satisfaction of a descriptive definition schema `sch` applied to `roles`
in an interpretation `I`. -/
def DDRSchema.Satisfies (I : Interpretation CName RName Ind) (roles : List (Role RName))
    (sch : DDRSchema) : Prop :=
  ∀ g : Fin sch.varCount → I.dom,
    (∀ F ∈ sch.ant, F.evalSem I roles g) → ∃ G ∈ sch.con, G.evalSem I roles g

lemma ddrSchema_satisfies_iff (I : Interpretation CName RName Ind) (roles : List (Role RName))
    (sch : DDRSchema) :
    sch.Satisfies I roles ↔
      ∀ g : Fin sch.varCount → I.dom,
        (∀ F ∈ sch.ant, F.evalSem I roles g) → ∃ G ∈ sch.con, G.evalSem I roles g := by
  unfold DDRSchema.Satisfies; rfl

/-- Satisfaction `I ⊨ a : P` of an internal formula. -/
def SatisfiesIF (I : Interpretation CName RName Ind) (X : IntFormula CName RName Ind) : Prop :=
  I.interpInd X.ind ∈ Concept.interp I X.concept

@[simp]
lemma satisfiesIF_def (I : Interpretation CName RName Ind) (X : IntFormula CName RName Ind) :
    SatisfiesIF I X ↔ I.interpInd X.ind ∈ Concept.interp I X.concept := by
  unfold SatisfiesIF; rfl

/-- Satisfaction `I ⊨ F` of an external formula relative to an RRA schema table `schemas`. -/
def SatisfiesEF (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind) :
    ExtFormula CName RName Ind RelSym → Prop
  | .gci P Q => Concept.interp I P ⊆ Concept.interp I Q
  | .role r a b => (I.interpInd a, I.interpInd b) ∈ Role.interp I r
  | .negRole r a b => (I.interpInd a, I.interpInd b) ∉ Role.interp I r
  | .comp r s a b => (I.interpInd a, I.interpInd b) ∈ RoleExpr.interp I (.comp r s)
  | .rra rel roles =>
    match schemas rel with
    | some sch => roles.length = sch.roleArity ∧ sch.Satisfies I roles
    | none => False
  | .cria lhs rhs => RoleExpr.interp I lhs ⊆ Role.interp I rhs
  | .eq a b => I.interpInd a = I.interpInd b
  | .ineq a b => I.interpInd a ≠ I.interpInd b

@[simp]
lemma satisfiesEF_gci (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (P Q : Concept CName RName Ind) :
    SatisfiesEF schemas I (.gci P Q) ↔ Concept.interp I P ⊆ Concept.interp I Q := by
  conv_lhs => unfold SatisfiesEF; rfl

@[simp]
lemma satisfiesEF_role (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (r : Role RName) (a b : Ind) :
    SatisfiesEF schemas I (.role r a b) ↔ (I.interpInd a, I.interpInd b) ∈ Role.interp I r := by
  conv_lhs => unfold SatisfiesEF; rfl

@[simp]
lemma satisfiesEF_negRole (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (r : Role RName) (a b : Ind) :
    SatisfiesEF schemas I (.negRole r a b) ↔
      (I.interpInd a, I.interpInd b) ∉ Role.interp I r := by
  conv_lhs => unfold SatisfiesEF; rfl

@[simp]
lemma satisfiesEF_comp (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (r s : RoleExpr RName) (a b : Ind) :
    SatisfiesEF schemas I (.comp r s a b) ↔
      ∃ c, (I.interpInd a, c) ∈ RoleExpr.interp I r ∧
        (c, I.interpInd b) ∈ RoleExpr.interp I s := by
  unfold SatisfiesEF; simp

@[simp]
lemma satisfiesEF_rra (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (rel : RelSym) (roles : List (Role RName)) :
    SatisfiesEF schemas I (.rra rel roles) ↔
      match schemas rel with
      | some sch => roles.length = sch.roleArity ∧ sch.Satisfies I roles
      | none => False := by
  unfold SatisfiesEF; rfl

@[simp]
lemma satisfiesEF_cria (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (lhs : RoleExpr RName) (rhs : Role RName) :
    SatisfiesEF schemas I (.cria lhs rhs) ↔ RoleExpr.interp I lhs ⊆ Role.interp I rhs := by
  conv_lhs => unfold SatisfiesEF; rfl

@[simp]
lemma satisfiesEF_eq (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (a b : Ind) :
    SatisfiesEF schemas I (.eq a b) ↔ I.interpInd a = I.interpInd b := by
  conv_lhs => unfold SatisfiesEF; rfl

@[simp]
lemma satisfiesEF_ineq (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (a b : Ind) :
    SatisfiesEF schemas I (.ineq a b) ↔ I.interpInd a ≠ I.interpInd b := by
  conv_lhs => unfold SatisfiesEF; rfl

lemma satisfiesEF_mkRoleAtom (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (r : RoleExpr RName) (a b : Ind) :
    SatisfiesEF schemas I (mkRoleAtom r a b) ↔
      (I.interpInd a, I.interpInd b) ∈ RoleExpr.interp I r := by
  cases r <;> simp

lemma satisfiesEF_ddAtom_evalSyntax (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (roles : List (Role RName)) {l m : ℕ}
    (f : Fin m → Ind) (A : DDAtom l m) :
    SatisfiesEF schemas I (A.evalSyntax roles f) ↔
      A.evalSem I roles (fun i => I.interpInd (f i)) := by
  cases A <;> simp

/-- Satisfaction `I ⊨ (R, Σ ⊢ Π, Q)` of a labelled DL sequent. -/
def SatisfiesSequent (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (s : Sequent CName RName Ind RelSym) : Prop :=
  ((∀ F ∈ s.antEF, SatisfiesEF schemas I F) ∧ (∀ X ∈ s.antIF, SatisfiesIF I X)) →
    ((∃ X ∈ s.conIF, SatisfiesIF I X) ∨ (∃ F ∈ s.conEF, SatisfiesEF schemas I F))

lemma satisfiesSequent_def (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (s : Sequent CName RName Ind RelSym) :
    SatisfiesSequent schemas I s ↔
      ((∀ F ∈ s.antEF, SatisfiesEF schemas I F) ∧ (∀ X ∈ s.antIF, SatisfiesIF I X)) →
        ((∃ X ∈ s.conIF, SatisfiesIF I X) ∨ (∃ F ∈ s.conEF, SatisfiesEF schemas I F)) := by
  unfold SatisfiesSequent; rfl

lemma satisfiesSequent_iff (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (s : Sequent CName RName Ind RelSym) :
    SatisfiesSequent schemas I s ↔
      ((∀ F ∈ s.antEF, SatisfiesEF schemas I F) ∧ (∀ X ∈ s.antIF, SatisfiesIF I X)) →
        ((∃ X ∈ s.conIF, SatisfiesIF I X) ∨ (∃ F ∈ s.conEF, SatisfiesEF schemas I F)) :=
  satisfiesSequent_def schemas I s

/-- Semantic validity `⊨ Λ` of a sequent across all interpretations with domain in `Type u₃`. -/
def ValidSequent (schemas : RelSym → Option DDRSchema)
    (s : Sequent CName RName Ind RelSym) : Prop :=
  ∀ (I : Interpretation.{u₁, u₂, u₃, u₃} CName RName Ind), SatisfiesSequent schemas I s

lemma validSequent_def (schemas : RelSym → Option DDRSchema)
    (s : Sequent CName RName Ind RelSym) :
    ValidSequent schemas s ↔
      ∀ (I : Interpretation.{u₁, u₂, u₃, u₃} CName RName Ind), SatisfiesSequent schemas I s := by
  unfold ValidSequent; rfl

lemma ValidSequent.satisfies {schemas : RelSym → Option DDRSchema}
    {s : Sequent CName RName Ind RelSym} (h : ValidSequent schemas s)
    (I : Interpretation.{u₁, u₂, u₃, u₃} CName RName Ind) :
    SatisfiesSequent schemas I s :=
  (validSequent_def schemas s).mp h I

/-- An interpretation `I` models a TBox `T` iff it satisfies every axiom in `T`. -/
def ModelsTBox (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (T : TBox CName RName Ind RelSym) : Prop :=
  ∀ F ∈ T, SatisfiesEF schemas I F

lemma modelsTBox_def (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (T : TBox CName RName Ind RelSym) :
    ModelsTBox schemas I T ↔ ∀ F ∈ T, SatisfiesEF schemas I F := by
  unfold ModelsTBox; rfl

lemma modelsTBox_iff (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (T : TBox CName RName Ind RelSym) :
    ModelsTBox schemas I T ↔ ∀ F ∈ T, SatisfiesEF schemas I F :=
  modelsTBox_def schemas I T

/-- An interpretation `I` models an ABox `A` iff it satisfies every concept assertion and role
assertion in `A`. -/
def ModelsABox (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (A : ABox CName RName Ind RelSym) : Prop :=
  (∀ X ∈ A.concepts, SatisfiesIF I X) ∧ (∀ F ∈ A.roles, SatisfiesEF schemas I F)

lemma modelsABox_def (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (A : ABox CName RName Ind RelSym) :
    ModelsABox schemas I A ↔
      (∀ X ∈ A.concepts, SatisfiesIF I X) ∧ (∀ F ∈ A.roles, SatisfiesEF schemas I F) := by
  unfold ModelsABox; rfl

lemma modelsABox_iff (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (A : ABox CName RName Ind RelSym) :
    ModelsABox schemas I A ↔
      (∀ X ∈ A.concepts, SatisfiesIF I X) ∧ (∀ F ∈ A.roles, SatisfiesEF schemas I F) :=
  modelsABox_def schemas I A

/-- An interpretation `I` models a knowledge base `K = (T, A)` iff it models both `T` and `A`. -/
def ModelsKB (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (K : KnowledgeBase CName RName Ind RelSym) : Prop :=
  ModelsTBox schemas I K.tbox ∧ ModelsABox schemas I K.abox

lemma modelsKB_def (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (K : KnowledgeBase CName RName Ind RelSym) :
    ModelsKB schemas I K ↔ ModelsTBox schemas I K.tbox ∧ ModelsABox schemas I K.abox := by
  unfold ModelsKB; rfl

lemma modelsKB_iff (schemas : RelSym → Option DDRSchema) (I : Interpretation CName RName Ind)
    (K : KnowledgeBase CName RName Ind RelSym) :
    ModelsKB schemas I K ↔ ModelsTBox schemas I K.tbox ∧ ModelsABox schemas I K.abox :=
  modelsKB_def schemas I K

end FormulaSemantics

section CanonicalRRAs

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}

/-- Descriptive definition schema for transitivity:
`Trans(r) ↔ ∀ a b c, r(a, b) ∧ r(b, c) → r(a, c)`. -/
@[expose] def transSchema : DDRSchema where
  roleArity := 1
  varCount := 3
  ant := [.role 0 0 1, .role 0 1 2]
  con := [.role 0 0 2]

/-- Descriptive definition schema for reflexivity:
`Ref(r) ↔ ∀ a, ⊤ → r(a, a)`. -/
@[expose] def reflSchema : DDRSchema where
  roleArity := 1
  varCount := 1
  ant := []
  con := [.role 0 0 0]

/-- Descriptive definition schema for irreflexivity:
`Irr(r) ↔ ∀ a, r(a, a) → ⊥`. -/
@[expose] def irrSchema : DDRSchema where
  roleArity := 1
  varCount := 1
  ant := [.role 0 0 0]
  con := []

/-- Descriptive definition schema for asymmetry:
`Asy(r) ↔ ∀ a b, r(a, b) ∧ r(b, a) → ⊥`. -/
@[expose] def asySchema : DDRSchema where
  roleArity := 1
  varCount := 2
  ant := [.role 0 0 1, .role 0 1 0]
  con := []

/-- Descriptive definition schema for role disjointness:
`Dis(r, s) ↔ ∀ a b, r(a, b) ∧ s(a, b) → ⊥`. -/
@[expose] def disjSchema : DDRSchema where
  roleArity := 2
  varCount := 2
  ant := [.role 0 0 1, .role 1 0 1]
  con := []

/-- Descriptive definition schema for role functionality:
`Fun(r) ↔ ∀ a b c, r(a, b) ∧ r(a, c) → b ≈ c`. -/
@[expose] def functSchema : DDRSchema where
  roleArity := 1
  varCount := 3
  ant := [.role 0 0 1, .role 0 0 2]
  con := [.eq 1 2]

lemma transSchema_def :
    transSchema =
      { roleArity := 1, varCount := 3,
        ant := [.role 0 0 1, .role 0 1 2], con := [.role 0 0 2] } := rfl

lemma reflSchema_def :
    reflSchema = { roleArity := 1, varCount := 1, ant := [], con := [.role 0 0 0] } := rfl

lemma irrSchema_def :
    irrSchema = { roleArity := 1, varCount := 1, ant := [.role 0 0 0], con := [] } := rfl

lemma asySchema_def :
    asySchema =
      { roleArity := 1, varCount := 2, ant := [.role 0 0 1, .role 0 1 0], con := [] } := rfl

lemma disjSchema_def :
    disjSchema =
      { roleArity := 2, varCount := 2, ant := [.role 0 0 1, .role 1 0 1], con := [] } := rfl

lemma functSchema_def :
    functSchema =
      { roleArity := 1, varCount := 3,
        ant := [.role 0 0 1, .role 0 0 2], con := [.eq 1 2] } := rfl

lemma transSchema_satisfies_iff (I : Interpretation CName RName Ind) (r : Role RName) :
    transSchema.Satisfies I [r] ↔
      ∀ a b c : I.dom,
        (a, b) ∈ Role.interp I r → (b, c) ∈ Role.interp I r → (a, c) ∈ Role.interp I r := by
  rw [ddrSchema_satisfies_iff]
  unfold transSchema
  constructor
  · intro h a b c hab hbc
    let g : Fin 3 → I.dom
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
    have hg : ∀ F ∈ ([.role 0 0 1, .role 0 1 2] : List (DDAtom 1 3)), F.evalSem I [r] g := by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl <;> simpa [g] using ‹_›
    obtain ⟨G, hG, hGsat⟩ := h g hg
    simp only [List.mem_singleton] at hG
    subst hG
    simpa [g] using hGsat
  · intro h g hg
    refine ⟨.role 0 0 2, by simp, ?_⟩
    have h01 := hg (.role 0 0 1) (by simp)
    have h12 := hg (.role 0 1 2) (by simp)
    simp only [DDAtom.evalSem_role, List.getD_eq_getElem?_getD, Fin.val_zero,
      List.getElem?_cons_zero, Option.getD_some] at h01 h12 ⊢
    exact h (g 0) (g 1) (g 2) h01 h12

lemma reflSchema_satisfies_iff (I : Interpretation CName RName Ind) (r : Role RName) :
    reflSchema.Satisfies I [r] ↔ ∀ a : I.dom, (a, a) ∈ Role.interp I r := by
  rw [ddrSchema_satisfies_iff]
  unfold reflSchema
  constructor
  · intro h a
    obtain ⟨G, hG, hGsat⟩ := h (fun _ => a) (by simp)
    simp only [List.mem_singleton] at hG
    subst hG
    simpa using hGsat
  · intro h g _
    refine ⟨.role 0 0 0, by simp, ?_⟩
    simpa using h (g 0)

lemma irrSchema_satisfies_iff (I : Interpretation CName RName Ind) (r : Role RName) :
    irrSchema.Satisfies I [r] ↔ ∀ a : I.dom, (a, a) ∉ Role.interp I r := by
  rw [ddrSchema_satisfies_iff]
  unfold irrSchema
  constructor
  · intro h a haa
    obtain ⟨G, hG, _⟩ := h (fun _ => a) (by simp [haa])
    simp at hG
  · intro h g hg
    have h00 := hg (.role 0 0 0) (by simp)
    simp only [DDAtom.evalSem_role, List.getD_eq_getElem?_getD, Fin.val_zero,
      List.getElem?_cons_zero, Option.getD_some] at h00
    exact (h (g 0) h00).elim

lemma asySchema_satisfies_iff (I : Interpretation CName RName Ind) (r : Role RName) :
    asySchema.Satisfies I [r] ↔
      ∀ a b : I.dom, (a, b) ∈ Role.interp I r → (b, a) ∉ Role.interp I r := by
  rw [ddrSchema_satisfies_iff]
  unfold asySchema
  constructor
  · intro h a b hab hba
    let g : Fin 2 → I.dom
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
    have hg : ∀ F ∈ ([.role 0 0 1, .role 0 1 0] : List (DDAtom 1 2)), F.evalSem I [r] g := by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl <;> simpa [g] using ‹_›
    obtain ⟨G, hG, _⟩ := h g hg
    simp at hG
  · intro h g hg
    have h01 := hg (.role 0 0 1) (by simp)
    have h10 := hg (.role 0 1 0) (by simp)
    simp only [DDAtom.evalSem_role, List.getD_eq_getElem?_getD, Fin.val_zero,
      List.getElem?_cons_zero, Option.getD_some] at h01 h10
    exact (h (g 0) (g 1) h01 h10).elim

lemma disjSchema_satisfies_iff (I : Interpretation CName RName Ind) (r s : Role RName) :
    disjSchema.Satisfies I [r, s] ↔ Role.interp I r ∩ Role.interp I s = ∅ := by
  rw [ddrSchema_satisfies_iff, Set.eq_empty_iff_forall_notMem]
  unfold disjSchema
  constructor
  · intro h p ⟨hpr, hps⟩
    let g : Fin 2 → I.dom
      | ⟨0, _⟩ => p.1
      | ⟨1, _⟩ => p.2
    have hg : ∀ F ∈ ([.role 0 0 1, .role 1 0 1] : List (DDAtom 2 2)), F.evalSem I [r, s] g := by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · simpa [g] using hpr
      · simpa [g] using hps
    obtain ⟨G, hG, _⟩ := h g hg
    simp at hG
  · intro h g hg
    have h0 := hg (.role 0 0 1) (by simp)
    have h1 := hg (.role 1 0 1) (by simp)
    simp only [DDAtom.evalSem_role, List.getD_eq_getElem?_getD, Fin.val_zero, Fin.val_one,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1
    exact (h (g 0, g 1) ⟨h0, h1⟩).elim

lemma functSchema_satisfies_iff (I : Interpretation CName RName Ind) (r : Role RName) :
    functSchema.Satisfies I [r] ↔
      ∀ a b c : I.dom, (a, b) ∈ Role.interp I r → (a, c) ∈ Role.interp I r → b = c := by
  rw [ddrSchema_satisfies_iff]
  unfold functSchema
  constructor
  · intro h a b c hab hac
    let g : Fin 3 → I.dom
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
    have hg : ∀ F ∈ ([.role 0 0 1, .role 0 0 2] : List (DDAtom 1 3)), F.evalSem I [r] g := by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl <;> simpa [g] using ‹_›
    obtain ⟨G, hG, hGsat⟩ := h g hg
    simp only [List.mem_singleton] at hG
    subst hG
    simpa [g] using hGsat
  · intro h g hg
    refine ⟨.eq 1 2, by simp, ?_⟩
    have h01 := hg (.role 0 0 1) (by simp)
    have h02 := hg (.role 0 0 2) (by simp)
    simp only [DDAtom.evalSem_role, List.getD_eq_getElem?_getD, Fin.val_zero,
      List.getElem?_cons_zero, Option.getD_some] at h01 h02
    simpa using h (g 0) (g 1) (g 2) h01 h02

end CanonicalRRAs

section RebindAndReplacement

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

section RebindCongr

private abbrev withInterpInd (I : Interpretation CName RName Ind) (ι : Ind → I.dom) :
    Interpretation CName RName Ind where
  dom := I.dom
  nonempty := I.nonempty
  interpC := I.interpC
  interpR := I.interpR
  interpInd := ι

private lemma role_interp_withInterpInd (I : Interpretation CName RName Ind) (ι : Ind → I.dom)
    (r : Role RName) : Role.interp (withInterpInd I ι) r = Role.interp I r := by
  induction r with
  | atom _ => rfl
  | inv _ ih => simp [ih]
  | univ => rfl

private lemma roleExpr_interp_withInterpInd (I : Interpretation CName RName Ind) (ι : Ind → I.dom)
    (r : RoleExpr RName) : RoleExpr.interp (withInterpInd I ι) r = RoleExpr.interp I r := by
  induction r with
  | ofRole r => simp [role_interp_withInterpInd]
  | comp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma ddrSchema_satisfies_withInterpInd (I : Interpretation CName RName Ind)
    (ι : Ind → I.dom) (roles : List (Role RName)) (sch : DDRSchema) :
    sch.Satisfies (withInterpInd I ι) roles ↔ sch.Satisfies I roles := by
  have hatom : ∀ {l m} (g : Fin m → I.dom) (A : DDAtom l m),
      A.evalSem (withInterpInd I ι) roles g ↔ A.evalSem I roles g := by
    intro l m g A
    cases A <;> simp [role_interp_withInterpInd]
  simp [ddrSchema_satisfies_iff, hatom]

section WithDecidableEq

variable [DecidableEq Ind]

private lemma concept_interp_congr_withInterpInd (I : Interpretation CName RName Ind)
    (ι : Ind → I.dom) {P : Concept CName RName Ind}
    (h : ∀ x ∈ indsConcept P, ι x = I.interpInd x) :
    Concept.interp (withInterpInd I ι) P = Concept.interp I P := by
  induction P with
  | atom _ | bot | top => rfl
  | neg P ih =>
    simp only [indsConcept_neg] at h
    simp [ih h]
  | dis P Q ihP ihQ =>
    simp only [indsConcept_dis, Finset.mem_union] at h
    simp [ihP (fun x hx => h x (.inl hx)), ihQ (fun x hx => h x (.inr hx))]
  | con P Q ihP ihQ =>
    simp only [indsConcept_con, Finset.mem_union] at h
    simp [ihP (fun x hx => h x (.inl hx)), ihQ (fun x hx => h x (.inr hx))]
  | ex r P ih =>
    simp only [indsConcept_ex] at h
    simp [role_interp_withInterpInd, ih h]
  | all r P ih =>
    simp only [indsConcept_all] at h
    simp [role_interp_withInterpInd, ih h]
  | nominal a =>
    simp only [Concept.interp_nominal, Set.singleton_eq_singleton_iff]
    exact h a (by simp)
  | atMost n r P ih =>
    simp only [indsConcept_atMost] at h
    simp [role_interp_withInterpInd, ih h]
  | atLeast n r P ih =>
    simp only [indsConcept_atLeast] at h
    simp [role_interp_withInterpInd, ih h]
  | self r =>
    simp [role_interp_withInterpInd]

private lemma satisfiesIF_congr_withInterpInd (I : Interpretation CName RName Ind)
    (ι : Ind → I.dom) {X : IntFormula CName RName Ind}
    (h : ∀ x ∈ indsIF X, ι x = I.interpInd x) :
    SatisfiesIF (withInterpInd I ι) X ↔ SatisfiesIF I X := by
  simp only [indsIF_def, Finset.mem_insert] at h
  simp only [satisfiesIF_def]
  have hind : ι X.ind = I.interpInd X.ind := h X.ind (.inl rfl)
  rw [hind, concept_interp_congr_withInterpInd I ι (fun x hx => h x (.inr hx))]

private lemma satisfiesEF_congr_withInterpInd (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (ι : Ind → I.dom)
    {F : ExtFormula CName RName Ind RelSym} (h : ∀ x ∈ indsEF F, ι x = I.interpInd x) :
    SatisfiesEF schemas (withInterpInd I ι) F ↔ SatisfiesEF schemas I F := by
  cases F with
  | gci P Q =>
    simp only [indsEF_gci, Finset.mem_union] at h
    simp [concept_interp_congr_withInterpInd I ι (fun x hx => h x (.inl hx)),
      concept_interp_congr_withInterpInd I ι (fun x hx => h x (.inr hx))]
  | role r a b =>
    have ha : ι a = I.interpInd a := h a (by simp)
    have hb : ι b = I.interpInd b := h b (by simp)
    simp [ha, hb, role_interp_withInterpInd]
  | negRole r a b =>
    have ha : ι a = I.interpInd a := h a (by simp)
    have hb : ι b = I.interpInd b := h b (by simp)
    simp [ha, hb, role_interp_withInterpInd]
  | comp r s a b =>
    have ha : ι a = I.interpInd a := h a (by simp)
    have hb : ι b = I.interpInd b := h b (by simp)
    simp [ha, hb, roleExpr_interp_withInterpInd]
  | rra rel roles =>
    simp only [satisfiesEF_rra]
    cases schemas rel with
    | none => rfl
    | some sch => simp [ddrSchema_satisfies_withInterpInd]
  | cria lhs rhs =>
    simp [roleExpr_interp_withInterpInd, role_interp_withInterpInd]
  | eq a b =>
    have ha : ι a = I.interpInd a := h a (by simp)
    have hb : ι b = I.interpInd b := h b (by simp)
    simp [ha, hb]
  | ineq a b =>
    have ha : ι a = I.interpInd a := h a (by simp)
    have hb : ι b = I.interpInd b := h b (by simp)
    simp [ha, hb]

private lemma satisfiesSequent_congr_withInterpInd (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (ι : Ind → I.dom)
    {s : Sequent CName RName Ind RelSym} (h : ∀ x ∈ indsSequent s, ι x = I.interpInd x) :
    SatisfiesSequent schemas (withInterpInd I ι) s ↔ SatisfiesSequent schemas I s := by
  have hmem := fun x (hx : _) => h x ((mem_indsSequent_iff).mpr hx)
  have h1 : ∀ F ∈ s.antEF,
      SatisfiesEF schemas (withInterpInd I ι) F ↔ SatisfiesEF schemas I F :=
    fun F hF => satisfiesEF_congr_withInterpInd schemas I ι
      (fun x hx => hmem x (.inl ⟨F, hF, hx⟩))
  have h2 : ∀ X ∈ s.antIF, SatisfiesIF (withInterpInd I ι) X ↔ SatisfiesIF I X :=
    fun X hX => satisfiesIF_congr_withInterpInd I ι (fun x hx => hmem x (.inr (.inl ⟨X, hX, hx⟩)))
  have h3 : ∀ X ∈ s.conIF, SatisfiesIF (withInterpInd I ι) X ↔ SatisfiesIF I X :=
    fun X hX => satisfiesIF_congr_withInterpInd I ι
      (fun x hx => hmem x (.inr (.inr (.inl ⟨X, hX, hx⟩))))
  have h4 : ∀ F ∈ s.conEF,
      SatisfiesEF schemas (withInterpInd I ι) F ↔ SatisfiesEF schemas I F :=
    fun F hF => satisfiesEF_congr_withInterpInd schemas I ι
      (fun x hx => hmem x (.inr (.inr (.inr ⟨F, hF, hx⟩))))
  simp only [satisfiesSequent_iff]
  constructor
  · intro hs ⟨hantEF, hantIF⟩
    rcases hs ⟨fun F hF => (h1 F hF).mpr (hantEF F hF),
      fun X hX => (h2 X hX).mpr (hantIF X hX)⟩ with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, (h3 X hX).mp hsat⟩
    · exact .inr ⟨F, hF, (h4 F hF).mp hsat⟩
  · intro hs ⟨hantEF, hantIF⟩
    rcases hs ⟨fun F hF => (h1 F hF).mp (hantEF F hF),
      fun X hX => (h2 X hX).mp (hantIF X hX)⟩ with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, (h3 X hX).mpr hsat⟩
    · exact .inr ⟨F, hF, (h4 F hF).mpr hsat⟩

end WithDecidableEq

end RebindCongr

section SingleRebind

variable [DecidableEq Ind]

/-- Rebind individual `b` to domain element `d` while keeping `dom`, `interpC`, `interpR` fixed. -/
@[expose] def Interpretation.rebind (I : Interpretation CName RName Ind) (b : Ind) (d : I.dom) :
    Interpretation CName RName Ind where
  dom := I.dom
  nonempty := I.nonempty
  interpC := I.interpC
  interpR := I.interpR
  interpInd := fun x => if x = b then d else I.interpInd x

@[simp]
lemma Interpretation.rebind_interpC (I : Interpretation CName RName Ind) (b : Ind) (d : I.dom)
    (C : CName) : (I.rebind b d).interpC C = I.interpC C := rfl

@[simp]
lemma Interpretation.rebind_interpR (I : Interpretation CName RName Ind) (b : Ind) (d : I.dom)
    (r : RName) : (I.rebind b d).interpR r = I.interpR r := rfl

@[simp]
lemma Interpretation.rebind_interpInd_self (I : Interpretation CName RName Ind) (b : Ind)
    (d : I.dom) : (I.rebind b d).interpInd b = d := by
  simp [Interpretation.rebind]

lemma Interpretation.rebind_interpInd_of_ne (I : Interpretation CName RName Ind) {b x : Ind}
    (d : I.dom) (hx : x ≠ b) : (I.rebind b d).interpInd x = I.interpInd x := by
  simp [Interpretation.rebind, hx]

@[simp]
lemma Role.interp_rebind (I : Interpretation CName RName Ind) (b : Ind) (d : I.dom)
    (r : Role RName) : Role.interp (I.rebind b d) r = Role.interp I r :=
  role_interp_withInterpInd I _ r

@[simp]
lemma RoleExpr.interp_rebind (I : Interpretation CName RName Ind) (b : Ind) (d : I.dom)
    (r : RoleExpr RName) : RoleExpr.interp (I.rebind b d) r = RoleExpr.interp I r :=
  roleExpr_interp_withInterpInd I _ r

@[simp]
lemma DDRSchema.satisfies_rebind (I : Interpretation CName RName Ind) (b : Ind) (d : I.dom)
    (roles : List (Role RName)) (sch : DDRSchema) :
    sch.Satisfies (I.rebind b d) roles ↔ sch.Satisfies I roles :=
  ddrSchema_satisfies_withInterpInd I _ roles sch

lemma Concept.interp_rebind_of_notMem (I : Interpretation CName RName Ind) {b : Ind} (d : I.dom)
    {P : Concept CName RName Ind} (hb : b ∉ indsConcept P) :
    Concept.interp (I.rebind b d) P = Concept.interp I P :=
  concept_interp_congr_withInterpInd I _ fun _ hx =>
    ite_eq_right_iff.mpr fun hxb => (hb (hxb ▸ hx)).elim

lemma SatisfiesIF_rebind_of_notMem (I : Interpretation CName RName Ind) {b : Ind} (d : I.dom)
    {X : IntFormula CName RName Ind} (hb : b ∉ indsIF X) :
    SatisfiesIF (I.rebind b d) X ↔ SatisfiesIF I X :=
  satisfiesIF_congr_withInterpInd I _ fun _ hx =>
    ite_eq_right_iff.mpr fun hxb => (hb (hxb ▸ hx)).elim

lemma SatisfiesEF_rebind_of_notMem (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) {b : Ind} (d : I.dom)
    {F : ExtFormula CName RName Ind RelSym} (hb : b ∉ indsEF F) :
    SatisfiesEF schemas (I.rebind b d) F ↔ SatisfiesEF schemas I F :=
  satisfiesEF_congr_withInterpInd schemas I _ fun _ hx =>
    ite_eq_right_iff.mpr fun hxb => (hb (hxb ▸ hx)).elim

lemma SatisfiesSequent_rebind_of_notMem (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) {b : Ind} (d : I.dom)
    {s : Sequent CName RName Ind RelSym} (hb : b ∉ indsSequent s) :
    SatisfiesSequent schemas (I.rebind b d) s ↔ SatisfiesSequent schemas I s :=
  satisfiesSequent_congr_withInterpInd schemas I _ fun _ hx =>
    ite_eq_right_iff.mpr fun hxb => (hb (hxb ▸ hx)).elim

end SingleRebind

section FamilyRebind

variable [DecidableEq Ind]

/-- Auxiliary individual-interpretation update for `Interpretation.rebindFun`. -/
def Interpretation.rebindInd (I : Interpretation CName RName Ind) :
    ∀ {m : ℕ}, (Fin m → Ind) → (Fin m → I.dom) → Ind → I.dom
  | 0, _, _, x => I.interpInd x
  | _ + 1, f, g, x =>
    if x = f 0 then g 0 else Interpretation.rebindInd I (fun i => f i.succ) (fun i => g i.succ) x

/-- Simultaneously rebind a family of individuals `f : Fin m → Ind` to domain elements
`g : Fin m → I.dom` (taking the earliest index on collisions). -/
@[expose] def Interpretation.rebindFun {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) : Interpretation CName RName Ind where
  dom := I.dom
  nonempty := I.nonempty
  interpC := I.interpC
  interpR := I.interpR
  interpInd := Interpretation.rebindInd I f g

@[simp]
lemma Interpretation.rebindFun_interpC {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) (C : CName) :
    (I.rebindFun f g).interpC C = I.interpC C := rfl

@[simp]
lemma Interpretation.rebindFun_interpR {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) (r : RName) :
    (I.rebindFun f g).interpR r = I.interpR r := rfl

@[simp]
lemma Role.interp_rebindFun {m : ℕ} (I : Interpretation CName RName Ind) (f : Fin m → Ind)
    (g : Fin m → I.dom) (r : Role RName) :
    Role.interp (I.rebindFun f g) r = Role.interp I r :=
  role_interp_withInterpInd I _ r

@[simp]
lemma RoleExpr.interp_rebindFun {m : ℕ} (I : Interpretation CName RName Ind) (f : Fin m → Ind)
    (g : Fin m → I.dom) (r : RoleExpr RName) :
    RoleExpr.interp (I.rebindFun f g) r = RoleExpr.interp I r :=
  roleExpr_interp_withInterpInd I _ r

@[simp]
lemma DDRSchema.satisfies_rebindFun {m : ℕ} (I : Interpretation CName RName Ind) (f : Fin m → Ind)
    (g : Fin m → I.dom) (roles : List (Role RName)) (sch : DDRSchema) :
    sch.Satisfies (I.rebindFun f g) roles ↔ sch.Satisfies I roles :=
  ddrSchema_satisfies_withInterpInd I _ roles sch

private lemma rebindInd_apply (I : Interpretation CName RName Ind) :
    ∀ {m : ℕ} {f : Fin m → Ind} (g : Fin m → I.dom),
      Function.Injective f → ∀ i, Interpretation.rebindInd I f g (f i) = g i
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, f, g, hfinj, i => by
    cases i using Fin.cases with
    | zero => simp [Interpretation.rebindInd]
    | succ j =>
      have hne : f j.succ ≠ f 0 := fun h => by
        have := hfinj h
        simp at this
      conv_lhs => unfold Interpretation.rebindInd
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
      exact rebindInd_apply I (fun k => g k.succ) (hfinj.comp (Fin.succ_injective _)) j

private lemma rebindInd_of_ne (I : Interpretation CName RName Ind) :
    ∀ {m : ℕ} (f : Fin m → Ind) (g : Fin m → I.dom) {x : Ind},
      (∀ i, x ≠ f i) → Interpretation.rebindInd I f g x = I.interpInd x
  | 0, _, _, _, _ => by conv_lhs => unfold Interpretation.rebindInd; rfl
  | _ + 1, f, g, x, hx => by
    conv_lhs => unfold Interpretation.rebindInd
    rw [ite_eq_right_iff.mpr fun h => (hx 0 h).elim]
    exact rebindInd_of_ne I (fun i => f i.succ) (fun i => g i.succ) (fun i => hx i.succ)

lemma Interpretation.rebindFun_interpInd_apply {m : ℕ} (I : Interpretation CName RName Ind)
    {f : Fin m → Ind} (g : Fin m → I.dom) (hfinj : Function.Injective f) (i : Fin m) :
    (I.rebindFun f g).interpInd (f i) = g i :=
  rebindInd_apply I g hfinj i

lemma Interpretation.rebindFun_interpInd_of_ne {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) {x : Ind} (hx : ∀ i, x ≠ f i) :
    (I.rebindFun f g).interpInd x = I.interpInd x :=
  rebindInd_of_ne I f g hx

lemma Interpretation.rebindFun_interpInd_of_notMem {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) {x : Ind} (hx : x ∉ Set.range f) :
    (I.rebindFun f g).interpInd x = I.interpInd x :=
  rebindInd_of_ne I f g fun i h => hx ⟨i, h.symm⟩

lemma Concept.interp_rebindFun_of_forall_notMem {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) {P : Concept CName RName Ind}
    (hf : ∀ i, f i ∉ indsConcept P) :
    Concept.interp (I.rebindFun f g) P = Concept.interp I P :=
  concept_interp_congr_withInterpInd I _ fun _ hx =>
    rebindInd_of_ne I f g fun i h => hf i (h ▸ hx)

lemma Concept.interp_rebindFun_of_disjoint {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) {P : Concept CName RName Ind}
    (hf : Disjoint (Finset.univ.image f) (indsConcept P)) :
    Concept.interp (I.rebindFun f g) P = Concept.interp I P :=
  Concept.interp_rebindFun_of_forall_notMem I f g fun i =>
    Finset.disjoint_left.mp hf (Finset.mem_image_of_mem f (Finset.mem_univ i))

lemma SatisfiesIF_rebindFun_of_forall_notMem {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) {X : IntFormula CName RName Ind}
    (hf : ∀ i, f i ∉ indsIF X) :
    SatisfiesIF (I.rebindFun f g) X ↔ SatisfiesIF I X :=
  satisfiesIF_congr_withInterpInd I _ fun _ hx =>
    rebindInd_of_ne I f g fun i h => hf i (h ▸ hx)

lemma SatisfiesIF_rebindFun_of_disjoint {m : ℕ} (I : Interpretation CName RName Ind)
    (f : Fin m → Ind) (g : Fin m → I.dom) {X : IntFormula CName RName Ind}
    (hf : Disjoint (Finset.univ.image f) (indsIF X)) :
    SatisfiesIF (I.rebindFun f g) X ↔ SatisfiesIF I X :=
  SatisfiesIF_rebindFun_of_forall_notMem I f g fun i =>
    Finset.disjoint_left.mp hf (Finset.mem_image_of_mem f (Finset.mem_univ i))

lemma SatisfiesEF_rebindFun_of_forall_notMem {m : ℕ} (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (f : Fin m → Ind) (g : Fin m → I.dom)
    {F : ExtFormula CName RName Ind RelSym} (hf : ∀ i, f i ∉ indsEF F) :
    SatisfiesEF schemas (I.rebindFun f g) F ↔ SatisfiesEF schemas I F :=
  satisfiesEF_congr_withInterpInd schemas I _ fun _ hx =>
    rebindInd_of_ne I f g fun i h => hf i (h ▸ hx)

lemma SatisfiesEF_rebindFun_of_disjoint {m : ℕ} (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (f : Fin m → Ind) (g : Fin m → I.dom)
    {F : ExtFormula CName RName Ind RelSym}
    (hf : Disjoint (Finset.univ.image f) (indsEF F)) :
    SatisfiesEF schemas (I.rebindFun f g) F ↔ SatisfiesEF schemas I F :=
  SatisfiesEF_rebindFun_of_forall_notMem schemas I f g fun i =>
    Finset.disjoint_left.mp hf (Finset.mem_image_of_mem f (Finset.mem_univ i))

lemma SatisfiesSequent_rebindFun_of_forall_notMem {m : ℕ} (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (f : Fin m → Ind) (g : Fin m → I.dom)
    {s : Sequent CName RName Ind RelSym} (hf : ∀ i, f i ∉ indsSequent s) :
    SatisfiesSequent schemas (I.rebindFun f g) s ↔ SatisfiesSequent schemas I s :=
  satisfiesSequent_congr_withInterpInd schemas I _ fun _ hx =>
    rebindInd_of_ne I f g fun i h => hf i (h ▸ hx)

lemma SatisfiesSequent_rebindFun_of_disjoint {m : ℕ} (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (f : Fin m → Ind) (g : Fin m → I.dom)
    {s : Sequent CName RName Ind RelSym}
    (hf : Disjoint (Finset.univ.image f) (indsSequent s)) :
    SatisfiesSequent schemas (I.rebindFun f g) s ↔ SatisfiesSequent schemas I s :=
  SatisfiesSequent_rebindFun_of_forall_notMem schemas I f g fun i =>
    Finset.disjoint_left.mp hf (Finset.mem_image_of_mem f (Finset.mem_univ i))

end FamilyRebind

section SubstitutionAndReplacement

private lemma optRepl_interpInd {I : Interpretation CName RName Ind} {a b x x' : Ind}
    (hab : I.interpInd a = I.interpInd b) (h : OptRepl a b x x') :
    I.interpInd x' = I.interpInd x := by
  rw [optRepl_def] at h
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · exact hab.symm

/-- Coordinatewise equality replacement `ReplaceEF a b F F'` preserves satisfaction whenever
`I.interpInd a = I.interpInd b`. -/
lemma SatisfiesEF_replaceEF (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) {a b : Ind}
    (hab : I.interpInd a = I.interpInd b) {F F' : ExtFormula CName RName Ind RelSym}
    (h : ReplaceEF a b F F') :
    SatisfiesEF schemas I F ↔ SatisfiesEF schemas I F' := by
  cases h with
  | role r hx hy =>
    simp [optRepl_interpInd hab hx, optRepl_interpInd hab hy]
  | negRole r hx hy =>
    simp [optRepl_interpInd hab hx, optRepl_interpInd hab hy]
  | comp r s hx hy =>
    simp [optRepl_interpInd hab hx, optRepl_interpInd hab hy]
  | eq hx hy =>
    simp [optRepl_interpInd hab hx, optRepl_interpInd hab hy]
  | ineq hx hy =>
    simp [optRepl_interpInd hab hx, optRepl_interpInd hab hy]
  | refl _ => exact Iff.rfl

/-- Atomic equality replacement `ReplaceAtomicEF a b F F'` preserves satisfaction whenever
`I.interpInd a = I.interpInd b`. -/
lemma SatisfiesEF_replaceAtomicEF (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) {a b : Ind}
    (hab : I.interpInd a = I.interpInd b) {F F' : ExtFormula CName RName Ind RelSym}
    (h : ReplaceAtomicEF a b F F') :
    SatisfiesEF schemas I F ↔ SatisfiesEF schemas I F' :=
  SatisfiesEF_replaceEF schemas I hab h.toReplaceEF

section SubstSemantics

variable [DecidableEq Ind]

lemma Concept.interp_subst (I : Interpretation CName RName Ind) (b a : Ind)
    (P : Concept CName RName Ind) :
    Concept.interp I (substConcept b a P) = Concept.interp (I.rebind a (I.interpInd b)) P := by
  induction P with
  | atom _ => simp only [substConcept_atom, Concept.interp_atom, Interpretation.rebind_interpC]
  | bot => simp only [substConcept_bot, Concept.interp_bot]; rfl
  | top => simp only [substConcept_top, Concept.interp_top]; rfl
  | self _ => simp only [substConcept_self, Concept.interp_self, Role.interp_rebind]; rfl
  | neg _ ih => simp only [substConcept_neg, Concept.interp_neg, ih]; rfl
  | dis _ _ ih₁ ih₂ => simp only [substConcept_dis, Concept.interp_dis, ih₁, ih₂]; rfl
  | con _ _ ih₁ ih₂ => simp only [substConcept_con, Concept.interp_con, ih₁, ih₂]; rfl
  | ex _ _ ih =>
    simp only [substConcept_ex, Concept.interp_ex, Role.interp_rebind, ih]; rfl
  | all _ _ ih =>
    simp only [substConcept_all, Concept.interp_all, Role.interp_rebind, ih]; rfl
  | atMost _ _ _ ih =>
    simp only [substConcept_atMost, Concept.interp_atMost, Role.interp_rebind, ih]; rfl
  | atLeast _ _ _ ih =>
    simp only [substConcept_atLeast, Concept.interp_atLeast, Role.interp_rebind, ih]; rfl
  | nominal c =>
    simp only [substConcept_nominal, Concept.interp_nominal]
    rw [substInd_def]
    split_ifs with hca
    · subst hca; simp only [Interpretation.rebind_interpInd_self]; rfl
    · rw [Interpretation.rebind_interpInd_of_ne _ _ hca]; rfl

lemma SatisfiesIF_subst (I : Interpretation CName RName Ind) (b a : Ind)
    (X : IntFormula CName RName Ind) :
    SatisfiesIF I (substIF b a X) ↔ SatisfiesIF (I.rebind a (I.interpInd b)) X := by
  rcases X with ⟨c, P⟩
  simp only [substIF_mk, satisfiesIF_def, Concept.interp_subst]
  rw [substInd_def]
  split_ifs with hca
  · subst hca; simp only [Interpretation.rebind_interpInd_self]; exact Iff.rfl
  · rw [Interpretation.rebind_interpInd_of_ne _ _ hca]; exact Iff.rfl

lemma SatisfiesEF_subst (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (b a : Ind)
    (F : ExtFormula CName RName Ind RelSym) :
    SatisfiesEF schemas I (substEF b a F) ↔
      SatisfiesEF schemas (I.rebind a (I.interpInd b)) F := by
  have hind : ∀ x, I.interpInd (substInd b a x) = (I.rebind a (I.interpInd b)).interpInd x := by
    intro x
    rw [substInd_def]
    split_ifs with hxa
    · subst hxa; simp
    · rw [Interpretation.rebind_interpInd_of_ne _ _ hxa]
  cases F with
  | gci P Q =>
    simp only [substEF_gci, satisfiesEF_gci, Concept.interp_subst]; exact Iff.rfl
  | role _ x y =>
    simp only [substEF_role, satisfiesEF_role, Role.interp_rebind, hind x, hind y]; exact Iff.rfl
  | negRole _ x y =>
    simp only [substEF_negRole, satisfiesEF_negRole, Role.interp_rebind, hind x, hind y]
    exact Iff.rfl
  | comp _ _ x y =>
    simp only [substEF_comp, satisfiesEF_comp, RoleExpr.interp_rebind, hind x, hind y]
    exact Iff.rfl
  | rra rel roles =>
    simp only [substEF_rra, satisfiesEF_rra]
    cases schemas rel <;> simp
  | cria _ _ =>
    simp only [substEF_cria, satisfiesEF_cria, RoleExpr.interp_rebind, Role.interp_rebind]
    exact Iff.rfl
  | eq x y =>
    simp only [substEF_eq, satisfiesEF_eq, hind x, hind y]; exact Iff.rfl
  | ineq x y =>
    simp only [substEF_ineq, satisfiesEF_ineq, hind x, hind y]; exact Iff.rfl

lemma SatisfiesSequent_subst (schemas : RelSym → Option DDRSchema)
    (I : Interpretation CName RName Ind) (b a : Ind)
    (s : Sequent CName RName Ind RelSym) :
    SatisfiesSequent schemas I (substSequent b a s) ↔
      SatisfiesSequent schemas (I.rebind a (I.interpInd b)) s := by
  simp only [satisfiesSequent_iff, substSequent_antEF, substSequent_antIF,
    substSequent_conIF, substSequent_conEF, Multiset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, SatisfiesEF_subst, SatisfiesIF_subst]

end SubstSemantics

end SubstitutionAndReplacement

end RebindAndReplacement

end

end Papers.arxiv_2206_09020

