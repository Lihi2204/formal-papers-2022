module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Basic

/-!
# Preliminaries for Planning with Horn Description Logic Ontologies

This module formalizes the logical preliminaries of Borgwardt et al. (`arXiv:2203.09361`,
Section 2): relational vocabularies, ground states (ABoxes), first-order interpretations and
formulas under both closed-world and open-world semantics, conjunctive queries (CQs), unions of
conjunctive queries (UCQs), instance queries (IQs), extended conjunctive queries (ECQs),
stratified Datalog¬ programs and their stratum-by-stratum least Herbrand models, and
Definition 1 (`IsDatalogNegRewritable`).
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Helper Lemmas on `List.foldr` Unions -/

private theorem mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (l : List α) (b : β) :
    b ∈ l.foldr (fun x acc => f x ∪ acc) ∅ ↔ ∃ x ∈ l, b ∈ f x := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨x, hx, hbx⟩)
      · exact ⟨hd, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hbx⟩
    · rintro ⟨x, rfl | hx, hbx⟩
      · exact Or.inl hbx
      · exact Or.inr ⟨x, hx, hbx⟩

private theorem mem_foldr_insert_iff {α β : Type*} [DecidableEq β] (f : α → β)
    (l : List α) (b : β) :
    b ∈ l.foldr (fun x acc => insert (f x) acc) (∅ : Finset β) ↔ ∃ x ∈ l, b = f x := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_insert, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨hd, Or.inl rfl, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, rfl⟩

/-! ### Vocabularies, Terms, Ground Atoms, and States -/

/-- A predicate symbol carrying its identifier and arity. -/
structure PredSym where
  /-- Predicate identifier. -/
  id : ℕ
  /-- Predicate arity. -/
  arity : ℕ
  deriving DecidableEq, Repr

/-- A first-order term: either a variable or a constant (object). -/
inductive Term where
  /-- A variable indexed by a natural number. -/
  | var (v : ℕ)
  /-- An object constant indexed by a natural number. -/
  | const (c : ℕ)
  deriving DecidableEq, Repr

/-- Evaluate a term under a variable assignment into objects. -/
@[expose]
def Term.eval (θ : ℕ → ℕ) : Term → ℕ
  | .var v => θ v
  | .const c => c

/-- A non-ground relational atom `p(t₁, ..., tₖ)`. -/
structure Atom where
  /-- Predicate symbol. -/
  pred : PredSym
  /-- Argument terms. -/
  args : List Term
  deriving DecidableEq, Repr

/-- A ground atom `p(c₁, ..., cₖ)`. -/
structure GroundAtom where
  /-- Predicate symbol. -/
  pred : PredSym
  /-- Ground object arguments. -/
  args : List ℕ
  deriving DecidableEq, Repr

/-- Instantiate a non-ground atom under a variable assignment. -/
@[expose]
def Atom.ground (θ : ℕ → ℕ) (a : Atom) : GroundAtom :=
  ⟨a.pred, a.args.map (Term.eval θ)⟩

/-- Rename predicates inside an atom. -/
@[expose]
def Atom.mapPred (f : PredSym → PredSym) (a : Atom) : Atom :=
  ⟨f a.pred, a.args⟩

/-- Rename predicates inside a ground atom. -/
@[expose]
def GroundAtom.mapPred (f : PredSym → PredSym) (a : GroundAtom) : GroundAtom :=
  ⟨f a.pred, a.args⟩

/-- Variables occurring in a term. -/
@[expose]
def Term.vars : Term → Finset ℕ
  | .var v => {v}
  | .const _ => ∅

/-- Constants occurring in a term. -/
@[expose]
def Term.consts : Term → Finset ℕ
  | .var _ => ∅
  | .const c => {c}

/-- Variables occurring in an atom. -/
@[expose]
def Atom.vars (a : Atom) : Finset ℕ :=
  a.args.foldr (fun t acc => t.vars ∪ acc) ∅

/-- Constants occurring in an atom. -/
@[expose]
def Atom.consts (a : Atom) : Finset ℕ :=
  a.args.foldr (fun t acc => t.consts ∪ acc) ∅

theorem Atom.mem_vars_iff (a : Atom) (v : ℕ) :
    v ∈ a.vars ↔ Term.var v ∈ a.args := by
  rw [Atom.vars, mem_foldr_union_iff]
  constructor
  · rintro ⟨t, ht, hv⟩
    cases t with
    | var w =>
      simp only [Term.vars, Finset.mem_singleton] at hv
      subst hv
      exact ht
    | const _ => simp [Term.vars] at hv
  · intro h
    exact ⟨.var v, h, by simp [Term.vars]⟩

theorem Atom.mem_consts_iff (a : Atom) (c : ℕ) :
    c ∈ a.consts ↔ Term.const c ∈ a.args := by
  rw [Atom.consts, mem_foldr_union_iff]
  constructor
  · rintro ⟨t, ht, hc⟩
    cases t with
    | var _ => simp [Term.consts] at hc
    | const d =>
      simp only [Term.consts, Finset.mem_singleton] at hc
      subst hc
      exact ht
  · intro h
    exact ⟨.const c, h, by simp [Term.consts]⟩

/-- A state (ABox) is a finite list of ground atoms. -/
abbrev State := List GroundAtom

/-- The active domain `O(s)` of all objects occurring in a state `s`. -/
@[expose]
def State.adom (s : State) : Finset ℕ :=
  s.foldr (fun a acc => a.args.toFinset ∪ acc) ∅

theorem mem_adom_of_mem_state {s : State} {a : GroundAtom} {c : ℕ}
    (ha : a ∈ s) (hc : c ∈ a.args) : c ∈ s.adom := by
  rw [State.adom, mem_foldr_union_iff]
  exact ⟨a, ha, List.mem_toFinset.mpr hc⟩

/-! ### First-Order Interpretations and Formulas -/

/-- Predicate interpretation on tuples over domain `Δ`. -/
@[expose]
def TupleRel (Δ : Type*) : Type _ := List Δ → Prop

/-- A first-order interpretation over a domain `Δ`. -/
structure Interpretation (Δ : Type*) where
  /-- Interpretation of object constants. -/
  const : ℕ → Δ
  /-- Interpretation of predicate symbols as relations on tuples. -/
  interp : PredSym → TupleRel Δ

/-- Evaluate a term in an interpretation `I` under variable valuation `ν`. -/
@[expose]
def Term.evalOW {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) : Term → Δ
  | .var v => ν v
  | .const c => I.const c

/-- First-order formulas over relational predicates and equality. -/
inductive FOFormula where
  /-- Logical truth. -/
  | top
  /-- Logical falsehood. -/
  | bot
  /-- Atomic formula. -/
  | atom (a : Atom)
  /-- Equality between terms. -/
  | eq (t₁ t₂ : Term)
  /-- Negation. -/
  | not (φ : FOFormula)
  /-- Conjunction. -/
  | and (φ ψ : FOFormula)
  /-- Disjunction. -/
  | or (φ ψ : FOFormula)
  /-- Existential quantification over variable `v`. -/
  | ex (v : ℕ) (φ : FOFormula)
  /-- Universal quantification over variable `v`. -/
  | all (v : ℕ) (φ : FOFormula)
  deriving DecidableEq, Repr

/-- Implication shorthand `φ → ψ`. -/
@[expose]
def FOFormula.imp (φ ψ : FOFormula) : FOFormula :=
  .or (.not φ) ψ

/-- Big conjunction of a list of FO formulas. -/
@[expose]
def FOFormula.bigAnd (fs : List FOFormula) : FOFormula :=
  fs.foldr FOFormula.and FOFormula.top

/-- Closed-world satisfaction of an FO formula in a set of ground atoms `M` over domain `O`. -/
@[expose]
def FOFormula.evalCW (O : Finset ℕ) (M : Set GroundAtom) :
    (ℕ → ℕ) → FOFormula → Prop
  | _, .top => True
  | _, .bot => False
  | θ, .atom a => a.ground θ ∈ M
  | θ, .eq t₁ t₂ => t₁.eval θ = t₂.eval θ
  | θ, .not φ => ¬ φ.evalCW O M θ
  | θ, .and φ ψ => φ.evalCW O M θ ∧ ψ.evalCW O M θ
  | θ, .or φ ψ => φ.evalCW O M θ ∨ ψ.evalCW O M θ
  | θ, .ex v φ => ∃ o ∈ O, φ.evalCW O M (Function.update θ v o)
  | θ, .all v φ => ∀ o ∈ O, φ.evalCW O M (Function.update θ v o)

theorem FOFormula.evalCW_bigAnd (O : Finset ℕ) (M : Set GroundAtom) (θ : ℕ → ℕ)
    (fs : List FOFormula) :
    (FOFormula.bigAnd fs).evalCW O M θ ↔ ∀ φ ∈ fs, φ.evalCW O M θ := by
  induction fs with
  | nil => simp [FOFormula.bigAnd, FOFormula.evalCW]
  | cons hd tl ih =>
    simp only [FOFormula.bigAnd, List.foldr_cons, FOFormula.evalCW, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ => ih

/-- Open-world satisfaction of an FO formula in an interpretation `I`. -/
@[expose]
def FOFormula.evalOW {Δ : Type*} (I : Interpretation Δ) :
    (ℕ → Δ) → FOFormula → Prop
  | _, .top => True
  | _, .bot => False
  | ν, .atom a => I.interp a.pred (a.args.map (Term.evalOW I ν))
  | ν, .eq t₁ t₂ => t₁.evalOW I ν = t₂.evalOW I ν
  | ν, .not φ => ¬ φ.evalOW I ν
  | ν, .and φ ψ => φ.evalOW I ν ∧ ψ.evalOW I ν
  | ν, .or φ ψ => φ.evalOW I ν ∨ ψ.evalOW I ν
  | ν, .ex v φ => ∃ d : Δ, φ.evalOW I (Function.update ν v d)
  | ν, .all v φ => ∀ d : Δ, φ.evalOW I (Function.update ν v d)

/-- Constants occurring in an FO formula. -/
@[expose]
def FOFormula.consts : FOFormula → Finset ℕ
  | .top | .bot => ∅
  | .atom a => a.consts
  | .eq t₁ t₂ => t₁.consts ∪ t₂.consts
  | .not φ => φ.consts
  | .and φ ψ | .or φ ψ => φ.consts ∪ ψ.consts
  | .ex _ φ | .all _ φ => φ.consts

/-- Predicates occurring in an FO formula. -/
@[expose]
def FOFormula.preds : FOFormula → Finset PredSym
  | .top | .bot | .eq _ _ => ∅
  | .atom a => {a.pred}
  | .not φ => φ.preds
  | .and φ ψ | .or φ ψ => φ.preds ∪ ψ.preds
  | .ex _ φ | .all _ φ => φ.preds

/-- Free variables occurring in an FO formula. -/
@[expose]
def FOFormula.freeVars : FOFormula → Finset ℕ
  | .top | .bot => ∅
  | .atom a => a.vars
  | .eq t₁ t₂ => t₁.vars ∪ t₂.vars
  | .not φ => φ.freeVars
  | .and φ ψ | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex v φ | .all v φ => φ.freeVars.erase v

/-- Predicate occurrences `(p, pos)` in the negation normal form (NNF) of an FO formula,
starting at polarity `pos` (`true` = positive, `false` = negated). -/
@[expose]
def FOFormula.nnfPredOccs (pos : Bool) : FOFormula → List (PredSym × Bool)
  | .top | .bot | .eq _ _ => []
  | .atom a => [(a.pred, pos)]
  | .not φ => φ.nnfPredOccs (!pos)
  | .and φ ψ | .or φ ψ => φ.nnfPredOccs pos ++ ψ.nnfPredOccs pos
  | .ex _ φ | .all _ φ => φ.nnfPredOccs pos

theorem FOFormula.evalCW_mono_clamp (O : Finset ℕ) (Mprev M₁ M₂ : Set GroundAtom)
    (stratum : PredSym → ℕ) (k : ℕ) (hsub : M₁ ⊆ M₂) :
    ∀ (φ : FOFormula) (pos : Bool) (θ : ℕ → ℕ),
      (∀ qb ∈ φ.nnfPredOccs pos,
        if qb.2 then stratum qb.1 ≤ k else stratum qb.1 < k) →
      let C₁ : Set GroundAtom := { x | if stratum x.pred < k then x ∈ Mprev else x ∈ M₁ }
      let C₂ : Set GroundAtom := { x | if stratum x.pred < k then x ∈ Mprev else x ∈ M₂ }
      (if pos then φ.evalCW O C₁ θ → φ.evalCW O C₂ θ
       else φ.evalCW O C₂ θ → φ.evalCW O C₁ θ) := by
  intro φ
  induction φ with
  | top | bot => intro pos θ _; cases pos <;> simp [FOFormula.evalCW]
  | eq t₁ t₂ => intro pos θ _; cases pos <;> simp [FOFormula.evalCW]
  | atom a =>
    intro pos θ hocc
    have ha := hocc (a.pred, pos) (by simp [FOFormula.nnfPredOccs])
    cases pos with
    | true =>
      simp only [↓reduceIte] at ha ⊢
      intro hmem
      change (if stratum (a.ground θ).pred < k then a.ground θ ∈ Mprev else a.ground θ ∈ M₁) at hmem
      change (if stratum (a.ground θ).pred < k then a.ground θ ∈ Mprev else a.ground θ ∈ M₂)
      split_ifs at hmem ⊢
      · exact hmem
      · exact hsub hmem
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
      intro hmem
      change (if stratum (a.ground θ).pred < k then a.ground θ ∈ Mprev else a.ground θ ∈ M₂) at hmem
      change (if stratum (a.ground θ).pred < k then a.ground θ ∈ Mprev else a.ground θ ∈ M₁)
      have hlt : stratum (a.ground θ).pred < k := ha
      simp only [hlt, ↓reduceIte] at hmem ⊢
      exact hmem
  | not φ ih =>
    intro pos θ hocc
    have h1 := ih (!pos) θ hocc
    cases pos <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      FOFormula.evalCW] at h1 ⊢ <;> exact mt h1
  | and φ ψ ih1 ih2 =>
    intro pos θ hocc
    have h1 := ih1 pos θ (fun qb h => hocc qb (List.mem_append_left _ h))
    have h2 := ih2 pos θ (fun qb h => hocc qb (List.mem_append_right _ h))
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW] at h1 h2 ⊢
    · exact fun ⟨a, b⟩ => ⟨h1 a, h2 b⟩
    · exact fun ⟨a, b⟩ => ⟨h1 a, h2 b⟩
  | or φ ψ ih1 ih2 =>
    intro pos θ hocc
    have h1 := ih1 pos θ (fun qb h => hocc qb (List.mem_append_left _ h))
    have h2 := ih2 pos θ (fun qb h => hocc qb (List.mem_append_right _ h))
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW] at h1 h2 ⊢
    · exact Or.imp h1 h2
    · exact Or.imp h1 h2
  | ex v φ ih =>
    intro pos θ hocc
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW]
    · rintro ⟨o, ho, h⟩
      have h1 := ih false (Function.update θ v o) hocc
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact ⟨o, ho, h1 h⟩
    · rintro ⟨o, ho, h⟩
      have h1 := ih true (Function.update θ v o) hocc
      simp only [↓reduceIte] at h1
      exact ⟨o, ho, h1 h⟩
  | all v φ ih =>
    intro pos θ hocc
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW]
    · intro h o ho
      have h1 := ih false (Function.update θ v o) hocc
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1 (h o ho)
    · intro h o ho
      have h1 := ih true (Function.update θ v o) hocc
      simp only [↓reduceIte] at h1
      exact h1 (h o ho)

theorem FOFormula.evalCW_congr_set (O : Finset ℕ) (M₁ M₂ : Set GroundAtom) (θ : ℕ → ℕ)
    (φ : FOFormula) (h : ∀ a, a.pred ∈ φ.preds → (a ∈ M₁ ↔ a ∈ M₂)) :
    φ.evalCW O M₁ θ ↔ φ.evalCW O M₂ θ := by
  induction φ generalizing θ with
  | top | bot | eq _ _ => rfl
  | atom a =>
    exact h (a.ground θ) (by simp [FOFormula.preds, Atom.ground])
  | not φ ih =>
    exact not_congr (ih θ fun x hx => h x hx)
  | and φ ψ ih1 ih2 =>
    exact and_congr
      (ih1 θ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 θ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    exact or_congr
      (ih1 θ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 θ fun x hx => h x (Finset.mem_union_right _ hx))
  | ex v φ ih =>
    exact exists_congr fun o => and_congr_right fun _ => ih (Function.update θ v o) h
  | all v φ ih =>
    exact forall_congr' fun o => forall_congr' fun _ => ih (Function.update θ v o) h

/-- Substitute variables in a term via a mapping. -/
@[expose]
def Term.subst (σ : ℕ → Term) : Term → Term
  | .var v => σ v
  | .const c => .const c

/-- Substitute variables in an atom. -/
@[expose]
def Atom.subst (σ : ℕ → Term) (a : Atom) : Atom :=
  ⟨a.pred, a.args.map (Term.subst σ)⟩

/-- Rename predicates inside an FO formula. -/
@[expose]
def FOFormula.mapPred (f : PredSym → PredSym) : FOFormula → FOFormula
  | .top => .top
  | .bot => .bot
  | .atom a => .atom (a.mapPred f)
  | .eq t₁ t₂ => .eq t₁ t₂
  | .not φ => .not (φ.mapPred f)
  | .and φ ψ => .and (φ.mapPred f) (ψ.mapPred f)
  | .or φ ψ => .or (φ.mapPred f) (ψ.mapPred f)
  | .ex v φ => .ex v (φ.mapPred f)
  | .all v φ => .all v (φ.mapPred f)

/-- A general TBox is a finite list of first-order sentences. -/
abbrev TBox := List FOFormula

/-- An interpretation `I` satisfies a state (ABox) `s`. -/
@[expose]
def Interpretation.satisfiesState {Δ : Type*} (I : Interpretation Δ) (s : State) : Prop :=
  ∀ a ∈ s, I.interp a.pred (a.args.map I.const)

/-- An interpretation `I` satisfies a TBox `T`. -/
@[expose]
def Interpretation.satisfiesTBox {Δ : Type*} (I : Interpretation Δ) (T : TBox) : Prop :=
  ∀ φ ∈ T, ∀ ν : ℕ → Δ, φ.evalOW I ν

/-- Consistency of a state `s` together with a TBox `T`. -/
@[expose]
def Consistent (s : State) (T : TBox) : Prop :=
  ∃ (Δ : Type) (_ : Nonempty Δ) (I : Interpretation Δ),
    I.satisfiesState s ∧ I.satisfiesTBox T

/-- Standard unary predicate symbol for concept name `c`. -/
@[expose]
def conceptPred (c : ℕ) : PredSym := ⟨c, 1⟩

/-- Standard binary predicate symbol for role name `r`. -/
@[expose]
def rolePred (r : ℕ) : PredSym := ⟨r, 2⟩

/-! ### Conjunctive Queries, UCQs, IQs, and ECQs -/

/-- An atom of a conjunctive query over DL unary/binary predicates plus `⊤` and `⊥`. -/
inductive CQAtom where
  /-- Universal concept `⊤(t)`. -/
  | top (t : Term)
  /-- Bottom concept `⊥(t)`. -/
  | bot (t : Term)
  /-- Unary concept atom `C(t)`. -/
  | concept (c : ℕ) (t : Term)
  /-- Binary role atom `r(t₁, t₂)`. -/
  | role (r : ℕ) (t₁ t₂ : Term)
  deriving DecidableEq, Repr

/-- Open-world evaluation of a CQ atom. -/
@[expose]
def CQAtom.evalOW {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) : CQAtom → Prop
  | .top _ => True
  | .bot _ => False
  | .concept c t => I.interp (conceptPred c) [t.evalOW I ν]
  | .role r t₁ t₂ => I.interp (rolePred r) [t₁.evalOW I ν, t₂.evalOW I ν]

/-- Constants occurring in a CQ atom. -/
@[expose]
def CQAtom.consts : CQAtom → Finset ℕ
  | .top t | .bot t | .concept _ t => t.consts
  | .role _ t₁ t₂ => t₁.consts ∪ t₂.consts

/-- Variables occurring in a CQ atom. -/
@[expose]
def CQAtom.vars : CQAtom → Finset ℕ
  | .top t | .bot t | .concept _ t => t.vars
  | .role _ t₁ t₂ => t₁.vars ∪ t₂.vars

/-- A conjunctive query `∃ exVars. ⋀ atoms`. -/
structure CQ where
  /-- Existentially quantified variables. -/
  exVars : List ℕ
  /-- Conjunction of unary/binary atoms. -/
  atoms : List CQAtom
  deriving DecidableEq, Repr

/-- Free variables of a CQ. -/
@[expose]
def CQ.freeVars (q : CQ) : Finset ℕ :=
  (q.atoms.foldr (fun a acc => a.vars ∪ acc) ∅) \ q.exVars.toFinset

/-- Open-world satisfaction of a CQ in `I` under an object assignment `θ` for free variables. -/
@[expose]
def CQ.evalOW {Δ : Type*} (I : Interpretation Δ) (θ : ℕ → ℕ) (q : CQ) : Prop :=
  ∃ σ : ℕ → Δ, (∀ v, v ∉ q.exVars → σ v = I.const (θ v)) ∧ ∀ a ∈ q.atoms, a.evalOW I σ

/-- A union of conjunctive queries (UCQ). -/
abbrev UCQ := List CQ

/-- Open-world satisfaction of a UCQ. -/
@[expose]
def UCQ.evalOW {Δ : Type*} (I : Interpretation Δ) (θ : ℕ → ℕ) (uq : UCQ) : Prop :=
  ∃ q ∈ uq, q.evalOW I θ

/-- Open-world entailment `s, T, θ ⊨ uq`. -/
@[expose]
def EntailsUCQ (s : State) (T : TBox) (θ : ℕ → ℕ) (uq : UCQ) : Prop :=
  ∀ (Δ : Type) (_ : Nonempty Δ) (I : Interpretation Δ),
    I.satisfiesState s → I.satisfiesTBox T → uq.evalOW I θ

/-- An instance query `C(x)`. -/
@[expose]
def iqQuery (c x : ℕ) : UCQ :=
  [⟨[], [.concept c (.var x)]⟩]

/-- The bottom CQ `∃ x. ⊥(x)` encoding inconsistency. -/
@[expose]
def botUCQ : UCQ :=
  [⟨[0], [.bot (.var 0)]⟩]

theorem entails_botUCQ_iff_not_consistent (s : State) (T : TBox) (θ : ℕ → ℕ) :
    EntailsUCQ s T θ botUCQ ↔ ¬ Consistent s T := by
  constructor
  · rintro h ⟨Δ, hne, I, hs, hT⟩
    obtain ⟨q, hq, σ, -, ha⟩ := h Δ hne I hs hT
    simp only [botUCQ, List.mem_singleton] at hq
    subst hq
    exact ha (.bot (.var 0)) (List.mem_singleton.mpr rfl)
  · intro hnc Δ hne I hs hT
    exact False.elim (hnc ⟨Δ, hne, I, hs, hT⟩)

/-- Extended Conjunctive Queries (ECQs) combining closed-world atoms and open-world UCQs. -/
inductive ECQ where
  /-- Closed-world atom of arbitrary arity. -/
  | atom (a : Atom)
  /-- Open-world UCQ atom `[q]` with explicit ordered free variables `freeVars`. -/
  | ucq (q : UCQ) (freeVars : List ℕ)
  /-- Negation. -/
  | not (φ : ECQ)
  /-- Conjunction. -/
  | and (φ ψ : ECQ)
  /-- Existential quantification over the finite object domain. -/
  | ex (v : ℕ) (φ : ECQ)
  deriving DecidableEq, Repr

/-- Semantics of ECQs (Section 2 of `arXiv:2203.09361`). -/
@[expose]
def ECQ.eval (O : Finset ℕ) (s : State) (T : TBox) : (ℕ → ℕ) → ECQ → Prop
  | θ, .atom a => a.ground θ ∈ s
  | θ, .ucq q _ => EntailsUCQ s T θ q
  | θ, .not φ => ¬ φ.eval O s T θ
  | θ, .and φ ψ => φ.eval O s T θ ∧ ψ.eval O s T θ
  | θ, .ex v φ => ∃ o ∈ O, φ.eval O s T (Function.update θ v o)

/-- List of all `(UCQ, freeVars)` pairs occurring inside an ECQ. -/
@[expose]
def ECQ.ucqs : ECQ → List (UCQ × List ℕ)
  | .atom _ => []
  | .ucq q fv => [(q, fv)]
  | .not φ => φ.ucqs
  | .and φ ψ => φ.ucqs ++ ψ.ucqs
  | .ex _ φ => φ.ucqs

/-! ### Stratified Datalog¬ and Least Herbrand Models -/

/-- A literal in a Datalog¬ rule body. -/
structure Literal where
  /-- `true` for a positive literal, `false` for a negated literal. -/
  pos : Bool
  /-- Underlying atom. -/
  atom : Atom
  deriving DecidableEq, Repr

/-- A Datalog¬ rule `head ← body`. -/
structure DatalogRule where
  /-- Head atom. -/
  head : Atom
  /-- Body conjunction of literals. -/
  body : List Literal
  deriving DecidableEq, Repr

/-- A Datalog¬ program is a finite list of rules. -/
abbrev DatalogProgram := List DatalogRule

/-- Predicates occurring in a Datalog¬ rule. -/
@[expose]
def DatalogRule.preds (r : DatalogRule) : Finset PredSym :=
  insert r.head.pred (r.body.foldr (fun l acc => insert l.atom.pred acc) ∅)

/-- Predicates occurring in a Datalog¬ program. -/
@[expose]
def DatalogProgram.preds (R : DatalogProgram) : Finset PredSym :=
  R.foldr (fun r acc => r.preds ∪ acc) ∅

/-- Head predicates of a Datalog¬ program. -/
@[expose]
def DatalogProgram.headPreds (R : DatalogProgram) : Finset PredSym :=
  R.foldr (fun r acc => insert r.head.pred acc) ∅

/-- Constants occurring in a Datalog¬ rule. -/
@[expose]
def DatalogRule.consts (r : DatalogRule) : Finset ℕ :=
  r.head.consts ∪ r.body.foldr (fun l acc => l.atom.consts ∪ acc) ∅

/-- Constants occurring in a Datalog¬ program. -/
@[expose]
def DatalogProgram.consts (R : DatalogProgram) : Finset ℕ :=
  R.foldr (fun r acc => r.consts ∪ acc) ∅

/-- Variables occurring in a Datalog¬ rule. -/
@[expose]
def DatalogRule.vars (r : DatalogRule) : Finset ℕ :=
  r.head.vars ∪ r.body.foldr (fun l acc => l.atom.vars ∪ acc) ∅

/-- Positive body variables of a Datalog¬ rule. -/
@[expose]
def DatalogRule.posBodyVars (r : DatalogRule) : Finset ℕ :=
  r.body.foldr (fun l acc => (if l.pos then l.atom.vars else ∅) ∪ acc) ∅

theorem DatalogRule.mem_posBodyVars_iff (r : DatalogRule) (v : ℕ) :
    v ∈ r.posBodyVars ↔ ∃ l ∈ r.body, l.pos = true ∧ v ∈ l.atom.vars := by
  rw [DatalogRule.posBodyVars, mem_foldr_union_iff]
  constructor
  · rintro ⟨l, hl, hvl⟩
    cases hpos : l.pos
    · simp [hpos] at hvl
    · simp only [hpos, ↓reduceIte] at hvl
      exact ⟨l, hl, hpos, hvl⟩
  · rintro ⟨l, hl, hpos, hvl⟩
    exact ⟨l, hl, by simp [hpos, hvl]⟩

/-- Range-restriction (safety): every variable in the rule occurs in a positive body literal. -/
@[expose]
def DatalogRule.IsSafe (r : DatalogRule) : Prop :=
  r.vars ⊆ r.posBodyVars

/-- A Datalog¬ program is safe if every rule in it is safe. -/
@[expose]
def DatalogProgram.IsSafe (R : DatalogProgram) : Prop :=
  ∀ r ∈ R, r.IsSafe

/-- A Datalog¬ program is positive (plain Datalog) if every body literal is positive. -/
@[expose]
def DatalogProgram.IsPositive (R : DatalogProgram) : Prop :=
  ∀ r ∈ R, ∀ l ∈ r.body, l.pos = true

/-- Stratification of a Datalog¬ program into `numStrata` strata. -/
structure Stratification (R : DatalogProgram) where
  /-- Number of strata. -/
  numStrata : ℕ
  /-- Stratum index assigned to each predicate symbol. -/
  stratum : PredSym → ℕ
  /-- Every rule head lies in some stratum `< numStrata`. -/
  head_lt : ∀ r ∈ R, stratum r.head.pred < numStrata
  /-- Positive body predicates have stratum `≤` head stratum. -/
  pos_le : ∀ r ∈ R, ∀ l ∈ r.body, l.pos = true → stratum l.atom.pred ≤ stratum r.head.pred
  /-- Negative body predicates have stratum `<` head stratum. -/
  neg_lt : ∀ r ∈ R, ∀ l ∈ r.body, l.pos = false → stratum l.atom.pred < stratum r.head.pred

/-- Evaluate a literal against a current set of ground atoms `M` (for positive literals) and
a fixed lower-strata model `Mprev` (for negative literals). -/
@[expose]
def Literal.holdsAt (Mprev M : Set GroundAtom) (θ : ℕ → ℕ) (l : Literal) : Prop :=
  if l.pos then l.atom.ground θ ∈ M else l.atom.ground θ ∉ Mprev

/-- Single-step immediate consequence operator for stratum `k` over object domain `O`. -/
@[expose]
def stratumStep (R : DatalogProgram) (stratum : PredSym → ℕ) (k : ℕ) (O : Finset ℕ)
    (Mprev : Set GroundAtom) : Set GroundAtom →o Set GroundAtom where
  toFun M := Mprev ∪ { a | ∃ r ∈ R, stratum r.head.pred = k ∧
    ∃ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ O) ∧
      (∀ l ∈ r.body, l.holdsAt Mprev M θ) ∧ a = r.head.ground θ }
  monotone' M₁ M₂ hM a ha := by
    rcases ha with hp | ⟨r, hr, hstr, θ, hθO, hbody, rfl⟩
    · exact Or.inl hp
    · refine Or.inr ⟨r, hr, hstr, θ, hθO, fun l hl => ?_, rfl⟩
      have h := hbody l hl
      unfold Literal.holdsAt at h ⊢
      split_ifs at h ⊢
      · exact hM h
      · exact h

/-- Stratum-by-stratum least Herbrand model up to stratum `k`. -/
@[expose]
def DatalogProgram.evalStrata (R : DatalogProgram) (stratum : PredSym → ℕ) (O : Finset ℕ)
    (base : Set GroundAtom) : ℕ → Set GroundAtom
  | 0 => base
  | k + 1 => OrderHom.lfp (stratumStep R stratum k O (R.evalStrata stratum O base k))

/-- The least Herbrand model `R(s)` of a stratified Datalog¬ program `R` on state `s` over
finite object domain `O`. -/
@[expose]
def DatalogProgram.model (R : DatalogProgram) (S : Stratification R) (O : Finset ℕ)
    (s : State) : Set GroundAtom :=
  R.evalStrata S.stratum O { a | a ∈ s } S.numStrata

theorem evalStrata_mono_step (R : DatalogProgram) (stratum : PredSym → ℕ) (O : Finset ℕ)
    (base : Set GroundAtom) (k : ℕ) :
    R.evalStrata stratum O base k ⊆ R.evalStrata stratum O base (k + 1) := by
  intro a ha
  change a ∈ OrderHom.lfp (stratumStep R stratum k O (R.evalStrata stratum O base k))
  rw [← OrderHom.map_lfp]
  exact Or.inl ha

theorem evalStrata_mono (R : DatalogProgram) (stratum : PredSym → ℕ) (O : Finset ℕ)
    (base : Set GroundAtom) {i j : ℕ} (hij : i ≤ j) :
    R.evalStrata stratum O base i ⊆ R.evalStrata stratum O base j := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (evalStrata_mono_step R stratum O base _)

theorem base_subset_evalStrata (R : DatalogProgram) (stratum : PredSym → ℕ) (O : Finset ℕ)
    (base : Set GroundAtom) (k : ℕ) :
    base ⊆ R.evalStrata stratum O base k :=
  evalStrata_mono R stratum O base (Nat.zero_le k)

theorem mem_model_of_mem_state {R : DatalogProgram} (S : Stratification R) {O : Finset ℕ}
    {s : State} {a : GroundAtom} (ha : a ∈ s) :
    a ∈ R.model S O s :=
  base_subset_evalStrata R S.stratum O { x | x ∈ s } S.numStrata ha

/-- Lower-stratum predicates do not change once their stratum has finished. -/
theorem evalStrata_eq_of_stratum_lt (R : DatalogProgram) (stratum : PredSym → ℕ) (O : Finset ℕ)
    (base : Set GroundAtom) {k : ℕ} {a : GroundAtom} (ha : stratum a.pred < k) :
    a ∈ R.evalStrata stratum O base (k + 1) ↔ a ∈ R.evalStrata stratum O base k := by
  constructor
  · intro h
    change a ∈ OrderHom.lfp (stratumStep R stratum k O (R.evalStrata stratum O base k)) at h
    have hle : OrderHom.lfp (stratumStep R stratum k O (R.evalStrata stratum O base k)) ≤
        { x | x ∈ R.evalStrata stratum O base k ∨ stratum x.pred = k } := by
      apply OrderHom.lfp_le
      intro x hx
      rcases hx with hp | ⟨r, -, hstr, θ, -, -, rfl⟩
      · exact Or.inl hp
      · exact Or.inr hstr
    rcases hle h with hprev | heq
    · exact hprev
    · exact False.elim (Nat.ne_of_lt ha heq)
  · exact fun h => evalStrata_mono_step R stratum O base k h

/-- Lower-stratum predicates agree between stratum `j` and any later stratum `m ≥ j`. -/
theorem evalStrata_iff_of_stratum_lt (R : DatalogProgram) (stratum : PredSym → ℕ) (O : Finset ℕ)
    (base : Set GroundAtom) {j m : ℕ} (hjm : j ≤ m) {a : GroundAtom} (ha : stratum a.pred < j) :
    a ∈ R.evalStrata stratum O base m ↔ a ∈ R.evalStrata stratum O base j := by
  induction hjm with
  | refl => rfl
  | @step m' hle ih =>
    rw [evalStrata_eq_of_stratum_lt R stratum O base (lt_of_lt_of_le ha hle), ih]

/-- Every rule of a stratified program is satisfied by its least Herbrand model. -/
theorem model_satisfies_rule {R : DatalogProgram} (S : Stratification R) {O : Finset ℕ}
    {s : State} {r : DatalogRule} (hr : r ∈ R) {θ : ℕ → ℕ}
    (hθ : ∀ v ∈ r.vars, θ v ∈ O)
    (hbody : ∀ l ∈ r.body,
      if l.pos then l.atom.ground θ ∈ R.model S O s else l.atom.ground θ ∉ R.model S O s) :
    r.head.ground θ ∈ R.model S O s := by
  set k := S.stratum r.head.pred
  have hk : k < S.numStrata := S.head_lt r hr
  have hk1 : k + 1 ≤ S.numStrata := hk
  apply evalStrata_mono R S.stratum O { x | x ∈ s } hk1
  change r.head.ground θ ∈
    OrderHom.lfp (stratumStep R S.stratum k O (R.evalStrata S.stratum O { x | x ∈ s } k))
  rw [← OrderHom.map_lfp]
  refine Or.inr ⟨r, hr, rfl, θ, hθ, fun l hl => ?_, rfl⟩
  have hbl := hbody l hl
  unfold Literal.holdsAt
  cases hpos : l.pos
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hbl ⊢
    intro hin
    exact hbl (evalStrata_mono R S.stratum O { x | x ∈ s } (Nat.le_of_lt hk) hin)
  · simp only [hpos, ↓reduceIte] at hbl ⊢
    have hle : S.stratum l.atom.pred ≤ k := S.pos_le r hr l hl hpos
    exact (evalStrata_iff_of_stratum_lt R S.stratum O { x | x ∈ s } hk1
      (Nat.lt_succ_of_le hle)).mp hbl

theorem mem_args_ground_of_mem_vars {a : Atom} {θ : ℕ → ℕ} {v : ℕ} (hv : v ∈ a.vars) :
    θ v ∈ (a.ground θ).args := by
  rw [Atom.mem_vars_iff] at hv
  exact List.mem_map.mpr ⟨.var v, hv, rfl⟩

/-- Domain independence: for a safe Datalog¬ program `R`, enlarging the object domain `O` beyond
`s.adom ∪ R.consts` does not change the least Herbrand model. -/
theorem evalStrata_domain_independent {R : DatalogProgram} (hsafe : R.IsSafe)
    (S : Stratification R) {O₁ O₂ : Finset ℕ} (hO : O₁ ⊆ O₂)
    {s : State} (hs : s.adom ⊆ O₁) (hRc : R.consts ⊆ O₁) :
    ∀ k, R.evalStrata S.stratum O₁ { a | a ∈ s } k =
      R.evalStrata S.stratum O₂ { a | a ∈ s } k ∧
      ∀ a ∈ R.evalStrata S.stratum O₁ { a | a ∈ s } k, ∀ c ∈ a.args, c ∈ O₁ := by
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, fun a ha c hc => hs (mem_adom_of_mem_state ha hc)⟩
  | succ k ih =>
    rcases ih with ⟨heq, hdom⟩
    set M := R.evalStrata S.stratum O₁ { a | a ∈ s } k
    have hstep_sub :
        OrderHom.lfp (stratumStep R S.stratum k O₁ M) ⊆
        OrderHom.lfp (stratumStep R S.stratum k O₂ M) := by
      apply OrderHom.lfp_le
      intro a ha
      rw [← OrderHom.map_lfp]
      rcases ha with hp | ⟨r, hr, hstr, θ, hθ, hbody, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨r, hr, hstr, θ, fun v hv => hO (hθ v hv), hbody, rfl⟩
    have hdom_succ :
        ∀ a ∈ OrderHom.lfp (stratumStep R S.stratum k O₁ M), ∀ c ∈ a.args, c ∈ O₁ := by
      have hle : OrderHom.lfp (stratumStep R S.stratum k O₁ M) ≤
          { a | ∀ c ∈ a.args, c ∈ O₁ } := by
        apply OrderHom.lfp_le
        intro a ha c hc
        rcases ha with hp | ⟨r, hr, -, θ, hθ, -, rfl⟩
        · exact hdom a hp c hc
        · simp only [Atom.ground, List.mem_map] at hc
          obtain ⟨t, ht, rfl⟩ := hc
          cases t with
          | var v =>
            exact hθ v (Finset.mem_union_left _ ((Atom.mem_vars_iff _ _).mpr ht))
          | const d =>
            apply hRc
            rw [DatalogProgram.consts, mem_foldr_union_iff]
            exact ⟨r, hr, Finset.mem_union_left _ ((Atom.mem_consts_iff _ _).mpr ht)⟩
      exact fun a ha c hc => hle ha c hc
    have hstep_sup :
        OrderHom.lfp (stratumStep R S.stratum k O₂ M) ⊆
        OrderHom.lfp (stratumStep R S.stratum k O₁ M) := by
      apply OrderHom.lfp_le
      intro a ha
      rw [← OrderHom.map_lfp]
      rcases ha with hp | ⟨r, hr, hstr, θ, -, hbody, rfl⟩
      · exact Or.inl hp
      · refine Or.inr ⟨r, hr, hstr, θ, fun v hv => ?_, hbody, rfl⟩
        have hvpos : v ∈ r.posBodyVars := hsafe r hr hv
        rw [DatalogRule.mem_posBodyVars_iff] at hvpos
        obtain ⟨l, hl, hpos, hvl⟩ := hvpos
        have hbl := hbody l hl
        unfold Literal.holdsAt at hbl
        simp only [hpos, ↓reduceIte] at hbl
        exact hdom_succ (l.atom.ground θ) hbl (θ v) (mem_args_ground_of_mem_vars hvl)
    have hEqLfp :
        OrderHom.lfp (stratumStep R S.stratum k O₁ M) =
        OrderHom.lfp (stratumStep R S.stratum k O₂ M) :=
      Set.Subset.antisymm hstep_sub hstep_sup
    refine ⟨?_, hdom_succ⟩
    change OrderHom.lfp (stratumStep R S.stratum k O₁ M) =
      OrderHom.lfp (stratumStep R S.stratum k O₂ (R.evalStrata S.stratum O₂ { a | a ∈ s } k))
    rw [← heq]
    exact hEqLfp

theorem model_domain_independent {R : DatalogProgram} (hsafe : R.IsSafe) (S : Stratification R)
    {O₁ O₂ : Finset ℕ} (hO : O₁ ⊆ O₂) {s : State} (hs : s.adom ⊆ O₁) (hRc : R.consts ⊆ O₁) :
    R.model S O₁ s = R.model S O₂ s :=
  (evalStrata_domain_independent hsafe S hO hs hRc S.numStrata).1

/-- Standard minimal Herbrand model `R(s)` evaluated over `O(s) ∪ O(R)`. -/
@[expose]
def DatalogProgram.herbrandModel (R : DatalogProgram) (S : Stratification R) (s : State) :
    Set GroundAtom :=
  R.model S (s.adom ∪ R.consts) s

/-- Predicates occurring in a TBox. -/
@[expose]
def TBox.preds (T : TBox) : Finset PredSym :=
  T.foldr (fun φ acc => φ.preds ∪ acc) ∅

/-- Predicates occurring in a CQ atom. -/
@[expose]
def CQAtom.preds : CQAtom → Finset PredSym
  | .top _ | .bot _ => ∅
  | .concept c _ => {conceptPred c}
  | .role r _ _ => {rolePred r}

/-- Predicates occurring in a CQ. -/
@[expose]
def CQ.preds (cq : CQ) : Finset PredSym :=
  cq.atoms.foldr (fun a acc => a.preds ∪ acc) ∅

/-- Predicates occurring in a UCQ. -/
@[expose]
def UCQ.preds (uq : UCQ) : Finset PredSym :=
  uq.foldr (fun cq acc => cq.preds ∪ acc) ∅

private theorem evalOW_congr_preds {Δ : Type*} {I₁ I₂ : Interpretation Δ}
    (hc : I₁.const = I₂.const) {φ : FOFormula}
    (hp : ∀ p ∈ φ.preds, I₁.interp p = I₂.interp p) :
    ∀ ν, φ.evalOW I₁ ν ↔ φ.evalOW I₂ ν := by
  induction φ with
  | top => intro _; exact Iff.rfl
  | bot => intro _; exact Iff.rfl
  | atom a =>
    intro ν
    have ha := hp a.pred (by simp [FOFormula.preds])
    simp only [FOFormula.evalOW, ha]
    have hmap : a.args.map (Term.evalOW I₁ ν) = a.args.map (Term.evalOW I₂ ν) := by
      apply List.map_congr_left; intro t _; cases t <;> simp [Term.evalOW, hc]
    rw [hmap]
  | eq t₁ t₂ =>
    intro ν
    cases t₁ <;> cases t₂ <;> simp [FOFormula.evalOW, Term.evalOW, hc]
  | not φ ih =>
    intro ν; simp only [FOFormula.evalOW]; exact not_congr (ih hp ν)
  | and φ ψ ih1 ih2 =>
    intro ν; simp only [FOFormula.evalOW]
    exact and_congr
      (ih1 (fun p h => hp p (Finset.mem_union_left _ h)) ν)
      (ih2 (fun p h => hp p (Finset.mem_union_right _ h)) ν)
  | or φ ψ ih1 ih2 =>
    intro ν; simp only [FOFormula.evalOW]
    exact or_congr
      (ih1 (fun p h => hp p (Finset.mem_union_left _ h)) ν)
      (ih2 (fun p h => hp p (Finset.mem_union_right _ h)) ν)
  | ex v φ ih =>
    intro ν; simp only [FOFormula.evalOW]
    exact exists_congr fun d => ih hp (Function.update ν v d)
  | all v φ ih =>
    intro ν; simp only [FOFormula.evalOW]
    exact forall_congr' fun d => ih hp (Function.update ν v d)

/-- Adding ground facts over a fresh predicate `p ∉ T.preds ∪ uq.preds` leaves UCQ entailment
invariant. -/
theorem entailsUCQ_append_fresh (s extra : State) (T : TBox) (θ : ℕ → ℕ) (uq : UCQ)
    (hp : ∀ a ∈ extra, a.pred ∉ T.preds ∧ a.pred ∉ uq.preds) :
    EntailsUCQ (s ++ extra) T θ uq ↔ EntailsUCQ s T θ uq := by
  constructor
  · intro h Δ hne I hIs hIT
    let I' : Interpretation Δ :=
      ⟨I.const, fun p args => if p ∈ T.preds ∪ uq.preds then I.interp p args else True⟩
    have hagree : ∀ p ∈ T.preds ∪ uq.preds, I'.interp p = I.interp p := by
      intro p hm; funext args; simp only [I', hm, ↓reduceIte]
    have hIs' : I'.satisfiesState (s ++ extra) := by
      intro a ha
      rcases List.mem_append.mp ha with hs | hex
      · dsimp only [I']
        by_cases hm : a.pred ∈ T.preds ∪ uq.preds
        · simp only [hm, ↓reduceIte]; exact hIs a hs
        · simp only [hm, ↓reduceIte]
      · have hnot : a.pred ∉ T.preds ∪ uq.preds := by
          rw [Finset.mem_union]; push Not; exact hp a hex
        dsimp only [I']; simp only [hnot, ↓reduceIte]
    have hIT' : I'.satisfiesTBox T := by
      intro φ hφ ν
      have hsub : φ.preds ⊆ T.preds := by
        intro p hp'; unfold TBox.preds; rw [mem_foldr_union_iff]; exact ⟨φ, hφ, hp'⟩
      exact (evalOW_congr_preds (I₁ := I') (I₂ := I) rfl
        (fun p h => hagree p (Finset.mem_union_left _ (hsub h))) ν).mpr (hIT φ hφ ν)
    obtain ⟨cq, hcq, ν, hfree, hatoms⟩ := h Δ hne I' hIs' hIT'
    refine ⟨cq, hcq, ν, hfree, fun a ha => ?_⟩
    have hsat := hatoms a ha
    have hsub : a.preds ⊆ uq.preds := by
      intro p hp'; unfold UCQ.preds; rw [mem_foldr_union_iff]
      refine ⟨cq, hcq, ?_⟩
      unfold CQ.preds; rw [mem_foldr_union_iff]; exact ⟨a, ha, hp'⟩
    have hterm : ∀ t : Term, t.evalOW I' ν = t.evalOW I ν := fun t => by cases t <;> rfl
    cases a with
    | top _ | bot _ => exact hsat
    | concept c t =>
      have hm : conceptPred c ∈ T.preds ∪ uq.preds :=
        Finset.mem_union_right _ (hsub (by simp [CQAtom.preds]))
      simpa only [CQAtom.evalOW, hterm, I', hm, ↓reduceIte] using hsat
    | role r t₁ t₂ =>
      have hm : rolePred r ∈ T.preds ∪ uq.preds :=
        Finset.mem_union_right _ (hsub (by simp [CQAtom.preds]))
      simpa only [CQAtom.evalOW, hterm, I', hm, ↓reduceIte] using hsat
  · intro h Δ hne I hIs hIT
    exact h Δ hne I (fun a ha => hIs a (List.mem_append_left extra ha)) hIT

/-- **Definition 1** (`def:datalog-rewriting`, `preliminaries.tex:110`):
A TBox `T` and a UCQ `q` with free variables `freeVars` are Datalog¬-rewritable over original
signature `sig` if there is a stratified Datalog¬ program `R` with an answer predicate `ansPred`
such that for all well-typed states `s` over `sig` and substitutions `θ` mapping `freeVars` into
`s.adom`, `s, T, θ ⊨ q` iff `ansPred(θ(freeVars)) ∈ R(s)` (where `R(s)` is the minimal Herbrand
model of `s ∪ R` over `s.adom ∪ R.consts`). -/
structure DatalogNegRewriting (sig : Finset PredSym) (T : TBox) (q : UCQ)
    (freeVars : List ℕ) where
  /-- The stratified Datalog¬ program `R_{T, q}`. -/
  prog : DatalogProgram
  /-- Stratification of `prog`. -/
  strat : Stratification prog
  /-- Answer predicate `P_q`. -/
  ansPred : PredSym
  /-- Arity of `ansPred` matches the number of free variables. -/
  arity_eq : ansPred.arity = freeVars.length
  /-- Correctness for all states `s` over original predicates `sig` and substitutions `θ` into
  `s.adom` (`preliminaries.tex:114, 121`). -/
  correct : ∀ (s : State) (θ : ℕ → ℕ),
    (∀ a ∈ s, a.pred ∈ sig ∧ a.args.length = a.pred.arity) →
    (∀ v ∈ freeVars, θ v ∈ s.adom) →
    (EntailsUCQ s T θ q ↔ ⟨ansPred, freeVars.map θ⟩ ∈ prog.herbrandModel strat s)

/-- Prop-level predicate for Definition 1: `T` and `q` are Datalog¬-rewritable over `sig`. -/
@[expose]
def IsDatalogNegRewritable (sig : Finset PredSym) (T : TBox) (q : UCQ)
    (freeVars : List ℕ) : Prop :=
  Nonempty (DatalogNegRewriting sig T q freeVars)

/-- Plain Datalog-rewritability (without negation). -/
@[expose]
def IsDatalogRewritable (sig : Finset PredSym) (T : TBox) (q : UCQ)
    (freeVars : List ℕ) : Prop :=
  ∃ rw : DatalogNegRewriting sig T q freeVars, rw.prog.IsPositive

/-- Renaming predicates in a literal. -/
@[expose]
def Literal.mapPred (f : PredSym → PredSym) (l : Literal) : Literal :=
  ⟨l.pos, l.atom.mapPred f⟩

/-- Renaming predicates in a Datalog¬ rule. -/
@[expose]
def DatalogRule.mapPred (f : PredSym → PredSym) (r : DatalogRule) : DatalogRule :=
  ⟨r.head.mapPred f, r.body.map (Literal.mapPred f)⟩

/-- Renaming predicates in a Datalog¬ program. -/
@[expose]
def DatalogProgram.mapPred (f : PredSym → PredSym) (R : DatalogProgram) : DatalogProgram :=
  R.map (DatalogRule.mapPred f)

/-- Predicates occurring in a state. -/
@[expose]
def State.preds (s : State) : Finset PredSym :=
  s.foldr (fun a acc => insert a.pred acc) ∅

/-- Disjoint-signature invariance: adding rules whose head predicates are disjoint from `R₁.preds`
and adding facts for predicates disjoint from `R₁.preds` does not affect predicates in
`R₁.preds`. -/
theorem evalStrata_congr_disjoint {R₁ R₂ : DatalogProgram} (S₁ : Stratification R₁)
    (S₂ : Stratification R₂) (O : Finset ℕ) (base₁ base₂ : Set GroundAtom)
    (hstr : ∀ p ∈ R₁.preds, S₁.stratum p = S₂.stratum p)
    (hsub : ∀ r ∈ R₁, r ∈ R₂)
    (hhead : ∀ r ∈ R₂, r.head.pred ∈ R₁.preds → r ∈ R₁)
    (hbase : ∀ a, a.pred ∈ R₁.preds → (a ∈ base₁ ↔ a ∈ base₂)) :
    ∀ k a, a.pred ∈ R₁.preds →
      (a ∈ R₁.evalStrata S₁.stratum O base₁ k ↔ a ∈ R₂.evalStrata S₂.stratum O base₂ k) := by
  have hpred_mem_body : ∀ r ∈ R₁, ∀ l ∈ r.body, l.atom.pred ∈ R₁.preds := by
    intro r hr l hl
    rw [DatalogProgram.preds, mem_foldr_union_iff]
    refine ⟨r, hr, Finset.mem_insert_of_mem ?_⟩
    rw [mem_foldr_insert_iff]
    exact ⟨l, hl, rfl⟩
  have hpred_mem_head : ∀ r ∈ R₁, r.head.pred ∈ R₁.preds := by
    intro r hr
    rw [DatalogProgram.preds, mem_foldr_union_iff]
    exact ⟨r, hr, Finset.mem_insert_self _ _⟩
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    have hfwd : ∀ a ∈ R₁.evalStrata S₁.stratum O base₁ (k + 1),
        a.pred ∈ R₁.preds → a ∈ R₂.evalStrata S₂.stratum O base₂ (k + 1) := by
      have hle :
          OrderHom.lfp (stratumStep R₁ S₁.stratum k O (R₁.evalStrata S₁.stratum O base₁ k)) ≤
          { a | a.pred ∈ R₁.preds → a ∈ R₂.evalStrata S₂.stratum O base₂ (k + 1) } := by
        apply OrderHom.lfp_le
        intro a ha hap
        change a ∈
          OrderHom.lfp (stratumStep R₂ S₂.stratum k O (R₂.evalStrata S₂.stratum O base₂ k))
        rw [← OrderHom.map_lfp]
        rcases ha with hp | ⟨r, hr, hsk, θ, hθ, hbody, rfl⟩
        · exact Or.inl ((ih a hap).mp hp)
        · refine Or.inr ⟨r, hsub r hr, ?_, θ, hθ, fun l hl => ?_, rfl⟩
          · rw [← hstr r.head.pred (hpred_mem_head r hr), hsk]
          · have hbl := hbody l hl
            have hlp := hpred_mem_body r hr l hl
            unfold Literal.holdsAt at hbl ⊢
            split_ifs at hbl ⊢
            · exact hbl hlp
            · exact fun hin => hbl ((ih _ hlp).mpr hin)
      exact fun a ha hap => hle ha hap
    have hbwd : ∀ a ∈ R₂.evalStrata S₂.stratum O base₂ (k + 1),
        a.pred ∈ R₁.preds → a ∈ R₁.evalStrata S₁.stratum O base₁ (k + 1) := by
      have hle :
          OrderHom.lfp (stratumStep R₂ S₂.stratum k O (R₂.evalStrata S₂.stratum O base₂ k)) ≤
          { a | a.pred ∈ R₁.preds → a ∈ R₁.evalStrata S₁.stratum O base₁ (k + 1) } := by
        apply OrderHom.lfp_le
        intro a ha hap
        change a ∈
          OrderHom.lfp (stratumStep R₁ S₁.stratum k O (R₁.evalStrata S₁.stratum O base₁ k))
        rw [← OrderHom.map_lfp]
        rcases ha with hp | ⟨r, hr, hsk, θ, hθ, hbody, rfl⟩
        · exact Or.inl ((ih a hap).mpr hp)
        · have hr1 : r ∈ R₁ := hhead r hr hap
          refine Or.inr ⟨r, hr1, ?_, θ, hθ, fun l hl => ?_, rfl⟩
          · rw [hstr r.head.pred hap, hsk]
          · have hbl := hbody l hl
            have hlp := hpred_mem_body r hr1 l hl
            unfold Literal.holdsAt at hbl ⊢
            split_ifs at hbl ⊢
            · exact hbl hlp
            · exact fun hin => hbl ((ih _ hlp).mp hin)
      exact fun a ha hap => hle ha hap
    exact fun a hap => ⟨fun h => hfwd a h hap, fun h => hbwd a h hap⟩

theorem Atom.consts_def (a : Atom) :
    Atom.consts a = (
  a.args.foldr (fun t acc => t.consts ∪ acc) ∅
  ) := rfl

theorem Atom.ground_def (θ : ℕ → ℕ) (a : Atom) :
    Atom.ground θ a = ⟨a.pred, a.args.map (Term.eval θ)⟩ := rfl

theorem Atom.mapPred_def (f : PredSym → PredSym) (a : Atom) :
    Atom.mapPred f a = ⟨f a.pred, a.args⟩ := rfl

theorem Atom.vars_def (a : Atom) :
    Atom.vars a = (
  a.args.foldr (fun t acc => t.vars ∪ acc) ∅
  ) := rfl

theorem CQ.evalOW_def {Δ : Type*} (I : Interpretation Δ) (θ : ℕ → ℕ) (q : CQ) :
    CQ.evalOW I θ q = (
  ∃ σ : ℕ → Δ, (∀ v, v ∉ q.exVars → σ v = I.const (θ v)) ∧ ∀ a ∈ q.atoms, a.evalOW I σ
  ) := rfl

theorem CQ.freeVars_def (q : CQ) :
    CQ.freeVars q = (
  (q.atoms.foldr (fun a acc => a.vars ∪ acc) ∅) \ q.exVars.toFinset
  ) := rfl

theorem CQ.preds_def (cq : CQ) :
    CQ.preds cq = (
  cq.atoms.foldr (fun a acc => a.preds ∪ acc) ∅
  ) := rfl

theorem CQAtom.consts_eq1 (t : Term) :
    (CQAtom.top t).consts = t.consts := rfl

theorem CQAtom.consts_eq2 (t : Term) :
    (CQAtom.bot t).consts = t.consts := rfl

theorem CQAtom.consts_eq3 (c : ℕ) (t : Term) :
    (CQAtom.concept c t).consts = t.consts := rfl

theorem CQAtom.consts_eq4 (r : ℕ) (t₁ t₂ : Term) :
    (CQAtom.role r t₁ t₂).consts = t₁.consts ∪ t₂.consts := rfl

theorem CQAtom.evalOW_eq1 {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (t : Term) :
    CQAtom.evalOW I ν (CQAtom.top t) = True := rfl

theorem CQAtom.evalOW_eq2 {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (t : Term) :
    CQAtom.evalOW I ν (CQAtom.bot t) = False := rfl

theorem CQAtom.evalOW_eq3 {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (c : ℕ) (t : Term) :
    CQAtom.evalOW I ν (CQAtom.concept c t) =
        I.interp (conceptPred c) [Term.evalOW I ν t] :=
  rfl

theorem CQAtom.evalOW_eq4 {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (r : ℕ) (t₁ t₂ : Term) :
    CQAtom.evalOW I ν (CQAtom.role r t₁ t₂) =
        I.interp (rolePred r) [Term.evalOW I ν t₁, Term.evalOW I ν t₂] :=
  rfl

theorem CQAtom.preds_eq1 (t : Term) :
    (CQAtom.top t).preds = ∅ := rfl

theorem CQAtom.preds_eq2 (t : Term) :
    (CQAtom.bot t).preds = ∅ := rfl

theorem CQAtom.preds_eq3 (c : ℕ) (t : Term) :
    (CQAtom.concept c t).preds = {conceptPred c} := rfl

theorem CQAtom.preds_eq4 (r : ℕ) (t₁ t₂ : Term) :
    (CQAtom.role r t₁ t₂).preds = {rolePred r} := rfl

theorem CQAtom.vars_eq1 (t : Term) :
    (CQAtom.top t).vars = t.vars := rfl

theorem CQAtom.vars_eq2 (t : Term) :
    (CQAtom.bot t).vars = t.vars := rfl

theorem CQAtom.vars_eq3 (c : ℕ) (t : Term) :
    (CQAtom.concept c t).vars = t.vars := rfl

theorem CQAtom.vars_eq4 (r : ℕ) (t₁ t₂ : Term) :
    (CQAtom.role r t₁ t₂).vars = t₁.vars ∪ t₂.vars := rfl

theorem DatalogProgram.consts_def (R : DatalogProgram) :
    DatalogProgram.consts R = (
  R.foldr (fun r acc => r.consts ∪ acc) ∅
) := rfl

theorem DatalogProgram.headPreds_def (R : DatalogProgram) :
    DatalogProgram.headPreds R = (
  R.foldr (fun r acc => insert r.head.pred acc) ∅
) := rfl

theorem DatalogProgram.mapPred_def (f : PredSym → PredSym) (R : DatalogProgram) :
    DatalogProgram.mapPred f R = R.map (DatalogRule.mapPred f) := rfl

theorem DatalogProgram.model_def (R : DatalogProgram) (S : Stratification R) (O : Finset ℕ)
    (s : State) :
    DatalogProgram.model R S O s = (
  R.evalStrata S.stratum O { a | a ∈ s } S.numStrata
  ) := rfl

theorem DatalogProgram.preds_def (R : DatalogProgram) :
    DatalogProgram.preds R = (
  R.foldr (fun r acc => r.preds ∪ acc) ∅
) := rfl

theorem DatalogRule.consts_def (r : DatalogRule) :
    DatalogRule.consts r = (
  r.head.consts ∪ r.body.foldr (fun l acc => l.atom.consts ∪ acc) ∅
  ) := rfl

theorem DatalogRule.mapPred_def (f : PredSym → PredSym) (r : DatalogRule) :
    DatalogRule.mapPred f r = ⟨r.head.mapPred f, r.body.map (Literal.mapPred f)⟩ := rfl

theorem DatalogRule.preds_def (r : DatalogRule) :
    DatalogRule.preds r = (
  insert r.head.pred (r.body.foldr (fun l acc => insert l.atom.pred acc) ∅)
  ) := rfl

theorem DatalogRule.vars_def (r : DatalogRule) :
    DatalogRule.vars r = (
  r.head.vars ∪ r.body.foldr (fun l acc => l.atom.vars ∪ acc) ∅
  ) := rfl

theorem ECQ.eval_eq1 (O : Finset ℕ) (s : State) (T : TBox) (x : ℕ → ℕ) (a : Atom) :
    ECQ.eval O s T x (ECQ.atom a) = (Atom.ground x a ∈ s) := rfl

theorem ECQ.eval_eq2 (O : Finset ℕ) (s : State) (T : TBox) (x : ℕ → ℕ) (q : UCQ)
    (freeVars : List ℕ) :
    ECQ.eval O s T x (ECQ.ucq q freeVars) = EntailsUCQ s T x q := rfl

theorem ECQ.eval_eq3 (O : Finset ℕ) (s : State) (T : TBox) (x : ℕ → ℕ) (φ : ECQ) :
    ECQ.eval O s T x φ.not = ¬ECQ.eval O s T x φ := rfl

theorem ECQ.eval_eq4 (O : Finset ℕ) (s : State) (T : TBox) (x : ℕ → ℕ) (φ ψ : ECQ) :
    ECQ.eval O s T x (φ.and ψ) = (ECQ.eval O s T x φ ∧ ECQ.eval O s T x ψ) := rfl

theorem ECQ.eval_eq5 (O : Finset ℕ) (s : State) (T : TBox) (x : ℕ → ℕ) (v : ℕ) (φ : ECQ) :
    ECQ.eval O s T x (ECQ.ex v φ) = ∃ o ∈ O, ECQ.eval O s T (Function.update x v o) φ := rfl

theorem ECQ.ucqs_eq1 (a : Atom) :
    (ECQ.atom a).ucqs = [] := rfl

theorem ECQ.ucqs_eq2 (q : UCQ) (fv : List ℕ) :
    (ECQ.ucq q fv).ucqs = [(q, fv)] := rfl

theorem ECQ.ucqs_eq3 (φ : ECQ) :
    φ.not.ucqs = φ.ucqs := rfl

theorem ECQ.ucqs_eq4 (φ ψ : ECQ) :
    (φ.and ψ).ucqs = φ.ucqs ++ ψ.ucqs := rfl

theorem ECQ.ucqs_eq5 (v : ℕ) (φ : ECQ) :
    (ECQ.ex v φ).ucqs = φ.ucqs := rfl

theorem FOFormula.bigAnd_def (fs : List FOFormula) :
    FOFormula.bigAnd fs = fs.foldr FOFormula.and FOFormula.top := rfl

theorem FOFormula.consts_eq1 :
    FOFormula.top.consts = ∅ := rfl

theorem FOFormula.consts_eq2 :
    FOFormula.bot.consts = ∅ := rfl

theorem FOFormula.consts_eq3 (a : Atom) :
    (FOFormula.atom a).consts = a.consts := rfl

theorem FOFormula.consts_eq4 (t₁ t₂ : Term) :
    (FOFormula.eq t₁ t₂).consts = t₁.consts ∪ t₂.consts := rfl

theorem FOFormula.consts_eq5 (φ : FOFormula) :
    φ.not.consts = φ.consts := rfl

theorem FOFormula.consts_eq6 (φ ψ : FOFormula) :
    (φ.and ψ).consts = φ.consts ∪ ψ.consts := rfl

theorem FOFormula.consts_eq7 (φ ψ : FOFormula) :
    (φ.or ψ).consts = φ.consts ∪ ψ.consts := rfl

theorem FOFormula.consts_eq8 (v : ℕ) (φ : FOFormula) :
    (FOFormula.ex v φ).consts = φ.consts := rfl

theorem FOFormula.consts_eq9 (v : ℕ) (φ : FOFormula) :
    (FOFormula.all v φ).consts = φ.consts := rfl

theorem FOFormula.evalCW_eq1 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) :
    FOFormula.evalCW O M x FOFormula.top = True := rfl

theorem FOFormula.evalCW_eq2 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) :
    FOFormula.evalCW O M x FOFormula.bot = False := rfl

theorem FOFormula.evalCW_eq3 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) (a : Atom) :
    FOFormula.evalCW O M x (FOFormula.atom a) = (Atom.ground x a ∈ M) := rfl

theorem FOFormula.evalCW_eq4 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) (t₁ t₂ : Term) :
    FOFormula.evalCW O M x (FOFormula.eq t₁ t₂) = (Term.eval x t₁ = Term.eval x t₂) := rfl

theorem FOFormula.evalCW_eq5 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) (φ : FOFormula) :
    FOFormula.evalCW O M x φ.not = ¬FOFormula.evalCW O M x φ := rfl

theorem FOFormula.evalCW_eq6 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) (φ ψ : FOFormula) :
    FOFormula.evalCW O M x (φ.and ψ) =
        (FOFormula.evalCW O M x φ ∧ FOFormula.evalCW O M x ψ) :=
  rfl

theorem FOFormula.evalCW_eq7 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) (φ ψ : FOFormula) :
    FOFormula.evalCW O M x (φ.or ψ) =
        (FOFormula.evalCW O M x φ ∨ FOFormula.evalCW O M x ψ) :=
  rfl

theorem FOFormula.evalCW_eq8 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) (v : ℕ)
    (φ : FOFormula) :
    FOFormula.evalCW O M x (FOFormula.ex v φ) =
        ∃ o ∈ O, FOFormula.evalCW O M (Function.update x v o) φ :=
  rfl

theorem FOFormula.evalCW_eq9 (O : Finset ℕ) (M : Set GroundAtom) (x : ℕ → ℕ) (v : ℕ)
    (φ : FOFormula) :
    FOFormula.evalCW O M x (FOFormula.all v φ) =
        ∀ o ∈ O, FOFormula.evalCW O M (Function.update x v o) φ :=
  rfl

theorem FOFormula.evalOW_eq1 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) :
    FOFormula.evalOW I x FOFormula.top = True := rfl

theorem FOFormula.evalOW_eq2 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) :
    FOFormula.evalOW I x FOFormula.bot = False := rfl

theorem FOFormula.evalOW_eq3 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) (a : Atom) :
    FOFormula.evalOW I x (FOFormula.atom a) =
        I.interp a.pred (List.map (Term.evalOW I x) a.args) :=
  rfl

theorem FOFormula.evalOW_eq4 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) (t₁ t₂ : Term) :
    FOFormula.evalOW I x (FOFormula.eq t₁ t₂) =
        (Term.evalOW I x t₁ = Term.evalOW I x t₂) :=
  rfl

theorem FOFormula.evalOW_eq5 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) (φ : FOFormula) :
    FOFormula.evalOW I x φ.not = ¬FOFormula.evalOW I x φ := rfl

theorem FOFormula.evalOW_eq6 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) (φ ψ : FOFormula) :
    FOFormula.evalOW I x (φ.and ψ) = (FOFormula.evalOW I x φ ∧ FOFormula.evalOW I x ψ) := rfl

theorem FOFormula.evalOW_eq7 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) (φ ψ : FOFormula) :
    FOFormula.evalOW I x (φ.or ψ) = (FOFormula.evalOW I x φ ∨ FOFormula.evalOW I x ψ) := rfl

theorem FOFormula.evalOW_eq8 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) (v : ℕ)
    (φ : FOFormula) :
    FOFormula.evalOW I x (FOFormula.ex v φ) =
        ∃ d, FOFormula.evalOW I (Function.update x v d) φ :=
  rfl

theorem FOFormula.evalOW_eq9 {Δ : Type*} (I : Interpretation Δ) (x : ℕ → Δ) (v : ℕ)
    (φ : FOFormula) :
    FOFormula.evalOW I x (FOFormula.all v φ) =
        ∀ (d : Δ), FOFormula.evalOW I (Function.update x v d) φ :=
  rfl

theorem FOFormula.imp_def (φ ψ : FOFormula) : FOFormula.imp φ ψ = .or (.not φ) ψ := rfl

theorem GroundAtom.mapPred_def (f : PredSym → PredSym) (a : GroundAtom) :
    GroundAtom.mapPred f a = ⟨f a.pred, a.args⟩ := rfl

theorem Interpretation.satisfiesTBox_def {Δ : Type*} (I : Interpretation Δ) (T : TBox) :
    Interpretation.satisfiesTBox I T = (
  ∀ φ ∈ T, ∀ ν : ℕ → Δ, φ.evalOW I ν
  ) := rfl

theorem Literal.holdsAt_def (Mprev M : Set GroundAtom) (θ : ℕ → ℕ) (l : Literal) :
    Literal.holdsAt Mprev M θ l = (
  if l.pos then l.atom.ground θ ∈ M else l.atom.ground θ ∉ Mprev
  ) := rfl

theorem Literal.mapPred_def (f : PredSym → PredSym) (l : Literal) :
    Literal.mapPred f l = ⟨l.pos, l.atom.mapPred f⟩ := rfl

theorem State.adom_def (s : State) :
    State.adom s = (
  s.foldr (fun a acc => a.args.toFinset ∪ acc) ∅
) := rfl

theorem Term.consts_eq1 (v : ℕ) :
    (Term.var v).consts = ∅ := rfl

theorem Term.consts_eq2 (c : ℕ) :
    (Term.const c).consts = {c} := rfl

theorem Term.eval_eq1 (θ : ℕ → ℕ) (v : ℕ) :
    Term.eval θ (Term.var v) = θ v := rfl

theorem Term.eval_eq2 (θ : ℕ → ℕ) (c : ℕ) :
    Term.eval θ (Term.const c) = c := rfl

theorem Term.evalOW_eq1 {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (v : ℕ) :
    Term.evalOW I ν (Term.var v) = ν v := rfl

theorem Term.evalOW_eq2 {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (c : ℕ) :
    Term.evalOW I ν (Term.const c) = I.const c := rfl

theorem Term.vars_eq1 (v : ℕ) :
    (Term.var v).vars = {v} := rfl

theorem Term.vars_eq2 (c : ℕ) :
    (Term.const c).vars = ∅ := rfl

theorem UCQ.evalOW_def {Δ : Type*} (I : Interpretation Δ) (θ : ℕ → ℕ) (uq : UCQ) :
    UCQ.evalOW I θ uq = (
  ∃ q ∈ uq, q.evalOW I θ
  ) := rfl

theorem UCQ.preds_def (uq : UCQ) :
    UCQ.preds uq = (
  uq.foldr (fun cq acc => cq.preds ∪ acc) ∅
) := rfl

theorem botUCQ_def : botUCQ = [⟨[0], [.bot (.var 0)]⟩] := rfl

theorem conceptPred_def (c : ℕ) : conceptPred c = ⟨c, 1⟩ := rfl

theorem iqQuery_def (c x : ℕ) : iqQuery c x = [⟨[], [.concept c (.var x)]⟩] := rfl

theorem rolePred_def (r : ℕ) : rolePred r = ⟨r, 2⟩ := rfl

theorem stratumStep_def (R : DatalogProgram) (stratum : PredSym → ℕ) (k : ℕ) (O : Finset ℕ)
    (Mprev M : Set GroundAtom) :
    stratumStep R stratum k O Mprev M =
      (Mprev ∪ { a | ∃ r ∈ R, stratum r.head.pred = k ∧
        ∃ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ O) ∧
          (∀ l ∈ r.body, l.holdsAt Mprev M θ) ∧ a = r.head.ground θ }) := rfl

theorem DatalogProgram.herbrandModel_def (R : DatalogProgram) (S : Stratification R)
    (s : State) :
    R.herbrandModel S s = R.model S (s.adom ∪ R.consts) s := rfl

theorem TBox.preds_def (T : TBox) :
    TBox.preds T = T.foldr (fun φ acc => φ.preds ∪ acc) ∅ := rfl

theorem FOFormula.preds_eq1 : FOFormula.top.preds = ∅ := rfl
theorem FOFormula.preds_eq2 : FOFormula.bot.preds = ∅ := rfl
theorem FOFormula.preds_eq3 (a : Atom) : (FOFormula.atom a).preds = {a.pred} := rfl
theorem FOFormula.preds_eq4 (t₁ t₂ : Term) : (FOFormula.eq t₁ t₂).preds = ∅ := rfl
theorem FOFormula.preds_eq5 (φ : FOFormula) : φ.not.preds = φ.preds := rfl
theorem FOFormula.preds_eq6 (φ ψ : FOFormula) : (φ.and ψ).preds = φ.preds ∪ ψ.preds := rfl
theorem FOFormula.preds_eq7 (φ ψ : FOFormula) : (φ.or ψ).preds = φ.preds ∪ ψ.preds := rfl
theorem FOFormula.preds_eq8 (v : ℕ) (φ : FOFormula) : (FOFormula.ex v φ).preds = φ.preds := rfl
theorem FOFormula.preds_eq9 (v : ℕ) (φ : FOFormula) : (FOFormula.all v φ).preds = φ.preds := rfl

theorem FOFormula.freeVars_eq1 : FOFormula.top.freeVars = ∅ := rfl
theorem FOFormula.freeVars_eq2 : FOFormula.bot.freeVars = ∅ := rfl
theorem FOFormula.freeVars_eq3 (a : Atom) : (FOFormula.atom a).freeVars = a.vars := rfl
theorem FOFormula.freeVars_eq4 (t₁ t₂ : Term) :
    (FOFormula.eq t₁ t₂).freeVars = t₁.vars ∪ t₂.vars := rfl
theorem FOFormula.freeVars_eq5 (φ : FOFormula) : φ.not.freeVars = φ.freeVars := rfl
theorem FOFormula.freeVars_eq6 (φ ψ : FOFormula) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
theorem FOFormula.freeVars_eq7 (φ ψ : FOFormula) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
theorem FOFormula.freeVars_eq8 (v : ℕ) (φ : FOFormula) :
    (FOFormula.ex v φ).freeVars = φ.freeVars.erase v := rfl
theorem FOFormula.freeVars_eq9 (v : ℕ) (φ : FOFormula) :
    (FOFormula.all v φ).freeVars = φ.freeVars.erase v := rfl

theorem FOFormula.nnfPredOccs_eq1 (pos : Bool) : FOFormula.top.nnfPredOccs pos = [] := rfl
theorem FOFormula.nnfPredOccs_eq2 (pos : Bool) : FOFormula.bot.nnfPredOccs pos = [] := rfl
theorem FOFormula.nnfPredOccs_eq3 (pos : Bool) (a : Atom) :
    (FOFormula.atom a).nnfPredOccs pos = [(a.pred, pos)] := rfl
theorem FOFormula.nnfPredOccs_eq4 (pos : Bool) (t₁ t₂ : Term) :
    (FOFormula.eq t₁ t₂).nnfPredOccs pos = [] := rfl
theorem FOFormula.nnfPredOccs_eq5 (pos : Bool) (φ : FOFormula) :
    φ.not.nnfPredOccs pos = φ.nnfPredOccs (!pos) := rfl
theorem FOFormula.nnfPredOccs_eq6 (pos : Bool) (φ ψ : FOFormula) :
    (φ.and ψ).nnfPredOccs pos = φ.nnfPredOccs pos ++ ψ.nnfPredOccs pos := rfl
theorem FOFormula.nnfPredOccs_eq7 (pos : Bool) (φ ψ : FOFormula) :
    (φ.or ψ).nnfPredOccs pos = φ.nnfPredOccs pos ++ ψ.nnfPredOccs pos := rfl
theorem FOFormula.nnfPredOccs_eq8 (pos : Bool) (v : ℕ) (φ : FOFormula) :
    (FOFormula.ex v φ).nnfPredOccs pos = φ.nnfPredOccs pos := rfl
theorem FOFormula.nnfPredOccs_eq9 (pos : Bool) (v : ℕ) (φ : FOFormula) :
    (FOFormula.all v φ).nnfPredOccs pos = φ.nnfPredOccs pos := rfl

end Papers.arxiv_2203_09361
