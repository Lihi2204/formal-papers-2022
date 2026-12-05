module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "Abductive Reasoning in
   Intuitionistic Propositional Logic via Theorem Synthesis", arXiv:2205.05728,
   https://arxiv.org/abs/2205.05728. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic

import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Core Definitions for Abductive Reasoning in Intuitionistic Propositional Logic

This module defines the shared propositional formula syntax, definitional translation into
`Cslib.Logic.PL.Proposition`, Roy Dyckhoff's **G4ip** sequent calculus (both multiset-based and
set-based), Kripke and Boolean semantics, Dyckhoff-style termination weights, and axiom schemas
for the logic of here-and-there (`HereAndThere` and Tarau's equivalent `HereAndThereAlt`),
following Sections 1–4 of Paul Tarau, *"Abductive Reasoning in Intuitionistic Propositional Logic
via Theorem Synthesis"* (`arXiv:2205.05728`).

## Main definitions

- `ExtFormula`: extended propositional syntax (`atom`, `verum`, `falsum`, `neg`, `and`, `or`,
  `imp`, `revImp`, `iff`) from Section 2.2 (`main.tex:579-603`).
- `ExtFormula.toProposition`: definitional embedding into `Cslib.Logic.PL.Proposition`
  (`main.tex:583-590`).
- `ExtFormula.atoms`, `ExtFormula.atomFinset`, `propAtoms`: atomic variables occurring in a
  formula (`atoms_of/2`, `main.tex:699-703`).
- `ExtFormula.weight`, `sequentMeasure`: Dyckhoff-style termination measure for `G4ip` and
  `iprover` (`main.tex:535`).
- `G4ip` and `G4ipSet`: multiset-based and set-based presentations of Dyckhoff's **G4ip**
  calculus (`main.tex:540-568`).
- `KripkeModel`, `KripkeModel.Forces`: intuitionistic Kripke frame semantics.
- `evalBool`, `IsClassicalTautology`: classical truth-table semantics (`main.tex:491-506`).
- `HereAndThere`, `HereAndThereAlt`: Hosoi–Pearce–Lifschitz and Tarau axiom schemas for the
  logic of here-and-there (`main.tex:853-855, 1036-1038`).
-/

public section

universe u v

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### Extended Propositional Formulas (Section 2.2) -/

/-- Extended propositional formulas with the full set of connectives used in `iprover`:
atoms, `true` (`verum`), `false` (`falsum`), negation (`~`), conjunction (`&`), disjunction (`v`),
implication (`->`), inverse implication (`<-`), and equivalence (`<->`) (`main.tex:579-603`). -/
inductive ExtFormula (Atom : Type u) : Type u where
  /-- Propositional atom. -/
  | atom (p : Atom)
  /-- Top element `true`. -/
  | verum
  /-- Bottom element `false`. -/
  | falsum
  /-- Intuitionistic negation `~ φ`. -/
  | neg (φ : ExtFormula Atom)
  /-- Conjunction `φ & ψ`. -/
  | and (φ ψ : ExtFormula Atom)
  /-- Disjunction `φ v ψ`. -/
  | or (φ ψ : ExtFormula Atom)
  /-- Implication `φ -> ψ`. -/
  | imp (φ ψ : ExtFormula Atom)
  /-- Inverse implication `φ <- ψ` (meaning `ψ -> φ`). -/
  | revImp (φ ψ : ExtFormula Atom)
  /-- Equivalence `φ <-> ψ`. -/
  | iff (φ ψ : ExtFormula Atom)
deriving DecidableEq

/-- Definitional translation of an `ExtFormula` into the canonical `Cslib.Logic.PL.Proposition`
carrier (`main.tex:583-590`):
- `φ ← ψ ≡ ψ → φ`
- `φ ↔ ψ ≡ (φ → ψ) ∧ (ψ → φ)`
- `¬φ ≡ φ → ⊥`
- `⊤ ≡ ⊥ → ⊥`. -/
@[expose] def ExtFormula.toProposition {Atom : Type u} : ExtFormula Atom → Proposition Atom
  | .atom p => .atom p
  | .verum => .verum
  | .falsum => .falsum
  | .neg φ => .neg φ.toProposition
  | .and φ ψ => .and φ.toProposition ψ.toProposition
  | .or φ ψ => .or φ.toProposition ψ.toProposition
  | .imp φ ψ => .imp φ.toProposition ψ.toProposition
  | .revImp φ ψ => .imp ψ.toProposition φ.toProposition
  | .iff φ ψ => .and (.imp φ.toProposition ψ.toProposition) (.imp ψ.toProposition φ.toProposition)

/-- Translation of an atomic extended formula. -/
@[simp] theorem ExtFormula.toProposition_atom {Atom : Type u} (p : Atom) :
    (ExtFormula.atom p).toProposition = .atom p := rfl

/-- Translation of `true`. -/
@[simp] theorem ExtFormula.toProposition_verum {Atom : Type u} :
    (ExtFormula.verum : ExtFormula Atom).toProposition = .verum := rfl

/-- Translation of `false`. -/
@[simp] theorem ExtFormula.toProposition_falsum {Atom : Type u} :
    (ExtFormula.falsum : ExtFormula Atom).toProposition = .falsum := rfl

/-- Translation of negation. -/
@[simp] theorem ExtFormula.toProposition_neg {Atom : Type u} (φ : ExtFormula Atom) :
    φ.neg.toProposition = .neg φ.toProposition := rfl

/-- Translation of conjunction. -/
@[simp] theorem ExtFormula.toProposition_and {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.and ψ).toProposition = .and φ.toProposition ψ.toProposition := rfl

/-- Translation of disjunction. -/
@[simp] theorem ExtFormula.toProposition_or {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.or ψ).toProposition = .or φ.toProposition ψ.toProposition := rfl

/-- Translation of implication. -/
@[simp] theorem ExtFormula.toProposition_imp {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.imp ψ).toProposition = .imp φ.toProposition ψ.toProposition := rfl

/-- Translation of inverse implication. -/
@[simp] theorem ExtFormula.toProposition_revImp {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.revImp ψ).toProposition = .imp ψ.toProposition φ.toProposition := rfl

/-- Translation of equivalence. -/
@[simp] theorem ExtFormula.toProposition_iff {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.iff ψ).toProposition =
      .and (.imp φ.toProposition ψ.toProposition) (.imp ψ.toProposition φ.toProposition) := rfl

/-- Canonical embedding of `Cslib.Logic.PL.Proposition` into `ExtFormula`. -/
@[expose] def ExtFormula.ofProposition {Atom : Type u} : Proposition Atom → ExtFormula Atom
  | .atom p => .atom p
  | .falsum => .falsum
  | .and φ ψ => .and (ofProposition φ) (ofProposition ψ)
  | .or φ ψ => .or (ofProposition φ) (ofProposition ψ)
  | .imp φ ψ => .imp (ofProposition φ) (ofProposition ψ)

/-- Embedding of an atomic proposition. -/
@[simp] theorem ExtFormula.ofProposition_atom {Atom : Type u} (p : Atom) :
    ExtFormula.ofProposition (.atom p) = .atom p := rfl

/-- Embedding of `falsum`. -/
@[simp] theorem ExtFormula.ofProposition_falsum {Atom : Type u} :
    ExtFormula.ofProposition (.falsum : Proposition Atom) = .falsum := rfl

/-- Embedding of conjunction. -/
@[simp] theorem ExtFormula.ofProposition_and {Atom : Type u} (φ ψ : Proposition Atom) :
    ExtFormula.ofProposition (.and φ ψ) = .and (ofProposition φ) (ofProposition ψ) := rfl

/-- Embedding of disjunction. -/
@[simp] theorem ExtFormula.ofProposition_or {Atom : Type u} (φ ψ : Proposition Atom) :
    ExtFormula.ofProposition (.or φ ψ) = .or (ofProposition φ) (ofProposition ψ) := rfl

/-- Embedding of implication. -/
@[simp] theorem ExtFormula.ofProposition_imp {Atom : Type u} (φ ψ : Proposition Atom) :
    ExtFormula.ofProposition (.imp φ ψ) = .imp (ofProposition φ) (ofProposition ψ) := rfl

@[simp] theorem ExtFormula.toProposition_ofProposition {Atom : Type u} (φ : Proposition Atom) :
    (ExtFormula.ofProposition φ).toProposition = φ := by
  induction φ with
  | atom p => rfl
  | falsum => rfl
  | and a b iha ihb => simp [iha, ihb]
  | or a b iha ihb => simp [iha, ihb]
  | imp a b iha ihb => simp [iha, ihb]

/-- Raw list of all atomic occurrences in an `ExtFormula` (left-to-right). -/
@[expose] def ExtFormula.atomsRaw {Atom : Type u} : ExtFormula Atom → List Atom
  | .atom p => [p]
  | .verum => []
  | .falsum => []
  | .neg φ => φ.atomsRaw
  | .and φ ψ => φ.atomsRaw ++ ψ.atomsRaw
  | .or φ ψ => φ.atomsRaw ++ ψ.atomsRaw
  | .imp φ ψ => φ.atomsRaw ++ ψ.atomsRaw
  | .revImp φ ψ => φ.atomsRaw ++ ψ.atomsRaw
  | .iff φ ψ => φ.atomsRaw ++ ψ.atomsRaw

/-- Deduplicated list of atoms occurring in an `ExtFormula`, preserving first-occurrence order
(`atoms_of/2`, `main.tex:699-703`). -/
@[expose] def ExtFormula.atoms {Atom : Type u} [DecidableEq Atom] (φ : ExtFormula Atom) :
    List Atom :=
  φ.atomsRaw.eraseDups

/-- Characterization of `ExtFormula.atoms` via `atomsRaw.eraseDups`. -/
theorem ExtFormula.atoms_eq_eraseDups {Atom : Type u} [DecidableEq Atom] (φ : ExtFormula Atom) :
    φ.atoms = φ.atomsRaw.eraseDups := rfl

/-- Finset of atoms occurring in a `Cslib.Logic.PL.Proposition`. -/
@[expose] def propAtoms {Atom : Type u} [DecidableEq Atom] : Proposition Atom → Finset Atom
  | .atom p => {p}
  | .falsum => ∅
  | .and φ ψ => propAtoms φ ∪ propAtoms ψ
  | .or φ ψ => propAtoms φ ∪ propAtoms ψ
  | .imp φ ψ => propAtoms φ ∪ propAtoms ψ

/-- Atoms of an atomic proposition. -/
@[simp] theorem propAtoms_atom {Atom : Type u} [DecidableEq Atom] (p : Atom) :
    propAtoms (.atom p) = {p} := rfl

/-- Atoms of `falsum`. -/
@[simp] theorem propAtoms_falsum {Atom : Type u} [DecidableEq Atom] :
    propAtoms (.falsum : Proposition Atom) = ∅ := rfl

/-- Atoms of `⊥` (`Bot.bot`). -/
@[simp] theorem propAtoms_bot {Atom : Type u} [DecidableEq Atom] :
    propAtoms (⊥ : Proposition Atom) = ∅ := rfl

/-- Atoms of conjunction. -/
@[simp] theorem propAtoms_and {Atom : Type u} [DecidableEq Atom] (φ ψ : Proposition Atom) :
    propAtoms (.and φ ψ) = propAtoms φ ∪ propAtoms ψ := rfl

/-- Atoms of disjunction. -/
@[simp] theorem propAtoms_or {Atom : Type u} [DecidableEq Atom] (φ ψ : Proposition Atom) :
    propAtoms (.or φ ψ) = propAtoms φ ∪ propAtoms ψ := rfl

/-- Atoms of implication. -/
@[simp] theorem propAtoms_imp {Atom : Type u} [DecidableEq Atom] (φ ψ : Proposition Atom) :
    propAtoms (.imp φ ψ) = propAtoms φ ∪ propAtoms ψ := rfl

/-- Atoms of `verum` (`⊥ → ⊥`). -/
theorem propAtoms_verum {Atom : Type u} [DecidableEq Atom] :
    propAtoms (.verum : Proposition Atom) = ∅ := rfl

/-- Atoms of negation (`φ → ⊥`). -/
theorem propAtoms_neg {Atom : Type u} [DecidableEq Atom] (φ : Proposition Atom) :
    propAtoms (.neg φ) = propAtoms φ := by
  change propAtoms φ ∪ ∅ = propAtoms φ
  simp

/-- Size (number of nodes) of a `Cslib.Logic.PL.Proposition`, used for linear bounds in Mints'
transformation (`main.tex:921`). -/
@[expose] def propSize {Atom : Type u} : Proposition Atom → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .and φ ψ => propSize φ + propSize ψ + 1
  | .or φ ψ => propSize φ + propSize ψ + 1
  | .imp φ ψ => propSize φ + propSize ψ + 1

/-- Size of an atomic proposition. -/
@[simp] theorem propSize_atom {Atom : Type u} (p : Atom) : propSize (.atom p) = 1 := rfl

/-- Size of `falsum`. -/
@[simp] theorem propSize_falsum {Atom : Type u} : propSize (.falsum : Proposition Atom) = 1 := rfl

/-- Size of conjunction. -/
@[simp] theorem propSize_and {Atom : Type u} (φ ψ : Proposition Atom) :
    propSize (.and φ ψ) = propSize φ + propSize ψ + 1 := rfl

/-- Size of disjunction. -/
@[simp] theorem propSize_or {Atom : Type u} (φ ψ : Proposition Atom) :
    propSize (.or φ ψ) = propSize φ + propSize ψ + 1 := rfl

/-- Size of implication. -/
@[simp] theorem propSize_imp {Atom : Type u} (φ ψ : Proposition Atom) :
    propSize (.imp φ ψ) = propSize φ + propSize ψ + 1 := rfl

/-- Every proposition has strictly positive size. -/
theorem propSize_pos {Atom : Type u} (φ : Proposition Atom) : 1 ≤ propSize φ := by
  cases φ <;> simp

/-- Membership in `ExtFormula.atoms` agrees with membership in `propAtoms` of its translation. -/
theorem mem_atoms_iff_mem_propAtoms {Atom : Type u} [DecidableEq Atom]
    (φ : ExtFormula Atom) (p : Atom) :
    p ∈ φ.atoms ↔ p ∈ propAtoms φ.toProposition := by
  rw [ExtFormula.atoms_eq_eraseDups, List.mem_eraseDups]
  induction φ with
  | atom q => simp [ExtFormula.atomsRaw]
  | verum => simp [ExtFormula.atomsRaw]
  | falsum => simp [ExtFormula.atomsRaw]
  | neg a iha => simp [ExtFormula.atomsRaw, iha]
  | and a b iha ihb => simp [ExtFormula.atomsRaw, iha, ihb]
  | or a b iha ihb => simp [ExtFormula.atomsRaw, iha, ihb]
  | imp a b iha ihb => simp [ExtFormula.atomsRaw, iha, ihb]
  | revImp a b iha ihb =>
    simp only [ExtFormula.atomsRaw, List.mem_append, ExtFormula.toProposition_revImp,
      propAtoms_imp, Finset.mem_union, iha, ihb, or_comm]
  | iff a b iha ihb => simp [ExtFormula.atomsRaw, iha, ihb]

/-- `ExtFormula.atoms` has no duplicate atoms. -/
theorem nodup_atoms {Atom : Type u} [DecidableEq Atom] (φ : ExtFormula Atom) :
    φ.atoms.Nodup :=
  List.nodup_eraseDups _

/-! ### Dyckhoff-Style Weight and Sequent Termination Measure (Section 2.1) -/

/-- Dyckhoff-style structural weight of an `ExtFormula` (`main.tex:535`), tuned so that every
premise in **G4ip** and Tarau's `iprover` strictly decreases `sequentMeasure`. -/
@[expose] def ExtFormula.weight {Atom : Type u} : ExtFormula Atom → ℕ
  | .atom _ => 1
  | .verum => 1
  | .falsum => 1
  | .neg φ => φ.weight + 3
  | .and φ ψ => φ.weight + ψ.weight + 2
  | .or φ ψ => φ.weight + ψ.weight + 1
  | .imp φ ψ => φ.weight + ψ.weight + 1
  | .revImp φ ψ => φ.weight + ψ.weight + 2
  | .iff φ ψ => 2 * φ.weight + 2 * ψ.weight + 4

/-- Weight of an atomic formula. -/
@[simp] theorem ExtFormula.weight_atom {Atom : Type u} (p : Atom) :
    (ExtFormula.atom p).weight = 1 := rfl

/-- Weight of `true`. -/
@[simp] theorem ExtFormula.weight_verum {Atom : Type u} :
    (ExtFormula.verum : ExtFormula Atom).weight = 1 := rfl

/-- Weight of `false`. -/
@[simp] theorem ExtFormula.weight_falsum {Atom : Type u} :
    (ExtFormula.falsum : ExtFormula Atom).weight = 1 := rfl

/-- Weight of negation. -/
@[simp] theorem ExtFormula.weight_neg {Atom : Type u} (φ : ExtFormula Atom) :
    φ.neg.weight = φ.weight + 3 := rfl

/-- Weight of conjunction. -/
@[simp] theorem ExtFormula.weight_and {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.and ψ).weight = φ.weight + ψ.weight + 2 := rfl

/-- Weight of disjunction. -/
@[simp] theorem ExtFormula.weight_or {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.or ψ).weight = φ.weight + ψ.weight + 1 := rfl

/-- Weight of implication. -/
@[simp] theorem ExtFormula.weight_imp {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.imp ψ).weight = φ.weight + ψ.weight + 1 := rfl

/-- Weight of inverse implication. -/
@[simp] theorem ExtFormula.weight_revImp {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.revImp ψ).weight = φ.weight + ψ.weight + 2 := rfl

/-- Weight of equivalence. -/
@[simp] theorem ExtFormula.weight_iff {Atom : Type u} (φ ψ : ExtFormula Atom) :
    (φ.iff ψ).weight = 2 * φ.weight + 2 * ψ.weight + 4 := rfl

/-- Every extended formula has weight at least `1`. -/
theorem ExtFormula.weight_pos {Atom : Type u} (φ : ExtFormula Atom) : 1 ≤ φ.weight := by
  cases φ <;> simp

/-- Base-3 exponential multiset-embedding measure for a context list `Vs`. -/
@[expose] def ctxMeasure {Atom : Type u} : List (ExtFormula Atom) → ℕ
  | [] => 0
  | φ :: Vs => 3 ^ φ.weight + ctxMeasure Vs

/-- Sequent termination measure `3 ^ G.weight + ∑_{φ ∈ Vs} 3 ^ φ.weight` for `iprover`. -/
@[expose] def sequentMeasure {Atom : Type u} (G : ExtFormula Atom)
    (Vs : List (ExtFormula Atom)) : ℕ :=
  3 ^ G.weight + ctxMeasure Vs

/-- Additive decomposition of `sequentMeasure`. -/
theorem sequentMeasure_eq_add {Atom : Type u} (G : ExtFormula Atom)
    (Vs : List (ExtFormula Atom)) :
    sequentMeasure G Vs = 3 ^ G.weight + ctxMeasure Vs := rfl

@[simp] theorem ctxMeasure_nil {Atom : Type u} : ctxMeasure ([] : List (ExtFormula Atom)) = 0 :=
  rfl

@[simp] theorem ctxMeasure_cons {Atom : Type u} (φ : ExtFormula Atom)
    (Vs : List (ExtFormula Atom)) :
    ctxMeasure (φ :: Vs) = 3 ^ φ.weight + ctxMeasure Vs :=
  rfl

theorem ctxMeasure_append {Atom : Type u} (Vs Ws : List (ExtFormula Atom)) :
    ctxMeasure (Vs ++ Ws) = ctxMeasure Vs + ctxMeasure Ws := by
  induction Vs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-! ### Roy Dyckhoff's **G4ip** Sequent Calculus (Section 2.1, `main.tex:540-568`) -/

/-- Roy Dyckhoff's contraction-free intuitionistic sequent calculus **G4ip** with multiset contexts
(`main.tex:540-566`). Every constructor corresponds 1:1 to a rule in the inference figure. -/
inductive G4ip {Atom : Type u} : Multiset (Proposition Atom) → Proposition Atom → Prop where
  /-- Atomic axiom `Ax`: `Γ, p ⇒ p`. -/
  | ax (Γ : Multiset (Proposition Atom)) (p : Atom) :
      G4ip (.atom p ::ₘ Γ) (.atom p)
  /-- Left falsum `L⊥`: `Γ, ⊥ ⇒ Δ`. -/
  | lBot (Γ : Multiset (Proposition Atom)) (Δ : Proposition Atom) :
      G4ip (.falsum ::ₘ Γ) Δ
  /-- Right conjunction `R∧`: from `Γ ⇒ φ` and `Γ ⇒ ψ`, infer `Γ ⇒ φ ∧ ψ`. -/
  | rAnd {Γ : Multiset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ip Γ φ → G4ip Γ ψ → G4ip Γ (.and φ ψ)
  /-- Left conjunction `L∧`: from `Γ, φ, ψ ⇒ Δ`, infer `Γ, φ ∧ ψ ⇒ Δ`. -/
  | lAnd {Γ : Multiset (Proposition Atom)} {φ ψ Δ : Proposition Atom} :
      G4ip (φ ::ₘ ψ ::ₘ Γ) Δ → G4ip (.and φ ψ ::ₘ Γ) Δ
  /-- Right disjunction left `R∨₀`: from `Γ ⇒ φ`, infer `Γ ⇒ φ ∨ ψ`. -/
  | rOr₁ {Γ : Multiset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ip Γ φ → G4ip Γ (.or φ ψ)
  /-- Right disjunction right `R∨₁`: from `Γ ⇒ ψ`, infer `Γ ⇒ φ ∨ ψ`. -/
  | rOr₂ {Γ : Multiset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ip Γ ψ → G4ip Γ (.or φ ψ)
  /-- Left disjunction `L∨`: from `Γ, φ ⇒ Δ` and `Γ, ψ ⇒ Δ`, infer `Γ, φ ∨ ψ ⇒ Δ`. -/
  | lOr {Γ : Multiset (Proposition Atom)} {φ ψ Δ : Proposition Atom} :
      G4ip (φ ::ₘ Γ) Δ → G4ip (ψ ::ₘ Γ) Δ → G4ip (.or φ ψ ::ₘ Γ) Δ
  /-- Right implication `R→`: from `Γ, φ ⇒ ψ`, infer `Γ ⇒ φ → ψ`. -/
  | rImp {Γ : Multiset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ip (φ ::ₘ Γ) ψ → G4ip Γ (.imp φ ψ)
  /-- Left atomic implication `Lp→`: from `Γ, p, φ ⇒ Δ`, infer `Γ, p, p → φ ⇒ Δ`. -/
  | lpImp {Γ : Multiset (Proposition Atom)} {p : Atom} {φ Δ : Proposition Atom} :
      G4ip (.atom p ::ₘ φ ::ₘ Γ) Δ → G4ip (.atom p ::ₘ .imp (.atom p) φ ::ₘ Γ) Δ
  /-- Left conjunctive implication `L∧→`: from `Γ, φ → (ψ → γ) ⇒ Δ`, infer `Γ, (φ ∧ ψ) → γ ⇒ Δ`. -/
  | lAndImp {Γ : Multiset (Proposition Atom)} {φ ψ γ Δ : Proposition Atom} :
      G4ip (.imp φ (.imp ψ γ) ::ₘ Γ) Δ → G4ip (.imp (.and φ ψ) γ ::ₘ Γ) Δ
  /-- Left disjunctive implication `L∨→`: from `Γ, φ → γ, ψ → γ ⇒ Δ`,
  infer `Γ, (φ ∨ ψ) → γ ⇒ Δ`. -/
  | lOrImp {Γ : Multiset (Proposition Atom)} {φ ψ γ Δ : Proposition Atom} :
      G4ip (.imp φ γ ::ₘ .imp ψ γ ::ₘ Γ) Δ → G4ip (.imp (.or φ ψ) γ ::ₘ Γ) Δ
  /-- Left implicative implication `L→→`: from `Γ, ψ → γ ⇒ φ → ψ` and `Γ, γ ⇒ Δ`,
  infer `Γ, (φ → ψ) → γ ⇒ Δ`. -/
  | lImpImp {Γ : Multiset (Proposition Atom)} {φ ψ γ Δ : Proposition Atom} :
      G4ip (.imp ψ γ ::ₘ Γ) (.imp φ ψ) → G4ip (γ ::ₘ Γ) Δ →
      G4ip (.imp (.imp φ ψ) γ ::ₘ Γ) Δ

/-- Set-context formulation of Dyckhoff's **G4ip** calculus (`main.tex:566-568`), where contexts
are finite sets `Finset (Proposition Atom)` with duplicate formulas eliminated. -/
inductive G4ipSet {Atom : Type u} [DecidableEq Atom] :
    Finset (Proposition Atom) → Proposition Atom → Prop where
  /-- Atomic axiom `Ax`: `p ∈ Γ` implies `Γ ⇒ p`. -/
  | ax {Γ : Finset (Proposition Atom)} {p : Atom} (h : .atom p ∈ Γ) :
      G4ipSet Γ (.atom p)
  /-- Left falsum `L⊥`: `⊥ ∈ Γ` implies `Γ ⇒ Δ`. -/
  | lBot {Γ : Finset (Proposition Atom)} {Δ : Proposition Atom} (h : .falsum ∈ Γ) :
      G4ipSet Γ Δ
  /-- Right conjunction `R∧`. -/
  | rAnd {Γ : Finset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ipSet Γ φ → G4ipSet Γ ψ → G4ipSet Γ (.and φ ψ)
  /-- Left conjunction `L∧`. -/
  | lAnd {Γ : Finset (Proposition Atom)} {φ ψ Δ : Proposition Atom}
      (h : .and φ ψ ∈ Γ) :
      G4ipSet (insert φ (insert ψ (Γ.erase (.and φ ψ)))) Δ → G4ipSet Γ Δ
  /-- Right disjunction left `R∨₀`. -/
  | rOr₁ {Γ : Finset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ipSet Γ φ → G4ipSet Γ (.or φ ψ)
  /-- Right disjunction right `R∨₁`. -/
  | rOr₂ {Γ : Finset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ipSet Γ ψ → G4ipSet Γ (.or φ ψ)
  /-- Left disjunction `L∨`. -/
  | lOr {Γ : Finset (Proposition Atom)} {φ ψ Δ : Proposition Atom}
      (h : .or φ ψ ∈ Γ) :
      G4ipSet (insert φ (Γ.erase (.or φ ψ))) Δ →
      G4ipSet (insert ψ (Γ.erase (.or φ ψ))) Δ → G4ipSet Γ Δ
  /-- Right implication `R→`. -/
  | rImp {Γ : Finset (Proposition Atom)} {φ ψ : Proposition Atom} :
      G4ipSet (insert φ Γ) ψ → G4ipSet Γ (.imp φ ψ)
  /-- Left atomic implication `Lp→`. -/
  | lpImp {Γ : Finset (Proposition Atom)} {p : Atom} {φ Δ : Proposition Atom}
      (hp : .atom p ∈ Γ) (himp : .imp (.atom p) φ ∈ Γ) :
      G4ipSet (insert φ (Γ.erase (.imp (.atom p) φ))) Δ → G4ipSet Γ Δ
  /-- Left conjunctive implication `L∧→`. -/
  | lAndImp {Γ : Finset (Proposition Atom)} {φ ψ γ Δ : Proposition Atom}
      (h : .imp (.and φ ψ) γ ∈ Γ) :
      G4ipSet (insert (.imp φ (.imp ψ γ)) (Γ.erase (.imp (.and φ ψ) γ))) Δ → G4ipSet Γ Δ
  /-- Left disjunctive implication `L∨→`. -/
  | lOrImp {Γ : Finset (Proposition Atom)} {φ ψ γ Δ : Proposition Atom}
      (h : .imp (.or φ ψ) γ ∈ Γ) :
      G4ipSet (insert (.imp φ γ) (insert (.imp ψ γ) (Γ.erase (.imp (.or φ ψ) γ)))) Δ →
      G4ipSet Γ Δ
  /-- Left implicative implication `L→→`. -/
  | lImpImp {Γ : Finset (Proposition Atom)} {φ ψ γ Δ : Proposition Atom}
      (h : .imp (.imp φ ψ) γ ∈ Γ) :
      G4ipSet (insert (.imp ψ γ) (Γ.erase (.imp (.imp φ ψ) γ))) (.imp φ ψ) →
      G4ipSet (insert γ (Γ.erase (.imp (.imp φ ψ) γ))) Δ → G4ipSet Γ Δ

/-! ### Kripke Semantics for Intuitionistic Propositional Logic -/

/-- A Kripke model for intuitionistic propositional logic over atoms `Atom`: a preordered set of
worlds with a persistent atomic valuation. -/
structure KripkeModel (Atom : Type u) : Type (max u (v + 1)) where
  /-- Type of worlds in the Kripke frame. -/
  World : Type v
  /-- Accessibility relation on worlds. -/
  le : World → World → Prop
  /-- Accessibility is reflexive. -/
  le_refl : ∀ w, le w w
  /-- Accessibility is transitive. -/
  le_trans : ∀ {w₁ w₂ w₃}, le w₁ w₂ → le w₂ w₃ → le w₁ w₃
  /-- Atomic valuation at each world. -/
  val : World → Atom → Prop
  /-- Atomic truth persists upward along accessibility. -/
  val_mono : ∀ {w₁ w₂ p}, le w₁ w₂ → val w₁ p → val w₂ p

/-- Kripke forcing relation `M, w ⊩ φ` for `Cslib.Logic.PL.Proposition`. -/
@[expose] def KripkeModel.Forces {Atom : Type u} (M : KripkeModel.{u, v} Atom) :
    M.World → Proposition Atom → Prop
  | w, .atom p => M.val w p
  | _, .falsum => False
  | w, .and φ ψ => M.Forces w φ ∧ M.Forces w ψ
  | w, .or φ ψ => M.Forces w φ ∨ M.Forces w ψ
  | w, .imp φ ψ => ∀ w', M.le w w' → M.Forces w' φ → M.Forces w' ψ

/-- Persistence (monotonicity) of Kripke forcing for arbitrary propositions. -/
theorem KripkeModel.forces_mono {Atom : Type u} (M : KripkeModel.{u, v} Atom)
    {w₁ w₂ : M.World} (h : M.le w₁ w₂) {φ : Proposition Atom} (hφ : M.Forces w₁ φ) :
    M.Forces w₂ φ := by
  induction φ with
  | atom p => exact M.val_mono h hφ
  | falsum => exact hφ
  | and a b iha ihb => exact ⟨iha hφ.1, ihb hφ.2⟩
  | or a b iha ihb => exact hφ.elim (fun ha ↦ Or.inl (iha ha)) (fun hb ↦ Or.inr (ihb hb))
  | imp a b _ _ => exact fun w₃ hw ha ↦ hφ w₃ (M.le_trans h hw) ha

/-- Forcing of an atomic proposition. -/
@[simp] theorem KripkeModel.forces_atom {Atom : Type u} (M : KripkeModel.{u, v} Atom)
    (w : M.World) (p : Atom) : M.Forces w (.atom p) ↔ M.val w p :=
  Iff.rfl

/-- Forcing of `falsum` is always `False`. -/
@[simp] theorem KripkeModel.forces_falsum {Atom : Type u} (M : KripkeModel.{u, v} Atom)
    (w : M.World) : M.Forces w .falsum ↔ False :=
  Iff.rfl

/-- Forcing of a conjunction. -/
theorem KripkeModel.forces_and_iff {Atom : Type u} (M : KripkeModel.{u, v} Atom)
    (w : M.World) (φ ψ : Proposition Atom) :
    M.Forces w (.and φ ψ) ↔ M.Forces w φ ∧ M.Forces w ψ :=
  Iff.rfl

/-- Forcing of a disjunction. -/
theorem KripkeModel.forces_or_iff {Atom : Type u} (M : KripkeModel.{u, v} Atom)
    (w : M.World) (φ ψ : Proposition Atom) :
    M.Forces w (.or φ ψ) ↔ M.Forces w φ ∨ M.Forces w ψ :=
  Iff.rfl

/-- Forcing of an implication. -/
theorem KripkeModel.forces_imp_iff {Atom : Type u} (M : KripkeModel.{u, v} Atom)
    (w : M.World) (φ ψ : Proposition Atom) :
    M.Forces w (.imp φ ψ) ↔ ∀ w', M.le w w' → M.Forces w' φ → M.Forces w' ψ :=
  Iff.rfl

/-- Forcing of `⊤` (`⊥ → ⊥`) holds at every world of every Kripke model. -/
theorem KripkeModel.forces_verum {Atom : Type u} (M : KripkeModel.{u, v} Atom) (w : M.World) :
    M.Forces w .verum :=
  fun _ _ h ↦ h

/-- Forcing of `¬φ` (`φ → ⊥`) means no accessible world forces `φ`. -/
theorem KripkeModel.forces_neg_iff {Atom : Type u} (M : KripkeModel.{u, v} Atom)
    (w : M.World) (φ : Proposition Atom) :
    M.Forces w (.neg φ) ↔ ∀ w', M.le w w' → ¬M.Forces w' φ :=
  Iff.rfl

/-- Universe-lifted Kripke model, showing validity across universe levels agrees with `Type 0`. -/
@[expose] def KripkeModel.ulift {Atom : Type u} (M : KripkeModel.{u, 0} Atom) :
    KripkeModel.{u, v} Atom where
  World := ULift.{v} M.World
  le w₁ w₂ := M.le w₁.down w₂.down
  le_refl w := M.le_refl w.down
  le_trans h₁ h₂ := M.le_trans h₁ h₂
  val w p := M.val w.down p
  val_mono h hv := M.val_mono h hv

/-- Forcing is invariant under `KripkeModel.ulift`. -/
theorem KripkeModel.forces_ulift_iff {Atom : Type u} (M : KripkeModel.{u, 0} Atom)
    (w : M.World) (φ : Proposition Atom) :
    M.ulift.{u, v}.Forces (ULift.up w) φ ↔ M.Forces w φ := by
  induction φ generalizing w with
  | atom p => rfl
  | falsum => rfl
  | and a b iha ihb => simp [Forces, iha, ihb]
  | or a b iha ihb => simp [Forces, iha, ihb]
  | imp a b iha ihb =>
    constructor
    · intro h w' hle ha
      exact (ihb w').mp (h (ULift.up w') hle ((iha w').mpr ha))
    · intro h w' hle ha
      exact (ihb w'.down).mpr (h w'.down hle ((iha w'.down).mp ha))

/-! ### Classical Boolean Semantics (Sections 1 & 2.3) -/

/-- Classical Boolean truth-table evaluation of a `Cslib.Logic.PL.Proposition`
(`main.tex:491-506`). -/
@[expose] def evalBool {Atom : Type u} (v : Atom → Bool) : Proposition Atom → Bool
  | .atom p => v p
  | .falsum => false
  | .and φ ψ => evalBool v φ && evalBool v ψ
  | .or φ ψ => evalBool v φ || evalBool v ψ
  | .imp φ ψ => !evalBool v φ || evalBool v ψ

/-- A proposition is a classical tautology if it evaluates to `true` under every Boolean
assignment. -/
def IsClassicalTautology {Atom : Type u} (φ : Proposition Atom) : Prop :=
  ∀ v : Atom → Bool, evalBool v φ = true

/-- Characterization of `IsClassicalTautology`. -/
theorem isClassicalTautology_iff {Atom : Type u} (φ : Proposition Atom) :
    IsClassicalTautology φ ↔ ∀ v : Atom → Bool, evalBool v φ = true :=
  Iff.rfl

/-- Boolean evaluation of an atomic proposition. -/
@[simp] theorem evalBool_atom {Atom : Type u} (v : Atom → Bool) (p : Atom) :
    evalBool v (.atom p) = v p := rfl

/-- Boolean evaluation of `falsum`. -/
@[simp] theorem evalBool_falsum {Atom : Type u} (v : Atom → Bool) :
    evalBool v .falsum = false := rfl

/-- Boolean evaluation of conjunction. -/
@[simp] theorem evalBool_and {Atom : Type u} (v : Atom → Bool) (φ ψ : Proposition Atom) :
    evalBool v (.and φ ψ) = (evalBool v φ && evalBool v ψ) := rfl

/-- Boolean evaluation of disjunction. -/
@[simp] theorem evalBool_or {Atom : Type u} (v : Atom → Bool) (φ ψ : Proposition Atom) :
    evalBool v (.or φ ψ) = (evalBool v φ || evalBool v ψ) := rfl

/-- Boolean evaluation of implication. -/
@[simp] theorem evalBool_imp {Atom : Type u} (v : Atom → Bool) (φ ψ : Proposition Atom) :
    evalBool v (.imp φ ψ) = (!evalBool v φ || evalBool v ψ) := rfl

/-- Evaluation of `⊥` (`Bot.bot`) is always `false`. -/
@[simp] theorem evalBool_bot {Atom : Type u} (v : Atom → Bool) :
    evalBool v (⊥ : Proposition Atom) = false :=
  rfl

/-- Evaluation of `⊤` (`Proposition.verum`) is always `true`. -/
theorem evalBool_verum {Atom : Type u} (v : Atom → Bool) :
    evalBool v .verum = true :=
  rfl

/-- Evaluation of `¬φ` (`Proposition.neg φ`) negates `evalBool v φ`. -/
theorem evalBool_neg {Atom : Type u} (v : Atom → Bool) (φ : Proposition Atom) :
    evalBool v (.neg φ) = !evalBool v φ := by
  simp [evalBool]

/-- Boolean evaluation depends only on the values of `v` on atoms occurring in `φ`. -/
theorem evalBool_congr {Atom : Type u} [DecidableEq Atom] {v₁ v₂ : Atom → Bool}
    {φ : Proposition Atom} (h : ∀ p ∈ propAtoms φ, v₁ p = v₂ p) :
    evalBool v₁ φ = evalBool v₂ φ := by
  induction φ with
  | atom p => exact h p (Finset.mem_singleton_self p)
  | falsum => rfl
  | and a b iha ihb =>
    simp only [evalBool]
    rw [iha (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ihb (fun p hp ↦ h p (Finset.mem_union_right _ hp))]
  | or a b iha ihb =>
    simp only [evalBool]
    rw [iha (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ihb (fun p hp ↦ h p (Finset.mem_union_right _ hp))]
  | imp a b iha ihb =>
    simp only [evalBool]
    rw [iha (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ihb (fun p hp ↦ h p (Finset.mem_union_right _ hp))]

/-! ### Logic of Here-and-There Axiom Schemas (Sections 3.3 & 4.2) -/

/-- Axiom schema of the logic of here-and-there (**HT**) over intuitionistic propositional logic:
`f ∨ (f → g) ∨ ¬g` (`main.tex:853-855`, citing Pearce 1997 and Lifschitz et al. 2001). -/
def HereAndThere (Atom : Type u) : Set (Proposition Atom) :=
  {.or f (.or (.imp f g) (.neg g)) | (f : Proposition Atom) (g : Proposition Atom)}

/-- Alternative axiom schema for the logic of here-and-there discovered via Mints premise
synthesis in Section 4.2 (`main.tex:1036-1038`): `f ∨ (f → g) ∨ (g → ¬g)`. -/
def HereAndThereAlt (Atom : Type u) : Set (Proposition Atom) :=
  {.or f (.or (.imp f g) (.imp g (.neg g))) | (f : Proposition Atom) (g : Proposition Atom)}

/-- Membership characterization for `HereAndThere`. -/
theorem mem_hereAndThere_iff {Atom : Type u} (φ : Proposition Atom) :
    φ ∈ HereAndThere Atom ↔ ∃ f g : Proposition Atom, .or f (.or (.imp f g) (.neg g)) = φ :=
  Iff.rfl

/-- Membership witness for `HereAndThere`. -/
theorem mem_hereAndThere {Atom : Type u} (f g : Proposition Atom) :
    .or f (.or (.imp f g) (.neg g)) ∈ HereAndThere Atom :=
  ⟨f, g, rfl⟩

/-- Membership characterization for `HereAndThereAlt`. -/
theorem mem_hereAndThereAlt_iff {Atom : Type u} (φ : Proposition Atom) :
    φ ∈ HereAndThereAlt Atom ↔
      ∃ f g : Proposition Atom, .or f (.or (.imp f g) (.imp g (.neg g))) = φ :=
  Iff.rfl

/-- Membership witness for `HereAndThereAlt`. -/
theorem mem_hereAndThereAlt {Atom : Type u} (f g : Proposition Atom) :
    .or f (.or (.imp f g) (.imp g (.neg g))) ∈ HereAndThereAlt Atom :=
  ⟨f, g, rfl⟩

end Papers.arxiv_2205_05728
