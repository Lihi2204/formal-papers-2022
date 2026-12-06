module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Insert

/-!
# Standpoint Logic Syntax, Subformulae, and Colour Knowledge-Integration Example

Formalizes the syntax of propositional standpoint logic ($\mathcal{L}_{\preceq}$ and
$\mathcal{L}_{\mathcal{V}}$ in negation normal form), standpoint implications
$\bigwedge \Gamma \to \varphi$, dual derived connectives (negation, implication, indeterminacy
$\mathcal{I}_s$, determinacy $\mathcal{D}_s$, finite disjunctions/conjunctions), the subformula
set $\mathrm{sufo}(\varphi)$ and size $|\varphi| := |\mathrm{sufo}(\varphi)|$, structural AST
size `Formula.astSize`, and the running multi-perspective colour specification `(F1)`–`(F5)`.

## Main declarations

- `Papers.arxiv_2205_02749.Sharpening`: sharpening statements $s \preceq s'$ in
  $\mathcal{L}_{\preceq}$.
- `Papers.arxiv_2205_02749.Formula`: formulae of $\mathcal{L}_{\mathcal{V}}$ in negation normal
  form, with derived operations `neg`, `imp`, `topOf`, `botOf`, `top`, `bot`, `indet`, `det`,
  `disjListOf`, `disjList`, `conjListOf`, `mapStandpoints`, and `standpoints`.
- `Papers.arxiv_2205_02749.StandpointImplication`: standpoint implications
  $\bigwedge \Gamma \to \varphi$.
- `Papers.arxiv_2205_02749.Formula.subformulas`, `Formula.IsSubformula`, `Formula.sufoCard`,
  `Formula.astSize`, `StandpointImplication.size`, `StandpointImplication.astComplexity`:
  subformula closure, cardinality $|\mathrm{sufo}(\varphi)|$, and structural AST complexity.
- `Papers.arxiv_2205_02749.ColourProp`, `ColourStandpoint`, `colourF1`–`colourF5`: syntax of the
  three-standpoint colour integration example.

## Source correspondence

- `introduction.tex` (Example 1, `(F1)`–`(F5)`, lines 14--59): `ColourProp`, `ColourStandpoint`,
  `colourF1`–`colourF5`.
- `stpoint-logic.tex` (Definition 1, lines 77--85):
  `Sharpening`, `Formula`, `StandpointImplication`, derived connectives.
- `stpoint-logic.tex` (Definition 2, lines 100--113):
  `Formula.subformulas`, `Formula.IsSubformula`, `Formula.sufoCard`.
- `proof-search.tex` (input size $|\Phi| := |\mathcal{S}| + |\varphi|$, line 318):
  `StandpointImplication.size` and `StandpointImplication.astComplexity`.

## Formalization Notes

- Using $|\mathrm{sufo}(\varphi)|$ in place of AST occurrence count breaks polynomial termination
  for colored proof search; `Formula.astSize` and `StandpointImplication.astComplexity` capture the
  AST measure cleanly.

-/

public section

namespace Papers.arxiv_2205_02749

universe u v

/-! ### Sharpening Statements (`L_⪯`) -/

/-- A sharpening statement $s \preceq s'$ asserting that standpoint `lhs` is sharper than `rhs`. -/
@[ext]
structure Sharpening (S : Type v) where
  /-- The sharper (more specific) standpoint symbol. -/
  lhs : S
  /-- The coarser (more general) standpoint symbol. -/
  rhs : S
  deriving DecidableEq

namespace Sharpening

/-- Maps a function `f : S → S'` over both endpoints of a sharpening statement. -/
@[expose] def map {S : Type v} {S' : Type*} (f : S → S') (γ : Sharpening S) : Sharpening S' :=
  ⟨f γ.lhs, f γ.rhs⟩

lemma map_def {S : Type v} {S' : Type*} (f : S → S') (γ : Sharpening S) :
    γ.map f = ⟨f γ.lhs, f γ.rhs⟩ := by rfl

@[simp, grind =]
lemma map_lhs {S : Type v} {S' : Type*} (f : S → S') (γ : Sharpening S) :
    (γ.map f).lhs = f γ.lhs := by rfl

@[simp, grind =]
lemma map_rhs {S : Type v} {S' : Type*} (f : S → S') (γ : Sharpening S) :
    (γ.map f).rhs = f γ.rhs := by rfl

@[simp]
lemma map_id {S : Type v} (γ : Sharpening S) : γ.map id = γ := by rfl

lemma map_comp {S₁ S₂ S₃ : Type*} (g : S₂ → S₃) (f : S₁ → S₂) (γ : Sharpening S₁) :
    (γ.map f).map g = γ.map (g ∘ f) := by rfl

end Sharpening

/-! ### Formulae of Standpoint Logic (`L_V`) in Negation Normal Form -/

/-- Propositional standpoint logic formulae over propositional variables `P` and standpoint
symbols `S`, presented natively in negation normal form. -/
inductive Formula (P : Type u) (S : Type v) : Type (max u v) where
  /-- Positive propositional atom $p$. -/
  | atom (p : P) : Formula P S
  /-- Negated propositional atom $\neg p$. -/
  | negAtom (p : P) : Formula P S
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : Formula P S) : Formula P S
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Formula P S) : Formula P S
  /-- Unequivocal necessity modality $\Box_s \varphi$ for standpoint $s$. -/
  | box (s : S) (φ : Formula P S) : Formula P S
  /-- Conceivable possibility modality $\Diamond_s \varphi$ for standpoint $s$. -/
  | dia (s : S) (φ : Formula P S) : Formula P S
  deriving DecidableEq

namespace Formula

section Connectives
variable {P : Type u} {S : Type v}

/-- Syntactic negation normal form dualization $\neg \varphi$. -/
def neg : Formula P S → Formula P S
  | atom p => negAtom p
  | negAtom p => atom p
  | or φ ψ => and (neg φ) (neg ψ)
  | and φ ψ => or (neg φ) (neg ψ)
  | box s φ => dia s (neg φ)
  | dia s φ => box s (neg φ)

lemma neg_def (φ : Formula P S) :
    φ.neg = match φ with
      | atom p => negAtom p
      | negAtom p => atom p
      | or a b => and (neg a) (neg b)
      | and a b => or (neg a) (neg b)
      | box s a => dia s (neg a)
      | dia s a => box s (neg a) := by
  cases φ <;> rfl

@[simp, grind =] lemma neg_atom (p : P) : (atom p : Formula P S).neg = negAtom p := by rfl
@[simp, grind =] lemma neg_negAtom (p : P) : (negAtom p : Formula P S).neg = atom p := by rfl
@[simp, grind =] lemma neg_or (φ ψ : Formula P S) : (or φ ψ).neg = and φ.neg ψ.neg := by rfl
@[simp, grind =] lemma neg_and (φ ψ : Formula P S) : (and φ ψ).neg = or φ.neg ψ.neg := by rfl
@[simp, grind =] lemma neg_box (s : S) (φ : Formula P S) : (box s φ).neg = dia s φ.neg := by rfl
@[simp, grind =] lemma neg_dia (s : S) (φ : Formula P S) : (dia s φ).neg = box s φ.neg := by rfl

@[simp, grind =]
lemma neg_neg (φ : Formula P S) : φ.neg.neg = φ := by
  induction φ with
  | atom _ | negAtom _ => rfl
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]
  | dia _ _ ih => simp [ih]

/-- Material implication shorthand $\varphi \to \psi := \neg \varphi \lor \psi$. -/
def imp (φ ψ : Formula P S) : Formula P S := or φ.neg ψ

lemma imp_def (φ ψ : Formula P S) : φ.imp ψ = or φ.neg ψ := by rfl

/-- Explicit truth shorthand $\top_{p} := p \lor \neg p$ built on atom `p`. -/
def topOf (p : P) : Formula P S := or (atom p) (negAtom p)

lemma topOf_def (p : P) : (topOf p : Formula P S) = or (atom p) (negAtom p) := by rfl

/-- Explicit falsum shorthand $\bot_{p} := p \land \neg p$ built on atom `p`. -/
def botOf (p : P) : Formula P S := and (atom p) (negAtom p)

lemma botOf_def (p : P) : (botOf p : Formula P S) = and (atom p) (negAtom p) := by rfl

/-- Truth shorthand $\top$ when the propositional vocabulary `P` is nonempty. -/
noncomputable def top [Nonempty P] : Formula P S := topOf (Classical.arbitrary P)

lemma top_def [Nonempty P] : (top : Formula P S) = topOf (Classical.arbitrary P) := by rfl

/-- Falsum shorthand $\bot$ when the propositional vocabulary `P` is nonempty. -/
noncomputable def bot [Nonempty P] : Formula P S := botOf (Classical.arbitrary P)

lemma bot_def [Nonempty P] : (bot : Formula P S) = botOf (Classical.arbitrary P) := by rfl

/-- Standpoint indeterminacy operator $\mathcal{I}_s \varphi := \Diamond_s \varphi \land
\Diamond_s \neg \varphi$. -/
def indet (s : S) (φ : Formula P S) : Formula P S := and (dia s φ) (dia s φ.neg)

lemma indet_def (s : S) (φ : Formula P S) :
    indet s φ = and (dia s φ) (dia s φ.neg) := by rfl

/-- Standpoint determinacy operator $\mathcal{D}_s \varphi := \Box_s \varphi \lor
\Box_s \neg \varphi$. -/
def det (s : S) (φ : Formula P S) : Formula P S := or (box s φ) (box s φ.neg)

lemma det_def (s : S) (φ : Formula P S) :
    det s φ = or (box s φ) (box s φ.neg) := by rfl

/-- Finite disjunction $\bigvee L$ with fallback $\bot_{p_0}$ when `L` is empty. -/
def disjListOf (p₀ : P) : List (Formula P S) → Formula P S
  | [] => botOf p₀
  | [φ] => φ
  | φ :: ψ :: rest => or φ (disjListOf p₀ (ψ :: rest))

lemma disjListOf_def (p₀ : P) (L : List (Formula P S)) :
    disjListOf p₀ L = match L with
      | [] => botOf p₀
      | [φ] => φ
      | φ :: ψ :: rest => or φ (disjListOf p₀ (ψ :: rest)) := by
  rcases L with _ | ⟨φ, _ | ⟨ψ, rest⟩⟩ <;> rfl

@[simp, grind =] lemma disjListOf_nil (p₀ : P) :
    (disjListOf p₀ [] : Formula P S) = botOf p₀ := by rfl
@[simp, grind =] lemma disjListOf_singleton (p₀ : P) (φ : Formula P S) :
    disjListOf p₀ [φ] = φ := by rfl
@[simp, grind =] lemma disjListOf_cons_cons (p₀ : P) (φ ψ : Formula P S)
    (rest : List (Formula P S)) :
    disjListOf p₀ (φ :: ψ :: rest) = or φ (disjListOf p₀ (ψ :: rest)) := by rfl

/-- Finite disjunction $\bigvee L$ using `bot` when `L = []`. -/
noncomputable def disjList [Nonempty P] (L : List (Formula P S)) : Formula P S :=
  disjListOf (Classical.arbitrary P) L

lemma disjList_def [Nonempty P] (L : List (Formula P S)) :
    disjList L = disjListOf (Classical.arbitrary P) L := by rfl

/-- Finite conjunction $\bigwedge L$ with fallback $\top_{p_0}$ when `L` is empty. -/
def conjListOf (p₀ : P) : List (Formula P S) → Formula P S
  | [] => topOf p₀
  | [φ] => φ
  | φ :: ψ :: rest => and φ (conjListOf p₀ (ψ :: rest))

lemma conjListOf_def (p₀ : P) (L : List (Formula P S)) :
    conjListOf p₀ L = match L with
      | [] => topOf p₀
      | [φ] => φ
      | φ :: ψ :: rest => and φ (conjListOf p₀ (ψ :: rest)) := by
  rcases L with _ | ⟨φ, _ | ⟨ψ, rest⟩⟩ <;> rfl

@[simp, grind =] lemma conjListOf_nil (p₀ : P) :
    (conjListOf p₀ [] : Formula P S) = topOf p₀ := by rfl
@[simp, grind =] lemma conjListOf_singleton (p₀ : P) (φ : Formula P S) :
    conjListOf p₀ [φ] = φ := by rfl
@[simp, grind =] lemma conjListOf_cons_cons (p₀ : P) (φ ψ : Formula P S)
    (rest : List (Formula P S)) :
    conjListOf p₀ (φ :: ψ :: rest) = and φ (conjListOf p₀ (ψ :: rest)) := by rfl

/-- Maps standpoint symbols along `f : S → S'` inside a formula. -/
@[expose] def mapStandpoints {S' : Type*} (f : S → S') : Formula P S → Formula P S'
  | atom p => atom p
  | negAtom p => negAtom p
  | or φ ψ => or (mapStandpoints f φ) (mapStandpoints f ψ)
  | and φ ψ => and (mapStandpoints f φ) (mapStandpoints f ψ)
  | box s φ => box (f s) (mapStandpoints f φ)
  | dia s φ => dia (f s) (mapStandpoints f φ)

lemma mapStandpoints_def {S' : Type*} (f : S → S') (φ : Formula P S) :
    φ.mapStandpoints f = match φ with
      | atom p => atom p
      | negAtom p => negAtom p
      | or a b => or (mapStandpoints f a) (mapStandpoints f b)
      | and a b => and (mapStandpoints f a) (mapStandpoints f b)
      | box s a => box (f s) (mapStandpoints f a)
      | dia s a => dia (f s) (mapStandpoints f a) := by
  cases φ <;> rfl

@[simp, grind =] lemma mapStandpoints_atom {S' : Type*} (f : S → S') (p : P) :
    (atom p : Formula P S).mapStandpoints f = atom p := by rfl
@[simp, grind =] lemma mapStandpoints_negAtom {S' : Type*} (f : S → S') (p : P) :
    (negAtom p : Formula P S).mapStandpoints f = negAtom p := by rfl
@[simp, grind =] lemma mapStandpoints_or {S' : Type*} (f : S → S') (φ ψ : Formula P S) :
    (or φ ψ).mapStandpoints f = or (φ.mapStandpoints f) (ψ.mapStandpoints f) := by rfl
@[simp, grind =] lemma mapStandpoints_and {S' : Type*} (f : S → S') (φ ψ : Formula P S) :
    (and φ ψ).mapStandpoints f = and (φ.mapStandpoints f) (ψ.mapStandpoints f) := by rfl
@[simp, grind =] lemma mapStandpoints_box {S' : Type*} (f : S → S') (s : S) (φ : Formula P S) :
    (box s φ).mapStandpoints f = box (f s) (φ.mapStandpoints f) := by rfl
@[simp, grind =] lemma mapStandpoints_dia {S' : Type*} (f : S → S') (s : S) (φ : Formula P S) :
    (dia s φ).mapStandpoints f = dia (f s) (φ.mapStandpoints f) := by rfl

@[simp]
lemma mapStandpoints_id (φ : Formula P S) : φ.mapStandpoints id = φ := by
  induction φ with
  | atom _ | negAtom _ => rfl
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]
  | dia _ _ ih => simp [ih]

lemma mapStandpoints_comp {S₂ S₃ : Type*} (g : S₂ → S₃) (f : S → S₂) (φ : Formula P S) :
    (φ.mapStandpoints f).mapStandpoints g = φ.mapStandpoints (g ∘ f) := by
  induction φ with
  | atom _ | negAtom _ => rfl
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]
  | dia _ _ ih => simp [ih]

/-- Finset of standpoint symbols occurring in a formula. -/
def standpoints [DecidableEq S] : Formula P S → Finset S
  | atom _ | negAtom _ => ∅
  | or φ ψ | and φ ψ => φ.standpoints ∪ ψ.standpoints
  | box s φ | dia s φ => insert s φ.standpoints

lemma standpoints_def [DecidableEq S] (φ : Formula P S) :
    φ.standpoints = match φ with
      | atom _ | negAtom _ => ∅
      | or a b | and a b => a.standpoints ∪ b.standpoints
      | box s a | dia s a => insert s a.standpoints := by
  cases φ <;> rfl

@[simp, grind =] lemma standpoints_atom [DecidableEq S] (p : P) :
    (atom p : Formula P S).standpoints = ∅ := by rfl
@[simp, grind =] lemma standpoints_negAtom [DecidableEq S] (p : P) :
    (negAtom p : Formula P S).standpoints = ∅ := by rfl
@[simp, grind =] lemma standpoints_or [DecidableEq S] (φ ψ : Formula P S) :
    (or φ ψ).standpoints = φ.standpoints ∪ ψ.standpoints := by rfl
@[simp, grind =] lemma standpoints_and [DecidableEq S] (φ ψ : Formula P S) :
    (and φ ψ).standpoints = φ.standpoints ∪ ψ.standpoints := by rfl
@[simp, grind =] lemma standpoints_box [DecidableEq S] (s : S) (φ : Formula P S) :
    (box s φ).standpoints = insert s φ.standpoints := by rfl
@[simp, grind =] lemma standpoints_dia [DecidableEq S] (s : S) (φ : Formula P S) :
    (dia s φ).standpoints = insert s φ.standpoints := by rfl

end Connectives

/-! ### Subformulae and Complexity Measures -/

section Subformulae
variable {P : Type u} {S : Type v}

/-- Inductive subformula relation $\psi \in \mathrm{sufo}(\varphi)$ without requiring decidable
equality on `P` or `S`. -/
inductive IsSubformula : Formula P S → Formula P S → Prop where
  | refl (φ : Formula P S) : IsSubformula φ φ
  | orLeft {ψ φ₁ φ₂ : Formula P S} : IsSubformula ψ φ₁ → IsSubformula ψ (or φ₁ φ₂)
  | orRight {ψ φ₁ φ₂ : Formula P S} : IsSubformula ψ φ₂ → IsSubformula ψ (or φ₁ φ₂)
  | andLeft {ψ φ₁ φ₂ : Formula P S} : IsSubformula ψ φ₁ → IsSubformula ψ (and φ₁ φ₂)
  | andRight {ψ φ₁ φ₂ : Formula P S} : IsSubformula ψ φ₂ → IsSubformula ψ (and φ₁ φ₂)
  | boxSub {ψ φ : Formula P S} (s : S) : IsSubformula ψ φ → IsSubformula ψ (box s φ)
  | diaSub {ψ φ : Formula P S} (s : S) : IsSubformula ψ φ → IsSubformula ψ (dia s φ)

lemma IsSubformula.trans {χ ψ φ : Formula P S}
    (h₁ : IsSubformula χ ψ) (h₂ : IsSubformula ψ φ) : IsSubformula χ φ := by
  induction h₂ with
  | refl => exact h₁
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | boxSub s _ ih => exact .boxSub s ih
  | diaSub s _ ih => exact .diaSub s ih

/-- Finite set $\mathrm{sufo}(\varphi)$ of distinct subformulae of `φ`. -/
def subformulas [DecidableEq P] [DecidableEq S] : Formula P S → Finset (Formula P S)
  | atom p => {atom p}
  | negAtom p => {negAtom p}
  | or φ ψ => insert (or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | and φ ψ => insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | box s φ => insert (box s φ) φ.subformulas
  | dia s φ => insert (dia s φ) φ.subformulas

lemma subformulas_def [DecidableEq P] [DecidableEq S] (φ : Formula P S) :
    φ.subformulas = match φ with
      | atom p => {atom p}
      | negAtom p => {negAtom p}
      | or a b => insert (or a b) (a.subformulas ∪ b.subformulas)
      | and a b => insert (and a b) (a.subformulas ∪ b.subformulas)
      | box s a => insert (box s a) a.subformulas
      | dia s a => insert (dia s a) a.subformulas := by
  cases φ <;> rfl

@[simp, grind =] lemma subformulas_atom [DecidableEq P] [DecidableEq S] (p : P) :
    (atom p : Formula P S).subformulas = {atom p} := by rfl
@[simp, grind =] lemma subformulas_negAtom [DecidableEq P] [DecidableEq S] (p : P) :
    (negAtom p : Formula P S).subformulas = {negAtom p} := by rfl
@[simp, grind =] lemma subformulas_or [DecidableEq P] [DecidableEq S] (φ ψ : Formula P S) :
    (or φ ψ).subformulas = insert (or φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
@[simp, grind =] lemma subformulas_and [DecidableEq P] [DecidableEq S] (φ ψ : Formula P S) :
    (and φ ψ).subformulas = insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
@[simp, grind =] lemma subformulas_box [DecidableEq P] [DecidableEq S]
    (s : S) (φ : Formula P S) :
    (box s φ).subformulas = insert (box s φ) φ.subformulas := by rfl
@[simp, grind =] lemma subformulas_dia [DecidableEq P] [DecidableEq S]
    (s : S) (φ : Formula P S) :
    (dia s φ).subformulas = insert (dia s φ) φ.subformulas := by rfl

@[simp]
lemma self_mem_subformulas [DecidableEq P] [DecidableEq S] (φ : Formula P S) :
    φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- Characterization of `IsSubformula ψ φ` via `ψ ∈ φ.subformulas`. -/
@[simp, grind =]
theorem isSubformula_iff_mem_subformulas [DecidableEq P] [DecidableEq S]
    (ψ φ : Formula P S) : IsSubformula ψ φ ↔ ψ ∈ φ.subformulas := by
  constructor
  · intro h
    induction h with
    | refl => exact self_mem_subformulas _
    | orLeft _ ih => simp [ih]
    | orRight _ ih => simp [ih]
    | andLeft _ ih => simp [ih]
    | andRight _ ih => simp [ih]
    | boxSub _ _ ih => simp [ih]
    | diaSub _ _ ih => simp [ih]
  · induction φ with
    | atom p =>
      intro h; simp only [subformulas_atom, Finset.mem_singleton] at h; subst h; exact .refl _
    | negAtom p =>
      intro h; simp only [subformulas_negAtom, Finset.mem_singleton] at h; subst h; exact .refl _
    | or a b iha ihb =>
      intro h
      simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact .refl _
      · exact .orLeft (iha h)
      · exact .orRight (ihb h)
    | and a b iha ihb =>
      intro h
      simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact .refl _
      · exact .andLeft (iha h)
      · exact .andRight (ihb h)
    | box s a ih =>
      intro h
      simp only [subformulas_box, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact .refl _
      · exact .boxSub s (ih h)
    | dia s a ih =>
      intro h
      simp only [subformulas_dia, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact .refl _
      · exact .diaSub s (ih h)

lemma mem_subformulas_trans [DecidableEq P] [DecidableEq S] {χ ψ φ : Formula P S}
    (h₁ : χ ∈ ψ.subformulas) (h₂ : ψ ∈ φ.subformulas) : χ ∈ φ.subformulas :=
  (isSubformula_iff_mem_subformulas _ _).mp
    (((isSubformula_iff_mem_subformulas _ _).mpr h₁).trans
      ((isSubformula_iff_mem_subformulas _ _).mpr h₂))

lemma mem_standpoints_of_mem_subformulas [DecidableEq P] [DecidableEq S] {ψ φ : Formula P S}
    (hψ : ψ ∈ φ.subformulas) {s : S} (hs : s ∈ ψ.standpoints) : s ∈ φ.standpoints := by
  have haux : ∀ {a b : Formula P S}, IsSubformula a b → s ∈ a.standpoints → s ∈ b.standpoints := by
    intro a b hab hsa
    induction hab with
    | refl => exact hsa
    | orLeft _ ih => simp [ih]
    | orRight _ ih => simp [ih]
    | andLeft _ ih => simp [ih]
    | andRight _ ih => simp [ih]
    | boxSub _ _ ih => simp [ih]
    | diaSub _ _ ih => simp [ih]
  exact haux ((isSubformula_iff_mem_subformulas _ _).mpr hψ) hs

/-- Paper's subformula-count size $|\varphi| := |\mathrm{sufo}(\varphi)|$. -/
def sufoCard [DecidableEq P] [DecidableEq S] (φ : Formula P S) : ℕ := φ.subformulas.card

lemma sufoCard_def [DecidableEq P] [DecidableEq S] (φ : Formula P S) :
    φ.sufoCard = φ.subformulas.card := by rfl

lemma one_le_sufoCard [DecidableEq P] [DecidableEq S] (φ : Formula P S) : 1 ≤ φ.sufoCard :=
  Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨φ, self_mem_subformulas φ⟩)

/-- Structural AST node count (`size` counting repeated subformula occurrences). -/
@[expose] def astSize : Formula P S → ℕ
  | atom _ | negAtom _ => 1
  | or φ ψ | and φ ψ => 1 + φ.astSize + ψ.astSize
  | box _ φ | dia _ φ => 1 + φ.astSize

lemma astSize_def (φ : Formula P S) :
    φ.astSize = match φ with
      | atom _ | negAtom _ => 1
      | or a b | and a b => 1 + a.astSize + b.astSize
      | box _ a | dia _ a => 1 + a.astSize := by
  cases φ <;> rfl

@[simp, grind =] lemma astSize_atom (p : P) : (atom p : Formula P S).astSize = 1 := by rfl
@[simp, grind =] lemma astSize_negAtom (p : P) : (negAtom p : Formula P S).astSize = 1 := by rfl
@[simp, grind =] lemma astSize_or (φ ψ : Formula P S) :
    (or φ ψ).astSize = 1 + φ.astSize + ψ.astSize := by rfl
@[simp, grind =] lemma astSize_and (φ ψ : Formula P S) :
    (and φ ψ).astSize = 1 + φ.astSize + ψ.astSize := by rfl
@[simp, grind =] lemma astSize_box (s : S) (φ : Formula P S) :
    (box s φ).astSize = 1 + φ.astSize := by rfl
@[simp, grind =] lemma astSize_dia (s : S) (φ : Formula P S) :
    (dia s φ).astSize = 1 + φ.astSize := by rfl

lemma one_le_astSize (φ : Formula P S) : 1 ≤ φ.astSize := by
  cases φ <;> simp <;> omega

/-- Number of distinct subformulae never exceeds AST node count. -/
theorem sufoCard_le_astSize [DecidableEq P] [DecidableEq S] (φ : Formula P S) :
    φ.sufoCard ≤ φ.astSize := by
  rw [sufoCard_def]
  induction φ with
  | atom _ | negAtom _ => simp [subformulas_def]
  | or a b iha ihb =>
    change (insert (or a b) (a.subformulas ∪ b.subformulas)).card ≤ 1 + a.astSize + b.astSize
    have h₁ := Finset.card_insert_le (or a b) (a.subformulas ∪ b.subformulas)
    have h₂ := Finset.card_union_le a.subformulas b.subformulas
    omega
  | and a b iha ihb =>
    change (insert (and a b) (a.subformulas ∪ b.subformulas)).card ≤ 1 + a.astSize + b.astSize
    have h₁ := Finset.card_insert_le (and a b) (a.subformulas ∪ b.subformulas)
    have h₂ := Finset.card_union_le a.subformulas b.subformulas
    omega
  | box s a ih =>
    change (insert (box s a) a.subformulas).card ≤ 1 + a.astSize
    have h₁ := Finset.card_insert_le (box s a) a.subformulas
    omega
  | dia s a ih =>
    change (insert (dia s a) a.subformulas).card ≤ 1 + a.astSize
    have h₁ := Finset.card_insert_le (dia s a) a.subformulas
    omega

/-- Mapping standpoints commutes with `subformulas` via `Finset.image`. -/
@[simp, grind =]
theorem subformulas_mapStandpoints [DecidableEq P] [DecidableEq S]
    {S' : Type*} [DecidableEq S'] (f : S → S') (φ : Formula P S) :
    (φ.mapStandpoints f).subformulas = φ.subformulas.image (mapStandpoints f) := by
  induction φ with
  | atom p => simp
  | negAtom p => simp
  | or a b iha ihb =>
    simp [iha, ihb, Finset.image_insert, Finset.image_union]
  | and a b iha ihb =>
    simp [iha, ihb, Finset.image_insert, Finset.image_union]
  | box s a ih =>
    simp [ih, Finset.image_insert]
  | dia s a ih =>
    simp [ih, Finset.image_insert]

/-- Standpoint renaming never increases the number of distinct subformulae. -/
theorem sufoCard_mapStandpoints_le [DecidableEq P] [DecidableEq S]
    {S' : Type*} [DecidableEq S'] (f : S → S') (φ : Formula P S) :
    (φ.mapStandpoints f).sufoCard ≤ φ.sufoCard := by
  rw [sufoCard_def, sufoCard_def, subformulas_mapStandpoints]
  exact Finset.card_image_le

/-- Standpoint renaming preserves structural AST node count. -/
@[simp, grind =]
theorem astSize_mapStandpoints {S' : Type*} (f : S → S') (φ : Formula P S) :
    (φ.mapStandpoints f).astSize = φ.astSize := by
  induction φ with
  | atom _ | negAtom _ => rfl
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]
  | dia _ _ ih => simp [ih]

end Subformulae

end Formula

/-! ### Standpoint Implications -/

/-- A standpoint implication $\bigwedge \Gamma \to \varphi$ pairing a finite set $\Gamma$ of
sharpening statements with a succedent formula $\varphi \in \mathcal{L}_{\mathcal{V}}$. -/
@[ext]
structure StandpointImplication (P : Type u) (S : Type v) where
  /-- Antecedent set of sharpening statements $\Gamma \subseteq \mathcal{L}_{\preceq}$. -/
  antecedent : Finset (Sharpening S)
  /-- Succedent formula $\varphi \in \mathcal{L}_{\mathcal{V}}$. -/
  succedent : Formula P S

namespace StandpointImplication

/-- Renames standpoint symbols throughout both antecedent and succedent. -/
@[expose] def mapStandpoints {P : Type u} {S : Type v} {S' : Type*} [DecidableEq S']
    (f : S → S') (I : StandpointImplication P S) : StandpointImplication P S' :=
  ⟨I.antecedent.image (Sharpening.map f), I.succedent.mapStandpoints f⟩

lemma mapStandpoints_def {P : Type u} {S : Type v} {S' : Type*} [DecidableEq S']
    (f : S → S') (I : StandpointImplication P S) :
    I.mapStandpoints f =
      ⟨I.antecedent.image (Sharpening.map f), I.succedent.mapStandpoints f⟩ := by rfl

@[simp, grind =]
lemma mapStandpoints_antecedent {P : Type u} {S : Type v} {S' : Type*} [DecidableEq S']
    (f : S → S') (I : StandpointImplication P S) :
    (I.mapStandpoints f).antecedent = I.antecedent.image (Sharpening.map f) := by rfl

@[simp, grind =]
lemma mapStandpoints_succedent {P : Type u} {S : Type v} {S' : Type*} [DecidableEq S']
    (f : S → S') (I : StandpointImplication P S) :
    (I.mapStandpoints f).succedent = I.succedent.mapStandpoints f := by rfl

/-- Finite set of standpoints occurring in `I`. -/
def standpoints {P : Type u} {S : Type v} [DecidableEq S]
    (I : StandpointImplication P S) : Finset S :=
  I.antecedent.biUnion (fun γ ↦ {γ.lhs, γ.rhs}) ∪ I.succedent.standpoints

lemma standpoints_def {P : Type u} {S : Type v} [DecidableEq S]
    (I : StandpointImplication P S) :
    I.standpoints =
      I.antecedent.biUnion (fun γ ↦ {γ.lhs, γ.rhs}) ∪ I.succedent.standpoints := by rfl

/-- Paper's sequent size $|\Gamma \vdash \varphi| := |\mathcal{S}| + |\mathrm{sufo}(\varphi)|$. -/
def size {P : Type u} {S : Type v} [Fintype S] [DecidableEq P] [DecidableEq S]
    (I : StandpointImplication P S) : ℕ :=
  Fintype.card S + I.succedent.sufoCard

lemma size_def {P : Type u} {S : Type v} [Fintype S] [DecidableEq P] [DecidableEq S]
    (I : StandpointImplication P S) :
    I.size = Fintype.card S + I.succedent.sufoCard := by rfl

/-- Repaired AST complexity $|\mathcal{S}| + |\varphi|_{\mathrm{AST}}$. -/
def astComplexity {P : Type u} {S : Type v} [Fintype S]
    (I : StandpointImplication P S) : ℕ :=
  Fintype.card S + I.succedent.astSize

lemma astComplexity_def {P : Type u} {S : Type v} [Fintype S]
    (I : StandpointImplication P S) :
    I.astComplexity = Fintype.card S + I.succedent.astSize := by rfl

end StandpointImplication

/-! ### Running Example: Multi-Perspective Colour Ontology (`(F1)`–`(F5)`) -/

/-- Propositional atoms in the running colour integration example. -/
inductive ColourProp : Type where
  | blue : ColourProp
  | green : ColourProp
  | teal : ColourProp
  deriving DecidableEq

/-- Standpoint symbols in the running colour integration example. -/
inductive ColourStandpoint : Type where
  | star : ColourStandpoint
  | C : ColourStandpoint
  | H : ColourStandpoint
  | R : ColourStandpoint
  deriving DecidableEq

/-- Formula `(F1)`:
$\Box_C \neg(\mathrm{Blue} \land \mathrm{Green}) \land
\Box_R (\mathrm{Teal} \to (\mathrm{Blue} \land \mathrm{Green}))$. -/
def colourF1 : Formula ColourProp ColourStandpoint :=
  .and
    (.box .C (.neg (.and (.atom .blue) (.atom .green))))
    (.box .R (.imp (.atom .teal) (.and (.atom .blue) (.atom .green))))

lemma colourF1_def :
    colourF1 =
      .and
        (.box .C (.neg (.and (.atom .blue) (.atom .green))))
        (.box .R (.imp (.atom .teal) (.and (.atom .blue) (.atom .green)))) := by rfl

/-- Sharpening `(F2)`: $H \preceq C$. -/
def colourF2 : Sharpening ColourStandpoint := ⟨.H, .C⟩

lemma colourF2_def : colourF2 = ⟨.H, .C⟩ := by rfl

/-- Formula `(F3)`: $\Box_H (\mathrm{Teal} \to \mathrm{Green})$. -/
def colourF3 : Formula ColourProp ColourStandpoint :=
  .box .H (.imp (.atom .teal) (.atom .green))

lemma colourF3_def :
    colourF3 = .box .H (.imp (.atom .teal) (.atom .green)) := by rfl

/-- Formula `(F4)`: $\Diamond_* \mathrm{Blue}$. -/
def colourF4 : Formula ColourProp ColourStandpoint :=
  .dia .star (.atom .blue)

lemma colourF4_def : colourF4 = .dia .star (.atom .blue) := by rfl

/-- Formula `(F5)`: $\Box_R \mathrm{Teal} \to (\Box_C \mathrm{Green} \land \Box_R \mathrm{Green})$.
-/
def colourF5 : Formula ColourProp ColourStandpoint :=
  .imp (.box .R (.atom .teal)) (.and (.box .C (.atom .green)) (.box .R (.atom .green)))

lemma colourF5_def :
    colourF5 =
      .imp (.box .R (.atom .teal)) (.and (.box .C (.atom .green)) (.box .R (.atom .green))) := by
  rfl

end Papers.arxiv_2205_02749
