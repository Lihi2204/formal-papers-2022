module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Dedup

import Mathlib.Data.Set.Finite.Basic

/-!
# Two-Dimensional Hybrid Product Logic: Syntax, Connectives, Complexity, and Nominals

This module formalizes the syntactic foundations of two-dimensional hybrid product logic (HPL) and
hybrid dependent product logic (HdPL) over arbitrary propositional variable types `P` and nominal
types `N₁`, `N₂`:
- The inductive formula grammar `HplFormula P N₁ N₂` with propositional atoms `prop`, first- and
  second-dimension nominals `nom1` and `nom2`, Boolean negation `neg` and conjunction `and`, modal
  possibility operators `dia1` and `dia2`, and satisfaction operators `at1` and `at2`.
- Derived Boolean and modal abbreviations (`HplFormula.or`, `HplFormula.imp`, `HplFormula.box1`,
  `HplFormula.box2`, `HplFormula.verum`, `HplFormula.falsum`) together with finite list and finset
  conjunctions and disjunctions (`HplFormula.conjList`, `HplFormula.disjList`,
  `HplFormula.conjFinset`, `HplFormula.disjFinset`).
- Structural complexity (`HplFormula.complexity`), strict positivity (`HplFormula.complexity_pos`),
  and the strict complexity decrease inequalities used in the Model Existence induction.
- First- and second-dimension nominal occurrence sets (`HplFormula.noms1`, `HplFormula.noms2`),
  finiteness (`HplFormula.noms1_finite`, `HplFormula.noms2_finite`), fresh nominal selection over
  infinite nominal types (`HplFormula.exists_fresh_nom1`, `HplFormula.exists_fresh_nom2`), and
  nominal containment under finite conjunctions and disjunctions.
- Decidable nominal literal recognizers (`HplFormula.IsNom1Lit`, `HplFormula.IsNom2Lit`) for the
  side conditions `*4` and `*5` of the HPL tableau rules.

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula`: inductive syntax $\mathcal{L}_{\mathbf{HPL}}$ over `P`,
  `N₁`, and `N₂`.
- `Papers.«arxiv-2210.09630».HplFormula.or`, `imp`, `box1`, `box2`, `verum`, `falsum`, `conjList`,
  `disjList`, `conjFinset`, `disjFinset`: derived connectives and finite conjunction/disjunction
  operators.
- `Papers.«arxiv-2210.09630».HplFormula.complexity`, `complexity_pos`: positive structural
  complexity measure.
- `Papers.«arxiv-2210.09630».HplFormula.noms1`, `noms2`, `noms1_finite`, `noms2_finite`,
  `exists_fresh_nom1`, `exists_fresh_nom2`: nominal occurrence sets, finiteness, and fresh nominal
  existence.
- `Papers.«arxiv-2210.09630».HplFormula.IsNom1Lit`, `IsNom2Lit`: decidable nominal literal
  recognizers.

## Source correspondence

- `main.tex` (`\label{secsemantics}`, Definition 2.1): vocabulary
  represented by arbitrary types `P`, `N₁`, `N₂` (disjoint via constructors `HplFormula.prop`,
  `HplFormula.nom1`, `HplFormula.nom2`), with `[Infinite N₁]`, `[Infinite N₂]`, `[Nonempty P]`
  added where infiniteness or nonemptiness is used (`HplFormula.exists_fresh_nom1`,
  `HplFormula.exists_fresh_nom2`, `HplFormula.conjList`, `HplFormula.disjList`).
- `main.tex` (`\label{secsemantics}`, Definition 2.2):
  `HplFormula`, `HplFormula.or`, `HplFormula.imp`, `HplFormula.box1`, `HplFormula.box2`,
  `HplFormula.verum`, `HplFormula.falsum`, `HplFormula.conjList`, `HplFormula.disjList`,
  `HplFormula.conjFinset`, `HplFormula.disjFinset`.
- `main.tex` (`\label{figrules}`, side conditions `*4`, `*5`):
  `HplFormula.IsNom1Lit`, `HplFormula.IsNom2Lit`.

## Formalization notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

/-- Formulas of two-dimensional hybrid product logic $\mathcal{L}_{\mathbf{HPL}}$ over
propositional variables `P`, first-dimension nominals `N₁`, and second-dimension nominals `N₂`. -/
inductive HplFormula (P : Type u) (N₁ : Type v) (N₂ : Type w) : Type (max u v w)
  /-- Atomic propositional variable $p \in \mathbf{Prop}$. -/
  | prop (p : P) : HplFormula P N₁ N₂
  /-- First-dimension nominal $i \in \mathbf{Nom}_1$. -/
  | nom1 (i : N₁) : HplFormula P N₁ N₂
  /-- Second-dimension nominal $a \in \mathbf{Nom}_2$. -/
  | nom2 (a : N₂) : HplFormula P N₁ N₂
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂
  /-- Classical conjunction $\varphi \land \psi$. -/
  | and (φ ψ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂
  /-- First-dimension possibility $\diamondsuit_1 \varphi$. -/
  | dia1 (φ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂
  /-- Second-dimension possibility $\diamondsuit_2 \varphi$. -/
  | dia2 (φ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂
  /-- First-dimension satisfaction operator $@_i \varphi$ for $i \in \mathbf{Nom}_1$. -/
  | at1 (i : N₁) (φ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂
  /-- Second-dimension satisfaction operator $@_a \varphi$ for $a \in \mathbf{Nom}_2$. -/
  | at2 (a : N₂) (φ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂
  deriving DecidableEq

namespace HplFormula

section NonemptyAndNontrivial

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Every `HplFormula` type over a nonempty propositional vocabulary `P` is nonempty. -/
instance instNonempty [Nonempty P] : Nonempty (HplFormula P N₁ N₂) :=
  ⟨.prop (Classical.arbitrary P)⟩

/-- Default formula `HplFormula.prop default` when `P` is `Inhabited`. -/
instance instInhabited [Inhabited P] : Inhabited (HplFormula P N₁ N₂) :=
  ⟨.prop default⟩

/-- Any nonempty first-dimension nominal type `N₁` makes `HplFormula P N₁ N₂` nonempty. -/
theorem nonempty_of_nonempty_nom1 [Nonempty N₁] : Nonempty (HplFormula P N₁ N₂) :=
  ⟨.nom1 (Classical.arbitrary N₁)⟩

/-- Any nonempty second-dimension nominal type `N₂` makes `HplFormula P N₁ N₂` nonempty. -/
theorem nonempty_of_nonempty_nom2 [Nonempty N₂] : Nonempty (HplFormula P N₁ N₂) :=
  ⟨.nom2 (Classical.arbitrary N₂)⟩

/-- Any nonempty propositional vocabulary `P` makes `HplFormula P N₁ N₂` nontrivial. -/
theorem nontrivial_of_nonempty_prop [Nonempty P] : Nontrivial (HplFormula P N₁ N₂) :=
  let p := Classical.arbitrary P
  ⟨⟨.prop p, .neg (.prop p), by rintro ⟨⟩⟩⟩

/-- Any nonempty first-dimension nominal type `N₁` makes `HplFormula P N₁ N₂` nontrivial. -/
theorem nontrivial_of_nonempty_nom1 [Nonempty N₁] : Nontrivial (HplFormula P N₁ N₂) :=
  let i := Classical.arbitrary N₁
  ⟨⟨.nom1 i, .neg (.nom1 i), by rintro ⟨⟩⟩⟩

/-- Any nonempty second-dimension nominal type `N₂` makes `HplFormula P N₁ N₂` nontrivial. -/
theorem nontrivial_of_nonempty_nom2 [Nonempty N₂] : Nontrivial (HplFormula P N₁ N₂) :=
  let a := Classical.arbitrary N₂
  ⟨⟨.nom2 a, .neg (.nom2 a), by rintro ⟨⟩⟩⟩

end NonemptyAndNontrivial

section DerivedConnectives

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Derived classical disjunction $\varphi \lor \psi \coloneqq \neg(\neg\varphi \land \neg\psi)$. -/
def or (φ ψ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂ :=
  neg (and (neg φ) (neg ψ))

/-- Definitional expansion of `HplFormula.or`. -/
lemma or_def (φ ψ : HplFormula P N₁ N₂) : or φ ψ = neg (and (neg φ) (neg ψ)) := rfl

/-- Injectivity of `HplFormula.or` in both arguments. -/
@[simp, grind =]
theorem or_inj {φ₁ ψ₁ φ₂ ψ₂ : HplFormula P N₁ N₂} :
    or φ₁ ψ₁ = or φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp [or_def]

/-- Derived classical implication $\varphi \to \psi \coloneqq \neg(\varphi \land \neg\psi)$. -/
def imp (φ ψ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂ :=
  neg (and φ (neg ψ))

/-- Definitional expansion of `HplFormula.imp`. -/
lemma imp_def (φ ψ : HplFormula P N₁ N₂) : imp φ ψ = neg (and φ (neg ψ)) := rfl

/-- Injectivity of `HplFormula.imp` in both arguments. -/
@[simp, grind =]
theorem imp_inj {φ₁ ψ₁ φ₂ ψ₂ : HplFormula P N₁ N₂} :
    imp φ₁ ψ₁ = imp φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp [imp_def]

/-- First-dimension necessity $\square_1 \varphi \coloneqq \neg\diamondsuit_1\neg\varphi$. -/
def box1 (φ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂ :=
  neg (dia1 (neg φ))

/-- Definitional expansion of `HplFormula.box1`. -/
lemma box1_def (φ : HplFormula P N₁ N₂) : box1 φ = neg (dia1 (neg φ)) := rfl

/-- Injectivity of `HplFormula.box1`. -/
@[simp, grind =]
theorem box1_inj {φ ψ : HplFormula P N₁ N₂} : box1 φ = box1 ψ ↔ φ = ψ := by
  simp [box1_def]

/-- Second-dimension necessity $\square_2 \varphi \coloneqq \neg\diamondsuit_2\neg\varphi$. -/
def box2 (φ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂ :=
  neg (dia2 (neg φ))

/-- Definitional expansion of `HplFormula.box2`. -/
lemma box2_def (φ : HplFormula P N₁ N₂) : box2 φ = neg (dia2 (neg φ)) := rfl

/-- Injectivity of `HplFormula.box2`. -/
@[simp, grind =]
theorem box2_inj {φ ψ : HplFormula P N₁ N₂} : box2 φ = box2 ψ ↔ φ = ψ := by
  simp [box2_def]

/-- Derived tautology $p \lor \neg p$ witnessing $\top$ from a propositional atom `p : P`. -/
def verum (p : P) : HplFormula P N₁ N₂ :=
  or (prop p) (neg (prop p))

/-- Definitional expansion of `HplFormula.verum`. -/
lemma verum_def (p : P) : (verum p : HplFormula P N₁ N₂) = or (prop p) (neg (prop p)) := rfl

/-- Derived contradiction $p \land \neg p$ witnessing $\bot$ from a propositional atom `p : P`. -/
def falsum (p : P) : HplFormula P N₁ N₂ :=
  and (prop p) (neg (prop p))

/-- Definitional expansion of `HplFormula.falsum`. -/
lemma falsum_def (p : P) : (falsum p : HplFormula P N₁ N₂) = and (prop p) (neg (prop p)) := rfl

/-- Finite conjunction $\bigwedge l$ of a list of formulas, returning `verum` on `[]` and
preserving the single formula on `[φ]`. -/
noncomputable def conjList [Nonempty P] : List (HplFormula P N₁ N₂) → HplFormula P N₁ N₂
  | [] => verum (Classical.arbitrary P)
  | [φ] => φ
  | φ :: ψ :: tl => and φ (conjList (ψ :: tl))

/-- Definitional expansion of `HplFormula.conjList`. -/
lemma conjList_def [Nonempty P] (l : List (HplFormula P N₁ N₂)) :
    conjList l = match l with
      | [] => verum (Classical.arbitrary P)
      | [φ] => φ
      | φ :: ψ :: tl => and φ (conjList (ψ :: tl)) := by
  cases l with
  | nil => rfl
  | cons _ tl => cases tl <;> rfl

/-- Empty list conjunction `HplFormula.conjList []` evaluates to `verum`. -/
@[simp, grind =]
theorem conjList_nil [Nonempty P] :
    conjList ([] : List (HplFormula P N₁ N₂)) = verum (Classical.arbitrary P) := rfl

/-- Singleton list conjunction `HplFormula.conjList [φ]` evaluates to `φ`. -/
@[simp, grind =]
theorem conjList_singleton [Nonempty P] (φ : HplFormula P N₁ N₂) :
    conjList [φ] = φ := rfl

/-- Cons clause for `HplFormula.conjList` on lists of length at least `2`. -/
@[simp, grind =]
theorem conjList_cons_cons [Nonempty P] (φ ψ : HplFormula P N₁ N₂)
    (tl : List (HplFormula P N₁ N₂)) :
    conjList (φ :: ψ :: tl) = and φ (conjList (ψ :: tl)) := rfl

/-- Cons clause for `HplFormula.conjList` with nonempty tail `l`. -/
theorem conjList_cons_of_ne_nil [Nonempty P] (φ : HplFormula P N₁ N₂)
    {l : List (HplFormula P N₁ N₂)} (hl : l ≠ []) :
    conjList (φ :: l) = and φ (conjList l) := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons _ _ => rfl

/-- Finite disjunction $\bigvee l$ of a list of formulas, returning `falsum` on `[]` and
preserving the single formula on `[φ]`. -/
noncomputable def disjList [Nonempty P] : List (HplFormula P N₁ N₂) → HplFormula P N₁ N₂
  | [] => falsum (Classical.arbitrary P)
  | [φ] => φ
  | φ :: ψ :: tl => or φ (disjList (ψ :: tl))

/-- Definitional expansion of `HplFormula.disjList`. -/
lemma disjList_def [Nonempty P] (l : List (HplFormula P N₁ N₂)) :
    disjList l = match l with
      | [] => falsum (Classical.arbitrary P)
      | [φ] => φ
      | φ :: ψ :: tl => or φ (disjList (ψ :: tl)) := by
  cases l with
  | nil => rfl
  | cons _ tl => cases tl <;> rfl

/-- Empty list disjunction `HplFormula.disjList []` evaluates to `falsum`. -/
@[simp, grind =]
theorem disjList_nil [Nonempty P] :
    disjList ([] : List (HplFormula P N₁ N₂)) = falsum (Classical.arbitrary P) := rfl

/-- Singleton list disjunction `HplFormula.disjList [φ]` evaluates to `φ`. -/
@[simp, grind =]
theorem disjList_singleton [Nonempty P] (φ : HplFormula P N₁ N₂) :
    disjList [φ] = φ := rfl

/-- Cons clause for `HplFormula.disjList` on lists of length at least `2`. -/
@[simp, grind =]
theorem disjList_cons_cons [Nonempty P] (φ ψ : HplFormula P N₁ N₂)
    (tl : List (HplFormula P N₁ N₂)) :
    disjList (φ :: ψ :: tl) = or φ (disjList (ψ :: tl)) := rfl

/-- Cons clause for `HplFormula.disjList` with nonempty tail `l`. -/
theorem disjList_cons_of_ne_nil [Nonempty P] (φ : HplFormula P N₁ N₂)
    {l : List (HplFormula P N₁ N₂)} (hl : l ≠ []) :
    disjList (φ :: l) = or φ (disjList l) := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons _ _ => rfl

/-- Finite conjunction $\bigwedge \Gamma$ of a finite set of formulas `Γ`. -/
noncomputable def conjFinset [Nonempty P] (Γ : Finset (HplFormula P N₁ N₂)) :
    HplFormula P N₁ N₂ :=
  conjList Γ.toList

/-- Definitional expansion of `HplFormula.conjFinset`. -/
lemma conjFinset_def [Nonempty P] (Γ : Finset (HplFormula P N₁ N₂)) :
    conjFinset Γ = conjList Γ.toList := rfl

/-- When `Γ` contains no formulas, `HplFormula.conjFinset Γ` evaluates to `verum`. -/
theorem conjFinset_eq_verum [Nonempty P] {Γ : Finset (HplFormula P N₁ N₂)}
    (hΓ : ∀ φ, φ ∉ Γ) : conjFinset Γ = verum (Classical.arbitrary P) := by
  have hnil : Γ.toList = [] := by
    cases h : Γ.toList with
    | nil => rfl
    | cons φ tl =>
      exfalso
      exact hΓ φ (Finset.mem_toList.mp (h ▸ List.mem_cons_self))
  simp [conjFinset_def, hnil]

/-- Finite disjunction $\bigvee \Delta$ of a finite set of formulas `Δ`. -/
noncomputable def disjFinset [Nonempty P] (Δ : Finset (HplFormula P N₁ N₂)) :
    HplFormula P N₁ N₂ :=
  disjList Δ.toList

/-- Definitional expansion of `HplFormula.disjFinset`. -/
lemma disjFinset_def [Nonempty P] (Δ : Finset (HplFormula P N₁ N₂)) :
    disjFinset Δ = disjList Δ.toList := rfl

/-- When `Δ` contains no formulas, `HplFormula.disjFinset Δ` evaluates to `falsum`. -/
theorem disjFinset_eq_falsum [Nonempty P] {Δ : Finset (HplFormula P N₁ N₂)}
    (hΔ : ∀ φ, φ ∉ Δ) : disjFinset Δ = falsum (Classical.arbitrary P) := by
  have hnil : Δ.toList = [] := by
    cases h : Δ.toList with
    | nil => rfl
    | cons φ tl =>
      exfalso
      exact hΔ φ (Finset.mem_toList.mp (h ▸ List.mem_cons_self))
  simp [disjFinset_def, hnil]

end DerivedConnectives

section Complexity

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Structural complexity (number of formula constructors) of `φ : HplFormula P N₁ N₂`, assigning
`1` to atomic formulas and `1` plus the sum of subformula complexities to compound formulas. -/
def complexity : HplFormula P N₁ N₂ → ℕ
  | prop _ | nom1 _ | nom2 _ => 1
  | neg φ | dia1 φ | dia2 φ | at1 _ φ | at2 _ φ => φ.complexity + 1
  | and φ ψ => φ.complexity + ψ.complexity + 1

/-- Definitional expansion of `HplFormula.complexity`. -/
lemma complexity_def (φ : HplFormula P N₁ N₂) :
    φ.complexity = match φ with
      | prop _ | nom1 _ | nom2 _ => 1
      | neg ψ | dia1 ψ | dia2 ψ | at1 _ ψ | at2 _ ψ => ψ.complexity + 1
      | and ψ χ => ψ.complexity + χ.complexity + 1 := by
  cases φ <;> rfl

/-- Complexity of a propositional atom is `1`. -/
@[simp, grind =]
theorem complexity_prop (p : P) : (prop p : HplFormula P N₁ N₂).complexity = 1 := rfl

/-- Complexity of a first-dimension nominal is `1`. -/
@[simp, grind =]
theorem complexity_nom1 (i : N₁) : (nom1 i : HplFormula P N₁ N₂).complexity = 1 := rfl

/-- Complexity of a second-dimension nominal is `1`. -/
@[simp, grind =]
theorem complexity_nom2 (a : N₂) : (nom2 a : HplFormula P N₁ N₂).complexity = 1 := rfl

/-- Complexity of `neg φ` is `φ.complexity + 1`. -/
@[simp, grind =]
theorem complexity_neg (φ : HplFormula P N₁ N₂) : (neg φ).complexity = φ.complexity + 1 := rfl

/-- Complexity of `and φ ψ` is `φ.complexity + ψ.complexity + 1`. -/
@[simp, grind =]
theorem complexity_and (φ ψ : HplFormula P N₁ N₂) :
    (and φ ψ).complexity = φ.complexity + ψ.complexity + 1 := rfl

/-- Complexity of `dia1 φ` is `φ.complexity + 1`. -/
@[simp, grind =]
theorem complexity_dia1 (φ : HplFormula P N₁ N₂) : (dia1 φ).complexity = φ.complexity + 1 := rfl

/-- Complexity of `dia2 φ` is `φ.complexity + 1`. -/
@[simp, grind =]
theorem complexity_dia2 (φ : HplFormula P N₁ N₂) : (dia2 φ).complexity = φ.complexity + 1 := rfl

/-- Complexity of `at1 i φ` is `φ.complexity + 1`. -/
@[simp, grind =]
theorem complexity_at1 (i : N₁) (φ : HplFormula P N₁ N₂) :
    (at1 i φ).complexity = φ.complexity + 1 := rfl

/-- Complexity of `at2 a φ` is `φ.complexity + 1`. -/
@[simp, grind =]
theorem complexity_at2 (a : N₂) (φ : HplFormula P N₁ N₂) :
    (at2 a φ).complexity = φ.complexity + 1 := rfl

/-- Complexity of derived disjunction `or φ ψ` is `φ.complexity + ψ.complexity + 4`. -/
@[simp, grind =]
theorem complexity_or (φ ψ : HplFormula P N₁ N₂) :
    (or φ ψ).complexity = φ.complexity + ψ.complexity + 4 := by
  simp only [or_def, complexity_neg, complexity_and]; omega

/-- Complexity of derived implication `imp φ ψ` is `φ.complexity + ψ.complexity + 3`. -/
@[simp, grind =]
theorem complexity_imp (φ ψ : HplFormula P N₁ N₂) :
    (imp φ ψ).complexity = φ.complexity + ψ.complexity + 3 := by
  simp only [imp_def, complexity_neg, complexity_and]; omega

/-- Complexity of derived necessity `box1 φ` is `φ.complexity + 3`. -/
@[simp, grind =]
theorem complexity_box1 (φ : HplFormula P N₁ N₂) :
    (box1 φ).complexity = φ.complexity + 3 := by
  simp only [box1_def, complexity_neg, complexity_dia1]

/-- Complexity of derived necessity `box2 φ` is `φ.complexity + 3`. -/
@[simp, grind =]
theorem complexity_box2 (φ : HplFormula P N₁ N₂) :
    (box2 φ).complexity = φ.complexity + 3 := by
  simp only [box2_def, complexity_neg, complexity_dia2]

/-- Complexity of `verum p` is `7`. -/
@[simp, grind =]
theorem complexity_verum (p : P) : (verum p : HplFormula P N₁ N₂).complexity = 7 := by
  simp [verum_def]

/-- Complexity of `falsum p` is `4`. -/
@[simp, grind =]
theorem complexity_falsum (p : P) : (falsum p : HplFormula P N₁ N₂).complexity = 4 := by
  simp [falsum_def]

/-- Structural complexity is strictly positive on every formula. -/
theorem complexity_pos (φ : HplFormula P N₁ N₂) : 0 < φ.complexity := by
  induction φ <;> simp

/-- Strict complexity decrease for double negation elimination in Model Existence. -/
theorem complexity_lt_neg_neg (ψ : HplFormula P N₁ N₂) :
    ψ.complexity < (neg (neg ψ)).complexity := by
  simp; omega

/-- Strict complexity decrease for the left branch of negated conjunction in Model Existence. -/
theorem complexity_neg_lt_neg_and_left (φ ψ : HplFormula P N₁ N₂) :
    (neg φ).complexity < (neg (and φ ψ)).complexity := by
  have hψ := ψ.complexity_pos
  simp
  omega

/-- Strict complexity decrease for the right branch of negated conjunction in Model Existence. -/
theorem complexity_neg_lt_neg_and_right (φ ψ : HplFormula P N₁ N₂) :
    (neg ψ).complexity < (neg (and φ ψ)).complexity := by
  have hφ := φ.complexity_pos
  simp
  omega

/-- Strict complexity decrease for negated first-dimension possibility in Model Existence. -/
theorem complexity_neg_lt_neg_dia1 (φ : HplFormula P N₁ N₂) :
    (neg φ).complexity < (neg (dia1 φ)).complexity := by
  simp

/-- Strict complexity decrease for negated second-dimension possibility in Model Existence. -/
theorem complexity_neg_lt_neg_dia2 (φ : HplFormula P N₁ N₂) :
    (neg φ).complexity < (neg (dia2 φ)).complexity := by
  simp

/-- Strict complexity decrease for negated first-dimension satisfaction operator. -/
theorem complexity_neg_lt_neg_at1 (i : N₁) (φ : HplFormula P N₁ N₂) :
    (neg φ).complexity < (neg (at1 i φ)).complexity := by
  simp

/-- Strict complexity decrease for negated second-dimension satisfaction operator. -/
theorem complexity_neg_lt_neg_at2 (a : N₂) (φ : HplFormula P N₁ N₂) :
    (neg φ).complexity < (neg (at2 a φ)).complexity := by
  simp

/-- Strict complexity decrease for the left conjunct of `and φ ψ`. -/
theorem complexity_lt_and_left (φ ψ : HplFormula P N₁ N₂) :
    φ.complexity < (and φ ψ).complexity := by
  have hψ := ψ.complexity_pos
  simp
  omega

/-- Strict complexity decrease for the right conjunct of `and φ ψ`. -/
theorem complexity_lt_and_right (φ ψ : HplFormula P N₁ N₂) :
    ψ.complexity < (and φ ψ).complexity := by
  have hφ := φ.complexity_pos
  simp
  omega

/-- Strict complexity decrease for `dia1 φ`. -/
theorem complexity_lt_dia1 (φ : HplFormula P N₁ N₂) : φ.complexity < (dia1 φ).complexity := by
  simp

/-- Strict complexity decrease for `dia2 φ`. -/
theorem complexity_lt_dia2 (φ : HplFormula P N₁ N₂) : φ.complexity < (dia2 φ).complexity := by
  simp

/-- Strict complexity decrease for `at1 i φ`. -/
theorem complexity_lt_at1 (i : N₁) (φ : HplFormula P N₁ N₂) :
    φ.complexity < (at1 i φ).complexity := by
  simp

/-- Strict complexity decrease for `at2 a φ`. -/
theorem complexity_lt_at2 (a : N₂) (φ : HplFormula P N₁ N₂) :
    φ.complexity < (at2 a φ).complexity := by
  simp

end Complexity

section NominalOccurrences

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Set of first-dimension nominals $i \in \mathbf{Nom}_1$ occurring in `φ`, counting both
atomic nominals `nom1 i` and satisfaction prefixes `at1 i _`. -/
def noms1 : HplFormula P N₁ N₂ → Set N₁
  | prop _ | nom2 _ => ∅
  | nom1 i => {i}
  | neg φ | dia1 φ | dia2 φ | at2 _ φ => φ.noms1
  | and φ ψ => φ.noms1 ∪ ψ.noms1
  | at1 i φ => insert i φ.noms1

/-- Definitional expansion of `HplFormula.noms1`. -/
lemma noms1_def (φ : HplFormula P N₁ N₂) :
    φ.noms1 = match φ with
      | prop _ | nom2 _ => ∅
      | nom1 i => {i}
      | neg ψ | dia1 ψ | dia2 ψ | at2 _ ψ => ψ.noms1
      | and ψ χ => ψ.noms1 ∪ χ.noms1
      | at1 i ψ => insert i ψ.noms1 := by
  cases φ <;> rfl

/-- A propositional atom contains no first-dimension nominals. -/
@[simp, grind =]
theorem noms1_prop (p : P) : (prop p : HplFormula P N₁ N₂).noms1 = ∅ := rfl

/-- The first-dimension nominals of `nom1 i` are `{i}`. -/
@[simp, grind =]
theorem noms1_nom1 (i : N₁) : (nom1 i : HplFormula P N₁ N₂).noms1 = {i} := rfl

/-- A second-dimension nominal contains no first-dimension nominals. -/
@[simp, grind =]
theorem noms1_nom2 (a : N₂) : (nom2 a : HplFormula P N₁ N₂).noms1 = ∅ := rfl

/-- Negation preserves first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_neg (φ : HplFormula P N₁ N₂) : (neg φ).noms1 = φ.noms1 := rfl

/-- Conjunction takes the union of first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_and (φ ψ : HplFormula P N₁ N₂) : (and φ ψ).noms1 = φ.noms1 ∪ ψ.noms1 := rfl

/-- First-dimension possibility preserves first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_dia1 (φ : HplFormula P N₁ N₂) : (dia1 φ).noms1 = φ.noms1 := rfl

/-- Second-dimension possibility preserves first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_dia2 (φ : HplFormula P N₁ N₂) : (dia2 φ).noms1 = φ.noms1 := rfl

/-- First-dimension satisfaction inserts its prefix nominal into `noms1`. -/
@[simp, grind =]
theorem noms1_at1 (i : N₁) (φ : HplFormula P N₁ N₂) :
    (at1 i φ).noms1 = insert i φ.noms1 := rfl

/-- Second-dimension satisfaction preserves first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_at2 (a : N₂) (φ : HplFormula P N₁ N₂) : (at2 a φ).noms1 = φ.noms1 := rfl

/-- Disjunction takes the union of first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_or (φ ψ : HplFormula P N₁ N₂) : (or φ ψ).noms1 = φ.noms1 ∪ ψ.noms1 := rfl

/-- Implication takes the union of first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_imp (φ ψ : HplFormula P N₁ N₂) : (imp φ ψ).noms1 = φ.noms1 ∪ ψ.noms1 := rfl

/-- First-dimension necessity preserves first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_box1 (φ : HplFormula P N₁ N₂) : (box1 φ).noms1 = φ.noms1 := rfl

/-- Second-dimension necessity preserves first-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms1_box2 (φ : HplFormula P N₁ N₂) : (box2 φ).noms1 = φ.noms1 := rfl

/-- Derived `verum p` contains no first-dimension nominals. -/
@[simp, grind =]
theorem noms1_verum (p : P) : (verum p : HplFormula P N₁ N₂).noms1 = ∅ := by simp [verum_def]

/-- Derived `falsum p` contains no first-dimension nominals. -/
@[simp, grind =]
theorem noms1_falsum (p : P) : (falsum p : HplFormula P N₁ N₂).noms1 = ∅ := by simp [falsum_def]

/-- Set of second-dimension nominals $a \in \mathbf{Nom}_2$ occurring in `φ`, counting both
atomic nominals `nom2 a` and satisfaction prefixes `at2 a _`. -/
def noms2 : HplFormula P N₁ N₂ → Set N₂
  | prop _ | nom1 _ => ∅
  | nom2 a => {a}
  | neg φ | dia1 φ | dia2 φ | at1 _ φ => φ.noms2
  | and φ ψ => φ.noms2 ∪ ψ.noms2
  | at2 a φ => insert a φ.noms2

/-- Definitional expansion of `HplFormula.noms2`. -/
lemma noms2_def (φ : HplFormula P N₁ N₂) :
    φ.noms2 = match φ with
      | prop _ | nom1 _ => ∅
      | nom2 a => {a}
      | neg ψ | dia1 ψ | dia2 ψ | at1 _ ψ => ψ.noms2
      | and ψ χ => ψ.noms2 ∪ χ.noms2
      | at2 a ψ => insert a ψ.noms2 := by
  cases φ <;> rfl

/-- A propositional atom contains no second-dimension nominals. -/
@[simp, grind =]
theorem noms2_prop (p : P) : (prop p : HplFormula P N₁ N₂).noms2 = ∅ := rfl

/-- A first-dimension nominal contains no second-dimension nominals. -/
@[simp, grind =]
theorem noms2_nom1 (i : N₁) : (nom1 i : HplFormula P N₁ N₂).noms2 = ∅ := rfl

/-- The second-dimension nominals of `nom2 a` are `{a}`. -/
@[simp, grind =]
theorem noms2_nom2 (a : N₂) : (nom2 a : HplFormula P N₁ N₂).noms2 = {a} := rfl

/-- Negation preserves second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_neg (φ : HplFormula P N₁ N₂) : (neg φ).noms2 = φ.noms2 := rfl

/-- Conjunction takes the union of second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_and (φ ψ : HplFormula P N₁ N₂) : (and φ ψ).noms2 = φ.noms2 ∪ ψ.noms2 := rfl

/-- First-dimension possibility preserves second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_dia1 (φ : HplFormula P N₁ N₂) : (dia1 φ).noms2 = φ.noms2 := rfl

/-- Second-dimension possibility preserves second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_dia2 (φ : HplFormula P N₁ N₂) : (dia2 φ).noms2 = φ.noms2 := rfl

/-- First-dimension satisfaction preserves second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_at1 (i : N₁) (φ : HplFormula P N₁ N₂) : (at1 i φ).noms2 = φ.noms2 := rfl

/-- Second-dimension satisfaction inserts its prefix nominal into `noms2`. -/
@[simp, grind =]
theorem noms2_at2 (a : N₂) (φ : HplFormula P N₁ N₂) :
    (at2 a φ).noms2 = insert a φ.noms2 := rfl

/-- Disjunction takes the union of second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_or (φ ψ : HplFormula P N₁ N₂) : (or φ ψ).noms2 = φ.noms2 ∪ ψ.noms2 := rfl

/-- Implication takes the union of second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_imp (φ ψ : HplFormula P N₁ N₂) : (imp φ ψ).noms2 = φ.noms2 ∪ ψ.noms2 := rfl

/-- First-dimension necessity preserves second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_box1 (φ : HplFormula P N₁ N₂) : (box1 φ).noms2 = φ.noms2 := rfl

/-- Second-dimension necessity preserves second-dimension nominal occurrences. -/
@[simp, grind =]
theorem noms2_box2 (φ : HplFormula P N₁ N₂) : (box2 φ).noms2 = φ.noms2 := rfl

/-- Derived `verum p` contains no second-dimension nominals. -/
@[simp, grind =]
theorem noms2_verum (p : P) : (verum p : HplFormula P N₁ N₂).noms2 = ∅ := by simp [verum_def]

/-- Derived `falsum p` contains no second-dimension nominals. -/
@[simp, grind =]
theorem noms2_falsum (p : P) : (falsum p : HplFormula P N₁ N₂).noms2 = ∅ := by simp [falsum_def]

/-- Every formula contains only finitely many first-dimension nominals. -/
theorem noms1_finite (φ : HplFormula P N₁ N₂) : φ.noms1.Finite := by
  induction φ with
  | prop _ | nom2 _ => exact Set.finite_empty
  | nom1 i => exact Set.finite_singleton i
  | neg _ ih | dia1 _ ih | dia2 _ ih | at2 _ _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | at1 i _ ih => exact ih.insert i

/-- Every formula contains only finitely many second-dimension nominals. -/
theorem noms2_finite (φ : HplFormula P N₁ N₂) : φ.noms2.Finite := by
  induction φ with
  | prop _ | nom1 _ => exact Set.finite_empty
  | nom2 a => exact Set.finite_singleton a
  | neg _ ih | dia1 _ ih | dia2 _ ih | at1 _ _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | at2 a _ ih => exact ih.insert a

/-- Existence of a fresh first-dimension nominal outside any finite set `s : Set N₁`. -/
theorem exists_fresh_nom1 [Infinite N₁] (s : Set N₁) (hs : s.Finite) : ∃ i, i ∉ s :=
  hs.exists_notMem

/-- Existence of a fresh second-dimension nominal outside any finite set `s : Set N₂`. -/
theorem exists_fresh_nom2 [Infinite N₂] (s : Set N₂) (hs : s.Finite) : ∃ a, a ∉ s :=
  hs.exists_notMem

/-- Existence of a fresh first-dimension nominal not occurring in a formula `φ`. -/
theorem exists_fresh_nom1_formula [Infinite N₁] (φ : HplFormula P N₁ N₂) :
    ∃ i : N₁, i ∉ φ.noms1 :=
  exists_fresh_nom1 φ.noms1 φ.noms1_finite

/-- Existence of a fresh second-dimension nominal not occurring in a formula `φ`. -/
theorem exists_fresh_nom2_formula [Infinite N₂] (φ : HplFormula P N₁ N₂) :
    ∃ a : N₂, a ∉ φ.noms2 :=
  exists_fresh_nom2 φ.noms2 φ.noms2_finite

private lemma finite_list_noms1 (l : List (HplFormula P N₁ N₂)) :
    ∃ s : Set N₁, s.Finite ∧ ∀ γ ∈ l, γ.noms1 ⊆ s := by
  induction l with
  | nil => exact ⟨∅, Set.finite_empty, fun _ h ↦ by cases h⟩
  | cons φ tl ih =>
    rcases ih with ⟨s, hs, hmem⟩
    refine ⟨φ.noms1 ∪ s, φ.noms1_finite.union hs, fun γ hγ ↦ ?_⟩
    rcases List.mem_cons.mp hγ with rfl | htl
    · exact Set.subset_union_left
    · exact (hmem γ htl).trans Set.subset_union_right

private lemma finite_list_noms2 (l : List (HplFormula P N₁ N₂)) :
    ∃ s : Set N₂, s.Finite ∧ ∀ γ ∈ l, γ.noms2 ⊆ s := by
  induction l with
  | nil => exact ⟨∅, Set.finite_empty, fun _ h ↦ by cases h⟩
  | cons φ tl ih =>
    rcases ih with ⟨s, hs, hmem⟩
    refine ⟨φ.noms2 ∪ s, φ.noms2_finite.union hs, fun γ hγ ↦ ?_⟩
    rcases List.mem_cons.mp hγ with rfl | htl
    · exact Set.subset_union_left
    · exact (hmem γ htl).trans Set.subset_union_right

/-- Existence of a fresh first-dimension nominal occurring in no formula of a finite set `Γ`. -/
theorem exists_fresh_nom1_finset [Infinite N₁] (Γ : Finset (HplFormula P N₁ N₂)) :
    ∃ i : N₁, ∀ γ ∈ Γ, i ∉ γ.noms1 := by
  obtain ⟨s, hs, hmem⟩ := finite_list_noms1 Γ.toList
  obtain ⟨i, hi⟩ := exists_fresh_nom1 s hs
  exact ⟨i, fun γ hγ hmemγ ↦ hi (hmem γ (Finset.mem_toList.mpr hγ) hmemγ)⟩

/-- Existence of a fresh second-dimension nominal occurring in no formula of a finite set `Γ`. -/
theorem exists_fresh_nom2_finset [Infinite N₂] (Γ : Finset (HplFormula P N₁ N₂)) :
    ∃ a : N₂, ∀ γ ∈ Γ, a ∉ γ.noms2 := by
  obtain ⟨s, hs, hmem⟩ := finite_list_noms2 Γ.toList
  obtain ⟨a, ha⟩ := exists_fresh_nom2 s hs
  exact ⟨a, fun γ hγ hmemγ ↦ ha (hmem γ (Finset.mem_toList.mpr hγ) hmemγ)⟩

/-- Every first-dimension nominal occurring in `conjList l` occurs in some member of `l`. -/
theorem noms1_conjList_subset [Nonempty P] {l : List (HplFormula P N₁ N₂)} {s : Set N₁}
    (hs : ∀ γ ∈ l, γ.noms1 ⊆ s) : (conjList l).noms1 ⊆ s := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simpa using hs φ List.mem_cons_self
    | cons ψ tl' =>
      rw [conjList_cons_cons, noms1_and]
      exact Set.union_subset (hs φ List.mem_cons_self)
        (ih fun γ hγ ↦ hs γ (List.mem_cons_of_mem φ hγ))

/-- Every first-dimension nominal occurring in `disjList l` occurs in some member of `l`. -/
theorem noms1_disjList_subset [Nonempty P] {l : List (HplFormula P N₁ N₂)} {s : Set N₁}
    (hs : ∀ γ ∈ l, γ.noms1 ⊆ s) : (disjList l).noms1 ⊆ s := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simpa using hs φ List.mem_cons_self
    | cons ψ tl' =>
      rw [disjList_cons_cons, noms1_or]
      exact Set.union_subset (hs φ List.mem_cons_self)
        (ih fun γ hγ ↦ hs γ (List.mem_cons_of_mem φ hγ))

/-- Every first-dimension nominal occurring in `conjFinset Γ` occurs in some member of `Γ`. -/
theorem noms1_conjFinset_subset [Nonempty P] {Γ : Finset (HplFormula P N₁ N₂)} {s : Set N₁}
    (hs : ∀ γ ∈ Γ, γ.noms1 ⊆ s) : (conjFinset Γ).noms1 ⊆ s :=
  noms1_conjList_subset fun γ hγ ↦ hs γ (Finset.mem_toList.mp hγ)

/-- Every first-dimension nominal occurring in `disjFinset Δ` occurs in some member of `Δ`. -/
theorem noms1_disjFinset_subset [Nonempty P] {Δ : Finset (HplFormula P N₁ N₂)} {s : Set N₁}
    (hs : ∀ δ ∈ Δ, δ.noms1 ⊆ s) : (disjFinset Δ).noms1 ⊆ s :=
  noms1_disjList_subset fun δ hδ ↦ hs δ (Finset.mem_toList.mp hδ)

/-- Every second-dimension nominal occurring in `conjList l` occurs in some member of `l`. -/
theorem noms2_conjList_subset [Nonempty P] {l : List (HplFormula P N₁ N₂)} {s : Set N₂}
    (hs : ∀ γ ∈ l, γ.noms2 ⊆ s) : (conjList l).noms2 ⊆ s := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simpa using hs φ List.mem_cons_self
    | cons ψ tl' =>
      rw [conjList_cons_cons, noms2_and]
      exact Set.union_subset (hs φ List.mem_cons_self)
        (ih fun γ hγ ↦ hs γ (List.mem_cons_of_mem φ hγ))

/-- Every second-dimension nominal occurring in `disjList l` occurs in some member of `l`. -/
theorem noms2_disjList_subset [Nonempty P] {l : List (HplFormula P N₁ N₂)} {s : Set N₂}
    (hs : ∀ γ ∈ l, γ.noms2 ⊆ s) : (disjList l).noms2 ⊆ s := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simpa using hs φ List.mem_cons_self
    | cons ψ tl' =>
      rw [disjList_cons_cons, noms2_or]
      exact Set.union_subset (hs φ List.mem_cons_self)
        (ih fun γ hγ ↦ hs γ (List.mem_cons_of_mem φ hγ))

/-- Every second-dimension nominal occurring in `conjFinset Γ` occurs in some member of `Γ`. -/
theorem noms2_conjFinset_subset [Nonempty P] {Γ : Finset (HplFormula P N₁ N₂)} {s : Set N₂}
    (hs : ∀ γ ∈ Γ, γ.noms2 ⊆ s) : (conjFinset Γ).noms2 ⊆ s :=
  noms2_conjList_subset fun γ hγ ↦ hs γ (Finset.mem_toList.mp hγ)

/-- Every second-dimension nominal occurring in `disjFinset Δ` occurs in some member of `Δ`. -/
theorem noms2_disjFinset_subset [Nonempty P] {Δ : Finset (HplFormula P N₁ N₂)} {s : Set N₂}
    (hs : ∀ δ ∈ Δ, δ.noms2 ⊆ s) : (disjFinset Δ).noms2 ⊆ s :=
  noms2_disjList_subset fun δ hδ ↦ hs δ (Finset.mem_toList.mp hδ)

/-- If `i` occurs in no member of `l`, then `i` does not occur in `conjList l`. -/
theorem notMem_noms1_conjList [Nonempty P] {l : List (HplFormula P N₁ N₂)} {i : N₁}
    (hi : ∀ γ ∈ l, i ∉ γ.noms1) : i ∉ (conjList l).noms1 :=
  Set.subset_compl_singleton_iff.mp <|
    noms1_conjList_subset fun γ hγ ↦ Set.subset_compl_singleton_iff.mpr (hi γ hγ)

/-- If `i` occurs in no member of `l`, then `i` does not occur in `disjList l`. -/
theorem notMem_noms1_disjList [Nonempty P] {l : List (HplFormula P N₁ N₂)} {i : N₁}
    (hi : ∀ γ ∈ l, i ∉ γ.noms1) : i ∉ (disjList l).noms1 :=
  Set.subset_compl_singleton_iff.mp <|
    noms1_disjList_subset fun γ hγ ↦ Set.subset_compl_singleton_iff.mpr (hi γ hγ)

/-- If `i` occurs in no member of `Γ`, then `i` does not occur in `conjFinset Γ`. -/
theorem notMem_noms1_conjFinset [Nonempty P] {Γ : Finset (HplFormula P N₁ N₂)} {i : N₁}
    (hi : ∀ γ ∈ Γ, i ∉ γ.noms1) : i ∉ (conjFinset Γ).noms1 :=
  notMem_noms1_conjList fun γ hγ ↦ hi γ (Finset.mem_toList.mp hγ)

/-- If `i` occurs in no member of `Δ`, then `i` does not occur in `disjFinset Δ`. -/
theorem notMem_noms1_disjFinset [Nonempty P] {Δ : Finset (HplFormula P N₁ N₂)} {i : N₁}
    (hi : ∀ δ ∈ Δ, i ∉ δ.noms1) : i ∉ (disjFinset Δ).noms1 :=
  notMem_noms1_disjList fun δ hδ ↦ hi δ (Finset.mem_toList.mp hδ)

/-- If `a` occurs in no member of `l`, then `a` does not occur in `conjList l`. -/
theorem notMem_noms2_conjList [Nonempty P] {l : List (HplFormula P N₁ N₂)} {a : N₂}
    (ha : ∀ γ ∈ l, a ∉ γ.noms2) : a ∉ (conjList l).noms2 :=
  Set.subset_compl_singleton_iff.mp <|
    noms2_conjList_subset fun γ hγ ↦ Set.subset_compl_singleton_iff.mpr (ha γ hγ)

/-- If `a` occurs in no member of `l`, then `a` does not occur in `disjList l`. -/
theorem notMem_noms2_disjList [Nonempty P] {l : List (HplFormula P N₁ N₂)} {a : N₂}
    (ha : ∀ γ ∈ l, a ∉ γ.noms2) : a ∉ (disjList l).noms2 :=
  Set.subset_compl_singleton_iff.mp <|
    noms2_disjList_subset fun γ hγ ↦ Set.subset_compl_singleton_iff.mpr (ha γ hγ)

/-- If `a` occurs in no member of `Γ`, then `a` does not occur in `conjFinset Γ`. -/
theorem notMem_noms2_conjFinset [Nonempty P] {Γ : Finset (HplFormula P N₁ N₂)} {a : N₂}
    (ha : ∀ γ ∈ Γ, a ∉ γ.noms2) : a ∉ (conjFinset Γ).noms2 :=
  notMem_noms2_conjList fun γ hγ ↦ ha γ (Finset.mem_toList.mp hγ)

/-- If `a` occurs in no member of `Δ`, then `a` does not occur in `disjFinset Δ`. -/
theorem notMem_noms2_disjFinset [Nonempty P] {Δ : Finset (HplFormula P N₁ N₂)} {a : N₂}
    (ha : ∀ δ ∈ Δ, a ∉ δ.noms2) : a ∉ (disjFinset Δ).noms2 :=
  notMem_noms2_disjList fun δ hδ ↦ ha δ (Finset.mem_toList.mp hδ)

/-- Every first-dimension nominal occurring in `conjFinset Γ` occurs in some formula of `Γ`. -/
theorem exists_mem_noms1_of_mem_conjFinset [Nonempty P] {Γ : Finset (HplFormula P N₁ N₂)}
    {i : N₁} (hi : i ∈ (conjFinset Γ).noms1) : ∃ γ ∈ Γ, i ∈ γ.noms1 := by
  by_contra hnot
  push Not at hnot
  exact notMem_noms1_conjFinset hnot hi

/-- Every first-dimension nominal occurring in `disjFinset Δ` occurs in some formula of `Δ`. -/
theorem exists_mem_noms1_of_mem_disjFinset [Nonempty P] {Δ : Finset (HplFormula P N₁ N₂)}
    {i : N₁} (hi : i ∈ (disjFinset Δ).noms1) : ∃ δ ∈ Δ, i ∈ δ.noms1 := by
  by_contra hnot
  push Not at hnot
  exact notMem_noms1_disjFinset hnot hi

/-- Every second-dimension nominal occurring in `conjFinset Γ` occurs in some formula of `Γ`. -/
theorem exists_mem_noms2_of_mem_conjFinset [Nonempty P] {Γ : Finset (HplFormula P N₁ N₂)}
    {a : N₂} (ha : a ∈ (conjFinset Γ).noms2) : ∃ γ ∈ Γ, a ∈ γ.noms2 := by
  by_contra hnot
  push Not at hnot
  exact notMem_noms2_conjFinset hnot ha

/-- Every second-dimension nominal occurring in `disjFinset Δ` occurs in some formula of `Δ`. -/
theorem exists_mem_noms2_of_mem_disjFinset [Nonempty P] {Δ : Finset (HplFormula P N₁ N₂)}
    {a : N₂} (ha : a ∈ (disjFinset Δ).noms2) : ∃ δ ∈ Δ, a ∈ δ.noms2 := by
  by_contra hnot
  push Not at hnot
  exact notMem_noms2_disjFinset hnot ha

end NominalOccurrences

section NominalLiterals

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Recognizer for first-dimension nominal literals $k$ or $\neg k$ ($k \in \mathbf{Nom}_1$),
matching side condition `*4` of the HPL tableau rules. -/
def IsNom1Lit (φ : HplFormula P N₁ N₂) : Prop :=
  (∃ k, φ = nom1 k) ∨ (∃ k, φ = neg (nom1 k))

/-- Definitional expansion of `HplFormula.IsNom1Lit`. -/
lemma isNom1Lit_def (φ : HplFormula P N₁ N₂) :
    IsNom1Lit φ = ((∃ k, φ = nom1 k) ∨ (∃ k, φ = neg (nom1 k))) := rfl

/-- Characterization of `HplFormula.IsNom1Lit`. -/
@[simp, grind =]
theorem isNom1Lit_iff {φ : HplFormula P N₁ N₂} :
    IsNom1Lit φ ↔ (∃ k, φ = nom1 k) ∨ (∃ k, φ = neg (nom1 k)) := Iff.rfl

/-- Decidability of `HplFormula.IsNom1Lit` by structural pattern matching without
requiring `DecidableEq`. -/
instance instDecidablePredIsNom1Lit :
    DecidablePred (IsNom1Lit (P := P) (N₁ := N₁) (N₂ := N₂))
  | .nom1 k => isTrue (Or.inl ⟨k, rfl⟩)
  | .neg (.nom1 k) => isTrue (Or.inr ⟨k, rfl⟩)
  | .prop _ | .nom2 _ | .neg (.prop _) | .neg (.nom2 _) | .neg (.neg _)
  | .neg (.and _ _) | .neg (.dia1 _) | .neg (.dia2 _) | .neg (.at1 _ _)
  | .neg (.at2 _ _) | .and _ _ | .dia1 _ | .dia2 _ | .at1 _ _ | .at2 _ _ =>
      isFalse (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)

/-- A first-dimension nominal literal contains no second-dimension nominals. -/
theorem IsNom1Lit.noms2_eq_empty {φ : HplFormula P N₁ N₂} (h : IsNom1Lit φ) : φ.noms2 = ∅ := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp

/-- Recognizer for second-dimension nominal literals $c$ or $\neg c$ ($c \in \mathbf{Nom}_2$),
matching side condition `*5` of the HPL tableau rules. -/
def IsNom2Lit (φ : HplFormula P N₁ N₂) : Prop :=
  (∃ c, φ = nom2 c) ∨ (∃ c, φ = neg (nom2 c))

/-- Definitional expansion of `HplFormula.IsNom2Lit`. -/
lemma isNom2Lit_def (φ : HplFormula P N₁ N₂) :
    IsNom2Lit φ = ((∃ c, φ = nom2 c) ∨ (∃ c, φ = neg (nom2 c))) := rfl

/-- Characterization of `HplFormula.IsNom2Lit`. -/
@[simp, grind =]
theorem isNom2Lit_iff {φ : HplFormula P N₁ N₂} :
    IsNom2Lit φ ↔ (∃ c, φ = nom2 c) ∨ (∃ c, φ = neg (nom2 c)) := Iff.rfl

/-- Decidability of `HplFormula.IsNom2Lit` by structural pattern matching without
requiring `DecidableEq`. -/
instance instDecidablePredIsNom2Lit :
    DecidablePred (IsNom2Lit (P := P) (N₁ := N₁) (N₂ := N₂))
  | .nom2 c => isTrue (Or.inl ⟨c, rfl⟩)
  | .neg (.nom2 c) => isTrue (Or.inr ⟨c, rfl⟩)
  | .prop _ | .nom1 _ | .neg (.prop _) | .neg (.nom1 _) | .neg (.neg _)
  | .neg (.and _ _) | .neg (.dia1 _) | .neg (.dia2 _) | .neg (.at1 _ _)
  | .neg (.at2 _ _) | .and _ _ | .dia1 _ | .dia2 _ | .at1 _ _ | .at2 _ _ =>
      isFalse (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)

/-- A second-dimension nominal literal contains no first-dimension nominals. -/
theorem IsNom2Lit.noms1_eq_empty {φ : HplFormula P N₁ N₂} (h : IsNom2Lit φ) : φ.noms1 = ∅ := by
  rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp

end NominalLiterals

end HplFormula

end Papers.arxiv_2210_09630
