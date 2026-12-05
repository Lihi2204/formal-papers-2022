module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan L. Kuznetsov, "Relational Models for
   the Lambek Calculus with Intersection and Constants", arXiv:2210.00654,
   https://arxiv.org/abs/2210.00654v1, DOI: https://doi.org/10.46298/lmcs-19(4:32)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2210_00654.Syntax

/-!
# Gentzen Sequent Calculi and Fragments for the Lambek Calculus

Formalizes under standard Lean axioms the Gentzen sequent calculi from Section 1 of Stepan L.
Kuznetsov, *Relational Models for the Lambek Calculus with Intersection and Constants*,
`arXiv:2210.00654v1` (LMCS 19(4:32), 2023), together with structural, currying, substitution,
compactness, and fragment-embedding lemmas.

## Main declarations

- `LEwuzDeriv`, `LEwuzCutFree`: derivability from hypotheses $\mathcal{H}$ and pure cut-free
  derivability in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$.
- `LEwDeriv`, `LLwDeriv`, `LEDeriv`, `LLDeriv`, `LEDwuzDeriv`, `LEDwDeriv`: derivability in the
  elementary fragments $\mathbf{L}^\Lambda\wedge$, $\mathbf{L}\wedge$, $\mathbf{L}^\Lambda$,
  $\mathbf{L}$, $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$, and
  $\mathbf{L}^\Lambda_{\backslash,/}\wedge$.
- `LEwuzDeriv.exists_finite_subset`, `LEwuzDeriv.subst`, `LEwuzDeriv.curryLeft_iff`,
  `LEwuzDeriv.toEmptyAntecedent_hyp_iff`, `LLwDeriv.antecedent_ne_nil`, `LLDeriv.antecedent_ne_nil`:
  compactness, uniform substitution, currying, and Lambek's non-emptiness invariant.

## Source correspondence

- Section 1 (`Rmod_unit_jour.tex` lines 173–240): Gentzen axioms and rules for
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$, elementary fragments, and Lambek's non-emptiness
  restriction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u

/-! ### Gentzen Sequent Calculi and Derivability from Hypotheses -/

/-- Gentzen sequent derivability $\mathcal{H} \vdash_{\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}}
\Phi \to B$. -/
inductive LEwuzDeriv {α : Type u} (H : Set (Sequent (Formula α))) :
    List (Formula α) → Formula α → Prop where
  | hyp {s : Sequent (Formula α)} (hs : s ∈ H) : LEwuzDeriv H s.antecedent s.succedent
  | axId (A : Formula α) : LEwuzDeriv H [A] A
  | cut {Γ Φ Δ : List (Formula α)} {A C : Formula α} :
      LEwuzDeriv H Φ A → LEwuzDeriv H (Γ ++ A :: Δ) C → LEwuzDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzDeriv H Φ A → LEwuzDeriv H (Γ ++ B :: Δ) C →
      LEwuzDeriv H (Γ ++ Φ ++ Formula.ldiv A B :: Δ) C
  | ldivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzDeriv H (A :: Φ) B → LEwuzDeriv H Φ (Formula.ldiv A B)
  | mulL {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzDeriv H (Γ ++ A :: B :: Δ) C → LEwuzDeriv H (Γ ++ Formula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzDeriv H Φ A → LEwuzDeriv H (Γ ++ B :: Δ) C →
      LEwuzDeriv H (Γ ++ Formula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzDeriv H (Φ ++ [A]) B → LEwuzDeriv H Φ (Formula.rdiv B A)
  | mulR {Φ Δ : List (Formula α)} {A B : Formula α} :
      LEwuzDeriv H Φ A → LEwuzDeriv H Δ B → LEwuzDeriv H (Φ ++ Δ) (Formula.mul A B)
  | interL1 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzDeriv H (Γ ++ A :: Δ) C → LEwuzDeriv H (Γ ++ Formula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzDeriv H (Γ ++ B :: Δ) C → LEwuzDeriv H (Γ ++ Formula.inter A B :: Δ) C
  | interR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzDeriv H Φ A → LEwuzDeriv H Φ B → LEwuzDeriv H Φ (Formula.inter A B)
  | zeroL {Γ Δ : List (Formula α)} {C : Formula α} : LEwuzDeriv H (Γ ++ Formula.zero :: Δ) C
  | oneL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzDeriv H (Γ ++ Δ) C → LEwuzDeriv H (Γ ++ Formula.one :: Δ) C
  | oneR : LEwuzDeriv H [] Formula.one

/-- Pure cut-free derivability in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
inductive LEwuzCutFree {α : Type u} : List (Formula α) → Formula α → Prop where
  | axId (A : Formula α) : LEwuzCutFree [A] A
  | ldivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFree Φ A → LEwuzCutFree (Γ ++ B :: Δ) C →
      LEwuzCutFree (Γ ++ Φ ++ Formula.ldiv A B :: Δ) C
  | ldivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFree (A :: Φ) B → LEwuzCutFree Φ (Formula.ldiv A B)
  | mulL {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFree (Γ ++ A :: B :: Δ) C → LEwuzCutFree (Γ ++ Formula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFree Φ A → LEwuzCutFree (Γ ++ B :: Δ) C →
      LEwuzCutFree (Γ ++ Formula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFree (Φ ++ [A]) B → LEwuzCutFree Φ (Formula.rdiv B A)
  | mulR {Φ Δ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFree Φ A → LEwuzCutFree Δ B → LEwuzCutFree (Φ ++ Δ) (Formula.mul A B)
  | interL1 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFree (Γ ++ A :: Δ) C → LEwuzCutFree (Γ ++ Formula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFree (Γ ++ B :: Δ) C → LEwuzCutFree (Γ ++ Formula.inter A B :: Δ) C
  | interR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFree Φ A → LEwuzCutFree Φ B → LEwuzCutFree Φ (Formula.inter A B)
  | zeroL {Γ Δ : List (Formula α)} {C : Formula α} : LEwuzCutFree (Γ ++ Formula.zero :: Δ) C
  | oneL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzCutFree (Γ ++ Δ) C → LEwuzCutFree (Γ ++ Formula.one :: Δ) C
  | oneR : LEwuzCutFree [] Formula.one

/-- Gentzen sequent derivability $\mathcal{H} \vdash_{\mathbf{L}^\Lambda\wedge} \Phi \to B$. -/
inductive LEwDeriv {α : Type u} (H : Set (Sequent (ConstFreeFormula α))) :
    List (ConstFreeFormula α) → ConstFreeFormula α → Prop where
  | hyp {s : Sequent (ConstFreeFormula α)} (hs : s ∈ H) : LEwDeriv H s.antecedent s.succedent
  | axId (A : ConstFreeFormula α) : LEwDeriv H [A] A
  | cut {Γ Φ Δ : List (ConstFreeFormula α)} {A C : ConstFreeFormula α} :
      LEwDeriv H Φ A → LEwDeriv H (Γ ++ A :: Δ) C → LEwDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LEwDeriv H Φ A → LEwDeriv H (Γ ++ B :: Δ) C →
      LEwDeriv H (Γ ++ Φ ++ ConstFreeFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} :
      LEwDeriv H (A :: Φ) B → LEwDeriv H Φ (ConstFreeFormula.ldiv A B)
  | mulL {Γ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LEwDeriv H (Γ ++ A :: B :: Δ) C → LEwDeriv H (Γ ++ ConstFreeFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LEwDeriv H Φ A → LEwDeriv H (Γ ++ B :: Δ) C →
      LEwDeriv H (Γ ++ ConstFreeFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} :
      LEwDeriv H (Φ ++ [A]) B → LEwDeriv H Φ (ConstFreeFormula.rdiv B A)
  | mulR {Φ Δ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} :
      LEwDeriv H Φ A → LEwDeriv H Δ B → LEwDeriv H (Φ ++ Δ) (ConstFreeFormula.mul A B)
  | interL1 {Γ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LEwDeriv H (Γ ++ A :: Δ) C → LEwDeriv H (Γ ++ ConstFreeFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LEwDeriv H (Γ ++ B :: Δ) C → LEwDeriv H (Γ ++ ConstFreeFormula.inter A B :: Δ) C
  | interR {Φ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} :
      LEwDeriv H Φ A → LEwDeriv H Φ B → LEwDeriv H Φ (ConstFreeFormula.inter A B)

/-- Gentzen sequent derivability $\mathcal{H} \vdash_{\mathbf{L}\wedge} \Phi \to B$ with
$\Phi \neq []$ in $\backslash R$ and $/ R$. -/
inductive LLwDeriv {α : Type u} (H : Set (Sequent (ConstFreeFormula α))) :
    List (ConstFreeFormula α) → ConstFreeFormula α → Prop where
  | hyp {s : Sequent (ConstFreeFormula α)} (hs : s ∈ H) : LLwDeriv H s.antecedent s.succedent
  | axId (A : ConstFreeFormula α) : LLwDeriv H [A] A
  | cut {Γ Φ Δ : List (ConstFreeFormula α)} {A C : ConstFreeFormula α} :
      LLwDeriv H Φ A → LLwDeriv H (Γ ++ A :: Δ) C → LLwDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LLwDeriv H Φ A → LLwDeriv H (Γ ++ B :: Δ) C →
      LLwDeriv H (Γ ++ Φ ++ ConstFreeFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} (hne : Φ ≠ []) :
      LLwDeriv H (A :: Φ) B → LLwDeriv H Φ (ConstFreeFormula.ldiv A B)
  | mulL {Γ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LLwDeriv H (Γ ++ A :: B :: Δ) C → LLwDeriv H (Γ ++ ConstFreeFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LLwDeriv H Φ A → LLwDeriv H (Γ ++ B :: Δ) C →
      LLwDeriv H (Γ ++ ConstFreeFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} (hne : Φ ≠ []) :
      LLwDeriv H (Φ ++ [A]) B → LLwDeriv H Φ (ConstFreeFormula.rdiv B A)
  | mulR {Φ Δ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} :
      LLwDeriv H Φ A → LLwDeriv H Δ B → LLwDeriv H (Φ ++ Δ) (ConstFreeFormula.mul A B)
  | interL1 {Γ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LLwDeriv H (Γ ++ A :: Δ) C → LLwDeriv H (Γ ++ ConstFreeFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (ConstFreeFormula α)} {A B C : ConstFreeFormula α} :
      LLwDeriv H (Γ ++ B :: Δ) C → LLwDeriv H (Γ ++ ConstFreeFormula.inter A B :: Δ) C
  | interR {Φ : List (ConstFreeFormula α)} {A B : ConstFreeFormula α} :
      LLwDeriv H Φ A → LLwDeriv H Φ B → LLwDeriv H Φ (ConstFreeFormula.inter A B)

/-- Gentzen sequent derivability $\mathcal{H} \vdash_{\mathbf{L}^\Lambda} \Phi \to B$. -/
inductive LEDeriv {α : Type u} (H : Set (Sequent (LambekFormula α))) :
    List (LambekFormula α) → LambekFormula α → Prop where
  | hyp {s : Sequent (LambekFormula α)} (hs : s ∈ H) : LEDeriv H s.antecedent s.succedent
  | axId (A : LambekFormula α) : LEDeriv H [A] A
  | cut {Γ Φ Δ : List (LambekFormula α)} {A C : LambekFormula α} :
      LEDeriv H Φ A → LEDeriv H (Γ ++ A :: Δ) C → LEDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (LambekFormula α)} {A B C : LambekFormula α} :
      LEDeriv H Φ A → LEDeriv H (Γ ++ B :: Δ) C →
      LEDeriv H (Γ ++ Φ ++ LambekFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (LambekFormula α)} {A B : LambekFormula α} :
      LEDeriv H (A :: Φ) B → LEDeriv H Φ (LambekFormula.ldiv A B)
  | mulL {Γ Δ : List (LambekFormula α)} {A B C : LambekFormula α} :
      LEDeriv H (Γ ++ A :: B :: Δ) C → LEDeriv H (Γ ++ LambekFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (LambekFormula α)} {A B C : LambekFormula α} :
      LEDeriv H Φ A → LEDeriv H (Γ ++ B :: Δ) C →
      LEDeriv H (Γ ++ LambekFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (LambekFormula α)} {A B : LambekFormula α} :
      LEDeriv H (Φ ++ [A]) B → LEDeriv H Φ (LambekFormula.rdiv B A)
  | mulR {Φ Δ : List (LambekFormula α)} {A B : LambekFormula α} :
      LEDeriv H Φ A → LEDeriv H Δ B → LEDeriv H (Φ ++ Δ) (LambekFormula.mul A B)

/-- Gentzen sequent derivability $\mathcal{H} \vdash_{\mathbf{L}} \Phi \to B$ with $\Phi \neq []$
in $\backslash R$ and $/ R$. -/
inductive LLDeriv {α : Type u} (H : Set (Sequent (LambekFormula α))) :
    List (LambekFormula α) → LambekFormula α → Prop where
  | hyp {s : Sequent (LambekFormula α)} (hs : s ∈ H) : LLDeriv H s.antecedent s.succedent
  | axId (A : LambekFormula α) : LLDeriv H [A] A
  | cut {Γ Φ Δ : List (LambekFormula α)} {A C : LambekFormula α} :
      LLDeriv H Φ A → LLDeriv H (Γ ++ A :: Δ) C → LLDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (LambekFormula α)} {A B C : LambekFormula α} :
      LLDeriv H Φ A → LLDeriv H (Γ ++ B :: Δ) C →
      LLDeriv H (Γ ++ Φ ++ LambekFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (LambekFormula α)} {A B : LambekFormula α} (hne : Φ ≠ []) :
      LLDeriv H (A :: Φ) B → LLDeriv H Φ (LambekFormula.ldiv A B)
  | mulL {Γ Δ : List (LambekFormula α)} {A B C : LambekFormula α} :
      LLDeriv H (Γ ++ A :: B :: Δ) C → LLDeriv H (Γ ++ LambekFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (LambekFormula α)} {A B C : LambekFormula α} :
      LLDeriv H Φ A → LLDeriv H (Γ ++ B :: Δ) C →
      LLDeriv H (Γ ++ LambekFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (LambekFormula α)} {A B : LambekFormula α} (hne : Φ ≠ []) :
      LLDeriv H (Φ ++ [A]) B → LLDeriv H Φ (LambekFormula.rdiv B A)
  | mulR {Φ Δ : List (LambekFormula α)} {A B : LambekFormula α} :
      LLDeriv H Φ A → LLDeriv H Δ B → LLDeriv H (Φ ++ Δ) (LambekFormula.mul A B)

/-- Gentzen sequent derivability in
$\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$. -/
inductive LEDwuzDeriv {α : Type u} (H : Set (Sequent (ProdFreeFormula α))) :
    List (ProdFreeFormula α) → ProdFreeFormula α → Prop where
  | hyp {s : Sequent (ProdFreeFormula α)} (hs : s ∈ H) : LEDwuzDeriv H s.antecedent s.succedent
  | axId (A : ProdFreeFormula α) : LEDwuzDeriv H [A] A
  | cut {Γ Φ Δ : List (ProdFreeFormula α)} {A C : ProdFreeFormula α} :
      LEDwuzDeriv H Φ A → LEDwuzDeriv H (Γ ++ A :: Δ) C → LEDwuzDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (ProdFreeFormula α)} {A B C : ProdFreeFormula α} :
      LEDwuzDeriv H Φ A → LEDwuzDeriv H (Γ ++ B :: Δ) C →
      LEDwuzDeriv H (Γ ++ Φ ++ ProdFreeFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (ProdFreeFormula α)} {A B : ProdFreeFormula α} :
      LEDwuzDeriv H (A :: Φ) B → LEDwuzDeriv H Φ (ProdFreeFormula.ldiv A B)
  | rdivL {Γ Φ Δ : List (ProdFreeFormula α)} {A B C : ProdFreeFormula α} :
      LEDwuzDeriv H Φ A → LEDwuzDeriv H (Γ ++ B :: Δ) C →
      LEDwuzDeriv H (Γ ++ ProdFreeFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (ProdFreeFormula α)} {A B : ProdFreeFormula α} :
      LEDwuzDeriv H (Φ ++ [A]) B → LEDwuzDeriv H Φ (ProdFreeFormula.rdiv B A)
  | interL1 {Γ Δ : List (ProdFreeFormula α)} {A B C : ProdFreeFormula α} :
      LEDwuzDeriv H (Γ ++ A :: Δ) C → LEDwuzDeriv H (Γ ++ ProdFreeFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (ProdFreeFormula α)} {A B C : ProdFreeFormula α} :
      LEDwuzDeriv H (Γ ++ B :: Δ) C → LEDwuzDeriv H (Γ ++ ProdFreeFormula.inter A B :: Δ) C
  | interR {Φ : List (ProdFreeFormula α)} {A B : ProdFreeFormula α} :
      LEDwuzDeriv H Φ A → LEDwuzDeriv H Φ B → LEDwuzDeriv H Φ (ProdFreeFormula.inter A B)
  | zeroL {Γ Δ : List (ProdFreeFormula α)} {C : ProdFreeFormula α} :
      LEDwuzDeriv H (Γ ++ ProdFreeFormula.zero :: Δ) C
  | oneL {Γ Δ : List (ProdFreeFormula α)} {C : ProdFreeFormula α} :
      LEDwuzDeriv H (Γ ++ Δ) C → LEDwuzDeriv H (Γ ++ ProdFreeFormula.one :: Δ) C
  | oneR : LEDwuzDeriv H [] ProdFreeFormula.one

/-- Gentzen sequent derivability in $\mathbf{L}^\Lambda_{\backslash,/}\wedge$. -/
inductive LEDwDeriv {α : Type u} (H : Set (Sequent (ProdConstFreeFormula α))) :
    List (ProdConstFreeFormula α) → ProdConstFreeFormula α → Prop where
  | hyp {s : Sequent (ProdConstFreeFormula α)} (hs : s ∈ H) : LEDwDeriv H s.antecedent s.succedent
  | axId (A : ProdConstFreeFormula α) : LEDwDeriv H [A] A
  | cut {Γ Φ Δ : List (ProdConstFreeFormula α)} {A C : ProdConstFreeFormula α} :
      LEDwDeriv H Φ A → LEDwDeriv H (Γ ++ A :: Δ) C → LEDwDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (ProdConstFreeFormula α)} {A B C : ProdConstFreeFormula α} :
      LEDwDeriv H Φ A → LEDwDeriv H (Γ ++ B :: Δ) C →
      LEDwDeriv H (Γ ++ Φ ++ ProdConstFreeFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (ProdConstFreeFormula α)} {A B : ProdConstFreeFormula α} :
      LEDwDeriv H (A :: Φ) B → LEDwDeriv H Φ (ProdConstFreeFormula.ldiv A B)
  | rdivL {Γ Φ Δ : List (ProdConstFreeFormula α)} {A B C : ProdConstFreeFormula α} :
      LEDwDeriv H Φ A → LEDwDeriv H (Γ ++ B :: Δ) C →
      LEDwDeriv H (Γ ++ ProdConstFreeFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (ProdConstFreeFormula α)} {A B : ProdConstFreeFormula α} :
      LEDwDeriv H (Φ ++ [A]) B → LEDwDeriv H Φ (ProdConstFreeFormula.rdiv B A)
  | interL1 {Γ Δ : List (ProdConstFreeFormula α)} {A B C : ProdConstFreeFormula α} :
      LEDwDeriv H (Γ ++ A :: Δ) C → LEDwDeriv H (Γ ++ ProdConstFreeFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (ProdConstFreeFormula α)} {A B C : ProdConstFreeFormula α} :
      LEDwDeriv H (Γ ++ B :: Δ) C → LEDwDeriv H (Γ ++ ProdConstFreeFormula.inter A B :: Δ) C
  | interR {Φ : List (ProdConstFreeFormula α)} {A B : ProdConstFreeFormula α} :
      LEDwDeriv H Φ A → LEDwDeriv H Φ B → LEDwDeriv H Φ (ProdConstFreeFormula.inter A B)

/-! ### Structural, Derived, Currying, and Embedding Lemmas -/

/-- Pure cut-free derivations embed into `LEwuzDeriv H`. -/
theorem LEwuzCutFree.toLEwuzDeriv {α : Type u} {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzCutFree Φ B) : LEwuzDeriv H Φ B := by
  induction hd with
  | axId A => exact .axId A | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => exact .zeroL | oneL _ ih => exact .oneL ih | oneR => exact .oneR

namespace LEwuzDeriv

/-- Transitivity of derivability from hypotheses in `LEwuzDeriv`. -/
theorem of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, LEwuzDeriv H₂ s.antecedent s.succedent) : LEwuzDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A | zeroL => exact .zeroL | oneR => exact .oneR
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | oneL _ ih => exact .oneL ih

theorem mono {α : Type u} {H₁ H₂ : Set (Sequent (Formula α))} (hsub : H₁ ⊆ H₂)
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzDeriv H₁ Φ B) :
    LEwuzDeriv H₂ Φ B := hd.of_forall_hyp fun _ hs => .hyp (hsub hs)

/-- Syntactic compactness: every derivation in `LEwuzDeriv H` uses a finite subset of `H`. -/
theorem exists_finite_subset {α : Type u} {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzDeriv H Φ B) :
    ∃ H' ⊆ H, H'.Finite ∧ LEwuzDeriv H' Φ B := by
  induction hd with
  | @hyp s hs =>
    exact ⟨{s}, Set.singleton_subset_iff.mpr hs, Set.finite_singleton s, .hyp (Set.mem_singleton s)⟩
  | axId A => exact ⟨∅, Set.empty_subset _, Set.finite_empty, .axId A⟩
  | zeroL => exact ⟨∅, Set.empty_subset _, Set.finite_empty, .zeroL⟩
  | oneR => exact ⟨∅, Set.empty_subset _, Set.finite_empty, .oneR⟩
  | ldivR _ ih => exact let ⟨H', h', hf, d⟩ := ih; ⟨H', h', hf, .ldivR d⟩
  | mulL _ ih => exact let ⟨H', h', hf, d⟩ := ih; ⟨H', h', hf, .mulL d⟩
  | rdivR _ ih => exact let ⟨H', h', hf, d⟩ := ih; ⟨H', h', hf, .rdivR d⟩
  | interL1 _ ih => exact let ⟨H', h', hf, d⟩ := ih; ⟨H', h', hf, .interL1 d⟩
  | interL2 _ ih => exact let ⟨H', h', hf, d⟩ := ih; ⟨H', h', hf, .interL2 d⟩
  | oneL _ ih => exact let ⟨H', h', hf, d⟩ := ih; ⟨H', h', hf, .oneL d⟩
  | cut _ _ i₁ i₂ =>
      obtain ⟨H₁, h₁, f₁, d₁⟩ := i₁; obtain ⟨H₂, h₂, f₂, d₂⟩ := i₂
      exact ⟨H₁ ∪ H₂, Set.union_subset h₁ h₂, f₁.union f₂,
        .cut (d₁.mono Set.subset_union_left) (d₂.mono Set.subset_union_right)⟩
  | ldivL _ _ i₁ i₂ =>
      obtain ⟨H₁, h₁, f₁, d₁⟩ := i₁; obtain ⟨H₂, h₂, f₂, d₂⟩ := i₂
      exact ⟨H₁ ∪ H₂, Set.union_subset h₁ h₂, f₁.union f₂,
        .ldivL (d₁.mono Set.subset_union_left) (d₂.mono Set.subset_union_right)⟩
  | rdivL _ _ i₁ i₂ =>
      obtain ⟨H₁, h₁, f₁, d₁⟩ := i₁; obtain ⟨H₂, h₂, f₂, d₂⟩ := i₂
      exact ⟨H₁ ∪ H₂, Set.union_subset h₁ h₂, f₁.union f₂,
        .rdivL (d₁.mono Set.subset_union_left) (d₂.mono Set.subset_union_right)⟩
  | mulR _ _ i₁ i₂ =>
      obtain ⟨H₁, h₁, f₁, d₁⟩ := i₁; obtain ⟨H₂, h₂, f₂, d₂⟩ := i₂
      exact ⟨H₁ ∪ H₂, Set.union_subset h₁ h₂, f₁.union f₂,
        .mulR (d₁.mono Set.subset_union_left) (d₂.mono Set.subset_union_right)⟩
  | interR _ _ i₁ i₂ =>
      obtain ⟨H₁, h₁, f₁, d₁⟩ := i₁; obtain ⟨H₂, h₂, f₂, d₂⟩ := i₂
      exact ⟨H₁ ∪ H₂, Set.union_subset h₁ h₂, f₁.union f₂,
        .interR (d₁.mono Set.subset_union_left) (d₂.mono Set.subset_union_right)⟩

/-- Uniform substitution of formulas for variables preserves `LEwuzDeriv`. -/
theorem subst {α : Type u} (σ : α → Formula α) {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzDeriv H Φ B) :
    LEwuzDeriv (Sequent.map (Formula.subst σ) '' H) (Φ.map (Formula.subst σ)) (B.subst σ) := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs) | axId A => exact .axId (A.subst σ)
  | @cut Γ _ Δ _ _ _ _ i₁ i₂ =>
    simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | @ldivL Γ _ Δ _ _ _ _ _ i₁ i₂ =>
    simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | @mulL Γ Δ _ _ _ _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .mulL ih
  | @rdivL Γ _ Δ _ _ _ _ _ i₁ i₂ =>
    simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => simp only [List.map_append, List.map_cons] at ih; exact .rdivR ih
  | mulR _ _ i₁ i₂ => simp only [List.map_append]; exact .mulR i₁ i₂
  | @interL1 Γ Δ _ _ _ _ ih =>
    simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL1 ih
  | @interL2 Γ Δ _ _ _ _ ih =>
    simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | @zeroL Γ Δ C => simp only [List.map_append, List.map_cons]; exact .zeroL
  | @oneL Γ Δ _ _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .oneL ih
  | oneR => exact .oneR

theorem subst_empty {α : Type u} (σ : α → Formula α) {Φ : List (Formula α)} {B : Formula α}
    (hd : LEwuzDeriv ∅ Φ B) : LEwuzDeriv ∅ (Φ.map (Formula.subst σ)) (B.subst σ) := by
  simpa using hd.subst σ

theorem cutHead {α : Type u} {H : Set (Sequent (Formula α))} {Φ Δ : List (Formula α)}
    {A C : Formula α} (h₁ : LEwuzDeriv H Φ A) (h₂ : LEwuzDeriv H (A :: Δ) C) :
    LEwuzDeriv H (Φ ++ Δ) C := .cut (Γ := []) h₁ h₂
theorem ldiv_eval_seq {α : Type u} {H : Set (Sequent (Formula α))} (A B : Formula α) :
    LEwuzDeriv H [A, .ldiv A B] B := .ldivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
theorem mul_ldiv_eval {α : Type u} {H : Set (Sequent (Formula α))} (A B : Formula α) :
    LEwuzDeriv H [.mul A (.ldiv A B)] B := .mulL (Γ := []) (Δ := []) (ldiv_eval_seq A B)
theorem rdiv_eval_seq {α : Type u} {H : Set (Sequent (Formula α))} (B A : Formula α) :
    LEwuzDeriv H [.rdiv B A, A] B := .rdivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
theorem mul_rdiv_eval {α : Type u} {H : Set (Sequent (Formula α))} (B A : Formula α) :
    LEwuzDeriv H [.mul (.rdiv B A) A] B := .mulL (Γ := []) (Δ := []) (rdiv_eval_seq B A)

/-- Invertibility of $\backslash R$: $\Phi \to A \backslash B$ iff $A :: \Phi \to B$. -/
theorem ldivR_iff {α : Type u} {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {A B : Formula α} :
    LEwuzDeriv H Φ (.ldiv A B) ↔ LEwuzDeriv H (A :: Φ) B :=
  ⟨fun h => by
      have hev : LEwuzDeriv H ([A] ++ .ldiv A B :: []) B := ldiv_eval_seq A B
      simpa using LEwuzDeriv.cut (Γ := [A]) (Φ := Φ) (Δ := []) h hev,
   .ldivR⟩

/-- Invertibility of $/ R$: $\Phi \to B / A$ iff $\Phi ++ [A] \to B$. -/
theorem rdivR_iff {α : Type u} {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {A B : Formula α} :
    LEwuzDeriv H Φ (.rdiv B A) ↔ LEwuzDeriv H (Φ ++ [A]) B :=
  ⟨fun h => by simpa using LEwuzDeriv.cut (Γ := []) (Φ := Φ) (Δ := [A]) h (rdiv_eval_seq B A),
   .rdivR⟩

/-- Currying equivalence: $\Phi \to B$ iff $\Lambda \to \mathrm{curryLeft}(\Phi, B)$. -/
theorem curryLeft_iff {α : Type u} {H : Set (Sequent (Formula α))}
    (Φ : List (Formula α)) (B : Formula α) :
    LEwuzDeriv H Φ B ↔ LEwuzDeriv H [] (Sequent.curryLeft Φ B) := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih => rw [Sequent.curryLeft_cons, ← ih, ldivR_iff]

/-- Replacing every hypothesis in `H` by its curried empty-antecedent form preserves
derivability. -/
theorem toEmptyAntecedent_hyp_iff {α : Type u} (H : Set (Sequent (Formula α)))
    (Φ : List (Formula α)) (B : Formula α) :
    LEwuzDeriv (Sequent.toEmptyAntecedent '' H) Φ B ↔ LEwuzDeriv H Φ B := by
  constructor
  · intro hd; refine hd.of_forall_hyp ?_; rintro _ ⟨s, hs, rfl⟩
    exact (curryLeft_iff s.antecedent s.succedent).mp (.hyp hs)
  · intro hd; refine hd.of_forall_hyp ?_; intro s hs
    exact (curryLeft_iff s.antecedent s.succedent).mpr (.hyp (Set.mem_image_of_mem _ hs))

theorem one_mul_to {α : Type u} {H : Set (Sequent (Formula α))} (A : Formula α) :
    LEwuzDeriv H [.mul .one A] A :=
  .mulL (Γ := []) (Δ := []) (.oneL (Γ := []) (Δ := [A]) (.axId A))
theorem to_one_mul {α : Type u} {H : Set (Sequent (Formula α))} (A : Formula α) :
    LEwuzDeriv H [A] (.mul .one A) := .mulR (Φ := []) (Δ := [A]) .oneR (.axId A)
theorem mul_one_to {α : Type u} {H : Set (Sequent (Formula α))} (A : Formula α) :
    LEwuzDeriv H [.mul A .one] A :=
  .mulL (Γ := []) (Δ := []) (.oneL (Γ := [A]) (Δ := []) (.axId A))
theorem to_mul_one {α : Type u} {H : Set (Sequent (Formula α))} (A : Formula α) :
    LEwuzDeriv H [A] (.mul A .one) := .mulR (Φ := [A]) (Δ := []) (.axId A) .oneR
theorem mul_assoc_to {α : Type u} {H : Set (Sequent (Formula α))} (A B C : Formula α) :
    LEwuzDeriv H [.mul (.mul A B) C] (.mul A (.mul B C)) :=
  .mulL (Γ := []) (Δ := []) (.mulL (Γ := []) (Δ := [C])
    (.mulR (Φ := [A]) (Δ := [B, C]) (.axId A)
      (.mulR (Φ := [B]) (Δ := [C]) (.axId B) (.axId C))))
theorem mul_assoc_from {α : Type u} {H : Set (Sequent (Formula α))} (A B C : Formula α) :
    LEwuzDeriv H [.mul A (.mul B C)] (.mul (.mul A B) C) :=
  .mulL (Γ := []) (Δ := []) (.mulL (Γ := [A]) (Δ := [])
    (.mulR (Φ := [A, B]) (Δ := [C])
      (.mulR (Φ := [A]) (Δ := [B]) (.axId A) (.axId B)) (.axId C)))
theorem mul_mono {α : Type u} {H : Set (Sequent (Formula α))} {A A' B B' : Formula α}
    (hA : LEwuzDeriv H [A] A') (hB : LEwuzDeriv H [B] B') : LEwuzDeriv H [.mul A B] (.mul A' B') :=
  .mulL (Γ := []) (Δ := []) (.mulR (Φ := [A]) (Δ := [B]) hA hB)
theorem inter_elim_left {α : Type u} {H : Set (Sequent (Formula α))} (A B : Formula α) :
    LEwuzDeriv H [.inter A B] A := .interL1 (Γ := []) (Δ := []) (.axId A)
theorem inter_elim_right {α : Type u} {H : Set (Sequent (Formula α))} (A B : Formula α) :
    LEwuzDeriv H [.inter A B] B := .interL2 (Γ := []) (Δ := []) (.axId B)
theorem zero_to {α : Type u} {H : Set (Sequent (Formula α))} (A : Formula α) :
    LEwuzDeriv H [.zero] A := .zeroL (Γ := []) (Δ := [])

theorem replicate_to_iterMul {α : Type u} {H : Set (Sequent (Formula α))} (A : Formula α)
    (n : ℕ) : LEwuzDeriv H (List.replicate n A) (A.iterMul n) := by
  induction n with | zero => exact .oneR | succ n ih =>
    exact .mulR (Φ := [A]) (Δ := List.replicate n A) (.axId A) ih

theorem iterMul_antecedent_iff {α : Type u} {H : Set (Sequent (Formula α))}
    (Γ Δ : List (Formula α)) (A C : Formula α) (n : ℕ) :
    LEwuzDeriv H (Γ ++ List.replicate n A ++ Δ) C ↔ LEwuzDeriv H (Γ ++ A.iterMul n :: Δ) C := by
  constructor
  · intro h; induction n generalizing Γ with
    | zero => exact .oneL (by simpa using h)
    | succ n ih =>
      have h' : LEwuzDeriv H ((Γ ++ [A]) ++ List.replicate n A ++ Δ) C := by
        simpa [List.replicate_succ, List.append_assoc] using h
      exact .mulL (by simpa [List.append_assoc] using ih (Γ ++ [A]) h')
  · intro h; exact .cut (replicate_to_iterMul A n) h

end LEwuzDeriv

theorem LEwDeriv.of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (ConstFreeFormula α))}
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α} (hd : LEwDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, LEwDeriv H₂ s.antecedent s.succedent) : LEwDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂

theorem LEwDeriv.mono {α : Type u} {H₁ H₂ : Set (Sequent (ConstFreeFormula α))}
    (hsub : H₁ ⊆ H₂) {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α}
    (hd : LEwDeriv H₁ Φ B) : LEwDeriv H₂ Φ B := hd.of_forall_hyp fun _ hs => .hyp (hsub hs)

theorem LEwDeriv.curryLeft_iff {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    (Φ : List (ConstFreeFormula α)) (B : ConstFreeFormula α) :
    LEwDeriv H Φ B ↔ LEwDeriv H [] (ConstFreeFormula.curryLeft Φ B) := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [ConstFreeFormula.curryLeft_cons, ← ih]
    refine ⟨.ldivR, fun h => ?_⟩
    have hev : LEwDeriv H ([A] ++ .ldiv A B :: []) B :=
      .ldivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
    simpa using LEwDeriv.cut (Γ := [A]) (Φ := Φ) (Δ := []) h hev

theorem LLwDeriv.of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (ConstFreeFormula α))}
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α} (hd : LLwDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, LLwDeriv H₂ s.antecedent s.succedent) : LLwDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR hne _ ih => exact .ldivR hne ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR hne _ ih => exact .rdivR hne ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂

theorem LLwDeriv.mono {α : Type u} {H₁ H₂ : Set (Sequent (ConstFreeFormula α))}
    (hsub : H₁ ⊆ H₂) {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α}
    (hd : LLwDeriv H₁ Φ B) : LLwDeriv H₂ Φ B := hd.of_forall_hyp fun _ hs => .hyp (hsub hs)

theorem LLwDeriv.antecedent_ne_nil {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    (hH : ∀ s ∈ H, s.antecedent ≠ []) {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α}
    (hd : LLwDeriv H Φ B) : Φ ≠ [] := by
  induction hd with
  | hyp hs => exact hH _ hs | axId _ => simp | cut _ _ i₁ _ => simp [i₁]
  | ldivL _ _ _ _ => simp | ldivR hne _ _ => exact hne | mulL _ _ => simp
  | rdivL _ _ _ _ => simp | rdivR hne _ _ => exact hne | mulR _ _ i₁ _ => simp [i₁]
  | interL1 _ _ => simp | interL2 _ _ => simp | interR _ _ i₁ _ => exact i₁

theorem LLwDeriv.antecedent_ne_nil_empty {α : Type u}
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α}
    (hd : LLwDeriv ∅ Φ B) : Φ ≠ [] := hd.antecedent_ne_nil (by simp)

theorem LEDeriv.of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LEDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, LEDeriv H₂ s.antecedent s.succedent) : LEDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂

theorem LEDeriv.mono {α : Type u} {H₁ H₂ : Set (Sequent (LambekFormula α))}
    (hsub : H₁ ⊆ H₂) {Φ : List (LambekFormula α)} {B : LambekFormula α}
    (hd : LEDeriv H₁ Φ B) : LEDeriv H₂ Φ B := hd.of_forall_hyp fun _ hs => .hyp (hsub hs)

theorem LLDeriv.of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LLDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, LLDeriv H₂ s.antecedent s.succedent) : LLDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR hne _ ih => exact .ldivR hne ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR hne _ ih => exact .rdivR hne ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂

theorem LLDeriv.mono {α : Type u} {H₁ H₂ : Set (Sequent (LambekFormula α))}
    (hsub : H₁ ⊆ H₂) {Φ : List (LambekFormula α)} {B : LambekFormula α}
    (hd : LLDeriv H₁ Φ B) : LLDeriv H₂ Φ B := hd.of_forall_hyp fun _ hs => .hyp (hsub hs)

theorem LLDeriv.antecedent_ne_nil {α : Type u} {H : Set (Sequent (LambekFormula α))}
    (hH : ∀ s ∈ H, s.antecedent ≠ []) {Φ : List (LambekFormula α)} {B : LambekFormula α}
    (hd : LLDeriv H Φ B) : Φ ≠ [] := by
  induction hd with
  | hyp hs => exact hH _ hs | axId _ => simp | cut _ _ i₁ _ => simp [i₁]
  | ldivL _ _ _ _ => simp | ldivR hne _ _ => exact hne | mulL _ _ => simp
  | rdivL _ _ _ _ => simp | rdivR hne _ _ => exact hne | mulR _ _ i₁ _ => simp [i₁]

theorem LLDeriv.antecedent_ne_nil_empty {α : Type u}
    {Φ : List (LambekFormula α)} {B : LambekFormula α}
    (hd : LLDeriv ∅ Φ B) : Φ ≠ [] := hd.antecedent_ne_nil (by simp)

theorem LEDwuzDeriv.of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (ProdFreeFormula α))}
    {Φ : List (ProdFreeFormula α)} {B : ProdFreeFormula α} (hd : LEDwuzDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, LEDwuzDeriv H₂ s.antecedent s.succedent) : LEDwuzDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A | zeroL => exact .zeroL | oneR => exact .oneR
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | oneL _ ih => exact .oneL ih

theorem LEDwuzDeriv.mono {α : Type u} {H₁ H₂ : Set (Sequent (ProdFreeFormula α))}
    (hsub : H₁ ⊆ H₂) {Φ : List (ProdFreeFormula α)} {B : ProdFreeFormula α}
    (hd : LEDwuzDeriv H₁ Φ B) : LEDwuzDeriv H₂ Φ B := hd.of_forall_hyp fun _ hs => .hyp (hsub hs)

theorem LEDwuzDeriv.curryLeft_iff {α : Type u} {H : Set (Sequent (ProdFreeFormula α))}
    (Φ : List (ProdFreeFormula α)) (B : ProdFreeFormula α) :
    LEDwuzDeriv H Φ B ↔ LEDwuzDeriv H [] (ProdFreeFormula.curryLeft Φ B) := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [ProdFreeFormula.curryLeft_cons, ← ih]
    refine ⟨.ldivR, fun h => ?_⟩
    have hev : LEDwuzDeriv H ([A] ++ .ldiv A B :: []) B :=
      .ldivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
    simpa using LEDwuzDeriv.cut (Γ := [A]) (Φ := Φ) (Δ := []) h hev

theorem LEDwDeriv.of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (ProdConstFreeFormula α))}
    {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α} (hd : LEDwDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, LEDwDeriv H₂ s.antecedent s.succedent) : LEDwDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂

theorem LEDwDeriv.mono {α : Type u} {H₁ H₂ : Set (Sequent (ProdConstFreeFormula α))}
    (hsub : H₁ ⊆ H₂) {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α}
    (hd : LEDwDeriv H₁ Φ B) : LEDwDeriv H₂ Φ B := hd.of_forall_hyp fun _ hs => .hyp (hsub hs)

theorem LEDwDeriv.curryLeft_iff {α : Type u} {H : Set (Sequent (ProdConstFreeFormula α))}
    (Φ : List (ProdConstFreeFormula α)) (B : ProdConstFreeFormula α) :
    LEDwDeriv H Φ B ↔ LEDwDeriv H [] (ProdConstFreeFormula.curryLeft Φ B) := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [ProdConstFreeFormula.curryLeft_cons, ← ih]
    refine ⟨.ldivR, fun h => ?_⟩
    have hev : LEDwDeriv H ([A] ++ .ldiv A B :: []) B :=
      .ldivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
    simpa using LEDwDeriv.cut (Γ := [A]) (Φ := Φ) (Δ := []) h hev

/-- Forward embedding from `LLwDeriv` into `LEwDeriv`. -/
theorem LLwDeriv.toLEwDeriv {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α}
    (hd : LLwDeriv H Φ B) : LEwDeriv H Φ B := by
  induction hd with
  | hyp hs => exact .hyp hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂

/-- Forward embedding from `LLDeriv` into `LEDeriv`. -/
theorem LLDeriv.toLEDeriv {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α}
    (hd : LLDeriv H Φ B) : LEDeriv H Φ B := by
  induction hd with
  | hyp hs => exact .hyp hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂

/-- Forward embedding from `LLDeriv` into `LLwDeriv`. -/
theorem LLDeriv.toLLwDeriv {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LLDeriv H Φ B) :
    LLwDeriv (Sequent.map LambekFormula.toConstFreeFormula '' H)
      (Φ.map LambekFormula.toConstFreeFormula) B.toConstFreeFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toConstFreeFormula
  | cut _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR hne _ ih => exact .ldivR (by simpa using hne) ih
  | mulL _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .mulL ih
  | rdivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR hne _ ih =>
    simp only [List.map_append, List.map_cons] at ih; exact .rdivR (by simpa using hne) ih
  | mulR _ _ i₁ i₂ => simp only [List.map_append]; exact .mulR i₁ i₂

/-- Forward embedding from `LEDeriv` into `LEwDeriv`. -/
theorem LEDeriv.toLEwDeriv {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LEDeriv H Φ B) :
    LEwDeriv (Sequent.map LambekFormula.toConstFreeFormula '' H)
      (Φ.map LambekFormula.toConstFreeFormula) B.toConstFreeFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toConstFreeFormula
  | cut _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .mulL ih
  | rdivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => simp only [List.map_append, List.map_cons] at ih; exact .rdivR ih
  | mulR _ _ i₁ i₂ => simp only [List.map_append]; exact .mulR i₁ i₂

/-- Forward embedding from `LEwDeriv` into `LEwuzDeriv`. -/
theorem LEwDeriv.toLEwuzDeriv {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α} (hd : LEwDeriv H Φ B) :
    LEwuzDeriv (Sequent.map ConstFreeFormula.toFormula '' H)
      (Φ.map ConstFreeFormula.toFormula) B.toFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toFormula
  | cut _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .mulL ih
  | rdivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => simp only [List.map_append, List.map_cons] at ih; exact .rdivR ih
  | mulR _ _ i₁ i₂ => simp only [List.map_append]; exact .mulR i₁ i₂
  | interL1 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL1 ih
  | interL2 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂

/-- Forward embedding from `LEDwDeriv` into `LEDwuzDeriv`. -/
theorem LEDwDeriv.toLEDwuzDeriv {α : Type u} {H : Set (Sequent (ProdConstFreeFormula α))}
    {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α} (hd : LEDwDeriv H Φ B) :
    LEDwuzDeriv (Sequent.map ProdConstFreeFormula.toProdFreeFormula '' H)
      (Φ.map ProdConstFreeFormula.toProdFreeFormula) B.toProdFreeFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toProdFreeFormula
  | cut _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | rdivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => simp only [List.map_append, List.map_cons] at ih; exact .rdivR ih
  | interL1 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL1 ih
  | interL2 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂

/-- Forward embedding from `LEDwDeriv` into `LEwDeriv`. -/
theorem LEDwDeriv.toLEwDeriv {α : Type u} {H : Set (Sequent (ProdConstFreeFormula α))}
    {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α} (hd : LEDwDeriv H Φ B) :
    LEwDeriv (Sequent.map ProdConstFreeFormula.toConstFreeFormula '' H)
      (Φ.map ProdConstFreeFormula.toConstFreeFormula) B.toConstFreeFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toConstFreeFormula
  | cut _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | rdivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => simp only [List.map_append, List.map_cons] at ih; exact .rdivR ih
  | interL1 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL1 ih
  | interL2 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂

/-- Forward embedding from `LEDwuzDeriv` into `LEwuzDeriv`. -/
theorem LEDwuzDeriv.toLEwuzDeriv {α : Type u} {H : Set (Sequent (ProdFreeFormula α))}
    {Φ : List (ProdFreeFormula α)} {B : ProdFreeFormula α} (hd : LEDwuzDeriv H Φ B) :
    LEwuzDeriv (Sequent.map ProdFreeFormula.toFormula '' H)
      (Φ.map ProdFreeFormula.toFormula) B.toFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toFormula | oneR => exact .oneR
  | cut _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | rdivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => simp only [List.map_append, List.map_cons] at ih; exact .rdivR ih
  | interL1 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL1 ih
  | interL2 _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => simp only [List.map_append, List.map_cons]; exact .zeroL
  | oneL _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .oneL ih

/-- Forward embedding from `LEDwDeriv` into `LEwuzDeriv`. -/
theorem LEDwDeriv.toLEwuzDeriv {α : Type u} {H : Set (Sequent (ProdConstFreeFormula α))}
    {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α} (hd : LEDwDeriv H Φ B) :
    LEwuzDeriv (Sequent.map ProdConstFreeFormula.toFormula '' H)
      (Φ.map ProdConstFreeFormula.toFormula) B.toFormula := by
  have h := hd.toLEDwuzDeriv.toLEwuzDeriv
  have hEq : (Sequent.map ProdFreeFormula.toFormula ''
      (Sequent.map ProdConstFreeFormula.toProdFreeFormula '' H)) =
      (Sequent.map ProdConstFreeFormula.toFormula '' H) := by
    ext s; simp only [Set.mem_image, exists_exists_and_eq_and, Sequent.map_comp]
    exact exists_congr fun t => and_congr_right fun _ => by cases t; simp [Function.comp_def]
  rw [hEq] at h; simpa [List.map_map, Function.comp_def] using h

/-- Forward embedding from `LEDeriv` into `LEwuzDeriv`. -/
theorem LEDeriv.toLEwuzDeriv {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LEDeriv H Φ B) :
    LEwuzDeriv (Sequent.map LambekFormula.toFormula '' H)
      (Φ.map LambekFormula.toFormula) B.toFormula := by
  have h := hd.toLEwDeriv.toLEwuzDeriv
  have hEq : (Sequent.map ConstFreeFormula.toFormula ''
      (Sequent.map LambekFormula.toConstFreeFormula '' H)) =
      (Sequent.map LambekFormula.toFormula '' H) := by
    ext s; simp only [Set.mem_image, exists_exists_and_eq_and, Sequent.map_comp]
    exact exists_congr fun t => and_congr_right fun _ => by cases t; simp [Function.comp_def]
  rw [hEq] at h; simpa [List.map_map, Function.comp_def] using h

end Papers.arxiv_2210_00654
