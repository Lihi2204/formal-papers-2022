module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanobu Toyooka, Katsuhiko Sano, "Semantic
   Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic
   Propositional Logic", arXiv:2207.07416, https://arxiv.org/abs/2207.07416. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Definitions for Combined Classical and Intuitionistic Propositional Logic

This module defines the syntax, Kripke semantics, Hilbert systems `(\mathbf{C+J})^-` and
`\mathbf{C+J}`, and three-valued paraconsistent semantics from Masanobu Toyooka and Katsuhiko Sano,
*Semantic Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic
Propositional Logic* (`arXiv:2207.07416`, `main.tex`).

## Main definitions

- `Formula`: formulas in the combined language `\mathcal{L}` with falsum, conjunction,
  disjunction, intuitionistic implication `\to_i`, and classical implication `\to_c`.
- `Formula.ofClassical`, `Formula.ofIntuitionistic`: canonical embeddings of the classical
  fragment `\mathcal{L}_C` and intuitionistic fragment `\mathcal{L}_J` using
  `Cslib.Logic.PL.Proposition`.
- `Formula.IsPersistent`: persistent formulas `E` (`main.tex:174-180`).
- `KripkeModel`, `KripkeModel.Satisfies`, `SemanticConsequence`, `KripkeValid`,
  `SatisfiesHeredity`: Kripke semantics (Definitions `def:model1`, `def:model2`, `dfn:her`).
- `HilbertAxiom`, `ProvableMinus`, `ProvableCJ`, `ProvableCJWithoutMPI`: the Hilbert systems
  `(\mathbf{C+J})^-`, `\mathbf{C+J}`, and `\mathbf{C+J}` without `(MPI)` (`main.tex:182-229`).
- `ThreeValues`, `IsLPValuation`, `eval3Set`, `Entails3`, `Valid3`: the three-valued semantics
  based on Priest's logic of paradox (Definition `def:non`, `main.tex:252-268`), together with
  its correspondence `eval3Kleene` with `Cslib.Logic.Kleene.Value` (Remark `table:truth`,
  `tab:neg`, `main.tex:280-358`).
-/

public section

namespace Papers.arxiv_2207_07416

universe u v

/-! ### Syntax of `\mathcal{L}`, `\mathcal{L}_C`, and `\mathcal{L}_J` -/

/-- Formulas of the combined propositional language `\mathcal{L}` over a type `Atom` of
propositional variables (`main.tex:102-108`). -/
inductive Formula (Atom : Type u) : Type u where
  /-- Propositional variable `p \in \mathsf{Prop}`. -/
  | atom (p : Atom)
  /-- Falsum `\bot`. -/
  | falsum
  /-- Disjunction `A \lor B`. -/
  | or (A B : Formula Atom)
  /-- Conjunction `A \land B`. -/
  | and (A B : Formula Atom)
  /-- Intuitionistic implication `A \to_i B`. -/
  | impI (A B : Formula Atom)
  /-- Classical implication `A \to_c B`. -/
  | impC (A B : Formula Atom)
  deriving DecidableEq

namespace Formula

variable {Atom Atom' : Type*}

/-- Derived verum `\top := \bot \to_i \bot` (`main.tex:110`). -/
def verum : Formula Atom := .impI .falsum .falsum

/-- Derived classical negation `\neg_c A := A \to_c \bot` (`main.tex:110`). -/
def negC (A : Formula Atom) : Formula Atom := .impC A .falsum

/-- Derived intuitionistic negation `\neg_i A := A \to_i \bot` (`main.tex:110`). -/
def negI (A : Formula Atom) : Formula Atom := .impI A .falsum

/-- Equation lemma for `verum`. -/
theorem verum_eq : (verum : Formula Atom) = .impI .falsum .falsum := by rfl

/-- Equation lemma for `negC`. -/
theorem negC_eq (A : Formula Atom) : negC A = .impC A .falsum := by rfl

/-- Equation lemma for `negI`. -/
theorem negI_eq (A : Formula Atom) : negI A = .impI A .falsum := by rfl

/-- Uniform substitution `\sigma(A)` replacing each propositional variable `p` with `\sigma p`
(`main.tex:396-397`, `main.tex:447`). -/
def subst (σ : Atom → Formula Atom') : Formula Atom → Formula Atom'
  | .atom p => σ p
  | .falsum => .falsum
  | .or A B => .or (A.subst σ) (B.subst σ)
  | .and A B => .and (A.subst σ) (B.subst σ)
  | .impI A B => .impI (A.subst σ) (B.subst σ)
  | .impC A B => .impC (A.subst σ) (B.subst σ)

@[simp]
theorem subst_atom (σ : Atom → Formula Atom') (p : Atom) :
    (Formula.atom p).subst σ = σ p := by rfl

@[simp]
theorem subst_falsum (σ : Atom → Formula Atom') :
    (Formula.falsum : Formula Atom).subst σ = .falsum := by rfl

@[simp]
theorem subst_or (σ : Atom → Formula Atom') (A B : Formula Atom) :
    (A.or B).subst σ = (A.subst σ).or (B.subst σ) := by rfl

@[simp]
theorem subst_and (σ : Atom → Formula Atom') (A B : Formula Atom) :
    (A.and B).subst σ = (A.subst σ).and (B.subst σ) := by rfl

@[simp]
theorem subst_impI (σ : Atom → Formula Atom') (A B : Formula Atom) :
    (A.impI B).subst σ = (A.subst σ).impI (B.subst σ) := by rfl

@[simp]
theorem subst_impC (σ : Atom → Formula Atom') (A B : Formula Atom) :
    (A.impC B).subst σ = (A.subst σ).impC (B.subst σ) := by rfl

/-- Embedding of classical propositional formulas `\mathsf{Form}_C` (represented by
`Cslib.Logic.PL.Proposition`) into `\mathsf{Form}` by interpreting implication as `\to_c`
(`main.tex:102`, `main.tex:110`). -/
def ofClassical : Cslib.Logic.PL.Proposition Atom → Formula Atom
  | .atom p => .atom p
  | .falsum => .falsum
  | .and A B => .and (ofClassical A) (ofClassical B)
  | .or A B => .or (ofClassical A) (ofClassical B)
  | .imp A B => .impC (ofClassical A) (ofClassical B)

@[simp]
theorem ofClassical_atom (p : Atom) :
    ofClassical (.atom p : Cslib.Logic.PL.Proposition Atom) = .atom p := by rfl

@[simp]
theorem ofClassical_falsum :
    ofClassical (.falsum : Cslib.Logic.PL.Proposition Atom) = .falsum := by rfl

@[simp]
theorem ofClassical_and (A B : Cslib.Logic.PL.Proposition Atom) :
    ofClassical (.and A B) = .and (ofClassical A) (ofClassical B) := by rfl

@[simp]
theorem ofClassical_or (A B : Cslib.Logic.PL.Proposition Atom) :
    ofClassical (.or A B) = .or (ofClassical A) (ofClassical B) := by rfl

@[simp]
theorem ofClassical_imp (A B : Cslib.Logic.PL.Proposition Atom) :
    ofClassical (.imp A B) = .impC (ofClassical A) (ofClassical B) := by rfl

/-- `ofClassical` is injective on `Cslib.Logic.PL.Proposition Atom`. -/
theorem ofClassical_injective :
    Function.Injective (ofClassical : Cslib.Logic.PL.Proposition Atom → Formula Atom) := by
  intro A B h
  induction A generalizing B with
  | atom p =>
    cases B with
    | atom q =>
      simp only [ofClassical_atom, atom.injEq] at h
      exact congrArg Cslib.Logic.PL.Proposition.atom h
    | _ => simp only [ofClassical] at h; cases h
  | falsum =>
    cases B with
    | falsum => rfl
    | _ => simp only [ofClassical] at h; cases h
  | and A₁ A₂ ih₁ ih₂ =>
    cases B with
    | and B₁ B₂ =>
      simp only [ofClassical_and, and.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp only [ofClassical] at h; cases h
  | or A₁ A₂ ih₁ ih₂ =>
    cases B with
    | or B₁ B₂ =>
      simp only [ofClassical_or, or.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp only [ofClassical] at h; cases h
  | imp A₁ A₂ ih₁ ih₂ =>
    cases B with
    | imp B₁ B₂ =>
      simp only [ofClassical_imp, impC.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp only [ofClassical] at h; cases h

/-- Predicate characterizing formulas in the classical fragment `\mathsf{Form}_C` (formulas
without intuitionistic implication `\to_i`, `main.tex:102`, `main.tex:110`). -/
inductive IsClassical : Formula Atom → Prop where
  /-- Propositional variables belong to `\mathsf{Form}_C`. -/
  | atom (p : Atom) : IsClassical (.atom p)
  /-- Falsum belongs to `\mathsf{Form}_C`. -/
  | falsum : IsClassical .falsum
  /-- Conjunction preserves membership in `\mathsf{Form}_C`. -/
  | and {A B : Formula Atom} (hA : IsClassical A) (hB : IsClassical B) :
      IsClassical (.and A B)
  /-- Disjunction preserves membership in `\mathsf{Form}_C`. -/
  | or {A B : Formula Atom} (hA : IsClassical A) (hB : IsClassical B) :
      IsClassical (.or A B)
  /-- Classical implication preserves membership in `\mathsf{Form}_C`. -/
  | impC {A B : Formula Atom} (hA : IsClassical A) (hB : IsClassical B) :
      IsClassical (.impC A B)

/-- A formula lies in `\mathsf{Form}_C` iff it is the image of a
`Cslib.Logic.PL.Proposition Atom` under `ofClassical`. -/
theorem isClassical_iff_exists_ofClassical {A : Formula Atom} :
    A.IsClassical ↔ ∃ B : Cslib.Logic.PL.Proposition Atom, ofClassical B = A := by
  constructor
  · intro h
    induction h with
    | atom p => exact ⟨.atom p, rfl⟩
    | falsum => exact ⟨.falsum, rfl⟩
    | and _ _ ihA ihB =>
      rcases ihA with ⟨A', rfl⟩
      rcases ihB with ⟨B', rfl⟩
      exact ⟨.and A' B', rfl⟩
    | or _ _ ihA ihB =>
      rcases ihA with ⟨A', rfl⟩
      rcases ihB with ⟨B', rfl⟩
      exact ⟨.or A' B', rfl⟩
    | impC _ _ ihA ihB =>
      rcases ihA with ⟨A', rfl⟩
      rcases ihB with ⟨B', rfl⟩
      exact ⟨.imp A' B', rfl⟩
  · rintro ⟨B, rfl⟩
    induction B with
    | atom p => exact .atom p
    | falsum => exact .falsum
    | and _ _ ihA ihB => exact .and ihA ihB
    | or _ _ ihA ihB => exact .or ihA ihB
    | imp _ _ ihA ihB => exact .impC ihA ihB

/-- Embedding of intuitionistic propositional formulas `\mathsf{Form}_J` (represented by
`Cslib.Logic.PL.Proposition`) into `\mathsf{Form}` by interpreting implication as `\to_i`
(`main.tex:102`, `main.tex:110`). -/
def ofIntuitionistic : Cslib.Logic.PL.Proposition Atom → Formula Atom
  | .atom p => .atom p
  | .falsum => .falsum
  | .and A B => .and (ofIntuitionistic A) (ofIntuitionistic B)
  | .or A B => .or (ofIntuitionistic A) (ofIntuitionistic B)
  | .imp A B => .impI (ofIntuitionistic A) (ofIntuitionistic B)

@[simp]
theorem ofIntuitionistic_atom (p : Atom) :
    ofIntuitionistic (.atom p : Cslib.Logic.PL.Proposition Atom) = .atom p := by rfl

@[simp]
theorem ofIntuitionistic_falsum :
    ofIntuitionistic (.falsum : Cslib.Logic.PL.Proposition Atom) = .falsum := by rfl

@[simp]
theorem ofIntuitionistic_and (A B : Cslib.Logic.PL.Proposition Atom) :
    ofIntuitionistic (.and A B) = .and (ofIntuitionistic A) (ofIntuitionistic B) := by rfl

@[simp]
theorem ofIntuitionistic_or (A B : Cslib.Logic.PL.Proposition Atom) :
    ofIntuitionistic (.or A B) = .or (ofIntuitionistic A) (ofIntuitionistic B) := by rfl

@[simp]
theorem ofIntuitionistic_imp (A B : Cslib.Logic.PL.Proposition Atom) :
    ofIntuitionistic (.imp A B) = .impI (ofIntuitionistic A) (ofIntuitionistic B) := by rfl

/-- Predicate characterizing formulas in the intuitionistic fragment `\mathsf{Form}_J` (formulas
without classical implication `\to_c`, `main.tex:102`, `main.tex:110`). -/
inductive IsIntuitionistic : Formula Atom → Prop where
  /-- Propositional variables belong to `\mathsf{Form}_J`. -/
  | atom (p : Atom) : IsIntuitionistic (.atom p)
  /-- Falsum belongs to `\mathsf{Form}_J`. -/
  | falsum : IsIntuitionistic .falsum
  /-- Conjunction preserves membership in `\mathsf{Form}_J`. -/
  | and {A B : Formula Atom} (hA : IsIntuitionistic A) (hB : IsIntuitionistic B) :
      IsIntuitionistic (.and A B)
  /-- Disjunction preserves membership in `\mathsf{Form}_J`. -/
  | or {A B : Formula Atom} (hA : IsIntuitionistic A) (hB : IsIntuitionistic B) :
      IsIntuitionistic (.or A B)
  /-- Intuitionistic implication preserves membership in `\mathsf{Form}_J`. -/
  | impI {A B : Formula Atom} (hA : IsIntuitionistic A) (hB : IsIntuitionistic B) :
      IsIntuitionistic (.impI A B)

/-- A formula lies in `\mathsf{Form}_J` iff it is the image of a
`Cslib.Logic.PL.Proposition Atom` under `ofIntuitionistic`. -/
theorem isIntuitionistic_iff_exists_ofIntuitionistic {A : Formula Atom} :
    A.IsIntuitionistic ↔ ∃ B : Cslib.Logic.PL.Proposition Atom, ofIntuitionistic B = A := by
  constructor
  · intro h
    induction h with
    | atom p => exact ⟨.atom p, rfl⟩
    | falsum => exact ⟨.falsum, rfl⟩
    | and _ _ ihA ihB =>
      rcases ihA with ⟨A', rfl⟩
      rcases ihB with ⟨B', rfl⟩
      exact ⟨.and A' B', rfl⟩
    | or _ _ ihA ihB =>
      rcases ihA with ⟨A', rfl⟩
      rcases ihB with ⟨B', rfl⟩
      exact ⟨.or A' B', rfl⟩
    | impI _ _ ihA ihB =>
      rcases ihA with ⟨A', rfl⟩
      rcases ihB with ⟨B', rfl⟩
      exact ⟨.imp A' B', rfl⟩
  · rintro ⟨B, rfl⟩
    induction B with
    | atom p => exact .atom p
    | falsum => exact .falsum
    | and _ _ ihA ihB => exact .and ihA ihB
    | or _ _ ihA ihB => exact .or ihA ihB
    | imp _ _ ihA ihB => exact .impI ihA ihB

/-- Persistent formulas `E ::= \bot \mid p \mid A \to_i B \mid E \land E \mid E \lor E`
(matching Footnote 1 at `main.tex:179-180` rather than the `A \to_i A` typo at `main.tex:176`). -/
inductive IsPersistent : Formula Atom → Prop where
  /-- Falsum is persistent. -/
  | falsum : IsPersistent .falsum
  /-- Every propositional variable is persistent. -/
  | atom (p : Atom) : IsPersistent (.atom p)
  /-- Every intuitionistic implication `A \to_i B` is persistent (for arbitrary `A, B`). -/
  | impI (A B : Formula Atom) : IsPersistent (.impI A B)
  /-- Conjunction of persistent formulas is persistent. -/
  | and {A B : Formula Atom} (hA : IsPersistent A) (hB : IsPersistent B) :
      IsPersistent (.and A B)
  /-- Disjunction of persistent formulas is persistent. -/
  | or {A B : Formula Atom} (hA : IsPersistent A) (hB : IsPersistent B) :
      IsPersistent (.or A B)

/-- Footnote (`main.tex:179-180`): every formula of `\mathcal{L}_J` is persistent. -/
theorem isPersistent_ofIntuitionistic (A : Cslib.Logic.PL.Proposition Atom) :
    (ofIntuitionistic A).IsPersistent := by
  induction A with
  | atom p => exact .atom p
  | falsum => exact .falsum
  | and _ _ ihA ihB => exact .and ihA ihB
  | or _ _ ihA ihB => exact .or ihA ihB
  | imp A B _ _ => exact .impI (ofIntuitionistic A) (ofIntuitionistic B)

/-- Every formula satisfying `IsIntuitionistic` is persistent (`main.tex:179-180`). -/
theorem isPersistent_of_isIntuitionistic {A : Formula Atom} (hA : A.IsIntuitionistic) :
    A.IsPersistent := by
  rcases isIntuitionistic_iff_exists_ofIntuitionistic.mp hA with ⟨B, rfl⟩
  exact isPersistent_ofIntuitionistic B

/-- Formulas built from propositional variables using only the logic-of-paradox connectives
`\{\land, \lor, \neg_c\}` (`main.tex:353-355`). -/
inductive IsLPFragment : Formula Atom → Prop where
  /-- Propositional variables belong to the `\{\land, \lor, \neg_c\}` fragment. -/
  | atom (p : Atom) : IsLPFragment (.atom p)
  /-- Conjunction preserves membership in the `\{\land, \lor, \neg_c\}` fragment. -/
  | and {A B : Formula Atom} (hA : IsLPFragment A) (hB : IsLPFragment B) :
      IsLPFragment (.and A B)
  /-- Disjunction preserves membership in the `\{\land, \lor, \neg_c\}` fragment. -/
  | or {A B : Formula Atom} (hA : IsLPFragment A) (hB : IsLPFragment B) :
      IsLPFragment (.or A B)
  /-- Classical (De Morgan) negation preserves membership in the `\{\land, \lor, \neg_c\}`
  fragment. -/
  | negC {A : Formula Atom} (hA : IsLPFragment A) :
      IsLPFragment (negC A)

end Formula

/-! ### Classical Tautologies via `Cslib.Logic.PL.Proposition` -/

/-- A classical formula `A : Cslib.Logic.PL.Proposition Atom` is a classical tautology if it
evaluates to `true` under every two-valued Boolean valuation `v : Atom → Bool`, using
`Cslib.Logic.PL.Proposition.eval` (`main.tex:196`, `main.tex:377-378`). -/
def IsClassicalTautology {Atom : Type*} (A : Cslib.Logic.PL.Proposition Atom) : Prop :=
  ∀ v : Atom → Bool, A.eval v = true

/-- Unfolding characterization of `IsClassicalTautology`. -/
theorem isClassicalTautology_iff {Atom : Type*} {A : Cslib.Logic.PL.Proposition Atom} :
    IsClassicalTautology A ↔ ∀ v : Atom → Bool, A.eval v = true := by rfl

/-- Equivalence between Boolean-valued and `Prop`-valued classical tautology characterizations. -/
theorem isClassicalTautology_iff_forall_prop {Atom : Type*}
    {A : Cslib.Logic.PL.Proposition Atom} :
    IsClassicalTautology A ↔ ∀ v : Atom → Prop, A.eval v := by
  constructor
  · intro h v
    exact Cslib.Logic.PL.Proposition.eval_prop_of_forall_eval_bool A h v
  · intro h w
    have hv := h (fun p ↦ w p = true)
    have hdec : (fun p ↦ decide (w p = true)) = w := by
      funext p
      cases w p <;> rfl
    have heq := (Cslib.Logic.PL.Proposition.eval_prop_iff_eval_bool
      (v := fun p ↦ w p = true) A).mp hv
    rw [hdec] at heq
    exact heq

/-- The list of propositional variables occurring in a `Cslib.Logic.PL.Proposition`. -/
private def propAtoms {Atom : Type*} : Cslib.Logic.PL.Proposition Atom → List Atom
  | .atom p => [p]
  | .falsum => []
  | .and A B => propAtoms A ++ propAtoms B
  | .or A B => propAtoms A ++ propAtoms B
  | .imp A B => propAtoms A ++ propAtoms B

/-- Relabeling variables along a function `f : β → γ`. -/
private def mapAtoms {β γ : Type*} (f : β → γ) :
    Cslib.Logic.PL.Proposition β → Cslib.Logic.PL.Proposition γ
  | .atom p => .atom (f p)
  | .falsum => .falsum
  | .and A B => .and (mapAtoms f A) (mapAtoms f B)
  | .or A B => .or (mapAtoms f A) (mapAtoms f B)
  | .imp A B => .imp (mapAtoms f A) (mapAtoms f B)

private theorem eval_mapAtoms_bool {β γ : Type*} (f : β → γ)
    (A : Cslib.Logic.PL.Proposition β) (w : γ → Bool) :
    (mapAtoms f A).eval w = A.eval (w ∘ f) := by
  induction A with
  | atom p => rfl
  | falsum => rfl
  | and _ _ ihA ihB =>
    simp only [mapAtoms, Cslib.Logic.PL.Proposition.eval_and_bool, ihA, ihB]
  | or _ _ ihA ihB =>
    simp only [mapAtoms, Cslib.Logic.PL.Proposition.eval_or_bool, ihA, ihB]
  | imp _ _ ihA ihB =>
    simp only [mapAtoms, Cslib.Logic.PL.Proposition.eval_imp_bool, ihA, ihB]

private theorem subst_ofClassical_eq_of_eq_on_propAtoms {β Atom : Type*}
    {σ₁ σ₂ : β → Formula Atom} (A : Cslib.Logic.PL.Proposition β)
    (h : ∀ p ∈ propAtoms A, σ₁ p = σ₂ p) :
    (Formula.ofClassical A).subst σ₁ = (Formula.ofClassical A).subst σ₂ := by
  induction A with
  | atom p => exact h p (List.mem_singleton_self p)
  | falsum => rfl
  | and A₁ A₂ ih₁ ih₂ =>
    simp only [Formula.ofClassical_and, Formula.subst_and]
    rw [ih₁ (fun p hp ↦ h p (List.mem_append_left _ hp)),
      ih₂ (fun p hp ↦ h p (List.mem_append_right _ hp))]
  | or A₁ A₂ ih₁ ih₂ =>
    simp only [Formula.ofClassical_or, Formula.subst_or]
    rw [ih₁ (fun p hp ↦ h p (List.mem_append_left _ hp)),
      ih₂ (fun p hp ↦ h p (List.mem_append_right _ hp))]
  | imp A₁ A₂ ih₁ ih₂ =>
    simp only [Formula.ofClassical_imp, Formula.subst_impC]
    rw [ih₁ (fun p hp ↦ h p (List.mem_append_left _ hp)),
      ih₂ (fun p hp ↦ h p (List.mem_append_right _ hp))]

private theorem subst_ofClassical_mapAtoms {β γ Atom : Type*} (f : β → γ)
    (σ : γ → Formula Atom) (A : Cslib.Logic.PL.Proposition β) :
    (Formula.ofClassical (mapAtoms f A)).subst σ = (Formula.ofClassical A).subst (σ ∘ f) := by
  induction A with
  | atom p => rfl
  | falsum => rfl
  | and _ _ ihA ihB =>
    simp only [mapAtoms, Formula.ofClassical_and, Formula.subst_and, ihA, ihB]
  | or _ _ ihA ihB =>
    simp only [mapAtoms, Formula.ofClassical_or, Formula.subst_or, ihA, ihB]
  | imp _ _ ihA ihB =>
    simp only [mapAtoms, Formula.ofClassical_imp, Formula.subst_impC, ihA, ihB]

/-! ### Kripke Models and Semantics (Definitions `def:model1`, `def:model2`, `dfn:her`) -/

/-- Definition 1 (`def:model1`, `main.tex:113-121`): an intuitionistic Kripke model `M = (W, R, V)`
with a non-empty carrier `W`, a preorder `rel`, and a hereditary atomic valuation `val`. -/
@[ext]
structure KripkeModel (W : Type v) (Atom : Type u) where
  /-- The set `W` of possible worlds is non-empty. -/
  nonempty : Nonempty W
  /-- The accessibility relation `R` on `W`. -/
  rel : W → W → Prop
  /-- Reflexivity of `R`. -/
  rel_refl : ∀ w, rel w w
  /-- Transitivity of `R`. -/
  rel_trans : ∀ ⦃w v u⦄, rel w v → rel v u → rel w u
  /-- Atomic valuation `V : \mathsf{Prop} \to \mathcal{P}(W)`. -/
  val : Atom → Set W
  /-- Heredity condition on atomic valuations: `w \in V(p)` and `w R v` imply `v \in V(p)`. -/
  heredity : ∀ p ⦃w v⦄, w ∈ val p → rel w v → v ∈ val p

namespace KripkeModel

variable {W : Type v} {Atom : Type u}

/-- Definition 2 (`def:model2`, `main.tex:122-135`): the Kripke satisfaction relation
`w \models_M A` for formulas in `\mathcal{L}`. -/
def Satisfies (M : KripkeModel W Atom) : W → Formula Atom → Prop
  | w, .atom p => w ∈ M.val p
  | _, .falsum => False
  | w, .and A B => M.Satisfies w A ∧ M.Satisfies w B
  | w, .or A B => M.Satisfies w A ∨ M.Satisfies w B
  | w, .impI A B => ∀ v, M.rel w v → M.Satisfies v A → M.Satisfies v B
  | w, .impC A B => M.Satisfies w A → M.Satisfies w B

@[simp]
theorem satisfies_atom_iff (M : KripkeModel W Atom) (w : W) (p : Atom) :
    M.Satisfies w (.atom p) ↔ w ∈ M.val p := by rfl

@[simp]
theorem not_satisfies_falsum (M : KripkeModel W Atom) (w : W) :
    ¬ M.Satisfies w .falsum := by intro h; exact h

theorem satisfies_and_iff (M : KripkeModel W Atom) (w : W) (A B : Formula Atom) :
    M.Satisfies w (.and A B) ↔ M.Satisfies w A ∧ M.Satisfies w B := by rfl

theorem satisfies_or_iff (M : KripkeModel W Atom) (w : W) (A B : Formula Atom) :
    M.Satisfies w (.or A B) ↔ M.Satisfies w A ∨ M.Satisfies w B := by rfl

theorem satisfies_impI_iff (M : KripkeModel W Atom) (w : W) (A B : Formula Atom) :
    M.Satisfies w (.impI A B) ↔ ∀ v, M.rel w v → M.Satisfies v A → M.Satisfies v B := by rfl

theorem satisfies_impC_iff (M : KripkeModel W Atom) (w : W) (A B : Formula Atom) :
    M.Satisfies w (.impC A B) ↔ (M.Satisfies w A → M.Satisfies w B) := by rfl

/-- Derived satisfaction clause for `\top := \bot \to_i \bot`. -/
@[simp]
theorem satisfies_verum (M : KripkeModel W Atom) (w : W) :
    M.Satisfies w .verum := by
  intro _ _ h
  exact h

/-- Derived satisfaction clause for classical negation `w \models_M \neg_c A \iff w \not\models_M A`
(`main.tex:141-147`). -/
@[simp]
theorem satisfies_negC_iff (M : KripkeModel W Atom) (w : W) (A : Formula Atom) :
    M.Satisfies w (Formula.negC A) ↔ ¬ M.Satisfies w A := by rfl

/-- Derived satisfaction clause for intuitionistic negation
`w \models_M \neg_i A \iff \forall v, w R v \to v \not\models_M A` (`main.tex:141-147`). -/
theorem satisfies_negI_iff (M : KripkeModel W Atom) (w : W) (A : Formula Atom) :
    M.Satisfies w (Formula.negI A) ↔ ∀ v, M.rel w v → ¬ M.Satisfies v A := by rfl

end KripkeModel

/-- Semantic consequence `\Gamma \models A` in Kripke semantics (`main.tex:136-137`): for every
Kripke model `M` (over a universe-`v` carrier `W`) and world `w : W`, if `w \models_M C` for all
`C \in \Gamma`, then `w \models_M A`. -/
def SemanticConsequence {Atom : Type u} (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ (W : Type v) (M : KripkeModel W Atom) (w : W),
    (∀ C ∈ Γ, M.Satisfies w C) → M.Satisfies w A

/-- Unfolding characterization of `SemanticConsequence`. -/
theorem semanticConsequence_iff {Atom : Type u} {Γ : Set (Formula Atom)} {A : Formula Atom} :
    SemanticConsequence.{u, v} Γ A ↔
      ∀ (W : Type v) (M : KripkeModel W Atom) (w : W),
        (∀ C ∈ Γ, M.Satisfies w C) → M.Satisfies w A := by rfl

/-- Validity in Kripke semantics (`main.tex:138`): `A` is valid iff `\emptyset \models A`. -/
def KripkeValid {Atom : Type u} (A : Formula Atom) : Prop :=
  SemanticConsequence.{u, v} ∅ A

/-- Unfolding characterization of `KripkeValid`. -/
theorem kripkeValid_iff {Atom : Type u} {A : Formula Atom} :
    KripkeValid.{u, v} A ↔
      ∀ (W : Type v) (M : KripkeModel W Atom) (w : W), M.Satisfies w A := by
  constructor
  · intro h W M w
    exact h W M w (fun _ hmem ↦ False.elim hmem)
  · intro h W M w _
    exact h W M w

/-- Definition 1 (`dfn:her`, `main.tex:151-154`, sharing the `prop` counter): a formula `A`
satisfies heredity iff for every Kripke model `M` and worlds `w, v`, `w R v` and `w \models_M A`
jointly imply `v \models_M A`. -/
def SatisfiesHeredity {Atom : Type u} (A : Formula Atom) : Prop :=
  ∀ (W : Type v) (M : KripkeModel W Atom) (w v : W),
    M.rel w v → M.Satisfies w A → M.Satisfies v A

/-- Unfolding characterization of `SatisfiesHeredity`. -/
theorem satisfiesHeredity_iff {Atom : Type u} {A : Formula Atom} :
    SatisfiesHeredity.{u, v} A ↔
      ∀ (W : Type v) (M : KripkeModel W Atom) (w v : W),
        M.rel w v → M.Satisfies w A → M.Satisfies v A := by rfl

/-! ### Hilbert Systems `(\mathbf{C+J})^-` and `\mathbf{C+J}` (Table `table:minus`) -/

/-- The axioms shared by Hilbert systems `(\mathbf{C+J})^-` and `\mathbf{C+J}`
(`main.tex:182-208`, Table `table:minus`): `(CL)`, `(CK)`, `(ID)`, `(CMP)`, and `(PER)`.

In `(CL)`, allowing an arbitrary variable type `β : Type u` captures all substitution instances of
classical tautologies of arbitrary arity even when `Atom` is finite; `exists_same_atom_cl_instance`
proves that for every infinite `Atom` (such as `\mathsf{Prop} \cong \mathbb{N}`), this coincides
exactly with same-type substitutions `\sigma : Atom → Formula Atom`. -/
inductive HilbertAxiom {Atom : Type u} : Formula Atom → Prop where
  /-- `(CL)`: all substitution instances of classical tautologies (`main.tex:196`, `447`). -/
  | cl {β : Type u} (A' : Cslib.Logic.PL.Proposition β) (σ : β → Formula Atom)
      (h : IsClassicalTautology A') :
      HilbertAxiom ((Formula.ofClassical A').subst σ)
  /-- `(CK)`: `(A \to_i (B \to_c C)) \to_c ((A \to_i B) \to_c (A \to_i C))` (`main.tex:197`). -/
  | ck (A B C : Formula Atom) :
      HilbertAxiom (.impC (.impI A (.impC B C)) (.impC (.impI A B) (.impI A C)))
  /-- `(ID)`: `A \to_i A` (`main.tex:197`). -/
  | id (A : Formula Atom) :
      HilbertAxiom (.impI A A)
  /-- `(CMP)`: `(A \to_i B) \to_c (A \to_c B)` (`main.tex:198`). -/
  | cmp (A B : Formula Atom) :
      HilbertAxiom (.impC (.impI A B) (.impC A B))
  /-- `(PER)`: `A \to_c (B \to_i A)` for persistent `A` (`main.tex:199-200`). -/
  | per {A : Formula Atom} (B : Formula Atom) (hA : A.IsPersistent) :
      HilbertAxiom (.impC A (.impI B A))

/-- When `Atom` is infinite (matching `\mathsf{Prop}` in `main.tex:102`), every classical
tautology instance over an arbitrary `β : Type u` equals a same-type substitution instance
`\sigma(A')` with `A' : Cslib.Logic.PL.Proposition Atom` and `\sigma : Atom → Formula Atom`
(`main.tex:447`). -/
theorem exists_same_atom_cl_instance {Atom β : Type u} [Infinite Atom]
    (A' : Cslib.Logic.PL.Proposition β) (σ : β → Formula Atom)
    (h : IsClassicalTautology A') :
    ∃ (B' : Cslib.Logic.PL.Proposition Atom) (τ : Atom → Formula Atom),
      IsClassicalTautology B' ∧
      (Formula.ofClassical B').subst τ = (Formula.ofClassical A').subst σ := by
  classical
  let l : List β := propAtoms A'
  let f : β → Atom := fun p ↦ Infinite.natEmbedding Atom (l.idxOf p)
  have hf_inj : ∀ p₁ ∈ l, ∀ p₂ ∈ l, f p₁ = f p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hidx : l.idxOf p₁ = l.idxOf p₂ := (Infinite.natEmbedding Atom).injective heq
    have hlt₁ : l.idxOf p₁ < l.length := List.idxOf_lt_length_of_mem hp₁
    have hlt₂ : l.idxOf p₂ < l.length := List.idxOf_lt_length_of_mem hp₂
    have hget₁ : l[l.idxOf p₁]'hlt₁ = p₁ := List.getElem_idxOf hlt₁
    have hget₂ : l[l.idxOf p₂]'hlt₂ = p₂ := List.getElem_idxOf hlt₂
    rw [← hget₁, ← hget₂]
    simp only [hidx]
  let τ : Atom → Formula Atom := fun a ↦
    if ha : ∃ p ∈ l, f p = a then σ ha.choose else .falsum
  refine ⟨mapAtoms f A', τ, ?_, ?_⟩
  · intro w
    rw [eval_mapAtoms_bool]
    exact h (w ∘ f)
  · rw [subst_ofClassical_mapAtoms]
    refine subst_ofClassical_eq_of_eq_on_propAtoms A' (fun p hp ↦ ?_)
    have hex : ∃ q ∈ l, f q = f p := ⟨p, hp, rfl⟩
    simp only [Function.comp_apply, τ, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    have hpeq : hex.choose = p := hf_inj hex.choose hspec.1 p hp hspec.2
    rw [hpeq]

/-- Hilbert system `(\mathbf{C+J})^-` (`main.tex:182-203`, Table `table:minus`): axioms `(CL)`,
`(CK)`, `(ID)`, `(CMP)`, `(PER)` and rules `(MPI)` and `(RCN)`. -/
inductive ProvableMinus {Atom : Type u} : Formula Atom → Prop where
  /-- Every axiom of `(\mathbf{C+J})^-` is provable. -/
  | ax {A : Formula Atom} (h : HilbertAxiom A) : ProvableMinus A
  /-- `(MPI)`: from `A` and `A \to_i B`, infer `B` (`main.tex:201`). -/
  | mpi {A B : Formula Atom} (hA : ProvableMinus A) (hAB : ProvableMinus (.impI A B)) :
      ProvableMinus B
  /-- `(RCN)`: from `A`, infer `B \to_i A` (`main.tex:202`). -/
  | rcn {A : Formula Atom} (B : Formula Atom) (hA : ProvableMinus A) :
      ProvableMinus (.impI B A)

/-- Hilbert system `\mathbf{C+J}` (`main.tex:185`, `204-207`, Table `table:minus`): all axioms and
rules of `(\mathbf{C+J})^-` together with classical modus ponens `(MPC)`. -/
inductive ProvableCJ {Atom : Type u} : Formula Atom → Prop where
  /-- Every axiom of `\mathbf{C+J}` is provable. -/
  | ax {A : Formula Atom} (h : HilbertAxiom A) : ProvableCJ A
  /-- `(MPI)`: from `A` and `A \to_i B`, infer `B`. -/
  | mpi {A B : Formula Atom} (hA : ProvableCJ A) (hAB : ProvableCJ (.impI A B)) :
      ProvableCJ B
  /-- `(RCN)`: from `A`, infer `B \to_i A`. -/
  | rcn {A : Formula Atom} (B : Formula Atom) (hA : ProvableCJ A) :
      ProvableCJ (.impI B A)
  /-- `(MPC)`: from `A` and `A \to_c B`, infer `B` (`main.tex:206`). -/
  | mpc {A B : Formula Atom} (hA : ProvableCJ A) (hAB : ProvableCJ (.impC A B)) :
      ProvableCJ B

/-- Hilbert system obtained by dropping `(MPI)` from `\mathbf{C+J}` (`main.tex:221-232`): axioms
`(CL)`, `(CK)`, `(ID)`, `(CMP)`, `(PER)` and rules `(RCN)` and `(MPC)`. -/
inductive ProvableCJWithoutMPI {Atom : Type u} : Formula Atom → Prop where
  /-- Every axiom of `\mathbf{C+J}` is provable. -/
  | ax {A : Formula Atom} (h : HilbertAxiom A) : ProvableCJWithoutMPI A
  /-- `(RCN)`: from `A`, infer `B \to_i A`. -/
  | rcn {A : Formula Atom} (B : Formula Atom) (hA : ProvableCJWithoutMPI A) :
      ProvableCJWithoutMPI (.impI B A)
  /-- `(MPC)`: from `A` and `A \to_c B`, infer `B`. -/
  | mpc {A B : Formula Atom} (hA : ProvableCJWithoutMPI A)
      (hAB : ProvableCJWithoutMPI (.impC A B)) :
      ProvableCJWithoutMPI B

/-! ### Three-Valued Paraconsistent Semantics (Definition `def:non`, `main.tex:252-358`) -/

private theorem fin2_zero_ne_one : (0 : Fin 2) ≠ (1 : Fin 2) := by decide

private theorem fin2_one_ne_zero : (1 : Fin 2) ≠ (0 : Fin 2) := by decide

/-- The three non-empty truth-value sets `\{\{0\}, \{0, 1\}, \{1\}\} \subseteq \mathcal{P}(\{0,1\})`
used in Definition `def:non` (`main.tex:254`). -/
def ThreeValues : Set (Set (Fin 2)) :=
  {({(0 : Fin 2)} : Set (Fin 2)), {0, 1}, {1}}

/-- A subset `s : Set (Fin 2)` belongs to `ThreeValues` iff `1 \in s` or `0 \in s`. -/
theorem mem_threeValues_iff {s : Set (Fin 2)} :
    s ∈ ThreeValues ↔ (1 : Fin 2) ∈ s ∨ (0 : Fin 2) ∈ s := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Set.mem_singleton (0 : Fin 2))
    · exact Or.inl (Set.mem_insert_of_mem (0 : Fin 2) (Set.mem_singleton (1 : Fin 2)))
    · exact Or.inl (Set.mem_singleton (1 : Fin 2))
  · intro h
    classical
    by_cases h1 : (1 : Fin 2) ∈ s <;> by_cases h0 : (0 : Fin 2) ∈ s
    · right; left
      ext x; fin_cases x
      · simp only [Fin.zero_eta, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
        exact h0
      · simp only [Fin.mk_one, Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]
        exact h1
    · right; right
      ext x; fin_cases x
      · simp only [Fin.zero_eta, Set.mem_singleton_iff, fin2_zero_ne_one, iff_false]
        exact h0
      · simp only [Fin.mk_one, Set.mem_singleton_iff, iff_true]
        exact h1
    · left
      ext x; fin_cases x
      · simp only [Fin.zero_eta, Set.mem_singleton_iff, iff_true]
        exact h0
      · simp only [Fin.mk_one, Set.mem_singleton_iff, fin2_one_ne_zero, iff_false]
        exact h1
    · rcases h with h | h
      · exact False.elim (h1 h)
      · exact False.elim (h0 h)

/-- A three-valued valuation `v : \mathsf{Prop} \to \{\{0\}, \{0, 1\}, \{1\}\}`
(Definition `def:non`, `main.tex:254`). -/
def IsLPValuation {Atom : Type u} (v : Atom → Set (Fin 2)) : Prop :=
  ∀ p : Atom, v p ∈ ThreeValues

/-- Unfolding characterization of `IsLPValuation`. -/
theorem isLPValuation_iff {Atom : Type u} {v : Atom → Set (Fin 2)} :
    IsLPValuation v ↔ ∀ p : Atom, v p ∈ ThreeValues := by rfl

/-- Auxiliary truth (`1 \in \overline{v}(A)`) and falsity (`0 \in \overline{v}(A)`) clauses of
Definition `def:non` (`main.tex:256-265`). -/
private def eval3Pair {Atom : Type u} (v : Atom → Set (Fin 2)) : Formula Atom → Prop × Prop
  | .atom p => ((1 : Fin 2) ∈ v p, (0 : Fin 2) ∈ v p)
  | .falsum => (False, True)
  | .and A B =>
    let pA := eval3Pair v A
    let pB := eval3Pair v B
    (pA.1 ∧ pB.1, pA.2 ∨ pB.2)
  | .or A B =>
    let pA := eval3Pair v A
    let pB := eval3Pair v B
    (pA.1 ∨ pB.1, pA.2 ∧ pB.2)
  | .impC A B =>
    let pA := eval3Pair v A
    let pB := eval3Pair v B
    (pA.2 ∨ pB.1, pA.1 ∧ pB.2)
  | .impI A B =>
    let pA := eval3Pair v A
    let pB := eval3Pair v B
    (¬ pA.1 ∨ pB.1, pA.1 ∧ pB.2)

/-- Extended three-valued valuation `\overline{v} : \mathsf{Form} \to \mathcal{P}(\{0, 1\})`
satisfying the clauses of Definition `def:non` (`main.tex:254-266`). -/
def eval3Set {Atom : Type u} (v : Atom → Set (Fin 2)) (A : Formula Atom) : Set (Fin 2) :=
  {x : Fin 2 | (x = 1 ∧ (eval3Pair v A).1) ∨ (x = 0 ∧ (eval3Pair v A).2)}

private theorem mem_one_eval3Set_iff_fst {Atom : Type u} (v : Atom → Set (Fin 2))
    (A : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v A ↔ (eval3Pair v A).1 := by
  simp only [eval3Set, Set.mem_ofPred_eq, true_and, fin2_one_ne_zero, false_and, or_false]

private theorem mem_zero_eval3Set_iff_snd {Atom : Type u} (v : Atom → Set (Fin 2))
    (A : Formula Atom) :
    (0 : Fin 2) ∈ eval3Set v A ↔ (eval3Pair v A).2 := by
  simp only [eval3Set, Set.mem_ofPred_eq, fin2_zero_ne_one, false_and, true_and, false_or]

section Eval3Clauses

variable {Atom : Type u} (v : Atom → Set (Fin 2))

@[simp]
theorem eval3Set_atom (p : Atom) : eval3Set v (.atom p) = v p := by
  ext x; fin_cases x
  · exact mem_zero_eval3Set_iff_snd v (.atom p)
  · exact mem_one_eval3Set_iff_fst v (.atom p)

theorem mem_one_eval3Set_atom_iff (p : Atom) :
    (1 : Fin 2) ∈ eval3Set v (.atom p) ↔ (1 : Fin 2) ∈ v p :=
  mem_one_eval3Set_iff_fst v (.atom p)

theorem mem_zero_eval3Set_atom_iff (p : Atom) :
    (0 : Fin 2) ∈ eval3Set v (.atom p) ↔ (0 : Fin 2) ∈ v p :=
  mem_zero_eval3Set_iff_snd v (.atom p)

theorem not_mem_one_eval3Set_falsum : (1 : Fin 2) ∉ eval3Set v .falsum := by
  rw [mem_one_eval3Set_iff_fst]
  exact id

theorem mem_zero_eval3Set_falsum : (0 : Fin 2) ∈ eval3Set v .falsum := by
  rw [mem_zero_eval3Set_iff_snd]
  trivial

@[simp]
theorem eval3Set_falsum : eval3Set v .falsum = {(0 : Fin 2)} := by
  ext x; fin_cases x
  · simp only [Fin.zero_eta, mem_zero_eval3Set_falsum, Set.mem_singleton_iff]
  · simp only [Fin.mk_one, not_mem_one_eval3Set_falsum, Set.mem_singleton_iff, fin2_one_ne_zero]

theorem mem_one_eval3Set_and_iff (A B : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v (.and A B) ↔
      (1 : Fin 2) ∈ eval3Set v A ∧ (1 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_one_eval3Set_iff_fst, eval3Pair]

theorem mem_zero_eval3Set_and_iff (A B : Formula Atom) :
    (0 : Fin 2) ∈ eval3Set v (.and A B) ↔
      (0 : Fin 2) ∈ eval3Set v A ∨ (0 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_zero_eval3Set_iff_snd, eval3Pair]

theorem mem_one_eval3Set_or_iff (A B : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v (.or A B) ↔
      (1 : Fin 2) ∈ eval3Set v A ∨ (1 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_one_eval3Set_iff_fst, eval3Pair]

theorem mem_zero_eval3Set_or_iff (A B : Formula Atom) :
    (0 : Fin 2) ∈ eval3Set v (.or A B) ↔
      (0 : Fin 2) ∈ eval3Set v A ∧ (0 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_zero_eval3Set_iff_snd, eval3Pair]

theorem mem_one_eval3Set_impC_iff (A B : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v (.impC A B) ↔
      (0 : Fin 2) ∈ eval3Set v A ∨ (1 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_one_eval3Set_iff_fst, mem_zero_eval3Set_iff_snd, eval3Pair]

theorem mem_zero_eval3Set_impC_iff (A B : Formula Atom) :
    (0 : Fin 2) ∈ eval3Set v (.impC A B) ↔
      (1 : Fin 2) ∈ eval3Set v A ∧ (0 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_one_eval3Set_iff_fst, mem_zero_eval3Set_iff_snd, eval3Pair]

theorem mem_one_eval3Set_impI_iff (A B : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v (.impI A B) ↔
      (1 : Fin 2) ∉ eval3Set v A ∨ (1 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_one_eval3Set_iff_fst, eval3Pair]

theorem mem_zero_eval3Set_impI_iff (A B : Formula Atom) :
    (0 : Fin 2) ∈ eval3Set v (.impI A B) ↔
      (1 : Fin 2) ∈ eval3Set v A ∧ (0 : Fin 2) ∈ eval3Set v B := by
  simp only [mem_one_eval3Set_iff_fst, mem_zero_eval3Set_iff_snd, eval3Pair]

/-- Derived clause `1 \in \overline{v}(\neg_c A) \iff 0 \in \overline{v}(A)` (`main.tex:326`). -/
@[simp]
theorem mem_one_eval3Set_negC_iff (A : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v (Formula.negC A) ↔ (0 : Fin 2) ∈ eval3Set v A := by
  rw [Formula.negC_eq, mem_one_eval3Set_impC_iff]
  simp only [not_mem_one_eval3Set_falsum, or_false]

/-- Derived clause `0 \in \overline{v}(\neg_c A) \iff 1 \in \overline{v}(A)` (`main.tex:327`). -/
@[simp]
theorem mem_zero_eval3Set_negC_iff (A : Formula Atom) :
    (0 : Fin 2) ∈ eval3Set v (Formula.negC A) ↔ (1 : Fin 2) ∈ eval3Set v A := by
  rw [Formula.negC_eq, mem_zero_eval3Set_impC_iff]
  simp only [mem_zero_eval3Set_falsum, and_true]

/-- Derived clause `1 \in \overline{v}(\neg_i A) \iff 1 \notin \overline{v}(A)` (`main.tex:328`). -/
@[simp]
theorem mem_one_eval3Set_negI_iff (A : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v (Formula.negI A) ↔ (1 : Fin 2) ∉ eval3Set v A := by
  rw [Formula.negI_eq, mem_one_eval3Set_impI_iff]
  simp only [not_mem_one_eval3Set_falsum, or_false]

/-- Derived clause `0 \in \overline{v}(\neg_i A) \iff 1 \in \overline{v}(A)` (`main.tex:329`). -/
@[simp]
theorem mem_zero_eval3Set_negI_iff (A : Formula Atom) :
    (0 : Fin 2) ∈ eval3Set v (Formula.negI A) ↔ (1 : Fin 2) ∈ eval3Set v A := by
  rw [Formula.negI_eq, mem_zero_eval3Set_impI_iff]
  simp only [mem_zero_eval3Set_falsum, and_true]

/-- Uniqueness of the extension `\overline{v}` in Definition `def:non` (`main.tex:254-266`):
any function `f : Formula Atom → Set (Fin 2)` agreeing with `v` on atoms and satisfying all ten
clauses of Definition `def:non` coincides with `eval3Set v`. -/
theorem eval3Set_unique (f : Formula Atom → Set (Fin 2))
    (hatom : ∀ p, f (.atom p) = v p)
    (hfalsum1 : (1 : Fin 2) ∉ f .falsum)
    (hfalsum0 : (0 : Fin 2) ∈ f .falsum)
    (hand1 : ∀ A B, (1 : Fin 2) ∈ f (.and A B) ↔ (1 : Fin 2) ∈ f A ∧ (1 : Fin 2) ∈ f B)
    (hand0 : ∀ A B, (0 : Fin 2) ∈ f (.and A B) ↔ (0 : Fin 2) ∈ f A ∨ (0 : Fin 2) ∈ f B)
    (hor1 : ∀ A B, (1 : Fin 2) ∈ f (.or A B) ↔ (1 : Fin 2) ∈ f A ∨ (1 : Fin 2) ∈ f B)
    (hor0 : ∀ A B, (0 : Fin 2) ∈ f (.or A B) ↔ (0 : Fin 2) ∈ f A ∧ (0 : Fin 2) ∈ f B)
    (himpC1 : ∀ A B,
      (1 : Fin 2) ∈ f (.impC A B) ↔ (0 : Fin 2) ∈ f A ∨ (1 : Fin 2) ∈ f B)
    (himpC0 : ∀ A B,
      (0 : Fin 2) ∈ f (.impC A B) ↔ (1 : Fin 2) ∈ f A ∧ (0 : Fin 2) ∈ f B)
    (himpI1 : ∀ A B,
      (1 : Fin 2) ∈ f (.impI A B) ↔ (1 : Fin 2) ∉ f A ∨ (1 : Fin 2) ∈ f B)
    (himpI0 : ∀ A B,
      (0 : Fin 2) ∈ f (.impI A B) ↔ (1 : Fin 2) ∈ f A ∧ (0 : Fin 2) ∈ f B)
    (A : Formula Atom) :
    f A = eval3Set v A := by
  induction A with
  | atom p => rw [hatom, eval3Set_atom]
  | falsum =>
    ext x; fin_cases x
    · simp only [Fin.zero_eta, hfalsum0, mem_zero_eval3Set_falsum]
    · simp only [Fin.mk_one, hfalsum1, not_mem_one_eval3Set_falsum]
  | and A B ihA ihB =>
    ext x; fin_cases x
    · simp only [Fin.zero_eta, hand0, mem_zero_eval3Set_and_iff, ihA, ihB]
    · simp only [Fin.mk_one, hand1, mem_one_eval3Set_and_iff, ihA, ihB]
  | or A B ihA ihB =>
    ext x; fin_cases x
    · simp only [Fin.zero_eta, hor0, mem_zero_eval3Set_or_iff, ihA, ihB]
    · simp only [Fin.mk_one, hor1, mem_one_eval3Set_or_iff, ihA, ihB]
  | impC A B ihA ihB =>
    ext x; fin_cases x
    · simp only [Fin.zero_eta, himpC0, mem_zero_eval3Set_impC_iff, ihA, ihB]
    · simp only [Fin.mk_one, himpC1, mem_one_eval3Set_impC_iff, ihA, ihB]
  | impI A B ihA ihB =>
    ext x; fin_cases x
    · simp only [Fin.zero_eta, himpI0, mem_zero_eval3Set_impI_iff, ihA, ihB]
    · simp only [Fin.mk_one, himpI1, mem_one_eval3Set_impI_iff, ihA, ihB]

end Eval3Clauses

/-- Three-valued consequence relation `\Sigma \models_3 A` (Definition `def:non`,
`main.tex:267`): for every three-valued valuation `v`, if `1 \in \overline{v}(B)` for all
`B \in \Sigma`, then `1 \in \overline{v}(A)`. -/
def Entails3 {Atom : Type u} (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ v : Atom → Set (Fin 2), IsLPValuation v →
    (∀ B ∈ Γ, (1 : Fin 2) ∈ eval3Set v B) → (1 : Fin 2) ∈ eval3Set v A

/-- Unfolding characterization of `Entails3`. -/
theorem entails3_iff {Atom : Type u} {Γ : Set (Formula Atom)} {A : Formula Atom} :
    Entails3 Γ A ↔
      ∀ v : Atom → Set (Fin 2), IsLPValuation v →
        (∀ B ∈ Γ, (1 : Fin 2) ∈ eval3Set v B) → (1 : Fin 2) ∈ eval3Set v A := by rfl

/-- Three-valued validity `\models_3 A` (Definition `def:non`, `main.tex:267`):
`A` is 3-valid iff `\emptyset \models_3 A`. -/
def Valid3 {Atom : Type u} (A : Formula Atom) : Prop :=
  Entails3 ∅ A

/-- Unfolding characterization of `Valid3`. -/
theorem valid3_iff {Atom : Type u} {A : Formula Atom} :
    Valid3 A ↔
      ∀ v : Atom → Set (Fin 2), IsLPValuation v → (1 : Fin 2) ∈ eval3Set v A := by
  constructor
  · intro h v hv
    exact h v hv (fun _ hmem ↦ False.elim hmem)
  · intro h v hv _
    exact h v hv

/-! ### Correspondence with `Cslib.Logic.Kleene.Value` (Remark `table:truth`, `tab:neg`) -/

/-- Canonical encoding of the three truth values `\mathbf{t} = \{1\}`, `\mathbf{b} = \{0, 1\}`,
`\mathbf{f} = \{0\}` (`main.tex:281`) using `Cslib.Logic.Kleene.Value` (`true`, `unknown`,
`false`). -/
def kleeneToTruthSet : Cslib.Logic.Kleene.Value → Set (Fin 2)
  | .true => {(1 : Fin 2)}
  | .unknown => {(0 : Fin 2), 1}
  | .false => {(0 : Fin 2)}

@[simp]
theorem kleeneToTruthSet_true : kleeneToTruthSet .true = {(1 : Fin 2)} := by rfl

@[simp]
theorem kleeneToTruthSet_unknown : kleeneToTruthSet .unknown = {(0 : Fin 2), 1} := by rfl

@[simp]
theorem kleeneToTruthSet_false : kleeneToTruthSet .false = {(0 : Fin 2)} := by rfl

/-- `kleeneToTruthSet` always lands in `ThreeValues`. -/
theorem kleeneToTruthSet_mem_threeValues (x : Cslib.Logic.Kleene.Value) :
    kleeneToTruthSet x ∈ ThreeValues := by
  cases x
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Every element of `ThreeValues` is the image of a unique `Cslib.Logic.Kleene.Value`. -/
theorem mem_threeValues_iff_exists_kleene {s : Set (Fin 2)} :
    s ∈ ThreeValues ↔ ∃ x : Cslib.Logic.Kleene.Value, kleeneToTruthSet x = s := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.false, rfl⟩
    · exact ⟨.unknown, rfl⟩
    · exact ⟨.true, rfl⟩
  · rintro ⟨x, rfl⟩
    exact kleeneToTruthSet_mem_threeValues x

/-- Designated truth values in `Cslib.Logic.Kleene.Value`: `1 \in kleeneToTruthSet x` iff
`x \neq .false` (i.e., `x \in \{\mathbf{t}, \mathbf{b}\}`, `main.tex:281`). -/
@[simp]
theorem mem_one_kleeneToTruthSet_iff (x : Cslib.Logic.Kleene.Value) :
    (1 : Fin 2) ∈ kleeneToTruthSet x ↔ x ≠ .false := by
  cases x <;> simp [kleeneToTruthSet]

/-- Falsity membership in `Cslib.Logic.Kleene.Value`: `0 \in kleeneToTruthSet x` iff
`x \neq .true` (i.e., `x \in \{\mathbf{b}, \mathbf{f}\}`). -/
@[simp]
theorem mem_zero_kleeneToTruthSet_iff (x : Cslib.Logic.Kleene.Value) :
    (0 : Fin 2) ∈ kleeneToTruthSet x ↔ x ≠ .true := by
  cases x <;> simp [kleeneToTruthSet]

/-- `kleeneToTruthSet` is injective. -/
theorem kleeneToTruthSet_injective : Function.Injective kleeneToTruthSet := by
  intro x y h
  have h1 : (1 : Fin 2) ∈ kleeneToTruthSet x ↔ (1 : Fin 2) ∈ kleeneToTruthSet y := by rw [h]
  have h0 : (0 : Fin 2) ∈ kleeneToTruthSet x ↔ (0 : Fin 2) ∈ kleeneToTruthSet y := by rw [h]
  simp only [mem_one_kleeneToTruthSet_iff, mem_zero_kleeneToTruthSet_iff] at h1 h0
  cases x <;> cases y <;> simp_all

/-- Three-valued truth-table operation for classical implication `\to_c` (`Table 2`,
`main.tex:301-306`), defined as De Morgan negation followed by join: `aᶜ \sqcup b`. -/
def kleeneImpC (a b : Cslib.Logic.Kleene.Value) : Cslib.Logic.Kleene.Value :=
  aᶜ ⊔ b

/-- Equation lemma for `kleeneImpC`. -/
theorem kleeneImpC_eq (a b : Cslib.Logic.Kleene.Value) : kleeneImpC a b = aᶜ ⊔ b := by rfl

/-- Three-valued truth-table operation for intuitionistic (Avron internal) implication `\to_i`
(`Table 2`, `main.tex:308-313`). -/
def kleeneImpI : Cslib.Logic.Kleene.Value → Cslib.Logic.Kleene.Value → Cslib.Logic.Kleene.Value
  | .false, _ => .true
  | .true, b => b
  | .unknown, b => b

@[simp]
theorem kleeneImpI_false (b : Cslib.Logic.Kleene.Value) : kleeneImpI .false b = .true := by rfl

@[simp]
theorem kleeneImpI_true (b : Cslib.Logic.Kleene.Value) : kleeneImpI .true b = b := by rfl

@[simp]
theorem kleeneImpI_unknown (b : Cslib.Logic.Kleene.Value) : kleeneImpI .unknown b = b := by rfl

/-- Three-valued evaluation of formulas directly in `Cslib.Logic.Kleene.Value`, implementing
`Table 2` (`table:truth`, `main.tex:283-321`) via `⊥`, `⊓`, `⊔`, `kleeneImpC`, and
`kleeneImpI`. -/
def eval3Kleene {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value) :
    Formula Atom → Cslib.Logic.Kleene.Value
  | .atom p => v p
  | .falsum => ⊥
  | .and A B => eval3Kleene v A ⊓ eval3Kleene v B
  | .or A B => eval3Kleene v A ⊔ eval3Kleene v B
  | .impC A B => kleeneImpC (eval3Kleene v A) (eval3Kleene v B)
  | .impI A B => kleeneImpI (eval3Kleene v A) (eval3Kleene v B)

@[simp]
theorem eval3Kleene_atom {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value) (p : Atom) :
    eval3Kleene v (.atom p) = v p := by rfl

@[simp]
theorem eval3Kleene_falsum {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value) :
    eval3Kleene v .falsum = .false := by rfl

@[simp]
theorem eval3Kleene_and {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value)
    (A B : Formula Atom) :
    eval3Kleene v (.and A B) = eval3Kleene v A ⊓ eval3Kleene v B := by rfl

@[simp]
theorem eval3Kleene_or {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value)
    (A B : Formula Atom) :
    eval3Kleene v (.or A B) = eval3Kleene v A ⊔ eval3Kleene v B := by rfl

@[simp]
theorem eval3Kleene_impC {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value)
    (A B : Formula Atom) :
    eval3Kleene v (.impC A B) = kleeneImpC (eval3Kleene v A) (eval3Kleene v B) := by rfl

@[simp]
theorem eval3Kleene_impI {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value)
    (A B : Formula Atom) :
    eval3Kleene v (.impI A B) = kleeneImpI (eval3Kleene v A) (eval3Kleene v B) := by rfl

/-- `eval3Kleene` agrees with `eval3Set` under the identification `kleeneToTruthSet`
(`main.tex:280-321`). -/
theorem eval3Set_comp_kleeneToTruthSet {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value)
    (A : Formula Atom) :
    eval3Set (kleeneToTruthSet ∘ v) A = kleeneToTruthSet (eval3Kleene v A) := by
  induction A with
  | atom p => exact eval3Set_atom (kleeneToTruthSet ∘ v) p
  | falsum => exact eval3Set_falsum (kleeneToTruthSet ∘ v)
  | and A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, mem_zero_eval3Set_and_iff, ihA, ihB, eval3Kleene_and]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp
    · rw [Fin.mk_one, mem_one_eval3Set_and_iff, ihA, ihB, eval3Kleene_and]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp
  | or A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, mem_zero_eval3Set_or_iff, ihA, ihB, eval3Kleene_or]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp
    · rw [Fin.mk_one, mem_one_eval3Set_or_iff, ihA, ihB, eval3Kleene_or]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp
  | impC A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, mem_zero_eval3Set_impC_iff, ihA, ihB, eval3Kleene_impC, kleeneImpC_eq]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp
    · rw [Fin.mk_one, mem_one_eval3Set_impC_iff, ihA, ihB, eval3Kleene_impC, kleeneImpC_eq]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp
  | impI A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, mem_zero_eval3Set_impI_iff, ihA, ihB, eval3Kleene_impI]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp
    · rw [Fin.mk_one, mem_one_eval3Set_impI_iff, ihA, ihB, eval3Kleene_impI]
      cases eval3Kleene v A <;> cases eval3Kleene v B <;> simp

/-- Equivalence of `Entails3` with designated-value preservation (`\neq .false`) in
`Cslib.Logic.Kleene.Value` (`main.tex:280-282`). -/
theorem entails3_iff_kleene {Atom : Type u} {Γ : Set (Formula Atom)} {A : Formula Atom} :
    Entails3 Γ A ↔
      ∀ v : Atom → Cslib.Logic.Kleene.Value,
        (∀ B ∈ Γ, eval3Kleene v B ≠ .false) → eval3Kleene v A ≠ .false := by
  constructor
  · intro h v hΓ
    have hv : IsLPValuation (kleeneToTruthSet ∘ v) :=
      fun p ↦ kleeneToTruthSet_mem_threeValues (v p)
    have h1 := h (kleeneToTruthSet ∘ v) hv (fun B hB ↦ by
      rw [eval3Set_comp_kleeneToTruthSet, mem_one_kleeneToTruthSet_iff]
      exact hΓ B hB)
    rw [eval3Set_comp_kleeneToTruthSet, mem_one_kleeneToTruthSet_iff] at h1
    exact h1
  · intro h v hv hΓ
    classical
    choose w hw using fun p ↦ mem_threeValues_iff_exists_kleene.mp (hv p)
    have hcomp : kleeneToTruthSet ∘ w = v := funext hw
    have h1 := h w (fun B hB ↦ by
      have hB' := hΓ B hB
      rw [← hcomp, eval3Set_comp_kleeneToTruthSet, mem_one_kleeneToTruthSet_iff] at hB'
      exact hB')
    rw [← hcomp, eval3Set_comp_kleeneToTruthSet, mem_one_kleeneToTruthSet_iff]
    exact h1

end Papers.arxiv_2207_07416
