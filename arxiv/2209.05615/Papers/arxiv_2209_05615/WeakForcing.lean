module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2209_05615.Forcing

import PaperLib.ModelTheory.Saturation.ElementaryChain
import Mathlib.Logic.Small.List

/-!
# Generic Structures, Weak Forcing, and Infinitary Semantic Transfer

This module formalizes infinitary fragments (`LiteralFragmentInf`, `FragmentInf`,
`ParamFragmentInf`), transfinite generic elementary extensions
(`exists_generic_elementaryExtension`), truth in generics (`generic_forcing_iff_realize`), weak
forcing (`WeakForcing`) and its full theory from Section 3.2 of Harrison-Trainor–Kretschmer
(arXiv:2209.05615), and the canonical bridge `WeakForcingInf` on
`FirstOrder.Language.BoundedFormulaInf`.

## Main declarations

- `LiteralFragmentInf`, `FragmentInf`, `ParamFragmentInf`, `InGeneratedFragment`,
  `FragmentInf.ofSet`, `FragmentInf.ofFormula`, `IsLiteralGeneric`, `IsGeneric`,
  `exists_generic_elementaryExtension`, `generic_forcing_iff_realize`
- `WeakForcing`, `weakForcing_tfae`, `StrongForcing.toWeakForcing`,
  `weakForcing_iff_of_elementaryEmbedding`, `weakForcing_or_not`,
  `quantifierFree_weakForcing_iff_realize`, `WeakForcing.of_entails`,
  `isGeneric_iff_weakForcing_ex`, `weakForcing_iff_of_tupleElementaryEquivalent`
- `WeakForcingInf` and its syntactic, transfer, invariance, and theory-entailment API

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).
- Section 2.1: `LiteralFragmentInf`, `FragmentInf`, `FragmentInf.ofSet`, `FragmentInf.ofFormula`.
- Section 3.1.1: `IsGeneric`, `exists_generic_elementaryExtension`,
   (`generic_forcing_iff_realize`).
- Section 3.2: `WeakForcing`,  (`weakForcing_tfae`),
   (`StrongForcing.toWeakForcing`),
   (`weakForcing_iff_of_elementaryEmbedding`),
   (`weakForcing_or_not`), ,
  ,
   (`WeakForcing.of_entails`), `isGeneric_iff_weakForcing_ex`,
   (`weakForcing_iff_of_tupleElementaryEquivalent`).

## Formalization Notes

In Section 2.1 of arXiv:2209.05615, fragments are defined by closure under negation and
subformulas alone (`LiteralFragmentInf`). The proof of
in Section 3.1.1 additionally requires closure under passing from $\forall y\,\phi$ to
$\exists y\,\neg\phi$ (`FragmentInf.all_dual_ex_mem'`). See `FragmentErratum.lean` and
`README.md#formalization-notes` for the counterexample `literalFragment_generic_counterexample`.
-/

public section

universe u v uι uα w w₁ w₂

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Fragments, Transfinite Chains, and Generic Structures -/

section FragmentsAndGenerics

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Literal two-clause infinitary fragment: a set of parameter-free `ForcingFormula`s closed under
negation and all subformulas (without universal-quantifier dualization). -/
structure LiteralFragmentInf (L : Language.{u, v}) (ι : Type uι) where
  /-- Underlying set of arity-tagged forcing formulas. -/
  toSet : Set (Σ _ : ℕ, ForcingFormula L ι Empty _)
  /-- Closure under negation (`φ ∈ A → ¬φ ∈ A`). -/
  not_mem' {m} {φ : ForcingFormula L ι Empty m} : (⟨m, φ⟩ : Σ _, _) ∈ toSet → ⟨m, φ.not⟩ ∈ toSet
  /-- Subformula closure for negation (`¬φ ∈ A → φ ∈ A`). -/
  of_not_mem' {m} {φ : ForcingFormula L ι Empty m} : (⟨m, φ.not⟩ : Σ _, _) ∈ toSet → ⟨m, φ⟩ ∈ toSet
  /-- Subformula closure for the left conjunct (`φ ∧ ψ ∈ A → φ ∈ A`). -/
  and_left_mem' {m} {φ ψ : ForcingFormula L ι Empty m} :
    (⟨m, φ.and ψ⟩ : Σ _, _) ∈ toSet → ⟨m, φ⟩ ∈ toSet
  /-- Subformula closure for the right conjunct (`φ ∧ ψ ∈ A → ψ ∈ A`). -/
  and_right_mem' {m} {φ ψ : ForcingFormula L ι Empty m} :
    (⟨m, φ.and ψ⟩ : Σ _, _) ∈ toSet → ⟨m, ψ⟩ ∈ toSet
  /-- Subformula closure for the left disjunct (`φ ∨ ψ ∈ A → φ ∈ A`). -/
  or_left_mem' {m} {φ ψ : ForcingFormula L ι Empty m} :
    (⟨m, φ.or ψ⟩ : Σ _, _) ∈ toSet → ⟨m, φ⟩ ∈ toSet
  /-- Subformula closure for the right disjunct (`φ ∨ ψ ∈ A → ψ ∈ A`). -/
  or_right_mem' {m} {φ ψ : ForcingFormula L ι Empty m} :
    (⟨m, φ.or ψ⟩ : Σ _, _) ∈ toSet → ⟨m, ψ⟩ ∈ toSet
  /-- Subformula closure for infinitary disjunctions (`⋁ᵢ φᵢ ∈ A → ∀ i, φᵢ ∈ A`). -/
  iSup_mem' {m} {φs : ι → ForcingFormula L ι Empty m} :
    (⟨m, .iSup φs⟩ : Σ _, _) ∈ toSet → ∀ i, ⟨m, φs i⟩ ∈ toSet
  /-- Subformula closure for infinitary conjunctions (`⋀ᵢ φᵢ ∈ A → ∀ i, φᵢ ∈ A`). -/
  iInf_mem' {m} {φs : ι → ForcingFormula L ι Empty m} :
    (⟨m, .iInf φs⟩ : Σ _, _) ∈ toSet → ∀ i, ⟨m, φs i⟩ ∈ toSet
  /-- Subformula closure for existential quantifiers (`∃ y, φ ∈ A → φ ∈ A`). -/
  ex_mem' {m} {φ : ForcingFormula L ι Empty (m + 1)} :
    (⟨m, φ.ex⟩ : Σ _, _) ∈ toSet → ⟨m + 1, φ⟩ ∈ toSet
  /-- Subformula closure for universal quantifiers (`∀ y, φ ∈ A → φ ∈ A`). -/
  all_mem' {m} {φ : ForcingFormula L ι Empty (m + 1)} :
    (⟨m, φ.all⟩ : Σ _, _) ∈ toSet → ⟨m + 1, φ⟩ ∈ toSet

instance : SetLike (LiteralFragmentInf L ι) (Σ m : ℕ, ForcingFormula L ι Empty m) where
  coe A := A.toSet
  coe_injective A B h := by cases A; cases B; congr

@[ext] theorem LiteralFragmentInf.ext {A B : LiteralFragmentInf L ι} (h : ∀ p, p ∈ A ↔ p ∈ B) :
    A = B := SetLike.ext h

/-- Fragment of `ForcingFormula` with free variables in `α`, closed under negation, all
subformulas, and dualizing universal quantifiers (`∀ y, φ ↦ ∃ y, ¬φ`). -/
structure ParamFragmentInf (L : Language.{u, v}) (ι : Type uι) (α : Type uα) where
  /-- Underlying set of arity-tagged forcing formulas with free variables in `α`. -/
  toSet : Set (Σ m : ℕ, ForcingFormula L ι α m)
  /-- Closure under negation (`φ ∈ A → ¬φ ∈ A`). -/
  not_mem' {m} {φ : ForcingFormula L ι α m} : (⟨m, φ⟩ : Σ _, _) ∈ toSet → ⟨m, φ.not⟩ ∈ toSet
  /-- Subformula closure for negation (`¬φ ∈ A → φ ∈ A`). -/
  of_not_mem' {m} {φ : ForcingFormula L ι α m} : (⟨m, φ.not⟩ : Σ _, _) ∈ toSet → ⟨m, φ⟩ ∈ toSet
  /-- Subformula closure for the left conjunct (`φ ∧ ψ ∈ A → φ ∈ A`). -/
  and_left_mem' {m} {φ ψ : ForcingFormula L ι α m} :
    (⟨m, φ.and ψ⟩ : Σ _, _) ∈ toSet → ⟨m, φ⟩ ∈ toSet
  /-- Subformula closure for the right conjunct (`φ ∧ ψ ∈ A → ψ ∈ A`). -/
  and_right_mem' {m} {φ ψ : ForcingFormula L ι α m} :
    (⟨m, φ.and ψ⟩ : Σ _, _) ∈ toSet → ⟨m, ψ⟩ ∈ toSet
  /-- Subformula closure for the left disjunct (`φ ∨ ψ ∈ A → φ ∈ A`). -/
  or_left_mem' {m} {φ ψ : ForcingFormula L ι α m} :
    (⟨m, φ.or ψ⟩ : Σ _, _) ∈ toSet → ⟨m, φ⟩ ∈ toSet
  /-- Subformula closure for the right disjunct (`φ ∨ ψ ∈ A → ψ ∈ A`). -/
  or_right_mem' {m} {φ ψ : ForcingFormula L ι α m} :
    (⟨m, φ.or ψ⟩ : Σ _, _) ∈ toSet → ⟨m, ψ⟩ ∈ toSet
  /-- Subformula closure for infinitary disjunctions (`⋁ᵢ φᵢ ∈ A → ∀ i, φᵢ ∈ A`). -/
  iSup_mem' {m} {φs : ι → ForcingFormula L ι α m} :
    (⟨m, .iSup φs⟩ : Σ _, _) ∈ toSet → ∀ i, ⟨m, φs i⟩ ∈ toSet
  /-- Subformula closure for infinitary conjunctions (`⋀ᵢ φᵢ ∈ A → ∀ i, φᵢ ∈ A`). -/
  iInf_mem' {m} {φs : ι → ForcingFormula L ι α m} :
    (⟨m, .iInf φs⟩ : Σ _, _) ∈ toSet → ∀ i, ⟨m, φs i⟩ ∈ toSet
  /-- Subformula closure for existential quantifiers (`∃ y, φ ∈ A → φ ∈ A`). -/
  ex_mem' {m} {φ : ForcingFormula L ι α (m + 1)} :
    (⟨m, φ.ex⟩ : Σ _, _) ∈ toSet → ⟨m + 1, φ⟩ ∈ toSet
  /-- Subformula closure for universal quantifiers (`∀ y, φ ∈ A → φ ∈ A`). -/
  all_mem' {m} {φ : ForcingFormula L ι α (m + 1)} :
    (⟨m, φ.all⟩ : Σ _, _) ∈ toSet → ⟨m + 1, φ⟩ ∈ toSet
  /-- Closure under universal-quantifier dualization (`∀ y, φ ∈ A → ∃ y, ¬φ ∈ A`). -/
  all_dual_ex_mem' {m} {φ : ForcingFormula L ι α (m + 1)} :
    (⟨m, φ.all⟩ : Σ _, _) ∈ toSet → ⟨m, φ.not.ex⟩ ∈ toSet

instance : SetLike (ParamFragmentInf L ι α) (Σ m : ℕ, ForcingFormula L ι α m) where
  coe A := A.toSet
  coe_injective A B h := by cases A; cases B; congr

@[ext] theorem ParamFragmentInf.ext {A B : ParamFragmentInf L ι α} (h : ∀ p, p ∈ A ↔ p ∈ B) :
    A = B := SetLike.ext h

/-- Parameter-free fragment of `ForcingFormula` extending `LiteralFragmentInf` with closure under
dualizing universal quantifiers (`∀ y, φ ↦ ∃ y, ¬φ`). -/
structure FragmentInf (L : Language.{u, v}) (ι : Type uι) extends LiteralFragmentInf L ι where
  /-- Closure under universal-quantifier dualization (`∀ y, φ ∈ A → ∃ y, ¬φ ∈ A`). -/
  all_dual_ex_mem' {m} {φ : ForcingFormula L ι Empty (m + 1)} :
    (⟨m, φ.all⟩ : Σ _, _) ∈ toSet → ⟨m, φ.not.ex⟩ ∈ toSet

instance : SetLike (FragmentInf L ι) (Σ m : ℕ, ForcingFormula L ι Empty m) where
  coe A := A.toSet
  coe_injective A B h := by
    cases A with | mk A₀ _ => cases B with | mk B₀ _ => cases A₀; cases B₀; congr

@[ext] theorem FragmentInf.ext {A B : FragmentInf L ι} (h : ∀ p, p ∈ A ↔ p ∈ B) :
    A = B := SetLike.ext h

/-- View a parameter-free `FragmentInf` as a `ParamFragmentInf` over `Empty`. -/
@[expose] def FragmentInf.toParam (A : FragmentInf L ι) : ParamFragmentInf L ι Empty :=
  ⟨A.toSet, A.not_mem', A.of_not_mem', A.and_left_mem', A.and_right_mem', A.or_left_mem',
    A.or_right_mem', A.iSup_mem', A.iInf_mem', A.ex_mem', A.all_mem', A.all_dual_ex_mem'⟩

/-- Inductive closure defining the smallest `ParamFragmentInf` containing a generator set `S`. -/
inductive InGeneratedFragment (S : Set (Σ m : ℕ, ForcingFormula L ι α m)) :
    (Σ m : ℕ, ForcingFormula L ι α m) → Prop
  | of_mem {p} : p ∈ S → InGeneratedFragment S p
  | not {m} {φ : ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, φ⟩ → InGeneratedFragment S ⟨m, φ.not⟩
  | of_not {m} {φ : ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, φ.not⟩ → InGeneratedFragment S ⟨m, φ⟩
  | and_left {m} {φ ψ : ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, φ.and ψ⟩ → InGeneratedFragment S ⟨m, φ⟩
  | and_right {m} {φ ψ : ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, φ.and ψ⟩ → InGeneratedFragment S ⟨m, ψ⟩
  | or_left {m} {φ ψ : ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, φ.or ψ⟩ → InGeneratedFragment S ⟨m, φ⟩
  | or_right {m} {φ ψ : ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, φ.or ψ⟩ → InGeneratedFragment S ⟨m, ψ⟩
  | iSup {m} {φs : ι → ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, .iSup φs⟩ → ∀ i, InGeneratedFragment S ⟨m, φs i⟩
  | iInf {m} {φs : ι → ForcingFormula L ι α m} :
      InGeneratedFragment S ⟨m, .iInf φs⟩ → ∀ i, InGeneratedFragment S ⟨m, φs i⟩
  | ex {m} {φ : ForcingFormula L ι α (m + 1)} :
      InGeneratedFragment S ⟨m, φ.ex⟩ → InGeneratedFragment S ⟨m + 1, φ⟩
  | all {m} {φ : ForcingFormula L ι α (m + 1)} :
      InGeneratedFragment S ⟨m, φ.all⟩ → InGeneratedFragment S ⟨m + 1, φ⟩
  | all_dual_ex {m} {φ : ForcingFormula L ι α (m + 1)} :
      InGeneratedFragment S ⟨m, φ.all⟩ → InGeneratedFragment S ⟨m, φ.not.ex⟩

/-- The smallest `ParamFragmentInf` containing a set `S` of forcing formulas. -/
def ParamFragmentInf.ofSet (S : Set (Σ m : ℕ, ForcingFormula L ι α m)) :
    ParamFragmentInf L ι α :=
  ⟨{ p | InGeneratedFragment S p }, .not, .of_not, .and_left, .and_right, .or_left, .or_right,
    .iSup, .iInf, .ex, .all, .all_dual_ex⟩

theorem ParamFragmentInf.mem_ofSet {S : Set (Σ m : ℕ, ForcingFormula L ι α m)}
    {p : Σ m : ℕ, ForcingFormula L ι α m} (hp : p ∈ S) : p ∈ ParamFragmentInf.ofSet S := .of_mem hp

/-- The smallest `FragmentInf` containing a set `S` of parameter-free forcing formulas. -/
def FragmentInf.ofSet (S : Set (Σ m : ℕ, ForcingFormula L ι Empty m)) : FragmentInf L ι :=
  ⟨⟨{ p | InGeneratedFragment S p }, .not, .of_not, .and_left, .and_right, .or_left, .or_right,
    .iSup, .iInf, .ex, .all⟩, .all_dual_ex⟩

/-- The smallest `FragmentInf` containing a single parameter-free forcing formula `φ`. -/
def FragmentInf.ofFormula {m : ℕ} (φ : ForcingFormula L ι Empty m) : FragmentInf L ι :=
  FragmentInf.ofSet {⟨m, φ⟩}

theorem FragmentInf.mem_ofFormula {m : ℕ} (φ : ForcingFormula L ι Empty m) :
    (⟨m, φ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ FragmentInf.ofFormula φ :=
  InGeneratedFragment.of_mem rfl

private inductive FragStep (ι : Type uι) : Type uι
  | not | ofNot | left | right | idx (i : ι) | body | dualEx

private def applyFragStep :
    FragStep ι → (Σ m : ℕ, ForcingFormula L ι α m) → Option (Σ m : ℕ, ForcingFormula L ι α m)
  | .not, ⟨m, φ⟩ => some ⟨m, φ.not⟩
  | .ofNot, ⟨m, .not φ⟩ => some ⟨m, φ⟩
  | .left, ⟨m, .and φ _⟩ | .left, ⟨m, .or φ _⟩ => some ⟨m, φ⟩
  | .right, ⟨m, .and _ ψ⟩ | .right, ⟨m, .or _ ψ⟩ => some ⟨m, ψ⟩
  | .idx i, ⟨m, .iSup φs⟩ | .idx i, ⟨m, .iInf φs⟩ => some ⟨m, φs i⟩
  | .body, ⟨m, .ex φ⟩ | .body, ⟨m, .all φ⟩ => some ⟨m + 1, φ⟩
  | .dualEx, ⟨m, .all φ⟩ => some ⟨m, φ.not.ex⟩
  | _, _ => none

private def applyFragPath :
    List (FragStep ι) → (Σ m : ℕ, ForcingFormula L ι α m) → Option (Σ m : ℕ, ForcingFormula L ι α m)
  | [], p => some p
  | s :: l, p => (applyFragPath l p).bind (applyFragStep s)

private theorem exists_applyFragPath_of_inGeneratedFragment
    {S : Set (Σ m : ℕ, ForcingFormula L ι α m)} {q : Σ m : ℕ, ForcingFormula L ι α m}
    (hq : InGeneratedFragment S q) :
    ∃ (p : ↥S) (l : List (FragStep ι)), applyFragPath l p.1 = some q := by
  have step : ∀ {q₁ q₂} (s : FragStep ι),
      (∃ (p : ↥S) (l : List (FragStep ι)), applyFragPath l p.1 = some q₁) →
      applyFragStep s q₁ = some q₂ →
      ∃ (p : ↥S) (l : List (FragStep ι)), applyFragPath l p.1 = some q₂ :=
    fun s ⟨p, l, hl⟩ hs ↦ ⟨p, s :: l, by simp [applyFragPath, hl, hs]⟩
  induction hq with
  | of_mem hp => exact ⟨⟨_, hp⟩, [], rfl⟩
  | not _ ih => exact step .not ih rfl
  | of_not _ ih => exact step .ofNot ih rfl
  | and_left _ ih | or_left _ ih => exact step .left ih rfl
  | and_right _ ih | or_right _ ih => exact step .right ih rfl
  | iSup _ i ih | iInf _ i ih => exact step (.idx i) ih rfl
  | ex _ ih | all _ ih => exact step .body ih rfl
  | all_dual_ex _ ih => exact step .dualEx ih rfl

/-- The generated `ParamFragmentInf.ofSet S` is `uι`-small whenever `S` is `uι`-small,
independently of the free-variable universe `uα`. -/
theorem small_paramFragmentInf_ofSet (S : Set (Σ m : ℕ, ForcingFormula L ι α m))
    [Small.{uι} ↥S] : Small.{uι} ↥(ParamFragmentInf.ofSet S) := by
  classical
  let f : ↥S × List (FragStep ι) → Option (Σ m : ℕ, ForcingFormula L ι α m) :=
    fun z ↦ applyFragPath z.2 z.1.1
  have hsurj : ∀ x : ↥(ParamFragmentInf.ofSet S),
      ∃ z : ↥S × List (FragStep ι), f z = some x.1 := fun ⟨_, hq⟩ ↦ by
    obtain ⟨p, l, hl⟩ := exists_applyFragPath_of_inGeneratedFragment hq
    exact ⟨⟨p, l⟩, hl⟩
  exact small_of_injective (f := fun x : ↥(ParamFragmentInf.ofSet S) ↦ (hsurj x).choose)
    fun x y hxy ↦ by
      have hx : f (hsurj x).choose = some x.1 := (hsurj x).choose_spec
      have hy : f (hsurj y).choose = some y.1 := (hsurj y).choose_spec
      rw [show (hsurj x).choose = (hsurj y).choose from hxy] at hx
      exact Subtype.ext (Option.some.inj (hx.symm.trans hy))

/-- A structure `M` is *literally `A`-generic* for a two-clause fragment `A : LiteralFragmentInf`
if `M` decides every formula in `A` on every tuple of elements of `M`. -/
@[expose] def IsLiteralGeneric (A : LiteralFragmentInf L ι) (M : Type w) [L.Structure M] : Prop :=
  ∀ {m : ℕ} {ψ : ForcingFormula L ι Empty m},
    (⟨m, ψ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A → ∀ xs : Fin m → M, Decides M ψ Empty.elim xs

/-- A structure `M` is *`A`-generic* for `A : FragmentInf L ι` if `M` decides every formula in `A`
on every tuple of elements of `M`. -/
@[expose] def IsGeneric (A : FragmentInf L ι) (M : Type w) [L.Structure M] : Prop :=
  ∀ {m : ℕ} {ψ : ForcingFormula L ι Empty m},
    (⟨m, ψ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A → ∀ xs : Fin m → M, Decides M ψ Empty.elim xs

/-- A structure `M` with free-variable assignment `v : α → M` is *`(A, v)`-generic* for
`A : ParamFragmentInf L ι α` if `M` decides every `⟨m, ψ⟩ ∈ A` at `(v, xs)` for all `xs`. -/
@[expose] def IsParamGeneric (A : ParamFragmentInf L ι α) (M : Type w) [L.Structure M]
    (v : α → M) : Prop :=
  ∀ {m : ℕ} {ψ : ForcingFormula L ι α m},
    (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A → ∀ xs : Fin m → M, Decides M ψ v xs

private structure ChainStage (L : Language.{u, v}) (Ω : Type w) where
  carrier : Set Ω
  str : L.Structure carrier

private def ChainStage.Le {Ω : Type w} (s₁ s₂ : ChainStage L Ω) : Prop :=
  ∃ h : s₁.carrier ⊆ s₂.carrier,
    ∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → s₁.carrier),
      @Formula.Realize L s₂.carrier s₂.str _ φ (fun i ↦ ⟨(x i).1, h (x i).2⟩) ↔
        @Formula.Realize L s₁.carrier s₁.str _ φ x

private theorem ChainStage.Le.refl {Ω : Type w} (s : ChainStage L Ω) : s.Le s :=
  ⟨Set.Subset.rfl, fun _ _ ↦ Iff.rfl⟩

private theorem ChainStage.Le.trans {Ω : Type w} {s₁ s₂ s₃ : ChainStage L Ω}
    (h₁₂ : s₁.Le s₂) (h₂₃ : s₂.Le s₃) : s₁.Le s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun φ x ↦ (h₂₃.2 φ (fun i ↦ ⟨(x i).1, h₁₂.1 (x i).2⟩)).trans (h₁₂.2 φ x)⟩

private def ChainStage.Le.toElementary {Ω : Type w} {s₁ s₂ : ChainStage L Ω} (h : s₁.Le s₂) :
    @ElementaryEmbedding L s₁.carrier s₂.carrier s₁.str s₂.str :=
  let _ := s₁.str; let _ := s₂.str
  { toFun := fun x ↦ ⟨x.1, h.1 x.2⟩, map_formula' := fun _ φ x ↦ h.2 φ x }

private def withBotStage {Ω J : Type w} (base : ChainStage L Ω) (F : J → ChainStage L Ω) :
    WithBot J → ChainStage L Ω
  | ⊥ => base
  | (x : J) => F x

private theorem withBotStage_mono {Ω J : Type w} [LinearOrder J]
    {base : ChainStage L Ω} {F : J → ChainStage L Ω}
    (hbot : ∀ x, base.Le (F x)) (hmono : ∀ x y, x < y → (F x).Le (F y)) :
    ∀ p q : WithBot J, p ≤ q → (withBotStage base F p).Le (withBotStage base F q)
  | ⊥, ⊥, _ => .refl _
  | ⊥, (y : J), _ => hbot y
  | (x : J), ⊥, hpq => False.elim (not_le_of_gt (WithBot.bot_lt_coe x) hpq)
  | (x : J), (y : J), hpq => by
      rcases (WithBot.coe_le_coe.1 hpq).eq_or_lt with rfl | hlt
      · exact .refl _
      · exact hmono x y hlt

private noncomputable def unionChainStage {Ω J : Type w} [Preorder J]
    [IsDirectedOrder J] [Nonempty J]
    (S : J → ChainStage L Ω) (hS : ∀ i j, i ≤ j → (S i).Le (S j)) :
    { U : ChainStage L Ω // U.carrier = ⋃ j, (S j).carrier ∧ ∀ j, (S j).Le U } := by
  let _ : ∀ j, L.Structure (S j).carrier := fun j ↦ (S j).str
  let f : ∀ i j, i ≤ j → (S i).carrier ↪ₑ[L] (S j).carrier :=
    fun i j hij ↦ (hS i j hij).toElementary
  have : DirectedSystem (fun j ↦ (S j).carrier) (fun i j h ↦ (f i j h).toEmbedding) :=
    { map_self := fun {_} _ ↦ rfl, map_map := fun {_ _ _} _ _ _ ↦ rfl }
  let D := Language.DirectLimit (fun j ↦ (S j).carrier) (fun i j h ↦ (f i j h).toEmbedding)
  let Uset : Set Ω := ⋃ j, (S j).carrier
  let toU : D → ↥Uset := Quotient.lift
    (fun p : Σ j, (S j).carrier ↦ ⟨p.2.1, Set.mem_iUnion.2 ⟨p.1, p.2.2⟩⟩)
    (fun p q hrel ↦ by
      rcases hrel with ⟨_, _, _, hxy⟩
      have hv : p.2.1 = q.2.1 := congrArg Subtype.val hxy
      exact Subtype.ext hv)
  have hbij : Function.Bijective toU := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · refine Quotient.inductionOn₂ a b (fun p q h ↦ ?_) hab
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) p.1 q.1
      have hv : p.2.1 = q.2.1 := congrArg Subtype.val h
      exact Quotient.sound ⟨k, hik, hjk, Subtype.ext hv⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hu
      exact ⟨Quotient.mk _ ⟨j, ⟨u, hj⟩⟩, rfl⟩
  let e : D ≃ ↥Uset := Equiv.ofBijective toU hbij
  let strU : L.Structure Uset := e.inducedStructure
  let eIso : @Language.Equiv L D Uset _ strU := e.inducedStructureEquiv
  refine ⟨⟨Uset, strU⟩, rfl, fun j ↦ ⟨fun x hx ↦ Set.mem_iUnion.2 ⟨j, hx⟩, fun {n} φ x ↦ ?_⟩⟩
  let emb : @ElementaryEmbedding L (S j).carrier Uset (S j).str strU :=
    eIso.toElementaryEmbedding.comp (DirectLimit.ofElementary L J (fun i ↦ (S i).carrier) f j)
  have hemb : ∀ y : (S j).carrier, emb y = ⟨y.1, Set.mem_iUnion.2 ⟨j, y.2⟩⟩ := fun _ ↦ rfl
  simpa only [Function.comp_def, hemb] using emb.map_formula φ x

private noncomputable def placeExtensionStage {I U : Type w}
    (s : ChainStage L (Option I × U)) (a : I)
    (hdisj : Disjoint s.carrier (Set.range (Prod.mk (some a))))
    (B : Type w) [L.Structure B] (j : @ElementaryEmbedding L s.carrier B s.str _)
    (hcard : #B ≤ #U) :
    { s' : ChainStage L (Option I × U) //
      s.Le s' ∧ s'.carrier ⊆ s.carrier ∪ Set.range (Prod.mk (some a)) ∧
      ∃ e : @Language.Equiv L B s'.carrier _ s'.str, ∀ x : s.carrier, (e (j x)).1 = x.1 } := by
  classical
  let _ : L.Structure s.carrier := s.str
  let g : B ↪ U := Classical.choice ((Cardinal.le_def B U).1 hcard)
  let embed : B → Option I × U := fun b ↦
    if hb : b ∈ Set.range j then (hb.choose).1 else (some a, g b)
  have hembed_j : ∀ x : s.carrier, embed (j x) = x.1 := fun x ↦ by
    have hmem : j x ∈ Set.range j := ⟨x, rfl⟩
    simp only [embed, hmem, ↓reduceDIte]
    exact congrArg Subtype.val (j.injective hmem.choose_spec)
  have hinj : Function.Injective embed := fun b₁ b₂ h ↦ by
    dsimp only [embed] at h
    by_cases h₁ : b₁ ∈ Set.range j <;> by_cases h₂ : b₂ ∈ Set.range j <;>
      simp only [h₁, h₂, ↓reduceDIte] at h
    · rw [← h₁.choose_spec, ← h₂.choose_spec, Subtype.ext h]
    · exact False.elim (Set.disjoint_left.1 hdisj h₁.choose.2 ⟨g b₂, h.symm⟩)
    · exact False.elim (Set.disjoint_left.1 hdisj h₂.choose.2 ⟨g b₁, h⟩)
    · exact g.injective (Prod.mk.inj h).2
  let S' : Set (Option I × U) := Set.range embed
  let e : B ≃ ↥S' := Equiv.ofInjective embed hinj
  let str' : L.Structure S' := e.inducedStructure
  let eIso : @Language.Equiv L B S' _ str' := e.inducedStructureEquiv
  have hsub : s.carrier ⊆ S' := fun x hx ↦ ⟨j ⟨x, hx⟩, hembed_j ⟨x, hx⟩⟩
  have hLe : s.Le ⟨S', str'⟩ := ⟨hsub, fun {n} φ x ↦ by
    let emb : @ElementaryEmbedding L s.carrier S' s.str str' := eIso.toElementaryEmbedding.comp j
    have hemb : ∀ y : s.carrier, emb y = ⟨y.1, hsub y.2⟩ := fun y ↦ Subtype.ext (hembed_j y)
    simpa only [Function.comp_def, hemb] using emb.map_formula φ x⟩
  have hcov : S' ⊆ s.carrier ∪ Set.range (Prod.mk (some a)) := by
    rintro _ ⟨b, rfl⟩; dsimp only [embed]
    split_ifs with hb
    · exact Or.inl hb.choose.2
    · exact Or.inr ⟨g b, rfl⟩
  exact ⟨⟨S', str'⟩, hLe, hcov, eIso, hembed_j⟩

private theorem exists_oneStep_decides_paramFragment
    (A : ParamFragmentInf L ι α) [Small.{max u v uι w} ↥A]
    (C : Type (max u v uι w)) [L.Structure C] (v : α → C) :
    ∃ (D : Type (max u v uι w)) (_ : L.Structure D) (step : C ↪ₑ[L] D),
      ∀ {m : ℕ} {ψ : ForcingFormula L ι α m},
        (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A →
        ∀ xs : Fin m → C, Decides D ψ (step ∘ v) (step ∘ xs) := by
  classical
  let eA : ↥A ≃ Shrink.{max u v uι w} ↥A := equivShrink ↥A
  let I : Type (max u v uι w) := Σ (p : Shrink.{max u v uι w} ↥A), (Fin (eA.symm p).1.1 → C)
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hwf : WellFounded ((· < ·) : I → I → Prop) :=
    (inferInstance : IsWellOrder I WellOrderingRel).wf
  let κ : Cardinal.{max u v uι w} :=
    max ℵ₀ (max (Cardinal.lift.{max uι w} L.card) (max #C #I))
  let U : Type (max u v uι w) := κ.out
  have hUcard : #U = κ := Cardinal.mk_out κ
  have h1 : ℵ₀ ≤ κ := le_max_left _ _
  have hL : Cardinal.lift.{max uι w} L.card ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hC : #C ≤ κ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hI : #I ≤ κ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Ω : Type (max u v uι w) := Option I × U
  obtain ⟨gC⟩ := (Cardinal.le_def C U).1 (hC.trans hUcard.symm.le)
  let baseEmbed : C → Ω := fun c ↦ (none, gC c)
  have hbaseInj : Function.Injective baseEmbed := fun _ _ h ↦ gC.injective (Prod.mk.inj h).2
  let eBase : C ≃ ↥(Set.range baseEmbed) := Equiv.ofInjective baseEmbed hbaseInj
  let baseStage : ChainStage L Ω := ⟨Set.range baseEmbed, eBase.inducedStructure⟩
  let _ : L.Structure baseStage.carrier := baseStage.str
  let baseIso : C ≃[L] baseStage.carrier := eBase.inducedStructureEquiv
  have hbase_fst : ∀ p ∈ baseStage.carrier, p.1 = none := by rintro _ ⟨_, rfl⟩; rfl
  let IsValidPrev (a : I) (prev : WithBot { x : I // x < a } → ChainStage L Ω) : Prop :=
    prev ⊥ = baseStage ∧ (∀ p q, p ≤ q → (prev p).Le (prev q)) ∧
    (∀ p, Disjoint (prev p).carrier (Set.range (Prod.mk (some a))))
  have hΩ_card : #Ω ≤ κ := by
    have hopt : #(Option I) ≤ κ := by
      rw [Cardinal.mk_option]
      exact (add_le_add hI (Cardinal.one_le_aleph0.trans h1)).trans (Cardinal.add_eq_self h1).le
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hopt hUcard.le).trans_eq (Cardinal.mul_eq_self h1)
  let extendStep (a : I) (prev : WithBot { x : I // x < a } → ChainStage L Ω)
      (h : IsValidPrev a prev) :
      { s : ChainStage L Ω //
        (∀ p, (prev p).Le s) ∧
        (s.carrier ⊆ (⋃ p, (prev p).carrier) ∪ Set.range (Prod.mk (some a))) ∧
        ∃ hBase : baseStage.Le s,
          let _ := s.str
          let toS : C ↪ₑ[L] s.carrier := hBase.toElementary.comp baseIso.toElementaryEmbedding
          Decides s.carrier (eA.symm a.1).1.2 (toS ∘ v) (toS ∘ a.2) } := by
    let u := unionChainStage prev h.2.1
    have hBaseLa : baseStage.Le u.1 := by rw [← h.1]; exact u.2.2 ⊥
    have hL_a_disj : Disjoint u.1.carrier (Set.range (Prod.mk (some a))) := by
      rw [u.2.1]; exact Set.disjoint_iUnion_left.2 h.2.2
    let _ := u.1.str
    let jBase : C ↪ₑ[L] u.1.carrier := hBaseLa.toElementary.comp baseIso.toElementaryEmbedding
    have hex := exists_elementary_decides_card_le κ h1 hL u.1.carrier
      ((Cardinal.mk_subtype_le _).trans hΩ_card) (eA.symm a.1).1.2 (jBase ∘ v) (jBase ∘ a.2)
    let _ := hex.choose_spec.choose
    let j : u.1.carrier ↪ₑ[L] hex.choose := hex.choose_spec.choose_spec.choose
    let placed := placeExtensionStage u.1 a hL_a_disj hex.choose j
      (hex.choose_spec.choose_spec.choose_spec.1.trans hUcard.symm.le)
    have hBaseS : baseStage.Le placed.1 := hBaseLa.trans placed.2.1
    refine ⟨placed.1, fun p ↦ (u.2.2 p).trans placed.2.1,
      fun z hz ↦ (placed.2.2.1 hz).imp (fun hz' ↦ u.2.1 ▸ hz') id, hBaseS, ?_⟩
    obtain ⟨eIso, heIso⟩ := placed.2.2.2
    let _ := placed.1.str
    have hdecS := hex.choose_spec.choose_spec.choose_spec.2.of_elementaryEmbedding
      eIso.toElementaryEmbedding
    have hcomp : ∀ c : C, eIso (j (jBase c)) =
        (hBaseS.toElementary.comp baseIso.toElementaryEmbedding) c := fun c ↦
      Subtype.ext (heIso (jBase c))
    rw [show (⇑eIso.toElementaryEmbedding ∘ ⇑j ∘ ⇑jBase ∘ v) =
          ⇑(hBaseS.toElementary.comp baseIso.toElementaryEmbedding) ∘ v from
          funext fun x ↦ hcomp (v x),
        show (⇑eIso.toElementaryEmbedding ∘ ⇑j ∘ ⇑jBase ∘ a.2) =
          ⇑(hBaseS.toElementary.comp baseIso.toElementaryEmbedding) ∘ a.2 from
          funext fun x ↦ hcomp (a.2 x)] at hdecS
    exact hdecS
  let stageFun : I → ChainStage L Ω :=
    hwf.fix fun a ih ↦
      let prev := withBotStage baseStage (fun x : { x : I // x < a } ↦ ih x.1 x.2)
      if h : IsValidPrev a prev then (extendStep a prev h).1 else baseStage
  let P (a : I) : Prop :=
    (∀ p ∈ (stageFun a).carrier, p.1 = none ∨ ∃ y ≤ a, p.1 = some y) ∧
    baseStage.Le (stageFun a) ∧ (∀ x < a, (stageFun x).Le (stageFun a)) ∧
    ∃ hBase : baseStage.Le (stageFun a),
      let _ := (stageFun a).str
      let toS : C ↪ₑ[L] (stageFun a).carrier :=
        hBase.toElementary.comp baseIso.toElementaryEmbedding
      Decides (stageFun a).carrier (eA.symm a.1).1.2 (toS ∘ v) (toS ∘ a.2)
  have hinv : ∀ a : I, P a := fun a ↦
    hwf.induction (C := P) a fun a ih ↦ by
      let prev := withBotStage baseStage (fun x : { x : I // x < a } ↦ stageFun x.1)
      have hvalid : IsValidPrev a prev := by
        refine ⟨rfl, withBotStage_mono (fun y ↦ (ih y.1 y.2).2.1)
          (fun x y hxy ↦ (ih y.1 y.2).2.2.1 x.1 hxy), fun p ↦ ?_⟩
        cases p with
        | bot =>
          refine Set.disjoint_left.2 fun z hz ⟨_, hu⟩ ↦ ?_
          have h1' := hbase_fst z hz; rw [← hu] at h1'; simp at h1'
        | coe x =>
          refine Set.disjoint_left.2 fun z hz ⟨_, hu⟩ ↦ ?_
          rcases (ih x.1 x.2).1 z hz with hnone | ⟨y, hyx, hsome⟩
          · rw [← hu] at hnone; simp at hnone
          · rw [← hu] at hsome; exact (hyx.trans_lt x.2).ne (Option.some.inj hsome).symm
      have hfix : stageFun a = (extendStep a prev hvalid).1 := by
        change hwf.fix _ a = _; rw [WellFounded.fix_eq]; dsimp only
        split_ifs with h
        · rfl
        · exact absurd hvalid h
      have hspec := (extendStep a prev hvalid).2
      rw [← hfix] at hspec
      refine ⟨fun z hz ↦ ?_, hspec.1 ⊥, fun x hxa ↦ hspec.1 (WithBot.some ⟨x, hxa⟩), hspec.2.2⟩
      rcases hspec.2.1 hz with hU | ⟨_, rfl⟩
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hU
        cases p with
        | bot => exact Or.inl (hbase_fst z hp)
        | coe x =>
          rcases (ih x.1 x.2).1 z hp with hnone | ⟨y, hyx, hsome⟩
          · exact Or.inl hnone
          · exact Or.inr ⟨y, hyx.trans x.2.le, hsome⟩
      · exact Or.inr ⟨a, le_rfl, rfl⟩
  let uFinal := unionChainStage (withBotStage baseStage stageFun)
    (withBotStage_mono (fun y ↦ (hinv y).2.1) (fun x y hxy ↦ (hinv y).2.2.1 x hxy))
  let _ := uFinal.1.str
  have hBaseD : baseStage.Le uFinal.1 := uFinal.2.2 ⊥
  let step : C ↪ₑ[L] uFinal.1.carrier := hBaseD.toElementary.comp baseIso.toElementaryEmbedding
  have hfor : ∀ (q : ↥A) (p : Shrink.{max u v uι w} ↥A), eA.symm p = q →
      ∀ ys : Fin q.1.1 → C, Decides uFinal.1.carrier q.1.2 (step ∘ v) (step ∘ ys) := by
    rintro q p rfl ys
    let a : I := ⟨p, ys⟩
    obtain ⟨hBaseA, hdecA⟩ := (hinv a).2.2.2
    have hAD : (stageFun a).Le uFinal.1 := uFinal.2.2 (WithBot.some a)
    let _ := (stageFun a).str
    have hdecD := hdecA.of_elementaryEmbedding hAD.toElementary
    have hcomp : ∀ c : C,
        hAD.toElementary ((hBaseA.toElementary.comp baseIso.toElementaryEmbedding) c) =
          step c := fun _ ↦ rfl
    rw [show (⇑hAD.toElementary ∘ ⇑(hBaseA.toElementary.comp baseIso.toElementaryEmbedding) ∘ v) =
          ⇑step ∘ v from funext fun x ↦ hcomp (v x),
        show (⇑hAD.toElementary ∘ ⇑(hBaseA.toElementary.comp baseIso.toElementaryEmbedding) ∘ ys) =
          ⇑step ∘ ys from funext fun i ↦ hcomp (ys i)] at hdecD
    exact hdecD
  exact ⟨uFinal.1.carrier, inferInstance, step, fun {m} {ψ} hψ xs ↦
    hfor ⟨⟨m, ψ⟩, hψ⟩ (eA ⟨⟨m, ψ⟩, hψ⟩) (eA.symm_apply_apply _) xs⟩

private noncomputable def paramGenericNext (A : ParamFragmentInf L ι α) [Small.{max u v uι w} ↥A]
    (X : Σ (C : Type (max u v uι w)), L.Structure C × (α → C)) :
    Σ (C' : Type (max u v uι w)), L.Structure C' × (α → C') :=
  let _ := X.2.1
  let hex := exists_oneStep_decides_paramFragment A X.1 X.2.2
  ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose ∘ X.2.2⟩

private noncomputable def paramGenericSeq (M : Type w) [L.Structure M]
    (A : ParamFragmentInf L ι α) [Small.{max u v uι w} ↥A] (v : α → M) :
    ℕ → Σ (C : Type (max u v uι w)), L.Structure C × (α → C)
  | 0 => ⟨ULift.{max u v uι} M, L.uliftStructure M, ULift.up ∘ v⟩
  | n + 1 => paramGenericNext A (paramGenericSeq M A v n)

/-- Existence of an `(A, j ∘ v)`-generic elementary extension in `Type (max u v uι w)` for any
`(max u v uι w)`-small `ParamFragmentInf L ι α`. -/
theorem exists_paramGeneric_elementaryExtension
    (M : Type w) [L.Structure M] (A : ParamFragmentInf L ι α) [Small.{max u v uι w} ↥A]
    (v : α → M) :
    ∃ (G : Type (max u v uι w)) (_ : L.Structure G) (j : M ↪ₑ[L] G),
      IsParamGeneric A G (j ∘ v) := by
  let _ := L.uliftStructure.{u, v, w, max u v uι} M
  let e₀ : M ≃[L] ULift.{max u v uι} M := L.uliftStructureEquiv M
  let seq := paramGenericSeq M A v
  let instSeq : ∀ n, L.Structure (seq n).1 := fun n ↦ (seq n).2.1
  let stepEmb : ∀ n,
      @ElementaryEmbedding L (seq n).1 (seq (n + 1)).1 (instSeq n) (instSeq (n + 1)) := fun n ↦
    let _ := (seq n).2.1
    (exists_oneStep_decides_paramFragment A (seq n).1 (seq n).2.2).choose_spec.choose_spec.choose
  have hstep_dec : ∀ n {m : ℕ} {ψ : ForcingFormula L ι α m},
      (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A → ∀ xs : Fin m → (seq n).1,
      @Decides L ι α (seq (n + 1)).1 (instSeq (n + 1)) m ψ
        (stepEmb n ∘ (seq n).2.2) (stepEmb n ∘ xs) := fun n {_ _} hψ xs ↦
    let _ := (seq n).2.1
    (exists_oneStep_decides_paramFragment A (seq n).1
      (seq n).2.2).choose_spec.choose_spec.choose_spec hψ xs
  let _ := instSeq
  let G := Language.DirectLimit (fun n ↦ (seq n).1)
    (fun i j h ↦ (natElementaryChain stepEmb i j h).toEmbedding)
  let ofN : ∀ n, (seq n).1 ↪ₑ[L] G := fun n ↦
    DirectLimit.ofElementary L ℕ (fun k ↦ (seq k).1) (natElementaryChain stepEmb) n
  let j : M ↪ₑ[L] G := (ofN 0).comp e₀.toElementaryEmbedding
  have hof_step : ∀ n (x : (seq n).1), ofN (n + 1) (stepEmb n x) = ofN n x := fun n x ↦ by
    have hf := DirectLimit.ofElementary_f (fun k ↦ (seq k).1) (natElementaryChain stepEmb)
      (Nat.le_succ_of_le (le_refl n)) x
    rw [natElementaryChain_succ stepEmb (le_refl n), natElementaryChain_self] at hf
    exact hf
  have hof_v : ∀ n, ⇑(ofN n) ∘ (seq n).2.2 = ⇑j ∘ v := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => funext a; rw [← ih]; exact hof_step n ((seq n).2.2 a)
  refine ⟨G, inferInstance, j, fun {m} {ψ} hψ xs ↦ ?_⟩
  obtain ⟨n, ys, hys⟩ := DirectLimit.exists_tuple_ofElementary (fun k ↦ (seq k).1)
    (natElementaryChain stepEmb) xs
  have hdec := (hstep_dec n hψ ys).of_elementaryEmbedding (ofN (n + 1))
  rw [show (⇑(ofN (n + 1)) ∘ ⇑(stepEmb n) ∘ (seq n).2.2) = ⇑j ∘ v from by
        rw [← hof_v n]; funext a; exact hof_step n ((seq n).2.2 a),
      show (⇑(ofN (n + 1)) ∘ ⇑(stepEmb n) ∘ ys) = xs from by
        rw [← hys]; funext i; exact hof_step n (ys i)] at hdec
  exact hdec

/-- Existence of an `A`-generic elementary extension: every `L`-structure `M` admits an elementary
extension `G` in `Type (max u v uι w)` that is `A`-generic for a given fragment `A`. -/
theorem exists_generic_elementaryExtension
    (M : Type w) [L.Structure M] (A : FragmentInf L ι) :
    ∃ (G : Type (max u v uι w)) (_ : L.Structure G) (_ : M ↪ₑ[L] G), IsGeneric A G := by
  have : Small.{max u v uι w} ↥A.toParam := Small.mk' Equiv.ulift.{w}.symm
  obtain ⟨G, _, j, hG⟩ := exists_paramGeneric_elementaryExtension M A.toParam Empty.elim
  refine ⟨G, inferInstance, j, fun hψ xs ↦ ?_⟩
  have h := hG hψ xs; rwa [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at h

/-- **Truth in parameterized generic structures**: in an `(A, v)`-generic structure `G`, strong
forcing coincides with Tarski satisfaction for every formula in `A`. -/
theorem paramGeneric_forcing_iff_realize {A : ParamFragmentInf L ι α} {G : Type w}
    [L.Structure G] {v : α → G} (hG : IsParamGeneric A G v) {m : ℕ}
    {ψ : ForcingFormula L ι α m} (hψ : (⟨m, ψ⟩ : Σ m, ForcingFormula L ι α m) ∈ A)
    (xs : Fin m → G) :
    StrongForcing G ψ v xs ↔ ψ.Realize v xs := by
  induction ψ with
  | falsum | equal _ _ | rel _ _ => simp
  | not φ ih =>
    have hφ : (⟨_, φ⟩ : Σ _, _) ∈ A := A.of_not_mem' hψ
    rw [ForcingFormula.realize_not, ← ih hφ xs]
    exact ⟨fun hnot hpos ↦ not_strongForcing_and_not φ v xs ⟨hpos, hnot⟩,
      fun hnpos ↦ (hG hφ xs).resolve_left hnpos⟩
  | and φ ψ' ihφ ihψ =>
    have hφ : (⟨_, φ⟩ : Σ _, _) ∈ A := A.and_left_mem' hψ
    have hψ' : (⟨_, ψ'⟩ : Σ _, _) ∈ A := A.and_right_mem' hψ
    rw [ForcingFormula.realize_and, ← ihφ hφ xs, ← ihψ hψ' xs]
    refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ (strongForcing_and φ ψ' v xs).2 fun B _ j ↦
      ⟨⟨B, inferInstance, .refl L B, h₁.of_elementaryEmbedding j⟩,
        ⟨B, inferInstance, .refl L B, h₂.of_elementaryEmbedding j⟩⟩⟩
    let _ := L.uliftStructure.{u, v, w, max u v} G
    let e : G ≃[L] ULift.{max u v} G := L.uliftStructureEquiv G
    obtain ⟨⟨_, _, k₁, hC₁⟩, ⟨_, _, k₂, hC₂⟩⟩ :=
      (strongForcing_and φ ψ' v xs).1 h (ULift.{max u v} G) e.toElementaryEmbedding
    exact ⟨strongForcing_of_decides (k₁.comp e.toElementaryEmbedding) (.refl L G) hC₁ (hG hφ xs),
      strongForcing_of_decides (k₂.comp e.toElementaryEmbedding) (.refl L G) hC₂ (hG hψ' xs)⟩
  | or φ ψ' ihφ ihψ => simp [ihφ (A.or_left_mem' hψ) xs, ihψ (A.or_right_mem' hψ) xs]
  | iSup φs ih =>
    simp only [strongForcing_iSup, ForcingFormula.realize_iSup]
    exact exists_congr fun i ↦ ih i (A.iSup_mem' hψ i) xs
  | iInf φs ih =>
    rw [ForcingFormula.realize_iInf]
    refine ⟨fun h i ↦ ?_, fun h ↦ (strongForcing_iInf φs v xs).2 fun B _ j i ↦
      ⟨B, inferInstance, .refl L B,
        ((ih i (A.iInf_mem' hψ i) xs).2 (h i)).of_elementaryEmbedding j⟩⟩
    have hi : (⟨_, φs i⟩ : Σ _, _) ∈ A := A.iInf_mem' hψ i
    rw [← ih i hi xs]
    let _ := L.uliftStructure.{u, v, w, max u v} G
    let e : G ≃[L] ULift.{max u v} G := L.uliftStructureEquiv G
    obtain ⟨_, _, k, hC⟩ :=
      (strongForcing_iInf φs v xs).1 h (ULift.{max u v} G) e.toElementaryEmbedding i
    exact strongForcing_of_decides (k.comp e.toElementaryEmbedding) (.refl L G) hC (hG hi xs)
  | ex φ ih =>
    simp only [strongForcing_ex, ForcingFormula.realize_ex]
    exact exists_congr fun b ↦ ih (A.ex_mem' hψ) (Fin.snoc xs b)
  | all φ ih =>
    have hφ : (⟨_, φ⟩ : Σ _, _) ∈ A := A.all_mem' hψ
    have hdual : (⟨_, φ.not.ex⟩ : Σ _, _) ∈ A := A.all_dual_ex_mem' hψ
    rw [ForcingFormula.realize_all]
    constructor
    · intro h b
      rw [← ih hφ (Fin.snoc xs b)]
      let _ := L.uliftStructure.{u, v, w, max u v} G
      let e : G ≃[L] ULift.{max u v} G := L.uliftStructureEquiv G
      obtain ⟨_, _, k, hC⟩ :=
        (strongForcing_all φ v xs).1 h (ULift.{max u v} G) e.toElementaryEmbedding (e b)
      have hsnoc : Fin.snoc (⇑k ∘ ⇑e.toElementaryEmbedding ∘ xs) (k (e b)) =
          ⇑(k.comp e.toElementaryEmbedding) ∘ Fin.snoc xs b := by
        ext r; refine Fin.lastCases (by simp) (fun r₀ ↦ by simp) r
      rw [hsnoc] at hC
      exact strongForcing_of_decides (k.comp e.toElementaryEmbedding) (.refl L G) hC
        (hG hφ (Fin.snoc xs b))
    · intro hall
      by_contra hnot
      rw [strongForcing_all] at hnot; push Not at hnot
      obtain ⟨B, _, j, b, hB⟩ := hnot
      have hBnot : StrongForcing B φ.not (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
        (strongForcing_not φ _ _).2 fun C _ k hC ↦ by rw [Fin.comp_snoc] at hC; exact hB C _ k hC
      have hGex : StrongForcing G φ.not.ex v xs :=
        strongForcing_of_decides j (.refl L G)
          ((strongForcing_ex φ.not (j ∘ v) (j ∘ xs)).2 ⟨b, hBnot⟩) (hG hdual xs)
      obtain ⟨b₀, hb₀⟩ := (strongForcing_ex φ.not v xs).1 hGex
      exact not_strongForcing_and_not φ v (Fin.snoc xs b₀)
        ⟨(ih hφ (Fin.snoc xs b₀)).2 (hall b₀), hb₀⟩

/-- **Forcing is truth in generics**: for any fragment `A : FragmentInf L ι` (closed under negation,
subformulas, and `∀ y, φ ↦ ∃ y, ¬φ`), any `A`-generic structure `G`, and any `⟨m, ψ⟩ ∈ A`,
`G ⊩ ψ(xs)` if and only if `G ⊨ ψ(xs)`. -/
theorem generic_forcing_iff_realize {A : FragmentInf L ι} {G : Type w} [L.Structure G]
    (hG : IsGeneric A G) {m : ℕ} {ψ : ForcingFormula L ι Empty m}
    (hψ : (⟨m, ψ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A) (xs : Fin m → G) :
    StrongForcing G ψ Empty.elim xs ↔ ψ.Realize Empty.elim xs :=
  paramGeneric_forcing_iff_realize (A := A.toParam) hG hψ xs

end FragmentsAndGenerics

/-! ### 2. Weak Forcing and Equivalent Characterizations (Section 3.2) -/

section WeakForcingSection

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- The **weak forcing relation** `M ⊩* φ(v, xs)`, defined as `M ⊩ ¬¬φ(v, xs)`. -/
@[expose] def WeakForcing (M : Type w) [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) : Prop :=
  StrongForcing M φ.not.not v xs

/-- Definitional unfolding of `WeakForcing`. -/
theorem weakForcing_def (M : Type w) [L.Structure M] {m : ℕ} (φ : ForcingFormula L ι α m)
    (v : α → M) (xs : Fin m → M) : WeakForcing M φ v xs ↔ StrongForcing M φ.not.not v xs := Iff.rfl

section BasicWeakForcing

variable {M : Type w} [L.Structure M] {m : ℕ}

/-- Strong forcing implies weak forcing: if `M ⊩ φ(v, xs)`, then `M ⊩* φ(v, xs)`. -/
theorem StrongForcing.toWeakForcing {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (h : StrongForcing M φ v xs) : WeakForcing M φ v xs :=
  (strongForcing_not φ.not v xs).2 fun B _ j hB ↦
    hB.not_elim (.refl L B) (h.of_elementaryEmbedding j)

/-- If some elementary extension `B` of `M` strongly forces `φ`, then `M` weakly forces `φ`. -/
theorem weakForcing_of_exists_strongForcing {B : Type w₁} [L.Structure B] (j : M ↪ₑ[L] B)
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hB : StrongForcing B φ (j ∘ v) (j ∘ xs)) : WeakForcing M φ v xs :=
  (strongForcing_not φ.not v xs).2 fun _ _ k hCnot ↦
    not_strongForcing_and_not φ _ _ ⟨strongForcing_of_decides j k hB (Or.inr hCnot), hCnot⟩

/-- Universe-polymorphic characterization of weak forcing as strong forcing in some elementary
extension. -/
theorem weakForcing_iff_exists_strongForcing_universe (φ : ForcingFormula L ι α m)
    (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ v xs ↔
      ∃ (B : Type (max u v w w₁)) (_ : L.Structure B) (j : M ↪ₑ[L] B),
        StrongForcing B φ (j ∘ v) (j ∘ xs) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, j, hB⟩ ↦ weakForcing_of_exists_strongForcing j hB⟩
  have hn : ¬ StrongForcing M φ.not v xs := fun hnot ↦
    not_strongForcing_and_not φ.not v xs ⟨hnot, h⟩
  rw [strongForcing_not_iff_universe.{u, v, uι, uα, w, w₁}] at hn; push Not at hn; exact hn

/-- Weak forcing `M ⊩* φ(v, xs)` holds if and only if some elementary extension `B` of `M` strongly
forces `φ`. -/
theorem weakForcing_iff_exists_strongForcing (φ : ForcingFormula L ι α m)
    (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ v xs ↔
      ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B),
        StrongForcing B φ (j ∘ v) (j ∘ xs) :=
  weakForcing_iff_exists_strongForcing_universe.{u, v, uι, uα, w, w} φ v xs

end BasicWeakForcing

/-- **Transfer for weak forcing**: weak forcing is both preserved and reflected along any elementary
embedding `j : M ↪ₑ[L] N` across arbitrary carrier universes. -/
theorem weakForcing_iff_of_elementaryEmbedding {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N) {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ v xs ↔ WeakForcing N φ (j ∘ v) (j ∘ xs) :=
  ⟨fun hM ↦ hM.of_elementaryEmbedding j, fun hN ↦ by
    obtain ⟨_, _, k, hC⟩ := (weakForcing_iff_exists_strongForcing φ _ _).1 hN
    exact weakForcing_of_exists_strongForcing (k.comp j) hC⟩

/-- Isomorphism invariance of weak forcing across arbitrary carrier universes. -/
theorem weakForcing_iff_of_equiv {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ v xs ↔ WeakForcing N φ (e ∘ v) (e ∘ xs) :=
  weakForcing_iff_of_elementaryEmbedding e.toElementaryEmbedding φ v xs

/-- **Equivalent characterizations of weak forcing**: four-way equivalence relating `M ⊩* φ(xs)`,
existence of an elementary extension strongly forcing `φ`, forcing in every deciding elementary
extension, and satisfaction in every generic elementary extension for any fragment containing `φ`.
-/
theorem weakForcing_tfae (M : Type w) [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι Empty m) (xs : Fin m → M) :
    List.TFAE [
      WeakForcing M φ Empty.elim xs,
      ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B),
        StrongForcing B φ Empty.elim (j ∘ xs),
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B),
        Decides B φ Empty.elim (j ∘ xs) → StrongForcing B φ Empty.elim (j ∘ xs),
      ∀ (A : FragmentInf L ι), (⟨m, φ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A →
        ∀ (G : Type (max u v uι w)) [L.Structure G] (j : M ↪ₑ[L] G),
          IsGeneric A G → φ.Realize Empty.elim (j ∘ xs)
    ] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨B, _, j, hB⟩ := (weakForcing_iff_exists_strongForcing φ Empty.elim xs).1 h
    rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at hB; exact ⟨B, inferInstance, j, hB⟩
  tfae_have 2 → 3 := fun ⟨B, _, j₁, hB⟩ C _ j₂ hdec ↦ by
    have hC := strongForcing_of_decides j₁ j₂
      (by rwa [Subsingleton.elim (⇑j₁ ∘ Empty.elim) Empty.elim] : StrongForcing B φ _ _)
      (by rwa [Subsingleton.elim (⇑j₂ ∘ Empty.elim) Empty.elim] : Decides C φ _ _)
    rwa [Subsingleton.elim (⇑j₂ ∘ Empty.elim) Empty.elim] at hC
  tfae_have 3 → 4 := fun h3 A hφ G _ j hG ↦ by
    have h1 : WeakForcing M φ Empty.elim xs :=
      (strongForcing_not φ.not Empty.elim xs).2 fun B _ k hBnot ↦ by
        rw [Subsingleton.elim (⇑k ∘ Empty.elim) Empty.elim] at hBnot
        exact not_strongForcing_and_not φ Empty.elim (k ∘ xs) ⟨h3 B k (Or.inr hBnot), hBnot⟩
    obtain ⟨_, _, k, hB⟩ := (weakForcing_iff_exists_strongForcing φ Empty.elim xs).1 h1
    have hSG := strongForcing_of_decides k j hB
      (by rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim]; exact hG hφ (j ∘ xs))
    rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at hSG
    exact (generic_forcing_iff_realize hG hφ (j ∘ xs)).1 hSG
  tfae_have 4 → 1 := fun h4 ↦ by
    obtain ⟨G, _, j, hG⟩ := exists_generic_elementaryExtension M (FragmentInf.ofFormula φ)
    have hSG : StrongForcing G φ (⇑j ∘ Empty.elim) (j ∘ xs) := by
      rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim]
      exact (generic_forcing_iff_realize hG (FragmentInf.mem_ofFormula φ) (j ∘ xs)).2
        (h4 _ (FragmentInf.mem_ofFormula φ) G j hG)
    exact weakForcing_of_exists_strongForcing j hSG
  tfae_finish

section WeakForcingClauses

variable {M : Type w} [L.Structure M] {m : ℕ}

private theorem strongForcing_not_of_not_weakForcing {φ : ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} (hn : ¬ WeakForcing M φ v xs) : StrongForcing M φ.not v xs := by
  rw [weakForcing_iff_exists_strongForcing] at hn; push Not at hn
  exact (strongForcing_not φ v xs).2 fun B _ j ↦ hn B _ j

@[simp] theorem weakForcing_not (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ.not v xs ↔ ¬ WeakForcing M φ v xs := by
  refine ⟨fun hnot hpos ↦ ?_, fun hn ↦ (strongForcing_not_of_not_weakForcing hn).toWeakForcing⟩
  obtain ⟨_, _, j₁, hB₁⟩ := (weakForcing_iff_exists_strongForcing φ.not v xs).1 hnot
  obtain ⟨_, _, j₂, hB₂⟩ := (weakForcing_iff_exists_strongForcing φ v xs).1 hpos
  exact not_strongForcing_and_not φ _ _ ⟨strongForcing_of_decides j₂ j₁ hB₂ (Or.inr hB₁), hB₁⟩

/-- **Weak forcing decides every formula**. -/
theorem weakForcing_or_not (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ v xs ∨ WeakForcing M φ.not v xs := by rw [weakForcing_not]; exact em _

theorem finitary_weakForcing_iff_realize {φ : ForcingFormula L ι α m} (hφ : φ.IsFinitary)
    (v : α → M) (xs : Fin m → M) : WeakForcing M φ v xs ↔ φ.Realize v xs := by
  rw [weakForcing_def, finitary_forcing_iff_realize (φ := φ.not.not) hφ]; simp

@[simp] theorem weakForcing_falsum (v : α → M) (xs : Fin m → M) :
    WeakForcing M (.falsum : ForcingFormula L ι α m) v xs ↔ False :=
  finitary_weakForcing_iff_realize (by simp) v xs

@[simp] theorem weakForcing_equal (t₁ t₂ : L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    WeakForcing M (.equal t₁ t₂ : ForcingFormula L ι α m) v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  finitary_weakForcing_iff_realize (by simp) v xs

@[simp] theorem weakForcing_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m))
    (v : α → M) (xs : Fin m → M) :
    WeakForcing M (.rel R ts : ForcingFormula L ι α m) v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) :=
  finitary_weakForcing_iff_realize (by simp) v xs

@[simp] theorem weakForcing_or (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M (.or φ ψ) v xs ↔ WeakForcing M φ v xs ∨ WeakForcing M ψ v xs := by
  simp only [weakForcing_iff_exists_strongForcing, strongForcing_or]
  exact ⟨fun ⟨B, iB, j, h⟩ ↦ h.elim (fun h₁ ↦ Or.inl ⟨B, iB, j, h₁⟩)
      (fun h₂ ↦ Or.inr ⟨B, iB, j, h₂⟩),
    fun h ↦ h.elim (fun ⟨B, iB, j, h₁⟩ ↦ ⟨B, iB, j, Or.inl h₁⟩)
      (fun ⟨B, iB, j, h₂⟩ ↦ ⟨B, iB, j, Or.inr h₂⟩)⟩

@[simp] theorem weakForcing_iSup (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M (.iSup φs) v xs ↔ ∃ i, WeakForcing M (φs i) v xs := by
  simp only [weakForcing_iff_exists_strongForcing, strongForcing_iSup]
  exact ⟨fun ⟨B, iB, j, i, h⟩ ↦ ⟨i, B, iB, j, h⟩, fun ⟨i, B, iB, j, h⟩ ↦ ⟨B, iB, j, i, h⟩⟩

private theorem strongForcing_and_of_weakForcing {φ ψ : ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} (h₁ : WeakForcing M φ v xs) (h₂ : WeakForcing M ψ v xs) :
    StrongForcing M (.and φ ψ) v xs :=
  (strongForcing_and φ ψ v xs).2 fun _ _ j ↦
    ⟨(weakForcing_iff_exists_strongForcing φ _ _).1
        ((weakForcing_iff_of_elementaryEmbedding j φ v xs).1 h₁),
      (weakForcing_iff_exists_strongForcing ψ _ _).1
        ((weakForcing_iff_of_elementaryEmbedding j ψ v xs).1 h₂)⟩

@[simp] theorem weakForcing_and (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M (.and φ ψ) v xs ↔ WeakForcing M φ v xs ∧ WeakForcing M ψ v xs := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ (strongForcing_and_of_weakForcing h₁ h₂).toWeakForcing⟩
  obtain ⟨B, _, j, hB⟩ := (weakForcing_iff_exists_strongForcing (.and φ ψ) v xs).1 h
  obtain ⟨⟨_, _, k₁, hC₁⟩, ⟨_, _, k₂, hC₂⟩⟩ := (strongForcing_and φ ψ _ _).1 hB B (.refl L B)
  exact ⟨weakForcing_of_exists_strongForcing (k₁.comp j) hC₁,
    weakForcing_of_exists_strongForcing (k₂.comp j) hC₂⟩

private theorem strongForcing_iInf_of_weakForcing {φs : ι → ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} (h : ∀ i, WeakForcing M (φs i) v xs) :
    StrongForcing M (.iInf φs) v xs :=
  (strongForcing_iInf φs v xs).2 fun _ _ j i ↦
    (weakForcing_iff_exists_strongForcing (φs i) _ _).1
      ((weakForcing_iff_of_elementaryEmbedding j (φs i) v xs).1 (h i))

@[simp] theorem weakForcing_iInf (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcing M (.iInf φs) v xs ↔ ∀ i, WeakForcing M (φs i) v xs := by
  refine ⟨fun h i ↦ ?_, fun h ↦ (strongForcing_iInf_of_weakForcing h).toWeakForcing⟩
  obtain ⟨B, _, j, hB⟩ := (weakForcing_iff_exists_strongForcing (.iInf φs) v xs).1 h
  obtain ⟨_, _, k, hC⟩ := (strongForcing_iInf φs _ _).1 hB B (.refl L B) i
  exact weakForcing_of_exists_strongForcing (k.comp j) hC

theorem WeakForcing.ex_of_exists {B : Type w₁} [L.Structure B] (j : M ↪ₑ[L] B)
    {φ : ForcingFormula L ι α (m + 1)} {v : α → M} {xs : Fin m → M} (b : B)
    (hb : WeakForcing B φ (j ∘ v) (Fin.snoc (j ∘ xs) b)) : WeakForcing M φ.ex v xs := by
  obtain ⟨C, _, k, hC⟩ := (weakForcing_iff_exists_strongForcing φ _ _).1 hb
  have hCex : StrongForcing C φ.ex ((k.comp j) ∘ v) ((k.comp j) ∘ xs) := by
    rw [strongForcing_ex]; exact ⟨k b, by rw [Fin.comp_snoc] at hC; exact hC⟩
  exact weakForcing_of_exists_strongForcing (k.comp j) hCex

theorem weakForcing_ex_iff_universe (φ : ForcingFormula L ι α (m + 1)) (v : α → M)
    (xs : Fin m → M) :
    WeakForcing M φ.ex v xs ↔
      ∃ (B : Type (max u v w w₁)) (_ : L.Structure B) (j : M ↪ₑ[L] B) (b : B),
        WeakForcing B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, j, b, hb⟩ ↦ WeakForcing.ex_of_exists j b hb⟩
  obtain ⟨B, _, j, hB⟩ :=
    (weakForcing_iff_exists_strongForcing_universe.{u, v, uι, uα, w, w₁} φ.ex v xs).1 h
  obtain ⟨b, hb⟩ := (strongForcing_ex φ _ _).1 hB
  exact ⟨B, inferInstance, j, b, hb.toWeakForcing⟩

theorem weakForcing_ex (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ.ex v xs ↔
      ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B) (b : B),
        WeakForcing B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  weakForcing_ex_iff_universe.{u, v, uι, uα, w, w} φ v xs

theorem WeakForcing.all_elim {B : Type w₁} [L.Structure B] {φ : ForcingFormula L ι α (m + 1)}
    {v : α → M} {xs : Fin m → M} (hM : WeakForcing M φ.all v xs) (j : M ↪ₑ[L] B) (b : B) :
    WeakForcing B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) := by
  obtain ⟨_, _, j₁, hB₁⟩ := (weakForcing_iff_exists_strongForcing φ.all v xs).1 hM
  obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps j₁ j
  obtain ⟨_, _, m₁, hC⟩ :=
    (strongForcing_all_iff_universe.{u, v, uι, uα, max u v w, max w w₁} φ _ _).1 hB₁ P k₁ (k₂ b)
  have hv : (⇑m₁ ∘ ⇑k₁ ∘ ⇑j₁ ∘ v) = ⇑(m₁.comp k₂) ∘ ⇑j ∘ v :=
    funext fun a ↦ congrArg m₁ (DFunLike.congr_fun hcomm (v a))
  have hsnoc : Fin.snoc (⇑m₁ ∘ ⇑k₁ ∘ ⇑j₁ ∘ xs) (m₁ (k₂ b)) =
      ⇑(m₁.comp k₂) ∘ Fin.snoc (⇑j ∘ xs) b := by
    ext r; refine Fin.lastCases (by simp) (fun r₀ ↦ ?_) r
    simp only [Fin.snoc_castSucc, Function.comp_apply, ElementaryEmbedding.comp_apply]
    exact congrArg m₁ (DFunLike.congr_fun hcomm (xs r₀))
  rw [hv, hsnoc] at hC
  exact weakForcing_of_exists_strongForcing (m₁.comp k₂) hC

private theorem strongForcing_all_of_weakForcing {φ : ForcingFormula L ι α (m + 1)}
    {v : α → M} {xs : Fin m → M}
    (h : ∀ (B : Type (max u v w w₁)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
      WeakForcing B φ (j ∘ v) (Fin.snoc (j ∘ xs) b)) : StrongForcing M φ.all v xs :=
  (strongForcing_all_iff_universe.{u, v, uι, uα, w, w₁} φ v xs).2 fun B _ j b ↦ by
    obtain ⟨C, _, k, hC⟩ := (weakForcing_iff_exists_strongForcing φ _ _).1 (h B j b)
    exact ⟨C, inferInstance, k, by rw [Fin.comp_snoc] at hC; exact hC⟩

theorem weakForcing_all_iff_universe (φ : ForcingFormula L ι α (m + 1)) (v : α → M)
    (xs : Fin m → M) :
    WeakForcing M φ.all v xs ↔
      ∀ (B : Type (max u v w w₁)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
        WeakForcing B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  ⟨fun h _ _ j b ↦ h.all_elim j b, fun h ↦ (strongForcing_all_of_weakForcing h).toWeakForcing⟩

theorem weakForcing_all (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    WeakForcing M φ.all v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
        WeakForcing B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  weakForcing_all_iff_universe.{u, v, uι, uα, w, w} φ v xs

/-- **Quantifier-free weak forcing is truth**: for any quantifier-free infinitary `ForcingFormula`,
weak forcing coincides with Tarski satisfaction. -/
theorem quantifierFree_weakForcing_iff_realize {φ : ForcingFormula L ι α m} (hφ : φ.IsQF)
    (v : α → M) (xs : Fin m → M) : WeakForcing M φ v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => simp
  | not _ ih => simp [ih hφ xs]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁ hφ.1 xs, ih₂ hφ.2 xs]
  | iSup _ ih =>
    simp only [weakForcing_iSup, ForcingFormula.realize_iSup]
    exact exists_congr fun i ↦ ih i (hφ i) xs
  | iInf _ ih =>
    simp only [weakForcing_iInf, ForcingFormula.realize_iInf]
    exact forall_congr' fun i ↦ ih i (hφ i) xs
  | ex _ | all _ => exact hφ.elim

/-- **Monotonicity of weak forcing relative to a first-order theory `T`**: if `M ⊨ T` and `ψ₁`
entails `ψ₂` across all models of `T` in `Type (max u v uι w)`, then `M ⊩* ψ₁ → M ⊩* ψ₂`. -/
theorem WeakForcing.of_theory_entails {T : L.Theory} (hM : M ⊨ T)
    {ψ₁ ψ₂ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hent : ∀ (N : Type (max u v uι w)) [L.Structure N], N ⊨ T →
      ∀ (v' : α → N) (xs' : Fin m → N), ψ₁.Realize v' xs' → ψ₂.Realize v' xs')
    (h₁ : WeakForcing M ψ₁ v xs) : WeakForcing M ψ₂ v xs := by
  by_contra h₂
  have h₂not : WeakForcing M ψ₂.not v xs := (weakForcing_not ψ₂ v xs).2 h₂
  let S : Set (Σ k : ℕ, ForcingFormula L ι α k) := {⟨m, ψ₁⟩, ⟨m, ψ₂.not⟩}
  have : Finite ↥S := ((Set.finite_singleton _).insert _).to_subtype
  have : Small.{uι} ↥S := small_of_injective (Finite.exists_equiv_fin ↥S).choose_spec.some.injective
  have : Small.{uι} ↥(ParamFragmentInf.ofSet S) := small_paramFragmentInf_ofSet S
  have : Small.{max u v uι w} ↥(ParamFragmentInf.ofSet S) :=
    Small.mk' ((equivShrink.{uι} ↥(ParamFragmentInf.ofSet S)).trans Equiv.ulift.{max u v w}.symm)
  obtain ⟨G, _, j, hG⟩ := exists_paramGeneric_elementaryExtension M (ParamFragmentInf.ofSet S) v
  have hGT : G ⊨ T :=
    (Theory.model_iff T).2 fun σ hσ ↦ (j.map_sentence σ).1 ((Theory.model_iff T).1 hM σ hσ)
  have hmem₁ : (⟨m, ψ₁⟩ : Σ _, _) ∈ ParamFragmentInf.ofSet S :=
    ParamFragmentInf.mem_ofSet (Or.inl rfl)
  have hmem₂ : (⟨m, ψ₂.not⟩ : Σ _, _) ∈ ParamFragmentInf.ofSet S :=
    ParamFragmentInf.mem_ofSet (Or.inr rfl)
  obtain ⟨_, _, k₁, hB₁⟩ := (weakForcing_iff_exists_strongForcing ψ₁ _ _).1
    ((weakForcing_iff_of_elementaryEmbedding j ψ₁ v xs).1 h₁)
  obtain ⟨_, _, k₂, hB₂⟩ := (weakForcing_iff_exists_strongForcing ψ₂.not _ _).1
    ((weakForcing_iff_of_elementaryEmbedding j ψ₂.not v xs).1 h₂not)
  exact (paramGeneric_forcing_iff_realize hG hmem₂ (j ∘ xs)).1
    (strongForcing_of_decides k₂ (.refl L G) hB₂ (hG hmem₂ (j ∘ xs)))
    (hent G hGT (j ∘ v) (j ∘ xs) ((paramGeneric_forcing_iff_realize hG hmem₁ (j ∘ xs)).1
      (strongForcing_of_decides k₁ (.refl L G) hB₁ (hG hmem₁ (j ∘ xs)))))

/-- **Monotonicity of weak forcing**: if `ψ₁` semantically entails `ψ₂` across all `L`-structures
in `Type (max u v uι w)`, then `M ⊩* ψ₁ → M ⊩* ψ₂`. -/
theorem WeakForcing.of_entails {ψ₁ ψ₂ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hent : ∀ (N : Type (max u v uι w)) [L.Structure N] (v' : α → N) (xs' : Fin m → N),
      ψ₁.Realize v' xs' → ψ₂.Realize v' xs')
    (h₁ : WeakForcing M ψ₁ v xs) : WeakForcing M ψ₂ v xs :=
  WeakForcing.of_theory_entails (T := ∅) ((Theory.model_iff ∅).2 fun _ h ↦ h.elim)
    (fun N _ _ v' xs' h ↦ hent N v' xs' h) h₁

end WeakForcingClauses

/-- **Genericity characterization via weak forcing of existentials**: a structure `G` is
`A`-generic if and only if every existential formula `∃ y, φ ∈ A` weakly forced by `G` is witnessed
by some element `b ∈ G` with `G ⊩* φ(xs, b)`. -/
theorem isGeneric_iff_weakForcing_ex (A : FragmentInf L ι) (G : Type w) [L.Structure G] :
    IsGeneric A G ↔
      ∀ {m : ℕ} (φ : ForcingFormula L ι Empty (m + 1)),
        (⟨m, φ.ex⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A →
        ∀ xs : Fin m → G, WeakForcing G φ.ex Empty.elim xs →
          ∃ b : G, WeakForcing G φ Empty.elim (Fin.snoc xs b) := by
  constructor
  · intro hG m φ hφ xs hw
    obtain ⟨_, _, j, hB⟩ := (weakForcing_iff_exists_strongForcing φ.ex Empty.elim xs).1 hw
    obtain ⟨b, hb⟩ :=
      (strongForcing_ex φ Empty.elim xs).1 (strongForcing_of_decides j (.refl L G) hB (hG hφ xs))
    exact ⟨b, hb.toWeakForcing⟩
  · intro hex
    have hmain : ∀ {m : ℕ} (ψ : ForcingFormula L ι Empty m),
        (⟨m, ψ⟩ : Σ m, ForcingFormula L ι Empty m) ∈ A →
        ∀ xs : Fin m → G, WeakForcing G ψ Empty.elim xs → StrongForcing G ψ Empty.elim xs := by
      intro m ψ
      induction ψ with
      | falsum => intro _ xs hw; simp at hw
      | equal _ _ | rel _ _ => intro _ xs hw; simpa using hw
      | not φ _ =>
        intro _ xs hw
        exact strongForcing_not_of_not_weakForcing ((weakForcing_not φ Empty.elim xs).1 hw)
      | and φ ψ' _ _ =>
        intro _ xs hw
        obtain ⟨h₁, h₂⟩ := (weakForcing_and φ ψ' Empty.elim xs).1 hw
        exact strongForcing_and_of_weakForcing h₁ h₂
      | or φ ψ' ih₁ ih₂ =>
        intro hψ xs hw; rw [strongForcing_or]
        rcases (weakForcing_or φ ψ' Empty.elim xs).1 hw with h₁ | h₂
        · exact Or.inl (ih₁ (A.or_left_mem' hψ) xs h₁)
        · exact Or.inr (ih₂ (A.or_right_mem' hψ) xs h₂)
      | iSup φs ih =>
        intro hψ xs hw
        obtain ⟨i, hi⟩ := (weakForcing_iSup φs Empty.elim xs).1 hw
        exact (strongForcing_iSup φs Empty.elim xs).2 ⟨i, ih i (A.iSup_mem' hψ i) xs hi⟩
      | iInf φs _ =>
        intro _ xs hw
        exact strongForcing_iInf_of_weakForcing ((weakForcing_iInf φs Empty.elim xs).1 hw)
      | ex φ ih =>
        intro hψ xs hw; obtain ⟨b, hb⟩ := hex φ hψ xs hw
        exact (strongForcing_ex φ Empty.elim xs).2 ⟨b, ih (A.ex_mem' hψ) (Fin.snoc xs b) hb⟩
      | all φ _ =>
        intro _ xs hw
        exact strongForcing_all_of_weakForcing.{u, v, uι, 0, w, w} (fun _ _ j b ↦ hw.all_elim j b)
    intro m ψ hψ xs
    rcases weakForcing_or_not ψ Empty.elim xs with hpos | hneg
    · exact Or.inl (hmain ψ hψ xs hpos)
    · exact Or.inr (hmain ψ.not (A.not_mem' hψ) xs hneg)

/-- **Invariance of weak forcing under elementary equivalence of parameter tuples**: if
`(M, Sum.elim v₁ xs₁) ≡ (N, Sum.elim v₂ xs₂)`, then `M ⊩* φ(v₁, xs₁)` iff `N ⊩* φ(v₂, xs₂)`. -/
theorem weakForcing_iff_of_tupleElementaryEquivalent {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {m : ℕ} (φ : ForcingFormula L ι α m)
    {v₁ : α → M} {xs₁ : Fin m → M} {v₂ : α → N} {xs₂ : Fin m → N}
    (heq : TupleElementaryEquivalent L (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂)) :
    WeakForcing M φ v₁ xs₁ ↔ WeakForcing N φ v₂ xs₂ := by
  obtain ⟨_, _, j₁, j₂, hcomm⟩ := exists_elementary_amalgamation_of_tuple_equiv heq
  rw [weakForcing_iff_of_elementaryEmbedding j₁ φ v₁ xs₁,
    show ⇑j₁ ∘ v₁ = ⇑j₂ ∘ v₂ from funext fun a ↦ congrFun hcomm (Sum.inl a),
    show ⇑j₁ ∘ xs₁ = ⇑j₂ ∘ xs₂ from funext fun i ↦ congrFun hcomm (Sum.inr i),
    ← weakForcing_iff_of_elementaryEmbedding j₂ φ v₂ xs₂]

/-- Parameter-free specialization of `weakForcing_iff_of_tupleElementaryEquivalent`. -/
theorem weakForcing_iff_of_tupleElementaryEquivalent_empty {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {m : ℕ} (φ : ForcingFormula L ι Empty m)
    {xs₁ : Fin m → M} {xs₂ : Fin m → N} (heq : TupleElementaryEquivalent L xs₁ xs₂) :
    WeakForcing M φ Empty.elim xs₁ ↔ WeakForcing N φ Empty.elim xs₂ := by
  refine weakForcing_iff_of_tupleElementaryEquivalent φ fun ψ ↦ ?_
  have heq' := heq (ψ.relabel (Sum.elim Empty.elim id))
  simp only [Formula.realize_relabel] at heq'
  rwa [show xs₁ ∘ Sum.elim Empty.elim id = Sum.elim Empty.elim xs₁ from by
        ext (e | i); · exact e.elim
        · rfl,
      show xs₂ ∘ Sum.elim Empty.elim id = Sum.elim Empty.elim xs₂ from by
        ext (e | i); · exact e.elim
        · rfl] at heq'

end WeakForcingSection

/-! ### 3. Canonical Weak Forcing Bridge on `FirstOrder.Language.BoundedFormulaInf` -/

section WeakForcingInfSection

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Canonical weak forcing relation on `FirstOrder.Language.BoundedFormulaInf`, transported via
`ForcingFormula.ofBoundedFormulaInf`. -/
@[expose] def WeakForcingInf (M : Type w) [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) : Prop :=
  WeakForcing M (ForcingFormula.ofBoundedFormulaInf φ) v xs

section BasicWeakForcingInf

variable {M : Type w} [L.Structure M] {m : ℕ}

theorem weakForcingInf_iff_weakForcing_ofBoundedFormulaInf
    (φ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M φ v xs ↔ WeakForcing M (ForcingFormula.ofBoundedFormulaInf φ) v xs := Iff.rfl

theorem WeakForcingInf.of_theory_entails {T : L.Theory} (hM : M ⊨ T)
    {ψ₁ ψ₂ : L.BoundedFormulaInf ι α m} {v : α → M} {xs : Fin m → M}
    (hent : ∀ (N : Type (max u v uι w)) [L.Structure N], N ⊨ T →
      ∀ (v' : α → N) (xs' : Fin m → N), ψ₁.Realize v' xs' → ψ₂.Realize v' xs')
    (h₁ : WeakForcingInf M ψ₁ v xs) : WeakForcingInf M ψ₂ v xs :=
  WeakForcing.of_theory_entails hM (fun N _ hNT v' xs' h ↦
    (ForcingFormula.realize_ofBoundedFormulaInf ψ₂ v' xs').2
      (hent N hNT v' xs' ((ForcingFormula.realize_ofBoundedFormulaInf ψ₁ v' xs').1 h))) h₁

theorem WeakForcingInf.of_entails {ψ₁ ψ₂ : L.BoundedFormulaInf ι α m} {v : α → M} {xs : Fin m → M}
    (hent : ∀ (N : Type (max u v uι w)) [L.Structure N] (v' : α → N) (xs' : Fin m → N),
      ψ₁.Realize v' xs' → ψ₂.Realize v' xs')
    (h₁ : WeakForcingInf M ψ₁ v xs) : WeakForcingInf M ψ₂ v xs :=
  WeakForcingInf.of_theory_entails (T := ∅) ((Theory.model_iff ∅).2 fun _ h ↦ h.elim)
    (fun N _ _ v' xs' h ↦ hent N v' xs' h) h₁

theorem WeakForcingInf.iff_of_theory_equiv {T : L.Theory} (hM : M ⊨ T)
    {ψ₁ ψ₂ : L.BoundedFormulaInf ι α m} {v : α → M} {xs : Fin m → M}
    (heq : ∀ (N : Type (max u v uι w)) [L.Structure N], N ⊨ T →
      ∀ (v' : α → N) (xs' : Fin m → N), ψ₁.Realize v' xs' ↔ ψ₂.Realize v' xs') :
    WeakForcingInf M ψ₁ v xs ↔ WeakForcingInf M ψ₂ v xs :=
  ⟨WeakForcingInf.of_theory_entails hM (fun N _ hNT v' xs' h ↦ (heq N hNT v' xs').1 h),
   WeakForcingInf.of_theory_entails hM (fun N _ hNT v' xs' h ↦ (heq N hNT v' xs').2 h)⟩

theorem weakForcingInf_toBoundedFormulaInf_iff
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M φ.toBoundedFormulaInf v xs ↔ WeakForcing M φ v xs :=
  ⟨WeakForcing.of_entails fun _ _ v' xs' h ↦ (ForcingFormula.realize_toBoundedFormulaInf φ v' xs').1
      ((ForcingFormula.realize_ofBoundedFormulaInf _ v' xs').1 h),
   WeakForcing.of_entails fun _ _ v' xs' h ↦ (ForcingFormula.realize_ofBoundedFormulaInf _ v' xs').2
      ((ForcingFormula.realize_toBoundedFormulaInf φ v' xs').2 h)⟩

@[simp] theorem weakForcingInf_falsum (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (.falsum : L.BoundedFormulaInf ι α m) v xs ↔ False := weakForcing_falsum v xs

@[simp] theorem weakForcingInf_bot (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (⊥ : L.BoundedFormulaInf ι α m) v xs ↔ False := weakForcing_falsum v xs

@[simp] theorem weakForcingInf_equal (t₁ t₂ : L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (.equal t₁ t₂ : L.BoundedFormulaInf ι α m) v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := weakForcing_equal t₁ t₂ v xs

@[simp] theorem weakForcingInf_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m))
    (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (.rel R ts : L.BoundedFormulaInf ι α m) v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := weakForcing_rel R ts v xs

@[simp] theorem weakForcingInf_imp (φ ψ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (φ.imp ψ) v xs ↔ (WeakForcingInf M φ v xs → WeakForcingInf M ψ v xs) := by
  have heq : WeakForcingInf M (φ.imp ψ) v xs ↔
      WeakForcing M (.or (.not (ForcingFormula.ofBoundedFormulaInf φ))
        (ForcingFormula.ofBoundedFormulaInf ψ)) v xs :=
    ⟨WeakForcing.of_entails fun _ _ v' xs' h ↦ by
      rw [ForcingFormula.realize_ofBoundedFormulaInf, BoundedFormulaInf.realize_imp] at h
      simpa only [ForcingFormula.realize_or, ForcingFormula.realize_not,
        ForcingFormula.realize_ofBoundedFormulaInf] using imp_iff_not_or.1 h,
     WeakForcing.of_entails fun _ _ v' xs' h ↦ by
      simp only [ForcingFormula.realize_or, ForcingFormula.realize_not,
        ForcingFormula.realize_ofBoundedFormulaInf] at h
      rw [ForcingFormula.realize_ofBoundedFormulaInf, BoundedFormulaInf.realize_imp]
      exact imp_iff_not_or.2 h⟩
  rw [heq, weakForcing_or, weakForcing_not, ← imp_iff_not_or]; rfl

@[simp] theorem weakForcingInf_not (φ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M φ.not v xs ↔ ¬ WeakForcingInf M φ v xs := by
  simpa only [BoundedFormulaInf.not, weakForcingInf_falsum, imp_false] using
    weakForcingInf_imp φ .falsum v xs

@[simp] theorem weakForcingInf_top (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (⊤ : L.BoundedFormulaInf ι α m) v xs ↔ True := by
  rw [BoundedFormulaInf.top_def, weakForcingInf_not, weakForcingInf_falsum, not_false_eq_true]

@[simp] theorem weakForcingInf_inf (φ ψ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (φ ⊓ ψ) v xs ↔ WeakForcingInf M φ v xs ∧ WeakForcingInf M ψ v xs := by
  rw [BoundedFormulaInf.inf_def]
  simp only [weakForcingInf_not, weakForcingInf_imp, not_imp, not_not]

@[simp] theorem weakForcingInf_sup (φ ψ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (φ ⊔ ψ) v xs ↔ WeakForcingInf M φ v xs ∨ WeakForcingInf M ψ v xs := by
  rw [BoundedFormulaInf.sup_def]
  simp only [weakForcingInf_imp, weakForcingInf_not, imp_iff_not_or, not_not]

@[simp] theorem weakForcingInf_iff (φ ψ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M (φ.iff ψ) v xs ↔ (WeakForcingInf M φ v xs ↔ WeakForcingInf M ψ v xs) := by
  rw [BoundedFormulaInf.iff_def, weakForcingInf_inf, weakForcingInf_imp, weakForcingInf_imp,
    ← _root_.iff_def]

@[simp] theorem weakForcingInf_iSup (φs : ι → L.BoundedFormulaInf ι α m) (v : α → M)
    (xs : Fin m → M) : WeakForcingInf M (.iSup φs) v xs ↔ ∃ i, WeakForcingInf M (φs i) v xs :=
  weakForcing_iSup (fun i ↦ ForcingFormula.ofBoundedFormulaInf (φs i)) v xs

@[simp] theorem weakForcingInf_iInf (φs : ι → L.BoundedFormulaInf ι α m) (v : α → M)
    (xs : Fin m → M) : WeakForcingInf M (.iInf φs) v xs ↔ ∀ i, WeakForcingInf M (φs i) v xs :=
  weakForcing_iInf (fun i ↦ ForcingFormula.ofBoundedFormulaInf (φs i)) v xs

theorem weakForcingInf_all_iff_universe (φ : L.BoundedFormulaInf ι α (m + 1)) (v : α → M)
    (xs : Fin m → M) :
    WeakForcingInf M φ.all v xs ↔
      ∀ (B : Type (max u v w w₁)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
        WeakForcingInf B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  weakForcing_all_iff_universe.{u, v, uι, uα, w, w₁} (ForcingFormula.ofBoundedFormulaInf φ) v xs

theorem weakForcingInf_all (φ : L.BoundedFormulaInf ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M φ.all v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
        WeakForcingInf B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  weakForcingInf_all_iff_universe.{u, v, uι, uα, w, w} φ v xs

theorem WeakForcingInf.all_elim {B : Type w₁} [L.Structure B] {φ : L.BoundedFormulaInf ι α (m + 1)}
    {v : α → M} {xs : Fin m → M} (hM : WeakForcingInf M φ.all v xs) (j : M ↪ₑ[L] B) (b : B) :
    WeakForcingInf B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) := WeakForcing.all_elim hM j b

theorem weakForcingInf_ex_iff_universe (φ : L.BoundedFormulaInf ι α (m + 1)) (v : α → M)
    (xs : Fin m → M) :
    WeakForcingInf M φ.ex v xs ↔
      ∃ (B : Type (max u v w w₁)) (_ : L.Structure B) (j : M ↪ₑ[L] B) (b : B),
        WeakForcingInf B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  weakForcing_ex_iff_universe.{u, v, uι, uα, w, w₁} (ForcingFormula.ofBoundedFormulaInf φ) v xs

theorem weakForcingInf_ex (φ : L.BoundedFormulaInf ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M φ.ex v xs ↔
      ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B) (b : B),
        WeakForcingInf B φ (j ∘ v) (Fin.snoc (j ∘ xs) b) :=
  weakForcingInf_ex_iff_universe.{u, v, uι, uα, w, w} φ v xs

theorem WeakForcingInf.ex_of_exists {B : Type w₁} [L.Structure B] (j : M ↪ₑ[L] B)
    {φ : L.BoundedFormulaInf ι α (m + 1)} {v : α → M} {xs : Fin m → M} (b : B)
    (hb : WeakForcingInf B φ (j ∘ v) (Fin.snoc (j ∘ xs) b)) : WeakForcingInf M φ.ex v xs :=
  WeakForcing.ex_of_exists j b hb

theorem weakForcingInf_finitary_iff_realize (φ : L.BoundedFormula α m) (v : α → M)
    (xs : Fin m → M) :
    WeakForcingInf M (φ.toInf : L.BoundedFormulaInf ι α m) v xs ↔ φ.Realize v xs :=
  (finitary_weakForcing_iff_realize (ForcingFormula.isFinitary_ofBoundedFormula φ) v xs).trans
    (ForcingFormula.realize_ofBoundedFormula φ v xs)

theorem weakForcingInf_isQF_iff_realize {φ : L.BoundedFormulaInf ι α m} (hφ : IsInfQF φ)
    (v : α → M) (xs : Fin m → M) : WeakForcingInf M φ v xs ↔ φ.Realize v xs :=
  (quantifierFree_weakForcing_iff_realize
    ((ForcingFormula.isQF_ofBoundedFormulaInf_iff φ).2 hφ) v xs).trans
    (ForcingFormula.realize_ofBoundedFormulaInf φ v xs)

end BasicWeakForcingInf

theorem weakForcingInf_iff_of_elementaryEmbedding {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N) {m : ℕ}
    (φ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    WeakForcingInf M φ v xs ↔ WeakForcingInf N φ (j ∘ v) (j ∘ xs) :=
  weakForcing_iff_of_elementaryEmbedding j (ForcingFormula.ofBoundedFormulaInf φ) v xs

theorem weakForcingInf_iff_of_tupleElementaryEquivalent {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {m : ℕ} (φ : L.BoundedFormulaInf ι α m)
    {v₁ : α → M} {xs₁ : Fin m → M} {v₂ : α → N} {xs₂ : Fin m → N}
    (heq : TupleElementaryEquivalent L (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂)) :
    WeakForcingInf M φ v₁ xs₁ ↔ WeakForcingInf N φ v₂ xs₂ :=
  weakForcing_iff_of_tupleElementaryEquivalent (ForcingFormula.ofBoundedFormulaInf φ) heq

theorem weakForcingInf_iff_of_tupleElementaryEquivalent_empty {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {m : ℕ} (φ : L.BoundedFormulaInf ι Empty m)
    {xs₁ : Fin m → M} {xs₂ : Fin m → N} (heq : TupleElementaryEquivalent L xs₁ xs₂) :
    WeakForcingInf M φ Empty.elim xs₁ ↔ WeakForcingInf N φ Empty.elim xs₂ :=
  weakForcing_iff_of_tupleElementaryEquivalent_empty (ForcingFormula.ofBoundedFormulaInf φ) heq

end WeakForcingInfSection

end Papers.arxiv_2209_05615
