module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri, "Some
   results on pseudo MV-algebras with square roots", arXiv:2210.09350v1,
   https://arxiv.org/abs/2210.09350v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Equivalence
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.Order.Atoms

/-!
# Shared Paper-Local Definitions for `arxiv-2210.09350`

This module introduces the paper-local predicates, first-order algebraic signatures, and equational
variety definitions for Anatolij Dvurečenskij and Omid Zahiri, *"Some results on pseudo MV-algebras
with square roots"* (`arXiv:2210.09350`), built directly on top of canonical `PaperLib` and
`Mathlib` pseudo MV-algebra carriers (`PseudoMVAlgebra`, `PseudoMVAlgebra.IsWeakSquareRoot`,
`PseudoMVAlgebra.IsSquareRoot`, `PseudoMVAlgebra.IsStrictSquareRoot`, `PseudoMVIdeal`, and
`FirstOrder.Language.FinEquation`).

All declarations live strictly inside `namespace Papers.«arxiv-2210.09350»`.

## Main declarations

- `IsStandardSquareRoot`, `IsStrictWeakSquareRoot`, `HasStrictWeakSquareRoot`: paper-specific
  square-root variants from Definitions 3.2 and 4.1 (`(Sq4)` and strict weak square roots).
- `IsRInvariantIdeal`, `IsBooleanIdeal`, `PreservesSquareRoots`: invariant and Boolean ideals
  (Section 3, Proposition 3.11) and square-root-preserving homomorphisms.
- `IsDirectlyIndecomposable`, `IsAtomless`, `IsStronglyAtomless`, `IsCyclicOfOrder`:
  indecomposability, atomlessness, Belluce-style strong atomlessness, and cyclic elements.
- `pmvLanguage`, `pmvRootLanguage`, `pmvFinEquations`, `pmvRootWSQEquations`,
  `pmvRootSQEquations`, `pmvRootStrictSQEquations`, `pmvRootSubmulSQEquations`,
  `boolRootEquations`, and their bundled equational model classes.
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra FirstOrder FirstOrder.Language CategoryTheory

public section

section Predicates

section BasicPredicates

variable {M : Type*} [PseudoMVAlgebra M]

/-- A square root (or weak square root) `r : M → M` is *standard* (Definition 3.2 (Sq4)) if
`r(x) ⊙ r(0) = r(0) ⊙ r(x)` for all `x ∈ M`. -/
def IsStandardSquareRoot (r : M → M) : Prop :=
  ∀ x : M, pMul (r x) (r 0) = pMul (r 0) (r x)

/-- Unfolding characterization of `IsStandardSquareRoot`. -/
@[simp]
lemma isStandardSquareRoot_iff (r : M → M) :
    IsStandardSquareRoot r ↔ ∀ x : M, pMul (r x) (r 0) = pMul (r 0) (r x) :=
  Iff.rfl

/-- A weak square root `r : M → M` is a *strict weak square root* (Definition 4.1) if
`r 0 = pNegL (r 0)`. -/
def IsStrictWeakSquareRoot (r : M → M) : Prop :=
  IsWeakSquareRoot r ∧ r 0 = pNegL (r 0)

/-- Unfolding characterization of `IsStrictWeakSquareRoot`. -/
@[simp]
lemma isStrictWeakSquareRoot_iff (r : M → M) :
    IsStrictWeakSquareRoot r ↔ IsWeakSquareRoot r ∧ r 0 = pNegL (r 0) :=
  Iff.rfl

/-- Right-negation characterization of `IsStrictWeakSquareRoot`. -/
theorem isStrictWeakSquareRoot_iff_pNegR (r : M → M) :
    IsStrictWeakSquareRoot r ↔ IsWeakSquareRoot r ∧ r 0 = pNegR (r 0) :=
  ⟨fun h ↦ ⟨h.1, h.2.trans h.1.pNegL_apply_zero_eq_pNegR⟩,
   fun h ↦ ⟨h.1, h.2.trans h.1.pNegL_apply_zero_eq_pNegR.symm⟩⟩

/-- Every `IsStrictSquareRoot` is an `IsStrictWeakSquareRoot`. -/
theorem IsStrictSquareRoot.isStrictWeakSquareRoot {r : M → M} (hr : IsStrictSquareRoot r) :
    IsStrictWeakSquareRoot r :=
  ⟨hr.isWeakSquareRoot, hr.apply_zero_eq_pNegL⟩

end BasicPredicates

section ExplicitAlgebraPredicates

/-- Existence of a strict weak square root on `M`. -/
def HasStrictWeakSquareRoot (M : Type*) [PseudoMVAlgebra M] : Prop :=
  ∃ r : M → M, IsStrictWeakSquareRoot r

/-- Unfolding characterization of `HasStrictWeakSquareRoot`. -/
@[simp]
lemma hasStrictWeakSquareRoot_iff {M : Type*} [PseudoMVAlgebra M] :
    HasStrictWeakSquareRoot M ↔ ∃ r : M → M, IsStrictWeakSquareRoot r :=
  Iff.rfl

/-- Every `HasStrictSquareRoot` implies `HasStrictWeakSquareRoot`. -/
theorem HasStrictSquareRoot.hasStrictWeakSquareRoot {M : Type*} [PseudoMVAlgebra M]
    (h : HasStrictSquareRoot M) : HasStrictWeakSquareRoot M :=
  let ⟨r, hr⟩ := h
  ⟨r, IsStrictSquareRoot.isStrictWeakSquareRoot hr⟩

section IdealAndHomPredicates

variable {M : Type*} [PseudoMVAlgebra M]

/-- An ideal `I` of `M` is *`r`-invariant* if `r '' I ⊆ I`, i.e. `x ∈ I → r x ∈ I`. -/
def IsRInvariantIdeal (r : M → M) (I : PseudoMVIdeal M) : Prop :=
  ∀ x : M, x ∈ I → r x ∈ I

/-- Unfolding characterization of `IsRInvariantIdeal`. -/
@[simp]
lemma isRInvariantIdeal_iff (r : M → M) (I : PseudoMVIdeal M) :
    IsRInvariantIdeal r I ↔ ∀ x : M, x ∈ I → r x ∈ I :=
  Iff.rfl

/-- An ideal `I` of `M` is a *Boolean ideal* (Proposition 3.11) if `x ⊓ x^~ ∈ I` for all
`x ∈ M`. -/
def IsBooleanIdeal (I : PseudoMVIdeal M) : Prop :=
  ∀ x : M, x ⊓ pNegR x ∈ I

/-- Unfolding characterization of `IsBooleanIdeal`. -/
@[simp]
lemma isBooleanIdeal_iff (I : PseudoMVIdeal M) :
    IsBooleanIdeal I ↔ ∀ x : M, x ⊓ pNegR x ∈ I :=
  Iff.rfl

/-- Equivalence of `x ⊓ x^~ ∈ I` and `x ⊓ x^- ∈ I` in a normal ideal, and hence quotient
characterization of Boolean ideals as ideals with Boolean quotient. -/
theorem isBooleanIdeal_iff_forall_isBooleanElement_quotientMk (I : PseudoMVIdeal M)
    [I.IsNormalClass] :
    IsBooleanIdeal I ↔ ∀ x : M, IsBooleanElement (I.quotientMk x) := by
  refine ⟨fun hI x ↦ ?_, fun hq x ↦ ?_⟩
  · rw [isBooleanElement_iff_inf_pNegR_eq_zero, ← I.quotientMk_pNegR, ← I.quotientMk_inf,
      I.quotientMk_eq_zero_iff]
    exact hI x
  · rw [← I.quotientMk_eq_zero_iff, I.quotientMk_inf, I.quotientMk_pNegR]
    exact (isBooleanElement_iff_inf_pNegR_eq_zero (I.quotientMk x)).mp (hq x)

/-- Left-negation variant `∀ x, x ⊓ x^- ∈ I` for normal ideals. -/
theorem isBooleanIdeal_iff_pNegL (I : PseudoMVIdeal M) [I.IsNormalClass] :
    IsBooleanIdeal I ↔ ∀ x : M, x ⊓ pNegL x ∈ I := by
  rw [isBooleanIdeal_iff_forall_isBooleanElement_quotientMk]
  refine ⟨fun hq x ↦ ?_, fun hq x ↦ ?_⟩
  · rw [← I.quotientMk_eq_zero_iff, I.quotientMk_inf, I.quotientMk_pNegL]
    exact (isBooleanElement_iff_inf_pNegL_eq_zero (I.quotientMk x)).mp (hq x)
  · rw [isBooleanElement_iff_inf_pNegL_eq_zero, ← I.quotientMk_pNegL, ← I.quotientMk_inf,
      I.quotientMk_eq_zero_iff]
    exact hq x

/-- An element `a : M` is *cyclic of order `n`* (`0 < n`) if `n • a` is defined in the partial
addition on `M` and equals `1`. -/
def IsCyclicOfOrder (n : ℕ) (a : M) : Prop :=
  0 < n ∧ IsPartialNSMulDefined n a ∧ n • a = 1

/-- Unfolding characterization of `IsCyclicOfOrder`. -/
@[simp]
lemma isCyclicOfOrder_iff (n : ℕ) (a : M) :
    IsCyclicOfOrder n a ↔ 0 < n ∧ IsPartialNSMulDefined n a ∧ n • a = 1 :=
  Iff.rfl

end IdealAndHomPredicates

/-- A pseudo MV-algebra homomorphism `f : PseudoMVHom M₁ M₂` *preserves square roots* with respect
to `r₁` and `r₂` if `f (r₁ x) = r₂ (f x)` for all `x ∈ M₁`. -/
def PreservesSquareRoots {M₁ M₂ : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    (f : PseudoMVHom M₁ M₂) (r₁ : M₁ → M₁) (r₂ : M₂ → M₂) : Prop :=
  ∀ x : M₁, f (r₁ x) = r₂ (f x)

/-- Unfolding characterization of `PreservesSquareRoots`. -/
@[simp]
lemma preservesSquareRoots_iff {M₁ M₂ : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    (f : PseudoMVHom M₁ M₂) (r₁ : M₁ → M₁) (r₂ : M₂ → M₂) :
    PreservesSquareRoots f r₁ r₂ ↔ ∀ x : M₁, f (r₁ x) = r₂ (f x) :=
  Iff.rfl

/-- A pseudo MV-algebra `M` is *atomless* if it contains no order atoms. -/
def IsAtomless (M : Type*) [PseudoMVAlgebra M] : Prop :=
  ∀ a : M, ¬ IsAtom a

/-- Unfolding characterization of `IsAtomless`. -/
@[simp]
lemma isAtomless_iff {M : Type*} [PseudoMVAlgebra M] : IsAtomless M ↔ ∀ a : M, ¬ IsAtom a :=
  Iff.rfl

end ExplicitAlgebraPredicates

section UniversePolymorphicPredicates

universe u

/-- A pseudo MV-algebra `M : Type u` is *directly indecomposable* if whenever `M ≃ M₁ × M₂`,
one of `M₁` or `M₂` is subsingleton (degenerate). -/
def IsDirectlyIndecomposable (M : Type u) [PseudoMVAlgebra M] : Prop :=
  ∀ {M₁ M₂ : Type u} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂],
    Nonempty (PseudoMVEquiv M (M₁ × M₂)) → Subsingleton M₁ ∨ Subsingleton M₂

/-- Unfolding characterization of `IsDirectlyIndecomposable`. -/
lemma isDirectlyIndecomposable_iff (M : Type u) [PseudoMVAlgebra M] :
    IsDirectlyIndecomposable M ↔
      ∀ {M₁ M₂ : Type u} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂],
        Nonempty (PseudoMVEquiv M (M₁ × M₂)) → Subsingleton M₁ ∨ Subsingleton M₂ :=
  Iff.rfl

/-- A pseudo MV-algebra `M` is directly indecomposable iff its Boolean skeleton is `{0, 1}`. -/
theorem isDirectlyIndecomposable_iff_forall_isBooleanElement (M : Type u) [PseudoMVAlgebra M] :
    IsDirectlyIndecomposable M ↔ ∀ b : M, IsBooleanElement b → b = 0 ∨ b = 1 := by
  refine ⟨fun h b hb ↦ ?_, fun h M₁ M₂ _ _ ⟨e⟩ ↦ ?_⟩
  · by_contra hne
    push Not at hne
    rcases h (M₁ := IntervalZero M b) (M₂ := IntervalZero M (pNegL b))
        ⟨hb.prodIntervalZeroEquiv⟩ with h1 | h2
    · exact hne.1
        (congr_arg IntervalZero.val (Subsingleton.elim ⟨b, le_rfl⟩ (0 : IntervalZero M b)))
    · have h0 : (⟨pNegL b, le_rfl⟩ : IntervalZero M (pNegL b)) = 0 := Subsingleton.elim _ _
      have hbl : pNegL b = 0 := congr_arg IntervalZero.val h0
      exact hne.2 ((pNegL_eq_zero_iff b).mp hbl)
  · let b : M := e.symm (1, 0)
    have hb : IsBooleanElement b := by
      rw [isBooleanElement_iff]
      apply e.injective
      change e (b + b) = e b
      rw [map_add, PseudoMVEquiv.apply_symm_apply]
      ext <;> simp
    rcases h b hb with hb0 | hb1
    · left
      have h0 : (1, (0 : M₂)) = e b := (PseudoMVEquiv.apply_symm_apply e (1, 0)).symm
      rw [hb0, map_zero] at h0
      have h10 : (1 : M₁) = 0 := by simpa using congr_arg Prod.fst h0
      exact subsingleton_iff_one_eq_zero.mpr h10
    · right
      have h0 : (1, (0 : M₂)) = e b := (PseudoMVEquiv.apply_symm_apply e (1, 0)).symm
      rw [hb1, map_one] at h0
      have h12 : (1 : M₂) = 0 := by simpa using (congr_arg Prod.snd h0).symm
      exact subsingleton_iff_one_eq_zero.mpr h12

/-- A pseudo MV-algebra `M` is *strongly atomless* if for every `x ≠ 0`, there is a normal prime
ideal `P` such that `x ∉ P` and `x / P` is not an atom in `M / P`. -/
def IsStronglyAtomless (M : Type u) [PseudoMVAlgebra M] : Prop :=
  ∀ x : M, x ≠ 0 →
    ∃ P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal},
      x ∉ P.1 ∧ ¬ IsAtom (P.1.quotientMk x)

/-- Unfolding characterization of `IsStronglyAtomless`. -/
lemma isStronglyAtomless_iff (M : Type u) [PseudoMVAlgebra M] :
    IsStronglyAtomless M ↔
      ∀ x : M, x ≠ 0 →
        ∃ P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal},
          x ∉ P.1 ∧ ¬ IsAtom (P.1.quotientMk x) :=
  Iff.rfl

/-- Unbundled normal-prime ideal formulation of `IsStronglyAtomless`. -/
theorem isStronglyAtomless_iff_exists (M : Type u) [PseudoMVAlgebra M] :
    IsStronglyAtomless M ↔
      ∀ x : M, x ≠ 0 →
        ∃ (P : PseudoMVIdeal M) (_ : P.IsNormalClass), P.IsPrime ∧
          x ∉ P ∧ ¬ IsAtom (P.quotientMk x) := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨P, hP, hna⟩ := h x hx
    exact ⟨P.1, inferInstance, P.2.1, hP, hna⟩
  · obtain ⟨P, _, hprime, hxP, hna⟩ := h x hx
    exact ⟨⟨P, hprime, (P.isNormalClass_iff).mp inferInstance⟩, hxP, hna⟩

end UniversePolymorphicPredicates

end Predicates

section EquationalSignatures

universe w

/-! ### First-Order Algebraic Signatures and Equational Varieties -/

/-- Function symbols for the pseudo MV-algebra language `(⊕, ^-, ^~, 0, 1)`. -/
inductive PMVFunc : ℕ → Type
  | add : PMVFunc 2
  | pNegL : PMVFunc 1
  | pNegR : PMVFunc 1
  | zero : PMVFunc 0
  | one : PMVFunc 0
  deriving DecidableEq

/-- First-order algebraic language `pmvLanguage` of type `(2, 1, 1, 0, 0)`. -/
@[reducible, expose]
def pmvLanguage : Language.{0, 0} where
  Functions := PMVFunc
  Relations _ := Empty

/-- Function symbols for the expanded language `(⊕, ^-, ^~, r, 0, 1)` of type
`(2, 1, 1, 1, 0, 0)`. -/
inductive PMVRootFunc : ℕ → Type
  | add : PMVRootFunc 2
  | pNegL : PMVRootFunc 1
  | pNegR : PMVRootFunc 1
  | root : PMVRootFunc 1
  | zero : PMVRootFunc 0
  | one : PMVRootFunc 0
  deriving DecidableEq

/-- First-order algebraic language `pmvRootLanguage` of type `(2, 1, 1, 1, 0, 0)`. -/
@[reducible, expose]
def pmvRootLanguage : Language.{0, 0} where
  Functions := PMVRootFunc
  Relations _ := Empty

instance : pmvLanguage.IsAlgebraic :=
  fun _ ↦ (inferInstance : IsEmpty Empty)

instance : pmvRootLanguage.IsAlgebraic :=
  fun _ ↦ (inferInstance : IsEmpty Empty)

/-- Bundled term helper for binary `pmvLanguage` addition. -/
@[expose]
def pmvAddTerm {α : Type*} (t₁ t₂ : pmvLanguage.Term α) : pmvLanguage.Term α :=
  Term.func (L := pmvLanguage) PMVFunc.add ![t₁, t₂]

/-- Bundled term helper for left negation in `pmvLanguage`. -/
@[expose]
def pmvNegLTerm {α : Type*} (t : pmvLanguage.Term α) : pmvLanguage.Term α :=
  Term.func (L := pmvLanguage) PMVFunc.pNegL ![t]

/-- Bundled term helper for right negation in `pmvLanguage`. -/
@[expose]
def pmvNegRTerm {α : Type*} (t : pmvLanguage.Term α) : pmvLanguage.Term α :=
  Term.func (L := pmvLanguage) PMVFunc.pNegR ![t]

/-- Constant `0` term in `pmvLanguage`. -/
@[expose]
def pmvZeroTerm {α : Type*} : pmvLanguage.Term α :=
  Term.func (L := pmvLanguage) PMVFunc.zero Fin.elim0

/-- Constant `1` term in `pmvLanguage`. -/
@[expose]
def pmvOneTerm {α : Type*} : pmvLanguage.Term α :=
  Term.func (L := pmvLanguage) PMVFunc.one Fin.elim0

/-- Derived `⊙` term `x ⊙ y = (y^- ⊕ x^-)^\sim` in `pmvLanguage`. -/
@[expose]
def pmvMulTerm {α : Type*} (t₁ t₂ : pmvLanguage.Term α) : pmvLanguage.Term α :=
  pmvNegRTerm (pmvAddTerm (pmvNegLTerm t₂) (pmvNegLTerm t₁))

/-- Term helper for binary `pmvRootLanguage` addition. -/
@[expose]
def pmvRAddTerm {α : Type*} (t₁ t₂ : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  Term.func (L := pmvRootLanguage) PMVRootFunc.add ![t₁, t₂]

/-- Term helper for left negation in `pmvRootLanguage`. -/
@[expose]
def pmvRNegLTerm {α : Type*} (t : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  Term.func (L := pmvRootLanguage) PMVRootFunc.pNegL ![t]

/-- Term helper for right negation in `pmvRootLanguage`. -/
@[expose]
def pmvRNegRTerm {α : Type*} (t : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  Term.func (L := pmvRootLanguage) PMVRootFunc.pNegR ![t]

/-- Term helper for square root operation `r` in `pmvRootLanguage`. -/
@[expose]
def pmvRRootTerm {α : Type*} (t : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  Term.func (L := pmvRootLanguage) PMVRootFunc.root ![t]

/-- Constant `0` term in `pmvRootLanguage`. -/
@[expose]
def pmvRZeroTerm {α : Type*} : pmvRootLanguage.Term α :=
  Term.func (L := pmvRootLanguage) PMVRootFunc.zero Fin.elim0

/-- Constant `1` term in `pmvRootLanguage`. -/
@[expose]
def pmvROneTerm {α : Type*} : pmvRootLanguage.Term α :=
  Term.func (L := pmvRootLanguage) PMVRootFunc.one Fin.elim0

/-- Derived `⊙` term `x ⊙ y = (y^- ⊕ x^-)^\sim` in `pmvRootLanguage`. -/
@[expose]
def pmvRMulTerm {α : Type*} (t₁ t₂ : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  pmvRNegRTerm (pmvRAddTerm (pmvRNegLTerm t₂) (pmvRNegLTerm t₁))

/-- Derived left implication term `x → y = x^- ⊕ y` in `pmvRootLanguage`. -/
@[expose]
def pmvRImpLTerm {α : Type*} (t₁ t₂ : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  pmvRAddTerm (pmvRNegLTerm t₁) t₂

/-- Derived right implication term `x ⇝ y = y ⊕ x^\sim` in `pmvRootLanguage`. -/
@[expose]
def pmvRImpRTerm {α : Type*} (t₁ t₂ : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  pmvRAddTerm t₂ (pmvRNegRTerm t₁)

/-- Derived join term `x ⊔ y = x ⊕ (x^\sim ⊙ y)` in `pmvRootLanguage`. -/
@[expose]
def pmvRSupTerm {α : Type*} (t₁ t₂ : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  pmvRAddTerm t₁ (pmvRMulTerm (pmvRNegRTerm t₁) t₂)

/-- Derived meet term `x ⊓ y = x ⊙ (x^- ⊕ y)` in `pmvRootLanguage`. -/
@[expose]
def pmvRInfTerm {α : Type*} (t₁ t₂ : pmvRootLanguage.Term α) : pmvRootLanguage.Term α :=
  pmvRMulTerm t₁ (pmvRAddTerm (pmvRNegLTerm t₁) t₂)

/-- Forgetful inclusion from `pmvLanguage` to `pmvRootLanguage` on function symbols. -/
@[expose]
def pmvFuncToRoot : ∀ {n : ℕ}, PMVFunc n → PMVRootFunc n
  | _, .add => .add
  | _, .pNegL => .pNegL
  | _, .pNegR => .pNegR
  | _, .zero => .zero
  | _, .one => .one

/-- Lift a `pmvLanguage.Term α` to `pmvRootLanguage.Term α`. -/
@[expose]
def pmvTermToRoot {α : Type*} : pmvLanguage.Term α → pmvRootLanguage.Term α
  | .var a => .var a
  | .func f ts => .func (pmvFuncToRoot f) fun i ↦ pmvTermToRoot (ts i)

/-- Lift a `pmvLanguage.FinEquation` to `pmvRootLanguage.FinEquation`. -/
@[expose]
def pmvFinEqToRoot (e : pmvLanguage.FinEquation) : pmvRootLanguage.FinEquation :=
  ⟨e.1, pmvTermToRoot e.2.1, pmvTermToRoot e.2.2⟩

/-- Induces a `pmvLanguage.Structure M` from a `PseudoMVAlgebra M` instance. -/
@[instance_reducible, expose]
def pmvStructureOfPseudoMV (M : Type*) [PseudoMVAlgebra M] : pmvLanguage.Structure M where
  funMap {_} f v :=
    match f with
    | .add => v 0 + v 1
    | .pNegL => pNegL (v 0)
    | .pNegR => pNegR (v 0)
    | .zero => 0
    | .one => 1
  RelMap {_} r := Empty.elim r

/-- Induces a `pmvRootLanguage.Structure M` from `[PseudoMVAlgebra M]` and `r : M → M`. -/
@[instance_reducible, expose]
def pmvRootStructureOfPseudoMV (M : Type*) [PseudoMVAlgebra M] (r : M → M) :
    pmvRootLanguage.Structure M where
  funMap {_} f v :=
    match f with
    | .add => v 0 + v 1
    | .pNegL => pNegL (v 0)
    | .pNegR => pNegR (v 0)
    | .root => r (v 0)
    | .zero => 0
    | .one => 1
  RelMap {_} r := Empty.elim r

/-- Bundled `pmvLanguage` structure associated to a `PseudoMVAlgebra M`. -/
@[expose]
def pmvBundledOfPseudoMV (M : Type w) [PseudoMVAlgebra M] :
    Bundled.{w} pmvLanguage.Structure :=
  ⟨M, pmvStructureOfPseudoMV M⟩

/-- Bundled `pmvRootLanguage` structure associated to `PseudoMVAlgebra M` and `r : M → M`. -/
@[expose]
def pmvRootBundledOfPseudoMV (M : Type w) [PseudoMVAlgebra M] (r : M → M) :
    Bundled.{w} pmvRootLanguage.Structure :=
  ⟨M, pmvRootStructureOfPseudoMV M r⟩

/-- The axioms (A1)–(A8) of pseudo MV-algebras as an inductive list of labels. -/
inductive PMVEquationalAxiom : Type
  | a1
  | a2Left
  | a2Right
  | a3Left
  | a3Right
  | a4Left
  | a4Right
  | a5
  | a6Comm
  | a6Bridge1
  | a6Bridge2
  | a7
  | a8
  deriving DecidableEq

/-- Convert each axiom label `(A1)–(A8)` to its finitary `pmvLanguage` equation. -/
@[expose]
def PMVEquationalAxiom.toFinEquation : PMVEquationalAxiom → pmvLanguage.FinEquation
  | .a1 =>
    ⟨3, pmvAddTerm (.var 0) (pmvAddTerm (.var 1) (.var 2)),
      pmvAddTerm (pmvAddTerm (.var 0) (.var 1)) (.var 2)⟩
  | .a2Left => ⟨1, pmvAddTerm pmvZeroTerm (.var 0), .var 0⟩
  | .a2Right => ⟨1, pmvAddTerm (.var 0) pmvZeroTerm, .var 0⟩
  | .a3Left => ⟨1, pmvAddTerm pmvOneTerm (.var 0), pmvOneTerm⟩
  | .a3Right => ⟨1, pmvAddTerm (.var 0) pmvOneTerm, pmvOneTerm⟩
  | .a4Left => ⟨0, pmvNegLTerm pmvOneTerm, pmvZeroTerm⟩
  | .a4Right => ⟨0, pmvNegRTerm pmvOneTerm, pmvZeroTerm⟩
  | .a5 =>
    ⟨2, pmvNegRTerm (pmvAddTerm (pmvNegLTerm (.var 0)) (pmvNegLTerm (.var 1))),
      pmvNegLTerm (pmvAddTerm (pmvNegRTerm (.var 0)) (pmvNegRTerm (.var 1)))⟩
  | .a6Comm =>
    ⟨2, pmvAddTerm (.var 0) (pmvMulTerm (pmvNegRTerm (.var 0)) (.var 1)),
      pmvAddTerm (.var 1) (pmvMulTerm (pmvNegRTerm (.var 1)) (.var 0))⟩
  | .a6Bridge1 =>
    ⟨2, pmvAddTerm (.var 0) (pmvMulTerm (pmvNegRTerm (.var 0)) (.var 1)),
      pmvAddTerm (pmvMulTerm (.var 0) (pmvNegLTerm (.var 1))) (.var 1)⟩
  | .a6Bridge2 =>
    ⟨2, pmvAddTerm (pmvMulTerm (.var 0) (pmvNegLTerm (.var 1))) (.var 1),
      pmvAddTerm (pmvMulTerm (.var 1) (pmvNegLTerm (.var 0))) (.var 0)⟩
  | .a7 =>
    ⟨2, pmvMulTerm (.var 0) (pmvAddTerm (pmvNegLTerm (.var 0)) (.var 1)),
      pmvMulTerm (pmvAddTerm (.var 0) (pmvNegRTerm (.var 1))) (.var 1)⟩
  | .a8 => ⟨1, pmvNegRTerm (pmvNegLTerm (.var 0)), .var 0⟩

/-- Set of equational axioms `(A1)–(A8)` in `pmvLanguage`. -/
@[expose]
def pmvFinEquations : Set pmvLanguage.FinEquation :=
  Set.range PMVEquationalAxiom.toFinEquation

/-- Definitional unfolding of `pmvFinEquations`. -/
lemma pmvFinEquations_def :
    pmvFinEquations = Set.range PMVEquationalAxiom.toFinEquation := rfl

/-- Equational variety of pseudo MV-algebras in `pmvLanguage`. -/
@[expose]
def pmvClass : Set (Bundled.{w} pmvLanguage.Structure) :=
  modelsFinEquations pmvFinEquations

/-- Definitional unfolding of `pmvClass`. -/
lemma pmvClass_def : pmvClass.{w} = modelsFinEquations pmvFinEquations := rfl

/-- Equation `(1)`: `r(x) ⊙ r(x) = x` in `pmvRootLanguage`. -/
@[expose]
def pmvRootEq1 : pmvRootLanguage.FinEquation :=
  ⟨1, pmvRMulTerm (pmvRRootTerm (.var 0)) (pmvRRootTerm (.var 0)), .var 0⟩

/-- Equation `(2)`: `r((y ⊙ y) ∨ x) ∧ y = y` in `pmvRootLanguage`. -/
@[expose]
def pmvRootEq2 : pmvRootLanguage.FinEquation :=
  ⟨2,
    pmvRInfTerm
      (pmvRRootTerm (pmvRSupTerm (pmvRMulTerm (.var 1) (.var 1)) (.var 0)))
      (.var 1),
    .var 1⟩

/-- Equation `(3L)`: `r(x^-) = r(x) → r(0)` in `pmvRootLanguage`. -/
@[expose]
def pmvRootEq3L : pmvRootLanguage.FinEquation :=
  ⟨1,
    pmvRRootTerm (pmvRNegLTerm (.var 0)),
    pmvRImpLTerm (pmvRRootTerm (.var 0)) (pmvRRootTerm pmvRZeroTerm)⟩

/-- Equation `(3R)`: `r(x^\sim) = r(x) ⇝ r(0)` in `pmvRootLanguage`. -/
@[expose]
def pmvRootEq3R : pmvRootLanguage.FinEquation :=
  ⟨1,
    pmvRRootTerm (pmvRNegRTerm (.var 0)),
    pmvRImpRTerm (pmvRRootTerm (.var 0)) (pmvRRootTerm pmvRZeroTerm)⟩

/-- Strictness equation `r(0) = r(0)^-` in `pmvRootLanguage`. -/
@[expose]
def pmvRootEqStrict : pmvRootLanguage.FinEquation :=
  ⟨0, pmvRRootTerm pmvRZeroTerm, pmvRNegLTerm (pmvRRootTerm pmvRZeroTerm)⟩

/-- Submultiplicativity equation `(r(x) ⊙ r(y)) ∧ r(x ⊙ y) = r(x) ⊙ r(y)` in
`pmvRootLanguage`. -/
@[expose]
def pmvRootEqSubmul : pmvRootLanguage.FinEquation :=
  ⟨2,
    pmvRInfTerm
      (pmvRMulTerm (pmvRRootTerm (.var 0)) (pmvRRootTerm (.var 1)))
      (pmvRRootTerm (pmvRMulTerm (.var 0) (.var 1))),
    pmvRMulTerm (pmvRRootTerm (.var 0)) (pmvRRootTerm (.var 1))⟩

/-- Boolean law `x ⊕ x = x` in `pmvRootLanguage`. -/
@[expose]
def pmvRootEqBool : pmvRootLanguage.FinEquation :=
  ⟨1, pmvRAddTerm (.var 0) (.var 0), .var 0⟩

/-- Finitary equations for pseudo MV-algebras with weak square roots in `(⊕, ^-, ^~, r, 0, 1)`. -/
@[expose]
def pmvRootWSQEquations : Set pmvRootLanguage.FinEquation :=
  {pmvRootEq1, pmvRootEq2} ∪ pmvFinEqToRoot '' pmvFinEquations

/-- Finitary equations for pseudo MV-algebras with square roots in `(⊕, ^-, ^~, r, 0, 1)`. -/
@[expose]
def pmvRootSQEquations : Set pmvRootLanguage.FinEquation :=
  insert pmvRootEq3L (insert pmvRootEq3R pmvRootWSQEquations)

/-- Finitary equations for pseudo MV-algebras with strict square roots. -/
@[expose]
def pmvRootStrictSQEquations : Set pmvRootLanguage.FinEquation :=
  insert pmvRootEqStrict pmvRootSQEquations

/-- Finitary equations for pseudo MV-algebras with submultiplicative square roots (Open Problem
4.7). -/
@[expose]
def pmvRootSubmulSQEquations : Set pmvRootLanguage.FinEquation :=
  insert pmvRootEqSubmul pmvRootSQEquations

/-- Finitary equations for Boolean algebras in `(⊕, ^-, ^~, r, 0, 1)` (with `r = id`). -/
@[expose]
def boolRootEquations : Set pmvRootLanguage.FinEquation :=
  insert pmvRootEqBool pmvRootSQEquations

/-- Model class of pseudo MV-algebras with weak square roots in `pmvRootLanguage`. -/
@[expose]
def pmvWSQClass : Set (Bundled.{w} pmvRootLanguage.Structure) :=
  modelsFinEquations pmvRootWSQEquations

/-- Model class of pseudo MV-algebras with square roots in `pmvRootLanguage`. -/
@[expose]
def pmvSQClass : Set (Bundled.{w} pmvRootLanguage.Structure) :=
  modelsFinEquations pmvRootSQEquations

/-- Model class of pseudo MV-algebras with strict square roots in `pmvRootLanguage`. -/
@[expose]
def pmvStrictSQClass : Set (Bundled.{w} pmvRootLanguage.Structure) :=
  modelsFinEquations pmvRootStrictSQEquations

/-- Model class of pseudo MV-algebras with submultiplicative square roots in
`pmvRootLanguage`. -/
@[expose]
def pmvSubmulSQClass : Set (Bundled.{w} pmvRootLanguage.Structure) :=
  modelsFinEquations pmvRootSubmulSQEquations

/-- Model class of Boolean algebras (with canonical square root) in `pmvRootLanguage`. -/
@[expose]
def boolRootClass : Set (Bundled.{w} pmvRootLanguage.Structure) :=
  modelsFinEquations boolRootEquations

lemma pmvRootWSQEquations_def :
    pmvRootWSQEquations = {pmvRootEq1, pmvRootEq2} ∪ pmvFinEqToRoot '' pmvFinEquations := rfl

lemma pmvRootSQEquations_def :
    pmvRootSQEquations = insert pmvRootEq3L (insert pmvRootEq3R pmvRootWSQEquations) := rfl

lemma pmvRootStrictSQEquations_def :
    pmvRootStrictSQEquations = insert pmvRootEqStrict pmvRootSQEquations := rfl

lemma pmvRootSubmulSQEquations_def :
    pmvRootSubmulSQEquations = insert pmvRootEqSubmul pmvRootSQEquations := rfl

lemma boolRootEquations_def :
    boolRootEquations = insert pmvRootEqBool pmvRootSQEquations := rfl

lemma pmvWSQClass_def :
    pmvWSQClass.{w} = modelsFinEquations pmvRootWSQEquations := rfl

lemma pmvSQClass_def :
    pmvSQClass.{w} = modelsFinEquations pmvRootSQEquations := rfl

lemma pmvStrictSQClass_def :
    pmvStrictSQClass.{w} = modelsFinEquations pmvRootStrictSQEquations := rfl

lemma pmvSubmulSQClass_def :
    pmvSubmulSQClass.{w} = modelsFinEquations pmvRootSubmulSQEquations := rfl

lemma boolRootClass_def :
    boolRootClass.{w} = modelsFinEquations boolRootEquations := rfl

@[simp]
lemma realize_pmvAddTerm {M : Type*} [PseudoMVAlgebra M] {α : Type*} (v : α → M)
    (t₁ t₂ : pmvLanguage.Term α) :
    @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v (pmvAddTerm t₁ t₂) =
      @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₁ +
        @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₂ := rfl

@[simp]
lemma realize_pmvNegLTerm {M : Type*} [PseudoMVAlgebra M] {α : Type*} (v : α → M)
    (t : pmvLanguage.Term α) :
    @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v (pmvNegLTerm t) =
      pNegL (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t) := rfl

@[simp]
lemma realize_pmvNegRTerm {M : Type*} [PseudoMVAlgebra M] {α : Type*} (v : α → M)
    (t : pmvLanguage.Term α) :
    @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v (pmvNegRTerm t) =
      pNegR (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t) := rfl

@[simp]
lemma realize_pmvZeroTerm {M : Type*} [PseudoMVAlgebra M] {α : Type*} (v : α → M) :
    @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v
      (pmvZeroTerm : pmvLanguage.Term α) = 0 := rfl

@[simp]
lemma realize_pmvOneTerm {M : Type*} [PseudoMVAlgebra M] {α : Type*} (v : α → M) :
    @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v
      (pmvOneTerm : pmvLanguage.Term α) = 1 := rfl

@[simp]
lemma realize_pmvMulTerm {M : Type*} [PseudoMVAlgebra M] {α : Type*} (v : α → M)
    (t₁ t₂ : pmvLanguage.Term α) :
    @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v (pmvMulTerm t₁ t₂) =
      pMul (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₁)
        (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₂) := by
  change pNegR
      (pNegL (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₂) +
        pNegL (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₁)) =
    pMul (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₁)
      (@Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t₂)
  exact (pMul_def _ _).symm

@[simp]
lemma realize_pmvRAddTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t₁ t₂ : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRAddTerm t₁ t₂) =
      @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁ +
        @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂ := rfl

@[simp]
lemma realize_pmvRNegLTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRNegLTerm t) =
      pNegL (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t) := rfl

@[simp]
lemma realize_pmvRNegRTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRNegRTerm t) =
      pNegR (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t) := rfl

@[simp]
lemma realize_pmvRRootTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRRootTerm t) =
      r (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t) := rfl

@[simp]
lemma realize_pmvRZeroTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v
      (pmvRZeroTerm : pmvRootLanguage.Term α) = 0 := rfl

@[simp]
lemma realize_pmvROneTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v
      (pmvROneTerm : pmvRootLanguage.Term α) = 1 := rfl

@[simp]
lemma realize_pmvRMulTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t₁ t₂ : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRMulTerm t₁ t₂) =
      pMul (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)
        (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂) := by
  change pNegR
      (pNegL (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂) +
        pNegL (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)) =
    pMul (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)
      (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂)
  exact (pMul_def _ _).symm

@[simp]
lemma realize_pmvRImpLTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t₁ t₂ : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRImpLTerm t₁ t₂) =
      pImpL (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)
        (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂) := by
  change pNegL (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁) +
      @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂ =
    pImpL (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)
      (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂)
  exact (pImpL_def _ _).symm

@[simp]
lemma realize_pmvRImpRTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t₁ t₂ : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRImpRTerm t₁ t₂) =
      pImpR (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)
        (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂) := by
  change @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂ +
      pNegR (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁) =
    pImpR (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)
      (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂)
  exact (pImpR_def _ _).symm

@[simp]
lemma realize_pmvRSupTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t₁ t₂ : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRSupTerm t₁ t₂) =
      @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁ ⊔
        @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂ := by
  change @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁ +
      pMul (pNegR (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁))
        (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂) =
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁ ⊔
      @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂
  exact (sup_eq_add_pMul_pNegR _ _).symm

@[simp]
lemma realize_pmvRInfTerm {M : Type*} [PseudoMVAlgebra M] (r : M → M) {α : Type*} (v : α → M)
    (t₁ t₂ : pmvRootLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvRInfTerm t₁ t₂) =
      @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁ ⊓
        @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂ := by
  change pMul (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁)
      (pNegL (@Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁) +
        @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂) =
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₁ ⊓
      @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v t₂
  exact (inf_eq_pMul_pNegL_add _ _).symm

private lemma realize_pmvTermToRoot_eq {M : Type*} [PseudoMVAlgebra M] (r : M → M)
    {α : Type*} (v : α → M) (t : pmvLanguage.Term α) :
    @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v (pmvTermToRoot t) =
      @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    have hcongr :
        (fun i ↦ @Term.realize pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) α v
          (pmvTermToRoot (ts i))) =
          fun i ↦ @Term.realize pmvLanguage M (pmvStructureOfPseudoMV M) α v (ts i) :=
      funext ih
    cases f <;> simp only [pmvTermToRoot, pmvFuncToRoot] <;>
    · rw [@Term.realize_func pmvRootLanguage M (pmvRootStructureOfPseudoMV M r),
        @Term.realize_func pmvLanguage M (pmvStructureOfPseudoMV M), hcongr]
      rfl

/-- Every `PseudoMVAlgebra M` satisfies the equational axioms `(A1)–(A8)` in `pmvLanguage`. -/
theorem pmvBundledOfPseudoMV_mem_pmvClass (M : Type w) [PseudoMVAlgebra M] :
    pmvBundledOfPseudoMV M ∈ pmvClass.{w} := by
  rw [pmvClass_def, mem_modelsFinEquations_iff]
  rintro e ⟨ax, rfl⟩
  cases ax <;> rw [PMVEquationalAxiom.toFinEquation] <;>
    refine (@satisfiesEquation_iff pmvLanguage M (pmvStructureOfPseudoMV M) _ _ _).mpr
      fun v ↦ ?_ <;>
    simp only [realize_pmvAddTerm, realize_pmvNegLTerm, realize_pmvNegRTerm,
      realize_pmvZeroTerm, realize_pmvOneTerm, realize_pmvMulTerm, Term.realize_var]
  · exact (add_assoc (v 0) (v 1) (v 2)).symm
  · exact zero_add (v 0)
  · exact add_zero (v 0)
  · exact PseudoMVAlgebra.one_add (v 0)
  · exact PseudoMVAlgebra.add_one (v 0)
  · exact PseudoMVAlgebra.pNegL_one
  · exact PseudoMVAlgebra.pNegR_one
  · exact PseudoMVAlgebra.pNegR_pNegL_add (v 0) (v 1)
  · exact PseudoMVAlgebra.lukasiewicz_sup_comm (v 0) (v 1)
  · exact PseudoMVAlgebra.lukasiewicz_sup_bridge (v 0) (v 1)
  · rw [← PseudoMVAlgebra.sup_eq_pMul_pNegL_add (v 0) (v 1),
      ← PseudoMVAlgebra.sup_eq_pMul_pNegL_add (v 1) (v 0), sup_comm]
  · exact PseudoMVAlgebra.lukasiewicz_inf (v 0) (v 1)
  · exact PseudoMVAlgebra.pNegR_pNegL (v 0)

private lemma pmvStructure_ext {M : Type w} (s₁ s₂ : pmvLanguage.Structure M)
    (hadd : ∀ x y : M, s₁.funMap PMVFunc.add ![x, y] = s₂.funMap PMVFunc.add ![x, y])
    (hnegL : ∀ x : M, s₁.funMap PMVFunc.pNegL ![x] = s₂.funMap PMVFunc.pNegL ![x])
    (hnegR : ∀ x : M, s₁.funMap PMVFunc.pNegR ![x] = s₂.funMap PMVFunc.pNegR ![x])
    (hzero : s₁.funMap PMVFunc.zero Fin.elim0 = s₂.funMap PMVFunc.zero Fin.elim0)
    (hone : s₁.funMap PMVFunc.one Fin.elim0 = s₂.funMap PMVFunc.one Fin.elim0) :
    s₁ = s₂ := by
  apply Language.Structure.ext
  · funext n f v
    cases f
    · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv]
      exact hadd (v 0) (v 1)
    · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      exact hnegL (v 0)
    · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      exact hnegR (v 0)
    · have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
      rw [hv]
      exact hzero
    · have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
      rw [hv]
      exact hone
  · funext _ r
    exact Empty.elim r

private lemma mem_pmvClass_mk_iff {M : Type w} (str : pmvLanguage.Structure M) :
    Bundled.mk M str ∈ pmvClass.{w} ↔
      ∃ inst : PseudoMVAlgebra M,
        @pmvStructureOfPseudoMV M inst = str := by
  refine ⟨fun hA ↦ ?_, fun ⟨inst, hstr⟩ ↦ ?_⟩
  · let _ : pmvLanguage.Structure M := str
    have hax (ax : PMVEquationalAxiom) :
        SatisfiesEquation M ax.toFinEquation.2.1 ax.toFinEquation.2.2 :=
      hA ax.toFinEquation ⟨ax, rfl⟩
    let _ : Zero M := ⟨str.funMap PMVFunc.zero Fin.elim0⟩
    let _ : Add M := ⟨fun x y ↦ str.funMap PMVFunc.add ![x, y]⟩
    let _ : One M := ⟨str.funMap PMVFunc.one Fin.elim0⟩
    let pNL : M → M := fun x ↦ str.funMap PMVFunc.pNegL ![x]
    let pNR : M → M := fun x ↦ str.funMap PMVFunc.pNegR ![x]
    have rAdd {α : Type} (v : α → M) (t₁ t₂ : pmvLanguage.Term α) :
        Term.realize v (pmvAddTerm t₁ t₂) = Term.realize v t₁ + Term.realize v t₂ :=
      (@Term.realize_func pmvLanguage M str α v 2 PMVFunc.add ![t₁, t₂]).trans
        (congr_arg (str.funMap PMVFunc.add) (by ext i; fin_cases i <;> rfl))
    have rNegL {α : Type} (v : α → M) (t : pmvLanguage.Term α) :
        Term.realize v (pmvNegLTerm t) = pNL (Term.realize v t) :=
      (@Term.realize_func pmvLanguage M str α v 1 PMVFunc.pNegL ![t]).trans
        (congr_arg (str.funMap PMVFunc.pNegL) (by ext i; fin_cases i; rfl))
    have rNegR {α : Type} (v : α → M) (t : pmvLanguage.Term α) :
        Term.realize v (pmvNegRTerm t) = pNR (Term.realize v t) :=
      (@Term.realize_func pmvLanguage M str α v 1 PMVFunc.pNegR ![t]).trans
        (congr_arg (str.funMap PMVFunc.pNegR) (by ext i; fin_cases i; rfl))
    have rZero {α : Type} (v : α → M) :
        Term.realize v (pmvZeroTerm : pmvLanguage.Term α) = 0 :=
      (@Term.realize_func pmvLanguage M str α v 0 PMVFunc.zero Fin.elim0).trans
        (congr_arg (str.funMap PMVFunc.zero) (funext fun i ↦ i.elim0))
    have rOne {α : Type} (v : α → M) :
        Term.realize v (pmvOneTerm : pmvLanguage.Term α) = 1 :=
      (@Term.realize_func pmvLanguage M str α v 0 PMVFunc.one Fin.elim0).trans
        (congr_arg (str.funMap PMVFunc.one) (funext fun i ↦ i.elim0))
    have rMul {α : Type} (v : α → M) (t₁ t₂ : pmvLanguage.Term α) :
        Term.realize v (pmvMulTerm t₁ t₂) =
          pNR (pNL (Term.realize v t₂) + pNL (Term.realize v t₁)) := by
      rw [pmvMulTerm, rNegR, rAdd, rNegL, rNegL]
    have hs (ax : PMVEquationalAxiom) := satisfiesEquation_iff.mp (hax ax)
    let _ : AddMonoid M :=
      { add := (· + ·)
        zero := 0
        add_assoc := fun a b c ↦ by
          have h := hs .a1 ![a, b, c]
          simp only [PMVEquationalAxiom.toFinEquation, rAdd, Term.realize_var,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
          exact h.symm
        zero_add := fun a ↦ by
          have h := hs .a2Left ![a]
          simp only [PMVEquationalAxiom.toFinEquation, rAdd, rZero, Term.realize_var,
            Matrix.cons_val_zero] at h
          exact h
        add_zero := fun a ↦ by
          have h := hs .a2Right ![a]
          simp only [PMVEquationalAxiom.toFinEquation, rAdd, rZero, Term.realize_var,
            Matrix.cons_val_zero] at h
          exact h
        nsmul := nsmulRec }
    let inst := PseudoMVAlgebra.ofMinimalAxioms pNL pNR
      (fun a ↦ by
        have h := hs .a3Right ![a]
        simp only [PMVEquationalAxiom.toFinEquation, rAdd, rOne, Term.realize_var,
          Matrix.cons_val_zero] at h
        exact h)
      (fun a ↦ by
        have h := hs .a3Left ![a]
        simp only [PMVEquationalAxiom.toFinEquation, rAdd, rOne, Term.realize_var,
          Matrix.cons_val_zero] at h
        exact h)
      (by
        have h := hs .a4Left Fin.elim0
        simp only [PMVEquationalAxiom.toFinEquation, rNegL, rOne, rZero] at h
        exact h)
      (by
        have h := hs .a4Right Fin.elim0
        simp only [PMVEquationalAxiom.toFinEquation, rNegR, rOne, rZero] at h
        exact h)
      (fun a b ↦ by
        have h := hs .a5 ![a, b]
        simp only [PMVEquationalAxiom.toFinEquation, rAdd, rNegL, rNegR, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact h)
      (fun a b ↦ by
        have h := hs .a6Comm ![a, b]
        simp only [PMVEquationalAxiom.toFinEquation, rAdd, rMul, rNegR, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact h)
      (fun a b ↦ by
        have h := hs .a6Bridge1 ![a, b]
        simp only [PMVEquationalAxiom.toFinEquation, rAdd, rMul, rNegL, rNegR, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact h)
      (fun a b ↦ by
        have h := hs .a7 ![a, b]
        simp only [PMVEquationalAxiom.toFinEquation, rMul, rAdd, rNegL, rNegR, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact h)
      (fun a ↦ by
        have h := hs .a8 ![a]
        simp only [PMVEquationalAxiom.toFinEquation, rNegR, rNegL, Term.realize_var,
          Matrix.cons_val_zero] at h
        exact h)
    refine ⟨inst, pmvStructure_ext _ _ (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl⟩
  · subst hstr
    exact pmvBundledOfPseudoMV_mem_pmvClass.{w} M

/-- A bundled `pmvLanguage.Structure` lies in `pmvClass` iff it carries a `PseudoMVAlgebra`
instance inducing the same operations. -/
theorem mem_pmvClass_iff {A : Bundled.{w} pmvLanguage.Structure} :
    A ∈ pmvClass.{w} ↔
      ∃ inst : PseudoMVAlgebra A,
        @pmvStructureOfPseudoMV A inst = A.str := by
  rcases A with ⟨M, str⟩
  exact mem_pmvClass_mk_iff str

private lemma pmvRootStructure_ext {M : Type w} (s₁ s₂ : pmvRootLanguage.Structure M)
    (hadd : ∀ x y : M, s₁.funMap PMVRootFunc.add ![x, y] = s₂.funMap PMVRootFunc.add ![x, y])
    (hnegL : ∀ x : M, s₁.funMap PMVRootFunc.pNegL ![x] = s₂.funMap PMVRootFunc.pNegL ![x])
    (hnegR : ∀ x : M, s₁.funMap PMVRootFunc.pNegR ![x] = s₂.funMap PMVRootFunc.pNegR ![x])
    (hroot : ∀ x : M, s₁.funMap PMVRootFunc.root ![x] = s₂.funMap PMVRootFunc.root ![x])
    (hzero : s₁.funMap PMVRootFunc.zero Fin.elim0 = s₂.funMap PMVRootFunc.zero Fin.elim0)
    (hone : s₁.funMap PMVRootFunc.one Fin.elim0 = s₂.funMap PMVRootFunc.one Fin.elim0) :
    s₁ = s₂ := by
  apply Language.Structure.ext
  · funext n f v
    cases f
    · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv]
      exact hadd (v 0) (v 1)
    · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      exact hnegL (v 0)
    · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      exact hnegR (v 0)
    · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      exact hroot (v 0)
    · have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
      rw [hv]
      exact hzero
    · have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
      rw [hv]
      exact hone
  · funext _ r
    exact Empty.elim r

private lemma mem_pmvFinEquations_root_iff {M : Type w} [PseudoMVAlgebra M] (r : M → M) :
    ∀ e ∈ pmvFinEqToRoot '' pmvFinEquations,
      @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ e.2.1 e.2.2 := by
  rintro _ ⟨e, ⟨ax, rfl⟩, rfl⟩
  rw [pmvFinEqToRoot]
  refine (@satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ _ _).mpr
    fun v ↦ ?_
  rw [realize_pmvTermToRoot_eq, realize_pmvTermToRoot_eq]
  exact (@satisfiesEquation_iff pmvLanguage M (pmvStructureOfPseudoMV M) _ _ _).mp
    (pmvBundledOfPseudoMV_mem_pmvClass.{w} M ax.toFinEquation ⟨ax, rfl⟩) v

private lemma mem_pmvWSQClass_mk_iff {M : Type w} (str : pmvRootLanguage.Structure M) :
    Bundled.mk M str ∈ pmvWSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra M) (r : M → M),
        @IsWeakSquareRoot M inst r ∧ @pmvRootStructureOfPseudoMV M inst r = str := by
  let restrictStr : pmvLanguage.Structure M :=
    { funMap := fun f v ↦ str.funMap (pmvFuncToRoot f) v
      RelMap := fun r _ ↦ Empty.elim r }
  let A₀ : Bundled.{w} pmvLanguage.Structure := ⟨M, restrictStr⟩
  have hreal {n : ℕ} (t : pmvLanguage.Term (Fin n)) (v : Fin n → M) :
      @Term.realize pmvRootLanguage M str (Fin n) v (pmvTermToRoot t) =
        @Term.realize pmvLanguage M restrictStr (Fin n) v t := by
    induction t with
    | var a => rfl
    | func f ts ih =>
      have hcongr :
          (fun i ↦ @Term.realize pmvRootLanguage M str (Fin n) v (pmvTermToRoot (ts i))) =
            fun i ↦ @Term.realize pmvLanguage M restrictStr (Fin n) v (ts i) :=
        funext ih
      rw [pmvTermToRoot, @Term.realize_func pmvRootLanguage M str,
        @Term.realize_func pmvLanguage M restrictStr, hcongr]
      rfl
  refine ⟨fun hA ↦ ?_, fun ⟨inst, r, hr, hstr⟩ ↦ ?_⟩
  · have hA₀ : A₀ ∈ pmvClass.{w} := by
      rintro e he
      have hre := hA (pmvFinEqToRoot e) (Or.inr ⟨e, he, rfl⟩)
      change @SatisfiesEquation pmvRootLanguage M str _ _ _ at hre
      change @SatisfiesEquation pmvLanguage M restrictStr _ _ _
      rw [@satisfiesEquation_iff pmvRootLanguage M str] at hre
      rw [@satisfiesEquation_iff pmvLanguage M restrictStr]
      intro v
      simpa only [pmvFinEqToRoot, hreal] using hre v
    obtain ⟨inst, hstr₀⟩ := mem_pmvClass_iff.mp hA₀
    let r : M → M := fun x ↦ str.funMap PMVRootFunc.root ![x]
    have hstr : @pmvRootStructureOfPseudoMV M inst r = str :=
      pmvRootStructure_ext _ _
        (fun x y ↦
          congr_arg (fun s : pmvLanguage.Structure M ↦ s.funMap PMVFunc.add ![x, y]) hstr₀)
        (fun x ↦ congr_arg (fun s : pmvLanguage.Structure M ↦ s.funMap PMVFunc.pNegL ![x]) hstr₀)
        (fun x ↦ congr_arg (fun s : pmvLanguage.Structure M ↦ s.funMap PMVFunc.pNegR ![x]) hstr₀)
        (fun _ ↦ rfl)
        (congr_arg (fun s : pmvLanguage.Structure M ↦ s.funMap PMVFunc.zero Fin.elim0) hstr₀)
        (congr_arg (fun s : pmvLanguage.Structure M ↦ s.funMap PMVFunc.one Fin.elim0) hstr₀)
    have h1 := hA pmvRootEq1 (Or.inl (Or.inl rfl))
    have h2 := hA pmvRootEq2 (Or.inl (Or.inr rfl))
    change @SatisfiesEquation pmvRootLanguage M str _ _ _ at h1 h2
    rw [← hstr] at h1 h2
    refine ⟨inst, r, ?_, hstr⟩
    rw [@satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)] at h1 h2
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · simpa [pmvRootEq1] using h1 ![x]
    · have h2xy := h2 ![x, y]
      simp only [pmvRootEq2, realize_pmvRInfTerm, realize_pmvRRootTerm, realize_pmvRSupTerm,
        realize_pmvRMulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h2xy
      rw [sup_eq_right.mpr hxy] at h2xy
      exact h2xy.symm.trans_le inf_le_left
  · subst hstr
    rw [pmvWSQClass_def, mem_modelsFinEquations_iff]
    rintro e ((rfl | rfl) | he)
    · change @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ _ _
      rw [pmvRootEq1, @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)]
      intro v
      simpa using hr.pMul_self (v 0)
    · change @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ _ _
      rw [pmvRootEq2, @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)]
      intro v
      simp only [realize_pmvRInfTerm, realize_pmvRRootTerm, realize_pmvRSupTerm,
        realize_pmvRMulTerm, Term.realize_var]
      refine inf_eq_right.mpr ?_
      exact (hr.le_apply_pMul_self (v 1)).trans (hr.monotone le_sup_left)
    · exact mem_pmvFinEquations_root_iff r e he

/-- Membership characterization of `pmvWSQClass` via `[PseudoMVAlgebra]` and
`IsWeakSquareRoot`. -/
theorem mem_pmvWSQClass_iff {A : Bundled.{w} pmvRootLanguage.Structure} :
    A ∈ pmvWSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra A) (r : A → A),
        @IsWeakSquareRoot A inst r ∧ @pmvRootStructureOfPseudoMV A inst r = A.str := by
  rcases A with ⟨M, str⟩
  exact mem_pmvWSQClass_mk_iff str

private lemma mem_pmvSQClass_mk_iff {M : Type w} (str : pmvRootLanguage.Structure M) :
    Bundled.mk M str ∈ pmvSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra M) (r : M → M),
        @IsSquareRoot M inst r ∧ @pmvRootStructureOfPseudoMV M inst r = str := by
  refine ⟨fun hA ↦ ?_, fun ⟨inst, r, hr, hstr⟩ ↦ ?_⟩
  · have hW : Bundled.mk M str ∈ pmvWSQClass.{w} := fun e he ↦ hA e (Or.inr (Or.inr he))
    obtain ⟨inst, r, hweak, hstr⟩ := (mem_pmvWSQClass_mk_iff str).mp hW
    have h3L := hA pmvRootEq3L (Or.inl rfl)
    have h3R := hA pmvRootEq3R (Or.inr (Or.inl rfl))
    change @SatisfiesEquation pmvRootLanguage M str _ _ _ at h3L h3R
    rw [← hstr] at h3L h3R
    rw [@satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)] at h3L h3R
    refine ⟨inst, r, ⟨hweak, fun x ↦ ⟨?_, ?_⟩⟩, hstr⟩
    · simpa [pmvRootEq3L] using h3L ![x]
    · simpa [pmvRootEq3R] using h3R ![x]
  · subst hstr
    rintro e (rfl | rfl | he)
    · change @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ _ _
      rw [pmvRootEq3L, @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)]
      intro v
      simpa using hr.apply_pNegL (v 0)
    · change @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ _ _
      rw [pmvRootEq3R, @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)]
      intro v
      simpa using hr.apply_pNegR (v 0)
    · exact ((mem_pmvWSQClass_mk_iff _).mpr ⟨inst, r, hr.isWeakSquareRoot, rfl⟩) e he

/-- Membership characterization of `pmvSQClass` via `[PseudoMVAlgebra]` and `IsSquareRoot`. -/
theorem mem_pmvSQClass_iff {A : Bundled.{w} pmvRootLanguage.Structure} :
    A ∈ pmvSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra A) (r : A → A),
        @IsSquareRoot A inst r ∧ @pmvRootStructureOfPseudoMV A inst r = A.str := by
  rcases A with ⟨M, str⟩
  exact mem_pmvSQClass_mk_iff str

private lemma mem_pmvStrictSQClass_mk_iff {M : Type w} (str : pmvRootLanguage.Structure M) :
    Bundled.mk M str ∈ pmvStrictSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra M) (r : M → M),
        @IsStrictSquareRoot M inst r ∧ @pmvRootStructureOfPseudoMV M inst r = str := by
  refine ⟨fun hA ↦ ?_, fun ⟨inst, r, hr, hstr⟩ ↦ ?_⟩
  · have hSQ : Bundled.mk M str ∈ pmvSQClass.{w} := fun e he ↦ hA e (Or.inr he)
    obtain ⟨inst, r, hsq, hstr⟩ := (mem_pmvSQClass_mk_iff str).mp hSQ
    have hs := hA pmvRootEqStrict (Or.inl rfl)
    change @SatisfiesEquation pmvRootLanguage M str _ _ _ at hs
    rw [← hstr, pmvRootEqStrict,
      @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)] at hs
    refine ⟨inst, r, ⟨hsq, ?_⟩, hstr⟩
    simpa using hs Fin.elim0
  · subst hstr
    rintro e (rfl | he)
    · change @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ _ _
      rw [pmvRootEqStrict,
        @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)]
      intro _
      simpa using hr.apply_zero_eq_pNegL
    · exact ((mem_pmvSQClass_mk_iff _).mpr ⟨inst, r, hr.isSquareRoot, rfl⟩) e he

/-- Membership characterization of `pmvStrictSQClass` via `[PseudoMVAlgebra]` and
`IsStrictSquareRoot`. -/
theorem mem_pmvStrictSQClass_iff {A : Bundled.{w} pmvRootLanguage.Structure} :
    A ∈ pmvStrictSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra A) (r : A → A),
        @IsStrictSquareRoot A inst r ∧ @pmvRootStructureOfPseudoMV A inst r = A.str := by
  rcases A with ⟨M, str⟩
  exact mem_pmvStrictSQClass_mk_iff str

private lemma mem_pmvSubmulSQClass_mk_iff {M : Type w} (str : pmvRootLanguage.Structure M) :
    Bundled.mk M str ∈ pmvSubmulSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra M) (r : M → M),
        @IsSquareRoot M inst r ∧
        (∀ x y : M, @pMul M inst (r x) (r y) ≤ r (@pMul M inst x y)) ∧
        @pmvRootStructureOfPseudoMV M inst r = str := by
  refine ⟨fun hA ↦ ?_, fun ⟨inst, r, hr, hsub, hstr⟩ ↦ ?_⟩
  · have hSQ : Bundled.mk M str ∈ pmvSQClass.{w} := fun e he ↦ hA e (Or.inr he)
    obtain ⟨inst, r, hsq, hstr⟩ := (mem_pmvSQClass_mk_iff str).mp hSQ
    have hs := hA pmvRootEqSubmul (Or.inl rfl)
    change @SatisfiesEquation pmvRootLanguage M str _ _ _ at hs
    rw [← hstr, pmvRootEqSubmul,
      @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)] at hs
    refine ⟨inst, r, hsq, fun x y ↦ ?_, hstr⟩
    have hxy := hs ![x, y]
    simp only [realize_pmvRInfTerm, realize_pmvRMulTerm, realize_pmvRRootTerm, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    exact inf_eq_left.mp hxy
  · subst hstr
    rintro e (rfl | he)
    · change @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M r) _ _ _
      rw [pmvRootEqSubmul,
        @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)]
      intro v
      simp only [realize_pmvRInfTerm, realize_pmvRMulTerm, realize_pmvRRootTerm, Term.realize_var]
      exact inf_eq_left.mpr (hsub (v 0) (v 1))
    · exact ((mem_pmvSQClass_mk_iff _).mpr ⟨inst, r, hr, rfl⟩) e he

/-- Membership characterization of `pmvSubmulSQClass`. -/
theorem mem_pmvSubmulSQClass_iff {A : Bundled.{w} pmvRootLanguage.Structure} :
    A ∈ pmvSubmulSQClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra A) (r : A → A),
        @IsSquareRoot A inst r ∧
        (∀ x y : A, @pMul A inst (r x) (r y) ≤ r (@pMul A inst x y)) ∧
        @pmvRootStructureOfPseudoMV A inst r = A.str := by
  rcases A with ⟨M, str⟩
  exact mem_pmvSubmulSQClass_mk_iff str

private lemma mem_boolRootClass_mk_iff {M : Type w} (str : pmvRootLanguage.Structure M) :
    Bundled.mk M str ∈ boolRootClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra M),
        (∀ x : M, @IsBooleanElement M inst x) ∧
        @pmvRootStructureOfPseudoMV M inst id = str := by
  refine ⟨fun hA ↦ ?_, fun ⟨inst, hbool, hstr⟩ ↦ ?_⟩
  · have hSQ : Bundled.mk M str ∈ pmvSQClass.{w} := fun e he ↦ hA e (Or.inr he)
    obtain ⟨inst, r, hsq, hstr⟩ := (mem_pmvSQClass_mk_iff str).mp hSQ
    have hb := hA pmvRootEqBool (Or.inl rfl)
    change @SatisfiesEquation pmvRootLanguage M str _ _ _ at hb
    rw [← hstr, pmvRootEqBool,
      @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M r)] at hb
    have hbool : ∀ x : M, @IsBooleanElement M inst x := fun x ↦ by
      rw [@isBooleanElement_iff M inst]
      simpa using hb ![x]
    have hid : r = id := hsq.isWeakSquareRoot.eq_of_isWeakSquareRoot
      ((@isWeakSquareRoot_id_iff_forall_isBooleanElement M inst).mpr hbool)
    subst hid
    exact ⟨inst, hbool, hstr⟩
  · subst hstr
    rintro e (rfl | he)
    · change @SatisfiesEquation pmvRootLanguage M (pmvRootStructureOfPseudoMV M id) _ _ _
      rw [pmvRootEqBool,
        @satisfiesEquation_iff pmvRootLanguage M (pmvRootStructureOfPseudoMV M id)]
      intro v
      simpa using (@isBooleanElement_iff M inst _).mp (hbool (v 0))
    · have hsq : @IsSquareRoot M inst id :=
        (@isSquareRoot_id_iff_forall_isBooleanElement M inst).mpr hbool
      exact ((mem_pmvSQClass_mk_iff _).mpr ⟨inst, id, hsq, rfl⟩) e he

/-- Membership characterization of `boolRootClass`. -/
theorem mem_boolRootClass_iff {A : Bundled.{w} pmvRootLanguage.Structure} :
    A ∈ boolRootClass.{w} ↔
      ∃ (inst : PseudoMVAlgebra A),
        (∀ x : A, @IsBooleanElement A inst x) ∧
        @pmvRootStructureOfPseudoMV A inst id = A.str := by
  rcases A with ⟨M, str⟩
  exact mem_boolRootClass_mk_iff str

end EquationalSignatures

end

end Papers.arxiv_2210_09350
