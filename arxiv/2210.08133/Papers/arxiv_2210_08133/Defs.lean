module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "A generalization of the cosine addition law on semigroups", arXiv:2210.08133 (v1),
   https://arxiv.org/abs/2210.08133. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Trigonometric Addition Laws and Multiplicative Ideals on Semigroups

This module formalizes the paper-specific definitions, functional equation predicates, and
structural lemmas from Sections 1 and 2 of Youssef Aserrar and Elhoucien Elqorachi, *A
generalization of the cosine addition law on semigroups* (`arXiv:2210.08133v1`), built directly on
the canonical semigroup character and ideal-layer carriers in
`PaperLib.Analysis.FunctionalEquation.SemigroupCharacter` (`Semigroup.sqSet`,
`Semigroup.IsCentral`, `Semigroup.IsAbelian`, `Semigroup.IsAdditive`, `MulHom.nullIdeal`,
`MulHom.nonNullSubsemigroup`, `MulHom.primeLayer`, `MulHom.idealLayerExt`).

## Main declarations

- **Involutive automorphisms**:
  - `Papers.arxiv_2210_08133.involutiveMulEquiv`: bundles an involutive multiplicative map
    `s : S → S` into `S ≃* S`.
- **Multiplicative functions and `sqSet` helpers**:
  - `Papers.arxiv_2210_08133.IsMultiplicative`,
    `Papers.arxiv_2210_08133.IsMultiplicative.toMulHom`,
    `Papers.arxiv_2210_08133.IsMultiplicative.isCentral`,
    `Papers.arxiv_2210_08133.IsMultiplicative.isAbelian`,
    `Papers.arxiv_2210_08133.mem_sqSet_univ_iff`,
    `Papers.arxiv_2210_08133.mul_mem_sqSet_univ`.
- **Involution dual and even/odd decomposition**:
  - `Papers.arxiv_2210_08133.invDual`, `Papers.arxiv_2210_08133.evenPart`,
    `Papers.arxiv_2210_08133.oddPart`, `Papers.arxiv_2210_08133.IsInvEven`,
    `Papers.arxiv_2210_08133.IsInvOdd`, `Papers.arxiv_2210_08133.evenPart_add_oddPart`,
    `Papers.arxiv_2210_08133.evenPart_sub_oddPart`,
    `Papers.arxiv_2210_08133.eq_zero_of_isInvEven_of_isInvOdd`,
    `Papers.arxiv_2210_08133.IsMultiplicative.eq_zero_of_isInvOdd`.
- **Trigonometric functional equation predicates**:
  - `Papers.arxiv_2210_08133.IsCosineAddLaw`, `Papers.arxiv_2210_08133.IsCosineSubLaw`,
    `Papers.arxiv_2210_08133.IsSineAddLaw`, `Papers.arxiv_2210_08133.IsSpecialSineLaw`,
    `Papers.arxiv_2210_08133.IsSpecialSineLaw.isAbelian`,
    `Papers.arxiv_2210_08133.IsGenCosineLaw`.
- **Section 2, Lemma 2.1 on `MulHom.primeLayer`**:
  - `Papers.arxiv_2210_08133.mul_mem_primeLayer_of_notMem_nullIdeal`,
    `Papers.arxiv_2210_08133.apply_mem_primeLayer_comp_iff`,
    `Papers.arxiv_2210_08133.image_primeLayer_eq`,
    `Papers.arxiv_2210_08133.image_primeLayer_eq_self`.
- **Linear independence of multiplicative functions and pair helpers**:
  - `Papers.arxiv_2210_08133.linearIndependent_isMultiplicative_ne_zero`,
    `Papers.arxiv_2210_08133.eq_zero_of_sum_smul_isMultiplicative_eq_zero`,
    `Papers.arxiv_2210_08133.linearIndependent_pair_of_isMultiplicative_ne_zero`,
    `Papers.arxiv_2210_08133.linearIndependent_pair_iff`,
    `Papers.arxiv_2210_08133.not_linearIndependent_pair_iff`,
    `Papers.arxiv_2210_08133.exists_scalar_of_not_linearIndependent_of_ne_zero`.

## Source correspondence

- **Section 1, Eqs. (1.1)–(1.6)**: `IsCosineAddLaw`, `IsCosineSubLaw`, `IsSineAddLaw`,
  `IsGenCosineLaw` (at `MulEquiv.refl S`), `IsSpecialSineLaw`, `IsGenCosineLaw`.
- **Section 2, Set up and notation** (lines 123–135): `Semigroup.IsAdditive`, `IsMultiplicative`,
  `Semigroup.IsCentral`, `Semigroup.IsAbelian`, `Semigroup.sqSet`, `MulHom.nullIdeal`,
  `MulHom.nonNullSubsemigroup`, `MulHom.primeLayer`, `invDual`, `evenPart`, `oddPart`, `IsInvEven`,
  `IsInvOdd`.
- **Section 2, Lemma 2.1(a)–(b)** (lines 137–146): `mul_mem_primeLayer_of_notMem_nullIdeal`,
  `image_primeLayer_eq`, `image_primeLayer_eq_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08133

open Semigroup

section InvolutiveMulEquiv

variable {S : Type*} [Semigroup S]

/-- Bundles an involutive multiplicative map `s : S → S` on a semigroup `S` as a multiplicative
automorphism `S ≃* S` equal to its own inverse. -/
def involutiveMulEquiv (s : S → S) (hmul : ∀ x y : S, s (x * y) = s x * s y)
    (hinv : Function.Involutive s) : S ≃* S where
  toFun := s
  invFun := s
  left_inv := hinv
  right_inv := hinv
  map_mul' := hmul

@[simp, grind =] theorem involutiveMulEquiv_apply (s : S → S)
    (hmul : ∀ x y : S, s (x * y) = s x * s y) (hinv : Function.Involutive s) (x : S) :
    involutiveMulEquiv s hmul hinv x = s x := by rfl

@[simp, grind =] theorem involutiveMulEquiv_symm_apply (s : S → S)
    (hmul : ∀ x y : S, s (x * y) = s x * s y) (hinv : Function.Involutive s) (x : S) :
    (involutiveMulEquiv s hmul hinv).symm x = s x := by rfl

/-- The multiplicative automorphism `involutiveMulEquiv s hmul hinv` is involutive. -/
theorem involutiveMulEquiv_involutive (s : S → S) (hmul : ∀ x y : S, s (x * y) = s x * s y)
    (hinv : Function.Involutive s) :
    Function.Involutive (involutiveMulEquiv s hmul hinv) := by exact hinv

end InvolutiveMulEquiv

section FunctionClasses

variable {S : Type*} [Semigroup S]

/-- A complex-valued function `χ` on a semigroup `S` is multiplicative if
`χ (x * y) = χ x * χ y` for all `x, y : S`. -/
def IsMultiplicative (χ : S → ℂ) : Prop := ∀ x y : S, χ (x * y) = χ x * χ y

theorem isMultiplicative_def (χ : S → ℂ) :
    IsMultiplicative χ = (∀ x y : S, χ (x * y) = χ x * χ y) := by rfl

@[simp, grind =] theorem isMultiplicative_iff {χ : S → ℂ} :
    IsMultiplicative χ ↔ ∀ x y : S, χ (x * y) = χ x * χ y := by rfl

/-- The identically zero function on `S` is multiplicative. -/
theorem isMultiplicative_zero : IsMultiplicative (0 : S → ℂ) := fun _ _ ↦ by simp

/-- The constant function `1` on `S` is multiplicative. -/
theorem isMultiplicative_const_one : IsMultiplicative (fun _ : S ↦ (1 : ℂ)) := fun _ _ ↦ by simp

/-- Bundles a multiplicative function `χ : S → ℂ` as a semigroup homomorphism `S →ₙ* ℂ`. -/
def IsMultiplicative.toMulHom {χ : S → ℂ} (hχ : IsMultiplicative χ) : S →ₙ* ℂ where
  toFun := χ
  map_mul' := hχ

@[simp, grind =] theorem toMulHom_apply {χ : S → ℂ} (hχ : IsMultiplicative χ) (x : S) :
    hχ.toMulHom x = χ x := by rfl

/-- Every bundled multiplicative homomorphism `φ : S →ₙ* ℂ` is a multiplicative function. -/
theorem isMultiplicative_mulHom (φ : S →ₙ* ℂ) : IsMultiplicative φ := by exact φ.map_mul

/-- Every multiplicative function `χ : S → ℂ` is central. -/
theorem IsMultiplicative.isCentral {χ : S → ℂ} (hχ : IsMultiplicative χ) : IsCentral χ := by
  exact hχ.toMulHom.isCentral

/-- Every multiplicative function `χ : S → ℂ` is abelian. -/
theorem IsMultiplicative.isAbelian {χ : S → ℂ} (hχ : IsMultiplicative χ) : IsAbelian χ := by
  exact hχ.toMulHom.isAbelian

/-- An element belongs to `sqSet Set.univ` if and only if it factors as a product in `S`. -/
theorem mem_sqSet_univ_iff {z : S} : z ∈ sqSet (Set.univ : Set S) ↔ ∃ x y : S, x * y = z := by
  simp

/-- Every product `x * y` in `S` belongs to `sqSet Set.univ`. -/
theorem mul_mem_sqSet_univ (x y : S) : x * y ∈ sqSet (Set.univ : Set S) :=
  mul_mem_sqSet (Set.mem_univ x) (Set.mem_univ y)

end FunctionClasses

section InvDualAndParity

variable {S : Type*} [Semigroup S]

/-- The involution dual `f*` of `f : S → ℂ` with respect to an automorphism `σ : S ≃* S`, defined
by `invDual σ f x = f (σ x)`. -/
def invDual (σ : S ≃* S) (f : S → ℂ) : S → ℂ := fun x ↦ f (σ x)

theorem invDual_def (σ : S ≃* S) (f : S → ℂ) : invDual σ f = fun x ↦ f (σ x) := by rfl

@[simp, grind =] theorem invDual_apply (σ : S ≃* S) (f : S → ℂ) (x : S) :
    invDual σ f x = f (σ x) := by rfl

/-- Applying `invDual σ` twice recovers `f` when `σ` is involutive. -/
theorem invDual_invDual {σ : S ≃* S} (hσ : Function.Involutive σ) (f : S → ℂ) :
    invDual σ (invDual σ f) = f := by ext x; simp [hσ x]

@[simp, grind =] theorem invDual_zero (σ : S ≃* S) : invDual σ (0 : S → ℂ) = 0 := by rfl

@[simp, grind =] theorem invDual_add (σ : S ≃* S) (f g : S → ℂ) :
    invDual σ (f + g) = invDual σ f + invDual σ g := by rfl

@[simp, grind =] theorem invDual_sub (σ : S ≃* S) (f g : S → ℂ) :
    invDual σ (f - g) = invDual σ f - invDual σ g := by rfl

@[simp, grind =] theorem invDual_neg (σ : S ≃* S) (f : S → ℂ) :
    invDual σ (-f) = -invDual σ f := by rfl

@[simp, grind =] theorem invDual_smul (σ : S ≃* S) (c : ℂ) (f : S → ℂ) :
    invDual σ (c • f) = c • invDual σ f := by rfl

/-- Precomposing a multiplicative function `χ : S → ℂ` with a multiplicative equivalence
`σ : S ≃* S` preserves multiplicativity. -/
theorem IsMultiplicative.invDual {χ : S → ℂ} (hχ : IsMultiplicative χ) (σ : S ≃* S) :
    IsMultiplicative (Papers.arxiv_2210_08133.invDual σ χ) := fun x y ↦ by
  simp [map_mul, hχ (σ x) (σ y)]

/-- `invDual σ f` vanishes identically if and only if `f` vanishes identically. -/
@[simp, grind =] theorem invDual_eq_zero_iff (σ : S ≃* S) {f : S → ℂ} :
    invDual σ f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    ext x
    simpa using congrFun hf (σ.symm x)
  · rintro rfl
    rfl

/-- `invDual σ f` is non-zero if and only if `f` is non-zero. -/
theorem invDual_ne_zero_iff (σ : S ≃* S) {f : S → ℂ} : invDual σ f ≠ 0 ↔ f ≠ 0 :=
  not_congr (invDual_eq_zero_iff σ)

/-- The `σ`-even part `f^e = (f + f*) / 2` of a complex-valued function `f : S → ℂ`. -/
noncomputable def evenPart (σ : S ≃* S) (f : S → ℂ) : S → ℂ := fun x ↦ (f x + invDual σ f x) / 2

theorem evenPart_def (σ : S ≃* S) (f : S → ℂ) :
    evenPart σ f = fun x ↦ (f x + invDual σ f x) / 2 := by rfl

@[simp, grind =] theorem evenPart_apply (σ : S ≃* S) (f : S → ℂ) (x : S) :
    evenPart σ f x = (f x + f (σ x)) / 2 := by rfl

/-- The `σ`-odd part `f^∘ = (f - f*) / 2` of a complex-valued function `f : S → ℂ`. -/
noncomputable def oddPart (σ : S ≃* S) (f : S → ℂ) : S → ℂ := fun x ↦ (f x - invDual σ f x) / 2

theorem oddPart_def (σ : S ≃* S) (f : S → ℂ) :
    oddPart σ f = fun x ↦ (f x - invDual σ f x) / 2 := by rfl

@[simp, grind =] theorem oddPart_apply (σ : S ≃* S) (f : S → ℂ) (x : S) :
    oddPart σ f x = (f x - f (σ x)) / 2 := by rfl

/-- Every function `f : S → ℂ` decomposes as the sum of its `σ`-even and `σ`-odd parts. -/
theorem evenPart_add_oddPart (σ : S ≃* S) (f : S → ℂ) : evenPart σ f + oddPart σ f = f := by
  ext x
  simp only [Pi.add_apply, evenPart_apply, oddPart_apply]
  ring

/-- The difference between the `σ`-even and `σ`-odd parts of `f` equals `invDual σ f`. -/
theorem evenPart_sub_oddPart (σ : S ≃* S) (f : S → ℂ) :
    evenPart σ f - oddPart σ f = invDual σ f := by
  ext x
  simp only [Pi.sub_apply, evenPart_apply, oddPart_apply, invDual_apply]
  ring

/-- A function `f : S → ℂ` is `σ`-even if `f = f*`, i.e. `f (σ x) = f x` for all `x : S`. -/
def IsInvEven (σ : S ≃* S) (f : S → ℂ) : Prop := f = invDual σ f

theorem isInvEven_def (σ : S ≃* S) (f : S → ℂ) : IsInvEven σ f = (f = invDual σ f) := by rfl

@[simp, grind =] theorem isInvEven_iff {σ : S ≃* S} {f : S → ℂ} :
    IsInvEven σ f ↔ ∀ x : S, f (σ x) = f x := by
  rw [isInvEven_def, funext_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- Rewrites `invDual σ f` to `f` when `f` is `σ`-even. -/
theorem IsInvEven.invDual_eq {σ : S ≃* S} {f : S → ℂ} (hf : IsInvEven σ f) : invDual σ f = f := by
  exact hf.symm

/-- For a bundled homomorphism `χ : S →ₙ* ℂ`, `IsInvEven σ χ` is equivalent to
`χ.comp σ.toMulHom = χ`. -/
theorem isInvEven_mulHom_iff {σ : S ≃* S} {χ : S →ₙ* ℂ} :
    IsInvEven σ (χ : S → ℂ) ↔ χ.comp σ.toMulHom = χ := by
  rw [isInvEven_iff, MulHom.ext_iff]
  rfl

/-- The identically zero function on `S` is `σ`-even. -/
theorem isInvEven_zero (σ : S ≃* S) : IsInvEven σ (0 : S → ℂ) := by rfl

/-- Pointwise sums of `σ`-even functions are `σ`-even. -/
theorem IsInvEven.add {σ : S ≃* S} {f g : S → ℂ} (hf : IsInvEven σ f) (hg : IsInvEven σ g) :
    IsInvEven σ (f + g) := by rw [isInvEven_def, invDual_add, hf.invDual_eq, hg.invDual_eq]

/-- Pointwise differences of `σ`-even functions are `σ`-even. -/
theorem IsInvEven.sub {σ : S ≃* S} {f g : S → ℂ} (hf : IsInvEven σ f) (hg : IsInvEven σ g) :
    IsInvEven σ (f - g) := by rw [isInvEven_def, invDual_sub, hf.invDual_eq, hg.invDual_eq]

/-- Negations of `σ`-even functions are `σ`-even. -/
theorem IsInvEven.neg {σ : S ≃* S} {f : S → ℂ} (hf : IsInvEven σ f) :
    IsInvEven σ (-f) := by rw [isInvEven_def, invDual_neg, hf.invDual_eq]

/-- Scalar multiples of `σ`-even functions are `σ`-even. -/
theorem IsInvEven.smul {σ : S ≃* S} {f : S → ℂ} (hf : IsInvEven σ f) (c : ℂ) :
    IsInvEven σ (c • f) := by rw [isInvEven_def, invDual_smul, hf.invDual_eq]

/-- When `σ` is involutive, `evenPart σ f` is `σ`-even. -/
theorem isInvEven_evenPart {σ : S ≃* S} (hσ : Function.Involutive σ) (f : S → ℂ) :
    IsInvEven σ (evenPart σ f) := by
  rw [isInvEven_iff]
  intro x
  simp only [evenPart_apply, hσ x]
  ring

/-- The `σ`-odd part of `f` vanishes if and only if `f` is `σ`-even. -/
theorem oddPart_eq_zero_iff_isInvEven {σ : S ≃* S} {f : S → ℂ} :
    oddPart σ f = 0 ↔ IsInvEven σ f := by
  rw [funext_iff, isInvEven_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [oddPart_apply, Pi.zero_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false,
    sub_eq_zero]
  exact eq_comm

/-- A function `f : S → ℂ` is `σ`-odd if `f = -f*`, i.e. `f (σ x) = -f x` for all `x : S`. -/
def IsInvOdd (σ : S ≃* S) (f : S → ℂ) : Prop := f = -invDual σ f

theorem isInvOdd_def (σ : S ≃* S) (f : S → ℂ) : IsInvOdd σ f = (f = -invDual σ f) := by rfl

@[simp, grind =] theorem isInvOdd_iff {σ : S ≃* S} {f : S → ℂ} :
    IsInvOdd σ f ↔ ∀ x : S, f (σ x) = -f x := by
  rw [isInvOdd_def, funext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [Pi.neg_apply, invDual_apply]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩

/-- Rewrites `invDual σ f` to `-f` when `f` is `σ`-odd. -/
theorem IsInvOdd.invDual_eq {σ : S ≃* S} {f : S → ℂ} (hf : IsInvOdd σ f) : invDual σ f = -f :=
  funext fun x ↦ isInvOdd_iff.1 hf x

/-- The identically zero function on `S` is `σ`-odd. -/
theorem isInvOdd_zero (σ : S ≃* S) : IsInvOdd σ (0 : S → ℂ) := by
  rw [isInvOdd_def, invDual_zero, neg_zero]

/-- Pointwise sums of `σ`-odd functions are `σ`-odd. -/
theorem IsInvOdd.add {σ : S ≃* S} {f g : S → ℂ} (hf : IsInvOdd σ f) (hg : IsInvOdd σ g) :
    IsInvOdd σ (f + g) := by
  rw [isInvOdd_iff]
  intro x
  simp only [Pi.add_apply, isInvOdd_iff.1 hf x, isInvOdd_iff.1 hg x]
  ring

/-- Pointwise differences of `σ`-odd functions are `σ`-odd. -/
theorem IsInvOdd.sub {σ : S ≃* S} {f g : S → ℂ} (hf : IsInvOdd σ f) (hg : IsInvOdd σ g) :
    IsInvOdd σ (f - g) := by
  rw [isInvOdd_iff]
  intro x
  simp only [Pi.sub_apply, isInvOdd_iff.1 hf x, isInvOdd_iff.1 hg x]
  ring

/-- Negations of `σ`-odd functions are `σ`-odd. -/
theorem IsInvOdd.neg {σ : S ≃* S} {f : S → ℂ} (hf : IsInvOdd σ f) :
    IsInvOdd σ (-f) := by
  rw [isInvOdd_iff]
  intro x
  simp only [Pi.neg_apply, isInvOdd_iff.1 hf x]

/-- Scalar multiples of `σ`-odd functions are `σ`-odd. -/
theorem IsInvOdd.smul {σ : S ≃* S} {f : S → ℂ} (hf : IsInvOdd σ f) (c : ℂ) :
    IsInvOdd σ (c • f) := by
  rw [isInvOdd_iff]
  intro x
  simp only [Pi.smul_apply, smul_eq_mul, isInvOdd_iff.1 hf x]
  ring

/-- When `σ` is involutive, `oddPart σ f` is `σ`-odd. -/
theorem isInvOdd_oddPart {σ : S ≃* S} (hσ : Function.Involutive σ) (f : S → ℂ) :
    IsInvOdd σ (oddPart σ f) := by
  rw [isInvOdd_iff]
  intro x
  simp only [oddPart_apply, hσ x]
  ring

/-- The `σ`-even part of `f` vanishes if and only if `f` is `σ`-odd. -/
theorem evenPart_eq_zero_iff_isInvOdd {σ : S ≃* S} {f : S → ℂ} :
    evenPart σ f = 0 ↔ IsInvOdd σ f := by
  rw [funext_iff, isInvOdd_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [evenPart_apply, Pi.zero_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  rw [add_comm, add_eq_zero_iff_eq_neg]

/-- The only function on `S` that is simultaneously `σ`-even and `σ`-odd is `0`. -/
theorem eq_zero_of_isInvEven_of_isInvOdd {σ : S ≃* S} {f : S → ℂ}
    (heven : IsInvEven σ f) (hodd : IsInvOdd σ f) : f = 0 := by
  ext x
  simp only [Pi.zero_apply]
  have he := isInvEven_iff.1 heven x
  have ho := isInvOdd_iff.1 hodd x
  have h2 : (2 : ℂ) * f x = 0 := by
    calc
      (2 : ℂ) * f x = f x + f x := two_mul (f x)
      _ = f x + (-f x) := congrArg (f x + ·) (he.symm.trans ho)
      _ = 0 := add_neg_cancel (f x)
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Any multiplicative function `χ : S → ℂ` that is `σ`-odd must vanish identically. -/
theorem IsMultiplicative.eq_zero_of_isInvOdd {σ : S ≃* S} {χ : S → ℂ}
    (hχ : IsMultiplicative χ) (hodd : IsInvOdd σ χ) : χ = 0 := by
  ext x
  simp only [Pi.zero_apply]
  have hmul : χ (σ (x * x)) = χ (σ x) * χ (σ x) := by rw [map_mul, hχ (σ x) (σ x)]
  have ho1 : χ (σ (x * x)) = -(χ x * χ x) := by rw [isInvOdd_iff.1 hodd (x * x), hχ x x]
  have ho2 : χ (σ x) * χ (σ x) = χ x * χ x := by rw [isInvOdd_iff.1 hodd x]; ring
  have heq : χ x * χ x = -(χ x * χ x) := ho2.symm.trans (hmul.symm.trans ho1)
  have hsq : (2 : ℂ) * (χ x * χ x) = 0 := by
    calc
      (2 : ℂ) * (χ x * χ x) = χ x * χ x + χ x * χ x := two_mul _
      _ = χ x * χ x + -(χ x * χ x) := congrArg (χ x * χ x + ·) heq
      _ = 0 := add_neg_cancel _
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 hsq).resolve_left two_ne_zero)

end InvDualAndParity

section FunctionalEquations

variable {S : Type*} [Semigroup S]

/-- The cosine addition law `g (x * σ y) = g x * g y - f x * f y` on a semigroup `S` with
automorphism `σ : S ≃* S`. -/
def IsCosineAddLaw (σ : S ≃* S) (g f : S → ℂ) : Prop :=
  ∀ x y : S, g (x * σ y) = g x * g y - f x * f y

theorem isCosineAddLaw_def (σ : S ≃* S) (g f : S → ℂ) :
    IsCosineAddLaw σ g f = (∀ x y : S, g (x * σ y) = g x * g y - f x * f y) := by rfl

@[simp, grind =] theorem isCosineAddLaw_iff {σ : S ≃* S} {g f : S → ℂ} :
    IsCosineAddLaw σ g f ↔ ∀ x y : S, g (x * σ y) = g x * g y - f x * f y := by rfl

/-- The cosine subtraction law `g (x * σ y) = g x * g y + f x * f y` on a semigroup `S` with
automorphism `σ : S ≃* S`. -/
def IsCosineSubLaw (σ : S ≃* S) (g f : S → ℂ) : Prop :=
  ∀ x y : S, g (x * σ y) = g x * g y + f x * f y

theorem isCosineSubLaw_def (σ : S ≃* S) (g f : S → ℂ) :
    IsCosineSubLaw σ g f = (∀ x y : S, g (x * σ y) = g x * g y + f x * f y) := by rfl

@[simp, grind =] theorem isCosineSubLaw_iff {σ : S ≃* S} {g f : S → ℂ} :
    IsCosineSubLaw σ g f ↔ ∀ x y : S, g (x * σ y) = g x * g y + f x * f y := by rfl

/-- The sine addition law `g (x * σ y) = g x * f y + f x * g y` on a semigroup `S` with
automorphism `σ : S ≃* S`. -/
def IsSineAddLaw (σ : S ≃* S) (g f : S → ℂ) : Prop :=
  ∀ x y : S, g (x * σ y) = g x * f y + f x * g y

theorem isSineAddLaw_def (σ : S ≃* S) (g f : S → ℂ) :
    IsSineAddLaw σ g f = (∀ x y : S, g (x * σ y) = g x * f y + f x * g y) := by rfl

@[simp, grind =] theorem isSineAddLaw_iff {σ : S ≃* S} {g f : S → ℂ} :
    IsSineAddLaw σ g f ↔ ∀ x y : S, g (x * σ y) = g x * f y + f x * g y := by rfl

/-- The special sine addition law `h (x * y) = h x * χ y + h y * χ x` associated with a function
`χ : S → ℂ`. -/
def IsSpecialSineLaw (χ h : S → ℂ) : Prop :=
  ∀ x y : S, h (x * y) = h x * χ y + h y * χ x

theorem isSpecialSineLaw_def (χ h : S → ℂ) :
    IsSpecialSineLaw χ h = (∀ x y : S, h (x * y) = h x * χ y + h y * χ x) := by rfl

@[simp, grind =] theorem isSpecialSineLaw_iff {χ h : S → ℂ} :
    IsSpecialSineLaw χ h ↔ ∀ x y : S, h (x * y) = h x * χ y + h y * χ x := by rfl

/-- Every solution `h` of `IsSpecialSineLaw χ h` for a multiplicative function `χ` is abelian. -/
theorem IsSpecialSineLaw.isAbelian {χ h : S → ℂ} (hχ : IsMultiplicative χ)
    (hh : IsSpecialSineLaw χ h) : IsAbelian h := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hh x y, hh y x, add_comm]
  · rw [hh (x * y) z, hh x y, hχ x y, hh (x * z) y, hh x z, hχ x z]
    ring

/-- The generalized cosine addition law
`g (x * σ y) = g x * g y - f x * f y + α * f (x * σ y)` on a semigroup `S` with automorphism
`σ : S ≃* S` and parameter `α : ℂ`. -/
def IsGenCosineLaw (σ : S ≃* S) (α : ℂ) (g f : S → ℂ) : Prop :=
  ∀ x y : S, g (x * σ y) = g x * g y - f x * f y + α * f (x * σ y)

theorem isGenCosineLaw_def (σ : S ≃* S) (α : ℂ) (g f : S → ℂ) :
    IsGenCosineLaw σ α g f =
      (∀ x y : S, g (x * σ y) = g x * g y - f x * f y + α * f (x * σ y)) := by rfl

@[simp, grind =] theorem isGenCosineLaw_iff {σ : S ≃* S} {α : ℂ} {g f : S → ℂ} :
    IsGenCosineLaw σ α g f ↔
      ∀ x y : S, g (x * σ y) = g x * g y - f x * f y + α * f (x * σ y) := by rfl

end FunctionalEquations

section PrimeLayerProperties

variable {S : Type*} [Semigroup S]

/-- Section 2, Lemma 2.1(a): for a multiplicative homomorphism `χ : S →ₙ* ℂ`, multiplying an
element `p ∈ χ.primeLayer` on the left or right by `u ∉ χ.nullIdeal` preserves membership in
`χ.primeLayer`. -/
theorem mul_mem_primeLayer_of_notMem_nullIdeal (χ : S →ₙ* ℂ)
    {u p : S} (hu : u ∉ χ.nullIdeal) (hp : p ∈ χ.primeLayer) :
    u * p ∈ χ.primeLayer ∧ p * u ∈ χ.primeLayer :=
  ⟨χ.mul_left_mem_primeLayer hp hu, χ.mul_right_mem_primeLayer hp hu⟩

private lemma apply_mem_diff_nullIdeal_comp_iff {σ : S ≃* S} (hσ : Function.Involutive σ)
    (χ : S →ₙ* ℂ) {z : S} :
    σ z ∈ (χ.comp σ.toMulHom).nullIdeal \ sqSet (χ.comp σ.toMulHom).nullIdeal ↔
      z ∈ χ.nullIdeal \ sqSet χ.nullIdeal := by
  simp only [Set.mem_sdiff, MulHom.mem_nullIdeal_iff, MulHom.comp_apply, MulEquiv.coe_toMulHom,
    hσ z, mem_sqSet_iff]
  refine and_congr_right' (not_congr ⟨?_, ?_⟩)
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨σ a, ha, σ b, hb, ?_⟩
    rw [← map_mul, hab, hσ z]
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨σ x, ?_, σ y, ?_, (map_mul σ x y).symm⟩
    · simpa [hσ x] using hx
    · simpa [hσ y] using hy

private lemma apply_mem_primeLayer_comp {σ : S ≃* S} (hσ : Function.Involutive σ)
    (χ : S →ₙ* ℂ) {p : S} (hp : p ∈ χ.primeLayer) :
    σ p ∈ (χ.comp σ.toMulHom).primeLayer := by
  rw [MulHom.mem_primeLayer_iff] at hp ⊢
  rcases hp with ⟨hp0, hp_act⟩
  refine ⟨(apply_mem_diff_nullIdeal_comp_iff hσ χ).2 hp0, fun u hu v hv ↦ ?_⟩
  have hsu : σ u ∉ χ.nullIdeal := by simpa [MulHom.mem_nullIdeal_iff] using hu
  have hsv : σ v ∉ χ.nullIdeal := by simpa [MulHom.mem_nullIdeal_iff] using hv
  have hact := hp_act (σ u) hsu (σ v) hsv
  refine ⟨?_, ?_, ?_⟩
  · have h1 : u * σ p = σ (σ u * p) := by rw [map_mul, hσ u]
    rw [h1, apply_mem_diff_nullIdeal_comp_iff hσ χ]
    exact hact.1
  · have h2 : σ p * v = σ (p * σ v) := by rw [map_mul, hσ v]
    rw [h2, apply_mem_diff_nullIdeal_comp_iff hσ χ]
    exact hact.2.1
  · have h3 : u * σ p * v = σ (σ u * p * σ v) := by rw [map_mul, map_mul, hσ u, hσ v]
    rw [h3, apply_mem_diff_nullIdeal_comp_iff hσ χ]
    exact hact.2.2

/-- Under an involutive automorphism `σ : S ≃* S`, `σ p` belongs to `(χ.comp σ.toMulHom).primeLayer`
if and only if `p` belongs to `χ.primeLayer`. -/
theorem apply_mem_primeLayer_comp_iff {σ : S ≃* S} (hσ : Function.Involutive σ)
    (χ : S →ₙ* ℂ) {p : S} :
    σ p ∈ (χ.comp σ.toMulHom).primeLayer ↔ p ∈ χ.primeLayer := by
  refine ⟨fun h ↦ ?_, apply_mem_primeLayer_comp hσ χ⟩
  have h' := apply_mem_primeLayer_comp hσ (χ.comp σ.toMulHom) h
  have hcomp : (χ.comp σ.toMulHom).comp σ.toMulHom = χ := by
    ext x; simp [hσ x]
  rwa [hσ p, hcomp] at h'

/-- Section 2, Lemma 2.1(b): under an involutive automorphism `σ : S ≃* S`, the image of
`χ.primeLayer` equals `(χ.comp σ.toMulHom).primeLayer`. -/
theorem image_primeLayer_eq (σ : S ≃* S) (hσ : Function.Involutive σ) (χ : S →ₙ* ℂ) :
    σ '' χ.primeLayer = (χ.comp σ.toMulHom).primeLayer := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact apply_mem_primeLayer_comp hσ χ hp
  · intro hq
    refine ⟨σ q, ?_, hσ q⟩
    rwa [← apply_mem_primeLayer_comp_iff hσ χ, hσ q]

/-- Section 2, Lemma 2.1(b) (invariant case): when `χ.comp σ.toMulHom = χ`, `σ` maps `χ.primeLayer`
onto itself. -/
theorem image_primeLayer_eq_self (σ : S ≃* S) {χ : S →ₙ* ℂ}
    (hχ_even : χ.comp σ.toMulHom = χ) : σ '' χ.primeLayer = χ.primeLayer :=
  MulHom.image_primeLayer hχ_even

end PrimeLayerProperties

section LinearIndependence

variable {S : Type*} [Semigroup S]

/-- Distinct non-zero complex-valued multiplicative functions on any semigroup `S` are linearly
independent over `ℂ`. -/
theorem linearIndependent_isMultiplicative_ne_zero :
    LinearIndependent ℂ (Subtype.val : {χ : S → ℂ // IsMultiplicative χ ∧ χ ≠ 0} → (S → ℂ)) := by
  let emb : {χ : S → ℂ // IsMultiplicative χ ∧ χ ≠ 0} → (S →ₙ* ℂ) := fun χ ↦ χ.2.1.toMulHom
  have hinj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (funext fun x ↦ congrArg (fun φ : S →ₙ* ℂ ↦ φ x) hab)
  have hne : ∀ i : {χ : S → ℂ // IsMultiplicative χ ∧ χ ≠ 0}, (emb i : S → ℂ) ≠ 0 :=
    fun i ↦ i.2.2
  exact MulHom.linearIndependent_of_ne_zero hinj hne

/-- If a finite `ℂ`-linear combination of distinct non-zero multiplicative functions on `S`
vanishes identically, then every coefficient vanishes. -/
theorem eq_zero_of_sum_smul_isMultiplicative_eq_zero {F : Finset (S → ℂ)}
    (hF : ∀ χ ∈ F, IsMultiplicative χ ∧ χ ≠ 0) {c : (S → ℂ) → ℂ}
    (hsum : ∑ χ ∈ F, c χ • χ = 0) : ∀ χ ∈ F, c χ = 0 := by
  classical
  let emb : {χ // χ ∈ F} ↪ {χ : S → ℂ // IsMultiplicative χ ∧ χ ≠ 0} :=
    ⟨fun χ ↦ ⟨χ.1, hF χ.1 χ.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hlin := linearIndependent_iff'.1 (linearIndependent_isMultiplicative_ne_zero (S := S))
    (F.attach.map emb) (fun x ↦ c x.1)
  have hsum' : ∑ x ∈ F.attach.map emb, c x.1 • x.1 = 0 := by
    rw [Finset.sum_map]
    change ∑ x ∈ F.attach, c x.1 • x.1 = 0
    rwa [Finset.sum_attach F (fun χ ↦ c χ • χ)]
  intro χ hχ
  exact hlin hsum' ⟨χ, hF χ hχ⟩ (Finset.mem_map.2 ⟨⟨χ, hχ⟩, Finset.mem_attach _ _, rfl⟩)

/-- Two distinct non-zero multiplicative functions on `S` are linearly independent over `ℂ`. -/
theorem linearIndependent_pair_of_isMultiplicative_ne_zero {χ₁ χ₂ : S → ℂ}
    (hχ₁ : IsMultiplicative χ₁) (hχ₁0 : χ₁ ≠ 0)
    (hχ₂ : IsMultiplicative χ₂) (hχ₂0 : χ₂ ≠ 0) (hne : χ₁ ≠ χ₂) :
    LinearIndependent ℂ ![χ₁, χ₂] := by
  classical
  rw [LinearIndependent.pair_iff]
  intro a b hab
  let F : Finset (S → ℂ) := {χ₁, χ₂}
  let c : (S → ℂ) → ℂ := fun χ ↦ if χ = χ₁ then a else b
  have hF : ∀ χ ∈ F, IsMultiplicative χ ∧ χ ≠ 0 := by
    intro χ hχ
    rcases Finset.mem_insert.1 hχ with rfl | hχ
    · exact ⟨hχ₁, hχ₁0⟩
    · rw [Finset.mem_singleton.1 hχ]
      exact ⟨hχ₂, hχ₂0⟩
  have hsum : ∑ χ ∈ F, c χ • χ = 0 := by
    rw [Finset.sum_pair hne]
    simpa [c, hne.symm] using hab
  have hc := eq_zero_of_sum_smul_isMultiplicative_eq_zero hF hsum
  have ha : a = 0 := by simpa [c] using hc χ₁ (Finset.mem_insert_self χ₁ {χ₂})
  have hb : b = 0 := by
    simpa [c, hne.symm] using hc χ₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self χ₂))
  exact ⟨ha, hb⟩

end LinearIndependence

section PairLinearIndependence

variable {S : Type*}

/-- A pair `![f, g]` of complex-valued functions on `S` is linearly independent over `ℂ` if and
only if `a • f + b • g = 0` implies `a = 0 ∧ b = 0`. -/
theorem linearIndependent_pair_iff {f g : S → ℂ} :
    LinearIndependent ℂ ![f, g] ↔ ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 :=
  LinearIndependent.pair_iff

/-- A pair `![f, g]` of complex-valued functions on `S` is linearly dependent over `ℂ` if and only
if there exist scalars `a, b : ℂ`, not both zero, such that `a • f + b • g = 0`. -/
theorem not_linearIndependent_pair_iff {f g : S → ℂ} :
    ¬ LinearIndependent ℂ ![f, g] ↔ ∃ a b : ℂ, a • f + b • g = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
  rw [linearIndependent_pair_iff]
  constructor
  · intro h
    by_contra! hall
    exact h hall
  · rintro ⟨a, b, hab, hne⟩ hall
    rcases hne with ha | hb
    · exact ha (hall a b hab).1
    · exact hb (hall a b hab).2

/-- If `g ≠ 0` and `![g, f]` is linearly dependent over `ℂ`, then `f` is a scalar multiple of
`g`. -/
theorem exists_scalar_of_not_linearIndependent_of_ne_zero {g f : S → ℂ} (hg : g ≠ 0)
    (hdep : ¬ LinearIndependent ℂ ![g, f]) : ∃ c : ℂ, f = c • g := by
  obtain ⟨a, b, hab, hne⟩ := not_linearIndependent_pair_iff.1 hdep
  by_cases hb : b = 0
  · subst hb
    rw [zero_smul, add_zero] at hab
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hg
    have ha : a = 0 := (mul_eq_zero.1 (by simpa using congrFun hab x₀)).resolve_right hx₀
    exact False.elim ((hne.resolve_right (not_not.2 rfl)) ha)
  · refine ⟨-b⁻¹ * a, ?_⟩
    ext x
    have hx : a * g x + b * f x = 0 := by simpa using congrFun hab x
    have hbf : b * f x = -a * g x := by
      calc
        b * f x = (a * g x + b * f x) - a * g x := by ring
        _ = 0 - a * g x := by rw [hx]
        _ = -a * g x := by ring
    calc
      f x = b⁻¹ * (b * f x) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      _ = b⁻¹ * (-a * g x) := by rw [hbf]
      _ = ((-b⁻¹ * a) • g) x := by simp only [Pi.smul_apply, smul_eq_mul]; ring

end PairLinearIndependence

end Papers.arxiv_2210_08133
