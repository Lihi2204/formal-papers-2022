module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Linarith

/-!
# Polynomial Spaces and Color-Focusing Trees for `arxiv-2210.14311`

This module constructs the hierarchy of polynomial spaces $\mathbb{P}_n$ (`PolySpace n`) inside
the ambient additive groups `PolyAmbient n`, together with fraction-field embeddings, denominator
clearing scales `MultScale n`, substitution/evaluation, and finite level trees `LevelTree`.

## Main declarations

- `Papers.«arxiv-2210.14311».PolyBase`, `Papers.«arxiv-2210.14311».PolyFrac`,
  `Papers.«arxiv-2210.14311».posPolySubmonoid`, `Papers.«arxiv-2210.14311».IsPosDenom`,
  `Papers.«arxiv-2210.14311».IsPosFrac`: base rational-function carriers with positive-coefficient
  denominators.
- `Papers.«arxiv-2210.14311».PolyAmbient`, `Papers.«arxiv-2210.14311».IsPosPoly`,
  `Papers.«arxiv-2210.14311».PolySpace`: ambient zero-constant polynomial groups and positive-cone
  spaces $\mathbb{P}_n$.
- `Papers.«arxiv-2210.14311».ambientToFrac`, `Papers.«arxiv-2210.14311».MultScale`,
  `Papers.«arxiv-2210.14311».scaleAmbient`: injective embeddings into `PolyFrac n` and
  denominator-clearing scalings.
- `Papers.«arxiv-2210.14311».LevelTree`, `Papers.«arxiv-2210.14311».LevelTree.level`: finite trees
  indexed by products of finite polynomial alphabets.

## Source correspondence

- `main.tex` (`arXiv:2210.14311`):
  - Section 2.1 (`Trees`): `LevelTree`, `LevelTree.level`, `LevelTree.snoc`.
  - Section 2.2 (`subsection poly`, polynomial spaces $\mathbb{P}_n$ and substitution $P(d)$):
    `PolyAmbient`, `IsPosPoly`, `PolySpace`, `ambientToFrac`, `MultScale`, `scaleAmbient`.

## Formalization notes

- Definition of $\mathbb{P}_{n+1}$ (`main_formatted.tex`, Definition 2.1): formalized so
  coefficients belong to the positive-denominator semifield and zero terms are permitted when at
  least one coefficient is positive, ensuring closure under addition and multiplication while
  preserving nonvanishing and additive thickness inside `PolyAmbient n`. See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-! ### 1. Base rational functions and positive cones -/

/-- The base multivariable polynomial ring in `n` indeterminates over `ℚ`. -/
abbrev PolyBase (n : ℕ) : Type := MvPolynomial (Fin n) ℚ

/-- The fraction field `ℚ(x₀, ..., x_{n-1})` of `PolyBase n`. -/
abbrev PolyFrac (n : ℕ) : Type := FractionRing (PolyBase n)

/-- A multivariable polynomial has nonnegative coefficients if all its coefficients are `≥ 0`. -/
@[expose] def IsNonnegCoeff {n : ℕ} (f : PolyBase n) : Prop :=
  ∀ m : Fin n →₀ ℕ, 0 ≤ f.coeff m

/-- Definitional unfolding of `IsNonnegCoeff`. -/
lemma isNonnegCoeff_def {n : ℕ} (f : PolyBase n) :
    IsNonnegCoeff f = (∀ m : Fin n →₀ ℕ, 0 ≤ f.coeff m) := rfl

/-- Characterization of `IsNonnegCoeff`. -/
@[simp]
lemma isNonnegCoeff_iff {n : ℕ} {f : PolyBase n} :
    IsNonnegCoeff f ↔ ∀ m : Fin n →₀ ℕ, 0 ≤ f.coeff m := Iff.rfl

lemma isNonnegCoeff_one (n : ℕ) : IsNonnegCoeff (1 : PolyBase n) := by
  intro m
  rw [MvPolynomial.coeff_one]
  split_ifs <;> norm_num

lemma isNonnegCoeff_add {n : ℕ} {f g : PolyBase n}
    (hf : IsNonnegCoeff f) (hg : IsNonnegCoeff g) : IsNonnegCoeff (f + g) := by
  intro m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_nonneg (hf m) (hg m)

lemma isNonnegCoeff_mul {n : ℕ} {f g : PolyBase n}
    (hf : IsNonnegCoeff f) (hg : IsNonnegCoeff g) : IsNonnegCoeff (f * g) := by
  intro m
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hf ab.1) (hg ab.2)

lemma isNonnegCoeff_add_ne_zero {n : ℕ} {f g : PolyBase n}
    (hf : f ≠ 0) (hf_nn : IsNonnegCoeff f) (hg_nn : IsNonnegCoeff g) : f + g ≠ 0 := by
  intro h0
  apply hf
  ext m
  have hm : (f + g).coeff m = 0 := by simp [h0]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
  have hfm := hf_nn m
  have hgm := hg_nn m
  change f.coeff m = (0 : ℚ)
  linarith

/-- The multiplicative submonoid of nonzero polynomials in `PolyBase n` with nonnegative
coefficients. -/
def posPolySubmonoid (n : ℕ) : Submonoid (PolyBase n) where
  carrier := {f : PolyBase n | f ≠ 0 ∧ IsNonnegCoeff f}
  mul_mem' := fun ⟨hf0, hf⟩ ⟨hg0, hg⟩ ↦ ⟨mul_ne_zero hf0 hg0, isNonnegCoeff_mul hf hg⟩
  one_mem' := ⟨one_ne_zero, isNonnegCoeff_one n⟩

/-- Membership characterization for `posPolySubmonoid`. -/
@[simp]
lemma mem_posPolySubmonoid_iff {n : ℕ} {f : PolyBase n} :
    f ∈ posPolySubmonoid n ↔ f ≠ 0 ∧ IsNonnegCoeff f := Iff.rfl

/-- An element of `PolyFrac n` has positive-polynomial denominator if it equals `a / b` with
`b ∈ posPolySubmonoid n`. -/
@[expose] def IsPosDenom {n : ℕ} (x : PolyFrac n) : Prop :=
  ∃ (a : PolyBase n) (b : posPolySubmonoid n),
    x = algebraMap (PolyBase n) (PolyFrac n) a / algebraMap (PolyBase n) (PolyFrac n) b.1

/-- Characterization of `IsPosDenom`. -/
@[simp]
lemma isPosDenom_iff {n : ℕ} {x : PolyFrac n} :
    IsPosDenom x ↔ ∃ (a : PolyBase n) (b : posPolySubmonoid n),
      x = algebraMap (PolyBase n) (PolyFrac n) a / algebraMap (PolyBase n) (PolyFrac n) b.1 :=
  Iff.rfl

lemma isPosDenom_zero (n : ℕ) : IsPosDenom (0 : PolyFrac n) :=
  ⟨0, 1, by simp⟩

lemma isPosDenom_one (n : ℕ) : IsPosDenom (1 : PolyFrac n) :=
  ⟨1, 1, by simp⟩

private lemma isPosDenom_neg {n : ℕ} {x : PolyFrac n} (hx : IsPosDenom x) :
    IsPosDenom (-x) := by
  rcases hx with ⟨a, b, rfl⟩
  exact ⟨-a, b, by simp [neg_div]⟩

private lemma isPosDenom_add {n : ℕ} {x y : PolyFrac n}
    (hx : IsPosDenom x) (hy : IsPosDenom y) : IsPosDenom (x + y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * b₂.1 + a₂ * b₁.1, b₁ * b₂, ?_⟩
  have hb₁ : algebraMap (PolyBase n) (PolyFrac n) b₁.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero b₁.2.1)
  have hb₂ : algebraMap (PolyBase n) (PolyFrac n) b₂.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero b₂.2.1)
  simp only [Submonoid.coe_mul, map_add, map_mul]
  rw [div_add_div _ _ hb₁ hb₂, mul_comm (algebraMap (PolyBase n) (PolyFrac n) b₁.1)]

private lemma isPosDenom_mul {n : ℕ} {x y : PolyFrac n}
    (hx : IsPosDenom x) (hy : IsPosDenom y) : IsPosDenom (x * y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, ?_⟩
  simp only [Submonoid.coe_mul, map_mul]
  ring

/-- The subring of `PolyFrac n` consisting of rational functions with a positive-polynomial
denominator. -/
def posDenomSubring (n : ℕ) : Subring (PolyFrac n) where
  carrier := {x : PolyFrac n | IsPosDenom x}
  zero_mem' := isPosDenom_zero n
  one_mem' := isPosDenom_one n
  add_mem' := isPosDenom_add
  neg_mem' := isPosDenom_neg
  mul_mem' := isPosDenom_mul

/-- Membership characterization for `posDenomSubring`. -/
@[simp]
lemma mem_posDenomSubring_iff {n : ℕ} {x : PolyFrac n} :
    x ∈ posDenomSubring n ↔ IsPosDenom x := Iff.rfl

/-- An element of `PolyFrac n` is a positive rational function if it equals `a / b` with
`a, b ∈ posPolySubmonoid n`. -/
@[expose] def IsPosFrac {n : ℕ} (x : PolyFrac n) : Prop :=
  ∃ a b : posPolySubmonoid n,
    x = algebraMap (PolyBase n) (PolyFrac n) a.1 / algebraMap (PolyBase n) (PolyFrac n) b.1

/-- Characterization of `IsPosFrac`. -/
@[simp]
lemma isPosFrac_iff {n : ℕ} {x : PolyFrac n} :
    IsPosFrac x ↔ ∃ a b : posPolySubmonoid n,
      x = algebraMap (PolyBase n) (PolyFrac n) a.1 / algebraMap (PolyBase n) (PolyFrac n) b.1 :=
  Iff.rfl

/-- Every element satisfying `IsPosFrac` also satisfies `IsPosDenom`. -/
theorem IsPosFrac.isPosDenom {n : ℕ} {x : PolyFrac n} (hx : IsPosFrac x) : IsPosDenom x :=
  let ⟨a, b, h⟩ := hx; ⟨a.1, b, h⟩

/-- Every element satisfying `IsPosFrac` is nonzero. -/
theorem IsPosFrac.ne_zero {n : ℕ} {x : PolyFrac n} (hx : IsPosFrac x) : x ≠ 0 := by
  rcases hx with ⟨a, b, rfl⟩
  have ha : algebraMap (PolyBase n) (PolyFrac n) a.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero a.2.1)
  have hb : algebraMap (PolyBase n) (PolyFrac n) b.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero b.2.1)
  exact div_ne_zero ha hb

/-- Every element satisfying `IsPosFrac` has an inverse satisfying `IsPosFrac`. -/
theorem IsPosFrac.inv {n : ℕ} {x : PolyFrac n} (hx : IsPosFrac x) : IsPosFrac x⁻¹ := by
  rcases hx with ⟨a, b, rfl⟩
  exact ⟨b, a, by rw [inv_div]⟩

/-- Addition preserves `IsPosFrac`. -/
theorem IsPosFrac.add {n : ℕ} {x y : PolyFrac n} (hx : IsPosFrac x) (hy : IsPosFrac y) :
    IsPosFrac (x + y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨⟨a₁.1 * b₂.1 + a₂.1 * b₁.1,
    isNonnegCoeff_add_ne_zero (mul_ne_zero a₁.2.1 b₂.2.1)
      (isNonnegCoeff_mul a₁.2.2 b₂.2.2) (isNonnegCoeff_mul a₂.2.2 b₁.2.2),
    isNonnegCoeff_add (isNonnegCoeff_mul a₁.2.2 b₂.2.2) (isNonnegCoeff_mul a₂.2.2 b₁.2.2)⟩,
    b₁ * b₂, ?_⟩
  have hb₁ : algebraMap (PolyBase n) (PolyFrac n) b₁.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero b₁.2.1)
  have hb₂ : algebraMap (PolyBase n) (PolyFrac n) b₂.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero b₂.2.1)
  simp only [Submonoid.coe_mul, map_add, map_mul]
  rw [div_add_div _ _ hb₁ hb₂, mul_comm (algebraMap (PolyBase n) (PolyFrac n) b₁.1)]

/-- Addition of an `IsPosFrac` element and an `IsPosFrac ∪ {0}` element satisfies `IsPosFrac`. -/
theorem IsPosFrac.add_nonneg {n : ℕ} {x y : PolyFrac n}
    (hx : IsPosFrac x) (hy : y = 0 ∨ IsPosFrac y) : IsPosFrac (x + y) := by
  rcases hy with rfl | hy
  · simpa using hx
  · exact hx.add hy

/-- Multiplication preserves `IsPosFrac`. -/
theorem IsPosFrac.mul {n : ℕ} {x y : PolyFrac n} (hx : IsPosFrac x) (hy : IsPosFrac y) :
    IsPosFrac (x * y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, ?_⟩
  simp only [Submonoid.coe_mul, map_mul]
  ring

/-- Division preserves `IsPosFrac`. -/
theorem IsPosFrac.div {n : ℕ} {x y : PolyFrac n} (hx : IsPosFrac x) (hy : IsPosFrac y) :
    IsPosFrac (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Positive integers cast to `IsPosFrac` in `PolyFrac n`. -/
theorem isPosFrac_natCast (n : ℕ) (k : ℕ+) : IsPosFrac ((k : PolyFrac n)) := by
  refine ⟨⟨MvPolynomial.C (k : ℚ), MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr k.ne_zero),
    fun m ↦ by rw [MvPolynomial.coeff_C]; split_ifs <;> positivity⟩, 1, ?_⟩
  simp

/-! ### 2. Ambient polynomial spaces `PolyAmbient` and positive cones `IsPosPoly` -/

/-- Zero-constant polynomials over a commutative ring `R`. -/
@[ext]
structure ZeroConstPoly (R : Type*) [CommRing R] where
  /-- The underlying zero-constant polynomial. -/
  poly : Polynomial R
  coeff_zero : poly.coeff 0 = 0

private lemma zeroConstPoly_nsmul_zero {R : Type*} [CommRing R] (p : Polynomial R) :
    (0 : ℕ) • p = 0 := zero_smul ℕ p

instance {R : Type*} [CommRing R] : NonUnitalCommRing (ZeroConstPoly R) where
  zero := ⟨0, Polynomial.coeff_zero 0⟩
  add p q := ⟨p.poly + q.poly, by simp [p.coeff_zero, q.coeff_zero]⟩
  neg p := ⟨-p.poly, by simp [p.coeff_zero]⟩
  sub p q := ⟨p.poly - q.poly, by simp [p.coeff_zero, q.coeff_zero]⟩
  mul p q := ⟨p.poly * q.poly, by simp [Polynomial.mul_coeff_zero, p.coeff_zero]⟩
  nsmul k p := ⟨k • p.poly, by simp [p.coeff_zero]⟩
  zsmul z p := ⟨z • p.poly, by simp [p.coeff_zero]⟩
  add_assoc a b c := ZeroConstPoly.ext (add_assoc a.poly b.poly c.poly)
  zero_add a := ZeroConstPoly.ext (zero_add a.poly)
  add_zero a := ZeroConstPoly.ext (add_zero a.poly)
  nsmul_zero a := ZeroConstPoly.ext (zero_smul ℕ a.poly)
  nsmul_succ n a := ZeroConstPoly.ext (succ_nsmul a.poly n)
  zsmul_zero' a := ZeroConstPoly.ext (zero_smul ℤ a.poly)
  zsmul_succ' n a := ZeroConstPoly.ext (SubNegMonoid.zsmul_succ' n a.poly)
  zsmul_neg' n a := ZeroConstPoly.ext (SubNegMonoid.zsmul_neg' n a.poly)
  neg_add_cancel a := ZeroConstPoly.ext (neg_add_cancel a.poly)
  add_comm a b := ZeroConstPoly.ext (add_comm a.poly b.poly)
  sub_eq_add_neg a b := ZeroConstPoly.ext (sub_eq_add_neg a.poly b.poly)
  left_distrib a b c := ZeroConstPoly.ext (left_distrib a.poly b.poly c.poly)
  right_distrib a b c := ZeroConstPoly.ext (right_distrib a.poly b.poly c.poly)
  zero_mul a := ZeroConstPoly.ext (zero_mul a.poly)
  mul_zero a := ZeroConstPoly.ext (mul_zero a.poly)
  mul_assoc a b c := ZeroConstPoly.ext (mul_assoc a.poly b.poly c.poly)
  mul_comm a b := ZeroConstPoly.ext (mul_comm a.poly b.poly)

@[simp]
lemma zeroConstPoly_zero_poly {R : Type*} [CommRing R] :
    (0 : ZeroConstPoly R).poly = 0 := rfl

@[simp]
lemma zeroConstPoly_add_poly {R : Type*} [CommRing R] (p q : ZeroConstPoly R) :
    (p + q).poly = p.poly + q.poly := rfl

@[simp]
lemma zeroConstPoly_neg_poly {R : Type*} [CommRing R] (p : ZeroConstPoly R) :
    (-p).poly = -p.poly := rfl

@[simp]
lemma zeroConstPoly_sub_poly {R : Type*} [CommRing R] (p q : ZeroConstPoly R) :
    (p - q).poly = p.poly - q.poly := rfl

@[simp]
lemma zeroConstPoly_mul_poly {R : Type*} [CommRing R] (p q : ZeroConstPoly R) :
    (p * q).poly = p.poly * q.poly := rfl

/-- The ambient additive commutative group and non-unital commutative ring at level `n`:
`ℤ` for `n = 0`, and zero-constant polynomials over `posDenomSubring (n - 1)` for `n ≥ 1`. -/
@[expose]
def PolyAmbient : ℕ → Type
  | 0 => ℤ
  | n + 1 => ZeroConstPoly (posDenomSubring n)

instance (n : ℕ) : NonUnitalCommRing (PolyAmbient n) :=
  match n with
  | 0 => inferInstanceAs (NonUnitalCommRing ℤ)
  | _ + 1 => inferInstanceAs (NonUnitalCommRing (ZeroConstPoly (posDenomSubring _)))

/-- The additive equivalence `PolyAmbient 0 ≃+ ℤ`. -/
@[expose]
def ambientIntEquiv : PolyAmbient 0 ≃+ ℤ where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma ambientIntEquiv_symm_apply (z : ℤ) : ambientIntEquiv.symm z = z := rfl

lemma ambientIntEquiv_apply_symm (z : ℤ) : ambientIntEquiv (ambientIntEquiv.symm z) = z := rfl

@[simp]
lemma ambientIntEquiv_mul (x y : PolyAmbient 0) :
    ambientIntEquiv (x * y) = ambientIntEquiv x * ambientIntEquiv y := by
  change (x : ℤ) * (y : ℤ) = x * y
  rfl

/-- The canonical non-unital ring embedding `PolyAmbient (n + 1) →ₙ+* Polynomial (PolyFrac n)`. -/
def toPoly {n : ℕ} : PolyAmbient (n + 1) →ₙ+* Polynomial (PolyFrac n) where
  toFun p := p.poly.map (posDenomSubring n).subtype
  map_zero' := by
    have h0 : (0 : PolyAmbient (n + 1)).poly = 0 := rfl
    simp [h0]
  map_add' p q := by
    have ha : (p + q).poly = p.poly + q.poly := rfl
    simp [ha]
  map_mul' p q := by
    have hm : (p * q).poly = p.poly * q.poly := rfl
    simp [hm]

lemma toPoly_def {n : ℕ} (p : PolyAmbient (n + 1)) :
    toPoly p = p.poly.map (posDenomSubring n).subtype := by rfl

/-- Construct an element of `PolyAmbient (n + 1)` from a zero-constant polynomial in
`Polynomial (PolyFrac n)` whose coefficients satisfy `IsPosDenom`. -/
def ofPoly {n : ℕ} (p : Polynomial (PolyFrac n)) (hp0 : p.coeff 0 = 0)
    (hp : ∀ j : ℕ, IsPosDenom (p.coeff j)) : PolyAmbient (n + 1) :=
  ⟨∑ j ∈ p.support, Polynomial.monomial j ⟨p.coeff j, hp j⟩, by
    change (Polynomial.lcoeff _ 0) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; exact Subtype.ext hp0
    · rfl⟩

@[simp]
lemma toPoly_ofPoly {n : ℕ} (p : Polynomial (PolyFrac n)) (hp0 : p.coeff 0 = 0)
    (hp : ∀ j : ℕ, IsPosDenom (p.coeff j)) : toPoly (ofPoly p hp0 hp) = p := by
  change (∑ j ∈ p.support, Polynomial.monomial j ⟨p.coeff j, hp j⟩).map
    (posDenomSubring n).subtype = p
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_monomial, Subring.coe_subtype]
  exact Polynomial.sum_monomial_eq p

theorem toPoly_injective {n : ℕ} : Function.Injective (toPoly (n := n)) := by
  intro p q hpq
  apply ZeroConstPoly.ext
  ext j
  have h := congrArg (fun r : Polynomial (PolyFrac n) ↦ r.coeff j) hpq
  simpa [toPoly_def] using h

@[simp]
theorem toPoly_inj {n : ℕ} {p q : PolyAmbient (n + 1)} : toPoly p = toPoly q ↔ p = q :=
  toPoly_injective.eq_iff

@[simp]
theorem coeff_zero_toPoly {n : ℕ} (p : PolyAmbient (n + 1)) : (toPoly p).coeff 0 = 0 := by
  rw [toPoly_def, Polynomial.coeff_map, p.coeff_zero, map_zero]

theorem isPosDenom_coeff_toPoly {n : ℕ} (p : PolyAmbient (n + 1)) (j : ℕ) :
    IsPosDenom ((toPoly p).coeff j) := by
  rw [toPoly_def, Polynomial.coeff_map]
  exact (p.poly.coeff j).2

/-- The distinguished variable `x_{n+1}` in `PolyAmbient (n + 1)`. -/
def varX (n : ℕ) : PolyAmbient (n + 1) :=
  ofPoly Polynomial.X Polynomial.coeff_X_zero fun j ↦ by
    rw [Polynomial.coeff_X]
    split_ifs
    · exact isPosDenom_one n
    · exact isPosDenom_zero n

@[simp]
lemma toPoly_varX (n : ℕ) : toPoly (varX n) = Polynomial.X := by
  simp [varX]

/-- Scalar multiplication of `PolyAmbient (n + 1)` by an element of `PolyFrac n` satisfying
`IsPosDenom`. -/
def smulPosDenom {n : ℕ} (c : PolyFrac n) (hc : IsPosDenom c)
    (p : PolyAmbient (n + 1)) : PolyAmbient (n + 1) :=
  ofPoly (Polynomial.C c * toPoly p) (by simp) fun j ↦ by
    rw [Polynomial.coeff_C_mul]
    exact (posDenomSubring n).mul_mem hc (isPosDenom_coeff_toPoly p j)

@[simp]
lemma toPoly_smulPosDenom {n : ℕ} (c : PolyFrac n) (hc : IsPosDenom c)
    (p : PolyAmbient (n + 1)) : toPoly (smulPosDenom c hc p) = Polynomial.C c * toPoly p := by
  simp [smulPosDenom]

/-- Positive powers `x ^ k` (`k : ℕ+`) in `PolyAmbient n`. -/
def posPow {n : ℕ} (x : PolyAmbient n) (k : ℕ+) : PolyAmbient n :=
  Nat.rec x (fun _ acc ↦ acc * x) ((k : ℕ) - 1)

@[simp]
lemma posPow_one {n : ℕ} (x : PolyAmbient n) : posPow x 1 = x := by
  dsimp [posPow]

lemma posPow_succ {n : ℕ} (x : PolyAmbient n) (k : ℕ+) :
    posPow x (k + 1) = posPow x k * x := by
  have hk : (k : ℕ) - 1 + 1 = ((k + 1 : ℕ+) : ℕ) - 1 := by
    have := k.pos; rw [PNat.add_coe, PNat.one_coe]; omega
  rw [posPow, posPow, ← hk]

/-- Positive elements (`ℕ+` for `n = 0`; nonzero positive-coefficient polynomials for `n ≥ 1`),
representing $\mathbb{P}_n$ as a subset of `PolyAmbient n`. -/
@[expose]
def IsPosPoly : ∀ {n : ℕ}, PolyAmbient n → Prop
  | 0, z => 0 < ambientIntEquiv z
  | _ + 1, p => p ≠ 0 ∧ ∀ j : ℕ, (toPoly p).coeff j = 0 ∨ IsPosFrac ((toPoly p).coeff j)

/-- The canonical polynomial space $\mathbb{P}_n$ (`PolySpace n`) as a subtype of
`PolyAmbient n`. -/
abbrev PolySpace (n : ℕ) : Type := {x : PolyAmbient n // IsPosPoly x}

@[simp]
lemma isPosPoly_zero_iff (z : PolyAmbient 0) : IsPosPoly z ↔ 0 < ambientIntEquiv z := Iff.rfl

@[simp]
lemma isPosPoly_succ_iff {n : ℕ} (p : PolyAmbient (n + 1)) :
    IsPosPoly p ↔ p ≠ 0 ∧ ∀ j : ℕ, (toPoly p).coeff j = 0 ∨ IsPosFrac ((toPoly p).coeff j) :=
  Iff.rfl

/-- Every element satisfying `IsPosPoly` is nonzero. -/
theorem IsPosPoly.ne_zero {n : ℕ} {x : PolyAmbient n} (hx : IsPosPoly x) : x ≠ 0 := by
  cases n with
  | zero =>
    rw [isPosPoly_zero_iff] at hx
    intro h0
    subst h0
    simp only [map_zero] at hx
    omega
  | succ _ => exact hx.1

/-- `varX n` belongs to `PolySpace (n + 1)`. -/
theorem isPosPoly_varX (n : ℕ) : IsPosPoly (varX n) := by
  rw [isPosPoly_succ_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · intro h0
    have h1 := congrArg (fun r : Polynomial (PolyFrac n) ↦ r.coeff 1) (congrArg toPoly h0)
    simp [varX] at h1
  · rw [toPoly_varX, Polynomial.coeff_X]
    split_ifs
    · right; simpa using isPosFrac_natCast n 1
    · left; rfl

/-- Addition preserves `IsPosPoly`. -/
theorem IsPosPoly.add {n : ℕ} {x y : PolyAmbient n}
    (hx : IsPosPoly x) (hy : IsPosPoly y) : IsPosPoly (x + y) := by
  cases n with
  | zero =>
    rw [isPosPoly_zero_iff, map_add] at *
    omega
  | succ k =>
    rw [isPosPoly_succ_iff] at hx hy ⊢
    have hcoeff : ∀ j, (toPoly (x + y)).coeff j = 0 ∨ IsPosFrac ((toPoly (x + y)).coeff j) := by
      intro j
      rw [map_add, Polynomial.coeff_add]
      rcases hx.2 j with hx0 | hxp
      · rw [hx0, zero_add]; exact hy.2 j
      · exact Or.inr (hxp.add_nonneg (hy.2 j))
    have hne : x + y ≠ 0 := by
      intro h0
      apply hx.1
      rw [← toPoly_inj, map_zero]
      by_contra hpoly0
      have hj := Polynomial.leadingCoeff_ne_zero.mpr hpoly0
      set j := (toPoly x).natDegree
      have hsum : (toPoly (x + y)).coeff j = 0 := by simp [h0]
      rw [map_add, Polynomial.coeff_add] at hsum
      rcases hx.2 j with hx0 | hxp
      · exact hj hx0
      · have hpos := hxp.add_nonneg (hy.2 j)
        exact hpos.ne_zero hsum
    exact ⟨hne, hcoeff⟩

/-- Multiplication preserves `IsPosPoly`. -/
theorem IsPosPoly.mul {n : ℕ} {x y : PolyAmbient n}
    (hx : IsPosPoly x) (hy : IsPosPoly y) : IsPosPoly (x * y) := by
  cases n with
  | zero =>
    rw [isPosPoly_zero_iff, ambientIntEquiv_mul] at *
    exact mul_pos hx hy
  | succ k =>
    rw [isPosPoly_succ_iff] at hx hy ⊢
    have hx_ne : toPoly x ≠ 0 := fun h ↦ hx.1 (toPoly_injective (h.trans (map_zero toPoly).symm))
    have hy_ne : toPoly y ≠ 0 := fun h ↦ hy.1 (toPoly_injective (h.trans (map_zero toPoly).symm))
    have hmul_ne : x * y ≠ 0 := by
      intro h
      have h0 := congrArg toPoly h
      rw [map_mul, map_zero] at h0
      exact mul_ne_zero hx_ne hy_ne h0
    refine ⟨hmul_ne, fun j ↦ ?_⟩
    rw [map_mul, Polynomial.coeff_mul]
    have hsum : ∀ s : Finset (ℕ × ℕ),
        (∀ ab ∈ s, ((toPoly x).coeff ab.1 * (toPoly y).coeff ab.2 = 0) ∨
          IsPosFrac ((toPoly x).coeff ab.1 * (toPoly y).coeff ab.2)) →
        (∑ ab ∈ s, (toPoly x).coeff ab.1 * (toPoly y).coeff ab.2) = 0 ∨
          IsPosFrac (∑ ab ∈ s, (toPoly x).coeff ab.1 * (toPoly y).coeff ab.2) := by
      classical
      intro s hs
      induction s using Finset.induction_on with
      | empty => left; simp
      | @insert ab s hab ih =>
        rw [Finset.sum_insert hab]
        have hab' := hs ab (Finset.mem_insert_self _ _)
        have hs' := ih fun cd hcd ↦ hs cd (Finset.mem_insert_of_mem hcd)
        rcases hab' with h0 | hpos
        · rw [h0, zero_add]; exact hs'
        · exact Or.inr (hpos.add_nonneg hs')
    refine hsum _ fun ab _ ↦ ?_
    rcases hx.2 ab.1 with hx0 | hxp
    · left; simp [hx0]
    · rcases hy.2 ab.2 with hy0 | hyp
      · left; simp [hy0]
      · right; exact hxp.mul hyp

/-- Positive powers preserve `IsPosPoly`. -/
theorem IsPosPoly.posPow {n : ℕ} {x : PolyAmbient n} (hx : IsPosPoly x) (k : ℕ+) :
    IsPosPoly (posPow x k) := by
  induction k using PNat.recOn with
  | one => simpa using hx
  | succ k ih => rw [posPow_succ]; exact ih.mul hx

/-- Scalar multiplication by an `IsPosFrac` constant preserves `IsPosPoly`. -/
theorem IsPosPoly.smulPosDenom {n : ℕ} {c : PolyFrac n} (hc : IsPosFrac c)
    {p : PolyAmbient (n + 1)} (hp : IsPosPoly p) :
    IsPosPoly (Papers.arxiv_2210_14311.smulPosDenom c hc.isPosDenom p) := by
  rw [isPosPoly_succ_iff] at hp ⊢
  have hp_ne : toPoly p ≠ 0 := fun h ↦ hp.1 (toPoly_injective (h.trans (map_zero toPoly).symm))
  have hne : Papers.arxiv_2210_14311.smulPosDenom c hc.isPosDenom p ≠ 0 := by
    intro h0
    have hmul0 := congrArg toPoly h0
    rw [toPoly_smulPosDenom, map_zero, mul_eq_zero] at hmul0
    rcases hmul0 with hC | hp0
    · exact hc.ne_zero (Polynomial.C_eq_zero.mp hC)
    · exact hp_ne hp0
  refine ⟨hne, fun j ↦ ?_⟩
  rw [toPoly_smulPosDenom, Polynomial.coeff_C_mul]
  rcases hp.2 j with hj0 | hjp
  · left; simp [hj0]
  · right; exact hc.mul hjp

/-- Positive-integer `nsmul` preserves `IsPosPoly`. -/
theorem IsPosPoly.nsmul {n : ℕ} {k : ℕ} (hk : 0 < k) {x : PolyAmbient n} (hx : IsPosPoly x) :
    IsPosPoly (k • x) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction k' with
  | zero => simpa using hx
  | succ k' ih => rw [succ_nsmul]; exact (ih (Nat.succ_pos _)).add hx

/-! ### 3. Fraction-field embeddings `embedFrac` and `ambientToFrac` -/

private lemma rename_succ_pos {n : ℕ} (f : PolyBase n) (hf : f ∈ posPolySubmonoid n) :
    MvPolynomial.rename Fin.succ f ∈ posPolySubmonoid (n + 1) := by
  rw [mem_posPolySubmonoid_iff] at hf ⊢
  refine ⟨?_, fun m ↦ ?_⟩
  · intro h0
    exact hf.1 ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective n))
      (h0.trans (map_zero _).symm))
  · classical
    by_cases hm0 : m 0 = 0
    · have hsupp : (m.support : Set (Fin (n + 1))) ⊆ Set.range Fin.succ := by
        intro i hi
        revert hi
        refine Fin.cases ?_ (fun j _ ↦ ⟨j, rfl⟩) i
        intro hmem
        exfalso
        exact Finsupp.mem_support_iff.mp hmem hm0
      let m' : Fin n →₀ ℕ := m.comapDomain Fin.succ (Fin.succ_injective n).injOn
      have hmap : m'.mapDomain Fin.succ = m :=
        Finsupp.mapDomain_comapDomain Fin.succ (Fin.succ_injective n) m hsupp
      rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective n)]
      exact hf.2 m'
    · have hzero : (MvPolynomial.rename Fin.succ f).coeff m = 0 := by
        refine MvPolynomial.coeff_rename_eq_zero Fin.succ f m fun u hu ↦ ?_
        have h0 := congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g 0) hu
        have hnot : (0 : Fin (n + 1)) ∉ Set.range Fin.succ := by
          rintro ⟨j, hj⟩
          exact Fin.succ_ne_zero j hj
        rw [Finsupp.mapDomain_of_notMem_range u _ hnot] at h0
        exact absurd h0.symm hm0
      rw [hzero]

/-- Canonical embedding `PolyFrac n →+* PolyFrac (n + 1)` along `Fin.succ`. -/
def embedFrac (n : ℕ) : PolyFrac n →+* PolyFrac (n + 1) :=
  IsFractionRing.map (K := PolyFrac n) (L := PolyFrac (n + 1))
    (j := (MvPolynomial.rename Fin.succ : PolyBase n →ₐ[ℚ] PolyBase (n + 1)).toRingHom)
    (fun _ _ h ↦ MvPolynomial.rename_injective Fin.succ (Fin.succ_injective n) h)

theorem embedFrac_algebraMap (n : ℕ) (f : PolyBase n) :
    embedFrac n (algebraMap (PolyBase n) (PolyFrac n) f) =
      algebraMap (PolyBase (n + 1)) (PolyFrac (n + 1)) (MvPolynomial.rename Fin.succ f) := by
  dsimp [embedFrac, IsFractionRing.map]
  exact IsLocalization.map_eq (T := nonZeroDivisors (PolyBase (n + 1))) _ f

theorem embedFrac_injective (n : ℕ) : Function.Injective (embedFrac n) :=
  RingHom.injective (embedFrac n)

theorem IsPosDenom.embedFrac {n : ℕ} {x : PolyFrac n} (hx : IsPosDenom x) :
    IsPosDenom (Papers.arxiv_2210_14311.embedFrac n x) := by
  rcases hx with ⟨a, b, rfl⟩
  refine ⟨MvPolynomial.rename Fin.succ a, ⟨MvPolynomial.rename Fin.succ b.1,
    rename_succ_pos b.1 b.2⟩, ?_⟩
  simp only [map_div₀, embedFrac_algebraMap]

theorem IsPosFrac.embedFrac {n : ℕ} {x : PolyFrac n} (hx : IsPosFrac x) :
    IsPosFrac (Papers.arxiv_2210_14311.embedFrac n x) := by
  rcases hx with ⟨a, b, rfl⟩
  refine ⟨⟨MvPolynomial.rename Fin.succ a.1, rename_succ_pos a.1 a.2⟩,
    ⟨MvPolynomial.rename Fin.succ b.1, rename_succ_pos b.1 b.2⟩, ?_⟩
  simp only [map_div₀, embedFrac_algebraMap]

private def polyAmbientToFracZero : PolyAmbient 0 →ₙ+* PolyFrac 0 where
  toFun z := (ambientIntEquiv z : PolyFrac 0)
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' _ _ := by simp [ambientIntEquiv_mul]

private def polyAmbientToFracSucc (n : ℕ) : PolyAmbient (n + 1) →ₙ+* PolyFrac (n + 1) where
  toFun p := (toPoly p).eval₂ (embedFrac n)
    (algebraMap (PolyBase (n + 1)) (PolyFrac (n + 1)) (MvPolynomial.X 0))
  map_zero' := by simp
  map_add' _ _ := by simp [Polynomial.eval₂_add]
  map_mul' _ _ := by simp [Polynomial.eval₂_mul]

/-- Canonical non-unital ring embedding `PolyAmbient n →ₙ+* PolyFrac n`. -/
def ambientToFrac : ∀ (n : ℕ), PolyAmbient n →ₙ+* PolyFrac n
  | 0 => polyAmbientToFracZero
  | n + 1 => polyAmbientToFracSucc n

@[simp]
lemma ambientToFrac_zero (z : PolyAmbient 0) :
    ambientToFrac 0 z = (ambientIntEquiv z : PolyFrac 0) := by rfl

@[simp]
lemma ambientToFrac_succ (n : ℕ) (p : PolyAmbient (n + 1)) :
    ambientToFrac (n + 1) p = (toPoly p).eval₂ (embedFrac n)
      (algebraMap (PolyBase (n + 1)) (PolyFrac (n + 1)) (MvPolynomial.X 0)) := by rfl

private lemma finSuccEquiv_rename {n : ℕ} (c : PolyBase n) :
    MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.rename Fin.succ c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_symm_eq_eval₂ {n : ℕ} (f : Polynomial (PolyBase n)) :
    (MvPolynomial.finSuccEquiv ℚ n).symm f =
      f.eval₂ (MvPolynomial.rename Fin.succ : PolyBase n →ₐ[ℚ] PolyBase (n + 1)).toRingHom
        (MvPolynomial.X 0) := by
  apply (MvPolynomial.finSuccEquiv ℚ n).injective
  rw [AlgEquiv.apply_symm_apply]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, ← hp, ← hq]
  | monomial k c =>
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero]
    have hc : (MvPolynomial.finSuccEquiv ℚ n)
        ((MvPolynomial.rename Fin.succ : PolyBase n →ₐ[ℚ] PolyBase (n + 1)).toRingHom c) =
        Polynomial.C c := finSuccEquiv_rename c
    rw [hc]
    exact (Polynomial.C_mul_X_pow_eq_monomial).symm

private lemma prod_coe_posPoly {n : ℕ} (t : Finset ℕ) (g : ℕ → posPolySubmonoid n) :
    ((∏ i ∈ t, g i).1 : PolyBase n) = ∏ i ∈ t, (g i).1 := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert j t hjt ih =>
    rw [Finset.prod_insert hjt, Submonoid.coe_mul, ih, Finset.prod_insert hjt]

private lemma exists_commonDenom_poly {n : ℕ} (p : Polynomial (PolyFrac n))
    (hp : ∀ j : ℕ, IsPosDenom (p.coeff j)) :
    ∃ (D : posPolySubmonoid n) (f : Polynomial (PolyBase n)),
      Polynomial.C (algebraMap (PolyBase n) (PolyFrac n) D.1) * p =
        f.map (algebraMap (PolyBase n) (PolyFrac n)) := by
  classical
  have hmem : ∀ j : ℕ, ∃ a : PolyBase n, ∃ b : posPolySubmonoid n,
      p.coeff j = algebraMap (PolyBase n) (PolyFrac n) a /
        algebraMap (PolyBase n) (PolyFrac n) b.1 := fun j ↦ hp j
  choose a b hab using hmem
  let D : posPolySubmonoid n := ∏ j ∈ p.support, b j
  refine ⟨D, ∑ j ∈ p.support,
    Polynomial.monomial j (a j * ∏ i ∈ p.support.erase j, (b i).1), ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  change algebraMap (PolyBase n) (PolyFrac n) D.1 * p.coeff k =
    algebraMap (PolyBase n) (PolyFrac n) ((Polynomial.lcoeff _ k) _)
  rw [map_sum]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same,
        map_mul]
      have hD : D.1 = (b k).1 * ∏ i ∈ p.support.erase k, (b i).1 := by
        have h1 : D.1 = ∏ i ∈ p.support, (b i).1 := prod_coe_posPoly p.support b
        rw [h1, ← Finset.mul_prod_erase p.support (fun i ↦ (b i).1) hk]
      have hb_ne : algebraMap (PolyBase n) (PolyFrac n) (b k).1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (b k).2.1)
      rw [hD, map_mul, hab k, map_prod]
      set B := algebraMap (PolyBase n) (PolyFrac n) (b k).1
      set P := ∏ x ∈ p.support.erase k, algebraMap (PolyBase n) (PolyFrac n) (b x).1
      set A := algebraMap (PolyBase n) (PolyFrac n) (a k)
      calc (B * P) * (A / B) = P * (B * (A / B)) := by ring
        _ = P * A := by rw [mul_div_cancel₀ _ hb_ne]
        _ = A * P := mul_comm P A
    · intro j _ hjk
      simp only [Polynomial.lcoeff_apply]
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro h
      exact absurd h hjk
    · intro hnot; exact absurd hk hnot
  · have hp0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hp0, mul_zero]
    symm
    rw [← map_zero (algebraMap (PolyBase n) (PolyFrac n))]
    congr 1
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp only [Polynomial.lcoeff_apply]
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    intro h
    exact absurd h hjk

lemma eval₂_embedFrac_map (k : ℕ) (f : Polynomial (PolyBase k)) :
    (f.map (algebraMap (PolyBase k) (PolyFrac k))).eval₂ (embedFrac k)
        (algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1)) (MvPolynomial.X 0)) =
      algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1))
        ((MvPolynomial.finSuccEquiv ℚ k).symm f) := by
  rw [Polynomial.eval₂_map, finSuccEquiv_symm_eq_eval₂]
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, h₁, h₂]
  | monomial j c =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, map_pow,
      RingHom.comp_apply, embedFrac_algebraMap]
    rfl

lemma eval₂_embedFrac_injective (n : ℕ) :
    Function.Injective (Polynomial.eval₂ (embedFrac n)
      (algebraMap (PolyBase (n + 1)) (PolyFrac (n + 1)) (MvPolynomial.X 0))) := by
  classical
  intro p q hpq
  rw [← sub_eq_zero] at hpq ⊢
  rw [← Polynomial.eval₂_sub] at hpq
  set r := p - q
  have hrep : ∀ j : ℕ, ∃ a b : PolyBase n, b ∈ nonZeroDivisors (PolyBase n) ∧
      r.coeff j = algebraMap (PolyBase n) (PolyFrac n) a /
        algebraMap (PolyBase n) (PolyFrac n) b := fun j ↦ by
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective (PolyBase n) (r.coeff j)
    exact ⟨a, b, hb, heq.symm⟩
  choose a b hb_nz hab using hrep
  let D : PolyBase n := ∏ j ∈ r.support, b j
  have hD_nz : D ∈ nonZeroDivisors (PolyBase n) := prod_mem fun j _ ↦ hb_nz j
  let f : Polynomial (PolyBase n) :=
    ∑ j ∈ r.support, Polynomial.monomial j (a j * ∏ i ∈ r.support.erase j, b i)
  have hDr : Polynomial.C (algebraMap (PolyBase n) (PolyFrac n) D) * r =
      f.map (algebraMap (PolyBase n) (PolyFrac n)) := by
    ext m
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    change algebraMap (PolyBase n) (PolyFrac n) D * r.coeff m =
      algebraMap (PolyBase n) (PolyFrac n) ((Polynomial.lcoeff _ m) f)
    simp only [f, map_sum, Polynomial.lcoeff_apply]
    by_cases hm : m ∈ r.support
    · rw [Finset.sum_eq_single m]
      · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_mul]
        have hD : D = b m * ∏ i ∈ r.support.erase m, b i :=
          (Finset.mul_prod_erase r.support b hm).symm
        have hbm_ne : algebraMap (PolyBase n) (PolyFrac n) (b m) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hb_nz m)
        rw [hD, map_mul, hab m, map_prod]
        set B := algebraMap (PolyBase n) (PolyFrac n) (b m)
        set P := ∏ x ∈ r.support.erase m, algebraMap (PolyBase n) (PolyFrac n) (b x)
        set A := algebraMap (PolyBase n) (PolyFrac n) (a m)
        calc (B * P) * (A / B) = P * (B * (A / B)) := by ring
          _ = P * A := by rw [mul_div_cancel₀ _ hbm_ne]
          _ = A * P := mul_comm P A
      · intro j _ hjm
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with heq
        · exact absurd heq hjm
        · exact map_zero _
      · intro hnot; exact absurd hm hnot
    · have hm0 : r.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      rw [hm0, mul_zero]
      symm
      rw [← map_sum (algebraMap (PolyBase n) (PolyFrac n)),
        ← map_zero (algebraMap (PolyBase n) (PolyFrac n))]
      congr 1
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≠ m := fun h ↦ hm (h ▸ hj)
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with heq
      · exact absurd heq hjm
      · rfl
  have heval := congrArg (Polynomial.eval₂ (embedFrac n)
    (algebraMap (PolyBase (n + 1)) (PolyFrac (n + 1)) (MvPolynomial.X 0))) hDr
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hpq, mul_zero, eval₂_embedFrac_map] at heval
  have hf0 : (MvPolynomial.finSuccEquiv ℚ n).symm f = 0 :=
    IsFractionRing.injective (PolyBase (n + 1)) (PolyFrac (n + 1))
      (heval.symm.trans (map_zero _).symm)
  have hf : f = 0 := by simpa using congrArg (MvPolynomial.finSuccEquiv ℚ n) hf0
  rw [hf, Polynomial.map_zero, mul_eq_zero] at hDr
  rcases hDr with hD0 | hr0
  · exact absurd (Polynomial.C_eq_zero.mp hD0)
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD_nz)
  · exact hr0

theorem ambientToFrac_injective (n : ℕ) : Function.Injective (ambientToFrac n) := by
  intro p q hpq
  cases n with
  | zero =>
    apply ambientIntEquiv.injective
    change ((ambientIntEquiv p : ℤ) : PolyFrac 0) = ((ambientIntEquiv q : ℤ) : PolyFrac 0) at hpq
    have hq : algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C (ambientIntEquiv p : ℚ)) =
        algebraMap (PolyBase 0) (PolyFrac 0) (MvPolynomial.C (ambientIntEquiv q : ℚ)) := by
      simp only [← MvPolynomial.algebraMap_eq, map_intCast]
      exact hpq
    have hc : MvPolynomial.C (ambientIntEquiv p : ℚ) =
        MvPolynomial.C (ambientIntEquiv q : ℚ) :=
      IsFractionRing.injective (PolyBase 0) (PolyFrac 0) hq
    exact Int.cast_injective (α := ℚ) (MvPolynomial.C_injective _ _ hc)
  | succ k =>
    rw [← sub_eq_zero] at hpq ⊢
    rw [← map_sub] at hpq
    set r := p - q
    rcases exists_commonDenom_poly (toPoly r) (isPosDenom_coeff_toPoly r) with ⟨D, f, hDf⟩
    have hmul : embedFrac k (algebraMap (PolyBase k) (PolyFrac k) D.1) * ambientToFrac (k + 1) r =
        algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1))
          ((MvPolynomial.finSuccEquiv ℚ k).symm f) := by
      have heval := congrArg (Polynomial.eval₂ (embedFrac k)
        (algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1)) (MvPolynomial.X 0))) hDf
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C] at heval
      change embedFrac k (algebraMap (PolyBase k) (PolyFrac k) D.1) *
          ambientToFrac (k + 1) r = _ at heval
      rw [heval]
      exact eval₂_embedFrac_map k f
    rw [hpq, mul_zero] at hmul
    have h0 : algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1))
        ((MvPolynomial.finSuccEquiv ℚ k).symm f) =
        algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1)) 0 := by
      rw [map_zero]
      exact hmul.symm
    have hf0 : (MvPolynomial.finSuccEquiv ℚ k).symm f = 0 :=
      IsFractionRing.injective (PolyBase (k + 1)) (PolyFrac (k + 1)) h0
    have hf : f = 0 := by simpa using congrArg (MvPolynomial.finSuccEquiv ℚ k) hf0
    rw [hf, Polynomial.map_zero, mul_eq_zero] at hDf
    rcases hDf with hD0 | hr0
    · exfalso
      have hD' : algebraMap (PolyBase k) (PolyFrac k) D.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero D.2.1)
      exact hD' (Polynomial.C_eq_zero.mp hD0)
    · exact toPoly_injective (hr0.trans (map_zero toPoly).symm)

private lemma isNonnegCoeff_X_zero (n : ℕ) : IsNonnegCoeff (MvPolynomial.X (0 : Fin (n + 1)) :
    PolyBase (n + 1)) := by
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs <;> norm_num

lemma isNonnegCoeff_pow {n : ℕ} {f : PolyBase n} (hf : IsNonnegCoeff f) (k : ℕ) :
    IsNonnegCoeff (f ^ k) := by
  induction k with
  | zero => simpa using isNonnegCoeff_one n
  | succ k ih => rw [pow_succ]; exact isNonnegCoeff_mul ih hf

lemma isNonnegCoeff_zero (n : ℕ) : IsNonnegCoeff (0 : PolyBase n) := by
  intro m; simp

private lemma rename_succ_nonneg {n : ℕ} (f : PolyBase n) (hf : IsNonnegCoeff f) :
    IsNonnegCoeff (MvPolynomial.rename Fin.succ f) := by
  intro m
  classical
  by_cases hm0 : m 0 = 0
  · have hsupp : (m.support : Set (Fin (n + 1))) ⊆ Set.range Fin.succ := by
      intro i hi
      revert hi
      refine Fin.cases ?_ (fun j _ ↦ ⟨j, rfl⟩) i
      intro hmem
      exfalso
      exact Finsupp.mem_support_iff.mp hmem hm0
    let m' : Fin n →₀ ℕ := m.comapDomain Fin.succ (Fin.succ_injective n).injOn
    have hmap : m'.mapDomain Fin.succ = m :=
      Finsupp.mapDomain_comapDomain Fin.succ (Fin.succ_injective n) m hsupp
    rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective n)]
    exact hf m'
  · have hzero : (MvPolynomial.rename Fin.succ f).coeff m = 0 := by
      refine MvPolynomial.coeff_rename_eq_zero Fin.succ f m fun u hu ↦ ?_
      have h0 := congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g 0) hu
      have hnot : (0 : Fin (n + 1)) ∉ Set.range Fin.succ := by
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j hj
      rw [Finsupp.mapDomain_of_notMem_range u _ hnot] at h0
      exact absurd h0.symm hm0
    rw [hzero]

theorem IsPosPoly.isPosFrac_ambientToFrac {n : ℕ} {x : PolyAmbient n} (hx : IsPosPoly x) :
    IsPosFrac (ambientToFrac n x) := by
  cases n with
  | zero =>
    rw [isPosPoly_zero_iff] at hx
    lift ambientIntEquiv x to ℕ using le_of_lt hx with m hm
    have hm_pos : 0 < m := by omega
    change IsPosFrac ((ambientIntEquiv x : PolyFrac 0))
    rw [← hm, Int.cast_natCast]
    simpa using isPosFrac_natCast 0 ⟨m, hm_pos⟩
  | succ k =>
    classical
    rw [isPosPoly_succ_iff] at hx
    have hcoeff : ∀ j : ℕ, ∃ a b : PolyBase k, b ∈ posPolySubmonoid k ∧
        IsNonnegCoeff a ∧
        (toPoly x).coeff j = algebraMap (PolyBase k) (PolyFrac k) a /
          algebraMap (PolyBase k) (PolyFrac k) b := by
      intro j
      rcases hx.2 j with hj0 | hjp
      · exact ⟨0, 1, (posPolySubmonoid k).one_mem, isNonnegCoeff_zero k, by simp [hj0]⟩
      · rcases hjp with ⟨a, b, hab⟩
        exact ⟨a.1, b.1, b.2, a.2.2, hab⟩
    choose a b hb_mem ha_nn hab using hcoeff
    let s := (toPoly x).support
    let D : posPolySubmonoid k := ∏ j ∈ s, ⟨b j, hb_mem j⟩
    let f : Polynomial (PolyBase k) :=
      ∑ j ∈ s, Polynomial.monomial j (a j * ∏ i ∈ s.erase j, b i)
    have hDf : Polynomial.C (algebraMap (PolyBase k) (PolyFrac k) D.1) * toPoly x =
        f.map (algebraMap (PolyBase k) (PolyFrac k)) := by
      ext m
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      change algebraMap (PolyBase k) (PolyFrac k) D.1 * (toPoly x).coeff m =
        algebraMap (PolyBase k) (PolyFrac k) ((Polynomial.lcoeff _ m) f)
      simp only [f, map_sum, Polynomial.lcoeff_apply]
      by_cases hm : m ∈ s
      · rw [Finset.sum_eq_single m]
        · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_mul]
          have hD : D.1 = b m * ∏ i ∈ s.erase m, b i := by
            have h1 : (D.1 : PolyBase k) = ∏ j ∈ s, b j :=
              prod_coe_posPoly s (fun j ↦ (⟨b j, hb_mem j⟩ : posPolySubmonoid k))
            rw [h1, ← Finset.mul_prod_erase s b hm]
          have hb_ne : algebraMap (PolyBase k) (PolyFrac k) (b m) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
              (mem_nonZeroDivisors_of_ne_zero (hb_mem m).1)
          rw [hD, map_mul, hab m, map_prod]
          set B := algebraMap (PolyBase k) (PolyFrac k) (b m)
          set P := ∏ x ∈ s.erase m, algebraMap (PolyBase k) (PolyFrac k) (b x)
          set A := algebraMap (PolyBase k) (PolyFrac k) (a m)
          calc (B * P) * (A / B) = P * (B * (A / B)) := by ring
            _ = P * A := by rw [mul_div_cancel₀ _ hb_ne]
            _ = A * P := mul_comm P A
        · intro j _ hjm
          rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs with heq
          · exact absurd heq hjm
          · exact map_zero _
        · intro hnot; exact absurd hm hnot
      · have hm0 : (toPoly x).coeff m = 0 := Polynomial.notMem_support_iff.mp hm
        rw [hm0, mul_zero]
        symm
        rw [← map_sum (algebraMap (PolyBase k) (PolyFrac k)),
          ← map_zero (algebraMap (PolyBase k) (PolyFrac k))]
        congr 1
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : j ≠ m := fun h ↦ hm (h ▸ hj)
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with heq
        · exact absurd heq hjm
        · rfl
    have hne_f : f ≠ 0 := by
      intro hf0
      rw [hf0, Polynomial.map_zero, mul_eq_zero] at hDf
      rcases hDf with hD0 | hx0
      · have hD_ne : algebraMap (PolyBase k) (PolyFrac k) D.1 ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero D.2.1)
        exact hD_ne (Polynomial.C_eq_zero.mp hD0)
      · exact hx.1 (toPoly_injective (hx0.trans (map_zero toPoly).symm))
    have hnn_f : ∀ j : ℕ, IsNonnegCoeff (f.coeff j) := by
      intro j
      change IsNonnegCoeff ((Polynomial.lcoeff _ j) f)
      simp only [f, map_sum, Polynomial.lcoeff_apply]
      have hterm : ∀ i : ℕ, IsNonnegCoeff ((Polynomial.monomial i
          (a i * ∏ r ∈ s.erase i, b r)).coeff j) := by
        intro i
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs
        · refine isNonnegCoeff_mul (ha_nn i) ?_
          clear ‹i = j›
          induction (s.erase i) using Finset.induction_on with
          | empty => simpa using isNonnegCoeff_one k
          | @insert r t hrt ih =>
            rw [Finset.prod_insert hrt]
            exact isNonnegCoeff_mul (hb_mem r).2 ih
        · exact isNonnegCoeff_zero k
      have hsub : ∀ t : Finset ℕ, IsNonnegCoeff
          (∑ i ∈ t, (Polynomial.monomial i (a i * ∏ r ∈ s.erase i, b r)).coeff j) := by
        intro t
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact isNonnegCoeff_zero k
        | @insert r t hrt ih =>
          rw [Finset.sum_insert hrt]
          exact isNonnegCoeff_add (hterm r) ih
      exact hsub s
    have hnum_ne : (MvPolynomial.finSuccEquiv ℚ k).symm f ≠ 0 := by
      intro h0
      exact hne_f (by simpa using congrArg (MvPolynomial.finSuccEquiv ℚ k) h0)
    have hnum_nn : IsNonnegCoeff ((MvPolynomial.finSuccEquiv ℚ k).symm f) := by
      rw [finSuccEquiv_symm_eq_eval₂, ← Polynomial.sum_monomial_eq f]
      have hsum : ∀ t : Finset ℕ, IsNonnegCoeff ((∑ j ∈ t,
          Polynomial.monomial j (f.coeff j)).eval₂
            (MvPolynomial.rename Fin.succ : PolyBase k →ₐ[ℚ] PolyBase (k + 1)).toRingHom
            (MvPolynomial.X 0)) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Polynomial.eval₂_zero]
          exact isNonnegCoeff_zero (k + 1)
        | @insert j t hjt ih =>
          rw [Finset.sum_insert hjt, Polynomial.eval₂_add, Polynomial.eval₂_monomial]
          exact isNonnegCoeff_add
            (isNonnegCoeff_mul (rename_succ_nonneg _ (hnn_f j))
              (isNonnegCoeff_pow (isNonnegCoeff_X_zero k) j))
            ih
      exact hsum f.support
    have hmul : embedFrac k (algebraMap (PolyBase k) (PolyFrac k) D.1) *
          ambientToFrac (k + 1) x =
        algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1))
          ((MvPolynomial.finSuccEquiv ℚ k).symm f) := by
      have heval := congrArg (Polynomial.eval₂ (embedFrac k)
        (algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1)) (MvPolynomial.X 0))) hDf
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C] at heval
      change embedFrac k (algebraMap (PolyBase k) (PolyFrac k) D.1) *
          ambientToFrac (k + 1) x = _ at heval
      rw [heval]
      exact eval₂_embedFrac_map k f
    refine ⟨⟨(MvPolynomial.finSuccEquiv ℚ k).symm f, hnum_ne, hnum_nn⟩,
      ⟨MvPolynomial.rename Fin.succ D.1, rename_succ_pos D.1 D.2⟩, ?_⟩
    have hden_ne : algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1))
        (MvPolynomial.rename Fin.succ D.1) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (rename_succ_pos D.1 D.2).1)
    rw [embedFrac_algebraMap] at hmul
    change ambientToFrac (k + 1) x =
      algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1)) ((MvPolynomial.finSuccEquiv ℚ k).symm f) /
        algebraMap (PolyBase (k + 1)) (PolyFrac (k + 1)) (MvPolynomial.rename Fin.succ D.1)
    rw [mul_comm] at hmul
    exact eq_div_of_mul_eq hden_ne hmul

end

end

end Papers.arxiv_2210_14311
