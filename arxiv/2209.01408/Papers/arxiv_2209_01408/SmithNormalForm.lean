module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, V. Shchedryk, "Adequacy of
   nonsingular matrices over commutative principal ideal domains", arXiv:2209.01408,
   https://arxiv.org/abs/2209.01408. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import PaperLib.LinearAlgebra.FreeModule.Bezout
import PaperLib.RingTheory.Bezout.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# Smith Normal Form, Left GCDs, and Elementary Divisor Rings

This module formalizes, in Lean with standard axioms, the foundational matrix infrastructure for
V. Bovdi and V. Shchedryk, "Adequacy of nonsingular matrices over commutative principal ideal
domains" (arXiv:2209.01408v2):

1. **Associate representatives $R^*$ (`nonAssocSet`)**: normalized representatives in
   `[NormalizationMonoid R]`, together with divisibility, product, and GCD/LCM closure.
2. **Smith forms and elementary divisor rings (`IsSmithForm`, `IsSmithNormalForm`,
   `IsElementaryDivisorRing`, `IsSmithTransform`)**: rectangular Smith diagonalization for every
   commutative PID and elementary divisor ring (`isBezout_of_isElementaryDivisorRing`,
   `exists_smithNormalForm_of_isElementaryDivisorRing`,
   `exists_isSmithTransform_of_isElementaryDivisorRing`), `2 × 2` Smith normal form existence
   and uniqueness (`snfPair`, `snfMatrix`), and canonical transforming matrices
   $A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$.
3. **Strong right associates, left divisibility, left GCDs, and matrix Bézout property**:
   `IsStrongRightAssociate`, `IsLeftDivisor`, `IsLeftCommonDivisor`, `IsLeftGCD`, `IsLeftCoprime`,
   existence of left GCDs as right linear combinations $D = A X + B Y$ and the left/right Bézout
   property of `Matrix (Fin n) (Fin n) R` over commutative Bézout domains, uniqueness of
   nonsingular left GCDs up to strong right associates, and left divisibility by matrices of
   irreducible determinant (`lemma1`).
4. **Element and matrix spectra (`elemSpectrum`, `matrixSpectrum`, `properElemSpectrum`,
   `properMatrixSpectrum`)**: sets of normalized indecomposable divisors (with $1 \in \Sigma(a)$ in
   `elemSpectrum`, and $\Sigma(a) \setminus \{1\} \subseteq R^* \setminus \{1\}$ in
   `properElemSpectrum`), finiteness for nonzero elements and nonsingular matrices over a PID,
   and multiplicativity/GCD compatibility.

## Main declarations

* `Papers.arxiv_2209_01408.nonAssocSet`: canonical set $R^*$ of normalized associate
  representatives.
* `Papers.arxiv_2209_01408.IsSmithForm`, `Papers.arxiv_2209_01408.IsSmithNormalForm`,
  `Papers.arxiv_2209_01408.IsElementaryDivisorRing`: Smith diagonalization predicates and
  elementary divisor rings, instantiated on every commutative PID via
  `exists_smithForm_of_isPrincipalIdealRing`,
  `isElementaryDivisorRing_of_isPrincipalIdealRing`, and
  `exists_smithNormalForm_of_isPrincipalIdealRing`, and lifted from arbitrary elementary divisor
  rings via `isBezout_of_isElementaryDivisorRing` and
  `exists_smithNormalForm_of_isElementaryDivisorRing`, with `2 × 2` invertible helpers
  `gl_mul_two_eq_one` and `mkGLTwo`.
* `Papers.arxiv_2209_01408.IsSmithTransform`, `Papers.arxiv_2209_01408.snfPair`,
  `Papers.arxiv_2209_01408.snfMatrix`: canonical `2 × 2` Smith normal form data and uniqueness
  (`IsSmithTransform.eq_of_isSmithTransform`, `exists_isSmithTransform`,
  `exists_isSmithTransform_of_isElementaryDivisorRing`).
* `Papers.arxiv_2209_01408.IsStrongRightAssociate`, `Papers.arxiv_2209_01408.IsLeftDivisor`,
  `Papers.arxiv_2209_01408.IsLeftCommonDivisor`, `Papers.arxiv_2209_01408.IsLeftGCD`,
  `Papers.arxiv_2209_01408.IsLeftCoprime`: matrix divisibility and left GCD relations, together
  with `matrix_isLeftRegular_of_det_ne_zero`, `matrix_isStrongRightAssociate_of_isLeftGCD`,
  `exists_isLeftGCD_bezout_of_isBezout`, `matrix_op_isBezout`, `matrix_isBezout`, and `lemma1`.
* `Papers.arxiv_2209_01408.elemSpectrum`, `Papers.arxiv_2209_01408.matrixSpectrum`: element
  and `2 × 2` matrix spectra and their closure properties (`elemSpectrum_finite`,
  `elemSpectrum_mul`, `elemSpectrum_gcd`, `matrixSpectrum_eq_elemSpectrum_det`).

## Source correspondence

* Section 1, Equation `(1)`: `IsSmithForm`, `IsSmithNormalForm`,
  `IsElementaryDivisorRing`, `isBezout_of_isElementaryDivisorRing`,
  `isElementaryDivisorRing_of_isPrincipalIdealRing`.
* Section 1, spectra and left GCD definitions: `nonAssocSet`, `elemSpectrum`, `matrixSpectrum`,
  `IsStrongRightAssociate`, `IsLeftDivisor`, `IsLeftCommonDivisor`, `IsLeftGCD`, `IsLeftCoprime`,
  `matrix_isStrongRightAssociate_of_isLeftGCD`.
* Section 1, Equation `(2)`: `IsSmithTransform`, `snfPair`, `snfMatrix`,
  `exists_isSmithTransform`, `exists_isSmithTransform_of_isElementaryDivisorRing`,
  `IsSmithTransform.eq_of_isSmithTransform`.
* Section 2, Lemma 1: `lemma1` (using `exists_isLeftGCD_bezout_of_isBezout`,
  `matrix_op_isBezout`, `matrix_isBezout`, generalizing $n \ge 2$ to arbitrary $n : \mathbb{N}$).
-/

public section

namespace Papers.arxiv_2209_01408

/-! ### 1. Associate-representative set `R*` (`nonAssocSet`) -/

section NonAssocSet

/-- Canonical set $R^*$ of normalized representatives of associate classes in $R$. -/
def nonAssocSet (R : Type*) [CommRing R] [NormalizationMonoid R] : Set R :=
  {x : R | normalize x = x}

theorem nonAssocSet_def (R : Type*) [CommRing R] [NormalizationMonoid R] :
    nonAssocSet R = {x : R | normalize x = x} := by unfold nonAssocSet; rfl

@[simp, grind =]
theorem mem_nonAssocSet_iff {R : Type*} [CommRing R] [NormalizationMonoid R] {x : R} :
    x ∈ nonAssocSet R ↔ normalize x = x := by rw [nonAssocSet_def]; rfl

/-- The identity element $1$ belongs to `nonAssocSet R`. -/
theorem one_mem_nonAssocSet (R : Type*) [CommRing R] [NormalizationMonoid R] :
    (1 : R) ∈ nonAssocSet R := mem_nonAssocSet_iff.mpr normalize_one

/-- The zero element $0$ belongs to `nonAssocSet R`. -/
theorem zero_mem_nonAssocSet (R : Type*) [CommRing R] [NormalizationMonoid R] :
    (0 : R) ∈ nonAssocSet R := mem_nonAssocSet_iff.mpr normalize_zero

/-- For every $x \in R$, `normalize x` belongs to `nonAssocSet R`. -/
theorem normalize_mem_nonAssocSet {R : Type*} [CommRing R] [NormalizationMonoid R]
    (x : R) : normalize x ∈ nonAssocSet R := mem_nonAssocSet_iff.mpr (normalize_idem x)

/-- Associated elements in `nonAssocSet R` are equal. -/
theorem eq_of_associated_of_mem_nonAssocSet {R : Type*} [CommRing R] [NormalizationMonoid R]
    {a b : R} (h : Associated a b) (ha : a ∈ nonAssocSet R) (hb : b ∈ nonAssocSet R) : a = b :=
  h.eq_of_normalized (mem_nonAssocSet_iff.mp ha) (mem_nonAssocSet_iff.mp hb)

/-- Mutually divisible elements in `nonAssocSet R` over an integral domain are equal. -/
theorem eq_of_dvd_of_mem_nonAssocSet {R : Type*} [CommRing R] [IsDomain R] [NormalizationMonoid R]
    {a b : R} (ha : a ∈ nonAssocSet R) (hb : b ∈ nonAssocSet R) (hab : a ∣ b) (hba : b ∣ a) :
    a = b :=
  dvd_antisymm_of_normalize_eq (mem_nonAssocSet_iff.mp ha) (mem_nonAssocSet_iff.mp hb) hab hba

/-- Normalized greatest common divisors belong to `nonAssocSet R`. -/
theorem gcd_mem_nonAssocSet {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a b : R) :
    GCDMonoid.gcd a b ∈ nonAssocSet R :=
  mem_nonAssocSet_iff.mpr (NormalizedGCDMonoid.normalize_gcd a b)

/-- Normalized least common multiples belong to `nonAssocSet R`. -/
theorem lcm_mem_nonAssocSet {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a b : R) :
    GCDMonoid.lcm a b ∈ nonAssocSet R :=
  mem_nonAssocSet_iff.mpr (NormalizedGCDMonoid.normalize_lcm a b)

/-- In a strong normalization monoid, `nonAssocSet R` is closed under multiplication. -/
theorem mul_mem_nonAssocSet {R : Type*} [CommRing R] [StrongNormalizationMonoid R]
    {a b : R} (ha : a ∈ nonAssocSet R) (hb : b ∈ nonAssocSet R) : a * b ∈ nonAssocSet R := by
  rw [mem_nonAssocSet_iff] at ha hb ⊢; rw [normalize_mul, ha, hb]

/-- An integer belongs to `nonAssocSet ℤ` if and only if it is nonnegative. -/
theorem mem_nonAssocSet_int_iff {z : ℤ} : z ∈ nonAssocSet ℤ ↔ 0 ≤ z := by
  rw [mem_nonAssocSet_iff]; exact Int.nonneg_iff_normalize_eq_self z

end NonAssocSet

/-! ### 2. Smith forms, Smith normal forms, and elementary divisor rings -/

section SmithForm

/-- $d : \mathrm{Fin}(\min m\, n) \to R$ is a Smith form of $A \in R^{m \times n}$ if
$P A Q = \mathrm{diag}(d_0, \dots, d_{s-1})$ for some $P \in \mathrm{GL}_m(R)$,
$Q \in \mathrm{GL}_n(R)$ with $d_i \mid d_j$ for all $i \le j$. -/
def IsSmithForm {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (d : Fin (min m n) → R) : Prop :=
  ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R),
    (P : Matrix (Fin m) (Fin m) R) * A * (Q : Matrix (Fin n) (Fin n) R) =
      Matrix.rectDiagonal m n d ∧ ∀ i j : Fin (min m n), i ≤ j → d i ∣ d j

theorem isSmithForm_def {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (d : Fin (min m n) → R) :
    IsSmithForm A d ↔ ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R),
      (P : Matrix (Fin m) (Fin m) R) * A * (Q : Matrix (Fin n) (Fin n) R) =
        Matrix.rectDiagonal m n d ∧ ∀ i j : Fin (min m n), i ≤ j → d i ∣ d j := by
  unfold IsSmithForm; rfl

/-- $d$ is a Smith normal form of $A$ if it is a Smith form with entries in `nonAssocSet R`. -/
def IsSmithNormalForm {R : Type*} [CommRing R] [NormalizationMonoid R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (d : Fin (min m n) → R) : Prop :=
  IsSmithForm A d ∧ ∀ i : Fin (min m n), d i ∈ nonAssocSet R

theorem isSmithNormalForm_def {R : Type*} [CommRing R] [NormalizationMonoid R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (d : Fin (min m n) → R) :
    IsSmithNormalForm A d ↔ IsSmithForm A d ∧ ∀ i : Fin (min m n), d i ∈ nonAssocSet R := by
  unfold IsSmithNormalForm; rfl

/-- A commutative ring $R$ with $1 \ne 0$ is an elementary divisor ring if every finite matrix
over $R$ admits a Smith form. -/
def IsElementaryDivisorRing (R : Type*) [CommRing R] : Prop :=
  Nontrivial R ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
    ∃ d : Fin (min m n) → R, IsSmithForm A d

theorem isElementaryDivisorRing_def (R : Type*) [CommRing R] :
    IsElementaryDivisorRing R ↔ Nontrivial R ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
      ∃ d : Fin (min m n) → R, IsSmithForm A d := by
  unfold IsElementaryDivisorRing; rfl

section PIDSmithExistence

/-- Product criterion for two explicit $2 \times 2$ matrices over a commutative ring to multiply to
the identity matrix. -/
lemma gl_mul_two_eq_one {R : Type*} [CommRing R] (a b c d e f g h : R)
    (h1 : a * e + b * g = 1) (h2 : a * f + b * h = 0)
    (h3 : c * e + d * g = 0) (h4 : c * f + d * h = 1) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) * !![e, f; g, h] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]

/-- Explicit element $\begin{bmatrix} q & -p \\ x & y \end{bmatrix} \in \mathrm{GL}_2(R)$ built
from a Bézout identity $p x + q y = 1$, with inverse
$\begin{bmatrix} y & p \\ -x & q \end{bmatrix}$. -/
def mkGLTwo {R : Type*} [CommRing R] {p q x y : R} (hpq : p * x + q * y = 1) :
    GL (Fin 2) R :=
  ⟨!![q, -p; x, y], !![y, p; -x, q],
    gl_mul_two_eq_one q (-p) x y y p (-x) q
      (by linear_combination hpq) (by ring) (by ring) (by linear_combination hpq),
    gl_mul_two_eq_one y p (-x) q q (-p) x y
      (by linear_combination hpq) (by ring) (by ring) (by linear_combination hpq)⟩

@[simp] theorem mkGLTwo_val {R : Type*} [CommRing R] {p q x y : R} (hpq : p * x + q * y = 1) :
    ((mkGLTwo hpq : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![q, -p; x, y] := by
  unfold mkGLTwo; rfl

/-- Underlying $2 \times 2$ matrix of `(mkGLTwo hpq)⁻¹`. -/
theorem mkGLTwo_inv_val {R : Type*} [CommRing R] {p q x y : R} (hpq : p * x + q * y = 1) :
    (((mkGLTwo hpq)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![y, p; -x, q] := by
  unfold mkGLTwo; rfl

private lemma bezout_two_by_two_pivot {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (L R' : GL (Fin 2) R) (g c : R), g ≠ 0 ∧ c ≠ 0 ∧ g ∣ a ∧ g ∣ b ∧
      L.1 * Matrix.diagonal ![a, b] * R'.1 = Matrix.diagonal ![g, c] := by
  let I : Ideal R := Ideal.span {a, b}
  let g : R := Submodule.IsPrincipal.generator I
  have hspan : Ideal.span {g} = I := Ideal.span_singleton_generator I
  have haI : a ∈ Ideal.span {g} := hspan.symm ▸ Ideal.subset_span (Set.mem_insert a _)
  have hbI : b ∈ Ideal.span {g} :=
    hspan.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  obtain ⟨p, hpa⟩ := Ideal.mem_span_singleton.mp haI
  obtain ⟨q, hqb⟩ := Ideal.mem_span_singleton.mp hbI
  obtain ⟨s, t, hbez⟩ := Ideal.mem_span_pair.mp (Submodule.IsPrincipal.generator_mem I)
  have hg0 : g ≠ 0 := fun hg => ha (by simp [hpa, hg])
  have hp0 : p ≠ 0 := fun hp => ha (by simp [hpa, hp])
  have hq0 : q ≠ 0 := fun hq => hb (by simp [hqb, hq])
  have hsp_tq : s * p + t * q = 1 := mul_right_cancel₀ hg0 (by
    calc (s * p + t * q) * g = s * (g * p) + t * (g * q) := by ring
      _ = 1 * g := by rw [← hpa, ← hqb, hbez, one_mul])
  let L : GL (Fin 2) R := ⟨!![s, t; -q, p], !![p, -t; q, s],
    gl_mul_two_eq_one s t (-q) p p (-t) q s
      (by linear_combination hsp_tq) (by ring) (by ring) (by linear_combination hsp_tq),
    gl_mul_two_eq_one p (-t) q s s t (-q) p
      (by linear_combination hsp_tq) (by ring) (by ring) (by linear_combination hsp_tq)⟩
  let R' : GL (Fin 2) R := ⟨!![1, -(t * q); 1, 1 - t * q], !![1 - t * q, t * q; -1, 1],
    gl_mul_two_eq_one 1 (-(t * q)) 1 (1 - t * q) (1 - t * q) (t * q) (-1) 1
      (by ring) (by ring) (by ring) (by ring),
    gl_mul_two_eq_one (1 - t * q) (t * q) (-1) 1 1 (-(t * q)) 1 (1 - t * q)
      (by ring) (by ring) (by ring) (by ring)⟩
  refine ⟨L, R', g, p * q * g, hg0, mul_ne_zero (mul_ne_zero hp0 hq0) hg0,
    ⟨p, hpa⟩, ⟨q, hqb⟩, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [L, R', Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false,
      Fin.reduceEq, mul_zero, add_zero, zero_add]
  · change s * a * 1 + t * b * 1 = g
    linear_combination hbez
  · change s * a * -(t * q) + t * b * (1 - t * q) = if (0 : Fin 2) = 1 then g else 0
    split_ifs with h01
    · exact absurd h01 (by decide)
    · rw [hpa, hqb]; linear_combination -(t * q * g) * hsp_tq
  · change -q * a * 1 + p * b * 1 = if (1 : Fin 2) = 0 then p * q * g else 0
    split_ifs with h10
    · exact absurd h10 (by decide)
    · rw [hpa, hqb]; ring
  · change -q * a * -(t * q) + p * b * (1 - t * q) = p * q * g
    rw [hpa, hqb]; ring

private def blockLeftGL {R : Type*} [CommRing R] {a : ℕ} (b : ℕ) (U : GL (Fin a) R) :
    GL (Fin a ⊕ Fin b) R :=
  ⟨Matrix.fromBlocks U.1 0 0 1, Matrix.fromBlocks U⁻¹.1 0 0 1,
    by rw [Matrix.fromBlocks_multiply]; simp, by rw [Matrix.fromBlocks_multiply]; simp⟩

private def blockRightGL {R : Type*} [CommRing R] (a : ℕ) {b : ℕ} (U : GL (Fin b) R) :
    GL (Fin a ⊕ Fin b) R :=
  ⟨Matrix.fromBlocks 1 0 0 U.1, Matrix.fromBlocks 1 0 0 U⁻¹.1,
    by rw [Matrix.fromBlocks_multiply]; simp, by rw [Matrix.fromBlocks_multiply]; simp⟩

private lemma reindex_blockLeft_mul_diagonal {R : Type*} [CommRing R] {a b n : ℕ}
    (e : Fin a ⊕ Fin b ≃ Fin n) (L R' : GL (Fin a) R) (d₁ d₁' : Fin a → R) (d₂ : Fin b → R)
    (hLR : L.1 * Matrix.diagonal d₁ * R'.1 = Matrix.diagonal d₁') :
    (Equiv.reindexGL e R (blockLeftGL b L)).1 * Matrix.diagonal (Sum.elim d₁ d₂ ∘ e.symm) *
      (Equiv.reindexGL e R (blockLeftGL b R')).1 = Matrix.diagonal (Sum.elim d₁' d₂ ∘ e.symm) := by
  have hdiag (f : Fin a → R) : Matrix.diagonal (Sum.elim f d₂ ∘ e.symm) =
      (Matrix.fromBlocks (Matrix.diagonal f) 0 0 (Matrix.diagonal d₂)).submatrix e.symm e.symm := by
    rw [Matrix.fromBlocks_diagonal]; ext p q; simp [Matrix.diagonal_apply, e.symm.injective.eq_iff]
  rw [hdiag d₁, hdiag d₁']; simp only [Equiv.coe_reindexGL, blockLeftGL]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hLR]

private lemma reindex_blockRight_mul_diagonal {R : Type*} [CommRing R] {a b n : ℕ}
    (e : Fin a ⊕ Fin b ≃ Fin n) (L R' : GL (Fin b) R) (d₁ : Fin a → R) (d₂ d₂' : Fin b → R)
    (hLR : L.1 * Matrix.diagonal d₂ * R'.1 = Matrix.diagonal d₂') :
    (Equiv.reindexGL e R (blockRightGL a L)).1 * Matrix.diagonal (Sum.elim d₁ d₂ ∘ e.symm) *
      (Equiv.reindexGL e R (blockRightGL a R')).1 = Matrix.diagonal (Sum.elim d₁ d₂' ∘ e.symm) := by
  have hdiag (f : Fin b → R) : Matrix.diagonal (Sum.elim d₁ f ∘ e.symm) =
      (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal f)).submatrix e.symm e.symm := by
    rw [Matrix.fromBlocks_diagonal]; ext p q; simp [Matrix.diagonal_apply, e.symm.injective.eq_iff]
  rw [hdiag d₂, hdiag d₂']; simp only [Equiv.coe_reindexGL, blockRightGL]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hLR]

private lemma exists_gl_mul_diagonal_head_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} (a : Fin (k + 2) → R) (ha : ∀ i, a i ≠ 0) :
    ∃ (L R' : GL (Fin (k + 2)) R) (b : Fin (k + 2) → R),
      (∀ i, b i ≠ 0) ∧ (∀ i, b 0 ∣ b i) ∧ L.1 * Matrix.diagonal a * R'.1 = Matrix.diagonal b := by
  refine (wellFounded_dvdNotUnit (α := R)).induction (C := fun x =>
    ∀ (a : Fin (k + 2) → R), (∀ i, a i ≠ 0) → a 0 = x →
      ∃ (L R' : GL (Fin (k + 2)) R) (b : Fin (k + 2) → R),
        (∀ i, b i ≠ 0) ∧ (∀ i, b 0 ∣ b i) ∧
        L.1 * Matrix.diagonal a * R'.1 = Matrix.diagonal b) (a 0) ?_ a ha rfl
  intro x ih a ha hx0
  by_cases hdvd : ∀ i, a 0 ∣ a i
  · exact ⟨1, 1, a, ha, hdvd, by simp⟩
  · push Not at hdvd; obtain ⟨j, hj_ndvd⟩ := hdvd
    have hj0 : j ≠ 0 := fun h => hj_ndvd (h ▸ dvd_rfl)
    let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 1 j
    let S : GL (Fin (k + 2)) R :=
      ⟨Matrix.submatrix 1 σ id, Matrix.submatrix 1 id σ, by
        ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
        rw [Finset.sum_eq_single (σ p)
          (fun x _ hx => by
            by_cases h1 : σ p = x
            · exact absurd h1.symm hx
            · simp [h1])
          (fun h => False.elim (h (Finset.mem_univ _)))]
        simp [σ.injective.eq_iff],
      by
        ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
        rw [Finset.sum_eq_single (σ.symm p)
          (fun x _ hx => by
            by_cases h1 : p = σ x
            · exact absurd (σ.symm_apply_eq.mpr h1) hx.symm
            · simp [h1])
          (fun h => False.elim (h (Finset.mem_univ _)))]
        simp⟩
    have hS_diag : S.1 * Matrix.diagonal a * (S⁻¹).1 = Matrix.diagonal (a ∘ σ) := by
      have hSinv : (S⁻¹).1 = Matrix.submatrix 1 id σ := rfl
      rw [hSinv]; ext p q
      simp only [S, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
        Matrix.diagonal_apply, id_eq]
      rw [Finset.sum_eq_single (σ q)
        (fun x _ hx => by split_ifs <;> simp_all [Ne.symm])
        (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [ite_true, mul_one]
      rw [Finset.sum_eq_single (σ p)
        (fun y _ hy => by split_ifs <;> simp_all [Ne.symm])
        (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [ite_true, one_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : σ p ≠ σ q := fun h => hpq (σ.injective h)
        split_ifs with h1 <;> simp_all
    have h0_eq : (a ∘ σ) 0 = a 0 := by
      have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
      change a (σ 0) = a 0
      rw [Equiv.swap_apply_of_ne_of_ne h01 hj0.symm]
    have h1_eq : (a ∘ σ) 1 = a j := by simp [σ]
    obtain ⟨L₂, R₂, g, c, hg0, hc0, hga0, hgaj, hLR₂⟩ :=
      bezout_two_by_two_pivot (h0_eq ▸ ha 0) (h1_eq ▸ ha j)
    let e : Fin 2 ⊕ Fin k ≃ Fin (k + 2) :=
      finSumFinEquiv.trans (finCongr (by omega : 2 + k = k + 2))
    let aRest : Fin k → R := fun t => (a ∘ σ) (e (Sum.inr t))
    have he0' : e (Sum.inl 0) = 0 := by ext; simp [e]
    have he1' : e (Sum.inl 1) = 1 := by ext; simp [e]
    have hσ_eq : a ∘ σ = Sum.elim ![a 0, a j] aRest ∘ e.symm := by
      ext i; obtain ⟨u | u, rfl⟩ := e.surjective i
      · fin_cases u
        · change (a ∘ σ) (e (Sum.inl 0)) = _; rw [he0', h0_eq]; simp
        · change (a ∘ σ) (e (Sum.inl 1)) = _; rw [he1', h1_eq]; simp
      · simp [aRest]
    let a' : Fin (k + 2) → R := Sum.elim ![g, c] aRest ∘ e.symm
    have ha'_ne : ∀ i, a' i ≠ 0 := fun i => by
      obtain ⟨u | u, rfl⟩ := e.surjective i
      · fin_cases u <;> simpa [a'] using ‹_›
      · simpa [a', aRest] using ha (σ (e (Sum.inr u)))
    have ha'0 : a' 0 = g := by
      have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
      simp [a', ← he0]
    have hdvd_not_unit : DvdNotUnit g x := by
      refine ⟨hg0, ?_⟩
      obtain ⟨u, hu⟩ := hga0; rw [h0_eq] at hu
      refine ⟨u, fun hu_unit => hj_ndvd ?_, by rw [← hx0]; exact hu⟩
      obtain ⟨v, hv⟩ := hgaj; rw [h1_eq] at hv
      have huu : (hu_unit.unit : R) * ↑hu_unit.unit⁻¹ = (1 : R) := Units.mul_inv _
      refine ⟨↑hu_unit.unit⁻¹ * v, ?_⟩
      calc a j = g * v := hv
        _ = (g * ((hu_unit.unit : R) * ↑hu_unit.unit⁻¹)) * v := by rw [huu, mul_one]
        _ = (g * u) * (↑hu_unit.unit⁻¹ * v) := by
          change (g * (u * ↑hu_unit.unit⁻¹)) * v = _; ring
        _ = a 0 * (↑hu_unit.unit⁻¹ * v) := by rw [← hu]
    obtain ⟨L₃, R₃, b, hb_ne, hb_dvd, hLR₃⟩ := ih g hdvd_not_unit a' ha'_ne ha'0
    refine ⟨L₃ * Equiv.reindexGL e R (blockLeftGL k L₂) * S,
      S⁻¹ * Equiv.reindexGL e R (blockLeftGL k R₂) * R₃, b, hb_ne, hb_dvd, ?_⟩
    have hLR₂' : L₂.1 * Matrix.diagonal ![a 0, a j] * R₂.1 = Matrix.diagonal ![g, c] := by
      have hh : ![(a ∘ σ) 0, (a ∘ σ) 1] = ![a 0, a j] := by rw [h0_eq, h1_eq]
      rwa [hh] at hLR₂
    calc (L₃ * Equiv.reindexGL e R (blockLeftGL k L₂) * S).1 * Matrix.diagonal a *
          (S⁻¹ * Equiv.reindexGL e R (blockLeftGL k R₂) * R₃).1
        = L₃.1 * ((Equiv.reindexGL e R (blockLeftGL k L₂)).1 * (S.1 * Matrix.diagonal a * (S⁻¹).1) *
            (Equiv.reindexGL e R (blockLeftGL k R₂)).1) * R₃.1 := by
          simp only [Units.val_mul, Matrix.mul_assoc]
      _ = L₃.1 * Matrix.diagonal a' * R₃.1 := by
          rw [hS_diag, hσ_eq,
            reindex_blockLeft_mul_diagonal e L₂ R₂ ![a 0, a j] ![g, c] aRest hLR₂']
      _ = Matrix.diagonal b := hLR₃

private lemma exists_gl_mul_diagonal_mul_gl_chained {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∀ {r : ℕ} (a : Fin r → R), (∀ i, a i ≠ 0) →
      ∃ (L R' : GL (Fin r) R) (d : Fin r → R), (∀ i, d i ≠ 0) ∧
        (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧ L.1 * Matrix.diagonal a * R'.1 = Matrix.diagonal d
  | 0, a, ha => ⟨1, 1, a, ha, fun i => Fin.elim0 i, by simp⟩
  | 1, a, ha => ⟨1, 1, a, ha, fun i j _ => by
      have : i = j := Subsingleton.elim i j; subst this; exact dvd_rfl, by simp⟩
  | k + 2, a, ha => by
    obtain ⟨L₁, R₁, b, hb_ne, hb_dvd, hLR₁⟩ := exists_gl_mul_diagonal_head_dvd a ha
    obtain ⟨L₂, R₂, c, hc_ne, hc_chain, hLR₂⟩ :=
      exists_gl_mul_diagonal_mul_gl_chained (b ∘ Fin.succ) (fun i => hb_ne i.succ)
    let e : Fin 1 ⊕ Fin (k + 1) ≃ Fin (k + 2) :=
      finSumFinEquiv.trans (finCongr (by omega : 1 + (k + 1) = k + 2))
    let d : Fin (k + 2) → R := Sum.elim (fun _ => b 0) c ∘ e.symm
    have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
    have hes : ∀ i' : Fin (k + 1), e (Sum.inr i') = i'.succ := fun i' => by ext; simp [e]
    have hd_eq : d = Fin.cons (b 0) c := by
      ext i; refine Fin.cases ?_ (fun i' => ?_) i
      · change (Sum.elim (fun _ => b 0) c (e.symm 0)) = b 0
        rw [← he0, Equiv.symm_apply_apply]; rfl
      · change (Sum.elim (fun _ => b 0) c (e.symm i'.succ)) = c i'
        rw [← hes i', Equiv.symm_apply_apply]; rfl
    have hb_eq : b = Sum.elim (fun _ => b 0) (b ∘ Fin.succ) ∘ e.symm := by
      ext i; obtain ⟨u | u, rfl⟩ := e.surjective i
      · obtain rfl : u = 0 := Subsingleton.elim u 0
        change b (e (Sum.inl 0)) = Sum.elim (fun _ => b 0) (b ∘ Fin.succ) (e.symm (e (Sum.inl 0)))
        rw [Equiv.symm_apply_apply, he0]; rfl
      · change b (e (Sum.inr u)) = Sum.elim (fun _ => b 0) (b ∘ Fin.succ) (e.symm (e (Sum.inr u)))
        rw [Equiv.symm_apply_apply, hes u]; rfl
    have hb0_dvd_c : ∀ i : Fin (k + 1), b 0 ∣ c i := fun i => by
      have hentry := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) R => M i i) hLR₂
      rw [Matrix.diagonal_apply_eq] at hentry; rw [← hentry, Matrix.mul_apply]
      exact Finset.dvd_sum fun s _ => by
        rw [Matrix.mul_diagonal]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hb_dvd s.succ) _) _
    refine ⟨Equiv.reindexGL e R (blockRightGL 1 L₂) * L₁,
      R₁ * Equiv.reindexGL e R (blockRightGL 1 R₂), d,
      by rw [hd_eq]; exact Fin.cases (hb_ne 0) hc_ne, ?_, ?_⟩
    · rw [hd_eq]; intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact dvd_rfl
        | succ j' => exact hb0_dvd_c j'
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j' => exact hc_chain i' j' (Fin.succ_le_succ_iff.mp hij)
    · calc (Equiv.reindexGL e R (blockRightGL 1 L₂) * L₁).1 * Matrix.diagonal a *
            (R₁ * Equiv.reindexGL e R (blockRightGL 1 R₂)).1
          = (Equiv.reindexGL e R (blockRightGL 1 L₂)).1 * (L₁.1 * Matrix.diagonal a * R₁.1) *
              (Equiv.reindexGL e R (blockRightGL 1 R₂)).1 := by
            simp only [Units.val_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal d := by
            rw [hLR₁, hb_eq]
            exact reindex_blockRight_mul_diagonal e L₂ R₂ (fun _ => b 0) (b ∘ Fin.succ) c hLR₂

/-- Every rectangular matrix $A \in R^{m \times n}$ over a commutative PID admits a Smith form. -/
theorem exists_smithForm_of_isPrincipalIdealRing {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ∃ d : Fin (min m n) → R, IsSmithForm A d := by
  obtain ⟨r, hrm, hrn, U₀, V₀, a, ha_ne, hdiag⟩ := Matrix.exists_mul_mul_eq_rectDiagonal A
  obtain ⟨L₁, R₁, d₀, _, hd₀_chain, hLR₁⟩ := exists_gl_mul_diagonal_mul_gl_chained a ha_ne
  let d : Fin (min m n) → R := fun i => if h : (i : ℕ) < r then d₀ ⟨i, h⟩ else 0
  have hd_chain : ∀ i j : Fin (min m n), i ≤ j → d i ∣ d j := fun i j hij => by
    dsimp only [d]; split_ifs with hi hj hj
    · exact hd₀_chain ⟨i, hi⟩ ⟨j, hj⟩ (Fin.le_def.mpr hij)
    · exact dvd_zero _
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
    · exact dvd_zero _
  let em : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : r + (m - r) = m))
  let en : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))
  have rect_eq (x : Fin r → R) : Matrix.rectDiagonal m n x =
      (Matrix.fromBlocks (Matrix.diagonal x) 0 0
        (0 : Matrix (Fin (m - r)) (Fin (n - r)) R)).submatrix em.symm en.symm := by
    ext i j; obtain ⟨ui | ui, rfl⟩ := em.surjective i <;> obtain ⟨uj | uj, rfl⟩ := en.surjective j
    · by_cases huv : (ui : ℕ) = (uj : ℕ)
      · obtain rfl : ui = uj := Fin.ext huv
        simp [Matrix.rectDiagonal_apply_same, em, en, ui.isLt]
      · rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne x (by simp [Fin.ext_iff, huv]),
          Matrix.rectDiagonal_apply_ne m n x (by simp [em, en]; omega)]
    · rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Matrix.rectDiagonal_apply_ne m n x (by simp [em, en]; omega)]
    · rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Matrix.rectDiagonal_apply_ne m n x (by simp [em, en]; omega)]
    · rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      by_cases hij : (em (Sum.inr ui) : ℕ) = en (Sum.inr uj)
      · rw [Matrix.rectDiagonal_apply_of_ge m n x (by simp [em])]
      · rw [Matrix.rectDiagonal_apply_ne m n x hij]
  have hrect_d : Matrix.rectDiagonal m n d₀ = Matrix.rectDiagonal m n d := by
    ext i j; by_cases hij : (i : ℕ) = (j : ℕ)
    · by_cases hir : (i : ℕ) < r
      · rw [Matrix.rectDiagonal_apply_same m n d₀ i j hij hir,
          Matrix.rectDiagonal_apply_same m n d i j hij (lt_of_lt_of_le hir (le_min hrm hrn))]
        simp [d, hir]
      · by_cases himn : (i : ℕ) < min m n
        · rw [Matrix.rectDiagonal_apply_of_ge m n d₀ (Nat.le_of_not_lt hir),
            Matrix.rectDiagonal_apply_same m n d i j hij himn]; simp [d, hir]
        · rw [Matrix.rectDiagonal_apply_of_ge m n d₀ (Nat.le_of_not_lt hir),
            Matrix.rectDiagonal_apply_of_ge m n d (Nat.le_of_not_lt himn)]
    · rw [Matrix.rectDiagonal_apply_ne m n d₀ hij, Matrix.rectDiagonal_apply_ne m n d hij]
  let L_emb := Equiv.reindexGL em R (blockLeftGL (m - r) L₁)
  let R_emb := Equiv.reindexGL en R (blockLeftGL (n - r) R₁)
  refine ⟨d, L_emb * U₀, V₀ * R_emb, ?_, hd_chain⟩
  calc ((L_emb * U₀ : GL (Fin m) R) : Matrix _ _ R) * A * (V₀ * R_emb : GL (Fin n) R).1
      = L_emb.1 * (U₀.1 * A * V₀.1) * R_emb.1 := by simp only [Units.val_mul, Matrix.mul_assoc]
    _ = L_emb.1 * Matrix.rectDiagonal m n a * R_emb.1 := by rw [hdiag]
    _ = Matrix.rectDiagonal m n d₀ := by
        rw [rect_eq a, rect_eq d₀]; simp only [L_emb, R_emb, Equiv.coe_reindexGL, blockLeftGL]
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hLR₁]
    _ = Matrix.rectDiagonal m n d := hrect_d

/-- Every commutative elementary divisor ring is a Bézout ring. -/
theorem isBezout_of_isElementaryDivisorRing {R : Type*} [CommRing R]
    (hEDR : IsElementaryDivisorRing R) : IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  let A : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![x, y]]
  obtain ⟨d, P, Q, hPQ, _⟩ := hEDR.2 1 2 A
  let g : R := d ⟨0, by decide⟩
  have hg_mem : g ∈ Ideal.span ({x, y} : Set R) := by
    have hAQ : A * Q.1 = P⁻¹.1 * Matrix.rectDiagonal 1 2 d := by
      calc A * Q.1 = ((P⁻¹ * P : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) * (A * Q.1) := by
            rw [inv_mul_cancel]; simp
        _ = P⁻¹.1 * (P.1 * A * Q.1) := by
            rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = P⁻¹.1 * Matrix.rectDiagonal 1 2 d := by rw [hPQ]
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 2) R => M 0 0) hAQ
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    rw [Matrix.rectDiagonal_apply_same 1 2 d 0 0 rfl (by decide)] at h00
    change x * Q.1 0 0 + y * Q.1 1 0 = P⁻¹.1 0 0 * g at h00
    have hP00 : P.1 0 0 * P⁻¹.1 0 0 = 1 := by
      have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0)
        (show P.1 * P⁻¹.1 = 1 by rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; simp)
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using h1
    have hg_eq : g = (P.1 0 0 * Q.1 0 0) * x + (P.1 0 0 * Q.1 1 0) * y := by
      calc g = (P.1 0 0 * P⁻¹.1 0 0) * g := by rw [hP00, one_mul]
        _ = P.1 0 0 * (P⁻¹.1 0 0 * g) := by ring
        _ = P.1 0 0 * (x * Q.1 0 0 + y * Q.1 1 0) := by rw [← h00]
        _ = (P.1 0 0 * Q.1 0 0) * x + (P.1 0 0 * Q.1 1 0) * y := by ring
    rw [hg_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hA_eq : A = P⁻¹.1 * Matrix.rectDiagonal 1 2 d * Q⁻¹.1 := by
    calc A = ((P⁻¹ * P : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) * A *
          ((Q * Q⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
          rw [inv_mul_cancel, mul_inv_cancel]; simp
      _ = P⁻¹.1 * (P.1 * A * Q.1) * Q⁻¹.1 := by
          rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
          simp only [Matrix.mul_assoc]
      _ = P⁻¹.1 * Matrix.rectDiagonal 1 2 d * Q⁻¹.1 := by rw [hPQ]
  have h00_rect : Matrix.rectDiagonal 1 2 d 0 0 = g :=
    Matrix.rectDiagonal_apply_same 1 2 d 0 0 rfl (by decide)
  have h01_rect : Matrix.rectDiagonal 1 2 d 0 1 = 0 :=
    Matrix.rectDiagonal_apply_ne 1 2 d (by decide)
  have hgx : g ∣ x := by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 2) R => M 0 0) hA_eq
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_one] at h00
    rw [h00, h00_rect, h01_rect, mul_zero, zero_mul, add_zero]
    exact dvd_mul_of_dvd_left (dvd_mul_left g (P⁻¹.1 0 0)) _
  have hgy : g ∣ y := by
    have h01 := congrArg (fun M : Matrix (Fin 1) (Fin 2) R => M 0 1) hA_eq
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_one] at h01
    rw [h01, h00_rect, h01_rect, mul_zero, zero_mul, add_zero]
    exact dvd_mul_of_dvd_left (dvd_mul_left g (P⁻¹.1 0 0)) _
  have hspan : Ideal.span ({x, y} : Set R) = Ideal.span ({g} : Set R) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Ideal.mem_span_singleton.mpr hgx
      · exact Ideal.mem_span_singleton.mpr hgy
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hg_mem
  exact ⟨⟨g, hspan⟩⟩

/-- Every commutative principal ideal domain is an elementary divisor ring. -/
theorem isElementaryDivisorRing_of_isPrincipalIdealRing (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : IsElementaryDivisorRing R :=
  ⟨inferInstance, fun _ _ A => exists_smithForm_of_isPrincipalIdealRing A⟩

/-- Over a commutative elementary divisor ring with `NormalizationMonoid R`, every rectangular
matrix admits a Smith normal form. -/
theorem exists_smithNormalForm_of_isElementaryDivisorRing {R : Type*} [CommRing R]
    [NormalizationMonoid R] (hEDR : IsElementaryDivisorRing R) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    ∃ d : Fin (min m n) → R, IsSmithNormalForm A d := by
  obtain ⟨d, P, Q, hPQ, hchain⟩ := hEDR.2 m n A
  let u : Fin m → Rˣ := fun i => if h : (i : ℕ) < min m n then normUnit (d ⟨i, h⟩) else 1
  let U : GL (Fin m) R :=
    ⟨Matrix.diagonal (fun i => (u i : R)), Matrix.diagonal (fun i => (↑(u i)⁻¹ : R)),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp⟩
  let d' : Fin (min m n) → R := fun i => normalize (d i)
  refine ⟨d', ⟨U * P, Q, ?_, fun i j hij => by simpa [d'] using hchain i j hij⟩,
    fun i => normalize_mem_nonAssocSet _⟩
  calc ((U * P : GL (Fin m) R) : Matrix _ _ R) * A * Q.1 = U.1 * (P.1 * A * Q.1) := by
        simp [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (u i : R)) * Matrix.rectDiagonal m n d := by rw [hPQ]
    _ = Matrix.rectDiagonal m n d' := by
        ext i j; by_cases hij : (i : ℕ) = (j : ℕ)
        · by_cases himn : (i : ℕ) < min m n
          · rw [Matrix.diagonal_mul, Matrix.rectDiagonal_apply_same m n d i j hij himn,
              Matrix.rectDiagonal_apply_same m n d' i j hij himn]
            simp only [u, himn, dite_true, d', normalize_apply, mul_comm]
          · rw [Matrix.diagonal_mul, Matrix.rectDiagonal_apply_of_ge m n d (Nat.le_of_not_lt himn),
              Matrix.rectDiagonal_apply_of_ge m n d' (Nat.le_of_not_lt himn), mul_zero]
        · rw [Matrix.diagonal_mul, Matrix.rectDiagonal_apply_ne m n d hij,
            Matrix.rectDiagonal_apply_ne m n d' hij, mul_zero]

/-- Over a commutative PID with `NormalizationMonoid R`, every rectangular matrix admits a Smith
normal form. -/
theorem exists_smithNormalForm_of_isPrincipalIdealRing {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ∃ d : Fin (min m n) → R, IsSmithNormalForm A d :=
  exists_smithNormalForm_of_isElementaryDivisorRing
    (isElementaryDivisorRing_of_isPrincipalIdealRing R) A

end PIDSmithExistence

section SNFTwo

/-- Canonical `2 × 2` Smith transformation data
$A = P^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q^{-1}$ with $\alpha_1 \mid \alpha_2$ and
$\alpha_1, \alpha_2 \in R^*$. -/
def IsSmithTransform {R : Type*} [CommRing R] [NormalizationMonoid R]
    (A : Matrix (Fin 2) (Fin 2) R) (P Q : GL (Fin 2) R) (α₁ α₂ : R) : Prop :=
  A = (↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![α₁, α₂] *
      (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) ∧ α₁ ∣ α₂ ∧ α₁ ∈ nonAssocSet R ∧ α₂ ∈ nonAssocSet R

theorem isSmithTransform_def {R : Type*} [CommRing R] [NormalizationMonoid R]
    (A : Matrix (Fin 2) (Fin 2) R) (P Q : GL (Fin 2) R) (α₁ α₂ : R) :
    IsSmithTransform A P Q α₁ α₂ ↔
      A = (↑P⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![α₁, α₂] *
          (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) R) ∧
        α₁ ∣ α₂ ∧ α₁ ∈ nonAssocSet R ∧ α₂ ∈ nonAssocSet R := by
  unfold IsSmithTransform; rfl

/-- Characterization of `IsSmithTransform A P Q α₁ α₂` via
$P A Q = \mathrm{diag}(\alpha_1, \alpha_2)$. -/
theorem isSmithTransform_iff {R : Type*} [CommRing R] [NormalizationMonoid R]
    {A : Matrix (Fin 2) (Fin 2) R} {P Q : GL (Fin 2) R} {α₁ α₂ : R} :
    IsSmithTransform A P Q α₁ α₂ ↔
      (P : Matrix (Fin 2) (Fin 2) R) * A * (Q : Matrix (Fin 2) (Fin 2) R) =
        Matrix.diagonal ![α₁, α₂] ∧ α₁ ∣ α₂ ∧ α₁ ∈ nonAssocSet R ∧ α₂ ∈ nonAssocSet R := by
  rw [isSmithTransform_def, eq_comm, Matrix.GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq]

/-- If `IsSmithTransform A P Q α₁ α₂` holds, then $\alpha_1 \alpha_2$ is associated to
$\det(A)$. -/
theorem IsSmithTransform.associated_det {R : Type*} [CommRing R] [NormalizationMonoid R]
    {A : Matrix (Fin 2) (Fin 2) R} {P Q : GL (Fin 2) R} {α₁ α₂ : R}
    (h : IsSmithTransform A P Q α₁ α₂) : Associated (α₁ * α₂) A.det := by
  rw [isSmithTransform_iff] at h
  have hdet := congrArg Matrix.det h.1
  simp only [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  refine ⟨(Matrix.GeneralLinearGroup.det P)⁻¹ * (Matrix.GeneralLinearGroup.det Q)⁻¹, ?_⟩
  rw [← hdet]
  calc (P.1.det * A.det * Q.1.det) *
        (↑((Matrix.GeneralLinearGroup.det P)⁻¹ * (Matrix.GeneralLinearGroup.det Q)⁻¹) : R)
      = (P.1.det * A.det * Q.1.det) *
          ((↑(Matrix.GeneralLinearGroup.det P)⁻¹ : R) *
            (↑(Matrix.GeneralLinearGroup.det Q)⁻¹ : R)) := by rw [Units.val_mul]
    _ = (P.1.det * (↑(Matrix.GeneralLinearGroup.det P)⁻¹ : R)) *
          (Q.1.det * (↑(Matrix.GeneralLinearGroup.det Q)⁻¹ : R)) * A.det := by ring
    _ = A.det := by
        rw [show P.1.det = (Matrix.GeneralLinearGroup.det P : R) from rfl,
          show Q.1.det = (Matrix.GeneralLinearGroup.det Q : R) from rfl,
          Units.mul_inv, Units.mul_inv, one_mul, one_mul]

/-- For a nonsingular $2 \times 2$ matrix $A$, both Smith invariant factors $\alpha_1, \alpha_2$
are nonzero. -/
theorem IsSmithTransform.ne_zero_of_det_ne_zero {R : Type*} [CommRing R] [NormalizationMonoid R]
    {A : Matrix (Fin 2) (Fin 2) R} {P Q : GL (Fin 2) R} {α₁ α₂ : R}
    (h : IsSmithTransform A P Q α₁ α₂) (hdet : A.det ≠ 0) : α₁ ≠ 0 ∧ α₂ ≠ 0 := by
  have hass := h.associated_det
  have hprod : α₁ * α₂ ≠ 0 := fun h0 => hdet (by simpa [h0] using hass.eq_zero_iff)
  exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

/-- The first Smith invariant factor $\alpha_1$ divides every entry of $A$. -/
theorem IsSmithTransform.dvd_entry {R : Type*} [CommRing R] [NormalizationMonoid R]
    {A : Matrix (Fin 2) (Fin 2) R} {P Q : GL (Fin 2) R} {α₁ α₂ : R}
    (h : IsSmithTransform A P Q α₁ α₂) (i j : Fin 2) : α₁ ∣ A i j := by
  rw [isSmithTransform_def] at h; rw [h.1]
  have hd : ∀ s : Fin 2, α₁ ∣ ![α₁, α₂] s := fun s => by fin_cases s; exacts [dvd_rfl, h.2.1]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
  refine Finset.dvd_sum fun s _ => dvd_mul_of_dvd_right ?_ _
  split_ifs with hs
  · exact hd s
  · exact dvd_zero α₁

/-- Uniqueness of the `2 × 2` Smith normal form over an integral domain with normalization. -/
theorem IsSmithTransform.eq_of_isSmithTransform {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] {A : Matrix (Fin 2) (Fin 2) R} {P Q P' Q' : GL (Fin 2) R}
    {α₁ α₂ β₁ β₂ : R} (h : IsSmithTransform A P Q α₁ α₂)
    (h' : IsSmithTransform A P' Q' β₁ β₂) : α₁ = β₁ ∧ α₂ = β₂ := by
  have dvd_entry_fst : ∀ {P₁ Q₁ P₂ Q₂ : GL (Fin 2) R} {x₁ x₂ y₁ y₂ : R},
      IsSmithTransform A P₁ Q₁ x₁ x₂ → IsSmithTransform A P₂ Q₂ y₁ y₂ → x₁ ∣ y₁ := by
    intro P₁ Q₁ P₂ Q₂ x₁ x₂ y₁ y₂ h1 h2
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) (isSmithTransform_iff.mp h2).1
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    rw [← h00, Matrix.mul_apply]; refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
    rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h1.dvd_entry l k) _
  have h1 : α₁ = β₁ :=
    eq_of_dvd_of_mem_nonAssocSet (isSmithTransform_def A P Q α₁ α₂ |>.mp h).2.2.1
      (isSmithTransform_def A P' Q' β₁ β₂ |>.mp h').2.2.1 (dvd_entry_fst h h') (dvd_entry_fst h' h)
  refine ⟨h1, ?_⟩; subst h1
  by_cases hα0 : α₁ = 0
  · subst hα0; rw [zero_dvd_iff.mp (isSmithTransform_def A P Q 0 α₂ |>.mp h).2.1,
      zero_dvd_iff.mp (isSmithTransform_def A P' Q' 0 β₂ |>.mp h').2.1]
  · obtain ⟨u, hu⟩ := h.associated_det.trans h'.associated_det.symm
    have hu2 : α₂ * (u : R) = β₂ := mul_left_cancel₀ hα0 (by
      calc α₁ * (α₂ * (u : R)) = (α₁ * α₂) * (u : R) := by ring
        _ = α₁ * β₂ := hu)
    exact eq_of_associated_of_mem_nonAssocSet ⟨u, hu2⟩
      (isSmithTransform_def A P Q α₁ α₂ |>.mp h).2.2.2
      (isSmithTransform_def A P' Q' α₁ β₂ |>.mp h').2.2.2

/-- Every $2 \times 2$ matrix over a commutative elementary divisor ring with normalization admits a
Smith transformation `IsSmithTransform A P Q α₁ α₂`. -/
theorem exists_isSmithTransform_of_isElementaryDivisorRing {R : Type*} [CommRing R]
    [NormalizationMonoid R] (hEDR : IsElementaryDivisorRing R) (A : Matrix (Fin 2) (Fin 2) R) :
    ∃ (P Q : GL (Fin 2) R) (α₁ α₂ : R), IsSmithTransform A P Q α₁ α₂ := by
  obtain ⟨d, ⟨P, Q, hPQ, hchain⟩, hnorm⟩ := exists_smithNormalForm_of_isElementaryDivisorRing hEDR A
  have h01 : d ⟨0, by decide⟩ ∣ d ⟨1, by decide⟩ := hchain ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  refine ⟨P, Q, d ⟨0, by decide⟩, d ⟨1, by decide⟩,
    isSmithTransform_iff.mpr ⟨?_, h01, hnorm ⟨0, by decide⟩, hnorm ⟨1, by decide⟩⟩⟩
  rw [hPQ, Matrix.rectDiagonal_eq_diagonal]; congr 1; ext i; fin_cases i <;> rfl

/-- Every $2 \times 2$ matrix over a commutative PID with normalization admits a Smith
transformation `IsSmithTransform A P Q α₁ α₂`. -/
theorem exists_isSmithTransform {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    ∃ (P Q : GL (Fin 2) R) (α₁ α₂ : R), IsSmithTransform A P Q α₁ α₂ :=
  exists_isSmithTransform_of_isElementaryDivisorRing
    (isElementaryDivisorRing_of_isPrincipalIdealRing R) A

/-- Canonical invariant factor pair `(α₁, α₂)` of a `2 × 2` matrix over a commutative PID. -/
noncomputable def snfPair {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) : R × R :=
  ((exists_isSmithTransform A).choose_spec.choose_spec.choose,
   (exists_isSmithTransform A).choose_spec.choose_spec.choose_spec.choose)

theorem snfPair_def {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    snfPair A = ((exists_isSmithTransform A).choose_spec.choose_spec.choose,
      (exists_isSmithTransform A).choose_spec.choose_spec.choose_spec.choose) := by
  unfold snfPair; rfl

/-- Canonical Smith normal form matrix $\mathrm{diag}(\alpha_1, \alpha_2)$ of a `2 × 2` matrix
over a PID. -/
noncomputable def snfMatrix {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![(snfPair A).1, (snfPair A).2]

theorem snfMatrix_def {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    snfMatrix A = Matrix.diagonal ![(snfPair A).1, (snfPair A).2] := by
  unfold snfMatrix; rfl

/-- Any `IsSmithTransform A P Q α₁ α₂` determines `snfPair A = (α₁, α₂)`. -/
theorem IsSmithTransform.snfPair_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {A : Matrix (Fin 2) (Fin 2) R}
    {P Q : GL (Fin 2) R} {α₁ α₂ : R} (h : IsSmithTransform A P Q α₁ α₂) :
    snfPair A = (α₁, α₂) := by
  have hspec := (exists_isSmithTransform A).choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨h1, h2⟩ := hspec.eq_of_isSmithTransform h
  rw [snfPair_def]; exact Prod.ext h1 h2

/-- Any `IsSmithTransform A P Q α₁ α₂` determines `snfMatrix A = Matrix.diagonal ![α₁, α₂]`. -/
theorem IsSmithTransform.snfMatrix_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {A : Matrix (Fin 2) (Fin 2) R}
    {P Q : GL (Fin 2) R} {α₁ α₂ : R} (h : IsSmithTransform A P Q α₁ α₂) :
    snfMatrix A = Matrix.diagonal ![α₁, α₂] := by rw [snfMatrix_def, h.snfPair_eq]

/-- Every $2 \times 2$ matrix $A$ over a commutative PID with normalization admits invertible
matrices $P, Q \in \mathrm{GL}_2(R)$ realizing `snfPair A`. -/
theorem exists_isSmithTransform_snfPair {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    ∃ P Q : GL (Fin 2) R, IsSmithTransform A P Q (snfPair A).1 (snfPair A).2 :=
  ⟨(exists_isSmithTransform A).choose, (exists_isSmithTransform A).choose_spec.choose,
   (exists_isSmithTransform A).choose_spec.choose_spec.choose_spec.choose_spec⟩

/-- For a $2 \times 2$ matrix $A$, `![α₁, α₂]` is a Smith normal form of $A$ if and only if there
exist $P, Q \in \mathrm{GL}_2(R)$ satisfying `IsSmithTransform A P Q α₁ α₂`. -/
theorem isSmithNormalForm_fin_two_iff {R : Type*} [CommRing R] [NormalizationMonoid R]
    {A : Matrix (Fin 2) (Fin 2) R} {α₁ α₂ : R} :
    IsSmithNormalForm A ![α₁, α₂] ↔ ∃ P Q : GL (Fin 2) R, IsSmithTransform A P Q α₁ α₂ := by
  rw [isSmithNormalForm_def, isSmithForm_def]; constructor
  · rintro ⟨⟨P, Q, hPQ, hchain⟩, hnorm⟩
    have h01 := hchain ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hn0 : α₁ ∈ nonAssocSet R := by simpa using hnorm ⟨0, by decide⟩
    have hn1 : α₂ ∈ nonAssocSet R := by simpa using hnorm ⟨1, by decide⟩
    refine ⟨P, Q, isSmithTransform_iff.mpr ⟨?_, h01, hn0, hn1⟩⟩
    rwa [Matrix.rectDiagonal_eq_diagonal] at hPQ
  · rintro ⟨P, Q, h⟩; rw [isSmithTransform_iff] at h
    refine ⟨⟨P, Q, ?_, fun i j hij => ?_⟩, fun i => ?_⟩
    · rw [Matrix.rectDiagonal_eq_diagonal]; exact h.1
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp [h.2.2.1, h.2.2.2]

end SNFTwo

end SmithForm

/-! ### 3. Strong right associates, left divisibility, left GCDs, and matrix Bézout property -/

section LeftDivisibility

/-- $M, N$ are strong right associates if $M = N U$ for some unit $U \in K^\times$. -/
def IsStrongRightAssociate {K : Type*} [Monoid K] (M N : K) : Prop := ∃ U : Kˣ, M = N * (U : K)

theorem isStrongRightAssociate_def {K : Type*} [Monoid K] (M N : K) :
    IsStrongRightAssociate M N ↔ ∃ U : Kˣ, M = N * (U : K) := by
  unfold IsStrongRightAssociate; rfl

@[simp, grind =]
theorem isStrongRightAssociate_iff_associated {K : Type*} [Monoid K] {M N : K} :
    IsStrongRightAssociate M N ↔ Associated N M := by
  rw [isStrongRightAssociate_def]
  exact ⟨fun ⟨U, h⟩ => ⟨U, h.symm⟩, fun ⟨U, h⟩ => ⟨U, h.symm⟩⟩

/-- Strong right associateness is reflexive. -/
theorem IsStrongRightAssociate.refl {K : Type*} [Monoid K] (M : K) :
    IsStrongRightAssociate M M := ⟨1, (mul_one M).symm⟩

/-- Strong right associateness is symmetric. -/
theorem IsStrongRightAssociate.symm {K : Type*} [Monoid K] {M N : K}
    (h : IsStrongRightAssociate M N) : IsStrongRightAssociate N M :=
  isStrongRightAssociate_iff_associated.mpr (isStrongRightAssociate_iff_associated.mp h).symm

/-- Strong right associateness is transitive. -/
theorem IsStrongRightAssociate.trans {K : Type*} [Monoid K] {M N P : K}
    (h1 : IsStrongRightAssociate M N) (h2 : IsStrongRightAssociate N P) :
    IsStrongRightAssociate M P :=
  isStrongRightAssociate_iff_associated.mpr ((isStrongRightAssociate_iff_associated.mp h2).trans
    (isStrongRightAssociate_iff_associated.mp h1))

/-- $B$ is a left divisor of $A$ (equivalently $A$ is a right multiple of $B$) if $A = B C$. -/
def IsLeftDivisor {K : Type*} [Monoid K] (B A : K) : Prop := ∃ C : K, A = B * C

theorem isLeftDivisor_def {K : Type*} [Monoid K] (B A : K) :
    IsLeftDivisor B A ↔ ∃ C : K, A = B * C := by unfold IsLeftDivisor; rfl

@[simp] theorem isLeftDivisor_refl {K : Type*} [Monoid K] (A : K) : IsLeftDivisor A A :=
  ⟨1, (mul_one A).symm⟩

/-- Left divisibility in a monoid is transitive. -/
theorem IsLeftDivisor.trans {K : Type*} [Monoid K] {A B C : K}
    (hAB : IsLeftDivisor A B) (hBC : IsLeftDivisor B C) : IsLeftDivisor A C := by
  obtain ⟨X, rfl⟩ := hAB; obtain ⟨Y, rfl⟩ := hBC; exact ⟨X * Y, mul_assoc A X Y⟩

/-- Every unit in a monoid is a left divisor of every element. -/
theorem isLeftDivisor_of_isUnit {K : Type*} [Monoid K] {U : K} (hU : IsUnit U) (A : K) :
    IsLeftDivisor U A := ⟨↑hU.unit⁻¹ * A, by simp [← mul_assoc]⟩

/-- If $B$ is a left divisor of $A$ in $R^{n \times n}$, then $\det(B) \mid \det(A)$. -/
theorem IsLeftDivisor.det_dvd {R : Type*} [CommRing R] {n : ℕ}
    {B A : Matrix (Fin n) (Fin n) R} (h : IsLeftDivisor B A) : B.det ∣ A.det := by
  obtain ⟨C, rfl⟩ := h; exact ⟨C.det, Matrix.det_mul B C⟩

/-- $D$ is a left common divisor of $A$ and $B$. -/
def IsLeftCommonDivisor {K : Type*} [Monoid K] (D A B : K) : Prop :=
  IsLeftDivisor D A ∧ IsLeftDivisor D B

theorem isLeftCommonDivisor_def {K : Type*} [Monoid K] (D A B : K) :
    IsLeftCommonDivisor D A B ↔ IsLeftDivisor D A ∧ IsLeftDivisor D B := by
  unfold IsLeftCommonDivisor; rfl

/-- $D$ is a left greatest common divisor $(A, B)_l$ of $A$ and $B$. -/
def IsLeftGCD {K : Type*} [Monoid K] (A B D : K) : Prop :=
  IsLeftCommonDivisor D A B ∧ ∀ E : K, IsLeftCommonDivisor E A B → IsLeftDivisor E D

theorem isLeftGCD_def {K : Type*} [Monoid K] (A B D : K) :
    IsLeftGCD A B D ↔
      IsLeftCommonDivisor D A B ∧ ∀ E : K, IsLeftCommonDivisor E A B → IsLeftDivisor E D := by
  unfold IsLeftGCD; rfl

/-- $A$ and $B$ are left relatively prime if every left common divisor of $A$ and $B$ is a unit. -/
def IsLeftCoprime {K : Type*} [Monoid K] (A B : K) : Prop :=
  ∀ D : K, IsLeftCommonDivisor D A B → IsUnit D

theorem isLeftCoprime_def {K : Type*} [Monoid K] (A B : K) :
    IsLeftCoprime A B ↔ ∀ D : K, IsLeftCommonDivisor D A B → IsUnit D := by
  unfold IsLeftCoprime; rfl

/-- In a Dedekind-finite monoid, $A$ and $B$ are left coprime if and only if $1$ is a left
greatest common divisor of $A$ and $B$. -/
theorem isLeftCoprime_iff_isLeftGCD_one {K : Type*} [Monoid K] [IsDedekindFiniteMonoid K]
    {A B : K} : IsLeftCoprime A B ↔ IsLeftGCD A B 1 := by
  constructor
  · intro h
    refine ⟨⟨isLeftDivisor_of_isUnit isUnit_one A, isLeftDivisor_of_isUnit isUnit_one B⟩,
      fun E hE => ?_⟩
    obtain ⟨u, rfl⟩ := h E hE; exact ⟨↑u⁻¹, by simp⟩
  · rintro ⟨_, hmax⟩ D hD; obtain ⟨C, hC⟩ := hmax D hD; exact IsUnit.of_mul_eq_one C hC.symm

/-- In a Dedekind-finite monoid, if a left greatest common divisor of $A$ and $B$ is a unit, then
$A$ and $B$ are left coprime. -/
theorem IsLeftGCD.isLeftCoprime_of_isUnit {K : Type*} [Monoid K] [IsDedekindFiniteMonoid K]
    {A B D : K} (hD : IsLeftGCD A B D) (hu : IsUnit D) : IsLeftCoprime A B := by
  intro E hE; obtain ⟨C, hC⟩ := hD.2 E hE; obtain ⟨u, rfl⟩ := hu
  exact IsUnit.of_mul_eq_one (C * ↑u⁻¹) (by rw [← mul_assoc, ← hC, Units.mul_inv])

/-- Any left greatest common divisor of left coprime elements is a unit. -/
theorem IsLeftGCD.isUnit_of_isLeftCoprime {K : Type*} [Monoid K] {A B D : K}
    (hD : IsLeftGCD A B D) (hcop : IsLeftCoprime A B) : IsUnit D := hcop D hD.1

/-- In a Dedekind-finite monoid, any left-regular left greatest common divisor of $A$ and $B$ is a
strong right associate of every other left greatest common divisor of $A$ and $B$. -/
theorem isStrongRightAssociate_of_isLeftGCD {K : Type*} [Monoid K] [IsDedekindFiniteMonoid K]
    {A B D₁ D₂ : K} (hreg : IsLeftRegular D₁)
    (h1 : IsLeftGCD A B D₁) (h2 : IsLeftGCD A B D₂) : IsStrongRightAssociate D₁ D₂ := by
  obtain ⟨C₁, hC₁⟩ := h2.2 D₁ h1.1; obtain ⟨C₂, hC₂⟩ := h1.2 D₂ h2.1
  have hmul : C₁ * C₂ = 1 := hreg (by
    calc D₁ * (C₁ * C₂) = (D₁ * C₁) * C₂ := (mul_assoc _ _ _).symm
      _ = D₂ * C₂ := by rw [← hC₁]
      _ = D₁ := hC₂.symm
      _ = D₁ * 1 := (mul_one D₁).symm)
  exact ⟨Units.mkOfMulEqOne C₂ C₁ (mul_eq_one_symm hmul), hC₂⟩

/-- Over an integral domain, every $n \times n$ matrix with nonzero determinant is left regular. -/
theorem matrix_isLeftRegular_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {D : Matrix (Fin n) (Fin n) R} (hdet : D.det ≠ 0) : IsLeftRegular D := by
  intro X Y hXY
  have hadj := congrArg (fun M => D.adjugate * M) hXY
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hadj
  ext i j; exact mul_left_cancel₀ hdet (congrFun (congrFun hadj i) j)

/-- Over an integral domain, if $\det(A) \ne 0$ or $\det(B) \ne 0$, then any two left greatest
common divisors of $A, B \in R^{n \times n}$ are strong right associates. -/
theorem matrix_isStrongRightAssociate_of_isLeftGCD {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {A B D₁ D₂ : Matrix (Fin n) (Fin n) R} (hreg : A.det ≠ 0 ∨ B.det ≠ 0)
    (h1 : IsLeftGCD A B D₁) (h2 : IsLeftGCD A B D₂) : IsStrongRightAssociate D₁ D₂ := by
  have hdet1 : D₁.det ≠ 0 := by
    rcases hreg with hA | hB
    · exact fun h0 => hA (zero_dvd_iff.mp (h0 ▸ h1.1.1.det_dvd))
    · exact fun h0 => hB (zero_dvd_iff.mp (h0 ▸ h1.1.2.det_dvd))
  exact isStrongRightAssociate_of_isLeftGCD (matrix_isLeftRegular_of_det_ne_zero hdet1) h1 h2

section MatrixBezout

private lemma exists_matrix_mul_sum_col {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Matrix (Fin n) (Fin n) R)) (v : Fin n → Fin n → R)
    (hv : ∀ k : Fin n, v k ∈ Submodule.span R
      {w : Fin n → R | ∃ M ∈ S, ∃ j : Fin n, (fun i => M i j) = w}) :
    ∃ X : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R,
      Matrix.of (fun i k => v k i) = ∑ M ∈ S, M * X M := by
  classical
  let genSet : Set (Fin n → R) := {w : Fin n → R | ∃ M ∈ S, ∃ j : Fin n, (fun i => M i j) = w}
  have hspan : ∀ w : Fin n → R, w ∈ Submodule.span R genSet →
      ∃ c : Matrix (Fin n) (Fin n) R → Fin n → R,
        w = ∑ M ∈ S, ∑ j : Fin n, c M j • (fun i => M i j) := by
    intro w hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨M, hM, j, rfl⟩
      refine ⟨fun M' j' => if M' = M ∧ j' = j then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single M (fun M' _ hne => Finset.sum_eq_zero fun j' _ => by
        simp [hne]) (fun hm => False.elim (hm hM)),
        Finset.sum_eq_single j (fun j' _ hne => by simp [hne])
          (fun hm => False.elim (hm (Finset.mem_univ _)))]
      simp
    | zero => exact ⟨fun _ _ => 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
      exact ⟨fun M j => cx M j + cy M j, by simp [hcx, hcy, add_smul, Finset.sum_add_distrib]⟩
    | smul r x _ ihx =>
      obtain ⟨cx, hcx⟩ := ihx
      exact ⟨fun M j => r * cx M j, by simp [hcx, Finset.smul_sum, smul_smul]⟩
  have hcol : ∀ k : Fin n, ∃ c : Matrix (Fin n) (Fin n) R → Fin n → R,
      v k = ∑ M ∈ S, ∑ j : Fin n, c M j • (fun i => M i j) := fun k => hspan (v k) (hv k)
  choose c hc using hcol; refine ⟨fun M => Matrix.of fun j k => c k M j, ?_⟩
  ext i k; simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply]
  have hvik := congrFun (hc k) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvik
  rw [hvik]; exact Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma exists_fin_matrix_right_span {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    {n : ℕ} (S : Finset (Matrix (Fin n) (Fin n) R)) :
    ∃ D : Matrix (Fin n) (Fin n) R, (∀ M ∈ S, IsLeftDivisor D M) ∧
      ∃ X : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R, D = ∑ M ∈ S, M * X M := by
  classical
  let N : Submodule R (Fin n → R) :=
    Submodule.span R {w : Fin n → R | ∃ M ∈ S, ∃ j : Fin n, (fun i => M i j) = w}
  have hN_fg : N.FG := by
    refine Submodule.fg_span ?_
    have hsub : {w : Fin n → R | ∃ M ∈ S, ∃ j : Fin n, (fun i => M i j) = w} =
        Set.image (fun p : {M // M ∈ S} × Fin n => fun i => p.1.1 i p.2) Set.univ := by
      ext w; simp [eq_comm]
    rw [hsub]; have : Finite {M // M ∈ S} := S.finite_toSet
    exact Set.Finite.image _ Set.finite_univ
  obtain ⟨r, hrn, ⟨b⟩⟩ := hN_fg.exists_fin_basis_pi_of_isBezout
  let colD : Fin n → Fin n → R := fun k => if hk : (k : ℕ) < r then (b ⟨k, hk⟩ : Fin n → R) else 0
  let D : Matrix (Fin n) (Fin n) R := Matrix.of fun i k => colD k i
  have hcol_mem : ∀ k : Fin n, colD k ∈ N := fun k => by
    dsimp only [colD]; split_ifs with hk
    · exact (b ⟨k, hk⟩).2
    · exact N.zero_mem
  obtain ⟨X, hX⟩ := exists_matrix_mul_sum_col S colD hcol_mem
  refine ⟨D, fun M hM => ?_, X, hX⟩
  have hcolM : ∀ j : Fin n, (fun i => M i j) ∈ N := fun j => Submodule.subset_span ⟨M, hM, j, rfl⟩
  let C : Matrix (Fin n) (Fin n) R := Matrix.of fun k j =>
    if hk : (k : ℕ) < r then b.repr ⟨fun i => M i j, hcolM j⟩ ⟨k, hk⟩ else 0
  refine ⟨C, ?_⟩
  ext i j; rw [Matrix.mul_apply]
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))
  have hsum : (∑ k : Fin n, D i k * C k j) =
      ∑ k : Fin r, (b.repr ⟨fun t => M t j, hcolM j⟩ k) * (b k : Fin n → R) i := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ k : Fin r, D i (e (Sum.inl k)) * C (e (Sum.inl k)) j) =
        ∑ k : Fin r, (b.repr ⟨fun t => M t j, hcolM j⟩ k) * (b k : Fin n → R) i :=
      Finset.sum_congr rfl fun k _ => by
        have hk : (e (Sum.inl k) : ℕ) < r := by simp [e, k.isLt]
        have hek : (⟨(e (Sum.inl k) : ℕ), hk⟩ : Fin r) = k := by ext; simp [e]
        simp [D, colD, C, hk, hek, mul_comm]
    have h2 : (∑ k : Fin (n - r), D i (e (Sum.inr k)) * C (e (Sum.inr k)) j) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hk : ¬ (e (Sum.inr k) : ℕ) < r := by simp [e]
        simp [C, hk]
    rw [h1, h2, add_zero]
  rw [hsum]
  have hrepr := congrArg (fun x : N => (x : Fin n → R) i) (b.sum_repr ⟨fun t => M t j, hcolM j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hrepr
  exact hrepr.symm

/-- Over a commutative Bézout domain, every pair of $n \times n$ matrices $A, B$ admits a left
GCD $D = A X + B Y$. -/
theorem exists_isLeftGCD_bezout_of_isBezout {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    ∃ D X Y : Matrix (Fin n) (Fin n) R, IsLeftGCD A B D ∧ D = A * X + B * Y := by
  classical
  by_cases hAB : A = B
  · subst hAB
    exact ⟨A, 1, 0, ⟨⟨isLeftDivisor_refl A, isLeftDivisor_refl A⟩, fun _ hE => hE.1⟩, by simp⟩
  · obtain ⟨D, hdiv, X, hX⟩ :=
      exists_fin_matrix_right_span ({A, B} : Finset (Matrix (Fin n) (Fin n) R))
    rw [Finset.sum_pair hAB] at hX
    refine ⟨D, X A, X B, ⟨⟨hdiv A (by simp), hdiv B (by simp)⟩, fun E ⟨hEA, hEB⟩ => ?_⟩, hX⟩
    obtain ⟨U, hU⟩ := hEA; obtain ⟨V, hV⟩ := hEB
    refine ⟨U * X A + V * X B, ?_⟩
    rw [hX, hU, hV, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Over a commutative Bézout domain, `(Matrix (Fin n) (Fin n) R)ᵐᵒᵖ` is a Bézout ring. -/
theorem matrix_op_isBezout {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] (n : ℕ) :
    IsBezout (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ where
  isPrincipal_of_FG I hI := by
    classical
    obtain ⟨S, hS⟩ := hI; let T : Finset (Matrix (Fin n) (Fin n) R) := S.image MulOpposite.unop
    obtain ⟨D, hdiv, X, hX⟩ := exists_fin_matrix_right_span T
    refine ⟨MulOpposite.op D, le_antisymm ?_ ?_⟩
    · rw [← hS, Ideal.span_le]
      intro m hm; obtain ⟨C, hC⟩ := hdiv m.unop (Finset.mem_image_of_mem _ hm)
      refine Submodule.mem_span_singleton.mpr ⟨MulOpposite.op C, MulOpposite.unop_injective ?_⟩
      simpa [smul_eq_mul, MulOpposite.unop_mul] using hC.symm
    · rw [Ideal.span_singleton_le_iff_mem, ← hS]
      have hD_sum : MulOpposite.op D = ∑ M ∈ T, MulOpposite.op (X M) * MulOpposite.op M := by
        apply MulOpposite.unop_injective
        let f : (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ →+ Matrix (Fin n) (Fin n) R :=
          MulOpposite.opAddEquiv.symm.toAddMonoidHom
        change D = f (∑ M ∈ T, MulOpposite.op (X M) * MulOpposite.op M)
        rw [hX, map_sum]; rfl
      rw [hD_sum]; refine Ideal.sum_mem _ fun M hM => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      obtain ⟨m, hmS, hm_eq⟩ := Finset.mem_image.mp hM; simpa [← hm_eq] using hmS

/-- Over a commutative Bézout domain, `Matrix (Fin n) (Fin n) R` is a left Bézout ring. -/
theorem matrix_isBezout {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] (n : ℕ) :
    IsBezout (Matrix (Fin n) (Fin n) R) where
  isPrincipal_of_FG I hI := by
    classical
    have : IsBezout (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ := matrix_op_isBezout n
    let e := Matrix.transposeRingEquiv (Fin n) R
    obtain ⟨S, rfl⟩ := hI
    let J : Ideal (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ := Ideal.map e.toRingHom (Ideal.span S)
    have hJ : J.FG := ⟨S.image e, by simp [J, Ideal.map_span]⟩
    obtain ⟨g, hg⟩ := IsBezout.isPrincipal_of_FG J hJ
    refine ⟨e.symm g, le_antisymm ?_ ?_⟩
    · intro x hx
      have hxJ : e x ∈ Submodule.span (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ {g} := by
        rw [← hg]; exact Ideal.mem_map_of_mem e.toRingHom hx
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxJ
      exact Submodule.mem_span_singleton.mpr
        ⟨e.symm r, e.injective (by simpa [map_mul, smul_eq_mul] using hr)⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hgJ : g ∈ J := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
      obtain ⟨y, hyI, hy⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hgJ
      have : e.symm g = y := by simp [← hy]
      rwa [this]

end MatrixBezout

/-- If $A, B \in R^{n \times n}$ over a commutative Bézout domain satisfy that $\det(B)$ is
irreducible and $A, B$ are not left coprime, then $B$ is a left divisor of $A$. -/
theorem lemma1 {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hB_irr : Irreducible B.det) (hnot : ¬ IsLeftCoprime A B) :
    IsLeftDivisor B A := by
  obtain ⟨D, _, _, hD_gcd, -⟩ := exists_isLeftGCD_bezout_of_isBezout A B
  have hD_nu : ¬ IsUnit D := fun hu => hnot (hD_gcd.isLeftCoprime_of_isUnit hu)
  obtain ⟨A₁, hA₁⟩ := hD_gcd.1.1; obtain ⟨B₁, hB₁⟩ := hD_gcd.1.2
  rcases hB_irr.isUnit_or_isUnit (by rw [hB₁, Matrix.det_mul]) with huD | huB₁
  · exact (hD_nu ((Matrix.isUnit_iff_isUnit_det D).mpr huD)).elim
  · have huB₁_mat : IsUnit B₁ := (Matrix.isUnit_iff_isUnit_det B₁).mpr huB₁
    let u := huB₁_mat.unit
    have hu_eq : (u : Matrix (Fin n) (Fin n) R) = B₁ := rfl
    refine ⟨((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) * A₁, ?_⟩
    calc A = D * A₁ := hA₁
      _ = D * (1 * A₁) := by rw [one_mul]
      _ = D * (↑(u * u⁻¹) * A₁) := by rw [mul_inv_cancel, Units.val_one]
      _ = (D * B₁) * (((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) * A₁) := by
          rw [Units.val_mul, hu_eq]; simp only [mul_assoc]
      _ = B * (((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) * A₁) := by
          rw [← hB₁]

end LeftDivisibility

/-! ### 4. Element and matrix spectra (`elemSpectrum`, `matrixSpectrum`) -/

section Spectrum

/-- The spectrum $\Sigma(a) \subseteq R^*$ of $a \in R$: normalized indecomposable divisors of $a$,
always including $1$. -/
def elemSpectrum {R : Type*} [CommRing R] [NormalizationMonoid R] (a : R) : Set R :=
  {p ∈ nonAssocSet R | p = 1 ∨ (Irreducible p ∧ p ∣ a)}

theorem elemSpectrum_def {R : Type*} [CommRing R] [NormalizationMonoid R] (a : R) :
    elemSpectrum a = {p ∈ nonAssocSet R | p = 1 ∨ (Irreducible p ∧ p ∣ a)} := by
  unfold elemSpectrum; rfl

@[simp, grind =]
theorem mem_elemSpectrum_iff {R : Type*} [CommRing R] [NormalizationMonoid R] {a p : R} :
    p ∈ elemSpectrum a ↔ p ∈ nonAssocSet R ∧ (p = 1 ∨ (Irreducible p ∧ p ∣ a)) := by
  rw [elemSpectrum_def]; rfl

/-- The identity element $1$ always belongs to `elemSpectrum a`. -/
theorem one_mem_elemSpectrum {R : Type*} [CommRing R] [NormalizationMonoid R] (a : R) :
    (1 : R) ∈ elemSpectrum a := mem_elemSpectrum_iff.mpr ⟨one_mem_nonAssocSet R, Or.inl rfl⟩

/-- A normalized irreducible element $p$ belongs to `elemSpectrum a` if and only if $p \mid a$. -/
theorem mem_elemSpectrum_of_irreducible {R : Type*} [CommRing R] [NormalizationMonoid R]
    {a p : R} (hp_norm : p ∈ nonAssocSet R) (hp_irr : Irreducible p) :
    p ∈ elemSpectrum a ↔ p ∣ a := by
  rw [mem_elemSpectrum_iff]
  exact ⟨fun ⟨_, h⟩ => h.elim (fun h1 => (hp_irr.not_isUnit (h1 ▸ isUnit_one)).elim)
      (fun h2 => h2.2),
    fun hdvd => ⟨hp_norm, Or.inr ⟨hp_irr, hdvd⟩⟩⟩

/-- Divisibility $a \mid b$ implies spectral inclusion `elemSpectrum a ⊆ elemSpectrum b`. -/
theorem elemSpectrum_subset_of_dvd {R : Type*} [CommRing R] [NormalizationMonoid R]
    {a b : R} (hab : a ∣ b) : elemSpectrum a ⊆ elemSpectrum b := by
  rintro p hp
  rw [mem_elemSpectrum_iff] at hp ⊢
  rcases hp with ⟨hp_norm, rfl | ⟨hp_irr, hp_dvd⟩⟩
  · exact ⟨one_mem_nonAssocSet R, Or.inl rfl⟩
  · exact ⟨hp_norm, Or.inr ⟨hp_irr, hp_dvd.trans hab⟩⟩

/-- Associated elements have identical spectra. -/
theorem elemSpectrum_eq_of_associated {R : Type*} [CommRing R] [NormalizationMonoid R]
    {a b : R} (h : Associated a b) : elemSpectrum a = elemSpectrum b :=
  Set.Subset.antisymm (elemSpectrum_subset_of_dvd h.dvd) (elemSpectrum_subset_of_dvd h.symm.dvd)

@[simp] theorem elemSpectrum_one {R : Type*} [CommRing R] [NormalizationMonoid R] :
    elemSpectrum (1 : R) = {1} := by
  ext p; simp only [mem_elemSpectrum_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ => h.elim id fun ⟨hirr, hdvd⟩ =>
      (hirr.not_isUnit (isUnit_of_dvd_one hdvd)).elim,
    fun h => ⟨h ▸ one_mem_nonAssocSet R, Or.inl h⟩⟩

/-- Over a commutative PID with normalization, the spectrum of every nonzero element is finite. -/
theorem elemSpectrum_finite {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] {a : R} (ha : a ≠ 0) : (elemSpectrum a).Finite := by
  classical
  let s : Finset R := insert 1 (UniqueFactorizationMonoid.normalizedFactors a).toFinset
  refine s.finite_toSet.subset fun p hp => ?_
  rw [mem_elemSpectrum_iff] at hp
  rcases hp with ⟨hp_norm, rfl | ⟨hp_irr, hp_dvd⟩⟩
  · exact Finset.mem_coe.mpr (Finset.mem_insert_self 1 _)
  · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
      ((UniqueFactorizationMonoid.mem_normalizedFactors_iff' ha).mpr
        ⟨hp_irr, mem_nonAssocSet_iff.mp hp_norm, hp_dvd⟩)))

private lemma prime_of_irreducible_of_isBezout {R : Type*} [CommRing R] [IsBezout R] {p : R}
    (hp : Irreducible p) : Prime p := by
  classical
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab => ?_⟩
  obtain ⟨k, hk⟩ := IsBezout.gcd_dvd_left p a
  rcases hp.isUnit_or_isUnit hk with hd | hk_u
  · obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum p a
    have hcop : IsCoprime p a := ⟨↑hd.unit⁻¹ * u, ↑hd.unit⁻¹ * v, by
      calc ↑hd.unit⁻¹ * u * p + ↑hd.unit⁻¹ * v * a = ↑hd.unit⁻¹ * (u * p + v * a) := by ring
        _ = ↑hd.unit⁻¹ * IsBezout.gcd p a := by rw [huv]
        _ = 1 := hd.val_inv_mul⟩
    exact Or.inr (hcop.dvd_of_dvd_mul_left hab)
  · have hpd : p ∣ IsBezout.gcd p a := ⟨↑hk_u.unit⁻¹, by
      calc IsBezout.gcd p a = IsBezout.gcd p a * (k * ↑hk_u.unit⁻¹) := by
            rw [show (k : R) * ↑hk_u.unit⁻¹ = 1 from hk_u.mul_val_inv, mul_one]
        _ = (IsBezout.gcd p a * k) * ↑hk_u.unit⁻¹ := (mul_assoc _ _ _).symm
        _ = p * ↑hk_u.unit⁻¹ := by rw [← hk]⟩
    exact Or.inl (hpd.trans (IsBezout.gcd_dvd_right p a))

/-- Over a commutative Bézout ring with normalization, the spectrum of a product equals the union
of the spectra of the factors. -/
theorem elemSpectrum_mul {R : Type*} [CommRing R] [IsBezout R]
    [NormalizationMonoid R] (a b : R) :
    elemSpectrum (a * b) = elemSpectrum a ∪ elemSpectrum b := by
  ext p; simp only [mem_elemSpectrum_iff, Set.mem_union]; constructor
  · rintro ⟨hp_norm, rfl | ⟨hp_irr, hp_dvd⟩⟩
    · exact Or.inl ⟨hp_norm, Or.inl rfl⟩
    · rcases (prime_of_irreducible_of_isBezout hp_irr).dvd_or_dvd hp_dvd with ha | hb
      · exact Or.inl ⟨hp_norm, Or.inr ⟨hp_irr, ha⟩⟩
      · exact Or.inr ⟨hp_norm, Or.inr ⟨hp_irr, hb⟩⟩
  · rintro (⟨hp_norm, rfl | ⟨hp_irr, ha⟩⟩ | ⟨hp_norm, rfl | ⟨hp_irr, hb⟩⟩)
    · exact ⟨hp_norm, Or.inl rfl⟩
    · exact ⟨hp_norm, Or.inr ⟨hp_irr, dvd_mul_of_dvd_left ha b⟩⟩
    · exact ⟨hp_norm, Or.inl rfl⟩
    · exact ⟨hp_norm, Or.inr ⟨hp_irr, dvd_mul_of_dvd_right hb a⟩⟩

/-- In a normalized GCD monoid, the spectrum of $\gcd(a, b)$ equals
`elemSpectrum a ∩ elemSpectrum b`. -/
theorem elemSpectrum_gcd {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a b : R) :
    elemSpectrum (GCDMonoid.gcd a b) = elemSpectrum a ∩ elemSpectrum b := by
  ext p; simp only [mem_elemSpectrum_iff, Set.mem_inter_iff, dvd_gcd_iff]; constructor
  · rintro ⟨hp_norm, rfl | ⟨hp_irr, ha, hb⟩⟩
    · exact ⟨⟨hp_norm, Or.inl rfl⟩, ⟨hp_norm, Or.inl rfl⟩⟩
    · exact ⟨⟨hp_norm, Or.inr ⟨hp_irr, ha⟩⟩, ⟨hp_norm, Or.inr ⟨hp_irr, hb⟩⟩⟩
  · rintro ⟨⟨hp_norm, rfl | ⟨hp_irr, ha⟩⟩, ⟨_, h2⟩⟩
    · exact ⟨hp_norm, Or.inl rfl⟩
    · rcases h2 with rfl | ⟨_, hb⟩
      · exact (hp_irr.not_isUnit isUnit_one).elim
      · exact ⟨hp_norm, Or.inr ⟨hp_irr, ha, hb⟩⟩

/-- Spectral inclusion `elemSpectrum a ⊆ elemSpectrum b` holds if and only if every irreducible
divisor of $a$ also divides $b$. -/
theorem elemSpectrum_subset_iff_irreducible_dvd {R : Type*} [CommRing R] [NormalizationMonoid R]
    {a b : R} : elemSpectrum a ⊆ elemSpectrum b ↔ ∀ p : R, Irreducible p → p ∣ a → p ∣ b := by
  constructor
  · intro h p hp hp_dvd
    have hp_mem : normalize p ∈ elemSpectrum a := mem_elemSpectrum_iff.mpr
      ⟨normalize_mem_nonAssocSet p, Or.inr ⟨irreducible_normalize_iff.mpr hp,
        normalize_dvd_iff.mpr hp_dvd⟩⟩
    rcases mem_elemSpectrum_iff.mp (h hp_mem) with ⟨_, h1 | ⟨_, hpb⟩⟩
    · exact absurd (normalize_eq_one.mp h1) hp.not_isUnit
    · exact normalize_dvd_iff.mp hpb
  · rintro h p hp
    rw [mem_elemSpectrum_iff] at hp ⊢
    rcases hp with ⟨hp_norm, rfl | ⟨hp_irr, hp_dvd⟩⟩
    · exact ⟨hp_norm, Or.inl rfl⟩
    · exact ⟨hp_norm, Or.inr ⟨hp_irr, h p hp_irr hp_dvd⟩⟩

/-- Over a commutative PID with normalization, $a \ne 0$ and $b$ are coprime if and only if
`elemSpectrum a ∩ elemSpectrum b = {1}`. -/
theorem isCoprime_iff_elemSpectrum_inter_eq_singleton_one {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {a b : R} (ha : a ≠ 0) :
    IsCoprime a b ↔ elemSpectrum a ∩ elemSpectrum b = {1} := by
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  constructor
  · intro hcop; rw [← elemSpectrum_gcd]
    have hu : IsUnit (GCDMonoid.gcd a b) := gcd_isUnit_iff_isRelPrime.mpr hcop.isRelPrime
    exact (elemSpectrum_eq_of_associated (associated_one_iff_isUnit.mpr hu)).trans elemSpectrum_one
  · intro hinter; refine IsRelPrime.isCoprime fun d hda hdb => ?_; by_contra hd_nu
    have hg_nu : ¬ IsUnit (GCDMonoid.gcd a b) :=
      fun hu => hd_nu (isUnit_of_dvd_unit (dvd_gcd hda hdb) hu)
    have hg_ne : GCDMonoid.gcd a b ≠ 0 :=
      fun h0 => ha (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left a b))
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne
    have hp_mem : normalize p ∈ elemSpectrum a ∩ elemSpectrum b := by
      rw [← elemSpectrum_gcd, mem_elemSpectrum_iff]
      exact ⟨normalize_mem_nonAssocSet p,
        Or.inr ⟨irreducible_normalize_iff.mpr hp_irr, normalize_dvd_iff.mpr hp_dvd⟩⟩
    rw [hinter, Set.mem_singleton_iff, normalize_eq_one] at hp_mem
    exact hp_irr.not_isUnit hp_mem

/-- The spectrum $\Sigma(A)$ of a `2 × 2` matrix $A$ over a PID is $\Sigma(\alpha_2)$. -/
noncomputable def matrixSpectrum {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) : Set R :=
  elemSpectrum (snfPair A).2

theorem matrixSpectrum_def {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    matrixSpectrum A = elemSpectrum (snfPair A).2 := by unfold matrixSpectrum; rfl

/-- If `IsSmithTransform A P Q α₁ α₂` holds, then `matrixSpectrum A = elemSpectrum α₂`. -/
theorem IsSmithTransform.matrixSpectrum_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {A : Matrix (Fin 2) (Fin 2) R}
    {P Q : GL (Fin 2) R} {α₁ α₂ : R} (h : IsSmithTransform A P Q α₁ α₂) :
    matrixSpectrum A = elemSpectrum α₂ := by rw [matrixSpectrum_def, h.snfPair_eq]

/-- The identity element $1$ always belongs to `matrixSpectrum A`. -/
theorem one_mem_matrixSpectrum {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    (1 : R) ∈ matrixSpectrum A := by rw [matrixSpectrum_def]; exact one_mem_elemSpectrum _

/-- For every nonsingular $2 \times 2$ matrix $A$ over a commutative PID with normalization,
`matrixSpectrum A` is finite. -/
theorem matrixSpectrum_finite {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det ≠ 0) :
    (matrixSpectrum A).Finite := by
  obtain ⟨P, Q, hPQ⟩ := exists_isSmithTransform_snfPair A
  rw [matrixSpectrum_def]
  exact elemSpectrum_finite (hPQ.ne_zero_of_det_ne_zero hdet).2

/-- For every $2 \times 2$ matrix $A$ over a commutative PID with normalization, `matrixSpectrum A`
coincides with `elemSpectrum A.det`. -/
theorem matrixSpectrum_eq_elemSpectrum_det {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    matrixSpectrum A = elemSpectrum A.det := by
  obtain ⟨P, Q, hPQ⟩ := exists_isSmithTransform_snfPair A
  rw [matrixSpectrum_def, ← elemSpectrum_eq_of_associated hPQ.associated_det, elemSpectrum_mul]
  exact Set.Subset.antisymm Set.subset_union_right
    (Set.union_subset (elemSpectrum_subset_of_dvd (isSmithTransform_iff.mp hPQ).2.1)
      Set.Subset.rfl)

/-- The proper spectrum $\Sigma(a) \subseteq R^* \setminus \{1\}$ of $a \in R$: normalized
indecomposable divisors of $a$, excluding $1$. -/
def properElemSpectrum {R : Type*} [CommRing R] [NormalizationMonoid R] (a : R) : Set R :=
  {p ∈ nonAssocSet R | Irreducible p ∧ p ∣ a}

theorem properElemSpectrum_def {R : Type*} [CommRing R] [NormalizationMonoid R] (a : R) :
    properElemSpectrum a = {p ∈ nonAssocSet R | Irreducible p ∧ p ∣ a} := by
  unfold properElemSpectrum; rfl

@[simp, grind =]
theorem mem_properElemSpectrum_iff {R : Type*} [CommRing R] [NormalizationMonoid R] {a p : R} :
    p ∈ properElemSpectrum a ↔ p ∈ nonAssocSet R ∧ Irreducible p ∧ p ∣ a := by
  rw [properElemSpectrum_def]; rfl

/-- `properElemSpectrum a` is obtained from `elemSpectrum a` by removing `1`. -/
theorem properElemSpectrum_eq_sdiff_one {R : Type*} [CommRing R] [NormalizationMonoid R] (a : R) :
    properElemSpectrum a = elemSpectrum a \ {1} := by
  ext p
  simp only [mem_properElemSpectrum_iff, Set.mem_sdiff, mem_elemSpectrum_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp_norm, hp_irr, hp_dvd⟩
    exact ⟨⟨hp_norm, Or.inr ⟨hp_irr, hp_dvd⟩⟩, fun h1 => hp_irr.not_isUnit (h1 ▸ isUnit_one)⟩
  · rintro ⟨⟨hp_norm, rfl | ⟨hp_irr, hp_dvd⟩⟩, hne1⟩
    · exact (hne1 rfl).elim
    · exact ⟨hp_norm, hp_irr, hp_dvd⟩

/-- `elemSpectrum a` is obtained from `properElemSpectrum a` by inserting `1`. -/
theorem elemSpectrum_eq_insert_properElemSpectrum {R : Type*} [CommRing R] [NormalizationMonoid R]
    (a : R) : elemSpectrum a = insert 1 (properElemSpectrum a) := by
  rw [properElemSpectrum_eq_sdiff_one, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem (one_mem_elemSpectrum a)]

/-- The identity element $1$ does not belong to `properElemSpectrum a`. -/
theorem one_notMem_properElemSpectrum {R : Type*} [CommRing R] [NormalizationMonoid R] (a : R) :
    (1 : R) ∉ properElemSpectrum a :=
  fun h => (mem_properElemSpectrum_iff.mp h).2.1.not_isUnit isUnit_one

/-- Every element of `properElemSpectrum a` lies in `nonAssocSet R \ {1}`. -/
theorem properElemSpectrum_subset_nonAssocSet_sdiff_one {R : Type*} [CommRing R]
    [NormalizationMonoid R] (a : R) : properElemSpectrum a ⊆ nonAssocSet R \ {1} :=
  fun _ hp =>
    ⟨(mem_properElemSpectrum_iff.mp hp).1, fun h1 => one_notMem_properElemSpectrum a (h1 ▸ hp)⟩

@[simp] theorem properElemSpectrum_one {R : Type*} [CommRing R] [NormalizationMonoid R] :
    properElemSpectrum (1 : R) = ∅ := by
  rw [properElemSpectrum_eq_sdiff_one, elemSpectrum_one, Set.sdiff_self]

/-- Over a commutative PID with normalization, $a \ne 0$ and $b$ are coprime if and only if
`properElemSpectrum a ∩ properElemSpectrum b = ∅`. -/
theorem isCoprime_iff_properElemSpectrum_inter_eq_empty {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {a b : R} (ha : a ≠ 0) :
    IsCoprime a b ↔ properElemSpectrum a ∩ properElemSpectrum b = ∅ := by
  rw [isCoprime_iff_elemSpectrum_inter_eq_singleton_one ha,
    properElemSpectrum_eq_sdiff_one, properElemSpectrum_eq_sdiff_one]
  constructor
  · intro h
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hxa, hx1⟩, ⟨hxb, _⟩⟩
    have hx : x ∈ elemSpectrum a ∩ elemSpectrum b := ⟨hxa, hxb⟩
    rw [h] at hx
    exact hx1 hx
  · intro h
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hx1
      have hmem : x ∈ (elemSpectrum a \ {1}) ∩ (elemSpectrum b \ {1}) :=
        ⟨⟨hx.1, hx1⟩, ⟨hx.2, hx1⟩⟩
      rw [h] at hmem
      exact hmem
    · exact Set.singleton_subset_iff.mpr ⟨one_mem_elemSpectrum a, one_mem_elemSpectrum b⟩

/-- Over a commutative PID with normalization, $a \ne 0$ and $b$ are coprime if and only if their
proper spectra are disjoint. -/
theorem isCoprime_iff_properElemSpectrum_disjoint {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {a b : R} (ha : a ≠ 0) :
    IsCoprime a b ↔ Disjoint (properElemSpectrum a) (properElemSpectrum b) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  exact isCoprime_iff_properElemSpectrum_inter_eq_empty ha

/-- The proper spectrum $\Sigma(A) \subseteq R^* \setminus \{1\}$ of a `2 × 2` matrix $A$ over a
PID is `properElemSpectrum (snfPair A).2`. -/
noncomputable def properMatrixSpectrum {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) : Set R :=
  properElemSpectrum (snfPair A).2

theorem properMatrixSpectrum_def {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    properMatrixSpectrum A = properElemSpectrum (snfPair A).2 := by
  unfold properMatrixSpectrum; rfl

/-- If `IsSmithTransform A P Q α₁ α₂` holds, then
`properMatrixSpectrum A = properElemSpectrum α₂`. -/
theorem IsSmithTransform.properMatrixSpectrum_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {A : Matrix (Fin 2) (Fin 2) R}
    {P Q : GL (Fin 2) R} {α₁ α₂ : R} (h : IsSmithTransform A P Q α₁ α₂) :
    properMatrixSpectrum A = properElemSpectrum α₂ := by
  rw [properMatrixSpectrum_def, h.snfPair_eq]

/-- `properMatrixSpectrum A` is obtained from `matrixSpectrum A` by removing `1`. -/
theorem properMatrixSpectrum_eq_sdiff_one {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    properMatrixSpectrum A = matrixSpectrum A \ {1} := by
  rw [properMatrixSpectrum_def, matrixSpectrum_def, properElemSpectrum_eq_sdiff_one]

/-- The identity element $1$ does not belong to `properMatrixSpectrum A`. -/
theorem one_notMem_properMatrixSpectrum {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    (1 : R) ∉ properMatrixSpectrum A := by
  rw [properMatrixSpectrum_def]; exact one_notMem_properElemSpectrum _

end Spectrum

end Papers.arxiv_2209_01408
