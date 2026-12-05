module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiong Zhang, "Irreducibility of
   Chebyshev-Lissajous polynomials", arXiv:2204.00083 (v1), https://arxiv.org/abs/2204.00083.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev-Lissajous Polynomials and Lissajous Curves

This module defines Chebyshev-Lissajous bivariate polynomials over `ℝ` and `ℂ`, quadratic ellipse
factors, parametric Lissajous curves in `ℝ × ℝ`, and the real zero locus of a real bivariate
polynomial, together with foundational evaluation, composition, elimination, and boundedness
identities formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_00083.chebyshevLissajous`: the real bivariate Chebyshev-Lissajous polynomial
  $T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta$ in `MvPolynomial (Fin 2) ℝ`.
* `Papers.arxiv_2204_00083.chebyshevLissajousComplex`: the corresponding bivariate polynomial in
  `MvPolynomial (Fin 2) ℂ`.
* `Papers.arxiv_2204_00083.ellipseFactor`: the quadratic factor
  $x^2 - 2\cos\theta\, x y + y^2 - \sin^2\theta$ in `MvPolynomial (Fin 2) ℝ`.
* `Papers.arxiv_2204_00083.lissajousCurve` and `Papers.arxiv_2204_00083.IsLissajousCurve`:
  parametric Lissajous curves $\{(x, y) \mid \exists t,\; x = \cos(mt + a) \land y = \cos(nt + b)\}$
  and the predicate for positive coprime frequencies.
* `Papers.arxiv_2204_00083.realZeroLocus`: the real zero set of `f : MvPolynomial (Fin 2) ℝ` in
  `ℝ × ℝ`.
* `Papers.arxiv_2204_00083.lissajousCurve_subset_realZeroLocus_chebyshevLissajous`: Merino's
  parameter-elimination inclusion into the real zero locus of
  `chebyshevLissajous n m (m * b - n * a)`.
* `Papers.arxiv_2204_00083.realZeroLocus_chebyshevLissajous_subset_Icc_prod`: boundedness of the
  non-degenerate Chebyshev-Lissajous real zero locus inside $[-1, 1] \times [-1, 1]$.

## Source correspondence

* Section 1 (Introduction, lines 60–115) of Hanxiong Zhang, *Irreducibility of Chebyshev-Lissajous
  polynomials*, `arXiv:2204.00083v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00083

/-! ### Core bivariate polynomials -/

/-- The real bivariate Chebyshev-Lissajous polynomial
$T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta$, represented in
`MvPolynomial (Fin 2) ℝ` with `X 0` for $x$ and `X 1` for $y$. -/
noncomputable def chebyshevLissajous (n m : ℕ) (δ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) ^ 2 -
    MvPolynomial.C (2 * Real.cos δ) *
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) *
      (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) +
    (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) ^ 2 -
    MvPolynomial.C (Real.sin δ ^ 2)

/-- The complex bivariate Chebyshev-Lissajous polynomial
$T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta$, represented in
`MvPolynomial (Fin 2) ℂ` with `X 0` for $x$ and `X 1` for $y$. -/
noncomputable def chebyshevLissajousComplex (n m : ℕ) (δ : ℝ) : MvPolynomial (Fin 2) ℂ :=
  (Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0) ^ 2 -
    MvPolynomial.C (2 * (Real.cos δ : ℂ)) *
      (Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0) *
      (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1) +
    (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1) ^ 2 -
    MvPolynomial.C ((Real.sin δ : ℂ) ^ 2)

/-- The quadratic ellipse factor $x^2 - 2\cos\theta\, x y + y^2 - \sin^2\theta$ in
`MvPolynomial (Fin 2) ℝ`. -/
noncomputable def ellipseFactor (θ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C (2 * Real.cos θ) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 1 ^ 2 - MvPolynomial.C (Real.sin θ ^ 2)

/-- Definitional unfolding of `chebyshevLissajous`. -/
theorem chebyshevLissajous_def (n m : ℕ) (δ : ℝ) :
    chebyshevLissajous n m δ =
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) ^ 2 -
        MvPolynomial.C (2 * Real.cos δ) *
          (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) *
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) +
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) ^ 2 -
        MvPolynomial.C (Real.sin δ ^ 2) := by
  rfl

/-- Definitional unfolding of `chebyshevLissajousComplex`. -/
theorem chebyshevLissajousComplex_def (n m : ℕ) (δ : ℝ) :
    chebyshevLissajousComplex n m δ =
      (Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0) ^ 2 -
        MvPolynomial.C (2 * (Real.cos δ : ℂ)) *
          (Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0) *
          (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1) +
        (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1) ^ 2 -
        MvPolynomial.C ((Real.sin δ : ℂ) ^ 2) := by
  rfl

/-- Definitional unfolding of `ellipseFactor`. -/
theorem ellipseFactor_def (θ : ℝ) :
    ellipseFactor θ =
      MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (2 * Real.cos θ) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 - MvPolynomial.C (Real.sin θ ^ 2) := by
  rfl

private theorem map_eval_T_X {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℤ) (i : Fin 2) :
    MvPolynomial.map f ((Polynomial.Chebyshev.T (MvPolynomial (Fin 2) R) k).eval
      (MvPolynomial.X i)) =
      (Polynomial.Chebyshev.T (MvPolynomial (Fin 2) S) k).eval (MvPolynomial.X i) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two k ih1 ih2 => simp [Polynomial.Chebyshev.T_add_two, ih1, ih2]
  | neg k ih => simp [ih]

/-- Base-changing `chebyshevLissajous n m δ` along `ℝ →+* ℂ` yields `chebyshevLissajousComplex`. -/
@[simp]
theorem map_ofReal_chebyshevLissajous (n m : ℕ) (δ : ℝ) :
    MvPolynomial.map Complex.ofRealHom (chebyshevLissajous n m δ) =
      chebyshevLissajousComplex n m δ := by
  simp [chebyshevLissajous_def, chebyshevLissajousComplex_def, map_eval_T_X]

private theorem eval_eval_T_X {R : Type*} [CommRing R] (k : ℤ) (i : Fin 2) (v : Fin 2 → R) :
    MvPolynomial.eval v ((Polynomial.Chebyshev.T (MvPolynomial (Fin 2) R) k).eval
      (MvPolynomial.X i)) =
      (Polynomial.Chebyshev.T R k).eval (v i) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two k ih1 ih2 => simp [Polynomial.Chebyshev.T_add_two, ih1, ih2]
  | neg k ih => simp [ih]

/-- Evaluation of `chebyshevLissajous` at a point `(x, y) ∈ ℝ²`. -/
@[simp]
theorem eval_chebyshevLissajous (n m : ℕ) (δ x y : ℝ) :
    MvPolynomial.eval ![x, y] (chebyshevLissajous n m δ) =
      (Polynomial.Chebyshev.T ℝ n).eval x ^ 2 -
        2 * Real.cos δ * (Polynomial.Chebyshev.T ℝ n).eval x *
          (Polynomial.Chebyshev.T ℝ m).eval y +
        (Polynomial.Chebyshev.T ℝ m).eval y ^ 2 - Real.sin δ ^ 2 := by
  simp [chebyshevLissajous_def, eval_eval_T_X]

/-- Evaluation of `chebyshevLissajousComplex` at a point `(x, y) ∈ ℂ²`. -/
@[simp]
theorem eval_chebyshevLissajousComplex (n m : ℕ) (δ : ℝ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (chebyshevLissajousComplex n m δ) =
      (Polynomial.Chebyshev.T ℂ n).eval x ^ 2 -
        2 * (Real.cos δ : ℂ) * (Polynomial.Chebyshev.T ℂ n).eval x *
          (Polynomial.Chebyshev.T ℂ m).eval y +
        (Polynomial.Chebyshev.T ℂ m).eval y ^ 2 - (Real.sin δ : ℂ) ^ 2 := by
  simp [chebyshevLissajousComplex_def, eval_eval_T_X]

/-- Evaluation of `ellipseFactor` at a point `(x, y) ∈ ℝ²`. -/
@[simp]
theorem eval_ellipseFactor (θ x y : ℝ) :
    MvPolynomial.eval ![x, y] (ellipseFactor θ) =
      x ^ 2 - 2 * Real.cos θ * x * y + y ^ 2 - Real.sin θ ^ 2 := by
  simp [ellipseFactor_def]

private theorem aeval_eval_T_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (k : ℤ) (i : Fin 2) (v : Fin 2 → A) :
    MvPolynomial.aeval v ((Polynomial.Chebyshev.T (MvPolynomial (Fin 2) R) k).eval
      (MvPolynomial.X i)) =
      (Polynomial.Chebyshev.T A k).eval (v i) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two k ih1 ih2 => simp [Polynomial.Chebyshev.T_add_two, ih1, ih2]
  | neg k ih => simp [ih]

/-- Algebra evaluation of `chebyshevLissajous` at `(u, v)` in any commutative `ℝ`-algebra `A`. -/
theorem aeval_chebyshevLissajous {A : Type*} [CommRing A] [Algebra ℝ A]
    (n m : ℕ) (δ : ℝ) (u v : A) :
    MvPolynomial.aeval ![u, v] (chebyshevLissajous n m δ) =
      (Polynomial.Chebyshev.T ℝ n).aeval u ^ 2 -
        algebraMap ℝ A (2 * Real.cos δ) *
          (Polynomial.Chebyshev.T ℝ n).aeval u *
          (Polynomial.Chebyshev.T ℝ m).aeval v +
        (Polynomial.Chebyshev.T ℝ m).aeval v ^ 2 -
        algebraMap ℝ A (Real.sin δ ^ 2) := by
  simp [chebyshevLissajous_def, aeval_eval_T_X]

/-- Algebra evaluation of `ellipseFactor` at `(u, v)` in any commutative `ℝ`-algebra `A`. -/
theorem aeval_ellipseFactor {A : Type*} [CommRing A] [Algebra ℝ A] (θ : ℝ) (u v : A) :
    MvPolynomial.aeval ![u, v] (ellipseFactor θ) =
      u ^ 2 - algebraMap ℝ A (2 * Real.cos θ) * u * v +
        v ^ 2 - algebraMap ℝ A (Real.sin θ ^ 2) := by
  simp [ellipseFactor_def]

/-- Substituting `(T_n(X 0), T_m(X 1))` into `ellipseFactor θ` produces
`chebyshevLissajous n m θ`. -/
theorem aeval_T_ellipseFactor (n m : ℕ) (θ : ℝ) :
    MvPolynomial.aeval
        ![(Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0),
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)]
        (ellipseFactor θ) =
      chebyshevLissajous n m θ := by
  rw [aeval_ellipseFactor, MvPolynomial.algebraMap_eq, chebyshevLissajous_def]

/-- Substituting `(T_{n'}(X 0), T_{m'}(X 1))` into `chebyshevLissajous d d δ` yields
`chebyshevLissajous (d * n') (d * m') δ` via the Chebyshev nesting identity. -/
theorem aeval_T_chebyshevLissajous (d n' m' : ℕ) (δ : ℝ) :
    MvPolynomial.aeval
        ![(Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0),
          (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)]
        (chebyshevLissajous d d δ) =
      chebyshevLissajous (d * n') (d * m') δ := by
  rw [aeval_chebyshevLissajous, MvPolynomial.algebraMap_eq, chebyshevLissajous_def]
  have hn :
      (Polynomial.Chebyshev.T ℝ d).aeval
          ((Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)) =
        (Polynomial.Chebyshev.T ℝ (d * n' : ℕ)).aeval
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) := by
    rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T,
      Nat.cast_mul, Polynomial.Chebyshev.T_mul, Polynomial.eval_comp]
  have hm :
      (Polynomial.Chebyshev.T ℝ d).aeval
          ((Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) =
        (Polynomial.Chebyshev.T ℝ (d * m' : ℕ)).aeval
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := by
    rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T,
      Nat.cast_mul, Polynomial.Chebyshev.T_mul, Polynomial.eval_comp]
  rw [hn, hm]

/-- For `(n, m) = (1, 1)`, `chebyshevLissajous 1 1 δ` coincides with `ellipseFactor δ`. -/
theorem chebyshevLissajous_one_one (δ : ℝ) : chebyshevLissajous 1 1 δ = ellipseFactor δ := by
  simp [chebyshevLissajous_def, ellipseFactor_def]

/-- At phase difference `π / 2`, `chebyshevLissajous n m (π / 2)` simplifies to
$T_n(x)^2 + T_m(y)^2 - 1$. -/
theorem chebyshevLissajous_pi_div_two (n m : ℕ) :
    chebyshevLissajous n m (Real.pi / 2) =
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) ^ 2 +
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) ^ 2 - 1 := by
  simp [chebyshevLissajous_def]

/-- At phase difference `π / 2`, `chebyshevLissajousComplex n m (π / 2)` simplifies to
$T_n(x)^2 + T_m(y)^2 - 1$. -/
theorem chebyshevLissajousComplex_pi_div_two (n m : ℕ) :
    chebyshevLissajousComplex n m (Real.pi / 2) =
      (Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0) ^ 2 +
        (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1) ^ 2 - 1 := by
  simp [chebyshevLissajousComplex_def]

/-- Completing the square in the first variable when evaluating `chebyshevLissajous`. -/
theorem eval_chebyshevLissajous_eq_sq_add (n m : ℕ) (δ x y : ℝ) :
    MvPolynomial.eval ![x, y] (chebyshevLissajous n m δ) =
      ((Polynomial.Chebyshev.T ℝ n).eval x -
          (Polynomial.Chebyshev.T ℝ m).eval y * Real.cos δ) ^ 2 +
        ((Polynomial.Chebyshev.T ℝ m).eval y ^ 2 - 1) * Real.sin δ ^ 2 := by
  rw [eval_chebyshevLissajous]
  linear_combination -(Polynomial.Chebyshev.T ℝ m).eval y ^ 2 * Real.cos_sq_add_sin_sq δ

/-- Completing the square in the second variable when evaluating `chebyshevLissajous`. -/
theorem eval_chebyshevLissajous_eq_sq_add' (n m : ℕ) (δ x y : ℝ) :
    MvPolynomial.eval ![x, y] (chebyshevLissajous n m δ) =
      ((Polynomial.Chebyshev.T ℝ m).eval y -
          (Polynomial.Chebyshev.T ℝ n).eval x * Real.cos δ) ^ 2 +
        ((Polynomial.Chebyshev.T ℝ n).eval x ^ 2 - 1) * Real.sin δ ^ 2 := by
  rw [eval_chebyshevLissajous]
  linear_combination -(Polynomial.Chebyshev.T ℝ n).eval x ^ 2 * Real.cos_sq_add_sin_sq δ

/-- Trigonometric factorization of $\cos^2 u - 2\cos\delta\cos u\cos v + \cos^2 v - \sin^2\delta$
as $(\cos(u + v) - \cos\delta)(\cos(u - v) - \cos\delta)$. -/
theorem cos_sq_sub_two_cos_mul_add_cos_sq_sub_sin_sq (u v δ : ℝ) :
    Real.cos u ^ 2 - 2 * Real.cos δ * Real.cos u * Real.cos v +
        Real.cos v ^ 2 - Real.sin δ ^ 2 =
      (Real.cos (u + v) - Real.cos δ) * (Real.cos (u - v) - Real.cos δ) := by
  rw [Real.cos_add, Real.cos_sub]
  linear_combination
    Real.sin v ^ 2 * Real.cos_sq_add_sin_sq u +
      (1 - Real.cos u ^ 2) * Real.cos_sq_add_sin_sq v -
      Real.cos_sq_add_sin_sq δ

/-! ### Parametric Lissajous curves and real zero loci -/

/-- The parametric Lissajous curve
$\{(x, y) \in \mathbb{R}^2 \mid \exists t \in \mathbb{R},\; x = \cos(mt + a) \land
y = \cos(nt + b)\}$. -/
def lissajousCurve (m n : ℕ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, p.1 = Real.cos (m * t + a) ∧ p.2 = Real.cos (n * t + b)}

/-- A subset of `ℝ × ℝ` is a Lissajous curve if it is parameterized as `lissajousCurve m n a b`
for coprime positive integers `m` and `n` and real phase shifts `a` and `b`. -/
def IsLissajousCurve (C : Set (ℝ × ℝ)) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ ∃ a b : ℝ, C = lissajousCurve m n a b

/-- The real zero locus $\{(x, y) \in \mathbb{R}^2 \mid f(x, y) = 0\}$ of a bivariate polynomial
`f : MvPolynomial (Fin 2) ℝ`. -/
def realZeroLocus (f : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p | MvPolynomial.eval ![p.1, p.2] f = 0}

/-- Definitional unfolding of `lissajousCurve`. -/
theorem lissajousCurve_def (m n : ℕ) (a b : ℝ) :
    lissajousCurve m n a b =
      {p | ∃ t : ℝ, p.1 = Real.cos (m * t + a) ∧ p.2 = Real.cos (n * t + b)} := by
  rfl

/-- Definitional unfolding of `IsLissajousCurve`. -/
theorem isLissajousCurve_def (C : Set (ℝ × ℝ)) :
    IsLissajousCurve C ↔
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ ∃ a b : ℝ, C = lissajousCurve m n a b := by
  rfl

/-- Definitional unfolding of `realZeroLocus`. -/
theorem realZeroLocus_def (f : MvPolynomial (Fin 2) ℝ) :
    realZeroLocus f = {p | MvPolynomial.eval ![p.1, p.2] f = 0} := by
  rfl

/-- Membership characterization for `lissajousCurve`. -/
@[simp, grind =]
theorem mem_lissajousCurve_iff {m n : ℕ} {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ lissajousCurve m n a b ↔
      ∃ t : ℝ, p.1 = Real.cos (m * t + a) ∧ p.2 = Real.cos (n * t + b) := by
  rfl

/-- Membership characterization for `realZeroLocus`. -/
@[simp, grind =]
theorem mem_realZeroLocus_iff {f : MvPolynomial (Fin 2) ℝ} {p : ℝ × ℝ} :
    p ∈ realZeroLocus f ↔ MvPolynomial.eval ![p.1, p.2] f = 0 := by
  rfl

/-- A `lissajousCurve m n a b` with positive coprime frequencies satisfies `IsLissajousCurve`. -/
theorem isLissajousCurve_lissajousCurve {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (a b : ℝ) : IsLissajousCurve (lissajousCurve m n a b) :=
  ⟨m, n, hm, hn, hcop, a, b, rfl⟩

/-- Every parametric curve `lissajousCurve m n a b` is contained in $[-1, 1] \times [-1, 1]$. -/
theorem lissajousCurve_subset_Icc_prod (m n : ℕ) (a b : ℝ) :
    lissajousCurve m n a b ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 := by
  rintro ⟨x, y⟩ ⟨t, rfl, rfl⟩
  exact ⟨Real.cos_mem_Icc _, Real.cos_mem_Icc _⟩

/-- Every Lissajous curve is contained in $[-1, 1] \times [-1, 1]$. -/
theorem IsLissajousCurve.subset_Icc_prod {C : Set (ℝ × ℝ)} (hC : IsLissajousCurve C) :
    C ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 := by
  rcases hC with ⟨m, n, -, -, -, a, b, rfl⟩
  exact lissajousCurve_subset_Icc_prod m n a b

/-- The real zero locus of a product of two bivariate polynomials is the union of their real zero
loci. -/
@[simp]
theorem realZeroLocus_mul (f g : MvPolynomial (Fin 2) ℝ) :
    realZeroLocus (f * g) = realZeroLocus f ∪ realZeroLocus g := by
  ext p
  simp [mul_eq_zero]

/-- Multiplying by a nonzero real constant leaves `realZeroLocus` unchanged. -/
theorem realZeroLocus_C_mul {c : ℝ} (hc : c ≠ 0) (f : MvPolynomial (Fin 2) ℝ) :
    realZeroLocus (MvPolynomial.C c * f) = realZeroLocus f := by
  ext p
  simp [hc]

/-- The real zero locus of a finite product of bivariate polynomials is the union of their real
zero loci. -/
@[simp]
theorem realZeroLocus_finset_prod {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℝ) :
    realZeroLocus (∏ i ∈ s, g i) = ⋃ i ∈ s, realZeroLocus (g i) := by
  ext p
  simp [Finset.prod_eq_zero_iff]

/-- When $\sin\delta \neq 0$ and $n, m > 0$, the real zero locus of `chebyshevLissajous n m δ` is
contained in $[-1, 1] \times [-1, 1]$. -/
theorem realZeroLocus_chebyshevLissajous_subset_Icc_prod {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    realZeroLocus (chebyshevLissajous n m δ) ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 := by
  rintro ⟨x, y⟩ hxy
  rw [mem_realZeroLocus_iff] at hxy
  have hsin_pos : 0 < Real.sin δ ^ 2 := sq_pos_of_ne_zero hsin
  have hx_abs : |x| ≤ 1 := by
    have h1 := (eval_chebyshevLissajous_eq_sq_add' n m δ x y).symm.trans hxy
    have hsq_nonneg :
        0 ≤ ((Polynomial.Chebyshev.T ℝ m).eval y -
              (Polynomial.Chebyshev.T ℝ n).eval x * Real.cos δ) ^ 2 :=
      sq_nonneg _
    have hmul_nonpos : ((Polynomial.Chebyshev.T ℝ n).eval x ^ 2 - 1) * Real.sin δ ^ 2 ≤ 0 := by
      linarith
    have hT_sq : (Polynomial.Chebyshev.T ℝ n).eval x ^ 2 ≤ 1 := by
      have hsub : (Polynomial.Chebyshev.T ℝ n).eval x ^ 2 - 1 ≤ 0 :=
        nonpos_of_mul_nonpos_left hmul_nonpos hsin_pos
      linarith
    have hT_abs : |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hT_sq)
    exact (Polynomial.Chebyshev.abs_eval_T_real_le_one_iff (Int.natCast_ne_zero.mpr hn.ne') x).mpr
      hT_abs
  have hy_abs : |y| ≤ 1 := by
    have h2 := (eval_chebyshevLissajous_eq_sq_add n m δ x y).symm.trans hxy
    have hsq_nonneg :
        0 ≤ ((Polynomial.Chebyshev.T ℝ n).eval x -
              (Polynomial.Chebyshev.T ℝ m).eval y * Real.cos δ) ^ 2 :=
      sq_nonneg _
    have hmul_nonpos : ((Polynomial.Chebyshev.T ℝ m).eval y ^ 2 - 1) * Real.sin δ ^ 2 ≤ 0 := by
      linarith
    have hT_sq : (Polynomial.Chebyshev.T ℝ m).eval y ^ 2 ≤ 1 := by
      have hsub : (Polynomial.Chebyshev.T ℝ m).eval y ^ 2 - 1 ≤ 0 :=
        nonpos_of_mul_nonpos_left hmul_nonpos hsin_pos
      linarith
    have hT_abs : |(Polynomial.Chebyshev.T ℝ m).eval y| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hT_sq)
    exact (Polynomial.Chebyshev.abs_eval_T_real_le_one_iff (Int.natCast_ne_zero.mpr hm.ne') y).mpr
      hT_abs
  exact ⟨Set.mem_Icc.mpr (abs_le.mp hx_abs), Set.mem_Icc.mpr (abs_le.mp hy_abs)⟩

/-! ### Explicit identities, parameter elimination, and concrete examples -/

/-- Explicit cubic formula for the third Chebyshev polynomial of the first kind:
$T_3(X) = 4X^3 - 3X$. -/
theorem T_three (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.T R 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
  have h := Polynomial.Chebyshev.T_add_two R 1
  norm_num at h
  rw [h, Polynomial.Chebyshev.T_two]
  ring

/-- Merino's parameter elimination: every point on `lissajousCurve m n a b` lies in the real zero
locus of `chebyshevLissajous n m (m * b - n * a)`. -/
theorem lissajousCurve_subset_realZeroLocus_chebyshevLissajous (m n : ℕ) (a b : ℝ) :
    lissajousCurve m n a b ⊆ realZeroLocus (chebyshevLissajous n m (m * b - n * a)) := by
  rintro ⟨x, y⟩ ⟨t, rfl, rfl⟩
  rw [mem_realZeroLocus_iff, eval_chebyshevLissajous, Polynomial.Chebyshev.T_real_cos,
    Polynomial.Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  rw [cos_sq_sub_two_cos_mul_add_cos_sq_sub_sin_sq]
  have hsub :
      (n : ℝ) * ((m : ℝ) * t + a) - (m : ℝ) * ((n : ℝ) * t + b) =
        -((m : ℝ) * b - (n : ℝ) * a) := by
    ring
  rw [hsub, Real.cos_neg, sub_self, mul_zero]

/-- In the degenerate case $\sin(mb - na) = 0$, the Chebyshev evaluations along the parameterized
Lissajous curve satisfy either $T_m(\cos(nt + b)) = T_n(\cos(mt + a))$ for all $t$ or
$T_m(\cos(nt + b)) = -T_n(\cos(mt + a))$ for all $t$. -/
theorem eval_T_eq_or_eq_neg_of_sin_sub_eq_zero (m n : ℕ) {a b : ℝ}
    (hsin : Real.sin (m * b - n * a) = 0) :
    (∀ t : ℝ,
        (Polynomial.Chebyshev.T ℝ m).eval (Real.cos (n * t + b)) =
          (Polynomial.Chebyshev.T ℝ n).eval (Real.cos (m * t + a))) ∨
      (∀ t : ℝ,
        (Polynomial.Chebyshev.T ℝ m).eval (Real.cos (n * t + b)) =
          -(Polynomial.Chebyshev.T ℝ n).eval (Real.cos (m * t + a))) := by
  have hcos_sq : Real.cos (m * b - n * a) ^ 2 = 1 := by
    linear_combination
      Real.cos_sq_add_sin_sq (m * b - n * a) - Real.sin (m * b - n * a) * hsin
  have hrel (t : ℝ) :
      (Polynomial.Chebyshev.T ℝ m).eval (Real.cos (n * t + b)) =
        (Polynomial.Chebyshev.T ℝ n).eval (Real.cos (m * t + a)) * Real.cos (m * b - n * a) := by
    rw [Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
    simp only [Int.cast_natCast]
    have harg :
        (m : ℝ) * ((n : ℝ) * t + b) =
          (n : ℝ) * ((m : ℝ) * t + a) + ((m : ℝ) * b - (n : ℝ) * a) := by
      ring
    rw [harg, Real.cos_add, hsin, mul_zero, sub_zero]
  rcases sq_eq_one_iff.mp hcos_sq with hcos | hcos
  · left
    intro t
    rw [hrel t, hcos, mul_one]
  · right
    intro t
    rw [hrel t, hcos, mul_neg_one]

/-- When $m$ is odd, the curve $(\cos(mt), \sin(nt))$ lies in the real zero locus of
`chebyshevLissajous n m (π / 2)` for every `t : ℝ`. -/
theorem odd_cos_sin_mem_realZeroLocus (n : ℕ) {m : ℕ} (hm : Odd m) (t : ℝ) :
    (Real.cos (m * t), Real.sin (n * t)) ∈
      realZeroLocus (chebyshevLissajous n m (Real.pi / 2)) := by
  rcases hm with ⟨k, rfl⟩
  rw [mem_realZeroLocus_iff, eval_chebyshevLissajous, Real.cos_pi_div_two, Real.sin_pi_div_two,
     ← Real.cos_pi_div_two_sub, Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
  push_cast
  have harg :
      (2 * (k : ℝ) + 1) * (Real.pi / 2 - (n : ℝ) * t) =
        (Real.pi / 2 - (n : ℝ) * ((2 * (k : ℝ) + 1) * t)) + (k : ℝ) * Real.pi := by
    ring
  rw [harg, Real.cos_add, Real.cos_pi_div_two_sub, ← Int.cast_natCast k, Real.sin_int_mul_pi,
    Real.cos_int_mul_pi]
  have hpow : ((-1 : ℝ) ^ (k : ℤ)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp
  linear_combination
    Real.cos_sq_add_sin_sq ((n : ℝ) * ((2 * (k : ℝ) + 1) * t)) +
      Real.sin ((n : ℝ) * ((2 * (k : ℝ) + 1) * t)) ^ 2 * hpow

/-- Concrete identity $T_1(x)^2 + T_1(y)^2 - 1 = x^2 + y^2 - 1$. -/
theorem chebyshevLissajous_one_one_pi_div_two :
    chebyshevLissajous 1 1 (Real.pi / 2) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 := by
  simp [chebyshevLissajous_pi_div_two]

/-- Concrete identity $T_2(x)^2 + T_3(y)^2 - 1 = (2x^2 - 1)^2 + (4y^3 - 3y)^2 - 1$. -/
theorem chebyshevLissajous_two_three_pi_div_two :
    chebyshevLissajous 2 3 (Real.pi / 2) =
      (2 * MvPolynomial.X 0 ^ 2 - 1) ^ 2 +
        (4 * MvPolynomial.X 1 ^ 3 - 3 * MvPolynomial.X 1) ^ 2 - 1 := by
  simp [chebyshevLissajous_pi_div_two, Polynomial.Chebyshev.T_two, T_three, map_ofNat]

end Papers.arxiv_2204_00083
