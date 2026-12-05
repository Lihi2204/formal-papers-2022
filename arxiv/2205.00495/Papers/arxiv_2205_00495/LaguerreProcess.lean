module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.HermiteConvolution
public import Papers.arxiv_2205_00495.MultivariateConvolution

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Laguerre Process: Rectangular Characteristic Polynomials and Free Convolution

This module formalizes the first half of Section 3 ("Singular Values") of
Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Rectangular characteristic polynomials and $\partial_x \partial_y$ power-series calculus**:
   bivariate characteristic polynomials `detSubXY`, `laguerreLiftPoly`, `rectCharPolyScaled`, and
   `rectCharPoly`, polynomial identities relating `rectCharPoly A` to
   $\det[x y I_m - A A^{\mathsf{T}}]$ for arbitrary $m, n \in \mathbb{N}$ and for $m \le n$, bridge
   to `transGenCharPoly`, and the formal differential operator `powerSeriesDxDyApply`
   ($P(\partial_x \partial_y)\{p\}$) with multiplicativity, right-inverse constructor
   `rectPolyToPowerSeries`, and exponential semigroup `expNegThetaSeries`.
2. **Rectangular convolution under $\mathcal{SPM}$-bi-invariance**:
   both the deterministic averaging identity `avg_spm_rectCharPoly` and the probabilistic
   convolution theorem `expect_rectCharPoly_add_of_isSPMBiInvariant` (plus $y = 1$ specialization).

## Main declarations

- `Papers.arxiv_2205_00495.detSubXY`, `Papers.arxiv_2205_00495.laguerreLiftPoly`,
  `Papers.arxiv_2205_00495.rectCharPolyScaled`, `Papers.arxiv_2205_00495.rectCharPoly`,
  `Papers.arxiv_2205_00495.X_one_pow_mul_rectCharPoly`,
  `Papers.arxiv_2205_00495.rectCharPoly_eq_X_one_pow_mul_detSubXY`,
  `Papers.arxiv_2205_00495.evalYOne`
- `Papers.arxiv_2205_00495.dxdy2`, `Papers.arxiv_2205_00495.powerSeriesDxDyApply`,
  `Papers.arxiv_2205_00495.powerSeriesDxDyApply_mul`,
  `Papers.arxiv_2205_00495.rectPolyToPowerSeries`,
  `Papers.arxiv_2205_00495.expNegThetaSeries`, `Papers.arxiv_2205_00495.expNegThetaSeries_add`
- `Papers.arxiv_2205_00495.avg_spm_rectCharPoly`,
  `Papers.arxiv_2205_00495.expect_rectCharPoly_add_of_isSPMBiInvariant`,
  `Papers.arxiv_2205_00495.expect_detSubCharPoly_add_of_isSPMBiInvariant`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
Section 3 (`\label{sec:laguerre}`, lines 817--896):
- `\label{thm:rect_conv}`, `\label{eq:rect_conv}`: `avg_spm_rectCharPoly`,
  `avg_spm_rectCharPoly_of_le`, `expect_rectCharPoly_add_of_isSPMBiInvariant`,
  `expect_detSubCharPoly_add_of_isSPMBiInvariant`.
  (Lemma 3.2, and the Laguerre root evolution ODE are
  formalized in `LaguerreEvolution.lean`.)

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Nat Polynomial

/-! ### 1. Rectangular Characteristic Polynomials and $\partial_x \partial_y$ Calculus -/

section RectCharPolyAndOperators

/-- Bivariate lift $y^d f(x y) \in \mathbb{R}[x, y]$ of a univariate polynomial
$f \in \mathbb{R}[x]$ with $y$-degree shift $d \in \mathbb{N}$. -/
noncomputable def laguerreLiftPoly (d : ℕ) (f : ℝ[X]) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 ^ d *
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1) f

/-- Definitional unfolding of `laguerreLiftPoly`. -/
theorem laguerreLiftPoly_def (d : ℕ) (f : ℝ[X]) :
    laguerreLiftPoly d f =
      MvPolynomial.X 1 ^ d *
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1) f := by rfl

/-- Evaluation of `laguerreLiftPoly d f` at `(x, y)` equals $y^d f(x y)$. -/
@[simp, grind =]
theorem eval_laguerreLiftPoly (d : ℕ) (f : ℝ[X]) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (laguerreLiftPoly d f) = y ^ d * f.eval (x * y) := by
  rw [laguerreLiftPoly_def, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_one]
  congr 1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial k a =>
    simp [Polynomial.eval₂_monomial, MvPolynomial.eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]

/-- Bivariate determinant polynomial $\det[x y I_m - M] \in \mathbb{R}[x, y]$ of an $m \times m$
real matrix $M$. -/
noncomputable def detSubXY {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : MvPolynomial (Fin 2) ℝ :=
  (Matrix.scalar (Fin m) (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) -
    M.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).det

/-- Definitional unfolding of `detSubXY`. -/
theorem detSubXY_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    detSubXY M =
      (Matrix.scalar (Fin m) (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) -
        M.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).det := by rfl

/-- `detSubXY M` equals `(detSubCharPoly M)` evaluated at $X_0 X_1$. -/
theorem detSubXY_eq_eval₂_detSubCharPoly {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    detSubXY M =
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1)
        (detSubCharPoly M) := by
  let fHom : ℝ[X] →+* MvPolynomial (Fin 2) ℝ :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1)
  change detSubXY M = fHom (detSubCharPoly M)
  rw [detSubCharPoly_def, RingHom.map_det, detSubXY_def]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  by_cases hij : i = j <;> simp [fHom, hij, Matrix.scalar_apply]

/-- Pointwise evaluation of `detSubXY M` at `(x, y)` equals $\det(x y I_m - M)$. -/
@[simp, grind =]
theorem eval_detSubXY {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (detSubXY M) =
      ((x * y) • (1 : Matrix (Fin m) (Fin m) ℝ) - M).det := by
  have h := eval_laguerreLiftPoly 0 (detSubCharPoly M) x y
  simpa [laguerreLiftPoly_def, ← detSubXY_eq_eval₂_detSubCharPoly, eval_detSubCharPoly] using h

/-- Lifting `detSubCharPoly M` by $y^d$ gives $y^d \det[x y I_m - M]$. -/
theorem laguerreLiftPoly_detSubCharPoly {m : ℕ} (d : ℕ) (M : Matrix (Fin m) (Fin m) ℝ) :
    laguerreLiftPoly d (detSubCharPoly M) = MvPolynomial.X 1 ^ d * detSubXY M := by
  rw [laguerreLiftPoly_def, detSubXY_eq_eval₂_detSubCharPoly]

/-- Scaled bivariate rectangular characteristic polynomial representing
$y^{n - m} \det[x y I_m - \theta A A^{\mathsf{T}}]$ as a true polynomial in $\mathbb{R}[x, y]$ for
arbitrary $m, n \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
noncomputable def rectCharPolyScaled {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ r ∈ Finset.range (min m n + 1),
    MvPolynomial.monomial (fin2Exp (m - r) (n - r))
      ((-θ) ^ r * minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0)

/-- Definitional unfolding of `rectCharPolyScaled`. -/
theorem rectCharPolyScaled_def {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPolyScaled θ A =
      ∑ r ∈ Finset.range (min m n + 1),
        MvPolynomial.monomial (fin2Exp (m - r) (n - r))
          ((-θ) ^ r * minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0) := by rfl

/-- Bivariate rectangular characteristic polynomial $y^{n - m} \det[x y I_m - A A^{\mathsf{T}}]$ of
$A \in \mathcal{M}_{m, n}(\mathbb{R})$, defined for all $m, n \in \mathbb{N}$ via its Cauchy--Binet
minor expansion $\sum_{r=0}^{\min(m,n)} (-1)^r e_r(A A^{\mathsf{T}}) x^{m - r} y^{n - r}$. -/
noncomputable def rectCharPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  rectCharPolyScaled 1 A

/-- Definitional unfolding of `rectCharPoly`. -/
theorem rectCharPoly_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPoly A = rectCharPolyScaled 1 A := by rfl

/-- Minor-sum expansion of `rectCharPoly A`. -/
theorem rectCharPoly_eq_sum_minorSumCoeff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPoly A =
      ∑ r ∈ Finset.range (min m n + 1),
        MvPolynomial.monomial (fin2Exp (m - r) (n - r))
          ((-1 : ℝ) ^ r * minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0) := by rfl

/-- Coefficient of `rectCharPolyScaled θ A` at `fin2Exp (m - r) (n - r)` for `r ≤ min m n`. -/
theorem coeff_rectCharPolyScaled {m n r : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hr : r ≤ min m n) :
    (rectCharPolyScaled θ A).coeff (fin2Exp (m - r) (n - r)) =
      (-θ) ^ r * minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0 := by
  classical
  rw [rectCharPolyScaled_def, MvPolynomial.coeff_sum, Finset.sum_eq_single r]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · intro r' hr' hne
    have hr'le : r' ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
    have hrm : r' ≤ m := hr'le.trans (min_le_left m n)
    have hm_le : r ≤ m := hr.trans (min_le_left m n)
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
    intro heq
    have hsub := (fin2Exp_inj.mp heq).1
    exact absurd (by omega : r' = r) hne
  · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) habs

/-- Coefficient of `rectCharPoly A` at `fin2Exp (m - r) (n - r)` for `r ≤ min m n`. -/
theorem coeff_rectCharPoly {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hr : r ≤ min m n) :
    (rectCharPoly A).coeff (fin2Exp (m - r) (n - r)) =
      (-1 : ℝ) ^ r * minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0 := by
  rw [rectCharPoly_def]; exact coeff_rectCharPolyScaled 1 A hr

/-- Every nonzero monomial of `rectCharPolyScaled θ A` has exponent `fin2Exp (m - r) (n - r)` with
`r ≤ min m n`. -/
theorem mem_support_rectCharPolyScaled {m n : ℕ} {θ : ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {e : Fin 2 →₀ ℕ} (he : e ∈ (rectCharPolyScaled θ A).support) :
    ∃ r : ℕ, r ≤ min m n ∧ e = fin2Exp (m - r) (n - r) := by
  classical
  rw [MvPolynomial.mem_support_iff, rectCharPolyScaled_def, MvPolynomial.coeff_sum] at he
  obtain ⟨r, hr, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.coeff_monomial] at hnz
  split_ifs at hnz with heq
  · exact ⟨r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), heq.symm⟩
  · exact absurd rfl hnz

/-- Every nonzero monomial of `rectCharPoly A` has exponent `fin2Exp (m - r) (n - r)` with
`r ≤ min m n`. -/
theorem mem_support_rectCharPoly {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {e : Fin 2 →₀ ℕ} (he : e ∈ (rectCharPoly A).support) :
    ∃ r : ℕ, r ≤ min m n ∧ e = fin2Exp (m - r) (n - r) :=
  mem_support_rectCharPolyScaled he

/-- Finite support bound `(m, n)` in `Fin 2 →₀ ℕ` for bivariate rectangular polynomials. -/
noncomputable def suppBoundXY (m n : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (n + 1)).image fun p ↦ fin2Exp p.1 p.2

/-- Membership in `suppBoundXY m n`. -/
theorem mem_suppBoundXY_iff {m n : ℕ} {e : Fin 2 →₀ ℕ} :
    e ∈ suppBoundXY m n ↔ e 0 ≤ m ∧ e 1 ≤ n := by
  simp only [suppBoundXY, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ by subst h; simp [ha, hb],
    fun ⟨h0, h1⟩ ↦ ⟨e 0, e 1, ⟨h0, h1⟩, (eq_fin2Exp e).symm⟩⟩

/-- Support of `rectCharPolyScaled θ A` is contained in `suppBoundXY m n`. -/
theorem support_rectCharPolyScaled_subset {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (rectCharPolyScaled θ A).support ⊆ suppBoundXY m n := by
  intro e he
  obtain ⟨r, _, rfl⟩ := mem_support_rectCharPolyScaled he
  rw [mem_suppBoundXY_iff]
  simp

/-- Support of `rectCharPoly A` is contained in `suppBoundXY m n`. -/
theorem support_rectCharPoly_subset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (rectCharPoly A).support ⊆ suppBoundXY m n :=
  support_rectCharPolyScaled_subset 1 A

/-- Degree bounds for `rectCharPolyScaled θ A` in variables `0` and `1`. -/
theorem degreeOf_zero_rectCharPolyScaled_le {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (rectCharPolyScaled θ A).degreeOf 0 ≤ m :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
    (mem_suppBoundXY_iff.mp (support_rectCharPolyScaled_subset θ A hm)).1

theorem degreeOf_one_rectCharPolyScaled_le {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (rectCharPolyScaled θ A).degreeOf 1 ≤ n :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
    (mem_suppBoundXY_iff.mp (support_rectCharPolyScaled_subset θ A hm)).2

/-- For the zero matrix, `rectCharPoly 0 = X_0^m X_1^n`. -/
@[simp]
theorem rectCharPoly_zero (m n : ℕ) :
    rectCharPoly (0 : Matrix (Fin m) (Fin n) ℝ) = MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n := by
  rw [rectCharPoly_eq_sum_minorSumCoeff, Finset.sum_eq_single 0]
  · simp [Matrix.transpose_zero, fin2Exp_def, MvPolynomial.X_pow_eq_monomial]
  · intro r _ hr
    rw [Matrix.transpose_zero, minorSumCoeff_zero_zero_of_ne_zero (by omega), mul_zero,
      MvPolynomial.monomial_zero]
  · intro habs; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) habs

private theorem detSubXY_smul_gram_eq_sum {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    detSubXY (θ • (A * Aᵀ)) =
      ∑ r ∈ Finset.range (min m n + 1),
        MvPolynomial.monomial (fin2Exp (m - r) (m - r))
          ((-θ) ^ r * minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0) := by
  let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.C (-θ), 0]
  have hψ_gen : ψ (genCharPoly Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)) = detSubXY (θ • (A * Aᵀ)) := by
    change ψ.toRingHom (genCharPoly Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)) = detSubXY (θ • (A * Aᵀ))
    rw [genCharPoly_def, Matrix.transpose_transpose, Matrix.transpose_zero, Matrix.zero_mul,
      RingHom.map_det, detSubXY_def]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.sub_apply, Matrix.scalar_apply]
    dsimp only [ψ]
    by_cases hij : i = j
    · subst hij
      simp only [AlgHom.toRingHom_eq_coe, RingHom.mapMatrix_apply, RingHom.coe_coe,
        Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, map_add, map_mul, map_one, map_zero,
        map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.mapMatrix_apply, RingHom.coe_coe,
        Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij, Matrix.zero_apply, smul_eq_mul, map_add, map_mul, map_zero,
        map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  rw [← hψ_gen, genCharPoly_eq_sum_minorSumCoeff, map_sum]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
  have htrim : (∑ r ∈ Finset.range (n + 1),
      ψ (if r ≤ m then MvPolynomial.monomial (fin3Exp (m - r) r 0)
        (minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0) else 0)) =
      ∑ r ∈ Finset.range (min m n + 1),
        ψ (if r ≤ m then MvPolynomial.monomial (fin3Exp (m - r) r 0)
          (minorSumCoeff Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0) else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right m n)))
      fun r hr hnot ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrm : ¬ r ≤ m := fun hm' ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hm' hrn)))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrm), map_zero]
  rw [htrim]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_min : r ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrm : r ≤ m := hr_min.trans (min_le_left m n)
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hrm hnot)]
  dsimp only [ψ]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  have h2 : (![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1,
      MvPolynomial.C (-θ), 0] : Fin 3 → MvPolynomial (Fin 2) ℝ) 2 = 0 := rfl
  simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, h2, pow_zero, mul_one, mul_pow, ← map_pow]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_comm _ (MvPolynomial.C ((-θ) ^ r)),
    ← mul_assoc, ← MvPolynomial.C_mul, MvPolynomial.C_mul_monomial, mul_one]
  refine congrArg₂ (fun e v ↦ MvPolynomial.monomial e v)
    (by ext v; fin_cases v <;> simp [fin2Exp_def]) (by ring)

/-- General polynomial identity $y^m \mathrm{rectCharPolyScaled}(\theta, A) =
y^n \det[x y I_m - \theta A A^{\mathsf{T}}]$ holding for all $m, n \in \mathbb{N}$ and
$\theta \in \mathbb{R}$ without size ordering on $(m, n)$. -/
theorem X_one_pow_mul_rectCharPolyScaled {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    MvPolynomial.X 1 ^ m * rectCharPolyScaled θ A =
      MvPolynomial.X 1 ^ n * detSubXY (θ • (A * Aᵀ)) := by
  rw [rectCharPolyScaled_def, detSubXY_smul_gram_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_min : r ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrm : r ≤ m := hr_min.trans (min_le_left m n)
  have hrn : r ≤ n := hr_min.trans (min_le_right m n)
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun e ↦ MvPolynomial.monomial e _) ?_
  ext i; fin_cases i
  · simp [fin2Exp_def]
  · simp [fin2Exp_def]; omega

/-- General polynomial identity
$y^m \mathrm{rectCharPoly}(A) = y^n \det[x y I_m - A A^{\mathsf{T}}]$ holding for all
$m, n \in \mathbb{N}$. -/
theorem X_one_pow_mul_rectCharPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    MvPolynomial.X 1 ^ m * rectCharPoly A = MvPolynomial.X 1 ^ n * detSubXY (A * Aᵀ) := by
  rw [rectCharPoly_def]
  simpa using X_one_pow_mul_rectCharPolyScaled 1 A

/-- Literal polynomial formula $\mathrm{rectCharPolyScaled}(\theta, A) =
y^{n - m} \det[x y I_m - \theta A A^{\mathsf{T}}]$ whenever $m \le n$. -/
theorem rectCharPolyScaled_eq_X_one_pow_mul_detSubXY {m n : ℕ} (hm : m ≤ n) (θ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPolyScaled θ A = MvPolynomial.X 1 ^ (n - m) * detSubXY (θ • (A * Aᵀ)) := by
  have hne : (MvPolynomial.X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
    pow_ne_zero m (MvPolynomial.X_ne_zero 1)
  refine mul_left_cancel₀ hne ?_
  rw [X_one_pow_mul_rectCharPolyScaled, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]

/-- Literal polynomial formula
$\mathrm{rectCharPoly}(A) = y^{n - m} \det[x y I_m - A A^{\mathsf{T}}]$ whenever $m \le n$. -/
theorem rectCharPoly_eq_X_one_pow_mul_detSubXY {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPoly A = MvPolynomial.X 1 ^ (n - m) * detSubXY (A * Aᵀ) := by
  rw [rectCharPoly_def]
  simpa using rectCharPolyScaled_eq_X_one_pow_mul_detSubXY hm 1 A

/-- When $m \le n$, `rectCharPoly A` equals `laguerreLiftPoly (n - m) (detSubCharPoly (A * Aᵀ))`. -/
theorem rectCharPoly_eq_laguerreLiftPoly {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPoly A = laguerreLiftPoly (n - m) (detSubCharPoly (A * Aᵀ)) := by
  rw [rectCharPoly_eq_X_one_pow_mul_detSubXY hm, laguerreLiftPoly_detSubCharPoly]

/-- Scaling $A$ by $c \in \mathbb{R}$ transforms `rectCharPoly (c • A)` into
`rectCharPolyScaled (c ^ 2) A`. -/
theorem rectCharPoly_smul_eq_rectCharPolyScaled {m n : ℕ} (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPoly (c • A) = rectCharPolyScaled (c ^ 2) A := by
  have hne : (MvPolynomial.X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
    pow_ne_zero m (MvPolynomial.X_ne_zero 1)
  refine mul_left_cancel₀ hne ?_
  rw [X_one_pow_mul_rectCharPoly, X_one_pow_mul_rectCharPolyScaled]
  congr 2
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

/-- For $\theta \ge 0$, `rectCharPoly (Real.sqrt θ • A) = rectCharPolyScaled θ A`. -/
theorem rectCharPoly_sqrt_smul {m n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rectCharPoly (Real.sqrt θ • A) = rectCharPolyScaled θ A := by
  rw [rectCharPoly_smul_eq_rectCharPolyScaled, Real.sq_sqrt hθ]

/-- $\mathbb{R}$-algebra homomorphism specializing the second variable $y = X_1$ to $1$:
$p(x, y) \mapsto p(x, 1) \in \mathbb{R}[x]$. -/
noncomputable def evalYOne : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval ![Polynomial.X, 1]

/-- Definitional unfolding of `evalYOne`. -/
theorem evalYOne_def : evalYOne = MvPolynomial.aeval ![Polynomial.X, 1] := by rfl

/-- Evaluating `evalYOne p` at `x : ℝ` equals `MvPolynomial.eval ![x, 1] p`. -/
@[simp, grind =]
theorem eval_evalYOne (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (evalYOne p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalYOne]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih =>
    fin_cases i
    · rw [map_mul, map_mul, Polynomial.eval_mul, ih, evalYOne, MvPolynomial.aeval_X,
        MvPolynomial.eval_X]
      simp
    · rw [map_mul, map_mul, Polynomial.eval_mul, ih, evalYOne, MvPolynomial.aeval_X,
        MvPolynomial.eval_X]
      simp

/-- Specializing `rectCharPolyScaled θ A` at $y = 1$ yields `detSubCharPoly (θ • (A * Aᵀ))` for
all $m, n \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem evalYOne_rectCharPolyScaled {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    evalYOne (rectCharPolyScaled θ A) = detSubCharPoly (θ • (A * Aᵀ)) := by
  have h := congrArg evalYOne (X_one_pow_mul_rectCharPolyScaled θ A)
  have hx1 : evalYOne (MvPolynomial.X 1) = 1 := by simp [evalYOne]
  rw [map_mul, map_mul, map_pow, map_pow, hx1, one_pow, one_pow, one_mul, one_mul] at h
  rw [h, detSubXY_eq_eval₂_detSubCharPoly]
  induction detSubCharPoly (θ • (A * Aᵀ)) using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial k a =>
    simp [Polynomial.eval₂_monomial, evalYOne, Polynomial.C_mul_X_pow_eq_monomial]

/-- Specializing `rectCharPoly A` at $y = 1$ yields `detSubCharPoly (A * Aᵀ)` for all
$m, n \in \mathbb{N}$. -/
@[simp]
theorem evalYOne_rectCharPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    evalYOne (rectCharPoly A) = detSubCharPoly (A * Aᵀ) := by
  rw [rectCharPoly_def]
  simpa using evalYOne_rectCharPolyScaled 1 A

/-- Pointwise evaluation of `rectCharPoly A` at `(x, 1)` equals `(detSubCharPoly (A * Aᵀ)).eval x`
for all $m, n \in \mathbb{N}$. -/
@[simp]
theorem eval_rectCharPoly_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : ℝ) :
    MvPolynomial.eval ![x, 1] (rectCharPoly A) = (detSubCharPoly (A * Aᵀ)).eval x := by
  rw [← eval_evalYOne, evalYOne_rectCharPoly]

/-- Pointwise evaluation of `rectCharPoly A` at `(x, y)` for `y ≠ 0`. -/
theorem eval_rectCharPoly_of_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : ℝ)
    {y : ℝ} (hy : y ≠ 0) :
    MvPolynomial.eval ![x, y] (rectCharPoly A) =
      (y ^ n / y ^ m) * ((x * y) • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Aᵀ).det := by
  have h := congrArg (MvPolynomial.eval ![x, y]) (X_one_pow_mul_rectCharPoly A)
  simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    eval_detSubXY] at h
  have hym : y ^ m ≠ 0 := pow_ne_zero m hy
  field_simp [hym]
  linarith

/-- Linear projection $\Phi_m : \mathbb{R}[x, y, z] \to \mathbb{R}[x, y]$ sending
$q(x, y, z) \mapsto (-1)^m q(-x, y, 1)$. -/
noncomputable def laguerreProj (m : ℕ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
  ((-1 : ℝ) ^ m) •
    (MvPolynomial.aeval ![-MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, 1]).toLinearMap

/-- Definitional unfolding of `laguerreProj`. -/
theorem laguerreProj_def (m : ℕ) :
    laguerreProj m =
      ((-1 : ℝ) ^ m) •
        (MvPolynomial.aeval ![-MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, 1]).toLinearMap := by
  rfl

/-- Linear embedding $\Psi_m : \mathbb{R}[x, y] \to \mathbb{R}[x, y, z]$ sending
$p(x, y) \mapsto (-1)^m p(-x, y)$. -/
noncomputable def laguerreEmbed (m : ℕ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  ((-1 : ℝ) ^ m) •
    (MvPolynomial.aeval ![-MvPolynomial.X (0 : Fin 3), MvPolynomial.X 1]).toLinearMap

/-- Definitional unfolding of `laguerreEmbed`. -/
theorem laguerreEmbed_def (m : ℕ) :
    laguerreEmbed m =
      ((-1 : ℝ) ^ m) •
        (MvPolynomial.aeval ![-MvPolynomial.X (0 : Fin 3), MvPolynomial.X 1]).toLinearMap := by rfl

private theorem laguerreProj_monomial_fin3Exp (m a b c : ℕ) (r : ℝ) :
    laguerreProj m (MvPolynomial.monomial (fin3Exp a b c) r) =
      MvPolynomial.monomial (fin2Exp a b) ((-1 : ℝ) ^ m * (-1 : ℝ) ^ a * r) := by
  rw [laguerreProj_def, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  have h2 : (![-MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, 1] :
      Fin 3 → MvPolynomial (Fin 2) ℝ) 2 = 1 := rfl
  simp only [MvPolynomial.algebraMap_eq, fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, h2, one_pow, mul_one]
  rw [neg_eq_neg_one_mul (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ), mul_pow,
    show (-1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (-1) by simp,
    ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  refine congrArg₂ (fun e v ↦ MvPolynomial.monomial e v)
    (by ext v; fin_cases v <;> simp [fin2Exp_def]) (by ring)

private theorem laguerreEmbed_monomial_fin2Exp (m a b : ℕ) (r : ℝ) :
    laguerreEmbed m (MvPolynomial.monomial (fin2Exp a b) r) =
      MvPolynomial.monomial (fin3Exp a b 0) ((-1 : ℝ) ^ m * (-1 : ℝ) ^ a * r) := by
  rw [laguerreEmbed_def, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [MvPolynomial.algebraMap_eq, fin2Exp_apply_zero, fin2Exp_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [neg_eq_neg_one_mul (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ), mul_pow,
    show (-1 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (-1) by simp,
    ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  refine congrArg₂ (fun e v ↦ MvPolynomial.monomial e v)
    (by ext v; fin_cases v <;> simp [fin3Exp_def]) (by ring)

/-- `laguerreProj m` is a left inverse to `laguerreEmbed m`. -/
@[simp]
theorem laguerreProj_laguerreEmbed (m : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    laguerreProj m (laguerreEmbed m p) = p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial e r =>
    rw [eq_fin2Exp e, laguerreEmbed_monomial_fin2Exp, laguerreProj_monomial_fin3Exp]
    refine congrArg (MvPolynomial.monomial _) ?_
    have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have h2 : (-1 : ℝ) ^ (e 0) * (-1 : ℝ) ^ (e 0) = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ (e 0) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (e 0) * r)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((-1 : ℝ) ^ (e 0) * (-1 : ℝ) ^ (e 0)) * r := by ring
      _ = r := by rw [h1, h2, one_mul, one_mul]

/-- `laguerreEmbed m` is a left inverse to `laguerreProj m` on trivariate polynomials of $z$-degree
zero. -/
theorem laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero (m : ℕ) {q : MvPolynomial (Fin 3) ℝ}
    (hq : q.degreeOf 2 = 0) :
    laguerreEmbed m (laguerreProj m q) = q := by
  classical
  conv_lhs => rw [q.as_sum, map_sum, map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he2 : e 2 = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 he).trans hq.le)
  have he_eq : e = fin3Exp (e 0) (e 1) 0 := by rw [← he2]; exact eq_fin3Exp e
  have hmon : MvPolynomial.monomial e (q.coeff e) =
      MvPolynomial.monomial (fin3Exp (e 0) (e 1) 0) (q.coeff e) := by rw [← he_eq]
  rw [hmon, laguerreProj_monomial_fin3Exp, laguerreEmbed_monomial_fin2Exp]
  refine congrArg (MvPolynomial.monomial _) ?_
  have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2 : (-1 : ℝ) ^ (e 0) * (-1 : ℝ) ^ (e 0) = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ (e 0) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (e 0) * q.coeff e)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((-1 : ℝ) ^ (e 0) * (-1 : ℝ) ^ (e 0)) * q.coeff e := by
        ring
    _ = q.coeff e := by rw [h1, h2, one_mul, one_mul]

/-- Bridge from `transGenCharPoly Aᵀ 0` to `rectCharPoly A`:
`laguerreProj m (transGenCharPoly Aᵀ 0) = rectCharPoly A`. -/
theorem laguerreProj_transGenCharPoly_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    laguerreProj m (transGenCharPoly Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)) = rectCharPoly A := by
  rw [transGenCharPoly_eq_sum_minorSumCoeff, map_sum, rectCharPoly_eq_sum_minorSumCoeff]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero, Nat.sub_zero]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right m n)))
    fun r hr hnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun r hr ↦ ?_)
  · have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrm : ¬ r ≤ m := fun hm' ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hm' hrn)))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrm), map_zero]
  · have hrm : r ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (min_le_left m n)
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hrm hnot), laguerreProj_monomial_fin3Exp]
    refine congrArg (MvPolynomial.monomial _) ?_
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r) = (-1 : ℝ) ^ r := by
      have h1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
      have h2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r) * (-1 : ℝ) ^ r = 1 := by
        rw [← pow_add, ← pow_add, show m + (m - r) + r = 2 * m by omega,
          (even_two_mul m).neg_one_pow]
      calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r)
          = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) := by rw [h1, mul_one]
        _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ r := by ring
        _ = (-1 : ℝ) ^ r := by rw [h2, one_mul]
    rw [hsign]

/-- Inverse bridge expressing `transGenCharPoly Aᵀ 0` as `laguerreEmbed m (rectCharPoly A)`. -/
theorem transGenCharPoly_transpose_eq_laguerreEmbed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    transGenCharPoly Aᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) = laguerreEmbed m (rectCharPoly A) := by
  rw [← laguerreProj_transGenCharPoly_transpose,
    laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero m
      (Nat.eq_zero_of_le_zero (degreeOf_two_transGenCharPoly_le Aᵀ 0))]

/-- Mixed partial derivative operator $\partial_x \partial_y$ on $\mathbb{R}[x, y]$. -/
noncomputable def dxdy2 : Module.End ℝ (MvPolynomial (Fin 2) ℝ) :=
  (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 1).toLinearMap

/-- Definitional unfolding of `dxdy2`. -/
theorem dxdy2_def :
    dxdy2 = (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 1).toLinearMap := by rfl

/-- Evaluation of `dxdy2` on `p : MvPolynomial (Fin 2) ℝ`. -/
@[simp, grind =]
theorem dxdy2_apply (p : MvPolynomial (Fin 2) ℝ) :
    dxdy2 p = MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) := by rfl

theorem dxdy2_monomial_fin2Exp (a b : ℕ) (c : ℝ) :
    dxdy2 (MvPolynomial.monomial (fin2Exp a b) c) =
      MvPolynomial.monomial (fin2Exp (a - 1) (b - 1)) (c * (a : ℝ) * (b : ℝ)) := by
  rw [dxdy2_apply, MvPolynomial.pderiv_monomial, fin2Exp_apply_one]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hsub1 : fin2Exp a b - Finsupp.single 1 1 = fin2Exp a (b - 1) := by
      ext v; fin_cases v <;> simp [fin2Exp_def]
    rw [hsub1, MvPolynomial.pderiv_monomial, fin2Exp_apply_zero]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hsub0 : fin2Exp a (b - 1) - Finsupp.single 0 1 = fin2Exp (a - 1) (b - 1) := by
        ext v; fin_cases v <;> simp [fin2Exp_def]
      rw [hsub0]; exact congrArg _ (by ring)

/-- Iterated action of `dxdy2 ^ r` on `MvPolynomial.monomial (fin2Exp a b) c`. -/
theorem dxdy2_pow_monomial (r a b : ℕ) (c : ℝ) :
    ((dxdy2 ^ r) (MvPolynomial.monomial (fin2Exp a b) c)) =
      MvPolynomial.monomial (fin2Exp (a - r) (b - r))
        (c * (a.descFactorial r : ℝ) * (b.descFactorial r : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, dxdy2_monomial_fin2Exp]
    refine congrArg₂ (fun e v ↦ MvPolynomial.monomial e v) (by rw [Nat.sub_sub, Nat.sub_sub]) ?_
    push_cast [Nat.descFactorial_succ]; ring

/-- `dxdy2 ^ r` annihilates `p` whenever `p.degreeOf 0 < r` or `p.degreeOf 1 < r`. -/
theorem dxdy2_pow_eq_zero_of_lt {r : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (h : p.degreeOf 0 < r ∨ p.degreeOf 1 < r) :
    ((dxdy2 ^ r) p) = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have h0 := MvPolynomial.monomial_le_degreeOf 0 he
  have h1 := MvPolynomial.monomial_le_degreeOf 1 he
  rw [eq_fin2Exp e, dxdy2_pow_monomial]
  rcases h with hlt0 | hlt1
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt h0 hlt0), Nat.cast_zero,
      mul_zero, zero_mul, MvPolynomial.monomial_zero]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt h1 hlt1), Nat.cast_zero,
      mul_zero, MvPolynomial.monomial_zero]

private theorem degreeOf_dxdy2_pow_le {p : MvPolynomial (Fin 2) ℝ} (v : Fin 2) (r : ℕ) :
    ((dxdy2 ^ r) p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]; intro n hn; rw [MvPolynomial.mem_support_iff] at hn
  have hsum : ((dxdy2 ^ r) p) =
      ∑ e ∈ p.support, ((dxdy2 ^ r) (MvPolynomial.monomial e (p.coeff e))) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hsum, MvPolynomial.coeff_sum] at hn
  obtain ⟨e, he, hen⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [eq_fin2Exp e, dxdy2_pow_monomial, MvPolynomial.coeff_monomial] at hen
  split_ifs at hen with heq
  · subst heq
    have hm_le := MvPolynomial.monomial_le_degreeOf v he
    fin_cases v <;> (dsimp at hm_le ⊢; simp; omega)
  · exact absurd rfl hen

/-- Formal power-series differential operator $P(\partial_x \partial_y)\{p\}$ acting on
$p \in \mathbb{R}[x, y]$. -/
noncomputable def powerSeriesDxDyApply (P : PowerSeries ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ Finset.range (p.degreeOf 0 + 1), (PowerSeries.coeff i P) • ((dxdy2 ^ i) p)

/-- Definitional unfolding of `powerSeriesDxDyApply`. -/
theorem powerSeriesDxDyApply_def (P : PowerSeries ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply P p =
      ∑ i ∈ Finset.range (p.degreeOf 0 + 1), (PowerSeries.coeff i P) • ((dxdy2 ^ i) p) := by rfl

/-- Any upper bound `N ≥ p.degreeOf 0` suffices in the sum defining `powerSeriesDxDyApply P p`. -/
theorem powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le (P : PowerSeries ℝ)
    {p : MvPolynomial (Fin 2) ℝ} {N : ℕ} (hN : p.degreeOf 0 ≤ N) :
    powerSeriesDxDyApply P p =
      ∑ i ∈ Finset.range (N + 1), (PowerSeries.coeff i P) • ((dxdy2 ^ i) p) := by
  rw [powerSeriesDxDyApply_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun i _ hin ↦ ?_
  simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hin
  rw [dxdy2_pow_eq_zero_of_lt (.inl hin), smul_zero]

/-- Any upper bound `N ≥ p.degreeOf 1` suffices in the sum defining `powerSeriesDxDyApply P p`. -/
theorem powerSeriesDxDyApply_eq_sum_of_degreeOf_one_le (P : PowerSeries ℝ)
    {p : MvPolynomial (Fin 2) ℝ} {N : ℕ} (hN : p.degreeOf 1 ≤ N) :
    powerSeriesDxDyApply P p =
      ∑ i ∈ Finset.range (N + 1), (PowerSeries.coeff i P) • ((dxdy2 ^ i) p) := by
  let M := max (p.degreeOf 0) N
  have h1 := powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le P (N := M) (le_max_left _ _)
  rw [h1]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _)))
    fun i _ hin ↦ ?_
  simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hin
  rw [dxdy2_pow_eq_zero_of_lt (.inr (lt_of_le_of_lt hN hin)), smul_zero]

/-- Action of `1` under `powerSeriesDxDyApply`. -/
@[simp]
theorem powerSeriesDxDyApply_one (p : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply 1 p = p := by
  rw [powerSeriesDxDyApply_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [PowerSeries.coeff_one, hi]
  · intro habs; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) habs

/-- Action of `0` under `powerSeriesDxDyApply`. -/
@[simp]
theorem powerSeriesDxDyApply_zero (p : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply 0 p = 0 := by
  simp [powerSeriesDxDyApply_def]

/-- Additivity of `powerSeriesDxDyApply` in the power-series argument. -/
theorem powerSeriesDxDyApply_add (P Q : PowerSeries ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply (P + Q) p = powerSeriesDxDyApply P p + powerSeriesDxDyApply Q p := by
  simp_rw [powerSeriesDxDyApply_def, map_add, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `powerSeriesDxDyApply` in the power-series argument. -/
theorem powerSeriesDxDyApply_smul (c : ℝ) (P : PowerSeries ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply (c • P) p = c • powerSeriesDxDyApply P p := by
  simp_rw [powerSeriesDxDyApply_def, map_smul, smul_assoc, ← Finset.smul_sum]

/-- Additivity of `powerSeriesDxDyApply` in the polynomial argument. -/
theorem powerSeriesDxDyApply_map_add (P : PowerSeries ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply P (p + q) = powerSeriesDxDyApply P p + powerSeriesDxDyApply P q := by
  let N := max ((p + q).degreeOf 0) (max (p.degreeOf 0) (q.degreeOf 0))
  rw [powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le P (N := N) (le_max_left _ _),
    powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le P (N := N)
      ((le_max_left _ _).trans (le_max_right _ _)),
    powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le P (N := N)
      ((le_max_right _ _).trans (le_max_right _ _))]
  simp_rw [map_add, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `powerSeriesDxDyApply` in the polynomial argument. -/
theorem powerSeriesDxDyApply_map_smul (P : PowerSeries ℝ) (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply P (c • p) = c • powerSeriesDxDyApply P p := by
  have hdeg : (c • p).degreeOf 0 ≤ p.degreeOf 0 := by
    rw [MvPolynomial.smul_eq_C_mul]; exact MvPolynomial.degreeOf_C_mul_le p 0 c
  rw [powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le P hdeg, powerSeriesDxDyApply_def]
  simp_rw [map_smul, smul_comm _ c, ← Finset.smul_sum]

/-- Degree bound for `powerSeriesDxDyApply P p` in variable `v : Fin 2`. -/
theorem degreeOf_powerSeriesDxDyApply_le (P : PowerSeries ℝ) (p : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2) :
    (powerSeriesDxDyApply P p).degreeOf v ≤ p.degreeOf v := by
  rw [powerSeriesDxDyApply_def]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  rw [MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.degreeOf_C_mul_le _ v _).trans (degreeOf_dxdy2_pow_le v i)

/-- Multiplicativity of `powerSeriesDxDyApply`: $(P Q)(\partial_x \partial_y)\{p\} =
P(\partial_x \partial_y)\{Q(\partial_x \partial_y)\{p\}\}$. -/
theorem powerSeriesDxDyApply_mul (P Q : PowerSeries ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    powerSeriesDxDyApply (P * Q) p = powerSeriesDxDyApply P (powerSeriesDxDyApply Q p) := by
  let N := p.degreeOf 0
  rw [powerSeriesDxDyApply_def, powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le P
      (degreeOf_powerSeriesDxDyApply_le Q p 0), powerSeriesDxDyApply_def]
  change (∑ r ∈ Finset.range (N + 1), (PowerSeries.coeff r (P * Q)) • ((dxdy2 ^ r) p)) =
    ∑ i ∈ Finset.range (N + 1), (PowerSeries.coeff i P) •
      ((dxdy2 ^ i) (∑ j ∈ Finset.range (N + 1), (PowerSeries.coeff j Q) • ((dxdy2 ^ j) p)))
  have hmap : ∀ i, (dxdy2 ^ i) (∑ j ∈ Finset.range (N + 1),
      (PowerSeries.coeff j Q) • ((dxdy2 ^ j) p)) =
      ∑ j ∈ Finset.range (N + 1), (PowerSeries.coeff j Q) • ((dxdy2 ^ (i + j)) p) := fun i ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, pow_add, mul_apply_eq_comp]
  have hL : (∑ r ∈ Finset.range (N + 1), (PowerSeries.coeff r (P * Q)) • ((dxdy2 ^ r) p)) =
      ∑ r ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (r + 1),
        (PowerSeries.coeff a P * PowerSeries.coeff (r - a) Q) • ((dxdy2 ^ r) p) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_smul]
  rw [hL]
  simp_rw [hmap, Finset.smul_sum, smul_smul]
  have h1 : (∑ r ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (r + 1),
      (PowerSeries.coeff a P * PowerSeries.coeff (r - a) Q) • ((dxdy2 ^ r) p)) =
      ∑ p_ij ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun x ↦ x.1 + x.2 ≤ N),
        (PowerSeries.coeff p_ij.1 P * PowerSeries.coeff p_ij.2 Q) •
          ((dxdy2 ^ (p_ij.1 + p_ij.2)) p) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ ↦ (x.2, x.1 - x.2)) (fun u _ ↦ ⟨u.1 + u.2, u.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_sigma.mp hx
      have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.1)
      have ha := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro u hu
      have hu' := Finset.mem_filter.mp hu
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩
    · rintro ⟨r, a⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨i, j⟩ _
      exact Prod.ext rfl (Nat.add_sub_cancel_left i j)
    · rintro ⟨r, a⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      dsimp; rw [show a + (r - a) = r by omega]
  rw [h1, Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  split_ifs with hle
  · rfl
  · rw [dxdy2_pow_eq_zero_of_lt (.inl (not_le.mp hle)), smul_zero]

/-- Explicit action of `powerSeriesDxDyApply P` on $x^m y^n$. -/
theorem powerSeriesDxDyApply_X_pow_mul_X_pow (P : PowerSeries ℝ) (m n : ℕ) :
    powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) =
      ∑ r ∈ Finset.range (min m n + 1),
        MvPolynomial.monomial (fin2Exp (m - r) (n - r))
          (PowerSeries.coeff r P * (m.descFactorial r : ℝ) * (n.descFactorial r : ℝ)) := by
  have hmon : (MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (fin2Exp m n) 1 := by
    simp [fin2Exp_def, MvPolynomial.X_pow_eq_monomial]
  have hdeg0 : (MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X 1 ^ n :
      MvPolynomial (Fin 2) ℝ).degreeOf 0 ≤ m := by
    rw [hmon, MvPolynomial.degreeOf_le_iff]; intro e he
    have := MvPolynomial.support_monomial_subset he
    rw [Finset.mem_singleton] at this; subst this; simp
  rw [powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le P hdeg0, hmon]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left m n)))
    fun r hr hnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  · have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrn : n < r := not_le.mp fun hn ↦
      hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hrm hn)))
    rw [dxdy2_pow_monomial, Nat.descFactorial_eq_zero_iff_lt.mpr hrn, Nat.cast_zero, mul_zero,
      MvPolynomial.monomial_zero, smul_zero]
  · rw [dxdy2_pow_monomial, MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_assoc]

/-- Coefficient of `powerSeriesDxDyApply P (X_0^m X_1^n)` at `fin2Exp (m - r) (n - r)` for
`r ≤ min m n`. -/
theorem coeff_powerSeriesDxDyApply_X_pow_mul_X_pow (P : PowerSeries ℝ) {m n r : ℕ}
    (hr : r ≤ min m n) :
    (powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)).coeff
        (fin2Exp (m - r) (n - r)) =
      PowerSeries.coeff r P * (m.descFactorial r : ℝ) * (n.descFactorial r : ℝ) := by
  classical
  rw [powerSeriesDxDyApply_X_pow_mul_X_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single r]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · intro r' hr' hne
    have hrm' : r' ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')).trans (min_le_left m n)
    have hrm : r ≤ m := hr.trans (min_le_left m n)
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
    intro heq
    have hsub := (fin2Exp_inj.mp heq).1
    exact absurd (by omega : r' = r) hne
  · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) habs

/-- Right-inverse constructor extracting a formal power series $P \in \mathbb{R}[[T]]$ from
$p \in \mathbb{R}[x, y]$ such that $P(\partial_x \partial_y)\{x^m y^n\} = p$ whenever $p$ is
supported on $\{x^{m - r} y^{n - r} \mid r \le \min(m, n)\}$. -/
noncomputable def rectPolyToPowerSeries (m n : ℕ) (p : MvPolynomial (Fin 2) ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun r ↦
    if r ≤ min m n then
      p.coeff (fin2Exp (m - r) (n - r)) / ((m.descFactorial r : ℝ) * (n.descFactorial r : ℝ))
    else 0

/-- Definitional unfolding of `rectPolyToPowerSeries`. -/
theorem rectPolyToPowerSeries_def (m n : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    rectPolyToPowerSeries m n p =
      PowerSeries.mk fun r ↦
        if r ≤ min m n then
          p.coeff (fin2Exp (m - r) (n - r)) / ((m.descFactorial r : ℝ) * (n.descFactorial r : ℝ))
        else 0 := by rfl

/-- Coefficient of `rectPolyToPowerSeries m n p` at degree `r`. -/
@[simp, grind =]
theorem coeff_rectPolyToPowerSeries (m n r : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    PowerSeries.coeff r (rectPolyToPowerSeries m n p) =
      if r ≤ min m n then
        p.coeff (fin2Exp (m - r) (n - r)) / ((m.descFactorial r : ℝ) * (n.descFactorial r : ℝ))
      else 0 := by
  simp [rectPolyToPowerSeries_def]

/-- Right-inverse property of `rectPolyToPowerSeries`: if every nonzero monomial of `p` has
exponent `fin2Exp (m - r) (n - r)` with `r ≤ min m n`, then
`powerSeriesDxDyApply (rectPolyToPowerSeries m n p) (X_0^m X_1^n) = p`. -/
theorem powerSeriesDxDyApply_rectPolyToPowerSeries {m n : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : ∀ e ∈ p.support, ∃ r : ℕ, r ≤ min m n ∧ e = fin2Exp (m - r) (n - r)) :
    powerSeriesDxDyApply (rectPolyToPowerSeries m n p)
        (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) = p := by
  classical
  ext e
  by_cases he : e ∈ p.support
  · obtain ⟨r, hr, rfl⟩ := hp e he
    rw [coeff_powerSeriesDxDyApply_X_pow_mul_X_pow _ hr, coeff_rectPolyToPowerSeries,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hr hnot)]
    have hdm : (m.descFactorial r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hr.trans (min_le_left m n))).ne'
    have hdn : (n.descFactorial r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hr.trans (min_le_right m n))).ne'
    field_simp [hdm, hdn]
  · have hp0 : p.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    rw [hp0, powerSeriesDxDyApply_X_pow_mul_X_pow, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : r ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · subst heq
      rw [coeff_rectPolyToPowerSeries, ite_eq_left_iff.mpr (fun hnot ↦ absurd hrle hnot),
        hp0, zero_div, zero_mul, zero_mul]
    · rfl

/-- Every `rectCharPoly A` arises from `rectPolyToPowerSeries` acting on $X_0^m X_1^n$. -/
theorem rectCharPoly_eq_powerSeriesDxDyApply_rectPolyToPowerSeries {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    powerSeriesDxDyApply (rectPolyToPowerSeries m n (rectCharPoly A))
        (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) =
      rectCharPoly A :=
  powerSeriesDxDyApply_rectPolyToPowerSeries fun _ hm ↦ mem_support_rectCharPoly hm

/-- Formal exponential series $e^{-\theta T} = \sum_{i=0}^\infty \frac{(-\theta)^i}{i!} T^i$. -/
noncomputable def expNegThetaSeries (θ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun i ↦ (-θ) ^ i / (i ! : ℝ)

/-- Definitional unfolding of `expNegThetaSeries`. -/
theorem expNegThetaSeries_def (θ : ℝ) :
    expNegThetaSeries θ = PowerSeries.mk fun i ↦ (-θ) ^ i / (i ! : ℝ) := by rfl

/-- Degree-`i` coefficient of `expNegThetaSeries θ`. -/
@[simp, grind =]
theorem coeff_expNegThetaSeries (θ : ℝ) (i : ℕ) :
    PowerSeries.coeff i (expNegThetaSeries θ) = (-θ) ^ i / (i ! : ℝ) := by
  simp [expNegThetaSeries_def]

/-- At $\theta = 0$, `expNegThetaSeries 0 = 1`. -/
@[simp]
theorem expNegThetaSeries_zero : expNegThetaSeries 0 = 1 := by
  ext i
  rw [coeff_expNegThetaSeries, PowerSeries.coeff_one]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [hi, zero_pow hi]

/-- Semigroup law $e^{-(\theta_1 + \theta_2) T} = e^{-\theta_1 T} e^{-\theta_2 T}$ for
`expNegThetaSeries`. -/
theorem expNegThetaSeries_add (θ₁ θ₂ : ℝ) :
    expNegThetaSeries (θ₁ + θ₂) = expNegThetaSeries θ₁ * expNegThetaSeries θ₂ := by
  ext k
  rw [coeff_expNegThetaSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_expNegThetaSeries]
  rw [show -(θ₁ + θ₂) = -θ₁ + -θ₂ by ring, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (k.choose i : ℝ) * (i ! : ℝ) * ((k - i)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hf1 : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hf2 : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
  have hch : (k.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  rw [← hchoose]; field_simp [hf1, hf2, hch]

end RectCharPolyAndOperators

/-! ### 2. Rectangular Free Convolution via $\mathcal{SPM}$-Bi-Invariance -/

section RectangularConvolution

private noncomputable def seriesToBivarPoly (n : ℕ) (P : PowerSeries ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    MvPolynomial.monomial (fin2Exp r 0) ((-1 : ℝ) ^ r * PowerSeries.coeff r P)

private theorem coeff_seriesToBivarPoly (n r s : ℕ) (P : PowerSeries ℝ) :
    (seriesToBivarPoly n P).coeff (fin2Exp r s) =
      if r ≤ n ∧ s = 0 then (-1 : ℝ) ^ r * PowerSeries.coeff r P else 0 := by
  classical
  rw [seriesToBivarPoly, MvPolynomial.coeff_sum]
  split_ifs with h
  · rcases h with ⟨hr, rfl⟩
    rw [Finset.sum_eq_single r]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
    · intro r' _ hne
      rw [MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr (fun heq ↦ absurd (fin2Exp_inj.mp heq).1 hne)]
    · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) habs
  · refine Finset.sum_eq_zero fun r' hr' ↦ ?_
    have hr'le : r' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
    intro heq
    obtain ⟨rfl, rfl⟩ := fin2Exp_inj.mp heq
    exact absurd ⟨hr'le, rfl⟩ h

private theorem laguerreProj_bivarPolyDiffApply_seriesToBivarPoly (m n : ℕ) (P : PowerSeries ℝ) :
    laguerreProj m (bivarPolyDiffApply (seriesToBivarPoly n P) (monomialXYZ m n 0)) =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  rw [bivarPolyDiffApply_monomialXYZ, map_sum, powerSeriesDxDyApply_X_pow_mul_X_pow]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero, Nat.sub_zero,
    Nat.descFactorial_zero, Nat.cast_one, mul_one]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right m n)))
    fun r hr hnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun r hr ↦ ?_)
  · have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrm : ¬ r ≤ m := fun hm' ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hm' hrn)))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrm), map_zero]
  · have hr_min : r ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrm : r ≤ m := hr_min.trans (min_le_left m n)
    have hrn : r ≤ n := hr_min.trans (min_le_right m n)
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hrm hnot), laguerreProj_monomial_fin3Exp,
      coeff_seriesToBivarPoly, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hrn, rfl⟩ hnot)]
    refine congrArg (MvPolynomial.monomial _) ?_
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r) * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, ← pow_add, show m + (m - r) + r = 2 * m by omega, (even_two_mul m).neg_one_pow]
    calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r) *
          ((-1 : ℝ) ^ r * PowerSeries.coeff r P * (m.descFactorial r : ℝ) *
            (n.descFactorial r : ℝ))
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - r) * (-1 : ℝ) ^ r) *
            (PowerSeries.coeff r P * (m.descFactorial r : ℝ) * (n.descFactorial r : ℝ)) := by ring
      _ = PowerSeries.coeff r P * (m.descFactorial r : ℝ) * (n.descFactorial r : ℝ) := by
          rw [hsign, one_mul]

private theorem laguerreProj_bivarPolyDiffApply_mul_seriesToBivarPoly (m n : ℕ)
    (P Q : PowerSeries ℝ) :
    laguerreProj m (bivarPolyDiffApply (seriesToBivarPoly n P * seriesToBivarPoly n Q)
        (monomialXYZ m n 0)) =
      powerSeriesDxDyApply (P * Q) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  have heq : bivarPolyDiffApply (seriesToBivarPoly n P * seriesToBivarPoly n Q)
      (monomialXYZ m n 0) =
      bivarPolyDiffApply (seriesToBivarPoly n (P * Q)) (monomialXYZ m n 0) := by
    rw [bivarPolyDiffApply_monomialXYZ, bivarPolyDiffApply_monomialXYZ]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    split_ifs with hrm
    · refine congrArg (fun c ↦ MvPolynomial.monomial _ (c * _ * _ * _)) ?_
      rw [coeff_mul_fin2Exp_mvPoly, coeff_seriesToBivarPoly,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hrn, rfl⟩ hnot), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have ha_le : a ≤ n := har.trans hrn
      have hra_le : r - a ≤ n := by omega
      rw [coeff_seriesToBivarPoly, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨ha_le, rfl⟩ hnot),
        coeff_seriesToBivarPoly, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hra_le, rfl⟩ hnot)]
      have hpow : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (r - a) = (-1 : ℝ) ^ r := by
        rw [← pow_add, Nat.add_sub_cancel' har]
      calc (-1 : ℝ) ^ a * PowerSeries.coeff a P *
            ((-1 : ℝ) ^ (r - a) * PowerSeries.coeff (r - a) Q)
          = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ (r - a)) *
              (PowerSeries.coeff a P * PowerSeries.coeff (r - a) Q) := by ring
        _ = (-1 : ℝ) ^ r * (PowerSeries.coeff a P * PowerSeries.coeff (r - a) Q) := by rw [hpow]
    · rfl
  rw [heq, laguerreProj_bivarPolyDiffApply_seriesToBivarPoly]

private theorem degreeOf_two_bivarPolyDiffApply_monomialXYZ_zero (F : MvPolynomial (Fin 2) ℝ)
    (m n : ℕ) :
    (bivarPolyDiffApply F (monomialXYZ m n 0)).degreeOf 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_le_iff]; intro e he
  obtain ⟨r, s, _, hs, _, rfl⟩ := mem_support_bivarPolyDiffApply_monomialXYZ he
  obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
  simp

/-- Deterministic rectangular free convolution by $\mathcal{SPM}$-bi-invariance averaging:
for $A, B \in \mathcal{M}_{m, n}(\mathbb{R})$ and $P, Q \in \mathbb{R}[[T]]$ satisfying
$\mathrm{rectCharPoly}(A) = P(\partial_x \partial_y)\{x^m y^n\}$ and
$\mathrm{rectCharPoly}(B) = Q(\partial_x \partial_y)\{x^m y^n\}$, averaging
$\mathrm{rectCharPoly}(A + Q_m B R_n)$ uniformly over $(Q_m, R_n) \in \mathcal{SPM}_m \times
\mathcal{SPM}_n$ equals $(P Q)(\partial_x \partial_y)\{x^m y^n\}$. -/
theorem avg_spm_rectCharPoly {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (P Q : PowerSeries ℝ)
    (hAP : rectCharPoly A =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n))
    (hBQ : rectCharPoly B =
      powerSeriesDxDyApply Q (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)) :
    ((Fintype.card (SignedPerm m) : ℝ)⁻¹ * (Fintype.card (SignedPerm n) : ℝ)⁻¹) •
      ∑ g : SignedPerm m, ∑ h : SignedPerm n,
        rectCharPoly (A + signedPermMatrix g * B * signedPermMatrix h) =
      powerSeriesDxDyApply (P * Q) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  let Z₀ : Matrix (Fin 0) (Fin m) ℝ := 0
  have hAF : transGenCharPoly Aᵀ Z₀ =
      bivarPolyDiffApply (seriesToBivarPoly n P) (monomialXYZ m n 0) := by
    rw [transGenCharPoly_transpose_eq_laguerreEmbed, hAP,
      ← laguerreProj_bivarPolyDiffApply_seriesToBivarPoly,
      laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero m
        (degreeOf_two_bivarPolyDiffApply_monomialXYZ_zero _ m n)]
  have hBG : transGenCharPoly Bᵀ Z₀ =
      bivarPolyDiffApply (seriesToBivarPoly n Q) (monomialXYZ m n 0) := by
    rw [transGenCharPoly_transpose_eq_laguerreEmbed, hBQ,
      ← laguerreProj_bivarPolyDiffApply_seriesToBivarPoly,
      laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero m
        (degreeOf_two_bivarPolyDiffApply_monomialXYZ_zero _ m n)]
  have havg := congrArg (laguerreProj m)
    (avg_spm_transGenCharPoly Aᵀ Bᵀ Z₀ Z₀ (seriesToBivarPoly n P) (seriesToBivarPoly n Q) hAF hBG)
  rw [laguerreProj_bivarPolyDiffApply_mul_seriesToBivarPoly] at havg
  rw [← havg, map_smul, map_sum]
  simp_rw [map_sum]
  have hz0 : ∀ (g₂ : SignedPerm 0) (h : SignedPerm m),
      Z₀ + signedPermMatrix g₂ * Z₀ * signedPermMatrix h = Z₀ := fun _ _ ↦ by
    ext i; exact Fin.elim0 i
  simp_rw [hz0, Finset.sum_const, Finset.card_univ]
  have hc0 : (Fintype.card (SignedPerm 0) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbij : (∑ g₁ : SignedPerm n, ∑ h : SignedPerm m,
      laguerreProj m (transGenCharPoly (Aᵀ + signedPermMatrix g₁ * Bᵀ * signedPermMatrix h) Z₀)) =
      ∑ g : SignedPerm m, ∑ h : SignedPerm n,
        rectCharPoly (A + signedPermMatrix g * B * signedPermMatrix h) := by
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.inv (SignedPerm m)) _ _ fun g ↦ ?_
    refine Fintype.sum_equiv (Equiv.inv (SignedPerm n)) _ _ fun h ↦ ?_
    have htr : (A + signedPermMatrix g⁻¹ * B * signedPermMatrix h⁻¹)ᵀ =
        Aᵀ + signedPermMatrix h * Bᵀ * signedPermMatrix g := by
      simp [Matrix.transpose_add, Matrix.transpose_mul, signedPermMatrix_transpose,
        Matrix.mul_assoc]
    simp only [Equiv.inv_apply]
    rw [← htr]
    exact laguerreProj_transGenCharPoly_transpose _
  have hsmul : ∀ (c : ℕ) (v : MvPolynomial (Fin 2) ℝ), c • v = (c : ℝ) • v :=
    fun c v ↦ (Nat.cast_smul_eq_nsmul ℝ c v).symm
  simp_rw [hsmul, ← Finset.smul_sum, smul_smul]
  rw [hbij]
  congr 1
  field_simp [hc0]

/-- Literal $y^{n - m} \det[x y I_m - \cdots]$ form of `avg_spm_rectCharPoly` when $m \le n$. -/
theorem avg_spm_rectCharPoly_of_le {m n : ℕ} (hm : m ≤ n) (A B : Matrix (Fin m) (Fin n) ℝ)
    (P Q : PowerSeries ℝ)
    (hAP : MvPolynomial.X 1 ^ (n - m) * detSubXY (A * Aᵀ) =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n))
    (hBQ : MvPolynomial.X 1 ^ (n - m) * detSubXY (B * Bᵀ) =
      powerSeriesDxDyApply Q (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)) :
    ((Fintype.card (SignedPerm m) : ℝ)⁻¹ * (Fintype.card (SignedPerm n) : ℝ)⁻¹) •
      ∑ g : SignedPerm m, ∑ h : SignedPerm n,
        (MvPolynomial.X 1 ^ (n - m) *
          detSubXY ((A + signedPermMatrix g * B * signedPermMatrix h) *
            (A + signedPermMatrix g * B * signedPermMatrix h)ᵀ)) =
      powerSeriesDxDyApply (P * Q) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  simp_rw [← rectCharPoly_eq_X_one_pow_mul_detSubXY hm] at hAP hBQ ⊢
  exact avg_spm_rectCharPoly A B P Q hAP hBQ

private theorem holderTriple_div_nat_lag {m a : ℕ} (ha : 1 ≤ a) :
    ENNReal.HolderTriple ((m : ℝ≥0∞) / (a : ℝ≥0∞)) (m : ℝ≥0∞)
      ((m : ℝ≥0∞) / ((a + 1 : ℕ) : ℝ≥0∞)) := by
  refine ⟨?_⟩
  have ha0 : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_top : (a : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top a
  have ha1_0 : ((a + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha1_top : ((a + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (a + 1)
  rw [ENNReal.inv_div (.inl ha_top) (.inl ha0), ENNReal.inv_div (.inl ha1_top) (.inl ha1_0),
    ← one_div]
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]; ring

private theorem integrable_finset_prod_of_memLp_lag {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ} {M : ℕ}
    (hM : s.card ≤ M) (hf : ∀ i ∈ s, MemLp (f i) (M : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hmem : ∀ (t : Finset ι), t.Nonempty → t.card ≤ M →
        (∀ i ∈ t, MemLp (f i) (M : ℝ≥0∞) μ) →
        MemLp (fun ω ↦ ∏ i ∈ t, f i ω) ((M : ℝ≥0∞) / (t.card : ℝ≥0∞)) μ := by
      intro t; induction t using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a t hat ih =>
        intro _ hcm hft; rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using hft a (Finset.mem_singleton_self a)
        · have hcard_ins : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem hat
          have hmul := MemLp.fun_mul
            (ih ht (by omega) fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
            (hft a (Finset.mem_insert_self a t)) (hpqr := holderTriple_div_nat_lag ht.card_pos)
          have hcongr : (fun ω ↦ ∏ i ∈ insert a t, f i ω) =
              fun ω ↦ (∏ i ∈ t, f i ω) * f a ω := by
            ext ω; rw [Finset.prod_insert hat, mul_comm]
          rw [hcongr, hcard_ins]; exact hmul
    rw [← memLp_one_iff_integrable]
    refine (hmem s hs hM hf).mono_exponent ?_
    have hs_pos : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    have hs_top : (s.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top s.card
    rw [ENNReal.le_div_iff_mul_le (.inl hs_pos) (.inl hs_top), one_mul]
    exact Nat.cast_le.mpr hM

private theorem integrable_minorSumCoeff_transpose_zero {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ) (r : ℕ) :
    Integrable (fun ω ↦ minorSumCoeff (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0) μ := by
  classical
  by_cases hcond : r ≤ n ∧ r ≤ m
  · rcases hcond with ⟨hrn, hrm⟩
    simp only [minorSumCoeff_def]
    refine integrable_finsetSum _ fun I₁ hI₁ ↦ integrable_finsetSum _ fun I₂ hI₂ ↦
      integrable_finsetSum _ fun K hK ↦ ?_
    have h1 := (Finset.mem_powersetCard.mp hI₁).2
    have h2 := (Finset.mem_powersetCard.mp hI₂).2
    have h3 := (Finset.mem_powersetCard.mp hK).2
    have hcard : K.card = I₁.card + I₂.card := by omega
    have hm_eq : ∀ ω, (stackedMinor (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) I₁ I₂ K) ^ 2 =
        ∑ π₁ : Equiv.Perm (Fin (I₁.card + I₂.card)),
          ∑ π₂ : Equiv.Perm (Fin (I₁.card + I₂.card)),
            (((Equiv.Perm.sign π₁ : ℤ) : ℝ) * ((Equiv.Perm.sign π₂ : ℤ) : ℝ)) *
              ∏ x : Fin (I₁.card + I₂.card) ⊕ Fin (I₁.card + I₂.card),
                Sum.elim
                  (fun i ↦ stackedMatrix (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)
                    I₁ I₂ K rfl rfl hcard (π₁ i) i)
                  (fun i ↦ stackedMatrix (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)
                    I₁ I₂ K rfl rfl hcard (π₂ i) i) x := fun ω ↦ by
      rw [stackedMinor_def, dite_eq_left hcard.symm, Matrix.det_apply', sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun π₁ _ ↦ Finset.sum_congr rfl fun π₂ _ ↦ ?_
      rw [Fintype.prod_sumElim
        (fun i ↦ stackedMatrix (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)
          I₁ I₂ K rfl rfl hcard (π₁ i) i)
        (fun i ↦ stackedMatrix (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)
          I₁ I₂ K rfl rfl hcard (π₂ i) i)]
      exact mul_mul_mul_comm _ _ _ _
    simp_rw [hm_eq]
    refine integrable_finsetSum _ fun π₁ _ ↦ integrable_finsetSum _ fun π₂ _ ↦
      Integrable.const_mul (integrable_finset_prod_of_memLp_lag (M := 2 * m)
        (by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega) fun x _ ↦ ?_) _
    have hentry : ∀ i j : Fin (I₁.card + I₂.card),
        MemLp (fun ω ↦ stackedMatrix (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)
          I₁ I₂ K rfl rfl hcard i j) ((2 * m : ℕ) : ℝ≥0∞) μ := fun i j ↦ by
      simp only [stackedMatrix_apply]
      cases i using Fin.addCases with
      | left a =>
        simpa [Fin.append_left, Matrix.transpose_apply] using
          hA (K.orderEmbOfFin hcard j) (I₁.orderEmbOfFin rfl a)
      | right b => exact Fin.elim0 (I₂.orderEmbOfFin rfl b)
    cases x with
    | inl i => simpa only [Sum.elim_inl] using hentry (π₁ i) i
    | inr i => simpa only [Sum.elim_inr] using hentry (π₂ i) i
  · have hzero : (fun ω ↦ minorSumCoeff (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0) =
        fun _ ↦ 0 := funext fun ω ↦ by
      simp only [minorSumCoeff_def, add_zero]
      by_cases hrn : r ≤ n
      · have hgt : m < r := by omega
        refine Finset.sum_eq_zero fun I₁ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [Finset.powersetCard_eq_empty.mpr (by simpa using hgt), Finset.sum_empty]
      · rw [Finset.powersetCard_eq_empty.mpr (by simpa using not_le.mp hrn), Finset.sum_empty]
    rw [hzero]; exact integrable_zero Ω ℝ μ

private theorem integrable_coeff_transGenCharPoly_transpose {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ) (e : Fin 3 →₀ ℕ) :
    Integrable (fun ω ↦
      (transGenCharPoly (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)).coeff e) μ := by
  by_cases hm : ∃ r s : ℕ, r ≤ n ∧ s ≤ 0 ∧ r + s ≤ m ∧
      e = fin3Exp (m - (r + s)) (n - r) (0 - s)
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hm
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    simp_rw [coeff_transGenCharPoly_minor _ _ hr (le_refl 0) hrs]
    exact integrable_minorSumCoeff_transpose_zero hA r
  · have h0 : (fun ω ↦ (transGenCharPoly (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)).coeff e) =
        fun _ ↦ 0 := funext fun ω ↦ MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ hm (mem_support_transGenCharPoly hmem))
    rw [h0]; exact integrable_zero Ω ℝ μ

private theorem integrable_coeff_rectCharPoly {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ) (e : Fin 2 →₀ ℕ) :
    Integrable (fun ω ↦ (rectCharPoly (A ω)).coeff e) μ := by
  by_cases hm : ∃ r : ℕ, r ≤ min m n ∧ e = fin2Exp (m - r) (n - r)
  · obtain ⟨r, hr, rfl⟩ := hm
    simp_rw [coeff_rectCharPoly _ hr]
    exact (integrable_minorSumCoeff_transpose_zero hA r).const_mul _
  · have h0 : (fun ω ↦ (rectCharPoly (A ω)).coeff e) = fun _ ↦ 0 :=
      funext fun ω ↦ MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hm (mem_support_rectCharPoly hmem))
    rw [h0]; exact integrable_zero Ω ℝ μ

private theorem laguerreProj_expect_transGenCharPoly_transpose {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ) :
    laguerreProj m
        (expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ))) =
      expectMvPoly μ (fun ω ↦ rectCharPoly (A ω)) := by
  have hsupp : ∀ ω e, e ∉ suppBound m n 0 →
      (transGenCharPoly (A ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ)).coeff e = 0 := fun ω e he ↦
    MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ he (support_transGenCharPoly_subset (A ω)ᵀ 0 hmem))
  rw [map_linearMap_expectMvPoly_of_support_subset μ (laguerreProj m) hsupp
    (fun e _ ↦ integrable_coeff_transGenCharPoly_transpose hA e)]
  simp_rw [laguerreProj_transGenCharPoly_transpose]

/-- Probabilistic rectangular free convolution under $\mathcal{SPM}$-bi-invariance:
if $A, B : \Omega \to \mathcal{M}_{m, n}(\mathbb{R})$ are independent random matrices with $B$
$\mathcal{SPM}$-bi-invariant and entries in $L^{2m}(\mu)$, and
$\mathbb{E}[\mathrm{rectCharPoly}(A)] = P(\partial_x \partial_y)\{x^m y^n\}$ and
$\mathbb{E}[\mathrm{rectCharPoly}(B)] = Q(\partial_x \partial_y)\{x^m y^n\}$, then
$\mathbb{E}[\mathrm{rectCharPoly}(A + B)] = (P Q)(\partial_x \partial_y)\{x^m y^n\}$. -/
theorem expect_rectCharPoly_add_of_isSPMBiInvariant {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hAB : IndepFun A B μ) (hB_inv : IsSPMBiInvariant μ B)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ)
    {P Q : PowerSeries ℝ}
    (hAP : expectMvPoly μ (fun ω ↦ rectCharPoly (A ω)) =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n))
    (hBQ : expectMvPoly μ (fun ω ↦ rectCharPoly (B ω)) =
      powerSeriesDxDyApply Q (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)) :
    expectMvPoly μ (fun ω ↦ rectCharPoly (A ω + B ω)) =
      powerSeriesDxDyApply (P * Q) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  let Z₀ : Matrix (Fin 0) (Fin m) ℝ := 0
  let pairMap : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ × Matrix (Fin 0) (Fin m) ℝ :=
    fun M ↦ (Mᵀ, Z₀)
  have hmeas_pair : Measurable pairMap :=
    (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk measurable_const
  have hind_pair : IndepFun (fun ω ↦ ((A ω)ᵀ, Z₀)) (fun ω ↦ ((B ω)ᵀ, Z₀)) μ :=
    hAB.comp hmeas_pair hmeas_pair
  have hZ₀_inv : IsSPMBiInvariant μ (fun _ : Ω ↦ Z₀) := fun Q₀ _ R _ ↦
    ⟨IdentDistrib.of_ae_eq aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ by ext i; exact Fin.elim0 i),
     IdentDistrib.of_ae_eq aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ by ext i; exact Fin.elim0 i)⟩
  have hjoint : IsJointSPMBiInvariant μ (fun ω ↦ (B ω)ᵀ) (fun _ ↦ Z₀) :=
    IsSPMBiInvariant.isJointSPMBiInvariant_of_indepFun
      (indepFun_const_right (fun ω ↦ (B ω)ᵀ) Z₀) hB_inv.transpose hZ₀_inv
  have hdeg2_exp : ∀ M : Ω → Matrix (Fin m) (Fin n) ℝ,
      (expectMvPoly μ (fun ω ↦ transGenCharPoly (M ω)ᵀ Z₀)).degreeOf 2 = 0 := fun M ↦ by
    apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.degreeOf_le_iff]; intro e he
    rw [MvPolynomial.mem_support_iff, coeff_expectMvPoly_of_support_subset μ
      (S := suppBound m n 0) (fun ω u hu ↦ MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hu (support_transGenCharPoly_subset (M ω)ᵀ Z₀ hmem))) e] at he
    by_contra hne0
    have hz : ∀ ω, (transGenCharPoly (M ω)ᵀ Z₀).coeff e = 0 := fun ω ↦ by
      by_contra hnz
      have hle := MvPolynomial.monomial_le_degreeOf 2 (MvPolynomial.mem_support_iff.mpr hnz)
      exact hne0 (hle.trans (degreeOf_two_transGenCharPoly_le (M ω)ᵀ Z₀))
    exact he (by simp [show (fun ω ↦ (transGenCharPoly (M ω)ᵀ Z₀).coeff e) = 0 from funext hz])
  have hAF : expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω)ᵀ Z₀) =
      bivarPolyDiffApply (seriesToBivarPoly n P) (monomialXYZ m n 0) := by
    rw [← laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero m (hdeg2_exp A),
      laguerreProj_expect_transGenCharPoly_transpose hA_lp, hAP,
      ← laguerreProj_bivarPolyDiffApply_seriesToBivarPoly,
      laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero m
        (degreeOf_two_bivarPolyDiffApply_monomialXYZ_zero _ m n)]
  have hBG : expectMvPoly μ (fun ω ↦ transGenCharPoly (B ω)ᵀ Z₀) =
      bivarPolyDiffApply (seriesToBivarPoly n Q) (monomialXYZ m n 0) := by
    rw [← laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero m (hdeg2_exp B),
      laguerreProj_expect_transGenCharPoly_transpose hB_lp, hBQ,
      ← laguerreProj_bivarPolyDiffApply_seriesToBivarPoly,
      laguerreEmbed_laguerreProj_of_degreeOf_two_eq_zero m
        (degreeOf_two_bivarPolyDiffApply_monomialXYZ_zero _ m n)]
  have hconv := congrArg (laguerreProj m)
    (expect_transGenCharPoly_add_of_isJointSPMBiInvariant hind_pair hjoint
      (fun i j ↦ hA_lp j i) (fun i ↦ Fin.elim0 i)
      (fun i j ↦ hB_lp j i) (fun i ↦ Fin.elim0 i) hAF hBG)
  rw [laguerreProj_bivarPolyDiffApply_mul_seriesToBivarPoly] at hconv
  have hsum_eq : (fun ω ↦ transGenCharPoly ((A ω)ᵀ + (B ω)ᵀ) (Z₀ + Z₀)) =
      fun ω ↦ transGenCharPoly (A ω + B ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) := by
    ext ω e; simp [Z₀, Matrix.transpose_add]
  rw [hsum_eq, laguerreProj_expect_transGenCharPoly_transpose (A := fun ω ↦ A ω + B ω)
    (fun i j ↦ (hA_lp i j).add (hB_lp i j))] at hconv
  exact hconv

/-- Literal $y^{n - m} \det[x y I_m - \cdots]$ form of `expect_rectCharPoly_add_of_isSPMBiInvariant`
when $m \le n$. -/
theorem expect_rectCharPoly_add_of_isSPMBiInvariant_of_le {m n : ℕ} (hm : m ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hAB : IndepFun A B μ) (hB_inv : IsSPMBiInvariant μ B)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ)
    {P Q : PowerSeries ℝ}
    (hAP : expectMvPoly μ (fun ω ↦ MvPolynomial.X 1 ^ (n - m) * detSubXY (A ω * (A ω)ᵀ)) =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n))
    (hBQ : expectMvPoly μ (fun ω ↦ MvPolynomial.X 1 ^ (n - m) * detSubXY (B ω * (B ω)ᵀ)) =
      powerSeriesDxDyApply Q (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)) :
    expectMvPoly μ (fun ω ↦
        MvPolynomial.X 1 ^ (n - m) * detSubXY ((A ω + B ω) * (A ω + B ω)ᵀ)) =
      powerSeriesDxDyApply (P * Q) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  simp_rw [← rectCharPoly_eq_X_one_pow_mul_detSubXY hm] at hAP hBQ ⊢
  exact expect_rectCharPoly_add_of_isSPMBiInvariant hAB hB_inv hA_lp hB_lp hAP hBQ

/-- Specialization of `expect_rectCharPoly_add_of_isSPMBiInvariant` at $y = 1$, computing
$\mathbb{E}[\det(x I_m - (A + B)(A + B)^{\mathsf{T}})]$. -/
theorem expect_detSubCharPoly_add_of_isSPMBiInvariant {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hAB : IndepFun A B μ) (hB_inv : IsSPMBiInvariant μ B)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * m : ℕ) : ℝ≥0∞) μ)
    {P Q : PowerSeries ℝ}
    (hAP : expectMvPoly μ (fun ω ↦ rectCharPoly (A ω)) =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n))
    (hBQ : expectMvPoly μ (fun ω ↦ rectCharPoly (B ω)) =
      powerSeriesDxDyApply Q (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)) :
    expectPoly μ (fun ω ↦ detSubCharPoly ((A ω + B ω) * (A ω + B ω)ᵀ)) =
      evalYOne (powerSeriesDxDyApply (P * Q) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)) := by
  rw [← expect_rectCharPoly_add_of_isSPMBiInvariant hAB hB_inv hA_lp hB_lp hAP hBQ]
  have hsupp : ∀ ω e, e ∉ suppBoundXY m n → (rectCharPoly (A ω + B ω)).coeff e = 0 :=
    fun ω e he ↦ MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ he (support_rectCharPoly_subset (A ω + B ω) hmem))
  have hlin := map_linearMap_to_poly_expectMvPoly_of_support_subset μ evalYOne.toLinearMap hsupp
    (fun e _ ↦ integrable_coeff_rectCharPoly (fun i j ↦ (hA_lp i j).add (hB_lp i j)) e)
  simpa [AlgHom.toLinearMap_apply] using hlin.symm

end RectangularConvolution

end Papers.arxiv_2205_00495
