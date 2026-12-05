module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajit Desai, "Solving Stochastic PDEs Using
   FEniCS and UQTk", arXiv:2209.07882, https://arxiv.org/abs/2209.07882. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Karhunen–Loève Expansion and Exponential Covariance Eigenstructure

This module formalizes Section 2.1 (Karhunen–Loève Expansion) of Ajit Desai,
*Solving Stochastic PDEs Using FEniCS and UQTk* (`arXiv:2209.07882`), under standard Lean axioms.

## Main declarations

* Truncated Karhunen–Loève expansion:
  `Papers.arxiv_2209_07882.kleApprox`, `Papers.arxiv_2209_07882.kleApprox_def`,
  `Papers.arxiv_2209_07882.kleApprox_apply`, `Papers.arxiv_2209_07882.integral_kleApprox`,
  `Papers.arxiv_2209_07882.integral_kleApprox_sub_mul`,
  `Papers.arxiv_2209_07882.covariance_kleApprox`.
* One- and two-dimensional exponential covariance kernels:
  `Papers.arxiv_2209_07882.expCov1D`, `Papers.arxiv_2209_07882.expCov1D_def`,
  `Papers.arxiv_2209_07882.expCov2D`, `Papers.arxiv_2209_07882.expCov2D_def`,
  `Papers.arxiv_2209_07882.expCov2D_eq_mul_expCov1D`.
* Transcendental branch equations and root existence/uniqueness:
  `Papers.arxiv_2209_07882.oddBranchPred`, `Papers.arxiv_2209_07882.evenBranchPred`,
  `Papers.arxiv_2209_07882.oddBranchPred_iff_cleared`,
  `Papers.arxiv_2209_07882.evenBranchPred_iff_cleared`,
  `Papers.arxiv_2209_07882.exists_oddBranchPred`,
  `Papers.arxiv_2209_07882.existsUnique_oddBranchPred`,
  `Papers.arxiv_2209_07882.exists_evenBranchPred`,
  `Papers.arxiv_2209_07882.existsUnique_evenBranchPred`.
* One-dimensional eigenvalues, normalized eigenfunctions, orthogonality, and integral equations:
  `Papers.arxiv_2209_07882.expCovEigval1D`, `Papers.arxiv_2209_07882.expCovEigfunOdd`,
  `Papers.arxiv_2209_07882.expCovEigfunEven`,
  `Papers.arxiv_2209_07882.add_sin_div_pos`, `Papers.arxiv_2209_07882.sub_sin_div_pos`,
  `Papers.arxiv_2209_07882.integral_expCovEigfunOdd_sq`,
  `Papers.arxiv_2209_07882.integral_expCovEigfunEven_sq`,
  `Papers.arxiv_2209_07882.integral_expCovEigfunOdd_mul_even`,
  `Papers.arxiv_2209_07882.integral_expCovEigfunOdd_mul_odd_of_ne`,
  `Papers.arxiv_2209_07882.integral_expCovEigfunEven_mul_even_of_ne`,
  `Papers.arxiv_2209_07882.integral_expCov1D_mul_expCovEigfunOdd`,
  `Papers.arxiv_2209_07882.integral_expCov1D_mul_expCovEigfunEven`.
* Two-dimensional tensor-product eigenpairs and unit-square localization:
  `Papers.arxiv_2209_07882.integral_expCov2D_tensor_mul`,
  `Papers.arxiv_2209_07882.integral_tensor_sq_eq_one`,
  `Papers.arxiv_2209_07882.exists_root_first_four`,
  `Papers.arxiv_2209_07882.unitSquare_eigen2D_order`,
  `Papers.arxiv_2209_07882.table_eigen1D_i4_discrepancy`.

## Source correspondence

Formalizes `myArxivTemplate.tex`, Section 2.1:
* : `kleApprox`, `integral_kleApprox`, `integral_kleApprox_sub_mul`,
  `covariance_kleApprox`.
* : `expCov1D`, `expCov2D`, `expCov2D_eq_mul_expCov1D`.
* : `oddBranchPred`, `evenBranchPred`, `exists_oddBranchPred`,
  `existsUnique_oddBranchPred`, `exists_evenBranchPred`, `existsUnique_evenBranchPred`
  (noting that `0 < b` and `0 < ω` force `Real.cos (ω * a) ≠ 0` in both branches).
* , , :
  `expCovEigval1D`, `expCovEigfunOdd`, `expCovEigfunEven`, `add_sin_div_pos`,
  `sub_sin_div_pos`, `integral_expCovEigfunOdd_sq`, `integral_expCovEigfunEven_sq`,
  eigenfunction orthogonality, `integral_expCov1D_mul_expCovEigfunOdd`,
  `integral_expCov1D_mul_expCovEigfunEven`.
* , , :
  `integral_expCov2D_tensor_mul`, `integral_tensor_sq_eq_one`, and specializations to the four
  branch parity combinations on `Set.Icc (-a) a ×ˢ Set.Icc (-a) a`.
* ,  (`a = 1 / 2`, `b = 1`, `σ = 1`):
  `exists_root_first_four`, `unitSquare_eigen2D_order`, `table_eigen1D_i4_discrepancy`.

## Formalization Notes

In `myArxivTemplate.tex` (,
`arXiv:2209.07882`, Section 2.1), for `a = 0.5` and `b = 1` (with unit variance `σ = 1`), the
`ω_i` row omits the fourth positive root `ω_4 ≈ 9.6317 ∈ (9.63, 9.64)` of the even-branch equation
`ω + tan (ω / 2) = 0`, shifting `ω_5 ≈ 12.723`, `ω_6 ≈ 15.834`, `ω_7 ≈ 18.955`, and `ω_8 ≈ 22.082`
left into columns `i = 4, 5, 6, 7`, while the eigenvalue row `λ_i^x` retains the unshifted values
`0.0213, 0.0123, 0.0079, 0.0056` for `i = 4, 5, 6, 7`. In particular, `12.723` does not satisfy
the even-branch equation and yields `2 / (1 + 12.723 ^ 2) < 0.013` rather than `0.0213`, whereas
the fourth root `ω_4 ∈ (9.63, 9.64)` satisfies the even-branch equation and yields
`λ_4^x ∈ (0.0212, 0.0214)`. Witnessed in `table_eigen1D_i4_discrepancy` and corrected in
`exists_root_first_four`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter
open scoped BigOperators Topology ProbabilityTheory

namespace Papers.arxiv_2209_07882

/-! ### 1. Truncated Karhunen–Loève Expansion -/

section TruncatedKLE

/-- The `L`-term truncated Karhunen–Loève expansion of a stochastic process with mean field `αBar`,
eigenvalues `lam`, spatial eigenfunctions `f`, and random variables `ξ`. -/
def kleApprox {D Ω : Type*} (αBar : D → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (f : Fin L → D → ℝ) (ξ : Fin L → Ω → ℝ) (x : D) (ω : Ω) : ℝ :=
  αBar x + ∑ n : Fin L, Real.sqrt (lam n) * f n x * ξ n ω

/-- Function-level unfolding of `kleApprox`. -/
theorem kleApprox_def {D Ω : Type*} (αBar : D → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (f : Fin L → D → ℝ) (ξ : Fin L → Ω → ℝ) :
    kleApprox αBar lam f ξ =
      fun x ω ↦ αBar x + ∑ n : Fin L, Real.sqrt (lam n) * f n x * ξ n ω :=
  rfl

/-- Pointwise evaluation formula for `kleApprox`. -/
@[simp, grind =]
theorem kleApprox_apply {D Ω : Type*} (αBar : D → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (f : Fin L → D → ℝ) (ξ : Fin L → Ω → ℝ) (x : D) (ω : Ω) :
    kleApprox αBar lam f ξ x ω =
      αBar x + ∑ n : Fin L, Real.sqrt (lam n) * f n x * ξ n ω :=
  rfl

/-- With `L = 0` modes, `kleApprox` reduces to the mean field `αBar`. -/
@[grind =]
theorem kleApprox_zero_modes {D Ω : Type*} (αBar : D → ℝ) (lam : Fin 0 → ℝ)
    (f : Fin 0 → D → ℝ) (ξ : Fin 0 → Ω → ℝ) (x : D) (ω : Ω) :
    kleApprox αBar lam f ξ x ω = αBar x := by
  simp [kleApprox_apply]

/-- The expectation of a truncated Karhunen–Loève expansion with integrable zero-mean random
variables equals the mean field `αBar x`. -/
theorem integral_kleApprox {D Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (αBar : D → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (f : Fin L → D → ℝ) (ξ : Fin L → Ω → ℝ) (x : D)
    (hξ_int : ∀ n, Integrable (ξ n) P) (hξ_mean : ∀ n, ∫ ω, ξ n ω ∂P = 0) :
    ∫ ω, kleApprox αBar lam f ξ x ω ∂P = αBar x := by
  simp_rw [kleApprox_apply]
  have hterm_int (n : Fin L) :
      Integrable (fun ω ↦ Real.sqrt (lam n) * f n x * ξ n ω) P := by
    simpa [mul_assoc] using (hξ_int n).const_mul (Real.sqrt (lam n) * f n x)
  have hsum_int :
      Integrable (fun ω ↦ ∑ n : Fin L, Real.sqrt (lam n) * f n x * ξ n ω) P :=
    integrable_finsetSum Finset.univ fun n _ ↦ hterm_int n
  rw [integral_add (integrable_const (αBar x)) hsum_int, integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum Finset.univ fun n _ ↦ hterm_int n]
  have hzero :
      (∑ n : Fin L, ∫ ω, Real.sqrt (lam n) * f n x * ξ n ω ∂P) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    calc
      ∫ ω, Real.sqrt (lam n) * f n x * ξ n ω ∂P
          = ∫ ω, (Real.sqrt (lam n) * f n x) * ξ n ω ∂P := by
            refine integral_congr_ae (ae_of_all P fun ω ↦ by ring)
      _ = (Real.sqrt (lam n) * f n x) * ∫ ω, ξ n ω ∂P := integral_const_mul _ _
      _ = 0 := by rw [hξ_mean n, mul_zero]
  linarith

/-- Centered two-point second moment of `kleApprox` under uncorrelated unit-variance random
variables and nonnegative eigenvalues. -/
theorem integral_kleApprox_sub_mul {D Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (αBar : D → ℝ) {L : ℕ} (lam : Fin L → ℝ) (f : Fin L → D → ℝ) (ξ : Fin L → Ω → ℝ)
    (x y : D) (hξ_mul : ∀ m n, Integrable (fun ω ↦ ξ m ω * ξ n ω) P)
    (hξ_cov : ∀ m n, ∫ ω, ξ m ω * ξ n ω ∂P = if m = n then 1 else 0)
    (hlam : ∀ n, 0 ≤ lam n) :
    ∫ ω, (kleApprox αBar lam f ξ x ω - αBar x) *
      (kleApprox αBar lam f ξ y ω - αBar y) ∂P =
      ∑ n : Fin L, lam n * f n x * f n y := by
  have hexpand :
      (fun ω ↦ (kleApprox αBar lam f ξ x ω - αBar x) *
        (kleApprox αBar lam f ξ y ω - αBar y)) =
        fun ω ↦ ∑ m : Fin L, ∑ n : Fin L,
          (Real.sqrt (lam m) * Real.sqrt (lam n) * f m x * f n y) * (ξ m ω * ξ n ω) := by
    ext ω
    simp only [kleApprox_apply, add_sub_cancel_left, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hexpand]
  have hint_inner (m : Fin L) :
      Integrable (fun ω ↦ ∑ n : Fin L,
        (Real.sqrt (lam m) * Real.sqrt (lam n) * f m x * f n y) * (ξ m ω * ξ n ω)) P :=
    integrable_finsetSum Finset.univ fun n _ ↦ (hξ_mul m n).const_mul _
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint_inner m]
  trans ∑ m : Fin L, ∑ n : Fin L,
      (Real.sqrt (lam m) * Real.sqrt (lam n) * f m x * f n y) * (if m = n then 1 else 0)
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun n _ ↦ (hξ_mul m n).const_mul _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, hξ_cov m n]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    calc
      Real.sqrt (lam m) * Real.sqrt (lam m) * f m x * f m y
          = (Real.sqrt (lam m) * Real.sqrt (lam m)) * f m x * f m y := rfl
      _ = lam m * f m x * f m y := by rw [Real.mul_self_sqrt (hlam m)]

/-- Covariance of a truncated Karhunen–Loève expansion with integrable zero-mean, uncorrelated,
unit-variance random variables equals `∑ n, lam n * f n x * f n y`. -/
theorem covariance_kleApprox {D Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (αBar : D → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (f : Fin L → D → ℝ) (ξ : Fin L → Ω → ℝ) (x y : D)
    (hξ_int : ∀ n, Integrable (ξ n) P)
    (hξ_mul : ∀ m n, Integrable (fun ω ↦ ξ m ω * ξ n ω) P)
    (hξ_mean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    (hξ_cov : ∀ m n, ∫ ω, ξ m ω * ξ n ω ∂P = if m = n then 1 else 0)
    (hlam : ∀ n, 0 ≤ lam n) :
    ProbabilityTheory.covariance (kleApprox αBar lam f ξ x)
      (kleApprox αBar lam f ξ y) P = ∑ n : Fin L, lam n * f n x * f n y := by
  rw [ProbabilityTheory.covariance]
  have hx : ∫ ω, kleApprox αBar lam f ξ x ω ∂P = αBar x :=
    integral_kleApprox αBar lam f ξ x hξ_int hξ_mean
  have hy : ∫ ω, kleApprox αBar lam f ξ y ω ∂P = αBar y :=
    integral_kleApprox αBar lam f ξ y hξ_int hξ_mean
  rw [hx, hy]
  exact integral_kleApprox_sub_mul αBar lam f ξ x y hξ_mul hξ_cov hlam

end TruncatedKLE

/-! ### 2. One- and Two-Dimensional Exponential Covariance Kernels -/

section ExponentialKernels

/-- One-dimensional exponential covariance kernel `σ * exp (-|x - y| / b)`. -/
def expCov1D (σ b x y : ℝ) : ℝ := σ * Real.exp (-|x - y| / b)

/-- Unfolding identity for `expCov1D`. -/
theorem expCov1D_def (σ b x y : ℝ) :
    expCov1D σ b x y = σ * Real.exp (-|x - y| / b) :=
  rfl

/-- Symmetry of the 1D exponential covariance kernel. -/
theorem expCov1D_symm (σ b x y : ℝ) : expCov1D σ b x y = expCov1D σ b y x := by
  simp only [expCov1D_def, abs_sub_comm]

/-- Diagonal value of `expCov1D`. -/
@[simp, grind =]
theorem expCov1D_self (σ b x : ℝ) : expCov1D σ b x x = σ := by
  simp [expCov1D_def]

/-- Positivity of `expCov1D` for positive standard deviation `σ > 0`. -/
theorem expCov1D_pos {σ : ℝ} (hσ : 0 < σ) (b x y : ℝ) : 0 < expCov1D σ b x y :=
  mul_pos hσ (Real.exp_pos _)

/-- Joint continuity of `expCov1D σ b` on `ℝ × ℝ`. -/
theorem continuous_expCov1D (σ b : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ expCov1D σ b p.1 p.2) := by
  simp only [expCov1D_def]
  fun_prop

/-- Two-dimensional exponential covariance kernel
`σ ^ 2 * exp (-|x.1 - y.1| / bX - |x.2 - y.2| / bY)`. -/
def expCov2D (σ bX bY : ℝ) (x y : ℝ × ℝ) : ℝ :=
  σ ^ 2 * Real.exp (-|x.1 - y.1| / bX - |x.2 - y.2| / bY)

/-- Unfolding identity for `expCov2D`. -/
theorem expCov2D_def (σ bX bY : ℝ) (x y : ℝ × ℝ) :
    expCov2D σ bX bY x y = σ ^ 2 * Real.exp (-|x.1 - y.1| / bX - |x.2 - y.2| / bY) :=
  rfl

/-- Symmetry of the 2D exponential covariance kernel. -/
theorem expCov2D_symm (σ bX bY : ℝ) (x y : ℝ × ℝ) :
    expCov2D σ bX bY x y = expCov2D σ bX bY y x := by
  simp only [expCov2D_def, abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]

/-- Diagonal value of `expCov2D`. -/
@[simp, grind =]
theorem expCov2D_self (σ bX bY : ℝ) (x : ℝ × ℝ) : expCov2D σ bX bY x x = σ ^ 2 := by
  simp [expCov2D_def]

/-- Joint continuity of `expCov2D σ bX bY` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem continuous_expCov2D (σ bX bY : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ expCov2D σ bX bY p.1 p.2) := by
  simp only [expCov2D_def]
  fun_prop

/-- Factorization of the 2D exponential covariance kernel into the product of two 1D kernels. -/
theorem expCov2D_eq_mul_expCov1D (σ bX bY : ℝ) (x y : ℝ × ℝ) :
    expCov2D σ bX bY x y = expCov1D σ bX x.1 y.1 * expCov1D σ bY x.2 y.2 := by
  simp only [expCov2D_def, expCov1D_def]
  have hexp :
      Real.exp (-|x.1 - y.1| / bX - |x.2 - y.2| / bY) =
        Real.exp (-|x.1 - y.1| / bX) * Real.exp (-|x.2 - y.2| / bY) := by
    rw [sub_eq_add_neg, ← neg_div, Real.exp_add]
  rw [hexp]
  ring

end ExponentialKernels

/-! ### 3. Transcendental Branch Equations and Root Existence/Uniqueness -/

section BranchEquations

/-- Odd-index transcendental branch equation `1 / b - ω * tan (ω * a) = 0`. -/
def oddBranchPred (a b ω : ℝ) : Prop := 1 / b - ω * Real.tan (ω * a) = 0

/-- Unfolding equivalence for `oddBranchPred`. -/
theorem oddBranchPred_def (a b ω : ℝ) :
    oddBranchPred a b ω ↔ 1 / b - ω * Real.tan (ω * a) = 0 :=
  Iff.rfl

/-- Even-index transcendental branch equation `ω + (1 / b) * tan (ω * a) = 0`. -/
def evenBranchPred (a b ω : ℝ) : Prop := ω + (1 / b) * Real.tan (ω * a) = 0

/-- Unfolding equivalence for `evenBranchPred`. -/
theorem evenBranchPred_def (a b ω : ℝ) :
    evenBranchPred a b ω ↔ ω + (1 / b) * Real.tan (ω * a) = 0 :=
  Iff.rfl

/-- For `b ≠ 0`, any solution of `oddBranchPred a b ω` has `cos (ω * a) ≠ 0`. -/
theorem oddBranchPred_cos_ne_zero {a b ω : ℝ} (hb : b ≠ 0) (h : oddBranchPred a b ω) :
    Real.cos (ω * a) ≠ 0 := by
  intro hcos
  rw [oddBranchPred_def, Real.tan_eq_sin_div_cos, hcos, div_zero, mul_zero, sub_zero,
    one_div, inv_eq_zero] at h
  exact hb h

/-- For `ω ≠ 0`, any solution of `evenBranchPred a b ω` has `cos (ω * a) ≠ 0`. -/
theorem evenBranchPred_cos_ne_zero {a b ω : ℝ} (hω : ω ≠ 0) (h : evenBranchPred a b ω) :
    Real.cos (ω * a) ≠ 0 := by
  intro hcos
  rw [evenBranchPred_def, Real.tan_eq_sin_div_cos, hcos, div_zero, mul_zero, add_zero] at h
  exact hω h

/-- Cleared-denominator characterization of `oddBranchPred` for `b ≠ 0` and `ω ≠ 0`. -/
theorem oddBranchPred_iff_cleared {a b ω : ℝ} (hb : b ≠ 0) (hω : ω ≠ 0) :
    oddBranchPred a b ω ↔ Real.cos (ω * a) = b * ω * Real.sin (ω * a) := by
  constructor
  · intro h
    have hcos : Real.cos (ω * a) ≠ 0 := oddBranchPred_cos_ne_zero hb h
    rw [oddBranchPred_def, Real.tan_eq_sin_div_cos] at h
    have hmul : (1 / b - ω * (Real.sin (ω * a) / Real.cos (ω * a))) *
        (b * Real.cos (ω * a)) = 0 := by
      rw [h, zero_mul]
    have hsub : Real.cos (ω * a) - b * ω * Real.sin (ω * a) = 0 := by
      calc
        Real.cos (ω * a) - b * ω * Real.sin (ω * a)
            = (1 / b - ω * (Real.sin (ω * a) / Real.cos (ω * a))) *
                (b * Real.cos (ω * a)) := by
              field_simp [hb, hcos]
        _ = 0 := hmul
    exact sub_eq_zero.mp hsub
  · intro h
    have hcos : Real.cos (ω * a) ≠ 0 := by
      intro hc
      rw [hc] at h
      have hsin : Real.sin (ω * a) = 0 := by
        have : b * ω * Real.sin (ω * a) = 0 := h.symm
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hb hω)
      have hsc := Real.sin_sq_add_cos_sq (ω * a)
      rw [hsin, hc] at hsc
      norm_num at hsc
    rw [oddBranchPred_def, Real.tan_eq_sin_div_cos]
    field_simp [hb, hcos]
    linarith

/-- Cleared-denominator characterization of `evenBranchPred` for `b ≠ 0` and `ω ≠ 0`. -/
theorem evenBranchPred_iff_cleared {a b ω : ℝ} (hb : b ≠ 0) (hω : ω ≠ 0) :
    evenBranchPred a b ω ↔ b * ω * Real.cos (ω * a) + Real.sin (ω * a) = 0 := by
  constructor
  · intro h
    have hcos : Real.cos (ω * a) ≠ 0 := evenBranchPred_cos_ne_zero hω h
    rw [evenBranchPred_def, Real.tan_eq_sin_div_cos] at h
    have hmul : (ω + (1 / b) * (Real.sin (ω * a) / Real.cos (ω * a))) *
        (b * Real.cos (ω * a)) = 0 := by
      rw [h, zero_mul]
    calc
      b * ω * Real.cos (ω * a) + Real.sin (ω * a)
          = (ω + (1 / b) * (Real.sin (ω * a) / Real.cos (ω * a))) *
              (b * Real.cos (ω * a)) := by
            field_simp [hb, hcos]
      _ = 0 := hmul
  · intro h
    have hcos : Real.cos (ω * a) ≠ 0 := by
      intro hc
      rw [hc, mul_zero, zero_add] at h
      have hsc := Real.sin_sq_add_cos_sq (ω * a)
      rw [h, hc] at hsc
      norm_num at hsc
    rw [evenBranchPred_def, Real.tan_eq_sin_div_cos]
    field_simp [hb, hcos]
    linarith

/-- Existence of a root of `oddBranchPred a b` in `((m * π) / a, (m * π + π / 2) / a)` for every
`m : ℕ` when `0 < a` and `0 < b`. -/
theorem exists_oddBranchPred {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∃ ω ∈ Set.Ioo ((m : ℝ) * Real.pi / a) (((m : ℝ) * Real.pi + Real.pi / 2) / a),
      oddBranchPred a b ω := by
  let lo : ℝ := (m : ℝ) * Real.pi / a
  let hi : ℝ := ((m : ℝ) * Real.pi + Real.pi / 2) / a
  have hlo_lt_hi : lo < hi :=
    div_lt_div_of_pos_right (lt_add_of_pos_right _ Real.pi_div_two_pos) ha
  have hhi_pos : 0 < hi :=
    div_pos (by linarith [mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le, Real.pi_div_two_pos]) ha
  let f : ℝ → ℝ := fun ω ↦ Real.cos (ω * a) - b * ω * Real.sin (ω * a)
  have hf_lo : f lo = (-1 : ℝ) ^ m := by
    dsimp [f, lo]
    rw [div_mul_cancel₀ _ ha.ne', Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero]
  have hf_hi : f hi = -(b * hi) * (-1 : ℝ) ^ m := by
    dsimp [f, hi]
    rw [div_mul_cancel₀ _ ha.ne', add_comm ((m : ℝ) * Real.pi) (Real.pi / 2),
      Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hzero_mem : (0 : ℝ) ∈ f '' Set.Icc lo hi := by
    rcases neg_one_pow_eq_or ℝ m with hm | hm
    · exact intermediate_value_Icc' hlo_lt_hi.le (by fun_prop : Continuous f).continuousOn
        ⟨by rw [hf_hi, hm]; nlinarith [mul_pos hb hhi_pos], by rw [hf_lo, hm]; norm_num⟩
    · exact intermediate_value_Icc hlo_lt_hi.le (by fun_prop : Continuous f).continuousOn
        ⟨by rw [hf_lo, hm]; norm_num, by rw [hf_hi, hm]; nlinarith [mul_pos hb hhi_pos]⟩
  obtain ⟨ω, hω_mem, hω_root⟩ := hzero_mem
  have hω_Ioo : ω ∈ Set.Ioo lo hi :=
    ⟨lt_of_le_of_ne hω_mem.1 fun h ↦ pow_ne_zero (a := (-1 : ℝ)) m (by norm_num)
      (by rw [← h, hf_lo] at hω_root; exact hω_root),
     lt_of_le_of_ne hω_mem.2 fun h ↦ mul_ne_zero (neg_ne_zero.mpr (mul_pos hb hhi_pos).ne')
       (pow_ne_zero (a := (-1 : ℝ)) m (by norm_num)) (by rw [h, hf_hi] at hω_root; exact hω_root)⟩
  have hω_pos : 0 < ω :=
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le) ha.le).trans_lt hω_Ioo.1
  exact ⟨ω, hω_Ioo, (oddBranchPred_iff_cleared hb.ne' hω_pos.ne').mpr (sub_eq_zero.mp hω_root)⟩

private lemma oddBranch_strictAntiOn {a b : ℝ} (ha : 0 < a) (m : ℕ) :
    StrictAntiOn (fun ω ↦ 1 / b - ω * Real.tan (ω * a))
      (Set.Ioo ((m : ℝ) * Real.pi / a) (((m : ℝ) * Real.pi + Real.pi / 2) / a)) := by
  intro ω₁ h₁ ω₂ h₂ hlt
  have hω₁_pos : 0 < ω₁ :=
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le) ha.le).trans_lt h₁.1
  let θ₁ : ℝ := ω₁ * a - (m : ℝ) * Real.pi
  let θ₂ : ℝ := ω₂ * a - (m : ℝ) * Real.pi
  have hθ₁_pos : 0 < θ₁ := sub_pos.mpr ((div_lt_iff₀ ha).mp h₁.1)
  have hθ₂_lt : θ₂ < Real.pi / 2 := by have := (lt_div_iff₀ ha).mp h₂.2; dsimp [θ₂]; linarith
  have hθ_lt : θ₁ < θ₂ := by dsimp [θ₁, θ₂]; linarith [mul_lt_mul_of_pos_right hlt ha]
  have htan₁ : Real.tan (ω₁ * a) = Real.tan θ₁ := by
    have heq : ω₁ * a = θ₁ + (m : ℝ) * Real.pi := by dsimp [θ₁]; ring
    rw [heq, Real.tan_add_nat_mul_pi]
  have htan₂ : Real.tan (ω₂ * a) = Real.tan θ₂ := by
    have heq : ω₂ * a = θ₂ + (m : ℝ) * Real.pi := by dsimp [θ₂]; ring
    rw [heq, Real.tan_add_nat_mul_pi]
  have htan_pos : 0 < Real.tan θ₁ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ₁_pos (hθ_lt.trans hθ₂_lt)
  have htan_lt : Real.tan θ₁ < Real.tan θ₂ :=
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ₁_pos.le hθ₂_lt hθ_lt
  dsimp only; rw [htan₁, htan₂]
  linarith [mul_lt_mul hlt htan_lt.le htan_pos (hω₁_pos.trans hlt).le]

/-- Existence and uniqueness of the root of `oddBranchPred a b` in
`((m * π) / a, (m * π + π / 2) / a)` for every `m : ℕ` when `0 < a` and `0 < b`. -/
theorem existsUnique_oddBranchPred {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∃! ω, ω ∈ Set.Ioo ((m : ℝ) * Real.pi / a) (((m : ℝ) * Real.pi + Real.pi / 2) / a) ∧
      oddBranchPred a b ω := by
  obtain ⟨ω, hω_mem, hω_pred⟩ := exists_oddBranchPred ha hb m
  refine ⟨ω, ⟨hω_mem, hω_pred⟩, fun ω' ⟨hω'_mem, hω'_pred⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := oddBranch_strictAntiOn (b := b) ha m hω'_mem hω_mem hlt
    rw [oddBranchPred_def] at hω_pred hω'_pred; linarith
  · have := oddBranch_strictAntiOn (b := b) ha m hω_mem hω'_mem hgt
    rw [oddBranchPred_def] at hω_pred hω'_pred; linarith

/-- Existence of a root of `evenBranchPred a b` in `((m * π + π / 2) / a, ((m + 1) * π) / a)` for
every `m : ℕ` when `0 < a` and `0 < b`. -/
theorem exists_evenBranchPred {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∃ ω ∈ Set.Ioo (((m : ℝ) * Real.pi + Real.pi / 2) / a) (((m + 1 : ℕ) : ℝ) * Real.pi / a),
      evenBranchPred a b ω := by
  let lo : ℝ := ((m : ℝ) * Real.pi + Real.pi / 2) / a
  let hi : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / a
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]; refine div_lt_div_of_pos_right ?_ ha; push_cast; linarith [Real.pi_pos]
  have hhi_pos : 0 < hi :=
    div_pos (mul_pos (by exact_mod_cast Nat.succ_pos m) Real.pi_pos) ha
  let g : ℝ → ℝ := fun ω ↦ b * ω * Real.cos (ω * a) + Real.sin (ω * a)
  have hg_lo : g lo = (-1 : ℝ) ^ m := by
    dsimp [g, lo]
    rw [div_mul_cancel₀ _ ha.ne', add_comm ((m : ℝ) * Real.pi) (Real.pi / 2),
      Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hg_hi : g hi = -(b * hi) * (-1 : ℝ) ^ m := by
    dsimp [g, hi]
    rw [div_mul_cancel₀ _ ha.ne', Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, pow_succ]
    ring
  have hzero_mem : (0 : ℝ) ∈ g '' Set.Icc lo hi := by
    rcases neg_one_pow_eq_or ℝ m with hm | hm
    · exact intermediate_value_Icc' hlo_lt_hi.le (by fun_prop : Continuous g).continuousOn
        ⟨by rw [hg_hi, hm]; nlinarith [mul_pos hb hhi_pos], by rw [hg_lo, hm]; norm_num⟩
    · exact intermediate_value_Icc hlo_lt_hi.le (by fun_prop : Continuous g).continuousOn
        ⟨by rw [hg_lo, hm]; norm_num, by rw [hg_hi, hm]; nlinarith [mul_pos hb hhi_pos]⟩
  obtain ⟨ω, hω_mem, hω_root⟩ := hzero_mem
  have hω_Ioo : ω ∈ Set.Ioo lo hi :=
    ⟨lt_of_le_of_ne hω_mem.1 fun h ↦ pow_ne_zero (a := (-1 : ℝ)) m (by norm_num)
      (by rw [← h, hg_lo] at hω_root; exact hω_root),
     lt_of_le_of_ne hω_mem.2 fun h ↦ mul_ne_zero (neg_ne_zero.mpr (mul_pos hb hhi_pos).ne')
       (pow_ne_zero (a := (-1 : ℝ)) m (by norm_num)) (by rw [h, hg_hi] at hω_root; exact hω_root)⟩
  have hω_pos : 0 < ω :=
    (div_pos (by linarith [mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le, Real.pi_div_two_pos])
      ha).trans hω_Ioo.1
  exact ⟨ω, hω_Ioo, (evenBranchPred_iff_cleared hb.ne' hω_pos.ne').mpr hω_root⟩

private lemma evenBranch_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    StrictMonoOn (fun ω ↦ ω + (1 / b) * Real.tan (ω * a))
      (Set.Ioo (((m : ℝ) * Real.pi + Real.pi / 2) / a) (((m + 1 : ℕ) : ℝ) * Real.pi / a)) := by
  intro ω₁ h₁ ω₂ h₂ hlt
  let φ₁ : ℝ := ω₁ * a - ((m + 1 : ℕ) : ℝ) * Real.pi
  let φ₂ : ℝ := ω₂ * a - ((m + 1 : ℕ) : ℝ) * Real.pi
  have hφ₁_gt : -(Real.pi / 2) < φ₁ := by
    have := (div_lt_iff₀ ha).mp h₁.1; dsimp [φ₁]; push_cast; linarith
  have hφ₂_neg : φ₂ < 0 := by have := (lt_div_iff₀ ha).mp h₂.2; dsimp [φ₂]; linarith
  have hφ_lt : φ₁ < φ₂ := by dsimp [φ₁, φ₂]; linarith [mul_lt_mul_of_pos_right hlt ha]
  have htan₁ : Real.tan (ω₁ * a) = Real.tan φ₁ := by
    have heq : ω₁ * a = φ₁ + ((m + 1 : ℕ) : ℝ) * Real.pi := by dsimp [φ₁]; ring
    rw [heq, Real.tan_add_nat_mul_pi]
  have htan₂ : Real.tan (ω₂ * a) = Real.tan φ₂ := by
    have heq : ω₂ * a = φ₂ + ((m + 1 : ℕ) : ℝ) * Real.pi := by dsimp [φ₂]; ring
    rw [heq, Real.tan_add_nat_mul_pi]
  have htan_lt : Real.tan φ₁ < Real.tan φ₂ :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two hφ₁_gt (hφ₂_neg.trans Real.pi_div_two_pos) hφ_lt
  dsimp only; rw [htan₁, htan₂]
  linarith [mul_lt_mul_of_pos_left htan_lt (one_div_pos.mpr hb)]

/-- Existence and uniqueness of the root of `evenBranchPred a b` in
`((m * π + π / 2) / a, ((m + 1) * π) / a)` for every `m : ℕ` when `0 < a` and `0 < b`. -/
theorem existsUnique_evenBranchPred {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∃! ω, ω ∈ Set.Ioo (((m : ℝ) * Real.pi + Real.pi / 2) / a) (((m + 1 : ℕ) : ℝ) * Real.pi / a) ∧
      evenBranchPred a b ω := by
  obtain ⟨ω, hω_mem, hω_pred⟩ := exists_evenBranchPred ha hb m
  refine ⟨ω, ⟨hω_mem, hω_pred⟩, fun ω' ⟨hω'_mem, hω'_pred⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := evenBranch_strictMonoOn ha hb m hω'_mem hω_mem hlt
    rw [evenBranchPred_def] at hω_pred hω'_pred; linarith
  · have := evenBranch_strictMonoOn ha hb m hω_mem hω'_mem hgt
    rw [evenBranchPred_def] at hω_pred hω'_pred; linarith

end BranchEquations

/-! ### 4. One-Dimensional Eigenvalues, Eigenfunctions, and Integral Equations -/

section OneDimEigen

/-- One-dimensional eigenvalue formula `σ * (2 * b / (1 + b ^ 2 * ω ^ 2))`. -/
def expCovEigval1D (σ b ω : ℝ) : ℝ := σ * (2 * b / (1 + b ^ 2 * ω ^ 2))

/-- Unfolding identity for `expCovEigval1D`. -/
theorem expCovEigval1D_def (σ b ω : ℝ) :
    expCovEigval1D σ b ω = σ * (2 * b / (1 + b ^ 2 * ω ^ 2)) :=
  rfl

/-- Positivity of `expCovEigval1D` when `0 < σ` and `0 < b`. -/
theorem expCovEigval1D_pos {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) (ω : ℝ) :
    0 < expCovEigval1D σ b ω := by
  rw [expCovEigval1D_def]
  have hden : 0 < 1 + b ^ 2 * ω ^ 2 := by positivity
  exact mul_pos hσ (div_pos (mul_pos two_pos hb) hden)

/-- Normalized cosine eigenfunction on `[-a, a]` corresponding to the odd-index branch:
`cos (ω * z) / √(a + sin (2 * ω * a) / (2 * ω))`. -/
def expCovEigfunOdd (a ω z : ℝ) : ℝ :=
  Real.cos (ω * z) / Real.sqrt (a + Real.sin (2 * ω * a) / (2 * ω))

/-- Unfolding identity for `expCovEigfunOdd`. -/
theorem expCovEigfunOdd_def (a ω z : ℝ) :
    expCovEigfunOdd a ω z =
      Real.cos (ω * z) / Real.sqrt (a + Real.sin (2 * ω * a) / (2 * ω)) :=
  rfl

/-- Normalized sine eigenfunction on `[-a, a]` corresponding to the even-index branch:
`sin (ω * z) / √(a - sin (2 * ω * a) / (2 * ω))`. -/
def expCovEigfunEven (a ω z : ℝ) : ℝ :=
  Real.sin (ω * z) / Real.sqrt (a - Real.sin (2 * ω * a) / (2 * ω))

/-- Unfolding identity for `expCovEigfunEven`. -/
theorem expCovEigfunEven_def (a ω z : ℝ) :
    expCovEigfunEven a ω z =
      Real.sin (ω * z) / Real.sqrt (a - Real.sin (2 * ω * a) / (2 * ω)) :=
  rfl

/-- Continuity of `expCovEigfunOdd a ω`. -/
theorem continuous_expCovEigfunOdd (a ω : ℝ) : Continuous (expCovEigfunOdd a ω) := by
  change Continuous fun z ↦ Real.cos (ω * z) / Real.sqrt (a + Real.sin (2 * ω * a) / (2 * ω))
  fun_prop

/-- Continuity of `expCovEigfunEven a ω`. -/
theorem continuous_expCovEigfunEven (a ω : ℝ) : Continuous (expCovEigfunEven a ω) := by
  change Continuous fun z ↦ Real.sin (ω * z) / Real.sqrt (a - Real.sin (2 * ω * a) / (2 * ω))
  fun_prop

private lemma abs_sin_div_lt {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    |Real.sin (2 * ω * a) / (2 * ω)| < a := by
  have h2ω : 0 < 2 * ω := mul_pos two_pos hω
  have h2ωa : 2 * ω * a ≠ 0 := (mul_pos h2ω ha).ne'
  calc
    |Real.sin (2 * ω * a) / (2 * ω)|
        = |Real.sin (2 * ω * a)| / |2 * ω| := abs_div _ _
    _ = |Real.sin (2 * ω * a)| / (2 * ω) := by rw [abs_of_pos h2ω]
    _ < |2 * ω * a| / (2 * ω) := div_lt_div_of_pos_right (Real.abs_sin_lt_abs h2ωa) h2ω
    _ = (2 * ω * a) / (2 * ω) := by rw [abs_of_pos (mul_pos h2ω ha)]
    _ = a := mul_div_cancel_left₀ a h2ω.ne'

/-- Positivity of the normalization radicand `a + sin (2 * ω * a) / (2 * ω)`
for `0 < a` and `0 < ω`. -/
theorem add_sin_div_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    0 < a + Real.sin (2 * ω * a) / (2 * ω) := by
  have hlt := (abs_lt.mp (abs_sin_div_lt ha hω)).1
  linarith

/-- Positivity of the normalization radicand `a - sin (2 * ω * a) / (2 * ω)`
for `0 < a` and `0 < ω`. -/
theorem sub_sin_div_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    0 < a - Real.sin (2 * ω * a) / (2 * ω) := by
  have hlt := (abs_lt.mp (abs_sin_div_lt ha hω)).2
  linarith

private lemma hasDerivAt_cos_sq_antideriv (ω z : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * ω * t) / (4 * ω)) (Real.cos (ω * z) ^ 2) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ω * t) / (4 * ω))
      ((Real.cos (2 * ω * z) * (2 * ω)) / (4 * ω)) z := by
    have hin : HasDerivAt (fun t : ℝ ↦ 2 * ω * t) (2 * ω) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * ω)
    exact ((Real.hasDerivAt_sin (2 * ω * z)).comp z hin).div_const (4 * ω)
  convert h1.add h2 using 1
  have hdouble : Real.cos (2 * ω * z) = 2 * Real.cos (ω * z) ^ 2 - 1 := by
    have : 2 * ω * z = 2 * (ω * z) := by ring
    rw [this, Real.cos_two_mul]
  rw [hdouble]
  field_simp [hω]
  ring

private lemma hasDerivAt_sin_sq_antideriv (ω z : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * ω * t) / (4 * ω)) (Real.sin (ω * z) ^ 2) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ω * t) / (4 * ω))
      ((Real.cos (2 * ω * z) * (2 * ω)) / (4 * ω)) z := by
    have hin : HasDerivAt (fun t : ℝ ↦ 2 * ω * t) (2 * ω) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * ω)
    exact ((Real.hasDerivAt_sin (2 * ω * z)).comp z hin).div_const (4 * ω)
  convert h1.sub h2 using 1
  have hdouble : Real.cos (2 * ω * z) = 1 - 2 * Real.sin (ω * z) ^ 2 := by
    have : 2 * ω * z = 2 * (ω * z) := by ring
    rw [this, Real.cos_two_mul']
    have hpy := Real.sin_sq_add_cos_sq (ω * z)
    linarith
  rw [hdouble]
  field_simp [hω]
  ring

/-- Unit $L^2([-a, a])$ normalization of `expCovEigfunOdd`. -/
theorem integral_expCovEigfunOdd_sq {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    ∫ z in (-a)..a, expCovEigfunOdd a ω z ^ 2 = 1 := by
  let c : ℝ := a + Real.sin (2 * ω * a) / (2 * ω)
  have hc_pos : 0 < c := add_sin_div_pos ha hω
  have hcos_int : ∫ z in (-a)..a, Real.cos (ω * z) ^ 2 = c := by
    have hderiv : ∀ z ∈ uIcc (-a) a,
        HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * ω * t) / (4 * ω))
          (Real.cos (ω * z) ^ 2) z :=
      fun z _ ↦ hasDerivAt_cos_sq_antideriv ω z hω.ne'
    have hint : IntervalIntegrable (fun z ↦ Real.cos (ω * z) ^ 2) volume (-a) a :=
      (by fun_prop : Continuous fun z ↦ Real.cos (ω * z) ^ 2).intervalIntegrable (-a) a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hneg : 2 * ω * (-a) = -(2 * ω * a) := by ring
    rw [hneg, Real.sin_neg]
    dsimp [c]
    ring
  calc
    ∫ z in (-a)..a, expCovEigfunOdd a ω z ^ 2
        = ∫ z in (-a)..a, (1 / c) * Real.cos (ω * z) ^ 2 := by
          refine intervalIntegral.integral_congr fun z _ ↦ ?_
          rw [expCovEigfunOdd_def, div_pow, Real.sq_sqrt hc_pos.le]
          ring
    _ = (1 / c) * ∫ z in (-a)..a, Real.cos (ω * z) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
    _ = (1 / c) * c := by rw [hcos_int]
    _ = 1 := one_div_mul_cancel hc_pos.ne'

/-- Unit $L^2([-a, a])$ normalization of `expCovEigfunEven`. -/
theorem integral_expCovEigfunEven_sq {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    ∫ z in (-a)..a, expCovEigfunEven a ω z ^ 2 = 1 := by
  let c : ℝ := a - Real.sin (2 * ω * a) / (2 * ω)
  have hc_pos : 0 < c := sub_sin_div_pos ha hω
  have hsin_int : ∫ z in (-a)..a, Real.sin (ω * z) ^ 2 = c := by
    have hderiv : ∀ z ∈ uIcc (-a) a,
        HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * ω * t) / (4 * ω))
          (Real.sin (ω * z) ^ 2) z :=
      fun z _ ↦ hasDerivAt_sin_sq_antideriv ω z hω.ne'
    have hint : IntervalIntegrable (fun z ↦ Real.sin (ω * z) ^ 2) volume (-a) a :=
      (by fun_prop : Continuous fun z ↦ Real.sin (ω * z) ^ 2).intervalIntegrable (-a) a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hneg : 2 * ω * (-a) = -(2 * ω * a) := by ring
    rw [hneg, Real.sin_neg]
    dsimp [c]
    ring
  calc
    ∫ z in (-a)..a, expCovEigfunEven a ω z ^ 2
        = ∫ z in (-a)..a, (1 / c) * Real.sin (ω * z) ^ 2 := by
          refine intervalIntegral.integral_congr fun z _ ↦ ?_
          rw [expCovEigfunEven_def, div_pow, Real.sq_sqrt hc_pos.le]
          ring
    _ = (1 / c) * ∫ z in (-a)..a, Real.sin (ω * z) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
    _ = (1 / c) * c := by rw [hsin_int]
    _ = 1 := one_div_mul_cancel hc_pos.ne'

/-- Odd-branch and even-branch eigenfunctions are orthogonal on `[-a, a]` by parity. -/
theorem integral_expCovEigfunOdd_mul_even (a ω₁ ω₂ : ℝ) :
    ∫ z in (-a)..a, expCovEigfunOdd a ω₁ z * expCovEigfunEven a ω₂ z = 0 := by
  let F : ℝ → ℝ := fun z ↦ expCovEigfunOdd a ω₁ z * expCovEigfunEven a ω₂ z
  have hodd : ∀ z, F (-z) = -F z := fun z ↦ by
    dsimp [F]
    simp only [expCovEigfunOdd_def, expCovEigfunEven_def, mul_neg, Real.cos_neg, Real.sin_neg]
    ring
  have hneg : (∫ z in (-a)..a, F (-z)) = ∫ z in (-a)..a, F z := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hneg' : (∫ z in (-a)..a, F (-z)) = -(∫ z in (-a)..a, F z) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  change ∫ z in (-a)..a, F z = 0
  linarith

private lemma hasDerivAt_cos_mul_cos_antideriv (ω₁ ω₂ z : ℝ) (hsub : ω₁ - ω₂ ≠ 0)
    (hadd : ω₁ + ω₂ ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ Real.sin ((ω₁ - ω₂) * t) / (2 * (ω₁ - ω₂)) +
        Real.sin ((ω₁ + ω₂) * t) / (2 * (ω₁ + ω₂)))
      (Real.cos (ω₁ * z) * Real.cos (ω₂ * z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin ((ω₁ - ω₂) * t) / (2 * (ω₁ - ω₂)))
      ((Real.cos ((ω₁ - ω₂) * z) * (ω₁ - ω₂)) / (2 * (ω₁ - ω₂))) z := by
    simpa using (((hasDerivAt_id z).const_mul (ω₁ - ω₂)).sin).div_const (2 * (ω₁ - ω₂))
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((ω₁ + ω₂) * t) / (2 * (ω₁ + ω₂)))
      ((Real.cos ((ω₁ + ω₂) * z) * (ω₁ + ω₂)) / (2 * (ω₁ + ω₂))) z := by
    simpa using (((hasDerivAt_id z).const_mul (ω₁ + ω₂)).sin).div_const (2 * (ω₁ + ω₂))
  convert h1.add h2 using 1
  have h1' : (ω₁ - ω₂) * z = ω₁ * z - ω₂ * z := by ring
  have h2' : (ω₁ + ω₂) * z = ω₁ * z + ω₂ * z := by ring
  rw [h1', h2', Real.cos_sub, Real.cos_add]
  field_simp [hsub, hadd]; ring

private lemma hasDerivAt_sin_mul_sin_antideriv (ω₁ ω₂ z : ℝ) (hsub : ω₁ - ω₂ ≠ 0)
    (hadd : ω₁ + ω₂ ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ Real.sin ((ω₁ - ω₂) * t) / (2 * (ω₁ - ω₂)) -
        Real.sin ((ω₁ + ω₂) * t) / (2 * (ω₁ + ω₂)))
      (Real.sin (ω₁ * z) * Real.sin (ω₂ * z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin ((ω₁ - ω₂) * t) / (2 * (ω₁ - ω₂)))
      ((Real.cos ((ω₁ - ω₂) * z) * (ω₁ - ω₂)) / (2 * (ω₁ - ω₂))) z := by
    simpa using (((hasDerivAt_id z).const_mul (ω₁ - ω₂)).sin).div_const (2 * (ω₁ - ω₂))
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((ω₁ + ω₂) * t) / (2 * (ω₁ + ω₂)))
      ((Real.cos ((ω₁ + ω₂) * z) * (ω₁ + ω₂)) / (2 * (ω₁ + ω₂))) z := by
    simpa using (((hasDerivAt_id z).const_mul (ω₁ + ω₂)).sin).div_const (2 * (ω₁ + ω₂))
  convert h1.sub h2 using 1
  have h1' : (ω₁ - ω₂) * z = ω₁ * z - ω₂ * z := by ring
  have h2' : (ω₁ + ω₂) * z = ω₁ * z + ω₂ * z := by ring
  rw [h1', h2', Real.cos_sub, Real.cos_add]
  field_simp [hsub, hadd]; ring

/-- Distinct positive roots of `oddBranchPred a b` yield orthogonal eigenfunctions on `[-a, a]`. -/
theorem integral_expCovEigfunOdd_mul_odd_of_ne {a b ω₁ ω₂ : ℝ} (hb : 0 < b)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂)
    (hbr₁ : oddBranchPred a b ω₁) (hbr₂ : oddBranchPred a b ω₂) :
    ∫ z in (-a)..a, expCovEigfunOdd a ω₁ z * expCovEigfunOdd a ω₂ z = 0 := by
  have hsub : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  have hadd : ω₁ + ω₂ ≠ 0 := (add_pos hω₁ hω₂).ne'
  have hc₁ : Real.cos (ω₁ * a) = b * ω₁ * Real.sin (ω₁ * a) :=
    (oddBranchPred_iff_cleared hb.ne' hω₁.ne').mp hbr₁
  have hc₂ : Real.cos (ω₂ * a) = b * ω₂ * Real.sin (ω₂ * a) :=
    (oddBranchPred_iff_cleared hb.ne' hω₂.ne').mp hbr₂
  have hcos_int : ∫ z in (-a)..a, Real.cos (ω₁ * z) * Real.cos (ω₂ * z) = 0 := by
    have hint : IntervalIntegrable (fun z ↦ Real.cos (ω₁ * z) * Real.cos (ω₂ * z)) volume (-a) a :=
      (by fun_prop : Continuous fun z ↦ Real.cos (ω₁ * z) * Real.cos (ω₂ * z)).intervalIntegrable
        (-a) a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_cos_mul_cos_antideriv ω₁ ω₂ z hsub hadd) hint]
    have hneg1 : (ω₁ - ω₂) * (-a) = -((ω₁ - ω₂) * a) := by ring
    have hneg2 : (ω₁ + ω₂) * (-a) = -((ω₁ + ω₂) * a) := by ring
    have ha1 : (ω₁ - ω₂) * a = ω₁ * a - ω₂ * a := by ring
    have ha2 : (ω₁ + ω₂) * a = ω₁ * a + ω₂ * a := by ring
    rw [hneg1, hneg2, Real.sin_neg, Real.sin_neg, ha1, ha2, Real.sin_sub, Real.sin_add, hc₁, hc₂]
    field_simp [hsub, hadd]; ring
  let d : ℝ := (Real.sqrt (a + Real.sin (2 * ω₁ * a) / (2 * ω₁)) *
      Real.sqrt (a + Real.sin (2 * ω₂ * a) / (2 * ω₂)))⁻¹
  calc
    ∫ z in (-a)..a, expCovEigfunOdd a ω₁ z * expCovEigfunOdd a ω₂ z
        = ∫ z in (-a)..a, d * (Real.cos (ω₁ * z) * Real.cos (ω₂ * z)) :=
          intervalIntegral.integral_congr fun z _ ↦ by simp only [expCovEigfunOdd_def, d]; ring
    _ = d * ∫ z in (-a)..a, Real.cos (ω₁ * z) * Real.cos (ω₂ * z) :=
          intervalIntegral.integral_const_mul _ _
    _ = 0 := by rw [hcos_int, mul_zero]

/-- Distinct positive roots of `evenBranchPred a b` yield orthogonal eigenfunctions on `[-a, a]`. -/
theorem integral_expCovEigfunEven_mul_even_of_ne {a b ω₁ ω₂ : ℝ} (hb : 0 < b)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂)
    (hbr₁ : evenBranchPred a b ω₁) (hbr₂ : evenBranchPred a b ω₂) :
    ∫ z in (-a)..a, expCovEigfunEven a ω₁ z * expCovEigfunEven a ω₂ z = 0 := by
  have hsub : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  have hadd : ω₁ + ω₂ ≠ 0 := (add_pos hω₁ hω₂).ne'
  have hs₁ : Real.sin (ω₁ * a) = -(b * ω₁ * Real.cos (ω₁ * a)) :=
    eq_neg_of_add_eq_zero_right ((evenBranchPred_iff_cleared hb.ne' hω₁.ne').mp hbr₁)
  have hs₂ : Real.sin (ω₂ * a) = -(b * ω₂ * Real.cos (ω₂ * a)) :=
    eq_neg_of_add_eq_zero_right ((evenBranchPred_iff_cleared hb.ne' hω₂.ne').mp hbr₂)
  have hsin_int : ∫ z in (-a)..a, Real.sin (ω₁ * z) * Real.sin (ω₂ * z) = 0 := by
    have hint : IntervalIntegrable (fun z ↦ Real.sin (ω₁ * z) * Real.sin (ω₂ * z)) volume (-a) a :=
      (by fun_prop : Continuous fun z ↦ Real.sin (ω₁ * z) * Real.sin (ω₂ * z)).intervalIntegrable
        (-a) a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_sin_mul_sin_antideriv ω₁ ω₂ z hsub hadd) hint]
    have hneg1 : (ω₁ - ω₂) * (-a) = -((ω₁ - ω₂) * a) := by ring
    have hneg2 : (ω₁ + ω₂) * (-a) = -((ω₁ + ω₂) * a) := by ring
    have ha1 : (ω₁ - ω₂) * a = ω₁ * a - ω₂ * a := by ring
    have ha2 : (ω₁ + ω₂) * a = ω₁ * a + ω₂ * a := by ring
    rw [hneg1, hneg2, Real.sin_neg, Real.sin_neg, ha1, ha2, Real.sin_sub, Real.sin_add, hs₁, hs₂]
    field_simp [hsub, hadd]; ring
  let d : ℝ := (Real.sqrt (a - Real.sin (2 * ω₁ * a) / (2 * ω₁)) *
      Real.sqrt (a - Real.sin (2 * ω₂ * a) / (2 * ω₂)))⁻¹
  calc
    ∫ z in (-a)..a, expCovEigfunEven a ω₁ z * expCovEigfunEven a ω₂ z
        = ∫ z in (-a)..a, d * (Real.sin (ω₁ * z) * Real.sin (ω₂ * z)) :=
          intervalIntegral.integral_congr fun z _ ↦ by simp only [expCovEigfunEven_def, d]; ring
    _ = d * ∫ z in (-a)..a, Real.sin (ω₁ * z) * Real.sin (ω₂ * z) :=
          intervalIntegral.integral_const_mul _ _
    _ = 0 := by rw [hsin_int, mul_zero]

private lemma hasDerivAt_exp_div_mul_cos {b ω : ℝ} (hb : b ≠ 0) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (b / (1 + b ^ 2 * ω ^ 2)) * Real.exp (t / b) *
        (Real.cos (ω * t) + b * ω * Real.sin (ω * t)))
      (Real.exp (y / b) * Real.cos (ω * y)) y := by
  have hωy : HasDerivAt (fun t : ℝ ↦ ω * t) ω y := by simpa using (hasDerivAt_id y).const_mul ω
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / b)) (Real.exp (y / b) * (1 / b)) y :=
    ((hasDerivAt_id y).div_const b).exp
  have htrig : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t) + b * ω * Real.sin (ω * t))
      (-Real.sin (ω * y) * ω + b * ω * (Real.cos (ω * y) * ω)) y :=
    HasDerivAt.add (f := fun t ↦ Real.cos (ω * t)) (g := fun t ↦ b * ω * Real.sin (ω * t))
      hωy.cos (hωy.sin.const_mul (b * ω))
  have hden : 1 + b ^ 2 * ω ^ 2 ≠ 0 := by positivity
  convert (hexp.const_mul (b / (1 + b ^ 2 * ω ^ 2))).mul htrig using 1
  field_simp [hb, hden]; ring

private lemma hasDerivAt_exp_neg_div_mul_cos {b ω : ℝ} (hb : b ≠ 0) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (b / (1 + b ^ 2 * ω ^ 2)) * Real.exp (-t / b) *
        (-Real.cos (ω * t) + b * ω * Real.sin (ω * t)))
      (Real.exp (-y / b) * Real.cos (ω * y)) y := by
  have hωy : HasDerivAt (fun t : ℝ ↦ ω * t) ω y := by simpa using (hasDerivAt_id y).const_mul ω
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / b)) (Real.exp (-y / b) * (-1 / b)) y :=
    ((hasDerivAt_id y).neg.div_const b).exp
  have htrig : HasDerivAt (fun t : ℝ ↦ -Real.cos (ω * t) + b * ω * Real.sin (ω * t))
      (-(-Real.sin (ω * y) * ω) + b * ω * (Real.cos (ω * y) * ω)) y :=
    HasDerivAt.add (f := fun t ↦ -Real.cos (ω * t)) (g := fun t ↦ b * ω * Real.sin (ω * t))
      (HasDerivAt.neg (f := fun t ↦ Real.cos (ω * t)) hωy.cos) (hωy.sin.const_mul (b * ω))
  have hden : 1 + b ^ 2 * ω ^ 2 ≠ 0 := by positivity
  convert (hexp.const_mul (b / (1 + b ^ 2 * ω ^ 2))).mul htrig using 1
  field_simp [hb, hden]; ring

private lemma hasDerivAt_exp_div_mul_sin {b ω : ℝ} (hb : b ≠ 0) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (b / (1 + b ^ 2 * ω ^ 2)) * Real.exp (t / b) *
        (Real.sin (ω * t) - b * ω * Real.cos (ω * t)))
      (Real.exp (y / b) * Real.sin (ω * y)) y := by
  have hωy : HasDerivAt (fun t : ℝ ↦ ω * t) ω y := by simpa using (hasDerivAt_id y).const_mul ω
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / b)) (Real.exp (y / b) * (1 / b)) y :=
    ((hasDerivAt_id y).div_const b).exp
  have htrig : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t) - b * ω * Real.cos (ω * t))
      (Real.cos (ω * y) * ω - b * ω * (-Real.sin (ω * y) * ω)) y :=
    HasDerivAt.sub (f := fun t ↦ Real.sin (ω * t)) (g := fun t ↦ b * ω * Real.cos (ω * t))
      hωy.sin (hωy.cos.const_mul (b * ω))
  have hden : 1 + b ^ 2 * ω ^ 2 ≠ 0 := by positivity
  convert (hexp.const_mul (b / (1 + b ^ 2 * ω ^ 2))).mul htrig using 1
  field_simp [hb, hden]; ring

private lemma hasDerivAt_exp_neg_div_mul_sin {b ω : ℝ} (hb : b ≠ 0) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (b / (1 + b ^ 2 * ω ^ 2)) * Real.exp (-t / b) *
        (-Real.sin (ω * t) - b * ω * Real.cos (ω * t)))
      (Real.exp (-y / b) * Real.sin (ω * y)) y := by
  have hωy : HasDerivAt (fun t : ℝ ↦ ω * t) ω y := by simpa using (hasDerivAt_id y).const_mul ω
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / b)) (Real.exp (-y / b) * (-1 / b)) y :=
    ((hasDerivAt_id y).neg.div_const b).exp
  have htrig : HasDerivAt (fun t : ℝ ↦ -Real.sin (ω * t) - b * ω * Real.cos (ω * t))
      (-(Real.cos (ω * y) * ω) - b * ω * (-Real.sin (ω * y) * ω)) y :=
    HasDerivAt.sub (f := fun t ↦ -Real.sin (ω * t)) (g := fun t ↦ b * ω * Real.cos (ω * t))
      (HasDerivAt.neg (f := fun t ↦ Real.sin (ω * t)) hωy.sin) (hωy.cos.const_mul (b * ω))
  have hden : 1 + b ^ 2 * ω ^ 2 ≠ 0 := by positivity
  convert (hexp.const_mul (b / (1 + b ^ 2 * ω ^ 2))).mul htrig using 1
  field_simp [hb, hden]; ring

private lemma integral_exp_abs_split {a b c x : ℝ} (hx : x ∈ Set.Icc a b) (φ : ℝ → ℝ)
    (hφ : Continuous φ) :
    ∫ y in a..b, Real.exp (-|x - y| / c) * φ y =
      Real.exp (-x / c) * (∫ y in a..x, Real.exp (y / c) * φ y) +
        Real.exp (x / c) * (∫ y in x..b, Real.exp (-y / c) * φ y) := by
  have hint1 : IntervalIntegrable (fun y ↦ Real.exp (-|x - y| / c) * φ y) volume a x :=
    (by fun_prop : Continuous fun y ↦ Real.exp (-|x - y| / c) * φ y).intervalIntegrable a x
  have hint2 : IntervalIntegrable (fun y ↦ Real.exp (-|x - y| / c) * φ y) volume x b :=
    (by fun_prop : Continuous fun y ↦ Real.exp (-|x - y| / c) * φ y).intervalIntegrable x b
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft :
      ∫ y in a..x, Real.exp (-|x - y| / c) * φ y =
        Real.exp (-x / c) * ∫ y in a..x, Real.exp (y / c) * φ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have hexp : Real.exp (-(x - y) / c) = Real.exp (-x / c) * Real.exp (y / c) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hright :
      ∫ y in x..b, Real.exp (-|x - y| / c) * φ y =
        Real.exp (x / c) * ∫ y in x..b, Real.exp (-y / c) * φ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]
    have hexp : Real.exp (-(-(x - y)) / c) = Real.exp (x / c) * Real.exp (-y / c) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hleft, hright]

/-- Odd-branch Fredholm integral eigenvalue equation for the 1D exponential covariance kernel on
`[-a, a]`. -/
theorem integral_expCov1D_mul_expCovEigfunOdd {σ a b ω : ℝ} (hb : 0 < b)
    (hω : 0 < ω) (hbr : oddBranchPred a b ω) {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    ∫ y in (-a)..a, expCov1D σ b x y * expCovEigfunOdd a ω y =
      expCovEigval1D σ b ω * expCovEigfunOdd a ω x := by
  have hcleared : Real.cos (ω * a) = b * ω * Real.sin (ω * a) :=
    (oddBranchPred_iff_cleared hb.ne' hω.ne').mp hbr
  have hcos_int :
      ∫ y in (-a)..a, Real.exp (-|x - y| / b) * Real.cos (ω * y) =
        (2 * b / (1 + b ^ 2 * ω ^ 2)) * Real.cos (ω * x) := by
    rw [integral_exp_abs_split (c := b) hx (fun y ↦ Real.cos (ω * y)) (by fun_prop),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_exp_div_mul_cos hb.ne' y)
        ((by fun_prop : Continuous fun y ↦ Real.exp (y / b) * Real.cos (ω * y)).intervalIntegrable
          (-a) x),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_exp_neg_div_mul_cos hb.ne' y)
        ((by fun_prop : Continuous fun y ↦ Real.exp (-y / b) * Real.cos (ω * y)).intervalIntegrable
          x a)]
    have hneg : ω * (-a) = -(ω * a) := by ring
    rw [hneg, Real.cos_neg, Real.sin_neg, hcleared]
    have hc1 : Real.exp (-x / b) * Real.exp (x / b) = 1 := by
      rw [← Real.exp_add, show -x / b + x / b = 0 by ring, Real.exp_zero]
    calc _
        = b / (1 + b ^ 2 * ω ^ 2) * (Real.exp (-x / b) * Real.exp (x / b)) *
            (Real.cos (ω * x) + b * ω * Real.sin (ω * x)) -
          b / (1 + b ^ 2 * ω ^ 2) * (Real.exp (-x / b) * Real.exp (x / b)) *
            (-Real.cos (ω * x) + b * ω * Real.sin (ω * x)) := by ring
      _ = (2 * b / (1 + b ^ 2 * ω ^ 2)) * Real.cos (ω * x) := by rw [hc1]; ring
  let d : ℝ := σ / Real.sqrt (a + Real.sin (2 * ω * a) / (2 * ω))
  calc
    ∫ y in (-a)..a, expCov1D σ b x y * expCovEigfunOdd a ω y
        = ∫ y in (-a)..a, d * (Real.exp (-|x - y| / b) * Real.cos (ω * y)) :=
          intervalIntegral.integral_congr fun y _ ↦ by
            simp only [expCov1D_def, expCovEigfunOdd_def, d]; ring
    _ = d * ∫ y in (-a)..a, Real.exp (-|x - y| / b) * Real.cos (ω * y) :=
          intervalIntegral.integral_const_mul _ _
    _ = d * ((2 * b / (1 + b ^ 2 * ω ^ 2)) * Real.cos (ω * x)) := by rw [hcos_int]
    _ = expCovEigval1D σ b ω * expCovEigfunOdd a ω x := by
          simp only [expCovEigval1D_def, expCovEigfunOdd_def, d]; ring

/-- Even-branch Fredholm integral eigenvalue equation for the 1D exponential covariance kernel on
`[-a, a]`. -/
theorem integral_expCov1D_mul_expCovEigfunEven {σ a b ω : ℝ} (hb : 0 < b)
    (hω : 0 < ω) (hbr : evenBranchPred a b ω) {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    ∫ y in (-a)..a, expCov1D σ b x y * expCovEigfunEven a ω y =
      expCovEigval1D σ b ω * expCovEigfunEven a ω x := by
  have hsin_eq : Real.sin (ω * a) = -(b * ω * Real.cos (ω * a)) :=
    eq_neg_of_add_eq_zero_right ((evenBranchPred_iff_cleared hb.ne' hω.ne').mp hbr)
  have hsin_int :
      ∫ y in (-a)..a, Real.exp (-|x - y| / b) * Real.sin (ω * y) =
        (2 * b / (1 + b ^ 2 * ω ^ 2)) * Real.sin (ω * x) := by
    rw [integral_exp_abs_split (c := b) hx (fun y ↦ Real.sin (ω * y)) (by fun_prop),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_exp_div_mul_sin hb.ne' y)
        ((by fun_prop : Continuous fun y ↦ Real.exp (y / b) * Real.sin (ω * y)).intervalIntegrable
          (-a) x),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_exp_neg_div_mul_sin hb.ne' y)
        ((by fun_prop : Continuous fun y ↦ Real.exp (-y / b) * Real.sin (ω * y)).intervalIntegrable
          x a)]
    have hneg : ω * (-a) = -(ω * a) := by ring
    rw [hneg, Real.sin_neg, Real.cos_neg, hsin_eq]
    have hc1 : Real.exp (-x / b) * Real.exp (x / b) = 1 := by
      rw [← Real.exp_add, show -x / b + x / b = 0 by ring, Real.exp_zero]
    calc _
        = b / (1 + b ^ 2 * ω ^ 2) * (Real.exp (-x / b) * Real.exp (x / b)) *
            (Real.sin (ω * x) - b * ω * Real.cos (ω * x)) -
          b / (1 + b ^ 2 * ω ^ 2) * (Real.exp (-x / b) * Real.exp (x / b)) *
            (-Real.sin (ω * x) - b * ω * Real.cos (ω * x)) := by ring
      _ = (2 * b / (1 + b ^ 2 * ω ^ 2)) * Real.sin (ω * x) := by rw [hc1]; ring
  let d : ℝ := σ / Real.sqrt (a - Real.sin (2 * ω * a) / (2 * ω))
  calc
    ∫ y in (-a)..a, expCov1D σ b x y * expCovEigfunEven a ω y
        = ∫ y in (-a)..a, d * (Real.exp (-|x - y| / b) * Real.sin (ω * y)) :=
          intervalIntegral.integral_congr fun y _ ↦ by
            simp only [expCov1D_def, expCovEigfunEven_def, d]; ring
    _ = d * ∫ y in (-a)..a, Real.exp (-|x - y| / b) * Real.sin (ω * y) :=
          intervalIntegral.integral_const_mul _ _
    _ = d * ((2 * b / (1 + b ^ 2 * ω ^ 2)) * Real.sin (ω * x)) := by rw [hsin_int]
    _ = expCovEigval1D σ b ω * expCovEigfunEven a ω x := by
          simp only [expCovEigval1D_def, expCovEigfunEven_def, d]; ring

end OneDimEigen

/-! ### 5. Two-Dimensional Tensor-Product Eigenpair Theorem -/

section TwoDimTensor

private lemma setIntegral_Icc_eq_intervalIntegral {a : ℝ} (ha : 0 ≤ a) (φ : ℝ → ℝ) :
    ∫ y in Set.Icc (-a) a, φ y = ∫ y in (-a)..a, φ y := by
  have hle : -a ≤ a := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle]

/-- Two-dimensional tensor-product eigenpair theorem: if `g` and `h` are continuous on `[-a, a]`
and solve the 1D integral eigenvalue equations for `expCov1D σ bX` and `expCov1D σ bY` with
eigenvalues `lamX` and `lamY`, then `fun p ↦ g p.1 * h p.2` solves the 2D integral eigenvalue
equation for `expCov2D σ bX bY` on `[-a, a] × [-a, a]` with eigenvalue `lamX * lamY`. -/
theorem integral_expCov2D_tensor_mul {σ bX bY a lamX lamY : ℝ} (ha : 0 ≤ a)
    {g h : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc (-a) a))
    (hh_cont : ContinuousOn h (Set.Icc (-a) a))
    (hg_eig : ∀ x ∈ Set.Icc (-a) a, ∫ y in (-a)..a, expCov1D σ bX x y * g y = lamX * g x)
    (hh_eig : ∀ y ∈ Set.Icc (-a) a, ∫ z in (-a)..a, expCov1D σ bY y z * h z = lamY * h y)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-a) a) :
    ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
      expCov2D σ bX bY p q * (g q.1 * h q.2) = (lamX * lamY) * (g p.1 * h p.2) := by
  let S : Set ℝ := Set.Icc (-a) a
  let F₁ : ℝ → ℝ := fun y₁ ↦ expCov1D σ bX p.1 y₁ * g y₁
  let F₂ : ℝ → ℝ := fun y₂ ↦ expCov1D σ bY p.2 y₂ * h y₂
  have hF₁_cont : ContinuousOn F₁ S :=
    ((continuous_expCov1D σ bX).comp (Continuous.prodMk_right p.1)).continuousOn.mul hg_cont
  have hF₂_cont : ContinuousOn F₂ S :=
    ((continuous_expCov1D σ bY).comp (Continuous.prodMk_right p.2)).continuousOn.mul hh_cont
  have hprod_int :
      Integrable (fun q : ℝ × ℝ ↦ F₁ q.1 * F₂ q.2)
        ((volume.restrict S).prod (volume.restrict S)) :=
    hF₁_cont.integrableOn_Icc.integrable.mul_prod hF₂_cont.integrableOn_Icc.integrable
  have hrew :
      (fun q : ℝ × ℝ ↦ expCov2D σ bX bY p q * (g q.1 * h q.2)) =
        fun q : ℝ × ℝ ↦ F₁ q.1 * F₂ q.2 := by
    ext q; rw [expCov2D_eq_mul_expCov1D]; dsimp [F₁, F₂]; ring
  rw [hrew, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict S S,
    MeasureTheory.integral_prod _ hprod_int]
  have hinner :
      (fun q₁ : ℝ ↦ ∫ q₂ : ℝ, F₁ q₁ * F₂ q₂ ∂volume.restrict S) =
        fun q₁ : ℝ ↦ F₁ q₁ * (∫ q₂ : ℝ, F₂ q₂ ∂volume.restrict S) :=
    funext fun q₁ ↦ MeasureTheory.integral_const_mul _ _
  rw [hinner, MeasureTheory.integral_mul_const,
    setIntegral_Icc_eq_intervalIntegral ha F₁, setIntegral_Icc_eq_intervalIntegral ha F₂,
    hg_eig p.1 hp.1, hh_eig p.2 hp.2]
  ring

/-- Unit $L^2([-a, a] \times [-a, a])$ normalization of the tensor product `fun p ↦ g p.1 * h p.2`
from unit $L^2([-a, a])$ normalizations of `g` and `h`. -/
theorem integral_tensor_sq_eq_one {a : ℝ} (ha : 0 ≤ a) {g h : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-a) a))
    (hh_cont : ContinuousOn h (Set.Icc (-a) a))
    (hg_sq : ∫ x in (-a)..a, g x ^ 2 = 1)
    (hh_sq : ∫ y in (-a)..a, h y ^ 2 = 1) :
    ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, (g q.1 * h q.2) ^ 2 = 1 := by
  let S : Set ℝ := Set.Icc (-a) a
  have hprod_int :
      Integrable (fun q : ℝ × ℝ ↦ g q.1 ^ 2 * h q.2 ^ 2)
        ((volume.restrict S).prod (volume.restrict S)) :=
    (hg_cont.pow 2).integrableOn_Icc.integrable.mul_prod
      (hh_cont.pow 2).integrableOn_Icc.integrable
  have hrew : (fun q : ℝ × ℝ ↦ (g q.1 * h q.2) ^ 2) = fun q : ℝ × ℝ ↦ g q.1 ^ 2 * h q.2 ^ 2 := by
    ext q; ring
  rw [hrew, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict S S,
    MeasureTheory.integral_prod _ hprod_int]
  have hinner :
      (fun q₁ : ℝ ↦ ∫ q₂ : ℝ, g q₁ ^ 2 * h q₂ ^ 2 ∂volume.restrict S) =
        fun q₁ : ℝ ↦ g q₁ ^ 2 * (∫ q₂ : ℝ, h q₂ ^ 2 ∂volume.restrict S) :=
    funext fun q₁ ↦ MeasureTheory.integral_const_mul _ _
  rw [hinner, MeasureTheory.integral_mul_const,
    setIntegral_Icc_eq_intervalIntegral ha (fun x ↦ g x ^ 2),
    setIntegral_Icc_eq_intervalIntegral ha (fun y ↦ h y ^ 2), hg_sq, hh_sq, one_mul]

/-- Concrete 2D tensor-product eigenpair specialization for odd-odd modes of `expCov2D σ b b`. -/
theorem expCov2D_eigenpair_odd_odd {σ a b ω₁ ω₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hbr₁ : oddBranchPred a b ω₁) (hbr₂ : oddBranchPred a b ω₂) :
    (∀ p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        expCov2D σ b b p q * (expCovEigfunOdd a ω₁ q.1 * expCovEigfunOdd a ω₂ q.2) =
        (expCovEigval1D σ b ω₁ * expCovEigval1D σ b ω₂) *
          (expCovEigfunOdd a ω₁ p.1 * expCovEigfunOdd a ω₂ p.2)) ∧
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        (expCovEigfunOdd a ω₁ q.1 * expCovEigfunOdd a ω₂ q.2) ^ 2 = 1 :=
  ⟨fun _ hp ↦ integral_expCov2D_tensor_mul ha.le
    (continuous_expCovEigfunOdd a ω₁).continuousOn (continuous_expCovEigfunOdd a ω₂).continuousOn
    (fun _ hx ↦ integral_expCov1D_mul_expCovEigfunOdd hb hω₁ hbr₁ hx)
    (fun _ hy ↦ integral_expCov1D_mul_expCovEigfunOdd hb hω₂ hbr₂ hy) hp,
   integral_tensor_sq_eq_one ha.le
    (continuous_expCovEigfunOdd a ω₁).continuousOn (continuous_expCovEigfunOdd a ω₂).continuousOn
    (integral_expCovEigfunOdd_sq ha hω₁) (integral_expCovEigfunOdd_sq ha hω₂)⟩

/-- Concrete 2D tensor-product eigenpair specialization for odd-even modes of `expCov2D σ b b`. -/
theorem expCov2D_eigenpair_odd_even {σ a b ω₁ ω₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hbr₁ : oddBranchPred a b ω₁) (hbr₂ : evenBranchPred a b ω₂) :
    (∀ p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        expCov2D σ b b p q * (expCovEigfunOdd a ω₁ q.1 * expCovEigfunEven a ω₂ q.2) =
        (expCovEigval1D σ b ω₁ * expCovEigval1D σ b ω₂) *
          (expCovEigfunOdd a ω₁ p.1 * expCovEigfunEven a ω₂ p.2)) ∧
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        (expCovEigfunOdd a ω₁ q.1 * expCovEigfunEven a ω₂ q.2) ^ 2 = 1 :=
  ⟨fun _ hp ↦ integral_expCov2D_tensor_mul ha.le
    (continuous_expCovEigfunOdd a ω₁).continuousOn (continuous_expCovEigfunEven a ω₂).continuousOn
    (fun _ hx ↦ integral_expCov1D_mul_expCovEigfunOdd hb hω₁ hbr₁ hx)
    (fun _ hy ↦ integral_expCov1D_mul_expCovEigfunEven hb hω₂ hbr₂ hy) hp,
   integral_tensor_sq_eq_one ha.le
    (continuous_expCovEigfunOdd a ω₁).continuousOn (continuous_expCovEigfunEven a ω₂).continuousOn
    (integral_expCovEigfunOdd_sq ha hω₁) (integral_expCovEigfunEven_sq ha hω₂)⟩

/-- Concrete 2D tensor-product eigenpair specialization for even-odd modes of `expCov2D σ b b`. -/
theorem expCov2D_eigenpair_even_odd {σ a b ω₁ ω₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hbr₁ : evenBranchPred a b ω₁) (hbr₂ : oddBranchPred a b ω₂) :
    (∀ p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        expCov2D σ b b p q * (expCovEigfunEven a ω₁ q.1 * expCovEigfunOdd a ω₂ q.2) =
        (expCovEigval1D σ b ω₁ * expCovEigval1D σ b ω₂) *
          (expCovEigfunEven a ω₁ p.1 * expCovEigfunOdd a ω₂ p.2)) ∧
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        (expCovEigfunEven a ω₁ q.1 * expCovEigfunOdd a ω₂ q.2) ^ 2 = 1 :=
  ⟨fun _ hp ↦ integral_expCov2D_tensor_mul ha.le
    (continuous_expCovEigfunEven a ω₁).continuousOn (continuous_expCovEigfunOdd a ω₂).continuousOn
    (fun _ hx ↦ integral_expCov1D_mul_expCovEigfunEven hb hω₁ hbr₁ hx)
    (fun _ hy ↦ integral_expCov1D_mul_expCovEigfunOdd hb hω₂ hbr₂ hy) hp,
   integral_tensor_sq_eq_one ha.le
    (continuous_expCovEigfunEven a ω₁).continuousOn (continuous_expCovEigfunOdd a ω₂).continuousOn
    (integral_expCovEigfunEven_sq ha hω₁) (integral_expCovEigfunOdd_sq ha hω₂)⟩

/-- Concrete 2D tensor-product eigenpair specialization for even-even modes of `expCov2D σ b b`. -/
theorem expCov2D_eigenpair_even_even {σ a b ω₁ ω₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hbr₁ : evenBranchPred a b ω₁) (hbr₂ : evenBranchPred a b ω₂) :
    (∀ p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        expCov2D σ b b p q * (expCovEigfunEven a ω₁ q.1 * expCovEigfunEven a ω₂ q.2) =
        (expCovEigval1D σ b ω₁ * expCovEigval1D σ b ω₂) *
          (expCovEigfunEven a ω₁ p.1 * expCovEigfunEven a ω₂ p.2)) ∧
      ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-a) a,
        (expCovEigfunEven a ω₁ q.1 * expCovEigfunEven a ω₂ q.2) ^ 2 = 1 :=
  ⟨fun _ hp ↦ integral_expCov2D_tensor_mul ha.le
    (continuous_expCovEigfunEven a ω₁).continuousOn (continuous_expCovEigfunEven a ω₂).continuousOn
    (fun _ hx ↦ integral_expCov1D_mul_expCovEigfunEven hb hω₁ hbr₁ hx)
    (fun _ hy ↦ integral_expCov1D_mul_expCovEigfunEven hb hω₂ hbr₂ hy) hp,
   integral_tensor_sq_eq_one ha.le
    (continuous_expCovEigfunEven a ω₁).continuousOn (continuous_expCovEigfunEven a ω₂).continuousOn
    (integral_expCovEigfunEven_sq ha hω₁) (integral_expCovEigfunEven_sq ha hω₂)⟩

end TwoDimTensor

/-! ### 6. Unit-Square Benchmark Localization (`a = 1 / 2`, `b = 1`, `σ = 1`) -/

section BenchmarkRoots

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t, HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24)
        (0 - (2 * t ^ 1) / 2 + (4 * t ^ 3) / 24) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24))
    convert hpoly.sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]; linarith [Real.sin_ge_sub_cube ht.le]
  have hfx := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at hfx; rw [Real.cos_zero] at hfx; linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
        (1 - (3 * t ^ 2) / 6 + (5 * t ^ 4) / 120) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120))
    convert hpoly.sub (Real.hasDerivAt_sin t) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]; linarith [cos_le_taylor4 ht.le]
  have hfx := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at hfx; rw [Real.sin_zero] at hfx; linarith

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t, HasDerivAt f ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
        (0 - (2 * t ^ 1) / 2 + (4 * t ^ 3) / 24 - (6 * t ^ 5) / 720) t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
    convert (Real.hasDerivAt_cos t).sub hpoly using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]; linarith [sin_le_taylor5 ht.le]
  have hfx := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at hfx; rw [Real.cos_zero] at hfx; linarith

private lemma taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hderiv : ∀ t, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t :=
      fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
        (1 - (3 * t ^ 2) / 6 + (5 * t ^ 4) / 120 - (7 * t ^ 6) / 5040) t :=
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
    convert (Real.hasDerivAt_sin t).sub hpoly using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]; linarith [taylor6_le_cos ht.le]
  have hfx := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at hfx; rw [Real.sin_zero] at hfx; linarith

private lemma sin_cos_bounds_near_shift (u lo hi : ℝ) (hlo0 : 0 ≤ lo) (hlo : lo ≤ u) (hhi : u ≤ hi)
    (hhi_pi : hi ≤ Real.pi / 2) :
    (Real.sin u ≤ hi - hi ^ 3 / 6 + hi ^ 5 / 120 ∧
      lo - lo ^ 3 / 6 + lo ^ 5 / 120 - lo ^ 7 / 5040 ≤ Real.sin u) ∧
    (Real.cos u ≤ 1 - lo ^ 2 / 2 + lo ^ 4 / 24 ∧
      1 - hi ^ 2 / 2 + hi ^ 4 / 24 - hi ^ 6 / 720 ≤ Real.cos u) := by
  have hu0 : 0 ≤ u := hlo0.trans hlo
  have hpi : hi ≤ Real.pi := hhi_pi.trans (by linarith [Real.pi_pos])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhi_pi hhi).trans
      (sin_le_taylor5 (hlo0.trans (hlo.trans hhi)))
  · exact (taylor7_le_sin hlo0).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hhi.trans hhi_pi) hlo)
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi hlo0 ((hhi.trans hhi_pi).trans (by linarith))
      hlo).trans (cos_le_taylor4 hlo0)
  · exact (taylor6_le_cos (hlo0.trans (hlo.trans hhi))).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hu0 hpi hhi)

private lemma oddCleared_sign_change_root {lo hi : ℝ} (hlo_pos : 0 < lo) (hlt : lo < hi)
    (hlo_sgn : 0 < Real.cos (lo / 2) - lo * Real.sin (lo / 2))
    (hhi_sgn : Real.cos (hi / 2) - hi * Real.sin (hi / 2) < 0) :
    ∃ ω ∈ Set.Ioo lo hi, oddBranchPred (1 / 2) 1 ω := by
  let f : ℝ → ℝ := fun ω ↦ Real.cos (ω / 2) - ω * Real.sin (ω / 2)
  obtain ⟨ω, hω_mem, hω_eq⟩ := intermediate_value_Icc' hlt.le
    (by fun_prop : Continuous f).continuousOn ⟨hhi_sgn.le, hlo_sgn.le⟩
  have hω_Ioo : ω ∈ Set.Ioo lo hi :=
    ⟨lt_of_le_of_ne hω_mem.1 (fun h ↦ by subst h; linarith),
     lt_of_le_of_ne hω_mem.2 (fun h ↦ by subst h; linarith)⟩
  refine ⟨ω, hω_Ioo, ?_⟩
  rw [oddBranchPred_iff_cleared one_ne_zero (hlo_pos.trans hω_Ioo.1).ne',
    show ω * (1 / 2 : ℝ) = ω / 2 by ring, one_mul]
  exact sub_eq_zero.mp hω_eq

private lemma evenCleared_sign_change_root {lo hi : ℝ} (hlo_pos : 0 < lo) (hlt : lo < hi)
    (hsgn : (0 < lo * Real.cos (lo / 2) + Real.sin (lo / 2) ∧
        hi * Real.cos (hi / 2) + Real.sin (hi / 2) < 0) ∨
      (lo * Real.cos (lo / 2) + Real.sin (lo / 2) < 0 ∧
        0 < hi * Real.cos (hi / 2) + Real.sin (hi / 2))) :
    ∃ ω ∈ Set.Ioo lo hi, evenBranchPred (1 / 2) 1 ω := by
  let g : ℝ → ℝ := fun ω ↦ ω * Real.cos (ω / 2) + Real.sin (ω / 2)
  have hmem : (0 : ℝ) ∈ g '' Set.Icc lo hi := by
    rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' hlt.le (by fun_prop : Continuous g).continuousOn ⟨h2.le, h1.le⟩
    · exact intermediate_value_Icc hlt.le (by fun_prop : Continuous g).continuousOn ⟨h1.le, h2.le⟩
  obtain ⟨ω, hω_mem, hω_eq⟩ := hmem
  have hω_Ioo : ω ∈ Set.Ioo lo hi := by
    rcases hsgn with h | h <;>
      exact ⟨lt_of_le_of_ne hω_mem.1 (fun h0 ↦ by subst h0; linarith [h.1]),
        lt_of_le_of_ne hω_mem.2 (fun h0 ↦ by subst h0; linarith [h.2])⟩
  refine ⟨ω, hω_Ioo, ?_⟩
  rw [evenBranchPred_iff_cleared one_ne_zero (hlo_pos.trans hω_Ioo.1).ne',
    show ω * (1 / 2 : ℝ) = ω / 2 by ring, one_mul]
  exact hω_eq

/-- Localization of the first positive odd-branch root `ω₁ ∈ (1.30, 1.31)` for `a = 1 / 2`,
`b = 1`. -/
theorem exists_omega1_mem_Ioo :
    ∃ ω₁ ∈ Set.Ioo (1.30 : ℝ) 1.31, oddBranchPred (1 / 2) 1 ω₁ := by
  refine oddCleared_sign_change_root (by norm_num) (by norm_num) ?_ ?_
  · linarith [taylor6_le_cos (x := (1.30 : ℝ) / 2) (by norm_num),
      sin_le_taylor5 (x := (1.30 : ℝ) / 2) (by norm_num)]
  · linarith [cos_le_taylor4 (x := (1.31 : ℝ) / 2) (by norm_num),
      taylor7_le_sin (x := (1.31 : ℝ) / 2) (by norm_num)]

/-- Localization of the first positive even-branch root `ω₂ ∈ (3.67, 3.68)` for `a = 1 / 2`,
`b = 1`. -/
theorem exists_omega2_mem_Ioo :
    ∃ ω₂ ∈ Set.Ioo (3.67 : ℝ) 3.68, evenBranchPred (1 / 2) 1 ω₂ := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  refine evenCleared_sign_change_root (by norm_num) (by norm_num) (Or.inl ⟨?_, ?_⟩)
  · have hb := sin_cos_bounds_near_shift ((3.67 : ℝ) / 2 - Real.pi / 2)
      ((3.67 : ℝ) / 2 - 3.141593 / 2) ((3.67 : ℝ) / 2 - 3.141592 / 2)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have hcos : Real.cos ((3.67 : ℝ) / 2) = -Real.sin ((3.67 : ℝ) / 2 - Real.pi / 2) := by
      simpa [sub_add_cancel] using Real.cos_add_pi_div_two ((3.67 : ℝ) / 2 - Real.pi / 2)
    have hsin : Real.sin ((3.67 : ℝ) / 2) = Real.cos ((3.67 : ℝ) / 2 - Real.pi / 2) := by
      simpa [sub_add_cancel] using Real.sin_add_pi_div_two ((3.67 : ℝ) / 2 - Real.pi / 2)
    rw [hcos, hsin]; linarith [hb.1.1, hb.2.2]
  · have hb := sin_cos_bounds_near_shift ((3.68 : ℝ) / 2 - Real.pi / 2)
      ((3.68 : ℝ) / 2 - 3.141593 / 2) ((3.68 : ℝ) / 2 - 3.141592 / 2)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have hcos : Real.cos ((3.68 : ℝ) / 2) = -Real.sin ((3.68 : ℝ) / 2 - Real.pi / 2) := by
      simpa [sub_add_cancel] using Real.cos_add_pi_div_two ((3.68 : ℝ) / 2 - Real.pi / 2)
    have hsin : Real.sin ((3.68 : ℝ) / 2) = Real.cos ((3.68 : ℝ) / 2 - Real.pi / 2) := by
      simpa [sub_add_cancel] using Real.sin_add_pi_div_two ((3.68 : ℝ) / 2 - Real.pi / 2)
    rw [hcos, hsin]; linarith [hb.1.2, hb.2.1]

/-- Localization of the second positive odd-branch root `ω₃ ∈ (6.58, 6.59)` for `a = 1 / 2`,
`b = 1`. -/
theorem exists_omega3_mem_Ioo :
    ∃ ω₃ ∈ Set.Ioo (6.58 : ℝ) 6.59, oddBranchPred (1 / 2) 1 ω₃ := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  let f : ℝ → ℝ := fun ω ↦ Real.cos (ω / 2) - ω * Real.sin (ω / 2)
  have hf_lo : f 6.58 < 0 := by
    have hb := sin_cos_bounds_near_shift ((6.58 : ℝ) / 2 - Real.pi)
      ((6.58 : ℝ) / 2 - 3.141593) ((6.58 : ℝ) / 2 - 3.141592)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have hcos : Real.cos ((6.58 : ℝ) / 2) = -Real.cos ((6.58 : ℝ) / 2 - Real.pi) := by simp
    have hsin : Real.sin ((6.58 : ℝ) / 2) = -Real.sin ((6.58 : ℝ) / 2 - Real.pi) := by simp
    dsimp [f]; rw [hcos, hsin]; linarith [hb.1.1, hb.2.2]
  have hf_hi : 0 < f 6.59 := by
    have hb := sin_cos_bounds_near_shift ((6.59 : ℝ) / 2 - Real.pi)
      ((6.59 : ℝ) / 2 - 3.141593) ((6.59 : ℝ) / 2 - 3.141592)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have hcos : Real.cos ((6.59 : ℝ) / 2) = -Real.cos ((6.59 : ℝ) / 2 - Real.pi) := by simp
    have hsin : Real.sin ((6.59 : ℝ) / 2) = -Real.sin ((6.59 : ℝ) / 2 - Real.pi) := by simp
    dsimp [f]; rw [hcos, hsin]; linarith [hb.1.2, hb.2.1]
  obtain ⟨ω₃, hω_mem, hω_eq⟩ := intermediate_value_Icc (by norm_num)
    (by fun_prop : Continuous f).continuousOn ⟨hf_lo.le, hf_hi.le⟩
  have hω_Ioo : ω₃ ∈ Set.Ioo (6.58 : ℝ) 6.59 :=
    ⟨lt_of_le_of_ne hω_mem.1 (fun h ↦ by subst h; linarith),
     lt_of_le_of_ne hω_mem.2 (fun h ↦ by subst h; linarith)⟩
  refine ⟨ω₃, hω_Ioo, ?_⟩
  rw [oddBranchPred_iff_cleared one_ne_zero (by linarith [hω_Ioo.1]),
    show ω₃ * (1 / 2 : ℝ) = ω₃ / 2 by ring, one_mul]
  exact sub_eq_zero.mp hω_eq

private lemma cos_sin_add_three_pi_div_two (u : ℝ) :
    Real.cos (u + Real.pi / 2 + Real.pi) = Real.sin u ∧
      Real.sin (u + Real.pi / 2 + Real.pi) = -Real.cos u :=
  ⟨by rw [Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg],
   by rw [Real.sin_add_pi, Real.sin_add_pi_div_two]⟩

/-- Localization of the second positive even-branch root `ω₄ ∈ (9.63, 9.64)` for `a = 1 / 2`,
`b = 1`. -/
theorem exists_omega4_mem_Ioo :
    ∃ ω₄ ∈ Set.Ioo (9.63 : ℝ) 9.64, evenBranchPred (1 / 2) 1 ω₄ := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  refine evenCleared_sign_change_root (by norm_num) (by norm_num) (Or.inr ⟨?_, ?_⟩)
  · have hb := sin_cos_bounds_near_shift ((9.63 : ℝ) / 2 - 3 * Real.pi / 2)
      ((9.63 : ℝ) / 2 - 3 * 3.141593 / 2) ((9.63 : ℝ) / 2 - 3 * 3.141592 / 2)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have htr := cos_sin_add_three_pi_div_two ((9.63 : ℝ) / 2 - 3 * Real.pi / 2)
    rw [show (9.63 : ℝ) / 2 - 3 * Real.pi / 2 + Real.pi / 2 + Real.pi = (9.63 : ℝ) / 2 by ring]
      at htr
    rw [htr.1, htr.2]; linarith [hb.1.1, hb.2.2]
  · have hb := sin_cos_bounds_near_shift ((9.64 : ℝ) / 2 - 3 * Real.pi / 2)
      ((9.64 : ℝ) / 2 - 3 * 3.141593 / 2) ((9.64 : ℝ) / 2 - 3 * 3.141592 / 2)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have htr := cos_sin_add_three_pi_div_two ((9.64 : ℝ) / 2 - 3 * Real.pi / 2)
    rw [show (9.64 : ℝ) / 2 - 3 * Real.pi / 2 + Real.pi / 2 + Real.pi = (9.64 : ℝ) / 2 by ring]
      at htr
    rw [htr.1, htr.2]; linarith [hb.1.2, hb.2.1]

/-- Simultaneous localization of the first four positive roots `ω₁, ω₂, ω₃, ω₄` on the unit square
benchmark (`a = 1 / 2`, `b = 1`, `σ = 1`). -/
theorem exists_root_first_four :
    (∃ ω₁ ∈ Set.Ioo (1.30 : ℝ) 1.31, oddBranchPred (1 / 2) 1 ω₁) ∧
      (∃ ω₂ ∈ Set.Ioo (3.67 : ℝ) 3.68, evenBranchPred (1 / 2) 1 ω₂) ∧
      (∃ ω₃ ∈ Set.Ioo (6.58 : ℝ) 6.59, oddBranchPred (1 / 2) 1 ω₃) ∧
      (∃ ω₄ ∈ Set.Ioo (9.63 : ℝ) 9.64, evenBranchPred (1 / 2) 1 ω₄) :=
  ⟨exists_omega1_mem_Ioo, exists_omega2_mem_Ioo, exists_omega3_mem_Ioo, exists_omega4_mem_Ioo⟩

private lemma expCovEigval1D_unitSquare_bounds {ω lo hi : ℝ} (hlo : 0 ≤ lo)
    (hω : ω ∈ Set.Ioo lo hi) :
    2 / (1 + hi ^ 2) < expCovEigval1D 1 1 ω ∧
      expCovEigval1D 1 1 ω < 2 / (1 + lo ^ 2) := by
  have h1 : 1 + lo ^ 2 < 1 + ω ^ 2 := by nlinarith [hω.1, hω.2]
  have h2 : 1 + ω ^ 2 < 1 + hi ^ 2 := by nlinarith [hω.1, hω.2]
  rw [expCovEigval1D_def, one_mul, mul_one, one_pow, one_mul]
  exact ⟨div_lt_div_of_pos_left two_pos (by positivity) h2,
    div_lt_div_of_pos_left two_pos (by positivity) h1⟩

/-- Ordering and certified interval enclosures for the leading seven 2D tensor-product exponential
covariance eigenvalues on the unit square (`a = 1 / 2`, `b = 1`,
`σ = 1`): `λ₁² > λ₁λ₂ = λ₂λ₁ > λ₁λ₃ = λ₃λ₁ > λ₂² > λ₁λ₄ = λ₄λ₁ > λ₂λ₃`. -/
theorem unitSquare_eigen2D_order :
    ∃ ω₁ ∈ Set.Ioo (1.30 : ℝ) 1.31,
      ∃ ω₂ ∈ Set.Ioo (3.67 : ℝ) 3.68,
        ∃ ω₃ ∈ Set.Ioo (6.58 : ℝ) 6.59,
          ∃ ω₄ ∈ Set.Ioo (9.63 : ℝ) 9.64,
            oddBranchPred (1 / 2) 1 ω₁ ∧ evenBranchPred (1 / 2) 1 ω₂ ∧
              oddBranchPred (1 / 2) 1 ω₃ ∧ evenBranchPred (1 / 2) 1 ω₄ ∧
              let lam₁ := expCovEigval1D 1 1 ω₁
              let lam₂ := expCovEigval1D 1 1 ω₂
              let lam₃ := expCovEigval1D 1 1 ω₃
              let lam₄ := expCovEigval1D 1 1 ω₄
              (lam₂ * lam₃ < lam₁ * lam₄ ∧ lam₁ * lam₄ < lam₂ * lam₂ ∧
                  lam₂ * lam₂ < lam₁ * lam₃ ∧ lam₁ * lam₃ < lam₁ * lam₂ ∧
                  lam₁ * lam₂ < lam₁ * lam₁) ∧
                lam₁ * lam₁ ∈ Set.Ioo (0.541 : ℝ) 0.554 ∧
                lam₁ * lam₂ ∈ Set.Ioo (0.101 : ℝ) 0.103 ∧
                lam₁ * lam₃ ∈ Set.Ioo (0.033 : ℝ) 0.034 ∧
                lam₂ * lam₂ ∈ Set.Ioo (0.0189 : ℝ) 0.0192 ∧
                lam₁ * lam₄ ∈ Set.Ioo (0.0156 : ℝ) 0.0160 := by
  obtain ⟨⟨ω₁, hω₁, hp₁⟩, ⟨ω₂, hω₂, hp₂⟩, ⟨ω₃, hω₃, hp₃⟩, ⟨ω₄, hω₄, hp₄⟩⟩ :=
    exists_root_first_four
  have hb₁ := expCovEigval1D_unitSquare_bounds (by norm_num) hω₁
  have hb₂ := expCovEigval1D_unitSquare_bounds (by norm_num) hω₂
  have hb₃ := expCovEigval1D_unitSquare_bounds (by norm_num) hω₃
  have hb₄ := expCovEigval1D_unitSquare_bounds (by norm_num) hω₄
  have hl₁ : expCovEigval1D 1 1 ω₁ ∈ Set.Ioo (0.736 : ℝ) 0.744 :=
    ⟨by linarith [hb₁.1], by linarith [hb₁.2]⟩
  have hl₂ : expCovEigval1D 1 1 ω₂ ∈ Set.Ioo (0.1375 : ℝ) 0.1383 :=
    ⟨by linarith [hb₂.1], by linarith [hb₂.2]⟩
  have hl₃ : expCovEigval1D 1 1 ω₃ ∈ Set.Ioo (0.0450 : ℝ) 0.0452 :=
    ⟨by linarith [hb₃.1], by linarith [hb₃.2]⟩
  have hl₄ : expCovEigval1D 1 1 ω₄ ∈ Set.Ioo (0.0212 : ℝ) 0.0214 :=
    ⟨by linarith [hb₄.1], by linarith [hb₄.2]⟩
  refine ⟨ω₁, hω₁, ω₂, hω₂, ω₃, hω₃, ω₄, hω₄, hp₁, hp₂, hp₃, hp₄, ?_, ?_⟩
  · refine ⟨by nlinarith [hl₁.1, hl₂.2, hl₃.2, hl₄.1],
      by nlinarith [hl₁.2, hl₂.1, hl₄.2],
      by nlinarith [hl₁.1, hl₂.2, hl₃.1],
      by nlinarith [hl₁.1, hl₁.2, hl₂.1, hl₃.2],
      by nlinarith [hl₁.1, hl₂.2]⟩
  · refine ⟨⟨by nlinarith [hl₁.1], by nlinarith [hl₁.2]⟩,
      ⟨by nlinarith [hl₁.1, hl₂.1], by nlinarith [hl₁.2, hl₂.2]⟩,
      ⟨by nlinarith [hl₁.1, hl₃.1], by nlinarith [hl₁.2, hl₃.2]⟩,
      ⟨by nlinarith [hl₂.1], by nlinarith [hl₂.2]⟩,
      ⟨by nlinarith [hl₁.1, hl₄.1], by nlinarith [hl₁.2, hl₄.2]⟩⟩

/-- Discrepancy witness for index `i = 4` in the compiled 1D eigenvalue table (`a = 1 / 2`,
`b = 1`, `σ = 1`): the tabulated value `12.723` fails the even-branch equation and gives
`expCovEigval1D 1 1 12.723 < 0.013` (near `0.0123`), whereas the true fourth root
`ω₄ ∈ (9.63, 9.64)` solves the even-branch equation and satisfies
`expCovEigval1D 1 1 ω₄ ∈ Set.Ioo 0.0212 0.0214`. -/
theorem table_eigen1D_i4_discrepancy :
    ¬ evenBranchPred (1 / 2) 1 12.723 ∧
      expCovEigval1D 1 1 12.723 < 0.013 ∧
      ∃ ω₄ ∈ Set.Ioo (9.63 : ℝ) 9.64, evenBranchPred (1 / 2) 1 ω₄ ∧
        expCovEigval1D 1 1 ω₄ ∈ Set.Ioo (0.0212 : ℝ) 0.0214 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hnot_even : ¬ evenBranchPred (1 / 2) 1 12.723 := by
    intro heven
    rw [evenBranchPred_iff_cleared one_ne_zero (by norm_num)] at heven
    rw [show (12.723 : ℝ) * (1 / 2) = (12.723 : ℝ) / 2 by ring, one_mul] at heven
    let u : ℝ := (12.723 : ℝ) / 2 - 2 * Real.pi
    have hb := sin_cos_bounds_near_shift u
      ((12.723 : ℝ) / 2 - 2 * 3.141593) ((12.723 : ℝ) / 2 - 2 * 3.141592)
      (by norm_num) (by dsimp [u]; linarith) (by dsimp [u]; linarith) (by linarith)
    have hcos : Real.cos ((12.723 : ℝ) / 2) = Real.cos u := by simp [u]
    have hsin : Real.sin ((12.723 : ℝ) / 2) = Real.sin u := by simp [u]
    have hsin0 : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [u]; linarith) (by dsimp [u]; linarith)
    rw [hcos, hsin] at heven; linarith [hb.2.2]
  have hval_bad : expCovEigval1D 1 1 12.723 < 0.013 := by rw [expCovEigval1D_def]; norm_num
  obtain ⟨ω₄, hω₄_mem, hω₄_pred⟩ := exists_omega4_mem_Ioo
  have hb₄ := expCovEigval1D_unitSquare_bounds (by norm_num) hω₄_mem
  exact ⟨hnot_even, hval_bad, ω₄, hω₄_mem, hω₄_pred,
    by linarith [hb₄.1], by linarith [hb₄.2]⟩

end BenchmarkRoots

end Papers.arxiv_2209_07882
