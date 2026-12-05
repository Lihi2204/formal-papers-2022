module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unscented Transform

This module formalizes the unscented transform (UT) used in Tube Stochastic Optimal Control:
sigma-point weights `c^{(i)}`, symmetric matrix square roots `\sqrt{(n + \kappa) P}` via the
continuous functional calculus (`CFC.sqrt`), sigma points `\mathcal{X}^{(i)}`, transformed
mean and covariance estimators (both single-variable and independent product-space), their
fundamental exactness and positivity properties, and their bridge to exact affine pushforwards
of multivariate Gaussian measures (`TauCeti.Probability.multivariateGaussian`).

## Main declarations

* `Papers.arxiv_2202_12158.utWeight`: the `2n + 1` sigma-point weights `c^{(i)}`.
* `Papers.arxiv_2202_12158.sum_utWeight`: the weights sum to `1` whenever `n + \kappa \ne 0`.
* `Papers.arxiv_2202_12158.utWeightLiteralA4`,
  `Papers.arxiv_2202_12158.one_lt_sum_utWeightLiteralA4`,
  `Papers.arxiv_2202_12158.sum_utWeightLiteralA4_ne_one`: formalization and counterexample for the
  missing-parentheses typographical discrepancy `\kappa / n + \kappa` in Appendix A Eq. (A4).
* `Papers.arxiv_2202_12158.utSqrtMatrix`, `Papers.arxiv_2202_12158.utSqrtMatrix_mul_transpose`:
  symmetric positive-semidefinite square root of `(n + \kappa) P` via `CFC.sqrt`.
* `Papers.arxiv_2202_12158.utPosIdx`, `Papers.arxiv_2202_12158.utNegIdx`,
  `Papers.arxiv_2202_12158.utSigmaPoint`, `Papers.arxiv_2202_12158.sum_fin_two_mul_add_one`:
  sigma-point indexing, definition, and symmetric summation decomposition.
* `Papers.arxiv_2202_12158.utMean`, `Papers.arxiv_2202_12158.utCov`,
  `Papers.arxiv_2202_12158.utScalarMean`, `Papers.arxiv_2202_12158.utScalarVar`:
  vector and scalar unscented transform mean and covariance/variance estimators.
* `Papers.arxiv_2202_12158.utMean_id`, `Papers.arxiv_2202_12158.utCov_id`,
  `Papers.arxiv_2202_12158.utMean_affine`, `Papers.arxiv_2202_12158.utCov_affine`,
  `Papers.arxiv_2202_12158.utScalarMean_quadratic`,
  `Papers.arxiv_2202_12158.utScalarMean_sq_norm_sub`: exactness of the unscented transform on
  identity, affine, and quadratic maps.
* `Papers.arxiv_2202_12158.utCov_posSemidef`, `Papers.arxiv_2202_12158.utScalarVar_nonneg`,
  `Papers.arxiv_2202_12158.utCov_const_eq_zero`, `Papers.arxiv_2202_12158.utMean_zero_cov`,
  `Papers.arxiv_2202_12158.utCov_zero_cov`: positivity and degenerate-case properties.
* `Papers.arxiv_2202_12158.utProdMean`, `Papers.arxiv_2202_12158.utProdCov`,
  `Papers.arxiv_2202_12158.sum_utWeight_prod`, `Papers.arxiv_2202_12158.utProdMean_affine`,
  `Papers.arxiv_2202_12158.utProdCov_affine`, `Papers.arxiv_2202_12158.utProdCov_posSemidef`:
  independent product-space unscented transform for state and uncertainty sigma points.
* `Papers.arxiv_2202_12158.map_affine_multivariateGaussian_eq_ut`,
  `Papers.arxiv_2202_12158.integral_map_affine_multivariateGaussian_eq_utMean`,
  `Papers.arxiv_2202_12158.covMatrix_map_affine_multivariateGaussian_eq_utCov`,
  `Papers.arxiv_2202_12158.multivariateGaussian_utZeroCov_eq_dirac`:
  exactness bridge to `TauCeti.Probability.multivariateGaussian`.

## Source correspondence

Formalizes Appendix A (`sec:app_unscented_transform`, Eqs. (A1)–(A8)) and Section 3.2
(Eqs. (9)–(12)) of `arXiv:2202.12158v1`.

## Formalization Notes

In `arXiv:2202.12158v1`, Appendix A Eq. (A4) prints the central weight as
`c^{(0)} = \kappa/n+\kappa` without parentheses around `n + \kappa`, whereas Section 3.2 writes
`\kappa_x / (n_x + \kappa_x)`. For `n > 0` and `\kappa > 0`, the literal expression
`\kappa / n + \kappa` yields a weight sum strictly greater than `1`
(`Papers.arxiv_2202_12158.one_lt_sum_utWeightLiteralA4`).
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Sigma-point weights -/

/-- The `i`-th unscented transform weight `c^{(i)}` for dimension `n` and scaling parameter `κ`:
`κ / (n + κ)` at `i = 0` and `1 / (2 * (n + κ))` for `i ≠ 0`. -/
noncomputable def utWeight (n : ℕ) (κ : ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  if i.val = 0 then κ / ((n : ℝ) + κ) else 1 / (2 * ((n : ℝ) + κ))

/-- Definitional unfolding of `utWeight`. -/
theorem utWeight_def (n : ℕ) (κ : ℝ) (i : Fin (2 * n + 1)) :
    utWeight n κ i = if i.val = 0 then κ / ((n : ℝ) + κ) else 1 / (2 * ((n : ℝ) + κ)) :=
  rfl

@[simp, grind =]
theorem utWeight_zero (n : ℕ) (κ : ℝ) :
    utWeight n κ 0 = κ / ((n : ℝ) + κ) := by
  simp [utWeight_def]

@[simp, grind =]
theorem utWeight_succ (n : ℕ) (κ : ℝ) (i : Fin (2 * n)) :
    utWeight n κ i.succ = 1 / (2 * ((n : ℝ) + κ)) := by
  simp [utWeight_def]

/-- Every unscented transform weight is strictly positive when `κ > 0`. -/
theorem utWeight_pos_of_pos (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (i : Fin (2 * n + 1)) :
    0 < utWeight n κ i := by
  have hnκ : 0 < (n : ℝ) + κ := by positivity
  rw [utWeight_def]
  split_ifs <;> positivity

/-- Every unscented transform weight is nonnegative when `n + κ > 0` and `κ ≥ 0`. -/
theorem utWeight_nonneg_of_nonneg {n : ℕ} {κ : ℝ} (hn : 0 < (n : ℝ) + κ) (hκ : 0 ≤ κ)
    (i : Fin (2 * n + 1)) :
    0 ≤ utWeight n κ i := by
  rw [utWeight_def]
  split_ifs <;> positivity

/-- The `2n + 1` unscented transform weights sum to `1` whenever `n + κ ≠ 0`. -/
theorem sum_utWeight (n : ℕ) {κ : ℝ} (h : (n : ℝ) + κ ≠ 0) :
    ∑ i : Fin (2 * n + 1), utWeight n κ i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [utWeight_zero, utWeight_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- The literal weight formula printed in Appendix A Eq. (A4) of `arXiv:2202.12158v1`, where
missing parentheses give `κ / n + κ` at `i = 0` instead of `κ / (n + κ)`. -/
noncomputable def utWeightLiteralA4 (n : ℕ) (κ : ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  if i.val = 0 then κ / (n : ℝ) + κ else 1 / (2 * ((n : ℝ) + κ))

/-- Definitional unfolding of `utWeightLiteralA4`. -/
theorem utWeightLiteralA4_def (n : ℕ) (κ : ℝ) (i : Fin (2 * n + 1)) :
    utWeightLiteralA4 n κ i =
      if i.val = 0 then κ / (n : ℝ) + κ else 1 / (2 * ((n : ℝ) + κ)) :=
  rfl

@[simp, grind =]
theorem utWeightLiteralA4_zero (n : ℕ) (κ : ℝ) :
    utWeightLiteralA4 n κ 0 = κ / (n : ℝ) + κ := by
  simp [utWeightLiteralA4_def]

@[simp, grind =]
theorem utWeightLiteralA4_succ (n : ℕ) (κ : ℝ) (i : Fin (2 * n)) :
    utWeightLiteralA4 n κ i.succ = 1 / (2 * ((n : ℝ) + κ)) := by
  simp [utWeightLiteralA4_def]

/-- For every `n > 0` and `κ > 0`, the literal Eq. (A4) weights sum to strictly more than `1`. -/
theorem one_lt_sum_utWeightLiteralA4 {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 < κ) :
    1 < ∑ i : Fin (2 * n + 1), utWeightLiteralA4 n κ i := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnκ : 0 < (n : ℝ) + κ := by linarith
  have hlt : κ / ((n : ℝ) + κ) < κ / (n : ℝ) + κ := by
    have hdiv : κ / ((n : ℝ) + κ) < κ / (n : ℝ) :=
      div_lt_div_of_pos_left hκ hn' (by linarith)
    linarith
  have hsum := sum_utWeight n hnκ.ne'
  rw [Fin.sum_univ_succ] at hsum ⊢
  simp only [utWeight_zero, utWeight_succ, utWeightLiteralA4_zero, utWeightLiteralA4_succ] at hsum ⊢
  linarith

/-- For every `n > 0` and `κ > 0`, the literal Eq. (A4) weights fail to sum to `1`. -/
theorem sum_utWeightLiteralA4_ne_one {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 < κ) :
    ∑ i : Fin (2 * n + 1), utWeightLiteralA4 n κ i ≠ 1 :=
  (one_lt_sum_utWeightLiteralA4 hn hκ).ne'

/-! ### Symmetric matrix square root and sigma points -/

/-- The symmetric positive-semidefinite matrix square root `\sqrt{(n + \kappa) P}` computed via the
continuous functional calculus (`CFC.sqrt`). -/
noncomputable def utSqrtMatrix {n : ℕ} (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (((n : ℝ) + κ) • P)

/-- Definitional unfolding of `utSqrtMatrix`. -/
theorem utSqrtMatrix_def {n : ℕ} (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utSqrtMatrix κ P = CFC.sqrt (((n : ℝ) + κ) • P) :=
  rfl

@[simp, grind =]
theorem utSqrtMatrix_apply {n : ℕ} (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    utSqrtMatrix κ P r c = CFC.sqrt (((n : ℝ) + κ) • P) r c :=
  rfl

@[simp, grind =]
theorem utSqrtMatrix_zero {n : ℕ} (κ : ℝ) :
    utSqrtMatrix κ (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [utSqrtMatrix_def, smul_zero, CFC.sqrt_zero]

/-- The matrix square root `utSqrtMatrix κ P` is always positive semidefinite. -/
theorem utSqrtMatrix_posSemidef {n : ℕ} (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (utSqrtMatrix κ P).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- The matrix square root `utSqrtMatrix κ P` is always symmetric. -/
theorem utSqrtMatrix_isSymm {n : ℕ} (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (utSqrtMatrix κ P).IsSymm := by
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (utSqrtMatrix_posSemidef κ P).isHermitian.eq

/-- For positive-semidefinite `P` and `n + κ ≥ 0`, `utSqrtMatrix κ P` factors `(n + κ) • P` as
`S * Sᵀ`. -/
theorem utSqrtMatrix_mul_transpose {n : ℕ} {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) :
    utSqrtMatrix κ P * (utSqrtMatrix κ P)ᵀ = ((n : ℝ) + κ) • P := by
  rw [utSqrtMatrix_def]
  exact (hP.smul hκ).sqrt_mul_transpose_sqrt

/-- Index `j + 1` in `Fin (2 * n + 1)` corresponding to the positive sigma point
`\bar{x} + (\sqrt{(n + \kappa) P})_j`. -/
def utPosIdx (n : ℕ) (j : Fin n) : Fin (2 * n + 1) :=
  ⟨j.val + 1, by omega⟩

/-- Definitional unfolding of `utPosIdx`. -/
theorem utPosIdx_def (n : ℕ) (j : Fin n) :
    utPosIdx n j = ⟨j.val + 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem utPosIdx_val (n : ℕ) (j : Fin n) : (utPosIdx n j).val = j.val + 1 :=
  rfl

/-- Index `j + n + 1` in `Fin (2 * n + 1)` corresponding to the negative sigma point
`\bar{x} - (\sqrt{(n + \kappa) P})_j`. -/
def utNegIdx (n : ℕ) (j : Fin n) : Fin (2 * n + 1) :=
  ⟨j.val + n + 1, by omega⟩

/-- Definitional unfolding of `utNegIdx`. -/
theorem utNegIdx_def (n : ℕ) (j : Fin n) :
    utNegIdx n j = ⟨j.val + n + 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem utNegIdx_val (n : ℕ) (j : Fin n) : (utNegIdx n j).val = j.val + n + 1 :=
  rfl

@[simp, grind =]
theorem utWeight_utPosIdx (n : ℕ) (κ : ℝ) (j : Fin n) :
    utWeight n κ (utPosIdx n j) = 1 / (2 * ((n : ℝ) + κ)) := by
  simp [utWeight_def, utPosIdx_def]

@[simp, grind =]
theorem utWeight_utNegIdx (n : ℕ) (κ : ℝ) (j : Fin n) :
    utWeight n κ (utNegIdx n j) = 1 / (2 * ((n : ℝ) + κ)) := by
  simp [utWeight_def, utNegIdx_def]

/-- Decomposition of a sum over `Fin (2 * n + 1)` into the central term at `0` plus paired
positive and negative sigma-point contributions at `utPosIdx n j` and `utNegIdx n j`. -/
theorem sum_fin_two_mul_add_one {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : Fin (2 * n + 1) → M) :
    ∑ i : Fin (2 * n + 1), g i =
      g 0 + ∑ j : Fin n, (g (utPosIdx n j) + g (utNegIdx n j)) := by
  rw [Fin.sum_univ_succ]
  congr 1
  have hcast :
      ∑ i : Fin (2 * n), g i.succ =
        ∑ i : Fin (n + n), g (finCongr (two_mul n).symm i).succ := by
    refine Fintype.sum_equiv (finCongr (two_mul n)) _ _ (fun i ↦ ?_)
    simp
  rw [hcast, Fin.sum_univ_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rfl
  · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    congr 1
    ext
    simp

/-- The `i`-th sigma point `\mathcal{X}^{(i)}` for mean `xbar`, covariance `P`, and scaling
parameter `κ`: `\bar{x}` at `0`, `\bar{x} + (\sqrt{(n + \kappa) P})_j` at `utPosIdx n j`,
and `\bar{x} - (\sqrt{(n + \kappa) P})_j` at `utNegIdx n j`. -/
noncomputable def utSigmaPoint {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin (2 * n + 1)) : Fin n → ℝ :=
  if h0 : i.val = 0 then xbar
  else if h1 : i.val ≤ n then
    xbar + fun r ↦ utSqrtMatrix κ P r ⟨i.val - 1, by omega⟩
  else
    xbar - fun r ↦ utSqrtMatrix κ P r ⟨i.val - n - 1, by omega⟩

/-- Definitional unfolding of `utSigmaPoint`. -/
theorem utSigmaPoint_def {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin (2 * n + 1)) :
    utSigmaPoint κ xbar P i =
      if h0 : i.val = 0 then xbar
      else if h1 : i.val ≤ n then
        xbar + fun r ↦ utSqrtMatrix κ P r ⟨i.val - 1, by omega⟩
      else
        xbar - fun r ↦ utSqrtMatrix κ P r ⟨i.val - n - 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem utSigmaPoint_zero {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    utSigmaPoint κ xbar P 0 = xbar := by
  simp [utSigmaPoint_def]

@[simp, grind =]
theorem utSigmaPoint_utPosIdx {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    utSigmaPoint κ xbar P (utPosIdx n j) = xbar + fun r ↦ utSqrtMatrix κ P r j := by
  rw [utSigmaPoint_def]
  have hv := utPosIdx_val n j
  split_ifs with h0 h1
  · omega
  · congr 1
  · omega

@[simp, grind =]
theorem utSigmaPoint_utNegIdx {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    utSigmaPoint κ xbar P (utNegIdx n j) = xbar - fun r ↦ utSqrtMatrix κ P r j := by
  rw [utSigmaPoint_def]
  have hv := utNegIdx_val n j
  split_ifs with h0 h1
  · omega
  · omega
  · congr 1; ext r; congr 1; ext; dsimp only; omega

@[simp, grind =]
theorem utSigmaPoint_zero_cov {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ) (i : Fin (2 * n + 1)) :
    utSigmaPoint κ xbar 0 i = xbar := by
  ext r; rw [utSigmaPoint_def]; split_ifs <;> simp

/-! ### Unscented transform mean, covariance, and scalar moments -/

/-- Unscented transform mean `\bar{y} = \sum_{i=0}^{2n} c^{(i)} f(\mathcal{X}^{(i)})`. -/
noncomputable def utMean {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Fin m → ℝ :=
  ∑ i : Fin (2 * n + 1), utWeight n κ i • f (utSigmaPoint κ xbar P i)

/-- Definitional unfolding of `utMean`. -/
theorem utMean_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utMean f κ xbar P =
      ∑ i : Fin (2 * n + 1), utWeight n κ i • f (utSigmaPoint κ xbar P i) :=
  rfl

@[simp, grind =]
theorem utMean_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin m) :
    utMean f κ xbar P r =
      ∑ i : Fin (2 * n + 1), utWeight n κ i * f (utSigmaPoint κ xbar P i) r := by
  simp [utMean_def, Finset.sum_apply]

/-- Unscented transform covariance
`P_y = \sum_{i=0}^{2n} c^{(i)} (f(\mathcal{X}^{(i)}) - \bar{y})
(f(\mathcal{X}^{(i)}) - \bar{y})^T`. -/
noncomputable def utCov {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let ybar := utMean f κ xbar P
  ∑ i : Fin (2 * n + 1), utWeight n κ i •
    Matrix.vecMulVec (f (utSigmaPoint κ xbar P i) - ybar) (f (utSigmaPoint κ xbar P i) - ybar)

/-- Definitional unfolding of `utCov`. -/
theorem utCov_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utCov f κ xbar P =
      ∑ i : Fin (2 * n + 1), utWeight n κ i •
        Matrix.vecMulVec
          (f (utSigmaPoint κ xbar P i) - utMean f κ xbar P)
          (f (utSigmaPoint κ xbar P i) - utMean f κ xbar P) :=
  rfl

@[simp, grind =]
theorem utCov_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (r s : Fin m) :
    utCov f κ xbar P r s =
      ∑ i : Fin (2 * n + 1),
        utWeight n κ i *
          ((f (utSigmaPoint κ xbar P i) r - utMean f κ xbar P r) *
            (f (utSigmaPoint κ xbar P i) s - utMean f κ xbar P s)) := by
  simp [utCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Unscented transform scalar mean `\sum_{i=0}^{2n} c^{(i)} g(\mathcal{X}^{(i)})`. -/
noncomputable def utScalarMean {n : ℕ} (g : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin (2 * n + 1), utWeight n κ i * g (utSigmaPoint κ xbar P i)

/-- Definitional unfolding of `utScalarMean`. -/
theorem utScalarMean_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utScalarMean g κ xbar P =
      ∑ i : Fin (2 * n + 1), utWeight n κ i * g (utSigmaPoint κ xbar P i) :=
  rfl

@[simp, grind =]
theorem utScalarMean_zero {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utScalarMean (fun _ ↦ 0) κ xbar P = 0 := by
  simp [utScalarMean_def]

/-- Unscented transform scalar variance
`\sum_{i=0}^{2n} c^{(i)} (g(\mathcal{X}^{(i)}) - \bar{g})^2`. -/
noncomputable def utScalarVar {n : ℕ} (g : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let gbar := utScalarMean g κ xbar P
  ∑ i : Fin (2 * n + 1), utWeight n κ i * (g (utSigmaPoint κ xbar P i) - gbar) ^ 2

/-- Definitional unfolding of `utScalarVar`. -/
theorem utScalarVar_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utScalarVar g κ xbar P =
      ∑ i : Fin (2 * n + 1),
        utWeight n κ i * (g (utSigmaPoint κ xbar P i) - utScalarMean g κ xbar P) ^ 2 :=
  rfl

@[simp, grind =]
theorem utScalarVar_zero {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utScalarVar (fun _ ↦ 0) κ xbar P = 0 := by
  simp [utScalarVar_def]

/-! ### Fundamental exactness and positivity theorems -/

private theorem sum_col_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ j : Fin n, Matrix.vecMulVec (fun r ↦ M r j) (fun r ↦ M r j) = M * Mᵀ := by
  ext r s
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

private theorem sum_utWeight_mul_offset {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) :
    ∑ i : Fin (2 * n + 1), utWeight n κ i * (utSigmaPoint κ xbar P i r - xbar r) = 0 := by
  rw [sum_fin_two_mul_add_one]
  simp

/-- The unscented transform mean of a constant function is that constant. -/
theorem utMean_const {n m : ℕ} {κ : ℝ} (hκ : (n : ℝ) + κ ≠ 0)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (c : Fin m → ℝ) :
    utMean (fun _ ↦ c) κ xbar P = c := by
  rw [utMean_def, ← Finset.sum_smul, sum_utWeight n hκ, one_smul]

/-- The unscented transform mean of the identity map recovers `xbar`. -/
theorem utMean_id {n : ℕ} {κ : ℝ} (hκ : (n : ℝ) + κ ≠ 0)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    utMean id κ xbar P = xbar := by
  ext r
  rw [utMean_apply]
  have hdiff :
      ∑ i : Fin (2 * n + 1), utWeight n κ i * utSigmaPoint κ xbar P i r - xbar r =
        ∑ i : Fin (2 * n + 1), utWeight n κ i * (utSigmaPoint κ xbar P i r - xbar r) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_utWeight n hκ, one_mul]
  have hzero := sum_utWeight_mul_offset κ xbar P r
  simp only [id_eq]
  linarith

/-- The unscented transform covariance of the identity map recovers `P`. -/
theorem utCov_id {n : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    utCov id κ xbar P = P := by
  have hne : (n : ℝ) + κ ≠ 0 := hκ.ne'
  rw [utCov_def, utMean_id hne xbar P, sum_fin_two_mul_add_one]
  simp only [id_eq, utSigmaPoint_zero, sub_self, Matrix.vecMulVec_zero, smul_zero, zero_add,
    utWeight_utPosIdx, utWeight_utNegIdx, utSigmaPoint_utPosIdx, utSigmaPoint_utNegIdx,
    add_sub_cancel_left, sub_sub_cancel_left]
  have hneg : ∀ j : Fin n,
      Matrix.vecMulVec (-(fun r ↦ utSqrtMatrix κ P r j)) (-(fun r ↦ utSqrtMatrix κ P r j)) =
        Matrix.vecMulVec (fun r ↦ utSqrtMatrix κ P r j) (fun r ↦ utSqrtMatrix κ P r j) := by
    intro j
    ext r s
    simp [Matrix.vecMulVec_apply]
  simp_rw [hneg, ← two_smul ℝ, smul_smul]
  have hcoeff : 2 * (1 / (2 * ((n : ℝ) + κ))) = ((n : ℝ) + κ)⁻¹ := by
    field_simp
  simp_rw [hcoeff, ← Finset.smul_sum, sum_col_vecMulVec,
    utSqrtMatrix_mul_transpose hP hκ.le, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The unscented transform mean of an affine map `x ↦ A x + b` is exact: `A \bar{x} + b`. -/
theorem utMean_affine {n m : ℕ} {κ : ℝ} (hκ : (n : ℝ) + κ ≠ 0)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    utMean (fun x ↦ A.mulVec x + b) κ xbar P = A.mulVec xbar + b := by
  ext r
  rw [utMean_apply, Pi.add_apply]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_utWeight n hκ,
    one_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  have hmean := congr_fun (utMean_id hκ xbar P) c
  rw [utMean_apply] at hmean
  simp only [id_eq] at hmean
  calc
    ∑ i : Fin (2 * n + 1), utWeight n κ i * (A r c * utSigmaPoint κ xbar P i c)
      = A r c * ∑ i : Fin (2 * n + 1), utWeight n κ i * utSigmaPoint κ xbar P i c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ ↦ by ring)
    _ = A r c * xbar c := by rw [hmean]

/-- The unscented transform covariance of an affine map `x ↦ A x + b` is exact: `A P Aᵀ`. -/
theorem utCov_affine {n m : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    utCov (fun x ↦ A.mulVec x + b) κ xbar P = A * P * Aᵀ := by
  have hne : (n : ℝ) + κ ≠ 0 := hκ.ne'
  have hcov : utCov id κ xbar P = P := utCov_id hκ xbar hP
  let dx : Fin (2 * n + 1) → Fin n → ℝ := fun i ↦ utSigmaPoint κ xbar P i - xbar
  ext r s
  rw [utCov_apply, utMean_affine hne xbar P A b]
  have hsub : ∀ (i : Fin (2 * n + 1)) (t : Fin m),
      (A.mulVec (utSigmaPoint κ xbar P i) + b) t - (A.mulVec xbar + b) t = A.mulVec (dx i) t := by
    intro i t
    simp only [dx, Pi.add_apply, add_sub_add_right_eq_sub, Matrix.mulVec_sub, Pi.sub_apply]
  have hid : ∀ p q : Fin n, ∑ i : Fin (2 * n + 1), utWeight n κ i * (dx i p * dx i q) = P p q := by
    intro p q; have h := congr_fun (congr_fun hcov p) q
    rw [utCov_apply, utMean_id hne xbar P] at h; simpa only [id_eq, dx, Pi.sub_apply] using h
  calc
    ∑ i : Fin (2 * n + 1), utWeight n κ i *
          (((A.mulVec (utSigmaPoint κ xbar P i) + b) r - (A.mulVec xbar + b) r) *
            ((A.mulVec (utSigmaPoint κ xbar P i) + b) s - (A.mulVec xbar + b) s))
      = ∑ i : Fin (2 * n + 1), utWeight n κ i *
          ((∑ p : Fin n, A r p * dx i p) * ∑ q : Fin n, A s q * dx i q) := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [hsub i r, hsub i s]; simp [Matrix.mulVec, dotProduct]
    _ = ∑ p : Fin n, ∑ q : Fin n, A r p * A s q *
          ∑ i : Fin (2 * n + 1), utWeight n κ i * (dx i p * dx i q) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ ↦ ?_); rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun q _ ↦ Finset.sum_congr rfl (fun i _ ↦ by ring))
    _ = ∑ p : Fin n, ∑ q : Fin n, A r p * A s q * P p q := by simp_rw [hid]
    _ = (A * P * Aᵀ) r s := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun p _ ↦ Finset.sum_congr rfl (fun q _ ↦ by ring))

private theorem expand_quadratic {n : ℕ} (xbar : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ) (x : Fin n → ℝ) :
    dotProduct x (Q.mulVec x) + dotProduct c x + d =
      (dotProduct xbar (Q.mulVec xbar) + dotProduct c xbar + d) +
        ∑ p : Fin n,
          ((Q.mulVec xbar) p + (Qᵀ.mulVec xbar) p + c p) * (x p - xbar p) +
        ∑ p : Fin n, ∑ q : Fin n, Q p q * ((x p - xbar p) * (x q - xbar q)) := by
  have hq : dotProduct x (Q.mulVec x) =
      dotProduct xbar (Q.mulVec xbar) +
        ∑ p : Fin n, ((Q.mulVec xbar) p + (Qᵀ.mulVec xbar) p) * (x p - xbar p) +
        ∑ p : Fin n, ∑ q : Fin n, Q p q * ((x p - xbar p) * (x q - xbar q)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul, add_mul]
    rw [Finset.sum_add_distrib]
    have hswap :
        ∑ p : Fin n, ∑ q : Fin n, Q q p * xbar q * (x p - xbar p) =
          ∑ p : Fin n, ∑ q : Fin n, Q p q * xbar p * (x q - xbar q) := by
      rw [Finset.sum_comm]
    rw [hswap]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    refine Finset.sum_congr rfl (fun q _ ↦ by ring)
  have hc : dotProduct c x = dotProduct c xbar + ∑ p : Fin n, c p * (x p - xbar p) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ ↦ by ring)
  rw [hq, hc]
  have hlin :
      ∑ p : Fin n, ((Q.mulVec xbar) p + (Qᵀ.mulVec xbar) p + c p) * (x p - xbar p) =
        (∑ p : Fin n, ((Q.mulVec xbar) p + (Qᵀ.mulVec xbar) p) * (x p - xbar p)) +
          ∑ p : Fin n, c p * (x p - xbar p) := by
    simp only [add_mul, Finset.sum_add_distrib]
  linarith

/-- The unscented transform scalar mean of any quadratic function `xᵀ Q x + cᵀ x + d` is exact:
`\bar{x}ᵀ Q \bar{x} + cᵀ \bar{x} + d + \mathrm{tr}(Q P)`. -/
theorem utScalarMean_quadratic {n : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ) :
    utScalarMean (fun x ↦ dotProduct x (Q.mulVec x) + dotProduct c x + d) κ xbar P =
      dotProduct xbar (Q.mulVec xbar) + dotProduct c xbar + d + (Q * P).trace := by
  have hne : (n : ℝ) + κ ≠ 0 := hκ.ne'
  have hcov : utCov id κ xbar P = P := utCov_id hκ xbar hP
  let dx : Fin (2 * n + 1) → Fin n → ℝ := fun i p ↦ utSigmaPoint κ xbar P i p - xbar p
  let g0 : Fin n → ℝ := fun p ↦ (Q.mulVec xbar) p + (Qᵀ.mulVec xbar) p + c p
  have hmean : ∀ p : Fin n, ∑ i : Fin (2 * n + 1), utWeight n κ i * dx i p = 0 :=
    sum_utWeight_mul_offset κ xbar P
  have hquad_cov : ∀ p q : Fin n,
      ∑ i : Fin (2 * n + 1), utWeight n κ i * (dx i p * dx i q) = P p q := by
    intro p q
    have h := congr_fun (congr_fun hcov p) q
    rw [utCov_apply, utMean_id hne xbar P] at h
    simpa only [id_eq, dx] using h
  rw [utScalarMean_def]
  have hsum_split :
      ∑ i : Fin (2 * n + 1),
          utWeight n κ i *
            (dotProduct (utSigmaPoint κ xbar P i) (Q.mulVec (utSigmaPoint κ xbar P i)) +
              dotProduct c (utSigmaPoint κ xbar P i) + d) =
        (∑ i : Fin (2 * n + 1),
            utWeight n κ i * (dotProduct xbar (Q.mulVec xbar) + dotProduct c xbar + d)) +
          (∑ i : Fin (2 * n + 1), utWeight n κ i * ∑ p : Fin n, g0 p * dx i p) +
          ∑ i : Fin (2 * n + 1),
            utWeight n κ i * ∑ p : Fin n, ∑ q : Fin n, Q p q * (dx i p * dx i q) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [expand_quadratic xbar Q c d (utSigmaPoint κ xbar P i)]
    simp only [dx, g0]
    ring
  rw [hsum_split]
  have hconst : ∑ i : Fin (2 * n + 1),
      utWeight n κ i * (dotProduct xbar (Q.mulVec xbar) + dotProduct c xbar + d) =
        dotProduct xbar (Q.mulVec xbar) + dotProduct c xbar + d := by
    rw [← Finset.sum_mul, sum_utWeight n hne, one_mul]
  have hlin0 :
      ∑ i : Fin (2 * n + 1), utWeight n κ i * ∑ p : Fin n, g0 p * dx i p = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun p _ ↦ ?_)
    have hfac : ∑ i : Fin (2 * n + 1), utWeight n κ i * (g0 p * dx i p) =
        g0 p * ∑ i : Fin (2 * n + 1), utWeight n κ i * dx i p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    rw [hfac, hmean p, mul_zero]
  have htr : ∑ i : Fin (2 * n + 1),
      utWeight n κ i * ∑ p : Fin n, ∑ q : Fin n, Q p q * (dx i p * dx i q) = (Q * P).trace := by
    have hsymm : ∀ p q : Fin n, P p q = P q p := fun p q ↦ by
      have h := congr_fun (congr_fun hP.isHermitian.eq q) p; simpa using h
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ p : Fin n,
        ∑ i : Fin (2 * n + 1), ∑ q : Fin n, utWeight n κ i * (Q p q * (dx i p * dx i q)) =
          ∑ q : Fin n, Q p q * P q p := by
      intro p; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ ↦ ?_)
      have hfac : ∑ i : Fin (2 * n + 1), utWeight n κ i * (Q p q * (dx i p * dx i q)) =
          Q p q * ∑ i : Fin (2 * n + 1), utWeight n κ i * (dx i p * dx i q) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ ↦ by ring)
      rw [hfac, hquad_cov p q, hsymm p q]
    simp_rw [hinner]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hconst, hlin0, add_zero, htr]

/-- The unscented transform scalar mean of the squared Euclidean distance `\sum_r (x_r - a_r)^2`
equals `\sum_r (\bar{x}_r - a_r)^2 + \mathrm{tr}(P)`. -/
theorem utScalarMean_sq_norm_sub {n : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (a : Fin n → ℝ) :
    utScalarMean (fun x ↦ ∑ r : Fin n, (x r - a r) ^ 2) κ xbar P =
      (∑ r : Fin n, (xbar r - a r) ^ 2) + P.trace := by
  have heq : (fun x : Fin n → ℝ ↦ ∑ r : Fin n, (x r - a r) ^ 2) =
      (fun x ↦ dotProduct x ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec x) +
        dotProduct ((-2 : ℝ) • a) x + dotProduct a a) := by
    funext x
    simp only [Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ ↦ by ring)
  rw [heq, utScalarMean_quadratic hκ xbar hP 1 ((-2 : ℝ) • a) (dotProduct a a), Matrix.one_mul]
  have hx := congr_fun heq xbar
  rw [← hx]

/-- The unscented transform covariance matrix is positive semidefinite whenever all weights are
nonnegative (`n + κ > 0` and `κ ≥ 0`). -/
theorem utCov_posSemidef {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    {κ : ℝ} (hn : 0 < (n : ℝ) + κ) (hκ : 0 ≤ κ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (utCov f κ xbar P).PosSemidef := by
  rw [utCov_def]
  refine Matrix.posSemidef_sum Finset.univ (fun i _ ↦ ?_)
  have hw : 0 ≤ utWeight n κ i := utWeight_nonneg_of_nonneg hn hκ i
  have hv :
      (Matrix.vecMulVec
        (f (utSigmaPoint κ xbar P i) - utMean f κ xbar P)
        (f (utSigmaPoint κ xbar P i) - utMean f κ xbar P)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star
      (f (utSigmaPoint κ xbar P i) - utMean f κ xbar P)
  exact hv.smul hw

/-- The unscented transform scalar variance is nonnegative whenever all weights are nonnegative
(`n + κ > 0` and `κ ≥ 0`). -/
theorem utScalarVar_nonneg {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    {κ : ℝ} (hn : 0 < (n : ℝ) + κ) (hκ : 0 ≤ κ)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ utScalarVar g κ xbar P := by
  rw [utScalarVar_def]
  exact Finset.sum_nonneg (fun i _ ↦
    mul_nonneg (utWeight_nonneg_of_nonneg hn hκ i) (sq_nonneg _))

/-- The unscented transform covariance of a constant map vanishes. -/
theorem utCov_const_eq_zero {n m : ℕ} {κ : ℝ} (hκ : (n : ℝ) + κ ≠ 0)
    (xbar : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (c : Fin m → ℝ) :
    utCov (fun _ ↦ c) κ xbar P = 0 := by
  rw [utCov_def, utMean_const hκ xbar P c]
  simp

/-- At zero input covariance, the unscented transform mean evaluates `f` at `xbar`. -/
theorem utMean_zero_cov {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    {κ : ℝ} (hκ : (n : ℝ) + κ ≠ 0) (xbar : Fin n → ℝ) :
    utMean f κ xbar 0 = f xbar := by
  rw [utMean_def]
  simp only [utSigmaPoint_zero_cov, ← Finset.sum_smul, sum_utWeight n hκ, one_smul]

/-- At zero input covariance, the unscented transform covariance vanishes. -/
theorem utCov_zero_cov {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    {κ : ℝ} (hκ : (n : ℝ) + κ ≠ 0) (xbar : Fin n → ℝ) :
    utCov f κ xbar 0 = 0 := by
  rw [utCov_def, utMean_zero_cov f hκ xbar]
  simp

/-! ### Independent product-space unscented transform -/

/-- Product-space unscented transform mean over independent state and uncertainty sigma points:
`\sum_{i=0}^{2 n_x} \sum_{j=0}^{2 n_w} c_x^{(i)} c_w^{(j)} f(\mathcal{X}^{(i)}, \mathcal{W}^{(j)})`.
-/
noncomputable def utProdMean {nx nw m : ℕ}
    (f : (Fin nx → ℝ) → (Fin nw → ℝ) → (Fin m → ℝ))
    (κx : ℝ) (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (κw : ℝ) (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) : Fin m → ℝ :=
  ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
    (utWeight nx κx i * utWeight nw κw j) •
      f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j)

/-- Definitional unfolding of `utProdMean`. -/
theorem utProdMean_def {nx nw m : ℕ}
    (f : (Fin nx → ℝ) → (Fin nw → ℝ) → (Fin m → ℝ))
    (κx : ℝ) (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (κw : ℝ) (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) :
    utProdMean f κx xbar P κw wbar R =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        (utWeight nx κx i * utWeight nw κw j) •
          f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) :=
  rfl

@[simp, grind =]
theorem utProdMean_apply {nx nw m : ℕ}
    (f : (Fin nx → ℝ) → (Fin nw → ℝ) → (Fin m → ℝ))
    (κx : ℝ) (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (κw : ℝ) (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) (r : Fin m) :
    utProdMean f κx xbar P κw wbar R r =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j *
          f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) r := by
  simp [utProdMean_def, Finset.sum_apply]

/-- Product-space unscented transform covariance over independent state and uncertainty sigma
points. -/
noncomputable def utProdCov {nx nw m : ℕ}
    (f : (Fin nx → ℝ) → (Fin nw → ℝ) → (Fin m → ℝ))
    (κx : ℝ) (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (κw : ℝ) (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  let ybar := utProdMean f κx xbar P κw wbar R
  ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
    (utWeight nx κx i * utWeight nw κw j) •
      Matrix.vecMulVec
        (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) - ybar)
        (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) - ybar)

/-- Definitional unfolding of `utProdCov`. -/
theorem utProdCov_def {nx nw m : ℕ}
    (f : (Fin nx → ℝ) → (Fin nw → ℝ) → (Fin m → ℝ))
    (κx : ℝ) (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (κw : ℝ) (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) :
    utProdCov f κx xbar P κw wbar R =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        (utWeight nx κx i * utWeight nw κw j) •
          Matrix.vecMulVec
            (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) -
              utProdMean f κx xbar P κw wbar R)
            (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) -
              utProdMean f κx xbar P κw wbar R) :=
  rfl

@[simp, grind =]
theorem utProdCov_apply {nx nw m : ℕ}
    (f : (Fin nx → ℝ) → (Fin nw → ℝ) → (Fin m → ℝ))
    (κx : ℝ) (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (κw : ℝ) (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) (r s : Fin m) :
    utProdCov f κx xbar P κw wbar R r s =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j *
          ((f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) r -
              utProdMean f κx xbar P κw wbar R r) *
            (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) s -
              utProdMean f κx xbar P κw wbar R s)) := by
  simp [utProdCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The product weights `c_x^{(i)} c_w^{(j)}` sum to `1` whenever `n_x + κ_x ≠ 0` and
`n_w + κ_w ≠ 0`. -/
theorem sum_utWeight_prod (nx nw : ℕ) {κx κw : ℝ}
    (hx : (nx : ℝ) + κx ≠ 0) (hw : (nw : ℝ) + κw ≠ 0) :
    ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      utWeight nx κx i * utWeight nw κw j = 1 := by
  simp_rw [← Finset.mul_sum, sum_utWeight nw hw, mul_one, sum_utWeight nx hx]

private theorem sum_utWeight_prod_left {nx nw : ℕ} {κx κw : ℝ} (hw : (nw : ℝ) + κw ≠ 0)
    (u : Fin (2 * nx + 1) → ℝ) :
    ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j * u i =
      ∑ i : Fin (2 * nx + 1), utWeight nx κx i * u i := by
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  calc
    ∑ j : Fin (2 * nw + 1), utWeight nx κx i * utWeight nw κw j * u i
      = (∑ j : Fin (2 * nw + 1), utWeight nw κw j) * (utWeight nx κx i * u i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    _ = utWeight nx κx i * u i := by rw [sum_utWeight nw hw, one_mul]

private theorem sum_utWeight_prod_right {nx nw : ℕ} {κx κw : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (v : Fin (2 * nw + 1) → ℝ) :
    ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j * v j =
      ∑ j : Fin (2 * nw + 1), utWeight nw κw j * v j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  calc
    ∑ i : Fin (2 * nx + 1), utWeight nx κx i * utWeight nw κw j * v j
      = (∑ i : Fin (2 * nx + 1), utWeight nx κx i) * (utWeight nw κw j * v j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ ↦ by ring)
    _ = utWeight nw κw j * v j := by rw [sum_utWeight nx hx, one_mul]

/-- The product-space unscented transform mean is exact on jointly affine maps
`(x, w) ↦ A x + B w + b`. -/
theorem utProdMean_affine {nx nw m : ℕ} {κx κw : ℝ}
    (hx : (nx : ℝ) + κx ≠ 0) (hw : (nw : ℝ) + κw ≠ 0)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ)
    (A : Matrix (Fin m) (Fin nx) ℝ) (B : Matrix (Fin m) (Fin nw) ℝ) (b : Fin m → ℝ) :
    utProdMean (fun x w ↦ A.mulVec x + B.mulVec w + b) κx xbar P κw wbar R =
      A.mulVec xbar + B.mulVec wbar + b := by
  have hAx := utMean_affine hx xbar P A 0
  have hBw := utMean_affine hw wbar R B 0
  simp only [add_zero] at hAx hBw
  ext r
  rw [utProdMean_apply]
  have hterm : ∀ i j,
      utWeight nx κx i * utWeight nw κw j *
          (A.mulVec (utSigmaPoint κx xbar P i) r +
            B.mulVec (utSigmaPoint κw wbar R j) r + b r) =
        utWeight nx κx i * utWeight nw κw j * A.mulVec (utSigmaPoint κx xbar P i) r +
          utWeight nx κx i * utWeight nw κw j * B.mulVec (utSigmaPoint κw wbar R j) r +
          utWeight nx κx i * utWeight nw κw j * b r := by
    intro i j; ring
  simp only [Pi.add_apply, hterm, Finset.sum_add_distrib]
  rw [sum_utWeight_prod_left hw, sum_utWeight_prod_right hx]
  have h1 := congr_fun hAx r
  have h2 := congr_fun hBw r
  rw [utMean_apply] at h1 h2
  have h3 :
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
          utWeight nx κx i * utWeight nw κw j * b r = b r := by
    simp_rw [← Finset.sum_mul, sum_utWeight_prod nx nw hx hw, one_mul]
  rw [h1, h2, h3]

/-- The product-space unscented transform covariance is exact on jointly affine maps
`(x, w) ↦ A x + B w + b` with independent covariance blocks: `A P Aᵀ + B R Bᵀ`. -/
theorem utProdCov_affine {nx nw m : ℕ} {κx κw : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hw : 0 < (nw : ℝ) + κw)
    (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosSemidef)
    (wbar : Fin nw → ℝ) {R : Matrix (Fin nw) (Fin nw) ℝ} (hR : R.PosSemidef)
    (A : Matrix (Fin m) (Fin nx) ℝ) (B : Matrix (Fin m) (Fin nw) ℝ) (b : Fin m → ℝ) :
    utProdCov (fun x w ↦ A.mulVec x + B.mulVec w + b) κx xbar P κw wbar R =
      A * P * Aᵀ + B * R * Bᵀ := by
  have hne_x : (nx : ℝ) + κx ≠ 0 := hx.ne'
  have hne_w : (nw : ℝ) + κw ≠ 0 := hw.ne'
  have hAx_mean : utMean (fun x ↦ A.mulVec x) κx xbar P = A.mulVec xbar := by
    simpa only [add_zero] using utMean_affine hne_x xbar P A 0
  have hBw_mean : utMean (fun w ↦ B.mulVec w) κw wbar R = B.mulVec wbar := by
    simpa only [add_zero] using utMean_affine hne_w wbar R B 0
  have hAx_cov : utCov (fun x ↦ A.mulVec x) κx xbar P = A * P * Aᵀ := by
    simpa only [add_zero] using utCov_affine hx xbar hP A 0
  have hBw_cov : utCov (fun w ↦ B.mulVec w) κw wbar R = B * R * Bᵀ := by
    simpa only [add_zero] using utCov_affine hw wbar hR B 0
  have hAx_zero : ∀ t : Fin m, ∑ i : Fin (2 * nx + 1),
      utWeight nx κx i * (A.mulVec (utSigmaPoint κx xbar P i) t - A.mulVec xbar t) = 0 := by
    intro t
    have hm := congr_fun hAx_mean t
    rw [utMean_apply] at hm
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_utWeight nx hne_x, one_mul,
      hm, sub_self]
  have hBw_zero : ∀ t : Fin m, ∑ j : Fin (2 * nw + 1),
      utWeight nw κw j * (B.mulVec (utSigmaPoint κw wbar R j) t - B.mulVec wbar t) = 0 := by
    intro t
    have hm := congr_fun hBw_mean t
    rw [utMean_apply] at hm
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_utWeight nw hne_w, one_mul,
      hm, sub_self]
  ext r s
  rw [utProdCov_apply, utProdMean_affine hne_x hne_w xbar P wbar R A B b, Matrix.add_apply]
  let dx : Fin (2 * nx + 1) → Fin m → ℝ :=
    fun i t ↦ A.mulVec (utSigmaPoint κx xbar P i) t - A.mulVec xbar t
  let dw : Fin (2 * nw + 1) → Fin m → ℝ :=
    fun j t ↦ B.mulVec (utSigmaPoint κw wbar R j) t - B.mulVec wbar t
  have hsplit : ∀ i j,
      utWeight nx κx i * utWeight nw κw j *
          (((A.mulVec (utSigmaPoint κx xbar P i) + B.mulVec (utSigmaPoint κw wbar R j) + b) r -
              (A.mulVec xbar + B.mulVec wbar + b) r) *
            ((A.mulVec (utSigmaPoint κx xbar P i) + B.mulVec (utSigmaPoint κw wbar R j) + b) s -
              (A.mulVec xbar + B.mulVec wbar + b) s)) =
        utWeight nx κx i * utWeight nw κw j * (dx i r * dx i s) +
          utWeight nx κx i * utWeight nw κw j * (dx i r * dw j s) +
          utWeight nx κx i * utWeight nw κw j * (dw j r * dx i s) +
          utWeight nx κx i * utWeight nw κw j * (dw j r * dw j s) := by
    intro i j; simp only [dx, dw, Pi.add_apply]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      utWeight nx κx i * utWeight nw κw j * (dx i r * dx i s) = (A * P * Aᵀ) r s := by
    rw [sum_utWeight_prod_left hne_w]
    have h := congr_fun (congr_fun hAx_cov r) s
    rwa [utCov_apply, hAx_mean] at h
  have h2 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      utWeight nx κx i * utWeight nw κw j * (dx i r * dw j s) = 0 := by
    refine Finset.sum_eq_zero (fun i _ ↦ ?_)
    have hfac : ∑ j : Fin (2 * nw + 1), utWeight nx κx i * utWeight nw κw j * (dx i r * dw j s) =
        utWeight nx κx i * dx i r * ∑ j : Fin (2 * nw + 1), utWeight nw κw j * dw j s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [hfac, hBw_zero s, mul_zero]
  have h3 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      utWeight nx κx i * utWeight nw κw j * (dw j r * dx i s) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ ↦ ?_)
    have hfac : ∑ i : Fin (2 * nx + 1), utWeight nx κx i * utWeight nw κw j * (dw j r * dx i s) =
        utWeight nw κw j * dw j r * ∑ i : Fin (2 * nx + 1), utWeight nx κx i * dx i s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    rw [hfac, hAx_zero s, mul_zero]
  have h4 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      utWeight nx κx i * utWeight nw κw j * (dw j r * dw j s) = (B * R * Bᵀ) r s := by
    rw [sum_utWeight_prod_right hne_x]
    have h := congr_fun (congr_fun hBw_cov r) s
    rwa [utCov_apply, hBw_mean] at h
  rw [h1, h2, h3, h4, add_zero, add_zero]

/-- The product-space unscented transform covariance is positive semidefinite whenever both sets
of sigma-point weights are nonnegative. -/
theorem utProdCov_posSemidef {nx nw m : ℕ}
    (f : (Fin nx → ℝ) → (Fin nw → ℝ) → (Fin m → ℝ))
    {κx κw : ℝ} (hnx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx)
    (hnw : 0 < (nw : ℝ) + κw) (hκw : 0 ≤ κw)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (wbar : Fin nw → ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) :
    (utProdCov f κx xbar P κw wbar R).PosSemidef := by
  rw [utProdCov_def]
  refine Matrix.posSemidef_sum Finset.univ (fun i _ ↦ ?_)
  refine Matrix.posSemidef_sum Finset.univ (fun j _ ↦ ?_)
  have hw : 0 ≤ utWeight nx κx i * utWeight nw κw j :=
    mul_nonneg (utWeight_nonneg_of_nonneg hnx hκx i) (utWeight_nonneg_of_nonneg hnw hκw j)
  have hv :
      (Matrix.vecMulVec
        (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) -
          utProdMean f κx xbar P κw wbar R)
        (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) -
          utProdMean f κx xbar P κw wbar R)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star
      (f (utSigmaPoint κx xbar P i) (utSigmaPoint κw wbar R j) -
        utProdMean f κx xbar P κw wbar R)
  exact hv.smul hw

/-! ### Bridge to multivariate Gaussian laws -/

private theorem toEuclideanLin_toLp_add {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (b : Fin m → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 x) + WithLp.toLp 2 b = WithLp.toLp 2 (A.mulVec x + b) := by
  ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct]

/-- For an affine map `x ↦ A x + b`, the Gaussian law constructed from the unscented transform
mean and covariance coincides identically with the exact affine pushforward of
`multivariateGaussian (WithLp.toLp 2 xbar) P`. -/
theorem map_affine_multivariateGaussian_eq_ut {n m : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 xbar) P).map
        (fun x ↦ A.toEuclideanLin x + WithLp.toLp 2 b) =
      multivariateGaussian
        (WithLp.toLp 2 (utMean (fun x ↦ A.mulVec x + b) κ xbar P))
        (utCov (fun x ↦ A.mulVec x + b) κ xbar P) := by
  rw [TauCeti.Probability.map_affine_multivariateGaussian (WithLp.toLp 2 xbar) hP A
      (WithLp.toLp 2 b),
    utMean_affine hκ.ne' xbar P A b, utCov_affine hκ xbar hP A b, toEuclideanLin_toLp_add]

/-- The Bochner mean of an affine image of `multivariateGaussian (WithLp.toLp 2 xbar) P` agrees
with `utMean`. -/
theorem integral_map_affine_multivariateGaussian_eq_utMean {n m : ℕ} {κ : ℝ}
    (hκ : 0 < (n : ℝ) + κ) (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∫ y, y ∂(multivariateGaussian (WithLp.toLp 2 xbar) P).map
        (fun x ↦ A.toEuclideanLin x + WithLp.toLp 2 b) =
      WithLp.toLp 2 (utMean (fun x ↦ A.mulVec x + b) κ xbar P) := by
  rw [map_affine_multivariateGaussian_eq_ut hκ xbar hP A b, integral_id_multivariateGaussian]

/-- The covariance matrix of an affine image of `multivariateGaussian (WithLp.toLp 2 xbar) P`
agrees with `utCov`. -/
theorem covMatrix_map_affine_multivariateGaussian_eq_utCov {n m : ℕ} {κ : ℝ}
    (hκ : 0 < (n : ℝ) + κ) (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.covMatrix
        ((multivariateGaussian (WithLp.toLp 2 xbar) P).map
          (fun x ↦ A.toEuclideanLin x + WithLp.toLp 2 b)) =
      utCov (fun x ↦ A.mulVec x + b) κ xbar P := by
  have hcov_psd : (utCov (fun x ↦ A.mulVec x + b) κ xbar P).PosSemidef := by
    rw [utCov_affine hκ xbar hP A b]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.mul_mul_conjTranspose_same A
  rw [map_affine_multivariateGaussian_eq_ut hκ xbar hP A b,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hcov_psd]

/-- At zero input covariance, the Gaussian approximation produced by the unscented transform is
the Dirac point mass at `f xbar`. -/
theorem multivariateGaussian_utZeroCov_eq_dirac {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ)) {κ : ℝ} (hκ : (n : ℝ) + κ ≠ 0) (xbar : Fin n → ℝ) :
    multivariateGaussian (WithLp.toLp 2 (utMean f κ xbar 0)) (utCov f κ xbar 0) =
      Measure.dirac (WithLp.toLp 2 (f xbar)) := by
  rw [utMean_zero_cov f hκ xbar, utCov_zero_cov f hκ xbar,
    TauCeti.Probability.multivariateGaussian_zero_right]

end Papers.arxiv_2202_12158
