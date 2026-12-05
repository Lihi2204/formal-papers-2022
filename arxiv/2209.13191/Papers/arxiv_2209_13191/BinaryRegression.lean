module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Han Cui, "D-optimal Approximate
   Design for Binary Regression and Quantal Response in Toxicology Studies", arXiv:2209.13191
   (v1), https://arxiv.org/abs/2209.13191. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.OptimalDesign.Basic
public import PaperLib.Statistics.OptimalDesign.KieferWolfowitz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binary Regression, Fisher Information, and D-Optimality Preliminaries

This module formalizes Section 1.3 (`sec:binary_reg`) of Elvis Han Cui, *D-optimal Approximate
Design for Binary Regression and Quantal Response in Toxicology Studies* (`arXiv:2209.13191v1`),
under standard Lean axioms:

1. **Binary exponential-family model and Fisher weights**:
   the Bernoulli exponential-family density `binaryBernoulliDensity`, its pointwise equivalence to
   the Bernoulli PMF on `{0, 1}`, score differentiation with respect to the linear predictor `η`,
   score mean zero, Fisher information expectation (`score_sq_expectation_eq` and
   `neg_secondDeriv_expectation_eq_fisherWeight`), single-point Fisher matrix
   `singlePointFisher_eq_smul_elemInfoMatrix`, `fisherWeight`, `binaryRegressor`, and
   `binaryInfoMatrix` matching `eq:fisher_info_binary_reg`.
2. **Equal weights at `k`-point D-optimal designs (`thm:property_d_optim`)**:
   the square matrix factorization `weightedElemSum_eq_mul_diagonal_mul_transpose`, determinant
   factorization `det_weightedElemSum`, AM–GM optimality inequality and equality characterization
   `property_d_optim`, and the `DiscreteDesign` consequences `property_d_optim_discreteDesign` and
   `property_d_optim_of_isLocallyDOptimal`.
3. **Kiefer–Wolfowitz equivalence theorem for binary regression (`thm:equivalence`)**:
   the sensitivity function `sensitivity`, the repaired `arg max` equivalence theorem
   `equivalence_theorem`, and vanishing of sensitivity on the optimal support
   `sensitivity_eq_zero_of_mem_support`.

## Main declarations

* `binaryBernoulliDensity`, `binaryBernoulliDensity_eq_pmf`,
  `hasDerivAt_log_binaryBernoulliDensity`, `fisherWeight`, `binaryRegressor`, `binaryInfoMatrix`,
  `binaryInfoMatrix_eq_sum`.
* `weightedElemSum`, `weightedElemSum_eq_mul_diagonal_mul_transpose`, `det_weightedElemSum`,
  `property_d_optim`, `property_d_optim_discreteDesign`.
* `sensitivity`, `equivalence_theorem`, `sensitivity_eq_zero_of_mem_support`.

## Source correspondence

From `OptimalDesign.tex` (`arXiv:2209.13191v1`), Section 1.3 (`sec:binary_reg`):

- Density & score (`L145-162`, `eq:fisher_info_binary_reg`): `binaryBernoulliDensity`,
  `binaryBernoulliDensity_eq_pmf`, `hasDerivAt_log_binaryBernoulliDensity`, `fisherWeight`,
  `binaryRegressor`, `binaryInfoMatrix`, `binaryInfoMatrix_eq_sum`.
- Lemma 1 (`thm:property_d_optim`, `L205-229`): `weightedElemSum`,
  `weightedElemSum_eq_mul_diagonal_mul_transpose`, `det_weightedElemSum`, `property_d_optim`,
  `property_d_optim_discreteDesign`.
- Theorem 1 (`thm:equivalence`, `L231-240`): `sensitivity`, `equivalence_theorem`,
  `sensitivity_eq_zero_of_mem_support`.

## Formalization Notes

Item 1 of Theorem 1 (`thm:equivalence`) in the source preprint prints `\arg\min_\xi` where
D-optimality maximizes `\det M(\xi)` (as stated in `L203` and Table 1); `equivalence_theorem`
uses the corrected `arg max` formulation via `ProbabilityTheory.IsLocallyDOptimal`.
-/

public section

open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2209_13191

/-! ### 1. Binary Exponential-Family Density and Fisher Information -/

section BinaryExponentialFamily

/-- Exponential-family binary regression density `exp(y * log(π / (1 - π)) + log(1 - π))`
evaluated at response `y : ℝ` and success probability `π : ℝ`. -/
noncomputable def binaryBernoulliDensity (y π : ℝ) : ℝ :=
  Real.exp (y * Real.log (π / (1 - π)) + Real.log (1 - π))

theorem binaryBernoulliDensity_def :
    binaryBernoulliDensity =
      fun y π ↦ Real.exp (y * Real.log (π / (1 - π)) + Real.log (1 - π)) := by rfl

@[simp]
theorem binaryBernoulliDensity_apply (y π : ℝ) :
    binaryBernoulliDensity y π =
      Real.exp (y * Real.log (π / (1 - π)) + Real.log (1 - π)) := by rfl

theorem binaryBernoulliDensity_pos (y π : ℝ) : 0 < binaryBernoulliDensity y π :=
  Real.exp_pos _

theorem log_binaryBernoulliDensity (y π : ℝ) :
    Real.log (binaryBernoulliDensity y π) =
      y * Real.log (π / (1 - π)) + Real.log (1 - π) :=
  Real.log_exp _

/-- For `π ∈ (0, 1)` and `y ∈ {0, 1}`, `binaryBernoulliDensity y π` equals the Bernoulli PMF
`π^y (1 - π)^(1 - y)`. -/
theorem binaryBernoulliDensity_eq_pmf {y π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hy : y = 0 ∨ y = 1) :
    binaryBernoulliDensity y π = if y = 1 then π else 1 - π := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  rcases hy with rfl | rfl
  · simp [binaryBernoulliDensity_apply, Real.exp_log h1π]
  · simp only [binaryBernoulliDensity_apply, one_mul, ↓reduceIte]
    rw [← Real.log_mul (div_pos hπ0 h1π).ne' h1π.ne', div_mul_cancel₀ _ h1π.ne',
      Real.exp_log hπ0]

/-- Derivative of the binary log-likelihood `y * log(F s / (1 - F s)) + log(1 - F s)` with
respect to the linear predictor `η` at `F η ∈ (0, 1)`. -/
theorem hasDerivAt_log_binaryBernoulliDensity {F f : ℝ → ℝ} {η : ℝ} (y : ℝ)
    (hF : HasDerivAt F (f η) η) (hF_mem : F η ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ y * Real.log (F s / (1 - F s)) + Real.log (1 - F s))
      ((y - F η) * f η / (F η * (1 - F η))) η := by
  have hF0 : F η ≠ 0 := hF_mem.1.ne'
  have h1F0 : 1 - F η ≠ 0 := (sub_pos.mpr hF_mem.2).ne'
  have h_sub : HasDerivAt (fun s ↦ 1 - F s) (-f η) η :=
    ((hasDerivAt_const η (1 : ℝ)).fun_sub hF).congr_deriv (by ring)
  have h_div : HasDerivAt (fun s ↦ F s / (1 - F s))
      ((f η * (1 - F η) - F η * (-f η)) / (1 - F η) ^ 2) η :=
    hF.fun_div h_sub h1F0
  have h_log_ratio : HasDerivAt (fun s ↦ Real.log (F s / (1 - F s)))
      (((f η * (1 - F η) - F η * (-f η)) / (1 - F η) ^ 2) / (F η / (1 - F η))) η :=
    h_div.log (div_ne_zero hF0 h1F0)
  have h_log_sub : HasDerivAt (fun s ↦ Real.log (1 - F s)) ((-f η) / (1 - F η)) η :=
    h_sub.log h1F0
  have h_eq : y * (((f η * (1 - F η) - F η * (-f η)) / (1 - F η) ^ 2) / (F η / (1 - F η))) +
      (-f η) / (1 - F η) = (y - F η) * f η / (F η * (1 - F η)) := by
    field_simp [hF0, h1F0]
    ring
  exact h_eq ▸ (h_log_ratio.const_mul y).fun_add h_log_sub

/-- Mean zero of the binary regression score under `Y ~ Bernoulli(π)`. -/
theorem score_expectation_eq_zero {π d : ℝ} (hπ0 : π ≠ 0) (hπ1 : 1 - π ≠ 0) :
    π * ((1 - π) * d / (π * (1 - π))) + (1 - π) * ((0 - π) * d / (π * (1 - π))) = 0 := by
  field_simp [hπ0, hπ1]
  ring

/-- Second moment of the binary regression score under `Y ~ Bernoulli(π)`. -/
theorem score_sq_expectation_eq {π d : ℝ} (hπ0 : π ≠ 0) (hπ1 : 1 - π ≠ 0) :
    π * ((1 - π) * d / (π * (1 - π))) ^ 2 + (1 - π) * ((0 - π) * d / (π * (1 - π))) ^ 2 =
      d ^ 2 / (π * (1 - π)) := by
  field_simp [hπ0, hπ1]
  ring

/-- Fisher information weight `ω(η) = f(η)^2 / (F(η) * (1 - F(η)))` for link distribution `F`
with density `f`. -/
noncomputable def fisherWeight (f F : ℝ → ℝ) (η : ℝ) : ℝ :=
  (f η) ^ 2 / (F η * (1 - F η))

theorem fisherWeight_def :
    fisherWeight = fun f F η ↦ (f η) ^ 2 / (F η * (1 - F η)) := by rfl

@[simp]
theorem fisherWeight_apply (f F : ℝ → ℝ) (η : ℝ) :
    fisherWeight f F η = (f η) ^ 2 / (F η * (1 - F η)) := by rfl

theorem fisherWeight_nonneg (f F : ℝ → ℝ) {η : ℝ} (h0 : 0 ≤ F η) (h1 : F η ≤ 1) :
    0 ≤ fisherWeight f F η :=
  div_nonneg (sq_nonneg _) (mul_nonneg h0 (sub_nonneg.mpr h1))

theorem fisherWeight_pos {f F : ℝ → ℝ} {η : ℝ} (hf : f η ≠ 0)
    (hF : F η ∈ Set.Ioo (0 : ℝ) 1) :
    0 < fisherWeight f F η :=
  div_pos (sq_pos_of_ne_zero hf) (mul_pos hF.1 (sub_pos.mpr hF.2))

/-- Second derivative of the binary log-likelihood with respect to `η` at `F η ∈ (0, 1)` when `f`
has derivative `f' η`. -/
theorem hasDerivAt_score_binaryBernoulliDensity {F f f' : ℝ → ℝ} {η : ℝ} (y : ℝ)
    (hF : HasDerivAt F (f η) η) (hf : HasDerivAt f (f' η) η)
    (hF_mem : F η ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ (y - F s) * f s / (F s * (1 - F s)))
      ((((0 - f η) * f η + (y - F η) * f' η) * (F η * (1 - F η)) -
          (y - F η) * f η * (f η * (1 - F η) + F η * (0 - f η))) /
        (F η * (1 - F η)) ^ 2) η := by
  have hden0 : F η * (1 - F η) ≠ 0 := mul_ne_zero hF_mem.1.ne' (sub_pos.mpr hF_mem.2).ne'
  have hnum : HasDerivAt (fun s ↦ (y - F s) * f s)
      ((0 - f η) * f η + (y - F η) * f' η) η :=
    ((hasDerivAt_const η y).fun_sub hF).fun_mul hf
  have hden : HasDerivAt (fun s ↦ F s * (1 - F s))
      (f η * (1 - F η) + F η * (0 - f η)) η :=
    hF.fun_mul ((hasDerivAt_const η (1 : ℝ)).fun_sub hF)
  exact hnum.fun_div hden hden0

/-- Expectation of the negative second derivative `- ∂²/∂η² log p(y | F(η))` under
`Y ~ Bernoulli(F(η))` equals `fisherWeight f F η`. -/
theorem neg_secondDeriv_expectation_eq_fisherWeight {F f f' : ℝ → ℝ} {η : ℝ}
    (hF_mem : F η ∈ Set.Ioo (0 : ℝ) 1) :
    let d2 : ℝ → ℝ := fun y ↦
      (((0 - f η) * f η + (y - F η) * f' η) * (F η * (1 - F η)) -
          (y - F η) * f η * (f η * (1 - F η) + F η * (0 - f η))) /
        (F η * (1 - F η)) ^ 2
    F η * (-d2 1) + (1 - F η) * (-d2 0) = fisherWeight f F η := by
  have hF0 : F η ≠ 0 := hF_mem.1.ne'
  have h1F0 : 1 - F η ≠ 0 := (sub_pos.mpr hF_mem.2).ne'
  dsimp only
  rw [fisherWeight_apply]
  field_simp [hF0, h1F0]
  ring

/-- Single-point Fisher information matrix as the expected score outer product `ω x xᵀ`. -/
theorem singlePointFisher_eq_smul_elemInfoMatrix {ι : Type*} (f F : ℝ → ℝ) {η : ℝ}
    (hF_mem : F η ∈ Set.Ioo (0 : ℝ) 1) (x : ι → ℝ) :
    F η • ProbabilityTheory.elemInfoMatrix
        ((((1 : ℝ) - F η) * f η / (F η * (1 - F η))) • x) +
      (1 - F η) • ProbabilityTheory.elemInfoMatrix
        ((((0 : ℝ) - F η) * f η / (F η * (1 - F η))) • x) =
      fisherWeight f F η • ProbabilityTheory.elemInfoMatrix x := by
  rw [ProbabilityTheory.elemInfoMatrix_smul, ProbabilityTheory.elemInfoMatrix_smul,
    smul_smul, smul_smul, ← add_smul,
    score_sq_expectation_eq hF_mem.1.ne' (sub_pos.mpr hF_mem.2).ne', fisherWeight_apply]

/-- Weighted regression vector `√(w z) • x z` turning binary regression into linear-model
information matrices whenever `0 ≤ w z`. -/
noncomputable def binaryRegressor {X ι : Type*} (w : X → ℝ) (x : X → ι → ℝ) (z : X) :
    ι → ℝ :=
  Real.sqrt (w z) • x z

theorem binaryRegressor_def {X ι : Type*} :
    (binaryRegressor : (X → ℝ) → (X → ι → ℝ) → X → ι → ℝ) =
      fun w x z ↦ Real.sqrt (w z) • x z := by rfl

@[simp]
theorem binaryRegressor_apply {X ι : Type*} (w : X → ℝ) (x : X → ι → ℝ) (z : X) :
    binaryRegressor w x z = Real.sqrt (w z) • x z := by rfl

/-- Fisher information matrix `M(ξ) = infoMatrix (binaryRegressor w x) ξ` of a discrete design
`ξ` for binary regression with Fisher weights `w` and covariates `x`. -/
noncomputable def binaryInfoMatrix {X ι : Type*} (w : X → ℝ) (x : X → ι → ℝ)
    (ξ : ProbabilityTheory.DiscreteDesign X) : Matrix ι ι ℝ :=
  ProbabilityTheory.infoMatrix (binaryRegressor w x) ξ

theorem binaryInfoMatrix_def {X ι : Type*} :
    (binaryInfoMatrix :
        (X → ℝ) → (X → ι → ℝ) → ProbabilityTheory.DiscreteDesign X → Matrix ι ι ℝ) =
      fun w x ξ ↦ ProbabilityTheory.infoMatrix (binaryRegressor w x) ξ := by rfl

@[simp]
theorem binaryInfoMatrix_apply {X ι : Type*} (w : X → ℝ) (x : X → ι → ℝ)
    (ξ : ProbabilityTheory.DiscreteDesign X) :
    binaryInfoMatrix w x ξ = ProbabilityTheory.infoMatrix (binaryRegressor w x) ξ := by rfl

/-- Formula `eq:fisher_info_binary_reg`: for nonnegative weights on `ξ.support`,
`binaryInfoMatrix w x ξ = ∑ z ∈ ξ.support, (ξ z * w z) • (x z)(x z)ᵀ`. -/
theorem binaryInfoMatrix_eq_sum {X ι : Type*} (w : X → ℝ) (x : X → ι → ℝ)
    (ξ : ProbabilityTheory.DiscreteDesign X) (hw : ∀ z ∈ ξ.support, 0 ≤ w z) :
    binaryInfoMatrix w x ξ =
      ∑ z ∈ ξ.support, (ξ z * w z) • ProbabilityTheory.elemInfoMatrix (x z) := by
  rw [binaryInfoMatrix_apply, ProbabilityTheory.infoMatrix_def]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [binaryRegressor_apply, ProbabilityTheory.elemInfoMatrix_smul, Real.sq_sqrt (hw z hz),
    smul_smul]

theorem binaryInfoMatrix_eq_sum_of_support_subset {X ι : Type*} (w : X → ℝ) (x : X → ι → ℝ)
    (ξ : ProbabilityTheory.DiscreteDesign X) {s : Finset X} (hs : ξ.support ⊆ s)
    (hw : ∀ z ∈ ξ.support, 0 ≤ w z) :
    binaryInfoMatrix w x ξ =
      ∑ z ∈ s, (ξ z * w z) • ProbabilityTheory.elemInfoMatrix (x z) := by
  rw [binaryInfoMatrix_eq_sum w x ξ hw]
  exact Finset.sum_subset hs fun z _ hz ↦ by
    have hz0 : ξ z = 0 := by
      simpa [ProbabilityTheory.DiscreteDesign.mem_support_iff] using hz
    simp [hz0]

theorem binaryInfoMatrix_posSemidef {X ι : Type*} [Finite ι] (w : X → ℝ) (x : X → ι → ℝ)
    (ξ : ProbabilityTheory.DiscreteDesign X) :
    (binaryInfoMatrix w x ξ).PosSemidef :=
  ProbabilityTheory.infoMatrix_posSemidef (binaryRegressor w x) ξ

theorem binaryInfoMatrix_isHermitian {X ι : Type*} (w : X → ℝ) (x : X → ι → ℝ)
    (ξ : ProbabilityTheory.DiscreteDesign X) :
    (binaryInfoMatrix w x ξ).IsHermitian :=
  ProbabilityTheory.infoMatrix_isHermitian (binaryRegressor w x) ξ

/-- Quadratic form identity connecting `binaryRegressor w reg z` to `w z * (reg z ⬝ᵥ M⁻¹ *ᵥ reg z)`
whenever `0 ≤ w z`. -/
theorem binaryRegressor_quadForm_inv {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : X → ℝ) (reg : X → ι → ℝ) (ξ : ProbabilityTheory.DiscreteDesign X)
    {z : X} (hw : 0 ≤ w z) :
    binaryRegressor w reg z ⬝ᵥ
        ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ binaryRegressor w reg z) =
      w z * (reg z ⬝ᵥ ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ reg z)) := by
  rw [binaryRegressor_apply, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hw]

end BinaryExponentialFamily

/-! ### 2. Lemma 1 (`thm:property_d_optim`): Equal Weights on `k`-Point Designs -/

section PropertyDOptim

/-- Weighted sum `∑ i : Fin k, (p i * ω i) • (x i)(x i)ᵀ` for a `k`-point design in a
`k`-parameter binary regression model. -/
def weightedElemSum {k : ℕ} (p ω : Fin k → ℝ) (x : Fin k → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ i : Fin k, (p i * ω i) • ProbabilityTheory.elemInfoMatrix (x i)

theorem weightedElemSum_def {k : ℕ} :
    (weightedElemSum :
        (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ) =
      fun p ω x ↦ ∑ i : Fin k, (p i * ω i) • ProbabilityTheory.elemInfoMatrix (x i) := by rfl

@[simp]
theorem weightedElemSum_apply {k : ℕ} (p ω : Fin k → ℝ) (x : Fin k → Fin k → ℝ) :
    weightedElemSum p ω x =
      ∑ i : Fin k, (p i * ω i) • ProbabilityTheory.elemInfoMatrix (x i) := by rfl

/-- Square matrix factorization `weightedElemSum p ω x = Xmat * diag(p * ω) * Xmatᵀ`, where
`Xmat` has columns `x i`. -/
theorem weightedElemSum_eq_mul_diagonal_mul_transpose {k : ℕ} (p ω : Fin k → ℝ)
    (x : Fin k → Fin k → ℝ) :
    weightedElemSum p ω x =
      (Matrix.of fun r i ↦ x i r) * Matrix.diagonal (fun i ↦ p i * ω i) *
        (Matrix.of fun r i ↦ x i r)ᵀ := by
  ext r s
  simp only [weightedElemSum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ProbabilityTheory.elemInfoMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Paper factorization with `√ω_i • x_i` columns when `0 ≤ ω i` for all `i`. -/
theorem weightedElemSum_eq_sqrt_mul_diagonal_mul_transpose {k : ℕ} (p : Fin k → ℝ)
    {ω : Fin k → ℝ} (hω : ∀ i : Fin k, 0 ≤ ω i) (x : Fin k → Fin k → ℝ) :
    weightedElemSum p ω x =
      (Matrix.of fun r i ↦ Real.sqrt (ω i) * x i r) * Matrix.diagonal p *
        (Matrix.of fun r i ↦ Real.sqrt (ω i) * x i r)ᵀ := by
  ext r s
  simp only [weightedElemSum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ProbabilityTheory.elemInfoMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc
    p i * ω i * (x i r * x i s) =
        p i * (Real.sqrt (ω i) * Real.sqrt (ω i)) * (x i r * x i s) := by
      rw [Real.mul_self_sqrt (hω i)]
    _ = Real.sqrt (ω i) * x i r * p i * (Real.sqrt (ω i) * x i s) := by ring

/-- Determinant factorization
`det(∑ i, p i * ω i • x_i x_iᵀ) = (∏ i, p i) * det(∑ i, ω i • x_i x_iᵀ)`, valid for all
`p, ω : Fin k → ℝ`. -/
theorem det_weightedElemSum {k : ℕ} (p ω : Fin k → ℝ) (x : Fin k → Fin k → ℝ) :
    (weightedElemSum p ω x).det =
      (∏ i : Fin k, p i) *
        (∑ i : Fin k, ω i • ProbabilityTheory.elemInfoMatrix (x i)).det := by
  have h1 : ∑ i : Fin k, ω i • ProbabilityTheory.elemInfoMatrix (x i) =
      weightedElemSum (fun _ ↦ 1) ω x := by
    simp [weightedElemSum_apply]
  rw [h1, weightedElemSum_eq_mul_diagonal_mul_transpose p ω x,
    weightedElemSum_eq_mul_diagonal_mul_transpose (fun _ ↦ 1) ω x]
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Finset.prod_mul_distrib, one_mul]
  ring

/-- **Lemma 1 (`thm:property_d_optim`)**: for `k > 0` design points in a `k`-parameter binary
regression model with weights `p i ≥ 0`, `∑ i, p i = 1`, `ω i ≥ 0`, and positive unweighted
determinant, `det(weightedElemSum p ω x) ≤ (1 / k)^k * det(∑ i, ω i • x_i x_iᵀ)`, with equality
if and only if `p i = 1 / k` for every `i`. -/
theorem property_d_optim {k : ℕ} (hk : 0 < k) {p ω : Fin k → ℝ}
    (hp0 : ∀ i : Fin k, 0 ≤ p i) (hp1 : ∑ i : Fin k, p i = 1)
    (hω : ∀ i : Fin k, 0 ≤ ω i) (x : Fin k → Fin k → ℝ)
    (hdet : 0 < (∑ i : Fin k, ω i • ProbabilityTheory.elemInfoMatrix (x i)).det) :
    (weightedElemSum p ω x).det ≤
        (1 / (k : ℝ)) ^ k *
          (∑ i : Fin k, ω i • ProbabilityTheory.elemInfoMatrix (x i)).det ∧
      ((weightedElemSum p ω x).det =
        (1 / (k : ℝ)) ^ k *
          (∑ i : Fin k, ω i • ProbabilityTheory.elemInfoMatrix (x i)).det ↔
        ∀ i : Fin k, p i = 1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set D : ℝ := (∑ i : Fin k, ω i • ProbabilityTheory.elemInfoMatrix (x i)).det
  have h1 : ∑ i : Fin k, ω i • ProbabilityTheory.elemInfoMatrix (x i) =
      weightedElemSum (fun _ ↦ 1) ω x := by
    simp [weightedElemSum_apply]
  have hdet_eq : (weightedElemSum p ω x).det = (∏ i : Fin k, p i) * D := by
    dsimp only [D]
    rw [h1, weightedElemSum_eq_sqrt_mul_diagonal_mul_transpose p hω x,
      weightedElemSum_eq_sqrt_mul_diagonal_mul_transpose (fun _ ↦ 1) hω x]
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Finset.prod_const_one, mul_one]
    ring
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ ↦
    inv_nonneg.mpr hk_pos.le
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) < (k : ℝ)⁻¹ := fun _ _ ↦
    inv_pos.mpr hk_pos
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ = 1 := by
    simp [Finset.card_univ, hk_ne]
  have harith : ∑ i ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ * p i = 1 / (k : ℝ) := by
    rw [← Finset.mul_sum, hp1, mul_one, one_div]
  have hpow_prod : (∏ i : Fin k, p i ^ (k : ℝ)⁻¹) ^ k = ∏ i : Fin k, p i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hp0 i), inv_mul_cancel₀ hk_ne, Real.rpow_one]
  have hgm_nn : 0 ≤ ∏ i : Fin k, p i ^ (k : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hp0 i) _
  have hgm_le : ∏ i : Fin k, p i ^ (k : ℝ)⁻¹ ≤ 1 / (k : ℝ) := by
    simpa [harith] using Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ ↦ (k : ℝ)⁻¹) p hw0 hw1 (fun i _ ↦ hp0 i)
  have hprod_le : ∏ i : Fin k, p i ≤ (1 / (k : ℝ)) ^ k := by
    rw [← hpow_prod]
    exact pow_le_pow_left₀ hgm_nn hgm_le k
  refine ⟨?_, ?_⟩
  · rw [hdet_eq]
    exact mul_le_mul_of_nonneg_right hprod_le hdet.le
  · rw [hdet_eq, mul_right_cancel_iff_of_pos hdet, ← hpow_prod,
      pow_left_inj₀ hgm_nn (div_nonneg zero_le_one hk_pos.le) hk.ne']
    have hiff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ
      (fun _ ↦ (k : ℝ)⁻¹) p hw_pos hw1 (fun i _ ↦ hp0 i)
    rw [harith] at hiff
    simpa only [Finset.mem_univ, forall_true_left] using hiff

/-- `DiscreteDesign` formulation of Lemma 1 (`thm:property_d_optim`): any design supported on
`k` injective points in a `k`-parameter model that maximizes `det (binaryInfoMatrix w reg ·)`
among designs supported on those points must assign equal weight `1 / k` to each point. -/
theorem property_d_optim_discreteDesign {X : Type*} [DecidableEq X] {k : ℕ}
    {w : X → ℝ} {reg : X → Fin k → ℝ} {x : Fin k → X} (hx : Function.Injective x)
    (hw : ∀ i : Fin k, 0 ≤ w (x i))
    (hdet : 0 < (∑ i : Fin k, w (x i) • ProbabilityTheory.elemInfoMatrix (reg (x i))).det)
    {ξ : ProbabilityTheory.DiscreteDesign X} (hsupp : ξ.support ⊆ Finset.univ.image x)
    (hmax : ∀ η : ProbabilityTheory.DiscreteDesign X,
      η.support ⊆ Finset.univ.image x →
      (binaryInfoMatrix w reg η).det ≤ (binaryInfoMatrix w reg ξ).det) :
    ∀ i : Fin k, ξ (x i) = 1 / (k : ℝ) := by
  have hk : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hkeq
    have h_empty : ξ.support = ∅ :=
      Finset.subset_empty.mp (by simpa using hsupp)
    exact ξ.support_nonempty.ne_empty h_empty
  have hinfo_eq : ∀ η : ProbabilityTheory.DiscreteDesign X,
      η.support ⊆ Finset.univ.image x →
      binaryInfoMatrix w reg η =
        weightedElemSum (fun i ↦ η (x i)) (fun i ↦ w (x i)) (fun i ↦ reg (x i)) := by
    intro η hη_supp
    have hη_w : ∀ z ∈ η.support, 0 ≤ w z := fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hη_supp hz)
      exact hw i
    rw [binaryInfoMatrix_eq_sum_of_support_subset w reg η hη_supp hη_w,
      Finset.sum_image (fun a _ b _ hab ↦ hx hab), weightedElemSum_apply]
  have hsum_eq : ∑ i : Fin k, ξ (x i) = 1 := by
    have hsub_sum : ∑ z ∈ Finset.univ.image x, ξ z = ∑ z ∈ ξ.support, ξ z :=
      (Finset.sum_subset hsupp fun z _ hz ↦ by
        simpa [ProbabilityTheory.DiscreteDesign.mem_support_iff] using hz).symm
    rw [← Finset.sum_image (fun a _ b _ hab ↦ hx hab), hsub_sum, ξ.sum_support_eq_one]
  let η₀ : ProbabilityTheory.DiscreteDesign X := ProbabilityTheory.DiscreteDesign.empiricalFin hk x
  have hη₀_supp : η₀.support ⊆ Finset.univ.image x := by
    rw [ProbabilityTheory.DiscreteDesign.empiricalFin_support]
  have hη₀_apply : ∀ i : Fin k, η₀ (x i) = 1 / (k : ℝ) := fun i ↦ by
    rw [ProbabilityTheory.DiscreteDesign.empiricalFin_apply]
    have hsum_dirac : ∑ j : Fin k, ProbabilityTheory.DiscreteDesign.dirac (x j) (x i) = 1 := by
      have hite : ∀ j : Fin k,
          ProbabilityTheory.DiscreteDesign.dirac (x j) (x i) = if j = i then 1 else 0 :=
        fun j ↦ by
          rw [ProbabilityTheory.DiscreteDesign.dirac_apply]
          simp [hx.eq_iff]
      simp [hite]
    rw [hsum_dirac, mul_one, one_div]
  have hη₀_det : (binaryInfoMatrix w reg η₀).det =
      (1 / (k : ℝ)) ^ k *
        (∑ i : Fin k, w (x i) • ProbabilityTheory.elemInfoMatrix (reg (x i))).det := by
    rw [hinfo_eq η₀ hη₀_supp, det_weightedElemSum]
    simp [hη₀_apply, Finset.prod_const, Finset.card_univ]
  have hξ_prop := property_d_optim hk (fun i ↦ ξ.apply_nonneg (x i)) hsum_eq hw
    (fun i ↦ reg (x i)) hdet
  rw [← hinfo_eq ξ hsupp] at hξ_prop
  have hξ_eq : (binaryInfoMatrix w reg ξ).det =
      (1 / (k : ℝ)) ^ k *
        (∑ i : Fin k, w (x i) • ProbabilityTheory.elemInfoMatrix (reg (x i))).det :=
    le_antisymm hξ_prop.1 (hη₀_det ▸ hmax η₀ hη₀_supp)
  exact hξ_prop.2.mp hξ_eq

/-- Corollary of `property_d_optim_discreteDesign` for globally locally D-optimal designs
supported on `k` injective points in a `k`-parameter model. -/
theorem property_d_optim_of_isLocallyDOptimal {X : Type*} [DecidableEq X] {k : ℕ}
    {w : X → ℝ} {reg : X → Fin k → ℝ} {x : Fin k → X} (hx : Function.Injective x)
    (hw : ∀ i : Fin k, 0 ≤ w (x i))
    {ξ : ProbabilityTheory.DiscreteDesign X} (hsupp : ξ.support ⊆ Finset.univ.image x)
    (hopt : ProbabilityTheory.IsLocallyDOptimal (binaryRegressor w reg) ξ) :
    ∀ i : Fin k, ξ (x i) = 1 / (k : ℝ) := by
  have hξ_w : ∀ z ∈ ξ.support, 0 ≤ w z := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsupp hz)
    exact hw i
  have hM_eq : binaryInfoMatrix w reg ξ =
      weightedElemSum (fun i ↦ ξ (x i)) (fun i ↦ w (x i)) (fun i ↦ reg (x i)) := by
    rw [binaryInfoMatrix_eq_sum_of_support_subset w reg ξ hsupp hξ_w,
      Finset.sum_image (fun a _ b _ hab ↦ hx hab), weightedElemSum_apply]
  have hdet_pos_ξ : 0 < (binaryInfoMatrix w reg ξ).det := hopt.1.det_pos
  have hpsd : (∑ i : Fin k, w (x i) • ProbabilityTheory.elemInfoMatrix (reg (x i))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun i _ ↦
      (ProbabilityTheory.elemInfoMatrix_posSemidef (reg (x i))).smul (hw i)
  have hdet_nonneg :
      0 ≤ (∑ i : Fin k, w (x i) • ProbabilityTheory.elemInfoMatrix (reg (x i))).det :=
    Matrix.PosSemidef.det_nonneg hpsd
  have hdet_pos :
      0 < (∑ i : Fin k, w (x i) • ProbabilityTheory.elemInfoMatrix (reg (x i))).det := by
    rw [hM_eq, det_weightedElemSum] at hdet_pos_ξ
    rcases lt_or_eq_of_le hdet_nonneg with hpos | heq
    · exact hpos
    · rw [← heq, mul_zero] at hdet_pos_ξ; exact (lt_irrefl 0 hdet_pos_ξ).elim
  exact property_d_optim_discreteDesign hx hw hdet_pos hsupp (fun η _ ↦ hopt.2 η)

end PropertyDOptim

/-! ### 3. Theorem 1 (`thm:equivalence`): Kiefer–Wolfowitz Equivalence Theorem -/

section EquivalenceTheorem

/-- D-optimality sensitivity function `ψ(z) = w(z) * (reg(z)ᵀ M(ξ)⁻¹ reg(z)) - |ι|` for binary
regression with Fisher weights `w` and covariate map `reg`. -/
noncomputable def sensitivity {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : X → ℝ) (reg : X → ι → ℝ) (ξ : ProbabilityTheory.DiscreteDesign X) (z : X) : ℝ :=
  w z * (reg z ⬝ᵥ ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ reg z)) - (Fintype.card ι : ℝ)

theorem sensitivity_def {X ι : Type*} [Fintype ι] [DecidableEq ι] :
    (sensitivity :
        (X → ℝ) → (X → ι → ℝ) → ProbabilityTheory.DiscreteDesign X → X → ℝ) =
      fun w reg ξ z ↦
        w z * (reg z ⬝ᵥ ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ reg z)) - (Fintype.card ι : ℝ) := by rfl

@[simp]
theorem sensitivity_apply {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : X → ℝ) (reg : X → ι → ℝ) (ξ : ProbabilityTheory.DiscreteDesign X) (z : X) :
    sensitivity w reg ξ z =
      w z * (reg z ⬝ᵥ ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ reg z)) - (Fintype.card ι : ℝ) := by rfl

/-- The `ξ`-weighted average of `sensitivity` over `ξ.support` vanishes whenever
`binaryInfoMatrix w reg ξ` is positive definite and `0 ≤ w z` on `ξ.support`. -/
theorem sum_weighted_sensitivity_eq_zero {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : X → ℝ) (reg : X → ι → ℝ) (ξ : ProbabilityTheory.DiscreteDesign X)
    (hw : ∀ z ∈ ξ.support, 0 ≤ w z) (hpos : (binaryInfoMatrix w reg ξ).PosDef) :
    ∑ z ∈ ξ.support, ξ z * sensitivity w reg ξ z = 0 := by
  have hsum_quad :=
    ProbabilityTheory.sum_quadForm_inv_infoMatrix_eq_card (binaryRegressor w reg) ξ hpos
  have hsum_eq :
      ∑ z ∈ ξ.support, ξ z * (w z * (reg z ⬝ᵥ ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ reg z))) =
        (Fintype.card ι : ℝ) := by
    calc
      ∑ z ∈ ξ.support, ξ z * (w z * (reg z ⬝ᵥ ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ reg z))) =
          ∑ z ∈ ξ.support,
            ξ z * (binaryRegressor w reg z ⬝ᵥ
              ((binaryInfoMatrix w reg ξ)⁻¹ *ᵥ binaryRegressor w reg z)) :=
        Finset.sum_congr rfl fun z hz ↦ by rw [binaryRegressor_quadForm_inv w reg ξ (hw z hz)]
      _ = (Fintype.card ι : ℝ) := hsum_quad
  simp only [sensitivity_apply, mul_sub, Finset.sum_sub_distrib, hsum_eq, ← Finset.sum_mul,
    ξ.sum_support_eq_one, one_mul, sub_self]

/-- **Theorem 1 (`thm:equivalence`, Kiefer–Wolfowitz Equivalence Theorem for Binary Regression)**:
a design `ξ_star` with positive-definite Fisher information matrix is locally D-optimal if and only
if `sensitivity w reg ξ_star z ≤ 0` for all `z : X`. -/
theorem equivalence_theorem {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : X → ℝ) (reg : X → ι → ℝ) (ξ_star : ProbabilityTheory.DiscreteDesign X)
    (hw : ∀ z : X, 0 ≤ w z) (hpos : (binaryInfoMatrix w reg ξ_star).PosDef) :
    ProbabilityTheory.IsLocallyDOptimal (binaryRegressor w reg) ξ_star ↔
      ∀ z : X, sensitivity w reg ξ_star z ≤ 0 := by
  rw [ProbabilityTheory.isLocallyDOptimal_iff_quadForm_le_card (binaryRegressor w reg) hpos]
  refine forall_congr' fun z ↦ ?_
  rw [← binaryInfoMatrix_apply, binaryRegressor_quadForm_inv w reg ξ_star (hw z),
    sensitivity_apply, sub_nonpos]

/-- On the support of a locally D-optimal design `ξ_star`, the sensitivity function vanishes. -/
theorem sensitivity_eq_zero_of_mem_support {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : X → ℝ) (reg : X → ι → ℝ) (ξ_star : ProbabilityTheory.DiscreteDesign X)
    (hw : ∀ z : X, 0 ≤ w z)
    (hopt : ProbabilityTheory.IsLocallyDOptimal (binaryRegressor w reg) ξ_star) :
    ∀ z ∈ ξ_star.support, sensitivity w reg ξ_star z = 0 := by
  have hle : ∀ z : X, sensitivity w reg ξ_star z ≤ 0 :=
    (equivalence_theorem w reg ξ_star hw hopt.1).mp hopt
  have hsum : ∑ z ∈ ξ_star.support, ξ_star z * (-sensitivity w reg ξ_star z) = 0 := by
    simp only [mul_neg, Finset.sum_neg_distrib,
      sum_weighted_sensitivity_eq_zero w reg ξ_star (fun z _ ↦ hw z) hopt.1, neg_zero]
  have hnonneg : ∀ z ∈ ξ_star.support, 0 ≤ ξ_star z * (-sensitivity w reg ξ_star z) :=
    fun z _ ↦ mul_nonneg (ξ_star.apply_nonneg z) (neg_nonneg.mpr (hle z))
  intro z hz
  have hterm : ξ_star z * (-sensitivity w reg ξ_star z) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum z hz
  have hneg0 : -sensitivity w reg ξ_star z = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (ξ_star.apply_pos_of_mem_support hz).ne'
  exact neg_eq_zero.mp hneg0

end EquivalenceTheorem

end Papers.arxiv_2209_13191
