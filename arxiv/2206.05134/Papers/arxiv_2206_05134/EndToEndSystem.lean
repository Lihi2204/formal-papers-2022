module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Costa, Garud N. Iyengar,
   "Distributionally Robust End-to-End Portfolio Construction", arXiv:2206.05134 (v1),
   https://arxiv.org/abs/2206.05134. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Papers.arxiv_2206_05134.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Portfolio Construction Pipeline (Sections 2.1, 2.3–2.4, 3.1, Appendix E)

Formalization of the prediction layer, task loss functions, competing investment systems,
Algorithm 1 training objective and gradient update, and Appendix E initial parameter sampling
from Giorgio Costa and Garud N. Iyengar, *Distributionally Robust End-to-End Portfolio
Construction* (`arXiv:2206.05134v1`, `MyBib.tex:433-478, 756-868, 897-980, 2062-2099`):

1. **Prediction layer (Section 2.1, `MyBib.tex:433-468`)**:
   - `linearPrediction`: $\hat{\bm{y}}_t = \bm{\theta}^\top \bm{x}_t$.
   - `predictionErrors`: $\bm{\epsilon}_j = \bm{y}_j - \hat{\bm{y}}_j$.
   - Bilinearity (`linearPrediction_add_theta`, `linearPrediction_smul_theta`,
     `linearPrediction_add_x`, `linearPrediction_smul_x`, `linearPrediction_isLinearMap_theta`,
     `linearPrediction_isLinearMap_x`) and Fréchet differentiability in $\bm{\theta}$
     (`hasFDerivAt_linearPrediction_theta`).
2. **Task losses (Section 2.3 & Section 3.1, `MyBib.tex:756-807, 963-974`)**:
   - `mseLoss`: mean squared error $l_{\mathrm{mse}}(\hat{\bm{y}}_t, \bm{y}_t) =
     \frac{1}{n}\|\bm{y}_t - \hat{\bm{y}}_t\|_2^2$ (`\eqref{eq:loss_mse}`), with nonnegativity and
     zero-iff-equality (`mseLoss_nonneg`, `mseLoss_self`, `mseLoss_eq_zero_iff`).
   - `portfolioReturn`, `sampleMean`, `sampleStd`, and `sharpeRatioLoss`: Sharpe ratio loss
     $l_{\mathrm{SR}}(\bm{z}_t^*, \{\bm{y}_j\}_{j=t}^{t+v})$ (`\eqref{eq:loss_perf_sharpe}`),
     with positive scale invariance (`sharpeRatioLoss_scale_invariant`).
   - `combinedTaskLoss`: weighted combination $w \cdot l_{\mathrm{mse}} + l_{\mathrm{SR}}$
     (Section 3.1, $w = 1/2$).
3. **Competing investment systems (Section 3.1, `MyBib.tex:897-961`)**:
   - `equalWeightPortfolio`: equal-weight benchmark $z_i = 1/n$
     (`equalWeightPortfolio_mem_portfolioSimplex`).
   - `baseObj`: unregularized expected-return objective $\hat{\bm{y}}_t^\top \bm{z}$, simplex upper
     bound (`baseObj_le_sup`), simplex vertex attainment (`exists_isMaxOn_baseObj`), and
     reduction of `nominalObj` at $R = 0, \gamma = 1$ (`nominalObj_eq_neg_baseObj_of_zero_risk`).
4. **Algorithm 1 & Appendix E initialization (`MyBib.tex:829-845, 2077-2079`)**:
   - `epochTaskLoss`: averaged epoch task loss $L$.
   - `SystemParams` and `gradDescentUpdate`: parameter state $(\bm{\theta}, \gamma, \delta)$ and
     gradient descent step.
   - `initGammaSample`: sample risk-appetite ratio $\hat{\gamma}_j$ (`initGammaSample_nonneg`).
   - `endToEndSystem_witness`: concrete two-factor, two-asset witness.
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory Set

namespace Papers.arxiv_2206_05134

/-! ### 1. Prediction layer (Section 2.1) -/

section PredictionLayer

/-- Linear return prediction model `\hat{y}_t = θᵀ x_t`
(Section 2.1, `MyBib.tex:452-454`). -/
@[expose] def linearPrediction {m n : Type*} [Fintype m] (θ : Matrix m n ℝ) (x : m → ℝ) : n → ℝ :=
  θ.transpose *ᵥ x

/-- Definitional unfolding of `linearPrediction`. -/
theorem linearPrediction_def {m n : Type*} [Fintype m] (θ : Matrix m n ℝ) (x : m → ℝ) :
    linearPrediction θ x = θ.transpose *ᵥ x :=
  rfl

/-- Coordinatewise evaluation of `linearPrediction`. -/
@[simp, grind =]
theorem linearPrediction_apply {m n : Type*} [Fintype m]
    (θ : Matrix m n ℝ) (x : m → ℝ) (i : n) :
    linearPrediction θ x i = ∑ k, θ k i * x k := by
  simp [linearPrediction_def, mulVec, dotProduct]

/-- Additivity of `linearPrediction` in the parameter matrix `θ`. -/
theorem linearPrediction_add_theta {m n : Type*} [Fintype m]
    (θ₁ θ₂ : Matrix m n ℝ) (x : m → ℝ) :
    linearPrediction (θ₁ + θ₂) x = linearPrediction θ₁ x + linearPrediction θ₂ x := by
  ext i
  simp [add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `linearPrediction` in the parameter matrix `θ`. -/
theorem linearPrediction_smul_theta {m n : Type*} [Fintype m]
    (a : ℝ) (θ : Matrix m n ℝ) (x : m → ℝ) :
    linearPrediction (a • θ) x = a • linearPrediction θ x := by
  ext i
  simp [mul_assoc, Finset.mul_sum]

/-- Additivity of `linearPrediction` in the factor vector `x`. -/
theorem linearPrediction_add_x {m n : Type*} [Fintype m]
    (θ : Matrix m n ℝ) (x₁ x₂ : m → ℝ) :
    linearPrediction θ (x₁ + x₂) = linearPrediction θ x₁ + linearPrediction θ x₂ := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `linearPrediction` in the factor vector `x`. -/
theorem linearPrediction_smul_x {m n : Type*} [Fintype m]
    (θ : Matrix m n ℝ) (a : ℝ) (x : m → ℝ) :
    linearPrediction θ (a • x) = a • linearPrediction θ x := by
  ext i
  simp [mul_left_comm, Finset.mul_sum]

/-- `ℝ`-linearity of `θ ↦ linearPrediction θ x` for fixed `x`. -/
def linearPredictionLinearInTheta {m n : Type*} [Fintype m] (x : m → ℝ) :
    Matrix m n ℝ →ₗ[ℝ] (n → ℝ) where
  toFun θ := linearPrediction θ x
  map_add' θ₁ θ₂ := linearPrediction_add_theta θ₁ θ₂ x
  map_smul' a θ := linearPrediction_smul_theta a θ x

/-- `ℝ`-linearity of `x ↦ linearPrediction θ x` for fixed `θ`. -/
def linearPredictionLinearInX {m n : Type*} [Fintype m] (θ : Matrix m n ℝ) :
    (m → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun x := linearPrediction θ x
  map_add' x₁ x₂ := linearPrediction_add_x θ x₁ x₂
  map_smul' a x := linearPrediction_smul_x θ a x

/-- Fréchet differentiability of `θ ↦ linearPrediction θ x` on finite-dimensional matrices
(Section 2.1, `MyBib.tex:448-455`). -/
theorem hasFDerivAt_linearPrediction_theta {m n : Type*} [Fintype m] [Finite n]
    (x : m → ℝ) (θ : Matrix m n ℝ) :
    HasFDerivAt (fun θ' : Matrix m n ℝ ↦ linearPrediction θ' x)
      (linearPredictionLinearInTheta x).toContinuousLinearMap θ :=
  (linearPredictionLinearInTheta x).toContinuousLinearMap.hasFDerivAt

/-- Sample prediction errors `\epsilon_j = y_j - \hat{y}_j`
(Section 2.1, `MyBib.tex:461-466`). -/
@[expose] def predictionErrors {τ ι : Type*} (y yhat : τ → ι → ℝ) : τ → ι → ℝ :=
  fun j ↦ y j - yhat j

/-- Definitional unfolding of `predictionErrors`. -/
theorem predictionErrors_def {τ ι : Type*} (y yhat : τ → ι → ℝ) :
    predictionErrors y yhat = fun j ↦ y j - yhat j :=
  rfl

/-- Coordinatewise evaluation of `predictionErrors`. -/
@[simp, grind =]
theorem predictionErrors_apply {τ ι : Type*} (y yhat : τ → ι → ℝ) (j : τ) (i : ι) :
    predictionErrors y yhat j i = y j i - yhat j i :=
  rfl

end PredictionLayer

/-! ### 2. Task losses (Section 2.3 and Section 3.1) -/

section TaskLosses

/-- Mean squared prediction error `l_mse(\hat{y}_t, y_t) = (1 / n) ‖y_t - \hat{y}_t‖_2^2`
(Section 2.3, eq. `\eqref{eq:loss_mse}`, `MyBib.tex:763-767`). -/
@[expose] def mseLoss {ι : Type*} [Fintype ι] (yhat y : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, (y i - yhat i) ^ 2

/-- Definitional unfolding of `mseLoss`. -/
theorem mseLoss_def {ι : Type*} [Fintype ι] (yhat y : ι → ℝ) :
    mseLoss yhat y = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (y i - yhat i) ^ 2 :=
  rfl

/-- Evaluation formula for `mseLoss`. -/
@[simp, grind =]
theorem mseLoss_apply {ι : Type*} [Fintype ι] (yhat y : ι → ℝ) :
    mseLoss yhat y = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (y i - yhat i) ^ 2 :=
  rfl

/-- Nonnegativity of `mseLoss`. -/
theorem mseLoss_nonneg {ι : Type*} [Fintype ι] (yhat y : ι → ℝ) :
    0 ≤ mseLoss yhat y := by
  rw [mseLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Vanishing of `mseLoss` on identical vectors. -/
theorem mseLoss_self {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    mseLoss y y = 0 := by
  simp [mseLoss_apply]

/-- `mseLoss yhat y = 0` if and only if `yhat = y` on a nonempty asset universe `ι`. -/
theorem mseLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (yhat y : ι → ℝ) :
    mseLoss yhat y = 0 ↔ yhat = y := by
  rw [mseLoss_apply]
  have hinv_ne : ((Fintype.card ι : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_eq_zero, or_iff_right hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i
    have hsq := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · rintro rfl i _
    simp

/-- Realized portfolio return `yᵀ z` on asset universe `ι`. -/
@[expose] def portfolioReturn {ι : Type*} [Fintype ι] (y z : ι → ℝ) : ℝ :=
  dotProduct y z

/-- Definitional unfolding of `portfolioReturn`. -/
theorem portfolioReturn_def {ι : Type*} [Fintype ι] (y z : ι → ℝ) :
    portfolioReturn y z = dotProduct y z :=
  rfl

/-- Evaluation formula for `portfolioReturn`. -/
@[simp, grind =]
theorem portfolioReturn_apply {ι : Type*} [Fintype ι] (y z : ι → ℝ) :
    portfolioReturn y z = dotProduct y z :=
  rfl

/-- Positive/scalar linearity of `portfolioReturn` in the portfolio vector `z`. -/
theorem portfolioReturn_smul_right {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (α : ℝ) (z : ι → ℝ) :
    portfolioReturn y (α • z) = α * portfolioReturn y z := by
  simp [portfolioReturn_apply, dotProduct, mul_left_comm, Finset.mul_sum]

/-- Empirical sample mean `(1 / |ν|) ∑ j, r j` over a finite evaluation window `ν`. -/
@[expose] def sampleMean {ν : Type*} [Fintype ν] (r : ν → ℝ) : ℝ :=
  (Fintype.card ν : ℝ)⁻¹ * ∑ j, r j

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {ν : Type*} [Fintype ν] (r : ν → ℝ) :
    sampleMean r = (Fintype.card ν : ℝ)⁻¹ * ∑ j, r j :=
  rfl

/-- Evaluation formula for `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply {ν : Type*} [Fintype ν] (r : ν → ℝ) :
    sampleMean r = (Fintype.card ν : ℝ)⁻¹ * ∑ j, r j :=
  rfl

/-- Linearity of `sampleMean` under scalar multiplication. -/
theorem sampleMean_smul {ν : Type*} [Fintype ν] (α : ℝ) (r : ν → ℝ) :
    sampleMean (fun j ↦ α * r j) = α * sampleMean r := by
  simp only [sampleMean_apply, ← Finset.mul_sum]
  ring

/-- Empirical sample standard deviation `√((1 / |ν|) ∑ j, (r j - sampleMean r)^2)`. -/
@[expose] def sampleStd {ν : Type*} [Fintype ν] (r : ν → ℝ) : ℝ :=
  √((Fintype.card ν : ℝ)⁻¹ * ∑ j, (r j - sampleMean r) ^ 2)

/-- Definitional unfolding of `sampleStd`. -/
theorem sampleStd_def {ν : Type*} [Fintype ν] (r : ν → ℝ) :
    sampleStd r = √((Fintype.card ν : ℝ)⁻¹ * ∑ j, (r j - sampleMean r) ^ 2) :=
  rfl

/-- Evaluation formula for `sampleStd`. -/
@[simp, grind =]
theorem sampleStd_apply {ν : Type*} [Fintype ν] (r : ν → ℝ) :
    sampleStd r = √((Fintype.card ν : ℝ)⁻¹ * ∑ j, (r j - sampleMean r) ^ 2) :=
  rfl

/-- Nonnegativity of `sampleStd`. -/
theorem sampleStd_nonneg {ν : Type*} [Fintype ν] (r : ν → ℝ) :
    0 ≤ sampleStd r :=
  Real.sqrt_nonneg _

/-- Positive homogeneity `sampleStd (α * r) = α * sampleStd r` for `0 ≤ α`. -/
theorem sampleStd_smul_of_nonneg {ν : Type*} [Fintype ν]
    {α : ℝ} (hα : 0 ≤ α) (r : ν → ℝ) :
    sampleStd (fun j ↦ α * r j) = α * sampleStd r := by
  simp only [sampleStd_apply, sampleMean_smul]
  have hsq : ∀ j : ν, (α * r j - α * sampleMean r) ^ 2 = α ^ 2 * (r j - sampleMean r) ^ 2 :=
    fun j ↦ by ring
  simp_rw [hsq, ← Finset.mul_sum]
  have hmul : (Fintype.card ν : ℝ)⁻¹ * (α ^ 2 * ∑ j, (r j - sampleMean r) ^ 2) =
      α ^ 2 * ((Fintype.card ν : ℝ)⁻¹ * ∑ j, (r j - sampleMean r) ^ 2) := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- Negative out-of-sample Sharpe ratio task loss
`l_SR(z, {y_j}) = -mean({y_jᵀ z}) / std({y_jᵀ z})`
(Section 2.3, eq. `\eqref{eq:loss_perf_sharpe}`, `MyBib.tex:800-803`). -/
@[expose] def sharpeRatioLoss {ν ι : Type*} [Fintype ν] [Fintype ι]
    (z : ι → ℝ) (y : ν → ι → ℝ) : ℝ :=
  -(sampleMean (fun j ↦ portfolioReturn (y j) z) /
    sampleStd (fun j ↦ portfolioReturn (y j) z))

/-- Definitional unfolding of `sharpeRatioLoss`. -/
theorem sharpeRatioLoss_def {ν ι : Type*} [Fintype ν] [Fintype ι]
    (z : ι → ℝ) (y : ν → ι → ℝ) :
    sharpeRatioLoss z y =
      -(sampleMean (fun j ↦ portfolioReturn (y j) z) /
        sampleStd (fun j ↦ portfolioReturn (y j) z)) :=
  rfl

/-- Evaluation formula for `sharpeRatioLoss`. -/
@[simp, grind =]
theorem sharpeRatioLoss_apply {ν ι : Type*} [Fintype ν] [Fintype ι]
    (z : ι → ℝ) (y : ν → ι → ℝ) :
    sharpeRatioLoss z y =
      -(sampleMean (fun j ↦ portfolioReturn (y j) z) /
        sampleStd (fun j ↦ portfolioReturn (y j) z)) :=
  rfl

/-- Positive scale invariance `sharpeRatioLoss (α • z) y = sharpeRatioLoss z y` for `0 < α`
(degree-`0` positive homogeneity of the Sharpe ratio). -/
theorem sharpeRatioLoss_scale_invariant {ν ι : Type*} [Fintype ν] [Fintype ι]
    {α : ℝ} (hα : 0 < α) (z : ι → ℝ) (y : ν → ι → ℝ) :
    sharpeRatioLoss (α • z) y = sharpeRatioLoss z y := by
  simp only [sharpeRatioLoss_apply, portfolioReturn_smul_right,
    sampleMean_smul, sampleStd_smul_of_nonneg hα.le, mul_div_mul_left _ _ hα.ne']

/-- Combined predictive and financial task loss `w * l_mse(\hat{y}_t, y_t) + l_SR(z_t^*, {y_j})`
(Section 3.1, `MyBib.tex:968-973`). -/
@[expose] def combinedTaskLoss {ν ι : Type*} [Fintype ν] [Fintype ι]
    (w : ℝ) (z yhat y₀ : ι → ℝ) (y : ν → ι → ℝ) : ℝ :=
  w * mseLoss yhat y₀ + sharpeRatioLoss z y

/-- Definitional unfolding of `combinedTaskLoss`. -/
theorem combinedTaskLoss_def {ν ι : Type*} [Fintype ν] [Fintype ι]
    (w : ℝ) (z yhat y₀ : ι → ℝ) (y : ν → ι → ℝ) :
    combinedTaskLoss w z yhat y₀ y = w * mseLoss yhat y₀ + sharpeRatioLoss z y :=
  rfl

/-- Evaluation formula for `combinedTaskLoss`. -/
@[simp, grind =]
theorem combinedTaskLoss_apply {ν ι : Type*} [Fintype ν] [Fintype ι]
    (w : ℝ) (z yhat y₀ : ι → ℝ) (y : ν → ι → ℝ) :
    combinedTaskLoss w z yhat y₀ y = w * mseLoss yhat y₀ + sharpeRatioLoss z y :=
  rfl

/-- Specialization of `combinedTaskLoss` at `w = 1 / 2` matching Section 3.1
(`MyBib.tex:968-973`). -/
theorem combinedTaskLoss_half_eq {ν ι : Type*} [Fintype ν] [Fintype ι]
    (z yhat y₀ : ι → ℝ) (y : ν → ι → ℝ) :
    combinedTaskLoss (1 / 2) z yhat y₀ y = (1 / 2) * mseLoss yhat y₀ + sharpeRatioLoss z y :=
  rfl

end TaskLosses

/-! ### 3. Competing investment systems (Section 3.1) -/

section CompetingSystems

/-- Equal-weight (EW) portfolio `z_i = 1 / n`
(Section 3.1, Item 1, `MyBib.tex:909-913`). -/
@[expose] def equalWeightPortfolio (ι : Type*) [Fintype ι] : ι → ℝ :=
  uniformDist ι

/-- Definitional unfolding of `equalWeightPortfolio`. -/
theorem equalWeightPortfolio_def (ι : Type*) [Fintype ι] :
    equalWeightPortfolio ι = uniformDist ι :=
  rfl

/-- Coordinatewise evaluation of `equalWeightPortfolio`. -/
@[simp, grind =]
theorem equalWeightPortfolio_apply (ι : Type*) [Fintype ι] (i : ι) :
    equalWeightPortfolio ι i = ((Fintype.card ι : ℝ)⁻¹) :=
  rfl

/-- Membership of `equalWeightPortfolio ι` in `portfolioSimplex ι` for `[Nonempty ι]`. -/
theorem equalWeightPortfolio_mem_portfolioSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    equalWeightPortfolio ι ∈ portfolioSimplex ι := by
  refine ⟨fun i ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [equalWeightPortfolio_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Base system expected return objective `\hat{y}_tᵀ z`
(Section 3.1, Item 3, `MyBib.tex:926-928`). -/
@[expose] def baseObj {ι : Type*} [Fintype ι] (yhat z : ι → ℝ) : ℝ :=
  dotProduct yhat z

/-- Definitional unfolding of `baseObj`. -/
theorem baseObj_def {ι : Type*} [Fintype ι] (yhat z : ι → ℝ) :
    baseObj yhat z = dotProduct yhat z :=
  rfl

/-- Evaluation formula for `baseObj`. -/
@[simp, grind =]
theorem baseObj_apply {ι : Type*} [Fintype ι] (yhat z : ι → ℝ) :
    baseObj yhat z = dotProduct yhat z :=
  rfl

/-- Upper bound `baseObj yhat z ≤ max_i yhat i` for every portfolio `z ∈ portfolioSimplex ι`
(Section 3.1, Item 3, `MyBib.tex:926-928`). -/
theorem baseObj_le_sup {ι : Type*} [Fintype ι] [Nonempty ι]
    (yhat : ι → ℝ) {z : ι → ℝ} (hz : z ∈ portfolioSimplex ι) :
    baseObj yhat z ≤ Finset.univ.sup' Finset.univ_nonempty yhat := by
  rw [baseObj_apply, dotProduct]
  calc
    (∑ i, yhat i * z i)
        ≤ ∑ i, (Finset.univ.sup' Finset.univ_nonempty yhat) * z i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' yhat (Finset.mem_univ i)) (hz.nonneg i)
    _ = (Finset.univ.sup' Finset.univ_nonempty yhat) * ∑ i, z i :=
          (Finset.mul_sum _ _ _).symm
    _ = Finset.univ.sup' Finset.univ_nonempty yhat := by rw [hz.sum_eq_one, mul_one]

/-- Attainment of the Base system supremum at a maximizing simplex vertex `Pi.single i₀ 1`
(Section 3.1, Item 3, `MyBib.tex:926-928`). -/
theorem exists_isMaxOn_baseObj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (yhat : ι → ℝ) :
    ∃ i₀ : ι,
      Pi.single i₀ (1 : ℝ) ∈ portfolioSimplex ι ∧
      baseObj yhat (Pi.single i₀ 1) = Finset.univ.sup' Finset.univ_nonempty yhat ∧
      ∀ z ∈ portfolioSimplex ι, baseObj yhat z ≤ baseObj yhat (Pi.single i₀ 1) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty yhat
  have hv_mem : Pi.single i₀ (1 : ℝ) ∈ portfolioSimplex ι := by
    refine ⟨fun i ↦ ?_, by simp⟩
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  have hv_val :
      baseObj yhat (Pi.single i₀ 1) = Finset.univ.sup' Finset.univ_nonempty yhat := by
    rw [baseObj_apply, dotProduct, hi₀, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₀))
  exact ⟨i₀, hv_mem, hv_val, fun z hz ↦ (baseObj_le_sup yhat hz).trans_eq hv_val.symm⟩

/-- Reduction of the nominal decision-layer objective `nominalObj` to `-baseObj` when the
deviation loss vanishes (`R = 0`) and `γ = 1` (Section 3.1, Item 3, `MyBib.tex:930-933`). -/
theorem nominalObj_eq_neg_baseObj_of_zero_risk {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (yhat z : ι → ℝ) :
    nominalObj (fun _ ↦ 0) ε 1 yhat z = -baseObj yhat z := by
  have hdev : deviationRisk (fun _ ↦ 0) ε z (uniformDist τ) = 0 := by
    simp [deviationRisk_def]
  simp [nominalObj_apply, baseObj_apply, hdev]

end CompetingSystems

/-! ### 4. Algorithm 1 training and Appendix E initialization -/

section AlgorithmAndInit

/-- Averaged epoch task loss `L = (1 / |κ|) ∑ t, l_task(t)` over training steps `κ`
(Algorithm 1, `MyBib.tex:835-841`). -/
@[expose] def epochTaskLoss {κ : Type*} [Fintype κ] (stepLoss : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ t, stepLoss t

/-- Definitional unfolding of `epochTaskLoss`. -/
theorem epochTaskLoss_def {κ : Type*} [Fintype κ] (stepLoss : κ → ℝ) :
    epochTaskLoss stepLoss = (Fintype.card κ : ℝ)⁻¹ * ∑ t, stepLoss t :=
  rfl

/-- Evaluation formula for `epochTaskLoss`. -/
@[simp, grind =]
theorem epochTaskLoss_apply {κ : Type*} [Fintype κ] (stepLoss : κ → ℝ) :
    epochTaskLoss stepLoss = (Fintype.card κ : ℝ)⁻¹ * ∑ t, stepLoss t :=
  rfl

/-- Nonnegativity of `epochTaskLoss` when every step loss is nonnegative. -/
theorem epochTaskLoss_nonneg_of_nonneg {κ : Type*} [Fintype κ]
    {stepLoss : κ → ℝ} (h : ∀ t, 0 ≤ stepLoss t) :
    0 ≤ epochTaskLoss stepLoss :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun t _ ↦ h t)

/-- Trainable end-to-end system parameters `(θ, γ, δ)`
(Algorithm 1, `MyBib.tex:833, 842`). -/
@[ext]
structure SystemParams (Θ : Type*) where
  /-- Prediction model parameters `θ`. -/
  theta : Θ
  /-- Risk-appetite weight `γ`. -/
  gamma : ℝ
  /-- Ambiguity radius parameter `δ`. -/
  delta : ℝ

/-- Gradient descent parameter update `(θ, γ, δ) ← (θ - η ∇_θ L, γ - η ∇_γ L, δ - η ∇_δ L)`
(Algorithm 1, line 10, `MyBib.tex:842`). -/
@[expose] def gradDescentUpdate {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (params : SystemParams Θ) (lr : ℝ)
    (gradTheta : Θ) (gradGamma gradDelta : ℝ) : SystemParams Θ where
  theta := params.theta - lr • gradTheta
  gamma := params.gamma - lr * gradGamma
  delta := params.delta - lr * gradDelta

/-- Definitional unfolding of `gradDescentUpdate`. -/
theorem gradDescentUpdate_def {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (params : SystemParams Θ) (lr : ℝ)
    (gradTheta : Θ) (gradGamma gradDelta : ℝ) :
    gradDescentUpdate params lr gradTheta gradGamma gradDelta =
      { theta := params.theta - lr • gradTheta
        gamma := params.gamma - lr * gradGamma
        delta := params.delta - lr * gradDelta } :=
  rfl

/-- `theta` component of `gradDescentUpdate`. -/
@[simp, grind =]
theorem gradDescentUpdate_theta {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (params : SystemParams Θ) (lr : ℝ)
    (gradTheta : Θ) (gradGamma gradDelta : ℝ) :
    (gradDescentUpdate params lr gradTheta gradGamma gradDelta).theta =
      params.theta - lr • gradTheta :=
  rfl

/-- `gamma` component of `gradDescentUpdate`. -/
@[simp, grind =]
theorem gradDescentUpdate_gamma {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (params : SystemParams Θ) (lr : ℝ)
    (gradTheta : Θ) (gradGamma gradDelta : ℝ) :
    (gradDescentUpdate params lr gradTheta gradGamma gradDelta).gamma =
      params.gamma - lr * gradGamma :=
  rfl

/-- `delta` component of `gradDescentUpdate`. -/
@[simp, grind =]
theorem gradDescentUpdate_delta {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (params : SystemParams Θ) (lr : ℝ)
    (gradTheta : Θ) (gradGamma gradDelta : ℝ) :
    (gradDescentUpdate params lr gradTheta gradGamma gradDelta).delta =
      params.delta - lr * gradDelta :=
  rfl

/-- Appendix E sample risk-appetite ratio
`\hat{γ}_j = (ẑᵀ Σ_ε(q) ẑ) / |ŷ_jᵀ ẑ|` (Appendix E, `MyBib.tex:2077-2079`). -/
@[expose] def initGammaSample {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (q : τ → ℝ) (yhat zhat : ι → ℝ) : ℝ :=
  dotProduct zhat (errorCovariance ε q *ᵥ zhat) / |dotProduct yhat zhat|

/-- Definitional unfolding of `initGammaSample`. -/
theorem initGammaSample_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (q : τ → ℝ) (yhat zhat : ι → ℝ) :
    initGammaSample ε q yhat zhat =
      dotProduct zhat (errorCovariance ε q *ᵥ zhat) / |dotProduct yhat zhat| :=
  rfl

/-- Evaluation formula for `initGammaSample`. -/
@[simp, grind =]
theorem initGammaSample_apply {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (q : τ → ℝ) (yhat zhat : ι → ℝ) :
    initGammaSample ε q yhat zhat =
      dotProduct zhat (errorCovariance ε q *ᵥ zhat) / |dotProduct yhat zhat| :=
  rfl

/-- Nonnegativity of `initGammaSample` whenever `q ≥ 0`
(Appendix E, `MyBib.tex:2077-2079`). -/
theorem initGammaSample_nonneg {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) {q : τ → ℝ} (hq : ∀ j, 0 ≤ q j) (yhat zhat : ι → ℝ) :
    0 ≤ initGammaSample ε q yhat zhat := by
  rw [initGammaSample_apply]
  refine div_nonneg ?_ (abs_nonneg _)
  let a : τ → ι → ℝ := fun j i ↦ zhat i * (ε j i - errorMean ε q i)
  have hquad : dotProduct zhat (errorCovariance ε q *ᵥ zhat) =
      ∑ j : τ, q j * (∑ i : ι, a j i) ^ 2 := by
    simp only [dotProduct, mulVec, errorCovariance_apply]
    calc
      (∑ i : ι, zhat i * ∑ k : ι,
          (∑ j : τ, q j * ((ε j i - errorMean ε q i) * (ε j k - errorMean ε q k))) * zhat k)
          = ∑ i : ι, ∑ k : ι, ∑ j : τ, q j * (a j i * a j k) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by dsimp [a]; ring
      _ = ∑ j : τ, ∑ i : ι, ∑ k : ι, q j * (a j i * a j k) := by
            have h1 : ∀ i : ι, (∑ k : ι, ∑ j : τ, q j * (a j i * a j k)) =
                ∑ j : τ, ∑ k : ι, q j * (a j i * a j k) := fun _ ↦ Finset.sum_comm
            simp_rw [h1]
            exact Finset.sum_comm
      _ = ∑ j : τ, q j * (∑ i : ι, a j i) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            rw [sq, Finset.sum_mul]
  rw [hquad]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j) (sq_nonneg _)

end AlgorithmAndInit

/-! ### 5. Concrete end-to-end system witness -/

section EndToEndWitness

/-- Concrete non-degenerate end-to-end witness on `m = Fin 2`, `n = Fin 2`, `τ = Fin 2`, `ν = Fin 2`
verifying `linearPrediction`, `predictionErrors`, `mseLoss`, `sharpeRatioLoss`,
`combinedTaskLoss`, `equalWeightPortfolio`, `baseObj`, and `initGammaSample`. -/
theorem endToEndSystem_witness :
    let θ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let x : Fin 2 → ℝ := ![1 / 5, 1 / 10]
    let y₀ : Fin 2 → ℝ := ![3 / 10, 1 / 10]
    let yHist : Fin 2 → Fin 2 → ℝ := ![ ![3 / 10, 1 / 10], ![1 / 10, 1 / 10] ]
    let yhatHist : Fin 2 → Fin 2 → ℝ := ![ ![1 / 10, 1 / 10], ![1 / 10, 1 / 10] ]
    let yOut : Fin 2 → Fin 2 → ℝ := ![ ![2 / 5, 0], ![0, 1 / 5] ]
    let zEW : Fin 2 → ℝ := equalWeightPortfolio (Fin 2)
    linearPrediction θ x = ![1 / 5, 1 / 5] ∧
      predictionErrors yHist yhatHist = ![ ![1 / 5, 0], ![0, 0] ] ∧
      mseLoss (linearPrediction θ x) y₀ = 1 / 100 ∧
      sharpeRatioLoss zEW yOut = -3 ∧
      combinedTaskLoss (1 / 2) zEW (linearPrediction θ x) y₀ yOut = -599 / 200 ∧
      zEW ∈ portfolioSimplex (Fin 2) ∧
      baseObj (linearPrediction θ x) zEW = 1 / 5 ∧
      initGammaSample (predictionErrors yHist yhatHist) (uniformDist (Fin 2))
        (linearPrediction θ x) zEW = 1 / 80 := by
  intro θ x y₀ yHist yhatHist yOut zEW
  have hpred : linearPrediction θ x = ![1 / 5, 1 / 5] := by
    ext i
    fin_cases i <;> simp [θ, x, Fin.sum_univ_two]; norm_num
  have herr : predictionErrors yHist yhatHist = ![ ![1 / 5, 0], ![0, 0] ] := by
    ext j i
    fin_cases j <;> fin_cases i <;> simp [yHist, yhatHist]; norm_num
  have hmse : mseLoss (linearPrediction θ x) y₀ = 1 / 100 := by
    rw [hpred]
    simp only [mseLoss_apply, y₀, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hret0 : portfolioReturn (yOut 0) zEW = 1 / 5 := by
    simp only [portfolioReturn_apply, zEW, equalWeightPortfolio_apply, yOut, dotProduct,
      Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hret1 : portfolioReturn (yOut 1) zEW = 1 / 10 := by
    simp only [portfolioReturn_apply, zEW, equalWeightPortfolio_apply, yOut, dotProduct,
      Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hmean : sampleMean (fun j ↦ portfolioReturn (yOut j) zEW) = 3 / 20 := by
    simp only [sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      Fin.isValue, hret0, hret1]
    norm_num
  have hstd : sampleStd (fun j ↦ portfolioReturn (yOut j) zEW) = 1 / 20 := by
    rw [sampleStd_apply, hmean]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, hret0, hret1]
    have hval : (2 : ℝ)⁻¹ * ((1 / 5 - 3 / 20) ^ 2 + (1 / 10 - 3 / 20) ^ 2) = (1 / 20) ^ 2 := by
      norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hsr : sharpeRatioLoss zEW yOut = -3 := by
    rw [sharpeRatioLoss_apply, hmean, hstd]
    norm_num
  have hcomb : combinedTaskLoss (1 / 2) zEW (linearPrediction θ x) y₀ yOut = -599 / 200 := by
    rw [combinedTaskLoss_apply, hmse, hsr]
    norm_num
  have hz_mem : zEW ∈ portfolioSimplex (Fin 2) :=
    equalWeightPortfolio_mem_portfolioSimplex (Fin 2)
  have hbase : baseObj (linearPrediction θ x) zEW = 1 / 5 := by
    rw [hpred]
    simp only [baseObj_apply, zEW, equalWeightPortfolio_apply, dotProduct,
      Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hgamma : initGammaSample (predictionErrors yHist yhatHist) (uniformDist (Fin 2))
      (linearPrediction θ x) zEW = 1 / 80 := by
    rw [initGammaSample_apply, herr, hpred]
    have hmu0 : errorMean (![ ![1 / 5, 0], ![0, 0] ] : Fin 2 → Fin 2 → ℝ)
        (uniformDist (Fin 2)) 0 = 1 / 10 := by
      simp only [errorMean_apply, uniformDist_apply, Fintype.card_fin, Nat.cast_ofNat,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hmu1 : errorMean (![ ![1 / 5, 0], ![0, 0] ] : Fin 2 → Fin 2 → ℝ)
        (uniformDist (Fin 2)) 1 = 0 := by
      simp only [errorMean_apply, uniformDist_apply, Fintype.card_fin, Nat.cast_ofNat,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hcov00 : errorCovariance (![ ![1 / 5, 0], ![0, 0] ] : Fin 2 → Fin 2 → ℝ)
        (uniformDist (Fin 2)) 0 0 = 1 / 100 := by
      simp only [errorCovariance_apply, hmu0, uniformDist_apply, Fintype.card_fin, Nat.cast_ofNat,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hcov01 : errorCovariance (![ ![1 / 5, 0], ![0, 0] ] : Fin 2 → Fin 2 → ℝ)
        (uniformDist (Fin 2)) 0 1 = 0 := by
      simp only [errorCovariance_apply, hmu0, hmu1, uniformDist_apply, Fintype.card_fin,
        Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hcov10 : errorCovariance (![ ![1 / 5, 0], ![0, 0] ] : Fin 2 → Fin 2 → ℝ)
        (uniformDist (Fin 2)) 1 0 = 0 := by
      simp only [errorCovariance_apply, hmu0, hmu1, uniformDist_apply, Fintype.card_fin,
        Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hcov11 : errorCovariance (![ ![1 / 5, 0], ![0, 0] ] : Fin 2 → Fin 2 → ℝ)
        (uniformDist (Fin 2)) 1 1 = 0 := by
      simp only [errorCovariance_apply, hmu1, uniformDist_apply, Fintype.card_fin, Nat.cast_ofNat,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    simp only [dotProduct, mulVec, zEW, equalWeightPortfolio_apply, Fintype.card_fin,
      Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      hcov00, hcov01, hcov10, hcov11]
    norm_num
  exact ⟨hpred, herr, hmse, hsr, hcomb, hz_mem, hbase, hgamma⟩

end EndToEndWitness

end Papers.arxiv_2206_05134

end
