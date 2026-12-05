module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mozhgan Pourmoradnasseri, Kaveh Khoshkhah,
   Amnir Hadachi, "Real-Time Calibration of Disaggregated Traffic Demand", arXiv:2210.17315,
   https://arxiv.org/abs/2210.17315. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Order.Basic

/-!
# Bounded-Variable OD Calibration, Bernoulli Time-Sampling, and Traffic Count Carryover

This module formalizes the upper-level bounded-variable non-negative least-squares (NNLSQ)
origin-destination (OD) demand calibration problem, probabilistic route assignment, unbiased
one-second Bernoulli departure-time sampling, and two-frame incomplete-trip sensor count updates
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17315.countResidual`, `Papers.arxiv_2210_17315.demandResidual`:
  discrepancy vectors $f(\mathbf{X}) = \mathbf{A}\mathbf{X} - \tilde{\mathbf{c}}$ and
  $g(\mathbf{X}) = \mathbf{X} - \tilde{\mathbf{X}}$.
* `Papers.arxiv_2210_17315.firstOptObjective`,
  `Papers.arxiv_2210_17315.secondOptObjective`,
  `Papers.arxiv_2210_17315.thirdOptObjective`:
  weighted Euclidean calibration objectives and the stacked block least-squares objective
  $\|\mathbf{A}'\mathbf{X} - \tilde{\mathbf{b}}\|_2$ built from
  `stackedCalibrationMatrix` and `stackedCalibrationTarget`.
* `Papers.arxiv_2210_17315.thirdOptObjective_sq`,
  `Papers.arxiv_2210_17315.secondOptObjective_eq_sqrt_mul_thirdOptObjective`,
  `Papers.arxiv_2210_17315.isMinOn_secondOptObjective_iff_thirdOptObjective`,
  `Papers.arxiv_2210_17315.firstOptObjective_le_sqrt_add_mul_secondOptObjective`:
  exact stacked squared-norm decomposition, equivalence of weighted root-sum-of-squares and
  Tikhonov block least squares for $\lambda = \sqrt{\beta_2 / \beta_1}$, and Cauchy–Schwarz
  comparison with the weighted norm-sum objective.
* `Papers.arxiv_2210_17315.exists_isMinOn_thirdOptObjective`,
  `Papers.arxiv_2210_17315.variational_ineq_thirdOptObjective`,
  `Papers.arxiv_2210_17315.quadratic_growth_thirdOptObjective`,
  `Papers.arxiv_2210_17315.existsUnique_isMinOn_thirdOptObjective`:
  box-constrained existence, first-order variational inequality, exact $\lambda^2$ strong
  convexity / quadratic growth on any convex feasible set, and strict uniqueness for
  $\lambda \neq 0$.
* `Papers.arxiv_2210_17315.calibratedOdDemand`,
  `Papers.arxiv_2210_17315.continuous_calibratedOdDemand`,
  `Papers.arxiv_2210_17315.tikhonov_tradeoff_thirdOptObjective`:
  canonical box-constrained OD demand minimizer, joint continuity in
  $(\mathbf{A}, \tilde{\mathbf{X}})$, and monotonicity of prior-demand and sensor-count residuals
  in the regularization weight $\lambda$.
* `Papers.arxiv_2210_17315.expectedRouteTrips`,
  `Papers.arxiv_2210_17315.bernoulliSecondPMF`,
  `Papers.arxiv_2210_17315.bernoulliFramePMF`,
  `Papers.arxiv_2210_17315.expected_frame_trips_eq`,
  `Papers.arxiv_2210_17315.expected_within_frame_sensor_crossings_eq`:
  route-level trip expectation $E_i = x^*_m P_i$, discrete 1-second Bernoulli sampling over a
  $\Delta$-second frame with exact unbiasedness $\mathbb{E}[N_i] = E_i$, and expected in-frame
  sensor crossings $E_i (\Delta - t_{ik}) / \Delta$.
* `Papers.arxiv_2210_17315.two_frame_arrival_bounds`,
  `Papers.arxiv_2210_17315.carryoverCrossingProb`,
  `Papers.arxiv_2210_17315.carryoverSensorHits`,
  `Papers.arxiv_2210_17315.adjustedSensorCount`:
  two-frame trip completion guarantee under $\theta \le \Delta$, carryover sensor crossing
  probabilities, total two-frame trip-count conservation, and carryover subtraction for
  subsequent-frame sensor counts.

## Source correspondence

* Section 3.4, Equations (10)–(12): `countResidual`, `demandResidual`, `firstOptObjective`,
  `secondOptObjective`, `stackedCalibrationMatrix`, `stackedCalibrationTarget`,
  `thirdOptObjective`, `calibratedOdDemand`, `continuous_calibratedOdDemand`.
* Section 6.1.2 (lines 457–458): `tikhonov_tradeoff_thirdOptObjective` and
  `tikhonov_tradeoff_calibratedOdDemand`.
* Section 3.5, Equation (13):
  `expectedRouteTrips`, `sum_expectedRouteTrips_eq`, `sum_expectedRouteTrips_mul_sensorProb_eq`.
* Section 3.6: `bernoulliSamplingProb`, `bernoulliSecondPMF`,
  `bernoulliFramePMF`, `expected_second_trips_eq`, `expected_bernoulliMeasure_trips_eq`,
  `expected_frame_trips_eq`, `expected_within_frame_sensor_crossings_eq`.
* Section 3.8 (lines 352–354): `inTimeFrame`, `two_frame_arrival_bounds`,
  `two_frame_arrival_dichotomy`, `carryoverCrossingProb`, `carryoverSensorHits`,
  `adjustedSensorCount`, `within_add_carryover_sensor_hits_eq`,
  `adjustedSensorCount_recovers_new_demand`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2210_17315

noncomputable section

/-! ### Euclidean $\ell_2$ norm helpers -/

private lemma l2Norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma sq_le_sq_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ b ↔ a ^ 2 ≤ b ^ 2 := by
  constructor
  · intro h
    nlinarith
  · intro h
    exact (abs_le_of_sq_le_sq' h hb).2

/-! ### OD Calibration Objectives & Stacked Block Least Squares -/

section CalibrationObjectives

variable {Q W : Type*}

/-- Sensor count residual vector $f(\mathbf{X}) = \mathbf{A}\mathbf{X} - \tilde{\mathbf{c}}$
comparing expected link counts against observed sensor measurements. -/
def countResidual [Fintype W] (A : Matrix Q W ℝ) (cObs : Q → ℝ) (X : W → ℝ) : Q → ℝ :=
  A *ᵥ X - cObs

lemma countResidual_def [Fintype W] (A : Matrix Q W ℝ) (cObs : Q → ℝ) (X : W → ℝ) :
    countResidual A cObs X = A *ᵥ X - cObs :=
  rfl

@[simp, grind =]
lemma countResidual_apply [Fintype W] (A : Matrix Q W ℝ) (cObs : Q → ℝ) (X : W → ℝ) (k : Q) :
    countResidual A cObs X k = (A *ᵥ X) k - cObs k :=
  rfl

/-- OD demand residual vector $g(\mathbf{X}) = \mathbf{X} - \tilde{\mathbf{X}}$ comparing the
candidate OD demand vector against the prior OD demand vector. -/
def demandResidual (XPrior X : W → ℝ) : W → ℝ :=
  X - XPrior

lemma demandResidual_def (XPrior X : W → ℝ) :
    demandResidual XPrior X = X - XPrior :=
  rfl

@[simp, grind =]
lemma demandResidual_apply (XPrior X : W → ℝ) (m : W) :
    demandResidual XPrior X m = X m - XPrior m :=
  rfl

/-- Weighted sum of Euclidean norms $\beta_1 \|f(\mathbf{X})\|_2 + \beta_2 \|g(\mathbf{X})\|_2$
for upper-level OD demand calibration. -/
def firstOptObjective [Fintype Q] [Fintype W] (β₁ β₂ : ℝ) (A : Matrix Q W ℝ) (cObs : Q → ℝ)
    (XPrior X : W → ℝ) : ℝ :=
  β₁ * ‖WithLp.toLp 2 (countResidual A cObs X)‖ +
    β₂ * ‖WithLp.toLp 2 (demandResidual XPrior X)‖

lemma firstOptObjective_def [Fintype Q] [Fintype W] (β₁ β₂ : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    firstOptObjective β₁ β₂ A cObs XPrior X =
      β₁ * ‖WithLp.toLp 2 (countResidual A cObs X)‖ +
        β₂ * ‖WithLp.toLp 2 (demandResidual XPrior X)‖ :=
  rfl

lemma firstOptObjective_nonneg [Fintype Q] [Fintype W] {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    0 ≤ firstOptObjective β₁ β₂ A cObs XPrior X := by
  unfold firstOptObjective
  positivity

/-- Weighted root-sum-of-squares objective
$\sqrt{\beta_1 \|f(\mathbf{X})\|_2^2 + \beta_2 \|g(\mathbf{X})\|_2^2}$ for OD calibration. -/
def secondOptObjective [Fintype Q] [Fintype W] (β₁ β₂ : ℝ) (A : Matrix Q W ℝ) (cObs : Q → ℝ)
    (XPrior X : W → ℝ) : ℝ :=
  Real.sqrt (β₁ * ‖WithLp.toLp 2 (countResidual A cObs X)‖ ^ 2 +
    β₂ * ‖WithLp.toLp 2 (demandResidual XPrior X)‖ ^ 2)

lemma secondOptObjective_def [Fintype Q] [Fintype W] (β₁ β₂ : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    secondOptObjective β₁ β₂ A cObs XPrior X =
      Real.sqrt (β₁ * ‖WithLp.toLp 2 (countResidual A cObs X)‖ ^ 2 +
        β₂ * ‖WithLp.toLp 2 (demandResidual XPrior X)‖ ^ 2) :=
  rfl

lemma secondOptObjective_nonneg [Fintype Q] [Fintype W] (β₁ β₂ : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    0 ≤ secondOptObjective β₁ β₂ A cObs XPrior X :=
  Real.sqrt_nonneg _

lemma secondOptObjective_sq [Fintype Q] [Fintype W] {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    secondOptObjective β₁ β₂ A cObs XPrior X ^ 2 =
      β₁ * ‖WithLp.toLp 2 (countResidual A cObs X)‖ ^ 2 +
        β₂ * ‖WithLp.toLp 2 (demandResidual XPrior X)‖ ^ 2 := by
  unfold secondOptObjective
  exact Real.sq_sqrt (by positivity)

/-- Stacked block calibration matrix $\mathbf{A}' = \begin{bmatrix} \mathbf{A} \\ \lambda \mathbf{I}
\end{bmatrix}$ indexed by `Q ⊕ W` rows and `W` columns. -/
def stackedCalibrationMatrix [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ) :
    Matrix (Q ⊕ W) W ℝ :=
  fun idx m ↦ Sum.casesOn idx (fun k ↦ A k m) (fun m' ↦ (lam • (1 : Matrix W W ℝ)) m' m)

lemma stackedCalibrationMatrix_def [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ) :
    stackedCalibrationMatrix lam A =
      fun idx m ↦ Sum.casesOn idx (fun k ↦ A k m) (fun m' ↦ (lam • (1 : Matrix W W ℝ)) m' m) :=
  rfl

@[simp, grind =]
lemma stackedCalibrationMatrix_inl [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ) (k : Q) (m : W) :
    stackedCalibrationMatrix lam A (Sum.inl k) m = A k m :=
  rfl

@[simp, grind =]
lemma stackedCalibrationMatrix_inr [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ) (m' m : W) :
    stackedCalibrationMatrix lam A (Sum.inr m') m = (lam • (1 : Matrix W W ℝ)) m' m :=
  rfl

/-- Stacked calibration target vector
$\tilde{\mathbf{b}} = \begin{bmatrix} \tilde{\mathbf{c}} \\ \lambda \tilde{\mathbf{X}}
\end{bmatrix}$ on `Q ⊕ W`. -/
def stackedCalibrationTarget (lam : ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) : Q ⊕ W → ℝ :=
  fun idx ↦ Sum.casesOn idx cObs (lam • XPrior)

lemma stackedCalibrationTarget_def (lam : ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) :
    stackedCalibrationTarget lam cObs XPrior = fun idx ↦ Sum.casesOn idx cObs (lam • XPrior) :=
  rfl

@[simp, grind =]
lemma stackedCalibrationTarget_inl (lam : ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) (k : Q) :
    stackedCalibrationTarget lam cObs XPrior (Sum.inl k) = cObs k :=
  rfl

@[simp, grind =]
lemma stackedCalibrationTarget_inr (lam : ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) (m : W) :
    stackedCalibrationTarget lam cObs XPrior (Sum.inr m) = lam * XPrior m :=
  rfl

@[simp, grind =]
lemma stackedCalibrationMatrix_mulVec_inl [Fintype W] [DecidableEq W] (lam : ℝ)
    (A : Matrix Q W ℝ) (X : W → ℝ) (k : Q) :
    (stackedCalibrationMatrix lam A *ᵥ X) (Sum.inl k) = (A *ᵥ X) k :=
  rfl

@[simp, grind =]
lemma stackedCalibrationMatrix_mulVec_inr [Fintype W] [DecidableEq W] (lam : ℝ)
    (A : Matrix Q W ℝ) (X : W → ℝ) (m : W) :
    (stackedCalibrationMatrix lam A *ᵥ X) (Sum.inr m) = lam * X m := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Stacked block least-squares objective $\|\mathbf{A}'\mathbf{X} - \tilde{\mathbf{b}}\|_2$ for
bounded-variable OD demand calibration with prior-confidence parameter $\lambda$. -/
def thirdOptObjective [Fintype Q] [Fintype W] [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior X : W → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (stackedCalibrationMatrix lam A *ᵥ X -
    stackedCalibrationTarget lam cObs XPrior)‖

lemma thirdOptObjective_def [Fintype Q] [Fintype W] [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    thirdOptObjective lam A cObs XPrior X =
      ‖WithLp.toLp 2 (stackedCalibrationMatrix lam A *ᵥ X -
        stackedCalibrationTarget lam cObs XPrior)‖ :=
  rfl

lemma thirdOptObjective_nonneg [Fintype Q] [Fintype W] [DecidableEq W] (lam : ℝ)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    0 ≤ thirdOptObjective lam A cObs XPrior X :=
  norm_nonneg _

/-- Exact stacked squared-norm decomposition:
$\|\mathbf{A}'\mathbf{X} - \tilde{\mathbf{b}}\|_2^2 =
  \|\mathbf{A}\mathbf{X} - \tilde{\mathbf{c}}\|_2^2 +
  \lambda^2 \|\mathbf{X} - \tilde{\mathbf{X}}\|_2^2$. -/
theorem thirdOptObjective_sq [Fintype Q] [Fintype W] [DecidableEq W] (lam : ℝ)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    thirdOptObjective lam A cObs XPrior X ^ 2 =
      ‖WithLp.toLp 2 (countResidual A cObs X)‖ ^ 2 +
        lam ^ 2 * ‖WithLp.toLp 2 (demandResidual XPrior X)‖ ^ 2 := by
  rw [thirdOptObjective, l2Norm_sq, l2Norm_sq, l2Norm_sq, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.sub_apply, stackedCalibrationMatrix_mulVec_inr, stackedCalibrationTarget_inr,
    demandResidual_apply]
  ring

/-- The stacked block least-squares objective coincides with the weighted root-sum-of-squares
objective with weights $\beta_1 = 1$ and $\beta_2 = \lambda^2$. -/
theorem thirdOptObjective_eq_secondOptObjective [Fintype Q] [Fintype W] [DecidableEq W] (lam : ℝ)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior X : W → ℝ) :
    thirdOptObjective lam A cObs XPrior X =
      secondOptObjective 1 (lam ^ 2) A cObs XPrior X := by
  rw [secondOptObjective, one_mul, ← thirdOptObjective_sq,
    Real.sqrt_sq (thirdOptObjective_nonneg lam A cObs XPrior X)]

/-- For $\beta_1 > 0$ and $\beta_2 \ge 0$, setting $\lambda = \sqrt{\beta_2 / \beta_1}$ scales
the stacked block least-squares objective by $\sqrt{\beta_1}$ to recover the weighted
root-sum-of-squares objective. -/
theorem secondOptObjective_eq_sqrt_mul_thirdOptObjective [Fintype Q] [Fintype W] [DecidableEq W]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (A : Matrix Q W ℝ) (cObs : Q → ℝ)
    (XPrior X : W → ℝ) :
    secondOptObjective β₁ β₂ A cObs XPrior X =
      Real.sqrt β₁ * thirdOptObjective (Real.sqrt (β₂ / β₁)) A cObs XPrior X := by
  have hdiv : 0 ≤ β₂ / β₁ := div_nonneg hβ₂ hβ₁.le
  have hrhs_nonneg :
      0 ≤ Real.sqrt β₁ * thirdOptObjective (Real.sqrt (β₂ / β₁)) A cObs XPrior X :=
    mul_nonneg (Real.sqrt_nonneg _) (thirdOptObjective_nonneg _ A cObs XPrior X)
  rw [← Real.sqrt_sq hrhs_nonneg, mul_pow, Real.sq_sqrt hβ₁.le, thirdOptObjective_sq,
    Real.sq_sqrt hdiv, secondOptObjective]
  congr 1
  field_simp [hβ₁.ne']

/-- Minimizing the weighted root-sum-of-squares objective on a box `Set.Icc l u` with
$\beta_1 > 0$ and $\beta_2 \ge 0$ is equivalent to minimizing the stacked block least-squares
objective with $\lambda = \sqrt{\beta_2 / \beta_1}$. -/
theorem isMinOn_secondOptObjective_iff_thirdOptObjective [Fintype Q] [Fintype W] [DecidableEq W]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (A : Matrix Q W ℝ) (cObs : Q → ℝ)
    (XPrior l u XStar : W → ℝ) :
    IsMinOn (secondOptObjective β₁ β₂ A cObs XPrior) (Set.Icc l u) XStar ↔
      IsMinOn (thirdOptObjective (Real.sqrt (β₂ / β₁)) A cObs XPrior) (Set.Icc l u) XStar := by
  have hsqrt : 0 < Real.sqrt β₁ := Real.sqrt_pos.mpr hβ₁
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    secondOptObjective_eq_sqrt_mul_thirdOptObjective hβ₁ hβ₂]
  exact forall₂_congr fun X _ ↦ mul_le_mul_iff_right₀ hsqrt

/-- Cauchy–Schwarz comparison between the weighted norm-sum objective and the weighted
root-sum-of-squares objective for non-negative weights $\beta_1, \beta_2 \ge 0$. -/
theorem firstOptObjective_le_sqrt_add_mul_secondOptObjective [Fintype Q] [Fintype W]
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (A : Matrix Q W ℝ) (cObs : Q → ℝ)
    (XPrior X : W → ℝ) :
    firstOptObjective β₁ β₂ A cObs XPrior X ≤
      Real.sqrt (β₁ + β₂) * secondOptObjective β₁ β₂ A cObs XPrior X := by
  set u := ‖WithLp.toLp 2 (countResidual A cObs X)‖
  set v := ‖WithLp.toLp 2 (demandResidual XPrior X)‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hrhs : 0 ≤ Real.sqrt (β₁ + β₂) * secondOptObjective β₁ β₂ A cObs XPrior X :=
    mul_nonneg (Real.sqrt_nonneg _) (secondOptObjective_nonneg β₁ β₂ A cObs XPrior X)
  rw [sq_le_sq_iff_of_nonneg (firstOptObjective_nonneg hβ₁ hβ₂ A cObs XPrior X) hrhs]
  rw [mul_pow, Real.sq_sqrt (add_nonneg hβ₁ hβ₂), secondOptObjective_sq hβ₁ hβ₂,
    firstOptObjective]
  have hcs : 0 ≤ β₁ * β₂ * (u - v) ^ 2 := mul_nonneg (mul_nonneg hβ₁ hβ₂) (sq_nonneg (u - v))
  nlinarith

/-- Whenever $\lambda \neq 0$, the stacked block matrix $\mathbf{A}'$ has trivial kernel
($\mathbf{A}'\mathbf{X} = 0 \iff \mathbf{X} = 0$), i.e., full column rank. -/
theorem stackedCalibrationMatrix_mulVec_eq_zero_iff [Fintype W] [DecidableEq W] {lam : ℝ}
    (hlam : lam ≠ 0) (A : Matrix Q W ℝ) (X : W → ℝ) :
    stackedCalibrationMatrix lam A *ᵥ X = 0 ↔ X = 0 := by
  constructor
  · intro h
    funext m
    have hm : (stackedCalibrationMatrix lam A *ᵥ X) (Sum.inr m) = 0 := congr_fun h (Sum.inr m)
    rw [stackedCalibrationMatrix_mulVec_inr] at hm
    exact (mul_eq_zero.mp hm).resolve_left hlam
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- Whenever $\lambda \neq 0$, multiplication by `stackedCalibrationMatrix lam A` is injective. -/
theorem stackedCalibrationMatrix_mulVec_injective [Fintype W] [DecidableEq W] {lam : ℝ}
    (hlam : lam ≠ 0) (A : Matrix Q W ℝ) :
    Function.Injective (stackedCalibrationMatrix lam A *ᵥ ·) := by
  intro X₁ X₂ h
  dsimp only at h
  have hsub : stackedCalibrationMatrix lam A *ᵥ (X₁ - X₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp ((stackedCalibrationMatrix_mulVec_eq_zero_iff hlam A (X₁ - X₂)).mp hsub)

end CalibrationObjectives

/-! ### Existence, Variational Inequality, Quadratic Growth, Uniqueness & Continuity -/

/-- Compactness of the coordinatewise demand box `Set.Icc l u` in `W → ℝ`. -/
private lemma isCompact_box {W : Type*} (l u : W → ℝ) : IsCompact (Set.Icc l u) := by
  have heq : Set.Icc l u = Set.univ.pi fun m ↦ Set.Icc (l m) (u m) := by
    ext X
    simp [Set.mem_Icc, Pi.le_def]
  rw [heq]
  exact isCompact_univ_pi fun m ↦ isCompact_Icc

section CalibrationMinimization

variable {Q W : Type*} [Fintype Q] [Fintype W]

/-- Joint continuity of `thirdOptObjective lam` in `(A, XPrior, X)`. -/
theorem continuous_thirdOptObjective_uncurry [DecidableEq W] (lam : ℝ) (cObs : Q → ℝ) :
    Continuous (fun p : Matrix Q W ℝ × (W → ℝ) × (W → ℝ) ↦
      thirdOptObjective lam p.1 cObs p.2.1 p.2.2) := by
  unfold thirdOptObjective
  refine continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Q ⊕ W ↦ ℝ)).comp ?_)
  rw [continuous_pi_iff]
  intro idx
  cases idx with
  | inl k =>
    simp only [Pi.sub_apply, stackedCalibrationMatrix_mulVec_inl, stackedCalibrationTarget_inl]
    simp only [Matrix.mulVec, dotProduct]
    change Continuous fun p : Matrix Q W ℝ × (W → ℝ) × (W → ℝ) ↦
      (∑ m : W, (p.1 : Q → W → ℝ) k m * p.2.2 m) - cObs k
    fun_prop
  | inr m =>
    simp only [Pi.sub_apply, stackedCalibrationMatrix_mulVec_inr, stackedCalibrationTarget_inr]
    fun_prop

/-- Continuity of `thirdOptObjective lam A cObs XPrior` in the demand vector `X`. -/
theorem continuous_thirdOptObjective [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ) (cObs : Q → ℝ)
    (XPrior : W → ℝ) :
    Continuous (thirdOptObjective lam A cObs XPrior) := by
  unfold thirdOptObjective
  refine continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Q ⊕ W ↦ ℝ)).comp ?_)
  rw [continuous_pi_iff]
  intro idx
  cases idx with
  | inl k =>
    simp only [Pi.sub_apply, stackedCalibrationMatrix_mulVec_inl, stackedCalibrationTarget_inl]
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  | inr m =>
    simp only [Pi.sub_apply, stackedCalibrationMatrix_mulVec_inr, stackedCalibrationTarget_inr]
    fun_prop

/-- Existence of a box-constrained OD demand minimizer on `Set.Icc l u` whenever `l ≤ u`. -/
theorem exists_isMinOn_thirdOptObjective [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior : W → ℝ) {l u : W → ℝ} (hlu : l ≤ u) :
    ∃ XStar ∈ Set.Icc l u, IsMinOn (thirdOptObjective lam A cObs XPrior) (Set.Icc l u) XStar :=
  (isCompact_box l u).exists_isMinOn (Set.nonempty_Icc.mpr hlu)
    (continuous_thirdOptObjective lam A cObs XPrior).continuousOn

/-- On any feasible set `S`, minimizing `thirdOptObjective` is equivalent to minimizing its
square `thirdOptObjective ^ 2`. -/
theorem isMinOn_thirdOptObjective_iff_sq [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior : W → ℝ) (S : Set (W → ℝ)) (XStar : W → ℝ) :
    IsMinOn (thirdOptObjective lam A cObs XPrior) S XStar ↔
      IsMinOn (fun X ↦ thirdOptObjective lam A cObs XPrior X ^ 2) S XStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  exact forall₂_congr fun X _ ↦ sq_le_sq_iff_of_nonneg
    (thirdOptObjective_nonneg lam A cObs XPrior XStar)
    (thirdOptObjective_nonneg lam A cObs XPrior X)

/-- Exact polynomial expansion of `thirdOptObjective ^ 2` along a line segment `XStar + t • D`. -/
private lemma thirdOptObjective_sq_line [DecidableEq W] (lam : ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior XStar D : W → ℝ) (t : ℝ) :
    thirdOptObjective lam A cObs XPrior (XStar + t • D) ^ 2 =
      thirdOptObjective lam A cObs XPrior XStar ^ 2 +
        2 * t * (∑ k : Q, (A *ᵥ XStar - cObs) k * (A *ᵥ D) k +
          lam ^ 2 * ∑ m : W, (XStar m - XPrior m) * D m) +
        t ^ 2 * (‖WithLp.toLp 2 (A *ᵥ D)‖ ^ 2 + lam ^ 2 * ‖WithLp.toLp 2 D‖ ^ 2) := by
  have hcount :
      ‖WithLp.toLp 2 (countResidual A cObs (XStar + t • D))‖ ^ 2 =
        ‖WithLp.toLp 2 (countResidual A cObs XStar)‖ ^ 2 +
          2 * t * ∑ k : Q, (A *ᵥ XStar - cObs) k * (A *ᵥ D) k +
          t ^ 2 * ‖WithLp.toLp 2 (A *ᵥ D)‖ ^ 2 := by
    rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [countResidual_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hdemand :
      ‖WithLp.toLp 2 (demandResidual XPrior (XStar + t • D))‖ ^ 2 =
        ‖WithLp.toLp 2 (demandResidual XPrior XStar)‖ ^ 2 +
          2 * t * ∑ m : W, (XStar m - XPrior m) * D m +
          t ^ 2 * ‖WithLp.toLp 2 D‖ ^ 2 := by
    rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [demandResidual_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [thirdOptObjective_sq, thirdOptObjective_sq, hcount, hdemand]
  ring

/-- First-order variational inequality for a minimizer `XStar` of `thirdOptObjective` on any
convex feasible set `S` (in particular `Set.Icc l u`). -/
theorem variational_ineq_thirdOptObjective [DecidableEq W] {lam : ℝ} {A : Matrix Q W ℝ}
    {cObs : Q → ℝ} {XPrior : W → ℝ} {S : Set (W → ℝ)} (hS : Convex ℝ S) {XStar : W → ℝ}
    (hXStar : XStar ∈ S) (hmin : IsMinOn (thirdOptObjective lam A cObs XPrior) S XStar)
    {X : W → ℝ} (hX : X ∈ S) :
    0 ≤ ∑ k : Q, (A *ᵥ XStar - cObs) k * (A *ᵥ (X - XStar)) k +
      lam ^ 2 * ∑ m : W, (XStar m - XPrior m) * (X m - XStar m) := by
  have hmin_sq := (isMinOn_thirdOptObjective_iff_sq lam A cObs XPrior S XStar).mp hmin
  set G := ∑ k : Q, (A *ᵥ XStar - cObs) k * (A *ᵥ (X - XStar)) k +
    lam ^ 2 * ∑ m : W, (XStar m - XPrior m) * (X m - XStar m)
  set M := ‖WithLp.toLp 2 (A *ᵥ (X - XStar))‖ ^ 2 + lam ^ 2 * ‖WithLp.toLp 2 (X - XStar)‖ ^ 2
  have hM_nonneg : 0 ≤ M := by positivity
  by_contra hG_neg
  push Not at hG_neg
  have hmem_seg : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → XStar + t • (X - XStar) ∈ S := by
    intro t ht0 ht1
    have hconv : (1 - t) • XStar + t • X ∈ S := hS hXStar hX (by linarith) ht0 (by ring)
    have heq : (1 - t) • XStar + t • X = XStar + t • (X - XStar) := by
      ext m
      simp [smul_eq_mul]
      ring
    rwa [heq] at hconv
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have h1 : thirdOptObjective lam A cObs XPrior XStar ^ 2 ≤
        thirdOptObjective lam A cObs XPrior X ^ 2 := hmin_sq hX
    have hexp := thirdOptObjective_sq_line lam A cObs XPrior XStar (X - XStar) 1
    rw [one_smul, add_sub_cancel] at hexp
    simp only [Pi.sub_apply] at hexp
    change thirdOptObjective lam A cObs XPrior X ^ 2 =
      thirdOptObjective lam A cObs XPrior XStar ^ 2 + 2 * 1 * G + 1 ^ 2 * M at hexp
    linarith [h1, hexp, hM0]
  · set t := min 1 (-G / M)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hG_neg) hM_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ -G / M := min_le_right _ _
    have htM : t * M ≤ -G := (le_div_iff₀ hM_pos).mp ht_le_div
    have hseg_ineq :
        thirdOptObjective lam A cObs XPrior XStar ^ 2 ≤
          thirdOptObjective lam A cObs XPrior (XStar + t • (X - XStar)) ^ 2 :=
      hmin_sq (hmem_seg ht_pos.le ht_le_one)
    have hexp := thirdOptObjective_sq_line lam A cObs XPrior XStar (X - XStar) t
    simp only [Pi.sub_apply] at hexp
    change thirdOptObjective lam A cObs XPrior (XStar + t • (X - XStar)) ^ 2 =
      thirdOptObjective lam A cObs XPrior XStar ^ 2 + 2 * t * G + t ^ 2 * M at hexp
    nlinarith

/-- Exact quadratic growth bound for any minimizer `XStar` of `thirdOptObjective` on a convex set
`S` (such as `Set.Icc l u`). -/
theorem quadratic_growth_thirdOptObjective [DecidableEq W] {lam : ℝ} {A : Matrix Q W ℝ}
    {cObs : Q → ℝ} {XPrior : W → ℝ} {S : Set (W → ℝ)} (hS : Convex ℝ S) {XStar : W → ℝ}
    (hXStar : XStar ∈ S) (hmin : IsMinOn (thirdOptObjective lam A cObs XPrior) S XStar)
    {X : W → ℝ} (hX : X ∈ S) :
    lam ^ 2 * ‖WithLp.toLp 2 (X - XStar)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ (X - XStar))‖ ^ 2 ≤
      thirdOptObjective lam A cObs XPrior X ^ 2 -
        thirdOptObjective lam A cObs XPrior XStar ^ 2 := by
  have hvar := variational_ineq_thirdOptObjective hS hXStar hmin hX
  have hexp := thirdOptObjective_sq_line lam A cObs XPrior XStar (X - XStar) 1
  rw [one_smul, add_sub_cancel] at hexp
  simp only [Pi.sub_apply] at hvar hexp
  linarith

/-- Uniqueness of the minimizer of `thirdOptObjective` on any convex set `S` when `lam ≠ 0`. -/
theorem eq_of_isMinOn_thirdOptObjective [DecidableEq W] {lam : ℝ} (hlam : lam ≠ 0)
    {A : Matrix Q W ℝ} {cObs : Q → ℝ} {XPrior : W → ℝ} {S : Set (W → ℝ)} (hS : Convex ℝ S)
    {X₁ X₂ : W → ℝ} (hX₁ : X₁ ∈ S) (hX₂ : X₂ ∈ S)
    (hmin₁ : IsMinOn (thirdOptObjective lam A cObs XPrior) S X₁)
    (hmin₂ : IsMinOn (thirdOptObjective lam A cObs XPrior) S X₂) :
    X₁ = X₂ := by
  have hval : thirdOptObjective lam A cObs XPrior X₁ = thirdOptObjective lam A cObs XPrior X₂ :=
    le_antisymm (hmin₁ hX₂) (hmin₂ hX₁)
  have hqg := quadratic_growth_thirdOptObjective hS hX₁ hmin₁ hX₂
  rw [hval, sub_self] at hqg
  have hlam_pos : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have hA_nonneg : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ (X₂ - X₁))‖ ^ 2 := sq_nonneg _
  have hnorm_sq_nonneg : 0 ≤ ‖WithLp.toLp 2 (X₂ - X₁)‖ ^ 2 := sq_nonneg _
  have hnorm_sq_zero : ‖WithLp.toLp 2 (X₂ - X₁)‖ ^ 2 = 0 := by nlinarith
  have htoLp_zero : WithLp.toLp 2 (X₂ - X₁) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq_zero)
  have hdiff_zero : X₂ - X₁ = 0 := congr_arg WithLp.ofLp htoLp_zero
  exact (sub_eq_zero.mp hdiff_zero).symm

/-- Strict existence and uniqueness (`ExistsUnique`) of the box-constrained OD demand minimizer
on `Set.Icc l u` whenever `lam ≠ 0` and `l ≤ u`. -/
theorem existsUnique_isMinOn_thirdOptObjective [DecidableEq W] {lam : ℝ} (hlam : lam ≠ 0)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) {l u : W → ℝ} (hlu : l ≤ u) :
    ∃! XStar, XStar ∈ Set.Icc l u ∧
      IsMinOn (thirdOptObjective lam A cObs XPrior) (Set.Icc l u) XStar := by
  obtain ⟨XStar, hmem, hmin⟩ := exists_isMinOn_thirdOptObjective lam A cObs XPrior hlu
  refine ⟨XStar, ⟨hmem, hmin⟩, fun X ⟨hXmem, hXmin⟩ ↦ ?_⟩
  exact eq_of_isMinOn_thirdOptObjective hlam (convex_Icc l u) hXmem hmem hXmin hmin

/-- Canonical selector for the calibrated OD demand vector minimizing
`thirdOptObjective lam A cObs XPrior` over the box `Set.Icc l u` when `l ≤ u` (and returning `l`
when the box is empty). -/
def calibratedOdDemand [DecidableEq W] (lam : ℝ) (l u : W → ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior : W → ℝ) : W → ℝ :=
  let _ := Classical.propDecidable (l ≤ u)
  if hlu : l ≤ u then
    (exists_isMinOn_thirdOptObjective lam A cObs XPrior hlu).choose
  else
    l

lemma calibratedOdDemand_def [DecidableEq W] (lam : ℝ) (l u : W → ℝ) (A : Matrix Q W ℝ)
    (cObs : Q → ℝ) (XPrior : W → ℝ) :
    calibratedOdDemand lam l u A cObs XPrior =
      let _ := Classical.propDecidable (l ≤ u)
      if hlu : l ≤ u then
        (exists_isMinOn_thirdOptObjective lam A cObs XPrior hlu).choose
      else
        l :=
  rfl

lemma calibratedOdDemand_of_not_le [DecidableEq W] (lam : ℝ) {l u : W → ℝ} (hlu : ¬ l ≤ u)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) :
    calibratedOdDemand lam l u A cObs XPrior = l := by
  dsimp only [calibratedOdDemand]
  split_ifs
  rfl

/-- When `l ≤ u`, `calibratedOdDemand` lies inside the box `Set.Icc l u`. -/
theorem calibratedOdDemand_mem_Icc [DecidableEq W] (lam : ℝ) {l u : W → ℝ} (hlu : l ≤ u)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) :
    calibratedOdDemand lam l u A cObs XPrior ∈ Set.Icc l u := by
  dsimp only [calibratedOdDemand]
  split_ifs
  exact (exists_isMinOn_thirdOptObjective lam A cObs XPrior hlu).choose_spec.1

/-- Explicit lower and upper bound inequalities for `calibratedOdDemand` when `l ≤ u`. -/
theorem calibratedOdDemand_bounds [DecidableEq W] (lam : ℝ) {l u : W → ℝ} (hlu : l ≤ u)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) :
    l ≤ calibratedOdDemand lam l u A cObs XPrior ∧
      calibratedOdDemand lam l u A cObs XPrior ≤ u :=
  calibratedOdDemand_mem_Icc lam hlu A cObs XPrior

/-- When `l ≤ u`, `calibratedOdDemand` minimizes `thirdOptObjective` on `Set.Icc l u`. -/
theorem calibratedOdDemand_spec [DecidableEq W] (lam : ℝ) {l u : W → ℝ} (hlu : l ≤ u)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) :
    IsMinOn (thirdOptObjective lam A cObs XPrior) (Set.Icc l u)
      (calibratedOdDemand lam l u A cObs XPrior) := by
  dsimp only [calibratedOdDemand]
  split_ifs
  exact (exists_isMinOn_thirdOptObjective lam A cObs XPrior hlu).choose_spec.2

/-- Non-negativity of `calibratedOdDemand` whenever `0 ≤ l` (for any upper bound `u`). -/
theorem calibratedOdDemand_nonneg [DecidableEq W] (lam : ℝ) {l u : W → ℝ} (hl : 0 ≤ l)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) :
    0 ≤ calibratedOdDemand lam l u A cObs XPrior := by
  classical
  by_cases hlu : l ≤ u
  · exact hl.trans (calibratedOdDemand_mem_Icc lam hlu A cObs XPrior).1
  · rw [calibratedOdDemand_of_not_le lam hlu]
    exact hl

/-- Uniqueness characterization: when `lam ≠ 0`, any minimizer of `thirdOptObjective` in
`Set.Icc l u` equals `calibratedOdDemand`. -/
theorem eq_calibratedOdDemand_of_isMinOn [DecidableEq W] {lam : ℝ} (hlam : lam ≠ 0)
    {l u : W → ℝ} {A : Matrix Q W ℝ} {cObs : Q → ℝ} {XPrior X : W → ℝ}
    (hX : X ∈ Set.Icc l u)
    (hmin : IsMinOn (thirdOptObjective lam A cObs XPrior) (Set.Icc l u) X) :
    X = calibratedOdDemand lam l u A cObs XPrior := by
  have hlu : l ≤ u := hX.1.trans hX.2
  exact eq_of_isMinOn_thirdOptObjective hlam (convex_Icc l u) hX
    (calibratedOdDemand_mem_Icc lam hlu A cObs XPrior) hmin
    (calibratedOdDemand_spec lam hlu A cObs XPrior)

/-- Quantitative stability bound comparing `calibratedOdDemand` at two parameter pairs
`(A, XPrior)` and `(A', XPrior')` via symmetric quadratic growth. -/
theorem norm_sub_calibratedOdDemand_sq_le [DecidableEq W] {lam : ℝ} {l u : W → ℝ} (hlu : l ≤ u)
    (A A' : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior XPrior' : W → ℝ) :
    2 * lam ^ 2 * ‖WithLp.toLp 2
        (calibratedOdDemand lam l u A cObs XPrior -
          calibratedOdDemand lam l u A' cObs XPrior')‖ ^ 2 ≤
      (thirdOptObjective lam A cObs XPrior
          (calibratedOdDemand lam l u A' cObs XPrior') ^ 2 -
        thirdOptObjective lam A' cObs XPrior'
          (calibratedOdDemand lam l u A' cObs XPrior') ^ 2) +
      (thirdOptObjective lam A' cObs XPrior'
          (calibratedOdDemand lam l u A cObs XPrior) ^ 2 -
        thirdOptObjective lam A cObs XPrior
          (calibratedOdDemand lam l u A cObs XPrior) ^ 2) := by
  set X := calibratedOdDemand lam l u A cObs XPrior
  set X' := calibratedOdDemand lam l u A' cObs XPrior'
  have hX_mem : X ∈ Set.Icc l u := calibratedOdDemand_mem_Icc lam hlu A cObs XPrior
  have hX'_mem : X' ∈ Set.Icc l u := calibratedOdDemand_mem_Icc lam hlu A' cObs XPrior'
  have hqg1 := quadratic_growth_thirdOptObjective (convex_Icc l u) hX_mem
    (calibratedOdDemand_spec lam hlu A cObs XPrior) hX'_mem
  have hqg2 := quadratic_growth_thirdOptObjective (convex_Icc l u) hX'_mem
    (calibratedOdDemand_spec lam hlu A' cObs XPrior') hX_mem
  have hrev : ‖WithLp.toLp 2 (X' - X)‖ = ‖WithLp.toLp 2 (X - X')‖ := by
    rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
  have hA1 : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ (X' - X))‖ ^ 2 := sq_nonneg _
  have hA2 : 0 ≤ ‖WithLp.toLp 2 (A' *ᵥ (X - X'))‖ ^ 2 := sq_nonneg _
  rw [hrev] at hqg1
  linarith

/-- Continuity of `(A, XPrior) ↦ calibratedOdDemand lam l u A cObs XPrior` whenever `lam ≠ 0`
and `l ≤ u`. -/
theorem continuous_calibratedOdDemand [DecidableEq W] {lam : ℝ} {l u : W → ℝ} {cObs : Q → ℝ}
    (hlam : lam ≠ 0) (hlu : l ≤ u) :
    Continuous (fun p : Matrix Q W ℝ × (W → ℝ) ↦
      calibratedOdDemand lam l u p.1 cObs p.2) := by
  set F : Matrix Q W ℝ × (W → ℝ) → W → ℝ :=
    fun p ↦ calibratedOdDemand lam l u p.1 cObs p.2
  set φ : (Matrix Q W ℝ × (W → ℝ)) → (W → ℝ) → ℝ :=
    fun p Y ↦ thirdOptObjective lam p.1 cObs p.2 Y ^ 2
  have hφ_cont : Continuous (fun z : (Matrix Q W ℝ × (W → ℝ)) × (W → ℝ) ↦ φ z.1 z.2) := by
    have hbase := (continuous_thirdOptObjective_uncurry (Q := Q) (W := W) lam cObs).comp
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))
    exact hbase.pow 2
  have htoLp_cont : Continuous (fun p ↦ WithLp.toLp 2 (F p)) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
    set δ := lam ^ 2 * ε ^ 2
    have hδ : 0 < δ := mul_pos hlam2 (sq_pos_of_pos hε)
    have hpoint : ∀ y ∈ Set.Icc l u,
        ∀ᶠ z : (Matrix Q W ℝ × (W → ℝ)) × (W → ℝ) in nhds (p₀, y),
          |φ z.1 z.2 - φ p₀ z.2| < δ := by
      intro y _
      have hdiff_cont : Continuous (fun z : (Matrix Q W ℝ × (W → ℝ)) × (W → ℝ) ↦
          |φ z.1 z.2 - φ p₀ z.2|) := by
        have hp₀_cont : Continuous (fun z : (Matrix Q W ℝ × (W → ℝ)) × (W → ℝ) ↦ φ p₀ z.2) :=
          ((continuous_thirdOptObjective lam p₀.1 cObs p₀.2).pow 2).comp continuous_snd
        exact (hφ_cont.sub hp₀_cont).abs
      have hopen : IsOpen {z : (Matrix Q W ℝ × (W → ℝ)) × (W → ℝ) |
          |φ z.1 z.2 - φ p₀ z.2| < δ} :=
        isOpen_lt hdiff_cont continuous_const
      refine hopen.mem_nhds ?_
      simp [hδ]
    have hunif : ∀ᶠ p in nhds p₀, ∀ y ∈ Set.Icc l u, |φ p y - φ p₀ y| < δ :=
      (isCompact_box l u).eventually_forall_of_forall_eventually hpoint
    refine hunif.mono fun p hp ↦ ?_
    have hp_p₀ : |φ p (F p₀) - φ p₀ (F p₀)| < δ :=
      hp (F p₀) (calibratedOdDemand_mem_Icc lam hlu p₀.1 cObs p₀.2)
    have hp_p : |φ p (F p) - φ p₀ (F p)| < δ :=
      hp (F p) (calibratedOdDemand_mem_Icc lam hlu p.1 cObs p.2)
    have hstab := norm_sub_calibratedOdDemand_sq_le (lam := lam) hlu p.1 p₀.1 cObs p.2 p₀.2
    have habs1 : φ p (F p₀) - φ p₀ (F p₀) ≤ |φ p (F p₀) - φ p₀ (F p₀)| := le_abs_self _
    have habs2 : φ p₀ (F p) - φ p (F p) ≤ |φ p (F p) - φ p₀ (F p)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hsq_lt : ‖WithLp.toLp 2 (F p - F p₀)‖ ^ 2 < ε ^ 2 := by
      have h2 : 2 * lam ^ 2 * ‖WithLp.toLp 2 (F p - F p₀)‖ ^ 2 < 2 * δ := by
        linarith [hstab, habs1, habs2, hp_p₀, hp_p]
      have h3 : 2 * lam ^ 2 * ‖WithLp.toLp 2 (F p - F p₀)‖ ^ 2 < 2 * lam ^ 2 * ε ^ 2 := by
        simpa [δ, mul_assoc] using h2
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    rw [dist_eq_norm, ← WithLp.toLp_sub]
    nlinarith [norm_nonneg (WithLp.toLp 2 (F p - F p₀))]
  exact (PiLp.continuous_ofLp 2 (fun _ : W ↦ ℝ)).comp htoLp_cont

/-- Tikhonov regularization trade-off: for $0 \le \lambda_1 < \lambda_2$ and minimizers
$\mathbf{X}_1, \mathbf{X}_2 \in S$ of `thirdOptObjective` at $\lambda_1$ and $\lambda_2$,
increasing $\lambda$ decreases the prior-demand residual norm and increases the sensor-count
residual norm. -/
theorem tikhonov_tradeoff_thirdOptObjective [DecidableEq W] {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂) {A : Matrix Q W ℝ} {cObs : Q → ℝ}
    {XPrior : W → ℝ} {S : Set (W → ℝ)} {X₁ X₂ : W → ℝ} (hX₁ : X₁ ∈ S) (hX₂ : X₂ ∈ S)
    (hmin₁ : IsMinOn (thirdOptObjective lam₁ A cObs XPrior) S X₁)
    (hmin₂ : IsMinOn (thirdOptObjective lam₂ A cObs XPrior) S X₂) :
    ‖WithLp.toLp 2 (demandResidual XPrior X₂)‖ ≤
        ‖WithLp.toLp 2 (demandResidual XPrior X₁)‖ ∧
      ‖WithLp.toLp 2 (countResidual A cObs X₁)‖ ≤
        ‖WithLp.toLp 2 (countResidual A cObs X₂)‖ := by
  have hsq₁ := ((isMinOn_thirdOptObjective_iff_sq lam₁ A cObs XPrior S X₁).mp hmin₁) hX₂
  have hsq₂ := ((isMinOn_thirdOptObjective_iff_sq lam₂ A cObs XPrior S X₂).mp hmin₂) hX₁
  change thirdOptObjective lam₁ A cObs XPrior X₁ ^ 2 ≤
    thirdOptObjective lam₁ A cObs XPrior X₂ ^ 2 at hsq₁
  change thirdOptObjective lam₂ A cObs XPrior X₂ ^ 2 ≤
    thirdOptObjective lam₂ A cObs XPrior X₁ ^ 2 at hsq₂
  rw [thirdOptObjective_sq, thirdOptObjective_sq] at hsq₁ hsq₂
  set f₁ := ‖WithLp.toLp 2 (countResidual A cObs X₁)‖
  set f₂ := ‖WithLp.toLp 2 (countResidual A cObs X₂)‖
  set g₁ := ‖WithLp.toLp 2 (demandResidual XPrior X₁)‖
  set g₂ := ‖WithLp.toLp 2 (demandResidual XPrior X₂)‖
  have hlam_sq : lam₁ ^ 2 < lam₂ ^ 2 := by nlinarith
  have hg_sq : g₂ ^ 2 ≤ g₁ ^ 2 := by nlinarith
  have hf_sq : f₁ ^ 2 ≤ f₂ ^ 2 := by
    have hlam₁_sq : 0 ≤ lam₁ ^ 2 := sq_nonneg lam₁
    nlinarith
  exact ⟨(sq_le_sq_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mpr hg_sq,
    (sq_le_sq_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mpr hf_sq⟩

/-- Tikhonov regularization trade-off specialized to `calibratedOdDemand` on `Set.Icc l u`. -/
theorem tikhonov_tradeoff_calibratedOdDemand [DecidableEq W] {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂) {l u : W → ℝ} (hlu : l ≤ u)
    (A : Matrix Q W ℝ) (cObs : Q → ℝ) (XPrior : W → ℝ) :
    ‖WithLp.toLp 2 (demandResidual XPrior (calibratedOdDemand lam₂ l u A cObs XPrior))‖ ≤
        ‖WithLp.toLp 2 (demandResidual XPrior (calibratedOdDemand lam₁ l u A cObs XPrior))‖ ∧
      ‖WithLp.toLp 2 (countResidual A cObs (calibratedOdDemand lam₁ l u A cObs XPrior))‖ ≤
        ‖WithLp.toLp 2 (countResidual A cObs (calibratedOdDemand lam₂ l u A cObs XPrior))‖ :=
  tikhonov_tradeoff_thirdOptObjective hlam₁ hlam
    (calibratedOdDemand_mem_Icc lam₁ hlu A cObs XPrior)
    (calibratedOdDemand_mem_Icc lam₂ hlu A cObs XPrior)
    (calibratedOdDemand_spec lam₁ hlu A cObs XPrior)
    (calibratedOdDemand_spec lam₂ hlu A cObs XPrior)

end CalibrationMinimization

/-! ### Route Assignment -/

section RouteAssignment

/-- Expected real-valued number of trips assigned to a route: $E_i = x^*_m \cdot P_i$. -/
def expectedRouteTrips (xStar : ℝ) (routeProb : ℝ) : ℝ :=
  xStar * routeProb

lemma expectedRouteTrips_def (xStar : ℝ) (routeProb : ℝ) :
    expectedRouteTrips xStar routeProb = xStar * routeProb :=
  rfl

@[simp, grind =]
lemma expectedRouteTrips_zero_left (routeProb : ℝ) :
    expectedRouteTrips 0 routeProb = 0 :=
  zero_mul routeProb

@[simp, grind =]
lemma expectedRouteTrips_zero_right (xStar : ℝ) :
    expectedRouteTrips xStar 0 = 0 :=
  mul_zero xStar

lemma expectedRouteTrips_nonneg {xStar routeProb : ℝ} (hx : 0 ≤ xStar) (hp : 0 ≤ routeProb) :
    0 ≤ expectedRouteTrips xStar routeProb :=
  mul_nonneg hx hp

/-- OD demand conservation across routes: when route choice probabilities sum to `1`, the sum of
expected route trips equals the OD demand `xStar`. -/
theorem sum_expectedRouteTrips_eq {ι : Type*} (R : Finset ι) (xStar : ℝ) (P : ι → ℝ)
    (hP : ∑ i ∈ R, P i = 1) :
    ∑ i ∈ R, expectedRouteTrips xStar (P i) = xStar := by
  simp only [expectedRouteTrips, ← Finset.mul_sum, hP, mul_one]

/-- Expected sensor-count consistency: when each assignment matrix entry satisfies
$A_{km} = \sum_{i \in R_m} P_{ik} P_i$, summing expected route trips weighted by sensor crossing
probabilities reproduces $(\mathbf{A}\mathbf{X})_k$. -/
theorem sum_expectedRouteTrips_mul_sensorProb_eq {Q W ι : Type*} [Fintype W] (R : W → Finset ι)
    (P_sensor : W → ι → Q → ℝ) (P_route : W → ι → ℝ) (A : Matrix Q W ℝ) (X : W → ℝ) (k : Q)
    (hA : ∀ m : W, A k m = ∑ i ∈ R m, P_sensor m i k * P_route m i) :
    ∑ m : W, ∑ i ∈ R m, expectedRouteTrips (X m) (P_route m i) * P_sensor m i k =
      (A *ᵥ X) k := by
  simp only [Matrix.mulVec, dotProduct, hA, expectedRouteTrips]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end RouteAssignment

/-! ### Unbiased Discrete 1-Second Bernoulli Time-Sampling -/

section BernoulliSampling

/-- Non-negative per-second Bernoulli trip-generation probability
$p = E / \Delta \in \mathbb{R}_{\ge 0}$ for expected route demand $E \ge 0$ over a discrete frame
of $\Delta$ seconds. -/
def bernoulliSamplingProb (Δ : ℕ) (E : ℝ) (hE₀ : 0 ≤ E) : ℝ≥0 :=
  ⟨E / (Δ : ℝ), div_nonneg hE₀ (Nat.cast_nonneg Δ)⟩

@[simp, grind =]
lemma coe_bernoulliSamplingProb (Δ : ℕ) (E : ℝ) (hE₀ : 0 ≤ E) :
    ((bernoulliSamplingProb Δ E hE₀ : ℝ≥0) : ℝ) = E / (Δ : ℝ) :=
  rfl

lemma bernoulliSamplingProb_le_one {Δ : ℕ} {E : ℝ} (hΔ : 0 < Δ) (hE₀ : 0 ≤ E)
    (hEΔ : E ≤ (Δ : ℝ)) :
    bernoulliSamplingProb Δ E hE₀ ≤ 1 := by
  change E / (Δ : ℝ) ≤ 1
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  exact (div_le_one hΔ_pos).mpr hEΔ

/-- Probability mass function on `Bool` generating a trip (`true`) with probability `p` and no
trip (`false`) with probability `1 - p` in a single one-second slot. -/
def bernoulliSecondPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp [hp])

@[simp, grind =]
lemma bernoulliSecondPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    bernoulliSecondPMF p hp b = cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞) :=
  rfl

@[grind =]
lemma bernoulliSecondPMF_toReal_true (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliSecondPMF p hp true).toReal = (p : ℝ) := by
  simp [bernoulliSecondPMF]

@[grind =]
lemma bernoulliSecondPMF_toReal_false (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliSecondPMF p hp false).toReal = 1 - (p : ℝ) := by
  rw [bernoulliSecondPMF_apply, Bool.cond_false, ENNReal.coe_toReal, NNReal.coe_sub hp,
    NNReal.coe_one]

private lemma sum_bernoulliSecondPMF_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ b : Bool, (bernoulliSecondPMF p hp b).toReal = 1 := by
  rw [Fintype.sum_bool, bernoulliSecondPMF_toReal_true, bernoulliSecondPMF_toReal_false]
  ring

/-- Product probability mass function over `Fin Δ → Bool` modeling independent 1-second Bernoulli
trip generation across all `Δ` seconds of a time frame. -/
def bernoulliFramePMF (Δ : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin Δ → Bool) :=
  PMF.ofFintype (fun ω ↦ ∏ s : Fin Δ, bernoulliSecondPMF p hp (ω s)) (by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    rw [Fintype.sum_bool]
    simp [bernoulliSecondPMF, hp])

@[simp, grind =]
lemma bernoulliFramePMF_apply (Δ : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (ω : Fin Δ → Bool) :
    bernoulliFramePMF Δ p hp ω = ∏ s : Fin Δ, bernoulliSecondPMF p hp (ω s) :=
  rfl

@[grind =]
lemma bernoulliFramePMF_toReal (Δ : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (ω : Fin Δ → Bool) :
    (bernoulliFramePMF Δ p hp ω).toReal =
      ∏ s : Fin Δ, (bernoulliSecondPMF p hp (ω s)).toReal := by
  rw [bernoulliFramePMF_apply, ENNReal.toReal_prod]

/-- Single-second expected trip count under `bernoulliSecondPMF p hp` equals `p`. -/
theorem expected_second_trips_of_prob (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ b : Bool, (bernoulliSecondPMF p hp b).toReal * (if b then (1 : ℝ) else 0) = (p : ℝ) := by
  rw [Fintype.sum_bool, bernoulliSecondPMF_toReal_true, bernoulliSecondPMF_toReal_false]
  simp

/-- Single-second expected trip count for expected route demand `E` over frame length `Δ` equals
`E / Δ`. -/
theorem expected_second_trips_eq {Δ : ℕ} {E : ℝ} (hΔ : 0 < Δ) (hE₀ : 0 ≤ E) (hEΔ : E ≤ (Δ : ℝ)) :
    ∑ b : Bool,
      (bernoulliSecondPMF (bernoulliSamplingProb Δ E hE₀)
        (bernoulliSamplingProb_le_one hΔ hE₀ hEΔ) b).toReal *
        (if b then (1 : ℝ) else 0) = E / (Δ : ℝ) := by
  rw [expected_second_trips_of_prob, coe_bernoulliSamplingProb]

/-- Single-second expected trip count expressed via the canonical `bernoulliMeasure` integral on
`Bool` equals `E / Δ`. -/
theorem expected_bernoulliMeasure_trips_eq {Δ : ℕ} {E : ℝ} (hΔ : 0 < Δ) (hE₀ : 0 ≤ E)
    (hEΔ : E ≤ (Δ : ℝ)) :
    (∫ b : Bool, (if b then (1 : ℝ) else 0) ∂Ber(true, false,
      ⟨E / (Δ : ℝ), ⟨div_nonneg hE₀ (Nat.cast_nonneg Δ),
        (div_le_one (Nat.cast_pos.mpr hΔ)).mpr hEΔ⟩⟩)) = E / (Δ : ℝ) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp

/-- Marginal expectation of a single coordinate `ω s` weighted by `c` under the `Δ`-second
independent Bernoulli product distribution. -/
private lemma marginal_bernoulli_prod {Δ : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (s : Fin Δ) (c : ℝ) :
    ∑ ω : Fin Δ → Bool,
      (∏ s' : Fin Δ, (bernoulliSecondPMF p hp (ω s')).toReal) *
        (if ω s then c else 0) = (p : ℝ) * c := by
  let F : Fin Δ → Bool → ℝ := fun s' b ↦
    if s' = s then (bernoulliSecondPMF p hp b).toReal * (if b then c else 0)
    else (bernoulliSecondPMF p hp b).toReal
  have hterm : ∀ ω : Fin Δ → Bool,
      (∏ s' : Fin Δ, (bernoulliSecondPMF p hp (ω s')).toReal) * (if ω s then c else 0) =
        ∏ s' : Fin Δ, F s' (ω s') := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun s' ↦ (bernoulliSecondPMF p hp (ω s')).toReal)
        (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ (fun s' ↦ F s' (ω s')) (Finset.mem_univ s)]
    have herase :
        ∏ s' ∈ Finset.univ.erase s, F s' (ω s') =
          ∏ s' ∈ Finset.univ.erase s, (bernoulliSecondPMF p hp (ω s')).toReal := by
      refine Finset.prod_congr rfl fun s' hs' ↦ ?_
      have hne : s' ≠ s := Finset.ne_of_mem_erase hs'
      simp [F, hne]
    rw [herase]
    simp only [F, ↓reduceIte]
    ring
  simp_rw [hterm, ← Fintype.prod_sum]
  have hinner : ∀ s' : Fin Δ, ∑ b : Bool, F s' b = if s' = s then (p : ℝ) * c else 1 := by
    intro s'
    by_cases hs' : s' = s
    · subst hs'
      simp [F]
    · simp only [F, hs', ↓reduceIte]
      exact sum_bernoulliSecondPMF_toReal p hp
  simp_rw [hinner]
  simp [Finset.mem_univ]

/-- Total expected integer trip count over all `Δ` seconds under independent Bernoulli sampling
with probability `p` equals `Δ * p`. -/
theorem expected_frame_trips_of_prob (Δ : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ ω : Fin Δ → Bool,
      (∏ s : Fin Δ, (bernoulliSecondPMF p hp (ω s)).toReal) *
        ((Finset.univ.filter fun s : Fin Δ ↦ ω s).card : ℝ) = (Δ : ℝ) * (p : ℝ) := by
  have hcard : ∀ ω : Fin Δ → Bool,
      ((Finset.univ.filter fun s : Fin Δ ↦ ω s).card : ℝ) =
        ∑ s : Fin Δ, if ω s then (1 : ℝ) else 0 := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases ω s <;> simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [marginal_bernoulli_prod p hp _ 1, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Unbiasedness of 1-second Bernoulli time-sampling: the expected integer number of generated
trips over a `Δ`-second frame equals `E` with zero integer-rounding bias. -/
theorem expected_frame_trips_eq {Δ : ℕ} {E : ℝ} (hΔ : 0 < Δ) (hE₀ : 0 ≤ E) (hEΔ : E ≤ (Δ : ℝ)) :
    ∑ ω : Fin Δ → Bool,
      (∏ s : Fin Δ,
        (bernoulliSecondPMF (bernoulliSamplingProb Δ E hE₀)
          (bernoulliSamplingProb_le_one hΔ hE₀ hEΔ) (ω s)).toReal) *
        ((Finset.univ.filter fun s : Fin Δ ↦ ω s).card : ℝ) = E := by
  have hΔ_ne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ.ne'
  rw [expected_frame_trips_of_prob, coe_bernoulliSamplingProb, mul_div_cancel₀ _ hΔ_ne]

/-- Unbiasedness of `bernoulliFramePMF`: expected integer trip count under the product `PMF`
equals `E`. -/
theorem expected_bernoulliFramePMF_trips_eq {Δ : ℕ} {E : ℝ} (hΔ : 0 < Δ) (hE₀ : 0 ≤ E)
    (hEΔ : E ≤ (Δ : ℝ)) :
    ∑ ω : Fin Δ → Bool,
      (bernoulliFramePMF Δ (bernoulliSamplingProb Δ E hE₀)
        (bernoulliSamplingProb_le_one hΔ hE₀ hEΔ) ω).toReal *
        ((Finset.univ.filter fun s : Fin Δ ↦ ω s).card : ℝ) = E := by
  simp_rw [bernoulliFramePMF_toReal]
  exact expected_frame_trips_eq hΔ hE₀ hEΔ

private lemma card_departures_before_frame_end {Δ t_ik : ℕ} (ht : t_ik ≤ Δ) :
    (Finset.univ.filter fun s : Fin Δ ↦ s.val + t_ik < Δ).card = Δ - t_ik := by
  have heq : (Finset.univ.filter fun s : Fin Δ ↦ s.val + t_ik < Δ) =
      Finset.univ.map (Fin.castLEEmb (Nat.sub_le Δ t_ik)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.castLE]
    constructor
    · intro hs
      exact ⟨⟨s.val, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < Δ - t_ik := i.isLt
      dsimp only
      omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Expected number of generated trips departing in `[0, Δ)` under probability `p` that cross
sensor `k` within `[0, Δ)` (`s.val + t_ik < Δ`), for integer travel time `t_ik ≤ Δ`. -/
theorem expected_within_frame_sensor_crossings_of_prob {Δ t_ik : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (ht : t_ik ≤ Δ) :
    ∑ ω : Fin Δ → Bool,
      (∏ s : Fin Δ, (bernoulliSecondPMF p hp (ω s)).toReal) *
        ((Finset.univ.filter fun s : Fin Δ ↦ ω s = true ∧ s.val + t_ik < Δ).card : ℝ) =
      (p : ℝ) * ((Δ : ℝ) - (t_ik : ℝ)) := by
  have hcard : ∀ ω : Fin Δ → Bool,
      ((Finset.univ.filter fun s : Fin Δ ↦ ω s = true ∧ s.val + t_ik < Δ).card : ℝ) =
        ∑ s : Fin Δ, if ω s then (if s.val + t_ik < Δ then (1 : ℝ) else 0) else 0 := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases ω s <;> split_ifs <;> simp_all
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum :
      (∑ s : Fin Δ, ∑ ω : Fin Δ → Bool,
          (∏ s' : Fin Δ, (bernoulliSecondPMF p hp (ω s')).toReal) *
            (if ω s then (if s.val + t_ik < Δ then (1 : ℝ) else 0) else 0)) =
        ∑ s : Fin Δ, (p : ℝ) * (if s.val + t_ik < Δ then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun s _ ↦
      marginal_bernoulli_prod p hp s (if s.val + t_ik < Δ then (1 : ℝ) else 0)
  rw [hsum, ← Finset.mul_sum]
  congr 1
  calc (∑ s : Fin Δ, if s.val + t_ik < Δ then (1 : ℝ) else 0)
      = (((Finset.univ.filter fun s : Fin Δ ↦ s.val + t_ik < Δ).card : ℕ) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> simp
    _ = ((Δ - t_ik : ℕ) : ℝ) := by rw [card_departures_before_frame_end ht]
    _ = (Δ : ℝ) - (t_ik : ℝ) := Nat.cast_sub ht

/-- For an integer origin-to-sensor travel time `t_ik ≤ Δ`, the expected number of generated trips
departing at `s : Fin Δ` that cross sensor `k` within frame `[0, Δ)` (`s.val + t_ik < Δ`) equals
`E * ((Δ - t_ik) / Δ)`. -/
theorem expected_within_frame_sensor_crossings_eq {Δ t_ik : ℕ} {E : ℝ} (hΔ : 0 < Δ)
    (hE₀ : 0 ≤ E) (hEΔ : E ≤ (Δ : ℝ)) (ht : t_ik ≤ Δ) :
    ∑ ω : Fin Δ → Bool,
      (∏ s : Fin Δ,
        (bernoulliSecondPMF (bernoulliSamplingProb Δ E hE₀)
          (bernoulliSamplingProb_le_one hΔ hE₀ hEΔ) (ω s)).toReal) *
        ((Finset.univ.filter fun s : Fin Δ ↦ ω s = true ∧ s.val + t_ik < Δ).card : ℝ) =
      E * (((Δ : ℝ) - (t_ik : ℝ)) / (Δ : ℝ)) := by
  rw [expected_within_frame_sensor_crossings_of_prob _ _ ht, coe_bernoulliSamplingProb]
  ring

/-- Product `bernoulliFramePMF` formulation of expected within-frame sensor crossings. -/
theorem expected_bernoulliFramePMF_within_frame_sensor_crossings_eq {Δ t_ik : ℕ} {E : ℝ}
    (hΔ : 0 < Δ) (hE₀ : 0 ≤ E) (hEΔ : E ≤ (Δ : ℝ)) (ht : t_ik ≤ Δ) :
    ∑ ω : Fin Δ → Bool,
      (bernoulliFramePMF Δ (bernoulliSamplingProb Δ E hE₀)
        (bernoulliSamplingProb_le_one hΔ hE₀ hEΔ) ω).toReal *
        ((Finset.univ.filter fun s : Fin Δ ↦ ω s = true ∧ s.val + t_ik < Δ).card : ℝ) =
      E * (((Δ : ℝ) - (t_ik : ℝ)) / (Δ : ℝ)) := by
  simp_rw [bernoulliFramePMF_toReal]
  exact expected_within_frame_sensor_crossings_eq hΔ hE₀ hEΔ ht

end BernoulliSampling

/-! ### Two-Frame Arrival Guarantee & Carryover Traffic Count Update -/

section CarryoverCountUpdate

/-- Membership of a continuous timestamp `time : ℝ` in the `t`-th discrete time frame
`[t * Δ, (t + 1) * Δ)`. -/
def inTimeFrame (Δ : ℝ) (t : ℕ) (time : ℝ) : Prop :=
  (t : ℝ) * Δ ≤ time ∧ time < ((t : ℝ) + 1) * Δ

lemma inTimeFrame_def (Δ : ℝ) (t : ℕ) (time : ℝ) :
    inTimeFrame Δ t time = ((t : ℝ) * Δ ≤ time ∧ time < ((t : ℝ) + 1) * Δ) :=
  rfl

@[simp, grind =]
lemma inTimeFrame_iff (Δ : ℝ) (t : ℕ) (time : ℝ) :
    inTimeFrame Δ t time ↔ (t : ℝ) * Δ ≤ time ∧ time < ((t : ℝ) + 1) * Δ :=
  Iff.rfl

/-- Two-frame arrival guarantee: any vehicle departing in `[t * Δ, (t + 1) * Δ)` on a route of
duration `0 ≤ θ ≤ Δ` arrives in `[t * Δ, (t + 2) * Δ)`. -/
theorem two_frame_arrival_bounds {t : ℕ} {Δ dep θ : ℝ}
    (hdep_lo : (t : ℝ) * Δ ≤ dep) (hdep_hi : dep < ((t : ℝ) + 1) * Δ)
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Δ) :
    (t : ℝ) * Δ ≤ dep + θ ∧ dep + θ < ((t : ℝ) + 2) * Δ := by
  constructor <;> linarith

/-- Every trip departing in frame `t` with duration `0 ≤ θ ≤ Δ` finishes either in frame `t` or
in frame `t + 1`. -/
theorem two_frame_arrival_dichotomy {t : ℕ} {Δ dep θ : ℝ}
    (hdep : inTimeFrame Δ t dep) (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Δ) :
    inTimeFrame Δ t (dep + θ) ∨ inTimeFrame Δ (t + 1) (dep + θ) := by
  have hbounds := two_frame_arrival_bounds hdep.1 hdep.2 hθ_lo hθ_hi
  rcases lt_or_ge (dep + θ) (((t : ℝ) + 1) * Δ) with hlt | hge
  · exact Or.inl ⟨hbounds.1, hlt⟩
  · right
    simp only [inTimeFrame, Nat.cast_add, Nat.cast_one]
    exact ⟨hge, by linarith [hbounds.2]⟩

/-- No trip departing in frame `t` with duration `0 ≤ θ ≤ Δ` can arrive in any later frame
`s ≥ t + 2` (when `0 < Δ`). -/
theorem not_inTimeFrame_of_ge_add_two {t s : ℕ} {Δ dep θ : ℝ} (hΔ : 0 < Δ)
    (hdep : inTimeFrame Δ t dep) (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Δ) (hs : t + 2 ≤ s) :
    ¬ inTimeFrame Δ s (dep + θ) := by
  intro hmem
  have hbounds := two_frame_arrival_bounds hdep.1 hdep.2 hθ_lo hθ_hi
  have hs_real : (t : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast hs
  have hmul : ((t : ℝ) + 2) * Δ ≤ (s : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right hs_real hΔ.le
  linarith [hmem.1, hbounds.2, hmul]

/-- Probability that a trip departing uniformly at random in frame `t` crosses a sensor at travel
time `θ_ik` during frame `t + 1` (after failing to reach the sensor before the end of frame `t`). -/
def carryoverCrossingProb (Δ θ_ik : ℝ) : ℝ :=
  if 0 ≤ θ_ik ∧ θ_ik ≤ Δ then θ_ik / Δ else 0

lemma carryoverCrossingProb_def (Δ θ_ik : ℝ) :
    carryoverCrossingProb Δ θ_ik = if 0 ≤ θ_ik ∧ θ_ik ≤ Δ then θ_ik / Δ else 0 :=
  rfl

@[simp, grind =]
lemma carryoverCrossingProb_of_bounds {Δ θ_ik : ℝ} (hθ₀ : 0 ≤ θ_ik) (hθΔ : θ_ik ≤ Δ) :
    carryoverCrossingProb Δ θ_ik = θ_ik / Δ := by
  simp [carryoverCrossingProb, hθ₀, hθΔ]

lemma carryoverCrossingProb_of_gt {Δ θ_ik : ℝ} (h : Δ < θ_ik) :
    carryoverCrossingProb Δ θ_ik = 0 := by
  unfold carryoverCrossingProb
  split_ifs with hmem
  · linarith [hmem.2]
  · rfl

lemma carryoverCrossingProb_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (θ_ik : ℝ) :
    0 ≤ carryoverCrossingProb Δ θ_ik := by
  unfold carryoverCrossingProb
  split_ifs with h
  · exact div_nonneg h.1 hΔ
  · exact le_rfl

lemma carryoverCrossingProb_le_one {Δ : ℝ} (hΔ : 0 < Δ) (θ_ik : ℝ) :
    carryoverCrossingProb Δ θ_ik ≤ 1 := by
  unfold carryoverCrossingProb
  split_ifs with h
  · exact (div_le_one hΔ).mpr h.2
  · exact zero_le_one

/-- Partition of unity across consecutive frames: when `0 < Δ` and `0 ≤ θ_ik ≤ Δ`, the within-frame
crossing fraction `(Δ - θ_ik) / Δ` plus `carryoverCrossingProb Δ θ_ik` equals `1`. -/
theorem within_frame_add_carryoverCrossingProb_eq_one {Δ θ_ik : ℝ} (hΔ : 0 < Δ)
    (hθ₀ : 0 ≤ θ_ik) (hθΔ : θ_ik ≤ Δ) :
    (Δ - θ_ik) / Δ + carryoverCrossingProb Δ θ_ik = 1 := by
  rw [carryoverCrossingProb_of_bounds hθ₀ hθΔ]
  field_simp [hΔ.ne']
  ring

/-- Partition of unity with the piecewise within-frame crossing probability (`(Δ - θ_ik) / Δ` if
`θ_ik < Δ`, else `0`), covering both `θ_ik < Δ` and the boundary case `θ_ik = Δ`. -/
theorem ite_within_frame_add_carryoverCrossingProb_eq_one {Δ θ_ik : ℝ} (hΔ : 0 < Δ)
    (hθ₀ : 0 ≤ θ_ik) (hθΔ : θ_ik ≤ Δ) :
    (if θ_ik < Δ then (Δ - θ_ik) / Δ else 0) + carryoverCrossingProb Δ θ_ik = 1 := by
  rw [carryoverCrossingProb_of_bounds hθ₀ hθΔ]
  split_ifs with hlt
  · field_simp [hΔ.ne']
    ring
  · have heq : θ_ik = Δ := le_antisymm hθΔ (not_lt.mp hlt)
    rw [heq, zero_add, div_self hΔ.ne']

/-- Expected number of carryover sensor hits in frame `t + 1` generated by incomplete trips from
frame `t` across a finite collection of routes `routes` containing sensor `k`. -/
def carryoverSensorHits {ι : Type*} (routes : Finset ι) (Δ : ℝ) (routeDemand : ι → ℝ)
    (sensorTravelTime : ι → ℝ) : ℝ :=
  ∑ i ∈ routes, routeDemand i * carryoverCrossingProb Δ (sensorTravelTime i)

lemma carryoverSensorHits_def {ι : Type*} (routes : Finset ι) (Δ : ℝ) (routeDemand : ι → ℝ)
    (sensorTravelTime : ι → ℝ) :
    carryoverSensorHits routes Δ routeDemand sensorTravelTime =
      ∑ i ∈ routes, routeDemand i * carryoverCrossingProb Δ (sensorTravelTime i) :=
  rfl

@[simp, grind =]
lemma carryoverSensorHits_empty {ι : Type*} (Δ : ℝ) (routeDemand : ι → ℝ)
    (sensorTravelTime : ι → ℝ) :
    carryoverSensorHits (∅ : Finset ι) Δ routeDemand sensorTravelTime = 0 := by
  simp [carryoverSensorHits]

lemma carryoverSensorHits_nonneg {ι : Type*} (routes : Finset ι) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {routeDemand : ι → ℝ} (hE : ∀ i ∈ routes, 0 ≤ routeDemand i) (sensorTravelTime : ι → ℝ) :
    0 ≤ carryoverSensorHits routes Δ routeDemand sensorTravelTime :=
  Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hE i hi) (carryoverCrossingProb_nonneg hΔ (sensorTravelTime i))

/-- Single-route two-frame conservation: expected sensor hits in frame `t` plus expected carryover
sensor hits in frame `t + 1` equal the full route demand `E_i`. -/
theorem route_within_add_carryover_hits_eq {Δ θ_ik : ℝ} (E_i : ℝ) (hΔ : 0 < Δ)
    (hθ₀ : 0 ≤ θ_ik) (hθΔ : θ_ik ≤ Δ) :
    E_i * (if θ_ik < Δ then (Δ - θ_ik) / Δ else 0) +
      E_i * carryoverCrossingProb Δ θ_ik = E_i := by
  rw [← mul_add, ite_within_frame_add_carryoverCrossingProb_eq_one hΔ hθ₀ hθΔ, mul_one]

/-- Aggregate two-frame sensor-hit conservation across all routes through sensor `k`: expected
within-frame sensor hits in frame `t` plus `carryoverSensorHits` in frame `t + 1` equal total
route demand `∑ i ∈ routes, routeDemand i`. -/
theorem within_add_carryover_sensor_hits_eq {ι : Type*} (routes : Finset ι) {Δ : ℝ} (hΔ : 0 < Δ)
    (routeDemand : ι → ℝ) (sensorTravelTime : ι → ℝ)
    (hθ : ∀ i ∈ routes, 0 ≤ sensorTravelTime i ∧ sensorTravelTime i ≤ Δ) :
    (∑ i ∈ routes,
        routeDemand i * (if sensorTravelTime i < Δ then (Δ - sensorTravelTime i) / Δ else 0)) +
      carryoverSensorHits routes Δ routeDemand sensorTravelTime =
      ∑ i ∈ routes, routeDemand i := by
  rw [carryoverSensorHits, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact route_within_add_carryover_hits_eq (routeDemand i) hΔ (hθ i hi).1 (hθ i hi).2

/-- Adjusted traffic count for frame `t + 1` obtained by removing expected sensor hits caused by
incomplete carryover trips from frame `t`. -/
def adjustedSensorCount (cObsNext carryoverHits : ℝ) : ℝ :=
  cObsNext - carryoverHits

lemma adjustedSensorCount_def (cObsNext carryoverHits : ℝ) :
    adjustedSensorCount cObsNext carryoverHits = cObsNext - carryoverHits :=
  rfl

@[simp, grind =]
lemma adjustedSensorCount_apply (cObsNext carryoverHits : ℝ) :
    adjustedSensorCount cObsNext carryoverHits = cObsNext - carryoverHits :=
  rfl

/-- Subtracting `carryoverSensorHits` from observed frame-`(t + 1)` sensor counts recovers the
exact sensor counts attributable to newly generated demand in frame `t + 1`. -/
theorem adjustedSensorCount_recovers_new_demand {ι : Type*} (routes : Finset ι) (Δ : ℝ)
    (routeDemand : ι → ℝ) (sensorTravelTime : ι → ℝ) {cObsNext cNewDemand : ℝ}
    (hcObs : cObsNext = cNewDemand + carryoverSensorHits routes Δ routeDemand sensorTravelTime) :
    adjustedSensorCount cObsNext (carryoverSensorHits routes Δ routeDemand sensorTravelTime) =
      cNewDemand := by
  rw [adjustedSensorCount, hcObs, add_sub_cancel_right]

/-- Vectorized frame-`(t + 1)` traffic count adjustment across all sensors `Q`. -/
def adjustedTrafficCounts {Q : Type*} (cObsNext carryoverHits : Q → ℝ) : Q → ℝ :=
  fun k ↦ adjustedSensorCount (cObsNext k) (carryoverHits k)

@[simp, grind =]
lemma adjustedTrafficCounts_apply {Q : Type*} (cObsNext carryoverHits : Q → ℝ) (k : Q) :
    adjustedTrafficCounts cObsNext carryoverHits k = cObsNext k - carryoverHits k :=
  rfl

/-- Vectorized recovery of demand-attributable sensor counts in frame `t + 1`. -/
theorem adjustedTrafficCounts_recovers_new_demand {Q ι : Type*} (routes : Q → Finset ι) (Δ : ℝ)
    (routeDemand : Q → ι → ℝ) (sensorTravelTime : Q → ι → ℝ) {cObsNext cNewDemand : Q → ℝ}
    (hcObs : ∀ k : Q, cObsNext k = cNewDemand k +
      carryoverSensorHits (routes k) Δ (routeDemand k) (sensorTravelTime k)) :
    adjustedTrafficCounts cObsNext
      (fun k ↦ carryoverSensorHits (routes k) Δ (routeDemand k) (sensorTravelTime k)) =
      cNewDemand := by
  funext k
  exact adjustedSensorCount_recovers_new_demand (routes k) Δ (routeDemand k)
    (sensorTravelTime k) (hcObs k)

end CarryoverCountUpdate

/-! ### Non-Vacuity Benchmarks on Concrete Multi-OD Networks and One-Hour Frames -/

section NonVacuityBenchmarks

/-- Concrete two-sensor, two-OD calibration benchmark on `[0, 500]^2` demonstrating joint
satisfiability of box existence/uniqueness, continuity, and the Tikhonov regularization trade-off
across $\lambda_1 = 0.01 < \lambda_2 = 100$. -/
theorem two_od_calibration_benchmark :
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![500, 500]
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![0.8, 0.2], ![0.1, 0.9]]
    let cObs : Fin 2 → ℝ := ![120, 180]
    let XPrior : Fin 2 → ℝ := ![100, 100]
    let XLow := calibratedOdDemand (0.01 : ℝ) l u A cObs XPrior
    let XHigh := calibratedOdDemand (100 : ℝ) l u A cObs XPrior
    0 ≤ XLow ∧ XLow ≤ u ∧ 0 ≤ XHigh ∧ XHigh ≤ u ∧
      Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) ↦
        calibratedOdDemand (1 : ℝ) l u p.1 cObs p.2) ∧
      ‖WithLp.toLp 2 (demandResidual XPrior XHigh)‖ ≤
        ‖WithLp.toLp 2 (demandResidual XPrior XLow)‖ ∧
      ‖WithLp.toLp 2 (countResidual A cObs XLow)‖ ≤
        ‖WithLp.toLp 2 (countResidual A cObs XHigh)‖ := by
  intro l u A cObs XPrior XLow XHigh
  have hl : (0 : Fin 2 → ℝ) ≤ l := by
    intro i
    fin_cases i <;> norm_num [l]
  have hlu : l ≤ u := by
    intro i
    fin_cases i <;> norm_num [l, u]
  have hbLow := calibratedOdDemand_bounds (0.01 : ℝ) hlu A cObs XPrior
  have hbHigh := calibratedOdDemand_bounds (100 : ℝ) hlu A cObs XPrior
  have htrade := tikhonov_tradeoff_calibratedOdDemand (lam₁ := (0.01 : ℝ)) (lam₂ := (100 : ℝ))
    (by norm_num) (by norm_num) hlu A cObs XPrior
  refine ⟨hl.trans hbLow.1, hbLow.2, hl.trans hbHigh.1, hbHigh.2, ?_, htrade.1, htrade.2⟩
  exact continuous_calibratedOdDemand (by norm_num) hlu

/-- Concrete 1-hour (`Δ = 3600` seconds) Bernoulli sampling and carryover benchmark with expected
route demand `E = 250` trips and sensor travel time `t_ik = 450` seconds, verifying unbiased
expectation `250` and two-frame conservation `218.75 + 31.25 = 250`. -/
theorem one_hour_bernoulli_and_carryover_benchmark :
    (∑ ω : Fin 3600 → Bool,
      (bernoulliFramePMF 3600 (bernoulliSamplingProb 3600 250 (by norm_num))
        (bernoulliSamplingProb_le_one (by decide) (by norm_num) (by norm_num)) ω).toReal *
        ((Finset.univ.filter fun s : Fin 3600 ↦ ω s).card : ℝ) = 250) ∧
    (250 : ℝ) * (if (450 : ℝ) < 3600 then ((3600 : ℝ) - 450) / 3600 else 0) +
      (250 : ℝ) * carryoverCrossingProb 3600 450 = 250 := by
  refine ⟨expected_bernoulliFramePMF_trips_eq (by decide) (by norm_num) (by norm_num), ?_⟩
  exact route_within_add_carryover_hits_eq 250 (by norm_num) (by norm_num) (by norm_num)

end NonVacuityBenchmarks

end

end Papers.arxiv_2210_17315
