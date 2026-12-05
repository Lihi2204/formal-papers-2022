module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mykhaylo Zayats, Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, "Super Resolution for
Turbulent Flows in 2D: Stabilized Physics Informed Neural Networks", arXiv:2204.07413 (v1),
https://arxiv.org/abs/2204.07413. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import Papers.arxiv_2204_07413.Preliminaries
public import Papers.arxiv_2204_07413.TimeSplitting

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Experimental Regimes, Average-Pooling Aliasing, Gain Dichotomy, and Evaluation Metrics

Mathematical formalization of the experimental flow configurations, 2D average-pooling downsampling
and sub-cell aliasing theory, Azouani–Olson–Titi observer-gain feasibility dichotomy across coarse
and fine cell partitions, relative $\ell_2$ prediction error and post-burn-in time-window
averaging, and smaller-dataset subsampling and gain-stride compensation laws from Sections IV.1 and
V of Mykhaylo Zayats, Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, *Super Resolution for
Turbulent Flows in 2D: Stabilized Physics Informed Neural Networks* (`arXiv:2204.07413v1`).

## Main declarations

* `Papers.arxiv_2204_07413.expViscosity`, `Papers.arxiv_2204_07413.expSolverDt`,
  `Papers.arxiv_2204_07413.expSnapshotDt`, `Papers.arxiv_2204_07413.expFineGridSize`,
  `Papers.arxiv_2204_07413.expCoarseGridSize`, `Papers.arxiv_2204_07413.expPoolFactor`,
  `Papers.arxiv_2204_07413.expTotalSolverSteps`, `Papers.arxiv_2204_07413.expTotalSnapshots`,
  `Papers.arxiv_2204_07413.expTrainSteps`, `Papers.arxiv_2204_07413.expPredSteps`: Section V
  experimental viscosity, solver/snapshot time steps, grid dimensions, and training/prediction
  horizon counts with exact horizon arithmetic identities.
* `Papers.arxiv_2204_07413.fourierModeForcing`, `Papers.arxiv_2204_07413.sixthFourierForcing`,
  `Papers.arxiv_2204_07413.isClassicalDivergenceFreeOn_fourierModeForcing`,
  `Papers.arxiv_2204_07413.laplacian_fourierModeForcing`,
  `Papers.arxiv_2204_07413.laplacian_sixthFourierForcing`,
  `Papers.arxiv_2204_07413.centralVecLaplacian_fourierModeForcing`,
  `Papers.arxiv_2204_07413.exists_mem_squareDomain2Pi_sixthFourierForcing_eq_one`: smooth
  $2\pi$-periodic solenoidal $m$-th Fourier-mode forcing and its $m = 6$ specialization, continuous
  and discrete 5-point vector-Laplacian eigenfunction identities, and unit-amplitude attainment on
  $(0, 2\pi)^2$.
* `Papers.arxiv_2204_07413.kolmogorovShearVel`, `Papers.arxiv_2204_07413.kolmogorovShearForcing`,
  `Papers.arxiv_2204_07413.isClassicalNavierStokes2DSystem_kolmogorovShearVel`,
  `Papers.arxiv_2204_07413.isClassicalNavierStokesOn_kolmogorovShearVel`,
  `Papers.arxiv_2204_07413.knownForcingStep`,
  `Papers.arxiv_2204_07413.knownForcingStep_eq_splitCorrectionStep`: stationary $m$-th Fourier
  Kolmogorov shear solutions of the 2D Navier–Stokes equations, exact invariance under Chorin
  time-splitting and finite-difference divergence/upwind operators, and the known-forcing Chorin
  correction step.
* `Papers.arxiv_2204_07413.avgPool2D`, `Papers.arxiv_2204_07413.upsampleBlock2D`,
  `Papers.arxiv_2204_07413.avgPool2D_upsampleBlock2D`,
  `Papers.arxiv_2204_07413.meanGridValue_avgPool2D_mul`,
  `Papers.arxiv_2204_07413.rootMeanSquareError_avgPool2D_le`,
  `Papers.arxiv_2204_07413.subcellOscillatoryMode`,
  `Papers.arxiv_2204_07413.one_le_max_rootMeanSquareError_subcellOscillatoryMode`: 2D $(k, k)$
  average pooling, piecewise-constant block prolongation, normalized discrete adjoint identity,
  discrete RMSE contraction, and $64 \times 64 \to 16 \times 16$ high-frequency aliasing lower
  bound for every purely spatial interpolation operator.
* `Papers.arxiv_2204_07413.aotMidpointGain`, `Papers.arxiv_2204_07413.exists_aot_gain_iff`,
  `Papers.arxiv_2204_07413.tendsto_zero_of_spatialAvg_luenberger_aotMidpointGain`,
  `Papers.arxiv_2204_07413.volume_real_uniformSquareCell_16_bounds`,
  `Papers.arxiv_2204_07413.volume_real_uniformSquareCell_52_bounds`,
  `Papers.arxiv_2204_07413.aot_gain_dichotomy_16_vs_52`: exact feasibility characterization for
  Luenberger observer gains, quantitative $(2\pi/16)^2 \in (0.154, 0.155)$ and
  $(2\pi/52)^2 \in (0.0146, 0.0155)$ cell-area bounds, and the $16 \times 16$ vs $52 \times 52$
  gain feasibility dichotomy at threshold $2\nu/\beta = 0.0155$.
* `Papers.arxiv_2204_07413.relativeL2Error`,
  `Papers.arxiv_2204_07413.relativeL2Error_toLp_eq_rmse_div`,
  `Papers.arxiv_2204_07413.windowAvgError`,
  `Papers.arxiv_2204_07413.windowAvgError_relativeL2Error_le_of_luenberger_noisy`: relative $\ell_2$
  prediction error, exact bridge to `NumericalAnalysis.rootMeanSquareError`, finite-window temporal
  averaging, and post-burn-in exponential transient decay bound under noisy Luenberger assimilation.
* `Papers.arxiv_2204_07413.tailSubsampleIndex`, `Papers.arxiv_2204_07413.strideSubsampleIndex`,
  `Papers.arxiv_2204_07413.sum_comp_le_sum_of_injective`,
  `Papers.arxiv_2204_07413.gain_stride_sum_eq`,
  `Papers.arxiv_2204_07413.smul_luenbergerInnovation_mul_gain`,
  `Papers.arxiv_2204_07413.experiments_intendedDomain_spec`: Scenario 1 suffix and Scenario 2
  temporal-stride subsampling maps, subsampled loss/innovation bounds, gain-stride compensation
  identities, and joint intended-domain non-vacuity on $(0, 2\pi)^2$.

## Source correspondence

* Section IV.1 (`network_design.tex:16`) and Section V (`experiments.tex:52`):
  `Papers.arxiv_2204_07413.aotMidpointGain`, `Papers.arxiv_2204_07413.exists_aot_gain_iff`,
  `Papers.arxiv_2204_07413.tendsto_zero_of_spatialAvg_luenberger_aotMidpointGain`,
  `Papers.arxiv_2204_07413.volume_real_uniformSquareCell_16_bounds`,
  `Papers.arxiv_2204_07413.volume_real_uniformSquareCell_52_bounds`,
  `Papers.arxiv_2204_07413.aot_gain_dichotomy_16_vs_52`.
* Section V (`experiments.tex:46–51`): `Papers.arxiv_2204_07413.expViscosity`,
  `Papers.arxiv_2204_07413.expSolverDt`, `Papers.arxiv_2204_07413.expSnapshotDt`,
  `Papers.arxiv_2204_07413.expFineGridSize`, `Papers.arxiv_2204_07413.expCoarseGridSize`,
  `Papers.arxiv_2204_07413.expPoolFactor`, `Papers.arxiv_2204_07413.expTotalSolverSteps`,
  `Papers.arxiv_2204_07413.expTotalSnapshots`, `Papers.arxiv_2204_07413.expTrainSteps`,
  `Papers.arxiv_2204_07413.expPredSteps`, `Papers.arxiv_2204_07413.fourierModeForcing`,
  `Papers.arxiv_2204_07413.sixthFourierForcing`, `Papers.arxiv_2204_07413.kolmogorovShearVel`,
  `Papers.arxiv_2204_07413.kolmogorovShearForcing`.
* Section V (`experiments.tex:48, 68–69`): `Papers.arxiv_2204_07413.avgPool2D`,
  `Papers.arxiv_2204_07413.upsampleBlock2D`,
  `Papers.arxiv_2204_07413.meanGridValue_avgPool2D_mul`,
  `Papers.arxiv_2204_07413.rootMeanSquareError_avgPool2D_le`,
  `Papers.arxiv_2204_07413.subcellOscillatoryMode`,
  `Papers.arxiv_2204_07413.one_le_max_rootMeanSquareError_subcellOscillatoryMode`.
* Section V.A (`experiments.tex:59–65`, Eq. (21), Table I):
  `Papers.arxiv_2204_07413.relativeL2Error`,
  `Papers.arxiv_2204_07413.relativeL2Error_toLp_eq_rmse_div`,
  `Papers.arxiv_2204_07413.windowAvgError`,
  `Papers.arxiv_2204_07413.windowAvgError_relativeL2Error_le_of_luenberger_noisy`.
* Section V.B (`experiments.tex:73–78`, Eq. (22)):
  `Papers.arxiv_2204_07413.knownForcingStep`,
  `Papers.arxiv_2204_07413.knownForcingStep_eq_splitCorrectionStep`,
  `Papers.arxiv_2204_07413.knownForcingStep_eq_unknown_iff`.
* Section V.C (`experiments.tex:93–121`, Tables II–III):
  `Papers.arxiv_2204_07413.tailSubsampleIndex`, `Papers.arxiv_2204_07413.strideSubsampleIndex`,
  `Papers.arxiv_2204_07413.sum_comp_le_sum_of_injective`,
  `Papers.arxiv_2204_07413.gain_stride_sum_eq`,
  `Papers.arxiv_2204_07413.smul_luenbergerInnovation_mul_gain`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_07413

open Function InnerProductSpace Laplacian MeasureTheory Set Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Experimental Regime Parameters, 6th Fourier Forcing, and Kolmogorov Shear Flow -/

/-- Experimental kinematic viscosity $\nu = 0.01 = 1 / 100$. -/
def expViscosity : ℝ := 1 / 100
theorem expViscosity_def : expViscosity = 1 / 100 := rfl
/-- Strict positivity $0 < \nu$ of `expViscosity`. -/
theorem expViscosity_pos : 0 < expViscosity := by rw [expViscosity_def]; norm_num

/-- Reference forward-solver time step $\delta t = 0.0005 = 1 / 2000$. -/
def expSolverDt : ℝ := 1 / 2000
theorem expSolverDt_def : expSolverDt = 1 / 2000 := rfl
/-- Strict positivity $0 < \delta t$ of `expSolverDt`. -/
theorem expSolverDt_pos : 0 < expSolverDt := by rw [expSolverDt_def]; norm_num

/-- Measurement snapshot interval $t_s = 5\,\delta t = 0.0025$. -/
def expSnapshotDt : ℝ := 5 * expSolverDt
theorem expSnapshotDt_def : expSnapshotDt = 5 * expSolverDt := rfl
/-- Rational value $t_s = 1 / 400$ of `expSnapshotDt`. -/
theorem expSnapshotDt_eq : expSnapshotDt = 1 / 400 := by
  rw [expSnapshotDt_def, expSolverDt_def]; norm_num
/-- Strict positivity $0 < t_s$ of `expSnapshotDt`. -/
theorem expSnapshotDt_pos : 0 < expSnapshotDt := by rw [expSnapshotDt_eq]; norm_num

/-- Fine spatial grid resolution ($64$ nodes per coordinate direction). -/
def expFineGridSize : ℕ := 64
theorem expFineGridSize_def : expFineGridSize = 64 := rfl

/-- Coarse observation grid resolution ($16$ cells per coordinate direction). -/
def expCoarseGridSize : ℕ := 16
theorem expCoarseGridSize_def : expCoarseGridSize = 16 := rfl

/-- Spatial average-pooling kernel width ($4 \times 4$). -/
def expPoolFactor : ℕ := 4
theorem expPoolFactor_def : expPoolFactor = 4 := rfl

/-- Total number of forward finite-element solver steps ($500\,000$). -/
def expTotalSolverSteps : ℕ := 500000
theorem expTotalSolverSteps_def : expTotalSolverSteps = 500000 := rfl

/-- Total number of saved velocity snapshots ($100\,000$). -/
def expTotalSnapshots : ℕ := 100000
theorem expTotalSnapshots_def : expTotalSnapshots = 100000 := rfl

/-- Number of low-resolution training snapshots $N_t = 98\,000$ on $[0, 245]$. -/
def expTrainSteps : ℕ := 98000
theorem expTrainSteps_def : expTrainSteps = 98000 := rfl

/-- Number of low-resolution prediction snapshots $N_v = 2\,000$ on $(245, 250]$. -/
def expPredSteps : ℕ := 2000
theorem expPredSteps_def : expPredSteps = 2000 := rfl

/-- Exact spatial factor identity $4 \times 16 = 64$. -/
theorem expPoolFactor_mul_expCoarseGridSize :
    expPoolFactor * expCoarseGridSize = expFineGridSize := rfl

/-- Total solver physical horizon $500\,000 \times 0.0005 = 250$. -/
theorem expTotalSolverSteps_mul_expSolverDt :
    (expTotalSolverSteps : ℝ) * expSolverDt = 250 := by
  rw [expTotalSolverSteps_def, expSolverDt_def]; norm_num

/-- Total saved-snapshot physical horizon $100\,000 \times t_s = 250$. -/
theorem expTotalSnapshots_mul_expSnapshotDt :
    (expTotalSnapshots : ℝ) * expSnapshotDt = 250 := by
  rw [expTotalSnapshots_def, expSnapshotDt_eq]; norm_num

/-- Training snapshot physical horizon $98\,000 \times t_s = 245$. -/
theorem expTrainSteps_mul_expSnapshotDt :
    (expTrainSteps : ℝ) * expSnapshotDt = 245 := by
  rw [expTrainSteps_def, expSnapshotDt_eq]; norm_num

/-- Prediction snapshot physical horizon $2\,000 \times t_s = 5$. -/
theorem expPredSteps_mul_expSnapshotDt :
    (expPredSteps : ℝ) * expSnapshotDt = 5 := by
  rw [expPredSteps_def, expSnapshotDt_eq]; norm_num

/-- Partition of total snapshots into $N_t + N_v = 98\,000 + 2\,000 = 100\,000$. -/
theorem expTrainSteps_add_expPredSteps :
    expTrainSteps + expPredSteps = expTotalSnapshots := rfl

/-- Smooth solenoidal $m$-th Fourier-mode planar body forcing
$f^{(m)}(x_1, x_2) = (\sin(m x_2), -\sin(m x_1))$ of componentwise unit amplitude on
$\mathbb{R}^2$. -/
def fourierModeForcing (m : ℕ) (x : Vec2) : Vec2 :=
  Real.sin ((m : ℝ) * x 1) • EuclideanSpace.single 0 1 -
    Real.sin ((m : ℝ) * x 0) • EuclideanSpace.single 1 1
theorem fourierModeForcing_def (m : ℕ) (x : Vec2) :
    fourierModeForcing m x =
      Real.sin ((m : ℝ) * x 1) • EuclideanSpace.single 0 1 -
        Real.sin ((m : ℝ) * x 0) • EuclideanSpace.single 1 1 := rfl
@[simp, grind =] theorem fourierModeForcing_apply_zero (m : ℕ) (x : Vec2) :
    fourierModeForcing m x 0 = Real.sin ((m : ℝ) * x 1) := by simp [fourierModeForcing_def]
@[simp, grind =] theorem fourierModeForcing_apply_one (m : ℕ) (x : Vec2) :
    fourierModeForcing m x 1 = -Real.sin ((m : ℝ) * x 0) := by simp [fourierModeForcing_def]
@[simp] theorem fourierModeForcing_zero (x : Vec2) : fourierModeForcing 0 x = 0 := by
  ext i; fin_cases i <;> simp

/-- Unit-amplitude 6th Fourier-mode solenoidal body forcing $f^{(6)}(x_1, x_2) =
(\sin(6 x_2), -\sin(6 x_1))$ used in the turbulent 2D Navier–Stokes experiments. -/
def sixthFourierForcing : Vec2 → Vec2 := fourierModeForcing 6
theorem sixthFourierForcing_def : sixthFourierForcing = fourierModeForcing 6 := rfl
@[simp, grind =] theorem sixthFourierForcing_apply (x : Vec2) :
    sixthFourierForcing x = fourierModeForcing 6 x := rfl

/-- Smoothness $f^{(m)} \in C^\infty(\mathbb{R}^2, \mathbb{R}^2)$ of `fourierModeForcing m`. -/
theorem contDiff_fourierModeForcing (m : ℕ) : ContDiff ℝ ∞ (fourierModeForcing m) := by
  have hx0 : ContDiff ℝ ∞ (fun x : Vec2 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : Vec2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((Real.contDiff_sin.comp (contDiff_const.mul hx1)).smul contDiff_const).sub
    ((Real.contDiff_sin.comp (contDiff_const.mul hx0)).smul contDiff_const)

/-- Smoothness $f^{(6)} \in C^\infty(\mathbb{R}^2, \mathbb{R}^2)$ of `sixthFourierForcing`. -/
theorem contDiff_sixthFourierForcing : ContDiff ℝ ∞ sixthFourierForcing :=
  contDiff_fourierModeForcing 6

/-- Exact $2\pi$-periodicity of `fourierModeForcing m` along both coordinate axes of
$\mathbb{R}^2$. -/
theorem fourierModeForcing_periodic (m : ℕ) (x : Vec2) (i : Fin 2) :
    fourierModeForcing m (x + (2 * Real.pi) • EuclideanSpace.single i 1) =
      fourierModeForcing m x := by
  ext j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    fourierModeForcing_apply_zero, fourierModeForcing_apply_one, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
    add_zero]
  · rw [show (m : ℝ) * (x 0 + 2 * Real.pi) = (m : ℝ) * x 0 + m * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  · rw [show (m : ℝ) * (x 1 + 2 * Real.pi) = (m : ℝ) * x 1 + m * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

private lemma hasFDerivAt_sin_coord (c k : ℝ) (i : Fin 2) (x : Vec2) :
    HasFDerivAt (fun y : Vec2 ↦ c * Real.sin (k * y i))
      ((c * (Real.cos (k * x i) * k)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hlin : HasDerivAt (fun r : ℝ ↦ k * r) k (x i) := by
    simpa using (hasDerivAt_id (x i)).const_mul k
  have hsin : HasDerivAt (fun r : ℝ ↦ c * Real.sin (k * r))
      (c * (Real.cos (k * x i) * k)) (x i) :=
    ((Real.hasDerivAt_sin (k * x i)).comp (x i) hlin).const_mul c
  exact HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ ↦ c * Real.sin (k * r)) x hsin
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_cos_coord (c k : ℝ) (i : Fin 2) (x : Vec2) :
    HasFDerivAt (fun y : Vec2 ↦ c * Real.cos (k * y i))
      ((c * (-Real.sin (k * x i) * k)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hlin : HasDerivAt (fun r : ℝ ↦ k * r) k (x i) := by
    simpa using (hasDerivAt_id (x i)).const_mul k
  have hcos : HasDerivAt (fun r : ℝ ↦ c * Real.cos (k * r))
      (c * (-Real.sin (k * x i) * k)) (x i) :=
    ((Real.hasDerivAt_cos (k * x i)).comp (x i) hlin).const_mul c
  exact HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ ↦ c * Real.cos (k * r)) x hcos
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma partialX1_sin_coord1 (c k : ℝ) (x : Vec2) :
    partialX1 (fun y : Vec2 ↦ c * Real.sin (k * y 1)) x = 0 := by
  rw [partialX1_apply, (hasFDerivAt_sin_coord c k 1 x).fderiv]; simp

private lemma partialX2_sin_coord1 (c k : ℝ) (x : Vec2) :
    partialX2 (fun y : Vec2 ↦ c * Real.sin (k * y 1)) x = c * k * Real.cos (k * x 1) := by
  rw [partialX2_apply, (hasFDerivAt_sin_coord c k 1 x).fderiv]
  simp only [smul_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]; ring

private lemma partialX1_sin_coord0 (c k : ℝ) (x : Vec2) :
    partialX1 (fun y : Vec2 ↦ c * Real.sin (k * y 0)) x = c * k * Real.cos (k * x 0) := by
  rw [partialX1_apply, (hasFDerivAt_sin_coord c k 0 x).fderiv]
  simp only [smul_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]; ring

private lemma partialX2_sin_coord0 (c k : ℝ) (x : Vec2) :
    partialX2 (fun y : Vec2 ↦ c * Real.sin (k * y 0)) x = 0 := by
  rw [partialX2_apply, (hasFDerivAt_sin_coord c k 0 x).fderiv]; simp

private lemma partialX1Sq_sin_coord1 (c k : ℝ) (x : Vec2) :
    partialX1Sq (fun y : Vec2 ↦ c * Real.sin (k * y 1)) x = 0 := by
  rw [partialX1Sq_def, show partialX1 (fun y : Vec2 ↦ c * Real.sin (k * y 1)) = fun _ ↦ 0 from
    funext (partialX1_sin_coord1 c k), partialX1_apply]; simp

private lemma partialX2Sq_sin_coord1 (c k : ℝ) (x : Vec2) :
    partialX2Sq (fun y : Vec2 ↦ c * Real.sin (k * y 1)) x =
      -(c * k ^ 2 * Real.sin (k * x 1)) := by
  have h1 : partialX2 (fun y : Vec2 ↦ c * Real.sin (k * y 1)) =
      fun y ↦ (c * k) * Real.cos (k * y 1) := funext (partialX2_sin_coord1 c k)
  rw [partialX2Sq_def, h1, partialX2_apply, (hasFDerivAt_cos_coord (c * k) k 1 x).fderiv]
  simp only [smul_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]; ring

private lemma partialX1Sq_sin_coord0 (c k : ℝ) (x : Vec2) :
    partialX1Sq (fun y : Vec2 ↦ c * Real.sin (k * y 0)) x =
      -(c * k ^ 2 * Real.sin (k * x 0)) := by
  have h1 : partialX1 (fun y : Vec2 ↦ c * Real.sin (k * y 0)) =
      fun y ↦ (c * k) * Real.cos (k * y 0) := funext (partialX1_sin_coord0 c k)
  rw [partialX1Sq_def, h1, partialX1_apply, (hasFDerivAt_cos_coord (c * k) k 0 x).fderiv]
  simp only [smul_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]; ring

private lemma partialX2Sq_sin_coord0 (c k : ℝ) (x : Vec2) :
    partialX2Sq (fun y : Vec2 ↦ c * Real.sin (k * y 0)) x = 0 := by
  rw [partialX2Sq_def, show partialX2 (fun y : Vec2 ↦ c * Real.sin (k * y 0)) = fun _ ↦ 0 from
    funext (partialX2_sin_coord0 c k), partialX2_apply]; simp

/-- Pointwise vanishing divergence $\mathrm{div}\,f^{(m)}(x) = 0$ on $\mathbb{R}^2$. -/
theorem pointwiseDiv_fourierModeForcing (m : ℕ) (x : Vec2) :
    TauCeti.PDE.pointwiseDiv (fourierModeForcing m) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fourierModeForcing m) x :=
    ((contDiff_fourierModeForcing m).of_le (by simp)).differentiable one_ne_zero x
  rw [pointwiseDiv_eq_partialX1_add_partialX2 hdiff,
    show (fun y : Vec2 ↦ fourierModeForcing m y 0) = fun y ↦ 1 * Real.sin ((m : ℝ) * y 1) from
      funext fun y ↦ by simp,
    show (fun y : Vec2 ↦ fourierModeForcing m y 1) = fun y ↦ (-1) * Real.sin ((m : ℝ) * y 0) from
      funext fun y ↦ by simp,
    partialX1_sin_coord1, partialX2_sin_coord0, add_zero]

/-- Classical divergence-freeness of `fourierModeForcing m` on every subset
$\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_fourierModeForcing (m : ℕ) (Ω : Set Vec2) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fourierModeForcing m) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  exact ⟨(((contDiff_fourierModeForcing m).of_le (by simp)).differentiable
    one_ne_zero).differentiableOn, fun x _ ↦ pointwiseDiv_fourierModeForcing m x⟩

/-- Classical divergence-freeness of `sixthFourierForcing` on every subset
$\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_sixthFourierForcing (Ω : Set Vec2) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω sixthFourierForcing :=
  isClassicalDivergenceFreeOn_fourierModeForcing 6 Ω

/-- Exact vector-Laplacian eigenfunction identity $\Delta f^{(m)}(x) = -m^2 f^{(m)}(x)$ on
$\mathbb{R}^2$. -/
theorem laplacian_fourierModeForcing (m : ℕ) (x : Vec2) :
    Δ (fourierModeForcing m) x = -((m : ℝ) ^ 2) • fourierModeForcing m x := by
  have hcd2 : ContDiffAt ℝ 2 (fourierModeForcing m) x :=
    ((contDiff_fourierModeForcing m).of_le (by simp)).contDiffAt
  ext i; fin_cases i
  · rw [Fin.zero_eta, laplacian_vec2_apply hcd2 0,
      show (fun y : Vec2 ↦ fourierModeForcing m y 0) = fun y ↦ 1 * Real.sin ((m : ℝ) * y 1) from
        funext fun y ↦ by simp,
      partialX1Sq_sin_coord1, partialX2Sq_sin_coord1]
    simp only [zero_add, one_mul, PiLp.smul_apply, fourierModeForcing_apply_zero, smul_eq_mul]
    ring
  · rw [Fin.mk_one, laplacian_vec2_apply hcd2 1,
      show (fun y : Vec2 ↦ fourierModeForcing m y 1) = fun y ↦ (-1) * Real.sin ((m : ℝ) * y 0) from
        funext fun y ↦ by simp,
      partialX1Sq_sin_coord0, partialX2Sq_sin_coord0]
    simp only [add_zero, PiLp.smul_apply, fourierModeForcing_apply_one, smul_eq_mul]
    ring

/-- Exact vector-Laplacian eigenfunction identity $\Delta f^{(6)}(x) = -36\,f^{(6)}(x)$ for the
6th Fourier-mode forcing on $\mathbb{R}^2$. -/
theorem laplacian_sixthFourierForcing (x : Vec2) :
    Δ sixthFourierForcing x = -(36 : ℝ) • sixthFourierForcing x := by
  rw [sixthFourierForcing_def, laplacian_fourierModeForcing]
  norm_num

private lemma sin_shift_second_diff (k r dx : ℝ) :
    Real.sin (k * (r + dx)) - 2 * Real.sin (k * r) + Real.sin (k * (r - dx)) =
      -4 * Real.sin (k * dx / 2) ^ 2 * Real.sin (k * r) := by
  let θ : ℝ := k * dx / 2
  have hp : k * (r + dx) = k * r + k * dx := by ring
  have hm : k * (r - dx) = k * r - k * dx := by ring
  have hdouble : k * dx = 2 * θ := by dsimp [θ]; ring
  rw [hp, hm, Real.sin_add, Real.sin_sub]
  have hcos : Real.cos (k * dx) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [hdouble, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  linear_combination 2 * Real.sin (k * r) * hcos

/-- Discrete 5-point vector-Laplacian eigenfunction identity: for every mesh spacing $\delta x$,
`centralVecLaplacian dx (fourierModeForcing m)` scales `fourierModeForcing m` by the exact
discrete symbol $-4 \sin^2(m\,\delta x / 2) / (\delta x)^2$. -/
theorem centralVecLaplacian_fourierModeForcing (dx : ℝ) (m : ℕ) (x : Vec2) :
    centralVecLaplacian dx (fourierModeForcing m) x =
      (-4 * Real.sin ((m : ℝ) * dx / 2) ^ 2 / dx ^ 2) • fourierModeForcing m x := by
  ext i; fin_cases i
  · rw [Fin.zero_eta, centralVecLaplacian_apply, centralLaplacian_apply, Fin.sum_univ_two,
      centralSecondDeriv_apply, centralSecondDeriv_apply]
    simp only [fourierModeForcing_apply_zero, NumericalAnalysis.gridShift_coord_ne dx
      (show (1 : Fin 2) ≠ 0 by decide), NumericalAnalysis.gridShift_coord_same, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, PiLp.smul_apply, smul_eq_mul]
    rw [show x 1 + -dx = x 1 - dx by ring,
      show Real.sin ((m : ℝ) * x 1) - 2 * Real.sin ((m : ℝ) * x 1) +
        Real.sin ((m : ℝ) * x 1) = 0 by ring,
      zero_div, zero_add, sin_shift_second_diff]
    ring
  · rw [Fin.mk_one, centralVecLaplacian_apply, centralLaplacian_apply, Fin.sum_univ_two,
      centralSecondDeriv_apply, centralSecondDeriv_apply]
    simp only [fourierModeForcing_apply_one, NumericalAnalysis.gridShift_coord_same,
      NumericalAnalysis.gridShift_coord_ne dx (show (0 : Fin 2) ≠ 1 by decide), Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, PiLp.smul_apply, smul_eq_mul]
    have hdiff : -Real.sin ((m : ℝ) * (x 0 + dx)) - 2 * -Real.sin ((m : ℝ) * x 0) +
        -Real.sin ((m : ℝ) * (x 0 + -dx)) =
        -(Real.sin ((m : ℝ) * (x 0 + dx)) - 2 * Real.sin ((m : ℝ) * x 0) +
          Real.sin ((m : ℝ) * (x 0 - dx))) := by
      rw [show x 0 + -dx = x 0 - dx by ring]; ring
    rw [hdiff, sin_shift_second_diff,
      show -Real.sin ((m : ℝ) * x 0) - 2 * -Real.sin ((m : ℝ) * x 0) +
        -Real.sin ((m : ℝ) * x 0) = 0 by ring,
      zero_div, add_zero]
    ring

/-- Componentwise unit-amplitude bound $|f^{(m)}_i(x)| \le 1$ on $\mathbb{R}^2$. -/
theorem abs_fourierModeForcing_apply_le_one (m : ℕ) (x : Vec2) (i : Fin 2) :
    |fourierModeForcing m x i| ≤ 1 := by
  fin_cases i
  · simpa using Real.abs_sin_le_one ((m : ℝ) * x 1)
  · simpa using Real.abs_sin_le_one ((m : ℝ) * x 0)

/-- Uniform Euclidean norm bound $\|f^{(m)}(x)\|_2 \le \sqrt{2}$ on $\mathbb{R}^2$. -/
theorem norm_fourierModeForcing_le_sqrt_two (m : ℕ) (x : Vec2) :
    ‖fourierModeForcing m x‖ ≤ Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  have h0 := abs_fourierModeForcing_apply_le_one m x 0
  have h1 := abs_fourierModeForcing_apply_le_one m x 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (fourierModeForcing m x 0), abs_nonneg (fourierModeForcing m x 1),
    sq_abs (fourierModeForcing m x 0), sq_abs (fourierModeForcing m x 1)]

/-- Exact unit-amplitude attainment of `sixthFourierForcing` inside $(0, 2\pi)^2$ (attained at
$x = (\pi, \pi / 12)$, where $f^{(6)}_1(x) = 1$ and $\|f^{(6)}(x)\|_2 = 1$). -/
theorem exists_mem_squareDomain2Pi_sixthFourierForcing_eq_one :
    ∃ x ∈ squareDomain2Pi, sixthFourierForcing x 0 = 1 ∧ ‖sixthFourierForcing x‖ = 1 := by
  let x₀ : Vec2 :=
    Real.pi • EuclideanSpace.single 0 1 + (Real.pi / 12) • EuclideanSpace.single 1 1
  have hx0 : x₀ 0 = Real.pi := by simp [x₀]
  have hx1 : x₀ 1 = Real.pi / 12 := by simp [x₀]
  have hf0 : sixthFourierForcing x₀ 0 = 1 := by
    rw [sixthFourierForcing_apply, fourierModeForcing_apply_zero, hx1,
      show ((6 : ℕ) : ℝ) * (Real.pi / 12) = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]
  have hf1 : sixthFourierForcing x₀ 1 = 0 := by
    rw [sixthFourierForcing_apply, fourierModeForcing_apply_one, hx0, Real.sin_nat_mul_pi, neg_zero]
  refine ⟨x₀, ?_, hf0, ?_⟩
  · rw [mem_squareDomain2Pi, hx0, hx1, mem_Ioo, mem_Ioo]
    exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hf0, hf1]; norm_num

/-- Unidirectional $m$-th Fourier Kolmogorov shear velocity
$u(t, x_1, x_2) = ((\nu m^2)^{-1} \sin(m x_2), 0)$ on $\mathbb{R} \times \mathbb{R}^2$. -/
def kolmogorovShearVel (ν : ℝ) (m : ℕ) (tx : ℝ × Vec2) : Vec2 :=
  ((ν * (m : ℝ) ^ 2)⁻¹ * Real.sin ((m : ℝ) * tx.2 1)) • EuclideanSpace.single 0 1
theorem kolmogorovShearVel_def (ν : ℝ) (m : ℕ) (tx : ℝ × Vec2) :
    kolmogorovShearVel ν m tx =
      ((ν * (m : ℝ) ^ 2)⁻¹ * Real.sin ((m : ℝ) * tx.2 1)) • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem kolmogorovShearVel_apply_zero (ν : ℝ) (m : ℕ) (tx : ℝ × Vec2) :
    kolmogorovShearVel ν m tx 0 = (ν * (m : ℝ) ^ 2)⁻¹ * Real.sin ((m : ℝ) * tx.2 1) := by
  simp [kolmogorovShearVel_def]
@[simp, grind =] theorem kolmogorovShearVel_apply_one (ν : ℝ) (m : ℕ) (tx : ℝ × Vec2) :
    kolmogorovShearVel ν m tx 1 = 0 := by simp [kolmogorovShearVel_def]

/-- Unidirectional unit-amplitude $m$-th Fourier Kolmogorov body forcing
$f(t, x_1, x_2) = (\sin(m x_2), 0)$ on $\mathbb{R} \times \mathbb{R}^2$. -/
def kolmogorovShearForcing (m : ℕ) (tx : ℝ × Vec2) : Vec2 :=
  Real.sin ((m : ℝ) * tx.2 1) • EuclideanSpace.single 0 1
theorem kolmogorovShearForcing_def (m : ℕ) (tx : ℝ × Vec2) :
    kolmogorovShearForcing m tx =
      Real.sin ((m : ℝ) * tx.2 1) • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem kolmogorovShearForcing_apply_zero (m : ℕ) (tx : ℝ × Vec2) :
    kolmogorovShearForcing m tx 0 = Real.sin ((m : ℝ) * tx.2 1) := by
  simp [kolmogorovShearForcing_def]
@[simp, grind =] theorem kolmogorovShearForcing_apply_one (m : ℕ) (tx : ℝ × Vec2) :
    kolmogorovShearForcing m tx 1 = 0 := by simp [kolmogorovShearForcing_def]

/-- Joint $C^\infty$ smoothness of `kolmogorovShearVel ν m` on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem contDiff_kolmogorovShearVel (ν : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (kolmogorovShearVel ν m) := by
  have hx1 : ContDiff ℝ ∞ (fun tx : ℝ × Vec2 ↦ tx.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx1))).smul contDiff_const

/-- For $0 < \nu$ and $0 < m$, `(kolmogorovShearVel ν m, 0)` solves the scalar 2D Navier–Stokes
system `IsClassicalNavierStokes2DSystem` on $\mathbb{R} \times (0, 2\pi)^2$ with unit-amplitude
$m$-th Fourier forcing `kolmogorovShearForcing m`. -/
theorem isClassicalNavierStokes2DSystem_kolmogorovShearVel {ν : ℝ} {m : ℕ}
    (hν : 0 < ν) (hm : 0 < m) :
    IsClassicalNavierStokes2DSystem ν (kolmogorovShearForcing m) univ squareDomain2Pi
      (kolmogorovShearVel ν m) (fun _ ↦ 0) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [isClassicalNavierStokes2DSystem_iff]
  intro t _
  let c : ℝ := (ν * (m : ℝ) ^ 2)⁻¹
  have hslice : ContDiff ℝ 2 (fun x : Vec2 ↦ kolmogorovShearVel ν m (t, x)) :=
    ((contDiff_kolmogorovShearVel ν m).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hu0 : (fun y : Vec2 ↦ kolmogorovShearVel ν m (t, y) 0) =
      fun y ↦ c * Real.sin ((m : ℝ) * y 1) := funext fun y ↦ by simp [c]
  have hu1 : (fun y : Vec2 ↦ kolmogorovShearVel ν m (t, y) 1) = fun _ ↦ 0 :=
    funext fun y ↦ by simp
  refine ⟨hslice.contDiffOn, differentiableOn_const 0, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [hu0, hu1, partialX1_sin_coord1, partialX2_apply]; simp
  · have hdt0 : HasDerivAt (fun s : ℝ ↦ kolmogorovShearVel ν m (s, x) 0) 0 t := by
      rw [show (fun s : ℝ ↦ kolmogorovShearVel ν m (s, x) 0) =
        fun _ ↦ c * Real.sin ((m : ℝ) * x 1) from funext fun s ↦ by simp [c]]
      exact hasDerivAt_const t _
    have hdt1 : HasDerivAt (fun s : ℝ ↦ kolmogorovShearVel ν m (s, x) 1) 0 t := by
      rw [show (fun s : ℝ ↦ kolmogorovShearVel ν m (s, x) 1) = fun _ ↦ 0 from
        funext fun s ↦ by simp]
      exact hasDerivAt_const t 0
    have hp0 : partialX1 (fun _ : Vec2 ↦ (0 : ℝ)) x = 0 := by rw [partialX1_apply]; simp
    refine ⟨hdt0.differentiableAt, hdt1.differentiableAt, ?_, ?_⟩
    · rw [hdt0.deriv, hu0, partialX1Sq_sin_coord1, partialX2Sq_sin_coord1, partialX1_sin_coord1,
        partialX2_sin_coord1, kolmogorovShearVel_apply_zero, kolmogorovShearVel_apply_one,
        kolmogorovShearForcing_apply_zero, hp0]
      simp only [zero_add, mul_zero, add_zero]
      dsimp [c]
      field_simp [hν.ne', hm_ne]
      ring
    · rw [hdt1.deriv, hu1, kolmogorovShearForcing_apply_one]
      simp [partialX1Sq_apply, partialX2Sq_apply]

/-- Vector-form 2D Navier–Stokes solution certificate for `(kolmogorovShearVel ν m, 0)` on
$\mathbb{R} \times (0, 2\pi)^2$ when $0 < \nu$ and $0 < m$. -/
theorem isClassicalNavierStokesOn_kolmogorovShearVel {ν : ℝ} {m : ℕ}
    (hν : 0 < ν) (hm : 0 < m) :
    TauCeti.PDE.IsClassicalNavierStokesOn ν (kolmogorovShearForcing m) univ squareDomain2Pi
      (kolmogorovShearVel ν m) (fun _ ↦ 0) :=
  (isClassicalNavierStokes2DSystem_iff_isClassicalNavierStokesOn isOpen_squareDomain2Pi).mp
    (isClassicalNavierStokes2DSystem_kolmogorovShearVel hν hm)

/-- Nontriviality of `kolmogorovShearVel ν m` inside $(0, 2\pi)^2$ for $0 < \nu$ and $0 < m$. -/
theorem exists_mem_squareDomain2Pi_kolmogorovShearVel_ne_zero {ν : ℝ} {m : ℕ}
    (hν : 0 < ν) (hm : 0 < m) :
    ∃ x ∈ squareDomain2Pi, kolmogorovShearVel ν m (0, x) ≠ 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let x₀ : Vec2 :=
    Real.pi • EuclideanSpace.single 0 1 + (Real.pi / (2 * m)) • EuclideanSpace.single 1 1
  have hx0 : x₀ 0 = Real.pi := by simp [x₀]
  have hx1 : x₀ 1 = Real.pi / (2 * m) := by simp [x₀]
  refine ⟨x₀, ?_, fun hzero ↦ ?_⟩
  · rw [mem_squareDomain2Pi, hx0, hx1, mem_Ioo, mem_Ioo]
    have hlt : Real.pi / (2 * (m : ℝ)) < 2 * Real.pi := by
      have h2m : (1 : ℝ) < 2 * (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      exact (div_lt_self Real.pi_pos h2m).trans (by linarith [Real.pi_pos])
    exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ⟨by positivity, hlt⟩⟩
  · have hc := congrArg (fun w : Vec2 ↦ w 0) hzero
    rw [kolmogorovShearVel_apply_zero, PiLp.zero_apply, hx1,
      show (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 by field_simp [hm_pos.ne'],
      Real.sin_pi_div_two, mul_one] at hc
    exact (inv_pos.mpr (by positivity)).ne' hc

/-- Exact mesh-free discrete divergence-freeness and vanishing discrete upwind self-convection for
the stationary Kolmogorov shear profile on any Cartesian mesh spacing $\delta x$. -/
theorem centralDiv_and_upwindConvection_kolmogorovShearVel (ν dx : ℝ) (m : ℕ) (x : Vec2) :
    centralDiv dx (fun y ↦ kolmogorovShearVel ν m (0, y)) x = 0 ∧
      upwindConvection dx (fun y ↦ kolmogorovShearVel ν m (0, y)) x = 0 := by
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [centralDiv_apply, Fin.sum_univ_two, centralPartialDeriv_apply, centralPartialDeriv_apply]
    simp only [kolmogorovShearVel_apply_zero, kolmogorovShearVel_apply_one,
      NumericalAnalysis.gridShift_coord_ne dx hne10]
    ring
  · ext i; fin_cases i <;>
      rw [upwindConvection_apply, Fin.sum_univ_two, paperUpwindTerm_apply, paperUpwindTerm_apply]
    · simp only [Fin.zero_eta, kolmogorovShearVel_apply_zero, kolmogorovShearVel_apply_one,
        NumericalAnalysis.gridShift_coord_ne dx hne10, PiLp.zero_apply]
      ring
    · simp only [Fin.mk_one, kolmogorovShearVel_apply_one, PiLp.zero_apply]; ring

/-- Stationary Kolmogorov shear flow is an exact fixed point of continuous Chorin time-splitting
(`splitCorrectionStep` composed with `tentativeVelocity`) for every time step $\delta t$. -/
theorem splitCorrectionStep_tentativeVelocity_kolmogorovShearVel {ν : ℝ} {m : ℕ}
    (hν : 0 < ν) (hm : 0 < m) (dt : ℝ) (x : Vec2) :
    let u : Vec2 → Vec2 := fun y ↦ kolmogorovShearVel ν m (0, y)
    let f : Vec2 → Vec2 := fun y ↦ kolmogorovShearForcing m (0, y)
    splitCorrectionStep dt (tentativeVelocity ν dt u 0) (fun _ ↦ 0) f x = u x := by
  intro u f
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hu_cd2 : ContDiffAt ℝ 2 u x :=
    (((contDiff_kolmogorovShearVel ν m).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt
  have hu_diff : DifferentiableAt ℝ u x := hu_cd2.differentiableAt (by simp)
  have hconv : TauCeti.PDE.directionalConvection u u x = 0 := by
    ext i; fin_cases i <;> rw [directionalConvection_apply_coord u hu_diff]
    · simp only [Fin.zero_eta, u, kolmogorovShearVel_apply_zero, kolmogorovShearVel_apply_one,
        partialX1_sin_coord1, mul_zero, zero_mul, add_zero, PiLp.zero_apply]
    · simp [u, partialX1_apply, partialX2_apply]
  have hlap : ν • Δ u x = -f x := by
    ext i; fin_cases i
    · rw [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, laplacian_vec2_apply hu_cd2 0,
        show (fun y : Vec2 ↦ u y 0) = fun y ↦ (ν * (m : ℝ) ^ 2)⁻¹ * Real.sin ((m : ℝ) * y 1) from
          funext fun y ↦ by simp [u],
        partialX1Sq_sin_coord1, partialX2Sq_sin_coord1]
      simp only [zero_add, PiLp.neg_apply, f, kolmogorovShearForcing_apply_zero]
      field_simp [hν.ne', hm_ne]
    · rw [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, laplacian_vec2_apply hu_cd2 1,
        show (fun y : Vec2 ↦ u y 1) = fun _ ↦ 0 from funext fun y ↦ by simp [u]]
      simp [f, partialX1Sq_apply, partialX2Sq_apply]
  rw [splitCorrectionStep_tentativeVelocity_apply, hlap, hconv]
  have hgrad0 : ∇ (fun _ : Vec2 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  rw [hgrad0]
  simp only [Pi.zero_apply, sub_zero, add_zero, neg_add_cancel, smul_zero]

/-- Known-forcing Chorin correction step $\vec z^{\,t+1} = \vec z^{\,*} + \delta t\,H(\vec z^{\,*})
+ \delta t\,\vec f$ with explicit body force $\vec f$. -/
def knownForcingStep (dt : ℝ) (zStar hKnown f : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  zStar x + dt • hKnown x + dt • f x
theorem knownForcingStep_def (dt : ℝ) (zStar hKnown f : Vec2 → Vec2) :
    knownForcingStep dt zStar hKnown f = fun x ↦ zStar x + dt • hKnown x + dt • f x := rfl
@[simp, grind =] theorem knownForcingStep_apply (dt : ℝ) (zStar hKnown f : Vec2 → Vec2) (x : Vec2) :
    knownForcingStep dt zStar hKnown f x = zStar x + dt • hKnown x + dt • f x := rfl

/-- When the learned correction $H_{\mathrm{known}}$ equals $-\nabla p^{t+1}$, `knownForcingStep`
coincides identically with `splitCorrectionStep`. -/
theorem knownForcingStep_eq_splitCorrectionStep
    (dt : ℝ) (zStar : Vec2 → Vec2) (pNext : Vec2 → ℝ) (f : Vec2 → Vec2) (x : Vec2) :
    knownForcingStep dt zStar (fun y ↦ -∇ pNext y) f x =
      splitCorrectionStep dt zStar pNext f x := by
  rw [knownForcingStep_apply, splitCorrectionStep_apply, smul_neg, sub_eq_add_neg]

/-- Implicit forcing-recovery equivalence: for $\delta t \ne 0$, an unknown-forcing correction
$\vec z^{\,*} + \delta t\,H_{\mathrm{unknown}}$ matches `knownForcingStep` at $x$ if and only if
$H_{\mathrm{unknown}}(x) - H_{\mathrm{known}}(x) = \vec f(x)$. -/
theorem knownForcingStep_eq_unknown_iff {dt : ℝ} (hdt : dt ≠ 0)
    (zStar hUnknown hKnown f : Vec2 → Vec2) (x : Vec2) :
    zStar x + dt • hUnknown x = knownForcingStep dt zStar hKnown f x ↔
      hUnknown x - hKnown x = f x := by
  rw [knownForcingStep_apply, add_assoc, ← smul_add, add_right_inj]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← sub_add_cancel (hUnknown x) (hKnown x), h, add_comm]⟩
  have heq : hUnknown x = hKnown x + f x := by
    calc hUnknown x = dt⁻¹ • (dt • hUnknown x) := by rw [inv_smul_smul₀ hdt]
      _ = dt⁻¹ • (dt • (hKnown x + f x)) := by rw [h]
      _ = hKnown x + f x := inv_smul_smul₀ hdt _
  rw [heq, add_sub_cancel_left]

/-! ### 2. 2D `(k, k)` Average Pooling, Discrete Adjoint, Contraction, and Aliasing -/

/-- Fine-grid block index bound $k \cdot i + r < k \cdot M$ for $i < M$ and $r < k$. -/
theorem poolFineIndex_lt {k M : ℕ} (i : Fin M) (r : Fin k) :
    k * i.val + r.val < k * M :=
  calc k * i.val + r.val
      < k * i.val + k := Nat.add_lt_add_left r.isLt (k * i.val)
    _ = k * (i.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left k (Nat.succ_le_of_lt i.isLt)

private def blockIndexEquiv (k M : ℕ) : Fin M × Fin k ≃ Fin (k * M) where
  toFun ir := ⟨k * ir.1.val + ir.2.val, poolFineIndex_lt ir.1 ir.2⟩
  invFun p :=
    have hk : 0 < k := by have hp := p.isLt; by_contra! h0; simp [Nat.le_zero.mp h0] at hp
    (⟨p.val / k, Nat.div_lt_of_lt_mul p.isLt⟩, ⟨p.val % k, Nat.mod_lt p.val hk⟩)
  left_inv ir := by
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ ir.2)
    ext <;> dsimp
    · rw [add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ir.2.isLt, zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ir.2.isLt]
  right_inv p := by ext; dsimp; exact Nat.div_add_mod p.val k

private lemma sum_fineGrid_eq_blocks {k M : ℕ} (F : Fin (k * M) → Fin (k * M) → ℝ) :
    (∑ pq : Fin (k * M) × Fin (k * M), F pq.1 pq.2) =
      ∑ i : Fin M, ∑ j : Fin M, ∑ r : Fin k, ∑ s : Fin k,
        F ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
          ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ := by
  rw [← ((blockIndexEquiv k M).prodCongr (blockIndexEquiv k M)).sum_comp
    (fun pq : Fin (k * M) × Fin (k * M) ↦ F pq.1 pq.2)]
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    blockIndexEquiv, Equiv.coe_fn_mk]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Two-dimensional $(k, k)$ spatial average-pooling downsampling operator mapping a fine
$(k M) \times (k M)$ grid field to its coarse $M \times M$ block averages. -/
def avgPool2D (k M : ℕ) (u : Fin (k * M) → Fin (k * M) → ℝ) (i j : Fin M) : ℝ :=
  ((k : ℝ) ^ 2)⁻¹ * ∑ r : Fin k, ∑ s : Fin k,
    u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩ ⟨k * j.val + s.val, poolFineIndex_lt j s⟩
theorem avgPool2D_def (k M : ℕ) (u : Fin (k * M) → Fin (k * M) → ℝ) (i j : Fin M) :
    avgPool2D k M u i j = ((k : ℝ) ^ 2)⁻¹ * ∑ r : Fin k, ∑ s : Fin k,
      u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩ ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ := rfl
@[simp, grind =] theorem avgPool2D_apply (k M : ℕ)
    (u : Fin (k * M) → Fin (k * M) → ℝ) (i j : Fin M) :
    avgPool2D k M u i j = ((k : ℝ) ^ 2)⁻¹ * ∑ r : Fin k, ∑ s : Fin k,
      u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩ ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ := rfl

/-- Piecewise-constant $(k, k)$ block prolongation mapping a coarse $M \times M$ grid field to a
fine $(k M) \times (k M)$ grid field. -/
def upsampleBlock2D (k M : ℕ) (hk : 0 < k) (w : Fin M → Fin M → ℝ) (p q : Fin (k * M)) : ℝ :=
  w ⟨p.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [p.isLt])⟩
    ⟨q.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [q.isLt])⟩
theorem upsampleBlock2D_def (k M : ℕ) (hk : 0 < k)
    (w : Fin M → Fin M → ℝ) (p q : Fin (k * M)) :
    upsampleBlock2D k M hk w p q =
      w ⟨p.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [p.isLt])⟩
        ⟨q.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [q.isLt])⟩ := rfl
@[simp, grind =] theorem upsampleBlock2D_apply (k M : ℕ) (hk : 0 < k)
    (w : Fin M → Fin M → ℝ) (p q : Fin (k * M)) :
    upsampleBlock2D k M hk w p q =
      w ⟨p.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [p.isLt])⟩
        ⟨q.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [q.isLt])⟩ := rfl

/-- Zero preservation of `avgPool2D`. -/
@[simp] theorem avgPool2D_zero (k M : ℕ) : avgPool2D k M 0 = 0 := by ext i j; simp [avgPool2D_apply]

/-- Additivity of `avgPool2D`. -/
theorem avgPool2D_add (k M : ℕ) (u v : Fin (k * M) → Fin (k * M) → ℝ) :
    avgPool2D k M (u + v) = avgPool2D k M u + avgPool2D k M v := by
  ext i j; simp only [avgPool2D_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Negation equivariance of `avgPool2D`. -/
@[simp] theorem avgPool2D_neg (k M : ℕ) (u : Fin (k * M) → Fin (k * M) → ℝ) :
    avgPool2D k M (-u) = -avgPool2D k M u := by
  ext i j; simp only [avgPool2D_apply, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]

/-- Subtractivity of `avgPool2D`. -/
theorem avgPool2D_sub (k M : ℕ) (u v : Fin (k * M) → Fin (k * M) → ℝ) :
    avgPool2D k M (u - v) = avgPool2D k M u - avgPool2D k M v := by
  ext i j; simp only [avgPool2D_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `avgPool2D`. -/
theorem avgPool2D_smul (k M : ℕ) (c : ℝ) (u : Fin (k * M) → Fin (k * M) → ℝ) :
    avgPool2D k M (c • u) = c • avgPool2D k M u := by
  ext i j; simp only [avgPool2D_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Pointwise nonnegativity preservation of `avgPool2D`. -/
theorem avgPool2D_nonneg {k M : ℕ} {u : Fin (k * M) → Fin (k * M) → ℝ}
    (hu : ∀ p q, 0 ≤ u p q) (i j : Fin M) : 0 ≤ avgPool2D k M u i j := by
  rw [avgPool2D_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hu _ _)

/-- Pointwise monotonicity of `avgPool2D`. -/
theorem avgPool2D_mono {k M : ℕ} {u v : Fin (k * M) → Fin (k * M) → ℝ}
    (huv : ∀ p q, u p q ≤ v p q) (i j : Fin M) :
    avgPool2D k M u i j ≤ avgPool2D k M v i j := by
  have h := avgPool2D_nonneg (k := k) (M := M) (u := v - u)
    (fun p q ↦ sub_nonneg.mpr (huv p q)) i j
  rw [avgPool2D_sub, Pi.sub_apply, Pi.sub_apply, sub_nonneg] at h
  exact h

/-- Constant reproduction of `avgPool2D` for positive kernel width $0 < k$. -/
theorem avgPool2D_const {k : ℕ} (hk : 0 < k) (M : ℕ) (c : ℝ) :
    avgPool2D k M (fun _ _ ↦ c) = fun _ _ ↦ c := by
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext i j
  rw [avgPool2D_apply, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp [hkr]

private lemma upsampleBlock2D_poolIndex {k M : ℕ} (hk : 0 < k) (w : Fin M → Fin M → ℝ)
    (i j : Fin M) (r s : Fin k) :
    upsampleBlock2D k M hk w ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
      ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ = w i j := by
  rw [upsampleBlock2D_apply]
  congr 1 <;> ext <;> dsimp
  · rw [add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt r.isLt, zero_add]
  · rw [add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt s.isLt, zero_add]

/-- Exact right-inverse / coarse-grid idempotence: average-pooling the $(k, k)$ block prolongation
of any coarse $M \times M$ field recovers the coarse field identically. -/
@[simp]
theorem avgPool2D_upsampleBlock2D (k M : ℕ) (hk : 0 < k) (w : Fin M → Fin M → ℝ) :
    avgPool2D k M (upsampleBlock2D k M hk w) = w := by
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext i j
  rw [avgPool2D_apply]
  simp_rw [upsampleBlock2D_poolIndex hk w i j]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  field_simp [hkr]

/-- **Exact Normalized Discrete Adjoint Identity.** With respect to normalized discrete grid inner
products (`NumericalAnalysis.meanGridValue`), `upsampleBlock2D` is the exact Hilbert adjoint of
`avgPool2D`. -/
theorem meanGridValue_avgPool2D_mul (k M : ℕ) (hk : 0 < k)
    (u : Fin (k * M) → Fin (k * M) → ℝ) (w : Fin M → Fin M → ℝ) :
    NumericalAnalysis.meanGridValue
        (Function.uncurry fun i j ↦ avgPool2D k M u i j * w i j) =
      NumericalAnalysis.meanGridValue
        (Function.uncurry fun p q ↦ u p q * upsampleBlock2D k M hk w p q) := by
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [NumericalAnalysis.meanGridValue_def, NumericalAnalysis.meanGridValue_def,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hrhs : (∑ pq : Fin (k * M) × Fin (k * M),
      Function.uncurry (fun p q ↦ u p q * upsampleBlock2D k M hk w p q) pq) =
      ∑ i : Fin M, ∑ j : Fin M, ∑ r : Fin k, ∑ s : Fin k,
        u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
          ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ * w i j := by
    rw [show (∑ pq : Fin (k * M) × Fin (k * M),
        Function.uncurry (fun p q ↦ u p q * upsampleBlock2D k M hk w p q) pq) =
        ∑ pq : Fin (k * M) × Fin (k * M), u pq.1 pq.2 * upsampleBlock2D k M hk w pq.1 pq.2 from rfl,
      sum_fineGrid_eq_blocks (fun p q ↦ u p q * upsampleBlock2D k M hk w p q)]
    simp_rw [upsampleBlock2D_poolIndex hk w]
  rw [hrhs, Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair]
  have hsum : (∑ i : Fin M, ∑ j : Fin M, avgPool2D k M u i j * w i j) =
      ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin M, ∑ j : Fin M, ∑ r : Fin k, ∑ s : Fin k,
        u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
          ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ * w i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [avgPool2D_apply, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_mul _ _ _
  rw [hsum]
  push_cast
  field_simp [hkr]

/-- **Discrete $L^2$ / RMSE Contraction Theorem.** Two-dimensional $(k, k)$ average pooling is a
contraction in `NumericalAnalysis.rootMeanSquareError` across all kernel and grid sizes. -/
theorem rootMeanSquareError_avgPool2D_le (k M : ℕ)
    (u v : Fin (k * M) → Fin (k * M) → ℝ) :
    NumericalAnalysis.rootMeanSquareError
        (Function.uncurry (avgPool2D k M u)) (Function.uncurry (avgPool2D k M v)) ≤
      NumericalAnalysis.rootMeanSquareError (Function.uncurry u) (Function.uncurry v) := by
  by_cases hk : 0 < k
  · have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [NumericalAnalysis.rootMeanSquareError_def, NumericalAnalysis.rootMeanSquareError_def,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    refine Real.sqrt_le_sqrt ?_
    rw [show (∑ pq : Fin (k * M) × Fin (k * M), (Function.uncurry u pq - Function.uncurry v pq) ^ 2)
        = ∑ pq : Fin (k * M) × Fin (k * M), (u pq.1 pq.2 - v pq.1 pq.2) ^ 2 from rfl,
      sum_fineGrid_eq_blocks (fun p q ↦ (u p q - v p q) ^ 2), Fintype.sum_prod_type]
    simp only [Function.uncurry_apply_pair]
    have hcell : ∀ i j : Fin M,
        (avgPool2D k M u i j - avgPool2D k M v i j) ^ 2 ≤
          ((k : ℝ) ^ 2)⁻¹ * ∑ r : Fin k, ∑ s : Fin k,
            (u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
              ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ -
             v ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
              ⟨k * j.val + s.val, poolFineIndex_lt j s⟩) ^ 2 := fun i j ↦ by
      have hsub : avgPool2D k M u i j - avgPool2D k M v i j = avgPool2D k M (u - v) i j := by
        rw [avgPool2D_sub]; rfl
      rw [hsub, avgPool2D_apply, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
        (fun rs ↦ u ⟨k * i.val + rs.1.val, poolFineIndex_lt i rs.1⟩
            ⟨k * j.val + rs.2.val, poolFineIndex_lt j rs.2⟩ -
          v ⟨k * i.val + rs.1.val, poolFineIndex_lt i rs.1⟩
            ⟨k * j.val + rs.2.val, poolFineIndex_lt j rs.2⟩)
        (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type] at hcs
      push_cast at hcs
      have hcs' : (∑ r : Fin k, ∑ s : Fin k,
          (u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
              ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ -
            v ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
              ⟨k * j.val + s.val, poolFineIndex_lt j s⟩)) ^ 2 ≤
          (k : ℝ) ^ 2 * ∑ r : Fin k, ∑ s : Fin k,
            (u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
                ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ -
              v ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
                ⟨k * j.val + s.val, poolFineIndex_lt j s⟩) ^ 2 := by linarith [hcs]
      calc (((k : ℝ) ^ 2)⁻¹) ^ 2 * _
          ≤ (((k : ℝ) ^ 2)⁻¹) ^ 2 * ((k : ℝ) ^ 2 * ∑ r : Fin k, ∑ s : Fin k, _) :=
            mul_le_mul_of_nonneg_left hcs' (by positivity)
        _ = ((k : ℝ) ^ 2)⁻¹ * ∑ r : Fin k, ∑ s : Fin k, _ := by field_simp [hkr.ne']
    have hsum_le : (∑ i : Fin M, ∑ j : Fin M, (avgPool2D k M u i j - avgPool2D k M v i j) ^ 2) ≤
        ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin M, ∑ j : Fin M, ∑ r : Fin k, ∑ s : Fin k,
          (u ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
              ⟨k * j.val + s.val, poolFineIndex_lt j s⟩ -
            v ⟨k * i.val + r.val, poolFineIndex_lt i r⟩
              ⟨k * j.val + s.val, poolFineIndex_lt j s⟩) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hcell i j
    refine (div_le_div_of_nonneg_right hsum_le (by positivity)).trans_eq ?_
    push_cast
    field_simp [hkr.ne']
  · obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk
    have hu0 : avgPool2D 0 M u = 0 := by ext i j; simp [avgPool2D_apply]
    have hv0 : avgPool2D 0 M v = 0 := by ext i j; simp [avgPool2D_apply]
    rw [hu0, hv0, NumericalAnalysis.rootMeanSquareError_self]
    exact NumericalAnalysis.rootMeanSquareError_nonneg _ _

/-- Explicit $64 \times 64$ alternating sub-cell checkerboard mode
$(-1)^{p + q}$ on `Fin (4 * 16) → Fin (4 * 16) → ℝ` lying in the kernel of $(4, 4)$ average
pooling while carrying unit fine-grid energy. -/
def subcellOscillatoryMode (p q : Fin (4 * 16)) : ℝ :=
  (-1 : ℝ) ^ (p.val + q.val)
theorem subcellOscillatoryMode_def (p q : Fin (4 * 16)) :
    subcellOscillatoryMode p q = (-1 : ℝ) ^ (p.val + q.val) := rfl
@[simp, grind =] theorem subcellOscillatoryMode_apply (p q : Fin (4 * 16)) :
    subcellOscillatoryMode p q = (-1 : ℝ) ^ (p.val + q.val) := rfl

/-- Exact aliasing annihilation: the $16 \times 16$ low-resolution $(4, 4)$ average-pooled
observation of `subcellOscillatoryMode` vanishes identically. -/
@[simp]
theorem avgPool2D_subcellOscillatoryMode :
    avgPool2D 4 16 subcellOscillatoryMode = 0 := by
  ext i j
  rw [avgPool2D_apply, Pi.zero_apply, Pi.zero_apply]
  have hcell : ∀ r : Fin 4,
      (∑ s : Fin 4, subcellOscillatoryMode
        ⟨4 * i.val + r.val, poolFineIndex_lt i r⟩
        ⟨4 * j.val + s.val, poolFineIndex_lt j s⟩) = 0 := fun r ↦ by
    rw [Fin.sum_univ_four]
    simp only [subcellOscillatoryMode_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, add_zero, pow_add, pow_mul]
    norm_num
  simp_rw [hcell]
  simp

/-- `subcellOscillatoryMode` has unit fine-scale RMSE (`rootMeanSquareError = 1`) on the
$64 \times 64$ grid. -/
theorem rootMeanSquareError_subcellOscillatoryMode_zero :
    NumericalAnalysis.rootMeanSquareError (Function.uncurry subcellOscillatoryMode) 0 = 1 := by
  rw [NumericalAnalysis.rootMeanSquareError_def]
  have hsq : ∀ pq : Fin (4 * 16) × Fin (4 * 16),
      (Function.uncurry subcellOscillatoryMode pq -
        (0 : Fin (4 * 16) × Fin (4 * 16) → ℝ) pq) ^ 2 = 1 := fun pq ↦ by
    rcases pq with ⟨p, q⟩
    rw [Function.uncurry_apply_pair, subcellOscillatoryMode_apply, Pi.zero_apply, sub_zero,
      ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  simp_rw [hsq]
  have hcard : (Fintype.card (Fin (4 * 16) × Fin (4 * 16)) : ℝ) ≠ 0 := by
    rw [Fintype.card_prod, Fintype.card_fin]; norm_num
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hcard, Real.sqrt_one]

/-- **Pure-Spatial Interpolation Aliasing Lower Bound ($64 \times 64 \to 16 \times 16$).** Because
`subcellOscillatoryMode` and `-subcellOscillatoryMode` produce identical zero $16 \times 16$
average-pooled observations, *every* purely spatial reconstruction map `I_interp` (linear or
nonlinear, including bicubic and spline interpolation) incurs fine-grid RMSE at least $1$ on at
least one of $\pm\text{`subcellOscillatoryMode`}$. -/
theorem one_le_max_rootMeanSquareError_subcellOscillatoryMode
    (I_interp : (Fin 16 → Fin 16 → ℝ) → (Fin (4 * 16) → Fin (4 * 16) → ℝ)) :
    1 ≤ max
      (NumericalAnalysis.rootMeanSquareError (Function.uncurry subcellOscillatoryMode)
        (Function.uncurry (I_interp (avgPool2D 4 16 subcellOscillatoryMode))))
      (NumericalAnalysis.rootMeanSquareError (Function.uncurry (-subcellOscillatoryMode))
        (Function.uncurry (I_interp (avgPool2D 4 16 (-subcellOscillatoryMode))))) := by
  let U : Fin (4 * 16) × Fin (4 * 16) → ℝ := Function.uncurry subcellOscillatoryMode
  let Z : Fin (4 * 16) × Fin (4 * 16) → ℝ := Function.uncurry (I_interp 0)
  have hneg : Function.uncurry (-subcellOscillatoryMode) = -U := by ext pq; rfl
  have hp1 : avgPool2D 4 16 subcellOscillatoryMode = 0 := avgPool2D_subcellOscillatoryMode
  have hp2 : avgPool2D 4 16 (-subcellOscillatoryMode) = 0 := by
    rw [avgPool2D_neg, hp1, neg_zero]
  rw [hp1, hp2, hneg]
  have hdist : NumericalAnalysis.rootMeanSquareError U (-U) = 2 := by
    have hsum : (∑ pq : Fin (4 * 16) × Fin (4 * 16), (U pq - (-U) pq) ^ 2) =
        ∑ pq : Fin (4 * 16) × Fin (4 * 16),
          (2 * U pq - 2 * (0 : Fin (4 * 16) × Fin (4 * 16) → ℝ) pq) ^ 2 :=
      Finset.sum_congr rfl fun pq _ ↦ by simp only [Pi.neg_apply, Pi.zero_apply]; ring
    have heq : NumericalAnalysis.rootMeanSquareError U (-U) =
        NumericalAnalysis.rootMeanSquareError
          (fun pq ↦ 2 * U pq) (fun pq ↦ 2 * (0 : Fin (4 * 16) × Fin (4 * 16) → ℝ) pq) := by
      rw [NumericalAnalysis.rootMeanSquareError_def, NumericalAnalysis.rootMeanSquareError_def,
        hsum]
    rw [heq, NumericalAnalysis.rootMeanSquareError_const_mul,
      rootMeanSquareError_subcellOscillatoryMode_zero]
    norm_num
  have htri : 2 ≤ NumericalAnalysis.rootMeanSquareError U Z +
      NumericalAnalysis.rootMeanSquareError (-U) Z := by
    calc (2 : ℝ) = NumericalAnalysis.rootMeanSquareError U (-U) := hdist.symm
      _ ≤ NumericalAnalysis.rootMeanSquareError U Z +
            NumericalAnalysis.rootMeanSquareError Z (-U) :=
          NumericalAnalysis.rootMeanSquareError_triangle U Z (-U)
      _ = NumericalAnalysis.rootMeanSquareError U Z +
            NumericalAnalysis.rootMeanSquareError (-U) Z := by
          rw [NumericalAnalysis.rootMeanSquareError_comm Z (-U)]
  linarith [le_max_left (NumericalAnalysis.rootMeanSquareError U Z)
      (NumericalAnalysis.rootMeanSquareError (-U) Z),
    le_max_right (NumericalAnalysis.rootMeanSquareError U Z)
      (NumericalAnalysis.rootMeanSquareError (-U) Z)]

/-- For any zero-preserving spatial interpolation operator ($I_{\mathrm{interp}}(0) = 0$, such as
linear, bilinear, or bicubic spline interpolation), reconstructing `subcellOscillatoryMode` from its
$16 \times 16$ average-pooled observation yields exact RMSE equal to $1$. -/
theorem rootMeanSquareError_subcellOscillatoryMode_of_map_zero
    {I_interp : (Fin 16 → Fin 16 → ℝ) → (Fin (4 * 16) → Fin (4 * 16) → ℝ)}
    (h0 : I_interp 0 = 0) :
    NumericalAnalysis.rootMeanSquareError (Function.uncurry subcellOscillatoryMode)
      (Function.uncurry (I_interp (avgPool2D 4 16 subcellOscillatoryMode))) = 1 := by
  have huncurry0 : Function.uncurry (0 : Fin (4 * 16) → Fin (4 * 16) → ℝ) = 0 := by ext pq; rfl
  rw [avgPool2D_subcellOscillatoryMode, h0, huncurry0,
    rootMeanSquareError_subcellOscillatoryMode_zero]

/-! ### 3. Observer Gain Feasibility Dichotomy and $16 \times 16$ vs $52 \times 52$ Cell Areas -/

/-- Canonical midpoint Luenberger observer gain
$\gamma_{\mathrm{mid}} = c_{\mathrm{area}}\,(\beta + 2\nu / c_h^2) / 2$ lying strictly inside the
admissible Azouani–Olson–Titi synchronization interval when $\beta c_h^2 < 2\nu$. -/
def aotMidpointGain (c_area c_h ν β : ℝ) : ℝ :=
  c_area * ((β + 2 * ν / c_h ^ 2) / 2)
theorem aotMidpointGain_def (c_area c_h ν β : ℝ) :
    aotMidpointGain c_area c_h ν β = c_area * ((β + 2 * ν / c_h ^ 2) / 2) := rfl
@[simp, grind =] theorem aotMidpointGain_apply (c_area c_h ν β : ℝ) :
    aotMidpointGain c_area c_h ν β = c_area * ((β + 2 * ν / c_h ^ 2) / 2) := rfl

/-- When $0 < c_{\mathrm{area}}$, $0 < c_h$, $0 < \beta$, and $\beta c_h^2 < 2\nu$,
`aotMidpointGain` is strictly positive and satisfies all gain inequalities of
`tendsto_zero_of_spatialAvg_luenberger_nudging`. -/
theorem aotMidpointGain_spec {c_area c_h ν β : ℝ}
    (hc_area : 0 < c_area) (hc_h : 0 < c_h) (hβ : 0 < β) (hfeas : β * c_h ^ 2 < 2 * ν) :
    0 < aotMidpointGain c_area c_h ν β ∧
      0 ≤ aotMidpointGain c_area c_h ν β ∧
      β < aotMidpointGain c_area c_h ν β / c_area ∧
      (aotMidpointGain c_area c_h ν β / c_area) * c_h ^ 2 ≤ 2 * ν := by
  have hch2 : 0 < c_h ^ 2 := sq_pos_of_pos hc_h
  have hlt : β < 2 * ν / c_h ^ 2 := (lt_div_iff₀ hch2).mpr hfeas
  have hmid_pos : 0 < (β + 2 * ν / c_h ^ 2) / 2 := by linarith
  have hγ_pos : 0 < aotMidpointGain c_area c_h ν β := mul_pos hc_area hmid_pos
  have hdiv : aotMidpointGain c_area c_h ν β / c_area = (β + 2 * ν / c_h ^ 2) / 2 := by
    rw [aotMidpointGain_apply, mul_div_cancel_left₀ _ hc_area.ne']
  refine ⟨hγ_pos, hγ_pos.le, by rw [hdiv]; linarith, ?_⟩
  rw [hdiv]
  have hprod : (β + 2 * ν / c_h ^ 2) / 2 * c_h ^ 2 = (β * c_h ^ 2 + 2 * ν) / 2 := by
    field_simp [hch2.ne']
  linarith

/-- **Azouani–Olson–Titi / Luenberger Gain Feasibility Dichotomy.** For $0 < c_{\mathrm{area}}$,
$0 < c_h$, and $0 < \beta$, there exists a nonnegative observer gain $\gamma$ satisfying
$\beta < \gamma / c_{\mathrm{area}}$ and $(\gamma / c_{\mathrm{area}})\,c_h^2 \le 2\nu$ if and only
if $\beta\,c_h^2 < 2\nu$. -/
theorem exists_aot_gain_iff {c_area c_h ν β : ℝ}
    (hc_area : 0 < c_area) (hc_h : 0 < c_h) (hβ : 0 < β) :
    (∃ γ : ℝ, 0 ≤ γ ∧ β < γ / c_area ∧ (γ / c_area) * c_h ^ 2 ≤ 2 * ν) ↔
      β * c_h ^ 2 < 2 * ν := by
  refine ⟨?_, fun hfeas ↦ ?_⟩
  · rintro ⟨_, _, hβγ, hγc⟩
    exact (mul_lt_mul_of_pos_right hβγ (sq_pos_of_pos hc_h)).trans_le hγc
  · obtain ⟨_, hγ0, hβγ, hγc⟩ := aotMidpointGain_spec hc_area hc_h hβ hfeas
    exact ⟨aotMidpointGain c_area c_h ν β, hγ0, hβγ, hγc⟩

/-- When the interpolant condition $\beta\,c_h^2 < 2\nu$ holds, driving the spatial-average
Luenberger observer at `aotMidpointGain` guarantees global $L^2(\Omega)$ synchronization
$\lim_{t \to +\infty} (u(t) - z(t)) = 0$. -/
theorem tendsto_zero_of_spatialAvg_luenberger_aotMidpointGain {Ω : Set Vec2} {N : ℕ}
    {D : Lp ℝ 2 (volume.restrict Ω) → ℝ} {c_area c_h ν β t₀ : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    {u z : ℝ → Lp ℝ 2 (volume.restrict Ω)} {E' : ℝ → ℝ}
    (hc_area : 0 < c_area) (hc_h : 0 < c_h) (hβ : 0 < β) (hfeas : β * c_h ^ 2 < 2 * ν)
    (hI : Dynamics.Semigroup.IsTypeOneInterpolant D c_h (cellAvgProj c_area b))
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun τ ↦ ‖u τ - z τ‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (u s - z s) ^ 2 ≤
      β / 2 * ‖u s - z s‖ ^ 2 -
        ⟪luenbergerInnovation (aotMidpointGain c_area c_h ν β)
          (spatialAvgObsCLM b) (spatialAvgObsCLM b (u s)) (z s), u s - z s⟫_ℝ) :
    Tendsto (fun t ↦ u t - z t) atTop (𝓝 0) := by
  obtain ⟨_, hγ0, hβγ, hγc⟩ := aotMidpointGain_spec hc_area hc_h hβ hfeas
  exact tendsto_zero_of_spatialAvg_luenberger_nudging hc_area hγ0 hβγ hγc hI hderiv hineq

/-- Quantitative cell-area bounds for the $16 \times 16$ uniform partition of $(0, 2\pi)^2$:
every cell has area $h^2 = (2\pi / 16)^2 \in (0.154, 0.155)$. -/
theorem volume_real_uniformSquareCell_16_bounds (idx : Fin 16 × Fin 16) :
    154 / 1000 < volume.real (uniformSquareCell 16 idx) ∧
      volume.real (uniformSquareCell 16 idx) < 155 / 1000 := by
  rw [volume_real_uniformSquareCell]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]

/-- Quantitative cell-area bounds for the $52 \times 52$ uniform partition of $(0, 2\pi)^2$:
every cell has area $h^2 = (2\pi / 52)^2 \in (0.0146, 0.0155)$. -/
theorem volume_real_uniformSquareCell_52_bounds (idx : Fin 52 × Fin 52) :
    146 / 10000 < volume.real (uniformSquareCell 52 idx) ∧
      volume.real (uniformSquareCell 52 idx) < 155 / 10000 := by
  rw [volume_real_uniformSquareCell]
  have hlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]

/-- **Quantitative $16 \times 16$ vs $52 \times 52$ Gain Feasibility Dichotomy.** At the critical
ratio $2\nu / \beta = 0.0155$ (for any $0 < \nu$ and $0 < \beta$, e.g. $\nu = 0.01$ and
$\beta = 40 / 31$) with mesh constant $c_h = 2\pi / M$, no nonnegative gain $\gamma$ satisfies the
Azouani–Olson–Titi inequalities on the $16 \times 16$ partition, whereas a nonempty open interval
of positive gains satisfies them on the $52 \times 52$ partition. -/
theorem aot_gain_dichotomy_16_vs_52 {ν β : ℝ}
    (hβ : 0 < β) (hratio : 2 * ν / β = 155 / 10000)
    (idx₁₆ : Fin 16 × Fin 16) (idx₅₂ : Fin 52 × Fin 52) :
    (¬ ∃ γ : ℝ, 0 ≤ γ ∧ β < γ / volume.real (uniformSquareCell 16 idx₁₆) ∧
        (γ / volume.real (uniformSquareCell 16 idx₁₆)) * (2 * Real.pi / 16) ^ 2 ≤ 2 * ν) ∧
    (∃ γ_lo γ_hi : ℝ, 0 < γ_lo ∧ γ_lo < γ_hi ∧
      ∀ γ ∈ Ioo γ_lo γ_hi,
        0 < γ ∧ 0 ≤ γ ∧ β < γ / volume.real (uniformSquareCell 52 idx₅₂) ∧
          (γ / volume.real (uniformSquareCell 52 idx₅₂)) * (2 * Real.pi / 52) ^ 2 ≤ 2 * ν) := by
  have h2ν : 2 * ν = (155 / 10000 : ℝ) * β := by rw [← hratio, div_mul_cancel₀ _ hβ.ne']
  have hc16 : 0 < volume.real (uniformSquareCell 16 idx₁₆) :=
    volume_real_uniformSquareCell_pos (by decide) idx₁₆
  have hc52 : 0 < volume.real (uniformSquareCell 52 idx₅₂) :=
    volume_real_uniformSquareCell_pos (by decide) idx₅₂
  have hch16 : 0 < 2 * Real.pi / (16 : ℝ) := by positivity
  have hch52 : 0 < 2 * Real.pi / (52 : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [exists_aot_gain_iff hc16 hch16 hβ]
    have hb16 := (volume_real_uniformSquareCell_16_bounds idx₁₆).1
    rw [volume_real_uniformSquareCell] at hb16
    nlinarith
  · have hb52 := (volume_real_uniformSquareCell_52_bounds idx₅₂).2
    rw [volume_real_uniformSquareCell] at hb52
    let c₅₂ := volume.real (uniformSquareCell 52 idx₅₂)
    have hch52_sq : 0 < (2 * Real.pi / (52 : ℝ)) ^ 2 := sq_pos_of_pos hch52
    have hfeas52 : β * (2 * Real.pi / (52 : ℝ)) ^ 2 < 2 * ν := by nlinarith
    have hlt52 : β < 2 * ν / (2 * Real.pi / (52 : ℝ)) ^ 2 := (lt_div_iff₀ hch52_sq).mpr hfeas52
    refine ⟨c₅₂ * β, c₅₂ * (2 * ν / (2 * Real.pi / (52 : ℝ)) ^ 2), mul_pos hc52 hβ,
      mul_lt_mul_of_pos_left hlt52 hc52, fun γ hγ ↦ ?_⟩
    have hγ_pos : 0 < γ := (mul_pos hc52 hβ).trans hγ.1
    have h1 : β < γ / c₅₂ := (lt_div_iff₀ hc52).mpr (by linarith [hγ.1])
    have h2 : γ / c₅₂ < 2 * ν / (2 * Real.pi / (52 : ℝ)) ^ 2 :=
      (div_lt_iff₀ hc52).mpr (by linarith [hγ.2])
    exact ⟨hγ_pos, hγ_pos.le, h1, ((lt_div_iff₀ hch52_sq).mp h2).le⟩

/-! ### 4. Relative $\ell_2$ Prediction Error and Post-Burn-In Time-Window Averaging -/

section RelativeL2Error

/-- Relative $\ell_2$ (norm-normalized) prediction error $\|u - z\| / \|u\|$ between reference
state $u$ and predicted state $z$ in a seminormed group. When $\|u\| = 0$, real division totalizes
to $0$; definiteness and unit-reference lemmas explicitly guard with $u \ne 0$. -/
def relativeL2Error {H : Type*} [SeminormedAddCommGroup H] (u z : H) : ℝ :=
  ‖u - z‖ / ‖u‖
theorem relativeL2Error_def {H : Type*} [SeminormedAddCommGroup H] (u z : H) :
    relativeL2Error u z = ‖u - z‖ / ‖u‖ := rfl
@[simp, grind =] theorem relativeL2Error_apply {H : Type*} [SeminormedAddCommGroup H] (u z : H) :
    relativeL2Error u z = ‖u - z‖ / ‖u‖ := rfl

/-- Nonnegativity $0 \le \|u - z\| / \|u\|$ of `relativeL2Error`. -/
theorem relativeL2Error_nonneg {H : Type*} [SeminormedAddCommGroup H] (u z : H) :
    0 ≤ relativeL2Error u z :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Zero self-error `relativeL2Error u u = 0`. -/
theorem relativeL2Error_self {H : Type*} [SeminormedAddCommGroup H] (u : H) :
    relativeL2Error u u = 0 := by simp [relativeL2Error_apply]

/-- Zero-reference totalization `relativeL2Error 0 z = 0`. -/
theorem relativeL2Error_zero_left {H : Type*} [SeminormedAddCommGroup H] (z : H) :
    relativeL2Error (0 : H) z = 0 := by simp [relativeL2Error_apply]

/-- Relative error of the zero prediction against any state with $\|u\| \ne 0$ equals $1$. -/
theorem relativeL2Error_zero_right {H : Type*} [SeminormedAddCommGroup H] {u : H}
    (hu : ‖u‖ ≠ 0) : relativeL2Error u 0 = 1 := by
  rw [relativeL2Error_apply, sub_zero, div_self hu]

/-- Definiteness of `relativeL2Error` on a normed group for nonzero reference $u \ne 0$:
`relativeL2Error u z = 0 ↔ z = u`. -/
theorem relativeL2Error_eq_zero_iff {H : Type*} [NormedAddCommGroup H] {u z : H}
    (hu : u ≠ 0) : relativeL2Error u z = 0 ↔ z = u := by
  rw [relativeL2Error_apply, div_eq_zero_iff, norm_eq_zero, norm_eq_zero]
  exact ⟨fun h ↦ (sub_eq_zero.mp (h.resolve_right hu)).symm, fun h ↦ Or.inl (by rw [h, sub_self])⟩

/-- Strict positivity characterization of `relativeL2Error` for $u \ne 0$. -/
theorem relativeL2Error_pos_iff {H : Type*} [NormedAddCommGroup H] {u z : H}
    (hu : u ≠ 0) : 0 < relativeL2Error u z ↔ z ≠ u := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ heq ↦ hne ((relativeL2Error_eq_zero_iff hu).mpr heq).symm,
    fun hne ↦ ⟨relativeL2Error_nonneg u z, fun h0 ↦
      hne ((relativeL2Error_eq_zero_iff hu).mp h0.symm)⟩⟩

/-- Scale invariance of `relativeL2Error` under nonzero real scalar multiplication ($c \ne 0$). -/
theorem relativeL2Error_smul {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {c : ℝ} (hc : c ≠ 0) (u z : H) :
    relativeL2Error (c • u) (c • z) = relativeL2Error u z := by
  rw [relativeL2Error_apply, relativeL2Error_apply, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Perturbation bound $|\mathrm{relativeL2Error}\,u\,z_1 - \mathrm{relativeL2Error}\,u\,z_2|
\le \|z_1 - z_2\| / \|u\|$. -/
theorem abs_relativeL2Error_sub_le {H : Type*} [SeminormedAddCommGroup H] (u z₁ z₂ : H) :
    |relativeL2Error u z₁ - relativeL2Error u z₂| ≤ ‖z₁ - z₂‖ / ‖u‖ := by
  rw [relativeL2Error_apply, relativeL2Error_apply, ← sub_div, abs_div,
    abs_of_nonneg (norm_nonneg u)]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg u)
  calc |‖u - z₁‖ - ‖u - z₂‖|
      ≤ ‖(u - z₁) - (u - z₂)‖ := abs_norm_sub_norm_le _ _
    _ = ‖z₂ - z₁‖ := by rw [sub_sub_sub_cancel_left]
    _ = ‖z₁ - z₂‖ := norm_sub_rev z₂ z₁

/-- Triangle-inequality decomposition of `relativeL2Error` via an intermediate approximation $w$. -/
theorem relativeL2Error_le_add_norm_div {H : Type*} [SeminormedAddCommGroup H] (u z w : H) :
    relativeL2Error u z ≤ relativeL2Error u w + ‖w - z‖ / ‖u‖ := by
  rw [relativeL2Error_apply, relativeL2Error_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg u)
  simpa only [sub_add_sub_cancel] using norm_add_le (u - w) (w - z)

/-- **Exact Bridge to `NumericalAnalysis.rootMeanSquareError`.** On any finite nonempty index type
$\iota$, the Euclidean `PiLp 2` relative $\ell_2$ error equals the ratio of discrete RMSEs
`rootMeanSquareError u z / rootMeanSquareError u 0`. -/
theorem relativeL2Error_toLp_eq_rmse_div {ι : Type*} [Fintype ι] [Nonempty ι] (u z : ι → ℝ) :
    relativeL2Error (WithLp.toLp 2 u) (WithLp.toLp 2 z) =
      NumericalAnalysis.rootMeanSquareError u z / NumericalAnalysis.rootMeanSquareError u 0 := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard).ne'
  rw [relativeL2Error_apply, NumericalAnalysis.rootMeanSquareError_def,
    NumericalAnalysis.rootMeanSquareError_def, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h1 : (∑ i : ι, ‖(WithLp.toLp 2 u - WithLp.toLp 2 z) i‖ ^ 2) =
      ∑ i : ι, (u i - z i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have h2 : (∑ i : ι, ‖(WithLp.toLp 2 u) i‖ ^ 2) = ∑ i : ι, (u i - (0 : ι → ℝ) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    div_div_div_cancel_right₀ hsqrt_ne]

end RelativeL2Error

section WindowAveraging

/-- Arithmetic average $(\sum_{t \in S} \mathrm{err}(t)) / |S|$ of a scalar error trajectory over a
finite evaluation window $S$. When $S = \emptyset$, real division by $|S| = 0$ totalizes to $0$;
constant and bound lemmas explicitly require `S.Nonempty`. -/
def windowAvgError {τ : Type*} (S : Finset τ) (err : τ → ℝ) : ℝ :=
  (∑ t ∈ S, err t) / (S.card : ℝ)
theorem windowAvgError_def {τ : Type*} (S : Finset τ) (err : τ → ℝ) :
    windowAvgError S err = (∑ t ∈ S, err t) / (S.card : ℝ) := rfl
@[simp, grind =] theorem windowAvgError_apply {τ : Type*} (S : Finset τ) (err : τ → ℝ) :
    windowAvgError S err = (∑ t ∈ S, err t) / (S.card : ℝ) := rfl
/-- Empty-window totalization `windowAvgError ∅ err = 0`. -/
theorem windowAvgError_empty {τ : Type*} (err : τ → ℝ) :
    windowAvgError (∅ : Finset τ) err = 0 := by simp [windowAvgError_apply]

/-- Nonnegativity of `windowAvgError` for nonnegative pointwise errors on $S$. -/
theorem windowAvgError_nonneg {τ : Type*} {S : Finset τ} {err : τ → ℝ}
    (h : ∀ t ∈ S, 0 ≤ err t) : 0 ≤ windowAvgError S err :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

/-- Monotonicity of `windowAvgError` with respect to pointwise comparison on $S$. -/
theorem windowAvgError_mono {τ : Type*} {S : Finset τ} {err₁ err₂ : τ → ℝ}
    (h : ∀ t ∈ S, err₁ t ≤ err₂ t) :
    windowAvgError S err₁ ≤ windowAvgError S err₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

/-- Constant reproduction on any nonempty finite evaluation window $S$. -/
theorem windowAvgError_const {τ : Type*} {S : Finset τ} (hS : S.Nonempty) (c : ℝ) :
    windowAvgError S (fun _ ↦ c) = c := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [windowAvgError_apply, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hcard]

/-- Uniform upper-bound preservation on a nonempty finite evaluation window $S$. -/
theorem windowAvgError_le_of_forall_le {τ : Type*} {S : Finset τ} (hS : S.Nonempty)
    {err : τ → ℝ} {B : ℝ} (h : ∀ t ∈ S, err t ≤ B) :
    windowAvgError S err ≤ B := by
  simpa only [windowAvgError_const hS B] using windowAvgError_mono h

/-- Uniform lower-bound preservation on a nonempty finite evaluation window $S$. -/
theorem le_windowAvgError_of_forall_le {τ : Type*} {S : Finset τ} (hS : S.Nonempty)
    {err : τ → ℝ} {A : ℝ} (h : ∀ t ∈ S, A ≤ err t) :
    A ≤ windowAvgError S err := by
  simpa only [windowAvgError_const hS A] using windowAvgError_mono h

/-- Zero characterization of `windowAvgError` for nonnegative errors on $S$. -/
theorem windowAvgError_eq_zero_iff_of_nonneg {τ : Type*} {S : Finset τ} {err : τ → ℝ}
    (hnn : ∀ t ∈ S, 0 ≤ err t) :
    windowAvgError S err = 0 ↔ ∀ t ∈ S, err t = 0 := by
  rw [windowAvgError_apply]
  refine ⟨fun h t ht ↦ ?_, fun h ↦ by rw [Finset.sum_eq_zero h, zero_div]⟩
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨t, ht⟩).ne'
  have hsum : ∑ s ∈ S, err s = 0 := (div_eq_zero_iff.mp h).resolve_right hcard
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum t ht

/-- **Post-Burn-In Time-Window Relative $\ell_2$ Error Bound under Noisy Luenberger Assimilation.**
When a spatial-average Luenberger observer satisfies the hypotheses of
`norm_sq_le_of_spatialAvg_luenberger_nudging_noisy` from prediction onset $t_1$, and `S` is a
nonempty finite set of post-burn-in evaluation times $t \ge t_1 + \Delta_{\mathrm{burn}}$
($\Delta_{\mathrm{burn}} \ge 0$, modeling $[246, 250]$ after excluding $[245, 246]$) on which
$0 < u_{\min} \le \|u(t)\|_{L^2(\Omega)}$, the window-averaged relative $\ell_2$ error is bounded by
an exponentially damped initial-phase transient in $\Delta_{\mathrm{burn}}$ plus the asymptotic
observation-noise floor. -/
theorem windowAvgError_relativeL2Error_le_of_luenberger_noisy {Ω : Set Vec2} {N : ℕ}
    {D : Lp ℝ 2 (volume.restrict Ω) → ℝ} {c_area c_h ν β γ ε t₁ Δ_burn u_min : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    {u z : ℝ → Lp ℝ 2 (volume.restrict Ω)} {η : ℝ → EuclideanSpace ℝ (Fin N)} {E' : ℝ → ℝ}
    {S : Finset ℝ}
    (hc : 0 < c_area) (hγ : 0 ≤ γ) (hβγ : β < γ / c_area)
    (hγc : (γ / c_area) * c_h ^ 2 ≤ 2 * ν)
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (hI : Dynamics.Semigroup.IsTypeOneInterpolant D c_h (cellAvgProj c_area b))
    (hderiv : ∀ s ≥ t₁, HasDerivAt (fun τ ↦ ‖u τ - z τ‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₁, 1 / 2 * E' s + ν * D (u s - z s) ^ 2 ≤
      β / 2 * ‖u s - z s‖ ^ 2 -
        ⟪luenbergerInnovation γ (spatialAvgObsCLM b)
          (linearObservation (spatialAvgObsCLM b) (u s) (η s)) (z s), u s - z s⟫_ℝ)
    (hη : ∀ s ≥ t₁, ‖η s‖ ≤ ε)
    (hS : S.Nonempty) (hburn : 0 ≤ Δ_burn) (htS : ∀ t ∈ S, t₁ + Δ_burn ≤ t)
    (hu_pos : 0 < u_min) (hu_min : ∀ t ∈ S, u_min ≤ ‖u t‖) :
    windowAvgError S (fun t ↦ relativeL2Error (u t) (z t)) ≤
      (Real.exp (-((γ / c_area - β) / 4) * Δ_burn) * ‖u t₁ - z t₁‖ +
        2 * (γ / c_area) / (γ / c_area - β) * (Real.sqrt c_area * ε)) / u_min := by
  have hε : 0 ≤ ε := (norm_nonneg (η t₁)).trans (hη t₁ le_rfl)
  have hrate : 0 < γ / c_area - β := sub_pos.mpr hβγ
  have hγca : 0 ≤ γ / c_area := div_nonneg hγ hc.le
  refine windowAvgError_le_of_forall_le hS fun t ht ↦ ?_
  have ht1 : t₁ ≤ t := by linarith [htS t ht]
  have hsq := norm_sq_le_of_spatialAvg_luenberger_nudging_noisy
    hc hγ hβγ hγc hb hI hderiv hineq hη ht1
  have hexp_le : Real.exp (-((γ / c_area - β) / 2) * (t - t₁)) ≤
      Real.exp (-((γ / c_area - β) / 2) * Δ_burn) := by
    refine Real.exp_le_exp.mpr ?_
    have hdt : Δ_burn ≤ t - t₁ := by linarith [htS t ht]
    nlinarith
  let A : ℝ := Real.exp (-((γ / c_area - β) / 4) * Δ_burn) * ‖u t₁ - z t₁‖
  let B : ℝ := 2 * (γ / c_area) / (γ / c_area - β) * (Real.sqrt c_area * ε)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hA_sq : A ^ 2 = Real.exp (-((γ / c_area - β) / 2) * Δ_burn) * ‖u t₁ - z t₁‖ ^ 2 := by
    dsimp [A]; rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
  have hB_sq : B ^ 2 = 4 * (γ / c_area) ^ 2 / (γ / c_area - β) ^ 2 * (c_area * ε ^ 2) := by
    dsimp [B]; rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le]; ring
  have hnorm_le : ‖u t - z t‖ ≤ A + B := by
    have hmul_le := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg ‖u t₁ - z t₁‖)
    have hsum_sq : ‖u t - z t‖ ^ 2 ≤ (A + B) ^ 2 := by nlinarith [hsq, hA_sq, hB_sq]
    exact (abs_le_of_sq_le_sq' hsum_sq (add_nonneg hA_nn hB_nn)).2
  rw [relativeL2Error_apply]
  calc ‖u t - z t‖ / ‖u t‖
      ≤ ‖u t - z t‖ / u_min :=
        div_le_div_of_nonneg_left (norm_nonneg _) hu_pos (hu_min t ht)
    _ ≤ (A + B) / u_min := div_le_div_of_nonneg_right hnorm_le hu_pos.le

end WindowAveraging

/-! ### 5. Smaller-Dataset Subsampling Scenarios and Gain-Stride Compensation -/

/-- Suffix subsampling map selecting the last $M$ indices $\{N - M, \dots, N - 1\}$ out of $N$
snapshots ($M \le N$). -/
def tailSubsampleIndex (N M : ℕ) (hMN : M ≤ N) (k : Fin M) : Fin N :=
  ⟨N - M + k.val, by omega⟩
theorem tailSubsampleIndex_def (N M : ℕ) (hMN : M ≤ N) (k : Fin M) :
    tailSubsampleIndex N M hMN k = ⟨N - M + k.val, by omega⟩ := rfl
@[simp, grind =] theorem val_tailSubsampleIndex (N M : ℕ) (hMN : M ≤ N) (k : Fin M) :
    (tailSubsampleIndex N M hMN k).val = N - M + k.val := rfl

/-- Strict monotonicity of `tailSubsampleIndex`. -/
theorem strictMono_tailSubsampleIndex (N M : ℕ) (hMN : M ≤ N) :
    StrictMono (tailSubsampleIndex N M hMN) :=
  fun _ _ hlt ↦ Nat.add_lt_add_left hlt (N - M)

/-- Injectivity of `tailSubsampleIndex`. -/
theorem tailSubsampleIndex_injective (N M : ℕ) (hMN : M ≤ N) :
    Function.Injective (tailSubsampleIndex N M hMN) :=
  (strictMono_tailSubsampleIndex N M hMN).injective

/-- At $M = N$, `tailSubsampleIndex` is the identity on `Fin N`. -/
@[simp] theorem tailSubsampleIndex_self (N : ℕ) (k : Fin N) :
    tailSubsampleIndex N N le_rfl k = k := by ext; simp

/-- Every index selected by `tailSubsampleIndex N M hMN` lies in $[N - M, N)$. -/
theorem sub_le_val_tailSubsampleIndex (N M : ℕ) (hMN : M ≤ N) (k : Fin M) :
    N - M ≤ (tailSubsampleIndex N M hMN k).val :=
  Nat.le_add_right (N - M) k.val

/-- Temporal-stride subsampling map selecting every $s$-th snapshot $s k$ out of $s M$ snapshots
($0 < s$). -/
def strideSubsampleIndex (s M : ℕ) (hs : 0 < s) (k : Fin M) : Fin (s * M) :=
  ⟨s * k.val, Nat.mul_lt_mul_of_pos_left k.isLt hs⟩
theorem strideSubsampleIndex_def (s M : ℕ) (hs : 0 < s) (k : Fin M) :
    strideSubsampleIndex s M hs k = ⟨s * k.val, Nat.mul_lt_mul_of_pos_left k.isLt hs⟩ := rfl
@[simp, grind =] theorem val_strideSubsampleIndex (s M : ℕ) (hs : 0 < s) (k : Fin M) :
    (strideSubsampleIndex s M hs k).val = s * k.val := rfl

/-- Strict monotonicity of `strideSubsampleIndex`. -/
theorem strictMono_strideSubsampleIndex (s M : ℕ) (hs : 0 < s) :
    StrictMono (strideSubsampleIndex s M hs) :=
  fun _ _ hlt ↦ Nat.mul_lt_mul_of_pos_left hlt hs

/-- Injectivity of `strideSubsampleIndex`. -/
theorem strideSubsampleIndex_injective (s M : ℕ) (hs : 0 < s) :
    Function.Injective (strideSubsampleIndex s M hs) :=
  (strictMono_strideSubsampleIndex s M hs).injective

/-- Physical timestamp identity: sampling every $s$-th snapshot at base interval $t_s$ coincides
with uniform sampling at increased snapshot interval $s\,t_s$. -/
theorem val_strideSubsampleIndex_mul_dt (s M : ℕ) (hs : 0 < s) (k : Fin M) (ts : ℝ) :
    ((strideSubsampleIndex s M hs k : ℕ) : ℝ) * ts = (k : ℝ) * ((s : ℝ) * ts) := by
  rw [val_strideSubsampleIndex, Nat.cast_mul]; ring

/-- Three-quarter subsampled training horizon of $N_t = 98\,000$: $73\,500$ snapshots. -/
theorem expTrainSteps_three_quarters : expTrainSteps * 3 / 4 = 73500 := rfl

/-- Half-size subsampled training horizon of $N_t = 98\,000$: $49\,000$ snapshots. -/
theorem expTrainSteps_half : expTrainSteps / 2 = 49000 := rfl

/-- Quarter-size subsampled training horizon of $N_t = 98\,000$: $24\,500$ snapshots. -/
theorem expTrainSteps_quarter : expTrainSteps / 4 = 24500 := rfl

/-- Exact stride-2 factor identity $2 \times 49\,000 = 98\,000 = N_t$. -/
theorem two_mul_49000_eq_expTrainSteps : 2 * 49000 = expTrainSteps := rfl

/-- Exact stride-4 factor identity $4 \times 24\,500 = 98\,000 = N_t$. -/
theorem four_mul_24500_eq_expTrainSteps : 4 * 24500 = expTrainSteps := rfl

/-- Subsampling a nonnegative per-step quantity along any injective index map `idx : Fin M → Fin N`
never exceeds the full-dataset sum. -/
theorem sum_comp_le_sum_of_injective {M N : ℕ} {idx : Fin M → Fin N}
    (hidx : Function.Injective idx) {r : Fin N → ℝ} (hr : ∀ n, 0 ≤ r n) :
    (∑ k : Fin M, r (idx k)) ≤ ∑ n : Fin N, r n := by
  rw [← Finset.sum_image (f := r) (g := idx) (fun _ _ _ _ h ↦ hidx h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n _ _ ↦ hr n

/-- Strict cumulative innovation/loss reduction under subsampling whenever at least one omitted
snapshot carries strictly positive contribution $0 < r(n_0)$. -/
theorem sum_comp_lt_sum_of_injective {M N : ℕ} {idx : Fin M → Fin N}
    (hidx : Function.Injective idx) {r : Fin N → ℝ} (hr : ∀ n, 0 ≤ r n)
    {n₀ : Fin N} (hn₀ : n₀ ∉ Set.range idx) (hpos : 0 < r n₀) :
    (∑ k : Fin M, r (idx k)) < ∑ n : Fin N, r n := by
  rw [← Finset.sum_image (f := r) (g := idx) (fun _ _ _ _ h ↦ hidx h)]
  have hnotMem : n₀ ∉ Finset.univ.image idx := by simpa [Finset.mem_image] using hn₀
  have hle : r n₀ + (∑ n ∈ Finset.univ.image idx, r n) ≤ ∑ n : Fin N, r n := by
    rw [← Finset.sum_insert hnotMem]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n _ _ ↦ hr n
  linarith

/-- Cumulative horizon gain-stride compensation identity: $M$ strided assimilation updates with
scaled gain $s\,\gamma$ provide the exact same total damping budget as $s M$ unstrided updates with
gain $\gamma$. -/
theorem gain_stride_sum_eq (s M : ℕ) (γ dt : ℝ) :
    (∑ _k : Fin M, ((s : ℝ) * γ) * dt) = ∑ _n : Fin (s * M), γ * dt := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

/-- Operator-level Hilbert-space gain-stride compensation: in any real Hilbert space, a discrete
time step $\delta t$ with scaled Luenberger gain $s\,\gamma$ produces the exact same innovation
impulse as an effective step $s\,\delta t$ with base gain $\gamma$. -/
theorem smul_luenbergerInnovation_mul_gain
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (s : ℕ) (γ dt : ℝ) (C : H →L[ℝ] Y) (y : Y) (z : H) :
    dt • luenbergerInnovation ((s : ℝ) * γ) C y z =
      ((s : ℝ) * dt) • luenbergerInnovation γ C y z := by
  rw [luenbergerInnovation_apply, luenbergerInnovation_apply, smul_smul, smul_smul]
  congr 1; ring

/-! ### 6. Joint Intended-Domain Non-Vacuity on $(0, 2\pi)^2$ -/

/-- **Joint Experimental-Regime Specification on $(0, 2\pi)^2$.** Simultaneously inhabits on
`squareDomain2Pi` at experimental viscosity $\nu = 0.01$ (`expViscosity`), 6th Fourier-mode forcing,
and $64 \times 64 \to 16 \times 16$ pooling:
1. Solenoidality, $\Delta = -36\,\mathrm{id}$ eigenfunction property, and unit-amplitude attainment
   of `sixthFourierForcing`;
2. Classical scalar and vector 2D Navier–Stokes solutions `(kolmogorovShearVel expViscosity 6, 0)`
   with nontrivial interior velocity on $(0, 2\pi)^2$;
3. Discrete RMSE contraction of `avgPool2D 4 16` together with exact kernel membership and universal
   pure-spatial interpolation lower bound $\ge 1$ on `subcellOscillatoryMode`;
4. Exact AOT observer-gain infeasibility on the $16 \times 16$ partition versus strict feasibility
   on the $52 \times 52$ partition at critical ratio $2\nu / \beta = 0.0155$ ($\beta = 40 / 31$). -/
theorem experiments_intendedDomain_spec :
    (TauCeti.PDE.IsClassicalDivergenceFreeOn squareDomain2Pi sixthFourierForcing ∧
      (∀ x : Vec2, Δ sixthFourierForcing x = -(36 : ℝ) • sixthFourierForcing x) ∧
      (∃ x ∈ squareDomain2Pi, sixthFourierForcing x 0 = 1 ∧ ‖sixthFourierForcing x‖ = 1)) ∧
    (IsClassicalNavierStokes2DSystem expViscosity (kolmogorovShearForcing 6) univ squareDomain2Pi
        (kolmogorovShearVel expViscosity 6) (fun _ ↦ 0) ∧
      TauCeti.PDE.IsClassicalNavierStokesOn expViscosity (kolmogorovShearForcing 6) univ
        squareDomain2Pi (kolmogorovShearVel expViscosity 6) (fun _ ↦ 0) ∧
      (∃ x ∈ squareDomain2Pi, kolmogorovShearVel expViscosity 6 (0, x) ≠ 0)) ∧
    ((∀ u v : Fin (4 * 16) → Fin (4 * 16) → ℝ,
        NumericalAnalysis.rootMeanSquareError
          (Function.uncurry (avgPool2D 4 16 u)) (Function.uncurry (avgPool2D 4 16 v)) ≤
        NumericalAnalysis.rootMeanSquareError (Function.uncurry u) (Function.uncurry v)) ∧
      avgPool2D 4 16 subcellOscillatoryMode = 0 ∧
      NumericalAnalysis.rootMeanSquareError (Function.uncurry subcellOscillatoryMode) 0 = 1 ∧
      (∀ I_interp : (Fin 16 → Fin 16 → ℝ) → (Fin (4 * 16) → Fin (4 * 16) → ℝ),
        1 ≤ max
          (NumericalAnalysis.rootMeanSquareError (Function.uncurry subcellOscillatoryMode)
            (Function.uncurry (I_interp (avgPool2D 4 16 subcellOscillatoryMode))))
          (NumericalAnalysis.rootMeanSquareError (Function.uncurry (-subcellOscillatoryMode))
            (Function.uncurry (I_interp (avgPool2D 4 16 (-subcellOscillatoryMode))))))) ∧
    ((¬ ∃ γ : ℝ, 0 ≤ γ ∧ (40 / 31 : ℝ) < γ / volume.real (uniformSquareCell 16 (0, 0)) ∧
        (γ / volume.real (uniformSquareCell 16 (0, 0))) * (2 * Real.pi / 16) ^ 2 ≤
          2 * expViscosity) ∧
      (∃ γ : ℝ, 0 < γ ∧ (40 / 31 : ℝ) < γ / volume.real (uniformSquareCell 52 (0, 0)) ∧
        (γ / volume.real (uniformSquareCell 52 (0, 0))) * (2 * Real.pi / 52) ^ 2 ≤
          2 * expViscosity)) := by
  have hm6 : 0 < (6 : ℕ) := by decide
  have hdich := aot_gain_dichotomy_16_vs_52 (ν := expViscosity) (β := 40 / 31)
    (by norm_num) (by rw [expViscosity_def]; norm_num) (0, 0) (0, 0)
  refine ⟨⟨isClassicalDivergenceFreeOn_sixthFourierForcing squareDomain2Pi,
      laplacian_sixthFourierForcing,
      exists_mem_squareDomain2Pi_sixthFourierForcing_eq_one⟩,
    ⟨isClassicalNavierStokes2DSystem_kolmogorovShearVel expViscosity_pos hm6,
      isClassicalNavierStokesOn_kolmogorovShearVel expViscosity_pos hm6,
      exists_mem_squareDomain2Pi_kolmogorovShearVel_ne_zero expViscosity_pos hm6⟩,
    ⟨rootMeanSquareError_avgPool2D_le 4 16,
      avgPool2D_subcellOscillatoryMode,
      rootMeanSquareError_subcellOscillatoryMode_zero,
      one_le_max_rootMeanSquareError_subcellOscillatoryMode⟩,
    ⟨hdich.1, ?_⟩⟩
  obtain ⟨γ_lo, γ_hi, _, hlt, hmem⟩ := hdich.2
  obtain ⟨hγ_pos, _, h1, h2⟩ := hmem ((γ_lo + γ_hi) / 2) ⟨by linarith, by linarith⟩
  exact ⟨(γ_lo + γ_hi) / 2, hγ_pos, h1, h2⟩

end Papers.arxiv_2204_07413
