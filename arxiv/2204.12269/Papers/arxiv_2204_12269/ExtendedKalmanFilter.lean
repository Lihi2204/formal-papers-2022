module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Ecker, K. Schlacher, M. Schöberl,
   "Observer Design for an Inertia Wheel Pendulum with Static Friction", arXiv:2204.12269 (v1),
   https://arxiv.org/abs/2204.12269, DOI: https://doi.org/10.1016/j.ifacol.2022.09.114. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Sampled-Data RK4 Discretization and Extended Kalman Filter

Lean 4 formalization of Section 3.1
and the Section 4.2 extended Kalman filter covariance parameters of L. Ecker, K. Schlacher, and
M. Schöberl, *Observer Design for an Inertia Wheel Pendulum with Static Friction*
(`arXiv:2204.12269v1`):
1. **Sampled-data discretization via RK4**: zero-order-hold controlled RK4 step
   `Papers.arxiv_2204_12269.rk4ControlledStep`, discrete rollout
   `Papers.arxiv_2204_12269.nonlinearDiscreteRollout`, and output map
   `Papers.arxiv_2204_12269.nonlinearDiscreteOutput`, with zero-step identity, stage expansion,
   equilibrium stationarity, `rk4Trajectory` equivalence, Lipschitz bounds, and linear reduction.
2. **Fréchet Taylor linearization along estimates**: canonical Fréchet Jacobians
   `Papers.arxiv_2204_12269.ekfStateJacobian` ($F_k$),
   `Papers.arxiv_2204_12269.ekfProcessJacobian` ($L_k$),
   `Papers.arxiv_2204_12269.ekfOutputJacobian` ($H_k$), and
   `Papers.arxiv_2204_12269.ekfMeasNoiseJacobian` ($M_k$), effective input
   `Papers.arxiv_2204_12269.ekfEffectiveInput` ($\tilde{u}_k$), linearized state-space maps
   `Papers.arxiv_2204_12269.ekfLinearizedState` and
   `Papers.arxiv_2204_12269.ekfLinearizedOutput`, joint Fréchet first-order Taylor remainder
   theorems `Papers.arxiv_2204_12269.isLittleO_ekfLinearizedState` and
   `Papers.arxiv_2204_12269.isLittleO_ekfLinearizedOutput`, and exact zero-remainder linear
   specializations.
3. **EKF recursion and Section 4.2 covariances**: EKF prediction and update operators
   (`Papers.arxiv_2204_12269.ekfPredictCov`, `Papers.arxiv_2204_12269.ekfPredictState`,
   `Papers.arxiv_2204_12269.ekfEffectiveMeasCov`, `Papers.arxiv_2204_12269.ekfInnovCov`,
   `Papers.arxiv_2204_12269.ekfKalmanGain`, `Papers.arxiv_2204_12269.ekfUpdateState`,
   `Papers.arxiv_2204_12269.ekfUpdateCov`), sequential recursion
   `Papers.arxiv_2204_12269.ekfRecursion`, Joseph and Woodbury identities, inductive positive
   semidefiniteness and innovation invertibility, exact linear Kalman reduction, and Section 4.2
   covariances (`Papers.arxiv_2204_12269.labInitCovP`,
   `Papers.arxiv_2204_12269.labProcessCovQ`, `Papers.arxiv_2204_12269.labMeasCovR`).

## Main declarations

- `Papers.arxiv_2204_12269.rk4ControlledStep`,
  `Papers.arxiv_2204_12269.nonlinearDiscreteRollout`,
  `Papers.arxiv_2204_12269.nonlinearDiscreteOutput`: sampled-data RK4 step and nonlinear discrete
  rollout.
- `Papers.arxiv_2204_12269.ekfStateJacobian`, `Papers.arxiv_2204_12269.ekfProcessJacobian`,
  `Papers.arxiv_2204_12269.ekfOutputJacobian`, `Papers.arxiv_2204_12269.ekfMeasNoiseJacobian`,
  `Papers.arxiv_2204_12269.ekfEffectiveInput`, `Papers.arxiv_2204_12269.ekfLinearizedState`,
  `Papers.arxiv_2204_12269.ekfLinearizedOutput`: Fréchet Jacobians and linearized state-space
  maps.
- `Papers.arxiv_2204_12269.isLittleO_ekfLinearizedState`,
  `Papers.arxiv_2204_12269.isLittleO_ekfLinearizedOutput`,
  `Papers.arxiv_2204_12269.ekfLinearizedState_eq_of_linear`,
  `Papers.arxiv_2204_12269.ekfLinearizedOutput_eq_of_linear`: joint Fréchet first-order Taylor
  expansion theorems and linear zero-remainder identities.
- `Papers.arxiv_2204_12269.ekfPredictCov`, `Papers.arxiv_2204_12269.ekfPredictState`,
  `Papers.arxiv_2204_12269.ekfEffectiveMeasCov`, `Papers.arxiv_2204_12269.ekfInnovCov`,
  `Papers.arxiv_2204_12269.ekfKalmanGain`, `Papers.arxiv_2204_12269.ekfUpdateState`,
  `Papers.arxiv_2204_12269.ekfUpdateCov`, `Papers.arxiv_2204_12269.ekfRecursion`: single-step
  and sequential EKF operators.
- `Papers.arxiv_2204_12269.posDef_ekfEffectiveMeasCov`,
  `Papers.arxiv_2204_12269.ekfUpdateCov_eq_joseph`,
  `Papers.arxiv_2204_12269.ekfUpdateCov_eq_inv_precision`,
  `Papers.arxiv_2204_12269.posSemidef_ekfRecursion_snd`,
  `Papers.arxiv_2204_12269.isUnit_ekfSeqInnovCov`,
  `Papers.arxiv_2204_12269.ekfRecursion_eq_of_linear`: covariance positivity, Joseph and Woodbury
  identities, sequential well-posedness, and linear Kalman reduction.
- `Papers.arxiv_2204_12269.labInitCovP`, `Papers.arxiv_2204_12269.labProcessCovQ`,
  `Papers.arxiv_2204_12269.labMeasCovR`, `Papers.arxiv_2204_12269.posDef_labInitCovP`,
  `Papers.arxiv_2204_12269.posSemidef_labProcessCovQ`,
  `Papers.arxiv_2204_12269.posDef_labMeasCovR`,
  `Papers.arxiv_2204_12269.exists_nonEquilibrium_ekfRecursion_labCov_witness`: experimental EKF
  covariance parameters, definiteness proofs, and non-equilibrium rollout witness.

## Source correspondence

Coverage of `ifacconf.tex` (`arXiv:2204.12269v1`):
- Section 3.1 (, `lines 310–360`):
  - Sampled-data RK4 (`lines 316–331`, ):
    `Papers.arxiv_2204_12269.rk4ControlledStep`,
    `Papers.arxiv_2204_12269.rk4ControlledStep_zero`,
    `Papers.arxiv_2204_12269.rk4ControlledStep_eq_add_div_six_smul`,
    `Papers.arxiv_2204_12269.rk4ControlledStep_eq_stages`,
    `Papers.arxiv_2204_12269.rk4ControlledStep_eq_self_of_eq_zero`,
    `Papers.arxiv_2204_12269.nonlinearDiscreteRollout`,
    `Papers.arxiv_2204_12269.nonlinearDiscreteOutput`,
    `Papers.arxiv_2204_12269.nonlinearDiscreteRollout_rk4ControlledStep_eq_rk4Trajectory`,
    `Papers.arxiv_2204_12269.norm_rk4ControlledStep_sub_le`,
    `Papers.arxiv_2204_12269.nonlinearDiscreteRollout_linear_eq_stateTrajectory`.
  - Taylor linearization (`lines 333–343`): `Papers.arxiv_2204_12269.ekfStateJacobian`,
    `Papers.arxiv_2204_12269.ekfProcessJacobian`, `Papers.arxiv_2204_12269.ekfOutputJacobian`,
    `Papers.arxiv_2204_12269.ekfMeasNoiseJacobian`,
    `Papers.arxiv_2204_12269.ekfEffectiveInput`, `Papers.arxiv_2204_12269.ekfLinearizedState`,
    `Papers.arxiv_2204_12269.ekfLinearizedOutput`,
    `Papers.arxiv_2204_12269.ekfStateJacobian_mulVec`,
    `Papers.arxiv_2204_12269.ekfProcessJacobian_mulVec`,
    `Papers.arxiv_2204_12269.ekfOutputJacobian_mulVec`,
    `Papers.arxiv_2204_12269.ekfMeasNoiseJacobian_mulVec`,
    `Papers.arxiv_2204_12269.ekfLinearizedState_eq_taylor`,
    `Papers.arxiv_2204_12269.isLittleO_ekfLinearizedState`,
    `Papers.arxiv_2204_12269.isLittleO_ekfLinearizedOutput`,
    `Papers.arxiv_2204_12269.ekfLinearizedState_eq_of_linear`,
    `Papers.arxiv_2204_12269.ekfLinearizedOutput_eq_of_linear`.
  - EKF prediction and update (`lines 344–359`): `Papers.arxiv_2204_12269.ekfPredictCov`,
    `Papers.arxiv_2204_12269.ekfPredictState`, `Papers.arxiv_2204_12269.ekfEffectiveMeasCov`,
    `Papers.arxiv_2204_12269.ekfInnovCov`, `Papers.arxiv_2204_12269.ekfKalmanGain`,
    `Papers.arxiv_2204_12269.ekfUpdateState`, `Papers.arxiv_2204_12269.ekfUpdateCov`,
    `Papers.arxiv_2204_12269.ekfRecursion`, `Papers.arxiv_2204_12269.ekfUpdateCov_eq_sub`,
    `Papers.arxiv_2204_12269.ekf_joseph_completion_of_squares_of_isUnit`,
    `Papers.arxiv_2204_12269.ekfUpdateCov_eq_joseph`,
    `Papers.arxiv_2204_12269.ekfUpdateCov_eq_inv_precision`,
    `Papers.arxiv_2204_12269.inv_ekfUpdateCov_eq_precision`,
    `Papers.arxiv_2204_12269.posDef_ekfEffectiveMeasCov`,
    `Papers.arxiv_2204_12269.posDef_ekfInnovCov`,
    `Papers.arxiv_2204_12269.isUnit_ekfInnovCov`,
    `Papers.arxiv_2204_12269.posSemidef_ekfPredictCov`,
    `Papers.arxiv_2204_12269.posSemidef_ekfUpdateCov`,
    `Papers.arxiv_2204_12269.posDef_ekfUpdateCov_of_posDef`,
    `Papers.arxiv_2204_12269.posSemidef_ekfRecursion_snd`,
    `Papers.arxiv_2204_12269.isUnit_ekfSeqInnovCov`,
    `Papers.arxiv_2204_12269.ekfRecursion_snd_eq_filteredCov_of_linear`,
    `Papers.arxiv_2204_12269.ekfRecursion_fst_eq_filteredState_of_linear`,
    `Papers.arxiv_2204_12269.ekfRecursion_eq_of_linear`.
- Section 4.2 (`lines 796–798`): `Papers.arxiv_2204_12269.labInitCovP`,
  `Papers.arxiv_2204_12269.labProcessCovQ`, `Papers.arxiv_2204_12269.labMeasCovR`,
  `Papers.arxiv_2204_12269.posDef_labInitCovP`,
  `Papers.arxiv_2204_12269.posSemidef_labProcessCovQ`,
  `Papers.arxiv_2204_12269.not_posDef_labProcessCovQ`,
  `Papers.arxiv_2204_12269.posDef_labMeasCovR`,
  `Papers.arxiv_2204_12269.posSemidef_ekfRecursion_labCov`,
  `Papers.arxiv_2204_12269.isUnit_ekfSeqInnovCov_labCov`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open Asymptotics ContinuousLinearMap Filter Matrix Topology

/-! ### 1. Sampled-Data Discretization via Fourth-Order Runge–Kutta -/

section SampledDataRK4
section ControlledStepAlgebraic
variable {E U W : Type*} [AddCommGroup E] [Module ℝ E]
/-- Zero-order-hold sampled-data RK4 discretization step with sampling period $T_a$. -/
noncomputable def rk4ControlledStep (f : E → U → W → E) (Ta : ℝ) (x : E) (u : U) (w : W) : E :=
  rk4Step (fun _ z ↦ f z u w) Ta 0 x
lemma rk4ControlledStep_def (f : E → U → W → E) (Ta : ℝ) :
    rk4ControlledStep f Ta = fun x u w ↦ rk4Step (fun _ z ↦ f z u w) Ta 0 x := rfl
@[simp, grind =] lemma rk4ControlledStep_apply (f : E → U → W → E) (Ta : ℝ) (x : E) (u : U)
    (w : W) : rk4ControlledStep f Ta x u w = rk4Step (fun _ z ↦ f z u w) Ta 0 x := rfl
/-- At sampling time $T_a = 0$, `rk4ControlledStep` leaves every state $x$ unchanged. -/
@[grind =] theorem rk4ControlledStep_zero (f : E → U → W → E) (x : E) (u : U) (w : W) :
    rk4ControlledStep f 0 x u w = x := by rw [rk4ControlledStep_apply, rk4Step_zero]
/-- Weighted four-stage decomposition of `rk4ControlledStep` with step weight $T_a / 6$. -/
@[grind =] theorem rk4ControlledStep_eq_add_div_six_smul (f : E → U → W → E) (Ta : ℝ) (x : E)
    (u : U) (w : W) : rk4ControlledStep f Ta x u w =
      x + (Ta / 6 : ℝ) • (rk4Stage1 (fun _ z ↦ f z u w) 0 x +
        (2 : ℝ) • rk4Stage2 (fun _ z ↦ f z u w) Ta 0 x +
        (2 : ℝ) • rk4Stage3 (fun _ z ↦ f z u w) Ta 0 x +
        rk4Stage4 (fun _ z ↦ f z u w) Ta 0 x) :=
  rk4Step_eq_add_div_six_smul (fun _ z ↦ f z u w) Ta 0 x
/-- Explicit zero-order-hold stage expansion $x + \frac{T_a}{6}(k_1 + 2 k_2 + 2 k_3 + k_4)$. -/
theorem rk4ControlledStep_eq_stages (f : E → U → W → E) (Ta : ℝ) (x : E) (u : U) (w : W) :
    let k₁ := f x u w; let k₂ := f (x + (Ta / 2) • k₁) u w
    let k₃ := f (x + (Ta / 2) • k₂) u w; let k₄ := f (x + Ta • k₃) u w
    rk4ControlledStep f Ta x u w =
      x + (Ta / 6 : ℝ) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by
  dsimp only
  rw [rk4ControlledStep_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply,
    rk4Stage1_apply]
/-- Equilibrium preservation: if $f(x, u, w) = 0$, then `rk4ControlledStep` fixes $x$. -/
theorem rk4ControlledStep_eq_self_of_eq_zero {f : E → U → W → E} {x : E} {u : U} {w : W}
    (hx : f x u w = 0) (Ta : ℝ) : rk4ControlledStep f Ta x u w = x :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ hx) Ta 0
end ControlledStepAlgebraic

section DiscreteRollout
variable {X U W V Y : Type*}
/-- Recursive discrete-time state trajectory $x_{k+1} = f_k(x_k, u_k, w_k)$ initialized at $x_0$. -/
def nonlinearDiscreteRollout (f : ℕ → X → U → W → X) (x₀ : X) (u : ℕ → U) (w : ℕ → W) : ℕ → X
  | 0 => x₀
  | k + 1 => f k (nonlinearDiscreteRollout f x₀ u w k) (u k) (w k)
lemma nonlinearDiscreteRollout_def (f : ℕ → X → U → W → X) (x₀ : X) (u : ℕ → U) (w : ℕ → W) :
    nonlinearDiscreteRollout f x₀ u w = Nat.rec x₀ fun k xk ↦ f k xk (u k) (w k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [nonlinearDiscreteRollout, ih]
@[simp, grind =] lemma nonlinearDiscreteRollout_zero (f : ℕ → X → U → W → X) (x₀ : X)
    (u : ℕ → U) (w : ℕ → W) : nonlinearDiscreteRollout f x₀ u w 0 = x₀ := rfl
@[simp, grind =] lemma nonlinearDiscreteRollout_succ (f : ℕ → X → U → W → X) (x₀ : X)
    (u : ℕ → U) (w : ℕ → W) (k : ℕ) : nonlinearDiscreteRollout f x₀ u w (k + 1) =
      f k (nonlinearDiscreteRollout f x₀ u w k) (u k) (w k) := rfl
/-- Discrete-time output sequence $y_k = h_k(x_k, v_k)$. -/
def nonlinearDiscreteOutput (h : ℕ → X → V → Y) (x : ℕ → X) (v : ℕ → V) (k : ℕ) : Y :=
  h k (x k) (v k)
lemma nonlinearDiscreteOutput_def (h : ℕ → X → V → Y) (x : ℕ → X) (v : ℕ → V) :
    nonlinearDiscreteOutput h x v = fun k ↦ h k (x k) (v k) := rfl
@[simp, grind =] lemma nonlinearDiscreteOutput_apply (h : ℕ → X → V → Y) (x : ℕ → X)
    (v : ℕ → V) (k : ℕ) : nonlinearDiscreteOutput h x v k = h k (x k) (v k) := rfl
/-- Fixed-point invariance of `nonlinearDiscreteRollout` when $f_k(x_0, u_k, w_k) = x_0$. -/
theorem nonlinearDiscreteRollout_eq_const_of_fixed {f : ℕ → X → U → W → X} {x₀ : X}
    {u : ℕ → U} {w : ℕ → W} (hfix : ∀ k, f k x₀ (u k) (w k) = x₀) (k : ℕ) :
    nonlinearDiscreteRollout f x₀ u w k = x₀ := by
  induction k with | zero => rfl | succ k ih => rw [nonlinearDiscreteRollout_succ, ih, hfix k]
end DiscreteRollout

/-- Under constant input $u_0$ and disturbance $w_0$, rolling out `rk4ControlledStep` agrees with
`rk4Trajectory`. -/
theorem nonlinearDiscreteRollout_rk4ControlledStep_eq_rk4Trajectory {E U W : Type*}
    [AddCommGroup E] [Module ℝ E] (f : E → U → W → E) (Ta : ℝ) (x₀ : E) (u₀ : U) (w₀ : W)
    (k : ℕ) :
    nonlinearDiscreteRollout (fun _ ↦ rk4ControlledStep f Ta) x₀ (fun _ ↦ u₀) (fun _ ↦ w₀) k =
      rk4Trajectory (fun _ z ↦ f z u₀ w₀) Ta 0 x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nonlinearDiscreteRollout_succ, rk4Trajectory_succ, ih, rk4ControlledStep_apply,
      rk4Step_autonomous_eq (fun z ↦ f z u₀ w₀) Ta 0 (0 + (k : ℝ) * Ta)]
/-- Equilibrium trajectory preservation for `nonlinearDiscreteRollout` under `rk4ControlledStep`. -/
theorem nonlinearDiscreteRollout_rk4ControlledStep_eq_self_of_eq_zero {E U W : Type*}
    [AddCommGroup E] [Module ℝ E] {f : E → U → W → E} {x₀ : E} {u : ℕ → U} {w : ℕ → W}
    (hx₀ : ∀ k, f x₀ (u k) (w k) = 0) (Ta : ℝ) (k : ℕ) :
    nonlinearDiscreteRollout (fun _ ↦ rk4ControlledStep f Ta) x₀ u w k = x₀ :=
  nonlinearDiscreteRollout_eq_const_of_fixed
    (fun j ↦ rk4ControlledStep_eq_self_of_eq_zero (hx₀ j) Ta) k
/-- One-step Lipschitz perturbation bound for `rk4ControlledStep` governed by `rk4StabilityPoly`. -/
theorem norm_rk4ControlledStep_sub_le {E U W : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → W → E} {L : ℝ} {u : U} {w : W}
    (hf : ∀ z₁ z₂, ‖f z₁ u w - f z₂ u w‖ ≤ L * ‖z₁ - z₂‖) (Ta : ℝ) (x₁ x₂ : E) :
    ‖rk4ControlledStep f Ta x₁ u w - rk4ControlledStep f Ta x₂ u w‖ ≤
      rk4StabilityPoly (|Ta| * L) * ‖x₁ - x₂‖ :=
  norm_rk4Step_sub_le (fun _ z₁ z₂ ↦ hf z₁ z₂) Ta 0 x₁ x₂
/-- Multi-step Lipschitz perturbation bound for constant-input `rk4ControlledStep` rollouts. -/
theorem norm_nonlinearDiscreteRollout_rk4ControlledStep_sub_le {E U W : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → U → W → E} {L : ℝ} {u₀ : U} {w₀ : W}
    (hf : ∀ z₁ z₂, ‖f z₁ u₀ w₀ - f z₂ u₀ w₀‖ ≤ L * ‖z₁ - z₂‖) (Ta : ℝ) (x₁ x₂ : E) (k : ℕ) :
    ‖nonlinearDiscreteRollout (fun _ ↦ rk4ControlledStep f Ta) x₁ (fun _ ↦ u₀) (fun _ ↦ w₀) k -
        nonlinearDiscreteRollout (fun _ ↦ rk4ControlledStep f Ta) x₂ (fun _ ↦ u₀) (fun _ ↦ w₀) k‖ ≤
      (rk4StabilityPoly (|Ta| * L)) ^ k * ‖x₁ - x₂‖ := by
  rw [nonlinearDiscreteRollout_rk4ControlledStep_eq_rk4Trajectory,
    nonlinearDiscreteRollout_rk4ControlledStep_eq_rk4Trajectory]
  exact norm_rk4Trajectory_sub_le (fun _ z₁ z₂ ↦ hf z₁ z₂) Ta 0 x₁ x₂ k
/-- Samplewise agreement of `nonlinearDiscreteRollout` on linear transitions with
`ProbabilityTheory.stateTrajectory`. -/
theorem nonlinearDiscreteRollout_linear_eq_stateTrajectory {nx nu nw Ω : Type*}
    [Fintype nx] [Fintype nu] [Fintype nw]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (L : ℕ → Matrix nx nw ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (k : ℕ) (ω : Ω) :
    nonlinearDiscreteRollout (fun j x uj wj ↦ F j *ᵥ x + B j *ᵥ uj + L j *ᵥ wj)
      (x₀ ω) u (fun j ↦ w j ω) k = ProbabilityTheory.stateTrajectory F B u L x₀ w k ω := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nonlinearDiscreteRollout_succ, ProbabilityTheory.stateTrajectory_succ, ih]
end SampledDataRK4

/-! ### 2. Fréchet Taylor Linearization Along State Estimates -/

section FrechetLinearization
private lemma matrix_of_linearMap_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (v : ι → ℝ) :
    (Matrix.of fun i j ↦ T (Pi.single j 1) i) *ᵥ v = T v := by
  ext i; have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm]
private lemma fderiv_mulVec_add_const {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix κ ι ℝ) (c : κ → ℝ) (x₀ : ι → ℝ) :
    fderiv ℝ (fun x : ι → ℝ ↦ A *ᵥ x + c) x₀ = A.mulVecLin.toContinuousLinearMap := by
  cases nonempty_fintype κ; exact (A.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const c).fderiv
private lemma fderiv_const_add_mulVec {ι κ : Type*} [Fintype ι] [Finite κ]
    (c : κ → ℝ) (A : Matrix κ ι ℝ) (x₀ : ι → ℝ) :
    fderiv ℝ (fun x : ι → ℝ ↦ c + A *ᵥ x) x₀ = A.mulVecLin.toContinuousLinearMap := by
  have h : (fun x : ι → ℝ ↦ c + A *ᵥ x) = fun x ↦ A *ᵥ x + c := funext fun x ↦ add_comm c _
  rw [h, fderiv_mulVec_add_const]
private lemma fderiv_joint_decomp {ι₁ ι₂ κ : Type*} [Finite ι₁] [Finite ι₂] [Finite κ]
    {g : (ι₁ → ℝ) → (ι₂ → ℝ) → (κ → ℝ)} {a₀ : ι₁ → ℝ} {b₀ : ι₂ → ℝ}
    (hg : DifferentiableAt ℝ (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ g p.1 p.2) (a₀, b₀))
    (da : ι₁ → ℝ) (db : ι₂ → ℝ) :
    fderiv ℝ (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ g p.1 p.2) (a₀, b₀) (da, db) =
      fderiv ℝ (fun a ↦ g a b₀) a₀ da + fderiv ℝ (fun b ↦ g a₀ b) b₀ db := by
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂; cases nonempty_fintype κ
  let G : (ι₁ → ℝ) × (ι₂ → ℝ) → (κ → ℝ) := fun p ↦ g p.1 p.2
  have h₁ : HasFDerivAt (G ∘ fun a : ι₁ → ℝ ↦ (a, b₀))
      ((fderiv ℝ G (a₀, b₀)).comp (ContinuousLinearMap.inl ℝ (ι₁ → ℝ) (ι₂ → ℝ))) a₀ :=
    hg.hasFDerivAt.comp a₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) a₀ b₀)
  have h₂ : HasFDerivAt (G ∘ fun b : ι₂ → ℝ ↦ (a₀, b))
      ((fderiv ℝ G (a₀, b₀)).comp (ContinuousLinearMap.inr ℝ (ι₁ → ℝ) (ι₂ → ℝ))) b₀ :=
    hg.hasFDerivAt.comp b₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) a₀ b₀)
  have hsplit : (da, db) = (da, (0 : ι₂ → ℝ)) + ((0 : ι₁ → ℝ), db) := by ext <;> simp
  change fderiv ℝ G (a₀, b₀) (da, db) =
    fderiv ℝ (G ∘ fun a ↦ (a, b₀)) a₀ da + fderiv ℝ (G ∘ fun b ↦ (a₀, b)) b₀ db
  rw [h₁.fderiv, h₂.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, ← hsplit]

section StateJacobians
variable {nx nu nw : Type*}
/-- State Jacobian $F_k = \left.\frac{\partial f_k}{\partial x}\right|_{(\hat{x}_k^+, u_k, 0)}$. -/
noncomputable def ekfStateJacobian [DecidableEq nx]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ) :
    Matrix nx nx ℝ := Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ fk x uk 0) xHatPlus (Pi.single j 1) i
lemma ekfStateJacobian_def [DecidableEq nx]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ) :
    ekfStateJacobian fk xHatPlus uk =
      Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ fk x uk 0) xHatPlus (Pi.single j 1) i := rfl
@[simp, grind =] lemma ekfStateJacobian_apply [DecidableEq nx]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ)
    (i j : nx) : ekfStateJacobian fk xHatPlus uk i j =
      fderiv ℝ (fun x ↦ fk x uk 0) xHatPlus (Pi.single j 1) i := rfl
/-- Process noise Jacobian
$L_k = \left.\frac{\partial f_k}{\partial w}\right|_{(\hat{x}_k^+, u_k, 0)}$. -/
noncomputable def ekfProcessJacobian [DecidableEq nw]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ) :
    Matrix nx nw ℝ := Matrix.of fun i j ↦ fderiv ℝ (fun w ↦ fk xHatPlus uk w) 0 (Pi.single j 1) i
lemma ekfProcessJacobian_def [DecidableEq nw]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ) :
    ekfProcessJacobian fk xHatPlus uk =
      Matrix.of fun i j ↦ fderiv ℝ (fun w ↦ fk xHatPlus uk w) 0 (Pi.single j 1) i := rfl
@[simp, grind =] lemma ekfProcessJacobian_apply [DecidableEq nw]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ)
    (i : nx) (j : nw) : ekfProcessJacobian fk xHatPlus uk i j =
      fderiv ℝ (fun w ↦ fk xHatPlus uk w) 0 (Pi.single j 1) i := rfl
/-- Effective affine input $\tilde{u}_k = f_k(\hat{x}_k^+, u_k, 0) - F_k \hat{x}_k^+$. -/
def ekfEffectiveInput [Fintype nx] (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ))
    (Fk : Matrix nx nx ℝ) (xHatPlus : nx → ℝ) (uk : nu → ℝ) : nx → ℝ :=
  fk xHatPlus uk 0 - Fk *ᵥ xHatPlus
lemma ekfEffectiveInput_def [Fintype nx] (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ))
    (Fk : Matrix nx nx ℝ) (xHatPlus : nx → ℝ) (uk : nu → ℝ) :
    ekfEffectiveInput fk Fk xHatPlus uk = fk xHatPlus uk 0 - Fk *ᵥ xHatPlus := rfl
@[simp, grind =] lemma ekfEffectiveInput_apply [Fintype nx]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ))
    (Fk : Matrix nx nx ℝ) (xHatPlus : nx → ℝ) (uk : nu → ℝ) :
    ekfEffectiveInput fk Fk xHatPlus uk = fk xHatPlus uk 0 - Fk *ᵥ xHatPlus := rfl
/-- Linearized state transition map $F_k x_k + L_k w_k + \tilde{u}_k$. -/
def ekfLinearizedState [Fintype nx] [Fintype nw] (Fk : Matrix nx nx ℝ) (Lk : Matrix nx nw ℝ)
    (uTilde : nx → ℝ) (xk : nx → ℝ) (wk : nw → ℝ) : nx → ℝ := Fk *ᵥ xk + Lk *ᵥ wk + uTilde
lemma ekfLinearizedState_def [Fintype nx] [Fintype nw] (Fk : Matrix nx nx ℝ)
    (Lk : Matrix nx nw ℝ) (uTilde : nx → ℝ) :
    ekfLinearizedState Fk Lk uTilde = fun xk wk ↦ Fk *ᵥ xk + Lk *ᵥ wk + uTilde := rfl
@[simp, grind =] lemma ekfLinearizedState_apply [Fintype nx] [Fintype nw] (Fk : Matrix nx nx ℝ)
    (Lk : Matrix nx nw ℝ) (uTilde : nx → ℝ) (xk : nx → ℝ) (wk : nw → ℝ) :
    ekfLinearizedState Fk Lk uTilde xk wk = Fk *ᵥ xk + Lk *ᵥ wk + uTilde := rfl
end StateJacobians

section OutputJacobians
variable {nx nv ny : Type*}
/-- Output Jacobian $H_k = \left.\frac{\partial h_k}{\partial x}\right|_{(\hat{x}_k^-, 0)}$. -/
noncomputable def ekfOutputJacobian [DecidableEq nx]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) : Matrix ny nx ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ hk x 0) xHatMinus (Pi.single j 1) i
lemma ekfOutputJacobian_def [DecidableEq nx]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) : ekfOutputJacobian hk xHatMinus =
      Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ hk x 0) xHatMinus (Pi.single j 1) i := rfl
@[simp, grind =] lemma ekfOutputJacobian_apply [DecidableEq nx]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) (i : ny) (j : nx) :
    ekfOutputJacobian hk xHatMinus i j = fderiv ℝ (fun x ↦ hk x 0) xHatMinus (Pi.single j 1) i :=
  rfl
/-- Measurement noise Jacobian
$M_k = \left.\frac{\partial h_k}{\partial v}\right|_{(\hat{x}_k^-, 0)}$. -/
noncomputable def ekfMeasNoiseJacobian [DecidableEq nv]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) : Matrix ny nv ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ hk xHatMinus v) 0 (Pi.single j 1) i
lemma ekfMeasNoiseJacobian_def [DecidableEq nv]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) :
    ekfMeasNoiseJacobian hk xHatMinus =
      Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ hk xHatMinus v) 0 (Pi.single j 1) i := rfl
@[simp, grind =] lemma ekfMeasNoiseJacobian_apply [DecidableEq nv]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) (i : ny) (j : nv) :
    ekfMeasNoiseJacobian hk xHatMinus i j =
      fderiv ℝ (fun v ↦ hk xHatMinus v) 0 (Pi.single j 1) i := rfl
/-- Linearized measurement map $H_k x_k + M_k v_k$. -/
def ekfLinearizedOutput [Fintype nx] [Fintype nv]
    (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (xk : nx → ℝ) (vk : nv → ℝ) : ny → ℝ :=
  Hk *ᵥ xk + Mk *ᵥ vk
lemma ekfLinearizedOutput_def [Fintype nx] [Fintype nv]
    (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) :
    ekfLinearizedOutput Hk Mk = fun xk vk ↦ Hk *ᵥ xk + Mk *ᵥ vk := rfl
@[simp, grind =] lemma ekfLinearizedOutput_apply [Fintype nx] [Fintype nv]
    (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (xk : nx → ℝ) (vk : nv → ℝ) :
    ekfLinearizedOutput Hk Mk xk vk = Hk *ᵥ xk + Mk *ᵥ vk := rfl
end OutputJacobians

/-- Directional Fréchet derivative representation of `ekfStateJacobian *ᵥ dx`. -/
theorem ekfStateJacobian_mulVec {nx nu nw : Type*} [Fintype nx] [DecidableEq nx]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ)
    (dx : nx → ℝ) : ekfStateJacobian fk xHatPlus uk *ᵥ dx =
      fderiv ℝ (fun x ↦ fk x uk 0) xHatPlus dx :=
  matrix_of_linearMap_mulVec (fderiv ℝ (fun x ↦ fk x uk 0) xHatPlus).toLinearMap dx
/-- Directional Fréchet derivative representation of `ekfProcessJacobian *ᵥ dw`. -/
theorem ekfProcessJacobian_mulVec {nx nu nw : Type*} [Fintype nw] [DecidableEq nw]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ)
    (dw : nw → ℝ) : ekfProcessJacobian fk xHatPlus uk *ᵥ dw =
      fderiv ℝ (fun w ↦ fk xHatPlus uk w) 0 dw :=
  matrix_of_linearMap_mulVec (fderiv ℝ (fun w ↦ fk xHatPlus uk w) 0).toLinearMap dw
/-- Directional Fréchet derivative representation of `ekfOutputJacobian *ᵥ dx`. -/
theorem ekfOutputJacobian_mulVec {nx nv ny : Type*} [Fintype nx] [DecidableEq nx]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) (dx : nx → ℝ) :
    ekfOutputJacobian hk xHatMinus *ᵥ dx = fderiv ℝ (fun x ↦ hk x 0) xHatMinus dx :=
  matrix_of_linearMap_mulVec (fderiv ℝ (fun x ↦ hk x 0) xHatMinus).toLinearMap dx
/-- Directional Fréchet derivative representation of `ekfMeasNoiseJacobian *ᵥ dv`. -/
theorem ekfMeasNoiseJacobian_mulVec {nx nv ny : Type*} [Fintype nv] [DecidableEq nv]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) (dv : nv → ℝ) :
    ekfMeasNoiseJacobian hk xHatMinus *ᵥ dv = fderiv ℝ (fun v ↦ hk xHatMinus v) 0 dv :=
  matrix_of_linearMap_mulVec (fderiv ℝ (fun v ↦ hk xHatMinus v) 0).toLinearMap dv
/-- Centered Taylor form $f_k(\hat{x}_k^+, u_k, 0) + F_k (x_k - \hat{x}_k^+) + L_k w_k$ of
`ekfLinearizedState`. -/
theorem ekfLinearizedState_eq_taylor {nx nu nw : Type*} [Fintype nx] [Fintype nw]
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (Fk : Matrix nx nx ℝ)
    (Lk : Matrix nx nw ℝ) (xHatPlus : nx → ℝ) (uk : nu → ℝ) (xk : nx → ℝ) (wk : nw → ℝ) :
    ekfLinearizedState Fk Lk (ekfEffectiveInput fk Fk xHatPlus uk) xk wk =
      fk xHatPlus uk 0 + Fk *ᵥ (xk - xHatPlus) + Lk *ᵥ wk := by
  rw [ekfLinearizedState_apply, ekfEffectiveInput_apply, Matrix.mulVec_sub]; abel
/-- Joint Fréchet first-order Taylor theorem for $(x, w) \mapsto f_k(x, u_k, w)$ around
$(\hat{x}_k^+, 0)$. -/
theorem isLittleO_ekfLinearizedState {nx nu nw : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nw] [DecidableEq nw]
    {fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)} {xHatPlus : nx → ℝ} {uk : nu → ℝ}
    (hf : DifferentiableAt ℝ (fun p : (nx → ℝ) × (nw → ℝ) ↦ fk p.1 uk p.2) (xHatPlus, 0)) :
    (fun p : (nx → ℝ) × (nw → ℝ) ↦
      fk p.1 uk p.2 -
        ekfLinearizedState (ekfStateJacobian fk xHatPlus uk) (ekfProcessJacobian fk xHatPlus uk)
          (ekfEffectiveInput fk (ekfStateJacobian fk xHatPlus uk) xHatPlus uk) p.1 p.2)
      =o[𝓝 (xHatPlus, 0)] (fun p ↦ p - (xHatPlus, 0)) := by
  refine hf.hasFDerivAt.isLittleO.congr_left fun p ↦ ?_
  have hjoint := fderiv_joint_decomp (g := fun x w ↦ fk x uk w) hf (p.1 - xHatPlus) p.2
  have hp : p - (xHatPlus, (0 : nw → ℝ)) = (p.1 - xHatPlus, p.2) := by ext <;> simp
  rw [hp, hjoint, ← ekfStateJacobian_mulVec, ← ekfProcessJacobian_mulVec,
    ekfLinearizedState_eq_taylor]; abel
/-- Joint Fréchet first-order Taylor theorem for $(x, v) \mapsto h_k(x, v)$ around
$(\hat{x}_k^-, 0)$. -/
theorem isLittleO_ekfLinearizedOutput {nx nv ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nv] [DecidableEq nv] [Fintype ny]
    {hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)} {xHatMinus : nx → ℝ}
    (hh : DifferentiableAt ℝ (fun p : (nx → ℝ) × (nv → ℝ) ↦ hk p.1 p.2) (xHatMinus, 0)) :
    (fun p : (nx → ℝ) × (nv → ℝ) ↦
      hk p.1 p.2 - (hk xHatMinus 0 +
        ekfLinearizedOutput (ekfOutputJacobian hk xHatMinus)
          (ekfMeasNoiseJacobian hk xHatMinus) (p.1 - xHatMinus) p.2))
      =o[𝓝 (xHatMinus, 0)] (fun p ↦ p - (xHatMinus, 0)) := by
  refine hh.hasFDerivAt.isLittleO.congr_left fun p ↦ ?_
  have hjoint := fderiv_joint_decomp hh (p.1 - xHatMinus) p.2
  have hp : p - (xHatMinus, (0 : nv → ℝ)) = (p.1 - xHatMinus, p.2) := by ext <;> simp
  rw [hp, hjoint, ← ekfOutputJacobian_mulVec, ← ekfMeasNoiseJacobian_mulVec,
    ekfLinearizedOutput_apply]; abel
/-- Uncentered output Taylor expansion when $h_k(\hat{x}_k^-, 0) = H_k \hat{x}_k^-$. -/
theorem isLittleO_ekfLinearizedOutput_of_eq_mulVec {nx nv ny : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nv] [DecidableEq nv] [Fintype ny]
    {hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)} {xHatMinus : nx → ℝ}
    (hh : DifferentiableAt ℝ (fun p : (nx → ℝ) × (nv → ℝ) ↦ hk p.1 p.2) (xHatMinus, 0))
    (h0 : hk xHatMinus 0 = ekfOutputJacobian hk xHatMinus *ᵥ xHatMinus) :
    (fun p : (nx → ℝ) × (nv → ℝ) ↦
      hk p.1 p.2 - ekfLinearizedOutput (ekfOutputJacobian hk xHatMinus)
        (ekfMeasNoiseJacobian hk xHatMinus) p.1 p.2)
      =o[𝓝 (xHatMinus, 0)] (fun p ↦ p - (xHatMinus, 0)) := by
  refine (isLittleO_ekfLinearizedOutput hh).congr_left fun p ↦ ?_
  rw [h0, ekfLinearizedOutput_apply, ekfLinearizedOutput_apply, Matrix.mulVec_sub]; abel

section LinearStateJacobians
variable {nx nu nw : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
  (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (L : Matrix nx nw ℝ)
  (xHatPlus : nx → ℝ) (uk : nu → ℝ)
/-- For $f_k(x, u, w) = F x + B u + L w$, `ekfStateJacobian` equals $F$. -/
theorem ekfStateJacobian_of_linear [DecidableEq nx] :
    ekfStateJacobian (fun x u w ↦ F *ᵥ x + B *ᵥ u + L *ᵥ w) xHatPlus uk = F := by
  ext i j; rw [ekfStateJacobian_apply]
  have hfun : (fun x : nx → ℝ ↦ F *ᵥ x + B *ᵥ uk + L *ᵥ (0 : nw → ℝ)) =
      fun x ↦ F *ᵥ x + B *ᵥ uk := by funext x; simp
  rw [hfun, fderiv_mulVec_add_const]; exact congr_fun (Matrix.mulVec_single_one F j) i
/-- For $f_k(x, u, w) = F x + B u + L w$, `ekfProcessJacobian` equals $L$. -/
theorem ekfProcessJacobian_of_linear [DecidableEq nw] :
    ekfProcessJacobian (fun x u w ↦ F *ᵥ x + B *ᵥ u + L *ᵥ w) xHatPlus uk = L := by
  ext i j; rw [ekfProcessJacobian_apply, fderiv_const_add_mulVec]
  exact congr_fun (Matrix.mulVec_single_one L j) i
/-- For $f_k(x, u, w) = F x + B u + L w$, `ekfEffectiveInput` equals $B u_k$. -/
theorem ekfEffectiveInput_of_linear :
    ekfEffectiveInput (fun x u w ↦ F *ᵥ x + B *ᵥ u + L *ᵥ w) F xHatPlus uk = B *ᵥ uk := by
  rw [ekfEffectiveInput_apply, Matrix.mulVec_zero, add_zero]; abel
/-- Exact zero-remainder state linearization on linear state-space transitions. -/
theorem ekfLinearizedState_eq_of_linear [DecidableEq nx] [DecidableEq nw]
    (xk : nx → ℝ) (wk : nw → ℝ) :
    let fk := fun x u w ↦ F *ᵥ x + B *ᵥ u + L *ᵥ w
    ekfLinearizedState (ekfStateJacobian fk xHatPlus uk) (ekfProcessJacobian fk xHatPlus uk)
      (ekfEffectiveInput fk (ekfStateJacobian fk xHatPlus uk) xHatPlus uk) xk wk = fk xk uk wk := by
  dsimp only
  rw [ekfStateJacobian_of_linear, ekfProcessJacobian_of_linear, ekfEffectiveInput_of_linear,
    ekfLinearizedState_apply]; abel
end LinearStateJacobians

section LinearOutputJacobians
variable {nx nv ny : Type*} [Fintype nx] [Fintype nv] [Finite ny]
  (H : Matrix ny nx ℝ) (M : Matrix ny nv ℝ) (xHatMinus : nx → ℝ)
/-- For $h_k(x, v) = H x + M v$, `ekfOutputJacobian` equals $H$. -/
theorem ekfOutputJacobian_of_linear [DecidableEq nx] :
    ekfOutputJacobian (fun x v ↦ H *ᵥ x + M *ᵥ v) xHatMinus = H := by
  ext i j; rw [ekfOutputJacobian_apply, fderiv_mulVec_add_const]
  exact congr_fun (Matrix.mulVec_single_one H j) i
/-- For $h_k(x, v) = H x + M v$, `ekfMeasNoiseJacobian` equals $M$. -/
theorem ekfMeasNoiseJacobian_of_linear [DecidableEq nv] :
    ekfMeasNoiseJacobian (fun x v ↦ H *ᵥ x + M *ᵥ v) xHatMinus = M := by
  ext i j; rw [ekfMeasNoiseJacobian_apply, fderiv_const_add_mulVec]
  exact congr_fun (Matrix.mulVec_single_one M j) i
/-- Exact zero-remainder output linearization for linear output maps $h_k(x, v) = H x + M v$. -/
theorem ekfLinearizedOutput_eq_of_linear [DecidableEq nx] [DecidableEq nv]
    (xk : nx → ℝ) (vk : nv → ℝ) :
    let hk := fun x v ↦ H *ᵥ x + M *ᵥ v
    ekfLinearizedOutput (ekfOutputJacobian hk xHatMinus) (ekfMeasNoiseJacobian hk xHatMinus)
      xk vk = hk xk vk := by
  dsimp only
  rw [ekfOutputJacobian_of_linear, ekfMeasNoiseJacobian_of_linear, ekfLinearizedOutput_apply]
end LinearOutputJacobians

/-- For additive measurement noise $h_k(x, v) = h_0(x) + v$, `ekfMeasNoiseJacobian` is $I$. -/
theorem ekfMeasNoiseJacobian_add_right {nx ny : Type*} [Finite ny] [DecidableEq ny]
    (h₀ : (nx → ℝ) → (ny → ℝ)) (xHatMinus : nx → ℝ) :
    ekfMeasNoiseJacobian (fun x v ↦ h₀ x + v) xHatMinus = 1 := by
  cases nonempty_fintype ny; ext i j; rw [ekfMeasNoiseJacobian_apply]
  have hfun : (fun v : ny → ℝ ↦ h₀ xHatMinus + v) =
      fun v ↦ h₀ xHatMinus + (1 : Matrix ny ny ℝ) *ᵥ v := by funext v; rw [Matrix.one_mulVec]
  rw [hfun, fderiv_const_add_mulVec]
  exact congr_fun (Matrix.mulVec_single_one (1 : Matrix ny ny ℝ) j) i
end FrechetLinearization

/-! ### 3. EKF Prediction, Measurement Update, Sequential Recursion, and Lab Parameters -/

section ExtendedKalmanFilter
section SingleStepEKF
section PredictOps
variable {nx nw : Type*} [Fintype nx] [Fintype nw]
/-- EKF a priori error covariance prediction $P_{k+1}^- = F_k P_k^+ F_k^\top + L_k Q_k L_k^\top$. -/
def ekfPredictCov (Fk : Matrix nx nx ℝ) (Lk : Matrix nx nw ℝ) (Qk : Matrix nw nw ℝ)
    (PkPlus : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  ProbabilityTheory.kalmanTimeUpdateCov Fk Lk Qk PkPlus
lemma ekfPredictCov_def (Fk : Matrix nx nx ℝ) (Lk : Matrix nx nw ℝ) (Qk : Matrix nw nw ℝ)
    (PkPlus : Matrix nx nx ℝ) :
    ekfPredictCov Fk Lk Qk PkPlus = ProbabilityTheory.kalmanTimeUpdateCov Fk Lk Qk PkPlus := rfl
@[simp, grind =] lemma ekfPredictCov_apply (Fk : Matrix nx nx ℝ) (Lk : Matrix nx nw ℝ)
    (Qk : Matrix nw nw ℝ) (PkPlus : Matrix nx nx ℝ) (i j : nx) :
    ekfPredictCov Fk Lk Qk PkPlus i j = (Fk * PkPlus * Fkᵀ + Lk * Qk * Lkᵀ) i j := by
  rw [ekfPredictCov_def, ProbabilityTheory.kalmanTimeUpdateCov_apply]
/-- Matrix expansion $P_{k+1}^- = F_k P_k^+ F_k^\top + L_k Q_k L_k^\top$ of `ekfPredictCov`. -/
theorem ekfPredictCov_eq_add (Fk : Matrix nx nx ℝ) (Lk : Matrix nx nw ℝ) (Qk : Matrix nw nw ℝ)
    (PkPlus : Matrix nx nx ℝ) : ekfPredictCov Fk Lk Qk PkPlus = Fk * PkPlus * Fkᵀ + Lk * Qk * Lkᵀ :=
  ProbabilityTheory.kalmanTimeUpdateCov_def Fk Lk Qk PkPlus
/-- Positive semidefiniteness of `ekfPredictCov` when $P_k^+ \succeq 0$ and $Q_k \succeq 0$. -/
theorem posSemidef_ekfPredictCov (Fk : Matrix nx nx ℝ) (Lk : Matrix nx nw ℝ)
    {Qk : Matrix nw nw ℝ} {PkPlus : Matrix nx nx ℝ} (hP : PkPlus.PosSemidef) (hQ : Qk.PosSemidef) :
    (ekfPredictCov Fk Lk Qk PkPlus).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanTimeUpdateCov Fk Lk hP hQ
end PredictOps

/-- EKF a priori state prediction $\hat{x}_{k+1}^- = f_k(\hat{x}_k^+, u_k, 0)$. -/
def ekfPredictState {nx nu nw : Type*} (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ))
    (xHatPlus : nx → ℝ) (uk : nu → ℝ) : nx → ℝ := fk xHatPlus uk 0
lemma ekfPredictState_def {nx nu nw : Type*} (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) :
    ekfPredictState fk = fun xHatPlus uk ↦ fk xHatPlus uk 0 := rfl
@[simp, grind =] lemma ekfPredictState_apply {nx nu nw : Type*}
    (fk : (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ)) (xHatPlus : nx → ℝ) (uk : nu → ℝ) :
    ekfPredictState fk xHatPlus uk = fk xHatPlus uk 0 := rfl

section EffectiveMeasCovOps
variable {nv ny : Type*} [Fintype nv]
/-- Effective linearized measurement noise covariance $M_k R_k M_k^\top$. -/
def ekfEffectiveMeasCov (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ) : Matrix ny ny ℝ :=
  Mk * Rk * Mkᵀ
lemma ekfEffectiveMeasCov_def (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ) :
    ekfEffectiveMeasCov Mk Rk = Mk * Rk * Mkᵀ := rfl
@[simp, grind =] lemma ekfEffectiveMeasCov_apply (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ)
    (i j : ny) : ekfEffectiveMeasCov Mk Rk i j = (Mk * Rk * Mkᵀ) i j := rfl
/-- Symmetry of `ekfEffectiveMeasCov` for symmetric $R_k$. -/
theorem isSymm_ekfEffectiveMeasCov (Mk : Matrix ny nv ℝ) {Rk : Matrix nv nv ℝ} (hR : Rk.IsSymm) :
    (ekfEffectiveMeasCov Mk Rk).IsSymm := by
  rw [ekfEffectiveMeasCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hR.eq, Matrix.mul_assoc]
/-- Positive semidefiniteness of `ekfEffectiveMeasCov` when $R_k \succeq 0$. -/
theorem posSemidef_ekfEffectiveMeasCov [Finite ny] (Mk : Matrix ny nv ℝ) {Rk : Matrix nv nv ℝ}
    (hR : Rk.PosSemidef) : (ekfEffectiveMeasCov Mk Rk).PosSemidef :=
  hR.mul_mul_conjTranspose_same Mk
/-- Positive definiteness of $M_k R_k M_k^\top$ when $R_k \succ 0$ and `Mk.mulVecLin` is
surjective. -/
theorem posDef_ekfEffectiveMeasCov [Finite ny] {Mk : Matrix ny nv ℝ} {Rk : Matrix nv nv ℝ}
    (hR : Rk.PosDef) (hM : Function.Surjective Mk.mulVecLin) :
    (ekfEffectiveMeasCov Mk Rk).PosDef := by
  cases nonempty_fintype ny
  have hinj : Function.Injective Mkᵀ.mulVec := by
    intro y₁ y₂ hy; obtain ⟨v, hv⟩ := hM (y₁ - y₂)
    have hdiff : Mkᵀ *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
    have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
      calc (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = (y₁ - y₂) ⬝ᵥ (Mk *ᵥ v) := by rw [← hv]; rfl
        _ = (Mkᵀ *ᵥ (y₁ - y₂)) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hdiff, zero_dotProduct]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)
  rw [ekfEffectiveMeasCov_def]; simpa using hR.conjTranspose_mul_mul_same (B := Mkᵀ) hinj
end EffectiveMeasCovOps

/-- For unit noise Jacobian $M_k = I$, `ekfEffectiveMeasCov` reduces to $R_k$. -/
@[simp, grind =] theorem ekfEffectiveMeasCov_one {ny : Type*} [Fintype ny] [DecidableEq ny]
    (Rk : Matrix ny ny ℝ) : ekfEffectiveMeasCov (1 : Matrix ny ny ℝ) Rk = Rk := by
  rw [ekfEffectiveMeasCov_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

section InnovCovOps
variable {nx nv ny : Type*} [Fintype nx] [Fintype nv]
/-- EKF innovation covariance $S_k = H_k P_k^- H_k^\top + M_k R_k M_k^\top$. -/
def ekfInnovCov (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ)
    (PkMinus : Matrix nx nx ℝ) : Matrix ny ny ℝ :=
  ProbabilityTheory.kalmanInnovCov Hk (ekfEffectiveMeasCov Mk Rk) PkMinus
lemma ekfInnovCov_def (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ)
    (PkMinus : Matrix nx nx ℝ) : ekfInnovCov Hk Mk Rk PkMinus =
      ProbabilityTheory.kalmanInnovCov Hk (ekfEffectiveMeasCov Mk Rk) PkMinus := rfl
@[simp, grind =] lemma ekfInnovCov_apply (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ)
    (Rk : Matrix nv nv ℝ) (PkMinus : Matrix nx nx ℝ) (i j : ny) :
    ekfInnovCov Hk Mk Rk PkMinus i j = (Hk * PkMinus * Hkᵀ + Mk * Rk * Mkᵀ) i j := by
  rw [ekfInnovCov_def, ProbabilityTheory.kalmanInnovCov_apply, ekfEffectiveMeasCov_def]
/-- Matrix expansion $S_k = H_k P_k^- H_k^\top + M_k R_k M_k^\top$ of `ekfInnovCov`. -/
theorem ekfInnovCov_eq_add (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ)
    (PkMinus : Matrix nx nx ℝ) :
    ekfInnovCov Hk Mk Rk PkMinus = Hk * PkMinus * Hkᵀ + Mk * Rk * Mkᵀ := by
  rw [ekfInnovCov_def, ProbabilityTheory.kalmanInnovCov_def, ekfEffectiveMeasCov_def]
/-- Positive definiteness of `ekfInnovCov` when $P_k^- \succeq 0$, $R_k \succ 0$, and $M_k$ has
surjective linear action. -/
theorem posDef_ekfInnovCov [Finite ny] (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ}
    {Rk : Matrix nv nv ℝ} {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosSemidef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) : (ekfInnovCov Hk Mk Rk PkMinus).PosDef :=
  ProbabilityTheory.posDef_kalmanInnovCov Hk hP (posDef_ekfEffectiveMeasCov hR hM)
end InnovCovOps

/-- EKF a posteriori state update $\hat{x}_k^+ = \hat{x}_k^- + K_k (y_k - h_k(\hat{x}_k^-, 0))$. -/
def ekfUpdateState {nx nv ny : Type*} [Fintype ny] (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ))
    (Kk : Matrix nx ny ℝ) (xHatMinus : nx → ℝ) (yk : ny → ℝ) : nx → ℝ :=
  xHatMinus + Kk *ᵥ (yk - hk xHatMinus 0)
lemma ekfUpdateState_def {nx nv ny : Type*} [Fintype ny] (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ))
    (Kk : Matrix nx ny ℝ) :
    ekfUpdateState hk Kk = fun xHatMinus yk ↦ xHatMinus + Kk *ᵥ (yk - hk xHatMinus 0) := rfl
@[simp, grind =] lemma ekfUpdateState_apply {nx nv ny : Type*} [Fintype ny]
    (hk : (nx → ℝ) → (nv → ℝ) → (ny → ℝ)) (Kk : Matrix nx ny ℝ)
    (xHatMinus : nx → ℝ) (yk : ny → ℝ) :
    ekfUpdateState hk Kk xHatMinus yk = xHatMinus + Kk *ᵥ (yk - hk xHatMinus 0) := rfl

section GainAndMeasUpdate
variable {nx nv ny : Type*} [Fintype nx] [Fintype nv] [Fintype ny] [DecidableEq ny]
/-- EKF Kalman gain $K_k = P_k^- H_k^\top (H_k P_k^- H_k^\top + M_k R_k M_k^\top)^{-1}$. -/
noncomputable def ekfKalmanGain (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ)
    (Rk : Matrix nv nv ℝ) (PkMinus : Matrix nx nx ℝ) : Matrix nx ny ℝ :=
  ProbabilityTheory.kalmanFilterGain Hk (ekfEffectiveMeasCov Mk Rk) PkMinus
lemma ekfKalmanGain_def (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ)
    (PkMinus : Matrix nx nx ℝ) : ekfKalmanGain Hk Mk Rk PkMinus =
      ProbabilityTheory.kalmanFilterGain Hk (ekfEffectiveMeasCov Mk Rk) PkMinus := rfl
@[simp, grind =] lemma ekfKalmanGain_apply (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ)
    (Rk : Matrix nv nv ℝ) (PkMinus : Matrix nx nx ℝ) (i : nx) (j : ny) :
    ekfKalmanGain Hk Mk Rk PkMinus i j =
      (PkMinus * Hkᵀ * (Hk * PkMinus * Hkᵀ + Mk * Rk * Mkᵀ)⁻¹) i j := by
  rw [ekfKalmanGain_def, ProbabilityTheory.kalmanFilterGain_apply, ekfEffectiveMeasCov_def]
/-- Explicit matrix inverse formula for `ekfKalmanGain`. -/
theorem ekfKalmanGain_eq_mul_inv (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ)
    (Rk : Matrix nv nv ℝ) (PkMinus : Matrix nx nx ℝ) : ekfKalmanGain Hk Mk Rk PkMinus =
      PkMinus * Hkᵀ * (Hk * PkMinus * Hkᵀ + Mk * Rk * Mkᵀ)⁻¹ := by
  rw [ekfKalmanGain_def, ProbabilityTheory.kalmanFilterGain_def, ekfEffectiveMeasCov_def]
/-- Nonsingularity (`IsUnit`) of `ekfInnovCov` when $P_k^- \succeq 0$, $R_k \succ 0$, and $M_k$ has
surjective linear action. -/
theorem isUnit_ekfInnovCov (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ} {Rk : Matrix nv nv ℝ}
    {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosSemidef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) : IsUnit (ekfInnovCov Hk Mk Rk PkMinus) :=
  ProbabilityTheory.isUnit_kalmanInnovCov Hk hP (posDef_ekfEffectiveMeasCov hR hM)

variable [DecidableEq nx]
/-- EKF a posteriori error covariance update $P_k^+ = (I - K_k H_k) P_k^-$. -/
noncomputable def ekfUpdateCov (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ)
    (Rk : Matrix nv nv ℝ) (PkMinus : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov Hk (ekfEffectiveMeasCov Mk Rk) PkMinus
lemma ekfUpdateCov_def (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ)
    (PkMinus : Matrix nx nx ℝ) : ekfUpdateCov Hk Mk Rk PkMinus =
      ProbabilityTheory.kalmanMeasUpdateCov Hk (ekfEffectiveMeasCov Mk Rk) PkMinus := rfl
@[simp, grind =] lemma ekfUpdateCov_apply (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ)
    (Rk : Matrix nv nv ℝ) (PkMinus : Matrix nx nx ℝ) (i j : nx) :
    ekfUpdateCov Hk Mk Rk PkMinus i j =
      (((1 : Matrix nx nx ℝ) - ekfKalmanGain Hk Mk Rk PkMinus * Hk) * PkMinus) i j := by
  rw [ekfUpdateCov_def, ekfKalmanGain_def, ProbabilityTheory.kalmanMeasUpdateCov_apply]
/-- Subtraction form $P_k^+ = P_k^- - K_k H_k P_k^-$ of the EKF covariance measurement update. -/
theorem ekfUpdateCov_eq_sub (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ) (Rk : Matrix nv nv ℝ)
    (PkMinus : Matrix nx nx ℝ) :
    ekfUpdateCov Hk Mk Rk PkMinus = PkMinus - ekfKalmanGain Hk Mk Rk PkMinus * Hk * PkMinus :=
  ProbabilityTheory.kalmanMeasUpdateCov_eq_sub Hk (ekfEffectiveMeasCov Mk Rk) PkMinus
/-- Joseph completion-of-squares identity for an arbitrary candidate gain $L$. -/
theorem ekf_joseph_completion_of_squares_of_isUnit (Hk : Matrix ny nx ℝ) (Mk : Matrix ny nv ℝ)
    {Rk : Matrix nv nv ℝ} {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.IsSymm) (hR : Rk.IsSymm)
    (hS : IsUnit (ekfInnovCov Hk Mk Rk PkMinus)) (L : Matrix nx ny ℝ) :
    (1 - L * Hk) * PkMinus * (1 - L * Hk)ᵀ + L * ekfEffectiveMeasCov Mk Rk * Lᵀ =
      ekfUpdateCov Hk Mk Rk PkMinus +
        (L - ekfKalmanGain Hk Mk Rk PkMinus) * ekfInnovCov Hk Mk Rk PkMinus *
          (L - ekfKalmanGain Hk Mk Rk PkMinus)ᵀ :=
  ProbabilityTheory.joseph_completion_of_squares_of_isUnit Hk hP
    (isSymm_ekfEffectiveMeasCov Mk hR) hS L
/-- Joseph stabilized covariance update identity
$P_k^+ = (I - K_k H_k) P_k^- (I - K_k H_k)^\top + (K_k M_k) R_k (K_k M_k)^\top$. -/
theorem ekfUpdateCov_eq_joseph (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ} {Rk : Matrix nv nv ℝ}
    {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosSemidef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) :
    ekfUpdateCov Hk Mk Rk PkMinus =
      (1 - ekfKalmanGain Hk Mk Rk PkMinus * Hk) * PkMinus *
          (1 - ekfKalmanGain Hk Mk Rk PkMinus * Hk)ᵀ +
        (ekfKalmanGain Hk Mk Rk PkMinus * Mk) * Rk *
          (ekfKalmanGain Hk Mk Rk PkMinus * Mk)ᵀ := by
  have hJos := ekf_joseph_completion_of_squares_of_isUnit Hk Mk hP.isHermitian.isSymm
    hR.isHermitian.isSymm (isUnit_ekfInnovCov Hk hP hR hM) (ekfKalmanGain Hk Mk Rk PkMinus)
  rw [sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hJos
  rw [← hJos, ekfEffectiveMeasCov_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
/-- Positive semidefiniteness of `ekfUpdateCov` when $P_k^- \succeq 0$, $R_k \succ 0$, and $M_k$
has surjective linear action. -/
theorem posSemidef_ekfUpdateCov (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ} {Rk : Matrix nv nv ℝ}
    {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosSemidef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) : (ekfUpdateCov Hk Mk Rk PkMinus).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanMeasUpdateCov Hk hP (posDef_ekfEffectiveMeasCov hR hM)
/-- Strict positive definiteness of `ekfUpdateCov` when $P_k^- \succ 0$, $R_k \succ 0$, and $M_k$
has surjective linear action. -/
theorem posDef_ekfUpdateCov_of_posDef (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ}
    {Rk : Matrix nv nv ℝ} {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosDef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) : (ekfUpdateCov Hk Mk Rk PkMinus).PosDef :=
  ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef Hk hP (posDef_ekfEffectiveMeasCov hR hM)
/-- Sherman–Morrison–Woodbury precision identity
$P_k^+ = \bigl((P_k^-)^{-1} + H_k^\top (M_k R_k M_k^\top)^{-1} H_k\bigr)^{-1}$. -/
theorem ekfUpdateCov_eq_inv_precision (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ}
    {Rk : Matrix nv nv ℝ} {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosDef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) : ekfUpdateCov Hk Mk Rk PkMinus =
      (PkMinus⁻¹ + Hkᵀ * (ekfEffectiveMeasCov Mk Rk)⁻¹ * Hk)⁻¹ :=
  ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision Hk hP (posDef_ekfEffectiveMeasCov hR hM)
/-- Additive posterior precision identity
$(P_k^+)^{-1} = (P_k^-)^{-1} + H_k^\top (M_k R_k M_k^\top)^{-1} H_k$. -/
theorem inv_ekfUpdateCov_eq_precision (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ}
    {Rk : Matrix nv nv ℝ} {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosDef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) : (ekfUpdateCov Hk Mk Rk PkMinus)⁻¹ =
      PkMinus⁻¹ + Hkᵀ * (ekfEffectiveMeasCov Mk Rk)⁻¹ * Hk :=
  ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision Hk hP (posDef_ekfEffectiveMeasCov hR hM)
/-- Posterior information-form gain formula $K_k = P_k^+ H_k^\top (M_k R_k M_k^\top)^{-1}$. -/
theorem ekfKalmanGain_eq_updateCov_mul_inv (Hk : Matrix ny nx ℝ) {Mk : Matrix ny nv ℝ}
    {Rk : Matrix nv nv ℝ} {PkMinus : Matrix nx nx ℝ} (hP : PkMinus.PosSemidef) (hR : Rk.PosDef)
    (hM : Function.Surjective Mk.mulVecLin) : ekfKalmanGain Hk Mk Rk PkMinus =
      ekfUpdateCov Hk Mk Rk PkMinus * Hkᵀ * (ekfEffectiveMeasCov Mk Rk)⁻¹ :=
  ProbabilityTheory.kalmanFilterGain_eq_mul_inv Hk hP (posDef_ekfEffectiveMeasCov hR hM)
end GainAndMeasUpdate
end SingleStepEKF

section SequentialEKF
variable {nx nu nw nv ny : Type*}
  [Fintype nx] [DecidableEq nx] [Fintype nw] [DecidableEq nw]
  [Fintype nv] [DecidableEq nv] [Fintype ny] [DecidableEq ny]

section SeqDefs
variable (f : ℕ → (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ))
  (h : ℕ → (nx → ℝ) → (nv → ℝ) → (ny → ℝ))
  (Q : ℕ → Matrix nw nw ℝ) (R : ℕ → Matrix nv nv ℝ)
  (xHat₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (u : ℕ → nu → ℝ) (y : ℕ → ny → ℝ)
/-- Sequential EKF recursion producing $(\hat{x}_k^+, P_k^+)$ across $k \in \mathbb{N}$. -/
noncomputable def ekfRecursion : ℕ → (nx → ℝ) × Matrix nx nx ℝ
  | 0 => (xHat₀, P₀)
  | k + 1 =>
      let prev := ekfRecursion k; let xMinus := ekfPredictState (f k) prev.1 (u k)
      let PMinus := ekfPredictCov (ekfStateJacobian (f k) prev.1 (u k))
        (ekfProcessJacobian (f k) prev.1 (u k)) (Q k) prev.2
      let Hk := ekfOutputJacobian (h k) xMinus; let Mk := ekfMeasNoiseJacobian (h k) xMinus
      (ekfUpdateState (h k) (ekfKalmanGain Hk Mk (R k) PMinus) xMinus (y k),
        ekfUpdateCov Hk Mk (R k) PMinus)
lemma ekfRecursion_def : ekfRecursion f h Q R xHat₀ P₀ u y = Nat.rec (xHat₀, P₀) fun k prev ↦
    let xMinus := ekfPredictState (f k) prev.1 (u k)
    let PMinus := ekfPredictCov (ekfStateJacobian (f k) prev.1 (u k))
      (ekfProcessJacobian (f k) prev.1 (u k)) (Q k) prev.2
    let Hk := ekfOutputJacobian (h k) xMinus; let Mk := ekfMeasNoiseJacobian (h k) xMinus
    (ekfUpdateState (h k) (ekfKalmanGain Hk Mk (R k) PMinus) xMinus (y k),
      ekfUpdateCov Hk Mk (R k) PMinus) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ekfRecursion, ih]
@[simp, grind =] lemma ekfRecursion_zero : ekfRecursion f h Q R xHat₀ P₀ u y 0 = (xHat₀, P₀) := rfl
@[simp, grind =] lemma ekfRecursion_succ (k : ℕ) :
    ekfRecursion f h Q R xHat₀ P₀ u y (k + 1) =
      let prev := ekfRecursion f h Q R xHat₀ P₀ u y k
      let xMinus := ekfPredictState (f k) prev.1 (u k)
      let PMinus := ekfPredictCov (ekfStateJacobian (f k) prev.1 (u k))
        (ekfProcessJacobian (f k) prev.1 (u k)) (Q k) prev.2
      let Hk := ekfOutputJacobian (h k) xMinus; let Mk := ekfMeasNoiseJacobian (h k) xMinus
      (ekfUpdateState (h k) (ekfKalmanGain Hk Mk (R k) PMinus) xMinus (y k),
        ekfUpdateCov Hk Mk (R k) PMinus) := rfl
/-- One-step-ahead a priori state estimate $\hat{x}_{k+1}^-$ along `ekfRecursion`. -/
noncomputable def ekfSeqPredictState (k : ℕ) : nx → ℝ :=
  ekfPredictState (f k) (ekfRecursion f h Q R xHat₀ P₀ u y k).1 (u k)
lemma ekfSeqPredictState_def : ekfSeqPredictState f h Q R xHat₀ P₀ u y =
    fun k ↦ ekfPredictState (f k) (ekfRecursion f h Q R xHat₀ P₀ u y k).1 (u k) := rfl
@[simp, grind =] lemma ekfSeqPredictState_apply (k : ℕ) :
    ekfSeqPredictState f h Q R xHat₀ P₀ u y k =
      ekfPredictState (f k) (ekfRecursion f h Q R xHat₀ P₀ u y k).1 (u k) := rfl
/-- One-step-ahead a priori error covariance $P_{k+1}^-$ along `ekfRecursion`. -/
noncomputable def ekfSeqPredictCov (k : ℕ) : Matrix nx nx ℝ :=
  let prev := ekfRecursion f h Q R xHat₀ P₀ u y k
  ekfPredictCov (ekfStateJacobian (f k) prev.1 (u k))
    (ekfProcessJacobian (f k) prev.1 (u k)) (Q k) prev.2
lemma ekfSeqPredictCov_def : ekfSeqPredictCov f h Q R xHat₀ P₀ u y = fun k ↦
    let prev := ekfRecursion f h Q R xHat₀ P₀ u y k
    ekfPredictCov (ekfStateJacobian (f k) prev.1 (u k))
      (ekfProcessJacobian (f k) prev.1 (u k)) (Q k) prev.2 := rfl
@[simp, grind =] lemma ekfSeqPredictCov_apply (k : ℕ) :
    ekfSeqPredictCov f h Q R xHat₀ P₀ u y k =
      let prev := ekfRecursion f h Q R xHat₀ P₀ u y k
      ekfPredictCov (ekfStateJacobian (f k) prev.1 (u k))
        (ekfProcessJacobian (f k) prev.1 (u k)) (Q k) prev.2 := rfl
/-- Innovation covariance sequence $S_k = H_k P_{k+1}^- H_k^\top + M_k R_k M_k^\top$. -/
noncomputable def ekfSeqInnovCov (k : ℕ) : Matrix ny ny ℝ :=
  let xMinus := ekfSeqPredictState f h Q R xHat₀ P₀ u y k
  let PMinus := ekfSeqPredictCov f h Q R xHat₀ P₀ u y k
  ekfInnovCov (ekfOutputJacobian (h k) xMinus) (ekfMeasNoiseJacobian (h k) xMinus) (R k) PMinus
lemma ekfSeqInnovCov_def : ekfSeqInnovCov f h Q R xHat₀ P₀ u y = fun k ↦
    let xMinus := ekfSeqPredictState f h Q R xHat₀ P₀ u y k
    let PMinus := ekfSeqPredictCov f h Q R xHat₀ P₀ u y k
    ekfInnovCov (ekfOutputJacobian (h k) xMinus) (ekfMeasNoiseJacobian (h k) xMinus)
      (R k) PMinus := rfl
@[simp, grind =] lemma ekfSeqInnovCov_apply (k : ℕ) :
    ekfSeqInnovCov f h Q R xHat₀ P₀ u y k =
      let xMinus := ekfSeqPredictState f h Q R xHat₀ P₀ u y k
      let PMinus := ekfSeqPredictCov f h Q R xHat₀ P₀ u y k
      ekfInnovCov (ekfOutputJacobian (h k) xMinus) (ekfMeasNoiseJacobian (h k) xMinus)
        (R k) PMinus := rfl
end SeqDefs

section SeqPositivity
variable (f : ℕ → (nx → ℝ) → (nu → ℝ) → (nw → ℝ) → (nx → ℝ))
  {h : ℕ → (nx → ℝ) → (nv → ℝ) → (ny → ℝ)} {Q : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nv nv ℝ}
  (xHat₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (u : ℕ → nu → ℝ) (y : ℕ → ny → ℝ)
/-- Inductive positive semidefiniteness of $P_k^+$ across all $k \in \mathbb{N}$. -/
theorem posSemidef_ekfRecursion_snd (hP₀ : P₀.PosSemidef) (hQ : ∀ k, (Q k).PosSemidef)
    (hR : ∀ k, (R k).PosDef)
    (hM : ∀ k x, Function.Surjective (ekfMeasNoiseJacobian (h k) x).mulVecLin) (k : ℕ) :
    (ekfRecursion f h Q R xHat₀ P₀ u y k).2.PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih =>
    rw [ekfRecursion_succ]
    exact posSemidef_ekfUpdateCov _ (posSemidef_ekfPredictCov _ _ ih (hQ k)) (hR k) (hM k _)
/-- Inductive positive semidefiniteness of $P_{k+1}^-$ across all $k \in \mathbb{N}$. -/
theorem posSemidef_ekfSeqPredictCov (hP₀ : P₀.PosSemidef) (hQ : ∀ k, (Q k).PosSemidef)
    (hR : ∀ k, (R k).PosDef)
    (hM : ∀ k x, Function.Surjective (ekfMeasNoiseJacobian (h k) x).mulVecLin) (k : ℕ) :
    (ekfSeqPredictCov f h Q R xHat₀ P₀ u y k).PosSemidef := by
  rw [ekfSeqPredictCov_apply]
  exact posSemidef_ekfPredictCov _ _
    (posSemidef_ekfRecursion_snd f xHat₀ u y hP₀ hQ hR hM k) (hQ k)
/-- Strict positive definiteness of EKF innovation covariance $S_k$ for all $k \in \mathbb{N}$. -/
theorem posDef_ekfSeqInnovCov (hP₀ : P₀.PosSemidef) (hQ : ∀ k, (Q k).PosSemidef)
    (hR : ∀ k, (R k).PosDef)
    (hM : ∀ k x, Function.Surjective (ekfMeasNoiseJacobian (h k) x).mulVecLin) (k : ℕ) :
    (ekfSeqInnovCov f h Q R xHat₀ P₀ u y k).PosDef := by
  rw [ekfSeqInnovCov_apply]
  exact posDef_ekfInnovCov _
    (posSemidef_ekfSeqPredictCov f xHat₀ u y hP₀ hQ hR hM k) (hR k) (hM k _)
/-- Invertibility (`IsUnit`) of EKF innovation covariance $S_k$ for all $k \in \mathbb{N}$. -/
theorem isUnit_ekfSeqInnovCov (hP₀ : P₀.PosSemidef) (hQ : ∀ k, (Q k).PosSemidef)
    (hR : ∀ k, (R k).PosDef)
    (hM : ∀ k x, Function.Surjective (ekfMeasNoiseJacobian (h k) x).mulVecLin) (k : ℕ) :
    IsUnit (ekfSeqInnovCov f h Q R xHat₀ P₀ u y k) :=
  (posDef_ekfSeqInnovCov f xHat₀ u y hP₀ hQ hR hM k).isUnit
end SeqPositivity
end SequentialEKF

section LinearKalmanReduction
variable {nx nu nw nv ny : Type*}
  [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype nw] [DecidableEq nw]
  [Fintype nv] [DecidableEq nv] [Fintype ny] [DecidableEq ny]
  (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (L : ℕ → Matrix nx nw ℝ)
  (H : ℕ → Matrix ny nx ℝ) (M : ℕ → Matrix ny nv ℝ)
  (Q : ℕ → Matrix nw nw ℝ) (R : ℕ → Matrix nv nv ℝ)
  (xHat₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (u : ℕ → nu → ℝ) (y : ℕ → ny → ℝ)
/-- Exact covariance reduction of `ekfRecursion` to `ProbabilityTheory.filteredCov` on linear
systems. -/
theorem ekfRecursion_snd_eq_filteredCov_of_linear (k : ℕ) :
    (ekfRecursion (fun j x uj wj ↦ F j *ᵥ x + B j *ᵥ uj + L j *ᵥ wj)
        (fun j x vj ↦ H j *ᵥ x + M j *ᵥ vj) Q R xHat₀ P₀ u y k).2 =
      ProbabilityTheory.filteredCov P₀ F L Q H
        (fun j ↦ ekfEffectiveMeasCov (M j) (R j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ekfRecursion_succ, ProbabilityTheory.filteredCov_succ, ProbabilityTheory.predictedCov_apply]
    dsimp only
    rw [ekfStateJacobian_of_linear, ekfProcessJacobian_of_linear, ekfOutputJacobian_of_linear,
      ekfMeasNoiseJacobian_of_linear, ih, ekfUpdateCov_def, ekfPredictCov_def]
/-- Exact state-estimate reduction of `ekfRecursion` to `ProbabilityTheory.filteredState` on linear
systems. -/
theorem ekfRecursion_fst_eq_filteredState_of_linear (k : ℕ) :
    (ekfRecursion (fun j x uj wj ↦ F j *ᵥ x + B j *ᵥ uj + L j *ᵥ wj)
        (fun j x vj ↦ H j *ᵥ x + M j *ᵥ vj) Q R xHat₀ P₀ u y k).1 =
      ProbabilityTheory.filteredState xHat₀ P₀ F B u L Q H
        (fun j ↦ ekfEffectiveMeasCov (M j) (R j)) y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcov := ekfRecursion_snd_eq_filteredCov_of_linear F B L H M Q R xHat₀ P₀ u y k
    rw [ekfRecursion_succ, ProbabilityTheory.filteredState_succ,
      ProbabilityTheory.seqInnovation_apply, ProbabilityTheory.predictedState_apply,
      ProbabilityTheory.seqKalmanGain_def]
    dsimp only
    rw [ProbabilityTheory.predictedCov_apply, ekfStateJacobian_of_linear,
      ekfProcessJacobian_of_linear, ekfOutputJacobian_of_linear, ekfMeasNoiseJacobian_of_linear,
      ekfUpdateState_apply, ekfPredictState_apply, ekfKalmanGain_def, ekfPredictCov_def, ih, hcov]
    simp only [Matrix.mulVec_zero, add_zero]
/-- Combined pair reduction of `ekfRecursion` on linear systems to
`(ProbabilityTheory.filteredState, ProbabilityTheory.filteredCov)`. -/
theorem ekfRecursion_eq_of_linear (k : ℕ) :
    ekfRecursion (fun j x uj wj ↦ F j *ᵥ x + B j *ᵥ uj + L j *ᵥ wj)
        (fun j x vj ↦ H j *ᵥ x + M j *ᵥ vj) Q R xHat₀ P₀ u y k =
      (ProbabilityTheory.filteredState xHat₀ P₀ F B u L Q H
          (fun j ↦ ekfEffectiveMeasCov (M j) (R j)) y k,
        ProbabilityTheory.filteredCov P₀ F L Q H
          (fun j ↦ ekfEffectiveMeasCov (M j) (R j)) k) :=
  Prod.ext (ekfRecursion_fst_eq_filteredState_of_linear F B L H M Q R xHat₀ P₀ u y k)
    (ekfRecursion_snd_eq_filteredCov_of_linear F B L H M Q R xHat₀ P₀ u y k)
end LinearKalmanReduction

/-! ### 4. Experimental Section 4.2 EKF Covariance Parameters -/

section LabParameters
/-- Experimental initial error covariance $P = \mathrm{diag}(0.00165, 0.01, 0.1)$. -/
noncomputable def labInitCovP : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0.00165, 0.01, 0.1]
lemma labInitCovP_def : labInitCovP = Matrix.diagonal ![0.00165, 0.01, 0.1] := rfl
@[simp, grind =] lemma labInitCovP_apply (i j : Fin 3) :
    labInitCovP i j = Matrix.diagonal (![0.00165, 0.01, 0.1] : Fin 3 → ℝ) i j := rfl
/-- Experimental process noise covariance $Q = \mathrm{diag}(0, 0.01, 0.1)$. -/
noncomputable def labProcessCovQ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0.01, 0.1]
lemma labProcessCovQ_def : labProcessCovQ = Matrix.diagonal ![0, 0.01, 0.1] := rfl
@[simp, grind =] lemma labProcessCovQ_apply (i j : Fin 3) :
    labProcessCovQ i j = Matrix.diagonal (![0, 0.01, 0.1] : Fin 3 → ℝ) i j := rfl
/-- Experimental scalar measurement noise variance $R = \mathrm{diag}(0.001)$. -/
noncomputable def labMeasCovR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![0.001]
lemma labMeasCovR_def : labMeasCovR = Matrix.diagonal ![0.001] := rfl
@[simp, grind =] lemma labMeasCovR_apply (i j : Fin 1) :
    labMeasCovR i j = Matrix.diagonal (![0.001] : Fin 1 → ℝ) i j := rfl
/-- Strict positive definiteness of the initial error covariance `labInitCovP`. -/
theorem posDef_labInitCovP : labInitCovP.PosDef := by
  rw [labInitCovP_def, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
/-- Positive semidefiniteness of the degenerate process noise covariance `labProcessCovQ`. -/
theorem posSemidef_labProcessCovQ : labProcessCovQ.PosSemidef := by
  rw [labProcessCovQ_def, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
/-- `labProcessCovQ` is not strictly positive definite because its first diagonal entry vanishes. -/
theorem not_posDef_labProcessCovQ : ¬ labProcessCovQ.PosDef := by
  rw [labProcessCovQ_def, Matrix.posDef_diagonal_iff]; intro h; have h0 := h 0; norm_num at h0
/-- Strict positive definiteness of the measurement noise covariance `labMeasCovR`. -/
theorem posDef_labMeasCovR : labMeasCovR.PosDef := by
  rw [labMeasCovR_def, Matrix.posDef_diagonal_iff]; intro i; fin_cases i; norm_num
/-- Pendulum angle measurement map $y_k = \varphi_1 + v_k$ on $\mathbb{R}^3$. -/
def labAngleOutput (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) : Fin 1 → ℝ := (fun _ ↦ x 0) + v
lemma labAngleOutput_def :
    labAngleOutput = fun (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) ↦ (fun _ ↦ x 0) + v := rfl
@[simp, grind =] lemma labAngleOutput_apply (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) :
    labAngleOutput x v = (fun _ ↦ x 0) + v := rfl
/-- Along any discrete-time state transition `f` on `Fin 3 → ℝ` observed through
`Papers.arxiv_2204_12269.labAngleOutput` with covariances
`Papers.arxiv_2204_12269.labInitCovP`, `Papers.arxiv_2204_12269.labProcessCovQ`, and
`Papers.arxiv_2204_12269.labMeasCovR`, the posterior covariance of
`Papers.arxiv_2204_12269.ekfRecursion` is positive semidefinite at every step `k : ℕ`. -/
theorem posSemidef_ekfRecursion_labCov {nu : Type*}
    (f : ℕ → (Fin 3 → ℝ) → (nu → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (xHat₀ : Fin 3 → ℝ) (u : ℕ → nu → ℝ) (y : ℕ → Fin 1 → ℝ) (k : ℕ) :
    (ekfRecursion f (fun _ ↦ labAngleOutput) (fun _ ↦ labProcessCovQ) (fun _ ↦ labMeasCovR)
        xHat₀ labInitCovP u y k).2.PosSemidef := by
  refine posSemidef_ekfRecursion_snd f xHat₀ u y posDef_labInitCovP.posSemidef
    (fun _ ↦ posSemidef_labProcessCovQ) (fun _ ↦ posDef_labMeasCovR) (fun _ x ↦ ?_) k
  rw [labAngleOutput_def, ekfMeasNoiseJacobian_add_right]; exact fun z ↦ ⟨z, Matrix.one_mulVec z⟩
/-- Along any discrete-time state transition `f` on `Fin 3 → ℝ` observed through
`Papers.arxiv_2204_12269.labAngleOutput` with covariances
`Papers.arxiv_2204_12269.labInitCovP`, `Papers.arxiv_2204_12269.labProcessCovQ`, and
`Papers.arxiv_2204_12269.labMeasCovR`, the innovation covariance
`Papers.arxiv_2204_12269.ekfSeqInnovCov` is invertible (`IsUnit`) at every step `k : ℕ`. -/
theorem isUnit_ekfSeqInnovCov_labCov {nu : Type*}
    (f : ℕ → (Fin 3 → ℝ) → (nu → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (xHat₀ : Fin 3 → ℝ) (u : ℕ → nu → ℝ) (y : ℕ → Fin 1 → ℝ) (k : ℕ) :
    IsUnit (ekfSeqInnovCov f (fun _ ↦ labAngleOutput) (fun _ ↦ labProcessCovQ)
      (fun _ ↦ labMeasCovR) xHat₀ labInitCovP u y k) := by
  refine isUnit_ekfSeqInnovCov f xHat₀ u y posDef_labInitCovP.posSemidef
    (fun _ ↦ posSemidef_labProcessCovQ) (fun _ ↦ posDef_labMeasCovR) (fun _ x ↦ ?_) k
  rw [labAngleOutput_def, ekfMeasNoiseJacobian_add_right]; exact fun z ↦ ⟨z, Matrix.one_mulVec z⟩

/-- Non-degenerate non-equilibrium laboratory EKF witness: starting from distinct initial state
and mismatched estimate (`![0, 0, 0]` vs `![-Real.pi / 10, 1, 1]`), for every step `k : ℕ`,
`ekfRecursion` maintains `PosSemidef` posterior covariance and `IsUnit` innovation covariance
while performing a nontrivial measurement update (`(ekfRecursion ... 1).1 ≠ ...`). -/
theorem exists_nonEquilibrium_ekfRecursion_labCov_witness :
    ∃ (xHat₀ : Fin 3 → ℝ) (y : ℕ → Fin 1 → ℝ),
      xHat₀ ≠ 0 ∧
      (ekfRecursion (fun (_ : ℕ) (x : Fin 3 → ℝ) (_ : Fin 1 → ℝ) (w : Fin 3 → ℝ) ↦
          ![x 1, -x 0, 0] + w)
        (fun _ ↦ labAngleOutput) (fun _ ↦ labProcessCovQ) (fun _ ↦ labMeasCovR)
        xHat₀ labInitCovP (fun _ _ ↦ 0) y 1).1 ≠ 0 ∧
      (∀ k : ℕ, (ekfRecursion (fun (_ : ℕ) (x : Fin 3 → ℝ) (_ : Fin 1 → ℝ) (w : Fin 3 → ℝ) ↦
          ![x 1, -x 0, 0] + w)
        (fun _ ↦ labAngleOutput) (fun _ ↦ labProcessCovQ) (fun _ ↦ labMeasCovR)
        xHat₀ labInitCovP (fun _ _ ↦ 0) y k).2.PosSemidef) ∧
      (∀ k : ℕ, IsUnit (ekfSeqInnovCov
        (fun (_ : ℕ) (x : Fin 3 → ℝ) (_ : Fin 1 → ℝ) (w : Fin 3 → ℝ) ↦ ![x 1, -x 0, 0] + w)
        (fun _ ↦ labAngleOutput) (fun _ ↦ labProcessCovQ) (fun _ ↦ labMeasCovR)
        xHat₀ labInitCovP (fun _ _ ↦ 0) y k)) := by
  let xHat₀ : Fin 3 → ℝ := ![-Real.pi / 10, 1, 1]
  let y : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  refine ⟨xHat₀, y, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 1
    norm_num [xHat₀] at h1
  · intro h1
    have h2 := congrFun h1 1
    let F₀ : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
    let H₀ : Matrix (Fin 1) (Fin 3) ℝ := ![![1, 0, 0]]
    have hf_lin :
        (fun (x : Fin 3 → ℝ) (_ : Fin 1 → ℝ) (w : Fin 3 → ℝ) ↦ ![x 1, -x 0, 0] + w) =
          fun x u w ↦ F₀ *ᵥ x + (0 : Matrix (Fin 3) (Fin 1) ℝ) *ᵥ u +
            (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w := by
      funext x u w
      ext i
      fin_cases i <;>
        simp [F₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hh_lin : labAngleOutput =
        fun x v ↦ H₀ *ᵥ x + (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v := by
      funext x v
      ext i
      fin_cases i
      simp [labAngleOutput_apply, H₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hF (u₀ : Fin 1 → ℝ) : ekfStateJacobian
        (fun (x : Fin 3 → ℝ) (_ : Fin 1 → ℝ) (w : Fin 3 → ℝ) ↦ ![x 1, -x 0, 0] + w)
        xHat₀ u₀ = F₀ := by
      rw [hf_lin, ekfStateJacobian_of_linear]
    have hL (u₀ : Fin 1 → ℝ) : ekfProcessJacobian
        (fun (x : Fin 3 → ℝ) (_ : Fin 1 → ℝ) (w : Fin 3 → ℝ) ↦ ![x 1, -x 0, 0] + w)
        xHat₀ u₀ = 1 := by
      rw [hf_lin, ekfProcessJacobian_of_linear]
    have hH (xMinus : Fin 3 → ℝ) : ekfOutputJacobian labAngleOutput xMinus = H₀ := by
      rw [hh_lin, ekfOutputJacobian_of_linear]
    have hM (xMinus : Fin 3 → ℝ) : ekfMeasNoiseJacobian labAngleOutput xMinus = 1 := by
      rw [hh_lin, ekfMeasNoiseJacobian_of_linear]
    have hP10 : ekfPredictCov F₀ (1 : Matrix (Fin 3) (Fin 3) ℝ) labProcessCovQ
        labInitCovP 1 0 = 0 := by
      rw [ekfPredictCov_apply, Matrix.add_apply, Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
        labInitCovP_apply, labProcessCovQ_apply, Matrix.diagonal_apply]
      simp [F₀]
    have hK10 : ekfKalmanGain H₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) labMeasCovR
        (ekfPredictCov F₀ (1 : Matrix (Fin 3) (Fin 3) ℝ) labProcessCovQ labInitCovP)
        1 0 = 0 := by
      rw [ekfKalmanGain_apply, Matrix.mul_apply, Fin.sum_univ_one]
      have hPH : (ekfPredictCov F₀ (1 : Matrix (Fin 3) (Fin 3) ℝ) labProcessCovQ labInitCovP *
          H₀ᵀ) 1 0 = 0 := by
        have hH1 : H₀ᵀ 1 0 = 0 := by rw [Matrix.transpose_apply]; simp [H₀]
        have hH2 : H₀ᵀ 2 0 = 0 := by rw [Matrix.transpose_apply]; simp [H₀]
        rw [Matrix.mul_apply, Fin.sum_univ_three, hP10, hH1, hH2, zero_mul, mul_zero, mul_zero,
          add_zero, add_zero]
      rw [hPH, zero_mul]
    rw [ekfRecursion_succ, ekfRecursion_zero] at h2
    dsimp only at h2
    rw [hF, hL, hH, hM, ekfUpdateState_apply, Pi.add_apply, ekfPredictState_apply] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hK10, zero_mul, add_zero,
      Pi.add_apply, Pi.zero_apply] at h2
    simp [xHat₀] at h2
  · exact fun k ↦ posSemidef_ekfRecursion_labCov _ xHat₀ (fun _ _ ↦ 0) y k
  · exact fun k ↦ isUnit_ekfSeqInnovCov_labCov _ xHat₀ (fun _ _ ↦ 0) y k
end LabParameters
end ExtendedKalmanFilter
end Papers.arxiv_2204_12269
