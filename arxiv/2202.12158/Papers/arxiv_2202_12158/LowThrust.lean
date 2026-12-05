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

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Thrust Planar Two-Body Trajectory Design Benchmark

This module formalizes the planar two-body low-thrust Earth–Mars transfer trajectory optimization
benchmark from Section 5 of Ozaki, Campagnola, and Funase (`arXiv:2202.12158v1`):

1. **Planar two-body low-thrust continuous-time dynamics**: state projection and assembly maps
   (`lowThrustPos`, `lowThrustVel`, `lowThrustState`), planar Euclidean squared norm and norm
   (`vecNormSq2`, `vecNorm2`), the continuous-time equations of motion (`lowThrustVectorField`),
   specific orbital energy (`specificOrbitalEnergy`) and specific angular momentum
   (`specificAngularMomentum`), their exact time-derivative laws along differentiable solutions
   (`hasDerivAt_specificOrbitalEnergy`, `hasDerivAt_specificAngularMomentum`), ballistic
   conservation laws (`specificOrbitalEnergy_const_of_zero_thrust`,
   `specificAngularMomentum_const_of_zero_thrust`), and optimality of prograde thrust for
   instantaneous orbital energy gain (`dotProduct_le_vecNorm2_mul_of_le`,
   `dotProduct_progradeThrust_eq`, `exists_dotProduct_eq_vecNorm2_mul`).
2. **RK4 discretization and discrete-time stochastic dynamics**: fourth-order Runge–Kutta one-step
   propagation (`lowThrustRK4Step`) via `rk4Step`, additive-noise discrete transition
   (`lowThrustStochasticStep`), zero-step consistency (`lowThrustRK4Step_zero_dt`,
   `lowThrustStochasticStep_zero_dt_zero_noise`), and block-diagonal process-noise covariance
   (`lowThrustCovR`, `posSemidef_lowThrustCovR`, `posDef_lowThrustCovR`).
3. **Mass-leak regularized stage cost and terminal penalty**: regularized $\Delta V$ stage cost
   (`lowThrustStageCost`) and quadratic terminal violation penalty (`lowThrustTerminalCost`),
   sharp two-sided approximation bounds (`vecNorm2_le_lowThrustStageCost`,
   `lowThrustStageCost_le_vecNorm2_add_sqrt`), convergence as $\epsilon \to 0$
   (`tendsto_lowThrustStageCost_zero`), global smoothness for $\epsilon > 0$
   (`contDiff_lowThrustStageCost`), and vanishing Fréchet derivative at zero thrust
   (`hasFDerivAt_lowThrustStageCost`, `fderiv_lowThrustStageCost_zero`).
4. **Earth–Mars benchmark parameters and non-dimensional scaling**: exact parameter settings
   (`earthMarsHorizon`, `earthMarsTransferDays`, `earthMarsTransferSec`, `earthMarsDt`, `sunGM`,
   `earthMarsUUB`, `earthMarsSigmaRSq`, `earthMarsSigmaVSq`, `earthInitPos`, `earthInitVel`,
   `marsFinalPos`, `marsFinalVel`, `earthMarsFinalWeight`, `earthMarsLengthScale`,
   `earthMarsTimeScale`, `earthMarsKappa`, `earthMarsMassLeakEps`), covariance positive
   definiteness (`posDef_earthMarsCovR`), non-degeneracy of boundary positions
   (`earthInitPos_ne_zero`, `marsFinalPos_ne_zero`), exact $(L_{\mathrm{sf}}, T_{\mathrm{sf}})$
   non-dimensional ODE scaling invariance (`scaleState`, `scaleControl`, `scaleGM`,
   `hasDerivAt_scaleState_twoBody`), and verification that both Earth departure and Mars arrival
   states lie on bound heliocentric orbits with strictly higher specific orbital energy at Mars
   (`earthInit_specificOrbitalEnergy_neg`, `marsFinal_specificOrbitalEnergy_neg`,
   `earthInit_specificOrbitalEnergy_lt_marsFinal`).

## Main declarations

- `lowThrustPos`, `lowThrustVel`, `lowThrustState`, `vecNormSq2`, `vecNorm2`,
  `lowThrustVectorField`: planar two-body low-thrust state kinematics and vector field.
- `specificOrbitalEnergy`, `specificAngularMomentum`, `hasDerivAt_specificOrbitalEnergy`,
  `hasDerivAt_specificAngularMomentum`, `specificOrbitalEnergy_const_of_zero_thrust`,
  `specificAngularMomentum_const_of_zero_thrust`, `dotProduct_le_vecNorm2_mul_of_le`:
  exact orbital integrals, thrust power/torque laws, and prograde thrust optimality.
- `lowThrustRK4Step`, `lowThrustStochasticStep`, `lowThrustCovR`, `posSemidef_lowThrustCovR`,
  `posDef_lowThrustCovR`: RK4 discretization and Gaussian uncertainty covariance.
- `lowThrustStageCost`, `lowThrustTerminalCost`, `vecNorm2_le_lowThrustStageCost`,
  `lowThrustStageCost_le_vecNorm2_add_sqrt`, `tendsto_lowThrustStageCost_zero`,
  `contDiff_lowThrustStageCost`, `fderiv_lowThrustStageCost_zero`: mass-leak cost regularity.
- `scaleState`, `scaleControl`, `scaleGM`, `hasDerivAt_scaleState_twoBody`,
  `posDef_earthMarsCovR`, `earthInit_specificOrbitalEnergy_neg`,
  `marsFinal_specificOrbitalEnergy_neg`, `earthInit_specificOrbitalEnergy_lt_marsFinal`:
  Earth–Mars benchmark constants, scaling invariance, and orbital energy verification.

## Source correspondence

-  (`contents/5_num_example_low_thrust.tex`, Section 5.1,
  `arXiv:2202.12158v1`): `lowThrustPos`, `lowThrustVel`, `lowThrustState`, `vecNormSq2`,
  `vecNorm2`, `lowThrustVectorField`, `specificOrbitalEnergy`, `specificAngularMomentum`,
  `hasDerivAt_specificOrbitalEnergy`, `hasDerivAt_specificAngularMomentum`,
  `specificOrbitalEnergy_const_of_zero_thrust`, `specificAngularMomentum_const_of_zero_thrust`,
  `dotProduct_le_vecNorm2_mul_of_le`, `dotProduct_progradeThrust_eq`,
  `exists_dotProduct_eq_vecNorm2_mul`.
-  (`contents/5_num_example_low_thrust.tex`, Section 5.1,
  `arXiv:2202.12158v1`): `lowThrustCovR`, `posSemidef_lowThrustCovR`, `posDef_lowThrustCovR`,
  `lowThrustRK4Step`, `lowThrustStochasticStep`, `lowThrustRK4Step_zero_dt`,
  `lowThrustStochasticStep_zero_dt_zero_noise`.
- Objective function (`contents/5_num_example_low_thrust.tex`, Section 5.1, `arXiv:2202.12158v1`):
  `lowThrustStageCost`, `lowThrustTerminalCost`, `vecNorm2_le_lowThrustStageCost`,
  `lowThrustStageCost_le_vecNorm2_add_sqrt`, `tendsto_lowThrustStageCost_zero`,
  `contDiff_lowThrustStageCost`, `hasFDerivAt_lowThrustStageCost`,
  `fderiv_lowThrustStageCost_zero`.
-  (`contents/5_num_example_low_thrust.tex`,
  Section 5.1–5.2, `arXiv:2202.12158v1`): `earthMarsHorizon`, `earthMarsTransferDays`,
  `earthMarsTransferSec`, `earthMarsDt`, `sunGM`, `earthMarsUUB`, `earthMarsSigmaRSq`,
  `earthMarsSigmaVSq`, `earthInitPos`, `earthInitVel`, `marsFinalPos`, `marsFinalVel`,
  `earthMarsFinalWeight`, `earthMarsLengthScale`, `earthMarsTimeScale`, `earthMarsKappa`,
  `earthMarsMassLeakEps`, `posDef_earthMarsCovR`, `earthInitPos_ne_zero`, `marsFinalPos_ne_zero`,
  `scaleState`, `scaleControl`, `scaleGM`, `hasDerivAt_scaleState_twoBody`,
  `earthInit_specificOrbitalEnergy_neg`, `marsFinal_specificOrbitalEnergy_neg`,
  `earthInit_specificOrbitalEnergy_lt_marsFinal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

/-! ### Section 1: Planar Two-Body Low-Thrust Continuous-Time Dynamics -/

section PlanarTwoBodyDynamics

/-- Extract the planar position vector $\bm{r} = [x_0, x_1]^T \in \mathbb{R}^2$ from a
four-dimensional planar spacecraft state $\bm{x} = [\bm{r}^T, \bm{v}^T]^T \in \mathbb{R}^4$. -/
def lowThrustPos (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![x 0, x 1]

/-- Function-level unfolding of `lowThrustPos`. -/
lemma lowThrustPos_def : lowThrustPos = fun x ↦ ![x 0, x 1] := rfl

/-- First coordinate of `lowThrustPos`. -/
@[simp, grind =]
lemma lowThrustPos_zero (x : Fin 4 → ℝ) : lowThrustPos x 0 = x 0 := rfl

/-- Second coordinate of `lowThrustPos`. -/
@[simp, grind =]
lemma lowThrustPos_one (x : Fin 4 → ℝ) : lowThrustPos x 1 = x 1 := rfl

/-- Extract the planar velocity vector $\bm{v} = [x_2, x_3]^T \in \mathbb{R}^2$ from a
four-dimensional planar spacecraft state $\bm{x} = [\bm{r}^T, \bm{v}^T]^T \in \mathbb{R}^4$. -/
def lowThrustVel (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![x 2, x 3]

/-- Function-level unfolding of `lowThrustVel`. -/
lemma lowThrustVel_def : lowThrustVel = fun x ↦ ![x 2, x 3] := rfl

/-- First coordinate of `lowThrustVel`. -/
@[simp, grind =]
lemma lowThrustVel_zero (x : Fin 4 → ℝ) : lowThrustVel x 0 = x 2 := rfl

/-- Second coordinate of `lowThrustVel`. -/
@[simp, grind =]
lemma lowThrustVel_one (x : Fin 4 → ℝ) : lowThrustVel x 1 = x 3 := rfl

/-- Assemble a four-dimensional planar spacecraft state $\bm{x} = [\bm{r}^T, \bm{v}^T]^T$ from
planar position $\bm{r} \in \mathbb{R}^2$ and velocity $\bm{v} \in \mathbb{R}^2$. -/
def lowThrustState (r v : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![r 0, r 1, v 0, v 1]

/-- Function-level unfolding of `lowThrustState`. -/
lemma lowThrustState_def : lowThrustState = fun r v ↦ ![r 0, r 1, v 0, v 1] := rfl

/-- Zeroth coordinate of `lowThrustState`. -/
@[simp, grind =]
lemma lowThrustState_zero (r v : Fin 2 → ℝ) : lowThrustState r v 0 = r 0 := rfl

/-- First coordinate of `lowThrustState`. -/
@[simp, grind =]
lemma lowThrustState_one (r v : Fin 2 → ℝ) : lowThrustState r v 1 = r 1 := rfl

/-- Second coordinate of `lowThrustState`. -/
@[simp, grind =]
lemma lowThrustState_two (r v : Fin 2 → ℝ) : lowThrustState r v 2 = v 0 := rfl

/-- Third coordinate of `lowThrustState`. -/
@[simp, grind =]
lemma lowThrustState_three (r v : Fin 2 → ℝ) : lowThrustState r v 3 = v 1 := rfl

/-- Extracting position from `lowThrustState r v` recovers `r`. -/
@[simp, grind =]
lemma lowThrustPos_lowThrustState (r v : Fin 2 → ℝ) :
    lowThrustPos (lowThrustState r v) = r := by
  ext i
  fin_cases i <;> rfl

/-- Extracting velocity from `lowThrustState r v` recovers `v`. -/
@[simp, grind =]
lemma lowThrustVel_lowThrustState (r v : Fin 2 → ℝ) :
    lowThrustVel (lowThrustState r v) = v := by
  ext i
  fin_cases i <;> rfl

/-- Reassembling position and velocity projections recovers the original state vector. -/
@[simp, grind =]
lemma lowThrustState_pos_vel (x : Fin 4 → ℝ) :
    lowThrustState (lowThrustPos x) (lowThrustVel x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm $\|\bm{w}\|^2 = w_0^2 + w_1^2$ of a planar vector
$\bm{w} \in \mathbb{R}^2$. -/
def vecNormSq2 (w : Fin 2 → ℝ) : ℝ :=
  w 0 ^ 2 + w 1 ^ 2

/-- Function-level unfolding of `vecNormSq2`. -/
lemma vecNormSq2_def : vecNormSq2 = fun w ↦ w 0 ^ 2 + w 1 ^ 2 := rfl

/-- Pointwise evaluation of `vecNormSq2`. -/
@[simp, grind =]
lemma vecNormSq2_apply (w : Fin 2 → ℝ) : vecNormSq2 w = w 0 ^ 2 + w 1 ^ 2 := rfl

/-- Squared Euclidean norm equals the self dot product on $\mathbb{R}^2$. -/
lemma vecNormSq2_eq_dotProduct (w : Fin 2 → ℝ) : vecNormSq2 w = w ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_two, pow_two]

/-- Non-negativity of `vecNormSq2`. -/
lemma vecNormSq2_nonneg (w : Fin 2 → ℝ) : 0 ≤ vecNormSq2 w := by
  rw [vecNormSq2_apply]
  positivity

/-- A planar vector has zero squared Euclidean norm if and only if it is the zero vector. -/
lemma vecNormSq2_eq_zero_iff (w : Fin 2 → ℝ) : vecNormSq2 w = 0 ↔ w = 0 := by
  constructor
  · intro h
    rw [vecNormSq2_apply] at h
    have h0 : w 0 ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    ext i
    fin_cases i
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1
  · rintro rfl
    simp

/-- A planar vector has strictly positive squared Euclidean norm if and only if it is nonzero. -/
lemma vecNormSq2_pos_iff (w : Fin 2 → ℝ) : 0 < vecNormSq2 w ↔ w ≠ 0 := by
  constructor
  · intro h hw
    rw [(vecNormSq2_eq_zero_iff w).mpr hw] at h
    exact lt_irrefl 0 h
  · intro hw
    exact lt_of_le_of_ne (vecNormSq2_nonneg w) (Ne.symm ((vecNormSq2_eq_zero_iff w).not.mpr hw))

/-- Euclidean norm $\|\bm{w}\| = \sqrt{w_0^2 + w_1^2}$ of a planar vector
$\bm{w} \in \mathbb{R}^2$. -/
noncomputable def vecNorm2 (w : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (vecNormSq2 w)

/-- Function-level unfolding of `vecNorm2`. -/
lemma vecNorm2_def : vecNorm2 = fun w ↦ Real.sqrt (vecNormSq2 w) := rfl

/-- Pointwise evaluation of `vecNorm2`. -/
@[simp, grind =]
lemma vecNorm2_apply (w : Fin 2 → ℝ) : vecNorm2 w = Real.sqrt (vecNormSq2 w) := rfl

/-- Non-negativity of `vecNorm2`. -/
lemma vecNorm2_nonneg (w : Fin 2 → ℝ) : 0 ≤ vecNorm2 w :=
  Real.sqrt_nonneg _

/-- Squaring `vecNorm2` recovers `vecNormSq2`. -/
lemma vecNorm2_sq (w : Fin 2 → ℝ) : vecNorm2 w ^ 2 = vecNormSq2 w :=
  Real.sq_sqrt (vecNormSq2_nonneg w)

/-- A planar vector has zero Euclidean norm if and only if it is the zero vector. -/
lemma vecNorm2_eq_zero_iff (w : Fin 2 → ℝ) : vecNorm2 w = 0 ↔ w = 0 := by
  rw [vecNorm2_apply, Real.sqrt_eq_zero (vecNormSq2_nonneg w), vecNormSq2_eq_zero_iff]

/-- A planar vector has strictly positive Euclidean norm if and only if it is nonzero. -/
lemma vecNorm2_pos_iff (w : Fin 2 → ℝ) : 0 < vecNorm2 w ↔ w ≠ 0 := by
  rw [vecNorm2_apply, Real.sqrt_pos, vecNormSq2_pos_iff]

/-- Positive homogeneity of `vecNorm2` under scalar multiplication. -/
lemma vecNorm2_smul (c : ℝ) (w : Fin 2 → ℝ) : vecNorm2 (c • w) = |c| * vecNorm2 w := by
  rw [vecNorm2_apply, vecNorm2_apply, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  simp only [vecNormSq2_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Continuous-time vector field for planar two-body low-thrust spacecraft dynamics with
gravitational parameter $\mu = GM_{\odot}$, state $\bm{x} = [\bm{r}^T, \bm{v}^T]^T$, and thrust
acceleration $\bm{u} \in \mathbb{R}^2$:
$\dot{\bm{r}} = \bm{v}$, $\dot{\bm{v}} = -\mu \bm{r} / \|\bm{r}\|^3 + \bm{u}$. -/
noncomputable def lowThrustVectorField (μ : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  lowThrustState (lowThrustVel x)
    ((-(μ / vecNorm2 (lowThrustPos x) ^ 3)) • lowThrustPos x + u)

/-- Function-level unfolding of `lowThrustVectorField`. -/
lemma lowThrustVectorField_def (μ : ℝ) :
    lowThrustVectorField μ = fun x u ↦
      lowThrustState (lowThrustVel x)
        ((-(μ / vecNorm2 (lowThrustPos x) ^ 3)) • lowThrustPos x + u) := rfl

/-- Pointwise evaluation of `lowThrustVectorField`. -/
@[simp, grind =]
lemma lowThrustVectorField_apply (μ : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    lowThrustVectorField μ x u =
      lowThrustState (lowThrustVel x)
        ((-(μ / vecNorm2 (lowThrustPos x) ^ 3)) • lowThrustPos x + u) := rfl

/-- Specific orbital energy $E(\bm{x}) = \frac{1}{2}\|\bm{v}\|^2 - \mu / \|\bm{r}\|$ of a
planar two-body state $\bm{x} = [\bm{r}^T, \bm{v}^T]^T$ with gravitational parameter $\mu$. -/
noncomputable def specificOrbitalEnergy (μ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  vecNormSq2 (lowThrustVel x) / 2 - μ / vecNorm2 (lowThrustPos x)

/-- Function-level unfolding of `specificOrbitalEnergy`. -/
lemma specificOrbitalEnergy_def (μ : ℝ) :
    specificOrbitalEnergy μ =
      fun x ↦ vecNormSq2 (lowThrustVel x) / 2 - μ / vecNorm2 (lowThrustPos x) := rfl

/-- Pointwise evaluation of `specificOrbitalEnergy`. -/
@[simp, grind =]
lemma specificOrbitalEnergy_apply (μ : ℝ) (x : Fin 4 → ℝ) :
    specificOrbitalEnergy μ x =
      vecNormSq2 (lowThrustVel x) / 2 - μ / vecNorm2 (lowThrustPos x) := rfl

/-- Out-of-plane specific angular momentum $h(\bm{x}) = r_0 v_1 - r_1 v_0 = x_0 x_3 - x_1 x_2$
of a planar two-body state $\bm{x} = [\bm{r}^T, \bm{v}^T]^T$. -/
def specificAngularMomentum (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 3 - x 1 * x 2

/-- Function-level unfolding of `specificAngularMomentum`. -/
lemma specificAngularMomentum_def :
    specificAngularMomentum = fun x ↦ x 0 * x 3 - x 1 * x 2 := rfl

/-- Pointwise evaluation of `specificAngularMomentum`. -/
@[simp, grind =]
lemma specificAngularMomentum_apply (x : Fin 4 → ℝ) :
    specificAngularMomentum x = x 0 * x 3 - x 1 * x 2 := rfl

/-- Exact instantaneous rate of change of specific orbital energy along any differentiable
solution $\gamma : \mathbb{R} \to \mathbb{R}^4$ of the planar two-body low-thrust equations of
motion away from the origin: $\frac{d}{dt} E(\gamma(t)) = \bm{v}(t) \cdot \bm{u}$. -/
theorem hasDerivAt_specificOrbitalEnergy {μ : ℝ} {γ : ℝ → Fin 4 → ℝ} {u : Fin 2 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (lowThrustVectorField μ (γ t) u) t)
    (hr : lowThrustPos (γ t) ≠ 0) :
    HasDerivAt (fun s ↦ specificOrbitalEnergy μ (γ s)) (lowThrustVel (γ t) ⬝ᵥ u) t := by
  have hpi := hasDerivAt_pi.mp hγ
  have h0 : HasDerivAt (fun s ↦ γ s 0) (γ t 2) t := by
    simpa using hpi 0
  have h1 : HasDerivAt (fun s ↦ γ s 1) (γ t 3) t := by
    simpa using hpi 1
  have h2 : HasDerivAt (fun s ↦ γ s 2)
      (-(μ / vecNorm2 (lowThrustPos (γ t)) ^ 3) * γ t 0 + u 0) t := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpi 2
  have h3 : HasDerivAt (fun s ↦ γ s 3)
      (-(μ / vecNorm2 (lowThrustPos (γ t)) ^ 3) * γ t 1 + u 1) t := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpi 3
  have hkin : HasDerivAt (fun s ↦ (γ s 2 ^ 2 + γ s 3 ^ 2) / 2)
      ((2 * γ t 2 ^ 1 * (-(μ / vecNorm2 (lowThrustPos (γ t)) ^ 3) * γ t 0 + u 0) +
        2 * γ t 3 ^ 1 * (-(μ / vecNorm2 (lowThrustPos (γ t)) ^ 3) * γ t 1 + u 1)) / 2) t :=
    ((h2.pow 2).add (h3.pow 2)).div_const 2
  have hrSq_ne : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0 := by
    have hpos := (vecNormSq2_pos_iff (lowThrustPos (γ t))).mpr hr
    simpa [vecNormSq2_apply] using ne_of_gt hpos
  have hrNorm_ne : Real.sqrt (γ t 0 ^ 2 + γ t 1 ^ 2) ≠ 0 := by
    have hpos := (vecNorm2_pos_iff (lowThrustPos (γ t))).mpr hr
    simpa [vecNorm2_apply, vecNormSq2_apply] using ne_of_gt hpos
  have hrSq_deriv : HasDerivAt (fun s ↦ γ s 0 ^ 2 + γ s 1 ^ 2)
      (2 * γ t 0 ^ 1 * γ t 2 + 2 * γ t 1 ^ 1 * γ t 3) t :=
    (h0.pow 2).add (h1.pow 2)
  have hrNorm_deriv : HasDerivAt (fun s ↦ Real.sqrt (γ s 0 ^ 2 + γ s 1 ^ 2))
      ((2 * γ t 0 ^ 1 * γ t 2 + 2 * γ t 1 ^ 1 * γ t 3) /
        (2 * Real.sqrt (γ t 0 ^ 2 + γ t 1 ^ 2))) t :=
    hrSq_deriv.sqrt hrSq_ne
  have hpot : HasDerivAt (fun s ↦ μ / Real.sqrt (γ s 0 ^ 2 + γ s 1 ^ 2))
      ((0 * Real.sqrt (γ t 0 ^ 2 + γ t 1 ^ 2) -
        μ * ((2 * γ t 0 ^ 1 * γ t 2 + 2 * γ t 1 ^ 1 * γ t 3) /
          (2 * Real.sqrt (γ t 0 ^ 2 + γ t 1 ^ 2)))) /
        Real.sqrt (γ t 0 ^ 2 + γ t 1 ^ 2) ^ 2) t :=
    (hasDerivAt_const t μ).div hrNorm_deriv hrNorm_ne
  have htot := hkin.sub hpot
  have hfun : (fun s ↦ specificOrbitalEnergy μ (γ s)) =
      (fun s ↦ (γ s 2 ^ 2 + γ s 3 ^ 2) / 2 - μ / Real.sqrt (γ s 0 ^ 2 + γ s 1 ^ 2)) := by
    ext s
    simp only [specificOrbitalEnergy_apply, vecNormSq2_apply, lowThrustVel_zero,
      lowThrustVel_one, vecNorm2_apply, lowThrustPos_zero, lowThrustPos_one]
  rw [hfun]
  convert htot using 1
  simp only [dotProduct, Fin.sum_univ_two, lowThrustVel_zero, lowThrustVel_one,
    vecNorm2_apply, vecNormSq2_apply, lowThrustPos_zero, lowThrustPos_one, pow_one]
  field_simp [hrNorm_ne]
  ring

/-- Along a zero-thrust (ballistic) planar two-body trajectory away from the origin, the
instantaneous time derivative of specific orbital energy vanishes. -/
theorem hasDerivAt_specificOrbitalEnergy_zero_thrust {μ : ℝ} {γ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (lowThrustVectorField μ (γ t) 0) t)
    (hr : lowThrustPos (γ t) ≠ 0) :
    HasDerivAt (fun s ↦ specificOrbitalEnergy μ (γ s)) 0 t := by
  simpa using hasDerivAt_specificOrbitalEnergy hγ hr

/-- Exact instantaneous rate of change of specific angular momentum along any differentiable
solution $\gamma : \mathbb{R} \to \mathbb{R}^4$ of the planar two-body low-thrust equations of
motion: $\frac{d}{dt} h(\gamma(t)) = r_0(t) u_1 - r_1(t) u_0$. -/
theorem hasDerivAt_specificAngularMomentum {μ : ℝ} {γ : ℝ → Fin 4 → ℝ} {u : Fin 2 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (lowThrustVectorField μ (γ t) u) t) :
    HasDerivAt (fun s ↦ specificAngularMomentum (γ s)) (γ t 0 * u 1 - γ t 1 * u 0) t := by
  have hpi := hasDerivAt_pi.mp hγ
  have h0 : HasDerivAt (fun s ↦ γ s 0) (γ t 2) t := by
    simpa using hpi 0
  have h1 : HasDerivAt (fun s ↦ γ s 1) (γ t 3) t := by
    simpa using hpi 1
  have h2 : HasDerivAt (fun s ↦ γ s 2)
      (-(μ / vecNorm2 (lowThrustPos (γ t)) ^ 3) * γ t 0 + u 0) t := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpi 2
  have h3 : HasDerivAt (fun s ↦ γ s 3)
      (-(μ / vecNorm2 (lowThrustPos (γ t)) ^ 3) * γ t 1 + u 1) t := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpi 3
  have htot := (h0.mul h3).sub (h1.mul h2)
  convert htot using 1
  · ext s
    simp only [specificAngularMomentum_apply, Pi.sub_apply, Pi.mul_apply]
  · ring

/-- Along a zero-thrust (ballistic) planar two-body trajectory, the instantaneous time derivative
of specific angular momentum vanishes. -/
theorem hasDerivAt_specificAngularMomentum_zero_thrust {μ : ℝ} {γ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (lowThrustVectorField μ (γ t) 0) t) :
    HasDerivAt (fun s ↦ specificAngularMomentum (γ s)) 0 t := by
  simpa using hasDerivAt_specificAngularMomentum hγ

/-- Conservation of specific orbital energy along any global zero-thrust (ballistic) solution of
the planar two-body problem that stays away from the origin. -/
theorem specificOrbitalEnergy_const_of_zero_thrust {μ : ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hγ : ∀ t, HasDerivAt γ (lowThrustVectorField μ (γ t) 0) t)
    (hr : ∀ t, lowThrustPos (γ t) ≠ 0) (t₁ t₂ : ℝ) :
    specificOrbitalEnergy μ (γ t₁) = specificOrbitalEnergy μ (γ t₂) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ specificOrbitalEnergy μ (γ s)) 0 t :=
    fun t ↦ hasDerivAt_specificOrbitalEnergy_zero_thrust (hγ t) (hr t)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

/-- Conservation of specific angular momentum along any global zero-thrust (ballistic) solution of
the planar two-body problem. -/
theorem specificAngularMomentum_const_of_zero_thrust {μ : ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hγ : ∀ t, HasDerivAt γ (lowThrustVectorField μ (γ t) 0) t) (t₁ t₂ : ℝ) :
    specificAngularMomentum (γ t₁) = specificAngularMomentum (γ t₂) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ specificAngularMomentum (γ s)) 0 t :=
    fun t ↦ hasDerivAt_specificAngularMomentum_zero_thrust (hγ t)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

/-- Planar Cauchy–Schwarz inequality for `vecNorm2`:
$\bm{v} \cdot \bm{u} \le \|\bm{v}\| \|\bm{u}\|$. -/
lemma dotProduct_le_vecNorm2_mul (v u : Fin 2 → ℝ) :
    v ⬝ᵥ u ≤ vecNorm2 v * vecNorm2 u := by
  have hsq : (v ⬝ᵥ u) ^ 2 ≤ (vecNorm2 v * vecNorm2 u) ^ 2 := by
    rw [mul_pow, vecNorm2_sq, vecNorm2_sq]
    simp only [dotProduct, Fin.sum_univ_two, vecNormSq2_apply]
    nlinarith [sq_nonneg (v 0 * u 1 - v 1 * u 0)]
  have hnonneg : 0 ≤ vecNorm2 v * vecNorm2 u :=
    mul_nonneg (vecNorm2_nonneg v) (vecNorm2_nonneg u)
  nlinarith [sq_nonneg (v ⬝ᵥ u - vecNorm2 v * vecNorm2 u)]

/-- Upper bound on the instantaneous specific orbital energy gain rate $\bm{v} \cdot \bm{u}$ under
the thrust magnitude constraint $\|\bm{u}\| \le u_{\mathrm{UB}}$:
$\bm{v} \cdot \bm{u} \le \|\bm{v}\| u_{\mathrm{UB}}$. -/
theorem dotProduct_le_vecNorm2_mul_of_le {v u : Fin 2 → ℝ} {uUB : ℝ}
    (hu : vecNorm2 u ≤ uUB) :
    v ⬝ᵥ u ≤ vecNorm2 v * uUB :=
  (dotProduct_le_vecNorm2_mul v u).trans
    (mul_le_mul_of_nonneg_left hu (vecNorm2_nonneg v))

/-- For a nonzero velocity $\bm{v}$ and non-negative thrust bound $u_{\mathrm{UB}}$, prograde
maximum-magnitude thrust $\bm{u} = (u_{\mathrm{UB}} / \|\bm{v}\|) \bm{v}$ has norm equal to
$u_{\mathrm{UB}}$. -/
theorem vecNorm2_progradeThrust_eq {v : Fin 2 → ℝ} {uUB : ℝ}
    (hv : v ≠ 0) (huUB : 0 ≤ uUB) :
    vecNorm2 ((uUB / vecNorm2 v) • v) = uUB := by
  have hvpos : 0 < vecNorm2 v := (vecNorm2_pos_iff v).mpr hv
  rw [vecNorm2_smul, abs_of_nonneg (div_nonneg huUB hvpos.le),
    div_mul_cancel₀ _ (ne_of_gt hvpos)]

/-- For a nonzero velocity $\bm{v}$, prograde thrust
$\bm{u} = (u_{\mathrm{UB}} / \|\bm{v}\|) \bm{v}$ attains the exact upper bound
$\bm{v} \cdot \bm{u} = \|\bm{v}\| u_{\mathrm{UB}}$. -/
theorem dotProduct_progradeThrust_eq {v : Fin 2 → ℝ} {uUB : ℝ}
    (hv : v ≠ 0) :
    v ⬝ᵥ ((uUB / vecNorm2 v) • v) = vecNorm2 v * uUB := by
  have hvpos : 0 < vecNorm2 v := (vecNorm2_pos_iff v).mpr hv
  rw [dotProduct_smul, smul_eq_mul, ← vecNormSq2_eq_dotProduct, ← vecNorm2_sq]
  field_simp [ne_of_gt hvpos]

/-- For every velocity $\bm{v} \in \mathbb{R}^2$ and non-negative thrust bound $u_{\mathrm{UB}}$,
there exists an admissible thrust vector $\|\bm{u}\| \le u_{\mathrm{UB}}$ attaining the maximum
instantaneous specific orbital energy rate $\|\bm{v}\| u_{\mathrm{UB}}$. -/
theorem exists_dotProduct_eq_vecNorm2_mul (v : Fin 2 → ℝ) {uUB : ℝ} (huUB : 0 ≤ uUB) :
    ∃ u : Fin 2 → ℝ, vecNorm2 u ≤ uUB ∧ v ⬝ᵥ u = vecNorm2 v * uUB := by
  by_cases hv : v = 0
  · refine ⟨0, ?_, ?_⟩
    · simpa [vecNorm2_apply, vecNormSq2_apply] using huUB
    · simp [hv, vecNorm2_apply, vecNormSq2_apply]
  · exact ⟨(uUB / vecNorm2 v) • v, (vecNorm2_progradeThrust_eq hv huUB).le,
      dotProduct_progradeThrust_eq hv⟩

end PlanarTwoBodyDynamics

/-! ### Section 2: RK4 Discretization and Discrete-Time Stochastic Dynamics -/

section DiscreteTimeDynamics

/-- One fourth-order Runge–Kutta step of step size $\Delta t$ for the planar two-body low-thrust
system with gravitational parameter $\mu$ and piecewise-constant control $\bm{u}$. -/
noncomputable def lowThrustRK4Step (μ dt : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  rk4Step (fun _ z ↦ lowThrustVectorField μ z u) dt 0 x

/-- Function-level unfolding of `lowThrustRK4Step`. -/
lemma lowThrustRK4Step_def (μ dt : ℝ) :
    lowThrustRK4Step μ dt = fun x u ↦ rk4Step (fun _ z ↦ lowThrustVectorField μ z u) dt 0 x :=
  rfl

/-- Pointwise evaluation of `lowThrustRK4Step`. -/
@[simp, grind =]
lemma lowThrustRK4Step_apply (μ dt : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    lowThrustRK4Step μ dt x u = rk4Step (fun _ z ↦ lowThrustVectorField μ z u) dt 0 x :=
  rfl

/-- Discrete-time stochastic one-step transition $\bm{x}_{k+1} = \bm{f}_k(\bm{x}_k, \bm{u}_k) +
\bm{w}_k$ for the RK4-discretized planar two-body low-thrust system with additive uncertainty
$\bm{w}_k \in \mathbb{R}^4$. -/
noncomputable def lowThrustStochasticStep (μ dt : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ)
    (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  lowThrustRK4Step μ dt x u + w

/-- Function-level unfolding of `lowThrustStochasticStep`. -/
lemma lowThrustStochasticStep_def (μ dt : ℝ) :
    lowThrustStochasticStep μ dt = fun x u w ↦ lowThrustRK4Step μ dt x u + w :=
  rfl

/-- Pointwise evaluation of `lowThrustStochasticStep`. -/
@[simp, grind =]
lemma lowThrustStochasticStep_apply (μ dt : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (w : Fin 4 → ℝ) :
    lowThrustStochasticStep μ dt x u w = lowThrustRK4Step μ dt x u + w :=
  rfl

/-- At zero time step $\Delta t = 0$, the RK4 low-thrust propagator leaves the state unchanged. -/
theorem lowThrustRK4Step_zero_dt (μ : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    lowThrustRK4Step μ 0 x u = x :=
  rk4Step_zero _ 0 x

/-- At zero time step $\Delta t = 0$ and zero uncertainty $\bm{w} = \bm{0}_4$, the stochastic
low-thrust transition leaves the state unchanged. -/
theorem lowThrustStochasticStep_zero_dt_zero_noise (μ : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    lowThrustStochasticStep μ 0 x u 0 = x := by
  rw [lowThrustStochasticStep_apply, lowThrustRK4Step_zero_dt, add_zero]

/-- Block-diagonal process-noise covariance matrix
$\bm{\mathrm{R}}_k = \mathrm{diag}(\sigma_r^2, \sigma_r^2, \sigma_v^2, \sigma_v^2)$ for the
planar two-body low-thrust stochastic dynamical system. -/
def lowThrustCovR (σrSq σvSq : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![σrSq, σrSq, σvSq, σvSq]

/-- Function-level unfolding of `lowThrustCovR`. -/
lemma lowThrustCovR_def :
    lowThrustCovR = fun σrSq σvSq ↦ Matrix.diagonal ![σrSq, σrSq, σvSq, σvSq] := rfl

/-- Pointwise evaluation of `lowThrustCovR`. -/
@[simp, grind =]
lemma lowThrustCovR_apply (σrSq σvSq : ℝ) :
    lowThrustCovR σrSq σvSq = Matrix.diagonal ![σrSq, σrSq, σvSq, σvSq] := rfl

/-- The process-noise covariance matrix `lowThrustCovR` is positive semidefinite whenever both
position and velocity variance parameters are non-negative. -/
theorem posSemidef_lowThrustCovR {σrSq σvSq : ℝ} (hr : 0 ≤ σrSq) (hv : 0 ≤ σvSq) :
    (lowThrustCovR σrSq σvSq).PosSemidef := by
  rw [lowThrustCovR_apply, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simpa

/-- The process-noise covariance matrix `lowThrustCovR` is positive definite whenever both
position and velocity variance parameters are strictly positive. -/
theorem posDef_lowThrustCovR {σrSq σvSq : ℝ} (hr : 0 < σrSq) (hv : 0 < σvSq) :
    (lowThrustCovR σrSq σvSq).PosDef := by
  rw [lowThrustCovR_apply, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simpa

end DiscreteTimeDynamics

/-! ### Section 3: Mass-Leak Regularized Stage Cost and Terminal Penalty -/

section CostRegularization

/-- Mass-leak regularized $\Delta V$ stage cost $\sqrt{\|\bm{u}\|^2 + \epsilon}$ with
regularization parameter $\epsilon \ge 0$. -/
noncomputable def lowThrustStageCost (ε : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (vecNormSq2 u + ε)

/-- Function-level unfolding of `lowThrustStageCost`. -/
lemma lowThrustStageCost_def (ε : ℝ) :
    lowThrustStageCost ε = fun u ↦ Real.sqrt (vecNormSq2 u + ε) := rfl

/-- Pointwise evaluation of `lowThrustStageCost`. -/
@[simp, grind =]
lemma lowThrustStageCost_apply (ε : ℝ) (u : Fin 2 → ℝ) :
    lowThrustStageCost ε u = Real.sqrt (vecNormSq2 u + ε) := rfl

/-- Quadratic terminal state violation penalty
$c_f (\|\bm{r} - \bm{r}_{\mathrm{target}}\|^2 + \|\bm{v} - \bm{v}_{\mathrm{target}}\|^2)$
weighted by $c_f$. -/
def lowThrustTerminalCost (cf : ℝ) (xTarget x : Fin 4 → ℝ) : ℝ :=
  cf * (vecNormSq2 (lowThrustPos x - lowThrustPos xTarget) +
    vecNormSq2 (lowThrustVel x - lowThrustVel xTarget))

/-- Function-level unfolding of `lowThrustTerminalCost`. -/
lemma lowThrustTerminalCost_def (cf : ℝ) :
    lowThrustTerminalCost cf = fun xTarget x ↦
      cf * (vecNormSq2 (lowThrustPos x - lowThrustPos xTarget) +
        vecNormSq2 (lowThrustVel x - lowThrustVel xTarget)) := rfl

/-- Pointwise evaluation of `lowThrustTerminalCost`. -/
@[simp, grind =]
lemma lowThrustTerminalCost_apply (cf : ℝ) (xTarget x : Fin 4 → ℝ) :
    lowThrustTerminalCost cf xTarget x =
      cf * (vecNormSq2 (lowThrustPos x - lowThrustPos xTarget) +
        vecNormSq2 (lowThrustVel x - lowThrustVel xTarget)) := rfl

/-- Non-negativity of the quadratic terminal penalty for non-negative weight $c_f \ge 0$. -/
lemma lowThrustTerminalCost_nonneg {cf : ℝ} (hcf : 0 ≤ cf) (xTarget x : Fin 4 → ℝ) :
    0 ≤ lowThrustTerminalCost cf xTarget x := by
  rw [lowThrustTerminalCost_apply]
  exact mul_nonneg hcf (add_nonneg (vecNormSq2_nonneg _) (vecNormSq2_nonneg _))

/-- The quadratic terminal penalty vanishes at the target state. -/
lemma lowThrustTerminalCost_self (cf : ℝ) (xTarget : Fin 4 → ℝ) :
    lowThrustTerminalCost cf xTarget xTarget = 0 := by
  simp [lowThrustTerminalCost_apply]

/-- For non-negative mass-leak parameter $\epsilon \ge 0$, the regularized stage cost upper-bounds
the true Euclidean thrust norm $\|\bm{u}\|$. -/
theorem vecNorm2_le_lowThrustStageCost {ε : ℝ} (hε : 0 ≤ ε) (u : Fin 2 → ℝ) :
    vecNorm2 u ≤ lowThrustStageCost ε u := by
  rw [vecNorm2_apply, lowThrustStageCost_apply]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)

/-- For non-negative mass-leak parameter $\epsilon \ge 0$, the regularized stage cost exceeds the
Euclidean thrust norm $\|\bm{u}\|$ by at most $\sqrt{\epsilon}$. -/
theorem lowThrustStageCost_le_vecNorm2_add_sqrt {ε : ℝ} (hε : 0 ≤ ε) (u : Fin 2 → ℝ) :
    lowThrustStageCost ε u ≤ vecNorm2 u + Real.sqrt ε := by
  rw [lowThrustStageCost_apply, Real.sqrt_le_iff]
  refine ⟨add_nonneg (vecNorm2_nonneg u) (Real.sqrt_nonneg ε), ?_⟩
  have hsq : (vecNorm2 u + Real.sqrt ε) ^ 2 =
      vecNormSq2 u + ε + 2 * vecNorm2 u * Real.sqrt ε := by
    rw [add_sq, vecNorm2_sq, Real.sq_sqrt hε]
    ring
  rw [hsq]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (vecNorm2_nonneg u))
    (Real.sqrt_nonneg ε))

/-- As the mass-leak parameter $\epsilon \to 0$, the regularized stage cost converges pointwise
to the Euclidean thrust norm $\|\bm{u}\|$. -/
theorem tendsto_lowThrustStageCost_zero (u : Fin 2 → ℝ) :
    Filter.Tendsto (fun ε ↦ lowThrustStageCost ε u) (nhds 0) (nhds (vecNorm2 u)) := by
  have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (vecNormSq2 u + ε)) :=
    Real.continuous_sqrt.comp (continuous_const.add continuous_id)
  simpa [lowThrustStageCost_apply, vecNorm2_apply] using hcont.tendsto 0

/-- For strictly positive mass-leak parameter $\epsilon > 0$, the regularized stage cost
$\bm{u} \mapsto \sqrt{\|\bm{u}\|^2 + \epsilon}$ is $C^{\infty}$-smooth everywhere on
$\mathbb{R}^2$. -/
theorem contDiff_lowThrustStageCost {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (lowThrustStageCost ε) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 2 → ℝ ↦ u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 2 → ℝ ↦ u 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2 + ε) :=
    ((h0.pow 2).add (h1.pow 2)).add contDiff_const
  have hne : ∀ u : Fin 2 → ℝ, u 0 ^ 2 + u 1 ^ 2 + ε ≠ 0 := by
    intro u
    exact ne_of_gt (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  simpa [lowThrustStageCost_def, vecNormSq2_apply] using hpoly.sqrt hne

/-- Exact Fréchet derivative of the mass-leak regularized stage cost at any control
$\bm{u} \in \mathbb{R}^2$ when $\epsilon > 0$:
$D(\sqrt{\|\cdot\|^2 + \epsilon})(\bm{u})(\bm{h}) =
(\bm{u} \cdot \bm{h}) / \sqrt{\|\bm{u}\|^2 + \epsilon}$. -/
theorem hasFDerivAt_lowThrustStageCost {ε : ℝ} (hε : 0 < ε) (u : Fin 2 → ℝ) :
    HasFDerivAt (lowThrustStageCost ε)
      ((1 / (2 * lowThrustStageCost ε u)) •
        ((2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) u := by
  have hp0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsq0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2)
      ((2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u := by
    simpa [pow_one] using hp0.pow 2
  have hsq1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 ^ 2)
      ((2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u := by
    simpa [pow_one] using hp1.pow 2
  have hsum : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2 + w 1 ^ 2 + ε)
      ((2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
    (hsq0.add hsq1).add_const ε
  have hne : u 0 ^ 2 + u 1 ^ 2 + ε ≠ 0 :=
    ne_of_gt (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  simpa [lowThrustStageCost_def, vecNormSq2_apply] using hsum.sqrt hne

/-- For strictly positive mass-leak parameter $\epsilon > 0$, the regularized stage cost has zero
Fréchet derivative at $\bm{u} = \bm{0}_2$, eliminating the norm gradient singularity at zero
thrust. -/
theorem fderiv_lowThrustStageCost_zero {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (lowThrustStageCost ε) 0 = 0 := by
  have h := hasFDerivAt_lowThrustStageCost hε 0
  rw [h.fderiv]
  simp

end CostRegularization

/-! ### Section 4: Earth–Mars Transfer Benchmark Parameters and Non-Dimensional Scaling -/

section EarthMarsBenchmark

/-- Number of discrete stages $N = 40$ in the Earth–Mars low-thrust benchmark. -/
def earthMarsHorizon : ℕ := 40

/-- Unfolding of `earthMarsHorizon`. -/
lemma earthMarsHorizon_def : earthMarsHorizon = 40 := rfl

/-- Total Earth–Mars transfer duration $T = 348.79\ \mathrm{days}$. -/
def earthMarsTransferDays : ℝ := 348.79

/-- Unfolding of `earthMarsTransferDays`. -/
lemma earthMarsTransferDays_def : earthMarsTransferDays = 348.79 := rfl

/-- Total Earth–Mars transfer duration in seconds, $T_{\mathrm{sec}} = 348.79 \times 86400$. -/
def earthMarsTransferSec : ℝ := earthMarsTransferDays * 86400

/-- Unfolding of `earthMarsTransferSec`. -/
lemma earthMarsTransferSec_def : earthMarsTransferSec = earthMarsTransferDays * 86400 := rfl

/-- Uniform discrete time step $\Delta t = T_{\mathrm{sec}} / N$ in seconds. -/
noncomputable def earthMarsDt : ℝ := earthMarsTransferSec / earthMarsHorizon

/-- Unfolding of `earthMarsDt`. -/
lemma earthMarsDt_def : earthMarsDt = earthMarsTransferSec / earthMarsHorizon := rfl

/-- Heliocentric gravitational parameter of the Sun,
$GM_{\odot} = 1.32712442099 \times 10^{11}\ \mathrm{km}^3/\mathrm{s}^2$. -/
def sunGM : ℝ := 1.32712442099e11

/-- Unfolding of `sunGM`. -/
lemma sunGM_def : sunGM = 1.32712442099e11 := rfl

/-- Maximum thrust acceleration magnitude
$u_{\mathrm{UB}} = 1.0 \times 10^{-6}\ \mathrm{km}/\mathrm{s}^2$. -/
def earthMarsUUB : ℝ := 1e-6

/-- Unfolding of `earthMarsUUB`. -/
lemma earthMarsUUB_def : earthMarsUUB = 1e-6 := rfl

/-- Position process-noise variance $\sigma_r^2 = 1.0 \times 10^{-12}\ \mathrm{km}^2$. -/
def earthMarsSigmaRSq : ℝ := 1e-12

/-- Unfolding of `earthMarsSigmaRSq`. -/
lemma earthMarsSigmaRSq_def : earthMarsSigmaRSq = 1e-12 := rfl

/-- Velocity process-noise variance
$\sigma_v^2 = 2.522627 \times 10^{-5}\ \mathrm{km}^2/\mathrm{s}^2$. -/
def earthMarsSigmaVSq : ℝ := 2.522627e-5

/-- Unfolding of `earthMarsSigmaVSq`. -/
lemma earthMarsSigmaVSq_def : earthMarsSigmaVSq = 2.522627e-5 := rfl

/-- Ecliptic-projected Earth initial position vector
$\bm{r}_{\oplus} = [-140699693, -51614428]^T\ \mathrm{km}$. -/
def earthInitPos : Fin 2 → ℝ :=
  ![-140699693, -51614428]

/-- Unfolding of `earthInitPos`. -/
lemma earthInitPos_def : earthInitPos = ![-140699693, -51614428] := rfl

/-- First coordinate of `earthInitPos`. -/
@[simp, grind =]
lemma earthInitPos_zero : earthInitPos 0 = -140699693 := rfl

/-- Second coordinate of `earthInitPos`. -/
@[simp, grind =]
lemma earthInitPos_one : earthInitPos 1 = -51614428 := rfl

/-- Ecliptic-projected Earth initial velocity vector
$\bm{v}_{\oplus} = [9.774596, -28.07828]^T\ \mathrm{km}/\mathrm{s}$. -/
def earthInitVel : Fin 2 → ℝ :=
  ![9.774596, -28.07828]

/-- Unfolding of `earthInitVel`. -/
lemma earthInitVel_def : earthInitVel = ![9.774596, -28.07828] := rfl

/-- First coordinate of `earthInitVel`. -/
@[simp, grind =]
lemma earthInitVel_zero : earthInitVel 0 = 9.774596 := rfl

/-- Second coordinate of `earthInitVel`. -/
@[simp, grind =]
lemma earthInitVel_one : earthInitVel 1 = -28.07828 := rfl

/-- Ecliptic-projected Mars target position vector
$\bm{r}_{\mathrm{Mars}} = [-172682023, 176959469]^T\ \mathrm{km}$. -/
def marsFinalPos : Fin 2 → ℝ :=
  ![-172682023, 176959469]

/-- Unfolding of `marsFinalPos`. -/
lemma marsFinalPos_def : marsFinalPos = ![-172682023, 176959469] := rfl

/-- First coordinate of `marsFinalPos`. -/
@[simp, grind =]
lemma marsFinalPos_zero : marsFinalPos 0 = -172682023 := rfl

/-- Second coordinate of `marsFinalPos`. -/
@[simp, grind =]
lemma marsFinalPos_one : marsFinalPos 1 = 176959469 := rfl

/-- Ecliptic-projected Mars target velocity vector
$\bm{v}_{\mathrm{Mars}} = [-16.427384, -14.860506]^T\ \mathrm{km}/\mathrm{s}$. -/
def marsFinalVel : Fin 2 → ℝ :=
  ![-16.427384, -14.860506]

/-- Unfolding of `marsFinalVel`. -/
lemma marsFinalVel_def : marsFinalVel = ![-16.427384, -14.860506] := rfl

/-- First coordinate of `marsFinalVel`. -/
@[simp, grind =]
lemma marsFinalVel_zero : marsFinalVel 0 = -16.427384 := rfl

/-- Second coordinate of `marsFinalVel`. -/
@[simp, grind =]
lemma marsFinalVel_one : marsFinalVel 1 = -14.860506 := rfl

/-- Terminal penalty weight $c_f = 10^6$ in the Earth–Mars transfer objective. -/
def earthMarsFinalWeight : ℝ := 1e6

/-- Unfolding of `earthMarsFinalWeight`. -/
lemma earthMarsFinalWeight_def : earthMarsFinalWeight = 1e6 := rfl

/-- Length scale factor $L_{\mathrm{sf}} = 10^8\ \mathrm{km}$ for non-dimensionalization. -/
def earthMarsLengthScale : ℝ := 1e8

/-- Unfolding of `earthMarsLengthScale`. -/
lemma earthMarsLengthScale_def : earthMarsLengthScale = 1e8 := rfl

/-- Time scale factor $T_{\mathrm{sf}} = 10^6\ \mathrm{s}$ for non-dimensionalization. -/
def earthMarsTimeScale : ℝ := 1e6

/-- Unfolding of `earthMarsTimeScale`. -/
lemma earthMarsTimeScale_def : earthMarsTimeScale = 1e6 := rfl

/-- Unscented transform scaling parameter $\kappa = 2$ for the Earth–Mars benchmark. -/
def earthMarsKappa : ℝ := 2

/-- Unfolding of `earthMarsKappa`. -/
lemma earthMarsKappa_def : earthMarsKappa = 2 := rfl

/-- Mass-leak regularization parameter $\epsilon = 10^{-6}$ for the Earth–Mars benchmark. -/
def earthMarsMassLeakEps : ℝ := 1e-6

/-- Unfolding of `earthMarsMassLeakEps`. -/
lemma earthMarsMassLeakEps_def : earthMarsMassLeakEps = 1e-6 := rfl

/-- The Earth–Mars benchmark process-noise covariance matrix is strictly positive definite. -/
theorem posDef_earthMarsCovR :
    (lowThrustCovR earthMarsSigmaRSq earthMarsSigmaVSq).PosDef :=
  posDef_lowThrustCovR (by norm_num [earthMarsSigmaRSq_def])
    (by norm_num [earthMarsSigmaVSq_def])

/-- The Earth departure position vector is nonzero (bounded away from the Sun). -/
theorem earthInitPos_ne_zero : earthInitPos ≠ 0 := by
  intro h
  have h0 : earthInitPos 0 = 0 := congrFun h 0
  norm_num [earthInitPos_zero] at h0

/-- The Mars arrival position vector is nonzero (bounded away from the Sun). -/
theorem marsFinalPos_ne_zero : marsFinalPos ≠ 0 := by
  intro h
  have h0 : marsFinalPos 0 = 0 := congrFun h 0
  norm_num [marsFinalPos_zero] at h0

/-- Non-dimensional state scaling map for length scale $L_{\mathrm{sf}}$ and time scale
$T_{\mathrm{sf}}$: $\tilde{\bm{r}} = \bm{r} / L_{\mathrm{sf}}$,
$\tilde{\bm{v}} = (T_{\mathrm{sf}} / L_{\mathrm{sf}}) \bm{v}$. -/
noncomputable def scaleState (Lsf Tsf : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  lowThrustState ((1 / Lsf) • lowThrustPos x) ((Tsf / Lsf) • lowThrustVel x)

/-- Function-level unfolding of `scaleState`. -/
lemma scaleState_def (Lsf Tsf : ℝ) :
    scaleState Lsf Tsf = fun x ↦
      lowThrustState ((1 / Lsf) • lowThrustPos x) ((Tsf / Lsf) • lowThrustVel x) := rfl

/-- Pointwise evaluation of `scaleState`. -/
@[simp, grind =]
lemma scaleState_apply (Lsf Tsf : ℝ) (x : Fin 4 → ℝ) :
    scaleState Lsf Tsf x =
      lowThrustState ((1 / Lsf) • lowThrustPos x) ((Tsf / Lsf) • lowThrustVel x) := rfl

/-- Non-dimensional thrust acceleration scaling map for length scale $L_{\mathrm{sf}}$ and time
scale $T_{\mathrm{sf}}$: $\tilde{\bm{u}} = (T_{\mathrm{sf}}^2 / L_{\mathrm{sf}}) \bm{u}$. -/
noncomputable def scaleControl (Lsf Tsf : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (Tsf ^ 2 / Lsf) • u

/-- Function-level unfolding of `scaleControl`. -/
lemma scaleControl_def (Lsf Tsf : ℝ) :
    scaleControl Lsf Tsf = fun u ↦ (Tsf ^ 2 / Lsf) • u := rfl

/-- Pointwise evaluation of `scaleControl`. -/
@[simp, grind =]
lemma scaleControl_apply (Lsf Tsf : ℝ) (u : Fin 2 → ℝ) :
    scaleControl Lsf Tsf u = (Tsf ^ 2 / Lsf) • u := rfl

/-- Non-dimensional gravitational parameter scaling for length scale $L_{\mathrm{sf}}$ and time
scale $T_{\mathrm{sf}}$: $\tilde{\mu} = (T_{\mathrm{sf}}^2 / L_{\mathrm{sf}}^3) \mu$. -/
noncomputable def scaleGM (Lsf Tsf μ : ℝ) : ℝ :=
  (Tsf ^ 2 / Lsf ^ 3) * μ

/-- Function-level unfolding of `scaleGM`. -/
lemma scaleGM_def (Lsf Tsf : ℝ) :
    scaleGM Lsf Tsf = fun μ ↦ (Tsf ^ 2 / Lsf ^ 3) * μ := rfl

/-- Pointwise evaluation of `scaleGM`. -/
@[simp, grind =]
lemma scaleGM_apply (Lsf Tsf μ : ℝ) :
    scaleGM Lsf Tsf μ = (Tsf ^ 2 / Lsf ^ 3) * μ := rfl

/-- Exact non-dimensional scaling invariance of the planar two-body low-thrust ODE: if
$\gamma(t)$ satisfies the dimensional equations of motion with gravitational parameter $\mu$ and
control $\bm{u}$ at $t = T_{\mathrm{sf}} \tau$, then the scaled trajectory
$\tilde{\gamma}(\tau) =
\mathrm{scaleState}(L_{\mathrm{sf}}, T_{\mathrm{sf}}, \gamma(T_{\mathrm{sf}} \tau))$
satisfies the identical two-body equations of motion with scaled gravitational parameter
$\tilde{\mu} = (T_{\mathrm{sf}}^2 / L_{\mathrm{sf}}^3) \mu$ and scaled control
$\tilde{\bm{u}} = (T_{\mathrm{sf}}^2 / L_{\mathrm{sf}}) \bm{u}$ for any $L_{\mathrm{sf}} > 0$. -/
theorem hasDerivAt_scaleState_twoBody {Lsf Tsf μ τ : ℝ} {γ : ℝ → Fin 4 → ℝ} {u : Fin 2 → ℝ}
    (hL : 0 < Lsf)
    (hγ : HasDerivAt γ (lowThrustVectorField μ (γ (Tsf * τ)) u) (Tsf * τ)) :
    HasDerivAt (fun s ↦ scaleState Lsf Tsf (γ (Tsf * s)))
      (lowThrustVectorField (scaleGM Lsf Tsf μ)
        (scaleState Lsf Tsf (γ (Tsf * τ))) (scaleControl Lsf Tsf u)) τ := by
  have hcomp : HasDerivAt (fun s ↦ γ (Tsf * s))
      (Tsf • lowThrustVectorField μ (γ (Tsf * τ)) u) τ := by
    have hmul : HasDerivAt (fun s : ℝ ↦ Tsf * s) Tsf τ := by
      simpa using (hasDerivAt_id τ).const_mul Tsf
    simpa [Function.comp_def] using hγ.scomp τ hmul
  have hpi := hasDerivAt_pi.mp hcomp
  have hnorm : vecNorm2 ((1 / Lsf) • lowThrustPos (γ (Tsf * τ))) =
      (1 / Lsf) * vecNorm2 (lowThrustPos (γ (Tsf * τ))) := by
    rw [vecNorm2_smul, abs_of_pos (one_div_pos.mpr hL)]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h0 := (hpi 0).const_mul (1 / Lsf)
    convert h0 using 1
    · ext s
      simp [Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.zero_eta, Fin.isValue, lowThrustVectorField_apply, scaleState_apply,
        lowThrustState_zero, lowThrustVel_lowThrustState, Pi.smul_apply, smul_eq_mul,
        lowThrustVel_zero]
      ring
  · have h1 := (hpi 1).const_mul (1 / Lsf)
    convert h1 using 1
    · ext s
      simp [Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.mk_one, Fin.isValue, lowThrustVectorField_apply, scaleState_apply,
        lowThrustState_one, lowThrustVel_lowThrustState, Pi.smul_apply, smul_eq_mul,
        lowThrustVel_one]
      ring
  · have h2 := (hpi 2).const_mul (Tsf / Lsf)
    convert h2 using 1
    · ext s
      simp [Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.reduceFinMk, Fin.isValue, lowThrustVectorField_apply, scaleState_apply,
        scaleGM_apply, scaleControl_apply, lowThrustState_two, lowThrustPos_lowThrustState,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, lowThrustPos_zero, hnorm]
      by_cases hr : vecNorm2 (lowThrustPos (γ (Tsf * τ))) = 0
      · have hr0 : γ (Tsf * τ) 0 = 0 := by
          have hv0 := (vecNorm2_eq_zero_iff (lowThrustPos (γ (Tsf * τ)))).mp hr
          simpa [lowThrustPos_zero] using congrFun hv0 0
        simp [hr0]
        ring
      · have hLne : Lsf ≠ 0 := ne_of_gt hL
        field_simp [hLne, hr]
  · have h3 := (hpi 3).const_mul (Tsf / Lsf)
    convert h3 using 1
    · ext s
      simp [Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.reduceFinMk, Fin.isValue, lowThrustVectorField_apply, scaleState_apply,
        scaleGM_apply, scaleControl_apply, lowThrustState_three, lowThrustPos_lowThrustState,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, lowThrustPos_one, hnorm]
      by_cases hr : vecNorm2 (lowThrustPos (γ (Tsf * τ))) = 0
      · have hr1 : γ (Tsf * τ) 1 = 0 := by
          have hv0 := (vecNorm2_eq_zero_iff (lowThrustPos (γ (Tsf * τ)))).mp hr
          simpa [lowThrustPos_one] using congrFun hv0 1
        simp [hr1]
        ring
      · have hLne : Lsf ≠ 0 := ne_of_gt hL
        field_simp [hLne, hr]

/-- Helper upper bound on Earth's initial heliocentric orbital radius:
$\|\bm{r}_{\oplus}\| < 1.5 \times 10^8\ \mathrm{km}$. -/
private lemma vecNorm2_earthInitPos_lt : vecNorm2 earthInitPos < 1.5e8 := by
  rw [vecNorm2_apply, vecNormSq2_apply, earthInitPos_zero, earthInitPos_one]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Helper upper bound on Mars's final heliocentric orbital radius:
$\|\bm{r}_{\mathrm{Mars}}\| < 2.5 \times 10^8\ \mathrm{km}$. -/
private lemma vecNorm2_marsFinalPos_lt : vecNorm2 marsFinalPos < 2.5e8 := by
  rw [vecNorm2_apply, vecNormSq2_apply, marsFinalPos_zero, marsFinalPos_one]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Helper lower bound on Mars's final heliocentric orbital radius:
$2.47 \times 10^8\ \mathrm{km} < \|\bm{r}_{\mathrm{Mars}}\|$. -/
private lemma vecNorm2_marsFinalPos_gt : 2.47e8 < vecNorm2 marsFinalPos := by
  rw [vecNorm2_apply, vecNormSq2_apply, marsFinalPos_zero, marsFinalPos_one]
  exact Real.lt_sqrt (by norm_num) |>.mpr (by norm_num)

/-- Earth's initial state in the benchmark lies on a bound heliocentric orbit
($E(\bm{x}_{\oplus}) < 0$). -/
theorem earthInit_specificOrbitalEnergy_neg :
    specificOrbitalEnergy sunGM (lowThrustState earthInitPos earthInitVel) < 0 := by
  rw [specificOrbitalEnergy_apply, lowThrustPos_lowThrustState, lowThrustVel_lowThrustState]
  have hrpos : 0 < vecNorm2 earthInitPos := (vecNorm2_pos_iff _).mpr earthInitPos_ne_zero
  have hrlt : vecNorm2 earthInitPos < 1.5e8 := vecNorm2_earthInitPos_lt
  have hpot : sunGM / 1.5e8 < sunGM / vecNorm2 earthInitPos :=
    div_lt_div_of_pos_left (by norm_num [sunGM_def]) hrpos hrlt
  have hkin : vecNormSq2 earthInitVel / 2 < sunGM / 1.5e8 := by
    norm_num [vecNormSq2_apply, earthInitVel_zero, earthInitVel_one, sunGM_def]
  linarith

/-- Mars's target state in the benchmark lies on a bound heliocentric orbit
($E(\bm{x}_{\mathrm{Mars}}) < 0$). -/
theorem marsFinal_specificOrbitalEnergy_neg :
    specificOrbitalEnergy sunGM (lowThrustState marsFinalPos marsFinalVel) < 0 := by
  rw [specificOrbitalEnergy_apply, lowThrustPos_lowThrustState, lowThrustVel_lowThrustState]
  have hrpos : 0 < vecNorm2 marsFinalPos := (vecNorm2_pos_iff _).mpr marsFinalPos_ne_zero
  have hrlt : vecNorm2 marsFinalPos < 2.5e8 := vecNorm2_marsFinalPos_lt
  have hpot : sunGM / 2.5e8 < sunGM / vecNorm2 marsFinalPos :=
    div_lt_div_of_pos_left (by norm_num [sunGM_def]) hrpos hrlt
  have hkin : vecNormSq2 marsFinalVel / 2 < sunGM / 2.5e8 := by
    norm_num [vecNormSq2_apply, marsFinalVel_zero, marsFinalVel_one, sunGM_def]
  linarith

/-- The Mars arrival orbit has strictly higher specific heliocentric orbital energy than the
Earth departure orbit ($E(\bm{x}_{\oplus}) < E(\bm{x}_{\mathrm{Mars}})$), so the transfer
requires a net positive orbital energy increase. -/
theorem earthInit_specificOrbitalEnergy_lt_marsFinal :
    specificOrbitalEnergy sunGM (lowThrustState earthInitPos earthInitVel) <
      specificOrbitalEnergy sunGM (lowThrustState marsFinalPos marsFinalVel) := by
  rw [specificOrbitalEnergy_apply, specificOrbitalEnergy_apply,
    lowThrustPos_lowThrustState, lowThrustVel_lowThrustState,
    lowThrustPos_lowThrustState, lowThrustVel_lowThrustState]
  have hrEpos : 0 < vecNorm2 earthInitPos := (vecNorm2_pos_iff _).mpr earthInitPos_ne_zero
  have hpotE : sunGM / 1.5e8 < sunGM / vecNorm2 earthInitPos :=
    div_lt_div_of_pos_left (by norm_num [sunGM_def]) hrEpos vecNorm2_earthInitPos_lt
  have hpotM : sunGM / vecNorm2 marsFinalPos < sunGM / 2.47e8 :=
    div_lt_div_of_pos_left (by norm_num [sunGM_def]) (by norm_num) vecNorm2_marsFinalPos_gt
  have hgap : vecNormSq2 earthInitVel / 2 - sunGM / 1.5e8 <
      vecNormSq2 marsFinalVel / 2 - sunGM / 2.47e8 := by
    norm_num [vecNormSq2_apply, earthInitVel_zero, earthInitVel_one,
      marsFinalVel_zero, marsFinalVel_one, sunGM_def]
  linarith

end EarthMarsBenchmark

end Papers.arxiv_2202_12158
