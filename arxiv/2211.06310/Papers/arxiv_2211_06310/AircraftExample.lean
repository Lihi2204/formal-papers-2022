module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Schieni, Chengwei Zhao, Michael
   Malisoff, Laurent Burlion, "Reference Governor Design in the Presence of Uncertain Polynomial
   Constraints", arXiv:2211.06310 (v2), https://arxiv.org/abs/2211.06310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.RobustOutputSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_06310.UncertainConstraints

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Numerical Example: Aircraft Longitudinal Dynamics

This module formalizes the aircraft longitudinal control numerical example from Section 4 of
Schieni, Zhao, Malisoff, and Burlion (`arXiv:2211.06310v2`), together with constructive
counterexamples documenting three typographical discrepancies in the compiled preprint.

## Main declarations

- `Papers.arxiv_2211_06310.aircraftD1`, `Papers.arxiv_2211_06310.aircraftD2`,
  `Papers.arxiv_2211_06310.aircraftJ`, `Papers.arxiv_2211_06310.aircraftL0Nom`,
  `Papers.arxiv_2211_06310.aircraftL1Nom`, `Papers.arxiv_2211_06310.aircraftL3Nom`,
  `Papers.arxiv_2211_06310.aircraftKp`, `Papers.arxiv_2211_06310.aircraftKd`,
  `Papers.arxiv_2211_06310.aircraftTs`, `Papers.arxiv_2211_06310.aircraftUMax`,
  `Papers.arxiv_2211_06310.aircraftAlphaMin`, `Papers.arxiv_2211_06310.aircraftAlphaMax`:
  nominal physical parameters, dynamic-inversion gains, sampling period, and actuator/stall
  constraint bounds from Section 4.
- `Papers.arxiv_2211_06310.aircraftLift`,
  `Papers.arxiv_2211_06310.dynamicInversionControl`,
  `Papers.arxiv_2211_06310.aircraftClosedLoop_accel_cancellation`,
  `Papers.arxiv_2211_06310.aircraftF`, `Papers.arxiv_2211_06310.aircraftG`,
  `Papers.arxiv_2211_06310.aircraftG_eq_aircraftF_mulVec_e0`,
  `Papers.arxiv_2211_06310.aircraftF_mul_integral_exp`:
  cubic aerodynamic lift model, dynamic-inversion control law, exact cancellation of nonlinear
  lift in pitch acceleration, continuous-time closed-loop state-space matrices, and the exact
  zero-order-hold matrix exponential integral identity.
- `Papers.arxiv_2211_06310.repairedLiftEstimator`,
  `Papers.arxiv_2211_06310.repairedLiftEstimator_eq_of_const_lift`:
  repaired algebraic integral lift estimator over $[t - T, t]$ and proof via double integration
  by parts that it recovers a constant aerodynamic acceleration term exactly.
- `Papers.arxiv_2211_06310.aircraftA`, `Papers.arxiv_2211_06310.aircraftB`,
  `Papers.arxiv_2211_06310.aircraftBw`,
  `Papers.arxiv_2211_06310.aircraftA_isSchurStable`,
  `Papers.arxiv_2211_06310.aircraftThetaNom`, `Papers.arxiv_2211_06310.aircraftThetaMin`,
  `Papers.arxiv_2211_06310.aircraftThetaMax`,
  `Papers.arxiv_2211_06310.aircraftPolyConstraint`,
  `Papers.arxiv_2211_06310.aircraftPolyConstraint_polyEval_iff`,
  `Papers.arxiv_2211_06310.aircraft_vertexConstraint_equivalence`,
  `Papers.arxiv_2211_06310.aircraft_zero_mem_paramBox_feasible`:
  discretized state-space matrices, quadratic Lyapunov proof of Schur stability of `aircraftA`,
  instantiation of `UncertainPolyConstraint 3 3 4 3` over the $\pm 20\%$ parameter box, exact
  vertex-constraint reduction, and strict interior feasibility at the origin.
- `Papers.arxiv_2211_06310.unshiftedLiftEstimator`,
  `Papers.arxiv_2211_06310.erratum_eq29_unshifted_kernel_counterexample`,
  `Papers.arxiv_2211_06310.erratum_eq8_sigma_dim_counterexample`,
  `Papers.arxiv_2211_06310.erratum_eq21_dim_counterexample`:
  constructive counterexamples for the compiled source discrepancies in `arXiv:2211.06310v2`.

## Source correspondence

Formalizes Section 4 of `Main.tex` (`arXiv:2211.06310v2`) under
standard Lean axioms:
- Eq. (28): `aircraftLift` and physical constants.
- Eq. (29) (`\label{MFC_estimation}`, repaired with $t - \sigma$): `repairedLiftEstimator`,
  `repairedLiftEstimator_eq_of_const_lift`.
- Eq. (30): `dynamicInversionControl`,
  `aircraftClosedLoop_accel_cancellation`, `aircraftF`, `aircraftG`,
  `aircraftG_eq_aircraftF_mulVec_e0`, `aircraftF_mul_integral_exp`.
- Eq. (31) and Section 4 uncertain polynomial constraints: `aircraftA`,
  `aircraftB`, `aircraftBw`, `aircraftA_isSchurStable`, `aircraftPolyConstraint`,
  `aircraftPolyConstraint_polyEval_iff`, `aircraft_vertexConstraint_equivalence`,
  `aircraft_zero_mem_paramBox_feasible`.
- Compiled source discrepancies in `arXiv:2211.06310v2`:
  `erratum_eq29_unshifted_kernel_counterexample` (Eq. (29)),
  `erratum_eq8_sigma_dim_counterexample` (Eq. (8)),
  `erratum_eq21_dim_counterexample` (Eq. (21)).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06310

open scoped Matrix

/-! ### 1. Aircraft Longitudinal Dynamics and Dynamic Inversion Cancellation -/

section Dynamics

/-- Moment arm $d_1 = 8\ \mathrm{m}$ from the center of mass to the main wing. -/
def aircraftD1 : ℝ := 8

/-- Definitional unfolding of `aircraftD1`. -/
theorem aircraftD1_def : aircraftD1 = 8 := by rfl

/-- Moment arm $d_2 = 40\ \mathrm{m}$ from the center of mass to the tail elevator. -/
def aircraftD2 : ℝ := 40

/-- Definitional unfolding of `aircraftD2`. -/
theorem aircraftD2_def : aircraftD2 = 40 := by rfl

/-- Longitudinal moment of inertia $J = 4.5 \times 10^6\ \mathrm{N\,m^2}$. -/
def aircraftJ : ℝ := 4.5e6

/-- Definitional unfolding of `aircraftJ`. -/
theorem aircraftJ_def : aircraftJ = 4.5e6 := by rfl

/-- Nominal zero-angle lift coefficient $l_0 = 2.5 \times 10^5\ \mathrm{N}$. -/
def aircraftL0Nom : ℝ := 2.5e5

/-- Definitional unfolding of `aircraftL0Nom`. -/
theorem aircraftL0Nom_def : aircraftL0Nom = 2.5e5 := by rfl

/-- Nominal linear lift slope $l_1 = 8.6 \times 10^6\ \mathrm{N/rad}$. -/
def aircraftL1Nom : ℝ := 8.6e6

/-- Definitional unfolding of `aircraftL1Nom`. -/
theorem aircraftL1Nom_def : aircraftL1Nom = 8.6e6 := by rfl

/-- Nominal cubic stall coefficient $l_3 = 4.35 \times 10^7\ \mathrm{N/rad^3}$. -/
def aircraftL3Nom : ℝ := 4.35e7

/-- Definitional unfolding of `aircraftL3Nom`. -/
theorem aircraftL3Nom_def : aircraftL3Nom = 4.35e7 := by rfl

/-- Dynamic-inversion proportional gain $k_p = 5.2 \times 10^7$. -/
def aircraftKp : ℝ := 5.2e7

/-- Definitional unfolding of `aircraftKp`. -/
theorem aircraftKp_def : aircraftKp = 5.2e7 := by rfl

/-- Dynamic-inversion derivative gain $k_d = 7.6 \times 10^6$. -/
def aircraftKd : ℝ := 7.6e6

/-- Definitional unfolding of `aircraftKd`. -/
theorem aircraftKd_def : aircraftKd = 7.6e6 := by rfl

/-- Discretization sampling period $T_s = 0.01\ \mathrm{s}$. -/
def aircraftTs : ℝ := 0.01

/-- Definitional unfolding of `aircraftTs`. -/
theorem aircraftTs_def : aircraftTs = 0.01 := by rfl

/-- Maximum elevator control force magnitude $u_{\max} = 4 \times 10^5\ \mathrm{N}$. -/
def aircraftUMax : ℝ := 4e5

/-- Definitional unfolding of `aircraftUMax`. -/
theorem aircraftUMax_def : aircraftUMax = 4e5 := by rfl

/-- Lower angle-of-attack stall bound $\alpha_{\min} = -0.2 \cdot \frac{\pi}{180}\ \mathrm{rad}$.
-/
def aircraftAlphaMin : ℝ := -0.2 * Real.pi / 180

/-- Definitional unfolding of `aircraftAlphaMin`. -/
theorem aircraftAlphaMin_def : aircraftAlphaMin = -0.2 * Real.pi / 180 := by rfl

/-- Upper angle-of-attack stall bound $\alpha_{\max} = 14.7 \cdot \frac{\pi}{180}\ \mathrm{rad}$.
-/
def aircraftAlphaMax : ℝ := 14.7 * Real.pi / 180

/-- Definitional unfolding of `aircraftAlphaMax`. -/
theorem aircraftAlphaMax_def : aircraftAlphaMax = 14.7 * Real.pi / 180 := by rfl

/-- Cubic aerodynamic lift model $L(\alpha) = l_0 + l_1 \alpha - l_3 \alpha^3$. -/
def aircraftLift (l₀ l₁ l₃ α : ℝ) : ℝ :=
  l₀ + l₁ * α - l₃ * α ^ 3

/-- Definitional unfolding of `aircraftLift`. -/
theorem aircraftLift_def (l₀ l₁ l₃ α : ℝ) :
    aircraftLift l₀ l₁ l₃ α = l₀ + l₁ * α - l₃ * α ^ 3 := by rfl

@[simp]
theorem aircraftLift_apply (l₀ l₁ l₃ α : ℝ) :
    aircraftLift l₀ l₁ l₃ α = l₀ + l₁ * α - l₃ * α ^ 3 := by rfl

/-- Dynamic-inversion elevator control law
$u = -k_p (\alpha + v) - k_d \dot{\alpha} + \frac{d_1}{d_2} \hat{L}$. -/
def dynamicInversionControl (d₁ d₂ kp kd α dα v Lhat : ℝ) : ℝ :=
  -kp * (α + v) - kd * dα + (d₁ / d₂) * Lhat

/-- Definitional unfolding of `dynamicInversionControl`. -/
theorem dynamicInversionControl_def (d₁ d₂ kp kd α dα v Lhat : ℝ) :
    dynamicInversionControl d₁ d₂ kp kd α dα v Lhat =
      -kp * (α + v) - kd * dα + (d₁ / d₂) * Lhat := by rfl

@[simp]
theorem dynamicInversionControl_apply (d₁ d₂ kp kd α dα v Lhat : ℝ) :
    dynamicInversionControl d₁ d₂ kp kd α dα v Lhat =
      -kp * (α + v) - kd * dα + (d₁ / d₂) * Lhat := by rfl

/-- Substituting `dynamicInversionControl` with exact lift estimate $\hat{L} = L(\alpha)$ into
the pitch acceleration $\ddot{\alpha} = -\frac{d_1}{J} L(\alpha) + \frac{d_2}{J} u$ cancels the
nonlinear lift term identically. -/
theorem aircraftClosedLoop_accel_cancellation {d₁ d₂ J kp kd l₀ l₁ l₃ α dα v Lhat : ℝ}
    (hd₂ : d₂ ≠ 0) (hJ : J ≠ 0) (hL : Lhat = aircraftLift l₀ l₁ l₃ α) :
    -(d₁ / J) * aircraftLift l₀ l₁ l₃ α +
        (d₂ / J) * dynamicInversionControl d₁ d₂ kp kd α dα v Lhat =
      -(d₂ * kp / J) * α - (d₂ * kd / J) * dα - (d₂ * kp / J) * v := by
  rw [hL, dynamicInversionControl_apply]
  field_simp [hd₂, hJ]
  ring

/-- Continuous-time pre-stabilized state matrix $F$ for state $x = [\alpha, \dot{\alpha}]^\top$. -/
def aircraftF : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1], ![-(40 * 5.2e7 / 4.5e6), -(40 * 7.6e6 / 4.5e6)]]

/-- Definitional unfolding of `aircraftF`. -/
theorem aircraftF_def :
    aircraftF = ![![0, 1], ![-(40 * 5.2e7 / 4.5e6), -(40 * 7.6e6 / 4.5e6)]] := by rfl

/-- Continuous-time pre-stabilized input matrix $G$ for scalar reference $v$. -/
def aircraftG : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![0], ![-(40 * 5.2e7 / 4.5e6)]]

/-- Definitional unfolding of `aircraftG`. -/
theorem aircraftG_def :
    aircraftG = ![![0], ![-(40 * 5.2e7 / 4.5e6)]] := by rfl

/-- Exact column relation $G e_0 = F e_0$, reflecting the symmetric appearance of $\alpha + v$
in the dynamic-inversion control law. -/
theorem aircraftG_eq_aircraftF_mulVec_e0 :
    aircraftG *ᵥ ![1] = aircraftF *ᵥ ![1, 0] := by
  ext i
  fin_cases i <;>
    simp [aircraftF_def, aircraftG_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

open scoped Matrix.Norms.Frobenius in
/-- Exact zero-order-hold matrix exponential integral identity
$F \int_0^{T_s} e^{\ell F}\,d\ell = e^{T_s F} - I$. -/
theorem aircraftF_mul_integral_exp :
    aircraftF * (∫ ℓ in (0 : ℝ)..aircraftTs, NormedSpace.exp (ℓ • aircraftF)) =
      NormedSpace.exp (aircraftTs • aircraftF) - 1 := by
  have hcomm :
      (∫ ℓ in (0 : ℝ)..aircraftTs, aircraftF * NormedSpace.exp (ℓ • aircraftF)) =
        aircraftF * (∫ ℓ in (0 : ℝ)..aircraftTs, NormedSpace.exp (ℓ • aircraftF)) :=
    ContinuousLinearMap.intervalIntegral_comp_comm
      (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ aircraftF))
      (Continuous.intervalIntegrable (by fun_prop) 0 aircraftTs)
  have hderiv : ∀ ℓ ∈ Set.uIcc (0 : ℝ) aircraftTs,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • aircraftF))
        (aircraftF * NormedSpace.exp (ℓ • aircraftF)) ℓ :=
    fun ℓ _ ↦ hasDerivAt_exp_smul_const' aircraftF ℓ
  rw [← hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 aircraftTs),
    zero_smul, NormedSpace.exp_zero]

end Dynamics

/-! ### 2. Algebraic Integral Lift Estimator (Repaired Eq. (29)) -/

section LiftEstimator

/-- Repaired algebraic integral estimator over $[t - T, t]$ for the aerodynamic pitch
acceleration $F_y = -\frac{d_1}{J} L(\alpha)$, using the shifted lag variable $t - \sigma$:
$$-\frac{d_1}{J}\hat{L}(t) = \frac{120}{2 T^5} \int_{t-T}^t
  \Bigl(\bigl[(T - (t - \sigma))^2 - 4(t - \sigma)(T - (t - \sigma)) +
    (t - \sigma)^2\bigr]\alpha(\sigma)
  - \frac{d_2}{2J}(t - \sigma)^2 (T - (t - \sigma))^2 u(\sigma)\Bigr)\,d\sigma.$$ -/
def repairedLiftEstimator (_d₁ d₂ J T t : ℝ) (α u : ℝ → ℝ) : ℝ :=
  (120 / (2 * T ^ 5)) * ∫ σ in (t - T)..t,
    (((T - (t - σ)) ^ 2 - 4 * (t - σ) * (T - (t - σ)) + (t - σ) ^ 2) * α σ -
      (d₂ / (2 * J)) * (t - σ) ^ 2 * (T - (t - σ)) ^ 2 * u σ)

/-- Definitional unfolding of `repairedLiftEstimator`. -/
theorem repairedLiftEstimator_def (d₁ d₂ J T t : ℝ) (α u : ℝ → ℝ) :
    repairedLiftEstimator d₁ d₂ J T t α u =
      (120 / (2 * T ^ 5)) * ∫ σ in (t - T)..t,
        (((T - (t - σ)) ^ 2 - 4 * (t - σ) * (T - (t - σ)) + (t - σ) ^ 2) * α σ -
          (d₂ / (2 * J)) * (t - σ) ^ 2 * (T - (t - σ)) ^ 2 * u σ) := by rfl

private def estKernel (T t σ : ℝ) : ℝ :=
  (t - σ) ^ 2 * (T - (t - σ)) ^ 2

private def estKernelDeriv (T t σ : ℝ) : ℝ :=
  -2 * (t - σ) * (T - (t - σ)) * (T - 2 * (t - σ))

private def estKernelDeriv2 (T t σ : ℝ) : ℝ :=
  2 * ((T - (t - σ)) ^ 2 - 4 * (t - σ) * (T - (t - σ)) + (t - σ) ^ 2)

private lemma hasDerivAt_estKernel (T t σ : ℝ) :
    HasDerivAt (estKernel T t) (estKernelDeriv T t σ) σ := by
  unfold estKernel estKernelDeriv
  have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (0 - 1) σ :=
    (hasDerivAt_const σ t).sub (hasDerivAt_id σ)
  have h2 : HasDerivAt (fun x : ℝ ↦ T - (t - x)) (0 - (0 - 1)) σ :=
    (hasDerivAt_const σ T).sub h1
  have h1sq : HasDerivAt (fun x : ℝ ↦ (t - x) ^ 2) (2 * (t - σ) ^ (2 - 1) * (0 - 1)) σ :=
    h1.pow 2
  have h2sq : HasDerivAt (fun x : ℝ ↦ (T - (t - x)) ^ 2)
      (2 * (T - (t - σ)) ^ (2 - 1) * (0 - (0 - 1))) σ :=
    h2.pow 2
  convert h1sq.mul h2sq using 1
  ring

private lemma hasDerivAt_estKernelDeriv (T t σ : ℝ) :
    HasDerivAt (estKernelDeriv T t) (estKernelDeriv2 T t σ) σ := by
  unfold estKernelDeriv estKernelDeriv2
  have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (0 - 1) σ :=
    (hasDerivAt_const σ t).sub (hasDerivAt_id σ)
  have h2 : HasDerivAt (fun x : ℝ ↦ T - (t - x)) (0 - (0 - 1)) σ :=
    (hasDerivAt_const σ T).sub h1
  have h3 : HasDerivAt (fun x : ℝ ↦ T - 2 * (t - x)) (0 - 2 * (0 - 1)) σ :=
    (hasDerivAt_const σ T).sub (h1.const_mul 2)
  have h12 : HasDerivAt (fun x : ℝ ↦ -2 * (t - x) * (T - (t - x)))
      ((-2 * (0 - 1)) * (T - (t - σ)) + (-2 * (t - σ)) * (0 - (0 - 1))) σ :=
    (h1.const_mul (-2)).mul h2
  convert h12.mul h3 using 1
  ring

private lemma integral_estKernel (T t : ℝ) :
    ∫ σ in (t - T)..t, estKernel T t σ = T ^ 5 / 30 := by
  let F : ℝ → ℝ := fun σ ↦
    -(1 / 3) * T ^ 2 * (t - σ) ^ 3 + (1 / 2) * T * (t - σ) ^ 4 - (1 / 5) * (t - σ) ^ 5
  have hF : ∀ σ ∈ Set.uIcc (t - T) t, HasDerivAt F (estKernel T t σ) σ := by
    intro σ _
    dsimp only [F]
    unfold estKernel
    have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (0 - 1) σ :=
      (hasDerivAt_const σ t).sub (hasDerivAt_id σ)
    have h3 : HasDerivAt (fun x : ℝ ↦ (t - x) ^ 3) (3 * (t - σ) ^ (3 - 1) * (0 - 1)) σ :=
      h1.pow 3
    have h4 : HasDerivAt (fun x : ℝ ↦ (t - x) ^ 4) (4 * (t - σ) ^ (4 - 1) * (0 - 1)) σ :=
      h1.pow 4
    have h5 : HasDerivAt (fun x : ℝ ↦ (t - x) ^ 5) (5 * (t - σ) ^ (5 - 1) * (0 - 1)) σ :=
      h1.pow 5
    convert ((h3.const_mul (-(1 / 3) * T ^ 2)).add (h4.const_mul ((1 / 2) * T))).sub
      (h5.const_mul (1 / 5)) using 1
    ring
  have hint : IntervalIntegrable (estKernel T t) MeasureTheory.volume (t - T) t :=
    Continuous.intervalIntegrable (by unfold estKernel; fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  ring

/-- On a receding-horizon window $[t - T, t]$ ($T > 0$) where $\ddot{\alpha}(\sigma) = F_y +
\frac{d_2}{J} u(\sigma)$ for a constant $F_y$, the repaired algebraic integral estimator
recovers $F_y$ identically. -/
theorem repairedLiftEstimator_eq_of_const_lift {d₁ d₂ J T t Fy : ℝ} {α u : ℝ → ℝ}
    (hT : 0 < T) (hJ : J ≠ 0) (hα : ContDiff ℝ 2 α) (hu : Continuous u)
    (hode : ∀ σ ∈ Set.Icc (t - T) t, deriv (deriv α) σ = Fy + (d₂ / J) * u σ) :
    repairedLiftEstimator d₁ d₂ J T t α u = Fy := by
  have hTne : T ≠ 0 := hT.ne'
  have hα_diff : Differentiable ℝ α := hα.differentiable (by norm_num)
  have hdα_diff : Differentiable ℝ (deriv α) := hα.differentiable_deriv_two
  have hd2α_cont : Continuous (deriv (deriv α)) :=
    (hα.deriv').continuous_deriv_one
  have hK_cont : Continuous (estKernel T t) := by unfold estKernel; fun_prop
  have hK'_cont : Continuous (estKernelDeriv T t) := by unfold estKernelDeriv; fun_prop
  have hK''_cont : Continuous (estKernelDeriv2 T t) := by unfold estKernelDeriv2; fun_prop
  have hibp1 :
      (∫ σ in (t - T)..t, α σ * estKernelDeriv2 T t σ) =
        -(∫ σ in (t - T)..t, deriv α σ * estKernelDeriv T t σ) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun σ _ ↦ (hα_diff σ).hasDerivAt)
      (fun σ _ ↦ hasDerivAt_estKernelDeriv T t σ)
      (hdα_diff.continuous.intervalIntegrable (t - T) t)
      (hK''_cont.intervalIntegrable (t - T) t)
    have hbt : estKernelDeriv T t t = 0 := by simp [estKernelDeriv]
    have hbtT : estKernelDeriv T t (t - T) = 0 := by simp [estKernelDeriv]
    rw [h, hbt, hbtT]
    ring
  have hibp2 :
      (∫ σ in (t - T)..t, deriv α σ * estKernelDeriv T t σ) =
        -(∫ σ in (t - T)..t, deriv (deriv α) σ * estKernel T t σ) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun σ _ ↦ (hdα_diff σ).hasDerivAt)
      (fun σ _ ↦ hasDerivAt_estKernel T t σ)
      (hd2α_cont.intervalIntegrable (t - T) t)
      (hK'_cont.intervalIntegrable (t - T) t)
    have hbt : estKernel T t t = 0 := by simp [estKernel]
    have hbtT : estKernel T t (t - T) = 0 := by simp [estKernel]
    rw [h, hbt, hbtT]
    ring
  have hint1 : IntervalIntegrable
      (fun σ ↦ ((T - (t - σ)) ^ 2 - 4 * (t - σ) * (T - (t - σ)) + (t - σ) ^ 2) * α σ)
      MeasureTheory.volume (t - T) t :=
    ((by fun_prop : Continuous fun σ ↦
      (T - (t - σ)) ^ 2 - 4 * (t - σ) * (T - (t - σ)) + (t - σ) ^ 2).mul
        hα_diff.continuous).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun σ ↦ (d₂ / (2 * J)) * (t - σ) ^ 2 * (T - (t - σ)) ^ 2 * u σ)
      MeasureTheory.volume (t - T) t :=
    ((by fun_prop : Continuous fun σ ↦
      (d₂ / (2 * J)) * (t - σ) ^ 2 * (T - (t - σ)) ^ 2).mul hu).intervalIntegrable _ _
  have hrew1 :
      (∫ σ in (t - T)..t,
        ((T - (t - σ)) ^ 2 - 4 * (t - σ) * (T - (t - σ)) + (t - σ) ^ 2) * α σ) =
      (1 / 2 : ℝ) * ∫ σ in (t - T)..t, α σ * estKernelDeriv2 T t σ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [estKernelDeriv2]
    ring
  have hrew2 :
      (∫ σ in (t - T)..t,
        (d₂ / (2 * J)) * (t - σ) ^ 2 * (T - (t - σ)) ^ 2 * u σ) =
      (1 / 2 : ℝ) * ∫ σ in (t - T)..t, ((d₂ / J) * u σ) * estKernel T t σ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [estKernel]
    field_simp [hJ]
  have hint_d2α : IntervalIntegrable (fun σ ↦ deriv (deriv α) σ * estKernel T t σ)
      MeasureTheory.volume (t - T) t :=
    (hd2α_cont.mul hK_cont).intervalIntegrable _ _
  have hint_u : IntervalIntegrable (fun σ ↦ ((d₂ / J) * u σ) * estKernel T t σ)
      MeasureTheory.volume (t - T) t :=
    ((hu.const_mul (d₂ / J)).mul hK_cont).intervalIntegrable _ _
  have hsub_int :
      (∫ σ in (t - T)..t, deriv (deriv α) σ * estKernel T t σ) -
        (∫ σ in (t - T)..t, ((d₂ / J) * u σ) * estKernel T t σ) =
      Fy * ∫ σ in (t - T)..t, estKernel T t σ := by
    rw [← intervalIntegral.integral_sub hint_d2α hint_u, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hσ
    rw [hode σ hσ]
    ring
  rw [repairedLiftEstimator_def, intervalIntegral.integral_sub hint1 hint2,
    hrew1, hibp1, hibp2, hrew2]
  have hcomb :
      (1 / 2 : ℝ) * -(-(∫ σ in (t - T)..t, deriv (deriv α) σ * estKernel T t σ)) -
        (1 / 2 : ℝ) * (∫ σ in (t - T)..t, ((d₂ / J) * u σ) * estKernel T t σ) =
      (1 / 2 : ℝ) * ((∫ σ in (t - T)..t, deriv (deriv α) σ * estKernel T t σ) -
        (∫ σ in (t - T)..t, ((d₂ / J) * u σ) * estKernel T t σ)) := by ring
  rw [hcomb, hsub_int, integral_estKernel]
  field_simp [hTne]
  ring

end LiftEstimator

/-! ### 3. Discrete-Time Aircraft Model, Schur Stability, and Uncertain Polynomial Constraints -/

section DiscreteAircraft

/-- Discrete-time state transition matrix $A$ with sampling period $T_s = 0.01\ \mathrm{s}$. -/
def aircraftA : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0.9814, 0.0072], ![-3.3347, 0.4940]]

/-- Definitional unfolding of `aircraftA`. -/
theorem aircraftA_def :
    aircraftA = ![![0.9814, 0.0072], ![-3.3347, 0.4940]] := by rfl

/-- Discrete-time reference input matrix $B$. -/
def aircraftB : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![0.0186], ![3.3347]]

/-- Definitional unfolding of `aircraftB`. -/
theorem aircraftB_def :
    aircraftB = ![![0.0186], ![3.3347]] := by rfl

/-- Disturbance input matrix $B_w = [1, 0]^\top$ for bounded lift-estimation error. -/
def aircraftBw : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![1], ![0]]

/-- Definitional unfolding of `aircraftBw`. -/
theorem aircraftBw_def :
    aircraftBw = ![![1], ![0]] := by rfl

private def aircraftLyapQuad (y : Fin 2 → ℝ) : ℝ :=
  200 * y 0 ^ 2 + 10 * y 0 * y 1 + y 1 ^ 2

private lemma aircraftLyapQuad_lower (y : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * (y ⬝ᵥ y) ≤ aircraftLyapQuad y := by
  simp only [aircraftLyapQuad, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (10 * y 0 + y 1)]

private lemma aircraftLyapQuad_upper (y : Fin 2 → ℝ) :
    aircraftLyapQuad y ≤ 250 * (y ⬝ᵥ y) := by
  simp only [aircraftLyapQuad, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (y 0 - y 1)]

private lemma aircraftLyapQuad_step (y : Fin 2 → ℝ) :
    aircraftLyapQuad (aircraftA *ᵥ y) ≤ (95 / 100 : ℝ) * aircraftLyapQuad y := by
  simp only [aircraftLyapQuad, aircraftA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (18 * y 0 + (268 / 100 : ℝ) * y 1)]

private lemma aircraftLyapQuad_pow (k : ℕ) (x : Fin 2 → ℝ) :
    aircraftLyapQuad ((aircraftA ^ k) *ᵥ x) ≤ ((95 / 100 : ℝ) ^ k) * aircraftLyapQuad x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      aircraftLyapQuad (aircraftA *ᵥ ((aircraftA ^ k) *ᵥ x))
        ≤ (95 / 100 : ℝ) * aircraftLyapQuad ((aircraftA ^ k) *ᵥ x) := aircraftLyapQuad_step _
      _ ≤ (95 / 100 : ℝ) * (((95 / 100 : ℝ) ^ k) * aircraftLyapQuad x) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((95 / 100 : ℝ) ^ (k + 1)) * aircraftLyapQuad x := by ring

/-- The discrete-time aircraft closed-loop matrix `aircraftA` is Schur stable. -/
theorem aircraftA_isSchurStable : aircraftA.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_exists_mulVec_sqrt_bound]
  refine ⟨Real.sqrt 500, Real.sqrt_pos.mpr (by norm_num),
    Real.sqrt (95 / 100), ⟨Real.sqrt_pos.mpr (by norm_num),
      by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩, ?_⟩
  intro k x
  have hsqrt_pow : Real.sqrt ((95 / 100 : ℝ) ^ k) = Real.sqrt (95 / 100) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Real.sqrt_mul (by norm_num), ih]
  have hsq :
      ((aircraftA ^ k) *ᵥ x) ⬝ᵥ ((aircraftA ^ k) *ᵥ x) ≤
        500 * ((95 / 100 : ℝ) ^ k) * (x ⬝ᵥ x) := by
    have h1 := aircraftLyapQuad_lower ((aircraftA ^ k) *ᵥ x)
    have h2 := aircraftLyapQuad_pow k x
    have h3 := aircraftLyapQuad_upper x
    have hpow_nn : (0 : ℝ) ≤ (95 / 100 : ℝ) ^ k := pow_nonneg (by norm_num) k
    nlinarith
  calc
    Real.sqrt (((aircraftA ^ k) *ᵥ x) ⬝ᵥ ((aircraftA ^ k) *ᵥ x))
      ≤ Real.sqrt (500 * ((95 / 100 : ℝ) ^ k) * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 500 * Real.sqrt ((95 / 100 : ℝ) ^ k) * Real.sqrt (x ⬝ᵥ x) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    _ = Real.sqrt 500 * Real.sqrt (95 / 100) ^ k * Real.sqrt (x ⬝ᵥ x) := by
        rw [hsqrt_pow]

/-- Nominal uncertain aerodynamic parameter vector $\theta_{\mathrm{nom}} = [l_0, l_1, l_3]^\top$.
-/
def aircraftThetaNom : Fin 3 → ℝ :=
  ![aircraftL0Nom, aircraftL1Nom, aircraftL3Nom]

/-- Definitional unfolding of `aircraftThetaNom`. -/
theorem aircraftThetaNom_def :
    aircraftThetaNom = ![aircraftL0Nom, aircraftL1Nom, aircraftL3Nom] := by rfl

/-- Lower parameter bound $\theta_{\min} = 0.8\,\theta_{\mathrm{nom}}$ ($80\%$ of nominal). -/
def aircraftThetaMin : Fin 3 → ℝ :=
  (0.8 : ℝ) • aircraftThetaNom

/-- Definitional unfolding of `aircraftThetaMin`. -/
theorem aircraftThetaMin_def :
    aircraftThetaMin = (0.8 : ℝ) • aircraftThetaNom := by rfl

/-- Upper parameter bound $\theta_{\max} = 1.2\,\theta_{\mathrm{nom}}$ ($120\%$ of nominal). -/
def aircraftThetaMax : Fin 3 → ℝ :=
  (1.2 : ℝ) • aircraftThetaNom

/-- Definitional unfolding of `aircraftThetaMax`. -/
theorem aircraftThetaMax_def :
    aircraftThetaMax = (1.2 : ℝ) • aircraftThetaNom := by rfl

/-- Coordinatewise ordering $\theta_{\min} \le \theta_{\max}$. -/
theorem aircraftThetaMin_le_aircraftThetaMax (m : Fin 3) :
    aircraftThetaMin m ≤ aircraftThetaMax m := by
  fin_cases m <;>
    norm_num [aircraftThetaMin_def, aircraftThetaMax_def, aircraftThetaNom_def,
      aircraftL0Nom_def, aircraftL1Nom_def, aircraftL3Nom_def]

private def symAlpha3 : Sym (Fin 3) 3 :=
  (0 : Fin 3) ::ₛ ((0 : Fin 3) ::ₛ Sym.oneEquiv (0 : Fin 3))

private lemma monomialVec_symAlpha3 (x_v : Fin 3 → ℝ) :
    monomialVec x_v 3 symAlpha3 = x_v 0 ^ 3 := by
  simp only [symAlpha3, monomialVec_cons, monomialVec_one_apply]
  ring

/-- Exact uncertain polynomial constraint representation (`n_xv = 3` for
$[\alpha, \dot{\alpha}, v]$, `n_θ = 3` for $[l_0, l_1, l_3]$, `n_c = 4` for
$\alpha \le \alpha_{\max}$, $-\alpha \le -\alpha_{\min}$, $u(x_v, \theta) \le u_{\max}$,
$-u(x_v, \theta) \le u_{\max}$, degree $p = 3$). -/
def aircraftPolyConstraint : UncertainPolyConstraint 3 3 4 3 where
  d0 := Matrix.of fun i m ↦
    if i = 2 ∧ m = 0 then aircraftD1 / aircraftD2
    else if i = 3 ∧ m = 0 then -(aircraftD1 / aircraftD2)
    else 0
  c
    | ⟨0, _⟩ => Matrix.of fun i s ↦
        if i = 0 then (if s = Sym.oneEquiv (0 : Fin 3) then 1 else 0)
        else if i = 1 then (if s = Sym.oneEquiv (0 : Fin 3) then -1 else 0)
        else if i = 2 then
          (if s = Sym.oneEquiv (0 : Fin 3) then -aircraftKp
           else if s = Sym.oneEquiv (1 : Fin 3) then -aircraftKd
           else if s = Sym.oneEquiv (2 : Fin 3) then -aircraftKp
           else 0)
        else
          (if s = Sym.oneEquiv (0 : Fin 3) then aircraftKp
           else if s = Sym.oneEquiv (1 : Fin 3) then aircraftKd
           else if s = Sym.oneEquiv (2 : Fin 3) then aircraftKp
           else 0)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
  d
    | ⟨0, _⟩ => Matrix.of fun i (m, s) ↦
        if m = 1 ∧ s = Sym.oneEquiv (0 : Fin 3) then
          (if i = 2 then aircraftD1 / aircraftD2
           else if i = 3 then -(aircraftD1 / aircraftD2)
           else 0)
        else 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => Matrix.of fun i (m, s) ↦
        if m = 2 ∧ s = symAlpha3 then
          (if i = 2 then -(aircraftD1 / aircraftD2)
           else if i = 3 then aircraftD1 / aircraftD2
           else 0)
        else 0
  h := ![aircraftAlphaMax, -aircraftAlphaMin, aircraftUMax, aircraftUMax]

private lemma aircraftPolyConstraint_d0 (i : Fin 4) (m : Fin 3) :
    aircraftPolyConstraint.d0 i m =
      if i = 2 ∧ m = 0 then aircraftD1 / aircraftD2
      else if i = 3 ∧ m = 0 then -(aircraftD1 / aircraftD2)
      else 0 := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_c0 (i : Fin 4) (s : Sym (Fin 3) 1) :
    aircraftPolyConstraint.c 0 i s =
      if i = 0 then (if s = Sym.oneEquiv (0 : Fin 3) then 1 else 0)
      else if i = 1 then (if s = Sym.oneEquiv (0 : Fin 3) then -1 else 0)
      else if i = 2 then
        (if s = Sym.oneEquiv (0 : Fin 3) then -aircraftKp
         else if s = Sym.oneEquiv (1 : Fin 3) then -aircraftKd
         else if s = Sym.oneEquiv (2 : Fin 3) then -aircraftKp
         else 0)
      else
        (if s = Sym.oneEquiv (0 : Fin 3) then aircraftKp
         else if s = Sym.oneEquiv (1 : Fin 3) then aircraftKd
         else if s = Sym.oneEquiv (2 : Fin 3) then aircraftKp
         else 0) := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_c1 (i : Fin 4) (s : Sym (Fin 3) 2) :
    aircraftPolyConstraint.c 1 i s = 0 := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_c2 (i : Fin 4) (s : Sym (Fin 3) 3) :
    aircraftPolyConstraint.c 2 i s = 0 := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_d_zero (i : Fin 4) (q : Fin 3 × Sym (Fin 3) 1) :
    aircraftPolyConstraint.d 0 i q =
      if q.1 = 1 ∧ q.2 = Sym.oneEquiv (0 : Fin 3) then
        (if i = 2 then aircraftD1 / aircraftD2
         else if i = 3 then -(aircraftD1 / aircraftD2)
         else 0)
      else 0 := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_d_one (i : Fin 4) (q : Fin 3 × Sym (Fin 3) 2) :
    aircraftPolyConstraint.d 1 i q = 0 := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_d_two (i : Fin 4) (q : Fin 3 × Sym (Fin 3) 3) :
    aircraftPolyConstraint.d 2 i q =
      if q.1 = 2 ∧ q.2 = symAlpha3 then
        (if i = 2 then -(aircraftD1 / aircraftD2)
         else if i = 3 then aircraftD1 / aircraftD2
         else 0)
      else 0 := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_h0 :
    aircraftPolyConstraint.h 0 = aircraftAlphaMax := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_h1 :
    aircraftPolyConstraint.h 1 = -aircraftAlphaMin := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_h2 :
    aircraftPolyConstraint.h 2 = aircraftUMax := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_h3 :
    aircraftPolyConstraint.h 3 = aircraftUMax := by
  simp [aircraftPolyConstraint]

private lemma aircraftPolyConstraint_polyEval_eq (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) (i : Fin 4) :
    aircraftPolyConstraint.polyEval x_v θ i =
      (if i = 2 then aircraftD1 / aircraftD2
       else if i = 3 then -(aircraftD1 / aircraftD2) else 0) * θ 0 +
        (∑ s : Sym (Fin 3) 1,
          (if i = 0 then (if s = Sym.oneEquiv (0 : Fin 3) then 1 else 0)
           else if i = 1 then (if s = Sym.oneEquiv (0 : Fin 3) then -1 else 0)
           else if i = 2 then
             (if s = Sym.oneEquiv (0 : Fin 3) then -aircraftKp
              else if s = Sym.oneEquiv (1 : Fin 3) then -aircraftKd
              else if s = Sym.oneEquiv (2 : Fin 3) then -aircraftKp
              else 0)
           else
             (if s = Sym.oneEquiv (0 : Fin 3) then aircraftKp
              else if s = Sym.oneEquiv (1 : Fin 3) then aircraftKd
              else if s = Sym.oneEquiv (2 : Fin 3) then aircraftKp
              else 0)) * monomialVec x_v 1 s) +
        (∑ s : Sym (Fin 3) 1,
          (if s = Sym.oneEquiv (0 : Fin 3) then
             (if i = 2 then aircraftD1 / aircraftD2
              else if i = 3 then -(aircraftD1 / aircraftD2)
              else 0)
           else 0) * (θ 1 * monomialVec x_v 1 s)) +
        (∑ s : Sym (Fin 3) 3,
          (if s = symAlpha3 then
             (if i = 2 then -(aircraftD1 / aircraftD2)
              else if i = 3 then aircraftD1 / aircraftD2
              else 0)
           else 0) * (θ 2 * monomialVec x_v 3 s)) := by
  simp only [UncertainPolyConstraint.polyEval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
    kronVec_apply, Fintype.sum_prod_type, aircraftPolyConstraint_d0, aircraftPolyConstraint_c0,
    aircraftPolyConstraint_c1, aircraftPolyConstraint_c2, aircraftPolyConstraint_d_zero,
    aircraftPolyConstraint_d_one, aircraftPolyConstraint_d_two, Fin.reduceEq, ite_false,
    true_and, false_and, and_true, and_false, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, add_assoc]

private lemma sum_c0_row0 (x_v : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 1,
      (if s = Sym.oneEquiv (0 : Fin 3) then (1 : ℝ) else 0) * monomialVec x_v 1 s) = x_v 0 := by
  rw [Finset.sum_eq_single (Sym.oneEquiv (0 : Fin 3))]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), monomialVec_one_apply, one_mul]
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma aircraftPolyConstraint_polyEval_0 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    aircraftPolyConstraint.polyEval x_v θ 0 = x_v 0 := by
  rw [aircraftPolyConstraint_polyEval_eq]
  simp only [Fin.reduceEq, ite_true, ite_false, ite_self, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, sum_c0_row0]

private lemma sum_c0_row1 (x_v : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 1,
      (if s = Sym.oneEquiv (0 : Fin 3) then (-1 : ℝ) else 0) * monomialVec x_v 1 s) =
    -x_v 0 := by
  rw [Finset.sum_eq_single (Sym.oneEquiv (0 : Fin 3))]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), monomialVec_one_apply, neg_one_mul]
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma aircraftPolyConstraint_polyEval_1 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    aircraftPolyConstraint.polyEval x_v θ 1 = -x_v 0 := by
  rw [aircraftPolyConstraint_polyEval_eq]
  simp only [Fin.reduceEq, ite_true, ite_false, ite_self, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, sum_c0_row1]

private lemma sum_c0_row2 (x_v : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 1,
      (if s = Sym.oneEquiv (0 : Fin 3) then -aircraftKp
       else if s = Sym.oneEquiv (1 : Fin 3) then -aircraftKd
       else if s = Sym.oneEquiv (2 : Fin 3) then -aircraftKp
       else 0) * monomialVec x_v 1 s) =
    -aircraftKp * x_v 0 - aircraftKd * x_v 1 - aircraftKp * x_v 2 := by
  rw [← Equiv.sum_comp Sym.oneEquiv]
  simp only [Fin.sum_univ_three, EmbeddingLike.apply_eq_iff_eq, monomialVec_one_apply]
  norm_num [Fin.ext_iff]
  ring

private lemma sum_d0_row2 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 1,
      (if s = Sym.oneEquiv (0 : Fin 3) then aircraftD1 / aircraftD2 else 0) *
        (θ 1 * monomialVec x_v 1 s)) =
    (aircraftD1 / aircraftD2) * (θ 1 * x_v 0) := by
  rw [Finset.sum_eq_single (Sym.oneEquiv (0 : Fin 3))]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), monomialVec_one_apply]
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma sum_d2_row2 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 3,
      (if s = symAlpha3 then -(aircraftD1 / aircraftD2) else 0) *
        (θ 2 * monomialVec x_v 3 s)) =
    -(aircraftD1 / aircraftD2) * (θ 2 * x_v 0 ^ 3) := by
  rw [Finset.sum_eq_single symAlpha3]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), monomialVec_symAlpha3]
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma aircraftPolyConstraint_polyEval_2 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    aircraftPolyConstraint.polyEval x_v θ 2 =
      dynamicInversionControl aircraftD1 aircraftD2 aircraftKp aircraftKd
        (x_v 0) (x_v 1) (x_v 2) (aircraftLift (θ 0) (θ 1) (θ 2) (x_v 0)) := by
  rw [aircraftPolyConstraint_polyEval_eq]
  simp only [Fin.reduceEq, ite_true, ite_false, sum_c0_row2, sum_d0_row2, sum_d2_row2,
    dynamicInversionControl_apply, aircraftLift_apply]
  ring

private lemma sum_c0_row3 (x_v : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 1,
      (if s = Sym.oneEquiv (0 : Fin 3) then aircraftKp
       else if s = Sym.oneEquiv (1 : Fin 3) then aircraftKd
       else if s = Sym.oneEquiv (2 : Fin 3) then aircraftKp
       else 0) * monomialVec x_v 1 s) =
    aircraftKp * x_v 0 + aircraftKd * x_v 1 + aircraftKp * x_v 2 := by
  rw [← Equiv.sum_comp Sym.oneEquiv]
  simp only [Fin.sum_univ_three, EmbeddingLike.apply_eq_iff_eq, monomialVec_one_apply]
  norm_num [Fin.ext_iff]

private lemma sum_d0_row3 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 1,
      (if s = Sym.oneEquiv (0 : Fin 3) then -(aircraftD1 / aircraftD2) else 0) *
        (θ 1 * monomialVec x_v 1 s)) =
    -(aircraftD1 / aircraftD2) * (θ 1 * x_v 0) := by
  rw [Finset.sum_eq_single (Sym.oneEquiv (0 : Fin 3))]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), monomialVec_one_apply]
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma sum_d2_row3 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    (∑ s : Sym (Fin 3) 3,
      (if s = symAlpha3 then aircraftD1 / aircraftD2 else 0) *
        (θ 2 * monomialVec x_v 3 s)) =
    (aircraftD1 / aircraftD2) * (θ 2 * x_v 0 ^ 3) := by
  rw [Finset.sum_eq_single symAlpha3]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), monomialVec_symAlpha3]
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma aircraftPolyConstraint_polyEval_3 (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    aircraftPolyConstraint.polyEval x_v θ 3 =
      -dynamicInversionControl aircraftD1 aircraftD2 aircraftKp aircraftKd
        (x_v 0) (x_v 1) (x_v 2) (aircraftLift (θ 0) (θ 1) (θ 2) (x_v 0)) := by
  rw [aircraftPolyConstraint_polyEval_eq]
  simp only [Fin.reduceEq, ite_true, ite_false, sum_c0_row3, sum_d0_row3, sum_d2_row3,
    dynamicInversionControl_apply, aircraftLift_apply]
  ring

private lemma forall_fin4 {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Satisfaction of the four polynomial constraints `aircraftPolyConstraint.polyEval x_v θ i ≤ h i`
is equivalent to the stall-angle bounds $\alpha_{\min} \le \alpha \le \alpha_{\max}$ and the
elevator actuator bound $|u(x_v, \theta)| \le u_{\max}$. -/
theorem aircraftPolyConstraint_polyEval_iff (x_v : Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    (∀ i : Fin 4, aircraftPolyConstraint.polyEval x_v θ i ≤ aircraftPolyConstraint.h i) ↔
      (aircraftAlphaMin ≤ x_v 0 ∧ x_v 0 ≤ aircraftAlphaMax ∧
        |dynamicInversionControl aircraftD1 aircraftD2 aircraftKp aircraftKd
          (x_v 0) (x_v 1) (x_v 2) (aircraftLift (θ 0) (θ 1) (θ 2) (x_v 0))| ≤ aircraftUMax) := by
  rw [forall_fin4, aircraftPolyConstraint_polyEval_0, aircraftPolyConstraint_polyEval_1,
    aircraftPolyConstraint_polyEval_2, aircraftPolyConstraint_polyEval_3,
    aircraftPolyConstraint_h0, aircraftPolyConstraint_h1, aircraftPolyConstraint_h2,
    aircraftPolyConstraint_h3, abs_le]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, h0, ⟨by linarith, h2⟩⟩
  · rintro ⟨hmin, hmax, hu1, hu2⟩
    exact ⟨hmax, by linarith, hu2, by linarith⟩

/-- Robust satisfaction of the aircraft stall and elevator constraints across the entire $\pm 20\%$
aerodynamic parameter box $[\theta_{\min}, \theta_{\max}]$ is equivalent to the $2^3 \cdot 4 = 32$
parameter-free vertex linear inequalities in the extended state $X_v$. -/
theorem aircraft_vertexConstraint_equivalence (x_v : Fin 3 → ℝ) :
    (∀ θ ∈ paramBox aircraftThetaMin aircraftThetaMax,
        ∀ i : Fin 4, aircraftPolyConstraint.polyEval x_v θ i ≤ aircraftPolyConstraint.h i) ↔
      (∀ r : (Fin 3 → Bool) × Fin 4,
        (vertexConstraintMat aircraftPolyConstraint aircraftThetaMin aircraftThetaMax *ᵥ
            polyExtVec x_v 3) r ≤
          vertexConstraintRhs aircraftPolyConstraint aircraftThetaMin aircraftThetaMax r) :=
  aircraftPolyConstraint.forall_mem_paramBox_polyEval_le_iff_vertexConstraint
    aircraftThetaMin_le_aircraftThetaMax x_v

/-- Non-vacuity witness: the equilibrium state-reference vector $x_v = 0$ satisfies all aircraft
constraints strictly across the entire $\pm 20\%$ parameter box $[\theta_{\min}, \theta_{\max}]$.
-/
theorem aircraft_zero_mem_paramBox_feasible :
    ∀ θ ∈ paramBox aircraftThetaMin aircraftThetaMax,
      ∀ i : Fin 4, aircraftPolyConstraint.polyEval 0 θ i ≤ aircraftPolyConstraint.h i := by
  intro θ hθ
  rw [aircraftPolyConstraint_polyEval_iff]
  have hθ0 := mem_paramBox_iff.mp hθ 0
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmin : aircraftAlphaMin ≤ (0 : ℝ) := by
    rw [aircraftAlphaMin_def]
    linarith
  have hmax : (0 : ℝ) ≤ aircraftAlphaMax := by
    rw [aircraftAlphaMax_def]
    linarith
  have hu :
      |dynamicInversionControl aircraftD1 aircraftD2 aircraftKp aircraftKd
        0 0 0 (aircraftLift (θ 0) (θ 1) (θ 2) 0)| ≤ aircraftUMax := by
    simp only [dynamicInversionControl_apply, aircraftLift_apply, aircraftD1_def,
      aircraftD2_def, aircraftUMax_def, abs_le]
    have hθ0_lo : (0.8 : ℝ) * 2.5e5 ≤ θ 0 := by
      simpa [aircraftThetaMin_def, aircraftThetaNom_def, aircraftL0Nom_def] using hθ0.1
    have hθ0_hi : θ 0 ≤ (1.2 : ℝ) * 2.5e5 := by
      simpa [aircraftThetaMax_def, aircraftThetaNom_def, aircraftL0Nom_def] using hθ0.2
    constructor <;> linarith
  exact ⟨hmin, hmax, hu⟩

end DiscreteAircraft

/-! ### 4. Compiled Source Discrepancy Counterexamples (`arXiv:2211.06310v2`) -/

section Errata

/-- Literal unshifted integral formula printed in Eq. (29) of `arXiv:2211.06310v2`
(`Main.tex:415`), where $\sigma$ appears in place of $t - \sigma$. -/
def unshiftedLiftEstimator (_d₁ d₂ J T t : ℝ) (α u : ℝ → ℝ) : ℝ :=
  (120 / (2 * T ^ 5)) * ∫ σ in (t - T)..t,
    (((T - σ) ^ 2 - 4 * σ * (T - σ) + σ ^ 2) * α σ -
      (d₂ / (2 * J)) * σ ^ 2 * (T - σ) ^ 2 * u σ)

/-- Definitional unfolding of `unshiftedLiftEstimator`. -/
theorem unshiftedLiftEstimator_def (d₁ d₂ J T t : ℝ) (α u : ℝ → ℝ) :
    unshiftedLiftEstimator d₁ d₂ J T t α u =
      (120 / (2 * T ^ 5)) * ∫ σ in (t - T)..t,
        (((T - σ) ^ 2 - 4 * σ * (T - σ) + σ ^ 2) * α σ -
          (d₂ / (2 * J)) * σ ^ 2 * (T - σ) ^ 2 * u σ) := by rfl

/-- Counterexample to compiled Eq. (29) (`Main.tex:415`): for constant angle of attack
$\alpha(\sigma) \equiv 1$ and $u(\sigma) \equiv 0$ (so $\ddot{\alpha} \equiv 0$ and $F_y = 0$) on
$[t - T, t] = [1, 2]$ ($t = 2, T = 1$), the unshifted integral equals $6$ and the estimator
evaluates to $360 \ne 0$. -/
theorem erratum_eq29_unshifted_kernel_counterexample (_d₁ d₂ J : ℝ) :
    unshiftedLiftEstimator _d₁ d₂ J 1 2 (fun _ ↦ 1) (fun _ ↦ 0) = 360 ∧ (360 : ℝ) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  rw [unshiftedLiftEstimator_def]
  have hint :
      (∫ σ in (2 - 1 : ℝ)..2,
        (((1 - σ) ^ 2 - 4 * σ * (1 - σ) + σ ^ 2) * (1 : ℝ) -
          (d₂ / (2 * J)) * σ ^ 2 * (1 - σ) ^ 2 * 0)) = 6 := by
    have hF : ∀ σ ∈ Set.uIcc (2 - 1 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ x - 3 * x ^ 2 + 2 * x ^ 3)
          (((1 - σ) ^ 2 - 4 * σ * (1 - σ) + σ ^ 2) * 1 -
            (d₂ / (2 * J)) * σ ^ 2 * (1 - σ) ^ 2 * 0) σ := by
      intro σ _
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 σ := hasDerivAt_id σ
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * σ ^ (2 - 1)) σ := hasDerivAt_pow 2 σ
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * σ ^ (3 - 1)) σ := hasDerivAt_pow 3 σ
      convert (h1.sub (h2.const_mul 3)).add (h3.const_mul 2) using 1
      ring
    have hint' : IntervalIntegrable
        (fun σ : ℝ ↦ ((1 - σ) ^ 2 - 4 * σ * (1 - σ) + σ ^ 2) * 1 -
          (d₂ / (2 * J)) * σ ^ 2 * (1 - σ) ^ 2 * 0)
        MeasureTheory.volume (2 - 1) 2 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint']
    norm_num
  rw [hint]
  norm_num

/-- Counterexample to compiled Eq. (8) (`Main.tex:125`): for $n_x = 2$, $n_v = 1$, and $j = 1$,
the symmetric monomial dimension for $x_v \in \mathbb{R}^{n_x + n_v}$ is $\sigma(3, 1) = 3$, not
$\sigma(2, 1) = 2$. -/
theorem erratum_eq8_sigma_dim_counterexample :
    Fintype.card (Sym (Fin (2 + 1)) 1) = 3 ∧
      Fintype.card (Sym (Fin 2) 1) = 2 ∧
      (3 : ℕ) ≠ 2 := by
  decide

/-- Counterexample to compiled Eq. (21) (`Main.tex:259`): for $n_x = 2$, $n_v = 1$, and
$n_p = 3$ (Section 4 aircraft example), the dimension of $x_v = [x^\top, v^\top]^\top$ is
$n_x + n_v = 3 \ne 5 = n_x + n_p$. -/
theorem erratum_eq21_dim_counterexample :
    2 + 1 ≠ 2 + 3 := by
  decide

end Errata

end Papers.arxiv_2211_06310
