module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2211_05496.StateIndependent

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Autonomous Lipschitz Flows, Linear ODE Systems, and State-Independent Gaussian/Uniform Numerics

This module instantiates the abstract stochastic parareal (SParareal) framework of Pentland,
Tamborrino, and Sullivan (arXiv:2211.05496) on autonomous Lipschitz initial value problems
(Section 2.1) and linear systems of ordinary differential equations driven by state-independent
Gaussian and uniform perturbations (Section 5.1):

1. **Autonomous Lipschitz initial value problems**: the shifted flow trajectory
   `Papers.arxiv_2211_05496.autonomousODESolution` built on `TauCeti.flowOfLipschitz`,
   time-derivative verification, uniqueness of integral curves on $[t_0, T]$, exact
   fine-propagator realization `Papers.arxiv_2211_05496.isExactFlowOn_autonomousODESolution`,
   and exponential Lipschitz bound
   `Papers.arxiv_2211_05496.hasPropagatorLipschitz_flowOfLipschitz`.
2. **Linear systems of ODEs and forward Euler discretization**: matrix-exponential exact trajectory
   `Papers.arxiv_2211_05496.linearODESolution`, slice propagator
   `Papers.arxiv_2211_05496.linearExactFlow`, forward Euler propagator
   `Papers.arxiv_2211_05496.linearForwardEuler` (bridged to `forwardEulerStep`), exactness on the
   uniform mesh, operator-norm propagator Lipschitz bounds, order-$1$ local truncation defect
   Lipschitz bound `Papers.arxiv_2211_05496.hasCoarseDefectBound_linearForwardEuler` with
   explicit constant `Papers.arxiv_2211_05496.linearEulerDefectConst`, explicit matrix witnesses
   for both $B < 1$ and $B \ge 1$ regimes at $\Delta T = 1 / 10$, and typographical discrepancy
   witnesses for Section 5.1.
3. **Scaled Gaussian and uniform state-independent perturbations**:
   `Papers.arxiv_2211_05496.scaledGaussianNoise` and
   `Papers.arxiv_2211_05496.scaledUniformNoise`, `rMax = ⊤` moment bounds for uniform noise,
   `rMax = 2` ($C_2 = \sqrt{d}$) and arbitrary finite `rMax = (R : ℕ∞)` moment bounds for Gaussian
   noise together with impossibility of `rMax = ⊤`
   (`Papers.arxiv_2211_05496.not_hasBoundedMoments_scaledGaussianNoise_top`), exact
   $\Delta T^{2q + 1}$ mean-square error lower bounds for $2 \le k < n$, and end-to-end
   superlinear, linear, and two-sided sandwich convergence bounds for linear ODE systems.

## Main declarations

- `Papers.arxiv_2211_05496.autonomousODESolution`,
  `Papers.arxiv_2211_05496.hasDerivAt_autonomousODESolution`,
  `Papers.arxiv_2211_05496.eq_autonomousODESolution_of_isIntegralCurveOn`,
  `Papers.arxiv_2211_05496.isExactFlowOn_autonomousODESolution`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_flowOfLipschitz`: autonomous Lipschitz ODE
  instantiation.
- `Papers.arxiv_2211_05496.linearODESolution`, `Papers.arxiv_2211_05496.linearExactFlow`,
  `Papers.arxiv_2211_05496.linearForwardEuler`, `Papers.arxiv_2211_05496.linearODESolution_add`,
  `Papers.arxiv_2211_05496.linearForwardEuler_eq_forwardEulerStep`,
  `Papers.arxiv_2211_05496.hasDerivAt_linearODESolution`,
  `Papers.arxiv_2211_05496.isExactFlowOn_linearODESolution`: linear ODE matrix-exponential flow
  and forward Euler step.
- `Papers.arxiv_2211_05496.hasPropagatorLipschitz_linearForwardEuler`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_linearExactFlow`,
  `Papers.arxiv_2211_05496.linearEulerDefectConst`,
  `Papers.arxiv_2211_05496.hasCoarseDefectBound_linearForwardEuler`,
  `Papers.arxiv_2211_05496.exists_linearForwardEuler_spararealConstB_lt_one`,
  `Papers.arxiv_2211_05496.exists_linearForwardEuler_one_le_spararealConstB`: linear propagator
  stability, order-$1$ coarse defect bound, and $B < 1$ / $B \ge 1$ regime witnesses.
- `Papers.arxiv_2211_05496.meshStep_two_twenty`,
  `Papers.arxiv_2211_05496.exists_matrix_exp_mulVec_ne_vecMul`: Section 5.1 typographical
  discrepancy witnesses.
- `Papers.arxiv_2211_05496.scaledGaussianNoise`, `Papers.arxiv_2211_05496.scaledUniformNoise`,
  `Papers.arxiv_2211_05496.hasBoundedMoments_scaledUniformNoise`,
  `Papers.arxiv_2211_05496.hasBoundedMoments_scaledGaussianNoise_two`,
  `Papers.arxiv_2211_05496.gaussianMomentConst`,
  `Papers.arxiv_2211_05496.hasBoundedMoments_scaledGaussianNoise_coe`,
  `Papers.arxiv_2211_05496.not_hasBoundedMoments_scaledGaussianNoise_top`: moment bounds and
  `rMax = ⊤` impossibility for scaled Gaussian and uniform perturbations.
- `Papers.arxiv_2211_05496.le_mse_spararealIter_scaledGaussianNoise`,
  `Papers.arxiv_2211_05496.le_maxMse_spararealIter_scaledGaussianNoise`,
  `Papers.arxiv_2211_05496.le_mse_spararealIter_scaledUniformNoise`,
  `Papers.arxiv_2211_05496.le_maxMse_spararealIter_scaledUniformNoise`,
  `Papers.arxiv_2211_05496.linearSystem_superlinear_bound`,
  `Papers.arxiv_2211_05496.linearSystem_linear_bound`,
  `Papers.arxiv_2211_05496.linearSystem_mse_sandwich`: exact $\Delta T^{2q + 1}$ noise floor
  and end-to-end convergence corollaries for linear ODE systems.

## Source correspondence

- Eq. (2.1) (`2_Parareal.tex:7–15`):
  `Papers.arxiv_2211_05496.autonomousODESolution`,
  `Papers.arxiv_2211_05496.hasDerivAt_autonomousODESolution`,
  `Papers.arxiv_2211_05496.isIntegralCurveOn_autonomousODESolution`,
  `Papers.arxiv_2211_05496.eq_autonomousODESolution_of_isIntegralCurveOn`,
  `Papers.arxiv_2211_05496.isExactFlowOn_autonomousODESolution`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_flowOfLipschitz`.
- Section 5.1, Eq. (5.1) (`5_Numerics.tex:80–98`):
  `Papers.arxiv_2211_05496.linearODESolution`, `Papers.arxiv_2211_05496.linearExactFlow`,
  `Papers.arxiv_2211_05496.linearForwardEuler`, `Papers.arxiv_2211_05496.linearODESolution_add`,
  `Papers.arxiv_2211_05496.linearForwardEuler_eq_forwardEulerStep`,
  `Papers.arxiv_2211_05496.hasDerivAt_linearODESolution`,
  `Papers.arxiv_2211_05496.linearODESolution_eq_autonomousODESolution`,
  `Papers.arxiv_2211_05496.isExactFlowOn_linearODESolution`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_linearForwardEuler`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_linearExactFlow`,
  `Papers.arxiv_2211_05496.linearEulerDefectConst`,
  `Papers.arxiv_2211_05496.hasCoarseDefectBound_linearForwardEuler`,
  `Papers.arxiv_2211_05496.exists_linearForwardEuler_spararealConstB_lt_one`,
  `Papers.arxiv_2211_05496.exists_linearForwardEuler_one_le_spararealConstB`.
- Eq. (5.2) (`5_Numerics.tex:88–90, 96, 107–109`):
  `Papers.arxiv_2211_05496.scaledGaussianNoise`, `Papers.arxiv_2211_05496.scaledUniformNoise`,
  `Papers.arxiv_2211_05496.hasBoundedMoments_scaledUniformNoise`,
  `Papers.arxiv_2211_05496.hasBoundedMoments_scaledGaussianNoise_two`,
  `Papers.arxiv_2211_05496.gaussianMomentConst`,
  `Papers.arxiv_2211_05496.hasBoundedMoments_scaledGaussianNoise_coe`,
  `Papers.arxiv_2211_05496.not_hasBoundedMoments_scaledGaussianNoise_top`,
  `Papers.arxiv_2211_05496.le_mse_spararealIter_scaledGaussianNoise`,
  `Papers.arxiv_2211_05496.le_maxMse_spararealIter_scaledGaussianNoise`,
  `Papers.arxiv_2211_05496.le_mse_spararealIter_scaledUniformNoise`,
  `Papers.arxiv_2211_05496.le_maxMse_spararealIter_scaledUniformNoise`,
  `Papers.arxiv_2211_05496.linearSystem_superlinear_bound`,
  `Papers.arxiv_2211_05496.linearSystem_linear_bound`,
  `Papers.arxiv_2211_05496.linearSystem_mse_sandwich`.

## Formalization notes

- **Mesh step typo (`5_Numerics.tex:91`)**: dividing $[0, 2]$ into $N = 20$ equal slices yields step
  size $\Delta T = 2 / 20 = 1 / 10$, not $0.25$ (`Papers.arxiv_2211_05496.meshStep_two_twenty`).
- **Matrix-exponential action (`5_Numerics.tex:85, 93`)**: for column states $u(t) \in \mathbb{R}^d$
  solving $u'(t) = Q u(t)$, the matrix-exponential solution is $e^{t Q} u_0$ (`*ᵥ`), which differs
  in general from row-multiplied $u_0 e^{t Q}$ (`ᵥ*`); formalized in
  `Papers.arxiv_2211_05496.exists_matrix_exp_mulVec_ne_vecMul`. See
  `Papers/arxiv_2211_05496/README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Pointwise
open scoped ENNReal NNReal Matrix Nat

namespace Papers.arxiv_2211_05496

/-! ### 1. General Autonomous Lipschitz ODE Instantiation -/

section AutonomousLipschitzODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global solution trajectory $u(t) = \varphi_{t - t_0}(u_0)$ of the autonomous initial value
problem $u'(t) = f(u(t))$, $u(t_0) = u_0$ on a Banach space $E$ generated by a globally
$K$-Lipschitz vector field $f : E \to E$. -/
def autonomousODESolution (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) (t₀ : ℝ) (u₀ : E)
    (t : ℝ) : E :=
  TauCeti.flowOfLipschitz f hf (t - t₀) u₀

/-- Definitional unfolding of `autonomousODESolution`. -/
lemma autonomousODESolution_def (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) (t₀ : ℝ) (u₀ : E)
    (t : ℝ) :
    autonomousODESolution f hf t₀ u₀ t = TauCeti.flowOfLipschitz f hf (t - t₀) u₀ := by rfl

/-- Initial-condition evaluation `autonomousODESolution f hf t₀ u₀ t₀ = u₀`. -/
@[simp, grind =]
lemma autonomousODESolution_init (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) (t₀ : ℝ)
    (u₀ : E) :
    autonomousODESolution f hf t₀ u₀ t₀ = u₀ := by
  simp [autonomousODESolution_def]

/-- Every trajectory `autonomousODESolution f hf t₀ u₀` solves $u'(t) = f(u(t))$ on $\mathbb{R}$. -/
theorem hasDerivAt_autonomousODESolution (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f)
    (t₀ : ℝ) (u₀ : E) (t : ℝ) :
    HasDerivAt (autonomousODESolution f hf t₀ u₀) (f (autonomousODESolution f hf t₀ u₀ t)) t := by
  have hcomp := (TauCeti.hasDerivAt_flowOfLipschitz hf u₀ (t - t₀)).scomp t
    ((hasDerivAt_id t).sub_const t₀)
  simpa only [Function.comp_def, id_eq, one_smul, ← autonomousODESolution_def] using hcomp

/-- `autonomousODESolution f hf t₀ u₀` is an integral curve of $f$ on every set
$s \subseteq \mathbb{R}$. -/
theorem isIntegralCurveOn_autonomousODESolution (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f)
    (t₀ : ℝ) (u₀ : E) (s : Set ℝ) :
    IsIntegralCurveOn (autonomousODESolution f hf t₀ u₀) (fun _ y ↦ f y) s :=
  fun t _ ↦ (hasDerivAt_autonomousODESolution f hf t₀ u₀ t).hasDerivWithinAt

/-- Uniqueness of solutions on $[t_0, T]$: any integral curve $\gamma$ of $f$ on $[t_0, T]$ with
$\gamma(t_0) = u_0$ agrees with `autonomousODESolution f hf t₀ u₀` at every $t \in [t_0, T]$. -/
theorem eq_autonomousODESolution_of_isIntegralCurveOn (f : E → E) {K : ℝ≥0}
    (hf : LipschitzWith K f) {t₀ T : ℝ} {u₀ : E} {γ : ℝ → E}
    (hγ : IsIntegralCurveOn γ (fun _ y ↦ f y) (Icc t₀ T)) (hinit : γ t₀ = u₀)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    γ t = autonomousODESolution f hf t₀ u₀ t := by
  have hshift : IsIntegralCurveOn (γ ∘ (· + t₀)) (fun _ y ↦ f y) (-t₀ +ᵥ Icc t₀ T) :=
    hγ.comp_add t₀
  have hsub : uIcc 0 (t - t₀) ⊆ -t₀ +ᵥ Icc t₀ T := by
    rw [uIcc_of_le (sub_nonneg.mpr ht.1)]
    intro s hs
    rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hf hshift hsub
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, hinit, autonomousODESolution_def]
    using heq

/-- Sampling `autonomousODESolution f hf t₀ u₀` at the uniform mesh nodes `meshNode t₀ ΔT n` yields
an exact trajectory of the time-$\Delta T$ flow `TauCeti.flowOfLipschitz f hf ΔT`. -/
theorem isExactFlowOn_autonomousODESolution (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f)
    (t₀ ΔT : ℝ) (u₀ : E) (N : ℕ) :
    IsExactFlowOn (TauCeti.flowOfLipschitz f hf ΔT) N
      (fun n ↦ autonomousODESolution f hf t₀ u₀ (meshNode t₀ ΔT n)) := by
  intro n _
  dsimp only
  rw [autonomousODESolution_def, autonomousODESolution_def, meshNode_succ,
    show meshNode t₀ ΔT n + ΔT - t₀ = ΔT + (meshNode t₀ ΔT n - t₀) by ring, Flow.map_add]

/-- The exact time-$\Delta T$ flow `TauCeti.flowOfLipschitz f hf ΔT` of a $K$-Lipschitz vector field
satisfies `HasPropagatorLipschitz` with constant $\exp(K |\Delta T|)$. -/
theorem hasPropagatorLipschitz_flowOfLipschitz (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f)
    (ΔT : ℝ) :
    HasPropagatorLipschitz (TauCeti.flowOfLipschitz f hf ΔT) (Real.exp (K * |ΔT|)) :=
  (hasPropagatorLipschitz_iff_lipschitzWith _ (Real.exp_pos _)).mpr
    (TauCeti.lipschitzWith_flowOfLipschitz hf ΔT)

end AutonomousLipschitzODE

/-! ### 2. Linear Systems of ODEs, Forward Euler, Stability Regimes, and Section 5.1 Typos -/

section LinearODESystem

/-- Exact matrix-exponential trajectory $u(t) = \exp(t Q) u_0$ of the linear autonomous system
$u'(t) = Q u(t)$, $u(0) = u_0$ on $\mathbb{R}^d$. -/
def linearODESolution {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) (t : ℝ) :
    Fin d → ℝ :=
  NormedSpace.exp (t • Q) *ᵥ u₀

/-- Definitional unfolding of `linearODESolution`. -/
lemma linearODESolution_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) (t : ℝ) :
    linearODESolution Q u₀ t = NormedSpace.exp (t • Q) *ᵥ u₀ := by rfl

/-- Initial-condition evaluation `linearODESolution Q u₀ 0 = u₀`. -/
@[simp, grind =]
lemma linearODESolution_zero {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) :
    linearODESolution Q u₀ 0 = u₀ := by
  rw [linearODESolution_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Exact time-$\Delta T$ propagator $F(u) = \exp(\Delta T \cdot Q) u$ for $u' = Q u$ on
$\mathbb{R}^d$. -/
def linearExactFlow {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT : ℝ) (u : Fin d → ℝ) :
    Fin d → ℝ :=
  NormedSpace.exp (ΔT • Q) *ᵥ u

/-- Function-level unfolding of `linearExactFlow`. -/
lemma linearExactFlow_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT : ℝ) :
    linearExactFlow Q ΔT = fun u ↦ NormedSpace.exp (ΔT • Q) *ᵥ u := by rfl

/-- Evaluation formula for `linearExactFlow`. -/
@[simp, grind =]
lemma linearExactFlow_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT : ℝ) (u : Fin d → ℝ) :
    linearExactFlow Q ΔT u = NormedSpace.exp (ΔT • Q) *ᵥ u := by rfl

/-- Forward Euler coarse propagator $G(u) = (I_d + \Delta T \cdot Q) u$ for $u' = Q u$ on
$\mathbb{R}^d$. -/
def linearForwardEuler {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT : ℝ) (u : Fin d → ℝ) :
    Fin d → ℝ :=
  (1 + ΔT • Q) *ᵥ u

/-- Function-level unfolding of `linearForwardEuler`. -/
lemma linearForwardEuler_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT : ℝ) :
    linearForwardEuler Q ΔT = fun u ↦ (1 + ΔT • Q) *ᵥ u := by rfl

/-- Evaluation formula for `linearForwardEuler`. -/
@[simp, grind =]
lemma linearForwardEuler_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT : ℝ) (u : Fin d → ℝ) :
    linearForwardEuler Q ΔT u = (1 + ΔT • Q) *ᵥ u := by rfl

/-- `linearForwardEuler Q ΔT` agrees with the Runge–Kutta `forwardEulerStep` applied to the
linear vector field $v \mapsto Q v$. -/
theorem linearForwardEuler_eq_forwardEulerStep {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT : ℝ)
    (u : Fin d → ℝ) :
    linearForwardEuler Q ΔT u = forwardEulerStep (fun v ↦ Q *ᵥ v) ΔT u := by
  rw [linearForwardEuler_apply, forwardEulerStep_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]

/-- Time derivative of the matrix-exponential trajectory:
$\frac{d}{dt}(\exp(t Q) u_0) = Q (\exp(t Q) u_0)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearODESolution {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ)
    (t : ℝ) :
    HasDerivAt (linearODESolution Q u₀) (Q *ᵥ linearODESolution Q u₀ t) t := by
  open scoped Matrix.Norms.Operator in
  let evalLm : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun M ↦ M *ᵥ u₀
      map_add' := fun A B ↦ Matrix.add_mulVec A B u₀
      map_smul' := fun r A ↦ Matrix.smul_mulVec r A u₀ }
  let evalVec : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) := evalLm.toContinuousLinearMap
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Q)) (Q * NormedSpace.exp (t • Q)) t :=
    hasDerivAt_exp_smul_const' Q t
  have hcomp : HasDerivAt (linearODESolution Q u₀) (evalVec (Q * NormedSpace.exp (t • Q))) t :=
    evalVec.hasFDerivAt.comp_hasDerivAt t hexp
  have hval : evalVec (Q * NormedSpace.exp (t • Q)) = Q *ᵥ linearODESolution Q u₀ t := by
    change (Q * NormedSpace.exp (t • Q)) *ᵥ u₀ = Q *ᵥ linearODESolution Q u₀ t
    rw [← Matrix.mulVec_mulVec, ← linearODESolution_def]
  exact hcomp.congr_deriv hval

private lemma lipschitzWith_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    LipschitzWith ‖(Matrix.toLin' A).toContinuousLinearMap‖₊ (fun v ↦ A *ᵥ v) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm, ← Matrix.mulVec_sub]
    exact ((Matrix.toLin' A).toContinuousLinearMap).le_opNorm (u - v)

/-- `linearODESolution Q u₀` coincides globally with `autonomousODESolution` for the linear vector
field $v \mapsto Q v$ starting at $t_0 = 0$. -/
theorem linearODESolution_eq_autonomousODESolution {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {K : ℝ≥0} (hQ : LipschitzWith K (fun v ↦ Q *ᵥ v)) (u₀ : Fin d → ℝ) (t : ℝ) :
    linearODESolution Q u₀ t = autonomousODESolution (fun v ↦ Q *ᵥ v) hQ 0 u₀ t := by
  have hflow := TauCeti.eq_flowOfLipschitz hQ (hasDerivAt_linearODESolution Q u₀) t
  rw [linearODESolution_zero] at hflow
  rw [hflow, autonomousODESolution_def, sub_zero]

/-- Semigroup flow identity $\exp((s + t) Q) u_0 = \exp(t Q) (\exp(s Q) u_0)$. -/
theorem linearODESolution_add {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ)
    (s t : ℝ) :
    linearODESolution Q u₀ (s + t) = linearExactFlow Q t (linearODESolution Q u₀ s) := by
  have hcomm : Commute (t • Q) (s • Q) := ((Commute.refl Q).smul_left t).smul_right s
  rw [linearODESolution_def, linearExactFlow_apply, linearODESolution_def, add_comm s t, add_smul,
    Matrix.exp_add_of_commute (t • Q) (s • Q) hcomm, Matrix.mulVec_mulVec]

/-- Sampling `linearODESolution Q u₀` at `meshNode 0 ΔT n` satisfies `IsExactFlowOn` for
`linearExactFlow Q ΔT` on every horizon $N \in \mathbb{N}$. -/
theorem isExactFlowOn_linearODESolution {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ)
    (ΔT : ℝ) (N : ℕ) :
    IsExactFlowOn (linearExactFlow Q ΔT) N (fun n ↦ linearODESolution Q u₀ (meshNode 0 ΔT n)) := by
  intro n _
  dsimp only
  rw [meshNode_succ, linearODESolution_add]

private lemma norm_mulVec_sub_le_of_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {L : ℝ}
    (hA : ‖(Matrix.toLin' A).toContinuousLinearMap‖ ≤ L) (u v : Fin d → ℝ) :
    ‖A *ᵥ u - A *ᵥ v‖ ≤ L * ‖u - v‖ := by
  rw [← Matrix.mulVec_sub]
  calc
    ‖A *ᵥ (u - v)‖ = ‖(Matrix.toLin' A).toContinuousLinearMap (u - v)‖ := rfl
    _ ≤ ‖(Matrix.toLin' A).toContinuousLinearMap‖ * ‖u - v‖ :=
        ((Matrix.toLin' A).toContinuousLinearMap).le_opNorm (u - v)
    _ ≤ L * ‖u - v‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)

/-- Operator-norm Lipschitz stability of `linearForwardEuler Q ΔT`: whenever $L_G > 0$ bounds the
$L^\infty$ operator norm of $I_d + \Delta T \cdot Q$, `linearForwardEuler Q ΔT` satisfies
`HasPropagatorLipschitz` with constant $L_G$. -/
theorem hasPropagatorLipschitz_linearForwardEuler {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ΔT : ℝ) {L_G : ℝ} (hLG : 0 < L_G)
    (hNorm : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G) :
    HasPropagatorLipschitz (linearForwardEuler Q ΔT) L_G :=
  ⟨hLG, fun u v ↦ norm_mulVec_sub_le_of_opNorm (1 + ΔT • Q) hNorm u v⟩

/-- Operator-norm Lipschitz stability of `linearExactFlow Q ΔT`: whenever $L_F > 0$ bounds the
$L^\infty$ operator norm of $\exp(\Delta T \cdot Q)$, `linearExactFlow Q ΔT` satisfies
`HasPropagatorLipschitz` with constant $L_F$. -/
theorem hasPropagatorLipschitz_linearExactFlow {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ΔT : ℝ) {L_F : ℝ} (hLF : 0 < L_F)
    (hNorm : ‖(Matrix.toLin' (NormedSpace.exp (ΔT • Q))).toContinuousLinearMap‖ ≤ L_F) :
    HasPropagatorLipschitz (linearExactFlow Q ΔT) L_F :=
  ⟨hLF, fun u v ↦ norm_mulVec_sub_le_of_opNorm (NormedSpace.exp (ΔT • Q)) hNorm u v⟩

/-- Explicit positive defect constant
$C_1(Q, \Delta T_{\max}) = \|Q\|_{\infty}^2 \exp(\|Q\|_{\infty} |\Delta T_{\max}|) + 1$
bounding the order-$1$ local truncation defect of `linearForwardEuler` relative to
`linearExactFlow` uniformly for $\Delta T \in (0, \Delta T_{\max}]$. -/
def linearEulerDefectConst {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT_max : ℝ) : ℝ :=
  ‖(Matrix.toLin' Q).toContinuousLinearMap‖ ^ 2 *
    Real.exp (‖(Matrix.toLin' Q).toContinuousLinearMap‖ * |ΔT_max|) + 1

/-- Definitional unfolding of `linearEulerDefectConst`. -/
lemma linearEulerDefectConst_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT_max : ℝ) :
    linearEulerDefectConst Q ΔT_max =
      ‖(Matrix.toLin' Q).toContinuousLinearMap‖ ^ 2 *
        Real.exp (‖(Matrix.toLin' Q).toContinuousLinearMap‖ * |ΔT_max|) + 1 := by rfl

/-- `linearEulerDefectConst Q ΔT_max` is strictly positive for every matrix $Q$ and bound
$\Delta T_{\max}$. -/
theorem linearEulerDefectConst_pos {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (ΔT_max : ℝ) :
    0 < linearEulerDefectConst Q ΔT_max := by
  rw [linearEulerDefectConst_def]
  positivity

/-- Order-$1$ coarse defect Lipschitz bound (`p = 1`) for `linearForwardEuler Q ΔT` relative to
`linearExactFlow Q ΔT` for every $\Delta T \in (0, \Delta T_{\max}]$. -/
theorem hasCoarseDefectBound_linearForwardEuler {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {ΔT ΔT_max : ℝ} (hΔT : 0 < ΔT) (hΔT_max : ΔT ≤ ΔT_max) :
    HasCoarseDefectBound (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT)
      (linearEulerDefectConst Q ΔT_max) ΔT 1 := by
  refine ⟨linearEulerDefectConst_pos Q ΔT_max, hΔT, le_rfl, fun u v ↦ ?_⟩
  let w : Fin d → ℝ := u - v
  let qNorm : ℝ := ‖(Matrix.toLin' Q).toContinuousLinearMap‖
  have hq_nn : 0 ≤ qNorm := norm_nonneg _
  have hLipQ := lipschitzWith_mulVec Q
  have hsol_norm : ∀ s ∈ Icc (0 : ℝ) ΔT,
      ‖linearODESolution Q w s‖ ≤ Real.exp (qNorm * |ΔT_max|) * ‖w‖ := by
    intro s hs
    have h0 : TauCeti.flowOfLipschitz (fun x ↦ Q *ᵥ x) hLipQ s 0 = 0 :=
      (TauCeti.forall_flowOfLipschitz_eq_self_iff hLipQ 0).mpr (Matrix.mulVec_zero Q) s
    have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hLipQ s).dist_le_mul w 0
    rw [dist_eq_norm, dist_eq_norm, h0, sub_zero, sub_zero,
      Real.coe_toNNReal _ (Real.exp_pos _).le] at hlip
    rw [linearODESolution_eq_autonomousODESolution Q hLipQ w s, autonomousODESolution_def, sub_zero]
    have habs : |s| ≤ |ΔT_max| := by
      rw [abs_of_nonneg hs.1, abs_of_pos (hΔT.trans_le hΔT_max)]
      exact hs.2.trans hΔT_max
    exact hlip.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hq_nn)) (norm_nonneg w))
  let h : ℝ → Fin d → ℝ := fun s ↦ linearODESolution Q w s - w
  have hh_norm : ∀ s ∈ Icc (0 : ℝ) ΔT,
      ‖h s‖ ≤ qNorm * Real.exp (qNorm * |ΔT_max|) * ΔT * ‖w‖ := by
    intro s hs
    have hderiv : ∀ τ ∈ Icc (0 : ℝ) s,
        HasDerivWithinAt h (Q *ᵥ linearODESolution Q w τ) (Icc 0 s) τ :=
      fun τ _ ↦ ((hasDerivAt_linearODESolution Q w τ).sub_const w).hasDerivWithinAt
    have hbound : ∀ τ ∈ Icc (0 : ℝ) s,
        ‖Q *ᵥ linearODESolution Q w τ‖ ≤ qNorm * Real.exp (qNorm * |ΔT_max|) * ‖w‖ := by
      intro τ hτ
      have hmul := ((Matrix.toLin' Q).toContinuousLinearMap).le_opNorm (linearODESolution Q w τ)
      calc
        ‖Q *ᵥ linearODESolution Q w τ‖ ≤ qNorm * ‖linearODESolution Q w τ‖ := hmul
        _ ≤ qNorm * (Real.exp (qNorm * |ΔT_max|) * ‖w‖) :=
            mul_le_mul_of_nonneg_left (hsol_norm τ ⟨hτ.1, hτ.2.trans hs.2⟩) hq_nn
        _ = qNorm * Real.exp (qNorm * |ΔT_max|) * ‖w‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    simp only [h, linearODESolution_zero, sub_self, sub_zero, Real.norm_of_nonneg hs.1] at hmvt
    calc
      ‖linearODESolution Q w s - w‖ ≤ qNorm * Real.exp (qNorm * |ΔT_max|) * ‖w‖ * s := hmvt
      _ ≤ qNorm * Real.exp (qNorm * |ΔT_max|) * ‖w‖ * ΔT :=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = qNorm * Real.exp (qNorm * |ΔT_max|) * ΔT * ‖w‖ := by ring
  let g : ℝ → Fin d → ℝ := fun s ↦ linearODESolution Q w s - linearForwardEuler Q s w
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) ΔT, HasDerivWithinAt g (Q *ᵥ h s) (Icc 0 ΔT) s := by
    intro s _
    have heuler : HasDerivAt (fun τ : ℝ ↦ linearForwardEuler Q τ w) (Q *ᵥ w) s := by
      have hid : (fun τ : ℝ ↦ linearForwardEuler Q τ w) = fun τ : ℝ ↦ w + τ • (Q *ᵥ w) := by
        ext τ i
        simp [linearForwardEuler_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rw [hid]
      simpa only [id_eq, one_smul, zero_add] using
        ((hasDerivAt_id s).smul_const (Q *ᵥ w)).const_add w
    have hsub := (hasDerivAt_linearODESolution Q w s).sub heuler
    rw [← Matrix.mulVec_sub] at hsub
    exact hsub.hasDerivWithinAt
  have hg_bound : ∀ s ∈ Icc (0 : ℝ) ΔT,
      ‖Q *ᵥ h s‖ ≤ qNorm ^ 2 * Real.exp (qNorm * |ΔT_max|) * ΔT * ‖w‖ := by
    intro s hs
    have hmul := ((Matrix.toLin' Q).toContinuousLinearMap).le_opNorm (h s)
    calc
      ‖Q *ᵥ h s‖ ≤ qNorm * ‖h s‖ := hmul
      _ ≤ qNorm * (qNorm * Real.exp (qNorm * |ΔT_max|) * ΔT * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hh_norm s hs) hq_nn
      _ = qNorm ^ 2 * Real.exp (qNorm * |ΔT_max|) * ΔT * ‖w‖ := by ring
  have hmvt_g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_Icc 0 ΔT) ⟨le_rfl, hΔT.le⟩ ⟨hΔT.le, le_rfl⟩
  have hg0 : g 0 = 0 := by
    simp [g, linearODESolution_zero, linearForwardEuler_apply]
  have hg_id : (linearExactFlow Q ΔT u - linearForwardEuler Q ΔT u) -
      (linearExactFlow Q ΔT v - linearForwardEuler Q ΔT v) = g ΔT := by
    simp only [g, w, linearExactFlow_apply, linearODESolution_def, linearForwardEuler_apply,
      Matrix.mulVec_sub]
    abel
  rw [hg_id]
  rw [hg0, sub_zero, sub_zero, Real.norm_of_nonneg hΔT.le] at hmvt_g
  calc
    ‖g ΔT‖ ≤ qNorm ^ 2 * Real.exp (qNorm * |ΔT_max|) * ΔT * ‖w‖ * ΔT := hmvt_g
    _ = (qNorm ^ 2 * Real.exp (qNorm * |ΔT_max|)) * ΔT ^ (1 + 1) * ‖u - v‖ := by ring
    _ ≤ linearEulerDefectConst Q ΔT_max * ΔT ^ (1 + 1) * ‖u - v‖ := by
        rw [linearEulerDefectConst_def]
        have h1 : qNorm ^ 2 * Real.exp (qNorm * |ΔT_max|) ≤
            qNorm ^ 2 * Real.exp (qNorm * |ΔT_max|) + 1 := le_add_of_nonneg_right zero_le_one
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (pow_nonneg hΔT.le _)) (norm_nonneg _)

private lemma opNorm_smul_one_eq {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    ‖(Matrix.toLin' (c • (1 : Matrix (Fin d) (Fin d) ℝ))).toContinuousLinearMap‖ = c := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Fin d → ℝ) := Function.nontrivial
  have hclm : (Matrix.toLin' (c • (1 : Matrix (Fin d) (Fin d) ℝ))).toContinuousLinearMap =
      c • ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    ext x i
    simp
  rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hc]

/-- **Contractive $B < 1$ linear regime**: in every dimension $d \ge 1$ at step size
$\Delta T = 1 / 10$, there exists an explicit nonzero matrix $Q = -2 I_d$ whose exact forward Euler
operator norm $L_G = \|I_d + \Delta T \cdot Q\|_\infty = 4 / 5$ satisfies `HasPropagatorLipschitz`
and `spararealConstB L_G (1 / 10) < 1` ($B = 96 / 125 < 1$). -/
theorem exists_linearForwardEuler_spararealConstB_lt_one {d : ℕ} (hd : 1 ≤ d) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (L_G : ℝ),
      L_G = ‖(Matrix.toLin' (1 + (1 / 10 : ℝ) • Q)).toContinuousLinearMap‖ ∧
      HasPropagatorLipschitz (linearForwardEuler Q (1 / 10)) L_G ∧
      spararealConstB L_G (1 / 10) < 1 := by
  let Q : Matrix (Fin d) (Fin d) ℝ := (-2 : ℝ) • 1
  have hmat : (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 10 : ℝ) • Q = (4 / 5 : ℝ) • 1 := by
    ext i j
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hnorm : ‖(Matrix.toLin' (1 + (1 / 10 : ℝ) • Q)).toContinuousLinearMap‖ = 4 / 5 := by
    rw [hmat]
    exact opNorm_smul_one_eq hd (by norm_num)
  refine ⟨Q, 4 / 5, hnorm.symm,
    hasPropagatorLipschitz_linearForwardEuler Q (1 / 10) (by norm_num) hnorm.le, ?_⟩
  rw [spararealConstB_def]
  norm_num

/-- **Amplifying $B \ge 1$ linear regime**: in every dimension $d \ge 1$ at step size
$\Delta T = 1 / 10$, there exists an explicit matrix $Q = I_d$ whose exact forward Euler operator
norm $L_G = \|I_d + \Delta T \cdot Q\|_\infty = 11 / 10$ satisfies `HasPropagatorLipschitz` and
$1 \le \mathrm{spararealConstB}\; L_G\; (1 / 10)$ ($B = 363 / 250 \ge 1$). -/
theorem exists_linearForwardEuler_one_le_spararealConstB {d : ℕ} (hd : 1 ≤ d) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (L_G : ℝ),
      L_G = ‖(Matrix.toLin' (1 + (1 / 10 : ℝ) • Q)).toContinuousLinearMap‖ ∧
      HasPropagatorLipschitz (linearForwardEuler Q (1 / 10)) L_G ∧
      1 ≤ spararealConstB L_G (1 / 10) := by
  let Q : Matrix (Fin d) (Fin d) ℝ := 1
  have hmat : (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 10 : ℝ) • Q = (11 / 10 : ℝ) • 1 := by
    ext i j
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hnorm : ‖(Matrix.toLin' (1 + (1 / 10 : ℝ) • Q)).toContinuousLinearMap‖ = 11 / 10 := by
    rw [hmat]
    exact opNorm_smul_one_eq hd (by norm_num)
  refine ⟨Q, 11 / 10, hnorm.symm,
    hasPropagatorLipschitz_linearForwardEuler Q (1 / 10) (by norm_num) hnorm.le, ?_⟩
  rw [spararealConstB_def]
  norm_num

/-- Uniform mesh step verification on $[0, 2]$ with $N = 20$ slices: `meshStep 0 2 20 = 1 / 10`,
and in particular `meshStep 0 2 20 ≠ 1 / 4`. -/
theorem meshStep_two_twenty :
    meshStep 0 2 20 = 1 / 10 ∧ meshStep 0 2 20 ≠ (1 : ℝ) / 4 := by
  rw [meshStep_def]
  norm_num

/-- Non-commutativity of column versus row matrix-exponential action on $\mathbb{R}^2$: there
exist $Q \in \mathbb{R}^{2 \times 2}$ and $u_0 \in \mathbb{R}^2$ such that column-vector
propagation $\exp(Q) u_0$ (`*ᵥ`) differs from row-multiplied $u_0 \exp(Q)$ (`ᵥ*`). -/
theorem exists_matrix_exp_mulVec_ne_vecMul :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : Fin 2 → ℝ),
      NormedSpace.exp Q *ᵥ u₀ ≠ u₀ ᵥ* NormedSpace.exp Q := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let u₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hQ2 : Q ^ 2 = 0 := by
    ext i k
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> simp [Q]
  have hexp : NormedSpace.exp Q = 1 + Q := by
    open scoped Matrix.Norms.Operator in
    rw [NormedSpace.exp_eq_tsum_rat]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [pow_eq_zero_of_le hn hQ2, smul_zero]
  refine ⟨Q, u₀, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  rw [hexp, Matrix.mulVec, Matrix.vecMul, dotProduct, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_two] at h0
  simp [Q, u₀] at h0

end LinearODESystem

/-! ### 3. Scaled Gaussian & Uniform Perturbations, Moment Sharpness, and Noise-Floor Bounds -/

section ScaledPerturbations

/-- State-independent scaled Gaussian perturbation
$\xi^k_n(\omega) = \Delta T^{q + 1/2} Z^k_n(\omega)$ on $\mathbb{R}^d$. -/
def scaledGaussianNoise {d : ℕ} {Ω : Type*} (ΔT q : ℝ) (Z : ℕ → ℕ → Ω → Fin d → ℝ)
    (k n : ℕ) (ω : Ω) : Fin d → ℝ :=
  (ΔT ^ (q + (1 : ℝ) / 2)) • Z k n ω

/-- Vector-level unfolding of `scaledGaussianNoise`. -/
lemma scaledGaussianNoise_def {d : ℕ} {Ω : Type*} (ΔT q : ℝ) (Z : ℕ → ℕ → Ω → Fin d → ℝ)
    (k n : ℕ) (ω : Ω) :
    scaledGaussianNoise ΔT q Z k n ω = (ΔT ^ (q + (1 : ℝ) / 2)) • Z k n ω := by rfl

/-- Coordinatewise evaluation of `scaledGaussianNoise`. -/
@[simp, grind =]
lemma scaledGaussianNoise_apply {d : ℕ} {Ω : Type*} (ΔT q : ℝ) (Z : ℕ → ℕ → Ω → Fin d → ℝ)
    (k n : ℕ) (ω : Ω) (i : Fin d) :
    scaledGaussianNoise ΔT q Z k n ω i = ΔT ^ (q + (1 : ℝ) / 2) * Z k n ω i := by rfl

/-- State-independent scaled uniform perturbation
$\xi^k_n(\omega) = \Delta T^{q + 1/2} \sqrt{3}(2 W^k_n(\omega) - \mathbf{1}) \sim
\mathcal{U}[-\sqrt{3}\Delta T^{q + 1/2}, \sqrt{3}\Delta T^{q + 1/2}]^d$. -/
def scaledUniformNoise {d : ℕ} {Ω : Type*} (ΔT q : ℝ) (W : ℕ → ℕ → Ω → Fin d → ℝ)
    (k n : ℕ) (ω : Ω) : Fin d → ℝ :=
  (ΔT ^ (q + (1 : ℝ) / 2)) • uniformRescale (W k n ω)

/-- Vector-level unfolding of `scaledUniformNoise`. -/
lemma scaledUniformNoise_def {d : ℕ} {Ω : Type*} (ΔT q : ℝ) (W : ℕ → ℕ → Ω → Fin d → ℝ)
    (k n : ℕ) (ω : Ω) :
    scaledUniformNoise ΔT q W k n ω = (ΔT ^ (q + (1 : ℝ) / 2)) • uniformRescale (W k n ω) := by rfl

/-- Coordinatewise evaluation of `scaledUniformNoise`. -/
@[simp, grind =]
lemma scaledUniformNoise_apply {d : ℕ} {Ω : Type*} (ΔT q : ℝ) (W : ℕ → ℕ → Ω → Fin d → ℝ)
    (k n : ℕ) (ω : Ω) (i : Fin d) :
    scaledUniformNoise ΔT q W k n ω i =
      ΔT ^ (q + (1 : ℝ) / 2) * uniformRescale (W k n ω) i := by rfl

/-- Scaled uniform perturbations satisfy `HasBoundedMoments` with $C_2 = \sqrt{3}$ up to
unbounded moment order `rMax = ⊤`. -/
theorem hasBoundedMoments_scaledUniformNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ΔT q : ℝ} (hΔT : 0 < ΔT) (hq : 0 ≤ q)
    {W : ℕ → ℕ → Ω → Fin d → ℝ} (hW : ∀ k n, IsUnitUniformVec P (W k n)) :
    HasBoundedMoments P (scaledUniformNoise ΔT q W) (Real.sqrt 3) ΔT q ⊤ := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < ΔT ^ (q + (1 : ℝ) / 2) := Real.rpow_pos_of_pos hΔT _
  have hmeas : ∀ k n, Measurable (scaledUniformNoise ΔT q W k n) := by
    intro k n
    rw [measurable_pi_iff]
    intro i
    simp only [scaledUniformNoise_apply, uniformRescale_apply]
    have hWi := (hW k n).measurable_coord i
    fun_prop
  refine ⟨hsqrt, hΔT, hq, fun k n ↦ (hmeas k n).aestronglyMeasurable,
    fun k n r _ _ _ _ ↦ ?_⟩
  have hae_coord : ∀ i : Fin d, ∀ᵐ ω ∂P, W k n ω i ∈ Icc (0 : ℝ) 1 := by
    intro i
    have hunif : pdf.IsUniform (fun ω ↦ W k n ω i) (Icc (0 : ℝ) 1) P :=
      (ProbabilityTheory.isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mpr ((hW k n).hasLaw_coord i)
    exact hunif.ae_mem_Icc
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin d, W k n ω i ∈ Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_coord
  let M : ℝ := (Real.sqrt 3 * ΔT ^ (q + (1 : ℝ) / 2)) ^ r
  have hae_bound : ∀ᵐ ω ∂P, ‖scaledUniformNoise ΔT q W k n ω‖ ^ r ≤ M := by
    filter_upwards [hae_all] with ω hω
    have hnorm : ‖scaledUniformNoise ΔT q W k n ω‖ ≤
        Real.sqrt 3 * ΔT ^ (q + (1 : ℝ) / 2) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hsqrt.le hs_pos.le)).mpr fun i ↦ ?_
      rw [scaledUniformNoise_apply, uniformRescale_apply, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hs_pos, abs_of_pos hsqrt]
      have h1 : |2 * W k n ω i - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hω i).1], by linarith [(hω i).2]⟩
      calc
        ΔT ^ (q + (1 : ℝ) / 2) * (Real.sqrt 3 * |2 * W k n ω i - 1|)
            ≤ ΔT ^ (q + (1 : ℝ) / 2) * (Real.sqrt 3 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hsqrt.le) hs_pos.le
        _ = Real.sqrt 3 * ΔT ^ (q + (1 : ℝ) / 2) := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm r
  have hm_pow : AEStronglyMeasurable (fun ω ↦ ‖scaledUniformNoise ΔT q W k n ω‖ ^ r) P :=
    ((hmeas k n).norm.pow_const r).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ ‖scaledUniformNoise ΔT q W k n ω‖ ^ r) P := by
    refine Integrable.mono' (integrable_const M) hm_pow ?_
    filter_upwards [hae_bound] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hω
  refine ⟨hint, ?_⟩
  calc
    ∫ ω, ‖scaledUniformNoise ΔT q W k n ω‖ ^ r ∂P ≤ ∫ _, M ∂P :=
        integral_mono_ae hint (integrable_const M) hae_bound
    _ = M := by rw [integral_const, probReal_univ, one_smul]

private lemma pi_norm_pow_le_sum_abs_pow {d : ℕ} (z : Fin d → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ‖z‖ ^ r ≤ ∑ i : Fin d, |z i| ^ r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz : z = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero, zero_pow (by omega : r ≠ 0), Finset.univ_eq_empty, Finset.sum_empty]
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ ‖z i‖₊)
    have hsup : ‖z‖ = |z i₀| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hi₀, coe_nnNorm, Real.norm_eq_abs]
    rw [hsup]
    exact Finset.single_le_sum (f := fun i : Fin d ↦ |z i| ^ r)
      (fun i _ ↦ pow_nonneg (abs_nonneg _) r) (Finset.mem_univ i₀)

private lemma integrable_coord_abs_pow_of_isStdGaussianVec {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin d → ℝ} (hZ : IsStdGaussianVec P Z)
    (i : Fin d) (r : ℕ) :
    Integrable (fun ω ↦ |Z ω i| ^ r) P ∧
      ∫ ω, |Z ω i| ^ r ∂P =
        (2 : ℝ) ^ ((r : ℝ) / 2) * Real.Gamma (((r : ℝ) + 1) / 2) / Real.sqrt Real.pi := by
  have hlaw := hZ.hasLaw_coord i
  have hId_int : Integrable (fun x : ℝ ↦ |x| ^ r) (gaussianReal 0 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [pow_zero]
      exact integrable_const 1
    · have hlp := memLp_id_gaussianReal' (μ := 0) (v := 1) (r : ℝ≥0) ENNReal.coe_ne_top
      have hnorm := hlp.integrable_norm_rpow (by positivity : (r : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
      simpa only [ENNReal.coe_toReal, NNReal.coe_natCast, id_eq, Real.norm_eq_abs,
        Real.rpow_natCast] using hnorm
  have hint : Integrable (fun ω ↦ |Z ω i| ^ r) P := by
    rw [← hlaw.map_eq] at hId_int
    exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp hId_int
  have hval : ∫ ω, |Z ω i| ^ r ∂P =
      (2 : ℝ) ^ ((r : ℝ) / 2) * Real.Gamma (((r : ℝ) + 1) / 2) / Real.sqrt Real.pi := by
    have hm := integral_map (f := fun x : ℝ ↦ |x| ^ r) hlaw.aemeasurable (by fun_prop)
    have hexact := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 r
    simp only [sub_zero, NNReal.coe_one, mul_one] at hexact
    exact hm.symm.trans (by rw [hlaw.map_eq, hexact])
  exact ⟨hint, hval⟩

/-- Second-order (`rMax = 2`) bounded-moments theorem for `scaledGaussianNoise` in dimension
$d \ge 1$ with the explicit constant $C_2 = \sqrt{d}$. -/
theorem hasBoundedMoments_scaledGaussianNoise_two {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ΔT q : ℝ}
    (hΔT : 0 < ΔT) (hq : 0 ≤ q) {Z : ℕ → ℕ → Ω → Fin d → ℝ}
    (hZ : ∀ k n, IsStdGaussianVec P (Z k n)) :
    HasBoundedMoments P (scaledGaussianNoise ΔT q Z) (Real.sqrt d) ΔT q 2 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hs_pos : 0 < ΔT ^ (q + (1 : ℝ) / 2) := Real.rpow_pos_of_pos hΔT _
  have hmeas : ∀ k n, Measurable (scaledGaussianNoise ΔT q Z k n) := by
    intro k n
    rw [measurable_pi_iff]
    intro i
    simp only [scaledGaussianNoise_apply]
    have hZi := (hZ k n).measurable_coord i
    fun_prop
  refine ⟨hsqrt, hΔT, hq, fun k n ↦ (hmeas k n).aestronglyMeasurable,
    fun k n r _ _ hr hr2 ↦ ?_⟩
  have hr_le : r ≤ 2 := by exact_mod_cast hr2
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin d, |Z k n ω i| ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_abs_pow_of_isStdGaussianVec (hZ k n) i 2).1
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z k n ω‖ ^ 2) P := by
    refine Integrable.mono' hsum_int (((hZ k n).measurable.norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pi_norm_pow_le_sum_abs_pow (Z k n ω) (by decide)
  have hZ_sq_le : ∫ ω, ‖Z k n ω‖ ^ 2 ∂P ≤ d := by
    calc
      ∫ ω, ‖Z k n ω‖ ^ 2 ∂P ≤ ∫ ω, ∑ i : Fin d, |Z k n ω i| ^ 2 ∂P :=
          integral_mono hZ_sq_int hsum_int fun ω ↦ pi_norm_pow_le_sum_abs_pow (Z k n ω) (by decide)
      _ = ∑ i : Fin d, ∫ ω, (Z k n ω i) ^ 2 ∂P := by
          rw [integral_finsetSum Finset.univ fun i _ ↦
            (integrable_coord_abs_pow_of_isStdGaussianVec (hZ k n) i 2).1]
          refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all P fun ω ↦ sq_abs _)
      _ = d := by
          have hcoord_sq : ∀ i : Fin d, ∫ ω, (Z k n ω i) ^ 2 ∂P = 1 := by
            intro i
            have hlaw := (hZ k n).hasLaw_coord i
            have hm := integral_map (f := fun x : ℝ ↦ x ^ 2) hlaw.aemeasurable (by fun_prop)
            rw [← hm, hlaw.map_eq, TauCeti.Probability.integral_sq_gaussianReal]
            norm_num
          simp [hcoord_sq]
  interval_cases r
  · have hZ1_int : Integrable (fun ω ↦ ‖Z k n ω‖) P := by
      refine Integrable.mono' (hZ_sq_int.add (integrable_const (1 : ℝ)))
        ((hZ k n).measurable.norm.aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
      simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (‖Z k n ω‖ - 1)]
    have hZ1_le : ∫ ω, ‖Z k n ω‖ ∂P ≤ Real.sqrt d := by
      have hpw : ∀ ω, 2 * Real.sqrt d * ‖Z k n ω‖ ≤ ‖Z k n ω‖ ^ 2 + (d : ℝ) := fun ω ↦ by
        nlinarith [sq_nonneg (‖Z k n ω‖ - Real.sqrt d), Real.sq_sqrt hd_pos.le]
      have hint_lhs : Integrable (fun ω ↦ 2 * Real.sqrt d * ‖Z k n ω‖) P :=
        hZ1_int.const_mul (2 * Real.sqrt d)
      have hint_rhs : Integrable (fun ω ↦ ‖Z k n ω‖ ^ 2 + (d : ℝ)) P :=
        hZ_sq_int.add (integrable_const (d : ℝ))
      have hmono := integral_mono hint_lhs hint_rhs hpw
      rw [integral_const_mul, integral_add hZ_sq_int (integrable_const (d : ℝ)), integral_const,
        probReal_univ, one_smul] at hmono
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      nlinarith
    have hscale : (fun ω ↦ ‖scaledGaussianNoise ΔT q Z k n ω‖ ^ 1) =
        fun ω ↦ ΔT ^ (q + (1 : ℝ) / 2) * ‖Z k n ω‖ := by
      ext ω
      rw [pow_one, scaledGaussianNoise_def, norm_smul, Real.norm_of_nonneg hs_pos.le]
    rw [hscale, pow_one]
    refine ⟨hZ1_int.const_mul _, ?_⟩
    rw [integral_const_mul, mul_comm (Real.sqrt d)]
    exact mul_le_mul_of_nonneg_left hZ1_le hs_pos.le
  · have hscale : (fun ω ↦ ‖scaledGaussianNoise ΔT q Z k n ω‖ ^ 2) =
        fun ω ↦ (ΔT ^ (q + (1 : ℝ) / 2)) ^ 2 * ‖Z k n ω‖ ^ 2 := by
      ext ω
      rw [scaledGaussianNoise_def, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
    rw [hscale]
    refine ⟨hZ_sq_int.const_mul _, ?_⟩
    rw [integral_const_mul, mul_pow, Real.sq_sqrt hd_pos.le, mul_comm (d : ℝ)]
    exact mul_le_mul_of_nonneg_left hZ_sq_le (sq_nonneg _)

/-- Explicit finite-order Gaussian moment constant
$C_{2,\mathrm{Gauss}}(d, R) = 1 + d \cdot 2^{R/2} \Gamma((R + 1)/2) / \sqrt{\pi}$ for all moments
$1 \le r \le R$ on $\mathbb{R}^d$. -/
def gaussianMomentConst (d R : ℕ) : ℝ :=
  1 + (d : ℝ) * ((2 : ℝ) ^ ((R : ℝ) / 2) * Real.Gamma (((R : ℝ) + 1) / 2) / Real.sqrt Real.pi)

/-- Definitional unfolding of `gaussianMomentConst`. -/
lemma gaussianMomentConst_def (d R : ℕ) :
    gaussianMomentConst d R =
      1 + (d : ℝ) *
        ((2 : ℝ) ^ ((R : ℝ) / 2) * Real.Gamma (((R : ℝ) + 1) / 2) / Real.sqrt Real.pi) := by rfl

/-- `gaussianMomentConst d R` is at least $1$, and in particular strictly positive. -/
theorem gaussianMomentConst_pos (d R : ℕ) : 0 < gaussianMomentConst d R := by
  rw [gaussianMomentConst_def]
  have hGamma : 0 < Real.Gamma (((R : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Finite-order (`rMax = (R : ℕ∞)`) bounded-moments theorem for `scaledGaussianNoise` for every
finite cutoff $R \in \mathbb{N}$ in arbitrary dimension $d \in \mathbb{N}$. -/
theorem hasBoundedMoments_scaledGaussianNoise_coe {d : ℕ} (R : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ΔT q : ℝ}
    (hΔT : 0 < ΔT) (hq : 0 ≤ q) {Z : ℕ → ℕ → Ω → Fin d → ℝ}
    (hZ : ∀ k n, IsStdGaussianVec P (Z k n)) :
    HasBoundedMoments P (scaledGaussianNoise ΔT q Z) (gaussianMomentConst d R) ΔT q R := by
  have hs_pos : 0 < ΔT ^ (q + (1 : ℝ) / 2) := Real.rpow_pos_of_pos hΔT _
  have hC_ge_one : 1 ≤ gaussianMomentConst d R := by
    rw [gaussianMomentConst_def]
    have hGamma : 0 < Real.Gamma (((R : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hnn : 0 ≤ (d : ℝ) *
        ((2 : ℝ) ^ ((R : ℝ) / 2) * Real.Gamma (((R : ℝ) + 1) / 2) / Real.sqrt Real.pi) := by
      positivity
    linarith
  have hmeas : ∀ k n, Measurable (scaledGaussianNoise ΔT q Z k n) := by
    intro k n
    rw [measurable_pi_iff]
    intro i
    simp only [scaledGaussianNoise_apply]
    have hZi := (hZ k n).measurable_coord i
    fun_prop
  refine ⟨gaussianMomentConst_pos d R, hΔT, hq, fun k n ↦ (hmeas k n).aestronglyMeasurable,
    fun k n r _ _ hr hrR ↦ ?_⟩
  have hr_le : r ≤ R := by exact_mod_cast hrR
  have hsumR_int : Integrable (fun ω ↦ ∑ i : Fin d, |Z k n ω i| ^ R) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_abs_pow_of_isStdGaussianVec (hZ k n) i R).1
  have hdom_int : Integrable (fun ω ↦ (1 : ℝ) + ∑ i : Fin d, |Z k n ω i| ^ R) P :=
    (integrable_const (1 : ℝ)).add hsumR_int
  have hpw_dom : ∀ ω, ‖Z k n ω‖ ^ r ≤ 1 + ∑ i : Fin d, |Z k n ω i| ^ R := by
    intro ω
    have h1R : ‖Z k n ω‖ ^ r ≤ 1 + ‖Z k n ω‖ ^ R := by
      by_cases hle1 : ‖Z k n ω‖ ≤ 1
      · have hp1 : ‖Z k n ω‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) hle1
        linarith [pow_nonneg (norm_nonneg (Z k n ω)) R]
      · push Not at hle1
        have hpR : ‖Z k n ω‖ ^ r ≤ ‖Z k n ω‖ ^ R := pow_le_pow_right₀ hle1.le hr_le
        linarith
    linarith [pi_norm_pow_le_sum_abs_pow (Z k n ω) (hr.trans hr_le)]
  have hZr_int : Integrable (fun ω ↦ ‖Z k n ω‖ ^ r) P := by
    refine Integrable.mono' hdom_int (((hZ k n).measurable.norm.pow_const r).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hpw_dom ω
  have hZr_le : ∫ ω, ‖Z k n ω‖ ^ r ∂P ≤ gaussianMomentConst d R ^ r := by
    calc
      ∫ ω, ‖Z k n ω‖ ^ r ∂P ≤ ∫ ω, (1 : ℝ) + ∑ i : Fin d, |Z k n ω i| ^ R ∂P :=
          integral_mono hZr_int hdom_int hpw_dom
      _ = 1 + ∑ i : Fin d, ∫ ω, |Z k n ω i| ^ R ∂P := by
          rw [integral_add (integrable_const (1 : ℝ)) hsumR_int, integral_const, probReal_univ,
            one_smul, integral_finsetSum Finset.univ fun i _ ↦
              (integrable_coord_abs_pow_of_isStdGaussianVec (hZ k n) i R).1]
      _ = gaussianMomentConst d R := by
          have hval := fun i : Fin d ↦ (integrable_coord_abs_pow_of_isStdGaussianVec (hZ k n) i R).2
          simp [hval, gaussianMomentConst_def]
      _ ≤ gaussianMomentConst d R ^ r := le_self_pow₀ hC_ge_one (by omega : r ≠ 0)
  have hscale : (fun ω ↦ ‖scaledGaussianNoise ΔT q Z k n ω‖ ^ r) =
      fun ω ↦ (ΔT ^ (q + (1 : ℝ) / 2)) ^ r * ‖Z k n ω‖ ^ r := by
    ext ω
    rw [scaledGaussianNoise_def, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
  rw [hscale]
  refine ⟨hZr_int.const_mul _, ?_⟩
  rw [integral_const_mul, mul_pow, mul_comm (gaussianMomentConst d R ^ r)]
  exact mul_le_mul_of_nonneg_left hZr_le (pow_nonneg hs_pos.le r)

private lemma pow_le_doubleFactorial_add (a : ℕ) :
    ∀ k : ℕ, (2 * a + 1) ^ k ≤ (2 * (a + k) + 1)‼
  | 0 => Nat.succ_le_of_lt (Nat.doubleFactorial_pos _)
  | k + 1 => by
      have hstep : 2 * (a + (k + 1)) + 1 = (2 * (a + k) + 1) + 2 := by omega
      rw [hstep, Nat.doubleFactorial_add_two, pow_succ']
      exact Nat.mul_le_mul (by omega) (pow_le_doubleFactorial_add a k)

/-- **Refutation of `rMax = ⊤` for scaled Gaussian perturbations**: in dimension $d \ge 1$, no
constant $C_2$ can bound $\mathbb{E}[\|\xi^k_n\|^r]$ by $(C_2 \Delta T^{q + 1/2})^r$
simultaneously for all $r \ge 1$ (`rMax = ⊤`), because the even Gaussian moments $(2m - 1)!!$ grow
super-exponentially compared to $C_2^{2m}$. -/
theorem not_hasBoundedMoments_scaledGaussianNoise_top {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C₂ ΔT q : ℝ}
    {Z : ℕ → ℕ → Ω → Fin d → ℝ} (hZ : ∀ k n, IsStdGaussianVec P (Z k n)) :
    ¬ HasBoundedMoments P (scaledGaussianNoise ΔT q Z) C₂ ΔT q ⊤ := by
  intro hMom
  let i₀ : Fin d := ⟨0, hd⟩
  have hs_pos : 0 < ΔT ^ (q + (1 : ℝ) / 2) := Real.rpow_pos_of_pos hMom.step_pos _
  let B : ℕ := Nat.ceil (C₂ ^ 2) + 1
  have hB_pos : 1 ≤ B := Nat.le_add_left 1 _
  have hC2_le_B : C₂ ^ 2 ≤ B := by
    calc
      C₂ ^ 2 ≤ (Nat.ceil (C₂ ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ B := by exact_mod_cast Nat.le_succ _
  let a : ℕ := B ^ 2
  let k : ℕ := B ^ 2 + 1
  let m : ℕ := a + k + 1
  have hm1 : 1 ≤ m := by omega
  have hr1 : 1 ≤ 2 * m := by omega
  have hmom_le := hMom.integral_norm_pow_le le_rfl le_rfl hr1 le_top (k := 1) (n := 1) (r := 2 * m)
  have hMom_int := hMom.integrable_norm_pow le_rfl le_rfl hr1 le_top (k := 1) (n := 1) (r := 2 * m)
  have hcoord_int := (integrable_coord_abs_pow_of_isStdGaussianVec (hZ 1 1) i₀ (2 * m)).1
  have hpw : ∀ ω, (ΔT ^ (q + (1 : ℝ) / 2)) ^ (2 * m) * |Z 1 1 ω i₀| ^ (2 * m) ≤
      ‖scaledGaussianNoise ΔT q Z 1 1 ω‖ ^ (2 * m) := by
    intro ω
    have hle := norm_le_pi_norm (scaledGaussianNoise ΔT q Z 1 1 ω) i₀
    have hp := pow_le_pow_left₀ (norm_nonneg _) hle (2 * m)
    simpa only [scaledGaussianNoise_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos,
      mul_pow] using hp
  have hint_le := integral_mono
    (hcoord_int.const_mul ((ΔT ^ (q + (1 : ℝ) / 2)) ^ (2 * m))) hMom_int hpw
  rw [integral_const_mul] at hint_le
  have hlaw := (hZ 1 1).hasLaw_coord i₀
  have hexact : ∫ ω, |Z 1 1 ω i₀| ^ (2 * m) ∂P = ((2 * m - 1 : ℕ)‼ : ℝ) := by
    have heven : (fun ω ↦ |Z 1 1 ω i₀| ^ (2 * m)) = fun ω ↦ (Z 1 1 ω i₀ - 0) ^ (2 * m) := by
      ext ω; simp [pow_mul, sq_abs]
    rw [heven]
    have hm_map := integral_map (f := fun x : ℝ ↦ (x - 0) ^ (2 * m)) hlaw.aemeasurable (by fun_prop)
    rw [← hm_map, hlaw.map_eq, TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal]
    simp
  rw [hexact] at hint_le
  have hcomb : (ΔT ^ (q + (1 : ℝ) / 2)) ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) ≤
      (C₂ ^ 2) ^ m * (ΔT ^ (q + (1 : ℝ) / 2)) ^ (2 * m) := by
    refine hint_le.trans (hmom_le.trans_eq ?_)
    rw [mul_pow, pow_mul]
  have hdf_le : ((2 * m - 1 : ℕ)‼ : ℝ) ≤ (B : ℝ) ^ m := by
    have h1 : ((2 * m - 1 : ℕ)‼ : ℝ) ≤ (C₂ ^ 2) ^ m := by
      have hs_pow : 0 < (ΔT ^ (q + (1 : ℝ) / 2)) ^ (2 * m) := pow_pos hs_pos (2 * m)
      nlinarith
    exact h1.trans (pow_le_pow_left₀ (sq_nonneg C₂) hC2_le_B m)
  have hdf_gt : B ^ m < (2 * m - 1)‼ := by
    have hm_eq : 2 * m - 1 = 2 * (a + k) + 1 := by omega
    have h1 : B ^ m = (B ^ 2) ^ k := by
      rw [← pow_mul]
      congr 1
      dsimp only [m, a, k]
      omega
    have h2 : (B ^ 2) ^ k < (2 * a + 1) ^ k :=
      Nat.pow_lt_pow_left (by dsimp only [a]; omega) (by dsimp only [k]; omega)
    rw [hm_eq, h1]
    exact lt_of_lt_of_le h2 (pow_le_doubleFactorial_add a k)
  have hdf_gt_real : (B : ℝ) ^ m < ((2 * m - 1 : ℕ)‼ : ℝ) := by exact_mod_cast hdf_gt
  linarith

/-! ### 4. Exact Noise-Floor Lower Bound and End-to-End Linear-System Convergence -/

private def prefixNoiseRollout {d : ℕ} (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) :
    ℕ → ℕ → (ℕ × ℕ → Fin d → ℝ) → Fin d → ℝ
  | 0, n, _ => seqTraj (fun _ ↦ G) u₀ n
  | 1, n, _ => classicParareal G F u₀ 1 n
  | _ + 2, 0, _ => u₀
  | m + 2, n + 1, x =>
      G (prefixNoiseRollout G F u₀ (m + 2) n x) +
        (F (prefixNoiseRollout G F u₀ (m + 1) n x) - G (prefixNoiseRollout G F u₀ (m + 1) n x)) +
        if m + 1 < n then x (m + 1, n) else 0

private lemma prefixNoiseRollout_eq_spararealIter {d : ℕ} {Ω : Type*}
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (ξ : ℕ → ℕ → Ω → Fin d → ℝ)
    (k n : ℕ) (ω : Ω) :
    prefixNoiseRollout G F u₀ k n (fun p ↦ ξ p.1 p.2 ω) = spararealIter G F u₀ ξ k n ω := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simp [prefixNoiseRollout]
  | one => simp [prefixNoiseRollout]
  | more m _ ih1 =>
    induction n with
    | zero => simp [prefixNoiseRollout]
    | succ r ihr =>
      rw [prefixNoiseRollout, ihr, ih1 r,
        ← spararealIter_succ_iter_succ_slice G F u₀ ξ (Nat.le_add_left 1 m) r ω]

private lemma prefixNoiseRollout_eq_of_eqOn {d : ℕ}
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) :
    ∀ (k n : ℕ) (f₁ f₂ : ℕ × ℕ → Fin d → ℝ),
      (∀ p ∈ Finset.range k ×ˢ Finset.range n, f₁ p = f₂ p) →
      prefixNoiseRollout G F u₀ k n f₁ = prefixNoiseRollout G F u₀ k n f₂ := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro _ _ _ _; simp only [prefixNoiseRollout]
  | one => intro _ _ _ _; simp only [prefixNoiseRollout]
  | more a _ iha1 =>
    intro n f₁ f₂ hf
    induction n with
    | zero => simp only [prefixNoiseRollout]
    | succ b ihb =>
      have hrec1 := ihb fun p hp ↦ hf p (by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨hp.1, hp.2.trans (Nat.lt_succ_self b)⟩)
      have hrec2 := iha1 b f₁ f₂ fun p hp ↦ hf p (by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨hp.1.trans (Nat.lt_succ_self (a + 1)), hp.2.trans (Nat.lt_succ_self b)⟩)
      dsimp only [prefixNoiseRollout]
      rw [hrec1, hrec2]
      split_ifs with hlt
      · rw [hf (a + 1, b) (by
          simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩)]
      · rfl

private lemma measurable_prefixNoiseRollout_mono {d : ℕ}
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {k n : ℕ} {S : Finset (ℕ × ℕ)}
    (hsub : Finset.range k ×ˢ Finset.range n ⊆ S)
    (hm : Measurable (fun y : (p : Finset.range k ×ˢ Finset.range n) → Fin d → ℝ ↦
      prefixNoiseRollout G F u₀ k n fun p ↦
        if hp : p ∈ Finset.range k ×ˢ Finset.range n then y ⟨p, hp⟩ else 0)) :
    Measurable (fun x : (p : S) → Fin d → ℝ ↦
      prefixNoiseRollout G F u₀ k n fun p ↦ if hp : p ∈ S then x ⟨p, hp⟩ else 0) := by
  have h_eq : (fun x : (p : S) → Fin d → ℝ ↦
        prefixNoiseRollout G F u₀ k n fun p ↦ if hp : p ∈ S then x ⟨p, hp⟩ else 0) =
      (fun y : (p : Finset.range k ×ˢ Finset.range n) → Fin d → ℝ ↦
        prefixNoiseRollout G F u₀ k n fun p ↦
          if hp : p ∈ Finset.range k ×ˢ Finset.range n then y ⟨p, hp⟩ else 0) ∘
        (fun x (q : Finset.range k ×ˢ Finset.range n) ↦ x ⟨q.1, hsub q.2⟩) := by
    ext x
    exact congr_fun (prefixNoiseRollout_eq_of_eqOn G F u₀ k n _ _ fun p hp ↦ by
      simp only [hp, hsub hp, ↓reduceDIte]) _
  rw [h_eq]
  exact hm.comp (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (⟨q.1, hsub q.2⟩ : S))

private lemma measurable_prefixNoiseRollout_restrict {d : ℕ}
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ}
    (hG : Continuous G) (hD : Continuous (fun x ↦ F x - G x)) :
    ∀ k n : ℕ, Measurable (fun x : (p : Finset.range k ×ˢ Finset.range n) → Fin d → ℝ ↦
      prefixNoiseRollout G F u₀ k n fun p ↦
        if hp : p ∈ Finset.range k ×ˢ Finset.range n then x ⟨p, hp⟩ else 0) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro _; simp only [prefixNoiseRollout]; exact measurable_const
  | one => intro _; simp only [prefixNoiseRollout]; exact measurable_const
  | more m _ ih1 =>
    intro n
    induction n with
    | zero => simp only [prefixNoiseRollout]; exact measurable_const
    | succ r ihr =>
      have hres1 := measurable_prefixNoiseRollout_mono
        (S := Finset.range (m + 2) ×ˢ Finset.range (r + 1))
        (fun p hp ↦ by
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          exact ⟨hp.1, hp.2.trans (Nat.lt_succ_self r)⟩) ihr
      have hres2 := measurable_prefixNoiseRollout_mono
        (S := Finset.range (m + 2) ×ˢ Finset.range (r + 1))
        (fun p hp ↦ by
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          exact ⟨hp.1.trans (Nat.lt_succ_self _), hp.2.trans (Nat.lt_succ_self _)⟩) (ih1 r)
      have hterm3 : Measurable (fun x : (p : Finset.range (m + 2) ×ˢ Finset.range (r + 1)) →
            Fin d → ℝ ↦
          if m + 1 < r then
            if hp : (m + 1, r) ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) then
              x ⟨(m + 1, r), hp⟩ else 0
          else 0) := by
        by_cases hlt : m + 1 < r
        · have hmem : (m + 1, r) ∈ Finset.range (m + 2) ×ˢ Finset.range (r + 1) := by
            simp only [Finset.mem_product, Finset.mem_range]
            exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
          simp only [hlt, ↓reduceIte, hmem, ↓reduceDIte]
          exact measurable_pi_apply _
        · simp only [hlt, ↓reduceIte]
          exact measurable_const
      exact ((hG.measurable.comp hres1).add (hD.measurable.comp hres2)).add hterm3

private lemma le_mse_spararealIter_of_indep_noise {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {u : ℕ → Fin d → ℝ}
    {C₁ L_G C₂₀ ΔT σ₂ : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    {ξ : ℕ → ℕ → Ω → Fin d → ℝ} (hξ_meas : ∀ j m, Measurable (ξ j m))
    (hIndep : ProbabilityTheory.iIndepFun (Function.uncurry ξ) P)
    (hMom₀ : HasBoundedMoments P ξ C₂₀ ΔT 0 2)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hmean : ∫ ω, ξ (k - 1) (n - 1) ω ⟨0, hd⟩ ∂P = 0)
    (hsq : ∫ ω, (ξ (k - 1) (n - 1) ω ⟨0, hd⟩) ^ 2 ∂P = σ₂) :
    σ₂ ≤ mse P u (spararealIter G F u₀ ξ) k n := by
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hk'1 : 1 ≤ k' := by omega
  have hk'n' : k' < n' := by omega
  simp only [Nat.add_sub_cancel] at hmean hsq
  have hG_cont : Continuous G :=
    ((hasPropagatorLipschitz_iff_lipschitzWith G hLipG.pos).mp hLipG).continuous
  have hD_cont : Continuous (fun x ↦ F x - G x) :=
    (LipschitzWith.of_dist_le_mul (K := (C₁ * ΔT ^ (p + 1)).toNNReal) fun x y ↦ by
      have hc₁ : 0 ≤ C₁ * ΔT ^ (p + 1) :=
        mul_nonneg hDefect.c₁_pos.le (pow_nonneg hDefect.step_pos.le _)
      simp only [Real.coe_toNNReal _ hc₁, dist_eq_norm]
      exact hDefect.norm_defect_sub_le x y).continuous
  let Y : Ω → ℝ := fun ω ↦ u (n' + 1) i₀ -
    (G (spararealIter G F u₀ ξ (k' + 1) n' ω) i₀ +
      (F (spararealIter G F u₀ ξ k' n' ω) i₀ - G (spararealIter G F u₀ ξ k' n' ω) i₀))
  let X : Ω → ℝ := fun ω ↦ ξ k' n' ω i₀
  have hdiff : ∀ ω, u (n' + 1) i₀ - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω i₀ =
      Y ω - X ω := by
    intro ω
    rw [spararealIter_succ_iter_succ_slice G F u₀ ξ hk'1 n' ω, ite_eq_left hk'n']
    simp only [Y, X, Pi.add_apply, Pi.sub_apply]
    ring
  have hind : IndepFun Y X P := by
    let S : Finset (ℕ × ℕ) := Finset.range (k' + 1) ×ˢ Finset.range n'
    let T : Finset (ℕ × ℕ) := {(k', n')}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      simp only [S, Finset.mem_product, Finset.mem_range] at hmem
      exact Nat.lt_irrefl n' hmem.2
    have hST := iIndepFun.indepFun_finset S T hdisj hIndep fun q ↦ hξ_meas q.1 q.2
    let ψ₁ : ((q : S) → Fin d → ℝ) → Fin d → ℝ := fun x ↦
      prefixNoiseRollout G F u₀ (k' + 1) n' fun q ↦ if hq : q ∈ S then x ⟨q, hq⟩ else 0
    have hsub₂ : Finset.range k' ×ˢ Finset.range n' ⊆ S := fun q hq ↦ by
      simp only [S, Finset.mem_product, Finset.mem_range] at hq ⊢
      exact ⟨hq.1.trans (Nat.lt_succ_self k'), hq.2⟩
    let ψ₂ : ((q : S) → Fin d → ℝ) → Fin d → ℝ := fun x ↦
      prefixNoiseRollout G F u₀ k' n' fun q ↦ if hq : q ∈ S then x ⟨q, hq⟩ else 0
    have hψ₁_meas : Measurable ψ₁ :=
      measurable_prefixNoiseRollout_restrict hG_cont hD_cont (k' + 1) n'
    have hψ₂_meas : Measurable ψ₂ := by
      have h_eq : ψ₂ =
          (fun y : (q : Finset.range k' ×ˢ Finset.range n') → Fin d → ℝ ↦
            prefixNoiseRollout G F u₀ k' n' fun q ↦
              if hq : q ∈ Finset.range k' ×ˢ Finset.range n' then y ⟨q, hq⟩ else 0) ∘
          (fun x (q : Finset.range k' ×ˢ Finset.range n') ↦ x ⟨q.1, hsub₂ q.2⟩) := by
        ext x
        exact congr_fun (prefixNoiseRollout_eq_of_eqOn G F u₀ k' n' _ _ fun q hq ↦ by
          simp only [hq, hsub₂ hq, ↓reduceDIte]) _
      rw [h_eq]
      exact (measurable_prefixNoiseRollout_restrict hG_cont hD_cont k' n').comp
        (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (⟨q.1, hsub₂ q.2⟩ : S))
    let ΦY : ((q : S) → Fin d → ℝ) → ℝ := fun x ↦
      u (n' + 1) i₀ - (G (ψ₁ x) i₀ + (F (ψ₂ x) i₀ - G (ψ₂ x) i₀))
    have hΦY_meas : Measurable ΦY :=
      measurable_const.sub (((measurable_pi_apply i₀).comp (hG_cont.measurable.comp hψ₁_meas)).add
        ((measurable_pi_apply i₀).comp (hD_cont.measurable.comp hψ₂_meas)))
    let ΦX : ((q : T) → Fin d → ℝ) → ℝ := fun y ↦
      y ⟨(k', n'), Finset.mem_singleton_self _⟩ i₀
    have hΦX_meas : Measurable ΦX := (measurable_pi_apply i₀).comp (measurable_pi_apply _)
    have hY_eq : ΦY ∘ (fun ω (q : S) ↦ Function.uncurry ξ q.1 ω) = Y := by
      ext ω
      dsimp only [Function.comp_apply, ΦY, ψ₁, ψ₂, Y, Function.uncurry]
      have heq1 : prefixNoiseRollout G F u₀ (k' + 1) n'
          (fun q ↦ if hq : q ∈ S then ξ q.1 q.2 ω else 0) =
          spararealIter G F u₀ ξ (k' + 1) n' ω := by
        rw [← prefixNoiseRollout_eq_spararealIter G F u₀ ξ (k' + 1) n' ω]
        exact prefixNoiseRollout_eq_of_eqOn G F u₀ (k' + 1) n' _ _ fun q hq ↦ by
          simp only [S, hq, ↓reduceDIte]
      have heq2 : prefixNoiseRollout G F u₀ k' n'
          (fun q ↦ if hq : q ∈ S then ξ q.1 q.2 ω else 0) =
          spararealIter G F u₀ ξ k' n' ω := by
        rw [← prefixNoiseRollout_eq_spararealIter G F u₀ ξ k' n' ω]
        exact prefixNoiseRollout_eq_of_eqOn G F u₀ k' n' _ _ fun q hq ↦ by
          simp only [hsub₂ hq, ↓reduceDIte]
      rw [heq1, heq2]
    have hX_eq : ΦX ∘ (fun ω (q : T) ↦ Function.uncurry ξ q.1 ω) = X := rfl
    have hcomp := hST.comp hΦY_meas hΦX_meas
    rwa [hY_eq, hX_eq] at hcomp
  have hInt_err : Integrable
      (fun ω ↦ ‖u (n' + 1) - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω‖ ^ 2) P :=
    integrable_norm_sub_sq_spararealIter (u₀ := u₀) hDefect hLipG hMom₀ le_rfl (k' + 1) (n' + 1)
  have hX_meas : Measurable X := (measurable_pi_apply i₀).comp (hξ_meas k' n')
  have hU_meas1 := aestronglyMeasurable_spararealIter (u₀ := u₀) hDefect hLipG
    hMom₀.aestronglyMeasurable (k' + 1) n'
  have hU_meas0 := aestronglyMeasurable_spararealIter (u₀ := u₀) hDefect hLipG
    hMom₀.aestronglyMeasurable k' n'
  have hY_meas : AEStronglyMeasurable Y P :=
    aestronglyMeasurable_const.sub
      (((continuous_apply i₀).comp_aestronglyMeasurable
        (hG_cont.comp_aestronglyMeasurable hU_meas1)).add
      ((continuous_apply i₀).comp_aestronglyMeasurable
        (hD_cont.comp_aestronglyMeasurable hU_meas0)))
  have hX_sq_int : Integrable (fun ω ↦ X ω ^ 2) P := by
    have hnorm_sq := hMom₀.integrable_norm_sq le_rfl hk'1 hk'n'.le
    refine Integrable.mono' hnorm_sq (hX_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (ξ k' n' ω) i₀) 2
  have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    refine Integrable.mono' ((hInt_err.add hX_sq_int).const_mul 2) (hY_meas.pow 2)
      (ae_of_all P fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hYX : Y ω = (u (n' + 1) i₀ - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω i₀) + X ω := by
      linarith [hdiff ω]
    have hcoord_le : (u (n' + 1) i₀ - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω i₀) ^ 2 ≤
        ‖u (n' + 1) - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (norm_le_pi_norm (u (n' + 1) - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω) i₀) 2
    rw [hYX]
    nlinarith [sq_nonneg ((u (n' + 1) i₀ - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω i₀) - X ω)]
  have hX_int : Integrable X P :=
    ((memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable).mpr hX_sq_int).integrable
      one_le_two
  have hY_int : Integrable Y P :=
    (memLp_two_iff_integrable_sq hY_meas |>.mpr hY_sq_int).integrable one_le_two
  have hYX_int : Integrable (fun ω ↦ Y ω * X ω) P := hind.integrable_mul hY_int hX_int
  have hYX_zero : ∫ ω, Y ω * X ω ∂P = 0 := by
    have hprod := hind.integral_mul_eq_mul_integral hY_meas hX_meas.aestronglyMeasurable
    change ∫ ω, Y ω * X ω ∂P = (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P) at hprod
    rw [hprod, hmean, mul_zero]
  have hexpand : (fun ω ↦ (Y ω - X ω) ^ 2) =
      fun ω ↦ (Y ω ^ 2 - 2 * (Y ω * X ω)) + X ω ^ 2 := by
    ext ω; ring
  have hdiff_int : Integrable (fun ω ↦ Y ω ^ 2 - 2 * (Y ω * X ω)) P :=
    hY_sq_int.sub (hYX_int.const_mul 2)
  have hsub_sq_int : Integrable (fun ω ↦ (Y ω - X ω) ^ 2) P := by
    rw [hexpand]
    exact hdiff_int.add hX_sq_int
  have hpw_le : ∀ ω, (Y ω - X ω) ^ 2 ≤
      ‖u (n' + 1) - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω‖ ^ 2 := by
    intro ω
    rw [← hdiff ω, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (norm_le_pi_norm (u (n' + 1) - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω) i₀) 2
  have hint_sub_eq : ∫ ω, (Y ω - X ω) ^ 2 ∂P = (∫ ω, Y ω ^ 2 ∂P) + σ₂ := by
    rw [hexpand, integral_add hdiff_int hX_sq_int,
      integral_sub hY_sq_int (hYX_int.const_mul 2), integral_const_mul, hYX_zero, hsq]
    ring
  have hY_sq_nn : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [mse_def]
  calc
    σ₂ ≤ (∫ ω, Y ω ^ 2 ∂P) + σ₂ := le_add_of_nonneg_left hY_sq_nn
    _ = ∫ ω, (Y ω - X ω) ^ 2 ∂P := hint_sub_eq.symm
    _ ≤ ∫ ω, ‖u (n' + 1) - spararealIter G F u₀ ξ (k' + 1) (n' + 1) ω‖ ^ 2 ∂P :=
        integral_mono hsub_sq_int hInt_err hpw_le

private lemma hasBoundedMoments_zero_of_rpow_scale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ₀ : ℕ → ℕ → Ω → Fin d → ℝ} {C₂ ΔT : ℝ} (q : ℝ) {rMax : ℕ∞}
    (hMom : HasBoundedMoments P ξ₀ C₂ ΔT 0 rMax) :
    HasBoundedMoments P (fun j m ω ↦ (ΔT ^ q) • ξ₀ j m ω) (C₂ * ΔT ^ q) ΔT 0 rMax := by
  have hΔT := hMom.step_pos
  refine ⟨mul_pos hMom.c₂_pos (Real.rpow_pos_of_pos hΔT q), hΔT, le_rfl,
    fun j m ↦ (hMom.aestronglyMeasurable j m).const_smul (ΔT ^ q),
    fun j m r hj hjm hr hrm ↦ ?_⟩
  have hscale : (fun ω ↦ ‖(ΔT ^ q) • ξ₀ j m ω‖ ^ r) =
      fun ω ↦ (ΔT ^ q) ^ r * ‖ξ₀ j m ω‖ ^ r := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hΔT.le q), mul_pow]
  rw [hscale]
  refine ⟨(hMom.integrable_norm_pow hj hjm hr hrm).const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    (ΔT ^ q) ^ r * ∫ ω, ‖ξ₀ j m ω‖ ^ r ∂P
        ≤ (ΔT ^ q) ^ r * (C₂ * ΔT ^ ((0 : ℝ) + 1 / 2)) ^ r :=
          mul_le_mul_of_nonneg_left (hMom.integral_norm_pow_le hj hjm hr hrm)
            (pow_nonneg (Real.rpow_nonneg hΔT.le q) r)
    _ = (C₂ * ΔT ^ q * ΔT ^ ((0 : ℝ) + 1 / 2)) ^ r := by rw [← mul_pow]; ring

private lemma rpow_sq_eq_two_mul_add_one {ΔT : ℝ} (hΔT : 0 < ΔT) (q : ℝ) :
    (ΔT ^ (q + (1 : ℝ) / 2)) ^ 2 = ΔT ^ (2 * q + 1) := by
  rw [← Real.rpow_natCast (ΔT ^ (q + (1 : ℝ) / 2)) 2, ← Real.rpow_mul hΔT.le]
  congr 1
  norm_num
  ring

/-- **Exact Gaussian noise-floor lower bound**: when $d \ge 1$, $2 \le k < n$, and $(Z^j_m)$ are
mutually independent standard Gaussian vectors under $P$, the slicewise mean-square error of
`spararealIter` with `scaledGaussianNoise ΔT q Z` against any trajectory $u$ cannot fall below the
perturbation second moment $\Delta T^{2q + 1}$. -/
theorem le_mse_spararealIter_scaledGaussianNoise {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    {C₁ L_G ΔT : ℝ} (q : ℝ) {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    {Z : ℕ → ℕ → Ω → Fin d → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (Function.uncurry Z) P)
    (hZ : ∀ j m, IsStdGaussianVec P (Z j m))
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ΔT ^ (2 * q + 1) ≤ mse P u (spararealIter G F u₀ (scaledGaussianNoise ΔT q Z)) k n := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hξ_eq : scaledGaussianNoise ΔT q Z =
      fun j m ω ↦ (ΔT ^ q) • scaledGaussianNoise ΔT 0 Z j m ω := by
    ext j m ω i
    simp only [scaledGaussianNoise_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    rw [← mul_assoc, ← Real.rpow_add hΔT q ((1 : ℝ) / 2)]
  have hMom₀ : HasBoundedMoments P (scaledGaussianNoise ΔT q Z)
      (Real.sqrt d * ΔT ^ q) ΔT 0 2 := by
    rw [hξ_eq]
    exact hasBoundedMoments_zero_of_rpow_scale q
      (hasBoundedMoments_scaledGaussianNoise_two hd hΔT le_rfl hZ)
  let s : ℝ := ΔT ^ (q + (1 : ℝ) / 2)
  have hsmul_meas : Measurable (fun z : Fin d → ℝ ↦ s • z) := by fun_prop
  have hξ_meas : ∀ j m, Measurable (scaledGaussianNoise ΔT q Z j m) :=
    fun j m ↦ hsmul_meas.comp (hZ j m).measurable
  have hIndep_ξ : ProbabilityTheory.iIndepFun (Function.uncurry (scaledGaussianNoise ΔT q Z)) P :=
    hIndep.comp (fun _ ↦ fun z : Fin d → ℝ ↦ s • z) (fun _ ↦ hsmul_meas)
  let i₀ : Fin d := ⟨0, hd⟩
  have hlaw := (hZ (k - 1) (n - 1)).hasLaw_coord i₀
  have hmean : ∫ ω, scaledGaussianNoise ΔT q Z (k - 1) (n - 1) ω i₀ ∂P = 0 := by
    simp only [scaledGaussianNoise_apply, integral_const_mul]
    have hm := integral_map (f := fun x : ℝ ↦ x) hlaw.aemeasurable (by fun_prop)
    rw [← hm, hlaw.map_eq, integral_id_gaussianReal, mul_zero]
  have hsq : ∫ ω, (scaledGaussianNoise ΔT q Z (k - 1) (n - 1) ω i₀) ^ 2 ∂P =
      ΔT ^ (2 * q + 1) := by
    have hfn : (fun ω ↦ (scaledGaussianNoise ΔT q Z (k - 1) (n - 1) ω i₀) ^ 2) =
        fun ω ↦ s ^ 2 * (Z (k - 1) (n - 1) ω i₀) ^ 2 := by
      ext ω; simp only [s, scaledGaussianNoise_apply, mul_pow]
    rw [hfn, integral_const_mul]
    have hm := integral_map (f := fun x : ℝ ↦ x ^ 2) hlaw.aemeasurable (by fun_prop)
    rw [← hm, hlaw.map_eq, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num [s, rpow_sq_eq_two_mul_add_one hΔT q]
  exact le_mse_spararealIter_of_indep_noise hd hDefect hLipG hξ_meas hIndep_ξ hMom₀ hk hkn hmean hsq

/-- Maximal mean-square error Gaussian noise-floor bound: for $2 \le k < N$,
$\Delta T^{2q + 1} \le \hat{e}^k$. -/
theorem le_maxMse_spararealIter_scaledGaussianNoise {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    {C₁ L_G ΔT : ℝ} (q : ℝ) {p N : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    {Z : ℕ → ℕ → Ω → Fin d → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (Function.uncurry Z) P)
    (hZ : ∀ j m, IsStdGaussianVec P (Z j m))
    {k : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    ΔT ^ (2 * q + 1) ≤ maxMse P u (spararealIter G F u₀ (scaledGaussianNoise ΔT q Z)) N k :=
  (le_mse_spararealIter_scaledGaussianNoise hd u₀ u q hDefect hLipG hIndep hZ hk
    (Nat.lt_succ_self k)).trans (mse_le_maxMse P u _ (by omega) hkN k)

/-- **Exact uniform noise-floor lower bound**: when $d \ge 1$, $2 \le k < n$, and $(W^j_m)$ are
mutually independent unit-cube uniform vectors under $P$, the slicewise mean-square error of
`spararealIter` with `scaledUniformNoise ΔT q W` against any trajectory $u$ cannot fall below
$\Delta T^{2q + 1}$. -/
theorem le_mse_spararealIter_scaledUniformNoise {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    {C₁ L_G ΔT : ℝ} (q : ℝ) {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    {W : ℕ → ℕ → Ω → Fin d → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (Function.uncurry W) P)
    (hW : ∀ j m, IsUnitUniformVec P (W j m))
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ΔT ^ (2 * q + 1) ≤ mse P u (spararealIter G F u₀ (scaledUniformNoise ΔT q W)) k n := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hξ_eq : scaledUniformNoise ΔT q W =
      fun j m ω ↦ (ΔT ^ q) • scaledUniformNoise ΔT 0 W j m ω := by
    ext j m ω i
    simp only [scaledUniformNoise_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    rw [← mul_assoc, ← Real.rpow_add hΔT q ((1 : ℝ) / 2)]
  have hMom_top := hasBoundedMoments_zero_of_rpow_scale q
    (hasBoundedMoments_scaledUniformNoise hΔT le_rfl hW)
  have hMom₀ : HasBoundedMoments P (scaledUniformNoise ΔT q W)
      (Real.sqrt 3 * ΔT ^ q) ΔT 0 2 := by
    rw [hξ_eq]
    exact ⟨hMom_top.c₂_pos, hΔT, le_rfl, hMom_top.aestronglyMeasurable,
      fun j m r hj hjm hr _ ↦ ⟨hMom_top.integrable_norm_pow hj hjm hr le_top,
        hMom_top.integral_norm_pow_le hj hjm hr le_top⟩⟩
  let s : ℝ := ΔT ^ (q + (1 : ℝ) / 2)
  have htr_meas : Measurable (fun w : Fin d → ℝ ↦ s • uniformRescale w) := by
    rw [measurable_pi_iff]; intro i
    simp only [Pi.smul_apply, smul_eq_mul, uniformRescale_apply]
    have hpi : Measurable (fun w : Fin d → ℝ ↦ w i) := measurable_pi_apply i
    fun_prop
  have hξ_meas : ∀ j m, Measurable (scaledUniformNoise ΔT q W j m) :=
    fun j m ↦ htr_meas.comp (hW j m).measurable
  have hIndep_ξ : ProbabilityTheory.iIndepFun (Function.uncurry (scaledUniformNoise ΔT q W)) P :=
    hIndep.comp (fun _ ↦ fun w : Fin d → ℝ ↦ s • uniformRescale w) (fun _ ↦ htr_meas)
  let i₀ : Fin d := ⟨0, hd⟩
  have hunif_unit : pdf.IsUniform (fun ω ↦ W (k - 1) (n - 1) ω i₀) (Icc (0 : ℝ) 1) P :=
    (ProbabilityTheory.isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mpr
      ((hW (k - 1) (n - 1)).hasLaw_coord i₀)
  have hunif_sqrt3 : pdf.IsUniform
      (fun ω ↦ Real.sqrt 3 * (2 * W (k - 1) (n - 1) ω i₀ - 1))
      (Icc (-Real.sqrt 3) (Real.sqrt 3)) P :=
    ProbabilityTheory.isUniform_Icc_neg_sqrt_three_iff.mpr hunif_unit
  have hmean : ∫ ω, scaledUniformNoise ΔT q W (k - 1) (n - 1) ω i₀ ∂P = 0 := by
    have hfn : (fun ω ↦ scaledUniformNoise ΔT q W (k - 1) (n - 1) ω i₀) =
        fun ω ↦ s * (Real.sqrt 3 * (2 * W (k - 1) (n - 1) ω i₀ - 1)) := by
      ext ω; simp only [s, scaledUniformNoise_apply, uniformRescale_apply]
    rw [hfn, integral_const_mul,
      ProbabilityTheory.integral_eq_zero_of_Icc_neg_sqrt_three hunif_sqrt3, mul_zero]
  have hsq : ∫ ω, (scaledUniformNoise ΔT q W (k - 1) (n - 1) ω i₀) ^ 2 ∂P =
      ΔT ^ (2 * q + 1) := by
    have hfn : (fun ω ↦ (scaledUniformNoise ΔT q W (k - 1) (n - 1) ω i₀) ^ 2) =
        fun ω ↦ s ^ 2 * (Real.sqrt 3 * (2 * W (k - 1) (n - 1) ω i₀ - 1)) ^ 2 := by
      ext ω; simp only [s, scaledUniformNoise_apply, uniformRescale_apply, mul_pow]
    rw [hfn, integral_const_mul,
      ProbabilityTheory.integral_sq_eq_one_of_Icc_neg_sqrt_three hunif_sqrt3, mul_one,
      rpow_sq_eq_two_mul_add_one hΔT q]
  exact le_mse_spararealIter_of_indep_noise hd hDefect hLipG hξ_meas hIndep_ξ hMom₀ hk hkn hmean hsq

/-- Maximal mean-square error uniform noise-floor bound: for $2 \le k < N$,
$\Delta T^{2q + 1} \le \hat{e}^k$. -/
theorem le_maxMse_spararealIter_scaledUniformNoise {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    {C₁ L_G ΔT : ℝ} (q : ℝ) {p N : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    {W : ℕ → ℕ → Ω → Fin d → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (Function.uncurry W) P)
    (hW : ∀ j m, IsUnitUniformVec P (W j m))
    {k : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    ΔT ^ (2 * q + 1) ≤ maxMse P u (spararealIter G F u₀ (scaledUniformNoise ΔT q W)) N k :=
  (le_mse_spararealIter_scaledUniformNoise hd u₀ u q hDefect hLipG hIndep hW hk
    (Nat.lt_succ_self k)).trans (mse_le_maxMse P u _ (by omega) hkN k)

/-- **End-to-end superlinear error bound for linear ODE systems**: specializes
`Papers.arxiv_2211_05496.superlinear_bound` to $u(t) = \exp(t Q) u_0$,
`linearForwardEuler Q ΔT`, `linearExactFlow Q ΔT`, and `scaledGaussianNoise ΔT q Z` ($p = 1$,
$C_1 = \mathrm{linearEulerDefectConst}\; Q\; \Delta T$, $C_2 = \sqrt{d}$). -/
theorem linearSystem_superlinear_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ)
    {N : ℕ} {ΔT q L_G : ℝ} (hΔT : 0 < ΔT) (hq : 0 ≤ q) (hLG : 0 < L_G)
    (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    {Z : ℕ → ℕ → Ω → Fin d → ℝ} (hZ : ∀ k n, IsStdGaussianVec P (Z k n))
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ N) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealIter (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀
      (scaledGaussianNoise ΔT q Z)
    let C₁ := linearEulerDefectConst Q ΔT
    mse P u U k n ≤
      (spararealConstA C₁ ΔT 1 * maxMse P u U N 0) * spararealConstA C₁ ΔT 1 ^ (k - 1) *
          (∑ ℓ ∈ Finset.Iic (n - k),
            (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ) +
        spararealConstLambda (Real.sqrt d) ΔT q *
          ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) *
              spararealConstA C₁ ΔT 1 ^ j * spararealConstB L_G ΔT ^ ℓ := by
  intro u U C₁
  have hu₀ : u 0 = u₀ := by simp [u]
  exact superlinear_bound hu₀
    (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG)
    (hasBoundedMoments_scaledGaussianNoise_two hd hΔT hq hZ)
    le_rfl hk hkn hn

/-- **End-to-end linear error bound for linear ODE systems**: specializes
`Papers.arxiv_2211_05496.linear_bound` to $u(t) = \exp(t Q) u_0$, `linearForwardEuler Q ΔT`,
`linearExactFlow Q ΔT`, and `scaledGaussianNoise ΔT q Z` when `spararealConstB L_G ΔT < 1`. -/
theorem linearSystem_linear_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ)
    {N : ℕ} {ΔT q L_G : ℝ} (hΔT : 0 < ΔT) (hq : 0 ≤ q) (hLG : 0 < L_G)
    (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    (hB : spararealConstB L_G ΔT < 1)
    {Z : ℕ → ℕ → Ω → Fin d → ℝ} (hZ : ∀ k n, IsStdGaussianVec P (Z k n))
    {k : ℕ} (hk : 1 ≤ k) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealIter (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀
      (scaledGaussianNoise ΔT q Z)
    let C₁ := linearEulerDefectConst Q ΔT
    maxMse P u U N k ≤
      maxMse P u U N 1 * (spararealConstA C₁ ΔT 1 / (1 - spararealConstB L_G ΔT)) ^ (k - 1) +
        (spararealConstLambda (Real.sqrt d) ΔT q / (1 - spararealConstB L_G ΔT)) *
          ∑ j ∈ Finset.range (k - 1),
            (spararealConstA C₁ ΔT 1 / (1 - spararealConstB L_G ΔT)) ^ j := by
  intro u U C₁
  have hu₀ : u 0 = u₀ := by simp [u]
  exact linear_bound hu₀
    (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG)
    (hasBoundedMoments_scaledGaussianNoise_two hd hΔT hq hZ)
    le_rfl hB hk

/-- **Two-sided MSE sandwich for linear ODE systems**: for $2 \le k < n \le N$ and mutually
independent standard Gaussian draws $(Z^j_m)$, the mean-square error of SParareal on
$u'(t) = Q u(t)$ is simultaneously bounded below by $\Delta T^{2q + 1}$ and above by the
superlinear error bound. -/
theorem linearSystem_mse_sandwich {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ)
    {N : ℕ} {ΔT q L_G : ℝ} (hΔT : 0 < ΔT) (hq : 0 ≤ q) (hLG : 0 < L_G)
    (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    {Z : ℕ → ℕ → Ω → Fin d → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (Function.uncurry Z) P)
    (hZ : ∀ k n, IsStdGaussianVec P (Z k n))
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hn : n ≤ N) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealIter (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀
      (scaledGaussianNoise ΔT q Z)
    let C₁ := linearEulerDefectConst Q ΔT
    ΔT ^ (2 * q + 1) ≤ mse P u U k n ∧
      mse P u U k n ≤
        (spararealConstA C₁ ΔT 1 * maxMse P u U N 0) * spararealConstA C₁ ΔT 1 ^ (k - 1) *
            (∑ ℓ ∈ Finset.Iic (n - k),
              (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ) +
          spararealConstLambda (Real.sqrt d) ΔT q *
            ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
              (Nat.choose (ℓ + j) ℓ : ℝ) *
                spararealConstA C₁ ΔT 1 ^ j * spararealConstB L_G ΔT ^ ℓ := by
  intro u U C₁
  exact ⟨le_mse_spararealIter_scaledGaussianNoise hd u₀ u q
      (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
      (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG)
      hIndep hZ hk hkn,
    linearSystem_superlinear_bound hd Q u₀ hΔT hq hLG hNormG hZ hk hkn.le hn⟩

end ScaledPerturbations

end Papers.arxiv_2211_05496

end
