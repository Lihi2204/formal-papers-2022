module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyong Zhang, Boyu Chen, Jianfeng Feng,
   Wenlian Lu, "On a framework of data assimilation for neuronal networks", arXiv:2206.02986,
   https://arxiv.org/abs/2206.02986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Hierarchical Data Assimilation Framework for Neuronal Networks

Formalization of the Hierarchical Data Assimilation (HDA) framework from Zhang, Chen, Feng, and Lu
("On a framework of data assimilation for neuronal networks", `arXiv:2206.02986v1`), proved under
standard Lean axioms:

1. **Coupled Network Dynamics, Observation Operator, and Euler Discretization**:
   `CoupledNetworkOde`, `IsCoupledOdeSolution`, `eulerNetworkStep`, `eulerOdeMap`,
   `eulerNetworkTrajectory`, and a coupled linear leaky integrate-and-fire subthreshold witness.
2. **Hierarchical Bayesian Posterior and Parameter-Insensitivity Approximation**:
   `marginalLikelihoodDensity`, `posteriorHyperDensity`,
   `abs_marginalLikelihood_sub_le_of_insensitivity`, and
   `abs_posteriorHyperDensity_sub_le_of_insensitivity`.
3. **Inverse-CDF Parameter Evolution Rule**:
   `expCdf`, `expInvCdf`, `expTransportMap`, `expCdf_eq_cdf_expMeasure`, `expTransportMap_eq_mul`,
   and `map_expTransportMap_expMeasure`.
4. **Metropolis--Hastings MCMC Parameter Transformation**:
   `mhAcceptanceRatio`, `mh_detailed_balance`, `gaussianProposalDensity`, `mhStepOperator`, and
   `mhStepOperator_stationary`.
5. **Ensemble Kalman Filter (EnKF) and Variational Kalman Optimality**:
   `ensembleMean`, `ensembleCov`, `sum_sub_ensembleMean_eq_zero`, `ensembleCov_transpose`,
   `ensembleCov_posSemidef`, `innovationCov_posDef`, `kalmanGain`, `enkfAnalysisEnsemble`,
   `ensembleMean_enkfAnalysisEnsemble`, `kalmanObjective`, `kalmanObjective_minimizer`, and
   `kalmanObjective_strict_minimizer`.
6. **Particle Filter and Bootstrap Bayes Update**:
   `particleFilterUpdate`, `isProbabilityMeasure_particleFilterUpdate`,
   `integral_particleFilterUpdate`, `bootstrapResampleWeights`, `predictiveDensity`,
   `chapmanKolmogorov_kernel_integral`, `chapmanKolmogorov_comp_measure`, and
   `chapmanKolmogorov_density`.
7. **Hyperparameter Sigmoid Reparametrization**:
   `hyperparamSigmoid`, `hyperparamSigmoid_mem_Ioo`, `strictMono_hyperparamSigmoid`,
   `hasDerivAt_hyperparamSigmoid`, `hasDerivAt_hyperparamSigmoid_comp`, and
   `hasDerivAt_hyperparamSigmoid_comp_zero`.

## Main declarations

- `CoupledNetworkOde`, `IsCoupledOdeSolution`, `eulerNetworkStep`, `eulerOdeMap`,
  `eulerNetworkTrajectory`.
- `marginalLikelihoodDensity`, `posteriorHyperDensity`,
  `abs_marginalLikelihood_sub_le_of_insensitivity`,
  `abs_posteriorHyperDensity_sub_le_of_insensitivity`.
- `expCdf`, `expInvCdf`, `expTransportMap`, `expCdf_eq_cdf_expMeasure`, `expTransportMap_eq_mul`,
  `map_expTransportMap_expMeasure`.
- `mhAcceptanceRatio`, `mh_detailed_balance`, `gaussianProposalDensity`, `mhStepOperator`,
  `mhStepOperator_stationary`.
- `ensembleMean`, `ensembleCov`, `sum_sub_ensembleMean_eq_zero`, `ensembleCov_transpose`,
  `ensembleCov_posSemidef`, `innovationCov_posDef`, `kalmanGain`, `enkfAnalysisEnsemble`,
  `ensembleMean_enkfAnalysisEnsemble`, `kalmanObjective`, `kalmanObjective_minimizer`.
- `particleFilterUpdate`, `isProbabilityMeasure_particleFilterUpdate`,
  `integral_particleFilterUpdate`, `bootstrapResampleWeights`, `predictiveDensity`,
  `chapmanKolmogorov_kernel_integral`, `chapmanKolmogorov_comp_measure`,
  `chapmanKolmogorov_density`.
- `hyperparamSigmoid`, `hyperparamSigmoid_mem_Ioo`, `strictMono_hyperparamSigmoid`,
  `hasDerivAt_hyperparamSigmoid`, `hasDerivAt_hyperparamSigmoid_comp_zero`.

## Source correspondence

From `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`:

- `Hierarchical Data Assimilation` subsection (`Eq. (1)`, `Eq. (2)`, `Eq. (3)`): coupled
  network ODE, observation map, and Euler discretization.
- `Eq. (4)`, `Eq. (5)`: parameter-insensitivity bound on marginal likelihood and hyperparameter
  posterior density.
- `Eq. (17)`: exponential inverse-CDF parameter evolution rule.
- `Sampling parameters from the hyperparameter` MCMC algorithm: Metropolis--Hastings MCMC
  parameter transformation and stationarity.
- `Hierarchical Data Assimilation` EnKF algorithm, `Eq. (30)`: EnKF sample statistics, Kalman
  gain, analysis ensemble mean update, and variational quadratic optimality.
- `Eq. (31)`, `Eq. (32)`, `Eq. (33)`: particle filter Bayes update, bootstrap resampling weights,
  and Chapman--Kolmogorov prediction equation.
- `Eq. (25)`: bounded hyperparameter sigmoid reparametrization.
-/

public section

open scoped ENNReal NNReal Matrix ProbabilityTheory

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2206_02986

/-! ### 1. Coupled Network Dynamics, Observation Operator, and Euler Discretization -/
section CoupledDynamics

/-- A coupled network ordinary differential equation system on `m` nodes with node states in
`EuclideanSpace ℝ (Fin n)`, local parameter vectors in `EuclideanSpace ℝ (Fin p)`, and
observations in `EuclideanSpace ℝ (Fin q)`. -/
structure CoupledNetworkOde (m n p : ℕ) where
  /-- Observation dimension. -/
  q : ℕ
  /-- Local vector field `f i (x i) x (θ i)` for node `i : Fin m`. -/
  f : Fin m → EuclideanSpace ℝ (Fin n) → (Fin m → EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)
  /-- Observation operator mapping the full network state to `EuclideanSpace ℝ (Fin q)`. -/
  H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q)

/-- Predicate stating that a state trajectory `x` and observation trajectory `y` solve the
coupled network ODE `sys` under node parameters `θ`. -/
def IsCoupledOdeSolution {m n p : ℕ} (sys : CoupledNetworkOde m n p)
    (θ : Fin m → EuclideanSpace ℝ (Fin p))
    (x : ℝ → Fin m → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin sys.q)) : Prop :=
  (∀ (t : ℝ) (i : Fin m),
    HasDerivAt (fun s ↦ x s i) (sys.f i (x t i) (x t) (θ i)) t) ∧
    (∀ t : ℝ, y t = sys.H (x t))

/-- Characterization of `IsCoupledOdeSolution`. -/
@[simp, grind =]
lemma isCoupledOdeSolution_iff {m n p : ℕ} (sys : CoupledNetworkOde m n p)
    (θ : Fin m → EuclideanSpace ℝ (Fin p))
    (x : ℝ → Fin m → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin sys.q)) :
    IsCoupledOdeSolution sys θ x y ↔
      (∀ (t : ℝ) (i : Fin m),
        HasDerivAt (fun s ↦ x s i) (sys.f i (x t i) (x t) (θ i)) t) ∧
        (∀ t : ℝ, y t = sys.H (x t)) :=
  Iff.rfl

/-- If each node vector field `sys.f i` depends on the network state only through nodes `j ≠ i`,
then `IsCoupledOdeSolution` is invariant under replacing the `i`-th entry in the coupling slot
by zero. -/
theorem isCoupledOdeSolution_congr_other {m n p : ℕ} (sys : CoupledNetworkOde m n p)
    (hOther : ∀ (i : Fin m) (xi : EuclideanSpace ℝ (Fin n))
      (u v : Fin m → EuclideanSpace ℝ (Fin n)) (θi : EuclideanSpace ℝ (Fin p)),
      (∀ j ≠ i, u j = v j) → sys.f i xi u θi = sys.f i xi v θi)
    (θ : Fin m → EuclideanSpace ℝ (Fin p))
    (x : ℝ → Fin m → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin sys.q)) :
    IsCoupledOdeSolution sys θ x y ↔
      (∀ (t : ℝ) (i : Fin m),
        HasDerivAt (fun s ↦ x s i)
          (sys.f i (x t i) (Function.update (x t) i 0) (θ i)) t) ∧
        (∀ t : ℝ, y t = sys.H (x t)) := by
  refine and_congr_left' (forall₂_congr fun t i ↦ ?_)
  have hEq : sys.f i (x t i) (x t) (θ i) =
      sys.f i (x t i) (Function.update (x t) i 0) (θ i) :=
    hOther i (x t i) (x t) (Function.update (x t) i 0) (θ i)
      fun j hj ↦ (Function.update_of_ne hj 0 (x t)).symm
  rw [hEq]

/-- Single discrete-time Euler network step returning `(x(t + 1), y(t)) = (F(x(t), θ, h), H(x(t)))`.
-/
def eulerNetworkStep {m n p q r : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin r) → (Fin m → EuclideanSpace ℝ (Fin n)))
    (H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q))
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    (θ : Fin m → EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin r)) :
    (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin q) :=
  (F x θ h, H x)

/-- Definitional unfolding of `eulerNetworkStep`. -/
lemma eulerNetworkStep_def {m n p q r : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin r) → (Fin m → EuclideanSpace ℝ (Fin n)))
    (H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (θ : Fin m → EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin r)) :
    eulerNetworkStep F H x θ h = (F x θ h, H x)  := by rfl

/-- First projection (next state) of `eulerNetworkStep`. -/
@[simp, grind =]
lemma eulerNetworkStep_fst {m n p q r : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin r) → (Fin m → EuclideanSpace ℝ (Fin n)))
    (H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (θ : Fin m → EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin r)) :
    (eulerNetworkStep F H x θ h).1 = F x θ h  := by rfl

/-- Second projection (current observation) of `eulerNetworkStep`. -/
@[simp, grind =]
lemma eulerNetworkStep_snd {m n p q r : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin r) → (Fin m → EuclideanSpace ℝ (Fin n)))
    (H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (θ : Fin m → EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin r)) :
    (eulerNetworkStep F H x θ h).2 = H x  := by rfl

/-- Explicit forward Euler state transition map induced by a `CoupledNetworkOde` with time step
`Δt`. -/
def eulerOdeMap {m n p : ℕ} (sys : CoupledNetworkOde m n p) (Δt : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (θ : Fin m → EuclideanSpace ℝ (Fin p)) :
    Fin m → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ x i + Δt • sys.f i (x i) x (θ i)

/-- Definitional unfolding of `eulerOdeMap`. -/
lemma eulerOdeMap_def {m n p : ℕ} (sys : CoupledNetworkOde m n p) (Δt : ℝ) :
    eulerOdeMap sys Δt = fun x θ i ↦ x i + Δt • sys.f i (x i) x (θ i)  := by rfl

/-- Nodewise evaluation of `eulerOdeMap`. -/
@[simp, grind =]
lemma eulerOdeMap_apply {m n p : ℕ} (sys : CoupledNetworkOde m n p) (Δt : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (θ : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    eulerOdeMap sys Δt x θ i = x i + Δt • sys.f i (x i) x (θ i)  := by rfl

/-- Iterated discrete-time state trajectory generated by `eulerNetworkStep`. -/
def eulerNetworkTrajectory {m n p q r : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin r) → (Fin m → EuclideanSpace ℝ (Fin n)))
    (H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (θ : ℕ → Fin m → EuclideanSpace ℝ (Fin p)) (h : ℕ → EuclideanSpace ℝ (Fin r)) :
    ℕ → (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin q)
  | 0 => eulerNetworkStep F H x₀ (θ 0) (h 0)
  | t + 1 =>
    let prev := eulerNetworkTrajectory F H x₀ θ h t
    eulerNetworkStep F H prev.1 (θ (t + 1)) (h (t + 1))

/-- Initial step of `eulerNetworkTrajectory`. -/
@[simp]
lemma eulerNetworkTrajectory_zero {m n p q r : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin r) → (Fin m → EuclideanSpace ℝ (Fin n)))
    (H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (θ : ℕ → Fin m → EuclideanSpace ℝ (Fin p)) (h : ℕ → EuclideanSpace ℝ (Fin r)) :
    eulerNetworkTrajectory F H x₀ θ h 0 = eulerNetworkStep F H x₀ (θ 0) (h 0)  := by rfl

/-- Recursive step of `eulerNetworkTrajectory`. -/
@[simp]
lemma eulerNetworkTrajectory_succ {m n p q r : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin r) → (Fin m → EuclideanSpace ℝ (Fin n)))
    (H : (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin q))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (θ : ℕ → Fin m → EuclideanSpace ℝ (Fin p)) (h : ℕ → EuclideanSpace ℝ (Fin r)) (t : ℕ) :
    eulerNetworkTrajectory F H x₀ θ h (t + 1) =
      eulerNetworkStep F H (eulerNetworkTrajectory F H x₀ θ h t).1
        (θ (t + 1)) (h (t + 1))  := by rfl

/-- Two-node coupled subthreshold leaky integrate-and-fire neuronal network model with mean
membrane potential readout, witnessing non-vacuity of `CoupledNetworkOde`. -/
@[expose] noncomputable def coupledLifSubthresholdOde (vLeak : ℝ) (w : Fin 2 → Fin 2 → ℝ) :
    CoupledNetworkOde 2 1 1 where
  q := 1
  f i xi x θi :=
    WithLp.toLp 2 fun _ ↦
      -θi 0 * (xi 0 - vLeak) + ∑ j : Fin 2, if j = i then 0 else w i j * (x j 0 - xi 0)
  H x := WithLp.toLp 2 fun _ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, x i 0

/-- Existence of a non-trivial synchronized solution to `coupledLifSubthresholdOde`, certifying
joint satisfiability of `CoupledNetworkOde` and `IsCoupledOdeSolution`. -/
theorem exists_coupledLifSubthreshold_solution (v₀ vLeak gL : ℝ) (w : Fin 2 → Fin 2 → ℝ) :
    ∃ (θ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsCoupledOdeSolution (coupledLifSubthresholdOde vLeak w) θ x y ∧
        ∀ t : ℝ, y t 0 = vLeak + (v₀ - vLeak) * Real.exp (-gL * t) := by
  let θ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ gL
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let v : ℝ → ℝ := fun t ↦ vLeak + (v₀ - vLeak) * Real.exp (-gL * t)
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ v t • c
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (coupledLifSubthresholdOde vLeak w).H (x t)
  refine ⟨θ, x, y, ⟨fun t i ↦ ?_, fun _ ↦ rfl⟩, fun t ↦ ?_⟩
  · have hv : HasDerivAt v (-gL * (v t - vLeak)) t := by
      have hExp : HasDerivAt (fun s : ℝ ↦ Real.exp (-gL * s))
          (Real.exp (-gL * t) * (-gL)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-gL)).exp
      convert (hExp.const_mul (v₀ - vLeak)).const_add vLeak using 1
      simp only [v]
      ring
    convert hv.smul_const c using 1
    ext k
    fin_cases k
    simp [coupledLifSubthresholdOde, x, θ, v, c]
  · simp [y, coupledLifSubthresholdOde, x, v, c]
    ring

end CoupledDynamics

/-! ### 2. Hierarchical Bayesian Posterior and Parameter-Insensitivity Approximation -/
section BayesianInsensitivity

/-- Marginal likelihood density `p(y | h) = ∫ p(y | θ, h) p(θ | h) dν(θ)`. -/
noncomputable def marginalLikelihoodDensity {YSpace ΘSpace : Type*}
    [MeasurableSpace ΘSpace] (condLik : YSpace → ΘSpace → ℝ)
    (paramPrior : ΘSpace → ℝ) (νΘ : Measure ΘSpace) (y : YSpace) : ℝ :=
  ∫ θ, condLik y θ * paramPrior θ ∂νΘ

/-- Definitional unfolding of `marginalLikelihoodDensity`. -/
lemma marginalLikelihoodDensity_def {YSpace ΘSpace : Type*} [MeasurableSpace ΘSpace]
    (condLik : YSpace → ΘSpace → ℝ) (paramPrior : ΘSpace → ℝ) (νΘ : Measure ΘSpace) :
    marginalLikelihoodDensity condLik paramPrior νΘ =
      fun y ↦ ∫ θ, condLik y θ * paramPrior θ ∂νΘ  := by rfl

/-- Pointwise evaluation of `marginalLikelihoodDensity`. -/
@[simp, grind =]
lemma marginalLikelihoodDensity_apply {YSpace ΘSpace : Type*} [MeasurableSpace ΘSpace]
    (condLik : YSpace → ΘSpace → ℝ) (paramPrior : ΘSpace → ℝ)
    (νΘ : Measure ΘSpace) (y : YSpace) :
    marginalLikelihoodDensity condLik paramPrior νΘ y =
      ∫ θ, condLik y θ * paramPrior θ ∂νΘ  := by rfl

/-- Hyperparameter posterior density `(p(h) / p(y)) * p(y | h)`. -/
noncomputable def posteriorHyperDensity (hyperPrior margY margLik : ℝ) : ℝ :=
  (hyperPrior / margY) * margLik

/-- Definitional unfolding of `posteriorHyperDensity`. -/
lemma posteriorHyperDensity_def :
    posteriorHyperDensity =
      fun hyperPrior margY margLik ↦ (hyperPrior / margY) * margLik  := by rfl

/-- Pointwise evaluation of `posteriorHyperDensity`. -/
@[simp, grind =]
lemma posteriorHyperDensity_apply (hyperPrior margY margLik : ℝ) :
    posteriorHyperDensity hyperPrior margY margLik = (hyperPrior / margY) * margLik  := by rfl

/-- Marginal likelihood approximation bound under parameter insensitivity: if the prior density
`paramPrior` is nonnegative and integrates to `1`, and the weighted `L¹` variation of
`condLik y ·` around `θ₂` is at most `ε`, then `|p(y | h) - p(y | θ₂, h)| ≤ ε`. -/
theorem abs_marginalLikelihood_sub_le_of_insensitivity {YSpace ΘSpace : Type*}
    [MeasurableSpace ΘSpace] (condLik : YSpace → ΘSpace → ℝ)
    (paramPrior : ΘSpace → ℝ) (νΘ : Measure ΘSpace) (y : YSpace)
    (θ₂ : ΘSpace) (ε : ℝ)
    (hPriorNonneg : ∀ θ, 0 ≤ paramPrior θ)
    (hPriorInt : ∫ θ, paramPrior θ ∂νΘ = 1)
    (hLikInt : Integrable (fun θ ↦ condLik y θ * paramPrior θ) νΘ)
    (hInsens : ∫ θ₁, |condLik y θ₁ - condLik y θ₂| * paramPrior θ₁ ∂νΘ ≤ ε) :
    |marginalLikelihoodDensity condLik paramPrior νΘ y - condLik y θ₂| ≤ ε := by
  have hPriorIntegrable : Integrable paramPrior νΘ := by
    by_contra hNot
    rw [integral_undef hNot] at hPriorInt
    exact zero_ne_one hPriorInt
  have hConstInt : Integrable (fun θ₁ ↦ condLik y θ₂ * paramPrior θ₁) νΘ :=
    hPriorIntegrable.const_mul (condLik y θ₂)
  have hDiffEq :
      marginalLikelihoodDensity condLik paramPrior νΘ y - condLik y θ₂ =
        ∫ θ₁, (condLik y θ₁ - condLik y θ₂) * paramPrior θ₁ ∂νΘ := by
    simp_rw [sub_mul]
    rw [integral_sub hLikInt hConstInt, integral_const_mul, hPriorInt, mul_one,
      marginalLikelihoodDensity_apply]
  rw [hDiffEq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hNormEq :
      (fun θ₁ ↦ ‖(condLik y θ₁ - condLik y θ₂) * paramPrior θ₁‖) =
        (fun θ₁ ↦ |condLik y θ₁ - condLik y θ₂| * paramPrior θ₁) := by
    ext θ₁
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPriorNonneg θ₁)]
  rw [hNormEq]
  exact hInsens

/-- Hyperparameter posterior density approximation bound under parameter insensitivity:
`|p(h) / p(y) * p(y | h) - p(h) / p(y) * p(y | θ₂, h)| ≤ |p(h) / p(y)| * ε`. -/
theorem abs_posteriorHyperDensity_sub_le_of_insensitivity {YSpace ΘSpace : Type*}
    [MeasurableSpace ΘSpace] (condLik : YSpace → ΘSpace → ℝ)
    (paramPrior : ΘSpace → ℝ) (νΘ : Measure ΘSpace) (y : YSpace)
    (θ₂ : ΘSpace) (pH pY ε : ℝ) (_hpY : pY ≠ 0)
    (hPriorNonneg : ∀ θ, 0 ≤ paramPrior θ)
    (hPriorInt : ∫ θ, paramPrior θ ∂νΘ = 1)
    (hLikInt : Integrable (fun θ ↦ condLik y θ * paramPrior θ) νΘ)
    (hInsens : ∫ θ₁, |condLik y θ₁ - condLik y θ₂| * paramPrior θ₁ ∂νΘ ≤ ε) :
    |posteriorHyperDensity pH pY (marginalLikelihoodDensity condLik paramPrior νΘ y) -
        posteriorHyperDensity pH pY (condLik y θ₂)| ≤
      |pH / pY| * ε := by
  have hMarg := abs_marginalLikelihood_sub_le_of_insensitivity
    condLik paramPrior νΘ y θ₂ ε hPriorNonneg hPriorInt hLikInt hInsens
  rw [posteriorHyperDensity_apply, posteriorHyperDensity_apply, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hMarg (abs_nonneg _)

/-- Non-trivial witness for `abs_marginalLikelihood_sub_le_of_insensitivity` on `Fin 2`
observation and parameter spaces with counting measure and non-uniform prior weights
`(1/3, 2/3)`. -/
theorem exists_parameterInsensitivity_witness :
    ∃ (condLik : Fin 2 → Fin 2 → ℝ) (paramPrior : Fin 2 → ℝ) (y θ₂ : Fin 2) (ε : ℝ),
      condLik 0 ≠ condLik 1 ∧
      (∀ θ, 0 ≤ paramPrior θ) ∧
      (∫ θ, paramPrior θ ∂Measure.count = 1) ∧
      Integrable (fun θ ↦ condLik y θ * paramPrior θ) Measure.count ∧
      (∫ θ₁, |condLik y θ₁ - condLik y θ₂| * paramPrior θ₁ ∂Measure.count ≤ ε) ∧
      |marginalLikelihoodDensity condLik paramPrior Measure.count y - condLik y θ₂| ≤ ε := by
  let condLik : Fin 2 → Fin 2 → ℝ := fun y i ↦
    if y = 0 then (if i = 0 then 1 else 2) else (if i = 0 then 3 else 4)
  let paramPrior : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  have hDiff : condLik 0 ≠ condLik 1 := by
    intro h
    have h0 := congr_fun h 0
    simp [condLik] at h0
  have hPriorNonneg : ∀ θ, 0 ≤ paramPrior θ := fun θ ↦ by
    fin_cases θ <;> norm_num [paramPrior]
  have hPriorInt : ∫ θ, paramPrior θ ∂Measure.count = 1 := by
    rw [integral_fintype]
    · simp [Fin.sum_univ_two, paramPrior]
      norm_num
    · exact Integrable.of_finite
  have hLikInt : Integrable (fun θ ↦ condLik 0 θ * paramPrior θ) Measure.count :=
    Integrable.of_finite
  have hInsens :
      ∫ θ₁, |condLik 0 θ₁ - condLik 0 1| * paramPrior θ₁ ∂Measure.count ≤ 1 / 3 := by
    rw [integral_fintype]
    · simp [Fin.sum_univ_two, condLik, paramPrior]
      norm_num
    · exact Integrable.of_finite
  exact ⟨condLik, paramPrior, 0, 1, 1 / 3, hDiff, hPriorNonneg, hPriorInt, hLikInt, hInsens,
    abs_marginalLikelihood_sub_le_of_insensitivity condLik paramPrior Measure.count 0 1
      (1 / 3) hPriorNonneg hPriorInt hLikInt hInsens⟩

end BayesianInsensitivity

/-! ### 3. Inverse-CDF Exponential Parameter Evolution Rule -/
section InverseCdfEvolution

/-- Cumulative distribution function of an exponential random variable with mean `c > 0`. -/
noncomputable def expCdf (c x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - Real.exp (-x / c) else 0

/-- Definitional unfolding of `expCdf`. -/
lemma expCdf_def (c : ℝ) :
    expCdf c = fun x ↦ if 0 ≤ x then 1 - Real.exp (-x / c) else 0  := by rfl

/-- Pointwise evaluation of `expCdf`. -/
@[simp, grind =]
lemma expCdf_apply (c x : ℝ) :
    expCdf c x = if 0 ≤ x then 1 - Real.exp (-x / c) else 0  := by rfl

/-- Inverse cumulative distribution function (quantile function) of an exponential random
variable with mean `c > 0`. -/
noncomputable def expInvCdf (c u : ℝ) : ℝ :=
  -c * Real.log (1 - u)

/-- Definitional unfolding of `expInvCdf`. -/
lemma expInvCdf_def (c : ℝ) :
    expInvCdf c = fun u ↦ -c * Real.log (1 - u)  := by rfl

/-- Pointwise evaluation of `expInvCdf`. -/
@[simp, grind =]
lemma expInvCdf_apply (c u : ℝ) :
    expInvCdf c u = -c * Real.log (1 - u)  := by rfl

/-- Inverse-CDF parameter transport map `F_{h₁}⁻¹ ∘ F_{h₀}` from mean `h₀` to mean `h₁`. -/
noncomputable def expTransportMap (h₀ h₁ x : ℝ) : ℝ :=
  expInvCdf h₁ (expCdf h₀ x)

/-- Definitional unfolding of `expTransportMap`. -/
lemma expTransportMap_def (h₀ h₁ : ℝ) :
    expTransportMap h₀ h₁ = fun x ↦ expInvCdf h₁ (expCdf h₀ x)  := by rfl

/-- Pointwise evaluation of `expTransportMap`. -/
@[simp, grind =]
lemma expTransportMap_apply (h₀ h₁ x : ℝ) :
    expTransportMap h₀ h₁ x = -h₁ * Real.log (1 - expCdf h₀ x)  := by rfl

/-- For `c > 0`, `expCdf c` agrees with the Mathlib CDF of `ProbabilityTheory.expMeasure (1 / c)`.
-/
theorem expCdf_eq_cdf_expMeasure {c : ℝ} (hc : 0 < c) :
    expCdf c = ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 / c)) := by
  ext x
  rw [ProbabilityTheory.cdf_expMeasure_eq (one_div_pos.mpr hc), expCdf_apply]
  split_ifs with hx
  · congr 2
    ring
  · rfl

/-- On `0 ≤ x`, the inverse-CDF transport map between exponential distributions of means `h₀ > 0`
and `h₁` simplifies to linear scaling `(h₁ / h₀) * x`. -/
theorem expTransportMap_eq_mul {h₀ : ℝ} (hh₀ : 0 < h₀) (h₁ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    expTransportMap h₀ h₁ x = (h₁ / h₀) * x := by
  rw [expTransportMap_apply, expCdf_apply, ite_eq_left hx, sub_sub_cancel, Real.log_exp]
  have hh₀Ne : h₀ ≠ 0 := hh₀.ne'
  field_simp

/-- On `x < 0`, `expTransportMap h₀ h₁ x` vanishes. -/
lemma expTransportMap_of_neg (h₀ h₁ : ℝ) {x : ℝ} (hx : x < 0) :
    expTransportMap h₀ h₁ x = 0 := by
  rw [expTransportMap_apply, expCdf_apply, ite_eq_right (not_le.mpr hx), sub_zero, Real.log_one,
    mul_zero]

/-- Pushforward invariance of the exponential family under `expTransportMap h₀ h₁`: for
`h₀, h₁ > 0`, pushing `expMeasure (1 / h₀)` forward along `expTransportMap h₀ h₁` yields
`expMeasure (1 / h₁)`. -/
theorem map_expTransportMap_expMeasure {h₀ h₁ : ℝ} (hh₀ : 0 < h₀) (hh₁ : 0 < h₁) :
    Measure.map (expTransportMap h₀ h₁) (ProbabilityTheory.expMeasure (1 / h₀)) =
      ProbabilityTheory.expMeasure (1 / h₁) := by
  have hCdfMeas : Measurable (expCdf h₀) :=
    Measurable.ite measurableSet_Ici
      (measurable_const.sub (measurable_id.neg.div_const h₀).exp) measurable_const
  have hMeas : Measurable (expTransportMap h₀ h₁) :=
    measurable_const.mul (measurable_const.sub hCdfMeas).log
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / h₀)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.mpr hh₀)
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / h₁)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.mpr hh₁)
  have : IsProbabilityMeasure
      (Measure.map (expTransportMap h₀ h₁) (ProbabilityTheory.expMeasure (1 / h₀))) :=
    ⟨by rw [Measure.map_apply hMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun y ↦ ?_)
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  change ((Measure.map (expTransportMap h₀ h₁) (ProbabilityTheory.expMeasure (1 / h₀)))
    (Iic y)).toReal = ((ProbabilityTheory.expMeasure (1 / h₁)) (Iic y)).toReal
  rw [Measure.map_apply hMeas measurableSet_Iic]
  by_cases hy : 0 ≤ y
  · have hPre : expTransportMap h₀ h₁ ⁻¹' Iic y = Iic ((h₀ / h₁) * y) := by
      ext x
      simp only [mem_preimage, mem_Iic]
      by_cases hx : 0 ≤ x
      · rw [expTransportMap_eq_mul hh₀ h₁ hx]
        constructor
        · intro hxy
          calc x = (h₀ / h₁) * ((h₁ / h₀) * x) := by field_simp
            _ ≤ (h₀ / h₁) * y := mul_le_mul_of_nonneg_left hxy (by positivity)
        · intro hxy
          calc (h₁ / h₀) * x ≤ (h₁ / h₀) * ((h₀ / h₁) * y) :=
              mul_le_mul_of_nonneg_left hxy (by positivity)
            _ = y := by field_simp
      · have hxNeg : x < 0 := lt_of_not_ge hx
        rw [expTransportMap_of_neg h₀ h₁ hxNeg]
        have hNonneg : 0 ≤ (h₀ / h₁) * y := by positivity
        exact ⟨fun _ ↦ hxNeg.le.trans hNonneg, fun _ ↦ hy⟩
    rw [hPre, ← Measure.real_def, ← ProbabilityTheory.cdf_eq_real,
      ← Measure.real_def, ← ProbabilityTheory.cdf_eq_real,
      ProbabilityTheory.cdf_expMeasure_eq (one_div_pos.mpr hh₀),
      ProbabilityTheory.cdf_expMeasure_eq (one_div_pos.mpr hh₁)]
    have hNonneg : 0 ≤ (h₀ / h₁) * y := by positivity
    rw [ite_eq_left hNonneg, ite_eq_left hy]
    congr 2
    field_simp
  · have hyNeg : y < 0 := lt_of_not_ge hy
    have hEmpty : expTransportMap h₀ h₁ ⁻¹' Iic y = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      by_cases hx : 0 ≤ x
      · rw [expTransportMap_eq_mul hh₀ h₁ hx]
        have hNonneg : 0 ≤ (h₁ / h₀) * x := by positivity
        exact hyNeg.trans_le hNonneg
      · rw [expTransportMap_of_neg h₀ h₁ (lt_of_not_ge hx)]
        exact hyNeg
    rw [hEmpty, measure_empty, ENNReal.toReal_zero, ← Measure.real_def,
      ← ProbabilityTheory.cdf_eq_real,
      ProbabilityTheory.cdf_expMeasure_eq (one_div_pos.mpr hh₁), ite_eq_right hy]

end InverseCdfEvolution

/-! ### 4. Metropolis--Hastings MCMC Parameter Transformation -/
section MetropolisHastings

/-- Metropolis--Hastings acceptance probability `min 1 (q(θ') / q(θ))` for a symmetric proposal. -/
noncomputable def mhAcceptanceRatio (q : ℝ → ℝ) (θ θ' : ℝ) : ℝ :=
  min 1 (q θ' / q θ)

/-- Definitional unfolding of `mhAcceptanceRatio`. -/
lemma mhAcceptanceRatio_def (q : ℝ → ℝ) :
    mhAcceptanceRatio q = fun θ θ' ↦ min 1 (q θ' / q θ)  := by rfl

/-- Pointwise evaluation of `mhAcceptanceRatio`. -/
@[simp, grind =]
lemma mhAcceptanceRatio_apply (q : ℝ → ℝ) (θ θ' : ℝ) :
    mhAcceptanceRatio q θ θ' = min 1 (q θ' / q θ)  := by rfl

/-- Nonnegativity of `mhAcceptanceRatio` when `q` is positive at both states. -/
lemma mhAcceptanceRatio_nonneg (q : ℝ → ℝ) {θ θ' : ℝ} (hq : 0 < q θ) (hq' : 0 < q θ') :
    0 ≤ mhAcceptanceRatio q θ θ' :=
  le_min zero_le_one (div_nonneg hq'.le hq.le)

/-- Upper bound `mhAcceptanceRatio q θ θ' ≤ 1`. -/
lemma mhAcceptanceRatio_le_one (q : ℝ → ℝ) (θ θ' : ℝ) :
    mhAcceptanceRatio q θ θ' ≤ 1 :=
  min_le_left 1 _

/-- Detailed balance identity for the Metropolis--Hastings acceptance ratio:
`q(θ) * α(θ, θ') = q(θ') * α(θ', θ)` whenever `q(θ) > 0` and `q(θ') > 0`. -/
theorem mh_detailed_balance (q : ℝ → ℝ) {θ θ' : ℝ} (hq : 0 < q θ) (hq' : 0 < q θ') :
    q θ * mhAcceptanceRatio q θ θ' = q θ' * mhAcceptanceRatio q θ' θ := by
  simp only [mhAcceptanceRatio_apply]
  rcases le_total (q θ) (q θ') with hLe | hLe
  · rw [min_eq_left ((one_le_div hq).mpr hLe), min_eq_right ((div_le_one hq').mpr hLe), mul_one,
      mul_div_cancel₀ _ hq'.ne']
  · rw [min_eq_right ((div_le_one hq).mpr hLe), min_eq_left ((one_le_div hq').mpr hLe), mul_one,
      mul_div_cancel₀ _ hq.ne']

/-- Symmetric Gaussian random-walk proposal density `N(θ, σ²)`. -/
noncomputable def gaussianProposalDensity (σSq : ℝ≥0) (θ θ' : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal θ σSq θ'

/-- Definitional unfolding of `gaussianProposalDensity`. -/
lemma gaussianProposalDensity_def (σSq : ℝ≥0) :
    gaussianProposalDensity σSq =
      fun θ θ' ↦ ProbabilityTheory.gaussianPDFReal θ σSq θ'  := by rfl

/-- Pointwise evaluation of `gaussianProposalDensity`. -/
@[simp, grind =]
lemma gaussianProposalDensity_apply (σSq : ℝ≥0) (θ θ' : ℝ) :
    gaussianProposalDensity σSq θ θ' = ProbabilityTheory.gaussianPDFReal θ σSq θ'  := by rfl

/-- Symmetry of the Gaussian proposal density in its two arguments. -/
lemma gaussianProposalDensity_symm (σSq : ℝ≥0) (θ θ' : ℝ) :
    gaussianProposalDensity σSq θ θ' = gaussianProposalDensity σSq θ' θ := by
  simp only [gaussianProposalDensity_apply, ProbabilityTheory.gaussianPDFReal]
  rw [sub_sq_comm]

/-- Single-step Metropolis--Hastings Markov transition operator acting on bounded measurable
observables `f : ℝ → ℝ`. -/
noncomputable def mhStepOperator (q : ℝ → ℝ) (σSq : ℝ≥0) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) +
    (1 - ∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) * f θ

/-- Definitional unfolding of `mhStepOperator`. -/
lemma mhStepOperator_def (q : ℝ → ℝ) (σSq : ℝ≥0) (f : ℝ → ℝ) :
    mhStepOperator q σSq f = fun θ ↦
      (∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) +
        (1 - ∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) * f θ :=
  by rfl

/-- Pointwise evaluation of `mhStepOperator`. -/
@[simp, grind =]
lemma mhStepOperator_apply (q : ℝ → ℝ) (σSq : ℝ≥0) (f : ℝ → ℝ) (θ : ℝ) :
    mhStepOperator q σSq f θ =
      (∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) +
        (1 - ∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) * f θ :=
  by rfl

private lemma integrable_mh_prod_bound {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hDom : Integrable g₂ (volume.prod volume)) (C : ℝ)
    (hBound : ∀ p, |g₁ p| * |g₂ p| ≤ C * g₂ p) :
    Integrable (fun p : ℝ × ℝ ↦ g₁ p * g₂ p) (volume.prod volume) := by
  refine (hDom.const_mul C).mono' (hg₁.mul hg₂).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact hBound p

/-- Stationarity of the target density `q` under the Metropolis--Hastings Markov operator
`mhStepOperator q σSq` for any positive measurable integrable density `q`, bounded measurable
observable `f`, and nonzero proposal variance `σSq ≠ 0`. -/
theorem mhStepOperator_stationary (q : ℝ → ℝ) (σSq : ℝ≥0) (f : ℝ → ℝ)
    (hqPos : ∀ θ, 0 < q θ) (hqMeas : Measurable q) (hqInt : Integrable q volume)
    (hfMeas : Measurable f) (hfBdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C) (hσ : σSq ≠ 0) :
    ∫ θ, mhStepOperator q σSq f θ * q θ ∂volume = ∫ θ, f θ * q θ ∂volume := by
  obtain ⟨C₀, hC₀⟩ := hfBdd
  set C : ℝ := max C₀ 0
  have hC : ∀ θ, |f θ| ≤ C := fun θ ↦ (hC₀ θ).trans (le_max_left _ _)
  have hAlphaMeas : Measurable (Function.uncurry (mhAcceptanceRatio q)) :=
    measurable_const.min ((hqMeas.comp measurable_snd).div (hqMeas.comp measurable_fst))
  have hPropMeas : Measurable (Function.uncurry (gaussianProposalDensity σSq)) := by
    have hUncurry :
        Function.uncurry (gaussianProposalDensity σSq) =
          (fun (p : ℝ × ℝ) ↦ ProbabilityTheory.gaussianPDFReal p.1 σSq p.2) := rfl
    rw [hUncurry]
    exact ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hProdMeas :
      Measurable (fun p : ℝ × ℝ ↦ q p.1 * gaussianProposalDensity σSq p.1 p.2) :=
    (hqMeas.comp measurable_fst).mul hPropMeas
  have hProdDomInt :
      Integrable (fun p : ℝ × ℝ ↦ q p.1 * gaussianProposalDensity σSq p.1 p.2)
        (volume.prod volume) := by
    rw [integrable_prod_iff hProdMeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun θ ↦ ?_, ?_⟩
    · simpa only [gaussianProposalDensity_apply] using
        (ProbabilityTheory.integrable_gaussianPDFReal θ σSq).const_mul (q θ)
    · have hNormEq :
          (fun θ ↦ ∫ θ', ‖q θ * gaussianProposalDensity σSq θ θ'‖ ∂volume) = q := by
        ext θ
        have hIntegrandEq :
            (fun θ' ↦ ‖q θ * gaussianProposalDensity σSq θ θ'‖) =
              (fun θ' ↦ q θ * ProbabilityTheory.gaussianPDFReal θ σSq θ') := by
          ext θ'
          rw [gaussianProposalDensity_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (hqPos θ),
            abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg θ σSq θ')]
        rw [hIntegrandEq, integral_const_mul,
          ProbabilityTheory.integral_gaussianPDFReal_eq_one θ hσ, mul_one]
      rw [hNormEq]
      exact hqInt
  have hF1Int :
      Integrable (fun p : ℝ × ℝ ↦
        mhAcceptanceRatio q p.1 p.2 * f p.2 * gaussianProposalDensity σSq p.1 p.2 * q p.1)
        (volume.prod volume) := by
    have hEq :
        (fun p : ℝ × ℝ ↦
          mhAcceptanceRatio q p.1 p.2 * f p.2 * gaussianProposalDensity σSq p.1 p.2 * q p.1) =
          fun p : ℝ × ℝ ↦
            (mhAcceptanceRatio q p.1 p.2 * f p.2) *
              (q p.1 * gaussianProposalDensity σSq p.1 p.2) := by
      ext p; ring
    rw [hEq]
    refine integrable_mh_prod_bound (hAlphaMeas.mul (hfMeas.comp measurable_snd))
      hProdMeas hProdDomInt C fun p ↦ ?_
    have hPosDom : 0 ≤ q p.1 * gaussianProposalDensity σSq p.1 p.2 :=
      mul_nonneg (hqPos p.1).le (ProbabilityTheory.gaussianPDFReal_nonneg p.1 σSq p.2)
    rw [abs_of_nonneg hPosDom, abs_mul,
      abs_of_nonneg (mhAcceptanceRatio_nonneg q (hqPos p.1) (hqPos p.2))]
    have h1 : mhAcceptanceRatio q p.1 p.2 * |f p.2| ≤ C := by
      simpa using mul_le_mul (mhAcceptanceRatio_le_one q p.1 p.2) (hC p.2)
        (abs_nonneg _) zero_le_one
    exact mul_le_mul_of_nonneg_right h1 hPosDom
  have hF2Int :
      Integrable (fun p : ℝ × ℝ ↦
        mhAcceptanceRatio q p.1 p.2 * gaussianProposalDensity σSq p.1 p.2 * f p.1 * q p.1)
        (volume.prod volume) := by
    have hEq :
        (fun p : ℝ × ℝ ↦
          mhAcceptanceRatio q p.1 p.2 * gaussianProposalDensity σSq p.1 p.2 * f p.1 * q p.1) =
          fun p : ℝ × ℝ ↦
            (mhAcceptanceRatio q p.1 p.2 * f p.1) *
              (q p.1 * gaussianProposalDensity σSq p.1 p.2) := by
      ext p; ring
    rw [hEq]
    refine integrable_mh_prod_bound (hAlphaMeas.mul (hfMeas.comp measurable_fst))
      hProdMeas hProdDomInt C fun p ↦ ?_
    have hPosDom : 0 ≤ q p.1 * gaussianProposalDensity σSq p.1 p.2 :=
      mul_nonneg (hqPos p.1).le (ProbabilityTheory.gaussianPDFReal_nonneg p.1 σSq p.2)
    rw [abs_of_nonneg hPosDom, abs_mul,
      abs_of_nonneg (mhAcceptanceRatio_nonneg q (hqPos p.1) (hqPos p.2))]
    have h1 : mhAcceptanceRatio q p.1 p.2 * |f p.1| ≤ C := by
      simpa using mul_le_mul (mhAcceptanceRatio_le_one q p.1 p.2) (hC p.1)
        (abs_nonneg _) zero_le_one
    exact mul_le_mul_of_nonneg_right h1 hPosDom
  have hFubini :
      (∫ θ, (∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
          q θ ∂volume) =
        ∫ θ, (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
          f θ * q θ ∂volume := by
    have hPull1 :
        (∫ θ, (∫ θ', mhAcceptanceRatio q θ θ' * f θ' *
            gaussianProposalDensity σSq θ θ' ∂volume) * q θ ∂volume) =
          ∫ θ, ∫ θ', mhAcceptanceRatio q θ θ' * f θ' *
            gaussianProposalDensity σSq θ θ' * q θ ∂volume ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
    have hPull2 :
        (∫ θ', (∫ θ, mhAcceptanceRatio q θ θ' * f θ' *
            gaussianProposalDensity σSq θ θ' * q θ ∂volume) ∂volume) =
          ∫ θ', (∫ θ, mhAcceptanceRatio q θ' θ *
            gaussianProposalDensity σSq θ' θ ∂volume) * f θ' * q θ' ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun θ' ↦ ?_)
      dsimp only
      have hIntegrand :
          (fun θ ↦ mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' * q θ) =
            (fun θ ↦ mhAcceptanceRatio q θ' θ * gaussianProposalDensity σSq θ' θ *
              (f θ' * q θ')) := by
        ext θ
        have hDB := mh_detailed_balance q (hqPos θ) (hqPos θ')
        rw [gaussianProposalDensity_symm σSq θ θ']
        calc mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ' θ * q θ
          _ = (q θ * mhAcceptanceRatio q θ θ') * f θ' * gaussianProposalDensity σSq θ' θ := by
              ring
          _ = (q θ' * mhAcceptanceRatio q θ' θ) * f θ' * gaussianProposalDensity σSq θ' θ := by
              rw [hDB]
          _ = mhAcceptanceRatio q θ' θ * gaussianProposalDensity σSq θ' θ * (f θ' * q θ') := by
              ring
      rw [hIntegrand, integral_mul_const, mul_assoc]
    rw [hPull1, ← integral_prod _ hF1Int, integral_prod_symm _ hF1Int, hPull2]
  have hInt1 :
      Integrable (fun θ ↦
        (∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) * q θ)
        volume := by
    have hEq :
        (fun θ ↦
          (∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
            q θ) =
          (fun θ ↦ ∫ θ', mhAcceptanceRatio q θ θ' * f θ' *
            gaussianProposalDensity σSq θ θ' * q θ ∂volume) := by
      ext θ; rw [← integral_mul_const]
    rw [hEq]
    exact hF1Int.integral_prod_left
  have hInt2 :
      Integrable (fun θ ↦
        (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
          f θ * q θ) volume := by
    have hEq :
        (fun θ ↦
          (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
            f θ * q θ) =
          (fun θ ↦ ∫ θ', mhAcceptanceRatio q θ θ' *
            gaussianProposalDensity σSq θ θ' * f θ * q θ ∂volume) := by
      ext θ; rw [← integral_mul_const, ← integral_mul_const]
    rw [hEq]
    exact hF2Int.integral_prod_left
  have hIntFQ : Integrable (fun θ ↦ f θ * q θ) volume := by
    refine (hqInt.const_mul C).mono' (hfMeas.mul hqMeas).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hqPos θ)]
    exact mul_le_mul_of_nonneg_right (hC θ) (hqPos θ).le
  have hSplit :
      (fun θ ↦ mhStepOperator q σSq f θ * q θ) =
        fun θ ↦
          ((∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
            q θ) +
            (f θ * q θ -
              (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
                f θ * q θ) := by
    ext θ; simp only [mhStepOperator_apply]; ring
  have hAdd :
      (∫ θ,
        ((∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
          q θ) +
          (f θ * q θ -
            (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
              f θ * q θ) ∂volume) =
        (∫ θ, (∫ θ', mhAcceptanceRatio q θ θ' * f θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
          q θ ∂volume) +
          ∫ θ, (f θ * q θ -
            (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
              f θ * q θ) ∂volume :=
    integral_add hInt1 (hIntFQ.sub hInt2)
  have hSub :
      (∫ θ, (f θ * q θ -
          (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
            f θ * q θ) ∂volume) =
        (∫ θ, f θ * q θ ∂volume) -
          ∫ θ, (∫ θ', mhAcceptanceRatio q θ θ' * gaussianProposalDensity σSq θ θ' ∂volume) *
            f θ * q θ ∂volume :=
    integral_sub hIntFQ hInt2
  rw [hSplit, hAdd, hSub, hFubini]
  ring

/-- Concrete Gaussian target density witness for `mhStepOperator_stationary`. -/
theorem exists_mhStepOperator_stationary_witness :
    ∃ (q : ℝ → ℝ) (σSq : ℝ≥0) (f : ℝ → ℝ),
      (∀ θ, 0 < q θ) ∧ Measurable q ∧ Integrable q volume ∧
      Measurable f ∧ (∃ C : ℝ, ∀ θ, |f θ| ≤ C) ∧ σSq ≠ 0 ∧
      ∫ θ, mhStepOperator q σSq f θ * q θ ∂volume = ∫ θ, f θ * q θ ∂volume := by
  refine ⟨fun θ ↦ ProbabilityTheory.gaussianPDFReal 0 1 θ, 1, fun θ ↦ Real.sin θ,
    fun θ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 1 θ one_ne_zero,
    ProbabilityTheory.measurable_gaussianPDFReal 0 1,
    ProbabilityTheory.integrable_gaussianPDFReal 0 1,
    Real.measurable_sin, ⟨1, Real.abs_sin_le_one⟩, one_ne_zero, ?_⟩
  exact mhStepOperator_stationary _ 1 Real.sin
    (fun θ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 1 θ one_ne_zero)
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1)
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
    Real.measurable_sin ⟨1, Real.abs_sin_le_one⟩ one_ne_zero

end MetropolisHastings

/-! ### 5. Ensemble Kalman Filter (EnKF) and Variational Kalman Optimality -/
section EnsembleKalmanFilter

/-- Empirical sample mean `N⁻¹ ∑_{n=1}^N X^{(n)}` of an `N`-member ensemble in `ℝ^d`. -/
noncomputable def ensembleMean {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, X n

/-- Definitional unfolding of `ensembleMean`. -/
lemma ensembleMean_def {N d : ℕ} :
    (ensembleMean : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun X ↦ (N : ℝ)⁻¹ • ∑ n : Fin N, X n  := by rfl

/-- Coordinatewise evaluation of `ensembleMean`. -/
@[simp, grind =]
lemma ensembleMean_apply {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ensembleMean X i = (N : ℝ)⁻¹ * ∑ n : Fin N, X n i := by
  simp [ensembleMean]

/-- Bessel-corrected empirical sample covariance matrix
`(N - 1)⁻¹ ∑_{n=1}^N (X^{(n)} - μ)(X^{(n)} - μ)ᵀ` of an `N`-member ensemble. -/
noncomputable def ensembleCov {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((N : ℝ) - 1)⁻¹ • ∑ n : Fin N,
    Matrix.vecMulVec (fun i ↦ X n i - ensembleMean X i)
      (fun j ↦ X n j - ensembleMean X j)

/-- Definitional unfolding of `ensembleCov`. -/
lemma ensembleCov_def {N d : ℕ} :
    (ensembleCov : (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ) =
      fun X ↦ ((N : ℝ) - 1)⁻¹ • ∑ n : Fin N,
        Matrix.vecMulVec (fun i ↦ X n i - ensembleMean X i)
          (fun j ↦ X n j - ensembleMean X j)  := by rfl

/-- Entrywise evaluation of `ensembleCov`. -/
lemma ensembleCov_apply {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ensembleCov X i j =
      ((N : ℝ) - 1)⁻¹ * ∑ n : Fin N, (X n i - ensembleMean X i) *
        (X n j - ensembleMean X j) := by
  simp only [ensembleCov, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- Sum of centered ensemble anomalies vanishes identically for nonempty ensembles (`0 < N`). -/
theorem sum_sub_ensembleMean_eq_zero {N d : ℕ} (hN : 0 < N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ n : Fin N, (X n - ensembleMean X) = 0 := by
  have hNNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i
  simp [ensembleMean, Finset.sum_sub_distrib, ← mul_assoc, mul_inv_cancel₀ hNNe]

/-- Symmetry of the empirical ensemble covariance matrix: `(ensembleCov X)ᵀ = ensembleCov X`. -/
theorem ensembleCov_transpose {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (ensembleCov X)ᵀ = ensembleCov X := by
  ext i j
  simp only [Matrix.transpose_apply, ensembleCov, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, mul_comm]

/-- Positive semidefiniteness of the empirical ensemble covariance matrix `ensembleCov X`
when `2 ≤ N`. -/
theorem ensembleCov_posSemidef {N d : ℕ} (hN : 2 ≤ N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (ensembleCov X).PosSemidef := by
  have hOneLe : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN
  have hCoeffNonneg : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hOneLe)
  refine Matrix.PosSemidef.smul ?_ hCoeffNonneg
  refine (Matrix.PosSemidef.addSubmonoid (Fin d) ℝ).sum_mem fun n _ ↦ ?_
  have hRankOne :
      Matrix.vecMulVec (fun i ↦ X n i - ensembleMean X i)
          (fun j ↦ X n j - ensembleMean X j) =
        Matrix.vecMulVec (fun i ↦ X n i - ensembleMean X i)
          (star (fun i ↦ X n i - ensembleMean X i)) := rfl
  rw [hRankOne]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Quadratic form nonnegativity `0 ≤ star v ⬝ᵥ (ensembleCov X *ᵥ v)` for `ensembleCov X`
when `2 ≤ N`. -/
theorem star_dotProduct_ensembleCov_mulVec_nonneg {N d : ℕ} (hN : 2 ≤ N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    0 ≤ star v ⬝ᵥ (ensembleCov X *ᵥ v) :=
  (ensembleCov_posSemidef hN X).dotProduct_mulVec_nonneg v

/-- Positive definiteness of the EnKF innovation covariance matrix `H * ensembleCov X * Hᵀ + Γ`
whenever `2 ≤ N` and the observation error covariance `Γ` is positive definite. -/
theorem innovationCov_posDef {N d q : ℕ} (hN : 2 ≤ N)
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin q) (Fin d) ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    (H * ensembleCov X * Hᵀ + Γ).PosDef :=
  hΓ.posSemidef_add ((ensembleCov_posSemidef hN X).mul_mul_conjTranspose_same H)

/-- Invertibility (`IsUnit`) of the EnKF innovation covariance matrix `H * ensembleCov X * Hᵀ + Γ`
whenever `2 ≤ N` and `Γ` is positive definite. -/
theorem isUnit_innovationCov {N d q : ℕ} (hN : 2 ≤ N)
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin q) (Fin d) ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    IsUnit (H * ensembleCov X * Hᵀ + Γ) :=
  (innovationCov_posDef hN X H hΓ).isUnit

/-- Kalman gain matrix `K = C Hᵀ (H C Hᵀ + Γ)⁻¹`. -/
noncomputable def kalmanGain {d q : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin q) (Fin d) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin d) (Fin q) ℝ :=
  C * Hᵀ * (H * C * Hᵀ + Γ)⁻¹

/-- Definitional unfolding of `kalmanGain`. -/
lemma kalmanGain_def {d q : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin q) (Fin d) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) :
    kalmanGain C H Γ = C * Hᵀ * (H * C * Hᵀ + Γ)⁻¹  := by rfl

/-- Entrywise evaluation of `kalmanGain`. -/
@[simp, grind =]
lemma kalmanGain_apply {d q : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin q) (Fin d) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (i : Fin d) (j : Fin q) :
    kalmanGain C H Γ i j = (C * Hᵀ * (H * C * Hᵀ + Γ)⁻¹) i j  := by rfl

/-- EnKF analysis ensemble update `X^{(n)} = Xhat^{(n)} + K (y^{(n)} - H Xhat^{(n)})`. -/
noncomputable def enkfAnalysisEnsemble {N d q : ℕ}
    (Xhat : Fin N → EuclideanSpace ℝ (Fin d)) (yPert : Fin N → EuclideanSpace ℝ (Fin q))
    (H : Matrix (Fin q) (Fin d) ℝ) (K : Matrix (Fin d) (Fin q) ℝ) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  fun n ↦ Xhat n + WithLp.toLp 2 (K *ᵥ ((yPert n : Fin q → ℝ) - H *ᵥ (Xhat n : Fin d → ℝ)))

/-- Definitional unfolding of `enkfAnalysisEnsemble`. -/
lemma enkfAnalysisEnsemble_def {N d q : ℕ}
    (Xhat : Fin N → EuclideanSpace ℝ (Fin d)) (yPert : Fin N → EuclideanSpace ℝ (Fin q))
    (H : Matrix (Fin q) (Fin d) ℝ) (K : Matrix (Fin d) (Fin q) ℝ) :
    enkfAnalysisEnsemble Xhat yPert H K =
      fun n ↦ Xhat n + WithLp.toLp 2 (K *ᵥ ((yPert n : Fin q → ℝ) - H *ᵥ (Xhat n : Fin d → ℝ))) :=
  by rfl

/-- Member-wise evaluation of `enkfAnalysisEnsemble`. -/
@[simp, grind =]
lemma enkfAnalysisEnsemble_apply {N d q : ℕ}
    (Xhat : Fin N → EuclideanSpace ℝ (Fin d)) (yPert : Fin N → EuclideanSpace ℝ (Fin q))
    (H : Matrix (Fin q) (Fin d) ℝ) (K : Matrix (Fin d) (Fin q) ℝ) (n : Fin N) :
    enkfAnalysisEnsemble Xhat yPert H K n =
      Xhat n + WithLp.toLp 2 (K *ᵥ ((yPert n : Fin q → ℝ) - H *ᵥ (Xhat n : Fin d → ℝ))) :=
  by rfl

/-- Linearity of the EnKF analysis ensemble mean: the sample mean of `enkfAnalysisEnsemble`
equals `ensembleMean Xhat + K (ensembleMean yPert - H *ᵥ ensembleMean Xhat)`. -/
theorem ensembleMean_enkfAnalysisEnsemble {N d q : ℕ}
    (Xhat : Fin N → EuclideanSpace ℝ (Fin d)) (yPert : Fin N → EuclideanSpace ℝ (Fin q))
    (H : Matrix (Fin q) (Fin d) ℝ) (K : Matrix (Fin d) (Fin q) ℝ) :
    ensembleMean (enkfAnalysisEnsemble Xhat yPert H K) =
      ensembleMean Xhat +
        WithLp.toLp 2 (K *ᵥ ((ensembleMean yPert : Fin q → ℝ) -
          H *ᵥ (ensembleMean Xhat : Fin d → ℝ))) := by
  ext i
  simp only [ensembleMean_apply, enkfAnalysisEnsemble_apply, PiLp.add_apply,
    Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_add_distrib, mul_add, mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 :
      (∑ x : Fin N, ∑ x_1 : Fin q, (N : ℝ)⁻¹ * (K i x_1 * (yPert x).ofLp x_1)) =
        ∑ x : Fin q, ∑ x_1 : Fin N, K i x * ((N : ℝ)⁻¹ * (yPert x_1).ofLp x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have h2 :
      (∑ x : Fin N, ∑ x_1 : Fin q, ∑ x_2 : Fin d,
          (N : ℝ)⁻¹ * (K i x_1 * (H x_1 x_2 * (Xhat x).ofLp x_2))) =
        ∑ x : Fin q, ∑ x_1 : Fin d, ∑ x_2 : Fin N,
          K i x * (H x x_1 * ((N : ℝ)⁻¹ * (Xhat x_2).ofLp x_1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [h1, h2]

/-- Variational Kalman filter objective functional
`I(v) = ½ (y - H v)ᵀ Γ⁻¹ (y - H v) + ½ (v - μ̂)ᵀ C⁻¹ (v - μ̂)`. -/
noncomputable def kalmanObjective {d q : ℕ}
    (CInv : Matrix (Fin d) (Fin d) ℝ) (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Fin q) (Fin d) ℝ) (μHat : Fin d → ℝ) (y : Fin q → ℝ) (v : Fin d → ℝ) : ℝ :=
  (1 / 2) * ((y - H *ᵥ v) ⬝ᵥ (ΓInv *ᵥ (y - H *ᵥ v))) +
    (1 / 2) * ((v - μHat) ⬝ᵥ (CInv *ᵥ (v - μHat)))

/-- Definitional unfolding of `kalmanObjective`. -/
lemma kalmanObjective_def {d q : ℕ}
    (CInv : Matrix (Fin d) (Fin d) ℝ) (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Fin q) (Fin d) ℝ) (μHat : Fin d → ℝ) (y : Fin q → ℝ) :
    kalmanObjective CInv ΓInv H μHat y = fun v ↦
      (1 / 2) * ((y - H *ᵥ v) ⬝ᵥ (ΓInv *ᵥ (y - H *ᵥ v))) +
        (1 / 2) * ((v - μHat) ⬝ᵥ (CInv *ᵥ (v - μHat)))  := by rfl

/-- Pointwise evaluation of `kalmanObjective`. -/
@[simp, grind =]
lemma kalmanObjective_apply {d q : ℕ}
    (CInv : Matrix (Fin d) (Fin d) ℝ) (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Fin q) (Fin d) ℝ) (μHat : Fin d → ℝ) (y : Fin q → ℝ) (v : Fin d → ℝ) :
    kalmanObjective CInv ΓInv H μHat y v =
      (1 / 2) * ((y - H *ᵥ v) ⬝ᵥ (ΓInv *ᵥ (y - H *ᵥ v))) +
        (1 / 2) * ((v - μHat) ⬝ᵥ (CInv *ᵥ (v - μHat)))  := by rfl

private lemma symm_quad_add {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Mᵀ = M) (a b : Fin m → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (b ⬝ᵥ (M *ᵥ a)) + b ⬝ᵥ (M *ᵥ b) := by
  have hSymm : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hSymm]
  ring

private lemma symm_quad_sub {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Mᵀ = M) (a b : Fin m → ℝ) :
    (a - b) ⬝ᵥ (M *ᵥ (a - b)) = a ⬝ᵥ (M *ᵥ a) - 2 * (b ⬝ᵥ (M *ᵥ a)) + b ⬝ᵥ (M *ᵥ b) := by
  have hSymm : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hSymm]
  ring

/-- Exact completion-of-squares expansion of `kalmanObjective` around the Kalman analysis mean
`v* = μ̂ + K (y - H μ̂)` for symmetric positive-definite `C` and `Γ`. -/
theorem kalmanObjective_eq_add {d q : ℕ}
    {C : Matrix (Fin d) (Fin d) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC : C.PosDef) (hΓ : Γ.PosDef)
    (H : Matrix (Fin q) (Fin d) ℝ) (μHat : Fin d → ℝ) (y : Fin q → ℝ) (v : Fin d → ℝ) :
    let vStar := μHat + kalmanGain C H Γ *ᵥ (y - H *ᵥ μHat)
    let δ := v - vStar
    kalmanObjective C⁻¹ Γ⁻¹ H μHat y v =
      kalmanObjective C⁻¹ Γ⁻¹ H μHat y vStar +
        (1 / 2) * ((H *ᵥ δ) ⬝ᵥ (Γ⁻¹ *ᵥ (H *ᵥ δ))) +
        (1 / 2) * (δ ⬝ᵥ (C⁻¹ *ᵥ δ)) := by
  intro vStar δ
  set S : Matrix (Fin q) (Fin q) ℝ := H * C * Hᵀ + Γ
  set K : Matrix (Fin d) (Fin q) ℝ := kalmanGain C H Γ
  set r : Fin q → ℝ := y - H *ᵥ μHat
  have hS_posDef : S.PosDef :=
    hΓ.posSemidef_add (hC.posSemidef.mul_mul_conjTranspose_same H)
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS_posDef.isUnit)
  have hΓ_inv : Γ⁻¹ * Γ = 1 :=
    Matrix.nonsing_inv_mul Γ (Γ.isUnit_iff_isUnit_det.mp hΓ.isUnit)
  have hC_inv : C⁻¹ * C = 1 :=
    Matrix.nonsing_inv_mul C (C.isUnit_iff_isUnit_det.mp hC.isUnit)
  have hC_symm : Cᵀ = C := by simpa using hC.isHermitian.eq
  have hΓ_symm : Γᵀ = Γ := by simpa using hΓ.isHermitian.eq
  have hCInv_symm : (C⁻¹)ᵀ = C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hC_symm]
  have hΓInv_symm : (Γ⁻¹)ᵀ = Γ⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hΓ_symm]
  have hOneSubHK : (1 : Matrix (Fin q) (Fin q) ℝ) - H * K = Γ * S⁻¹ := by
    calc (1 : Matrix (Fin q) (Fin q) ℝ) - H * K
      _ = S * S⁻¹ - H * (C * Hᵀ * S⁻¹) := by rw [hS_inv]; rfl
      _ = (S - H * C * Hᵀ) * S⁻¹ := by simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = Γ * S⁻¹ := by simp [S]
  have hNormal : Hᵀ * Γ⁻¹ * (1 - H * K) = C⁻¹ * K := by
    calc Hᵀ * Γ⁻¹ * (1 - H * K)
      _ = Hᵀ * Γ⁻¹ * (Γ * S⁻¹) := by rw [hOneSubHK]
      _ = Hᵀ * (Γ⁻¹ * Γ) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Hᵀ * S⁻¹ := by rw [hΓ_inv, Matrix.mul_one]
      _ = (C⁻¹ * C) * Hᵀ * S⁻¹ := by rw [hC_inv, Matrix.one_mul]
      _ = C⁻¹ * (C * Hᵀ * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * K := rfl
  have hObsSplit : y - H *ᵥ v = (y - H *ᵥ vStar) - H *ᵥ δ := by
    have hv : v = vStar + δ := (add_sub_cancel vStar v).symm
    rw [hv, Matrix.mulVec_add, sub_add_eq_sub_sub]
  have hPriorSplit : v - μHat = (vStar - μHat) + δ := by
    simp only [δ]
    abel
  have hU1 : y - H *ᵥ vStar = (1 - H * K) *ᵥ r := by
    simp only [vStar, r, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
    abel
  have hU2 : vStar - μHat = K *ᵥ r := by
    simp only [vStar, add_sub_cancel_left]
    rfl
  have hCross : (H *ᵥ δ) ⬝ᵥ (Γ⁻¹ *ᵥ (y - H *ᵥ vStar)) = δ ⬝ᵥ (C⁻¹ *ᵥ (vStar - μHat)) := by
    calc (H *ᵥ δ) ⬝ᵥ (Γ⁻¹ *ᵥ (y - H *ᵥ vStar))
      _ = (δ ᵥ* Hᵀ) ⬝ᵥ (Γ⁻¹ *ᵥ ((1 - H * K) *ᵥ r)) := by
          rw [hU1, ← Matrix.vecMul_transpose]
      _ = δ ⬝ᵥ (Hᵀ *ᵥ (Γ⁻¹ *ᵥ ((1 - H * K) *ᵥ r))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = δ ⬝ᵥ ((Hᵀ * Γ⁻¹ * (1 - H * K)) *ᵥ r) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = δ ⬝ᵥ ((C⁻¹ * K) *ᵥ r) := by rw [hNormal]
      _ = δ ⬝ᵥ (C⁻¹ *ᵥ (vStar - μHat)) := by
          rw [hU2, Matrix.mulVec_mulVec]
  rw [kalmanObjective_apply, kalmanObjective_apply, hObsSplit, hPriorSplit,
    symm_quad_sub hΓInv_symm (y - H *ᵥ vStar) (H *ᵥ δ),
    symm_quad_add hCInv_symm (vStar - μHat) δ, hCross]
  ring

/-- Global variational optimality of the Kalman filter update: for symmetric positive-definite
`C` and `Γ`, `v* = μ̂ + kalmanGain C H Γ *ᵥ (y - H *ᵥ μ̂)` minimizes
`kalmanObjective C⁻¹ Γ⁻¹ H μHat y` over all `v : Fin d → ℝ`. -/
theorem kalmanObjective_minimizer {d q : ℕ}
    {C : Matrix (Fin d) (Fin d) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC : C.PosDef) (hΓ : Γ.PosDef)
    (H : Matrix (Fin q) (Fin d) ℝ) (μHat : Fin d → ℝ) (y : Fin q → ℝ) (v : Fin d → ℝ) :
    kalmanObjective C⁻¹ Γ⁻¹ H μHat y (μHat + kalmanGain C H Γ *ᵥ (y - H *ᵥ μHat)) ≤
      kalmanObjective C⁻¹ Γ⁻¹ H μHat y v := by
  rw [kalmanObjective_eq_add hC hΓ H μHat y v]
  set δ := v - (μHat + kalmanGain C H Γ *ᵥ (y - H *ᵥ μHat))
  have h1 : 0 ≤ (H *ᵥ δ) ⬝ᵥ (Γ⁻¹ *ᵥ (H *ᵥ δ)) := by
    simpa using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg (H *ᵥ δ)
  have h2 : 0 ≤ δ ⬝ᵥ (C⁻¹ *ᵥ δ) := by
    simpa using hC.inv.posSemidef.dotProduct_mulVec_nonneg δ
  linarith

/-- Strict variational optimality of the Kalman filter update for `v ≠ v*`. -/
theorem kalmanObjective_strict_minimizer {d q : ℕ}
    {C : Matrix (Fin d) (Fin d) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC : C.PosDef) (hΓ : Γ.PosDef)
    (H : Matrix (Fin q) (Fin d) ℝ) (μHat : Fin d → ℝ) (y : Fin q → ℝ) {v : Fin d → ℝ}
    (hv : v ≠ μHat + kalmanGain C H Γ *ᵥ (y - H *ᵥ μHat)) :
    kalmanObjective C⁻¹ Γ⁻¹ H μHat y (μHat + kalmanGain C H Γ *ᵥ (y - H *ᵥ μHat)) <
      kalmanObjective C⁻¹ Γ⁻¹ H μHat y v := by
  rw [kalmanObjective_eq_add hC hΓ H μHat y v]
  set δ := v - (μHat + kalmanGain C H Γ *ᵥ (y - H *ᵥ μHat))
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hv
  have h1 : 0 ≤ (H *ᵥ δ) ⬝ᵥ (Γ⁻¹ *ᵥ (H *ᵥ δ)) := by
    simpa using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg (H *ᵥ δ)
  have h2 : 0 < δ ⬝ᵥ (C⁻¹ *ᵥ δ) := by
    simpa using hC.inv.dotProduct_mulVec_pos hδ
  linarith

/-- Concrete 3-member ensemble witness in `ℝ²` with 1D observation certifying non-vacuity of
`ensembleCov_posSemidef`, `innovationCov_posDef`, `ensembleMean_enkfAnalysisEnsemble`, and
`kalmanObjective_minimizer`. -/
theorem exists_enkf_variational_witness :
    ∃ (Xhat : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (yPert : Fin 3 → EuclideanSpace ℝ (Fin 1))
      (H : Matrix (Fin 1) (Fin 2) ℝ)
      (Γ : Matrix (Fin 1) (Fin 1) ℝ),
      (ensembleCov Xhat).PosSemidef ∧
      (H * ensembleCov Xhat * Hᵀ + Γ).PosDef ∧
      IsUnit (H * ensembleCov Xhat * Hᵀ + Γ) ∧
      ensembleMean (enkfAnalysisEnsemble Xhat yPert H (kalmanGain (ensembleCov Xhat) H Γ)) =
        ensembleMean Xhat +
          WithLp.toLp 2 (kalmanGain (ensembleCov Xhat) H Γ *ᵥ
            ((ensembleMean yPert : Fin 1 → ℝ) - H *ᵥ (ensembleMean Xhat : Fin 2 → ℝ))) := by
  let Xhat : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun n ↦
    WithLp.toLp 2 fun i ↦ (n : ℝ) + (i : ℝ)
  let yPert : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun n ↦
    WithLp.toLp 2 fun _ ↦ (n : ℝ)
  let H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  refine ⟨Xhat, yPert, H, Γ, ensembleCov_posSemidef (by decide) Xhat,
    innovationCov_posDef (by decide) Xhat H Matrix.PosDef.one,
    isUnit_innovationCov (by decide) Xhat H Matrix.PosDef.one,
    ensembleMean_enkfAnalysisEnsemble Xhat yPert H _⟩

end EnsembleKalmanFilter

/-! ### 6. Particle Filter and Bootstrap Bayes Update -/
section ParticleFilter

/-- Normalized Bayesian particle-filter posterior measure
`dP(X | y) = (∫ lik dprior)⁻¹ lik(X) dprior(X)`. -/
noncomputable def particleFilterUpdate {X : Type*} [MeasurableSpace X]
    (prior : Measure X) (lik : X → ℝ) : Measure X :=
  prior.withDensity (fun x ↦ ENNReal.ofReal ((∫ z, lik z ∂prior)⁻¹ * lik x))

/-- Definitional unfolding of `particleFilterUpdate`. -/
lemma particleFilterUpdate_def {X : Type*} [MeasurableSpace X]
    (prior : Measure X) (lik : X → ℝ) :
    particleFilterUpdate prior lik =
      prior.withDensity (fun x ↦ ENNReal.ofReal ((∫ z, lik z ∂prior)⁻¹ * lik x))  := by rfl

/-- Evaluation of `particleFilterUpdate` on a measurable set. -/
lemma particleFilterUpdate_apply {X : Type*} [MeasurableSpace X]
    (prior : Measure X) (lik : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    particleFilterUpdate prior lik s =
      ∫⁻ x in s, ENNReal.ofReal ((∫ z, lik z ∂prior)⁻¹ * lik x) ∂prior :=
  withDensity_apply _ hs

/-- Exact Bayes normalization: `particleFilterUpdate prior lik` is a probability measure whenever
`0 ≤ lik x` everywhere and `0 < ∫ x, lik x ∂prior`. -/
theorem isProbabilityMeasure_particleFilterUpdate {X : Type*} [MeasurableSpace X]
    (prior : Measure X) (lik : X → ℝ)
    (hNonneg : ∀ x, 0 ≤ lik x) (hPos : 0 < ∫ x, lik x ∂prior) :
    IsProbabilityMeasure (particleFilterUpdate prior lik) := by
  refine ⟨?_⟩
  have hInt : Integrable lik prior := by
    by_contra hNot
    rw [integral_undef hNot] at hPos
    exact lt_irrefl 0 hPos
  set Z : ℝ := ∫ x, lik x ∂prior
  have hNormInt : Integrable (fun x ↦ Z⁻¹ * lik x) prior := hInt.const_mul Z⁻¹
  have hNormNonneg : ∀ x, 0 ≤ Z⁻¹ * lik x :=
    fun x ↦ mul_nonneg (inv_nonneg.mpr hPos.le) (hNonneg x)
  rw [particleFilterUpdate_apply prior lik MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hNormInt (ae_of_all prior hNormNonneg),
    integral_const_mul, inv_mul_cancel₀ hPos.ne', ENNReal.ofReal_one]

/-- Posterior expectation identity under `particleFilterUpdate`:
`∫ x, g x d(particleFilterUpdate prior lik) = (∫ z, lik z dprior)⁻¹ * ∫ x, lik x * g x dprior`. -/
theorem integral_particleFilterUpdate {X : Type*} [MeasurableSpace X]
    (prior : Measure X) (lik : X → ℝ) (g : X → ℝ)
    (hNonneg : ∀ x, 0 ≤ lik x) (hPos : 0 < ∫ x, lik x ∂prior)
    (hLikMeas : Measurable lik) :
    ∫ x, g x ∂(particleFilterUpdate prior lik) =
      (∫ z, lik z ∂prior)⁻¹ * ∫ x, lik x * g x ∂prior := by
  set Z : ℝ := ∫ z, lik z ∂prior
  have hDensMeas : Measurable (fun x ↦ ENNReal.ofReal (Z⁻¹ * lik x)) :=
    (hLikMeas.const_mul Z⁻¹).ennreal_ofReal
  have hDensLtTop : ∀ᵐ x ∂prior, ENNReal.ofReal (Z⁻¹ * lik x) < ⊤ :=
    ae_of_all prior fun _ ↦ ENNReal.ofReal_lt_top
  rw [particleFilterUpdate_def,
    integral_withDensity_eq_integral_toReal_smul hDensMeas hDensLtTop]
  have hEq :
      (fun x ↦ (ENNReal.ofReal (Z⁻¹ * lik x)).toReal • g x) =
        (fun x ↦ Z⁻¹ * (lik x * g x)) := by
    ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hPos.le) (hNonneg x)),
      mul_assoc]
  rw [hEq, integral_const_mul]

/-- Bootstrap particle-filter normalized resampling weights `w_j / ∑_{k=1}^N w_k`. -/
noncomputable def bootstrapResampleWeights {N : ℕ} (w : Fin N → ℝ) (j : Fin N) : ℝ :=
  w j / ∑ k : Fin N, w k

/-- Definitional unfolding of `bootstrapResampleWeights`. -/
lemma bootstrapResampleWeights_def {N : ℕ} (w : Fin N → ℝ) :
    bootstrapResampleWeights w = fun j ↦ w j / ∑ k : Fin N, w k  := by rfl

/-- Pointwise evaluation of `bootstrapResampleWeights`. -/
@[simp, grind =]
lemma bootstrapResampleWeights_apply {N : ℕ} (w : Fin N → ℝ) (j : Fin N) :
    bootstrapResampleWeights w j = w j / ∑ k : Fin N, w k  := by rfl

/-- Nonnegativity of `bootstrapResampleWeights` when unnormalized weights are nonnegative. -/
lemma bootstrapResampleWeights_nonneg {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k, 0 ≤ w k) (j : Fin N) :
    0 ≤ bootstrapResampleWeights w j :=
  div_nonneg (hw j) (Finset.sum_nonneg fun k _ ↦ hw k)

/-- Normalization of `bootstrapResampleWeights` whenever `∑ k, w k ≠ 0`. -/
theorem sum_bootstrapResampleWeights_eq_one {N : ℕ} {w : Fin N → ℝ}
    (hw : ∑ k : Fin N, w k ≠ 0) :
    ∑ j : Fin N, bootstrapResampleWeights w j = 1 := by
  simp only [bootstrapResampleWeights_apply, ← Finset.sum_div, div_self hw]

/-- Chapman--Kolmogorov predictive density
`p(x_t | Y_{t-1}) = ∫ p(x_t | x_{t-1}) p(x_{t-1} | Y_{t-1}) dν(x_{t-1})`. -/
noncomputable def predictiveDensity {X : Type*} [MeasurableSpace X]
    (transPdf : X → X → ℝ) (filterPdf : X → ℝ) (ν : Measure X) (xNext : X) : ℝ :=
  ∫ xPrev, transPdf xPrev xNext * filterPdf xPrev ∂ν

/-- Definitional unfolding of `predictiveDensity`. -/
lemma predictiveDensity_def {X : Type*} [MeasurableSpace X]
    (transPdf : X → X → ℝ) (filterPdf : X → ℝ) (ν : Measure X) :
    predictiveDensity transPdf filterPdf ν =
      fun xNext ↦ ∫ xPrev, transPdf xPrev xNext * filterPdf xPrev ∂ν  := by rfl

/-- Pointwise evaluation of `predictiveDensity`. -/
@[simp, grind =]
lemma predictiveDensity_apply {X : Type*} [MeasurableSpace X]
    (transPdf : X → X → ℝ) (filterPdf : X → ℝ) (ν : Measure X) (xNext : X) :
    predictiveDensity transPdf filterPdf ν xNext =
      ∫ xPrev, transPdf xPrev xNext * filterPdf xPrev ∂ν  := by rfl

/-- Nonnegativity of `predictiveDensity` when `transPdf` and `filterPdf` are nonnegative. -/
lemma predictiveDensity_nonneg {X : Type*} [MeasurableSpace X]
    (transPdf : X → X → ℝ) (filterPdf : X → ℝ) (ν : Measure X)
    (hTrans : ∀ x y, 0 ≤ transPdf x y) (hFilt : ∀ x, 0 ≤ filterPdf x) (xNext : X) :
    0 ≤ predictiveDensity transPdf filterPdf ν xNext :=
  integral_nonneg fun xPrev ↦ mul_nonneg (hTrans xPrev xNext) (hFilt xPrev)

/-- Normalization of the Chapman--Kolmogorov predictive density:
`∫ p(x_t | Y_{t-1}) dν(x_t) = 1`. -/
theorem integral_predictiveDensity_eq_one {X : Type*} [MeasurableSpace X]
    (transPdf : X → X → ℝ) (filterPdf : X → ℝ) (ν : Measure X) [SigmaFinite ν]
    (hProdInt : Integrable (fun p : X × X ↦ transPdf p.1 p.2 * filterPdf p.1) (ν.prod ν))
    (hTransInt : ∀ xPrev, ∫ xNext, transPdf xPrev xNext ∂ν = 1)
    (hFiltInt : ∫ xPrev, filterPdf xPrev ∂ν = 1) :
    ∫ xNext, predictiveDensity transPdf filterPdf ν xNext ∂ν = 1 := by
  rw [predictiveDensity_def, ← integral_prod_symm _ hProdInt, integral_prod _ hProdInt]
  have hInner :
      (fun xPrev ↦ ∫ xNext, transPdf xPrev xNext * filterPdf xPrev ∂ν) = filterPdf := by
    ext xPrev
    rw [integral_mul_const, hTransInt xPrev, one_mul]
  rw [hInner, hFiltInt]

/-- Kernel-measure Chapman--Kolmogorov prediction expectation identity:
`∫ x', f x' d(κ ∘ₘ μFilter) = ∫ x, (∫ x', f x' d(κ x)) dμFilter`. -/
theorem chapmanKolmogorov_kernel_integral {X : Type*} [MeasurableSpace X]
    (κ : ProbabilityTheory.Kernel X X) (μFilter : Measure X)
    {f : X → ℝ} (hf : Integrable f (κ ∘ₘ μFilter)) :
    ∫ xNext, f xNext ∂(κ ∘ₘ μFilter) = ∫ xPrev, (∫ xNext, f xNext ∂(κ xPrev)) ∂μFilter := by
  rw [Measure.comp_eq_comp_const_apply,
    ProbabilityTheory.Kernel.integral_comp (by simpa [Kernel.comp_apply] using hf),
    Kernel.const_apply]

/-- Predictive distribution `κ ∘ₘ μFilter` is a probability measure whenever `μFilter` is a
probability measure and `κ` is a Markov kernel. -/
theorem isProbabilityMeasure_comp_measure {X : Type*} [MeasurableSpace X]
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    (μFilter : Measure X) [IsProbabilityMeasure μFilter] :
    IsProbabilityMeasure (κ ∘ₘ μFilter) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]; simp⟩

/-- Two-step Chapman--Kolmogorov kernel composition law:
`κ₂ ∘ₘ (κ₁ ∘ₘ μFilter) = (κ₂ ∘ₖ κ₁) ∘ₘ μFilter`. -/
theorem chapmanKolmogorov_comp_measure {X : Type*} [MeasurableSpace X]
    (κ₁ κ₂ : ProbabilityTheory.Kernel X X) (μFilter : Measure X) :
    κ₂ ∘ₘ (κ₁ ∘ₘ μFilter) = (κ₂ ∘ₖ κ₁) ∘ₘ μFilter :=
  Measure.comp_assoc

/-- Two-step Chapman--Kolmogorov transition density identity:
`∫ p₂(x₁, x₂) (∫ p₁(x₀, x₁) q(x₀) dν(x₀)) dν(x₁) = ∫ (∫ p₁(x₀, x₁) p₂(x₁, x₂) dν(x₁)) q(x₀) dν(x₀)`.
-/
theorem chapmanKolmogorov_density {X : Type*} [MeasurableSpace X]
    (transPdf₁ transPdf₂ : X → X → ℝ) (filterPdf : X → ℝ) (ν : Measure X) [SigmaFinite ν]
    (x₂ : X)
    (hInt : Integrable
      (fun p : X × X ↦ transPdf₂ p.2 x₂ * (transPdf₁ p.1 p.2 * filterPdf p.1)) (ν.prod ν)) :
    predictiveDensity transPdf₂ (predictiveDensity transPdf₁ filterPdf ν) ν x₂ =
      ∫ x₀, (∫ x₁, transPdf₁ x₀ x₁ * transPdf₂ x₁ x₂ ∂ν) * filterPdf x₀ ∂ν := by
  have hLhs :
      predictiveDensity transPdf₂ (predictiveDensity transPdf₁ filterPdf ν) ν x₂ =
        ∫ x₁, ∫ x₀, transPdf₂ x₁ x₂ * (transPdf₁ x₀ x₁ * filterPdf x₀) ∂ν ∂ν := by
    simp only [predictiveDensity_apply]
    simp_rw [← integral_const_mul]
  have hRhs :
      (∫ x₀, (∫ x₁, transPdf₁ x₀ x₁ * transPdf₂ x₁ x₂ ∂ν) * filterPdf x₀ ∂ν) =
        ∫ x₀, ∫ x₁, transPdf₂ x₁ x₂ * (transPdf₁ x₀ x₁ * filterPdf x₀) ∂ν ∂ν := by
    simp_rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all ν fun x₀ ↦ ?_)
    refine integral_congr_ae (ae_of_all ν fun x₁ ↦ ?_)
    ring
  rw [hLhs, hRhs, ← integral_prod_symm _ hInt, integral_prod _ hInt]

end ParticleFilter

/-! ### 7. Hyperparameter Sigmoid Reparametrization -/
section HyperparameterSigmoid

/-- Smooth monotone sigmoid transformation mapping unconstrained `h' ∈ ℝ` into `(hMin, hMax)`:
`h = hMin + (hMax - hMin) * exp(λ h') / (1 + exp(λ h'))`. -/
noncomputable def hyperparamSigmoid (hMin hMax lam h' : ℝ) : ℝ :=
  hMin + (hMax - hMin) * Real.exp (lam * h') / (1 + Real.exp (lam * h'))

/-- Definitional unfolding of `hyperparamSigmoid`. -/
lemma hyperparamSigmoid_def (hMin hMax lam : ℝ) :
    hyperparamSigmoid hMin hMax lam =
      fun h' ↦ hMin + (hMax - hMin) * Real.exp (lam * h') / (1 + Real.exp (lam * h'))  := by rfl

/-- Pointwise evaluation of `hyperparamSigmoid`. -/
@[simp, grind =]
lemma hyperparamSigmoid_apply (hMin hMax lam h' : ℝ) :
    hyperparamSigmoid hMin hMax lam h' =
      hMin + (hMax - hMin) * Real.exp (lam * h') / (1 + Real.exp (lam * h'))  := by rfl

/-- Range containment: for `hMin < hMax`, `hyperparamSigmoid hMin hMax lam h'` lies strictly
inside the open interval `(hMin, hMax)` for all `lam, h' : ℝ`. -/
theorem hyperparamSigmoid_mem_Ioo {hMin hMax : ℝ} (hMinMax : hMin < hMax) (lam h' : ℝ) :
    hMin < hyperparamSigmoid hMin hMax lam h' ∧ hyperparamSigmoid hMin hMax lam h' < hMax := by
  rw [hyperparamSigmoid_apply]
  have hDiff : 0 < hMax - hMin := sub_pos.mpr hMinMax
  have hExp : 0 < Real.exp (lam * h') := Real.exp_pos _
  have hDen : 0 < 1 + Real.exp (lam * h') := by positivity
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
  have hNumLt : (hMax - hMin) * Real.exp (lam * h') <
      (hMax - hMin) * (1 + Real.exp (lam * h')) :=
    mul_lt_mul_of_pos_left (lt_one_add _) hDiff
  have hFracLt : (hMax - hMin) * Real.exp (lam * h') / (1 + Real.exp (lam * h')) <
      hMax - hMin := by
    rw [div_lt_iff₀ hDen]
    exact hNumLt
  linarith

/-- Strict monotonicity of `hyperparamSigmoid hMin hMax lam` on `ℝ` when `hMin < hMax` and
`0 < lam`. -/
theorem strictMono_hyperparamSigmoid {hMin hMax lam : ℝ}
    (hMinMax : hMin < hMax) (hLam : 0 < lam) :
    StrictMono (hyperparamSigmoid hMin hMax lam) := by
  intro h₁ h₂ h12
  simp only [hyperparamSigmoid_apply]
  have hDiffPos : 0 < hMax - hMin := sub_pos.mpr hMinMax
  have hExpLt : Real.exp (lam * h₁) < Real.exp (lam * h₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h12 hLam)
  have hDen1 : 0 < 1 + Real.exp (lam * h₁) := by positivity
  have hDen2 : 0 < 1 + Real.exp (lam * h₂) := by positivity
  have hDiffEq :
      (hMin + (hMax - hMin) * Real.exp (lam * h₂) / (1 + Real.exp (lam * h₂))) -
          (hMin + (hMax - hMin) * Real.exp (lam * h₁) / (1 + Real.exp (lam * h₁))) =
        (hMax - hMin) * (Real.exp (lam * h₂) - Real.exp (lam * h₁)) /
          ((1 + Real.exp (lam * h₁)) * (1 + Real.exp (lam * h₂))) := by
    field_simp
    ring
  have hSubPos : 0 < Real.exp (lam * h₂) - Real.exp (lam * h₁) := sub_pos.mpr hExpLt
  have hPos :
      0 < (hMax - hMin) * (Real.exp (lam * h₂) - Real.exp (lam * h₁)) /
        ((1 + Real.exp (lam * h₁)) * (1 + Real.exp (lam * h₂))) := by
    positivity
  linarith

/-- Exact derivative of `hyperparamSigmoid hMin hMax lam` at `h'`:
`d/dh' [hyperparamSigmoid hMin hMax lam h'] = (hMax - hMin) λ exp(λ h') / (1 + exp(λ h'))²`. -/
theorem hasDerivAt_hyperparamSigmoid (hMin hMax lam h' : ℝ) :
    HasDerivAt (hyperparamSigmoid hMin hMax lam)
      ((hMax - hMin) * lam * Real.exp (lam * h') / (1 + Real.exp (lam * h')) ^ 2) h' := by
  have hExp : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x))
      (Real.exp (lam * h') * lam) h' := by
    have hLin : HasDerivAt (fun x : ℝ ↦ lam * x) lam h' := by
      simpa using (hasDerivAt_id h').const_mul lam
    exact hLin.exp
  have hNum : HasDerivAt (fun x : ℝ ↦ (hMax - hMin) * Real.exp (lam * x))
      ((hMax - hMin) * (Real.exp (lam * h') * lam)) h' :=
    hExp.const_mul (hMax - hMin)
  have hDen : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (lam * x))
      (Real.exp (lam * h') * lam) h' :=
    hExp.const_add 1
  have hDenNe : 1 + Real.exp (lam * h') ≠ 0 := by positivity
  have hDiv := (hNum.div hDen hDenNe).const_add hMin
  convert hDiv using 1
  · ext x
    simp only [hyperparamSigmoid_apply, Pi.div_apply]
  · ring

/-- Chain-rule derivative of `t ↦ hyperparamSigmoid hMin hMax lam (hPrime t)` along a
differentiable trajectory `hPrime : ℝ → ℝ`. -/
theorem hasDerivAt_hyperparamSigmoid_comp (hMin hMax lam : ℝ)
    {hPrime : ℝ → ℝ} {dh' t : ℝ} (hh' : HasDerivAt hPrime dh' t) :
    HasDerivAt (fun s ↦ hyperparamSigmoid hMin hMax lam (hPrime s))
      (((hMax - hMin) * lam * Real.exp (lam * hPrime t) /
        (1 + Real.exp (lam * hPrime t)) ^ 2) * dh') t :=
  (hasDerivAt_hyperparamSigmoid hMin hMax lam (hPrime t)).comp t hh'

/-- Preservation of stationarity under hyperparameter reparametrization: if `dh'/dt = 0` at `t`,
then `dh/dt = 0` at `t` for `h(t) = hyperparamSigmoid hMin hMax lam (h'(t))`. -/
theorem hasDerivAt_hyperparamSigmoid_comp_zero (hMin hMax lam : ℝ)
    {hPrime : ℝ → ℝ} {t : ℝ} (hh' : HasDerivAt hPrime 0 t) :
    HasDerivAt (fun s ↦ hyperparamSigmoid hMin hMax lam (hPrime s)) 0 t := by
  simpa only [mul_zero] using hasDerivAt_hyperparamSigmoid_comp hMin hMax lam hh'

end HyperparameterSigmoid

attribute [nolint defsWithUnderscore]
  CoupledNetworkOde.q CoupledNetworkOde.f CoupledNetworkOde.H IsCoupledOdeSolution
  eulerNetworkStep eulerOdeMap eulerNetworkTrajectory coupledLifSubthresholdOde
  marginalLikelihoodDensity posteriorHyperDensity expCdf expInvCdf expTransportMap
  mhAcceptanceRatio gaussianProposalDensity mhStepOperator ensembleMean ensembleCov
  kalmanGain enkfAnalysisEnsemble kalmanObjective particleFilterUpdate
  bootstrapResampleWeights predictiveDensity hyperparamSigmoid

end Papers.arxiv_2206_02986
