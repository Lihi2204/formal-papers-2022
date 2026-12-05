module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Saha, Chanwook Park,
   Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, "Deep Learning
   Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by Universal
   Approximation for STEM Education to Frontier Research", arXiv:2211.16610 (v1),
   https://arxiv.org/abs/2211.16610. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Deep Learning Discrete Calculus for Integral Calculus: Euler Stepping and Gauss Quadrature

This module formalizes Section 2.2 ("Integral Calculus") of Deep Learning Discrete Calculus (DLDC),
connecting generalized-$\alpha$ Euler time integration and Gaussian quadrature rules to structured
feedforward neural network realizations: generalized-$\alpha$ Euler updates and their bridge to
`thetaWeight`, the explicit-Euler and generalized-$\alpha$ DLDC neural networks and unique readout
weight recovery (with empirical MSE zero-loss characterizations and non-vacuity witnesses), the
closed-form rollout error analysis of $dy/dt = 15 t^2 + 8 t$ ($y(0) = 0$), reference-interval
change of variables and $(M + 1)$-point symmetric Gauss–Legendre quadrature of exactness degree
$2M + 1$, the 2-point Gauss quadrature DLDC neural network realization and unique parameter
recovery from cubic DLDC `Statistics.sampleMSE` training, and explicit 2-, 3-, and 4-point
Gauss–Legendre rules linked to the general symmetric rule and exact up to degrees $3$, $5$, $7$.

## Main declarations

- Generalized-$\alpha$ Euler and DLDC networks: `Papers.arxiv_2211_16610.genAlphaEulerStep`,
  `Papers.arxiv_2211_16610.genAlphaEulerStep_eq_thetaWeight`,
  `Papers.arxiv_2211_16610.dldcEulerNet`,
  `Papers.arxiv_2211_16610.realize_dldcEulerNet_eq_genAlphaEulerStep`,
  `Papers.arxiv_2211_16610.dldcGenAlphaEulerNet`,
  `Papers.arxiv_2211_16610.eq_one_and_dt_of_euler_training`,
  `Papers.arxiv_2211_16610.dldcEulerMSE`,
  `Papers.arxiv_2211_16610.dldcEulerMSE_eq_zero_iff`,
  `Papers.arxiv_2211_16610.exists_euler_training_recovery_witness`,
  `Papers.arxiv_2211_16610.dldcGenAlphaEulerMSE`,
  `Papers.arxiv_2211_16610.dldcGenAlphaEulerMSE_eq_zero_iff`,
  `Papers.arxiv_2211_16610.exists_genAlpha_euler_recovery_witness`.
- Polynomial ODE benchmark: `Papers.arxiv_2211_16610.eulerBenchRHS`,
  `Papers.arxiv_2211_16610.eulerBenchExactSol`,
  `Papers.arxiv_2211_16610.hasDerivAt_eulerBenchExactSol`,
  `Papers.arxiv_2211_16610.eulerBenchRollout`,
  `Papers.arxiv_2211_16610.eulerBenchRollout_succ_eq_dldcEulerNet`,
  `Papers.arxiv_2211_16610.eulerBenchRollout_diag_eq`,
  `Papers.arxiv_2211_16610.eulerBenchRollout_lt_exactSol`,
  `Papers.arxiv_2211_16610.abs_eulerBenchRollout_sub_exactSol_le`,
  `Papers.arxiv_2211_16610.tendsto_eulerBenchRollout_exactSol`.
- Reference-interval map and $(M + 1)$-point Gauss–Legendre quadrature:
  `Papers.arxiv_2211_16610.affineFromRefInterval`,
  `Papers.arxiv_2211_16610.hasDerivAt_affineFromRefInterval`,
  `Papers.arxiv_2211_16610.integral_affineFromRefInterval`,
  `Papers.arxiv_2211_16610.gaussLegendreSymNodes`,
  `Papers.arxiv_2211_16610.gaussLegendreSymWeights`,
  `Papers.arxiv_2211_16610.gaussLegendreSymEval`,
  `Papers.arxiv_2211_16610.integral_poly_eq_gaussLegendreSymEval`,
  `Papers.arxiv_2211_16610.integral_poly_interval_eq_gaussLegendreSymEval`.
- DLDC cubic training, 2-point Gauss ANN, and explicit 2-, 3-, and 4-point rules:
  `Papers.arxiv_2211_16610.gaussCubicPoly`,
  `Papers.arxiv_2211_16610.integral_gaussCubicPoly`,
  `Papers.arxiv_2211_16610.dldcGauss2Pred`,
  `Papers.arxiv_2211_16610.dldcGauss2ANN`,
  `Papers.arxiv_2211_16610.realize_dldcGauss2ANN_eq_dldcGauss2Pred`,
  `Papers.arxiv_2211_16610.dldcGauss2MSE`,
  `Papers.arxiv_2211_16610.dldcGauss2MSE_eq_sampleMSE`,
  `Papers.arxiv_2211_16610.dldcGauss2MSE_eq_zero_iff`,
  `Papers.arxiv_2211_16610.gaussLegendre2Nodes`,
  `Papers.arxiv_2211_16610.gaussLegendre2Weights`,
  `Papers.arxiv_2211_16610.gaussLegendre2Eval`,
  `Papers.arxiv_2211_16610.integral_poly_eq_gaussLegendre2Eval`,
  `Papers.arxiv_2211_16610.gaussLegendre3Nodes`,
  `Papers.arxiv_2211_16610.gaussLegendre3Weights`,
  `Papers.arxiv_2211_16610.gaussLegendre3Eval`,
  `Papers.arxiv_2211_16610.gaussLegendreSymNodes_two_eq`,
  `Papers.arxiv_2211_16610.gaussLegendreSymWeights_two_eq`,
  `Papers.arxiv_2211_16610.integral_poly_eq_gaussLegendre3Eval`,
  `Papers.arxiv_2211_16610.gaussLegendre4Nodes`,
  `Papers.arxiv_2211_16610.gaussLegendre4Weights`,
  `Papers.arxiv_2211_16610.gaussLegendre4Eval`,
  `Papers.arxiv_2211_16610.gaussLegendreSymNodes_three_eq`,
  `Papers.arxiv_2211_16610.gaussLegendreSymWeights_three_eq`,
  `Papers.arxiv_2211_16610.integral_poly_eq_gaussLegendre4Eval`.

## Source correspondence

From `DLDC_paper_new.tex` (`arXiv:2211.16610v1`, Section 2.2
"Integral Calculus", lines 230–305):

- , ,  (lines 231–253): `genAlphaEulerStep`,
  `genAlphaEulerStep_zero`, `genAlphaEulerStep_one`, `genAlphaEulerStep_one_half`,
  `genAlphaEulerStep_eq_thetaWeight`, `dldcEulerNet`, `realize_dldcEulerNet_eq_genAlphaEulerStep`,
  `dldcGenAlphaEulerNet`, `eq_one_and_dt_of_euler_training`, `dldcEulerMSE`,
  `dldcEulerMSE_eq_zero_iff`, `exists_euler_training_recovery_witness`, `dldcGenAlphaEulerMSE`,
  `dldcGenAlphaEulerMSE_eq_zero_iff`, `exists_genAlpha_euler_recovery_witness`.
- Polynomial benchmark $dy/dt = 15 t^2 + 8 t$, $y(0) = 0$ and (b) (line 255):
  `eulerBenchRHS`, `eulerBenchExactSol`, `hasDerivAt_eulerBenchExactSol`, `eulerBenchRollout`,
  `eulerBenchRollout_succ_eq_dldcEulerNet`, `eulerBenchRollout_diag_eq`,
  `eulerBenchRollout_lt_exactSol`, `abs_eulerBenchRollout_sub_exactSol_le`,
  `tendsto_eulerBenchRollout_exactSol`.
- ,  (lines 268–280): `affineFromRefInterval`,
  `hasDerivAt_affineFromRefInterval`, `integral_affineFromRefInterval`, `gaussLegendreSymNodes`,
  `gaussLegendreSymWeights`, `gaussLegendreSymEval`, `integral_poly_eq_gaussLegendreSymEval`,
  `integral_poly_interval_eq_gaussLegendreSymEval`.
- , , ,  (lines 280–302):
  `gaussCubicPoly`, `integral_gaussCubicPoly`, `dldcGauss2Pred`, `dldcGauss2ANN`,
  `realize_dldcGauss2ANN_eq_dldcGauss2Pred`, `dldcGauss2MSE`, `dldcGauss2MSE_eq_sampleMSE`,
  `dldcGauss2MSE_eq_zero_iff`, `integral_pow_four_ne_gaussLegendre2Eval`, `gaussLegendre2Nodes`,
  `gaussLegendre2Weights`, `gaussLegendre2Eval`, `integral_poly_eq_gaussLegendre2Eval`,
  `gaussLegendre3Nodes`, `gaussLegendre3Weights`, `gaussLegendre3Eval`,
  `gaussLegendreSymNodes_two_eq`, `gaussLegendreSymWeights_two_eq`,
  `integral_poly_eq_gaussLegendre3Eval`, `gaussLegendre4Nodes`, `gaussLegendre4Weights`,
  `gaussLegendre4Eval`, `gaussLegendreSymNodes_three_eq`, `gaussLegendreSymWeights_three_eq`,
  `integral_poly_eq_gaussLegendre4Eval`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16610

open NumericalAnalysis PaperLib
open scoped Polynomial

/-! ### Generalized-Alpha Euler Time Integration and DLDC Network Realization -/

section GenAlphaEuler
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Generalized-$\alpha$ Euler time-stepping update
`yCurr + dt • ((1 - α) • fCurr + α • fNext)` advancing a state `yCurr` over step size `dt`
from slope evaluations `fCurr` and `fNext` with implicitness parameter `α`. -/
def genAlphaEulerStep (dt α : ℝ) (yCurr fCurr fNext : E) : E :=
  yCurr + dt • ((1 - α) • fCurr + α • fNext)

lemma genAlphaEulerStep_def (dt α : ℝ) (yCurr fCurr fNext : E) :
    genAlphaEulerStep dt α yCurr fCurr fNext =
      yCurr + dt • ((1 - α) • fCurr + α • fNext) := by rfl
@[simp, grind =] lemma genAlphaEulerStep_zero_dt (α : ℝ) (yCurr fCurr fNext : E) :
    genAlphaEulerStep 0 α yCurr fCurr fNext = yCurr := by simp [genAlphaEulerStep_def]

/-- At `α = 0`, `genAlphaEulerStep` reduces to explicit Euler `yCurr + dt • fCurr`. -/
@[simp, grind =] theorem genAlphaEulerStep_zero (dt : ℝ) (yCurr fCurr fNext : E) :
    genAlphaEulerStep dt 0 yCurr fCurr fNext = yCurr + dt • fCurr := by simp [genAlphaEulerStep_def]

/-- At `α = 1`, `genAlphaEulerStep` reduces to implicit Euler `yCurr + dt • fNext`. -/
@[simp, grind =] theorem genAlphaEulerStep_one (dt : ℝ) (yCurr fCurr fNext : E) :
    genAlphaEulerStep dt 1 yCurr fCurr fNext = yCurr + dt • fNext := by simp [genAlphaEulerStep_def]

@[simp, grind =] lemma genAlphaEulerStep_inv_two (dt : ℝ) (yCurr fCurr fNext : E) :
    genAlphaEulerStep dt 2⁻¹ yCurr fCurr fNext = yCurr + (dt / 2) • (fCurr + fNext) := by
  rw [genAlphaEulerStep_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← smul_add, smul_smul,
    show dt * (2⁻¹ : ℝ) = dt / 2 by ring]

/-- At `α = 1 / 2`, `genAlphaEulerStep` reduces to trapezoidal Euler
`yCurr + (dt / 2) • (fCurr + fNext)`. -/
theorem genAlphaEulerStep_one_half (dt : ℝ) (yCurr fCurr fNext : E) :
    genAlphaEulerStep dt (1 / 2) yCurr fCurr fNext = yCurr + (dt / 2) • (fCurr + fNext) := by
  simpa only [one_div] using genAlphaEulerStep_inv_two dt yCurr fCurr fNext

@[simp, grind =] lemma genAlphaEulerStep_same_slope (dt α : ℝ) (yCurr f : E) :
    genAlphaEulerStep dt α yCurr f f = yCurr + dt • f := by
  rw [genAlphaEulerStep_def, ← add_smul, show 1 - α + α = 1 by ring, one_smul]

/-- Exact reparameterization bridge between generalized-$\alpha$ Euler time integration and the
$\theta$-method weighted update `thetaWeight` at `θ = 2 * α - 1`. -/
theorem genAlphaEulerStep_eq_thetaWeight (dt α : ℝ) (yCurr fCurr fNext : E) :
    genAlphaEulerStep dt α yCurr fCurr fNext =
      yCurr + dt • thetaWeight (2 * α - 1) fCurr fNext := by
  rw [genAlphaEulerStep_def, thetaWeight_def,
    show (1 + (2 * α - 1)) / 2 = α by ring, show (1 - (2 * α - 1)) / 2 = 1 - α by ring,
    add_comm (α • fNext)]

end GenAlphaEuler

section DLDCEulerNet

/-- Explicit-Euler Deep Learning Discrete Calculus (DLDC) neural network with input dimension `2`,
one hidden layer of width `2` with fixed identity weights and zero bias, and scalar output layer
with weights `(1, dt)` and zero bias. -/
@[expose] def dldcEulerNet (dt : ℝ) : NeuralNetwork.ANN where
  inDim := 2
  outDim := 1
  chain := NeuralNetwork.ANNChain.cons ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 0⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ : Fin 1 ↦ ![1, dt], 0⟩)

lemma dldcEulerNet_def (dt : ℝ) :
    dldcEulerNet dt = ⟨2, 1, NeuralNetwork.ANNChain.cons ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 0⟩
      (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ : Fin 1 ↦ ![1, dt], 0⟩)⟩ := rfl
@[simp, grind =] lemma inDim_dldcEulerNet (dt : ℝ) : (dldcEulerNet dt).inDim = 2 := rfl
@[simp, grind =] lemma outDim_dldcEulerNet (dt : ℝ) : (dldcEulerNet dt).outDim = 1 := rfl
@[simp, grind =] lemma length_dldcEulerNet (dt : ℝ) : (dldcEulerNet dt).length = 2 := rfl
@[simp, grind =] lemma hiddenLength_dldcEulerNet (dt : ℝ) :
    (dldcEulerNet dt).hiddenLength = 1 := rfl
@[simp, grind =] lemma dims_dldcEulerNet (dt : ℝ) : (dldcEulerNet dt).dims = [2, 2, 1] := rfl
@[simp, grind =] lemma hiddenDim_dldcEulerNet (dt : ℝ) : (dldcEulerNet dt).hiddenDim = [2] := rfl

/-- Every layer of `dldcEulerNet dt` has strictly positive width. -/
theorem hasPosDims_dldcEulerNet (dt : ℝ) : (dldcEulerNet dt).HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_dldcEulerNet]; decide

@[simp, grind =] theorem realize_dldcEulerNet_id (dt yCurr fCurr : ℝ) :
    (dldcEulerNet dt).realize id ![yCurr, fCurr] (0 : Fin 1) = yCurr + dt * fCurr := by
  simp only [dldcEulerNet_def, NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.multidimAct_id,
    NeuralNetwork.AffineLayer.eval_def, Matrix.one_mulVec, add_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul]

/-- Realizing `dldcEulerNet dt` with the linear activation `id` on `![yCurr, fCurr]` reproduces
the explicit Euler step `genAlphaEulerStep dt 0 yCurr fCurr fNext`. -/
theorem realize_dldcEulerNet_eq_genAlphaEulerStep (dt yCurr fCurr fNext : ℝ) :
    (dldcEulerNet dt).realize id ![yCurr, fCurr] (0 : Fin 1) =
      genAlphaEulerStep dt 0 yCurr fCurr fNext := by simp [smul_eq_mul]

/-- Three-input generalized-$\alpha$ Euler DLDC neural network mapping `![yCurr, fCurr, fNext]`
through one width-`3` identity hidden layer to the generalized-$\alpha$ update. -/
@[expose] def dldcGenAlphaEulerNet (dt α : ℝ) : NeuralNetwork.ANN where
  inDim := 3
  outDim := 1
  chain := NeuralNetwork.ANNChain.cons ⟨(1 : Matrix (Fin 3) (Fin 3) ℝ), 0⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ : Fin 1 ↦ ![1, dt * (1 - α), dt * α], 0⟩)

lemma dldcGenAlphaEulerNet_def (dt α : ℝ) :
    dldcGenAlphaEulerNet dt α =
      ⟨3, 1, NeuralNetwork.ANNChain.cons ⟨(1 : Matrix (Fin 3) (Fin 3) ℝ), 0⟩
        (NeuralNetwork.ANNChain.single
          ⟨Matrix.of fun _ : Fin 1 ↦ ![1, dt * (1 - α), dt * α], 0⟩)⟩ := rfl
@[simp, grind =] lemma inDim_dldcGenAlphaEulerNet (dt α : ℝ) :
    (dldcGenAlphaEulerNet dt α).inDim = 3 := rfl
@[simp, grind =] lemma outDim_dldcGenAlphaEulerNet (dt α : ℝ) :
    (dldcGenAlphaEulerNet dt α).outDim = 1 := rfl
@[simp, grind =] lemma dims_dldcGenAlphaEulerNet (dt α : ℝ) :
    (dldcGenAlphaEulerNet dt α).dims = [3, 3, 1] := rfl

/-- Every layer of `dldcGenAlphaEulerNet dt α` has strictly positive width. -/
theorem hasPosDims_dldcGenAlphaEulerNet (dt α : ℝ) : (dldcGenAlphaEulerNet dt α).HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_dldcGenAlphaEulerNet]; decide

/-- Realizing `dldcGenAlphaEulerNet dt α` with `id` on `![yCurr, fCurr, fNext]` reproduces
`genAlphaEulerStep dt α yCurr fCurr fNext` for every `α`, including explicit (`α = 0`) and
implicit (`α = 1`) Euler. -/
@[simp, grind =] theorem realize_dldcGenAlphaEulerNet_id (dt α yCurr fCurr fNext : ℝ) :
    (dldcGenAlphaEulerNet dt α).realize id ![yCurr, fCurr, fNext] (0 : Fin 1) =
      genAlphaEulerStep dt α yCurr fCurr fNext := by
  simp only [dldcGenAlphaEulerNet_def, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.multidimAct_id, NeuralNetwork.AffineLayer.eval_def, Matrix.one_mulVec, add_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, genAlphaEulerStep_def, smul_eq_mul]
  ring

/-- Unique readout weight recovery for explicit-Euler DLDC training: if `(w₁, w₂)` matches the
explicit-Euler target `y + dt * f` on two linearly independent state-slope pairs `(y₁, f₁)` and
`(y₂, f₂)`, then `w₁ = 1` and `w₂ = dt`. -/
theorem eq_one_and_dt_of_euler_training {dt w₁ w₂ y₁ f₁ y₂ f₂ : ℝ}
    (h₁ : w₁ * y₁ + w₂ * f₁ = y₁ + dt * f₁) (h₂ : w₁ * y₂ + w₂ * f₂ = y₂ + dt * f₂)
    (hdet : y₁ * f₂ - y₂ * f₁ ≠ 0) : w₁ = 1 ∧ w₂ = dt := by
  have hw₁ : (w₁ - 1) * (y₁ * f₂ - y₂ * f₁) = 0 := by linear_combination f₂ * h₁ - f₁ * h₂
  have hw₂ : (w₂ - dt) * (y₁ * f₂ - y₂ * f₁) = 0 := by linear_combination y₁ * h₂ - y₂ * h₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hw₁).resolve_right hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hw₂).resolve_right hdet)⟩

/-- Empirical mean-squared error training loss for the explicit-Euler DLDC readout weights
`(w₁, w₂)` over `N` state-slope samples `samples : Fin N → Fin 2 → ℝ`, defined via
`Statistics.sampleMSE`. -/
noncomputable def dldcEulerMSE (N : ℕ) (samples : Fin N → Fin 2 → ℝ) (dt w₁ w₂ : ℝ) : ℝ :=
  Statistics.sampleMSE (Finset.univ : Finset (Fin N))
    (fun n ↦ w₁ * samples n 0 + w₂ * samples n 1)
    (fun n ↦ genAlphaEulerStep dt 0 (samples n 0) (samples n 1) 0)

lemma dldcEulerMSE_def (N : ℕ) (samples : Fin N → Fin 2 → ℝ) (dt w₁ w₂ : ℝ) :
    dldcEulerMSE N samples dt w₁ w₂ =
      Statistics.sampleMSE (Finset.univ : Finset (Fin N))
        (fun n ↦ w₁ * samples n 0 + w₂ * samples n 1)
        (fun n ↦ genAlphaEulerStep dt 0 (samples n 0) (samples n 1) 0) := by rfl

lemma dldcEulerMSE_nonneg (N : ℕ) (samples : Fin N → Fin 2 → ℝ) (dt w₁ w₂ : ℝ) :
    0 ≤ dldcEulerMSE N samples dt w₁ w₂ :=
  Statistics.sampleMSE_nonneg _ _ _

/-- Empirical MSE zero-loss characterization for explicit-Euler DLDC training: for any positive
sample count `0 < N` and dataset `samples` containing two linearly independent state-slope pairs
at indices `i₀, i₁`, the loss `dldcEulerMSE N samples dt w₁ w₂` vanishes if and only if
`w₁ = 1` and `w₂ = dt`. -/
theorem dldcEulerMSE_eq_zero_iff {N : ℕ} (hN : 0 < N) {samples : Fin N → Fin 2 → ℝ}
    {i₀ i₁ : Fin N} (hdet : samples i₀ 0 * samples i₁ 1 - samples i₁ 0 * samples i₀ 1 ≠ 0)
    {dt w₁ w₂ : ℝ} :
    dldcEulerMSE N samples dt w₁ w₂ = 0 ↔ w₁ = 1 ∧ w₂ = dt := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [dldcEulerMSE_def, Statistics.sampleMSE_eq_zero_iff huniv]
  constructor
  · intro hall
    have h₀ := hall i₀ (Finset.mem_univ i₀)
    have h₁ := hall i₁ (Finset.mem_univ i₁)
    simp only [genAlphaEulerStep_zero, smul_eq_mul] at h₀ h₁
    exact eq_one_and_dt_of_euler_training h₀ h₁ hdet
  · rintro ⟨rfl, rfl⟩ n _
    simp [genAlphaEulerStep_zero, smul_eq_mul]

/-- Concrete non-vacuity witness for `eq_one_and_dt_of_euler_training` and
`dldcEulerMSE_eq_zero_iff`: on the non-degenerate state-slope dataset `![![1, 2], ![3, 5]]`
(determinant `-1 ≠ 0`), zero empirical MSE uniquely recovers `w₁ = 1` and `w₂ = dt`. -/
theorem exists_euler_training_recovery_witness (dt : ℝ) :
    ∃ samples : Fin 2 → Fin 2 → ℝ,
      samples 0 0 * samples 1 1 - samples 1 0 * samples 0 1 ≠ 0 ∧
      dldcEulerMSE 2 samples dt 1 dt = 0 ∧
      ∀ w₁ w₂ : ℝ, dldcEulerMSE 2 samples dt w₁ w₂ = 0 → w₁ = 1 ∧ w₂ = dt := by
  refine ⟨![![1, 2], ![3, 5]], ?_, ?_, ?_⟩
  · norm_num
  · exact (dldcEulerMSE_eq_zero_iff (N := 2) (by decide) (i₀ := 0) (i₁ := 1)
      (by norm_num)).mpr ⟨rfl, rfl⟩
  · intro w₁ w₂ hzero
    exact (dldcEulerMSE_eq_zero_iff (N := 2) (by decide) (i₀ := 0) (i₁ := 1)
      (by norm_num)).mp hzero

/-- Empirical mean-squared error training loss for the 3-weight generalized-$\alpha$ Euler DLDC
readout `(w₁, w₂, w₃)` over `N` triples `(yCurr, fCurr, fNext)`, defined via
`Statistics.sampleMSE`. -/
noncomputable def dldcGenAlphaEulerMSE (N : ℕ) (samples : Fin N → Fin 3 → ℝ)
    (dt α w₁ w₂ w₃ : ℝ) : ℝ :=
  Statistics.sampleMSE (Finset.univ : Finset (Fin N))
    (fun n ↦ w₁ * samples n 0 + w₂ * samples n 1 + w₃ * samples n 2)
    (fun n ↦ genAlphaEulerStep dt α (samples n 0) (samples n 1) (samples n 2))

lemma dldcGenAlphaEulerMSE_def (N : ℕ) (samples : Fin N → Fin 3 → ℝ)
    (dt α w₁ w₂ w₃ : ℝ) :
    dldcGenAlphaEulerMSE N samples dt α w₁ w₂ w₃ =
      Statistics.sampleMSE (Finset.univ : Finset (Fin N))
        (fun n ↦ w₁ * samples n 0 + w₂ * samples n 1 + w₃ * samples n 2)
        (fun n ↦ genAlphaEulerStep dt α (samples n 0) (samples n 1) (samples n 2)) := by rfl

lemma dldcGenAlphaEulerMSE_nonneg (N : ℕ) (samples : Fin N → Fin 3 → ℝ)
    (dt α w₁ w₂ w₃ : ℝ) :
    0 ≤ dldcGenAlphaEulerMSE N samples dt α w₁ w₂ w₃ :=
  Statistics.sampleMSE_nonneg _ _ _

/-- Unique 3-weight readout recovery for generalized-$\alpha$ Euler DLDC training: for any
positive sample count `0 < N` and dataset `samples : Fin N → Fin 3 → ℝ` spanning `Fin 3 → ℝ`,
the empirical MSE vanishes if and only if `(w₁, w₂, w₃) = (1, dt * (1 - α), dt * α)`. -/
theorem dldcGenAlphaEulerMSE_eq_zero_iff {N : ℕ} (hN : 0 < N)
    {samples : Fin N → Fin 3 → ℝ} (hspan : Submodule.span ℝ (Set.range samples) = ⊤)
    {dt α w₁ w₂ w₃ : ℝ} :
    dldcGenAlphaEulerMSE N samples dt α w₁ w₂ w₃ = 0 ↔
      w₁ = 1 ∧ w₂ = dt * (1 - α) ∧ w₃ = dt * α := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [dldcGenAlphaEulerMSE_def, Statistics.sampleMSE_eq_zero_iff huniv]
  constructor
  · intro hall
    let res : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ (w₁ - 1) * v 0 + (w₂ - dt * (1 - α)) * v 1 + (w₃ - dt * α) * v 2
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hrange : Set.range samples ⊆ (LinearMap.ker res : Set (Fin 3 → ℝ)) := by
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hn := hall n (Finset.mem_univ n)
      rw [genAlphaEulerStep_def] at hn
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at hn ⊢
      linarith
    have hker_top : ⊤ ≤ LinearMap.ker res := hspan ▸ Submodule.span_le.mpr hrange
    have h0 : res ![1, 0, 0] = 0 := LinearMap.mem_ker.mp (hker_top trivial)
    have h1 : res ![0, 1, 0] = 0 := LinearMap.mem_ker.mp (hker_top trivial)
    have h2 : res ![0, 0, 1] = 0 := LinearMap.mem_ker.mp (hker_top trivial)
    simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ n _
    rw [genAlphaEulerStep_def]
    simp only [smul_eq_mul]
    ring

/-- Concrete non-vacuity witness for 3-weight generalized-$\alpha$ Euler DLDC recovery: on the
strictly positive, spanning triple dataset `![![1, 2, 1], ![2, 1, 3], ![1, 3, 2]]`, zero empirical
MSE uniquely recovers `(w₁, w₂, w₃) = (1, dt * (1 - α), dt * α)`. -/
theorem exists_genAlpha_euler_recovery_witness (dt α : ℝ) :
    ∃ samples : Fin 3 → Fin 3 → ℝ,
      Submodule.span ℝ (Set.range samples) = ⊤ ∧
      dldcGenAlphaEulerMSE 3 samples dt α 1 (dt * (1 - α)) (dt * α) = 0 ∧
      ∀ w₁ w₂ w₃ : ℝ, dldcGenAlphaEulerMSE 3 samples dt α w₁ w₂ w₃ = 0 →
        w₁ = 1 ∧ w₂ = dt * (1 - α) ∧ w₃ = dt * α := by
  let samples : Fin 3 → Fin 3 → ℝ := ![![1, 2, 1], ![2, 1, 3], ![1, 3, 2]]
  have hspan : Submodule.span ℝ (Set.range samples) = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have hv : v =
        ((7 / 4 : ℝ) * v 0 + (1 / 4) * v 1 - (5 / 4) * v 2) • samples 0 +
        ((1 / 4 : ℝ) * v 0 - (1 / 4) * v 1 + (1 / 4) * v 2) • samples 1 +
        ((-5 / 4 : ℝ) * v 0 + (1 / 4) * v 1 + (3 / 4) * v 2) • samples 2 := by
      ext j
      fin_cases j <;>
        simp only [samples, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
        ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  refine ⟨samples, hspan, ?_, ?_⟩
  · exact (dldcGenAlphaEulerMSE_eq_zero_iff (N := 3) (by decide) hspan).mpr ⟨rfl, rfl, rfl⟩
  · intro w₁ w₂ w₃ hzero
    exact (dldcGenAlphaEulerMSE_eq_zero_iff (N := 3) (by decide) hspan).mp hzero

end DLDCEulerNet

/-! ### Polynomial ODE Benchmark `dy/dt = 15 t^2 + 8 t` and Exact Euler Rollout Analysis -/

section EulerBenchmark

/-- Right-hand side `15 * t ^ 2 + 8 * t` of the benchmark ODE `dy/dt = 15 t^2 + 8 t`. -/
def eulerBenchRHS (t : ℝ) : ℝ := 15 * t ^ 2 + 8 * t

lemma eulerBenchRHS_def (t : ℝ) : eulerBenchRHS t = 15 * t ^ 2 + 8 * t := by rfl
@[simp, grind =] lemma eulerBenchRHS_zero : eulerBenchRHS 0 = 0 := by norm_num [eulerBenchRHS_def]
@[simp, grind =] lemma eulerBenchRHS_one : eulerBenchRHS 1 = 23 := by norm_num [eulerBenchRHS_def]

/-- Exact analytical solution `5 * t ^ 3 + 4 * t ^ 2` of `dy/dt = 15 t^2 + 8 t`, `y(0) = 0`. -/
def eulerBenchExactSol (t : ℝ) : ℝ := 5 * t ^ 3 + 4 * t ^ 2

lemma eulerBenchExactSol_def (t : ℝ) : eulerBenchExactSol t = 5 * t ^ 3 + 4 * t ^ 2 := by rfl
@[simp, grind =] lemma eulerBenchExactSol_zero : eulerBenchExactSol 0 = 0 := by
  norm_num [eulerBenchExactSol_def]
@[simp, grind =] lemma eulerBenchExactSol_one : eulerBenchExactSol 1 = 9 := by
  norm_num [eulerBenchExactSol_def]

/-- `eulerBenchExactSol` solves the ODE `dy/dt = eulerBenchRHS t` everywhere on `ℝ`. -/
theorem hasDerivAt_eulerBenchExactSol (t : ℝ) :
    HasDerivAt eulerBenchExactSol (eulerBenchRHS t) t := by
  rw [show eulerBenchExactSol = fun s : ℝ ↦ 5 * s ^ 3 + 4 * s ^ 2 from rfl, eulerBenchRHS_def]
  exact (((hasDerivAt_pow 3 t).const_mul 5).add ((hasDerivAt_pow 2 t).const_mul 4)).congr_deriv
    (by push_cast; ring)

@[simp, grind =] lemma deriv_eulerBenchExactSol (t : ℝ) :
    deriv eulerBenchExactSol t = eulerBenchRHS t := (hasDerivAt_eulerBenchExactSol t).deriv

/-- Uniform explicit-Euler rollout on `[0, 1]` with `N` subintervals (`dt = 1 / N`) for the
benchmark initial-value problem `dy/dt = 15 t^2 + 8 t`, `y(0) = 0`. -/
noncomputable def eulerBenchRollout (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => genAlphaEulerStep (1 / (N : ℝ)) 0
      (eulerBenchRollout N k) (eulerBenchRHS ((k : ℝ) / (N : ℝ))) 0

lemma eulerBenchRollout_def (N : ℕ) :
    eulerBenchRollout N 0 = 0 ∧ ∀ k : ℕ, eulerBenchRollout N (k + 1) =
      genAlphaEulerStep (1 / (N : ℝ)) 0
        (eulerBenchRollout N k) (eulerBenchRHS ((k : ℝ) / (N : ℝ))) 0 := ⟨rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma eulerBenchRollout_zero (N : ℕ) : eulerBenchRollout N 0 = 0 := by rfl

/-- Explicit-Euler recurrence step for `eulerBenchRollout N` at step `k + 1`. -/
lemma eulerBenchRollout_succ (N k : ℕ) :
    eulerBenchRollout N (k + 1) =
      eulerBenchRollout N k + (1 / (N : ℝ)) * eulerBenchRHS ((k : ℝ) / (N : ℝ)) := by
  simp [eulerBenchRollout, smul_eq_mul]

/-- Every step of `eulerBenchRollout N` coincides with the trained DLDC explicit-Euler network
`dldcEulerNet (1 / N)` realized under the identity activation `id`. -/
theorem eulerBenchRollout_succ_eq_dldcEulerNet (N k : ℕ) :
    eulerBenchRollout N (k + 1) =
      (dldcEulerNet (1 / (N : ℝ))).realize id
        ![eulerBenchRollout N k, eulerBenchRHS ((k : ℝ) / (N : ℝ))] (0 : Fin 1) := by
  rw [eulerBenchRollout_succ, realize_dldcEulerNet_id]

private lemma sum_range_cast_real (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_cast_real (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℝ) ^ 2) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact closed-form formula for the explicit-Euler / DLDC prediction at `t = 1` (`k = N`):
for every `0 < N`, `eulerBenchRollout N N = 9 - 23 / (2 * N) + 5 / (2 * N ^ 2)`. -/
theorem eulerBenchRollout_diag_eq {N : ℕ} (hN : 0 < N) :
    eulerBenchRollout N N = 9 - 23 / (2 * (N : ℝ)) + 5 / (2 * (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∀ m : ℕ, eulerBenchRollout N m =
      ∑ k ∈ Finset.range m, (1 / (N : ℝ)) * eulerBenchRHS ((k : ℝ) / (N : ℝ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [eulerBenchRollout_succ, Finset.sum_range_succ, ih]
  have hterm : ∀ k : ℕ, (1 / (N : ℝ)) * eulerBenchRHS ((k : ℝ) / (N : ℝ)) =
      (15 / (N : ℝ) ^ 3) * (k : ℝ) ^ 2 + (8 / (N : ℝ) ^ 2) * (k : ℝ) := fun k ↦ by
    rw [eulerBenchRHS_def]; ring
  rw [hsum N]; simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_sq_cast_real, sum_range_cast_real]
  field_simp [hN0]; ring

/-- Strict finite-step underestimation at `t = 1`: for every positive step count `0 < N`, the
explicit-Euler / DLDC prediction `eulerBenchRollout N N` strictly underestimates the exact value
`eulerBenchExactSol 1 = 9`. -/
theorem eulerBenchRollout_lt_exactSol {N : ℕ} (hN : 0 < N) :
    eulerBenchRollout N N < eulerBenchExactSol 1 := by
  rw [eulerBenchRollout_diag_eq hN, eulerBenchExactSol_one]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdiff : 9 - (9 - 23 / (2 * (N : ℝ)) + 5 / (2 * (N : ℝ) ^ 2)) =
      (23 * (N : ℝ) - 5) / (2 * (N : ℝ) ^ 2) := by field_simp [hNpos.ne']; ring
  have hpos : 0 < (23 * (N : ℝ) - 5) / (2 * (N : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
  linarith

/-- Explicit `O(1 / N)` terminal error bound at `t = 1` for the explicit-Euler / DLDC rollout:
for every `0 < N`, `|eulerBenchRollout N N - eulerBenchExactSol 1| ≤ 23 / (2 * N)`. -/
theorem abs_eulerBenchRollout_sub_exactSol_le {N : ℕ} (hN : 0 < N) :
    |eulerBenchRollout N N - eulerBenchExactSol 1| ≤ 23 / (2 * (N : ℝ)) := by
  rw [abs_of_neg (sub_neg.mpr (eulerBenchRollout_lt_exactSol hN)), neg_sub,
    eulerBenchRollout_diag_eq hN, eulerBenchExactSol_one]
  have hsq : 0 ≤ 5 / (2 * (N : ℝ) ^ 2) := by positivity
  linarith

/-- As the number of time steps `N` tends to infinity (`dt = 1 / N → 0`), `eulerBenchRollout N N`
converges to the analytical value `eulerBenchExactSol 1`. -/
theorem tendsto_eulerBenchRollout_exactSol :
    Filter.Tendsto (fun N : ℕ ↦ eulerBenchRollout N N) Filter.atTop
      (nhds (eulerBenchExactSol 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (23 / (2 * ε))
  refine ⟨max M 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right M 1) hN)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_le : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left M 1) hN
  rw [Real.dist_eq]
  refine (abs_eulerBenchRollout_sub_exactSol_le hN_pos).trans_lt ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  have hmul : 23 < (N : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp (hM.trans_le hM_le)
  linarith

end EulerBenchmark

/-! ### Affine Reference-Interval Map and Symmetric Gauss–Legendre Quadrature on `[-1, 1]` -/

section AffineRefInterval

/-- Affine reference-interval transformation `ξ ↦ ((b - a) / 2) * ξ + (a + b) / 2` mapping
`[-1, 1]` onto `[a, b]`. -/
noncomputable def affineFromRefInterval (a b ξ : ℝ) : ℝ := ((b - a) / 2) * ξ + (a + b) / 2

lemma affineFromRefInterval_def (a b ξ : ℝ) :
    affineFromRefInterval a b ξ = ((b - a) / 2) * ξ + (a + b) / 2 := by rfl
@[simp, grind =] lemma affineFromRefInterval_neg_one (a b : ℝ) :
    affineFromRefInterval a b (-1) = a := by rw [affineFromRefInterval_def]; ring
@[simp, grind =] lemma affineFromRefInterval_one (a b : ℝ) :
    affineFromRefInterval a b 1 = b := by rw [affineFromRefInterval_def]; ring
@[simp, grind =] lemma affineFromRefInterval_zero (a b : ℝ) :
    affineFromRefInterval a b 0 = (a + b) / 2 := by rw [affineFromRefInterval_def]; ring
@[simp, grind =] lemma affineFromRefInterval_self (a ξ : ℝ) :
    affineFromRefInterval a a ξ = a := by rw [affineFromRefInterval_def]; ring
@[simp, grind =] lemma affineFromRefInterval_symm_ref (ξ : ℝ) :
    affineFromRefInterval (-1) 1 ξ = ξ := by rw [affineFromRefInterval_def]; ring

/-- `affineFromRefInterval a b` has constant derivative `(b - a) / 2` at every `ξ : ℝ`. -/
theorem hasDerivAt_affineFromRefInterval (a b ξ : ℝ) :
    HasDerivAt (affineFromRefInterval a b) ((b - a) / 2) ξ := by
  rw [show affineFromRefInterval a b = fun s : ℝ ↦ ((b - a) / 2) * s + (a + b) / 2 from rfl]
  simpa using ((hasDerivAt_id ξ).const_mul ((b - a) / 2)).add_const ((a + b) / 2)

@[simp, grind =] lemma deriv_affineFromRefInterval (a b ξ : ℝ) :
    deriv (affineFromRefInterval a b) ξ = (b - a) / 2 :=
  (hasDerivAt_affineFromRefInterval a b ξ).deriv

/-- For `a < b`, `affineFromRefInterval a b` is strictly increasing. -/
theorem strictMono_affineFromRefInterval {a b : ℝ} (hab : a < b) :
    StrictMono (affineFromRefInterval a b) := fun _ _ hξ ↦ by
  rw [affineFromRefInterval_def, affineFromRefInterval_def]
  nlinarith [show 0 < (b - a) / 2 by linarith]

/-- For `a ≤ b`, `affineFromRefInterval a b` maps `[-1, 1]` into `[a, b]`. -/
theorem affineFromRefInterval_mem_Icc {a b ξ : ℝ} (hab : a ≤ b) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    affineFromRefInterval a b ξ ∈ Set.Icc a b := by
  rw [Set.mem_Icc, affineFromRefInterval_def]
  have hnonneg : 0 ≤ (b - a) / 2 := by linarith
  constructor <;> nlinarith [hξ.1, hξ.2]

/-- For `a < b`, `affineFromRefInterval a b` maps `(-1, 1)` into `(a, b)`. -/
theorem affineFromRefInterval_mem_Ioo {a b ξ : ℝ} (hab : a < b) (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    affineFromRefInterval a b ξ ∈ Set.Ioo a b := by
  rw [Set.mem_Ioo, affineFromRefInterval_def]
  have hpos : 0 < (b - a) / 2 := by linarith
  constructor <;> nlinarith [hξ.1, hξ.2]

/-- Pullback of `IntervalIntegrable f MeasureTheory.volume a b` along `affineFromRefInterval a b`
to `[-1, 1]`. -/
theorem intervalIntegrable_affineFromRefInterval {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun ξ ↦ f (affineFromRefInterval a b ξ) * ((b - a) / 2))
      MeasureTheory.volume (-1) 1 := by
  by_cases hab : b = a
  · subst hab; simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
    have hmul := (hf.comp_add_right ((a + b) / 2)).comp_mul_left (c := (b - a) / 2)
    rw [show (a - (a + b) / 2) / ((b - a) / 2) = -1 by field_simp [hba]; ring,
      show (b - (a + b) / 2) / ((b - a) / 2) = 1 by field_simp [hba]; ring] at hmul
    simpa only [affineFromRefInterval_def] using hmul.mul_const ((b - a) / 2)

/-- Exact reference-interval change-of-variables formula: for every `a, b : ℝ` and `f : ℝ → ℝ`,
`∫ x in a..b, f x = ∫ ξ in (-1)..1, f (affineFromRefInterval a b ξ) * ((b - a) / 2)`. -/
theorem integral_affineFromRefInterval (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) =
      ∫ ξ in (-1 : ℝ)..1, f (affineFromRefInterval a b ξ) * ((b - a) / 2) := by
  by_cases hab : b = a
  · subst hab; simp
  · have hc : (b - a) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero
    simp_rw [affineFromRefInterval_def]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) (f := f) hc ((a + b) / 2),
      show (b - a) / 2 * (-1 : ℝ) + (a + b) / 2 = a by ring,
      show (b - a) / 2 * (1 : ℝ) + (a + b) / 2 = b by ring,
      smul_eq_mul, mul_comm (((b - a) / 2)⁻¹), mul_assoc, inv_mul_cancel₀ hc, mul_one]

end AffineRefInterval

section GaussLegendreSym

/-- The `(M + 1)`-point Gauss–Legendre nodes on `[-1, 1]`, obtained by mapping
`Quadrature.gaussLegendreUnitNodes M` from `[0, 1]` via `t ↦ 2 * t - 1`. -/
noncomputable def gaussLegendreSymNodes (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes M j - 1

lemma gaussLegendreSymNodes_def (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreSymNodes M j = 2 * Quadrature.gaussLegendreUnitNodes M j - 1 := by rfl

/-- The `(M + 1)`-point Gauss–Legendre weights on `[-1, 1]`, obtained by scaling
`(Quadrature.gaussLegendreUnitRule M).weights` by the Jacobian factor `2`. -/
noncomputable def gaussLegendreSymWeights (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule M).weights j

lemma gaussLegendreSymWeights_def (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreSymWeights M j = 2 * (Quadrature.gaussLegendreUnitRule M).weights j := by rfl

/-- Quadrature sum `∑ j, gaussLegendreSymWeights M j * g (gaussLegendreSymNodes M j)` of the
`(M + 1)`-point Gauss–Legendre rule on `[-1, 1]`. -/
noncomputable def gaussLegendreSymEval (M : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (M + 1), gaussLegendreSymWeights M j * g (gaussLegendreSymNodes M j)

lemma gaussLegendreSymEval_def (M : ℕ) (g : ℝ → ℝ) :
    gaussLegendreSymEval M g =
      ∑ j : Fin (M + 1), gaussLegendreSymWeights M j * g (gaussLegendreSymNodes M j) := by rfl
@[simp, grind =] lemma gaussLegendreSymEval_zero_fn (M : ℕ) :
    gaussLegendreSymEval M (fun _ ↦ 0) = 0 := by simp [gaussLegendreSymEval_def]

/-- The `(M + 1)`-point Gauss–Legendre nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_gaussLegendreSymNodes (M : ℕ) : StrictMono (gaussLegendreSymNodes M) :=
  fun _ _ hij ↦ by
    rw [gaussLegendreSymNodes_def, gaussLegendreSymNodes_def]
    linarith [Quadrature.strictMono_gaussLegendreUnitNodes M hij]

/-- Every Gauss–Legendre node on `[-1, 1]` lies strictly inside `(-1, 1)`. -/
theorem gaussLegendreSymNodes_mem_Ioo (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreSymNodes M j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hj := Quadrature.gaussLegendreUnitNodes_mem_Ioo M j
  rw [Set.mem_Ioo, gaussLegendreSymNodes_def]; constructor <;> linarith [hj.1, hj.2]

/-- Every Gauss–Legendre weight on `[-1, 1]` is strictly positive. -/
theorem gaussLegendreSymWeights_pos (M : ℕ) (j : Fin (M + 1)) :
    0 < gaussLegendreSymWeights M j := by
  rw [gaussLegendreSymWeights_def]; linarith [Quadrature.isPositive_gaussLegendreUnitRule M j]

/-- The `(M + 1)`-point Gauss–Legendre weights on `[-1, 1]` sum to `2`. -/
@[simp, grind =] theorem sum_gaussLegendreSymWeights (M : ℕ) :
    (∑ j : Fin (M + 1), gaussLegendreSymWeights M j) = 2 := by
  simp_rw [gaussLegendreSymWeights_def, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights, mul_one]

/-- Polynomial exactness of `(M + 1)`-point Gauss–Legendre quadrature on `[-1, 1]`: every real
polynomial `p` of degree at most `2 * M + 1` is integrated exactly on `[-1, 1]`. -/
theorem integral_poly_eq_gaussLegendreSymEval (M : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * M + 1) :
    (∫ x in (-1 : ℝ)..1, p.eval x) = gaussLegendreSymEval M (fun x ↦ p.eval x) := by
  have hexact := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly (-1) 2 hp
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hexact
  rw [← hexact, Quadrature.UnitRule.evalInterval_apply, Quadrature.gaussLegendreUnitRule_nodes,
    smul_eq_mul, Finset.mul_sum, gaussLegendreSymEval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, ← gaussLegendreSymWeights_def,
    show (-1 : ℝ) + 2 * Quadrature.gaussLegendreUnitNodes M j = gaussLegendreSymNodes M j by
      rw [gaussLegendreSymNodes_def]; ring]

/-- Polynomial exactness on an arbitrary interval `[a, b]` via `affineFromRefInterval` and
`(M + 1)`-point Gauss–Legendre quadrature on `[-1, 1]`. -/
theorem integral_poly_interval_eq_gaussLegendreSymEval (M : ℕ) (a b : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * M + 1) :
    (∫ x in a..b, p.eval x) =
      ((b - a) / 2) * gaussLegendreSymEval M (fun ξ ↦ p.eval (affineFromRefInterval a b ξ)) := by
  let q : ℝ[X] := p.comp (Polynomial.C ((b - a) / 2) * Polynomial.X + Polynomial.C ((a + b) / 2))
  have hlin_deg :
      (Polynomial.C ((b - a) / 2) * Polynomial.X + Polynomial.C ((a + b) / 2)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by
      simp only [Polynomial.natDegree_C, max_le_iff, Nat.zero_le, and_true]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  have hq_deg : q.natDegree ≤ 2 * M + 1 :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin_deg)).trans (by simpa using hp)
  have hq_eval : ∀ ξ : ℝ, q.eval ξ = p.eval (affineFromRefInterval a b ξ) := fun ξ ↦ by
    simp [q, Polynomial.eval_comp, affineFromRefInterval_def]
  rw [integral_affineFromRefInterval, intervalIntegral.integral_mul_const]
  simp_rw [← hq_eval]
  rw [integral_poly_eq_gaussLegendreSymEval M hq_deg, mul_comm]

end GaussLegendreSym

/-! ### DLDC Cubic Training and Unique 2-Point Gauss–Legendre Recovery -/

private lemma integral_sym_pow (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, x ^ k) = (1 - (-1 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [integral_pow, one_pow]

private lemma integral_poly_sym_eq_of_pow {n d : ℕ} (nodes : Fin n → ℝ) (weights : Fin n → ℝ)
    (hpow : ∀ k ≤ d, (∫ x in (-1 : ℝ)..1, x ^ k) = ∑ j : Fin n, weights j * (nodes j) ^ k)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    (∫ x in (-1 : ℝ)..1, p.eval x) = ∑ j : Fin n, weights j * p.eval (nodes j) := by
  have hsum : ∀ x : ℝ, p.eval x =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k := fun x ↦ by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]; simp [Polynomial.eval_finsetSum]
  have hlhs : (∫ x in (-1 : ℝ)..1, p.eval x) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ x in (-1 : ℝ)..1, x ^ k := by
    simp_rw [hsum]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun x : ℝ ↦ p.coeff k * x ^ k).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  have hrhs : (∑ j : Fin n, weights j * p.eval (nodes j)) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ∑ j : Fin n, weights j * (nodes j) ^ k := by
    simp_rw [hsum, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [hpow k (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp)]

section DLDCCubicTraining

/-- Cubic training polynomial `a 0 + a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3` parameterized by its
coefficient vector `a : Fin 4 → ℝ`. -/
def gaussCubicPoly (a : Fin 4 → ℝ) (x : ℝ) : ℝ := a 0 + a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3

lemma gaussCubicPoly_def (a : Fin 4 → ℝ) (x : ℝ) :
    gaussCubicPoly a x = a 0 + a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3 := by rfl
@[simp, grind =] lemma gaussCubicPoly_zero_coeff (x : ℝ) : gaussCubicPoly 0 x = 0 := by
  simp [gaussCubicPoly_def]
@[simp, grind =] lemma gaussCubicPoly_eval_zero (a : Fin 4 → ℝ) : gaussCubicPoly a 0 = a 0 := by
  simp [gaussCubicPoly_def]
/-- Additivity of `gaussCubicPoly` in the cubic coefficient vector `a : Fin 4 → ℝ`. -/
lemma gaussCubicPoly_add (a b : Fin 4 → ℝ) (x : ℝ) :
    gaussCubicPoly (a + b) x = gaussCubicPoly a x + gaussCubicPoly b x := by
  simp only [gaussCubicPoly_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `gaussCubicPoly` in the cubic coefficient vector `a : Fin 4 → ℝ`. -/
lemma gaussCubicPoly_smul (r : ℝ) (a : Fin 4 → ℝ) (x : ℝ) :
    gaussCubicPoly (r • a) x = r * gaussCubicPoly a x := by
  simp only [gaussCubicPoly_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact integral of `gaussCubicPoly a` over `[-1, 1]`: odd-degree terms cancel, leaving
`2 * a 0 + (2 / 3) * a 2`. -/
@[simp, grind =] theorem integral_gaussCubicPoly (a : Fin 4 → ℝ) :
    (∫ x in (-1 : ℝ)..1, gaussCubicPoly a x) = 2 * a 0 + (2 / 3 : ℝ) * a 2 := by
  simp_rw [gaussCubicPoly_def]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ a 0 + a 1 * x + a 2 * x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ a 3 * x ^ 3).intervalIntegrable _ _),
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ a 0 + a 1 * x).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ a 2 * x ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ a 1 * x).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (∫ x in (-1 : ℝ)..1, x) = 0 by simp,
    show (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3 by rw [integral_sym_pow 2]; norm_num,
    show (∫ x in (-1 : ℝ)..1, x ^ 3) = 0 by rw [integral_sym_pow 3]; norm_num, smul_eq_mul]
  ring

/-- Two-point DLDC Gauss quadrature predictor `c₁ * g(x₁; a) + c₂ * g(x₂; a)` evaluated on cubic
polynomial coefficients `a : Fin 4 → ℝ`. -/
def dldcGauss2Pred (x₁ x₂ c₁ c₂ : ℝ) (a : Fin 4 → ℝ) : ℝ :=
  c₁ * gaussCubicPoly a x₁ + c₂ * gaussCubicPoly a x₂

lemma dldcGauss2Pred_def (x₁ x₂ c₁ c₂ : ℝ) (a : Fin 4 → ℝ) :
    dldcGauss2Pred x₁ x₂ c₁ c₂ a = c₁ * gaussCubicPoly a x₁ + c₂ * gaussCubicPoly a x₂ := by rfl
@[simp, grind =] lemma dldcGauss2Pred_zero_coeff (x₁ x₂ c₁ c₂ : ℝ) :
    dldcGauss2Pred x₁ x₂ c₁ c₂ 0 = 0 := by simp [dldcGauss2Pred_def]
/-- Additivity of `dldcGauss2Pred` in the cubic coefficient vector `a : Fin 4 → ℝ`. -/
lemma dldcGauss2Pred_add (x₁ x₂ c₁ c₂ : ℝ) (a b : Fin 4 → ℝ) :
    dldcGauss2Pred x₁ x₂ c₁ c₂ (a + b) =
      dldcGauss2Pred x₁ x₂ c₁ c₂ a + dldcGauss2Pred x₁ x₂ c₁ c₂ b := by
  simp only [dldcGauss2Pred_def, gaussCubicPoly_add]; ring

/-- Scalar homogeneity of `dldcGauss2Pred` in the cubic coefficient vector `a : Fin 4 → ℝ`. -/
lemma dldcGauss2Pred_smul (x₁ x₂ c₁ c₂ r : ℝ) (a : Fin 4 → ℝ) :
    dldcGauss2Pred x₁ x₂ c₁ c₂ (r • a) = r * dldcGauss2Pred x₁ x₂ c₁ c₂ a := by
  simp only [dldcGauss2Pred_def, gaussCubicPoly_smul]; ring

/-- Two-point Gauss quadrature Deep Learning Discrete Calculus (DLDC) neural network with layer
dimensions `[4, 2, 1]`: a width-`2` hidden layer evaluating `g(x₁; a)` and `g(x₂; a)` via weight
rows `[1, xᵢ, xᵢ², xᵢ³]` and zero bias, followed by a scalar readout layer with weights `![c₁, c₂]`
and zero bias. -/
@[expose] def dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) : NeuralNetwork.ANN where
  inDim := 4
  outDim := 1
  chain := NeuralNetwork.ANNChain.cons
    ⟨Matrix.of ![![1, x₁, x₁ ^ 2, x₁ ^ 3], ![1, x₂, x₂ ^ 2, x₂ ^ 3]], 0⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ : Fin 1 ↦ ![c₁, c₂], 0⟩)

lemma dldcGauss2ANN_def (x₁ x₂ c₁ c₂ : ℝ) :
    dldcGauss2ANN x₁ x₂ c₁ c₂ =
      ⟨4, 1, NeuralNetwork.ANNChain.cons
        ⟨Matrix.of ![![1, x₁, x₁ ^ 2, x₁ ^ 3], ![1, x₂, x₂ ^ 2, x₂ ^ 3]], 0⟩
        (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ : Fin 1 ↦ ![c₁, c₂], 0⟩)⟩ := rfl
@[simp, grind =] lemma inDim_dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).inDim = 4 := rfl
@[simp, grind =] lemma outDim_dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).outDim = 1 := rfl
@[simp, grind =] lemma length_dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).length = 2 := rfl
@[simp, grind =] lemma hiddenLength_dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).hiddenLength = 1 := rfl
@[simp, grind =] lemma dims_dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).dims = [4, 2, 1] := rfl
@[simp, grind =] lemma hiddenDim_dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).hiddenDim = [2] := rfl

/-- Every layer of `dldcGauss2ANN x₁ x₂ c₁ c₂` has strictly positive width. -/
theorem hasPosDims_dldcGauss2ANN (x₁ x₂ c₁ c₂ : ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_dldcGauss2ANN]; decide

/-- Realizing `dldcGauss2ANN x₁ x₂ c₁ c₂` with the linear activation `id` on a cubic coefficient
vector `a : Fin 4 → ℝ` reproduces `dldcGauss2Pred x₁ x₂ c₁ c₂ a`. -/
@[simp, grind =] theorem realize_dldcGauss2ANN_eq_dldcGauss2Pred
    (x₁ x₂ c₁ c₂ : ℝ) (a : Fin 4 → ℝ) :
    (dldcGauss2ANN x₁ x₂ c₁ c₂).realize id a (0 : Fin 1) = dldcGauss2Pred x₁ x₂ c₁ c₂ a := by
  simp only [dldcGauss2ANN_def, NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.multidimAct_id,
    NeuralNetwork.AffineLayer.eval_def, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, dldcGauss2Pred_def, gaussCubicPoly_def]
  ring

/-- Empirical mean-squared error training loss for the 2-point DLDC Gauss quadrature predictor over
`N` cubic polynomial coefficient samples `samples : Fin N → Fin 4 → ℝ`, expressed directly via
`Statistics.sampleMSE`. -/
noncomputable def dldcGauss2MSE (N : ℕ) (samples : Fin N → Fin 4 → ℝ) (x₁ x₂ c₁ c₂ : ℝ) : ℝ :=
  Statistics.sampleMSE (Finset.univ : Finset (Fin N))
    (fun n ↦ dldcGauss2Pred x₁ x₂ c₁ c₂ (samples n))
    (fun n ↦ ∫ x in (-1 : ℝ)..1, gaussCubicPoly (samples n) x)

/-- Direct canonical-carrier equality expressing `dldcGauss2MSE` as `Statistics.sampleMSE`. -/
theorem dldcGauss2MSE_eq_sampleMSE (N : ℕ) (samples : Fin N → Fin 4 → ℝ) (x₁ x₂ c₁ c₂ : ℝ) :
    dldcGauss2MSE N samples x₁ x₂ c₁ c₂ =
      Statistics.sampleMSE (Finset.univ : Finset (Fin N))
        (fun n ↦ dldcGauss2Pred x₁ x₂ c₁ c₂ (samples n))
        (fun n ↦ ∫ x in (-1 : ℝ)..1, gaussCubicPoly (samples n) x) := by rfl

/-- `dldcGauss2MSE` coincides with `Statistics.sampleMSE` applied to the neural network realization
`(dldcGauss2ANN x₁ x₂ c₁ c₂).realize id`. -/
theorem dldcGauss2MSE_eq_sampleMSE_realize_dldcGauss2ANN (N : ℕ)
    (samples : Fin N → Fin 4 → ℝ) (x₁ x₂ c₁ c₂ : ℝ) :
    dldcGauss2MSE N samples x₁ x₂ c₁ c₂ =
      Statistics.sampleMSE (Finset.univ : Finset (Fin N))
        (fun n ↦ (dldcGauss2ANN x₁ x₂ c₁ c₂).realize id (samples n) (0 : Fin 1))
        (fun n ↦ ∫ x in (-1 : ℝ)..1, gaussCubicPoly (samples n) x) := by
  simp only [dldcGauss2MSE_eq_sampleMSE, realize_dldcGauss2ANN_eq_dldcGauss2Pred]

lemma dldcGauss2MSE_def (N : ℕ) (samples : Fin N → Fin 4 → ℝ) (x₁ x₂ c₁ c₂ : ℝ) :
    dldcGauss2MSE N samples x₁ x₂ c₁ c₂ =
      (1 / (N : ℝ)) * ∑ n : Fin N,
        (dldcGauss2Pred x₁ x₂ c₁ c₂ (samples n) -
          ∫ x in (-1 : ℝ)..1, gaussCubicPoly (samples n) x) ^ 2 := by
  rw [dldcGauss2MSE_eq_sampleMSE, Statistics.sampleMSE_def, Finset.card_univ, Fintype.card_fin,
    div_eq_inv_mul, one_div]

/-- The empirical 2-point Gauss quadrature training loss `dldcGauss2MSE` is always nonnegative. -/
lemma dldcGauss2MSE_nonneg (N : ℕ) (samples : Fin N → Fin 4 → ℝ) (x₁ x₂ c₁ c₂ : ℝ) :
    0 ≤ dldcGauss2MSE N samples x₁ x₂ c₁ c₂ :=
  Statistics.sampleMSE_nonneg _ _ _

/-- Non-vacuity witness: there exists a 4-sample cubic training dataset spanning `Fin 4 → ℝ`. -/
theorem exists_spanning_cubic_samples :
    ∃ samples : Fin 4 → Fin 4 → ℝ, Submodule.span ℝ (Set.range samples) = ⊤ := by
  refine ⟨fun i ↦ Pi.single i 1, eq_top_iff.mpr fun a _ ↦ ?_⟩
  rw [show a = ∑ i : Fin 4, a i • Pi.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Unique 2-point Gauss–Legendre recovery theorem: for any positive sample count `0 < N`, cubic
coefficient dataset `samples` spanning `Fin 4 → ℝ`, and ordered candidate nodes `x₁ ≤ x₂`, the
DLDC training loss `dldcGauss2MSE N samples x₁ x₂ c₁ c₂` vanishes if and only if
`x₁ = -1 / √3`, `x₂ = 1 / √3`, `c₁ = 1`, and `c₂ = 1`. -/
theorem dldcGauss2MSE_eq_zero_iff {N : ℕ} (hN : 0 < N)
    {samples : Fin N → Fin 4 → ℝ} (hspan : Submodule.span ℝ (Set.range samples) = ⊤)
    {x₁ x₂ c₁ c₂ : ℝ} (hx : x₁ ≤ x₂) :
    dldcGauss2MSE N samples x₁ x₂ c₁ c₂ = 0 ↔
      x₁ = -1 / Real.sqrt 3 ∧ x₂ = 1 / Real.sqrt 3 ∧ c₁ = 1 ∧ c₂ = 1 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hmse
    rw [dldcGauss2MSE_def] at hmse
    have hinv : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
    have hzero_n := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      ((mul_eq_zero.mp hmse).resolve_left hinv)
    let res : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun a ↦ dldcGauss2Pred x₁ x₂ c₁ c₂ a - (2 * a 0 + (2 / 3 : ℝ) * a 2)
        map_add' := fun a b ↦ by rw [dldcGauss2Pred_add]; simp only [Pi.add_apply]; ring
        map_smul' := fun r a ↦ by
          rw [dldcGauss2Pred_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hrange : Set.range samples ⊆ (LinearMap.ker res : Set (Fin 4 → ℝ)) := by
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hn := sq_eq_zero_iff.mp (hzero_n n (Finset.mem_univ n))
      rwa [integral_gaussCubicPoly] at hn
    have hker_top : ⊤ ≤ LinearMap.ker res := hspan ▸ Submodule.span_le.mpr hrange
    have hev (a₀ a₁ a₂ a₃ : ℝ) :
        c₁ * (a₀ + a₁ * x₁ + a₂ * x₁ ^ 2 + a₃ * x₁ ^ 3) +
          c₂ * (a₀ + a₁ * x₂ + a₂ * x₂ ^ 2 + a₃ * x₂ ^ 3) =
        2 * a₀ + (2 / 3 : ℝ) * a₂ := by
      have h : res ![a₀, a₁, a₂, a₃] = 0 := LinearMap.mem_ker.mp (hker_top trivial)
      simpa only [res, LinearMap.coe_mk, AddHom.coe_mk, dldcGauss2Pred_def, gaussCubicPoly_def,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_eq_zero] using h
    have hm₀ : c₁ + c₂ = 2 := by linear_combination hev 1 0 0 0
    have hm₁ : c₁ * x₁ + c₂ * x₂ = 0 := by linear_combination hev 0 1 0 0
    have hm₂ : c₁ * x₁ ^ 2 + c₂ * x₂ ^ 2 = 2 / 3 := by linear_combination hev 0 0 1 0
    have hm₃ : c₁ * x₁ ^ 3 + c₂ * x₂ ^ 3 = 0 := by linear_combination hev 0 0 0 1
    have hsum_x : x₁ + x₂ = 0 := by
      have hlin : (2 / 3 : ℝ) * (x₁ + x₂) = 0 := by
        linear_combination hm₃ - (x₁ + x₂) * hm₂ + (x₁ * x₂) * hm₁
      linarith
    have hprod_x : x₁ * x₂ = -1 / 3 := by
      have hlin : 2 * (x₁ * x₂) + 2 / 3 = 0 := by
        linear_combination -hm₂ + (x₁ + x₂) * hm₁ - (x₁ * x₂) * hm₀
      linarith
    have hx₁_neg : x₁ = -x₂ := by linarith
    have hx₂_sq : x₂ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
      rw [show x₂ ^ 2 = 1 / 3 by nlinarith [hx₁_neg, hprod_x], div_pow, one_pow, hs3_sq]
    have hx₂_eq : x₂ = 1 / Real.sqrt 3 := (sq_eq_sq₀ (by linarith) (by positivity)).mp hx₂_sq
    have hx₁_eq : x₁ = -1 / Real.sqrt 3 := by rw [hx₁_neg, hx₂_eq]; ring
    have hx₂_ne : x₂ ≠ 0 := by rw [hx₂_eq]; positivity
    have hc_diff : (c₂ - c₁) * x₂ = 0 := by linear_combination hm₁ - c₁ * hsum_x
    have hc_eq : c₂ - c₁ = 0 := (mul_eq_zero.mp hc_diff).resolve_right hx₂_ne
    exact ⟨hx₁_eq, hx₂_eq, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rw [dldcGauss2MSE_def]
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
    have hterm : ∀ a : Fin 4 → ℝ,
        dldcGauss2Pred (-1 / Real.sqrt 3) (1 / Real.sqrt 3) 1 1 a -
          (∫ x in (-1 : ℝ)..1, gaussCubicPoly a x) = 0 := fun a ↦ by
      have halg : dldcGauss2Pred (-1 / Real.sqrt 3) (1 / Real.sqrt 3) 1 1 a -
          (2 * a 0 + (2 / 3 : ℝ) * a 2) = 2 * a 2 * ((1 / Real.sqrt 3) ^ 2 - 1 / 3) := by
        rw [dldcGauss2Pred_def, gaussCubicPoly_def, gaussCubicPoly_def]; ring
      rw [integral_gaussCubicPoly, halg, hsq]; ring
    simp_rw [hterm]; simp

end DLDCCubicTraining

/-! ### Explicit 2-Point, 3-Point, and 4-Point Gauss–Legendre Rules on `[-1, 1]` -/

section ExplicitGaussLegendre2

/-- Explicit 2-point Gauss–Legendre nodes `![-1 / √3, 1 / √3]` on `[-1, 1]`. -/
noncomputable def gaussLegendre2Nodes : Fin 2 → ℝ := ![-1 / Real.sqrt 3, 1 / Real.sqrt 3]
lemma gaussLegendre2Nodes_def :
    gaussLegendre2Nodes = ![-1 / Real.sqrt 3, 1 / Real.sqrt 3] := by rfl

/-- Explicit 2-point Gauss–Legendre weights `![1, 1]` on `[-1, 1]`. -/
def gaussLegendre2Weights : Fin 2 → ℝ := ![1, 1]
lemma gaussLegendre2Weights_def : gaussLegendre2Weights = ![1, 1] := by rfl

/-- Quadrature sum of the explicit 2-point Gauss–Legendre rule on `[-1, 1]`. -/
noncomputable def gaussLegendre2Eval (g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin 2, gaussLegendre2Weights j * g (gaussLegendre2Nodes j)
lemma gaussLegendre2Eval_def (g : ℝ → ℝ) :
    gaussLegendre2Eval g = ∑ j : Fin 2, gaussLegendre2Weights j * g (gaussLegendre2Nodes j) := by
      rfl

/-- `gaussLegendreSymNodes 1` coincides with `gaussLegendre2Nodes`. -/
@[simp, grind =] theorem gaussLegendreSymNodes_one_eq :
    gaussLegendreSymNodes 1 = gaussLegendre2Nodes := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  ext j; fin_cases j
  · simp only [gaussLegendreSymNodes_def, gaussLegendre2Nodes_def, Fin.zero_eta, Fin.isValue,
      Quadrature.gaussLegendreUnitNodes_one_zero, Matrix.cons_val_zero]
    field_simp [hs3.ne']; ring
  · simp only [gaussLegendreSymNodes_def, gaussLegendre2Nodes_def, Fin.mk_one, Fin.isValue,
      Quadrature.gaussLegendreUnitNodes_one_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hs3.ne']; ring

/-- `gaussLegendreSymWeights 1` coincides with `gaussLegendre2Weights`. -/
@[simp, grind =] theorem gaussLegendreSymWeights_one_eq :
    gaussLegendreSymWeights 1 = gaussLegendre2Weights :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by rw [gaussLegendreSymWeights_def, Quadrature.gaussLegendreUnitRule_one_weights_zero,
          gaussLegendre2Weights_def]; norm_num,
     by rw [gaussLegendreSymWeights_def, Quadrature.gaussLegendreUnitRule_one_weights_one,
          gaussLegendre2Weights_def]; norm_num⟩

@[simp, grind =] theorem gaussLegendreSymEval_one_eq (g : ℝ → ℝ) :
    gaussLegendreSymEval 1 g = gaussLegendre2Eval g := by
  simp [gaussLegendreSymEval_def, gaussLegendre2Eval_def]

/-- `gaussLegendre2Nodes` is strictly increasing. -/
theorem strictMono_gaussLegendre2Nodes : StrictMono gaussLegendre2Nodes :=
  gaussLegendreSymNodes_one_eq ▸ strictMono_gaussLegendreSymNodes 1

/-- Every node of `gaussLegendre2Nodes` lies in `(-1, 1)`. -/
theorem gaussLegendre2Nodes_mem_Ioo (j : Fin 2) : gaussLegendre2Nodes j ∈ Set.Ioo (-1 : ℝ) 1 :=
  gaussLegendreSymNodes_one_eq ▸ gaussLegendreSymNodes_mem_Ioo 1 j

/-- Every weight of `gaussLegendre2Weights` is strictly positive. -/
theorem gaussLegendre2Weights_pos (j : Fin 2) : 0 < gaussLegendre2Weights j := by
  fin_cases j <;> norm_num [gaussLegendre2Weights_def]

/-- The weights of `gaussLegendre2Weights` sum to `2`. -/
theorem sum_gaussLegendre2Weights :
    (∑ j : Fin 2, gaussLegendre2Weights j) = 2 := by
  norm_num [gaussLegendre2Weights_def, Fin.sum_univ_two]

/-- The explicit 2-point Gauss–Legendre rule integrates every polynomial of degree at most `3`
exactly over `[-1, 1]`. -/
theorem integral_poly_eq_gaussLegendre2Eval {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    (∫ x in (-1 : ℝ)..1, p.eval x) = gaussLegendre2Eval (fun x ↦ p.eval x) := by
  rw [← gaussLegendreSymEval_one_eq]; exact integral_poly_eq_gaussLegendreSymEval 1 hp

/-- Sharpness of degree-`3` exactness for the 2-point Gauss–Legendre rule: on `x ^ 4`, the exact
integral `2 / 5` differs from the 2-point Gauss–Legendre evaluation `2 / 9`. -/
theorem integral_pow_four_ne_gaussLegendre2Eval :
    (∫ x in (-1 : ℝ)..1, x ^ 4) = 2 / 5 ∧ gaussLegendre2Eval (fun x ↦ x ^ 4) = 2 / 9 ∧
      (∫ x in (-1 : ℝ)..1, x ^ 4) ≠ gaussLegendre2Eval (fun x ↦ x ^ 4) := by
  have hint : (∫ x in (-1 : ℝ)..1, x ^ 4) = 2 / 5 := by rw [integral_sym_pow 4]; norm_num
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have heval : gaussLegendre2Eval (fun x ↦ x ^ 4) = 2 / 9 := by
    simp only [gaussLegendre2Eval_def, gaussLegendre2Weights_def, gaussLegendre2Nodes_def,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    rw [show (-1 / Real.sqrt 3) ^ 4 + (1 / Real.sqrt 3) ^ 4 = 2 / (Real.sqrt 3 ^ 2) ^ 2 by
      field_simp [hs3_pos.ne']; ring, hs3_sq]
    norm_num
  exact ⟨hint, heval, by rw [hint, heval]; norm_num⟩

end ExplicitGaussLegendre2

private lemma gaussLegendreSymWeights_eq_of_nodes_eq {M : ℕ}
    {nodes weights : Fin (M + 1) → ℝ} (hnodes : gaussLegendreSymNodes M = nodes)
    (hexact : ∀ p : ℝ[X], p.natDegree ≤ M →
      (∫ x in (-1 : ℝ)..1, p.eval x) = ∑ j : Fin (M + 1), weights j * p.eval (nodes j)) :
    gaussLegendreSymWeights M = weights := by
  have hinj : Function.Injective nodes := hnodes ▸ (strictMono_gaussLegendreSymNodes M).injective
  ext i
  let p : ℝ[X] := Lagrange.basis Finset.univ nodes i
  have hdeg : p.natDegree ≤ M := by
    rw [Lagrange.natDegree_basis hinj.injOn (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have h1 := integral_poly_eq_gaussLegendreSymEval M (hdeg.trans (by omega))
  have h2 := hexact p hdeg
  rw [gaussLegendreSymEval_def, hnodes] at h1
  have hsum : ∀ w : Fin (M + 1) → ℝ,
      (∑ j : Fin (M + 1), w j * p.eval (nodes j)) = w i := fun w ↦ by
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i), mul_one]
    · intro j _ hji
      rw [Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [← hsum (gaussLegendreSymWeights M), ← hsum weights, ← h1, h2]

private lemma shiftedLegendreReal_three_eval (x : ℝ) :
    (Quadrature.shiftedLegendreReal 3).eval ((x + 1) / 2) = -(1 / 2) * x * (5 * x ^ 2 - 3) := by
  have hc43 : Nat.choose 4 3 = 4 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc63 : Nat.choose 6 3 = 20 := by decide
  simp only [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hc43, hc53, hc63]
  ring

private lemma shiftedLegendreReal_four_eval (x : ℝ) :
    (Quadrature.shiftedLegendreReal 4).eval ((x + 1) / 2) =
      (1 / 8) * (35 * x ^ 4 - 30 * x ^ 2 + 3) := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc54 : Nat.choose 5 4 = 5 := by decide
  have hc64 : Nat.choose 6 4 = 15 := by decide
  have hc74 : Nat.choose 7 4 = 35 := by decide
  have hc84 : Nat.choose 8 4 = 70 := by decide
  simp only [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hc42, hc54, hc64, hc74, hc84]
  ring

section ExplicitGaussLegendre3

/-- Explicit 3-point Gauss–Legendre nodes `![-√(3/5), 0, √(3/5)]` on `[-1, 1]`. -/
noncomputable def gaussLegendre3Nodes : Fin 3 → ℝ := ![-Real.sqrt (3 / 5), 0, Real.sqrt (3 / 5)]
lemma gaussLegendre3Nodes_def :
    gaussLegendre3Nodes = ![-Real.sqrt (3 / 5), 0, Real.sqrt (3 / 5)] := by rfl

/-- Explicit 3-point Gauss–Legendre weights `![5 / 9, 8 / 9, 5 / 9]` on `[-1, 1]`. -/
noncomputable def gaussLegendre3Weights : Fin 3 → ℝ := ![5 / 9, 8 / 9, 5 / 9]
lemma gaussLegendre3Weights_def : gaussLegendre3Weights = ![5 / 9, 8 / 9, 5 / 9] := by rfl

/-- Quadrature sum of the explicit 3-point Gauss–Legendre rule on `[-1, 1]`. -/
noncomputable def gaussLegendre3Eval (g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin 3, gaussLegendre3Weights j * g (gaussLegendre3Nodes j)
lemma gaussLegendre3Eval_def (g : ℝ → ℝ) :
    gaussLegendre3Eval g = ∑ j : Fin 3, gaussLegendre3Weights j * g (gaussLegendre3Nodes j) := by
      rfl

/-- `gaussLegendre3Nodes` is strictly increasing on `Fin 3`. -/
theorem strictMono_gaussLegendre3Nodes : StrictMono gaussLegendre3Nodes := by
  have hs : (0 : ℝ) < Real.sqrt (3 / 5) := Real.sqrt_pos.mpr (by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [gaussLegendre3Nodes_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hij ⊢ <;>
    first | exact absurd hij (by decide) | linarith

/-- Every node of `gaussLegendre3Nodes` lies strictly inside `(-1, 1)`. -/
theorem gaussLegendre3Nodes_mem_Ioo (j : Fin 3) :
    gaussLegendre3Nodes j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < Real.sqrt (3 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : Real.sqrt (3 / 5) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  fin_cases j <;>
    simp only [gaussLegendre3Nodes_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Set.mem_Ioo] <;>
    constructor <;> linarith

/-- Every weight of `gaussLegendre3Weights` is strictly positive. -/
theorem gaussLegendre3Weights_pos (j : Fin 3) : 0 < gaussLegendre3Weights j := by
  fin_cases j <;> norm_num [gaussLegendre3Weights_def]

/-- The weights of `gaussLegendre3Weights` sum to `2`. -/
@[simp, grind =] theorem sum_gaussLegendre3Weights :
    (∑ j : Fin 3, gaussLegendre3Weights j) = 2 := by
  norm_num [gaussLegendre3Weights_def, Fin.sum_univ_three]

/-- Exactness of the explicit 3-point Gauss–Legendre rule on `[-1, 1]`: every real polynomial `p`
of degree at most `5` is integrated exactly over `[-1, 1]`. -/
theorem integral_poly_eq_gaussLegendre3Eval {p : ℝ[X]} (hp : p.natDegree ≤ 5) :
    (∫ x in (-1 : ℝ)..1, p.eval x) = gaussLegendre3Eval (fun x ↦ p.eval x) := by
  rw [gaussLegendre3Eval_def]
  refine integral_poly_sym_eq_of_pow gaussLegendre3Nodes gaussLegendre3Weights (fun k hk ↦ ?_) hp
  rw [integral_sym_pow k, gaussLegendre3Nodes_def, gaussLegendre3Weights_def]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  set s : ℝ := Real.sqrt (3 / 5)
  have hs_sq : s ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  interval_cases k
  · norm_num
  · norm_num
  · rw [show 5 / 9 * (-s) ^ 2 + 8 / 9 * (0 : ℝ) ^ 2 + 5 / 9 * s ^ 2 = 10 / 9 * s ^ 2 by ring,
      hs_sq]
    norm_num
  · norm_num; ring
  · rw [show 5 / 9 * (-s) ^ 4 + 8 / 9 * (0 : ℝ) ^ 4 + 5 / 9 * s ^ 4 = 10 / 9 * (s ^ 2) ^ 2 by ring,
      hs_sq]
    norm_num
  · norm_num; ring

/-- `gaussLegendreSymNodes 2` coincides with `gaussLegendre3Nodes`. -/
@[simp, grind =] theorem gaussLegendreSymNodes_two_eq :
    gaussLegendreSymNodes 2 = gaussLegendre3Nodes := by
  have hs_sq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hunit : (fun j : Fin 3 ↦ (gaussLegendre3Nodes j + 1) / 2) =
      Quadrature.gaussLegendreUnitNodes 2 := by
    refine Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots ?_ fun j ↦ ?_
    · intro i j hij; linarith [strictMono_gaussLegendre3Nodes hij]
    · rw [shiftedLegendreReal_three_eval]
      fin_cases j <;>
        simp only [gaussLegendre3Nodes_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
      · rw [neg_sq, hs_sq]; ring
      · norm_num
      · rw [hs_sq]; ring
  ext j
  rw [gaussLegendreSymNodes_def, ← hunit]
  ring

/-- `gaussLegendreSymWeights 2` coincides with `gaussLegendre3Weights`. -/
@[simp, grind =] theorem gaussLegendreSymWeights_two_eq :
    gaussLegendreSymWeights 2 = gaussLegendre3Weights :=
  gaussLegendreSymWeights_eq_of_nodes_eq gaussLegendreSymNodes_two_eq fun p hp ↦
    integral_poly_eq_gaussLegendre3Eval (hp.trans (by omega))

/-- `gaussLegendreSymEval 2` coincides with `gaussLegendre3Eval` on every function `g : ℝ → ℝ`. -/
@[simp, grind =] theorem gaussLegendreSymEval_two_eq (g : ℝ → ℝ) :
    gaussLegendreSymEval 2 g = gaussLegendre3Eval g := by
  simp [gaussLegendreSymEval_def, gaussLegendre3Eval_def]

end ExplicitGaussLegendre3

section ExplicitGaussLegendre4

/-- Explicit 4-point Gauss–Legendre nodes
`![-√((3 + 2√(6/5))/7), -√((3 - 2√(6/5))/7), √((3 - 2√(6/5))/7), √((3 + 2√(6/5))/7)]` on
`[-1, 1]`. -/
noncomputable def gaussLegendre4Nodes : Fin 4 → ℝ :=
  ![-Real.sqrt ((3 + 2 * Real.sqrt (6 / 5)) / 7), -Real.sqrt ((3 - 2 * Real.sqrt (6 / 5)) / 7),
    Real.sqrt ((3 - 2 * Real.sqrt (6 / 5)) / 7), Real.sqrt ((3 + 2 * Real.sqrt (6 / 5)) / 7)]
lemma gaussLegendre4Nodes_def :
    gaussLegendre4Nodes =
      ![-Real.sqrt ((3 + 2 * Real.sqrt (6 / 5)) / 7), -Real.sqrt ((3 - 2 * Real.sqrt (6 / 5)) / 7),
        Real.sqrt ((3 - 2 * Real.sqrt (6 / 5)) / 7),
        Real.sqrt ((3 + 2 * Real.sqrt (6 / 5)) / 7)] := by rfl

/-- Explicit 4-point Gauss–Legendre weights
`![(18 - √30) / 36, (18 + √30) / 36, (18 + √30) / 36, (18 - √30) / 36]` on `[-1, 1]`. -/
noncomputable def gaussLegendre4Weights : Fin 4 → ℝ :=
  ![(18 - Real.sqrt 30) / 36, (18 + Real.sqrt 30) / 36,
    (18 + Real.sqrt 30) / 36, (18 - Real.sqrt 30) / 36]
lemma gaussLegendre4Weights_def :
    gaussLegendre4Weights =
      ![(18 - Real.sqrt 30) / 36, (18 + Real.sqrt 30) / 36,
        (18 + Real.sqrt 30) / 36, (18 - Real.sqrt 30) / 36] := by rfl

/-- Quadrature sum of the explicit 4-point Gauss–Legendre rule on `[-1, 1]`. -/
noncomputable def gaussLegendre4Eval (g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin 4, gaussLegendre4Weights j * g (gaussLegendre4Nodes j)
lemma gaussLegendre4Eval_def (g : ℝ → ℝ) :
    gaussLegendre4Eval g = ∑ j : Fin 4, gaussLegendre4Weights j * g (gaussLegendre4Nodes j) := by
      rfl

private lemma gaussLegendre4_node_bounds :
    0 < Real.sqrt ((3 - 2 * Real.sqrt (6 / 5)) / 7) ∧
      Real.sqrt ((3 - 2 * Real.sqrt (6 / 5)) / 7) < Real.sqrt ((3 + 2 * Real.sqrt (6 / 5)) / 7) ∧
      Real.sqrt ((3 + 2 * Real.sqrt (6 / 5)) / 7) < 1 := by
  have hq_pos : (0 : ℝ) < Real.sqrt (6 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hq_lt : Real.sqrt (6 / 5) < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_inner_pos : 0 < (3 - 2 * Real.sqrt (6 / 5)) / 7 := by linarith
  refine ⟨Real.sqrt_pos.mpr h_inner_pos, Real.sqrt_lt_sqrt h_inner_pos.le (by linarith), ?_⟩
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- `gaussLegendre4Nodes` is strictly increasing on `Fin 4`. -/
theorem strictMono_gaussLegendre4Nodes : StrictMono gaussLegendre4Nodes := by
  obtain ⟨hpos, hlt, _⟩ := gaussLegendre4_node_bounds
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [gaussLegendre4Nodes_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hij ⊢ <;>
    first | exact absurd hij (by decide) | linarith

/-- Every node of `gaussLegendre4Nodes` lies strictly inside `(-1, 1)`. -/
theorem gaussLegendre4Nodes_mem_Ioo (j : Fin 4) :
    gaussLegendre4Nodes j ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨hpos, hlt, hlt1⟩ := gaussLegendre4_node_bounds
  fin_cases j <;>
    simp only [gaussLegendre4Nodes_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Set.mem_Ioo] <;>
    constructor <;> linarith

/-- Every weight of `gaussLegendre4Weights` is strictly positive. -/
theorem gaussLegendre4Weights_pos (j : Fin 4) : 0 < gaussLegendre4Weights j := by
  have hs_pos : (0 : ℝ) < Real.sqrt 30 := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : Real.sqrt 30 < 18 := by
    rw [show (18 : ℝ) = Real.sqrt (18 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  fin_cases j <;>
    simp only [gaussLegendre4Weights_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;>
    linarith

/-- The weights of `gaussLegendre4Weights` sum to `2`. -/
@[simp, grind =] theorem sum_gaussLegendre4Weights :
    (∑ j : Fin 4, gaussLegendre4Weights j) = 2 := by
  simp only [gaussLegendre4Weights_def, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Exactness of the explicit 4-point Gauss–Legendre rule on `[-1, 1]`: every real polynomial `p`
of degree at most `7` is integrated exactly over `[-1, 1]`. -/
theorem integral_poly_eq_gaussLegendre4Eval {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    (∫ x in (-1 : ℝ)..1, p.eval x) = gaussLegendre4Eval (fun x ↦ p.eval x) := by
  rw [gaussLegendre4Eval_def]
  refine integral_poly_sym_eq_of_pow gaussLegendre4Nodes gaussLegendre4Weights (fun k hk ↦ ?_) hp
  obtain ⟨hrm_pos, _, _⟩ := gaussLegendre4_node_bounds
  have hs30 : Real.sqrt 30 = 5 * Real.sqrt (6 / 5) := by
    rw [show (30 : ℝ) = 25 * (6 / 5) by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [integral_sym_pow k, gaussLegendre4Nodes_def, gaussLegendre4Weights_def]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hs30]
  set q : ℝ := Real.sqrt (6 / 5)
  set rm : ℝ := Real.sqrt ((3 - 2 * q) / 7)
  set rp : ℝ := Real.sqrt ((3 + 2 * q) / 7)
  have hq_sq : q ^ 2 = 6 / 5 := Real.sq_sqrt (by norm_num)
  have hrm_sq : rm ^ 2 = (3 - 2 * q) / 7 :=
    Real.sq_sqrt (by linarith [Real.sqrt_pos.mp hrm_pos])
  have hrp_sq : rp ^ 2 = (3 + 2 * q) / 7 :=
    Real.sq_sqrt (by have hq0 : 0 ≤ q := Real.sqrt_nonneg _; positivity)
  interval_cases k
  · norm_num; ring
  · norm_num
  · calc (1 - (-1 : ℝ) ^ (2 + 1)) / ((2 : ℕ) + 1) = 2 / 3 := by norm_num
      _ = (54 - 10 * q ^ 2) / 63 := by rw [hq_sq]; norm_num
      _ = 2 * ((18 - 5 * q) / 36 * rp ^ 2 + (18 + 5 * q) / 36 * rm ^ 2) := by
          rw [hrp_sq, hrm_sq]; ring
      _ = _ := by ring
  · norm_num; ring
  · calc (1 - (-1 : ℝ) ^ (4 + 1)) / ((4 : ℕ) + 1) = 2 / 5 := by norm_num
      _ = 18 / 49 + q ^ 2 * (4 / 147) := by rw [hq_sq]; norm_num
      _ = 2 * ((18 - 5 * q) / 36 * (rp ^ 2) ^ 2 + (18 + 5 * q) / 36 * (rm ^ 2) ^ 2) := by
          rw [hrp_sq, hrm_sq]; ring
      _ = _ := by ring
  · norm_num; ring
  · calc (1 - (-1 : ℝ) ^ (6 + 1)) / ((6 : ℕ) + 1) = 2 / 7 := by norm_num
      _ = 54 / 343 + q ^ 2 * (6 / 49) + (q ^ 2) ^ 2 * (-40 / 3087) := by rw [hq_sq]; norm_num
      _ = 2 * ((18 - 5 * q) / 36 * (rp ^ 2) ^ 3 + (18 + 5 * q) / 36 * (rm ^ 2) ^ 3) := by
          rw [hrp_sq, hrm_sq]; ring
      _ = _ := by ring
  · norm_num; ring

/-- `gaussLegendreSymNodes 3` coincides with `gaussLegendre4Nodes`. -/
@[simp, grind =] theorem gaussLegendreSymNodes_three_eq :
    gaussLegendreSymNodes 3 = gaussLegendre4Nodes := by
  obtain ⟨hrm_pos, _, _⟩ := gaussLegendre4_node_bounds
  set q : ℝ := Real.sqrt (6 / 5)
  set rm : ℝ := Real.sqrt ((3 - 2 * q) / 7)
  set rp : ℝ := Real.sqrt ((3 + 2 * q) / 7)
  have hq_sq : q ^ 2 = 6 / 5 := Real.sq_sqrt (by norm_num)
  have hrm_sq : rm ^ 2 = (3 - 2 * q) / 7 :=
    Real.sq_sqrt (by linarith [Real.sqrt_pos.mp hrm_pos])
  have hrp_sq : rp ^ 2 = (3 + 2 * q) / 7 :=
    Real.sq_sqrt (by have hq0 : 0 ≤ q := Real.sqrt_nonneg _; positivity)
  have hunit : (fun j : Fin 4 ↦ (gaussLegendre4Nodes j + 1) / 2) =
      Quadrature.gaussLegendreUnitNodes 3 := by
    refine Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots ?_ fun j ↦ ?_
    · intro i j hij; linarith [strictMono_gaussLegendre4Nodes hij]
    · rw [shiftedLegendreReal_four_eval]
      fin_cases j <;>
        simp only [gaussLegendre4Nodes_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · have h : (1 / 8 : ℝ) * (35 * (-rp) ^ 4 - 30 * (-rp) ^ 2 + 3) =
            (1 / 8) * (35 * (rp ^ 2) ^ 2 - 30 * rp ^ 2 + 3) := by ring
        rw [h, hrp_sq]
        have h2 : (1 / 8 : ℝ) * (35 * ((3 + 2 * q) / 7) ^ 2 - 30 * ((3 + 2 * q) / 7) + 3) =
            (1 / 56) * (20 * q ^ 2 - 24) := by ring
        rw [h2, hq_sq]; norm_num
      · have h : (1 / 8 : ℝ) * (35 * (-rm) ^ 4 - 30 * (-rm) ^ 2 + 3) =
            (1 / 8) * (35 * (rm ^ 2) ^ 2 - 30 * rm ^ 2 + 3) := by ring
        rw [h, hrm_sq]
        have h2 : (1 / 8 : ℝ) * (35 * ((3 - 2 * q) / 7) ^ 2 - 30 * ((3 - 2 * q) / 7) + 3) =
            (1 / 56) * (20 * q ^ 2 - 24) := by ring
        rw [h2, hq_sq]; norm_num
      · have h : (1 / 8 : ℝ) * (35 * rm ^ 4 - 30 * rm ^ 2 + 3) =
            (1 / 8) * (35 * (rm ^ 2) ^ 2 - 30 * rm ^ 2 + 3) := by ring
        rw [h, hrm_sq]
        have h2 : (1 / 8 : ℝ) * (35 * ((3 - 2 * q) / 7) ^ 2 - 30 * ((3 - 2 * q) / 7) + 3) =
            (1 / 56) * (20 * q ^ 2 - 24) := by ring
        rw [h2, hq_sq]; norm_num
      · have h : (1 / 8 : ℝ) * (35 * rp ^ 4 - 30 * rp ^ 2 + 3) =
            (1 / 8) * (35 * (rp ^ 2) ^ 2 - 30 * rp ^ 2 + 3) := by ring
        rw [h, hrp_sq]
        have h2 : (1 / 8 : ℝ) * (35 * ((3 + 2 * q) / 7) ^ 2 - 30 * ((3 + 2 * q) / 7) + 3) =
            (1 / 56) * (20 * q ^ 2 - 24) := by ring
        rw [h2, hq_sq]; norm_num
  ext j
  rw [gaussLegendreSymNodes_def, ← hunit]
  ring

/-- `gaussLegendreSymWeights 3` coincides with `gaussLegendre4Weights`. -/
@[simp, grind =] theorem gaussLegendreSymWeights_three_eq :
    gaussLegendreSymWeights 3 = gaussLegendre4Weights :=
  gaussLegendreSymWeights_eq_of_nodes_eq gaussLegendreSymNodes_three_eq fun p hp ↦
    integral_poly_eq_gaussLegendre4Eval (hp.trans (by omega))

/-- `gaussLegendreSymEval 3` coincides with `gaussLegendre4Eval` on every function `g : ℝ → ℝ`. -/
@[simp, grind =] theorem gaussLegendreSymEval_three_eq (g : ℝ → ℝ) :
    gaussLegendreSymEval 3 g = gaussLegendre4Eval g := by
  simp [gaussLegendreSymEval_def, gaussLegendre4Eval_def]

end ExplicitGaussLegendre4

end Papers.arxiv_2211_16610
