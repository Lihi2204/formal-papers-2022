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

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Deep Learning Discrete Differential Calculus

This module formalizes Section 2 (introductory feedforward neural network and empirical loss
formulation) and Section 2.1 ("Differential Calculus") of Sourav Saha, Chanwook Park,
Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, *Deep Learning Discrete Calculus
(DLDC): A Family of Discrete Numerical Methods by Universal Approximation for STEM Education to
Frontier Research*, `arXiv:2211.16610v1` (`DLDC_paper_new.tex`, lines 139–228).

1. **Feedforward DLDC networks and empirical MSE loss**:
   - Single-layer scalar unit `dldcSingleLayer` and canonical `NeuralNetwork.ANN` architecture
     `dldcSingleLayerANN` (`dims = [1, 1]`, `paramCount = 2`, `HasPosDims`), bridged via
     `dldcRealizeOutAct` between linear-output `NeuralNetwork.ANN.realize` and output-activated
     DLDC evaluation.
   - Two-neuron hidden-layer expression `dldcTwoNeuron` and depth-2 `NeuralNetwork.ANN`
     architecture `dldcTwoNeuronANN` (`dims = [1, 2, 1]`, `hiddenLength = 1`, zero output bias).
   - Empirical mean-squared error `empiricalMSE` over `P` sample pairs, defined via canonical
     `Statistics.sampleMSE`, with nonnegativity, symmetry, zero-at-equality, and positive-sample
     exact-zero characterization.

2. **Finite-difference stencils and differential quadrature**:
   - Forward difference `fwdDiffQuot1D` with affine and degree-`≤ 1` polynomial exactness,
     derivative limit along `nhdsWithin x₀ {x₀}ᶜ`, and `C^2` Taylor bound `(M₂ / 2) * h`.
   - Central difference `centralDiffQuot1D` with quadratic and degree-`≤ 2` polynomial exactness
     and `C^3` Taylor bound `(M₃ / 6) * h ^ 2`.
   - Three-point forward difference `threePtFwdDiff1D` with uniform-grid denominator equivalence
     `x₁ - xPrev = x₂ - x₀ = 2 * h`, degree-`≤ 2` polynomial exactness, sharp `C^3` Taylor bound
     `(M₃ / 3) * h ^ 2`, and cubic sharpness witness.
   - Differential quadrature `diffQuadrature`, linear single-layer ANN realization, exactness via
     `NumericalAnalysis.fornbergDiffMatrix` on polynomials of degree `< n`, and specializations
     recovering the forward, central, and three-point forward stencils.

3. **DLDC first-derivative network, affine weight recovery, and sinusoidal training**:
   - Depth-2 architecture `dldcDerivNet` (`dims = [2, 2, 1]`, identity input-to-hidden matrix,
     zero biases, trainable output weights `w₁, w₂`), linear prediction `dldcDerivPred`, and
     sample derivative cost `dldcDerivMSE` bridged to `(dldcDerivNet w₁ w₂).realize id` via
     `dldcDerivMSE_eq_realize`.
   - Unique global zero-loss weight recovery `(w₁, w₂) = (1 / h, -1 / h)` on any non-constant
     affine function over two or more distinct nodes (with non-vacuity witness
     `exists_dldcDerivMSE_affine_zero_witness`), and transfer to `fwdDiffQuot1D`.
   - Unique global zero-loss weight recovery `(w₁, w₂) = (1 / sin h, -cos h / sin h)` when
     trained on `sin` with step `h ∈ (0, π)`, strict discrepancy against `(1 / h, -1 / h)`,
     exact zero-error derivative transfer to `cos`, and small-step asymptotic consistency as
     `h → 0`.

## Main declarations

* `Papers.arxiv_2211_16610.dldcRealizeOutAct`,
  `Papers.arxiv_2211_16610.dldcSingleLayer`,
  `Papers.arxiv_2211_16610.dldcSingleLayerANN`,
  `Papers.arxiv_2211_16610.dldcTwoNeuron`,
  `Papers.arxiv_2211_16610.dldcTwoNeuronANN`,
  `Papers.arxiv_2211_16610.empiricalMSE`,
  `Papers.arxiv_2211_16610.empiricalMSE_eq_sampleMSE`.
* `Papers.arxiv_2211_16610.fwdDiffQuot1D`,
  `Papers.arxiv_2211_16610.tendsto_fwdDiffQuot1D_of_hasDerivAt`,
  `Papers.arxiv_2211_16610.abs_fwdDiffQuot1D_sub_deriv_le`.
* `Papers.arxiv_2211_16610.centralDiffQuot1D`,
  `Papers.arxiv_2211_16610.centralDiffQuot1D_polynomial_of_natDegree_le_two`,
  `Papers.arxiv_2211_16610.abs_centralDiffQuot1D_sub_deriv_le`.
* `Papers.arxiv_2211_16610.threePtFwdDiff1D`,
  `Papers.arxiv_2211_16610.threePtFwdDiff1D_polynomial_of_natDegree_le_two`,
  `Papers.arxiv_2211_16610.abs_threePtFwdDiff1D_sub_deriv_le`.
* `Papers.arxiv_2211_16610.diffQuadrature`,
  `Papers.arxiv_2211_16610.diffQuadrature_fornbergDiffMatrix_polynomial`.
* `Papers.arxiv_2211_16610.dldcDerivNet`,
  `Papers.arxiv_2211_16610.dldcDerivPred`,
  `Papers.arxiv_2211_16610.dldcDerivMSE`,
  `Papers.arxiv_2211_16610.dldcDerivMSE_eq_realize`,
  `Papers.arxiv_2211_16610.dldcDerivMSE_affine_eq_zero_iff`,
  `Papers.arxiv_2211_16610.exists_dldcDerivMSE_affine_zero_witness`,
  `Papers.arxiv_2211_16610.dldcDerivPred_fwdDiff_weights`,
  `Papers.arxiv_2211_16610.dldcDerivMSE_sin_eq_zero_iff`,
  `Papers.arxiv_2211_16610.erratum_dldcDeriv_sin_weights_ne_fwdDiff`,
  `Papers.arxiv_2211_16610.dldcDerivPred_sin_weights_cos`,
  `Papers.arxiv_2211_16610.tendsto_mul_sin_weight_one`,
  `Papers.arxiv_2211_16610.tendsto_mul_sin_weight_two`.

## Source correspondence

From `DLDC_paper_new.tex` (`arXiv:2211.16610v1`, lines 139–228):
* Section 2, Eq.: `dldcSingleLayer`, `dldcSingleLayerANN`,
  `dldcRealizeOutAct_dldcSingleLayerANN`, `realize_id_dldcSingleLayerANN`.
* Section 2, Eq.: `dldcTwoNeuron`, `dldcTwoNeuronANN`,
  `dldcRealizeOutAct_dldcTwoNeuronANN`, `realize_id_dldcTwoNeuronANN`.
* Section 2, empirical MSE loss (line 166): `empiricalMSE`, `empiricalMSE_eq_sampleMSE`,
  `empiricalMSE_nonneg`, `empiricalMSE_comm`, `empiricalMSE_self`, `empiricalMSE_eq_zero_iff`.
* Section 2.1, Eq.: `fwdDiffQuot1D`, `fwdDiffQuot1D_affine`,
  `tendsto_fwdDiffQuot1D_of_hasDerivAt`, `abs_fwdDiffQuot1D_sub_deriv_le`.
* Section 2.1, Eq.: `centralDiffQuot1D`, `centralDiffQuot1D_quadratic`,
  `centralDiffQuot1D_polynomial_of_natDegree_le_two`, `abs_centralDiffQuot1D_sub_deriv_le`.
* Section 2.1, Eq.: `threePtFwdDiff1D`, `threePtFwdDiff1D_uniform_denom`,
  `threePtFwdDiff1D_polynomial_of_natDegree_le_two`, `abs_threePtFwdDiff1D_sub_deriv_le`.
* Section 2.1, Eq.: `diffQuadrature`,
  `diffQuadrature_fornbergDiffMatrix_polynomial`, `fwdDiffQuot1D_eq_diffQuadrature`,
  `centralDiffQuot1D_eq_diffQuadrature`, `threePtFwdDiff1D_eq_diffQuadrature`.
* Section 2.1, Figure 2(b), Eq., and Figure 4(a–d): `dldcDerivNet`, `dldcDerivPred`, `dldcDerivMSE`,
  `dldcDerivMSE_eq_realize`, `dldcDerivMSE_affine_eq_zero_iff`,
  `exists_dldcDerivMSE_affine_zero_witness`, `dldcDerivPred_fwdDiff_weights`,
  `dldcDerivMSE_sin_eq_zero_iff`, `dldcDerivPred_sin_weights_cos`,
  `tendsto_mul_sin_weight_one`, `tendsto_mul_sin_weight_two`.

## Formalization notes

* Section 2.1, lines 219–221 and Figure 4(a): line 219 states that
  after minimizing the empirical derivative MSE, the trainable weights become
  the forward-difference weights `w₁ = 1 / h` and `w₂ = -1 / h` (with a minor index swap
  writing $W_{2,3}^{2,1}$ in place of $W_{2,1}^{2,3}$), and line 221 applies this workflow by
  training on $\sin$ over $[0, 2\pi]$ and evaluating on $\cos$. While training on any
  non-constant affine polynomial over two or more distinct nodes uniquely yields
  `(1 / h, -1 / h)` (`dldcDerivMSE_affine_eq_zero_iff`), training on `f = sin` with step
  `h ∈ (0, π)` uniquely achieves exact zero MSE at `(1 / sin h, -cos h / sin h)`
  (`dldcDerivMSE_sin_eq_zero_iff`), which strictly differ from `(1 / h, -1 / h)` for every
  `h ∈ (0, π)` while giving strictly positive MSE at `(1 / h, -1 / h)`
  (`erratum_dldcDeriv_sin_weights_ne_fwdDiff`). The sine-trained weights differentiate `cos`
  with identically zero discretization error whenever `sin h ≠ 0`
  (`dldcDerivPred_sin_weights_cos`) and converge asymptotically to `(1 / h, -1 / h)` as `h → 0`
  (`tendsto_mul_sin_weight_one`, `tendsto_mul_sin_weight_two`).
* Section 2.1, Eq.: the denominator `x_{j+1} - x_{j-1}` equals `x_{j+2} - x_j = 2h`
  on a uniform grid of step `h` (`threePtFwdDiff1D_uniform_denom`), under which the stencil is
  second-order accurate.
-/

public section

namespace Papers.arxiv_2211_16610

open scoped Polynomial
open NumericalAnalysis PaperLib

/-! ### 1. Feedforward DLDC Networks and Empirical Mean-Squared Error -/

section FeedforwardAndMSE

/-- Output-activated feedforward network evaluation applying `act` coordinatewise to `Φ.realize`. -/
def dldcRealizeOutAct (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  NeuralNetwork.multidimAct act (Φ.realize act x)

theorem dldcRealizeOutAct_def (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    dldcRealizeOutAct Φ act x = NeuralNetwork.multidimAct act (Φ.realize act x) := by rfl

@[simp, grind =]
theorem dldcRealizeOutAct_apply (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    dldcRealizeOutAct Φ act x i = act (Φ.realize act x i) := by rfl

@[simp, grind =]
theorem dldcRealizeOutAct_id (Φ : NeuralNetwork.ANN) (x : Fin Φ.inDim → ℝ) :
    dldcRealizeOutAct Φ id x = Φ.realize id x := by simp [dldcRealizeOutAct_def]

/-- Scalar single-neuron activated affine map `x ↦ act (w * x + b)`. -/
def dldcSingleLayer (act : ℝ → ℝ) (w b x : ℝ) : ℝ := act (w * x + b)

theorem dldcSingleLayer_def (act : ℝ → ℝ) (w b x : ℝ) :
    dldcSingleLayer act w b x = act (w * x + b) := by rfl

@[simp, grind =]
theorem dldcSingleLayer_id (w b x : ℝ) : dldcSingleLayer id w b x = w * x + b := by rfl

@[simp, grind =]
theorem dldcSingleLayer_zero_bias (act : ℝ → ℝ) (w x : ℝ) :
    dldcSingleLayer act w 0 x = act (w * x) := by simp [dldcSingleLayer_def]

/-- Canonical single-layer `1 → 1` feedforward network with scalar weight `w` and bias `b`. -/
@[expose] def dldcSingleLayerANN (w b : ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.single (⟨Matrix.of fun _ _ ↦ w, fun _ ↦ b⟩ : NeuralNetwork.AffineLayer 1 1)

theorem dldcSingleLayerANN_def (w b : ℝ) :
    dldcSingleLayerANN w b =
      NeuralNetwork.ANN.single
        (⟨Matrix.of fun _ _ ↦ w, fun _ ↦ b⟩ : NeuralNetwork.AffineLayer 1 1) := rfl

@[simp, grind =]
theorem inDim_dldcSingleLayerANN (w b : ℝ) : (dldcSingleLayerANN w b).inDim = 1 := rfl

@[simp, grind =]
theorem outDim_dldcSingleLayerANN (w b : ℝ) : (dldcSingleLayerANN w b).outDim = 1 := rfl

@[simp, grind =]
theorem dims_dldcSingleLayerANN (w b : ℝ) : (dldcSingleLayerANN w b).dims = [1, 1] := by
  simp [dldcSingleLayerANN_def]

/-- The single-layer scalar network `dldcSingleLayerANN w b` has strictly positive dimensions. -/
theorem hasPosDims_dldcSingleLayerANN (w b : ℝ) : (dldcSingleLayerANN w b).HasPosDims := by
  simp [dldcSingleLayerANN_def]

/-- The single-layer scalar network `dldcSingleLayerANN w b` has `2` scalar parameters. -/
@[simp, grind =]
theorem paramCount_dldcSingleLayerANN (w b : ℝ) :
    (dldcSingleLayerANN w b).paramCount = 2 := by simp [dldcSingleLayerANN_def]

/-- Pre-activation output of `dldcSingleLayerANN w b` at input `![x]` equals `w * x + b`. -/
@[simp, grind =]
theorem realize_dldcSingleLayerANN (act : ℝ → ℝ) (w b x : ℝ) :
    (dldcSingleLayerANN w b).realize act ![x] (0 : Fin 1) = w * x + b := by
  simp [dldcSingleLayerANN_def, Matrix.mulVec, dotProduct]

/-- Output-activated evaluation of `dldcSingleLayerANN w b` recovers `dldcSingleLayer act w b x`. -/
theorem dldcRealizeOutAct_dldcSingleLayerANN (act : ℝ → ℝ) (w b x : ℝ) :
    dldcRealizeOutAct (dldcSingleLayerANN w b) act ![x] (0 : Fin 1) =
      dldcSingleLayer act w b x := by
  change act ((dldcSingleLayerANN w b).realize act ![x] (0 : Fin 1)) = act (w * x + b)
  rw [realize_dldcSingleLayerANN]

/-- Under identity activation, `(dldcSingleLayerANN w b).realize id ![x] 0` equals
`dldcSingleLayer id w b x`. -/
theorem realize_id_dldcSingleLayerANN (w b x : ℝ) :
    (dldcSingleLayerANN w b).realize id ![x] (0 : Fin 1) = dldcSingleLayer id w b x := by simp

/-- Scalar output of a 1-input, 2-hidden-neuron, 1-output feedforward network with hidden weights
`w11_12, w12_12`, hidden biases `b1_2, b2_2`, output weights `w11_23, w21_23`, zero output bias,
and activation `act` applied at both hidden and output layers. -/
def dldcTwoNeuron (act : ℝ → ℝ) (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x : ℝ) : ℝ :=
  act (w11_23 * act (w11_12 * x + b1_2) + w21_23 * act (w12_12 * x + b2_2))

theorem dldcTwoNeuron_def (act : ℝ → ℝ) (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x : ℝ) :
    dldcTwoNeuron act w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x =
      act (w11_23 * act (w11_12 * x + b1_2) + w21_23 * act (w12_12 * x + b2_2)) := by rfl

@[simp, grind =]
theorem dldcTwoNeuron_id (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x : ℝ) :
    dldcTwoNeuron id w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x =
      w11_23 * (w11_12 * x + b1_2) + w21_23 * (w12_12 * x + b2_2) := by rfl

/-- Canonical depth-2 `NeuralNetwork.ANN` with dimension tuple `[1, 2, 1]`, hidden weights
`w11_12, w12_12`, hidden biases `b1_2, b2_2`, output weights `w11_23, w21_23`, and zero output
bias. -/
@[expose] def dldcTwoNeuronANN (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 : ℝ) : NeuralNetwork.ANN where
  inDim := 1
  outDim := 1
  chain :=
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun i _ ↦ ![w11_12, w12_12] i, ![b1_2, b2_2]⟩
      (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ j ↦ ![w11_23, w21_23] j, 0⟩)

theorem dldcTwoNeuronANN_def (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 : ℝ) :
    dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 =
      ⟨1, 1,
        NeuralNetwork.ANNChain.cons
          ⟨Matrix.of fun i _ ↦ ![w11_12, w12_12] i, ![b1_2, b2_2]⟩
          (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ j ↦ ![w11_23, w21_23] j, 0⟩)⟩ := rfl

@[simp, grind =]
theorem dims_dldcTwoNeuronANN (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 : ℝ) :
    (dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23).dims = [1, 2, 1] := by
  simp [dldcTwoNeuronANN_def]

@[simp, grind =]
theorem hiddenLength_dldcTwoNeuronANN (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 : ℝ) :
    (dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23).hiddenLength = 1 := by
  simp [dldcTwoNeuronANN_def]

/-- The two-neuron network `dldcTwoNeuronANN` has strictly positive layer dimensions `[1, 2, 1]`. -/
theorem hasPosDims_dldcTwoNeuronANN (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 : ℝ) :
    (dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23).HasPosDims := by
  simp [dldcTwoNeuronANN_def]

/-- Linear-output realization of `dldcTwoNeuronANN` evaluates the weighted combination of the two
activated hidden neurons. -/
@[simp, grind =]
theorem realize_dldcTwoNeuronANN (act : ℝ → ℝ)
    (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x : ℝ) :
    (dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23).realize act ![x] (0 : Fin 1) =
      w11_23 * act (w11_12 * x + b1_2) + w21_23 * act (w12_12 * x + b2_2) := by
  simp [dldcTwoNeuronANN_def, Matrix.mulVec, dotProduct]

/-- Output-activated realization of `dldcTwoNeuronANN` agrees identically with `dldcTwoNeuron`. -/
theorem dldcRealizeOutAct_dldcTwoNeuronANN (act : ℝ → ℝ)
    (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x : ℝ) :
    dldcRealizeOutAct (dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23)
      act ![x] (0 : Fin 1) = dldcTwoNeuron act w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x := by
  change act ((dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23).realize act ![x]
    (0 : Fin 1)) = act (w11_23 * act (w11_12 * x + b1_2) + w21_23 * act (w12_12 * x + b2_2))
  rw [realize_dldcTwoNeuronANN]

/-- Under identity activation, `(dldcTwoNeuronANN ...).realize id ![x] 0` equals
`dldcTwoNeuron id ... x`. -/
theorem realize_id_dldcTwoNeuronANN (w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x : ℝ) :
    (dldcTwoNeuronANN w11_12 w12_12 b1_2 b2_2 w11_23 w21_23).realize id ![x] (0 : Fin 1) =
      dldcTwoNeuron id w11_12 w12_12 b1_2 b2_2 w11_23 w21_23 x := by simp

/-- Empirical mean-squared error `(1 / P) * ∑ n : Fin P, (y n - yStar n) ^ 2` between predicted
values `y` and target values `yStar` across `P` samples, defined via `Statistics.sampleMSE`. -/
noncomputable def empiricalMSE (P : ℕ) (y yStar : Fin P → ℝ) : ℝ :=
  Statistics.sampleMSE Finset.univ y yStar

/-- `empiricalMSE` is `Statistics.sampleMSE` over `Finset.univ : Finset (Fin P)`. -/
theorem empiricalMSE_eq_sampleMSE (P : ℕ) (y yStar : Fin P → ℝ) :
    empiricalMSE P y yStar = Statistics.sampleMSE Finset.univ y yStar := by rfl

theorem empiricalMSE_def (P : ℕ) (y yStar : Fin P → ℝ) :
    empiricalMSE P y yStar = (1 / (P : ℝ)) * ∑ n : Fin P, (y n - yStar n) ^ 2 := by
  rw [empiricalMSE_eq_sampleMSE, Statistics.sampleMSE_def]
  simp [div_eq_mul_inv, mul_comm]

@[simp, grind =]
theorem empiricalMSE_zero (y yStar : Fin 0 → ℝ) : empiricalMSE 0 y yStar = 0 := by
  simp [empiricalMSE_def]

@[simp, grind =]
theorem empiricalMSE_self (P : ℕ) (y : Fin P → ℝ) : empiricalMSE P y y = 0 :=
  Statistics.sampleMSE_self Finset.univ y

/-- The empirical mean-squared error is always nonnegative. -/
theorem empiricalMSE_nonneg (P : ℕ) (y yStar : Fin P → ℝ) :
    0 ≤ empiricalMSE P y yStar :=
  Statistics.sampleMSE_nonneg Finset.univ y yStar

/-- Symmetry of empirical mean-squared error in its prediction and target vectors. -/
theorem empiricalMSE_comm (P : ℕ) (y yStar : Fin P → ℝ) :
    empiricalMSE P y yStar = empiricalMSE P yStar y :=
  Statistics.sampleMSE_symm Finset.univ y yStar

/-- For `0 < P`, `empiricalMSE P y yStar = 0` iff `y = yStar`. -/
theorem empiricalMSE_eq_zero_iff {P : ℕ} (hP : 0 < P) (y yStar : Fin P → ℝ) :
    empiricalMSE P y yStar = 0 ↔ y = yStar := by
  have hne : (Finset.univ : Finset (Fin P)).Nonempty := ⟨⟨0, hP⟩, Finset.mem_univ _⟩
  rw [empiricalMSE_eq_sampleMSE, Statistics.sampleMSE_eq_zero_iff hne, funext_iff]
  simp

/-- For `0 < P`, `0 < empiricalMSE P y yStar` iff `y ≠ yStar`. -/
theorem empiricalMSE_pos_iff {P : ℕ} (hP : 0 < P) (y yStar : Fin P → ℝ) :
    0 < empiricalMSE P y yStar ↔ y ≠ yStar := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, empiricalMSE_eq_zero_iff hP]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨empiricalMSE_nonneg P y yStar, h⟩⟩

end FeedforwardAndMSE

/-! ### 2. Finite-Difference Stencils and Differential Quadrature -/

section FiniteDifferenceAndQuadrature

private lemma abs_le_of_abs_hasDerivAt_le {g g' B B' : ℝ → ℝ} {h : ℝ}
    (hg : ∀ s ∈ Set.Icc 0 h, HasDerivAt g (g' s) s) (hg0 : g 0 = 0)
    (hB : ∀ s, HasDerivAt B (B' s) s) (hB0 : 0 ≤ B 0)
    (hbound : ∀ s ∈ Set.Icc 0 h, |g' s| ≤ B' s) {s : ℝ} (hs : s ∈ Set.Icc 0 h) :
    |g s| ≤ B s := by
  simpa only [Real.norm_eq_abs] using
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simpa [hg0]) hB
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hbound t (Set.Ico_subset_Icc_self ht))
      hs

private lemma hasDerivAt_comp_affine {g : ℝ → ℝ} (hg : Differentiable ℝ g) (a b s : ℝ) :
    HasDerivAt (fun t ↦ g (a + b * t)) (b * deriv g (a + b * s)) s := by
  have hin : HasDerivAt (fun t ↦ a + b * t) b s :=
    (((hasDerivAt_id s).const_mul b).congr_deriv (mul_one b)).const_add a
  exact ((hg (a + b * s)).hasDerivAt.comp s hin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_add_shift {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x s : ℝ) :
    HasDerivAt (fun t ↦ g (x + t)) (deriv g (x + s)) s :=
  ((hg (x + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add x)).congr_deriv (mul_one _)

private lemma hasDerivAt_sub_shift {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x s : ℝ) :
    HasDerivAt (fun t ↦ g (x - t)) (-deriv g (x - s)) s :=
  ((hg (x - s)).hasDerivAt.comp s
    ((hasDerivAt_const s x).sub (hasDerivAt_id s))).congr_deriv (by ring)

private lemma hasDerivAt_const_mul_id (c s : ℝ) : HasDerivAt (fun t ↦ c * t) c s :=
  ((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c)

private lemma hasDerivAt_const_mul_sq (c s : ℝ) : HasDerivAt (fun t ↦ c * t ^ 2) (2 * c * s) s :=
  ((hasDerivAt_pow 2 s).const_mul c).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_const_mul_cube (c s : ℝ) :
    HasDerivAt (fun t ↦ c * t ^ 3) (3 * c * s ^ 2) s :=
  ((hasDerivAt_pow 3 s).const_mul c).congr_deriv (by norm_num; ring)

private lemma contDiff_three_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Differentiable ℝ (iteratedDeriv 2 f) ∧
      deriv (deriv f) = iteratedDeriv 2 f ∧ deriv (iteratedDeriv 2 f) = iteratedDeriv 3 f := by
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hf1 : ContDiff ℝ 2 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) f from hf)).2.2
  have hddf : Differentiable ℝ (deriv f) := hf1.differentiable (by decide)
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (deriv f) from hf1)).2.2
  have hiter2 : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd2f : Differentiable ℝ (iteratedDeriv 2 f) := hiter2 ▸ hf2.differentiable one_ne_zero
  exact ⟨hdf, hddf, hd2f, hiter2, (iteratedDeriv_succ (n := 2) (f := f)).symm⟩

/-- Two-point forward-difference quotient `(f x₁ - f x₀) / (x₁ - x₀)`. -/
noncomputable def fwdDiffQuot1D (f : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  (f x₁ - f x₀) / (x₁ - x₀)

theorem fwdDiffQuot1D_def (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    fwdDiffQuot1D f x₀ x₁ = (f x₁ - f x₀) / (x₁ - x₀) := by rfl

@[simp, grind =]
theorem fwdDiffQuot1D_self (f : ℝ → ℝ) (x₀ : ℝ) : fwdDiffQuot1D f x₀ x₀ = 0 := by
  simp [fwdDiffQuot1D_def]

@[simp]
theorem fwdDiffQuot1D_const (c x₀ x₁ : ℝ) : fwdDiffQuot1D (fun _ ↦ c) x₀ x₁ = 0 := by
  simp [fwdDiffQuot1D_def]

/-- Symmetry of the two-point difference quotient in its two evaluation nodes. -/
theorem fwdDiffQuot1D_comm (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    fwdDiffQuot1D f x₀ x₁ = fwdDiffQuot1D f x₁ x₀ := by
  rw [fwdDiffQuot1D_def, fwdDiffQuot1D_def, ← neg_sub (f x₁), ← neg_sub x₁, neg_div_neg_eq]

/-- Exactness of `fwdDiffQuot1D` on every affine function `t ↦ c₁ * t + c₀` for `x₀ ≠ x₁`. -/
theorem fwdDiffQuot1D_affine {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (c₁ c₀ : ℝ) :
    fwdDiffQuot1D (fun t ↦ c₁ * t + c₀) x₀ x₁ = c₁ := by
  have hsub : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [fwdDiffQuot1D_def]; field_simp [hsub]; ring

/-- Exactness of `fwdDiffQuot1D` on every real polynomial of degree at most `1` for `x₀ ≠ x₁`. -/
theorem fwdDiffQuot1D_polynomial_of_natDegree_le_one {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    {p : ℝ[X]} (hp : p.natDegree ≤ 1) :
    fwdDiffQuot1D (fun t ↦ p.eval t) x₀ x₁ = p.derivative.eval x₀ := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
    Polynomial.derivative_C, mul_one, add_zero]
  exact fwdDiffQuot1D_affine hx (p.coeff 1) (p.coeff 0)

/-- As `x₁ → x₀` through `x₁ ≠ x₀`, `fwdDiffQuot1D f x₀ x₁` converges to `f'` whenever
`HasDerivAt f f' x₀`. -/
theorem tendsto_fwdDiffQuot1D_of_hasDerivAt {f : ℝ → ℝ} {x₀ f' : ℝ}
    (hf : HasDerivAt f f' x₀) :
    Filter.Tendsto (fwdDiffQuot1D f x₀) (nhdsWithin x₀ {x₀}ᶜ) (nhds f') :=
  (hasDerivAt_iff_tendsto_slope.mp hf).congr fun _ ↦ by simp [slope_def_field, fwdDiffQuot1D_def]

/-- First-order Taylor truncation error bound for the forward difference quotient: if `f` is
`C^2` on `ℝ`, `0 < h`, and `|iteratedDeriv 2 f t| ≤ M₂` for all `t ∈ [x, x + h]`, then
`|fwdDiffQuot1D f x (x + h) - deriv f x| ≤ (M₂ / 2) * h`. -/
theorem abs_fwdDiffQuot1D_sub_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x h M₂ : ℝ}
    (hh : 0 < h) (hM : ∀ t ∈ Set.Icc x (x + h), |iteratedDeriv 2 f t| ≤ M₂) :
    |fwdDiffQuot1D f x (x + h) - deriv f x| ≤ (M₂ / 2) * h := by
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hddf : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2.differentiable
      one_ne_zero
  have hiter2 : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  let g₁ : ℝ → ℝ := fun s ↦ deriv f (x + s) - deriv f x
  have hg₁ : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₁ (iteratedDeriv 2 f (x + s)) s := fun s _ ↦
    ((hasDerivAt_add_shift hddf x s).sub_const (deriv f x)).congr_deriv (by rw [hiter2])
  have hbound₁ : ∀ s ∈ Set.Icc 0 h, |g₁ s| ≤ M₂ * s := fun s hs ↦
    abs_le_of_abs_hasDerivAt_le hg₁ (by simp [g₁]) (hasDerivAt_const_mul_id M₂) (by simp)
      (fun t ht ↦ hM (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩) hs
  let g₀ : ℝ → ℝ := fun s ↦ f (x + s) - f x - deriv f x * s
  have hg₀ : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₀ (g₁ s) s := fun s _ ↦
    ((hasDerivAt_add_shift hdf x s).sub_const (f x)).sub (hasDerivAt_const_mul_id (deriv f x) s)
  have hbound₀ : |g₀ h| ≤ (M₂ / 2) * h ^ 2 :=
    abs_le_of_abs_hasDerivAt_le hg₀ (by simp [g₀])
      (fun t ↦ (hasDerivAt_const_mul_sq (M₂ / 2) t).congr_deriv (by ring))
      (by simp) hbound₁ ⟨hh.le, le_rfl⟩
  have hquot : fwdDiffQuot1D f x (x + h) - deriv f x = g₀ h / h := by
    rw [fwdDiffQuot1D_def]; simp only [g₀]; field_simp [hh.ne']; ring
  rw [hquot, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  calc
    |g₀ h| ≤ (M₂ / 2) * h ^ 2 := hbound₀
    _ = (M₂ / 2) * h * h := by ring

/-- Symmetric two-point central-difference quotient `(f xNext - f xPrev) / (xNext - xPrev)`. -/
noncomputable def centralDiffQuot1D (f : ℝ → ℝ) (xPrev xNext : ℝ) : ℝ :=
  (f xNext - f xPrev) / (xNext - xPrev)

theorem centralDiffQuot1D_def (f : ℝ → ℝ) (xPrev xNext : ℝ) :
    centralDiffQuot1D f xPrev xNext = (f xNext - f xPrev) / (xNext - xPrev) := by rfl

@[simp, grind =]
theorem centralDiffQuot1D_self (f : ℝ → ℝ) (x : ℝ) : centralDiffQuot1D f x x = 0 := by
  simp [centralDiffQuot1D_def]

/-- `centralDiffQuot1D` coincides algebraically with `fwdDiffQuot1D` on `(xPrev, xNext)`. -/
theorem centralDiffQuot1D_eq_fwdDiffQuot1D (f : ℝ → ℝ) (xPrev xNext : ℝ) :
    centralDiffQuot1D f xPrev xNext = fwdDiffQuot1D f xPrev xNext := by rfl

/-- Exactness of `centralDiffQuot1D` on every quadratic function `t ↦ c₂ * t ^ 2 + c₁ * t + c₀`
at symmetric nodes `(x - h, x + h)` for any `h ≠ 0`. -/
theorem centralDiffQuot1D_quadratic {h : ℝ} (hh : h ≠ 0) (c₂ c₁ c₀ x : ℝ) :
    centralDiffQuot1D (fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀) (x - h) (x + h) =
      2 * c₂ * x + c₁ := by
  have hdenom : (x + h) - (x - h) ≠ 0 := by
    rw [show (x + h) - (x - h) = 2 * h by ring]; exact mul_ne_zero two_ne_zero hh
  rw [centralDiffQuot1D_def]; field_simp [hdenom]; ring

private lemma poly_eval_eq_quadratic {p : ℝ[X]} (hp : p.natDegree ≤ 2) (t : ℝ) :
    p.eval t = p.coeff 2 * t ^ 2 + p.coeff 1 * t + p.coeff 0 := by
  have hlt : p.natDegree < 3 := by omega
  rw [Polynomial.eval_eq_sum_range' hlt t, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

private lemma poly_deriv_eval_eq_affine {p : ℝ[X]} (hp : p.natDegree ≤ 2) (x : ℝ) :
    p.derivative.eval x = 2 * p.coeff 2 * x + p.coeff 1 := by
  have hderiv : p.derivative.natDegree < 2 := by
    by_cases hp1 : p.natDegree = 0
    · rw [Polynomial.derivative_of_natDegree_zero hp1]; simp
    · have hle := Polynomial.natDegree_derivative_le p; omega
  rw [Polynomial.eval_eq_sum_range' hderiv x, Finset.sum_range_succ, Finset.sum_range_one,
    Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  norm_num; ring

/-- Exactness of `centralDiffQuot1D` at symmetric nodes `(x - h, x + h)` (`h ≠ 0`) on every real
polynomial `p : ℝ[X]` with `p.natDegree ≤ 2`. -/
theorem centralDiffQuot1D_polynomial_of_natDegree_le_two {h : ℝ} (hh : h ≠ 0) (x : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    centralDiffQuot1D (fun t ↦ p.eval t) (x - h) (x + h) = p.derivative.eval x := by
  have hfun : (fun t ↦ p.eval t) = fun t ↦ p.coeff 2 * t ^ 2 + p.coeff 1 * t + p.coeff 0 :=
    funext (poly_eval_eq_quadratic hp)
  rw [hfun, poly_deriv_eval_eq_affine hp x]
  exact centralDiffQuot1D_quadratic hh (p.coeff 2) (p.coeff 1) (p.coeff 0) x

/-- Second-order Taylor truncation error bound for the symmetric central-difference quotient: if
`f` is `C^3` on `ℝ`, `0 < h`, and `|iteratedDeriv 3 f t| ≤ M₃` for all `t ∈ [x - h, x + h]`, then
`|centralDiffQuot1D f (x - h) (x + h) - deriv f x| ≤ (M₃ / 6) * h ^ 2`. -/
theorem abs_centralDiffQuot1D_sub_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {x h M₃ : ℝ}
    (hh : 0 < h) (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M₃) :
    |centralDiffQuot1D f (x - h) (x + h) - deriv f x| ≤ (M₃ / 6) * h ^ 2 := by
  obtain ⟨hdf, hddf, hd2f, hiter2, hiter3⟩ := contDiff_three_derivs hf
  let g₂ : ℝ → ℝ := fun s ↦ iteratedDeriv 2 f (x + s) - iteratedDeriv 2 f (x - s)
  have hg₂ : ∀ s ∈ Set.Icc 0 h,
      HasDerivAt g₂ (iteratedDeriv 3 f (x + s) + iteratedDeriv 3 f (x - s)) s := fun s _ ↦
    ((hasDerivAt_add_shift hd2f x s).sub (hasDerivAt_sub_shift hd2f x s)).congr_deriv
      (by rw [hiter3]; ring)
  have hbound₂ : ∀ s ∈ Set.Icc 0 h, |g₂ s| ≤ 2 * M₃ * s := fun s hs ↦
    abs_le_of_abs_hasDerivAt_le hg₂ (by simp [g₂]) (hasDerivAt_const_mul_id (2 * M₃)) (by simp)
      (fun t ht ↦ by
        have hpos := hM (x + t) ⟨by linarith [ht.1, hh], by linarith [ht.2]⟩
        have hneg := hM (x - t) ⟨by linarith [ht.2], by linarith [ht.1, hh]⟩
        linarith [abs_add_le (iteratedDeriv 3 f (x + t)) (iteratedDeriv 3 f (x - t))]) hs
  let g₁ : ℝ → ℝ := fun s ↦ deriv f (x + s) + deriv f (x - s) - 2 * deriv f x
  have hg₁ : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₁ (g₂ s) s := fun s _ ↦
    (((hasDerivAt_add_shift hddf x s).add (hasDerivAt_sub_shift hddf x s)).sub_const
      (2 * deriv f x)).congr_deriv (by simp only [g₂, hiter2]; ring)
  have hbound₁ : ∀ s ∈ Set.Icc 0 h, |g₁ s| ≤ M₃ * s ^ 2 := fun s hs ↦
    abs_le_of_abs_hasDerivAt_le hg₁ (by simp [g₁]; ring)
      (fun t ↦ (hasDerivAt_const_mul_sq M₃ t).congr_deriv (by ring)) (by simp) hbound₂ hs
  let g₀ : ℝ → ℝ := fun s ↦ f (x + s) - f (x - s) - 2 * deriv f x * s
  have hg₀ : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₀ (g₁ s) s := fun s _ ↦
    (((hasDerivAt_add_shift hdf x s).sub (hasDerivAt_sub_shift hdf x s)).sub
      (hasDerivAt_const_mul_id (2 * deriv f x) s)).congr_deriv (by simp only [g₁]; ring)
  have hbound₀ : |g₀ h| ≤ (M₃ / 3) * h ^ 3 :=
    abs_le_of_abs_hasDerivAt_le hg₀ (by simp [g₀])
      (fun t ↦ (hasDerivAt_const_mul_cube (M₃ / 3) t).congr_deriv (by ring))
      (by simp) hbound₁ ⟨hh.le, le_rfl⟩
  have h2h : 0 < 2 * h := by positivity
  have hquot : centralDiffQuot1D f (x - h) (x + h) - deriv f x = g₀ h / (2 * h) := by
    rw [centralDiffQuot1D_def, show (x + h) - (x - h) = 2 * h by ring]
    simp only [g₀]; field_simp [h2h.ne']
  rw [hquot, abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
  calc
    |g₀ h| ≤ (M₃ / 3) * h ^ 3 := hbound₀
    _ = (M₃ / 6) * h ^ 2 * (2 * h) := by ring

/-- Three-point forward-difference approximation `(-3 * f x₀ + 4 * f x₁ - f x₂) / (x₁ - xPrev)`,
where `x₁ - xPrev = 2 * h` on a uniform grid `(x - h, x, x + h, x + 2 * h)`. -/
noncomputable def threePtFwdDiff1D (f : ℝ → ℝ) (xPrev x₀ x₁ x₂ : ℝ) : ℝ :=
  (-3 * f x₀ + 4 * f x₁ - f x₂) / (x₁ - xPrev)

theorem threePtFwdDiff1D_def (f : ℝ → ℝ) (xPrev x₀ x₁ x₂ : ℝ) :
    threePtFwdDiff1D f xPrev x₀ x₁ x₂ = (-3 * f x₀ + 4 * f x₁ - f x₂) / (x₁ - xPrev) := by rfl

@[simp, grind =]
theorem threePtFwdDiff1D_same_denom (f : ℝ → ℝ) (x x₀ x₂ : ℝ) :
    threePtFwdDiff1D f x x₀ x x₂ = 0 := by simp [threePtFwdDiff1D_def]

/-- On a uniform grid `xPrev = x - h`, `x₀ = x`, `x₁ = x + h`, `x₂ = x + 2 * h`, both
`x₁ - xPrev` and `x₂ - x₀` equal `2 * h`, and `threePtFwdDiff1D` simplifies to denominator
`2 * h`. -/
theorem threePtFwdDiff1D_uniform_denom (f : ℝ → ℝ) (x h : ℝ) :
    ((x + h) - (x - h) = 2 * h ∧ (x + 2 * h) - x = 2 * h) ∧
      threePtFwdDiff1D f (x - h) x (x + h) (x + 2 * h) =
        (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h) := by
  refine ⟨⟨by ring, by ring⟩, ?_⟩
  rw [threePtFwdDiff1D_def]; congr 1; ring

/-- Exactness of `threePtFwdDiff1D` on a uniform grid `(x - h, x, x + h, x + 2 * h)` (`h ≠ 0`)
for every real polynomial `p : ℝ[X]` with `p.natDegree ≤ 2`. -/
theorem threePtFwdDiff1D_polynomial_of_natDegree_le_two {h : ℝ} (hh : h ≠ 0) (x : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    threePtFwdDiff1D (fun t ↦ p.eval t) (x - h) x (x + h) (x + 2 * h) =
      p.derivative.eval x := by
  rw [(threePtFwdDiff1D_uniform_denom (fun t ↦ p.eval t) x h).2,
    poly_eval_eq_quadratic hp x, poly_eval_eq_quadratic hp (x + h),
    poly_eval_eq_quadratic hp (x + 2 * h), poly_deriv_eval_eq_affine hp x]
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  field_simp [h2h]; ring

/-- Sharp second-order Taylor truncation error bound for the three-point forward difference on a
uniform grid: if `f` is `C^3` on `ℝ`, `0 < h`, and `|iteratedDeriv 3 f t| ≤ M₃` for all
`t ∈ [x, x + 2 * h]`, then
`|threePtFwdDiff1D f (x - h) x (x + h) (x + 2 * h) - deriv f x| ≤ (M₃ / 3) * h ^ 2`. -/
theorem abs_threePtFwdDiff1D_sub_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {x h M₃ : ℝ}
    (hh : 0 < h) (hM : ∀ t ∈ Set.Icc x (x + 2 * h), |iteratedDeriv 3 f t| ≤ M₃) :
    |threePtFwdDiff1D f (x - h) x (x + h) (x + 2 * h) - deriv f x| ≤ (M₃ / 3) * h ^ 2 := by
  obtain ⟨hdf, hddf, hd2f, hiter2, hiter3⟩ := contDiff_three_derivs hf
  have hdiff2 : ∀ s ∈ Set.Icc 0 h,
      |4 * (iteratedDeriv 2 f (x + s) - iteratedDeriv 2 f (x + 2 * s))| ≤ 4 * M₃ * s := by
    intro s hs
    let ψ : ℝ → ℝ := fun u ↦ iteratedDeriv 2 f (x + s + u) - iteratedDeriv 2 f (x + s)
    have hψ : ∀ u ∈ Set.Icc 0 s, HasDerivAt ψ (iteratedDeriv 3 f (x + s + u)) u := fun u _ ↦
      ((hasDerivAt_add_shift hd2f (x + s) u).sub_const
        (iteratedDeriv 2 f (x + s))).congr_deriv (by rw [hiter3])
    have hψs : |ψ s| ≤ M₃ * s :=
      abs_le_of_abs_hasDerivAt_le hψ (by simp [ψ]) (hasDerivAt_const_mul_id M₃) (by simp)
        (fun u hu ↦ hM (x + s + u) ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩)
        ⟨hs.1, le_rfl⟩
    have heq : 4 * (iteratedDeriv 2 f (x + s) - iteratedDeriv 2 f (x + 2 * s)) = -4 * ψ s := by
      simp only [ψ]; rw [show x + s + s = x + 2 * s by ring]; ring
    rw [heq, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
    linarith
  let g₁ : ℝ → ℝ := fun s ↦ 4 * deriv f (x + s) - 2 * deriv f (x + 2 * s) - 2 * deriv f x
  have hg₁ : ∀ s ∈ Set.Icc 0 h,
      HasDerivAt g₁ (4 * (iteratedDeriv 2 f (x + s) - iteratedDeriv 2 f (x + 2 * s))) s :=
    fun s _ ↦
      ((((hasDerivAt_add_shift hddf x s).const_mul 4).sub
        ((hasDerivAt_comp_affine hddf x 2 s).const_mul 2)).sub_const
        (2 * deriv f x)).congr_deriv (by rw [hiter2]; ring)
  have hbound₁ : ∀ s ∈ Set.Icc 0 h, |g₁ s| ≤ 2 * M₃ * s ^ 2 := fun s hs ↦
    abs_le_of_abs_hasDerivAt_le hg₁ (by simp [g₁]; ring)
      (fun t ↦ (hasDerivAt_const_mul_sq (2 * M₃) t).congr_deriv (by ring))
      (by simp) hdiff2 hs
  let g₀ : ℝ → ℝ := fun s ↦ -3 * f x + 4 * f (x + s) - f (x + 2 * s) - 2 * deriv f x * s
  have hg₀ : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₀ (g₁ s) s := fun s _ ↦
    (((((hasDerivAt_add_shift hdf x s).const_mul 4).const_add (-3 * f x)).sub
      (hasDerivAt_comp_affine hdf x 2 s)).sub (hasDerivAt_const_mul_id (2 * deriv f x) s))
  have hbound₀ : |g₀ h| ≤ (2 * M₃ / 3) * h ^ 3 :=
    abs_le_of_abs_hasDerivAt_le hg₀ (by simp [g₀]; ring)
      (fun t ↦ (hasDerivAt_const_mul_cube (2 * M₃ / 3) t).congr_deriv (by ring))
      (by simp) hbound₁ ⟨hh.le, le_rfl⟩
  have h2h : 0 < 2 * h := by positivity
  have hquot : threePtFwdDiff1D f (x - h) x (x + h) (x + 2 * h) - deriv f x = g₀ h / (2 * h) := by
    rw [(threePtFwdDiff1D_uniform_denom f x h).2]; simp only [g₀]; field_simp [h2h.ne']
  rw [hquot, abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
  calc
    |g₀ h| ≤ (2 * M₃ / 3) * h ^ 3 := hbound₀
    _ = (M₃ / 3) * h ^ 2 * (2 * h) := by ring

/-- Sharpness witness on `f t = t ^ 3`: for `h ≠ 0`, `threePtFwdDiff1D` on a uniform grid has
exact truncation error `-2 * h ^ 2 = -(6 / 3) * h ^ 2`, attaining `(M₃ / 3) * h ^ 2`. -/
theorem threePtFwdDiff1D_cubic_error {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    threePtFwdDiff1D (fun t : ℝ ↦ t ^ 3) (x - h) x (x + h) (x + 2 * h) -
      deriv (fun t : ℝ ↦ t ^ 3) x = -2 * h ^ 2 := by
  have hd : deriv (fun t : ℝ ↦ t ^ 3) x = 3 * x ^ 2 := by simp
  rw [(threePtFwdDiff1D_uniform_denom (fun t : ℝ ↦ t ^ 3) x h).2, hd]
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  field_simp [h2h]; ring

/-- Differential quadrature weighted nodal sum `∑ j : Fin n, w j * f (x j)` approximating a
derivative of `f` from nodal samples `f (x j)` with quadrature weights `w`. -/
def diffQuadrature {n : ℕ} (w : Fin n → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, w j * f (x j)

theorem diffQuadrature_def {n : ℕ} (w : Fin n → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    diffQuadrature w f x = ∑ j : Fin n, w j * f (x j) := by rfl

@[simp, grind =]
theorem diffQuadrature_zero_weights {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ) :
    diffQuadrature (0 : Fin n → ℝ) f x = 0 := by simp [diffQuadrature_def]

@[simp]
theorem diffQuadrature_zero_fun {n : ℕ} (w x : Fin n → ℝ) :
    diffQuadrature w (fun _ ↦ 0) x = 0 := by simp [diffQuadrature_def]

/-- Linearity of `diffQuadrature` in the sampled function `f`. -/
theorem diffQuadrature_linear {n : ℕ} (w : Fin n → ℝ) (a b : ℝ) (f g : ℝ → ℝ) (x : Fin n → ℝ) :
    diffQuadrature w (fun t ↦ a * f t + b * g t) x =
      a * diffQuadrature w f x + b * diffQuadrature w g x := by
  simp only [diffQuadrature_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A single-layer `n → 1` linear neural network with zero bias and weight row `w` realizes
`diffQuadrature w f x` on the nodal sample vector `fun j ↦ f (x j)`. -/
theorem realize_single_eq_diffQuadrature {n : ℕ} (w : Fin n → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    (NeuralNetwork.ANN.single
        (⟨Matrix.of fun _ j ↦ w j, 0⟩ : NeuralNetwork.AffineLayer n 1)).realize id
        (fun j ↦ f (x j)) (0 : Fin 1) = diffQuadrature w f x := by
  simp [diffQuadrature_def, Matrix.mulVec, dotProduct]

/-- **Fornberg differential quadrature exactness**: on any injective stencil `x : Fin n → ℝ`,
choosing row `i` of `NumericalAnalysis.fornbergDiffMatrix x 1` as the quadrature weights
differentiates every polynomial `p : ℝ[X]` with `p.natDegree < n` exactly at `x i`. -/
theorem diffQuadrature_fornbergDiffMatrix_polynomial {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) {p : ℝ[X]} (hp : p.natDegree < n) :
    diffQuadrature (fornbergDiffMatrix x 1 i) (fun t ↦ p.eval t) x =
      p.derivative.eval (x i) := by
  have hdeg : p.degree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    by_cases hp0 : p = 0
    · subst hp0; exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree hp0]; exact WithBot.coe_lt_coe.mpr hp
  simpa [diffQuadrature_def, Matrix.mulVec, dotProduct] using
    fornbergDiffMatrix_mulVec_eval hx 1 p hdeg i

/-- Forward difference `fwdDiffQuot1D` is a two-node specialization of `diffQuadrature`. -/
theorem fwdDiffQuot1D_eq_diffQuadrature (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    fwdDiffQuot1D f x₀ x₁ =
      diffQuadrature ![-1 / (x₁ - x₀), 1 / (x₁ - x₀)] f ![x₀, x₁] := by
  simp only [fwdDiffQuot1D_def, diffQuadrature_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Central difference `centralDiffQuot1D` is a three-node specialization of `diffQuadrature`
with zero center weight on `![xPrev, x₀, xNext]`. -/
theorem centralDiffQuot1D_eq_diffQuadrature (f : ℝ → ℝ) (xPrev x₀ xNext : ℝ) :
    centralDiffQuot1D f xPrev xNext =
      diffQuadrature ![-1 / (xNext - xPrev), 0, 1 / (xNext - xPrev)] f ![xPrev, x₀, xNext] := by
  simp only [centralDiffQuot1D_def, diffQuadrature_def, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Three-point forward difference `threePtFwdDiff1D` is a three-node specialization of
`diffQuadrature` on `![x₀, x₁, x₂]`. -/
theorem threePtFwdDiff1D_eq_diffQuadrature (f : ℝ → ℝ) (xPrev x₀ x₁ x₂ : ℝ) :
    threePtFwdDiff1D f xPrev x₀ x₁ x₂ =
      diffQuadrature
        ![-3 / (x₁ - xPrev), 4 / (x₁ - xPrev), -1 / (x₁ - xPrev)] f ![x₀, x₁, x₂] := by
  simp only [threePtFwdDiff1D_def, diffQuadrature_def, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

end FiniteDifferenceAndQuadrature

/-! ### 3. DLDC First-Derivative Network, Optimal Weight Recovery, and Sinusoidal Training -/

section DLDCDerivNet

/-- Depth-2 DLDC first-derivative neural network with input dimension `2` (`![f(x + h), f(x)]`),
one hidden layer of width `2` with fixed identity input-to-hidden weight matrix `1` and zero
bias, and output dimension `1` with trainable weights `w₁, w₂` and zero bias. -/
@[expose] def dldcDerivNet (w₁ w₂ : ℝ) : NeuralNetwork.ANN where
  inDim := 2
  outDim := 1
  chain :=
    NeuralNetwork.ANNChain.cons ⟨1, 0⟩
      (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ j ↦ ![w₁, w₂] j, 0⟩)

theorem dldcDerivNet_def (w₁ w₂ : ℝ) :
    dldcDerivNet w₁ w₂ =
      ⟨2, 1,
        NeuralNetwork.ANNChain.cons ⟨1, 0⟩
          (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ j ↦ ![w₁, w₂] j, 0⟩)⟩ := rfl

@[simp, grind =]
theorem dims_dldcDerivNet (w₁ w₂ : ℝ) : (dldcDerivNet w₁ w₂).dims = [2, 2, 1] := by
  simp [dldcDerivNet_def]

@[simp, grind =]
theorem hiddenLength_dldcDerivNet (w₁ w₂ : ℝ) : (dldcDerivNet w₁ w₂).hiddenLength = 1 := by
  simp [dldcDerivNet_def]

/-- The DLDC first-derivative network `dldcDerivNet w₁ w₂` has strictly positive dimensions. -/
theorem hasPosDims_dldcDerivNet (w₁ w₂ : ℝ) : (dldcDerivNet w₁ w₂).HasPosDims := by
  simp [dldcDerivNet_def]

/-- Two-weight linear derivative prediction `w₁ * fNext + w₂ * fCurr` from adjacent function
samples `fNext = f(x + h)` and `fCurr = f(x)`. -/
def dldcDerivPred (w₁ w₂ fNext fCurr : ℝ) : ℝ := w₁ * fNext + w₂ * fCurr

theorem dldcDerivPred_def (w₁ w₂ fNext fCurr : ℝ) :
    dldcDerivPred w₁ w₂ fNext fCurr = w₁ * fNext + w₂ * fCurr := by rfl

@[simp, grind =]
theorem dldcDerivPred_zero_weights (fNext fCurr : ℝ) : dldcDerivPred 0 0 fNext fCurr = 0 := by
  simp [dldcDerivPred_def]

/-- Realization of `dldcDerivNet w₁ w₂` under linear (`id`) activation on `![fNext, fCurr]`
equals `dldcDerivPred w₁ w₂ fNext fCurr`. -/
@[simp, grind =]
theorem realize_id_dldcDerivNet (w₁ w₂ fNext fCurr : ℝ) :
    (dldcDerivNet w₁ w₂).realize id ![fNext, fCurr] (0 : Fin 1) =
      dldcDerivPred w₁ w₂ fNext fCurr := by
  simp [dldcDerivNet_def, dldcDerivPred_def, Matrix.mulVec, dotProduct]

/-- Empirical mean-squared derivative error across `N` sample nodes `x : Fin N → ℝ` with uniform
forward step `h` and trainable weights `w₁, w₂`. -/
noncomputable def dldcDerivMSE (N : ℕ) (f f' : ℝ → ℝ) (h : ℝ) (x : Fin N → ℝ)
    (w₁ w₂ : ℝ) : ℝ :=
  empiricalMSE N (fun i ↦ dldcDerivPred w₁ w₂ (f (x i + h)) (f (x i))) (fun i ↦ f' (x i))

theorem dldcDerivMSE_def (N : ℕ) (f f' : ℝ → ℝ) (h : ℝ) (x : Fin N → ℝ) (w₁ w₂ : ℝ) :
    dldcDerivMSE N f f' h x w₁ w₂ =
      empiricalMSE N (fun i ↦ dldcDerivPred w₁ w₂ (f (x i + h)) (f (x i)))
        (fun i ↦ f' (x i)) := by rfl

/-- `dldcDerivMSE` equals the empirical MSE of the linear realization
`(dldcDerivNet w₁ w₂).realize id` evaluated on adjacent nodal sample pairs
`![f (x i + h), f (x i)]`. -/
theorem dldcDerivMSE_eq_realize (N : ℕ) (f f' : ℝ → ℝ) (h : ℝ) (x : Fin N → ℝ)
    (w₁ w₂ : ℝ) :
    dldcDerivMSE N f f' h x w₁ w₂ =
      empiricalMSE N
        (fun i ↦ (dldcDerivNet w₁ w₂).realize id ![f (x i + h), f (x i)] (0 : Fin 1))
        (fun i ↦ f' (x i)) := by
  simp only [dldcDerivMSE_def, realize_id_dldcDerivNet]

/-- Expansion of `dldcDerivMSE` in target-minus-prediction form
`(1 / N) * ∑ i, (f' (x i) - dldcDerivPred w₁ w₂ (f (x i + h)) (f (x i))) ^ 2`. -/
theorem dldcDerivMSE_eq_sum_true_sub_pred (N : ℕ) (f f' : ℝ → ℝ) (h : ℝ)
    (x : Fin N → ℝ) (w₁ w₂ : ℝ) :
    dldcDerivMSE N f f' h x w₁ w₂ =
      (1 / (N : ℝ)) *
        ∑ i : Fin N, (f' (x i) - dldcDerivPred w₁ w₂ (f (x i + h)) (f (x i))) ^ 2 := by
  rw [dldcDerivMSE_def, empiricalMSE_comm, empiricalMSE_def]

/-- `dldcDerivMSE` is nonnegative for all functions, steps, sample nodes, and weights. -/
theorem dldcDerivMSE_nonneg (N : ℕ) (f f' : ℝ → ℝ) (h : ℝ) (x : Fin N → ℝ) (w₁ w₂ : ℝ) :
    0 ≤ dldcDerivMSE N f f' h x w₁ w₂ :=
  empiricalMSE_nonneg N _ _

/-- For `0 < N`, `dldcDerivMSE` vanishes if and only if `dldcDerivPred` matches `f'` at every
sample node `x i`. -/
theorem dldcDerivMSE_eq_zero_iff {N : ℕ} (hN : 0 < N) (f f' : ℝ → ℝ) (h : ℝ)
    (x : Fin N → ℝ) (w₁ w₂ : ℝ) :
    dldcDerivMSE N f f' h x w₁ w₂ = 0 ↔
      ∀ i : Fin N, dldcDerivPred w₁ w₂ (f (x i + h)) (f (x i)) = f' (x i) := by
  rw [dldcDerivMSE_def, empiricalMSE_eq_zero_iff hN, funext_iff]

/-- **Exact affine weight recovery**: for any non-constant affine function `f t = c₁ * t + c₀`
(`c₁ ≠ 0`), nonzero step `h ≠ 0`, and sample nodes `x : Fin N → ℝ` containing at least two
distinct points (`∃ i j, x i ≠ x j`), the derivative training loss vanishes if and only if the
weights equal the forward-difference weights `w₁ = 1 / h` and `w₂ = -1 / h`. -/
theorem dldcDerivMSE_affine_eq_zero_iff {N : ℕ} {c₁ c₀ h : ℝ} (hc₁ : c₁ ≠ 0) (hh : h ≠ 0)
    {x : Fin N → ℝ} (hx : ∃ i j : Fin N, x i ≠ x j) (w₁ w₂ : ℝ) :
    dldcDerivMSE N (fun t ↦ c₁ * t + c₀) (fun _ ↦ c₁) h x w₁ w₂ = 0 ↔
      w₁ = 1 / h ∧ w₂ = -1 / h := by
  obtain ⟨i₀, j₀, hij⟩ := hx
  rw [dldcDerivMSE_eq_zero_iff i₀.pos]
  constructor
  · intro hall
    have hi := hall i₀
    have hj := hall j₀
    simp only [dldcDerivPred_def] at hi hj
    have hdiff : (w₁ + w₂) * (c₁ * (x i₀ - x j₀)) = 0 := by linear_combination hi - hj
    have hcx : c₁ * (x i₀ - x j₀) ≠ 0 := mul_ne_zero hc₁ (sub_ne_zero.mpr hij)
    have hsum : w₁ + w₂ = 0 := (mul_eq_zero.mp hdiff).resolve_right hcx
    have hw₂ : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hsum
    have hw₁h : c₁ * (w₁ * h - 1) = 0 := by rw [hw₂] at hi; linear_combination hi
    have hw₁_mul : w₁ * h = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hw₁h).resolve_left hc₁)
    have hw₁ : w₁ = 1 / h := by field_simp [hh]; exact hw₁_mul
    exact ⟨hw₁, by rw [hw₂, hw₁]; ring⟩
  · rintro ⟨rfl, rfl⟩ i
    simp only [dldcDerivPred_def]; field_simp [hh]; ring

/-- Non-vacuity witness for `dldcDerivMSE_affine_eq_zero_iff`: on `N = 2` distinct nodes
`x = ![1, 2]`, non-constant affine function `t ↦ 3 * t + 1`, and step `h = 1 / 2`, all
hypotheses of `dldcDerivMSE_affine_eq_zero_iff` hold and `(1 / h, -1 / h)` is the unique
zero-loss minimizer. -/
theorem exists_dldcDerivMSE_affine_zero_witness :
    ∃ (c₁ c₀ h : ℝ) (x : Fin 2 → ℝ),
      c₁ ≠ 0 ∧ h ≠ 0 ∧ (∃ i j : Fin 2, x i ≠ x j) ∧
      (∀ w₁ w₂ : ℝ,
        dldcDerivMSE 2 (fun t ↦ c₁ * t + c₀) (fun _ ↦ c₁) h x w₁ w₂ = 0 ↔
          w₁ = 1 / h ∧ w₂ = -1 / h) ∧
      dldcDerivMSE 2 (fun t ↦ c₁ * t + c₀) (fun _ ↦ c₁) h x (1 / h) (-1 / h) = 0 := by
  have hx : ∃ i j : Fin 2, (![1, 2] : Fin 2 → ℝ) i ≠ (![1, 2] : Fin 2 → ℝ) j :=
    ⟨0, 1, by norm_num⟩
  refine ⟨3, 1, (1 : ℝ) / 2, ![1, 2], by norm_num, by norm_num, hx, ?_, ?_⟩
  · intro w₁ w₂
    exact dldcDerivMSE_affine_eq_zero_iff (by norm_num) (by norm_num) hx w₁ w₂
  · exact (dldcDerivMSE_affine_eq_zero_iff (by norm_num) (by norm_num) hx _ _).mpr ⟨rfl, rfl⟩

/-- With the affine-trained weights `(1 / h, -1 / h)`, `dldcDerivPred` reproduces the classical
forward difference quotient `fwdDiffQuot1D g t (t + h)` for every function `g : ℝ → ℝ`. -/
theorem dldcDerivPred_fwdDiff_weights (g : ℝ → ℝ) (t h : ℝ) :
    dldcDerivPred (1 / h) (-1 / h) (g (t + h)) (g t) = fwdDiffQuot1D g t (t + h) := by
  rw [dldcDerivPred_def, fwdDiffQuot1D_def, add_sub_cancel_left]; ring

/-- Transfer error bound for the affine-trained DLDC derivative network on arbitrary `C^2`
functions: if `ContDiff ℝ 2 g`, `0 < h`, and `|iteratedDeriv 2 g s| ≤ M₂` on `[t, t + h]`, then
`|dldcDerivPred (1 / h) (-1 / h) (g (t + h)) (g t) - deriv g t| ≤ (M₂ / 2) * h`. -/
theorem abs_dldcDerivPred_fwdDiff_sub_deriv_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {t h M₂ : ℝ} (hh : 0 < h) (hM : ∀ s ∈ Set.Icc t (t + h), |iteratedDeriv 2 g s| ≤ M₂) :
    |dldcDerivPred (1 / h) (-1 / h) (g (t + h)) (g t) - deriv g t| ≤ (M₂ / 2) * h := by
  rw [dldcDerivPred_fwdDiff_weights]
  exact abs_fwdDiffQuot1D_sub_deriv_le hg hh hM

/-- **Sinusoidal training weight characterization**: when `f = Real.sin`, `f' = Real.cos`,
`h ∈ (0, π)`, and the sample nodes `x : Fin N → ℝ` contain a pair `i, j` with
`Real.sin (x i - x j) ≠ 0`, `dldcDerivMSE` vanishes if and only if
`w₁ = 1 / Real.sin h` and `w₂ = -Real.cos h / Real.sin h`. -/
theorem dldcDerivMSE_sin_eq_zero_iff {N : ℕ} {h : ℝ} (hh : h ∈ Set.Ioo 0 Real.pi)
    {x : Fin N → ℝ} (hx : ∃ i j : Fin N, Real.sin (x i - x j) ≠ 0) (w₁ w₂ : ℝ) :
    dldcDerivMSE N Real.sin Real.cos h x w₁ w₂ = 0 ↔
      w₁ = 1 / Real.sin h ∧ w₂ = -Real.cos h / Real.sin h := by
  have hsin_ne : Real.sin h ≠ 0 := (Real.sin_pos_of_mem_Ioo hh).ne'
  obtain ⟨i₀, j₀, hij⟩ := hx
  rw [dldcDerivMSE_eq_zero_iff i₀.pos]
  constructor
  · intro hall
    have hi := hall i₀
    have hj := hall j₀
    simp only [dldcDerivPred_def, Real.sin_add] at hi hj
    have hA : (w₁ * Real.cos h + w₂) * Real.sin (x i₀ - x j₀) = 0 := by
      rw [Real.sin_sub]; linear_combination Real.cos (x j₀) * hi - Real.cos (x i₀) * hj
    have hB : (w₁ * Real.sin h - 1) * Real.sin (x i₀ - x j₀) = 0 := by
      rw [Real.sin_sub]; linear_combination Real.sin (x i₀) * hj - Real.sin (x j₀) * hi
    have hA0 : w₁ * Real.cos h + w₂ = 0 := (mul_eq_zero.mp hA).resolve_right hij
    have hB0 : w₁ * Real.sin h = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hij)
    have hw₁ : w₁ = 1 / Real.sin h := by field_simp [hsin_ne]; exact hB0
    have hw₂ : w₂ = -Real.cos h / Real.sin h := by
      rw [eq_neg_of_add_eq_zero_right hA0, hw₁]; ring
    exact ⟨hw₁, hw₂⟩
  · rintro ⟨rfl, rfl⟩ i
    simp only [dldcDerivPred_def, Real.sin_add]; field_simp [hsin_ne]; ring

/-- **Sinusoidal vs. forward-difference weight discrepancy**: for every step `h ∈ (0, π)`, the
exact zero-loss sinusoidal weights `(1 / Real.sin h, -Real.cos h / Real.sin h)` are distinct from
the forward-difference weights `(1 / h, -1 / h)`; moreover, on the two-node benchmark
`x = ![0, π / 2]` with step `h = π / 2 ∈ (0, π)`, the forward-difference weights incur strictly
positive `dldcDerivMSE`, whereas the trigonometric weights achieve exact zero `dldcDerivMSE`. -/
theorem erratum_dldcDeriv_sin_weights_ne_fwdDiff :
    (∀ {h : ℝ}, h ∈ Set.Ioo 0 Real.pi →
      (1 / Real.sin h, -Real.cos h / Real.sin h) ≠ (1 / h, -1 / h)) ∧
    Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
    0 < dldcDerivMSE 2 Real.sin Real.cos (Real.pi / 2) ![0, Real.pi / 2]
      (1 / (Real.pi / 2)) (-1 / (Real.pi / 2)) ∧
    dldcDerivMSE 2 Real.sin Real.cos (Real.pi / 2) ![0, Real.pi / 2]
      (1 / Real.sin (Real.pi / 2)) (-Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) = 0 := by
  have hne : ∀ {h : ℝ}, h ∈ Set.Ioo 0 Real.pi →
      (1 / Real.sin h, -Real.cos h / Real.sin h) ≠ (1 / h, -1 / h) := by
    intro h hh heq
    have h1 : 1 / Real.sin h = 1 / h := congrArg Prod.fst heq
    have hsin_pos : 0 < Real.sin h := Real.sin_pos_of_mem_Ioo hh
    have hsin_eq : h = Real.sin h := by field_simp [hsin_pos.ne', hh.1.ne'] at h1; exact h1
    exact (Real.sin_lt hh.1).ne hsin_eq.symm
  have hpi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnodes : ∃ i j : Fin 2,
      Real.sin ((![0, Real.pi / 2] : Fin 2 → ℝ) i - (![0, Real.pi / 2] : Fin 2 → ℝ) j) ≠ 0 :=
    ⟨1, 0, by simp [Real.sin_pi_div_two]⟩
  have hzero : dldcDerivMSE 2 Real.sin Real.cos (Real.pi / 2) ![0, Real.pi / 2]
      (1 / Real.sin (Real.pi / 2)) (-Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) = 0 :=
    (dldcDerivMSE_sin_eq_zero_iff hpi2 hnodes _ _).mpr ⟨rfl, rfl⟩
  have hpos : 0 < dldcDerivMSE 2 Real.sin Real.cos (Real.pi / 2) ![0, Real.pi / 2]
      (1 / (Real.pi / 2)) (-1 / (Real.pi / 2)) := by
    refine lt_of_le_of_ne (dldcDerivMSE_nonneg _ _ _ _ _ _ _) fun h0 ↦ ?_
    have hweights := (dldcDerivMSE_sin_eq_zero_iff hpi2 hnodes _ _).mp h0.symm
    exact hne hpi2 (Prod.ext hweights.1.symm hweights.2.symm)
  exact ⟨hne, hpi2, hpos, hzero⟩

/-- **Exact cosine derivative transfer**: for every step `h : ℝ` with `Real.sin h ≠ 0` and every
evaluation point `t : ℝ`, the sine-trained weights `(1 / Real.sin h, -Real.cos h / Real.sin h)`
predict the exact derivative `-Real.sin t = deriv Real.cos t` of `Real.cos` with zero
discretization error. -/
theorem dldcDerivPred_sin_weights_cos {h : ℝ} (hh : Real.sin h ≠ 0) (t : ℝ) :
    dldcDerivPred (1 / Real.sin h) (-Real.cos h / Real.sin h)
      (Real.cos (t + h)) (Real.cos t) = -Real.sin t ∧
    dldcDerivPred (1 / Real.sin h) (-Real.cos h / Real.sin h)
      (Real.cos (t + h)) (Real.cos t) = deriv Real.cos t := by
  have heval : dldcDerivPred (1 / Real.sin h) (-Real.cos h / Real.sin h)
      (Real.cos (t + h)) (Real.cos t) = -Real.sin t := by
    rw [dldcDerivPred_def, Real.cos_add]; field_simp [hh]; ring
  exact ⟨heval, heval.trans Real.deriv_cos.symm⟩

/-- More generally, for every `h : ℝ` with `Real.sin h ≠ 0` and all `a, b : ℝ`, the sine-trained
weights differentiate `t ↦ a * Real.sin t + b * Real.cos t` with zero discretization error. -/
theorem dldcDerivPred_sin_weights_trig_span {h : ℝ} (hh : Real.sin h ≠ 0) (a b t : ℝ) :
    dldcDerivPred (1 / Real.sin h) (-Real.cos h / Real.sin h)
      (a * Real.sin (t + h) + b * Real.cos (t + h))
      (a * Real.sin t + b * Real.cos t) =
        a * Real.cos t - b * Real.sin t := by
  rw [dldcDerivPred_def, Real.sin_add, Real.cos_add]; field_simp [hh]; ring

/-- Small-step asymptotic consistency of the first sinusoidal weight:
`h * (1 / Real.sin h) → 1` as `h → 0` through `h ≠ 0`. -/
theorem tendsto_mul_sin_weight_one :
    Filter.Tendsto (fun h : ℝ ↦ h * (1 / Real.sin h)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hinv := Real.tendsto_sin_div_nhdsNE_zero.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr fun h ↦ ?_
  rw [inv_div]; ring

/-- Small-step asymptotic consistency of the second sinusoidal weight:
`h * (-Real.cos h / Real.sin h) → -1` as `h → 0` through `h ≠ 0`. -/
theorem tendsto_mul_sin_weight_two :
    Filter.Tendsto (fun h : ℝ ↦ h * (-Real.cos h / Real.sin h))
      (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
  have hc : Filter.Tendsto Real.cos (nhdsWithin 0 {0}ᶜ) (nhds (Real.cos 0)) :=
    (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hcos : Filter.Tendsto (fun h : ℝ ↦ -Real.cos h) (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
    simpa [Real.cos_zero] using hc.neg
  have hmul := tendsto_mul_sin_weight_one.mul hcos
  rw [one_mul] at hmul
  exact hmul.congr fun h ↦ by ring

end DLDCDerivNet

end Papers.arxiv_2211_16610
