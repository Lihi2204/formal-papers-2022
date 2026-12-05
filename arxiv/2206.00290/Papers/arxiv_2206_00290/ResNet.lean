module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas, "Discrete Gradient Flow
Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural
Networks", arXiv:2206.00290 (v1), https://arxiv.org/abs/2206.00290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# DGM / LSTM-Style Residual Neural Network Architecture

This module formalizes the residual neural network (ResNET / DGM) architecture defined in
Equation `\label{eq:resnet_one}` of Section 3.1 of
*Discrete Gradient Flow Approximations of High Dimensional Evolution Partial Differential Equations
via Deep Neural Networks* (`arXiv:2206.00290v1`), following Sirignano and Spiliopoulos (2018).

For input dimension `d_in`, output dimension `d_out`, uniform hidden-block width `M`, and `L`
residual blocks (`L + 1` blocks total including `S¹`), the forward pass with scalar activation
`φ : ℝ → ℝ` (applied elementwise as `σ(z)_i = φ(z_i)`) is:
- `S¹(x) = σ(W¹ x + b¹)`
- For `l = 0, ..., L - 1`: `Z^l = σ(U^{z,l} x + W^{z,l} S^l + b^{z,l})`, similarly `G^l, R^l`,
  `H^l = σ(U^{h,l} x + W^{h,l} (S^l ⊙ R^l) + b^{h,l})`, and
  `S^{l+1} = (1 - G^l) ⊙ H^l + Z^l ⊙ S^l`
- Output: `f(x; θ) = W S^{L+1} + b`.

## Main declarations

- `Papers.«arxiv-2206.00290».elementwiseAct`, `Papers.«arxiv-2206.00290».hadamard`,
  `Papers.«arxiv-2206.00290».relu`: coordinatewise activation, Hadamard product, and ReLU.
- `Papers.«arxiv-2206.00290».DgmBlock`, `Papers.«arxiv-2206.00290».DgmResNet`: gated residual
  block and `(L + 1)`-block DGM residual network parameter bundles, forward evaluations, and exact
  parameter-count formulas (`DgmBlock.paramCount_eq_four_dense_add`,
  `DgmBlock.paramCount_eq_eight_dense`, `DgmResNet.paramCount_paper_architecture`).
- `Papers.«arxiv-2206.00290».DgmResNet.continuous_eval`,
  `Papers.«arxiv-2206.00290».DgmResNet.contDiff_eval`,
  `Papers.«arxiv-2206.00290».DgmResNet.continuous_eval_relu`,
  `Papers.«arxiv-2206.00290».DgmResNet.contDiff_eval_tanh`,
  `Papers.«arxiv-2206.00290».DgmResNet.differentiable_evalEuclidScalar_tanh`: regularity theorems.
- `Papers.«arxiv-2206.00290».singleCoordNet`,
  `Papers.«arxiv-2206.00290».evalEuclidScalar_singleCoordNet`,
  `Papers.«arxiv-2206.00290».hasGradientAt_singleCoordNet_tanh`,
  `Papers.«arxiv-2206.00290».gradient_singleCoordNet_tanh_ne_zero`: concrete 1-unit network
  `x ↦ φ(x₀)` with explicit nonzero Euclidean gradient for `tanh`.
- `Papers.«arxiv-2206.00290».tdnmInitLearningRate`,
  `Papers.«arxiv-2206.00290».tdnmStepLearningRate`,
  `Papers.«arxiv-2206.00290».dwmInitLearningRate`: piecewise learning-rate schedules.

## Source correspondence

From `Operations-Research-template.tex` (`arXiv:2206.00290v1`):
- `\label{eq:resnet_one}` (Section 3.1, lines 298–318): `elementwiseAct`, `hadamard`, `DgmBlock`,
  `DgmResNet`, `DgmBlock.gateZ`, `DgmBlock.gateG`, `DgmBlock.gateR`, `DgmBlock.candidateH`,
  `DgmBlock.eval`, `DgmResNet.hiddenState`, `DgmResNet.eval`, `DgmBlock.paramCount`,
  `DgmResNet.paramCount`, `DgmBlock.paramCount_eq_four_dense_add`,
  `DgmBlock.paramCount_eq_eight_dense`.
- Section 4 learning-rate schedule (lines 737–744): `tdnmInitLearningRate`, `tdnmStepLearningRate`.
- Section 5 learning-rate schedule (lines 881–887): `dwmInitLearningRate`.
-/

public section

namespace Papers.arxiv_2206_00290

/-! ### Elementwise Activation and Hadamard Product -/

section Elementwise

/-- Coordinatewise application `σ(z) = (φ(z₁), ..., φ(z_M))` of a scalar activation function
`φ : ℝ → ℝ`. -/
def elementwiseAct (φ : ℝ → ℝ) {M : ℕ} (z : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ φ (z i)

lemma elementwiseAct_def (φ : ℝ → ℝ) {M : ℕ} (z : Fin M → ℝ) :
    elementwiseAct φ z = fun i ↦ φ (z i) := by rfl

@[simp, grind =]
lemma elementwiseAct_apply (φ : ℝ → ℝ) {M : ℕ} (z : Fin M → ℝ) (i : Fin M) :
    elementwiseAct φ z i = φ (z i) := by rfl

/-- Continuity of the elementwise activation map when `φ` is continuous. -/
theorem continuous_elementwiseAct {φ : ℝ → ℝ} (hφ : Continuous φ) {M : ℕ} :
    Continuous (elementwiseAct φ (M := M)) :=
  continuous_pi fun i ↦ hφ.comp (continuous_apply i)

/-- `C^k` regularity of the elementwise activation map when `φ` is `C^k`. -/
theorem contDiff_elementwiseAct {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ) {M : ℕ} :
    ContDiff ℝ k (elementwiseAct φ (M := M)) :=
  contDiff_pi.mpr fun i ↦ hφ.comp (contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) i)

/-- Elementwise (Hadamard) product `(u ⊙ v)_i = u_i * v_i` on `ℝ^M`. -/
def hadamard {M : ℕ} (u v : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ u i * v i

lemma hadamard_def {M : ℕ} (u v : Fin M → ℝ) :
    hadamard u v = fun i ↦ u i * v i := by rfl

@[simp, grind =]
lemma hadamard_apply {M : ℕ} (u v : Fin M → ℝ) (i : Fin M) :
    hadamard u v i = u i * v i := by rfl

lemma hadamard_comm {M : ℕ} (u v : Fin M → ℝ) : hadamard u v = hadamard v u := by
  ext i; exact mul_comm (u i) (v i)

/-- The Rectified Linear Unit activation `ReLU(x) = max 0 x`. -/
def relu (x : ℝ) : ℝ := max 0 x

lemma relu_def (x : ℝ) : relu x = max 0 x := by rfl

/-- `ReLU` is continuous on `ℝ`. -/
theorem continuous_relu : Continuous relu :=
  continuous_const.max continuous_id

/-- `ReLU` is nonnegative everywhere. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

end Elementwise

/-! ### DGM Residual Block and Network Architecture (`\label{eq:resnet_one}`) -/

section Architecture

/-- Parameters of a single hidden residual block in the DGM / LSTM-style residual architecture,
holding 8 weight matrices and 4 bias vectors:
`(U^z, W^z, b^z)`, `(U^g, W^g, b^g)`, `(U^r, W^r, b^r)`, `(U^h, W^h, b^h)`. -/
@[ext]
structure DgmBlock (dIn width : ℕ) where
  /-- Input weight matrix `U^{z,l} ∈ ℝ^{M × d_in}` for the update gate `Z^l`. -/
  Uz : Matrix (Fin width) (Fin dIn) ℝ
  /-- Hidden-state weight matrix `W^{z,l} ∈ ℝ^{M × M}` for the update gate `Z^l`. -/
  Wz : Matrix (Fin width) (Fin width) ℝ
  /-- Bias vector `b^{z,l} ∈ ℝ^M` for the update gate `Z^l`. -/
  bz : Fin width → ℝ
  /-- Input weight matrix `U^{g,l} ∈ ℝ^{M × d_in}` for the forget/blend gate `G^l`. -/
  Ug : Matrix (Fin width) (Fin dIn) ℝ
  /-- Hidden-state weight matrix `W^{g,l} ∈ ℝ^{M × M}` for the blend gate `G^l`. -/
  Wg : Matrix (Fin width) (Fin width) ℝ
  /-- Bias vector `b^{g,l} ∈ ℝ^M` for the blend gate `G^l`. -/
  bg : Fin width → ℝ
  /-- Input weight matrix `U^{r,l} ∈ ℝ^{M × d_in}` for the reset gate `R^l`. -/
  Ur : Matrix (Fin width) (Fin dIn) ℝ
  /-- Hidden-state weight matrix `W^{r,l} ∈ ℝ^{M × M}` for the reset gate `R^l`. -/
  Wr : Matrix (Fin width) (Fin width) ℝ
  /-- Bias vector `b^{r,l} ∈ ℝ^M` for the reset gate `R^l`. -/
  br : Fin width → ℝ
  /-- Input weight matrix `U^{h,l} ∈ ℝ^{M × d_in}` for the candidate state `H^l`. -/
  Uh : Matrix (Fin width) (Fin dIn) ℝ
  /-- Hidden-state weight matrix `W^{h,l} ∈ ℝ^{M × M}` for the candidate state `H^l`. -/
  Wh : Matrix (Fin width) (Fin width) ℝ
  /-- Bias vector `b^{h,l} ∈ ℝ^M` for the candidate state `H^l`. -/
  bh : Fin width → ℝ

namespace DgmBlock

/-- Update gate `Z^l = σ(U^{z,l} x + W^{z,l} S^l + b^{z,l})`. -/
def gateZ {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) : Fin width → ℝ :=
  elementwiseAct φ (blk.Uz.mulVec x + blk.Wz.mulVec S + blk.bz)

lemma gateZ_def {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) :
    blk.gateZ φ x S = elementwiseAct φ (blk.Uz.mulVec x + blk.Wz.mulVec S + blk.bz) := by rfl

/-- Blend gate `G^l = σ(U^{g,l} x + W^{g,l} S^l + b^{g,l})`. -/
def gateG {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) : Fin width → ℝ :=
  elementwiseAct φ (blk.Ug.mulVec x + blk.Wg.mulVec S + blk.bg)

lemma gateG_def {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) :
    blk.gateG φ x S = elementwiseAct φ (blk.Ug.mulVec x + blk.Wg.mulVec S + blk.bg) := by rfl

/-- Reset gate `R^l = σ(U^{r,l} x + W^{r,l} S^l + b^{r,l})`. -/
def gateR {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) : Fin width → ℝ :=
  elementwiseAct φ (blk.Ur.mulVec x + blk.Wr.mulVec S + blk.br)

lemma gateR_def {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) :
    blk.gateR φ x S = elementwiseAct φ (blk.Ur.mulVec x + blk.Wr.mulVec S + blk.br) := by rfl

/-- Candidate state `H^l = σ(U^{h,l} x + W^{h,l} (S^l ⊙ R^l) + b^{h,l})`. -/
def candidateH {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) : Fin width → ℝ :=
  elementwiseAct φ (blk.Uh.mulVec x + blk.Wh.mulVec (hadamard S (blk.gateR φ x S)) + blk.bh)

lemma candidateH_def {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) :
    blk.candidateH φ x S =
      elementwiseAct φ
        (blk.Uh.mulVec x + blk.Wh.mulVec (hadamard S (blk.gateR φ x S)) + blk.bh) := by rfl

/-- Residual block transition `S^{l+1} = (1 - G^l) ⊙ H^l + Z^l ⊙ S^l`. -/
def eval {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) : Fin width → ℝ :=
  hadamard (fun i ↦ 1 - blk.gateG φ x S i) (blk.candidateH φ x S) +
    hadamard (blk.gateZ φ x S) S

lemma eval_def {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) :
    blk.eval φ x S =
      hadamard (fun i ↦ 1 - blk.gateG φ x S i) (blk.candidateH φ x S) +
        hadamard (blk.gateZ φ x S) S := by rfl

@[simp]
lemma eval_apply {dIn width : ℕ} (blk : DgmBlock dIn width) (φ : ℝ → ℝ)
    (x : Fin dIn → ℝ) (S : Fin width → ℝ) (i : Fin width) :
    blk.eval φ x S i =
      (1 - blk.gateG φ x S i) * blk.candidateH φ x S i + blk.gateZ φ x S i * S i := by rfl

/-- Exact scalar parameter count of one DGM residual block:
4 pairs of `(U ∈ ℝ^{M × d_in}, W ∈ ℝ^{M × M}, b ∈ ℝ^M)` give `4 * M * (d_in + M + 1)`
scalar parameters (8 weight matrices and 4 bias vectors). -/
def paramCount {dIn width : ℕ} (_ : DgmBlock dIn width) : ℕ :=
  4 * (width * dIn + width * width + width)

lemma paramCount_eq {dIn width : ℕ} (blk : DgmBlock dIn width) :
    blk.paramCount = 4 * width * (dIn + width + 1) := by
  simp only [paramCount]; ring

/-- Scalar parameter count of a standard dense MLP layer `ℝ^M → ℝ^M`: `M² + M`. -/
def mlpDenseParamCount (width : ℕ) : ℕ :=
  width * width + width

lemma mlpDenseParamCount_def (width : ℕ) :
    mlpDenseParamCount width = width * width + width := by rfl

/-- Exact comparison with a standard dense MLP layer of width `M`:
`blk.paramCount = 4 * mlpDenseParamCount M + 4 * M * d_in`. -/
theorem paramCount_eq_four_dense_add {dIn width : ℕ} (blk : DgmBlock dIn width) :
    blk.paramCount = 4 * mlpDenseParamCount width + 4 * width * dIn := by
  simp only [paramCount, mlpDenseParamCount]; ring

/-- When `d_in = M + 1`, a DGM residual block has exact parameter count
`8 * mlpDenseParamCount M = 8 M (M + 1)`. -/
theorem paramCount_eq_eight_dense {width : ℕ} (blk : DgmBlock (width + 1) width) :
    blk.paramCount = 8 * mlpDenseParamCount width := by
  simp only [paramCount, mlpDenseParamCount]; ring

/-- The all-zero DGM block (concrete inhabitant for any `d_in, width`). -/
def zero (dIn width : ℕ) : DgmBlock dIn width where
  Uz := 0; Wz := 0; bz := 0; Ug := 0; Wg := 0; bg := 0
  Ur := 0; Wr := 0; br := 0; Uh := 0; Wh := 0; bh := 0

instance (dIn width : ℕ) : Inhabited (DgmBlock dIn width) := ⟨zero dIn width⟩

private lemma continuous_mulVec_comp {m n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : Matrix (Fin n) (Fin m) ℝ) {g : X → Fin m → ℝ} (hg : Continuous g) :
    Continuous fun x ↦ A.mulVec (g x) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x ↦ ∑ j : Fin m, A i j * g x j
  fun_prop

private lemma contDiff_mulVec_comp {m n : ℕ} {k : WithTop ℕ∞} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin n) (Fin m) ℝ) {g : E → Fin m → ℝ} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k fun x ↦ A.mulVec (g x) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x ↦ ∑ j : Fin m, A i j * g x j
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp hg)

/-- Continuity of one residual block evaluation when the activation `φ` and the previous state
map `S` are continuous. -/
theorem continuous_eval {dIn width : ℕ} (blk : DgmBlock dIn width)
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    {S : (Fin dIn → ℝ) → Fin width → ℝ} (hS : Continuous S) :
    Continuous fun x ↦ blk.eval φ x (S x) := by
  have hZ : Continuous fun x ↦ blk.gateZ φ x (S x) :=
    (continuous_elementwiseAct hφ).comp
      (((continuous_mulVec_comp blk.Uz continuous_id).add
        (continuous_mulVec_comp blk.Wz hS)).add continuous_const)
  have hG : Continuous fun x ↦ blk.gateG φ x (S x) :=
    (continuous_elementwiseAct hφ).comp
      (((continuous_mulVec_comp blk.Ug continuous_id).add
        (continuous_mulVec_comp blk.Wg hS)).add continuous_const)
  have hR : Continuous fun x ↦ blk.gateR φ x (S x) :=
    (continuous_elementwiseAct hφ).comp
      (((continuous_mulVec_comp blk.Ur continuous_id).add
        (continuous_mulVec_comp blk.Wr hS)).add continuous_const)
  have hSR : Continuous fun x ↦ hadamard (S x) (blk.gateR φ x (S x)) :=
    continuous_pi fun i ↦ ((continuous_apply i).comp hS).mul ((continuous_apply i).comp hR)
  have hH : Continuous fun x ↦ blk.candidateH φ x (S x) :=
    (continuous_elementwiseAct hφ).comp
      (((continuous_mulVec_comp blk.Uh continuous_id).add
        (continuous_mulVec_comp blk.Wh hSR)).add continuous_const)
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x ↦
    (1 - blk.gateG φ x (S x) i) * blk.candidateH φ x (S x) i + blk.gateZ φ x (S x) i * S x i
  exact ((continuous_const.sub ((continuous_apply i).comp hG)).mul
    ((continuous_apply i).comp hH)).add
    (((continuous_apply i).comp hZ).mul ((continuous_apply i).comp hS))

/-- `C^k` regularity of one residual block evaluation when the activation `φ` and previous state
map `S` are `C^k`. -/
theorem contDiff_eval {dIn width : ℕ} (blk : DgmBlock dIn width)
    {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ)
    {S : (Fin dIn → ℝ) → Fin width → ℝ} (hS : ContDiff ℝ k S) :
    ContDiff ℝ k fun x ↦ blk.eval φ x (S x) := by
  have hZ : ContDiff ℝ k fun x ↦ blk.gateZ φ x (S x) :=
    (contDiff_elementwiseAct hφ).comp
      (((contDiff_mulVec_comp blk.Uz contDiff_id).add
        (contDiff_mulVec_comp blk.Wz hS)).add contDiff_const)
  have hG : ContDiff ℝ k fun x ↦ blk.gateG φ x (S x) :=
    (contDiff_elementwiseAct hφ).comp
      (((contDiff_mulVec_comp blk.Ug contDiff_id).add
        (contDiff_mulVec_comp blk.Wg hS)).add contDiff_const)
  have hR : ContDiff ℝ k fun x ↦ blk.gateR φ x (S x) :=
    (contDiff_elementwiseAct hφ).comp
      (((contDiff_mulVec_comp blk.Ur contDiff_id).add
        (contDiff_mulVec_comp blk.Wr hS)).add contDiff_const)
  have hSR : ContDiff ℝ k fun x ↦ hadamard (S x) (blk.gateR φ x (S x)) :=
    contDiff_pi.mpr fun i ↦
      ((contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) i).comp hS).mul
        ((contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) i).comp hR)
  have hH : ContDiff ℝ k fun x ↦ blk.candidateH φ x (S x) :=
    (contDiff_elementwiseAct hφ).comp
      (((contDiff_mulVec_comp blk.Uh contDiff_id).add
        (contDiff_mulVec_comp blk.Wh hSR)).add contDiff_const)
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x ↦
    (1 - blk.gateG φ x (S x) i) * blk.candidateH φ x (S x) i + blk.gateZ φ x (S x) i * S x i
  exact ((contDiff_const.sub ((contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) i).comp hG)).mul
    ((contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) i).comp hH)).add
    (((contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) i).comp hZ).mul
      ((contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) i).comp hS))

end DgmBlock

/-- Full parameter bundle `θ` of an `(L + 1)`-block DGM residual neural network mapping
`ℝ^{d_in}` to `ℝ^{d_out}` with hidden width `width` and `depth` gated residual blocks
(`L = depth`). -/
@[ext]
structure DgmResNet (dIn dOut width depth : ℕ) where
  /-- Initial input weight matrix `W¹ ∈ ℝ^{M × d_in}`. -/
  W1 : Matrix (Fin width) (Fin dIn) ℝ
  /-- Initial input bias vector `b¹ ∈ ℝ^M`. -/
  b1 : Fin width → ℝ
  /-- Sequence of `L = depth` residual blocks. -/
  blocks : Fin depth → DgmBlock dIn width
  /-- Final readout weight matrix `W ∈ ℝ^{d_out × M}`. -/
  WOut : Matrix (Fin dOut) (Fin width) ℝ
  /-- Final readout bias vector `b ∈ ℝ^{d_out}`. -/
  bOut : Fin dOut → ℝ

namespace DgmResNet

/-- Hidden state `S^{k+1}(x)` after applying the initial layer and the first `k ≤ depth`
residual blocks. -/
def hiddenState {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    (φ : ℝ → ℝ) (x : Fin dIn → ℝ) : (k : ℕ) → k ≤ depth → Fin width → ℝ
  | 0, _ => elementwiseAct φ (net.W1.mulVec x + net.b1)
  | k + 1, hk =>
    (net.blocks ⟨k, hk⟩).eval φ x (net.hiddenState φ x k (Nat.le_of_succ_le hk))

@[simp]
lemma hiddenState_zero {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    (φ : ℝ → ℝ) (x : Fin dIn → ℝ) :
    net.hiddenState φ x 0 (Nat.zero_le depth) =
      elementwiseAct φ (net.W1.mulVec x + net.b1) := by rfl

@[simp]
lemma hiddenState_succ {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    (φ : ℝ → ℝ) (x : Fin dIn → ℝ) (k : ℕ) (hk : k + 1 ≤ depth) :
    net.hiddenState φ x (k + 1) hk =
      (net.blocks ⟨k, hk⟩).eval φ x (net.hiddenState φ x k (Nat.le_of_succ_le hk)) := by rfl

/-- Realization `f(x; θ) = W S^{L+1}(x) + b` of the DGM residual network. -/
def eval {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    (φ : ℝ → ℝ) (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  net.WOut.mulVec (net.hiddenState φ x depth le_rfl) + net.bOut

lemma eval_def {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    (φ : ℝ → ℝ) (x : Fin dIn → ℝ) :
    net.eval φ x = net.WOut.mulVec (net.hiddenState φ x depth le_rfl) + net.bOut := by rfl

/-- Scalar-valued realization `ℝ^{d_in} → ℝ` when `d_out = 1`. -/
def evalScalar {dIn width depth : ℕ} (net : DgmResNet dIn 1 width depth)
    (φ : ℝ → ℝ) (x : Fin dIn → ℝ) : ℝ :=
  net.eval φ x 0

lemma evalScalar_def {dIn width depth : ℕ} (net : DgmResNet dIn 1 width depth)
    (φ : ℝ → ℝ) (x : Fin dIn → ℝ) :
    net.evalScalar φ x = net.eval φ x 0 := by rfl

/-- Scalar-valued realization on `EuclideanSpace ℝ (Fin dIn)` when `d_out = 1`, enabling direct
use with Euclidean Fréchet gradients and Nitsche energy functionals. -/
def evalEuclidScalar {dIn width depth : ℕ} (net : DgmResNet dIn 1 width depth)
    (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin dIn)) : ℝ :=
  net.evalScalar φ x.ofLp

lemma evalEuclidScalar_def {dIn width depth : ℕ} (net : DgmResNet dIn 1 width depth)
    (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin dIn)) :
    net.evalEuclidScalar φ x = net.evalScalar φ x.ofLp := by rfl

/-- Exact total scalar parameter count of `DgmResNet dIn dOut width depth`. -/
def paramCount {dIn dOut width depth : ℕ} (_ : DgmResNet dIn dOut width depth) : ℕ :=
  width * (dIn + 1) + depth * (4 * width * (dIn + width + 1)) + dOut * (width + 1)

lemma paramCount_eq {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth) :
    net.paramCount =
      width * (dIn + 1) + depth * (4 * width * (dIn + width + 1)) + dOut * (width + 1) := by rfl

/-- The all-zero DGM residual network. -/
def zero (dIn dOut width depth : ℕ) : DgmResNet dIn dOut width depth where
  W1 := 0; b1 := 0; blocks := fun _ ↦ DgmBlock.zero dIn width; WOut := 0; bOut := 0

instance (dIn dOut width depth : ℕ) : Inhabited (DgmResNet dIn dOut width depth) :=
  ⟨zero dIn dOut width depth⟩

/-- Concrete parameter count for a 3-block, width-50, scalar-output DGM residual network in
spatial dimension `d`: `650 * d + 30701`. -/
theorem paramCount_paper_architecture {d : ℕ} (net : DgmResNet d 1 50 3) :
    net.paramCount = 650 * d + 30701 := by
  simp only [paramCount]; ring

/-- Continuity of every hidden state `S^{k+1}` when the activation `φ` is continuous. -/
theorem continuous_hiddenState {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) (hk : k ≤ depth) :
    Continuous fun x ↦ net.hiddenState φ x k hk := by
  induction k with
  | zero =>
    refine (continuous_elementwiseAct hφ).comp (Continuous.add ?_ continuous_const)
    refine continuous_pi fun i ↦ ?_
    change Continuous fun x : Fin dIn → ℝ ↦ ∑ j : Fin dIn, net.W1 i j * x j
    fun_prop
  | succ k ih =>
    exact (net.blocks ⟨k, hk⟩).continuous_eval hφ (ih (Nat.le_of_succ_le hk))

/-- Continuity of the full DGM residual network realization `f(·; θ)` for any continuous
activation `φ`. -/
theorem continuous_eval {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (net.eval φ) := by
  have hH := net.continuous_hiddenState hφ depth le_rfl
  refine Continuous.add ?_ continuous_const
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x ↦ ∑ j : Fin width, net.WOut i j * net.hiddenState φ x depth le_rfl j
  fun_prop

/-- Every `ReLU`-activated DGM residual network realizes a continuous function. -/
theorem continuous_eval_relu {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth) :
    Continuous (net.eval relu) :=
  net.continuous_eval continuous_relu

/-- Every `ReLU`-activated scalar DGM residual network is continuous on `EuclideanSpace`. -/
theorem continuous_evalEuclidScalar_relu {dIn width depth : ℕ}
    (net : DgmResNet dIn 1 width depth) :
    Continuous (net.evalEuclidScalar relu) :=
  (continuous_apply 0).comp (net.continuous_eval_relu.comp (PiLp.continuous_ofLp 2 _))

/-- `C^k` regularity of every hidden state `S^{k+1}` when the activation `φ` is `C^k`. -/
theorem contDiff_hiddenState {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ) (m : ℕ) (hm : m ≤ depth) :
    ContDiff ℝ k fun x ↦ net.hiddenState φ x m hm := by
  induction m with
  | zero =>
    refine (contDiff_elementwiseAct hφ).comp (ContDiff.add ?_ contDiff_const)
    refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ k fun x : Fin dIn → ℝ ↦ ∑ j : Fin dIn, net.W1 i j * x j
    exact ContDiff.sum fun j _ ↦
      contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin dIn ↦ ℝ) j)
  | succ m ih =>
    exact (net.blocks ⟨m, hm⟩).contDiff_eval hφ (ih (Nat.le_of_succ_le hm))

/-- `C^k` regularity of the full DGM residual network realization `f(·; θ)` when `φ` is `C^k`. -/
theorem contDiff_eval {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ) :
    ContDiff ℝ k (net.eval φ) := by
  have hH := net.contDiff_hiddenState hφ depth le_rfl
  refine ContDiff.add ?_ contDiff_const
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x ↦ ∑ j : Fin width, net.WOut i j * net.hiddenState φ x depth le_rfl j
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) j).comp hH)

/-- Every `C^k`-activated scalar DGM residual network is `C^k` on `EuclideanSpace ℝ (Fin dIn)`. -/
theorem contDiff_evalEuclidScalar {dIn width depth : ℕ} (net : DgmResNet dIn 1 width depth)
    {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ) :
    ContDiff ℝ k (net.evalEuclidScalar φ) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((net.contDiff_eval hφ).comp (PiLp.contDiff_ofLp (p := 2)))

private lemma contDiff_tanh {k : WithTop ℕ∞} : ContDiff ℝ k Real.tanh := by
  have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Every `tanh`-activated DGM residual network realizes a `C^∞` smooth function. -/
theorem contDiff_eval_tanh {dIn dOut width depth : ℕ} (net : DgmResNet dIn dOut width depth)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (net.eval Real.tanh) :=
  net.contDiff_eval contDiff_tanh

/-- Every `tanh`-activated scalar DGM residual network is `C^∞` on `EuclideanSpace ℝ (Fin dIn)`
and therefore differentiable everywhere. -/
theorem contDiff_evalEuclidScalar_tanh {dIn width depth : ℕ}
    (net : DgmResNet dIn 1 width depth) {k : WithTop ℕ∞} :
    ContDiff ℝ k (net.evalEuclidScalar Real.tanh) :=
  net.contDiff_evalEuclidScalar contDiff_tanh

/-- Every `tanh`-activated scalar DGM residual network is Fréchet differentiable everywhere on
`EuclideanSpace ℝ (Fin dIn)`. -/
theorem differentiable_evalEuclidScalar_tanh {dIn width depth : ℕ}
    (net : DgmResNet dIn 1 width depth) :
    Differentiable ℝ (net.evalEuclidScalar Real.tanh) :=
  (net.contDiff_evalEuclidScalar_tanh (k := 1)).differentiable (by decide)

end DgmResNet

/-- A concrete 1-unit, 0-residual-block DGM network `x ↦ φ(x₀)` on `ℝ^{d+1}`,
used to certify non-vacuity of smooth `tanh`-activated network coercivity theorems. -/
def singleCoordNet (d : ℕ) : DgmResNet (d + 1) 1 1 0 where
  W1 := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  b1 := 0; blocks := Fin.elim0; WOut := Matrix.of fun _ _ ↦ (1 : ℝ); bOut := 0

/-- Evaluating `singleCoordNet d` on `EuclideanSpace ℝ (Fin (d + 1))` returns `φ (x₀)`. -/
lemma evalEuclidScalar_singleCoordNet (d : ℕ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (singleCoordNet d).evalEuclidScalar φ x = φ (x.ofLp 0) := by
  simp [DgmResNet.evalEuclidScalar_def, DgmResNet.evalScalar_def, DgmResNet.eval_def,
    singleCoordNet, Matrix.mulVec, dotProduct]

/-- Explicit Euclidean Fréchet gradient of `(singleCoordNet d).evalEuclidScalar Real.tanh`:
`∇ (x ↦ tanh(x₀))(x) = (cosh(x₀)²)⁻¹ e₀`. -/
theorem hasGradientAt_singleCoordNet_tanh (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt ((singleCoordNet d).evalEuclidScalar Real.tanh)
      ((Real.cosh (x.ofLp 0) ^ 2)⁻¹ • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) x := by
  let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) e0
  have hL : ∀ y : EuclideanSpace ℝ (Fin (d + 1)), L y = y.ofLp 0 := fun y ↦ by
    simp [L, e0, EuclideanSpace.inner_single_left]
  have hfun : (singleCoordNet d).evalEuclidScalar Real.tanh = Real.tanh ∘ L :=
    funext fun y ↦ by simp only [Function.comp_apply, evalEuclidScalar_singleCoordNet, hL]
  have htanh : HasDerivAt Real.tanh (Real.cosh (L x) ^ 2)⁻¹ (L x) := by
    have hdiv := (Real.hasDerivAt_sinh (L x)).div (Real.hasDerivAt_cosh (L x))
      (Real.cosh_pos (L x)).ne'
    have hEq : Real.sinh / Real.cosh = Real.tanh :=
      funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
    rw [hEq] at hdiv
    have hid : Real.cosh (L x) * Real.cosh (L x) - Real.sinh (L x) * Real.sinh (L x) = 1 := by
      simpa [sq] using Real.cosh_sq_sub_sinh_sq (L x)
    rwa [hid, one_div] at hdiv
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hcomp := htanh.comp_hasFDerivAt x L.hasFDerivAt
  rw [hL x] at hcomp; simpa only [L, map_smul] using hcomp

/-- The Euclidean gradient of `(singleCoordNet d).evalEuclidScalar Real.tanh` is everywhere
nonzero. -/
theorem gradient_singleCoordNet_tanh_ne_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    gradient ((singleCoordNet d).evalEuclidScalar Real.tanh) x ≠ 0 := by
  rw [(hasGradientAt_singleCoordNet_tanh d x).gradient]
  refine smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (Real.cosh_pos _).ne')) fun h0 ↦ ?_
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp 0) h0
  simp at h1

end Architecture

/-! ### Piecewise Learning-Rate Schedules -/

section LearningRates

/-- Initial-network learning-rate schedule for the Time Deep Nitsche Method:
`10⁻²` for `epoch < 10000`, `10⁻³` for `10000 ≤ epoch < 40000`, and `10⁻⁴` for `epoch ≥ 40000`. -/
noncomputable def tdnmInitLearningRate (epoch : ℕ) : ℝ :=
  if epoch < 10000 then (10 : ℝ) ^ (-2 : ℤ)
  else if epoch < 40000 then (10 : ℝ) ^ (-3 : ℤ)
  else (10 : ℝ) ^ (-4 : ℤ)

lemma tdnmInitLearningRate_def (epoch : ℕ) :
    tdnmInitLearningRate epoch =
      if epoch < 10000 then (10 : ℝ) ^ (-2 : ℤ)
      else if epoch < 40000 then (10 : ℝ) ^ (-3 : ℤ)
      else (10 : ℝ) ^ (-4 : ℤ) := by rfl

/-- Subsequent time-step learning-rate schedule for the Time Deep Nitsche Method:
`10⁻³` for `epoch < 500`, and `10⁻⁴` for `epoch ≥ 500`. -/
noncomputable def tdnmStepLearningRate (epoch : ℕ) : ℝ :=
  if epoch < 500 then (10 : ℝ) ^ (-3 : ℤ) else (10 : ℝ) ^ (-4 : ℤ)

lemma tdnmStepLearningRate_def (epoch : ℕ) :
    tdnmStepLearningRate epoch = if epoch < 500 then (10 : ℝ) ^ (-3 : ℤ) else (10 : ℝ) ^ (-4 : ℤ) :=
  by rfl

/-- Initial-network learning-rate schedule for the Deep Wasserstein Method:
`10⁻³` for `epoch < 2000`, and `10⁻⁴` for `epoch ≥ 2000`. -/
noncomputable def dwmInitLearningRate (epoch : ℕ) : ℝ :=
  if epoch < 2000 then (10 : ℝ) ^ (-3 : ℤ) else (10 : ℝ) ^ (-4 : ℤ)

lemma dwmInitLearningRate_def (epoch : ℕ) :
    dwmInitLearningRate epoch = if epoch < 2000 then (10 : ℝ) ^ (-3 : ℤ) else (10 : ℝ) ^ (-4 : ℤ) :=
  by rfl

/-- The Time Deep Nitsche initial learning-rate schedule is strictly positive. -/
theorem tdnmInitLearningRate_pos (epoch : ℕ) : 0 < tdnmInitLearningRate epoch := by
  rw [tdnmInitLearningRate_def]; split_ifs <;> positivity

/-- The Time Deep Nitsche initial learning-rate schedule is antitone (nonincreasing in epoch). -/
theorem tdnmInitLearningRate_antitone : Antitone tdnmInitLearningRate := by
  intro m n hmn; rw [tdnmInitLearningRate_def, tdnmInitLearningRate_def]
  split_ifs <;> norm_num <;> omega

/-- The Time Deep Nitsche step learning-rate schedule is strictly positive. -/
theorem tdnmStepLearningRate_pos (epoch : ℕ) : 0 < tdnmStepLearningRate epoch := by
  rw [tdnmStepLearningRate_def]; split_ifs <;> positivity

/-- The Time Deep Nitsche step learning-rate schedule is antitone (nonincreasing in epoch). -/
theorem tdnmStepLearningRate_antitone : Antitone tdnmStepLearningRate := by
  intro m n hmn; rw [tdnmStepLearningRate_def, tdnmStepLearningRate_def]
  split_ifs <;> first | exact le_rfl | omega | norm_num

/-- The Deep Wasserstein initial learning-rate schedule is strictly positive. -/
theorem dwmInitLearningRate_pos (epoch : ℕ) : 0 < dwmInitLearningRate epoch := by
  rw [dwmInitLearningRate_def]; split_ifs <;> positivity

/-- The Deep Wasserstein initial learning-rate schedule is antitone (nonincreasing in epoch). -/
theorem dwmInitLearningRate_antitone : Antitone dwmInitLearningRate := by
  intro m n hmn; rw [dwmInitLearningRate_def, dwmInitLearningRate_def]
  split_ifs <;> first | exact le_rfl | omega | norm_num

end LearningRates

end Papers.arxiv_2206_00290
