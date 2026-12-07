module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v4), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Residual Network Architecture, Standing Assumptions, and Auxiliary Inequalities

Core definitions for deep residual networks without bias, mean-squared training loss, gradient
descent updates, standing Assumption 1 (`(i)`--`(v)`), the `Real.tanh` witness for `(i)`, and
the auxiliary matrix, Hessian Taylor, and discrete Grönwall inequalities from the Appendix.

## Main declarations

- `Papers.arxiv_2204_07261.ParamSpace`: canonical Euclidean parameter space
  `EuclideanSpace ℝ (Fin L × Fin d × Fin d)` with layer extraction `weightLayer` and max
  layerwise Frobenius norm `weightMaxFrobNorm`.
- `Papers.arxiv_2204_07261.sigmaCoordwise`, `Papers.arxiv_2204_07261.hiddenState`,
  `Papers.arxiv_2204_07261.resnetOutput`, `Papers.arxiv_2204_07261.sampleLoss`,
  `Papers.arxiv_2204_07261.mseLoss`, `Papers.arxiv_2204_07261.gradStep`,
  `Papers.arxiv_2204_07261.gdTrajectory`: ResNet forward pass, MSE objective, and GD dynamics.
- `Papers.arxiv_2204_07261.IsSmoothActivation`,
  `Papers.arxiv_2204_07261.IsSeparatedUnitData`,
  `Papers.arxiv_2204_07261.HasSmallInitWeights`,
  `Papers.arxiv_2204_07261.HasSmallInitialLoss`,
  `Papers.arxiv_2204_07261.tanh_isSmoothActivation`: standing assumptions `(i)`--`(v)` and
  `Real.tanh` witness.
- `Papers.arxiv_2204_07261.frobenius_norm_mul_le_l2_opNorm_mul`,
  `Papers.arxiv_2204_07261.norm_prod_one_add_mulVec_ge`,
  `Papers.arxiv_2204_07261.abs_sub_sub_inner_gradient_le_of_hessian_bound`,
  `Papers.arxiv_2204_07261.gronwall_linear`, `Papers.arxiv_2204_07261.gronwall_sqrt`:
  Appendix auxiliary lemmas.

## Source correspondence

Corresponds to `arXiv:2204.07261v4`:
- `sec/2_setting.tex`: forward pass `\eqref{resnets_wo_bias}`, MSE `\eqref{mean_squared_error}`,
  GD dynamics `\eqref{eq:A_dot}`, Assumption `\ref{3_4_assumptions_1}`, and `tanh` verification.
- `sec/3_results.tex`: max layerwise Frobenius norm `\eqref{def:norm-weights}`.
- `sec/appendix.tex`: Lemmas `\ref{app:lemma_spectral_frobenius}`, `\ref{app:lemma_product_matrix}`,
  `\ref{hessian-lemma}` (repaired with ball membership `‖x₀‖ < R`, `‖x‖ < R`), and
  `\ref{lemma:gronwall}` (fixing index typo `u_n` -> `u_{n'}` in `(ii)`).

## Formalization Notes

- In `sec/appendix.tex`, Lemma `\ref{hessian-lemma}` assumes only `‖x - x₀‖ < R` while bounding
  `∇²f` on `{z : ‖z‖ < R}`, and writes `∇_x f(x)` instead of `∇_x f(x₀)`; we assume
  `‖x₀‖ < R` and `‖x‖ < R` (by convexity the entire segment lies inside the open ball).
- In `sec/appendix.tex`, Lemma `\ref{lemma:gronwall}` `(ii)` has a typographical `u_n^{1/2}`
  inside the product over `n' < n`; the proved formula uses `u_{n'}^{1/2}` and permits `g_n ≥ 0`.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. Parameter Space, Layer Matrices, and Weight Norms -/

/-- Canonical Euclidean parameter space `ℝ^{L × d × d}` endowed with the Euclidean (Frobenius)
norm and inner product. -/
abbrev ParamSpace (L d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin L × Fin d × Fin d)

/-- Extract the `k`-th layer weight matrix `α_k ∈ ℝ^{d × d}` from `α : ParamSpace L d`. -/
def weightLayer {L d : ℕ} (α : ParamSpace L d) (k : Fin L) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun m n ↦ α (k, m, n)

/-- Definitional expansion of `weightLayer`. -/
theorem weightLayer_def {L d : ℕ} (α : ParamSpace L d) (k : Fin L) :
    weightLayer α k = Matrix.of fun m n ↦ α (k, m, n) := by
  rfl

/-- Entrywise evaluation of `weightLayer`. -/
@[simp, grind =]
theorem weightLayer_apply {L d : ℕ} (α : ParamSpace L d) (k : Fin L) (m n : Fin d) :
    weightLayer α k m n = α (k, m, n) := by
  rfl

/-- Embed a single layer matrix `M` at layer index `k` (zero elsewhere) into `ParamSpace L d`. -/
def singleLayerParam {L d : ℕ} (k : Fin L) (M : Matrix (Fin d) (Fin d) ℝ) : ParamSpace L d :=
  WithLp.toLp 2 fun p ↦ if p.1 = k then M p.2.1 p.2.2 else 0

/-- Definitional expansion of `singleLayerParam`. -/
theorem singleLayerParam_def {L d : ℕ} (k : Fin L) (M : Matrix (Fin d) (Fin d) ℝ) :
    singleLayerParam k M = WithLp.toLp 2 fun p ↦ if p.1 = k then M p.2.1 p.2.2 else 0 := by
  rfl

/-- Coordinatewise evaluation of `singleLayerParam`. -/
@[simp, grind =]
theorem singleLayerParam_apply {L d : ℕ} (k : Fin L) (M : Matrix (Fin d) (Fin d) ℝ)
    (p : Fin L × Fin d × Fin d) :
    singleLayerParam k M p = if p.1 = k then M p.2.1 p.2.2 else 0 := by
  rfl

@[simp]
theorem weightLayer_zero {L d : ℕ} (k : Fin L) :
    weightLayer (0 : ParamSpace L d) k = 0 := by
  ext m n
  simp

@[simp]
theorem weightLayer_add {L d : ℕ} (α β : ParamSpace L d) (k : Fin L) :
    weightLayer (α + β) k = weightLayer α k + weightLayer β k := by
  ext m n
  simp

@[simp]
theorem weightLayer_sub {L d : ℕ} (α β : ParamSpace L d) (k : Fin L) :
    weightLayer (α - β) k = weightLayer α k - weightLayer β k := by
  ext m n
  simp

@[simp]
theorem weightLayer_smul {L d : ℕ} (c : ℝ) (α : ParamSpace L d) (k : Fin L) :
    weightLayer (c • α) k = c • weightLayer α k := by
  ext m n
  simp

/-- Continuous linear map extracting layer `k`'s weight entry `(m, n)` from `ParamSpace L d`. -/
def paramCoordCLM {L d : ℕ} (k : Fin L) (m n : Fin d) : ParamSpace L d →L[ℝ] ℝ :=
  EuclideanSpace.proj (k, m, n)

/-- Definitional expansion of `paramCoordCLM`. -/
theorem paramCoordCLM_def {L d : ℕ} (k : Fin L) (m n : Fin d) :
    paramCoordCLM k m n = (EuclideanSpace.proj (k, m, n) : ParamSpace L d →L[ℝ] ℝ) := by
  rfl

@[simp]
theorem paramCoordCLM_apply {L d : ℕ} (α : ParamSpace L d) (k : Fin L) (m n : Fin d) :
    paramCoordCLM k m n α = α (k, m, n) := by
  rfl

/-- Squared Frobenius norm of `weightLayer α k` equals the sum of squared coordinates in layer `k`.
-/
theorem frobenius_norm_weightLayer_sq {L d : ℕ} (α : ParamSpace L d) (k : Fin L) :
    ‖weightLayer α k‖ ^ 2 = ∑ m : Fin d, ∑ n : Fin d, (α (k, m, n)) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- Squared Euclidean norm on `ParamSpace L d` splits as the sum of squared layerwise Frobenius
norms. -/
theorem norm_paramSpace_sq {L d : ℕ} (α : ParamSpace L d) :
    ‖α‖ ^ 2 = ∑ k : Fin L, ‖weightLayer α k‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [frobenius_norm_weightLayer_sq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Frobenius inner product of layer `k` matches coordinate sum. -/
theorem inner_weightLayer_eq_sum {L d : ℕ} (α β : ParamSpace L d) (k : Fin L) :
    @inner ℝ (Matrix (Fin d) (Fin d) ℝ) _ (weightLayer α k) (weightLayer β k) =
      ∑ m : Fin d, ∑ n : Fin d, α (k, m, n) * β (k, m, n) :=
  Matrix.frobenius_real_inner_eq_sum_mul _ _

/-- Real inner product on `ParamSpace L d` decomposes across layers. -/
theorem inner_paramSpace_eq_sum_layers {L d : ℕ} (α β : ParamSpace L d) :
    @inner ℝ (ParamSpace L d) _ α β =
      ∑ k : Fin L, @inner ℝ (Matrix (Fin d) (Fin d) ℝ) _ (weightLayer α k) (weightLayer β k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_prod_type, inner_weightLayer_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Inner product with `singleLayerParam k M` picks out layer `k`. -/
theorem inner_singleLayerParam_right {L d : ℕ} (α : ParamSpace L d) (k : Fin L)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    @inner ℝ (ParamSpace L d) _ α (singleLayerParam k M) =
      ∑ m : Fin d, ∑ n : Fin d, α (k, m, n) * M m n := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp [singleLayerParam_apply, mul_comm]
  · intro j _ hj
    simp [singleLayerParam_apply, hj]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Max layerwise Frobenius norm `‖α‖_{F,∞} := max_{k} ‖α_k‖_F` (in `ℝ≥0` coerced to `ℝ`). -/
def weightMaxFrobNorm {L d : ℕ} (α : ParamSpace L d) : ℝ :=
  ((Finset.univ.sup fun k : Fin L ↦ ‖weightLayer α k‖₊ : ℝ≥0) : ℝ)

/-- Definitional expansion of `weightMaxFrobNorm`. -/
theorem weightMaxFrobNorm_def {L d : ℕ} (α : ParamSpace L d) :
    weightMaxFrobNorm α = ((Finset.univ.sup fun k : Fin L ↦ ‖weightLayer α k‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- `weightMaxFrobNorm` is nonnegative. -/
theorem weightMaxFrobNorm_nonneg {L d : ℕ} (α : ParamSpace L d) : 0 ≤ weightMaxFrobNorm α := by
  rw [weightMaxFrobNorm_def]
  exact NNReal.coe_nonneg _

/-- Every layer's Frobenius norm is bounded by `weightMaxFrobNorm`. -/
theorem norm_weightLayer_le_weightMaxFrobNorm {L d : ℕ} (α : ParamSpace L d) (k : Fin L) :
    ‖weightLayer α k‖ ≤ weightMaxFrobNorm α := by
  rw [weightMaxFrobNorm_def, ← coe_nnNorm (weightLayer α k)]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j : Fin L ↦ ‖weightLayer α j‖₊) (Finset.mem_univ k))

/-- If every layer Frobenius norm is at most `C` (`0 ≤ C`), then `weightMaxFrobNorm α ≤ C`. -/
theorem weightMaxFrobNorm_le_of_forall {L d : ℕ} {α : ParamSpace L d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : Fin L, ‖weightLayer α k‖ ≤ C) : weightMaxFrobNorm α ≤ C := by
  rw [weightMaxFrobNorm_def]
  let cnn : ℝ≥0 := ⟨C, hC⟩
  have hsup : (Finset.univ.sup fun k : Fin L ↦ ‖weightLayer α k‖₊) ≤ cnn := by
    refine Finset.sup_le fun k _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact h k
  exact NNReal.coe_le_coe.mpr hsup

/-- Total Frobenius norm is bounded by `√L * weightMaxFrobNorm α`. -/
theorem norm_paramSpace_le_sqrt_mul_weightMaxFrobNorm {L d : ℕ} (α : ParamSpace L d) :
    ‖α‖ ≤ Real.sqrt L * weightMaxFrobNorm α := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (weightMaxFrobNorm_nonneg α))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L), norm_paramSpace_sq]
  calc
    ∑ k : Fin L, ‖weightLayer α k‖ ^ 2
        ≤ ∑ _k : Fin L, weightMaxFrobNorm α ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_weightLayer_le_weightMaxFrobNorm α k) 2
    _ = (L : ℝ) * weightMaxFrobNorm α ^ 2 := by simp

/-! ### 2. ResNet Forward Pass, Loss Function, and Gradient Descent -/

/-- Coordinatewise application `σ_d : ℝ^d → ℝ^d`, `(σ_d x)_m = σ (x_m)`. -/
def sigmaCoordwise {d : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun m ↦ σ (v m)

/-- Definitional expansion of `sigmaCoordwise`. -/
theorem sigmaCoordwise_def {d : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    sigmaCoordwise σ v = WithLp.toLp 2 fun m ↦ σ (v m) := by
  rfl

/-- Entrywise evaluation of `sigmaCoordwise`. -/
@[simp, grind =]
theorem sigmaCoordwise_apply {d : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    sigmaCoordwise σ v m = σ (v m) := by
  rfl

/-- Canonical scaling factor `δ_L = L^{-1/2}` (with `δ_0 = 0`). -/
def deltaScale (L : ℕ) : ℝ :=
  if L = 0 then 0 else (Real.sqrt L)⁻¹

/-- Definitional expansion of `deltaScale`. -/
theorem deltaScale_def (L : ℕ) : deltaScale L = if L = 0 then 0 else (Real.sqrt L)⁻¹ := by
  rfl

@[simp]
theorem deltaScale_of_pos {L : ℕ} (hL : 0 < L) : deltaScale L = (Real.sqrt L)⁻¹ := by
  simp [deltaScale_def, hL.ne']

/-- `deltaScale L` is nonnegative. -/
theorem deltaScale_nonneg (L : ℕ) : 0 ≤ deltaScale L := by
  rw [deltaScale_def]
  split_ifs <;> positivity

/-- For `0 < L`, `deltaScale L ^ 2 = (L : ℝ)⁻¹`. -/
theorem deltaScale_sq {L : ℕ} (hL : 0 < L) : deltaScale L ^ 2 = (L : ℝ)⁻¹ := by
  rw [deltaScale_of_pos hL, inv_pow, Real.sq_sqrt (Nat.cast_nonneg L)]

private def hiddenStateAux {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x
  | k + 1 =>
      let prev := hiddenStateAux σ δ α x k
      if hk : k < L then
        prev + δ • sigmaCoordwise σ (WithLp.toLp 2 ((weightLayer α ⟨k, hk⟩) *ᵥ prev.ofLp))
      else prev

/-- Hidden state `h_k^{x,(L)}(α) ∈ ℝ^d` at step `k : ℕ` (`0 ≤ k ≤ L`) with scaling `δ`. -/
def hiddenState {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  hiddenStateAux σ δ α x k

@[simp]
theorem hiddenState_zero {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) :
    hiddenState σ δ α x 0 = x := by
  rfl

/-- One-step forward recurrence `h_{k+1} = h_k + δ σ_d(α_k h_k)` for `k < L`. -/
theorem hiddenState_succ {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < L) :
    hiddenState σ δ α x (k + 1) =
      hiddenState σ δ α x k +
        δ • sigmaCoordwise σ
          (WithLp.toLp 2 ((weightLayer α ⟨k, hk⟩) *ᵥ (hiddenState σ δ α x k).ofLp)) := by
  simp [hiddenState, hiddenStateAux, hk]

/-- Stability beyond layer `L`: `h_{k+1} = h_k` for `L ≤ k`. -/
theorem hiddenState_succ_of_le {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : L ≤ k) :
    hiddenState σ δ α x (k + 1) = hiddenState σ δ α x k := by
  simp [hiddenState, hiddenStateAux, not_lt.mpr hk]

/-- Network output `ŷ_L(x, α) = h_L^{x,(L)}(α)`. -/
def resnetOutput {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hiddenState σ δ α x L

/-- Definitional expansion of `resnetOutput`. -/
theorem resnetOutput_def {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) :
    resnetOutput σ δ α x = hiddenState σ δ α x L := by
  rfl

/-- Per-sample squared-error loss `ℓ(y, ŷ) = (1/2) ‖y - ŷ‖₂²`. -/
def sampleLoss {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - yHat‖ ^ 2

/-- Definitional expansion of `sampleLoss`. -/
theorem sampleLoss_def {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) :
    sampleLoss y yHat = (1 / 2 : ℝ) * ‖y - yHat‖ ^ 2 := by
  rfl

/-- `sampleLoss` is nonnegative. -/
theorem sampleLoss_nonneg {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sampleLoss y yHat := by
  rw [sampleLoss_def]
  positivity

/-- Empirical mean-squared error `J_L(α) = (1/N) ∑_{i=1}^N ℓ(y_i, ŷ_L(x_i, α))`. -/
def mseLoss {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, sampleLoss (y i) (resnetOutput σ δ α (x i))

/-- Definitional expansion of `mseLoss`. -/
theorem mseLoss_def {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) :
    mseLoss σ δ x y α = (N : ℝ)⁻¹ * ∑ i : Fin N, sampleLoss (y i) (resnetOutput σ δ α (x i)) := by
  rfl

/-- `mseLoss` is nonnegative. -/
theorem mseLoss_nonneg {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) :
    0 ≤ mseLoss σ δ x y α := by
  rw [mseLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ sampleLoss_nonneg _ _)

/-- Single gradient descent step `α̃ = α - η ∇J_L(α)`. -/
def gradStep {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℝ) (α : ParamSpace L d) : ParamSpace L d :=
  α - η • ∇ (mseLoss σ δ x y) α

/-- Definitional expansion of `gradStep`. -/
theorem gradStep_def {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℝ) (α : ParamSpace L d) :
    gradStep σ δ x y η α = α - η • ∇ (mseLoss σ δ x y) α := by
  rfl

/-- Gradient descent trajectory `A^{(L)}(t)` with learning rate schedule `η(t)`. -/
def gdTrajectory {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α₀ : ParamSpace L d) :
    ℕ → ParamSpace L d
  | 0 => α₀
  | t + 1 => gradStep σ δ x y (η t) (gdTrajectory σ δ x y η α₀ t)

@[simp]
theorem gdTrajectory_zero {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α₀ : ParamSpace L d) :
    gdTrajectory σ δ x y η α₀ 0 = α₀ := by
  rfl

@[simp]
theorem gdTrajectory_succ {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α₀ : ParamSpace L d) (t : ℕ) :
    gdTrajectory σ δ x y η α₀ (t + 1) =
      gradStep σ δ x y (η t) (gdTrajectory σ δ x y η α₀ t) := by
  rfl

/-! ### 3. Assumption 1 and the `tanh` Witness -/

/-- Assumption 1(i): smooth activation `σ ∈ C²(ℝ)` with `σ'(0) = 1`, `|σ(z)| ≤ |z|`,
`|σ'(z)| ≤ 1`, and `|σ''(z)| ≤ 1` for all `z ∈ ℝ`. -/
structure IsSmoothActivation (σ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 σ
  deriv_zero : deriv σ 0 = 1
  abs_le : ∀ z : ℝ, |σ z| ≤ |z|
  abs_deriv_le : ∀ z : ℝ, |deriv σ z| ≤ 1
  abs_secondDeriv_le : ∀ z : ℝ, |iteratedDeriv 2 σ z| ≤ 1

/-- From Assumption 1(i), `σ(0) = 0`. -/
theorem IsSmoothActivation.map_zero {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ) : σ 0 = 0 := by
  have := hσ.abs_le 0
  simpa using this

/-- From Assumption 1(i), `σ'` is `1`-Lipschitz: `|σ'(u) - σ'(v)| ≤ |u - v|`. -/
theorem IsSmoothActivation.abs_deriv_sub_le {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ) (u v : ℝ) :
    |deriv σ u - deriv σ v| ≤ |u - v| := by
  have hd : ∀ z, DifferentiableAt ℝ (deriv σ) z := fun z ↦
    (hσ.contDiff.differentiable_deriv_two).differentiableAt
  have hbound : ∀ z ∈ Set.univ, ‖deriv (deriv σ) z‖ ≤ (1 : ℝ) := fun z _ ↦ by
    have h2 : deriv (deriv σ) z = iteratedDeriv 2 σ z := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
    rw [h2]
    exact Real.norm_eq_abs _ ▸ hσ.abs_secondDeriv_le z
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hd z) hbound
    (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs, one_mul] using hmv

/-- From Assumption 1(i), `|σ'(z) - 1| ≤ |z|`. -/
theorem IsSmoothActivation.abs_deriv_sub_one_le {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ) (z : ℝ) :
    |deriv σ z - 1| ≤ |z| := by
  simpa [hσ.deriv_zero] using hσ.abs_deriv_sub_le z 0

/-- From Assumption 1(i), `|σ(z) - z| ≤ z²` (in fact `≤ (1/2) z²`). -/
theorem IsSmoothActivation.abs_sub_self_le_sq {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ) (z : ℝ) :
    |σ z - z| ≤ z ^ 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ σ u - u) (deriv σ t - 1) t := fun t ↦
    ((hσ.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt).sub
      (hasDerivAt_id t)
  have heq : σ z - z = ∫ t in (0 : ℝ)..z, (deriv σ t - 1) := by
    have hint : IntervalIntegrable (fun t ↦ deriv σ t - 1) MeasureTheory.volume 0 z :=
      ((hσ.contDiff.continuous_deriv (by norm_num)).sub continuous_const).intervalIntegrable 0 z
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint
    simpa [hσ.map_zero] using hftc.symm
  rw [heq]
  have hle : |∫ t in (0 : ℝ)..z, (deriv σ t - 1)| ≤ |∫ t in (0 : ℝ)..z, (|t|)| := by
    have hcont : Continuous (fun t : ℝ ↦ |t|) := continuous_abs
    rcases le_total 0 z with hz | hz
    · calc
        |∫ t in (0 : ℝ)..z, (deriv σ t - 1)|
            ≤ ∫ t in (0 : ℝ)..z, |deriv σ t - 1| :=
              intervalIntegral.abs_integral_le_integral_abs hz
        _ ≤ ∫ t in (0 : ℝ)..z, (|t|) :=
              intervalIntegral.integral_mono_on hz
                (((hσ.contDiff.continuous_deriv (by norm_num)).sub
                  continuous_const).abs.intervalIntegrable 0 z)
                (hcont.intervalIntegrable 0 z)
                fun t _ ↦ hσ.abs_deriv_sub_one_le t
        _ = |∫ t in (0 : ℝ)..z, (|t|)| :=
              (abs_of_nonneg (intervalIntegral.integral_nonneg hz fun _ _ ↦ abs_nonneg _)).symm
    · have hsym1 : ∫ t in (0 : ℝ)..z, (deriv σ t - 1) =
          -∫ t in z..(0 : ℝ), (deriv σ t - 1) :=
        intervalIntegral.integral_symm z 0
      have hsym2 : ∫ t in (0 : ℝ)..z, (|t|) = -∫ t in z..(0 : ℝ), (|t|) :=
        intervalIntegral.integral_symm z 0
      rw [hsym1, abs_neg, hsym2, abs_neg]
      calc
        |∫ t in z..(0 : ℝ), (deriv σ t - 1)|
            ≤ ∫ t in z..(0 : ℝ), |deriv σ t - 1| :=
              intervalIntegral.abs_integral_le_integral_abs hz
        _ ≤ ∫ t in z..(0 : ℝ), (|t|) :=
              intervalIntegral.integral_mono_on hz
                (((hσ.contDiff.continuous_deriv (by norm_num)).sub
                  continuous_const).abs.intervalIntegrable z 0)
                (hcont.intervalIntegrable z 0)
                fun t _ ↦ hσ.abs_deriv_sub_one_le t
        _ = |∫ t in z..(0 : ℝ), (|t|)| :=
              (abs_of_nonneg (intervalIntegral.integral_nonneg hz fun _ _ ↦ abs_nonneg _)).symm
  refine hle.trans ?_
  rcases le_total 0 z with hz | hz
  · have hpos : ∫ t in (0 : ℝ)..z, |t| = z ^ 2 / 2 := by
      calc
        ∫ t in (0 : ℝ)..z, |t|
            = ∫ t in (0 : ℝ)..z, t := intervalIntegral.integral_congr fun t ht ↦
              abs_of_nonneg ((Set.uIcc_of_le hz ▸ ht).1)
        _ = z ^ 2 / 2 := by
              have hid : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := fun t ↦ by
                have h := (hasDerivAt_pow 2 t).div_const 2
                convert h using 1
                ring
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hid t)
                (continuous_id.intervalIntegrable 0 z)
              simpa using hftc
    rw [hpos, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg z]
  · have hneg : ∫ t in (0 : ℝ)..z, |t| = -(z ^ 2 / 2) := by
      have hid : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-t) t := fun t ↦ by
        have h := ((hasDerivAt_pow 2 t).div_const 2).neg
        convert h using 1
        ring
      have hsym : ∫ t in (0 : ℝ)..z, |t| = -∫ t in z..(0 : ℝ), |t| :=
        intervalIntegral.integral_symm z 0
      calc
        ∫ t in (0 : ℝ)..z, |t|
            = -∫ t in z..(0 : ℝ), |t| := hsym
        _ = -∫ t in z..(0 : ℝ), (-t) := by
              congr 1
              refine intervalIntegral.integral_congr fun t ht ↦
                abs_of_nonpos ((Set.uIcc_of_le hz ▸ ht).2)
        _ = -(0 - -(z ^ 2 / 2)) := by
              congr 1
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hid t)
                (continuous_neg.intervalIntegrable z 0)
              simpa using hftc
        _ = -(z ^ 2 / 2) := by ring
    rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg z]

/-- Witness that `Real.tanh` satisfies Assumption 1(i). -/
theorem tanh_isSmoothActivation : IsSmoothActivation Real.tanh where
  contDiff := Real.contDiff_tanh
  deriv_zero := by simp [Real.deriv_tanh]
  abs_le z := by
    have hd : ∀ t ∈ Set.univ, ‖deriv Real.tanh t‖ ≤ (1 : ℝ) := fun t _ ↦ by
      rw [Real.deriv_tanh, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_le_one (by positivity)]
      exact one_le_pow₀ (Real.one_le_cosh t)
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (Real.hasDerivAt_tanh t).differentiableAt) hd
      (Set.mem_univ 0) (Set.mem_univ z)
    simpa [Real.norm_eq_abs] using hmv
  abs_deriv_le z := by
    rw [Real.deriv_tanh, abs_of_pos (by positivity), div_le_one (by positivity)]
    exact one_le_pow₀ (Real.one_le_cosh z)
  abs_secondDeriv_le z := by
    have hd2 : HasDerivAt (deriv Real.tanh) (-2 * Real.tanh z * (1 / Real.cosh z ^ 2)) z := by
      have hfn : deriv Real.tanh = fun t ↦ 1 - Real.tanh t ^ 2 := by
        ext t
        rw [Real.deriv_tanh, Real.one_sub_tanh_sq]
      rw [hfn]
      have h := ((Real.hasDerivAt_tanh z).pow 2).const_sub (1 : ℝ)
      convert h using 1
      rw [← Real.one_sub_tanh_sq z]
      ring
    have hiter : iteratedDeriv 2 Real.tanh z = -2 * Real.tanh z * (1 - Real.tanh z ^ 2) := by
      rw [iteratedDeriv_succ', iteratedDeriv_one, hd2.deriv, Real.one_sub_tanh_sq]
    rw [hiter, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have ht1 : |Real.tanh z| ≤ 1 := (Real.abs_tanh_lt_one z).le
    have hsq : |Real.tanh z| ^ 2 = Real.tanh z ^ 2 := sq_abs _
    have ht2 : 0 ≤ 1 - Real.tanh z ^ 2 := by
      rw [← hsq]
      nlinarith [ht1, abs_nonneg (Real.tanh z)]
    rw [abs_of_nonneg ht2, ← hsq]
    set u := |Real.tanh z|
    have hu0 : 0 ≤ u := abs_nonneg _
    nlinarith [sq_nonneg (u - 1 / 2), sq_nonneg u, mul_nonneg hu0 (sq_nonneg (1 - u))]

/-- Assumption 1(iii): unit-norm and separated training data. -/
structure IsSeparatedUnitData {N d : ℕ} (c₀ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) : Prop where
  norm_x : ∀ i : Fin N, ‖x i‖ = 1
  norm_y : ∀ i : Fin N, ‖y i‖ = 1
  inner_le : ∀ i j : Fin N, i ≠ j →
    |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j)| ≤ (8 * (N : ℝ))⁻¹ * Real.exp (-4 * c₀)

/-- Assumption 1(iv): initialization with `O(1/L)` rowwise Euclidean norms. -/
def HasSmallInitWeights {L d : ℕ} (N : ℕ) (c₀ : ℝ) (α₀ : ParamSpace L d) : Prop :=
  ∀ (k : Fin L) (m : Fin d),
    ‖WithLp.toLp 2 ((weightLayer α₀ k) m)‖ ≤
      (2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹

/-- Definitional characterization of `HasSmallInitWeights`. -/
theorem hasSmallInitWeights_def {L d : ℕ} (N : ℕ) (c₀ : ℝ) (α₀ : ParamSpace L d) :
    HasSmallInitWeights N c₀ α₀ ↔ ∀ (k : Fin L) (m : Fin d),
      ‖WithLp.toLp 2 ((weightLayer α₀ k) m)‖ ≤
        (2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹ :=
  Iff.rfl

/-- Rowwise initialization bound implies layerwise Frobenius norm bound. -/
theorem norm_weightLayer_le_of_hasSmallInitWeights {N L d : ℕ} {c₀ : ℝ} {α₀ : ParamSpace L d}
    (hinit : HasSmallInitWeights N c₀ α₀) (k : Fin L) :
    ‖weightLayer α₀ k‖ ≤
      (2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹ := by
  by_cases hd : d = 0
  · subst hd
    have hzero : weightLayer α₀ k = 0 := by ext m; exact Fin.elim0 m
    rw [hzero, norm_zero]
    positivity
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frobenius_norm_weightLayer_sq]
    have hrow : ∀ m : Fin d, ∑ n : Fin d, (α₀ (k, m, n)) ^ 2 ≤
        ((2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) ^ 2 := fun m ↦ by
      have hrow_sq : ∑ n : Fin d, (α₀ (k, m, n)) ^ 2 =
          ‖WithLp.toLp 2 ((weightLayer α₀ k) m)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [weightLayer_apply]
      rw [hrow_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hinit k m) 2
    calc
      ∑ m : Fin d, ∑ n : Fin d, (α₀ (k, m, n)) ^ 2
          ≤ ∑ _m : Fin d,
              ((2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun m _ ↦ hrow m
      _ = (d : ℝ) *
            ((2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) ^ 2 := by simp
      _ = ((2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) ^ 2 := by
          have hd_half : ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (d : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hdpos.le]
            norm_num
            rw [Real.rpow_neg_one]
          calc
            (d : ℝ) * ((2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (d : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) ^ 2
                = (d : ℝ) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 *
                    ((2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
                      Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) ^ 2 := by ring
            _ = (d : ℝ) * (d : ℝ)⁻¹ * _ := by rw [hd_half]
            _ = _ := by rw [mul_inv_cancel₀ hdpos.ne', one_mul]

/-- Assumption 1(v): small initial loss `J_L(A(0)) ≤ 2^{-15} 3^{-2} N^{-2} d^{-1} c₀² e^{-8.2 c₀}`.
-/
def HasSmallInitialLoss {N L d : ℕ} (σ : ℝ → ℝ) (c₀ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α₀ : ParamSpace L d) : Prop :=
  mseLoss σ (deltaScale L) x y α₀ ≤
    (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
      (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀)

/-- Definitional characterization of `HasSmallInitialLoss`. -/
theorem hasSmallInitialLoss_def {N L d : ℕ} (σ : ℝ → ℝ) (c₀ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α₀ : ParamSpace L d) :
    HasSmallInitialLoss σ c₀ x y α₀ ↔
      mseLoss σ (deltaScale L) x y α₀ ≤
        (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
          (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀) :=
  Iff.rfl

/-! ### 4. Auxiliary Matrix Inequalities (`app:lemma_spectral_frobenius`,
`app:lemma_product_matrix`) -/

section MatrixAux
open scoped Matrix.Norms.L2Operator

/-- Appendix Lemma `app:lemma_spectral_frobenius`: `‖A B‖_F ≤ ‖A‖₂ ‖B‖_F`. -/
theorem frobenius_norm_mul_le_l2_opNorm_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    @Norm.norm (Matrix m p ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm (A * B) ≤
      ‖A‖ * @Norm.norm (Matrix n p ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm B := by
  have hcol : ∀ j : p,
      ∑ i : m, ((A * B) i j) ^ 2 ≤ ‖A‖ ^ 2 * ∑ r : n, (B r j) ^ 2 := fun j ↦ by
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun r ↦ B r j)
    let w : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (A *ᵥ v.ofLp)
    have hv : ‖v‖ ^ 2 = ∑ r : n, (B r j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hw : ‖w‖ ^ 2 = ∑ i : m, ((A * B) i j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, Matrix.mulVec, Matrix.mul_apply, dotProduct, v]
    rw [← hw, ← hv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2
  have hAB : @Norm.norm (Matrix m p ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm (A * B) =
      Real.sqrt (∑ j : p, ∑ i : m, ((A * B) i j) ^ 2) := by
    change (open scoped Matrix.Norms.Frobenius in ‖A * B‖) = _
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Finset.sum_comm]
    simp
  have hB : @Norm.norm (Matrix n p ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm B =
      Real.sqrt (∑ j : p, ∑ r : n, (B r j) ^ 2) := by
    change (open scoped Matrix.Norms.Frobenius in ‖B‖) = _
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Finset.sum_comm]
    simp
  rw [hAB, hB]
  have hsq_le :
      (Real.sqrt (∑ j : p, ∑ i : m, ((A * B) i j) ^ 2)) ^ 2 ≤
        (@Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A *
          Real.sqrt (∑ j : p, ∑ r : n, (B r j) ^ 2)) ^ 2 := by
    rw [mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hcol j
  have hAnon : 0 ≤ ‖A‖ := by
    change 0 ≤ @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A
    exact @norm_nonneg _
      Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup A
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hAnon (Real.sqrt_nonneg _))).mp hsq_le

/-- Reverse triangle lower bound for `(I_d + A) x`: `‖(I_d + A) x‖₂ ≥ (1 - ‖A‖₂) ‖x‖₂`
without needing `‖A‖₂ < 1`. -/
theorem norm_one_add_toEuclideanCLM_ge {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 - ‖A‖) * ‖x‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) + A) x‖ := by
  have hx :
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) + A) x =
        x + Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x := by
    simp
  rw [hx]
  have htri : ‖x‖ - ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x‖ ≤
      ‖x + Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x‖ := by
    simpa using norm_sub_norm_le x (-Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x)
  have hAx : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x‖ ≤ ‖A‖ * ‖x‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A]
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm x
  linarith

/-- Appendix Lemma `app:lemma_product_matrix`: for `A : Fin L → Matrix (Fin d) (Fin d) ℝ` with
`‖A_k‖₂ < 1` for each `k`, `‖(∏_{k} (I_d + A_k)) x‖₂ ≥ ‖x‖₂ ∏_{k} (1 - ‖A_k‖₂)`. -/
theorem norm_prod_one_add_mulVec_ge {L d : ℕ} (A : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ k : Fin L, ‖A k‖ < 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ * ∏ k : Fin L, (1 - ‖A k‖) ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (List.ofFn (fun k : Fin L ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + A k)).prod x‖ := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    have hprod : List.ofFn (fun k : Fin (L + 1) ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + A k) =
        ((1 : Matrix (Fin d) (Fin d) ℝ) + A 0) ::
          List.ofFn (fun k : Fin L ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + A k.succ) :=
      List.ofFn_succ
    rw [hprod, List.prod_cons, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have h1 := norm_one_add_toEuclideanCLM_ge (A 0)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (List.ofFn fun k : Fin L ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + A k.succ).prod x)
    have h0 : 0 ≤ 1 - ‖A 0‖ := sub_nonneg.mpr (hA 0).le
    have hih := ih (fun k ↦ A k.succ) (fun k ↦ hA k.succ)
    rw [Fin.prod_univ_succ]
    calc
      ‖x‖ * ((1 - ‖A 0‖) * ∏ k : Fin L, (1 - ‖A k.succ‖))
          = (1 - ‖A 0‖) * (‖x‖ * ∏ k : Fin L, (1 - ‖A k.succ‖)) := by ring
      _ ≤ (1 - ‖A 0‖) * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (List.ofFn fun k : Fin L ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + A k.succ).prod x‖ :=
          mul_le_mul_of_nonneg_left hih h0
      _ ≤ _ := h1

end MatrixAux

/-! ### 5. Repaired Second-Order Hessian Taylor Lemma and Discrete Grönwall Inequalities -/

/-- Repaired Appendix Lemma `hessian-lemma`: if `f ∈ C²(E)` satisfies `‖D²f(z)‖ ≤ H_∞` on the
open ball `{z : ‖z‖ < R}`, and `‖x₀‖ < R`, `‖x‖ < R`, then
`|f(x) - f(x₀) - ⟪∇f(x₀), x - x₀⟫| ≤ (H_∞ / 2) ‖x - x₀‖²`. -/
theorem abs_sub_sub_inner_gradient_le_of_hessian_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {R Hinf : ℝ} (hhess : ∀ z : E, ‖z‖ < R → ‖fderiv ℝ (∇ f) z‖ ≤ Hinf)
    {x₀ x : E} (hx₀ : ‖x₀‖ < R) (hx : ‖x‖ < R) :
    |f x - f x₀ - @inner ℝ E _ (∇ f x₀) (x - x₀)| ≤ (Hinf / 2) * ‖x - x₀‖ ^ 2 := by
  let v := x - x₀
  let γ : ℝ → E := fun t ↦ x₀ + t • v
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < R := fun t ht ↦ by
    have hconv : γ t = (1 - t) • x₀ + t • x := by
      dsimp [γ, v]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hconv]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc
      ‖(1 - t) • x₀ + t • x‖ ≤ ‖(1 - t) • x₀‖ + ‖t • x‖ := norm_add_le _ _
      _ = (1 - t) * ‖x₀‖ + t * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ < (1 - t) * R + t * R := by
          rcases eq_or_lt_of_le ht0 with rfl | ht0'
          · simpa using hx₀
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1'
            · simpa using hx
            · exact add_lt_add
                (mul_lt_mul_of_pos_left hx₀ (sub_pos.mpr ht1'))
                (mul_lt_mul_of_pos_left hx ht0')
      _ = R := by ring
  have hf_diff : ∀ z : E, DifferentiableAt ℝ f z := fun z ↦
    (hf.differentiable (by norm_num)).differentiableAt
  have hgrad_contDiff : ContDiff ℝ 1 (∇ f) := hf.gradient_right (m := 1) le_rfl
  have hgrad_diff : ∀ z : E, DifferentiableAt ℝ (∇ f) z := fun z ↦
    (hgrad_contDiff.differentiable one_ne_zero).differentiableAt
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h := (hasDerivAt_id t).smul_const v
    simpa [γ] using h.const_add x₀
  have hftc : f x - f x₀ = ∫ t in (0 : ℝ)..1, @inner ℝ E _ (∇ f (γ t)) v := by
    have hcomp : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) (@inner ℝ E _ (∇ f (γ t)) v) t := fun t ↦ by
      have h1 : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) v) t :=
        ((hf_diff (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
      rw [← inner_gradient_left] at h1
      exact h1
    have hint : IntervalIntegrable (fun t ↦ @inner ℝ E _ (∇ f (γ t)) v)
        MeasureTheory.volume 0 1 :=
      ((hgrad_contDiff.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
        ).intervalIntegrable 0 1
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp t) hint
    simpa [γ, v] using hres.symm
  have hsub : f x - f x₀ - @inner ℝ E _ (∇ f x₀) v =
      ∫ t in (0 : ℝ)..1, (@inner ℝ E _ (∇ f (γ t)) v - @inner ℝ E _ (∇ f x₀) v) := by
    rw [hftc, intervalIntegral.integral_sub]
    · simp
    · exact ((hgrad_contDiff.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
        ).intervalIntegrable 0 1
    · exact continuous_const.intervalIntegrable 0 1
  rw [hsub]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |@inner ℝ E _ (∇ f (γ t)) v - @inner ℝ E _ (∇ f x₀) v| ≤ Hinf * t * ‖v‖ ^ 2 :=
    fun t ht ↦ by
      rw [← inner_sub_left]
      have hcs : |@inner ℝ E _ (∇ f (γ t) - ∇ f x₀) v| ≤ ‖∇ f (γ t) - ∇ f x₀‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
      have hlip : ‖∇ f (γ t) - ∇ f x₀‖ ≤ Hinf * ‖γ t - x₀‖ := by
        have hsub_seg : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖γ s‖ < R := fun s hs ↦
          hγ_ball s ⟨hs.1, hs.2.trans ht.2⟩
        have hd_seg : ∀ s ∈ Set.Icc (0 : ℝ) t,
            HasDerivAt (fun u ↦ ∇ f (γ u)) (fderiv ℝ (∇ f) (γ s) v) s := fun s _ ↦
          ((hgrad_diff (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
        have hbd_seg : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖fderiv ℝ (∇ f) (γ s) v‖ ≤ Hinf * ‖v‖ :=
          fun s hs ↦ by
            refine ((fderiv ℝ (∇ f) (γ s)).le_opNorm v).trans ?_
            exact mul_le_mul_of_nonneg_right (hhess (γ s) (hsub_seg s hs)) (norm_nonneg v)
        have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs ↦ (hd_seg s hs).hasDerivWithinAt) (fun s hs ↦ hbd_seg s ⟨hs.1, hs.2.le⟩)
          t ⟨ht.1, le_rfl⟩
        have hγ0 : γ 0 = x₀ := by simp [γ]
        have hnorm_v : ‖γ t - x₀‖ = t * ‖v‖ := by
          simp [γ, norm_smul, Real.norm_of_nonneg ht.1]
        rw [hγ0] at hmv
        rw [hnorm_v]
        have hmv' : ‖∇ f (γ t) - ∇ f x₀‖ ≤ Hinf * ‖v‖ * (t - 0) := hmv
        nlinarith
      have hγnorm : ‖γ t - x₀‖ = t * ‖v‖ := by
        simp [γ, norm_smul, Real.norm_of_nonneg ht.1]
      calc
        |@inner ℝ E _ (∇ f (γ t) - ∇ f x₀) v|
            ≤ ‖∇ f (γ t) - ∇ f x₀‖ * ‖v‖ := hcs
        _ ≤ (Hinf * ‖γ t - x₀‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
        _ = Hinf * t * ‖v‖ ^ 2 := by rw [hγnorm]; ring
  calc
    |∫ t in (0 : ℝ)..1, (@inner ℝ E _ (∇ f (γ t)) v - @inner ℝ E _ (∇ f x₀) v)|
        ≤ ∫ t in (0 : ℝ)..1, |@inner ℝ E _ (∇ f (γ t)) v - @inner ℝ E _ (∇ f x₀) v| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, Hinf * t * ‖v‖ ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one
            ((((hgrad_contDiff.continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))).inner
                continuous_const).sub continuous_const).abs.intervalIntegrable 0 1)
            (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1)
            fun t ht ↦ hbound t ht
    _ = (Hinf / 2) * ‖v‖ ^ 2 := by
          have hint1 : ∫ t in (0 : ℝ)..1, Hinf * t * ‖v‖ ^ 2 =
              (Hinf * ‖v‖ ^ 2) * ∫ t in (0 : ℝ)..1, t := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext t; ring
          have hint2 : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
            have hid : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := fun t ↦ by
              have h := (hasDerivAt_pow 2 t).div_const 2
              convert h using 1
              ring
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hid t)
              (continuous_id.intervalIntegrable 0 1)
            simpa using hftc
          rw [hint1, hint2]
          ring

/-- Appendix Lemma `lemma:gronwall` `(i)`: discrete linear Grönwall recurrence with positive
multiplicative factors `u_n > 0`. -/
theorem gronwall_linear {u v e : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, e (n + 1) ≤ u n * e n + v n) (n : ℕ) :
    e n ≤ (∏ i ∈ Finset.range n, u i) * e 0 +
      ∑ i ∈ Finset.range n, (∏ j ∈ Finset.Ico (i + 1) n, u j) * v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hun : 0 ≤ u n := (hu n).le
    have hstep_n := hstep n
    have hmul := mul_le_mul_of_nonneg_left ih hun
    calc
      e (n + 1) ≤ u n * e n + v n := hstep_n
      _ ≤ u n * ((∏ i ∈ Finset.range n, u i) * e 0 +
            ∑ i ∈ Finset.range n, (∏ j ∈ Finset.Ico (i + 1) n, u j) * v i) + v n := by
          linarith [hmul]
      _ = (∏ i ∈ Finset.range (n + 1), u i) * e 0 +
            ∑ i ∈ Finset.range (n + 1), (∏ j ∈ Finset.Ico (i + 1) (n + 1), u j) * v i := by
          rw [Finset.prod_range_succ, Finset.sum_range_succ]
          have hIco : Finset.Ico (n + 1) (n + 1) = ∅ := Finset.Ico_self _
          rw [hIco, Finset.prod_empty, one_mul]
          have hsum : u n * ∑ i ∈ Finset.range n, (∏ j ∈ Finset.Ico (i + 1) n, u j) * v i =
              ∑ i ∈ Finset.range n, (∏ j ∈ Finset.Ico (i + 1) (n + 1), u j) * v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hin : i + 1 ≤ n := Finset.mem_range.mp hi
            have hprod_step : (∏ j ∈ Finset.Ico (i + 1) n, u j) * u n =
                ∏ j ∈ Finset.Ico (i + 1) (n + 1), u j :=
              (Finset.prod_Ico_succ_top hin u).symm
            calc
              u n * ((∏ j ∈ Finset.Ico (i + 1) n, u j) * v i)
                  = ((∏ j ∈ Finset.Ico (i + 1) n, u j) * u n) * v i := by ring
              _ = (∏ j ∈ Finset.Ico (i + 1) (n + 1), u j) * v i := by rw [hprod_step]
          linarith [hsum]

/-- Appendix Lemma `lemma:gronwall` `(ii)` (typo fixed `u_n^{1/2} -> u_{n'}^{1/2}`, valid for
`g_n ≥ 0` and `w_n ≥ 0`): if `g_{n+1} ≤ u_n g_n + w_n √g_n`, then
`√g_n ≤ (∏_{i < n} √u_i) √g_0 + (1/2) ∑_{i < n} (∏_{i+1 ≤ j < n} √u_j) (w_i / √u_i)`. -/
theorem gronwall_sqrt {u w g : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hw : ∀ n, 0 ≤ w n)
    (hg : ∀ n, 0 ≤ g n) (hstep : ∀ n, g (n + 1) ≤ u n * g n + w n * Real.sqrt (g n)) (n : ℕ) :
    Real.sqrt (g n) ≤ (∏ i ∈ Finset.range n, Real.sqrt (u i)) * Real.sqrt (g 0) +
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        (∏ j ∈ Finset.Ico (i + 1) n, Real.sqrt (u j)) * (w i / Real.sqrt (u i)) := by
  have hlin : ∀ k, Real.sqrt (g (k + 1)) ≤
      Real.sqrt (u k) * Real.sqrt (g k) + (1 / 2 : ℝ) * (w k / Real.sqrt (u k)) := fun k ↦ by
    have huk : 0 < Real.sqrt (u k) := Real.sqrt_pos.mpr (hu k)
    have hsq_u : Real.sqrt (u k) ^ 2 = u k := Real.sq_sqrt (hu k).le
    have hsq_g : Real.sqrt (g k) ^ 2 = g k := Real.sq_sqrt (hg k)
    have hsq_rhs :
        (Real.sqrt (u k) * Real.sqrt (g k) + (1 / 2 : ℝ) * (w k / Real.sqrt (u k))) ^ 2 =
          u k * g k + w k * Real.sqrt (g k) +
            ((1 / 2 : ℝ) * (w k / Real.sqrt (u k))) ^ 2 := by
      have hne : Real.sqrt (u k) ≠ 0 := huk.ne'
      calc
        (Real.sqrt (u k) * Real.sqrt (g k) + (1 / 2 : ℝ) * (w k / Real.sqrt (u k))) ^ 2
            = Real.sqrt (u k) ^ 2 * Real.sqrt (g k) ^ 2 +
                2 * (Real.sqrt (u k) * ((1 / 2 : ℝ) * (w k / Real.sqrt (u k)))) *
                  Real.sqrt (g k) +
                ((1 / 2 : ℝ) * (w k / Real.sqrt (u k))) ^ 2 := by ring
        _ = u k * g k + w k * Real.sqrt (g k) +
              ((1 / 2 : ℝ) * (w k / Real.sqrt (u k))) ^ 2 := by
            rw [hsq_u, hsq_g]
            have hmul : 2 * (Real.sqrt (u k) * ((1 / 2 : ℝ) * (w k / Real.sqrt (u k)))) = w k := by
              field_simp [hne]
            rw [hmul]
    have hcomp : g (k + 1) ≤
        (Real.sqrt (u k) * Real.sqrt (g k) + (1 / 2 : ℝ) * (w k / Real.sqrt (u k))) ^ 2 := by
      rw [hsq_rhs]
      exact (hstep k).trans (le_add_of_nonneg_right (sq_nonneg _))
    have hnonneg : 0 ≤ Real.sqrt (u k) * Real.sqrt (g k) + (1 / 2 : ℝ) * (w k / Real.sqrt (u k)) :=
      add_nonneg (mul_nonneg huk.le (Real.sqrt_nonneg _))
        (mul_nonneg (by positivity) (div_nonneg (hw k) huk.le))
    exact Real.sqrt_le_iff.mpr ⟨hnonneg, hcomp⟩
  have hg_gron := gronwall_linear (e := fun k ↦ Real.sqrt (g k))
    (u := fun k ↦ Real.sqrt (u k)) (v := fun k ↦ (1 / 2 : ℝ) * (w k / Real.sqrt (u k)))
    (fun k ↦ Real.sqrt_pos.mpr (hu k)) hlin n
  refine hg_gron.trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Papers.arxiv_2204_07261
