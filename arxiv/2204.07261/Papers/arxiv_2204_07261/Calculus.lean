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

public import Papers.arxiv_2204_07261.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# ResNet Calculus: Layer Jacobians, Smoothness, and Exact Backpropagation Gradients

Euclidean operator-norm wrapper on square matrices, single-layer and backward-product Jacobians,
backpropagation sensitivity vectors, sub-network tail forward passes, `Cⁿ` smoothness of hidden
states and MSE loss, and exact coordinatewise backpropagation gradient identities.

## Main declarations

- `Papers.arxiv_2204_07261.l2OpNorm`, `Papers.arxiv_2204_07261.layerJac`,
  `Papers.arxiv_2204_07261.jacobianMat`, `Papers.arxiv_2204_07261.backpropSens`,
  `Papers.arxiv_2204_07261.tailState`:
  diamond-free spectral operator norm, single-layer Jacobian, backward Jacobian product
  `M_k = ∂h_L / ∂h_k`, backpropagation sensitivity `G_k = M_kᵀ (ŷ - y)`, and sub-network tail
  forward pass starting at layer `k`.
- `Papers.arxiv_2204_07261.contDiff_hiddenState`, `Papers.arxiv_2204_07261.contDiff_mseLoss`,
  `Papers.arxiv_2204_07261.hasFDerivAt_tailState_top`,
  `Papers.arxiv_2204_07261.hasGradientAt_tailState_sampleLoss`,
  `Papers.arxiv_2204_07261.hasGradientAt_sampleLoss`,
  `Papers.arxiv_2204_07261.hasGradientAt_mseLoss`,
  `Papers.arxiv_2204_07261.gradient_mseLoss_apply`,
  `Papers.arxiv_2204_07261.norm_gradient_mseLoss_layer_sq_eq`:
  `Cⁿ` regularity, state-space Jacobian and sensitivity derivatives, and exact backpropagation
  gradients.

## Source correspondence

Corresponds to `arXiv:2204.07261v4`:
- `sec/3_results.tex`: Jacobians `\eqref{eq:def_jacobians}`, sensitivity `\eqref{def_G}`, and
  bilinear layer-gradient norm expansion in the proof of Lemma `\ref{lemma:gradient-lower}`.
- `sec/appendix.tex`: Equations `\eqref{app:eq:def_M}` and `\eqref{app:eq:gradients}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. L2 Operator Norm Helper, Layer Jacobians, and Backpropagation Sensitivities -/

/-- Diamond-free Euclidean `ℓ₂` operator norm on `Matrix (Fin d) (Fin d) ℝ`, matching
`Matrix.instL2OpNormedAddCommGroup`. -/
def l2OpNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M

/-- Definitional expansion of `l2OpNorm`. -/
theorem l2OpNorm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm M =
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M := by
  rfl

section L2OpNormAPI
open scoped Matrix.Norms.L2Operator

/-- `l2OpNorm M` coincides with the operator norm of `Matrix.toEuclideanCLM M`. -/
theorem l2OpNorm_eq_norm_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm M = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ := by
  rw [l2OpNorm_def]; exact (Matrix.l2_opNorm_toEuclideanCLM M).symm

/-- `l2OpNorm` is nonnegative. -/
theorem l2OpNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ l2OpNorm M := by
  rw [l2OpNorm_eq_norm_toEuclideanCLM]; exact norm_nonneg _

/-- `l2OpNorm` of the identity matrix is at most `1`. -/
theorem l2OpNorm_one_le {d : ℕ} : l2OpNorm (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 := by
  rw [l2OpNorm_def]; exact Matrix.l2_opNorm_one_le

/-- Triangle inequality for `l2OpNorm`. -/
theorem l2OpNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm (A + B) ≤ l2OpNorm A + l2OpNorm B := by
  rw [l2OpNorm_eq_norm_toEuclideanCLM, l2OpNorm_eq_norm_toEuclideanCLM,
    l2OpNorm_eq_norm_toEuclideanCLM, map_add]
  exact norm_add_le _ _

/-- Subadditivity of `l2OpNorm` under subtraction. -/
theorem l2OpNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm (A - B) ≤ l2OpNorm A + l2OpNorm B := by
  rw [l2OpNorm_eq_norm_toEuclideanCLM, l2OpNorm_eq_norm_toEuclideanCLM,
    l2OpNorm_eq_norm_toEuclideanCLM, map_sub]
  exact norm_sub_le _ _

/-- Scalar homogeneity of `l2OpNorm`. -/
theorem l2OpNorm_smul {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm (c • M) = |c| * l2OpNorm M := by
  rw [l2OpNorm_eq_norm_toEuclideanCLM, l2OpNorm_eq_norm_toEuclideanCLM, map_smul, norm_smul,
    Real.norm_eq_abs]

/-- Submultiplicativity of `l2OpNorm`. -/
theorem l2OpNorm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  rw [l2OpNorm_def, l2OpNorm_def, l2OpNorm_def]; exact Matrix.l2_opNorm_mul A B

/-- Transpose invariance of `l2OpNorm`. -/
theorem l2OpNorm_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm Mᵀ = l2OpNorm M := by
  rw [l2OpNorm_def, l2OpNorm_def]; simpa using Matrix.l2_opNorm_conjTranspose M

/-- Operator norm bound for a diagonal matrix with entrywise bound `C ≥ 0`. -/
theorem l2OpNorm_diagonal_le {d : ℕ} {v : Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ m : Fin d, |v m| ≤ C) : l2OpNorm (Matrix.diagonal v) ≤ C := by
  rw [l2OpNorm_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun m ↦ Real.norm_eq_abs _ ▸ hv m

/-- Operator-norm vector bound via `Matrix.toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v‖ ≤ l2OpNorm M * ‖v‖ := by
  rw [l2OpNorm_eq_norm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm v

/-- Operator-norm vector bound via `WithLp.toLp 2 (M *ᵥ v.ofLp)`. -/
theorem norm_toLp_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ l2OpNorm M * ‖v‖ := by
  have h : WithLp.toLp 2 (M *ᵥ v.ofLp) = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v := by
    ext m; simp [Matrix.mulVec, dotProduct]
  rw [h]; exact norm_toEuclideanCLM_le M v

end L2OpNormAPI

open scoped Matrix.Norms.Frobenius

/-- The `ℓ₂` operator norm is bounded above by the Frobenius norm. -/
theorem l2OpNorm_le_frobenius {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    l2OpNorm M ≤ ‖M‖ := by
  rw [l2OpNorm_eq_norm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg v))).mp ?_
  have hfrob : ‖M‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm
  rw [mul_pow, hfrob, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)

/-- One-step layer Jacobian `∂h_{j+1}/∂h_j = I_d + δ diag(σ'(α_j h_j)) α_j`. -/
def layerJac {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin L) : Matrix (Fin d) (Fin d) ℝ :=
  1 + δ • (Matrix.diagonal
    (fun m ↦ deriv σ ((weightLayer α j *ᵥ (hiddenState σ δ α x j.1).ofLp) m)) *
      weightLayer α j)

/-- Definitional expansion of `layerJac`. -/
theorem layerJac_def {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    layerJac σ δ α x j =
      1 + δ • (Matrix.diagonal
        (fun m ↦ deriv σ ((weightLayer α j *ᵥ (hiddenState σ δ α x j.1).ofLp) m)) *
          weightLayer α j) := by
  rfl

/-- Entrywise evaluation of `layerJac`. -/
@[simp, grind =]
theorem layerJac_apply {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin L) (m n : Fin d) :
    layerJac σ δ α x j m n =
      (if m = n then 1 else 0) +
        δ * deriv σ ((weightLayer α j *ᵥ (hiddenState σ δ α x j.1).ofLp) m) *
          weightLayer α j m n := by
  simp [layerJac, Matrix.one_apply, Matrix.diagonal_mul, mul_assoc]

private def jacobianMatAux {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | r + 1, k =>
      if hk : k < L then jacobianMatAux σ δ α x r (k + 1) * layerJac σ δ α x ⟨k, hk⟩ else 1

/-- Reverse product Jacobian `M_k = ∂h_L / ∂h_k` (`M_L = I_d`). -/
def jacobianMat {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  jacobianMatAux σ δ α x (L - k) k

/-- For `L ≤ k`, `jacobianMat σ δ α x k = 1`. -/
theorem jacobianMat_of_le {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : L ≤ k) :
    jacobianMat σ δ α x k = 1 := by
  simp [jacobianMat, jacobianMatAux, Nat.sub_eq_zero_of_le hk]

/-- Recurrence for `k < L`: `M_k = M_{k+1} * layerJac_k`. -/
theorem jacobianMat_lt {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < L) :
    jacobianMat σ δ α x k =
      jacobianMat σ δ α x (k + 1) * layerJac σ δ α x ⟨k, hk⟩ := by
  have hsub : L - k = (L - (k + 1)) + 1 := by omega
  simp only [jacobianMat, hsub, jacobianMatAux, hk, dite_true]

/-- Backpropagation sensitivity `G_k^{x,y} = M_kᵀ (ŷ - y)`. -/
def backpropSens {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((jacobianMat σ δ α x k)ᵀ *ᵥ (resnetOutput σ δ α x - y).ofLp)

/-- Definitional expansion of `backpropSens`. -/
theorem backpropSens_def {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    backpropSens σ δ α x y k =
      WithLp.toLp 2 ((jacobianMat σ δ α x k)ᵀ *ᵥ (resnetOutput σ δ α x - y).ofLp) := by
  rfl

/-- Coordinate evaluation of `backpropSens`. -/
@[simp, grind =]
theorem backpropSens_apply {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (m : Fin d) :
    backpropSens σ δ α x y k m =
      ((jacobianMat σ δ α x k)ᵀ *ᵥ (resnetOutput σ δ α x - y).ofLp) m := by
  rfl

/-- Operator-norm bound on `backpropSens`: `‖G_k‖ ≤ ‖M_k‖₂ ‖ŷ - y‖`. -/
theorem norm_backpropSens_le_l2OpNorm {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖backpropSens σ δ α x y k‖ ≤
      l2OpNorm (jacobianMat σ δ α x k) * ‖resnetOutput σ δ α x - y‖ := by
  rw [backpropSens_def]
  exact (norm_toLp_mulVec_le (jacobianMat σ δ α x k)ᵀ _).trans_eq (by rw [l2OpNorm_transpose])

/-! ### 2. `ContDiff` Regularity and Exact Backpropagation Gradients -/

/-- Joint `ContDiff ℝ n` regularity of `hiddenState` in `(α, x)`. -/
theorem contDiff_hiddenState {L d : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ)
    (δ : ℝ) (k : ℕ) :
    ContDiff ℝ n (fun p : ParamSpace L d × EuclideanSpace ℝ (Fin d) ↦
      hiddenState σ δ p.1 p.2 k) := by
  induction k with
  | zero => simpa [hiddenState_zero] using contDiff_snd
  | succ k ih =>
    by_cases hk : k < L
    · have hstep :
          (fun p : ParamSpace L d × EuclideanSpace ℝ (Fin d) ↦
            hiddenState σ δ p.1 p.2 (k + 1)) =
            fun p ↦ hiddenState σ δ p.1 p.2 k + δ • sigmaCoordwise σ
              (WithLp.toLp 2 (weightLayer p.1 ⟨k, hk⟩ *ᵥ (hiddenState σ δ p.1 p.2 k).ofLp)) := by
        ext p m; simp [hiddenState_succ _ _ _ _ hk]
      rw [hstep]
      refine ih.add ((contDiff_const (c := δ)).smul (contDiff_piLp' 2 fun m ↦ ?_))
      simp only [sigmaCoordwise_apply, Matrix.mulVec, dotProduct, weightLayer_apply]
      refine hσ.comp (ContDiff.sum fun r _ ↦ ?_)
      have hcoord : ContDiff ℝ n (fun p : ParamSpace L d × EuclideanSpace ℝ (Fin d) ↦
          p.1 (⟨k, hk⟩, m, r)) := by
        have heq : (fun p : ParamSpace L d × EuclideanSpace ℝ (Fin d) ↦
            p.1 (⟨k, hk⟩, m, r)) = (paramCoordCLM ⟨k, hk⟩ m r) ∘ Prod.fst := by
          ext p; simp [paramCoordCLM_apply]
        rw [heq]; exact (paramCoordCLM ⟨k, hk⟩ m r).contDiff.comp contDiff_fst
      exact hcoord.mul
        ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp ih)
    · have hstep :
          (fun p : ParamSpace L d × EuclideanSpace ℝ (Fin d) ↦
            hiddenState σ δ p.1 p.2 (k + 1)) = fun p ↦ hiddenState σ δ p.1 p.2 k := by
        ext p m; simp [hiddenState_succ_of_le _ _ _ _ (not_lt.mp hk)]
      rw [hstep]; exact ih

/-- Joint `ContDiff ℝ n` regularity of `resnetOutput` in `(α, x)`. -/
theorem contDiff_resnetOutput {L d : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ)
    (δ : ℝ) :
    ContDiff ℝ n (fun p : ParamSpace L d × EuclideanSpace ℝ (Fin d) ↦
      resnetOutput σ δ p.1 p.2) := by
  have h : (fun p : ParamSpace L d × EuclideanSpace ℝ (Fin d) ↦ resnetOutput σ δ p.1 p.2) =
      fun p ↦ hiddenState σ δ p.1 p.2 L := by ext p m; simp [resnetOutput_def]
  rw [h]; exact contDiff_hiddenState hσ δ L

/-- `ContDiff ℝ n` regularity of `α ↦ sampleLoss y (resnetOutput σ δ α x)`. -/
theorem contDiff_sampleLoss {L d : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ)
    (δ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun α : ParamSpace L d ↦ sampleLoss y (resnetOutput σ δ α x)) := by
  have hout : ContDiff ℝ n (fun α : ParamSpace L d ↦ resnetOutput σ δ α x) :=
    (contDiff_resnetOutput hσ δ).comp (contDiff_id.prodMk contDiff_const)
  simpa [sampleLoss_def] using (contDiff_const (c := (1 / 2 : ℝ))).mul
    ((contDiff_const.sub hout).norm_sq ℝ)

/-- `ContDiff ℝ n` regularity of `mseLoss σ δ x y`. -/
theorem contDiff_mseLoss {N L d : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ)
    (δ : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (mseLoss σ δ x y : ParamSpace L d → ℝ) := by
  have hfn : (mseLoss σ δ x y : ParamSpace L d → ℝ) = fun α ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, sampleLoss (y i) (resnetOutput σ δ α (x i)) := by
    ext α; rw [mseLoss_def]
  rw [hfn]
  exact (contDiff_const (c := (N : ℝ)⁻¹)).mul
    (ContDiff.sum fun i _ ↦ contDiff_sampleLoss hσ δ (x i) (y i))

private def hiddenFDeriv {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (α : ParamSpace L d) (x : EuclideanSpace ℝ (Fin d)) :
    ℕ → ParamSpace L d →L[ℝ] EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 =>
      if hk : k < L then
        let j : Fin L := ⟨k, hk⟩
        let prev := hiddenState σ δ α x k
        let prevD := hiddenFDeriv σ δ α x k
        let z := weightLayer α j *ᵥ prev.ofLp
        let stepLin : ParamSpace L d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun m ↦
              (deriv σ (z m)) • ∑ n : Fin d,
                (prev n • paramCoordCLM j m n + α (j, m, n) •
                  ((EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp prevD)))
        prevD + δ • stepLin
      else hiddenFDeriv σ δ α x k

private lemma hasFDerivAt_hiddenState {L d : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (δ : ℝ)
    (α : ParamSpace L d) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    HasFDerivAt (fun α' ↦ hiddenState σ δ α' x k) (hiddenFDeriv σ δ α x k) α := by
  have hσd : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  induction k with
  | zero => simpa [hiddenFDeriv] using hasFDerivAt_const x α
  | succ k ih =>
    by_cases hk : k < L
    · have hstep_eq : (fun α' : ParamSpace L d ↦ hiddenState σ δ α' x (k + 1)) =
          fun α' ↦ hiddenState σ δ α' x k + δ • (EuclideanSpace.equiv (Fin d) ℝ).symm
            (fun m ↦ σ ((weightLayer α' ⟨k, hk⟩ *ᵥ (hiddenState σ δ α' x k).ofLp) m)) := by
        ext α' m; simp [hiddenState_succ _ _ _ _ hk, sigmaCoordwise_apply]
      rw [hstep_eq]
      simp only [hiddenFDeriv, hk, dite_true]
      refine ih.add (HasFDerivAt.const_smul ?_ δ)
      have hcoord : ∀ m : Fin d,
          HasFDerivAt (fun α' : ParamSpace L d ↦
            σ ((weightLayer α' ⟨k, hk⟩ *ᵥ (hiddenState σ δ α' x k).ofLp) m))
            ((deriv σ ((weightLayer α ⟨k, hk⟩ *ᵥ (hiddenState σ δ α x k).ofLp) m)) •
              ∑ n : Fin d, (hiddenState σ δ α x k n • paramCoordCLM ⟨k, hk⟩ m n +
                α (⟨k, hk⟩, m, n) •
                  ((EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
                    (hiddenFDeriv σ δ α x k)))) α := fun m ↦ by
        have hdot_eq : (fun α' : ParamSpace L d ↦
            (weightLayer α' ⟨k, hk⟩ *ᵥ (hiddenState σ δ α' x k).ofLp) m) =
            ∑ n : Fin d, fun α' : ParamSpace L d ↦
              paramCoordCLM ⟨k, hk⟩ m n α' * hiddenState σ δ α' x k n := by
          ext α'; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, weightLayer_apply,
            paramCoordCLM_apply]
        have hdot : HasFDerivAt
            (fun α' : ParamSpace L d ↦
              (weightLayer α' ⟨k, hk⟩ *ᵥ (hiddenState σ δ α' x k).ofLp) m)
            (∑ n : Fin d, (hiddenState σ δ α x k n • paramCoordCLM ⟨k, hk⟩ m n +
              α (⟨k, hk⟩, m, n) •
                ((EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
                  (hiddenFDeriv σ δ α x k)))) α := by
          rw [hdot_eq]
          refine HasFDerivAt.sum fun n _ ↦ ?_
          have h1 := (paramCoordCLM ⟨k, hk⟩ m n).hasFDerivAt (x := α)
          have h2 : HasFDerivAt (fun α' : ParamSpace L d ↦ hiddenState σ δ α' x k n)
              ((EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
                (hiddenFDeriv σ δ α x k)) α :=
            (EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp α ih
          convert h1.mul h2 using 1
          ext U
          simp [paramCoordCLM_apply, add_comm]
        exact (hσd _).hasDerivAt.comp_hasFDerivAt α hdot
      exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp α
        (hasFDerivAt_pi.mpr hcoord)
    · have hstep_eq : (fun α' : ParamSpace L d ↦ hiddenState σ δ α' x (k + 1)) =
          fun α' ↦ hiddenState σ δ α' x k := by
        ext α' m; simp [hiddenState_succ_of_le _ _ _ _ (not_lt.mp hk)]
      rw [hstep_eq]; simp only [hiddenFDeriv, hk, dite_false]; exact ih

private lemma hiddenFDeriv_jacobian_eq_sum {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (α U : ParamSpace L d) (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ L) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ δ α x k)
        (hiddenFDeriv σ δ α x k U) =
      ∑ j ∈ Finset.range k,
        if hj : j < L then
          Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ δ α x (j + 1))
            (δ • WithLp.toLp 2 fun m ↦
              deriv σ ((weightLayer α ⟨j, hj⟩ *ᵥ (hiddenState σ δ α x j).ofLp) m) *
                (weightLayer U ⟨j, hj⟩ *ᵥ (hiddenState σ δ α x j).ofLp) m)
        else 0 := by
  induction k with
  | zero => simp [hiddenFDeriv]
  | succ k ih =>
    have hlt : k < L := hk
    rw [Finset.sum_range_succ]
    simp only [hlt, dite_true]
    rw [← ih hlt.le]
    have hsucc : hiddenFDeriv σ δ α x (k + 1) U =
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x ⟨k, hlt⟩)
          (hiddenFDeriv σ δ α x k U) +
        δ • WithLp.toLp 2 fun m ↦
          deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (hiddenState σ δ α x k).ofLp) m) *
            (weightLayer U ⟨k, hlt⟩ *ᵥ (hiddenState σ δ α x k).ofLp) m := by
      ext m
      simp only [hiddenFDeriv, hlt, ↓reduceDIte, mulVec, dotProduct, weightLayer_apply,
        Finset.sum_add_distrib, smul_add, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_pi', sum_apply, paramCoordCLM_apply, smul_eq_mul, Finset.mul_sum,
        PiLp.proj_apply, ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
        PiLp.add_apply, PiLp.smul_apply, mul_add, toEuclideanCLM_apply, ofLp_toLpLin, toLin'_apply,
        layerJac_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hs1 :
          (∑ i : Fin d,
            δ * (deriv σ (∑ x_1 : Fin d, α (⟨k, hlt⟩, m, x_1) * hiddenState σ δ α x k x_1) *
              (hiddenState σ δ α x k i * U (⟨k, hlt⟩, m, i)))) =
          ∑ i : Fin d,
            δ * (deriv σ (∑ x_1 : Fin d, α (⟨k, hlt⟩, m, x_1) * hiddenState σ δ α x k x_1) *
              (U (⟨k, hlt⟩, m, i) * hiddenState σ δ α x k i)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have hs2 :
          (∑ i : Fin d,
            δ * (deriv σ (∑ x_1 : Fin d, α (⟨k, hlt⟩, m, x_1) * hiddenState σ δ α x k x_1) *
              (α (⟨k, hlt⟩, m, i) * hiddenFDeriv σ δ α x k U i))) =
          ∑ x_1 : Fin d,
            δ * deriv σ (∑ x_2 : Fin d, α (⟨k, hlt⟩, m, x_2) * hiddenState σ δ α x k x_2) *
              α (⟨k, hlt⟩, m, x_1) * hiddenFDeriv σ δ α x k U x_1 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hs1, hs2]
    rw [hsucc, map_add, jacobianMat_lt σ δ α x hlt, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]

/-- Exact `HasGradientAt` for per-sample loss `α' ↦ sampleLoss y (resnetOutput σ δ α' x)`. -/
theorem hasGradientAt_sampleLoss {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (x y : EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) :
    HasGradientAt (fun α' ↦ sampleLoss y (resnetOutput σ δ α' x))
      (WithLp.toLp 2 fun p : Fin L × Fin d × Fin d ↦
        δ * hiddenState σ δ α x p.1.1 p.2.2 *
          deriv σ ((weightLayer α p.1 *ᵥ (hiddenState σ δ α x p.1.1).ofLp) p.2.1) *
          backpropSens σ δ α x y (p.1.1 + 1) p.2.1) α := by
  have hloss_fn : (fun α' : ParamSpace L d ↦ sampleLoss y (resnetOutput σ δ α' x)) =
      fun α' ↦ (1 / 2 : ℝ) * ‖resnetOutput σ δ α' x - y‖ ^ 2 := by
    ext α'; rw [sampleLoss_def, norm_sub_rev]
  have hf_res : HasFDerivAt (fun α' ↦ resnetOutput σ δ α' x) (hiddenFDeriv σ δ α x L) α := by
    have hfn : (fun α' : ParamSpace L d ↦ resnetOutput σ δ α' x) =
        fun α' ↦ hiddenState σ δ α' x L := by ext α' m; simp [resnetOutput_def]
    rw [hfn]; exact hasFDerivAt_hiddenState hσ δ α x L
  have hf_loss : HasFDerivAt (fun α' ↦ sampleLoss y (resnetOutput σ δ α' x))
      ((innerSL ℝ (resnetOutput σ δ α x - y)).comp (hiddenFDeriv σ δ α x L)) α := by
    rw [hloss_fn]
    convert ((hf_res.sub_const y).norm_sq.const_smul (1 / 2 : ℝ)) using 1
    ext U; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf_loss using 1
  ext U
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  have hL : hiddenFDeriv σ δ α x L U =
      ∑ j : Fin L,
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ δ α x (j.1 + 1))
          (δ • WithLp.toLp 2 fun m ↦
            deriv σ ((weightLayer α j *ᵥ (hiddenState σ δ α x j.1).ofLp) m) *
              (weightLayer U j *ᵥ (hiddenState σ δ α x j.1).ofLp) m) := by
    have h := hiddenFDeriv_jacobian_eq_sum σ δ α U x le_rfl
    rw [jacobianMat_of_le σ δ α x le_rfl, map_one, one_apply_eq_self] at h
    rw [h, ← Fin.sum_univ_eq_sum_range (n := L)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hL, inner_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, backpropSens_apply, Matrix.mulVec, Matrix.transpose_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, weightLayer_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set c : ℝ := deriv σ (∑ n' : Fin d, α (j, m, n') * hiddenState σ δ α x j.1 n')
  set g : ℝ := ∑ i : Fin d, jacobianMat σ δ α x (j.1 + 1) i m * (resnetOutput σ δ α x i - y i)
  have hg : ∑ i : Fin d, (resnetOutput σ δ α x i - y i) * jacobianMat σ δ α x (j.1 + 1) i m = g :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Exact coordinate gradient formula for `sampleLoss`. -/
theorem gradient_sampleLoss_apply {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (x y : EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) (k : Fin L) (m n : Fin d) :
    ∇ (fun α' ↦ sampleLoss y (resnetOutput σ δ α' x)) α (k, m, n) =
      δ * hiddenState σ δ α x k.1 n *
        deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α x k.1).ofLp) m) *
        backpropSens σ δ α x y (k.1 + 1) m := by
  rw [(hasGradientAt_sampleLoss σ δ hσ x y α).gradient]

/-- Exact `HasGradientAt` for `mseLoss`. -/
theorem hasGradientAt_mseLoss {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) :
    HasGradientAt (mseLoss σ δ x y : ParamSpace L d → ℝ)
      (WithLp.toLp 2 fun p : Fin L × Fin d × Fin d ↦
        (δ / (N : ℝ)) * ∑ i : Fin N,
          hiddenState σ δ α (x i) p.1.1 p.2.2 *
            deriv σ ((weightLayer α p.1 *ᵥ (hiddenState σ δ α (x i) p.1.1).ofLp) p.2.1) *
            backpropSens σ δ α (x i) (y i) (p.1.1 + 1) p.2.1) α := by
  have hfn : (mseLoss σ δ x y : ParamSpace L d → ℝ) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, fun α' : ParamSpace L d ↦
        sampleLoss (y i) (resnetOutput σ δ α' (x i)) := by
    ext α'; simp [mseLoss_def, Finset.sum_apply]
  have hsum : HasFDerivAt (mseLoss σ δ x y : ParamSpace L d → ℝ)
      ((N : ℝ)⁻¹ • ∑ i : Fin N,
        InnerProductSpace.toDual ℝ (ParamSpace L d)
          (WithLp.toLp 2 fun p : Fin L × Fin d × Fin d ↦
            δ * hiddenState σ δ α (x i) p.1.1 p.2.2 *
              deriv σ ((weightLayer α p.1 *ᵥ (hiddenState σ δ α (x i) p.1.1).ofLp) p.2.1) *
              backpropSens σ δ α (x i) (y i) (p.1.1 + 1) p.2.1)) α := by
    rw [hfn]
    exact (HasFDerivAt.sum fun i _ ↦
      (hasGradientAt_sampleLoss σ δ hσ (x i) (y i) α).hasFDerivAt).const_smul (N : ℝ)⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  ext U
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, sum_apply, smul_eq_mul]
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact coordinate gradient formula `app:eq:gradients` for `mseLoss`. -/
theorem gradient_mseLoss_apply {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d)
    (k : Fin L) (m n : Fin d) :
    ∇ (mseLoss σ δ x y) α (k, m, n) =
      (δ / (N : ℝ)) * ∑ i : Fin N,
        hiddenState σ δ α (x i) k.1 n *
          deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α (x i) k.1).ofLp) m) *
          backpropSens σ δ α (x i) (y i) (k.1 + 1) m := by
  rw [(hasGradientAt_mseLoss σ δ hσ x y α).gradient]

/-- Bilinear expansion of layer `k`'s squared Frobenius gradient norm. -/
theorem norm_gradient_mseLoss_layer_sq_eq {N L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (hσ : ContDiff ℝ 2 σ) (x y : Fin N → EuclideanSpace ℝ (Fin d))
    (α : ParamSpace L d) (k : Fin L) :
    ‖weightLayer (∇ (mseLoss σ δ x y) α) k‖ ^ 2 =
      (δ ^ 2 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (hiddenState σ δ α (x i) k.1) (hiddenState σ δ α (x j) k.1) *
        ∑ m : Fin d,
          (deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α (x i) k.1).ofLp) m) *
            backpropSens σ δ α (x i) (y i) (k.1 + 1) m) *
          (deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α (x j) k.1).ofLp) m) *
            backpropSens σ δ α (x j) (y j) (k.1 + 1) m) := by
  rw [frobenius_norm_weightLayer_sq]
  simp_rw [gradient_mseLoss_apply σ δ hσ x y α k]
  let a : Fin N → Fin d → ℝ := fun i n ↦ hiddenState σ δ α (x i) k.1 n
  let b : Fin N → Fin d → ℝ := fun i m ↦
    deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α (x i) k.1).ofLp) m) *
      backpropSens σ δ α (x i) (y i) (k.1 + 1) m
  have hsq : ∀ m n : Fin d,
      ((δ / (N : ℝ)) * ∑ i : Fin N,
        hiddenState σ δ α (x i) k.1 n *
          deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α (x i) k.1).ofLp) m) *
          backpropSens σ δ α (x i) (y i) (k.1 + 1) m) ^ 2 =
      (δ ^ 2 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, (a i n * b i m) * (a j n * b j m) := by
    intro m n
    have hinner : ∑ i : Fin N,
        hiddenState σ δ α (x i) k.1 n *
          deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α (x i) k.1).ofLp) m) *
          backpropSens σ δ α (x i) (y i) (k.1 + 1) m =
        ∑ i : Fin N, a i n * b i m :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [a, b]; ring
    rw [hinner, mul_pow, div_pow, pow_two (∑ i : Fin N, _), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hsq]
  have hpull :
      ∑ m : Fin d, ∑ n : Fin d,
        (δ ^ 2 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, (a i n * b i m) * (a j n * b j m) =
      (δ ^ 2 / (N : ℝ) ^ 2) *
        ∑ m : Fin d, ∑ n : Fin d, ∑ i : Fin N, ∑ j : Fin N, (a i n * b i m) * (a j n * b j m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hpull]
  congr 1
  calc
    ∑ m : Fin d, ∑ n : Fin d, ∑ i : Fin N, ∑ j : Fin N, (a i n * b i m) * (a j n * b j m)
        = ∑ m : Fin d, ∑ i : Fin N, ∑ n : Fin d, ∑ j : Fin N,
            (a i n * b i m) * (a j n * b j m) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    _ = ∑ i : Fin N, ∑ m : Fin d, ∑ j : Fin N, ∑ n : Fin d,
          (a i n * b i m) * (a j n * b j m) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin d, ∑ n : Fin d,
          (a i n * b i m) * (a j n * b j m) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N,
          (∑ n : Fin d, a i n * a j n) * (∑ m : Fin d, b i m * b j m) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ i : Fin N, ∑ j : Fin N,
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _
            (hiddenState σ δ α (x i) k.1) (hiddenState σ δ α (x j) k.1) *
          ∑ m : Fin d, b i m * b j m := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [a, dotProduct, mul_comm]

/-! ### 3. Sub-Network Tail Forward Pass and State-Space Derivatives -/

private def tailStateAux {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v
  | r + 1 =>
      let prev := tailStateAux σ δ α k v r
      if hk : k + r < L then
        prev + δ • sigmaCoordwise σ (WithLp.toLp 2 ((weightLayer α ⟨k + r, hk⟩) *ᵥ prev.ofLp))
      else prev

/-- Sub-network forward pass starting at layer `k` from state `v` for `r` steps. -/
def tailState {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  tailStateAux σ δ α k v r

@[simp]
theorem tailState_zero {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    tailState σ δ α k v 0 = v := by
  rfl

/-- One-step forward recurrence for `tailState` when `k + r < L`. -/
theorem tailState_succ {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) {r : ℕ} (hk : k + r < L) :
    tailState σ δ α k v (r + 1) =
      tailState σ δ α k v r +
        δ • sigmaCoordwise σ
          (WithLp.toLp 2 ((weightLayer α ⟨k + r, hk⟩) *ᵥ (tailState σ δ α k v r).ofLp)) := by
  simp [tailState, tailStateAux, hk]

/-- Stability of `tailState` beyond layer `L`: `tailState σ δ α k v (r + 1) = tailState σ δ α k v r`
when `L ≤ k + r`. -/
theorem tailState_succ_of_le {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) {r : ℕ} (hk : L ≤ k + r) :
    tailState σ δ α k v (r + 1) = tailState σ δ α k v r := by
  simp [tailState, tailStateAux, not_lt.mpr hk]

/-- Starting `tailState` at `hiddenState σ δ α x k` recovers `hiddenState σ δ α x (k + r)`. -/
theorem tailState_hiddenState {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) (k r : ℕ) :
    tailState σ δ α k (hiddenState σ δ α x k) r = hiddenState σ δ α x (k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hk_add : k + (r + 1) = (k + r) + 1 := by omega
    by_cases hk : k + r < L
    · rw [tailState_succ σ δ α k _ hk, ih, hk_add, hiddenState_succ σ δ α x hk]
    · rw [tailState_succ_of_le σ δ α k _ (not_lt.mp hk), ih, hk_add,
        hiddenState_succ_of_le σ δ α x (not_lt.mp hk)]

private lemma tailState_succ_eq_tailState_shift {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    tailState σ δ α k v (r + 1) =
      tailState σ δ α (k + 1)
        (if hk : k < L then
          v + δ • sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α ⟨k, hk⟩ *ᵥ v.ofLp))
        else v) r := by
  induction r with
  | zero =>
    by_cases hk : k < L
    · have hk0 : k + 0 < L := by omega
      have hfin : (⟨k + 0, hk0⟩ : Fin L) = ⟨k, hk⟩ := by ext; simp
      rw [tailState_succ σ δ α k v hk0, tailState_zero, tailState_zero]
      simp only [hk, ↓reduceDIte, hfin]
    · have hk0 : L ≤ k + 0 := by omega
      rw [tailState_succ_of_le σ δ α k v hk0, tailState_zero, tailState_zero]
      simp only [hk, ↓reduceDIte]
  | succ r ih =>
    have hk_eq : k + (r + 1) = (k + 1) + r := by omega
    by_cases hk : k + (r + 1) < L
    · have hk' : (k + 1) + r < L := by omega
      have hfin : (⟨k + (r + 1), hk⟩ : Fin L) = ⟨(k + 1) + r, hk'⟩ := by ext; exact hk_eq
      rw [tailState_succ σ δ α k v hk, tailState_succ σ δ α (k + 1) _ hk', ih, hfin]
    · have hk' : L ≤ (k + 1) + r := by omega
      rw [tailState_succ_of_le σ δ α k v (not_lt.mp hk),
        tailState_succ_of_le σ δ α (k + 1) _ hk', ih]

private lemma hasFDerivAt_layerStep {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (α : ParamSpace L d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        v + δ • sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α j *ᵥ v.ofLp)))
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x j))
      (hiddenState σ δ α x j.1) := by
  have hσd : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  let v₀ := hiddenState σ δ α x j.1
  let rowCLM : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun m ↦
    ∑ n : Fin d, α (j, m, n) • (EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hrow_apply : ∀ (m : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      rowCLM m v = (weightLayer α j *ᵥ v.ofLp) m := fun m v ↦ by
    simp [rowCLM, Matrix.mulVec, dotProduct, weightLayer_apply]
  let sigCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun m ↦
        (deriv σ ((weightLayer α j *ᵥ v₀.ofLp) m)) • rowCLM m)
  have hsig : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α j *ᵥ v.ofLp)))
      sigCLM v₀ := by
    have hpi : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin d) ↦ fun m : Fin d ↦
          σ ((weightLayer α j *ᵥ v.ofLp) m))
        (ContinuousLinearMap.pi fun m ↦
          (deriv σ ((weightLayer α j *ᵥ v₀.ofLp) m)) • rowCLM m) v₀ := by
      refine hasFDerivAt_pi.mpr fun m ↦ ?_
      have hfn : (fun v : EuclideanSpace ℝ (Fin d) ↦ σ ((weightLayer α j *ᵥ v.ofLp) m)) =
          σ ∘ rowCLM m := by
        ext v; simp [hrow_apply]
      have hderiv : deriv σ ((weightLayer α j *ᵥ v₀.ofLp) m) = deriv σ (rowCLM m v₀) := by
        rw [hrow_apply]
      rw [hfn, hderiv]
      exact (hσd (rowCLM m v₀)).hasDerivAt.comp_hasFDerivAt v₀ (rowCLM m).hasFDerivAt
    have hcomp :=
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp v₀ hpi
    have hsig_eq :
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α j *ᵥ v.ofLp))) =
        ⇑((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap) ∘
          fun v m ↦ σ ((weightLayer α j *ᵥ v.ofLp) m) := by
      ext v m; simp [sigmaCoordwise_apply]
    rwa [hsig_eq]
  have htotal : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        v + δ • sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α j *ᵥ v.ofLp)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + δ • sigCLM) v₀ :=
    (hasFDerivAt_id v₀).add (hsig.const_smul δ)
  convert htotal using 1
  ext w m
  dsimp [v₀]
  simp only [sigCLM, rowCLM, add_apply, ContinuousLinearMap.coe_id', id_eq,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi',
    sum_apply, PiLp.proj_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    layerJac_apply, mulVec, dotProduct, weightLayer_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Exact Fréchet derivative of the sub-network forward pass `v ↦ tailState σ δ α k v (L - k)`
at `h_k(x)` for `k ≤ L`, equal to `M_k = ∂h_L / ∂h_k`. -/
theorem hasFDerivAt_tailState_top {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (α : ParamSpace L d) (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ L) :
    HasFDerivAt (fun v ↦ tailState σ δ α k v (L - k))
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ δ α x k))
      (hiddenState σ δ α x k) := by
  suffices h : ∀ (r k : ℕ), L - k = r → k ≤ L →
      HasFDerivAt (fun v ↦ tailState σ δ α k v r)
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ δ α x k))
        (hiddenState σ δ α x k) from h (L - k) k rfl hk
  intro r
  induction r with
  | zero =>
    intro k hr hk_le
    have hk_ge : L ≤ k := by omega
    have hfn : (fun v : EuclideanSpace ℝ (Fin d) ↦ tailState σ δ α k v 0) = id := by
      ext v; simp
    rw [hfn, jacobianMat_of_le σ δ α x hk_ge, map_one]
    exact hasFDerivAt_id (hiddenState σ δ α x k)
  | succ r ih =>
    intro k hr hk_le
    have hk_lt : k < L := by omega
    have hr1 : L - (k + 1) = r := by omega
    have hk1_le : k + 1 ≤ L := by omega
    let step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v ↦
      v + δ • sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α ⟨k, hk_lt⟩ *ᵥ v.ofLp))
    have hcomp_fn : (fun v : EuclideanSpace ℝ (Fin d) ↦ tailState σ δ α k v (r + 1)) =
        (fun w ↦ tailState σ δ α (k + 1) w r) ∘ step := by
      ext v
      rw [Function.comp_apply, tailState_succ_eq_tailState_shift]
      simp only [hk_lt, ↓reduceDIte]
      rfl
    have hstep_pt : step (hiddenState σ δ α x k) = hiddenState σ δ α x (k + 1) :=
      (hiddenState_succ σ δ α x hk_lt).symm
    have hf_tail : HasFDerivAt (fun w ↦ tailState σ δ α (k + 1) w r)
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ δ α x (k + 1)))
        (step (hiddenState σ δ α x k)) := by
      rw [hstep_pt]; exact ih (k + 1) hr1 hk1_le
    have hf_step : HasFDerivAt step
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x ⟨k, hk_lt⟩))
        (hiddenState σ δ α x k) :=
      hasFDerivAt_layerStep σ δ hσ α x ⟨k, hk_lt⟩
    rw [hcomp_fn, jacobianMat_lt σ δ α x hk_lt, map_mul, ContinuousLinearMap.mul_def]
    exact hf_tail.comp (hiddenState σ δ α x k) hf_step

/-- Exact `HasGradientAt` for `v ↦ sampleLoss y (tailState σ δ α k v (L - k))` at `h_k(x)` for
`k ≤ L`, showing `∇_{h_k} ℓ(y, ŷ_L) = G_k^{x,y} = M_kᵀ (ŷ_L - y)`. -/
theorem hasGradientAt_tailState_sampleLoss {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (α : ParamSpace L d) (x y : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ L) :
    HasGradientAt (fun v ↦ sampleLoss y (tailState σ δ α k v (L - k)))
      (backpropSens σ δ α x y k) (hiddenState σ δ α x k) := by
  have hloss_fn : (fun v : EuclideanSpace ℝ (Fin d) ↦
      sampleLoss y (tailState σ δ α k v (L - k))) =
      fun v ↦ (1 / 2 : ℝ) * ‖tailState σ δ α k v (L - k) - y‖ ^ 2 := by
    ext v; rw [sampleLoss_def, norm_sub_rev]
  have hval : tailState σ δ α k (hiddenState σ δ α x k) (L - k) = resnetOutput σ δ α x := by
    rw [tailState_hiddenState, Nat.add_sub_of_le hk, resnetOutput_def]
  have hf_tail := hasFDerivAt_tailState_top σ δ hσ α x hk
  have hf_loss : HasFDerivAt
      (fun v ↦ sampleLoss y (tailState σ δ α k v (L - k)))
      ((innerSL ℝ (resnetOutput σ δ α x - y)).comp
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ δ α x k)))
      (hiddenState σ δ α x k) := by
    rw [hloss_fn]
    have hnorm := ((hf_tail.sub_const y).norm_sq).const_smul (1 / 2 : ℝ)
    rw [hval] at hnorm
    convert hnorm using 1
    ext u; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf_loss using 1
  ext u
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec]
  simp only [star_trivial, dotProduct, Matrix.vecMul, backpropSens_apply, Matrix.mulVec,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end Papers.arxiv_2204_07261
