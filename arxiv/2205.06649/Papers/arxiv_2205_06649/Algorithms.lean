module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa D'Amore, Emil Constantinescu, Luisa
   Carracciuolo, "A scalable space-time domain decomposition approach for solving large-scale
   nonlinear regularized inverse ill-posed problems in 4D variational data assimilation",
   arXiv:2205.06649 (v1), https://arxiv.org/abs/2205.06649, DOI:
   https://doi.org/10.1007/s10915-022-01826-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2205_06649.Decomposition

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Space-Time DD-4D-Var Solvers, Gauss–Newton Normal Equations, and B-Preconditioning

Lean 4 formalization under standard Lean axioms of Section 4 (`lines 687–1041`) of Luisa D'Amore,
Emil Constantinescu, and Luisa Carracciuolo, *A scalable space-time domain decomposition approach
for solving large-scale nonlinear regularized inverse ill-posed problems in 4D variational data
assimilation* (`DD4DVARrevisedversion2021.tex`).

## Main declarations

* **Cumulative TLM & linearized observation**: `Papers.arxiv_2205_06649.cumTLM`, `rolledState`,
  `linearizedObsOp`, `hasFDerivAt_rolledState`, `hasFDerivAt_linearizedObs`,
  `cumTLM_eq_seqMatProd`, `cumTLM_transpose`, `inner_cumTLM_eq`, `printedSingleStepG`,
  `printedG_singleStep_counterexample`.
* **Quadratic models & least squares**: `Papers.arxiv_2205_06649.printedQuadModel`,
  `linearTaylorModel`, `leastSquaresHalfNormSq`, `quadraticModel_eq_linearTaylor_add`,
  `half_norm_sq_add_eq_linearTaylor_add`, `hasGradientAt_leastSquaresHalfNormSq`,
  `isGlobalMinimizer_leastSquaresHalfNormSq_iff`, `printedQuadModel_taylor_counterexample`,
  `printedModelGN_linear_eq_sq_counterexample`, `printedGrad_jacSq_counterexample`.
* **Gauss–Newton, LM & BFGS**: `Papers.arxiv_2205_06649.misfitVec`, `gnObjective`,
  `gnObsHessian`, `gnHessian`, `gnRHS`, `gnStep`, `posSemidef_gnObsHessian`, `posDef_gnHessian`,
  `isUnit_gnHessian`, `gnObjective_eq_quadraticModel`, `hasGradientAt_gnObjective`,
  `isGlobalMinimizer_gnObjective_iff`, `gnHessian_toEuclideanLin_gnStep`, `existsUnique_gnStep`,
  `lmHessian`, `posDef_lmHessian`, `posDef_dampedObsGram`, `bfgsHessianUpdate`,
  `bfgsHessianUpdate_toEuclideanLin_self`, `posDef_bfgsHessianUpdate`,
  `printedGN_cov_not_inv_counterexample`, `printedGN_missing_bg_grad_counterexample`.
* **`B`-preconditioning & solvers**: `Papers.arxiv_2205_06649.precondObsHessian`,
  `precondHessian`, `precondRHS`, `posDef_precondHessian`, `transpose_mul_inv_mul_eq_one`,
  `transpose_mul_gnHessian_mul_eq`, `transpose_toEuclideanLin_gnRHS_eq`,
  `precondRHS_eq_pinv_control`, `gnNormalEq_of_precondNormalEq`,
  `precondNormalEq_iff_gnNormalEq`, `alg7BLanczosStep`, `alg64DVarStep`,
  `alg64DVarStep_eq_gnStep`, `exists_cholesky_precondFactor`, `localGnHessian`,
  `posDef_localGnHessian`, `localGnStep`, `localGnHessian_toEuclideanLin_localGnStep`,
  `existsUnique_localGnStep`, `alg1Gather`, `alg1Gather_eq_tildeUDA`,
  `costFunctional_alg1Gather_le`, `printedPrecond_change_of_vars_counterexample`,
  `exists_algorithm_nondegenerate_witness`.

## Source correspondence

* Section 4 (Defs. 4.1–4.2, Alg. 1–7, Eqs. (37)–(47), `lines 691–1040`): cumulative TLM,
  Taylor/GN/LM/BFGS models, `B`-preconditioning, local Hessians, local normal equations, and
  outer gather (`alg1Gather`).

## Formalization Notes

* Section 4 Errata 5a–f (`lines 793–1035`): disproved by `printedQuadModel_taylor_counterexample`,
  `printedModelGN_linear_eq_sq_counterexample`, `printedGrad_jacSq_counterexample`,
  `printedG_singleStep_counterexample`, `printedGN_cov_not_inv_counterexample`,
  `printedGN_missing_bg_grad_counterexample`, and `printedPrecond_change_of_vars_counterexample`.
-/

public section

namespace Papers.arxiv_2205_06649

open scoped Gradient Matrix InnerProductSpace RealInnerProductSpace

/-! ### Cumulative Tangent Linear Propagators & Linearized Observation Operators -/

section CumulativeTLM

/-- Cumulative TLM propagator `M^{0,0} = I`, `M^{0,k+1} = stepTLM k * M^{0,k}`. -/
def cumTLM {K : ℕ} (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) : ℕ → Matrix (Fin K) (Fin K) ℝ
  | 0 => 1
  | k + 1 => stepTLM k * cumTLM stepTLM k

@[simp, grind =] theorem cumTLM_zero {K : ℕ} (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) :
    cumTLM stepTLM 0 = 1 := by rfl

@[simp, grind =] theorem cumTLM_succ {K : ℕ} (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (k : ℕ) :
    cumTLM stepTLM (k + 1) = stepTLM k * cumTLM stepTLM k := by rfl

/-- Nonlinear rollout of single-step forecast maps `stepMap 0, ..., stepMap (k - 1)`. -/
def rolledState {K : ℕ} (stepMap : ℕ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (u : EuclideanSpace ℝ (Fin K)) : ℕ → EuclideanSpace ℝ (Fin K)
  | 0 => u
  | k + 1 => stepMap k (rolledState stepMap u k)

@[simp, grind =] theorem rolledState_zero {K : ℕ}
    (stepMap : ℕ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (u : EuclideanSpace ℝ (Fin K)) : rolledState stepMap u 0 = u := by rfl

@[simp, grind =] theorem rolledState_succ {K : ℕ}
    (stepMap : ℕ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (u : EuclideanSpace ℝ (Fin K)) (k : ℕ) :
    rolledState stepMap u (k + 1) = stepMap k (rolledState stepMap u k) := by rfl

/-- Expresses `cumTLM stepTLM k` as `seqMatProd` in reverse order for discrete adjoint reversal. -/
theorem cumTLM_eq_seqMatProd {K : ℕ} (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) :
    ∀ k : ℕ, cumTLM stepTLM k = seqMatProd (fun i : Fin k ↦ stepTLM (k - 1 - i.1))
  | 0 => by rw [cumTLM_zero, seqMatProd_zero]
  | k + 1 => by
    rw [cumTLM_succ, cumTLM_eq_seqMatProd stepTLM k, seqMatProd_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    congr 1; ext r c; congr 1; funext i; congr 1; simp only [Fin.val_succ]; omega

/-- Adjoint transpose reversal for cumulative tangent linear propagators in forward order. -/
theorem cumTLM_transpose {K : ℕ} (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (k : ℕ) :
    (cumTLM stepTLM k)ᵀ = seqMatProd (fun i : Fin k ↦ (stepTLM i.1)ᵀ) := by
  rw [cumTLM_eq_seqMatProd, seqMatProd_transpose]
  congr 1; funext i; congr 2; have hlt : i.1 < k := i.2; simp only [Fin.val_rev]; omega

/-- Euclidean adjoint pairing `⟪y, cumTLM k x⟫ = ⟪(∏_i stepTLM_iᵀ) y, x⟫`. -/
theorem inner_cumTLM_eq {K : ℕ} (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin K)) : ⟪y, (cumTLM stepTLM k).toEuclideanLin x⟫_ℝ =
      ⟪(seqMatProd (fun i : Fin k ↦ (stepTLM i.1)ᵀ)).toEuclideanLin y, x⟫_ℝ := by
  rw [← cumTLM_transpose stepTLM k, Matrix.inner_toEuclideanLin_eq_inner_transpose]

/-- Exact Fréchet derivative of `k`-step nonlinear rollout `u ↦ rolledState stepMap u k`. -/
theorem hasFDerivAt_rolledState {K : ℕ}
    (stepMap : ℕ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    ∀ k : ℕ, (∀ j < k, HasFDerivAt (stepMap j) (Matrix.toEuclideanCLM (𝕜 := ℝ) (stepTLM j))
        (rolledState stepMap u j)) →
      HasFDerivAt (fun w ↦ rolledState stepMap w k)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (cumTLM stepTLM k)) u
  | 0, _ => by
    rw [cumTLM_zero, map_one, ContinuousLinearMap.one_def]; exact hasFDerivAt_id (𝕜 := ℝ) u
  | k + 1, hk => by
    have hprev := hasFDerivAt_rolledState stepMap stepTLM u k fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hcomp := (hk k (Nat.lt_succ_self k)).comp u hprev
    rw [cumTLM_succ, map_mul, ContinuousLinearMap.mul_def]; exact hcomp

/-- Repaired row block `G_k = H_k * M^{0,k}` of the linearized space-time observation operator. -/
def linearizedObsOp {M K nobs : ℕ} (H : Fin M → Matrix (Fin nobs) (Fin K) ℝ)
    (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (k : Fin M) : Matrix (Fin nobs) (Fin K) ℝ :=
  H k * cumTLM stepTLM k.1

theorem linearizedObsOp_def {M K nobs : ℕ} (H : Fin M → Matrix (Fin nobs) (Fin K) ℝ)
    (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (k : Fin M) :
    linearizedObsOp H stepTLM k = H k * cumTLM stepTLM k.1 := by rfl

@[simp, grind =] theorem linearizedObsOp_zero {M K nobs : ℕ} [NeZero M]
    (H : Fin M → Matrix (Fin nobs) (Fin K) ℝ) (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) :
    linearizedObsOp H stepTLM 0 = H 0 := by
  rw [linearizedObsOp_def, Fin.val_zero, cumTLM_zero, Matrix.mul_one]

/-- Exact Fréchet derivative of the predicted observation trajectory `u ↦ H_k (rolledState u k)`. -/
theorem hasFDerivAt_linearizedObs {M K nobs : ℕ} (H : Fin M → Matrix (Fin nobs) (Fin K) ℝ)
    (stepMap : ℕ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (u : EuclideanSpace ℝ (Fin K)) (k : Fin M)
    (hk : ∀ j < k.1, HasFDerivAt (stepMap j) (Matrix.toEuclideanCLM (𝕜 := ℝ) (stepTLM j))
      (rolledState stepMap u j)) :
    HasFDerivAt (fun w ↦ (H k).toEuclideanLin (rolledState stepMap w k.1))
      (linearizedObsOp H stepTLM k).toEuclideanLin.toContinuousLinearMap u := by
  refine ((H k).toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp u
    (hasFDerivAt_rolledState stepMap stepTLM u k.1 hk)).congr_fderiv ?_
  ext w r
  change ((H k).toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) (cumTLM stepTLM k.1) w)) r =
    ((H k * cumTLM stepTLM k.1).toEuclideanLin w) r
  rw [Matrix.toEuclideanCLM_apply, Matrix.mul_toEuclideanLin_apply]

/-- Printed single-step block at index `k` from the flawed block-diagonal formula Eq. (41). -/
def printedSingleStepG {M K nobs : ℕ} (H : Fin M → Matrix (Fin nobs) (Fin K) ℝ)
    (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (k : Fin M) : Matrix (Fin nobs) (Fin K) ℝ :=
  if k.1 = 0 then H k else H k * stepTLM (k.1 - 1)

theorem printedSingleStepG_def {M K nobs : ℕ} (H : Fin M → Matrix (Fin nobs) (Fin K) ℝ)
    (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (k : Fin M) :
    printedSingleStepG H stepTLM k = if k.1 = 0 then H k else H k * stepTLM (k.1 - 1) := by rfl

/-- Erratum 5d counterexample (`M = 3`): cumulative propagation gives `M₁ M₀ = 6 ≠ 3`,
dimension `K * M ≠ K`, and stale derivative evaluation disagrees. -/
theorem printedG_singleStep_counterexample :
    ∃ (M K nobs : ℕ) (hM : 2 < M) (hK : 0 < K) (H : Fin M → Matrix (Fin nobs) (Fin K) ℝ)
      (stepMap : ℕ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
      (stepTLM : ℕ → Matrix (Fin K) (Fin K) ℝ) (u w : EuclideanSpace ℝ (Fin K)),
      K * M ≠ K ∧ HasFDerivAt (fun x ↦ (H ⟨2, hM⟩).toEuclideanLin (rolledState stepMap x 2))
        (linearizedObsOp H stepTLM ⟨2, hM⟩).toEuclideanLin.toContinuousLinearMap u ∧
      linearizedObsOp H stepTLM ⟨2, hM⟩ ≠ printedSingleStepG H stepTLM ⟨2, hM⟩ ∧
      deriv (fun x : ℝ ↦ x ^ 2) (u ⟨0, hK⟩) ≠ deriv (fun x : ℝ ↦ x ^ 2) (w ⟨0, hK⟩) := by
  let H : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let stepTLM : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ if j = 0 then (2 : ℝ) • 1 else (3 : ℝ) • 1
  let stepMap : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun j x ↦ (stepTLM j).toEuclideanLin x
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  have hfd : ∀ j < 2, HasFDerivAt (stepMap j)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (stepTLM j)) (rolledState stepMap u j) := fun j _ ↦ by
    rw [show stepMap j = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (stepTLM j) x from
      funext fun x ↦ (Matrix.toEuclideanCLM_apply (stepTLM j) x).symm]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (stepTLM j)).hasFDerivAt
  refine ⟨3, 1, 1, by decide, by decide, H, stepMap, stepTLM, u, w, by decide,
    hasFDerivAt_linearizedObs H stepMap stepTLM u ⟨2, by decide⟩ hfd, fun heq ↦ ?_, ?_⟩
  · have h00 := congrFun (congrFun heq 0) 0
    simp only [linearizedObsOp_def, printedSingleStepG_def, H, stepTLM, cumTLM_succ, cumTLM_zero,
      Matrix.one_mul, Matrix.mul_one] at h00
    norm_num at h00
  · have hd : ∀ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x := fun x ↦ by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (hasDerivAt_pow 2 x).deriv
    rw [hd, hd]; simp [u, w]

end CumulativeTLM

/-! ### Quadratic Taylor Models, Least Squares & Linearization -/

section TaylorAndResidualModels

/-- Printed second-order quadratic model Eq. (38) missing the `1 / 2` Hessian factor. -/
noncomputable def printedQuadModel {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : ℝ) (g : X) (H : X →L[ℝ] X) (δ : X) : ℝ := f + ⟪g, δ⟫_ℝ + ⟪δ, H δ⟫_ℝ

theorem printedQuadModel_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : ℝ) (g : X) (H : X →L[ℝ] X) (δ : X) :
    printedQuadModel f g H δ = f + ⟪g, δ⟫_ℝ + ⟪δ, H δ⟫_ℝ := by rfl

/-- First-order linear Taylor model `f + ⟪g, δ⟫_ℝ`. -/
noncomputable def linearTaylorModel {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : ℝ) (g : X) (δ : X) : ℝ := f + ⟪g, δ⟫_ℝ

theorem linearTaylorModel_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : ℝ) (g : X) (δ : X) : linearTaylorModel f g δ = f + ⟪g, δ⟫_ℝ := by rfl

/-- `Optimization.quadraticModel` equals `linearTaylorModel` plus `(1 / 2) * ⟪δ, H δ⟫_ℝ`. -/
theorem quadraticModel_eq_linearTaylor_add {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (f : ℝ) (g : X) (H : X →L[ℝ] X) (δ : X) :
    Optimization.quadraticModel f g H 0 δ =
      linearTaylorModel f g δ + (1 / 2 : ℝ) * ⟪δ, H δ⟫_ℝ := by
  rw [Optimization.quadraticModel_def, linearTaylorModel_def, sub_zero]

/-- Half squared linear least-squares residual `(1 / 2) * ‖G δ + r‖ ^ 2`. -/
noncomputable def leastSquaresHalfNormSq {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (G : X →L[ℝ] Y) (r : Y) (δ : X) : ℝ := (1 / 2 : ℝ) * ‖G δ + r‖ ^ 2

theorem leastSquaresHalfNormSq_def {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (G : X →L[ℝ] Y) (r : Y) (δ : X) :
    leastSquaresHalfNormSq G r δ = (1 / 2 : ℝ) * ‖G δ + r‖ ^ 2 := by rfl

/-- Exact expansion of `(1 / 2) * ‖G δ + r‖ ^ 2` into linear Taylor + `(1 / 2) ‖G δ‖ ^ 2`. -/
theorem half_norm_sq_add_eq_linearTaylor_add {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (G : X →L[ℝ] Y) (r : Y) (δ : X) :
    leastSquaresHalfNormSq G r δ =
      linearTaylorModel ((1 / 2 : ℝ) * ‖r‖ ^ 2) (G.adjoint r) δ + (1 / 2 : ℝ) * ‖G δ‖ ^ 2 ∧
    leastSquaresHalfNormSq G r δ = Optimization.quadraticModel ((1 / 2 : ℝ) * ‖r‖ ^ 2)
      (G.adjoint r) (G.adjoint.comp G) 0 δ := by
  have hQ : ⟪δ, (G.adjoint.comp G) δ⟫_ℝ = ‖G δ‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, G.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hL : ⟪G δ, r⟫_ℝ = ⟪G.adjoint r, δ⟫_ℝ :=
    (G.adjoint_inner_right δ r).symm.trans (real_inner_comm (G.adjoint r) δ)
  rw [leastSquaresHalfNormSq_def, norm_add_sq_real, hL, linearTaylorModel_def,
    Optimization.quadraticModel_def, sub_zero, hQ]
  exact ⟨by ring, by ring⟩

/-- Exact Hilbert gradient of `leastSquaresHalfNormSq G r` at `δ`: `G.adjoint (G δ + r)`. -/
theorem hasGradientAt_leastSquaresHalfNormSq {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (G : X →L[ℝ] Y) (r : Y) (δ : X) :
    HasGradientAt (leastSquaresHalfNormSq G r) (G.adjoint (G δ + r)) δ := by
  have hSym : ((G.adjoint.comp G : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric := fun u v ↦ by
    change ⟪G.adjoint (G u), v⟫_ℝ = ⟪u, G.adjoint (G v)⟫_ℝ
    rw [G.adjoint_inner_left, G.adjoint_inner_right]
  rw [show leastSquaresHalfNormSq G r = Optimization.quadraticModel ((1 / 2 : ℝ) * ‖r‖ ^ 2)
    (G.adjoint r) (G.adjoint.comp G) 0 from
    funext fun w ↦ (half_norm_sq_add_eq_linearTaylor_add G r w).2]
  convert Optimization.hasGradientAt_quadraticModel ((1 / 2 : ℝ) * ‖r‖ ^ 2) (G.adjoint r)
    hSym 0 δ using 1
  rw [sub_zero, ContinuousLinearMap.comp_apply, ← map_add, add_comm]

/-- Global minimization of `leastSquaresHalfNormSq` iff normal equations `(Aᵀ * A) x = Aᵀ b`. -/
theorem isGlobalMinimizer_leastSquaresHalfNormSq_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsGlobalMinimizer (leastSquaresHalfNormSq A.toEuclideanLin.toContinuousLinearMap (-b)) x ↔
      (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.isLeastSquaresSol_iff_normal_eq,
    Matrix.isLeastSquaresSol_iff, isGlobalMinimizer_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h y
    simp only [leastSquaresHalfNormSq_def, LinearMap.coe_toContinuousLinearMap',
      ← sub_eq_add_neg] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · simp only [leastSquaresHalfNormSq_def, LinearMap.coe_toContinuousLinearMap', ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h y) 2) (by norm_num)

/-- Erratum 5a disproof: `printedQuadModel` gives `5 ≠ 4 = φ(2)` and wrong step `-1 / 2` on
`φ(x) = x ^ 2` at `x = 1`, whereas `Optimization.quadraticModel` recovers `φ` and step `-1`. -/
theorem printedQuadModel_taylor_counterexample :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let H : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    printedQuadModel (φ 1) (2 : ℝ) H 1 ≠ φ (1 + 1) ∧
    Optimization.quadraticModel (φ 1) (2 : ℝ) H 1 (1 + 1) = φ (1 + 1) ∧
    IsGlobalMinimizer (printedQuadModel (φ 1) (2 : ℝ) H) (-1 / 2 : ℝ) ∧
    φ (1 + (-1 / 2 : ℝ)) > φ (1 + (-1 : ℝ)) ∧
    ∇ (Optimization.quadraticModel (φ 1) (2 : ℝ) H 1) 0 = 0 := by
  intro φ H
  have hSym : (H : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun u v ↦ by
    change ⟪(2 : ℝ) * u, v⟫_ℝ = ⟪u, (2 : ℝ) * v⟫_ℝ
    simp only [RCLike.inner_apply, conj_trivial]; ring
  refine ⟨?_, ?_, ?_, by norm_num [φ], ?_⟩
  · simp only [printedQuadModel_def, φ, H, smul_apply, ContinuousLinearMap.id_apply,
      RCLike.inner_apply, conj_trivial]; norm_num
  · simp only [Optimization.quadraticModel_def, φ, H, smul_apply, ContinuousLinearMap.id_apply,
      RCLike.inner_apply, conj_trivial]; norm_num
  · intro y
    simp only [printedQuadModel_def, φ, H, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (y + 1 / 2)]
  · rw [Optimization.gradient_quadraticModel _ _ hSym 1 0]
    simp only [zero_sub, map_neg, H, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one]; norm_num

/-- Erratum 5b disproof: `linearTaylorModel` disagrees with `leastSquaresHalfNormSq` when
`G δ ≠ 0`, and half vs. unsquared residual norms disagree at `F = 1`. -/
theorem printedModelGN_linear_eq_sq_counterexample :
    let G : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    linearTaylorModel ((1 / 2 : ℝ) * ‖(0 : ℝ)‖ ^ 2) (G.adjoint 0) (1 : ℝ) ≠
      leastSquaresHalfNormSq G (0 : ℝ) (1 : ℝ) ∧ (1 / 2 : ℝ) * ‖(1 : ℝ)‖ ^ 2 ≠ ‖(1 : ℝ)‖ ^ 2 := by
  refine ⟨?_, by norm_num⟩
  simp only [linearTaylorModel_def, leastSquaresHalfNormSq_def, ContinuousLinearMap.id_apply,
    map_zero, inner_zero_left, add_zero, norm_zero, norm_one]; norm_num

/-- Erratum 5c disproof: `∇Fᵀ ∇F` yields `1 ≠ 0` even at a zero-residual minimizer `F(1) = 0`. -/
theorem printedGrad_jacSq_counterexample :
    let F : ℝ → ℝ := fun u ↦ u - 1
    let dF : ℝ → ℝ := fun _ ↦ 1
    dF 1 * dF 1 ≠ dF 1 * F 1 ∧ dF 0 * dF 0 ≠ dF 0 * F 0 := by norm_num

end TaylorAndResidualModels

/-! ### Repaired Gauss–Newton Normal Equations, LM / BFGS Variants -/

section GaussNewtonSystem

/-- Innovation / observation misfit vector `d_k = v_k - H_k(rollout u k)` at iterate `u`. -/
def misfitVec (prob : VarAssimilationProb) (u : EuclideanSpace ℝ (Fin prob.K))
    (k : Fin prob.M) : EuclideanSpace ℝ (Fin prob.nobs) := prob.v k - prob.H k (prob.rollout u k)

theorem misfitVec_def (prob : VarAssimilationProb) (u : EuclideanSpace ℝ (Fin prob.K))
    (k : Fin prob.M) : misfitVec prob u k = prob.v k - prob.H k (prob.rollout u k) := by rfl

/-- Linearized Gauss–Newton quadratic objective around `u`, normalized by `1 / 2`. -/
noncomputable def gnObjective (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u δ : EuclideanSpace ℝ (Fin prob.K)) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.weightedNorm prob.B⁻¹ (u + δ - prob.u0b) ^ 2 +
    prob.lam * ∑ k : Fin prob.M,
      Matrix.weightedNorm (prob.R k)⁻¹ ((G k).toEuclideanLin δ - misfitVec prob u k) ^ 2)

theorem gnObjective_def (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u δ : EuclideanSpace ℝ (Fin prob.K)) : gnObjective prob G u δ =
      (1 / 2 : ℝ) * (Matrix.weightedNorm prob.B⁻¹ (u + δ - prob.u0b) ^ 2 +
        prob.lam * ∑ k : Fin prob.M,
          Matrix.weightedNorm (prob.R k)⁻¹ ((G k).toEuclideanLin δ - misfitVec prob u k) ^ 2) :=
  by rfl

/-- Nonnegativity of `gnObjective` when `0 ≤ prob.lam`. -/
theorem gnObjective_nonneg {prob : VarAssimilationProb} (hlam : 0 ≤ prob.lam)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u δ : EuclideanSpace ℝ (Fin prob.K)) : 0 ≤ gnObjective prob G u δ := by
  rw [gnObjective_def]
  exact mul_nonneg (by norm_num)
    (add_nonneg (sq_nonneg _) (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Repaired observation Gram matrix `λ * ∑ k, G_kᵀ R_k⁻¹ G_k`. -/
noncomputable def gnObsHessian (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) : Matrix (Fin prob.K) (Fin prob.K) ℝ :=
  prob.lam • ∑ k : Fin prob.M, (G k)ᵀ * (prob.R k)⁻¹ * G k

theorem gnObsHessian_def (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) :
    gnObsHessian prob G = prob.lam • ∑ k : Fin prob.M, (G k)ᵀ * (prob.R k)⁻¹ * G k := by rfl

/-- Repaired Gauss–Newton Hessian `B⁻¹ + λ * ∑ k, G_kᵀ R_k⁻¹ G_k`. -/
noncomputable def gnHessian (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) : Matrix (Fin prob.K) (Fin prob.K) ℝ :=
  prob.B⁻¹ + gnObsHessian prob G

theorem gnHessian_def (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) :
    gnHessian prob G = prob.B⁻¹ + gnObsHessian prob G := by rfl

/-- Repaired Gauss–Newton right-hand side `λ ∑ k, G_kᵀ R_k⁻¹ d_k - B⁻¹ (u - u^b)`. -/
noncomputable def gnRHS (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) : EuclideanSpace ℝ (Fin prob.K) :=
  prob.lam • (∑ k : Fin prob.M, ((G k)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k)) -
    prob.B⁻¹.toEuclideanLin (u - prob.u0b)

theorem gnRHS_def (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) : gnRHS prob G u = prob.lam • (∑ k : Fin prob.M,
      ((G k)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k)) -
      prob.B⁻¹.toEuclideanLin (u - prob.u0b) := by rfl

/-- Direct Gauss–Newton step `δu = (B⁻¹ + λ ∑ k, G_kᵀ R_k⁻¹ G_k)⁻¹ gnRHS`. -/
noncomputable def gnStep (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) : EuclideanSpace ℝ (Fin prob.K) :=
  (gnHessian prob G)⁻¹.toEuclideanLin (gnRHS prob G u)

theorem gnStep_def (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) :
    gnStep prob G u = (gnHessian prob G)⁻¹.toEuclideanLin (gnRHS prob G u) := by rfl

private lemma inner_toEuclideanLin_eq_dot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

private lemma toEuclideanCLM_isSymmetric {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).IsSymmetric := fun x y ↦ by
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M x, y⟫_ℝ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M y⟫_ℝ
  rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
    Matrix.inner_toEuclideanLin_comm_of_isSymm hM x y, real_inner_comm]

private lemma smul_one_inv {K : ℕ} {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ = a⁻¹ • 1 :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Positive semidefiniteness of `gnObsHessian` when `∀ k, (prob.R k).PosDef` and
`0 ≤ prob.lam`. -/
theorem posSemidef_gnObsHessian {prob : VarAssimilationProb} (hR : ∀ k, (prob.R k).PosDef)
    (hlam : 0 ≤ prob.lam) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) :
    (gnObsHessian prob G).PosSemidef := by
  rw [gnObsHessian_def]
  refine (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_).smul hlam
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hR k).inv.posSemidef.conjTranspose_mul_mul_same (G k)

/-- Positive definiteness of `gnHessian` under SPD covariances and `0 ≤ prob.lam`. -/
theorem posDef_gnHessian {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) : (gnHessian prob G).PosDef :=
  hB.inv.add_posSemidef (posSemidef_gnObsHessian hR hlam G)

/-- Invertibility (`IsUnit`) of `gnHessian` under SPD covariances and `0 ≤ prob.lam`. -/
theorem isUnit_gnHessian {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) : IsUnit (gnHessian prob G) :=
  (posDef_gnHessian hB hR hlam G).isUnit

/-- Identification of `gnObjective` as `Optimization.quadraticModel` centered at `0`. -/
theorem gnObjective_eq_quadraticModel {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u δ : EuclideanSpace ℝ (Fin prob.K)) : gnObjective prob G u δ = Optimization.quadraticModel
      (gnObjective prob G u 0) (-gnRHS prob G u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (gnHessian prob G)) 0 δ := by
  have hBg : Matrix.weightedNorm prob.B⁻¹ (u + δ - prob.u0b) ^ 2 =
      Matrix.weightedNorm prob.B⁻¹ (u - prob.u0b) ^ 2 + 2 * ⟪prob.B⁻¹.toEuclideanLin
        (u - prob.u0b), δ⟫_ℝ + ⟪δ, prob.B⁻¹.toEuclideanLin δ⟫_ℝ := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef,
      show u + δ - prob.u0b = (u - prob.u0b) + δ by abel, map_add, inner_add_left,
      inner_add_right, inner_add_right,
      Matrix.inner_toEuclideanLin_comm_of_isSymm hB.inv.isHermitian.isSymm (u - prob.u0b) δ,
      real_inner_comm δ (prob.B⁻¹.toEuclideanLin (u - prob.u0b))]; ring
  have hObs : ∀ k : Fin prob.M,
      Matrix.weightedNorm (prob.R k)⁻¹ ((G k).toEuclideanLin δ - misfitVec prob u k) ^ 2 =
        Matrix.weightedNorm (prob.R k)⁻¹ (-misfitVec prob u k) ^ 2 - 2 * ⟪((G k)ᵀ *
          (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k), δ⟫_ℝ +
          ⟪δ, ((G k)ᵀ * (prob.R k)⁻¹ * G k).toEuclideanLin δ⟫_ℝ := fun k ↦ by
    have hQuad : ⟪δ, ((G k)ᵀ * (prob.R k)⁻¹ * G k).toEuclideanLin δ⟫_ℝ =
        ⟪(G k).toEuclideanLin δ, (prob.R k)⁻¹.toEuclideanLin ((G k).toEuclideanLin δ)⟫_ℝ := by
      rw [Matrix.mul_toEuclideanLin_apply ((G k)ᵀ * (prob.R k)⁻¹) (G k) δ,
        Matrix.mul_toEuclideanLin_apply (G k)ᵀ (prob.R k)⁻¹ ((G k).toEuclideanLin δ),
        real_inner_comm, ← Matrix.inner_toEuclideanLin_eq_inner_transpose (G k), real_inner_comm]
    have hCross : ⟪((G k)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k), δ⟫_ℝ =
        ⟪(G k).toEuclideanLin δ, (prob.R k)⁻¹.toEuclideanLin (misfitVec prob u k)⟫_ℝ := by
      rw [Matrix.mul_toEuclideanLin_apply, ← Matrix.inner_toEuclideanLin_eq_inner_transpose (G k),
        real_inner_comm]
    rw [Matrix.weightedNorm_sq_of_posSemidef (hR k).inv.posSemidef,
      Matrix.inner_sub_toEuclideanLin_sub_of_isSymm (hR k).inv.isHermitian.isSymm,
      Matrix.weightedNorm_sq_of_posSemidef (hR k).inv.posSemidef, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, hQuad, hCross]; ring
  have hSumZero : gnObjective prob G u 0 = (1 / 2 : ℝ) *
      (Matrix.weightedNorm prob.B⁻¹ (u - prob.u0b) ^ 2 + prob.lam * ∑ k : Fin prob.M,
        Matrix.weightedNorm (prob.R k)⁻¹ (-misfitVec prob u k) ^ 2) := by
    simp only [gnObjective_def, add_zero, map_zero, zero_sub]
  have hSumRHS : ⟪-gnRHS prob G u, δ⟫_ℝ = ⟪prob.B⁻¹.toEuclideanLin (u - prob.u0b), δ⟫_ℝ -
      prob.lam * ∑ k : Fin prob.M,
        ⟪((G k)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k), δ⟫_ℝ := by
    rw [gnRHS_def, neg_sub, inner_sub_left, inner_smul_left, conj_trivial, sum_inner]
  have hSumHess : ⟪δ, Matrix.toEuclideanCLM (𝕜 := ℝ) (gnHessian prob G) δ⟫_ℝ =
      ⟪δ, prob.B⁻¹.toEuclideanLin δ⟫_ℝ + prob.lam * ∑ k : Fin prob.M,
        ⟪δ, ((G k)ᵀ * (prob.R k)⁻¹ * G k).toEuclideanLin δ⟫_ℝ := by
    rw [Matrix.toEuclideanCLM_apply, gnHessian_def, gnObsHessian_def, map_add, LinearMap.add_apply,
      inner_add_right, map_smul, LinearMap.smul_apply, inner_smul_right, map_sum,
      LinearMap.sum_apply, inner_sum]
  rw [gnObjective_def, Optimization.quadraticModel_def, sub_zero, hSumZero, hSumRHS, hSumHess, hBg]
  simp_rw [hObs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma gnHessian_isSymm {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) :
    (gnHessian prob G).IsSymm := by
  rw [gnHessian_def, gnObsHessian_def]
  refine Matrix.IsSymm.add hB.inv.isHermitian.isSymm ?_
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]; congr 2; ext k r c
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hR k).inv.isHermitian.isSymm.eq,
    Matrix.mul_assoc]

/-- Exact Hilbert gradient of `gnObjective` at `δ`:
`(gnHessian prob G).toEuclideanLin δ - gnRHS prob G u`. -/
theorem hasGradientAt_gnObjective {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u δ : EuclideanSpace ℝ (Fin prob.K)) :
    HasGradientAt (gnObjective prob G u)
      ((gnHessian prob G).toEuclideanLin δ - gnRHS prob G u) δ := by
  rw [show gnObjective prob G u = Optimization.quadraticModel (gnObjective prob G u 0)
    (-gnRHS prob G u) (Matrix.toEuclideanCLM (𝕜 := ℝ) (gnHessian prob G)) 0 from
    funext (gnObjective_eq_quadraticModel hB hR G u)]
  convert Optimization.hasGradientAt_quadraticModel (gnObjective prob G u 0) (-gnRHS prob G u)
    (toEuclideanCLM_isSymmetric (gnHessian_isSymm hB hR G)) 0 δ using 1
  rw [sub_zero, Matrix.toEuclideanCLM_apply, neg_add_eq_sub]

/-- Variational optimality: `δ` globally minimizes `gnObjective` iff it solves the normal eqs. -/
theorem isGlobalMinimizer_gnObjective_iff {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u δ : EuclideanSpace ℝ (Fin prob.K)) : IsGlobalMinimizer (gnObjective prob G u) δ ↔
      (gnHessian prob G).toEuclideanLin δ = gnRHS prob G u := by
  have hPos := posDef_gnHessian hB hR hlam G
  have hExcess : ∀ η : EuclideanSpace ℝ (Fin prob.K),
      gnObjective prob G u η - gnObjective prob G u δ =
        ⟪(gnHessian prob G).toEuclideanLin δ - gnRHS prob G u, η - δ⟫_ℝ +
          (1 / 2 : ℝ) * ⟪η - δ, (gnHessian prob G).toEuclideanLin (η - δ)⟫_ℝ := fun η ↦ by
    rw [gnObjective_eq_quadraticModel hB hR G u η, gnObjective_eq_quadraticModel hB hR G u δ,
      Optimization.quadraticModel_diff_eq _ _ (toEuclideanCLM_isSymmetric hPos.isHermitian.isSymm)
        0 η δ, sub_zero, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, neg_add_eq_sub]
  refine ⟨fun hmin ↦ ?_, fun hsol η ↦ ?_⟩
  · by_contra hne
    have hneSub : (gnHessian prob G).toEuclideanLin δ - gnRHS prob G u ≠ 0 := sub_ne_zero.mpr hne
    set g := (gnHessian prob G).toEuclideanLin δ - gnRHS prob G u
    have hQuad : 0 ≤ ⟪g, (gnHessian prob G).toEuclideanLin g⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dot]
      simpa only [star_trivial] using
        (hPos.dotProduct_mulVec_pos (fun h ↦ hneSub (WithLp.ofLp_injective 2 h))).le
    let t : ℝ := ‖g‖ ^ 2 / (⟪g, (gnHessian prob G).toEuclideanLin g⟫_ℝ + 1)
    have hDec := hExcess (δ - t • g)
    have hIn1 : ⟪g, (δ - t • g) - δ⟫_ℝ = -t * ‖g‖ ^ 2 := by
      rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hIn2 : ⟪(δ - t • g) - δ, (gnHessian prob G).toEuclideanLin ((δ - t • g) - δ)⟫_ℝ =
        t ^ 2 * ⟪g, (gnHessian prob G).toEuclideanLin g⟫_ℝ := by
      rw [sub_sub_cancel_left, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
        inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [hIn1, hIn2] at hDec
    have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hneSub)
    have ht : 0 < t := div_pos hg2 (by linarith)
    have hlt1 : t * ⟪g, (gnHessian prob G).toEuclideanLin g⟫_ℝ < ‖g‖ ^ 2 := by
      dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith [hmin (δ - t • g)]
  · have hid := hExcess η
    rw [hsol, sub_self, inner_zero_left, zero_add] at hid
    have hnn : 0 ≤ ⟪η - δ, (gnHessian prob G).toEuclideanLin (η - δ)⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dot]
      simpa only [star_trivial] using hPos.posSemidef.dotProduct_mulVec_nonneg (η - δ).ofLp
    linarith

/-- Exact normal-equation satisfaction of `gnStep prob G u`. -/
theorem gnHessian_toEuclideanLin_gnStep {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)) :
    (gnHessian prob G).toEuclideanLin (gnStep prob G u) = gnRHS prob G u := by
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gnHessian hB hR hlam G)
  rw [gnStep_def, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hDet]
  exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)

/-- Uniqueness and explicit inverse formula for the repaired Gauss–Newton minimizer `gnStep`. -/
theorem existsUnique_gnStep {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)) :
    ∃! δ : EuclideanSpace ℝ (Fin prob.K), IsGlobalMinimizer (gnObjective prob G u) δ := by
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gnHessian hB hR hlam G)
  refine ⟨gnStep prob G u, (isGlobalMinimizer_gnObjective_iff hB hR hlam G u _).mpr
    (gnHessian_toEuclideanLin_gnStep hB hR hlam G u), fun δ hδ ↦ ?_⟩
  have hInv := congrArg (gnHessian prob G)⁻¹.toEuclideanLin
    ((isGlobalMinimizer_gnObjective_iff hB hR hlam G u δ).mp hδ)
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ hDet] at hInv
  simpa only [gnStep_def] using (WithLp.ofLp_injective 2 (Matrix.one_mulVec δ.ofLp)).symm.trans hInv

/-- Levenberg–Marquardt damped Hessian `gnHessian prob G + damp • 1`. -/
noncomputable def lmHessian (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (damp : ℝ) :
    Matrix (Fin prob.K) (Fin prob.K) ℝ :=
  gnHessian prob G + damp • (1 : Matrix (Fin prob.K) (Fin prob.K) ℝ)

theorem lmHessian_def (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (damp : ℝ) :
    lmHessian prob G damp = gnHessian prob G + damp • (1 : Matrix (Fin prob.K) (Fin prob.K) ℝ) :=
  by rfl

/-- Positive definiteness of Levenberg–Marquardt Hessian `lmHessian prob G damp`. -/
theorem posDef_lmHessian {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) {damp : ℝ} (hdamp : 0 ≤ damp) :
    (lmHessian prob G damp).PosDef := by
  rw [lmHessian_def]
  exact (posDef_gnHessian hB hR hlam G).add_posSemidef (Matrix.PosSemidef.one.smul hdamp)

/-- Positive definiteness of damped observation Gram matrices `Aᵀ * A + damp • 1` (`damp > 0`). -/
theorem posDef_dampedObsGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {damp : ℝ}
    (hdamp : 0 < damp) : (Aᵀ * A + damp • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have h1 : (damp • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hdamp
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    h1.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self A)

/-- Rank-2 BFGS secant Hessian update `H - (H s)(H s)ᵀ / ⟨s, H s⟩ + y yᵀ / ⟨s, y⟩`. -/
noncomputable def bfgsHessianUpdate {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ)
    (s y : EuclideanSpace ℝ (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  H - (⟪s, H.toEuclideanLin s⟫_ℝ)⁻¹ •
      Matrix.of (fun r c ↦ H.toEuclideanLin s r * H.toEuclideanLin s c) +
    (⟪s, y⟫_ℝ)⁻¹ • Matrix.of (fun r c ↦ y r * y c)

theorem bfgsHessianUpdate_def {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ)
    (s y : EuclideanSpace ℝ (Fin K)) : bfgsHessianUpdate H s y = H -
      (⟪s, H.toEuclideanLin s⟫_ℝ)⁻¹ •
        Matrix.of (fun r c ↦ H.toEuclideanLin s r * H.toEuclideanLin s c) +
      (⟪s, y⟫_ℝ)⁻¹ • Matrix.of (fun r c ↦ y r * y c) := by rfl

private lemma rankOne_mulVec_eq {K : ℕ} (u x : EuclideanSpace ℝ (Fin K)) :
    (Matrix.of (fun r c ↦ u r * u c)).toEuclideanLin x = ⟪u, x⟫_ℝ • u := by
  ext r
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- BFGS secant equation: `(bfgsHessianUpdate H s y).toEuclideanLin s = y`. -/
theorem bfgsHessianUpdate_toEuclideanLin_self {K : ℕ} {H : Matrix (Fin K) (Fin K) ℝ}
    (hH : H.PosDef) {s y : EuclideanSpace ℝ (Fin K)} (hcurv : 0 < ⟪s, y⟫_ℝ) :
    (bfgsHessianUpdate H s y).toEuclideanLin s = y := by
  have hs0 : s ≠ 0 := fun hs ↦ by rw [hs, inner_zero_left] at hcurv; exact lt_irrefl 0 hcurv
  have hsPos : 0 < ⟪s, H.toEuclideanLin s⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using
      hH.dotProduct_mulVec_pos (fun h ↦ hs0 (WithLp.ofLp_injective 2 h))
  have hSymS : ⟪H.toEuclideanLin s, s⟫_ℝ = ⟪s, H.toEuclideanLin s⟫_ℝ := real_inner_comm _ _
  have hSymY : ⟪y, s⟫_ℝ = ⟪s, y⟫_ℝ := real_inner_comm _ _
  rw [bfgsHessianUpdate_def, map_add, map_sub, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, rankOne_mulVec_eq,
    rankOne_mulVec_eq, smul_smul, smul_smul, hSymS, hSymY, inv_mul_cancel₀ hsPos.ne',
    inv_mul_cancel₀ hcurv.ne', one_smul, one_smul, sub_self, zero_add]

private lemma cholesky_rank1_nonneg {K : ℕ} {H : Matrix (Fin K) (Fin K) ℝ} (hH : H.PosDef)
    (s xv : EuclideanSpace ℝ (Fin K)) (hsPos : 0 < ⟪s, H.toEuclideanLin s⟫_ℝ) :
    0 ≤ ⟪xv, H.toEuclideanLin xv⟫_ℝ - (⟪s, H.toEuclideanLin s⟫_ℝ)⁻¹ * ⟪H.toEuclideanLin s, xv⟫_ℝ ^ 2
      ∧ (0 = ⟪xv, H.toEuclideanLin xv⟫_ℝ -
          (⟪s, H.toEuclideanLin s⟫_ℝ)⁻¹ * ⟪H.toEuclideanLin s, xv⟫_ℝ ^ 2 →
        ∃ c : ℝ, xv = c • s) := by
  have hLT := hH.posSemidef.transpose_choleskyLower_mul_self
  set L := hH.posSemidef.choleskyLower
  have hLnorm : ∀ z, ⟪z, H.toEuclideanLin z⟫_ℝ = ‖L.toEuclideanLin z‖ ^ 2 := fun z ↦ by
    rw [← hLT, Matrix.inner_transpose_mul_self_toEuclideanLin]
  have hLin : ⟪H.toEuclideanLin s, xv⟫_ℝ = ⟪L.toEuclideanLin s, L.toEuclideanLin xv⟫_ℝ := by
    rw [← hLT, Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose]
  have hLsPos : 0 < ‖L.toEuclideanLin s‖ ^ 2 := hLnorm s ▸ hsPos
  have hSq : ⟪L.toEuclideanLin s, L.toEuclideanLin xv⟫_ℝ ^ 2 ≤
      ‖L.toEuclideanLin s‖ ^ 2 * ‖L.toEuclideanLin xv‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (L.toEuclideanLin s) (L.toEuclideanLin xv)) 2
    simpa only [sq_abs, mul_pow] using h2
  refine ⟨by rw [hLin, hLnorm xv, hLnorm s, sub_nonneg, inv_mul_le_iff₀ hLsPos]; linarith,
    fun heq1 ↦ ?_⟩
  have hSqEq : ⟪L.toEuclideanLin s, L.toEuclideanLin xv⟫_ℝ ^ 2 =
      ‖L.toEuclideanLin s‖ ^ 2 * ‖L.toEuclideanLin xv‖ ^ 2 := by
    rw [hLin, hLnorm s, hLnorm xv] at heq1
    have h1 : (‖L.toEuclideanLin s‖ ^ 2)⁻¹ * ⟪L.toEuclideanLin s, L.toEuclideanLin xv⟫_ℝ ^ 2 =
        ‖L.toEuclideanLin xv‖ ^ 2 := by linarith
    rw [inv_mul_eq_iff_eq_mul₀ hLsPos.ne'] at h1; linarith
  set sL := L.toEuclideanLin s
  set xL := L.toEuclideanLin xv
  set c := ⟪sL, xL⟫_ℝ / ‖sL‖ ^ 2
  have hxL : ⟪xL, sL⟫_ℝ = ⟪sL, xL⟫_ℝ := real_inner_comm _ _
  have hne : ‖sL‖ ≠ 0 := fun h0 ↦ hLsPos.ne' (by simp [sL, h0])
  have hzero : ‖xL - c • sL‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hxL, mul_pow, sq_abs]
    dsimp only [c]
    field_simp [hne]
    nlinarith [hSqEq]
  have heqVec : L.toEuclideanLin (xv - c • s) = L.toEuclideanLin 0 := by
    rw [map_sub, map_smul, map_zero]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hInjL := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_choleskyLower_of_posDef hH)
  exact ⟨c, sub_eq_zero.mp <| WithLp.ofLp_injective 2 <| hInjL (congrArg WithLp.ofLp heqVec)⟩

/-- SPD preservation for BFGS rank-2 updates: if `H.PosDef` and `0 < ⟪s, y⟫_ℝ`, then
`(bfgsHessianUpdate H s y).PosDef`. -/
theorem posDef_bfgsHessianUpdate {K : ℕ} {H : Matrix (Fin K) (Fin K) ℝ} (hH : H.PosDef)
    {s y : EuclideanSpace ℝ (Fin K)} (hcurv : 0 < ⟪s, y⟫_ℝ) :
    (bfgsHessianUpdate H s y).PosDef := by
  have hs0 : s ≠ 0 := fun hs ↦ by rw [hs, inner_zero_left] at hcurv; exact lt_irrefl 0 hcurv
  have hsPos : 0 < ⟪s, H.toEuclideanLin s⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using
      hH.dotProduct_mulVec_pos (fun h ↦ hs0 (WithLp.ofLp_injective 2 h))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext r c; simp only [Matrix.conjTranspose_apply, bfgsHessianUpdate_def, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_trivial,
      hH.isHermitian.isSymm.apply]; ring
  · let xv : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 x
    have hrank : ∀ u : EuclideanSpace ℝ (Fin K),
        ⟪xv, (Matrix.of fun r c ↦ u r * u c).toEuclideanLin xv⟫_ℝ = ⟪u, xv⟫_ℝ ^ 2 := fun u ↦ by
      rw [rankOne_mulVec_eq, inner_smul_right, real_inner_comm xv u, sq]
    have hdot : star x ⬝ᵥ bfgsHessianUpdate H s y *ᵥ x = ⟪xv, H.toEuclideanLin xv⟫_ℝ -
        (⟪s, H.toEuclideanLin s⟫_ℝ)⁻¹ * ⟪H.toEuclideanLin s, xv⟫_ℝ ^ 2 +
        (⟪s, y⟫_ℝ)⁻¹ * ⟪y, xv⟫_ℝ ^ 2 := by
      have hsub : (bfgsHessianUpdate H s y).toEuclideanLin xv = H.toEuclideanLin xv -
          (⟪s, H.toEuclideanLin s⟫_ℝ)⁻¹ •
            (Matrix.of (fun r c ↦ H.toEuclideanLin s r * H.toEuclideanLin s c)).toEuclideanLin xv +
          (⟪s, y⟫_ℝ)⁻¹ • (Matrix.of (fun r c ↦ y r * y c)).toEuclideanLin xv := by
        rw [bfgsHessianUpdate_def, map_add, map_sub, map_smul, map_smul, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      rw [star_trivial, ← inner_toEuclideanLin_eq_dot (bfgsHessianUpdate H s y) xv xv, hsub,
        inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hrank, hrank]
    obtain ⟨hNonneg1, hEqZero⟩ := cholesky_rank1_nonneg hH s xv hsPos
    have hNonneg2 : 0 ≤ (⟪s, y⟫_ℝ)⁻¹ * ⟪y, xv⟫_ℝ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hcurv.le) (sq_nonneg _)
    rw [hdot]
    rcases lt_or_eq_of_le hNonneg1 with hpos1 | heq1
    · linarith
    · obtain ⟨c, hxvEq⟩ := hEqZero heq1
      have hc0 : c ≠ 0 := fun hc ↦ by
        rw [hc, zero_smul] at hxvEq; exact hx (congrArg WithLp.ofLp hxvEq)
      have hsy : ⟪y, s⟫_ℝ = ⟪s, y⟫_ℝ := real_inner_comm _ _
      rw [← heq1, zero_add, hxvEq, inner_smul_right, hsy]
      exact mul_pos (inv_pos.mpr hcurv) (sq_pos_of_ne_zero (mul_ne_zero hc0 hcurv.ne'))

/-- Erratum 5e disproof (covariance vs inverse): `B⁻¹ + Gᵀ R G` disagrees with `gnHessian`. -/
theorem printedGN_cov_not_inv_counterexample :
    ∃ (prob : VarAssimilationProb) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ),
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧
      (prob.B⁻¹ + ∑ k : Fin prob.M, (G k)ᵀ * prob.R k * G k) ≠ gnHessian prob G := by
  let prob : VarAssimilationProb :=
    { M := 1, K := 1, nobs := 1, t0 := 0, dt := 1, lam := 1, u0b := 0, B := 1,
      R := fun _ ↦ (4 : ℝ) • 1, H := fun _ x ↦ x, rollout := fun u _ ↦ u, v := fun _ ↦ 0 }
  let G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ := fun _ ↦ 1
  refine ⟨prob, G, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one.smul (by norm_num), fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  have hInv : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 := by
    simpa only [one_div] using smul_one_inv (K := 1) (a := (4 : ℝ)) (by norm_num)
  simp only [gnHessian_def, gnObsHessian_def, prob, G, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul, inv_one,
    hInv, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
  norm_num at h00

/-- Erratum 5e disproof (missing background term): omitting `- B⁻¹ (u - u^b)` gives zero step
when `d = 0` and `u ≠ u^b`. -/
theorem printedGN_missing_bg_grad_counterexample :
    ∃ (prob : VarAssimilationProb) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
      (u : EuclideanSpace ℝ (Fin prob.K)), prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧
      (∑ k : Fin prob.M, ((G k)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k)) = 0 ∧
      gnRHS prob G u ≠ 0 ∧ ¬ IsGlobalMinimizer (gnObjective prob G u) 0 := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let prob : VarAssimilationProb :=
    { M := 1, K := 1, nobs := 1, t0 := 0, dt := 1, lam := 1, u0b := 0, B := 1, R := fun _ ↦ 1,
      H := fun _ x ↦ x, rollout := fun w _ ↦ w, v := fun _ ↦ u }
  let G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ := fun _ ↦ 1
  have hmis : ∀ k : Fin prob.M, misfitVec prob u k = 0 := fun _ ↦ by simp [misfitVec_def, prob]
  refine ⟨prob, G, u, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one, ?_, ?_, ?_⟩
  · simp [hmis]
  · intro hz; have hv := congrArg (fun z : EuclideanSpace ℝ (Fin prob.K) ↦ z 0) hz
    simp [gnRHS_def, hmis, prob, u] at hv
  · intro hmin
    have h0 := (isGlobalMinimizer_gnObjective_iff Matrix.PosDef.one
      (fun _ ↦ Matrix.PosDef.one) (by norm_num [prob]) G u 0).mp hmin
    simp [gnRHS_def, hmis, prob, u] at h0

end GaussNewtonSystem

/-! ### B-Preconditioning, Algorithms, Local Systems & Witnesses -/

section PreconditioningAndAlgorithms

/-- `B`-preconditioned observation Gram matrix `λ * ∑ k, (G_k V)ᵀ R_k⁻¹ (G_k V)`. -/
noncomputable def precondObsHessian {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  prob.lam • ∑ k : Fin prob.M, (G k * V)ᵀ * (prob.R k)⁻¹ * (G k * V)

theorem precondObsHessian_def {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) : precondObsHessian prob G V =
      prob.lam • ∑ k : Fin prob.M, (G k * V)ᵀ * (prob.R k)⁻¹ * (G k * V) := by rfl

/-- `B`-preconditioned Hessian `I + λ * ∑ k, (G_k V)ᵀ R_k⁻¹ (G_k V)`. -/
noncomputable def precondHessian {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  1 + precondObsHessian prob G V

theorem precondHessian_def {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) :
    precondHessian prob G V = 1 + precondObsHessian prob G V := by rfl

/-- Repaired `B`-preconditioned RHS `Vᵀ gnRHS = λ ∑ k, (G_k V)ᵀ R_k⁻¹ d_k - Vᵀ B⁻¹ (u - u^b)`. -/
noncomputable def precondRHS {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (V : Matrix (Fin prob.K) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) : EuclideanSpace ℝ (Fin r) := prob.lam • (∑ k : Fin prob.M,
      ((G k * V)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k)) -
    Vᵀ.toEuclideanLin (prob.B⁻¹.toEuclideanLin (u - prob.u0b))

theorem precondRHS_def {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (V : Matrix (Fin prob.K) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) : precondRHS prob G V u = prob.lam • (∑ k : Fin prob.M,
        ((G k * V)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k)) -
      Vᵀ.toEuclideanLin (prob.B⁻¹.toEuclideanLin (u - prob.u0b)) := by rfl

/-- Positive definiteness of `precondHessian` for any `V : Matrix (Fin prob.K) (Fin r) ℝ`. -/
theorem posDef_precondHessian {r : ℕ} {prob : VarAssimilationProb} (hR : ∀ k, (prob.R k).PosDef)
    (hlam : 0 ≤ prob.lam) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) : (precondHessian prob G V).PosDef := by
  rw [precondHessian_def, precondObsHessian_def]
  refine Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_).smul hlam)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hR k).inv.posSemidef.conjTranspose_mul_mul_same (G k * V)

private lemma isUnit_of_mul_transpose_posDef {K : ℕ} {B V : Matrix (Fin K) (Fin K) ℝ}
    (hB : B.PosDef) (hV : V * Vᵀ = B) : IsUnit V := by
  have hVVT : IsUnit (V * Vᵀ) := hV.symm ▸ hB.isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hVVT
    rw [Matrix.det_mul, h0, zero_mul] at hdet; exact hdet.ne_zero rfl

/-- Fundamental cancellation `Vᵀ * B⁻¹ * V = 1` for square SPD factorizations `V * Vᵀ = B`. -/
theorem transpose_mul_inv_mul_eq_one {K : ℕ} {B V : Matrix (Fin K) (Fin K) ℝ}
    (hB : B.PosDef) (hV : V * Vᵀ = B) : Vᵀ * B⁻¹ * V = 1 := by
  have hDetV := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_transpose_posDef hB hV)
  have hDetVT : IsUnit Vᵀ.det := by simpa only [Matrix.det_transpose] using hDetV
  have hBinv : B⁻¹ = (Vᵀ)⁻¹ * V⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hV, Matrix.mul_assoc V Vᵀ _, ← Matrix.mul_assoc Vᵀ _,
      Matrix.mul_nonsing_inv Vᵀ hDetVT, Matrix.one_mul, Matrix.mul_nonsing_inv V hDetV]
  rw [hBinv, ← Matrix.mul_assoc Vᵀ (Vᵀ)⁻¹ _, Matrix.mul_nonsing_inv Vᵀ hDetVT, Matrix.one_mul,
    Matrix.nonsing_inv_mul V hDetV]

/-- Congruence identity `Vᵀ * gnHessian prob G * V = precondHessian prob G V`. -/
theorem transpose_mul_gnHessian_mul_eq {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    {V : Matrix (Fin prob.K) (Fin prob.K) ℝ} (hV : V * Vᵀ = prob.B)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) :
    Vᵀ * gnHessian prob G * V = precondHessian prob G V := by
  rw [gnHessian_def, gnObsHessian_def, precondHessian_def, precondObsHessian_def, Matrix.mul_add,
    Matrix.add_mul, transpose_mul_inv_mul_eq_one hB hV, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exact RHS transformation identity `Vᵀ (gnRHS prob G u) = precondRHS prob G V u`. -/
theorem transpose_toEuclideanLin_gnRHS_eq {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)) :
    Vᵀ.toEuclideanLin (gnRHS prob G u) = precondRHS prob G V u := by
  rw [gnRHS_def, precondRHS_def, map_sub, map_smul, map_sum]
  congr 1; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc, Matrix.transpose_mul]

/-- Pseudoinverse control-variable form for rectangular `V * Vᵀ = prob.B`. -/
theorem precondRHS_eq_pinv_control {r : ℕ} {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    {V : Matrix (Fin prob.K) (Fin r) ℝ} (hV : V * Vᵀ = prob.B)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)) :
    let w := V.pinv.toEuclideanLin (u - prob.u0b)
    V.toEuclideanLin w = u - prob.u0b ∧ precondRHS prob G V u = prob.lam • (∑ k : Fin prob.M,
      ((G k * V)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k)) - w := by
  have hInj : Function.Injective V.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective V).mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hV] using hB.isUnit)
  have hPinv : V.pinv = Vᵀ * prob.B⁻¹ := by
    rw [Matrix.pinv_eq_of_vecMul_injective hInj, Matrix.conjTranspose_eq_transpose_of_trivial, hV]
  have hDetB := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hMul : V * V.pinv = 1 := by
    rw [hPinv, ← Matrix.mul_assoc, hV, Matrix.mul_nonsing_inv _ hDetB]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_toEuclideanLin_apply, hMul]
    exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  · rw [precondRHS_def, ← Matrix.mul_toEuclideanLin_apply, ← hPinv]

/-- General (possibly rectangular) reduction from `B`-preconditioned to Gauss–Newton normal eqs. -/
theorem gnNormalEq_of_precondNormalEq {r : ℕ} {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    {V : Matrix (Fin prob.K) (Fin r) ℝ} (hV : V * Vᵀ = prob.B)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (u : EuclideanSpace ℝ (Fin prob.K))
    (δw : EuclideanSpace ℝ (Fin r))
    (hpre : (precondHessian prob G V).toEuclideanLin δw = precondRHS prob G V u) :
    (gnHessian prob G).toEuclideanLin (V.toEuclideanLin δw) = gnRHS prob G u := by
  have hDetB := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hLeft : (prob.B⁻¹ * V).toEuclideanLin ((precondHessian prob G V).toEuclideanLin δw) =
      (gnHessian prob G).toEuclideanLin (V.toEuclideanLin δw) := by
    have hMat : (prob.B⁻¹ * V) * precondHessian prob G V = gnHessian prob G * V := by
      rw [precondHessian_def, precondObsHessian_def, gnHessian_def, gnObsHessian_def,
        Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sum, Matrix.sum_mul]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc (prob.B⁻¹ * V) * ((G k * V)ᵀ * (prob.R k)⁻¹ * (G k * V))
          = (prob.B⁻¹ * (V * Vᵀ)) * ((G k)ᵀ * (prob.R k)⁻¹ * G k) * V := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((G k)ᵀ * (prob.R k)⁻¹ * G k) * V := by
              rw [hV, Matrix.nonsing_inv_mul _ hDetB, Matrix.one_mul]
    rw [← Matrix.mul_toEuclideanLin_apply, hMat, Matrix.mul_toEuclideanLin_apply]
  have hRight : (prob.B⁻¹ * V).toEuclideanLin (precondRHS prob G V u) = gnRHS prob G u := by
    rw [← transpose_toEuclideanLin_gnRHS_eq, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc,
      hV, Matrix.nonsing_inv_mul _ hDetB]
    exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  exact hLeft.symm.trans ((congrArg (prob.B⁻¹ * V).toEuclideanLin hpre).trans hRight)

/-- Full equivalence between `B`-preconditioned and direct Gauss–Newton normal equations for square
`V * Vᵀ = prob.B`, via `Matrix.symmPrecond_toEuclideanLin_eq_iff`. -/
theorem precondNormalEq_iff_gnNormalEq {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    {V : Matrix (Fin prob.K) (Fin prob.K) ℝ} (hV : V * Vᵀ = prob.B)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (u δw : EuclideanSpace ℝ (Fin prob.K)) :
    (precondHessian prob G V).toEuclideanLin δw = precondRHS prob G V u ↔
      (gnHessian prob G).toEuclideanLin (V.toEuclideanLin δw) = gnRHS prob G u := by
  have hDetV := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_transpose_posDef hB hV)
  have hDetVT : IsUnit Vᵀ.det := by simpa only [Matrix.det_transpose] using hDetV
  have hUnitVT : IsUnit Vᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr hDetVT
  have hSplit := Matrix.symmPrecond_toEuclideanLin_eq_iff (A := gnHessian prob G) (L := (Vᵀ)⁻¹)
    (Matrix.isUnit_nonsing_inv_iff.mpr hUnitVT) (gnRHS prob G u) (V.toEuclideanLin δw)
  have hVTInv : ((Vᵀ)⁻¹)⁻¹ = Vᵀ := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Vᵀ hDetVT)
  have hVTConj : ((Vᵀ)⁻¹)ᴴ = V⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose]
  have hVinvV : V⁻¹.toEuclideanLin (V.toEuclideanLin δw) = δw := by
    rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ hDetV]
    exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hVTInv, Matrix.transpose_transpose, hVTConj,
    transpose_mul_gnHessian_mul_eq hB hV G, hVinvV, transpose_toEuclideanLin_gnRHS_eq] at hSplit

/-- Inner-loop exact BLanczos solve for `δw = precondHessian⁻¹ precondRHS`. -/
noncomputable def alg7BLanczosStep {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)) :
    EuclideanSpace ℝ (Fin r) := (precondHessian prob G V)⁻¹.toEuclideanLin (precondRHS prob G V u)

theorem alg7BLanczosStep_def {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (V : Matrix (Fin prob.K) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) : alg7BLanczosStep prob G V u =
      (precondHessian prob G V)⁻¹.toEuclideanLin (precondRHS prob G V u) := by rfl

/-- Outer-loop `B`-preconditioned 4D-Var update `u + V (alg7BLanczosStep prob G V u)`. -/
noncomputable def alg64DVarStep {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
    (V : Matrix (Fin prob.K) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)) :
    EuclideanSpace ℝ (Fin prob.K) := u + V.toEuclideanLin (alg7BLanczosStep prob G V u)

theorem alg64DVarStep_def {r : ℕ} (prob : VarAssimilationProb)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (V : Matrix (Fin prob.K) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin prob.K)) :
    alg64DVarStep prob G V u = u + V.toEuclideanLin (alg7BLanczosStep prob G V u) := by rfl

/-- Equivalence `alg64DVarStep prob G V u = u + gnStep prob G u` for any `V * Vᵀ = prob.B`. -/
theorem alg64DVarStep_eq_gnStep {r : ℕ} {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam)
    {V : Matrix (Fin prob.K) (Fin r) ℝ} (hV : V * Vᵀ = prob.B)
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)) :
    alg64DVarStep prob G V u = u + gnStep prob G u := by
  have hDetPre := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_precondHessian hR hlam G V).isUnit
  have hSolW : (precondHessian prob G V).toEuclideanLin (alg7BLanczosStep prob G V u) =
      precondRHS prob G V u := by
    rw [alg7BLanczosStep_def, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hDetPre]
    exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  have hInv := congrArg (gnHessian prob G)⁻¹.toEuclideanLin
    (gnNormalEq_of_precondNormalEq hB hV G u _ hSolW)
  have hDetGN := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gnHessian hB hR hlam G)
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ hDetGN] at hInv
  have h1x : (1 : Matrix (Fin prob.K) (Fin prob.K) ℝ).toEuclideanLin
      (V.toEuclideanLin (alg7BLanczosStep prob G V u)) =
      V.toEuclideanLin (alg7BLanczosStep prob G V u) :=
    WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  rw [alg64DVarStep_def, ← h1x, hInv, gnStep_def]

/-- Canonical Cholesky transpose preconditioning factor `V` with `V * Vᵀ = B` and `IsUnit V`. -/
theorem exists_cholesky_precondFactor {K : ℕ} {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosDef) :
    ∃ V : Matrix (Fin K) (Fin K) ℝ, V * Vᵀ = B ∧ IsUnit V := by
  refine ⟨hB.posSemidef.choleskyLowerᵀ, ?_, ?_⟩
  · rw [Matrix.transpose_transpose]; exact hB.posSemidef.transpose_choleskyLower_mul_self
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_choleskyLower_of_posDef hB)

/-- Local subdomain Gauss–Newton Hessian on `(j, i)`. -/
noncomputable def localGnHessian (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (j : Fin dd.Q) (i : Fin dd.P) :
    Matrix (Fin (spaceIdxCast dd hK i).card) (Fin (spaceIdxCast dd hK i).card) ℝ :=
  restrictCovMat (spaceIdxCast dd hK i) prob.B⁻¹ +
    prob.lam • ∑ k ∈ timeIdxCast dd hM j,
      let Gk := restrictObsMat (obsIdx i) (spaceIdxCast dd hK i) (G k)
      Gkᵀ * restrictCovMat (obsIdx i) (prob.R k)⁻¹ * Gk

theorem localGnHessian_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (j : Fin dd.Q) (i : Fin dd.P) :
    localGnHessian prob dd hK hM obsIdx G j i = restrictCovMat (spaceIdxCast dd hK i) prob.B⁻¹ +
      prob.lam • ∑ k ∈ timeIdxCast dd hM j,
        let Gk := restrictObsMat (obsIdx i) (spaceIdxCast dd hK i) (G k)
        Gkᵀ * restrictCovMat (obsIdx i) (prob.R k)⁻¹ * Gk := by rfl

/-- Positive definiteness of every subdomain local Gauss–Newton Hessian `localGnHessian`. -/
theorem posDef_localGnHessian {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (j : Fin dd.Q) (i : Fin dd.P) :
    (localGnHessian prob dd hK hM obsIdx G j i).PosDef := by
  refine (posDef_restrictCovMat (spaceIdxCast dd hK i) hB.inv).add_posSemidef
    ((Matrix.posSemidef_sum (timeIdxCast dd hM j) fun k _ ↦ ?_).smul hlam)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_restrictCovMat (obsIdx i) (hR k).inv).posSemidef.conjTranspose_mul_mul_same _

/-- Local subdomain Gauss–Newton step `δu_{ji} = (localGnHessian)⁻¹ rhs` on `(j, i)`. -/
noncomputable def localGnStep (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (j : Fin dd.Q) (i : Fin dd.P)
    (rhs : EuclideanSpace ℝ (Fin (spaceIdxCast dd hK i).card)) :
    EuclideanSpace ℝ (Fin (spaceIdxCast dd hK i).card) :=
  (localGnHessian prob dd hK hM obsIdx G j i)⁻¹.toEuclideanLin rhs

theorem localGnStep_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (j : Fin dd.Q) (i : Fin dd.P)
    (rhs : EuclideanSpace ℝ (Fin (spaceIdxCast dd hK i).card)) :
    localGnStep prob dd hK hM obsIdx G j i rhs =
      (localGnHessian prob dd hK hM obsIdx G j i)⁻¹.toEuclideanLin rhs := by rfl

/-- Exact normal-equation satisfaction of `localGnStep` on subdomain `(j, i)`. -/
theorem localGnHessian_toEuclideanLin_localGnStep {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (j : Fin dd.Q) (i : Fin dd.P)
    (rhs : EuclideanSpace ℝ (Fin (spaceIdxCast dd hK i).card)) :
    (localGnHessian prob dd hK hM obsIdx G j i).toEuclideanLin
      (localGnStep prob dd hK hM obsIdx G j i rhs) = rhs := by
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_localGnHessian hB hR hlam dd hK hM obsIdx G j i).isUnit
  rw [localGnStep_def, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hDet]
  exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)

/-- Uniqueness of the local Gauss–Newton normal-equation solution on subdomain `(j, i)`. -/
theorem existsUnique_localGnStep {prob : VarAssimilationProb} (hB : prob.B.PosDef)
    (hR : ∀ k, (prob.R k).PosDef) (hlam : 0 ≤ prob.lam) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ) (j : Fin dd.Q) (i : Fin dd.P)
    (rhs : EuclideanSpace ℝ (Fin (spaceIdxCast dd hK i).card)) :
    ∃! δ : EuclideanSpace ℝ (Fin (spaceIdxCast dd hK i).card),
      (localGnHessian prob dd hK hM obsIdx G j i).toEuclideanLin δ = rhs := by
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_localGnHessian hB hR hlam dd hK hM obsIdx G j i).isUnit
  refine ⟨localGnStep prob dd hK hM obsIdx G j i rhs,
    localGnHessian_toEuclideanLin_localGnStep hB hR hlam dd hK hM obsIdx G j i rhs, fun δ hδ ↦ ?_⟩
  have hInv := congrArg (localGnHessian prob dd hK hM obsIdx G j i)⁻¹.toEuclideanLin hδ
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ hDet] at hInv
  simpa only [localGnStep_def] using
    (WithLp.ofLp_injective 2 (Matrix.one_mulVec δ.ofLp)).symm.trans hInv

/-- Final gather operator of Algorithm 1 choosing a cost-minimizing extended local candidate. -/
noncomputable def alg1Gather (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (uLoc : Fin dd.Q → ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    EuclideanSpace ℝ (Fin prob.K) :=
  let pMin := Classical.choose (exists_min_extLocalVec prob dd hK hQ hP uLoc)
  extLocalVec dd hK uLoc pMin.1 pMin.2

theorem alg1Gather_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (uLoc : Fin dd.Q → ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    alg1Gather prob dd hK hQ hP uLoc = extLocalVec dd hK uLoc
      (Classical.choose (exists_min_extLocalVec prob dd hK hQ hP uLoc)).1
      (Classical.choose (exists_min_extLocalVec prob dd hK hQ hP uLoc)).2 := by rfl

/-- Algorithm 1 gather `alg1Gather` agrees with the Section 3 candidate `tildeUDA`. -/
theorem alg1Gather_eq_tildeUDA (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (uLoc : Fin dd.Q → ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    alg1Gather prob dd hK hQ hP uLoc = tildeUDA prob dd hK hQ hP uLoc := by
  rw [alg1Gather_def prob dd, tildeUDA_def prob dd]

/-- Optimality of `alg1Gather` across all `Q * P` subdomains. -/
theorem costFunctional_alg1Gather_le (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (uLoc : Fin dd.Q → ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card))
    (j : Fin dd.Q) (i : Fin dd.P) : prob.costFunctional (alg1Gather prob dd hK hQ hP uLoc) ≤
      prob.costFunctional (extLocalVec dd hK uLoc j i) :=
  Classical.choose_spec (exists_min_extLocalVec prob dd hK hQ hP uLoc) (j, i)

/-- Erratum 5f disproof: omitting `δu = V δw` from the preconditioned normal equations yields
`2 / 5 ≠ 4 / 5` even at `u = u^b`. -/
theorem printedPrecond_change_of_vars_counterexample :
    ∃ (prob : VarAssimilationProb) (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
      (V : Matrix (Fin prob.K) (Fin prob.K) ℝ) (u : EuclideanSpace ℝ (Fin prob.K)),
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧ V * Vᵀ = prob.B ∧
      gnHessian prob G ≠ precondHessian prob G V ∧
      (precondHessian prob G V)⁻¹.toEuclideanLin (prob.lam • ∑ k : Fin prob.M,
        ((G k * V)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k)) ≠ gnStep prob G u := by
  let prob : VarAssimilationProb :=
    { M := 1, K := 1, nobs := 1, t0 := 0, dt := 1, lam := 1, u0b := 0, B := (4 : ℝ) • 1,
      R := fun _ ↦ 1, H := fun _ x ↦ x, rollout := fun w _ ↦ w, v := fun _ ↦ WithLp.toLp 2 ![1] }
  let G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ := fun _ ↦ 1
  let V : Matrix (Fin prob.K) (Fin prob.K) ℝ := (2 : ℝ) • 1
  have hBPos : prob.B.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hVT : Vᵀ = V := by simp [V]
  have hV : V * Vᵀ = prob.B := by
    rw [hVT]; simp only [V, prob, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  have hPreH : precondHessian prob G V = (5 : ℝ) • 1 := by
    rw [precondHessian_def, precondObsHessian_def]
    simp only [prob, G, V, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one, inv_one, Matrix.mul_smul,
      smul_smul]
    ext r c; fin_cases r; fin_cases c; simp; norm_num
  have hPreInv : (precondHessian prob G V)⁻¹ = (1 / 5 : ℝ) • 1 := by
    rw [hPreH]; simpa only [one_div] using smul_one_inv (K := 1) (a := (5 : ℝ)) (by norm_num)
  have hBInv : prob.B⁻¹ = (1 / 4 : ℝ) • 1 := by
    simpa only [one_div] using smul_one_inv (K := 1) (a := (4 : ℝ)) (by norm_num)
  have hGNH : gnHessian prob G = (5 / 4 : ℝ) • 1 := by
    rw [gnHessian_def, gnObsHessian_def, hBInv]
    simp only [prob, G, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.transpose_one, Matrix.mul_one, inv_one, one_smul]
    ext r c; fin_cases r; fin_cases c; simp; norm_num
  have hGNInv : (gnHessian prob G)⁻¹ = (4 / 5 : ℝ) • 1 := by
    rw [hGNH]
    simpa only [one_div, inv_div] using smul_one_inv (K := 1) (a := (5 / 4 : ℝ)) (by norm_num)
  refine ⟨prob, G, V, 0, hBPos, fun _ ↦ Matrix.PosDef.one, hV, fun hEqH ↦ ?_, fun heq ↦ ?_⟩
  · have h00 := congrFun (congrFun hEqH 0) 0
    rw [hGNH, hPreH] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin prob.K) ↦ z 0) heq
    simp only [gnStep_def, gnRHS_def, misfitVec_def, hPreInv, hGNInv, hBInv, prob, G, V,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_one, Matrix.one_mul,
      Matrix.transpose_smul, Matrix.transpose_one, inv_one, one_smul, sub_zero, map_zero,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at h0
    norm_num at h0

/-- Non-degenerate multi-step (`M = 3`), multi-dimensional (`K = 3`, `nobs = 2`) 4D-Var witness
with non-diagonal `B = V * Vᵀ`, distinct step TLMs, nonzero misfits, and overlapping DD. -/
theorem exists_algorithm_nondegenerate_witness :
    ∃ (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
      (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
      (G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ)
      (stepTLM : ℕ → Matrix (Fin prob.K) (Fin prob.K) ℝ) (V : Matrix (Fin prob.K) (Fin prob.K) ℝ)
      (u : EuclideanSpace ℝ (Fin prob.K))
      (uLoc : Fin dd.Q → ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)),
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧ V * Vᵀ = prob.B ∧ IsUnit V ∧
      cumTLM stepTLM 2 ≠ stepTLM 1 ∧ (gnHessian prob G).PosDef ∧
      (precondHessian prob G V).PosDef ∧
      IsGlobalMinimizer (gnObjective prob G u) (gnStep prob G u) ∧
      alg64DVarStep prob G V u = u + gnStep prob G u ∧
      gnObjective prob G u (gnStep prob G u) < gnObjective prob G u 0 ∧
      (∀ j i, prob.costFunctional (alg1Gather prob dd hK hQ hP uLoc) ≤
        prob.costFunctional (extLocalVec dd hK uLoc j i)) := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 2]]
  let B : Matrix (Fin 3) (Fin 3) ℝ := V * Vᵀ
  have hDetV : IsUnit V.det := by
    have : V.det = 2 := by simp [V, Matrix.det_fin_three]
    rw [this]; exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hVUnit : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).mpr hDetV
  have hBPos : B.PosDef := by
    change (V * Vᵀ).PosDef; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.mul_conjTranspose_self V (Matrix.vecMul_injective_iff_isUnit.mpr hVUnit)
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  have hRPos : Rmat.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hRinv : Rmat⁻¹ = Matrix.diagonal ![1 / 2, 1 / 4] := Matrix.inv_eq_right_inv <| by
    rw [show Rmat * Matrix.diagonal ![1 / 2, 1 / 4] =
      Matrix.diagonal (![2, 4] * ![1 / 2, 1 / 4]) from Matrix.diagonal_mul_diagonal _ _]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  let Hmat : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 1]]
  let stepTLM : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ if j = 0 then (2 : ℝ) • 1 else (3 : ℝ) • 1
  let prob : VarAssimilationProb :=
    { M := 3, K := 3, nobs := 2, t0 := 0, dt := 1, lam := 1, u0b := WithLp.toLp 2 ![1, 0, 0],
      B := B, R := fun _ ↦ Rmat, H := fun _ x ↦ Hmat.toEuclideanLin x,
      rollout := fun w k ↦ (cumTLM stepTLM k.1).toEuclideanLin w,
      v := fun _ ↦ WithLp.toLp 2 ![2, 1] }
  let dd : DiscreteSpaceTimeDecomp :=
    { Q := 2, P := 2, M := 3, K := 3, timeIdx := fun j ↦ if j = 0 then {0, 1} else {1, 2},
      spaceIdx := fun i ↦ if i = 0 then {0, 1} else {1, 2} }
  let G : Fin prob.M → Matrix (Fin prob.nobs) (Fin prob.K) ℝ :=
    linearizedObsOp (fun _ ↦ Hmat) stepTLM
  let u : EuclideanSpace ℝ (Fin prob.K) := WithLp.toLp 2 ![0, 1, 0]
  let uLoc : Fin dd.Q → ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card) :=
    fun _ i ↦ dd.discSpaceRestrict i u
  have hStepNe : cumTLM stepTLM 2 ≠ stepTLM 1 := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp only [cumTLM_succ, cumTLM_zero, stepTLM, ite_true, ite_false, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, one_ne_zero] at h00
    norm_num at h00
  have hMin : IsGlobalMinimizer (gnObjective prob G u) (gnStep prob G u) :=
    (isGlobalMinimizer_gnObjective_iff hBPos (fun _ ↦ hRPos) (by norm_num [prob]) G u _).mpr
      (gnHessian_toEuclideanLin_gnStep hBPos (fun _ ↦ hRPos) (by norm_num [prob]) G u)
  have hDescent : gnObjective prob G u (gnStep prob G u) < gnObjective prob G u 0 := by
    have h0Not : ¬ IsGlobalMinimizer (gnObjective prob G u) 0 := fun h0 ↦ by
      have hRhs := (isGlobalMinimizer_gnObjective_iff hBPos (fun _ ↦ hRPos)
        (by norm_num [prob]) G u 0).mp h0
      rw [map_zero, gnRHS_def] at hRhs
      have hEqBg : prob.B⁻¹.toEuclideanLin (u - prob.u0b) = prob.lam • ∑ k : Fin prob.M,
          ((G k)ᵀ * (prob.R k)⁻¹).toEuclideanLin (misfitVec prob u k) :=
        (eq_of_sub_eq_zero hRhs.symm).symm
      have hMulB := congrArg B.toEuclideanLin hEqBg
      have hDetB := (Matrix.isUnit_iff_isUnit_det _).mp hBPos.isUnit
      have hL : B.toEuclideanLin (prob.B⁻¹.toEuclideanLin (u - prob.u0b)) = u - prob.u0b := by
        rw [← Matrix.mul_toEuclideanLin_apply]; change (B * B⁻¹).toEuclideanLin (u - prob.u0b) = _
        rw [Matrix.mul_nonsing_inv _ hDetB]; exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
      have hBrow2 : ∀ z : EuclideanSpace ℝ (Fin 3), (B.toEuclideanLin z) 2 = 4 * z 2 := fun z ↦ by
        have hr0 : B 2 0 = 0 := by dsimp [B]; rw [Matrix.mul_apply]; simp [V, Fin.sum_univ_three]
        have hr1 : B 2 1 = 0 := by dsimp [B]; rw [Matrix.mul_apply]; simp [V, Fin.sum_univ_three]
        have hr2 : B 2 2 = 4 := by
          dsimp [B]; rw [Matrix.mul_apply]; simp [V, Fin.sum_univ_three]; norm_num
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hr0, hr1, hr2]; ring
      have hH0 : ∀ w : EuclideanSpace ℝ (Fin 3), Hmat.toEuclideanLin w =
          WithLp.toLp 2 ![w 0, w 2] := fun w ↦ by
        ext i; fin_cases i <;> simp [Hmat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      have hmis : ∀ k : Fin prob.M, misfitVec prob u k = WithLp.toLp 2 ![2, 1] := fun k ↦ by
        ext i; rw [misfitVec_def]
        fin_cases k <;> fin_cases i <;>
          simp [prob, hH0, cumTLM_succ, cumTLM_zero, stepTLM, Matrix.toLpLin_apply, u]
      have hTerm : ∀ c : ℝ,
          (((Hmat * (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)))ᵀ * Rmat⁻¹).toEuclideanLin
            (WithLp.toLp 2 ![2, 1])) 2 = c / 4 := fun c ↦ by
        simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hRinv, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_two, Hmat]
        norm_num [Matrix.mul_apply, Matrix.diagonal_apply]; ring
      have hCoord := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) (hL.symm.trans hMulB)
      rw [hBrow2, PiLp.sub_apply, show (u 2 : ℝ) = 0 by simp [u],
        show (prob.u0b 2 : ℝ) = 0 by simp [prob], sub_zero, PiLp.smul_apply, smul_eq_mul,
        show prob.lam = 1 by rfl, one_mul, Fin.sum_univ_three, PiLp.add_apply, PiLp.add_apply]
        at hCoord
      have hs0 : stepTLM 0 = (2 : ℝ) • 1 := by simp [stepTLM]
      have hs1 : stepTLM 1 = (3 : ℝ) • 1 := by simp [stepTLM]
      simp only [prob, G, linearizedObsOp_def, hmis, Fin.val_zero, Fin.val_one, Fin.val_two,
        cumTLM_succ, cumTLM_zero, hs0, hs1, Matrix.mul_one] at hCoord
      have ha : ((Hmatᵀ * Rmat⁻¹).toEuclideanLin (WithLp.toLp 2 ![2, 1])) 2 = 1 / 4 := by
        simpa only [Matrix.mul_one, one_smul] using hTerm 1
      have hb := hTerm 2
      have hc := hTerm 6
      rw [show ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = (6 : ℝ) • 1 by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num] at hCoord
      rw [ha, hb, hc] at hCoord; norm_num at hCoord
    exact lt_of_le_of_ne (hMin 0) fun heq ↦ h0Not fun y ↦ heq ▸ hMin y
  exact ⟨prob, dd, rfl, by decide, by decide, G, stepTLM, V, u, uLoc, hBPos, fun _ ↦ hRPos, rfl,
    hVUnit, hStepNe, posDef_gnHessian hBPos (fun _ ↦ hRPos) (by norm_num [prob]) G,
    posDef_precondHessian (fun _ ↦ hRPos) (by norm_num [prob]) G V, hMin,
    alg64DVarStep_eq_gnStep hBPos (fun _ ↦ hRPos) (by norm_num [prob]) rfl G u, hDescent,
    costFunctional_alg1Gather_le prob dd rfl (by decide) (by decide) uLoc⟩

end PreconditioningAndAlgorithms

end Papers.arxiv_2205_06649

end
