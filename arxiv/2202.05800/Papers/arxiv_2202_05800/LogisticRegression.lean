module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2202_05800.ConvexDefs

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Regularized Logistic Regression Instantiation for Federated Learning

Formalization of the scalar logistic loss, regularized empirical logistic regression local
objectives, exact gradient and Hessian quadratic-form formulas, and verification of local and
federated smooth strong convexity with Lipschitz Hessians (`arXiv:2202.05800v2`).

## Main declarations

* `logisticLoss`, `logisticLoss_def`: scalar logistic loss $l(u, y) = \log(1 + e^{-y u})$.
* `logisticAgentCost`, `logisticAgentCost_def`: regularized local empirical logistic regression
  objective.
* `gradient_logisticAgentCost`: exact gradient formula for `logisticAgentCost`.
* `dotProduct_hessianMat_logisticAgentCost_mulVec`: exact Hessian quadratic form of
  `logisticAgentCost`.
* `isLocalSmoothStronglyConvex_logisticAgentCost`,
  `isFedSmoothStronglyConvex_logisticAgentCost`: verification of `IsLocalSmoothStronglyConvex`
  and `IsFedSmoothStronglyConvex` with explicit strong-convexity, smoothness, and Hessian
  Lipschitz constants.

## Source correspondence

Corresponds to `JMLR/section_2.tex` (`lines 29–38`) and `JMLR/section_5.tex`
(`arXiv:2202.05800v2`):
* Section 2 (regularized logistic loss and Assumption 1): `logisticLoss`,
  `logisticAgentCost`, `gradient_logisticAgentCost`,
  `dotProduct_hessianMat_logisticAgentCost_mulVec`,
  `isLocalSmoothStronglyConvex_logisticAgentCost`,
  `isFedSmoothStronglyConvex_logisticAgentCost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05800

open InnerProductSpace Matrix Optimization
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

section LogisticRegression

private lemma dotProduct_self_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma dotProduct_smul_one_mulVec {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp]

private lemma l2_opNorm_le_of_isSymm_abs_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ v : EuclideanSpace ℝ (Fin n), |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ C * ‖v‖ ^ 2) :
    ‖A‖ ≤ C := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [hHerm.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hC]
  intro j
  let v := hHerm.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one j
  have hvv : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = hHerm.eigenvalues j := by
    rw [hHerm.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp, hv,
      one_pow, mul_one]
  rw [Real.norm_eq_abs, ← hvv]; simpa [hv] using hquad v

/-- Scalar logistic loss $l(u, y) = \log(1 + e^{-y u})$. -/
@[expose]
noncomputable def logisticLoss (u y : ℝ) : ℝ := Real.log (1 + Real.exp (-y * u))

/-- Definitional expansion of `logisticLoss`. -/
theorem logisticLoss_def (u y : ℝ) : logisticLoss u y = Real.log (1 + Real.exp (-y * u)) := rfl

/-- Regularized local empirical logistic regression objective:
$\frac{1}{N_i} \sum_{j=1}^{N_i} \log(1 + e^{-y_j \langle X_j, \theta \rangle}) +
\frac{\mu}{2} \|\theta\|_2^2$. -/
@[expose]
noncomputable def logisticAgentCost {n N_i : ℕ}
    (X : Fin N_i → EuclideanSpace ℝ (Fin n)) (y : Fin N_i → ℝ) (μ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N_i : ℝ)⁻¹ * (∑ j : Fin N_i, logisticLoss ⟪X j, θ⟫_ℝ (y j)) + (μ / 2) * ‖θ‖ ^ 2

/-- Definitional expansion of `logisticAgentCost`. -/
theorem logisticAgentCost_def {n N_i : ℕ}
    (X : Fin N_i → EuclideanSpace ℝ (Fin n)) (y : Fin N_i → ℝ) (μ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    logisticAgentCost X y μ θ =
      (N_i : ℝ)⁻¹ * (∑ j : Fin N_i, logisticLoss ⟪X j, θ⟫_ℝ (y j)) + (μ / 2) * ‖θ‖ ^ 2 := rfl

private noncomputable def logOnePlusExp (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

private noncomputable def sigmoid (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)

private noncomputable def sigmoidDeriv (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z) ^ 2

private lemma contDiff_logOnePlusExp : ContDiff ℝ 2 logOnePlusExp :=
  (contDiff_const.add Real.contDiff_exp).log fun z ↦ by positivity

private lemma hasDerivAt_logOnePlusExp (z : ℝ) : HasDerivAt logOnePlusExp (sigmoid z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp z) z :=
    (Real.hasDerivAt_exp z).const_add 1
  have hlog : logOnePlusExp = fun t ↦ Real.log (1 + Real.exp t) := rfl
  rw [hlog]
  simpa only [sigmoid, Function.comp_def, div_eq_inv_mul, mul_comm] using
    h1.log (by positivity : 1 + Real.exp z ≠ 0)

private lemma hasDerivAt_sigmoid (z : ℝ) : HasDerivAt sigmoid (sigmoidDeriv z) z := by
  have hnum := Real.hasDerivAt_exp z
  have hq := hnum.div (hnum.const_add 1) (by positivity : 1 + Real.exp z ≠ 0)
  refine hq.congr_deriv ?_; dsimp [sigmoidDeriv]; ring

private lemma hasDerivAt_sigmoidDeriv (z : ℝ) :
    HasDerivAt sigmoidDeriv (Real.exp z * (1 - Real.exp z) / (1 + Real.exp z) ^ 3) z := by
  have hnum := Real.hasDerivAt_exp z
  have h1 := hnum.const_add 1
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t) ^ 2)
      (2 * (1 + Real.exp z) * Real.exp z) z := by
    refine (h1.pow 2).congr_deriv ?_; simp
  have hq := hnum.div hden (by positivity : (1 + Real.exp z) ^ 2 ≠ 0)
  refine hq.congr_deriv ?_
  have hpos : 1 + Real.exp z ≠ 0 := by positivity
  field_simp [hpos]; ring

private lemma sigmoidDeriv_le_quarter (z : ℝ) : sigmoidDeriv z ≤ 1 / 4 := by
  dsimp [sigmoidDeriv]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - Real.exp z)]

private lemma abs_sigmoidDeriv_sub_le (z₁ z₂ : ℝ) :
    |sigmoidDeriv z₁ - sigmoidDeriv z₂| ≤ (1 / 4) * |z₁ - z₂| := by
  have hbound : ∀ z : ℝ, |Real.exp z * (1 - Real.exp z) / (1 + Real.exp z) ^ 3| ≤ 1 / 4 :=
      fun z ↦ by
    have hpos : 0 < 1 + Real.exp z := by positivity
    have h1 : |1 - Real.exp z| ≤ 1 + Real.exp z :=
      abs_le.mpr ⟨by linarith [Real.exp_pos z], by linarith [Real.exp_pos z]⟩
    have h2 : |Real.exp z * (1 - Real.exp z) / (1 + Real.exp z) ^ 3| =
        (Real.exp z / (1 + Real.exp z) ^ 2) * (|1 - Real.exp z| / (1 + Real.exp z)) := by
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos z), abs_pow, abs_of_pos hpos]
      field_simp [hpos.ne']
    rw [h2]
    exact (mul_le_mul (sigmoidDeriv_le_quarter z) ((div_le_one hpos).mpr h1) (by positivity)
      (by norm_num)).trans_eq (mul_one _)
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope sigmoidDeriv _ hlt
      (fun t _ ↦ (hasDerivAt_sigmoidDeriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_sigmoidDeriv t)
    have hsub : sigmoidDeriv z₂ - sigmoidDeriv z₁ =
        (Real.exp ξ * (1 - Real.exp ξ) / (1 + Real.exp ξ) ^ 3) * (z₂ - z₁) :=
      (eq_div_iff (sub_pos.mpr hlt).ne').mp hξ |>.symm
    rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm z₂ z₁]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (abs_nonneg _)
  · simp
  · obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope sigmoidDeriv _ hgt
      (fun t _ ↦ (hasDerivAt_sigmoidDeriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_sigmoidDeriv t)
    have hsub : sigmoidDeriv z₁ - sigmoidDeriv z₂ =
        (Real.exp ξ * (1 - Real.exp ξ) / (1 + Real.exp ξ) ^ 3) * (z₁ - z₂) :=
      (eq_div_iff (sub_pos.mpr hgt).ne').mp hξ |>.symm
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (abs_nonneg _)

private lemma hasGradientAt_logistic_term {n : ℕ} (x θ : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    HasGradientAt (fun w ↦ logisticLoss ⟪x, w⟫_ℝ y) ((sigmoid (-y * ⟪x, θ⟫_ℝ) * (-y)) • x) θ := by
  have hlin : HasGradientAt (fun w ↦ -y * ⟪x, w⟫_ℝ) ((-y) • x) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((-y) • innerSL ℝ x).hasFDerivAt (x := θ)).congr_fderiv ?_
    ext v; simp [toDual_apply_apply]
  simpa only [Function.comp_def, logOnePlusExp, logisticLoss_def, smul_smul] using
    HasDerivAt.comp_hasGradientAt (x := θ) (hasDerivAt_logOnePlusExp (-y * ⟪x, θ⟫_ℝ)) hlin

/-- Exact gradient of the regularized empirical logistic regression objective
`logisticAgentCost`. -/
theorem gradient_logisticAgentCost {n N_i : ℕ}
    (X : Fin N_i → EuclideanSpace ℝ (Fin n)) (y : Fin N_i → ℝ) (μ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (logisticAgentCost X y μ) θ =
      (N_i : ℝ)⁻¹ •
          ∑ j : Fin N_i, (Real.exp (-y j * ⟪X j, θ⟫_ℝ) /
            (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) * (-y j)) • X j +
        μ • θ := by
  have hsum : HasGradientAt (fun w ↦ ∑ j : Fin N_i, logisticLoss ⟪X j, w⟫_ℝ (y j))
      (∑ j : Fin N_i, (sigmoid (-y j * ⟪X j, θ⟫_ℝ) * (-y j)) • X j) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [map_sum] using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasGradientAt_logistic_term (X j) θ (y j)).hasFDerivAt
  have hdata :
      HasGradientAt (fun w ↦ (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, logisticLoss ⟪X j, w⟫_ℝ (y j))
        ((N_i : ℝ)⁻¹ • ∑ j : Fin N_i, (sigmoid (-y j * ⟪X j, θ⟫_ℝ) * (-y j)) • X j) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [map_smul] using hsum.hasFDerivAt.const_mul (N_i : ℝ)⁻¹
  have hreg : HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (μ / 2) * ‖w‖ ^ 2)
      (μ • θ) θ := by
    simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add μ 0 θ
  have hall : HasGradientAt (logisticAgentCost X y μ)
      ((N_i : ℝ)⁻¹ • ∑ j : Fin N_i, (sigmoid (-y j * ⟪X j, θ⟫_ℝ) * (-y j)) • X j + μ • θ)
      θ := by
    have hfun : logisticAgentCost X y μ = fun w ↦
        (N_i : ℝ)⁻¹ * (∑ j : Fin N_i, logisticLoss ⟪X j, w⟫_ℝ (y j)) + (μ / 2) * ‖w‖ ^ 2 := rfl
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    simpa only [map_add] using hdata.hasFDerivAt.fun_add hreg.hasFDerivAt
  exact hall.gradient

/-- Exact Hessian quadratic form of `logisticAgentCost X y μ`. -/
theorem dotProduct_hessianMat_logisticAgentCost_mulVec {n N_i : ℕ}
    (X : Fin N_i → EuclideanSpace ℝ (Fin n)) (y : Fin N_i → ℝ) (μ : ℝ)
    (θ v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (hessianMat (logisticAgentCost X y μ) θ *ᵥ v.ofLp) =
      (N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
        (Real.exp (-y j * ⟪X j, θ⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) ^ 2) *
          (y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2 +
        μ * ‖v‖ ^ 2 := by
  have hgrad_eq : gradient (logisticAgentCost X y μ) = fun w ↦
      (N_i : ℝ)⁻¹ • ∑ j : Fin N_i, (sigmoid (-y j * ⟪X j, w⟫_ℝ) * (-y j)) • X j + μ • w :=
    funext fun w ↦ gradient_logisticAgentCost X y μ w
  have hterm : ∀ j : Fin N_i,
      HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) ↦ (sigmoid (-y j * ⟪X j, w⟫_ℝ) * (-y j)) • X j)
        (((sigmoidDeriv (-y j * ⟪X j, θ⟫_ℝ) * (y j) ^ 2) • innerSL ℝ (X j)).smulRight (X j))
        θ := fun j ↦ by
    have hcomp := (hasDerivAt_sigmoid (-y j * ⟪X j, θ⟫_ℝ)).comp_hasFDerivAt θ
      (((-y j) • innerSL ℝ (X j)).hasFDerivAt)
    refine ((hcomp.mul_const (-y j)).smul_const (X j)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply]
    refine congr_arg (· • X j) ?_
    simp [smul_eq_mul]
    ring
  have hsum :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_smul (N_i : ℝ)⁻¹).add
      ((hasFDerivAt_id θ).const_smul μ)
  have hop : TauCeti.hessianOperator (logisticAgentCost X y μ) θ =
      (N_i : ℝ)⁻¹ • (∑ j : Fin N_i,
        (((sigmoidDeriv (-y j * ⟪X j, θ⟫_ℝ) * (y j) ^ 2) • innerSL ℝ (X j)).smulRight (X j))) +
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← TauCeti.fderiv_gradient, hgrad_eq]; exact hsum.fderiv
  rw [dotProduct_hessianMat_mulVec_eq_inner_hessianOperator, hop]
  simp only [add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, sum_inner, real_inner_self_eq_norm_sq, smul_eq_mul,
    sigmoidDeriv]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every regularized empirical logistic regression objective `logisticAgentCost X y μ` with
`0 < μ` satisfies `IsLocalSmoothStronglyConvex` with explicit constants `κ = μ`,
`K = μ + (N_i : ℝ)⁻¹ * ∑ j, (y j) ^ 2 * ‖X j‖ ^ 2 / 4`, and
`L = (N_i : ℝ)⁻¹ * ∑ j, |y j| ^ 3 * ‖X j‖ ^ 3 / 4`. -/
theorem isLocalSmoothStronglyConvex_logisticAgentCost {n N_i : ℕ}
    (X : Fin N_i → EuclideanSpace ℝ (Fin n)) (y : Fin N_i → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsLocalSmoothStronglyConvex (logisticAgentCost X y μ) μ
      (μ + (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, (y j) ^ 2 * ‖X j‖ ^ 2 / 4)
      ((N_i : ℝ)⁻¹ * ∑ j : Fin N_i, |y j| ^ 3 * ‖X j‖ ^ 3 / 4) := by
  have hc2 : ContDiff ℝ 2 (logisticAgentCost X y μ) := by
    have hterm : ∀ j : Fin N_i, ContDiff ℝ 2 (fun θ ↦ logisticLoss ⟪X j, θ⟫_ℝ (y j)) := fun j ↦ by
      have hmap : (fun θ : EuclideanSpace ℝ (Fin n) ↦ logisticLoss ⟪X j, θ⟫_ℝ (y j)) =
          logOnePlusExp ∘ ⇑((-y j) • innerSL ℝ (X j)) := by
        ext θ; simp [logOnePlusExp, logisticLoss_def]
      rw [hmap]
      exact contDiff_logOnePlusExp.comp ((-y j) • innerSL ℝ (X j)).contDiff
    have hsum :
        ContDiff ℝ 2 fun θ ↦ (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, logisticLoss ⟪X j, θ⟫_ℝ (y j) :=
      contDiff_const.mul (ContDiff.sum fun j _ ↦ hterm j)
    have hreg : ContDiff ℝ 2 fun θ : EuclideanSpace ℝ (Fin n) ↦ (μ / 2) * ‖θ‖ ^ 2 :=
      contDiff_const.mul (contDiff_norm_sq ℝ)
    exact hsum.add hreg
  refine ⟨hc2, hμ, by positivity, ?_, ?_, ?_⟩
  · intro θ
    rw [(Matrix.isSymm_one.smul μ).le_iff_dotProduct_mulVec (isSymm_hessianMat hc2.contDiffAt)]
    intro v
    let vv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hq := dotProduct_hessianMat_logisticAgentCost_mulVec X y μ θ vv
    have hsum_nonneg : 0 ≤ (N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
        (Real.exp (-y j * ⟪X j, θ⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) ^ 2) *
          (y j) ^ 2 * ⟪X j, vv⟫_ℝ ^ 2 := by positivity
    have hv_norm : v ⬝ᵥ ((μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) = μ * ‖vv‖ ^ 2 :=
      dotProduct_smul_one_mulVec μ vv
    change v ⬝ᵥ ((μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) ≤
      vv.ofLp ⬝ᵥ (hessianMat (logisticAgentCost X y μ) θ *ᵥ vv.ofLp)
    linarith
  · intro θ
    let Kval := μ + (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, (y j) ^ 2 * ‖X j‖ ^ 2 / 4
    rw [(isSymm_hessianMat hc2.contDiffAt).le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul Kval)]
    intro v
    let vv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hq := dotProduct_hessianMat_logisticAgentCost_mulVec X y μ θ vv
    have hterm_le : ∀ j : Fin N_i,
        (Real.exp (-y j * ⟪X j, θ⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) ^ 2) *
          (y j) ^ 2 * ⟪X j, vv⟫_ℝ ^ 2 ≤ ((y j) ^ 2 * ‖X j‖ ^ 2 / 4) * ‖vv‖ ^ 2 := fun j ↦ by
      have hcs : ⟪X j, vv⟫_ℝ ^ 2 ≤ (‖X j‖ * ‖vv‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (X j) vv) 2
      have h1 : (Real.exp (-y j * ⟪X j, θ⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) ^ 2) *
          (y j) ^ 2 * ⟪X j, vv⟫_ℝ ^ 2 ≤
          (1 / 4) * (y j) ^ 2 * (‖X j‖ * ‖vv‖) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (sigmoidDeriv_le_quarter _) (sq_nonneg _)) hcs
          (sq_nonneg _) (by positivity)
      exact h1.trans_eq (by ring)
    have hsum_le : (N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
        (Real.exp (-y j * ⟪X j, θ⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) ^ 2) *
          (y j) ^ 2 * ⟪X j, vv⟫_ℝ ^ 2 ≤
        ((N_i : ℝ)⁻¹ * ∑ j : Fin N_i, (y j) ^ 2 * ‖X j‖ ^ 2 / 4) * ‖vv‖ ^ 2 := by
      have h1 : (N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
          (Real.exp (-y j * ⟪X j, θ⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) ^ 2) *
            (y j) ^ 2 * ⟪X j, vv⟫_ℝ ^ 2 ≤
          (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, ((y j) ^ 2 * ‖X j‖ ^ 2 / 4) * ‖vv‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_le j) (by positivity)
      exact h1.trans_eq (by rw [← Finset.sum_mul]; ring)
    have hv_norm : v ⬝ᵥ ((Kval • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) = Kval * ‖vv‖ ^ 2 :=
      dotProduct_smul_one_mulVec Kval vv
    change vv.ofLp ⬝ᵥ (hessianMat (logisticAgentCost X y μ) θ *ᵥ vv.ofLp) ≤
      v ⬝ᵥ ((Kval • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v)
    rw [hq, hv_norm]
    have hK_exp : Kval * ‖vv‖ ^ 2 =
        ((N_i : ℝ)⁻¹ * ∑ j : Fin N_i, (y j) ^ 2 * ‖X j‖ ^ 2 / 4) * ‖vv‖ ^ 2 + μ * ‖vv‖ ^ 2 := by
      dsimp [Kval]; ring
    linarith
  · intro θ θ'
    let Lval := (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, |y j| ^ 3 * ‖X j‖ ^ 3 / 4
    have hsymm : (hessianMat (logisticAgentCost X y μ) θ -
        hessianMat (logisticAgentCost X y μ) θ').IsSymm :=
      (isSymm_hessianMat hc2.contDiffAt).sub (isSymm_hessianMat hc2.contDiffAt)
    refine l2_opNorm_le_of_isSymm_abs_quad hsymm (by positivity) fun v ↦ ?_
    rw [Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_hessianMat_logisticAgentCost_mulVec,
      dotProduct_hessianMat_logisticAgentCost_mulVec]
    have hdiff_eq :
        ((N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
            (Real.exp (-y j * ⟪X j, θ⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ⟫_ℝ)) ^ 2) *
              (y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2 + μ * ‖v‖ ^ 2) -
          ((N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
            (Real.exp (-y j * ⟪X j, θ'⟫_ℝ) / (1 + Real.exp (-y j * ⟪X j, θ'⟫_ℝ)) ^ 2) *
              (y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2 + μ * ‖v‖ ^ 2) =
        (N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
          (sigmoidDeriv (-y j * ⟪X j, θ⟫_ℝ) - sigmoidDeriv (-y j * ⟪X j, θ'⟫_ℝ)) *
            ((y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2) := by
      rw [add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [sigmoidDeriv]
      ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_i))]
    have hstep1 : (N_i : ℝ)⁻¹ *
        |∑ j : Fin N_i,
          (sigmoidDeriv (-y j * ⟪X j, θ⟫_ℝ) - sigmoidDeriv (-y j * ⟪X j, θ'⟫_ℝ)) *
            ((y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2)| ≤
        (N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
          |(sigmoidDeriv (-y j * ⟪X j, θ⟫_ℝ) - sigmoidDeriv (-y j * ⟪X j, θ'⟫_ℝ)) *
            ((y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hstep2 : (N_i : ℝ)⁻¹ * ∑ j : Fin N_i,
        |(sigmoidDeriv (-y j * ⟪X j, θ⟫_ℝ) - sigmoidDeriv (-y j * ⟪X j, θ'⟫_ℝ)) *
          ((y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2)| ≤
        (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, ((|y j| ^ 3 * ‖X j‖ ^ 3 / 4) * ‖θ - θ'‖ * ‖v‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2)]
      have harg : |(-y j * ⟪X j, θ⟫_ℝ) - (-y j * ⟪X j, θ'⟫_ℝ)| ≤
          |y j| * ‖X j‖ * ‖θ - θ'‖ := by
        have hlin : (-y j * ⟪X j, θ⟫_ℝ) - (-y j * ⟪X j, θ'⟫_ℝ) = -y j * ⟪X j, θ - θ'⟫_ℝ := by
          rw [inner_sub_right]; ring
        rw [hlin, abs_mul, abs_neg, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (X j) (θ - θ')) (abs_nonneg _)
      have hsig' := (abs_sigmoidDeriv_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left harg (by norm_num))
      have hcs : ⟪X j, v⟫_ℝ ^ 2 ≤ ‖X j‖ ^ 2 * ‖v‖ ^ 2 := by
        have h1 : ⟪X j, v⟫_ℝ ^ 2 ≤ (‖X j‖ * ‖v‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (X j) v) 2
        exact h1.trans_eq (by ring)
      have hycs : (y j) ^ 2 * ⟪X j, v⟫_ℝ ^ 2 ≤ |y j| ^ 2 * (‖X j‖ ^ 2 * ‖v‖ ^ 2) := by
        rw [sq_abs]
        exact mul_le_mul_of_nonneg_left hcs (sq_nonneg (y j))
      have hprod := mul_le_mul hsig' hycs (by positivity) (by positivity)
      exact hprod.trans_eq (by ring)
    have hstep3 :
        (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, ((|y j| ^ 3 * ‖X j‖ ^ 3 / 4) * ‖θ - θ'‖ * ‖v‖ ^ 2) =
          Lval * ‖θ - θ'‖ * ‖v‖ ^ 2 := by
      dsimp [Lval]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    exact (hstep1.trans hstep2).trans_eq hstep3

/-- Any multi-agent family of regularized logistic regression losses satisfies
`IsFedSmoothStronglyConvex`. -/
theorem isFedSmoothStronglyConvex_logisticAgentCost {M n : ℕ} (N : Fin M → ℕ)
    (X : ∀ i : Fin M, Fin (N i) → EuclideanSpace ℝ (Fin n))
    (y : ∀ i : Fin M, Fin (N i) → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsFedSmoothStronglyConvex (fun i ↦ logisticAgentCost (X i) (y i) μ)
      (fun _ ↦ μ)
      (fun i ↦ μ + (N i : ℝ)⁻¹ * ∑ j : Fin (N i), (y i j) ^ 2 * ‖X i j‖ ^ 2 / 4)
      (fun i ↦ (N i : ℝ)⁻¹ * ∑ j : Fin (N i), |y i j| ^ 3 * ‖X i j‖ ^ 3 / 4) :=
  fun i ↦ isLocalSmoothStronglyConvex_logisticAgentCost (X i) (y i) hμ

end LogisticRegression

end Papers.arxiv_2202_05800
