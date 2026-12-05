module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, "Augmented Newton
   Method for Optimization: Global Linear Rate and Momentum Interpretation", arXiv:2205.11033
   (v1), https://arxiv.org/abs/2205.11033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_11033.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Penalty and Augmented Newton Methods

This module formalizes under standard Lean axioms the projected Newton system, the Penalty
Newton Method (PNM), the Augmented Newton Method (ANM), their first-order optimality and primal-dual
equivalence lemmas, and their constant- and adaptive-penalty iterate sequences from Sections 3.1–3.2
of Md Sarowar Morshed, *Augmented Newton Method for Optimization: Global Linear Rate and Momentum
Interpretation* (`arXiv:2205.11033v1`).

## Main declarations

- `Papers.arxiv_2205_11033.IsProjectedNewtonSol`,
  `Papers.arxiv_2205_11033.dampedNewtonStep_isProjectedNewtonSol`: constrained quadratic
  formulation of the projected Newton system and optimality of `dampedNewtonStep`.
- `Papers.arxiv_2205_11033.pnmPenaltyObj`, `Papers.arxiv_2205_11033.pnmStep`,
  `Papers.arxiv_2205_11033.isMinOn_pnmPenaltyObj_pnmStep`,
  `Papers.arxiv_2205_11033.pnmIter`, `Papers.arxiv_2205_11033.pnmAdaptiveRho`,
  `Papers.arxiv_2205_11033.pnmAdaptiveIter`: Penalty Newton objective, closed-form step,
  first-order stationarity, global minimization, and constant/adaptive iterate sequences.
- `Papers.arxiv_2205_11033.anmLagrangian`, `Papers.arxiv_2205_11033.anmAuxVec`,
  `Papers.arxiv_2205_11033.anmDualStep`, `Papers.arxiv_2205_11033.anmPrimalStep`,
  `Papers.arxiv_2205_11033.anmStep`,
  `Papers.arxiv_2205_11033.isMinOn_anmLagrangian_anmPrimalStep`,
  `Papers.arxiv_2205_11033.anmDualStep_eq_lagrangian_multiplier_update`,
  `Papers.arxiv_2205_11033.anmPrimalStep_sub_eq_anmStep`,
  `Papers.arxiv_2205_11033.anmIter`, `Papers.arxiv_2205_11033.anmAdaptiveIter`: Augmented
  Newton Lagrangian, primal-dual saddle update, multiplier elimination to the two-step primal
  update, and constant/adaptive iterate sequences.

## Source correspondence

- Section 3, Equation (17):
  `IsProjectedNewtonSol`, `dampedNewtonStep_isProjectedNewtonSol`.
- Section 3.1, Equations (18)–(21) (`\label{als:an:18}`–`\label{als:an:21}`), Lemma 3.1,
  Algorithm 1, Remark 1: `pnmPenaltyObj`, `pnmStep`, `pnmStep_eq_sub_inv_toEuclideanLin`,
  `gradient_pnmPenaltyObj`, `pnmStep_first_order_stationarity`,
  `isMinOn_pnmPenaltyObj_pnmStep`, `pnmIter`, `pnmAdaptiveRho`, `pnmAdaptiveIter`,
  `pnmAdaptiveIter_one`.
- Section 3.2, Equations (22)–(29)
  (`\label{als:an:22}`–`\label{als:an:29}`), Lemma 3.2, Algorithm 2, Remark 1: `anmLagrangian`,
  `anmAuxVec`,
  `anmDualStep`, `anmPrimalStep`, `anmStep`, `gradient_anmLagrangian`,
  `anmPrimalStep_first_order_stationarity`, `isMinOn_anmLagrangian_anmPrimalStep`,
  `anmDualStep_eq_lagrangian_multiplier_update`, `anmPrimalStep_sub_eq_anmStep`, `anmIter`,
  `anmAdaptiveIter`, `anmAdaptiveIter_one`.
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Projected Newton system -/

/-- Solution predicate for the projected Newton optimization problem at iterate `x_k` with step
parameter `L`: `x` satisfies `(hessianMatrix f x_k).toEuclideanLin (x - x_k) = -(L⁻¹ • gradient f
x_k)` and minimizes `y ↦ (1 / 2) * quadNormSq (hessianMatrix f x_k) (y - x_k)` over that affine
constraint set. -/
def IsProjectedNewtonSol {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x_k x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (hessianMatrix f x_k).toEuclideanLin (x - x_k) = -(L⁻¹ • gradient f x_k) ∧
    IsMinOn (fun y ↦ (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (y - x_k))
      {y | (hessianMatrix f x_k).toEuclideanLin (y - x_k) = -(L⁻¹ • gradient f x_k)} x

/-- Definitional unfolding of `IsProjectedNewtonSol`. -/
theorem isProjectedNewtonSol_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x_k x : EuclideanSpace ℝ (Fin n)) :
    IsProjectedNewtonSol f L x_k x ↔
      (hessianMatrix f x_k).toEuclideanLin (x - x_k) = -(L⁻¹ • gradient f x_k) ∧
        IsMinOn (fun y ↦ (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (y - x_k))
          {y | (hessianMatrix f x_k).toEuclideanLin (y - x_k) = -(L⁻¹ • gradient f x_k)} x :=
  Iff.rfl

/-- Logical characterization of `IsProjectedNewtonSol`. -/
@[simp, grind =]
theorem isProjectedNewtonSol_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x_k x : EuclideanSpace ℝ (Fin n)} :
    IsProjectedNewtonSol f L x_k x ↔
      (hessianMatrix f x_k).toEuclideanLin (x - x_k) = -(L⁻¹ • gradient f x_k) ∧
        IsMinOn (fun y ↦ (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (y - x_k))
          {y | (hessianMatrix f x_k).toEuclideanLin (y - x_k) = -(L⁻¹ • gradient f x_k)} x :=
  Iff.rfl

/-- For positive-semidefinite `H`, if `H.toEuclideanLin v = w`, then `quadNormSq H v =
quadNormSq H.pinv w`. -/
theorem quadNormSq_eq_quadNormSq_pinv_of_toEuclideanLin_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {v w : EuclideanSpace ℝ (Fin n)} (hH : H.PosSemidef) (hvw : H.toEuclideanLin v = w) :
    quadNormSq H v = quadNormSq H.pinv w := by
  calc quadNormSq H v = ⟪v, (H * H.pinv * H).toEuclideanLin v⟫_ℝ := by
          rw [Matrix.mul_pinv_mul_self]; rfl
    _ = ⟪v, H.toEuclideanLin (H.pinv.toEuclideanLin (H.toEuclideanLin v))⟫_ℝ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = quadNormSq H.pinv w := by
          rw [inner_toEuclideanLin_comm_of_isHermitian hH.isHermitian, real_inner_comm, hvw]; rfl

/-- When `hessianMatrix f x_k` is positive semidefinite, every feasible vector `y` of the projected
Newton constraint attains objective value
`(1 / (2 * L ^ 2)) * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k)`. -/
theorem half_quadNormSq_eq_on_projectedNewton_constraint {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} {x_k y : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef)
    (hy : (hessianMatrix f x_k).toEuclideanLin (y - x_k) = -(L⁻¹ • gradient f x_k)) :
    (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (y - x_k) =
      (1 / (2 * L ^ 2)) * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) := by
  rw [quadNormSq_eq_quadNormSq_pinv_of_toEuclideanLin_eq hH hy, quadNormSq_neg,
    quadNormSq_smul_right]; ring

/-- For positive-semidefinite `hessianMatrix f x_k`, `IsProjectedNewtonSol f L x_k x` is equivalent
to `(hessianMatrix f x_k).toEuclideanLin (x - x_k) = -(L⁻¹ • gradient f x_k)`. -/
theorem isProjectedNewtonSol_iff_toEuclideanLin_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} {x_k x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) :
    IsProjectedNewtonSol f L x_k x ↔
      (hessianMatrix f x_k).toEuclideanLin (x - x_k) = -(L⁻¹ • gradient f x_k) := by
  refine ⟨And.left, fun hx ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  change (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (x - x_k) ≤
    (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (y - x_k)
  rw [half_quadNormSq_eq_on_projectedNewton_constraint hH hx,
    half_quadNormSq_eq_on_projectedNewton_constraint hH hy]

/-- When `hessianMatrix f x_k` is positive semidefinite and `IsGradInHessianRange f` holds,
`dampedNewtonStep f L⁻¹ x_k` solves `IsProjectedNewtonSol f L x_k`. -/
theorem dampedNewtonStep_isProjectedNewtonSol {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} {x_k : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x_k).PosSemidef)
    (hrange : IsGradInHessianRange f) :
    IsProjectedNewtonSol f L x_k (dampedNewtonStep f L⁻¹ x_k) := by
  rw [isProjectedNewtonSol_iff_toEuclideanLin_eq hH, dampedNewtonStep_def, sub_sub_cancel_left,
    map_neg, map_smul, toEuclideanLin_apply_pinv_of_mem_range hH (hrange x_k)]

/-! ### 2. Penalty Newton Method (PNM) -/

/-- Quadratic penalty objective
$\mathcal{L}(x, \rho) = \frac{1}{2}\|x - x_k\|_{\mathbf{H}(x_k)}^2 +
\frac{\rho}{2}\|\mathbf{H}(x_k)(x - x_k) + \frac{1}{L}\nabla f(x_k)\|_{G^{-1}}^2$
of the Penalty Newton Method at `x_k`. -/
noncomputable def pnmPenaltyObj {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (x - x_k) +
    (ρ / 2) * quadNormSq G⁻¹ ((hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k)

/-- Definitional unfolding of `pnmPenaltyObj`. -/
theorem pnmPenaltyObj_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) :
    pnmPenaltyObj f G L ρ x_k x = (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (x - x_k) +
      (ρ / 2) *
        quadNormSq G⁻¹ ((hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k) :=
  rfl

/-- Single-step update $x_k - \frac{1}{L}\mathbf{K}(x_k)\nabla f(x_k)$ of the Penalty Newton
Method. -/
noncomputable def pnmStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x_k - L⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k)

/-- Definitional unfolding of `pnmStep`. -/
theorem pnmStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    pnmStep f G L ρ x_k =
      x_k - L⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k) := rfl

/-- Explicit inverse-matrix form
$x_k - \frac{1}{L}\bigl(\frac{1}{\rho}G + \mathbf{H}(x_k)\bigr)^{-1}\nabla f(x_k)$ of `pnmStep`. -/
theorem pnmStep_eq_sub_inv_toEuclideanLin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    pnmStep f G L ρ x_k =
      x_k - L⁻¹ • ((ρ⁻¹ • G + hessianMatrix f x_k)⁻¹).toEuclideanLin (gradient f x_k) := rfl

/-- Step displacement `pnmStep f G L ρ x_k - x_k`. -/
@[simp, grind =]
theorem pnmStep_sub_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    pnmStep f G L ρ x_k - x_k =
      -(L⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k)) := by simp [pnmStep]

private lemma gradient_quad_sub_add_inner_add_const {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x_k b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ (1 / 2 : ℝ) * quadNormSq M (y - x_k) + ⟪b, y - x_k⟫_ℝ + c) x =
      M.toEuclideanLin (x - x_k) + b := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x_k)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const x_k
  have hMsub : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (y - x_k))
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) x :=
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).hasFDerivAt.comp x hsub).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ quadNormSq M (y - x_k))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((2 : ℝ) • M.toEuclideanLin (x - x_k))) x := by
    refine ((hsub.inner ℝ hMsub).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [quadNormSq_def])).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      inner_toEuclideanLin_comm_of_isHermitian hM, real_inner_comm (M.toEuclideanLin (x - x_k))]
    ring
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪b, y - x_k⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) b) x :=
    ((innerSL ℝ b).hasFDerivAt.comp x hsub).congr_fderiv (by ext v; simp)
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine (((hquad.const_mul (1 / 2 : ℝ)).add hlin).add_const c).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    real_inner_smul_left, inner_add_left]; ring

private lemma isMinOn_univ_of_posSemidef_quad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x_k b x_star : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hM : M.PosSemidef)
    (hφ : ∀ x, φ x = (1 / 2 : ℝ) * quadNormSq M (x - x_k) + ⟪b, x - x_k⟫_ℝ + c)
    (hstat : M.toEuclideanLin (x_star - x_k) + b = 0) :
    IsMinOn φ Set.univ x_star := by
  intro x _; change φ x_star ≤ φ x; rw [hφ x, hφ x_star]
  have hb : b = -M.toEuclideanLin (x_star - x_k) := eq_neg_of_add_eq_zero_right hstat
  have hlin : ⟪b, (x_star - x_k) + (x - x_star)⟫_ℝ =
      ⟪b, x_star - x_k⟫_ℝ - ⟪x_star - x_k, M.toEuclideanLin (x - x_star)⟫_ℝ := by
    rw [inner_add_right, hb, inner_neg_left, inner_neg_left,
      inner_toEuclideanLin_comm_of_isHermitian hM.isHermitian (x_star - x_k) (x - x_star),
      real_inner_comm (x - x_star)]
    ring
  rw [show x - x_k = (x_star - x_k) + (x - x_star) by abel,
    quadNormSq_add_of_isHermitian hM.isHermitian, hlin]
  linarith [quadNormSq_nonneg_of_posSemidef hM (x - x_star)]

/-- Normal-matrix resolvent identity
`(H + ρ • (H * G⁻¹ * H)) * regInvMatrix f G ρ x_k = ρ • (H * G⁻¹)`. -/
theorem hessian_add_smul_mul_inv_mul_regInvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    (hessianMatrix f x_k + ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)) *
        regInvMatrix f G ρ x_k = ρ • (hessianMatrix f x_k * G⁻¹) := by
  let H := hessianMatrix f x_k
  let K := regInvMatrix f G ρ x_k
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  calc (H + ρ • (H * G⁻¹ * H)) * K
      = H * K + ρ • (H * G⁻¹ * (1 - ρ⁻¹ • (G * K))) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
            hessianMatrix_mul_regInvMatrix hH hG hρ]
    _ = H * K + ρ • (H * G⁻¹ - ρ⁻¹ • (H * (G⁻¹ * G) * K)) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    _ = ρ • (H * G⁻¹) := by
          rw [G.nonsing_inv_mul hGdet, Matrix.mul_one, smul_sub, smul_smul,
            mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

private lemma pnmPenaltyObj_eq_quad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).IsHermitian) (hG : G.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    pnmPenaltyObj f G L ρ x_k x =
      (1 / 2 : ℝ) * quadNormSq
          (hessianMatrix f x_k + ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)) (x - x_k) +
        ⟪(ρ / L) • (hessianMatrix f x_k * G⁻¹).toEuclideanLin (gradient f x_k), x - x_k⟫_ℝ +
        (ρ / 2) * quadNormSq G⁻¹ (L⁻¹ • gradient f x_k) := by
  have hHt : (hessianMatrix f x_k)ᵀ = hessianMatrix f x_k := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
  have hpull : quadNormSq G⁻¹ ((hessianMatrix f x_k).toEuclideanLin (x - x_k)) =
      quadNormSq (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k) (x - x_k) := by
    rw [quadNormSq_toEuclideanLin, hHt]
  have hcross : ⟪(hessianMatrix f x_k).toEuclideanLin (x - x_k),
        G⁻¹.toEuclideanLin (L⁻¹ • gradient f x_k)⟫_ℝ =
      L⁻¹ * ⟪(hessianMatrix f x_k * G⁻¹).toEuclideanLin (gradient f x_k), x - x_k⟫_ℝ := by
    rw [map_smul, real_inner_smul_right, (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (x - x_k),
      real_inner_comm]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [pnmPenaltyObj, quadNormSq_add_of_isHermitian hG.inv, hpull, hcross, quadNormSq_add_left,
    quadNormSq_smul_left, real_inner_smul_left, div_eq_mul_inv]; ring

/-- Exact gradient of `pnmPenaltyObj f G L ρ x_k` when `hessianMatrix f x_k` and `G` are symmetric
(`IsHermitian`). -/
theorem gradient_pnmPenaltyObj {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).IsHermitian) (hG : G.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (pnmPenaltyObj f G L ρ x_k) x =
      (hessianMatrix f x_k + ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)).toEuclideanLin
          (x - x_k) +
        (ρ / L) • (hessianMatrix f x_k * G⁻¹).toEuclideanLin (gradient f x_k) := by
  have hHG : (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k).IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose (hessianMatrix f x_k) hG.inv
    rwa [hH.eq] at h
  rw [funext (pnmPenaltyObj_eq_quad (L := L) (ρ := ρ) hH hG)]
  exact gradient_quad_sub_add_inner_add_const (hH.add (hHG.smul (IsSelfAdjoint.all ρ))) x_k _ _ x

/-- First-order stationarity identity for `pnmStep` when `(hessianMatrix f x_k).PosSemidef`,
`G.PosDef`, and `0 < ρ`. -/
theorem pnmStep_first_order_stationarity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    (hessianMatrix f x_k + ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)).toEuclideanLin
        (pnmStep f G L ρ x_k - x_k) +
      (ρ / L) • (hessianMatrix f x_k * G⁻¹).toEuclideanLin (gradient f x_k) = 0 := by
  have happ : (hessianMatrix f x_k +
        ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)).toEuclideanLin
          ((regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k)) =
      ρ • (hessianMatrix f x_k * G⁻¹).toEuclideanLin (gradient f x_k) := by
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin (gradient f x_k))
      (hessian_add_smul_mul_inv_mul_regInvMatrix hH hG hρ)
    simpa only [Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h0
  rw [pnmStep_sub_self, map_neg, map_smul, happ, smul_smul, div_eq_inv_mul, neg_add_cancel]

/-- The gradient of `pnmPenaltyObj f G L ρ x_k` vanishes at `pnmStep f G L ρ x_k`. -/
theorem gradient_pnmPenaltyObj_pnmStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    gradient (pnmPenaltyObj f G L ρ x_k) (pnmStep f G L ρ x_k) = 0 := by
  rw [gradient_pnmPenaltyObj hH.isHermitian hG.isHermitian]
  exact pnmStep_first_order_stationarity hH hG hρ

/-- Global optimality of the Penalty Newton update: when `(hessianMatrix f x_k).PosSemidef`,
`G.PosDef`, and `0 < ρ`, `pnmStep f G L ρ x_k` minimizes `pnmPenaltyObj f G L ρ x_k`. -/
theorem isMinOn_pnmPenaltyObj_pnmStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    IsMinOn (pnmPenaltyObj f G L ρ x_k) Set.univ (pnmStep f G L ρ x_k) := by
  have hHG : (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k).PosSemidef := by
    have h := hG.inv.posSemidef.mul_mul_conjTranspose_same (hessianMatrix f x_k)
    rwa [hH.isHermitian.eq] at h
  exact isMinOn_univ_of_posSemidef_quad (hH.add (hHG.smul hρ.le))
    (pnmPenaltyObj_eq_quad hH.isHermitian hG.isHermitian)
    (pnmStep_first_order_stationarity hH hG hρ)

/-- Constant-penalty iterate sequence of the Penalty Newton Method starting at `x₀`. -/
noncomputable def pnmIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => pnmStep f G L ρ (pnmIter f G L ρ x₀ k)

/-- Definitional unfolding of `pnmIter`. -/
theorem pnmIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnmIter f G L ρ x₀ k = Nat.rec x₀ (fun _ x_k ↦ pnmStep f G L ρ x_k) k := by
  induction k <;> simp [pnmIter, *]

/-- Initial iterate of `pnmIter`. -/
@[simp, grind =]
theorem pnmIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnmIter f G L ρ x₀ 0 = x₀ := rfl

/-- Step recurrence of `pnmIter`. -/
@[simp, grind =]
theorem pnmIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnmIter f G L ρ x₀ (k + 1) = pnmStep f G L ρ (pnmIter f G L ρ x₀ k) := rfl

/-- Geometric adaptive penalty schedule $\rho_k = c^k \rho_0$ satisfying $\rho_{k+1} = c \rho_k$.
-/
def pnmAdaptiveRho (ρ₀ c : ℝ) (k : ℕ) : ℝ := c ^ k * ρ₀

/-- Definitional unfolding of `pnmAdaptiveRho`. -/
theorem pnmAdaptiveRho_def (ρ₀ c : ℝ) (k : ℕ) : pnmAdaptiveRho ρ₀ c k = c ^ k * ρ₀ := rfl

/-- Initial value `pnmAdaptiveRho ρ₀ c 0 = ρ₀`. -/
@[simp, grind =]
theorem pnmAdaptiveRho_zero (ρ₀ c : ℝ) : pnmAdaptiveRho ρ₀ c 0 = ρ₀ := by simp [pnmAdaptiveRho]

/-- Multiplicative recurrence `pnmAdaptiveRho ρ₀ c (k + 1) = c * pnmAdaptiveRho ρ₀ c k`. -/
@[simp, grind =]
theorem pnmAdaptiveRho_succ (ρ₀ c : ℝ) (k : ℕ) :
    pnmAdaptiveRho ρ₀ c (k + 1) = c * pnmAdaptiveRho ρ₀ c k := by
  simp [pnmAdaptiveRho, pow_succ', mul_assoc]

/-- At growth factor `c = 1`, `pnmAdaptiveRho ρ 1 k = ρ` is constant. -/
@[simp, grind =]
theorem pnmAdaptiveRho_one (ρ : ℝ) (k : ℕ) : pnmAdaptiveRho ρ 1 k = ρ := by simp [pnmAdaptiveRho]

/-- Adaptive-penalty iterate sequence of the Penalty Newton Method with schedule `pnmAdaptiveRho`.
-/
noncomputable def pnmAdaptiveIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => pnmStep f G L (pnmAdaptiveRho ρ₀ c k) (pnmAdaptiveIter f G L ρ₀ c x₀ k)

/-- Definitional unfolding of `pnmAdaptiveIter`. -/
theorem pnmAdaptiveIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnmAdaptiveIter f G L ρ₀ c x₀ k =
      Nat.rec x₀ (fun j x_j ↦ pnmStep f G L (pnmAdaptiveRho ρ₀ c j) x_j) k := by
  induction k <;> simp [pnmAdaptiveIter, *]

/-- Initial iterate of `pnmAdaptiveIter`. -/
@[simp, grind =]
theorem pnmAdaptiveIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnmAdaptiveIter f G L ρ₀ c x₀ 0 = x₀ := rfl

/-- Step recurrence of `pnmAdaptiveIter`. -/
@[simp, grind =]
theorem pnmAdaptiveIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnmAdaptiveIter f G L ρ₀ c x₀ (k + 1) =
      pnmStep f G L (pnmAdaptiveRho ρ₀ c k) (pnmAdaptiveIter f G L ρ₀ c x₀ k) := rfl

/-- At growth factor `c = 1`, `pnmAdaptiveIter` reduces to `pnmIter`. -/
@[simp, grind =]
theorem pnmAdaptiveIter_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnmAdaptiveIter f G L ρ 1 x₀ = pnmIter f G L ρ x₀ := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => rw [pnmAdaptiveIter_succ, pnmAdaptiveRho_one, ih, pnmIter_succ]

/-! ### 3. Augmented Newton Method (ANM) -/

/-- Augmented Lagrangian function
$\mathcal{L}(x, z, \rho) = \frac{1}{2}\|x - x_k\|_{\mathbf{H}(x_k)}^2 +
\langle z, \mathbf{H}(x_k)(x - x_k) + \frac{1}{L}\nabla f(x_k)\rangle +
\frac{\rho}{2}\|\mathbf{H}(x_k)(x - x_k) + \frac{1}{L}\nabla f(x_k)\|_{G^{-1}}^2$
of the Augmented Newton Method at `x_k`. -/
noncomputable def anmLagrangian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (x - x_k) +
    ⟪z, (hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k⟫_ℝ +
    (ρ / 2) * quadNormSq G⁻¹ ((hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k)

/-- Definitional unfolding of `anmLagrangian`. -/
theorem anmLagrangian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k x z : EuclideanSpace ℝ (Fin n)) :
    anmLagrangian f G L ρ x_k x z = (1 / 2 : ℝ) * quadNormSq (hessianMatrix f x_k) (x - x_k) +
      ⟪z, (hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k⟫_ℝ +
      (ρ / 2) *
        quadNormSq G⁻¹ ((hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k) :=
  rfl

/-- At zero dual multiplier `z = 0`, `anmLagrangian` reduces to `pnmPenaltyObj`. -/
@[simp, grind =]
theorem anmLagrangian_zero_dual {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) :
    anmLagrangian f G L ρ x_k x 0 = pnmPenaltyObj f G L ρ x_k x := by
  simp [anmLagrangian, pnmPenaltyObj]

/-- Auxiliary vector $u(x_k, z_k) = \frac{\rho}{L}\nabla f(x_k) + G z_k$ governing the primal-dual
Augmented Newton update. -/
noncomputable def anmAuxVec {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (ρ / L) • gradient f x_k + G.toEuclideanLin z_k

/-- Definitional unfolding of `anmAuxVec`. -/
theorem anmAuxVec_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    anmAuxVec f G L ρ x_k z_k = (ρ / L) • gradient f x_k + G.toEuclideanLin z_k := rfl

/-- Closed-form dual multiplier update $z_{k+1} = \frac{1}{\rho}\mathbf{K}(x_k) u(x_k, z_k)$ of the
Augmented Newton Method. -/
noncomputable def anmDualStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ρ⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (anmAuxVec f G L ρ x_k z_k)

/-- Definitional unfolding of `anmDualStep`. -/
theorem anmDualStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    anmDualStep f G L ρ x_k z_k =
      ρ⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (anmAuxVec f G L ρ x_k z_k) := rfl

/-- Closed-form primal update $x_{k+1} = x_k - z_{k+1}$ of the Augmented Newton Method. -/
noncomputable def anmPrimalStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x_k - anmDualStep f G L ρ x_k z_k

/-- Definitional unfolding of `anmPrimalStep`. -/
theorem anmPrimalStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    anmPrimalStep f G L ρ x_k z_k = x_k - anmDualStep f G L ρ x_k z_k := rfl

/-- Primal displacement `anmPrimalStep f G L ρ x_k z_k - x_k = -anmDualStep f G L ρ x_k z_k`. -/
@[simp, grind =]
theorem anmPrimalStep_sub_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    anmPrimalStep f G L ρ x_k z_k - x_k = -anmDualStep f G L ρ x_k z_k := by simp [anmPrimalStep]

/-- The dual update satisfies `x_k - anmPrimalStep f G L ρ x_k z_k = anmDualStep f G L ρ x_k z_k`.
-/
@[simp, grind =]
theorem sub_anmPrimalStep_eq_anmDualStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_k z_k : EuclideanSpace ℝ (Fin n)) :
    x_k - anmPrimalStep f G L ρ x_k z_k = anmDualStep f G L ρ x_k z_k := by simp [anmPrimalStep]

/-- Multiplier-free two-step primal update
$x_{k+1} = x_k - \mathbf{K}(x_k)\bigl[\frac{1}{L}\nabla f(x_k) - \frac{1}{\rho}G(x_k -
x_{k-1})\bigr]$ of the Augmented Newton Method. -/
noncomputable def anmStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x_k - (regInvMatrix f G ρ x_k).toEuclideanLin
    (L⁻¹ • gradient f x_k - ρ⁻¹ • G.toEuclideanLin (x_k - x_prev))

/-- Definitional unfolding of `anmStep`. -/
theorem anmStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    anmStep f G L ρ x_prev x_k = x_k - (regInvMatrix f G ρ x_k).toEuclideanLin
      (L⁻¹ • gradient f x_k - ρ⁻¹ • G.toEuclideanLin (x_k - x_prev)) := rfl

/-- Explicit inverse-matrix form of `anmStep`. -/
theorem anmStep_eq_sub_inv_toEuclideanLin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    anmStep f G L ρ x_prev x_k = x_k - ((ρ⁻¹ • G + hessianMatrix f x_k)⁻¹).toEuclideanLin
      (L⁻¹ • gradient f x_k - ρ⁻¹ • G.toEuclideanLin (x_k - x_prev)) := rfl

private lemma anmLagrangian_eq_quad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k z_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).IsHermitian) (hG : G.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    anmLagrangian f G L ρ x_k x z_k =
      (1 / 2 : ℝ) * quadNormSq
          (hessianMatrix f x_k + ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)) (x - x_k) +
        ⟪(hessianMatrix f x_k).toEuclideanLin
            ((ρ / L) • G⁻¹.toEuclideanLin (gradient f x_k) + z_k), x - x_k⟫_ℝ +
        (⟪z_k, L⁻¹ • gradient f x_k⟫_ℝ + (ρ / 2) * quadNormSq G⁻¹ (L⁻¹ • gradient f x_k)) := by
  have hpnm := pnmPenaltyObj_eq_quad (L := L) (ρ := ρ) hH hG x
  have hrel : anmLagrangian f G L ρ x_k x z_k = pnmPenaltyObj f G L ρ x_k x +
      ⟪z_k, (hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k⟫_ℝ := by
    rw [anmLagrangian, pnmPenaltyObj]; ring
  have hz : ⟪z_k, (hessianMatrix f x_k).toEuclideanLin (x - x_k) + L⁻¹ • gradient f x_k⟫_ℝ =
      ⟪(hessianMatrix f x_k).toEuclideanLin z_k, x - x_k⟫_ℝ + ⟪z_k, L⁻¹ • gradient f x_k⟫_ℝ := by
    rw [inner_add_right, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) z_k (x - x_k)]
  have hb : (ρ / L) • (hessianMatrix f x_k * G⁻¹).toEuclideanLin (gradient f x_k) +
      (hessianMatrix f x_k).toEuclideanLin z_k =
      (hessianMatrix f x_k).toEuclideanLin
        ((ρ / L) • G⁻¹.toEuclideanLin (gradient f x_k) + z_k) := by
    simp only [map_add, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [hrel, hpnm, hz, ← hb, inner_add_left]; ring

/-- Exact primal gradient of `anmLagrangian` when `hessianMatrix f x_k` and `G` are symmetric. -/
theorem gradient_anmLagrangian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k z_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).IsHermitian) (hG : G.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ anmLagrangian f G L ρ x_k y z_k) x =
      (hessianMatrix f x_k + ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)).toEuclideanLin
          (x - x_k) +
        (hessianMatrix f x_k).toEuclideanLin
          ((ρ / L) • G⁻¹.toEuclideanLin (gradient f x_k) + z_k) := by
  have hHG : (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k).IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose (hessianMatrix f x_k) hG.inv
    rwa [hH.eq] at h
  rw [funext (anmLagrangian_eq_quad (L := L) (ρ := ρ) (z_k := z_k) hH hG)]
  exact gradient_quad_sub_add_inner_add_const (hH.add (hHG.smul (IsSelfAdjoint.all ρ))) x_k _ _ x

private lemma toEuclideanLin_inv_anmAuxVec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k z_k : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) :
    G⁻¹.toEuclideanLin (anmAuxVec f G L ρ x_k z_k) =
      (ρ / L) • G⁻¹.toEuclideanLin (gradient f x_k) + z_k := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  simp only [anmAuxVec, map_add, map_smul]; congr 1
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toLpLin_one, LinearMap.id_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin z_k) (G.nonsing_inv_mul hGdet)

/-- First-order primal stationarity identity for `anmPrimalStep` when
`(hessianMatrix f x_k).PosSemidef`, `G.PosDef`, and `0 < ρ`. -/
theorem anmPrimalStep_first_order_stationarity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k z_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    (hessianMatrix f x_k + ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)).toEuclideanLin
        (anmPrimalStep f G L ρ x_k z_k - x_k) +
      (hessianMatrix f x_k).toEuclideanLin
        ((ρ / L) • G⁻¹.toEuclideanLin (gradient f x_k) + z_k) = 0 := by
  let u := anmAuxVec f G L ρ x_k z_k
  have happ : (hessianMatrix f x_k +
        ρ • (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k)).toEuclideanLin
          ((regInvMatrix f G ρ x_k).toEuclideanLin u) =
      ρ • (hessianMatrix f x_k).toEuclideanLin (G⁻¹.toEuclideanLin u) := by
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin u)
      (hessian_add_smul_mul_inv_mul_regInvMatrix hH hG hρ)
    simpa only [Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h0
  rw [anmPrimalStep_sub_self, anmDualStep, map_neg, map_smul, happ, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul, toEuclideanLin_inv_anmAuxVec hG, neg_add_cancel]

/-- The primal gradient of `anmLagrangian` vanishes at `anmPrimalStep f G L ρ x_k z_k`. -/
theorem gradient_anmLagrangian_anmPrimalStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k z_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    gradient (fun x ↦ anmLagrangian f G L ρ x_k x z_k) (anmPrimalStep f G L ρ x_k z_k) = 0 := by
  rw [gradient_anmLagrangian hH.isHermitian hG.isHermitian]
  exact anmPrimalStep_first_order_stationarity hH hG hρ

/-- Primal minimization part of the Augmented Newton Lagrangian update: when
`(hessianMatrix f x_k).PosSemidef`, `G.PosDef`, and `0 < ρ`, `anmPrimalStep` globally
minimizes `x ↦ anmLagrangian f G L ρ x_k x z_k`. -/
theorem isMinOn_anmLagrangian_anmPrimalStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k z_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    IsMinOn (fun x ↦ anmLagrangian f G L ρ x_k x z_k) Set.univ
      (anmPrimalStep f G L ρ x_k z_k) := by
  have hHG : (hessianMatrix f x_k * G⁻¹ * hessianMatrix f x_k).PosSemidef := by
    have h := hG.inv.posSemidef.mul_mul_conjTranspose_same (hessianMatrix f x_k)
    rwa [hH.isHermitian.eq] at h
  exact isMinOn_univ_of_posSemidef_quad (hH.add (hHG.smul hρ.le))
    (anmLagrangian_eq_quad hH.isHermitian hG.isHermitian)
    (anmPrimalStep_first_order_stationarity hH hG hρ)

/-- Dual multiplier update identity of the Augmented Newton Method: when
`(hessianMatrix f x_k).PosSemidef`, `G.PosDef`, and `0 < ρ`, `anmDualStep` equals
`z_k + ρ • G⁻¹.toEuclideanLin (H (anmPrimalStep - x_k) + L⁻¹ • gradient f x_k)`. -/
theorem anmDualStep_eq_lagrangian_multiplier_update {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_k z_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    anmDualStep f G L ρ x_k z_k =
      z_k + ρ • G⁻¹.toEuclideanLin
        ((hessianMatrix f x_k).toEuclideanLin (anmPrimalStep f G L ρ x_k z_k - x_k) +
          L⁻¹ • gradient f x_k) := by
  let u := anmAuxVec f G L ρ x_k z_k
  have happ : (hessianMatrix f x_k).toEuclideanLin ((regInvMatrix f G ρ x_k).toEuclideanLin u) =
      u - ρ⁻¹ • G.toEuclideanLin ((regInvMatrix f G ρ x_k).toEuclideanLin u) := by
    simpa only [Matrix.toEuclideanLin, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, LinearMap.smul_apply, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin u)
        (hessianMatrix_mul_regInvMatrix hH hG hρ)
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGK : G⁻¹.toEuclideanLin (G.toEuclideanLin ((regInvMatrix f G ρ x_k).toEuclideanLin u)) =
      (regInvMatrix f G ρ x_k).toEuclideanLin u := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toLpLin_one, LinearMap.id_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        M.toEuclideanLin ((regInvMatrix f G ρ x_k).toEuclideanLin u)) (G.nonsing_inv_mul hGdet)
  rw [anmPrimalStep_sub_self, anmDualStep, map_neg, map_smul]
  change ρ⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin u =
    z_k + ρ • G⁻¹.toEuclideanLin
      (-(ρ⁻¹ • ((hessianMatrix f x_k).toEuclideanLin ((regInvMatrix f G ρ x_k).toEuclideanLin u))) +
        L⁻¹ • gradient f x_k)
  rw [happ, map_add, map_neg, map_smul, map_smul, map_sub, map_smul, hGK,
    toEuclideanLin_inv_anmAuxVec hG]
  simp only [smul_add, smul_neg, smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  abel

/-- Eliminating `z_k = x_prev - x_k` identifies `anmPrimalStep` with `anmStep f G L ρ x_prev x_k`
for `ρ ≠ 0`. -/
theorem anmPrimalStep_sub_eq_anmStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    anmPrimalStep f G L ρ x_k (x_prev - x_k) = anmStep f G L ρ x_prev x_k := by
  rw [anmPrimalStep, anmDualStep, anmAuxVec, anmStep]
  congr 1; rw [← map_smul]; congr 1
  rw [smul_add, smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul,
    ← neg_sub x_k x_prev, map_neg, smul_neg, ← sub_eq_add_neg]

/-- With `z_k = x_prev - x_k` and `ρ ≠ 0`, `anmDualStep` equals `x_k - anmStep f G L ρ x_prev x_k`.
-/
theorem anmDualStep_sub_eq_sub_anmStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    anmDualStep f G L ρ x_k (x_prev - x_k) = x_k - anmStep f G L ρ x_prev x_k := by
  rw [← sub_anmPrimalStep_eq_anmDualStep, anmPrimalStep_sub_eq_anmStep f G L hρ x_prev x_k]

/-- Under `(hessianMatrix f x_k).PosSemidef`, `G.PosDef`, and `0 < ρ`, `anmStep` solves the
augmented Lagrangian update with `z_k = x_prev - x_k` and `z_{k+1} = x_k - anmStep`. -/
theorem anmStep_solves_lagrangian_system {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x_prev x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    IsMinOn (fun x ↦ anmLagrangian f G L ρ x_k x (x_prev - x_k)) Set.univ
        (anmStep f G L ρ x_prev x_k) ∧
      x_k - anmStep f G L ρ x_prev x_k =
        (x_prev - x_k) + ρ • G⁻¹.toEuclideanLin
          ((hessianMatrix f x_k).toEuclideanLin (anmStep f G L ρ x_prev x_k - x_k) +
            L⁻¹ • gradient f x_k) := by
  rw [← anmPrimalStep_sub_eq_anmStep f G L hρ.ne' x_prev x_k, sub_anmPrimalStep_eq_anmDualStep]
  exact ⟨isMinOn_anmLagrangian_anmPrimalStep hH hG hρ,
    anmDualStep_eq_lagrangian_multiplier_update hH hG hρ⟩

/-- Constant-penalty two-step iterate sequence of the Augmented Newton Method initialized at
`x₀` and `x₁`. -/
noncomputable def anmIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => x₁
  | k + 2 => anmStep f G L ρ (anmIter f G L ρ x₀ x₁ k) (anmIter f G L ρ x₀ x₁ (k + 1))

/-- Definitional characterization of `anmIter`. -/
theorem anmIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmIter f G L ρ x₀ x₁ 0 = x₀ ∧ anmIter f G L ρ x₀ x₁ 1 = x₁ ∧
      ∀ k, anmIter f G L ρ x₀ x₁ (k + 2) =
        anmStep f G L ρ (anmIter f G L ρ x₀ x₁ k) (anmIter f G L ρ x₀ x₁ (k + 1)) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Zero-th iterate of `anmIter`. -/
@[simp, grind =]
theorem anmIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmIter f G L ρ x₀ x₁ 0 = x₀ := rfl

/-- First iterate of `anmIter`. -/
@[simp, grind =]
theorem anmIter_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmIter f G L ρ x₀ x₁ 1 = x₁ := rfl

/-- Two-step recurrence of `anmIter` at `k + 2`. -/
@[simp, grind =]
theorem anmIter_succ_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    anmIter f G L ρ x₀ x₁ (k + 2) =
      anmStep f G L ρ (anmIter f G L ρ x₀ x₁ k) (anmIter f G L ρ x₀ x₁ (k + 1)) := rfl

/-- For `1 ≤ k`, `anmIter` updates step `k + 1` from `k - 1` and `k` via `anmStep`. -/
theorem anmIter_add_one_of_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    anmIter f G L ρ x₀ x₁ (k + 1) =
      anmStep f G L ρ (anmIter f G L ρ x₀ x₁ (k - 1)) (anmIter f G L ρ x₀ x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Adaptive-penalty two-step iterate sequence of the Augmented Newton Method with geometric
penalty schedule `pnmAdaptiveRho ρ₀ c`. -/
noncomputable def anmAdaptiveIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
    anmStep f G L (pnmAdaptiveRho ρ₀ c k)
      (anmAdaptiveIter f G L ρ₀ c x₀ x₁ k) (anmAdaptiveIter f G L ρ₀ c x₀ x₁ (k + 1))

/-- Definitional characterization of `anmAdaptiveIter`. -/
theorem anmAdaptiveIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmAdaptiveIter f G L ρ₀ c x₀ x₁ 0 = x₀ ∧ anmAdaptiveIter f G L ρ₀ c x₀ x₁ 1 = x₁ ∧
      ∀ k, anmAdaptiveIter f G L ρ₀ c x₀ x₁ (k + 2) =
        anmStep f G L (pnmAdaptiveRho ρ₀ c k)
          (anmAdaptiveIter f G L ρ₀ c x₀ x₁ k) (anmAdaptiveIter f G L ρ₀ c x₀ x₁ (k + 1)) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Zero-th iterate of `anmAdaptiveIter`. -/
@[simp, grind =]
theorem anmAdaptiveIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmAdaptiveIter f G L ρ₀ c x₀ x₁ 0 = x₀ := rfl

/-- First iterate of `anmAdaptiveIter`. -/
@[simp, grind =]
theorem anmAdaptiveIter_apply_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmAdaptiveIter f G L ρ₀ c x₀ x₁ 1 = x₁ := rfl

/-- Two-step recurrence of `anmAdaptiveIter` at `k + 2`. -/
@[simp, grind =]
theorem anmAdaptiveIter_succ_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    anmAdaptiveIter f G L ρ₀ c x₀ x₁ (k + 2) =
      anmStep f G L (pnmAdaptiveRho ρ₀ c k)
        (anmAdaptiveIter f G L ρ₀ c x₀ x₁ k) (anmAdaptiveIter f G L ρ₀ c x₀ x₁ (k + 1)) := rfl

/-- For `1 ≤ k`, `anmAdaptiveIter` updates step `k + 1` with penalty `pnmAdaptiveRho ρ₀ c (k - 1)`.
-/
theorem anmAdaptiveIter_add_one_of_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ₀ c : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    anmAdaptiveIter f G L ρ₀ c x₀ x₁ (k + 1) =
      anmStep f G L (pnmAdaptiveRho ρ₀ c (k - 1))
        (anmAdaptiveIter f G L ρ₀ c x₀ x₁ (k - 1)) (anmAdaptiveIter f G L ρ₀ c x₀ x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- At growth factor `c = 1`, `anmAdaptiveIter` coincides with `anmIter`. -/
@[simp, grind =]
theorem anmAdaptiveIter_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmAdaptiveIter f G L ρ 1 x₀ x₁ = anmIter f G L ρ x₀ x₁ := by
  funext k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => rfl
    | m + 2 =>
      rw [anmAdaptiveIter_succ_succ, pnmAdaptiveRho_one, anmIter_succ_succ,
        ih m (by omega), ih (m + 1) (by omega)]

end Papers.arxiv_2205_11033
