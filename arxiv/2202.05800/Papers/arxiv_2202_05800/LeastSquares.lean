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

public import Papers.arxiv_2202_05800.SpectralApprox

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Regularized Empirical Least Squares and Centralized Iterative Least Squares

Formalization of regularized empirical least-squares objectives, general symmetric
positive-definite quadratic problems, and centralized iterative least-squares convergence-rate
and estimation-error optimality (`arXiv:2202.05800v2`, `section_2.tex` and `section_3.tex`):

1. **Quadratic and regularized ERM objectives**: `quadCost`, `gradient_quadCost`,
`hessianMat_quadCost`,
   `quadCost_lt_of_ne`, `ntUpdate_quadCost_sub`, `lsAgentCost`, `lsAgentHessian`,
   `lsAgentHessian_posDef`, `lsAgentMinimizer`, `lsAgentCost_eq_quadCost`, `gradient_lsAgentCost`,
   `hessianMat_lsAgentCost`.
2. **Centralized iterative least squares**:
   `lsMinEig`, `lsTailEig`, `lsRhoStar`, `lsOptimalStep`, `lsRate`, `lsBestRate`, `lsOptParamSet`
   ($\mathcal{S}^*$), contraction bound and tightness, lower bound,
   sufficiency, sharp `iff` for `1 ≤ q < n`, boundary characterizations and intended-domain
   counterexamples at `q = 0` (`lsRate_witnessMat2D_zero_counterexample`) and `q = n`
   (`lsRate_witnessMat2D_two_counterexample`), and estimation-error optimality
   `norm_ntUpdate_quadCost_lsRhoStar_le`.

## Main declarations

* `quadCost`, `gradient_quadCost`, `hessianMat_quadCost`, `quadCost_lt_of_ne`,
  `ntUpdate_quadCost_sub`, `lsAgentCost`, `lsAgentHessian`, `lsAgentHessian_isSymm`,
  `lsAgentHessian_posDef`, `lsAgentMinimizer`, `lsAgentCost_eq_quadCost`, `gradient_lsAgentCost`,
  `hessianMat_lsAgentCost`.
* `lsMinEig`, `lsTailEig`, `lsRhoStar`, `lsOptimalStep`, `lsRate`, `lsBestRate`, `lsOptParamSet`,
  `ntUpdate_quadCost_spectralTruncApprox_norm_le`, `exists_ne_norm_ntUpdate_quadCost_eq`,
  `lsBestRate_le_lsRate`, `lsRate_eq_lsBestRate_of_mem`, `lsRate_eq_lsBestRate_iff`,
  `lsRate_zero_eq_lsBestRate_zero_iff`, `lsRate_of_le`, `lsRate_eq_zero_iff_of_le`,
  `lsRate_witnessMat2D_zero_counterexample`, `lsRate_witnessMat2D_two_counterexample`,
  `norm_ntUpdate_quadCost_lsRhoStar_le`.

## Source correspondence

* `section_2.tex`: `lsAgentCost`, `lsAgentHessian`,
  `lsAgentMinimizer`, `lsAgentCost_eq_quadCost`, `gradient_lsAgentCost`, `hessianMat_lsAgentCost`.
* `section_3.tex`: `quadCost`, `ntUpdate_quadCost_sub`, `lsMinEig`, `lsTailEig`,
  `lsRhoStar`, `lsOptimalStep`, `lsRate`, `lsBestRate`, `lsOptParamSet`,
  `ntUpdate_quadCost_spectralTruncApprox_norm_le`, `exists_ne_norm_ntUpdate_quadCost_eq`,
  `lsBestRate_le_lsRate`, `lsRate_eq_lsBestRate_of_mem`, `lsRate_eq_lsBestRate_iff`,
  `norm_ntUpdate_quadCost_lsRhoStar_le`.

## Formalization Notes

* `JMLR/section_3.tex:28–63` (Theorem 1 in `arXiv:2202.05800v2`): the necessity direction
  `r_t = r_t^* → (ρ_t, η_t) ∈ \mathcal{S}^*` holds for `1 ≤ q < n` (`lsRate_eq_lsBestRate_iff`),
  whereas at `q = 0` (`0 < ρ`) no head eigenvalues are retained so
  `lsRate H hH ρ η 0 = lsBestRate H hH 0` holds iff `η = lsOptimalStep H hH ρ 0` without
  restricting `ρ ∈ [λ_n, λ_1]` (`lsRate_zero_eq_lsBestRate_zero_iff`,
  `lsRate_witnessMat2D_zero_counterexample`), and for `n ≤ q` (`q = n`),
  `lsRate H hH ρ η q = 0 ↔ η = 1` for every `ρ` (`lsRate_eq_zero_iff_of_le`,
  `lsRate_witnessMat2D_two_counterexample`).
-/

public section

namespace Papers.arxiv_2202_05800

open InnerProductSpace Matrix Optimization Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Quadratic Objective and Regularized Empirical Least Squares -/

section QuadraticAndERM

private noncomputable def mulVecCLM {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (H *ᵥ x.ofLp)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_smul] }

private lemma hasFDerivAt_generalQuad {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) - ⟪b, x⟫_ℝ + c)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) (mulVecCLM H θ - b)) θ := by
  let L := mulVecCLM H
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪L u, v⟫_ℝ = ⟪L v, u⟫_ℝ := fun u v ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, L, mulVecCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
  have hquad_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) - ⟪b, x⟫_ℝ + c) =
      fun x ↦ (1 / 2 : ℝ) * ⟪L x, x⟫_ℝ - ⟪b, x⟫_ℝ + c := by
    funext x
    simp [EuclideanSpace.inner_eq_star_dotProduct, L, mulVecCLM, dotProduct_comm]
  rw [hquad_eq]
  have h1 : HasFDerivAt (fun x ↦ ⟪L x, x⟫_ℝ)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • L θ)) θ := by
    refine (L.hasFDerivAt.inner ℝ (hasFDerivAt_id θ)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toDual_apply_apply,
      real_inner_smul_left, id_eq]
    rw [hsym v θ]; ring
  have h2 : HasFDerivAt (fun x ↦ ⟪b, x⟫_ℝ) (toDual ℝ (EuclideanSpace ℝ (Fin n)) b) θ :=
    ((innerSL ℝ b).hasFDerivAt (x := θ)).congr_fderiv (by ext v; simp)
  refine (((h1.const_mul (1 / 2 : ℝ)).sub h2).add_const c).congr_fderiv ?_
  ext v; simp; ring

private lemma generalQuad_hessianMat {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    hessianMat (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) - ⟪b, x⟫_ℝ + c) θ = H := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (innerSL ℝ).comp (mulVecCLM H)
  let c₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ b
  have hf1 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) - ⟪b, x⟫_ℝ + c) = fun x ↦ A x - c₀ := by
    funext x; rw [(hasFDerivAt_generalQuad hH b c x).fderiv]; ext v
    simp [A, c₀, toDual_apply_apply]
  have hf2 : fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) - ⟪b, x⟫_ℝ + c)) θ = A := by
    rw [hf1]; exact (A.hasFDerivAt.sub_const c₀).fderiv
  refine Matrix.ext fun i j ↦ ?_
  rw [hessianMat_apply, hf2]
  change ⟪mulVecCLM H (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ = H i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
    (H *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = H i j
  have hsi : (EuclideanSpace.single i (1 : ℝ)).ofLp = Pi.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hsj : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [hsi, hsj]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- General quadratic objective centered at `θStar` with minimum value `fStar` and Hessian `H`:
$f(\theta) = f^* + \frac{1}{2} (\theta - \theta^*)^{\top} H (\theta - \theta^*)$. -/
@[expose]
noncomputable def quadCost {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fStar + (1 / 2 : ℝ) * ((θ - θStar).ofLp ⬝ᵥ (H *ᵥ (θ - θStar).ofLp))

/-- Definitional expansion of `quadCost`. -/
theorem quadCost_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    quadCost H θStar fStar θ =
      fStar + (1 / 2 : ℝ) * ((θ - θStar).ofLp ⬝ᵥ (H *ᵥ (θ - θStar).ofLp)) := rfl

/-- Evaluation of `quadCost H θStar fStar` at `θStar` equals `fStar`. -/
@[simp, grind =]
theorem quadCost_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    quadCost H θStar fStar θStar = fStar := by simp [quadCost_def]

private lemma quadCost_eq_generalQuad {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    quadCost H θStar fStar =
      fun θ ↦ (1 / 2 : ℝ) * (θ.ofLp ⬝ᵥ (H *ᵥ θ.ofLp)) -
        ⟪mulVecCLM H θStar, θ⟫_ℝ +
          (fStar + (1 / 2 : ℝ) * (θStar.ofLp ⬝ᵥ (H *ᵥ θStar.ofLp))) := by
  funext θ
  have hcross : θStar.ofLp ⬝ᵥ (H *ᵥ θ.ofLp) = θ.ofLp ⬝ᵥ (H *ᵥ θStar.ofLp) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
  have hinner : ⟪mulVecCLM H θStar, θ⟫_ℝ = θ.ofLp ⬝ᵥ (H *ᵥ θStar.ofLp) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, mulVecCLM]
  rw [quadCost_def, hinner]
  simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hcross]
  ring

/-- Exact gradient of a symmetric quadratic objective:
$\nabla f(\theta) = H (\theta - \theta^*)$. -/
theorem gradient_quadCost {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (quadCost H θStar fStar) θ = WithLp.toLp 2 (H *ᵥ (θ - θStar).ofLp) := by
  rw [quadCost_eq_generalQuad hH θStar fStar]
  have hfd := (hasFDerivAt_generalQuad hH (mulVecCLM H θStar)
    (fStar + (1 / 2 : ℝ) * (θStar.ofLp ⬝ᵥ (H *ᵥ θStar.ofLp))) θ).fderiv
  apply (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, hfd]
  congr 1; apply WithLp.ofLp_injective 2; simp [mulVecCLM, Matrix.mulVec_sub]

/-- Constant Hessian matrix `H` of `quadCost H θStar fStar`. -/
theorem hessianMat_quadCost {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    hessianMat (quadCost H θStar fStar) θ = H := by
  rw [quadCost_eq_generalQuad hH θStar fStar]
  exact generalQuad_hessianMat hH (mulVecCLM H θStar)
    (fStar + (1 / 2 : ℝ) * (θStar.ofLp ⬝ᵥ (H *ᵥ θStar.ofLp))) θ

/-- Strict unique global minimizer of `quadCost H θStar fStar` at `θStar` when `H` is positive
definite. -/
theorem quadCost_lt_of_ne {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {θStar θ : EuclideanSpace ℝ (Fin n)} (fStar : ℝ) (hne : θ ≠ θStar) :
    fStar < quadCost H θStar fStar θ := by
  rw [quadCost_def]
  have hsub : (θ - θStar).ofLp ≠ 0 :=
    fun h0 ↦ hne (sub_eq_zero.mp ((WithLp.ofLp_eq_zero _).mp h0))
  have hpos : 0 < (θ - θStar).ofLp ⬝ᵥ (H *ᵥ (θ - θStar).ofLp) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hsub
  linarith

/-- Discrete-time error transition for `ntUpdate` on `quadCost`. -/
theorem ntUpdate_quadCost_sub {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (Hhat : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    ntUpdate (quadCost H θStar fStar) Hhat η θ - θStar =
      WithLp.toLp 2 ((1 - η • Hhat⁻¹ * H) *ᵥ (θ - θStar).ofLp) :=
  ntUpdate_quadratic_sub _ Hhat H η θ θStar (gradient_quadCost hH θStar fStar θ)

/-- Local regularized empirical least-squares loss
$f^{(i)}(\theta) = \frac{1}{2 N_i} \sum_{j=1}^{N_i} (\mathbf{x}_{i,j}^{\top} \theta - y_{i,j})^2 +
  \frac{\mu}{2} \|\theta\|_2^2$. -/
@[expose]
noncomputable def lsAgentCost {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (2 * (N_i : ℝ))) * ∑ j : Fin N_i, ((X_iᵀ *ᵥ θ.ofLp) j - y_i j) ^ 2 + (μ / 2) * ‖θ‖ ^ 2

/-- Definitional expansion of `lsAgentCost`. -/
theorem lsAgentCost_def {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    lsAgentCost X_i y_i μ θ =
      (1 / (2 * (N_i : ℝ))) * ∑ j : Fin N_i, ((X_iᵀ *ᵥ θ.ofLp) j - y_i j) ^ 2 +
        (μ / 2) * ‖θ‖ ^ 2 := rfl

/-- Local regularized empirical least-squares Hessian
$\mathbf{H}_{LS}^{(i)} = \frac{1}{N_i} \mathbf{X}_i \mathbf{X}_i^{\top} + \mu \mathbf{I}$. -/
@[expose]
noncomputable def lsAgentHessian {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((N_i : ℝ)⁻¹) • (X_i * X_iᵀ) + μ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `lsAgentHessian`. -/
theorem lsAgentHessian_def {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ) (μ : ℝ) :
    lsAgentHessian X_i μ = ((N_i : ℝ)⁻¹) • (X_i * X_iᵀ) + μ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- `lsAgentHessian X_i μ` is symmetric for every `μ`. -/
theorem lsAgentHessian_isSymm {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ) (μ : ℝ) :
    (lsAgentHessian X_i μ).IsSymm := by
  rw [Matrix.IsSymm, lsAgentHessian_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]

/-- `lsAgentHessian X_i μ` is positive definite whenever `0 < μ`. -/
theorem lsAgentHessian_posDef {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ) {μ : ℝ}
    (hμ : 0 < μ) : (lsAgentHessian X_i μ).PosDef := by
  have hgram : (X_i * X_iᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self X_iᵀ
  simpa only [lsAgentHessian_def, add_comm] using
    (Matrix.PosDef.one.smul hμ).add_posSemidef (hgram.smul (inv_nonneg.mpr (Nat.cast_nonneg N_i)))

/-- Local empirical least-squares ridge minimizer
$\theta^*_i = (\mathbf{H}_{LS}^{(i)})^{-1} (\frac{1}{N_i} \mathbf{X}_i \mathbf{y}_i)$. -/
@[expose]
noncomputable def lsAgentMinimizer {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) (μ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((lsAgentHessian X_i μ)⁻¹ *ᵥ ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i)))

/-- Definitional expansion of `lsAgentMinimizer`. -/
theorem lsAgentMinimizer_def {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) (μ : ℝ) :
    lsAgentMinimizer X_i y_i μ =
      WithLp.toLp 2 ((lsAgentHessian X_i μ)⁻¹ *ᵥ ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i))) := rfl

private lemma lsAgentCost_eq_generalQuad {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) (μ : ℝ) :
    lsAgentCost X_i y_i μ =
      fun θ ↦ (1 / 2 : ℝ) * (θ.ofLp ⬝ᵥ (lsAgentHessian X_i μ *ᵥ θ.ofLp)) -
        ⟪WithLp.toLp 2 ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i)), θ⟫_ℝ +
          (1 / (2 * (N_i : ℝ))) * (y_i ⬝ᵥ y_i) := by
  funext θ
  have hgram : ∑ j : Fin N_i, (X_iᵀ *ᵥ θ.ofLp) j ^ 2 = θ.ofLp ⬝ᵥ ((X_i * X_iᵀ) *ᵥ θ.ofLp) := by
    calc ∑ j : Fin N_i, (X_iᵀ *ᵥ θ.ofLp) j ^ 2 = (X_iᵀ *ᵥ θ.ofLp) ⬝ᵥ (X_iᵀ *ᵥ θ.ofLp) := by
          simp only [dotProduct, sq]
      _ = θ.ofLp ⬝ᵥ ((X_i * X_iᵀ) *ᵥ θ.ofLp) := by
          rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hcross : ∑ j : Fin N_i, (X_iᵀ *ᵥ θ.ofLp) j * y_i j = θ.ofLp ⬝ᵥ (X_i *ᵥ y_i) := by
    calc ∑ j : Fin N_i, (X_iᵀ *ᵥ θ.ofLp) j * y_i j = (X_iᵀ *ᵥ θ.ofLp) ⬝ᵥ y_i := rfl
      _ = θ.ofLp ⬝ᵥ (X_i *ᵥ y_i) := by
          rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hnorm : ‖θ‖ ^ 2 = θ.ofLp ⬝ᵥ θ.ofLp := by
    simp only [EuclideanSpace.real_norm_sq_eq, dotProduct, ← sq]
  have hsub_sum : ∑ j : Fin N_i, ((X_iᵀ *ᵥ θ.ofLp) j - y_i j) ^ 2 =
      θ.ofLp ⬝ᵥ ((X_i * X_iᵀ) *ᵥ θ.ofLp) - 2 * (θ.ofLp ⬝ᵥ (X_i *ᵥ y_i)) + y_i ⬝ᵥ y_i := by
    simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hgram, hcross]; simp only [dotProduct, sq]
  have hH_dot : θ.ofLp ⬝ᵥ (lsAgentHessian X_i μ *ᵥ θ.ofLp) =
      (N_i : ℝ)⁻¹ * (θ.ofLp ⬝ᵥ ((X_i * X_iᵀ) *ᵥ θ.ofLp)) + μ * (θ.ofLp ⬝ᵥ θ.ofLp) := by
    simp [lsAgentHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hinner : ⟪WithLp.toLp 2 ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i)), θ⟫_ℝ =
      (N_i : ℝ)⁻¹ * (θ.ofLp ⬝ᵥ (X_i *ᵥ y_i)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
  rw [lsAgentCost_def, hsub_sum, hnorm, hH_dot, hinner,
    show (1 : ℝ) / (2 * (N_i : ℝ)) = (1 / 2 : ℝ) * (N_i : ℝ)⁻¹ by rw [one_div, mul_inv, one_div]]
  ring

/-- Quadratic expansion of `lsAgentCost` around `lsAgentMinimizer` when `0 < μ`. -/
theorem lsAgentCost_eq_quadCost {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) {μ : ℝ} (hμ : 0 < μ) (θ : EuclideanSpace ℝ (Fin n)) :
    lsAgentCost X_i y_i μ θ =
      quadCost (lsAgentHessian X_i μ) (lsAgentMinimizer X_i y_i μ)
        (lsAgentCost X_i y_i μ (lsAgentMinimizer X_i y_i μ)) θ := by
  let H := lsAgentHessian X_i μ
  let θStar := lsAgentMinimizer X_i y_i μ
  have hdet : IsUnit H.det :=
    (Matrix.isUnit_iff_isUnit_det H).mp (lsAgentHessian_posDef X_i hμ).isUnit
  have hH_θStar : mulVecCLM H θStar = WithLp.toLp 2 ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i)) := by
    apply WithLp.ofLp_injective 2
    dsimp only [H, θStar, mulVecCLM]
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      lsAgentMinimizer_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hq := congrFun
    (quadCost_eq_generalQuad (lsAgentHessian_isSymm X_i μ) θStar (lsAgentCost X_i y_i μ θStar)) θ
  rw [hq, hH_θStar]
  have h0 := congrFun (lsAgentCost_eq_generalQuad X_i y_i μ) θStar
  have hθ := congrFun (lsAgentCost_eq_generalQuad X_i y_i μ) θ
  rw [h0, hθ]
  have hinner_sym :
      ⟪WithLp.toLp 2 ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i)), θStar⟫_ℝ =
        θStar.ofLp ⬝ᵥ (H *ᵥ θStar.ofLp) := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, θStar⟫_ℝ) hH_θStar
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      dotProduct_comm]
  linarith

/-- Exact gradient of `lsAgentCost X_i y_i μ`. -/
theorem gradient_lsAgentCost {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (lsAgentCost X_i y_i μ) θ =
      WithLp.toLp 2 (lsAgentHessian X_i μ *ᵥ θ.ofLp - (N_i : ℝ)⁻¹ • (X_i *ᵥ y_i)) := by
  rw [lsAgentCost_eq_generalQuad X_i y_i μ]
  have hfd := (hasFDerivAt_generalQuad (lsAgentHessian_isSymm X_i μ)
    (WithLp.toLp 2 ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i))) ((1 / (2 * (N_i : ℝ))) * (y_i ⬝ᵥ y_i)) θ).fderiv
  apply (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, hfd]
  congr 1

/-- Constant Hessian matrix of `lsAgentCost X_i y_i μ`. -/
theorem hessianMat_lsAgentCost {n N_i : ℕ} (X_i : Matrix (Fin n) (Fin N_i) ℝ)
    (y_i : Fin N_i → ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    hessianMat (lsAgentCost X_i y_i μ) θ = lsAgentHessian X_i μ := by
  rw [lsAgentCost_eq_generalQuad X_i y_i μ]
  exact generalQuad_hessianMat (lsAgentHessian_isSymm X_i μ)
    (WithLp.toLp 2 ((N_i : ℝ)⁻¹ • (X_i *ᵥ y_i))) ((1 / (2 * (N_i : ℝ))) * (y_i ⬝ᵥ y_i)) θ

end QuadraticAndERM

/-! ### Centralized Iterative Least Squares -/

section CentralizedLS

/-- Smallest eigenvalue $\lambda_n$ of a positive-definite `H : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose]
noncomputable def lsMinEig {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) : ℝ :=
  hH.isHermitian.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Definitional expansion of `lsMinEig`. -/
theorem lsMinEig_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) :
    lsMinEig H hH =
      hH.isHermitian.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
  rfl

/-- `lsMinEig H hH` is strictly positive. -/
theorem lsMinEig_pos {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) :
    0 < lsMinEig H hH := by
  rw [lsMinEig_def, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact hH.eigenvalues_pos _

/-- Every sorted eigenvalue of `H` is bounded below by `lsMinEig H hH`. -/
theorem lsMinEig_le_eigenvalues₀ {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (k : Fin (Fintype.card (Fin n))) :
    lsMinEig H hH ≤ hH.isHermitian.eigenvalues₀ k := by
  apply hH.isHermitian.eigenvalues₀_antitone
  have hk : (k : ℕ) < n := by simpa using k.isLt
  rw [Fin.le_def]; dsimp; omega

/-- Largest discarded tail eigenvalue $\lambda_{q+1}$ (clamped at index `min q (n - 1)`). -/
@[expose]
noncomputable def lsTailEig {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : ℝ :=
  hH.isHermitian.eigenvalues₀
    ⟨min q (n - 1), by
      simpa using lt_of_le_of_lt (Nat.min_le_right q (n - 1))
        (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩

/-- Definitional expansion of `lsTailEig`. -/
theorem lsTailEig_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) :
    lsTailEig H hH q =
      hH.isHermitian.eigenvalues₀
        ⟨min q (n - 1), by
          simpa using lt_of_le_of_lt (Nat.min_le_right q (n - 1))
            (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩ := rfl

/-- `lsTailEig H hH q` is strictly positive. -/
theorem lsTailEig_pos {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : 0 < lsTailEig H hH q := by
  rw [lsTailEig_def, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact hH.eigenvalues_pos _

/-- `lsMinEig H hH ≤ lsTailEig H hH q` for every `q`. -/
theorem lsMinEig_le_lsTailEig {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : lsMinEig H hH ≤ lsTailEig H hH q := lsMinEig_le_eigenvalues₀ H hH _

/-- `lsTailEig H hH` is antitone in `q`. -/
theorem lsTailEig_antitone {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) :
    Antitone (lsTailEig H hH) := fun _ _ hq ↦
  hH.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; omega)

/-- When `n - 1 ≤ q`, `lsTailEig H hH q = lsMinEig H hH`. -/
theorem lsTailEig_of_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    {q : ℕ} (hq : n - 1 ≤ q) : lsTailEig H hH q = lsMinEig H hH := by
  simp only [lsTailEig_def, lsMinEig_def, min_eq_right hq]

/-- Every tail eigenvalue `k` (`q ≤ k`) satisfies `eigenvalues₀ k ≤ lsTailEig H hH q`. -/
theorem eigenvalues₀_le_lsTailEig {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {q : ℕ} {k : Fin (Fintype.card (Fin n))} (hk : q ≤ (k : ℕ)) :
    hH.isHermitian.eigenvalues₀ k ≤ lsTailEig H hH q := by
  apply hH.isHermitian.eigenvalues₀_antitone
  have hk_lt : (k : ℕ) < n := by simpa using k.isLt
  rw [Fin.le_def]; dsimp; omega

/-- Every head eigenvalue `k` (`k < q`) satisfies `lsTailEig H hH q ≤ eigenvalues₀ k`. -/
theorem lsTailEig_le_eigenvalues₀_of_lt {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {q : ℕ} {k : Fin (Fintype.card (Fin n))} (hk : (k : ℕ) < q) :
    lsTailEig H hH q ≤ hH.isHermitian.eigenvalues₀ k := by
  apply hH.isHermitian.eigenvalues₀_antitone
  have hk_lt : (k : ℕ) < n := by simpa using k.isLt
  rw [Fin.le_def]; dsimp; omega

/-- Optimal midpoint tail parameter $\rho^*(q) = (\lambda_{q+1} + \lambda_n) / 2$. -/
@[expose]
noncomputable def lsRhoStar {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : ℝ :=
  (lsTailEig H hH q + lsMinEig H hH) / 2

/-- Definitional expansion of `lsRhoStar`. -/
theorem lsRhoStar_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : lsRhoStar H hH q = (lsTailEig H hH q + lsMinEig H hH) / 2 := rfl

/-- `lsRhoStar H hH q` is strictly positive. -/
theorem lsRhoStar_pos {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : 0 < lsRhoStar H hH q := by
  rw [lsRhoStar_def]; linarith [lsTailEig_pos H hH q, lsMinEig_pos H hH]

/-- `lsMinEig H hH ≤ lsRhoStar H hH q`. -/
theorem lsMinEig_le_lsRhoStar {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : lsMinEig H hH ≤ lsRhoStar H hH q := by
  rw [lsRhoStar_def]; linarith [lsMinEig_le_lsTailEig H hH q]

/-- `lsRhoStar H hH q ≤ lsTailEig H hH q`. -/
theorem lsRhoStar_le_lsTailEig {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : lsRhoStar H hH q ≤ lsTailEig H hH q := by
  rw [lsRhoStar_def]; linarith [lsMinEig_le_lsTailEig H hH q]

/-- `lsRhoStar H hH` is antitone in `q`. -/
theorem lsRhoStar_antitone {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) :
    Antitone (lsRhoStar H hH) := fun _ _ hq ↦ by
  rw [lsRhoStar_def, lsRhoStar_def]; linarith [lsTailEig_antitone H hH hq]

/-- When `n - 1 ≤ q`, `lsRhoStar H hH q = lsMinEig H hH`. -/
theorem lsRhoStar_of_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    {q : ℕ} (hq : n - 1 ≤ q) : lsRhoStar H hH q = lsMinEig H hH := by
  rw [lsRhoStar_def, lsTailEig_of_le H hH hq]; ring

/-- Optimal stepsize $\eta^*(\rho, q) = 2\rho / (\lambda_{q+1} + \lambda_n)$. -/
@[expose]
noncomputable def lsOptimalStep {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) : ℝ :=
  2 * ρ / (lsTailEig H hH q + lsMinEig H hH)

/-- Definitional expansion of `lsOptimalStep`. -/
theorem lsOptimalStep_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (ρ : ℝ) (q : ℕ) : lsOptimalStep H hH ρ q = 2 * ρ / (lsTailEig H hH q + lsMinEig H hH) :=
  rfl

/-- At `ρ = lsRhoStar H hH q`, the optimal stepsize equals `1`. -/
@[simp, grind =]
theorem lsOptimalStep_lsRhoStar {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : lsOptimalStep H hH (lsRhoStar H hH q) q = 1 := by
  have hden : lsTailEig H hH q + lsMinEig H hH ≠ 0 :=
    (add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)).ne'
  rw [lsOptimalStep_def, lsRhoStar_def]; field_simp [hden]

/-- Centralized least-squares contraction factor
$r(\rho, \eta, q) = \|I - \eta \hat{H}(\rho, q)^{-1} H\|_2$. -/
@[expose]
noncomputable def lsRate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (ρ η : ℝ) (q : ℕ) : ℝ :=
  ‖(1 : Matrix (Fin n) (Fin n) ℝ) - η • (spectralTruncApprox H hH ρ q)⁻¹ * H‖

/-- Definitional expansion of `lsRate`. -/
theorem lsRate_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (ρ η : ℝ) (q : ℕ) :
    lsRate H hH ρ η q =
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) - η • (spectralTruncApprox H hH ρ q)⁻¹ * H‖ := rfl

/-- Best achievable centralized convergence factor $r^*(q) = 1 - \lambda_n / \rho^*(q)$. -/
@[expose]
noncomputable def lsBestRate {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : ℝ :=
  1 - lsMinEig H hH / lsRhoStar H hH q

/-- Definitional expansion of `lsBestRate`. -/
theorem lsBestRate_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : lsBestRate H hH q = 1 - lsMinEig H hH / lsRhoStar H hH q := rfl

/-- Algebraic form `lsBestRate H hH q = (λ_{q+1} - λ_n) / (λ_{q+1} + λ_n)`. -/
theorem lsBestRate_eq_sub_div_add {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) :
    lsBestRate H hH q =
      (lsTailEig H hH q - lsMinEig H hH) / (lsTailEig H hH q + lsMinEig H hH) := by
  have hden : lsTailEig H hH q + lsMinEig H hH ≠ 0 :=
    (add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)).ne'
  rw [lsBestRate_def, lsRhoStar_def]; field_simp [hden]; ring

/-- `0 ≤ lsBestRate H hH q`. -/
theorem lsBestRate_nonneg {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : 0 ≤ lsBestRate H hH q := by
  rw [lsBestRate_eq_sub_div_add]
  exact div_nonneg (sub_nonneg.mpr (lsMinEig_le_lsTailEig H hH q))
    (add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)).le

/-- When `n - 1 ≤ q`, `lsBestRate H hH q = 0`. -/
theorem lsBestRate_of_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    {q : ℕ} (hq : n - 1 ≤ q) : lsBestRate H hH q = 0 := by
  rw [lsBestRate_def, lsRhoStar_of_le H hH hq, div_self (lsMinEig_pos H hH).ne', sub_self]

/-- At `q = n - 1`, `lsBestRate H hH (n - 1) = 0`. -/
@[simp]
theorem lsBestRate_sub_one {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) :
    lsBestRate H hH (n - 1) = 0 := lsBestRate_of_le H hH le_rfl

/-- Optimal centralized parameter set
$\mathcal{S}^* = \{(\rho, \eta) : \lambda_n \le \rho \le \lambda_{q+1},\,
  \eta = \eta^*(\rho, q)\}$. -/
@[expose]
def lsOptParamSet {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) : Set (ℝ × ℝ) :=
  {p | lsMinEig H hH ≤ p.1 ∧ p.1 ≤ lsTailEig H hH q ∧ p.2 = lsOptimalStep H hH p.1 q}

/-- Definitional expansion of `lsOptParamSet`. -/
theorem lsOptParamSet_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) :
    lsOptParamSet H hH q =
      {p | lsMinEig H hH ≤ p.1 ∧ p.1 ≤ lsTailEig H hH q ∧ p.2 = lsOptimalStep H hH p.1 q} :=
  rfl

/-- Membership characterization for `lsOptParamSet H hH q`. -/
@[simp, grind =]
theorem mem_lsOptParamSet {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (q : ℕ) (p : ℝ × ℝ) :
    p ∈ lsOptParamSet H hH q ↔
      lsMinEig H hH ≤ p.1 ∧ p.1 ≤ lsTailEig H hH q ∧ p.2 = lsOptimalStep H hH p.1 q :=
  Iff.rfl

/-- Centralized contraction bound
$\|\theta_{\rho, \eta}^{t+1} - \theta^*\| \le r(\rho, \eta, q) \|\theta^t - \theta^*\|$. -/
theorem ntUpdate_quadCost_spectralTruncApprox_norm_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ η : ℝ) (q : ℕ) (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    ‖ntUpdate (quadCost H θStar fStar) (spectralTruncApprox H hH ρ q) η θ - θStar‖ ≤
      lsRate H hH ρ η q * ‖θ - θStar‖ := by
  rw [lsRate_def]
  exact norm_ntUpdate_quadratic_sub_le _ (spectralTruncApprox H hH ρ q) H η θ θStar
    (gradient_quadCost (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian) θStar fStar θ)

/-- Exact tightness of the centralized contraction bound: for `[NeZero n]`, `ρ`, `η`, and `q`,
some `θ ≠ θStar` attains equality
`‖ntUpdate (quadCost H θStar fStar) (spectralTruncApprox H hH ρ q) η θ - θStar‖ =
  lsRate H hH ρ η q * ‖θ - θStar‖`. -/
theorem exists_ne_norm_ntUpdate_quadCost_eq {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ η : ℝ) (q : ℕ) (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    ∃ θ : EuclideanSpace ℝ (Fin n), θ ≠ θStar ∧
      ‖ntUpdate (quadCost H θStar fStar) (spectralTruncApprox H hH ρ q) η θ - θStar‖ =
        lsRate H hH ρ η q * ‖θ - θStar‖ := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) - η • (spectralTruncApprox H hH ρ q)⁻¹ * H
  obtain ⟨v, hv_norm, _, hv_att⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self A
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv_norm
  refine ⟨θStar + v, fun h ↦ hv_ne (by simpa using h), ?_⟩
  rw [ntUpdate_quadCost_sub (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian),
    add_sub_cancel_left θStar v, lsRate_def]
  have htoLp : WithLp.toLp 2 (A *ᵥ v.ofLp) = A.toEuclideanLin v := by
    apply WithLp.ofLp_injective 2; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [htoLp, hv_att, hv_norm, mul_one]

/-- Universal lower bound on the centralized contraction factor: for `q < n`, `0 < ρ`, and
`η : ℝ`, `lsBestRate H hH q ≤ lsRate H hH ρ η q`. -/
theorem lsBestRate_le_lsRate {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) {q : ℕ} (hq : q < n) :
    lsBestRate H hH q ≤ lsRate H hH ρ η q := by
  let kq : Fin (Fintype.card (Fin n)) := ⟨q, by simpa using hq⟩
  let kn : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have h1 := abs_diag_le_l2_opNorm_one_sub_smul_inv_mul_self H hH hρ η q kn
  have h2 := abs_diag_le_l2_opNorm_one_sub_smul_inv_mul_self H hH hρ η q kq
  have hkn_not : ¬ (kn : ℕ) < q := by dsimp [kn]; omega
  have hkq_not : ¬ (kq : ℕ) < q := by dsimp [kq]; omega
  simp only [hkn_not, hkq_not, ↓reduceIte, abs_le, ← lsRate_def] at h1 h2
  have htail_eq : hH.isHermitian.eigenvalues₀ kq = lsTailEig H hH q := by
    simp only [lsTailEig_def, kq, min_eq_left (Nat.le_sub_one_of_lt hq)]
  rw [show hH.isHermitian.eigenvalues₀ kn = lsMinEig H hH from rfl] at h1
  rw [htail_eq] at h2
  have hmin_pos := lsMinEig_pos H hH
  have htail_pos := lsTailEig_pos H hH q
  have hmul1 : lsTailEig H hH q * (1 - η * (lsMinEig H hH / ρ)) ≤
      lsTailEig H hH q * lsRate H hH ρ η q := mul_le_mul_of_nonneg_left h1.2 htail_pos.le
  have hmul2 : lsMinEig H hH * (-(1 - η * (lsTailEig H hH q / ρ))) ≤
      lsMinEig H hH * lsRate H hH ρ η q := mul_le_mul_of_nonneg_left (neg_le.mp h2.1) hmin_pos.le
  have hcomb : lsTailEig H hH q - lsMinEig H hH ≤
      (lsTailEig H hH q + lsMinEig H hH) * lsRate H hH ρ η q := by
    have : lsTailEig H hH q * (1 - η * (lsMinEig H hH / ρ)) +
        lsMinEig H hH * (-(1 - η * (lsTailEig H hH q / ρ))) =
        lsTailEig H hH q - lsMinEig H hH := by ring
    linarith
  rw [lsBestRate_eq_sub_div_add, div_le_iff₀ (add_pos htail_pos hmin_pos)]
  linarith

private lemma abs_tail_le_lsBestRate {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) {k : Fin (Fintype.card (Fin n))}
    (hk : ¬ (k : ℕ) < q) :
    |1 - lsOptimalStep H hH ρ q * (hH.isHermitian.eigenvalues₀ k / ρ)| ≤ lsBestRate H hH q := by
  have hden_pos := add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)
  have hk_tail := eigenvalues₀_le_lsTailEig H hH (Nat.le_of_not_lt hk)
  have hk_min := lsMinEig_le_eigenvalues₀ H hH k
  rw [lsOptimalStep_def, lsBestRate_eq_sub_div_add,
    show 1 - 2 * ρ / (lsTailEig H hH q + lsMinEig H hH) * (hH.isHermitian.eigenvalues₀ k / ρ) =
      (lsTailEig H hH q + lsMinEig H hH - 2 * hH.isHermitian.eigenvalues₀ k) /
        (lsTailEig H hH q + lsMinEig H hH) by field_simp [hden_pos.ne', hρ.ne'],
    abs_div, abs_of_pos hden_pos, div_le_div_iff_of_pos_right hden_pos, abs_le]
  constructor <;> linarith

private lemma lsRate_eq_lsBestRate_forces_step {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) {q : ℕ} (hq : q < n)
    (hrate : lsRate H hH ρ η q = lsBestRate H hH q) : η = lsOptimalStep H hH ρ q := by
  let kq : Fin (Fintype.card (Fin n)) := ⟨q, by simpa using hq⟩
  let kn : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hkq_not : ¬ (kq : ℕ) < q := by dsimp [kq]; omega
  have hkn_not : ¬ (kn : ℕ) < q := by dsimp [kn]; omega
  have hq_diag := abs_diag_le_l2_opNorm_one_sub_smul_inv_mul_self H hH hρ η q kq
  have hn_diag := abs_diag_le_l2_opNorm_one_sub_smul_inv_mul_self H hH hρ η q kn
  simp only [hkq_not, hkn_not, ↓reduceIte, ← lsRate_def, hrate, lsBestRate_eq_sub_div_add,
    abs_le] at hq_diag hn_diag
  rw [show hH.isHermitian.eigenvalues₀ kn = lsMinEig H hH from rfl] at hn_diag
  rw [show hH.isHermitian.eigenvalues₀ kq = lsTailEig H hH q by
    simp only [lsTailEig_def, kq, min_eq_left (Nat.le_sub_one_of_lt hq)]] at hq_diag
  have hmin_pos := lsMinEig_pos H hH
  have htail_pos := lsTailEig_pos H hH q
  have hden_pos := add_pos htail_pos hmin_pos
  have hid1 : 1 - (lsTailEig H hH q - lsMinEig H hH) / (lsTailEig H hH q + lsMinEig H hH) =
      2 * lsMinEig H hH / (lsTailEig H hH q + lsMinEig H hH) := by
    field_simp [hden_pos.ne']; ring
  have hid2 : 1 + (lsTailEig H hH q - lsMinEig H hH) / (lsTailEig H hH q + lsMinEig H hH) =
      2 * lsTailEig H hH q / (lsTailEig H hH q + lsMinEig H hH) := by
    field_simp [hden_pos.ne']; ring
  have hge : 2 / (lsTailEig H hH q + lsMinEig H hH) ≤ η / ρ := by
    have hmul : (2 / (lsTailEig H hH q + lsMinEig H hH)) * lsMinEig H hH ≤
        (η / ρ) * lsMinEig H hH := by
      have : η * (lsMinEig H hH / ρ) = (η / ρ) * lsMinEig H hH := by ring
      have : 2 * lsMinEig H hH / (lsTailEig H hH q + lsMinEig H hH) =
          2 / (lsTailEig H hH q + lsMinEig H hH) * lsMinEig H hH := by ring
      linarith [hn_diag.2]
    exact le_of_mul_le_mul_right hmul hmin_pos
  have hle : η / ρ ≤ 2 / (lsTailEig H hH q + lsMinEig H hH) := by
    have hmul : (η / ρ) * lsTailEig H hH q ≤
        (2 / (lsTailEig H hH q + lsMinEig H hH)) * lsTailEig H hH q := by
      have : η * (lsTailEig H hH q / ρ) = (η / ρ) * lsTailEig H hH q := by ring
      have : 2 * lsTailEig H hH q / (lsTailEig H hH q + lsMinEig H hH) =
          2 / (lsTailEig H hH q + lsMinEig H hH) * lsTailEig H hH q := by ring
      linarith [hq_diag.1]
    exact le_of_mul_le_mul_right hmul htail_pos
  have hratio : η / ρ = 2 / (lsTailEig H hH q + lsMinEig H hH) := le_antisymm hle hge
  rw [lsOptimalStep_def]
  calc η = (η / ρ) * ρ := by field_simp [hρ.ne']
    _ = 2 / (lsTailEig H hH q + lsMinEig H hH) * ρ := by rw [hratio]
    _ = 2 * ρ / (lsTailEig H hH q + lsMinEig H hH) := by ring

/-- Sufficiency of optimal centralized parameters: every `(ρ, η) ∈ lsOptParamSet H hH q` attains
`lsRate H hH ρ η q = lsBestRate H hH q`. -/
theorem lsRate_eq_lsBestRate_of_mem {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ η : ℝ} {q : ℕ} (hp : (ρ, η) ∈ lsOptParamSet H hH q) :
    lsRate H hH ρ η q = lsBestRate H hH q := by
  rw [mem_lsOptParamSet] at hp
  dsimp only at hp
  rcases hp with ⟨hmin_le, hle_tail, rfl⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (lsMinEig_pos H hH) hmin_le
  have hden_pos := add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)
  by_cases hq : q < n
  · refine le_antisymm ?_ (lsBestRate_le_lsRate H hH hρ _ hq)
    rw [lsRate_def,
      l2_opNorm_one_sub_smul_inv_mul_self_le_iff H hH hρ _ q (lsBestRate_nonneg H hH q)]
    intro k; by_cases hk : (k : ℕ) < q
    · simp only [hk, ↓reduceIte, lsOptimalStep_def, lsBestRate_eq_sub_div_add]
      rw [show 1 - 2 * ρ / (lsTailEig H hH q + lsMinEig H hH) =
          (lsTailEig H hH q + lsMinEig H hH - 2 * ρ) / (lsTailEig H hH q + lsMinEig H hH) by
        field_simp [hden_pos.ne'], abs_div, abs_of_pos hden_pos,
        div_le_div_iff_of_pos_right hden_pos, abs_le]
      constructor <;> linarith
    · simp only [hk, ↓reduceIte]; exact abs_tail_le_lsBestRate H hH hρ q hk
  · have hq_ge : n ≤ q := Nat.le_of_not_lt hq
    have htail_eq := lsTailEig_of_le H hH (le_trans (Nat.sub_le n 1) hq_ge)
    have hρ_eq : ρ = lsMinEig H hH := le_antisymm (hle_tail.trans htail_eq.le) hmin_le
    have hstep_eq : lsOptimalStep H hH ρ q = 1 := by
      rw [lsOptimalStep_def, hρ_eq, htail_eq]; field_simp [(lsMinEig_pos H hH).ne']; ring
    rw [lsRate_def, hstep_eq, one_smul, spectralTruncApprox_eq_self H hH ρ hq_ge,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit), sub_self,
      norm_zero, lsBestRate_of_le H hH (le_trans (Nat.sub_le n 1) hq_ge)]

/-- Sharp optimality characterization for `1 ≤ q < n`: when `0 < ρ`,
`lsRate H hH ρ η q = lsBestRate H hH q ↔ (ρ, η) ∈ lsOptParamSet H hH q`. -/
theorem lsRate_eq_lsBestRate_iff {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) {q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n) :
    lsRate H hH ρ η q = lsBestRate H hH q ↔ (ρ, η) ∈ lsOptParamSet H hH q := by
  refine ⟨fun hrate ↦ ?_, lsRate_eq_lsBestRate_of_mem H hH⟩
  have hstep := lsRate_eq_lsBestRate_forces_step H hH hρ η hq_lt hrate
  let k₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using NeZero.pos n⟩
  have hk₀_lt : (k₀ : ℕ) < q := by dsimp [k₀]; omega
  have h0 := abs_diag_le_l2_opNorm_one_sub_smul_inv_mul_self H hH hρ η q k₀
  rw [← lsRate_def, hrate, hstep, lsOptimalStep_def, lsBestRate_eq_sub_div_add] at h0
  simp only [hk₀_lt, ↓reduceIte, abs_le] at h0
  have hden_pos := add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)
  have hmul_lo := mul_le_mul_of_nonneg_right h0.1 hden_pos.le
  have hmul_hi := mul_le_mul_of_nonneg_right h0.2 hden_pos.le
  rw [← neg_div, div_mul_cancel₀ _ hden_pos.ne', sub_mul, one_mul,
    div_mul_cancel₀ _ hden_pos.ne'] at hmul_lo
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne', div_mul_cancel₀ _ hden_pos.ne'] at hmul_hi
  rw [mem_lsOptParamSet]
  exact ⟨by linarith, by linarith, hstep⟩

/-- Boundary characterization at `q = 0` (`0 < ρ`):
`lsRate H hH ρ η 0 = lsBestRate H hH 0 ↔ η = lsOptimalStep H hH ρ 0`. -/
theorem lsRate_zero_eq_lsBestRate_zero_iff {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) :
    lsRate H hH ρ η 0 = lsBestRate H hH 0 ↔ η = lsOptimalStep H hH ρ 0 := by
  refine ⟨fun hrate ↦ lsRate_eq_lsBestRate_forces_step H hH hρ η (NeZero.pos n) hrate, ?_⟩
  rintro rfl
  refine le_antisymm ?_ (lsBestRate_le_lsRate H hH hρ _ (NeZero.pos n))
  rw [lsRate_def,
    l2_opNorm_one_sub_smul_inv_mul_self_le_iff H hH hρ _ 0 (lsBestRate_nonneg H hH 0)]
  intro k; simp only [Nat.not_lt_zero, ↓reduceIte]
  exact abs_tail_le_lsBestRate H hH hρ 0 (Nat.not_lt_zero _)

/-- When `n ≤ q`, `lsRate H hH ρ η q = |1 - η|` for every `ρ` and `η`. -/
theorem lsRate_of_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (ρ η : ℝ) {q : ℕ} (hq : n ≤ q) : lsRate H hH ρ η q = |1 - η| := by
  rw [lsRate_def, spectralTruncApprox_eq_self H hH ρ hq, smul_mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)]
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) - η • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 - η) • (1 : Matrix (Fin n) (Fin n) ℝ) by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  change |1 - η| * ‖(1 : Fin n → ℝ)‖ = |1 - η|
  rw [norm_one, mul_one]

/-- Boundary characterization when `n ≤ q`: `lsRate H hH ρ η q = 0 ↔ η = 1`. -/
theorem lsRate_eq_zero_iff_of_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ η : ℝ) {q : ℕ} (hq : n ≤ q) : lsRate H hH ρ η q = 0 ↔ η = 1 := by
  rw [lsRate_of_le H hH ρ η hq, abs_eq_zero, sub_eq_zero, eq_comm]

/-- Intended-domain boundary counterexample on `witnessMat2D` at `q = 0`, `ρ = 10`,
`η = 20 / 7`: `(10, 20 / 7)` lies outside `lsOptParamSet witnessMat2D witnessMat2D_posDef 0`
while attaining `lsRate = lsBestRate = 5 / 7`. -/
theorem lsRate_witnessMat2D_zero_counterexample :
    (0 : ℝ) < 10 ∧
      (10, 20 / 7) ∉ lsOptParamSet witnessMat2D witnessMat2D_posDef 0 ∧
      lsRate witnessMat2D witnessMat2D_posDef 10 (20 / 7) 0 =
        lsBestRate witnessMat2D witnessMat2D_posDef 0 ∧
      lsBestRate witnessMat2D witnessMat2D_posDef 0 = 5 / 7 := by
  have hmin : lsMinEig witnessMat2D witnessMat2D_posDef = 1 := witnessMat2D_eigenvalues₀_one
  have htail : lsTailEig witnessMat2D witnessMat2D_posDef 0 = 6 := witnessMat2D_eigenvalues₀_zero
  have hbest : lsBestRate witnessMat2D witnessMat2D_posDef 0 = 5 / 7 := by
    rw [lsBestRate_eq_sub_div_add, htail, hmin]; norm_num
  have hstep : (20 / 7 : ℝ) = lsOptimalStep witnessMat2D witnessMat2D_posDef 10 0 := by
    rw [lsOptimalStep_def, htail, hmin]; norm_num
  refine ⟨by norm_num, fun hmem ↦ ?_,
    (lsRate_zero_eq_lsBestRate_zero_iff witnessMat2D witnessMat2D_posDef
      (by norm_num) _).mpr hstep, hbest⟩
  rw [mem_lsOptParamSet, htail] at hmem; norm_num at hmem

/-- Intended-domain boundary counterexample on `witnessMat2D` at `q = 2`, `ρ = 10`, `η = 1`:
`(10, 1)` lies outside `lsOptParamSet witnessMat2D witnessMat2D_posDef 2` while attaining
`lsRate = lsBestRate = 0`. -/
theorem lsRate_witnessMat2D_two_counterexample :
    (0 : ℝ) < 10 ∧
      (10, 1) ∉ lsOptParamSet witnessMat2D witnessMat2D_posDef 2 ∧
      lsRate witnessMat2D witnessMat2D_posDef 10 1 2 =
        lsBestRate witnessMat2D witnessMat2D_posDef 2 ∧
      lsBestRate witnessMat2D witnessMat2D_posDef 2 = 0 := by
  have htail : lsTailEig witnessMat2D witnessMat2D_posDef 2 = 1 :=
    (lsTailEig_of_le witnessMat2D witnessMat2D_posDef (by decide)).trans
      witnessMat2D_eigenvalues₀_one
  have hbest : lsBestRate witnessMat2D witnessMat2D_posDef 2 = 0 :=
    lsBestRate_of_le witnessMat2D witnessMat2D_posDef (by decide)
  have hrate : lsRate witnessMat2D witnessMat2D_posDef 10 1 2 = 0 :=
    (lsRate_eq_zero_iff_of_le witnessMat2D witnessMat2D_posDef 10 1 le_rfl).mpr rfl
  refine ⟨by norm_num, fun hmem ↦ ?_, hrate.trans hbest.symm, hbest⟩
  rw [mem_lsOptParamSet, htail] at hmem; norm_num at hmem

private lemma norm_sq_unitary_mulVec {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w)‖ ^ 2 = w ⬝ᵥ w := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.one_mulVec]

private lemma norm_sq_ntUpdate_quadCost_spectralTruncApprox {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) (q : ℕ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let z : Fin n → ℝ :=
      (star (hH.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (θ - θStar).ofLp
    ‖ntUpdate (quadCost H θStar fStar) (spectralTruncApprox H hH ρ q) η θ - θStar‖ ^ 2 =
      ∑ j : Fin n,
        (if (e.symm j : ℕ) < q then 1 - η else 1 - η * (hH.isHermitian.eigenvalues j / ρ)) ^ 2 *
          z j ^ 2 := by
  intro e z
  rw [ntUpdate_quadCost_sub (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian),
    one_sub_smul_spectralTruncApprox_inv_mul_self H hH hρ η q, Unitary.conjStarAlgAut_apply,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, norm_sq_unitary_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal, z, e]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Estimation-error optimality among rate-optimal parameter pairs: for every
`(ρ, η) ∈ lsOptParamSet H hH q` and every `θ`, `(lsRhoStar H hH q, 1)` minimizes the Euclidean
estimation error $\|\theta_{\rho,\eta}^{t+1} - \theta^*\|$. -/
theorem norm_ntUpdate_quadCost_lsRhoStar_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    {ρ η : ℝ} (hp : (ρ, η) ∈ lsOptParamSet H hH q) :
    ‖ntUpdate (quadCost H θStar fStar)
        (spectralTruncApprox H hH (lsRhoStar H hH q) q) 1 θ - θStar‖ ≤
      ‖ntUpdate (quadCost H θStar fStar) (spectralTruncApprox H hH ρ q) η θ - θStar‖ := by
  rw [mem_lsOptParamSet] at hp
  dsimp only at hp
  rcases hp with ⟨hmin_le, _, hη⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (lsMinEig_pos H hH) hmin_le
  have hρStar : 0 < lsRhoStar H hH q := lsRhoStar_pos H hH q
  have hden_ne := (add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)).ne'
  have hratio : η / ρ = (lsRhoStar H hH q)⁻¹ := by
    rw [hη, lsOptimalStep_def, lsRhoStar_def]; field_simp [hρ.ne', hden_ne]
  have hsq :
      ‖ntUpdate (quadCost H θStar fStar)
          (spectralTruncApprox H hH (lsRhoStar H hH q) q) 1 θ - θStar‖ ^ 2 ≤
        ‖ntUpdate (quadCost H θStar fStar)
          (spectralTruncApprox H hH ρ q) η θ - θStar‖ ^ 2 := by
    rw [norm_sq_ntUpdate_quadCost_spectralTruncApprox H hH hρStar 1 q θ θStar fStar,
      norm_sq_ntUpdate_quadCost_spectralTruncApprox H hH hρ η q θ θStar fStar]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : ((Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin n)))).symm j : ℕ) < q
    · simp only [hj, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      positivity
    · simp only [hj, ↓reduceIte]
      rw [show 1 - 1 * (hH.isHermitian.eigenvalues j / lsRhoStar H hH q) =
          1 - η * (hH.isHermitian.eigenvalues j / ρ) by
        rw [one_mul, div_eq_mul_inv, ← hratio]; ring]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end CentralizedLS

end Papers.arxiv_2202_05800
