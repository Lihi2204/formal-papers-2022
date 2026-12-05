module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, "Geometric ergodicity of
   Gibbs samplers for Bayesian error-in-variable regression", arXiv:2209.08301,
   https://arxiv.org/abs/2209.08301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2209_08301.GibbsKernel

import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Posterior Density Factorizations and Gibbs Invariance

Proves exact single-block density factorizations for Steps 1–3 of the general EIV regression
posterior `\eqref{eq:general_posterior}` and deduces stationary-distribution invariance
`(gibbsKernel P).Invariant (generalPosterior P)`.

## Main declarations

* `Papers.arxiv_2209_08301.invariant_updateCovKernel`,
  `Papers.arxiv_2209_08301.invariant_updateThetaBetaKernel`,
  `Papers.arxiv_2209_08301.invariant_updateAKernel`: invariance of `generalPosterior P` under
  each individual full-conditional Gibbs update step.
* `Papers.arxiv_2209_08301.invariant_gibbsKernel_generalPosterior`: invariance of `\Pi_n` under
  the 3-variable deterministic scan Gibbs kernel `gibbsKernel P`.

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2
(`\label{section:gibbs_sampler}`), equation `\eqref{eq:general_posterior}` and Steps 1–3.

## Formalization notes

None (all Step 2 coordinate conjugations match `Papers/arxiv_2209_08301/GibbsKernel.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_08301

variable {m n p q : ℕ}

private lemma toEuclideanLin_mul_vec {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_add_vec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
  have hh : M.IsHermitian := (Matrix.conjTranspose_eq_transpose_of_trivial M).trans hM
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hh
  exact (real_inner_comm _ _).trans (hsym v u)

private lemma inner_toEuclideanLin_transpose_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (a : EuclideanSpace ℝ ι) (r : EuclideanSpace ℝ κ) :
    ⟪Bᵀ.toEuclideanLin a, r⟫_ℝ = ⟪a, B.toEuclideanLin r⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma completed_square_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (b x : EuclideanSpace ℝ ι) :
    ⟪x - M⁻¹.toEuclideanLin b, M.toEuclideanLin (x - M⁻¹.toEuclideanLin b)⟫_ℝ =
      ⟪x, M.toEuclideanLin x⟫_ℝ - 2 * ⟪x, b⟫_ℝ + ⟪M⁻¹.toEuclideanLin b, b⟫_ℝ := by
  let _ : Invertible M := hM.isUnit.invertible
  set c := M⁻¹.toEuclideanLin b
  have hMc : M.toEuclideanLin c = b := by
    rw [← toEuclideanLin_mul_vec, Matrix.mul_inv_of_invertible, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hsym : ⟪c, M.toEuclideanLin x⟫_ℝ = ⟪x, M.toEuclideanLin c⟫_ℝ :=
    inner_toEuclideanLin_symm hM.isHermitian.isSymm c x
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, hMc]
  ring

private lemma quadForm_vec_reindexed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (e : α ≃ β) (M : Matrix β β ℝ) (w : β → ℝ) (y : EuclideanSpace ℝ α)
    (hy : w ∘ e = y.ofLp) :
    w ⬝ᵥ M *ᵥ w = ⟪y, (M.submatrix e e).toEuclideanLin y⟫_ℝ := by
  classical
  have hdot : w ⬝ᵥ M *ᵥ w = y.ofLp ⬝ᵥ (M.submatrix e e) *ᵥ y.ofLp := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, ← hy, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    exact (Equiv.sum_comp e fun v ↦ M (e u) v * w v).symm
  rw [hdot, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _

private def step1Marginal (P : GeneralEIVRegression m n p q)
    (x : EIVFirstCoord n p m q) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((step1Scale P x).det ^ (-((n : ℝ) + P.a₀) / 2) *
      ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
        multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
      Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
        ⟪WithLp.toLp 2 (x.1 i) - P.d i,
          (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (x.1 i) - P.d i)⟫_ℝ) *
      Real.exp (-(1 / 2 : ℝ) * ⟪x.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (x.2 - P.c₀)⟫_ℝ))

/-- Factor `generalUnnormalizedDensity P (x, Σ)` as `marg₁ x * π_n(Σ | x)`. -/
private theorem step1_density_factorization (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀)
    (x : EIVFirstCoord n p m q) (cov : SymMat m) :
    generalUnnormalizedDensity P (x, cov) =
      step1Marginal P x * inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) cov := by
  by_cases hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef
  · set S := step1Scale P x
    have hS : S.PosDef := posDef_step1Scale P hB₀ x
    have hc_gm : (0 : ℝ) < (2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
        multivariateGamma m (((n : ℝ) + P.a₀) / 2) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (multivariateGamma_pos (by linarith))
    have hm1_nn : 0 ≤ S.det ^ (-((n : ℝ) + P.a₀) / 2) *
        ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
          multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (x.1 i) - P.d i,
            (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (x.1 i) - P.d i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪x.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (x.2 - P.c₀)⟫_ℝ) := by
      have h1 := hS.det_pos.le
      have h2 := hc_gm.le
      positivity
    have hreal : generalUnnormalizedDensityReal P (x, cov) =
        (S.det ^ (-((n : ℝ) + P.a₀) / 2) *
          ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
            multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (x.1 i) - P.d i,
              (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (x.1 i) - P.d i)⟫_ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ⟪x.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (x.2 - P.c₀)⟫_ℝ)) *
          inverseWishartPDFReal ((n : ℝ) + P.a₀) S cov := by
      rw [generalUnnormalizedDensityReal_of_posDef P hcov, inverseWishartPDFReal_of_posDef _ _ hcov]
      have hS_det : S.det ^ (-((n : ℝ) + P.a₀) / 2) * S.det ^ (((n : ℝ) + P.a₀) / 2) = 1 := by
        rw [← Real.rpow_add hS.det_pos,
          show -((n : ℝ) + P.a₀) / 2 + ((n : ℝ) + P.a₀) / 2 = 0 by ring, Real.rpow_zero]
      have htr : -(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace +
          -(1 / 2 : ℝ) * ((generalResidual P x.1 x.2)ᵀ * generalResidual P x.1 x.2 *
            (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace =
          -(S * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace / 2 := by
        rw [Matrix.trace_mul_comm _ P.B₀]
        dsimp only [S]
        rw [step1Scale_def, add_comm _ P.B₀, Matrix.add_mul, Matrix.trace_add]
        ring
      have hexp : Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ((generalResidual P x.1 x.2)ᵀ * generalResidual P x.1 x.2 *
            (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) =
          Real.exp (-(S * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace / 2) := by
        rw [← Real.exp_add, htr]
      have hrpow : -(((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2) =
          -((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2 := by ring
      have hgm_ne' : multivariateGamma m (((n : ℝ) + P.a₀) / 2) ≠ 0 :=
        (multivariateGamma_pos (by linarith)).ne'
      rw [hrpow]
      have h1 : (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ((generalResidual P x.1 x.2)ᵀ * generalResidual P x.1 x.2 *
            (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) =
          (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(S * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace / 2) := by
        rw [mul_assoc, hexp]
      calc (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * ((generalResidual P x.1 x.2)ᵀ * generalResidual P x.1 x.2 *
              (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪WithLp.toLp 2 (x.1 i) - P.d i,
                (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (x.1 i) - P.d i)⟫_ℝ) *
            Real.exp (-(1 / 2 : ℝ) * ⟪x.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (x.2 - P.c₀)⟫_ℝ)
          = (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
              Real.exp (-(S * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace / 2) *
              Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
                ⟪WithLp.toLp 2 (x.1 i) - P.d i,
                  (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (x.1 i) - P.d i)⟫_ℝ) *
              Real.exp (-(1 / 2 : ℝ) * ⟪x.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (x.2 - P.c₀)⟫_ℝ) := by
            rw [h1]
        _ = (S.det ^ (-((n : ℝ) + P.a₀) / 2) * S.det ^ (((n : ℝ) + P.a₀) / 2)) *
              ((cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
                Real.exp (-(S * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace / 2) *
                Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, ⟪WithLp.toLp 2 (x.1 i) - P.d i,
                  (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (x.1 i) - P.d i)⟫_ℝ) *
                Real.exp (-(1 / 2 : ℝ) * ⟪x.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (x.2 - P.c₀)⟫_ℝ)) := by
            rw [hS_det, one_mul]
        _ = _ := by
            field_simp [hc_gm.ne', hgm_ne']
    rw [generalUnnormalizedDensity_def, hreal, ENNReal.ofReal_mul hm1_nn, step1Marginal,
      inverseWishartPDF_def]
  · rw [generalUnnormalizedDensity_def,
      generalUnnormalizedDensityReal_of_not_posDef P (z := (x, cov)) hcov,
      ENNReal.ofReal_zero, inverseWishartPDF_of_not_posDef _ _ hcov, mul_zero]

private lemma step2_trace_split (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) :
    ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
        (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace =
      (P.Rᵀ * P.R * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace -
        2 * ⟪θβ, WithLp.toLp 2 ((((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ (designMat P A)ᵀ) *ᵥ
          P.R.vec) ∘ vecStackEquiv m q p)⟫_ℝ +
        ⟪θβ, (step2Gram P A cov).toEuclideanLin θβ⟫_ℝ := by
  set X := designMat P A
  set W := stackThetaBeta θβ
  set S := (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹
  have hSsym : S.IsSymm := (selfAdjoint.isHermitian_coe cov).inv.isSymm
  have hres : generalResidual P A θβ = P.R - X * W := generalResidual_eq_sub_designMat P A θβ
  have hcross : (P.Rᵀ * (X * W) * S).trace = ((X * W)ᵀ * P.R * S).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSsym.eq, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hcross_inner : ((X * W)ᵀ * P.R * S).trace =
      ⟪θβ, WithLp.toLp 2 (((S ⊗ₖ Xᵀ) *ᵥ P.R.vec) ∘ vecStackEquiv m q p)⟫_ℝ := by
    have htr : ((X * W)ᵀ * P.R * S).trace = W.vec ⬝ᵥ ((S ⊗ₖ Xᵀ) *ᵥ P.R.vec) := by
      rw [Matrix.kronecker_mulVec_vec, hSsym.eq, Matrix.vec_dotProduct_vec, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [dotProduct]
    rw [← Equiv.sum_comp (vecStackEquiv m q p)
      (fun u ↦ W.vec u * ((S ⊗ₖ Xᵀ) *ᵥ P.R.vec) u)]
    have hW : ∀ u, W.vec (vecStackEquiv m q p u) = θβ u := fun u ↦
      congrFun (vec_stackThetaBeta_comp_vecStackEquiv θβ) u
    simp_rw [hW]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hquad_inner : ((X * W)ᵀ * (X * W) * S).trace =
      ⟪θβ, (step2Gram P A cov).toEuclideanLin θβ⟫_ℝ := by
    have htr : ((X * W)ᵀ * (X * W) * S).trace =
        W.vec ⬝ᵥ (S ⊗ₖ (Xᵀ * X)) *ᵥ W.vec := by
      rw [hSsym.vec_dotProduct_kronecker_mulVec_vec W (Xᵀ * X) W, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [htr, step2Gram_def]
    exact quadForm_vec_reindexed (vecStackEquiv m q p) (S ⊗ₖ (Xᵀ * X)) W.vec θβ
      (vec_stackThetaBeta_comp_vecStackEquiv θβ)
  have hexpand : ((P.R - X * W)ᵀ * (P.R - X * W) * S).trace =
      (P.Rᵀ * P.R * S).trace - (P.Rᵀ * (X * W) * S).trace -
        ((X * W)ᵀ * P.R * S).trace + ((X * W)ᵀ * (X * W) * S).trace := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [hres, hexpand, hcross, hcross_inner, hquad_inner]
  ring

private def step2Marginal (P : GeneralEIVRegression m n p q)
    (y : Matrix (Fin n) (Fin p) ℝ × SymMat m) : ℝ≥0∞ := by
  classical
  exact
    if (y.2 : Matrix (Fin m) (Fin m) ℝ).PosDef then
      ENNReal.ofReal
        ((y.2 : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (y.1 i) - P.d i,
              (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (y.1 i) - P.d i)⟫_ℝ) *
          ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
            (step2Cov P y.1 y.2).det ^ ((1 : ℝ) / 2)) *
          Real.exp (-(1 / 2 : ℝ) *
            ((P.Rᵀ * P.R * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
              ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ -
              ⟪step2Mean P y.1 y.2, step2Rhs P y.1 y.2⟫_ℝ)))
    else 0

/-- Factor `generalUnnormalizedDensity P ((A, θβ), Σ)` as `marg₂ (A, Σ) * π_n(θ, β | A, Σ)`. -/
private theorem step2_density_factorization (P : GeneralEIVRegression m n p q)
    (hC₀ : P.C₀.PosDef) (A : Matrix (Fin n) (Fin p) ℝ) (cov : SymMat m)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    generalUnnormalizedDensity P ((A, θβ), cov) =
      step2Marginal P (A, cov) *
        multivariateGaussianPDF (step2Mean P A cov) (step2Cov P A cov) θβ := by
  classical
  by_cases hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef
  · have hCn : (step2Cov P A cov).PosDef := posDef_step2Cov P hC₀ A hcov
    have hCn_inv : (step2Gram P A cov + P.C₀⁻¹).PosDef :=
      hC₀.inv.posSemidef_add (posSemidef_step2Gram P A hcov)
    have hCn_inv_eq : (step2Cov P A cov)⁻¹ = step2Gram P A cov + P.C₀⁻¹ :=
      Matrix.nonsing_inv_nonsing_inv _ hCn_inv.det_pos.ne'.isUnit
    have hsym_C₀ : ⟪θβ, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ = ⟪P.c₀, P.C₀⁻¹.toEuclideanLin θβ⟫_ℝ :=
      inner_toEuclideanLin_symm hC₀.inv.isHermitian.isSymm θβ P.c₀
    have hquad_C₀ : ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ =
        ⟪θβ, P.C₀⁻¹.toEuclideanLin θβ⟫_ℝ - 2 * ⟪θβ, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ +
          ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym_C₀]
      ring
    have hquad_Cn :
        ⟪θβ - step2Mean P A cov, (step2Cov P A cov)⁻¹.toEuclideanLin (θβ - step2Mean P A cov)⟫_ℝ =
          ⟪θβ, (step2Gram P A cov + P.C₀⁻¹).toEuclideanLin θβ⟫_ℝ -
            2 * ⟪θβ, step2Rhs P A cov⟫_ℝ + ⟪step2Mean P A cov, step2Rhs P A cov⟫_ℝ := by
      have hc := completed_square_quadForm hCn_inv (step2Rhs P A cov) θβ
      rw [← step2Cov_def, ← step2Mean_def] at hc
      rw [hCn_inv_eq]
      exact hc
    have hquad_eq :
        ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
            (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
          ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ =
        ⟪θβ - step2Mean P A cov, (step2Cov P A cov)⁻¹.toEuclideanLin (θβ - step2Mean P A cov)⟫_ℝ +
          ((P.Rᵀ * P.R * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
            ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ -
            ⟪step2Mean P A cov, step2Rhs P A cov⟫_ℝ) := by
      rw [step2_trace_split P A θβ cov, hquad_C₀, hquad_Cn, toEuclideanLin_add_vec,
        inner_add_right, step2Rhs_def, inner_add_right]
      ring
    have hpi_det :
        ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
          (step2Cov P A cov).det ^ ((1 : ℝ) / 2)) *
        ((2 * π) ^ (-(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
          (step2Cov P A cov).det ^ (-(1 : ℝ) / 2)) = 1 := by
      have h1 : (2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
          (2 * π) ^ (-(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity),
          show (Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2 +
            -(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h2 : (step2Cov P A cov).det ^ ((1 : ℝ) / 2) *
          (step2Cov P A cov).det ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hCn.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      calc ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
            (step2Cov P A cov).det ^ ((1 : ℝ) / 2)) *
            ((2 * π) ^ (-(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
              (step2Cov P A cov).det ^ (-(1 : ℝ) / 2))
          = ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
              (2 * π) ^ (-(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2)) *
            ((step2Cov P A cov).det ^ ((1 : ℝ) / 2) *
              (step2Cov P A cov).det ^ (-(1 : ℝ) / 2)) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    have hm2_nn : 0 ≤
        ((cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (A i) - P.d i,
              (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
          ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
            (step2Cov P A cov).det ^ ((1 : ℝ) / 2)) *
          Real.exp (-(1 / 2 : ℝ) *
            ((P.Rᵀ * P.R * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
              ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ -
              ⟪step2Mean P A cov, step2Rhs P A cov⟫_ℝ))) := by
      have h1 := Real.rpow_nonneg hcov.det_pos.le (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2)
      have h2 := Real.rpow_nonneg hCn.det_pos.le ((1 : ℝ) / 2)
      positivity
    rw [generalUnnormalizedDensity_def, generalUnnormalizedDensityReal_of_posDef P hcov,
      multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
    dsimp only [step2Marginal]
    rw [ite_eq_left hcov, ← ENNReal.ofReal_mul hm2_nn]
    congr 1
    have hexp_lik_θβ :
        Real.exp (-(1 / 2 : ℝ) * ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
          (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
        Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ) =
        Real.exp (-⟪θβ - step2Mean P A cov,
          (step2Cov P A cov)⁻¹.toEuclideanLin (θβ - step2Mean P A cov)⟫_ℝ / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          ((P.Rᵀ * P.R * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
            ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ -
            ⟪step2Mean P A cov, step2Rhs P A cov⟫_ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have h := congrArg (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) hquad_eq
      linarith
    calc (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
            (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (A i) - P.d i,
              (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ)
        = (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪WithLp.toLp 2 (A i) - P.d i,
                (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
            (Real.exp (-(1 / 2 : ℝ) * ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
              (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
            Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ)) := by ring
      _ = (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪WithLp.toLp 2 (A i) - P.d i,
                (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
            1 *
            (Real.exp (-⟪θβ - step2Mean P A cov,
              (step2Cov P A cov)⁻¹.toEuclideanLin (θβ - step2Mean P A cov)⟫_ℝ / 2) *
            Real.exp (-(1 / 2 : ℝ) *
              ((P.Rᵀ * P.R * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
                ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ -
                ⟪step2Mean P A cov, step2Rhs P A cov⟫_ℝ))) := by
          rw [hexp_lik_θβ, mul_one]
      _ = (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪WithLp.toLp 2 (A i) - P.d i,
                (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
            (((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
              (step2Cov P A cov).det ^ ((1 : ℝ) / 2)) *
            ((2 * π) ^ (-(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
              (step2Cov P A cov).det ^ (-(1 : ℝ) / 2))) *
            (Real.exp (-⟪θβ - step2Mean P A cov,
              (step2Cov P A cov)⁻¹.toEuclideanLin (θβ - step2Mean P A cov)⟫_ℝ / 2) *
            Real.exp (-(1 / 2 : ℝ) *
              ((P.Rᵀ * P.R * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
                ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ -
                ⟪step2Mean P A cov, step2Rhs P A cov⟫_ℝ))) := by
          rw [hpi_det]
      _ = _ := by ring
  · dsimp only [step2Marginal]
    rw [ite_eq_right hcov, zero_mul, generalUnnormalizedDensity_def,
      generalUnnormalizedDensityReal_of_not_posDef P (z := ((A, θβ), cov)) hcov,
      ENNReal.ofReal_zero]

private lemma step3_row_quad_split (P : GeneralEIVRegression m n p q) (hD : ∀ i, (P.D i).PosDef)
    (A : Matrix (Fin n) (Fin p) ℝ) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    {cov : SymMat m} (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) (i : Fin n) :
    let r := WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i)
    let a := extractRow A i
    let S := (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹
    (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - (extractBeta θβ)ᵀ *ᵥ A i) ⬝ᵥ
        (S *ᵥ (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - (extractBeta θβ)ᵀ *ᵥ A i)) +
      ⟪a - P.d i, (P.D i)⁻¹.toEuclideanLin (a - P.d i)⟫_ℝ =
      ⟪a - step3Mean P θβ cov i, (step3Cov P θβ cov i)⁻¹.toEuclideanLin
          (a - step3Mean P θβ cov i)⟫_ℝ +
        (⟪r, S.toEuclideanLin r⟫_ℝ + ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ -
          ⟪step3Mean P θβ cov i, step3Rhs P θβ cov i⟫_ℝ) := by
  intro r a S
  set B := extractBeta θβ
  have hSsym : S.IsSymm := (selfAdjoint.isHermitian_coe cov).inv.isSymm
  have hDni_inv : (B * S * Bᵀ + (P.D i)⁻¹).PosDef := by
    have hq : (B * S * Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hcov.inv.posSemidef.mul_mul_conjTranspose_same B
    exact (hD i).inv.posSemidef_add hq
  have hDni_eq : (step3Cov P θβ cov i)⁻¹ = B * S * Bᵀ + (P.D i)⁻¹ :=
    Matrix.nonsing_inv_nonsing_inv _ hDni_inv.det_pos.ne'.isUnit
  have hlik : (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - Bᵀ *ᵥ A i) ⬝ᵥ
        (S *ᵥ (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - Bᵀ *ᵥ A i)) =
      ⟪r - Bᵀ.toEuclideanLin a, S.toEuclideanLin (r - Bᵀ.toEuclideanLin a)⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha_eq : a.ofLp = A i := rfl
    simp [r, a, ha_eq, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, mul_comm]
  have hS_adj : ⟪Bᵀ.toEuclideanLin a, S.toEuclideanLin r⟫_ℝ = ⟪a, (B * S).toEuclideanLin r⟫_ℝ := by
    rw [inner_toEuclideanLin_transpose_left, ← toEuclideanLin_mul_vec]
  have hS_adj2 : ⟪r, S.toEuclideanLin (Bᵀ.toEuclideanLin a)⟫_ℝ =
      ⟪a, (B * S).toEuclideanLin r⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hSsym r (Bᵀ.toEuclideanLin a), hS_adj]
  have hBSB : ⟪Bᵀ.toEuclideanLin a, S.toEuclideanLin (Bᵀ.toEuclideanLin a)⟫_ℝ =
      ⟪a, (B * S * Bᵀ).toEuclideanLin a⟫_ℝ := by
    rw [inner_toEuclideanLin_transpose_left, ← toEuclideanLin_mul_vec, ← toEuclideanLin_mul_vec]
  have hlik_exp : ⟪r - Bᵀ.toEuclideanLin a, S.toEuclideanLin (r - Bᵀ.toEuclideanLin a)⟫_ℝ =
      ⟪r, S.toEuclideanLin r⟫_ℝ - 2 * ⟪a, (B * S).toEuclideanLin r⟫_ℝ +
        ⟪a, (B * S * Bᵀ).toEuclideanLin a⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hS_adj, hS_adj2, hBSB]
    ring
  have hsym_D : ⟪a, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ =
      ⟪P.d i, (P.D i)⁻¹.toEuclideanLin a⟫_ℝ :=
    inner_toEuclideanLin_symm (hD i).inv.isHermitian.isSymm a (P.d i)
  have hD_exp : ⟪a - P.d i, (P.D i)⁻¹.toEuclideanLin (a - P.d i)⟫_ℝ =
      ⟪a, (P.D i)⁻¹.toEuclideanLin a⟫_ℝ - 2 * ⟪a, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ +
        ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym_D]
    ring
  have hDn_exp :
      ⟪a - step3Mean P θβ cov i, (step3Cov P θβ cov i)⁻¹.toEuclideanLin
        (a - step3Mean P θβ cov i)⟫_ℝ =
      ⟪a, (B * S * Bᵀ + (P.D i)⁻¹).toEuclideanLin a⟫_ℝ - 2 * ⟪a, step3Rhs P θβ cov i⟫_ℝ +
        ⟪step3Mean P θβ cov i, step3Rhs P θβ cov i⟫_ℝ := by
    have hc := completed_square_quadForm hDni_inv (step3Rhs P θβ cov i) a
    rw [← step3Cov_def, ← step3Mean_def] at hc
    rw [hDni_eq]
    exact hc
  rw [hlik, hlik_exp, hD_exp, hDn_exp, toEuclideanLin_add_vec, inner_add_right,
    step3Rhs_def, inner_add_right]
  ring

private def step3Marginal (P : GeneralEIVRegression m n p q)
    (y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m) : ℝ≥0∞ := by
  classical
  exact
    if (y.2 : Matrix (Fin m) (Fin m) ℝ).PosDef then
      ENNReal.ofReal
        ((y.2 : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ⟪y.1 - P.c₀, P.C₀⁻¹.toEuclideanLin (y.1 - P.c₀)⟫_ℝ) *
          ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) *
            ∏ i : Fin n, (step3Cov P y.1 y.2 i).det ^ ((1 : ℝ) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            (⟪WithLp.toLp 2 (P.R i - (extractTheta y.1)ᵀ *ᵥ P.M i),
                (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin
                  (WithLp.toLp 2 (P.R i - (extractTheta y.1)ᵀ *ᵥ P.M i))⟫_ℝ +
              ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ -
              ⟪step3Mean P y.1 y.2 i, step3Rhs P y.1 y.2 i⟫_ℝ)))
    else 0

/-- Factor `generalUnnormalizedDensity P ((A, θβ), Σ)` as `marg₃ (θβ, Σ) * π_n(A | θβ, Σ)`. -/
private theorem step3_density_factorization (P : GeneralEIVRegression m n p q)
    (hD : ∀ i, (P.D i).PosDef) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    generalUnnormalizedDensity P ((A, θβ), cov) =
      step3Marginal P (θβ, cov) * ∏ i : Fin n, multivariateGaussianPDF (step3Mean P θβ cov i)
        (step3Cov P θβ cov i) (extractRow A i) := by
  classical
  by_cases hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef
  · have hDni : ∀ i : Fin n, (step3Cov P θβ cov i).PosDef := fun i ↦
      posDef_step3Cov P hD θβ hcov i
    have hlik_A_eq :
        ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
          (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace +
        ∑ i : Fin n, ⟪extractRow A i - P.d i, (P.D i)⁻¹.toEuclideanLin (extractRow A i - P.d i)⟫_ℝ =
        ∑ i : Fin n, ⟪extractRow A i - step3Mean P θβ cov i,
          (step3Cov P θβ cov i)⁻¹.toEuclideanLin (extractRow A i - step3Mean P θβ cov i)⟫_ℝ +
        ∑ i : Fin n,
          (⟪WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i),
              (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin
                (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i))⟫_ℝ +
            ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ -
            ⟪step3Mean P θβ cov i, step3Rhs P θβ cov i⟫_ℝ) := by
      rw [← sum_residual_quadForm_eq_trace P A θβ cov, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact step3_row_quad_split P hD A θβ hcov i
    have hpi_det :
        ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) *
          ∏ i : Fin n, (step3Cov P θβ cov i).det ^ ((1 : ℝ) / 2)) *
        (((2 * π) ^ (-(p : ℝ) / 2)) ^ n *
          ∏ i : Fin n, (step3Cov P θβ cov i).det ^ (-(1 : ℝ) / 2)) = 1 := by
      have h1 : (2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ((2 * π) ^ (-(p : ℝ) / 2)) ^ n = 1 := by
        rw [← Real.rpow_natCast ((2 * π) ^ (-(p : ℝ) / 2)) n,
          ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
          show (n : ℝ) * (p : ℝ) / 2 + -(p : ℝ) / 2 * (n : ℝ) = 0 by ring, Real.rpow_zero]
      have h2 : (∏ i : Fin n, (step3Cov P θβ cov i).det ^ ((1 : ℝ) / 2)) *
          (∏ i : Fin n, (step3Cov P θβ cov i).det ^ (-(1 : ℝ) / 2)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [← Real.rpow_add (hDni i).det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      calc ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) *
            ∏ i : Fin n, (step3Cov P θβ cov i).det ^ ((1 : ℝ) / 2)) *
            (((2 * π) ^ (-(p : ℝ) / 2)) ^ n *
              ∏ i : Fin n, (step3Cov P θβ cov i).det ^ (-(1 : ℝ) / 2))
          = ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ((2 * π) ^ (-(p : ℝ) / 2)) ^ n) *
            ((∏ i : Fin n, (step3Cov P θβ cov i).det ^ ((1 : ℝ) / 2)) *
              (∏ i : Fin n, (step3Cov P θβ cov i).det ^ (-(1 : ℝ) / 2))) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    have hprod_real :
        ∏ i : Fin n, multivariateGaussianPDFReal (step3Mean P θβ cov i)
          (step3Cov P θβ cov i) (extractRow A i) =
        (((2 * π) ^ (-(p : ℝ) / 2)) ^ n *
          ∏ i : Fin n, (step3Cov P θβ cov i).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪extractRow A i - step3Mean P θβ cov i,
            (step3Cov P θβ cov i)⁻¹.toEuclideanLin (extractRow A i - step3Mean P θβ cov i)⟫_ℝ) := by
      simp_rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hm3_nn : 0 ≤
        ((cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ) *
          ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) *
            ∏ i : Fin n, (step3Cov P θβ cov i).det ^ ((1 : ℝ) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            (⟪WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i),
                (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin
                  (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i))⟫_ℝ +
              ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ -
              ⟪step3Mean P θβ cov i, step3Rhs P θβ cov i⟫_ℝ))) := by
      have h1 := Real.rpow_nonneg hcov.det_pos.le (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2)
      have h2 : 0 ≤ ∏ i : Fin n, (step3Cov P θβ cov i).det ^ ((1 : ℝ) / 2) :=
        Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hDni i).det_pos.le _
      positivity
    have hprod_ofReal :
        ENNReal.ofReal (∏ i : Fin n, multivariateGaussianPDFReal (step3Mean P θβ cov i)
          (step3Cov P θβ cov i) (extractRow A i)) =
        ∏ i : Fin n, multivariateGaussianPDF (step3Mean P θβ cov i)
          (step3Cov P θβ cov i) (extractRow A i) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ multivariateGaussianPDFReal_nonneg _ _ _]
      simp_rw [multivariateGaussianPDF_def]
    rw [generalUnnormalizedDensity_def, generalUnnormalizedDensityReal_of_posDef P hcov,
      ← hprod_ofReal]
    dsimp only [step3Marginal]
    rw [ite_eq_left hcov, ← ENNReal.ofReal_mul hm3_nn]
    congr 1
    rw [hprod_real]
    have hexp_likA :
        Real.exp (-(1 / 2 : ℝ) * ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
          (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.d i,
            (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) =
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪extractRow A i - step3Mean P θβ cov i,
            (step3Cov P θβ cov i)⁻¹.toEuclideanLin (extractRow A i - step3Mean P θβ cov i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          (⟪WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i),
              (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin
                (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i))⟫_ℝ +
            ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ -
            ⟪step3Mean P θβ cov i, step3Rhs P θβ cov i⟫_ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hA : ∀ i : Fin n, WithLp.toLp 2 (A i) = extractRow A i := fun _ ↦ rfl
      simp_rw [hA]
      rw [← mul_add, ← mul_add, hlik_A_eq]
    calc (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) * ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
            (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (A i) - P.d i,
              (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ)
        = (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ) *
            (Real.exp (-(1 / 2 : ℝ) * ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
              (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪WithLp.toLp 2 (A i) - P.d i,
                (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ)) := by ring
      _ = (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ) *
            1 *
            (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪extractRow A i - step3Mean P θβ cov i,
                (step3Cov P θβ cov i)⁻¹.toEuclideanLin
                  (extractRow A i - step3Mean P θβ cov i)⟫_ℝ) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              (⟪WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i),
                  (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin
                    (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i))⟫_ℝ +
                ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ -
                ⟪step3Mean P θβ cov i, step3Rhs P θβ cov i⟫_ℝ))) := by
          rw [hexp_likA, mul_one]
      _ = (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ) *
            (((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) *
              ∏ i : Fin n, (step3Cov P θβ cov i).det ^ ((1 : ℝ) / 2)) *
            (((2 * π) ^ (-(p : ℝ) / 2)) ^ n *
              ∏ i : Fin n, (step3Cov P θβ cov i).det ^ (-(1 : ℝ) / 2))) *
            (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪extractRow A i - step3Mean P θβ cov i,
                (step3Cov P θβ cov i)⁻¹.toEuclideanLin
                  (extractRow A i - step3Mean P θβ cov i)⟫_ℝ) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              (⟪WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i),
                  (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin
                    (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i))⟫_ℝ +
                ⟪P.d i, (P.D i)⁻¹.toEuclideanLin (P.d i)⟫_ℝ -
                ⟪step3Mean P θβ cov i, step3Rhs P θβ cov i⟫_ℝ))) := by
          rw [hpi_det]
      _ = _ := by ring
  · dsimp only [step3Marginal]
    rw [ite_eq_right hcov, zero_mul, generalUnnormalizedDensity_def,
      generalUnnormalizedDensityReal_of_not_posDef P (z := ((A, θβ), cov)) hcov,
      ENNReal.ofReal_zero]

/-- Abstract invariance of a single-block Gibbs update kernel with respect to any weighted measure
whose density factors into a first-block weight and the conditional kernel's density. -/
private theorem invariant_blockGibbsKernel {γ α β : Type*} [MeasurableSpace γ]
    [MeasurableSpace α] [MeasurableSpace β] (e : γ ≃ᵐ α × β)
    {μγ : Measure γ} {μα : Measure α} {μβ : Measure β} [SFinite μβ]
    (he : MeasurePreserving e μγ (μα.prod μβ))
    {ρ : γ → ℝ≥0∞} (hρ : Measurable ρ)
    (marg : α → ℝ≥0∞) (q : α → β → ℝ≥0∞) (hq : ∀ a, Measurable (q a))
    (cond : Kernel α β) [IsMarkovKernel cond]
    (hfactor : ∀ a b, ρ (e.symm (a, b)) = marg a * q a b)
    (hcond : ∀ a, marg a ≠ 0 → cond a = μβ.withDensity (q a)) :
    let κ : Kernel γ γ :=
      ((Kernel.id ×ₖ cond).comap (fun z ↦ (e z).1) (measurable_fst.comp e.measurable)).map e.symm
    κ.Invariant (μγ.withDensity ρ) := by
  intro κ
  rw [Kernel.Invariant]
  ext s hs
  have hs_pre : MeasurableSet (e.symm ⁻¹' s) := e.symm.measurable hs
  have hK_eq : ∀ z : γ, κ z s =
      ∫⁻ b', s.indicator 1 (e.symm ((e z).1, b')) ∂(cond (e z).1) := fun z ↦ by
    dsimp only [κ]
    rw [Kernel.map_apply' _ e.symm.measurable _ hs, Kernel.comap_apply,
      Kernel.id_prod_apply' _ _ hs_pre, ← lintegral_indicator_one (measurable_prodMk_left hs_pre)]
    rfl
  have hlhs_prod : ((μγ.withDensity ρ).bind κ) s =
      ∫⁻ w : α × β, κ (e.symm w) s * ρ (e.symm w) ∂(μα.prod μβ) := by
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_withDensity_eq_lintegral_mul _ hρ (Kernel.measurable_coe _ hs)]
    dsimp only [Pi.mul_apply]
    have hcomp := (he.symm e).lintegral_comp
      (f := fun z ↦ ρ z * κ z s) (hρ.mul (Kernel.measurable_coe _ hs))
    rw [← hcomp]
    refine lintegral_congr fun w ↦ mul_comm _ _
  have hrhs_prod : (μγ.withDensity ρ) s =
      ∫⁻ w : α × β, s.indicator 1 (e.symm w) * ρ (e.symm w) ∂(μα.prod μβ) := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    have hcomp := (he.symm e).lintegral_comp (f := s.indicator ρ) (hρ.indicator hs)
    rw [← hcomp]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : e.symm w ∈ s <;> simp [hw]
  have hlhs_meas : Measurable fun w : α × β ↦ κ (e.symm w) s * ρ (e.symm w) :=
    ((Kernel.measurable_coe _ hs).comp e.symm.measurable).mul (hρ.comp e.symm.measurable)
  have hrhs_meas : Measurable fun w : α × β ↦ s.indicator 1 (e.symm w) * ρ (e.symm w) :=
    ((measurable_const.indicator hs).comp e.symm.measurable).mul (hρ.comp e.symm.measurable)
  rw [hlhs_prod, hrhs_prod,
    lintegral_prod (fun w : α × β ↦ κ (e.symm w) s * ρ (e.symm w)) hlhs_meas.aemeasurable,
    lintegral_prod (fun w : α × β ↦ s.indicator 1 (e.symm w) * ρ (e.symm w))
      hrhs_meas.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have hK_a : ∀ b : β, κ (e.symm (a, b)) s =
      ∫⁻ b', s.indicator 1 (e.symm (a, b')) ∂(cond a) := fun b ↦ by
    simpa only [e.apply_symm_apply] using hK_eq (e.symm (a, b))
  simp_rw [hK_a]
  have hρa : Measurable fun b : β ↦ ρ (e.symm (a, b)) :=
    hρ.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_const_mul _ hρa]
  by_cases ha : marg a = 0
  · have hzero : ∀ b : β, ρ (e.symm (a, b)) = 0 := fun b ↦ by rw [hfactor a b, ha, zero_mul]
    simp only [hzero, mul_zero, lintegral_zero]
  · have hca := hcond a ha
    have hq_int : ∫⁻ b, q a b ∂μβ = 1 := by
      have hu : (cond a) Set.univ = 1 := measure_univ
      rwa [hca, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    have hr_int : ∫⁻ b, ρ (e.symm (a, b)) ∂μβ = marg a := by
      simp_rw [hfactor a]
      rw [lintegral_const_mul _ (hq a), hq_int, mul_one]
    have h_ind_meas : Measurable fun b' : β ↦ s.indicator 1 (e.symm (a, b')) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
        (e.symm.measurable.comp ((measurable_const (a := a)).prodMk measurable_id))
    have hK_int : (∫⁻ b', s.indicator 1 (e.symm (a, b')) ∂(cond a)) =
        ∫⁻ b', s.indicator 1 (e.symm (a, b')) * q a b' ∂μβ := by
      rw [hca, lintegral_withDensity_eq_lintegral_mul _ (hq a) h_ind_meas]
      dsimp only [Pi.mul_apply]
      refine lintegral_congr fun b' ↦ mul_comm _ _
    have hka_meas : Measurable fun b' : β ↦ s.indicator 1 (e.symm (a, b')) * q a b' :=
      h_ind_meas.mul (hq a)
    rw [hr_int, hK_int, ← lintegral_mul_const _ hka_meas]
    refine lintegral_congr fun b' ↦ ?_
    rw [hfactor a b']
    ring

/-- Step 1 kernel leaves `generalPosterior P` invariant. -/
theorem invariant_updateCovKernel (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    (updateCovKernel P).Invariant (generalPosterior P) := by
  have := isMarkovKernel_step1Kernel P hB₀ ha₀
  have hinv := invariant_blockGibbsKernel (MeasurableEquiv.refl (EIVSpace n p m q))
    (MeasurePreserving.id (generalRefMeasure m n p q))
    ((measurable_generalUnnormalizedDensity P).const_mul (generalNormalizingConst P)⁻¹)
    (fun x ↦ (generalNormalizingConst P)⁻¹ * step1Marginal P x)
    (fun x cov ↦ inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) cov)
    (fun _ ↦ measurable_inverseWishartPDF _ _) (step1Kernel P)
    (fun x cov ↦ by
      simp only [MeasurableEquiv.symm_refl, MeasurableEquiv.refl_apply,
        step1_density_factorization P hB₀ ha₀ x cov]
      ring)
    (fun x _ ↦ step1Kernel_eq_withDensity P hB₀ ha₀ x)
  have hkeq :
      (((Kernel.id ×ₖ step1Kernel P).comap (fun z : EIVSpace n p m q ↦
          (MeasurableEquiv.refl (EIVSpace n p m q) z).1)
        (measurable_fst.comp (MeasurableEquiv.refl _).measurable)).map
        (MeasurableEquiv.refl (EIVSpace n p m q)).symm) = updateCovKernel P := by
    rw [MeasurableEquiv.symm_refl]
    exact Kernel.map_id _
  rwa [hkeq] at hinv

/-- Step 2 kernel leaves `generalPosterior P` invariant. -/
theorem invariant_updateThetaBetaKernel (P : GeneralEIVRegression m n p q)
    (hC₀ : P.C₀.PosDef) :
    (updateThetaBetaKernel P).Invariant (generalPosterior P) := by
  classical
  exact invariant_blockGibbsKernel (swapThetaBetaEquiv n p m q)
    (measurePreserving_swapThetaBetaEquiv n p m q)
    ((measurable_generalUnnormalizedDensity P).const_mul (generalNormalizingConst P)⁻¹)
    (fun y ↦ (generalNormalizingConst P)⁻¹ * step2Marginal P y)
    (fun y θβ ↦ multivariateGaussianPDF (step2Mean P y.1 y.2) (step2Cov P y.1 y.2) θβ)
    (fun _ ↦ measurable_multivariateGaussianPDF _ _) (step2Kernel P)
    (fun y θβ ↦ by
      simp only [swapThetaBetaEquiv_symm_apply, step2_density_factorization P hC₀ y.1 y.2 θβ]
      ring)
    (fun y hy ↦ by
      have hne : step2Marginal P y ≠ 0 := right_ne_zero_of_mul hy
      have hcov : (y.2 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
        by_contra hc
        exact hne (by dsimp only [step2Marginal]; rw [ite_eq_right hc])
      rw [step2Kernel_apply,
        multivariateGaussian_eq_withDensity (posDef_step2Cov P hC₀ y.1 hcov) _])

/-- Step 3 kernel leaves `generalPosterior P` invariant. -/
theorem invariant_updateAKernel (P : GeneralEIVRegression m n p q)
    (hD : ∀ i, (P.D i).PosDef) :
    (updateAKernel P).Invariant (generalPosterior P) := by
  classical
  exact invariant_blockGibbsKernel (swapAEquiv n p m q)
    (measurePreserving_swapAEquiv n p m q)
    ((measurable_generalUnnormalizedDensity P).const_mul (generalNormalizingConst P)⁻¹)
    (fun y ↦ (generalNormalizingConst P)⁻¹ * step3Marginal P y)
    (fun y A ↦ ∏ i : Fin n, multivariateGaussianPDF (step3Mean P y.1 y.2 i)
      (step3Cov P y.1 y.2 i) (extractRow A i))
    (fun _ ↦ Finset.measurable_prod _ fun i _ ↦ (measurable_multivariateGaussianPDF _ _).comp
      ((measurable_pi_apply i).comp (rowsEquiv n p).symm.measurable))
    (step3Kernel P)
    (fun y A ↦ by
      simp only [swapAEquiv_symm_apply, step3_density_factorization P hD y.1 y.2 A]
      ring)
    (fun y hy ↦ by
      have hne : step3Marginal P y ≠ 0 := right_ne_zero_of_mul hy
      have hcov : (y.2 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
        by_contra hc
        exact hne (by dsimp only [step3Marginal]; rw [ite_eq_right hc])
      exact step3Kernel_eq_withDensity P hD y.1 hcov)

/-- The 3-variable deterministic scan Gibbs sampler leaves `generalPosterior P` (`\Pi_n`)
invariant. -/
theorem invariant_gibbsKernel_generalPosterior (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    (gibbsKernel P).Invariant (generalPosterior P) := by
  have := isMarkovKernel_updateCovKernel P hB₀ ha₀
  rw [gibbsKernel_eq_comp]
  exact ((invariant_updateAKernel P hD).comp (invariant_updateThetaBetaKernel P hC₀)).comp
    (invariant_updateCovKernel P hB₀ ha₀)

end Papers.arxiv_2209_08301
