module

/- Source paper attribution (adapted work):
   Adapted from: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   "A Bayesian Approach to CT Reconstruction with Uncertain Geometry",
   arXiv:2203.01045 (v1), https://arxiv.org/abs/2203.01045.
   Copyright (c) 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Stochastic Regularized Least-Squares Sampling and FISTA Reconstruction

This module formalizes the randomize-then-optimize (RTO) conditional reconstruction problems and
truncated Fast Iterative Shrinkage-Thresholding Algorithm (FISTA) schemes from `arXiv:2203.01045v1`
(Sections 3.2, 4.1, and 4.2).

Given a discretized forward operator `M : Matrix (Fin m) (Fin n) ℝ` (representing `A_c`), a
symmetric positive-definite prior covariance matrix `S_x : Matrix (Fin n) (Fin n) ℝ` (representing
`Σ_x`), a measured sinogram `b : EuclideanSpace ℝ (Fin m)`, positive precision hyperparameters
`lam, δ > 0`, and independent standard Gaussian perturbations `ξ_m` and `ξ_n`, we establish:

1. **Unconstrained RTO and Bardsley's exact conditional Gaussian law**: closed-form normal-equation
   minimizer `rtoSol`, exact quadratic excess identity for `rtoObj`, global uniqueness, and exact
   equality between the pushforward law of `rtoSol` under product standard Gaussian noise and the
   conditional Gaussian posterior `N((λ Mᵀ M + δ Σ_x⁻¹)⁻¹ λ Mᵀ b, (λ Mᵀ M + δ Σ_x⁻¹)⁻¹)`.
2. **Nonnegativity-constrained RTO and interior/boundary mixture geometry**: existence, uniqueness,
   variational inequality, and coordinatewise Karush–Kuhn–Tucker complementarity for `nonnegRtoSol`
   on `{x | ∀ i, 0 ≤ x i}`, global Lipschitz continuity and measurability in `(ξ_m, ξ_n)`, and
   exact probability-mass transport showing agreement with the unconstrained Gaussian law on the
   open positive orthant and concentration of transported exterior mass on the orthant boundary.
3. **Accelerated proximal-gradient (FISTA) approximation**: warm-started unconstrained and
   nonnegativity-constrained FISTA trajectories `rtoFistaIter` and `nonnegRtoFistaIter` with
   explicit `O(1 / (k + 2)^2)` objective suboptimality bounds, `O(1 / (k + 2))` Euclidean iterate
   error bounds, and asymptotic convergence to `rtoSol` and `nonnegRtoSol`.

## Main declarations

* `ProbabilityTheory.BayesianCT.rtoPrecision`, `ProbabilityTheory.BayesianCT.rtoObj`,
  `ProbabilityTheory.BayesianCT.rtoGrad`, `ProbabilityTheory.BayesianCT.rtoSol`:
  conditional precision matrix, RTO objective, Fréchet gradient, and normal-equation solution.
* `ProbabilityTheory.BayesianCT.rtoObj_sub_rtoObj_rtoSol`,
  `ProbabilityTheory.BayesianCT.map_rtoSol_prod_stdGaussian`,
  `ProbabilityTheory.BayesianCT.hasLaw_rtoSol`:
  exact quadratic excess identity and Bardsley's randomize-then-optimize Gaussian posterior law.
* `ProbabilityTheory.BayesianCT.existsUnique_nonneg_rtoObj_min`,
  `ProbabilityTheory.BayesianCT.nonnegRtoSol`, `ProbabilityTheory.BayesianCT.nonnegRtoMeasure`,
  `ProbabilityTheory.BayesianCT.eq_nonnegRtoSol_iff_kkt`,
  `ProbabilityTheory.BayesianCT.lipschitzWith_nonnegRtoSol`,
  `ProbabilityTheory.BayesianCT.multivariateGaussian_le_nonnegRtoMeasure_of_subset_posOrthant`,
  `ProbabilityTheory.BayesianCT.nonnegRtoMeasure_orthantBoundary_eq`:
  nonnegativity-constrained RTO minimizer, KKT complementarity, Lipschitz noise stability, and
  interior/boundary probability-transport geometry.
* `ProbabilityTheory.BayesianCT.rtoGradLip`, `ProbabilityTheory.BayesianCT.rtoFistaIter`,
  `ProbabilityTheory.BayesianCT.nonnegRtoFistaIter`,
  `ProbabilityTheory.BayesianCT.rtoObj_rtoFistaIter_succ_sub_le`,
  `ProbabilityTheory.BayesianCT.rtoObj_nonnegRtoFistaIter_succ_sub_le`,
  `ProbabilityTheory.BayesianCT.tendsto_rtoFistaIter`,
  `ProbabilityTheory.BayesianCT.tendsto_nonnegRtoFistaIter`:
  warm-started FISTA trajectories, suboptimality and iterate rates, and asymptotic convergence.

## Source correspondence

Read against `main.tex` (`arXiv:2203.01045v1`):

* Section 4.1, ,  (lines 154–164):
  `rtoPrecision`, `rtoObj`, `rtoGrad`, `rtoSol`, `rtoObj_sub_rtoObj_rtoSol`, `isLeast_range_rtoObj`,
  `existsUnique_forall_rtoObj_le`, `map_rtoSol_prod_stdGaussian`, `hasLaw_rtoSol`.
* Section 3.2 (lines 129–130) & Section 4.1,  (lines 166–170):
  `existsUnique_nonneg_rtoObj_min`, `nonnegRtoSol`, `eq_nonnegRtoSol_iff_kkt`,
  `lipschitzWith_nonnegRtoSol`, `nonnegRtoMeasure`, `nonnegRtoSol_eq_rtoSol_of_nonneg`,
  `nonnegRtoSol_mem_orthantBoundary_of_not_nonneg`,
  `nonnegRtoMeasure_eq_multivariateGaussian_of_subset_posOrthant`,
  `multivariateGaussian_le_nonnegRtoMeasure_of_subset_posOrthant`,
  `nonnegRtoMeasure_orthantBoundary_eq`, `nonnegRtoSol_fin_one_one`.
* Section 4.2, Algorithm 2 (lines 188, 226, 231):
  `nonnegOrthantIndicator`, `rtoGradLip`, `rtoFistaIter`, `nonnegRtoFistaIter`,
  `nonnegRtoFistaIter_nonneg`, `rtoObj_rtoFistaIter_succ_sub_le`,
  `rtoObj_nonnegRtoFistaIter_succ_sub_le`, `norm_rtoFistaIter_succ_sub_le`,
  `norm_nonnegRtoFistaIter_succ_sub_le`, `tendsto_rtoFistaIter`, `tendsto_nonnegRtoFistaIter`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace ProbabilityTheory.BayesianCT

variable {m n : ℕ}

private lemma inner_toEuclideanLin_self {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (u : EuclideanSpace ℝ (Fin l)) :
    ⟪A.toEuclideanLin u, A.toEuclideanLin u⟫ = ⟪u, (Aᵀ * A).toEuclideanLin u⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-! ### Conditional precision matrix and quadratic coercivity -/

/-- Conditional posterior precision matrix `λ Mᵀ M + δ Σ_x⁻¹` of the linear Gaussian reconstruction
problem with forward matrix `M`, prior covariance `S_x`, and precisions `lam, δ`. -/
def rtoPrecision (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (lam δ : ℝ) : Matrix (Fin n) (Fin n) ℝ := lam • (Mᵀ * M) + δ • S_x⁻¹

/-- Defining formula for `rtoPrecision`. -/
theorem rtoPrecision_def (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (lam δ : ℝ) : rtoPrecision M S_x lam δ = lam • (Mᵀ * M) + δ • S_x⁻¹ := by rfl

@[simp, grind =] theorem rtoPrecision_zero_left (S_x : Matrix (Fin n) (Fin n) ℝ) (lam δ : ℝ) :
    rtoPrecision (0 : Matrix (Fin m) (Fin n) ℝ) S_x lam δ = δ • S_x⁻¹ := by simp [rtoPrecision_def]

private lemma posSemidef_rtoPrecision (M : Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) : (rtoPrecision M S_x lam δ).PosSemidef := by
  rw [rtoPrecision_def]
  have hM : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  exact (hM.smul hlam).add (hS.inv.posSemidef.smul hδ)

private lemma inner_rtoPrecision_nonneg (M : Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, (rtoPrecision M S_x lam δ).toEuclideanLin v⟫ := by
  have hpsd := posSemidef_rtoPrecision M hS hlam hδ
  set R := CFC.sqrt (rtoPrecision M S_x lam δ)
  have hR_tr : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq
  have hRR : R * R = rtoPrecision M S_x lam δ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hpsd)
  have hpull := inner_toEuclideanLin_self R v
  rw [hR_tr, hRR, real_inner_self_eq_norm_sq] at hpull
  linarith [sq_nonneg ‖R.toEuclideanLin v‖]

private lemma norm_sq_le_opNorm_inv_mul_inner {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q⁻¹‖ * ⟪v, Q.toEuclideanLin v⟫ := by
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Q⁻¹
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q⁻¹)
  have hSS : S * S = Q⁻¹ :=
    CFC.sqrt_mul_sqrt_self Q⁻¹ (Matrix.nonneg_iff_posSemidef.2 hQ.inv.posSemidef)
  have hS_tr : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hS_psd.isHermitian.eq
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.2 fun h0 ↦ by
    have hpos := hQ.inv.det_pos; rw [← hSS, det_mul, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hSinv_tr : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS_tr]
  have hSinv_sq : S⁻¹ * S⁻¹ = Q := by
    rw [← Matrix.mul_inv_rev, hSS, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ.det_pos.ne')]
  set w : EuclideanSpace ℝ (Fin n) := S⁻¹.toEuclideanLin v
  have hSw : S.toEuclideanLin w = v := by
    simp only [w, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv _ hS_unit, toLpLin_one, LinearMap.id_apply]
  have hw_sq : ‖w‖ ^ 2 = ⟪v, Q.toEuclideanLin v⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self, hSinv_tr, hSinv_sq]
  have hv_sq : ‖v‖ ^ 2 = ⟪w, Q⁻¹.toEuclideanLin w⟫ := by
    rw [← hSw, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self, hS_tr, hSS]
  rw [hv_sq, ← hw_sq]
  calc ⟪w, Q⁻¹.toEuclideanLin w⟫
      ≤ ‖w‖ * ‖toEuclideanCLM (𝕜 := ℝ) Q⁻¹ w‖ := by
        rw [toEuclideanCLM_apply]; exact real_inner_le_norm w (Q⁻¹.toEuclideanLin w)
    _ ≤ ‖w‖ * (‖toEuclideanCLM (𝕜 := ℝ) Q⁻¹‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) Q⁻¹).le_opNorm w) (norm_nonneg w)
    _ = ‖toEuclideanCLM (𝕜 := ℝ) Q⁻¹‖ * ‖w‖ ^ 2 := by ring

section PrecisionPosDef

variable (M : Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
  {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
include hS hlam hδ

/-- Positive definiteness of `rtoPrecision M S_x lam δ` for `S_x.PosDef`, `0 < lam`, `0 < δ`. -/
theorem posDef_rtoPrecision : (rtoPrecision M S_x lam δ).PosDef := by
  rw [rtoPrecision_def]
  have hM : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  exact PosDef.posSemidef_add (hM.smul hlam.le) (hS.inv.smul hδ)

/-- Positive definiteness of `(rtoPrecision M S_x lam δ)⁻¹` for `S_x.PosDef`, `0 < lam`, `0 < δ`. -/
theorem posDef_inv_rtoPrecision : (rtoPrecision M S_x lam δ)⁻¹.PosDef :=
  (posDef_rtoPrecision M hS hlam hδ).inv

private lemma mul_inv_rtoPrecision :
    rtoPrecision M S_x lam δ * (rtoPrecision M S_x lam δ)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (posDef_rtoPrecision M hS hlam hδ).det_pos.ne')

private lemma inv_mul_rtoPrecision :
    (rtoPrecision M S_x lam δ)⁻¹ * rtoPrecision M S_x lam δ = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (posDef_rtoPrecision M hS hlam hδ).det_pos.ne')

/-- Quadratic coercivity `‖v‖ ^ 2 ≤ ‖Q⁻¹.toEuclideanCLM‖ * ⟪v, Q v⟫` for `Q = rtoPrecision`. -/
theorem norm_sq_le_opNorm_inv_rtoPrecision_mul_inner (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 ≤ ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖ *
      ⟪v, (rtoPrecision M S_x lam δ).toEuclideanLin v⟫ :=
  norm_sq_le_opNorm_inv_mul_inner (posDef_rtoPrecision M hS hlam hδ) v

private lemma inner_rtoPrecision_eq_zero_iff (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (rtoPrecision M S_x lam δ).toEuclideanLin v⟫ = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by rw [hv, map_zero, inner_zero_left]⟩
  have hle := norm_sq_le_opNorm_inv_rtoPrecision_mul_inner M hS hlam hδ v
  rw [h0, mul_zero] at hle
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))

end PrecisionPosDef

/-! ### Unconstrained stochastic least-squares objective, gradient, and Bardsley RTO law -/

section UnconstrainedDefs

variable (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

/-- Stochastic regularized least-squares objective. -/
def rtoObj (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (lam / 2) * ‖M.toEuclideanLin x - b - (Real.sqrt lam)⁻¹ • ξ_m‖ ^ 2 +
    (δ / 2) * ‖(CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n‖ ^ 2
/-- Defining formula for `rtoObj`. -/
theorem rtoObj_def (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    rtoObj M S_x b lam δ ξ_m ξ_n x =
      (lam / 2) * ‖M.toEuclideanLin x - b - (Real.sqrt lam)⁻¹ • ξ_m‖ ^ 2 +
        (δ / 2) * ‖(CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n‖ ^ 2 := by rfl
@[simp, grind =] theorem rtoObj_zero_lam (δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    rtoObj M S_x b 0 δ ξ_m ξ_n x =
      (δ / 2) * ‖(CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n‖ ^ 2 := by
  simp [rtoObj_def]

private lemma continuous_rtoObj (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) : Continuous (rtoObj M S_x b lam δ ξ_m ξ_n) := by
  rw [funext (rtoObj_def M S_x b lam δ ξ_m ξ_n)]
  have hM : Continuous M.toEuclideanLin := M.toEuclideanLin.continuous_of_finiteDimensional
  have hSq : Continuous (CFC.sqrt S_x⁻¹).toEuclideanLin :=
    (CFC.sqrt S_x⁻¹).toEuclideanLin.continuous_of_finiteDimensional
  fun_prop

/-- Euclidean gradient of `rtoObj`. -/
def rtoGrad (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lam • Mᵀ.toEuclideanLin (M.toEuclideanLin x - b - (Real.sqrt lam)⁻¹ • ξ_m) +
    δ • (CFC.sqrt S_x⁻¹)ᵀ.toEuclideanLin
      ((CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n)
/-- Defining formula for `rtoGrad`. -/
theorem rtoGrad_def (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    rtoGrad M S_x b lam δ ξ_m ξ_n x =
      lam • Mᵀ.toEuclideanLin (M.toEuclideanLin x - b - (Real.sqrt lam)⁻¹ • ξ_m) +
        δ • (CFC.sqrt S_x⁻¹)ᵀ.toEuclideanLin
          ((CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n) := by rfl
@[simp, grind =] theorem rtoGrad_zero_lam (δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    rtoGrad M S_x b 0 δ ξ_m ξ_n x =
      δ • (CFC.sqrt S_x⁻¹)ᵀ.toEuclideanLin
        ((CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n) := by simp [rtoGrad_def]

/-- Fréchet derivative of `rtoObj` at every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasFDerivAt_rtoObj (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (rtoObj M S_x b lam δ ξ_m ξ_n)
      (innerSL ℝ (rtoGrad M S_x b lam δ ξ_m ξ_n x)) x := by
  have hquad {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin k)) :
      HasFDerivAt (fun z ↦ ‖A.toEuclideanLin z - c‖ ^ 2)
        (innerSL ℝ ((2 : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin x - c))) x := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      A.toEuclideanLin.toContinuousLinearMap
    refine (L.hasFDerivAt.sub_const c).norm_sq.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
      L, LinearMap.coe_toContinuousLinearMap', two_smul, add_apply]
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, inner_add_left]
  have hsum := ((hquad M (b + (Real.sqrt lam)⁻¹ • ξ_m)).const_mul (lam / 2)).add
    ((hquad (CFC.sqrt S_x⁻¹) ((Real.sqrt δ)⁻¹ • ξ_n)).const_mul (δ / 2))
  refine (hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp only [rtoObj_def, Pi.add_apply, sub_add_eq_sub_sub])
    |>.congr_fderiv ?_)
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, rtoGrad_def, sub_add_eq_sub_sub,
    smul_eq_mul, inner_add_left, real_inner_smul_left]
  ring

/-- Closed-form unconstrained randomize-then-optimize solution. -/
def rtoSol (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin
    (lam • Mᵀ.toEuclideanLin b + Real.sqrt lam • Mᵀ.toEuclideanLin ξ_m +
      Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin ξ_n)
/-- Defining formula for `rtoSol`. -/
theorem rtoSol_def (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    rtoSol M S_x b lam δ ξ_m ξ_n =
      (rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin
        (lam • Mᵀ.toEuclideanLin b + Real.sqrt lam • Mᵀ.toEuclideanLin ξ_m +
          Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin ξ_n) := by rfl
@[simp, grind =] theorem rtoSol_zero_noise (lam δ : ℝ) :
    rtoSol M S_x b lam δ 0 0 =
      (rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b) := by
  simp [rtoSol_def]

end UnconstrainedDefs

private lemma norm_lin_sub_sq_sub {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin k)) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x - c‖ ^ 2 - ‖A.toEuclideanLin y - c‖ ^ 2 =
      2 * ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin y - c), x - y⟫ +
        ⟪x - y, (Aᵀ * A).toEuclideanLin (x - y)⟫ := by
  have hsplit : A.toEuclideanLin x - c =
      (A.toEuclideanLin y - c) + A.toEuclideanLin (x - y) := by rw [map_sub]; abel
  have hnorm : ‖A.toEuclideanLin (x - y)‖ ^ 2 = ⟪x - y, (Aᵀ * A).toEuclideanLin (x - y)⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self]
  have hadj : ⟪A.toEuclideanLin y - c, A.toEuclideanLin (x - y)⟫ =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin y - c), x - y⟫ := by
    rw [← conjTranspose_eq_transpose_of_trivial A, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  rw [hsplit, norm_add_sq_real, hadj, hnorm]; ring

/-- Exact two-point quadratic Taylor identity for `rtoObj` when `S_x` is positive definite. -/
theorem rtoObj_sub_eq_inner_rtoGrad_add (M : Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n x y : EuclideanSpace ℝ (Fin n)) :
    rtoObj M S_x b lam δ ξ_m ξ_n x - rtoObj M S_x b lam δ ξ_m ξ_n y =
      ⟪rtoGrad M S_x b lam δ ξ_m ξ_n y, x - y⟫ +
        (1 / 2) * ⟪x - y, (rtoPrecision M S_x lam δ).toEuclideanLin (x - y)⟫ := by
  have hM := norm_lin_sub_sq_sub M (b + (Real.sqrt lam)⁻¹ • ξ_m) x y
  simp only [sub_add_eq_sub_sub] at hM
  have hSq := norm_lin_sub_sq_sub (CFC.sqrt S_x⁻¹) ((Real.sqrt δ)⁻¹ • ξ_n) x y
  have hS_sq : (CFC.sqrt S_x⁻¹)ᵀ * CFC.sqrt S_x⁻¹ = S_x⁻¹ := by
    have htr : (CFC.sqrt S_x⁻¹)ᵀ = CFC.sqrt S_x⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq
    rw [htr]; exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hS.inv.posSemidef)
  rw [hS_sq] at hSq
  have hlin : (rtoPrecision M S_x lam δ).toEuclideanLin (x - y) =
      lam • (Mᵀ * M).toEuclideanLin (x - y) + δ • S_x⁻¹.toEuclideanLin (x - y) := by
    simp [rtoPrecision_def, toEuclideanLin]
  rw [rtoObj_def, rtoObj_def, rtoGrad_def, hlin, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc (lam / 2) * ‖M.toEuclideanLin x - b - (Real.sqrt lam)⁻¹ • ξ_m‖ ^ 2 +
        (δ / 2) * ‖(CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n‖ ^ 2 -
        ((lam / 2) * ‖M.toEuclideanLin y - b - (Real.sqrt lam)⁻¹ • ξ_m‖ ^ 2 +
          (δ / 2) * ‖(CFC.sqrt S_x⁻¹).toEuclideanLin y - (Real.sqrt δ)⁻¹ • ξ_n‖ ^ 2)
      = (lam / 2) * (‖M.toEuclideanLin x - b - (Real.sqrt lam)⁻¹ • ξ_m‖ ^ 2 -
          ‖M.toEuclideanLin y - b - (Real.sqrt lam)⁻¹ • ξ_m‖ ^ 2) +
        (δ / 2) * (‖(CFC.sqrt S_x⁻¹).toEuclideanLin x - (Real.sqrt δ)⁻¹ • ξ_n‖ ^ 2 -
          ‖(CFC.sqrt S_x⁻¹).toEuclideanLin y - (Real.sqrt δ)⁻¹ • ξ_n‖ ^ 2) := by ring
    _ = _ := by rw [hM, hSq]; ring

section UnconstrainedPosDef

variable (M : Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
  (b : EuclideanSpace ℝ (Fin m)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
include hS hlam hδ

/-- Normal-equation expansion of `rtoGrad` when `S_x.PosDef`, `0 < lam`, and `0 < δ`. -/
theorem rtoGrad_eq_rtoPrecision_sub (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    rtoGrad M S_x b lam δ ξ_m ξ_n x =
      (rtoPrecision M S_x lam δ).toEuclideanLin x -
        (lam • Mᵀ.toEuclideanLin b + Real.sqrt lam • Mᵀ.toEuclideanLin ξ_m +
          Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin ξ_n) := by
  have hS_tr : (CFC.sqrt S_x⁻¹)ᵀ = CFC.sqrt S_x⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq
  have hSS : CFC.sqrt S_x⁻¹ * CFC.sqrt S_x⁻¹ = S_x⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hS.inv.posSemidef)
  have hlam_sq : lam * (Real.sqrt lam)⁻¹ = Real.sqrt lam := by
    have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
    calc lam * (Real.sqrt lam)⁻¹ = Real.sqrt lam ^ 2 * (Real.sqrt lam)⁻¹ := by
          rw [Real.sq_sqrt hlam.le]
      _ = Real.sqrt lam := by field_simp [hs]
  have hδ_sq : δ * (Real.sqrt δ)⁻¹ = Real.sqrt δ := by
    have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
    calc δ * (Real.sqrt δ)⁻¹ = Real.sqrt δ ^ 2 * (Real.sqrt δ)⁻¹ := by rw [Real.sq_sqrt hδ.le]
      _ = Real.sqrt δ := by field_simp [hs]
  have hMx : Mᵀ.toEuclideanLin (M.toEuclideanLin x) = (Mᵀ * M).toEuclideanLin x := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hSx : (CFC.sqrt S_x⁻¹).toEuclideanLin ((CFC.sqrt S_x⁻¹).toEuclideanLin x) =
      S_x⁻¹.toEuclideanLin x := by
    conv_rhs => rw [← hSS]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [rtoGrad_def, hS_tr, rtoPrecision_def, map_sub, map_sub, map_sub, hMx, hSx,
    map_smul, map_smul, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, hlam_sq, hδ_sq]
  have hlin : (lam • (Mᵀ * M) + δ • S_x⁻¹).toEuclideanLin x =
      lam • (Mᵀ * M).toEuclideanLin x + δ • S_x⁻¹.toEuclideanLin x := by simp [toEuclideanLin]
  rw [hlin]; abel

/-- Factored normal-equation form `rtoGrad x = rtoPrecision (x - rtoSol)`. -/
theorem rtoGrad_eq_rtoPrecision_sub_rtoSol (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    rtoGrad M S_x b lam δ ξ_m ξ_n x =
      (rtoPrecision M S_x lam δ).toEuclideanLin (x - rtoSol M S_x b lam δ ξ_m ξ_n) := by
  rw [rtoGrad_eq_rtoPrecision_sub M hS b hlam hδ ξ_m ξ_n x, map_sub, rtoSol_def]
  congr 1; symm
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    mul_inv_rtoPrecision M hS hlam hδ, toLpLin_one, LinearMap.id_apply]

/-- **Exact quadratic excess identity** around `rtoSol`. -/
theorem rtoObj_sub_rtoObj_rtoSol (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    rtoObj M S_x b lam δ ξ_m ξ_n x -
        rtoObj M S_x b lam δ ξ_m ξ_n (rtoSol M S_x b lam δ ξ_m ξ_n) =
      (1 / 2) * ⟪x - rtoSol M S_x b lam δ ξ_m ξ_n,
        (rtoPrecision M S_x lam δ).toEuclideanLin (x - rtoSol M S_x b lam δ ξ_m ξ_n)⟫ := by
  rw [rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n x (rtoSol M S_x b lam δ ξ_m ξ_n),
    rtoGrad_eq_rtoPrecision_sub_rtoSol M hS b hlam hδ, sub_self, map_zero, inner_zero_left,
    zero_add]

/-- Global optimality inequality `rtoObj (rtoSol) ≤ rtoObj y` for every `y`. -/
theorem rtoObj_rtoSol_le (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n y : EuclideanSpace ℝ (Fin n)) :
    rtoObj M S_x b lam δ ξ_m ξ_n (rtoSol M S_x b lam δ ξ_m ξ_n) ≤
      rtoObj M S_x b lam δ ξ_m ξ_n y := by
  linarith [rtoObj_sub_rtoObj_rtoSol M hS b hlam hδ ξ_m ξ_n y,
    inner_rtoPrecision_nonneg M hS hlam.le hδ.le (y - rtoSol M S_x b lam δ ξ_m ξ_n)]

/-- `rtoObj (rtoSol)` is the least value in `Set.range (rtoObj M S_x b lam δ ξ_m ξ_n)`. -/
theorem isLeast_range_rtoObj (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range (rtoObj M S_x b lam δ ξ_m ξ_n))
      (rtoObj M S_x b lam δ ξ_m ξ_n (rtoSol M S_x b lam δ ξ_m ξ_n)) :=
  ⟨⟨rtoSol M S_x b lam δ ξ_m ξ_n, rfl⟩, by
    rintro _ ⟨y, rfl⟩; exact rtoObj_rtoSol_le M hS b hlam hδ ξ_m ξ_n y⟩

/-- Characterization of the unique global minimizer: `x = rtoSol ↔ ∀ y, rtoObj x ≤ rtoObj y`. -/
theorem eq_rtoSol_iff_forall_rtoObj_le (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    x = rtoSol M S_x b lam δ ξ_m ξ_n ↔
      ∀ y, rtoObj M S_x b lam δ ξ_m ξ_n x ≤ rtoObj M S_x b lam δ ξ_m ξ_n y := by
  refine ⟨by rintro rfl; exact rtoObj_rtoSol_le M hS b hlam hδ ξ_m ξ_n, fun hx ↦ ?_⟩
  have heq : rtoObj M S_x b lam δ ξ_m ξ_n x -
      rtoObj M S_x b lam δ ξ_m ξ_n (rtoSol M S_x b lam δ ξ_m ξ_n) = 0 := by
    linarith [hx (rtoSol M S_x b lam δ ξ_m ξ_n), rtoObj_rtoSol_le M hS b hlam hδ ξ_m ξ_n x]
  rw [rtoObj_sub_rtoObj_rtoSol M hS b hlam hδ ξ_m ξ_n x] at heq
  exact sub_eq_zero.1 ((inner_rtoPrecision_eq_zero_iff M hS hlam hδ _).1 (by linarith))

/-- Existence and uniqueness of the global minimizer of `rtoObj`. -/
theorem existsUnique_forall_rtoObj_le (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) :
    ∃! x, ∀ y, rtoObj M S_x b lam δ ξ_m ξ_n x ≤ rtoObj M S_x b lam δ ξ_m ξ_n y :=
  ⟨rtoSol M S_x b lam δ ξ_m ξ_n, rtoObj_rtoSol_le M hS b hlam hδ ξ_m ξ_n,
    fun x hx ↦ (eq_rtoSol_iff_forall_rtoObj_le M hS b hlam hδ ξ_m ξ_n x).2 hx⟩

/-- **Exact Bardsley Randomize-Then-Optimize Law Theorem (pushforward measure form)**. -/
theorem map_rtoSol_prod_stdGaussian :
    ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
      (fun ξ ↦ rtoSol M S_x b lam δ ξ.1 ξ.2) =
      multivariateGaussian
        ((rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b))
        (rtoPrecision M S_x lam δ)⁻¹ := by
  set Q := rtoPrecision M S_x lam δ
  set μStar : EuclideanSpace ℝ (Fin n) := Q⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b)
  set A₁ : Matrix (Fin n) (Fin m) ℝ := Real.sqrt lam • (Q⁻¹ * Mᵀ)
  set A₂ : Matrix (Fin n) (Fin n) ℝ := Real.sqrt δ • (Q⁻¹ * CFC.sqrt S_x⁻¹)
  let f₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun ξ₁ ↦ A₁.toEuclideanLin ξ₁ + μStar
  let f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun ξ₂ ↦ A₂.toEuclideanLin ξ₂ + 0
  have hf₁_meas : Measurable f₁ := by
    have : Continuous A₁.toEuclideanLin := A₁.toEuclideanLin.continuous_of_finiteDimensional
    fun_prop
  have hf₂_meas : Measurable f₂ := by
    have : Continuous A₂.toEuclideanLin := A₂.toEuclideanLin.continuous_of_finiteDimensional
    fun_prop
  have hdecomp : (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      rtoSol M S_x b lam δ ξ.1 ξ.2) =
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) ∘
        Prod.map f₁ f₂ := by
    funext ξ; change rtoSol M S_x b lam δ ξ.1 ξ.2 = f₁ ξ.1 + f₂ ξ.2
    simp only [rtoSol_def, f₁, f₂, A₁, A₂, μStar, Q, add_zero, toEuclideanLin, map_add,
      map_smul, LinearMap.smul_apply, toLpLin_mul_same, LinearMap.comp_apply]; abel
  rw [hdecomp, ← Measure.map_map (by fun_prop) (hf₁_meas.prodMap hf₂_meas),
    ← Measure.map_prod_map _ _ hf₁_meas hf₂_meas, ← Measure.conv,
    ← multivariateGaussian_zero_one, ← multivariateGaussian_zero_one]
  simp only [f₁, f₂]
  rw [TauCeti.Probability.map_affine_multivariateGaussian 0 PosSemidef.one A₁ μStar,
    TauCeti.Probability.map_affine_multivariateGaussian 0 PosSemidef.one A₂ 0]
  simp only [map_zero, zero_add, Matrix.mul_one]
  have hA₁_psd : (A₁ * A₁ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      PosSemidef.one.mul_mul_conjTranspose_same A₁
  have hA₂_psd : (A₂ * A₂ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      PosSemidef.one.mul_mul_conjTranspose_same A₂
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian μStar 0 hA₁_psd hA₂_psd,
    add_zero]
  congr 1
  have hQinv_tr : Q⁻¹ᵀ = Q⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posDef_inv_rtoPrecision M hS hlam hδ).isHermitian.eq
  have hS_sq : CFC.sqrt S_x⁻¹ * (CFC.sqrt S_x⁻¹)ᵀ = S_x⁻¹ :=
    Matrix.PosSemidef.sqrt_mul_transpose_sqrt hS.inv.posSemidef
  have hA₁_cov : A₁ * A₁ᵀ = lam • (Q⁻¹ * (Mᵀ * M) * Q⁻¹) := by
    simp only [A₁, transpose_smul, transpose_mul, transpose_transpose, hQinv_tr,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Real.sq_sqrt hlam.le, Matrix.mul_assoc]
  have hA₂_cov : A₂ * A₂ᵀ = δ • (Q⁻¹ * S_x⁻¹ * Q⁻¹) := by
    have hmul : Q⁻¹ * CFC.sqrt S_x⁻¹ * ((CFC.sqrt S_x⁻¹)ᵀ * Q⁻¹) = Q⁻¹ * S_x⁻¹ * Q⁻¹ := by
      rw [← Matrix.mul_assoc (Q⁻¹ * CFC.sqrt S_x⁻¹), Matrix.mul_assoc Q⁻¹, hS_sq]
    simp only [A₂, transpose_smul, transpose_mul, hQinv_tr, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, Real.sq_sqrt hδ.le, hmul]
  rw [hA₁_cov, hA₂_cov]
  calc lam • (Q⁻¹ * (Mᵀ * M) * Q⁻¹) + δ • (Q⁻¹ * S_x⁻¹ * Q⁻¹)
      = Q⁻¹ * (lam • (Mᵀ * M) + δ • S_x⁻¹) * Q⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
    _ = (Q⁻¹ * Q) * Q⁻¹ := rfl
    _ = Q⁻¹ := by rw [inv_mul_rtoPrecision M hS hlam hδ, Matrix.one_mul]

end UnconstrainedPosDef

private lemma measurable_rtoSol_uncurry (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      rtoSol M S_x b lam δ ξ.1 ξ.2) := by
  simp only [rtoSol_def]
  have hQ : Continuous (rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin :=
    (rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin.continuous_of_finiteDimensional
  have hMt : Continuous Mᵀ.toEuclideanLin := Mᵀ.toEuclideanLin.continuous_of_finiteDimensional
  have hSq : Continuous (CFC.sqrt S_x⁻¹).toEuclideanLin :=
    (CFC.sqrt S_x⁻¹).toEuclideanLin.continuous_of_finiteDimensional
  fun_prop

/-- **Exact Bardsley Randomize-Then-Optimize Law Theorem (random-variable `HasLaw` form)**. -/
theorem hasLaw_rtoSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    {ξ_m : Ω → EuclideanSpace ℝ (Fin m)} {ξ_n : Ω → EuclideanSpace ℝ (Fin n)}
    (hξm : HasLaw ξ_m (stdGaussian (EuclideanSpace ℝ (Fin m))) P)
    (hξn : HasLaw ξ_n (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hindep : IndepFun ξ_m ξ_n P) :
    HasLaw (fun ω ↦ rtoSol M S_x b lam δ (ξ_m ω) (ξ_n ω))
      (multivariateGaussian
        ((rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b))
        (rtoPrecision M S_x lam δ)⁻¹) P := by
  have : IsProbabilityMeasure P := hξm.isProbabilityMeasure
  let g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun ξ ↦ rtoSol M S_x b lam δ ξ.1 ξ.2
  have hcomp : (fun ω ↦ rtoSol M S_x b lam δ (ξ_m ω) (ξ_n ω)) = g ∘ fun ω ↦ (ξ_m ω, ξ_n ω) :=
    funext fun _ ↦ congrArg₂ (rtoSol M S_x b lam δ) rfl rfl
  rw [hcomp]
  have hg_meas : Measurable g := measurable_rtoSol_uncurry M S_x b lam δ
  have hpair_ae : AEMeasurable (fun ω ↦ (ξ_m ω, ξ_n ω)) P :=
    hξm.aemeasurable.prodMk hξn.aemeasurable
  have hg_ae : AEMeasurable g (P.map (fun ω ↦ (ξ_m ω, ξ_n ω))) := hg_meas.aemeasurable
  refine ⟨hg_meas.comp_aemeasurable hpair_ae, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hg_ae hpair_ae,
    hindep.map_prod_eq_prod_map_map hξm.aemeasurable hξn.aemeasurable,
    hξm.map_eq, hξn.map_eq, map_rtoSol_prod_stdGaussian M hS b hlam hδ]

/-! ### Nonnegativity-constrained RTO, KKT complementarity, and interior/boundary mixture law -/

private lemma isClosed_nonnegOrthant (n : ℕ) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous

private lemma isOpen_posOrthant (n : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} = ⋂ i, {x | 0 < x i} by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

private lemma measurableSet_orthantBoundary (n : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0} =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} \
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_forall, not_lt]
    exact ⟨fun ⟨hx, i, hi⟩ ↦ ⟨hx, i, hi.le⟩, fun ⟨hx, i, hi⟩ ↦ ⟨hx, i, le_antisymm hi (hx i)⟩⟩
  rw [heq]; exact (isClosed_nonnegOrthant n).measurableSet.diff (isOpen_posOrthant n).measurableSet

private lemma convex_nonnegOrthant (n : ℕ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} := fun _ hx _ hy _ _ ha hb _ i ↦ by
  simpa using add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Existence and uniqueness of the nonnegativity-constrained RTO minimizer on
`{x | ∀ i, 0 ≤ x i}`. -/
theorem existsUnique_nonneg_rtoObj_min (M : Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      (∀ i, 0 ≤ x i) ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ y i) →
          rtoObj M S_x b lam δ ξ_m ξ_n x ≤ rtoObj M S_x b lam δ ξ_m ξ_n y := by
  set f := rtoObj M S_x b lam δ ξ_m ξ_n
  set xUnc := rtoSol M S_x b lam δ ξ_m ξ_n
  set Q := rtoPrecision M S_x lam δ
  set C := ‖toEuclideanCLM (𝕜 := ℝ) Q⁻¹‖
  set r := ‖(0 : EuclideanSpace ℝ (Fin n)) - xUnc‖ + Real.sqrt (2 * C * (f 0 - f xUnc))
  set B : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 ≤ x i} ∩ Metric.closedBall xUnc r
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B :=
    ⟨fun _ ↦ le_rfl, by
      simp only [Metric.mem_closedBall, dist_eq_norm]
      linarith [Real.sqrt_nonneg (2 * C * (f 0 - f xUnc))]⟩
  obtain ⟨xStar, hxStarB, hxStarMin⟩ :=
    ((isCompact_closedBall xUnc r).inter_left (isClosed_nonnegOrthant n)).exists_isMinOn ⟨0, h0B⟩
      (continuous_rtoObj M S_x b lam δ ξ_m ξ_n).continuousOn
  have hxStar_all : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ y i) → f xStar ≤ f y := fun y hy ↦ by
    rcases le_total (f 0) (f y) with h0y | hy0
    · exact (isMinOn_iff.1 hxStarMin 0 h0B).trans h0y
    · refine isMinOn_iff.1 hxStarMin y ⟨hy, ?_⟩
      simp only [Metric.mem_closedBall, dist_eq_norm]
      have hcoer := norm_sq_le_opNorm_inv_rtoPrecision_mul_inner M hS hlam hδ (y - xUnc)
      have hexcess := rtoObj_sub_rtoObj_rtoSol M hS b hlam hδ ξ_m ξ_n y
      have hC_nn : 0 ≤ C := norm_nonneg _
      have hsq : ‖y - xUnc‖ ^ 2 ≤ 2 * C * (f 0 - f xUnc) := by
        linarith [mul_le_mul_of_nonneg_left (le_of_eq hexcess.symm) (mul_nonneg zero_le_two hC_nn),
          mul_le_mul_of_nonneg_left (show f y - f xUnc ≤ f 0 - f xUnc by linarith)
            (mul_nonneg zero_le_two hC_nn)]
      linarith [Real.le_sqrt_of_sq_le hsq, norm_nonneg ((0 : EuclideanSpace ℝ (Fin n)) - xUnc)]
  refine ⟨xStar, ⟨hxStarB.1, hxStar_all⟩, fun x' ⟨hx'_nn, hx'_min⟩ ↦ ?_⟩
  have hfeq : f x' = f xStar := le_antisymm (hx'_min xStar hxStarB.1) (hxStar_all x' hx'_nn)
  set z : EuclideanSpace ℝ (Fin n) := (2⁻¹ : ℝ) • x' + (2⁻¹ : ℝ) • xStar
  have hfz : f xStar ≤ f z :=
    hxStar_all z (convex_nonnegOrthant n hx'_nn hxStarB.1 (by norm_num) (by norm_num) (by norm_num))
  have ht₁ := rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n x' z
  have ht₂ := rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n xStar z
  rw [show x' - z = (2⁻¹ : ℝ) • (x' - xStar) by simp only [z]; module,
    map_smul, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at ht₁
  rw [show xStar - z = -((2⁻¹ : ℝ) • (x' - xStar)) by simp only [z]; module,
    inner_neg_right, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at ht₂
  have hsum : (f x' - f z) + (f xStar - f z) =
      (1 / 4) * ⟪x' - xStar, Q.toEuclideanLin (x' - xStar)⟫ := by
    change (rtoObj M S_x b lam δ ξ_m ξ_n x' - rtoObj M S_x b lam δ ξ_m ξ_n z) +
      (rtoObj M S_x b lam δ ξ_m ξ_n xStar - rtoObj M S_x b lam δ ξ_m ξ_n z) = _
    linarith
  exact sub_eq_zero.1 ((inner_rtoPrecision_eq_zero_iff M hS hlam hδ _).1
    (le_antisymm (by linarith) (inner_rtoPrecision_nonneg M hS hlam.le hδ.le (x' - xStar))))

section NonnegDefs

variable (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

/-- Unique minimizer of `rtoObj` on `{x | ∀ i, 0 ≤ x i}` when `S_x.PosDef`, `0 < lam`, `0 < δ`,
returning `0` otherwise. -/
def nonnegRtoSol (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (S_x.PosDef ∧ 0 < lam ∧ 0 < δ) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_nonneg_rtoObj_min M h.1 b h.2.1 h.2.2 ξ_m ξ_n).choose) (fun _ ↦ 0)
/-- Defining `dite` formula for `nonnegRtoSol`. -/
theorem nonnegRtoSol_def (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) :
    nonnegRtoSol M S_x b lam δ ξ_m ξ_n =
      @dite _ (S_x.PosDef ∧ 0 < lam ∧ 0 < δ) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_nonneg_rtoObj_min M h.1 b h.2.1 h.2.2 ξ_m ξ_n).choose)
        (fun _ ↦ 0) := by rfl
@[simp, grind =] theorem nonnegRtoSol_zero_lam (δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) : nonnegRtoSol M S_x b 0 δ ξ_m ξ_n = 0 := by
  have h : ¬ (S_x.PosDef ∧ (0 : ℝ) < 0 ∧ 0 < δ) := fun ⟨_, h0, _⟩ ↦ lt_irrefl 0 h0
  rw [nonnegRtoSol_def]; simp only [h, dite_false]

/-- Every coordinate of `nonnegRtoSol` is nonnegative. -/
theorem nonnegRtoSol_nonneg (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) (i : Fin n) : 0 ≤ nonnegRtoSol M S_x b lam δ ξ_m ξ_n i := by
  by_cases h : S_x.PosDef ∧ 0 < lam ∧ 0 < δ
  · rw [nonnegRtoSol_def]; simp only [h]
    exact (existsUnique_nonneg_rtoObj_min M h.1 b h.2.1 h.2.2 ξ_m ξ_n).choose_spec.1.1 i
  · rw [nonnegRtoSol_def]; simp [h]

end NonnegDefs

section NonnegPosDef

variable (M : Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
  (b : EuclideanSpace ℝ (Fin m)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
include hS hlam hδ

/-- Optimality specification of `nonnegRtoSol` on `{x | ∀ i, 0 ≤ x i}`. -/
theorem nonnegRtoSol_spec (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    (∀ i, 0 ≤ nonnegRtoSol M S_x b lam δ ξ_m ξ_n i) ∧
      ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ y i) →
        rtoObj M S_x b lam δ ξ_m ξ_n (nonnegRtoSol M S_x b lam δ ξ_m ξ_n) ≤
          rtoObj M S_x b lam δ ξ_m ξ_n y := by
  have h : S_x.PosDef ∧ 0 < lam ∧ 0 < δ := ⟨hS, hlam, hδ⟩
  rw [nonnegRtoSol_def]; simp only [h]
  exact (existsUnique_nonneg_rtoObj_min M hS b hlam hδ ξ_m ξ_n).choose_spec.1

/-- Uniqueness characterization of `nonnegRtoSol` on `{x | ∀ i, 0 ≤ x i}`. -/
theorem eq_nonnegRtoSol_iff (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    x = nonnegRtoSol M S_x b lam δ ξ_m ξ_n ↔
      (∀ i, 0 ≤ x i) ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ y i) →
          rtoObj M S_x b lam δ ξ_m ξ_n x ≤ rtoObj M S_x b lam δ ξ_m ξ_n y := by
  have h : S_x.PosDef ∧ 0 < lam ∧ 0 < δ := ⟨hS, hlam, hδ⟩
  refine ⟨by rintro rfl; exact nonnegRtoSol_spec M hS b hlam hδ ξ_m ξ_n, fun hx ↦ ?_⟩
  rw [nonnegRtoSol_def]; simp only [h]
  exact (existsUnique_nonneg_rtoObj_min M hS b hlam hδ ξ_m ξ_n).choose_spec.2 x hx

/-- **First-order variational inequality characterization** of `nonnegRtoSol`. -/
theorem eq_nonnegRtoSol_iff_inner_rtoGrad_nonneg (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    x = nonnegRtoSol M S_x b lam δ ξ_m ξ_n ↔
      (∀ i, 0 ≤ x i) ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ y i) →
          0 ≤ ⟪rtoGrad M S_x b lam δ ξ_m ξ_n x, y - x⟫ := by
  rw [eq_nonnegRtoSol_iff M hS b hlam hδ ξ_m ξ_n x]
  refine and_congr_right fun hx ↦ ⟨fun hmin y hy ↦ ?_, fun hvi y hy ↦ ?_⟩
  · by_contra! hneg
    set g := ⟪rtoGrad M S_x b lam δ ξ_m ξ_n x, y - x⟫
    set q := ⟪y - x, (rtoPrecision M S_x lam δ).toEuclideanLin (y - x)⟫
    have hq_nn : 0 ≤ q := inner_rtoPrecision_nonneg M hS hlam.le hδ.le (y - x)
    set t := min (2⁻¹ : ℝ) ((-g) / (q + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.2 hneg) (by linarith))
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
    set w := (1 - t) • x + t • y
    have hmin_w := hmin w (convex_nonnegOrthant n hx hy h1t_nn ht_pos.le (sub_add_cancel 1 t))
    have htaylor := rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n w x
    rw [show w - x = t • (y - x) by simp only [w]; module, map_smul, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right] at htaylor
    have h0_le : 0 ≤ t * g + (1 / 2) * (t * (t * q)) := by simp only [g, q]; linarith
    have hdiv : 0 ≤ g + (t / 2) * q := le_of_mul_le_mul_left (by linarith) ht_pos
    have ht_le : t * (q + 1) ≤ -g := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    nlinarith
  · linarith [rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n y x,
      inner_rtoPrecision_nonneg M hS hlam.le hδ.le (y - x), hvi y hy]

/-- **Coordinatewise Karush–Kuhn–Tucker complementarity characterization** of `nonnegRtoSol`. -/
theorem eq_nonnegRtoSol_iff_kkt (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n x : EuclideanSpace ℝ (Fin n)) :
    x = nonnegRtoSol M S_x b lam δ ξ_m ξ_n ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ rtoGrad M S_x b lam δ ξ_m ξ_n x i) ∧
        ∀ i, x i * rtoGrad M S_x b lam δ ξ_m ξ_n x i = 0 := by
  rw [eq_nonnegRtoSol_iff_inner_rtoGrad_nonneg M hS b hlam hδ ξ_m ξ_n x]
  set g := rtoGrad M S_x b lam δ ξ_m ξ_n x
  refine and_congr_right fun hx ↦ ⟨fun hvi ↦ ?_, fun ⟨hg, hcomp⟩ y hy ↦ ?_⟩
  · have hg_nn : ∀ i : Fin n, 0 ≤ g i := fun i ↦ by
      set y := x + EuclideanSpace.single i (1 : ℝ)
      have hy_nn : ∀ j, 0 ≤ y j := fun j ↦ by
        simp only [y, PiLp.add_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
        split_ifs <;> linarith [hx j]
      have h1 := hvi y hy_nn
      rw [show y - x = EuclideanSpace.single i (1 : ℝ) from add_sub_cancel_left _ _] at h1
      simpa [PiLp.inner_apply, EuclideanSpace.single, PiLp.ofLp_single] using h1
    refine ⟨hg_nn, fun i ↦ ?_⟩
    have h0 := hvi 0 (fun _ ↦ le_rfl)
    rw [zero_sub, inner_neg_right, PiLp.inner_apply] at h0
    simp only [RCLike.inner_apply, conj_trivial] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hx j) (hg_nn j)).1
      (le_antisymm (by linarith) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j) (hg_nn j))) i
      (Finset.mem_univ i)
  · rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    nlinarith [hcomp i, hy i, hg i]

private lemma half_inner_rtoPrecision_sub_nonnegRtoSol_le (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 ≤ x i) :
    (1 / 2) * ⟪x - nonnegRtoSol M S_x b lam δ ξ_m ξ_n,
        (rtoPrecision M S_x lam δ).toEuclideanLin
          (x - nonnegRtoSol M S_x b lam δ ξ_m ξ_n)⟫ ≤
      rtoObj M S_x b lam δ ξ_m ξ_n x -
        rtoObj M S_x b lam δ ξ_m ξ_n (nonnegRtoSol M S_x b lam δ ξ_m ξ_n) := by
  have hvi := ((eq_nonnegRtoSol_iff_inner_rtoGrad_nonneg M hS b hlam hδ ξ_m ξ_n _).1 rfl).2 x hx
  linarith [rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n x
    (nonnegRtoSol M S_x b lam δ ξ_m ξ_n)]

/-- Equivalence `nonnegRtoSol = rtoSol ↔ ∀ i, 0 ≤ rtoSol i`. -/
theorem nonnegRtoSol_eq_rtoSol_iff (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) :
    nonnegRtoSol M S_x b lam δ ξ_m ξ_n = rtoSol M S_x b lam δ ξ_m ξ_n ↔
      ∀ i, 0 ≤ rtoSol M S_x b lam δ ξ_m ξ_n i :=
  ⟨fun heq i ↦ heq ▸ nonnegRtoSol_nonneg M S_x b lam δ ξ_m ξ_n i, fun hnn ↦
    ((eq_nonnegRtoSol_iff M hS b hlam hδ ξ_m ξ_n _).2
      ⟨hnn, fun y _ ↦ rtoObj_rtoSol_le M hS b hlam hδ ξ_m ξ_n y⟩).symm⟩

/-- Whenever `rtoSol` lies in `{x | ∀ i, 0 ≤ x i}`, `nonnegRtoSol` equals `rtoSol`. -/
theorem nonnegRtoSol_eq_rtoSol_of_nonneg {ξ_m : EuclideanSpace ℝ (Fin m)}
    {ξ_n : EuclideanSpace ℝ (Fin n)} (hnn : ∀ i, 0 ≤ rtoSol M S_x b lam δ ξ_m ξ_n i) :
    nonnegRtoSol M S_x b lam δ ξ_m ξ_n = rtoSol M S_x b lam δ ξ_m ξ_n :=
  (nonnegRtoSol_eq_rtoSol_iff M hS b hlam hδ ξ_m ξ_n).2 hnn

/-- Whenever `rtoSol` leaves `{x | ∀ i, 0 ≤ x i}`, `nonnegRtoSol` lies on the orthant boundary
`{x | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0}`. -/
theorem nonnegRtoSol_mem_orthantBoundary_of_not_nonneg {ξ_m : EuclideanSpace ℝ (Fin m)}
    {ξ_n : EuclideanSpace ℝ (Fin n)} (hnot : ¬ ∀ i, 0 ≤ rtoSol M S_x b lam δ ξ_m ξ_n i) :
    nonnegRtoSol M S_x b lam δ ξ_m ξ_n ∈ {x | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0} := by
  set xStar := nonnegRtoSol M S_x b lam δ ξ_m ξ_n
  refine ⟨nonnegRtoSol_nonneg M S_x b lam δ ξ_m ξ_n, ?_⟩
  by_contra hno; push Not at hno
  have hkkt := ((eq_nonnegRtoSol_iff_kkt M hS b hlam hδ ξ_m ξ_n xStar).1 rfl).2.2
  have hg_zero : rtoGrad M S_x b lam δ ξ_m ξ_n xStar = 0 := by
    ext i; exact (mul_eq_zero.1 (hkkt i)).resolve_left (hno i)
  rw [rtoGrad_eq_rtoPrecision_sub_rtoSol M hS b hlam hδ] at hg_zero
  have hinner : ⟪xStar - rtoSol M S_x b lam δ ξ_m ξ_n,
      (rtoPrecision M S_x lam δ).toEuclideanLin (xStar - rtoSol M S_x b lam δ ξ_m ξ_n)⟫ = 0 := by
    rw [hg_zero, inner_zero_right]
  have heq : xStar = rtoSol M S_x b lam δ ξ_m ξ_n :=
    sub_eq_zero.1 ((inner_rtoPrecision_eq_zero_iff M hS hlam hδ _).1 hinner)
  exact hnot fun i ↦ heq ▸ nonnegRtoSol_nonneg M S_x b lam δ ξ_m ξ_n i

end NonnegPosDef

section NonnegMeasureDefs

variable (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)

/-- Lipschitz modulus of `(ξ_m, ξ_n) ↦ nonnegRtoSol M S_x b lam δ ξ_m ξ_n`. -/
def nonnegRtoNoiseLip (lam δ : ℝ) : ℝ≥0 :=
  ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖₊ *
    (Real.sqrt lam * ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ +
      Real.sqrt δ * ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_x⁻¹)‖).toNNReal
/-- Defining formula for `nonnegRtoNoiseLip`. -/
theorem nonnegRtoNoiseLip_def (lam δ : ℝ) :
    nonnegRtoNoiseLip M S_x lam δ =
      ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖₊ *
        (Real.sqrt lam * ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ +
          Real.sqrt δ * ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_x⁻¹)‖).toNNReal := by rfl
@[simp, grind =] theorem nonnegRtoNoiseLip_zero_weights : nonnegRtoNoiseLip M S_x 0 0 = 0 := by
  simp [nonnegRtoNoiseLip_def]

variable (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)

/-- Global Lipschitz continuity of `ξ ↦ nonnegRtoSol M S_x b lam δ ξ.1 ξ.2` on the product noise
space `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_nonnegRtoSol :
    LipschitzWith (nonnegRtoNoiseLip M S_x lam δ)
      (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        nonnegRtoSol M S_x b lam δ ξ.1 ξ.2) := by
  refine LipschitzWith.of_dist_le_mul fun ξ ξ' ↦ ?_
  by_cases h : S_x.PosDef ∧ 0 < lam ∧ 0 < δ
  · obtain ⟨hS, hlam, hδ⟩ := h
    set x := nonnegRtoSol M S_x b lam δ ξ.1 ξ.2
    set x' := nonnegRtoSol M S_x b lam δ ξ'.1 ξ'.2
    have hvi₁ := ((eq_nonnegRtoSol_iff_inner_rtoGrad_nonneg M hS b hlam hδ ξ.1 ξ.2 x).1 rfl).2
      x' (nonnegRtoSol_nonneg M S_x b lam δ ξ'.1 ξ'.2)
    have hvi₂ := ((eq_nonnegRtoSol_iff_inner_rtoGrad_nonneg M hS b hlam hδ ξ'.1 ξ'.2 x').1 rfl).2
      x (nonnegRtoSol_nonneg M S_x b lam δ ξ.1 ξ.2)
    rw [show x - x' = -(x' - x) by abel, inner_neg_right] at hvi₂
    have hdiff_le : ⟪rtoGrad M S_x b lam δ ξ'.1 ξ'.2 x' - rtoGrad M S_x b lam δ ξ.1 ξ.2 x,
        x' - x⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    set Δr := Real.sqrt lam • Mᵀ.toEuclideanLin (ξ'.1 - ξ.1) +
      Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin (ξ'.2 - ξ.2)
    rw [rtoGrad_eq_rtoPrecision_sub M hS b hlam hδ ξ'.1 ξ'.2 x',
      rtoGrad_eq_rtoPrecision_sub M hS b hlam hδ ξ.1 ξ.2 x,
      show ((rtoPrecision M S_x lam δ).toEuclideanLin x' -
          (lam • Mᵀ.toEuclideanLin b + Real.sqrt lam • Mᵀ.toEuclideanLin ξ'.1 +
            Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin ξ'.2)) -
        ((rtoPrecision M S_x lam δ).toEuclideanLin x -
          (lam • Mᵀ.toEuclideanLin b + Real.sqrt lam • Mᵀ.toEuclideanLin ξ.1 +
            Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin ξ.2)) =
        (rtoPrecision M S_x lam δ).toEuclideanLin (x' - x) - Δr by
        simp only [Δr, map_sub, smul_sub]; abel,
      inner_sub_left] at hdiff_le
    have hq_le : ⟪x' - x, (rtoPrecision M S_x lam δ).toEuclideanLin (x' - x)⟫ ≤
        ‖Δr‖ * ‖x' - x‖ := by
      rw [real_inner_comm]
      exact (by linarith : ⟪(rtoPrecision M S_x lam δ).toEuclideanLin (x' - x), x' - x⟫ ≤
        ⟪Δr, x' - x⟫).trans (real_inner_le_norm Δr (x' - x))
    set C := ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖
    have hC_nn : 0 ≤ C := norm_nonneg _
    have hsq_le : ‖x' - x‖ ^ 2 ≤ (C * ‖Δr‖) * ‖x' - x‖ := by
      linarith [norm_sq_le_opNorm_inv_rtoPrecision_mul_inner M hS hlam hδ (x' - x),
        mul_le_mul_of_nonneg_left hq_le hC_nn]
    have hnorm_x : ‖x - x'‖ ≤ C * ‖Δr‖ := by
      rw [norm_sub_rev]
      rcases eq_or_lt_of_le (norm_nonneg (x' - x)) with h0 | hpos
      · rw [← h0]; positivity
      · exact le_of_mul_le_mul_right (by rwa [sq] at hsq_le) hpos
    have hfst : ‖ξ'.1 - ξ.1‖ ≤ dist ξ ξ' := by
      rw [dist_comm, dist_eq_norm, Prod.norm_def]; exact le_max_left _ _
    have hsnd : ‖ξ'.2 - ξ.2‖ ≤ dist ξ ξ' := by
      rw [dist_comm, dist_eq_norm, Prod.norm_def]; exact le_max_right _ _
    set L₁ := Mᵀ.toEuclideanLin.toContinuousLinearMap
    set L₂ := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_x⁻¹)
    have hΔr : ‖Δr‖ ≤ (Real.sqrt lam * ‖L₁‖ + Real.sqrt δ * ‖L₂‖) * dist ξ ξ' := by
      have h1 : ‖Real.sqrt lam • Mᵀ.toEuclideanLin (ξ'.1 - ξ.1)‖ ≤
          Real.sqrt lam * (‖L₁‖ * dist ξ ξ') := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((L₁.le_opNorm _).trans (by gcongr)) (Real.sqrt_nonneg _)
      have h2 : ‖Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin (ξ'.2 - ξ.2)‖ ≤
          Real.sqrt δ * (‖L₂‖ * dist ξ ξ') := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← toEuclideanCLM_apply]
        exact mul_le_mul_of_nonneg_left ((L₂.le_opNorm _).trans (by gcongr)) (Real.sqrt_nonneg _)
      linarith [norm_add_le (Real.sqrt lam • Mᵀ.toEuclideanLin (ξ'.1 - ξ.1))
        (Real.sqrt δ • (CFC.sqrt S_x⁻¹).toEuclideanLin (ξ'.2 - ξ.2))]
    rw [dist_eq_norm, nonnegRtoNoiseLip_def, NNReal.coe_mul, coe_nnNorm,
      Real.coe_toNNReal _ (by positivity)]
    exact hnorm_x.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΔr hC_nn)
  · rw [nonnegRtoSol_def, nonnegRtoSol_def]; simp only [h, dite_false, dist_self]; positivity

/-- Continuity of `ξ ↦ nonnegRtoSol M S_x b lam δ ξ.1 ξ.2`. -/
theorem continuous_nonnegRtoSol :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      nonnegRtoSol M S_x b lam δ ξ.1 ξ.2) :=
  (lipschitzWith_nonnegRtoSol M S_x b lam δ).continuous

/-- Borel measurability of `ξ ↦ nonnegRtoSol M S_x b lam δ ξ.1 ξ.2`. -/
theorem measurable_nonnegRtoSol :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      nonnegRtoSol M S_x b lam δ ξ.1 ξ.2) :=
  (continuous_nonnegRtoSol M S_x b lam δ).measurable

/-- Conditional reconstruction probability distribution induced by pushing forward product standard
Gaussian noise along `nonnegRtoSol`. -/
def nonnegRtoMeasure : Measure (EuclideanSpace ℝ (Fin n)) :=
  ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
    (stdGaussian (EuclideanSpace ℝ (Fin n)))).map (fun ξ ↦ nonnegRtoSol M S_x b lam δ ξ.1 ξ.2)
/-- Defining formula for `nonnegRtoMeasure`. -/
theorem nonnegRtoMeasure_def :
    nonnegRtoMeasure M S_x b lam δ =
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
          (fun ξ ↦ nonnegRtoSol M S_x b lam δ ξ.1 ξ.2) := by rfl

/-- `nonnegRtoMeasure M S_x b lam δ` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance isProbabilityMeasure_nonnegRtoMeasure :
    IsProbabilityMeasure (nonnegRtoMeasure M S_x b lam δ) := by
  rw [nonnegRtoMeasure_def]; infer_instance

/-- `nonnegRtoMeasure` concentrates full mass `1` on `{x | ∀ i, 0 ≤ x i}`. -/
theorem nonnegRtoMeasure_nonnegOrthant :
    nonnegRtoMeasure M S_x b lam δ {x | ∀ i, 0 ≤ x i} = 1 := by
  rw [nonnegRtoMeasure_def, Measure.map_apply (measurable_nonnegRtoSol M S_x b lam δ)
    (isClosed_nonnegOrthant n).measurableSet]
  have hpre : (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      nonnegRtoSol M S_x b lam δ ξ.1 ξ.2) ⁻¹' {x | ∀ i, 0 ≤ x i} = Set.univ :=
    eq_univ_of_forall fun ξ ↦ nonnegRtoSol_nonneg M S_x b lam δ ξ.1 ξ.2
  rw [hpre, measure_univ]

end NonnegMeasureDefs

@[simp, grind =] theorem nonnegRtoMeasure_zero_lam (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    nonnegRtoMeasure M S_x b 0 δ = Measure.dirac 0 := by simp [nonnegRtoMeasure_def]

section MixtureTransport

variable (M : Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
  (b : EuclideanSpace ℝ (Fin m)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
include hS hlam hδ

/-- **Interior probability preservation**: on every measurable subset `E ⊆ {x | ∀ i, 0 < x i}` of
the open positive orthant, `nonnegRtoMeasure` agrees identically with the unconstrained conditional
Gaussian posterior. -/
theorem nonnegRtoMeasure_eq_multivariateGaussian_of_subset_posOrthant
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) (hsub : E ⊆ {x | ∀ i, 0 < x i}) :
    nonnegRtoMeasure M S_x b lam δ E =
      multivariateGaussian
        ((rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b))
        (rtoPrecision M S_x lam δ)⁻¹ E := by
  rw [nonnegRtoMeasure_def, ← map_rtoSol_prod_stdGaussian M hS b hlam hδ,
    Measure.map_apply (measurable_nonnegRtoSol M S_x b lam δ) hE,
    Measure.map_apply (measurable_rtoSol_uncurry M S_x b lam δ) hE]
  congr 1; ext ξ; simp only [mem_preimage]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hnn : ∀ i, 0 ≤ rtoSol M S_x b lam δ ξ.1 ξ.2 i := by
      by_contra hnot
      obtain ⟨-, i, hi0⟩ := nonnegRtoSol_mem_orthantBoundary_of_not_nonneg M hS b hlam hδ hnot
      exact (hsub hx i).ne' hi0
    rwa [← nonnegRtoSol_eq_rtoSol_of_nonneg M hS b hlam hδ hnn]
  · rwa [nonnegRtoSol_eq_rtoSol_of_nonneg M hS b hlam hδ (fun i ↦ (hsub hx i).le)]

/-- For every measurable subset `E ⊆ {x | ∀ i, 0 < x i}` of the open positive orthant, the
unconstrained Gaussian posterior mass of `E` is bounded above by `nonnegRtoMeasure ... E`. -/
theorem multivariateGaussian_le_nonnegRtoMeasure_of_subset_posOrthant
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) (hsub : E ⊆ {x | ∀ i, 0 < x i}) :
    multivariateGaussian
        ((rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b))
        (rtoPrecision M S_x lam δ)⁻¹ E ≤
      nonnegRtoMeasure M S_x b lam δ E :=
  (nonnegRtoMeasure_eq_multivariateGaussian_of_subset_posOrthant M hS b hlam hδ hE hsub).symm.le

/-- On every measurable subset `E ⊆ {x | ∀ i, 0 ≤ x i}` of the closed nonnegative orthant,
`nonnegRtoMeasure` dominates the unconstrained Gaussian posterior via boundary mass transport. -/
theorem multivariateGaussian_le_nonnegRtoMeasure_of_subset_nonnegOrthant
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) (hsub : E ⊆ {x | ∀ i, 0 ≤ x i}) :
    multivariateGaussian
        ((rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b))
        (rtoPrecision M S_x lam δ)⁻¹ E ≤
      nonnegRtoMeasure M S_x b lam δ E := by
  rw [nonnegRtoMeasure_def, ← map_rtoSol_prod_stdGaussian M hS b hlam hδ,
    Measure.map_apply (measurable_nonnegRtoSol M S_x b lam δ) hE,
    Measure.map_apply (measurable_rtoSol_uncurry M S_x b lam δ) hE]
  refine measure_mono fun ξ hξ ↦ ?_
  simp only [mem_preimage] at hξ ⊢
  rwa [nonnegRtoSol_eq_rtoSol_of_nonneg M hS b hlam hδ (hsub hξ)]

/-- **Exact boundary mass conservation**: the probability mass assigned by `nonnegRtoMeasure` to
`{x | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0}` equals the unconstrained Gaussian posterior mass outside
`{x | ∀ i, 0 < x i}`. -/
theorem nonnegRtoMeasure_orthantBoundary_eq :
    nonnegRtoMeasure M S_x b lam δ {x | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0} =
      multivariateGaussian
        ((rtoPrecision M S_x lam δ)⁻¹.toEuclideanLin (lam • Mᵀ.toEuclideanLin b))
        (rtoPrecision M S_x lam δ)⁻¹ ({x | ∀ i, 0 < x i}ᶜ) := by
  rw [nonnegRtoMeasure_def, ← map_rtoSol_prod_stdGaussian M hS b hlam hδ,
    Measure.map_apply (measurable_nonnegRtoSol M S_x b lam δ) (measurableSet_orthantBoundary n),
    Measure.map_apply (measurable_rtoSol_uncurry M S_x b lam δ)
      (isOpen_posOrthant n).measurableSet.compl]
  congr 1; ext ξ; simp only [mem_preimage, mem_compl_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hnot_pos ↦ ?_⟩
  · rintro ⟨-, i, hi0⟩ hpos
    rw [nonnegRtoSol_eq_rtoSol_of_nonneg M hS b hlam hδ (fun j ↦ (hpos j).le)] at hi0
    exact (hpos i).ne' hi0
  · by_cases hnn : ∀ j, 0 ≤ rtoSol M S_x b lam δ ξ.1 ξ.2 j
    · rw [nonnegRtoSol_eq_rtoSol_of_nonneg M hS b hlam hδ hnn]
      push Not at hnot_pos; obtain ⟨i, hi⟩ := hnot_pos
      exact ⟨hnn, i, le_antisymm hi (hnn i)⟩
    · exact nonnegRtoSol_mem_orthantBoundary_of_not_nonneg M hS b hlam hδ hnn

end MixtureTransport

/-- In dimension `n = 1`, `nonnegRtoSol` is explicitly coordinatewise truncation `max (rtoSol) 0`
for every positive-definite `1 × 1` prior covariance `S_x`. -/
theorem nonnegRtoSol_fin_one (M : Matrix (Fin m) (Fin 1) ℝ) {S_x : Matrix (Fin 1) (Fin 1) ℝ}
    (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin 1)) :
    nonnegRtoSol M S_x b lam δ ξ_m ξ_n =
      WithLp.toLp 2 (fun i ↦ max (rtoSol M S_x b lam δ ξ_m ξ_n i) 0) := by
  symm
  set s := rtoSol M S_x b lam δ ξ_m ξ_n
  set x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i ↦ max (s i) 0)
  have hQ0 : 0 < rtoPrecision M S_x lam δ 0 0 := (posDef_rtoPrecision M hS hlam hδ).diag_pos
  have hg0 : ∀ i : Fin 1, rtoGrad M S_x b lam δ ξ_m ξ_n x i =
      rtoPrecision M S_x lam δ 0 0 * (max (s 0) 0 - s 0) := fun i ↦ by
    rw [Subsingleton.elim i 0, rtoGrad_eq_rtoPrecision_sub_rtoSol M hS b hlam hδ,
      ← toEuclideanCLM_apply, toEuclideanCLM_apply_apply, Fin.sum_univ_one]; rfl
  refine (eq_nonnegRtoSol_iff_kkt M hS b hlam hδ ξ_m ξ_n x).2 ⟨fun _ ↦ le_max_right _ _, ?_, ?_⟩
  · intro i; rw [hg0 i]; exact mul_nonneg hQ0.le (sub_nonneg.2 (le_max_left _ _))
  · intro i; rw [Subsingleton.elim i 0, hg0 0]
    change max (s 0) 0 * (rtoPrecision M S_x lam δ 0 0 * (max (s 0) 0 - s 0)) = 0
    rcases le_total 0 (s 0) with hs | hs
    · rw [max_eq_left hs, sub_self, mul_zero, mul_zero]
    · rw [max_eq_right hs, zero_mul]

/-- Explicit 1D coordinate formula `nonnegRtoSol M 1 b lam δ ξ_m ξ_n 0 = max (rtoSol ... 0) 0`. -/
theorem nonnegRtoSol_fin_one_one (M : Matrix (Fin m) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin 1)) :
    nonnegRtoSol M (1 : Matrix (Fin 1) (Fin 1) ℝ) b lam δ ξ_m ξ_n 0 =
      max (rtoSol M 1 b lam δ ξ_m ξ_n 0) 0 := by
  rw [nonnegRtoSol_fin_one M PosDef.one b hlam hδ]

/-! ### Beck–Teboulle FISTA on unconstrained and nonnegativity-constrained RTO -/

/-- Extended-real indicator functional of `{x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthantIndicator (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  @ite EReal (∀ i : Fin n, 0 ≤ x i) (Classical.propDecidable _) 0 ⊤
/-- Defining `ite` formula for `nonnegOrthantIndicator`. -/
theorem nonnegOrthantIndicator_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    nonnegOrthantIndicator n x =
      @ite EReal (∀ i : Fin n, 0 ≤ x i) (Classical.propDecidable _) 0 ⊤ := by rfl
@[simp, grind =] theorem nonnegOrthantIndicator_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    nonnegOrthantIndicator n x = 0 ↔ ∀ i, 0 ≤ x i := by
  classical rw [nonnegOrthantIndicator_def]; split_ifs with h <;> simp [h]
@[simp, grind =] theorem nonnegOrthantIndicator_eq_top_iff {x : EuclideanSpace ℝ (Fin n)} :
    nonnegOrthantIndicator n x = ⊤ ↔ ¬ ∀ i, 0 ≤ x i := by
  classical rw [nonnegOrthantIndicator_def]; split_ifs with h <;> simp [h]
@[simp] theorem nonnegOrthantIndicator_ne_bot (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    nonnegOrthantIndicator n x ≠ ⊥ := by
  classical rw [nonnegOrthantIndicator_def]; split_ifs <;> simp

private lemma isProper_nonnegOrthantIndicator (n : ℕ) :
    TauCeti.IsProper (nonnegOrthantIndicator n) :=
  TauCeti.isProper_iff.2 ⟨nonnegOrthantIndicator_ne_bot n, 0, by simp⟩

private lemma lowerSemicontinuous_nonnegOrthantIndicator (n : ℕ) :
    LowerSemicontinuous (nonnegOrthantIndicator n) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ ?_
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · rw [show nonnegOrthantIndicator n ⁻¹' Set.Iic ⊤ = Set.univ by ext; simp]; exact isClosed_univ
  · rcases le_or_gt (0 : EReal) y with hy0 | hy0
    · have hset : nonnegOrthantIndicator n ⁻¹' Set.Iic y =
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} := by
        ext x; classical
        simp only [mem_preimage, mem_Iic, nonnegOrthantIndicator_def, Set.mem_ofPred_eq]
        split_ifs with hx <;> simp [hx, hy0, hy_top]
      rw [hset]; exact isClosed_nonnegOrthant n
    · have hset : nonnegOrthantIndicator n ⁻¹' Set.Iic y = ∅ := by
        ext x; classical
        simp only [mem_preimage, mem_Iic, nonnegOrthantIndicator_def, mem_empty_iff_false,
          iff_false]
        split_ifs <;> simp [not_le_of_gt hy0, hy_top]
      rw [hset]; exact isClosed_empty

private lemma convex_epigraph_nonnegOrthantIndicator (n : ℕ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | nonnegOrthantIndicator n p.1 ≤ p.2} := by
  classical
  have hconv : ConvexOn ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} (fun _ ↦ (0 : ℝ)) :=
    ⟨convex_nonnegOrthant n, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  have hset : {p : EuclideanSpace ℝ (Fin n) × ℝ | nonnegOrthantIndicator n p.1 ≤ p.2} =
      {p : EuclideanSpace ℝ (Fin n) × ℝ |
        (if p.1 ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} then ((0 : ℝ) : EReal) else ⊤) ≤
          p.2} := by
    ext p; simp only [Set.mem_ofPred_eq, nonnegOrthantIndicator_def]; split_ifs <;> rfl
  rw [hset]; exact TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv

/-- Explicit coordinatewise projection formula for `proximalMap (nonnegOrthantIndicator n) γ`. -/
theorem proximalMap_nonnegOrthantIndicator {γ : ℝ≥0} (hγ : 0 < γ) (z : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (nonnegOrthantIndicator n) γ z =
      WithLp.toLp 2 (fun i ↦ max (z i) 0) := by
  symm
  set p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ max (z i) 0)
  have hp_top : nonnegOrthantIndicator n p ≠ ⊤ := by
    rw [Ne, nonnegOrthantIndicator_eq_top_iff, not_not]; exact fun i ↦ le_max_right (z i) 0
  have hp_zero : (nonnegOrthantIndicator n p).toReal = 0 := by
    rw [nonnegOrthantIndicator_eq_zero_iff.2 fun i ↦ le_max_right (z i) 0]; rfl
  refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_nonnegOrthantIndicator n) (convex_epigraph_nonnegOrthantIndicator n)
    (lowerSemicontinuous_nonnegOrthantIndicator n) hγ).2 ?_
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    (isProper_nonnegOrthantIndicator n) (convex_epigraph_nonnegOrthantIndicator n) hγ]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ _)
    (nonnegOrthantIndicator_ne_bot n) hp_top).2 fun y hy ↦ ?_
  have hy_nn : ∀ i, 0 ≤ y i := by rwa [Ne, nonnegOrthantIndicator_eq_top_iff, not_not] at hy
  rw [hp_zero, nonnegOrthantIndicator_eq_zero_iff.2 hy_nn, EReal.toReal_zero, zero_add,
    innerₗ_apply_apply, real_inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (NNReal.coe_nonneg γ)) ?_
  rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  change (z i - max (z i) 0) * (y i - max (z i) 0) ≤ 0
  rcases le_total 0 (z i) with hz | hz
  · rw [max_eq_left hz, sub_self, zero_mul]
  · rw [max_eq_right hz, sub_zero, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg hz (hy_nn i)

/-- Spectral operator-norm Lipschitz constant `‖(λ Mᵀ M + δ Σ_x⁻¹).toEuclideanCLM‖` of `rtoGrad`. -/
def rtoGradLip (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (lam δ : ℝ) : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)‖
/-- Defining formula for `rtoGradLip`. -/
theorem rtoGradLip_def (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (lam δ : ℝ) :
    rtoGradLip M S_x lam δ = ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)‖ := by rfl
@[simp, grind =] theorem rtoGradLip_zero_weights (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) : rtoGradLip M S_x 0 0 = 0 := by
  simp [rtoGradLip_def, rtoPrecision_def]

/-- Positivity `0 < rtoGradLip M S_x lam δ` when `0 < n`, `S_x.PosDef`, `0 < lam`, `0 < δ`. -/
theorem rtoGradLip_pos (hn : 0 < n) (M : Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) : 0 < rtoGradLip M S_x lam δ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [e₀, EuclideanSpace.single]
    nlinarith [norm_nonneg e₀]
  have hdiag : 0 < rtoPrecision M S_x lam δ i₀ i₀ := (posDef_rtoPrecision M hS hlam hδ).diag_pos
  set LQ := toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)
  have hinner : rtoPrecision M S_x lam δ i₀ i₀ =
      ⟪e₀, (rtoPrecision M S_x lam δ).toEuclideanLin e₀⟫ := by
    rw [← toEuclideanCLM_apply, PiLp.inner_apply]
    simp [e₀, EuclideanSpace.single, PiLp.ofLp_single]
  have hle : ⟪e₀, (rtoPrecision M S_x lam δ).toEuclideanLin e₀⟫ ≤ rtoGradLip M S_x lam δ := by
    rw [rtoGradLip_def, ← toEuclideanCLM_apply]
    calc ⟪e₀, LQ e₀⟫ ≤ ‖e₀‖ * ‖LQ e₀‖ := real_inner_le_norm _ _
      _ ≤ ‖e₀‖ * (‖LQ‖ * ‖e₀‖) := mul_le_mul_of_nonneg_left (LQ.le_opNorm e₀) (norm_nonneg e₀)
      _ = ‖LQ‖ := by rw [he₀_norm]; ring
  linarith

/-- For `0 < n`, `τ ≤ 1 / rtoGradLip M S_x lam δ ↔ τ * rtoGradLip M S_x lam δ ≤ 1`. -/
theorem le_one_div_rtoGradLip_iff (hn : 0 < n) (M : Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) {lam δ τ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) :
    τ ≤ 1 / rtoGradLip M S_x lam δ ↔ τ * rtoGradLip M S_x lam δ ≤ 1 :=
  le_div_iff₀ (rtoGradLip_pos hn M hS hlam hδ)

/-- Gradient Lipschitz inequality `‖rtoGrad x - rtoGrad y‖ ≤ rtoGradLip * ‖x - y‖`. -/
theorem norm_rtoGrad_sub_le (M : Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n x y : EuclideanSpace ℝ (Fin n)) :
    ‖rtoGrad M S_x b lam δ ξ_m ξ_n x - rtoGrad M S_x b lam δ ξ_m ξ_n y‖ ≤
      rtoGradLip M S_x lam δ * ‖x - y‖ := by
  rw [rtoGrad_eq_rtoPrecision_sub_rtoSol M hS b hlam hδ ξ_m ξ_n x,
    rtoGrad_eq_rtoPrecision_sub_rtoSol M hS b hlam hδ ξ_m ξ_n y, ← map_sub,
    show (x - rtoSol M S_x b lam δ ξ_m ξ_n) - (y - rtoSol M S_x b lam δ ξ_m ξ_n) = x - y by abel,
    ← toEuclideanCLM_apply, rtoGradLip_def]
  exact (toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)).le_opNorm (x - y)

section FistaDefs

variable (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
  (ξ_n : EuclideanSpace ℝ (Fin n))

/-- Warm-started unconstrained FISTA iterate sequence on `rtoObj` (`ψ = 0`). -/
def rtoFistaIter (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.fistaX (rtoGrad M S_x b lam δ ξ_m ξ_n) 0 τ.toNNReal TauCeti.nesterovWeight x₀ k
/-- Defining formula for `rtoFistaIter`. -/
theorem rtoFistaIter_def (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    rtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k =
      TauCeti.fistaX (rtoGrad M S_x b lam δ ξ_m ξ_n) 0 τ.toNNReal TauCeti.nesterovWeight x₀ k := by
  rfl
@[simp, grind =] theorem rtoFistaIter_zero (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    rtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ 0 = x₀ := by rfl

/-- Warm-started nonnegativity-constrained FISTA iterate sequence on `rtoObj`. -/
def nonnegRtoFistaIter (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  TauCeti.fistaX (rtoGrad M S_x b lam δ ξ_m ξ_n) (nonnegOrthantIndicator n)
    τ.toNNReal TauCeti.nesterovWeight x₀ k
/-- Defining formula for `nonnegRtoFistaIter`. -/
theorem nonnegRtoFistaIter_def (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k =
      TauCeti.fistaX (rtoGrad M S_x b lam δ ξ_m ξ_n) (nonnegOrthantIndicator n)
        τ.toNNReal TauCeti.nesterovWeight x₀ k := by rfl
@[simp, grind =] theorem nonnegRtoFistaIter_zero (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ 0 = x₀ := by rfl

/-- Every primal iterate `nonnegRtoFistaIter ... k` (`1 ≤ k`, `0 < τ`) is nonnegative. -/
theorem nonnegRtoFistaIter_nonneg {τ : ℝ} (hτ : 0 < τ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (i : Fin n) : 0 ≤ nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hne := TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq
    (isProper_nonnegOrthantIndicator n) (lowerSemicontinuous_nonnegOrthantIndicator n)
    (convex_epigraph_nonnegOrthantIndicator n) (Real.toNNReal_pos.2 hτ)
    (TauCeti.isAcceleratedProxGradSeq_fista (rtoGrad M S_x b lam δ ξ_m ξ_n)
      (nonnegOrthantIndicator n) τ.toNNReal TauCeti.isNesterovWeightSeq_nesterovWeight x₀) j
  rw [← nonnegRtoFistaIter_def, Ne, nonnegOrthantIndicator_eq_top_iff, not_not] at hne
  exact hne i

/-- Global nonnegativity across all `k : ℕ` holds iff the warm-start `x₀` is nonnegative. -/
theorem forall_nonnegRtoFistaIter_nonneg_iff {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ k i, 0 ≤ nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k i) ↔ ∀ i, 0 ≤ x₀ i :=
  ⟨fun h i ↦ by simpa using h 0 i, fun hx₀ k i ↦
    (Nat.eq_zero_or_pos k).elim (fun h0 ↦ h0 ▸ hx₀ i)
      (fun hk ↦ nonnegRtoFistaIter_nonneg M S_x b lam δ ξ_m ξ_n hτ x₀ hk i)⟩

end FistaDefs

section FistaConvergence

private lemma norm_sub_le_of_coercive_rate {C τ d₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hd₀ : 0 ≤ d₀)
    (k : ℕ) {err : ℝ} (herr_sq : err ^ 2 ≤ 2 * C * (2 * d₀ ^ 2 / (τ * ((k : ℝ) + 2) ^ 2))) :
    err ≤ 2 * Real.sqrt (C / τ) * d₀ / ((k : ℝ) + 2) := by
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hsq : err ^ 2 ≤ (2 * Real.sqrt (C / τ) * d₀ / ((k : ℝ) + 2)) ^ 2 := by
    refine herr_sq.trans_eq ?_
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hC hτ.le)]
    field_simp [hτ.ne', hk2]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma tendsto_of_succ_norm_le_div_add_two {iter : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hbnd : ∀ k : ℕ, ‖iter (k + 1) - xStar‖ ≤ C / ((k : ℝ) + 2)) :
    Tendsto iter atTop (𝓝 xStar) := by
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbnd ?_
  have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).const_mul C
  rw [mul_zero] at h2
  exact h2.congr fun k ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring

private lemma rtoObj_smooth_bound (M : Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n w y : EuclideanSpace ℝ (Fin n)) :
    rtoObj M S_x b lam δ ξ_m ξ_n w ≤
      rtoObj M S_x b lam δ ξ_m ξ_n y + ⟪rtoGrad M S_x b lam δ ξ_m ξ_n y, w - y⟫ +
        rtoGradLip M S_x lam δ / 2 * ‖w - y‖ ^ 2 := by
  have ht := rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n w y
  set LQ := toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)
  have hq : ⟪w - y, (rtoPrecision M S_x lam δ).toEuclideanLin (w - y)⟫ ≤
      rtoGradLip M S_x lam δ * ‖w - y‖ ^ 2 := by
    rw [rtoGradLip_def, ← toEuclideanCLM_apply]
    calc ⟪w - y, LQ (w - y)⟫ ≤ ‖w - y‖ * ‖LQ (w - y)‖ := real_inner_le_norm _ _
      _ ≤ ‖w - y‖ * (‖LQ‖ * ‖w - y‖) :=
          mul_le_mul_of_nonneg_left (LQ.le_opNorm _) (norm_nonneg _)
      _ = ‖LQ‖ * ‖w - y‖ ^ 2 := by ring
  linarith

variable (M : Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
  (b : EuclideanSpace ℝ (Fin m)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
  (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n))
include hS hlam hδ

private lemma rtoObj_conv_bound (y z : EuclideanSpace ℝ (Fin n)) :
    rtoObj M S_x b lam δ ξ_m ξ_n y + ⟪rtoGrad M S_x b lam δ ξ_m ξ_n y, z - y⟫ ≤
      rtoObj M S_x b lam δ ξ_m ξ_n z := by
  linarith [rtoObj_sub_eq_inner_rtoGrad_add M hS b lam δ ξ_m ξ_n z y,
    inner_rtoPrecision_nonneg M hS hlam.le hδ.le (z - y)]

/-- **Explicit `O(1 / (k + 2)^2)` FISTA objective suboptimality bound** on the unconstrained RTO
problem. -/
theorem rtoObj_rtoFistaIter_succ_sub_le {τ : ℝ} (hτ : 0 < τ)
    (hτ_le : τ * rtoGradLip M S_x lam δ ≤ 1) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    rtoObj M S_x b lam δ ξ_m ξ_n (rtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ (k + 1)) -
        rtoObj M S_x b lam δ ξ_m ξ_n (rtoSol M S_x b lam δ ξ_m ξ_n) ≤
      2 * ‖x₀ - rtoSol M S_x b lam δ ξ_m ξ_n‖ ^ 2 / (τ * ((k : ℝ) + 2) ^ 2) := by
  have hψ_prop : TauCeti.IsProper (0 : EuclideanSpace ℝ (Fin n) → EReal) :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hψ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (0 : EReal) ≤ p.2} :=
    fun _ hp₁ _ hp₂ _ _ ha hc _ ↦ by
      simp only [Set.mem_ofPred_eq, EReal.coe_nonneg] at hp₁ hp₂ ⊢
      exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hc hp₂)
  have hγL : (τ.toNNReal : ℝ) * rtoGradLip M S_x lam δ ≤ 1 := by rwa [Real.coe_toNNReal τ hτ.le]
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    hψ_prop continuous_const.lowerSemicontinuous hψ_conv (Real.toNNReal_pos.2 hτ)
    (rtoObj_smooth_bound M hS b lam δ ξ_m ξ_n) (rtoObj_conv_bound M hS b hlam hδ ξ_m ξ_n) hγL
    (TauCeti.isAcceleratedProxGradSeq_fista (rtoGrad M S_x b lam δ ξ_m ξ_n) 0 τ.toNNReal
      TauCeti.isNesterovWeightSeq_nesterovWeight x₀)
    (z := rtoSol M S_x b lam δ ξ_m ξ_n) (EReal.coe_ne_top 0) (Nat.le_add_left 1 k)
  simpa only [TauCeti.compositeObj_zero_right, TauCeti.fistaX_zero, Real.coe_toNNReal τ hτ.le,
    ← rtoFistaIter_def, Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    using hrate

/-- **Explicit `O(1 / (k + 2)^2)` FISTA objective suboptimality bound** on the
nonnegativity-constrained RTO problem. -/
theorem rtoObj_nonnegRtoFistaIter_succ_sub_le {τ : ℝ} (hτ : 0 < τ)
    (hτ_le : τ * rtoGradLip M S_x lam δ ≤ 1) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    rtoObj M S_x b lam δ ξ_m ξ_n (nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ (k + 1)) -
        rtoObj M S_x b lam δ ξ_m ξ_n (nonnegRtoSol M S_x b lam δ ξ_m ξ_n) ≤
      2 * ‖x₀ - nonnegRtoSol M S_x b lam δ ξ_m ξ_n‖ ^ 2 / (τ * ((k : ℝ) + 2) ^ 2) := by
  have hγL : (τ.toNNReal : ℝ) * rtoGradLip M S_x lam δ ≤ 1 := by rwa [Real.coe_toNNReal τ hτ.le]
  have hz_top : nonnegOrthantIndicator n (nonnegRtoSol M S_x b lam δ ξ_m ξ_n) ≠ ⊤ := by
    rw [Ne, nonnegOrthantIndicator_eq_top_iff, not_not]
    exact nonnegRtoSol_nonneg M S_x b lam δ ξ_m ξ_n
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (isProper_nonnegOrthantIndicator n) (lowerSemicontinuous_nonnegOrthantIndicator n)
    (convex_epigraph_nonnegOrthantIndicator n) (Real.toNNReal_pos.2 hτ)
    (rtoObj_smooth_bound M hS b lam δ ξ_m ξ_n) (rtoObj_conv_bound M hS b hlam hδ ξ_m ξ_n) hγL
    (TauCeti.isAcceleratedProxGradSeq_fista (rtoGrad M S_x b lam δ ξ_m ξ_n)
      (nonnegOrthantIndicator n) τ.toNNReal TauCeti.isNesterovWeightSeq_nesterovWeight x₀)
    hz_top (Nat.le_add_left 1 k)
  have hxk_zero : nonnegOrthantIndicator n
      (nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ (k + 1)) = 0 :=
    nonnegOrthantIndicator_eq_zero_iff.2
      (nonnegRtoFistaIter_nonneg M S_x b lam δ ξ_m ξ_n hτ x₀ (Nat.le_add_left 1 k))
  have hz_zero : nonnegOrthantIndicator n (nonnegRtoSol M S_x b lam δ ξ_m ξ_n) = 0 :=
    nonnegOrthantIndicator_eq_zero_iff.2 (nonnegRtoSol_nonneg M S_x b lam δ ξ_m ξ_n)
  rw [← nonnegRtoFistaIter_def, TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    hxk_zero, hz_zero, EReal.toReal_zero, add_zero, add_zero, TauCeti.fistaX_zero,
    Real.coe_toNNReal τ hτ.le, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hrate
  exact hrate

/-- **Strong-convexity `O(1 / (k + 2))` Euclidean iterate rate** for unconstrained FISTA around
`rtoSol`. -/
theorem norm_rtoFistaIter_succ_sub_le {τ : ℝ} (hτ : 0 < τ)
    (hτ_le : τ * rtoGradLip M S_x lam δ ≤ 1) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖rtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ (k + 1) - rtoSol M S_x b lam δ ξ_m ξ_n‖ ≤
      2 * Real.sqrt (‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖ / τ) *
        ‖x₀ - rtoSol M S_x b lam δ ξ_m ξ_n‖ / ((k : ℝ) + 2) := by
  set xk := rtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ (k + 1)
  set xStar := rtoSol M S_x b lam δ ξ_m ξ_n
  set C := ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  have hcoer := norm_sq_le_opNorm_inv_rtoPrecision_mul_inner M hS hlam hδ (xk - xStar)
  have hex := rtoObj_sub_rtoObj_rtoSol M hS b hlam hδ ξ_m ξ_n xk
  have hobj := rtoObj_rtoFistaIter_succ_sub_le M hS b hlam hδ ξ_m ξ_n hτ hτ_le x₀ k
  refine norm_sub_le_of_coercive_rate hC_nn hτ (norm_nonneg _) k ?_
  linarith [mul_le_mul_of_nonneg_left (le_of_eq hex.symm) (mul_nonneg zero_le_two hC_nn),
    mul_le_mul_of_nonneg_left hobj (mul_nonneg zero_le_two hC_nn)]

/-- **Strong-convexity `O(1 / (k + 2))` Euclidean iterate rate** for nonnegativity-constrained
FISTA around `nonnegRtoSol`. -/
theorem norm_nonnegRtoFistaIter_succ_sub_le {τ : ℝ} (hτ : 0 < τ)
    (hτ_le : τ * rtoGradLip M S_x lam δ ≤ 1) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ (k + 1) -
        nonnegRtoSol M S_x b lam δ ξ_m ξ_n‖ ≤
      2 * Real.sqrt (‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖ / τ) *
        ‖x₀ - nonnegRtoSol M S_x b lam δ ξ_m ξ_n‖ / ((k : ℝ) + 2) := by
  set xk := nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ (k + 1)
  set xStar := nonnegRtoSol M S_x b lam δ ξ_m ξ_n
  set C := ‖toEuclideanCLM (𝕜 := ℝ) (rtoPrecision M S_x lam δ)⁻¹‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  have hxk_nn := nonnegRtoFistaIter_nonneg M S_x b lam δ ξ_m ξ_n hτ x₀ (Nat.le_add_left 1 k)
  have hcoer := norm_sq_le_opNorm_inv_rtoPrecision_mul_inner M hS hlam hδ (xk - xStar)
  have hgrow := half_inner_rtoPrecision_sub_nonnegRtoSol_le M hS b hlam hδ ξ_m ξ_n hxk_nn
  have hobj := rtoObj_nonnegRtoFistaIter_succ_sub_le M hS b hlam hδ ξ_m ξ_n hτ hτ_le x₀ k
  refine norm_sub_le_of_coercive_rate hC_nn hτ (norm_nonneg _) k ?_
  linarith [mul_le_mul_of_nonneg_left hgrow (mul_nonneg zero_le_two hC_nn),
    mul_le_mul_of_nonneg_left hobj (mul_nonneg zero_le_two hC_nn)]

/-- **Exact asymptotic convergence of unconstrained FISTA** to `rtoSol` as `k → ∞`. -/
theorem tendsto_rtoFistaIter {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ * rtoGradLip M S_x lam δ ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ rtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k)
      atTop (𝓝 (rtoSol M S_x b lam δ ξ_m ξ_n)) :=
  tendsto_of_succ_norm_le_div_add_two
    (norm_rtoFistaIter_succ_sub_le M hS b hlam hδ ξ_m ξ_n hτ hτ_le x₀)

/-- **Exact asymptotic convergence of nonnegativity-constrained FISTA** to `nonnegRtoSol` as
`k → ∞`. -/
theorem tendsto_nonnegRtoFistaIter {τ : ℝ} (hτ : 0 < τ)
    (hτ_le : τ * rtoGradLip M S_x lam δ ≤ 1) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k)
      atTop (𝓝 (nonnegRtoSol M S_x b lam δ ξ_m ξ_n)) :=
  tendsto_of_succ_norm_le_div_add_two
    (norm_nonnegRtoFistaIter_succ_sub_le M hS b hlam hδ ξ_m ξ_n hτ hτ_le x₀)

end FistaConvergence

end ProbabilityTheory.BayesianCT
