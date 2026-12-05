module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Guarda, Sean Qian, "Statistical
   inference of travelers' route choice preferences with system-level data", arXiv:2204.10964
   (v1), https://arxiv.org/abs/2204.10964. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10964.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Algebra.Order.Star.Real

/-!
# Statistical Inference, Second Derivatives, and Identifiability for Exogenous LUE

This module formalizes the analytical derivatives, Jacobian rank condition, NLLS asymptotic
covariance algebra, OLS-NLLS Taylor linearization, hypothesis test statistics, and no-error
existence and uniqueness results for the exogenous Logit Utility Estimation (LUE) problem
(Sections 4.2–4.5 and Appendices A.3.3, A.4.2–A.4.3 of Guarda and Qian, arXiv:2204.10964v1).

## Main declarations

* `ExogenousLUE.linkFlowJacobian`, `ExogenousLUE.partialDeriv_lueObjective_eq_two_mulVec`,
  `ExogenousLUE.fderiv_lueObjective_eq_zero_iff`: Jacobian and NLLS first-order optimality.
* `ExogenousLUE.hasDerivAt_partialDeriv_pathProb_slice`,
  `ExogenousLUE.hasDerivAt_partialDeriv_linkFlow_slice`,
  `ExogenousLUE.hasDerivAt_partialDeriv_lueObjective_slice`: exact second-order slices.
* `posDef_transpose_mul_self_of_injective`, `injective_mulVec_iff_rank_eq_card`,
  `ExogenousLUE.posDef_transpose_mul_linkFlowJacobian`,
  `transpose_mulVec_eq_zero_iff_of_square_full_rank`, `exists_nonzero_ker_transpose_of_tall`:
  Jacobian rank condition and positive definiteness.
* `asymptoticCov_spherical_eq`, `ExogenousLUE.linkFlow_hasFDerivAt_jacobian`,
  `ExogenousLUE.ols_linearization_isLittleO`, `ExogenousLUE.estimatedVariance`,
  `ExogenousLUE.tStatistic`, `ExogenousLUE.fStatistic`: covariance algebra, OLS-NLLS
  linearization, and test statistics.
* `ExogenousLUE.existence_global_min_no_error`,
  `ExogenousLUE.uniqueness_global_min_no_error_of_injective`,
  `ExogenousLUE.uniqueness_global_min_no_error_1d`,
  `ExogenousLUE.uniqueness_global_min_no_error_of_strictMonoOp`: no-error global optimality.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_10964

open scoped BigOperators Matrix Topology
open Finset

section FirstAndSecondDerivatives

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- The Jacobian matrix `D_θ x(θ) ∈ ℝ^{|A^o| × |D|}` of the observed predicted link flow vector
with respect to the utility parameter vector `θ`
(Section `ssec:nlls-estimator`, Appendix `appendix:sssec:gradients`). -/
noncomputable def ExogenousLUE.linkFlowJacobian (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    Matrix {a // a ∈ M.obsLinks} D ℝ :=
  Matrix.of fun a d => partialDeriv (fun θ' => M.linkFlow θ' a.1) θ d

lemma ExogenousLUE.linkFlowJacobian_def (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    M.linkFlowJacobian θ =
      Matrix.of fun a d => partialDeriv (fun θ' => M.linkFlow θ' a.1) θ d := by
  rfl

/-- Entrywise evaluation of `ExogenousLUE.linkFlowJacobian`. -/
lemma ExogenousLUE.linkFlowJacobian_apply (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (a : {a // a ∈ M.obsLinks}) (d : D) :
    M.linkFlowJacobian θ a d = partialDeriv (fun θ' => M.linkFlow θ' a.1) θ d := by
  rfl

/-- Exact matrix-vector form of the partial derivative of the NLLS objective
`∂ℓ/∂θ_d = 2 ([D_θ x(θ)]ᵀ (x(θ) - x̄))_d`
(Appendix `appendix:sssec:gradients`, Eq. (1520)). -/
theorem ExogenousLUE.partialDeriv_lueObjective_eq_two_mulVec (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) :
    partialDeriv M.lueObjective θ d =
      2 * ((M.linkFlowJacobian θ)ᵀ *ᵥ fun a => M.linkFlow θ a.1 - M.obsCount a.1) d := by
  rw [M.partialDeriv_lueObjective]
  congr 1
  rw [← Finset.sum_coe_sort M.obsLinks]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    ExogenousLUE.linkFlowJacobian_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- First-order necessary optimality condition for the NLLS objective
(Eq. `eq:first-order-optimality-condition-NLLS`): `∇ℓ(θ) = 0 ↔ [D_θ x(θ)]ᵀ (x(θ) - x̄) = 0`. -/
theorem ExogenousLUE.fderiv_lueObjective_eq_zero_iff (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    fderiv ℝ M.lueObjective θ = 0 ↔
      (M.linkFlowJacobian θ)ᵀ *ᵥ (fun a => M.linkFlow θ a.1 - M.obsCount a.1) = 0 := by
  rw [fderiv_eq_zero_iff_forall_partialDeriv_eq_zero (M.differentiable_lueObjective θ)]
  simp only [M.partialDeriv_lueObjective_eq_two_mulVec, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or, funext_iff, Pi.zero_apply]

/-- Residual form of the NLLS first-order optimality condition:
`∇ℓ(θ) = 0 ↔ [D_θ x(θ)]ᵀ (x̄ - x(θ)) = 0`. -/
theorem ExogenousLUE.fderiv_lueObjective_eq_zero_iff_residual (M : ExogenousLUE A W H D)
    (θ : D → ℝ) :
    fderiv ℝ M.lueObjective θ = 0 ↔
      (M.linkFlowJacobian θ)ᵀ *ᵥ (fun a => M.obsCount a.1 - M.linkFlow θ a.1) = 0 := by
  rw [M.fderiv_lueObjective_eq_zero_iff]
  have hneg : (fun a : {a // a ∈ M.obsLinks} => M.obsCount a.1 - M.linkFlow θ a.1) =
      -(fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1 - M.obsCount a.1) := by
    ext a
    simp only [Pi.neg_apply]
    ring
  rw [hneg, Matrix.mulVec_neg, neg_eq_zero]

private lemma update_update_apply {D' : Type*} [DecidableEq D']
    (θ : D' → ℝ) (d : D') (t s : ℝ) :
    Function.update (Function.update θ d t) d s = Function.update θ d s := by
  ext j
  by_cases hjd : j = d
  · subst hjd; simp
  · simp [Function.update_of_ne hjd]

private lemma partialDeriv_partialDeriv_at_update {D' : Type*} [DecidableEq D']
    (f : (D' → ℝ) → ℝ) (θ : D' → ℝ) (d : D') (t : ℝ) :
    partialDeriv (fun θ' => partialDeriv f θ' d) (Function.update θ d t) d =
      deriv (fun s => partialDeriv f (Function.update θ d s) d) t := by
  rw [partialDeriv_def, Function.update_self]
  congr 1
  funext s
  rw [coordSlice_apply, update_update_apply]

private lemma ExogenousLUE.hasDerivAt_pathProb_slice_eq (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (k : H) (t : ℝ) :
    HasDerivAt (fun s => M.pathProb (Function.update θ d s) k)
      (partialDeriv (fun θ' => M.pathProb θ' k) (Function.update θ d t) d) t := by
  rw [M.partialDeriv_pathProb]
  have h := M.hasDerivAt_pathProb_slice θ d k t
  have heq : coordSlice (fun θ' => M.pathProb θ' k) θ d =
      fun s => M.pathProb (Function.update θ d s) k := by
    funext s; simp [coordSlice_apply]
  rwa [heq] at h

/-- Exact second derivative of the path choice probability `p_h(θ)` along coordinate `d`
(Appendix `appendix:sssec:second-derivatives`, Eq. (1616)). -/
theorem ExogenousLUE.hasDerivAt_partialDeriv_pathProb_slice (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (h : H) (t : ℝ) :
    HasDerivAt (fun s => partialDeriv (fun θ' => M.pathProb θ' h) (Function.update θ d s) d)
      (∑ j ∈ M.pathsOf (M.od h),
        (partialDeriv (fun θ' => M.pathProb θ' h) (Function.update θ d t) d *
            M.pathProb (Function.update θ d t) j +
          M.pathProb (Function.update θ d t) h *
            partialDeriv (fun θ' => M.pathProb θ' j) (Function.update θ d t) d) *
          (M.pathAttr h d - M.pathAttr j d)) t := by
  have heq : (fun s => partialDeriv (fun θ' => M.pathProb θ' h) (Function.update θ d s) d) =
      fun s => M.pathProb (Function.update θ d s) h *
        ∑ j ∈ M.pathsOf (M.od h),
          M.pathProb (Function.update θ d s) j * (M.pathAttr h d - M.pathAttr j d) := by
    funext s
    exact M.partialDeriv_pathProb (Function.update θ d s) d h
  rw [heq]
  have h1 : HasDerivAt (fun s => M.pathProb (Function.update θ d s) h)
      (partialDeriv (fun θ'' => M.pathProb θ'' h) (Function.update θ d t) d) t :=
    M.hasDerivAt_pathProb_slice_eq θ d h t
  have h2 : HasDerivAt
      (fun s => ∑ j ∈ M.pathsOf (M.od h),
        M.pathProb (Function.update θ d s) j * (M.pathAttr h d - M.pathAttr j d))
      (∑ j ∈ M.pathsOf (M.od h),
        partialDeriv (fun θ'' => M.pathProb θ'' j) (Function.update θ d t) d *
          (M.pathAttr h d - M.pathAttr j d)) t :=
    HasDerivAt.fun_sum fun j _ =>
      (M.hasDerivAt_pathProb_slice_eq θ d j t).mul_const (M.pathAttr h d - M.pathAttr j d)
  refine (h1.mul h2).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Pointwise formula for the second partial derivative `∂²p_h/∂θ_d²` at `θ`
(Appendix `appendix:sssec:second-derivatives`, Eq. (1616)). -/
theorem ExogenousLUE.partialDeriv_partialDeriv_pathProb (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (h : H) :
    partialDeriv (fun θ' => partialDeriv (fun θ'' => M.pathProb θ'' h) θ' d) θ d =
      ∑ j ∈ M.pathsOf (M.od h),
        (partialDeriv (fun θ' => M.pathProb θ' h) θ d * M.pathProb θ j +
          M.pathProb θ h * partialDeriv (fun θ' => M.pathProb θ' j) θ d) *
          (M.pathAttr h d - M.pathAttr j d) := by
  have hd := M.hasDerivAt_partialDeriv_pathProb_slice θ d h (θ d)
  have hp := partialDeriv_partialDeriv_at_update (fun θ' => M.pathProb θ' h) θ d (θ d)
  simp only [Function.update_eq_self] at hp hd
  rw [hp, hd.deriv]

private lemma ExogenousLUE.hasDerivAt_partialDeriv_pathProb_slice_eq (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (h : H) (t : ℝ) :
    HasDerivAt (fun s => partialDeriv (fun θ' => M.pathProb θ' h) (Function.update θ d s) d)
      (partialDeriv (fun θ' => partialDeriv (fun θ'' => M.pathProb θ'' h) θ' d)
        (Function.update θ d t) d) t := by
  have hd := M.hasDerivAt_partialDeriv_pathProb_slice θ d h t
  rw [partialDeriv_partialDeriv_at_update, hd.deriv]
  exact hd

/-- Exact second derivative of the predicted link flow `x_a(θ)` along coordinate `d`
(Appendix `appendix:sssec:second-derivatives`, Eq. (1609)). -/
theorem ExogenousLUE.hasDerivAt_partialDeriv_linkFlow_slice (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (a : A) (t : ℝ) :
    HasDerivAt (fun s => partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d s) d)
      (∑ h : H, M.delta a h * (M.demand (M.od h) *
        partialDeriv (fun θ' => partialDeriv (fun θ'' => M.pathProb θ'' h) θ' d)
          (Function.update θ d t) d)) t := by
  have heq : (fun s => partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d s) d) =
      fun s => ∑ h : H, M.delta a h * (M.demand (M.od h) *
        partialDeriv (fun θ' => M.pathProb θ' h) (Function.update θ d s) d) := by
    funext s
    exact M.partialDeriv_linkFlow (Function.update θ d s) d a
  rw [heq]
  exact HasDerivAt.fun_sum fun h _ =>
    ((M.hasDerivAt_partialDeriv_pathProb_slice_eq θ d h t).const_mul
      (M.demand (M.od h))).const_mul (M.delta a h)

/-- Pointwise formula for the second partial derivative `∂²x_a/∂θ_d²` at `θ`
(Appendix `appendix:sssec:second-derivatives`, Eq. (1609)). -/
theorem ExogenousLUE.partialDeriv_partialDeriv_linkFlow (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (a : A) :
    partialDeriv (fun θ' => partialDeriv (fun θ'' => M.linkFlow θ'' a) θ' d) θ d =
      ∑ h : H, M.delta a h * (M.demand (M.od h) *
        partialDeriv (fun θ' => partialDeriv (fun θ'' => M.pathProb θ'' h) θ' d) θ d) := by
  have hd := M.hasDerivAt_partialDeriv_linkFlow_slice θ d a (θ d)
  have hp := partialDeriv_partialDeriv_at_update (fun θ' => M.linkFlow θ' a) θ d (θ d)
  simp only [Function.update_eq_self] at hp hd
  rw [hp, hd.deriv]

private lemma ExogenousLUE.hasDerivAt_linkFlow_slice_eq (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (a : A) (t : ℝ) :
    HasDerivAt (fun s => M.linkFlow (Function.update θ d s) a)
      (partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d t) d) t := by
  rw [M.partialDeriv_linkFlow]
  simp only [M.partialDeriv_pathProb]
  have h := M.hasDerivAt_linkFlow_slice θ d a t
  have heq : coordSlice (fun θ' => M.linkFlow θ' a) θ d =
      fun s => M.linkFlow (Function.update θ d s) a := by
    funext s; simp [coordSlice_apply]
  rwa [heq] at h

private lemma ExogenousLUE.hasDerivAt_partialDeriv_linkFlow_slice_eq (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (a : A) (t : ℝ) :
    HasDerivAt (fun s => partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d s) d)
      (partialDeriv (fun θ' => partialDeriv (fun θ'' => M.linkFlow θ'' a) θ' d)
        (Function.update θ d t) d) t := by
  have hd := M.hasDerivAt_partialDeriv_linkFlow_slice θ d a t
  rw [partialDeriv_partialDeriv_at_update, hd.deriv]
  exact hd

/-- Exact second derivative of the LUE objective `ℓ(θ)` along coordinate `d`
(Appendix `appendix:sssec:second-derivatives`, Eq. (1602)):
`∂²ℓ/∂θ_d² = 2 ∑_{a ∈ A^o} ((∂²x_a/∂θ_d²) (x_a - x̄_a) + (∂x_a/∂θ_d)^2)`. -/
theorem ExogenousLUE.hasDerivAt_partialDeriv_lueObjective_slice (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) (t : ℝ) :
    HasDerivAt (fun s => partialDeriv M.lueObjective (Function.update θ d s) d)
      (2 * ∑ a ∈ M.obsLinks,
        (partialDeriv (fun θ' => partialDeriv (fun θ'' => M.linkFlow θ'' a) θ' d)
            (Function.update θ d t) d *
          (M.linkFlow (Function.update θ d t) a - M.obsCount a) +
          (partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d t) d) ^ 2)) t := by
  have heq : (fun s => partialDeriv M.lueObjective (Function.update θ d s) d) =
      fun s => 2 * ∑ a ∈ M.obsLinks,
        (M.linkFlow (Function.update θ d s) a - M.obsCount a) *
          partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d s) d := by
    funext s
    exact M.partialDeriv_lueObjective (Function.update θ d s) d
  rw [heq]
  have hsum : HasDerivAt
      (fun s => ∑ a ∈ M.obsLinks,
        (M.linkFlow (Function.update θ d s) a - M.obsCount a) *
          partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d s) d)
      (∑ a ∈ M.obsLinks,
        (partialDeriv (fun θ' => partialDeriv (fun θ'' => M.linkFlow θ'' a) θ' d)
            (Function.update θ d t) d *
          (M.linkFlow (Function.update θ d t) a - M.obsCount a) +
          (partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d t) d) ^ 2)) t := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have h1 := (M.hasDerivAt_linkFlow_slice_eq θ d a t).sub_const (M.obsCount a)
    have h2 := M.hasDerivAt_partialDeriv_linkFlow_slice_eq θ d a t
    refine (h1.mul h2).congr_deriv ?_
    ring
  exact hsum.const_mul 2

/-- Pointwise formula for the second partial derivative `∂²ℓ/∂θ_d²` at `θ`
(Appendix `appendix:sssec:second-derivatives`, Eq. (1602)). -/
theorem ExogenousLUE.partialDeriv_partialDeriv_lueObjective (M : ExogenousLUE A W H D)
    (θ : D → ℝ) (d : D) :
    partialDeriv (fun θ' => partialDeriv M.lueObjective θ' d) θ d =
      2 * ∑ a ∈ M.obsLinks,
        (partialDeriv (fun θ' => partialDeriv (fun θ'' => M.linkFlow θ'' a) θ' d) θ d *
          (M.linkFlow θ a - M.obsCount a) +
          (partialDeriv (fun θ' => M.linkFlow θ' a) θ d) ^ 2) := by
  have hd := M.hasDerivAt_partialDeriv_lueObjective_slice θ d (θ d)
  have hp := partialDeriv_partialDeriv_at_update M.lueObjective θ d (θ d)
  simp only [Function.update_eq_self] at hp hd
  rw [hp, hd.deriv]

end FirstAndSecondDerivatives

section JacobianRankAndPosDef

/-- If `J : Matrix n d ℝ` has injective `mulVec`, then `Jᵀ * J` is positive definite
(Proposition `prop:full-rank-jabobian`). -/
theorem posDef_transpose_mul_self_of_injective {n d : Type*} [Fintype n] [Fintype d]
    {J : Matrix n d ℝ} (hJ : Function.Injective J.mulVec) :
    (Jᵀ * J).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self J hJ

/-- If `J : Matrix n d ℝ` has injective `mulVec`, then `det (Jᵀ * J)` is a unit. -/
theorem isUnit_det_transpose_mul_self_of_injective {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq d] {J : Matrix n d ℝ} (hJ : Function.Injective J.mulVec) :
    IsUnit (Jᵀ * J).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_of_injective hJ).isUnit

/-- Equivalence between injectivity of `J.mulVec` and full column rank `J.rank = Fintype.card d`. -/
theorem injective_mulVec_iff_rank_eq_card {n d : Type*} [Fintype d] (J : Matrix n d ℝ) :
    Function.Injective J.mulVec ↔ J.rank = Fintype.card d := by
  have hlin : Function.Injective J.mulVec ↔ LinearMap.ker J.mulVecLin = ⊥ := by
    rw [← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot]
  rw [hlin]
  have hdim := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
  rw [Module.finrank_pi, ← Matrix.rank] at hdim
  constructor
  · intro hker
    rw [hker, finrank_bot, add_zero] at hdim
    exact hdim
  · intro hrank
    rw [hrank] at hdim
    have hker0 : Module.finrank ℝ (LinearMap.ker J.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0

/-- Full column rank forces `Fintype.card d ≤ Fintype.card n`. -/
theorem card_le_of_rank_eq_card {n d : Type*} [Fintype n] [Fintype d]
    {J : Matrix n d ℝ} (hJ : J.rank = Fintype.card d) :
    Fintype.card d ≤ Fintype.card n :=
  hJ ▸ Matrix.rank_le_card_height J

/-- For a square full-rank matrix `J : Matrix n n ℝ`, `Jᵀ *ᵥ r = 0 ↔ r = 0`. -/
theorem transpose_mulVec_eq_zero_iff_of_square_full_rank {n : Type*} [Fintype n]
    {J : Matrix n n ℝ} (hJ : J.rank = Fintype.card n) (r : n → ℝ) :
    Jᵀ *ᵥ r = 0 ↔ r = 0 := by
  have hJT : Jᵀ.rank = Fintype.card n := by
    rw [Matrix.rank_transpose, hJ]
  have hinj : Function.Injective Jᵀ.mulVec :=
    (injective_mulVec_iff_rank_eq_card Jᵀ).mpr hJT
  simpa using hinj.eq_iff' (Matrix.mulVec_zero Jᵀ)

/-- For any tall matrix `J : Matrix n d ℝ` with `card d < card n`, the transpose `Jᵀ` has a
nontrivial kernel (explaining why Appendix `ssec:existence-local-minima-small-network` cannot
deduce `r = 0` from `Jᵀ *ᵥ r = 0` alone when `n > d`). -/
theorem exists_nonzero_ker_transpose_of_tall {n d : Type*} [Fintype n] [Fintype d]
    (hnd : Fintype.card d < Fintype.card n) (J : Matrix n d ℝ) :
    ∃ r : n → ℝ, r ≠ 0 ∧ Jᵀ *ᵥ r = 0 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker Jᵀ.mulVecLin
  rw [Module.finrank_pi, ← Matrix.rank] at hdim
  have hr : Jᵀ.rank ≤ Fintype.card d := Matrix.rank_le_card_height Jᵀ
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Jᵀ.mulVecLin) := by omega
  have hne : LinearMap.ker Jᵀ.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨r, hr_ne, hr_mem⟩

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- Proposition `prop:full-rank-jabobian`: if the link-flow Jacobian `D_θ x(θ₀)` has full
column rank, then `(D_θ x(θ₀))ᵀ (D_θ x(θ₀))` is positive definite. -/
theorem ExogenousLUE.posDef_transpose_mul_linkFlowJacobian (M : ExogenousLUE A W H D)
    (θ₀ : D → ℝ) (hJ : (M.linkFlowJacobian θ₀).rank = Fintype.card D) :
    ((M.linkFlowJacobian θ₀)ᵀ * M.linkFlowJacobian θ₀).PosDef :=
  posDef_transpose_mul_self_of_injective ((injective_mulVec_iff_rank_eq_card _).mpr hJ)

/-- Under full column rank of `D_θ x(θ₀)`, `(D_θ x(θ₀))ᵀ (D_θ x(θ₀))` has a unit determinant
(nonsingular Hessian approximation in Assumption
`assumption:limit-distribution-hessian-approximation`). -/
theorem ExogenousLUE.isUnit_det_transpose_mul_linkFlowJacobian (M : ExogenousLUE A W H D)
    (θ₀ : D → ℝ) (hJ : (M.linkFlowJacobian θ₀).rank = Fintype.card D) :
    IsUnit ((M.linkFlowJacobian θ₀)ᵀ * M.linkFlowJacobian θ₀).det :=
  isUnit_det_transpose_mul_self_of_injective ((injective_mulVec_iff_rank_eq_card _).mpr hJ)

/-- Full column rank of `M.linkFlowJacobian θ₀` implies `Fintype.card D ≤ M.obsLinks.card`. -/
theorem ExogenousLUE.card_le_obsLinks_of_rank_eq_card (M : ExogenousLUE A W H D)
    (θ₀ : D → ℝ) (hJ : (M.linkFlowJacobian θ₀).rank = Fintype.card D) :
    Fintype.card D ≤ M.obsLinks.card := by
  simpa [Fintype.card_coe] using card_le_of_rank_eq_card hJ

end JacobianRankAndPosDef

section CovarianceTaylorAndTests

/-- Spherical-errors NLLS asymptotic sandwich covariance simplification:
if `A₀` is nonsingular and `B₀ = σ^2 • A₀`, then `A₀⁻¹ * B₀ * A₀⁻¹ = σ^2 • A₀⁻¹`
(Section `sec:inference-parameters`, `methodology.tex:1060-1063`). -/
theorem asymptoticCov_spherical_eq {D : Type*} [Fintype D] [DecidableEq D]
    {A₀ B₀ : Matrix D D ℝ} {σ : ℝ} (hA : IsUnit A₀.det) (hB : B₀ = σ ^ 2 • A₀) :
    A₀⁻¹ * B₀ * A₀⁻¹ = σ ^ 2 • A₀⁻¹ := by
  rw [hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul A₀ hA, Matrix.one_mul]

/-- Number of nonzero entries `‖θ‖₀` of a parameter vector `θ : D → ℝ`. -/
noncomputable def l0Norm {D : Type*} [Fintype D] (θ : D → ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun d => θ d ≠ 0).card

lemma l0Norm_def {D : Type*} [Fintype D] (θ : D → ℝ) :
    l0Norm θ = by classical exact (Finset.univ.filter fun d => θ d ≠ 0).card := by
  rfl

lemma l0Norm_le_card {D : Type*} [Fintype D] (θ : D → ℝ) : l0Norm θ ≤ Fintype.card D := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- Finite-sample sandwich covariance simplification for `A₀ = (D_θ x(θ₀))ᵀ (D_θ x(θ₀))`
under full column rank. -/
theorem ExogenousLUE.asymptoticCov_linkFlowJacobian_eq (M : ExogenousLUE A W H D)
    (θ₀ : D → ℝ) (σ : ℝ) (hJ : (M.linkFlowJacobian θ₀).rank = Fintype.card D) :
    let A₀ := (M.linkFlowJacobian θ₀)ᵀ * M.linkFlowJacobian θ₀;
    A₀⁻¹ * (σ ^ 2 • A₀) * A₀⁻¹ = σ ^ 2 • A₀⁻¹ :=
  asymptoticCov_spherical_eq (M.isUnit_det_transpose_mul_linkFlowJacobian θ₀ hJ) rfl

/-- The observed predicted link flow vector `θ ↦ (x_a(θ))_{a ∈ A^o}` has Fréchet derivative at
`θ₀` given by the continuous linear map induced by `M.linkFlowJacobian θ₀`
(Appendix `ssec:equivalence-ols-nlls`,
Eq. `eq:taylor-approximation-response-function-learning-problem`). -/
theorem ExogenousLUE.linkFlow_hasFDerivAt_jacobian (M : ExogenousLUE A W H D) (θ₀ : D → ℝ) :
    HasFDerivAt (fun θ : D → ℝ => fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (M.linkFlowJacobian θ₀))) θ₀ := by
  rw [hasFDerivAt_pi']
  intro a
  have hda := (M.differentiable_linkFlow a.1 θ₀).hasFDerivAt
  have hclm :
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {a // a ∈ M.obsLinks} => ℝ) a).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' (M.linkFlowJacobian θ₀))) =
        fderiv ℝ (fun θ : D → ℝ => M.linkFlow θ a.1) θ₀ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    rw [fderiv_apply_eq_sum_partialDeriv (M.differentiable_linkFlow a.1 θ₀)]
    simp [Matrix.mulVec, dotProduct, ExogenousLUE.linkFlowJacobian_apply]
  rw [hclm]
  exact hda

/-- Exact first-order Taylor expansion `x(θ) = x(θ₀) + J(θ₀)(θ - θ₀) + o(‖θ - θ₀‖)`
(Eq. `eq:taylor-approximation-response-function-learning-problem`). -/
theorem ExogenousLUE.linkFlow_taylor_isLittleO (M : ExogenousLUE A W H D) (θ₀ : D → ℝ) :
    (fun θ : D → ℝ => (fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1) -
      (fun a => M.linkFlow θ₀ a.1) - (M.linkFlowJacobian θ₀) *ᵥ (θ - θ₀))
      =o[𝓝 θ₀] (fun θ => θ - θ₀) := by
  simpa using (M.linkFlow_hasFDerivAt_jacobian θ₀).isLittleO

/-- Exact algebraic decomposition for the OLS-NLLS linearized regression equation
`ỹ - J(θ₀) θ = u + (x(θ) - x(θ₀) - J(θ₀)(θ - θ₀))` where `ỹ = y - x(θ₀) + J(θ₀) θ₀` and
`u = y - x(θ)` (Appendix `ssec:equivalence-ols-nlls`, Eq. `eq:ols-equivalence-learning-problem`). -/
theorem ExogenousLUE.ols_linearization_residual_eq (M : ExogenousLUE A W H D)
    (θ₀ θ : D → ℝ) (y : {a // a ∈ M.obsLinks} → ℝ) :
    let J := M.linkFlowJacobian θ₀;
    let yTilde := y - (fun a => M.linkFlow θ₀ a.1) + J *ᵥ θ₀;
    let x := fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1;
    let u := y - x;
    yTilde - J *ᵥ θ = u + (x - (fun a => M.linkFlow θ₀ a.1) - J *ᵥ (θ - θ₀)) := by
  intro J yTilde x u
  simp only [yTilde, u, Matrix.mulVec_sub]
  abel

/-- Asymptotic small-o equivalence of the linearized OLS residual `ỹ - J(θ₀) θ` and `u = y - x(θ)`
around `θ₀` (Eq. `eq:ols-equivalence-learning-problem`). -/
theorem ExogenousLUE.ols_linearization_isLittleO (M : ExogenousLUE A W H D)
    (θ₀ : D → ℝ) (y : {a // a ∈ M.obsLinks} → ℝ) :
    let J := M.linkFlowJacobian θ₀;
    let yTilde := y - (fun a => M.linkFlow θ₀ a.1) + J *ᵥ θ₀;
    (fun θ : D → ℝ =>
      yTilde - J *ᵥ θ - (y - fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1))
      =o[𝓝 θ₀] (fun θ => θ - θ₀) := by
  intro J yTilde
  have heq : (fun θ : D → ℝ =>
      yTilde - J *ᵥ θ - (y - fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1)) =
      fun θ => (fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1) -
        (fun a => M.linkFlow θ₀ a.1) - J *ᵥ (θ - θ₀) := by
    funext θ
    have h := M.ols_linearization_residual_eq θ₀ θ y
    simp only [yTilde, J] at h ⊢
    rw [h]
    abel
  rw [heq]
  exact M.linkFlow_taylor_isLittleO θ₀

/-- Estimated error variance `σ̂^2 = RSS(θ) / (|A^o| - |D|)`
(Eq. `eq:estimated-variance-nlls`). -/
noncomputable def ExogenousLUE.estimatedVariance (M : ExogenousLUE A W H D) (θ : D → ℝ) : ℝ :=
  M.lueObjective θ / ((M.obsLinks.card : ℝ) - (Fintype.card D : ℝ))

lemma ExogenousLUE.estimatedVariance_def (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    M.estimatedVariance θ =
      M.lueObjective θ / ((M.obsLinks.card : ℝ) - (Fintype.card D : ℝ)) := by
  rfl

lemma ExogenousLUE.estimatedVariance_nonneg (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (hcard : Fintype.card D < M.obsLinks.card) :
    0 ≤ M.estimatedVariance θ := by
  rw [ExogenousLUE.estimatedVariance_def]
  have hden : (0 : ℝ) < (M.obsLinks.card : ℝ) - (Fintype.card D : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hcard)
  exact div_nonneg (M.lueObjective_nonneg θ) hden.le

lemma ExogenousLUE.estimatedVariance_pos (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (hcard : Fintype.card D < M.obsLinks.card) (hpos : 0 < M.lueObjective θ) :
    0 < M.estimatedVariance θ := by
  rw [ExogenousLUE.estimatedVariance_def]
  exact div_pos hpos (sub_pos.mpr (Nat.cast_lt.mpr hcard))

/-- Estimated asymptotic covariance matrix `σ̂^2 (J(θ)ᵀ J(θ))⁻¹` for the NLLS estimator. -/
noncomputable def ExogenousLUE.estimatedCov (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    Matrix D D ℝ :=
  M.estimatedVariance θ • ((M.linkFlowJacobian θ)ᵀ * M.linkFlowJacobian θ)⁻¹

lemma ExogenousLUE.estimatedCov_def (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    M.estimatedCov θ =
      M.estimatedVariance θ • ((M.linkFlowJacobian θ)ᵀ * M.linkFlowJacobian θ)⁻¹ := by
  rfl

/-- Under full column rank and positive residual sum of squares, the estimated covariance matrix
`M.estimatedCov θ` is positive definite. -/
theorem ExogenousLUE.posDef_estimatedCov (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (hcard : Fintype.card D < M.obsLinks.card)
    (hJ : (M.linkFlowJacobian θ).rank = Fintype.card D)
    (hpos : 0 < M.lueObjective θ) :
    (M.estimatedCov θ).PosDef := by
  rw [ExogenousLUE.estimatedCov_def]
  exact (M.posDef_transpose_mul_linkFlowJacobian θ hJ).inv.smul
    (M.estimatedVariance_pos θ hcard hpos)

/-- Under full column rank and `|D| < |A^o|`, every diagonal variance entry `estimatedCov θ d d`
is nonnegative. -/
theorem ExogenousLUE.diag_estimatedCov_nonneg (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (hcard : Fintype.card D < M.obsLinks.card)
    (hJ : (M.linkFlowJacobian θ).rank = Fintype.card D) (d : D) :
    0 ≤ M.estimatedCov θ d d := by
  rw [ExogenousLUE.estimatedCov_def, Matrix.smul_apply, smul_eq_mul]
  have hdiag : 0 < (((M.linkFlowJacobian θ)ᵀ * M.linkFlowJacobian θ)⁻¹) d d :=
    (M.posDef_transpose_mul_linkFlowJacobian θ hJ).inv.diag_pos
  exact mul_nonneg (M.estimatedVariance_nonneg θ hcard) hdiag.le

/-- Under full column rank, `|D| < |A^o|`, and `0 < lueObjective θ`, every diagonal variance
entry `estimatedCov θ d d` is strictly positive. -/
theorem ExogenousLUE.diag_estimatedCov_pos (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (hcard : Fintype.card D < M.obsLinks.card)
    (hJ : (M.linkFlowJacobian θ).rank = Fintype.card D)
    (hpos : 0 < M.lueObjective θ) (d : D) :
    0 < M.estimatedCov θ d d :=
  (M.posDef_estimatedCov θ hcard hJ hpos).diag_pos

/-- NLLS t-statistic `T̄_{d, H_0} = (θ_d - θ₀) / √(Var(θ̂)_{d,d})`
(Section `ssec:hypothesis-testing`, `methodology.tex:1134`). -/
noncomputable def ExogenousLUE.tStatistic (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D)
    (θ₀ : ℝ) : ℝ :=
  (θ d - θ₀) / Real.sqrt (M.estimatedCov θ d d)

lemma ExogenousLUE.tStatistic_def (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D) (θ₀ : ℝ) :
    M.tStatistic θ d θ₀ = (θ d - θ₀) / Real.sqrt (M.estimatedCov θ d d) := by
  rfl

/-- Squared t-statistic identity `(T̄_{d, H_0})^2 = (θ_d - θ₀)^2 / estimatedCov θ d d` under
non-degeneracy (`|D| < |A^o|`, full column rank, and `0 < lueObjective θ`). -/
theorem ExogenousLUE.tStatistic_sq (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D) (θ₀ : ℝ)
    (hcard : Fintype.card D < M.obsLinks.card)
    (hJ : (M.linkFlowJacobian θ).rank = Fintype.card D) (hpos : 0 < M.lueObjective θ) :
    (M.tStatistic θ d θ₀) ^ 2 = (θ d - θ₀) ^ 2 / M.estimatedCov θ d d := by
  rw [ExogenousLUE.tStatistic_def, div_pow,
    Real.sq_sqrt (M.diag_estimatedCov_pos θ hcard hJ hpos d).le]

/-- Sign equivalence `0 ≤ tStatistic θ d θ₀ ↔ θ₀ ≤ θ d` under non-degeneracy. -/
theorem ExogenousLUE.tStatistic_nonneg_iff (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D)
    (θ₀ : ℝ) (hcard : Fintype.card D < M.obsLinks.card)
    (hJ : (M.linkFlowJacobian θ).rank = Fintype.card D) (hpos : 0 < M.lueObjective θ) :
    0 ≤ M.tStatistic θ d θ₀ ↔ θ₀ ≤ θ d := by
  rw [ExogenousLUE.tStatistic_def]
  have hsqrt : 0 < Real.sqrt (M.estimatedCov θ d d) :=
    Real.sqrt_pos.mpr (M.diag_estimatedCov_pos θ hcard hJ hpos d)
  rw [le_div_iff₀ hsqrt, zero_mul, sub_nonneg]

/-- NLLS F-statistic comparing restricted (`θ₁`) and unrestricted (`θ₂`) models
(Section `ssec:f-test`, Eq. `eq:f-statistic-model-comparison`). -/
noncomputable def ExogenousLUE.fStatistic (M : ExogenousLUE A W H D) (θ₁ θ₂ : D → ℝ) : ℝ :=
  ((M.lueObjective θ₁ - M.lueObjective θ₂) / ((l0Norm θ₂ : ℝ) - (l0Norm θ₁ : ℝ))) /
    (M.lueObjective θ₂ / ((M.obsLinks.card : ℝ) - (l0Norm θ₂ : ℝ)))

lemma ExogenousLUE.fStatistic_def (M : ExogenousLUE A W H D) (θ₁ θ₂ : D → ℝ) :
    M.fStatistic θ₁ θ₂ =
      ((M.lueObjective θ₁ - M.lueObjective θ₂) / ((l0Norm θ₂ : ℝ) - (l0Norm θ₁ : ℝ))) /
        (M.lueObjective θ₂ / ((M.obsLinks.card : ℝ) - (l0Norm θ₂ : ℝ))) := by
  rfl

/-- Nonnegativity of `fStatistic θ₁ θ₂` when the unrestricted model has positive residual sum of
squares, no larger RSS than the restricted model, and positive numerator/denominator degrees of
freedom. -/
theorem ExogenousLUE.fStatistic_nonneg (M : ExogenousLUE A W H D) (θ₁ θ₂ : D → ℝ)
    (hrss : M.lueObjective θ₂ ≤ M.lueObjective θ₁) (hpos : 0 < M.lueObjective θ₂)
    (hk₁₂ : l0Norm θ₁ < l0Norm θ₂) (hk₂n : l0Norm θ₂ < M.obsLinks.card) :
    0 ≤ M.fStatistic θ₁ θ₂ := by
  rw [ExogenousLUE.fStatistic_def]
  have hnum_diff : 0 ≤ M.lueObjective θ₁ - M.lueObjective θ₂ := sub_nonneg.mpr hrss
  have hden1 : (0 : ℝ) < (l0Norm θ₂ : ℝ) - (l0Norm θ₁ : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hk₁₂)
  have hden2 : (0 : ℝ) < (M.obsLinks.card : ℝ) - (l0Norm θ₂ : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hk₂n)
  exact div_nonneg (div_nonneg hnum_diff hden1.le) (div_nonneg hpos.le hden2.le)

/-- Strict positivity of `fStatistic θ₁ θ₂` when `lueObjective θ₂ < lueObjective θ₁` under the
same degree-of-freedom and positivity guards. -/
theorem ExogenousLUE.fStatistic_pos (M : ExogenousLUE A W H D) (θ₁ θ₂ : D → ℝ)
    (hrss : M.lueObjective θ₂ < M.lueObjective θ₁) (hpos : 0 < M.lueObjective θ₂)
    (hk₁₂ : l0Norm θ₁ < l0Norm θ₂) (hk₂n : l0Norm θ₂ < M.obsLinks.card) :
    0 < M.fStatistic θ₁ θ₂ := by
  rw [ExogenousLUE.fStatistic_def]
  have hnum_diff : 0 < M.lueObjective θ₁ - M.lueObjective θ₂ := sub_pos.mpr hrss
  have hden1 : (0 : ℝ) < (l0Norm θ₂ : ℝ) - (l0Norm θ₁ : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hk₁₂)
  have hden2 : (0 : ℝ) < (M.obsLinks.card : ℝ) - (l0Norm θ₂ : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hk₂n)
  exact div_pos (div_pos hnum_diff hden1) (div_pos hpos hden2)

end CovarianceTaylorAndTests

section NoErrorExistenceAndUniqueness

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

lemma ExogenousLUE.lueObjective_eq_zero_iff (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    M.lueObjective θ = 0 ↔ ∀ a ∈ M.obsLinks, M.linkFlow θ a = M.obsCount a := by
  rw [ExogenousLUE.lueObjective_def, Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _]
  simp [sub_eq_zero]

/-- Proposition `prop:existence-uncongested-network-no-error`: if there is no measurement error
(i.e. `∃ θstar, ∀ a ∈ A^o, x_a(θstar) = x̄_a`), then the LUE objective attains its global
minimum `0`. -/
theorem ExogenousLUE.existence_global_min_no_error (M : ExogenousLUE A W H D)
    (hnoerr : ∃ θstar : D → ℝ, ∀ a ∈ M.obsLinks, M.linkFlow θstar a = M.obsCount a) :
    ∃ θstar : D → ℝ, IsMinOn M.lueObjective Set.univ θstar ∧ M.lueObjective θstar = 0 := by
  rcases hnoerr with ⟨θstar, hθstar⟩
  have h0 : M.lueObjective θstar = 0 := (M.lueObjective_eq_zero_iff θstar).mpr hθstar
  refine ⟨θstar, fun θ _ => ?_, h0⟩
  rw [h0]
  exact M.lueObjective_nonneg θ

/-- In the zero-error regime, `θ` is a global minimizer of `M.lueObjective` iff `x_a(θ) = x̄_a`
for every observed link `a ∈ M.obsLinks`. -/
theorem ExogenousLUE.isMinOn_iff_eq_obsCount_of_exists (M : ExogenousLUE A W H D)
    (hnoerr : ∃ θstar : D → ℝ, ∀ a ∈ M.obsLinks, M.linkFlow θstar a = M.obsCount a)
    (θ : D → ℝ) :
    IsMinOn M.lueObjective Set.univ θ ↔ ∀ a ∈ M.obsLinks, M.linkFlow θ a = M.obsCount a := by
  constructor
  · intro hmin
    rcases hnoerr with ⟨θstar, hθstar⟩
    have hle : M.lueObjective θ ≤ M.lueObjective θstar := hmin (Set.mem_univ θstar)
    rw [(M.lueObjective_eq_zero_iff θstar).mpr hθstar] at hle
    exact (M.lueObjective_eq_zero_iff θ).mp (le_antisymm hle (M.lueObjective_nonneg θ))
  · intro hθ θ' _
    rw [(M.lueObjective_eq_zero_iff θ).mpr hθ]
    exact M.lueObjective_nonneg θ'

/-- Proposition `prop:uniqueness-uncongested-network-no-error` (injective response vector):
if `x(θstar) = x̄` on `A^o` and the observed flow map `θ ↦ (x_a(θ))_{a ∈ A^o}` is injective,
then `θstar` is the unique global minimizer of `M.lueObjective`. -/
theorem ExogenousLUE.uniqueness_global_min_no_error_of_injective (M : ExogenousLUE A W H D)
    {θstar : D → ℝ} (hθstar : ∀ a ∈ M.obsLinks, M.linkFlow θstar a = M.obsCount a)
    (hinj : Function.Injective
      (fun θ : D → ℝ => fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1)) :
    ∀ θ : D → ℝ, IsMinOn M.lueObjective Set.univ θ → θ = θstar := by
  intro θ hmin
  have hθ := (M.isMinOn_iff_eq_obsCount_of_exists ⟨θstar, hθstar⟩ θ).mp hmin
  apply hinj
  ext ⟨a, ha⟩
  dsimp only
  rw [hθ a ha, hθstar a ha]

/-- A strictly monotone link-flow operator `d ↦ x_{e(d)}(θ)` on observed links implies
injectivity of the observed link-flow vector. -/
theorem ExogenousLUE.injective_obsLinkFlow_of_strictMonoOp (M : ExogenousLUE A W H D)
    (e : D → A) (he : ∀ d : D, e d ∈ M.obsLinks)
    (hmono : ∀ θ₁ θ₂ : D → ℝ, θ₁ ≠ θ₂ →
      0 < ∑ d : D, (M.linkFlow θ₁ (e d) - M.linkFlow θ₂ (e d)) * (θ₁ d - θ₂ d)) :
    Function.Injective
      (fun θ : D → ℝ => fun a : {a // a ∈ M.obsLinks} => M.linkFlow θ a.1) := by
  intro θ₁ θ₂ heq
  by_contra hne
  have hlt := hmono θ₁ θ₂ hne
  have hzero : ∀ d : D, M.linkFlow θ₁ (e d) - M.linkFlow θ₂ (e d) = 0 := by
    intro d
    have := congrFun heq ⟨e d, he d⟩
    exact sub_eq_zero.mpr this
  simp [hzero] at hlt

/-- Proposition `prop:uniqueness-uncongested-network-no-error` (monotone-operator case):
if `x(θstar) = x̄` on `A^o` and an observed sub-vector `d ↦ x_{e(d)}(θ)` forms a strictly monotone
operator, then `θstar` is the unique global minimizer. -/
theorem ExogenousLUE.uniqueness_global_min_no_error_of_strictMonoOp (M : ExogenousLUE A W H D)
    {θstar : D → ℝ} (hθstar : ∀ a ∈ M.obsLinks, M.linkFlow θstar a = M.obsCount a)
    (e : D → A) (he : ∀ d : D, e d ∈ M.obsLinks)
    (hmono : ∀ θ₁ θ₂ : D → ℝ, θ₁ ≠ θ₂ →
      0 < ∑ d : D, (M.linkFlow θ₁ (e d) - M.linkFlow θ₂ (e d)) * (θ₁ d - θ₂ d)) :
    ∀ θ : D → ℝ, IsMinOn M.lueObjective Set.univ θ → θ = θstar :=
  M.uniqueness_global_min_no_error_of_injective hθstar
    (M.injective_obsLinkFlow_of_strictMonoOp e he hmono)

end NoErrorExistenceAndUniqueness

section NoErrorUniqueness1D

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Unique D] [DecidableEq D]

/-- Proposition `prop:uniqueness-uncongested-network-no-error` (single-parameter case):
for `[Unique D]`, if `x(θstar) = x̄` on `A^o` and at least one observed link flow is strictly
monotone or strictly antitone, then `θstar` is the unique global minimizer. -/
theorem ExogenousLUE.uniqueness_global_min_no_error_1d (M : ExogenousLUE A W H D)
    {θstar : D → ℝ} (hθstar : ∀ a ∈ M.obsLinks, M.linkFlow θstar a = M.obsCount a)
    (hmono : ∃ a ∈ M.obsLinks,
      StrictMono (fun t : ℝ => M.linkFlow (fun _ => t) a) ∨
        StrictAnti (fun t : ℝ => M.linkFlow (fun _ => t) a)) :
    ∀ θ : D → ℝ, IsMinOn M.lueObjective Set.univ θ → θ = θstar := by
  rcases hmono with ⟨a, ha, hsm⟩
  intro θ hmin
  have hθ := (M.isMinOn_iff_eq_obsCount_of_exists ⟨θstar, hθstar⟩ θ).mp hmin
  have hconst : θ = fun _ => θ default := funext fun d => congrArg θ (Unique.eq_default d)
  have hconstStar : θstar = fun _ => θstar default :=
    funext fun d => congrArg θstar (Unique.eq_default d)
  have heq : M.linkFlow (fun _ => θ default) a = M.linkFlow (fun _ => θstar default) a := by
    rw [← hconst, ← hconstStar, hθ a ha, hθstar a ha]
  have hdef : θ default = θstar default := by
    rcases hsm with hs | hs
    · exact hs.injective heq
    · exact hs.injective heq
  rw [hconst, hconstStar, hdef]

end NoErrorUniqueness1D

end Papers.arxiv_2204_10964
