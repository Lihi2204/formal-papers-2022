module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Euclidean
public import Papers.arxiv_2210_02764.Theory
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rayleigh Quotient Factorization, Born Fisher Information, and Source Clarification Witnesses

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Section 4.3 Part 1 (Eq. (26), `NG.tex:402`) of Dong et al.,
*Generalization to the Natural Gradient Descent* (`arXiv:2210.02764`):

- **Rayleigh Quotient & Sphere Reference Map**: `rayleighCost`, `rayleighRefMap`,
  `rayleighRefCost`, `rayleighCost_eq_rayleighRefCost`, `rayleighCost_eq_matrix_rayleighQuotient`,
  `rayleighCost_smul`, `hasFDerivAt_rayleighRefMap`, `coordJacobianMatrix_rayleighRefMap_apply`,
  `hasGradientAt_rayleighRefCost`, and `hessianMatrix_rayleighRefCost`.
- **Born-Rule Fisher Information & Collinearity with Gradient Descent**: `bornProb`,
  `bornFisherMatrix`, `coordUpdate`, `hasDerivAt_log_bornProb`, `bornFisherMatrix_eq_fisherInfo`,
  `bornFisherMatrix_eq_paramFisherInfoMatrix`, `bornFisherMatrix_eq_horizon_fisherMatrix`,
  `bornFisherMatrix_eq_four_mul_pullback_one`, `bornFisherMatrix_pinv_eq`,
  `bornFisherMatrix_pinv_mulVec_rayleighGrad`, `rayleighGrad`, `hasGradientAt_rayleighCost`,
  `inner_self_rayleighGrad`, and `bornFisherMatrix_mulVec_eq_rayleighGrad_iff`.
- **Rayleigh-Ritz Minimal Eigenvalue Theorems**: `minEigenvalue`, `minEigenvalue_def`,
  `minEigenvalue_eq_eigenvaluesInc_zero`, `minEigenvalue_le_rayleighCost`,
  `exists_eigenvector_rayleighCost_eq_minEigenvalue`, `rayleighGrad_eq_zero_iff_eigenvector`, and
  `gradient_rayleighCost_eq_zero_iff_eigenvector`.
- **Source Clarification Counterexamples**: `literalRho`,
  `erratum_literal_rho_fisher_counterexample`, `erratum_literal_rho_negative_entry`, and
  `erratum_literal_rho_ngd_not_collinear_fin_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02764

open Filter Function MeasureTheory Optimization.NaturalGradient Set
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology


private lemma inner_euclideanSpace_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma inner_toEuclideanLin_eq_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin H y) = ∑ i : Fin n, ∑ j : Fin n, x i * H i j * y j := by
  rw [inner_euclideanSpace_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change x i * (H *ᵥ y.ofLp) i = ∑ j : Fin n, x i * H i j * y j
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin H y) = inner ℝ (Matrix.toEuclideanLin H x) y := by
  rw [inner_toEuclideanLin_eq_sum, real_inner_comm, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.transpose_apply H j i, hH]; ring

private lemma norm_sq_euclideanSpace_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm

private lemma norm_euclideanSpace_eq_sqrt_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = Real.sqrt (∑ i : Fin n, x i ^ 2) := by
  rw [← norm_sq_euclideanSpace_eq_sum, Real.sqrt_sq (norm_nonneg x)]

private lemma sum_ite_and_eq {n : ℕ} (i j : Fin n) (a : ℝ) :
    (∑ s : Fin n, if s = i ∧ s = j then a else 0) = if i = j then a else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]; rw [Finset.sum_eq_zero]
    intro s _; split_ifs with h
    · exact False.elim (hij (h.1.symm.trans h.2))
    · rfl

section RayleighQuotientFisher

/-- Rayleigh quotient cost $L(x) = (\sum_{i,j} x_i H_{ij} x_j) / (\sum_i x_i^2)$. -/
@[nolint defsWithUnderscore]
def rayleighCost {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j) / (∑ i : Fin n, x i ^ 2)

/-- Definitional unfolding of `rayleighCost`. -/
theorem rayleighCost_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rayleighCost H x = (∑ i, ∑ j, x i * H i j * x j) / ∑ i, x i ^ 2 := by rw [rayleighCost]

/-- Sphere normalization map $Y(x) = x / \|x\|$ on `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def rayleighRefMap {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹) • x

/-- Definitional unfolding of `rayleighRefMap`. -/
theorem rayleighRefMap_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    rayleighRefMap x = (‖x‖⁻¹) • x := by rw [rayleighRefMap]

/-- Coordinatewise evaluation of `rayleighRefMap`. -/
@[simp, grind =]
theorem rayleighRefMap_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    rayleighRefMap x i = ‖x‖⁻¹ * x i := by rw [rayleighRefMap_def, PiLp.smul_apply, smul_eq_mul]

/-- Fréchet derivative of `rayleighRefMap` at any nonzero `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasFDerivAt_rayleighRefMap {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (rayleighRefMap (n := n))
      ((‖x‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        ((‖x‖ ^ 3)⁻¹) • (innerSL ℝ x).smulRight x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm_raw :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasFDerivAt x (hasFDerivAt_id x).norm_sq
  rw [show (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖id y‖ ^ 2) = norm from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hnorm_raw
  have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin n) → ℝ) ((‖x‖⁻¹) • innerSL ℝ x) x := by
    refine hnorm_raw.congr_fderiv ?_; ext v
    simp only [id_eq, Real.sqrt_sq (norm_nonneg x), smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_id', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    field_simp
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      ((-(‖x‖ ^ 3)⁻¹) • innerSL ℝ x) x := by
    refine ((hasDerivAt_inv hn).comp_hasFDerivAt x hnorm).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  rw [show (rayleighRefMap (n := n)) = fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y from
    funext rayleighRefMap_def]
  refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv ?_; ext v α
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Entrywise coordinate Jacobian of `rayleighRefMap` at any nonzero `x`:
`∂(x_α / ‖x‖) / ∂x_i = δ_{αi} / ‖x‖ - x_α x_i / ‖x‖^3`. -/
theorem coordJacobianMatrix_rayleighRefMap_apply {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (α i : Fin n) :
    coordJacobianMatrix rayleighRefMap x α i =
      (if α = i then ‖x‖⁻¹ else 0) - x α * x i / ‖x‖ ^ 3 := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleighRefMap y α) _ x :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
      (x := x) (hasFDerivAt_rayleighRefMap hx)
  rw [coordJacobianMatrix_apply, hproj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
    innerSL_apply_apply, EuclideanSpace.coe_proj, EuclideanSpace.inner_single_right,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  split_ifs with h <;> simp [h] <;> ring

/-- If `x ≠ 0`, then `‖rayleighRefMap x‖ = 1`. -/
theorem rayleighRefMap_norm_eq_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖rayleighRefMap x‖ = 1 := by
  rw [rayleighRefMap_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Positive scale invariance of `rayleighRefMap`: `rayleighRefMap (c • x) = rayleighRefMap x`
whenever `0 < c`. -/
theorem rayleighRefMap_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin n)) :
    rayleighRefMap (c • x) = rayleighRefMap x := by
  rw [rayleighRefMap_def, rayleighRefMap_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv,
    smul_smul, show c⁻¹ * ‖x‖⁻¹ * c = ‖x‖⁻¹ by field_simp]

/-- Quadratic reference-space cost $\bar{L}(Y) = \sum_{i,j} Y_i H_{ij} Y_j$ on the unit sphere. -/
@[nolint defsWithUnderscore]
def rayleighRefCost {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (Y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Y i * H i j * Y j

/-- Definitional unfolding of `rayleighRefCost`. -/
theorem rayleighRefCost_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    rayleighRefCost H Y = ∑ i : Fin n, ∑ j : Fin n, Y i * H i j * Y j := by rw [rayleighRefCost]

/-- Exact Fréchet gradient of the quadratic reference cost `rayleighRefCost H` for symmetric `H`:
`HasGradientAt (rayleighRefCost H) (2 • Matrix.toEuclideanLin H Y) Y`. -/
theorem hasGradientAt_rayleighRefCost {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (Y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (rayleighRefCost H) (2 • Matrix.toEuclideanLin H Y) Y := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hQ : rayleighRefCost H = fun y ↦ inner ℝ y (T y) := funext fun y ↦ by
    rw [rayleighRefCost_def]; exact (inner_toEuclideanLin_eq_sum H y y).symm
  rw [hasGradientAt_iff_hasFDerivAt, hQ]
  refine ((hasFDerivAt_id Y).inner ℝ T.hasFDerivAt).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply]
  have hsym_inner : inner ℝ Y (T h) = inner ℝ (T Y) h := inner_toEuclideanLin_symm hH Y h
  rw [InnerProductSpace.toDual_apply_apply, hsym_inner, (real_inner_comm h (T Y)).symm, two_smul,
    inner_add_left]
  rfl

/-- Exact Hessian matrix of the quadratic reference cost `rayleighRefCost H` for symmetric `H`:
`Optimization.hessianMatrix (rayleighRefCost H) Y = 2 • H`. -/
theorem hessianMatrix_rayleighRefCost {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (Y : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (rayleighRefCost H) Y = 2 • H := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (2 : ℝ) • (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hgrad : gradient (rayleighRefCost H) = L := funext fun y ↦ by
    rw [(hasGradientAt_rayleighRefCost hH y).gradient]
    simp [L, two_smul]
  have hfderiv : fderiv ℝ (rayleighRefCost H) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap ∘ L := by
    funext y
    rw [(hasGradientAt_rayleighRefCost hH y).hasFDerivAt.fderiv]
    ext h
    simp [L, two_smul]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (rayleighRefCost H)) Y := by
    rw [hfderiv]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp L).differentiableAt
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hgrad, L.hasFDerivAt.fderiv]
  simp only [L, smul_apply, LinearMap.coe_toContinuousLinearMap',
    PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  change 2 * (H *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = 2 * H j k
  have hj : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := rfl
  rw [hj, Matrix.mulVec_single_one]
  change 2 * H k j = 2 * H j k
  rw [← Matrix.transpose_apply H j k, hH]

/-- Factorization `rayleighCost H x = rayleighRefCost H (rayleighRefMap x)`. -/
theorem rayleighCost_eq_rayleighRefCost {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rayleighCost H x = rayleighRefCost H (rayleighRefMap x) := by
  rw [rayleighCost_def, rayleighRefCost_def, ← norm_sq_euclideanSpace_eq_sum]
  simp only [rayleighRefMap_apply]
  rw [show (∑ i : Fin n, ∑ j : Fin n, (‖x‖⁻¹ * x i) * H i j * (‖x‖⁻¹ * x j)) =
      (‖x‖⁻¹ * ‖x‖⁻¹) * ∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

/-- Nonzero scalar invariance: `rayleighCost H (c • x) = rayleighCost H x` for `c ≠ 0`. -/
theorem rayleighCost_smul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : rayleighCost H (c • x) = rayleighCost H x := by
  rw [rayleighCost_def, rayleighCost_def]
  rw [show (∑ i : Fin n, ∑ j : Fin n, (c • x) i * H i j * (c • x) j) =
      c ^ 2 * ∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [PiLp.smul_apply, smul_eq_mul]; ring]
  rw [show (∑ i : Fin n, (c • x) i ^ 2) = c ^ 2 * ∑ i : Fin n, x i ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [PiLp.smul_apply, smul_eq_mul]; ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Born-rule probability distribution $p(x, s) = x_s^2 / \sum_i x_i^2$ for `x`. -/
@[nolint defsWithUnderscore]
def bornProb {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : Fin n) : ℝ := (x s) ^ 2 / ∑ i, x i ^ 2

/-- Definitional unfolding of `bornProb`. -/
theorem bornProb_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : Fin n) :
    bornProb x s = (x s) ^ 2 / ∑ i, x i ^ 2 := by rw [bornProb]

/-- Every Born probability weight `bornProb x s` is nonnegative. -/
theorem bornProb_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : Fin n) :
    0 ≤ bornProb x s := div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

/-- Normalization of Born probabilities: for any `x ≠ 0`, `∑ s : Fin n, bornProb x s = 1`. -/
theorem sum_bornProb_eq_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ s : Fin n, bornProb x s = 1 := by
  simp only [bornProb_def, ← Finset.sum_div]; rw [← norm_sq_euclideanSpace_eq_sum]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

/-- Fisher information matrix $G^{FI}_{ij}(x) = \frac{4}{\|x\|^2} (\delta_{ij} -
\frac{x_i x_j}{\|x\|^2})$ for `bornProb x`. -/
@[nolint defsWithUnderscore]
def bornFisherMatrix {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (4 / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2)

/-- Definitional unfolding of `bornFisherMatrix`. -/
theorem bornFisherMatrix_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    bornFisherMatrix x = Matrix.of fun i j ↦
      (4 / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) := by rw [bornFisherMatrix]

/-- Entrywise evaluation of `bornFisherMatrix`. -/
@[simp, grind =]
theorem bornFisherMatrix_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    bornFisherMatrix x i j =
      (4 / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) := by
  rw [bornFisherMatrix_def]; rfl

/-- Coordinate update `coordUpdate x i t` replacing coordinate `i` of `x` by `t : ℝ`. -/
@[nolint defsWithUnderscore]
def coordUpdate {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (Function.update x.ofLp i t)

/-- Definitional unfolding of `coordUpdate`. -/
theorem coordUpdate_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordUpdate x i t = (WithLp.equiv 2 (Fin n → ℝ)).symm (Function.update x.ofLp i t) := by
  rw [coordUpdate]

/-- Coordinatewise evaluation of `coordUpdate`. -/
@[simp, grind =]
theorem coordUpdate_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) (k : Fin n) :
    coordUpdate x i t k = Function.update x.ofLp i t k := by rw [coordUpdate_def]; rfl

/-- Updating coordinate `i` of `x` to its own value `x i` returns `x`. -/
@[simp]
theorem coordUpdate_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordUpdate x i (x i) = x := by ext k; simp

private lemma hasDerivAt_sum_sq_coordUpdate {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ ∑ k : Fin n, (coordUpdate x i t k) ^ 2) (2 * x i) (x i) := by
  let rest : ℝ := ∑ k ∈ Finset.univ.erase i, x k ^ 2
  have hfun : (fun t : ℝ ↦ ∑ k : Fin n, (coordUpdate x i t k) ^ 2) = fun t : ℝ ↦ t ^ 2 + rest := by
    funext t
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (coordUpdate x i t k) ^ 2) (Finset.mem_univ i)]
    rw [show (coordUpdate x i t i) ^ 2 = t ^ 2 by simp]
    rw [show (∑ k ∈ Finset.univ.erase i, (coordUpdate x i t k) ^ 2) = rest from
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]]
  rw [hfun]; simpa using (hasDerivAt_pow 2 (x i)).add_const rest

private lemma hasDerivAt_coordUpdate_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ coordUpdate x i t s) (if s = i then (1 : ℝ) else 0) (x i) := by
  by_cases hsi : s = i
  · subst hsi; rw [show (fun t : ℝ ↦ coordUpdate x s t s) = id from funext fun t ↦ by simp]
    simpa using hasDerivAt_id (x s)
  · rw [show (fun t : ℝ ↦ coordUpdate x i t s) = fun _ ↦ x s from funext fun t ↦ by simp [hsi]]
    simpa [hsi] using hasDerivAt_const (x i) (x s)

/-- Exact partial derivative of the log-likelihood `t ↦ Real.log (bornProb (coordUpdate x i t) s)`
at `t = x i` when all coordinates of `x` are nonzero. -/
theorem hasDerivAt_log_bornProb {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ≠ 0)
    (s i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Real.log (bornProb (coordUpdate x i t) s))
      ((if s = i then 2 / x i else 0) - 2 * x i / ‖x‖ ^ 2) (x i) := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hx s (by simp [h0]); have hxs : x s ≠ 0 := hx s
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
  have hZ2_val : (∑ k : Fin n, (coordUpdate x i (x i) k) ^ 2) = ‖x‖ ^ 2 := by
    simp [norm_sq_euclideanSpace_eq_sum]
  have hp_raw := ((hasDerivAt_coordUpdate_apply x s i).fun_pow 2).fun_div
    (hasDerivAt_sum_sq_coordUpdate x i) (by rw [hZ2_val]; exact hn2)
  have hp_ne : (coordUpdate x i (x i) s ^ 2 / ∑ k : Fin n, coordUpdate x i (x i) k ^ 2) ≠ 0 := by
    rw [hZ2_val, coordUpdate_self]; exact div_ne_zero (pow_ne_zero 2 hxs) hn2
  have hlog_raw := hp_raw.log hp_ne
  rw [show (fun t : ℝ ↦ Real.log (coordUpdate x i t s ^ 2 / ∑ k : Fin n, coordUpdate x i t k ^ 2)) =
      (fun t : ℝ ↦ Real.log (bornProb (coordUpdate x i t) s)) from
      funext fun t ↦ by rw [bornProb_def]] at hlog_raw
  refine hlog_raw.congr_deriv ?_
  simp only [coordUpdate_self, ← norm_sq_euclideanSpace_eq_sum, Nat.add_one_sub_one, pow_one,
    Nat.cast_ofNat]
  split_ifs with hsi
  · subst hsi; field_simp
  · field_simp; ring

/-- Exact Fisher information equivalence: for `x` with all coordinates nonzero, the Fisher
information matrix computed from the logarithmic derivatives of `bornProb` equals
`bornFisherMatrix x`. -/
theorem bornFisherMatrix_eq_fisherInfo {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x k ≠ 0) (i j : Fin n) :
    ∑ s : Fin n,
        bornProb x s *
          deriv (fun t : ℝ ↦ Real.log (bornProb (coordUpdate x i t) s)) (x i) *
          deriv (fun t : ℝ ↦ Real.log (bornProb (coordUpdate x j t) s)) (x j) =
      bornFisherMatrix x i j := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hx i (by simp [h0]); have hxi := hx i; have hxj := hx j
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
  simp_rw [fun k s ↦ (hasDerivAt_log_bornProb hx s k).deriv]
  have hterm : ∀ s : Fin n, bornProb x s * ((if s = i then 2 / x i else 0) - 2 * x i / ‖x‖ ^ 2) *
          ((if s = j then 2 / x j else 0) - 2 * x j / ‖x‖ ^ 2) =
        (if s = i ∧ s = j then 4 / ‖x‖ ^ 2 else 0) - (if s =
          i then 4 * x i * x j / ‖x‖ ^ 4 else 0) -
          (if s = j then 4 * x i * x j / ‖x‖ ^ 4 else 0) +
          bornProb x s * (4 * x i * x j / ‖x‖ ^ 4) := fun s ↦ by
    have hp : bornProb x s = x s ^ 2 / ‖x‖ ^ 2 := by
      rw [bornProb_def, norm_sq_euclideanSpace_eq_sum]
    by_cases hsi : s = i <;> by_cases hsj : s = j
    · subst hsi hsj; rw [hp]; simp only [↓reduceIte, and_self]; field_simp; ring
    · subst hsi; rw [hp]; simp only [↓reduceIte, hsj, and_false]; field_simp; ring
    · subst hsj; rw [hp]; simp only [hsi, ↓reduceIte, false_and]; field_simp; ring
    · rw [hp]; simp only [hsi, hsj, ↓reduceIte, and_self]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_and_eq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, sum_bornProb_eq_one hx_ne, one_mul, bornFisherMatrix_apply]
  split_ifs <;> ring

/-- Bridge identifying `bornFisherMatrix x` with `paramFisherInfoMatrix bornProb x` whenever all
coordinates of `x` are nonzero. -/
theorem bornFisherMatrix_eq_paramFisherInfoMatrix {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ≠ 0) :
    bornFisherMatrix x = paramFisherInfoMatrix bornProb x := by
  ext i j
  rw [← bornFisherMatrix_eq_fisherInfo hx i j, paramFisherInfoMatrix_apply]
  have hderiv : ∀ s k : Fin n,
      deriv (fun t : ℝ ↦ Real.log (bornProb (coordUpdate x k t) s)) (x k) =
        fderiv ℝ (fun z ↦ Real.log (bornProb z s)) x (EuclideanSpace.single k 1) := by
    intro s k
    have hx_ne : x ≠ 0 := fun h0 ↦ hx s (by simp [h0])
    have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
    have hprob_eq : (fun z : EuclideanSpace ℝ (Fin n) ↦ bornProb z s) =
        fun z ↦ (EuclideanSpace.proj s z) ^ 2 * (‖z‖ ^ 2)⁻¹ :=
      funext fun z ↦ by rw [bornProb_def, ← norm_sq_euclideanSpace_eq_sum, div_eq_mul_inv]; rfl
    have hdiff_prob : DifferentiableAt ℝ (fun z ↦ bornProb z s) x := by
      rw [hprob_eq]
      have hnum :
          DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (EuclideanSpace.proj s z) ^ 2) x :=
        ((EuclideanSpace.proj s : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt
          (x := x)).fun_pow 2
      have hinv :=
        ((hasDerivAt_inv hn2).comp_hasFDerivAt x (hasFDerivAt_id x).norm_sq).differentiableAt
      exact hnum.mul hinv
    have hprob_ne : bornProb x s ≠ 0 := by
      rw [bornProb_def, ← norm_sq_euclideanSpace_eq_sum]
      exact div_ne_zero (pow_ne_zero 2 (hx s)) hn2
    have hdiff_log : DifferentiableAt ℝ (fun z ↦ Real.log (bornProb z s)) x :=
      hdiff_prob.log hprob_ne
    have hcoord_eq : coordUpdate x k =
        fun t : ℝ ↦ x + (t - x k) • EuclideanSpace.single k (1 : ℝ) := by
      funext t; ext r
      rw [coordUpdate_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply]
      by_cases hr : r = k
      · subst hr; simp
      · simp [hr]
    have hcoord : HasDerivAt (coordUpdate x k) (EuclideanSpace.single k (1 : ℝ)) (x k) := by
      rw [hcoord_eq]
      simpa using (((hasDerivAt_id (x k)).sub_const (x k)).smul_const
        (EuclideanSpace.single k (1 : ℝ))).const_add x
    have hf : HasFDerivAt (fun z ↦ Real.log (bornProb z s))
        (fderiv ℝ (fun z ↦ Real.log (bornProb z s)) x) (coordUpdate x k (x k)) := by
      rw [coordUpdate_self]; exact hdiff_log.hasFDerivAt
    exact (hf.comp_hasDerivAt (x k) hcoord).deriv
  simp_rw [hderiv]

/-- Bridge identifying `bornFisherMatrix x` with `InformationTheory.fisherMatrix S` for a
continuous linear score operator `S` into `Lp ℝ 2` of the Born probability measure. -/
theorem bornFisherMatrix_eq_horizon_fisherMatrix {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ≠ 0) :
    let _ : MeasurableSpace (Fin n) := ⊤
    ∃ S : (Fin n → ℝ) →L[ℝ]
      Lp ℝ 2 (Measure.count.withDensity (fun s ↦ ENNReal.ofReal (bornProb x s))),
      bornFisherMatrix x = InformationTheory.fisherMatrix S := by
  rw [bornFisherMatrix_eq_paramFisherInfoMatrix hx, paramFisherInfoMatrix_eq_fisherInfoMatrix]
  exact fisherInfoMatrix_eq_horizon_fisherMatrix (bornProb x) _ (bornProb_nonneg x)

/-- Pullback identity for the Born Fisher information matrix: for every `x ≠ 0`,
`bornFisherMatrix x = 4 • pullbackMetricMatrix (coordJacobianMatrix rayleighRefMap x) 1`. -/
theorem bornFisherMatrix_eq_four_mul_pullback_one {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    bornFisherMatrix x =
      (4 : ℝ) • pullbackMetricMatrix (coordJacobianMatrix rayleighRefMap x) 1 := by
  ext i j
  rw [bornFisherMatrix_apply, Matrix.smul_apply, pullbackMetricMatrix_one_right,
    Matrix.mul_apply, smul_eq_mul]
  simp_rw [Matrix.transpose_apply, fun α k ↦ coordJacobianMatrix_rayleighRefMap_apply hx α k]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsum_sq : (∑ α : Fin n, x α * x α) = ‖x‖ ^ 2 := by
    rw [norm_sq_euclideanSpace_eq_sum]; exact Finset.sum_congr rfl fun α _ ↦ (sq (x α)).symm
  have hterm : ∀ α : Fin n, ((if α = i then ‖x‖⁻¹ else 0) - x α * x i / ‖x‖ ^ 3) *
        ((if α = j then ‖x‖⁻¹ else 0) - x α * x j / ‖x‖ ^ 3) =
      (if α = i ∧ α = j then (‖x‖ ^ 2)⁻¹ else 0) - (if α = i then x i * x j / ‖x‖ ^ 4 else 0) -
        (if α = j then x i * x j / ‖x‖ ^ 4 else 0) +
        (x α * x α) * (x i * x j / ‖x‖ ^ 6) := fun α ↦ by
    by_cases hai : α = i <;> by_cases haj : α = j
    · subst hai haj; simp only [↓reduceIte, and_self]; field_simp; ring
    · subst hai; simp only [↓reduceIte, haj, and_false]; field_simp; ring
    · subst haj; simp only [hai, ↓reduceIte, false_and]; field_simp; ring
    · simp only [hai, haj, ↓reduceIte, and_self]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_sq,
    sum_ite_and_eq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> · field_simp; ring

/-- Symmetry of `bornFisherMatrix x` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem isSymm_bornFisherMatrix {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (bornFisherMatrix x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, bornFisherMatrix_apply, eq_comm, mul_comm (x j) (x i)]

/-- Positive semidefiniteness of `bornFisherMatrix x` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_bornFisherMatrix {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (bornFisherMatrix x).PosSemidef := by
  by_cases hx : x = 0
  · subst hx
    have hzero : bornFisherMatrix (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
      ext i j; simp [bornFisherMatrix_apply]
    rw [hzero]; exact Matrix.PosSemidef.zero
  · rw [bornFisherMatrix_eq_four_mul_pullback_one hx]
    exact (posSemidef_pullbackMetricMatrix _ Matrix.PosSemidef.one).smul (by norm_num)

/-- Euclidean gradient $\nabla L(x) = \frac{2}{\|x\|^2} (H x - L(x) x)$ of `rayleighCost H`. -/
@[nolint defsWithUnderscore]
def rayleighGrad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := (2 / ‖x‖ ^ 2) • (Matrix.toEuclideanLin H x - rayleighCost H x • x)

/-- Definitional unfolding of `rayleighGrad`. -/
theorem rayleighGrad_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rayleighGrad H x = (2 / ‖x‖ ^ 2) • (Matrix.toEuclideanLin H x - rayleighCost H x • x) := by
  rw [rayleighGrad]

/-- Coordinatewise evaluation of `rayleighGrad`. -/
@[simp, grind =]
theorem rayleighGrad_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    rayleighGrad H x i = (2 / ‖x‖ ^ 2) * ((H *ᵥ x.ofLp) i - rayleighCost H x * x i) := by
  rw [rayleighGrad_def, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rfl

/-- Exact Fréchet gradient of `rayleighCost H` at any nonzero `x` when `H` is symmetric:
`HasGradientAt (rayleighCost H) (rayleighGrad H x) x`. -/
theorem hasGradientAt_rayleighCost {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (rayleighCost H) (rayleighGrad H x) x := by
  let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ i : Fin n, ∑ j : Fin n, y i * H i j * y j
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hQ_eq : Q = fun y ↦ inner ℝ y (T y) := funext fun y ↦ by
    rw [inner_euclideanSpace_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hQ : HasFDerivAt Q (innerSL ℝ ((2 : ℝ) • Matrix.toEuclideanLin H x)) x := by
    rw [hQ_eq]; refine ((hasFDerivAt_id x).inner ℝ T.hasFDerivAt).congr_fderiv ?_; ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, innerSL_apply_apply]
    have hsym_inner : inner ℝ x (T h) = inner ℝ (T x) h := by
      rw [inner_euclideanSpace_eq_sum, inner_euclideanSpace_eq_sum]
      change (∑ i : Fin n, x i * (H *ᵥ h.ofLp) i) = ∑ i : Fin n, (H *ᵥ x.ofLp) i * h i
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.transpose_apply H j i, hH]; ring
    rw [hsym_inner, (real_inner_comm h (T x)).symm, real_inner_smul_left]
    change ⟪T x, h⟫ + ⟪T x, h⟫ = 2 * ⟪T x, h⟫; ring
  have hD : HasFDerivAt D (innerSL ℝ ((2 : ℝ) • x)) x :=
    (hasFDerivAt_id x).norm_sq.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp)
  have hDinv := (hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x hD
  have hcost_eq : rayleighCost H = fun y ↦ Q y * (D y)⁻¹ :=
    funext fun y ↦ by rw [rayleighCost_def, ← norm_sq_euclideanSpace_eq_sum, div_eq_mul_inv]
  rw [hasGradientAt_iff_hasFDerivAt, hcost_eq]
  change HasFDerivAt (fun y ↦ Q y * (D y)⁻¹) (innerSL ℝ (rayleighGrad H x)) x
  refine (hQ.fun_mul hDinv).congr_fderiv ?_; ext h
  have hL : rayleighCost H x = Q x / D x := by
    rw [rayleighCost_def, ← norm_sq_euclideanSpace_eq_sum]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Function.comp_apply]
  rw [rayleighGrad_def]; simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, hL]
  have hDx_eq : D x = ‖x‖ ^ 2 := rfl
  rw [hDx_eq]; field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)]; ring

/-- Orthogonality of the Rayleigh gradient to `x`: `inner ℝ x (rayleighGrad H x) = 0`. -/
theorem inner_self_rayleighGrad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : inner ℝ x (rayleighGrad H x) = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [rayleighGrad_def, inner_smul_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hquad : inner ℝ x (Matrix.toEuclideanLin H x) =
      ∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j := by
    rw [inner_euclideanSpace_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change x i * (H *ᵥ x.ofLp) i = ∑ j : Fin n, x i * H i j * x j
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, rayleighCost_def, ← norm_sq_euclideanSpace_eq_sum,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), sub_self, mul_zero]

private lemma bornFisherMatrix_mulVec_eq {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) :
    bornFisherMatrix x *ᵥ v.ofLp =
      (4 / ‖x‖ ^ 2) • (v.ofLp - (inner ℝ x v / ‖x‖ ^ 2) • x.ofLp) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, bornFisherMatrix_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, inner_euclideanSpace_eq_sum]
  change (∑ j : Fin n, (4 / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) * v j) =
      (4 / ‖x‖ ^ 2) * (v i - ((∑ j : Fin n, x j * v j) / ‖x‖ ^ 2) * x i)
  rw [show (∑ j : Fin n, (4 / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) * v j) =
      (4 / ‖x‖ ^ 2) * ∑ j : Fin n, ((if i = j then v j else 0) - (x i * x j / ‖x‖ ^ 2) * v j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring,
    Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_div, Finset.sum_mul]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Null-space property of the Born Fisher matrix: `bornFisherMatrix x *ᵥ x.ofLp = 0`. -/
theorem bornFisherMatrix_mulVec_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    bornFisherMatrix x *ᵥ x.ofLp = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [bornFisherMatrix_mulVec_eq x x, real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul, sub_self, smul_zero]

/-- Action of `bornFisherMatrix x` on `(‖x‖ ^ 2 / 4) • (rayleighGrad H x).ofLp`:
`bornFisherMatrix x *ᵥ ((‖x‖ ^ 2 / 4) • (rayleighGrad H x).ofLp) = (rayleighGrad H x).ofLp`. -/
theorem bornFisherMatrix_mulVec_rayleighGrad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    bornFisherMatrix x *ᵥ ((‖x‖ ^ 2 / 4) • (rayleighGrad H x).ofLp) = (rayleighGrad H x).ofLp := by
  let v : EuclideanSpace ℝ (Fin n) := (‖x‖ ^ 2 / 4) • rayleighGrad H x
  change bornFisherMatrix x *ᵥ v.ofLp = (rayleighGrad H x).ofLp; rw [bornFisherMatrix_mulVec_eq x v]
  have horth : inner ℝ x v = 0 := by simp [v, inner_smul_right, inner_self_rayleighGrad]
  rw [horth, zero_div, zero_smul, sub_zero]
  ext i; have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  simp only [v, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; field_simp

/-- Fisher NGD directions satisfy `bornFisherMatrix x *ᵥ dx = (rayleighGrad H x).ofLp` iff
`dx = (‖x‖ ^ 2 / 4) • (rayleighGrad H x).ofLp + c • x.ofLp` for some `c : ℝ`. -/
theorem bornFisherMatrix_mulVec_eq_rayleighGrad_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (dx : Fin n → ℝ) :
    bornFisherMatrix x *ᵥ dx = (rayleighGrad H x).ofLp ↔
      ∃ c : ℝ, dx = (‖x‖ ^ 2 / 4) • (rayleighGrad H x).ofLp + c • x.ofLp := by
  constructor
  · intro hdx
    let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm dx
    have hv_eq : v.ofLp = dx := rfl; rw [← hv_eq, bornFisherMatrix_mulVec_eq x v] at hdx
    refine ⟨inner ℝ x v / ‖x‖ ^ 2, ?_⟩
    have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hscaled := congrArg ((‖x‖ ^ 2 / 4 : ℝ) • ·) hdx
    rw [smul_smul, show (‖x‖ ^ 2 / 4) * (4 / ‖x‖ ^ 2) = (1 : ℝ) by field_simp, one_smul] at hscaled
    rw [← hv_eq, ← hscaled]; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_add, bornFisherMatrix_mulVec_rayleighGrad H hx,
      Matrix.mulVec_smul, bornFisherMatrix_mulVec_self, smul_zero, add_zero]

/-- Explicit Moore–Penrose pseudoinverse of the Born Fisher matrix `bornFisherMatrix x` for
`x ≠ 0`: `(bornFisherMatrix x).pinv = (‖x‖ ^ 2 / 4) • (1 - (‖x‖ ^ 2)⁻¹ • vecMulVec x x)`. -/
theorem bornFisherMatrix_pinv_eq {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (bornFisherMatrix x).pinv =
      (‖x‖ ^ 2 / 4 : ℝ) • (1 - ((‖x‖ ^ 2)⁻¹) • Matrix.vecMulVec x.ofLp x.ofLp) := by
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - ((‖x‖ ^ 2)⁻¹) • Matrix.vecMulVec x.ofLp x.ofLp
  let G : Matrix (Fin n) (Fin n) ℝ := (‖x‖ ^ 2 / 4 : ℝ) • P
  have hA : bornFisherMatrix x = (4 / ‖x‖ ^ 2 : ℝ) • P := by
    ext i j
    simp only [bornFisherMatrix_apply, P, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hQQ : Matrix.vecMulVec x.ofLp x.ofLp * Matrix.vecMulVec x.ofLp x.ofLp =
      (‖x‖ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k : Fin n, (x.ofLp i * x.ofLp k) * (x.ofLp k * x.ofLp j)
        = (∑ k : Fin n, x k ^ 2) * (x.ofLp i * x.ofLp j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by change _ = x k ^ 2 * (x i * x j); ring
      _ = ‖x‖ ^ 2 * (x.ofLp i * x.ofLp j) := by rw [← norm_sq_euclideanSpace_eq_sum]
  have hPP : P * P = P := by
    dsimp only [P]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hQQ, smul_smul]
    rw [show (‖x‖ ^ 2)⁻¹ * ((‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2) = (‖x‖ ^ 2)⁻¹ by field_simp]
    abel
  have hP_herm : P.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, P, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm,
        mul_comm (x.ofLp j) (x.ofLp i)]
  have hAG : bornFisherMatrix x * G = P := by
    rw [hA]; dsimp only [G]
    rw [Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul,
      show (4 / ‖x‖ ^ 2) * (‖x‖ ^ 2 / 4) = (1 : ℝ) by field_simp, one_smul]
  have hGA : G * bornFisherMatrix x = P := by
    rw [hA]; dsimp only [G]
    rw [Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul,
      show (‖x‖ ^ 2 / 4) * (4 / ‖x‖ ^ 2) = (1 : ℝ) by field_simp, one_smul]
  have h1 : bornFisherMatrix x * G * bornFisherMatrix x = bornFisherMatrix x := by
    rw [hAG, hA, Matrix.mul_smul, hPP]
  have h2 : G * bornFisherMatrix x * G = G := by
    rw [hGA]; dsimp only [G]; rw [Matrix.mul_smul, hPP]
  have h3 : (bornFisherMatrix x * G).IsHermitian := by rw [hAG]; exact hP_herm
  have h4 : (G * bornFisherMatrix x).IsHermitian := by rw [hGA]; exact hP_herm
  exact (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩).symm

/-- Moore–Penrose pseudoinverse Born NGD direction on `x^\perp`: for any `H` and `x ≠ 0`,
`(bornFisherMatrix x).pinv *ᵥ (rayleighGrad H x).ofLp = (‖x‖ ^ 2 / 4) • (rayleighGrad H x).ofLp`
and is orthogonal to `x`. -/
theorem bornFisherMatrix_pinv_mulVec_rayleighGrad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (bornFisherMatrix x).pinv *ᵥ (rayleighGrad H x).ofLp =
        (‖x‖ ^ 2 / 4 : ℝ) • (rayleighGrad H x).ofLp ∧
      x.ofLp ⬝ᵥ ((bornFisherMatrix x).pinv *ᵥ (rayleighGrad H x).ofLp) = 0 := by
  have hdot : x.ofLp ⬝ᵥ (rayleighGrad H x).ofLp = 0 := by
    simpa [dotProduct, inner_euclideanSpace_eq_sum] using inner_self_rayleighGrad H x
  have hpinv : (bornFisherMatrix x).pinv *ᵥ (rayleighGrad H x).ofLp =
      (‖x‖ ^ 2 / 4 : ℝ) • (rayleighGrad H x).ofLp := by
    rw [bornFisherMatrix_pinv_eq hx, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec]
    have hvmv : Matrix.vecMulVec x.ofLp x.ofLp *ᵥ (rayleighGrad H x).ofLp = 0 := by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.zero_apply]
      calc ∑ j : Fin n, x.ofLp i * x.ofLp j * (rayleighGrad H x).ofLp j
          = x.ofLp i * ∑ j : Fin n, x.ofLp j * (rayleighGrad H x).ofLp j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = x.ofLp i * 0 := by rw [← dotProduct, hdot]
        _ = 0 := mul_zero _
    rw [hvmv, smul_zero, sub_zero]
  refine ⟨hpinv, ?_⟩
  rw [hpinv, dotProduct_smul, smul_eq_mul, hdot, mul_zero]

private lemma rayleighCost_eq_inner_div_norm_sq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rayleighCost H x = inner ℝ x (Matrix.toEuclideanLin H x) / ‖x‖ ^ 2 := by
  rw [rayleighCost_def, inner_toEuclideanLin_eq_sum, norm_sq_euclideanSpace_eq_sum]

/-- Bridge identifying `rayleighCost H x` with `Matrix.rayleighQuotient H x.ofLp`. -/
theorem rayleighCost_eq_matrix_rayleighQuotient {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rayleighCost H x = Matrix.rayleighQuotient H x.ofLp := by
  rw [rayleighCost_eq_inner_div_norm_sq, Matrix.rayleighQuotient_eq_re_inner_div_sq_norm,
    RCLike.re_to_real, real_inner_comm]

/-- Minimal eigenvalue of a real symmetric `n × n` matrix (`n ≥ 1`), defined as the minimum of
`Matrix.IsHermitian.eigenvalues`. -/
@[nolint defsWithUnderscore]
def minEigenvalue {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian))

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) :
    minEigenvalue H hH =
      Finset.univ.inf' Finset.univ_nonempty
        (Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian)) := by
  rw [minEigenvalue]

/-- Bridge identifying `minEigenvalue H hH` with the smallest eigenvalue
`Matrix.IsHermitian.eigenvaluesInc (hH : H.IsHermitian) ⟨0, Fintype.card_pos⟩` from
`PaperLib.Analysis.Matrix.Interlacing`. -/
theorem minEigenvalue_eq_eigenvaluesInc_zero {n : ℕ} [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) :
    minEigenvalue H hH =
      Matrix.IsHermitian.eigenvaluesInc (hH : H.IsHermitian) ⟨0, Fintype.card_pos⟩ := by
  let hA : H.IsHermitian := hH
  have hmin : minEigenvalue H hH = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := rfl
  have hinc : Matrix.IsHermitian.eigenvaluesInc (hH : H.IsHermitian) ⟨0, Fintype.card_pos⟩ =
      hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := rfl
  let i₀ : Fin (Fintype.card (Fin n)) := (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))).rev
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [hmin, hinc, hA.eigenvaluesInc_def]
  refine le_antisymm ?_ ?_
  · have hi₀ : hA.eigenvalues₀ i₀ = hA.eigenvalues (e i₀) := by
      dsimp only [Matrix.IsHermitian.eigenvalues, e]
      rw [Equiv.symm_apply_apply]
    rw [hi₀]
    exact Finset.inf'_le hA.eigenvalues (Finset.mem_univ _)
  · refine Finset.le_inf' Finset.univ_nonempty hA.eigenvalues fun j _ ↦ ?_
    change hA.eigenvalues₀ i₀ ≤ hA.eigenvalues₀ (e.symm j)
    refine hA.eigenvalues₀_antitone ?_
    rw [Fin.le_def, Fin.val_rev]
    have := (e.symm j).isLt
    dsimp
    omega

/-- **Rayleigh-Ritz lower bound**: for any real symmetric matrix `H` on `ℝ^n` (`n ≥ 1`) and any
nonzero `x`, `minEigenvalue H hH ≤ rayleighCost H x`. -/
theorem minEigenvalue_le_rayleighCost {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    minEigenvalue H hH ≤ rayleighCost H x := by
  let hA : H.IsHermitian := hH
  let b := hA.eigenvectorBasis
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, inner ℝ x (b i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) x, sq]
  have hquad : inner ℝ x (Matrix.toEuclideanLin H x) =
      ∑ i : Fin n, hA.eigenvalues i * inner ℝ x (b i) ^ 2 := by
    rw [← b.sum_inner_mul_inner x (Matrix.toEuclideanLin H x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : Matrix.toEuclideanLin H (b i) = hA.eigenvalues i • b i := by
      ext j; exact congrFun (hA.mulVec_eigenvectorBasis i) j
    rw [inner_toEuclideanLin_symm hH (b i) x, hbi, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (b i) x]
    ring
  have hle_sum : minEigenvalue H hH * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin H x) := by
    rw [hnorm_sq, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [minEigenvalue_def]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hden_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [rayleighCost_eq_inner_div_norm_sq]
  exact (le_div_iff₀ hden_pos).mpr hle_sum

/-- **Rayleigh-Ritz attainment**: every real symmetric matrix `H` on `ℝ^n` (`n ≥ 1`) admits a
nonzero eigenvector `v` with eigenvalue `minEigenvalue H hH` attaining `rayleighCost H v =
minEigenvalue H hH`. -/
theorem exists_eigenvector_rayleighCost_eq_minEigenvalue {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ H *ᵥ v.ofLp = minEigenvalue H hH • v.ofLp ∧
      rayleighCost H v = minEigenvalue H hH := by
  let hA : H.IsHermitian := hH
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  let v : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis i₀
  have hmin : minEigenvalue H hH = hA.eigenvalues i₀ := by rw [minEigenvalue_def, hi₀]
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  have hv_eig : H *ᵥ v.ofLp = minEigenvalue H hH • v.ofLp := by
    rw [hmin]; exact hA.mulVec_eigenvectorBasis i₀
  have hv_cost : rayleighCost H v = minEigenvalue H hH := by
    rw [rayleighCost_eq_inner_div_norm_sq, hv_norm, one_pow, div_one]
    have hTv : Matrix.toEuclideanLin H v = minEigenvalue H hH • v := by
      ext j; exact congrFun hv_eig j
    rw [hTv, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  exact ⟨v, hv_ne, hv_eig, hv_cost⟩

/-- Stationarity characterization for `rayleighGrad`: at any nonzero `x`, `rayleighGrad H x = 0`
iff `x` is an eigenvector of `H` with eigenvalue `rayleighCost H x`. -/
theorem rayleighGrad_eq_zero_iff_eigenvector {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    rayleighGrad H x = 0 ↔ H *ᵥ x.ofLp = rayleighCost H x • x.ofLp := by
  have hc : (2 / ‖x‖ ^ 2 : ℝ) ≠ 0 :=
    div_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  rw [rayleighGrad_def, smul_eq_zero, or_iff_right hc, sub_eq_zero]
  constructor
  · intro h; exact congrArg WithLp.ofLp h
  · intro h; ext i; exact congrFun h i

/-- Critical-point characterization for symmetric `H`: at any nonzero `x`,
`gradient (rayleighCost H) x = 0` iff `x` is an eigenvector of `H` with eigenvalue
`rayleighCost H x`. -/
theorem gradient_rayleighCost_eq_zero_iff_eigenvector {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (rayleighCost H) x = 0 ↔ H *ᵥ x.ofLp = rayleighCost H x • x.ofLp := by
  rw [(hasGradientAt_rayleighCost hH hx).gradient]
  exact rayleighGrad_eq_zero_iff_eigenvector H hx

/-- Literal amplitude ratio $\rho_s(y) = y_s / \|y\|$ in Section 4.3 of the source preprint. -/
@[nolint defsWithUnderscore]
def literalRho {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (s : Fin n) : ℝ := y s / ‖y‖

/-- Definitional unfolding of `literalRho`. -/
theorem literalRho_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (s : Fin n) :
    literalRho y s = y s / ‖y‖ := by rw [literalRho]

private lemma deriv_log_literalRho {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ≠ 0)
    (s i : Fin n) :
    deriv (fun t : ℝ ↦ Real.log (literalRho (coordUpdate x i t) s)) (x i) =
      (if s = i then (x s)⁻¹ else 0) - x i / ‖x‖ ^ 2 := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hx s (by simp [h0]); have hxs : x s ≠ 0 := hx s
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  have hZ2_val : (∑ k : Fin n, (coordUpdate x i (x i) k) ^ 2) = ‖x‖ ^ 2 := by
    simp [norm_sq_euclideanSpace_eq_sum]
  have hnorm : HasDerivAt (fun t : ℝ ↦ ‖coordUpdate x i t‖)
      ((2 * x i) / (2 * Real.sqrt (∑ k : Fin n, (coordUpdate x i (x i) k) ^ 2))) (x i) := by
    convert (hasDerivAt_sum_sq_coordUpdate x i).sqrt (by rw [hZ2_val]; exact pow_ne_zero 2 hn)
      using 1
    funext t; exact norm_euclideanSpace_eq_sqrt_sum (coordUpdate x i t)
  have hnorm_val : ‖coordUpdate x i (x i)‖ = ‖x‖ := by simp
  have hrho : HasDerivAt (fun t : ℝ ↦ literalRho (coordUpdate x i t) s)
      (((if s = i then (1 : ℝ) else 0) * ‖coordUpdate x i (x i)‖ - coordUpdate x i (x i) s *
            ((2 * x i) / (2 * Real.sqrt (∑ k : Fin n, (coordUpdate x i (x i) k) ^ 2)))) /
        ‖coordUpdate x i (x i)‖ ^ 2) (x i) := by
    simpa only [literalRho_def] using
      (hasDerivAt_coordUpdate_apply x s i).fun_div hnorm (by rw [hnorm_val]; exact hn)
  have hrho_ne : literalRho (coordUpdate x i (x i)) s ≠ 0 := by
    rw [literalRho_def, hnorm_val, coordUpdate_self]; exact div_ne_zero hxs hn
  rw [(hrho.log hrho_ne).deriv, literalRho_def, hnorm_val, hZ2_val, Real.sqrt_sq (norm_nonneg x),
    coordUpdate_self]
  split_ifs with hsi
  · subst hsi; field_simp
  · field_simp; ring

private lemma literalRho_fisher_entry {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ≠ 0)
    (i j : Fin n) :
    (∑ s : Fin n, (x s / ‖x‖) *
      deriv (fun t : ℝ ↦ Real.log (literalRho (coordUpdate x i t) s)) (x i) *
      deriv (fun t : ℝ ↦ Real.log (literalRho (coordUpdate x j t) s)) (x j)) =
    ((if i = j then (x i)⁻¹ else 0) - x i / ‖x‖ ^ 2 - x j / ‖x‖ ^ 2 +
      (∑ s : Fin n, x s) * (x i * x j / ‖x‖ ^ 4)) / ‖x‖ := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hx i (by simp [h0])
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne; simp_rw [deriv_log_literalRho hx]
  have hterm : ∀ s : Fin n, (x s / ‖x‖) * ((if s = i then (x s)⁻¹ else 0) - x i / ‖x‖ ^ 2) *
          ((if s = j then (x s)⁻¹ else 0) - x j / ‖x‖ ^ 2) =
        ((if s = i ∧ s = j then (x i)⁻¹ else 0) - (if s = i then x j / ‖x‖ ^ 2 else 0) -
          (if s = j then x i / ‖x‖ ^ 2 else 0) + x s * (x i * x j / ‖x‖ ^ 4)) / ‖x‖ := fun s ↦ by
    have hxs : x s ≠ 0 := hx s
    by_cases hsi : s = i <;> by_cases hsj : s = j
    · subst hsi hsj; simp only [↓reduceIte, and_self]; field_simp; ring
    · subst hsi; simp only [↓reduceIte, hsj, and_false]; field_simp; ring
    · subst hsj; simp only [hsi, ↓reduceIte, false_and]; field_simp; ring
    · simp only [hsi, hsj, ↓reduceIte, and_self]; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_ite_and_eq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1; ring

/-- **Source erratum counterexample (`Fin 2`, `x = (1, 2)`, `H = diag(1, 3)`)**: literal
`ρ s y = y s / ‖y‖` fails normalization (`∑ s, literalRho x s ≠ 1`) and yields a singular matrix
`G_lit` (`det = 0`, `¬ PosDef`, `¬ IsUnit G_lit.det`, and no matrix inverse `G_lit * M ≠ 1`) while
the Rayleigh gradient `(rayleighGrad H x).ofLp` is nonzero. -/
theorem erratum_literal_rho_fisher_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℝ) else 3) else 0
    let dlog_rho : Fin 2 → Fin 2 → ℝ := fun s i ↦
      deriv (fun t : ℝ ↦ Real.log (literalRho (coordUpdate x i t) s)) (x i)
    let G_lit : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ ∑ s : Fin 2, (x s / ‖x‖) * dlog_rho s i * dlog_rho s j
    ‖x‖ ^ 2 = 5 ∧ (∑ s : Fin 2, literalRho x s) ≠ 1 ∧ G_lit.det = 0 ∧ ¬ G_lit.PosDef ∧
      ¬ IsUnit G_lit.det ∧ (∀ M : Matrix (Fin 2) (Fin 2) ℝ, G_lit * M ≠ 1) ∧
      (rayleighGrad H x).ofLp ≠ 0 := by
  intro x H dlog_rho G_lit
  have hx0 : x 0 = 1 := rfl; have hx1 : x 1 = 2 := rfl
  have hnorm_sq : ‖x‖ ^ 2 = 5 := by rw [norm_sq_euclideanSpace_eq_sum]; simp [hx0, hx1]; norm_num
  have hsum_ne : (∑ s : Fin 2, literalRho x s) ≠ 1 := by
    rw [Fin.sum_univ_two, literalRho_def, literalRho_def, hx0, hx1, ← add_div]
    intro heq
    have hnorm_pos : 0 < ‖x‖ :=
      lt_of_le_of_ne (norm_nonneg x) fun h ↦ by rw [← h] at hnorm_sq; norm_num at hnorm_sq
    have h3 : ‖x‖ = 3 := ((div_eq_one_iff_eq hnorm_pos.ne').mp (by linarith)).symm
    have h9 : ‖x‖ ^ 2 = 9 := by rw [h3]; norm_num
    linarith
  have hx_all : ∀ k : Fin 2, x k ≠ 0 := fun k ↦ by fin_cases k <;> simp [hx0, hx1]
  have hG : ∀ i j : Fin 2, G_lit i j =
      ((if i = j then (x i)⁻¹ else 0) - x i / 5 - x j / 5 + 3 * (x i * x j / 25)) / ‖x‖ := by
    intro i j; have h := literalRho_fisher_entry hx_all i j
    rw [hnorm_sq, show (∑ s : Fin 2, x s) = 3 by rw [Fin.sum_univ_two, hx0, hx1]; norm_num,
      show ‖x‖ ^ 4 = 25 by rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, hnorm_sq]; norm_num] at h
    exact h
  have hdet : G_lit.det = 0 := by
    rw [Matrix.det_fin_two, hG 0 0, hG 0 1, hG 1 0, hG 1 1]
    simp only [hx0, hx1, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    field_simp; ring
  have hnot_pd : ¬ G_lit.PosDef := fun h ↦
    not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit)
  have hnot_unit : ¬ IsUnit G_lit.det := by rw [hdet]; exact not_isUnit_zero
  have hno_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, G_lit * M ≠ 1 := by
    intro M hM; have h1 := congrArg Matrix.det hM
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  have hgrad_ne : (rayleighGrad H x).ofLp ≠ 0 := by
    intro h0; have h00 := congrFun h0 0
    have hcost : rayleighCost H x = 13 / 5 := by rw [rayleighCost_def]; simp [H, hx0, hx1]; norm_num
    rw [Pi.zero_apply, rayleighGrad_apply, hnorm_sq, hcost] at h00
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H, Matrix.of_apply, hx0, hx1] at h00
    norm_num at h00
  exact ⟨hnorm_sq, hsum_ne, hdet, hnot_pd, hnot_unit, hno_inv, hgrad_ne⟩

/-- **Source erratum nonnegativity failure (`Fin 2`, `x = (2, -1)`)**: literal
`ρ s y = y s / ‖y‖` takes a negative value `literalRho x 1 < 0` on nonzero vectors with negative
coordinates, violating probability nonnegativity `0 ≤ p s` (without evaluating `Real.log` at a
negative argument). -/
theorem erratum_literal_rho_negative_entry :
    let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, -1]
    x ≠ 0 ∧ literalRho x 1 < 0 ∧ ¬ (∀ s : Fin 2, 0 ≤ literalRho x s) := by
  intro x; have hx0 : x 0 = 2 := rfl; have hx1 : x 1 = -1 := rfl
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [hx0] at this
  have hneg : literalRho x 1 < 0 := by
    rw [literalRho_def, hx1]; exact div_neg_of_neg_of_pos (by norm_num) (norm_pos_iff.mpr hx_ne)
  exact ⟨hx_ne, hneg, fun hnonneg ↦ not_le_of_gt hneg (hnonneg 1)⟩

/-- **Source erratum non-collinearity witness (`Fin 3`, `x = (1, 2, 3)`, `H = diag(1, 2, 4)`)**:
`G_lit *ᵥ (c • (rayleighGrad H x).ofLp) ≠ (rayleighGrad H x).ofLp` for every `c : ℝ`. -/
theorem erratum_literal_rho_ngd_not_collinear_fin_three :
    let x : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 2, 3]
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦
        if i = j then (if i = 0 then (1 : ℝ) else if i = 1 then 2 else 4) else 0
    let dlog_rho : Fin 3 → Fin 3 → ℝ := fun s i ↦
      deriv (fun t : ℝ ↦ Real.log (literalRho (coordUpdate x i t) s)) (x i)
    let G_lit : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ ∑ s : Fin 3, (x s / ‖x‖) * dlog_rho s i * dlog_rho s j
    ∀ c : ℝ, G_lit *ᵥ (c • (rayleighGrad H x).ofLp) ≠ (rayleighGrad H x).ofLp := by
  intro x H dlog_rho G_lit c heq
  have hx0 : x 0 = 1 := rfl; have hx1 : x 1 = 2 := rfl; have hx2 : x 2 = 3 := rfl
  have hnorm_sq : ‖x‖ ^ 2 = 14 := by
    rw [norm_sq_euclideanSpace_eq_sum, Fin.sum_univ_three, hx0, hx1, hx2]; norm_num
  have hnorm_pos : 0 < ‖x‖ :=
    lt_of_le_of_ne (norm_nonneg x) fun h ↦ by rw [← h] at hnorm_sq; norm_num at hnorm_sq
  have hx_all : ∀ k : Fin 3, x k ≠ 0 := fun k ↦ by fin_cases k <;> simp [hx0, hx1, hx2]
  have hcost : rayleighCost H x = 45 / 14 := by
    rw [rayleighCost_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [H, Fin.sum_univ_three, hx0, hx1, hx2]; norm_num
  have hG : ∀ i j : Fin 3, G_lit i j =
      ((if i = j then (x i)⁻¹ else 0) - x i / 14 - x j / 14 + 6 * (x i * x j / 196)) / ‖x‖ := by
    intro i j; have h := literalRho_fisher_entry hx_all i j
    rw [hnorm_sq, show (∑ s : Fin 3, x s) = 6 by rw [Fin.sum_univ_three, hx0, hx1, hx2]; norm_num,
      show ‖x‖ ^ 4 = 196 by rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, hnorm_sq]; norm_num] at h
    exact h
  have hrow0 := congrFun heq 0; have hrow1 := congrFun heq 1
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, hG,
    rayleighGrad_apply, hnorm_sq, hcost] at hrow0 hrow1
  simp [H, hx0, hx1, hx2] at hrow0 hrow1
  field_simp at hrow0 hrow1
  linarith

end RayleighQuotientFisher
end Papers.arxiv_2210_02764
end
end
